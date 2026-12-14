import OMAStatements.S_mo_280443

open Finset
open scoped BigOperators

namespace OMA.Mo280443

private theorem sum_indicator {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (∑ x ∈ s, if p x then (1 : ℤ) else 0) = ((s.filter p).card : ℤ) := by
  rw [← sum_filter]
  simp

private theorem alternating {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card) = if s = ∅ then 1 else 0 := by
  split
  · subst s
    simp
  · exact sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.mpr ‹s ≠ ∅›)

private theorem filtered_alternating {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ D ∈ s.powerset, if ∀ a ∈ D, p a then (-1 : ℤ) ^ D.card else 0) =
      if ∀ a ∈ s, ¬p a then 1 else 0 := by
  rw [← sum_filter]
  have h : s.powerset.filter (fun D => ∀ a ∈ D, p a) = (s.filter p).powerset := by
    ext D
    simp only [mem_powerset, mem_filter]
    change (D ⊆ s ∧ _) ↔ ∀ a ∈ D, a ∈ s.filter p
    simp only [mem_filter]
    exact ⟨fun h a ha => ⟨h.1 ha, h.2 a ha⟩, fun h =>
      ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩⟩
  rw [h, alternating]
  congr 1
  simp [eq_empty_iff_forall_notMem]

namespace Tuple

open KalaiTuple Polynomial

private theorem digit_injective {B k : ℕ} {q r : Fin k → ℕ}
    (hq : ∀ i, q i < B) (hr : ∀ i, r i < B)
    (h : digitExpr B q = digitExpr B r) : q = r := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    have expand (m : Fin (k + 1) → ℕ) :
        digitExpr B m = m 0 + digitExpr B (fun i => m i.succ) * B := by
      unfold digitExpr
      rw [Fin.sum_univ_succ, sum_mul]
      simp [pow_succ, mul_assoc]
    rw [expand, expand] at h
    have he : q 0 = r 0 := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hq 0), Nat.mod_eq_of_lt (hr 0)] using
        congrArg (· % B) h
    rw [he, Nat.add_left_cancel_iff] at h
    have ht := ih (fun i => hq i.succ) (fun i => hr i.succ)
      (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (hq 0)) h)
    exact funext fun i => Fin.cases he (congrFun ht) i

variable {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}

omit [DecidableEq E] in
private theorem sum_edgeStep (B : ℕ) (c : E → Option (Fin k)) :
    (∑ e, edgeStep B (c e)) = digitExpr B (numEdges c) := by
  classical
  have he (e : E) : edgeStep B (c e) = ∑ i : Fin k, if c e = some i then B^i.val else 0 := by
    cases h : c e <;> simp [edgeStep]
  simp only [he, digitExpr]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

omit [DecidableEq E] in
private theorem prod_localFactor (allow : E → Fin k → Prop) (B : ℕ)
    (c : E → Option (Fin k)) :
    (∏ e, localFactor allow B e (c e)) =
      if admissible allow c then X ^ digitExpr B (numEdges c) else 0 := by
  classical
  split_ifs with h
  · rw [← sum_edgeStep, ← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro e _
    cases hc : c e with
    | none => simp [localFactor, edgeStep]
    | some i => simp [localFactor, edgeStep, h e i hc]
  · simp only [admissible, not_forall] at h
    obtain ⟨e, i, hce, hbad⟩ := h
    exact prod_eq_zero (mem_univ e) (by simp [localFactor, hce, hbad])

private theorem edge_coeff (allow : E → Fin k → Prop) (q : Fin k → ℕ)
    (hq : ∀ i, q i ≤ Fintype.card E) :
    (edgePolynomial allow).coeff (digitExpr (Fintype.card E + 1) q) =
      ∑ c : E → Option (Fin k), if admissible allow c ∧ numEdges c = q then 1 else 0 := by
  classical
  let B := Fintype.card E + 1
  have hexpand (e : E) :
      (1 + ∑ i : Fin k, if allow e i then X^(B^i.val) else 0 : ℤ[X]) =
        ∑ j : Option (Fin k), localFactor allow B e j := by
    rw [Fintype.sum_option]
    rfl
  unfold edgePolynomial
  rw [show (∏ e : E, (1 + ∑ i : Fin k, if allow e i then X^(B^i.val) else 0) : ℤ[X]) =
      ∏ e : E, ∑ j : Option (Fin k), localFactor allow B e j from
    prod_congr rfl fun e _ => hexpand e, Fintype.prod_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro c _
  rw [prod_localFactor]
  by_cases h : admissible allow c
  · rw [if_pos h, coeff_X_pow]
    simp only [h, true_and]
    have hb (i : Fin k) : numEdges c i < B :=
      Nat.lt_succ_of_le (by simpa only [numEdges, card_univ] using
        (card_filter_le (univ : Finset E) (fun e => c e = some i)))
    have hh : digitExpr B (numEdges c) = digitExpr B q ↔ numEdges c = q :=
      ⟨digit_injective hb (fun i => Nat.lt_succ_of_le (hq i)), congrArg _⟩
    change (if digitExpr B q = digitExpr B (numEdges c) then (1 : ℤ) else 0) = _
    simp only [(eq_comm (a := digitExpr B q)).trans hh]
  · simp [h]


open TwoTreePacking

private theorem cut_sum {C : Type*} [DecidableEq C]
    (base : E → Fin k → Prop) (blocks : C → E → Fin k → Prop) (cuts : Finset C)
    (q : Fin k → ℕ) (hq : ∀ i, q i ≤ Fintype.card E) :
    (∑ D ∈ cuts.powerset, (-1 : ℤ)^D.card *
        (edgePolynomial (afterCuts base blocks D)).coeff (digitExpr (Fintype.card E + 1) q)) =
      ∑ c : E → Option (Fin k),
        if admissible base c ∧ numEdges c = q ∧ (∀ a ∈ cuts, crossed blocks a c)
        then 1 else 0 := by
  classical
  simp only [edge_coeff _ q hq, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  have hs (D : Finset C) : admissible (afterCuts base blocks D) c ↔
      admissible base c ∧ ∀ a ∈ D, ¬ crossed blocks a c := by
    unfold admissible afterCuts crossed
    constructor
    · intro h
      exact ⟨fun e i hi => (h e i hi).1, fun a ha ⟨e, i, hi, hb⟩ => (h e i hi).2 a ha hb⟩
    · exact fun h e i hi => ⟨h.1 e i hi, fun a ha hb => h.2 a ha ⟨e, i, hi, hb⟩⟩
  by_cases h : admissible base c ∧ numEdges c = q
  · simp only [hs, h.1, h.2, true_and, and_true]
    have hh (D : Finset C) :
        (-1 : ℤ)^D.card * (if ∀ a ∈ D, ¬crossed blocks a c then 1 else 0) =
          if ∀ a ∈ D, ¬crossed blocks a c then (-1 : ℤ)^D.card else 0 := by
      split <;> simp
    simp only [hh]
    rw [filtered_alternating]
    simp
  · have h' (D : Finset C) : ¬ (admissible (afterCuts base blocks D) c ∧ numEdges c = q) :=
      fun hh => h ⟨((hs D).mp hh.1).1, hh.2⟩
    have h'' : ¬ (admissible base c ∧ numEdges c = q ∧ ∀ a ∈ cuts, crossed blocks a c) :=
      fun hh => h ⟨hh.1, hh.2.1⟩
    simp [h', h'']

omit [Fintype E] [DecidableEq E] in
private theorem paint_some {J : Type*} {F : J → Finset E} (hF : disjointLayers F)
    {e : E} {i : J} : paint F e = some i ↔ e ∈ F i := by
  classical
  unfold paint
  split
  · rename_i h
    constructor
    · intro hi
      simpa only [Option.some.inj hi] using Classical.choose_spec h
    · intro hi
      congr 1
      by_contra hne
      exact Finset.disjoint_left.mp (hF hne) (Classical.choose_spec h) hi
  · rename_i h
    exact ⟨(fun he => by cases he), fun hi => (h ⟨i, hi⟩).elim⟩

omit [DecidableEq E] in
private theorem selected_disjoint (c : E → Option (Fin k)) : disjointLayers (selected c) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  simp only [selected, mem_filter, mem_univ, true_and]
  exact fun _ hi hj => hij (Option.some.inj (hi.symm.trans hj))

omit [DecidableEq E] in
private theorem selected_paint (F : Fin k → Finset E) (hF : disjointLayers F) :
    selected (paint F) = F := by
  funext i
  ext e
  simpa [selected] using (paint_some (e := e) (i := i) hF)

omit [DecidableEq E] in
private theorem paint_selected (c : E → Option (Fin k)) : paint (selected c) = c := by
  funext e
  cases h : c e with
  | none =>
    cases h' : paint (selected c) e with
    | none => rfl
    | some i => simpa [selected, h] using (paint_some (selected_disjoint c)).mp h'
  | some i =>
    exact (paint_some (selected_disjoint c)).mpr (by simp [selected, h])

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem ordered_eq_color (ab : E → V × V) (W : Fin k → Finset V) :
    orderedTreeTupleCount ab W = treeColorCount ab W := by
  classical
  unfold orderedTreeTupleCount treeColorCount
  apply card_bij (fun F _ => paint F)
  · intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF ⊢
    simpa [selected_paint F hF.1] using hF.2
  · intro F hF F' hF' h
    have hd := (mem_filter.mp hF).2.1
    have hd' := (mem_filter.mp hF').2.1
    rw [← selected_paint F hd, ← selected_paint F' hd', h]
  · intro c hc
    refine ⟨selected c, ?_, paint_selected c⟩
    exact mem_filter.mpr ⟨mem_univ _, selected_disjoint c, (mem_filter.mp hc).2⟩

private theorem ordered_eq_coeff (ab : E → V × V) (W : Fin k → Finset V)
    (tree_iff : ∀ (F : Finset E) (U : Finset V), SpanningTree ab F U ↔
      AllEnds ab F U ∧ U.Nonempty ∧ F.card = U.card - 1 ∧
        ∀ S ⊆ U, S.Nonempty → S ≠ U → ∃ e ∈ F, cutCross ab S e) :
    (orderedTreeTupleCount ab W : ℤ) = treeCoefficient ab W := by
  classical
  rw [ordered_eq_color]
  unfold treeCoefficient treeColorCount
  let q : Fin k → ℕ := fun i => (W i).card - 1
  change _ = if (∀ i, (W i).Nonempty) ∧ (∀ i, q i ≤ Fintype.card E) then _ else _
  have admissible_iff (c : E → Option (Fin k)) :
      admissible (treeBase ab W) c ↔ ∀ i, AllEnds ab (selected c i) (W i) := by
    simp only [admissible, treeBase, AllEnds, selected, mem_filter, mem_univ, true_and]
    exact ⟨fun h i e => h e i, fun h e i => h i e⟩
  have cuts_iff (c : E → Option (Fin k)) :
      (∀ a ∈ treeCuts W, crossed (treeBlock ab) a c) ↔
        ∀ i S, S ⊆ W i → S.Nonempty → S ≠ W i → ∃ e ∈ selected c i, cutCross ab S e := by
    simp only [treeCuts, mem_filter, mem_univ, true_and, Prod.forall, crossed, treeBlock,
      selected, and_imp]
    constructor
    · intro h i S hs hn hp
      obtain ⟨e, j, he, rfl, hb⟩ := h i S hs hn hp
      exact ⟨e, he, hb⟩
    · intro h i S hs hn hp
      obtain ⟨e, he, hb⟩ := h i S hs hn hp
      exact ⟨e, i, he, rfl, hb⟩
  by_cases h : (∀ i, (W i).Nonempty) ∧ (∀ i, q i ≤ Fintype.card E)
  · rw [if_pos h, cut_sum _ _ _ q h.2, ← sum_indicator]
    apply sum_congr rfl
    intro c _
    have hc : (∀ i, SpanningTree ab (selected c i) (W i)) ↔
        admissible (treeBase ab W) c ∧ numEdges c = q ∧
          (∀ a ∈ treeCuts W, crossed (treeBlock ab) a c) := by
      simp only [admissible_iff, cuts_iff, funext_iff, tree_iff]
      constructor
      · intro hc
        exact ⟨fun i => (hc i).1, fun i => (hc i).2.2.1, fun i => (hc i).2.2.2⟩
      · exact fun hc i => ⟨hc.1 i, h.1 i, hc.2.1 i, hc.2.2 i⟩
    by_cases hcolor : ∀ i, SpanningTree ab (selected c i) (W i)
    · rw [if_pos hcolor, if_pos (hc.mp hcolor)]
    · rw [if_neg hcolor, if_neg (mt hc.mpr hcolor)]
  · rw [if_neg h]
    suffices (univ.filter (fun c : E → Option (Fin k) =>
        ∀ i, SpanningTree ab (selected c i) (W i))) = ∅ by rw [this]; simp
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    have ht i := (tree_iff _ _).mp ((mem_filter.mp hc).2 i)
    exact h ⟨fun i => (ht i).2.1, fun i =>
      by
        change (W i).card - 1 ≤ _
        rw [← (ht i).2.2.1]
        exact card_le_univ _⟩

omit [DecidableEq V] in
private theorem q3_eq_sum (ab : E → V × V) :
    (q3Count (k := k) ab : ℤ) =
      ∑ W ∈ (univ : Finset (Fin k → Finset V)).filter Q3Sizes, (orderedTreeTupleCount ab W : ℤ) := by
  classical
  unfold q3Count orderedTreeTupleCount
  rw [← sum_indicator, Fintype.sum_prod_type, sum_filter]
  apply sum_congr rfl
  intro W _
  rw [← sum_indicator]
  by_cases h : Q3Sizes W <;> simp [h]

end Tuple

namespace Graph

open SimpleGraph EdgeDisjointUnion

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem universe_mem (e : V × V) : e ∈ graphUniverse V ↔ e.1 < e.2 := by
  simp [graphUniverse]

private noncomputable def pairs (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact (graphUniverse V).filter fun e => G.Adj e.1 e.2

private theorem pairs_subset (G : SimpleGraph V) : pairs G ⊆ graphUniverse V := by
  classical
  exact filter_subset _ _

private theorem pairs_mem {G : SimpleGraph V} {x y : V} : (x,y) ∈ pairs G ↔ x < y ∧ G.Adj x y := by
  classical
  simp [pairs, universe_mem]

private theorem pairGraph_pairs (G : SimpleGraph V) : pairGraph (pairs G) (pairs_subset G) = G := by
  ext x y
  change ((x,y) ∈ pairs G ∨ (y,x) ∈ pairs G) ↔ G.Adj x y
  simp only [pairs_mem]
  exact ⟨fun h => h.elim And.right (fun h => h.2.symm), fun h =>
    h.ne.lt_or_gt.elim (fun hlt => Or.inl ⟨hlt, h⟩) (fun hlt => Or.inr ⟨hlt, h.symm⟩)⟩

private theorem pairs_pairGraph {F : Finset (V × V)} (hF : F ⊆ graphUniverse V) :
    pairs (pairGraph F hF) = F := by
  ext ⟨x,y⟩
  rw [pairs_mem]
  change (x < y ∧ ((x,y) ∈ F ∨ (y,x) ∈ F)) ↔ _
  constructor
  · rintro ⟨hxy, h | h⟩
    · exact h
    · exact ((universe_mem _).mp (hF h)).not_gt hxy |>.elim
  · exact fun h => ⟨(universe_mem _).mp (hF h), Or.inl h⟩

omit [Fintype V] [LinearOrder V] in
private theorem ncard_map {W : Type*} (f : V ↪ W) (G : SimpleGraph V) :
    (G.map f).edgeSet.ncard = G.edgeSet.ncard := by
  rw [edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]

private theorem ncard_pairs (G : SimpleGraph V) : G.edgeSet.ncard = (pairs G).card := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card']
  change G.edgeFinset.card = (pairs G).card
  symm
  refine card_bij (fun e _ => s(e.1, e.2)) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    exact mem_edgeFinset.mpr (pairs_mem.mp h).2
  · rintro ⟨x,y⟩ h ⟨a,b⟩ h' he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact ((pairs_mem.mp h).1.not_gt (pairs_mem.mp h').1).elim
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      have ha := mem_edgeFinset.mp he
      rcases ha.ne.lt_or_gt with h | h
      · exact ⟨(x,y), pairs_mem.mpr ⟨h, ha⟩, rfl⟩
      · exact ⟨(y,x), pairs_mem.mpr ⟨h, ha.symm⟩, Sym2.eq_swap⟩

omit [Fintype V] [LinearOrder V] in
private theorem map_induce_adj (G : SimpleGraph V) (S : Set V) (x y : V) :
    ((G.induce S).map (Function.Embedding.subtype (· ∈ S))).Adj x y ↔
      G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  rw [map_adj]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩
    exact ⟨hab, ha, hb⟩
  · rintro ⟨h, hx, hy⟩
    exact ⟨⟨x,hx⟩, ⟨y,hy⟩, h, rfl, rfl⟩

private theorem ncard_induce (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).edgeSet.ncard = (internalEdges (pairs G) S).card := by
  classical
  rw [← ncard_map (Function.Embedding.subtype (· ∈ (S : Set V))), ncard_pairs]
  congr 1
  ext ⟨x,y⟩
  simp only [internalEdges, pairs_mem, mem_filter]
  rw [map_induce_adj]
  exact and_assoc.symm

private theorem ncard_pairGraph {F : Finset (V × V)} (hF : F ⊆ graphUniverse V) :
    (pairGraph F hF).edgeSet.ncard = F.card := by
  rw [ncard_pairs, pairs_pairGraph hF]

omit [LinearOrder V] in
private theorem card_iSup {I : Type*} [Fintype I] (F : I → SimpleGraph V)
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) :
    (⨆ i, F i).edgeSet.ncard = ∑ i, (F i).edgeSet.ncard := by
  rw [edgeSet_iSup, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _), finsum_eq_sum_of_fintype]
  exact fun _ _ h => disjoint_edgeSet.mpr (hd h)

end Graph

namespace Tuple

open SimpleGraph EdgeDisjointUnion TwoTreePacking KalaiTuple

private def layerPairs {n : ℕ} (F : Finset (KEdge n)) : Finset (Fin n × Fin n) :=
  F.map (Function.Embedding.subtype _)

private theorem layerPairs_sub {n : ℕ} (F : Finset (KEdge n)) :
    layerPairs F ⊆ graphUniverse (Fin n) := by
  intro p hp
  obtain ⟨e, _, rfl⟩ := mem_map.mp hp
  exact e.2

private def layerGraph {n : ℕ} (F : Finset (KEdge n)) : SimpleGraph (Fin n) :=
  pairGraph (layerPairs F) (layerPairs_sub F)

private theorem layer_adj {n : ℕ} {F : Finset (KEdge n)} {x y : Fin n} :
    (layerGraph F).Adj x y ↔ ∃ e ∈ F, Joins ends e x y := by
  change ((x,y) ∈ layerPairs F ∨ (y,x) ∈ layerPairs F) ↔ _
  simp only [layerPairs, mem_map, Function.Embedding.subtype_apply, Joins, ends]
  aesop

private theorem reach_layer {n : ℕ} {F : Finset (KEdge n)} {x y : Fin n} :
    Reach ends F x y ↔ (layerGraph F).Reachable x y := by
  constructor
  · intro h
    induction h with
    | nil => exact SimpleGraph.Reachable.rfl
    | tail _ he hj ih => exact ih.trans (layer_adj.mpr ⟨_, he, hj⟩).reachable
  · rintro ⟨w⟩
    induction w with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨e, he, hj⟩ := layer_adj.mp h
      have append {u v w : Fin n} (h₁ : Reach ends F u v) (h₂ : Reach ends F v w) :
          Reach ends F u w := by
        induction h₂ with
        | nil => exact h₁
        | tail _ he hj ih => exact .tail ih he hj
      exact append (.tail .nil he hj) ih

private theorem layer_delete {n : ℕ} (F : Finset (KEdge n)) (e : KEdge n) :
    layerGraph (F.erase e) = (layerGraph F).deleteEdges {s((ends e).1, (ends e).2)} := by
  ext x y
  rw [deleteEdges_adj, layer_adj, layer_adj]
  simp only [mem_erase, Set.mem_singleton_iff]
  have he (f : KEdge n) (hf : Joins ends f x y) :
      f = e ↔ s(x,y) = s((ends e).1,(ends e).2) := by
    have hf' : s(x,y) = s((ends f).1,(ends f).2) := by
      rcases hf with h | h
      · rw [h]
      · rw [h, Sym2.eq_swap]
    rw [hf', Sym2.eq_iff]
    have hflt : (ends f).1 < (ends f).2 := (Graph.universe_mem _).mp f.2
    have helt : (ends e).1 < (ends e).2 := (Graph.universe_mem _).mp e.2
    constructor
    · rintro rfl
      exact Or.inl ⟨rfl,rfl⟩
    · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
      · exact Subtype.ext (Prod.ext h₁ h₂)
      · rw [h₁,h₂] at hflt
        exact (helt.not_gt hflt).elim
  constructor
  · rintro ⟨f, ⟨hne,hf⟩, hj⟩
    exact ⟨⟨f,hf,hj⟩, fun h => hne ((he f hj).mpr h)⟩
  · rintro ⟨⟨f,hf,hj⟩, hne⟩
    exact ⟨f, ⟨fun h => hne ((he f hj).mp h), hf⟩, hj⟩

private theorem cycle_iff {n : ℕ} (F : Finset (KEdge n)) :
    CycleFree ends F ↔ (layerGraph F).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  constructor
  · intro h x y hxy
    obtain ⟨e,he,hj⟩ := layer_adj.mp hxy
    have hn := h e he
    rw [reach_layer, layer_delete] at hn
    rcases hj with hj | hj
    · simpa [isBridge_iff, hj] using hn
    · simpa [isBridge_iff, hj, Sym2.eq_swap, reachable_comm] using hn
  · intro h e he
    have ha := layer_adj.mpr ⟨e, he, Or.inl (Prod.eta _)⟩
    rw [reach_layer, layer_delete]
    exact isBridge_iff.mp (h ha)

private theorem layer_allEnds_iff {n : ℕ} {F : Finset (KEdge n)} {U : Finset (Fin n)} :
    AllEnds ends F U ↔ ∀ x y, (layerGraph F).Adj x y → x ∈ U ∧ y ∈ U := by
  constructor
  · intro h x y ha
    obtain ⟨e,he,hj⟩ := layer_adj.mp ha
    have hh := h e he
    rcases hj with hj | hj
    · simpa [Inside, hj] using hh
    · simpa [Inside, hj, and_comm] using hh
  · intro h e he
    exact h _ _ (layer_adj.mpr ⟨e,he,Or.inl (Prod.eta _)⟩)

private theorem allEnds_map {n : ℕ} {F : Finset (KEdge n)} {U : Finset (Fin n)}
    (h : AllEnds ends F U) :
    ((layerGraph F).induce (U : Set (Fin n))).map
      (Function.Embedding.subtype (· ∈ (U : Set (Fin n)))) = layerGraph F := by
  ext x y
  rw [Graph.map_induce_adj]
  exact ⟨And.left, fun hxy => ⟨hxy, layer_allEnds_iff.mp h x y hxy⟩⟩

private theorem layer_ncard {n : ℕ} (F : Finset (KEdge n)) :
    (layerGraph F).edgeSet.ncard = F.card := by
  rw [layerGraph, Graph.ncard_pairGraph, layerPairs, card_map]

private theorem connected_iff_induce {n : ℕ} {F : Finset (KEdge n)} {U : Finset (Fin n)}
    (ha : AllEnds ends F U) :
    TwoTreePacking.Connected ends F U ↔ ((layerGraph F).induce (U : Set (Fin n))).Connected := by
  constructor
  · rintro ⟨⟨v,hv⟩,h⟩
    have : Nonempty (U : Set (Fin n)) := ⟨⟨v,hv⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨w⟩ := reach_layer.mp (h x x.2 y y.2)
    have hsupport {u v : Fin n} (p : (layerGraph F).Walk u v) (hu : u ∈ U) :
        ∀ z ∈ p.support, z ∈ (U : Set (Fin n)) := by
      induction p with
      | nil => simpa
      | cons hab p ih =>
        intro z hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hu
        · exact ih (layer_allEnds_iff.mp ha _ _ hab).2 z hz
    exact (w.induce _ (hsupport w x.2)).reachable
  · intro h
    obtain ⟨v⟩ := h.nonempty
    refine ⟨⟨v, v.2⟩, fun x hx y hy => reach_layer.mpr ?_⟩
    let hom : (layerGraph F).induce (U : Set (Fin n)) →g layerGraph F :=
      ⟨Subtype.val, fun h => h⟩
    exact (h ⟨x,hx⟩ ⟨y,hy⟩).map hom


private theorem connected_iff_cut {n : ℕ} {F : Finset (KEdge n)} {U : Finset (Fin n)}
    (ha : AllEnds ends F U) :
    TwoTreePacking.Connected ends F U ↔ U.Nonempty ∧
      ∀ S ⊆ U, S.Nonempty → S ≠ U → ∃ e ∈ F, cutCross ends S e := by
  classical
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    intro S hSU ⟨x,hx⟩ hne
    obtain ⟨y,hy,hyS⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hSU,hne⟩)
    by_contra hcross
    have step (z : Fin n) (hr : Reach ends F x z) : z ∈ S := by
      induction hr with
      | nil => exact hx
      | tail _ he hj ih =>
        by_contra hz
        apply hcross
        refine ⟨_,he,?_⟩
        rcases hj with hj | hj
        · exact Or.inl (by simpa only [hj] using And.intro ih hz)
        · exact Or.inr (by simpa only [hj] using And.intro ih hz)
    exact hyS (step y (h x (hSU hx) y hy))
  · rintro ⟨hne,hcut⟩
    refine ⟨hne, ?_⟩
    intro x hx y hy
    let S := component ends F U x
    have hmem z : z ∈ S ↔ z ∈ U ∧ Reach ends F x z := by
      simp [S, component]
    suffices h : S = U by exact (hmem y).mp (h ▸ hy) |>.2
    by_contra hne'
    obtain ⟨e,he,hcross⟩ := hcut S (fun z hz => ((hmem z).mp hz).1)
      ⟨x,(hmem x).mpr ⟨hx,.nil⟩⟩ hne'
    obtain ⟨h₁,h₂⟩ := ha e he
    rcases hcross with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
    · exact h₄ ((hmem _).mpr ⟨h₂,.tail ((hmem _).mp h₃).2 he (Or.inl (Prod.eta _))⟩)
    · exact h₄ ((hmem _).mpr ⟨h₁,.tail ((hmem _).mp h₃).2 he (Or.inr (Prod.eta _))⟩)

private theorem kedge_tree_iff {n : ℕ} (F : Finset (KEdge n)) (U : Finset (Fin n)) :
    SpanningTree ends F U ↔ AllEnds ends F U ∧ U.Nonempty ∧ F.card = U.card - 1 ∧
      ∀ S ⊆ U, S.Nonempty → S ≠ U → ∃ e ∈ F, cutCross ends S e := by
  have aux (ha : AllEnds ends F U) :
      SpanningTree ends F U ↔ ((layerGraph F).induce (U : Set (Fin n))).IsTree := by
    rw [SpanningTree, and_iff_right ha, connected_iff_induce ha, cycle_iff, isTree_iff]
    constructor
    · exact fun h => ⟨h.1, h.2.induce _⟩
    · intro h
      refine ⟨h.1, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
      intro x y hxy
      rcases layer_allEnds_iff.mp ha x y hxy with ⟨hx,hy⟩
      have ht := isAcyclic_iff_forall_adj_isBridge.mp h.2
        (show ((layerGraph F).induce (U : Set (Fin n))).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
      rw [isBridge_iff] at ht ⊢
      intro hreach
      apply ht
      obtain ⟨w⟩ := hreach
      have hsupp {a b : Fin n} (p : ((layerGraph F).deleteEdges {s(x,y)}).Walk a b)
          (ha' : a ∈ U) : ∀ z ∈ p.support, z ∈ (U : Set (Fin n)) := by
        induction p with
        | nil => simpa
        | cons hab p ih =>
          intro z hz
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ha'
          · exact ih (layer_allEnds_iff.mp ha _ _ (deleteEdges_adj.mp hab).1).2 z hz
      let hom : (((layerGraph F).deleteEdges {s(x,y)}).induce (U : Set (Fin n))) →g
          (((layerGraph F).induce (U : Set (Fin n))).deleteEdges {s(⟨x,hx⟩,⟨y,hy⟩)}) :=
        ⟨id, fun {a b} hab => deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hab).1, fun hh =>
          (deleteEdges_adj.mp hab).2 (by
            change s(a,b) = s(⟨x,hx⟩,⟨y,hy⟩) at hh
            change s(a.val,b.val) = s(x,y)
            have hh' := congrArg (fun e : Sym2 ↥(U : Set (Fin n)) => Sym2.map Subtype.val e) hh
            exact hh')⟩⟩
      exact (w.induce _ (hsupp w hx)).reachable.map hom
  have hcard (ha : AllEnds ends F U) :
      ((layerGraph F).induce (U : Set (Fin n))).edgeSet.ncard = F.card := by
    rw [← layer_ncard F, ← Graph.ncard_map (Function.Embedding.subtype (· ∈ (U : Set (Fin n))))]
    rw [allEnds_map ha]
  have hU : Nat.card (U : Set (Fin n)) = U.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  constructor
  · intro h
    have hh := isTree_iff_connected_and_card.mp ((aux h.1).mp h)
    rw [Nat.card_coe_set_eq, hcard h.1, hU] at hh
    have hc := (connected_iff_cut h.1).mp h.2.1
    exact ⟨h.1, hc.1, by omega, hc.2⟩
  · rintro ⟨ha, hn, he, hc⟩
    apply (aux ha).mpr
    rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, hcard ha, hU]
    exact ⟨(connected_iff_induce ha).mp ((connected_iff_cut ha).mpr ⟨hn,hc⟩),
      by have := card_pos.mpr hn; omega⟩

theorem count_T (n k : ℕ) : (T n k : ℤ) =
    treeCoefficient (ends (n := n)) (fun _ : Fin k => univ) :=
  ordered_eq_coeff _ _ kedge_tree_iff

theorem count_R (n k : ℕ) : (R n k : ℤ) =
    ∑ W ∈ (univ : Finset (Fin k → Finset (Fin n))).filter Q3Sizes, treeCoefficient ends W := by
  unfold R
  rw [q3_eq_sum]
  exact sum_congr rfl fun W _ => ordered_eq_coeff _ W kedge_tree_iff


private theorem mem_component {n : ℕ} {F : Finset (KEdge n)} {U : Finset (Fin n)}
    {x y : Fin n} : y ∈ component ends F U x ↔ y ∈ U ∧ Reach ends F x y := by
  classical
  simp [component]

private theorem mem_parts {n : ℕ} {F : Finset (KEdge n)} {U B : Finset (Fin n)} :
    B ∈ partsOf ends F U ↔ ∃ x ∈ U, component ends F U x = B := by
  classical
  simp [partsOf]

private theorem component_eq {n : ℕ} {F : Finset (KEdge n)} {U : Finset (Fin n)}
    {x y : Fin n} (h : Reach ends F x y) :
    component ends F U x = component ends F U y := by
  rw [reach_layer] at h
  ext z
  simp only [mem_component, reach_layer]
  exact and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩

private theorem partsOf_parts {n : ℕ} (F : Finset (KEdge n)) (U : Finset (Fin n)) :
    IsParts (partsOf ends F U) U := by
  classical
  constructor
  · intro B hB
    obtain ⟨x,hx,rfl⟩ := mem_parts.mp hB
    exact ⟨x,mem_component.mpr ⟨hx,.nil⟩⟩
  · intro B hB D hD hne
    refine Finset.disjoint_left.mpr fun x hxB hxD => hne ?_
    obtain ⟨y,_,rfl⟩ := mem_parts.mp hB
    obtain ⟨z,_,rfl⟩ := mem_parts.mp hD
    exact (component_eq (mem_component.mp hxB).2).trans (component_eq (mem_component.mp hxD).2).symm
  · ext x
    simp only [mem_biUnion, id_eq, mem_parts]
    constructor
    · rintro ⟨s,⟨y,_,rfl⟩,hx⟩
      exact (mem_component.mp hx).1
    · intro hx
      exact ⟨_, ⟨x,hx,rfl⟩, mem_component.mpr ⟨hx, .nil⟩⟩

private theorem parts_own {n : ℕ} {F : Finset (KEdge n)} {U : Finset (Fin n)}
    (ha : AllEnds ends F U) : Owns ends (partsOf ends F U) F := by
  intro e he
  have ⟨hx,hy⟩ := ha e he
  exact ⟨_, mem_parts.mpr ⟨(ends e).1,hx,rfl⟩, mem_component.mpr ⟨hx,.nil⟩,
    mem_component.mpr ⟨hy,.tail .nil he (Or.inl (Prod.eta _))⟩⟩

private theorem reach_mono {n : ℕ} {F H : Finset (KEdge n)} (hle : F ⊆ H)
    {x y : Fin n} (h : Reach ends F x y) : Reach ends H x y := by
  induction h with
  | nil => exact .nil
  | tail _ he hj ih => exact .tail ih (hle he) hj

private theorem cycle_anti {n : ℕ} {F H : Finset (KEdge n)} (hle : F ⊆ H)
    (h : CycleFree ends H) : CycleFree ends F := by
  intro e he hr
  exact h e (hle he) (reach_mono (erase_subset_erase e hle) hr)

private theorem reach_in_block {n : ℕ} {P : Finset (Finset (Fin n))}
    {U B : Finset (Fin n)} {F : Finset (KEdge n)}
    (hp : IsParts P U) (ho : Owns ends P F) (hB : B ∈ P)
    {x y : Fin n} (hx : x ∈ B) (hxy : Reach ends F x y) :
    y ∈ B ∧ Reach ends (edgesInside ends F B) x y := by
  induction hxy with
  | nil => exact ⟨hx,.nil⟩
  | tail _ he hj ih =>
    obtain ⟨D,hD,hd⟩ := ho _ he
    have hb : B = D := by
      by_contra hn
      have hdis := Finset.disjoint_left.mp (hp.disjoint hB hD hn) ih.1
      apply hdis
      change _ ∈ D
      exact (hj.elim (fun h => by simpa only [h] using hd.1) (fun h => by simpa only [h] using hd.2))
    subst D
    refine ⟨hj.elim (fun h => by simpa only [h] using hd.2) (fun h => by simpa only [h] using hd.1), ?_⟩
    exact .tail ih.2 (mem_filter.mpr ⟨he,hd⟩) hj

private theorem part_tree {n : ℕ} {F : Finset (KEdge n)} {U B : Finset (Fin n)}
    (ha : AllEnds ends F U) (hc : CycleFree ends F) (hB : B ∈ partsOf ends F U) :
    SpanningTree ends (edgesInside ends F B) B := by
  have hp := partsOf_parts F U
  refine ⟨fun _ he => (mem_filter.mp he).2, ⟨hp.nonempty B hB, ?_⟩,
    cycle_anti (filter_subset _ _) hc⟩
  intro x hx y hy
  obtain ⟨v,_,rfl⟩ := mem_parts.mp hB
  have hxy := (reach_layer.mp (mem_component.mp hx).2).symm.trans
    (reach_layer.mp (mem_component.mp hy).2)
  exact (reach_in_block hp (parts_own ha) hB hx (reach_layer.mpr hxy)).2

private theorem card_blocks {n : ℕ} {P : Finset (Finset (Fin n))} {U : Finset (Fin n)}
    {F : Finset (KEdge n)} (hp : IsParts P U) (ho : Owns ends P F)
    (ht : ∀ B ∈ P, SpanningTree ends (edgesInside ends F B) B) :
    P.card + F.card = U.card := by
  classical
  have hb : P.biUnion (edgesInside ends F) = F := by
    ext e
    simp only [mem_biUnion, edgesInside, mem_filter]
    exact ⟨fun ⟨_,_,he,_⟩ => he, fun he => by
      obtain ⟨B,hB,hi⟩ := ho e he
      exact ⟨B,hB,he,hi⟩⟩
  have hd : (P : Set (Finset (Fin n))).PairwiseDisjoint (edgesInside ends F) := by
    intro B hB C hC hne
    apply Finset.disjoint_left.mpr
    intro e he he'
    exact Finset.disjoint_left.mp (hp.disjoint hB hC hne) (mem_filter.mp he).2.1 (mem_filter.mp he').2.1
  rw [← hb, card_biUnion hd, ← hp.cover, card_biUnion hp.disjoint, card_eq_sum_ones,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro B hB
  have he := (kedge_tree_iff _ _).mp (ht B hB)
  have hn := card_pos.mpr he.2.1
  change 1 + (edgesInside ends F B).card = B.card
  omega

private theorem valid_component_family {n k : ℕ} {F : Fin k → Finset (KEdge n)}
    (hF : validForests ends F) : validParts (componentFamily ends F) := by
  intro i
  obtain ⟨hi,hcard,hcycle⟩ := hF.2 i
  have ha : AllEnds ends (F i) univ := fun _ _ => ⟨mem_univ _,mem_univ _⟩
  have h := card_blocks (partsOf_parts (F i) univ) (parts_own ha) (fun _ hB => part_tree ha hcycle hB)
  simp only [card_univ, Fintype.card_fin] at *
  refine ⟨hi, ?_, partsOf_parts _ _⟩
  change (partsOf ends (F i) univ).card = _
  omega


variable {n k : ℕ} {P : Fin k → Finset (Finset (Fin n))}

private theorem flat_block (i : Fin k) (B : P i) : flat P (blockAt P i B) = B := by
  simp [flat, blockAt]

private theorem split_block (F : Fin k → Finset (KEdge n)) (i : Fin k) (B : P i) :
    splitLayers ends P F (blockAt P i B) = edgesInside ends (F i) B := by
  simp [splitLayers, flat, blockAt]

private theorem all_blocks (j : Fin (Fintype.card (BlockIndex P))) :
    ∃ (i : Fin k) (B : P i), j = blockAt P i B := by
  cases e : (blockIndex P).symm j with
  | mk p hB =>
    obtain ⟨i,B⟩ := p
    refine ⟨i,⟨B,hB⟩,?_⟩
    unfold blockAt
    rw [← e, Equiv.apply_symm_apply]

private theorem mem_join {L : Fin (Fintype.card (BlockIndex P)) → Finset (KEdge n)}
    {e : KEdge n} {i : Fin k} :
    e ∈ joinLayers P L i ↔ ∃ B : P i, e ∈ L (blockAt P i B) := by
  simp [joinLayers]

private theorem join_after_split (F : Fin k → Finset (KEdge n))
    (h : ∀ i, Owns ends (P i) (F i)) : joinLayers P (splitLayers ends P F) = F := by
  funext i
  ext e
  simp only [mem_join, split_block, edgesInside, mem_filter]
  exact ⟨fun ⟨_,he,_⟩ => he, fun he => by
    obtain ⟨B,hB,hinside⟩ := h i e he
    exact ⟨⟨B,hB⟩,he,hinside⟩⟩

private theorem split_after_join {L : Fin (Fintype.card (BlockIndex P)) → Finset (KEdge n)}
    (hP : validParts P) (ht : ∀ j, AllEnds ends (L j) (flat P j)) :
    splitLayers ends P (joinLayers P L) = L := by
  funext j
  obtain ⟨i,B,rfl⟩ := all_blocks j
  ext e
  simp only [split_block, edgesInside, mem_filter, mem_join]
  constructor
  · rintro ⟨⟨C,hC⟩,he⟩
    have hi := ht (blockAt P i C) e hC
    rw [flat_block] at hi
    have hBC : B = C := by
      by_contra hne
      have hd := (hP i).2.2.disjoint B.2 C.2 (fun h => hne (Subtype.ext h))
      exact Finset.disjoint_left.mp hd he.1 hi.1
    simpa only [hBC] using hC
  · intro he
    refine ⟨⟨B,he⟩,?_⟩
    simpa only [flat_block] using ht (blockAt P i B) e he

private theorem join_owns {L : Fin (Fintype.card (BlockIndex P)) → Finset (KEdge n)}
    (ht : ∀ j, AllEnds ends (L j) (flat P j)) (i : Fin k) :
    Owns ends (P i) (joinLayers P L i) := by
  intro e he
  obtain ⟨B,hB⟩ := mem_join.mp he
  exact ⟨B,B.2,by simpa only [flat_block] using ht (blockAt P i B) e hB⟩

private theorem join_valid {L : Fin (Fintype.card (BlockIndex P)) → Finset (KEdge n)}
    (hP : validParts P) (hd : disjointLayers L) (ht : ∀ j, SpanningTree ends (L j) (flat P j)) :
    validForests ends (joinLayers P L) ∧ componentFamily ends (joinLayers P L) = P := by
  classical
  let F := joinLayers P L
  have ha j := (ht j).1
  have owns (i : Fin k) : Owns ends (P i) (F i) := join_owns ha i
  have same (i : Fin k) (B : P i) : edgesInside ends (F i) B = L (blockAt P i B) := by
    rw [← split_block, split_after_join hP ha]
  have localTree (i : Fin k) (B : Finset (Fin n)) (hB : B ∈ P i) :
      SpanningTree ends (edgesInside ends (F i) B) B := by
    rw [same i ⟨B,hB⟩]
    simpa only [flat_block] using ht (blockAt P i ⟨B,hB⟩)
  have block_component (i : Fin k) (B : Finset (Fin n)) (hB : B ∈ P i) (x : Fin n)
      (hx : x ∈ B) : component ends (F i) univ x = B := by
    ext y
    simp only [mem_component, mem_univ, true_and]
    exact ⟨fun hr => (reach_in_block (hP i).2.2 (owns i) hB hx hr).1, fun hy =>
      reach_mono (filter_subset _ _) ((localTree i B hB).2.1.2 x hx y hy)⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨B,hB⟩ := mem_join.mp he
    obtain ⟨C,hC⟩ := mem_join.mp he'
    have hne : blockAt P i B ≠ blockAt P j C := fun h =>
      hij (congrArg (fun x : BlockIndex P => x.1.1) ((blockIndex P).injective h))
    exact Finset.disjoint_left.mp (hd hne) hB hC
  · intro i
    obtain ⟨hi,hPi,hpart⟩ := hP i
    have hn := card_blocks hpart (owns i) (localTree i)
    rw [hPi, card_univ, Fintype.card_fin] at hn
    refine ⟨hi, ?_, ?_⟩
    · change (F i).card = Fintype.card (Fin n) - (i.val+1)
      rw [Fintype.card_fin]
      omega
    · intro e he hr
      obtain ⟨B,hB,heB⟩ := owns i e he
      have ho : Owns ends (P i) ((F i).erase e) := fun f hf => owns i f (mem_erase.mp hf).2
      have hsmall := (reach_in_block hpart ho hB heB.1 hr).2
      have herase : edgesInside ends ((F i).erase e) B = (edgesInside ends (F i) B).erase e := by
        ext f
        simp [edgesInside, and_assoc]
      rw [herase] at hsmall
      exact (localTree i B hB).2.2 e (mem_filter.mpr ⟨he,heB⟩) hsmall
  · funext i
    ext B
    change B ∈ partsOf ends (F i) univ ↔ B ∈ P i
    rw [mem_parts]
    constructor
    · rintro ⟨x,_,rfl⟩
      have hx : x ∈ (P i).biUnion id := by rw [(hP i).2.2.cover]; exact mem_univ _
      obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
      rwa [block_component i C hC x hx]
    · intro hB
      obtain ⟨x,hx⟩ := (hP i).2.2.nonempty B hB
      exact ⟨x,mem_univ _,block_component i B hB x hx⟩

private theorem forest_fiber_count (hP : validParts P) :
    (forestFiber ends P).card = orderedTreeTupleCount ends (flat P) := by
  classical
  unfold orderedTreeTupleCount
  refine card_bij (fun F _ => splitLayers ends P F) ?_ ?_ ?_
  · intro F hF
    obtain ⟨hv,hc⟩ := (mem_filter.mp hF).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro j j' hj
      obtain ⟨i,B,rfl⟩ := all_blocks j
      obtain ⟨i',B',rfl⟩ := all_blocks j'
      rw [split_block, split_block]
      by_cases hi : i = i'
      · subst i'
        have hne : B.val ≠ B'.val := fun h => hj (congrArg (blockAt P i) (Subtype.ext h))
        refine Finset.disjoint_left.mpr fun e he he' => ?_
        exact Finset.disjoint_left.mp ((hP i).2.2.disjoint B.2 B'.2 hne)
          (mem_filter.mp he).2.1 (mem_filter.mp he').2.1
      · exact (hv.1 hi).mono (filter_subset _ _) (filter_subset _ _)
    · intro j
      obtain ⟨i,B,rfl⟩ := all_blocks j
      rw [split_block, flat_block]
      have hB : B.val ∈ partsOf ends (F i) univ := by
        change B.val ∈ componentFamily ends F i
        rw [hc]
        exact B.2
      exact part_tree (fun _ _ => ⟨mem_univ _,mem_univ _⟩) (hv.2 i).2.2 hB
  · intro F hF F' hF' h
    have owned (H : Fin k → Finset (KEdge n)) (hH : H ∈ forestFiber ends P) (i : Fin k) :
        Owns ends (P i) (H i) := by
      rw [← (mem_filter.mp hH).2.2]
      exact parts_own (fun _ _ => ⟨mem_univ _,mem_univ _⟩)
    rw [← join_after_split F (owned F hF), ← join_after_split F' (owned F' hF'), h]
  · intro L hL
    obtain ⟨hd,ht⟩ := (mem_filter.mp hL).2
    exact ⟨joinLayers P L, mem_filter.mpr ⟨mem_univ _, join_valid hP hd ht⟩,
      split_after_join hP fun j => (ht j).1⟩


private theorem forest_sum (n k : ℕ) (w : (Fin k → Finset (Finset (Fin n))) → ℤ) :
    (∑ F : forestTuples (k := k) (ends (n := n)), w (componentFamily ends F.val)) =
      ∑ P ∈ partsTuples (Fin n) k, w P * treeCoefficient ends (flat P) := by
  classical
  change (∑ F ∈ (forestTuples (k := k) (ends (n := n))).attach,
    w (componentFamily ends F.val)) = _
  rw [sum_attach _ (fun F => w (componentFamily ends F))]
  have hmem (F : Fin k → Finset (KEdge n)) (hF : F ∈ forestTuples ends) :
      componentFamily ends F ∈ partsTuples (Fin n) k :=
    mem_filter.mpr ⟨mem_univ _, valid_component_family (mem_filter.mp hF).2⟩
  rw [← sum_fiberwise_of_maps_to hmem]
  apply sum_congr rfl
  intro P hP
  change (∑ F ∈ (forestTuples ends).filter (fun F => componentFamily ends F = P),
    w (componentFamily ends F)) = _
  have hf : (forestTuples ends).filter (fun F => componentFamily ends F = P) =
      forestFiber ends P := by
    ext F
    simp [forestTuples, forestFiber]
  have hh : (∑ F ∈ (forestTuples ends).filter (fun F => componentFamily ends F = P),
    w (componentFamily ends F)) =
      ∑ _F ∈ (forestTuples ends).filter (fun F => componentFamily ends F = P), w P :=
    sum_congr rfl (fun F hF => congrArg w (mem_filter.mp hF).2)
  rw [hh, hf, sum_const, nsmul_eq_mul, mul_comm]
  rw [forest_fiber_count (mem_filter.mp hP).2, ordered_eq_coeff _ _ kedge_tree_iff]

theorem count_F (n k : ℕ) : (KalaiTuple.F n k : ℤ) =
    ∑ P ∈ partsTuples (Fin n) k, treeCoefficient ends (flat P) := by
  unfold KalaiTuple.F
  simpa using forest_sum n k (fun _ => 1)

theorem count_Gfree (n k : ℕ) : (Gfree n k : ℤ) =
    ∑ P ∈ partsTuples (Fin n) k,
      ((∏ p : BlockIndex P, p.val.2.card : ℕ) : ℤ) * treeCoefficient ends (flat P) := by
  classical
  unfold Gfree
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_pi, Fintype.card_coe]
  exact forest_sum n k (fun P => ((∏ p : BlockIndex P, p.val.2.card : ℕ) : ℤ))

private theorem first_card (p : BlockIndex P) :
    Fintype.card (FirstUnmarked p) = if p.val.1.val = 0 then 1 else p.val.2.card := by
  by_cases h : p.val.1.val = 0
  · have he : FirstUnmarked p = PUnit := if_pos h
    let e : FirstUnmarked p ≃ PUnit := Equiv.cast he
    rw [Fintype.card_congr e, if_pos h]
    rfl
  · have he : FirstUnmarked p = ↥p.val.2 := if_neg h
    let e : FirstUnmarked p ≃ ↥p.val.2 := Equiv.cast he
    rw [Fintype.card_congr e, if_neg h, Fintype.card_coe]

theorem count_Gfirst (n k : ℕ) : (GfirstUnmarked n k : ℤ) =
    ∑ P ∈ partsTuples (Fin n) k,
      ((∏ p : BlockIndex P, if p.val.1.val = 0 then 1 else p.val.2.card : ℕ) : ℤ) *
        treeCoefficient ends (flat P) := by
  classical
  unfold GfirstUnmarked
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_pi, first_card]
  exact forest_sum n k (fun P =>
    ((∏ p : BlockIndex P, if p.val.1.val = 0 then 1 else p.val.2.card : ℕ) : ℤ))

end Tuple

namespace Packing

open SimpleGraph ColorCappedForests Function

variable {V : Type*} [Fintype V] {k : ℕ} {G : SimpleGraph V} {C : Fin k → SimpleGraph V}

private theorem edge_add_card {H : SimpleGraph V} {x y : V} (hne : x ≠ y)
    (hn : ¬ H.Adj x y) :
    (H ⊔ edge x y).edgeSet.ncard = H.edgeSet.ncard + 1 := by
  rw [edgeSet_sup, edgeSet_edge]
  have hnot : s(x,y) ∉ H.edgeSet := hn
  have hd : ({s(x,y)} : Set (Sym2 V)) \ Sym2.diagSet = {s(x,y)} := by
    ext e
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨And.left, fun h => ⟨h, by subst e; exact fun he => hne (Sym2.mk_isDiag_iff.mp he)⟩⟩
  rw [hd, Set.union_comm, ← Set.insert_eq, Set.ncard_insert_of_notMem hnot]

omit [Fintype V] in
private theorem update_valid {F : Fin k → SimpleGraph V} (hF : ValidForests G C F)
    {i : Fin k} {x y : V} (hu : Uncovered G F x y) (hc : (C i).Adj x y)
    {H : SimpleGraph V} (hH : H ≤ F i) (ha : (H ⊔ edge x y).IsAcyclic) :
    ValidForests G C (update F i (H ⊔ edge x y)) := by
  classical
  have leG : edge x y ≤ G := (edge_le_iff (G := G)).mpr (Or.inr hu.1)
  have leC : edge x y ≤ C i := (edge_le_iff (G := C i)).mpr (Or.inr hc)
  refine ⟨?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [update_self]
      exact ⟨sup_le (hH.trans (hF.1 i).1) (le_inf leG leC), ha⟩
    · rw [update_of_ne hj]
      exact hF.1 j
  · have hdi (j : Fin k) (hj : i ≠ j) : Disjoint (H ⊔ edge x y) (F j) := by
      apply disjoint_sup_left.mpr
      refine ⟨(hF.2 hj).mono_left hH, ?_⟩
      rw [← disjoint_edgeSet, edgeSet_edge]
      apply Set.disjoint_left.mpr
      intro e he hj'
      have he' : e = s(x,y) := (Set.mem_sdiff _).mp he |>.1
      subst e
      exact hu.2 j hj'
    intro j l hjl
    by_cases hj : j = i
    · subst j
      simp only [update_self, update_of_ne hjl.symm]
      exact hdi l hjl
    · rw [update_of_ne hj]
      by_cases hl : l = i
      · subst l
        rw [update_self]
        exact (hdi j (Ne.symm hj)).symm
      · rw [update_of_ne hl]
        exact hF.2 hjl

omit [Fintype V] in
private theorem total_update (F : Fin k → SimpleGraph V) (i : Fin k) (H : SimpleGraph V) :
    totalEdges (update F i H) + (F i).edgeSet.ncard = totalEdges F + H.edgeSet.ncard := by
  classical
  have h (g : Fin k → ℕ) := sum_erase_add univ g (mem_univ i)
  rw [totalEdges, totalEdges, ← h (fun j => (update F i H j).edgeSet.ncard),
    ← h (fun j => (F j).edgeSet.ncard)]
  rw [update_self]
  have he :
      (∑ j ∈ univ.erase i, (update F i H j).edgeSet.ncard) =
        ∑ j ∈ univ.erase i, (F j).edgeSet.ncard :=
    sum_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
  rw [he]
  ac_rfl

private theorem exchange_preserves {F F' : Fin k → SimpleGraph V}
    (hF : ValidForests G C F) (hstep : ExchangeStep G C F F') :
    ValidForests G C F' ∧ totalEdges F' = totalEdges F := by
  obtain ⟨i,u,v,x,y,hu,hc,hxy,ha,rfl⟩ := hstep
  have hle : (F i).deleteEdges {s(x,y)} ≤ F i := by
    intro a b hab
    exact (deleteEdges_adj.mp hab).1
  refine ⟨update_valid hF hu hc hle ha, ?_⟩
  have hh := total_update F i ((F i).deleteEdges {s(x,y)} ⊔ edge u v)
  rw [edge_add_card hu.1.ne (fun h => hu.2 i (hle h)), edgeSet_deleteEdges,
    Set.ncard_sdiff_singleton_of_mem (show s(x,y) ∈ (F i).edgeSet from hxy)] at hh
  have hp : 0 < (F i).edgeSet.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(x,y),hxy⟩
  omega

private theorem exists_maximal_forests (G : SimpleGraph V) (C : Fin k → SimpleGraph V) :
    ∃ F₀, ValidForests G C F₀ ∧
      ∀ F, ValidForests G C F → totalEdges F ≤ totalEdges F₀ := by
  classical
  let : Fintype (SimpleGraph V) := Fintype.ofFinite _
  let S := (univ : Finset (Fin k → SimpleGraph V)).filter (ValidForests G C)
  have he : (fun _ => ⊥) ∈ S := mem_filter.mpr
    ⟨mem_univ _, fun _ => ⟨bot_le,isAcyclic_bot⟩, fun _ _ _ => disjoint_bot_left⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image S totalEdges ⟨_,he⟩
  exact ⟨F,(mem_filter.mp hF).2,fun H hH => hmax H (mem_filter.mpr ⟨mem_univ _,hH⟩)⟩

omit [Fintype V] in
private theorem uncovered_after_exchange {F : Fin k → SimpleGraph V}
    {i : Fin k} {u v x y : V}
    (hv : ValidForests G C F) (hu : Uncovered G F u v) (hxy : (F i).Adj x y) :
    Uncovered G (update F i ((F i).deleteEdges {s(x,y)} ⊔ edge u v)) x y := by
  classical
  refine ⟨(hv.1 i).1 hxy |>.1, fun j hj => ?_⟩
  by_cases hji : j = i
  · subst j
    rw [update_self, sup_adj] at hj
    rcases hj with h | h
    · exact (deleteEdges_adj.mp h).2 (Set.mem_singleton _)
    · apply hu.2 i
      rcases (edge_adj _ _ _ _).mp h |>.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hxy
      · exact hxy.symm
  · rw [update_of_ne hji] at hj
    exact SimpleGraph.disjoint_left.mp (hv.2 (Ne.symm hji)) _ _ hxy hj

omit [Fintype V] in
private theorem path_edge_blocks_delete {H : SimpleGraph V} (ha : H.IsAcyclic)
    {u v : V} {p : H.Walk u v} (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) :
    ¬ (H.deleteEdges {e}).Reachable u v := by
  classical
  intro hr
  let q := hr.some.toPath
  have hle : H.deleteEdges {e} ≤ H := fun _ _ h => (deleteEdges_adj.mp h).1
  have hs : q.val.mapLe hle = p := congrArg Subtype.val
    ((ha.subsingleton_path u v).elim ⟨_,q.property.mapLe hle⟩ ⟨p,hp⟩)
  have he' : e ∈ q.val.edges := by
    rw [← hs] at he
    simpa [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map] using he
  have hmem := q.val.edges_subset_edgeSet he'
  rw [edgeSet_deleteEdges] at hmem
  exact hmem.2 (Set.mem_singleton _)

-- Reachability along the exchange graph is witnessed inside each eligible forest.
private theorem exchange_reach {F₀ : Fin k → SimpleGraph V}
    (hF₀ : ValidForests G C F₀)
    (hmax : ∀ F, ValidForests G C F → totalEdges F ≤ totalEdges F₀) :
    ∀ i u v, (exchangeGraph G C F₀).Adj u v → (C i).Adj u v →
      (F₀ i ⊓ exchangeGraph G C F₀).Reachable u v := by
  classical
  let X := exchangeGraph G C F₀
  have valid_total {F : Fin k → SimpleGraph V} (h : Relation.ReflTransGen (ExchangeStep G C) F₀ F) :
      ValidForests G C F ∧ totalEdges F = totalEdges F₀ := by
    induction h with
    | refl => exact ⟨hF₀,rfl⟩
    | tail _ hstep ih =>
      obtain ⟨hv,he⟩ := exchange_preserves ih.1 hstep
      exact ⟨hv,he.trans ih.2⟩
  have find_path {F : Fin k → SimpleGraph V}
      (h : Relation.ReflTransGen (ExchangeStep G C) F₀ F) (i : Fin k)
      {u v : V} (hu : Uncovered G F u v) (hc : (C i).Adj u v) :
      (F i ⊓ X).Reachable u v := by
    have ⟨hv,he⟩ := valid_total h
    have hr : (F i).Reachable u v := by
      by_contra hn
      have hac := (hv.1 i).2.sup_edge_of_not_reachable hn
      have hm := hmax _ (update_valid hv hu hc le_rfl hac)
      have hh := total_update F i (F i ⊔ edge u v)
      rw [edge_add_card hu.1.ne (hu.2 i), he] at hh
      omega
    let p := hr.some.toPath
    refine ⟨p.val.transfer (F i ⊓ X) ?_⟩
    intro e hpe
    induction e using Sym2.ind with
    | h x y =>
      have hxy : (F i).Adj x y := p.val.edges_subset_edgeSet hpe
      refine ⟨hxy, ?_⟩
      have hdel : (F i).deleteEdges {s(x,y)} ≤ F i := fun _ _ ha => (deleteEdges_adj.mp ha).1
      have hac := ((hv.1 i).2.anti hdel).sup_edge_of_not_reachable
        (path_edge_blocks_delete (hv.1 i).2 p.property hpe)
      exact ⟨_, h.tail ⟨i,u,v,x,y,hu,hc,hxy,hac,rfl⟩, uncovered_after_exchange hv hu hxy⟩
  -- Each exchange adds an edge whose endpoints were already connected in this restriction.
  have contain {F : Fin k → SimpleGraph V} (h : Relation.ReflTransGen (ExchangeStep G C) F₀ F) :
      ∀ i u v, (F i ⊓ X).Reachable u v → (F₀ i ⊓ X).Reachable u v := by
    induction h with
    | refl => exact fun _ _ _ h => h
    | @tail F' _ h hstep ih =>
      obtain ⟨i,u,v,x,y,hu,hc,hxy,hac,rfl⟩ := hstep
      intro j a b hab
      apply ih j a b
      by_cases hji : j = i
      · subst j
        rw [update_self] at hab
        obtain ⟨p⟩ := hab
        induction p with
        | nil => exact Reachable.rfl
        | cons hp _ ihp =>
          apply Reachable.trans _ ihp
          rcases (sup_adj _ _ _ _).mp hp.1 with ho | hn
          · exact Adj.reachable (show (F' i ⊓ X).Adj _ _ from ⟨(deleteEdges_adj.mp ho).1,hp.2⟩)
          · rcases (edge_adj _ _ _ _).mp hn |>.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact find_path h i hu hc
            · exact (find_path h i hu hc).symm
      · rw [update_of_ne hji] at hab
        exact hab
  intro i u v ⟨F,h,hu⟩ hc
  exact contain h i u v (find_path h i hu hc)


private theorem forest_bound (H : SimpleGraph V) (ha : H.IsAcyclic) :
    H.edgeSet.ncard ≤ Nat.card V - 1 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    have : H.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e _ =>
      Sym2.ind (fun x _ => isEmptyElim x) e
    rw [this, Set.ncard_empty]
    exact Nat.zero_le _
  | inr h =>
    obtain ⟨T,hHT,_,ht⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic (show H ≤ ⊤ from le_top) ha
    have he := (isTree_iff_connected_and_card.mp ht).2
    rw [Nat.card_coe_set_eq] at he
    have hh := Set.ncard_le_ncard (edgeSet_mono hHT)
    omega

private theorem label_count {J : Type*} [DecidableEq J] (H : SimpleGraph V) (f : V → J)
    (hf : ∀ x y, H.Adj x y → f x = f y) :
    H.edgeSet.ncard =
      ∑ j ∈ univ.image f, (H.induce ({x | f x = j} : Set V)).edgeSet.ncard := by
  classical
  let S := univ.image f
  let H' : S → SimpleGraph V := fun j =>
    (H.induce {x | f x = j.val}).map (Function.Embedding.subtype (fun x => f x = j.val))
  have hdis : Pairwise fun a b : S => Disjoint (H' a) (H' b) := by
    intro a b hab
    apply SimpleGraph.disjoint_left.mpr
    intro x y hx hy
    have h₁ := (Graph.map_induce_adj H {x | f x = a.val} x y).mp hx |>.2.1
    have h₂ := (Graph.map_induce_adj H {x | f x = b.val} x y).mp hy |>.2.1
    exact hab (Subtype.ext (h₁.symm.trans h₂))
  have he : H = ⨆ a, H' a := by
    ext x y
    rw [iSup_adj]
    constructor
    · intro h
      exact ⟨⟨f x,mem_image_of_mem _ (mem_univ x)⟩,
        (Graph.map_induce_adj H {z | f z = f x} x y).mpr ⟨h,rfl,(hf x y h).symm⟩⟩
    · rintro ⟨a,ha⟩
      exact (Graph.map_induce_adj H {z | f z = a.val} x y).mp ha |>.1
  have h := Graph.card_iSup H' hdis
  rw [← he] at h
  rw [h]
  simp only [H', Graph.ncard_map]
  exact sum_attach S (fun j => (H.induce ({x | f x = j} : Set V)).edgeSet.ncard)

private theorem label_budget {J : Type*} [DecidableEq J] (f : V → J) :
    (∑ j ∈ univ.image f, (Nat.card ↑({x | f x = j} : Set V) - 1)) =
      Nat.card V - (univ.image f).card := by
  classical
  have hc (j : J) : Nat.card ↑({x | f x = j} : Set V) =
      (univ.filter (fun x => f x = j)).card := by
    rw [Nat.card_coe_set_eq]
    have he : ({x | f x = j} : Set V) = ↑(univ.filter (fun x => f x = j)) := by
      ext x
      simp
    rw [he, Set.ncard_coe_finset]
  have hp (j : J) (hj : j ∈ univ.image f) : 1 ≤ Nat.card ↑({x | f x = j} : Set V) := by
    obtain ⟨x,_,hx⟩ := mem_image.mp hj
    have : Nonempty ↑({x | f x = j} : Set V) := ⟨⟨x,hx⟩⟩
    exact Nat.card_pos
  rw [sum_tsub_distrib _ hp, sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  simp only [hc]
  congr 1
  exact (card_eq_sum_card_fiberwise (fun x _ => mem_image_of_mem f (mem_univ x))).symm

private theorem forest_label_bound {J : Type*} [DecidableEq J] (H : SimpleGraph V)
    (f : V → J) (hf : ∀ x y, H.Adj x y → f x = f y) (ha : H.IsAcyclic) :
    H.edgeSet.ncard ≤ Nat.card V - (univ.image f).card := by
  rw [label_count H f hf, ← label_budget f]
  exact sum_le_sum fun j _ => forest_bound _ (ha.induce _)

omit [Fintype V] in
private noncomputable def representative (H : SimpleGraph V) (x : V) : V :=
  (H.connectedComponentMk x).nonempty_supp.some

omit [Fintype V] in
private theorem representative_iff (H : SimpleGraph V) (x y : V) :
    representative H x = representative H y ↔ H.Reachable x y := by
  have hm (z : V) : H.connectedComponentMk (representative H z) = H.connectedComponentMk z :=
    (ConnectedComponent.mem_supp_iff _ _).mp (H.connectedComponentMk z).nonempty_supp.some_mem
  exact ⟨fun h => ConnectedComponent.exact ((hm x).symm.trans ((congrArg _ h).trans (hm y))),
    fun h => congrArg (fun c : H.ConnectedComponent => c.nonempty_supp.some) (ConnectedComponent.sound h)⟩

private theorem forest_rep_count [DecidableEq V] (H : SimpleGraph V) (ha : H.IsAcyclic) :
    H.edgeSet.ncard = Nat.card V - (univ.image (representative H)).card := by
  classical
  rw [label_count H (representative H) (fun x y h => (representative_iff H x y).mpr h.reachable),
    ← label_budget (representative H)]
  apply sum_congr rfl
  intro j hj
  obtain ⟨z,_,hz⟩ := mem_image.mp hj
  let S : Set V := {x | representative H x = j}
  have : Nonempty S := ⟨⟨z,hz⟩⟩
  have ht : (H.induce S).IsTree := by
    refine ⟨SimpleGraph.Connected.mk fun x y => ?_,ha.induce _⟩
    obtain ⟨p⟩ := (representative_iff H x y).mp (x.2.trans y.2.symm)
    exact (p.induce S (fun w hw =>
      ((representative_iff H w x).mpr (p.takeUntil w hw).reachable.symm).trans x.2)).reachable
  have h := (isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_coe_set_eq] at h
  change (H.induce S).edgeSet.ncard = Nat.card S - 1
  omega

private theorem colored_pack [DecidableEq V] (G : SimpleGraph V) (C : Fin k → SimpleGraph V) :
    (∃ F, ValidForests G C F ∧ G = ⨆ i, F i) ↔
      ∀ f : Fin k → V → V, (profiled G C f).edgeSet.ncard ≤ budget f := by
  classical
  constructor
  · rintro ⟨F,hF,hG⟩ f
    let Q := profiled G C f
    let H : Fin k → SimpleGraph V := fun i => F i ⊓ Q
    have hQ : Q = ⨆ i, H i := by
      ext x y
      rw [iSup_adj]
      constructor
      · intro h
        have hG' : G.Adj x y := h.1
        rw [hG, iSup_adj] at hG'
        obtain ⟨i,hi⟩ := hG'
        exact ⟨i,hi,h⟩
      · rintro ⟨_,_,h⟩
        exact h
    have hh := Graph.card_iSup H (fun i j hij => (hF.2 hij).mono inf_le_left inf_le_left)
    rw [← hQ] at hh
    rw [show (profiled G C f).edgeSet.ncard = Q.edgeSet.ncard by rfl, hh, budget]
    exact sum_le_sum fun i _ => forest_label_bound (H i) (f i)
      (fun _ _ h => h.2.2 i ((hF.1 i).1 h.1).2) ((hF.1 i).2.anti inf_le_left)
  · intro hp
    obtain ⟨F,hF,hmax⟩ := exists_maximal_forests G C
    refine ⟨F,hF,?_⟩
    let X := exchangeGraph G C F
    let H : Fin k → SimpleGraph V := fun i => F i ⊓ X
    let f : Fin k → V → V := fun i => representative (H i)
    have hprof : X ≤ profiled G C f := by
      intro a b hab
      obtain ⟨F',hF',hu⟩ := hab
      refine ⟨hu.1,fun i ha => (representative_iff (H i) a b).mpr ?_⟩
      exact exchange_reach hF hmax i a b ⟨F',hF',hu⟩ ha
    have hb : (⨆ i, H i).edgeSet.ncard = budget f := by
      rw [Graph.card_iSup H (fun i j hij => (hF.2 hij).mono inf_le_left inf_le_left)]
      exact sum_congr rfl fun i _ => forest_rep_count _ ((hF.1 i).2.anti inf_le_left)
    have hh : (⨆ i, H i) ≤ X := iSup_le fun _ => inf_le_right
    have hle : (⨆ i, F i) ≤ G := iSup_le fun i => (hF.1 i).1.trans inf_le_left
    by_contra hG
    have hnot : ¬ G ≤ ⨆ i, F i := fun hr => hG (le_antisymm hr hle)
    obtain ⟨a,b,hab,hn⟩ : ∃ a b, G.Adj a b ∧ ¬ (⨆ i, F i).Adj a b := by
      simp only [le_iff_adj, not_forall] at hnot
      obtain ⟨a,b,h,h'⟩ := hnot
      exact ⟨a,b,h,h'⟩
    have hx : X.Adj a b := ⟨F,.refl,hab,fun i hi => hn (iSup_adj.mpr ⟨i,hi⟩)⟩
    have hlt : (⨆ i, H i).edgeSet ⊂ X.edgeSet := by
      refine ssubset_iff_subset_ne.mpr ⟨edgeSet_mono hh, fun he => ?_⟩
      have hadj : (⨆ i, H i).Adj a b := by
        change s(a,b) ∈ (⨆ i, H i).edgeSet
        rw [he]
        exact hx
      obtain ⟨i,hi⟩ := iSup_adj.mp hadj
      exact hn (iSup_adj.mpr ⟨i,hi.1⟩)
    exact (not_lt_of_ge ((Set.ncard_le_ncard (edgeSet_mono hprof)).trans (hp f)))
      (hb ▸ Set.ncard_lt_ncard hlt)

end Packing

namespace Distinct

open EdgeDisjointUnion KalaiDistinct MvPolynomial SimpleGraph ColorCappedForests

private theorem exp_apply {J : Type*} [Fintype J] (a : ℕ) (b : J → ℕ) (j : Option J) :
    expVec a b j = j.elim a b := by
  classical
  simp [expVec]

private theorem prod_edgePoly {E J : Type*} [DecidableEq E] [Fintype J] [DecidableEq J]
    (F : Finset E) (B : J → Finset E) :
    (∏ e ∈ F, edgePoly B e) = monomial (expVec F.card (fun j => (F ∩ B j).card)) 1 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hz : expVec 0 (fun j => ((∅ : Finset E) ∩ B j).card) = 0 := by
      ext j
      cases j <;> simp [exp_apply]
    rw [prod_empty, card_empty, hz, monomial_zero' , map_one]
  | @insert e F he ih =>
    rw [prod_insert he, ih, edgePoly, monomial_mul, one_mul]
    apply congrArg (fun a => (monomial a (1 : ℤ) : MvPolynomial (Option J) ℤ))
    apply Finsupp.ext
    intro j
    cases j with
    | none => simp [exp_apply, card_insert_of_notMem he, add_comm]
    | some j =>
      simp only [Finsupp.add_apply, exp_apply, Option.elim_some]
      by_cases h : e ∈ B j
      · rw [if_pos h, insert_inter_of_mem h, card_insert_of_notMem (fun hm => he (mem_inter.mp hm).1)]
        omega
      · rw [if_neg h, insert_inter_of_notMem h, zero_add]

private theorem slack_count {J : Type*} [Fintype J] [DecidableEq J]
    (L a : ℕ) (b m : J → ℕ) :
    (∑ w : ∀ j, Fin (b j + 1),
      if expVec a m + expVec 0 (fun j => (w j).val) = expVec L b then (1 : ℤ) else 0) =
      if a = L ∧ ∀ j, m j ≤ b j then 1 else 0 := by
  classical
  have hh (w : ∀ j, Fin (b j + 1)) :
      expVec a m + expVec 0 (fun j => (w j).val) = expVec L b ↔
        a = L ∧ ∀ j, m j + (w j).val = b j := by
    rw [Finsupp.ext_iff]
    simp only [Finsupp.add_apply, exp_apply, Option.forall, Option.elim_none, Option.elim_some, add_zero]
  by_cases h : a = L ∧ ∀ j, m j ≤ b j
  · rw [if_pos h]
    let w₀ (j : J) : Fin (b j + 1) := ⟨b j - m j, by omega⟩
    have he (w : ∀ j, Fin (b j + 1)) :
        expVec a m + expVec 0 (fun j => (w j).val) = expVec L b ↔ w = w₀ := by
      rw [hh]
      constructor
      · intro h'
        funext j
        apply Fin.ext
        have := h'.2 j
        change (w j).val = b j - m j
        omega
      · rintro rfl
        refine ⟨h.1, fun j => ?_⟩
        have := h.2 j
        change m j + (b j - m j) = b j
        omega
    simp [he]
  · have hn (w : ∀ j, Fin (b j + 1)) :
        expVec a m + expVec 0 (fun j => (w j).val) ≠ expVec L b := by
      intro he
      obtain ⟨ha,hs⟩ := (hh w).mp he
      exact h ⟨ha, fun j => by have := hs j; omega⟩
    simp [h, hn]

private theorem capacity_count {E J : Type*} [DecidableEq E] [Fintype J] [DecidableEq J]
    (edges : Finset E) (B : J → Finset E) (b : J → ℕ) (L : ℕ) :
    capacityCoeff edges B b L =
      (((edges.powersetCard L).filter (fun F => ∀ j, (F ∩ B j).card ≤ b j)).card : ℤ) := by
  classical
  unfold capacityCoeff slackPoly
  rw [prod_one_add, sum_mul, coeff_sum]
  simp only [prod_edgePoly, mul_sum, coeff_sum, monomial_mul, one_mul, coeff_monomial]
  simp_rw [slack_count]
  rw [sum_indicator]
  apply congrArg (fun s : Finset (Finset E) => (s.card : ℤ))
  ext F
  simp only [mem_filter, mem_powerset, mem_powersetCard]
  tauto

variable {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}

omit [Fintype V] [LinearOrder V] in
private theorem support_card {G : SimpleGraph V} {S : Finset V}
    (h : G ≤ permitted S) : (G.induce (S : Set V)).edgeSet.ncard = G.edgeSet.ncard := by
  rw [← Graph.ncard_map (Function.Embedding.subtype (· ∈ (S : Set V)))]
  apply congrArg (fun G : SimpleGraph V => G.edgeSet.ncard)
  ext x y
  rw [Graph.map_induce_adj]
  exact ⟨And.left, fun ha => ⟨ha, (h ha).2⟩⟩

omit [Fintype V] [LinearOrder V] in
private theorem supported_acyclic {G : SimpleGraph V} {S : Finset V} (h : G ≤ permitted S)
    (ht : (G.induce (S : Set V)).IsAcyclic) : G.IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro x y hxy
  obtain ⟨hx,hy⟩ := (h hxy).2
  have hh := isAcyclic_iff_forall_adj_isBridge.mp ht (show (G.induce (S : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
  rw [isBridge_iff] at hh ⊢
  intro hr
  obtain ⟨w⟩ := hr
  have hsup {a b : V} (p : (G.deleteEdges {s(x,y)}).Walk a b) (ha : a ∈ S) :
      ∀ z ∈ p.support, z ∈ (S : Set V) := by
    induction p with
    | nil => simpa
    | cons hab p ih =>
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ih (h (deleteEdges_adj.mp hab).1).2.2 z hz
  apply hh
  let hom : ((G.deleteEdges {s(x,y)}).induce (S : Set V)) →g
      ((G.induce (S : Set V)).deleteEdges {s(⟨x,hx⟩,⟨y,hy⟩)}) :=
    ⟨id, fun {a b} hab => deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hab).1, fun hh' =>
      (deleteEdges_adj.mp hab).2 (by
        change s(a,b) = s(⟨x,hx⟩,⟨y,hy⟩) at hh'
        change s(a.val,b.val) = s(x,y)
        exact congrArg (fun e : Sym2 ↥(S : Set V) => Sym2.map Subtype.val e) hh')⟩⟩
  exact (w.induce _ (hsup w hx)).reachable.map hom

omit [LinearOrder V] in
private theorem supported_tree {G : SimpleGraph V} {S : Finset V} (h : G ≤ permitted S)
    (hn : S.Nonempty) (ha : G.IsAcyclic) (he : G.edgeSet.ncard = S.card - 1) :
    (G.induce (S : Set V)).IsTree := by
  classical
  obtain ⟨x,hx⟩ := hn
  have : Nonempty (S : Set V) := ⟨⟨x,hx⟩⟩
  apply (maximal_isAcyclic_iff_isTree.mp ?_)
  refine ⟨ha.induce _, fun H hH hle => ?_⟩
  by_contra hh
  have hlt := lt_of_le_of_ne hle (fun hh' => hh hh'.ge)
  have hd := Set.ncard_lt_ncard (edgeSet_strict_mono hlt)
  have hb := Packing.forest_bound H hH
  rw [support_card h, he] at hd
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hb
  omega

private theorem plan_card {S : Plan V k} (hs : S ∈ plans V k) :
    EdgesNeeded S = TotalEdges V k := by
  have h := (mem_filter.mp hs).2
  exact sum_congr rfl fun i _ => congrArg (· - 1) (h i)

omit [LinearOrder V] in
private theorem combined_card {G : SimpleGraph V} {S : Plan V k}
    (h : Combined G S) : G.edgeSet.ncard = EdgesNeeded S := by
  obtain ⟨F,hF,hd,hG⟩ := h
  rw [hG, Graph.card_iSup F hd, EdgesNeeded]
  apply sum_congr rfl
  intro i _
  have hh := (isTree_iff_connected_and_card.mp (hF i).2).2
  rw [Nat.card_coe_set_eq, support_card ((hF i).1.trans inf_le_right),
    Nat.card_coe_set_eq, Set.ncard_coe_finset] at hh
  omega

private theorem profile_card {F : Finset (V × V)} (hF : F ⊆ graphUniverse V)
    (S : Plan V k) (f : Labeling V k) :
    (profiled (pairGraph F hF) (fun i => permitted (S i)) f).edgeSet.ncard =
      (F ∩ profileMask S f).card := by
  classical
  rw [Graph.ncard_pairs]
  congr 1
  ext ⟨x,y⟩
  simp only [Graph.pairs_mem, mem_inter, profileMask, mem_filter, Graph.universe_mem]
  constructor
  · rintro ⟨hxy,hG,h⟩
    have hg : (x,y) ∈ F := by
      have he := Graph.pairs_mem.mpr ⟨hxy,hG⟩
      rwa [Graph.pairs_pairGraph hF] at he
    exact ⟨hg,hxy,fun i hx hy => h i ⟨hxy.ne,hx,hy⟩⟩
  · rintro ⟨he,hxy,h⟩
    exact ⟨hxy,Or.inl he,fun i hi => h i hi.2.1 hi.2.2⟩

private theorem combined_profile {F : Finset (V × V)} (hF : F ⊆ graphUniverse V)
    (S : Plan V k) (hn : ∀ i, (S i).Nonempty) (ht : F.card = EdgesNeeded S) :
    Combined (pairGraph F hF) S ↔ ProfilePass F S := by
  classical
  let G := pairGraph F hF
  have hp : ProfilePass F S ↔
      ∃ H, ColorCappedForests.ValidForests G (fun i => permitted (S i)) H ∧ G = ⨆ i, H i := by
    rw [Packing.colored_pack]
    exact forall_congr' fun f => by rw [profile_card hF]
  rw [hp]
  constructor
  · rintro ⟨H,hH,hd,hG⟩
    exact ⟨H,⟨fun i => ⟨(hH i).1,supported_acyclic ((hH i).1.trans inf_le_right) (hH i).2.isAcyclic⟩,hd⟩,hG⟩
  · rintro ⟨H,hH,hG⟩
    have he := Graph.card_iSup H hH.2
    rw [← hG, Graph.ncard_pairGraph hF, ht, EdgesNeeded] at he
    have hle (i : Fin k) : (H i).edgeSet.ncard ≤ (S i).card - 1 := by
      have hb := Packing.forest_bound ((H i).induce (S i : Set V)) ((hH.1 i).2.induce _)
      rw [support_card ((hH.1 i).1.trans inf_le_right), Nat.card_coe_set_eq, Set.ncard_coe_finset] at hb
      exact hb
    have heq (i : Fin k) : (H i).edgeSet.ncard = (S i).card - 1 := by
      by_contra hd
      have hlt : (H i).edgeSet.ncard < (S i).card - 1 := lt_of_le_of_ne (hle i) hd
      exact (ne_of_lt (sum_lt_sum (fun j _ => hle j) ⟨i,mem_univ _,hlt⟩)) he.symm
    exact ⟨H,fun i => ⟨(hH.1 i).1, supported_tree ((hH.1 i).1.trans inf_le_right)
      (hn i) (hH.1 i).2 (heq i)⟩,hH.2,hG⟩


private theorem nonempty_plan {n k : ℕ} (hn : k ≤ n) {S : Plan (Fin n) k}
    (hS : S ∈ plans (Fin n) k) (i : Fin k) : (S i).Nonempty := by
  have h := (mem_filter.mp hS).2 i
  rw [Fintype.card_fin] at h
  exact card_pos.mp (by have := i.isLt; omega)

private theorem union_iff_good {n k : ℕ} (hn : k ≤ n) {F : Finset (Fin n × Fin n)}
    (hF : F ⊆ graphUniverse (Fin n)) :
    IsQ4Union k F ↔ F.card = TotalEdges (Fin n) k ∧ (goodPlans (k := k) F).Nonempty := by
  classical
  constructor
  · rintro ⟨hF',S,hs,h⟩
    have he := combined_card h
    rw [Graph.ncard_pairGraph hF', plan_card hs] at he
    exact ⟨he, S, mem_filter.mpr ⟨hs, (combined_profile hF S (nonempty_plan hn hs)
      (he.trans (plan_card hs).symm)).mp h⟩⟩
  · rintro ⟨h, S, hS⟩
    obtain ⟨hs,hp⟩ := mem_filter.mp hS
    exact ⟨hF,S,hs,(combined_profile hF S (nonempty_plan hn hs) (h.trans (plan_card hs).symm)).mpr hp⟩

private theorem intersection_count {H : Finset (Plan V k)} (hh : H ⊆ plans V k) :
    intersectionCoeff H = (((graphUniverse V).powersetCard (TotalEdges V k)).filter
      (fun F => H ⊆ goodPlans F)).card := by
  classical
  unfold intersectionCoeff
  rw [capacity_count]
  apply congrArg (fun s : Finset (Finset (V × V)) => (s.card : ℤ))
  ext F
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hp S hs
    exact mem_filter.mpr ⟨hh hs,fun f => hp (⟨S,hs⟩,f)⟩
  · exact fun hp j => (mem_filter.mp (hp j.1.2)).2 j.2

private theorem nonempty_alternating {A : Type*} [DecidableEq A] (S : Finset A) :
    (∑ H ∈ S.powerset.filter Finset.Nonempty, -((-1 : ℤ)^H.card)) =
      if S.Nonempty then 1 else 0 := by
  classical
  have hs : S.powerset.filter Finset.Nonempty = S.powerset.erase ∅ := by
    ext H
    simp [nonempty_iff_ne_empty, and_comm]
  rw [hs, sum_neg_distrib]
  have h := sum_erase_add S.powerset (fun H => (-1 : ℤ)^H.card)
    (mem_powerset.mpr (empty_subset _))
  rw [alternating] at h
  by_cases he : S.Nonempty
  · rw [if_pos he, if_neg he.ne_empty, card_empty, pow_zero] at *
    omega
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp

private theorem good_plan_sum {n k : ℕ} (hn : k ≤ n) :
    (Q4Count (Fin n) k : ℤ) =
      ∑ H ∈ ((plans (Fin n) k).powerset.filter Finset.Nonempty),
        -((-1 : ℤ)^H.card) * intersectionCoeff H := by
  classical
  let W := (graphUniverse (Fin n)).powersetCard (TotalEdges (Fin n) k)
  have hc : (Q4Count (Fin n) k : ℤ) = ∑ F ∈ W,
      if (goodPlans (k := k) F).Nonempty then 1 else 0 := by
    rw [sum_indicator, Q4Count]
    apply congrArg (fun s : Finset (Finset (Fin n × Fin n)) => (s.card : ℤ))
    ext F
    simp only [W, mem_filter, mem_powerset, mem_powersetCard]
    rw [and_assoc]
    exact and_congr_right (union_iff_good hn)
  rw [hc]
  calc
    _ = ∑ F ∈ W, ∑ H ∈ (plans (Fin n) k).powerset.filter Finset.Nonempty,
          if H ⊆ goodPlans F then -((-1 : ℤ)^H.card) else 0 := by
      apply sum_congr rfl
      intro F _
      rw [← sum_filter]
      have hg : ((plans (Fin n) k).powerset.filter Finset.Nonempty).filter
          (fun H => H ⊆ goodPlans F) = (goodPlans F).powerset.filter Finset.Nonempty := by
        ext H
        simp only [mem_filter, mem_powerset]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h =>
          ⟨⟨h.1.trans (filter_subset _ _),h.2⟩,h.1⟩⟩
      rw [hg, nonempty_alternating]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro H hH
      rw [intersection_count (mem_powerset.mp (mem_filter.mp hH).1), ← sum_indicator, mul_sum]
      apply sum_congr rfl
      intro F _
      split <;> simp

theorem count_Q4 (n k : ℕ) : (Q4Count (Fin n) k : ℤ) =
    if k = 0 then 1 else if k ≤ n then
      ∑ H ∈ ((plans (Fin n) k).powerset.filter Finset.Nonempty),
        -((-1 : ℤ)^H.card) * intersectionCoeff H
    else 0 := by
  classical
  by_cases hz : k = 0
  · subst k
    rw [if_pos rfl, Q4Count]
    have h : (graphUniverse (Fin n)).powerset.filter (IsQ4Union 0) = {∅} := by
      ext F
      simp only [mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨_,hF⟩
        have he := (union_iff_good (Nat.zero_le n) hF.choose).mp hF
        have hc : F.card = 0 := he.1.trans (by simp [TotalEdges])
        exact card_eq_zero.mp hc
      · rintro rfl
        have hF := empty_subset (graphUniverse (Fin n))
        exact ⟨hF,hF,Fin.elim0, mem_filter.mpr ⟨mem_univ _,fun i => Fin.elim0 i⟩,
          Fin.elim0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), by ext x y; simp [pairGraph,iSup_adj]⟩
    rw [h, card_singleton]
    rfl
  · rw [if_neg hz]
    by_cases hn : k ≤ n
    · rw [if_pos hn]
      exact good_plan_sum hn
    · rw [if_neg hn, Q4Count]
      have he : (graphUniverse (Fin n)).powerset.filter (IsQ4Union k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro F h
        obtain ⟨hF,S,hS,T,hT,_,_⟩ := (mem_filter.mp h).2
        let i : Fin k := ⟨n, by omega⟩
        have hi := (mem_filter.mp hS).2 i
        have hn' : (S i).card = 0 := by simpa [i] using hi
        obtain ⟨x,hx⟩ := (hT i).2.connected.nonempty
        rw [card_eq_zero.mp hn'] at hx
        exact notMem_empty x hx
      rw [he]
      rfl

end Distinct

namespace Union

open SimpleGraph EdgeDisjointUnion ColorCappedForests Polynomial

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem uncolored_pack {k : ℕ} (G : SimpleGraph V) :
    (∃ F : Fin k → SimpleGraph V, ColorCappedForests.ValidForests G (fun _ => ⊤) F ∧ G = ⨆ i, F i) ↔
      ∀ S : Finset V, (G.induce (S : Set V)).edgeSet.ncard ≤ k * (S.card - 1) := by
  classical
  constructor
  · rintro ⟨F,hF,hG⟩ S
    have he : G.induce (S : Set V) = ⨆ i, (F i).induce (S : Set V) := by
      ext x y
      change G.Adj x.val y.val ↔ _
      rw [hG, iSup_adj, iSup_adj]
      rfl
    rw [he, Graph.card_iSup]
    · calc
        _ ≤ ∑ _i : Fin k, (S.card - 1) := sum_le_sum fun i _ => by
          have h := Packing.forest_bound _ ((hF.1 i).2.induce (S : Set V))
          rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
          exact h
        _ = _ := by simp
    · intro i j hij
      exact SimpleGraph.disjoint_left.mpr fun x y hx hy =>
        SimpleGraph.disjoint_left.mp (hF.2 hij) x.val y.val hx hy
  · intro h
    apply (Packing.colored_pack G (fun _ => ⊤)).mpr
    intro f
    let Q := profiled G (fun _ => ⊤) f
    let q (x : V) (i : Fin k) := f i x
    have hq (x y : V) (hxy : Q.Adj x y) : q x = q y := by
      funext i
      exact hxy.2 i (by simpa only [top_adj] using hxy.1.ne)
    rw [show (profiled G (fun _ => ⊤) f).edgeSet.ncard = Q.edgeSet.ncard by rfl,
      Packing.label_count Q q hq]
    have hs (j : Fin k → V) :
        (Q.induce {x | q x = j}).edgeSet.ncard ≤ k * (Nat.card ↑({x | q x = j} : Set V) - 1) := by
      let S : Finset V := {x | q x = j}
      have he : (S : Set V) = {x | q x = j} := by ext x; simp [S]
      rw [← he, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have hle : Q.induce (S : Set V) ≤ G.induce (S : Set V) := fun _ _ hh => hh.1
      exact (Set.ncard_le_ncard (edgeSet_mono hle)).trans (h S)
    calc
      _ ≤ ∑ j ∈ univ.image q, k * (Nat.card ↑({x | q x = j} : Set V) - 1) :=
        sum_le_sum fun j _ => hs j
      _ = k * (Nat.card V - (univ.image q).card) := by rw [← mul_sum, Packing.label_budget]
      _ = ∑ _i : Fin k, (Nat.card V - (univ.image q).card) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have he : (univ.image q).image (fun t => t i) = univ.image (f i) := by
          rw [image_image]
          rfl
        have hh := card_image_le (s := univ.image q) (f := fun t => t i)
        rw [he] at hh
        exact Nat.sub_le_sub_left hh _

private theorem hasTrees_iff {k : ℕ} {F : Finset (V × V)} (hF : F ⊆ graphUniverse V)
    (hn : 0 < Fintype.card V) (he : F.card = k * (Fintype.card V - 1)) :
    HasKTrees k F ↔ ∀ S : Finset V, (internalEdges F S).card ≤ k * (S.card - 1) := by
  classical
  let G := pairGraph F hF
  have hd (S : Finset V) : (G.induce (S : Set V)).edgeSet.ncard = (internalEdges F S).card := by
    rw [Graph.ncard_induce, Graph.pairs_pairGraph hF]
  simp_rw [← hd]
  rw [← uncolored_pack]
  constructor
  · rintro ⟨_,T,hT,hG,hpair⟩
    exact ⟨T,⟨fun i => ⟨le_inf (hT i).1 le_top,(hT i).2.isAcyclic⟩,hpair⟩,hG⟩
  · rintro ⟨T,hT,hG⟩
    have hb i := Packing.forest_bound (T i) (hT.1 i).2
    simp only [Nat.card_eq_fintype_card] at hb
    have hs := Graph.card_iSup T hT.2
    rw [← hG, Graph.ncard_pairGraph hF, he, ← show
      (∑ _i : Fin k, (Fintype.card V - 1)) = k * (Fintype.card V - 1) by simp] at hs
    have eh (i : Fin k) : (T i).edgeSet.ncard = Fintype.card V - 1 := by
      by_contra hne
      exact (ne_of_lt (sum_lt_sum (fun j _ => hb j)
        ⟨i,mem_univ _,lt_of_le_of_ne (hb i) hne⟩)) hs.symm
    have : Nonempty V := Fintype.card_pos_iff.mp hn
    refine ⟨hF,T,fun i => ⟨(hT.1 i).1.trans inf_le_left, ?_⟩,hG,hT.2⟩
    apply maximal_isAcyclic_iff_isTree.mp
    refine ⟨(hT.1 i).2,fun H hH hle => ?_⟩
    by_contra hc
    have hlt := Set.ncard_lt_ncard (edgeSet_strict_mono (lt_of_le_of_ne hle (fun h => hc h.ge)))
    have hh := Packing.forest_bound H hH
    rw [Nat.card_eq_fintype_card] at hh
    have hi := eh i
    omega

private theorem universe_card (V : Type*) [Fintype V] [LinearOrder V] :
    (graphUniverse V).card = (Fintype.card V).choose 2 := by
  classical
  have h : Graph.pairs (⊤ : SimpleGraph V) = graphUniverse V := by
    ext ⟨x,y⟩
    simp only [Graph.pairs_mem, Graph.universe_mem, top_adj]
    exact and_iff_left_of_imp LT.lt.ne
  rw [← h, ← Graph.ncard_pairs, Set.ncard_eq_toFinset_card']
  exact card_edgeFinset_top_eq_card_choose_two

private theorem inside_card (S : Finset V) : (inside S).card = S.card.choose 2 := by
  classical
  let e : (S × S) ↪ V × V := (Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _)
  have he : (graphUniverse S).map e = inside S := by
    ext ⟨x,y⟩
    simp only [inside, mem_filter, Graph.universe_mem, mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,hab,h⟩
      change (a.val,b.val) = (x,y) at h
      cases h
      exact ⟨hab,a.2,b.2⟩
    · rintro ⟨h,hx,hy⟩
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩),h,rfl⟩
  rw [← he, card_map, universe_card, Fintype.card_coe]

private theorem internal_bound {F : Finset (V × V)} (hF : F ⊆ graphUniverse V) (S : Finset V) :
    (internalEdges F S).card ≤ S.card.choose 2 := by
  rw [← inside_card S]
  exact card_mono (fun e he => mem_filter.mpr ⟨hF (mem_filter.mp he).1,(mem_filter.mp he).2⟩)

private theorem choose_mul_le {r k : ℕ} (h : r ≤ 2*k) :
    r.choose 2 ≤ k * (r-1) := by
  rw [Nat.choose_two_right]
  have hh := Nat.mul_le_mul_right (r-1) h
  rw [Nat.mul_assoc] at hh
  omega

private theorem mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
  rw [Nat.choose_two_right]
  have hd : 2 ∣ n * (n-1) := by
    rcases Nat.even_or_odd n with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact dvd_mul_of_dvd_left ⟨a,by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨a,by omega⟩ _
  omega

private theorem incident_split (E : Finset (V × V)) (S : Finset V) :
    (incident E S).card + (internalEdges E Sᶜ).card = E.card := by
  rw [incident, internalEdges, ← card_filter_add_card_filter_not
    (s := E) (p := fun e : V × V => e.1 ∈ S ∨ e.2 ∈ S)]
  congr 1
  apply congrArg Finset.card
  ext e
  simp

private theorem complete_incident (v : V) (S : Finset V) (hv : v ∉ S) :
    ((incident (graphUniverse V) {v}) ∩ incident (graphUniverse V) S).card = S.card := by
  classical
  symm
  refine card_bij (fun w _ => link v w) ?_ ?_ ?_
  · intro w hw
    have hn : v ≠ w := fun h => hv (h ▸ hw)
    rcases hn.lt_or_gt with hl | hl
    · simp [link, hl, incident, Graph.universe_mem, hw]
    · simp [link, hl.not_gt, hl, incident, Graph.universe_mem, hw]
  · intro a ha b hb he
    have hna : v ≠ a := fun h => hv (h ▸ ha)
    have hnb : v ≠ b := fun h => hv (h ▸ hb)
    unfold link at he
    split at he <;> split at he <;> simp_all
  · rintro ⟨x,y⟩ he
    have hh := mem_inter.mp he
    have ha := mem_filter.mp hh.1
    have hb := mem_filter.mp hh.2
    have hlt := (Graph.universe_mem _).mp ha.1
    simp only [mem_singleton] at ha
    rcases ha.2 with rfl | rfl
    · exact ⟨y,hb.2.resolve_left hv, by simp [link,hlt]⟩
    · exact ⟨x,hb.2.resolve_right hv, by simp [link,hlt.not_gt]⟩

private theorem degree_complete (v : V) :
    (incident (graphUniverse V) {v}).card = Fintype.card V - 1 := by
  classical
  have h := complete_incident v ({v}ᶜ : Finset V) (by simp)
  have he : (incident (graphUniverse V) {v}) ∩ incident (graphUniverse V) {v}ᶜ =
      incident (graphUniverse V) {v} := by
    apply inter_eq_left.mpr
    intro e he
    obtain ⟨hg,hm⟩ := mem_filter.mp he
    have hn := (Graph.universe_mem _).mp hg |>.ne
    simp only [mem_singleton] at hm
    rcases hm with h | h
    · exact mem_filter.mpr ⟨hg,Or.inr (by simpa [← h] using hn.symm)⟩
    · exact mem_filter.mpr ⟨hg,Or.inl (by simpa [← h] using hn)⟩
  rw [he, card_compl, card_singleton] at h
  exact h

private theorem degree_present {U : Finset (V × V)} (hU : U ⊆ graphUniverse V) (v : V) :
    (incident (present U) {v}).card + (incident U {v}).card = Fintype.card V - 1 := by
  rw [← degree_complete v]
  have hh : incident (present U) {v} = incident (graphUniverse V) {v} \ incident U {v} := by
    ext e
    simp only [incident, present, mem_filter, mem_sdiff]
    tauto
  rw [hh, card_sdiff_add_card_eq_card]
  exact fun e he => mem_filter.mpr ⟨hU (mem_filter.mp he).1,(mem_filter.mp he).2⟩

omit [Fintype V] in
private theorem incident_union (F : Finset (V × V)) (A B : Finset V) :
    incident F (A ∪ B) = incident F A ∪ incident F B := by
  ext e
  simp only [incident, mem_filter, mem_union]
  tauto

omit [Fintype V] in
private theorem incident_mono {F G : Finset (V × V)} (h : F ⊆ G) (A : Finset V) :
    incident F A ⊆ incident G A :=
  fun _ he => mem_filter.mpr ⟨h (mem_filter.mp he).1,(mem_filter.mp he).2⟩

omit [Fintype V] in
private theorem incident_insert_eq {F : Finset (V × V)} (v : V) (S : Finset V) :
    (incident F (insert v S)).card + ((incident F {v}) ∩ incident F S).card =
      (incident F {v}).card + (incident F S).card := by
  simpa only [← incident_union, singleton_union] using
    card_union_add_card_inter (incident F {v}) (incident F S)

private theorem incident_iff_density {k : ℕ} {U : Finset (V × V)}
    (hcard : (present U).card = k * (Fintype.card V - 1)) :
    arboricityTest k U ↔ ∀ S : Finset V, S ≠ univ →
      k*S.card ≤ (incident (present U) S).card := by
  classical
  have he (S : Finset V) (hs : S ≠ univ) :
      (internalEdges (present U) Sᶜ).card ≤ k * (Sᶜ.card - 1) ↔
        k * S.card ≤ (incident (present U) S).card := by
    have hn : S.card < Fintype.card V := (card_univ (α := V) ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hs⟩))
    have hsum := incident_split (present U) S
    have hmul : k*(Fintype.card V-1) = k*(Sᶜ.card-1) + k*S.card := by
      rw [← mul_add]
      congr 1
      rw [card_compl]
      omega
    rw [hcard, hmul] at hsum
    omega
  constructor
  · intro h S hs
    exact (he S hs).mp (h Sᶜ (mem_powerset.mpr (subset_univ _))
      (by rw [card_compl]; have := (card_univ (α := V) ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hs⟩)); omega))
  · intro h R _ hr
    have hne : Rᶜ ≠ univ := by
      intro hh
      have hc := congrArg Finset.card hh
      rw [card_compl, card_univ] at hc
      have hle := card_le_univ R
      omega
    simpa only [compl_compl] using (he Rᶜ hne).mpr (h Rᶜ hne)

-- An unmarked vertex can be removed from a failing set without repairing its deficit.
private theorem restricted_iff {k d : ℕ} {U : Finset (V × V)}
    (hn : Fintype.card V = 2*k+d) (hd : 2 ≤ d)
    (hcard : (present U).card = k * (Fintype.card V - 1)) :
    arboricityTest k U ↔ passRestricted k d U (mark k d U) := by
  classical
  have hauto (S : Finset V) (hs : S ≠ univ) (hc : d ≤ S.card) :
      k*S.card ≤ (incident (present U) S).card := by
    have hh := incident_split (present U) S
    have hs' : S.card < Fintype.card V := (card_univ (α := V) ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hs⟩))
    have hc' : Sᶜ.card ≤ 2*k := by rw [card_compl]; omega
    have hbound := (internal_bound (sdiff_subset : present U ⊆ graphUniverse V) Sᶜ).trans
      (choose_mul_le hc')
    have hmul : k*(Fintype.card V-1) = k*(Sᶜ.card-1) + k*S.card := by
      rw [← mul_add]
      congr 1
      rw [card_compl]
      omega
    rw [hcard, hmul] at hh
    change (internalEdges (present U) Sᶜ).card ≤ k * (Sᶜ.card - 1) at hbound
    omega
  rw [incident_iff_density hcard]
  constructor
  · intro h S _ _ hs
    apply h S
    intro he
    rw [he, card_univ, hn] at hs
    omega
  · intro hp S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hs
      by_cases hs' : d ≤ S.card
      · exact hauto S hs hs'
      · by_cases hzero : S = ∅
        · simp [hzero]
        · by_cases hsub : S ⊆ mark k d U
          · exact hp S (mem_powerset.mpr hsub) (card_pos.mpr (nonempty_iff_ne_empty.mpr hzero)) (by omega)
          · obtain ⟨v,hv,hv'⟩ := not_subset.mp hsub
            let A := S.erase v
            have hA : A ⊂ S := erase_ssubset hv
            have hAu : A ≠ univ := fun h => hs (eq_of_subset_of_card_le (subset_univ _) (card_mono (h ▸ hA.subset)))
            have hgood := ih A hA hAu
            have hav : v ∉ A := notMem_erase _ _
            have hcnt : A.card + 1 = S.card := by
              rw [show A.card = S.card - 1 from card_erase_of_mem hv]
              have := card_pos.mpr (show S.Nonempty from ⟨v,hv⟩)
              omega
            have hins : insert v A = S := insert_erase hv
            have hc := incident_insert_eq (F := present U) v A
            rw [hins] at hc
            have hle := card_mono (inter_subset_inter
              (incident_mono (sdiff_subset : present U ⊆ graphUniverse V) {v})
              (incident_mono (sdiff_subset : present U ⊆ graphUniverse V) A))
            rw [complete_incident v A hav] at hle
            change ((incident (present U) {v}) ∩ incident (present U) A).card ≤ A.card at hle
            have hm : ¬ (incident (present U) {v}).card + 3 ≤ k+d := by
              simpa [mark] using hv'
            rw [← hcnt, mul_add, mul_one]
            omega


private theorem sum_incident {E : Finset (V × V)} (hE : E ⊆ graphUniverse V) (S : Finset V) :
    (∑ v ∈ S, (incident E {v}).card) = (incident E S).card + (internalEdges E S).card := by
  classical
  have h (p : V × V → Prop) [DecidablePred p] :
      (E.filter p).card = ∑ e ∈ E, if p e then (1 : ℕ) else 0 := by rw [← sum_filter]; simp
  simp only [incident, internalEdges, h]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hn := (Graph.universe_mem e).mp (hE he) |>.ne
  simp only [mem_singleton]
  have hh (v : V) : (if e.1 = v ∨ e.2 = v then (1 : ℕ) else 0) =
      (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0) := by
    by_cases h₁ : v = e.1
    · subst v
      simp [hn]
    · by_cases h₂ : v = e.2
      · subst v
        simp [hn.symm]
      · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]
  simp only [hh, sum_add_distrib, sum_ite_eq']
  by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;> simp [h₁,h₂]

private def kindOf (k d a : ℕ) : Kind d :=
  if h : k ≤ a ∧ a - k < d-2 then some ⟨a-k,h.2⟩ else none

private theorem kind_iff {k d a : ℕ} (hd : 2 ≤ d) (hm : a + 3 ≤ k+d) (c : Kind d) :
    kindMatches k d c a ↔ c = kindOf k d a := by
  unfold kindOf
  by_cases h : k ≤ a
  · have h' : a-k < d-2 := by omega
    rw [dif_pos (show k ≤ a ∧ a-k < d-2 from ⟨h,h'⟩)]
    cases c with
    | none => simp [kindMatches, not_lt.mpr h]
    | some j =>
      simp only [kindMatches, Option.some.injEq, Fin.ext_iff]
      omega
  · have h' : ¬ (k ≤ a ∧ a-k < d-2) := fun hh => h hh.1
    simp only [dif_neg h']
    cases c with
    | none => simp [kindMatches, Nat.lt_of_not_ge h]
    | some j => simp only [kindMatches, reduceCtorEq, iff_false]; omega

private theorem kind_mark {k d a : ℕ} (hd : 2 ≤ d) {c : Kind d} (hc : kindMatches k d c a) :
    a+3 ≤ k+d := by
  cases c with
  | none => change a < k at hc; omega
  | some j => change a = k+j.val at hc; have := j.isLt; omega

private theorem local_pass_eq {k d : ℕ} {U : Finset (V × V)} {A T : Finset V}
    (hd : 2 ≤ d) (hA : A ⊆ T) {c : T → Kind d}
    (hc : ∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card) :
    localPass d T (U ∩ inside T) c A ↔ passRestricted k d U A := by
  classical
  have bad (v : T) : (c v = none) ↔ (incident (present U) {v.val}).card < k := by
    specialize hc v
    cases h : c v with
    | none => simpa [h, kindMatches] using hc
    | some j =>
      rw [h] at hc
      change _ = k+j.val at hc
      simp [hc]
  have calc_ineq (S : Finset V) (hS : S ⊆ A) (hv : ∀ v : T, v.val ∈ A → c v ≠ none) :
      (inside S \ (U ∩ inside T)).card ≤
        (∑ v : T, if v.val ∈ S then surplus (c v) else 0) ↔
          k*S.card ≤ (incident (present U) S).card := by
    have hi : inside S \ (U ∩ inside T) = internalEdges (present U) S := by
      ext e
      simp only [inside, internalEdges, present, mem_sdiff, mem_inter, mem_filter]
      constructor
      · rintro ⟨⟨hg,h₁,h₂⟩,hn⟩
        exact ⟨⟨hg, fun hu => hn ⟨hu,hg,hA (hS h₁),hA (hS h₂)⟩⟩,h₁,h₂⟩
      · rintro ⟨⟨hg,hn⟩,h₁,h₂⟩
        exact ⟨⟨hg,h₁,h₂⟩,fun hu => hn hu.1⟩
    have hsum := sum_incident (sdiff_subset : present U ⊆ graphUniverse V) S
    have hsum' : (∑ v ∈ S, (incident (present U) {v}).card) =
        ∑ v : T, if v.val ∈ S then (incident (present U) {v.val}).card else 0 := by
      rw [← sum_filter]
      symm
      refine sum_bij (fun v _ => v.val) (fun v hv => (mem_filter.mp hv).2)
        (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      exact fun v hv => ⟨⟨v,hA (hS hv)⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
    have hdeg (v : T) (hvs : v.val ∈ S) :
        (incident (present U) {v.val}).card = k + surplus (c v) := by
      have hh := hc v
      cases h : c v with
      | none => exact (hv v (hS hvs) h).elim
      | some j => simpa only [h, kindMatches, surplus] using hh
    have hh : (∑ v : T, if v.val ∈ S then (incident (present U) {v.val}).card else 0) =
        k*S.card + ∑ v : T, if v.val ∈ S then surplus (c v) else 0 := by
      simp only [← sum_filter]
      rw [← show (∑ _v ∈ (univ : Finset T).filter (fun v => v.val ∈ S), k) = k*S.card by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        exact card_bij (fun v _ => v.val) (fun v hv => (mem_filter.mp hv).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun v hv =>
            ⟨⟨v,hA (hS hv)⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩), ← sum_add_distrib]
      exact sum_congr rfl fun v hv => hdeg v (mem_filter.mp hv).2
    change (∑ v ∈ S, (incident (present U) {v}).card) =
      (incident (present U) S).card + (internalEdges (present U) S).card at hsum
    rw [hsum', hh] at hsum
    rw [hi]
    omega
  constructor
  · rintro ⟨hv,h⟩ S hS hs hsd
    exact (calc_ineq S (mem_powerset.mp hS) hv).mp (h S hS hs hsd)
  · intro hp
    have hv (v : T) (hva : v.val ∈ A) : c v ≠ none := by
      intro hn
      have hh := hp {v.val} (mem_powerset.mpr (singleton_subset_iff.mpr hva))
        (by simp) (by simp; omega)
      rw [card_singleton, mul_one] at hh
      exact (not_lt_of_ge hh) ((bad v).mp hn)
    exact ⟨hv,fun S hS hs hsd => (calc_ineq S (mem_powerset.mp hS) hv).mpr (hp S hS hs hsd)⟩


private theorem binomial_expand {E : Type*} [DecidableEq E] (B : Finset E) (ok : ℕ → Prop)
    [DecidablePred ok] :
    binomialBlock B.card ok = ∑ R ∈ B.powerset, if ok R.card then (X : ℤ[X])^R.card else 0 := by
  rw [sum_powerset_apply_card (fun b => if ok b then (X : ℤ[X])^b else 0), binomialBlock]
  apply sum_congr rfl
  intro b _
  split <;> simp [nsmul_eq_mul]

private theorem binomial_true (m : ℕ) :
    binomialBlock m (fun _ => True) = (1+X : ℤ[X])^m := by
  classical
  have hc : (univ : Finset (Fin m)).card = m := by simp
  rw [← hc, binomial_expand]
  simp only [if_true]
  rw [← show (∏ _ : Fin m, (1+X : ℤ[X])) = (1+X : ℤ[X])^(univ : Finset (Fin m)).card by simp,
    prod_one_add]
  simp

private theorem fiber_product {E J : Type*} [DecidableEq E] [DecidableEq J] [Fintype J]
    (tag : E → J) (B : Finset E) (ok : J → ℕ → Prop) [DecidableRel ok] :
    (∏ j, binomialBlock (fiber tag B j).card (ok j)) =
      ∑ R ∈ eligible tag B ok, (X : ℤ[X])^R.card := by
  classical
  have hprod (j : J) : binomialBlock (fiber tag B j).card (ok j) =
      ∑ R ∈ locals tag B ok j, (X : ℤ[X])^R.card := by
    rw [binomial_expand, locals, sum_filter]
  simp only [hprod, prod_univ_sum]
  let S := Fintype.piFinset (locals tag B ok)
  change (∑ f ∈ S, ∏ j, (X : ℤ[X])^(f j).card) = _
  have good (f : J → Finset E) (hf : f ∈ S) (j : J) :
      f j ⊆ fiber tag B j ∧ ok j (f j).card := by
    simpa only [locals, mem_filter, mem_powerset] using (Fintype.mem_piFinset.mp hf j)
  let joined (f : J → Finset E) := univ.biUnion f
  have hsplit (f : J → Finset E) (hf : f ∈ S) (j : J) :
      fiber tag (joined f) j = f j := by
    ext e
    simp only [fiber, joined, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,hi⟩,h⟩
      have hh := (mem_filter.mp ((good f hf i).1 hi)).2
      rwa [← h, hh]
    · intro h
      exact ⟨⟨j,h⟩,(mem_filter.mp ((good f hf j).1 h)).2⟩
  refine sum_bij (fun f _ => joined f) ?_ ?_ ?_ ?_
  · intro f hf
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,fun j => ?_⟩
    · intro e he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      exact (mem_filter.mp ((good f hf j).1 hj)).1
    · rw [hsplit f hf j]
      exact (good f hf j).2
  · intro f hf g hg h
    funext j
    rw [← hsplit f hf j, ← hsplit g hg j, h]
  · intro R hR
    obtain ⟨hsub,hok⟩ := mem_filter.mp hR
    refine ⟨fiber tag R,Fintype.mem_piFinset.mpr (fun j => mem_filter.mpr
      ⟨mem_powerset.mpr (fun e he => mem_filter.mpr ⟨mem_powerset.mp hsub (mem_filter.mp he).1,
        (mem_filter.mp he).2⟩),hok j⟩),?_⟩
    ext e
    simp [joined, fiber]
  · intro f hf
    rw [prod_pow_eq_pow_sum]
    change _ = X ^ (univ.biUnion f).card
    rw [card_biUnion]
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    exact hij ((mem_filter.mp ((good f hf i).1 hi)).2.symm.trans
      (mem_filter.mp ((good f hf j).1 hj)).2)

private theorem row_some {T : Finset V} {v : T} {e : V × V}
    (he : e ∈ graphUniverse V \ inside T) :
    rowTag T e = some v ↔ e.1 = v.val ∨ e.2 = v.val := by
  have hg := (mem_sdiff.mp he).1
  have hn := (mem_sdiff.mp he).2
  unfold rowTag
  split
  · rename_i h
    have hn' : e.2 ∉ T := fun hm => hn (mem_filter.mpr ⟨hg,h,hm⟩)
    simp only [Option.some.injEq]
    exact ⟨fun h' => Or.inl (congrArg Subtype.val h'), fun h' =>
      h'.elim (fun hh => Subtype.ext hh) (fun hh => (hn' (hh ▸ v.2)).elim)⟩
  · rename_i hn'
    split
    · simp only [Option.some.injEq]
      exact ⟨fun h' => Or.inr (congrArg Subtype.val h'), fun h' =>
        h'.elim (fun hh => (hn' (hh ▸ v.2)).elim) (fun hh => Subtype.ext hh)⟩
    · rename_i hn''
      exact ⟨(fun h => by cases h), fun h => h.elim (fun h => (hn' (h ▸ v.2)).elim)
        (fun h => (hn'' (h ▸ v.2)).elim)⟩

private theorem row_degree {T : Finset V} {v : T} {U : Finset (V × V)}
    (hU : U ⊆ graphUniverse V) :
    (incident (U ∩ inside T) {v.val}).card + (fiber (rowTag T) (U \ inside T) (some v)).card =
      (incident U {v.val}).card := by
  have he : fiber (rowTag T) (U \ inside T) (some v) =
      (incident U {v.val}) \ incident (U ∩ inside T) {v.val} := by
    ext e
    simp only [fiber, incident, mem_filter, mem_sdiff, mem_inter, mem_singleton]
    constructor
    · rintro ⟨⟨hu,hn⟩,ht⟩
      exact ⟨⟨hu,(row_some (mem_sdiff.mpr ⟨hU hu,hn⟩)).mp ht⟩,fun h => hn h.1.2⟩
    · rintro ⟨⟨hu,hv⟩,hn⟩
      have hi : e ∉ inside T := fun hh => hn ⟨⟨hu,hh⟩,hv⟩
      exact ⟨⟨hu,hi⟩,(row_some (mem_sdiff.mpr ⟨hU hu,hi⟩)).mpr hv⟩
  rw [he, add_comm, card_sdiff_add_card_eq_card]
  exact incident_mono inter_subset_left _

private theorem row_card_some (T : Finset V) (v : T) :
    (fiber (rowTag T) (graphUniverse V \ inside T) (some v)).card =
      Fintype.card V - T.card := by
  classical
  have he : fiber (rowTag T) (graphUniverse V \ inside T) (some v) =
      (incident (graphUniverse V) {v.val}) ∩ incident (graphUniverse V) Tᶜ := by
    ext e
    simp only [fiber, incident, mem_filter, mem_sdiff, mem_inter, mem_singleton, mem_compl, inside]
    constructor
    · rintro ⟨⟨he,hn⟩,ht⟩
      have hh := (row_some (mem_sdiff.mpr ⟨he,by simpa only [inside,mem_filter] using hn⟩)).mp ht
      exact ⟨⟨he,hh⟩,he,by tauto⟩
    · rintro ⟨⟨he,hv⟩,_,hc⟩
      have hn : e ∉ inside T := by
        simp only [inside, mem_filter]
        tauto
      exact ⟨⟨he,by simpa only [inside,mem_filter] using hn⟩,
        (row_some (mem_sdiff.mpr ⟨he,hn⟩)).mpr hv⟩
  rw [he, complete_incident _ _ (by simp [v.2]), card_compl]

private theorem row_card_none (T : Finset V) :
    (fiber (rowTag T) (graphUniverse V \ inside T) none).card =
      (Fintype.card V - T.card).choose 2 := by
  have he : fiber (rowTag T) (graphUniverse V \ inside T) none = inside Tᶜ := by
    ext e
    unfold fiber inside rowTag
    simp only [mem_filter, mem_sdiff, mem_compl]
    by_cases h₁ : e.1 ∈ T <;> by_cases h₂ : e.2 ∈ T <;> simp [h₁,h₂]
  rw [he, inside_card, card_compl]

private theorem row_ok {k d : ℕ} {T : Finset V} {U : Finset (V × V)}
    (hU : U ⊆ graphUniverse V) (c : T → Kind d) :
    (∀ j, rowAllow k d T (U ∩ inside T) c j (fiber (rowTag T) (U \ inside T) j).card) ↔
      ∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card := by
  have he (v : T) :
      rowAllow k d T (U ∩ inside T) c (some v) (fiber (rowTag T) (U \ inside T) (some v)).card ↔
        kindMatches k d (c v) (incident (present U) {v.val}).card := by
    simp only [rowAllow, row_degree hU]
    have hh := degree_present hU v.val
    have hdeg : Fintype.card V - 1 - (incident U {v.val}).card =
        (incident (present U) {v.val}).card := by omega
    rw [hdeg]
  constructor
  · exact fun h v => (he v).mp (h (some v))
  · intro h j
    cases j with
    | none => trivial
    | some v => exact (he v).mpr (h v)


private noncomputable def rowCoeff (k d D : ℕ) (T : Finset V) (F : Finset (V × V))
    (c : T → Kind d) : ℤ := by
  classical
  exact ((X : ℤ[X])^F.card * ∏ j, binomialBlock
    (fiber (rowTag T) (graphUniverse V \ inside T) j).card (rowAllow k d T F c j)).coeff D

private theorem rowCoeff_count {k d D : ℕ} {T : Finset V} {F : Finset (V × V)}
    (hF : F ⊆ inside T) (c : T → Kind d) :
    rowCoeff k d D T F c =
      ∑ U ∈ (graphUniverse V).powersetCard D,
        if U ∩ inside T = F ∧ ∀ v : T,
          kindMatches k d (c v) (incident (present U) {v.val}).card then 1 else 0 := by
  classical
  unfold rowCoeff
  rw [fiber_product, mul_sum, finsetSum_coeff]
  simp only [← pow_add, coeff_X_pow, sum_indicator]
  apply congrArg (fun a : ℕ => (a : ℤ))
  refine card_bij' (fun R _ => F ∪ R) (fun U _ => U \ inside T) ?_ ?_ ?_ ?_
  · intro R hR
    obtain ⟨hR,hcard⟩ := mem_filter.mp hR
    obtain ⟨hr,hok⟩ := mem_filter.mp hR
    have hr' := mem_powerset.mp hr
    have hu : F ∪ R ⊆ graphUniverse V :=
      union_subset (hF.trans (filter_subset _ _)) (hr'.trans sdiff_subset)
    have hdis : Disjoint F R := Finset.disjoint_left.mpr fun e he hf =>
      (mem_sdiff.mp (hr' hf)).2 (hF he)
    have hf : (F ∪ R) ∩ inside T = F := by
      ext e
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨h,hi⟩ => h.elim id (fun hr => ((mem_sdiff.mp (hr' hr)).2 hi).elim),
        fun h => ⟨Or.inl h,hF h⟩⟩
    have hs : (F ∪ R) \ inside T = R := by
      ext e
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨h,hn⟩ => h.resolve_left (fun hf => hn (hF hf)),
        fun h => ⟨Or.inr h,(mem_sdiff.mp (hr' h)).2⟩⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hu,?_⟩,hf,?_⟩
    · rw [card_union_of_disjoint hdis]
      exact hcard.symm
    · apply (row_ok hu c).mp
      rw [hf,hs]
      exact hok
  · intro U hU
    obtain ⟨hU,hf,hc⟩ := mem_filter.mp hU
    obtain ⟨hu,hcard⟩ := mem_powersetCard.mp hU
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff_left _ hu), ?_⟩, ?_⟩
    · have hh := (row_ok hu c).mpr hc
      rwa [hf] at hh
    · rw [← hf, card_inter_add_card_sdiff, hcard]
  · intro R hR
    have hr := mem_powerset.mp (mem_filter.mp (mem_filter.mp hR).1).1
    ext e
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨h,hn⟩ => h.resolve_left (fun hf => hn (hF hf)),
      fun h => ⟨Or.inr h,(mem_sdiff.mp (hr h)).2⟩⟩
  · intro U hU
    rw [← (mem_filter.mp hU).2.1, union_comm, sdiff_union_inter]

private theorem delta_sum {A : Type*} [DecidableEq A] (g : Finset A → ℤ) (S : Finset A) :
    (∑ T ∈ S.powerset, delta g T) = g S := by
  classical
  unfold delta
  have hs (T : Finset A) (hT : T ∈ S.powerset) :
      (∑ B ∈ T.powerset, (-1 : ℤ)^(T.card - B.card) * g B) =
        ∑ B ∈ S.powerset, if B ⊆ T then (-1 : ℤ)^(T.card - B.card) * g B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h.trans (mem_powerset.mp hT),h⟩,And.right⟩
  rw [sum_congr rfl hs, sum_comm]
  have ha (B : Finset A) (hB : B ∈ S.powerset) :
      (∑ T ∈ S.powerset, if B ⊆ T then (-1 : ℤ)^(T.card - B.card) * g B else 0) =
        if B = S then g S else 0 := by
    rw [← sum_filter, ← sum_mul]
    have he :
        (∑ T ∈ S.powerset.filter (fun T => B ⊆ T), (-1 : ℤ)^(T.card - B.card)) =
          ∑ D ∈ (S \ B).powerset, (-1 : ℤ)^D.card := by
      refine sum_bij (fun T _ => T \ B) ?_ ?_ ?_ ?_
      · intro T ht
        exact mem_powerset.mpr (sdiff_subset_sdiff_left _ (mem_powerset.mp (mem_filter.mp ht).1))
      · intro T ht T' ht' h
        have h₁ := sdiff_union_of_subset (mem_filter.mp ht).2
        have h₂ := sdiff_union_of_subset (mem_filter.mp ht').2
        rw [← h₁, ← h₂, h]
      · intro D hD
        have hd := mem_powerset.mp hD
        refine ⟨D ∪ B,mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset (hd.trans sdiff_subset) (mem_powerset.mp hB)),subset_union_right⟩,?_⟩
        ext e
        simp only [mem_sdiff,mem_union]
        exact ⟨fun ⟨h,hn⟩ => h.resolve_right hn, fun h => ⟨Or.inl h,(mem_sdiff.mp (hd h)).2⟩⟩
      · intro T ht
        rw [card_sdiff_of_subset (mem_filter.mp ht).2]
    rw [he, alternating]
    have hh : S \ B = ∅ ↔ B = S :=
      ⟨fun h => le_antisymm (mem_powerset.mp hB) (sdiff_eq_empty_iff_subset.mp h),
        fun h => by subst B; exact sdiff_self⟩
    by_cases h : B = S
    · subst B
      rw [if_pos (show S \ S = ∅ from sdiff_self), one_mul]
      simp
    · rw [if_neg h, if_neg (mt hh.mp h), zero_mul]
  rw [sum_congr rfl ha]
  simp


-- Group the missing edge sets by their internal edges and their degree labels.
private theorem marked_sum {k d D : ℕ} (hd : 2 ≤ d) :
    markedCoeffSum V k d D =
      ∑ U ∈ (graphUniverse V).powersetCard D,
        if passRestricted k d U (mark k d U) then 1 else 0 := by
  classical
  let W := (graphUniverse V).powersetCard D
  let w (T : Finset V) (F : Finset (V × V)) (c : T → Kind d) (U : Finset (V × V)) :=
    if U ∩ inside T = F ∧ ∀ v : T,
      kindMatches k d (c v) (incident (present U) {v.val}).card
    then localWeight d T F c else 0
  have regroup (U : Finset (V × V)) (T : Finset V) :
      (∑ F ∈ (inside T).powerset, ∑ c : T → Kind d, w T F c U) =
        if T ⊆ mark k d U then delta (fun A => if passRestricted k d U A then 1 else 0) T else 0 := by
    by_cases ht : T ⊆ mark k d U
    · rw [if_pos ht]
      let F₀ := U ∩ inside T
      let c₀ (v : T) := kindOf k d (incident (present U) {v.val}).card
      have hc (v : T) (c : Kind d) :
          kindMatches k d c (incident (present U) {v.val}).card ↔ c = c₀ v :=
        kind_iff hd ((mem_filter.mp (ht v.2)).2) c
      have hw (F : Finset (V × V)) (c : T → Kind d) :
          w T F c U = if F = F₀ ∧ c = c₀ then localWeight d T F c else 0 := by
        simp only [w, hc, funext_iff, F₀, eq_comm (a := U ∩ inside T)]
      simp_rw [hw]
      rw [sum_eq_single_of_mem F₀ (mem_powerset.mpr inter_subset_right)]
      · simp only [true_and]
        rw [sum_ite_eq', if_pos (mem_univ _), localWeight, delta, delta]
        apply sum_congr rfl
        intro A hA
        have h := local_pass_eq hd (mem_powerset.mp hA) (fun v => (hc v (c₀ v)).mpr rfl)
        by_cases hp : passRestricted k d U A
        · rw [if_pos hp, if_pos (h.mpr hp)]
        · rw [if_neg hp, if_neg (mt h.mp hp)]
      · intro F _ hne
        simp [hne]
    · rw [if_neg ht]
      apply sum_eq_zero
      intro F _
      apply sum_eq_zero
      intro c _
      have hn : ¬ (∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card) := by
        intro hm
        exact ht (fun v hv => mem_filter.mpr ⟨mem_univ _,kind_mark hd (hm ⟨v,hv⟩)⟩)
      exact if_neg (fun h => hn h.2)
  calc
    markedCoeffSum V k d D =
        ∑ T ∈ (univ : Finset V).powerset, ∑ F ∈ (inside T).powerset,
          ∑ c : T → Kind d, ∑ U ∈ W, w T F c U := by
      unfold markedCoeffSum
      apply sum_congr rfl
      intro T _
      apply sum_congr rfl
      intro F hF
      apply sum_congr rfl
      intro c _
      change localWeight d T F c * rowCoeff k d D T F c = _
      rw [rowCoeff_count (mem_powerset.mp hF), mul_sum]
      refine sum_congr rfl fun U _ => ?_
      unfold w
      split <;> simp
    _ = ∑ U ∈ W, ∑ T ∈ (univ : Finset V).powerset,
          if T ⊆ mark k d U then
            delta (fun A => if passRestricted k d U A then 1 else 0) T else 0 := by
      -- Move the sum over missing edge sets past the two local choices.
      calc
        _ = ∑ T ∈ (univ : Finset V).powerset, ∑ U ∈ W,
              ∑ F ∈ (inside T).powerset, ∑ c : T → Kind d, w T F c U := by
          apply sum_congr rfl
          intro T _
          calc
            _ = ∑ F ∈ (inside T).powerset, ∑ U ∈ W, ∑ c : T → Kind d, w T F c U :=
              sum_congr rfl fun F _ => sum_comm
            _ = _ := sum_comm
        _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun U _ => sum_congr rfl fun T _ => regroup U T
    _ = _ := by
      apply sum_congr rfl
      intro U _
      rw [← sum_filter]
      have he : (univ : Finset V).powerset.filter (fun T => T ⊆ mark k d U) =
          (mark k d U).powerset := by
        ext T
        simp
      rw [he, delta_sum]

private theorem large_mark_impossible {k d : ℕ} {T : Finset V} {U : Finset (V × V)}
    (hn : Fintype.card V = 2*k+d) (hd : 2 ≤ d) (hU : U ⊆ graphUniverse V)
    (hcard : U.card = deficiency V d) (hT : T ⊆ mark k d U) :
    T.card < 3*d := by
  by_contra hh
  have hle := card_le_univ T
  have hdk : d ≤ k := by omega
  have hdeg : T.card * (k+2) ≤ ∑ v ∈ T, (incident U {v}).card := by
    rw [← show (∑ _v ∈ T, (k+2)) = T.card * (k+2) by simp only [sum_const, Nat.nsmul_eq_mul]]
    exact sum_le_sum fun v hv => by
      have hh := degree_present hU v
      have hm := (mem_filter.mp (hT hv)).2
      omega
  rw [sum_incident hU T] at hdeg
  have ha := card_mono (filter_subset _ U : incident U T ⊆ U)
  have hb := card_mono (filter_subset _ U : internalEdges U T ⊆ U)
  have hc := Nat.mul_le_mul_right (k+2) (show 3*d ≤ T.card by omega)
  have hstrict : d*(Fintype.card V-1) < (3*d)*(k+2) := by
    have hpos : d > 0 := by omega
    have hlt : Fintype.card V-1 < 3*(k+2) := by omega
    have h := Nat.mul_lt_mul_of_pos_left hlt hpos
    rwa [← Nat.mul_assoc, Nat.mul_comm d 3] at h
  change (incident U T).card ≤ U.card at ha
  change (internalEdges U T).card ≤ U.card at hb
  unfold deficiency at hcard
  omega

private theorem truncate {k d : ℕ} (hn : Fintype.card V = 2*k+d) (hd : 2 ≤ d) :
    markedCoeffSum V k d (deficiency V d) = explicitTruncatedSum V k d := by
  classical
  unfold markedCoeffSum explicitTruncatedSum
  rw [sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases ht : T.card < 3*d
  · rw [if_pos ht]
    apply sum_congr rfl
    intro F _
    apply sum_congr rfl
    intro c _
    rw [Fintype.prod_option, row_card_none, show
      binomialBlock ((Fintype.card V - T.card).choose 2) (rowAllow k d T F c none) =
        (1+X : ℤ[X])^((Fintype.card V - T.card).choose 2) from binomial_true _]
    simp only [row_card_some]
  · rw [if_neg ht]
    apply sum_eq_zero
    intro F hF
    apply sum_eq_zero
    intro c _
    change localWeight d T F c * rowCoeff k d (deficiency V d) T F c = 0
    rw [rowCoeff_count (mem_powerset.mp hF)]
    suffices hh : (∑ U ∈ (graphUniverse V).powersetCard (deficiency V d),
        if U ∩ inside T = F ∧ ∀ v : T, kindMatches k d (c v) (incident (present U) {v.val}).card
        then (1 : ℤ) else 0) = 0 by rw [hh,mul_zero]
    apply sum_eq_zero
    intro U hU
    rw [if_neg]
    intro h
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hU
    exact ht (large_mark_impossible hn hd hu hc (fun v hv =>
      mem_filter.mpr ⟨mem_univ _,kind_mark hd (h.2 ⟨v,hv⟩)⟩))

private theorem hasTrees_present {k : ℕ} {U : Finset (V × V)} (hn : 0 < Fintype.card V)
    (he : (present U).card = k*(Fintype.card V-1)) :
    HasKTrees k (present U) ↔ arboricityTest k U := by
  rw [hasTrees_iff (F := present U) sdiff_subset hn he]
  refine ⟨fun h S _ _ => h S, fun h S => ?_⟩
  by_cases hs : 0 < S.card
  · exact h S (mem_powerset.mpr (subset_univ _)) hs
  · have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this, internalEdges]

private theorem deficiency_card {n k : ℕ} (hn : 2*k ≤ n) :
    n.choose 2 = k*(n-1) + (n-2*k)*(n-1)/2 := by
  have h := mul_choose_two n
  have he : n*(n-1) = 2*(k*(n-1)) + (n-2*k)*(n-1) := by
    rw [← Nat.mul_assoc 2, ← add_mul]
    congr 1
    omega
  omega

theorem count_sk (n k : ℕ) (hn : 2 ≤ n) : (sk (Fin n) k : ℤ) =
    if n < 2*k then 0 else if n ≤ 2*k+1 then ((n.choose 2).choose (k*(n-1)) : ℤ)
      else explicitTruncatedSum (Fin n) k (n-2*k) := by
  classical
  by_cases hsmall : n < 2*k
  · rw [if_pos hsmall, sk, Fintype.card_fin]
    have hh := Nat.mul_lt_mul_of_pos_right hsmall (show 0 < n-1 by omega)
    have hc := mul_choose_two n
    rw [Nat.mul_assoc] at hh
    have h : (graphUniverse (Fin n)).powersetCard (k*(n-1)) = ∅ :=
      powersetCard_eq_empty.mpr (by rw [universe_card, Fintype.card_fin]; omega)
    rw [h]
    simp
  · rw [if_neg hsmall]
    by_cases hmid : n ≤ 2*k+1
    · rw [if_pos hmid, sk, Fintype.card_fin]
      rw [filter_eq_self.mpr]
      · rw [card_powersetCard, universe_card, Fintype.card_fin]
      · intro F hF
        obtain ⟨hF,he⟩ := mem_powersetCard.mp hF
        have he' : F.card = k*(Fintype.card (Fin n)-1) := by simpa using he
        apply (hasTrees_iff hF (by simpa using show 0 < n by omega) he').mpr
        intro S
        -- The full vertex set has exactly the prescribed number of edges.
        by_cases hSu : S = univ
        · rw [hSu, card_univ, Fintype.card_fin, ← he]
          exact card_mono (filter_subset _ _)
        · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,hSu⟩)
          rw [card_univ, Fintype.card_fin] at hlt
          exact (internal_bound hF S).trans (choose_mul_le (by omega))
    · rw [if_neg hmid]
      let d := n-2*k
      let D := deficiency (Fin n) d
      have hd : 2 ≤ d := by dsimp [d]; omega
      have hn' : Fintype.card (Fin n) = 2*k+d := by simp [d]; omega
      have hdef : (graphUniverse (Fin n)).card = k*(n-1)+D := by
        rw [universe_card, Fintype.card_fin]
        dsimp [D, deficiency, d]
        rw [Fintype.card_fin]
        exact deficiency_card (n := n) (k := k) (by omega)
      have he := marked_sum (V := Fin n) (D := D) (k := k) hd
      rw [← truncate hn' hd, he, sum_indicator, sk, Fintype.card_fin]
      apply congrArg (fun a : ℕ => (a : ℤ))
      refine card_bij' (fun F _ => present F) (fun U _ => present U) ?_ ?_ ?_ ?_
      · intro F hF
        obtain ⟨hF,ht⟩ := mem_filter.mp hF
        obtain ⟨hf,hfc⟩ := mem_powersetCard.mp hF
        have hc := card_sdiff_add_card_eq_card hf
        have hU : (present F).card = D := by change (present F).card + F.card = _ at hc; omega
        have hp : present (present F) = F := Finset.sdiff_sdiff_eq_self hf
        have ht' : HasKTrees k (present (present F)) := by rw [hp]; exact ht
        have card' : (present (present F)).card = k*(Fintype.card (Fin n)-1) := by
          rw [hp,Fintype.card_fin,hfc]
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,hU⟩,
          (restricted_iff hn' hd card').mp
            ((hasTrees_present (by simpa using show 0 < n by omega) card').mp ht')⟩
      · intro U hU
        obtain ⟨hU,hpass⟩ := mem_filter.mp hU
        obtain ⟨hu,huc⟩ := mem_powersetCard.mp hU
        have hh := card_sdiff_add_card_eq_card hu
        change (present U).card + U.card = _ at hh
        have hc : (present U).card = k*(n-1) := by omega
        have hc' : (present U).card = k*(Fintype.card (Fin n)-1) := by simpa using hc
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,hc⟩,
          (hasTrees_present (by simpa using show 0 < n by omega) hc').mpr
            ((restricted_iff hn' hd hc').mpr hpass)⟩
      · intro F hF
        exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp hF).1).1
      · intro U hU
        exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp hU).1).1

end Union
end OMA.Mo280443

theorem OMA.solution : type_of% @OMA.S_mo_280443.main :=
  ⟨OMA.Mo280443.Tuple.count_T, OMA.Mo280443.Union.count_sk, OMA.Mo280443.Tuple.count_R,
    OMA.Mo280443.Distinct.count_Q4, OMA.Mo280443.Tuple.count_F, OMA.Mo280443.Tuple.count_Gfree,
    OMA.Mo280443.Tuple.count_Gfirst⟩
