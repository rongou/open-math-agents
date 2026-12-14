import OMAStatements.S_oeis_a355997
section

open scoped BigOperators
namespace A355997

open OMA.S_oeis_a355997 (cubeGraph polyominoCount)
theorem count_eq_zero_of_cube_too_small {n d : ℕ} (h : 2 ^ d < n) :
    polyominoCount n d = 0 := by
  classical
  unfold polyominoCount
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have hcard : S.card = n := (Finset.mem_filter.mp hS).2.1
  have hbound := S.card_le_univ
  simp only [Fintype.card_fun, Fintype.card_fin] at hbound
  omega

def Valid {d : ℕ} (n : ℕ) (S : Finset (Fin d → Fin 2)) : Prop :=
  S.card = n ∧ ((cubeGraph d).induce (S : Set (Fin d → Fin 2))).Connected ∧
    ∀ i : Fin d, ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i

def Labelled (n d : ℕ) :=
  {f : Fin n ↪ (Fin d → Fin 2) //
    ((cubeGraph d).comap f).Connected ∧ ∀ i : Fin d, ∃ u v, f u i ≠ f v i}

noncomputable def cellsOf {n d : ℕ} (f : Fin n ↪ (Fin d → Fin 2)) :
    Finset (Fin d → Fin 2) :=
  Finset.univ.map f

theorem mem_cellsOf {n d : ℕ} (f : Fin n ↪ (Fin d → Fin 2)) (x : Fin d → Fin 2) :
    x ∈ cellsOf f ↔ ∃ u, f u = x := by
  simp [cellsOf]

theorem card_cellsOf {n d : ℕ} (f : Fin n ↪ (Fin d → Fin 2)) :
    (cellsOf f).card = n := by
  simp [cellsOf]

noncomputable def labelEquiv {n d : ℕ} (f : Fin n ↪ (Fin d → Fin 2)) :
    Fin n ≃ (cellsOf f : Set (Fin d → Fin 2)) :=
  Equiv.ofBijective (fun u => ⟨f u, (mem_cellsOf f (f u)).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h), by
      intro x
      obtain ⟨u, hu⟩ := (mem_cellsOf f x.val).mp x.property
      exact ⟨u, Subtype.ext hu⟩⟩

theorem label_valid_iff {n d : ℕ} (f : Fin n ↪ (Fin d → Fin 2)) :
    Valid n (cellsOf f) ↔
      ((cubeGraph d).comap f).Connected ∧ ∀ i : Fin d, ∃ u v, f u i ≠ f v i := by
  have iso : ((cubeGraph d).comap f) ≃g ((cubeGraph d).induce
      (cellsOf f : Set (Fin d → Fin 2))) :=
    ⟨labelEquiv f, Iff.rfl⟩
  simp only [Valid, card_cellsOf, true_and, iso.connected_iff, mem_cellsOf]
  constructor
  · rintro ⟨hc, hv⟩
    refine ⟨hc, fun i => ?_⟩
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := hv i
    exact ⟨u, v, huv⟩
  · rintro ⟨hc, hv⟩
    refine ⟨hc, fun i => ?_⟩
    obtain ⟨u, v, huv⟩ := hv i
    exact ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩

noncomputable def labelFromCells {n d : ℕ} {S : Finset (Fin d → Fin 2)}
    (e : Fin n ≃ (S : Set (Fin d → Fin 2))) : Fin n ↪ (Fin d → Fin 2) :=
  e.toEmbedding.trans (Function.Embedding.subtype _)

theorem cellsOf_labelFromCells {n d : ℕ} {S : Finset (Fin d → Fin 2)}
    (e : Fin n ≃ (S : Set (Fin d → Fin 2))) : cellsOf (labelFromCells e) = S := by
  ext x
  rw [mem_cellsOf]
  exact ⟨by rintro ⟨u, rfl⟩; exact (e u).property,
    fun hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩

theorem heq_equiv_cells {n d : ℕ} {S U : Finset (Fin d → Fin 2)}
    (h : S = U) (e : Fin n ≃ (S : Set (Fin d → Fin 2)))
    (f : Fin n ≃ (U : Set (Fin d → Fin 2)))
    (hef : ∀ i, (e i).1 = (f i).1) : HEq e f := by
  subst U
  exact heq_of_eq (Equiv.ext fun i => Subtype.ext (hef i))

noncomputable def labelledByCellSet (n d : ℕ) :
    Labelled n d ≃ (S : {S : Finset (Fin d → Fin 2) // Valid n S}) ×
      (Fin n ≃ (S.val : Set (Fin d → Fin 2))) where
  toFun f := ⟨⟨cellsOf f.val, (label_valid_iff f.val).mpr f.property⟩, labelEquiv f.val⟩
  invFun p := ⟨labelFromCells p.2, (label_valid_iff _).mp
    ((cellsOf_labelFromCells p.2).symm ▸ p.1.property)⟩
  left_inv f := Subtype.ext (Function.Embedding.ext fun _ => rfl)
  right_inv p := by
    have hs := cellsOf_labelFromCells p.2
    exact Sigma.ext (Subtype.ext hs) (heq_equiv_cells hs _ _ (fun _ => rfl))

noncomputable local instance labelledFintype (n d : ℕ) : Fintype (Labelled n d) := by
  classical
  unfold Labelled
  infer_instance

theorem card_labelled (n d : ℕ) :
    Fintype.card (Labelled n d) = polyominoCount n d * n.factorial := by
  classical
  have hc (S : {S : Finset (Fin d → Fin 2) // Valid n S}) :
      Fintype.card (Fin n ≃ (S.val : Set (Fin d → Fin 2))) = n.factorial := by
    have e : Fin n ≃ (S.val : Set (Fin d → Fin 2)) :=
      Fintype.equivOfCardEq (by simpa using S.property.1.symm)
    rw [Fintype.card_equiv e, Fintype.card_fin]
  rw [Fintype.card_congr (labelledByCellSet n d), Fintype.card_sigma]
  simp only [hc, Finset.sum_const, smul_eq_mul, Fintype.card_subtype, Finset.card_univ]
  congr 1
  unfold polyominoCount
  congr 1
  apply Finset.ext
  intro S
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

def SpanningTrees {V : Type} (G : SimpleGraph V) :=
  {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

noncomputable local instance treeFintype {V : Type} [Fintype V] (G : SimpleGraph V) :
    Fintype (SpanningTrees G) := by
  classical
  unfold SpanningTrees
  infer_instance

theorem spanningTree_weights {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) :
    (∑ _ : SpanningTrees G, (1 : ℚ) / Fintype.card (SpanningTrees G)) = 1 := by
  have : Nonempty (SpanningTrees G) := by
    obtain ⟨T, hsub, hT⟩ := hG.exists_isTree_le
    exact ⟨⟨T, hsub, hT⟩⟩
  have hcard : (Fintype.card (SpanningTrees G) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hcard]

theorem weighted_labelled (n d : ℕ) :
    (polyominoCount n d : ℚ) * n.factorial =
      ∑ f : Labelled n d, ∑ _ : SpanningTrees ((cubeGraph d).comap f.val),
        (1 : ℚ) / Fintype.card (SpanningTrees ((cubeGraph d).comap f.val)) := by
  have h (f : Labelled n d) :=
    spanningTree_weights ((cubeGraph d).comap f.val) f.property.1
  simp only [h, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, card_labelled, Nat.cast_mul]

def crosses {V : Type*} {d : ℕ} (f : V → Fin d → Fin 2)
    (i : Fin d) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => f u i ≠ f v i, fun _ _ => propext ne_comm⟩

theorem crosses_mk {V : Type*} {d : ℕ} (f : V → Fin d → Fin 2)
    (i : Fin d) (u v : V) : crosses f i s(u, v) ↔ f u i ≠ f v i :=
  Iff.rfl

theorem eq_of_walk_no_crossing {V : Type*} {d : ℕ}
    {f : V → Fin d → Fin 2} {i : Fin d} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (h : ∀ e ∈ p.edges, ¬crosses f i e) :
    f u i = f v i := by
  classical
  induction p with
  | nil => rfl
  | @cons u w v hadj q ih =>
    have huw : f u i = f w i := by
      have hn := h s(u, w) (by simp [SimpleGraph.Walk.edges_cons])
      simpa only [crosses_mk, not_not] using hn
    exact huw.trans (ih fun e he => h e (by simp [SimpleGraph.Walk.edges_cons, he]))

theorem exists_crossing_edge {V : Type*} {d : ℕ}
    {f : V → Fin d → Fin 2} {i : Fin d} {G : SimpleGraph V}
    (hG : G.Connected) (h : ∃ u v, f u i ≠ f v i) :
    ∃ e ∈ G.edgeSet, crosses f i e := by
  classical
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨p⟩ := hG u v
  by_contra hn
  push Not at hn
  exact huv (eq_of_walk_no_crossing p (fun e he => hn e (p.edges_subset_edgeSet he)))

theorem crossing_iff_ne_of_unique {V : Type*} {d : ℕ}
    {f : V → Fin d → Fin 2} {i : Fin d} {G : SimpleGraph V}
    {e : Sym2 V} (he : crosses f i e)
    (hu : ∀ a ∈ G.edgeSet, crosses f i a → a = e)
    {u v : V} (p : G.Walk u v) (hp : p.edges.Nodup) :
    e ∈ p.edges ↔ f u i ≠ f v i := by
  classical
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hp
    by_cases hs : crosses f i s(u, w)
    · have hea := hu _ hadj hs
      have heq : f w i = f v i := by
        by_contra hne
        exact hp.1 (hea ▸ (ih hp.2).mpr hne)
      simpa only [SimpleGraph.Walk.edges_cons, List.mem_cons, hea, heq, true_or, true_iff]
        using (crosses_mk f i u w).mp hs
    · have huw : f u i = f w i := by
        simpa only [crosses_mk, not_not] using hs
      have hne : e ≠ s(u, w) := fun h => hs (h ▸ he)
      simpa only [SimpleGraph.Walk.edges_cons, List.mem_cons, hne, false_or, huw]
        using ih hp.2

def keepAxes {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (f : V → Fin d → Fin 2) (B : Set (Fin d)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∀ i ∈ B, f u i = f v i
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i hi => (h.2 i hi).symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem reachable_keepAxes_iff {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (hG : G.Connected) (f : V → Fin d → Fin 2) (B : Set (Fin d))
    (hB : ∀ i ∈ B, ∃ e, crosses f i e ∧ ∀ a ∈ G.edgeSet, crosses f i a → a = e)
    (u v : V) :
    (keepAxes G f B).Reachable u v ↔ ∀ i ∈ B, f u i = f v i := by
  classical
  constructor
  · rintro ⟨p⟩ i hi
    apply eq_of_walk_no_crossing p
    intro e he
    revert he
    refine Sym2.inductionOn e (fun a b hab => ?_)
    have h := p.adj_of_mem_edges hab
    exact fun hc => (crosses_mk f i a b).mp hc (h.2 i hi)
  · intro h
    apply (hG u v).elim_path
    intro p
    refine ⟨p.val.transfer _ (fun e he => ?_)⟩
    revert he
    refine Sym2.inductionOn e (fun a b hab => ?_)
    refine ⟨p.val.adj_of_mem_edges hab, fun i hi => ?_⟩
    obtain ⟨e, he, hue⟩ := hB i hi
    by_contra hab'
    have hea := hue _ (p.val.adj_of_mem_edges hab) ((crosses_mk f i a b).mpr hab')
    have hne := (crossing_iff_ne_of_unique he hue p.val
      (SimpleGraph.Walk.edges_nodup_of_support_nodup p.property.support_nodup)).mp (hea ▸ hab)
    exact hne (h i hi)
section Color

variable {V : Type*} {d : ℕ} {T : SimpleGraph V} {f : V → Fin d → Fin 2}
variable (hle : T ≤ (cubeGraph d).comap f)

include hle in

theorem existsUnique_color (e : T.edgeSet) : ∃! i, crosses f i e.val := by
  obtain ⟨e, he⟩ := e
  revert he
  refine Sym2.inductionOn e (fun u v huv => ?_)
  obtain ⟨i, hi, rest⟩ := hle huv
  exact ⟨i, hi, fun j hj => by
    by_contra hji
    exact hj (rest j hji)⟩

noncomputable def color (e : T.edgeSet) : Fin d :=
  (existsUnique_color hle e).exists.choose

theorem color_eq_iff (e : T.edgeSet) (i : Fin d) :
    color hle e = i ↔ crosses f i e.val := by
  have h := (existsUnique_color hle e).exists.choose_spec
  exact ⟨fun hi => hi ▸ h, fun hi => (existsUnique_color hle e).unique h hi⟩

theorem color_surjective (hT : T.Connected) :
    Function.Surjective (color hle) ↔ ∀ i, ∃ u v, f u i ≠ f v i := by
  constructor
  · intro h i
    obtain ⟨⟨e, he⟩, hcolor⟩ := h i
    have hc := (color_eq_iff hle ⟨e, he⟩ i).mp hcolor
    change crosses f i e at hc
    exact (Sym2.inductionOn (f := fun a => crosses f i a → ∃ u v, f u i ≠ f v i)
      e (fun u v hh => ⟨u, v, hh⟩)) hc
  · intro h i
    obtain ⟨e, he, hc⟩ := exists_crossing_edge hT (h i)
    exact ⟨⟨e, he⟩, (color_eq_iff hle ⟨e, he⟩ i).mpr hc⟩
end Color
section Multiplicity

variable {E : Type*} [Fintype E] {d : ℕ}

def multOf (c : E → Fin d) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun e => c e = i).card

def repeatedAxes (c : E → Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun i => 2 ≤ multOf c i

theorem sum_multOf (c : E → Fin d) :
    ∑ i : Fin d, multOf c i = Fintype.card E := by
  exact (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

theorem multOf_pos {c : E → Fin d} (hc : Function.Surjective c) (i : Fin d) :
    0 < multOf c i := by
  obtain ⟨e, he⟩ := hc i
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩

theorem sum_excess {c : E → Fin d} (hc : Function.Surjective c) :
    (∑ i : Fin d, (multOf c i - 1)) + d = Fintype.card E := by
  have he (i : Fin d) : multOf c i - 1 + 1 = multOf c i := by
    have := multOf_pos hc i
    omega
  calc
    _ = ∑ i : Fin d, (multOf c i - 1 + 1) := by rw [Finset.sum_add_distrib]; simp
    _ = _ := by simp only [he, sum_multOf]

theorem sum_repeated {c : E → Fin d} (hc : Function.Surjective c) :
    (∑ i ∈ repeatedAxes c, multOf c i) =
      (repeatedAxes c).card + (Fintype.card E - d) := by
  have hfilter : ∑ i ∈ repeatedAxes c, (multOf c i - 1) =
      ∑ i : Fin d, (multOf c i - 1) := by
    unfold repeatedAxes
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · rfl
    · omega
  have he (i : Fin d) : multOf c i = 1 + (multOf c i - 1) := by
    have := multOf_pos hc i
    omega
  calc
    _ = ∑ i ∈ repeatedAxes c, (1 + (multOf c i - 1)) := Finset.sum_congr rfl (fun i _ => he i)
    _ = _ := by
      rw [Finset.sum_add_distrib, hfilter]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      have := sum_excess hc
      omega

theorem card_repeated_bounds {c : E → Fin d} (hc : Function.Surjective c)
    (h : Fintype.card E = d + 3) :
    1 ≤ (repeatedAxes c).card ∧ (repeatedAxes c).card ≤ 3 := by
  have hsum := sum_repeated hc
  rw [h, Nat.add_sub_cancel_left] at hsum
  have hle : (repeatedAxes c).card * 2 ≤ ∑ i ∈ repeatedAxes c, multOf c i := by
    simpa using (Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2) :
      (∑ _ ∈ repeatedAxes c, 2) ≤ ∑ i ∈ repeatedAxes c, multOf c i)
  refine ⟨?_, by omega⟩
  by_contra hn
  have hz : repeatedAxes c = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [hz] at hsum
end Multiplicity
section Construct

variable {V : Type*} {d : ℕ} (T : SimpleGraph V)

theorem reaches_one_side {T : SimpleGraph V} (hT : T.Connected) {u v : V}
    (hb : T.IsBridge s(u, v)) (r : V) :
    (T.deleteEdges {s(u, v)}).Reachable r u ↔
      ¬ (T.deleteEdges {s(u, v)}).Reachable r v := by
  classical
  have hb' := SimpleGraph.isBridge_iff.mp hb
  refine ⟨fun hu hv => hb' (hu.symm.trans hv), fun hv => ?_⟩
  by_contra hu
  exact (hT r u).elim_path (fun p =>
    (p.property.isTrail.not_mem_edges_of_not_reachable hv hb')
      (p.val.mem_edges_of_not_reachable_deleteEdges hu))

noncomputable def cutBit (r : V) (e : Sym2 V) (v : V) : ZMod 2 :=
  open scoped Classical in
  if (T.deleteEdges {e}).Reachable r v then 0 else 1

theorem cutBit_eq_of_adj_other (r : V) {u v : V} (huv : T.Adj u v)
    (e : Sym2 V) (he : s(u, v) ≠ e) : cutBit T r e u = cutBit T r e v := by
  have hn : (T.deleteEdges {e}).Adj u v :=
    SimpleGraph.deleteEdges_adj.mpr ⟨huv, fun h => he h⟩
  have iffReach : (T.deleteEdges {e}).Reachable r u ↔ (T.deleteEdges {e}).Reachable r v :=
    ⟨fun h => h.trans hn.reachable, fun h => h.trans hn.symm.reachable⟩
  classical
  by_cases h : (T.deleteEdges {e}).Reachable r u
  · rw [cutBit, if_pos h, cutBit, if_pos (iffReach.mp h)]
  · rw [cutBit, if_neg h, cutBit, if_neg (fun hr => h (iffReach.mpr hr))]

theorem cutBit_ne_of_bridge (hT : T.Connected) (r : V)
    {u v : V} (hb : T.IsBridge s(u, v)) :
    cutBit T r s(u, v) u ≠ cutBit T r s(u, v) v := by
  classical
  have hr := reaches_one_side hT hb r
  by_cases h : (T.deleteEdges {s(u, v)}).Reachable r u
  · simp [cutBit, h, hr.mp h, zero_ne_one]
  · have hv : (T.deleteEdges {s(u, v)}).Reachable r v := by
      by_contra hn
      exact h (hr.mpr hn)
    simp [cutBit, h, hv, one_ne_zero]

variable [Fintype T.edgeSet]

noncomputable def cubeMap (c : T.edgeSet → Fin d) (r : V)
    (x : Fin d → Fin 2) (v : V) (i : Fin d) : Fin 2 :=
  let b : ZMod 2 := x i
  b + ∑ e : T.edgeSet, if c e = i then cutBit T r e.val v else 0

theorem cubeMap_root (c : T.edgeSet → Fin d) (r : V) (x : Fin d → Fin 2) :
    cubeMap T c r x r = x := by
  classical
  funext i
  have h (e : T.edgeSet) : cutBit T r e.val r = 0 := if_pos SimpleGraph.Reachable.rfl
  change ((show ZMod 2 from x i) + ∑ e : T.edgeSet, (if c e = i then cutBit T r e.val r else 0)) =
    (show ZMod 2 from x i)
  simp only [h, ite_self, Finset.sum_const_zero]
  exact add_zero (show ZMod 2 from x i)

theorem cubeMap_changes_iff (hT : T.IsTree) (c : T.edgeSet → Fin d)
    (r : V) (x : Fin d → Fin 2) {u v : V} (huv : T.Adj u v) (i : Fin d) :
    cubeMap T c r x u i ≠ cubeMap T c r x v i ↔ c ⟨s(u, v), huv⟩ = i := by
  classical
  let e : T.edgeSet := ⟨s(u, v), huv⟩
  let bit (w : V) (a : T.edgeSet) : ZMod 2 :=
    if c a = i then cutBit T r a.val w else 0
  have hsame (a : T.edgeSet) (ha : a ≠ e) : bit u a = bit v a := by
    have he : s(u, v) ≠ a.val := fun h => ha (Subtype.ext h.symm)
    simp [bit, cutBit_eq_of_adj_other T r huv a.val he]
  change ((show ZMod 2 from x i) + ∑ a : T.edgeSet, bit u a) ≠
    ((show ZMod 2 from x i) + ∑ a : T.edgeSet, bit v a) ↔ c e = i
  rw [ne_eq, add_left_cancel_iff]
  have hsum (w : V) : (∑ a : T.edgeSet, bit w a) =
      (∑ a ∈ Finset.univ.erase e, bit w a) + bit w e :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ e)).symm
  rw [hsum u, hsum v, Finset.sum_congr rfl (fun a ha => hsame a (Finset.ne_of_mem_erase ha)),
    add_left_cancel_iff]
  by_cases hci : c e = i
  · have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
    simpa [bit, hci] using cutBit_ne_of_bridge T hT.connected r hb
  · simp [bit, hci]

theorem cubeMap_adj (hT : T.IsTree) (c : T.edgeSet → Fin d)
    (r : V) (x : Fin d → Fin 2) : T ≤ (cubeGraph d).comap (cubeMap T c r x) := by
  classical
  intro u v huv
  refine ⟨c ⟨s(u, v), huv⟩, (cubeMap_changes_iff T hT c r x huv _).mpr rfl, ?_⟩
  intro i hi
  by_contra hne
  exact hi ((cubeMap_changes_iff T hT c r x huv _).mp hne).symm

theorem equal_of_edges_and_root {T : SimpleGraph V} (hT : T.Connected)
    {f g : V → Fin d → Fin 2}
    (h : ∀ u v, T.Adj u v → ∀ i, (f u i ≠ f v i ↔ g u i ≠ g v i))
    (r : V) (hr : f r = g r) : f = g := by
  funext v
  obtain ⟨p⟩ := hT r v
  clear hT
  induction p with
  | nil => exact hr
  | @cons u w v huw p ih =>
    apply ih
    funext i
    have hroot := congrFun hr i
    have hstep := h u w huw i
    have bound (b : Fin 2) := b.isLt
    by_cases hf : f u i = f w i
    · have hg := not_iff_not.mpr (hstep) |>.mp (not_not.mpr hf)
      exact hf.symm.trans (hroot.trans (not_not.mp hg))
    · have hg := hstep.mp hf
      apply Fin.ext
      have hfn : (f u i).val ≠ (f w i).val := fun he => hf (Fin.ext he)
      have hgn : (g u i).val ≠ (g w i).val := fun he => hg (Fin.ext he)
      have he := congrArg Fin.val hroot
      have hb1 := bound (f u i)
      have hb2 := bound (f w i)
      have hb3 := bound (g u i)
      have hb4 := bound (g w i)
      omega

theorem cubeMap_coord_ne_iff (c : T.edgeSet → Fin d) (r : V)
    (x y : Fin d → Fin 2) (u v : V) (i : Fin d) :
    cubeMap T c r x u i ≠ cubeMap T c r x v i ↔
      cubeMap T c r y u i ≠ cubeMap T c r y v i := by
  let t (w : V) : ZMod 2 :=
    ∑ e : T.edgeSet, if c e = i then cutBit T r e.val w else 0
  have ht (a : ZMod 2) : a + t u ≠ a + t v ↔ t u ≠ t v :=
    not_congr add_left_cancel_iff
  exact (ht (x i)).trans (ht (y i)).symm

theorem cubeMap_comap_eq (c : T.edgeSet → Fin d) (r : V)
    (x y : Fin d → Fin 2) :
    (cubeGraph d).comap (cubeMap T c r x) = (cubeGraph d).comap (cubeMap T c r y) := by
  ext u v
  change (∃ i, cubeMap T c r x u i ≠ cubeMap T c r x v i ∧
    ∀ j, j ≠ i → cubeMap T c r x u j = cubeMap T c r x v j) ↔ _
  change _ ↔ (∃ i, cubeMap T c r y u i ≠ cubeMap T c r y v i ∧
    ∀ j, j ≠ i → cubeMap T c r y u j = cubeMap T c r y v j)
  simp only [cubeMap_coord_ne_iff T c r x y, ← not_iff_not.mp
    (cubeMap_coord_ne_iff T c r x y u v _)]

theorem cubeMap_injective_iff (c : T.edgeSet → Fin d) (r : V)
    (x y : Fin d → Fin 2) :
    Function.Injective (cubeMap T c r x) ↔ Function.Injective (cubeMap T c r y) := by
  constructor
  · intro hf u v huv
    apply hf
    funext i
    have hn := not_iff_not.mpr (cubeMap_coord_ne_iff T c r x y u v i)
    exact not_not.mp (hn.mpr (not_not.mpr (congrFun huv i)))
  · intro hf u v huv
    apply hf
    funext i
    have hn := not_iff_not.mpr (cubeMap_coord_ne_iff T c r x y u v i)
    exact not_not.mp (hn.mp (not_not.mpr (congrFun huv i)))

theorem cubeMap_recover {f : V → Fin d → Fin 2} (hT : T.IsTree)
    (hsub : T ≤ (cubeGraph d).comap f) (r : V) :
    cubeMap T (color hsub) r (f r) = f := by
  apply equal_of_edges_and_root hT.connected _ r (cubeMap_root T _ _ _)
  intro u v huv i
  rw [cubeMap_changes_iff T hT _ _ _ huv]
  exact color_eq_iff hsub ⟨s(u,v), huv⟩ i

theorem color_cubeMap (hT : T.IsTree) (c : T.edgeSet → Fin d)
    (r : V) (x : Fin d → Fin 2) :
    color (cubeMap_adj T hT c r x) = c := by
  funext e
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e (fun u v huv => ?_)
  rw [color_eq_iff, crosses_mk, cubeMap_changes_iff T hT c r x huv]
end Construct
section MarkedTrees

open scoped Classical
abbrev Tree (n : ℕ) := {T : SimpleGraph (Fin n) // T.IsTree}

abbrev Colors {n : ℕ} (d : ℕ) (T : Tree n) (r : Fin n) :=
  {c : T.val.edgeSet → Fin d //
    Function.Surjective c ∧ Function.Injective (cubeMap T.val c r (fun _ => 0))}

noncomputable def encode {n d : ℕ} (r : Fin n)
    (p : (f : Labelled n d) × SpanningTrees ((cubeGraph d).comap f.val)) :
    (T : Tree n) × (Colors d T r × (Fin d → Fin 2)) := by
  let c := color p.2.property.1
  have hsurj := (color_surjective p.2.property.1 p.2.property.2.connected).mpr p.1.property.2
  have hinj : Function.Injective (cubeMap p.2.val c r (p.1.val r)) := by
    rw [cubeMap_recover p.2.val p.2.property.2 p.2.property.1 r]
    exact p.1.val.injective
  exact ⟨⟨p.2.val, p.2.property.2⟩,
    ⟨⟨c, hsurj, (cubeMap_injective_iff p.2.val c r _ _).mp hinj⟩, p.1.val r⟩⟩

noncomputable def decode {n d : ℕ} (r : Fin n)
    (p : (T : Tree n) × (Colors d T r × (Fin d → Fin 2))) :
    (f : Labelled n d) × SpanningTrees ((cubeGraph d).comap f.val) := by
  let f := cubeMap p.1.val p.2.1.val r p.2.2
  let hsub := cubeMap_adj p.1.val p.1.property p.2.1.val r p.2.2
  have hf : Function.Injective f :=
    (cubeMap_injective_iff p.1.val p.2.1.val r (fun _ => 0) p.2.2).mp p.2.1.property.2
  have hfull : ∀ i, ∃ u v, f u i ≠ f v i := by
    apply (color_surjective hsub p.1.property.connected).mp
    rw [color_cubeMap p.1.val p.1.property]
    exact p.2.1.property.1
  exact ⟨⟨⟨f, hf⟩, p.1.property.connected.mono hsub, hfull⟩, p.1.val, hsub, p.1.property⟩

noncomputable def coloredTreeEquiv {n d : ℕ} (r : Fin n) :
    ((f : Labelled n d) × SpanningTrees ((cubeGraph d).comap f.val)) ≃
      ((T : Tree n) × (Colors d T r × (Fin d → Fin 2))) where
  toFun := encode r
  invFun := decode r
  left_inv p := by
    have h : (decode r (encode r p)).1 = p.1 := by
      apply Subtype.ext
      apply Function.Embedding.ext
      intro a
      exact congrFun (cubeMap_recover p.2.val p.2.property.2 p.2.property.1 r) a
    refine Sigma.ext h ?_
    exact (Subtype.heq_iff_coe_eq (fun T => h ▸ Iff.rfl)).mpr rfl
  right_inv p := by
    have hs : (encode r (decode r p)).1 = p.1 := rfl
    refine Sigma.ext hs ?_
    exact heq_of_eq (Prod.ext
      (Subtype.ext (color_cubeMap p.1.val p.1.property p.2.1.val r p.2.2))
      (cubeMap_root p.1.val p.2.1.val r p.2.2))

theorem weighted_colored_trees (n d : ℕ) (r : Fin n) :
    (polyominoCount n d : ℚ) * n.factorial =
      (2 : ℚ) ^ d * ∑ T : Tree n, ∑ c : Colors d T r,
        (1 : ℚ) / Fintype.card (SpanningTrees ((cubeGraph d).comap
          (cubeMap T.val c.val r (fun _ => 0)))) := by
  classical
  rw [weighted_labelled]
  have hx (T : Tree n) (c : Colors d T r) (x : Fin d → Fin 2) :
      (cubeGraph d).comap (cubeMap T.val c.val r x) =
        (cubeGraph d).comap (cubeMap T.val c.val r fun _ => 0) :=
    cubeMap_comap_eq T.val c.val r x (fun _ => 0)
  calc
    _ = ∑ p : (f : Labelled n d) × SpanningTrees ((cubeGraph d).comap f.val),
          (1 : ℚ) / Fintype.card (SpanningTrees ((cubeGraph d).comap p.1.val)) := by
      rw [Fintype.sum_sigma]
    _ = ∑ p : (T : Tree n) × (Colors d T r × (Fin d → Fin 2)),
          (1 : ℚ) / Fintype.card (SpanningTrees ((cubeGraph d).comap
            (cubeMap p.1.val p.2.1.val r (fun _ => 0)))) := by
      refine (Fintype.sum_equiv (coloredTreeEquiv r).symm _ _ fun p => ?_).symm
      let T := p.1
      let c := p.2.1
      let x := p.2.2
      change _ = (1 : ℚ) / Fintype.card (SpanningTrees ((cubeGraph d).comap
        (cubeMap T.val c.val r x)))
      rw [hx T c x]
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun c _ => ?_
      let weight := (1 : ℚ) / Fintype.card (SpanningTrees ((cubeGraph d).comap
        (cubeMap T.val c.val r (fun _ => 0))))
      change (∑ _ : Fin d → Fin 2, weight) = (2 : ℚ) ^ d * weight
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
end MarkedTrees
section Locality

variable {V : Type*} {d : ℕ} {T : SimpleGraph V} {f : V → Fin d → Fin 2}
variable {B : Set (Fin d)}

open scoped Classical in
theorem no_crossing_from_start_of_agree {i : Fin d} {u v a : V}
    (p : T.Walk u v) (hp : p.IsPath) (ha : a ∈ p.support) (h : f u i = f v i)
    (hi : ∃ e, crosses f i e ∧ ∀ b ∈ T.edgeSet, crosses f i b → b = e) :
    f u i = f a i := by
  obtain ⟨e, hc, hu⟩ := hi
  apply eq_of_walk_no_crossing (p.takeUntil a ha)
  intro b hb hcross
  have hb' := p.edges_takeUntil_subset_edges ha hb
  have hv := (crossing_iff_ne_of_unique hc hu p
    (SimpleGraph.Walk.edges_nodup_of_support_nodup hp.support_nodup)).mp
      ((hu b (p.edges_subset_edgeSet hb') hcross) ▸ hb')
  exact hv h

theorem eq_other_of_ne_of_ne {a b x y : Fin 2} (hab : a ≠ b) (hxy : x ≠ y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have ha := a.isLt
  have hb := b.isLt
  have hx := x.isLt
  have hy := y.isLt
  simp only [← Fin.val_ne_iff] at hab hxy
  simp only [Fin.ext_iff]
  omega

theorem outside_edge_locality (hT : T.Connected)
    (hB : ∀ i ∈ B, ∃ e, crosses f i e ∧ ∀ a ∈ T.edgeSet, crosses f i a → a = e)
    {u v : V} (huv : (cubeGraph d).Adj (f u) (f v))
    (hn : ¬ (keepAxes T f B).Reachable u v) :
    ∃ a b, T.Adj a b ∧ (keepAxes T f B).Reachable u a ∧
      (keepAxes T f B).Reachable v b := by
  classical
  obtain ⟨i, hne, heq⟩ := huv
  have hreach := reachable_keepAxes_iff hT f B hB
  have hi : i ∈ B := by
    by_contra hi
    exact hn ((hreach u v).mpr (fun j hj => heq j (fun hji => hi (hji ▸ hj))))
  obtain ⟨e, hc, he⟩ := hB i hi
  obtain ⟨p, hp⟩ := hT.exists_isPath u v
  have hm := (crossing_iff_ne_of_unique hc he p
    (SimpleGraph.Walk.edges_nodup_of_support_nodup hp.support_nodup)).mpr hne
  clear he
  revert hm hc
  refine Sym2.inductionOn e (fun a b hc hm => ?_)
  have hab := p.adj_of_mem_edges hm
  have ha := p.fst_mem_support_of_mem_edges hm
  have hb := p.snd_mem_support_of_mem_edges hm
  have hcross : f a i ≠ f b i := (crosses_mk f i a b).mp hc
  have hmatch (w : V) (hw : w ∈ p.support) (huw : f u i = f w i) :
      (keepAxes T f B).Reachable u w := by
    apply (hreach u w).mpr
    intro j hj
    by_cases hji : j = i
    · simpa [hji] using huw
    · exact no_crossing_from_start_of_agree p hp hw (heq j hji) (hB j hj)
  have hmatch' (w : V) (hw : w ∈ p.support) (hvw : f v i = f w i) :
      (keepAxes T f B).Reachable v w := by
    apply (hreach v w).mpr
    intro j hj
    by_cases hji : j = i
    · simpa [hji] using hvw
    · exact (heq j hji).symm.trans
        (no_crossing_from_start_of_agree p hp hw (heq j hji) (hB j hj))
  rcases eq_other_of_ne_of_ne hne hcross with h | h
  · exact ⟨a, b, hab, hmatch a ha h.1, hmatch' b hb h.2⟩
  · exact ⟨b, a, hab.symm, hmatch b hb h.1, hmatch' a ha h.2⟩

theorem injective_iff_piece_injective (hT : T.Connected)
    (hB : ∀ i ∈ B, ∃ e, crosses f i e ∧ ∀ a ∈ T.edgeSet, crosses f i a → a = e) :
    Function.Injective f ↔
      ∀ u v, (keepAxes T f B).Reachable u v → (∀ i ∉ B, f u i = f v i) → u = v := by
  classical
  constructor
  · intro hinj u v hreach hdiff
    apply hinj
    funext i
    by_cases hi : i ∈ B
    · exact (reachable_keepAxes_iff hT f B hB u v).mp hreach i hi
    · exact hdiff i hi
  · intro h u v huv
    exact h u v ((reachable_keepAxes_iff hT f B hB u v).mpr
      (fun i _ => congrFun huv i)) (fun i _ => congrFun huv i)
end Locality
end A355997
namespace A355997

open SimpleGraph
variable {V B : Type*}

def quotientGraph (p : V → B) (G : SimpleGraph V) : SimpleGraph B :=
  SimpleGraph.fromEdgeSet (Sym2.map p '' G.edgeSet)

theorem quotientGraph_adj_iff {p : V → B} {G : SimpleGraph V} {a b : B} :
    (quotientGraph p G).Adj a b ↔
      a ≠ b ∧ ∃ u v, G.Adj u v ∧ p u = a ∧ p v = b := by
  constructor
  · rintro ⟨⟨e, he, hm⟩, hne⟩
    refine ⟨hne, ?_⟩
    revert he hm
    refine Sym2.inductionOn e (fun u v huv h => ?_)
    rw [Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with h | h
    · exact ⟨u, v, huv, h.1, h.2⟩
    · exact ⟨v, u, (show G.Adj u v from huv).symm, h.2, h.1⟩
  · rintro ⟨hne, u, v, huv, rfl, rfl⟩
    exact ⟨⟨s(u, v), huv, rfl⟩, hne⟩

theorem reachable_quotientGraph {p : V → B} {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) : (quotientGraph p G).Reachable (p u) (p v) := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => exact Reachable.rfl
  | @cons u w v huw _ ih =>
    by_cases h : p u = p w
    · exact h ▸ ih
    · exact ((quotientGraph_adj_iff.mpr ⟨h, u, w, huw, rfl, rfl⟩).reachable.trans ih)

theorem quotientGraph_connected {p : V → B} (hp : Function.Surjective p)
    {G : SimpleGraph V} (hG : G.Connected) : (quotientGraph p G).Connected := by
  refine { preconnected := fun a b => ?_, nonempty := Nonempty.map p hG.nonempty }
  obtain ⟨u, rfl⟩ := hp a
  obtain ⟨v, rfl⟩ := hp b
  exact reachable_quotientGraph (hG u v)

theorem reachable_of_quotientGraph {p : V → B} {G : SimpleGraph V}
    (hp : ∀ u v, p u = p v → G.Reachable u v)
    {a b : B} (h : (quotientGraph p G).Reachable a b)
    {u v : V} (hu : p u = a) (hv : p v = b) : G.Reachable u v := by
  obtain ⟨q⟩ := h
  induction q generalizing u v with
  | nil => exact hp u v (hu.trans hv.symm)
  | @cons a w b haw _ ih =>
    obtain ⟨_, y, z, hyz, hy, hz⟩ := quotientGraph_adj_iff.mp haw
    exact (hp u y (hu.trans hy.symm)).trans (hyz.reachable.trans (ih hz hv))

def connectingEdges (F T : SimpleGraph V) := {e : T.edgeSet // e.val ∉ F.edgeSet}

theorem connecting_edges_distinct_blocks {F T : SimpleGraph V} (hT : T.IsTree)
    (hle : F ≤ T) {u v : V} (huv : T.Adj u v) (hne : ¬ F.Adj u v) :
    F.connectedComponentMk u ≠ F.connectedComponentMk v := by
  intro he
  have hsub : F ≤ T.deleteEdges {s(u, v)} := by
    intro a b hab
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hle hab, ?_⟩
    intro hb
    have hmem : s(a, b) ∈ F.edgeSet := hab
    exact hne (show s(u, v) ∈ F.edgeSet from (Set.mem_singleton_iff.mp hb) ▸ hmem)
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  have hr : F.Reachable u v := ConnectedComponent.eq.mp he
  exact (isBridge_iff.mp hb) (hr.mono hsub)

theorem connecting_edges_same_blocks {F T : SimpleGraph V} (hT : T.IsTree) (hle : F ≤ T)
    {a b u v : V} (hab : T.Adj a b) (huv : T.Adj u v) (hne : ¬ F.Adj a b)
    (ha : F.connectedComponentMk a = F.connectedComponentMk u)
    (hb : F.connectedComponentMk b = F.connectedComponentMk v) : s(a,b) = s(u,v) := by
  by_contra h
  have hsub : F ≤ T.deleteEdges {s(a, b)} := by
    intro x y hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hle hxy, ?_⟩
    intro he
    have hmem : s(x, y) ∈ F.edgeSet := hxy
    exact hne (show s(a,b) ∈ F.edgeSet from (Set.mem_singleton_iff.mp he) ▸ hmem)
  have hdel : (T.deleteEdges {s(a,b)}).Adj u v :=
    SimpleGraph.deleteEdges_adj.mpr ⟨huv, fun he => h (Set.mem_singleton_iff.mp he).symm⟩
  have hr1 : F.Reachable a u := ConnectedComponent.eq.mp ha
  have hr2 : F.Reachable b v := ConnectedComponent.eq.mp hb
  have hr := (hr1.mono hsub).trans (hdel.reachable.trans (hr2.mono hsub).symm)
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab)) hr

noncomputable def connectingEdgesEquiv {F T : SimpleGraph V}
    (hT : T.IsTree) (hle : F ≤ T) :
    connectingEdges F T ≃ (quotientGraph F.connectedComponentMk T).edgeSet := by
  classical
  let p := F.connectedComponentMk
  let f : connectingEdges F T → (quotientGraph p T).edgeSet := fun e =>
    ⟨Sym2.map p e.1.val, by
      rcases e with ⟨⟨e, he⟩, hne⟩
      change e ∉ F.edgeSet at hne
      revert he hne
      refine Sym2.inductionOn e (fun u v huv hn => ?_)
      exact quotientGraph_adj_iff.mpr
        ⟨connecting_edges_distinct_blocks hT hle huv hn, u, v, huv, rfl, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨⟨e, he⟩, hne⟩ ⟨⟨e', he'⟩, hne'⟩ h
    apply Subtype.ext
    apply Subtype.ext
    have heq : Sym2.map p e = Sym2.map p e' := congrArg Subtype.val h
    change e ∉ F.edgeSet at hne
    change e = e'
    clear h hne'
    revert he he' heq hne
    refine Sym2.inductionOn₂ e e' (fun a b u v hab huv h hne => ?_)
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with h | h
    · exact connecting_edges_same_blocks hT hle hab huv hne
        h.1 h.2
    · exact (connecting_edges_same_blocks hT hle hab (show T.Adj u v from huv).symm hne
        h.1 h.2).trans Sym2.eq_swap
  · rintro ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e (fun a b hadj => ?_)
    obtain ⟨hne, u, v, huv, hu, hv⟩ := quotientGraph_adj_iff.mp hadj
    have hnon : ¬ F.Adj u v := fun h =>
      hne (hu.symm.trans ((Quot.sound h.reachable).trans hv))
    refine ⟨⟨⟨s(u,v), huv⟩, hnon⟩, Subtype.ext ?_⟩
    change s(p u,p v) = s(a,b)
    exact congrArg₂ (fun x y => s(x, y)) hu hv

end A355997
namespace A355997

open scoped BigOperators Classical
section Rooted
variable {V : Type*} [DecidableEq V]

def extendParent (r : V) (f : {v : V // v ≠ r} → V) (v : V) : V :=
  if hv : v = r then r else f ⟨v, hv⟩

theorem extendParent_root (r : V) (f : {v : V // v ≠ r} → V) :
    extendParent r f r = r := by simp [extendParent]

@[simp] theorem extendParent_nonroot (r : V) (f : {v : V // v ≠ r} → V)
    (v : {v : V // v ≠ r}) : extendParent r f v = f v := by
  simp [extendParent, v.property]

def Reaches (r : V) (f : V → V) : Prop := ∀ v, ∃ n : ℕ, f^[n] v = r

def parentMatrix (r : V) (f : V → V) :
    Matrix {v : V // v ≠ r} {v : V // v ≠ r} ℚ :=
  fun v w => if f v = w.val then 1 else 0

omit [DecidableEq V] in
theorem iterate_fixed_root {r : V} {f : V → V} (hf : f r = r) (n : ℕ) :
    f^[n] r = r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply, hf, ih]

variable [Fintype V]

theorem sum_nonroot_delta {r : V} (x : V) (g : V → ℚ) (h : g r = 0) :
    (∑ z : {v : V // v ≠ r}, (if x = z.val then (1 : ℚ) else 0) * g z) = g x := by
  classical
  by_cases hxr : x = r
  · subst x
    rw [h]
    apply Finset.sum_eq_zero
    intro z _
    simp [Ne.symm z.property]
  · rw [Finset.sum_eq_single (⟨x, hxr⟩ : {v : V // v ≠ r})]
    · simp
    · intro z _ hz
      have hn : x ≠ z.val := fun hh => hz (Subtype.ext hh.symm)
      simp [hn]
    · simp

theorem parentMatrix_pow {r : V} {f : V → V} (hf : f r = r)
    (n : ℕ) (v w : {v : V // v ≠ r}) :
    (parentMatrix r f ^ n) v w = if f^[n] v.val = w.val then 1 else 0 := by
  induction n generalizing v w with
  | zero => by_cases h : v = w <;> simp [h, ← Subtype.ext_iff]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [parentMatrix, ih]
    rw [sum_nonroot_delta (f v)
      (fun x => if f^[n] x = w.val then 1 else 0)
      (by simp [iterate_fixed_root hf, Ne.symm w.property])]
    rw [Function.iterate_succ_apply]

theorem parentMatrix_nilpotent {r : V} {f : V → V} (hf : f r = r)
    (h : Reaches r f) : IsNilpotent (parentMatrix r f) := by
  classical
  choose t ht using h
  let N := Finset.univ.sup t
  have hN (v : V) : f^[N] v = r := by
    have hle : t v ≤ N := Finset.le_sup (Finset.mem_univ v)
    rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, ht, iterate_fixed_root hf]
  refine ⟨N, ?_⟩
  funext v w
  rw [parentMatrix_pow hf, hN]
  simp [Ne.symm w.property]

omit [Fintype V] [DecidableEq V] in
theorem reaches_next_iff {r : V} {f : V → V} (hf : f r = r) (v : V) :
    (∃ n : ℕ, f^[n] (f v) = r) ↔ ∃ n : ℕ, f^[n] v = r := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by simpa only [Function.iterate_succ_apply] using hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      change v = r at hn
      subst v
      exact ⟨0, hf⟩
    | succ n => exact ⟨n, by simpa only [Function.iterate_succ_apply] using hn⟩

theorem det_parentMatrix_compl {r : V} {f : V → V} (hf : f r = r)
    [Decidable (Reaches r f)] :
    (1 - parentMatrix r f).det = if Reaches r f then 1 else 0 := by
  classical
  split_ifs with h
  · have hc := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
        (parentMatrix_nilpotent hf h)
    have he : (parentMatrix r f).charpoly = Polynomial.X ^ Fintype.card {v : V // v ≠ r} :=
      sub_eq_zero.mp hc.eq_zero
    have hv := congrArg (Polynomial.eval (1 : ℚ)) he
    simpa [Matrix.eval_charpoly] using hv
  · obtain ⟨v, hv⟩ := not_forall.mp h
    have hvr : v ≠ r := fun he => hv ⟨0, he⟩
    let g : V → ℚ := fun w => if ∃ n : ℕ, f^[n] w = r then 0 else 1
    have hgr : g r = 0 := if_pos ⟨0, rfl⟩
    have hgf (x : V) : g (f x) = g x := by simp only [g, reaches_next_iff hf x]
    have hmul : Matrix.mulVec (1 - parentMatrix r f)
        (fun w : {w : V // w ≠ r} => g w.val) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      funext w
      change g w.val - (∑ z : {z : V // z ≠ r},
        (if f w.val = z.val then (1 : ℚ) else 0) * g z.val) = 0
      rw [sum_nonroot_delta (f w.val) g hgr, hgf, sub_self]
    by_contra hdet
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    have hzv := congrFun hz (⟨v, hvr⟩ : {v : V // v ≠ r})
    simp [g, hv] at hzv

variable {A : Type*} [Fintype A]

def parentChoice (proj : A → V) (r : V) (p : {v : V // v ≠ r} → A) : Prop :=
  Reaches r (extendParent r (proj ∘ p))

def massCount (proj : A → V) (v : V) := (Finset.univ.filter fun x => proj x = v).card

theorem sum_massCount (proj : A → V) :
    ∑ v : V, (massCount proj v : ℚ) = Fintype.card A := by
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise
    (f := proj) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

theorem sum_parentChoice_det (proj : A → V) (r : V) :
    (∑ p : {v : V // v ≠ r} → A, (if parentChoice proj r p then (1 : ℚ) else 0)) =
    Matrix.det (Matrix.of fun i j : {v : V // v ≠ r} =>
      (if i = j then (Fintype.card A : ℚ) else 0) - massCount proj j) := by
  classical
  let I := {v : V // v ≠ r}
  let M : I → A → I → ℚ := fun i a j =>
    (if i = j then 1 else 0) - (if proj a = j.val then 1 else 0)
  have h : Matrix.det (Matrix.of fun i j => ∑ a : A, M i a j) =
      ∑ p : I → A, Matrix.det (Matrix.of fun i j => M i (p i) j) := by
    have hsum := (Matrix.detRowAlternating (R := ℚ) (n := I)).toMultilinearMap.map_sum M
    convert hsum using 1
    · congr 1
      funext i j
      simp
    · rfl
  calc
    _ = ∑ p : I → A, Matrix.det (Matrix.of fun i j => M i (p i) j) := by
      apply Finset.sum_congr rfl
      intro p _
      unfold parentChoice
      rw [← det_parentMatrix_compl (extendParent_root r (proj ∘ p))]
      congr 1
      funext i j
      simp [M, parentMatrix, Matrix.one_apply, Matrix.of_apply]
    _ = _ := by
      rw [← h]
      congr 1
      funext i j
      simp only [Matrix.of_apply]
      rw [show (∑ a : A, M i a j) =
          (∑ _ : A, if i = j then (1 : ℚ) else 0) -
          ∑ a : A, if proj a = j.val then (1 : ℚ) else 0 by
        exact Finset.sum_sub_distrib _ _]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, massCount]
      split_ifs <;> simp

theorem sum_massCount_nonroot (proj : A → V) (r : V) :
    (∑ v : {v : V // v ≠ r}, (massCount proj v : ℚ)) =
      (Fintype.card A : ℚ) - massCount proj r := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.erase r) (fun v => by simp)
    (fun v => (massCount proj v : ℚ))]
  rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ r)]
  exact sum_massCount proj

theorem count_parentChoices (proj : A → V) (r : V) [Nonempty A] :
    (∑ p : {v : V // v ≠ r} → A, (if parentChoice proj r p then (1 : ℚ) else 0)) =
      (Fintype.card A : ℚ) ^ Fintype.card {v : V // v ≠ r} *
        (massCount proj r / (Fintype.card A : ℚ)) := by
  classical
  rw [sum_parentChoice_det]
  let k : ℚ := Fintype.card A
  have hk : k ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let I := {v : V // v ≠ r}
  let U : Matrix I Unit ℚ := Matrix.replicateCol Unit (fun _ => 1)
  let W : Matrix Unit I ℚ := Matrix.replicateRow Unit (fun i => massCount proj i / k)
  have hm : Matrix.of (fun i j : I => (if i = j then k else 0) - massCount proj j) =
      k • (1 - U * W) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.one_apply, Matrix.mul_apply, U, W, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, one_mul]
    split_ifs <;> field_simp
    simp
  change (Matrix.of fun i j : I => (if i = j then k else 0) - massCount proj j).det =
    k ^ Fintype.card I * (massCount proj r / k)
  rw [hm, Matrix.det_smul, Matrix.det_one_sub_mul_comm, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, U, W,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, mul_one, ← Finset.sum_div]
  congr 1
  have hs : (∑ i : I, (massCount proj i : ℚ)) = k - massCount proj r :=
    sum_massCount_nonroot proj r
  rw [hs]
  field_simp
  ring

abbrev ParentChoices (proj : A → V) (r : V) :=
  {p : {v : V // v ≠ r} → A // parentChoice proj r p}

abbrev AttachedParentChoices (proj : A → V) (r : V) :=
  (∀ v : {v : V // v ≠ r}, {a : A // proj a = v.val}) × ParentChoices proj r

theorem card_parentChoices (proj : A → V) (r : V) [Nonempty A] :
    (Fintype.card (ParentChoices proj r) : ℚ) =
      (Fintype.card A : ℚ) ^ Fintype.card {v : V // v ≠ r} *
        (massCount proj r / (Fintype.card A : ℚ)) := by
  rw [← count_parentChoices proj r, Fintype.card_subtype]
  rw [← Finset.sum_filter (f := fun _ => (1 : ℚ)), Finset.sum_const, nsmul_eq_mul, mul_one]

theorem card_attachedParentChoices (proj : A → V) (r : V) [Nonempty A] :
    (Fintype.card (AttachedParentChoices proj r) : ℚ) =
      (Fintype.card A : ℚ) ^ ((Fintype.card V : ℤ) - 2) *
        ∏ v : V, (massCount proj v : ℚ) := by
  let k : ℚ := Fintype.card A
  have hk : k ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let I := {v : V // v ≠ r}
  have hprod : (∏ v : I, (massCount proj v : ℚ)) * massCount proj r =
      ∏ v : V, (massCount proj v : ℚ) := by
    rw [← Finset.prod_subtype (Finset.univ.erase r) (fun v => by simp)
      (fun v => (massCount proj v : ℚ))]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ r)
  have hcard : Fintype.card I + 1 = Fintype.card V := by
    change Fintype.card {v : V // ¬ v = r} + 1 = Fintype.card V
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨r⟩)
  have he : ((Fintype.card V : ℕ) : ℤ) - 2 = (Fintype.card I : ℤ) - 1 := by omega
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_pi, Finset.prod_natCast, card_parentChoices]
  have hmass (v : I) : Fintype.card {a : A // proj a = v.val} = massCount proj v :=
    Fintype.card_subtype _
  simp only [hmass]
  change (∏ v : I, (massCount proj v : ℚ)) *
    (k ^ Fintype.card I * ((massCount proj r : ℚ) / k)) =
    k ^ ((Fintype.card V : ℤ) - 2) * ∏ v : V, (massCount proj v : ℚ)
  rw [he, zpow_sub₀ hk, zpow_natCast, zpow_one, ← hprod]
  ring
end Rooted
end A355997
namespace A355997

open scoped BigOperators
variable {E : Type*}

def transform (w : Finset E → ℚ) (s : Finset E) : ℚ :=
  ∑ t ∈ s.powerset, (-1 : ℚ) ^ (s.card - t.card) * w t

theorem transform_insert [DecidableEq E] (w : Finset E → ℚ)
    (s : Finset E) {a : E} (ha : a ∉ s) :
    transform w (insert a s) = transform (w ∘ insert a) s - transform w s := by
  unfold transform
  rw [Finset.sum_powerset_insert ha]
  have hout : ∑ t ∈ s.powerset, (-1 : ℚ) ^ ((insert a s).card - t.card) * w t =
      -(∑ t ∈ s.powerset, (-1 : ℚ) ^ (s.card - t.card) * w t) := by
    rw [← Finset.sum_neg_distrib, Finset.card_insert_of_notMem ha]
    apply Finset.sum_congr rfl
    intro t ht
    have hle := Finset.card_le_card (Finset.mem_powerset.mp ht)
    rw [show s.card + 1 - t.card = (s.card - t.card) + 1 by omega, pow_succ]
    ring
  have hin : ∑ t ∈ s.powerset, (-1 : ℚ) ^ ((insert a s).card - (insert a t).card) *
        w (insert a t) =
      ∑ t ∈ s.powerset, (-1 : ℚ) ^ (s.card - t.card) * (w ∘ insert a) t := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.card_insert_of_notMem ha,
      Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp ht h)),
      Nat.add_sub_add_right]
    rfl
  rw [hout, hin]
  ring

theorem transform_inversion (w : Finset E → ℚ) (s : Finset E) :
    (∑ t ∈ s.powerset, transform w t) = w s := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp [transform]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, ih]
    have hsum : (∑ t ∈ s.powerset, transform w (insert a t)) =
        ∑ t ∈ s.powerset, (transform (w ∘ insert a) t - transform w t) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact transform_insert w t (fun h => ha (Finset.mem_powerset.mp ht h))
    rw [hsum, Finset.sum_sub_distrib, ih, ih]
    change w s + (w (insert a s) - w s) = w (insert a s)
    ring

theorem reindex_weighted_sum {X : Type*} (xs : Finset X)
    (available : X → Finset E)
    (w : Finset E → ℚ) :
    (∑ x ∈ xs, w (available x)) = ∑ x ∈ xs, ∑ s ∈ (available x).powerset, transform w s := by
  apply Finset.sum_congr rfl
  intro x _
  exact (transform_inversion w (available x)).symm
end A355997
namespace A355997

open OMA.S_oeis_a355997 (cubeGraph polyominoCount)
open SimpleGraph
def shiftedGray7 (w : Fin 3 → Fin 2) (j : Fin 7) (i : Fin 3) : Fin 2 :=
  let a : ZMod 2 := w i
  let g : Fin 8 := (![1, 3, 2, 6, 7, 5, 4] : Fin 7 → Fin 8) j
  let b : ZMod 2 := finFunctionFinEquiv.symm g i
  a + b

theorem shiftedGray7_injective :
    ∀ w : Fin 3 → Fin 2, ∀ j k : Fin 7, shiftedGray7 w j = shiftedGray7 w k → j = k := by
  decide +kernel

theorem shiftedGray7_ne_deleted : ∀ (w : Fin 3 → Fin 2) (j : Fin 7), shiftedGray7 w j ≠ w := by
  decide +kernel

theorem shiftedGray7_adjacent_aux :
    ∀ (w : Fin 3 → Fin 2) (j k : Fin 7), j.val + 1 = k.val ∨ k.val + 1 = j.val →
      ∃ i : Fin 3, shiftedGray7 w j i ≠ shiftedGray7 w k i ∧
        ∀ l : Fin 3, l ≠ i → shiftedGray7 w j l = shiftedGray7 w k l := by
  decide +kernel

theorem shiftedGray7_varies : ∀ (w : Fin 3 → Fin 2) (i : Fin 3),
    ∃ j k : Fin 7, shiftedGray7 w j i ≠ shiftedGray7 w k i := by
  decide +kernel

theorem count_seven : polyominoCount 7 3 = 8 := by
  classical
  have hv (S : Finset (Fin 3 → Fin 2)) (h : S.card = 7) :
      ((cubeGraph 3).induce (S : Set (Fin 3 → Fin 2))).Connected ∧
        ∀ i : Fin 3, ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i := by
    have hcompl : Sᶜ.card = 1 := by simp [Finset.card_compl, h]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcompl
    have hm (j : Fin 7) : shiftedGray7 w j ∈ S := by
      by_contra hn
      have he : shiftedGray7 w j ∈ Sᶜ := Finset.mem_compl.mpr hn
      rw [hw, Finset.mem_singleton] at he
      exact shiftedGray7_ne_deleted w j he
    let f : pathGraph 7 →g (cubeGraph 3).induce (S : Set (Fin 3 → Fin 2)) :=
      ⟨fun j => ⟨shiftedGray7 w j, hm j⟩,
        fun {j k} hadj => shiftedGray7_adjacent_aux w j k (pathGraph_adj.mp hadj)⟩
    have hbij : Function.Bijective f := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      exact ⟨fun j k he => shiftedGray7_injective w j k (congrArg Subtype.val he), by simp [h]⟩
    refine ⟨(pathGraph_connected 6).map f hbij.surjective, fun i => ?_⟩
    obtain ⟨j, k, hjk⟩ := shiftedGray7_varies w i
    exact ⟨_, hm j, _, hm k, hjk⟩
  unfold polyominoCount
  have eq : (Finset.univ.filter fun cells : Finset (Fin 3 → Fin 2) =>
      cells.card = 7 ∧
      ((cubeGraph 3).induce (cells : Set (Fin 3 → Fin 2))).Connected ∧
      ∀ i : Fin 3, ∃ x ∈ cells, ∃ y ∈ cells, x i ≠ y i) =
      (Finset.univ : Finset (Fin 3 → Fin 2)).powersetCard 7 := by
    apply Finset.ext
    intro S
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    simp only [Finset.mem_univ, Finset.subset_univ, true_and]
    exact ⟨And.left, fun h => ⟨h, hv S h⟩⟩
  rw [eq, Finset.card_powersetCard]
  simp
end A355997
namespace A355997

open OMA.S_oeis_a355997 (polyominoCount)
def polynomial (x : ℚ) : ℚ :=
  x ^ 6 - 14 * x ^ 5 + 65 * x ^ 4 - 189 * x ^ 3 + 594 * x ^ 2 - 1305 * x + 6832

def falling (x : ℚ) (v : ℕ) : ℚ :=
  ((List.range (v - 7)).map fun i : ℕ => x - ((i : ℚ) + 7)).prod

def coefficientRows : List (ℕ × ℕ × List ℚ) :=
  [(1, 8, [2, -36, 1086 / 5, -414992 / 945]),
   (2, 7, [72, -11592 / 25]),
   (2, 8, [252, -2508, 43589888 / 7245]),
   (2, 9, [72, -756, 12192 / 5, -11016 / 5]),
   (2, 10, [4, -48, 948 / 5, -1224 / 5]),
   (3, 7, [392 / 25]),
   (3, 8, [9494 / 5, -239984888 / 21735]),
   (3, 9, [1680, -51672 / 5, 65286 / 5]),
   (3, 10, [410, -14478 / 5, 28854 / 5, -2700]),
   (3, 11, [36, -288, 729, -567]),
   (3, 12, [1, -9, 27, -27])]

def rowValue (x : ℚ) (r v : ℕ) (coeffs : List ℚ) : ℚ :=
  ((coeffs.zipIdx).map fun (c, e) => c * falling x v * x ^ ((4 : ℤ) - r - e)).sum

theorem rowValues_eq (x : ℚ) (hx : x ≠ 0) :
    (coefficientRows.map fun (r, v, cs) => rowValue x r v cs).sum = polynomial x := by
  simp only [coefficientRows, rowValue, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, falling, polynomial]
  norm_num [List.zipIdx, List.range, List.range.loop, List.prod_cons]
  field_simp
  ring

theorem count_of_formula (n : ℕ) (hn : 7 ≤ n)
    (h : (polyominoCount n (n - 4) : ℚ) =
      2 ^ ((n : ℤ) - 7) * (n : ℚ) ^ ((n : ℤ) - 9) *
        ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) *
        (coefficientRows.map fun (r, v, cs) => rowValue n r v cs).sum / 6) :
    (polyominoCount n (n - 4) : ℚ) =
      2 ^ ((n : ℤ) - 7) * (n : ℚ) ^ ((n : ℤ) - 9) *
        ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) * polynomial n / 6 := by
  rw [h, rowValues_eq]
  exact Nat.cast_ne_zero.mpr (by omega)


theorem falling_eq_factorial_ratio (n v : ℕ) (hn : v ≤ n) (hv : 7 ≤ v) :
    falling n v = ((n - 7).factorial : ℚ) / (n - v).factorial := by
  have hnv : v - 7 ≤ n - 7 := by omega
  have hprod (k : ℕ) (hk : k ≤ n - 7) :
      ((List.range k).map fun i : ℕ => (n : ℚ) - ((i : ℚ) + 7)).prod =
        ((n - 7).descFactorial k : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.prod_range_succ, Nat.descFactorial_eq_prod_range,
        Finset.prod_range_succ, Nat.cast_mul, ← Nat.descFactorial_eq_prod_range,
        ← ih (by omega)]
      have h1 : 7 ≤ n := by omega
      have h2 : k ≤ n - 7 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]
      push_cast
      ring
  unfold falling
  rw [hprod _ hnv, eq_div_iff]
  · have h := Nat.factorial_mul_descFactorial hnv
    have he : n - 7 - (v - 7) = n - v := by omega
    rw [he] at h
    rw [mul_comm]
    exact_mod_cast h
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem falling_eq_zero_of_lt (n v : ℕ) (hn : 7 ≤ n) (hv : n < v) :
    falling n v = 0 := by
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨n - 7, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.cast_sub hn]
  ring


def prefactor (n : ℕ) : ℚ :=
  2 ^ ((n : ℤ) - 7) * (n : ℚ) ^ ((n : ℤ) - 9) *
    ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) / 6

def rawTerm (n r v e : ℕ) (c : ℚ) : ℚ :=
  if v ≤ n then
    2 ^ ((n : ℤ) - 4) * ((n - 4).factorial : ℚ) / (n - v).factorial *
      (n : ℚ) ^ ((n : ℤ) - r - e - 5) * (c / 48)
  else 0

theorem factorize_rawTerm (n r v e : ℕ) (c : ℚ) (hn : 7 ≤ n) (hv : 7 ≤ v) :
    rawTerm n r v e c =
      prefactor n * (c * falling n v * (n : ℚ) ^ ((4 : ℤ) - r - e)) := by
  unfold rawTerm
  split_ifs with h
  · have htwo : (2 : ℚ) ≠ 0 := by norm_num
    have hnn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : ((n - 4).factorial : ℚ) =
        ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) * (n - 7).factorial := by
      rw [show n - 4 = (n - 7) + 1 + 1 + 1 by omega]
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      rw [Nat.cast_sub hn]
      ring
    rw [show (n : ℤ) - 4 = ((n : ℤ) - 7) + 3 by omega, zpow_add₀ htwo,
      show (n : ℤ) - r - e - 5 = ((n : ℤ) - 9) + (4 - r - e) by ring,
      zpow_add₀ hnn, hfac, falling_eq_factorial_ratio n v h hv, prefactor]
    norm_num
    ring
  · rw [falling_eq_zero_of_lt n v hn (by omega)]
    ring

def rawSum (n : ℕ) : ℚ :=
  (coefficientRows.map fun (r, v, cs) =>
    (cs.zipIdx.map fun (c, e) => rawTerm n r v e c).sum).sum

theorem rawSum_eq (n : ℕ) (hn : 7 ≤ n) :
    rawSum n = prefactor n * polynomial n := by
  have hv : ∀ p ∈ coefficientRows, 7 ≤ p.2.1 := by
    decide +kernel
  have hm : (coefficientRows.map fun (r, v, cs) =>
      (cs.zipIdx.map fun (c, e) => rawTerm n r v e c).sum) =
    coefficientRows.map (fun p => prefactor n * rowValue n p.1 p.2.1 p.2.2) := by
    apply List.map_congr_left
    rintro ⟨r, v, cs⟩ hp
    dsimp only
    unfold rowValue
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    rintro ⟨c, e⟩ _
    exact factorize_rawTerm n r v e c hn (hv _ hp)
  unfold rawSum
  rw [hm, List.sum_map_mul_left]
  congr 1
  exact rowValues_eq n (Nat.cast_ne_zero.mpr (by omega))
end A355997
namespace A355997

open OMA.S_oeis_a355997 (polyominoCount)
theorem formula_through_seven (n : ℕ) (hn : 5 ≤ n) (h7 : n ≤ 7) :
    (polyominoCount n (n - 4) : ℚ) = prefactor n * polynomial n := by
  interval_cases n
  · rw [show 5 - 4 = 1 by decide, count_eq_zero_of_cube_too_small (by decide : 2 ^ 1 < 5)]
    norm_num [prefactor, polynomial]
  · rw [show 6 - 4 = 2 by decide, count_eq_zero_of_cube_too_small (by decide : 2 ^ 2 < 6)]
    norm_num [prefactor, polynomial]
  · rw [show 7 - 4 = 3 by decide, count_seven]
    norm_num [prefactor, polynomial]

theorem conditional_formula
    (count_from_local_forests : ∀ n : ℕ, 8 ≤ n →
      (polyominoCount n (n - 4) : ℚ) = rawSum n)
    (n : ℕ) (hn : 5 ≤ n) :
    (polyominoCount n (n - 4) : ℚ) = prefactor n * polynomial n := by
  by_cases h : n ≤ 7
  · exact formula_through_seven n hn h
  · rw [count_from_local_forests n (by omega), rawSum_eq n (by omega)]
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
variable {V B : Type*}

theorem quotientGraph_isTree_of_card [Finite V] {F T : SimpleGraph V}
    (hT : T.IsTree) (hle : F ≤ T)
    (hF : Nat.card F.edgeSet + Nat.card F.ConnectedComponent = Nat.card V) :
    (quotientGraph F.connectedComponentMk T).IsTree := by
  classical
  have hq := Nat.card_congr (connectingEdgesEquiv hT hle)
  let he : F.edgeSet ≃ {e : T.edgeSet // e.val ∈ F.edgeSet} :=
    { toFun := fun e => ⟨⟨e.val, SimpleGraph.edgeSet_mono hle e.property⟩, e.property⟩
      invFun := fun e => ⟨e.val.val, e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr (Equiv.sumCompl (fun e : T.edgeSet => e.val ∈ F.edgeSet))
  rw [Nat.card_sum, ← Nat.card_congr he] at h
  change Nat.card F.edgeSet + Nat.card (connectingEdges F T) = Nat.card T.edgeSet at h
  have hTc := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨quotientGraph_connected Quot.mk_surjective hT.connected, ?_⟩
  omega
end A355997
namespace A355997

open SimpleGraph
variable {V B : Type*}

noncomputable def componentEdgesEquiv (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) ≃ G.edgeSet := by
  let f : (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet :=
    fun ⟨c, e⟩ => ⟨Sym2.map Subtype.val e.val, by
      rcases e with ⟨e, he⟩
      revert he
      refine Sym2.inductionOn e fun u v huv => ?_
      exact huv⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨c, e, he⟩ ⟨c', e', he'⟩ h
    revert he he' h
    refine Sym2.inductionOn₂ e e' (fun u v u' v' huv huv' h => ?_)
    have hp : s(u.val, v.val) = s(u'.val, v'.val) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hp
    have hc : c = c' := by
      rcases hp with hp | hp
      · exact u.property.symm.trans (hp.1 ▸ u'.property)
      · exact u.property.symm.trans (hp.1 ▸ v'.property)
    subst c'
    apply congrArg (Sigma.mk c)
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e (fun u v huv => ?_)
    let c := G.connectedComponentMk u
    let a : c := ⟨u, rfl⟩
    let b : c := ⟨v, ConnectedComponent.sound huv.reachable.symm⟩
    exact ⟨⟨c, ⟨s(a, b), huv⟩⟩, rfl⟩

theorem forest_edge_card [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    Nat.card G.edgeSet + Nat.card G.ConnectedComponent = Nat.card V := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  let (c : G.ConnectedComponent) : Fintype c.toSimpleGraph.edgeSet := Fintype.ofFinite _
  calc
    _ = Nat.card (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) +
        Nat.card G.ConnectedComponent := by rw [Nat.card_congr (componentEdgesEquiv G)]
    _ = ∑ c : G.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + 1) := by
      simp [Nat.card_eq_fintype_card, Finset.sum_add_distrib]
    _ = ∑ c : G.ConnectedComponent, Nat.card c :=
      Finset.sum_congr rfl fun c _ =>
        (isTree_iff_connected_and_card.mp (hG.isTree_connectedComponent c)).2
    _ = Nat.card (Σ c : G.ConnectedComponent, {u : V // G.connectedComponentMk u = c}) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [← Nat.card_eq_fintype_card]
        rfl
    _ = Nat.card V := Nat.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)

theorem quotientGraph_isTree [Finite V] {F T : SimpleGraph V}
    (hT : T.IsTree) (hle : F ≤ T) :
    (quotientGraph F.connectedComponentMk T).IsTree :=
  quotientGraph_isTree_of_card hT hle (forest_edge_card (hT.isAcyclic.anti hle))

theorem quotientGraph_mono {p : V → B} {F G : SimpleGraph V} (h : F ≤ G) :
    quotientGraph p F ≤ quotientGraph p G := fun _ _ hab => by
  obtain ⟨hne, u, v, huv, hu, hv⟩ := quotientGraph_adj_iff.mp hab
  exact quotientGraph_adj_iff.mpr ⟨hne, u, v, h huv, hu, hv⟩

theorem quotientGraph_comap_cube [Finite V] {d : ℕ} {T : SimpleGraph V}
    {f : V → Fin d → Fin 2} {B : Set (Fin d)}
    (hT : T.IsTree) (hle : T ≤ (OMA.S_oeis_a355997.cubeGraph d).comap f)
    (hB : ∀ i ∈ B, ∃ e, crosses f i e ∧ ∀ a ∈ T.edgeSet, crosses f i a → a = e) :
    quotientGraph (keepAxes T f B).connectedComponentMk
        ((OMA.S_oeis_a355997.cubeGraph d).comap f) =
      quotientGraph (keepAxes T f B).connectedComponentMk T := by
  apply le_antisymm _ (quotientGraph_mono hle)
  intro a b hab
  obtain ⟨hne, u, v, huv, hu, hv⟩ := quotientGraph_adj_iff.mp hab
  have hn : ¬ (keepAxes T f B).Reachable u v := fun h => hne (hu ▸ hv ▸ ConnectedComponent.sound h)
  obtain ⟨x, y, hxy, hx, hy⟩ := outside_edge_locality hT.connected hB huv hn
  exact quotientGraph_adj_iff.mpr
    ⟨hne, x, y, hxy, (ConnectedComponent.sound hx).symm.trans hu,
      (ConnectedComponent.sound hy).symm.trans hv⟩

theorem isBridge_of_quotient_unique {p : V → B} {G : SimpleGraph V}
    {u v : V} (h : (quotientGraph p G).IsBridge s(p u, p v))
    (hu : ∀ x y, G.Adj x y → s(p x, p y) = s(p u, p v) → s(x, y) = s(u, v)) :
    G.IsBridge s(u, v) := by
  rw [isBridge_iff] at h ⊢
  intro hr
  apply h
  apply (reachable_quotientGraph (p := p) hr).mono
  intro a b hab
  obtain ⟨hne, x, y, hxy, rfl, rfl⟩ := quotientGraph_adj_iff.mp hab
  have hh := deleteEdges_adj.mp hxy
  exact deleteEdges_adj.mpr
    ⟨quotientGraph_adj_iff.mpr ⟨hne, x, y, hh.1, rfl, rfl⟩,
      fun he => hh.2 (Set.mem_singleton_iff.mpr (hu x y hh.1 (Set.mem_singleton_iff.mp he)))⟩
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
section

variable {V : Type} [DecidableEq V] [Fintype V] {r : V}

def rootDepth (f : V → V) (h : Reaches r f) (v : V) : ℕ :=
  Nat.find (h v)

omit [Fintype V] in
theorem rootDepth_zero_iff {f : V → V} (h : Reaches r f) (v : V) :
    rootDepth f h v = 0 ↔ v = r := by
  constructor
  · intro hv
    have hspec := Nat.find_spec (h v)
    change f^[rootDepth f h v] v = r at hspec
    simpa [hv] using hspec
  · intro hv
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (h v) (show f^[0] v = r from hv))

omit [Fintype V] in
theorem rootDepth_succ {f : V → V} (h : Reaches r f) {v : V} (hv : v ≠ r) :
    rootDepth f h v = rootDepth f h (f v) + 1 := by
  have h1 : rootDepth f h v ≤ rootDepth f h (f v) + 1 := by
    apply Nat.find_min' (h v)
    rw [Function.iterate_succ_apply]
    exact Nat.find_spec (h (f v))
  have hpos := Nat.pos_of_ne_zero (fun hz => hv ((rootDepth_zero_iff h v).mp hz))
  have h2 : rootDepth f h (f v) ≤ rootDepth f h v - 1 := by
    refine Nat.find_min' (h (f v)) ?_
    rw [← Function.iterate_succ_apply, show (rootDepth f h v - 1).succ = rootDepth f h v by omega]
    exact Nat.find_spec (h v)
  apply Nat.le_antisymm h1
  simpa only [Nat.sub_add_cancel hpos] using Nat.add_le_add_right h2 1

def parentEdge (p : {v : V // v ≠ r} → V) (v : {v : V // v ≠ r}) : Sym2 V :=
  s(v.val, p v)

def parentGraph (p : {v : V // v ≠ r} → V) : SimpleGraph V :=
  fromEdgeSet (Set.range (parentEdge p))

omit [DecidableEq V] [Fintype V] in
theorem parentGraph_adj_iff {p : {v : V // v ≠ r} → V} {u v : V} :
    (parentGraph p).Adj u v ↔ u ≠ v ∧
      (∃ i, parentEdge p i = s(u, v)) :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

omit [Fintype V] in
theorem depth_parent {p : {v : V // v ≠ r} → V} (h : Reaches r (extendParent r p))
    (v : {v : V // v ≠ r}) :
    rootDepth _ h v.val = rootDepth _ h (p v) + 1 := by
  simpa only [extendParent_nonroot] using rootDepth_succ h v.property

omit [Fintype V] in
theorem parentEdge_injective {p : {v : V // v ≠ r} → V} (h : Reaches r (extendParent r p)) :
    Function.Injective (parentEdge p) := by
  intro v w he
  change s(v.val, p v) = s(w.val, p w) at he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨he, _⟩ | ⟨hvw, hwv⟩
  · exact Subtype.ext he
  · have hv := depth_parent h v
    have hw := depth_parent h w
    rw [hvw, hwv] at hv
    omega

omit [Fintype V] in
theorem parentGraph_adj {p : {v : V // v ≠ r} → V} (h : Reaches r (extendParent r p))
    (v : {v : V // v ≠ r}) : (parentGraph p).Adj v.val (p v) := by
  have hd := depth_parent h v
  exact parentGraph_adj_iff.mpr ⟨fun he => by rw [he] at hd; omega, ⟨v, rfl⟩⟩

omit [DecidableEq V] [Fintype V] in
theorem parentGraph_le {p : {v : V // v ≠ r} → V} {G : SimpleGraph V}
    (hp : ∀ v, G.Adj v.val (p v)) : parentGraph p ≤ G := by
  intro u v huv
  obtain ⟨_, i, hi⟩ := parentGraph_adj_iff.mp huv
  have hh : parentEdge p i ∈ G.edgeSet := hp i
  exact (show s(u, v) ∈ G.edgeSet from hi ▸ hh)

omit [Fintype V] in
theorem parentGraph_connected {p : {v : V // v ≠ r} → V}
    (h : Reaches r (extendParent r p)) : (parentGraph p).Connected := by
  let H := parentGraph (r := r) p
  let f := extendParent r p
  have hh (k : ℕ) : ∀ v : V, f^[k] v = r → H.Reachable v r := by
    induction k with
    | zero =>
      intro v hv
      change v = r at hv
      exact Eq.mpr (congrArg (fun w => H.Reachable w r) hv) Reachable.rfl
    | succ k ih =>
      intro v hk
      by_cases hv : v = r
      · exact Eq.mpr (congrArg (fun w => H.Reachable w r) hv) Reachable.rfl
      · let i : {v : V // v ≠ r} := ⟨v, hv⟩
        have hq : H.Reachable v (p i) := (parentGraph_adj h i).reachable
        rw [Function.iterate_succ_apply,
          show f v = p i from extendParent_nonroot r p i] at hk
        exact hq.trans (ih _ hk)
  have hr (v : V) : H.Reachable v r := hh (h v).choose v (h v).choose_spec
  exact { preconnected := fun u v => (hr u).trans (hr v).symm, nonempty := ⟨r⟩ }

noncomputable def parentGraphEdgesEquiv {p : {v : V // v ≠ r} → V}
    (h : Reaches r (extendParent r p)) : {v : V // v ≠ r} ≃ (parentGraph p).edgeSet := by
  let f : {v : V // v ≠ r} → (parentGraph p).edgeSet := fun v =>
    ⟨parentEdge p v, parentGraph_adj h v⟩
  refine Equiv.ofBijective f ⟨fun _ _ he => parentEdge_injective h (congrArg Subtype.val he), ?_⟩
  rintro ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e fun u v huv => ?_
  obtain ⟨_, i, hi⟩ := parentGraph_adj_iff.mp huv
  exact ⟨i, Subtype.ext hi⟩

theorem parentGraph_isTree {p : {v : V // v ≠ r} → V}
    (h : Reaches r (extendParent r p)) : (parentGraph p).IsTree := by
  classical
  apply isTree_iff_connected_and_card.mpr
  refine ⟨parentGraph_connected h, ?_⟩
  rw [← Nat.card_congr (parentGraphEdgesEquiv h), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega
end
end A355997
namespace A355997

open SimpleGraph
section

variable {V : Type} [DecidableEq V] [Fintype V] {r : V}

omit [Fintype V] in
theorem parentDepth_eq_dist {p : {v : V // v ≠ r} → V}
    (h : Reaches r (extendParent r p)) (v : V) :
    rootDepth _ h v = (parentGraph p).dist v r := by
  have hr := (rootDepth_zero_iff h r).mpr rfl
  have hw {u w : V} (q : (parentGraph p).Walk u w) :
      rootDepth _ h u ≤ rootDepth _ h w + q.length := by
    induction q with
    | nil => simp
    | @cons u z w huz q ih =>
      obtain ⟨_, i, hi⟩ := parentGraph_adj_iff.mp huz
      have hd := depth_parent h i
      change s(i.val, p i) = s(u, z) at hi
      rw [Sym2.eq_iff] at hi
      rcases hi with ⟨he, he'⟩ | ⟨he, he'⟩ <;>
        rw [he, he'] at hd <;> rw [Walk.length_cons] <;> omega
  have h1 : rootDepth _ h v ≤ (parentGraph p).dist v r := by
    obtain ⟨q, hq⟩ := (parentGraph_connected h).exists_walk_length_eq_dist v r
    simpa [hq, hr] using hw q
  have h2 (k : ℕ) (w : V) (hk : (extendParent r p)^[k] w = r) :
      (parentGraph p).dist w r ≤ k := by
    induction k generalizing w with
    | zero =>
      change w = r at hk
      simp [hk]
    | succ k ih =>
      by_cases he : w = r
      · simp [he]
      · let i : {v : V // v ≠ r} := ⟨w, he⟩
        have hq := parentGraph_adj h i
        rw [Function.iterate_succ_apply,
          show extendParent r p w = p i from extendParent_nonroot r p i] at hk
        have ht := (parentGraph_connected h).dist_triangle (u := w) (v := p i) (w := r)
        rw [dist_eq_one_iff_adj.mpr hq] at ht
        have := ih _ hk
        omega
  exact le_antisymm h1 (h2 _ _ (Nat.find_spec (h v)))

omit [Fintype V] in
theorem parentGraph_injective {p q : {v : V // v ≠ r} → V}
    (hp : Reaches r (extendParent r p)) (hq : Reaches r (extendParent r q))
    (he : parentGraph p = parentGraph q) : p = q := by
  funext v
  have hv := parentGraph_adj hp v
  rw [he, parentGraph_adj_iff] at hv
  obtain ⟨_, w, hw⟩ := hv
  change s(w.val, q w) = s(v.val, p v) at hw
  rw [Sym2.eq_iff] at hw
  rcases hw with ⟨h, h'⟩ | ⟨h, h'⟩
  · have : w = v := Subtype.ext h
    simpa [this] using h'.symm
  · have hd := depth_parent hp v
    have hd' := depth_parent hq w
    rw [parentDepth_eq_dist, parentDepth_eq_dist, he] at hd
    rw [parentDepth_eq_dist, parentDepth_eq_dist, h, h'] at hd'
    omega

abbrev GraphParents (G : SimpleGraph V) (r : V) :=
  {p : {v : V // v ≠ r} → V // Reaches r (extendParent r p) ∧ ∀ v, G.Adj v.val (p v)}

omit [DecidableEq V] [Fintype V] in
theorem exists_adj_dist_down {T : SimpleGraph V} (hT : T.Connected)
    (v : {v : V // v ≠ r}) :
    ∃ w, T.Adj v.val w ∧ T.dist v.val r = T.dist w r + 1 := by
  obtain ⟨p, hp⟩ := hT.exists_walk_length_eq_dist v.val r
  have hne := Walk.not_nil_of_ne v.property (p := p)
  use p.snd, p.adj_snd hne
  have hu := dist_le p.tail
  have hv := hT.dist_triangle (u := v.val) (v := p.snd) (w := r)
  rw [dist_eq_one_iff_adj.mpr (p.adj_snd hne)] at hv
  have hw := p.length_tail_add_one hne
  omega

noncomputable def graphParentsEquiv (G : SimpleGraph V) (r : V) :
    GraphParents G r ≃ SpanningTrees G := by
  let f : GraphParents G r → SpanningTrees G := fun p =>
    ⟨parentGraph p.val, parentGraph_le p.property.2, parentGraph_isTree p.property.1⟩
  refine Equiv.ofBijective f ⟨fun p q h => Subtype.ext
    (parentGraph_injective p.property.1 q.property.1 (congrArg Subtype.val h)), ?_⟩
  rintro ⟨T, hle, hT⟩
  let p (v : {v : V // v ≠ r}) := (exists_adj_dist_down hT.connected v).choose
  have ha (v : {v : V // v ≠ r}) := (exists_adj_dist_down hT.connected v).choose_spec
  have hp : Reaches r (extendParent r p) := by
    have aux (k : ℕ) : ∀ v : V, T.dist v r = k → ∃ j, (extendParent r p)^[j] v = r := by
      intro v hv
      induction k generalizing v with
      | zero => exact ⟨0, hT.connected.dist_eq_zero_iff.mp hv⟩
      | succ k ih =>
        have hne : v ≠ r := by rintro rfl; simp at hv
        let w : {v : V // v ≠ r} := ⟨v, hne⟩
        have hh : T.dist v r = T.dist (p w) r + 1 := (ha w).2
        obtain ⟨j, hj⟩ := ih (p w) (by omega)
        exact ⟨j + 1, by
          rw [Function.iterate_succ_apply,
            show extendParent r p v = p w from extendParent_nonroot r p w]
          exact hj⟩
    exact fun v => aux (T.dist v r) v rfl
  refine ⟨⟨p, hp, fun v => hle (ha v).1⟩, Subtype.ext ?_⟩
  change parentGraph p = T
  have hleP : parentGraph p ≤ T := parentGraph_le (fun v => (ha v).1)
  have hm := (hT.connected.maximal_le_isAcyclic_iff_isTree hleP).mpr (parentGraph_isTree hp)
  exact hm.eq_of_le ⟨le_rfl, hT.isAcyclic⟩ hleP
end
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
variable {V : Type}

abbrev SpanningForests (F : SimpleGraph V) :=
  {K : SimpleGraph V // K ≤ F ∧ K.IsAcyclic ∧ K.Reachable = F.Reachable}

def removedEdges (G F : SimpleGraph V) : SimpleGraph V :=
  fromEdgeSet (G.edgeSet \ F.edgeSet)

theorem removedEdges_adj {G F : SimpleGraph V} {u v : V} :
    (removedEdges G F).Adj u v ↔ G.Adj u v ∧ ¬ F.Adj u v := by
  exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne⟩⟩

theorem augment_isTree {G F : SimpleGraph V} (hG : G.Connected) (hle : F ≤ G)
    (hb : ∀ e ∈ G.edgeSet, e ∉ F.edgeSet → G.IsBridge e) (K : SpanningForests F) :
    (K.val ⊔ removedEdges G F).IsTree := by
  have hsub : K.val ⊔ removedEdges G F ≤ G :=
    sup_le (K.property.1.trans hle) fun _ _ h => (removedEdges_adj.mp h).1
  have hr {u v : V} (h : G.Adj u v) : (K.val ⊔ removedEdges G F).Reachable u v := by
    classical
    by_cases hf : F.Adj u v
    · exact (show K.val.Reachable u v by rw [K.property.2.2]; exact hf.reachable).mono le_sup_left
    · exact (show (K.val ⊔ removedEdges G F).Adj u v from
        Or.inr (removedEdges_adj.mpr ⟨h, hf⟩)).reachable
  refine ⟨{ preconnected := fun u v => ?_, nonempty := hG.nonempty }, ?_⟩
  · obtain ⟨p⟩ := hG u v
    induction p with
    | nil => exact Reachable.rfl
    | cons ha _ ih => exact (hr ha).trans ih
  · intro u p hp
    have hmem (e : Sym2 V) (he : e ∈ p.edges) : e ∈ K.val.edgeSet := by
      have hm := p.edges_subset_edgeSet he
      rw [edgeSet_sup] at hm
      rcases hm with hm | hm
      · exact hm
      · rw [removedEdges, edgeSet_fromEdgeSet] at hm
        have hbridge := hb e hm.1.1 hm.1.2
        exact False.elim (hbridge.notMem_edges_of_isCycle (hp.mapLe hsub)
          (by simpa using he))
    exact K.property.2.1 (p.transfer _ hmem) (hp.transfer hmem)

theorem augment_le {G F : SimpleGraph V} (hle : F ≤ G) (K : SpanningForests F) :
    K.val ⊔ removedEdges G F ≤ G :=
  sup_le (K.property.1.trans hle) fun _ _ h => (removedEdges_adj.mp h).1

theorem inf_augment {F G : SimpleGraph V} (K : SpanningForests F) :
    (K.val ⊔ removedEdges G F) ⊓ F = K.val := by
  ext u v
  change ((K.val.Adj u v ∨ (removedEdges G F).Adj u v) ∧ F.Adj u v) ↔ K.val.Adj u v
  rw [removedEdges_adj]
  exact ⟨fun h => h.1.elim id (fun hh => False.elim (hh.2 h.2)),
    fun h => ⟨Or.inl h, K.property.1 h⟩⟩

noncomputable def spanningTreesEquivForests {G F : SimpleGraph V} (hG : G.Connected)
    (hle : F ≤ G) (hb : ∀ e ∈ G.edgeSet, e ∉ F.edgeSet → G.IsBridge e) :
    SpanningForests F ≃ SpanningTrees G := by
  classical
  let f : SpanningForests F → SpanningTrees G := fun K =>
    ⟨K.val ⊔ removedEdges G F, augment_le hle K, augment_isTree hG hle hb K⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro K L h
    apply Subtype.ext
    have he : K.val ⊔ removedEdges G F = L.val ⊔ removedEdges G F := congrArg Subtype.val h
    rw [← inf_augment (G := G) K, he, inf_augment]
  · rintro ⟨T, ht, hT⟩
    obtain ⟨K, hkT, hkF, hkA, hkR⟩ :=
      exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic (inf_le_right : T ⊓ F ≤ F)
        (hT.isAcyclic.anti inf_le_left)
    let K' : SpanningForests F := ⟨K, hkF, hkA, hkR⟩
    refine ⟨K', Subtype.ext ?_⟩
    change K ⊔ removedEdges G F = T
    have hsub : T ≤ K ⊔ removedEdges G F := by
      intro u v huv
      change K.Adj u v ∨ (removedEdges G F).Adj u v
      by_cases hf : F.Adj u v
      · exact Or.inl (hkT ⟨huv, hf⟩)
      · exact Or.inr (removedEdges_adj.mpr ⟨ht huv, hf⟩)
    have hm := (hG.maximal_le_isAcyclic_iff_isTree ht).mpr hT
    exact (hm.eq_of_le ⟨augment_le hle K', (augment_isTree hG hle hb K').isAcyclic⟩ hsub).symm
end A355997
namespace A355997

open SimpleGraph
variable {V : Type} {F : SimpleGraph V}

def restrictForest (K : SpanningForests F) (c : F.ConnectedComponent) :
    SpanningTrees c.toSimpleGraph := by
  classical
  refine ⟨K.val.induce c.supp, fun _ _ h => K.property.1 h, ?_⟩
  have hcc (a b : c) : (K.val.induce c.supp).Reachable a b := by
    have hr : K.val.Reachable a.val b.val :=
      by rw [K.property.2.2]; exact c.reachable_of_mem_supp a.property b.property
    obtain ⟨p⟩ := hr
    have h (v : V) (hv : v ∈ p.support) : v ∈ c.supp := by
      exact c.mem_supp_iff v |>.mpr
        ((ConnectedComponent.sound ((p.takeUntil v hv).reachable.mono K.property.1)).symm.trans
          a.property)
    exact ⟨(p.induce _ h).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  refine ⟨{ preconnected := hcc, nonempty := c.connected_toSimpleGraph.nonempty }, K.property.2.1.induce _⟩

def assembleForest (K : ∀ c : F.ConnectedComponent, SpanningTrees c.toSimpleGraph) :
    SimpleGraph V :=
  ⨆ c : F.ConnectedComponent, (K c).val.spanningCoe

theorem assembleForest_adj (K : ∀ c : F.ConnectedComponent, SpanningTrees c.toSimpleGraph)
    (u v : V) :
    (assembleForest K).Adj u v ↔
      ∃ (c : F.ConnectedComponent) (hu : u ∈ c.supp) (hv : v ∈ c.supp),
        (K c).val.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [assembleForest, iSup_adj, spanningCoe, map_adj, Function.Embedding.subtype_apply,
    Subtype.exists]
  constructor
  · rintro ⟨c, a, ha, b, hb, hab, rfl, rfl⟩
    exact ⟨c, ha, hb, hab⟩
  · rintro ⟨c, ha, hb, hab⟩
    exact ⟨c, u, ha, v, hb, hab, rfl, rfl⟩

theorem assembleForest_le (K : ∀ c : F.ConnectedComponent, SpanningTrees c.toSimpleGraph) :
    assembleForest K ≤ F := by
  intro u v huv
  obtain ⟨c, hu, hv, hadj⟩ := (assembleForest_adj K u v).mp huv
  exact (K c).property.1 hadj

theorem assembleForest_induce (K : ∀ c : F.ConnectedComponent, SpanningTrees c.toSimpleGraph)
    (c : F.ConnectedComponent) :
    (assembleForest K).induce c.supp = (K c).val := by
  ext u v
  change (assembleForest K).Adj u.val v.val ↔ (K c).val.Adj u v
  rw [assembleForest_adj]
  constructor
  · rintro ⟨c', hu, hv, hadj⟩
    have he : c' = c := hu.symm.trans u.property
    cases he
    exact hadj
  · intro h
    exact ⟨c, u.property, v.property, h⟩

def assembledSpanningForest (K : ∀ c : F.ConnectedComponent, SpanningTrees c.toSimpleGraph) :
    SpanningForests F := by
  refine ⟨assembleForest K, assembleForest_le K, ?_, ?_⟩
  · classical
    intro v p hp
    let c := F.connectedComponentMk v
    have hm (u : V) (hu : u ∈ p.support) : u ∈ c.supp := by
      exact (ConnectedComponent.sound ((p.takeUntil u hu).reachable.mono
        (assembleForest_le K))).symm
    let v' : c := ⟨v, rfl⟩
    let q : ((assembleForest K).induce c.supp).Walk v' v' :=
      (p.induce _ hm).copy (Subtype.ext rfl) (Subtype.ext rfl)
    have hqp : q.IsCycle := by
      -- The vertex inclusion sends the induced walk back to the original walk.
      have hmap : q.map (Embedding.induce c.supp).toHom = p := by
        simp [q, Walk.map_induce]
      exact (hmap ▸ hp).of_map
    have ha : ((assembleForest K).induce c.supp).IsAcyclic :=
      assembleForest_induce K c ▸ (K c).property.2.isAcyclic
    exact ha q hqp
  · funext u v
    apply propext
    constructor
    · intro h
      exact h.mono (assembleForest_le K)
    · intro h
      let c := F.connectedComponentMk u
      let a : c := ⟨u, rfl⟩
      let b : c := ⟨v, (ConnectedComponent.sound h).symm⟩
      have hq : ((assembleForest K).induce c.supp).Reachable a b :=
        assembleForest_induce K c ▸ (K c).property.2.connected a b
      exact hq.map (Embedding.induce c.supp).toHom

def spanningForestsEquivComponentTrees (F : SimpleGraph V) :
    SpanningForests F ≃ (∀ c : F.ConnectedComponent, SpanningTrees c.toSimpleGraph) where
  toFun K c := restrictForest K c
  invFun := assembledSpanningForest
  left_inv K := by
    apply Subtype.ext
    ext u v
    change (assembleForest (restrictForest K)).Adj u v ↔ K.val.Adj u v
    rw [assembleForest_adj]
    constructor
    · rintro ⟨_, _, _, h⟩
      exact h
    · intro h
      exact ⟨F.connectedComponentMk u, rfl,
        (ConnectedComponent.sound (K.property.1 h).reachable).symm, h⟩
  right_inv K := by
    funext c
    apply Subtype.ext
    exact assembleForest_induce K c

theorem card_spanningTrees_eq_product [Finite V] {G F : SimpleGraph V} (hG : G.Connected)
    (hle : F ≤ G) (hb : ∀ e ∈ G.edgeSet, e ∉ F.edgeSet → G.IsBridge e) :
    Nat.card (SpanningTrees G) =
      ∏ c ∈ @Finset.univ F.ConnectedComponent (Fintype.ofFinite _),
        Nat.card (SpanningTrees c.toSimpleGraph) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let (c : F.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  let (c : F.ConnectedComponent) : Fintype (SpanningTrees c.toSimpleGraph) := by
    unfold SpanningTrees
    infer_instance
  let e := (spanningTreesEquivForests hG hle hb).symm.trans
    (spanningForestsEquivComponentTrees F)
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card, Fintype.card_pi]
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {V : Type*} {d : ℕ} {T : SimpleGraph V} {f : V → Fin d → Fin 2}
variable {B : Set (Fin d)}

/-- A crossing between two components determines the unique coordinate in which
their fixed coordinates differ. -/
theorem adjacency_across_pieces (hT : T.Connected)
    (hle : T ≤ (cubeGraph d).comap f)
    (hB : ∀ i ∈ B, ∃ e, crosses f i e ∧ ∀ a ∈ T.edgeSet, crosses f i a → a = e)
    {u v : V} (hn : ¬ (keepAxes T f B).Reachable u v) :
    (cubeGraph d).Adj (f u) (f v) ↔
      (quotientGraph (keepAxes T f B).connectedComponentMk T).Adj
        ((keepAxes T f B).connectedComponentMk u) ((keepAxes T f B).connectedComponentMk v) ∧
      ∀ i ∉ B, f u i = f v i := by
  constructor
  · intro hadj
    obtain ⟨a, b, hab, ha, hb⟩ := outside_edge_locality hT hB hadj hn
    refine ⟨quotientGraph_adj_iff.mpr
      ⟨fun h => hn (ConnectedComponent.exact h), a, b, hab,
        (ConnectedComponent.sound ha).symm, (ConnectedComponent.sound hb).symm⟩, ?_⟩
    obtain ⟨j, hne, he⟩ := hadj
    intro i hi
    apply he i
    rintro rfl
    exact hn ((reachable_keepAxes_iff hT f B hB u v).mpr
      (fun j hj => he j (fun hj' => hi (hj' ▸ hj))))
  · rintro ⟨ha, hr⟩
    obtain ⟨_, a, b, hab, ha, hb⟩ := quotientGraph_adj_iff.mp ha
    have ha' := (reachable_keepAxes_iff hT f B hB a u).mp (ConnectedComponent.exact ha)
    have hb' := (reachable_keepAxes_iff hT f B hB b v).mp (ConnectedComponent.exact hb)
    obtain ⟨i, hne, he⟩ := hle hab
    have hi : i ∈ B := by
      by_contra hi
      apply hn
      apply (reachable_keepAxes_iff hT f B hB u v).mpr
      intro j hj
      exact (ha' j hj).symm.trans ((he j (fun h => hi (h ▸ hj))).trans (hb' j hj))
    refine ⟨i, fun h => hne ((ha' i hi).trans (h.trans (hb' i hi).symm)), ?_⟩
    intro j hj
    by_cases hj' : j ∈ B
    · exact (ha' j hj').symm.trans ((he j hj).trans (hb' j hj'))
    · exact hr j hj'

theorem adjacency_within_piece (hT : T.Connected)
    (hB : ∀ i ∈ B, ∃ e, crosses f i e ∧ ∀ a ∈ T.edgeSet, crosses f i a → a = e)
    {u v : V} (hr : (keepAxes T f B).Reachable u v) :
    (cubeGraph d).Adj (f u) (f v) ↔ ∃ i, i ∉ B ∧ f u i ≠ f v i ∧
      ∀ j, j ∉ B → j ≠ i → f u j = f v j := by
  have hs := (reachable_keepAxes_iff hT f B hB u v).mp hr
  constructor
  · rintro ⟨i, hn, hi⟩
    exact ⟨i, fun h => hn (hs i h), hn, fun j _ => hi j⟩
  · rintro ⟨i, _, hn, hi⟩
    refine ⟨i, hn, fun j hj => ?_⟩
    by_cases hj' : j ∈ B
    · exact hs j hj'
    · exact hi j hj' hj
end
section

variable {V : Type*} {d : ℕ} {T : SimpleGraph V}
variable {f : V → Fin d → Fin 2} {B : Set (Fin d)}
end
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
section

variable {V : Type} [DecidableEq V] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (r : V)

def reducedLaplacian : Matrix {v : V // v ≠ r} {v : V // v ≠ r} ℚ :=
  fun v w => if v = w then G.degree v.val else if G.Adj v.val w.val then -1 else 0

abbrev NeighborAssignments :=
  ∀ v : {v : V // v ≠ r}, G.neighborSet v.val

def neighborProjection (p : NeighborAssignments G r) (v : {v : V // v ≠ r}) : V :=
  (p v).val

def reachingNeighborEquiv :
    {p : NeighborAssignments G r // Reaches r (extendParent r (neighborProjection G r p))} ≃
      GraphParents G r where
  toFun p := ⟨neighborProjection G r p.val, p.property, fun v => (p.val v).property⟩
  invFun p := ⟨fun v => ⟨p.val v, p.property.2 v⟩, p.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem det_reducedLaplacian :
    (reducedLaplacian G r).det = (Nat.card (SpanningTrees G) : ℚ) := by
  let I := {v : V // v ≠ r}
  let N (i : I) := G.neighborSet i.val
  let M (i : I) (a : N i) (j : I) : ℚ :=
    (if i = j then 1 else 0) - (if a.val = j.val then 1 else 0)
  let Good (p : NeighborAssignments G r) := Reaches r (extendParent r (neighborProjection G r p))
  classical
  have hentry (i j : I) : (∑ a : N i, M i a j) = reducedLaplacian G r i j := by
    have hcount :
        (∑ a : N i, (if a.val = j.val then 1 else 0 : ℚ)) =
          if G.Adj i.val j.val then 1 else 0 := by
      by_cases h : G.Adj i.val j.val
      · let a : N i := ⟨j.val, h⟩
        rw [if_pos h, Finset.sum_eq_single a]
        · simp [a]
        · intro b _ hb
          exact if_neg (fun h => hb (Subtype.ext h))
        · simp
      · rw [if_neg h, Finset.sum_eq_zero]
        intro a _
        apply if_neg
        intro he
        exact h (show G.Adj i.val j.val from he ▸ a.property)
    rw [show (∑ a : N i, M i a j) =
      (∑ _ : N i, (if i = j then 1 else 0 : ℚ)) -
        (∑ a : N i, (if a.val = j.val then 1 else 0 : ℚ)) by
      exact Finset.sum_sub_distrib _ _, hcount]
    by_cases he : i = j
    · subst j
      simp [reducedLaplacian, N, neighborFinset, ← card_neighborFinset_eq_degree]
    · simp [reducedLaplacian, he]
      split_ifs <;> norm_num
  have hdet (p : NeighborAssignments G r) :
      (Matrix.of fun i j => M i (p i) j).det = if Good p then 1 else 0 := by
    rw [← det_parentMatrix_compl (extendParent_root r (neighborProjection G r p))]
    congr 1
    ext i j
    simp [M, parentMatrix, Matrix.one_apply, neighborProjection]
  calc
    _ = (Matrix.of fun i j => ∑ a : N i, M i a j).det := by
      congr 1
      ext i j
      exact (hentry i j).symm
    _ = ∑ p : NeighborAssignments G r, (Matrix.of fun i j => M i (p i) j).det := by
      have hm := (Matrix.detRowAlternating (R := ℚ) (n := I)).toMultilinearMap.map_sum M
      convert hm using 1
      · congr 1
        funext i j
        simp
      · rfl
    _ = ∑ p : NeighborAssignments G r, if Good p then 1 else 0 :=
      Finset.sum_congr rfl (fun p _ => hdet p)
    _ = (Nat.card {p : NeighborAssignments G r // Good p} : ℚ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
      simp
    _ = _ := by
      exact_mod_cast Nat.card_congr ((reachingNeighborEquiv G r).trans (graphParentsEquiv G r))
end
end A355997

open scoped BigOperators
namespace A355997

theorem reindex_link_forests {X E : Type*} [DecidableEq E] (xs : Finset X) (links : Finset E)
    (available : X → Finset E) (h : ∀ x ∈ xs, available x ⊆ links)
    (w : Finset E → ℚ) :
    (∑ x ∈ xs, w (available x)) =
      ∑ s ∈ links.powerset,
        ((xs.filter fun x => s ⊆ available x).card : ℚ) * transform w s := by
  classical
  rw [reindex_weighted_sum xs available]
  calc
    _ = ∑ x ∈ xs, ∑ s ∈ links.powerset, if s ⊆ available x then transform w s else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter]
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun hs => ⟨hs.trans (h x hx), hs⟩, And.right⟩
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem reindex_link_forests_on {X E : Type*} [DecidableEq E] (xs : Finset X) (links : Finset E)
    (available : X → Finset E) (h : ∀ x ∈ xs, available x ⊆ links)
    (admissible : Finset E → Prop) [DecidablePred admissible]
    (hsub : ∀ x ∈ xs, ∀ s ⊆ available x, admissible s) (w : Finset E → ℚ) :
    (∑ x ∈ xs, w (available x)) =
      ∑ s ∈ links.powerset.filter admissible,
        ((xs.filter fun x => s ⊆ available x).card : ℚ) * transform w s := by
  classical
  rw [reindex_link_forests xs links available h]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s hs hn
  have hbad : ¬ admissible s := fun ha => hn (Finset.mem_filter.mpr ⟨hs, ha⟩)
  have he : (xs.filter fun x => s ⊆ available x) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx, hxs⟩ := Finset.mem_filter.mp hx
    exact hbad (hsub x hx s hxs)
  simp [he]
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
section

variable {A B : Type}

abbrev EdgeLift (p : A → B) (e : Sym2 B) :=
  {a : Sym2 A // Sym2.map p a = e}

noncomputable def edgeLiftEquiv (p : A → B) {u v : B} (hne : u ≠ v) :
    ({a : A // p a = u} × {b : A // p b = v}) ≃ EdgeLift p s(u, v) := by
  let f (ab : {a : A // p a = u} × {b : A // p b = v}) : EdgeLift p s(u, v) :=
    ⟨s(ab.1.val, ab.2.val), by rw [Sym2.map_mk, ab.1.property, ab.2.property]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ h
    have he : s(a,b) = s(c,d) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · exact (hne (ha.symm.trans ((congrArg p h1).trans hd))).elim
  · rintro ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e fun a b he => ?_
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
    · exact ⟨⟨⟨b, hb⟩, ⟨a, ha⟩⟩, Subtype.ext Sym2.eq_swap⟩

variable [Fintype A] [DecidableEq B] [Fintype B] (p : A → B) (r : B)

def projectedParentChoicesEquiv :
    AttachedParentChoices p r ≃
      (Σ q : GraphParents (⊤ : SimpleGraph B) r,
        ∀ v : {b : B // b ≠ r}, {a : A // p a = v.val} × {a : A // p a = q.val v}) where
  toFun x := by
    have h : Reaches r (extendParent r (p ∘ x.2.val)) := x.2.property
    let q : GraphParents (⊤ : SimpleGraph B) r := ⟨p ∘ x.2.val, h, fun v =>
      (parentGraph_adj h v).ne⟩
    exact ⟨q, fun v => ⟨x.1 v, ⟨x.2.val v, rfl⟩⟩⟩
  invFun x := by
    let q (v : {b : B // b ≠ r}) := (x.2 v).2.val
    have he : p ∘ q = x.1.val := funext fun v => (x.2 v).2.property
    exact ⟨fun v => (x.2 v).1, ⟨q, show Reaches r (extendParent r (p ∘ q)) by
      rw [he]; exact x.1.property.1⟩⟩
  left_inv x := rfl
  right_inv x := by
    obtain ⟨⟨q, hq, ha⟩, c⟩ := x
    apply Sigma.ext
    · exact Subtype.ext (funext fun v => (c v).2.property)
    · apply Function.hfunext
      · rfl
      · intro u v huv
        cases huv
        have fiberProd {C : Type} {b : B} (x : C × {a : A // p a = b}) :
            HEq ((x.1, ⟨x.2.val, rfl⟩) : C × {a : A // p a = p x.2.val}) x := by
          rcases x with ⟨x, ⟨a, ha⟩⟩
          subst b
          rfl
        exact fiberProd (c u)


noncomputable def quotientParentTreesEquiv :
    AttachedParentChoices p r ≃
      (Σ T : SpanningTrees (⊤ : SimpleGraph B), ∀ e : T.val.edgeSet, EdgeLift p e.val) := by
  refine (projectedParentChoicesEquiv p r).trans (Equiv.sigmaCongr (graphParentsEquiv ⊤ r) ?_)
  intro q
  change (∀ v : {b : B // b ≠ r}, {a : A // p a = v.val} × {a : A // p a = q.val v}) ≃
    (∀ e : (parentGraph q.val).edgeSet, EdgeLift p e.val)
  refine (Equiv.piCongrRight (fun v => edgeLiftEquiv p (parentGraph_adj q.property.1 v).ne)).trans ?_
  exact Equiv.piCongrLeft (fun e : (parentGraph q.val).edgeSet => EdgeLift p e.val)
    (parentGraphEdgesEquiv q.property.1)

include r in
theorem card_quotientParentTrees [Nonempty A] :
    (Nat.card (Σ T : SpanningTrees (⊤ : SimpleGraph B), ∀ e : T.val.edgeSet, EdgeLift p e.val) : ℚ) =
      (Fintype.card A : ℚ) ^ ((Fintype.card B : ℤ) - 2) * ∏ v : B, (massCount p v : ℚ) := by
  classical
  rw [← Nat.card_congr (quotientParentTreesEquiv p r), Nat.card_eq_fintype_card]
  exact card_attachedParentChoices p r
end
end A355997
namespace A355997

open SimpleGraph
section

variable {A : Type} {F : SimpleGraph A}

abbrev Extensions (F : SimpleGraph A) :=
  Σ Q : SpanningTrees (⊤ : SimpleGraph F.ConnectedComponent),
    ∀ e : Q.val.edgeSet, EdgeLift F.connectedComponentMk e.val

def attach (x : Extensions F) : SimpleGraph A :=
  F ⊔ fromEdgeSet (Set.range fun e => (x.2 e).val)

theorem attach_adj (x : Extensions F) {u v : A} :
    (attach x).Adj u v ↔ F.Adj u v ∨
      ∃ e : x.1.val.edgeSet, (x.2 e).val = s(u, v) := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr h.1
  · rintro (h | ⟨e, he⟩)
    · exact Or.inl h
    · apply Or.inr
      rw [fromEdgeSet_adj]
      refine ⟨⟨e, he⟩, ?_⟩
      rintro rfl
      have hmap := (x.2 e).property
      rw [he, Sym2.map_mk] at hmap
      exact x.1.val.not_isDiag_of_mem_edgeSet e.property (hmap ▸ Sym2.mk_isDiag_iff.mpr rfl)

theorem quotientGraph_attach (x : Extensions F) :
    quotientGraph F.connectedComponentMk (attach x) = x.1.val := by
  ext a b
  constructor
  · intro h
    obtain ⟨hne, u, v, huv, hu, hv⟩ := quotientGraph_adj_iff.mp h
    rcases (attach_adj x).mp huv with huv | ⟨e, he⟩
    · exact (hne (hu.symm.trans ((ConnectedComponent.sound huv.reachable).trans hv))).elim
    · have hmap := (x.2 e).property
      rw [he, Sym2.map_mk, hu, hv] at hmap
      exact (show s(a,b) ∈ x.1.val.edgeSet from hmap.symm ▸ e.property)
  · intro hab
    let e : x.1.val.edgeSet := ⟨s(a,b), hab⟩
    have hz : Sym2.map F.connectedComponentMk (x.2 e).val = s(a,b) := (x.2 e).property
    generalize hm : (x.2 e).val = z at hz
    revert hz hm
    refine Sym2.inductionOn z (fun u v hm hz => ?_)
    rw [Sym2.map_mk, Sym2.eq_iff] at hz
    rcases hz with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact quotientGraph_adj_iff.mpr ⟨hab.ne, u, v, (attach_adj x).mpr (Or.inr ⟨e, hm⟩), hu, hv⟩
    · exact quotientGraph_adj_iff.mpr ⟨hab.ne, v, u, ((attach_adj x).mpr (Or.inr ⟨e, hm⟩)).symm, hv, hu⟩

theorem attachedEdgesEquiv (x : Extensions F) :
    Nonempty ((Sum F.edgeSet x.1.val.edgeSet) ≃ (attach x).edgeSet) := by
  let f : F.edgeSet ⊕ x.1.val.edgeSet → (attach x).edgeSet := Sum.elim
    (fun e => ⟨e.val, edgeSet_mono le_sup_left e.property⟩)
    (fun e => ⟨(x.2 e).val, by
      have h : ¬ (x.2 e).val.IsDiag := by
        intro hd
        have := hd.map (f := F.connectedComponentMk)
        rw [(x.2 e).property] at this
        exact x.1.val.not_isDiag_of_mem_edgeSet e.property this
      rw [attach, edgeSet_sup, edgeSet_fromEdgeSet]
      exact Or.inr ⟨⟨e, rfl⟩, h⟩⟩)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · have hsep (z : F.edgeSet) (e : x.1.val.edgeSet) : z.val ≠ (x.2 e).val := by
      intro he
      have hg := (x.2 e).property
      rw [← he] at hg
      have hdiag (w : Sym2 A) (hw : w ∈ F.edgeSet) :
          (Sym2.map F.connectedComponentMk w).IsDiag := by
        revert hw
        refine Sym2.inductionOn w fun u v huv => ?_
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact ConnectedComponent.sound (show F.Adj u v from huv).reachable
      have hd := hdiag z.val z.property
      exact x.1.val.not_isDiag_of_mem_edgeSet e.property (hg ▸ hd)
    intro a b h
    have he := congrArg Subtype.val h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (hsep a b he).elim
    · exact (hsep b a he.symm).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      exact (x.2 a).property.symm.trans ((congrArg (Sym2.map F.connectedComponentMk) he).trans
        (x.2 b).property)
  · rintro ⟨e, he⟩
    rw [attach, edgeSet_sup, edgeSet_fromEdgeSet] at he
    rcases he with he | ⟨⟨z, rfl⟩, _⟩
    · exact ⟨Sum.inl ⟨e, he⟩, rfl⟩
    · exact ⟨Sum.inr z, rfl⟩

theorem attach_isTree [Finite A] (hF : F.IsAcyclic) (x : Extensions F) :
    (attach x).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  have hQ := x.1.property.2
  have hQ' := (isTree_iff_connected_and_card.mp hQ).2
  refine ⟨{ preconnected := fun u v => ?_, nonempty := ?_ }, ?_⟩
  · apply reachable_of_quotientGraph (p := F.connectedComponentMk) _ _ rfl rfl
    · intro a b hab
      exact (ConnectedComponent.exact hab).mono le_sup_left
    · rw [quotientGraph_attach]
      exact hQ.connected _ _
  · obtain ⟨c⟩ := hQ.connected.nonempty
    obtain ⟨a, _⟩ := c.exists_rep
    exact ⟨a⟩
  · obtain ⟨e⟩ := attachedEdgesEquiv x
    rw [← Nat.card_congr e, Nat.card_sum, Nat.add_assoc, hQ', forest_edge_card hF]

theorem connectingEdgesEquiv_val {T : SimpleGraph A} (hT : T.IsTree)
    (hle : F ≤ T) (e : connectingEdges F T) :
    (connectingEdgesEquiv hT hle e).val = Sym2.map F.connectedComponentMk e.val.val := rfl

noncomputable def attachEquiv [Finite A] (hF : F.IsAcyclic) :
    Extensions F ≃ {T : SimpleGraph A // F ≤ T ∧ T.IsTree} := by
  let f (x : Extensions F) : {T : SimpleGraph A // F ≤ T ∧ T.IsTree} :=
    ⟨attach x, le_sup_left, attach_isTree hF x⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨⟨Q, hQ⟩, xt⟩ ⟨⟨R, hR⟩, yt⟩ h
    have ha : attach (⟨⟨Q, hQ⟩, xt⟩ : Extensions F) =
        attach (⟨⟨R, hR⟩, yt⟩ : Extensions F) := congrArg Subtype.val h
    have hqr := congrArg (quotientGraph F.connectedComponentMk) ha
    rw [quotientGraph_attach, quotientGraph_attach] at hqr
    change Q = R at hqr
    subst R
    congr 1
    funext e
    apply Subtype.ext
    have he : (xt e).val ∈ (attach (⟨⟨Q, hQ⟩, xt⟩ : Extensions F)).edgeSet := by
      have hd : ¬ (xt e).val.IsDiag := fun hd =>
        Q.not_isDiag_of_mem_edgeSet e.property ((xt e).property ▸ hd.map (f := F.connectedComponentMk))
      rw [attach, edgeSet_sup, edgeSet_fromEdgeSet]
      exact Or.inr ⟨⟨e, rfl⟩, hd⟩
    rw [ha, attach, edgeSet_sup, edgeSet_fromEdgeSet] at he
    rcases he with he | ⟨⟨e', he'⟩, _⟩
    · exfalso
      have hd : (Sym2.map F.connectedComponentMk (xt e).val).IsDiag := by
        generalize heq : (xt e).val = z at he ⊢
        revert he
        refine Sym2.inductionOn z fun a b hz => ?_
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact ConnectedComponent.sound (show F.Adj a b from hz).reachable
      exact Q.not_isDiag_of_mem_edgeSet e.property ((xt e).property ▸ hd)
    · have hee : e' = e := Subtype.ext
        ((yt e').property.symm.trans ((congrArg (Sym2.map F.connectedComponentMk) he').trans
          (xt e).property))
      exact (hee ▸ he').symm
  · rintro ⟨T, hle, hT⟩
    let Q := quotientGraph F.connectedComponentMk T
    let e := connectingEdgesEquiv hT hle
    let x : Extensions F := ⟨⟨Q, le_top, quotientGraph_isTree hT hle⟩, fun v =>
      ⟨(e.symm v).val.val, (connectingEdgesEquiv_val hT hle (e.symm v)).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply v))⟩⟩
    refine ⟨x, Subtype.ext ?_⟩
    change attach x = T
    ext u v
    rw [attach_adj]
    constructor
    · rintro (h | ⟨z, hz⟩)
      · exact hle h
      · have hm := (e.symm z).val.property
        exact (show s(u,v) ∈ T.edgeSet from hz ▸ hm)
    · intro h
      classical
      by_cases hmem : F.Adj u v
      · exact Or.inl hmem
      · let z : connectingEdges F T := ⟨⟨s(u,v), h⟩, hmem⟩
        refine Or.inr ⟨e z, ?_⟩
        change (e.symm (e z)).val.val = s(u,v)
        rw [e.symm_apply_apply]
end
end A355997
namespace A355997

open SimpleGraph
open scoped BigOperators
open scoped Classical in
theorem card_tree_extensions {A : Type} [Fintype A] [Nonempty A]
    {F : SimpleGraph A} (hF : F.IsAcyclic) (r : A)
    [Fintype F.ConnectedComponent] :
    (Nat.card {T : SimpleGraph A // F ≤ T ∧ T.IsTree} : ℚ) =
      (Fintype.card A : ℚ) ^ ((Fintype.card F.ConnectedComponent : ℤ) - 2) *
        ∏ c : F.ConnectedComponent, (massCount F.connectedComponentMk c : ℚ) := by
  classical
  rw [← Nat.card_congr (attachEquiv hF)]
  exact card_quotientParentTrees F.connectedComponentMk (F.connectedComponentMk r)

theorem card_tree_extensions_eq {A : Type} [Fintype A] [Nonempty A]
    {F : SimpleGraph A} (hF : F.IsAcyclic) (r : A)
    [Fintype F.ConnectedComponent] :
    (Nat.card {T : SimpleGraph A // F ≤ T ∧ T.IsTree} : ℚ) =
      (Fintype.card A : ℚ) ^ ((Fintype.card A : ℤ) - Nat.card F.edgeSet - 2) *
        ∏ c : F.ConnectedComponent, (Nat.card c : ℚ) := by
  rw [card_tree_extensions hF r]
  have hf := forest_edge_card hF
  rw [Nat.card_eq_fintype_card (α := A),
    Nat.card_eq_fintype_card (α := F.ConnectedComponent)] at hf
  have he : (Fintype.card F.ConnectedComponent : ℤ) =
      (Fintype.card A : ℤ) - Nat.card F.edgeSet := by omega
  rw [he]
  congr 1
  apply Finset.prod_congr rfl
  intro c _
  congr 1
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun x : A => F.connectedComponentMk x = c)).symm
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
variable {V B : Type}

def keepMultipleLinks (p : V → B) (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (p u = p v ∨ ∃ a b, G.Adj a b ∧
      s(p a, p b) = s(p u, p v) ∧ s(a, b) ≠ s(u, v))
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm) (by
    rintro ⟨a, b, hab, he, hne⟩
    exact Or.inr ⟨a, b, hab, he.trans Sym2.eq_swap, fun h => hne (h.trans Sym2.eq_swap)⟩)⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem keepMultipleLinks_le (p : V → B) (G : SimpleGraph V) :
    keepMultipleLinks p G ≤ G := fun _ _ h => h.1

theorem bridge_of_not_keepMultipleLinks {p : V → B} {G : SimpleGraph V}
    (hT : (quotientGraph p G).IsTree) :
    ∀ e ∈ G.edgeSet, e ∉ (keepMultipleLinks p G).edgeSet → G.IsBridge e := by
  intro e
  refine Sym2.inductionOn e (fun u v huv h => ?_)
  have hne : p u ≠ p v := fun he => h ⟨huv, Or.inl he⟩
  apply isBridge_of_quotient_unique
    (p := p) (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic
      (quotientGraph_adj_iff.mpr ⟨hne, u, v, huv, rfl, rfl⟩))
  intro a b hab he
  classical
  by_contra h'
  exact h ⟨huv, Or.inr ⟨a,b,hab,he,h'⟩⟩

theorem spanning_card_multiple_links [Finite V] {p : V → B} {G : SimpleGraph V}
    (hG : G.Connected) (hT : (quotientGraph p G).IsTree) :
    Nat.card (SpanningTrees G) =
      ∏ c ∈ @Finset.univ (keepMultipleLinks p G).ConnectedComponent (Fintype.ofFinite _),
        Nat.card (SpanningTrees c.toSimpleGraph) :=
  card_spanningTrees_eq_product hG (keepMultipleLinks_le p G)
    (bridge_of_not_keepMultipleLinks hT)
end A355997
namespace A355997

theorem rawTerm_eq_label_factors (n r v e sym stab : ℕ) (w : ℚ)
    (hn : 8 ≤ n) (hv : v ≤ n) (hr : r ≤ n - 4) (hs : 0 < sym) (ht : 0 < stab) :
    rawTerm n r v e (48 * w / (r.factorial * sym * stab : ℕ)) =
      (2 : ℚ) ^ (n - 4) * ((n - 4).choose r : ℚ) * (n - 4 - r).factorial *
        (n.descFactorial v : ℚ) * (n : ℚ) ^ ((n : ℤ) - r - e - 5) * w /
          (n.factorial * sym * stab : ℕ) := by
  have hchoose :
      ((n - 4).choose r : ℚ) * (r.factorial : ℚ) * ((n - 4 - r).factorial : ℚ) =
        ((n - 4).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have hdesc : ((n - v).factorial : ℚ) * (n.descFactorial v : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hv
  have hfacN : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfacV : ((n - v).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacR : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hsym : (sym : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  have hstab : (stab : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
  rw [rawTerm, if_pos hv, show (n : ℤ) - 4 = ((n - 4 : ℕ) : ℤ) by omega, zpow_natCast]
  push_cast
  have hdesc0 : (n.descFactorial v : ℚ) ≠ 0 := fun hz => hfacN (by rw [← hdesc, hz, mul_zero])
  rw [← hchoose, ← hdesc]
  field_simp
end A355997
namespace A355997.Local

open OMA.S_oeis_a355997 (cubeGraph)
def word (r x : ℕ) (i : Fin r) : Fin 2 := if x.testBit i.val then 1 else 0

theorem word_bijective (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) :
    Function.Bijective (fun x : Fin (2 ^ r) => word r x.val) := by
  obtain ⟨hr₁, hr₂⟩ := hr
  interval_cases r <;> decide +kernel

noncomputable def wordEquiv (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) :
    Fin (2 ^ r) ≃ (Fin r → Fin 2) :=
  Equiv.ofBijective _ (word_bijective r hr)

theorem word_xor_lt (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) (x y : Fin (2 ^ r)) :
    x.val ^^^ y.val < 2 ^ r := by
  have h : ∀ a b : Fin (2 ^ r), a.val ^^^ b.val < 2 ^ r := by
    obtain ⟨hr₁, hr₂⟩ := hr
    interval_cases r <;> decide +kernel
  exact h x y

theorem word_adj (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) (x y : Fin (2 ^ r)) :
    (cubeGraph r).Adj (word r x.val) (word r y.val) ↔
      ∃ i : Fin r, x.val ^^^ y.val = 2 ^ i.val := by
  have h : ∀ a b : Fin (2 ^ r),
      (∃ i : Fin r, word r a.val i ≠ word r b.val i ∧
        ∀ j : Fin r, j ≠ i → word r a.val j = word r b.val j) ↔
        ∃ i : Fin r, a.val ^^^ b.val = 2 ^ i.val := by
    obtain ⟨hr₁, hr₂⟩ := hr
    interval_cases r <;> decide +kernel
  exact h x y

theorem word_changes (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) (x y : Fin (2 ^ r)) (i : Fin r)
    (h : x.val ^^^ y.val = 2 ^ i.val) :
    word r x.val i ≠ word r y.val i ∧ ∀ j : Fin r, j ≠ i → word r x.val j = word r y.val j := by
  have h' : ∀ a b : Fin (2 ^ r), ∀ k : Fin r, a.val ^^^ b.val = 2 ^ k.val →
      word r a.val k ≠ word r b.val k ∧ ∀ j : Fin r, j ≠ k → word r a.val j = word r b.val j := by
    obtain ⟨hr₁, hr₂⟩ := hr
    interval_cases r <;> decide +kernel
  exact h' x y i h
end A355997.Local

open scoped BigOperators
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {V : Type} [Fintype V] {d : ℕ} {T : SimpleGraph V} [Fintype T.edgeSet]
    {f : V → Fin d → Fin 2}
end
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
variable {A : Type} {F : SimpleGraph A} {E : Type*}

def selectedEdges (s : E → Sym2 A) : SimpleGraph A := fromEdgeSet (Set.range s)

theorem selectedEdges_mem {s : E → Sym2 A} (h : ∀ e, ¬ (s e).IsDiag) (e : E) :
    s e ∈ (selectedEdges s).edgeSet := by
  rw [selectedEdges, edgeSet_fromEdgeSet]
  exact ⟨⟨e, rfl⟩, h e⟩

theorem selected_edges_distinct {T : SimpleGraph A} (hT : T.IsTree) (hle : F ≤ T)
    {s₁ s₂ : Sym2 A} (h₁ : s₁ ∈ T.edgeSet) (h₂ : s₂ ∈ T.edgeSet) (hn : s₁ ∉ F.edgeSet)
    (hp : Sym2.map F.connectedComponentMk s₁ = Sym2.map F.connectedComponentMk s₂) :
    s₁ = s₂ := by
  revert h₁ h₂ hn hp
  refine Sym2.inductionOn₂ s₁ s₂ fun a b u v h₁ h₂ hn hp => ?_
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hp
  rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact connecting_edges_same_blocks hT hle h₁ h₂ hn ha hb
  · exact (connecting_edges_same_blocks hT hle h₁ (show T.Adj u v from h₂).symm hn
      ha hb).trans Sym2.eq_swap

theorem edge_of_quotient_NonDiag {e : Sym2 A}
    (h : ¬ (Sym2.map F.connectedComponentMk e).IsDiag) : e ∉ F.edgeSet := by
  revert h
  refine Sym2.inductionOn e (fun a b h he => ?_)
  apply h
  rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
  exact ConnectedComponent.sound (show F.Adj a b from he).reachable

def MarkChoices (S : E → Set (Sym2 A)) := ∀ e : E, S e

abbrev TreesWithMarks (F : SimpleGraph A) (S : E → Set (Sym2 A)) :=
  {T : SimpleGraph A // F ≤ T ∧ T.IsTree ∧ ∀ e : E, ∃ t ∈ S e, t ∈ T.edgeSet}

noncomputable def treesWithMarksEquiv (F : SimpleGraph A)
    (S : E → Set (Sym2 A)) (link : E → Sym2 F.ConnectedComponent)
    (hlink : ∀ e, ¬ (link e).IsDiag)
    (hS : ∀ e (t : S e), Sym2.map F.connectedComponentMk t.val = link e) :
    (Σ m : MarkChoices S, {T : SimpleGraph A //
      F ⊔ selectedEdges (fun e => (m e).val) ≤ T ∧ T.IsTree}) ≃ TreesWithMarks F S := by
  have hm (m : MarkChoices S) (e : E) : ¬ (m e).val.IsDiag := fun h =>
    hlink e (hS e (m e) ▸ h.map (f := F.connectedComponentMk))
  let f (x : (Σ m : MarkChoices S, {T : SimpleGraph A //
      F ⊔ selectedEdges (fun e => (m e).val) ≤ T ∧ T.IsTree})) :
      TreesWithMarks F S :=
    ⟨x.2.val, le_sup_left.trans x.2.property.1, x.2.property.2, fun e =>
      ⟨(x.1 e).val, (x.1 e).property,
        edgeSet_mono (le_sup_right.trans x.2.property.1) (selectedEdges_mem (hm x.1) e)⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨m, ⟨T,h₁,ht⟩⟩ ⟨m', ⟨T',h₂,ht'⟩⟩ he
    have heq : T = T' := congrArg Subtype.val he
    subst T'
    have hmark (e : E) : (m e).val = (m' e).val := by
      have hsub := le_sup_left.trans h₁
      exact selected_edges_distinct ht hsub
        (edgeSet_mono (le_sup_right.trans h₁) (selectedEdges_mem (hm m) e))
        (edgeSet_mono (le_sup_right.trans h₂) (selectedEdges_mem (hm m') e))
        (edge_of_quotient_NonDiag (fun h => hlink e (hS e (m e) ▸ h)))
        ((hS e (m e)).trans (hS e (m' e)).symm)
    have hme : m = m' := funext fun e => Subtype.ext (hmark e)
    subst m'
    rfl
  · rintro ⟨T,hFT,hT,hT'⟩
    have hTx := hT'
    choose t ht hmem using hTx
    let m : MarkChoices S := fun e => ⟨t e, ht e⟩
    have hsel : selectedEdges (fun e => (m e).val) ≤ T := by
      intro u v huv
      obtain ⟨e, he⟩ := huv.1
      exact (show s(u,v) ∈ T.edgeSet from he ▸ hmem e)
    exact ⟨⟨m, ⟨T, sup_le hFT hsel, hT⟩⟩, rfl⟩
end A355997
namespace A355997

open SimpleGraph
open scoped BigOperators
section

variable {A B : Type} {G F : SimpleGraph A} {p : A → B}

noncomputable def projectedComponentsEquiv (hG : ∀ u v, p u = p v → G.Reachable u v)
    (hp : Function.Surjective p) :
    G.ConnectedComponent ≃ (quotientGraph p G).ConnectedComponent := by
  let f : G.ConnectedComponent → (quotientGraph p G).ConnectedComponent :=
    Quot.lift ((quotientGraph p G).connectedComponentMk ∘ p)
      (fun _ _ h => ConnectedComponent.sound (reachable_quotientGraph (p := p) h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · refine ConnectedComponent.ind₂ ?_
    intro u v h
    apply ConnectedComponent.sound
    exact reachable_of_quotientGraph hG (ConnectedComponent.exact h) rfl rfl
  · intro c
    obtain ⟨b, rfl⟩ := c.exists_rep
    obtain ⟨a, rfl⟩ := hp b
    exact ⟨G.connectedComponentMk a, rfl⟩

theorem component_mass_projected [Fintype A] (hG : ∀ u v, p u = p v → G.Reachable u v)
    (hp : Function.Surjective p) (c : G.ConnectedComponent) :
    Nat.card c = Nat.card {a : A //
      (quotientGraph p G).connectedComponentMk (p a) = projectedComponentsEquiv hG hp c} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun _ => (projectedComponentsEquiv hG hp).injective.eq_iff.symm)

theorem isAcyclic_of_edges_add_components [Finite A] (h : Nat.card G.edgeSet +
    Nat.card G.ConnectedComponent = Nat.card A) : G.IsAcyclic := by
  obtain ⟨K, hle, hK, hr⟩ := G.exists_isAcyclic_reachable_eq_le
  have hk := forest_edge_card hK
  have he : Nat.card K.ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr (Quot.congrRight (fun u v => by rw [hr]))
  rw [he] at hk
  have hcard : Nat.card K.edgeSet = Nat.card G.edgeSet := by omega
  have hset : K.edgeSet = G.edgeSet := by
    apply Set.eq_of_subset_of_ncard_le (edgeSet_mono hle)
    · simpa [Nat.card_coe_set_eq] using hcard.ge
  rw [edgeSet_inj] at hset
  exact hset ▸ hK
end
section

variable {A : Type} {F : SimpleGraph A} {E : Type*}

theorem quotientGraph_addMarks {s : E → Sym2 A} :
    quotientGraph F.connectedComponentMk (F ⊔ selectedEdges s) =
      selectedEdges (Sym2.map F.connectedComponentMk ∘ s) := by
  ext a b
  rw [show selectedEdges (Sym2.map F.connectedComponentMk ∘ s) =
    fromEdgeSet (Set.range (Sym2.map F.connectedComponentMk ∘ s)) from rfl,
    fromEdgeSet_adj, quotientGraph_adj_iff]
  constructor
  · rintro ⟨hne, u, v, huv, rfl, rfl⟩
    rcases huv with h | h
    · exact (hne (ConnectedComponent.sound h.reachable)).elim
    · obtain ⟨⟨i, hi⟩, _⟩ := h
      exact ⟨⟨i, by rw [Function.comp_apply, hi, Sym2.map_mk]⟩, hne⟩
  · rintro ⟨⟨i, hi⟩, hne⟩
    change Sym2.map F.connectedComponentMk (s i) = s(a,b) at hi
    generalize he : s i = e at hi
    revert hi he
    refine Sym2.inductionOn e (fun u v he hi => ?_)
    have huv : u ≠ v := fun h => hne (by
      rw [h, Sym2.map_mk, Sym2.eq_iff] at hi
      rcases hi with hi | hi
      · exact hi.1.symm.trans hi.2
      · exact hi.2.symm.trans hi.1)
    have h : (F ⊔ selectedEdges s).Adj u v :=
      Or.inr ⟨⟨i, he⟩, huv⟩
    rw [Sym2.map_mk, Sym2.eq_iff] at hi
    rcases hi with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ⟨hne, u, v, h, hu, hv⟩
    · exact ⟨hne, v, u, h.symm, hv, hu⟩
end
end A355997
namespace A355997

open SimpleGraph
open scoped BigOperators
section

variable {A E : Type} {F : SimpleGraph A} [Fintype E]

theorem card_markedEdges [Finite A] (s : E → Sym2 A)
    (hdiag : ∀ e, ¬ (Sym2.map F.connectedComponentMk (s e)).IsDiag)
    (hinj : Function.Injective (Sym2.map F.connectedComponentMk ∘ s)) :
    Nat.card (F ⊔ selectedEdges s).edgeSet = Nat.card F.edgeSet + Fintype.card E := by
  have hs (e : E) : ¬ (s e).IsDiag := fun h => hdiag e (h.map (f := F.connectedComponentMk))
  have hn (e : E) : s e ∉ F.edgeSet := edge_of_quotient_NonDiag (hdiag e)
  have hsi : Function.Injective s := fun a b h => hinj (congrArg (Sym2.map F.connectedComponentMk) h)
  let f : F.edgeSet ⊕ E → (F ⊔ selectedEdges s).edgeSet :=
    Sum.elim (fun e => ⟨e.val, edgeSet_mono le_sup_left e.property⟩)
      (fun e => ⟨s e, edgeSet_mono le_sup_right (selectedEdges_mem hs e)⟩)
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b he
      have hh := congrArg Subtype.val he
      rcases a with a | a <;> rcases b with b | b
      · exact congrArg Sum.inl (Subtype.ext hh)
      · have he : a.val = s b := hh
        exact (hn b (he ▸ a.property)).elim
      · have he : s a = b.val := hh
        exact (hn a (he.symm ▸ b.property)).elim
      · exact congrArg Sum.inr (hsi hh)
    · rintro ⟨e, he⟩
      rw [edgeSet_sup, selectedEdges, edgeSet_fromEdgeSet] at he
      rcases he with he | ⟨⟨a, rfl⟩, _⟩
      · exact ⟨Sum.inl ⟨e,he⟩, rfl⟩
      · exact ⟨Sum.inr a, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_eq_fintype_card (α := E)]

theorem isAcyclic_addMarks [Finite A] (hF : F.IsAcyclic) (s : E → Sym2 A)
    (hdiag : ∀ e, ¬ (Sym2.map F.connectedComponentMk (s e)).IsDiag)
    (hinj : Function.Injective (Sym2.map F.connectedComponentMk ∘ s))
    (hQ : (selectedEdges (Sym2.map F.connectedComponentMk ∘ s)).IsAcyclic) :
    (F ⊔ selectedEdges s).IsAcyclic := by
  let Q := selectedEdges (Sym2.map F.connectedComponentMk ∘ s)
  have hqEdges : Nat.card Q.edgeSet = Fintype.card E := by
    let f : E → Q.edgeSet := fun e => ⟨_, selectedEdges_mem hdiag e⟩
    have hb : Function.Bijective f := by
      refine ⟨fun e e' he => hinj (congrArg Subtype.val he), ?_⟩
      rintro ⟨e, he⟩
      change e ∈ (fromEdgeSet _).edgeSet at he
      rw [edgeSet_fromEdgeSet] at he
      obtain ⟨⟨z, hz⟩, _⟩ := he
      exact ⟨z, Subtype.ext hz⟩
    exact (Nat.card_congr (Equiv.ofBijective f hb)).symm.trans Nat.card_eq_fintype_card
  have hcc := Nat.card_congr (projectedComponentsEquiv
    (G := F ⊔ selectedEdges s) (p := F.connectedComponentMk)
    (fun _ _ h => (ConnectedComponent.exact h).mono le_sup_left) Quot.mk_surjective)
  rw [quotientGraph_addMarks] at hcc
  have h1 := forest_edge_card hF
  have h2 := forest_edge_card hQ
  rw [hqEdges] at h2
  apply isAcyclic_of_edges_add_components
  rw [card_markedEdges s hdiag hinj, hcc]
  omega
end
end A355997
namespace A355997

open SimpleGraph
open scoped BigOperators
section

variable {A E : Type} [Fintype A] [Nonempty A] [Fintype E]

theorem card_trees_with_marks (F : SimpleGraph A) (hF : F.IsAcyclic)
    (S : E → Set (Sym2 A)) (link : E → Sym2 F.ConnectedComponent)
    (hlink : ∀ e, ¬ (link e).IsDiag) (hinj : Function.Injective link)
    (hS : ∀ e (t : S e), Sym2.map F.connectedComponentMk t.val = link e)
    (hQ : (selectedEdges link).IsAcyclic) :
    (Nat.card (TreesWithMarks F S) : ℚ) =
      (∏ e : E, (Nat.card (S e) : ℚ)) *
        (Fintype.card A : ℚ) ^ ((Fintype.card A : ℤ) - Nat.card F.edgeSet - Fintype.card E - 2) *
        ∏ c ∈ @Finset.univ (selectedEdges link).ConnectedComponent (Fintype.ofFinite _),
          (Nat.card {v : A // (selectedEdges link).connectedComponentMk
            (F.connectedComponentMk v) = c} : ℚ) := by
  classical
  let Q := selectedEdges link
  let fq : Fintype Q.ConnectedComponent := Fintype.ofFinite _
  let G (m : MarkChoices S) := F ⊔ selectedEdges (fun e => (m e).val)
  have hgraph (m : MarkChoices S) :
      (Sym2.map F.connectedComponentMk ∘ fun e => (m e).val) = link :=
    funext fun e => hS e (m e)
  have hquot (m : MarkChoices S) : quotientGraph F.connectedComponentMk (G m) = Q := by
    change quotientGraph F.connectedComponentMk
      (F ⊔ selectedEdges (fun e => (m e).val)) = Q
    rw [quotientGraph_addMarks, hgraph]
  let Z : ℚ :=
    (Fintype.card A : ℚ) ^ ((Fintype.card A : ℤ) - Nat.card F.edgeSet - Fintype.card E - 2) *
    ∏ c : Q.ConnectedComponent,
      (Nat.card {v : A // Q.connectedComponentMk (F.connectedComponentMk v) = c} : ℚ)
  have hT (m : MarkChoices S) :
      (Nat.card {T : SimpleGraph A // G m ≤ T ∧ T.IsTree} : ℚ) = Z := by
    let s (e : E) := (m e).val
    have hd (e : E) : ¬ (Sym2.map F.connectedComponentMk (s e)).IsDiag := by
      rw [hS e (m e)]
      exact hlink e
    have hsi : Function.Injective (Sym2.map F.connectedComponentMk ∘ s) := by
      rw [show (Sym2.map F.connectedComponentMk ∘ s) = link from hgraph m]
      exact hinj
    have hQ' : (selectedEdges (Sym2.map F.connectedComponentMk ∘ s)).IsAcyclic := by
      rw [hgraph m]
      exact hQ
    have hG : (G m).IsAcyclic := isAcyclic_addMarks hF s hd hsi hQ'
    have hE : Nat.card (G m).edgeSet = Nat.card F.edgeSet + Fintype.card E :=
      card_markedEdges s hd hsi
    let : Fintype (G m).ConnectedComponent := Fintype.ofFinite _
    rw [card_tree_extensions_eq hG (Classical.choice ‹Nonempty A›), hE, Nat.cast_add,
      sub_add_eq_sub_sub]
    unfold Z
    congr 1
    have hReach (u v : A) (h : F.connectedComponentMk u = F.connectedComponentMk v) :
        (G m).Reachable u v :=
      (ConnectedComponent.exact h).mono le_sup_left
    let ev := projectedComponentsEquiv hReach Quot.mk_surjective
    let ev' : (G m).ConnectedComponent ≃ Q.ConnectedComponent :=
      ev.trans (Equiv.cast (congrArg ConnectedComponent (hquot m)))
    refine Fintype.prod_equiv ev' _ _ (fun c => ?_)
    congr 1
    rw [component_mass_projected hReach Quot.mk_surjective c]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro a
    let ce := Equiv.cast (congrArg ConnectedComponent (hquot m))
    have hmk :
        ce ((quotientGraph F.connectedComponentMk (G m)).connectedComponentMk
          (F.connectedComponentMk a)) =
        Q.connectedComponentMk (F.connectedComponentMk a) := by
      have hr (J K : SimpleGraph F.ConnectedComponent) (hJK : J = K)
          (w : F.ConnectedComponent) :
          Equiv.cast (congrArg ConnectedComponent hJK) (J.connectedComponentMk w) =
            K.connectedComponentMk w := by
        cases hJK
        rfl
      exact hr _ _ (hquot m) _
    change _ ↔ Q.connectedComponentMk (F.connectedComponentMk a) = ce (ev c)
    rw [← hmk]
    exact ce.injective.eq_iff.symm
  let (e : E) : Fintype (S e) := Fintype.ofFinite _
  let : Fintype (MarkChoices S) := by unfold MarkChoices; infer_instance
  let (m : MarkChoices S) : Fintype {T : SimpleGraph A // G m ≤ T ∧ T.IsTree} :=
    Fintype.ofFinite _
  rw [← Nat.card_congr (treesWithMarksEquiv F S link hlink hS)]
  change (Nat.card (Σ m : MarkChoices S, {T : SimpleGraph A // G m ≤ T ∧ T.IsTree}) : ℚ) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  rw [show (∑ m : MarkChoices S,
      (Fintype.card {T : SimpleGraph A // G m ≤ T ∧ T.IsTree} : ℚ)) =
        ∑ _ : MarkChoices S, Z from Finset.sum_congr rfl fun m _ => by
          rw [← Nat.card_eq_fintype_card, hT m]]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  change (Fintype.card (∀ e : E, S e) : ℚ) * Z = _
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [← Nat.card_eq_fintype_card (α := S _)]
  dsimp only [Z, Q, fq]
  ring
end
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
section

variable {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
variable (F : SimpleGraph A)
variable (link : E → Sym2 F.ConnectedComponent) (S : E → Set (Sym2 A))

abbrev TreeExtensions := {T : SimpleGraph A // F ≤ T ∧ T.IsTree}

open scoped Classical in
noncomputable def availableMarks (T : TreeExtensions F) : Finset E :=
  Finset.univ.filter fun e => ∃ a ∈ S e, a ∈ T.val.edgeSet

def AdmissibleMarks (s : Finset E) : Prop :=
  Function.Injective (link ∘ (Subtype.val : (↑s : Type) → E)) ∧
    (selectedEdges (link ∘ (Subtype.val : (↑s : Type) → E))).IsAcyclic

omit [Nonempty A] in
theorem marks_admissible (hlink : ∀ e, ¬ (link e).IsDiag)
    (hS : ∀ e (t : S e), Sym2.map F.connectedComponentMk t.val = link e)
    (hdisj : ∀ e e', e ≠ e' → Disjoint (S e) (S e'))
    (T : TreeExtensions F) (s : Finset E) (hs : s ⊆ availableMarks F S T) :
    AdmissibleMarks F link s := by
  classical
  have he (a : s) : ∃ t ∈ S a.val, t ∈ T.val.edgeSet := (Finset.mem_filter.mp (hs a.property)).2
  choose t htS htT using he
  refine ⟨?_, ?_⟩
  · intro a b he
    have ha := hS a.val ⟨t a, htS a⟩
    have hb := hS b.val ⟨t b, htS b⟩
    have hne : t a ∉ F.edgeSet := edge_of_quotient_NonDiag (fun h => hlink a.val (ha ▸ h))
    have haeq := selected_edges_distinct T.property.2 T.property.1 (htT a) (htT b) hne
      (ha.trans (he.trans hb.symm))
    apply Subtype.ext
    by_contra hn
    exact Set.disjoint_left.mp (hdisj a.val b.val hn) (htS a) (haeq.symm ▸ htS b)
  · have hQ := quotientGraph_isTree T.property.2 T.property.1
    apply hQ.isAcyclic.anti
    intro a b hab
    obtain ⟨⟨z,hz⟩,hne⟩ := hab
    have he := (hS z.val ⟨t z, htS z⟩).trans hz
    exact ⟨⟨t z, htT z, he⟩, hne⟩

open scoped Classical in
noncomputable def forestSumWeight (s : Finset E) : ℚ :=
  let Q := selectedEdges (link ∘ (Subtype.val : (↑s : Type) → E))
  (∏ e ∈ s, (Nat.card (S e) : ℚ)) *
    (Fintype.card A : ℚ) ^ ((Fintype.card A : ℤ) - Nat.card F.edgeSet - s.card - 2) *
    ∏ c ∈ @Finset.univ Q.ConnectedComponent (Fintype.ofFinite _),
      (Nat.card {v : A // Q.connectedComponentMk (F.connectedComponentMk v) = c} : ℚ)

theorem card_extensions_with_marks (hF : F.IsAcyclic) (hlink : ∀ e, ¬ (link e).IsDiag)
    (hS : ∀ e (t : S e), Sym2.map F.connectedComponentMk t.val = link e)
    (s : Finset E) (hs : AdmissibleMarks F link s) :
    (Nat.card {T : TreeExtensions F // s ⊆ availableMarks F S T} : ℚ) =
      forestSumWeight F link S s := by
  classical
  let Q := selectedEdges (link ∘ (Subtype.val : (↑s : Type) → E))
  have h (T : TreeExtensions F) :
      s ⊆ availableMarks F S T ↔ ∀ e : s, ∃ t ∈ S e.val, t ∈ T.val.edgeSet := by
    simp only [Finset.subset_iff, availableMarks, Finset.mem_filter, Finset.mem_univ,
      true_and, Subtype.forall]
  let ev : {T : TreeExtensions F // s ⊆ availableMarks F S T} ≃
      TreesWithMarks F (fun e : s => S e.val) :=
    { toFun := fun T => ⟨T.val.val, T.val.property.1, T.val.property.2, (h T.val).mp T.property⟩
      invFun := fun T => ⟨⟨T.val,T.property.1,T.property.2.1⟩, (h _).mpr T.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr ev, card_trees_with_marks F hF _ (link ∘ Subtype.val)
    (fun e : s => hlink e.val) hs.1 (fun e => hS e.val) hs.2]
  have hprod :
      (∏ e : s, (Nat.card (S e.val) : ℚ)) = ∏ e ∈ s, (Nat.card (S e) : ℚ) :=
    Finset.prod_coe_sort (s := s) (f := fun e => (Nat.card (S e) : ℚ))
  rw [hprod, Fintype.card_coe]
  rfl

open scoped Classical in
theorem sum_tree_extensions_local_forests
    (hF : F.IsAcyclic) (hlink : ∀ e, ¬ (link e).IsDiag)
    (hS : ∀ e (t : S e), Sym2.map F.connectedComponentMk t.val = link e)
    (hdisj : ∀ e e', e ≠ e' → Disjoint (S e) (S e'))
    (w : Finset E → ℚ) :
    (∑ T ∈ @Finset.univ (TreeExtensions F) (Fintype.ofFinite _),
        w (availableMarks F S T)) =
      ∑ s ∈ Finset.univ.powerset.filter (AdmissibleMarks F link),
        forestSumWeight F link S s * transform w s := by
  classical
  rw [reindex_link_forests_on _ _ (availableMarks F S) (fun _ _ => Finset.subset_univ _)
    (AdmissibleMarks F link) (fun T _ s hs => marks_admissible F link S hlink hS hdisj T s hs)]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  rw [← card_extensions_with_marks F link S hF hlink hS s (Finset.mem_filter.mp hs).2,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg (fun n : ℕ => (n : ℚ))
  apply congrArg Finset.card
  ext x
  simp
end
end A355997
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {A : Type} {r d : ℕ}

/-- The extended tree has internal colors on the image of `axes` and one
crossing in every other color. -/
def ColorLayout (F T : SimpleGraph A) (axes : Fin r ↪ Fin d)
    (c : T.edgeSet → Fin d) : Prop :=
  (∀ e : T.edgeSet, e.val ∈ F.edgeSet ↔ c e ∈ Set.range axes) ∧
  ∀ i ∉ Set.range axes, ∃! e : T.edgeSet, c e = i

theorem layout_keepAxes_eq {F T : SimpleGraph A} {axes : Fin r ↪ Fin d}
    {c : T.edgeSet → Fin d} (h : ColorLayout F T axes c) (hle : F ≤ T)
    {f : A → Fin d → Fin 2}
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v),h⟩ = i) :
    keepAxes T f (Set.range axes)ᶜ = F := by
  ext u v
  constructor
  · intro h'
    let e : T.edgeSet := ⟨s(u,v),h'.1⟩
    apply (h.1 e).mpr
    by_contra hn
    exact ((hf u v h'.1 (c e)).mpr rfl) (h'.2 _ hn)
  · intro huv
    refine ⟨hle huv, fun i hi => ?_⟩
    by_contra hne
    have he := (hf u v (hle huv) i).mp hne
    exact hi (he ▸ (h.1 ⟨s(u,v),hle huv⟩).mp huv)

theorem layout_singleton_crossing {F T : SimpleGraph A} {axes : Fin r ↪ Fin d}
    {c : T.edgeSet → Fin d} (h : ColorLayout F T axes c)
    {f : A → Fin d → Fin 2}
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v),h⟩ = i) :
    ∀ i ∈ (Set.range axes)ᶜ, ∃ e, crosses f i e ∧
      ∀ a ∈ T.edgeSet, crosses f i a → a = e := by
  have hr (i) (e : T.edgeSet) : crosses f i e.val ↔ c e = i := by
    rcases e with ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e fun u v huv => ?_
    exact hf u v huv i
  intro i hi
  obtain ⟨e, he, hu⟩ := h.2 i hi
  exact ⟨e.val, (hr i e).mpr he, fun a ha hac =>
    congrArg (fun x : T.edgeSet => x.val) (hu ⟨a,ha⟩ ((hr i ⟨a,ha⟩).mp hac))⟩

def relativeBits (g : A → Fin r → Fin 2) (u v : A) : Fin r → Fin 2 :=
  fun i => ((g u i : ZMod 2) + (g v i : ZMod 2) : ZMod 2)

theorem relativeBits_eq_iff {u v x y : Fin 2} :
    ((u : ZMod 2) + v = (x : ZMod 2) + y) ↔ (u = v ↔ x = y) := by
  revert u v x y
  decide +kernel

theorem relativeBits_eq_of_edges {F : SimpleGraph A} {f g : A → Fin r → Fin 2}
    (h : ∀ u v, F.Adj u v → ∀ i, (f u i = f v i ↔ g u i = g v i))
    {a b : A} (hb : F.Reachable a b) :
    relativeBits f a b = relativeBits g a b := by
  funext i
  change ((f a i : ZMod 2) + f b i) = ((g a i : ZMod 2) + g b i)
  obtain ⟨p⟩ := hb
  induction p with
  | nil =>
    have hh : ∀ u v : Fin 2, ((u : ZMod 2) + u) = ((v : ZMod 2) + v) := by
      decide +kernel
    exact hh _ _
  | @cons a w b haw _ ih =>
    have haw' := relativeBits_eq_iff.mpr (h a w haw i)
    have cancel : ∀ v : Fin 2, ((v : ZMod 2) + v) = 0 := by decide +kernel
    calc
      _ = ((f a i : ZMod 2) + f w i) + ((f w i : ZMod 2) + f b i) := by
        rw [add_assoc, ← add_assoc (f w i : ZMod 2), cancel, zero_add]
      _ = ((g a i : ZMod 2) + g w i) + ((g w i : ZMod 2) + g b i) := by rw [haw', ih]
      _ = _ := by rw [add_assoc, ← add_assoc (g w i : ZMod 2), cancel, zero_add]

theorem relativeBits_equal_iff {f : A → Fin r → Fin 2} {x y u v : A}
    (h : f x = f y) :
    relativeBits f x u = relativeBits f y v ↔ f u = f v := by
  constructor
  · intro he
    funext i
    have hi := congrFun he i
    change ((f x i : ZMod 2) + f u i) = ((f y i : ZMod 2) + f v i) at hi
    rw [congrFun h i, add_right_inj] at hi
    exact hi
  · intro he
    funext i
    change ((f x i : ZMod 2) + f u i) = ((f y i : ZMod 2) + f v i)
    rw [congrFun h i, congrFun he i]

theorem layout_injective {F T : SimpleGraph A} {axes : Fin r ↪ Fin d}
    {c : T.edgeSet → Fin d} (h : ColorLayout F T axes c) (hle : F ≤ T)
    (hT : T.Connected) {f : A → Fin d → Fin 2} {g : A → Fin r → Fin 2}
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v),h⟩ = i)
    (hg : ∀ u v, F.Adj u v → ∀ i, (f u (axes i) = f v (axes i) ↔ g u i = g v i))
    (hi : ∀ u v, F.Reachable u v → g u = g v → u = v) : Function.Injective f := by
  apply (injective_iff_piece_injective hT (layout_singleton_crossing h hf)).mpr
  intro u v huv hcoord
  rw [layout_keepAxes_eq h hle hf] at huv
  apply hi u v huv
  have hr := relativeBits_eq_of_edges (f := fun u i => f u (axes i)) hg huv
  funext i
  exact (relativeBits_eq_iff.mp (congrFun hr i)).mp (hcoord (axes i) (by simp))
end
end A355997
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {A : Type} {r d : ℕ}
variable {F T : SimpleGraph A} {axes : Fin r ↪ Fin d}
variable {c : T.edgeSet → Fin d} {f : A → Fin d → Fin 2} {g : A → Fin r → Fin 2}

theorem relativeBits_cross_match {a b u v : A} :
    relativeBits g a u = relativeBits g b v ↔ relativeBits g a b = relativeBits g u v := by
  have add_eq_add (a b u v : Fin 2) :
      ((a : ZMod 2) + u = (b : ZMod 2) + v) ↔
        ((a : ZMod 2) + b = (u : ZMod 2) + v) := by
    revert a b u v
    decide +kernel
  constructor
  · intro h
    funext i
    exact (add_eq_add _ _ _ _).mp (congrFun h i)
  · intro h
    funext i
    exact (add_eq_add _ _ _ _).mpr (congrFun h i)

theorem cross_adjacency_matches (h : ColorLayout F T axes c) (hle : F ≤ T)
    (hT : T.Connected) (hsub : T ≤ (cubeGraph d).comap f)
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v),h⟩ = i)
    (hg : ∀ u v, F.Adj u v → ∀ i, (f u (axes i) = f v (axes i) ↔ g u i = g v i))
    {a b u v : A} (hTadj : T.Adj a b) (ha : F.Reachable a u) (hb : F.Reachable b v)
    (hab : ¬ F.Reachable a b) :
    (cubeGraph d).Adj (f u) (f v) ↔ relativeBits g a b = relativeBits g u v := by
  let B : Set (Fin d) := (Set.range axes)ᶜ
  have hB := layout_singleton_crossing h hf
  have hF : keepAxes T f B = F := layout_keepAxes_eq h hle hf
  have hn : ¬ (keepAxes T f B).Reachable u v := by
    rw [hF]
    exact fun h => hab (ha.trans (h.trans hb.symm))
  have hq : (quotientGraph (keepAxes T f B).connectedComponentMk T).Adj
      ((keepAxes T f B).connectedComponentMk u) ((keepAxes T f B).connectedComponentMk v) := by
    rw [hF]
    exact quotientGraph_adj_iff.mpr
      ⟨fun h => hab (ha.trans ((ConnectedComponent.exact h).trans hb.symm)),
        a, b, hTadj, ConnectedComponent.sound ha, ConnectedComponent.sound hb⟩
  have hr (i : Fin r) : f a (axes i) = f b (axes i) := by
    by_contra hne
    have he := (hf a b hTadj (axes i)).mp hne
    have hm : c ⟨s(a,b),hTadj⟩ ∈ Set.range axes := he ▸ Set.mem_range_self i
    exact hab ((show F.Adj a b from (h.1 ⟨s(a,b),hTadj⟩).mpr hm).reachable)
  have hp := relativeBits_eq_of_edges (f := fun u i => f u (axes i)) hg ha
  have hq' := relativeBits_eq_of_edges (f := fun u i => f u (axes i)) hg hb
  rw [adjacency_across_pieces hT hsub hB hn, and_iff_right hq, ← relativeBits_cross_match,
    ← hp, ← hq', relativeBits_equal_iff (funext hr)]
  constructor
  · intro h
    funext i
    exact h (axes i) (by simp)
  · intro he i hi
    have hm : i ∈ Set.range axes := by simpa [B] using hi
    obtain ⟨j, rfl⟩ := hm
    exact congrFun he j

theorem within_adjacency_matches (h : ColorLayout F T axes c) (hle : F ≤ T)
    (hT : T.Connected)
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v),h⟩ = i)
    (hg : ∀ u v, F.Adj u v → ∀ i, (f u (axes i) = f v (axes i) ↔ g u i = g v i))
    {u v : A} (huv : F.Reachable u v) :
    (cubeGraph d).Adj (f u) (f v) ↔ (cubeGraph r).Adj (g u) (g v) := by
  let B : Set (Fin d) := (Set.range axes)ᶜ
  have hB := layout_singleton_crossing h hf
  have hF : keepAxes T f B = F := layout_keepAxes_eq h hle hf
  have hr := relativeBits_eq_of_edges (f := fun u i => f u (axes i)) hg huv
  have hh (i : Fin r) : f u (axes i) = f v (axes i) ↔ g u i = g v i :=
    relativeBits_eq_iff.mp (congrFun hr i)
  rw [adjacency_within_piece hT hB (hF ▸ huv)]
  constructor
  · rintro ⟨i, hi, hne, he⟩
    have hm : i ∈ Set.range axes := by simpa [B] using hi
    obtain ⟨j, rfl⟩ := hm
    refine ⟨j, fun h => hne ((hh j).mpr h), fun k hk => (hh k).mp ?_⟩
    exact he (axes k) (by simp) (axes.injective.ne hk)
  · rintro ⟨i, hne, he⟩
    refine ⟨axes i, by simp, fun h => hne ((hh i).mp h), ?_⟩
    intro j hj hji
    have hm : j ∈ Set.range axes := by simpa [B] using hj
    obtain ⟨k, rfl⟩ := hm
    exact (hh k).mpr (he k (fun heq => hji (congrArg axes heq)))
end
end A355997
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {A : Type} {r d : ℕ}
variable {F T : SimpleGraph A} (hle : F ≤ T) (axes : Fin r ↪ Fin d)
variable (inner : F.edgeSet → Fin r)
variable (outer : connectingEdges F T ≃ {i : Fin d // i ∉ Set.range axes})

noncomputable def extendLayoutColor (e : T.edgeSet) : Fin d := by
  classical
  exact if he : e.val ∈ F.edgeSet then axes (inner ⟨e.val, he⟩) else (outer ⟨e, he⟩).val

theorem extendLayoutColor_inner (e : F.edgeSet) :
    extendLayoutColor axes inner outer ⟨e.val, edgeSet_mono hle e.property⟩ = axes (inner e) := by
  simp [extendLayoutColor, e.property]

theorem extendLayoutColor_outer (e : connectingEdges F T) :
    extendLayoutColor axes inner outer e.val = (outer e).val := by
  rcases e with ⟨e, h⟩
  rw [extendLayoutColor, dif_neg h]

include hle in
theorem extendLayoutColor_layout : ColorLayout F T axes (extendLayoutColor axes inner outer) := by
  classical
  constructor
  · intro e
    by_cases h : e.val ∈ F.edgeSet
    · simp [extendLayoutColor, h]
    · have hn := (outer ⟨e,h⟩).property
      simp [extendLayoutColor, h, hn]
  · intro i hi
    let e := outer.symm ⟨i,hi⟩
    have he : (outer e).val = i :=
      congrArg Subtype.val (outer.apply_symm_apply ⟨i,hi⟩)
    refine ⟨e.val, (extendLayoutColor_outer axes inner outer e).trans he, ?_⟩
    intro a ha
    have hna : a.val ∉ F.edgeSet := by
      intro hm
      have hca : extendLayoutColor axes inner outer a = axes (inner ⟨a.val, hm⟩) :=
        extendLayoutColor_inner hle axes inner outer ⟨a.val,hm⟩
      exact hi (ha ▸ (hca.symm ▸ Set.mem_range_self (inner ⟨a.val,hm⟩)))
    have hea : outer ⟨a,hna⟩ = outer e := Subtype.ext
      ((extendLayoutColor_outer axes inner outer ⟨a,hna⟩).symm.trans (ha.trans he.symm))
    exact congrArg Subtype.val (outer.injective hea)

include hle in
theorem cubeMap_extendLayoutColor_injective [Fintype T.edgeSet] (hT : T.IsTree)
    (root : A) (x : Fin d → Fin 2) (g : A → Fin r → Fin 2)
    (hc : ∀ u v (h : F.Adj u v) i, g u i ≠ g v i ↔ inner ⟨s(u,v),h⟩ = i)
    (hi : ∀ u v, F.Reachable u v → g u = g v → u = v) :
    Function.Injective (cubeMap T (extendLayoutColor axes inner outer) root x) := by
  apply layout_injective (extendLayoutColor_layout hle axes inner outer) hle hT.connected
    (fun u v h i => cubeMap_changes_iff T hT _ root x h i) _ hi
  intro u v huv i
  apply not_iff_not.mp
  refine (cubeMap_changes_iff T hT (extendLayoutColor axes inner outer)
    root x (hle huv) (axes i)).trans ?_
  rw [extendLayoutColor_inner hle axes inner outer ⟨s(u,v),huv⟩]
  exact axes.injective.eq_iff.trans (hc u v huv i).symm
end
end A355997
namespace A355997

open SimpleGraph
section

variable {A : Type} {r d : ℕ}
variable {F T : SimpleGraph A} (hle : F ≤ T) (axes : Fin r ↪ Fin d)

noncomputable def restrictedLayoutColor {c : T.edgeSet → Fin d}
    (h : ColorLayout F T axes c) (e : F.edgeSet) : Fin r :=
  ((h.1 ⟨e.val, edgeSet_mono hle e.property⟩).mp e.property).choose

theorem restrictedLayoutColor_spec {c : T.edgeSet → Fin d}
    (h : ColorLayout F T axes c) (e : F.edgeSet) :
    axes (restrictedLayoutColor hle axes h e) = c ⟨e.val, edgeSet_mono hle e.property⟩ :=
  ((h.1 ⟨e.val, edgeSet_mono hle e.property⟩).mp e.property).choose_spec

noncomputable def singletonLayoutColor {c : T.edgeSet → Fin d}
    (h : ColorLayout F T axes c) :
    connectingEdges F T ≃ {i : Fin d // i ∉ Set.range axes} := by
  let f (e : connectingEdges F T) : {i : Fin d // i ∉ Set.range axes} :=
    ⟨c e.val, fun he => e.property ((h.1 e.val).mpr he)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨c', hc, hu⟩ := h.2 (f a).val (f a).property
    apply Subtype.ext
    exact (hu a.val rfl).trans (hu b.val (congrArg Subtype.val hab).symm).symm
  · intro i
    obtain ⟨c', hc, hu⟩ := h.2 i.val i.property
    exact ⟨⟨c', fun h' => i.property (hc ▸ (h.1 c').mp h')⟩, Subtype.ext hc⟩

theorem extendLayoutColor_recovers {c : T.edgeSet → Fin d}
    (h : ColorLayout F T axes c) :
    extendLayoutColor axes (restrictedLayoutColor hle axes h) (singletonLayoutColor axes h) = c := by
  classical
  funext e
  by_cases he : e.val ∈ F.edgeSet
  · exact (extendLayoutColor_inner hle axes (restrictedLayoutColor hle axes h)
      (singletonLayoutColor axes h) ⟨e.val,he⟩).trans
        (restrictedLayoutColor_spec hle axes h ⟨e.val,he⟩)
  · exact extendLayoutColor_outer axes (restrictedLayoutColor hle axes h)
      (singletonLayoutColor axes h) ⟨e,he⟩
end
end A355997
namespace A355997

open SimpleGraph
section

variable {A : Type} {r : ℕ}

noncomputable def componentRoot (F : SimpleGraph A) (a : A) : A :=
  (F.connectedComponentMk a).out

theorem componentRoot_eq_of_reachable {F : SimpleGraph A} {u v : A}
    (h : F.Reachable u v) : componentRoot F u = componentRoot F v :=
  congrArg (fun c : F.ConnectedComponent => c.out) (ConnectedComponent.sound h)

theorem reachable_componentRoot (F : SimpleGraph A) (u : A) :
    F.Reachable (componentRoot F u) u :=
  ConnectedComponent.exact (F.connectedComponentMk u).out_eq

theorem componentRoot_idem (F : SimpleGraph A) (a : A) :
    componentRoot F (componentRoot F a) = componentRoot F a :=
  componentRoot_eq_of_reachable (reachable_componentRoot F a)

noncomputable def localCoordinates (F : SimpleGraph A) (g : A → Fin r → Fin 2)
    (u : A) : Fin r → Fin 2 :=
  relativeBits g (componentRoot F u) u

theorem localCoordinates_root (F : SimpleGraph A) (g : A → Fin r → Fin 2) (u : A) :
    localCoordinates F g (componentRoot F u) = fun _ => 0 := by
  funext i
  unfold localCoordinates relativeBits
  rw [componentRoot_idem]
  have hh : ∀ a : Fin 2, ((a : ZMod 2) + a) = 0 := by decide +kernel
  exact hh _

theorem localCoordinates_eq_iff {F : SimpleGraph A} {g : A → Fin r → Fin 2}
    {u v : A} (h : F.Reachable u v) :
    localCoordinates F g u = localCoordinates F g v ↔ g u = g v :=
  relativeBits_equal_iff (congrArg g (componentRoot_eq_of_reachable h))

theorem localCoordinates_eq_iff_coord {F : SimpleGraph A} {g : A → Fin r → Fin 2}
    {u v : A} (h : F.Reachable u v) (i : Fin r) :
    localCoordinates F g u i = localCoordinates F g v i ↔ g u i = g v i := by
  change ((g (componentRoot F u) i : ZMod 2) + g u i) =
    ((g (componentRoot F v) i : ZMod 2) + g v i) ↔ _
  rw [componentRoot_eq_of_reachable h, add_right_inj]

theorem localCoordinates_unique {F : SimpleGraph A} {f g : A → Fin r → Fin 2}
    (h : ∀ u v, F.Adj u v → ∀ i, (f u i = f v i ↔ g u i = g v i))
    (hroot : ∀ u, g (componentRoot F u) = fun _ => 0) :
    localCoordinates F f = g := by
  funext u i
  have he := congrFun (relativeBits_eq_of_edges h (reachable_componentRoot F u)) i
  change ((f (componentRoot F u) i : ZMod 2) + f u i) =
    ((g (componentRoot F u) i : ZMod 2) + g u i) at he
  rw [congrFun (hroot u) i, zero_add] at he
  exact he

theorem localCoordinates_inj_on_component {F : SimpleGraph A} {f : A → Fin r → Fin 2}
    (h : ∀ u v, F.Reachable u v → f u = f v → u = v) :
    ∀ u v, F.Reachable u v → localCoordinates F f u = localCoordinates F f v → u = v :=
  fun u v hreach he => h u v hreach ((localCoordinates_eq_iff hreach).mp he)
end
end A355997

open scoped BigOperators
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {A : Type} [Fintype A] {r d : ℕ}

structure AnchoredCore (A : Type) (r : ℕ) where
  graph : SimpleGraph A
  forest : graph.IsAcyclic
  coordinate : A → Fin r → Fin 2
  adjacent : graph ≤ (cubeGraph r).comap coordinate
  rooted : ∀ a, coordinate (componentRoot graph a) = fun _ => 0
  injective : ∀ u v, graph.Reachable u v → coordinate u = coordinate v → u = v

noncomputable def coreOfLayout {F T : SimpleGraph A} {axes : Fin r ↪ Fin d}
    {c : T.edgeSet → Fin d} (h : ColorLayout F T axes c) (hle : F ≤ T)
    (hT : T.IsTree) {f : A → Fin d → Fin 2} (_hsub : T ≤ (cubeGraph d).comap f)
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v),h⟩ = i)
    (hi : Function.Injective f) :
    AnchoredCore A r := by
  let p (v : A) (i : Fin r) := f v (axes i)
  let B : Set (Fin d) := (Set.range axes)ᶜ
  have hB := layout_singleton_crossing h hf
  have hF : keepAxes T f B = F := layout_keepAxes_eq h hle hf
  have hinj : ∀ u v, F.Reachable u v → p u = p v → u = v := by
    intro u v huv he
    apply hi
    funext i
    by_cases hin : i ∈ B
    · exact (reachable_keepAxes_iff hT.connected f B hB u v).mp (hF ▸ huv) i hin
    · have hm : i ∈ Set.range axes := by simpa [B] using hin
      obtain ⟨j, rfl⟩ := hm
      exact congrFun he j
  refine ⟨F,hT.isAcyclic.anti hle,localCoordinates F p,?_,localCoordinates_root F p,
    localCoordinates_inj_on_component hinj⟩
  intro u v huv
  let e : T.edgeSet := ⟨s(u, v), hle huv⟩
  have he : c e ∈ Set.range axes := (h.1 e).mp huv
  obtain ⟨i, heq⟩ := he
  refine ⟨i, ?_, ?_⟩
  · exact (not_congr (localCoordinates_eq_iff_coord huv.reachable i)).mpr
      ((hf u v (hle huv) (axes i)).mpr heq.symm)
  · intro j hj
    apply (localCoordinates_eq_iff_coord huv.reachable j).mpr
    by_contra hn
    have hne := (hf u v (hle huv) (axes j)).mp hn
    exact hj (axes.injective (hne.symm.trans heq.symm))

omit [Fintype A] in
theorem core_color_eq_of_layout {F T : SimpleGraph A} {axes : Fin r ↪ Fin d}
    {c : T.edgeSet → Fin d} (h : ColorLayout F T axes c) (hle : F ≤ T)
    (hT : T.IsTree) {f : A → Fin d → Fin 2} (hsub : T ≤ (cubeGraph d).comap f)
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v),h⟩ = i)
    (hi : Function.Injective f) :
    color (coreOfLayout h hle hT hsub hf hi).adjacent = restrictedLayoutColor hle axes h := by
  funext e
  rcases e with ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e fun u v huv => ?_
  let i := restrictedLayoutColor hle axes h ⟨s(u,v),huv⟩
  have hi' := restrictedLayoutColor_spec hle axes h ⟨s(u,v),huv⟩
  apply (color_eq_iff (coreOfLayout h hle hT hsub hf hi).adjacent ⟨s(u,v),huv⟩ i).mpr
  change localCoordinates F (fun u i => f u (axes i)) u i ≠
    localCoordinates F (fun u i => f u (axes i)) v i
  exact (not_congr (localCoordinates_eq_iff_coord huv.reachable i)).mpr
    ((hf u v (hle huv) (axes i)).mpr hi'.symm)

omit [Fintype A] in
theorem restored_core_coordinates (C : AnchoredCore A r)
    {T : SimpleGraph A} [Fintype T.edgeSet] (hT : T.IsTree) (hle : C.graph ≤ T)
    (axes : Fin r ↪ Fin d) (outer : connectingEdges C.graph T ≃ {i : Fin d // i ∉ Set.range axes})
    (a : A) (x : Fin d → Fin 2) :
    localCoordinates C.graph (fun u i =>
      cubeMap T (extendLayoutColor axes (color C.adjacent) outer) a x u (axes i)) =
      C.coordinate := by
  let c := extendLayoutColor axes (color C.adjacent) outer
  apply localCoordinates_unique _ C.rooted
  intro u v huv i
  apply not_iff_not.mp
  change cubeMap T c a x u (axes i) ≠ cubeMap T c a x v (axes i) ↔ _
  rw [cubeMap_changes_iff T hT c a x (hle huv) (axes i)]
  rw [show c ⟨s(u,v),hle huv⟩ = axes (color C.adjacent ⟨s(u,v),huv⟩) from
    extendLayoutColor_inner hle axes (color C.adjacent) outer ⟨s(u,v),huv⟩]
  exact axes.injective.eq_iff.trans (color_eq_iff C.adjacent ⟨s(u,v),huv⟩ i)
end
end A355997
namespace A355997

open SimpleGraph
section

variable {A : Type} [Fintype A]
variable {r d : ℕ} (axes : Fin r ↪ Fin d)

def layoutForest (T : SimpleGraph A) (c : T.edgeSet → Fin d) : SimpleGraph A where
  Adj u v := ∃ h : T.Adj u v, c ⟨s(u,v),h⟩ ∈ Set.range axes
  symm := ⟨by
    rintro u v ⟨h, hc⟩
    refine ⟨h.symm, ?_⟩
    have he : (⟨s(v,u),h.symm⟩ : T.edgeSet) = ⟨s(u,v),h⟩ := Subtype.ext Sym2.eq_swap
    exact he.symm ▸ hc⟩
  loopless := ⟨fun _ h => T.irrefl h.1⟩

omit [Fintype A] in
theorem layoutForest_le (T : SimpleGraph A) (c : T.edgeSet → Fin d) :
    layoutForest axes T c ≤ T := fun _ _ h => h.1

omit [Fintype A] in
theorem layoutForest_layout (T : SimpleGraph A) (c : T.edgeSet → Fin d)
    (hc : ∀ i ∉ Set.range axes, ∃! e : T.edgeSet, c e = i) :
    ColorLayout (layoutForest axes T c) T axes c := by
  refine ⟨?_, hc⟩
  rintro ⟨e, he⟩
  revert he
  refine Sym2.inductionOn e fun u v huv => ?_
  exact ⟨fun h => h.2, fun h => ⟨huv,h⟩⟩

omit [Fintype A] in
theorem layoutForest_eq {F T : SimpleGraph A} {c : T.edgeSet → Fin d}
    (h : ColorLayout F T axes c) (hle : F ≤ T) : layoutForest axes T c = F := by
  ext u v
  exact ⟨fun ⟨ha,hca⟩ => (h.1 ⟨s(u,v),ha⟩).mpr hca,
    fun hF => ⟨hle hF, (h.1 ⟨s(u,v),hle hF⟩).mp hF⟩⟩

noncomputable def normalizedCubeMap (T : SimpleGraph A) (c : T.edgeSet → Fin d)
    (root : A) : A → Fin d → Fin 2 := by
  classical
  exact cubeMap T c root (fun _ => 0)

structure FixedSingletonTree (A : Type) [Fintype A] {r d : ℕ}
    (axes : Fin r ↪ Fin d) (root : A) where
  graph : SimpleGraph A
  tree : graph.IsTree
  color : graph.edgeSet → Fin d
  singleton : ∀ i ∉ Set.range axes, ∃! e : graph.edgeSet, color e = i
  injective : Function.Injective (normalizedCubeMap graph color root)

structure CompletedCore (A : Type) {r d : ℕ} (axes : Fin r ↪ Fin d) where
  core : AnchoredCore A r
  graph : SimpleGraph A
  tree : graph.IsTree
  extend : core.graph ≤ graph
  outer : connectingEdges core.graph graph ≃ {i : Fin d // i ∉ Set.range axes}

noncomputable def extractCompletedCore {root : A} (x : FixedSingletonTree A axes root) :
    CompletedCore A axes := by
  classical
  let F := layoutForest axes x.graph x.color
  let f := normalizedCubeMap x.graph x.color root
  have hsub : x.graph ≤ (OMA.S_oeis_a355997.cubeGraph d).comap f :=
    cubeMap_adj x.graph x.tree x.color root (fun _ => 0)
  have hf (u v : A) (h : x.graph.Adj u v) (i : Fin d) :
      f u i ≠ f v i ↔ x.color ⟨s(u,v),h⟩ = i :=
    cubeMap_changes_iff x.graph x.tree x.color root (fun _ => 0) h i
  let h := layoutForest_layout axes x.graph x.color x.singleton
  let le := layoutForest_le axes x.graph x.color
  exact ⟨coreOfLayout h le x.tree hsub hf x.injective, x.graph, x.tree, le,
    singletonLayoutColor axes h⟩

noncomputable def composeCompletedCore (x : CompletedCore A axes) (root : A) :
    FixedSingletonTree A axes root := by
  classical
  let c := extendLayoutColor axes (color x.core.adjacent) x.outer
  exact ⟨x.graph, x.tree, c, (extendLayoutColor_layout x.extend axes _ x.outer).2,
    cubeMap_extendLayoutColor_injective x.extend axes _ x.outer x.tree root _
      x.core.coordinate (fun u v huv i => (color_eq_iff x.core.adjacent ⟨s(u,v),huv⟩ i).symm)
      x.core.injective⟩

theorem FixedSingletonTree.ext_color {root : A} {x y : FixedSingletonTree A axes root}
    (h : x.graph = y.graph)
    (hc : HEq x.color y.color) : x = y := by
  cases x
  cases y
  cases h
  cases hc
  rfl

theorem completedCore_compose_extract {root : A} (x : FixedSingletonTree A axes root) :
    composeCompletedCore axes (extractCompletedCore axes x) root = x := by
  classical
  refine FixedSingletonTree.ext_color axes (x := composeCompletedCore axes (extractCompletedCore axes x) root)
    (y := x) rfl ?_
  apply heq_of_eq
  let h := layoutForest_layout axes x.graph x.color x.singleton
  let le := layoutForest_le axes x.graph x.color
  change extendLayoutColor axes (color (extractCompletedCore axes x).core.adjacent)
      (singletonLayoutColor axes h) = x.color
  have hsub : x.graph ≤ (OMA.S_oeis_a355997.cubeGraph d).comap
      (normalizedCubeMap x.graph x.color root) :=
    cubeMap_adj x.graph x.tree x.color root (fun _ => 0)
  have hf (u v : A) (h : x.graph.Adj u v) (i : Fin d) :
      normalizedCubeMap x.graph x.color root u i ≠ normalizedCubeMap x.graph x.color root v i ↔
        x.color ⟨s(u,v),h⟩ = i :=
    cubeMap_changes_iff x.graph x.tree x.color root (fun _ => 0) h i
  exact (congrArg (fun c => extendLayoutColor axes c (singletonLayoutColor axes h))
    (core_color_eq_of_layout h le x.tree hsub hf x.injective)).trans
      (extendLayoutColor_recovers le axes h)
end
end A355997
namespace A355997

open SimpleGraph
section

variable {A : Type} [Fintype A] {r d : ℕ} (axes : Fin r ↪ Fin d)

omit [Fintype A] in
theorem CompletedCore.ext_data {x y : CompletedCore A axes}
    (hT : x.graph = y.graph) (hF : x.core.graph = y.core.graph)
    (hg : x.core.coordinate = y.core.coordinate)
    (ho : HEq x.outer y.outer) : x = y := by
  rcases x with ⟨⟨F,hF₁,g₁,hg₁,hr₁,hi₁⟩,T,hT₁,hle₁,o₁⟩
  rcases y with ⟨⟨F',hF₂,g₂,hg₂,hr₂,hi₂⟩,T',hT₂,hle₂,o₂⟩
  cases hT
  cases hF
  cases hg
  cases ho
  rfl

omit [Fintype A] in
theorem singletonLayoutColor_heq {F G T : SimpleGraph A} {c : T.edgeSet → Fin d}
    (h : F = G) (hF : ColorLayout F T axes c) (hG : ColorLayout G T axes c) :
    HEq (singletonLayoutColor axes hF) (singletonLayoutColor axes hG) := by
  subst G
  rfl

omit [Fintype A] in
theorem singletonLayoutColor_extend {F T : SimpleGraph A} (hle : F ≤ T)
    (inner : F.edgeSet → Fin r) (outer : connectingEdges F T ≃ {i : Fin d // i ∉ Set.range axes}) :
    singletonLayoutColor axes (extendLayoutColor_layout hle axes inner outer) = outer := by
  apply Equiv.ext
  intro e
  apply Subtype.ext
  exact extendLayoutColor_outer axes inner outer e

theorem completedCore_extract_compose (x : CompletedCore A axes) (root : A) :
    extractCompletedCore axes (composeCompletedCore axes x root) = x := by
  classical
  let c := extendLayoutColor axes (color x.core.adjacent) x.outer
  let h := extendLayoutColor_layout x.extend axes (color x.core.adjacent) x.outer
  have hF : layoutForest axes x.graph c = x.core.graph := layoutForest_eq axes h x.extend
  refine CompletedCore.ext_data axes
    (x := extractCompletedCore axes (composeCompletedCore axes x root)) (y := x) rfl hF ?_ ?_
  · change localCoordinates (layoutForest axes x.graph c) (fun u i =>
      normalizedCubeMap x.graph c root u (axes i)) = x.core.coordinate
    rw [hF]
    exact restored_core_coordinates x.core x.tree x.extend axes x.outer root (fun _ => 0)
  · change HEq (singletonLayoutColor axes (layoutForest_layout axes x.graph c h.2)) x.outer
    exact (singletonLayoutColor_heq axes hF (layoutForest_layout axes x.graph c h.2) h).trans
      (heq_of_eq (singletonLayoutColor_extend axes x.extend (color x.core.adjacent) x.outer))
end
end A355997
namespace A355997

open SimpleGraph
section

variable {A : Type} {r d : ℕ}
variable {F T : SimpleGraph A} {axes : Fin r ↪ Fin d} {c : T.edgeSet → Fin d}

noncomputable def layoutColorFiberEquiv (h : ColorLayout F T axes c) (hle : F ≤ T)
    (i : Fin r) :
    {e : F.edgeSet // restrictedLayoutColor hle axes h e = i} ≃
      {e : T.edgeSet // c e = axes i} := by
  let f (e : {e : F.edgeSet // restrictedLayoutColor hle axes h e = i}) :
      {e : T.edgeSet // c e = axes i} :=
    ⟨⟨e.val.val, edgeSet_mono hle e.val.property⟩,
      (restrictedLayoutColor_spec hle axes h e.val).symm.trans (congrArg axes e.property)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hh
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : {e : T.edgeSet // c e = axes i} => x.val.val) hh
  · rintro ⟨e, he⟩
    let e' : F.edgeSet := ⟨e.val, (h.1 e).mpr (he.symm ▸ Set.mem_range_self i)⟩
    have hi := restrictedLayoutColor_spec hle axes h e'
    have hi' : restrictedLayoutColor hle axes h e' = i :=
      axes.injective (hi.trans he)
    exact ⟨⟨e',hi'⟩, rfl⟩

theorem natCard_colorFiber_eq [Fintype T.edgeSet] (j : Fin d) :
    Nat.card {e : T.edgeSet // c e = j} = multOf c j := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, multOf]

theorem singleton_color_mult [Fintype T.edgeSet] (j : Fin d)
    (h : ∃! e : T.edgeSet, c e = j) : multOf c j = 1 := by
  obtain ⟨e, he, hu⟩ := h
  unfold multOf
  apply Finset.card_eq_one.mpr
  refine ⟨e, ?_⟩
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => hu a h, fun h => h.symm ▸ he⟩
end
end A355997
end
section

open scoped BigOperators
namespace A355997

open SimpleGraph
section

variable {B : Type} {V : B → Type}

def sigmaGraph (G : ∀ b, SimpleGraph (V b)) : SimpleGraph (Σ b, V b) where
  Adj u v := ∃ h : u.1 = v.1, (G v.1).Adj (h ▸ u.2) v.2
  symm := ⟨by
    rintro ⟨a,u⟩ ⟨b,v⟩ ⟨h,huv⟩
    dsimp at h huv
    subst b
    exact ⟨rfl, huv.symm⟩⟩
  loopless := ⟨by
    rintro ⟨b,v⟩ ⟨h,hv⟩
    cases h
    exact (G b).irrefl hv⟩

theorem sigmaGraph_adj_same (G : ∀ b, SimpleGraph (V b)) (b : B) (u v : V b) :
    (sigmaGraph G).Adj ⟨b,u⟩ ⟨b,v⟩ ↔ (G b).Adj u v :=
  ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩

def sigmaGraphHom (G : ∀ b, SimpleGraph (V b)) (b : B) : G b →g sigmaGraph G where
  toFun := Sigma.mk b
  map_rel' := fun h => (sigmaGraph_adj_same G b _ _).mpr h

theorem sigmaGraph_reachable (G : ∀ b, SimpleGraph (V b)) {u v : Σ b, V b}
    (h : (sigmaGraph G).Reachable u v) : u.1 = v.1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.choose.trans ih

theorem sigmaGraph_reachable_iff (G : ∀ b, SimpleGraph (V b)) (hG : ∀ i, (G i).Connected)
    (u v : Σ b, V b) : (sigmaGraph G).Reachable u v ↔ u.1 = v.1 := by
  constructor
  · exact sigmaGraph_reachable G
  · rcases u with ⟨a,u⟩
    rcases v with ⟨b,v⟩
    intro h
    change a = b at h
    subst b
    exact ((hG a) u v).map (sigmaGraphHom G a)

theorem sigmaGraph_isAcyclic (G : ∀ b, SimpleGraph (V b))
    (hG : ∀ i, (G i).IsAcyclic) : (sigmaGraph G).IsAcyclic := by
  classical
  intro u p hp
  let b := u.1
  let s : Set (Σ b, V b) := {v | v.1 = b}
  have hm (v : Σ b, V b) (hv : v ∈ p.support) : v ∈ s :=
    (sigmaGraph_reachable G (p.takeUntil v hv).reachable).symm
  let q := p.induce s hm
  have hq : q.IsCycle := by
    apply SimpleGraph.Walk.IsCycle.of_map (f := (Embedding.induce s).toHom)
    simpa [q] using hp
  let f : (sigmaGraph G).induce s →g G b :=
    {toFun := fun v => v.property ▸ v.val.2
     map_rel' := by
       intro ⟨⟨a,x⟩,ha⟩ ⟨⟨c,y⟩,hc⟩ hv
       change a = b at ha
       change c = b at hc
       subst a
       subst c
       exact (sigmaGraph_adj_same G b _ _).mp hv }
  have hf : Function.Injective f := by
    intro ⟨⟨a,x⟩,ha⟩ ⟨⟨c,y⟩,hc⟩ hv
    change a = b at ha
    change c = b at hc
    subst a
    subst c
    exact Subtype.ext (congrArg (Sigma.mk b) hv)
  exact hG b (q.map f) (hq.map hf)
end
end A355997
end
section

open scoped BigOperators
namespace A355997
section

variable {X : Type*} [AddCommGroup X]

def translateSet (z : X) (s : Finset X) : Finset X :=
  s.map (Equiv.addRight z).toEmbedding

theorem mem_translateSet {s : Finset X} {z x : X} :
    x ∈ translateSet z s ↔ ∃ y ∈ s, y + z = x := by
  exact Finset.mem_map

theorem translateSet_zero (s : Finset X) : translateSet 0 s = s := by
  ext x
  simp [mem_translateSet]

theorem translateSet_add (a b : X) (s : Finset X) :
    translateSet (a + b) s = translateSet b (translateSet a s) := by
  ext x
  simp only [mem_translateSet]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u + a, ⟨u, hu, rfl⟩, (add_assoc u a b)⟩
  · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, (add_assoc v a b).symm⟩

abbrev Translations (s t : Finset X) := {z : X // translateSet z s = t}

def translationsEquivStabilizer {s t : Finset X} (z : Translations s t) :
    Translations s s ≃ Translations s t where
  toFun x := ⟨x.val + z.val, by rw [translateSet_add, x.property, z.property]⟩
  invFun x := ⟨x.val - z.val, by
    calc
      translateSet (x.val - z.val) s = translateSet (-z.val) t := by
        rw [sub_eq_add_neg, translateSet_add]
        exact congrArg (translateSet (-z.val)) x.property
      _ = translateSet (-z.val) (translateSet z.val s) :=
        congrArg (translateSet (-z.val)) z.property.symm
      _ = s := by rw [← translateSet_add, add_neg_cancel, translateSet_zero]⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.val z.val)
  right_inv x := Subtype.ext (sub_add_cancel x.val z.val)

theorem natCard_translations {s t : Finset X} (h : Nonempty (Translations s t)) :
    Nat.card (Translations s t) = Nat.card (Translations s s) :=
  h.elim fun z => (Nat.card_congr (translationsEquivStabilizer z)).symm

variable {C : Type*} [Fintype C] (g : C ↪ X)

def imageOfEmbedding (g : C ↪ X) : Finset X := Finset.univ.map g

omit [AddCommGroup X] in
theorem mem_imageOfEmbedding {x : X} : x ∈ imageOfEmbedding g ↔ ∃ y, g y = x := by
  simp [imageOfEmbedding]

abbrev ShiftedCharts (s : Finset X) :=
  {p : (↑s ≃ C) × X // ∀ x : s, g (p.1 x) = x.val + p.2}

noncomputable def equivChartTranslations (s : Finset X) :
    ShiftedCharts g s ≃ Translations s (imageOfEmbedding g) := by
  let f (p : ShiftedCharts g s) : Translations s (imageOfEmbedding g) := ⟨p.val.2, by
    ext x
    rw [mem_translateSet, mem_imageOfEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨p.val.1 ⟨y, hy⟩, p.property ⟨y, hy⟩⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := p.val.1.surjective y
      exact ⟨z.val, z.property, (p.property z).symm⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    have he : p.val.2 = q.val.2 := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext _ he
    ext x
    exact g.injective ((p.property x).trans (he ▸ (q.property x).symm))
  · intro z
    have h (x : s) : ∃ y, g y = x.val + z.val := by
      apply (mem_imageOfEmbedding g).mp
      have hm : x.val + z.val ∈ translateSet z.val s :=
        mem_translateSet.mpr ⟨x.val, x.property, rfl⟩
      exact (congrArg (fun S : Finset X => x.val + z.val ∈ S) z.property).mp hm
    let k (x : s) := (h x).choose
    have hk (x : s) : g (k x) = x.val + z.val := (h x).choose_spec
    have hb : Function.Bijective k := by
      refine ⟨?_, ?_⟩
      · intro x y he
        apply Subtype.ext
        exact add_right_cancel ((hk x).symm.trans ((congrArg g he).trans (hk y)))
      · intro y
        have hm : g y ∈ imageOfEmbedding g := (mem_imageOfEmbedding g).mpr ⟨y, rfl⟩
        obtain ⟨x, hx, he⟩ := mem_translateSet.mp (z.property.symm ▸ hm)
        exact ⟨⟨x, hx⟩, g.injective ((hk ⟨x, hx⟩).trans he)⟩
    exact ⟨⟨⟨Equiv.ofBijective k hb, z.val⟩, hk⟩, rfl⟩
end
end A355997
namespace A355997

open scoped BigOperators
section

variable {A B C : Type*}

abbrev ShapeEquivs (p : A → C) (q : B → C) :=
  {e : A ≃ B // ∀ a, q (e a) = p a}

def shapeEquivsEquivFibers (p : A → C) (q : B → C) :
    ShapeEquivs p q ≃ (∀ c : C, {a : A // p a = c} ≃ {b : B // q b = c}) where
  toFun x c := {
    toFun := fun a => ⟨x.val a.val, (x.property a.val).trans a.property⟩
    invFun := fun b => ⟨x.val.symm b.val, by
      rw [← x.property (x.val.symm b.val), x.val.apply_symm_apply]
      exact b.property⟩
    left_inv := fun a => Subtype.ext (x.val.symm_apply_apply a.val)
    right_inv := fun b => Subtype.ext (x.val.apply_symm_apply b.val) }
  invFun e := by
    let f (a : A) : B := (e (p a) ⟨a, rfl⟩).val
    let g (b : B) : A := ((e (q b)).symm ⟨b, rfl⟩).val
    have hq (a : A) : q (f a) = p a := (e (p a) ⟨a, rfl⟩).property
    have hp (b : B) : p (g b) = q b := ((e (q b)).symm ⟨b, rfl⟩).property
    refine ⟨⟨f, g, ?_, ?_⟩, hq⟩
    · intro a
      have he : (⟨f a, hq a⟩ : {b : B // q b = p a}) = e (p a) ⟨a, rfl⟩ := rfl
      have he' : g (f a) = ((e (p a)).symm ⟨f a, hq a⟩).val := by
        have hcast (b : B) (c : C) (h : q b = c) :
            g b = ((e c).symm ⟨b, h⟩).val := by
          subst c
          rfl
        exact hcast (f a) (p a) (hq a)
      rw [he', he, (e (p a)).symm_apply_apply]
    · intro b
      have he : (⟨g b, hp b⟩ : {a : A // p a = q b}) = (e (q b)).symm ⟨b, rfl⟩ := rfl
      have he' : f (g b) = (e (q b) ⟨g b, hp b⟩).val := by
        have hcast (a : A) (c : C) (h : p a = c) :
            f a = (e c ⟨a, h⟩).val := by
          subst c
          rfl
        exact hcast (g b) (q b) (hp b)
      rw [he', he, (e (q b)).apply_symm_apply]
  left_inv x := by
    apply Subtype.ext
    ext a
    rfl
  right_inv e := by
    funext c
    ext a
    rcases a with ⟨a, ha⟩
    cases ha
    rfl

theorem natCard_shapeEquivs [Fintype A] [Fintype B] [Fintype C]
    (p : A → C) (q : B → C) (e : ShapeEquivs p q) :
    Nat.card (ShapeEquivs p q) =
      ∏ c : C, (Nat.card {a : A // p a = c}).factorial := by
  classical
  rw [Nat.card_congr (shapeEquivsEquivFibers p q), Nat.card_eq_fintype_card, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro c _
  let eqv := (shapeEquivsEquivFibers p q e) c
  rw [Fintype.card_equiv eqv, Nat.card_eq_fintype_card]
end
end A355997
namespace A355997

open scoped BigOperators
section

variable {B C K X : Type} [Fintype B] [Fintype C] [Fintype K] [Fintype X] [AddCommGroup X]
variable {V : C → Type} [∀ c, Fintype (V c)]

def ChartAssignments (p : B → K) (q : C → K)
    (g : ∀ c, V c ↪ X) (S : B → Finset X) :=
  Σ e : ShapeEquivs p q, ∀ b : B, ShiftedCharts (g (e.val b)) (S b)

theorem natCard_chartAssignments (p : B → K) (q : C → K)
    (g : ∀ c, V c ↪ X) (S : B → Finset X) (e : ShapeEquivs p q)
    (hex : ∀ b c, q c = p b → Nonempty (Translations (S b) (imageOfEmbedding (g c)))) :
    Nat.card (ChartAssignments p q g S) =
      (∏ k : K, (Nat.card {b : B // p b = k}).factorial) *
        ∏ b : B, Nat.card (Translations (S b) (S b)) := by
  classical
  let : Fintype (ShapeEquivs p q) := Fintype.ofFinite _
  let (σ : ShapeEquivs p q) (b : B) : Fintype (ShiftedCharts (g (σ.val b)) (S b)) :=
    Fintype.ofFinite _
  have hi (σ : ShapeEquivs p q) (b : B) :
      Nat.card (ShiftedCharts (g (σ.val b)) (S b)) = Nat.card (Translations (S b) (S b)) :=
    (Nat.card_congr (equivChartTranslations (g (σ.val b)) (S b))).trans
      (natCard_translations (hex b (σ.val b) (σ.property b)))
  unfold ChartAssignments
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_pi, ← Nat.card_eq_fintype_card (α := ShiftedCharts _ _)]
  simp_rw [hi]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    natCard_shapeEquivs p q e]
  simp
end
end A355997

namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {A B : Type} {r : ℕ}

theorem AnchoredCore.ext_graph_coordinates {x y : AnchoredCore A r}
    (hG : x.graph = y.graph) (hg : x.coordinate = y.coordinate) : x = y := by
  cases x
  cases y
  cases hG
  cases hg
  rfl
end
end A355997
end
section
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {A B : Type} {V : B → Type} {r : ℕ}
variable (p : ∀ b, V b ↪ (Fin r → Fin 2))

def profileCoordinates (u : Σ b, V b) : Fin r → Fin 2 := p u.1 u.2

abbrev ProfileChart (C : AnchoredCore A r) :=
  {e : (Σ b, V b) ≃ A //
    (∀ u v, C.graph.Reachable (e u) (e v) ↔ u.1 = v.1) ∧
    ∀ b u v, relativeBits C.coordinate (e ⟨b,u⟩) (e ⟨b,v⟩) =
      relativeBits (p b) u v}

abbrev ProfileTrees :=
  ∀ b, SpanningTrees ((cubeGraph r).comap (p b))

def chartGraph {C : AnchoredCore A r} (e : ProfileChart p C) (b : B) :
    SimpleGraph (V b) :=
  C.graph.comap (fun u => e.val ⟨b,u⟩)

theorem chartGraph_le {C : AnchoredCore A r} (e : ProfileChart p C) (b : B) :
    chartGraph p e b ≤ (cubeGraph r).comap (p b) := by
  intro u v huv
  have h (i : Fin r) : C.coordinate (e.val ⟨b,u⟩) i = C.coordinate (e.val ⟨b,v⟩) i ↔
      p b u i = p b v i :=
    relativeBits_eq_iff.mp (congrFun (e.property.2 b u v) i)
  obtain ⟨i,hi,hrest⟩ := C.adjacent huv
  exact ⟨i,(not_congr (h i)).mp hi,fun j hj => (h j).mp (hrest j hj)⟩

noncomputable def chartComponentEquiv {C : AnchoredCore A r} (e : ProfileChart p C)
    (b : B) (u : V b) :
    V b ≃ C.graph.connectedComponentMk (e.val ⟨b,u⟩) := by
  let f (v : V b) : C.graph.connectedComponentMk (e.val ⟨b,u⟩) :=
    ⟨e.val ⟨b,v⟩, SimpleGraph.ConnectedComponent.sound ((e.property.1 ⟨b,v⟩ ⟨b,u⟩).mpr rfl)⟩
  refine Equiv.ofBijective f ⟨fun v w h => ?_, ?_⟩
  · have h' := e.val.injective (congrArg Subtype.val h)
    simpa using h'
  · rintro ⟨v,hv⟩
    obtain ⟨⟨j,w⟩,rfl⟩ := e.val.surjective v
    have hj : j = b := (e.property.1 ⟨j,w⟩ ⟨b,u⟩).mp (ConnectedComponent.exact hv)
    subst j
    exact ⟨w,rfl⟩

theorem chartGraph_isTree {C : AnchoredCore A r} (e : ProfileChart p C)
    (h : ∀ b, Nonempty (V b)) (b : B) : (chartGraph p e b).IsTree := by
  obtain ⟨u⟩ := h b
  let c := C.graph.connectedComponentMk (e.val ⟨b,u⟩)
  let g : chartGraph p e b ≃g c.toSimpleGraph :=
    { toEquiv := chartComponentEquiv p e b u
      map_rel_iff' := by intro v w; rfl }
  exact g.isTree_iff.mpr (C.forest.isTree_connectedComponent c)

noncomputable def treesFromChart {C : AnchoredCore A r} (e : ProfileChart p C)
    (h : ∀ b, Nonempty (V b)) : ProfileTrees p :=
  fun b => ⟨chartGraph p e b,chartGraph_le p e b,chartGraph_isTree p e h b⟩

theorem profileGraph_adj {e : (Σ b, V b) ≃ A} {ts : ProfileTrees p}
    {u v : A} (h : ((sigmaGraph (fun b => (ts b).val)).map e).Adj u v) :
    (cubeGraph r).Adj (profileCoordinates p (e.symm u)) (profileCoordinates p (e.symm v)) := by
  have h' := (Iso.map e (sigmaGraph (fun b => (ts b).val))).symm.map_rel_iff.mpr h
  change (sigmaGraph (fun b => (ts b).val)).Adj (e.symm u) (e.symm v) at h'
  generalize e.symm u = w at h' ⊢
  generalize e.symm v = z at h' ⊢
  rcases w with ⟨i,x⟩
  rcases z with ⟨j,y⟩
  obtain ⟨heq,hxy⟩ := h'
  dsimp at heq hxy
  subst j
  exact (ts i).property.1 hxy

noncomputable def coreFromProfile (ts : ProfileTrees p) (e : (Σ b, V b) ≃ A) :
    AnchoredCore A r := by
  let G := sigmaGraph (fun b => (ts b).val)
  let F := G.map e
  let g := profileCoordinates p ∘ e.symm
  let φ : G ≃g F := Iso.map e G
  have hacyc : F.IsAcyclic :=
    φ.isAcyclic_iff.mp (sigmaGraph_isAcyclic _ (fun b => (ts b).property.2.isAcyclic))
  refine ⟨F,hacyc,localCoordinates F g,?_,localCoordinates_root F g,
    localCoordinates_inj_on_component ?_⟩
  · intro u v huv
    have hg := profileGraph_adj p (e := e) (ts := ts) huv
    obtain ⟨i,hi,his⟩ := hg
    exact ⟨i,(not_congr (localCoordinates_eq_iff_coord huv.reachable i)).mpr hi,
      fun j hj => (localCoordinates_eq_iff_coord huv.reachable j).mpr (his j hj)⟩
  · intro u v huv heq
    have hsame := sigmaGraph_reachable _ (huv.map φ.symm.toHom)
    apply e.symm.injective
    change (e.symm u).1 = (e.symm v).1 at hsame
    change profileCoordinates p (e.symm u) = profileCoordinates p (e.symm v) at heq
    generalize e.symm u = q at hsame heq ⊢
    generalize e.symm v = z at hsame heq ⊢
    rcases q with ⟨i,x⟩
    rcases z with ⟨j,y⟩
    dsimp at hsame
    subst j
    exact congrArg (Sigma.mk i) ((p i).injective heq)

theorem coreFromProfile_graph (ts : ProfileTrees p) (e : (Σ b, V b) ≃ A) :
    (coreFromProfile p ts e).graph = (sigmaGraph (fun b => (ts b).val)).map e := rfl

theorem coreFromProfile_reachable (ts : ProfileTrees p) (e : (Σ b, V b) ≃ A)
    (u v : Σ b, V b) :
    (coreFromProfile p ts e).graph.Reachable (e u) (e v) ↔ u.1 = v.1 := by
  rw [coreFromProfile_graph]
  let φ := Iso.map e (sigmaGraph (fun b => (ts b).val))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm := h.map φ.symm.toHom
    apply sigmaGraph_reachable (fun b => (ts b).val)
    simpa [φ] using hm
  · exact ((sigmaGraph_reachable_iff _ (fun b => (ts b).property.2.connected) u v).mpr h).map φ.toHom

noncomputable def chartFromProfile (ts : ProfileTrees p) (e : (Σ b, V b) ≃ A) :
    ProfileChart p (coreFromProfile p ts e) := by
  refine ⟨e,coreFromProfile_reachable p ts e,?_⟩
  intro b u v
  change relativeBits (localCoordinates _ (profileCoordinates p ∘ e.symm))
    (e ⟨b,u⟩) (e ⟨b,v⟩) = _
  have h := relativeBits_eq_of_edges
    (f := localCoordinates _ (profileCoordinates p ∘ e.symm))
    (fun _ _ h i => localCoordinates_eq_iff_coord h.reachable i)
    ((coreFromProfile_reachable p ts e ⟨b,u⟩ ⟨b,v⟩).mpr rfl)
  funext i
  have hi := congrFun h i
  change (localCoordinates (coreFromProfile p ts e).graph (profileCoordinates p ∘ e.symm)
      (e ⟨b,u⟩) i : ZMod 2) +
      localCoordinates (coreFromProfile p ts e).graph (profileCoordinates p ∘ e.symm)
      (e ⟨b,v⟩) i =
    (profileCoordinates p (e.symm (e ⟨b,u⟩)) i : ZMod 2) +
      profileCoordinates p (e.symm (e ⟨b,v⟩)) i at hi
  rw [e.symm_apply_apply,e.symm_apply_apply] at hi
  exact hi

theorem chartTree_of_profile (ts : ProfileTrees p) (e : (Σ b, V b) ≃ A)
    (h : ∀ b, Nonempty (V b)) :
    treesFromChart p (chartFromProfile p ts e) h = ts := by
  funext b
  apply Subtype.ext
  ext u v
  have hi := (Iso.map e (sigmaGraph (fun b => (ts b).val))).map_rel_iff (a := ⟨b,u⟩) (b := ⟨b,v⟩)
  exact hi.trans (sigmaGraph_adj_same (fun b => (ts b).val) b u v)

theorem coreFromProfile_ofChart {C : AnchoredCore A r} (e : ProfileChart p C)
    (h : ∀ b, Nonempty (V b)) :
    coreFromProfile p (treesFromChart p e h) e.val = C := by
  let ts := treesFromChart p e h
  have hgraph : (coreFromProfile p ts e.val).graph = C.graph := by
    ext u v
    rw [coreFromProfile_graph]
    obtain ⟨⟨b,x⟩,rfl⟩ := e.val.surjective u
    obtain ⟨⟨c,y⟩,rfl⟩ := e.val.surjective v
    have hi : ((sigmaGraph (fun b => (ts b).val)).map e.val).Adj
          (e.val ⟨b,x⟩) (e.val ⟨c,y⟩) ↔
        (sigmaGraph (fun b => (ts b).val)).Adj ⟨b,x⟩ ⟨c,y⟩ :=
      (Iso.map e.val (sigmaGraph (fun b => (ts b).val))).map_rel_iff
    rw [hi]
    constructor
    · rintro ⟨heq,hxy⟩
      dsimp at heq hxy
      subst c
      exact hxy
    · intro huv
      have heq := (e.property.1 ⟨b,x⟩ ⟨c,y⟩).mp huv.reachable
      change b = c at heq
      subst c
      exact ⟨rfl,huv⟩
  apply AnchoredCore.ext_graph_coordinates hgraph
  change localCoordinates (coreFromProfile p ts e.val).graph
    (profileCoordinates p ∘ e.val.symm) = C.coordinate
  rw [hgraph]
  apply localCoordinates_unique _ C.rooted
  intro u v huv i
  obtain ⟨⟨b,x⟩,rfl⟩ := e.val.surjective u
  obtain ⟨⟨c,y⟩,rfl⟩ := e.val.surjective v
  have heq := (e.property.1 ⟨b,x⟩ ⟨c,y⟩).mp huv.reachable
  change b = c at heq
  subst c
  change profileCoordinates p (e.val.symm (e.val ⟨b,x⟩)) i =
    profileCoordinates p (e.val.symm (e.val ⟨b,y⟩)) i ↔ _
  rw [e.val.symm_apply_apply,e.val.symm_apply_apply]
  exact (relativeBits_eq_iff.mp (congrFun (e.property.2 b x y) i)).symm

noncomputable def chartedCoresEquiv (h : ∀ b, Nonempty (V b)) :
    (Σ C : AnchoredCore A r, ProfileChart p C) ≃
      ProfileTrees p × ((Σ b, V b) ≃ A) where
  toFun x := (treesFromChart p x.2 h, x.2.val)
  invFun x := ⟨coreFromProfile p x.1 x.2,chartFromProfile p x.1 x.2⟩
  left_inv x := by
    have hc := coreFromProfile_ofChart p x.2 h
    apply Sigma.ext hc
    exact (Subtype.heq_iff_coe_eq (fun _ => hc ▸ Iff.rfl)).mpr rfl
  right_inv x := Prod.ext (chartTree_of_profile p x.1 x.2 h) rfl
end
end A355997
end
section
namespace A355997.Local

inductive TreeCountTable where
  | empty
  | node (key : ℕ) (count : ℤ) (classIndex permutationIndex : ℕ) (left right : TreeCountTable)

def TreeCountTable.get (tree : TreeCountTable) (key : ℕ) : Option ℤ :=
  match tree with
  | .empty => none
  | .node k c _ _ left right =>
    if key < k then left.get key else if k < key then right.get key else some c

-- Each entry has a graph key above its count, class, and permutation index.
def decodeCountTree (data width : ℕ) : ℕ → ℕ → ℕ → TreeCountTable
  | 0, _, _ => .empty
  | depth + 1, start, length =>
    if length = 0 then .empty else
      let half := length / 2
      let atIndex := start + half
      let entry := (data >>> (width*atIndex)) &&& ((1 <<< width)-1)
      .node (entry >>> 21) ((entry >>> 14) &&& 127 : ℕ)
        ((entry >>> 8) &&& 63) (entry &&& 255)
        (decodeCountTree data width depth start half)
        (decodeCountTree data width depth (atIndex+1) (length-half-1))

def tableWitnessChunk0 : TreeCountTable :=
  decodeCountTree
    0xc04242024e41406c04241084e3cd16c04241044e41408c0424080ce3ce1cc04240414e3ce24c04142024e3cd0ec04141044e3cd14c0414080ce3ce1bc04140414e3ce23c0024282cec8f01c0004482ce3ce07c00044434e3ce1ec0004282ce3ce06c00042434e3ce1dc0004188ce3ce14c0004184ce3ce0dc00041494e3ce20c00041454e3ce1f80c20082ce3ce0880c20002ce1110280c10101ce3ce0080c08200ce1950280c08008ce1120480c04400ce1950480c04004ce1120280c00201ce1110180c00101ce1100080c00084ce1120180c00082ce110038080c100ce111068080c080ce111048080c0424e1110b8080c0414e111084082c400ce414024082c2024e3ce274082c2014e3ce254082c1044e3ce2a4082c100ce3cd064082c0844e3ce294082c080ce3cd044082c0484e414094082c0424e3cd0c4082c0414e3cd0a041031024c3c70d041031014c3c70b041030844c3c71004103080cc3c706041030444c3c70f04103040cc3c704041030224c3c70c041030214c3c70904102040cc18c00040851024c3c70e040850844c3c71104085040cc3c705040850214c3c70a04082001cc1090104080081cc1090004005042cc3c702040031024c10b05040030844c10b0704003080cc1080404003040cc10b00040030224c10806040030214c10b0204001142cc3c701040011234c3c707040010c4cc3c703040010a54c3c70801c20201ce3cd0201c20101ce3cd0101c10400ce1950701c10101ce3cd0001c08400ce1950601c08200ce1950101c04008ce1130301c04004ce1130201c00084ce1130101c00082ce1130000184081cc3c70000184001cc1080200182100cc18c0100182001cc1080100181004cc1090500181002cc1090400180081cc1080000180042cc10903001031014c10b0300103080cc10b01001030444c10b0600103040cc10803001030224c10b04001030214c1080500101042cc1090200010801ca1050100010400ca0460200010041ca1050000010020ca0460100007100cc10a0200007080cc10a0100007040cc10a00000070244c10a05000070224c10a04000070214c10a0300000c40ca1050400000c20ca1050300000c124a1050600000c114a1050500000820ca0460000000422ca1050200000110c81040000000109481040100000100c80430100000010c80430000000001c80420000000000c604100000000004404000
    60 8 0 117

def tableWitnessChunk1 : TreeCountTable :=
  decodeCountTree
    0x804030804006811302c0201820400340898260100c080403a07b60100806020400d019f06804030080026808e82c0201800040b404740e00808160804a07ae39004040b0401503d71780202058102281eb90c010102c080340f5c4200808160208a07ae41004040b0100d03d70d80202058041281eb8d4010102c020540f5c550102c200803a1c340a80816100201d0e1a034040b020800682f1862020580840034178c2d0102c020021a08420680816000804d03db074040b000401681ed8120205800102340f70110102c000411a07b80680816000104d03d7084040b000081681eb8381020308020b3b23c08081018400099c79c2604080c20002ce3ce0c02040608080e76478001020304002338f3860081018200039c79c0a04080c08208cec8f0402040604004671e70b81020302000738f3810081018088099d91e0604080c04004ce3ce1202040602001671e70581020300101338f3844081018008059c79c1404080c00208ce3ce1602040600100e71e70181020300042338f3854081018002039c79c0404080c00084ce3ce0f02040600041671e70481020007101138f38b0081000388049c79c500408001c2084e3ce300204000e100671e68401020007042138f38b8081000382019c79a0a0408001c080ce414000204000e022271e68901020007010938f342c081000380829c828060404000c2024e1110d020200060822708887810100030403384441c080800180849c222180400101c4044e3ce2b0200080e200a71e71301000407082138f38bc080020384019c79a0e0400101c100ce414010200080e044271e71681000407020338f340c080020380889c79a220400101c0424e414040200080e020a71e68481000308021338f3838080018401019c32a0004000c20004ce1110302000608080e71e7008100030400233844814080018200039c2200404000c08200ce1950302000602202671e7080100030110033865414080018080099c2200804000c00208ce1120302000600100e7088008100030004073844400080018001059c224000400080c2014e1110a0200040604227088870100020302033844414080010180829c2221201c10080403d0d960000e0801840128213820070400c10094109c0403820060410a084e1401c10030204504270700e04080000e80cf010070200c10094109c0003810060408a084e0c01c04001001d019e0100e0108840128213828070084410094109c0c03804220410a084e1601c02110204504270900e0104820128213810070082408114109c2003804000023a02300401c00040801d019e0000e00010004e808c008070000008174046000001820188049c79a1e000c100c2024e4140500060806084271e68a800304030411390501c001820181019c79c34000c100c0414e3ce2200060406101271e68680030203041138f344c001810181019c79c32000c080c0414e3ce21
    73 8 0 116

def tableWitnessChunk2 : TreeCountTable :=
  decodeCountTree
    0x8000200008986686cb01c0001000044a3543658360000800021a25a1b2c050000400010c9350d960c800020000858a686cb0240001000042a554365838e040100382008a5e5c2870200801c080852f2e1b38100200e1002297970a9c0801007020414bcb890e020200182008a4c620470101000c0808526310838080200e2002297970b1c0401007020814bcb8b4e010200184008a4c620870081000c0810526310b380404006200229318829c020200302081498c434e008001184008a485e0670040008c10045242f01380200046040829217849c010002302021490bc1ce008000988008a485e0a70040004c08205242f0b380001026080229217801c000081302021490bc18e000040588008a485e0870000202c20045242f02380001016041029217851c000080b02041490bc2003020100e2008a1c343e018100807100250e206600c08040384022870d0f006040201c2005438814c03020100e0820a1c3452018100807040850e1a2200c0804038200686cb05006040201c0841438821803020100e0401a1c3410018100807010850e207a00c08040380806870d03006040201c0211436586803020100e0104a1c3420018100807008150e1a0c00c0800038402282110a006040001c1021410886403020000e0201a0844020181000070081504220400c0408018802282f18b006020400c20114178c500301020060820a0bc6360180810030408505e31800c0408018100682f183006020400c04034178c100301020060104a0bc6220180810030081505e30e00c0400038802282110b006020001c1041410887403010000e0201a0844000180800070081504220300c0200098802281eb92806010004c201141084280300800260820a07ae560180400130408504210d00c0200098100681eb88806010004c040341084140300800260104a07ae360180400130081504210800c02000588022821086006010002c1041410843c0300800160201a08420801804000b0081504210700c0004038802282110a806000201c1041410887003000100e0401a0844040180008070082504220500c00020588022821085806000102c201140f5c900300008160820a08421c01800040b0408503d72a00c00020581006821083006000102c040340f5c380300008160104a08421201800040b0081503d71600c0000018902681ed83006000000c421940f70300300000061209a07b6080180000030885503dc0b00c0000018308681ee02806000000c142340f70080300000060924a07b6180180000030489503db0b0080608040281687100200403040142009410a00802018200a0804a0844100100c100502085042806008060802810228211080040304000081740f5c0c0201810200201a044c040100c0803040250422060080604018102282110700403010442009410a00c0201808220804a0844160100c0411020850428070080602088102282110980403010004403404940c0201808000023a0232060100c02090402504220900806010481022821108804030080040074067c0c0201804000221a033c060100c00080403d03d7000080600020480680cf02804030001020074067c000201800040211a024a020100c00020009d011901
    81 8 0 116

def tableWitnessChunk3 : TreeCountTable :=
  decodeCountTree
    0x8000608020480682f1814000304010040340898020001820040013a07ae090000c10020001d019f048000608008201682f1804000302044200941088360001810220804a0850030000c08110208504221880006040881022821402c000302044000340494160001810062010a0844350000c08030810504221e80006040182012821103c00030200c0811410883e0001810060001a023a170000c08001100d0125048000604000201e81eb8140003020000c1340f70060001810000023a0232090000c04100108d05e30180006020800806811300c0003010044003408981a0001808001003a033e050000c02100009d03d7058000601080000e80cf82c0003008244021410886e0001804121020a08443f0000c02090402504220a800060104810228211094000300824004340f701e0001804020021a033c090000c02000900d011d0a80006000880046808e83c000300020140b40f70020001800100807a07ae030000c00080110d0125028000600040008e808c8140003000142003406781a0001800081003a033e030000c00030008d01240180006000100846808e834000300004081340494020001800000a05a023a050000c00000304d011d048000600000102e808c80400020184010034089812000100c100205a07b6030000806041000d02260880004030100046808e84400020180420034067c1e000100c000403a023a0100004140b100850e207d800020a058800a870d07c00010502c204143882260000828161001a1c341500004140b040250e205c800020a058200a870d07400010502c081143881c20000828160401a1c341300004140b011050e1a27800020a0580822870d0c400010502c040343658160000828160110a1c344100004140b008250e1a11800020a058040a86cb07c0001048344021438820a00008241a1020a1c411d00004120d040250e205e8000209068102287103940001048340403436581e00008241a0102a1b2c23000041009140a50e205680002080489062871034c0001040243049438816a0000820121428a1c40db0000410090502d0e20008000208048241a87101940001040240c134388026000082012050aa1c406f000040c13100850e207f80002060984082871045c00010304c100943881760000818260408a1c40e3000040c130100d0d96068000206098040a86cb0840001028544021438820e00008142a1020a1c411f000040a15040250e205f80002050a81022871039c0001028540403436582200008142a0102a1b2c25000040811140a50e20578000204088906287103540001020443049438816e0000810221428a1c40dd0000408110502d0e20018000204088241a871019c0001020440c13438802a000081022050aa1c4071000040403140a50e205480002020189062871033c00010100c442343880460000808062112a1c407b0000404030c1250e2058800020201850a2871035c00010100c244343880620000808061122a1c4085000040205140a50e20558000201028906287103440001008144423438804a00008040a2112a1c407d0000402050c1250e2059800020102850a287103640001008142443438806600008040a1122a1c4087000040001150ad0d9601
    81 8 0 116

def tableWitnessChunk4 : TreeCountTable :=
  decodeCountTree
    0x8080600008441a87101b40403000041443438805e0201800020a05a1c40050100c0001049150e20418080600008241a87101a40403000040c2343880420201800020609a1c40170100c0001028950e203c8080600008142a87101cc04020100c40214178c660201008062008a0bc62b0100804030810505e31c8080402018401282f189404020100c10414178c6a0201008060802a0bc61f0100804030208505e3178080402018100682f182c04020100c04114178c4e0201008060201a0bc6070100804030082505e3108080402018040a82f186c040003840002340f6c2a020001c200009a07b611010000e080201d0e1a028080007040008681ee05404000381008074386806020001c080021a07b813010000e020800d05e3098080007010200682f1844040003804002340f5c2e020001c020009a07ae13010000e000102d0421008040a08048804286cb124020504024204143658aa0102820120804a1c40c3008141009020450e20758040a08048080687101740205040240205438813a0102810222010a1b2c4d008140811081050d962c8040a040882012871031c020502044081143881de0102810220201a1c4063008140811008150e20518040a020188042871040c02050100c204143882360102808060804a1b2c2b008140403020450d961c8040a020180806871013c02050100c0205438811e01028040a2010a1c410b008140205081050e20918040a01028201286cb0bc0205008140811436587a01028040a0201a1c4055008140205008150e204a8040a00008884687100a4020500004422543881020102800021221a1c4037008140001089150e20458040a000082816871001c020500004120d43880d60102800020609a1c4019008140001028550e203a8040400038402281eb91c02020001c200940f5c7601010000e0810a07ae530080800070400d03d7138040400038104281eb93c02020001c080340f5c3e01010000e0108a07ae3f0080800070082503d7198040004038402281eb91402000201c200540f5c6201000100e0810a07ae510080008070400d03d7128040004038084281eb93402000201c040340f5c3201000100e0108a07ae3d0080008070081503d71480400030801006811301c020001820041340f6c16010000c080011a023a130080006021000d0226078040003008400680cf844020001800100740474060002808162010a1c40fd00014040b100250e1a178000a020584082871045400050102c2003438682e0002808160804a1c342500014040b040150e20528000a020581082870d14400050102c081143868660002808160401a1b2c1300014040b010450e206f8000a020580806870d03c00050102c022143868860002808160104a1b2c2700014040b008150e1a0d8000807080001681ed81c00040382010074386812000201c081001a0bc615000100e040201d0e1a008000807010200682f183c000403808004340f7022000201c020011a07ae15000100e010004d0421028000807000804681ed84c000403800204340f701a000201c000209a084203000100e000102d03d706800060804840128211064000304024100b43880220001820120804a0850010000c100902085042217
    81 8 0 116

def tableWitnessChunk5 : TreeCountTable :=
  decodeCountTree
    0x8030040004c400852430058030040004c102052430088030000801c1004524290d8030000801c080852429138030000401c20045242c028030000401c08105242c068030000204c10045242a068030000204c08085242a0a8030000202c40085242c058030000202c10205242c0880200c0400c0802524290380200c0400c0404524290980200c010240802524290580200c010240404524290b40202c1000c200852f2d4740202c1000c200452f2d3d40202c1000c101052f2d5540202c1000c100252f2e0940202c1000c081052f2d4f40202c1000c080252f2e0340202c1000c040852f2e1840202c1000c040452f2e0f40202c01084200852f2d4c40202c01084200452f2d3e40202c01084101052f2d5a40202c01084100252f2e0b40202c01084081052f2d5040202c01084080252f2e0740202c01084040852f2e1a40202c01084040452f2e13010100c1009100850d9623010100c1009081050d9629010100c1009040250e2060010100c1009020450e2074010100c10090100d0e202d010100c1009008150e204d010100c1005100850e1a24010100c1005100450d961f010100c1005081050e1a2b010100c1005080250e2064010100c1005041050d9627010100c1005040250e1a14010100c1005020850e207b010100c1005020450e1a1b010100c10050100d0e202b010100c1005008150e204b010100c10010900d0e2023010100c10010500d0e2021010100c0811100850d9625010100c0811081050d962b010100c0811040250e2062010100c0811020450e2076010100c08110100d0e2030010100c0811008150e2050010100c0803100850e1a23010100c0803100450e2078010100c0803081050e1a2a010100c0803080250d9618010100c0803041050e2087010100c0803040250e1a13010100c0803020850d9621010100c0803020450e1a1a010100c08030100d0e2028010100c0803008150e2048010100c08011100d0e2025010100c08010300d0e201f010100c0411100850e1a26010100c0411100450d9620010100c0411081050e1a2d010100c0411080250e2065010100c0411041050d9628010100c0411040250e1a16010100c0411020850e207c010100c0411020450e1a1d010100c04110100d0e202f010100c0411008150e204f010100c0403100850e2080010100c0403081050e208c010100c0403040250d9614010100c0403020450d961b010100c04030100d0e2026010100c0403008150e2046010100c04011100d0e2024010100c04010300d0e201e010100c0209100850e1a25010100c0209100450e2079010100c0209081050e1a2c010100c0209080250d9619010100c0209041050e2088010100c0209040250e1a15010100c0209020850d9622010100c0209020450e1a1c010100c02090100d0e202c010100c0209008150e204c010100c0205100850e2084010100c0205081050e2090010100c0205040250d9616010100c0205020450d961d010100c02050100d0e2029010100c0205008150e2049010100c02010900d0e2022010100c02010500d0e2020010100c00110108d0e2016010100c00110104d0e200f010100c00090110d0e201d010100c00090102d0e2007010100c00050110d0e201c010100c00050102d0e2006010100c00030108d0e2015010100c00030104d0e200e010100c00011108d0e2013010100c00011104d0e200d010100c0001108950e203f010100c0001108550e203b010100c00010910d0e201a010100c00010902d0e2005
    88 8 0 116

def tableWitnessChunk6 : TreeCountTable :=
  decodeCountTree
    0x8000181001026040429796a0c0000c080080304011498c40200006040040181010a4c620d000030200004c2004524291080001810000260408292148b40000c0401007100414bcb56e00006020080384040a5e5abf000030100008c20045242a09800018080004608022921800c0000c040002302041490a83600006020001181010a486009000030100001c10045242c01800018080000e0404292160240000c020200310041498c43200006010100184040a4c621f000030041004c100452f2d3b8000180208026040429796a140000c010400304011498c40600006008200181010a4c620f000030040004c40105242c07800018020002610102921604c0000c000202304011490c00200006000101181010a486007000030000801c10045242c00800018000400e04042921601c0000c000100708011490a43e00006000080381020a48522b000030000202c40105243007800018000101610102921804c0000c000080b08011490a82200006000040581020a4854190000200c0801408025242904800010060400a02022921485400008030081102009490a41a00004018040880808a485218701000c08009040085503400380800604004810082a81a021c0400300808410021540d008e0200180404204020aa0680c700204408009040085503401380102204004810082a81a029c0081100808410021540d00ce0040880404204020aa0680e00c0400c10024200852f2e1e0060200608012080829797138030100302009080214bcb87001808018100482020a5e5c4a00c0400c080240200d2f2d0c00602006040120080a9796920030100301021080214bcb88801808018081082020a5e5c5600c0400c04044200852f2e200060200602022080829797148030100301011008034bcb43801808018080880202a5e5a4c00c0400c0200c200852f2d450060200601006080829796a98030100300405080214bcb52801808018020282020a5e5ab000c0400c000042208d2f2d0000602006000021084a97968c0030100300001048434bcb40801808018000082222a5e5a3400c04000070400008d2429020060200003810000869215028030100001c0001007490a404018080000e0000405a48540600c0102410024200852f2e1f0060081208012080829797140030040902009080214bcb87401802048100482020a5e5c4c00c01024080240200d2f2d0d00600812040120080a9796928030040901021080214bcb88c01802048081082020a5e5c5800c0102404044200852f2e210060081202022080829797150030040901011008034bcb43c01802048080880202a5e5a4e00c010240200c200852f2d460060081201006080829796aa0030040900405080214bcb52c01802048020282020a5e5ab200c01024000042208d2f2d0100600812000021084a97968c8030040900001048434bcb40c01802048000082222a5e5a3600c01000130400008d242a040060080009810000869215810030040004c0001007490a80401802000260000405a48560200c000041202c200852f2d430060000209016080829796a8803000010440d080214bcb52001800008220682020a5e5aac00c000040608c200852f2d440060000203046080829796a90030000101425080214bcb524018000080a1282020a5e5aae00c00000030400409d2429000060000001820010569215010030000000c0801047490a80001800000060400425a485600008030200202c200452f2d3c0040181001016040829796a700200c080000b04011490a43801006040000581010a485228008030100401c400852f2d4d004018080200e081029796af00200c020200310021498c42401006010100182040a4c621c008030080008c2004524300200401804000460802292150380200c020002302041490c01801006010001181010a485416008030041000c20045263103
    97 8 0 116

def tableWitnessChunk7 : TreeCountTable :=
  decodeCountTree
    0x8000060200481001208010aa0641b00000c0400902002408041540c8660000180801201010820042a81908c000030100240202102010550321d8000060100881001208010aa0641f00000c0201102002408041540c86e0000180402201010820042a81909c000030080440202102010550321f8000060100182004208010aa0642900000c0200304008408041540c8820000180400604020820042a8190b40000300800c080410201055032228000060040482004208010aa0642b00000c0080904008408041540c8860000180101204020820042a8190bc00003002024080410201055032230030080000381002202004aa064000060100000702004402011540c81800c0200000e02010808012a8190100180400001c040210080455032080030040000382002202004aa064020060080000704004402011540c81c00c0100000e02020808012a8190180180200001c040410080455032090030020000981002202004aa066000060040001302004402011540cc1800c0080002602010808012a8198100180100004c040210080455033080030020000582002202004aa066020060040000b04004402011540cc1c00c0080001602020808012a8198180180100002c040410080455033090030000100382002204004aa064080060000200704004402021540c82800c0000400e02020810012a8190280180000801c0404100808550320b0030000080582002204004aa066080060000100b04004402021540cc2800c0000201602020810012a8198280180000402c0404100808550330b0020060200281001208010aa0641800400c0400502002408041540c8600080180800a01010820042a819080010030100140202102010550321c0020060080881001208010aa0641c00400c0101102002408041540c8680080180202201010820042a819090010030040440202102010550321e0000201006040000980401a5e5a12000040200c0800013004054bcb484000080401810000160100697968380001008030200002c010152f2d1f0000201006020001180401a5e5a16000040200c0400023004054bcb48c0000804018080000e0100697968280001008030100001c010152f2d1d0000201006010001180401a5e5a14000040200c0200023004054bcb4880000804018040000e0100697968200001008030080001c010152f2d1c0000201006008000980401a5e5a10000040200c0100013004054bcb480000080401802000160100697968300001008030040002c010152f2d1e0000201006000200980801a5e5a2a000040200c0004013004094bcb4b4000080401800080160200697968980001008030001002c010252f2d2b0000201006000101180801a5e5a2e000040200c0002023004094bcb4bc0000804018000400e0200697968880001008030000801c010252f2d290000201006000081180801a5e5a2c000040200c0001023004094bcb4b80000804018000200e0200697968800001008030000401c010252f2d280000201006000040980801a5e5a28000040200c0000813004094bcb4b0000080401800010160200697968900001008030000202c010252f2d2a0000201000038200881004a5e5a6200004020000704011010114bcb4dc00008040000e0801204012979698000010080001c10024040452f2d360000201000038101081004a5e5a6600004020000702021010114bcb4e400008040000e0400604012979701000010080001c0800c040452f2e0e0000201000038081081004a5e5a6400004020000701021010114bcb4e000008040000e0200604012979700800010080001c0400c040452f2e0d0000201000038020881004a5e5c0c00004020000700411010114bcb84800008040000e0081204012979702800010080001c01024040452f2e110000200800018100482004a48520e0000401000030200901021490a4440000802000060202208012921484000010040000c04044040852429120000200008038200282004a5e5a6800004000100704005010214bcb4fc00008000200e0400608012979704000010000401c0800c040852f2e170000200008038080188020a5e5ab800004000100701003080814bcb58000008000200e0200604012979700000010000401c0400c040452f2e0c0000200008038041082004a5e5a6a00004000100700821010214bcb50000008000200e0082208012979705000010000401c01044040852f2e190000200008038020488020a5e5aba00004000100700409080814bcb58400008000200e0081204012979702000010000401c01024040452f2e10
    115 8 0 116

def treeCounts : TreeCountTable :=
  (.node 576467383808492072 16 40 4 (.node 2258396883550824 4 36 0 (.node 412872737063 15 13 16 tableWitnessChunk0 tableWitnessChunk1) (.node 576462951335740840 54 22 11 tableWitnessChunk2 tableWitnessChunk3)) (.node 73895098420123928617 24 49 10 (.node 578719149195544744 56 32 68 tableWitnessChunk4 tableWitnessChunk5) (.node 37779040230892552847913 60 45 58 tableWitnessChunk6 tableWitnessChunk7)))
end A355997.Local
namespace A355997.Local

abbrev Edge := ℕ × ℕ
abbrev Shape := List ℕ

def subsets {α : Type} (l : List α) : List (List α) :=
  match l with
  | [] => [[]]
  | a :: as =>
    let s := subsets as
    s ++ s.map (a :: ·)

def choose {α : Type} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

def pairs (n : ℕ) : List Edge :=
  (List.range n).flatMap fun i =>
    ((List.range n).drop (i + 1)).map fun j => (i, j)

def join (groups : Array ℕ) (e : Edge) : Array ℕ :=
  let a := groups[e.1]!
  let b := groups[e.2]!
  groups.map fun c => if c == b then a else c

def components (n : ℕ) (edges : List Edge) : Array ℕ :=
  edges.foldl join (List.range n).toArray

def connected (n : ℕ) (edges : List Edge) : Bool :=
  let groups := components n edges
  0 < n && groups.all (· == groups[0]!)

def xorShift (s : Shape) (z : ℕ) : Shape :=
  (s.map (· ^^^ z)).insertionSort (· ≤ ·)

def shapeEdges (r : ℕ) (s : Shape) : List (Edge × ℕ) :=
  (pairs s.length).flatMap fun (a, b) =>
    let diff := s[a]! ^^^ s[b]!
    ((List.range r).filter (fun c => diff == 2 ^ c)).map fun c => ((a, b), c)

structure Piece where
  shape : Shape
  stabilizer : ℕ
  edges : List Edge
  trees : List (List ℕ)

def shapes (r : ℕ) : List Piece :=
  let cube := List.range (2 ^ r)
  (List.range (r + 3)).flatMap fun k =>
    (choose (k + 2) cube).filterMap fun s =>
      let orbit := cube.map (xorShift s)
      if orbit.all (fun s' => compare s s' != .gt) then
        let edges := shapeEdges r s
        let trees := (choose (s.length - 1) edges).filterMap fun es =>
          if connected s.length (es.map Prod.fst) then
            some ((List.range r).map fun c => (es.filter fun e => e.2 == c).length)
          else none
        if trees.isEmpty then none else
          some ⟨s, (orbit.filter (· == s)).length, edges.map Prod.fst, trees⟩
      else none

def pieceMultisets : ℕ → List Piece → ℕ → List (List Piece)
  | 0, _, h => if h = 0 then [[]] else []
  | fuel + 1, pieces, h =>
    if h = 0 then [[]] else
    (List.range pieces.length).flatMap fun i =>
      let pool := pieces.drop i
      match pool with
      | [] => []
      | p :: ps =>
        let cost := p.shape.length - 1
        if 0 < cost ∧ cost ≤ h then
          (pieceMultisets fuel (p :: ps) (h - cost)).map (p :: ·)
        else []

def multiplicities : List Piece → List ℕ → ℕ
  | [], cs => if cs.all (· == 0) then 1 else 0
  | p :: ps, cs =>
    (p.trees.map fun count =>
      if (count.zip cs).all (fun (a, b) => a ≤ b) then
        multiplicities ps ((cs.zip count).map fun (a, b) => a - b)
      else 0).sum

def targets (r : ℕ) : List (List ℕ) :=
  match r with
  | 1 => [[4]]
  | 2 => [[3, 2], [2, 3]]
  | _ => [[2, 2, 2]]

def symmetry : List Piece → ℕ
  | [] => 1
  | p :: ps => ((ps.filter fun q => p.shape == q.shape).length + 1) * symmetry ps

structure Link where
  src : ℕ
  dst : ℕ
  matching : List Edge

def links (r : ℕ) (ps : List Piece) : List Link :=
  let ss := (ps.map Piece.shape).toArray
  (pairs ps.length).flatMap fun (i, j) =>
    let A := ss[i]!
    let B := ss[j]!
    (List.range (2 ^ r)).filterMap fun z =>
      let es := (A.zipIdx).flatMap fun (x, a) =>
        (B.zipIdx).filterMap fun (y, b) => if x == y ^^^ z then some (a, b) else none
      if es.length ≥ 2 then some ⟨i, j, es⟩ else none

def linkForests : List Link → Array ℕ → List (List Link)
  | [], _ => [[]]
  | e :: es, groups =>
    let without := linkForests es groups
    if groups[e.src]! == groups[e.dst]! then without
    else without ++ (linkForests es (join groups (e.src, e.dst))).map (e :: ·)

def spanningTreeCount (n : ℕ) (es : List Edge) : ℤ :=
  let code := es.foldl (fun c (a,b) => c ||| (2 ^ (n * min a b + max a b))) 0
  (treeCounts.get (16 * code + n)).getD 0

def localGroups (t : ℕ) (F : List Link) : List (List ℕ) :=
  let labels := components t (F.map fun e => (e.src, e.dst))
  ((List.range t).filter fun i => labels[i]! == i).map fun i =>
    (List.range t).filter fun j => labels[j]! == i

def blockTreeCount (ps : List Piece) (F : List Link) (group : List ℕ) : ℤ :=
  let a := (ps.map (fun p => (p.shape.length, p.edges))).toArray
  let start := Array.replicate ps.length 0
  let (offset, size) := group.foldl
    (fun (offset, number) i => (offset.set! i number, number + a[i]!.1)) (start, 0)
  let inner := group.flatMap fun i =>
    a[i]!.2.map fun (x, y) => (offset[i]! + x, offset[i]! + y)
  let cross := (F.filter fun e => group.contains e.src).flatMap fun e =>
    e.matching.map fun (x, y) => (offset[e.src]! + x, offset[e.dst]! + y)
  spanningTreeCount size (inner ++ cross)

def weight (ps : List Piece) (F : List Link) : ℚ :=
  1 / (((localGroups ps.length F).map (blockTreeCount ps F)).prod : ℚ)

def mobius (ps : List Piece) (F : List Link) : ℚ :=
  ((subsets F).map fun sub => (-1 : ℚ) ^ (F.length - sub.length) * weight ps sub).sum

def mass (ps : List Piece) (F : List Link) : ℕ :=
  let sizes := (ps.map (·.shape.length)).toArray
  ((localGroups ps.length F).map fun group => (group.map fun i => sizes[i]!).sum).prod

def term (r : ℕ) (ps : List Piece) (F : List Link) (count : ℕ) : ℚ :=
  let stabilizers := (ps.map Piece.stabilizer).prod
  let choices := (F.map (·.matching.length)).prod
  (48 * count : ℚ) * choices * mass ps F * mobius ps F /
    (r.factorial * symmetry ps * stabilizers : ℕ)

def row (r v : ℕ) : List ℚ :=
  (List.range 6).map fun e =>
    ((pieceMultisets (r + 3) (shapes r) (r + 3)).map fun ps =>
      let count := ((targets r).map (multiplicities ps)).sum
      if count == 0 || v != r + 3 + ps.length then 0
      else
        (((linkForests (links r ps) (List.range ps.length).toArray).filter
          (fun F => F.length == e)).map (fun F => term r ps F count)).sum).sum

end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
def pairGraph (n : ℕ) (es : List Edge) : SimpleGraph (Fin n) :=
  fromEdgeSet {e | ∃ u v : Fin n, (u.val,v.val) ∈ es ∧ e = s(u,v)}

theorem pairGraph_adj_iff {n : ℕ} {es : List Edge} {u v : Fin n} :
    (pairGraph n es).Adj u v ↔
      u ≠ v ∧ ((u.val,v.val) ∈ es ∨ (v.val,u.val) ∈ es) := by
  rw [pairGraph, fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨a, b, hab, he⟩, hn⟩
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hn, Or.inl hab⟩
    · exact ⟨hn, Or.inr hab⟩
  · rintro ⟨hn, hab | hab⟩
    · exact ⟨⟨u,v,hab,rfl⟩,hn⟩
    · exact ⟨⟨v,u,hab,Sym2.eq_swap⟩,hn⟩

theorem pairGraph_nil (n : ℕ) : pairGraph n [] = ⊥ := by
  ext u v
  simp [pairGraph_adj_iff]

theorem pairGraph_append_singleton {n : ℕ} (es : List Edge) (u v : Fin n) :
    pairGraph n (es ++ [(u.val,v.val)]) = pairGraph n es ⊔ edge u v := by
  ext a b
  simp only [pairGraph_adj_iff, List.mem_append, List.mem_singleton, Prod.mk.injEq,
    sup_adj, edge_adj]
  constructor
  · rintro ⟨hne, (h | h) | (h | h)⟩
    · exact Or.inl ⟨hne, Or.inl h⟩
    · exact Or.inr ⟨Or.inl ⟨Fin.ext h.1, Fin.ext h.2⟩, hne⟩
    · exact Or.inl ⟨hne, Or.inr h⟩
    · exact Or.inr ⟨Or.inr ⟨Fin.ext h.2, Fin.ext h.1⟩, hne⟩
  · rintro (⟨hne, h | h⟩ | ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩, hne⟩)
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact ⟨hne, Or.inl (Or.inr ⟨rfl,rfl⟩)⟩
    · exact ⟨hne, Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
section

variable {V L : Type*} [DecidableEq L]

def merge (p : V → L) (a b : V) (v : V) : L :=
  if p v = p b then p a else p v

theorem merge_eq_iff (p : V → L) (a b u v : V) :
    merge p a b u = merge p a b v ↔
      p u = p v ∨ (p u = p a ∧ p v = p b) ∨ (p u = p b ∧ p v = p a) := by
  unfold merge
  split_ifs <;> grind

theorem reachable_sup_edge_iff_of_labels {G : SimpleGraph V} (p : V → L)
    (h : ∀ u v, p u = p v ↔ G.Reachable u v) (a b u v : V) :
    merge p a b u = merge p a b v ↔ (G ⊔ edge a b).Reachable u v := by
  constructor
  · intro hm
    rw [merge_eq_iff] at hm
    have hab : (G ⊔ edge a b).Reachable a b := by
      classical
      by_cases he : a = b
      · exact he ▸ Reachable.rfl
      · exact (show (G ⊔ edge a b).Adj a b from Or.inr ((edge_adj a b a b).mpr ⟨Or.inl ⟨rfl,rfl⟩, he⟩)).reachable
    rcases hm with he | ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ((h u v).mp he).mono le_sup_left
    · exact (((h u a).mp hu).mono le_sup_left).trans
        (hab.trans (((h v b).mp hv).mono le_sup_left).symm)
    · exact (((h u b).mp hu).mono le_sup_left).trans
        (hab.symm.trans (((h v a).mp hv).mono le_sup_left).symm)
  · rintro ⟨q⟩
    induction q with
    | nil => rfl
    | @cons u w v huw _ ih =>
      apply Eq.trans _ ih
      apply (merge_eq_iff p a b u w).mpr
      rcases huw with h' | h'
      · exact Or.inl ((h u w).mpr h'.reachable)
      · rcases ((edge_adj a b u w).mp h').1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
end

theorem join_size (xs : Array ℕ) (e : Edge) : (join xs e).size = xs.size := by
  simp [join]

theorem getD_join {n : ℕ} (xs : Array ℕ) (a b v : Fin n)
    (hsize : xs.size = n) :
    (join xs (a.val,b.val))[v.val]! =
      merge (fun w : Fin n => xs[w.val]!) a b v := by
  have hv : v.val < xs.size := hsize ▸ v.isLt
  let f (c : ℕ) := if c == xs[b.val]! then xs[a.val]! else c
  change (xs.map f)[v.val]! = _
  have hm : v.val < (xs.map f).size := by simpa using hv
  rw [getElem!_pos (xs.map f) v.val hm, Array.getElem_map]
  simp [f, merge, getElem!_pos xs v.val hv]

theorem components_size (n : ℕ) (es : List Edge) : (components n es).size = n := by
  induction es using List.reverseRecOn with
  | nil => simp [components]
  | append_singleton es e ih =>
    simpa [components, List.foldl_append, join_size] using ih

theorem components_append_singleton (n : ℕ) (es : List Edge) (e : Edge) :
    components n (es ++ [e]) = join (components n es) e := by
  simp [components, List.foldl_append]

theorem components_eq_iff (n : ℕ) (es : List Edge)
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (u v : Fin n) :
    (components n es)[u.val]! = (components n es)[v.val]! ↔ (pairGraph n es).Reachable u v := by
  induction es using List.reverseRecOn generalizing u v with
  | nil =>
    have hu : u.val < (components n []).size := by rw [components_size]; exact u.isLt
    have hv : v.val < (components n []).size := by rw [components_size]; exact v.isLt
    rw [getElem!_pos (components n []) u.val hu, getElem!_pos (components n []) v.val hv, pairGraph_nil]
    simp [components, Fin.ext_iff]
  | append_singleton es e ih =>
    obtain ⟨a, b⟩ := e
    have he := h (a,b) (by simp)
    let a' : Fin n := ⟨a,he.1⟩
    let b' : Fin n := ⟨b,he.2⟩
    have hrest : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => h e (by simp [he])
    change (components n (es ++ [(a'.val,b'.val)]))[u.val]! =
      (components n (es ++ [(a'.val,b'.val)]))[v.val]! ↔ _
    rw [components_append_singleton, getD_join _ a' b' u (components_size n es),
      getD_join _ a' b' v (components_size n es), pairGraph_append_singleton es a' b']
    exact reachable_sup_edge_iff_of_labels _ (ih hrest) a' b' u v
end A355997.Local
namespace A355997.Local

open SimpleGraph
theorem connected_iff (n : ℕ) (es : List Edge)
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    connected n es = true ↔ (pairGraph n es).Connected := by
  simp only [connected, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true',
    beq_iff_eq]
  constructor
  · rintro ⟨hn, he⟩
    let r : Fin n := ⟨0, hn⟩
    have hr (v : Fin n) : (pairGraph n es).Reachable v r := by
      apply (components_eq_iff n es h v r).mp
      apply he
      have hv : v.val < (components n es).size := (components_size n es).symm ▸ v.isLt
      rw [getElem!_pos (components n es) v.val hv, Array.mem_iff_getElem]
      exact ⟨v.val, hv, rfl⟩
    exact { preconnected := fun u v => (hr u).trans (hr v).symm, nonempty := ⟨r⟩ }
  · intro hc
    obtain ⟨u⟩ := hc.nonempty
    have hn : 0 < n := Nat.zero_le _ |>.trans_lt u.isLt
    refine ⟨hn, fun x hx => ?_⟩
    rw [Array.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    let v : Fin n := ⟨j, (components_size n es) ▸ hj⟩
    let r : Fin n := ⟨0, hn⟩
    have hr := (components_eq_iff n es h v r).mpr (hc v r)
    rw [getElem!_pos (components n es) j hj] at hr
    exact hr

theorem subsets_eq_sublists' {α : Type} (l : List α) : subsets l = l.sublists' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [subsets, List.sublists'_cons, ih]

theorem choose_perm_sublistsLen {α : Type} (k : ℕ) (l : List α) :
    List.Perm (choose k l) (l.sublistsLen k) := by
  induction l generalizing k with
  | nil => cases k <;> simp [choose]
  | cons a l ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      rw [choose, List.sublistsLen_succ_cons]
      exact (((ih _).map _).append (ih _)).trans List.perm_append_comm

theorem mem_choose {α : Type} {k : ℕ} {l s : List α} :
    s ∈ choose k l ↔ s.Sublist l ∧ s.length = k :=
  (choose_perm_sublistsLen k l).mem_iff.trans List.mem_sublistsLen

theorem choose_nodup {α : Type} (k : ℕ) {l : List α} (h : l.Nodup) :
    (choose k l).Nodup :=
  (choose_perm_sublistsLen k l).nodup_iff.mpr (List.nodup_sublistsLen k h)

theorem mem_drop_range {i j n : ℕ} : j ∈ (List.range n).drop i ↔ i ≤ j ∧ j < n := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨k, hk, he⟩
    simp only [List.getElem_range] at he
    simp only [List.length_range] at hk
    omega
  · rintro ⟨hi, hj⟩
    refine ⟨j - i, by simp; omega, ?_⟩
    simp only [List.getElem_range]
    omega

theorem mem_pairs {n a b : ℕ} : (a,b) ∈ pairs n ↔ a < b ∧ b < n := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, mem_drop_range]
  constructor
  · rintro ⟨i, _, j, ⟨hij, hj⟩, rfl, rfl⟩
    exact ⟨hij, hj⟩
  · rintro ⟨hab, hb⟩
    exact ⟨a, hab.trans hb, b, ⟨hab, hb⟩, rfl, rfl⟩

theorem mem_shapeEdges {r a b i : ℕ} {s : Shape} :
    ((a,b),i) ∈ shapeEdges r s ↔ a < b ∧ b < s.length ∧ i < r ∧ s[a]! ^^^ s[b]! = 2 ^ i := by
  simp only [shapeEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a',b'⟩, hp, j, ⟨hj,hxor⟩, h, rfl⟩
    obtain ⟨rfl,rfl⟩ := h
    have hh := mem_pairs.mp hp
    exact ⟨hh.1, hh.2, hj, hxor⟩
  · rintro ⟨ha,hb,hi,hxor⟩
    exact ⟨(a,b), mem_pairs.mpr ⟨ha,hb⟩, i, ⟨hi,hxor⟩, ⟨rfl,rfl⟩, rfl⟩
end A355997.Local
namespace A355997.Local

theorem components_bounds_fixed (n : ℕ) (es : List Edge)
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (v : Fin n) :
    (components n es)[v.val]! < n ∧
      (components n es)[(components n es)[v.val]!]! = (components n es)[v.val]! := by
  induction es using List.reverseRecOn generalizing v with
  | nil =>
    have hv : v.val < (components n []).size := (components_size n []).symm ▸ v.isLt
    have hval (i : ℕ) (hi : i < n) : (components n [])[i]! = i := by
      rw [getElem!_pos (components n []) i ((components_size n []).symm ▸ hi)]
      simp [components]
    rw [hval v.val v.isLt]
    exact ⟨v.isLt, hval v.val v.isLt⟩
  | append_singleton es e ih =>
    obtain ⟨a,b⟩ := e
    have he := h (a,b) (by simp)
    have hrest : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => h e (by simp [he])
    let A : Fin n := ⟨a,he.1⟩
    let B : Fin n := ⟨b,he.2⟩
    let g (x : Fin n) := (components n es)[x.val]!
    let g' (x : Fin n) := (components n (es ++ [(a,b)]))[x.val]!
    have hg' (x : Fin n) : g' x = merge g A B x := by
      unfold g'
      change (components n (es ++ [(A.val,B.val)]))[x.val]! = _
      rw [components_append_singleton, getD_join _ A B x (components_size n es)]
    have hfixed (x : Fin n) (hx : g x < n) : g ⟨g x, hx⟩ = g x := (ih hrest x).2
    have hbound (x : Fin n) : g' x < n := by
      rw [hg', merge]
      split_ifs
      · exact (ih hrest A).1
      · exact (ih hrest x).1
    refine ⟨hbound v, ?_⟩
    change g' ⟨g' v, hbound v⟩ = g' v
    rw [hg']
    by_cases hv : g v = g B
    · have heq : g' v = g A := by rw [hg', merge, if_pos hv]
      have hh : g ⟨g' v, hbound v⟩ = g A := by
        have ht : (⟨g' v,hbound v⟩ : Fin n) = ⟨g A,(ih hrest A).1⟩ := Fin.ext heq
        rw [ht, hfixed]
      change (if g ⟨g' v,hbound v⟩ = g B then g A else g ⟨g' v,hbound v⟩) = g' v
      rw [hh,heq,ite_self]
    · have heq : g' v = g v := by rw [hg', merge, if_neg hv]
      have hh : g ⟨g' v, hbound v⟩ = g v := by
        have ht : (⟨g' v,hbound v⟩ : Fin n) = ⟨g v,(ih hrest v).1⟩ := Fin.ext heq
        rw [ht, hfixed]
      change (if g ⟨g' v,hbound v⟩ = g B then g A else g ⟨g' v,hbound v⟩) = g' v
      rw [hh,heq,if_neg hv]
end A355997.Local
namespace A355997.Local

open SimpleGraph
theorem card_pairGraph_edges (n : ℕ) (es : List Edge) (hnd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    Nat.card (pairGraph n es).edgeSet = es.length := by
  classical
  let f (e : {e : Edge // e ∈ es}) : (pairGraph n es).edgeSet := by
    have he := hb e.val e.property
    let a : Fin n := ⟨e.val.1, he.1.trans he.2⟩
    let b : Fin n := ⟨e.val.2,he.2⟩
    refine ⟨s(a,b), pairGraph_adj_iff.mpr ⟨?_, Or.inl ?_⟩⟩
    · exact fun h => he.1.ne (congrArg Fin.val h)
    · exact e.property
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a,b⟩, hab⟩ ⟨⟨u,v⟩, huv⟩ he
      have heq := congrArg Subtype.val he
      change s((⟨a,_⟩ : Fin n), (⟨b,_⟩ : Fin n)) =
        s((⟨u,_⟩ : Fin n), (⟨v,_⟩ : Fin n)) at heq
      rw [Sym2.eq_iff] at heq
      have ha := (hb _ hab).1
      have hb' := (hb _ huv).1
      apply Subtype.ext
      rcases heq with ⟨he1,he2⟩ | ⟨he1,he2⟩
      · exact Prod.ext (congrArg Fin.val he1) (congrArg Fin.val he2)
      · have h1 := congrArg Fin.val he1
        have h2 := congrArg Fin.val he2
        change a = v at h1
        change b = u at h2
        omega
    · rintro ⟨e, he⟩
      revert he
      refine Sym2.inductionOn e fun a b hab => ?_
      rcases (pairGraph_adj_iff.mp hab).2 with h | h
      · exact ⟨⟨(a.val,b.val),h⟩, rfl⟩
      · exact ⟨⟨(b.val,a.val),h⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  let hset (e : Edge) : e ∈ es.toFinset ↔ e ∈ es := List.mem_toFinset
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hset), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact List.toFinset_card_of_nodup hnd

theorem list_graph_isTree_iff (n : ℕ) (es : List Edge) (hnd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hn : 0 < n) :
    (pairGraph n es).IsTree ↔ connected n es = true ∧ es.length = n - 1 := by
  rw [isTree_iff_connected_and_card, card_pairGraph_edges n es hnd hb, Nat.card_fin,
    connected_iff n es (fun e he => ⟨(hb e he).1.trans (hb e he).2, (hb e he).2⟩)]
  have h : es.length + 1 = n ↔ es.length = n - 1 := by omega
  simp [h, and_comm]
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
def shapePoint (r : ℕ) (s : Shape) (i : Fin s.length) : Fin r → Fin 2 :=
  word r s[i.val]

theorem shapePoint_injective {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3)
    {s : Shape} (hs : s.Nodup) (hb : ∀ x ∈ s, x < 2^r) :
    Function.Injective (shapePoint r s) := by
  intro i j he
  let I : Fin (2^r) := ⟨s[i.val], hb _ (List.getElem_mem i.isLt)⟩
  let J : Fin (2^r) := ⟨s[j.val], hb _ (List.getElem_mem j.isLt)⟩
  exact Fin.ext (hs.getElem_inj_iff.mp (congrArg Fin.val ((word_bijective r hr).1
    (show word r I.val = word r J.val from he))))

theorem shapeGraph_eq {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3)
    {s : Shape} (hb : ∀ x ∈ s, x < 2^r) :
    pairGraph s.length ((shapeEdges r s).map Prod.fst) =
      (cubeGraph r).comap (shapePoint r s) := by
  have hh (a b : Fin s.length) (hab : a.val < b.val) :
      (a.val,b.val) ∈ (shapeEdges r s).map Prod.fst ↔
        (cubeGraph r).Adj (shapePoint r s a) (shapePoint r s b) := by
    let aw : Fin (2^r) := ⟨s[a.val], hb _ (List.getElem_mem a.isLt)⟩
    let bw : Fin (2^r) := ⟨s[b.val], hb _ (List.getElem_mem b.isLt)⟩
    change _ ↔ (cubeGraph r).Adj (word r aw.val) (word r bw.val)
    rw [word_adj r hr aw bw, List.mem_map]
    constructor
    · rintro ⟨⟨⟨u,v⟩,c⟩, hu, he⟩
      change (u,v) = (a.val,b.val) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have h := mem_shapeEdges.mp hu
      refine ⟨⟨c,h.2.2.1⟩, ?_⟩
      simpa [getElem!_pos s a.val a.isLt, getElem!_pos s b.val b.isLt, aw, bw] using h.2.2.2
    · rintro ⟨i, hi⟩
      refine ⟨((a.val,b.val),i.val), mem_shapeEdges.mpr ⟨hab,b.isLt,i.isLt,?_⟩,rfl⟩
      simpa [getElem!_pos s a.val a.isLt, getElem!_pos s b.val b.isLt, aw, bw] using hi
  ext a b
  change (pairGraph s.length ((shapeEdges r s).map Prod.fst)).Adj a b ↔
    (cubeGraph r).Adj (shapePoint r s a) (shapePoint r s b)
  rw [pairGraph_adj_iff]
  rcases lt_trichotomy a.val b.val with h | h | h
  · have hno : (b.val,a.val) ∉ (shapeEdges r s).map Prod.fst := by
      rintro hm
      obtain ⟨⟨⟨u,v⟩,c⟩, hm, he⟩ := List.mem_map.mp hm
      change (u,v) = (b.val,a.val) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact h.not_gt (mem_shapeEdges.mp hm).1
    rw [hh a b h, or_iff_left hno]
    exact and_iff_right (Fin.val_ne_iff.mp h.ne)
  · obtain rfl := Fin.ext h
    simp
  · have hno : (a.val,b.val) ∉ (shapeEdges r s).map Prod.fst := by
      rintro hm
      obtain ⟨⟨⟨u,v⟩,c⟩, hm, he⟩ := List.mem_map.mp hm
      change (u,v) = (a.val,b.val) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact h.not_gt (mem_shapeEdges.mp hm).1
    rw [adj_comm, hh b a h, or_iff_right hno]
    exact and_iff_right (Fin.val_ne_iff.mp h.ne.symm)
end A355997.Local

namespace A355997.Local

def shapeCandidates (r : ℕ) : List Shape :=
  (List.range (2 ^ r)).sublists'

def validShape (r : ℕ) (s : Shape) : Bool :=
  2 ≤ s.length && s.length ≤ r + 4 &&
    connected s.length ((shapeEdges r s).map Prod.fst)

def shapeCertificate (r : ℕ) : Bool :=
  (shapeCandidates r).all (fun s =>
    !validShape r s ||
      (shapes r).any (fun p => (List.range (2^r)).any (fun z => xorShift s z == p.shape))) &&
  (shapes r).all (fun p =>
    validShape r p.shape &&
      (shapeCandidates r).contains p.shape &&
      (p.stabilizer == ((List.range (2^r)).filter (fun z => xorShift p.shape z == p.shape)).length)) &&
  (shapes r).all (fun p => (shapes r).all (fun q =>
    !(List.range (2^r)).any (fun z => xorShift p.shape z == q.shape) || p.shape == q.shape))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem shapeCertificate_holds (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ 3) :
    shapeCertificate r = true := by
  interval_cases r <;> decide +kernel

theorem shape_has_representative {r : ℕ} (h₁ : 1 ≤ r) (h₂ : r ≤ 3)
    {s : Shape} (hs : s.Sublist (List.range (2^r))) (hv : validShape r s = true) :
    ∃ p ∈ shapes r, ∃ z : ℕ, z < 2^r ∧ xorShift s z = p.shape := by
  have ht := shapeCertificate_holds r h₁ h₂
  simp only [shapeCertificate, Bool.and_eq_true, List.all_eq_true] at ht
  have h := ht.1.1 s (List.mem_sublists'.mpr hs)
  simpa [hv] using h

theorem shape_representative_unique {r : ℕ} (h₁ : 1 ≤ r) (h₂ : r ≤ 3)
    {p q : Piece} (hp : p ∈ shapes r) (hq : q ∈ shapes r) {z : ℕ}
    (hz : z < 2^r) (he : xorShift p.shape z = q.shape) : p.shape = q.shape := by
  have ht := shapeCertificate_holds r h₁ h₂
  simp only [shapeCertificate, Bool.and_eq_true, List.all_eq_true] at ht
  have h := ht.2 p hp q hq
  have hq' : (List.range (2 ^ r)).any (fun z => xorShift p.shape z == q.shape) =
      true := List.any_eq_true.mpr ⟨z, List.mem_range.mpr hz, beq_iff_eq.mpr he⟩
  simpa [hq'] using h
end A355997.Local
end
section
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {A : Type} [Fintype A] {r : ℕ}

def AnchoredCore.coordinatesEmbedding (C : AnchoredCore A r)
    (b : C.graph.ConnectedComponent) : b ↪ (Fin r → Fin 2) where
  toFun v := C.coordinate v.val
  inj' := fun u v h =>
    Subtype.ext (C.injective u.val v.val (b.reachable_of_mem_supp u.property v.property) h)

noncomputable def AnchoredCore.encodedCells (C : AnchoredCore A r)
    (hr : 1 ≤ r ∧ r ≤ 3) (b : C.graph.ConnectedComponent) : List ℕ := by
  classical
  exact (List.range (2^r)).filter
    (fun k => decide (∃ v : b, ((Local.wordEquiv r hr).symm (C.coordinate v.val)).val = k))

theorem AnchoredCore.mem_encodedCells (C : AnchoredCore A r)
    (hr : 1 ≤ r ∧ r ≤ 3) (b : C.graph.ConnectedComponent) (k : ℕ) :
    k ∈ C.encodedCells hr b ↔
      ∃ v : b, ((Local.wordEquiv r hr).symm (C.coordinate v.val)).val = k := by
  classical
  unfold AnchoredCore.encodedCells
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun ⟨v,hv⟩ => ⟨List.mem_range.mpr (hv ▸
    ((Local.wordEquiv r hr).symm (C.coordinate v.val)).isLt),v,hv⟩⟩

theorem AnchoredCore.encodedCells_sublist (C : AnchoredCore A r)
    (hr : 1 ≤ r ∧ r ≤ 3) (b : C.graph.ConnectedComponent) :
    (C.encodedCells hr b).Sublist (List.range (2^r)) := by
  exact List.filter_sublist

theorem AnchoredCore.encodedCells_length (C : AnchoredCore A r)
    (hr : 1 ≤ r ∧ r ≤ 3) (b : C.graph.ConnectedComponent) :
    (C.encodedCells hr b).length = Nat.card b := by
  classical
  let : Fintype b := Fintype.ofFinite _
  let e := (C.coordinatesEmbedding b).trans
    ((Local.wordEquiv r hr).symm.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩)
  have hm : (C.encodedCells hr b).toFinset = Finset.univ.map e := by
    ext k
    rw [List.mem_toFinset,C.mem_encodedCells hr b,Finset.mem_map]
    exact ⟨fun ⟨v,h⟩ => ⟨v, Finset.mem_univ _,h⟩, fun ⟨v,_,h⟩ => ⟨v,h⟩⟩
  rw [← List.toFinset_card_of_nodup ((C.encodedCells_sublist hr b).nodup List.nodup_range),
    hm, Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]

theorem core_component_card_le {A : Type} [Finite A] {F : SimpleGraph A}
    (hF : F.IsAcyclic) (c : F.ConnectedComponent) :
    Nat.card c ≤ Nat.card F.edgeSet + 1 := by
  have ht := (isTree_iff_connected_and_card.mp (hF.isTree_connectedComponent c)).2
  rw [← ht]
  apply Nat.add_le_add_right
  exact Nat.card_le_card_of_injective (fun e : c.toSimpleGraph.edgeSet =>
    componentEdgesEquiv F ⟨c,e⟩) (fun a b h => by simpa using (componentEdgesEquiv F).injective h)

theorem AnchoredCore.shape_valid (C : AnchoredCore A r)
    (hr : 1 ≤ r ∧ r ≤ 3) (b : C.graph.ConnectedComponent)
    (hn : 2 ≤ Nat.card b) (hm : Nat.card C.graph.edgeSet = r + 3) :
    Local.validShape r (C.encodedCells hr b) = true := by
  classical
  let : Fintype b := Fintype.ofFinite _
  let s := C.encodedCells hr b
  let e := (C.coordinatesEmbedding b).trans
    ((Local.wordEquiv r hr).symm.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩)
  have hs : s.Sublist (List.range (2^r)) := C.encodedCells_sublist hr b
  have hb (x : ℕ) (hx : x ∈ s) : x < 2^r := List.mem_range.mp (hs.subset hx)
  have hnd : s.Nodup := hs.nodup List.nodup_range
  have he : ∀ v : b, e v ∈ s := fun v =>
    (C.mem_encodedCells hr b _).mpr ⟨v,rfl⟩
  let vmap (v : b) : Fin s.length := ⟨s.idxOf (e v), List.idxOf_lt_length_iff.mpr (he v)⟩
  have hv (v : b) : s[(vmap v).val] = e v := List.getElem_idxOf _
  have hvpoint (v : b) : Local.shapePoint r s (vmap v) = C.coordinate v.val := by
    unfold Local.shapePoint
    rw [hv v]
    exact (Local.wordEquiv r hr).apply_symm_apply _
  have hsurj : Function.Surjective vmap := by
    intro j
    have hj : s[j.val] ∈ s := List.getElem_mem j.isLt
    obtain ⟨v,hv'⟩ := (C.mem_encodedCells hr b _).mp hj
    exact ⟨v, Fin.ext (hnd.getElem_inj_iff.mp ((hv v).trans hv'))⟩
  have hconn : ((cubeGraph r).comap (Local.shapePoint r s)).Connected := by
    let hom : b.toSimpleGraph →g ((cubeGraph r).comap (Local.shapePoint r s)) :=
      { toFun := vmap
        map_rel' := by
          intro u v huv
          change (cubeGraph r).Adj (Local.shapePoint r s (vmap u)) (Local.shapePoint r s (vmap v))
          rw [hvpoint, hvpoint]
          exact C.adjacent huv }
    have hS (j : Fin s.length) : ∃ v : b, hom v = j := by
      obtain ⟨v,h⟩ := hsurj j
      exact ⟨v,h⟩
    exact b.connected_toSimpleGraph.map hom hS
  have hl := C.encodedCells_length hr b
  have hmax := core_component_card_le C.forest b
  rw [hm] at hmax
  have hwell (e' : Local.Edge) (he' : e' ∈ (Local.shapeEdges r s).map Prod.fst) :
      e'.1 < s.length ∧ e'.2 < s.length := by
    obtain ⟨⟨⟨a,b⟩,i⟩,h, rfl⟩ := List.mem_map.mp he'
    have hm := Local.mem_shapeEdges.mp h
    exact ⟨hm.1.trans hm.2.1,hm.2.1⟩
  simp only [Local.validShape, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, by omega⟩,(Local.connected_iff _ _ hwell).mpr
    (Local.shapeGraph_eq hr hb ▸ hconn)⟩

theorem AnchoredCore.shape_representative (C : AnchoredCore A r)
    (hr : 1 ≤ r ∧ r ≤ 3) (b : C.graph.ConnectedComponent)
    (hn : 2 ≤ Nat.card b) (hm : Nat.card C.graph.edgeSet = r + 3) :
    ∃ p ∈ Local.shapes r, ∃ z, z < 2^r ∧ Local.xorShift (C.encodedCells hr b) z = p.shape :=
  Local.shape_has_representative hr.1 hr.2 (C.encodedCells_sublist hr b) (C.shape_valid hr b hn hm)
end
end A355997
end
section
namespace A355997

open SimpleGraph
section

variable {A B : Type} {V : B → Type} {r : ℕ}
variable (C : AnchoredCore A r) (p : ∀ b, V b ↪ (Fin r → ZMod 2))
variable [Fintype A] [∀ b, Fintype (V b)]

abbrev BlockCharts :=
  Σ e : B ≃ C.graph.ConnectedComponent,
    ∀ b : B,
      ShiftedCharts (C.coordinatesEmbedding (e b)) (imageOfEmbedding (p b))

theorem cube_add_pair (a b c d : Fin 2) :
    ((a : ZMod 2) + b = (c : ZMod 2) + d) ↔
      ((b : ZMod 2) = (d : ZMod 2) + (a + c)) := by
  revert a b c d
  decide +kernel

noncomputable def profileChartBlocks (e : ProfileChart p C) (h : ∀ b, Nonempty (V b)) :
    B ≃ C.graph.ConnectedComponent := by
  let f (b : B) := C.graph.connectedComponentMk (e.val ⟨b,Classical.choice (h b)⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro b c he
    exact (e.property.1 _ _).mp (ConnectedComponent.exact he)
  · refine ConnectedComponent.ind ?_
    intro a
    obtain ⟨⟨b,u⟩,rfl⟩ := e.val.surjective a
    exact ⟨b,ConnectedComponent.sound ((e.property.1 _ _).mpr rfl)⟩

omit [Fintype A] [∀ b, Fintype (V b)] in
theorem profileChartBlocks_mk (e : ProfileChart p C) (h : ∀ b, Nonempty (V b))
    (b : B) (u : V b) :
    profileChartBlocks C p e h b = C.graph.connectedComponentMk (e.val ⟨b,u⟩) :=
  ConnectedComponent.sound ((e.property.1 _ _).mpr rfl)

noncomputable def chartImageEquiv (b : B) : V b ≃ ↑(imageOfEmbedding (p b)) :=
  Equiv.ofBijective (fun v => ⟨p b v,(mem_imageOfEmbedding (p b)).mpr ⟨v,rfl⟩⟩)
    ⟨fun v w h => (p b).injective (congrArg Subtype.val h), fun x => by
        obtain ⟨v,hv⟩ := (mem_imageOfEmbedding (p b)).mp x.property
        exact ⟨v,Subtype.ext hv⟩⟩

noncomputable def chartComponentEquivFor (e : ProfileChart p C) (h : ∀ b, Nonempty (V b))
    (b : B) : V b ≃ ↑(profileChartBlocks C p e h b) := by
  let q := profileChartBlocks C p e h
  let f (v : V b) : ↑(q b) := ⟨e.val ⟨b,v⟩,(profileChartBlocks_mk C p e h b v).symm⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro v w he
    have hh := e.val.injective (congrArg Subtype.val he)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  · rintro ⟨a,ha⟩
    obtain ⟨⟨c,v⟩,rfl⟩ := e.val.surjective a
    have hh := (profileChartBlocks_mk C p e h c v).trans ha
    have hcb : c = b := q.injective hh
    subst c
    exact ⟨v,rfl⟩

noncomputable def profileChartToBlockCharts (e : ProfileChart p C) (h : ∀ b, Nonempty (V b)) :
    BlockCharts C p := by
  let q := profileChartBlocks C p e h
  refine ⟨q,?_⟩
  intro b
  let u := Classical.choice (h b)
  let equivImage := chartImageEquiv p b
  let toComponent := chartComponentEquivFor C p e h b
  refine ⟨⟨equivImage.symm.trans toComponent,fun i => (show ZMod 2 from C.coordinate (e.val ⟨b,u⟩) i) + p b u i⟩,?_⟩
  intro x
  obtain ⟨v,rfl⟩ := equivImage.surjective x
  funext i
  have h' := (cube_add_pair _ _ _ _).mp (congrFun (e.property.2 b u v) i)
  change C.coordinate (e.val ⟨b,equivImage.symm (equivImage v)⟩) i =
    p b v i + ((show ZMod 2 from C.coordinate (e.val ⟨b,u⟩) i) + p b u i)
  rwa [equivImage.symm_apply_apply]

def blockChartLabel (x : BlockCharts C p) (u : Σ b, V b) : A :=
  ((x.2 u.1).val.1 ⟨p u.1 u.2,(mem_imageOfEmbedding (p u.1)).mpr ⟨u.2,rfl⟩⟩).val

omit [Fintype A] in
theorem blockChartLabel_component (x : BlockCharts C p) (u : Σ b, V b) :
    C.graph.connectedComponentMk (blockChartLabel C p x u) = x.1 u.1 :=
  ((x.2 u.1).val.1 ⟨p u.1 u.2,(mem_imageOfEmbedding (p u.1)).mpr ⟨u.2,rfl⟩⟩).property

omit [Fintype A] in
theorem blockChartLabel_bijective (x : BlockCharts C p) :
    Function.Bijective (blockChartLabel C p x) := by
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ h
    have hh := congrArg C.graph.connectedComponentMk h
    rw [blockChartLabel_component,blockChartLabel_component] at hh
    have hab := x.1.injective hh
    change a = b at hab
    subst b
    apply congrArg (Sigma.mk a)
    apply (p a).injective
    exact congrArg Subtype.val ((x.2 a).val.1.injective (Subtype.ext h))
  · intro v
    obtain ⟨b,hb⟩ := x.1.surjective (C.graph.connectedComponentMk v)
    obtain ⟨u,hu⟩ := (x.2 b).val.1.surjective ⟨v,hb.symm⟩
    obtain ⟨w,hw⟩ := (mem_imageOfEmbedding (p b)).mp u.property
    refine ⟨⟨b,w⟩,?_⟩
    have h : (⟨p b w,(mem_imageOfEmbedding (p b)).mpr ⟨w,rfl⟩⟩ :
        imageOfEmbedding (p b)) = u := Subtype.ext hw
    exact congrArg (fun u => ((x.2 b).val.1 u).val) h |>.trans (congrArg Subtype.val hu)

theorem cube_add_cancel_twice (u v z : Fin 2) :
    ((u : ZMod 2) + z) + ((v : ZMod 2) + z) = (u : ZMod 2) + v := by
  revert u v z
  decide +kernel

noncomputable def blockChartsToProfileChart (x : BlockCharts C p) : ProfileChart p C := by
  refine ⟨Equiv.ofBijective (blockChartLabel C p x) (blockChartLabel_bijective C p x),?_,?_⟩
  · intro u v
    change C.graph.Reachable (blockChartLabel C p x u) (blockChartLabel C p x v) ↔ _
    rw [← ConnectedComponent.eq, blockChartLabel_component, blockChartLabel_component]
    exact x.1.injective.eq_iff
  · intro b u v
    funext i
    have hu := congrFun ((x.2 b).property ⟨p b u,(mem_imageOfEmbedding (p b)).mpr ⟨u,rfl⟩⟩) i
    have hv := congrFun ((x.2 b).property ⟨p b v,(mem_imageOfEmbedding (p b)).mpr ⟨v,rfl⟩⟩) i
    change (show ZMod 2 from C.coordinate (blockChartLabel C p x ⟨b,u⟩) i) = (show ZMod 2 from p b u i) + (show ZMod 2 from (x.2 b).val.2 i) at hu
    change (show ZMod 2 from C.coordinate (blockChartLabel C p x ⟨b,v⟩) i) = (show ZMod 2 from p b v i) + (show ZMod 2 from (x.2 b).val.2 i) at hv
    change (show ZMod 2 from C.coordinate (blockChartLabel C p x ⟨b,u⟩) i) +
      (show ZMod 2 from C.coordinate (blockChartLabel C p x ⟨b,v⟩) i) = (show ZMod 2 from p b u i) + (show ZMod 2 from p b v i)
    rw [hu,hv]
    exact cube_add_cancel_twice (p b u i) (p b v i) ((x.2 b).val.2 i)

omit [Fintype A] in
theorem blockProfileChart_label (e : ProfileChart p C) (h : ∀ b, Nonempty (V b)) :
    blockChartsToProfileChart C p (profileChartToBlockCharts C p e h) = e := by
  apply Subtype.ext
  ext ⟨b,v⟩
  change blockChartLabel C p (profileChartToBlockCharts C p e h) ⟨b,v⟩ = _
  change e.val ⟨b,(chartImageEquiv p b).symm (chartImageEquiv p b v)⟩ = _
  rw [Equiv.symm_apply_apply]

theorem blockCharts_ext {x y : BlockCharts C p} (he : x.1 = y.1)
    (hz : ∀ b, (x.2 b).val.2 = (y.2 b).val.2) : x = y := by
  rcases x with ⟨e,xx⟩
  rcases y with ⟨e',yy⟩
  change e = e' at he
  subst e'
  apply congrArg (Sigma.mk e)
  funext b
  let : Fintype (e b) := Fintype.ofFinite _
  apply (equivChartTranslations (C.coordinatesEmbedding (e b)) (imageOfEmbedding (p b))).injective
  exact Subtype.ext (hz b)

theorem assignChartTranslation_unique (x : BlockCharts C p) (h : ∀ b, Nonempty (V b)) :
    profileChartToBlockCharts C p (blockChartsToProfileChart C p x) h = x := by
  apply blockCharts_ext C p
  · apply Equiv.ext
    intro b
    exact blockChartLabel_component C p x ⟨b,Classical.choice (h b)⟩
  intro b
  funext i
  let v := Classical.choice (h b)
  have he := congrFun ((x.2 b).property ⟨p b v,(mem_imageOfEmbedding (p b)).mpr ⟨v,rfl⟩⟩) i
  change (show ZMod 2 from C.coordinate (blockChartLabel C p x ⟨b,v⟩) i) + (show ZMod 2 from p b v i) = (x.2 b).val.2 i
  change (show ZMod 2 from C.coordinate (blockChartLabel C p x ⟨b,v⟩) i) = (show ZMod 2 from p b v i) + (show ZMod 2 from (x.2 b).val.2 i) at he
  rw [he]
  have hc (u z : Fin 2) : ((u : ZMod 2) + z) + u = z := by
    revert u z
    decide +kernel
  exact hc _ _

noncomputable def profileChartEquivBlockCharts (h : ∀ b, Nonempty (V b)) :
    ProfileChart p C ≃ BlockCharts C p where
  toFun x := profileChartToBlockCharts C p x h
  invFun := blockChartsToProfileChart C p
  left_inv x := blockProfileChart_label C p x h
  right_inv x := assignChartTranslation_unique C p x h
end
end A355997
end
section
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
open scoped BigOperators
section

variable {A : Type} {r : ℕ} (C : AnchoredCore A r)

def edgeShift : Sym2 A → (Fin r → Fin 2) :=
  Sym2.lift ⟨relativeBits C.coordinate,
    fun u v => by
      funext i
      exact add_comm (C.coordinate u i : ZMod 2) (C.coordinate v i : ZMod 2)⟩

@[simp]
theorem edgeShift_mk (u v : A) : edgeShift C s(u,v) = relativeBits C.coordinate u v := rfl

abbrev LinkKey := Sym2 C.graph.ConnectedComponent × (Fin r → Fin 2)

def classifyEdge (e : Sym2 A) : LinkKey C :=
  (Sym2.map C.graph.connectedComponentMk e, edgeShift C e)

def matchedEdges (e : LinkKey C) : Set (Sym2 A) := {a | classifyEdge C a = e}

abbrev NontrivialMark := {e : LinkKey C // ¬ e.1.IsDiag ∧ 2 ≤ Nat.card (matchedEdges C e)}

def coreMarks (e : NontrivialMark C) : Set (Sym2 A) := matchedEdges C e.val

def coreMarkLink (e : NontrivialMark C) : Sym2 C.graph.ConnectedComponent := e.val.1

theorem coreMarks_disjoint {e e' : NontrivialMark C} (h : e ≠ e') :
    Disjoint (coreMarks C e) (coreMarks C e') := by
  rw [Set.disjoint_left]
  intro a ha hb
  exact h (Subtype.ext (ha.symm.trans hb))

theorem coreMark_projection (e : NontrivialMark C) (a : coreMarks C e) :
    Sym2.map C.graph.connectedComponentMk a.val = coreMarkLink C e :=
  congrArg Prod.fst a.property

noncomputable def graphWithMarks (s : Finset (NontrivialMark C)) : SimpleGraph A :=
  fromEdgeSet {e | (Sym2.map C.graph.connectedComponentMk e).IsDiag ∧
    e ∈ (cubeGraph r |>.comap C.coordinate).edgeSet ∨ ∃ j ∈ s, e ∈ coreMarks C j}

theorem graphWithMarks_adj (s : Finset (NontrivialMark C)) (u v : A) :
    (graphWithMarks C s).Adj u v ↔
      (C.graph.Reachable u v ∧ (cubeGraph r).Adj (C.coordinate u) (C.coordinate v)) ∨
        ∃ j ∈ s, s(u,v) ∈ coreMarks C j := by
  rw [graphWithMarks, fromEdgeSet_adj]
  simp only [Set.mem_ofPred_eq, Sym2.map_mk, Sym2.mk_isDiag_iff,
    ConnectedComponent.eq, mem_edgeSet, comap_adj]
  refine and_iff_left_of_imp ?_
  rintro (⟨_, hv⟩ | ⟨j, _, he⟩)
  · exact fun h => (cubeGraph r).irrefl (h ▸ hv)
  · intro h
    subst v
    apply j.property.1
    change (coreMarkLink C j).IsDiag
    rw [← coreMark_projection C j ⟨s(u,u),he⟩]
    exact Sym2.mk_isDiag_iff.mpr rfl

theorem classifyEdge_swap {a b u v : A} :
    classifyEdge C s(a,b) = classifyEdge C s(u,v) ↔
      (C.graph.Reachable a u ∧ C.graph.Reachable b v ∨
        C.graph.Reachable a v ∧ C.graph.Reachable b u) ∧
        relativeBits C.coordinate a b = relativeBits C.coordinate u v := by
  simp [classifyEdge, Prod.ext_iff, ConnectedComponent.eq]

variable {d : ℕ} {axes : Fin r ↪ Fin d} {T : SimpleGraph A}
variable {c : T.edgeSet → Fin d} {f : A → Fin d → Fin 2}

theorem all_matches_of_crossing
    (h : ColorLayout C.graph T axes c) (hle : C.graph ≤ T)
    (hT : T.Connected) (hsub : T ≤ (cubeGraph d).comap f)
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v), h⟩ = i)
    (hg : ∀ u v, C.graph.Adj u v → ∀ i, (f u (axes i) = f v (axes i) ↔
      C.coordinate u i = C.coordinate v i))
    {a b u v : A} (hab : T.Adj a b) (hn : ¬ C.graph.Reachable a b)
    (he : s(C.graph.connectedComponentMk a, C.graph.connectedComponentMk b) =
      s(C.graph.connectedComponentMk u, C.graph.connectedComponentMk v)) :
    (cubeGraph d).Adj (f u) (f v) ↔ classifyEdge C s(a,b) = classifyEdge C s(u,v) := by
  have hmatch : ∀ {a b u v : A}, C.graph.Reachable a u → C.graph.Reachable b v →
    T.Adj a b → ¬ C.graph.Reachable a b →
      ((cubeGraph d).Adj (f u) (f v) ↔
        classifyEdge C s(a,b) = classifyEdge C s(u,v)) := by
    intro a b u v ha hb hab hn
    rw [cross_adjacency_matches h hle hT hsub hf hg hab ha hb hn,
      classifyEdge_swap, and_iff_right (Or.inl ⟨ha,hb⟩)]
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact hmatch (ConnectedComponent.exact ha) (ConnectedComponent.exact hb) hab hn
  · rw [Sym2.eq_swap (a := a) (b := b)]
    exact hmatch (ConnectedComponent.exact hb) (ConnectedComponent.exact ha) hab.symm
      (fun h => hn h.symm)

theorem keepMultipleLinks_eq_graphWithMarks [Fintype A] [Fintype (NontrivialMark C)]
    (h : ColorLayout C.graph T axes c) (hle : C.graph ≤ T)
    (hT : T.Connected) (hsub : T ≤ (cubeGraph d).comap f)
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v), h⟩ = i)
    (hg : ∀ u v, C.graph.Adj u v → ∀ i, (f u (axes i) = f v (axes i) ↔
      C.coordinate u i = C.coordinate v i))
    (x : TreeExtensions C.graph) (hx : x.val = T) :
    keepMultipleLinks C.graph.connectedComponentMk ((cubeGraph d).comap f) =
      graphWithMarks C (availableMarks C.graph (coreMarks C) x) := by
  classical
  ext u v
  rw [graphWithMarks_adj]
  have hkeep := layout_keepAxes_eq h hle hf
  have hl := layout_singleton_crossing h hf
  have hen (j : NontrivialMark C) (hj : j ∈ availableMarks C.graph (coreMarks C) x) :
      ∃ a b, T.Adj a b ∧ classifyEdge C s(a,b) = j.val := by
    obtain ⟨_, e, he, ht⟩ := Finset.mem_filter.mp hj
    rw [hx] at ht
    revert he ht
    exact Sym2.inductionOn e (fun a b he ht => ⟨a,b,ht,he⟩)
  have hcross {a b u v : A} (hab : T.Adj a b) (hn : ¬ C.graph.Reachable a b)
      (he : (classifyEdge C s(a,b)).1 = (classifyEdge C s(u,v)).1) :
      (cubeGraph d).Adj (f u) (f v) ↔ classifyEdge C s(a,b) = classifyEdge C s(u,v) :=
    all_matches_of_crossing C h hle hT hsub hf hg hab hn he
  change ((cubeGraph d).Adj (f u) (f v) ∧
    (C.graph.connectedComponentMk u = C.graph.connectedComponentMk v ∨
      ∃ a b, (cubeGraph d).Adj (f a) (f b) ∧
        s(C.graph.connectedComponentMk a, C.graph.connectedComponentMk b) =
          s(C.graph.connectedComponentMk u, C.graph.connectedComponentMk v) ∧
        s(a,b) ≠ s(u,v))) ↔ _
  by_cases huv : C.graph.Reachable u v
  · rw [within_adjacency_matches h hle hT hf hg huv]
    constructor
    · exact fun hp => Or.inl ⟨huv,hp.1⟩
    · rintro (⟨_, hp⟩ | ⟨j,hj,hmem⟩)
      · exact ⟨hp, Or.inl (ConnectedComponent.sound huv)⟩
      · exfalso
        apply j.property.1
        change (coreMarkLink C j).IsDiag
        rw [← coreMark_projection C j ⟨s(u,v),hmem⟩]
        exact Sym2.mk_isDiag_iff.mpr (ConnectedComponent.sound huv)
  constructor
  · rintro ⟨hUV, heq | ⟨a,b,hAB,hq,hab⟩⟩
    · exact (huv (ConnectedComponent.exact heq)).elim
    have hN : ¬ (keepAxes T f (Set.range axes)ᶜ).Reachable u v := by rwa [hkeep]
    obtain ⟨i,j,hij,hi,hj⟩ := outside_edge_locality hT hl hUV hN
    rw [hkeep] at hi hj
    have hne : ¬ C.graph.Reachable i j := fun hn => huv (hi.trans (hn.trans hj.symm))
    have hIJ : (classifyEdge C s(i,j)).1 = (classifyEdge C s(u,v)).1 := by
      simp [classifyEdge, ConnectedComponent.sound hi, ConnectedComponent.sound hj]
    have hUV' := (hcross hij hne hIJ).mp hUV
    have hAB' := (hcross hij hne (hIJ.trans hq.symm)).mp hAB
    let e := classifyEdge C s(u,v)
    have hsz : 2 ≤ Nat.card (matchedEdges C e) := by
      have hm : Nontrivial (matchedEdges C e) := ⟨⟨⟨s(a,b),hAB'.symm.trans hUV'⟩,
        ⟨s(u,v),rfl⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
      let : Fintype (matchedEdges C e) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff_nontrivial.mpr hm
    let key : NontrivialMark C := ⟨e, fun hn => huv
      (ConnectedComponent.exact (Sym2.mk_isDiag_iff.mp hn)), hsz⟩
    refine Or.inr ⟨key, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(i,j), hUV', ?_⟩, rfl⟩
    exact hx.symm ▸ hij
  · rintro (⟨hFalse, _⟩ | ⟨key,hk,hu⟩)
    · exact (huv hFalse).elim
    obtain ⟨a,b,hab,hkey⟩ := hen key hk
    have ha : ¬ C.graph.Reachable a b := fun hr => key.property.1
      (congrArg Prod.fst hkey ▸ Sym2.mk_isDiag_iff.mpr (ConnectedComponent.sound hr))
    have hm : classifyEdge C s(a,b) = classifyEdge C s(u,v) := hkey.trans hu.symm
    refine ⟨(hcross hab ha (congrArg Prod.fst hm)).mpr hm, Or.inr ?_⟩
    let : Fintype (coreMarks C key) := Fintype.ofFinite _
    have hcard : 1 < Fintype.card (coreMarks C key) := by
      rw [← Nat.card_eq_fintype_card]
      exact key.property.2
    have hnontrivial := Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨t, ht⟩ := exists_ne (⟨s(u,v),hu⟩ : coreMarks C key)
    have ht' := hkey.trans t.property.symm
    rcases t with ⟨t, htmem⟩
    revert ht htmem ht'
    refine Sym2.inductionOn t (fun i j htmem ht ht' => ?_)
    refine ⟨i,j,(hcross hab ha (congrArg Prod.fst ht')).mpr ht',
      congrArg Prod.fst (ht'.symm.trans hm), fun h => ht (Subtype.ext h)⟩

theorem weight_eq_marked_components [Fintype A] [Fintype (NontrivialMark C)]
    (h : ColorLayout C.graph T axes c) (hle : C.graph ≤ T)
    (hT : T.IsTree) (hsub : T ≤ (cubeGraph d).comap f)
    (hf : ∀ u v (h : T.Adj u v) i, f u i ≠ f v i ↔ c ⟨s(u,v), h⟩ = i)
    (hg : ∀ u v, C.graph.Adj u v → ∀ i, (f u (axes i) = f v (axes i) ↔
      C.coordinate u i = C.coordinate v i))
    (x : TreeExtensions C.graph) (hx : x.val = T) :
    Nat.card (SpanningTrees ((cubeGraph d).comap f)) =
      ∏ k ∈ @Finset.univ
        (graphWithMarks C (availableMarks C.graph (coreMarks C) x)).ConnectedComponent
        (Fintype.ofFinite _),
        Nat.card (SpanningTrees k.toSimpleGraph) := by
  have hkeep := layout_keepAxes_eq h hle hf
  have hquot := quotientGraph_comap_cube hT hsub (layout_singleton_crossing h hf)
  rw [hkeep] at hquot
  have hMain := spanning_card_multiple_links
    (p := C.graph.connectedComponentMk)
    (hT.connected.mono hsub) (hquot.symm ▸ quotientGraph_isTree hT hle)
  rw [keepMultipleLinks_eq_graphWithMarks C h hle hT.connected hsub hf hg x hx] at hMain
  exact hMain

open scoped Classical in
noncomputable def markedWeight [Finite A] (s : Finset (NontrivialMark C)) : ℚ :=
  (1 : ℚ) / ∏ k ∈ @Finset.univ (graphWithMarks C s).ConnectedComponent (Fintype.ofFinite _),
    Nat.card (SpanningTrees k.toSimpleGraph)
end
end A355997


namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
open scoped BigOperators Classical
section

variable {A : Type} [Fintype A] [Nonempty A] {r d : ℕ}
variable {axes : Fin r ↪ Fin d}

abbrev OuterLabels (C : AnchoredCore A r) (x : TreeExtensions C.graph) :=
  connectingEdges C.graph x.val ≃ {i : Fin d // i ∉ Set.range axes}

instance outerLabelsFinite (C : AnchoredCore A r) (x : TreeExtensions C.graph) :
    Finite (OuterLabels (axes := axes) C x) := by
  unfold OuterLabels connectingEdges
  infer_instance

omit [Nonempty A] in
theorem completed_weight_eq_marked (x : CompletedCore A axes) (root : A) :
    (1 : ℚ) / Nat.card (SpanningTrees
        ((cubeGraph d).comap
          (normalizedCubeMap x.graph (composeCompletedCore axes x root).color root))) =
      markedWeight x.core
        (availableMarks x.core.graph (coreMarks x.core) ⟨x.graph,x.extend,x.tree⟩) := by
  let c := extendLayoutColor axes (color x.core.adjacent) x.outer
  let f := normalizedCubeMap x.graph c root
  have h := extendLayoutColor_layout x.extend axes (color x.core.adjacent) x.outer
  have hf (u v : A) (h : x.graph.Adj u v) (i : Fin d) :
      f u i ≠ f v i ↔ c ⟨s(u,v), h⟩ = i :=
    cubeMap_changes_iff x.graph x.tree c root (fun _ => 0) h i
  have hg (u v : A) (huv : x.core.graph.Adj u v) (i : Fin r) :
      f u (axes i) = f v (axes i) ↔ x.core.coordinate u i = x.core.coordinate v i := by
    apply not_iff_not.mp
    change f u (axes i) ≠ f v (axes i) ↔ x.core.coordinate u i ≠ x.core.coordinate v i
    rw [hf u v (x.extend huv)]
    change c ⟨s(u,v),x.extend huv⟩ = axes i ↔ _
    rw [show c ⟨s(u,v),x.extend huv⟩ = axes (color x.core.adjacent ⟨s(u,v),huv⟩) from
      extendLayoutColor_inner x.extend axes (color x.core.adjacent) x.outer ⟨s(u,v),huv⟩]
    exact axes.injective.eq_iff.trans ((color_eq_iff x.core.adjacent ⟨s(u,v),huv⟩ i).trans (crosses_mk x.core.coordinate i u v))
  have hw := weight_eq_marked_components x.core h x.extend x.tree
    (cubeMap_adj x.graph x.tree c root (fun _ => 0)) hf hg ⟨x.graph,x.extend,x.tree⟩ rfl
  exact congrArg (fun m : ℕ => (1 : ℚ) / m) hw

omit [Nonempty A] in
theorem card_connectingEdges (C : AnchoredCore A r) (x : TreeExtensions C.graph) :
    Nat.card (connectingEdges C.graph x.val) = Fintype.card A - 1 - Nat.card C.graph.edgeSet := by
  let e : C.graph.edgeSet ≃ {t : x.val.edgeSet // t.val ∈ C.graph.edgeSet} :=
    { toFun := fun t => ⟨⟨t.val, edgeSet_mono x.property.1 t.property⟩, t.property⟩
      invFun := fun t => ⟨t.val.val, t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Nat.card_congr (Equiv.sumCompl (fun t : x.val.edgeSet => t.val ∈ C.graph.edgeSet))
  rw [Nat.card_sum, ← Nat.card_congr e] at he
  have ht := (SimpleGraph.isTree_iff_connected_and_card.mp x.property.2).2
  rw [Nat.card_eq_fintype_card (α := A)] at ht
  change Nat.card C.graph.edgeSet + Nat.card (connectingEdges C.graph x.val) =
    Nat.card x.val.edgeSet at he
  omega

omit [Nonempty A] in
theorem card_outerLabels (C : AnchoredCore A r) (x : TreeExtensions C.graph)
    (hA : d + 4 = Fintype.card A) (hC : Nat.card C.graph.edgeSet = r + 3) (hr : r ≤ d) :
    Nat.card (OuterLabels (axes := axes) C x) = (d-r).factorial := by
  have hc := card_connectingEdges C x
  have hc' : Nat.card (connectingEdges C.graph x.val) = d - r := by omega
  let rangeEquiv : Fin r ≃ Set.range axes := Equiv.ofInjective axes axes.injective
  have hrange : Fintype.card (Set.range axes) = r := by
    rw [← Fintype.card_congr rangeEquiv, Fintype.card_fin]
  have hcomp : Fintype.card {i : Fin d // i ∉ Set.range axes} = d - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    rw [show Fintype.card {i : Fin d // i ∈ Set.range axes} = r from hrange]
  let : Fintype (connectingEdges C.graph x.val) := by
    unfold connectingEdges
    infer_instance
  let e : connectingEdges C.graph x.val ≃ {i : Fin d // i ∉ Set.range axes} :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, hc', hcomp])
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, ← Nat.card_eq_fintype_card, hc']

noncomputable def coreForestContribution (C : AnchoredCore A r) : ℚ :=
  ∑ s ∈ Finset.univ.powerset.filter (AdmissibleMarks C.graph (coreMarkLink C)),
      forestSumWeight C.graph (coreMarkLink C) (coreMarks C) s * transform (markedWeight C) s

theorem core_sum_forest (C : AnchoredCore A r) :
    (∑ x ∈ @Finset.univ (TreeExtensions C.graph) (Fintype.ofFinite _),
      markedWeight C (availableMarks C.graph (coreMarks C) x)) =
      coreForestContribution C := by
  unfold coreForestContribution
  exact sum_tree_extensions_local_forests C.graph (coreMarkLink C) (coreMarks C) C.forest
    (fun e => e.property.1) (coreMark_projection C) (fun _ _ => coreMarks_disjoint C) (markedWeight C)

theorem completed_sum_forest (C : AnchoredCore A r) (root : A)
    (hA : d + 4 = Fintype.card A) (hC : Nat.card C.graph.edgeSet = r + 3) (hr : r ≤ d) :
    (∑ x ∈ @Finset.univ (TreeExtensions C.graph) (Fintype.ofFinite _),
      ∑ o ∈ @Finset.univ (OuterLabels (axes := axes) C x) (Fintype.ofFinite _),
        (1 : ℚ) / Nat.card (SpanningTrees ((cubeGraph d).comap
          (normalizedCubeMap x.val (composeCompletedCore axes
            ⟨C,x.val,x.property.2,x.property.1,o⟩ root).color root)))) =
      ((d-r).factorial : ℚ) * coreForestContribution C := by
  rw [← core_sum_forest C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [show ∀ o : OuterLabels (axes := axes) C x, _ from fun o => completed_weight_eq_marked
    (⟨C,x.val,x.property.2,x.property.1,o⟩ : CompletedCore A axes) root]
  let v := markedWeight C (availableMarks C.graph (coreMarks C) x)
  change (∑ _o ∈ @Finset.univ (OuterLabels (axes := axes) C x) (Fintype.ofFinite _), v) =
    ((d-r).factorial : ℚ) * v
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_outerLabels C x hA hC hr, nsmul_eq_mul]
end
end A355997
end
section
namespace A355997

open SimpleGraph
section

variable {A : Type} {r : ℕ} (C : AnchoredCore A r)
variable {a b : C.graph.ConnectedComponent} {z : Fin r → Fin 2}

abbrev OrientedMatching (a b : C.graph.ConnectedComponent) (z : Fin r → Fin 2) :=
  {e : a × b // relativeBits C.coordinate e.1.val e.2.val = z}

def unorientedEdge (e : OrientedMatching C a b z) :
    matchedEdges C (s(a,b),z) :=
  ⟨s(e.val.1.val,e.val.2.val), Prod.ext
    (by
      change s(C.graph.connectedComponentMk e.val.1.val,C.graph.connectedComponentMk e.val.2.val) = _
      rw [e.val.1.property,e.val.2.property]) e.property⟩

theorem unorientedEdge_bijective (hne : a ≠ b) :
    Function.Bijective (unorientedEdge C (a := a) (b := b) (z := z)) := by
  constructor
  · intro e e' he
    have hh := Sym2.eq_iff.mp (congrArg Subtype.val he)
    rcases hh with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hv))
    · apply (hne _).elim
      exact e.val.1.property.symm.trans (hu ▸ e'.val.2.property)
  · rintro ⟨e,he⟩
    revert he
    refine Sym2.inductionOn e fun u v he => ?_
    have hpair := Sym2.eq_iff.mp (congrArg Prod.fst he)
    rcases hpair with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ⟨⟨(⟨u,hu⟩,⟨v,hv⟩),congrArg Prod.snd he⟩,rfl⟩
    · have hz : relativeBits C.coordinate v u = z := by
        rw [← edgeShift_mk C, ← Sym2.eq_swap]
        exact congrArg Prod.snd he
      exact ⟨⟨(⟨v,hv⟩,⟨u,hu⟩),hz⟩,Subtype.ext Sym2.eq_swap⟩

noncomputable def matchingOrientationEquiv (hne : a ≠ b) :
    OrientedMatching C a b z ≃ matchedEdges C (s(a,b),z) :=
  Equiv.ofBijective (unorientedEdge C) (unorientedEdge_bijective C hne)
end
end A355997
end
section
namespace A355997

open SimpleGraph
section

variable {A B : Type} {r : ℕ}
variable (C : AnchoredCore A r) (D : AnchoredCore B r) (e : A ≃ B)
end
end A355997
end
section
namespace A355997

open SimpleGraph
section

variable {A : Type} {B : Type} {V : B → Type} {r : ℕ}
variable (p : ∀ b, V b ↪ (Fin r → ZMod 2))
variable (C : AnchoredCore A r) (e : ProfileChart p C)
variable (h : ∀ b, Nonempty (V b))

noncomputable def chartShift (b : B) : Fin r → ZMod 2 :=
  fun i => let u := Classical.choice (h b)
    (show ZMod 2 from C.coordinate (e.val ⟨b,u⟩) i) + p b u i

theorem chart_coordinates (b : B) (v : V b) :
    C.coordinate (e.val ⟨b,v⟩) = p b v + chartShift p C e h b := by
  funext i
  exact (cube_add_pair _ _ _ _).mp (congrFun (e.property.2 b (Classical.choice (h b)) v) i)

theorem chart_crossShift (a b : B) (u : V a) (v : V b) :
    relativeBits C.coordinate (e.val ⟨a,u⟩) (e.val ⟨b,v⟩) =
      p a u + p b v + (chartShift p C e h a + chartShift p C e h b) := by
  change C.coordinate (e.val ⟨a,u⟩) + C.coordinate (e.val ⟨b,v⟩) = _
  rw [chart_coordinates p C e h a,chart_coordinates p C e h b]
  abel

noncomputable def chartMatchingEquiv (a b : B) (z : Fin r → ZMod 2) :
    {x : V a × V b // p a x.1 + p b x.2 = z} ≃
      OrientedMatching C (profileChartBlocks C p e h a) (profileChartBlocks C p e h b)
        (z + (chartShift p C e h a + chartShift p C e h b)) :=
  ((chartComponentEquivFor C p e h a).prodCongr (chartComponentEquivFor C p e h b)).subtypeEquiv
    (fun x => by
      change _ ↔ relativeBits C.coordinate (e.val ⟨a,x.1⟩) (e.val ⟨b,x.2⟩) = _
      rw [chart_crossShift p C e h a b]
      exact ⟨fun he => congrArg
        (fun w : Fin r → ZMod 2 => w + (chartShift p C e h a + chartShift p C e h b)) he,
        fun he => add_right_cancel he⟩)
section

variable [LinearOrder B]

abbrev CoordinateMatchSet (a b : B) (z : Fin r → ZMod 2) :=
  {x : V a × V b // p a x.1 + p b x.2 = z}

abbrev CoordinateMark :=
  {m : B × B × (Fin r → ZMod 2) // m.1 < m.2.1 ∧
    2 ≤ Nat.card (CoordinateMatchSet p m.1 m.2.1 m.2.2)}

noncomputable def chartCoordinateMark (m : CoordinateMark p) : NontrivialMark C := by
  let q := profileChartBlocks C p e h
  let a := m.val.1
  let b := m.val.2.1
  let z := m.val.2.2
  have hne : q a ≠ q b := q.injective.ne m.property.1.ne
  refine ⟨(s(q a,q b),z + (chartShift p C e h a + chartShift p C e h b)), ?_,?_⟩
  · exact fun hn => hne (Sym2.mk_isDiag_iff.mp hn)
  · have l := Nat.card_congr (chartMatchingEquiv p C e h a b z)
    have k := Nat.card_congr (matchingOrientationEquiv C
      (z := (show Fin r → Fin 2 from z + (chartShift p C e h a + chartShift p C e h b))) hne)
    exact m.property.2.trans (l.trans k).le

theorem chartCoordinateMark_injective :
    Function.Injective (chartCoordinateMark p C e h) := by
  let q := profileChartBlocks C p e h
  rintro ⟨⟨a,b,z⟩,ha⟩ ⟨⟨a',b',z'⟩,ha'⟩ he
  have he' := congrArg Subtype.val he
  have hpair : s(q a,q b) = s(q a',q b') := congrArg Prod.fst he'
  rcases Sym2.eq_iff.mp hpair with ⟨ha1,hb1⟩ | ⟨ha1,hb1⟩
  · have hea := q.injective ha1
    have heb := q.injective hb1
    subst a'
    subst b'
    have hz : z + (chartShift p C e h a + chartShift p C e h b) =
        z' + (chartShift p C e h a + chartShift p C e h b) := congrArg Prod.snd he'
    exact Subtype.ext (congrArg (fun z => (a,b,z)) (add_right_cancel hz))
  · have hea := q.injective ha1
    have heb := q.injective hb1
    subst a'
    subst b'
    exact (ha.1.not_gt ha'.1).elim

theorem chartCoordinateMark_surjective :
    Function.Surjective (chartCoordinateMark p C e h) := by
  let q := profileChartBlocks C p e h
  rintro ⟨⟨pair,z⟩,hm⟩
  revert hm
  refine Sym2.inductionOn pair fun a b hm => ?_
  obtain ⟨a',rfl⟩ := q.surjective a
  obtain ⟨b',rfl⟩ := q.surjective b
  have hn : q a' ≠ q b' := fun he => hm.1 (Sym2.mk_isDiag_iff.mpr he)
  have go {a b : B} (hab : a < b)
      (hm : ¬ (s(q a,q b) : Sym2 C.graph.ConnectedComponent).IsDiag ∧
        2 ≤ Nat.card (matchedEdges C (s(q a,q b),z))) :
      ∃ m : CoordinateMark p, (chartCoordinateMark p C e h m).val = (s(q a,q b),z) := by
    let d := chartShift p C e h a + chartShift p C e h b
    let z' : Fin r → ZMod 2 := z
    let w := z'-d
    have hw : w+d = z' := sub_add_cancel z' d
    have hcard : 2 ≤ Nat.card (CoordinateMatchSet p a b w) := by
      rw [Nat.card_congr (chartMatchingEquiv p C e h a b w)]
      rw [show w + (chartShift p C e h a + chartShift p C e h b) = z' from hw]
      rw [Nat.card_congr (matchingOrientationEquiv C (q.injective.ne hab.ne))]
      exact hm.2
    exact ⟨⟨(a,b,w),hab,hcard⟩,Prod.ext rfl hw⟩
  rcases lt_or_gt_of_ne (fun he => hn (congrArg q he)) with hlt | hlt
  · obtain ⟨m,hv⟩ := go hlt hm
    exact ⟨m,Subtype.ext hv⟩
  · have hm' : ¬ (s(q b',q a') : Sym2 C.graph.ConnectedComponent).IsDiag ∧
        2 ≤ Nat.card (matchedEdges C (s(q b',q a'),z)) := Sym2.eq_swap ▸ hm
    obtain ⟨m,hv⟩ := go hlt hm'
    refine ⟨m,Subtype.ext (hv.trans ?_)⟩
    exact Prod.ext Sym2.eq_swap rfl

noncomputable def coordinateMarkEquiv :
    CoordinateMark p ≃ NontrivialMark C :=
  Equiv.ofBijective (chartCoordinateMark p C e h)
    ⟨chartCoordinateMark_injective p C e h,chartCoordinateMark_surjective p C e h⟩
end
end
section

variable {A A' B : Type} {V : B → Type} {r : ℕ}
variable (p : ∀ b, V b ↪ (Fin r → Fin 2))
variable (C : AnchoredCore A r) (D : AnchoredCore A' r)
variable (e : ProfileChart p C) (e' : ProfileChart p D)
end
end A355997
end
section
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {r : ℕ}

theorem cubeAdj_translate (x y z : Fin r → ZMod 2) :
    (cubeGraph r).Adj (x+z) (y+z) ↔ (cubeGraph r).Adj x y := by
  have he (i : Fin r) :
      (show ZMod 2 from (x+z) i) = (show ZMod 2 from (y+z) i) ↔ x i = y i :=
    ⟨add_right_cancel,fun h => congrArg (fun a : ZMod 2 => a + z i) h⟩
  exact ⟨fun ⟨i,hi,hij⟩ => ⟨i,(not_congr (he i)).mp hi,fun j h => (he j).mp (hij j h)⟩,
    fun ⟨i,hi,hij⟩ => ⟨i,(not_congr (he i)).mpr hi,fun j h => (he j).mpr (hij j h)⟩⟩

variable {A B : Type} {V : B → Type}
variable (p : ∀ b, V b ↪ (Fin r → ZMod 2))
variable (C : AnchoredCore A r) (e : ProfileChart p C)
variable (h : ∀ b, Nonempty (V b))

include h in
theorem withinChart_cubeAdj (b : B) (u v : V b) :
    (cubeGraph r).Adj (C.coordinate (e.val ⟨b,u⟩)) (C.coordinate (e.val ⟨b,v⟩)) ↔
      (cubeGraph r).Adj (p b u) (p b v) := by
  rw [chart_coordinates p C e h b,chart_coordinates p C e h b]
  exact cubeAdj_translate (p b u) (p b v) (chartShift p C e h b)

variable [LinearOrder B]

theorem chartCoordinateMark_matching (m : CoordinateMark p) (u : V m.val.1)
    (v : V m.val.2.1) :
    s(e.val ⟨m.val.1,u⟩,e.val ⟨m.val.2.1,v⟩) ∈
      coreMarks C (chartCoordinateMark p C e h m) ↔ p m.val.1 u + p m.val.2.1 v = m.val.2.2 := by
  change classifyEdge C s(e.val ⟨m.val.1,u⟩,e.val ⟨m.val.2.1,v⟩) =
    (chartCoordinateMark p C e h m).val ↔ _
  have hp := profileChartBlocks_mk C p e h
  have h₁ : (classifyEdge C s(e.val ⟨m.val.1,u⟩,e.val ⟨m.val.2.1,v⟩)).1 =
      (chartCoordinateMark p C e h m).val.1 := by
    exact congrArg₂ (fun a b => s(a,b)) (hp m.val.1 u).symm (hp m.val.2.1 v).symm
  have h₂ : (classifyEdge C s(e.val ⟨m.val.1,u⟩,e.val ⟨m.val.2.1,v⟩)).2 =
      p m.val.1 u + p m.val.2.1 v +
        (chartShift p C e h m.val.1 + chartShift p C e h m.val.2.1) :=
    chart_crossShift p C e h m.val.1 m.val.2.1 u v
  constructor
  · intro h'
    have he := congrArg Prod.snd h'
    rw [h₂] at he
    exact add_right_cancel he
  · intro hume
    refine Prod.ext h₁ ?_
    rw [h₂,hume]
    rfl
end
end A355997
end
section
namespace A355997.Local

theorem xorShift_sorted (s : Shape) (z : ℕ) : (xorShift s z).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort _ _

theorem xorShift_zero (s : Shape) (h : s.Pairwise (· ≤ ·)) : xorShift s 0 = s := by
  have hperm : (xorShift s 0).Perm s := by
    have ht : (s.map fun x => x ^^^ 0) = s := by
      rw [show (fun x : ℕ => x ^^^ 0) = id from funext Nat.xor_zero, List.map_id]
    unfold xorShift
    rw [ht]
    exact List.perm_insertionSort _ _
  exact hperm.eq_of_pairwise' (xorShift_sorted s 0) h

theorem xorShift_xor (s : Shape) (x y : ℕ) :
    xorShift (xorShift s x) y = xorShift s (x ^^^ y) := by
  have h₁ := List.perm_insertionSort (· ≤ ·) ((xorShift s x).map (· ^^^ y))
  have h₂ := (List.perm_insertionSort (· ≤ ·) (s.map (· ^^^ x))).map (· ^^^ y)
  have h₃ := List.perm_insertionSort (· ≤ ·) (s.map (· ^^^ (x ^^^ y)))
  have h₄ : ((s.map (· ^^^ x)).map (· ^^^ y)) = s.map (· ^^^ (x ^^^ y)) := by
    simp [List.map_map, Function.comp_def, Nat.xor_assoc]
  have hp : (xorShift (xorShift s x) y).Perm (xorShift s (x ^^^ y)) :=
    h₁.trans (h₂.trans (h₄ ▸ h₃.symm))
  exact hp.eq_of_pairwise' (xorShift_sorted _ _) (xorShift_sorted _ _)

def shapeTranslations (r : ℕ) (s t : Shape) :=
  {z : Fin (2^r) // xorShift s z.val = t}

theorem count_shapeTranslations {r : ℕ} {s t : Shape} :
    Nat.card (shapeTranslations r s t) =
      ((List.range (2^r)).filter (fun z => xorShift s z == t)).length := by
  let N := 2^r
  change Nat.card {z : Fin N // xorShift s z.val = t} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : (Finset.univ.filter (fun z : Fin N => xorShift s z.val = t)).card =
      ((Finset.range N).filter (fun z => xorShift s z = t)).card := by
    apply Finset.card_bij (fun (z : Fin N) _ => z.val)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.isLt, (Finset.mem_filter.mp hz).2⟩
    · intro a _ b _ h
      exact Fin.ext h
    · intro z hz
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hz
      exact ⟨⟨z,Finset.mem_range.mp h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩,rfl⟩
  rw [he]
  have hh : ((List.range N).filter (fun z => xorShift s z == t)).toFinset =
      (Finset.range N).filter (fun z => xorShift s z = t) := by
    ext z
    simp
  rw [← hh]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)
end A355997.Local
end
section
namespace A355997.Local

open scoped Classical
theorem word_add_word (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) :
    ∀ x y : Fin (2^r), ∀ i : Fin r,
      (word r (x.val ^^^ y.val) i : ZMod 2) = (word r x.val i : ZMod 2) + word r y.val i := by
  obtain ⟨h₁,h₂⟩ := hr
  interval_cases r <;> decide +kernel

def additiveWord (r a : ℕ) : Fin r → ZMod 2 := word r a

def shapeCubeSet (r : ℕ) (s : Shape) : Finset (Fin r → ZMod 2) :=
  (s.map (additiveWord r)).toFinset

theorem mem_shapeCubeSet {r : ℕ} {s : Shape} {x : Fin r → ZMod 2} :
    x ∈ shapeCubeSet r s ↔ ∃ y ∈ s, additiveWord r y = x := by
  rw [shapeCubeSet,List.mem_toFinset,List.mem_map]

theorem xorShift_mem {s : Shape} {z x : ℕ} :
    x ∈ xorShift s z ↔ ∃ y ∈ s, y ^^^ z = x := by
  unfold xorShift
  rw [(List.perm_insertionSort (· ≤ ·) (s.map (· ^^^ z))).mem_iff, List.mem_map]

theorem shapeCubeSet_translate {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) {s : Shape}
    (hb : ∀ x ∈ s, x < 2^r) (z : Fin (2^r)) :
    translateSet (additiveWord r z.val) (shapeCubeSet r s) = shapeCubeSet r (xorShift s z.val) := by
  ext x
  rw [mem_translateSet, mem_shapeCubeSet]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨a,ha,rfl⟩ := mem_shapeCubeSet.mp hy
    refine ⟨a ^^^ z.val, xorShift_mem.mpr ⟨a,ha,rfl⟩, ?_⟩
    have h : additiveWord r (a ^^^ z.val) = additiveWord r a + additiveWord r z.val := by
      funext i
      exact word_add_word r hr ⟨a,hb a ha⟩ z i
    exact h.trans he
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := xorShift_mem.mp hy
    refine ⟨additiveWord r a,mem_shapeCubeSet.mpr ⟨a,ha,rfl⟩,?_⟩
    funext i
    exact (word_add_word r hr ⟨a,hb a ha⟩ z i).symm

theorem shapeCubeSet_injective {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) {s t : Shape}
    (hs : s.Nodup) (ht : t.Nodup) (hso : s.Pairwise (· ≤ ·)) (hto : t.Pairwise (· ≤ ·))
    (hb : ∀ x, x ∈ s ∨ x ∈ t → x < 2^r) (he : shapeCubeSet r s = shapeCubeSet r t) : s = t := by
  have hmem {a : ℕ} (ha : a ∈ s ∨ a ∈ t) :
      additiveWord r a ∈ shapeCubeSet r s ↔ additiveWord r a ∈ shapeCubeSet r t := he ▸ Iff.rfl
  have hinj (a b : ℕ) (ha : a ∈ s ∨ a ∈ t) (hb' : b ∈ s ∨ b ∈ t) (he : additiveWord r a = additiveWord r b) :
      a = b := congrArg Fin.val ((word_bijective r hr).1
        (show additiveWord r (⟨a,hb a ha⟩ : Fin (2^r)).val = additiveWord r (⟨b,hb b hb'⟩ : Fin (2^r)).val from he))
  have htfs : s.toFinset = t.toFinset := by
    ext a
    simp only [List.mem_toFinset]
    constructor
    · intro ha
      obtain ⟨b,hb,he⟩ := mem_shapeCubeSet.mp ((hmem (Or.inl ha)).mp
        (mem_shapeCubeSet.mpr ⟨a,ha,rfl⟩))
      exact hinj b a (Or.inr hb) (Or.inl ha) he ▸ hb
    · intro ha
      obtain ⟨b,hb,he⟩ := mem_shapeCubeSet.mp ((hmem (Or.inr ha)).mpr
        (mem_shapeCubeSet.mpr ⟨a,ha,rfl⟩))
      exact hinj b a (Or.inl hb) (Or.inr ha) he ▸ hb
  exact (List.perm_of_nodup_nodup_toFinset_eq hs ht htfs).eq_of_pairwise' hso hto

theorem xorShift_bound {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) {s : Shape}
    (hs : ∀ x ∈ s, x < 2^r) (z : Fin (2^r)) :
    ∀ x ∈ xorShift s z.val, x < 2^r := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := xorShift_mem.mp hx
  exact word_xor_lt r hr ⟨y,hs y hy⟩ z

theorem xorShift_nodup {s : Shape} (hs : s.Nodup) (z : ℕ) :
    (xorShift s z).Nodup := by
  have hi : Function.Injective (fun a : ℕ => a ^^^ z) := by
    intro a b h
    simpa [Nat.xor_assoc] using congrArg (fun x => x ^^^ z) h
  exact (List.perm_insertionSort _ _).nodup_iff.mpr (hs.map hi)

theorem translated_shapes_iff {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) {s t : Shape}
    (hs : s.Nodup) (ht : t.Nodup) (hto : t.Pairwise (· ≤ ·))
    (hb : ∀ x, x ∈ s ∨ x ∈ t → x < 2^r) (z : Fin (2^r)) :
    translateSet (additiveWord r z.val) (shapeCubeSet r s) = shapeCubeSet r t ↔ xorShift s z.val = t := by
  rw [shapeCubeSet_translate hr (fun x h => hb x (Or.inl h))]
  refine ⟨?_,fun h => h ▸ rfl⟩
  exact shapeCubeSet_injective hr (xorShift_nodup hs z.val) ht
    (xorShift_sorted s z.val) hto (fun x hx => hx.elim
      (xorShift_bound hr (fun y h => hb y (Or.inl h)) z x) (fun h => hb x (Or.inr h)))

noncomputable def shapeTranslationEquiv {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) {s t : Shape}
    (hs : s.Nodup) (ht : t.Nodup) (hto : t.Pairwise (· ≤ ·))
    (hb : ∀ x, x ∈ s ∨ x ∈ t → x < 2^r) :
    shapeTranslations r s t ≃ Translations (shapeCubeSet r s) (shapeCubeSet r t) :=
  (wordEquiv r hr).subtypeEquiv fun z => (translated_shapes_iff hr hs ht hto hb z).symm
end A355997.Local
end
section
namespace A355997.Local

def coordinateMatches (s t : Shape) (z : ℕ) : List Edge :=
  s.zipIdx.flatMap fun (x,a) =>
    t.zipIdx.filterMap fun (y,b) => if x == y ^^^ z then some (a,b) else none

theorem mem_coordinateMatches {s t : Shape} {z a b : ℕ} :
    (a,b) ∈ coordinateMatches s t z ↔
      a < s.length ∧ b < t.length ∧ s[a]! = t[b]! ^^^ z := by
  unfold coordinateMatches
  simp only [List.mem_flatMap, Prod.exists, List.mem_filterMap,
    List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨x,i,hi,y,j,hj,h⟩
    by_cases hv : x = y ^^^ z
    · have he : (i,j) = (a,b) := by simpa [hv] using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨ha,rfl⟩ := (List.getElem?_eq_some_iff.mp hi)
      obtain ⟨hb,rfl⟩ := (List.getElem?_eq_some_iff.mp hj)
      refine ⟨ha,hb,?_⟩
      rw [getElem!_pos s i ha,getElem!_pos t j hb]
      exact hv
    · simp [hv] at h
  · rintro ⟨ha,hb,he⟩
    refine ⟨s[a]!,a,?_,t[b]!,b,?_,by simp [he]⟩
    · simp [getElem!_pos s a ha,List.getElem?_eq_getElem ha]
    · simp [getElem!_pos t b hb,List.getElem?_eq_getElem hb]

theorem coordinateMatches_shift_unique {s t : Shape} {z z' : ℕ}
    (h : coordinateMatches s t z = coordinateMatches s t z')
    (hs : 0 < (coordinateMatches s t z).length) : z = z' := by
  have hn := List.ne_nil_of_length_pos hs
  let e := (coordinateMatches s t z).head hn
  have hm : e ∈ coordinateMatches s t z := List.head_mem hn
  have hm' : e ∈ coordinateMatches s t z' := h ▸ hm
  have he : t[e.2]! ^^^ z = t[e.2]! ^^^ z' :=
    (mem_coordinateMatches.mp hm).2.2.symm.trans (mem_coordinateMatches.mp hm').2.2
  simpa [Nat.xor_assoc] using congrArg (fun k => t[e.2]! ^^^ k) he

theorem mem_links_iff {r : ℕ} {ps : List Piece} {e : Link} :
    e ∈ links r ps ↔ ∃ (h₁ : e.src < e.dst) (h₂ : e.dst < ps.length) (z : ℕ),
      z < 2^r ∧ e.matching = coordinateMatches
        (ps[e.src]'(h₁.trans h₂)).shape ps[e.dst].shape z ∧ 2 ≤ e.matching.length := by
  unfold links
  simp only [List.mem_flatMap, Prod.exists, mem_pairs, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i,j,⟨h₁,h₂⟩,z,hz,he⟩
    set s := ((List.map Piece.shape ps).toArray)[i]! with hs
    set t := ((List.map Piece.shape ps).toArray)[j]! with ht
    change (if 2 ≤ (coordinateMatches s t z).length then some ⟨i,j,coordinateMatches s t z⟩
      else none) = some e at he
    split at he
    next hc =>
      have he' := Option.some.inj he
      subst e
      have hsi : s = (ps[i]'(h₁.trans h₂)).shape := by
        rw [hs,getElem!_pos _ _ (by simpa using h₁.trans h₂)]
        simp
      have htj : t = ps[j].shape := by
        rw [ht,getElem!_pos _ _ (by simpa using h₂)]
        simp
      exact ⟨h₁,h₂,z,hz,by rw [hsi,htj],hc⟩
    next => cases he
  · rintro ⟨h₁,h₂,z,hz,he,hcount⟩
    refine ⟨e.src,e.dst,⟨h₁,h₂⟩,z,hz,?_⟩
    have hsi : ((List.map Piece.shape ps).toArray)[e.src]! = (ps[e.src]'(h₁.trans h₂)).shape := by
      rw [getElem!_pos _ _ (by simpa using h₁.trans h₂)]
      simp
    have htj : ((List.map Piece.shape ps).toArray)[e.dst]! = ps[e.dst].shape := by
      rw [getElem!_pos _ _ (by simpa using h₂)]
      simp
    change (if 2 ≤ (coordinateMatches _ _ z).length then some ⟨e.src,e.dst,coordinateMatches _ _ z⟩
      else none) = some e
    rw [hsi,htj,← he,if_pos hcount]
end A355997.Local
end
section
namespace A355997.Local

theorem relativeBits_of_shapePoints_iff {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3)
    {s t : Shape} (hs : ∀ x ∈ s, x < 2^r) (ht : ∀ x ∈ t, x < 2^r)
    (u : Fin s.length) (v : Fin t.length) (z : Fin (2^r)) :
    (fun i : Fin r => ((shapePoint r s u i : ZMod 2) + shapePoint r t v i : ZMod 2)) =
      word r z.val ↔ (u.val,v.val) ∈ coordinateMatches s t z.val := by
  let x : Fin (2^r) := ⟨s[u.val],hs _ (List.getElem_mem u.isLt)⟩
  let y : Fin (2^r) := ⟨t[v.val],ht _ (List.getElem_mem v.isLt)⟩
  let w : Fin (2^r) := ⟨x.val ^^^ y.val,word_xor_lt r hr x y⟩
  have hh : (fun i : Fin r => ((shapePoint r s u i : ZMod 2) + shapePoint r t v i : ZMod 2)) =
      word r w.val := by
    funext i
    exact (word_add_word r hr x y i).symm
  rw [hh,mem_coordinateMatches]
  simp only [u.isLt,v.isLt,true_and,getElem!_pos s u.val u.isLt,getElem!_pos t v.val v.isLt]
  constructor
  · intro h
    have he := congrArg Fin.val ((word_bijective r hr).1 h)
    change x.val ^^^ y.val = z.val at he
    change x.val = y.val ^^^ z.val
    rw [← he,Nat.xor_left_comm,Nat.xor_self,Nat.xor_zero]
  · intro h
    change x.val = y.val ^^^ z.val at h
    apply congrArg (word r)
    change x.val ^^^ y.val = z.val
    rw [h,Nat.xor_right_comm,Nat.xor_self,Nat.zero_xor]

abbrev ShapeMatching (r : ℕ) (s t : Shape) (z : Fin (2^r)) :=
  {p : Fin s.length × Fin t.length //
    (fun i : Fin r => ((shapePoint r s p.1 i : ZMod 2) + shapePoint r t p.2 i : ZMod 2)) = word r z.val}

noncomputable def shapeMatchingEquiv {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3)
    {s t : Shape} (hs : ∀ x ∈ s, x < 2^r) (ht : ∀ x ∈ t, x < 2^r) (z : Fin (2^r)) :
    ShapeMatching r s t z ≃ {e : Edge // e ∈ coordinateMatches s t z.val} where
  toFun x := ⟨(x.val.1.val,x.val.2.val),
    (relativeBits_of_shapePoints_iff hr hs ht x.val.1 x.val.2 z).mp x.property⟩
  invFun e :=
    let h := mem_coordinateMatches.mp e.property
    ⟨(⟨e.val.1,h.1⟩,⟨e.val.2,h.2.1⟩),
      (relativeBits_of_shapePoints_iff hr hs ht _ _ z).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem shapeMatching_card {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3)
    {s t : Shape} (hs : ∀ x ∈ s, x < 2^r) (ht : ∀ x ∈ t, x < 2^r) (z : Fin (2^r))
    (hn : (coordinateMatches s t z.val).Nodup) :
    Nat.card (ShapeMatching r s t z) = (coordinateMatches s t z.val).length := by
  rw [Nat.card_congr (shapeMatchingEquiv hr hs ht z)]
  let l := coordinateMatches s t z.val
  let e : ↑l.toFinset ≃ {x // x ∈ l} := Equiv.subtypeEquivRight fun _ => List.mem_toFinset
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hn]
end A355997.Local
end
section
namespace A355997.Local

deriving instance DecidableEq for Piece

def treeVectors (r : ℕ) (es : List (Edge × ℕ)) : List ℕ :=
  (List.range r).map fun i => (es.filter (fun e => e.2 == i)).length

def shapeSpanningEdges (r : ℕ) (s : Shape) : List (List (Edge × ℕ)) :=
  (choose (s.length - 1) (shapeEdges r s)).filter fun es =>
    connected s.length (es.map Prod.fst)

def assignPieceTrees (r : ℕ) : List Piece → List (List (List (Edge × ℕ)))
  | [] => [[]]
  | p :: ps =>
    (shapeSpanningEdges r p.shape).flatMap fun es =>
      (assignPieceTrees r ps).map (es :: ·)

def properTreeAssignment (r : ℕ) (ts : List (List (Edge × ℕ))) : Bool :=
  (List.range r).all fun i => 2 ≤ (ts.map (fun es => (es.filter (fun e => e.2 == i)).length)).sum

def explicitTreeAssignmentCount (r : ℕ) (ps : List Piece) : ℕ :=
  ((assignPieceTrees r ps).filter (properTreeAssignment r)).length

def shapeFieldsCertificate (r : ℕ) : Bool :=
  let pieces := shapes r
  decide (pieces.map Piece.shape).Nodup &&
    pieces.all fun p =>
      decide (p.shape.Sublist (List.range (2^r))) &&
      decide (2 ≤ p.shape.length) &&
      connected p.shape.length p.edges &&
      p.edges == (shapeEdges r p.shape).map Prod.fst &&
      decide p.edges.Nodup &&
      p.trees == (shapeSpanningEdges r p.shape).map (treeVectors r)

def profileFieldsCertificate (r : ℕ) : Bool :=
  let ps := pieceMultisets (r+3) (shapes r) (r+3)
  decide ps.Nodup &&
    ps.all (fun p =>
      let total := ((targets r).map (multiplicities p)).sum
      total == explicitTreeAssignmentCount r p &&
        (p.map (fun q => q.shape.length)).sum == r+3+p.length &&
        0 < symmetry p && 0 < (p.map Piece.stabilizer).prod)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem shapeFieldsCertificate_holds (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ 3) :
    shapeFieldsCertificate r = true := by
  interval_cases r <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem profileFieldsCertificate_holds (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ 3) :
    profileFieldsCertificate r = true := by
  interval_cases r <;> decide +kernel
end A355997.Local
end
section
namespace A355997

open SimpleGraph
open scoped Classical BigOperators
section

variable {A B : Type} {V : B → Type} {r : ℕ}
variable (p : ∀ b, V b ↪ (Fin r → Fin 2))
variable [Fintype A] [Fintype B] [∀ b, Fintype (V b)]

instance anchoredCoreFinite : Finite (AnchoredCore A r) :=
  Finite.of_injective
    (fun C : AnchoredCore A r => (C.graph,C.coordinate)) (by
      intro x y h
      exact AnchoredCore.ext_graph_coordinates (congrArg Prod.fst h) (congrArg Prod.snd h))

instance profileChartFinite (C : AnchoredCore A r) : Finite (ProfileChart p C) := by
  unfold ProfileChart
  infer_instance

noncomputable instance profileTreeFintype : Fintype (ProfileTrees p) := by
  classical
  unfold ProfileTrees
  let (b : B) : Fintype (SpanningTrees ((OMA.S_oeis_a355997.cubeGraph r).comap (p b))) := by
    unfold SpanningTrees
    exact Fintype.ofFinite _
  infer_instance

set_option maxHeartbeats 1000000 in
theorem sum_charted_profiles (hsize : Fintype.card (Σ b, V b) = Fintype.card A)
    (h : ∀ b, Nonempty (V b)) (m : ℕ) (hm : m ≠ 0)
    (w : AnchoredCore A r → ℚ) (w₀ : ProfileTrees p → ℚ)
    (hcharts : ∀ C : AnchoredCore A r, Nonempty (ProfileChart p C) →
      Nat.card (ProfileChart p C) = m)
    (hw : ∀ (t : ProfileTrees p) (e : (Σ b, V b) ≃ A), w (coreFromProfile p t e) = w₀ t) :
    (∑ C ∈ @Finset.univ (AnchoredCore A r) (Fintype.ofFinite _),
      if Nonempty (ProfileChart p C) then w C else 0) =
      ((Fintype.card A).factorial : ℚ) / m * ∑ t : ProfileTrees p, w₀ t := by
  let : Fintype (AnchoredCore A r) := Fintype.ofFinite _
  let (C : AnchoredCore A r) : Fintype (ProfileChart p C) := Fintype.ofFinite _
  have hpos : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let e₀ : (Σ b, V b) ≃ A := Fintype.equivOfCardEq hsize
  have hcard : Fintype.card ((Σ b, V b) ≃ A) = (Fintype.card A).factorial := by
    rw [Fintype.card_equiv e₀, hsize]
  calc
    _ = ∑ C : AnchoredCore A r, ∑ _e : ProfileChart p C, w C / m := by
      refine Finset.sum_congr rfl ?_
      intro C _
      by_cases hₙ : Nonempty (ProfileChart p C)
      · have hc := hcharts C hₙ
        rw [Nat.card_eq_fintype_card] at hc
        rw [if_pos hₙ, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
        field_simp
      · have isEmpty : IsEmpty (ProfileChart p C) := not_nonempty_iff.mp hₙ
        simp [hₙ]
    _ = ∑ y : (Σ C : AnchoredCore A r, ProfileChart p C), w y.1 / m :=
      (Fintype.sum_sigma (fun y : (Σ C : AnchoredCore A r, ProfileChart p C) => w y.1 / m)).symm
    _ = ∑ y : ProfileTrees p × ((Σ b, V b) ≃ A), w₀ y.1 / m := by
      refine Fintype.sum_equiv (chartedCoresEquiv p h).symm _ _ ?_ |>.symm
      rintro ⟨t,e⟩
      exact congrArg (fun x : ℚ => x / m) (hw t e).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
end
end A355997
end
section
namespace A355997.Local

open SimpleGraph
open scoped BigOperators Classical
def fullPieceIndex (n : ℕ) (ps : List Piece) : Type :=
  Fin ps.length ⊕ Fin (n - (ps.map (·.shape.length)).sum)

instance fullPieceIndexOrder (n : ℕ) (ps : List Piece) : LinearOrder (fullPieceIndex n ps) :=
  inferInstanceAs (LinearOrder (Lex (Fin ps.length ⊕ Fin (n-(ps.map (·.shape.length)).sum))))

instance (priority := 1500) fullPieceIndexLT (n : ℕ) (ps : List Piece) :
    LT (fullPieceIndex n ps) := (fullPieceIndexOrder n ps).toLT

theorem fullPieceIndex_inl_lt {n : ℕ} {ps : List Piece} {i j : Fin ps.length} :
    @LT.lt (fullPieceIndex n ps) (fullPieceIndexLT n ps) (Sum.inl i) (Sum.inl j) ↔ i < j :=
  Sum.Lex.inl_lt_inl_iff


def fullPieceClass {n : ℕ} {ps : List Piece} : fullPieceIndex n ps → Option Piece
  | .inl i => some ps[i.val]
  | .inr _ => none

def fullPieceShape {n : ℕ} {ps : List Piece} (b : fullPieceIndex n ps) : Shape :=
  (fullPieceClass b).elim [0] (·.shape)

abbrev FullPieceVertex {n : ℕ} {ps : List Piece} (b : fullPieceIndex n ps) :=
  Fin (fullPieceShape b).length

instance fullPieceIndexFinite (n : ℕ) (ps : List Piece) : Fintype (fullPieceIndex n ps) := by
  unfold fullPieceIndex
  infer_instance

theorem fullPieceShape_nonempty {n : ℕ} {ps : List Piece} {r : ℕ}
    (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r) (b : fullPieceIndex n ps) :
    0 < (fullPieceShape b).length := by
  cases b with
  | inr i => simp [fullPieceShape,fullPieceClass]
  | inl i =>
    have h := shapeFieldsCertificate_holds r hr.1 hr.2
    simp only [shapeFieldsCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    have hi := h.2 ps[i.val] (hp (List.getElem_mem i.isLt))
    change 0 < ps[i.val].shape.length
    omega

theorem fullPieceShape_sublist {n : ℕ} {ps : List Piece} {r : ℕ}
    (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r) (b : fullPieceIndex n ps) :
    (fullPieceShape b).Sublist (List.range (2^r)) := by
  cases b with
  | inr i =>
    change [0].Sublist (List.range (2^r))
    exact List.singleton_sublist.mpr (List.mem_range.mpr (Nat.two_pow_pos _))
  | inl i =>
    have h := shapeFieldsCertificate_holds r hr.1 hr.2
    simp only [shapeFieldsCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    have hi := h.2 ps[i.val] (hp (List.getElem_mem i.isLt))
    exact hi.1.1.1.1.1

def fullPieceEmbedding {n : ℕ} {ps : List Piece} {r : ℕ}
    (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r) (b : fullPieceIndex n ps) :
    FullPieceVertex b ↪ (Fin r → Fin 2) :=
  let h := fullPieceShape_sublist hr hp b
  ⟨shapePoint r (fullPieceShape b),shapePoint_injective hr (h.nodup List.nodup_range)
    (fun _ hmem => List.mem_range.mp (h.subset hmem))⟩

theorem card_fullPieceVertices_add (n : ℕ) (ps : List Piece) :
    Fintype.card (Σ b : fullPieceIndex n ps, FullPieceVertex b) =
      (ps.map (·.shape.length)).sum + (n - (ps.map (·.shape.length)).sum) := by
  let v := (ps.map (·.shape.length)).sum
  rw [Fintype.card_sigma]
  simp only [fullPieceIndex,FullPieceVertex,Fintype.card_fin, Fintype.sum_sum_type]
  have hL : (∑ x : Fin ps.length, (fullPieceShape (n := n) (ps := ps) (.inl x)).length) = v := by
    change (∑ x : Fin ps.length, ps[x.val].shape.length) = _
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map ps (fun p => p.shape.length))
  simp only [fullPieceShape, fullPieceClass, Option.elim_none, List.length_singleton,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change (∑ x : Fin ps.length, (fullPieceShape (n := n) (ps := ps) (.inl x)).length) + (n-v) =
    v + (n-v)
  rw [hL]

theorem card_fullPieceVertices (n : ℕ) (ps : List Piece)
    (hn : (ps.map (·.shape.length)).sum ≤ n) :
    Fintype.card (Σ b : fullPieceIndex n ps, FullPieceVertex b) = n := by
  rw [card_fullPieceVertices_add]
  exact Nat.add_sub_of_le hn

theorem profileChart_card_bound {n r : ℕ} {ps : List Piece} (hr : 1 ≤ r ∧ r ≤ 3)
    (hp : ps ⊆ shapes r) {C : AnchoredCore (Fin n) r} (e : ProfileChart (fullPieceEmbedding (n := n) hr hp) C) :
    (ps.map (·.shape.length)).sum ≤ n := by
  have h := Fintype.card_congr e.val
  rw [card_fullPieceVertices_add,Fintype.card_fin] at h
  omega
end A355997.Local
end
section
namespace A355997.Local

open scoped Classical

structure LinkData (dim : ℕ) (pieces : List Piece) (l : Link) where
  i : Fin pieces.length
  j : Fin pieces.length
  z : Fin (2^dim)
  hlt : i < j
  src : l.src = i.val
  dst : l.dst = j.val
  matching_eq : l.matching = coordinateMatches pieces[i.val].shape pieces[j.val].shape z.val
  size : 2 ≤ l.matching.length
section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)

abbrev ProfileMark := CoordinateMark (fullPieceEmbedding (n := n) hr hp)

theorem coordinateMatch_left_injective {B : Type} {V : B → Type} {r : ℕ}
    (p : ∀ b, V b ↪ (Fin r → ZMod 2)) {a b : B} {z : Fin r → ZMod 2} :
    Function.Injective (fun u : CoordinateMatchSet p a b z => u.val.1) := by
  rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨x',y'⟩,hx'⟩ he
  change x = x' at he
  subst x'
  exact Subtype.ext (Prod.ext rfl ((p b).injective (add_left_cancel (hx.trans hx'.symm))))

theorem coordinateMatch_right_injective {B : Type} {V : B → Type} {r : ℕ}
    (p : ∀ b, V b ↪ (Fin r → ZMod 2)) {a b : B} {z : Fin r → ZMod 2} :
    Function.Injective (fun u : CoordinateMatchSet p a b z => u.val.2) := by
  rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨x',y'⟩,hx'⟩ he
  change y = y' at he
  subst y'
  exact Subtype.ext (Prod.ext ((p a).injective (add_right_cancel (hx.trans hx'.symm))) rfl)

theorem profileMark_active_endpoints (m : ProfileMark (n := n) hr hp) :
    ∃ i j : Fin ps.length, m.val.1 = Sum.inl i ∧ m.val.2.1 = Sum.inl j := by
  have hL := Nat.card_le_card_of_injective _ (coordinateMatch_left_injective
    (fullPieceEmbedding (n := n) hr hp) (a := m.val.1) (b := m.val.2.1) (z := m.val.2.2))
  have hR := Nat.card_le_card_of_injective _ (coordinateMatch_right_injective
    (fullPieceEmbedding (n := n) hr hp) (a := m.val.1) (b := m.val.2.1) (z := m.val.2.2))
  have hcard (i : Fin (n - (ps.map (·.shape.length)).sum)) :
      Nat.card (FullPieceVertex (Sum.inr i : fullPieceIndex n ps)) = 1 := by
    change Nat.card (Fin 1) = 1
    exact Nat.card_fin _
  have hm := m.property.2
  cases hu : m.val.1 with
  | inr i =>
    rw [hu,hcard] at hL
    rw [hu] at hm
    omega
  | inl i =>
    cases hv : m.val.2.1 with
    | inr j =>
      rw [hv,hcard] at hR
      rw [hv] at hm
      omega
    | inl j => exact ⟨i,j,rfl,rfl⟩

theorem coordinateMatches_nodup {s t : Shape} {z : ℕ} :
    (coordinateMatches s t z).Nodup := by
  unfold coordinateMatches
  rw [List.nodup_flatMap]
  have hnd (l : List ℕ) : (l.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  refine ⟨?_,?_⟩
  · rintro ⟨x,a⟩ _
    apply List.Nodup.filterMap _ ((hnd t).of_map Prod.snd)
    rintro ⟨y,b⟩ ⟨y',b'⟩ q hq hq'
    have hy : x = y ^^^ z := by by_contra h; simp [h] at hq
    have hy' : x = y' ^^^ z := by by_contra h; simp [h] at hq'
    have hE : y ^^^ z = y' ^^^ z := hy.symm.trans hy'
    have h₁ : y = y' := by simpa [Nat.xor_assoc] using congrArg (fun a => a ^^^ z) hE
    have hh₁ : (a,b) = q := by simpa [hy] using hq
    have hh₂ : (a,b') = q := by simpa [hy'] using hq'
    have hb : b = b' := (Prod.mk.inj (hh₁.trans hh₂.symm)).2
    exact Prod.ext h₁ hb
  · have hP : (s.zipIdx).Pairwise (fun a b => a.2 ≠ b.2) :=
      List.pairwise_map.mp (hnd s)
    refine hP.imp ?_
    rintro ⟨x,a⟩ ⟨y,b⟩ hab q hq hq'
    obtain ⟨⟨u,i⟩,_,hu⟩ := List.mem_filterMap.mp hq
    obtain ⟨⟨u',i'⟩,_,hu'⟩ := List.mem_filterMap.mp hq'
    have h₁ : (a,i) = q := by
      by_cases hx : x = u ^^^ z
      · simpa [hx] using hu
      · simp [hx] at hu
    have h₂ : (b,i') = q := by
      by_cases hy : y = u' ^^^ z
      · simpa [hy] using hu'
      · simp [hy] at hu'
    have ha : q.1 = a := (congrArg Prod.fst h₁).symm
    have hb : q.1 = b := (congrArg Prod.fst h₂).symm
    exact hab (ha.symm.trans hb)


theorem profileCoordinateMatch_card (i j : Fin ps.length) (z : Fin (2^r)) :
    Nat.card (CoordinateMatchSet (fullPieceEmbedding (n := n) hr hp)
      (Sum.inl i) (Sum.inl j) (additiveWord r z.val)) =
      (coordinateMatches ps[i.val].shape ps[j.val].shape z.val).length := by
  let hI := fullPieceShape_sublist (n := n) hr hp (Sum.inl i)
  let hJ := fullPieceShape_sublist (n := n) hr hp (Sum.inl j)
  exact shapeMatching_card hr (fun _ h => List.mem_range.mp (hI.subset h))
    (fun _ h => List.mem_range.mp (hJ.subset h)) z coordinateMatches_nodup


noncomputable def linkData (l : {l : Link // l ∈ links r ps}) :
    LinkData r ps l.val :=
  Classical.choice <| by
    obtain ⟨h₁,h₂,z,hz,he,hsize⟩ := mem_links_iff.mp l.property
    exact ⟨⟨⟨l.val.src,h₁.trans h₂⟩,⟨l.val.dst,h₂⟩,⟨z,hz⟩,h₁,rfl,rfl,he,hsize⟩⟩

noncomputable def profileMarkOfLink (l : {l : Link // l ∈ links r ps}) :
    ProfileMark (n := n) hr hp := by
  let d := linkData l
  refine ⟨(Sum.inl d.i,Sum.inl d.j,additiveWord r d.z.val),
    fullPieceIndex_inl_lt.mpr d.hlt,?_⟩
  rw [profileCoordinateMatch_card hr hp d.i d.j d.z,← d.matching_eq]
  exact d.size

theorem profileMarkOfLink_bijective :
    Function.Bijective (profileMarkOfLink (n := n) hr hp) := by
  constructor
  · intro l l' he
    let d := linkData l
    let d' := linkData l'
    have hk := congrArg Subtype.val he
    have hi : d.i = d'.i := Sum.inl.inj (congrArg Prod.fst hk)
    have hj : d.j = d'.j := Sum.inl.inj (congrArg (fun m => m.2.1) hk)
    have hz : d.z = d'.z := (word_bijective r hr).injective
      (congrArg (fun m => m.2.2) hk)
    apply Subtype.ext
    have hsrc : l.val.src = l'.val.src := d.src.trans ((congrArg Fin.val hi).trans d'.src.symm)
    have hdst : l.val.dst = l'.val.dst := d.dst.trans ((congrArg Fin.val hj).trans d'.dst.symm)
    have hmatch : l.val.matching = l'.val.matching := by
      let k (a b : Fin ps.length) (c : Fin (2^r)) :=
        coordinateMatches ps[a.val].shape ps[b.val].shape c.val
      exact d.matching_eq.trans ((show k d.i d.j d.z = k d'.i d'.j d'.z from
        congrArg₂ (fun (x : Fin ps.length × Fin ps.length) c => k x.1 x.2 c) (show (d.i,d.j) = (d'.i,d'.j) from Prod.ext hi hj) hz).trans
        d'.matching_eq.symm)
    have hext (a b : Link) (h₁ : a.src = b.src) (h₂ : a.dst = b.dst)
        (h₃ : a.matching = b.matching) : a = b := by
      cases a
      cases b
      simp_all
    exact hext _ _ hsrc hdst hmatch
  · intro m
    obtain ⟨i,j,hi,hj⟩ := profileMark_active_endpoints hr hp m
    have hlt : i < j := fullPieceIndex_inl_lt.mp (hi ▸ hj ▸ m.property.1)
    let z := (wordEquiv r hr).symm m.val.2.2
    have hz : additiveWord r z.val = m.val.2.2 := (wordEquiv r hr).apply_symm_apply _
    let em := coordinateMatches ps[i.val].shape ps[j.val].shape z.val
    have hc : 2 ≤ em.length := by
      rw [← profileCoordinateMatch_card (n := n) hr hp i j z,hz,← hi,← hj]
      exact m.property.2
    let l : Link := ⟨i.val,j.val,em⟩
    have hl : l ∈ links r ps := mem_links_iff.mpr
      ⟨hlt,j.isLt,z.val,z.isLt,rfl,hc⟩
    refine ⟨⟨l,hl⟩,Subtype.ext ?_⟩
    let d := linkData ⟨l,hl⟩
    have hi' : d.i = i := Fin.ext d.src.symm
    have hj' : d.j = j := Fin.ext d.dst.symm
    let k (a b : Fin ps.length) := coordinateMatches ps[a.val].shape ps[b.val].shape d.z.val
    have hm : em = k i j :=
      d.matching_eq.trans (congrArg₂ k hi' hj')
    have hz' : d.z = z := by
      apply Fin.ext
      apply coordinateMatches_shift_unique (s := ps[i.val].shape) (t := ps[j.val].shape)
      · exact hm.symm
      · change 0 < (k i j).length
        rw [← hm]
        omega
    exact Prod.ext ((congrArg Sum.inl hi').trans hi.symm)
      (Prod.ext ((congrArg Sum.inl hj').trans hj.symm) ((congrArg (fun z : Fin (2^r) =>
        additiveWord r z.val) hz').trans hz))

noncomputable def profileMarkEquivLinks :
    {l : Link // l ∈ links r ps} ≃ ProfileMark (n := n) hr hp :=
  Equiv.ofBijective (profileMarkOfLink hr hp) (profileMarkOfLink_bijective hr hp)
end
end A355997.Local
end
section

open scoped Classical
namespace A355997.Local

open SimpleGraph
section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)
variable {C : AnchoredCore (Fin n) r}
variable (e : ProfileChart (fullPieceEmbedding hr hp) C)
variable (h : ∀ b : fullPieceIndex n ps, Nonempty (FullPieceVertex b))

noncomputable def chartLinkEquiv :
    {l : Link // l ∈ links r ps} ≃ NontrivialMark C :=
  (profileMarkEquivLinks (n := n) hr hp).trans (coordinateMarkEquiv (fullPieceEmbedding hr hp) C e h)

theorem chartLink_components (l : {l : Link // l ∈ links r ps}) :
    coreMarkLink C (chartLinkEquiv hr hp e h l) =
      s(profileChartBlocks C (fullPieceEmbedding hr hp) e h
            (.inl (linkData l).i),
        profileChartBlocks C (fullPieceEmbedding hr hp) e h
            (.inl (linkData l).j)) := rfl

theorem chartLink_matching (l : {l : Link // l ∈ links r ps})
    (u : Fin (ps[(linkData l).i.val].shape.length))
    (v : Fin (ps[(linkData l).j.val].shape.length)) :
    s(e.val ⟨.inl (linkData l).i,u⟩,e.val ⟨.inl (linkData l).j,v⟩) ∈
      coreMarks C (chartLinkEquiv hr hp e h l) ↔ (u.val,v.val) ∈ l.val.matching := by
  let p := fullPieceEmbedding (n := n) hr hp
  let m := profileMarkOfLink (n := n) hr hp l
  have hCube := chartCoordinateMark_matching p C e h m u v
  have hI := fullPieceShape_sublist (n := n) hr hp (.inl (linkData l).i)
  have hJ := fullPieceShape_sublist (n := n) hr hp (.inl (linkData l).j)
  have hmatch := relativeBits_of_shapePoints_iff hr
    (fun _ hem => List.mem_range.mp (hI.subset hem))
    (fun _ hem => List.mem_range.mp (hJ.subset hem))
    u v (linkData l).z
  rw [(linkData l).matching_eq]
  exact hCube.trans hmatch

theorem chartLink_matching_iff {a b : fullPieceIndex n ps} (u : FullPieceVertex a)
    (v : FullPieceVertex b) (l : {l : Link // l ∈ links r ps}) :
    s(e.val ⟨a,u⟩,e.val ⟨b,v⟩) ∈ coreMarks C (chartLinkEquiv hr hp e h l) ↔
      (∃ ha : a = .inl (linkData l).i, ∃ hb : b = .inl (linkData l).j,
        ((ha ▸ u : FullPieceVertex (.inl (linkData l).i)).val,
          (hb ▸ v : FullPieceVertex (.inl (linkData l).j)).val) ∈ l.val.matching) ∨
      (∃ ha : a = .inl (linkData l).j, ∃ hb : b = .inl (linkData l).i,
        ((hb ▸ v : FullPieceVertex (.inl (linkData l).i)).val,
          (ha ▸ u : FullPieceVertex (.inl (linkData l).j)).val) ∈ l.val.matching) := by
  constructor
  · intro he
    have hEq := coreMark_projection C (chartLinkEquiv hr hp e h l)
      ⟨s(e.val ⟨a,u⟩,e.val ⟨b,v⟩),he⟩
    rw [Sym2.map_mk,chartLink_components,← profileChartBlocks_mk C (fullPieceEmbedding hr hp) e h a u,
      ← profileChartBlocks_mk C (fullPieceEmbedding hr hp) e h b v] at hEq
    let q := profileChartBlocks C (fullPieceEmbedding hr hp) e h
    rcases Sym2.eq_iff.mp hEq with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha' := q.injective ha
      have hb' := q.injective hb
      subst a
      subst b
      exact Or.inl ⟨rfl,rfl,(chartLink_matching hr hp e h l u v).mp he⟩
    · have ha' := q.injective ha
      have hb' := q.injective hb
      subst a
      subst b
      rw [Sym2.eq_swap] at he
      exact Or.inr ⟨rfl,rfl,(chartLink_matching hr hp e h l v u).mp he⟩
  · rintro (⟨ha,hb,hm⟩ | ⟨ha,hb,hm⟩)
    · subst a
      subst b
      exact (chartLink_matching hr hp e h l u v).mpr hm
    · subst a
      subst b
      rw [Sym2.eq_swap]
      exact (chartLink_matching hr hp e h l v u).mpr hm

open scoped Classical in
noncomputable def chartLinks (F : List Link) (hF : F ⊆ links r ps) : Finset (NontrivialMark C) :=
  (F.attach.map (fun l => chartLinkEquiv hr hp e h ⟨l.val,hF l.property⟩)).toFinset

theorem mem_chartLinks {F : List Link} (hF : F ⊆ links r ps) (m : NontrivialMark C) :
    m ∈ chartLinks hr hp e h F hF ↔
      ∃ l : {l // l ∈ F}, chartLinkEquiv hr hp e h ⟨l.val,hF l.property⟩ = m := by
  unfold chartLinks
  rw [List.mem_toFinset,List.mem_map]
  exact ⟨fun ⟨l,_,he⟩ => ⟨l,he⟩,fun ⟨l,he⟩ => ⟨l,List.mem_attach _ _,he⟩⟩

theorem chartGraph_adj_iff {F : List Link} (hF : F ⊆ links r ps)
    (a b : fullPieceIndex n ps) (u : FullPieceVertex a) (v : FullPieceVertex b) :
    (graphWithMarks C (chartLinks hr hp e h F hF)).Adj (e.val ⟨a,u⟩) (e.val ⟨b,v⟩) ↔
      (a = b ∧ (OMA.S_oeis_a355997.cubeGraph r).Adj
        (fullPieceEmbedding hr hp a u) (fullPieceEmbedding hr hp b v)) ∨
      ∃ l : {l // l ∈ F},
        s(e.val ⟨a,u⟩,e.val ⟨b,v⟩) ∈ coreMarks C (chartLinkEquiv hr hp e h ⟨l.val,hF l.property⟩) := by
  rw [graphWithMarks_adj,e.property.1]
  apply or_congr
  · constructor
    · rintro ⟨rfl,hx⟩
      exact ⟨rfl,(withinChart_cubeAdj (fullPieceEmbedding hr hp) C e h a u v).mp hx⟩
    · rintro ⟨rfl,hx⟩
      exact ⟨rfl,(withinChart_cubeAdj (fullPieceEmbedding hr hp) C e h a u v).mpr hx⟩
  · constructor
    · rintro ⟨m,hm,hx⟩
      obtain ⟨l,rfl⟩ := (mem_chartLinks hr hp e h hF m).mp hm
      exact ⟨l,hx⟩
    · rintro ⟨l,hx⟩
      exact ⟨_,(mem_chartLinks hr hp e h hF _).mpr ⟨l,rfl⟩,hx⟩
end
end A355997.Local
end
section
namespace A355997

open SimpleGraph
open scoped BigOperators
section

variable {V W : Type} (G : SimpleGraph V)

def withIsolates := G.sum (⊥ : SimpleGraph W)

theorem reachable_withIsolates_left (u v : V) :
    (withIsolates (W := W) G).Reachable (.inl u) (.inl v) ↔ G.Reachable u v := by
  let p : withIsolates (W := W) G →g G :=
    { toFun := Sum.elim id (fun _ => u)
      map_rel' := by
        rintro (x | x) (y | y) h <;> first | exact h | cases h }
  exact ⟨fun h => h.map p,fun h => h.map Embedding.sumInl.toHom⟩

theorem reachable_withIsolates_right (u : W) (v : V ⊕ W) :
    (withIsolates G).Reachable (.inr u) v ↔ v = .inr u := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | @cons a b c h p =>
      cases b <;> cases h
  · rintro rfl
    exact Reachable.rfl

theorem not_reachable_withIsolates_left_right (u : V) (v : W) :
    ¬(withIsolates G).Reachable (.inl u) (.inr v) := by
  intro h
  cases (reachable_withIsolates_right G v _).mp h.symm

noncomputable def withIsolatesComponentsEquiv :
    (withIsolates (W := W) G).ConnectedComponent ≃ G.ConnectedComponent ⊕ W := by
  let f : V ⊕ W → G.ConnectedComponent ⊕ W :=
    Sum.elim (Sum.inl ∘ G.connectedComponentMk) Sum.inr
  have hf (x y : V ⊕ W) : f x = f y ↔ (withIsolates G).Reachable x y := by
    rcases x with a | a <;> rcases y with b | b
    · change (Sum.inl (G.connectedComponentMk a) : G.ConnectedComponent ⊕ W) = Sum.inl (G.connectedComponentMk b) ↔ _
      simp only [Sum.inl.injEq]
      exact ConnectedComponent.eq.trans (reachable_withIsolates_left G a b).symm
    · change (Sum.inl (G.connectedComponentMk a) : G.ConnectedComponent ⊕ W) = Sum.inr b ↔ _
      exact ⟨(fun h => by cases h),fun h => (not_reachable_withIsolates_left_right G a b h).elim⟩
    · change (Sum.inr a : G.ConnectedComponent ⊕ W) = Sum.inl (G.connectedComponentMk b) ↔ _
      exact ⟨(fun h => by cases h),fun h => (not_reachable_withIsolates_left_right G b a h.symm).elim⟩
    · change (Sum.inr a : G.ConnectedComponent ⊕ W) = Sum.inr b ↔ _
      constructor
      · rintro h
        have he := Sum.inr.inj h
        subst b
        exact Reachable.rfl
      · intro h
        exact congrArg Sum.inr (Sum.inr.inj ((reachable_withIsolates_right G a (.inr b)).mp h)).symm
  let g : (withIsolates (W := W) G).ConnectedComponent → G.ConnectedComponent ⊕ W :=
    Quot.lift f (fun x y h => (hf x y).mpr h)
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · refine ConnectedComponent.ind₂ ?_
    intro x y h
    exact ConnectedComponent.sound ((hf x y).mp h)
  · rintro (c | w)
    · exact c.ind (fun v => ⟨(withIsolates G).connectedComponentMk (.inl v),rfl⟩)
    · exact ⟨(withIsolates G).connectedComponentMk (.inr w),rfl⟩

theorem isAcyclic_withIsolates_iff [Finite V] [Finite W] :
    (withIsolates (W := W) G).IsAcyclic ↔ G.IsAcyclic := by
  constructor
  · intro h
    let e : G ↪g withIsolates (W := W) G := Embedding.sumInl
    exact h.comap e.toHom e.injective
  · intro h
    apply isAcyclic_of_edges_add_components
    have hEdge : Nat.card (withIsolates (W := W) G).edgeSet = Nat.card G.edgeSet := by
      unfold withIsolates
      rw [Nat.card_congr (edgeSetSumEquiv (G := G) (H := (⊥ : SimpleGraph W))),Nat.card_sum]
      simp
    rw [hEdge,Nat.card_congr (withIsolatesComponentsEquiv G),Nat.card_sum,Nat.card_sum]
    have hc := forest_edge_card h
    omega
end
end A355997
end
section
namespace A355997

open SimpleGraph
open scoped BigOperators
section

variable {A : Type} {r : ℕ} (C : AnchoredCore A r)
variable (S : Finset (NontrivialMark C))

theorem coreGraph_le_graphWithMarks : C.graph ≤ graphWithMarks C S := by
  intro u v huv
  exact (graphWithMarks_adj C S u v).mpr (Or.inl ⟨huv.reachable,C.adjacent huv⟩)

theorem graphWithMarks_quotient [Finite A] :
    quotientGraph C.graph.connectedComponentMk (graphWithMarks C S) =
      selectedEdges (coreMarkLink C ∘ (Subtype.val : (↑S : Type) → NontrivialMark C)) := by
  ext a b
  rw [quotientGraph_adj_iff, selectedEdges, fromEdgeSet_adj]
  constructor
  · rintro ⟨hn,u,v,huv,hu,hv⟩
    rcases (graphWithMarks_adj C S u v).mp huv with ⟨hr,_⟩ | ⟨k,hk,hmem⟩
    · exact (hn (hu.symm.trans ((ConnectedComponent.sound hr).trans hv))).elim
    · refine ⟨⟨⟨k,hk⟩,?_⟩,hn⟩
      have h := coreMark_projection C k ⟨s(u,v),hmem⟩
      simpa [hu,hv] using h.symm
  · rintro ⟨⟨⟨k,hk⟩,he⟩,hn⟩
    have hpos : 0 < Nat.card (coreMarks C k) := lt_of_lt_of_le (by decide) k.property.2
    obtain ⟨e⟩ := (Nat.card_pos_iff.mp hpos).1
    rcases e with ⟨e, hmem⟩
    revert hmem
    refine Sym2.inductionOn e fun u v hmem => ?_
    have h := coreMark_projection C k ⟨s(u,v),hmem⟩
    have hp : s(C.graph.connectedComponentMk u,C.graph.connectedComponentMk v) = s(a,b) :=
      h.trans he
    have hAdj := (graphWithMarks_adj C S u v).mpr (Or.inr ⟨k,hk,hmem⟩)
    rcases Sym2.eq_iff.mp hp with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ⟨hn,u,v,hAdj,hu,hv⟩
    · exact ⟨hn,v,u,hAdj.symm,hv,hu⟩

noncomputable def markedComponentsEquiv [Finite A] :
    (graphWithMarks C S).ConnectedComponent ≃
      (selectedEdges (coreMarkLink C ∘ (Subtype.val : (↑S : Type) → NontrivialMark C))).ConnectedComponent := by
  let G := graphWithMarks C S
  have h : ∀ u v, C.graph.connectedComponentMk u = C.graph.connectedComponentMk v → G.Reachable u v :=
    fun _ _ he => (ConnectedComponent.exact he).mono (coreGraph_le_graphWithMarks C S)
  exact (projectedComponentsEquiv h Quot.mk_surjective).trans
    (Equiv.cast (congrArg (fun Q : SimpleGraph C.graph.ConnectedComponent => Q.ConnectedComponent)
      (graphWithMarks_quotient C S)))
end
end A355997
end
section
namespace A355997.Local

open SimpleGraph
theorem exists_component_label (n : ℕ) (es : List Edge) (k : ℕ) :
    k ∈ (components n es).toList ↔ ∃ v : Fin n, (components n es)[v.val]! = k := by
  constructor
  · intro hk
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hk
    have hin : i < n := by simpa [components_size] using hi
    refine ⟨⟨i,hin⟩,?_⟩
    rw [getElem!_pos _ _ ((components_size n es).symm ▸ hin)]
    exact he
  · rintro ⟨v,hv⟩
    have hin : v.val < (components n es).size := (components_size n es).symm ▸ v.isLt
    rw [getElem!_pos (components n es) v.val hin] at hv
    exact List.mem_iff_getElem.mpr ⟨v.val,by simpa using hin,hv⟩

noncomputable def componentLabelEquiv (n : ℕ) (es : List Edge)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (pairGraph n es).ConnectedComponent ≃ (↑(components n es).toList.toFinset : Type) := by
  let f (v : Fin n) : ↑(components n es).toList.toFinset :=
    ⟨(components n es)[v.val]!,List.mem_toFinset.mpr ((exists_component_label n es _).mpr ⟨v,rfl⟩)⟩
  let g : (pairGraph n es).ConnectedComponent → (↑(components n es).toList.toFinset : Type) :=
    Quot.lift f fun u v h => Subtype.ext ((components_eq_iff n es he u v).mpr h)
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · refine ConnectedComponent.ind₂ ?_
    intro u v h
    exact ConnectedComponent.sound ((components_eq_iff n es he u v).mp
      (congrArg Subtype.val h))
  · rintro ⟨k,hk⟩
    obtain ⟨v,hv⟩ := (exists_component_label n es k).mp (List.mem_toFinset.mp hk)
    exact ⟨(pairGraph n es).connectedComponentMk v,Subtype.ext hv⟩

theorem natCard_components (n : ℕ) (es : List Edge)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Nat.card (pairGraph n es).ConnectedComponent = (components n es).toList.dedup.length := by
  rw [Nat.card_congr (componentLabelEquiv n es he), Nat.card_eq_fintype_card, Fintype.card_coe]
  have h : (components n es).toList.dedup.toFinset = (components n es).toList.toFinset := by
    ext i
    simp
  rw [← h]
  exact List.toFinset_card_of_nodup (List.nodup_dedup _)

theorem edge_card_add_component_card_ge {V : Type} [Finite V] (G : SimpleGraph V) :
    Nat.card V ≤ Nat.card G.edgeSet + Nat.card G.ConnectedComponent := by
  obtain ⟨K, hle, hK, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hc : Nat.card K.ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr (Quot.congrRight (fun u v => by rw [hreach]))
  have hk := forest_edge_card hK
  rw [hc] at hk
  have hE : Nat.card K.edgeSet ≤ Nat.card G.edgeSet :=
    Nat.card_le_card_of_injective (Set.inclusion (edgeSet_mono hle))
      (Set.inclusion_injective _)
  omega

theorem pairGraph_dedup (n : ℕ) (es : List Edge) :
    pairGraph n es.dedup = pairGraph n es := by
  ext u v
  simp [pairGraph_adj_iff]

theorem forest_by_count_iff (n : ℕ) (es : List Edge)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    es.length + (components n es).toList.dedup.length = n ↔
       es.Nodup ∧ (pairGraph n es).IsAcyclic := by
  have hb (e : Edge) (hm : e ∈ es) : e.1 < n ∧ e.2 < n := ⟨(he e hm).1.trans (he e hm).2,(he e hm).2⟩
  rw [← natCard_components n es hb]
  have heq : Nat.card (pairGraph n es).edgeSet = es.dedup.length := by
    rw [← pairGraph_dedup n es, card_pairGraph_edges n es.dedup (List.nodup_dedup _)]
    exact fun e hm => he e (List.mem_dedup.mp hm)
  have hnd : es.dedup.length ≤ es.length := (List.dedup_sublist _).length_le
  constructor
  · intro h
    have hle := edge_card_add_component_card_ge (pairGraph n es)
    rw [heq,Nat.card_fin] at hle
    have hlen : es.dedup.length = es.length := by omega
    have hs := (List.dedup_sublist es).eq_of_length hlen
    refine ⟨hs ▸ List.nodup_dedup _, isAcyclic_of_edges_add_components (G := pairGraph n es) ?_⟩
    rwa [heq, hlen,Nat.card_fin]
  · rintro ⟨hn,ha⟩
    rw [← card_pairGraph_edges n es hn he]
    simpa [Nat.card_fin] using forest_edge_card ha
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
section

variable (t : ℕ) (J : List Link)

def groupEdges : List Edge := J.map (fun e => (e.src,e.dst))

def groupLabel : Fin t → ℕ := fun i => (components t (groupEdges J))[i.val]!

def groupAt (k : ℕ) : List ℕ :=
  (List.range t).filter (fun j => (components t (groupEdges J))[j]! == k)

def groupRepresentatives : List ℕ :=
  (List.range t).filter (fun i => (components t (groupEdges J))[i]! == i)

theorem localGroups_repr : localGroups t J = (groupRepresentatives t J).map (groupAt t J) := rfl

theorem groupRepresentatives_nodup : (groupRepresentatives t J).Nodup :=
  List.nodup_range.filter _

theorem groupRepresentatives_eq_labels (hb : ∀ e ∈ groupEdges J, e.1 < t ∧ e.2 < t) :
    (groupRepresentatives t J).toFinset = (components t (groupEdges J)).toList.toFinset := by
  ext k
  simp only [groupRepresentatives,List.mem_toFinset,List.mem_filter,List.mem_range,
    beq_iff_eq,exists_component_label]
  constructor
  · exact fun ⟨hk,hr⟩ => ⟨⟨k,hk⟩,hr⟩
  · rintro ⟨u,hu⟩
    have hf := components_bounds_fixed t (groupEdges J) hb u
    have hf2 := hf.2
    rw [hu] at hf2
    exact ⟨hu ▸ hf.1,hf2⟩

noncomputable def groupComponentEquiv (hb : ∀ e ∈ groupEdges J, e.1 < t ∧ e.2 < t) :
    (pairGraph t (groupEdges J)).ConnectedComponent ≃ {k : ℕ // k ∈ groupRepresentatives t J} :=
  (componentLabelEquiv t (groupEdges J) hb).trans
    ((Equiv.subtypeEquivRight (fun k => by
      rw [← groupRepresentatives_eq_labels t J hb,List.mem_toFinset])))

theorem groupComponentEquiv_mk (hb : ∀ e ∈ groupEdges J, e.1 < t ∧ e.2 < t) (u : Fin t) :
    (groupComponentEquiv t J hb ((pairGraph t (groupEdges J)).connectedComponentMk u)).val =
      groupLabel t J u := rfl

theorem groupAt_mem (hb : ∀ e ∈ groupEdges J, e.1 < t ∧ e.2 < t)
    (c : (pairGraph t (groupEdges J)).ConnectedComponent) (u : Fin t) :
    u.val ∈ groupAt t J (groupComponentEquiv t J hb c).val ↔
      (pairGraph t (groupEdges J)).connectedComponentMk u = c := by
  simp only [groupAt,List.mem_filter,List.mem_range,u.isLt,true_and,beq_iff_eq]
  change groupLabel t J u = (groupComponentEquiv t J hb c).val ↔ _
  rw [← groupComponentEquiv_mk t J hb u]
  exact ⟨fun h => (groupComponentEquiv t J hb).injective (Subtype.ext h),
    fun h => congrArg (fun c => (groupComponentEquiv t J hb c).val) h⟩

theorem groupAt_nodup (k : ℕ) : (groupAt t J k).Nodup := List.nodup_range.filter _
end
end A355997.Local
end
section
namespace A355997

def quotientMarks {A : Type} {r : ℕ} (C : AnchoredCore A r) (S : Finset (NontrivialMark C)) :
    SimpleGraph C.graph.ConnectedComponent :=
  selectedEdges (coreMarkLink C ∘ (Subtype.val : (↑S : Type) → NontrivialMark C))
end A355997
namespace A355997.Local

open SimpleGraph
open scoped Classical
section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)
variable {C : AnchoredCore (Fin n) r}
variable (e : ProfileChart (fullPieceEmbedding (n := n) hr hp) C)
variable (h : ∀ b : fullPieceIndex n ps, Nonempty (FullPieceVertex b))
variable (F : List Link) (hF : F ⊆ links r ps)

theorem chartLink_quotient_adj (u v : fullPieceIndex n ps) :
    (quotientMarks C (chartLinks hr hp e h F hF)).Adj
      (profileChartBlocks C (fullPieceEmbedding hr hp) e h u)
      (profileChartBlocks C (fullPieceEmbedding hr hp) e h v) ↔
    u ≠ v ∧ ∃ l : {l // l ∈ F},
      s(u,v) = s(.inl (linkData (r := r) ⟨l.val,hF l.property⟩).i,
        .inl (linkData (r := r) ⟨l.val,hF l.property⟩).j) := by
  let q := profileChartBlocks C (fullPieceEmbedding hr hp) e h
  have hinj := Sym2.map.injective q.injective
  rw [quotientMarks,selectedEdges,fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨⟨m,hm⟩,he⟩,hne⟩
    obtain ⟨l,hl⟩ := (mem_chartLinks hr hp e h hF m).mp hm
    refine ⟨fun he => hne (congrArg q he),l,?_⟩
    apply hinj
    have hx := chartLink_components hr hp e h ⟨l.val,hF l.property⟩
    change coreMarkLink C m = s(q u,q v) at he
    change s(q u,q v) = s(q (.inl (linkData (r := r) ⟨l.val,hF l.property⟩).i),
      q (.inl (linkData (r := r) ⟨l.val,hF l.property⟩).j))
    exact ((congrArg (coreMarkLink C) hl).trans he).symm.trans hx
  · rintro ⟨hne,l,he⟩
    let m := chartLinkEquiv hr hp e h ⟨l.val,hF l.property⟩
    refine ⟨⟨⟨m,(mem_chartLinks hr hp e h hF m).mpr ⟨l,rfl⟩⟩,?_⟩,q.injective.ne hne⟩
    change coreMarkLink C m = s(q u,q v)
    have hx := chartLink_components hr hp e h ⟨l.val,hF l.property⟩
    exact hx.trans (congrArg (Sym2.map q) he).symm

noncomputable def profileQuotientIso :
    withIsolates (W := Fin (n-(ps.map (·.shape.length)).sum))
      (pairGraph ps.length (groupEdges F)) ≃g
      quotientMarks C (chartLinks hr hp e h F hF) where
  toEquiv := profileChartBlocks C (fullPieceEmbedding hr hp) e h
  map_rel_iff' := by
    intro u v
    refine (chartLink_quotient_adj hr hp e h F hF (show fullPieceIndex n ps from u)
      (show fullPieceIndex n ps from v)).trans ?_
    cases u with
    | inr u =>
      constructor
      · rintro ⟨_,l,he⟩
        rcases Sym2.eq_iff.mp he with ⟨hu,_⟩ | ⟨hu,_⟩ <;> cases hu
      · cases v <;> intro hA <;> cases hA
    | inl u =>
      cases v with
      | inr v =>
        constructor
        · rintro ⟨_,l,he⟩
          rcases Sym2.eq_iff.mp he with ⟨_,hv⟩ | ⟨_,hv⟩ <;> cases hv
        · intro hA
          cases hA
      | inl v =>
        change _ ↔ (pairGraph ps.length (groupEdges F)).Adj u v
        rw [pairGraph_adj_iff]
        constructor
        · rintro ⟨hne,l,he⟩
          let d := linkData (r := r) ⟨l.val,hF l.property⟩
          refine ⟨fun h => hne (congrArg Sum.inl h),?_⟩
          rcases Sym2.eq_iff.mp he with ⟨hu,hv⟩ | ⟨hu,hv⟩
          · have hu' := Sum.inl.inj hu
            have hv' := Sum.inl.inj hv
            exact Or.inl (List.mem_map.mpr ⟨l.val,l.property,Prod.ext
              (d.src.trans (congrArg Fin.val hu').symm) (d.dst.trans (congrArg Fin.val hv').symm)⟩)
          · have hu' := Sum.inl.inj hu
            have hv' := Sum.inl.inj hv
            exact Or.inr (List.mem_map.mpr ⟨l.val,l.property,Prod.ext
              (d.src.trans (congrArg Fin.val hv').symm) (d.dst.trans (congrArg Fin.val hu').symm)⟩)
        · rintro ⟨hne,hm | hm⟩
          · obtain ⟨l,hl,he⟩ := List.mem_map.mp hm
            let d := linkData (r := r) ⟨l,hF hl⟩
            have hi : u = d.i := Fin.ext ((Prod.mk.inj he).1.symm.trans d.src)
            have hj : v = d.j := Fin.ext ((Prod.mk.inj he).2.symm.trans d.dst)
            exact ⟨fun he => hne (Sum.inl.inj he),⟨l,hl⟩,
              Sym2.eq_iff.mpr (Or.inl ⟨congrArg Sum.inl hi,congrArg Sum.inl hj⟩)⟩
          · obtain ⟨l,hl,he⟩ := List.mem_map.mp hm
            let d := linkData (r := r) ⟨l,hF hl⟩
            have hi : v = d.i := Fin.ext ((Prod.mk.inj he).1.symm.trans d.src)
            have hj : u = d.j := Fin.ext ((Prod.mk.inj he).2.symm.trans d.dst)
            exact ⟨fun he => hne (Sum.inl.inj he),⟨l,hl⟩,
              Sym2.eq_iff.mpr (Or.inr ⟨congrArg Sum.inl hj,congrArg Sum.inl hi⟩)⟩
end
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open scoped BigOperators Classical
noncomputable def sigmaSubtypeProjEquiv {B : Type} (V : B → Type) (P : B → Prop) :
    {x : (Σ b : B, V b) // P x.1} ≃ (Σ b : {b // P b}, V b.val) where
  toFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
  invFun x := ⟨⟨x.1.val,x.2⟩,x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem listMapSum_eq_sum_toFinset {A M : Type} [DecidableEq A] [AddCommMonoid M]
    (l : List A) (h : l.Nodup) (f : A → M) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  simp [Finset.sum, List.toFinset_val, List.dedup_eq_self.mpr h]

theorem listMapProd_eq_prod_toFinset {A M : Type} [DecidableEq A] [CommMonoid M]
    (l : List A) (h : l.Nodup) (f : A → M) :
    (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
  simp [Finset.prod, List.toFinset_val, List.dedup_eq_self.mpr h]

theorem block_group_mass (ps : List Piece) (F : List Link)
    (hb : ∀ e ∈ groupEdges F, e.1 < ps.length ∧ e.2 < ps.length)
    (c : (pairGraph ps.length (groupEdges F)).ConnectedComponent) :
    Nat.card {v : (Σ i : Fin ps.length, Fin ps[i.val].shape.length) //
      (pairGraph ps.length (groupEdges F)).connectedComponentMk v.1 = c} =
      ((groupAt ps.length F (groupComponentEquiv ps.length F hb c).val).map
        (fun i => (ps.map (·.shape.length)).toArray[i]!)).sum := by
  classical
  let g := groupAt ps.length F (groupComponentEquiv ps.length F hb c).val
  let X := {i : Fin ps.length // (pairGraph ps.length (groupEdges F)).connectedComponentMk i = c}
  let e : X ≃ ↑(g.toFinset) := Equiv.ofBijective
    (fun i => ⟨i.val.val,List.mem_toFinset.mpr ((groupAt_mem ps.length F hb c i.val).mpr i.property)⟩)
    ⟨fun _ _ h => Subtype.ext (Fin.ext (congrArg Subtype.val h)), by
      rintro ⟨i,hi⟩
      have h' := List.mem_toFinset.mp hi
      let j : Fin ps.length := ⟨i,List.mem_range.mp (List.mem_filter.mp h').1⟩
      exact ⟨⟨j,(groupAt_mem ps.length F hb c j).mp h'⟩,rfl⟩⟩
  let V (i : Fin ps.length) := Fin ps[i.val].shape.length
  have hequiv : {v : (Σ i, V i) // (pairGraph ps.length (groupEdges F)).connectedComponentMk v.1 = c} ≃
      (Σ i : X, V i.val) :=
    sigmaSubtypeProjEquiv V (fun i => (pairGraph ps.length (groupEdges F)).connectedComponentMk i = c)
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [V, Fintype.card_fin]
  rw [listMapSum_eq_sum_toFinset g (groupAt_nodup _ _ _)]
  conv_rhs => rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv e (fun i : X => ps[i.val.val].shape.length)
    (fun j : ↑g.toFinset => (ps.map (·.shape.length)).toArray[j.val]!) (fun i => ?_)
  have hi : i.val.val < ((ps.map (·.shape.length)).toArray).size := by simp
  change ps[i.val.val].shape.length = (ps.map (·.shape.length)).toArray[i.val.val]!
  rw [getElem!_pos ((ps.map (·.shape.length)).toArray) i.val.val hi]
  simp

theorem mass_eq_component_mass (ps : List Piece) (F : List Link)
    (hb : ∀ e ∈ groupEdges F, e.1 < ps.length ∧ e.2 < ps.length) :
    mass ps F = ∏ c ∈ @Finset.univ ((pairGraph ps.length (groupEdges F)).ConnectedComponent)
      (Fintype.ofFinite _),
      Nat.card {v : (Σ i : Fin ps.length, Fin ps[i.val].shape.length) //
        (pairGraph ps.length (groupEdges F)).connectedComponentMk v.1 = c} := by
  classical
  let g (j : ℕ) := ((groupAt ps.length F j).map (fun i => (ps.map (·.shape.length)).toArray[i]!)).sum
  have H : mass ps F = ((groupRepresentatives ps.length F).map g).prod := by
    unfold mass
    dsimp only
    rw [localGroups_repr,List.map_map]
    rfl
  rw [H,listMapProd_eq_prod_toFinset _ (groupRepresentatives_nodup _ _),← Finset.prod_coe_sort]
  let e := (groupComponentEquiv ps.length F hb).trans (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
  let : Fintype (pairGraph ps.length (groupEdges F)).ConnectedComponent := Fintype.ofFinite _
  exact (Fintype.prod_equiv e
    (fun c => Nat.card {v : (Σ i : Fin ps.length, Fin ps[i.val].shape.length) //
      (pairGraph ps.length (groupEdges F)).connectedComponentMk v.1 = c})
    (fun j => g j.val) (fun c => block_group_mass ps F hb c)).symm
end A355997.Local
end
section
namespace A355997

open SimpleGraph
open scoped Classical BigOperators
theorem markedComponentsEquiv_mk {A : Type} [Finite A] {r : ℕ} (C : AnchoredCore A r)
    (s : Finset (NontrivialMark C)) (a : A) :
    markedComponentsEquiv C s ((graphWithMarks C s).connectedComponentMk a) =
      (quotientMarks C s).connectedComponentMk (C.graph.connectedComponentMk a) := by
  unfold markedComponentsEquiv
  change Equiv.cast (congrArg (fun Q : SimpleGraph C.graph.ConnectedComponent => Q.ConnectedComponent)
    (graphWithMarks_quotient C s))
    ((quotientGraph C.graph.connectedComponentMk (graphWithMarks C s)).connectedComponentMk
      (C.graph.connectedComponentMk a)) = _
  have h (Q R : SimpleGraph C.graph.ConnectedComponent) (he : Q = R)
      (x : C.graph.ConnectedComponent) :
      Equiv.cast (congrArg (fun Q : SimpleGraph C.graph.ConnectedComponent => Q.ConnectedComponent) he)
        (Q.connectedComponentMk x) = R.connectedComponentMk x := by
    cases he
    rfl
  exact h _ _ (graphWithMarks_quotient C s) _
end A355997
namespace A355997.Local

open SimpleGraph
open scoped Classical BigOperators
section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)
variable {C : AnchoredCore (Fin n) r}
variable (e : ProfileChart (fullPieceEmbedding (n := n) hr hp) C)
variable (h : ∀ b : fullPieceIndex n ps, Nonempty (FullPieceVertex b))
variable (F : List Link) (hF : F ⊆ links r ps)

abbrev IsolateIndex := Fin (n-(ps.map (·.shape.length)).sum)

noncomputable abbrev ChartQuotient := quotientMarks C (chartLinks hr hp e h F hF)

noncomputable abbrev ChartMatched := graphWithMarks C (chartLinks hr hp e h F hF)

noncomputable def chartQuotientComponents :
    (ChartQuotient hr hp e h F hF).ConnectedComponent ≃
      (pairGraph ps.length (groupEdges F)).ConnectedComponent ⊕ IsolateIndex (n := n) (ps := ps) :=
  (profileQuotientIso hr hp e h F hF).connectedComponentEquiv.symm.trans (withIsolatesComponentsEquiv _)

noncomputable def chartMatchedComponents :
    (ChartMatched hr hp e h F hF).ConnectedComponent ≃
      (pairGraph ps.length (groupEdges F)).ConnectedComponent ⊕ IsolateIndex (n := n) (ps := ps) :=
  (markedComponentsEquiv C (chartLinks hr hp e h F hF)).trans (chartQuotientComponents hr hp e h F hF)

def profileProjection : fullPieceIndex n ps →
    (pairGraph ps.length (groupEdges F)).ConnectedComponent ⊕ IsolateIndex (n := n) (ps := ps) :=
  Sum.elim (Sum.inl ∘ (pairGraph ps.length (groupEdges F)).connectedComponentMk) Sum.inr

theorem chartQuotientComponents_mk (b : fullPieceIndex n ps) (u : FullPieceVertex b) :
    chartQuotientComponents hr hp e h F hF
      ((ChartQuotient hr hp e h F hF).connectedComponentMk (C.graph.connectedComponentMk (e.val ⟨b,u⟩))) =
      profileProjection F b := by
  have he := profileChartBlocks_mk C (fullPieceEmbedding hr hp) e h b u
  rw [← he]
  let φ := profileQuotientIso hr hp e h F hF
  change (withIsolatesComponentsEquiv (pairGraph ps.length (groupEdges F)))
    (φ.connectedComponentEquiv.symm
      ((ChartQuotient hr hp e h F hF).connectedComponentMk (φ b))) = _
  rw [show (ChartQuotient hr hp e h F hF).connectedComponentMk (φ b) =
    φ.connectedComponentEquiv ((withIsolates (W := IsolateIndex (n := n) (ps := ps))
      (pairGraph ps.length (groupEdges F))).connectedComponentMk b) from rfl,
    Equiv.symm_apply_apply]
  rfl

theorem chartMatchedComponents_mk (b : fullPieceIndex n ps) (u : FullPieceVertex b) :
    chartMatchedComponents hr hp e h F hF
      ((ChartMatched hr hp e h F hF).connectedComponentMk (e.val ⟨b,u⟩)) =
      profileProjection F b := by
  change chartQuotientComponents hr hp e h F hF
    (markedComponentsEquiv C (chartLinks hr hp e h F hF)
      ((ChartMatched hr hp e h F hF).connectedComponentMk (e.val ⟨b,u⟩))) = _
  exact (congrArg (chartQuotientComponents hr hp e h F hF)
    (markedComponentsEquiv_mk C (chartLinks hr hp e h F hF) (e.val ⟨b,u⟩))).trans
    (chartQuotientComponents_mk hr hp e h F hF b u)

noncomputable def chartQuotientFiberEquiv (c : (ChartQuotient hr hp e h F hF).ConnectedComponent) :
    {v : Fin n // (ChartQuotient hr hp e h F hF).connectedComponentMk (C.graph.connectedComponentMk v) = c} ≃
    {v : (Σ b : fullPieceIndex n ps, FullPieceVertex b) //
      profileProjection F v.1 = chartQuotientComponents hr hp e h F hF c} :=
  (Equiv.subtypeEquiv e.val fun v => by
    rw [← chartQuotientComponents_mk hr hp e h F hF v.1 v.2]
    exact (chartQuotientComponents hr hp e h F hF).injective.eq_iff).symm

noncomputable def chartMatchedFiberEquiv (c : (ChartMatched hr hp e h F hF).ConnectedComponent) :
    c ≃ {v : (Σ b : fullPieceIndex n ps, FullPieceVertex b) //
      profileProjection F v.1 = chartMatchedComponents hr hp e h F hF c} :=
  (Equiv.subtypeEquiv e.val fun v => by
    rw [← chartMatchedComponents_mk hr hp e h F hF v.1 v.2]
    exact (chartMatchedComponents hr hp e h F hF).injective.eq_iff).symm
end
section

variable {n : ℕ} {ps : List Piece} (F : List Link)

abbrev ActiveVertex := Σ i : Fin ps.length, Fin ps[i.val].shape.length

noncomputable def profileFiberActive (c : (pairGraph ps.length (groupEdges F)).ConnectedComponent) :
    {v : (Σ b : fullPieceIndex n ps, FullPieceVertex b) // profileProjection F v.1 = .inl c} ≃
      {v : ActiveVertex (ps := ps) // (pairGraph ps.length (groupEdges F)).connectedComponentMk v.1 = c} where
  toFun x := match x with
    | ⟨⟨.inl i,u⟩,hi⟩ => ⟨⟨i,u⟩,Sum.inl.inj hi⟩
    | ⟨⟨.inr _,_⟩,hi⟩ => False.elim (by cases hi)
  invFun x := ⟨⟨.inl x.val.1,x.val.2⟩,congrArg Sum.inl x.property⟩
  left_inv := by
    rintro (⟨⟨i,u⟩,hh⟩)
    cases i with
    | inl i => rfl
    | inr i => cases hh
  right_inv _ := rfl

abbrev profileFiberIsolate_unique (i : IsolateIndex (n := n) (ps := ps)) :
    Unique {v : (Σ b : fullPieceIndex n ps, FullPieceVertex b) // profileProjection F v.1 = .inr i} := by
  let z : FullPieceVertex (Sum.inr i : fullPieceIndex n ps) := ⟨0, Nat.zero_lt_succ 0⟩
  refine ⟨⟨⟨⟨.inr i,z⟩,rfl⟩⟩,?_⟩
  rintro ⟨⟨j,u⟩,hj⟩
  cases j with
  | inl j => cases hj
  | inr j =>
    have he : j = i := Sum.inr.inj hj
    subst j
    have hz : u = z := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    exact Subtype.ext (congrArg (Sigma.mk (Sum.inr i : fullPieceIndex n ps)) hz)
end
end A355997.Local
end
section
namespace A355997.Local

abbrev CellName := ℕ × ℕ
abbrev CellEdge := CellName × CellName

def blockCellNames (ps : List Piece) (group : List ℕ) : List CellName :=
  group.flatMap fun i =>
    (List.range ((ps[i]?.map (fun p : Piece => p.shape.length)).getD 0)).map fun j => (i,j)

def innerCellEdges (ps : List Piece) (group : List ℕ) : List CellEdge :=
  group.flatMap fun i =>
    ((ps[i]?.map (·.edges)).getD []).map fun (a,b) => ((i,a),(i,b))

def crossCellEdges (J : List Link) (group : List ℕ) : List CellEdge :=
  (J.filter (fun e => group.contains e.src)).flatMap fun e =>
    e.matching.map fun (a,b) => ((e.src,a),(e.dst,b))

def blockIndexedEdges (ps : List Piece) (F : List Link) (group : List ℕ) : ℕ × List Edge :=
  let a := (ps.map (fun p => (p.shape.length, p.edges))).toArray
  let start := Array.replicate ps.length 0
  let (offset, size) := group.foldl
    (fun (offset, number) i => (offset.set! i number, number + a[i]!.1)) (start, 0)
  let inner := group.flatMap fun i =>
    a[i]!.2.map fun (x, y) => (offset[i]! + x, offset[i]! + y)
  let cross := (F.filter fun e => group.contains e.src).flatMap fun e =>
    e.matching.map fun (x, y) => (offset[e.src]! + x, offset[e.dst]! + y)
  (size, inner ++ cross)

def blockNamesCertificate (ps : List Piece) (J : List Link) (group : List ℕ) : Bool :=
  let names := blockCellNames ps group
  let input := blockIndexedEdges ps J group
  names.length == input.1 &&
    decide names.Nodup &&
    (input.2.map fun (u,v) => (names[u]!,names[v]!)) == innerCellEdges ps group ++ crossCellEdges J group

def allBlockNamesCertificate (r : ℕ) : Bool :=
  (pieceMultisets (r + 3) (shapes r) (r + 3)).all fun ps =>
    let n := ((targets r).map (multiplicities ps)).sum
    n == 0 ||
    (linkForests (links r ps) (List.range ps.length).toArray).all fun F =>
      (subsets F).all fun J =>
        (localGroups ps.length J).all (blockNamesCertificate ps J)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem allBlockNamesCertificate_holds (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ 3) :
    allBlockNamesCertificate r = true := by
  interval_cases r <;> decide +kernel
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
section

variable {X : Type} [DecidableEq X] (names : List X) (hn : names.Nodup)

def namedListGraph (edges : List (X × X)) : SimpleGraph {x : X // x ∈ names} :=
  fromEdgeSet {e | ∃ a b : {x : X // x ∈ names}, (a.val,b.val) ∈ edges ∧ e = s(a,b)}

omit [DecidableEq X] in
theorem namedListGraph_adj (edges : List (X × X)) (u v : {x : X // x ∈ names}) :
    (namedListGraph names edges).Adj u v ↔
      u ≠ v ∧ ((u.val,v.val) ∈ edges ∨ (v.val,u.val) ∈ edges) := by
  rw [namedListGraph,fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨a,b,h,he⟩,hne⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hne,Or.inl h⟩
    · exact ⟨hne,Or.inr h⟩
  · rintro ⟨hne,h | h⟩
    · exact ⟨⟨u,v,h,rfl⟩,hne⟩
    · exact ⟨⟨v,u,h,Sym2.eq_swap⟩,hne⟩

def namesEquiv {n : ℕ} (h : n = names.length) :
    Fin n ≃ {x : X // x ∈ names} :=
  (Fin.castOrderIso h).toEquiv.trans (List.Nodup.getEquiv names hn)

theorem namesEquiv_apply {n : ℕ} (h : n = names.length) (i : Fin n) :
    (namesEquiv names hn h i).val = names[i.val]'(h ▸ i.isLt) := rfl

noncomputable def pairGraphNamedIso [Inhabited X] {n : ℕ} (h : n = names.length)
    (es : List Edge) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    pairGraph n es ≃g namedListGraph names (es.map (fun (a,b) => (names[a]!,names[b]!))) := by
  let e := namesEquiv names hn h
  refine ⟨e,?_⟩
  intro u v
  have hi (u v : Fin n) :
      ((e u).val,(e v).val) ∈ es.map (fun (a,b) => (names[a]!,names[b]!)) ↔
        (u.val,v.val) ∈ es := by
    constructor
    · intro hm
      obtain ⟨⟨a,b⟩,ha,he⟩ := List.mem_map.mp hm
      have ha' := (hb (a,b) ha).1
      have hb' := (hb (a,b) ha).2
      have h₁ : e ⟨a,ha'⟩ = e u := by
        apply Subtype.ext
        rw [show (e ⟨a,ha'⟩).val = names[a]'(h ▸ ha') from namesEquiv_apply names hn h _]
        exact (getElem!_pos names a (h ▸ ha')).symm.trans (Prod.mk.inj he).1
      have h₂ : e ⟨b,hb'⟩ = e v := by
        apply Subtype.ext
        rw [show (e ⟨b,hb'⟩).val = names[b]'(h ▸ hb') from namesEquiv_apply names hn h _]
        exact (getElem!_pos names b (h ▸ hb')).symm.trans (Prod.mk.inj he).2
      have he' : (a,b) = (u.val,v.val) := Prod.ext (congrArg Fin.val (e.injective h₁))
        (congrArg Fin.val (e.injective h₂))
      exact he' ▸ ha
    · intro hm
      exact List.mem_map.mpr ⟨(u.val,v.val),hm,Prod.ext
        ((getElem!_pos names u.val (h ▸ u.isLt)).trans (namesEquiv_apply names hn h u).symm)
        ((getElem!_pos names v.val (h ▸ v.isLt)).trans (namesEquiv_apply names hn h v).symm)⟩
  rw [namedListGraph_adj,pairGraph_adj_iff,hi,hi]
  exact and_congr_left' (not_congr e.injective.eq_iff)
end
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {n : ℕ} {ps : List Piece}

def namedProfileEdges (ps : List Piece) (F : List Link) : List CellEdge :=
  innerCellEdges ps (List.range ps.length) ++ crossCellEdges F (List.range ps.length)

theorem mem_innerCellEdges_full {ps : List Piece} {i j a b : ℕ} :
    ((i,a),(j,b)) ∈ innerCellEdges ps (List.range ps.length) ↔
      ∃ hi : i < ps.length, i = j ∧ (a,b) ∈ ps[i].edges := by
  unfold innerCellEdges
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,x,y,h,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    exact ⟨hk,rfl,by simpa [List.getElem?_eq_getElem hk] using h⟩
  · rintro ⟨hi,rfl,hm⟩
    exact ⟨i,hi,a,b,by simpa [List.getElem?_eq_getElem hi] using hm,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem mem_crossCellEdges_full {ps : List Piece} {F : List Link} {i j a b : ℕ}
    (hF : ∀ l ∈ F, l.src < ps.length) :
    ((i,a),(j,b)) ∈ crossCellEdges F (List.range ps.length) ↔
      ∃ l ∈ F, l.src = i ∧ l.dst = j ∧ (a,b) ∈ l.matching := by
  unfold crossCellEdges
  simp only [List.mem_flatMap,List.mem_filter,List.contains_iff_mem,List.mem_range,
    List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨l,⟨h,_⟩,u,v,hm,⟨h₁,rfl⟩,⟨h₂,rfl⟩⟩
    exact ⟨l,h,h₁,h₂,hm⟩
  · rintro ⟨l,h,h₁,h₂,hm⟩
    exact ⟨l,⟨h,hF l h⟩,a,b,hm,⟨h₁,rfl⟩,⟨h₂,rfl⟩⟩
section

variable {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)

include hr in
theorem piece_edges_adj {p : Piece} (h : p ∈ shapes r)
    (u v : Fin p.shape.length) :
    (cubeGraph r).Adj (shapePoint r p.shape u) (shapePoint r p.shape v) ↔
      (u.val,v.val) ∈ p.edges ∨ (v.val,u.val) ∈ p.edges := by
  have hfields := shapeFieldsCertificate_holds r hr.1 hr.2
  simp only [shapeFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hfields
  have he := hfields.2 p h
  have hs : p.shape.Sublist (List.range (2^r)) := he.1.1.1.1.1
  have hf : p.edges = (shapeEdges r p.shape).map Prod.fst := he.1.1.2
  rw [hf, ← show (pairGraph p.shape.length ((shapeEdges r p.shape).map Prod.fst)).Adj u v ↔
     (cubeGraph r).Adj (shapePoint r p.shape u) (shapePoint r p.shape v) from
       congrArg (fun g : SimpleGraph _ => g.Adj u v) (shapeGraph_eq hr
         (fun x hx => List.mem_range.mp (hs.subset hx))) |>.to_iff]
  rw [pairGraph_adj_iff]
  refine and_iff_right_of_imp ?_
  intro hUV hneq
  subst v
  rcases hUV with hh | hh <;>
    obtain ⟨⟨⟨a,b⟩,j⟩,hj,he⟩ := List.mem_map.mp hh <;>
    have hlt := (mem_shapeEdges.mp hj).1 <;>
    have ha := (Prod.mk.inj he).1 <;> have hb := (Prod.mk.inj he).2 <;> omega

theorem activeInnerEdges_iff (i j : Fin ps.length) (u : Fin ps[i.val].shape.length)
    (v : Fin ps[j.val].shape.length) :
    ((Sum.inl i : fullPieceIndex n ps) = Sum.inl j ∧
      (cubeGraph r).Adj (fullPieceEmbedding (n := n) hr hp (.inl i) u)
        (fullPieceEmbedding (n := n) hr hp (.inl j) v)) ↔
      ((i.val,u.val),(j.val,v.val)) ∈ innerCellEdges ps (List.range ps.length) ∨
      ((j.val,v.val),(i.val,u.val)) ∈ innerCellEdges ps (List.range ps.length) := by
  rw [mem_innerCellEdges_full,mem_innerCellEdges_full]
  by_cases h : i = j
  · subst j
    have hi := piece_edges_adj hr (hp (List.getElem_mem i.isLt)) u v
    constructor
    · rintro ⟨_,hh⟩
      exact (hi.mp hh).imp (fun h => ⟨i.isLt,rfl,h⟩) (fun h => ⟨i.isLt,rfl,h⟩)
    · rintro (⟨_,_,h⟩ | ⟨_,_,h⟩)
      · exact ⟨rfl,hi.mpr (Or.inl h)⟩
      · exact ⟨rfl,hi.mpr (Or.inr h)⟩
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp [h,hn,Ne.symm hn]

variable {C : AnchoredCore (Fin n) r}
variable (e : ProfileChart (fullPieceEmbedding hr hp) C)
variable (h : ∀ b : fullPieceIndex n ps, Nonempty (FullPieceVertex b))

theorem activeCrossEdges_iff {F : List Link} (hF : F ⊆ links r ps)
    (i j : Fin ps.length) (u : Fin ps[i.val].shape.length)
    (v : Fin ps[j.val].shape.length) :
    (∃ l : {l // l ∈ F}, s(e.val ⟨.inl i,u⟩,e.val ⟨.inl j,v⟩) ∈
        coreMarks C (chartLinkEquiv hr hp e h ⟨l.val,hF l.property⟩)) ↔
      ((i.val,u.val),(j.val,v.val)) ∈ crossCellEdges F (List.range ps.length) ∨
      ((j.val,v.val),(i.val,u.val)) ∈ crossCellEdges F (List.range ps.length) := by
  have hf (l : Link) (hl : l ∈ F) : l.src < ps.length := by
    let d := linkData (r := r) ⟨l,hF hl⟩
    rw [d.src]
    exact d.i.isLt
  rw [mem_crossCellEdges_full hf,mem_crossCellEdges_full hf]
  constructor
  · rintro ⟨⟨l,hl⟩,hm⟩
    let l' : {l : Link // l ∈ links r ps} := ⟨l,hF hl⟩
    let d := linkData l'
    rcases (chartLink_matching_iff hr hp e h (a := .inl i) (b := .inl j) u v l').mp hm with
      ⟨hi,hj,hmatch⟩ | ⟨hi,hj,hmatch⟩
    · have hi' : i = d.i := Sum.inl.inj hi
      have hj' : j = d.j := Sum.inl.inj hj
      subst i
      subst j
      exact Or.inl ⟨l,hl,d.src,d.dst,hmatch⟩
    · have hi' : i = d.j := Sum.inl.inj hi
      have hj' : j = d.i := Sum.inl.inj hj
      subst i
      subst j
      exact Or.inr ⟨l,hl,d.src,d.dst,hmatch⟩
  · rintro (⟨l,hl,hi,hj,hm⟩ | ⟨l,hl,hi,hj,hm⟩)
    · let l' : {l : Link // l ∈ links r ps} := ⟨l,hF hl⟩
      let d := linkData l'
      have hi' : i = d.i := Fin.ext (hi.symm.trans d.src)
      have hj' : j = d.j := Fin.ext (hj.symm.trans d.dst)
      subst i
      subst j
      exact ⟨⟨l,hl⟩,(chartLink_matching hr hp e h l' u v).mpr hm⟩
    · let l' : {l : Link // l ∈ links r ps} := ⟨l,hF hl⟩
      let d := linkData l'
      have hj' : j = d.i := Fin.ext (hi.symm.trans d.src)
      have hi' : i = d.j := Fin.ext (hj.symm.trans d.dst)
      subst i
      subst j
      rw [Sym2.eq_swap]
      exact ⟨⟨l,hl⟩,(chartLink_matching hr hp e h l' v u).mpr hm⟩

theorem chartVertexName_inj_active (i j : Fin ps.length)
    (u : Fin ps[i.val].shape.length) (v : Fin ps[j.val].shape.length)
    (he : (i.val,u.val) = (j.val,v.val)) :
    (⟨.inl i,u⟩ : Σ b : fullPieceIndex n ps, FullPieceVertex b) = ⟨.inl j,v⟩ := by
  have hi : i = j := Fin.ext (congrArg Prod.fst he)
  subst j
  exact congrArg (Sigma.mk (Sum.inl i : fullPieceIndex n ps)) (Fin.ext (congrArg Prod.snd he))
end
end
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open scoped Classical
section

variable {ps : List Piece} {group : List ℕ}

theorem mem_blockCellNames {i u : ℕ} :
    (i,u) ∈ blockCellNames ps group ↔
      ∃ hi : i < ps.length, i ∈ group ∧ u < ps[i].shape.length := by
  unfold blockCellNames
  simp only [List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,v,hv,rfl,rfl⟩
    by_cases hi : j < ps.length
    · exact ⟨hi,hj,by simpa [List.getElem?_eq_getElem hi] using hv⟩
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at hv
  · rintro ⟨hi,hg,hu⟩
    exact ⟨i,hg,u,by simpa [List.getElem?_eq_getElem hi] using hu,rfl,rfl⟩

theorem mem_innerCellEdges {i j a b : ℕ} :
    ((i,a),(j,b)) ∈ innerCellEdges ps group ↔
      ∃ hi : i < ps.length, i ∈ group ∧ i = j ∧ (a,b) ∈ ps[i].edges := by
  unfold innerCellEdges
  simp only [List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,u,v,hm,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    by_cases hi : k < ps.length
    · exact ⟨hi,hk,rfl,by simpa [List.getElem?_eq_getElem hi] using hm⟩
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at hm
  · rintro ⟨hi,hm,rfl,hE⟩
    exact ⟨i,hm,a,b,by simpa [List.getElem?_eq_getElem hi] using hE,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem mem_crossCellEdges {J : List Link} {i j a b : ℕ} :
    ((i,a),(j,b)) ∈ crossCellEdges J group ↔
      i ∈ group ∧ ∃ l ∈ J, l.src = i ∧ l.dst = j ∧ (a,b) ∈ l.matching := by
  unfold crossCellEdges
  simp only [List.mem_flatMap,List.mem_filter,List.contains_iff_mem,List.mem_map,Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨l,⟨hl,hh⟩,u,v,hm,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    exact ⟨hh,l,hl,rfl,rfl,hm⟩
  · rintro ⟨hi,l,hl,rfl,rfl,hm⟩
    exact ⟨l,⟨hl,hi⟩,a,b,hm,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem mem_namedProfileEdges_iff {J : List Link} {i j a b : ℕ}
    (hi : i ∈ group) (hB : group ⊆ List.range ps.length) :
    ((i,a),(j,b)) ∈ namedProfileEdges ps J ↔
      ((i,a),(j,b)) ∈ innerCellEdges ps group ++ crossCellEdges J group := by
  unfold namedProfileEdges
  rw [List.mem_append,List.mem_append,mem_innerCellEdges,mem_innerCellEdges,
    mem_crossCellEdges,mem_crossCellEdges]
  simp only [hi,hB hi,true_and]
end
section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)
variable {C : AnchoredCore (Fin n) r}
variable (e : ProfileChart (fullPieceEmbedding (n := n) hr hp) C)
variable (h : ∀ b : fullPieceIndex n ps, Nonempty (FullPieceVertex b))
variable (J : List Link) (hJ : J ⊆ links r ps)
variable (hb : ∀ d ∈ groupEdges J, d.1 < ps.length ∧ d.2 < ps.length)

noncomputable abbrev CompGroup (c : (pairGraph ps.length (groupEdges J)).ConnectedComponent) :=
  groupAt ps.length J (groupComponentEquiv ps.length J hb c).val

theorem compGroup_mem (c : (pairGraph ps.length (groupEdges J)).ConnectedComponent) :
    CompGroup J hb c ∈ localGroups ps.length J := by
  rw [localGroups_repr]
  exact List.mem_map.mpr ⟨_,(groupComponentEquiv ps.length J hb c).property,rfl⟩

theorem compGroup_subset (c : (pairGraph ps.length (groupEdges J)).ConnectedComponent) :
    CompGroup J hb c ⊆ List.range ps.length :=
  fun _ h => (List.mem_filter.mp h).1

def activeVertexName (v : ActiveVertex (ps := ps)) : CellName := (v.1.val,v.2.val)

theorem activeVertexName_inj : Function.Injective (activeVertexName (ps := ps)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ hE
  have h₁ : i = j := Fin.ext (congrArg Prod.fst hE)
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd hE))

noncomputable def activeComponentNames (c : (pairGraph ps.length (groupEdges J)).ConnectedComponent) :
    {v : ActiveVertex (ps := ps) // (pairGraph ps.length (groupEdges J)).connectedComponentMk v.1 = c} ≃
    {a : CellName // a ∈ blockCellNames ps (CompGroup J hb c)} :=
  Equiv.ofBijective
    (fun v => ⟨activeVertexName v.val,
      mem_blockCellNames.mpr ⟨v.val.1.isLt,
        (groupAt_mem ps.length J hb c v.val.1).mpr v.property,v.val.2.isLt⟩⟩)
    ⟨fun _ _ he => Subtype.ext (activeVertexName_inj (congrArg Subtype.val he)),
      by
        rintro ⟨⟨i,u⟩,hm⟩
        obtain ⟨hi,hg,hu⟩ := mem_blockCellNames.mp hm
        exact ⟨⟨⟨⟨i,hi⟩,⟨u,hu⟩⟩,(groupAt_mem ps.length J hb c ⟨i,hi⟩).mp hg⟩,rfl⟩⟩

noncomputable def profileBlockIso
    (c : (ChartMatched hr hp e h J hJ).ConnectedComponent)
    (b : (pairGraph ps.length (groupEdges J)).ConnectedComponent)
    (hc : chartMatchedComponents hr hp e h J hJ c = .inl b) :
    c.toSimpleGraph ≃g namedListGraph (blockCellNames ps (CompGroup J hb b))
      (innerCellEdges ps (CompGroup J hb b) ++ crossCellEdges J (CompGroup J hb b)) := by
  let ev₀ := (chartMatchedFiberEquiv hr hp e h J hJ c).trans (Equiv.subtypeEquivRight
    (fun v => show (profileProjection J v.1 = _) ↔ profileProjection J v.1 = .inl b from by rw [hc]))
  let ev₁ := (profileFiberActive (n := n) J b).trans (activeComponentNames J hb b)
  let ev := ev₀.trans ev₁
  refine ⟨ev,?_⟩
  intro x y
  obtain ⟨X,rfl⟩ := ev₀.symm.surjective x
  obtain ⟨Y,rfl⟩ := ev₀.symm.surjective y
  rw [namedListGraph_adj]
  rcases X with ⟨⟨(i | i),u⟩,hi⟩ <;> rcases Y with ⟨⟨(j | j),v⟩,hj⟩
  all_goals try { cases hi }; try { cases hj }
  have hi' : i.val ∈ CompGroup J hb b :=
    (groupAt_mem ps.length J hb b i).mpr (Sum.inl.inj hi)
  have hj' : j.val ∈ CompGroup J hb b :=
    (groupAt_mem ps.length J hb b j).mpr (Sum.inl.inj hj)
  have hiVal : ev (ev₀.symm ⟨⟨.inl i,u⟩,hi⟩) = ev₁ ⟨⟨.inl i,u⟩,hi⟩ := by
    simp only [ev,Equiv.trans_apply,Equiv.apply_symm_apply]
  have hjVal : ev (ev₀.symm ⟨⟨.inl j,v⟩,hj⟩) = ev₁ ⟨⟨.inl j,v⟩,hj⟩ := by
    simp only [ev,Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [hiVal,hjVal]
  have hne : ev₁ ⟨⟨.inl i,u⟩,hi⟩ ≠ ev₁ ⟨⟨.inl j,v⟩,hj⟩ ↔
      (i.val,u.val) ≠ (j.val,v.val) := not_congr Subtype.ext_iff
  rw [hne]
  change ((i.val,u.val) ≠ (j.val,v.val) ∧
    (((i.val,u.val),(j.val,v.val)) ∈ _ ∨ ((j.val,v.val),(i.val,u.val)) ∈ _)) ↔
    (ChartMatched hr hp e h J hJ).Adj (e.val ⟨.inl i,u⟩) (e.val ⟨.inl j,v⟩)
  rw [← mem_namedProfileEdges_iff hi' (compGroup_subset J hb b),
    ← mem_namedProfileEdges_iff hj' (compGroup_subset J hb b)]
  have he := (chartGraph_adj_iff hr hp e h hJ (.inl i) (.inl j) u v).trans
    (or_congr (activeInnerEdges_iff (n := n) hr hp i j u v) (activeCrossEdges_iff hr hp e h hJ i j u v))
  simp only [namedProfileEdges,List.mem_append]
  constructor
  · intro hE
    exact he.mpr (by tauto)
  · intro hA
    refine ⟨fun hEq => (ChartMatched hr hp e h J hJ).ne_of_adj hA
      (congrArg e.val (chartVertexName_inj_active (r := r) i j u v hEq)),?_⟩
    have hh := he.mp hA
    tauto
end
end A355997.Local
end
section
namespace A355997.Local

def pieceCostSet (r : ℕ) := pieceMultisets (r + 3) (shapes r) (r + 3)

def nontrivialTreeAssignments (r : ℕ) (ps : List Piece) : ℕ :=
  ((targets r).map (multiplicities ps)).sum

def forestsFor (r : ℕ) (ps : List Piece) : List (List Link) :=
  linkForests (links r ps) (List.range ps.length).toArray

theorem sum_list_swap {A B : Type} (as : List A) (bs : List B) (f : A → B → ℚ) :
    (as.map fun a => (bs.map (f a)).sum).sum =
      (bs.map fun b => (as.map fun a => f a b).sum).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [List.sum_map_add]

theorem sum_list_filter_ite {A : Type} (as : List A) (p : A → Bool) (f : A → ℚ) :
      ((as.filter p).map f).sum = (as.map fun a => if p a then f a else 0).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases h : p a = true <;> simp [h, ih]

theorem sum_list_select {A : Type} [DecidableEq A]
    (cs : List A) (hnd : cs.Nodup) {a : A} (hmem : a ∈ cs) (b : ℚ) :
    (cs.map fun c => if c = a then b else 0).sum = b := by
  have hs := sum_list_filter_ite cs (fun c => c == a) (fun _ => b)
  simp only [beq_iff_eq] at hs
  rw [← hs]
  have hset : (cs.filter (fun c => c == a)).toFinset = {a} := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq,Finset.mem_singleton]
    exact ⟨And.right, fun he => he.symm ▸ ⟨hmem,rfl⟩⟩
  have hndf := hnd.filter (fun c => c == a)
  have hlen : (cs.filter (fun c => c == a)).length = 1 := by
    rw [← List.toFinset_card_of_nodup hndf, hset, Finset.card_singleton]
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen
  rw [hx]
  simp

theorem rawTerm_linear (n r v e : ℕ) (c : ℚ) :
    rawTerm n r v e c = rawTerm n r v e 1 * c := by
  unfold rawTerm
  split_ifs <;> ring

theorem rawTerm_sum_list {A : Type} (n r v e : ℕ) (xs : List A) (f : A → ℚ) :
    rawTerm n r v e ((xs.map f).sum) =
      (xs.map (fun a => rawTerm n r v e (f a))).sum := by
  rw [rawTerm_linear n r v e ((xs.map f).sum), ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left (fun a _ => (rawTerm_linear n r v e (f a)).symm))

theorem rawTerm_inner_row (n r v e : ℕ) :
    rawTerm n r v e
        (((pieceCostSet r).map fun ps =>
          if nontrivialTreeAssignments r ps == 0 || v != r+3+ps.length then 0
          else (((forestsFor r ps).filter (fun F => F.length == e)).map
            (fun F => term r ps F (nontrivialTreeAssignments r ps))).sum).sum) =
      ((pieceCostSet r).map fun ps =>
        ((forestsFor r ps).map fun F =>
          if nontrivialTreeAssignments r ps != 0 ∧ v = r+3+ps.length ∧ F.length = e then
            rawTerm n r v e (term r ps F (nontrivialTreeAssignments r ps)) else 0).sum).sum := by
  rw [rawTerm_sum_list]
  congr 1
  apply List.map_congr_left
  intro ps _
  by_cases hc : nontrivialTreeAssignments r ps = 0
  · simp [hc, rawTerm]
  by_cases hv : v = r+3+ps.length
  · have hif : (nontrivialTreeAssignments r ps == 0 || v != r+3+ps.length) = false := by
      simp [hc,hv]
    rw [hif]
    simp only [Bool.false_eq_true, if_false]
    rw [rawTerm_sum_list, sum_list_filter_ite]
    simp [hc,hv]
  · simp [hc,hv,rawTerm]

theorem index_rawTerm_row (n r v : ℕ) :
    (((row r v).zipIdx).map fun (c,e) => rawTerm n r v e c).sum =
      ((List.range 6).map fun e =>
        ((pieceCostSet r).map fun ps =>
          ((forestsFor r ps).map fun F =>
            if nontrivialTreeAssignments r ps != 0 ∧ v = r+3+ps.length ∧ F.length = e then
              rawTerm n r v e (term r ps F (nontrivialTreeAssignments r ps)) else 0).sum).sum).sum := by
  unfold row
  rw [List.zipIdx_map, List.map_map]
  have hid : (List.range 6).zipIdx = (List.range 6).map (fun e => (e,e)) := by
    decide +kernel
  rw [hid,List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact rawTerm_inner_row n r v e

theorem index_rawTerm_piece (n r v : ℕ) (hs : ∀ ps ∈ pieceCostSet r,
    nontrivialTreeAssignments r ps ≠ 0 → ∀ F ∈ forestsFor r ps, F.length < 6) :
    (((row r v).zipIdx).map fun (c,e) => rawTerm n r v e c).sum =
      ((pieceCostSet r).map fun ps =>
        if nontrivialTreeAssignments r ps ≠ 0 ∧ v = r+3+ps.length then
          ((forestsFor r ps).map fun F =>
            rawTerm n r v F.length (term r ps F (nontrivialTreeAssignments r ps))).sum else 0).sum := by
  rw [index_rawTerm_row, sum_list_swap]
  congr 1
  apply List.map_congr_left
  intro ps hp
  rw [sum_list_swap]
  by_cases h : nontrivialTreeAssignments r ps ≠ 0 ∧ v = r+3+ps.length
  · rw [if_pos h]
    congr 1
    apply List.map_congr_left
    intro F hF
    have he : F.length ∈ List.range 6 := List.mem_range.mpr (hs ps hp h.1 F hF)
    convert sum_list_select (List.range 6) List.nodup_range he
      (rawTerm n r v F.length (term r ps F (nontrivialTreeAssignments r ps))) using 2
    apply List.map_congr_left
    intro e _
    by_cases heq : F.length = e
    · subst e
      simp [h.1,h.2]
    · have hne : e ≠ F.length := Ne.symm heq
      simp [h.1,h.2,heq,hne]
  · rw [if_neg h]
    have hz (F : List Link) :
        ((List.range 6).map fun e =>
          if nontrivialTreeAssignments r ps != 0 ∧ v = r+3+ps.length ∧ F.length = e then
            rawTerm n r v e (term r ps F (nontrivialTreeAssignments r ps)) else 0) =
          (List.range 6).map (fun _ => (0 : ℚ)) := by
      apply List.map_congr_left
      intro e _
      apply if_neg
      simp only [bne_iff_ne]
      exact fun he => h ⟨he.1,he.2.1⟩
    simp only [hz]
    simp

def profileSizes (r : ℕ) : List ℕ :=
  if r = 1 then [8] else if r = 2 then [7,8,9,10] else [7,8,9,10,11,12]

theorem profileSizes_nodup (r : ℕ) : (profileSizes r).Nodup := by
  unfold profileSizes
  split_ifs <;> decide +kernel

def profileSum (n r : ℕ) (ps : List Piece) : ℚ :=
  if nontrivialTreeAssignments r ps ≠ 0 then
    ((forestsFor r ps).map fun F =>
      rawTerm n r (r+3+ps.length) F.length (term r ps F (nontrivialTreeAssignments r ps))).sum
  else 0

theorem sum_rawTerm_rows (n r : ℕ)
    (hs : ∀ ps ∈ pieceCostSet r, nontrivialTreeAssignments r ps ≠ 0 →
      (r+3+ps.length) ∈ profileSizes r ∧ ∀ F ∈ forestsFor r ps, F.length < 6) :
    ((profileSizes r).map fun v => (((row r v).zipIdx).map
      fun (c,e) => rawTerm n r v e c).sum).sum =
      ((pieceCostSet r).map (profileSum n r)).sum := by
  have hindex (v : ℕ) := index_rawTerm_piece n r v (fun p hp h => (hs p hp h).2)
  simp_rw [hindex]
  rw [sum_list_swap]
  congr 1
  apply List.map_congr_left
  intro ps hp
  by_cases h : nontrivialTreeAssignments r ps = 0
  · simp [profileSum,h]
  rw [profileSum, if_pos h]
  have hc := (hs ps hp h).1
  have hm := sum_list_select (profileSizes r) (profileSizes_nodup r) hc
    (((forestsFor r ps).map fun F =>
      rawTerm n r (r+3+ps.length) F.length (term r ps F (nontrivialTreeAssignments r ps))).sum)
  rw [← hm]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases hv : v = r+3+ps.length <;> simp [h,hv]
end A355997.Local
end
section

open scoped BigOperators


open scoped BigOperators
namespace A355997.Local

theorem sum_ofFn_int {n : ℕ} (f : Fin n → ℤ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

def sparseDet : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, M => (List.ofFn fun j : Fin (n + 1) => 
      if M 0 j = 0 then 0
      else (-1 : ℤ) ^ j.val * M 0 j * sparseDet n (M.submatrix Fin.succ j.succAbove)).sum

theorem sparseDet_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    sparseDet n M = M.det := by
  induction n with
  | zero => simp [sparseDet]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero, sparseDet, sum_ofFn_int]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    split_ifs with h
    · simp [h]
    · rfl
end A355997.Local


open scoped BigOperators
namespace A355997.Local

open SimpleGraph
def adjBit (es : List Edge) (u v : ℕ) : Bool :=
  u != v && (es.contains (u,v) || es.contains (v,u))

def edgeGraph (n : ℕ) (es : List Edge) : SimpleGraph (Fin n) where
  Adj u v := adjBit es u.val v.val = true
  symm := ⟨fun u v h => by simpa [adjBit, ne_comm, or_comm] using h⟩
  loopless := ⟨fun u h => by simp [adjBit] at h⟩

instance edgeGraphDecidable (n : ℕ) (es : List Edge) :
    DecidableRel (edgeGraph n es).Adj :=
  fun u v => inferInstanceAs (Decidable (adjBit es u.val v.val = true))

def degreeFromEdges (n : ℕ) (es : List Edge) (i : ℕ) : ℕ :=
  ((List.range n).filter (adjBit es i)).length

def localLaplacian (n : ℕ) (es : List Edge) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
  Matrix.of fun i j =>
    if i = j then Int.ofNat (degreeFromEdges n es i.val)
    else if adjBit es i.val j.val then -1 else 0

def determinantTreeCount (n : ℕ) (es : List Edge) : ℤ :=
  sparseDet (n - 1) (localLaplacian n es)

def finNonlastEquiv (n : ℕ) : Fin n ≃ {v : Fin (n + 1) // v ≠ Fin.last n} where
  toFun v := ⟨v.castSucc, Fin.castSucc_ne_last v⟩
  invFun v := ⟨v.val.val, v.val.val_lt_last v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem degreeFromEdges_eq (n : ℕ) (es : List Edge) (v : Fin n) :
    degreeFromEdges n es v.val = (edgeGraph n es).degree v := by
  rw [← card_neighborSet_eq_degree]
  classical
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter fun w : Fin n => (edgeGraph n es).Adj v w).card =
      ((Finset.range n).filter fun w => adjBit es v.val w = true).card := by
    apply Finset.card_bij (fun (w : Fin n) _ => w.val)
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr w.isLt, (Finset.mem_filter.mp hw).2⟩
    · intro a _ b _ h
      exact Fin.ext h
    · intro w hw
      obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hw
      exact ⟨⟨w, Finset.mem_range.mp hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
  change degreeFromEdges n es v.val = (Finset.univ.filter fun w : Fin n => (edgeGraph n es).Adj v w).card
  rw [he]
  unfold degreeFromEdges
  rw [← List.toFinset_range, ← List.toFinset_filter]
  exact (List.toFinset_card_of_nodup ((List.nodup_range (n := n)).filter _)).symm

theorem determinantTreeCount_eq (n : ℕ) (es : List Edge) (hn : 0 < n) :
    (determinantTreeCount n es : ℚ) = Nat.card (SpanningTrees (edgeGraph n es)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he (i j : Fin k) :
      ((localLaplacian (k + 1) es) i j : ℚ) =
        reducedLaplacian (edgeGraph (k + 1) es) (Fin.last k)
          (finNonlastEquiv k i) (finNonlastEquiv k j) := by
    by_cases h : i = j
    · subst j
      simp [localLaplacian, reducedLaplacian, finNonlastEquiv]
      exact degreeFromEdges_eq (k + 1) es i.castSucc
    · have h' : finNonlastEquiv k i ≠ finNonlastEquiv k j :=
        (finNonlastEquiv k).injective.ne h
      simp only [localLaplacian, reducedLaplacian, Matrix.of_apply, if_neg h, if_neg h']
      change ((↑(if adjBit es i.val j.val = true then (-1 : ℤ) else 0)) : ℚ) =
        if adjBit es i.val j.val = true then -1 else 0
      split_ifs <;> norm_num
  rw [determinantTreeCount, sparseDet_eq_det]
  have hmap : (localLaplacian (k + 1) es).map (Int.castRingHom ℚ) =
      (reducedLaplacian (edgeGraph (k + 1) es) (Fin.last k)).submatrix
        (finNonlastEquiv k) (finNonlastEquiv k) :=
    Matrix.ext he
  change Int.castRingHom ℚ (localLaplacian (k + 1) es).det = _
  rw [RingHom.map_det]
  change ((localLaplacian (k + 1) es).map (Int.castRingHom ℚ)).det = _
  rw [hmap, Matrix.det_submatrix_equiv_self, det_reducedLaplacian]
end A355997.Local
namespace A355997.Local

open SimpleGraph
def edgeMask (n : ℕ) (es : List Edge) : ℕ :=
  es.foldr (fun e mask => 2 ^ (n * min e.1 e.2 + max e.1 e.2) ||| mask) 0

theorem testBit_edgeMask (n : ℕ) (es : List Edge) (k : ℕ) :
    (edgeMask n es).testBit k = true ↔
      ∃ e ∈ es, n * min e.1 e.2 + max e.1 e.2 = k := by
  induction es with
  | nil => simp [edgeMask]
  | cons e es ih =>
    change (2 ^ (n * min e.1 e.2 + max e.1 e.2) ||| edgeMask n es).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

theorem edgeMask_adj (n : ℕ) (es : List Edge) (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {a b : Fin n} (hab : a.val < b.val) :
    (edgeMask n es).testBit (n * a.val + b.val) = true ↔ (edgeGraph n es).Adj a b := by
  rw [testBit_edgeMask]
  change (∃ e ∈ es, n * min e.1 e.2 + max e.1 e.2 = n * a.val + b.val) ↔
    adjBit es a.val b.val = true
  simp only [adjBit, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨u,v⟩, he, hx⟩
    obtain ⟨hu,hv⟩ := h (u,v) he
    have hbnd : max u v < n := max_lt hu hv
    change n * min u v + max u v = n * a.val + b.val at hx
    have hb := congrArg (· % n) hx
    rw [Nat.mul_comm n (min u v), Nat.mul_comm n a.val,
      Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hbnd, Nat.mod_eq_of_lt b.isLt] at hb
    have ha : min u v = a.val := by
      rw [hb, Nat.add_left_inj] at hx
      exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt a.isLt) hx
    refine ⟨hab.ne, ?_⟩
    by_cases hle : u ≤ v
    · rw [min_eq_left hle] at ha
      rw [max_eq_right hle] at hb
      exact Or.inl (ha ▸ hb ▸ he)
    · have hle' := Nat.le_of_lt (Nat.lt_of_not_ge hle)
      rw [min_eq_right hle'] at ha
      rw [max_eq_left hle'] at hb
      exact Or.inr (ha ▸ hb ▸ he)
  · rintro ⟨_, h | h⟩
    · exact ⟨(a.val,b.val),h, by simp [min_eq_left hab.le, max_eq_right hab.le]⟩
    · exact ⟨(b.val,a.val),h, by simp [min_eq_right hab.le, max_eq_left hab.le]⟩

theorem edgeGraph_eq_of_edgeMask {n : ℕ} {es fs : List Edge}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hf : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (hm : edgeMask n es = edgeMask n fs) :
    edgeGraph n es = edgeGraph n fs := by
  ext a b
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · rw [← edgeMask_adj n es he hab, ← edgeMask_adj n fs hf hab, hm]
  · obtain rfl := Fin.ext hab
    simp
  · rw [adj_comm (G := edgeGraph n es) (u := a) (v := b),
      adj_comm (G := edgeGraph n fs) (u := a) (v := b),
      ← edgeMask_adj n es he hab, ← edgeMask_adj n fs hf hab, hm]

def relabelEdges (p : List ℕ) (es : List Edge) : List Edge :=
  es.map fun (a,b) => (p[a]!, p[b]!)

theorem relabelEdges_bounded {n : ℕ} {p : List ℕ} {es : List Edge}
    (hp : p.Perm (List.range n)) (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ e ∈ relabelEdges p es, e.1 < n ∧ e.2 < n := by
  have hlen : p.length = n := hp.length_eq.trans List.length_range
  intro e he'
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.mp he'
  have hval (i : ℕ) (hi : i < n) : p[i]! < n := by
    have hi' : i < p.length := hlen.symm ▸ hi
    rw [getElem!_pos p i hi']
    exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hi'))
  exact ⟨hval a (he _ hab).1, hval b (he _ hab).2⟩

noncomputable def listPermFinEquiv {n : ℕ} {p : List ℕ}
    (hp : p.Perm (List.range n)) : Fin n ≃ Fin n := by
  have hlen : p.length = n := hp.length_eq.trans List.length_range
  let f (i : Fin n) : Fin n := ⟨p[i.val]!, by
    have hi : i.val < p.length := hlen.symm ▸ i.isLt
    rw [getElem!_pos p i.val hi]
    exact List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hi))⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b he
    have ha : a.val < p.length := hlen.symm ▸ a.isLt
    have hb : b.val < p.length := hlen.symm ▸ b.isLt
    have hh : p[a.val]! = p[b.val]! := congrArg Fin.val he
    rw [getElem!_pos p a.val ha, getElem!_pos p b.val hb] at hh
    have hnd := hp.nodup_iff.mpr (List.nodup_range (n := n))
    exact Fin.ext (hnd.getElem_inj_iff.mp hh)
  · intro b
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hp.mem_iff.mpr (List.mem_range.mpr b.isLt))
    refine ⟨⟨i, hlen ▸ hi⟩, Fin.ext ?_⟩
    change p[i]! = b.val
    rwa [getElem!_pos p i hi]

theorem listPermFinEquiv_apply {n : ℕ} {p : List ℕ}
    (hp : p.Perm (List.range n)) (v : Fin n) :
    (listPermFinEquiv hp v).val = p[v.val]! := rfl

noncomputable def edgeGraph_relabel_iso {n : ℕ} {p : List ℕ} {es : List Edge}
    (hp : p.Perm (List.range n)) (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    edgeGraph n es ≃g edgeGraph n (relabelEdges p es) where
  toEquiv := listPermFinEquiv hp
  map_rel_iff' := by
    intro a b
    let f := listPermFinEquiv hp
    have hmem (u v : Fin n) :
        (p[u.val]!, p[v.val]!) ∈ relabelEdges p es ↔ (u.val,v.val) ∈ es := by
      constructor
      · intro h
        obtain ⟨⟨x,y⟩, hh, hx⟩ := List.mem_map.mp h
        obtain ⟨hxn,hyn⟩ := he (x,y) hh
        change (p[x]!, p[y]!) = (p[u.val]!, p[v.val]!) at hx
        have hxx := f.injective (Fin.ext (Prod.mk.inj hx).1 :
          f (⟨x,hxn⟩ : Fin n) = f u)
        have hyy := f.injective (Fin.ext (Prod.mk.inj hx).2 :
          f (⟨y,hyn⟩ : Fin n) = f v)
        exact (congrArg Fin.val hxx) ▸ (congrArg Fin.val hyy) ▸ hh
      · intro h
        exact List.mem_map.mpr ⟨(u.val,v.val), h, rfl⟩
    change adjBit (relabelEdges p es) (p[a.val]!) (p[b.val]!) = true ↔ adjBit es a.val b.val = true
    simp only [adjBit, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem, hmem]
    have hne : p[a.val]! ≠ p[b.val]! ↔ a.val ≠ b.val := by
      rw [← listPermFinEquiv_apply hp a, ← listPermFinEquiv_apply hp b, Fin.val_ne_iff,
        (listPermFinEquiv hp).injective.ne_iff, Fin.val_ne_iff]
    rw [hne]
end A355997.Local
namespace A355997

open SimpleGraph
noncomputable def spanningTreesIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : SpanningTrees G ≃ SpanningTrees H := by
  let e := f.toEquiv
  have hf : G.map e = H := by
    ext u v
    obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨b, rfl⟩ := e.surjective v
    exact (map_adj_apply (G := G) (f := e.toEmbedding)).trans f.map_rel_iff.symm
  have hg : H.map e.symm = G := by
    rw [← hf, map_map]
    have h : (e.symm : W → V) ∘ (e : V → W) = id := funext e.symm_apply_apply
    rw [h, map_id]
  exact {
    toFun := fun T => ⟨T.val.map e, hf ▸ map_monotone e T.property.1,
      (Iso.map f.toEquiv T.val).isTree_iff.mp T.property.2⟩
    invFun := fun T => ⟨T.val.map e.symm, hg ▸ map_monotone e.symm T.property.1,
      (Iso.map f.toEquiv.symm T.val).isTree_iff.mp T.property.2⟩
    left_inv := fun T => Subtype.ext (by
      change (T.val.map f).map f.symm = _
      rw [map_map]
      have h : (f.symm : W → V) ∘ (f : V → W) = id := funext f.symm_apply_apply
      rw [h, map_id])
    right_inv := fun T => Subtype.ext (by
      change (T.val.map f.symm).map f = _
      rw [map_map]
      have h : (f : V → W) ∘ (f.symm : W → V) = id := funext f.apply_symm_apply
      rw [h, map_id]) }
end A355997
namespace A355997.Local

structure TreeCountClass where
  size : ℕ
  edges : List Edge
  count : ℤ
  permutations : List (List ℕ)

def graphClass (n : ℕ) (edges : List Edge) (count : ℤ) (encodings : List ℕ) : TreeCountClass :=
  ⟨n, edges, count, encodings.map fun code => (List.range n).map (fun i => (code >>> (4*i)) &&& 15)⟩

def graphClasses0 : List TreeCountClass :=
  [graphClass 2 [(0, 1)] 1 [0x10],
   graphClass 3 [(0, 1), (0, 2)] 1 [0x210],
   graphClass 4 [(0, 1), (0, 2), (0, 3)] 1 [0x3210],
   graphClass 4 [(0, 1), (0, 2), (1, 3)] 1 [0x3210, 0x3120],
   graphClass 4 [(0, 1), (0, 2), (1, 3), (2, 3)] 4 [0x3210, 0x2310],
   graphClass 5 [(0, 1), (0, 2), (0, 3), (1, 4), (3, 4)] 4 [0x43210, 0x43120, 0x32410, 0x13402, 0x14302, 0x03412, 0x04312],
   graphClass 5 [(0, 1), (0, 2), (1, 3), (2, 4)] 1 [0x43210, 0x42301, 0x41302]]

def graphClasses1 : List TreeCountClass :=
  [graphClass 6 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 4), (3, 5)] 15 [0x543210, 0x531420, 0x532410, 0x431520, 0x513402, 0x413502, 0x514302, 0x521430, 0x421530, 0x503412, 0x403512, 0x415203, 0x504312, 0x315204, 0x215304, 0x405213, 0x305214, 0x205314],
   graphClass 6 [(0, 1), (0, 2), (0, 3), (1, 4), (3, 4), (3, 5)] 4 [0x543210, 0x543120, 0x453120, 0x513402, 0x514302, 0x503412, 0x504312],
   graphClass 6 [(0, 1), (0, 2), (0, 3), (1, 4), (3, 4), (4, 5)] 4 [0x543210, 0x543120, 0x532410, 0x534210, 0x534120, 0x435120],
   graphClass 6 [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (2, 5)] 4 [0x543210, 0x534210, 0x435210, 0x543201, 0x534201, 0x435201],
   graphClass 6 [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (4, 5)] 4 [0x543210, 0x534210, 0x543201, 0x425310, 0x534201, 0x325410, 0x425301, 0x325401],
   graphClass 6 [(0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 5)] 6 [0x543210, 0x345210],
   graphClass 7 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 4), (3, 5), (3, 6)] 15 [0x6543210, 0x5643210, 0x4653210, 0x4502613, 0x6402513, 0x3502614, 0x6302514, 0x4302615, 0x3402615, 0x4512603, 0x6412503, 0x3512604, 0x6312504, 0x6204315, 0x6304215, 0x5204316, 0x5304216, 0x4312605, 0x3412605, 0x6214305, 0x6314205, 0x5214306, 0x5314206]]

def graphClasses2 : List TreeCountClass :=
  [graphClass 7 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 4), (3, 5), (4, 6)] 15 [0x6543210, 0x6453120, 0x2503614, 0x2403615, 0x1503624, 0x1403625, 0x6240351, 0x5240361, 0x5634210, 0x2604513, 0x2304516, 0x1604523, 0x1304526, 0x6341250, 0x4635210, 0x2605413, 0x4635120, 0x2305416, 0x1605423, 0x1305426, 0x5341260, 0x2506314, 0x2406315, 0x1506324, 0x1406325, 0x6042153, 0x5042163, 0x6143052, 0x5143062, 0x6340251, 0x5340261, 0x6241350, 0x5241360, 0x6142053, 0x5142063, 0x6043152, 0x5043162, 0x6023145, 0x4023156, 0x6024135, 0x3024156, 0x6123045, 0x6124035, 0x4025136, 0x3025146, 0x4123056, 0x3124056, 0x4125036, 0x3125046],
   graphClass 7 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 6)] 50 [0x6543210, 0x6420531, 0x5634210, 0x4635120, 0x3546120],
   graphClass 7 [(0, 1), (0, 2), (0, 3), (1, 4), (3, 4), (3, 5), (4, 6)] 4 [0x6543210, 0x6453210, 0x6453120, 0x5634210, 0x4635120],
   graphClass 7 [(0, 1), (0, 2), (0, 3), (1, 4), (3, 4), (3, 5), (5, 6)] 4 [0x6543210, 0x6453210, 0x5364120, 0x4365120, 0x6402513, 0x6513402, 0x5302614, 0x6514302, 0x6412503, 0x6503412, 0x4203615, 0x5312604, 0x6504312, 0x3204615, 0x4213605, 0x3214605],
   graphClass 7 [(0, 1), (0, 2), (0, 4), (1, 3), (3, 4), (3, 5), (5, 6)] 4 [0x6543210, 0x6453210, 0x6453120, 0x4365210, 0x5364120, 0x4365120],
   graphClass 7 [(0, 1), (0, 2), (0, 4), (1, 3), (3, 4), (3, 5), (3, 6)] 4 [0x6543210, 0x6453210, 0x6453120, 0x5463120],
   graphClass 7 [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (2, 5), (4, 6), (5, 6)] 16 [0x6543210, 0x6534210, 0x5436210, 0x6543201, 0x6534201, 0x3625410, 0x2635410, 0x3625401, 0x2635401, 0x5436201]]

def graphClasses3 : List TreeCountClass :=
  [graphClass 7 [(0, 1), (0, 2), (1, 3), (2, 6), (3, 4), (3, 5), (5, 6)] 6 [0x6543210, 0x1563042, 0x5364120, 0x4365210, 0x6453120, 0x6543120, 0x1653042, 0x1643052],
   graphClass 8 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (4, 7)] 54 [0x76543210, 0x75316420, 0x65317420, 0x74316520, 0x64317520, 0x75136402, 0x65137402, 0x74136502, 0x64137502, 0x75146302, 0x76154302, 0x75216430, 0x65217430, 0x74216530, 0x64217530, 0x75036412, 0x65037412, 0x74036512, 0x64037512, 0x75046312, 0x73156204, 0x63157204, 0x72156304, 0x62157304, 0x73165204, 0x72165304, 0x76054312, 0x73056214, 0x63057214, 0x72056314, 0x62057314, 0x63174205, 0x62174305, 0x73065214, 0x72065314, 0x53174206, 0x43175206, 0x52174306, 0x42175306, 0x63074215, 0x62074315, 0x53074216, 0x43075216, 0x52074316, 0x42075316],
   graphClass 8 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (4, 5), (4, 6), (5, 7)] 15 [0x76543210, 0x75643120, 0x75642130, 0x67452310, 0x57461320, 0x57461230, 0x27045613, 0x26047513, 0x26057413, 0x17054623, 0x17065423, 0x17064523, 0x71634052, 0x71536042, 0x71534062, 0x71643052, 0x71546032, 0x61543072, 0x71654032, 0x71653042, 0x70634152, 0x70536142, 0x70534162, 0x60237145, 0x40237156, 0x70643152, 0x70546132, 0x60543172, 0x60247135, 0x30247156, 0x70654132, 0x70653142, 0x61237045, 0x61247035, 0x40257136, 0x30257146, 0x41267035, 0x31276045, 0x41237056, 0x31247056, 0x41257036, 0x31257046, 0x40267135, 0x30276145],
   graphClass 8 [(0, 1), (0, 2), (0, 3), (0, 5), (1, 4), (4, 5), (4, 6), (4, 7)] 4 [0x76543210, 0x75643120, 0x65742130],
   graphClass 8 [(0, 1), (0, 2), (0, 3), (0, 5), (1, 4), (4, 5), (4, 6), (6, 7)] 4 [0x76543210, 0x75643120, 0x54763120, 0x64752130, 0x54762130],
   graphClass 8 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 7), (6, 7)] 56 [0x76543210, 0x76453120, 0x75463120, 0x65743210, 0x74563120, 0x64753210, 0x74052163, 0x76042153, 0x63052174, 0x10642753, 0x10462573, 0x10362574, 0x74152063, 0x76142053, 0x10753642, 0x10573462, 0x63152074, 0x01642753, 0x10754632, 0x32064175, 0x32175064, 0x23064175, 0x23175064, 0x10574362, 0x01753642, 0x01754632, 0x32164075, 0x32075164, 0x23164075, 0x23075164, 0x10765432, 0x10675342, 0x01462573, 0x01362574, 0x01765432, 0x10376254, 0x01367245, 0x10276354, 0x01267345, 0x01573462, 0x01574362, 0x01675342, 0x01376254, 0x10367245, 0x01276354, 0x10267345],
   graphClass 8 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 7)] 15 [0x76543210, 0x75634210, 0x72304516, 0x51304627, 0x74520631, 0x74635210, 0x63520741, 0x72305416, 0x41305627, 0x52306417, 0x41306527, 0x74521630, 0x63521740]]

def graphClasses4 : List TreeCountClass :=
  [graphClass 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 6), (4, 5), (4, 6), (6, 7)] 15 [0x76543210, 0x76542301, 0x75314620, 0x20567134, 0x20467135, 0x65413720, 0x20475136, 0x54761302, 0x10675234, 0x10674235, 0x10574236, 0x42617350, 0x32716450],
   graphClass 8 [(0, 1), (0, 2), (0, 3), (1, 4), (3, 4), (3, 5), (4, 6), (6, 7)] 4 [0x76543210, 0x76453210, 0x76240351, 0x75634210, 0x76341250, 0x64735120, 0x31706524, 0x54160372, 0x53746120, 0x43756120, 0x20716534, 0x10524736],
   graphClass 8 [(0, 1), (0, 2), (0, 3), (1, 6), (2, 5), (4, 5), (4, 6), (4, 7)] 6 [0x76543210, 0x67542310, 0x57641320, 0x63542710, 0x53641720, 0x72453601, 0x71463502],
   graphClass 8 [(0, 1), (0, 2), (0, 3), (1, 6), (2, 5), (4, 5), (4, 6), (5, 7)] 6 [0x76543210, 0x75643120, 0x75642130, 0x67452310, 0x57461230, 0x57461320, 0x70516324, 0x70615423, 0x70614523],
   graphClass 8 [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (6, 7)] 56 [0x76543210, 0x67543210, 0x76325410, 0x67325410, 0x73625140, 0x75326410, 0x76315420, 0x75316420, 0x73516240, 0x76453210, 0x67453210, 0x67324510, 0x76324510, 0x64327510, 0x67314520, 0x64317520, 0x57324610, 0x54763210, 0x45763210, 0x54327610, 0x45327610, 0x57314620, 0x54317620, 0x46325710, 0x54673210, 0x45673210, 0x45326710, 0x54326710, 0x46315720, 0x45316720, 0x76205431, 0x75206431, 0x67204531, 0x64207531, 0x57204631, 0x54207631, 0x46205731, 0x45206731, 0x76105432, 0x67105432, 0x75106432, 0x67104532, 0x76104532, 0x64107532, 0x57104632, 0x54107632, 0x45107632, 0x46105732, 0x45106732, 0x54106732, 0x67542310, 0x76542310, 0x76235410, 0x67235410, 0x75236410, 0x67452310, 0x76452310, 0x67234510, 0x76234510, 0x64237510, 0x57234610, 0x45762310, 0x54762310, 0x54237610, 0x45237610, 0x46235710, 0x45672310, 0x54672310, 0x45236710, 0x54236710, 0x76015432, 0x67015432, 0x75016432, 0x67014532, 0x76014532, 0x64017532, 0x57014632, 0x54017632, 0x45017632, 0x46015732, 0x45016732, 0x54016732, 0x10765342, 0x10746352, 0x32765410, 0x23765410, 0x32547610, 0x23547610, 0x32675410, 0x23675410, 0x23546710, 0x32546710, 0x10765432, 0x10675432, 0x01764532, 0x01674532, 0x32107654, 0x23106754, 0x23107654, 0x32106754, 0x32107564, 0x23107564, 0x10637452, 0x23764510, 0x32764510, 0x32457610, 0x23457610, 0x23674510, 0x32674510, 0x23456710, 0x32456710, 0x01765342, 0x01765432, 0x01675432, 0x10764532, 0x10674532, 0x32017654, 0x23016754, 0x23017654, 0x32016754, 0x10327564, 0x10237564, 0x01746352, 0x32017564, 0x23017564, 0x10547632, 0x10537642, 0x01546732, 0x10327654, 0x01326754, 0x10457632, 0x01456732, 0x10237654, 0x01236754, 0x01637452, 0x01327564, 0x01237564, 0x01547632, 0x01537642, 0x10546732, 0x01327654, 0x10326754, 0x01457632, 0x10456732, 0x01237654, 0x10236754],
   graphClass 8 [(0, 1), (0, 2), (0, 4), (1, 3), (3, 4), (3, 5), (3, 6), (5, 7), (6, 7)] 16 [0x76543210, 0x76453210, 0x76453120, 0x65473120, 0x13062745, 0x13072645, 0x14062735, 0x03162745, 0x03172645, 0x04162735, 0x16075342, 0x17065432, 0x17065342, 0x06175342, 0x07165432, 0x07165342],
   graphClass 8 [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4), (2, 5), (4, 6), (5, 6), (5, 7)] 16 [0x76543210, 0x67543210, 0x76534210, 0x76543201, 0x67543201, 0x76534201, 0x71506432, 0x73625410, 0x60417532, 0x71506423, 0x72635410, 0x60417523, 0x50417632, 0x50417623, 0x70516432, 0x73625401, 0x61407532, 0x70516423, 0x72635401, 0x61407523, 0x34276510, 0x43267510, 0x34267510, 0x51407632, 0x51407623, 0x34276501, 0x52437610, 0x53427610, 0x43267501, 0x34267501, 0x52437601, 0x53427601]]

def graphClasses5 : List TreeCountClass :=
  [graphClass 8 [(0, 1), (0, 2), (0, 4), (1, 5), (2, 3), (3, 7), (4, 5), (4, 6), (6, 7)] 23 [0x76543210, 0x54763120, 0x54762031, 0x75136402, 0x57136402, 0x76145302, 0x56147302, 0x02741563, 0x01752463, 0x01762453, 0x01762543, 0x02641753, 0x02651743, 0x75036412, 0x57036412, 0x67154203, 0x76045312, 0x56047312, 0x57163204, 0x67054213, 0x24163705, 0x46172305, 0x23174605, 0x57063214, 0x24063715, 0x35172406, 0x46072315, 0x23074615, 0x35072416],
   graphClass 8 [(0, 1), (0, 2), (0, 5), (1, 3), (1, 4), (4, 5), (4, 6), (5, 7)] 4 [0x76543210, 0x75643120],
   graphClass 8 [(0, 1), (0, 2), (0, 5), (1, 4), (2, 3), (4, 5), (4, 6), (6, 7)] 4 [0x76543210, 0x75643120, 0x54763120, 0x64752031, 0x54762031, 0x54761032],
   graphClass 8 [(0, 1), (0, 2), (1, 3), (2, 5), (3, 7), (4, 5), (4, 6), (6, 7)] 8 [0x76543210, 0x54763210, 0x64753210, 0x35764210, 0x34765210, 0x43756210, 0x64357210, 0x65437210, 0x64537210, 0x53647210],
   graphClass 8 [(0, 1), (0, 4), (1, 5), (2, 3), (2, 4), (3, 6), (4, 5), (4, 6), (4, 7)] 16 [0x76543210, 0x67543210, 0x76542310, 0x67542310, 0x57643210, 0x57642310, 0x76543201, 0x67543201, 0x76542301, 0x67542301, 0x57643201, 0x57642301],
   graphClass 8 [(0, 1), (0, 4), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (6, 7)] 16 [0x76543210, 0x76542310, 0x75643210, 0x75642310, 0x76543201, 0x76542301, 0x75643201, 0x75642301],
   graphClass 9 [(0, 1), (0, 2), (0, 3), (0, 6), (1, 4), (2, 7), (3, 4), (3, 5), (6, 7), (6, 8)] 16 [0x876543210, 0x786210543, 0x453120876, 0x836715204, 0x837604215, 0x826715304, 0x827604315, 0x837504216, 0x827504316, 0x836705214, 0x837614205, 0x826705314, 0x827614305, 0x816432075, 0x705342186, 0x817432065, 0x605342187, 0x837514206, 0x827514306, 0x806432175, 0x715342086, 0x807432165, 0x615342087]]

def graphClasses6 : List TreeCountClass :=
  [graphClass 9 [(0, 1), (0, 2), (0, 3), (0, 7), (1, 4), (2, 6), (3, 4), (3, 5), (6, 7), (6, 8)] 16 [0x876543210, 0x786210543, 0x543876120, 0x240786153, 0x483120576, 0x170453286, 0x472816305, 0x382705416, 0x462817305, 0x382605417, 0x472806315, 0x382715406, 0x462807315, 0x382615407],
   graphClass 9 [(0, 1), (0, 2), (0, 4), (0, 7), (1, 3), (2, 6), (3, 4), (3, 5), (6, 7), (6, 8)] 16 [0x876543210, 0x786240513, 0x483170526],
   graphClass 9 [(0, 1), (0, 5), (1, 6), (2, 3), (2, 4), (2, 5), (3, 7), (5, 6), (5, 7), (7, 8)] 16 [0x876543210, 0x876534210, 0x867543210, 0x876543201, 0x876534201, 0x758643210, 0x867543201, 0x658734210, 0x758643201, 0x658734201],
   graphClass 9 [(0, 1), (0, 2), (0, 6), (1, 3), (1, 7), (2, 3), (4, 5), (4, 6), (5, 8), (6, 7), (6, 8)] 60 [0x876543210, 0x876453210, 0x876542301, 0x876452301, 0x342108765, 0x342108675, 0x342107856, 0x342107586, 0x342106857, 0x342106587, 0x342105768, 0x342105678, 0x876541032, 0x876451032, 0x876540123, 0x876450123, 0x432108765, 0x432108675, 0x432107856, 0x432107586, 0x432106857, 0x432106587, 0x432105768, 0x432105678, 0x876542310, 0x876452310, 0x876543201, 0x876453201, 0x342018765, 0x342018675, 0x342017856, 0x342017586, 0x342016857, 0x342016587, 0x342015768, 0x342015678, 0x876540132, 0x876450132, 0x876541023, 0x876451023, 0x432018765, 0x432018675, 0x432017856, 0x432017586, 0x432016857, 0x432016587, 0x432015768, 0x432015678, 0x574103286, 0x564103287, 0x574102386, 0x564102387, 0x674103285, 0x674102385, 0x574013286, 0x564013287, 0x574012386, 0x564012387, 0x635104827, 0x645103827, 0x735104826, 0x864321075, 0x864231075, 0x674013285, 0x674012385, 0x635014827, 0x645013827, 0x786105432, 0x786104523, 0x786103254, 0x786102345, 0x854321076, 0x786104532, 0x786105423, 0x786102354, 0x786103245, 0x854231076, 0x836104725, 0x735014826, 0x864320175, 0x864230175, 0x786015432, 0x786014523, 0x786013254, 0x786012345, 0x854320176, 0x786014532, 0x786015423, 0x786012354, 0x786013245, 0x854230176, 0x847103625, 0x654321087, 0x654231087, 0x836014725, 0x847013625, 0x654320187, 0x654230187],
   graphClass 9 [(0, 1), (0, 4), (1, 5), (2, 3), (2, 4), (3, 6), (4, 5), (4, 6), (4, 7), (5, 8), (7, 8)] 60 [0x876543210, 0x875641032, 0x865741032, 0x768543210, 0x876542310, 0x875641023, 0x865741023, 0x768542310, 0x856741032, 0x758643210, 0x856741023, 0x758642310, 0x876543201, 0x875640132, 0x865740132, 0x768543201, 0x876542301, 0x875640123, 0x865740123, 0x768542301, 0x486251037, 0x487251036, 0x478251036, 0x856740132, 0x758643201, 0x856740123, 0x758642301, 0x486250137, 0x328765410, 0x328764510, 0x547861032, 0x457861032, 0x238765410, 0x238764510, 0x547861023, 0x457861023, 0x487250136, 0x328765401, 0x328764501, 0x547860132, 0x457860132, 0x238765401, 0x238764501, 0x547860123, 0x457860123, 0x478250136],
   graphClass 9 [(0, 1), (0, 5), (1, 6), (2, 3), (2, 4), (2, 7), (3, 5), (5, 6), (5, 7), (5, 8)] 16 [0x876543210, 0x786534210, 0x867543210, 0x687534210, 0x768543210, 0x678534210, 0x876543201, 0x786534201, 0x867543201, 0x687534201, 0x768543201, 0x678534201],
   graphClass 9 [(0, 1), (0, 5), (1, 6), (2, 3), (2, 4), (2, 8), (3, 7), (5, 6), (5, 7), (7, 8)] 16 [0x876543210, 0x876534210, 0x867534210, 0x876543201, 0x876534201, 0x758634210, 0x867534201, 0x658743210, 0x758634201, 0x658743201]]

def graphClasses7 : List TreeCountClass :=
  [graphClass 9 [(0, 1), (0, 5), (1, 6), (2, 3), (2, 4), (3, 5), (4, 8), (5, 6), (5, 7), (7, 8)] 24 [0x876543210, 0x876534210, 0x386527410, 0x867534210, 0x387526410, 0x378526410, 0x876543201, 0x876534201, 0x386527401, 0x758634210, 0x867534201, 0x387526401, 0x658743210, 0x378526401, 0x758634201, 0x658743201],
   graphClass 10 [(0, 1), (0, 4), (1, 5), (2, 3), (2, 7), (3, 8), (4, 5), (4, 6), (4, 7), (6, 9), (7, 8), (7, 9)] 64 [0x9876543210, 0x8976543210, 0x9876542310, 0x8976542310, 0x8975643210, 0x8975642310, 0x9876543201, 0x8976543201, 0x9876542301, 0x8976542301, 0x8975643201, 0x8975642301, 0x1970865432, 0x3982765410, 0x1970864532, 0x3982764510, 0x1970865423, 0x2983765410, 0x1970864523, 0x2983764510, 0x5984763210, 0x4985763210, 0x5984762310, 0x4985762310, 0x0971865432, 0x3982765401, 0x0971864532, 0x3982764501, 0x0971865423, 0x2983765401, 0x0971864523, 0x2983764501, 0x5984763201, 0x4985763201, 0x5984762301, 0x4985762301],
   graphClass 10 [(0, 1), (0, 4), (1, 5), (2, 3), (2, 7), (3, 8), (4, 5), (4, 6), (4, 9), (6, 7), (7, 8), (7, 9)] 64 [0x9876543210, 0x8976543210, 0x9876542310, 0x8976542310, 0x8975643210, 0x8975642310, 0x9876543201, 0x8976543201, 0x9876542301, 0x8976542301, 0x8975643201, 0x8975642301],
   graphClass 10 [(0, 1), (0, 6), (1, 7), (2, 3), (2, 6), (3, 8), (4, 5), (4, 6), (5, 9), (6, 7), (6, 8), (6, 9)] 64 [0x9876543210, 0x9876453210, 0x9876542310, 0x9876452310, 0x9876543201, 0x9876453201, 0x9876542301, 0x9876452301]]
end A355997.Local
namespace A355997.Local

def TreeCountClass.codes (c : TreeCountClass) : List (ℕ × ℤ) :=
  c.permutations.map fun p => (16 * edgeMask c.size (relabelEdges p c.edges) + c.size, c.count)

def TreeCountClass.Valid (c : TreeCountClass) : Prop :=
  (0 < c.size ∧ c.size < 16) ∧
  (∀ e ∈ c.edges, e.1 < c.size ∧ e.2 < c.size) ∧
  determinantTreeCount c.size c.edges = c.count ∧
  ∀ p ∈ c.permutations, p.Perm (List.range c.size)

instance (c : TreeCountClass) : Decidable c.Valid := by
  unfold TreeCountClass.Valid
  infer_instance

theorem TreeCountClass.count_correct (c : TreeCountClass) (h : c.Valid)
    {n : ℕ} (hn : n < 16) (es : List Edge)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {v : ℤ}
    (hm : (16 * edgeMask n es + n, v) ∈ c.codes) :
    (v : ℚ) = Nat.card (SpanningTrees (edgeGraph n es)) := by
  obtain ⟨p, hp, hk⟩ := List.mem_map.mp hm
  let code := edgeMask c.size (relabelEdges p c.edges)
  change (16 * code + c.size, c.count) = (16 * edgeMask n es + n, v) at hk
  obtain ⟨hcode, hvalue⟩ := Prod.mk.inj hk
  have hb := h.1.2
  have hsz : c.size = n := by omega
  have hmask : code = edgeMask n es := by omega
  have hperm := h.2.2.2 _ hp
  have h1 : n = c.size := hsz.symm
  subst n
  have heq : edgeGraph c.size (relabelEdges p c.edges) = edgeGraph c.size es :=
    edgeGraph_eq_of_edgeMask (relabelEdges_bounded hperm h.2.1) he hmask
  rw [← heq, ← hvalue, ← h.2.2.1, determinantTreeCount_eq _ _ h.1.1]
  exact_mod_cast Nat.card_congr (spanningTreesIso (edgeGraph_relabel_iso hperm h.2.1))

def TreeCountClass.checked (c : TreeCountClass) : Bool :=
  decide ((0 < c.size ∧ c.size < 16) ∧ (∀ e ∈ c.edges, e.1 < c.size ∧ e.2 < c.size) ∧
      determinantTreeCount c.size c.edges = c.count) &&
    c.permutations.all fun p => p.isPerm (List.range c.size)

theorem TreeCountClass.valid_of_checked (c : TreeCountClass) (h : c.checked = true) : c.Valid := by
  simp only [TreeCountClass.checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2.1,h.1.2.2,fun p hp => ?_⟩
  exact List.isPerm_iff.mp (h.2 p hp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem graphClasses0_checked : graphClasses0.all TreeCountClass.checked = true := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem graphClasses1_checked : graphClasses1.all TreeCountClass.checked = true := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem graphClasses2_checked : graphClasses2.all TreeCountClass.checked = true := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem graphClasses3_checked : graphClasses3.all TreeCountClass.checked = true := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem graphClasses4_checked : graphClasses4.all TreeCountClass.checked = true := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem graphClasses5_checked : graphClasses5.all TreeCountClass.checked = true := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem graphClasses6_checked : graphClasses6.all TreeCountClass.checked = true := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem graphClasses7_checked : graphClasses7.all TreeCountClass.checked = true := by
  decide +kernel

def treeClasses : List TreeCountClass :=
  graphClasses0 ++ graphClasses1 ++ graphClasses2 ++ graphClasses3 ++ graphClasses4 ++ graphClasses5 ++ graphClasses6 ++ graphClasses7

theorem treeClass_mem_valid (c : TreeCountClass) (h : c ∈ treeClasses) : c.Valid := by
  apply c.valid_of_checked
  apply List.all_eq_true.mp _ c h
  simp only [treeClasses,List.all_append,graphClasses0_checked, graphClasses1_checked,
    graphClasses2_checked, graphClasses3_checked,
    graphClasses4_checked, graphClasses5_checked,
    graphClasses6_checked, graphClasses7_checked,Bool.and_self]
end A355997.Local
namespace A355997.Local

def entryValid (k : ℕ) (v : ℤ) (i j : ℕ) : Bool :=
  match treeClasses[i]? with
  | none => false
  | some c =>
    match c.permutations[j]? with
    | none => false
    | some p => (k == 16 * edgeMask c.size (relabelEdges p c.edges) + c.size) && (v == c.count)

def TreeCountTable.valid : TreeCountTable → Bool
  | .empty => true
  | .node k v i j l r => entryValid k v i j && l.valid && r.valid

theorem entryValid_mem {k : ℕ} {v : ℤ} {i j : ℕ}
    (h : entryValid k v i j = true) :
    (k,v) ∈ treeClasses.flatMap TreeCountClass.codes := by
  unfold entryValid at h
  split at h <;> rename_i hcls
  · contradiction
  · rename_i c
    split at h <;> rename_i hp
    · contradiction
    · rename_i q
      simp only [Bool.and_eq_true] at h
      obtain ⟨hk,hv⟩ := h
      have hcm := List.mem_of_getElem? hcls
      have hpm := List.mem_of_getElem? hp
      exact List.mem_flatMap.mpr ⟨c,hcm,List.mem_map.mpr
        ⟨q,hpm,Prod.ext (beq_iff_eq.mp hk).symm (beq_iff_eq.mp hv).symm⟩⟩

theorem TreeCountTable.get_mem (t : TreeCountTable) (k : ℕ) {v : ℤ}
    (ht : t.valid = true) (h : t.get k = some v) :
    (k,v) ∈ treeClasses.flatMap TreeCountClass.codes := by
  induction t with
  | empty => simp [TreeCountTable.get] at h
  | node key count i j left right ihl ihr =>
    obtain ⟨⟨he,hl⟩,hr⟩ := by simpa only [valid, Bool.and_eq_true] using ht
    simp only [TreeCountTable.get] at h
    split_ifs at h with hL hR
    · exact ihl hl h
    · exact ihr hr h
    · have hkey : key = k := by omega
      have hval := Option.some.inj h
      rw [← hkey, ← hval]
      exact entryValid_mem he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tableWitnessChunk0_valid : tableWitnessChunk0.valid = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tableWitnessChunk1_valid : tableWitnessChunk1.valid = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tableWitnessChunk2_valid : tableWitnessChunk2.valid = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tableWitnessChunk3_valid : tableWitnessChunk3.valid = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tableWitnessChunk4_valid : tableWitnessChunk4.valid = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tableWitnessChunk5_valid : tableWitnessChunk5.valid = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tableWitnessChunk6_valid : tableWitnessChunk6.valid = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tableWitnessChunk7_valid : tableWitnessChunk7.valid = true := by
  decide +kernel

theorem treeCounts_valid : treeCounts.valid = true := by
  simp only [treeCounts, TreeCountTable.valid,
    tableWitnessChunk0_valid, tableWitnessChunk1_valid, tableWitnessChunk2_valid,
    tableWitnessChunk3_valid, tableWitnessChunk4_valid, tableWitnessChunk5_valid,
    tableWitnessChunk6_valid, tableWitnessChunk7_valid]
  decide +kernel

theorem treeCounts_correct {n : ℕ} (hn : n < 16) (es : List Edge)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {v : ℤ}
    (h : treeCounts.get (16 * edgeMask n es + n) = some v) :
    (v : ℚ) = Nat.card (SpanningTrees (edgeGraph n es)) := by
  have hp := TreeCountTable.get_mem treeCounts _ treeCounts_valid h
  obtain ⟨c, hc, hcode⟩ := List.mem_flatMap.mp hp
  exact c.count_correct (treeClass_mem_valid c hc) hn es he hcode
end A355997.Local
namespace A355997.Local

def blockTreeCountInput (ps : List Piece) (F : List Link) (group : List ℕ) : ℕ × List Edge :=
  let a := (ps.map (fun p => (p.shape.length, p.edges))).toArray
  let start := Array.replicate ps.length 0
  let (offset, size) := group.foldl
    (fun (offset, number) i => (offset.set! i number, number + a[i]!.1)) (start, 0)
  let inner := group.flatMap fun i =>
    a[i]!.2.map fun (x, y) => (offset[i]! + x, offset[i]! + y)
  let cross := (F.filter fun e => group.contains e.src).flatMap fun e =>
    e.matching.map fun (x, y) => (offset[e.src]! + x, offset[e.dst]! + y)
  (size, inner ++ cross)

theorem blockTreeCount_eq_input (ps : List Piece) (F : List Link) (group : List ℕ) :
    blockTreeCount ps F group =
      spanningTreeCount (blockTreeCountInput ps F group).1 (blockTreeCountInput ps F group).2 := rfl

theorem foldl_edgeMask (n : ℕ) (es : List Edge) (c : ℕ) :
    es.foldl (fun y (a,b) => y ||| 2 ^ (n * min a b + max a b)) c =
      c ||| edgeMask n es := by
  induction es generalizing c with
  | nil => simp [edgeMask]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    rw [List.foldl_cons, ih]
    change (c ||| 2 ^ (n * min a b + max a b)) ||| edgeMask n es =
      c ||| (2 ^ (n * min a b + max a b) ||| edgeMask n es)
    exact Nat.or_assoc _ _ _

def graphInputs (r : ℕ) : List (ℕ × List Edge) :=
  ((pieceCostSet r).filter fun ps => nontrivialTreeAssignments r ps != 0).flatMap fun ps =>
    (forestsFor r ps).flatMap fun F =>
      (subsets F).flatMap fun J =>
        (localGroups ps.length J).map (blockTreeCountInput ps J)

def coveredInput (arg : ℕ × List Edge) : Bool :=
  (arg.1 < 16) &&
  (arg.2.all (fun (u,v) => u < arg.1 && v < arg.1)) &&
  (treeCounts.get (16 * edgeMask arg.1 arg.2 + arg.1)).isSome

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem graphInputs_covered (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ 3) :
    (graphInputs r).all coveredInput = true := by
  interval_cases r <;> decide +kernel

theorem coveredInput_correct {n : ℕ} {es : List Edge}
    (h : coveredInput (n,es) = true) :
    (spanningTreeCount n es : ℚ) = Nat.card (SpanningTrees (edgeGraph n es)) := by
  simp only [coveredInput, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hb⟩, hsome⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  have hval : spanningTreeCount n es = v := by
    simp [spanningTreeCount, foldl_edgeMask, hv]
  rw [hval]
  exact treeCounts_correct hn es (fun e he => by
    specialize hb e he
    simpa using hb) hv
end A355997.Local

namespace A355997.Local

theorem certified_block_count {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ 3)
    {ps : List Piece} (hps : ps ∈ pieceCostSet r) (hn : nontrivialTreeAssignments r ps ≠ 0)
    {F J : List Link} (hF : F ∈ forestsFor r ps) (hJ : J ∈ subsets F)
    {group : List ℕ} (hg : group ∈ localGroups ps.length J) :
    (blockTreeCount ps J group : ℚ) =
      let arg := blockTreeCountInput ps J group
      Nat.card (SpanningTrees (edgeGraph arg.1 arg.2)) := by
  have hi : blockTreeCountInput ps J group ∈ graphInputs r := by
    apply List.mem_flatMap.mpr
    refine ⟨ps, List.mem_filter.mpr ⟨hps, bne_iff_ne.mpr hn⟩, ?_⟩
    exact List.mem_flatMap.mpr ⟨F, hF, List.mem_flatMap.mpr ⟨J, hJ, List.mem_map.mpr ⟨group,hg,rfl⟩⟩⟩
  have h := List.all_eq_true.mp (graphInputs_covered r hr₁ hr₂) _ hi
  exact (congrArg (fun k : ℤ => (k : ℚ)) (blockTreeCount_eq_input ps J group)).trans
    (coveredInput_correct h)
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
section

variable (r : ℕ) (p : Piece)

abbrev PieceTreeChoice := {es : List (Edge × ℕ) // es ∈ shapeSpanningEdges r p.shape}

theorem shapeEdges_bounded (es : List (Edge × ℕ)) (hes : es.Sublist (shapeEdges r p.shape)) :
    ∀ e ∈ es.map Prod.fst, e.1 < e.2 ∧ e.2 < p.shape.length := by
  intro e he
  obtain ⟨⟨⟨a,b⟩,i⟩,hm,rfl⟩ := List.mem_map.mp he
  exact ⟨(mem_shapeEdges.mp (hes.subset hm)).1,(mem_shapeEdges.mp (hes.subset hm)).2.1⟩

theorem shapeTreeChoice_subset (es : PieceTreeChoice r p) :
    es.val.Sublist (shapeEdges r p.shape) := by
  have he := es.property
  unfold shapeSpanningEdges at he
  exact (mem_choose.mp (List.mem_filter.mp he).1).1

theorem pieceTreeChoice_isTree (he : ((shapeEdges r p.shape).map Prod.fst).Nodup)
    (hn : 0 < p.shape.length) (es : PieceTreeChoice r p) :
    (pairGraph p.shape.length (es.val.map Prod.fst)).IsTree := by
  have hm := List.mem_filter.mp es.property
  exact (list_graph_isTree_iff p.shape.length (es.val.map Prod.fst)
    (((shapeTreeChoice_subset r p es).map Prod.fst).nodup he)
    (shapeEdges_bounded r p es.val (shapeTreeChoice_subset r p es)) hn).mpr
    ⟨hm.2,by rw [List.length_map]; exact (mem_choose.mp hm.1).2⟩

theorem pairGraph_mono {n : ℕ} {es fs : List Edge} (h : es ⊆ fs) :
    pairGraph n es ≤ pairGraph n fs := by
  intro u v huv
  exact pairGraph_adj_iff.mpr ⟨(pairGraph_adj_iff.mp huv).1,
    (pairGraph_adj_iff.mp huv).2.imp (fun h' => h h') (fun h' => h h')⟩

theorem pairGraph_adj_forward {n : ℕ} {es : List Edge} {u v : Fin n}
    (huv : u.val < v.val) (he : ∀ e ∈ es, e.1 < e.2) :
    (pairGraph n es).Adj u v ↔ (u.val,v.val) ∈ es := by
  rw [pairGraph_adj_iff, or_iff_left (fun h => huv.not_gt (he (v.val,u.val) h))]
  exact and_iff_right (Fin.val_ne_iff.mp huv.ne)

theorem sublist_eq_of_members {T : Type} {l xs ys : List T}
    (hn : l.Nodup) (hx : xs.Sublist l) (hy : ys.Sublist l)
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction l generalizing xs ys with
  | nil => simp_all
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    cases hx with
    | cons _ hx =>
      cases hy with
      | cons _ hy => exact ih hn'.2 hx hy h
      | cons_cons _ hy =>
        exact (hn'.1 (hx.subset ((h a).mpr List.mem_cons_self))).elim
    | cons_cons _ hx =>
      cases hy with
      | cons _ hy =>
        exact (hn'.1 (hy.subset ((h a).mp List.mem_cons_self))).elim
      | cons_cons _ hy =>
        congr 1
        refine ih hn'.2 hx hy fun x => ?_
        by_cases hxa : x = a
        · subst x
          exact ⟨fun hm => (hn'.1 (hx.subset hm)).elim,
            fun hm => (hn'.1 (hy.subset hm)).elim⟩
        · simpa [hxa] using h x

noncomputable def shapeChoiceToTree (he : ((shapeEdges r p.shape).map Prod.fst).Nodup)
    (hn : 0 < p.shape.length) (es : PieceTreeChoice r p) :
    SpanningTrees (pairGraph p.shape.length ((shapeEdges r p.shape).map Prod.fst)) :=
  ⟨_,pairGraph_mono ((shapeTreeChoice_subset r p es).map Prod.fst).subset,
    pieceTreeChoice_isTree r p he hn es⟩

theorem shapeChoiceToTree_bijective (he : ((shapeEdges r p.shape).map Prod.fst).Nodup)
    (hn : 0 < p.shape.length) :
    Function.Bijective (shapeChoiceToTree r p he hn) := by
  classical
  constructor
  · intro x y h
    have hx := shapeTreeChoice_subset r p x
    have hy := shapeTreeChoice_subset r p y
    have hf := congrArg Subtype.val h
    have hxy : ∀ e', e' ∈ x.val ↔ e' ∈ y.val := by
      rintro ⟨⟨a,b⟩,i⟩
      have hiff (L : List (Edge × ℕ)) (hL : L.Sublist (shapeEdges r p.shape))
          (hm : ((a,b),i) ∈ shapeEdges r p.shape) :
          ((a,b),i) ∈ L ↔ (a,b) ∈ L.map Prod.fst := by
        constructor
        · exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩
        · intro h'
          obtain ⟨q,hq,hqe⟩ := List.mem_map.mp h'
          have hv := List.inj_on_of_nodup_map he (hL.subset hq) hm hqe
          exact hv ▸ hq
      by_cases hm : ((a,b),i) ∈ shapeEdges r p.shape
      · have hb := mem_shapeEdges.mp hm
        let u : Fin p.shape.length := ⟨a,hb.1.trans hb.2.1⟩
        let v : Fin p.shape.length := ⟨b,hb.2.1⟩
        rw [hiff x.val hx hm,hiff y.val hy hm,
          ← pairGraph_adj_forward (u := u) (v := v) hb.1
            (fun e he => (shapeEdges_bounded r p _ hx e he).1),
          ← pairGraph_adj_forward (u := u) (v := v) hb.1
            (fun e he => (shapeEdges_bounded r p _ hy e he).1)]
        exact congrArg (fun g : SimpleGraph _ => g.Adj u v) hf |>.to_iff
      · exact ⟨fun he' => (hm (hx.subset he')).elim,
          fun he' => (hm (hy.subset he')).elim⟩
    exact Subtype.ext (sublist_eq_of_members (he.of_map _ ) hx hy hxy)
  · intro T
    let sel := (shapeEdges r p.shape).filter fun e =>
      if ha : e.1.1 < p.shape.length then
        if hb : e.1.2 < p.shape.length then decide (T.val.Adj ⟨e.1.1,ha⟩ ⟨e.1.2,hb⟩)
        else false
      else false
    have hsel := List.filter_sublist (l := shapeEdges r p.shape)
        (p := fun e => if ha : e.1.1 < p.shape.length then
          if hb : e.1.2 < p.shape.length then decide (T.val.Adj ⟨e.1.1,ha⟩ ⟨e.1.2,hb⟩)
          else false else false)
    have hgraph : pairGraph p.shape.length (sel.map Prod.fst) = T.val := by
      ext u v
      rcases lt_trichotomy u.val v.val with huv | huv | huv
      · rw [pairGraph_adj_forward huv (fun e he => (shapeEdges_bounded r p _ hsel e he).1)]
        constructor
        · rintro hm
          obtain ⟨⟨⟨a,b⟩,i⟩,ha,he⟩ := List.mem_map.mp hm
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          exact of_decide_eq_true (by simpa [sel,u.isLt,v.isLt] using (List.mem_filter.mp ha).2)
        · intro ha
          obtain ⟨⟨⟨a,b⟩,i⟩,hm,he⟩ := List.mem_map.mp
            ((pairGraph_adj_forward huv
              (fun e he => (shapeEdges_bounded r p _ (List.Sublist.refl _) e he).1)).mp (T.property.1 ha))
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hm,by simp [u.isLt,v.isLt,ha]⟩,rfl⟩
      · obtain rfl := Fin.ext huv
        simp
      · rw [adj_comm (pairGraph _ _), adj_comm T.val]
        rw [pairGraph_adj_forward huv (fun e he => (shapeEdges_bounded r p _ hsel e he).1)]
        constructor
        · rintro hm
          obtain ⟨⟨⟨a,b⟩,i⟩,ha,he⟩ := List.mem_map.mp hm
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          exact of_decide_eq_true (by simpa [sel,u.isLt,v.isLt] using (List.mem_filter.mp ha).2)
        · intro ha
          obtain ⟨⟨⟨a,b⟩,i⟩,hm,he⟩ := List.mem_map.mp
            ((pairGraph_adj_forward huv
              (fun e he => (shapeEdges_bounded r p _ (List.Sublist.refl _) e he).1)).mp (T.property.1 ha))
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hm,by simp [u.isLt,v.isLt,ha]⟩,rfl⟩
    have hT : (pairGraph p.shape.length (sel.map Prod.fst)).IsTree := hgraph.symm ▸ T.property.2
    have h := (list_graph_isTree_iff p.shape.length (sel.map Prod.fst)
      ((hsel.map Prod.fst).nodup he) (shapeEdges_bounded r p _ hsel) hn).mp hT
    refine ⟨⟨sel,List.mem_filter.mpr ⟨mem_choose.mpr ⟨hsel, ?_⟩, h.1⟩⟩, Subtype.ext hgraph⟩
    simpa using h.2
end
end A355997.Local
end
section
namespace A355997.Local

open scoped BigOperators
end A355997.Local
end
section
namespace A355997.Local

deriving instance DecidableEq for Link

def eligibleProfiles (r : ℕ) : List (List Piece) :=
  (pieceMultisets (r + 3) (shapes r) (r + 3)).filter
    (fun ps => ((targets r).map (multiplicities ps)).sum != 0)

def forestByComponents (t : ℕ) (F : List Link) : Bool :=
  let labels := (components t (F.map fun e => (e.src,e.dst))).toList
  F.length + labels.dedup.length == t

theorem linkForests_sublist {es F : List Link} {groups : Array ℕ}
    (h : F ∈ linkForests es groups) : F.Sublist es := by
  induction es generalizing F groups with
  | nil =>
    simp [linkForests] at h
    subst F
    exact List.Sublist.refl _
  | cons e es ih =>
    unfold linkForests at h
    split at h
    · exact (ih h).cons _
    · rcases List.mem_append.mp h with h | h
      · exact (ih h).cons _
      · obtain ⟨G,hG,rfl⟩ := List.mem_map.mp h
        exact (ih hG).cons_cons _

theorem subsets_eq_sublists'_for_cert {α : Type} (l : List α) : subsets l = l.sublists' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [subsets,List.sublists'_cons,ih]

def linkForestCertificate (r : ℕ) : Bool :=
  (eligibleProfiles r).all fun ps =>
    let es := links r ps
    let t := ps.length
    decide es.Nodup &&
      es.all (fun e => e.src < e.dst && e.dst < t && 2 ≤ e.matching.length) &&
      let a := linkForests es (List.range t).toArray
      let b := (subsets es).filter (forestByComponents t)
      decide a.Nodup && a.all (forestByComponents t) && a.length == b.length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem linkForestCertificate_holds (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ 3) :
    linkForestCertificate r = true := by
  interval_cases r <;> decide +kernel

theorem certified_linkForests {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ 3)
    {ps : List Piece} (hp : ps ∈ eligibleProfiles r) :
    let es := links r ps
    let t := ps.length
    es.Nodup ∧ (∀ e ∈ es, e.src < e.dst ∧ e.dst < t ∧ 2 ≤ e.matching.length) ∧
      (linkForests es (List.range t).toArray).Nodup ∧
        ∀ F, F ∈ linkForests es (List.range t).toArray ↔
          F ∈ subsets es ∧ forestByComponents t F = true := by
  have h := List.all_eq_true.mp (linkForestCertificate_holds r hr₁ hr₂) ps hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hnd,he⟩,⟨⟨hna,ha⟩,heq⟩⟩
  let es := links r ps
  let t := ps.length
  let a := linkForests es (List.range t).toArray
  let b := (subsets es).filter (forestByComponents t)
  have hb : b.Nodup := by
    unfold b
    rw [subsets_eq_sublists'_for_cert]
    exact (List.nodup_sublists'.mpr hnd).filter _
  have hsub : a ⊆ b := by
    intro F hF
    exact List.mem_filter.mpr ⟨(subsets_eq_sublists'_for_cert es).symm ▸
      (List.mem_sublists'.mpr (linkForests_sublist hF)),ha F hF⟩
  have hset : a.toFinset = b.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hl))
    · rw [List.toFinset_card_of_nodup hb,List.toFinset_card_of_nodup hna,heq]
  refine ⟨hnd,fun e h => ⟨(he e h).1.1,(he e h).1.2,(he e h).2⟩,hna,fun F => ?_⟩
  rw [← List.mem_toFinset,hset,List.mem_toFinset]
  exact List.mem_filter
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open scoped Classical BigOperators
section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)
variable {C : AnchoredCore (Fin n) r}
variable (e : ProfileChart (fullPieceEmbedding (n := n) hr hp) C)
variable (h : ∀ b : fullPieceIndex n ps, Nonempty (FullPieceVertex b))

noncomputable def chartLinkVals {F : List Link} (hF : F ⊆ links r ps) :
    {l // l ∈ F} ≃ ↑(chartLinks hr hp e h F hF) :=
  Equiv.ofBijective
    (fun l => ⟨chartLinkEquiv hr hp e h ⟨l.val,hF l.property⟩,
      (mem_chartLinks hr hp e h hF _).mpr ⟨l,rfl⟩⟩)
    ⟨fun x y he => by
      apply Subtype.ext
      exact congrArg (fun x : {l // l ∈ links r ps} => x.val)
        ((chartLinkEquiv hr hp e h).injective (congrArg Subtype.val he)),
      fun m => by
        obtain ⟨l,he⟩ := (mem_chartLinks hr hp e h hF _).mp m.property
        exact ⟨l,Subtype.ext he⟩⟩

theorem chartLinks_card {F : List Link} (hF : F ⊆ links r ps) (hn : F.Nodup) :
    (chartLinks hr hp e h F hF).card = F.length := by
  rw [← Fintype.card_coe,← Fintype.card_congr (chartLinkVals hr hp e h hF),
    ← Fintype.card_congr (List.Nodup.getEquiv F hn),Fintype.card_fin]

theorem chartLinks_subset_iff {F J : List Link}
    (hF : F ⊆ links r ps) (hJ : J ⊆ links r ps) :
    chartLinks hr hp e h J hJ ⊆ chartLinks hr hp e h F hF ↔ J ⊆ F := by
  constructor
  · intro hh l hl
    obtain ⟨k,he⟩ := (mem_chartLinks hr hp e h hF _).mp
      (hh ((mem_chartLinks hr hp e h hJ _).mpr ⟨⟨l,hl⟩,rfl⟩))
    have he' : k.val = l := congrArg Subtype.val ((chartLinkEquiv hr hp e h).injective he)
    exact he' ▸ k.property
  · intro hh m hm
    obtain ⟨l,rfl⟩ := (mem_chartLinks hr hp e h hJ _).mp hm
    exact (mem_chartLinks hr hp e h hF _).mpr ⟨⟨l.val,hh l.property⟩,rfl⟩

theorem chartLinks_all (s : Finset (NontrivialMark C)) :
    ∃ J ∈ subsets (links r ps), ∃ hJ : J ⊆ links r ps, chartLinks hr hp e h J hJ = s := by
  let J := (links r ps).filter fun l => if hl : l ∈ links r ps then
    chartLinkEquiv hr hp e h ⟨l,hl⟩ ∈ s else False
  have hf : J.Sublist (links r ps) := List.filter_sublist
  refine ⟨J,(subsets_eq_sublists' _) ▸ List.mem_sublists'.mpr hf,hf.subset,?_⟩
  ext m
  rw [mem_chartLinks]
  constructor
  · rintro ⟨l,rfl⟩
    have hh := (List.mem_filter.mp l.property).2
    simpa only [dif_pos (hf.subset l.property),decide_eq_true_eq] using hh
  · intro hm
    let l := (chartLinkEquiv hr hp e h).symm m
    have hE := (chartLinkEquiv hr hp e h).apply_symm_apply m
    have hmem : l.val ∈ J := List.mem_filter.mpr ⟨l.property,by
      simp only [dif_pos l.property,decide_eq_true_eq]
      exact hE.symm ▸ hm⟩
    exact ⟨⟨l.val,hmem⟩,hE⟩

theorem groupEdges_bounds {F : List Link} (hF : F ⊆ links r ps) :
    ∀ d ∈ groupEdges F, d.1 < d.2 ∧ d.2 < ps.length := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact ⟨(mem_links_iff.mp (hF hl)).1,(mem_links_iff.mp (hF hl)).2.1⟩

theorem chartLinkLinks_eq_iff {F : List Link} (hF : F ⊆ links r ps) (a b : {l // l ∈ F}) :
    coreMarkLink C (chartLinkEquiv hr hp e h ⟨a.val,hF a.property⟩) =
      coreMarkLink C (chartLinkEquiv hr hp e h ⟨b.val,hF b.property⟩) ↔
        (a.val.src,a.val.dst) = (b.val.src,b.val.dst) := by
  let da := linkData (r := r) ⟨a.val,hF a.property⟩
  let db := linkData (r := r) ⟨b.val,hF b.property⟩
  let q := profileChartBlocks C (fullPieceEmbedding hr hp) e h
  let p (i : Fin ps.length) := q (Sum.inl i)
  have hinj : Function.Injective p := q.injective.comp Sum.inl_injective
  change s(p da.i,p da.j) = s(p db.i,p db.j) ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨hi,hj⟩ | ⟨hi,hj⟩)
    · exact Prod.ext (da.src.trans ((congrArg Fin.val (hinj hi)).trans db.src.symm))
        (da.dst.trans ((congrArg Fin.val (hinj hj)).trans db.dst.symm))
    · have h₁ := da.hlt
      have h₂ := db.hlt
      rw [hinj hi,hinj hj] at h₁
      exact (lt_asymm h₁ h₂).elim
  · intro he
    exact Or.inl ⟨congrArg p (Fin.ext (da.src.symm.trans ((Prod.mk.inj he).1.trans db.src))),
      congrArg p (Fin.ext (da.dst.symm.trans ((Prod.mk.inj he).2.trans db.dst)))⟩

theorem chartLinks_admissible_iff {F : List Link} (hF : F ⊆ links r ps) (hn : F.Nodup) :
    AdmissibleMarks C.graph (coreMarkLink C) (chartLinks hr hp e h F hF) ↔
    forestByComponents ps.length F = true := by
  unfold forestByComponents
  rw [beq_iff_eq, ← List.length_map (f := fun l : Link => (l.src,l.dst)) (as := F)]
  change _ ↔ (groupEdges F).length + (components ps.length (groupEdges F)).toList.dedup.length = ps.length
  rw [forest_by_count_iff _ _ (groupEdges_bounds (r := r) hF)]
  unfold AdmissibleMarks
  change _ ∧ (quotientMarks C _).IsAcyclic ↔ _
  rw [← (profileQuotientIso hr hp e h F hF).isAcyclic_iff,isAcyclic_withIsolates_iff]
  apply and_congr_left'
  rw [show (groupEdges F).Nodup ↔
      Function.Injective (fun x : {l // l ∈ F} => (x.val.src,x.val.dst)) from by
        rw [groupEdges,List.nodup_map_iff_inj_on hn]
        exact ⟨fun f a b h => Subtype.ext (f a.val a.property b.val b.property h),
          fun f a ha b hb h => congrArg Subtype.val (@f ⟨a,ha⟩ ⟨b,hb⟩ h)⟩]
  let ev := chartLinkVals hr hp e h hF
  constructor
  · intro hinj x y he
    apply ev.injective
    apply hinj
    exact (chartLinkLinks_eq_iff hr hp e h hF x y).mpr he
  · intro hinj x y he
    obtain ⟨a,rfl⟩ := ev.surjective x
    obtain ⟨b,rfl⟩ := ev.surjective y
    exact congrArg ev (hinj ((chartLinkLinks_eq_iff hr hp e h hF a b).mp he))
end
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open scoped Classical BigOperators
theorem spanningTrees_subsingleton {V : Type} [Unique V] (G : SimpleGraph V) :
    Nat.card (SpanningTrees G) = 1 := by
  have hG : G = ⊥ := by
    ext a b
    rw [Subsingleton.elim b a]
    exact iff_of_false (G.irrefl) (by simp)
  have hc : (⊥ : SimpleGraph V).Connected :=
    { preconnected := fun a b => by
        rw [Subsingleton.elim b a]
      nonempty := ⟨default⟩ }
  have ht : (⊥ : SimpleGraph V).IsTree := ⟨hc,isAcyclic_bot⟩
  let : Unique (SpanningTrees G) :=
    { default := ⟨⊥,bot_le,ht⟩
      uniq := fun T => Subtype.ext (le_bot_iff.mp (hG ▸ T.property.1)) }
  let : Fintype (SpanningTrees G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_unique]

theorem pairGraph_eq_edgeGraph (n : ℕ) (es : List Edge) :
    pairGraph n es = edgeGraph n es := by
  ext u v
  simp [pairGraph_adj_iff,edgeGraph,adjBit,Fin.ext_iff]

theorem groupEdges_bounded {r : ℕ} {ps : List Piece} {F : List Link}
    (hF : F ⊆ links r ps) :
    ∀ d ∈ groupEdges F, d.1 < ps.length ∧ d.2 < ps.length :=
  fun d hd => ⟨((groupEdges_bounds hF d hd).1).trans (groupEdges_bounds hF d hd).2,
    (groupEdges_bounds hF d hd).2⟩
section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)
variable {C : AnchoredCore (Fin n) r}
variable (e : ProfileChart (fullPieceEmbedding (n := n) hr hp) C)
variable (h : ∀ b : fullPieceIndex n ps, Nonempty (FullPieceVertex b))

theorem chartedBlockTreeCount (hps : ps ∈ pieceCostSet r)
    (hn : nontrivialTreeAssignments r ps ≠ 0)
    {F J : List Link} (hF : F ∈ forestsFor r ps) (hJ : J ∈ subsets F)
    (hJ' : J ⊆ links r ps)
    (c : (ChartMatched hr hp e h J hJ').ConnectedComponent)
    (b : (pairGraph ps.length (groupEdges J)).ConnectedComponent)
    (hc : chartMatchedComponents hr hp e h J hJ' c = .inl b) :
    (Nat.card (SpanningTrees c.toSimpleGraph) : ℚ) =
      blockTreeCount ps J (CompGroup J (groupEdges_bounded hJ') b) := by
  let group := CompGroup J (groupEdges_bounded hJ') b
  have hg : group ∈ localGroups ps.length J := compGroup_mem J _ b
  have hcov : coveredInput (blockTreeCountInput ps J group) = true := by
    apply List.all_eq_true.mp (graphInputs_covered r hr.1 hr.2)
    exact List.mem_flatMap.mpr ⟨ps,List.mem_filter.mpr ⟨hps,bne_iff_ne.mpr hn⟩,
      List.mem_flatMap.mpr ⟨F,hF,List.mem_flatMap.mpr ⟨J,hJ,List.mem_map.mpr ⟨group,hg,rfl⟩⟩⟩⟩
  have hh : blockNamesCertificate ps J group = true := by
    have hP := List.all_eq_true.mp (allBlockNamesCertificate_holds r hr.1 hr.2) ps hps
    change ((nontrivialTreeAssignments r ps == 0) || (forestsFor r ps).all (fun F =>
      (subsets F).all (fun J => (localGroups ps.length J).all (blockNamesCertificate ps J)))) = true at hP
    have hn' : (nontrivialTreeAssignments r ps == 0) = false := by simp [hn]
    rw [hn',Bool.false_or] at hP
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hP F hF) J hJ) group hg
  have hB := (show blockTreeCountInput ps J group = blockIndexedEdges ps J group from rfl)
  rw [blockNamesCertificate,← hB] at hh
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  let a := blockTreeCountInput ps J group
  have hBnd (d : Edge) (hd : d ∈ a.2) : d.1 < a.1 ∧ d.2 < a.1 := by
    unfold coveredInput at hcov
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hcov
    exact ⟨(hcov.1.2 d hd).1,(hcov.1.2 d hd).2⟩
  have hre := pairGraphNamedIso (blockCellNames ps group) hh.1.2 hh.1.1.symm a.2 hBnd
  rw [hh.2,pairGraph_eq_edgeGraph] at hre
  let hf := (profileBlockIso hr hp e h J hJ' (groupEdges_bounded hJ') c b hc).trans hre.symm
  rw [Nat.card_congr (spanningTreesIso hf)]
  rw [blockTreeCount_eq_input]
  exact (coveredInput_correct hcov).symm

theorem chartedWeight (hps : ps ∈ pieceCostSet r) (hn : nontrivialTreeAssignments r ps ≠ 0)
    {F J : List Link} (hF : F ∈ forestsFor r ps) (hJ : J ∈ subsets F)
    (hJ' : J ⊆ links r ps) :
    markedWeight C (chartLinks hr hp e h J hJ') = weight ps J := by
  let G := ChartMatched hr hp e h J hJ'
  let Q := pairGraph ps.length (groupEdges J)
  let E := chartMatchedComponents hr hp e h J hJ'
  let f (x : Q.ConnectedComponent ⊕ IsolateIndex (n := n) (ps := ps)) : ℚ :=
    Sum.elim (fun b => (blockTreeCount ps J (CompGroup J (groupEdges_bounded hJ') b) : ℚ)) (fun _ => 1) x
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let : Fintype Q.ConnectedComponent := Fintype.ofFinite _
  have hh (c : G.ConnectedComponent) : (Nat.card (SpanningTrees c.toSimpleGraph) : ℚ) = f (E c) := by
    cases he : E c with
    | inl b => exact chartedBlockTreeCount hr hp e h hps hn hF hJ hJ' c b he
    | inr i =>
      let eq := (chartMatchedFiberEquiv hr hp e h J hJ' c).trans (Equiv.subtypeEquivRight
        (fun v => by change (profileProjection J v.1 = E c) ↔ _; rw [he]))
      let : Unique {v : (Σ b : fullPieceIndex n ps, FullPieceVertex b) //
          profileProjection J v.1 = .inr i} := profileFiberIsolate_unique J i
      let : Unique c := (Equiv.uniqueCongr eq).symm inferInstance
      rw [spanningTrees_subsingleton]
      rfl
  unfold markedWeight weight
  congr 1
  push_cast
  change (∏ c : G.ConnectedComponent, (Nat.card (SpanningTrees c.toSimpleGraph) : ℚ)) = _
  rw [Fintype.prod_equiv E _ f hh,Fintype.prod_sum_type]
  rw [show (∏ i : IsolateIndex (n := n) (ps := ps), f (.inr i)) = 1 from by simp [f],mul_one]
  rw [localGroups_repr,List.map_map,List.map_map]
  let g (k : ℕ) := (blockTreeCount ps J (groupAt ps.length J k) : ℚ)
  change (∏ b : Q.ConnectedComponent, f (.inl b)) = ((groupRepresentatives ps.length J).map g).prod
  rw [listMapProd_eq_prod_toFinset _ (groupRepresentatives_nodup _ _)]
  conv_rhs => rw [← Finset.prod_coe_sort]
  let j := (groupComponentEquiv ps.length J (groupEdges_bounded hJ')).trans
    (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
  exact Fintype.prod_equiv j (fun b => f (.inl b)) (fun k => g k.val) (fun _ => rfl)
end
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open scoped Classical BigOperators
theorem listSum_member {E : Type} [DecidableEq E] (l : List E) (hn : l.Nodup) (f : E → ℚ) :
    (l.map f).sum = ∑ x : {x // x ∈ l}, f x.val := by
  let i := List.Nodup.getEquiv l hn
  rw [← Fintype.sum_equiv i (fun j => f l[j.val]) (fun x => f x.val) (fun _ => rfl), ← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l f).symm
section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)
variable {C : AnchoredCore (Fin n) r}
variable (e : ProfileChart (fullPieceEmbedding (n := n) hr hp) C)
variable (h : ∀ b : fullPieceIndex n ps, Nonempty (FullPieceVertex b))

theorem markedLink_match_card (l : {l : Link // l ∈ links r ps}) :
    Nat.card (coreMarks C (chartLinkEquiv hr hp e h l)) = l.val.matching.length := by
  let d := linkData l
  let p := fullPieceEmbedding (n := n) hr hp
  let q := profileChartBlocks C p e h
  let a : fullPieceIndex n ps := .inl d.i
  let b : fullPieceIndex n ps := .inl d.j
  let z : Fin r → ZMod 2 := additiveWord r d.z.val
  have hne : q a ≠ q b := q.injective.ne (Sum.inl_injective.ne d.hlt.ne)
  let shift := z + (chartShift p C e h a + chartShift p C e h b)
  change Nat.card (matchedEdges C (s(q a,q b),shift)) = _
  rw [← Nat.card_congr (matchingOrientationEquiv C (z := shift) hne),
    ← Nat.card_congr (chartMatchingEquiv p C e h a b z)]
  exact (profileCoordinateMatch_card hr hp d.i d.j d.z).trans (congrArg List.length d.matching_eq.symm)

theorem chartLink_product {F : List Link} (hF : F ⊆ links r ps) (hnd : F.Nodup) :
    (∏ l ∈ chartLinks hr hp e h F hF, (Nat.card (coreMarks C l) : ℚ)) =
      (F.map fun l => (l.matching.length : ℚ)).prod := by
  rw [listMapProd_eq_prod_toFinset F hnd]
  conv_lhs => rw [← Finset.prod_coe_sort]
  conv_rhs => rw [← Finset.prod_coe_sort]
  let eqv := (chartLinkVals hr hp e h hF).symm.trans
    (Equiv.subtypeEquivRight fun l => (List.mem_toFinset (a := l)).symm)
  refine Fintype.prod_equiv eqv
    (fun m => (Nat.card (coreMarks C m.val) : ℚ))
    (fun l => (l.val.matching.length : ℚ)) ?_
  intro m
  obtain ⟨l,rfl⟩ := (chartLinkVals hr hp e h hF).surjective m
  change (Nat.card (coreMarks C (chartLinkEquiv hr hp e h ⟨l.val,hF l.property⟩)) : ℚ) =
    ((eqv (chartLinkVals hr hp e h hF l)).val.matching.length : ℚ)
  rw [show (eqv (chartLinkVals hr hp e h hF l)).val = l.val by
    change ((chartLinkVals hr hp e h hF).symm (chartLinkVals hr hp e h hF l)).val = l.val
    rw [Equiv.symm_apply_apply]]
  exact_mod_cast markedLink_match_card hr hp e h ⟨l.val,hF l.property⟩

theorem chartLink_mass {F : List Link} (hF : F ⊆ links r ps) :
    (∏ c ∈ @Finset.univ (ChartQuotient hr hp e h F hF).ConnectedComponent (Fintype.ofFinite _),
      (Nat.card {v : Fin n // (ChartQuotient hr hp e h F hF).connectedComponentMk
          (C.graph.connectedComponentMk v) = c} : ℚ)) = mass ps F := by
  let Q := ChartQuotient hr hp e h F hF
  let E := chartQuotientComponents hr hp e h F hF
  let f (x : Q.ConnectedComponent) :=
    Nat.card {v : Fin n // Q.connectedComponentMk (C.graph.connectedComponentMk v) = x}
  let H := pairGraph ps.length (groupEdges F)
  let g (x : H.ConnectedComponent ⊕ IsolateIndex (n := n) (ps := ps)) : ℕ :=
    Sum.elim (fun b => Nat.card {v : ActiveVertex (ps := ps) // H.connectedComponentMk v.1 = b}) (fun _ => 1) x
  let : Fintype Q.ConnectedComponent := Fintype.ofFinite _
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hf (c : Q.ConnectedComponent) : f c = g (E c) := by
    change Nat.card _ = _
    rw [Nat.card_congr (chartQuotientFiberEquiv hr hp e h F hF c)]
    change Nat.card {v : (Σ b : fullPieceIndex n ps, FullPieceVertex b) // profileProjection F v.1 = E c} = _
    cases he : E c with
    | inl b => exact Nat.card_congr (profileFiberActive (n := n) F b)
    | inr b =>
      let : Unique {v : (Σ b : fullPieceIndex n ps, FullPieceVertex b) // profileProjection F v.1 = .inr b} :=
        profileFiberIsolate_unique F b
      let : Fintype {v : (Σ b : fullPieceIndex n ps, FullPieceVertex b) // profileProjection F v.1 = .inr b} :=
        Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card,Fintype.card_unique]
      rfl
  rw [← Nat.cast_prod]
  apply congrArg (fun k : ℕ => (k : ℚ))
  change ∏ c : Q.ConnectedComponent, f c = _
  rw [Fintype.prod_equiv E f g hf,Fintype.prod_sum_type]
  rw [show (∏ i : IsolateIndex (n := n) (ps := ps), g (.inr i)) = 1 by simp [g],mul_one]
  exact (mass_eq_component_mass ps F (groupEdges_bounded hF)).symm

theorem chartForestSumWeight (hm : Nat.card C.graph.edgeSet = r+3)
    {F : List Link} (hF : F ⊆ links r ps) (hnd : F.Nodup) :
    forestSumWeight C.graph (coreMarkLink C) (coreMarks C) (chartLinks hr hp e h F hF) =
      (F.map fun l => (l.matching.length : ℚ)).prod *
        (n : ℚ) ^ ((n : ℤ) - r - F.length - 5) * mass ps F := by
  unfold forestSumWeight
  rw [chartLink_product hr hp e h hF hnd,chartLinks_card hr hp e h hF hnd,Fintype.card_fin,hm]
  let Q := ChartQuotient hr hp e h F hF
  change _ * ((∏ c ∈ @Finset.univ Q.ConnectedComponent (Fintype.ofFinite _),
      (Nat.card {v : Fin n // Q.connectedComponentMk (C.graph.connectedComponentMk v) = c} : ℚ))) = _
  rw [chartLink_mass hr hp e h hF]

  have he : (n : ℤ) - ((r+3 : ℕ) : ℤ) - F.length - 2 =
      (n : ℤ) - r - F.length - 5 := by push_cast; ring
  rw [he]

theorem chartTransform (hps : ps ∈ pieceCostSet r) (hn : nontrivialTreeAssignments r ps ≠ 0)
    {F : List Link} (hF : F ∈ forestsFor r ps)
    (hF' : F ⊆ links r ps) (hnd : F.Nodup) :
    transform (markedWeight C) (chartLinks hr hp e h F hF') = mobius ps F := by
  unfold transform mobius
  have hs (J : List Link) (hJ : J ∈ subsets F) : J.Sublist F :=
    List.mem_sublists'.mp ((subsets_eq_sublists' F) ▸ hJ)
  let f (J : {J : List Link // J ∈ subsets F}) :=
    chartLinks hr hp e h J.val (fun _ hmem => hF' ((hs J.val J.property).subset hmem))
  have hfn (J : {J : List Link // J ∈ subsets F}) :
      f J ∈ (chartLinks hr hp e h F hF').powerset :=
    Finset.mem_powerset.mpr ((chartLinks_subset_iff hr hp e h hF' _).mpr (hs J.val J.property).subset)
  let ev : {J : List Link // J ∈ subsets F} ≃ ↑(chartLinks hr hp e h F hF').powerset :=
    Equiv.ofBijective (fun J => ⟨f J,hfn J⟩) ⟨by
      intro J K hEq
      have he : f J = f K := congrArg Subtype.val hEq
      apply Subtype.ext
      apply sublist_eq_of_members hnd (hs J.val J.property) (hs K.val K.property)
      intro l
      exact ⟨fun hm => (chartLinks_subset_iff hr hp e h _ _).mp he.le hm,
        fun hm => (chartLinks_subset_iff hr hp e h _ _).mp he.symm.le hm⟩,
      by
        intro s
        have hsub := Finset.mem_powerset.mp s.property
        obtain ⟨J,hJ,hJ',hJ''⟩ := chartLinks_all hr hp e h s.val
        have hJF : J ⊆ F := (chartLinks_subset_iff hr hp e h hF' hJ').mp (hJ'' ▸ hsub)
        let K := F.filter (fun l => decide (l ∈ J))
        have hK : K.Sublist F := List.filter_sublist
        have hK' : K ∈ subsets F := (subsets_eq_sublists' F).symm ▸ List.mem_sublists'.mpr hK
        refine ⟨⟨K,hK'⟩,Subtype.ext ?_⟩
        change f ⟨K,hK'⟩ = _
        rw [← hJ'']
        have hmem (l : Link) : l ∈ K ↔ l ∈ J := by
          simp only [K,List.mem_filter,decide_eq_true_eq]
          exact ⟨And.right,fun hh => ⟨hJF hh,hh⟩⟩
        exact le_antisymm ((chartLinks_subset_iff hr hp e h hJ' _).mpr (fun _ hh => (hmem _).mp hh))
          ((chartLinks_subset_iff hr hp e h _ hJ').mpr (fun _ hh => (hmem _).mpr hh))⟩
  have hnd' : (subsets F).Nodup := by
    rw [subsets_eq_sublists']
    exact List.nodup_sublists'.mpr hnd
  let g (J : {J : List Link // J ∈ subsets F}) :=
    (-1 : ℚ) ^ (F.length-J.val.length) * weight ps J.val
  rw [listSum_member (subsets F) hnd' (fun J => (-1 : ℚ) ^ (F.length-J.length) * weight ps J),
    ← Finset.sum_coe_sort]
  symm
  refine Fintype.sum_equiv ev g _ (fun J => ?_)
  change g J = (-1 : ℚ) ^ ((chartLinks hr hp e h F hF').card - (f J).card) * markedWeight C (f J)
  rw [chartLinks_card hr hp e h hF' hnd]
  have hsize : (f J).card = J.val.length :=
    chartLinks_card hr hp e h _ ((hs J.val J.property).nodup hnd)
  have hw : markedWeight C (f J) = weight ps J.val :=
    chartedWeight hr hp e h hps hn hF J.property _
  rw [hsize,hw]
end

section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)
variable {C : AnchoredCore (Fin n) r}
variable (e : ProfileChart (fullPieceEmbedding (n := n) hr hp) C)
variable (h : ∀ b : fullPieceIndex n ps, Nonempty (FullPieceVertex b))

def profileForestWeight (n r : ℕ) (ps : List Piece) (F : List Link) : ℚ :=
  (F.map fun l => (l.matching.length : ℚ)).prod *
    (n : ℚ) ^ ((n : ℤ) - r - F.length - 5) * mass ps F * mobius ps F

def profileForestTotal (n r : ℕ) (ps : List Piece) : ℚ :=
  ((forestsFor r ps).map (profileForestWeight n r ps)).sum

noncomputable def chartForestsEquiv (hP : ps ∈ eligibleProfiles r) :
    {F // F ∈ forestsFor r ps} ≃ ↑((Finset.univ : Finset (NontrivialMark C)).powerset.filter
        (AdmissibleMarks C.graph (coreMarkLink C))) := by
  have H := certified_linkForests hr.1 hr.2 hP
  have hnd := H.1
  have hForest := H.2.2.2
  let S := (Finset.univ : Finset (NontrivialMark C)).powerset.filter (AdmissibleMarks C.graph (coreMarkLink C))
  have sF (F : {F // F ∈ forestsFor r ps}) : F.val.Sublist (links r ps) := linkForests_sublist F.property
  let f (F : {F // F ∈ forestsFor r ps}) := chartLinks hr hp e h F.val (sF F).subset
  have fs (F : {F // F ∈ forestsFor r ps}) : f F ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (chartLinks_admissible_iff hr hp e h _ ((sF F).nodup hnd)).mpr
        ((hForest F.val).mp F.property).2⟩
  refine Equiv.ofBijective (fun F => ⟨f F,fs F⟩) ⟨?_,?_⟩
  · intro F J he
    have hE : f F = f J := congrArg Subtype.val he
    apply Subtype.ext
    apply sublist_eq_of_members hnd (sF F) (sF J)
    intro l
    exact ⟨fun hm => (chartLinks_subset_iff hr hp e h _ _).mp hE.le hm,
      fun hm => (chartLinks_subset_iff hr hp e h _ _).mp hE.symm.le hm⟩
  · intro s
    obtain ⟨F,hF,hF',he⟩ := chartLinks_all hr hp e h s.val
    have H : (forestByComponents ps.length F) = true := by
      have hsub := List.mem_sublists'.mp ((subsets_eq_sublists' _) ▸ hF)
      apply (chartLinks_admissible_iff hr hp e h hF' (hsub.nodup hnd)).mp
      rw [he]
      exact (Finset.mem_filter.mp s.property).2
    have hF'': F ∈ forestsFor r ps := (hForest F).mpr ⟨hF,H⟩
    exact ⟨⟨F,hF''⟩,Subtype.ext he⟩

theorem chartForestsEquiv_apply (hP : ps ∈ eligibleProfiles r) (F : {F // F ∈ forestsFor r ps}) :
    (chartForestsEquiv hr hp e h hP F).val =
      chartLinks hr hp e h F.val (linkForests_sublist F.property).subset := rfl


theorem listSum_finset_equiv {A B : Type} [DecidableEq A]
    (l : List A) (hl : l.Nodup) (s : Finset B) (e : {a // a ∈ l} ≃ ↑s)
    (f : A → ℚ) (g : B → ℚ) (h : ∀ a, f a.val = g (e a).val) :
    (l.map f).sum = ∑ b ∈ s, g b :=
  (listSum_member l hl f).trans
    ((Fintype.sum_equiv e (fun a => f a.val) (fun b => g b.val) h).trans (Finset.sum_coe_sort s g))

include hr hp e h in
theorem coreForestContribution_profile (hm : Nat.card C.graph.edgeSet = r+3)
    (hps : ps ∈ pieceCostSet r) (hn : nontrivialTreeAssignments r ps ≠ 0) :
    coreForestContribution C = profileForestTotal n r ps := by
  have hP : ps ∈ eligibleProfiles r := List.mem_filter.mpr ⟨hps,bne_iff_ne.mpr hn⟩
  have H := certified_linkForests hr.1 hr.2 hP
  let s := (Finset.univ : Finset (NontrivialMark C)).powerset.filter (AdmissibleMarks C.graph (coreMarkLink C))
  let g (J : Finset (NontrivialMark C)) := forestSumWeight C.graph (coreMarkLink C) (coreMarks C) J *
    transform (markedWeight C) J
  have hsum : profileForestTotal n r ps = ∑ J ∈ s, g J := by
    refine listSum_finset_equiv (forestsFor r ps) H.2.2.1 s (chartForestsEquiv hr hp e h hP)
      (profileForestWeight n r ps) g ?_
    intro F
    rw [chartForestsEquiv_apply]
    let hsub := linkForests_sublist F.property
    have hd := hsub.nodup H.1
    exact congrArg₂ (· * ·) (chartForestSumWeight hr hp e h hm hsub.subset hd).symm
      (chartTransform hr hp e h hps hn F.property hsub.subset hd).symm
  rw [hsum,coreForestContribution]
  apply Finset.sum_congr
  · ext F
    simp only [s,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
  · intros
    rfl
end
end A355997.Local
end
section
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {A : Type} {d : ℕ} {T : SimpleGraph A} [Fintype T.edgeSet]

theorem cubeMap_rename_axes (hT : T.IsTree) (c : T.edgeSet → Fin d) (root : A)
    (e : Fin d ≃ Fin d) (x : Fin d → Fin 2) :
    (fun v i => cubeMap T (e ∘ c) root (x ∘ e.symm) v (e i)) = cubeMap T c root x := by
  refine equal_of_edges_and_root hT.connected (fun u v huv i => ?_) root ?_
  · rw [cubeMap_changes_iff T hT (e ∘ c) root (x ∘ e.symm) huv (e i),
      cubeMap_changes_iff T hT c root x huv i]
    exact e.injective.eq_iff
  · funext i
    rw [cubeMap_root T, cubeMap_root T]
    exact congrArg x (e.symm_apply_apply i)

theorem cubeMap_rename_injective_iff (hT : T.IsTree) (c : T.edgeSet → Fin d) (root : A)
    (e : Fin d ≃ Fin d) (x : Fin d → Fin 2) :
    Function.Injective (cubeMap T (e ∘ c) root (x ∘ e.symm)) ↔
      Function.Injective (cubeMap T c root x) := by
  have he := cubeMap_rename_axes hT c root e x
  rw [← he]
  constructor
  · intro h u v huv
    apply h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun huv j
  · intro h u v huv
    apply h
    funext i
    exact congrFun huv (e i)

theorem cubeMap_rename_graph_eq (hT : T.IsTree) (c : T.edgeSet → Fin d) (root : A)
    (e : Fin d ≃ Fin d) (x : Fin d → Fin 2) :
    (cubeGraph d).comap (cubeMap T (e ∘ c) root (x ∘ e.symm)) =
      (cubeGraph d).comap (cubeMap T c root x) := by
  have he := cubeMap_rename_axes hT c root e x
  have hcoord (u : A) (j : Fin d) :
      cubeMap T (e ∘ c) root (x ∘ e.symm) u (e j) = cubeMap T c root x u j :=
    congrFun (congrFun he u) j
  ext u v
  constructor
  · rintro ⟨i, hi, hrest⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j, by simpa only [hcoord] using hi,
      fun k hk => by simpa only [hcoord] using hrest (e k) (e.injective.ne hk)⟩
  · rintro ⟨i, hi, hrest⟩
    refine ⟨e i, by simpa only [hcoord] using hi, fun j hj => ?_⟩
    obtain ⟨k,rfl⟩ := e.surjective j
    simpa only [hcoord] using hrest k (fun h => hj (congrArg e h))

theorem multiplicity_rename (c : T.edgeSet → Fin d) (e : Fin d ≃ Fin d) (i : Fin d) :
    multOf (e ∘ c) (e i) = multOf c i := by
  simp [multOf, e.injective.eq_iff]

theorem repeatedAxes_rename (c : T.edgeSet → Fin d) (e : Fin d ≃ Fin d) :
    repeatedAxes (e ∘ c) = (repeatedAxes c).map e.toEmbedding := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp [repeatedAxes, multiplicity_rename]
end
end A355997
namespace A355997

open SimpleGraph
open scoped BigOperators Classical
section RepeatedAxisSum

variable {n d : ℕ} (root : Fin n)

abbrev ColoredTree := Σ T : Tree n, Colors d T root

noncomputable def treeRepeatedAxes (x : ColoredTree (d := d) root) : Finset (Fin d) :=
  repeatedAxes x.2.val

noncomputable def coloredWeight (x : ColoredTree (d := d) root) : ℚ :=
  (1 : ℚ) / Nat.card
    (SpanningTrees ((OMA.S_oeis_a355997.cubeGraph d).comap
      (cubeMap x.1.val x.2.val root (fun _ => 0))))

noncomputable def coloredTreeRename (e : Equiv.Perm (Fin d)) :
    ColoredTree (d := d) root ≃ ColoredTree (d := d) root where
  toFun x := ⟨x.1, ⟨e ∘ x.2.val, e.surjective.comp x.2.property.1,
    (cubeMap_rename_injective_iff x.1.property x.2.val root e (fun _ => 0)).mpr
      x.2.property.2⟩⟩
  invFun x := ⟨x.1, ⟨e.symm ∘ x.2.val, e.symm.surjective.comp x.2.property.1,
    (cubeMap_rename_injective_iff x.1.property x.2.val root e.symm (fun _ => 0)).mpr
      x.2.property.2⟩⟩
  left_inv _ := Sigma.ext rfl (heq_of_eq (Subtype.ext (funext (fun _ => e.symm_apply_apply _))))
  right_inv _ := Sigma.ext rfl (heq_of_eq (Subtype.ext (funext (fun _ => e.apply_symm_apply _))))

theorem treeRepeatedAxes_rename (e : Equiv.Perm (Fin d)) (x : ColoredTree (d := d) root) :
    treeRepeatedAxes root (coloredTreeRename root e x) =
      (treeRepeatedAxes root x).map e.toEmbedding :=
  repeatedAxes_rename x.2.val e

theorem coloredWeight_rename (e : Equiv.Perm (Fin d)) (x : ColoredTree (d := d) root) :
    coloredWeight root (coloredTreeRename root e x) = coloredWeight root x := by
  have h := cubeMap_rename_graph_eq x.1.property x.2.val root e (fun _ => 0)
  apply congrArg (fun G : SimpleGraph (Fin n) => (1 : ℚ) / Nat.card (SpanningTrees G))
  change (OMA.S_oeis_a355997.cubeGraph d).comap
      (cubeMap x.1.val (e ∘ x.2.val) root ((fun _ => 0) ∘ e.symm)) =
    (OMA.S_oeis_a355997.cubeGraph d).comap (cubeMap x.1.val x.2.val root (fun _ => 0))
  exact h

noncomputable def repeatedAxesFiberEquiv (s t : Finset (Fin d))
    (e : Equiv.Perm (Fin d)) (h : s.map e.toEmbedding = t) :
    {x : ColoredTree (d := d) root // treeRepeatedAxes root x = s} ≃
      {x : ColoredTree (d := d) root // treeRepeatedAxes root x = t} :=
  (coloredTreeRename root e).subtypeEquiv fun x => by
    rw [treeRepeatedAxes_rename, ← h, Finset.map_inj]

noncomputable def repeatedAxisSum (s : Finset (Fin d)) : ℚ :=
  ∑ x : {x : ColoredTree (d := d) root // treeRepeatedAxes root x = s},
    coloredWeight root x.val

theorem repeatedAxisSum_congr (s t : Finset (Fin d)) (h : s.card = t.card) :
    repeatedAxisSum root s = repeatedAxisSum root t := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq s t h
  exact Fintype.sum_equiv (repeatedAxesFiberEquiv root s t e he) _ _
    (fun x => (coloredWeight_rename root e x.val).symm)

theorem repeatedAxisSum_choose (r : ℕ) (s : Finset (Fin d)) (hs : s.card = r) :
    (∑ t ∈ (Finset.univ : Finset (Fin d)).powersetCard r, repeatedAxisSum root t) =
      (d.choose r : ℚ) * repeatedAxisSum root s := by
  calc
    _ = ∑ _t ∈ (Finset.univ : Finset (Fin d)).powersetCard r, repeatedAxisSum root s := by
      apply Finset.sum_congr rfl
      intro t ht
      exact repeatedAxisSum_congr root t s ((Finset.mem_powersetCard.mp ht).2.trans hs.symm)
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

theorem repeatedAxisSum_partition (hd : d + 4 = n)
    (s : ℕ → Finset (Fin d)) (hs : ∀ r ∈ Finset.Icc 1 3, (s r).card = r) :
    (∑ x : ColoredTree (d := d) root, coloredWeight root x) =
      ∑ r ∈ Finset.Icc 1 3, (d.choose r : ℚ) * repeatedAxisSum root (s r) := by
  have hbound (x : ColoredTree (d := d) root) : (treeRepeatedAxes root x).card ∈ Finset.Icc 1 3 := by
    have hcard : Fintype.card x.1.val.edgeSet = d + 3 := by
      have h : Fintype.card x.1.val.edgeSet + 1 = n := by
        simpa [edgeFinset] using x.1.property.card_edgeFinset
      omega
    exact Finset.mem_Icc.mpr (card_repeated_bounds x.2.property.1 hcard)
  classical
  calc
    _ = ∑ t : Finset (Fin d), repeatedAxisSum root t := by
      symm
      exact Fintype.sum_fiberwise (treeRepeatedAxes root) (coloredWeight root)
    _ = ∑ r ∈ Finset.Icc 1 3, ∑ t ∈ (Finset.univ : Finset (Fin d)).powersetCard r,
        repeatedAxisSum root t := by
      let a := (Finset.univ : Finset (Finset (Fin d))).filter
        (fun t => t.card ∈ Finset.Icc 1 3)
      have hfilters (r : ℕ) (hr : r ∈ Finset.Icc 1 3) :
          a.filter (fun t => t.card = r) = (Finset.univ : Finset (Fin d)).powersetCard r := by
        ext t
        simp only [a, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨And.right, fun h => ⟨h.symm ▸ hr, h⟩⟩
      calc
        _ = ∑ t ∈ a, repeatedAxisSum root t := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro t _
          split_ifs with ht
          · rfl
          · unfold repeatedAxisSum
            exact Finset.sum_eq_zero (fun x _ => (ht (x.property ▸ hbound x.val)).elim)
        _ = ∑ r ∈ Finset.Icc 1 3, ∑ t ∈ a.filter (fun t => t.card = r), repeatedAxisSum root t :=
          (Finset.sum_fiberwise_of_maps_to (g := Finset.card)
            (fun t ht => (Finset.mem_filter.mp ht).2) _).symm
        _ = _ := Finset.sum_congr rfl (fun r hr => by rw [hfilters r hr])
    _ = _ := Finset.sum_congr rfl (fun r hr => repeatedAxisSum_choose root r (s r) (hs r hr))
end RepeatedAxisSum
end A355997
end
section
namespace A355997

open SimpleGraph
open scoped BigOperators Classical
section

variable {n d r : ℕ} (root : Fin n) (axes : Fin r ↪ Fin d)

def ProperCore (C : AnchoredCore (Fin n) r) : Prop :=
  ∀ i : Fin r, 2 ≤ Nat.card {e : C.graph.edgeSet // color C.adjacent e = i}

noncomputable def axisSet : Finset (Fin d) := Finset.univ.map axes

theorem mem_axisSet {i : Fin d} : i ∈ axisSet axes ↔ i ∈ Set.range axes := by
  simp [axisSet, Finset.mem_map]

theorem exists_unique_of_mult_eq_one {T : SimpleGraph (Fin n)} (c : T.edgeSet → Fin d)
    (i : Fin d) (h : multOf c i = 1) : ∃! e : T.edgeSet, c e = i := by
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
  refine ⟨e, (Finset.mem_filter.mp (show e ∈ Finset.univ.filter _ by rw [he]; simp)).2, ?_⟩
  intro a ha
  have hm : a ∈ Finset.univ.filter (fun e => c e = i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  rw [he, Finset.mem_singleton] at hm
  exact hm

theorem singleton_outside_axes (x : ColoredTree (d := d) root)
    (hx : treeRepeatedAxes root x = axisSet axes) (i : Fin d) (hi : i ∉ Set.range axes) :
    ∃! e : x.1.val.edgeSet, x.2.val e = i := by
  apply exists_unique_of_mult_eq_one
  have hn : i ∉ treeRepeatedAxes root x := by
    rwa [hx, mem_axisSet]
  simp only [treeRepeatedAxes, repeatedAxes, Finset.mem_filter, Finset.mem_univ, true_and] at hn
  have hp := multOf_pos x.2.property.1 i
  omega

theorem completed_inner_mult (x : CompletedCore (Fin n) axes) (i : Fin r) :
    multOf (composeCompletedCore axes x root).color (axes i) =
      Nat.card {e : x.core.graph.edgeSet // color x.core.adjacent e = i} := by
  let c := extendLayoutColor axes (color x.core.adjacent) x.outer
  have hh := extendLayoutColor_layout x.extend axes (color x.core.adjacent) x.outer
  have hp := Nat.card_congr (layoutColorFiberEquiv hh x.extend i)
  have he : restrictedLayoutColor x.extend axes hh = color x.core.adjacent := by
    funext e
    apply axes.injective
    exact (restrictedLayoutColor_spec x.extend axes hh e).trans
      (extendLayoutColor_inner x.extend axes (color x.core.adjacent) x.outer e)
  rw [he, natCard_colorFiber_eq (c := c)] at hp
  exact hp.symm

theorem completed_repeated_iff (x : CompletedCore (Fin n) axes) :
    repeatedAxes (composeCompletedCore axes x root).color = axisSet axes ↔ ProperCore x.core := by
  constructor
  · intro h i
    have hmem : axes i ∈ repeatedAxes (composeCompletedCore axes x root).color := by
      rw [h, mem_axisSet]
      exact Set.mem_range_self i
    have hm := (Finset.mem_filter.mp hmem).2
    rwa [completed_inner_mult root axes x i] at hm
  · intro h
    ext j
    rw [mem_axisSet]
    by_cases hj : j ∈ Set.range axes
    · obtain ⟨i,rfl⟩ := hj
      simp only [repeatedAxes, Finset.mem_filter, Finset.mem_univ, true_and, completed_inner_mult]
      exact ⟨fun _ => Set.mem_range_self i, fun _ => h i⟩
    · have hp := singleton_color_mult j ((composeCompletedCore axes x root).singleton j hj)
      simp [repeatedAxes, hp, hj]

theorem completed_surjective (x : CompletedCore (Fin n) axes) (hx : ProperCore x.core) :
    Function.Surjective (composeCompletedCore axes x root).color := by
  intro i
  by_cases hi : i ∈ Set.range axes
  · obtain ⟨k,rfl⟩ := hi
    have hM := completed_inner_mult root axes x k
    have hp := hx k
    have hc : 0 < multOf (composeCompletedCore axes x root).color (axes k) := by omega
    obtain ⟨e,he⟩ := Finset.card_pos.mp hc
    exact ⟨e,(Finset.mem_filter.mp he).2⟩
  · obtain ⟨e,he,_⟩ := (composeCompletedCore axes x root).singleton i hi
    exact ⟨e,he⟩

noncomputable def coloredFiberCoreEquiv :
    {x : ColoredTree (d := d) root // treeRepeatedAxes root x = axisSet axes} ≃
      {x : CompletedCore (Fin n) axes // ProperCore x.core} := by
  let toTree (x : {x : ColoredTree (d := d) root // treeRepeatedAxes root x = axisSet axes}) :
      FixedSingletonTree (Fin n) axes root :=
    ⟨x.val.1.val,x.val.1.property,x.val.2.val,
      singleton_outside_axes root axes x.val x.property,x.val.2.property.2⟩
  let xcore (x : {x : ColoredTree (d := d) root // treeRepeatedAxes root x = axisSet axes}) :=
    extractCompletedCore axes (toTree x)
  let back (x : {x : CompletedCore (Fin n) axes // ProperCore x.core}) :
      {x : ColoredTree (d := d) root // treeRepeatedAxes root x = axisSet axes} :=
    let t := composeCompletedCore axes x.val root
    ⟨⟨⟨t.graph,t.tree⟩,⟨t.color,completed_surjective root axes x.val x.property,t.injective⟩⟩,
      (completed_repeated_iff root axes x.val).mpr x.property⟩
  refine ⟨fun x => ⟨xcore x, ?_⟩, back, ?_, ?_⟩
  · apply (completed_repeated_iff root axes (xcore x)).mp
    have h := completedCore_compose_extract axes (toTree x)
    change repeatedAxes (composeCompletedCore axes (xcore x) root).color = _
    rw [show composeCompletedCore axes (xcore x) root = toTree x from h]
    exact x.property
  · intro x
    apply Subtype.ext
    have h := completedCore_compose_extract axes (toTree x)
    let forget (t : FixedSingletonTree (Fin n) axes root) :=
      (⟨⟨t.graph,t.tree⟩,t.color⟩ : Σ y : Tree n, y.val.edgeSet → Fin d)
    have hf := congrArg forget h
    let omitProps (z : ColoredTree (d := d) root) :
        Σ y : Tree n, y.val.edgeSet → Fin d := ⟨z.1,z.2.val⟩
    have hinj : Function.Injective omitProps := by
      rintro ⟨t,c⟩ ⟨t',c'⟩ he
      have ht : t = t' := congrArg Sigma.fst he
      subst t'
      have hc := eq_of_heq (Sigma.mk.inj_iff.mp he).2
      exact congrArg (Sigma.mk t) (Subtype.ext hc)
    exact hinj hf
  · intro x
    apply Subtype.ext
    exact completedCore_extract_compose axes x.val root

theorem completedCore_card_edges (x : CompletedCore (Fin n) axes) (hd : d + 4 = n) :
    Nat.card x.core.graph.edgeSet = r + 3 := by
  have hconn := card_connectingEdges x.core (⟨x.graph,x.extend,x.tree⟩ : TreeExtensions x.core.graph)
  have hc := Nat.card_congr x.outer
  have hAxes : Nat.card {i : Fin d // i ∉ Set.range axes} = d-r := by
    have h := Nat.card_congr (Equiv.sumCompl (fun i : Fin d => i ∈ Set.range axes))
    rw [Nat.card_sum, ← Nat.card_congr (Equiv.ofInjective axes axes.injective), Nat.card_fin, Nat.card_fin] at h
    omega
  rw [hAxes] at hc
  rw [Fintype.card_fin] at hconn
  have hr : r ≤ d := by
    simpa using Fintype.card_le_of_injective axes axes.injective
  change Nat.card (connectingEdges x.core.graph x.graph) = d-r at hc
  change Nat.card (connectingEdges x.core.graph x.graph) =
    n - 1 - Nat.card x.core.graph.edgeSet at hconn
  have hle : Nat.card x.core.graph.edgeSet ≤ n - 1 := by
    have he : Nat.card x.core.graph.edgeSet ≤ Nat.card x.graph.edgeSet :=
      Nat.card_le_card_of_injective (Set.inclusion (edgeSet_mono x.extend)) (Set.inclusion_injective _)
    have htc := (isTree_iff_connected_and_card.mp x.tree).2
    rw [Nat.card_fin] at htc
    omega
  omega

abbrev ProperCoreOfSize (n r : ℕ) :=
  {C : AnchoredCore (Fin n) r // ProperCore C ∧ Nat.card C.graph.edgeSet = r + 3}

noncomputable def properCoreExtensionEquiv (hd : d + 4 = n) :
    {x : CompletedCore (Fin n) axes // ProperCore x.core} ≃
      Σ C : ProperCoreOfSize n r, Σ x : TreeExtensions C.val.graph, OuterLabels (axes := axes) C.val x where
  toFun x :=
    ⟨⟨x.val.core,x.property,completedCore_card_edges axes x.val hd⟩,
      ⟨x.val.graph,x.val.extend,x.val.tree⟩,x.val.outer⟩
  invFun x := ⟨⟨x.1.val,x.2.1.val,x.2.1.property.2,x.2.1.property.1,x.2.2⟩,x.1.property.1⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

instance properCoreFinite : Finite (ProperCoreOfSize n r) := by
  have : Finite (AnchoredCore (Fin n) r) :=
    Finite.of_injective (fun C : AnchoredCore (Fin n) r => (C.graph,C.coordinate)) (by
      rintro ⟨F,hF,g,hg,hr,hi⟩ ⟨F',hF',g',hg',hr',hi'⟩ h
      have hF' := congrArg Prod.fst h
      have hg' := congrArg Prod.snd h
      dsimp at hF' hg'
      subst F'
      subst g'
      rfl)
  infer_instance

noncomputable def properCoreSum (n r : ℕ) : ℚ :=
  ∑ C ∈ @Finset.univ (ProperCoreOfSize n r) (Fintype.ofFinite _), coreForestContribution C.val

theorem repeatedAxisSum_core (hd : d + 4 = n) :
    repeatedAxisSum root (axisSet axes) = ((d-r).factorial : ℚ) * properCoreSum n r := by
  let : Nonempty (Fin n) := ⟨root⟩
  have hr : r ≤ d := by simpa using Fintype.card_le_of_injective axes axes.injective
  let e := (coloredFiberCoreEquiv root axes).trans (properCoreExtensionEquiv axes hd)
  let : Fintype (ProperCoreOfSize n r) := Fintype.ofFinite _
  let (C : ProperCoreOfSize n r) : Fintype (TreeExtensions C.val.graph) := Fintype.ofFinite _
  let (C : ProperCoreOfSize n r) (x : TreeExtensions C.val.graph) :
      Fintype (OuterLabels (axes := axes) C.val x) := Fintype.ofFinite _
  calc
    _ = ∑ y : (Σ C : ProperCoreOfSize n r, Σ x : TreeExtensions C.val.graph,
        OuterLabels (axes := axes) C.val x),
        (1 : ℚ) / Nat.card (SpanningTrees ((OMA.S_oeis_a355997.cubeGraph d).comap
          (normalizedCubeMap y.2.1.val (composeCompletedCore axes
            ⟨y.1.val,y.2.1.val,y.2.1.property.2,y.2.1.property.1,y.2.2⟩ root).color root))) := by
      unfold repeatedAxisSum
      refine (Fintype.sum_equiv e.symm _ _ (fun x => ?_)).symm
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma, properCoreSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      rw [Fintype.sum_sigma]
      exact completed_sum_forest C.val root (by simpa using hd) C.property.2 hr
end

theorem count_eq_core_forests (n : ℕ) (hn : 8 ≤ n) :
    (OMA.S_oeis_a355997.polyominoCount n (n - 4) : ℚ) =
      (2 : ℚ) ^ (n - 4) / n.factorial *
        ∑ r ∈ Finset.Icc 1 3,
          ((n - 4).choose r : ℚ) * ((n-4-r).factorial : ℚ) * properCoreSum n r := by
  let d := n - 4
  have hd : d+4 = n := by omega
  let root : Fin n := ⟨0,by omega⟩
  let axes (r : ℕ) (h : r ≤ d) := Fin.castLEEmb h
  let s (r : ℕ) : Finset (Fin d) := if h : r ≤ d then axisSet (axes r h) else ∅
  have hr (r : ℕ) (h : r ∈ Finset.Icc 1 3) : r ≤ d := by
    have := (Finset.mem_Icc.mp h).2
    omega
  have hs (r : ℕ) (h : r ∈ Finset.Icc 1 3) : (s r).card = r := by
    simp [s, axisSet, hr r h]
  have ht (r : ℕ) (h : r ∈ Finset.Icc 1 3) :
      repeatedAxisSum root (s r) = ((d-r).factorial : ℚ) * properCoreSum n r := by
    simpa [s, hr r h] using repeatedAxisSum_core root (axes r (hr r h)) hd
  have hW := weighted_colored_trees n d root
  simp_rw [← Nat.card_eq_fintype_card (α := SpanningTrees _)] at hW
  have hsum := Fintype.sum_sigma (fun x : ColoredTree (d := d) root => coloredWeight root x)
  have hsum' : (∑ x : ColoredTree (d := d) root, coloredWeight root x) =
    ∑ T : Tree n, ∑ c : Colors d T root, (1 : ℚ) /
      Nat.card (SpanningTrees ((OMA.S_oeis_a355997.cubeGraph d).comap
        (cubeMap T.val c.val root (fun _ => 0)))) := hsum
  rw [← hsum', repeatedAxisSum_partition root hd s hs] at hW
  have he : (∑ r ∈ Finset.Icc 1 3, (d.choose r : ℚ) * repeatedAxisSum root (s r)) =
      ∑ r ∈ Finset.Icc 1 3,
        (d.choose r : ℚ) * ((d-r).factorial : ℚ) * properCoreSum n r := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [ht r hr,mul_assoc]
  rw [he] at hW
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mpr hW |>.trans
    (by ring)
end A355997
end
section
namespace A355997

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
open scoped BigOperators
section

variable {B : Type} {V : B → Type} (G : ∀ b, SimpleGraph (V b))

def sigmaGraphEdge (x : Σ b, (G b).edgeSet) : (sigmaGraph G).edgeSet := by
  refine ⟨Sym2.map (Sigma.mk x.1) x.2.val,?_⟩
  rcases x with ⟨b,e,he⟩
  revert he
  refine Sym2.inductionOn e fun u v huv => ?_
  exact (sigmaGraph_adj_same G b u v).mpr huv

theorem sigmaGraphEdge_bijective : Function.Bijective (sigmaGraphEdge G) := by
  constructor
  · rintro ⟨b,x,hx⟩ ⟨c,y,hy⟩ hh
    revert hx hy hh
    refine Sym2.inductionOn₂ x y fun u v a b₁ huv hab hh => ?_
    have h : s((⟨b,u⟩ : Σ i, V i),⟨b,v⟩) = s(⟨c,a⟩,⟨c,b₁⟩) := congrArg Subtype.val hh
    have hc : b = c := by
      rcases Sym2.eq_iff.mp h with ⟨h,_⟩ | ⟨h,_⟩
      all_goals exact congrArg Sigma.fst h
    subst c
    apply congrArg (Sigma.mk b)
    apply Subtype.ext
    have hi : Function.Injective (Sigma.mk b : V b → Σ i, V i) := by
      intro x y he
      exact (Sigma.mk.inj_iff.mp he).2.eq
    exact Sym2.map.injective hi h
  · rintro ⟨e,he⟩
    revert he
    refine Sym2.inductionOn e fun u v huv => ?_
    rcases u with ⟨a,u⟩
    rcases v with ⟨b,v⟩
    obtain ⟨hab,huv⟩ := huv
    dsimp at hab huv
    subst b
    exact ⟨⟨a,⟨s(u,v),huv⟩⟩,rfl⟩

noncomputable def sigmaGraphEdgeEquiv :
    (Σ b, (G b).edgeSet) ≃ (sigmaGraph G).edgeSet :=
  Equiv.ofBijective (sigmaGraphEdge G) (sigmaGraphEdge_bijective G)
end
section

variable {A B : Type} {V : B → Type} {r : ℕ}
variable (p : ∀ b, V b ↪ (Fin r → Fin 2))
variable (C : AnchoredCore A r) (e : ProfileChart p C)
variable (ht : ∀ b, Nonempty (V b))

noncomputable def chartEdgeEquiv :
    (Σ b, (treesFromChart p e ht b).val.edgeSet) ≃ C.graph.edgeSet := by
  let ts := treesFromChart p e ht
  let H := sigmaGraph (fun b => (ts b).val)
  have hF : H.map e.val = C.graph := congrArg AnchoredCore.graph
    (coreFromProfile_ofChart p e ht)
  exact (sigmaGraphEdgeEquiv (fun b => (ts b).val)).trans
    ((Iso.map e.val H).mapEdgeSet.trans (Equiv.cast (congrArg (fun F : SimpleGraph A => (↑F.edgeSet : Type)) hF)))

theorem chartEdgeEquiv_val (x : Σ b, (treesFromChart p e ht b).val.edgeSet) :
    (chartEdgeEquiv p C e ht x).val = Sym2.map (e.val ∘ Sigma.mk x.1) x.2.val := by
  unfold chartEdgeEquiv
  generalize congrArg AnchoredCore.graph (coreFromProfile_ofChart p e ht) = h
  have hcast (T R : SimpleGraph A) (h : T = R) (x : T.edgeSet) :
      (Equiv.cast (congrArg (fun F : SimpleGraph A => (↑F.edgeSet : Type)) h) x).val = x.val := by
    cases h
    rfl
  let H := sigmaGraph (fun b => (treesFromChart p e ht b).val)
  change (Equiv.cast (congrArg (fun F : SimpleGraph A => (↑F.edgeSet : Type)) h)
    ((Iso.map e.val H).mapEdgeSet (sigmaGraphEdgeEquiv _ x))).val = _
  exact (hcast (H.map e.val) C.graph h ((Iso.map e.val H).mapEdgeSet
    (sigmaGraphEdgeEquiv _ x))).trans (Sym2.map_map x.2.val)

theorem chartEdgeEquiv_color (x : Σ b, (treesFromChart p e ht b).val.edgeSet) :
    color C.adjacent (chartEdgeEquiv p C e ht x) =
      color (treesFromChart p e ht x.1).property.1 x.2 := by
  rcases x with ⟨b,edge,hedge⟩
  revert hedge
  refine Sym2.inductionOn edge fun u v huv => ?_
  let i := color (treesFromChart p e ht b).property.1 ⟨s(u,v),huv⟩
  apply (color_eq_iff C.adjacent _ i).mpr
  rw [chartEdgeEquiv_val,Sym2.map_mk,crosses_mk]
  have hneq := (not_congr (relativeBits_eq_iff.mp (congrFun (e.property.2 b u v) i))).mpr
  apply hneq
  exact (color_eq_iff (treesFromChart p e ht b).property.1 ⟨s(u,v),huv⟩ i).mp rfl

noncomputable def chartColorFiberEquiv (i : Fin r) :
    (Σ b : B, {x : (treesFromChart p e ht b).val.edgeSet //
      color (treesFromChart p e ht b).property.1 x = i}) ≃
      {x : C.graph.edgeSet // color C.adjacent x = i} := by
  let ts := treesFromChart p e ht
  let f : (Σ b : B, {x : (ts b).val.edgeSet // color (ts b).property.1 x = i}) ≃
      {x : (Σ b : B, (ts b).val.edgeSet) // color (ts x.1).property.1 x.2 = i} :=
    { toFun := fun x => ⟨⟨x.1,x.2.val⟩,x.2.property⟩
      invFun := fun x => ⟨x.val.1,⟨x.val.2,x.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact f.trans ((chartEdgeEquiv p C e ht).subtypeEquiv (fun x => by
    rw [chartEdgeEquiv_color]))

theorem chartColor_count [Fintype B] [∀ b, Fintype (V b)] (i : Fin r) :
    Nat.card {x : C.graph.edgeSet // color C.adjacent x = i} =
      ∑ b : B, Nat.card {x : (treesFromChart p e ht b).val.edgeSet //
        color (treesFromChart p e ht b).property.1 x = i} := by
  classical
  let (b : B) : Fintype {x : (treesFromChart p e ht b).val.edgeSet //
      color (treesFromChart p e ht b).property.1 x = i} := Fintype.ofFinite _
  rw [← Nat.card_congr (chartColorFiberEquiv p C e ht i), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]

include ht in
theorem profileCore_color_count [Fintype B] [∀ b, Fintype (V b)]
    (ts : ProfileTrees p) (f : (Σ b : B, V b) ≃ A) (i : Fin r) :
    Nat.card {x : (coreFromProfile p ts f).graph.edgeSet //
      color (coreFromProfile p ts f).adjacent x = i} =
      ∑ b : B, Nat.card {x : (ts b).val.edgeSet // color (ts b).property.1 x = i} := by
  rw [chartColor_count p _ (chartFromProfile p ts f) ht,chartTree_of_profile]
end
end A355997
end
section
namespace A355997.Local

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
section

variable {r : ℕ} (p : Piece) (es : PieceTreeChoice r p)
variable (hr : 1 ≤ r ∧ r ≤ 3) (hb : ∀ x ∈ p.shape, x < 2^r)

include hr hb in
theorem pieceTreeGraph_le_cube :
    pairGraph p.shape.length (es.val.map Prod.fst) ≤
      (cubeGraph r).comap (shapePoint r p.shape) := by
  rw [← shapeGraph_eq hr hb]
  exact pairGraph_mono ((shapeTreeChoice_subset r p es).map Prod.fst).subset

def pieceTreeEdge (x : {x // x ∈ es.val}) : (pairGraph p.shape.length (es.val.map Prod.fst)).edgeSet := by
  have h := mem_shapeEdges.mp ((shapeTreeChoice_subset r p es).subset x.property)
  let a : Fin p.shape.length := ⟨x.val.1.1,h.1.trans h.2.1⟩
  let b : Fin p.shape.length := ⟨x.val.1.2,h.2.1⟩
  refine ⟨s(a,b),?_⟩
  apply pairGraph_adj_iff.mpr
  exact ⟨Fin.val_ne_iff.mp h.1.ne,Or.inl (List.mem_map.mpr ⟨x.val,x.property,rfl⟩)⟩

theorem pieceTreeEdge_bijective (hnd : (es.val.map Prod.fst).Nodup) :
    Function.Bijective (pieceTreeEdge p es) := by
  constructor
  · intro x y hx
    have hh := Sym2.eq_iff.mp (congrArg Subtype.val hx)
    have hp : x.val.1 = y.val.1 := by
      rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
      · have h₁ : x.val.1.1 < x.val.1.2 := (mem_shapeEdges.mp ((shapeTreeChoice_subset r p es).subset x.property)).1
        have h₂ : y.val.1.1 < y.val.1.2 := (mem_shapeEdges.mp ((shapeTreeChoice_subset r p es).subset y.property)).1
        have ha' := congrArg Fin.val ha
        have hb' := congrArg Fin.val hb
        change x.val.1.1 = y.val.1.2 at ha'
        change x.val.1.2 = y.val.1.1 at hb'
        omega
    exact Subtype.ext (List.inj_on_of_nodup_map hnd x.property y.property hp)
  · rintro ⟨e,he⟩
    revert he
    refine Sym2.inductionOn e fun u v huv => ?_
    rcases (pairGraph_adj_iff.mp huv).2 with h | h
    · obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
      apply Sym2.map.injective Fin.val_injective
      exact congrArg (fun p : ℕ × ℕ => s(p.1,p.2)) he
    · obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
      apply Sym2.map.injective Fin.val_injective
      exact (congrArg (fun p : ℕ × ℕ => s(p.1,p.2)) he).trans Sym2.eq_swap

theorem pieceTreeEdge_color (x : {x // x ∈ es.val}) (i : Fin r) :
    color (pieceTreeGraph_le_cube p es hr hb) (pieceTreeEdge p es x) = i ↔ x.val.2 = i.val := by
  have h := mem_shapeEdges.mp ((shapeTreeChoice_subset r p es).subset x.property)
  let u : Fin p.shape.length := ⟨x.val.1.1,h.1.trans h.2.1⟩
  let v : Fin p.shape.length := ⟨x.val.1.2,h.2.1⟩
  let c : Fin r := ⟨x.val.2,h.2.2.1⟩
  have hdiff : p.shape[u.val] ^^^ p.shape[v.val] = 2 ^ c.val := by
    simpa [u,v,c,getElem!_pos p.shape u.val u.isLt,getElem!_pos p.shape v.val v.isLt] using h.2.2.2
  have hw := word_changes r hr (⟨p.shape[u.val],hb _ (List.getElem_mem u.isLt)⟩ : Fin (2^r))
    (⟨p.shape[v.val],hb _ (List.getElem_mem v.isLt)⟩ : Fin (2^r)) c hdiff
  have hcolor : color (pieceTreeGraph_le_cube p es hr hb) (pieceTreeEdge p es x) = c :=
    (color_eq_iff (pieceTreeGraph_le_cube p es hr hb) (pieceTreeEdge p es x) c).mpr hw.1
  rw [hcolor]
  exact Fin.ext_iff

theorem pieceTreeColorCount (hnd : ((shapeEdges r p.shape).map Prod.fst).Nodup) (i : Fin r) :
    Nat.card {e : (pairGraph p.shape.length (es.val.map Prod.fst)).edgeSet //
      color (pieceTreeGraph_le_cube p es hr hb) e = i} =
      (es.val.filter (fun e => e.2 == i.val)).length := by
  classical
  let hs := ((shapeTreeChoice_subset r p es).map Prod.fst).nodup hnd
  let H := pairGraph p.shape.length (es.val.map Prod.fst)
  let P (x : {x // x ∈ es.val}) := x.val.2 = i.val
  let Q (e : H.edgeSet) := color (pieceTreeGraph_le_cube p es hr hb) e = i
  let e : {x // P x} ≃ {e // Q e} := (Equiv.ofBijective (pieceTreeEdge p es)
    (pieceTreeEdge_bijective p es hs)).subtypeEquiv (fun x =>
      (pieceTreeEdge_color p es hr hb x i).symm)
  let f : {x // x ∈ es.val.filter (fun x => x.2 == i.val)} ≃ {x // P x} :=
    { toFun := fun x => ⟨⟨x.val,(List.mem_filter.mp x.property).1⟩,beq_iff_eq.mp (List.mem_filter.mp x.property).2⟩
      invFun := fun x => ⟨x.val.val,List.mem_filter.mpr ⟨x.val.property,beq_iff_eq.mpr x.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Nat.card_congr e,← Nat.card_congr f]
  let l := es.val.filter (fun x => x.2 == i.val)
  let h := (hs.of_map _).filter (fun x => x.2 == i.val)
  let q : ↑l.toFinset ≃ {x // x ∈ l} := Equiv.subtypeEquivRight fun _ => List.mem_toFinset
  rw [← Nat.card_congr q,Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup h]
end
end A355997.Local
end
section
namespace A355997.Local

open scoped BigOperators
abbrev TreeEdgeList := List (Edge × ℕ)

theorem mem_assignPieceTrees {r : ℕ} {ps : List Piece} {es : List TreeEdgeList} :
    es ∈ assignPieceTrees r ps ↔
      List.Forall₂ (fun p t => t ∈ shapeSpanningEdges r p.shape) ps es := by
  induction ps generalizing es with
  | nil =>
    cases es <;> simp [assignPieceTrees]
  | cons p ps ih =>
    cases es with
    | nil => simp [assignPieceTrees,List.mem_flatMap]
    | cons e es =>
      simp [assignPieceTrees,List.mem_flatMap,List.mem_map, ih, List.forall₂_cons]

noncomputable def listTreeFamilyEquiv (r : ℕ) (ps : List Piece) :
    {es : List TreeEdgeList // es ∈ assignPieceTrees r ps} ≃
      (∀ i : Fin ps.length, {t : TreeEdgeList // t ∈ shapeSpanningEdges r ps[i.val].shape}) := by
  classical
  have hlength (es : List TreeEdgeList) (he : es ∈ assignPieceTrees r ps) :
      es.length = ps.length := (List.Forall₂.length_eq (mem_assignPieceTrees.mp he)).symm
  let f (es : {es : List TreeEdgeList // es ∈ assignPieceTrees r ps}) :
      (∀ i : Fin ps.length, {t : TreeEdgeList // t ∈ shapeSpanningEdges r ps[i.val].shape}) := fun i =>
    ⟨es.val[i.val]'((hlength es.val es.property).symm ▸ i.isLt),
      (mem_assignPieceTrees.mp es.property).get (i := i.val) i.isLt ((hlength es.val es.property).symm ▸ i.isLt)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext
    apply List.ext_getElem (show x.val.length = y.val.length from
      (hlength x.val x.property).trans (hlength y.val y.property).symm)
    intro i hi hj
    exact congrArg Subtype.val (congrFun h ⟨i,hlength x.val x.property ▸ hi⟩)
  · intro f'
    let es := List.ofFn (fun i => (f' i).val)
    have hlen : es.length = ps.length := List.length_ofFn
    have he : es ∈ assignPieceTrees r ps := by
      apply mem_assignPieceTrees.mpr
      apply List.forall₂_iff_get.mpr
      refine ⟨hlen.symm,?_⟩
      intro i hi h'
      change es[i]'h' ∈ shapeSpanningEdges r ps[i].shape
      rw [show es[i]'h' = (f' ⟨i,hi⟩).val from List.getElem_ofFn ..]
      exact (f' ⟨i,hi⟩).property
    refine ⟨⟨es,he⟩, ?_⟩
    funext i
    apply Subtype.ext
    exact List.getElem_ofFn ..

theorem properTreeAssignment_iff {r : ℕ} {es : List TreeEdgeList} :
    properTreeAssignment r es = true ↔
      ∀ i : Fin r, 2 ≤ (es.map (fun t => (t.filter (fun e => e.2 == i.val)).length)).sum := by
  simp only [properTreeAssignment,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open OMA.S_oeis_a355997 (cubeGraph)
open scoped Classical BigOperators
section

variable {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3)

include hr in
theorem shape_fields {p : Piece} (hp : p ∈ shapes r) :
    p.shape.Sublist (List.range (2^r)) ∧ 2 ≤ p.shape.length ∧
      ((shapeEdges r p.shape).map Prod.fst).Nodup := by
  have hh := shapeFieldsCertificate_holds r hr.1 hr.2
  simp only [shapeFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hh
  have h := hh.2 p hp
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.2 ▸ h.1.2⟩

include hr in
theorem profileTreeLists_nodup {ps : List Piece} (hp : ps ⊆ shapes r) :
    (assignPieceTrees r ps).Nodup := by
  induction ps with
  | nil => simp [assignPieceTrees]
  | cons p ps ih =>
    have hp' := shape_fields hr (hp List.mem_cons_self)
    have hd : (shapeSpanningEdges r p.shape).Nodup :=
      (choose_nodup _ (hp'.2.2.of_map Prod.fst)).filter _
    have hi := ih (fun _ hx => hp (List.mem_cons_of_mem _ hx))
    rw [assignPieceTrees,List.nodup_flatMap]
    refine ⟨fun e _ => hi.map List.cons_injective,hd.imp ?_⟩
    intro a b hab l h₁ h₂
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨y,_,hxy⟩ := List.mem_map.mp h₂
    exact hab (List.cons.inj hxy).1.symm

variable {n : ℕ} {ps : List Piece} (hp : ps ⊆ shapes r)

noncomputable def activeTreeChoiceEquiv (i : Fin ps.length) :
    PieceTreeChoice r ps[i.val] ≃
      SpanningTrees ((cubeGraph r).comap (fullPieceEmbedding (n := n) hr hp (.inl i))) := by
  have ht := shape_fields hr (hp (List.getElem_mem i.isLt))
  have hg := shapeGraph_eq hr (fun _ hx => List.mem_range.mp (ht.1.subset hx))
  let e := Equiv.ofBijective (shapeChoiceToTree r ps[i.val] ht.2.2 (by omega))
    (shapeChoiceToTree_bijective r ps[i.val] ht.2.2 (by omega))
  exact e.trans (Equiv.cast (congrArg SpanningTrees hg))

theorem activeTreeChoice_color (i : Fin ps.length) (t : PieceTreeChoice r ps[i.val]) (k : Fin r) :
    Nat.card {e : (activeTreeChoiceEquiv (n := n) hr hp i t).val.edgeSet //
      color (activeTreeChoiceEquiv (n := n) hr hp i t).property.1 e = k} =
      (t.val.filter (fun x => x.2 == k.val)).length := by
  have ht := shape_fields hr (hp (List.getElem_mem i.isLt))
  let H := pairGraph ps[i.val].shape.length ((shapeEdges r ps[i.val].shape).map Prod.fst)
  let T := shapeChoiceToTree r ps[i.val] ht.2.2 (by omega) t
  let G := (cubeGraph r).comap (fullPieceEmbedding (n := n) hr hp (.inl i))
  have hle : T.val ≤ G := pieceTreeGraph_le_cube _ t hr (fun _ hx => List.mem_range.mp (ht.1.subset hx))
  have identity {V : Type} {Q₁ Q₂ : SimpleGraph V} (hh : Q₁ = Q₂) (T : SpanningTrees Q₁) :
      (Equiv.cast (congrArg SpanningTrees hh) T).val = T.val := by cases hh; rfl
  have he : (activeTreeChoiceEquiv (n := n) hr hp i t).val = T.val :=
    identity (shapeGraph_eq hr (fun _ hx => List.mem_range.mp (ht.1.subset hx))) T
  have hh := pieceTreeColorCount ps[i.val] t hr
    (fun _ hx => List.mem_range.mp (ht.1.subset hx)) ht.2.2 k
  let t₀ : SpanningTrees G := ⟨T.val,hle,T.property.2⟩
  have he' : activeTreeChoiceEquiv (n := n) hr hp i t = t₀ := Subtype.ext he
  rw [he']
  exact hh

noncomputable abbrev isolateTreeChoiceUnique (i : Fin (n-(ps.map (·.shape.length)).sum)) :
    Unique (SpanningTrees ((cubeGraph r).comap (fullPieceEmbedding (n := n) hr hp (.inr i)))) := by
  let G := (cubeGraph r).comap (fullPieceEmbedding (n := n) hr hp (.inr i))
  let : Unique (FullPieceVertex (Sum.inr i : fullPieceIndex n ps)) := inferInstanceAs (Unique (Fin 1))
  have hg (H : SimpleGraph (FullPieceVertex (Sum.inr i : fullPieceIndex n ps))) : H = ⊥ := by
    ext a b
    have h : a = b := Subsingleton.elim _ _
    subst b
    exact iff_of_false H.irrefl (by simp)
  have hconn : (⊥ : SimpleGraph (FullPieceVertex (Sum.inr i : fullPieceIndex n ps))).Connected :=
    { preconnected := fun a b => by
        have hh : a = b := Subsingleton.elim _ _
        subst b
        exact Reachable.rfl
      nonempty := ⟨default⟩ }
  exact {
    default := ⟨⊥,bot_le,⟨hconn,isAcyclic_bot⟩⟩
    uniq := fun T => Subtype.ext (hg T.val) }

noncomputable def profileTreeChoicesEquiv :
    (∀ i : Fin ps.length, PieceTreeChoice r ps[i.val]) ≃ ProfileTrees (fullPieceEmbedding (n := n) hr hp) := by
  let f (t : ∀ i : Fin ps.length, PieceTreeChoice r ps[i.val]) :
      ProfileTrees (fullPieceEmbedding (n := n) hr hp) := fun b =>
    match b with
    | .inl i => activeTreeChoiceEquiv hr hp i (t i)
    | .inr i => (isolateTreeChoiceUnique hr hp i).default
  refine ⟨f,fun t i => (activeTreeChoiceEquiv hr hp i).symm (t (.inl i)),?_,?_⟩
  · intro t
    funext i
    exact Equiv.symm_apply_apply _ _
  · intro t
    funext b
    cases b with
    | inl i => exact Equiv.apply_symm_apply _ _
    | inr i => exact ((isolateTreeChoiceUnique hr hp i).uniq _).symm

def properProfileTree (t : ProfileTrees (fullPieceEmbedding (n := n) hr hp)) : Prop :=
  ∀ k : Fin r, 2 ≤ ∑ b : fullPieceIndex n ps,
    Nat.card {e : (t b).val.edgeSet // color (t b).property.1 e = k}

noncomputable def enumerateProfileTrees :
    {ts // ts ∈ assignPieceTrees r ps} ≃ ProfileTrees (fullPieceEmbedding (n := n) hr hp) :=
  (listTreeFamilyEquiv r ps).trans (profileTreeChoicesEquiv hr hp)

theorem enumerateProfileTrees_proper (x : {ts // ts ∈ assignPieceTrees r ps}) :
    properProfileTree (n := n) hr hp (enumerateProfileTrees hr hp x) ↔ properTreeAssignment r x.val = true := by
  rw [properTreeAssignment_iff]
  apply forall_congr'
  intro i
  let t := enumerateProfileTrees (n := n) hr hp x
  change (2 ≤ ∑ b : Fin ps.length ⊕ Fin (n-(ps.map (·.shape.length)).sum),
      Nat.card {e : (t b).val.edgeSet // color (t b).property.1 e = i}) ↔ _
  rw [Fintype.sum_sum_type]
  have hg (b : Fin (n-(ps.map (·.shape.length)).sum)) :
      Nat.card {e : (t (.inr b)).val.edgeSet // color (t (.inr b)).property.1 e = i} = 0 := by
    apply Nat.card_eq_zero.mpr
    left
    constructor
    rintro ⟨⟨e,he⟩,_⟩
    let : Unique (FullPieceVertex (Sum.inr b : fullPieceIndex n ps)) := inferInstanceAs (Unique (Fin 1))
    revert he
    refine Sym2.inductionOn e fun u v hu _ => ?_
    exact (t (.inr b)).val.ne_of_adj hu (Subsingleton.elim u v)
  simp_rw [hg,Finset.sum_const_zero,add_zero]
  have hcolor (j : Fin ps.length) :
      Nat.card {e : (t (.inl j)).val.edgeSet // color (t (.inl j)).property.1 e = i} =
      (((listTreeFamilyEquiv r ps x) j).val.filter (fun e => e.2 == i.val)).length :=
    activeTreeChoice_color hr hp j _ i
  simp_rw [hcolor]
  have hlen : x.val.length = ps.length := (mem_assignPieceTrees.mp x.property).length_eq.symm
  rw [← List.sum_ofFn]
  have hEq : (List.ofFn (fun j : Fin ps.length =>
      (((listTreeFamilyEquiv r ps x) j).val.filter (fun e => e.2 == i.val)).length)) =
      x.val.map (fun t => (t.filter (fun e => e.2 == i.val)).length) := by
    apply List.ext_getElem (by simp [hlen])
    intro j hj hj'
    rw [List.getElem_ofFn,List.getElem_map]
    rfl
  rw [hEq]

theorem properProfileTree_natCard (hps : ps ∈ pieceCostSet r) :
    Nat.card {t : ProfileTrees (fullPieceEmbedding (n := n) hr hp) // properProfileTree hr hp t} =
      nontrivialTreeAssignments r ps := by
  let es := (assignPieceTrees r ps).filter (properTreeAssignment r)
  let equiv := (enumerateProfileTrees (n := n) hr hp).subtypeEquiv
    (fun x => (enumerateProfileTrees_proper (n := n) hr hp x).symm)
  let ev : {ts // ts ∈ es} ≃ {x : {ts // ts ∈ assignPieceTrees r ps} // properTreeAssignment r x.val = true} :=
    { toFun := fun x => ⟨⟨x.val,(List.mem_filter.mp x.property).1⟩,(List.mem_filter.mp x.property).2⟩
      invFun := fun x => ⟨x.val.val,List.mem_filter.mpr ⟨x.val.property,x.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Nat.card_congr equiv,← Nat.card_congr ev,← Nat.card_congr (List.Nodup.getEquiv es
    ((profileTreeLists_nodup hr hp).filter _)),Nat.card_fin]
  have hh := profileFieldsCertificate_holds r hr.1 hr.2
  simp only [profileFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have hc := hh.2 ps hps
  simp only [beq_iff_eq] at hc
  exact hc.1.1.1.symm
end
end A355997.Local
end
section
namespace A355997.Local


def pieceCost (p : Piece) : ℕ := p.shape.length - 1

def profileCost (ps : List Piece) : ℕ := (ps.map pieceCost).sum

inductive OrderedFrom : List Piece → List Piece → Prop
  | nil (pool : List Piece) : OrderedFrom pool []
  | cons (pool : List Piece) (i : ℕ) (p : Piece) (ps qs : List Piece)
      (hi : i < pool.length) (h : pool.drop i = p :: ps)
      (ht : OrderedFrom (p :: ps) qs) : OrderedFrom pool (p :: qs)

theorem OrderedFrom.subset {pool ps : List Piece} (h : OrderedFrom pool ps) :
    ps ⊆ pool := by
  induction h with
  | nil => simp
  | cons pool i p ps qs hi hd ht ih =>
    intro x hx
    apply List.mem_of_mem_drop (i := i)
    rw [hd]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact ih hx

theorem profileCost_eq_zero {pool ps : List Piece} (h : ∀ p ∈ pool, 0 < pieceCost p)
    (hp : OrderedFrom pool ps) (hc : profileCost ps = 0) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have hm := h p (hp.subset List.mem_cons_self)
    simp only [profileCost, List.map_cons, List.sum_cons] at hc
    omega

theorem mem_pieceMultisets {fuel h : ℕ} (pool ps : List Piece)
    (hpos : ∀ p ∈ pool, 0 < pieceCost p) :
    ps ∈ pieceMultisets fuel pool h ↔
      OrderedFrom pool ps ∧ ps.length ≤ fuel ∧ profileCost ps = h := by
  induction fuel generalizing pool ps h with
  | zero =>
    cases ps with
    | nil => simp [pieceMultisets, OrderedFrom.nil, profileCost, eq_comm]
    | cons p ps => simp [pieceMultisets]
  | succ fuel ih =>
    by_cases hh : h = 0
    · subst h
      rw [pieceMultisets, if_pos (show (0 : ℕ) = 0 from rfl), List.mem_singleton]
      exact ⟨fun he => he ▸ ⟨OrderedFrom.nil _, by simp, rfl⟩,
        fun h => profileCost_eq_zero hpos h.1 h.2.2⟩
    · rw [pieceMultisets, if_neg hh, List.mem_flatMap]
      constructor
      · rintro ⟨i, hi, hm⟩
        rw [List.mem_range] at hi
        cases hd : pool.drop i with
        | nil => simp [hd] at hm
        | cons p tail =>
          simp only [hd] at hm
          have hp : ∀ q ∈ p :: tail, 0 < pieceCost q :=
            fun q hq => hpos q (List.mem_of_mem_drop (hd.symm ▸ hq))
          have hpd : 0 < pieceCost p := hp p List.mem_cons_self
          by_cases hc : pieceCost p ≤ h
          · have hif : 0 < p.shape.length - 1 ∧ p.shape.length - 1 ≤ h := ⟨hpd,hc⟩
            rw [if_pos hif, List.mem_map] at hm
            obtain ⟨qs, hqs, rfl⟩ := hm
            obtain ⟨hq, hl, hcost⟩ := (ih _ _ hp).mp hqs
            refine ⟨OrderedFrom.cons pool i p tail qs hi hd hq, by simp [hl], ?_⟩
            change pieceCost p + profileCost qs = h
            exact hcost ▸ Nat.add_sub_of_le hc
          · have hn : ¬ (0 < p.shape.length - 1 ∧ p.shape.length - 1 ≤ h) := fun he => hc he.2
            rw [if_neg hn] at hm
            exact (List.not_mem_nil hm).elim
      · rintro ⟨hp, hlen, hcost⟩
        cases hp with
        | nil => exact (hh hcost.symm).elim
        | cons ppool i p tail qs hi hd ht =>
          have hp : ∀ q ∈ p :: tail, 0 < pieceCost q :=
            fun q hq => hpos q (List.mem_of_mem_drop (hd.symm ▸ hq))
          have hcost' : pieceCost p + profileCost qs = h := hcost
          have hc : pieceCost p ≤ h := by omega
          have hif : 0 < p.shape.length - 1 ∧ p.shape.length - 1 ≤ h := ⟨hp p List.mem_cons_self,hc⟩
          refine ⟨i, List.mem_range.mpr hi, ?_⟩
          rw [hd]
          dsimp only
          rw [if_pos hif,List.mem_map]
          have hcost'' : p.shape.length - 1 + profileCost qs = h := hcost'
          exact ⟨qs, (ih _ _ hp).mpr ⟨ht, by simpa using hlen, by omega⟩,rfl⟩

theorem idxOf_drop_shift {α : Type} [DecidableEq α] {pool : List α}
    (hnd : pool.Nodup) {i : ℕ} {p : α} (hp : p ∈ pool.drop i) :
    pool.idxOf p = min i pool.length + (pool.drop i).idxOf p := by
  have hnot : p ∉ pool.take i := fun h => (List.disjoint_take_drop hnd (le_refl i) h hp)
  calc
    _ = (pool.take i ++ pool.drop i).idxOf p :=
      congrArg (List.idxOf p) (List.take_append_drop i pool).symm
    _ = _ := by rw [List.idxOf_append_of_notMem hnot, List.length_take]

theorem OrderedFrom.pairwise {pool ps : List Piece} (h : OrderedFrom pool ps) (hnd : pool.Nodup) :
    ps.Pairwise (fun a b => pool.idxOf a ≤ pool.idxOf b) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons pool i p tail qs hi hd ho ih =>
    have hn : (p :: tail).Nodup := hd ▸ (List.drop_sublist _ _).nodup hnd
    have hshift {x : Piece} (hx : x ∈ p :: tail) :
        pool.idxOf x = i + (p :: tail).idxOf x := by
      have hh := idxOf_drop_shift hnd (hd.symm ▸ hx)
      rwa [hd, Nat.min_eq_left hi.le] at hh
    apply List.pairwise_cons.mpr
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hshift List.mem_cons_self, hshift (ho.subset hx), List.idxOf_cons_self]
      omega
    · exact (ih hn).imp_of_mem fun {a b} ha hb hab => by
        rw [hshift (ho.subset ha), hshift (ho.subset hb)]
        exact Nat.add_le_add_left hab _

theorem orderedFrom_of_pairwise {pool ps : List Piece} (hnd : pool.Nodup)
    (hs : ps ⊆ pool) (hp : ps.Pairwise (fun a b => pool.idxOf a ≤ pool.idxOf b)) :
    OrderedFrom pool ps := by
  induction ps generalizing pool with
  | nil => exact OrderedFrom.nil _
  | cons p ps ih =>
    let i := pool.idxOf p
    have hi : i < pool.length := List.idxOf_lt_length_of_mem (hs List.mem_cons_self)
    have hd : pool.drop i = p :: pool.drop (i+1) := by
      rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf]
    have hnp : (p :: pool.drop (i+1)).Nodup := hd ▸ (List.drop_sublist _ _).nodup hnd
    have hm (q : Piece) (hq : q ∈ ps) : q ∈ pool.drop i := by
      have hl : pool.idxOf q ≤ pool.length := List.idxOf_le_length
      have hiq := (List.pairwise_cons.mp hp).1 q hq
      apply List.mem_iff_getElem.mpr
      refine ⟨pool.idxOf q - i, ?_, ?_⟩
      · rw [List.length_drop]
        have := List.idxOf_lt_length_of_mem (hs (List.mem_cons_of_mem _ hq))
        omega
      · rw [List.getElem_drop]
        have hq' := List.idxOf_lt_length_of_mem (hs (List.mem_cons_of_mem _ hq))
        have hi' : i + (pool.idxOf q - i) = pool.idxOf q := by omega
        simpa only [hi'] using (List.getElem_idxOf hq').symm.symm
    refine OrderedFrom.cons pool i p _ ps hi hd (ih hnp (fun q hq => hd ▸ hm q hq) ?_)
    apply (List.pairwise_cons.mp hp).2.imp_of_mem
    intro a b ha hb hab
    have he (q : Piece) (hq : q ∈ ps) :
        pool.idxOf q = i + (p :: pool.drop (i+1)).idxOf q := by
      have hh := idxOf_drop_shift hnd (hm q hq)
      rwa [hd, Nat.min_eq_left hi.le] at hh
    rw [he a ha, he b hb] at hab
    omega

theorem profiles_eq_of_perm {pool ps qs : List Piece} (hnd : pool.Nodup)
    (hp : OrderedFrom pool ps) (hq : OrderedFrom pool qs) (hperm : ps.Perm qs) : ps = qs := by
  have hinj {a b : Piece} (ha : a ∈ pool) (hb : b ∈ pool)
      (he : pool.idxOf a = pool.idxOf b) : a = b := by
    have ha' := List.idxOf_lt_length_of_mem ha
    have hb' := List.idxOf_lt_length_of_mem hb
    have hfin : (⟨pool.idxOf a,ha'⟩ : Fin pool.length) = ⟨pool.idxOf b,hb'⟩ := Fin.ext he
    exact (List.getElem_idxOf ha').symm.trans ((congrArg pool.get hfin).trans (List.getElem_idxOf hb'))
  have hp' : (ps.map (fun p => pool.idxOf p)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hp.pairwise hnd)
  have hq' : (qs.map (fun p => pool.idxOf p)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hq.pairwise hnd)
  have he := (hperm.map (fun p => pool.idxOf p)).eq_of_pairwise' hp' hq'
  have hlist (a b : List Piece) (ha : a ⊆ pool) (hb : b ⊆ pool)
      (hm : a.map (fun p => pool.idxOf p) = b.map (fun p => pool.idxOf p)) : a = b := by
    induction a generalizing b with
    | nil => simpa using hm
    | cons a as ih =>
      cases b with
      | nil => simp at hm
      | cons b bs =>
        have hm' := List.cons.inj hm
        have hh : a = b := hinj (ha List.mem_cons_self) (hb List.mem_cons_self) hm'.1
        have ht := ih bs (fun x hx => ha (List.mem_cons_of_mem _ hx))
          (fun x hx => hb (List.mem_cons_of_mem _ hx)) hm'.2
        rw [hh,ht]
  exact hlist ps qs hp.subset hq.subset he

theorem canonicalProfile_exists {pool ps : List Piece} (hnd : pool.Nodup) (hs : ps ⊆ pool) :
    ∃ qs, ps.Perm qs ∧ OrderedFrom pool qs := by
  let rel := fun a b : Piece => pool.idxOf a ≤ pool.idxOf b
  let : Std.Total rel := ⟨fun a b => Nat.le_total _ _⟩
  let : IsTrans Piece rel := ⟨fun _ _ _ => Nat.le_trans⟩
  have hperm := List.perm_insertionSort rel ps
  exact ⟨_, hperm.symm, orderedFrom_of_pairwise hnd (fun _ hx => hs (hperm.subset hx))
    (List.pairwise_insertionSort rel ps)⟩
end A355997.Local
end
section
namespace A355997

open scoped Classical BigOperators
open SimpleGraph
section

variable {A : Type} [Fintype A] {r : ℕ}

theorem sum_component_card (G : SimpleGraph A) [Fintype G.ConnectedComponent] :
    (∑ c : G.ConnectedComponent, Nat.card c) = Fintype.card A := by
  let (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)

def componentCells (G : SimpleGraph A) := {c : G.ConnectedComponent // 2 ≤ Nat.card c}

noncomputable instance componentCellsFintype (G : SimpleGraph A) : Fintype (componentCells G) := by
  unfold componentCells
  exact Fintype.ofFinite _

noncomputable def normalizedPiece (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3) (c : componentCells C.graph) : Local.Piece :=
  (C.shape_representative hr c.val c.property hm).choose

theorem normalizedPiece_spec (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3) (c : componentCells C.graph) :
    normalizedPiece C hr hm c ∈ Local.shapes r ∧
      ∃ z, z < 2^r ∧ Local.xorShift (C.encodedCells hr c.val) z =
        (normalizedPiece C hr hm c).shape :=
  (C.shape_representative hr c.val c.property hm).choose_spec

theorem normalizedPiece_length (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3) (c : componentCells C.graph) :
    (normalizedPiece C hr hm c).shape.length = Nat.card c.val := by
  obtain ⟨z,_,hz⟩ := (normalizedPiece_spec C hr hm c).2
  rw [← hz,← C.encodedCells_length hr c.val]
  unfold Local.xorShift
  rw [(List.perm_insertionSort _ _).length_eq,List.length_map]

noncomputable def coreShapeList (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3) : List Local.Piece :=
  (Finset.univ : Finset (componentCells C.graph)).toList.map (normalizedPiece C hr hm)

theorem coreShapeList_subset (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3) :
    coreShapeList C hr hm ⊆ Local.shapes r := by
  intro p hp
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
  exact (normalizedPiece_spec C hr hm c).1

theorem coreShapeList_cost (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3) :
    Local.profileCost (coreShapeList C hr hm) = r + 3 := by
  classical
  let : Fintype C.graph.ConnectedComponent := Fintype.ofFinite _
  unfold Local.profileCost coreShapeList
  rw [List.map_map]
  change ((Finset.univ : Finset (componentCells C.graph)).val.toList.map
    (Local.pieceCost ∘ normalizedPiece C hr hm)).sum = _
  rw [Multiset.sum_map_toList]
  change (∑ c : componentCells C.graph, Local.pieceCost (normalizedPiece C hr hm c)) = _
  have h (c : componentCells C.graph) :
      Local.pieceCost (normalizedPiece C hr hm c) = Nat.card c.val - 1 := by
    rw [Local.pieceCost,normalizedPiece_length]
  simp only [h]
  have hc (c : C.graph.ConnectedComponent) :
      Nat.card c - 1 = Nat.card c.toSimpleGraph.edgeSet := by
    have ht := (isTree_iff_connected_and_card.mp (C.forest.isTree_connectedComponent c)).2
    omega
  have hcost : (∑ c : C.graph.ConnectedComponent, (Nat.card c - 1)) = r + 3 := by
    simp_rw [hc]
    let (c : C.graph.ConnectedComponent) : Fintype c.toSimpleGraph.edgeSet := Fintype.ofFinite _
    rw [← hm, ← Nat.card_congr (componentEdgesEquiv C.graph), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
  rw [← hcost]
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun c : C.graph.ConnectedComponent => 2 ≤ Nat.card c)]
  have hz : ∑ c ∈ Finset.univ.filter (fun c : C.graph.ConnectedComponent => ¬2 ≤ Nat.card c),
      (Nat.card c - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro c h
    have := (Finset.mem_filter.mp h).2
    omega
  rw [hz,add_zero]
  symm
  exact Finset.sum_subtype (s := Finset.univ.filter (fun c : C.graph.ConnectedComponent =>
    2 ≤ Nat.card c)) (by simp) (fun c => Nat.card c - 1)

theorem normalizedPiece_eq_of_rep (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3) (c : componentCells C.graph)
    {p : Local.Piece} (hp : p ∈ Local.shapes r) (z : Fin (2^r))
    (hz : Local.xorShift (C.encodedCells hr c.val) z.val = p.shape) :
    normalizedPiece C hr hm c = p := by
  obtain ⟨hmem,w,hw,he⟩ := normalizedPiece_spec C hr hm c
  have hstep : Local.xorShift p.shape (z.val ^^^ w) =
      (normalizedPiece C hr hm c).shape := by
    rw [← hz, Local.xorShift_xor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,he]
  have hshape := Local.shape_representative_unique hr.1 hr.2 hp hmem
    (Local.word_xor_lt r hr z ⟨w,hw⟩) hstep
  have hh := Local.shapeFieldsCertificate_holds r hr.1 hr.2
  simp only [Local.shapeFieldsCertificate, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.inj_on_of_nodup_map hh.1 hmem hp hshape.symm

theorem coreShapeList_length_le (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3) :
    (coreShapeList C hr hm).length ≤ r + 3 := by
  have hp (p : Local.Piece) (h : p ∈ coreShapeList C hr hm) : 0 < Local.pieceCost p := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    rw [Local.pieceCost, normalizedPiece_length]
    have := c.property
    omega
  have hcost := coreShapeList_cost C hr hm
  rw [← hcost]
  unfold Local.profileCost
  have hsum (ps : List Local.Piece) (hp : ∀ p ∈ ps, 0 < Local.pieceCost p) :
      ps.length ≤ (ps.map Local.pieceCost).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h₁ := hp p List.mem_cons_self
      have h₂ := ih (fun p h => hp p (List.mem_cons_of_mem _ h))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  exact hsum _ hp

theorem coreShapeProfile_exists (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3) :
    ∃ ps ∈ Local.pieceMultisets (r+3) (Local.shapes r) (r+3),
      (coreShapeList C hr hm).Perm ps := by
  have hh := Local.shapeFieldsCertificate_holds r hr.1 hr.2
  simp only [Local.shapeFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have hp (p : Local.Piece) (h : p ∈ Local.shapes r) : 0 < Local.pieceCost p := by
    have h' := hh.2 p h
    unfold Local.pieceCost
    omega
  obtain ⟨ps,hperm,horder⟩ := Local.canonicalProfile_exists
    (hh.1.of_map _) (coreShapeList_subset C hr hm)
  refine ⟨ps,(Local.mem_pieceMultisets _ _ hp).mpr ⟨horder,?_ ,?_⟩,hperm⟩
  · rw [← hperm.length_eq]
    exact coreShapeList_length_le C hr hm
  · exact ((hperm.map Local.pieceCost).sum_eq).symm.trans (coreShapeList_cost C hr hm)

theorem coreShapeProfile_unique (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)
    (hm : Nat.card C.graph.edgeSet = r + 3)
    {xs ys : List Local.Piece}
    (hx : xs ∈ Local.pieceMultisets (r+3) (Local.shapes r) (r+3))
    (hy : ys ∈ Local.pieceMultisets (r+3) (Local.shapes r) (r+3))
    (px : (coreShapeList C hr hm).Perm xs) (py : (coreShapeList C hr hm).Perm ys) :
    xs = ys := by
  have hh := Local.shapeFieldsCertificate_holds r hr.1 hr.2
  simp only [Local.shapeFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have hp (p : Local.Piece) (h : p ∈ Local.shapes r) : 0 < Local.pieceCost p := by
    have h' := hh.2 p h
    unfold Local.pieceCost
    omega
  apply Local.profiles_eq_of_perm (hh.1.of_map _) ((Local.mem_pieceMultisets _ _ hp).mp hx).1
    ((Local.mem_pieceMultisets _ _ hp).mp hy).1
  exact px.symm.trans py
end
end A355997
end
section
namespace A355997

open SimpleGraph
section

variable {A : Type} [Fintype A] {r : ℕ} (C : AnchoredCore A r) (hr : 1 ≤ r ∧ r ≤ 3)

theorem encodedCells_image (c : C.graph.ConnectedComponent) [Fintype c] :
    Local.shapeCubeSet r (C.encodedCells hr c) =
      imageOfEmbedding (show c ↪ (Fin r → ZMod 2) from C.coordinatesEmbedding c) := by
  classical
  ext x
  rw [Local.mem_shapeCubeSet,mem_imageOfEmbedding]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨v,hv⟩ := (C.mem_encodedCells hr c a).mp ha
    refine ⟨v,?_⟩
    change C.coordinate v.val = Local.additiveWord r a
    exact ((Local.wordEquiv r hr).apply_symm_apply _).symm.trans (congrArg (Local.additiveWord r) hv)
  · rintro ⟨v,rfl⟩
    let a := (Local.wordEquiv r hr).symm (C.coordinate v.val)
    exact ⟨a.val,(C.mem_encodedCells hr c a.val).mpr ⟨v,rfl⟩,
      (Local.wordEquiv r hr).apply_symm_apply _⟩

theorem encodedCells_of_singleton (c : C.graph.ConnectedComponent)
    (hc : Nat.card c = 1) :
    C.encodedCells hr c = [0] := by
  have hlen : (C.encodedCells hr c).length = 1 := (C.encodedCells_length hr c).trans hc
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hlen
  have h0 : 0 ∈ C.encodedCells hr c := by
    obtain ⟨v⟩ := c.connected_toSimpleGraph.nonempty
    let w := componentRoot C.graph v.val
    have hw : C.graph.connectedComponentMk w = c := by
      exact (ConnectedComponent.sound (reachable_componentRoot C.graph v.val)).trans v.property
    have hz : (Local.wordEquiv r hr : Fin (2^r) → (Fin r → Fin 2)) ⟨0,Nat.two_pow_pos _⟩ = fun _ => 0 := by
      funext i
      simp [Local.wordEquiv,Local.word]
    refine (C.mem_encodedCells hr c 0).mpr ⟨⟨w,hw⟩,?_⟩
    change ((Local.wordEquiv r hr).symm (C.coordinate w)).val = 0
    rw [show C.coordinate w = (fun _ => 0) from C.rooted v.val,← hz,
      (Local.wordEquiv r hr).symm_apply_apply]
  rw [ha,List.mem_singleton] at h0
  simpa [h0] using ha
end
end A355997
end
section
namespace A355997

open scoped BigOperators
open SimpleGraph
section

variable {A B K : Type} {r : ℕ} {V : B → Type}
variable [Fintype A] [Fintype B] [Fintype K] [∀ b, Fintype (V b)]
variable (C : AnchoredCore A r) (p : ∀ b, V b ↪ (Fin r → ZMod 2))
variable [Fintype C.graph.ConnectedComponent] [∀ c : C.graph.ConnectedComponent, Fintype c]
variable (form : B → K) (coreForm : C.graph.ConnectedComponent → K)

noncomputable def blockChartsEquivMatching
    (h : ∀ b c, Nonempty (Translations (imageOfEmbedding (p b))
      (imageOfEmbedding (C.coordinatesEmbedding c))) ↔ coreForm c = form b) :
    BlockCharts C p ≃
      ChartAssignments form coreForm C.coordinatesEmbedding (fun b => imageOfEmbedding (p b)) where
  toFun x := ⟨⟨x.1, fun b => (h b (x.1 b)).mp ⟨equivChartTranslations
    (C.coordinatesEmbedding (x.1 b)) (imageOfEmbedding (p b)) (x.2 b)⟩⟩,x.2⟩
  invFun x := ⟨x.1.val,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype B] [Fintype K] [Fintype C.graph.ConnectedComponent] in
theorem profileChart_nonempty_iff_matching
    (h₀ : ∀ b, Nonempty (V b))
    (h : ∀ b c, Nonempty (Translations (imageOfEmbedding (p b))
      (imageOfEmbedding (C.coordinatesEmbedding c))) ↔ coreForm c = form b) :
    Nonempty (ProfileChart p C) ↔ Nonempty (ShapeEquivs form coreForm) := by
  let e := (profileChartEquivBlockCharts C p h₀).trans (blockChartsEquivMatching C p form coreForm h)
  constructor
  · rintro ⟨x⟩
    exact ⟨(e x).1⟩
  · rintro ⟨x⟩
    refine ⟨e.symm ⟨x,fun b => ?_⟩⟩
    exact (equivChartTranslations (C.coordinatesEmbedding (x.val b))
      (imageOfEmbedding (p b))).symm (Classical.choice ((h b (x.val b)).mpr (x.property b)))

theorem profileChart_count
    (h₀ : ∀ b, Nonempty (V b))
    (h : ∀ b c, Nonempty (Translations (imageOfEmbedding (p b))
      (imageOfEmbedding (C.coordinatesEmbedding c))) ↔ coreForm c = form b)
    (x : ProfileChart p C) :
    Nat.card (ProfileChart p C) =
      (∏ k : K, (Nat.card {b : B // form b = k}).factorial) *
        ∏ b : B, Nat.card (Translations (imageOfEmbedding (p b)) (imageOfEmbedding (p b))) := by
  let e := (profileChartEquivBlockCharts C p h₀).trans (blockChartsEquivMatching C p form coreForm h)
  rw [Nat.card_congr e]
  exact natCard_chartAssignments form coreForm C.coordinatesEmbedding (fun b => imageOfEmbedding (p b))
    (e x).1 (fun b c h' => (h b c).mpr h')
end
end A355997
end
section
namespace A355997.Local

theorem shapeTranslation_card {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) {s : Shape}
    (hs : s.Sublist (List.range (2^r))) :
    Nat.card (Translations (shapeCubeSet r s) (shapeCubeSet r s)) =
      ((List.range (2^r)).filter (fun z => xorShift s z == s)).length := by
  have hnd := hs.nodup List.nodup_range
  have hb (x : ℕ) (hx : x ∈ s) := List.mem_range.mp (hs.subset hx)
  have hsort := (List.pairwise_lt_range.sublist hs).imp Nat.le_of_lt
  rw [← Nat.card_congr (shapeTranslationEquiv hr hnd hnd hsort
    (fun x hx => hx.elim (hb x) (hb x))), count_shapeTranslations]

theorem singletonShapeStabilizer {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) :
    Nat.card (Translations (shapeCubeSet r [0]) (shapeCubeSet r [0])) = 1 := by
  rw [shapeTranslation_card hr (List.singleton_sublist.mpr (List.mem_range.mpr (Nat.two_pow_pos _)))]
  obtain ⟨h₁,h₂⟩ := hr
  interval_cases r <;> decide +kernel

theorem pieceShapeStabilizer {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) (p : Piece)
    (hp : p ∈ shapes r) :
    Nat.card (Translations (shapeCubeSet r p.shape) (shapeCubeSet r p.shape)) = p.stabilizer := by
  have h := shapeCertificate_holds r hr.1 hr.2
  simp only [shapeCertificate,Bool.and_eq_true,List.all_eq_true] at h
  have hh := h.1.2 p hp
  simp only [List.contains_iff_mem, beq_iff_eq] at hh
  rw [shapeTranslation_card hr ((List.mem_sublists'.mp hh.1.2) : _),hh.2]
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open scoped Classical BigOperators
section

variable {n r : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)

abbrev PieceKey (r : ℕ) := Option {p : Piece // p ∈ shapes r}

noncomputable def fullShapeKey (b : fullPieceIndex n ps) : PieceKey r :=
  match b with
  | .inl i => some ⟨ps[i.val], hp (List.getElem_mem i.isLt)⟩
  | .inr _ => none

noncomputable def anchoredShapeKey (C : AnchoredCore (Fin n) r)
    (hm : Nat.card C.graph.edgeSet = r+3) (c : C.graph.ConnectedComponent) : PieceKey r :=
  if hh : 2 ≤ Nat.card c then
    some ⟨normalizedPiece C hr hm ⟨c,hh⟩, (normalizedPiece_spec C hr hm ⟨c,hh⟩).1⟩
  else none

theorem fullPieceEmbedding_image (b : fullPieceIndex n ps) :
    imageOfEmbedding (show FullPieceVertex b ↪ (Fin r → ZMod 2) from fullPieceEmbedding hr hp b) = shapeCubeSet r (fullPieceShape b) := by
  ext x
  rw [mem_imageOfEmbedding,mem_shapeCubeSet]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(fullPieceShape b)[i.val],List.getElem_mem _,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨i,hi⟩,congrArg (additiveWord r) he⟩

theorem translations_nonempty_swap {X : Type} [AddCommGroup X] {s t : Finset X} :
    Nonempty (Translations s t) ↔ Nonempty (Translations t s) := by
  have aux {s t : Finset X} (h : Nonempty (Translations s t)) : Nonempty (Translations t s) := by
    obtain ⟨z,hz⟩ := h.some
    refine ⟨⟨-z,?_⟩⟩
    rw [← hz,← translateSet_add,add_neg_cancel,translateSet_zero]
  exact ⟨aux,aux⟩

theorem translation_labels_equal_iff {C : AnchoredCore (Fin n) r}
    (hm : Nat.card C.graph.edgeSet = r+3) (b : fullPieceIndex n ps)
    (c : C.graph.ConnectedComponent) [Fintype c] :
    Nonempty (Translations (imageOfEmbedding (show FullPieceVertex b ↪ (Fin r → ZMod 2) from fullPieceEmbedding hr hp b))
      (imageOfEmbedding (show c ↪ (Fin r → ZMod 2) from C.coordinatesEmbedding c))) ↔
      anchoredShapeKey hr C hm c = fullShapeKey hp b := by
  rw [fullPieceEmbedding_image hr hp b, ← encodedCells_image C hr c, translations_nonempty_swap]
  let s := C.encodedCells hr c
  let t := fullPieceShape b
  have hS := C.encodedCells_sublist hr c
  have hT := fullPieceShape_sublist hr hp b
  have e := shapeTranslationEquiv hr (hS.nodup List.nodup_range) (hT.nodup List.nodup_range)
    ((List.pairwise_lt_range.sublist hT).imp Nat.le_of_lt)
    (fun x h => h.elim (fun he => List.mem_range.mp (hS.subset he))
      (fun he => List.mem_range.mp (hT.subset he)))
  rw [← e.nonempty_congr]
  cases b with
  | inr i =>
    by_cases hc : 2 ≤ Nat.card c
    · simp only [anchoredShapeKey, dif_pos hc, fullShapeKey, reduceCtorEq, iff_false]
      rintro ⟨z,hz⟩
      have he := congrArg List.length hz
      unfold xorShift at he
      rw [(List.perm_insertionSort _ _).length_eq,List.length_map,C.encodedCells_length hr c] at he
      change Nat.card c = 1 at he
      omega
    · have hpos : 0 < Nat.card c :=
        Nat.card_pos_iff.mpr ⟨c.connected_toSimpleGraph.nonempty,inferInstance⟩
      have he : Nat.card c = 1 := by omega
      simp only [anchoredShapeKey,dif_neg hc,fullShapeKey]
      refine ⟨fun _ => trivial,fun _ => ⟨⟨⟨0,Nat.two_pow_pos _⟩,?_⟩⟩⟩
      change xorShift (C.encodedCells hr c) 0 = [0]
      rw [encodedCells_of_singleton C hr c he]
      exact xorShift_zero _ (by simp)
  | inl i =>
    have hi := hp (List.getElem_mem i.isLt)
    by_cases hc : 2 ≤ Nat.card c
    · constructor
      · rintro ⟨z,hz⟩
        simp only [anchoredShapeKey,dif_pos hc,fullShapeKey,Option.some.injEq]
        apply Subtype.ext
        exact normalizedPiece_eq_of_rep C hr hm ⟨c,hc⟩ hi z hz
      · intro he
        have he' := congrArg (Option.map (fun p : {p : Piece // p ∈ shapes r} => p.val)) he
        simp only [anchoredShapeKey,dif_pos hc,fullShapeKey,Option.map_some,Option.some.injEq] at he'
        obtain ⟨_,z,hz,hrep⟩ := normalizedPiece_spec C hr hm ⟨c,hc⟩
        refine ⟨⟨⟨z,hz⟩,?_⟩⟩
        change xorShift (C.encodedCells hr c) z = ps[i.val].shape
        exact hrep.trans (congrArg Piece.shape he')
    · simp only [anchoredShapeKey,dif_neg hc,fullShapeKey,reduceCtorEq,iff_false]
      rintro ⟨z,hz⟩
      have hshape := shapeFieldsCertificate_holds r hr.1 hr.2
      simp only [shapeFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hshape
      have hlen := congrArg List.length hz
      unfold xorShift at hlen
      rw [(List.perm_insertionSort _ _).length_eq,List.length_map,C.encodedCells_length hr c] at hlen
      have hh := hshape.2 ps[i.val] hi
      change Nat.card c = ps[i.val].shape.length at hlen
      omega
end
end A355997.Local
end
section
namespace A355997.Local

open scoped BigOperators
theorem natCard_enum_fiber {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (f : A → B) (b : B) :
    Nat.card {a : A // f a = b} = ((Finset.univ : Finset A).toList.map f).count b := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hnd := (Finset.univ : Finset A).nodup_toList
  have h := hnd.card_eq_countP (P := fun a => f a = b)
  rw [Finset.toList_toFinset] at h
  rw [h,List.count_eq_countP,List.countP_map]
  congr 1

theorem natCard_get_fiber {B : Type} [DecidableEq B] (l : List B) (b : B) :
    Nat.card {i : Fin l.length // l[i.val] = b} = l.count b := by
  rw [natCard_enum_fiber]
  have hp : ((Finset.univ : Finset (Fin l.length)).toList).Perm (List.finRange l.length) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
      (Finset.univ : Finset (Fin l.length)).nodup_toList (List.nodup_finRange _)
    ext i
    simp
  have he : (List.finRange l.length).map (fun i => l[i.val]) = l := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem (xs := l)
  exact ((hp.map (fun i => l[i.val])).count_eq b).trans (congrArg (List.count b) he)
end A355997.Local
end
section
namespace A355997.Local

open scoped BigOperators
theorem symmetry_eq_prod_factorial (ps : List Piece) (ss : Finset Shape)
    (hss : ∀ p ∈ ps, p.shape ∈ ss) :
    symmetry ps = ∏ s ∈ ss, ((ps.filter fun p => p.shape == s).length).factorial := by
  induction ps with
  | nil => simp [symmetry]
  | cons p ps ih =>
    classical
    have hp : p.shape ∈ ss := hss p List.mem_cons_self
    have hrest : ∀ q ∈ ps, q.shape ∈ ss := fun q hq => hss q (List.mem_cons_of_mem _ hq)
    rw [symmetry,ih hrest,
      ← Finset.prod_erase_mul _ _ hp,← Finset.prod_erase_mul _ _ hp]
    have he :
        (∏ s ∈ ss.erase p.shape,
          ((List.filter (fun q => q.shape == s) (p :: ps)).length).factorial) =
          ∏ s ∈ ss.erase p.shape, ((ps.filter fun q => q.shape == s).length).factorial := by
      apply Finset.prod_congr rfl
      intro s hs
      have hne : p.shape ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
      simp [hne]
    rw [he]
    have hh :
        ((List.filter (fun q => q.shape == p.shape) (p :: ps)).length).factorial =
          ((ps.filter fun q => q.shape == p.shape).length + 1) *
            ((ps.filter fun q => q.shape == p.shape).length).factorial := by
      simp [Nat.factorial_succ]
    rw [hh]
    have hrev : (ps.filter (fun q => p.shape == q.shape)).length =
        (ps.filter (fun q => q.shape == p.shape)).length := by
      congr 1
      apply List.filter_congr
      intro q _
      simp [eq_comm]
    rw [hrev]
    ring
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open scoped Classical BigOperators
section

variable {r n : ℕ} {ps : List Piece}
variable (hr : 1 ≤ r ∧ r ≤ 3) (hp : ps ⊆ shapes r)

def fullKeyNoneEquiv :
    {b : fullPieceIndex n ps // fullShapeKey hp b = none} ≃
      Fin (n - (ps.map (·.shape.length)).sum) where
  toFun := fun x => match x with
    | ⟨.inl i,he⟩ => False.elim (Option.some_ne_none _ he)
    | ⟨.inr i,_⟩ => i
  invFun i := ⟨.inr i,rfl⟩
  left_inv := by
    rintro ⟨i,h⟩
    cases i with
    | inl i => cases h
    | inr i => rfl
  right_inv _ := rfl

def fullKeySomeEquiv (p : {p : Piece // p ∈ shapes r}) :
    {b : fullPieceIndex n ps // fullShapeKey hp b = some p} ≃
      {i : Fin ps.length // ps[i.val] = p.val} where
  toFun := fun x => match x with
    | ⟨.inl i,he⟩ => ⟨i,congrArg Subtype.val (Option.some.inj he)⟩
    | ⟨.inr _,he⟩ => False.elim (by cases he)
  invFun x := ⟨.inl x.val,congrArg some (Subtype.ext x.property)⟩
  left_inv := by
    rintro ⟨i,h⟩
    cases i with
    | inl i => rfl
    | inr i => cases h
  right_inv _ := rfl

theorem profileStabilizer_product :
    (∏ b : fullPieceIndex n ps, Nat.card
      (Translations (imageOfEmbedding (show FullPieceVertex b ↪ (Fin r → ZMod 2) from fullPieceEmbedding hr hp b))
        (imageOfEmbedding (show FullPieceVertex b ↪ (Fin r → ZMod 2) from fullPieceEmbedding hr hp b)))) =
      (ps.map Piece.stabilizer).prod := by
  have hi (b : fullPieceIndex n ps) := fullPieceEmbedding_image hr hp b
  simp_rw [hi]
  change (∏ b : Fin ps.length ⊕ Fin (n - (ps.map (·.shape.length)).sum),
    Nat.card (Translations (shapeCubeSet r (fullPieceShape b)) (shapeCubeSet r (fullPieceShape b)))) = _
  rw [Fintype.prod_sum_type]
  have hp1 (i : Fin ps.length) :
      Nat.card (Translations (shapeCubeSet r (fullPieceShape (n := n) (ps := ps) (.inl i)))
        (shapeCubeSet r (fullPieceShape (n := n) (ps := ps) (.inl i)))) =
      ps[i.val].stabilizer := pieceShapeStabilizer hr _ (hp (List.getElem_mem i.isLt))
  have hp2 (i : Fin (n - (ps.map (·.shape.length)).sum)) :
      Nat.card (Translations (shapeCubeSet r (fullPieceShape (n := n) (ps := ps) (.inr i)))
        (shapeCubeSet r (fullPieceShape (n := n) (ps := ps) (.inr i)))) = 1 :=
    singletonShapeStabilizer hr
  simp_rw [hp1,hp2,Finset.prod_const_one,mul_one]
  rw [← List.prod_ofFn]
  exact congrArg List.prod (List.ofFn_getElem_eq_map ps Piece.stabilizer)

include hr in
theorem profileMultiplicity_product :
    (∏ k : PieceKey r, (Nat.card {b : fullPieceIndex n ps // fullShapeKey hp b = k}).factorial) =
      (n-(ps.map (·.shape.length)).sum).factorial * symmetry ps := by
  rw [Fintype.prod_option,Nat.card_congr (fullKeyNoneEquiv (n := n) hp),Nat.card_fin]
  simp_rw [show ∀ p : {p : Piece // p ∈ shapes r}, Nat.card
        {b : fullPieceIndex n ps // fullShapeKey hp b = some p} = ps.count p.val from
      fun p => (Nat.card_congr (fullKeySomeEquiv (n := n) hp p)).trans (natCard_get_fiber ps p.val)]
  congr 1
  let pool := (shapes r).toFinset
  let s := pool.image Piece.shape
  have hs (p : Piece) (hp' : p ∈ ps) : p.shape ∈ s := by
    exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr (hp hp'),rfl⟩
  rw [symmetry_eq_prod_factorial ps s hs, show
    (∏ p : {p : Piece // p ∈ shapes r}, (ps.count p.val).factorial) =
      ∏ p ∈ pool, (ps.count p).factorial by
      exact (Finset.prod_subtype pool (fun p => List.mem_toFinset) (fun p : Piece => (ps.count p).factorial)).symm]
  have hpool : Set.InjOn Piece.shape ↑pool := by
    intro a ha b hb he
    have hh := shapeFieldsCertificate_holds r hr.1 hr.2
    simp only [shapeFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact List.inj_on_of_nodup_map hh.1 (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) he
  rw [Finset.prod_image hpool]
  apply Finset.prod_congr rfl
  intro p hp'
  congr 1
  rw [List.count_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro q hq
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => congrArg Piece.shape h,
    fun h => hpool (List.mem_toFinset.mpr (hp hq)) hp' h⟩

theorem exactFullProfileChart_count (C : AnchoredCore (Fin n) r)
    (hm : Nat.card C.graph.edgeSet = r+3)
    (x : ProfileChart (fullPieceEmbedding (n := n) hr hp) C) :
    Nat.card (ProfileChart (fullPieceEmbedding (n := n) hr hp) C) =
      (n-(ps.map (·.shape.length)).sum).factorial * symmetry ps * (ps.map Piece.stabilizer).prod := by
  classical
  let : Fintype C.graph.ConnectedComponent := Fintype.ofFinite _
  let (c : C.graph.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  have h := profileChart_count C (fullPieceEmbedding (n := n) hr hp)
    (fullShapeKey hp) (anchoredShapeKey hr C hm)
    (fun b => Fin.pos_iff_nonempty.mp (fullPieceShape_nonempty hr hp b))
    (fun b c => translation_labels_equal_iff hr hp hm b c) x
  refine h.trans ?_
  exact congrArg₂ (· * ·) (profileMultiplicity_product (n := n) hr hp)
    (profileStabilizer_product (n := n) hr hp)
end
end A355997.Local
end
section
namespace A355997.Local

open SimpleGraph
open scoped Classical BigOperators
section

variable {n r : ℕ} (C : AnchoredCore (Fin n) r) (hr : 1 ≤ r ∧ r ≤ 3)
variable (hm : Nat.card C.graph.edgeSet = r+3)

noncomputable def coreSomeKeyEquiv (p : {p : Piece // p ∈ shapes r}) :
    {c : C.graph.ConnectedComponent // anchoredShapeKey hr C hm c = some p} ≃
      {c : componentCells C.graph // normalizedPiece C hr hm c = p.val} := by
  have H (c : C.graph.ConnectedComponent) (he : anchoredShapeKey hr C hm c = some p) :
      ∃ hc : 2 ≤ Nat.card c, normalizedPiece C hr hm ⟨c,hc⟩ = p.val := by
    unfold anchoredShapeKey at he
    split at he
    next h => exact ⟨h,congrArg Subtype.val (Option.some.inj he)⟩
    next => cases he
  let f (x : {c : C.graph.ConnectedComponent // anchoredShapeKey hr C hm c = some p}) :
      {c : componentCells C.graph // normalizedPiece C hr hm c = p.val} :=
    ⟨⟨x.val,(H x.val x.property).choose⟩,(H x.val x.property).choose_spec⟩
  refine Equiv.ofBijective f ⟨fun x y he => Subtype.ext
    (congrArg (fun z : {c : componentCells C.graph // normalizedPiece C hr hm c = p.val} => z.val.val) he),?_⟩
  rintro ⟨c,hc⟩
  have hkey : anchoredShapeKey hr C hm c.val = some p := by
    rw [anchoredShapeKey,dif_pos c.property]
    exact congrArg some (Subtype.ext hc)
  exact ⟨⟨c.val,hkey⟩,Subtype.ext (Subtype.ext rfl)⟩

theorem card_coreSomeKey (p : {p : Piece // p ∈ shapes r}) :
    Nat.card {c : C.graph.ConnectedComponent // anchoredShapeKey hr C hm c = some p} =
      (coreShapeList C hr hm).count p.val := by
  rw [Nat.card_congr (coreSomeKeyEquiv C hr hm p),coreShapeList,natCard_enum_fiber]

theorem coreNoneKey_iff (c : C.graph.ConnectedComponent) :
    anchoredShapeKey hr C hm c = none ↔ ¬ 2 ≤ Nat.card c := by
  unfold anchoredShapeKey
  split <;> simp_all only [reduceCtorEq,not_true_eq_false,iff_self,not_false_eq_true]

theorem sum_coreShapeList_vertices :
    ((coreShapeList C hr hm).map (·.shape.length)).sum =
      ∑ c : componentCells C.graph, Nat.card c.val := by
  unfold coreShapeList
  rw [List.map_map]
  change ((Finset.univ : Finset (componentCells C.graph)).val.toList.map
    (fun x => (normalizedPiece C hr hm x).shape.length)).sum = _
  rw [Multiset.sum_map_toList]
  exact Finset.sum_congr rfl (fun x _ => normalizedPiece_length C hr hm x)

theorem coreNoneKey_count :
    Nat.card {c : C.graph.ConnectedComponent // anchoredShapeKey hr C hm c = none} =
      n - ((coreShapeList C hr hm).map (·.shape.length)).sum := by
  classical
  let : Fintype C.graph.ConnectedComponent := Fintype.ofFinite _
  have hEq := Equiv.subtypeEquivRight (coreNoneKey_iff C hr hm)
  rw [Nat.card_congr hEq,sum_coreShapeList_vertices C hr hm]
  have hs := sum_component_card C.graph
  rw [Fintype.card_fin, ← Fintype.sum_subtype_add_sum_subtype
    (fun c : C.graph.ConnectedComponent => 2 ≤ Nat.card c) (fun c => Nat.card c)] at hs
  have hnone :
      (∑ c : {c : C.graph.ConnectedComponent // ¬2 ≤ Nat.card c}, Nat.card c.val) =
        Nat.card {c : C.graph.ConnectedComponent // ¬2 ≤ Nat.card c} := by
    have h1 (c : {c : C.graph.ConnectedComponent // ¬2 ≤ Nat.card c}) :
        Nat.card c.val = 1 := by
      have hp : 0 < Nat.card c.val :=
        Nat.card_pos_iff.mpr ⟨c.val.connected_toSimpleGraph.nonempty,inferInstance⟩
      have hn := c.property
      omega
    simp only [h1,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact Nat.card_eq_fintype_card.symm
  rw [hnone] at hs
  have hfirst :
      (∑ c ∈ @Finset.univ (componentCells C.graph) (componentCellsFintype C.graph), Nat.card c.val) =
      ∑ c : {c : C.graph.ConnectedComponent // 2 ≤ Nat.card c}, Nat.card c.val := by
    let f (t : Fintype (componentCells C.graph)) :=
      ∑ c ∈ @Finset.univ (componentCells C.graph) t, Nat.card c.val
    let I : Fintype {c : C.graph.ConnectedComponent // 2 ≤ Nat.card c} := inferInstance
    exact congrArg f (Subsingleton.elim (componentCellsFintype C.graph) I)
  rw [hfirst]
  omega
end

section

variable {n r : ℕ} (C : AnchoredCore (Fin n) r) (hr : 1 ≤ r ∧ r ≤ 3)
variable (hm : Nat.card C.graph.edgeSet = r+3)
variable {ps : List Piece} (hp : ps ⊆ shapes r)

theorem chart_nonempty_iff_profile :
    Nonempty (ProfileChart (fullPieceEmbedding (n := n) hr hp) C) ↔
      (coreShapeList C hr hm).Perm ps := by
  classical
  let : Fintype C.graph.ConnectedComponent := Fintype.ofFinite _
  let (c : C.graph.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  let : Fintype (PieceKey r) := Fintype.ofFinite _
  rw [profileChart_nonempty_iff_matching C (fullPieceEmbedding hr hp)
    (fullShapeKey hp) (anchoredShapeKey hr C hm)
    (fun b => Fin.pos_iff_nonempty.mp (fullPieceShape_nonempty hr hp b))
    (fun b c => translation_labels_equal_iff hr hp hm b c)]
  constructor
  · rintro ⟨m⟩
    let eq := shapeEquivsEquivFibers (fullShapeKey (n := n) hp) (anchoredShapeKey hr C hm) m
    apply List.perm_iff_count.mpr
    intro p
    by_cases hmem : p ∈ shapes r
    · let a : {p : Piece // p ∈ shapes r} := ⟨p,hmem⟩
      have h := (Nat.card_congr (eq (some a))).symm
      rw [card_coreSomeKey C hr hm a, Nat.card_congr (fullKeySomeEquiv (n := n) hp a),
        natCard_get_fiber] at h
      exact h
    · have h1 : p ∉ coreShapeList C hr hm := fun h => hmem (coreShapeList_subset C hr hm h)
      have h2 : p ∉ ps := fun h => hmem (hp h)
      rw [List.count_eq_zero_of_not_mem h1,List.count_eq_zero_of_not_mem h2]
  · intro hperm
    let f := fullShapeKey (n := n) hp
    let g := anchoredShapeKey hr C hm
    have H (k : PieceKey r) : Nat.card {b // f b = k} = Nat.card {c // g c = k} := by
      cases k with
      | none =>
        rw [Nat.card_congr (fullKeyNoneEquiv (n := n) hp),Nat.card_fin,coreNoneKey_count C hr hm]
        rw [(hperm.map (fun p => p.shape.length)).sum_eq]
      | some p =>
        rw [Nat.card_congr (fullKeySomeEquiv (n := n) hp p),natCard_get_fiber,card_coreSomeKey C hr hm]
        exact (hperm.count_eq _).symm
    have eq (k : PieceKey r) : {b // f b = k} ≃ {c // g c = k} := by
      let : Fintype {b // f b = k} := Fintype.ofFinite _
      let : Fintype {c // g c = k} := Fintype.ofFinite _
      exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using H k)
    exact ⟨(shapeEquivsEquivFibers f g).symm eq⟩
end
end A355997.Local
end
section
namespace A355997.Local

open scoped BigOperators
def localForestNumerator (r : ℕ) (ps : List Piece) (F : List Link) : ℚ :=
  (nontrivialTreeAssignments r ps : ℚ) *
    (F.map (fun l => (l.matching.length : ℚ))).prod * mass ps F * mobius ps F

def localCoreContrib (n r : ℕ) (ps : List Piece) : ℚ :=
  let v := r + 3 + ps.length
  if nontrivialTreeAssignments r ps ≠ 0 ∧ v ≤ n then
    ((forestsFor r ps).map fun F =>
      (n.descFactorial v : ℚ) * (n : ℚ) ^ ((n : ℤ) - r - F.length - 5) *
        localForestNumerator r ps F /
          (symmetry ps * (ps.map Piece.stabilizer).prod : ℕ)).sum
  else 0

theorem forestTerm_matches (n r : ℕ) (ps : List Piece) (F : List Link)
    (hn : 8 ≤ n) (hr : r ≤ n - 4)
    (hs : 0 < symmetry ps) (ht : 0 < (ps.map Piece.stabilizer).prod) :
    rawTerm n r (r+3+ps.length) F.length (term r ps F (nontrivialTreeAssignments r ps)) =
      ((2 : ℚ) ^ (n - 4) / n.factorial) *
        ((n-4).choose r : ℚ) * (n-4-r).factorial *
          (if r+3+ps.length ≤ n then
            (n.descFactorial (r+3+ps.length) : ℚ) *
              (n : ℚ) ^ ((n : ℤ) - r - F.length - 5) * localForestNumerator r ps F /
                (symmetry ps * (ps.map Piece.stabilizer).prod : ℕ)
          else 0) := by
  by_cases hv : r+3+ps.length ≤ n
  · rw [if_pos hv]
    have hm : term r ps F (nontrivialTreeAssignments r ps) =
        48 * localForestNumerator r ps F /
          (r.factorial * symmetry ps * (ps.map Piece.stabilizer).prod : ℕ) := by
      unfold term localForestNumerator
      have hchoices : (((F.map (·.matching.length)).prod : ℕ) : ℚ) =
          (F.map (fun l => (l.matching.length : ℚ))).prod := by
        rw [Nat.cast_list_prod,List.map_map]
        rfl
      dsimp only
      rw [hchoices]
      ring
    rw [hm, rawTerm_eq_label_factors n r _ F.length _ _ _ hn hv hr hs ht]
    push_cast
    ring
  · rw [rawTerm,if_neg hv,if_neg hv,mul_zero]

theorem profileSum_eq_scaledCoreContrib (n r : ℕ) (ps : List Piece)
    (hn : 8 ≤ n) (hr : r ≤ n - 4)
    (hs : 0 < symmetry ps) (ht : 0 < (ps.map Piece.stabilizer).prod) :
    profileSum n r ps =
      ((2 : ℚ) ^ (n - 4) / n.factorial) *
        ((n-4).choose r : ℚ) * (n-4-r).factorial * localCoreContrib n r ps := by
  unfold profileSum localCoreContrib
  by_cases hc : nontrivialTreeAssignments r ps = 0
  · simp [hc]
  simp only [hc, ne_eq, not_false_eq_true, true_and, if_true]
  by_cases hv : r+3+ps.length ≤ n
  · rw [if_pos hv, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro F _
    simpa [hv] using forestTerm_matches n r ps F hn hr hs ht
  · rw [if_neg hv,mul_zero]
    have hd : ∀ F ∈ forestsFor r ps,
        rawTerm n r (r+3+ps.length) F.length (term r ps F (nontrivialTreeAssignments r ps)) = 0 :=
      fun F _ => by simp [rawTerm,hv]
    rw [List.map_congr_left hd]
    simp

theorem count_from_core_profile
    (n : ℕ) (hn : 8 ≤ n)
    (hcore : ∀ r ∈ Finset.Icc 1 3,
      properCoreSum n r = ((pieceCostSet r).map (localCoreContrib n r)).sum)
    (hpos : ∀ r ∈ Finset.Icc 1 3, ∀ ps ∈ pieceCostSet r,
      0 < symmetry ps ∧ 0 < (ps.map Piece.stabilizer).prod)
    (hraw : rawSum n = ∑ r ∈ Finset.Icc 1 3, ((pieceCostSet r).map (profileSum n r)).sum) :
    (OMA.S_oeis_a355997.polyominoCount n (n-4) : ℚ) = rawSum n := by
  rw [count_eq_core_forests n hn,hraw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [hcore r hr, ← mul_assoc, ← mul_assoc, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ps hp
  have hr' : r ≤ n - 4 := by
    have := (Finset.mem_Icc.mp hr).2
    omega
  exact (profileSum_eq_scaledCoreContrib n r ps hn hr' (hpos r hr ps hp).1 (hpos r hr ps hp).2).symm
end A355997.Local
end
section
namespace A355997

open SimpleGraph
open scoped Classical BigOperators
section

variable {A B : Type} {V : B → Type} {r : ℕ}
variable (p : ∀ b, V b ↪ (Fin r → Fin 2))
variable [Fintype A] [Fintype B] [∀ b, Fintype (V b)]

theorem sum_profile_contribution (v sym stab : ℕ) (hv : v ≤ Fintype.card A)
    (hsize : Fintype.card (Σ b, V b) = Fintype.card A)
    (h : ∀ b, Nonempty (V b)) (hsym : 0 < sym) (hstab : 0 < stab)
    (w : AnchoredCore A r → ℚ) (ok : ProfileTrees p → Prop) (w₀ : ℚ)
    (hcharts : ∀ C : AnchoredCore A r, Nonempty (ProfileChart p C) →
      Nat.card (ProfileChart p C) = (Fintype.card A-v).factorial * sym * stab)
    (hw : ∀ (t : ProfileTrees p) (e : (Σ b, V b) ≃ A),
      w (coreFromProfile p t e) = if ok t then w₀ else 0) :
    (∑ C ∈ @Finset.univ (AnchoredCore A r) (Fintype.ofFinite _),
      if Nonempty (ProfileChart p C) then w C else 0) =
      ((Fintype.card A).descFactorial v : ℚ) *
        Nat.card {t : ProfileTrees p // ok t} * w₀ / (sym * stab : ℕ) := by
  let m := (Fintype.card A-v).factorial * sym * stab
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos
    (Nat.mul_pos (Nat.factorial_pos _) hsym) hstab)
  rw [sum_charted_profiles p hsize h m hm w (fun t => if ok t then w₀ else 0) hcharts hw]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hcard :
      (Finset.univ.filter ok : Finset (ProfileTrees p)).card = Nat.card {t : ProfileTrees p // ok t} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hcard]
  have hfact : ((Fintype.card A).factorial : ℚ) =
      ((Fintype.card A-v).factorial : ℚ) * (Fintype.card A).descFactorial v := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hv).symm
  rw [hfact]
  unfold m
  push_cast
  have hn : ((Fintype.card A-v).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs : (sym : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsym)
  have ht : (stab : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hstab)
  field_simp
end
end A355997
end
section
namespace A355997.Local

open SimpleGraph
open scoped Classical BigOperators
theorem profile_pool {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) {ps : List Piece}
    (hm : ps ∈ pieceCostSet r) : ps ⊆ shapes r := by
  have H := shapeFieldsCertificate_holds r hr.1 hr.2
  simp only [shapeFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at H
  have h p (hp : p ∈ shapes r) : 0 < pieceCost p := by
    unfold pieceCost
    have hh := H.2 p hp
    omega
  exact ((mem_pieceMultisets _ _ h).mp hm).1.subset

theorem profile_size_census {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) {ps : List Piece}
    (hm : ps ∈ pieceCostSet r) :
    (ps.map (·.shape.length)).sum = r+3+ps.length ∧
      0 < symmetry ps ∧ 0 < (ps.map Piece.stabilizer).prod := by
  have hh := profileFieldsCertificate_holds r hr.1 hr.2
  simp only [profileFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have h := hh.2 ps hm
  simp only [beq_iff_eq] at h
  exact ⟨h.1.1.2,h.1.2,h.2⟩

theorem profile_chart_edge_count {n r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) {ps : List Piece}
    (hm : ps ∈ pieceCostSet r) {C : AnchoredCore (Fin n) r}
    (e : ProfileChart (fullPieceEmbedding (n := n) hr (profile_pool hr hm)) C) :
    Nat.card C.graph.edgeSet = r+3 := by
  let hp := profile_pool hr hm
  let q := profileChartBlocks C (fullPieceEmbedding hr hp) e
    (fun b => Fin.pos_iff_nonempty.mp (fullPieceShape_nonempty hr hp b))
  have hb := profileChart_card_bound hr hp e
  have hcomp := Nat.card_congr q
  change Nat.card (Fin ps.length ⊕ Fin (n-(ps.map (·.shape.length)).sum)) =
    Nat.card C.graph.ConnectedComponent at hcomp
  rw [Nat.card_sum,Nat.card_fin,Nat.card_fin,(profile_size_census hr hm).1] at hcomp
  rw [(profile_size_census hr hm).1] at hb
  have hf := forest_edge_card C.forest
  rw [Nat.card_fin] at hf
  omega

theorem profile_charted_proper_sum {n r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3)
    {ps : List Piece} (hps : ps ∈ pieceCostSet r) :
    (∑ C ∈ @Finset.univ (AnchoredCore (Fin n) r) (Fintype.ofFinite _),
      if Nonempty (ProfileChart (fullPieceEmbedding (n := n) hr (profile_pool hr hps)) C)
        ∧ ProperCore C then coreForestContribution C else 0) =
      localCoreContrib n r ps := by
  let hp := profile_pool hr hps
  let p := fullPieceEmbedding (n := n) hr hp
  let v := r+3+ps.length
  have ⟨hv,hs,ht⟩ := profile_size_census hr hps
  let h (b : fullPieceIndex n ps) := Fin.pos_iff_nonempty.mp (fullPieceShape_nonempty hr hp b)
  by_cases hnv : v ≤ n
  · have hsize : Fintype.card (Σ b, FullPieceVertex (n := n) (ps := ps) b) =
        Fintype.card (Fin n) := by
      rw [Fintype.card_fin,card_fullPieceVertices n ps (hv ▸ hnv)]
    let w (C : AnchoredCore (Fin n) r) := if ProperCore C then coreForestContribution C else 0
    let ok := properProfileTree (n := n) hr hp
    let w₀ := profileForestTotal n r ps
    have hcount := properProfileTree_natCard (n := n) hr hp hps
    have hh (C : AnchoredCore (Fin n) r) (hc : Nonempty (ProfileChart p C)) :
        Nat.card (ProfileChart p C) = (Fintype.card (Fin n)-v).factorial * symmetry ps *
          (ps.map Piece.stabilizer).prod := by
      obtain ⟨e⟩ := hc
      rw [exactFullProfileChart_count hr hp C (profile_chart_edge_count hr hps e) e,hv,Fintype.card_fin]
    have hw (t : ProfileTrees p) (e : (Σ b, FullPieceVertex (n := n) (ps := ps) b) ≃ Fin n) :
        w (coreFromProfile p t e) = if ok t then w₀ else 0 := by
      have hk : ProperCore (coreFromProfile p t e) ↔ ok t := by
        unfold ProperCore ok properProfileTree
        exact forall_congr' (fun i => by rw [profileCore_color_count p h t e i])
      unfold w
      rw [hk]
      by_cases ht' : ok t
      · simp only [if_pos ht']
        have hp' : nontrivialTreeAssignments r ps ≠ 0 := by
          rw [← hcount]
          exact Nat.ne_of_gt (Nat.card_pos_iff.mpr ⟨⟨⟨t,ht'⟩⟩,inferInstance⟩)
        let ch := chartFromProfile p t e
        exact coreForestContribution_profile hr hp ch h (profile_chart_edge_count hr hps ch) hps hp'
      · simp only [if_neg ht']
    calc
      _ = ∑ C ∈ @Finset.univ (AnchoredCore (Fin n) r) (Fintype.ofFinite _),
          if Nonempty (ProfileChart p C) then w C else 0 := by
            apply Finset.sum_congr rfl
            intro C _
            by_cases h' : Nonempty (ProfileChart p C) <;> simp [w,h',p]
      _ = (n.descFactorial v : ℚ) * (nontrivialTreeAssignments r ps : ℚ) * w₀ /
          (symmetry ps * (ps.map Piece.stabilizer).prod : ℕ) := by
            simpa only [Fintype.card_fin,show Nat.card {t : ProfileTrees p // ok t} = _ from hcount] using
              sum_profile_contribution p v (symmetry ps) ((ps.map Piece.stabilizer).prod)
              (by simpa only [Fintype.card_fin] using hnv) hsize h hs ht w ok w₀ hh hw
      _ = _ := by
        unfold localCoreContrib
        by_cases hc : nontrivialTreeAssignments r ps = 0
        · simp [hc]
        rw [if_pos ⟨hc,hnv⟩]
        unfold w₀ profileForestTotal
        simp only [div_eq_mul_inv]
        rw [← List.sum_map_mul_left,← List.sum_map_mul_right]
        apply congrArg List.sum
        apply List.map_congr_left
        intro F _
        unfold profileForestWeight localForestNumerator v
        ring
  · rw [localCoreContrib,if_neg (fun hh => hnv hh.2)]
    refine Finset.sum_eq_zero (fun C _ => if_neg ?_)
    rintro ⟨⟨e⟩,_⟩
    apply hnv
    change r+3+ps.length ≤ n
    rw [← hv]
    exact profileChart_card_bound hr hp e

theorem properCoreSum_profile (n r : ℕ) (hr : 1 ≤ r ∧ r ≤ 3) :
    properCoreSum n r = ((pieceCostSet r).map (localCoreContrib n r)).sum := by
  let : Fintype (AnchoredCore (Fin n) r) := Fintype.ofFinite _
  let P := {ps : List Piece // ps ∈ pieceCostSet r}
  let W (p : P) (C : AnchoredCore (Fin n) r) :=
    if Nonempty (ProfileChart (fullPieceEmbedding (n := n) hr (profile_pool hr p.property)) C)
      ∧ ProperCore C then coreForestContribution C else 0
  have hnd : (pieceCostSet r).Nodup := by
    have h := profileFieldsCertificate_holds r hr.1 hr.2
    simp only [profileFieldsCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  rw [listSum_member (pieceCostSet r) hnd (localCoreContrib n r)]
  rw [show (∑ p : P, localCoreContrib n r p.val) =
    ∑ p : P, ∑ C : AnchoredCore (Fin n) r, W p C from
      Finset.sum_congr rfl (fun p _ => (profile_charted_proper_sum (n := n) hr p.property).symm)]
  rw [Finset.sum_comm]
  have hproper :
      properCoreSum n r =
        ∑ C : AnchoredCore (Fin n) r, if ProperCore C ∧ Nat.card C.graph.edgeSet = r+3 then
          coreForestContribution C else 0 := by
    classical
    let S := (Finset.univ : Finset (AnchoredCore (Fin n) r)).filter
      (fun C => ProperCore C ∧ Nat.card C.graph.edgeSet = r+3)
    let e : ProperCoreOfSize n r ≃ ↥S := Equiv.subtypeEquivRight (fun C => by simp [S])
    unfold properCoreSum
    rw [← Finset.sum_filter]
    conv_rhs => rw [← Finset.sum_coe_sort]
    exact @Fintype.sum_equiv _ _ ℚ (Fintype.ofFinite _) inferInstance _ e
      (fun C => coreForestContribution C.val) (fun C => coreForestContribution C.val) (fun _ => rfl)
  rw [hproper]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hc : ProperCore C ∧ Nat.card C.graph.edgeSet = r+3
  · rw [if_pos hc]
    obtain ⟨ps,hps,hperm⟩ := coreShapeProfile_exists C hr hc.2
    let p : P := ⟨ps,hps⟩
    have hC (q : P) :
        Nonempty (ProfileChart (fullPieceEmbedding (n := n) hr (profile_pool hr q.property)) C) ↔
          (coreShapeList C hr hc.2).Perm q.val :=
      chart_nonempty_iff_profile C hr hc.2 (profile_pool hr q.property)
    symm
    rw [Finset.sum_eq_single p]
    · exact if_pos ⟨(hC p).mpr hperm,hc.1⟩
    · intro q _ hne
      apply if_neg
      rintro ⟨hCq,_⟩
      exact hne (Subtype.ext (coreShapeProfile_unique C hr hc.2 q.property hps
        ((hC q).mp hCq) hperm))
    · simp
  · rw [if_neg hc]
    symm
    apply Finset.sum_eq_zero
    intro p _
    refine if_neg ?_
    rintro ⟨⟨e⟩,hp⟩
    exact hc ⟨hp,profile_chart_edge_count hr p.property e⟩
end A355997.Local
end
section

open scoped BigOperators
namespace A355997.Local

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_1_8 : row 1 8 = [2, -36, 1086 / 5, -414992 / 945, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_2_7 : row 2 7 = [72, -11592 / 25, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_2_8 : row 2 8 = [252, -2508, 43589888 / 7245, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_2_9 : row 2 9 = [72, -756, 12192 / 5, -11016 / 5, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_2_10 : row 2 10 = [4, -48, 948 / 5, -1224 / 5, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_3_7 : row 3 7 = [392 / 25, 0, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_3_8 : row 3 8 = [9494 / 5, -239984888 / 21735, 0, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_3_9 : row 3 9 = [1680, -51672 / 5, 65286 / 5, 0, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_3_10 : row 3 10 = [410, -14478 / 5, 28854 / 5, -2700, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_3_11 : row 3 11 = [36, -288, 729, -567, 0, 0] := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem row_3_12 : row 3 12 = [1, -9, 27, -27, 0, 0] := by
  decide +kernel
end A355997.Local

namespace A355997.Local

def validRows : List (ℕ × ℕ) :=
  [(1, 8), (2, 7), (2, 8), (2, 9), (2, 10),
   (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (3, 12)]

def paddedCoefficients : List (ℕ × ℕ × List ℚ) :=
  coefficientRows.map fun (r, v, cs) => (r, v, cs ++ List.replicate (6 - cs.length) 0)

theorem localRows_eq_paddedCoefficients :
    validRows.map (fun (r, v) => (r, v, row r v)) = paddedCoefficients := by
  simp only [validRows, List.map_cons, List.map_nil,
    row_1_8, row_2_7, row_2_8, row_2_9, row_2_10,
    row_3_7, row_3_8, row_3_9, row_3_10, row_3_11, row_3_12]
  decide +kernel

theorem rawTerm_zero (n r v e : ℕ) : rawTerm n r v e 0 = 0 := by
  simp [rawTerm]

theorem rawSum_from_localRows (n : ℕ) :
    (validRows.map fun (r,v) =>
      ((row r v).zipIdx.map fun (c,e) => rawTerm n r v e c).sum).sum = rawSum n := by
  let total (p : ℕ × ℕ × List ℚ) :=
    (p.2.2.zipIdx.map fun (c,e) => rawTerm n p.1 p.2.1 e c).sum
  change ((validRows.map fun (r,v) => (r,v,row r v)).map total).sum = _
  rw [localRows_eq_paddedCoefficients]
  simp [paddedCoefficients, coefficientRows, rawSum, total, List.zipIdx, rawTerm_zero]
end A355997.Local
namespace A355997.Local

def supportsRows (r : ℕ) : Bool :=
  (pieceCostSet r).all fun ps =>
    nontrivialTreeAssignments r ps == 0 ||
      ((validRows.contains (r, r + 3 + ps.length)) &&
        (forestsFor r ps).all (fun F => F.length < 6))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem local_support (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ 3) : supportsRows r = true := by
  interval_cases r <;> decide +kernel

theorem local_support_piece {r : ℕ} (h₁ : 1 ≤ r) (h₂ : r ≤ 3) {ps : List Piece}
    (hp : ps ∈ pieceCostSet r) (hc : nontrivialTreeAssignments r ps ≠ 0) :
    (r, r + 3 + ps.length) ∈ validRows ∧ ∀ F ∈ forestsFor r ps, F.length < 6 := by
  have h := List.all_eq_true.mp (local_support r h₁ h₂) ps hp
  simpa [hc] using h
end A355997.Local
namespace A355997.Local

open scoped BigOperators
theorem profileSizes_of_validRow {r v : ℕ} (hr : r ∈ Finset.Icc 1 3)
    (hv : (r,v) ∈ validRows) : v ∈ profileSizes r := by
  obtain ⟨hi,hj⟩ := Finset.mem_Icc.mp hr
  interval_cases r <;> simpa [validRows, profileSizes] using hv

theorem rawSum_eq_profileSum (n : ℕ) :
    rawSum n = ∑ r ∈ Finset.Icc 1 3, ((pieceCostSet r).map (profileSum n r)).sum := by
  rw [← rawSum_from_localRows n]
  let f (r : ℕ) := ((profileSizes r).map fun v => ((row r v).zipIdx.map
    fun (c,e) => rawTerm n r v e c).sum).sum
  have h :
      (validRows.map fun (r, v) =>
        ((row r v).zipIdx.map fun (c,e) => rawTerm n r v e c).sum).sum =
      ∑ r ∈ Finset.Icc 1 3, f r := by
    have hr : Finset.Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide +kernel
    rw [hr]
    simp [validRows, f, profileSizes, Finset.sum_insert, add_assoc]
  rw [h]
  refine Finset.sum_congr rfl fun r hr => ?_
  have ⟨ha,hb⟩ := Finset.mem_Icc.mp hr
  exact sum_rawTerm_rows n r fun ps hp hc =>
    let hs := local_support_piece ha hb hp hc
    ⟨profileSizes_of_validRow hr hs.1,hs.2⟩
end A355997.Local
end
section
namespace A355997.Local

theorem count_from_local_forests (n : ℕ) (hn : 8 ≤ n) :
    (OMA.S_oeis_a355997.polyominoCount n (n-4) : ℚ) = rawSum n := by
  refine count_from_core_profile n hn (fun r hr => properCoreSum_profile n r (Finset.mem_Icc.mp hr))
    (fun r hr ps hp => (profile_size_census (Finset.mem_Icc.mp hr) hp).2)
    (rawSum_eq_profileSum n)
end A355997.Local

theorem OMA.solution : type_of% @OMA.S_oeis_a355997.main := by
  intro n hn
  calc
    _ = A355997.prefactor n * A355997.polynomial n :=
      A355997.conditional_formula A355997.Local.count_from_local_forests n hn
    _ = _ := by
      unfold A355997.prefactor A355997.polynomial
      ring
end
