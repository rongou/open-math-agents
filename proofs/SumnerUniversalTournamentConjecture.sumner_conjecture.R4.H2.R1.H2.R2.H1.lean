import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R2

/-!
# Cyclic tournament blocks in the Sumner leaf-density range

Credit: @asternberg.
This proves the cyclic host step of R4.H2.R1.H2.R2. It combines mixed-leaf absorption,
rotation of the tree's cyclic coloring, and transfer of vertices whose neighbors all
belong to one receiving color class.
-/

namespace SumnerCyclicTreeColor

open Finset SimpleGraph Digraph
open scoped BigOperators

private def weight {W : Type*} {T : SimpleGraph W} (D : Digraph W)
    [DecidableRel D.Adj] : {a b : W} → T.Walk a b → Fin 3
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ p => (if D.Adj a b then 1 else -1) + weight D p

private lemma weight_concat {W : Type*} {T : SimpleGraph W} (D : Digraph W)
    [DecidableRel D.Adj] {a b z : W} (p : T.Walk a b) (h : T.Adj b z) :
    weight D (p.concat h) = weight D p + (if D.Adj b z then 1 else -1) := by
  induction p with
  | nil => simp [Walk.concat, weight]
  | cons h' p ih =>
    simp only [Walk.concat, Walk.cons_append, weight, add_assoc, add_right_inj]
    exact ih h

theorem exists_color {W : Type*} {T : SimpleGraph W} {D : Digraph W}
    (hT : T.IsTree) (hO : D.IsOrientation T) :
    ∃ c : W → Fin 3, ∀ ⦃u v⦄, D.Adj u v → c v = c u + 1 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  choose p hp _ using hT.existsUnique_path r
  refine ⟨fun v => weight D (p v), ?_⟩
  intro u v huv
  change weight D (p v) = weight D (p u) + 1
  have h := hO.1 _ _ huv
  by_cases hu : u ∈ (p v).support
  · rw [hT.isAcyclic.path_concat (hp u) (hp v) h hu, weight_concat, if_pos huv]
  · have hv := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (hp u) (hp v) h hu
    have hn : ¬ D.Adj v u := (hO.2 _ _ h).mp huv
    rw [hT.isAcyclic.path_concat (hp v) (hp u) h.symm hv, weight_concat, if_neg hn]
    simp

theorem color_leaves_bound {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] {D : Digraph W}
    (hT : T.IsTree) (hO : D.IsOrientation T) (c : W → Fin 3)
    (hc : ∀ ⦃u v⦄, D.Adj u v → c v = c u + 1) (i : Fin 3)
    (hn : 2 ≤ Fintype.card W) :
    2 * (univ.filter (fun v => c v = i)).card + 1 ≤ Fintype.card W +
      (univ.filter (fun v => c v = i ∧ T.degree v = 1)).card := by
  classical
  let H := univ.filter (fun v => c v = i)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos (v : W) : 0 < T.degree v :=
    (T.degree_pos_iff_exists_adj v).mpr (hT.connected.preconnected.exists_adj_of_nontrivial v)
  have proper {a b : W} (hab : T.Adj a b) : c a ≠ c b := by
    by_cases h : D.Adj a b
    · have e := hc h
      intro eq
      rw [← eq] at e
      omega
    · have e := hc (Classical.byContradiction (fun hh => h ((hO.2 _ _ hab).mpr hh)))
      intro eq
      rw [eq] at e
      omega
  have hdis : (H : Set W).PairwiseDisjoint (fun v => T.incidenceFinset v) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e hea heb
    have adj := T.adj_of_mem_incidenceSet hab ((T.mem_incidenceFinset a e).mp hea)
      ((T.mem_incidenceFinset b e).mp heb)
    exact proper adj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have subset : H.biUnion (fun v => T.incidenceFinset v) ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
    exact T.incidenceFinset_subset v hv
  have hsum : ∑ v ∈ H, T.degree v ≤ T.edgeFinset.card := by
    simpa [Finset.card_biUnion hdis] using Finset.card_le_card subset
  have point (v : W) : 2 ≤ T.degree v + (if T.degree v = 1 then 1 else 0) := by
    have := hpos v
    split <;> omega
  have lb := Finset.sum_le_sum (s := H) (fun v _ => point v)
  have hf : H.filter (fun v => T.degree v = 1) =
      univ.filter (fun v => c v = i ∧ T.degree v = 1) := by
    ext v
    simp [H]
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_boole, hf, Nat.cast_id] at lb
  have he := hT.card_edgeFinset
  change 2 * H.card + 1 ≤ _
  omega

end SumnerCyclicTreeColor

namespace SumnerCyclicTreeColor
open Finset SimpleGraph

/-- Besides every edge incident to class j, count a separate edge for each
vertex of class i adjacent to class k. -/
theorem nonpure_count {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (c : W → Fin 3)
    (proper : ∀ ⦃v w⦄, T.Adj v w → c v ≠ c w) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hn : 2 ≤ Fintype.card W) :
    2 * (univ.filter (fun v => c v = j)).card +
      (univ.filter (fun v => c v = i ∧ ∃ w, T.Adj v w ∧ c w = k)).card + 1 ≤
      Fintype.card W + (univ.filter (fun v => c v = j ∧ T.degree v = 1)).card := by
  classical
  let H := univ.filter (fun v => c v = j)
  let S := univ.filter (fun v => c v = i ∧ ∃ w, T.Adj v w ∧ c w = k)
  have cols (v : S) : c v = i := (mem_filter.mp v.property).2.1
  have nbr (v : S) : ∃ w, T.Adj v w ∧ c w = k := (mem_filter.mp v.property).2.2
  choose f hadj hf using nbr
  let edge (v : S) := s(v.val, f v)
  have inj : Function.Injective edge := by
    intro a b h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Subtype.ext h.1
    · exact (hik ((cols a).symm.trans ((congrArg c h.1).trans (hf b)))).elim
  let E := univ.image edge
  have ecard : E.card = S.card := by
    rw [show E = univ.image edge from rfl, card_image_of_injective _ inj, card_univ, Fintype.card_coe]
  let F := H.biUnion (fun v => T.incidenceFinset v)
  have dis : (H : Set W).PairwiseDisjoint (fun v => T.incidenceFinset v) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro e he1 he2
    have ab := T.adj_of_mem_incidenceSet hab ((T.mem_incidenceFinset a e).mp he1)
      ((T.mem_incidenceFinset b e).mp he2)
    exact proper ab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hd : Disjoint E F := by
    apply Finset.disjoint_left.mpr
    intro e he h
    obtain ⟨v, _, rfl⟩ := mem_image.mp he
    obtain ⟨u, hu, he'⟩ := mem_biUnion.mp h
    have hcol : c u = j := (mem_filter.mp hu).2
    rcases (T.mk'_mem_incidenceSet_iff.mp ((T.mem_incidenceFinset u _).mp he')).2 with h | h
    · exact hij ((cols v).symm.trans ((congrArg c h).symm.trans hcol))
    · exact hjk (hcol.symm.trans ((congrArg c h).trans (hf v)))
  have sub : E ∪ F ⊆ T.edgeFinset := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨v, _, rfl⟩ := mem_image.mp he
      exact T.mem_edgeFinset.mpr (hadj v)
    · obtain ⟨v, _, hv⟩ := mem_biUnion.mp he
      exact T.incidenceFinset_subset v hv
  have edges := card_le_card sub
  rw [card_union_of_disjoint hd, ecard, show F = H.biUnion (fun v => T.incidenceFinset v) from rfl,
    card_biUnion dis] at edges
  simp only [SimpleGraph.card_incidenceFinset_eq_degree] at edges
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have point (v : W) : 2 ≤ T.degree v + (if T.degree v = 1 then 1 else 0) := by
    have pos := (T.degree_pos_iff_exists_adj v).mpr (hT.connected.preconnected.exists_adj_of_nontrivial v)
    split <;> omega
  have lb := Finset.sum_le_sum (s := H) (fun v _ => point v)
  have filter_eq : H.filter (fun v => T.degree v = 1) =
      univ.filter (fun v => c v = j ∧ T.degree v = 1) := by ext v; simp [H]
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_boole,
    filter_eq, Nat.cast_id] at lb
  have he := hT.card_edgeFinset
  change 2 * H.card + S.card + 1 ≤ _
  omega
end SumnerCyclicTreeColor

namespace SumnerCyclic

open Digraph Finset

private theorem local_star {L U V : Type} [Fintype L] [Nonempty L]
    (G : Digraph V) (hG : G.IsTournament) (e : L × Bool ↪ U) (j : U ↪ V)
    (outward : Bool) :
    ∃ x : U, ∃ f : L ↪ U, (∀ l, x ≠ f l) ∧
      ∀ l, if outward then G.Adj (j x) (j (f l)) else G.Adj (j (f l)) (j x) := by
  classical
  let E := e.trans j
  let H : Digraph (L × Bool) := ⟨fun u v =>
    if outward then G.Adj (E u) (E v) else G.Adj (E v) (E u)⟩
  have hH : H.IsTournament := by
    cases outward <;> exact ⟨fun u => hG.1 _, fun u v h => by
      first | exact hG.2 _ _ (E.injective.ne h).symm | exact hG.2 _ _ (E.injective.ne h)⟩
  have hn := Fintype.card_pos (α := L)
  obtain ⟨x, hx⟩ := SumnerHallMaster.exists_outDeg_ge_n_sub_one
    (n := Fintype.card L + 1) (by omega) H (by simp; omega) hH
  let N := univ.filter (H.Adj x)
  obtain ⟨f⟩ : Nonempty (L ↪ ↥N) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; simpa [N] using hx)
  let f' : L ↪ L × Bool := f.trans (Function.Embedding.subtype _)
  have ha (l : L) : H.Adj x (f' l) := (mem_filter.mp (f l).property).2
  refine ⟨e x, f'.trans e, fun l h => hH.1 x (by simpa [e.injective h] using ha l), ?_⟩
  exact ha

/-- Simultaneously embed stars of the given sign with leaves attached by p. -/
theorem pack_stars {C L V : Type} [Fintype C] [Fintype L] [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : G.IsTournament) (p : L → C) (outward : Bool)
    (hc : Fintype.card C ≤ Fintype.card V)
    (ht : Fintype.card C + 2 * Fintype.card L ≤ Fintype.card V + 1) :
    ∃ f : C ⊕ L → V, Function.Injective f ∧ ∀ l,
      if outward then G.Adj (f (.inl (p l))) (f (.inr l))
      else G.Adj (f (.inr l)) (f (.inl (p l))) := by
  classical
  let Unused := {c : C // ¬ ∃ l, p l = c}
  let Slot := Unused ⊕ (L × Bool)
  let own : Slot → C := Sum.elim Subtype.val (fun z => p z.1)
  obtain ⟨e⟩ : Nonempty (Slot ↪ V) := by
    apply Function.Embedding.nonempty_of_card_le
    have hb : Fintype.card Unused ≤ Fintype.card C := Fintype.card_subtype_le _
    rcases isEmpty_or_nonempty L with h | hl
    · simp [Slot]; omega
    · obtain ⟨l⟩ := hl
      have hs : Fintype.card Unused < Fintype.card C :=
        Fintype.card_subtype_lt (x := p l) (by exact fun h => h ⟨l, rfl⟩)
      simp [Slot]; omega
  let Fib (c : C) := {l : L // p l = c}
  let Pool (c : C) := {s : Slot // own s = c}
  let j (c : C) : Pool c ↪ V := (Function.Embedding.subtype _).trans e
  have block (c : C) : ∃ x : Pool c, ∃ f : Fib c ↪ Pool c,
      (∀ l, x ≠ f l) ∧ ∀ l, if outward then G.Adj (j c x) (j c (f l))
        else G.Adj (j c (f l)) (j c x) := by
    rcases isEmpty_or_nonempty (Fib c) with he | hn
    · have h : ¬ ∃ l, p l = c := fun ⟨l, hl⟩ => he.false ⟨l, hl⟩
      exact ⟨⟨.inl ⟨c, h⟩, rfl⟩, Function.Embedding.ofIsEmpty, isEmptyElim, isEmptyElim⟩
    · let emb : Fib c × Bool ↪ Pool c :=
        ⟨fun z => ⟨.inr (z.1.val, z.2), z.1.property⟩, by
          rintro ⟨⟨l, hl⟩, a⟩ ⟨⟨m, hm⟩, b⟩ h
          have hpair : (l, a) = (m, b) := Sum.inr.inj (congrArg Subtype.val h)
          cases hpair; rfl⟩
      exact local_star G hG emb (j c) outward
  choose x f hne harc using block
  let map : C ⊕ L → Slot := Sum.elim (fun c => (x c).val) (fun l => (f (p l) ⟨l, rfl⟩).val)
  refine ⟨e ∘ map, e.injective.comp ?_, ?harc⟩
  case harc =>
    intro l
    exact harc (p l) ⟨l, rfl⟩
  intro a b hab
  have owners := congrArg own hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have h : a = b := (x a).property.symm.trans (owners.trans (x b).property)
      exact congrArg Sum.inl h
    | inr l =>
      have h : a = p l := (x a).property.symm.trans (owners.trans (f (p l) ⟨l, rfl⟩).property)
      subst a
      exact False.elim (hne _ _ (Subtype.ext hab))
  | inr l =>
    cases b with
    | inl b =>
      have h : b = p l := (x b).property.symm.trans (owners.symm.trans (f (p l) ⟨l, rfl⟩).property)
      subst b
      exact False.elim (hne _ _ (Subtype.ext hab.symm))
    | inr m =>
      have h : p l = p m := (f (p l) ⟨l, rfl⟩).property.symm.trans (owners.trans (f (p m) ⟨m, rfl⟩).property)
      have transport (a b : L) (c d : C) (ha : p a = c) (hb : p b = d) (hh : c = d)
          (eq : (f c ⟨a, ha⟩).val = (f d ⟨b, hb⟩).val) : a = b := by
        cases hh
        exact congrArg Subtype.val ((f c).injective (Subtype.ext eq))
      exact congrArg Sum.inr (transport l m _ _ rfl rfl h hab)

end SumnerCyclic

namespace SumnerBalancedCyclic

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture

private def cell {U : Type} [Fintype U] (c : U → Fin 3) (i : Fin 3) : Finset U :=
  univ.filter (fun v => c v = i)

@[simp] private lemma mem_cell {U : Type} [Fintype U] {c : U → Fin 3} {i : Fin 3} {v : U} :
    v ∈ cell c i ↔ c v = i := by simp [cell]

private lemma shifted_cell {U : Type} [Fintype U] (c : U → Fin 3) (j i : Fin 3) :
    cell (fun x => c x - j) i = cell c (i + j) := by
  ext x
  simp [sub_eq_iff_eq_add]

private lemma next_ne (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

private lemma eq_last_of_succ_zero (i : Fin 3) (h : i + 1 = 0) : i = 2 := by
  fin_cases i <;> revert h <;> decide

private lemma place_part
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsTournament) (g : V → Fin 3) (i : Fin 3) (fallback : V)
    (c : W → Fin 3) (M : Finset W) (p : W → W) (hp : ∀ w ∈ M, p w ∉ M)
    (hfit : #(cell c i \ M) ≤ #(cell g i) ∧
      #(cell c i \ M) + 2 * #(M.filter (fun w => c (p w) = i)) ≤ #(cell g i) + 1) :
    ∃ f : W → V,
      (∀ w, (if w ∈ M then c (p w) else c w) = i → g (f w) = i) ∧
      Set.InjOn f {w | (if w ∈ M then c (p w) else c w) = i} ∧
      ∀ w ∈ M, c (p w) = i →
        if i = 2 then G.Adj (f (p w)) (f w) else G.Adj (f w) (f (p w)) := by
  classical
  let C := cell c i \ M
  let L := M.filter (fun w => c (p w) = i)
  let H := cell g i
  let R : Digraph H := ⟨fun a b => G.Adj a.1 b.1⟩
  have hR : R.IsTournament :=
    ⟨fun a => hG.1 a.1, fun a b hab => hG.2 a.1 b.1 (fun h => hab (Subtype.ext h))⟩
  let parent : L → C := fun w =>
    ⟨p w.1, mem_sdiff.mpr
      ⟨mem_cell.mpr (mem_filter.mp w.2).2, hp w.1 (mem_filter.mp w.2).1⟩⟩
  have hc : Fintype.card C ≤ Fintype.card H := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hfit.1
  have ht : Fintype.card C + 2 * Fintype.card L ≤ Fintype.card H + 1 := by
    rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact hfit.2
  obtain ⟨e, he, hedge⟩ := SumnerCyclic.pack_stars R hR parent (decide (i = 2)) hc ht
  let f : W → V := fun w =>
    if hl : w ∈ L then (e (.inr ⟨w, hl⟩)).1
    else if hc : w ∈ C then (e (.inl ⟨w, hc⟩)).1
    else fallback
  have leaf_mem : ∀ w ∈ M, c (p w) = i → w ∈ L :=
    fun w hw h => mem_filter.mpr ⟨hw, h⟩
  have center_mem : ∀ w, w ∉ M → c w = i → w ∈ C :=
    fun w hw h => mem_sdiff.mpr ⟨mem_cell.mpr h, hw⟩
  have leaf_not_mem : ∀ w, w ∉ M → w ∉ L :=
    fun w hw h => hw (mem_filter.mp h).1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro w hw
    by_cases h : w ∈ M
    · have hl := leaf_mem w h (by simpa [h] using hw)
      simpa [f, hl] using mem_cell.mp (e (.inr ⟨w, hl⟩)).2
    · have hL := leaf_not_mem w h
      have hc := center_mem w h (by simpa [h] using hw)
      simpa [f, hL, hc] using mem_cell.mp (e (.inl ⟨w, hc⟩)).2
  · intro a ha b hb hab
    change (if a ∈ M then c (p a) else c a) = i at ha
    change (if b ∈ M then c (p b) else c b) = i at hb
    by_cases ham : a ∈ M <;> by_cases hbm : b ∈ M
    · have hal := leaf_mem a ham (by simpa [ham] using ha)
      have hbl := leaf_mem b hbm (by simpa [hbm] using hb)
      have heq := he (Subtype.ext (by simpa [f, hal, hbl] using hab) :
        e (.inr ⟨a, hal⟩) = e (.inr ⟨b, hbl⟩))
      exact congrArg Subtype.val (Sum.inr.inj heq)
    · have hal := leaf_mem a ham (by simpa [ham] using ha)
      have hbl := leaf_not_mem b hbm
      have hbc := center_mem b hbm (by simpa [hbm] using hb)
      have heq := he (Subtype.ext (by simpa [f, hal, hbl, hbc] using hab) :
        e (.inr ⟨a, hal⟩) = e (.inl ⟨b, hbc⟩))
      cases heq
    · have hal := leaf_not_mem a ham
      have hac := center_mem a ham (by simpa [ham] using ha)
      have hbl := leaf_mem b hbm (by simpa [hbm] using hb)
      have heq := he (Subtype.ext (by simpa [f, hal, hac, hbl] using hab) :
        e (.inl ⟨a, hac⟩) = e (.inr ⟨b, hbl⟩))
      cases heq
    · have hal := leaf_not_mem a ham
      have hac := center_mem a ham (by simpa [ham] using ha)
      have hbl := leaf_not_mem b hbm
      have hbc := center_mem b hbm (by simpa [hbm] using hb)
      have heq := he (Subtype.ext (by simpa [f, hal, hac, hbl, hbc] using hab) :
        e (.inl ⟨a, hac⟩) = e (.inl ⟨b, hbc⟩))
      exact congrArg Subtype.val (Sum.inl.inj heq)
  · intro w hw hi
    have hwl := leaf_mem w hw hi
    have hpl := leaf_not_mem (p w) (hp w hw)
    have hpc := center_mem (p w) (hp w hw) hi
    by_cases h : i = 2
    · simpa [h, f, hwl, hpl, hpc, parent, R] using hedge ⟨w, hwl⟩
    · simpa [h, f, hwl, hpl, hpc, parent, R] using hedge ⟨w, hwl⟩

private theorem embeds_with_leaf_set_zero
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {T : SimpleGraph W} [DecidableRel T.Adj] (hO : D.IsOrientation T)
    {G : Digraph V} (hG : G.IsTournament) (fallback : V)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (M : Finset W) (hMsub : M ⊆ (cell c 0).filter (fun w => T.degree w = 1))
    (hroom : #(cell c 0 \ M) ≤ #(cell g 0))
    (hother : ∀ i, i ≠ 0 → #(cell c i) ≤ #(cell g i) ∧
      #(cell c i) + 2 * #M ≤ #(cell g i) + 1) : Embeds D G := by
  classical
  have hMc : ∀ w ∈ M, c w = 0 :=
    fun w hw => mem_cell.mp (mem_filter.mp (hMsub hw)).1
  have hMd : ∀ w ∈ M, T.degree w = 1 :=
    fun w hw => (mem_filter.mp (hMsub hw)).2
  have hp_ex : ∀ w ∈ M, ∃ p : W, T.Adj w p ∧ ∀ z, T.Adj w z → z = p := by
    intro w hw
    exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hMd w hw)
  choose p' hp' using hp_ex
  let p (w : W) : W := if hw : w ∈ M then p' w hw else w
  have hp : ∀ w ∈ M, T.Adj w (p w) ∧ ∀ z, T.Adj w z → z = p w := by
    intro w hw
    simpa [p, hw] using hp' w hw
  have hp_color : ∀ w ∈ M, c (p w) ≠ 0 := by
    intro w hw h0
    have hwp := (hp w hw).1
    by_cases hd : D.Adj w (p w)
    · exact next_ne 0 (by simpa only [hMc w hw, h0] using (hc hd).symm)
    · have hd' : D.Adj (p w) w := by
        by_contra h
        exact hd ((hO.2 w (p w) hwp).mpr h)
      exact next_ne 0 (by simpa only [hMc w hw, h0] using (hc hd').symm)
  have hp_keep : ∀ w ∈ M, p w ∉ M := fun w hw h => hp_color w hw (hMc _ h)
  have hfit : ∀ i,
      #(cell c i \ M) ≤ #(cell g i) ∧
      #(cell c i \ M) + 2 * #(M.filter (fun w => c (p w) = i)) ≤ #(cell g i) + 1 := by
    intro i
    by_cases hi : i = 0
    · subst i
      have hz : M.filter (fun w => c (p w) = 0) = ∅ := by
        rw [filter_eq_empty_iff]
        intro w hw
        exact hp_color w hw
      rw [hz, card_empty]
      constructor <;> omega
    · have hcardC := card_le_card (sdiff_subset : cell c i \ M ⊆ cell c i)
      have hcardL := card_filter_le M (fun w => c (p w) = i)
      have hr := hother i hi
      constructor <;> omega
  choose F hFcolor hFinj hFarc using
    fun i => place_part hG g i fallback c M p hp_keep (hfit i)
  let c' : W → Fin 3 := fun w => if w ∈ M then c (p w) else c w
  let f : W → V := fun w => F (c' w) w
  have hf : ∀ w, g (f w) = c' w := fun w => hFcolor (c' w) w rfl
  have heq : ∀ i w, c' w = i → f w = F i w := fun i w h => by rw [show f w = F (c' w) w from rfl, h]
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ M
    · have hb : b = p a := (hp a ha).2 b (hO.1 _ _ hab)
      subst b
      have hkeep := hp_keep a ha
      have h1 : c (p a) = 1 := by simpa only [hMc a ha, zero_add] using hc hab
      have ha' : c' a = 1 := by simp [c', ha, h1]
      have hb' : c' (p a) = 1 := by simp [c', hkeep, h1]
      rw [heq 1 a ha', heq 1 (p a) hb']
      simpa using hFarc 1 a ha h1
    · by_cases hb : b ∈ M
      · have haeq : a = p b := (hp b hb).2 a (hO.1 _ _ hab).symm
        subst a
        have hkeep := hp_keep b hb
        have h2 : c (p b) = 2 := eq_last_of_succ_zero _ ((hc hab).symm.trans (hMc b hb))
        have ha' : c' (p b) = 2 := by simp [c', hkeep, h2]
        have hb' : c' b = 2 := by simp [c', hb, h2]
        rw [heq 2 (p b) ha', heq 2 b hb']
        simpa using hFarc 2 b hb h2
      · apply hg
        rw [hf, hf]
        simpa [c', ha, hb] using hc hab
  · intro a b hab
    have hc' : c' a = c' b := (hf a).symm.trans ((congrArg g hab).trans (hf b))
    apply hFinj (c' b) hc' rfl
    rwa [← heq (c' b) a hc', ← heq (c' b) b rfl]

/-- Move exactly `t` leaves from one color class into their parents' classes. The bounds
for each recipient allow all `t` leaves to arrive in that class. -/
theorem embeds_after_moving_leaves
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {T : SimpleGraph W} [DecidableRel T.Adj] (hO : D.IsOrientation T)
    {G : Digraph V} (hG : G.IsTournament) (fallback : V)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (j : Fin 3) (t : ℕ)
    (hleaves : t ≤ #{w | c w = j ∧ T.degree w = 1})
    (hroom : #{w | c w = j} ≤ #{v | g v = j} + t)
    (hother : ∀ i, i ≠ j → #{w | c w = i} ≤ #{v | g v = i} ∧
      #{w | c w = i} + 2 * t ≤ #{v | g v = i} + 1) : Embeds D G := by
  classical
  let c' (w : W) := c w - j
  let g' (v : V) := g v - j
  have hc' : ∀ ⦃a b⦄, D.Adj a b → c' b = c' a + 1 := by
    intro a b hab
    dsimp only [c']
    rw [hc hab]
    abel
  have hg' : ∀ a b, g' b = g' a + 1 → G.Adj a b := by
    intro a b h
    apply hg
    calc
      g b = (g b - j) + j := (sub_add_cancel _ _).symm
      _ = (g a - j + 1) + j := congrArg (fun i => i + j) h
      _ = g a + 1 := by abel
  have hzero : cell c' 0 = cell c j := by rw [show cell c' 0 = cell c (0 + j) from shifted_cell c j 0, zero_add]
  have hzeroG : cell g' 0 = cell g j := by rw [show cell g' 0 = cell g (0 + j) from shifted_cell g j 0, zero_add]
  have ht : t ≤ #((cell c' 0).filter (fun w => T.degree w = 1)) := by
    rw [hzero]
    simpa only [cell, filter_filter] using hleaves
  obtain ⟨M, hM, hMcard⟩ := exists_subset_card_eq ht
  refine embeds_with_leaf_set_zero hO hG fallback c' hc' g' hg' M hM ?_ ?_
  · have hsub : M ⊆ cell c' 0 := fun _ hw => (mem_filter.mp (hM hw)).1
    rw [card_sdiff_of_subset hsub, hzero, hzeroG, hMcard]
    exact Nat.sub_le_iff_le_add.mpr hroom
  · intro i hi
    have hne : i + j ≠ j := fun h =>
      hi (add_right_cancel (h.trans (zero_add j).symm))
    rw [show cell c' i = cell c (i + j) from shifted_cell c j i,
      show cell g' i = cell g (i + j) from shifted_cell g j i, hMcard]
    exact hother (i + j) hne

end SumnerBalancedCyclic

namespace SumnerCyclicLeaves

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)

private def cell {V : Type} [Fintype V] (g : V → Fin 3) (i : Fin 3) : Finset V :=
  univ.filter fun v => g v = i

@[simp] private lemma mem_cell {V : Type} [Fintype V] {g : V → Fin 3} {i : Fin 3} {v : V} :
    v ∈ cell g i ↔ g v = i := by simp [cell]

private lemma disjoint_cells {V : Type} [Fintype V] (g : V → Fin 3) {i j : Fin 3}
    (h : i ≠ j) : Disjoint (cell g i) (cell g j) :=
  disjoint_left.mpr fun _ hi hj => h ((mem_cell.mp hi).symm.trans (mem_cell.mp hj))

private lemma color_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma nonadjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.Connected) (hn : 3 ≤ Fintype.card W)
    {a b : W} (ha : T.degree a = 1) (hb : T.degree b = 1) : ¬ T.Adj a b := by
  intro hab
  have ha' := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ha
  have hb' := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hb
  have hwalk {x y : W} (p : T.Walk x y) : x = a ∨ x = b → y = a ∨ y = b := by
    induction p with
    | nil => exact id
    | cons h _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (ha'.unique h hab))
      · exact ih (Or.inl (hb'.unique h hab.symm))
  have hcover : ({a, b} : Finset W) = univ := eq_univ_of_forall fun w => by
    obtain ⟨p⟩ := hT.preconnected a w
    simpa using hwalk p (Or.inl rfl)
  have hcard := congrArg Finset.card hcover
  rw [card_pair (T.ne_of_adj hab), card_univ] at hcard
  omega

private lemma pack_into_cells {L V : Type} [Fintype L] [Fintype V]
    (q : L → Fin 3) (g : V → Fin 3) (R : Fin 3 → Finset V) (v0 : V)
    (hR : ∀ i, R i ⊆ cell g i)
    (hcap : ∀ i, #(cell q i) ≤ #(R i)) :
    ∃ F : L → V, Function.Injective F ∧ ∀ l, F l ∈ R (q l) := by
  classical
  have hpart : ∀ i, ∃ f : L → V, Set.InjOn f {l | q l = i} ∧
      ∀ l, q l = i → f l ∈ R i := by
    intro i
    obtain ⟨e⟩ : Nonempty (↥(cell q i) ↪ ↥(R i)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcap i)
    let f (l : L) : V := if h : q l = i then (e ⟨l, mem_cell.mpr h⟩).1 else v0
    refine ⟨f, ?_, fun l h => ?_⟩
    · intro a ha b hb hab
      change q a = i at ha
      change q b = i at hb
      have heq : e ⟨a, mem_cell.mpr ha⟩ = e ⟨b, mem_cell.mpr hb⟩ :=
        Subtype.ext (by simpa [f, ha, hb] using hab)
      exact congrArg Subtype.val (e.injective heq)
    · rw [show f l = (e ⟨l, mem_cell.mpr h⟩).1 by simp [f, h]]
      exact (e ⟨l, mem_cell.mpr h⟩).2
  choose f hf hmem using hpart
  let F (l : L) := f (q l) l
  have hF : ∀ l, F l ∈ R (q l) := fun l => hmem (q l) l rfl
  refine ⟨F, ?_, hF⟩
  intro a b eq
  have hcolor : ∀ l, g (F l) = q l := fun l => mem_cell.mp (hR (q l) (hF l))
  have hab : q a = q b := (hcolor a).symm.trans ((congrArg g eq).trans (hcolor b))
  apply hf (q b) hab rfl
  change f (q a) a = f (q b) b at eq
  simpa only [hab] using eq

private theorem embeds_of_middle_part {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T)
    (hW : Fintype.card W = n)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (g : V → Fin 3) (hg : ∀ x y, g y = g x + 1 → G.Adj x y)
    (hsmall : ∀ j, #(cell g 1) ≤ #(cell g j))
    (hpos : 0 < #(cell g 1)) (hn : 2 ≤ n - #(cell g 1))
    (hLeaves : #(cell g 1) ≤ #{w | T.degree w = 1}) :
    Embeds D G := by
  classical
  let A := cell g 0
  let B := cell g 1
  let C := cell g 2
  obtain ⟨L, hLsub, hLc⟩ := exists_subset_card_eq hLeaves
  let K := Lᶜ
  have hK : #K = n - #B := by rw [show K = Lᶜ from rfl, card_compl, hW, hLc]
  have hp_ex : ∀ l : L, ∃ p : K, T.Adj l.1 p.1 ∧ ∀ w, T.Adj l.1 w → w = p.1 := by
    intro l
    have hl : T.degree l.1 = 1 := (mem_filter.mp (hLsub l.2)).2
    obtain ⟨p, hAdj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
    have hp : p ∈ K := mem_compl.mpr fun hm => by
      have hpd := (mem_filter.mp (hLsub hm)).2
      exact nonadjacent_leaves hT.connected (by omega) hl hpd hAdj
    exact ⟨⟨p, hp⟩, hAdj, huniq⟩
  choose p hp using hp_ex
  let out (l : L) := D.Adj (p l).1 l.1
  let Lout : Finset L := univ.filter out
  let Lin : Finset L := Loutᶜ
  have htotal : #Lout + #Lin = #B := by
    rw [show Lin = Loutᶜ from rfl, card_add_card_compl, Fintype.card_coe, hLc]
  have hout_le : #Lout ≤ #B := by
    rw [← htotal]
    exact Nat.le_add_right _ _
  have hin_le : #Lin ≤ #B := by
    rw [← htotal]
    exact Nat.le_add_left _ _
  obtain ⟨RA, hRAsub, hRAc⟩ := exists_subset_card_eq
    (show #Lout ≤ #A from hout_le.trans (hsmall 0))
  obtain ⟨RC, hRCsub, hRCc⟩ := exists_subset_card_eq
    (show #Lin ≤ #C from hin_le.trans (hsmall 2))
  have hBA : Disjoint B RA := (disjoint_cells g (by decide : (1 : Fin 3) ≠ 0)).mono_right hRAsub
  have hBC : Disjoint B RC := (disjoint_cells g (by decide : (1 : Fin 3) ≠ 2)).mono_right hRCsub
  have hAC : Disjoint RA RC := (disjoint_cells g (by decide : (0 : Fin 3) ≠ 2)).mono hRAsub hRCsub
  let Z := B ∪ RA ∪ RC
  let U := Zᶜ
  have hZ : #Z = 2 * #B := by
    change #(B ∪ RA ∪ RC) = 2 * #B
    rw [card_union_of_disjoint (by simpa only [disjoint_union_left] using And.intro hBC hAC),
      card_union_of_disjoint hBA, hRAc, hRCc]
    omega
  have hU : #U = 2 * (n - #B) - 2 := by
    rw [show U = Zᶜ from rfl, card_compl, hV, hZ]
    omega
  have hK2 : 2 ≤ #K := by rw [hK]; exact hn
  have hKlt : #K < n := by
    rw [hK]
    exact Nat.sub_lt (by omega) hpos
  have hUcard : #U = 2 * #K - 2 := by rw [hK]; exact hU
  have hUpos : 1 ≤ #U := by rw [hUcard]; omega
  obtain ⟨f, hfinj⟩ := embeds_induced_forest_of_ih ih ⟨T, hT, hO⟩
    (A := K) (le_trans (by decide : 1 ≤ 2) hK2) hKlt hG (U := U) hUpos hUcard.ge
  have hparent_color (l : L) : g (f (p l)).1 = 0 ∨ g (f (p l)).1 = 2 := by
    rcases color_cases (g (f (p l)).1) with h | h | h
    · exact Or.inl h
    · exact (mem_compl.mp (f (p l)).2 (mem_union_left RC (mem_union_left RA (mem_cell.mpr h)))).elim
    · exact Or.inr h
  let q (l : L) : Fin 3 :=
    if out l then (if g (f (p l)).1 = 0 then 1 else 0)
    else (if g (f (p l)).1 = 2 then 1 else 2)
  let R (i : Fin 3) := if i = 0 then RA else if i = 1 then B else RC
  have hR0 : R 0 = RA := by simp [R]
  have hR1 : R 1 = B := by simp [R]
  have hR2 : R 2 = RC := by simp [R]
  have hR : ∀ i, R i ⊆ cell g i := by
    intro i
    rcases color_cases i with rfl | rfl | rfl
    · rw [hR0]; exact hRAsub
    · rw [hR1]
    · rw [hR2]; exact hRCsub
  have hRZ : ∀ i, R i ⊆ Z := by
    intro i v hv
    rcases color_cases i with rfl | rfl | rfl
    · exact mem_union_left RC (mem_union_right B (hR0 ▸ hv))
    · exact mem_union_left RC (mem_union_left RA (hR1 ▸ hv))
    · exact mem_union_right (B ∪ RA) (hR2 ▸ hv)
  have hcap : ∀ i, #(cell q i) ≤ #(R i) := by
    intro i
    rcases color_cases i with rfl | rfl | rfl
    · rw [hR0, hRAc]
      apply card_le_card
      intro l hl
      by_cases ho : out l
      · exact mem_filter.mpr ⟨mem_univ l, ho⟩
      · rcases hparent_color l with h | h <;>
          exact (by simpa [q, ho, h] using mem_cell.mp hl : False).elim
    · rw [hR1, ← hLc, ← Fintype.card_coe L, ← card_univ]
      exact card_le_card (subset_univ _)
    · rw [hR2, hRCc]
      apply card_le_card
      intro l hl
      apply mem_compl.mpr
      intro hLout
      have ho : out l := (mem_filter.mp hLout).2
      rcases hparent_color l with h | h <;>
        exact (by simpa [q, ho, h] using mem_cell.mp hl : False).elim
  let v0 : V := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨F, hF_inj, hF_mem⟩ := pack_into_cells q g R v0 hR hcap
  have hFq (l : L) : g (F l) = q l := mem_cell.mp (hR (q l) (hF_mem l))
  have hFz (l : L) : F l ∈ Z := hRZ (q l) (hF_mem l)
  have add0 : (0 : Fin 3) + 1 = 1 := by decide
  have add1 : (1 : Fin 3) + 1 = 2 := by decide
  have add2 : (2 : Fin 3) + 1 = 0 := by decide
  have hExtend (l : L) :
      (D.Adj (p l).1 l.1 → G.Adj (f (p l)).1 (F l)) ∧
      (D.Adj l.1 (p l).1 → G.Adj (F l) (f (p l)).1) := by
    constructor
    · intro ho
      have ho' : out l := ho
      apply hg
      rw [hFq]
      rcases hparent_color l with h | h <;> simp [q, ho', h, add0, add2]
    · intro hi
      have ho : ¬ out l := (hO.2 l.1 (p l).1 (hp l).1).mp hi
      apply hg
      rw [hFq]
      rcases hparent_color l with h | h <;> simp [q, ho, h, add1, add2]
  let E (w : W) : V :=
    if h : w ∈ L then F ⟨w, h⟩ else (f ⟨w, mem_compl.mpr h⟩).1
  refine ⟨⟨E, ?_⟩, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ L
    · let l : L := ⟨a, ha⟩
      have hp_eq : b = (p l).1 := (hp l).2 b (hO.1 a b hab)
      subst b
      have hb : (p l).1 ∉ L := mem_compl.mp (p l).2
      simpa [E, ha, hb, l] using (hExtend l).2 hab
    · by_cases hb : b ∈ L
      · let l : L := ⟨b, hb⟩
        have hp_eq : a = (p l).1 := (hp l).2 a (hO.1 a b hab).symm
        subst a
        have ha' : (p l).1 ∉ L := mem_compl.mp (p l).2
        simpa [E, ha', hb, l] using (hExtend l).1 hab
      · have h := f.map_adj' (u := ⟨a, mem_compl.mpr ha⟩) (v := ⟨b, mem_compl.mpr hb⟩) hab
        simpa [E, ha, hb] using h
  · intro a b hab
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
    · have heq : F ⟨a, ha⟩ = F ⟨b, hb⟩ := by simpa [E, ha, hb] using hab
      exact congrArg Subtype.val (hF_inj heq)
    · have heq : F ⟨a, ha⟩ = (f ⟨b, mem_compl.mpr hb⟩).1 := by simpa [E, ha, hb] using hab
      exact (mem_compl.mp (f ⟨b, mem_compl.mpr hb⟩).2 (heq ▸ hFz ⟨a, ha⟩)).elim
    · have heq : (f ⟨a, mem_compl.mpr ha⟩).1 = F ⟨b, hb⟩ := by simpa [E, ha, hb] using hab
      exact (mem_compl.mp (f ⟨a, mem_compl.mpr ha⟩).2 (heq.symm ▸ hFz ⟨b, hb⟩)).elim
    · have heq : f ⟨a, mem_compl.mpr ha⟩ = f ⟨b, mem_compl.mpr hb⟩ :=
        Subtype.ext (by simpa [E, ha, hb] using hab)
      exact congrArg Subtype.val (hfinj heq)

/-- A smallest nonempty block of a cyclic tournament absorbs the same number of leaves of
either sign, given the smaller-order Sumner hypothesis. -/
theorem embeds_of_smallest_block_leaves {n : ℕ}
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (g : V → Fin 3) (hg : ∀ x y, g y = g x + 1 → G.Adj x y)
    (i : Fin 3)
    (hsmall : ∀ j, #{v | g v = i} ≤ #{v | g v = j})
    (hpos : 0 < #{v | g v = i}) (hn : 2 ≤ n - #{v | g v = i})
    (hLeaves : #{v | g v = i} ≤ #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg (w : W) : #{z | D.Adj w z ∨ D.Adj z w} = T.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h => h.elim (hO.1 w z) (fun h' => (hO.1 z w h').symm), ?_⟩
    intro h
    by_cases hw : D.Adj w z
    · exact Or.inl hw
    · exact Or.inr (Classical.byContradiction fun hz => hw ((hO.2 w z h).mpr hz))
  simp_rw [hdeg] at hLeaves
  let t := i - 1
  let g' (v : V) := g v - t
  have hc (j : Fin 3) : cell g' j = cell g (j + t) := by
    ext v
    simp [g', sub_eq_iff_eq_add]
  have hbase : 1 + t = i := by dsimp [t]; abel
  have hB : cell g' 1 = cell g i := by rw [hc, hbase]
  have hg' : ∀ x y, g' y = g' x + 1 → G.Adj x y := by
    intro x y h
    apply hg
    calc
      g y = (g y - t) + t := (sub_add_cancel _ _).symm
      _ = (g x - t + 1) + t := congrArg (fun j => j + t) h
      _ = g x + 1 := by abel
  refine embeds_of_middle_part ih hT hO hW hV hG g' hg' ?_ ?_ ?_ ?_
  · intro j
    rw [hB, hc]
    exact hsmall _
  · rwa [hB]
  · rwa [hB]
  · rwa [hB]

end SumnerCyclicLeaves

namespace SumnerCyclicDensity

open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
  (embeds_induced_forest_of_ih)

private abbrev Induction (n : ℕ) : Prop :=
  ∀ m, 2 ≤ m → m < n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = m → IsOrientedTree D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G

private def cell {U : Type} [Fintype U] (c : U → Fin 3) (i : Fin 3) : Finset U :=
  univ.filter (fun v => c v = i)

@[simp] private lemma mem_cell {U : Type} [Fintype U] {c : U → Fin 3} {i : Fin 3} {v : U} :
    v ∈ cell c i ↔ c v = i := by simp [cell]

private lemma next_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide

private def align (i j : Fin 3) : Fin 3 ≃ Fin 3 where
  toFun p := p + (j - i)
  invFun p := p - (j - i)
  left_inv p := add_sub_cancel_right p (j - i)
  right_inv p := sub_add_cancel p (j - i)

private lemma align_self (i j : Fin 3) : align i j i = j := by
  change i + (j - i) = j
  abel

private lemma align_next (i j k : Fin 3) : align i j (k + 1) = align i j k + 1 := by
  change k + 1 + (j - i) = k + (j - i) + 1
  abel

private lemma align_cell {W : Type} [Fintype W] (c : W → Fin 3) (i j k : Fin 3) :
    cell (align i j ∘ c) (align i j k) = cell c k := by
  ext w
  simp

private lemma third_index : ∀ (a b : Fin 3), a ≠ b → ∃ z, a ≠ z ∧ b ≠ z := by decide

private lemma three_cases : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
    ∀ i, i = a ∨ i = b ∨ i = c := by decide

private lemma alignment_cases : ∀ (x y a b m : Fin 3),
    x ≠ y → a ≠ b → a ≠ m → b ≠ m →
    (align y a x = b ∧ align x a y = m) ∨ (align y a x = m ∧ align x a y = b) := by
  decide

private lemma sum_class_cards {U : Type} [Fintype U] (S : Finset U) (c : U → Fin 3)
    (a b d : Fin 3) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    #(S.filter (fun v => c v = a)) + #(S.filter (fun v => c v = b)) +
      #(S.filter (fun v => c v = d)) = #S := by
  have hu : ({a, b, d} : Finset (Fin 3)) = univ := eq_univ_of_forall fun i => by
    simpa using three_cases a b d hab had hbd i
  have h := sum_card_fiberwise_eq_card_filter S (univ : Finset (Fin 3)) c
  rw [← hu, sum_insert, sum_insert, sum_singleton] at h
  · simpa [add_assoc, hu] using h
  · simpa
  · simp [hab, had]

private lemma embed_cells {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {G : Digraph V} (v0 : V) (c : W → Fin 3) (g : V → Fin 3)
    (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a ∨ c b = c a + 1)
    (hpart : ∀ i, Embeds (⟨fun a b : cell c i => D.Adj a.1 b.1⟩ : Digraph (cell c i))
      (⟨fun a b : cell g i => G.Adj a.1 b.1⟩ : Digraph (cell g i))) : Embeds D G := by
  classical
  have he : ∀ i, ∃ f : W → V, (∀ w, c w = i → g (f w) = i) ∧
      Set.InjOn f {w | c w = i} ∧
      ∀ a b, c a = i → c b = i → D.Adj a b → G.Adj (f a) (f b) := by
    intro i
    obtain ⟨e, he⟩ := hpart i
    let f (w : W) : V := if h : c w = i then (e ⟨w, mem_cell.mpr h⟩).1 else v0
    refine ⟨f, ?_, ?_, ?_⟩
    · intro w hw
      simpa [f, hw] using mem_cell.mp (e ⟨w, mem_cell.mpr hw⟩).2
    · intro a ha b hb hab
      change c a = i at ha
      change c b = i at hb
      have heq : e ⟨a, mem_cell.mpr ha⟩ = e ⟨b, mem_cell.mpr hb⟩ :=
        Subtype.ext (by simpa [f, ha, hb] using hab)
      exact congrArg Subtype.val (he heq)
    · intro a b ha hb hab
      have h := e.map_adj' (u := ⟨a, mem_cell.mpr ha⟩) (v := ⟨b, mem_cell.mpr hb⟩) hab
      simpa [f, ha, hb] using h
  choose f hf hfi hfa using he
  let F (w : W) := f (c w) w
  have hF (w : W) : g (F w) = c w := hf _ _ rfl
  refine ⟨⟨F, ?_⟩, ?_⟩
  · intro a b hab
    rcases hc hab with h | h
    · change G.Adj (f (c a) a) (f (c b) b)
      rw [h]
      exact hfa (c a) a b rfl h hab
    · exact hg _ _ (by rw [hF, hF, h])
  · intro a b hab
    have h := (hF a).symm.trans ((congrArg g hab).trans (hF b))
    apply hfi (c b) h rfl
    change f (c a) a = f (c b) b at hab
    simpa only [h] using hab

private lemma independent_cell {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] {D : Digraph W} {G : Digraph V} (c : W → Fin 3)
    (g : V → Fin 3) (i : Fin 3) (hcap : #(cell c i) ≤ #(cell g i))
    (hno : ∀ ⦃a b⦄, D.Adj a b → c a = i → c b = i → False) :
    Embeds (⟨fun a b : cell c i => D.Adj a.1 b.1⟩ : Digraph (cell c i))
      (⟨fun a b : cell g i => G.Adj a.1 b.1⟩ : Digraph (cell g i)) := by
  obtain ⟨e⟩ : Nonempty (↥(cell c i) ↪ ↥(cell g i)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcap)
  exact ⟨⟨e, fun {a b} hab => (hno hab (mem_cell.mp a.2) (mem_cell.mp b.2)).elim⟩, e.injective⟩

private lemma embed_direct {W V : Type} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] {D : Digraph W} {G : Digraph V} (v0 : V)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (hcap : ∀ i, #(cell c i) ≤ #(cell g i)) : Embeds D G := by
  apply embed_cells v0 c g hg (fun {a b} h => Or.inr (hc h))
  intro i
  apply independent_cell c g i (hcap i)
  intro a b hab ha hb
  exact next_ne i (by simpa only [ha, hb] using (hc hab).symm)

private lemma embed_pure_move {n : ℕ} (ih : Induction n)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {G : Digraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hO : D.IsOrientation T) (hG : G.IsTournament) (v0 : V)
    (c : W → Fin 3) (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1)
    (g : V → Fin 3) (hg : ∀ a b, g b = g a + 1 → G.Adj a b)
    (i j : Fin 3) (hij : i ≠ j) (t : ℕ)
    (hpure : t ≤ #{w | c w = i ∧ ∀ a, T.Adj w a → c a = j})
    (hleft : #(cell c i) ≤ #(cell g i) + t)
    (hrec : 2 ≤ #(cell c j) + t) (hrec_lt : #(cell c j) + t < n)
    (hcap : 2 * (#(cell c j) + t) - 2 ≤ #(cell g j))
    (hother : ∀ k, k ≠ i → k ≠ j → #(cell c k) ≤ #(cell g k)) : Embeds D G := by
  classical
  obtain ⟨M, hM, hMt⟩ := exists_subset_card_eq hpure
  have hm (w : W) (hw : w ∈ M) := (mem_filter.mp (hM hw)).2
  let c' (w : W) := if w ∈ M then j else c w
  have hleftCell : cell c' i = cell c i \ M := by
    ext w
    by_cases hw : w ∈ M <;> simp [c', hw, hij.symm]
  have hrecCell : cell c' j = cell c j ∪ M := by
    ext w
    by_cases hw : w ∈ M <;> simp [c', hw]
  have hotherCell {k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) : cell c' k = cell c k := by
    ext w
    by_cases hw : w ∈ M
    · simp [c', hw, hkj.symm, (hm w hw).1, hki.symm]
    · simp [c', hw]
  have hrecDis : Disjoint (cell c j) M := disjoint_left.mpr fun w hw h =>
    hij ((hm w h).1.symm.trans (mem_cell.mp hw))
  have hrecCard : #(cell c' j) = #(cell c j) + t := by
    rw [hrecCell, card_union_of_disjoint hrecDis, hMt]
  have hleftFit : #(cell c' i) ≤ #(cell g i) := by
    rw [hleftCell, card_sdiff_of_subset (fun w h => mem_cell.mpr (hm w h).1), hMt]
    exact Nat.sub_le_iff_le_add.mpr hleft
  have hadj {a b} (hab : D.Adj a b) :
      (c' a = j ∧ c' b = j) ∨ c' b = c' a + 1 := by
    by_cases ha : a ∈ M
    · have hb := (hm a ha).2 b (hO.1 _ _ hab)
      exact Or.inl ⟨by simp [c', ha], by by_cases hbM : b ∈ M <;> simp [c', hbM, hb]⟩
    · by_cases hb : b ∈ M
      · have ha' := (hm b hb).2 a (hO.1 _ _ hab).symm
        exact Or.inl ⟨by simp [c', ha, ha'], by simp [c', hb]⟩
      · exact Or.inr (by simpa [c', ha, hb] using hc hab)
  apply embed_cells v0 c' g hg (fun {a b} hab =>
    (hadj hab).elim (fun h => Or.inl (h.2.trans h.1.symm)) Or.inr)
  intro k
  by_cases hkj : k = j
  · subst k
    have hpos : 1 ≤ #(cell c' j) := by rw [hrecCard]; omega
    have hlt : #(cell c' j) < n := by rwa [hrecCard]
    have hUpos : 1 ≤ #(cell g j) := by omega
    exact embeds_induced_forest_of_ih ih ⟨T, hT, hO⟩ hpos hlt hG hUpos
      (by rwa [hrecCard])
  · apply independent_cell c' g k
    · by_cases hki : k = i
      · rwa [hki]
      · rw [hotherCell hki hkj]
        exact hother k hki hkj
    · intro a b hab ha hb
      rcases hadj hab with h | h
      · exact hkj (ha.symm.trans h.1)
      · exact next_ne k (by simpa only [ha, hb] using h.symm)

private lemma proper_colors {W : Type} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) (c : W → Fin 3)
    (hc : ∀ ⦃a b⦄, D.Adj a b → c b = c a + 1) :
    ∀ ⦃a b⦄, T.Adj a b → c a ≠ c b := by
  classical
  intro a b hab heq
  by_cases hd : D.Adj a b
  · exact next_ne (c a) ((hc hd).symm.trans heq.symm)
  · have hd' : D.Adj b a := Classical.byContradiction fun hh => hd ((hO.2 a b hab).mpr hh)
    exact next_ne (c b) ((hc hd').symm.trans heq)

private lemma class_proper {W : Type} [Fintype W] [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card W) (c : W → Fin 3)
    (hp : ∀ ⦃a b⦄, T.Adj a b → c a ≠ c b) (i : Fin 3) :
    #(cell c i) ≤ Fintype.card W - 1 := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a⟩ := hT.connected.nonempty
  obtain ⟨b, hab⟩ := hT.connected.preconnected.exists_adj_of_nontrivial a
  have hw : ∃ w, c w ≠ i := by
    by_cases h : c a = i
    · exact ⟨b, fun hb => hp hab (h.trans hb.symm)⟩
    · exact ⟨a, h⟩
  obtain ⟨w, hw⟩ := hw
  have hsub : cell c i ⊆ univ.erase w := fun v hv =>
    mem_erase.mpr ⟨fun he => hw (he ▸ mem_cell.mp hv), mem_univ v⟩
  have h := card_le_card hsub
  rwa [card_erase_of_mem (mem_univ w), card_univ] at h

private def leaves_at {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (c : W → Fin 3) (i : Fin 3) : Finset W :=
  univ.filter (fun w => c w = i ∧ T.degree w = 1)

private def pure_at {W : Type} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (c : W → Fin 3) (i j : Fin 3) : Finset W :=
  univ.filter (fun w => c w = i ∧ ∀ a, T.Adj w a → c a = j)

private lemma pure_bound {W : Type} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card W)
    (c : W → Fin 3) (hp : ∀ ⦃a b⦄, T.Adj a b → c a ≠ c b)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    #(cell c i) + 2 * #(cell c j) + 1 ≤ Fintype.card W + #(leaves_at T c j) +
      #(pure_at T c i j) := by
  classical
  let Q := univ.filter (fun v => c v = i ∧ ∃ w, T.Adj v w ∧ c w = k)
  have hQ : Q ⊆ cell c i := fun _ hv => mem_cell.mpr (mem_filter.mp hv).2.1
  have hP : pure_at T c i j = cell c i \ Q := by
    ext w
    simp only [pure_at, mem_filter, mem_univ, true_and, mem_sdiff, mem_cell, Q]
    refine ⟨fun ⟨hi, hw⟩ => ⟨hi, fun h => ?_⟩, fun ⟨hi, hnQ⟩ => ⟨hi, fun a ha => ?_⟩⟩
    · obtain ⟨a, hadj, hk⟩ := h.2
      exact hjk ((hw a hadj).symm.trans hk)
    · rcases three_cases i j k hij hik hjk (c a) with h | h | h
      · exact (hp ha (hi.trans h.symm)).elim
      · exact h
      · exact (hnQ ⟨hi, a, ha, h⟩).elim
  have hb := SumnerCyclicTreeColor.nonpure_count hT c hp i j k hij hik hjk hn
  change 2 * #(cell c j) + #Q + 1 ≤ Fintype.card W + #(leaves_at T c j) at hb
  have hQc := card_le_card hQ
  rw [hP, card_sdiff_of_subset hQ]
  omega

set_option maxHeartbeats 800000 in
private theorem embed_dense_large_min {n : ℕ} (ih : Induction n)
    {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {D : Digraph W} {G : Digraph V} {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hO : D.IsOrientation T) (hG : G.IsTournament)
    (hW : Fintype.card W = n) (hn : 2 ≤ n) (hV : Fintype.card V = 2 * n - 2)
    (c : W → Fin 3) (hc : ∀ ⦃u v⦄, D.Adj u v → c v = c u + 1)
    (g : V → Fin 3) (hg : ∀ u v, g v = g u + 1 → G.Adj u v)
    (x y z a b m : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab : a ≠ b) (ham : a ≠ m) (hbm : b ≠ m)
    (hY : #(cell c y) ≤ #(cell c x)) (hZ : #(cell c z) ≤ #(cell c y))
    (hBM : #(cell g b) ≤ #(cell g m)) (hMA : #(cell g m) ≤ #(cell g a))
    (k : ℕ) (hk : (univ.filter (fun w : W => T.degree w = 1)).card = k)
    (hDens : n + 4 ≤ 3 * k) (hkB : k < #(cell g b)) :
    Embeds D G := by
  classical
  let X := #(cell c x)
  let Y := #(cell c y)
  let Z := #(cell c z)
  let A := #(cell g a)
  let B := #(cell g b)
  let M := #(cell g m)
  have hcs : X + Y + Z = n := by
    simpa [X, Y, Z, cell, hW] using sum_class_cards (univ : Finset W) c x y z hxy hxz hyz
  have hgs : A + B + M = 2 * n - 2 := by
    simpa [A, B, M, cell, hV] using sum_class_cards (univ : Finset V) g a b m hab ham hbm
  have hmin (i : Fin 3) : B ≤ #(cell g i) := by
    rcases three_cases a b m hab ham hbm i with rfl | rfl | rfl
    · exact hBM.trans hMA
    · exact le_rfl
    · exact hBM
  have v0 : V := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  have hcol := proper_colors hO c hc
  have h2W : 2 ≤ Fintype.card W := by rwa [hW]
  have ca (s : Fin 3) : ∀ ⦃u v⦄, D.Adj u v →
      (align s a ∘ c) v = (align s a ∘ c) u + 1 := by
    intro u v huv
    simp only [Function.comp_apply, hc huv, align_next]
  have direct (s : Fin 3) (hfit : ∀ i, #(cell c i) ≤ #(cell g (align s a i))) : Embeds D G := by
    apply embed_direct v0 (align s a ∘ c) (ca s) g hg
    intro i
    obtain ⟨j, rfl⟩ := (align s a).surjective i
    rw [align_cell]
    exact hfit j
  have move_leaf (s j : Fin 3) (t : ℕ) (ht : t ≤ #(leaves_at T c j))
      (hroom : #(cell c j) ≤ #(cell g (align s a j)) + t)
      (hfit : ∀ i, i ≠ j → #(cell c i) ≤ #(cell g (align s a i)) ∧
        #(cell c i) + 2 * t ≤ #(cell g (align s a i)) + 1) : Embeds D G := by
    refine SumnerBalancedCyclic.embeds_after_moving_leaves hO hG v0 (align s a ∘ c)
      (ca s) g hg (align s a j) t ?_ ?_ ?_
    · change t ≤ #(leaves_at T (align s a ∘ c) (align s a j))
      simpa [leaves_at, Function.comp_apply] using ht
    · change #(cell (align s a ∘ c) (align s a j)) ≤ _
      rwa [align_cell]
    · intro i hi
      obtain ⟨r, rfl⟩ := (align s a).surjective i
      change #(cell (align s a ∘ c) (align s a r)) ≤ _ ∧
        #(cell (align s a ∘ c) (align s a r)) + 2 * t ≤ _
      rw [align_cell]
      exact hfit r (fun h => hi (congrArg (align s a) h))
  have move_pure (i j r : Fin 3) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
      (t : ℕ) (ht : t ≤ #(pure_at T c i j))
      (hroom : #(cell c i) ≤ #(cell g (align j a i)) + t)
      (hsize : 2 ≤ #(cell c j) + t) (hslt : #(cell c j) + t < n)
      (hcap : 2 * (#(cell c j) + t) - 2 ≤ A) (hminor : #(cell c r) ≤ B) : Embeds D G := by
    refine embed_pure_move ih hT hO hG v0 (align j a ∘ c) (ca j) g hg (align j a i)
      (align j a j) ((align j a).injective.ne hij) t ?_ ?_ ?_ ?_ ?_ ?_
    · change t ≤ #(pure_at T (align j a ∘ c) (align j a i) (align j a j))
      simpa [pure_at, Function.comp_apply] using ht
    · rwa [align_cell]
    · rwa [align_cell]
    · rwa [align_cell]
    · rwa [align_cell, align_self]
    · intro p hpi hpj
      obtain ⟨q, rfl⟩ := (align j a).surjective p
      rw [align_cell]
      rcases three_cases i j r hij hir hjr q with rfl | rfl | rfl
      · exact (hpi rfl).elim
      · exact (hpj rfl).elim
      · exact hminor.trans (hmin _)
  by_cases hsmall : Y ≤ B
  · by_cases hXfit : X ≤ A
    · apply direct x
      intro i
      rcases three_cases x y z hxy hxz hyz i with rfl | rfl | rfl
      · rwa [align_self]
      · exact hsmall.trans (hmin _)
      · exact hZ.trans (hsmall.trans (hmin _))
    · have hproper := class_proper hT h2W c hcol x
      have hleaf : 2 * X + 1 ≤ n + #(leaves_at T c x) := by
        rw [← hW]
        exact SumnerCyclicTreeColor.color_leaves_bound hT hO c hc x h2W
      apply move_leaf x x (X - A)
      · omega
      · rw [align_self]; omega
      · intro i hi
        have hs := hmin (align x a i)
        rcases (three_cases x y z hxy hxz hyz i).resolve_left hi with rfl | rfl <;>
          constructor <;> omega
  have hFitX : X ≤ A := by omega
  have hFitY : Y ≤ A := hY.trans hFitX
  have hFitZ : Z ≤ B := by omega
  have hOpts := alignment_cases x y a b m hxy hab ham hbm
  have xy_room (hh : align x a y = m) (hy : Y ≤ M) : Embeds D G := by
    apply direct x
    intro i
    rcases three_cases x y z hxy hxz hyz i with rfl | rfl | rfl
    · rwa [align_self]
    · rwa [hh]
    · exact hFitZ.trans (hmin _)
  have yx_room (hy : X ≤ #(cell g (align y a x))) : Embeds D G := by
    apply direct y
    intro i
    rcases three_cases x y z hxy hxz hyz i with rfl | rfl | rfl
    · exact hy
    · rwa [align_self]
    · exact hFitZ.trans (hmin _)
  by_cases hmFit : X ≤ M
  · rcases hOpts with ⟨_, h⟩ | ⟨h, _⟩
    · exact xy_room h (hY.trans hmFit)
    · apply yx_room; rwa [h]
  by_cases hleaf : Y - B ≤ #(leaves_at T c y)
  · apply move_leaf x y (Y - B) hleaf
    · have := hmin (align x a y); omega
    · intro i hi
      have hminI := hmin (align x a i)
      rcases three_cases x y z hxy hxz hyz i with rfl | rfl | rfl
      · rw [align_self]
        constructor <;> omega
      · exact (hi rfl).elim
      · constructor <;> omega
  let S := #(cell g (align y a x))
  by_cases hXroom : X ≤ S
  · exact yx_room hXroom
  have hXS : B ≤ S := hmin _
  have hPureX := pure_bound hT h2W c hcol x y z hxy hxz hyz
  by_cases hSpace : 2 * (Y + (X - S)) - 2 ≤ A
  · apply move_pure x y z hxy hxz hyz (X - S)
    · omega
    · omega
    · omega
    · omega
    · exact hSpace
    · exact hFitZ
  obtain ⟨hXB, hYM⟩ : align y a x = b ∧ align x a y = m := by
    rcases hOpts with h | ⟨h, _⟩
    · exact h
    · have hSM : S = M := congrArg (fun i => #(cell g i)) h
      omega
  have hSB : S = B := congrArg (fun i => #(cell g i)) hXB
  have hmGap : B + 2 * Z < M := by omega
  by_cases hYMfit : Y ≤ M
  · exact xy_room hYM hYMfit
  have hLeafX : #(leaves_at T c x) ≤ k := by
    rw [← hk]
    exact card_le_card (fun _ hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2⟩)
  have hPureY := pure_bound hT h2W c hcol y x z hxy.symm hyz hxz
  apply move_pure y x z hxy.symm hyz hxz (Y - M)
  · omega
  · rw [hYM]; omega
  · omega
  · omega
  · omega
  · exact hFitZ

private lemma sort_colors (f : Fin 3 → ℕ) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ f z ≤ f y ∧ f y ≤ f x := by
  obtain ⟨x, _, hx⟩ := exists_max_image (univ : Finset (Fin 3)) f univ_nonempty
  obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card (by decide : 1 < Fintype.card (Fin 3)) x
  obtain ⟨y, hy, hymax⟩ := exists_max_image (univ.erase x) f ⟨v, mem_erase.mpr ⟨hv, mem_univ v⟩⟩
  have hxy := (mem_erase.mp hy).1.symm
  obtain ⟨z, hxz, hyz⟩ := third_index x y hxy
  exact ⟨x, y, z, hxy, hxz, hyz, hymax z (mem_erase.mpr ⟨hxz.symm, mem_univ z⟩), hx y (mem_univ y)⟩

/-- Given smaller-order Sumner, a dense-leaved oriented tree embeds in every tournament
of the conjectured order with a nonempty cyclic three-part partition. -/
theorem embeds_of_cyclic_parts {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hDens : n + 4 ≤ 3 * #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1})
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (g : V → Fin 3) (hg : ∀ u v, g v = g u + 1 → G.Adj u v)
    (hpos : ∀ i, (univ.filter (fun v => g v = i)).Nonempty) : Embeds D G := by
  classical
  obtain ⟨a, m, b, ham, hab, hmb, hBM, hMA⟩ := sort_colors (fun i => #(cell g i))
  have hsum := sum_class_cards (univ : Finset V) g a b m hab ham hmb.symm
  change #(cell g a) + #(cell g b) + #(cell g m) = (univ : Finset V).card at hsum
  rw [card_univ, hV] at hsum
  have hbpos : 0 < #(cell g b) := card_pos.mpr (hpos b)
  by_cases hsmall : #(cell g b) ≤ #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
  · refine SumnerCyclicLeaves.embeds_of_smallest_block_leaves ih hW hD hV hG g hg b ?_
      hbpos ?_ hsmall
    · intro i
      rcases three_cases a b m hab ham hmb.symm i with rfl | rfl | rfl
      · exact hBM.trans hMA
      · exact le_rfl
      · exact hBM
    · change 2 ≤ n - #(cell g b)
      omega
  obtain ⟨T, hT, hO⟩ := hD
  obtain ⟨c, hc⟩ := SumnerCyclicTreeColor.exists_color hT hO
  obtain ⟨x, y, z, hxy, hxz, hyz, hZ, hY⟩ := sort_colors (fun i => #(cell c i))
  let k := #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
  have hdeg (w : W) : #{z | D.Adj w z ∨ D.Adj z w} = T.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h => h.elim (hO.1 w z) (fun h' => (hO.1 z w h').symm), ?_⟩
    intro h
    by_cases hw : D.Adj w z
    · exact Or.inl hw
    · exact Or.inr (Classical.byContradiction fun hz => hw ((hO.2 w z h).mpr hz))
  have hk : (univ.filter (fun w : W => T.degree w = 1)).card = k := by
    simp only [k, hdeg]
  exact embed_dense_large_min ih hT hO hG hW hn hV c hc g hg x y z a b m hxy hxz hyz
    hab ham hmb.symm hY hZ hBM hMA k hk hDens (lt_of_not_ge hsmall)

end SumnerCyclicDensity

open Finset Digraph SumnerUniversalTournamentConjecture

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R2.H1 := by
  intro n hn ih W V _ _ _ _ D _ G _ hW hD hV hG k hk ⟨g, hsurj, hcross⟩
  refine SumnerCyclicDensity.embeds_of_cyclic_parts (by omega) ?_ hW hD hk hV hG g hcross ?_
  · intro m hm hmn U _ _ T _ hU hT X _ _ H _ hX hH
    exact ih m hm hmn T H hU hT hX hH
  · intro i
    obtain ⟨v, hv⟩ := hsurj i
    exact ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
