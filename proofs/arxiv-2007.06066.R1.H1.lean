import OMAReductions.R_arxiv_2007_06066_R1

/-!
The reducible-vertex argument is from @7fff-zip's parent reduction. The Lean
proof restores its edges individually. For each restored edge, the chosen
color has capacity at both endpoints and leaves one endpoint isolated before
the addition, which excludes a new cycle.
-/

namespace LinearArboricityExtension

open SimpleGraph OMA.S_arxiv_2007_06066
open OMA.R_arxiv_2007_06066_R1 (degree_eq_ncard deleteEdges_incidenceSet_adj)

private theorem coloredAdj {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    (i : Fin 2) (a b : Fin n) :
    (colorClass G c i).Adj a b ↔ G.Adj a b ∧ c s(a,b) = i := by
  simp only [colorClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
  exact ⟨And.left, fun h => ⟨h, h.1.ne⟩⟩

private theorem addColoredEdge {n : ℕ} (H : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Fin 2) (a b : Fin n) (j i : Fin 2)
    (hab : a ≠ b) (hnew : ¬ H.Adj a b) :
    colorClass (H ⊔ edge a b) (Function.update c s(a,b) j) i =
      if i = j then colorClass H c i ⊔ edge a b else colorClass H c i := by
  classical
  ext x y
  by_cases hpair : s(x,y) = s(a,b)
  · have hold : ¬ H.Adj x y := by
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnew
      · exact fun h => hnew h.symm
    have he : (edge a b).Adj x y := by
      refine (edge_adj a b x y).mpr ⟨Sym2.eq_iff.mp hpair, ?_⟩
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    by_cases hij : i = j
    · simp [hij, coloredAdj, SimpleGraph.sup_adj, hpair, hold, he]
    · simp [hij, Ne.symm hij, coloredAdj, SimpleGraph.sup_adj, hpair, hold, he]
  · have he : ¬ (edge a b).Adj x y := fun h =>
      hpair (Sym2.eq_iff.mpr ((edge_adj a b x y).mp h).1)
    by_cases hij : i = j <;>
      simp [hij, coloredAdj, SimpleGraph.sup_adj, hpair, he, Function.update_of_ne]

private theorem edgeNoNeighbors {n : ℕ} (a b x : Fin n) (ha : x ≠ a) (hb : x ≠ b) :
    (edge a b).neighborSet x = ∅ := by
  ext y
  change (edge a b).Adj x y ↔ y ∈ (∅ : Set (Fin n))
  simp [edge_adj, ha, hb]

private theorem edgeDegree {n : ℕ} (a b x : Fin n) :
    ((edge a b).neighborSet x).ncard ≤ 1 := by
  classical
  have hs : (edge a b).neighborSet x ⊆ ({if x = a then b else a} : Set (Fin n)) := by
    intro y hy
    change (edge a b).Adj x y at hy
    rcases ((edge_adj a b x y).mp hy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · simp [hy.ne]
  exact (Set.ncard_le_ncard hs).trans_eq (Set.ncard_singleton _)

private theorem restoreEdge {n : ℕ} (H : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    (hcolor : IsLinearColoring H c) (a b : Fin n) (j : Fin 2) (hab : a ≠ b)
    (hnew : ¬ H.Adj a b)
    (ha : ((colorClass H c j).neighborSet a).ncard < 2)
    (hb : ((colorClass H c j).neighborSet b).ncard < 2)
    (hisolated : (colorClass H c j).neighborSet a = ∅ ∨
      (colorClass H c j).neighborSet b = ∅) :
    IsLinearColoring (H ⊔ edge a b) (Function.update c s(a,b) j) := by
  intro i
  rw [addColoredEdge H c a b j i hab hnew]
  by_cases h : i = j
  · subst i
    rw [if_pos rfl]
    have hNr : ¬ (colorClass H c j).Reachable a b := hisolated.elim
      (not_reachable_of_neighborSet_left_eq_empty hab)
      (not_reachable_of_neighborSet_right_eq_empty hab)
    refine ⟨(hcolor j).1.sup_edge_of_not_reachable hNr, fun x => ?_⟩
    rw [neighborSet_sup]
    by_cases hx : x = a ∨ x = b
    · have h1 : ((colorClass H c j).neighborSet x).ncard < 2 := by
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      have hu := Set.ncard_union_le ((colorClass H c j).neighborSet x) ((edge a b).neighborSet x)
      have he := edgeDegree a b x
      omega
    · rw [edgeNoNeighbors a b x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)), Set.union_empty]
      exact (hcolor j).2 x
  · rw [if_neg h]
    exact hcolor i

private theorem onlyTwoColors (i j p : Fin 2) (h : i ≠ j) : p = i ∨ p = j := by
  fin_cases i <;> fin_cases j <;> fin_cases p <;> simp_all

private theorem colorDegrees {n : ℕ} (H : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    (u : Fin n) (i j : Fin 2) (hij : i ≠ j) :
    ((colorClass H c i).neighborSet u).ncard + ((colorClass H c j).neighborSet u).ncard =
      (H.neighborSet u).ncard := by
  let A := (colorClass H c i).neighborSet u
  let B := (colorClass H c j).neighborSet u
  have hu : A ∪ B = H.neighborSet u := by
    ext z
    change (colorClass H c i).Adj u z ∨ (colorClass H c j).Adj u z ↔ H.Adj u z
    rw [coloredAdj, coloredAdj, ← and_or_left]
    exact ⟨And.left, fun hz => ⟨hz, onlyTwoColors i j _ hij⟩⟩
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z ha hb
    have h1 := (coloredAdj H c i u z).mp ha
    have h2 := (coloredAdj H c j u z).mp hb
    exact hij (h1.2.symm.trans h2.2)
  exact (Set.ncard_union_eq hd).symm.trans (congrArg Set.ncard hu)

private theorem freeColor {n : ℕ} (H : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    (u : Fin n) (hu : (H.neighborSet u).ncard ≤ 3) :
    ∃ i : Fin 2, ((colorClass H c i).neighborSet u).ncard < 2 := by
  have hs := colorDegrees H c u 0 1 (by decide)
  by_cases h : ((colorClass H c 0).neighborSet u).ncard < 2
  · exact ⟨0,h⟩
  · exact ⟨1,by omega⟩

private theorem deletedDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v w : Fin n) (hw : G.Adj v w) :
    ((G.deleteEdges (G.incidenceSet v)).neighborSet w).ncard + 1 = G.degree w := by
  have he : (G.deleteEdges (G.incidenceSet v)).neighborSet w = G.neighborSet w \ {v} := by
    ext x
    change (G.deleteEdges (G.incidenceSet v)).Adj w x ↔ G.Adj w x ∧ x ≠ v
    rw [deleteEdges_incidenceSet_adj]
    simp [hw.ne.symm]
  rw [he, degree_eq_ncard]
  exact Set.ncard_sdiff_singleton_add_one (show v ∈ G.neighborSet w from hw.symm)

private theorem restoredGraph {n : ℕ} (G H : SimpleGraph (Fin n)) (v : Fin n)
    (hle : G.deleteEdges (G.incidenceSet v) ≤ H) (hsub : H ≤ G)
    (hstar : ∀ x, G.Adj v x → H.Adj v x) : H = G := by
  refine le_antisymm hsub ?_
  intro x y hxy
  by_cases hx : x = v
  · subst x
    exact hstar y hxy
  by_cases hy : y = v
  · subst y
    exact (hstar x hxy.symm).symm
  exact hle ((deleteEdges_incidenceSet_adj G v x y).mpr ⟨hxy,hx,hy⟩)

private theorem edgeHere {n : ℕ} {a b : Fin n} (hab : a ≠ b) : (edge a b).Adj a b :=
  (edge_adj a b a b).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩

private theorem extend : OMA.R_arxiv_2007_06066_R1.H1 := by
  classical
  intro n G dec v c hmax hcase hcolor
  let H := G.deleteEdges (G.incidenceSet v)
  have hsub : H ≤ G := G.deleteEdges_le _
  have hvacant (x : Fin n) : ¬ H.Adj v x := fun hx =>
    ((deleteEdges_incidenceSet_adj G v v x).mp hx).2.1 rfl
  have hiso (i : Fin 2) : (colorClass H c i).neighborSet v = ∅ := by
    ext x
    change (colorClass H c i).Adj v x ↔ x ∈ (∅ : Set (Fin n))
    simp [coloredAdj, hvacant]
  have first (z : Fin n) (hz : G.Adj v z) :
      ∃ k, IsLinearColoring (H ⊔ edge v z) (Function.update c s(v,z) k) := by
    have hde : (H.neighborSet z).ncard + 1 = G.degree z := deletedDegree G v z hz
    have hdeg := (G.degree_le_maxDegree z).trans hmax
    obtain ⟨k,hk⟩ := freeColor H c z (by omega)
    exact ⟨k,restoreEdge H c hcolor v z k hz.ne (hvacant z)
      (by simp [hiso]) hk (Or.inl (hiso k))⟩
  have hcard := G.card_neighborFinset_eq_degree v
  rcases hcase with hle | ⟨hsize,w,hw,hsmall⟩
  · by_cases hv : G.degree v = 0
    · have he : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (hcard.trans hv)
      have hG : H = G := restoredGraph G H v le_rfl hsub fun z hz => by
        have hm := (G.mem_neighborFinset v z).2 hz
        simp [he] at hm
      exact ⟨c,hG ▸ hcolor⟩
    · obtain ⟨z,he⟩ := Finset.card_eq_one.mp (show (G.neighborFinset v).card = 1 by omega)
      have hz : G.Adj v z := (G.mem_neighborFinset v z).1 (by simp [he])
      obtain ⟨k,hk⟩ := first z hz
      have hG : H ⊔ edge v z = G :=
        restoredGraph G _ v le_sup_left (sup_le hsub ((edge_le_iff (G := G)).mpr (Or.inr hz))) fun x hx => by
          have hm := (G.mem_neighborFinset v x).2 hx
          rw [he] at hm
          have hxz := Finset.mem_singleton.mp hm
          subst x
          exact (sup_adj H (edge v z) v z).mpr (Or.inr (edgeHere hz.ne))
      exact ⟨_,hG ▸ hk⟩
  · have hwm := (G.mem_neighborFinset v w).2 hw
    have hce := Finset.card_erase_of_mem hwm
    obtain ⟨z,hzset⟩ := Finset.card_eq_one.mp
      (show ((G.neighborFinset v).erase w).card = 1 by omega)
    have hzmem : z ∈ (G.neighborFinset v).erase w := by simp [hzset]
    obtain ⟨hzw,hm⟩ := Finset.mem_erase.mp hzmem
    have hz := (G.mem_neighborFinset v z).1 hm
    have hpair : G.neighborFinset v = {w,z} := by
      rw [← hzset, Finset.insert_erase hwm]
    obtain ⟨k,hk⟩ := first z hz
    let H' := H ⊔ edge v z
    let c' := Function.update c s(v,z) k
    have hclass (i : Fin 2) : colorClass H' c' i =
        if i = k then colorClass H c i ⊔ edge v z else colorClass H c i :=
      addColoredEdge H c v z k i hz.ne (hvacant z)
    have unchanged (i : Fin 2) : (colorClass H' c' i).neighborSet w =
        (colorClass H c i).neighborSet w := by
      rw [hclass]
      split
      · rw [neighborSet_sup, edgeNoNeighbors v z w hw.ne.symm hzw.symm, Set.union_empty]
      · rfl
    have hnew : ¬ H'.Adj v w := by
      intro h
      rcases (sup_adj H (edge v z) v w).mp h with hold | hnew
      · exact hvacant w hold
      · rcases ((edge_adj v z v w).mp hnew).1 with ⟨_,he⟩ | ⟨he,_⟩
        · exact hzw.symm he
        · exact hz.ne he
    obtain ⟨j,hjk⟩ := exists_ne k
    have hsecond : ∃ i, IsLinearColoring (H' ⊔ edge v w) (Function.update c' s(v,w) i) := by
      by_cases hj : ((colorClass H c j).neighborSet w).ncard < 2
      · have he : (colorClass H' c' j).neighborSet v = ∅ := by
          rw [hclass, if_neg hjk, hiso]
        exact ⟨j, restoreEdge H' c' hk v w j hw.ne hnew
          (by simp [he]) (by rwa [unchanged]) (Or.inl he)⟩
      · have hs := colorDegrees H c w j k hjk
        have hd : (H.neighborSet w).ncard + 1 = G.degree w := deletedDegree G v w hw
        have ho : ((colorClass H c k).neighborSet w).ncard = 0 := by omega
        have he : (colorClass H' c' k).neighborSet w = ∅ := by
          rw [unchanged]
          exact (Set.ncard_eq_zero (s := (colorClass H c k).neighborSet w)).mp ho
        have hv : ((colorClass H' c' k).neighborSet v).ncard < 2 := by
          rw [hclass, if_pos rfl, neighborSet_sup, hiso, Set.empty_union]
          exact (edgeDegree v z v).trans_lt (by decide)
        exact ⟨k, restoreEdge H' c' hk v w k hw.ne hnew hv
          (by simp [he]) (Or.inr he)⟩
    obtain ⟨i,hi⟩ := hsecond
    have h₁ : H ≤ H' := le_sup_left
    have h₂ : H' ≤ G := sup_le hsub ((edge_le_iff (G := G)).mpr (Or.inr hz))
    have hG : H' ⊔ edge v w = G := restoredGraph G _ v (h₁.trans le_sup_left)
        (sup_le h₂ ((edge_le_iff (G := G)).mpr (Or.inr hw))) fun x hx => by
      have hmem := (G.mem_neighborFinset v x).2 hx
      rw [hpair] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hxw | hxz
      · subst x
        exact (sup_adj H' (edge v w) v w).mpr (Or.inr (edgeHere hw.ne))
      · subst x
        have hzz : H'.Adj v z := (sup_adj H (edge v z) v z).mpr (Or.inr (edgeHere hz.ne))
        exact (sup_adj H' (edge v w) v z).mpr (Or.inl hzz)
    exact ⟨_,hG ▸ hi⟩

end LinearArboricityExtension

theorem OMA.solution : OMA.R_arxiv_2007_06066_R1.H1 := by
  exact LinearArboricityExtension.extend
