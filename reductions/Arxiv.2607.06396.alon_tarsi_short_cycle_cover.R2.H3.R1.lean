import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2

/-!
# Splicing local path covers across a three-edge cut

Each crossing path enters its own bank on its first edge. Matched paths have
disjoint support tails and close to simple cycles of exactly the combined length.
If one bank has no internal edges, bridgelessness forces all three cut edges
to meet a single degree-three vertex. Its contribution is one edge per pair.
-/
-- Credit: @gearashi

open SimpleGraph Finset Arxiv.«2607.06396»
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R1

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

/-- Two bank plans with matching terminals give a cover by gluing paths in pairs.
For each pair at least one path must have length two or more. -/
theorem splice {S : Finset V} {k : ℕ} {a b : Fin k → V} {long : Finset (Fin k)}
    {X Y : Finset (Sym2 V)} {x y : ℕ}
    :
    let Half (S : Finset V) {k : ℕ} (a b : Fin k → V) (long : Finset (Fin k))
        (required : Finset (Sym2 V)) (budget : ℕ) : Prop :=
      ∃ (p : ∀ i, G.Walk (a i) (b i)) (C : Multiset (Cycle G)),
        (∀ i, (p i).IsPath) ∧ (∀ i, a i ∉ S) ∧
        (∀ i, ∀ v ∈ (p i).support.tail, v ∈ S) ∧
        (∀ c ∈ C, ∀ v ∈ c.walk.support, v ∈ S) ∧
        (∀ i ∈ long, 1 < (p i).length) ∧
        (∀ e ∈ required, (∃ c ∈ C, e ∈ c.edges) ∨ ∃ i, e ∈ (p i).edges) ∧
        totalLength C + ∑ i, (p i).length ≤ budget
    Half S a b long X x → Half Sᶜ b a longᶜ Y y → G.edgeFinset ⊆ X ∪ Y →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ totalLength C ≤ x + y := by
  classical
  intro Half hX hY hXY
  rcases hX with ⟨p,C,hp,_,hpS,_,hpl,hpE,hpL⟩
  rcases hY with ⟨q,D,hq,_,hqS,_,hql,hqE,hqL⟩
  let z (i : Fin k) : Cycle G :=
    ⟨a i, (p i).append (q i), (hp i).isCycle_append (hq i)
      (List.disjoint_left.mpr fun v hv hv' => (mem_compl.mp (hqS i v hv')) (hpS i v hv))
      (by by_cases hi : i ∈ long
          · exact Or.inl (hpl i hi)
          · exact Or.inr (hql i (mem_compl.mpr hi)))⟩
  let Z := (univ : Finset (Fin k)).val.map z
  have hz (i : Fin k) : z i ∈ Z :=
    Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
  refine ⟨C + D + Z, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp (hXY he) with h | h
    · rcases hpE e h with ⟨c,hc,hec⟩ | ⟨i,hei⟩
      · exact ⟨c, by simp [hc], hec⟩
      · exact ⟨z i, by simp [hz i], by simp [z, Cycle.edges, Walk.edges_append, hei]⟩
    · rcases hqE e h with ⟨c,hc,hec⟩ | ⟨i,hei⟩
      · exact ⟨c, by simp [hc], hec⟩
      · exact ⟨z i, by simp [hz i], by simp [z, Cycle.edges, Walk.edges_append, hei]⟩
  · have hlen : totalLength Z = (∑ i, (p i).length) + ∑ i, (q i).length := by
      change ((univ.val.map z).map SimpleGraph.Cycle.length).sum = _
      rw [Multiset.map_map, ← Finset.sum_eq_multiset_sum]
      simp [z, SimpleGraph.Cycle.length, Finset.sum_add_distrib]
    rw [totalLength_add, totalLength_add, hlen]
    omega

theorem cut_compl (S : Finset V) :
    let cut (S : Finset V) := G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u,v)
    cut Sᶜ = cut S := by
  classical
  intro cut
  ext e
  simp only [cut, mem_filter, mem_compl, not_not]
  constructor
  · rintro ⟨he,u,hu,v,hv,rfl⟩
    exact ⟨he,v,hv,u,hu,Sym2.eq_swap⟩
  · rintro ⟨he,u,hu,v,hv,rfl⟩
    exact ⟨he,v,hv,u,hu,Sym2.eq_swap⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- When a bank has no internal edges its entire half-plan consists of one-edge
paths. The other bank must supply the long paths and all remaining edges. -/
theorem single_edges {S : Finset V} {k : ℕ} {a b : Fin k → V}
    (ha : ∀ i, a i ∉ S) (hb : ∀ i, b i ∈ S) (hab : ∀ i, G.Adj (a i) (b i)) :
    let Half (S : Finset V) {k : ℕ} (a b : Fin k → V) (long : Finset (Fin k))
        (required : Finset (Sym2 V)) (budget : ℕ) : Prop :=
      ∃ (p : ∀ i, G.Walk (a i) (b i)) (C : Multiset (Cycle G)),
        (∀ i, (p i).IsPath) ∧ (∀ i, a i ∉ S) ∧
        (∀ i, ∀ v ∈ (p i).support.tail, v ∈ S) ∧
        (∀ c ∈ C, ∀ v ∈ c.walk.support, v ∈ S) ∧
        (∀ i ∈ long, 1 < (p i).length) ∧
        (∀ e ∈ required, (∃ c ∈ C, e ∈ c.edges) ∨ ∃ i, e ∈ (p i).edges) ∧
        totalLength C + ∑ i, (p i).length ≤ budget
    Half S a b ∅ (univ.image fun i => s(a i,b i)) k := by
  classical
  intro Half
  let p (i : Fin k) : G.Walk (a i) (b i) := .cons (hab i) .nil
  refine ⟨p,0,?_,ha,?_,by simp,by simp,?_,?_⟩
  · intro i
    simp [p, (hab i).ne]
  · intro i v hv
    obtain rfl : v = b i := by simpa [p] using hv
    exact hb i
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    right
    exact ⟨i, by simp [p]⟩
  · simp [p]

omit [DecidableEq V] in
theorem two_le_at_edge (hG : G.IsBridgeless) {u v : V} (h : G.Adj u v) : 2 ≤ G.degree u := by
  classical
  have hu : 0 < G.degree u := by
    rw [← card_neighborFinset_eq_degree, card_pos]
    exact ⟨v, (mem_neighborFinset _ _ _).mpr h⟩
  by_contra! hl
  have hd : G.degree u = 1 := by omega
  obtain ⟨z,hz,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
  apply hG s(u,v) h
  apply isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  cases p with
  | nil => exact (h.ne rfl).elim
  | cons hw tail =>
    have he := (uniq _ hw).trans (uniq _ h).symm
    subst_vars
    simp

/-- If an edgeless bank meets a three-edge cut, all three cut edges have the
same endpoint there. A second active vertex would need two more cut edges. -/
theorem degree_three_of_empty_bank (hG : G.IsBridgeless) (S : Finset V)
    (hc : (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u,v)).card = 3)
    (hn : ¬ ∃ u ∈ S, ∃ v ∈ S, G.Adj u v) :
    ∃ u ∈ S, G.degree u = 3 := by
  classical
  let X := G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u,v)
  change X.card = 3 at hc
  have sub {i : V} (hi : i ∈ S) : G.incidenceFinset i ⊆ X := by
    intro e he
    have he' := (G.mem_incidenceFinset i e).mp he
    have hm : i ∈ e := he'.2
    obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp hm
    have hij : G.Adj i j := (G.mem_incidenceSet i j).mp he'
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr hij,i,hi,j,fun hj => hn ⟨i,hi,j,hj,hij⟩,rfl⟩
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨he',u,hu,v,hv,rfl⟩ := mem_filter.mp he
  have huv : G.Adj u v := mem_edgeFinset.mp he'
  have hu2 := two_le_at_edge G hG huv
  refine ⟨u,hu,?_⟩
  have all : X ⊆ G.incidenceFinset u := by
    intro f hf
    obtain ⟨hf',w,hw,z,hz,rfl⟩ := mem_filter.mp hf
    have hwz : G.Adj w z := mem_edgeFinset.mp hf'
    by_cases huw : u = w
    · subst w
      exact (G.mem_incidenceFinset u _).mpr ((G.mem_incidenceSet u z).mpr hwz)
    have hw2 := two_le_at_edge G hG hwz
    have hd : Disjoint (G.incidenceFinset u) (G.incidenceFinset w) := by
      apply Finset.disjoint_left.mpr
      intro e heu hew
      exact hn ⟨u,hu,w,hw,G.adj_of_mem_incidenceSet huw ((G.mem_incidenceFinset u e).mp heu)
        ((G.mem_incidenceFinset w e).mp hew)⟩
    have hc' := card_le_card (Finset.union_subset (sub hu) (sub hw))
    rw [Finset.card_union_of_disjoint hd, card_incidenceFinset_eq_degree,
      card_incidenceFinset_eq_degree, hc] at hc'
    omega
  have eqset := Finset.Subset.antisymm (sub hu) all
  rw [← card_incidenceFinset_eq_degree, eqset, hc]

/-- For a cut with edges inside both banks, find matching terminal lists and
a budget for each bank's independent path-cover problem. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  let Half (S : Finset V) {k : ℕ} (a b : Fin k → V) (long : Finset (Fin k))
      (required : Finset (Sym2 V)) (budget : ℕ) : Prop :=
    ∃ (p : ∀ i, G.Walk (a i) (b i)) (C : Multiset (Cycle G)),
      (∀ i, (p i).IsPath) ∧ (∀ i, a i ∉ S) ∧
      (∀ i, ∀ v ∈ (p i).support.tail, v ∈ S) ∧
      (∀ c ∈ C, ∀ v ∈ c.walk.support, v ∈ S) ∧
      (∀ i ∈ long, 1 < (p i).length) ∧
      (∀ e ∈ required, (∃ c ∈ C, e ∈ c.edges) ∨ ∃ i, e ∈ (p i).edges) ∧
      totalLength C + ∑ i, (p i).length ≤ budget
  (G.IsBridgeless ∧
  (¬ ∃ A B : SimpleGraph V,
    A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
    A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
    Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) ∧
  2 * #G.edgeFinset < 5 * ((univ.filter fun v => G.degree v ≠ 0).card - 1)) →
  ∀ S : Finset V,
    (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u,v)).card = 3 →
    (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) → (∃ u ∈ Sᶜ, ∃ v ∈ Sᶜ, G.Adj u v) →
    ∃ (k : ℕ) (a b : Fin k → V) (long : Finset (Fin k))
      (X Y : Finset (Sym2 V)) (x y : ℕ),
      G.edgeFinset ⊆ X ∪ Y ∧ Half S a b long X x ∧ Half Sᶜ b a longᶜ Y y ∧
      5 * (x+y) ≤ 7 * #G.edgeFinset

/-- At a degree-three vertex, removing the last edge of each crossing cycle
leaves paths whose tails avoid that vertex. Find paths of length at least two
together with cycles in the punctured graph, reserving one edge per path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  (G.IsBridgeless ∧
  (¬ ∃ A B : SimpleGraph V,
    A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
    A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
    Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) ∧
  2 * #G.edgeFinset < 5 * ((univ.filter fun v => G.degree v ≠ 0).card - 1)) →
  ∀ v : V, G.degree v = 3 →
    ∃ (k : ℕ) (a : Fin k → V) (p : ∀ i, G.Walk v (a i)) (D : Multiset (Cycle G)),
      (∀ i, G.Adj (a i) v) ∧ (∀ i, (p i).IsPath) ∧
      (∀ i, v ∉ (p i).support.tail) ∧ (∀ c ∈ D, v ∉ c.walk.support) ∧
      (∀ i, 1 < (p i).length) ∧
      (∀ e ∈ G.edgeFinset, (∃ c ∈ D, e ∈ c.edges) ∨
        ∃ i, e ∈ (p i).edges ∨ e = s(a i,v)) ∧
      5 * (k + (totalLength D + ∑ i, (p i).length)) ≤ 7 * #G.edgeFinset

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2.H3 := by
  classical
  intro h₁ h₂ V _ _ G _ hb hd hcut hs
  let cut (S : Finset V) := G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u,v)
  let hasInside (S : Finset V) : Prop := ∃ u ∈ S, ∃ v ∈ S, G.Adj u v
  have hG : G.IsBridgeless ∧
  (¬ ∃ A B : SimpleGraph V,
    A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
    A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
    Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) ∧
  2 * #G.edgeFinset < 5 * ((univ.filter fun v => G.degree v ≠ 0).card - 1) := ⟨hb,hd,hs⟩
  obtain ⟨S,hS⟩ := hcut
  change (cut S).card = 3 at hS
  have star (T : Finset V) (hT : (cut T).card = 3) (hi : ¬ hasInside T) :
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * #G.edgeFinset := by
    obtain ⟨v,_,hv⟩ := degree_three_of_empty_bank G hb T hT hi
    obtain ⟨k,a,p,D,hadj,hp,hpt,hD,hpL,hcov,hcost⟩ := h₂ V G hG v hv
    let T₀ : Finset V := {v}
    let endAt : Fin k → V := fun _ => v
    have hL := single_edges G (S := T₀) (a := a) (b := endAt)
      (fun i => by simpa [T₀] using (hadj i).ne) (fun _ => by simp [T₀,endAt]) hadj
    let X := univ.image fun i => s(a i,v)
    obtain ⟨C,hC,hL'⟩ := splice G hL (Y := G.edgeFinset \ X)
      (y := totalLength D + ∑ i, (p i).length) (by
        refine ⟨p,D,hp,?_,?_,?_,fun i _ => hpL i,?_,le_rfl⟩
        · simp [endAt,T₀]
        · intro i u hu
          simp only [T₀, mem_compl, mem_singleton]
          intro h
          subst u
          exact hpt i hu
        · intro c hc u hu
          simp only [T₀, mem_compl, mem_singleton]
          intro h
          subst u
          exact hD c hc hu
        · intro e he
          obtain ⟨he,hx⟩ := mem_sdiff.mp he
          rcases hcov e he with h | ⟨i,hi | hi⟩
          · exact Or.inl h
          · exact Or.inr ⟨i,hi⟩
          · exact (hx (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)).elim)
      (by intro e he; simp [X,endAt,he])
    exact ⟨C,hC,by omega⟩
  by_cases hL : hasInside S
  · by_cases hR : hasInside Sᶜ
    · obtain ⟨k,a,b,long,X,Y,x,y,hcover,hA,hB,hcost⟩ := h₁ V G hG S hS hL hR
      obtain ⟨C,hC,hL'⟩ := splice G hA hB hcover
      exact ⟨C,hC,by omega⟩
    · exact star Sᶜ (by rw [show cut Sᶜ = cut S from cut_compl G S]; exact hS) hR
  · exact star S hS hL

end
end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H3_R1

