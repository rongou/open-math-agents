import OMAStatements.S_opg_list_colorings_of_edge_critical_graphs

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R2
open OMA.S_opg_list_colorings_of_edge_critical_graphs SimpleGraph Finset
open scoped Classical

/-!
# An obstruction from the edges with exceptional lists

Credit: @Deldor14. Source: Mohar's problem on list colorings of
edge-critical graphs, Open Problem Garden.

For every reference palette P of size k, consider the edges whose lists
differ from P. In a nonconstant counterexample, these edges admit a cut
in their conflict graph with at least k crossing pairs. In fact, a maximal
partial coloring outside P blocks every external choice on the other
side, whose total deficit must be at least k by cyclically relabeling
a deletion coloring. Thus the number t of exceptions satisfies t² ≥ 4k.
The argument uses only colorability after each single-edge deletion.
-/

section
variable {E : Type} [DecidableEq E]

private theorem maximize (T : Finset E) (R : E → E → Prop) [DecidableRel R]
    (sym : ∀ a b, R a b → R b a) (L : E → Finset ℕ) (P : Finset ℕ)
    (ht : ∀ e ∈ T, (L e \ P).Nonempty) (ne : T.Nonempty) :
    ∃ B : Finset E, B ⊆ T ∧ B.Nonempty ∧ ∃ c : E → ℕ,
      (∀ e ∈ B, c e ∈ L e \ P) ∧
      (∀ e ∈ B, ∀ f ∈ B, e ≠ f → R e f → c e ≠ c f) ∧
      ∀ e ∈ T \ B, L e \ P ⊆ (B.filter (R e)).image c := by
  let ok (B : Finset E) := ∃ c : E → ℕ, (∀ e ∈ B, c e ∈ L e \ P) ∧
    (∀ e ∈ B, ∀ f ∈ B, e ≠ f → R e f → c e ≠ c f)
  let family := T.powerset.filter ok
  have empty : ∅ ∈ family := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => 0,by simp,by simp⟩
  obtain ⟨B,hB,maxB⟩ := exists_max_image family Finset.card ⟨_,empty⟩
  obtain ⟨sub,good⟩ := mem_filter.mp hB
  have hb := mem_powerset.mp sub
  obtain ⟨c,hl,hc⟩ := good
  have blocked (e) (he : e ∈ T \ B) : L e \ P ⊆ (B.filter (R e)).image c := by
    intro x hx
    by_contra hn
    obtain ⟨het,heb⟩ := mem_sdiff.mp he
    have diff (f) (hf : f ∈ B) (h : R e f) : x ≠ c f :=
      fun q => hn (mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,h⟩,q.symm⟩)
    let d := Function.update c e x
    have eq (f) (hf : f ∈ B) : d f = c f :=
      Function.update_of_ne (show f ≠ e from fun h => heb (h ▸ hf)) _ _
    have dx : d e = x := Function.update_self _ _ _
    have more : insert e B ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨het,hb⟩),d,?_,?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl|hf
        · rwa [dx]
        · rw [eq f hf]; exact hl f hf
      · intro f hf g hg n h
        rcases mem_insert.mp hf with rfl|hfb <;> rcases mem_insert.mp hg with rfl|hgb
        · exact (n rfl).elim
        · rw [dx,eq _ hgb]; exact diff _ hgb h
        · rw [eq _ hfb,dx]; exact (diff _ hfb (sym _ _ h)).symm
        · rw [eq _ hfb,eq _ hgb]; exact hc _ hfb _ hgb n h
    have := maxB _ more
    rw [card_insert_of_notMem heb] at this
    omega
  refine ⟨B,hb,?_,c,hl,hc,blocked⟩
  obtain ⟨e,he⟩ := ne
  by_cases h : e ∈ B
  · exact ⟨e,h⟩
  obtain ⟨x,hx⟩ := ht e he
  obtain ⟨f,hf,_⟩ := mem_image.mp (blocked e (mem_sdiff.mpr ⟨he,h⟩) hx)
  exact ⟨f,(mem_filter.mp hf).1⟩

omit [DecidableEq E] in
private theorem relabel {k : ℕ} [NeZero k] (F : Finset E) (P : Finset ℕ)
    (hp : P.card = k) (L : E → Finset ℕ) (d : E → Fin k)
    (cost : (∑ e ∈ F, (P \ L e).card) < k) :
    ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, p i ∈ P) ∧
      ∀ e ∈ F, p (d e) ∈ L e := by
  let q : Fin k ≃ ↥P := (Fintype.equivFinOfCardEq (α := ↥P) (by simpa using hp)).symm
  let bad (e : E) := univ.filter (fun t : Fin k => (q (d e + t)).val ∉ L e)
  have size (e) : (bad e).card ≤ (P \ L e).card := by
    apply card_le_card_of_injOn (fun t => (q (d e + t)).val)
    · exact fun t ht => mem_sdiff.mpr ⟨(q _).property,(mem_filter.mp ht).2⟩
    · exact fun i _ j _ h => add_left_cancel (q.injective (Subtype.ext h))
  have small : (F.biUnion bad).card < k :=
    lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum (fun e _ => size e))) cost
  obtain ⟨t,ht⟩ : ∃ t : Fin k, t ∉ F.biUnion bad := by
    by_contra! h
    have := card_le_card (show univ ⊆ F.biUnion bad from fun i _ => h i)
    rw [card_univ,Fintype.card_fin] at this
    omega
  refine ⟨fun i => (q (i+t)).val, fun _ _ h => add_right_cancel (q.injective (Subtype.ext h)),
    fun i => (q _).property,?_⟩
  intro e he
  by_contra hn
  exact ht (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
end
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Sym2 V → Finset ℕ)

private theorem finish {k : ℕ} [NeZero k]
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) k)
    (P : Finset ℕ) (hp : P.card = k) (B : Finset (Sym2 V))
    (sub : B ⊆ G.edgeFinset) (ne : B.Nonempty)
    (c : Sym2 V → ℕ) (hl : ∀ e ∈ B, c e ∈ L e \ P)
    (hc : ∀ e ∈ B, ∀ f ∈ B, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f)
    (cost : (∑ e ∈ G.edgeFinset \ B, (P \ L e).card) < k) :
    ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧ ∀ e ∈ G.edgeSet, r e ∈ L e := by
  obtain ⟨e,he⟩ := ne
  obtain ⟨d,hd⟩ := del e (mem_edgeFinset.mp (sub he))
  obtain ⟨p,inj,hp',ok⟩ := relabel (G.edgeFinset \ B) P hp L d cost
  let r := fun f => if f ∈ B then c f else p (d f)
  refine ⟨r,?_,?_⟩
  · intro u v w uv uw vw
    have ne' : s(u,v) ≠ s(u,w) := by
      intro eq
      rcases Sym2.eq_iff.mp eq with a|a
      · exact vw a.2
      · exact uw.ne a.1
    have hdel (y) (uy : G.Adj u y) (hn : s(u,y) ∉ B) : (G.deleteEdges {e}).Adj u y :=
      deleteEdges_adj.mpr ⟨uy,fun h => hn ((Set.mem_singleton_iff.mp h).symm ▸ he)⟩
    unfold r
    split <;> split
    · next a b =>
      exact hc _ a _ b ne' ⟨u,Sym2.mem_iff.mpr (.inl rfl),Sym2.mem_iff.mpr (.inl rfl)⟩
    · next a _ =>
      exact fun q => (mem_sdiff.mp (hl _ a)).2 (q.symm ▸ hp' _)
    · next _ b =>
      exact fun q => (mem_sdiff.mp (hl _ b)).2 (q ▸ hp' _)
    · next a b =>
      exact fun q => hd u v w (hdel v uv a) (hdel w uw b) vw (inj q)
  · intro f hf
    unfold r
    split
    · next h => exact (mem_sdiff.mp (hl _ h)).1
    · next h => exact ok f (mem_sdiff.mpr ⟨mem_edgeFinset.mpr hf,h⟩)

/-- The cut bound holds for every reference palette, even when it is
not itself one of the lists. The matching of external colors is local. -/
theorem obstruction {k : ℕ}
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) k)
    (size : ∀ e ∈ G.edgeSet, (L e).card = k)
    (bad : ¬ ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧ ∀ e ∈ G.edgeSet, r e ∈ L e)
    (diff : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f)
    (P : Finset ℕ) (hp : P.card = k) :
    let T := G.edgeFinset.filter (fun e => L e ≠ P)
    4*k ≤ T.card^2 ∧
    ∃ B : Finset (Sym2 V), B ⊆ T ∧ B.Nonempty ∧
      k ≤ ∑ e ∈ T \ B, (L e \ P).card ∧
      (∀ e ∈ T \ B, (L e \ P).card ≤
        (B.filter (fun f => ∃ v, v ∈ e ∧ v ∈ f)).card) ∧
      k ≤ ∑ e ∈ T \ B, (B.filter (fun f => ∃ v, v ∈ e ∧ v ∈ f)).card := by
  intro T
  have ne : T.Nonempty := by
    by_contra hn
    have same (e) (he : e ∈ G.edgeSet) : L e = P := by
      by_contra q
      exact hn ⟨e,mem_filter.mpr ⟨mem_edgeFinset.mpr he,q⟩⟩
    exact diff (fun e he f hf => (same e he).trans (same f hf).symm)
  have st : T ⊆ G.edgeFinset := filter_subset _ _
  have ext (e) (he : e ∈ T) : (L e \ P).Nonempty := by
    by_contra hn
    have hs : L e ⊆ P := by
      intro i hi
      by_contra q
      exact hn ⟨i,mem_sdiff.mpr ⟨hi,q⟩⟩
    exact (mem_filter.mp he).2 (eq_of_subset_of_card_le hs
      (by rw [hp,size e (mem_edgeFinset.mp (st he))]))
  have kp : 0 < k := by
    obtain ⟨e,he⟩ := ne
    obtain ⟨i,hi⟩ := ext e he
    rw [← size e (mem_edgeFinset.mp (st he))]
    exact card_pos.mpr ⟨i,(mem_sdiff.mp hi).1⟩
  let : NeZero k := ⟨kp.ne'⟩
  let R (e f : Sym2 V) := ∃ v, v ∈ e ∧ v ∈ f
  have sym (e f) : R e f → R f e := by
    rintro ⟨v,a,b⟩; exact ⟨v,b,a⟩
  obtain ⟨B,hb,bn,c,cl,cc,bl⟩ := maximize T R sym L P ext ne
  have low : k ≤ ∑ e ∈ T \ B, (L e \ P).card := by
    by_contra! h
    apply bad
    refine finish G L del P hp B (hb.trans st) bn c cl cc ?_
    have eq : (∑ e ∈ G.edgeFinset \ B, (P \ L e).card) =
        ∑ e ∈ T \ B, (L e \ P).card := by
      calc
        _ = ∑ e ∈ G.edgeFinset \ B, (L e \ P).card := by
          apply sum_congr rfl
          intro e he
          exact card_sdiff_comm (hp.trans (size e (mem_edgeFinset.mp (mem_sdiff.mp he).1)).symm)
        _ = _ := by
          symm
          apply sum_subset
          · intro e he
            exact mem_sdiff.mpr ⟨st (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
          · intro e he hn
            have heq : L e = P := by
              by_contra hne
              exact hn (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp he).1,hne⟩,(mem_sdiff.mp he).2⟩)
            simp [heq]
    rwa [eq]
  have upper (e) (he : e ∈ T \ B) : (L e \ P).card ≤ (B.filter (R e)).card :=
    (card_le_card (bl e he)).trans card_image_le
  have cut := low.trans (sum_le_sum upper)
  refine ⟨?_,B,hb,bn,low,upper,cut⟩
  have z : k ≤ (T \ B).card * B.card := by
    simpa using cut.trans (sum_le_sum (fun e _ => card_filter_le B (R e)))
  have eq : (T \ B).card + B.card = T.card := by
    rw [card_sdiff_of_subset hb,Nat.sub_add_cancel (card_le_card hb)]
  rw [← eq]
  nlinarith [sq_nonneg ((T \ B).card - (B.card : ℤ))]

/-- A stronger exception bound when every exceptional list introduces
at most one new color relative to this particular reference list. -/
theorem oneChange {k : ℕ}
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) k)
    (size : ∀ e ∈ G.edgeSet, (L e).card = k)
    (bad : ¬ ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧ ∀ e ∈ G.edgeSet, r e ∈ L e)
    (diff : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f)
    (p : Sym2 V) (hp : p ∈ G.edgeSet)
    (h : ∀ e ∈ G.edgeSet, (L e \ L p).card ≤ 1) :
    k < (G.edgeFinset.filter (fun e => L e ≠ L p)).card := by
  let T := G.edgeFinset.filter (fun e => L e ≠ L p)
  obtain ⟨_,B,hb,bn,low,_⟩ := obstruction G L del size bad diff _ (size p hp)
  have le : k ≤ (T \ B).card := by
    have u (e) (he : e ∈ T \ B) := h e (mem_edgeFinset.mp (mem_filter.mp (mem_sdiff.mp he).1).1)
    simpa using low.trans (sum_le_sum u)
  have pos := card_pos.mpr bn
  have := card_le_card hb
  rw [card_sdiff_of_subset hb] at le
  omega
end

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Sym2 V → Finset ℕ)

/-- Every matching of exceptional edges can be precolored. Its size adds
to the lower bound on the number of exceptions for single replacements. -/
theorem matchBound {k : ℕ}
    (del : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) k)
    (size : ∀ e ∈ G.edgeSet, (L e).card = k)
    (bad : ¬ ∃ r : Sym2 V → ℕ, IsProperEdgeColoring G r ∧ ∀ e ∈ G.edgeSet, r e ∈ L e)
    (diff : ¬ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f)
    (p : Sym2 V) (hp : p ∈ G.edgeSet)
    (h : ∀ e ∈ G.edgeSet, (L e \ L p).card ≤ 1) :
    let T := G.edgeFinset.filter (fun e => L e ≠ L p)
    ∀ M : Finset (Sym2 V), M ⊆ T →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ ∃ v, v ∈ e ∧ v ∈ f) → k + M.card ≤ T.card := by
  intro T M sub dis
  have large : k < T.card := oneChange G L del size bad diff p hp h
  rcases M.eq_empty_or_nonempty with rfl|ne
  · simpa only [card_empty,add_zero] using large.le
  let st : M ⊆ G.edgeFinset := sub.trans (filter_subset _ _)
  have ext (e) (he : e ∈ M) : (L e \ L p).Nonempty := by
    by_contra hn
    have hs : L e ⊆ L p := by
      intro i hi
      by_contra q
      exact hn ⟨i,mem_sdiff.mpr ⟨hi,q⟩⟩
    exact (mem_filter.mp (sub he)).2 (eq_of_subset_of_card_le hs
      (by rw [size p hp,size e (mem_edgeFinset.mp (st he))]))
  let c := fun e => if he : e ∈ M then (ext e he).choose else 0
  have cl (e) (he : e ∈ M) : c e ∈ L e \ L p := by
    rw [show c e = _ from dif_pos he]
    exact (ext e he).choose_spec
  by_contra! lt
  have x := card_le_card sub
  let : NeZero k := ⟨by omega⟩
  apply bad
  refine finish G L del (L p) (size p hp) M st ne c cl
    (fun e he f hf ef r => (dis e he f hf ef r).elim) ?_
  have eq : (∑ e ∈ T \ M, (L p \ L e).card) =
      ∑ e ∈ G.edgeFinset \ M, (L p \ L e).card := by
    apply sum_subset
    · intro e he
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp he).1).1,(mem_sdiff.mp he).2⟩
    · intro e he hn
      have heq : L e = L p := by
        by_contra hne
        exact hn (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp he).1,hne⟩,(mem_sdiff.mp he).2⟩)
      simp [heq]
  rw [← eq]
  have low (e) (he : e ∈ T \ M) : (L p \ L e).card ≤ 1 := by
    have a := mem_edgeFinset.mp (mem_filter.mp (mem_sdiff.mp he).1).1
    rw [card_sdiff_comm ((size p hp).trans (size e a).symm)]
    exact h e a
  apply lt_of_le_of_lt (sum_le_sum low)
  simp [card_sdiff_of_subset sub]
  omega
end

/-- Some list is within one replacement of every list, but for any such
reference even deleting a matching leaves at least Δ exceptions. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
    (∃ p ∈ G.edgeSet, ∀ e ∈ G.edgeSet, (L e \ L p).card ≤ 1) →
    (∀ p ∈ G.edgeSet, (∀ e ∈ G.edgeSet, (L e \ L p).card ≤ 1) →
      let T := G.edgeFinset.filter (fun e => L e ≠ L p)
      G.maxDegree < T.card ∧
        ∀ M : Finset (Sym2 V), M ⊆ T →
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ ∃ v, v ∈ e ∧ v ∈ f) →
        G.maxDegree + M.card ≤ T.card) →
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

/-- Each reference edge sees a list differing in at least two entries.
Every palette of size Δ induces a large conflict cut with the indicated
lower bound on the total external demand on its uncolored side. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
    (∀ p ∈ G.edgeSet, ∃ e ∈ G.edgeSet, 2 ≤ (L e \ L p).card) →
    (∀ P : Finset ℕ, P.card = G.maxDegree →
      let T := G.edgeFinset.filter (fun e => L e ≠ P)
      4*G.maxDegree ≤ T.card^2 ∧
      ∃ B : Finset (Sym2 V), B ⊆ T ∧ B.Nonempty ∧
        G.maxDegree ≤ ∑ e ∈ T \ B, (L e \ P).card ∧
        (∀ e ∈ T \ B, (L e \ P).card ≤
          (B.filter (fun f => ∃ v, v ∈ e ∧ v ∈ f)).card) ∧
        G.maxDegree ≤ ∑ e ∈ T \ B, (B.filter (fun f => ∃ v, v ∈ e ∧ v ∈ f)).card) →
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

theorem main : H1 → H2 → type_of% @OMA.S_opg_list_colorings_of_edge_critical_graphs.main := by
  intro single far V _ _ G _ critical del L size
  by_cases same : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, L e = L f
  · exact Or.inr same
  left
  by_contra bad
  apply bad
  by_cases near : ∃ p ∈ G.edgeSet, ∀ e ∈ G.edgeSet, (L e \ L p).card ≤ 1
  · refine single V G critical del L size near ?_
    intro p hp h
    exact ⟨oneChange G L del size bad same p hp h,matchBound G L del size bad same p hp h⟩
  · refine far V G critical del L size ?_ (obstruction G L del size bad same)
    intro p hp
    by_contra! h
    exact near ⟨p,hp,fun e he => Nat.le_of_lt_succ (h e he)⟩
end OMA.R_opg_list_colorings_of_edge_critical_graphs_R2
