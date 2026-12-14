import OMAReductions.R_mse_1688329_R1_H2_R2

/-!
# Cut bounds for the mixed-degree Erdős–Gyárfás problem

For an arbitrary set S of s vertices, choose two neighbors in S for each
outside vertex with at least two such neighbors. A repeated pair gives a
4-cycle. The resulting graph on S is 2-degenerate by the subdivision
hypothesis, and a 4-cycle in it would give an 8-cycle in the original graph.
Peeling down to six vertices gives at most 2s − 5 pairs for s ≥ 6.

For S consisting of high vertices (degree at least four), every neighbor
is cubic and meets S at most twice. If s ≥ 6, the bound forces at least
10 + e cubic vertices meeting S exactly once and at least 2s + 5 + e
meeting S at all, where e is the total degree surplus above four on S.
The smaller orders retain their own bounds.

The two remaining cases concern a connected component containing a high
vertex. They distinguish whether the induced cubic subgraph has maximum
degree at most two or contains a vertex of degree three.

Related contraction argument: Ducoffe and Dumitru, arXiv:2609.28594.
-/
-- Credit: @Eloitor

namespace OMA.R_mse_1688329_R1_H2_R2_H2_R1

open SimpleGraph Finset OMA.S_mse_1688329
open OMA.R_mse_1688329_R1_H2_R2.GyarfasDouble

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mse-1688329.R1.H2.R1.H1.lean#L4-L11 (via LTS Wiki)
private theorem four {V : Type} (G : SimpleGraph V) {v a w b : V}
    (ha : G.Adj v a) (haw : G.Adj a w) (hb : G.Adj v b) (hbw : G.Adj b w)
    (hab : a ≠ b) (hw : w ≠ v) : OMA.S_mse_1688329.HasPowerOfTwoCycle G := by
  let c : G.Walk v v := .cons ha (.cons haw (.cons hbw.symm (.cons hb.symm .nil)))
  refine ⟨v,c,2,?_,rfl⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_,by change 3 ≤ 4; decide⟩
  simp [c,SimpleGraph.Walk.isPath_def,ha.ne.symm,haw.ne,hb.ne.symm,hbw.ne.symm,hab,hw]

variable {V : Type} [Fintype V] [DecidableEq V]

-- The endpoints of non-returning two-step walks from v are distinct.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mse-1688329.R1.H2.R1.H1.lean#L13-L40 (via LTS Wiki)
lemma neighbor_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (no : ¬ HasPowerOfTwoCycle G) (v : V) :
    ∑ u ∈ G.neighborFinset v, G.degree u ≤ Fintype.card V - 1 + G.degree v := by
  let S (u : V) := (G.neighborFinset u).erase v
  have hdis : (↑(G.neighborFinset v) : Set V).PairwiseDisjoint S := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro w hwa hwb
    obtain ⟨hw,haw⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_,hbw⟩ := Finset.mem_erase.mp hwb
    exact no (four G ((G.mem_neighborFinset _ _).mp ha) ((G.mem_neighborFinset _ _).mp haw)
      ((G.mem_neighborFinset _ _).mp hb) ((G.mem_neighborFinset _ _).mp hbw) hab hw)
  have hsub : (G.neighborFinset v).biUnion S ⊆ Finset.univ.erase v := by
    intro w hw
    obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,Finset.mem_univ _⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis, Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at hle
  calc
    _ = ∑ u ∈ G.neighborFinset v, ((S u).card + 1) := by
      apply sum_congr rfl
      intro u hu
      have hv : v ∈ G.neighborFinset u := by
        exact (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
      exact (card_neighborFinset_eq_degree G u).symm.trans (card_erase_add_one hv).symm
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree]
      exact Nat.add_le_add_right hle _

/-- Count degrees at v, on its neighborhood, and on the remaining b vertices.
Each remaining vertex has at most one neighbor in the neighborhood of v. -/
lemma square_free_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (no : ¬ HasPowerOfTwoCycle G) (v : V) :
    2 * G.edgeFinset.card ≤ 2 * G.degree v + (Fintype.card V - 1) +
      (Fintype.card V - 1 - G.degree v) ^ 2 := by
  let A := G.neighborFinset v
  let B := (univ.erase v) \ A
  have ha : A ⊆ univ.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hw).ne.symm, mem_univ _⟩
  have hb : B.card = Fintype.card V - 1 - G.degree v := by
    unfold B
    rw [card_sdiff_of_subset ha, card_erase_of_mem (mem_univ v),
      card_univ, show A.card = G.degree v from G.card_neighborFinset_eq_degree v]
  have low (w : V) (hw : w ∈ B) : G.degree w ≤ B.card := by
    obtain ⟨hwv, hwA⟩ := mem_sdiff.mp hw
    have common : (G.neighborFinset w ∩ A).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      by_contra hxy
      obtain ⟨hxw,hxv⟩ := mem_inter.mp hx
      obtain ⟨hyw,hyv⟩ := mem_inter.mp hy
      exact no (four G ((G.mem_neighborFinset _ _).mp hxv)
        ((G.mem_neighborFinset _ _).mp hxw).symm ((G.mem_neighborFinset _ _).mp hyv)
        ((G.mem_neighborFinset _ _).mp hyw).symm hxy (mem_erase.mp hwv).1)
    have sub : G.neighborFinset w \ A ⊆ B.erase w := by
      intro u hu
      obtain ⟨hwu,huA⟩ := mem_sdiff.mp hu
      have e := (G.mem_neighborFinset _ _).mp hwu
      exact mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨mem_erase.mpr ⟨by
        rintro rfl
        exact hwA ((G.mem_neighborFinset _ _).mpr e.symm),mem_univ _⟩,huA⟩⟩
    have h := card_le_card sub
    have c := card_erase_add_one hw
    have k := card_inter_add_card_sdiff (G.neighborFinset w) A
    rw [card_neighborFinset_eq_degree] at k
    omega
  have rest : ∑ w ∈ B, G.degree w ≤ B.card ^ 2 := by
    simpa [sq] using sum_le_sum low
  have near := neighbor_sum G no v
  change ∑ u ∈ A, G.degree u ≤ _ at near
  have split : (∑ w ∈ B, G.degree w) + ∑ w ∈ A, G.degree w =
      ∑ w ∈ univ.erase v, G.degree w := sum_sdiff ha
  have total := sum_erase_add univ (fun w => G.degree w) (mem_univ v)
  rw [G.sum_degrees_eq_twice_card_edges] at total
  rw [← hb]
  omega

/-- For orders 1 through 6 the sharp square-free edge bounds are 0,1,3,4,6,7. -/
lemma small_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (no : ¬ HasPowerOfTwoCycle G) (hn : Fintype.card V ≤ 6) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - min 5 (Fintype.card V / 2 + 2) := by
  by_cases few : Fintype.card V ≤ 3
  · have e := G.card_edgeFinset_le_card_choose_two
    generalize Fintype.card V = n at *
    interval_cases n <;> norm_num at e ⊢ <;> omega
  by_cases high : ∃ v, 3 ≤ G.degree v
  · obtain ⟨v,hv⟩ := high
    have d := G.degree_lt_card_verts v
    have h := square_free_bound G no v
    generalize G.degree v = k at *
    generalize Fintype.card V = n at *
    interval_cases n <;> interval_cases k <;> norm_num at h ⊢ <;> omega
  · have h : ∑ v, G.degree v ≤ ∑ _v : V, 2 := by
      exact sum_le_sum fun v _ => Nat.le_of_lt_succ (lt_of_not_ge fun hv => high ⟨v,hv⟩)
    rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at h
    omega

-- Peel to six vertices, where the absence of a square saves two more edges.
-- Adapted from Erdos64HighVertices.edge_bound_of_low_degree.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos64.erdos_64.R5.lean#L256-L285 (via LTS Wiki)
lemma sparse_projection :
    ∀ (n : ℕ) (U : Type) [Fintype U] (Q : SimpleGraph U) [DecidableRel Q.Adj],
      Fintype.card U = n → ¬ HasPowerOfTwoCycle Q →
      (∀ (W : Type) [Fintype W] [Nonempty W] (K : SimpleGraph W) [DecidableRel K.Adj],
        K ⊑ Q → ∃ w, K.degree w ≤ 2) →
      Q.edgeFinset.card ≤ 2 * n - min 5 (n / 2 + 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U fin Q dec hcard no low
    classical
    by_cases small : n ≤ 6
    · subst n
      exact small_bound Q no small
    let : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hd⟩ := low U Q IsContained.rfl
    let S : Set U := {v}ᶜ
    let R := Q.induce S
    have cardS : Fintype.card S = n - 1 := by
      rw [Fintype.card_of_finset' (p := S) (univ.erase v) (by simp [S]),
        card_erase_of_mem (mem_univ v), card_univ, hcard]
    have eR : R ⊑ Q := ⟨(SimpleGraph.Embedding.induce S).toCopy⟩
    have hR := ih (n - 1) (by omega) S R cardS
      (fun h => no (OMA.R_mse_1688329_R1_H2_R2.GyarfasCore.cycles_induce Q S h))
      (fun W _ _ K _ eK => low W K (eK.trans eR))
    have reduced : R.edgeFinset.card = Q.edgeFinset.card - Q.degree v := by
      change (Q.induce ({v} : Set U)ᶜ).edgeFinset.card = _
      rw [Q.card_edgeFinset_induce_compl_singleton, Q.card_edgeFinset_deleteIncidenceSet]
    omega

omit [DecidableEq V] in
/-- Choose one pair of endpoints per outside vertex. A repetition would give
a square. Hence the chosen pairs form a graph with one edge per supplier.
A square in that graph lifts to an octagon in G. -/
lemma pairs_bound (G : SimpleGraph V) (no : ¬ HasPowerOfTwoCycle G)
    (forbid : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (J : SimpleGraph U) [DecidableRel J.Adj],
      Fintype.card U < Fintype.card V → (∀ u, 3 ≤ J.degree u) →
      ∀ (f : U ↪ V) (g : Sym2 U → V),
      Set.InjOn g J.edgeSet → (∀ u e, e ∈ J.edgeSet → f u ≠ g e) →
      (∀ u v, J.Adj u v → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v)) → False)
    {U R : Type} [Fintype U] [Fintype R] [Nonempty V]
    (f : U ↪ V) (b : R ↪ V) (apart : ∀ u r, f u ≠ b r)
    (lt : Fintype.card U < Fintype.card V)
    (a c : R → U) (diff : ∀ r, a r ≠ c r)
    (left : ∀ r, G.Adj (f (a r)) (b r)) (right : ∀ r, G.Adj (f (c r)) (b r)) :
    Fintype.card R ≤ 2 * Fintype.card U - min 5 (Fintype.card U / 2 + 2) := by
  classical
  let k : R → Sym2 U := fun r => s(a r,c r)
  have both (r : R) (u v : U) (h : s(u,v) = k r) :
      G.Adj (f u) (b r) ∧ G.Adj (b r) (f v) := by
    rcases Sym2.eq_iff.mp h with ⟨eq₁,eq₂⟩ | ⟨eq₁,eq₂⟩
    · rw [eq₁,eq₂]
      exact ⟨left r,(right r).symm⟩
    · rw [eq₁,eq₂]
      exact ⟨right r,(left r).symm⟩
  have kinj : Function.Injective k := by
    intro r t e
    by_contra ne
    obtain ⟨h₁,h₂⟩ := both t (a r) (c r) e
    exact no (four G (left r) (right r).symm h₁ h₂ (b.injective.ne ne)
      (f.injective.ne (diff r).symm))
  let J := fromEdgeSet (Set.range k)
  have edges : J.edgeSet = Set.range k := by
    rw [show J = fromEdgeSet (Set.range k) from rfl, edgeSet_fromEdgeSet]
    ext e
    refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
    obtain ⟨r,rfl⟩ := h
    exact fun hd => diff r (Sym2.mk_isDiag_iff.mp hd)
  let g : Sym2 U → V := Function.extend k b (fun _ => Classical.arbitrary V)
  have gk (r : R) : g (k r) = b r := kinj.extend_apply _ _ _
  have gi : Set.InjOn g J.edgeSet := by
    rw [edges]
    rintro _ ⟨r,rfl⟩ _ ⟨t,rfl⟩ h
    rw [gk,gk] at h
    exact congrArg k (b.injective h)
  have gd : ∀ u e, e ∈ J.edgeSet → f u ≠ g e := by
    rw [edges]
    rintro u _ ⟨r,rfl⟩
    rw [gk]
    exact apart u r
  have path (u v : U) (h : J.Adj u v) :
      G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v) := by
    have hm := J.mem_edgeSet.mpr h
    rw [edges] at hm
    obtain ⟨r,hr⟩ := hm
    rw [← hr,gk]
    exact both r u v hr.symm
  have absent : ¬ HasPowerOfTwoCycle J := fun h =>
    no (power_cycle_lift f g (fun h => (path _ _ h).1) (fun h => (path _ _ h).2) gi gd h)
  have low (W : Type) [Fintype W] [Nonempty W] (K : SimpleGraph W) [DecidableRel K.Adj]
      (e : K ⊑ J) : ∃ w, K.degree w ≤ 2 := by
    obtain ⟨i⟩ := e
    by_contra! h
    have em (z : Sym2 W) (hz : z ∈ K.edgeSet) : Sym2.map i z ∈ J.edgeSet := by
      exact (i.mapEdgeSet ⟨z,hz⟩).property
    apply forbid W K (lt_of_le_of_lt (Fintype.card_le_of_injective i i.injective) lt)
      (fun w => h w) (i.toEmbedding.trans f) (g ∘ Sym2.map i)
    · intro x hx y hy eq
      exact Sym2.map.injective i.injective (gi (em x hx) (em y hy) eq)
    · exact fun w z hz => gd (i w) _ (em z hz)
    · exact fun w x hw => path _ _ (i.toHom.map_rel hw)
  have count (K : SimpleGraph U) [DecidableRel K.Adj] (he : K.edgeSet = Set.range k) :
      Fintype.card R ≤ K.edgeFinset.card := by
    let j : R → K.edgeFinset := fun r => ⟨k r,mem_edgeFinset.mpr (by rw [he]; exact ⟨r,rfl⟩)⟩
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective j (fun _ _ h => kinj (congrArg Subtype.val h))
  exact (count J edges).trans (sparse_projection _ U J rfl absent low)

/-- Uniform cut bound. There is no assumption of independence on S. -/
lemma sparse_cut [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (no : ¬ HasPowerOfTwoCycle G)
    (forbid : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (J : SimpleGraph U) [DecidableRel J.Adj],
      Fintype.card U < Fintype.card V → (∀ u, 3 ≤ J.degree u) →
      ∀ (f : U ↪ V) (g : Sym2 U → V),
      Set.InjOn g J.edgeSet → (∀ u e, e ∈ J.edgeSet → f u ≠ g e) →
      (∀ u v, J.Adj u v → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v)) → False)
    (S : Finset V) :
    (univ.filter (fun v => v ∉ S ∧ 2 ≤ (G.neighborFinset v ∩ S).card)).card ≤
      2 * S.card - min 5 (S.card / 2 + 2) := by
  let T := univ.filter (fun v => v ∉ S ∧ 2 ≤ (G.neighborFinset v ∩ S).card)
  change T.card ≤ _
  by_cases ht : T.Nonempty
  · have out (r : T) : r.val ∉ S := (mem_filter.mp r.property).2.1
    have choices (r : T) : ∃ a c : S, a ≠ c ∧ G.Adj a.val r.val ∧ G.Adj c.val r.val := by
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (mem_filter.mp r.property).2.2
      obtain ⟨ex,sx⟩ := mem_inter.mp hx
      obtain ⟨ey,sy⟩ := mem_inter.mp hy
      exact ⟨⟨x,sx⟩,⟨y,sy⟩,fun h => ne (congrArg Subtype.val h),
        ((G.mem_neighborFinset _ _).mp ex).symm,((G.mem_neighborFinset _ _).mp ey).symm⟩
    choose a c diff left right using choices
    obtain ⟨t,th⟩ := ht
    have lt : Fintype.card S < Fintype.card V := by
      rw [Fintype.card_coe, ← card_univ]
      exact card_lt_card (ssubset_iff_subset_not_subset.mpr
        ⟨subset_univ _,fun h => out ⟨t,th⟩ (h (mem_univ t))⟩)
    have h := pairs_bound G no forbid (Function.Embedding.subtype (· ∈ S))
      (Function.Embedding.subtype (· ∈ T)) (fun u r e => out r (by change u.val = r.val at e; rw [← e]; exact u.property))
      lt a c diff left right
    simpa only [Fintype.card_coe] using h
  · simp [not_nonempty_iff_eq_empty.mp ht]

/-- For any nonempty set S of high vertices, count the cubic vertices with
one and two neighbors in S. The degree surplus above four contributes to
both the private-neighbor bound and the total neighborhood bound. -/
lemma high_expansion (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : ∀ v w, G.Adj v w → G.degree v = 3 ∨ G.degree w = 3)
    (near : ∀ v, ∃ w, G.Adj v w ∧ G.degree w = 3)
    (S : Finset V) (ne : S.Nonempty) (high : ∀ v ∈ S, 4 ≤ G.degree v)
    (cut : (univ.filter (fun v => v ∉ S ∧ 2 ≤ (G.neighborFinset v ∩ S).card)).card ≤
      2 * S.card - min 5 (S.card / 2 + 2)) :
    let C := univ.filter (fun v => G.degree v = 3)
    let e := ∑ v ∈ S, (G.degree v - 4)
    let b := min 5 (S.card / 2 + 2)
    (2 * b + e ≤ (C.filter (fun v => (G.neighborFinset v ∩ S).card = 1)).card) ∧
    (2 * S.card + b + e + (C.filter (fun v => (G.neighborFinset v ∩ S).card = 0)).card
      ≤ C.card) := by
  let C := univ.filter (fun v => G.degree v = 3)
  let d (v : V) := (G.neighborFinset v ∩ S).card
  let n (k : ℕ) := (C.filter (fun v => d v = k)).card
  have two : n 2 ≤ 2 * S.card - min 5 (S.card / 2 + 2) := by
    refine le_trans (card_le_card ?_) cut
    intro w hw
    obtain ⟨hc,hd⟩ := mem_filter.mp hw
    have hc3 := (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ _, fun hs => by have := high w hs; omega,hd.ge⟩
  have cap (w : V) (hw : w ∈ C) : d w ≤ 2 := by
    obtain ⟨z,hz,h3⟩ := near w
    have sub : G.neighborFinset w ∩ S ⊆ (G.neighborFinset w).erase z := by
      intro u hu
      obtain ⟨he,hs⟩ := mem_inter.mp hu
      exact mem_erase.mpr ⟨fun eq => by subst u; have := high z hs; omega,he⟩
    have h := card_le_card sub
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hz),
      card_neighborFinset_eq_degree,(mem_filter.mp hw).2] at h
    exact h
  have ind (k : ℕ) : (∑ w ∈ C, if d w = k then 1 else 0) = n k := by
    rw [← card_filter]
  have partition : C.card = n 0 + n 1 + n 2 := by
    rw [← ind,← ind,← ind,← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _w ∈ C, 1 := by simp
      _ = _ := by
        apply sum_congr rfl
        intro w hw
        have := cap w hw
        split_ifs <;> omega
  have incidence : ∑ w ∈ C, d w = n 1 + 2 * n 2 := by
    rw [← ind,← ind,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    have := cap w hw
    split_ifs <;> omega
  have row (v : V) (hv : v ∈ S) :
      ∑ w ∈ C, (if G.Adj w v then 1 else 0) = G.degree v := by
    have eq : C.filter (fun w => G.Adj w v) = G.neighborFinset v := by
      ext w
      simp only [C,mem_filter,mem_univ,true_and,mem_neighborFinset]
      refine ⟨fun h => h.2.symm,fun h => ⟨?_,h.symm⟩⟩
      exact (edge v w h).resolve_left (by have := high v hv; omega)
    rw [← card_filter,eq,card_neighborFinset_eq_degree]
  have count : 4 * S.card + ∑ v ∈ S, (G.degree v - 4) = n 1 + 2 * n 2 := by
    calc
      _ = ∑ v ∈ S, (4 + (G.degree v - 4)) := by rw [sum_add_distrib]; simp [mul_comm]
      _ = ∑ v ∈ S, ∑ w ∈ C, if G.Adj w v then 1 else 0 := by
        apply sum_congr rfl
        intro v hv
        rw [row v hv]
        have := high v hv
        omega
      _ = ∑ w ∈ C, ∑ v ∈ S, if G.Adj w v then 1 else 0 := sum_comm
      _ = ∑ w ∈ C, d w := by
        apply sum_congr rfl
        intro w hw
        rw [← card_filter]
        exact congrArg Finset.card (by ext v; simp [and_comm])
      _ = _ := incidence
  have pos := card_pos.mpr ne
  change 2 * min 5 (S.card / 2 + 2) + (∑ v ∈ S, (G.degree v - 4)) ≤ n 1 ∧
    2 * S.card + min 5 (S.card / 2 + 2) + (∑ v ∈ S, (G.degree v - 4)) + n 0 ≤ C.card
  omega

/-- The subgraph on cubic vertices has maximum degree at most two.
Every cubic vertex is adjacent to a high vertex. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, 3 ≤ G.degree v) →
    (∃ v, 4 ≤ G.degree v) →
    (∀ v w, G.Adj v w → G.degree v = 3 ∨ G.degree w = 3) →
    (∀ v, ∃ w, G.Adj v w ∧ G.degree w = 3) →
    (∀ u (p : G.Walk u u), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8) →
    (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (J : SimpleGraph U) [DecidableRel J.Adj],
      Fintype.card U < Fintype.card V → (∀ u, 3 ≤ J.degree u) →
      ∀ (f : U ↪ V) (g : Sym2 U → V),
      Set.InjOn g J.edgeSet → (∀ u e, e ∈ J.edgeSet → f u ≠ g e) →
      (∀ u v, J.Adj u v → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v)) → False) →
    (∀ S : Finset V,
      (univ.filter (fun v => v ∉ S ∧ 2 ≤ (G.neighborFinset v ∩ S).card)).card ≤
        2 * S.card - min 5 (S.card / 2 + 2)) →
    (∀ S : Finset V, S.Nonempty → (∀ v ∈ S, 4 ≤ G.degree v) →
      let C := univ.filter (fun v => G.degree v = 3)
      let e := ∑ v ∈ S, (G.degree v - 4)
      let b := min 5 (S.card / 2 + 2)
      (2 * b + e ≤ (C.filter (fun v => (G.neighborFinset v ∩ S).card = 1)).card) ∧
      (2 * S.card + b + e + (C.filter (fun v => (G.neighborFinset v ∩ S).card = 0)).card
        ≤ C.card)) →
    (∀ v, G.degree v = 3 → ∃ w, G.Adj v w ∧ 4 ≤ G.degree w) →
    HasPowerOfTwoCycle G

/-- The cubic subgraph has a vertex of degree three. Its interior
vertices count in addition to the expansion forced by the high vertices. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, 3 ≤ G.degree v) →
    (∃ v, 4 ≤ G.degree v) →
    (∀ v w, G.Adj v w → G.degree v = 3 ∨ G.degree w = 3) →
    (∀ v, ∃ w, G.Adj v w ∧ G.degree w = 3) →
    (∀ u (p : G.Walk u u), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8) →
    (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (J : SimpleGraph U) [DecidableRel J.Adj],
      Fintype.card U < Fintype.card V → (∀ u, 3 ≤ J.degree u) →
      ∀ (f : U ↪ V) (g : Sym2 U → V),
      Set.InjOn g J.edgeSet → (∀ u e, e ∈ J.edgeSet → f u ≠ g e) →
      (∀ u v, J.Adj u v → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v)) → False) →
    (∀ S : Finset V,
      (univ.filter (fun v => v ∉ S ∧ 2 ≤ (G.neighborFinset v ∩ S).card)).card ≤
        2 * S.card - min 5 (S.card / 2 + 2)) →
    (∀ S : Finset V, S.Nonempty → (∀ v ∈ S, 4 ≤ G.degree v) →
      let C := univ.filter (fun v => G.degree v = 3)
      let e := ∑ v ∈ S, (G.degree v - 4)
      let b := min 5 (S.card / 2 + 2)
      (2 * b + e ≤ (C.filter (fun v => (G.neighborFinset v ∩ S).card = 1)).card) ∧
      (2 * S.card + b + e + (C.filter (fun v => (G.neighborFinset v ∩ S).card = 0)).card
        ≤ C.card)) →
    (∃ v, G.degree v = 3 ∧ ∀ w, G.Adj v w → G.degree w = 3) →
    HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R2.H2 := by
  intro h₁ h₂ V _ _ _ G _ minimum mixed edge near _ _ forbid
  classical
  obtain ⟨v,hv⟩ := mixed
  let D := G.connectedComponentMk v
  let W := D.supp
  let J := G.induce W
  let x : W := ⟨v,rfl⟩
  let : Nonempty W := ⟨x⟩
  have conn : J.Connected := D.connected_toSimpleGraph
  have deg (u : W) : J.degree u = G.degree u.val := by
    exact degree_induce_of_neighborSet_subset (v := u)
      (fun _ hw => D.mem_supp_of_adj_mem_supp u.property hw)
  have m (u : W) : 3 ≤ J.degree u := (deg u).symm ▸ minimum u.val
  have hi : ∃ u, 4 ≤ J.degree u := ⟨x,by rw [deg]; exact hv⟩
  have cover (u w : W) (h : J.Adj u w) : J.degree u = 3 ∨ J.degree w = 3 := by
    rw [deg,deg]
    exact edge _ _ h
  have nbr (u : W) : ∃ w, J.Adj u w ∧ J.degree w = 3 := by
    obtain ⟨w,hw,h3⟩ := near u.val
    exact ⟨⟨w,D.mem_supp_of_adj_mem_supp u.property hw⟩,hw,by rw [deg]; exact h3⟩
  have avoid : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (K : SimpleGraph U) [DecidableRel K.Adj],
      Fintype.card U < Fintype.card W → (∀ u, 3 ≤ K.degree u) →
      ∀ (f : U ↪ W) (g : Sym2 U → W),
      Set.InjOn g K.edgeSet → (∀ u e, e ∈ K.edgeSet → f u ≠ g e) →
      (∀ u w, K.Adj u w → J.Adj (f u) (g s(u,w)) ∧ J.Adj (g s(u,w)) (f w)) → False := by
    intro U _ _ _ K _ lt mk f g inj dis paths
    exact forbid U K (lt.trans_le (Fintype.card_le_of_injective
      (fun u : W => u.val) Subtype.val_injective)) mk
      (f.trans (Function.Embedding.subtype (· ∈ W))) (fun e => (g e).val)
      (fun _ he _ he' eq => inj he he' (Subtype.ext eq))
      (fun u e he eq => dis u e he (Subtype.ext eq)) paths
  apply OMA.R_mse_1688329_R1_H2_R2.GyarfasCore.cycles_induce G W
  change HasPowerOfTwoCycle J
  by_contra no
  have short (u : W) (p : J.Walk u u) (hp : p.IsCycle) :
      p.length ≠ 4 ∧ p.length ≠ 8 :=
    ⟨fun h => no ⟨u,p,2,hp,h⟩,fun h => no ⟨u,p,3,hp,h⟩⟩
  have cuts := sparse_cut J no avoid
  have expand := fun S ne high => high_expansion J cover nbr S ne high (cuts S)
  apply no
  by_cases dom : ∀ u, J.degree u = 3 → ∃ w, J.Adj u w ∧ 4 ≤ J.degree w
  · exact h₁ W J conn m hi cover nbr short avoid cuts expand dom
  · apply h₂ W J conn m hi cover nbr short avoid cuts expand
    push Not at dom
    obtain ⟨u,hu,h⟩ := dom
    exact ⟨u,hu,fun w hw => by have := h w hw; have := m w; omega⟩

end OMA.R_mse_1688329_R1_H2_R2_H2_R1
