import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

-- Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1
-- Credit: @zepedroc
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless → ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧ (∀ v, Even (A.filter (v ∈ ·)).card) ∧ 2 * G.edgeFinset.card ≤ 3 * A.card ∧ ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 → (A.filter (crosses U)).Nonempty
-- Cut lemmas adapted from reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1 (walk-crossing argument credited there to @maha1).

/-!
# A large even subgraph intersecting all three-edge cuts

The graph-theoretic conclusion is the lemma in §3.2 of Bermond, Jackson and Jaeger,
*Shortest coverings of graphs with cycles* (1983), doi:10.1016/0095-8956(83)90056-4.

Replace each vertex of positive degree by a cycle on its edge incidences. The resulting
cubic multigraph has the constant fractional perfect matching `1/3`. Its odd-cut
inequalities follow from the cyclic order of the incidences and bridgelessness.
Edmonds' perfect matching polytope theorem gives a convex combination of perfect
matchings. Every matching with positive coefficient uses one edge from each tight
three-edge cut. One of these matchings selects at most a third of the original
edges. Their complement has even degrees.
-/

open Finset SimpleGraph
open scoped Classical Topology

namespace BJJH1

private def crosses {V : Type} [DecidableEq V] (U : Finset V) (e : Sym2 V) : Prop :=
  ¬ (e.map (fun v => decide (v ∈ U))).IsDiag

-- Adapted from @zepedroc's queued short-cycle-cover reduction R2.H2.R1.H1.R1.H2.R1.
private lemma crosses_mk {V : Type} [DecidableEq V] {U : Finset V} {u v : V} :
    crosses U s(u, v) ↔ (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) := by
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    simp [crosses, Sym2.mk_isDiag_iff, hu, hv]

-- The queued reduction credits the Fan–Raspaud R3.H1 proof by maha1 for this argument.
private lemma walk_crossing_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {x y : V} (p : G.Walk x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e ∈ p.edges, crosses U e := by
  induction p with
  | nil => exact absurd hx hy
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ U
    · obtain ⟨e, he, hc⟩ := ih hb hy
      exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
    · exact ⟨s(a, b), List.mem_cons_self, crosses_mk.mpr (Or.inl ⟨hx, hb⟩)⟩

private lemma cut_card_ne_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBridgeless) (U : Finset V) :
    (G.edgeFinset.filter (crosses U)).card ≠ 1 := by
  intro hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hit : e ∈ G.edgeFinset.filter (crosses U) := by rw [he]; simp
  have aux {a b : V} (h : s(a, b) = e) (ha : a ∈ U) (hb : b ∉ U) : False := by
    have hmem : s(a, b) ∈ G.edgeFinset := by rw [h]; exact (Finset.mem_filter.mp hit).1
    have hadj : G.Adj a b := mem_edgeFinset.mp hmem
    have hp := hG s(a, b) hadj
    rw [isBridge_iff_forall_walk_mem_edges] at hp
    push Not at hp
    obtain ⟨p, hp⟩ := hp
    obtain ⟨f, hf, hc⟩ := walk_crossing_edge p ha hb
    have hfc : f ∈ G.edgeFinset.filter (crosses U) :=
      Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet hf), hc⟩
    rw [he, Finset.mem_singleton] at hfc
    exact hp ((hfc.trans h.symm) ▸ hf)
  induction e using Sym2.ind with
  | h a b =>
    rcases crosses_mk.mp (Finset.mem_filter.mp hit).2 with hab | hba
    · exact aux rfl hab.1 hab.2
    · exact aux Sym2.eq_swap hba.1 hba.2

section Fractional

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

private def valid (g : E → V × V) (W : Finset V) (e : E) : Prop :=
  (g e).1 ∈ W ∧ (g e).2 ∈ W ∧ (g e).1 ≠ (g e).2

private def star (g : E → V × V) (v : V) : Finset E :=
  univ.filter (fun e => (g e).1 = v ∨ (g e).2 = v)

private def border (g : E → V × V) (U : Finset V) : Finset E :=
  univ.filter (fun e => ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U))

private def inside (g : E → V × V) (U : Finset V) : Finset E :=
  univ.filter (fun e => (g e).1 ∈ U ∧ (g e).2 ∈ U)

private def weight (S : Finset E) (x : E → ℝ) : ℝ := ∑ e ∈ S, x e

private noncomputable def indicator (M : Finset E) : E → ℝ := fun e => if e ∈ M then 1 else 0

private def Feasible (g : E → V × V) (W : Finset V) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ e, ¬ valid g W e → x e = 0) ∧
    (∀ v ∈ W, weight (star g v) x = 1) ∧
    (∀ U ⊆ W, Odd U.card → 1 ≤ weight (border g U) x)

private def Matching (g : E → V × V) (W : Finset V) (M : Finset E) : Prop :=
  (∀ e ∈ M, valid g W e) ∧ (∀ v ∈ W, (M ∩ star g v).card = 1)

omit [Fintype E] in
private lemma weight_indicator (S M : Finset E) :
    weight S (indicator M) = ((M ∩ S).card : ℝ) := by
  simp [weight, indicator, inter_comm]

omit [Fintype E] [DecidableEq E] in
private lemma weight_add (S : Finset E) (x y : E → ℝ) :
    weight S (x + y) = weight S x + weight S y := sum_add_distrib

omit [Fintype E] [DecidableEq E] in
private lemma weight_smul (S : Finset E) (a : ℝ) (x : E → ℝ) :
    weight S (a • x) = a * weight S x := (mul_sum ..).symm

omit [DecidableEq E] in
private lemma sum_stars (g : E → V × V) (U : Finset V) (x : E → ℝ)
    (hloop : ∀ e, (g e).1 = (g e).2 → x e = 0) :
    ∑ v ∈ U, weight (star g v) x = 2 * weight (inside g U) x + weight (border g U) x := by
  simp only [weight, star, border, inside, sum_filter, ← sum_add_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : (g e).1 = (g e).2
  · simp [hloop e h]
  have hp (v : V) : ((g e).1 = v ∨ (g e).2 = v) ↔ v ∈ ({(g e).1, (g e).2} : Finset V) := by
    simp only [mem_insert, mem_singleton]
    exact or_congr eq_comm eq_comm
  simp_rw [hp, ← sum_filter]
  change ((∑ _v ∈ U.filter (· ∈ ({(g e).1, (g e).2} : Finset V)), x e)) = _
  rw [show (U.filter (· ∈ ({(g e).1, (g e).2} : Finset V))) = U ∩ {(g e).1, (g e).2} by
    ext v
    simp]
  rw [sum_const, nsmul_eq_mul]
  by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U
  · have hh : ({(g e).1, (g e).2} : Finset V) ⊆ U := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ha
      · rwa [mem_singleton.mp hv]
    rw [inter_eq_right.mpr hh]
    simp [ha, hb, h]
  · rw [show U ∩ {(g e).1, (g e).2} = {(g e).1} by ext; simp; aesop]
    simp [ha, hb]
  · rw [show U ∩ {(g e).1, (g e).2} = {(g e).2} by ext; simp; aesop]
    simp [ha, hb]
  · rw [disjoint_iff_inter_eq_empty.mp (by simp [ha, hb])]
    simp [ha, hb]

private lemma matching_border (g : E → V × V) (W : Finset V) (M : Finset E)
    (hM : Matching g W M) (U : Finset V) (hU : U ⊆ W) :
    U.card % 2 = (M ∩ border g U).card % 2 := by
  have h := sum_stars g U (indicator M) (fun e he => by
    have hn : e ∉ M := fun hm => (hM.1 e hm).2.2 he
    simp [indicator, hn])
  have hs : ∑ v ∈ U, weight (star g v) (indicator M) = (U.card : ℝ) := by
    rw [show ∑ v ∈ U, weight (star g v) (indicator M) = ∑ _v ∈ U, (1 : ℝ) by
      apply sum_congr rfl
      intro v hv
      simp [weight_indicator, hM.2 v (hU hv)]]
    simp
  rw [hs, weight_indicator, weight_indicator] at h
  have hn : U.card = 2 * (M ∩ inside g U).card + (M ∩ border g U).card := by
    exact_mod_cast h
  omega

private lemma matching_feasible (g : E → V × V) (W : Finset V) (M : Finset E)
    (hM : Matching g W M) : Feasible g W (indicator M) := by
  refine ⟨fun e => by simp [indicator, apply_ite], fun e he => ?_, fun v hv => ?_,
    fun U hU hodd => ?_⟩
  · have hn : e ∉ M := fun hm => he (hM.1 e hm)
    simp [indicator, hn]
  · simp [weight_indicator, hM.2 v hv]
  · have h := matching_border g W M hM U hU
    rw [Nat.odd_iff] at hodd
    rw [weight_indicator]
    exact_mod_cast (show 1 ≤ (M ∩ border g U).card by omega)

private def matchingPoints (g : E → V × V) (W : Finset V) : Set (E → ℝ) :=
  {y | ∃ M, Matching g W M ∧ y = indicator M}

omit [Fintype E] [DecidableEq E] in
private lemma continuous_weight (S : Finset E) : Continuous (weight S) := by
  unfold weight
  fun_prop

omit [DecidableEq E] in
private lemma feasible_le_one (g : E → V × V) (W : Finset V) {x : E → ℝ}
    (hx : Feasible g W x) (e : E) : x e ≤ 1 := by
  by_cases hv : valid g W e
  · rw [← hx.2.2.1 _ hv.1]
    exact single_le_sum (fun f _ => hx.1 f) (by simp [star])
  · simp [hx.2.1 e hv]

omit [DecidableEq E] in
private lemma feasible_compact (g : E → V × V) (W : Finset V) :
    IsCompact {x | Feasible g W x} := by
  have hclosed : IsClosed {x | Feasible g W x} := by
    simpa only [Feasible, Set.ofPred_and, Set.ofPred_forall] using
      (isClosed_iInter fun e : E => isClosed_le continuous_const (continuous_apply e)).inter
        ((isClosed_iInter fun e : E => isClosed_iInter fun _ : ¬ valid g W e =>
          isClosed_eq (continuous_apply e) continuous_const).inter
          ((isClosed_iInter fun v : V => isClosed_iInter fun _ : v ∈ W =>
            isClosed_eq (continuous_weight (star g v)) continuous_const).inter
            (isClosed_iInter fun U : Finset V => isClosed_iInter fun _ : U ⊆ W =>
              isClosed_iInter fun _ : Odd U.card =>
                isClosed_le continuous_const (continuous_weight (border g U)))))
  exact (isCompact_Icc (α := E → ℝ)).of_isClosed_subset hclosed
    (fun _ hx => ⟨hx.1, feasible_le_one g W hx⟩)

omit [DecidableEq E] in
private lemma feasible_convex (g : E → V × V) (W : Finset V) :
    Convex ℝ {x | Feasible g W x} := by
  intro x hx y hy a b ha hb hab
  change Feasible g W x at hx
  change Feasible g W y at hy
  refine ⟨fun e => add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)),
    fun e he => ?_, fun v hv => ?_, fun U hU hodd => ?_⟩
  · change a * x e + b * y e = 0
    simp [hx.2.1 e he, hy.2.1 e he]
  · rw [weight_add, weight_smul, weight_smul, hx.2.2.1 v hv, hy.2.2.1 v hv]
    simpa using hab
  · rw [weight_add, weight_smul, weight_smul, ← hab]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (hx.2.2.2 U hU hodd) ha)
      (by simpa using mul_le_mul_of_nonneg_left (hy.2.2.2 U hU hodd) hb)

omit [DecidableEq E] in
private lemma border_compl_weight (g : E → V × V) (W U : Finset V) (x : E → ℝ)
    (hzero : ∀ e, ¬ valid g W e → x e = 0) :
    weight (border g (W \ U)) x = weight (border g U) x := by
  unfold weight border
  simp only [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : valid g W e
  · by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
      simp [ha, hb, h.1, h.2.1]
  · simp [hzero e h]

omit [DecidableEq E] in
private lemma border_singleton_weight (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hzero : ∀ e, ¬ valid g W e → x e = 0) (v : V) :
    weight (border g {v}) x = weight (star g v) x := by
  unfold weight border star
  simp only [sum_filter, mem_singleton]
  apply sum_congr rfl
  intro e _
  by_cases h : valid g W e
  · by_cases ha : (g e).1 = v <;> by_cases hb : (g e).2 = v
    · exact (h.2.2 (ha.trans hb.symm)).elim
    all_goals simp [ha, hb]
  · simp [hzero e h]

private lemma exists_matching_of_feasible (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : Feasible g W x) :
    ∃ M, Matching g W M ∧ ∀ e ∈ M, 0 < x e := by
  let H : SimpleGraph W :=
    { Adj := fun a b => ∃ e, 0 < x e ∧ s((g e).1, (g e).2) = s(a.val, b.val)
      symm := ⟨fun _ _ ⟨e, he, hab⟩ => ⟨e, he, hab.trans Sym2.eq_swap⟩⟩
      loopless := ⟨by
        rintro a ⟨e, he, haa⟩
        have hv : valid g W e := by
          by_contra hn
          exact he.ne' (hx.2.1 e hn)
        apply hv.2.2
        apply Sym2.mk_isDiag_iff.mp
        rw [haa]
        exact Sym2.mk_isDiag_iff.mpr rfl⟩ }
  have hv (e : E) (he : 0 < x e) : valid g W e := by
    by_contra hn
    exact he.ne' (hx.2.1 e hn)
  have hmatch : ∃ K : H.Subgraph, K.IsPerfectMatching := by
    rw [tutte]
    intro S
    let D := (⊤ : H.Subgraph).deleteVerts S
    let incl : D.verts ↪ V := Function.Embedding.subtype _ |>.trans (Function.Embedding.subtype _)
    let T := S.toFinset.map (Function.Embedding.subtype (· ∈ W))
    let Q (c : D.coe.oddComponents) := c.val.supp.toFinset.map incl
    have hT : T ⊆ W := by
      intro v h
      obtain ⟨a, _, rfl⟩ := mem_map.mp h
      exact a.property
    have hQ (c : D.coe.oddComponents) : Q c ⊆ W := by
      intro v h
      obtain ⟨a, _, rfl⟩ := mem_map.mp h
      exact a.val.property
    have hQodd (c : D.coe.oddComponents) : Odd (Q c).card := by
      rw [show (Q c).card = c.val.supp.ncard by
        exact (card_map incl).trans (Set.ncard_eq_toFinset_card' _).symm]
      exact c.property
    have hmem {a : W} : a.val ∈ T ↔ a ∈ S := by
      change (Function.Embedding.subtype (· ∈ W)) a ∈
        S.toFinset.map (Function.Embedding.subtype (· ∈ W)) ↔ a ∈ S
      simp only [mem_map, Set.mem_toFinset]
      exact ⟨fun ⟨b, hb, hba⟩ => (Subtype.val_injective hba) ▸ hb, fun h => ⟨a, h, rfl⟩⟩
    have hin {c : D.coe.oddComponents} {a : D.verts} : a.val.val ∈ Q c ↔ a ∈ c.val.supp := by
      change incl a ∈ Q c ↔ _
      simp [Q]
    have hnot {c : D.coe.oddComponents} {a : W} (ha : a.val ∈ Q c) : a ∉ S := by
      obtain ⟨b, hb, heq⟩ := mem_map.mp ha
      have hba : b.val = a := Subtype.ext heq
      have hb' : b.val ∈ (⊤ : H.Subgraph).verts \ S := b.property
      exact hba ▸ hb'.2
    have hstay {c : D.coe.oddComponents} {a b : W} (ha : a.val ∈ Q c)
        (hb : b ∉ S) (hab : H.Adj a b) : b.val ∈ Q c := by
      let a' : D.verts := ⟨a, by simpa [D, Subgraph.deleteVerts_verts] using hnot ha⟩
      let b' : D.verts := ⟨b, by simpa [D, Subgraph.deleteVerts_verts] using hb⟩
      have ha' : a' ∈ c.val.supp := hin.mp ha
      have hab' : D.coe.Adj a' b' := by
        change D.Adj a b
        simp [D, hnot ha, hb, hab]
      apply (hin (a := b')).mpr
      exact c.val.mem_supp_congr_adj hab' |>.mp ha'
    have hQdisj {c d : D.coe.oddComponents} (hcd : c ≠ d) {v : V} (hc : v ∈ Q c)
        (hd : v ∈ Q d) : False := by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hc
      have hc' : a ∈ c.val.supp := Set.mem_toFinset.mp ha
      have hd' : a ∈ d.val.supp := hin.mp hd
      exact hcd (Subtype.ext (hc'.symm.trans hd'))
    let B (c : D.coe.oddComponents) := (border g (Q c)).filter (fun e => 0 < x e)
    have hB (c : D.coe.oddComponents) (e : E) (he : e ∈ B c) :
        e ∈ border g T ∧ (if (g e).1 ∈ T then (g e).2 ∈ Q c else (g e).1 ∈ Q c) := by
      obtain ⟨hcut, hp⟩ := mem_filter.mp he
      let a : W := ⟨(g e).1, (hv e hp).1⟩
      let b : W := ⟨(g e).2, (hv e hp).2.1⟩
      have hab : H.Adj a b := ⟨e, hp, rfl⟩
      have hcut' : ¬ (a.val ∈ Q c ↔ b.val ∈ Q c) := (mem_filter.mp hcut).2
      by_cases ha : a.val ∈ Q c
      · have hb : b.val ∉ Q c := fun hb => hcut' (iff_of_true ha hb)
        have haT : a.val ∉ T := fun ht => hnot ha (hmem.mp ht)
        have hbT : b.val ∈ T := hmem.mpr (by
          by_contra hn
          exact hb (hstay ha hn hab))
        have hz : e ∈ border g T := by
          exact mem_filter.mpr ⟨mem_univ _, fun h => haT (h.mpr hbT)⟩
        exact ⟨hz, if_neg haT ▸ ha⟩
      · have hb : b.val ∈ Q c := by by_contra hn; exact hcut' (iff_of_false ha hn)
        have hbT : b.val ∉ T := fun ht => hnot hb (hmem.mp ht)
        have haT : a.val ∈ T := hmem.mpr (by
          by_contra hn
          exact ha (hstay hb hn hab.symm))
        have hz : e ∈ border g T := by
          exact mem_filter.mpr ⟨mem_univ _, fun h => hbT (h.mp haT)⟩
        exact ⟨hz, if_pos haT ▸ hb⟩
    have hd : (↑(univ : Finset D.coe.oddComponents) : Set D.coe.oddComponents).PairwiseDisjoint B := by
      intro c _ d _ hcd
      apply Finset.disjoint_left.mpr
      intro e hc hd
      have hc' := (hB c e hc).2
      have hd' := (hB d e hd).2
      by_cases ht : (g e).1 ∈ T <;> simp only [ht, if_true, if_false] at hc' hd'
      · exact hQdisj hcd hc' hd'
      · exact hQdisj hcd hc' hd'
    have hweight (c : D.coe.oddComponents) : weight (B c) x = weight (border g (Q c)) x := by
      unfold weight
      rw [sum_filter]
      apply sum_congr rfl
      intro e _
      by_cases he : 0 < x e
      · simp [he]
      · simp [le_antisymm (le_of_not_gt he) (hx.1 e)]
    have hbound : (Fintype.card D.coe.oddComponents : ℝ) ≤ T.card := by
      calc
        (Fintype.card D.coe.oddComponents : ℝ) = ∑ _c : D.coe.oddComponents, (1 : ℝ) := by simp
        _ ≤ ∑ c, weight (B c) x := sum_le_sum fun c _ => by
          rw [hweight]
          exact hx.2.2.2 (Q c) (hQ c) (hQodd c)
        _ = weight (univ.disjiUnion B hd) x := by unfold weight; rw [sum_disjiUnion]
        _ ≤ weight (border g T) x := sum_le_sum_of_subset_of_nonneg
          (fun e he => by obtain ⟨c, _, hc⟩ := mem_disjiUnion.mp he; exact (hB c e hc).1)
          (fun e _ _ => hx.1 e)
        _ ≤ ∑ v ∈ T, weight (star g v) x := by
          rw [sum_stars g T x (fun e he => hx.2.1 e (fun h => h.2.2 he))]
          have hnon := sum_nonneg (s := inside g T) (fun e _ => hx.1 e)
          change 0 ≤ weight (inside g T) x at hnon
          linarith
        _ = T.card := by
          calc
            _ = ∑ _v ∈ T, (1 : ℝ) := sum_congr rfl (fun v hvT => hx.2.2.1 v (hT hvT))
            _ = _ := by simp
    intro hbad
    apply (not_lt_of_ge (show D.coe.oddComponents.ncard ≤ S.ncard by
      have hh : Fintype.card D.coe.oddComponents ≤ T.card := by exact_mod_cast hbound
      simpa [T, Set.ncard_eq_toFinset_card', Set.toFinset_card] using hh)) hbad
  obtain ⟨K, hK⟩ := hmatch
  let K' := K.spanningCoe
  have hrep (a : K'.edgeFinset) :
      ∃ e, 0 < x e ∧ s((g e).1, (g e).2) = a.val.map Subtype.val := by
    obtain ⟨p, q, hpq⟩ := Sym2.exists.mp (show ∃ a₀ : Sym2 W, a.val = a₀ from ⟨a.val, rfl⟩)
    have hh : K'.Adj p q := mem_edgeFinset.mp (hpq ▸ a.property)
    obtain ⟨e, he, heq⟩ := K.adj_sub hh
    exact ⟨e, he, heq.trans (congrArg (Sym2.map Subtype.val) hpq).symm⟩
  choose f hfpos hfeq using hrep
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    rw [← hfeq a, ← hfeq b, hab]
  let fi : K'.edgeFinset ↪ E := ⟨f, hfinj⟩
  let M := univ.map fi
  have hMpos (e : E) (he : e ∈ M) : 0 < x e := by
    obtain ⟨a, _, rfl⟩ := mem_map.mp he
    exact hfpos a
  refine ⟨M, ⟨fun e he => hv e (hMpos e he), ?_⟩, hMpos⟩
  intro v hvW
  let a : W := ⟨v, hvW⟩
  have hinc (p : K'.edgeFinset) : fi p ∈ star g v ↔ a ∈ p.val := by
    have hh : fi p ∈ star g v ↔ (g (f p)).1 = v ∨ (g (f p)).2 = v := mem_filter_univ _
    rw [hh, or_congr eq_comm eq_comm, ← Sym2.mem_iff, hfeq, Sym2.mem_map]
    exact ⟨fun ⟨b, hb, hba⟩ => (Subtype.val_injective hba : b = a) ▸ hb,
      fun h => ⟨a, h, rfl⟩⟩
  have hm : M ∩ star g v = (univ.filter (fun p : K'.edgeFinset => a ∈ p.val)).map fi := by
    ext e
    simp only [M, mem_inter, mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (hinc p).mp hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, (hinc p).mpr hp⟩
  rw [hm, card_map]
  have hcard : (univ.filter (fun p : K'.edgeFinset => a ∈ p.val)).card =
      (K'.incidenceFinset a).card := by
    rw [← Fintype.card_coe (univ.filter (fun p : K'.edgeFinset => a ∈ p.val)),
      ← Fintype.card_coe (K'.incidenceFinset a)]
    apply Fintype.card_congr
    rw [incidenceFinset_eq_filter]
    exact ⟨fun p => ⟨p.val.val, mem_filter.mpr ⟨p.val.property, (mem_filter.mp p.property).2⟩⟩,
      fun p => ⟨⟨p.val, (mem_filter.mp p.property).1⟩, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp p.property).2⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [hcard, card_incidenceFinset_eq_degree]
  exact degree_eq_one_iff_existsUnique_adj.mpr ((Subgraph.isPerfectMatching_iff.mp hK) a)

private def shrink (U : Finset V) (r : V) (v : V) : V := if v ∈ U then v else r

private lemma tight_cut_contraction (g : E → V × V) (W U : Finset V) (r : V) (x : E → ℝ)
    (hx : Feasible g W x) (hU : U ⊆ W) (hr : r ∈ W \ U)
    (hodd : Odd (W \ U).card) (htight : weight (border g U) x = 1) :
    let g' := fun e => (shrink U r (g e).1, shrink U r (g e).2)
    let x' := fun e => if e ∈ inside g (W \ U) then 0 else x e
    Feasible g' (insert r U) x' := by
  intro g' x'
  have hrU : r ∉ U := (mem_sdiff.mp hr).2
  have hnon (e : E) : 0 ≤ x' e := by
    change 0 ≤ ite _ 0 (x e)
    split <;> first | exact le_rfl | exact hx.1 e
  have hz (e : E) (he : ¬ valid g' (insert r U) e) : x' e = 0 := by
    by_cases hv : valid g W e
    · have hcases : (g e).1 ∉ U ∧ (g e).2 ∉ U := by
        by_contra hn
        apply he
        unfold valid
        dsimp [g', shrink]
        by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U
        · simp [ha, hb, hv.2.2]
        · simp [ha, hb, (show (g e).1 ≠ r from fun h => hrU (h ▸ ha))]
        · simp [ha, hb, (show r ≠ (g e).2 from fun h => hrU (h.symm ▸ hb))]
        · exact (hn ⟨ha, hb⟩).elim
      simp [x', inside, hv.1, hv.2.1, hcases.1, hcases.2]
    · simp [x', hx.2.1 e hv]
  let pre := fun Q : Finset V => if r ∈ Q then Q.erase r ∪ (W \ U) else Q
  have hp (Q : Finset V) (hQ : Q ⊆ insert r U) :
      ∀ v ∈ W, v ∈ pre Q ↔ shrink U r v ∈ Q := by
    intro v hv
    by_cases h : r ∈ Q <;> by_cases hvU : v ∈ U
    · have hvr : v ≠ r := fun hv' => hrU (hv' ▸ hvU)
      simp [pre, shrink, h, hvU, hvr]
    · simp [pre, shrink, h, hvU, hv]
    · simp [pre, shrink, h, hvU]
    · have hnv : v ∉ Q := fun hvQ => by
        rcases mem_insert.mp (hQ hvQ) with rfl | hv'
        · exact h hvQ
        · exact hvU hv'
      simp [pre, shrink, h, hvU, hnv]
  have hborder (Q : Finset V) (hQ : Q ⊆ insert r U) :
      weight (border g' Q) x' = weight (border g (pre Q)) x := by
    simp only [weight, border, sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hv : valid g W e
    · have ha := hp Q hQ _ hv.1
      have hb := hp Q hQ _ hv.2.1
      change (if ¬ (shrink U r (g e).1 ∈ Q ↔ shrink U r (g e).2 ∈ Q) then x' e else 0)
        = if ¬ ((g e).1 ∈ pre Q ↔ (g e).2 ∈ pre Q) then x e else 0
      by_cases hi : e ∈ inside g (W \ U)
      · have hh := mem_filter.mp hi
        have h₁ := (mem_sdiff.mp hh.2.1).2
        have h₂ := (mem_sdiff.mp hh.2.2).2
        simp [ha, hb, shrink, h₁, h₂]
      · simp [ha, hb, x', hi]
    · simp [x', hx.2.1 e hv]
  refine ⟨hnon, hz, ?_, ?_⟩
  · intro v hv
    rw [← border_singleton_weight g' (insert r U) x' hz v,
      hborder {v} (singleton_subset_iff.mpr hv)]
    rcases mem_insert.mp hv with rfl | hvU
    · have hpre : pre {v} = W \ U := by simp [pre]
      rw [hpre, border_compl_weight g W U x hx.2.1, htight]
    · have hvne : r ≠ v := fun h => hrU (h.symm ▸ hvU)
      rw [show pre {v} = {v} by simp [pre, hvne], border_singleton_weight g W x hx.2.1]
      exact hx.2.2.1 v (hU hvU)
  · intro Q hQ ho
    rw [hborder Q hQ]
    have hQU : Q.erase r ⊆ U := by
      intro v hv
      exact (mem_insert.mp (hQ (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
    by_cases hrQ : r ∈ Q
    · rw [show pre Q = Q.erase r ∪ (W \ U) by simp [pre, hrQ]]
      apply hx.2.2.2 _ (union_subset (hQU.trans hU) sdiff_subset)
      rw [card_union_of_disjoint (disjoint_left.mpr fun v hv₁ hv₂ =>
        (mem_sdiff.mp hv₂).2 (hQU hv₁)), card_erase_of_mem hrQ, Nat.odd_iff]
      rw [Nat.odd_iff] at ho hodd
      have hpos := card_pos.mpr ⟨r, hrQ⟩
      omega
    · have hQU' : Q ⊆ U := erase_eq_of_notMem hrQ ▸ hQU
      simpa [pre, hrQ] using hx.2.2.2 Q (hQU'.trans hU) ho

private lemma positive_matching_combination (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (matchingPoints g W)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (M : ι → Finset E),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Matching g W (M i)) ∧
      ∀ e, (∑ i, w i * indicator (M i) e) = x e := by
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hz' (i : ι) : ∃ M, Matching g W M ∧ z i = indicator M := hz i
  choose M hM hzi using hz'
  let S := (univ : Finset ι).filter (fun i => 0 < w i)
  have hz₀ (i : ι) (hi : ¬ 0 < w i) : w i = 0 := le_antisymm (le_of_not_gt hi) (hw₀ i)
  refine ⟨S, inferInstance, fun i => w i.val, fun i => M i.val,
    fun i => (mem_filter.mp i.property).2, ?_, fun i => hM i.val, fun e => ?_⟩
  · rw [sum_coe_sort, show ∑ i ∈ S, w i = ∑ i, w i by
      simp only [S, sum_filter]; apply sum_congr rfl
      intro i _; by_cases hi : 0 < w i <;> simp [hi, hz₀ i], hw₁]
  · change (∑ i : S, (fun j => w j * indicator (M j) e) i.val) = x e
    rw [sum_coe_sort (s := S) (f := fun i => w i * indicator (M i) e),
      show ∑ i ∈ S, w i * indicator (M i) e = ∑ i, w i * indicator (M i) e by
      simp only [S, sum_filter]; apply sum_congr rfl
      intro i _; by_cases hi : 0 < w i <;> simp [hi, hz₀ i]]
    have h := congrFun hsum e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzi] using h

private lemma contracted_matching_edge (g : E → V × V) (W U : Finset V) (r : V) (M : Finset E)
    (hr : r ∈ W \ U)
    (hM : Matching (fun e => (shrink U r (g e).1, shrink U r (g e).2)) (insert r U) M)
    (hvalid : ∀ e ∈ M, valid g W e) :
    (∀ e ∈ M, e ∉ inside g (W \ U)) ∧
    (∃ e, M ∩ border g U = {e}) ∧
    (∀ v ∈ U, (M ∩ star g v).card = 1) := by
  have hno (e : E) (he : e ∈ M) : e ∉ inside g (W \ U) := by
    intro hi
    have h := (mem_filter.mp hi).2
    have hne := (hM.1 e he).2.2
    exact hne (by simp [shrink, (mem_sdiff.mp h.1).2, (mem_sdiff.mp h.2).2])
  let g' := fun e => (shrink U r (g e).1, shrink U r (g e).2)
  have hrU : r ∉ U := (mem_sdiff.mp hr).2
  have hrEq : M ∩ star g' r = M ∩ border g U := by
    ext e
    simp only [mem_inter, star, border, mem_filter, mem_univ, true_and, g', shrink]
    by_cases hm : e ∈ M
    · have he := hvalid e hm
      have h := hno e hm
      by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U
      · have ha' : (g e).1 ≠ r := fun t => hrU (t ▸ ha)
        have hb' : (g e).2 ≠ r := fun t => hrU (t ▸ hb)
        simp [hm, ha, hb, ha', hb']
      · simp [hm, ha, hb]
      · simp [hm, ha, hb]
      · exact (h (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨he.1, ha⟩,
          mem_sdiff.mpr ⟨he.2.1, hb⟩⟩)).elim
    · simp [hm]
  refine ⟨hno, card_eq_one.mp (hrEq ▸ hM.2 r (mem_insert_self _ _)), fun v hv => ?_⟩
  have hvne : r ≠ v := fun h => hrU (h.symm ▸ hv)
  have hs : star g' v = star g v := by
    ext e
    have h₁ : e ∈ star g' v ↔ (g' e).1 = v ∨ (g' e).2 = v := mem_filter_univ _
    have h₂ : e ∈ star g v ↔ (g e).1 = v ∨ (g e).2 = v := mem_filter_univ _
    rw [h₁, h₂]
    dsimp [g', shrink]
    by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
      simp [ha, hb, hvne] <;> aesop
  exact hs ▸ hM.2 v (mem_insert_of_mem hv)

private lemma glue_matchings (g : E → V × V) (W U : Finset V) (L R : Finset E)
    (hL : ∀ e ∈ L, valid g W e) (hR : ∀ e ∈ R, valid g W e)
    (hl : ∀ e ∈ L, e ∉ inside g (W \ U)) (hr : ∀ e ∈ R, e ∉ inside g U)
    (hcut : L ∩ border g U = R ∩ border g U)
    (hDl : ∀ v ∈ U, (L ∩ star g v).card = 1)
    (hDr : ∀ v ∈ W \ U, (R ∩ star g v).card = 1) :
    Matching g W (L ∪ R) := by
  refine ⟨fun e he => (mem_union.mp he).elim (hL e) (hR e), fun v hv => ?_⟩
  by_cases hvU : v ∈ U
  · suffices hh : (L ∪ R) ∩ star g v = L ∩ star g v by rw [hh]; exact hDl v hvU
    ext e
    simp only [mem_inter, mem_union]
    refine ⟨fun ⟨he, hs⟩ => ⟨he.elim id (fun heR => ?_), hs⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
    have hB : e ∈ border g U := by
      have hs' := (mem_filter.mp hs).2
      have hh := hr e heR
      simp only [border, mem_filter, mem_univ, true_and]
      simp only [inside, mem_filter, mem_univ, true_and] at hh
      rcases hs' with ha | hb
      · exact fun h => hh ⟨ha.symm ▸ hvU, h.mp (ha.symm ▸ hvU)⟩
      · exact fun h => hh ⟨h.mpr (hb.symm ▸ hvU), hb.symm ▸ hvU⟩
    exact (mem_inter.mp (hcut.symm ▸ mem_inter.mpr ⟨heR, hB⟩)).1
  · suffices hh : (L ∪ R) ∩ star g v = R ∩ star g v by
      rw [hh]; exact hDr v (mem_sdiff.mpr ⟨hv, hvU⟩)
    ext e
    simp only [mem_inter, mem_union]
    refine ⟨fun ⟨he, hs⟩ => ⟨he.elim (fun heL => ?_) id, hs⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩
    have hh := hl e heL
    have hval := hL e heL
    have hB : e ∈ border g U := by
      simp only [border, mem_filter, mem_univ, true_and]
      simp only [inside, mem_filter, mem_univ, true_and, mem_sdiff] at hh
      rcases (mem_filter.mp hs).2 with ha | hb
      · have hnot : (g e).1 ∉ U := ha.symm ▸ hvU
        exact fun h => hh ⟨⟨hval.1, hnot⟩, hval.2.1, fun ht => hnot (h.mpr ht)⟩
      · have hnot : (g e).2 ∉ U := hb.symm ▸ hvU
        exact fun h => hh ⟨⟨hval.1, fun ht => hnot (h.mp ht)⟩, hval.2.1, hnot⟩
    exact (mem_inter.mp (hcut ▸ mem_inter.mpr ⟨heL, hB⟩)).1

-- Couple the two distributions by their common marginal on the unique cut edge.
private lemma tight_cut_glue (g : E → V × V) (W U : Finset V) (l r : V) (x : E → ℝ)
    (hx : Feasible g W x) (hU : U ⊆ W) (hl : l ∈ U) (hr : r ∈ W \ U)
    (hleft : (fun e => if e ∈ inside g (W \ U) then 0 else x e) ∈
      convexHull ℝ (matchingPoints (fun e => (shrink U r (g e).1, shrink U r (g e).2))
        (insert r U)))
    (hright : (fun e => if e ∈ inside g U then 0 else x e) ∈
      convexHull ℝ (matchingPoints
        (fun e => (shrink (W \ U) l (g e).1, shrink (W \ U) l (g e).2))
        (insert l (W \ U)))) :
    x ∈ convexHull ℝ (matchingPoints g W) := by
  obtain ⟨ι, _, p, L, hp, hp₁, hL, hLE⟩ := positive_matching_combination _ _ _ hleft
  obtain ⟨κ, _, q, R, hq, hq₁, hR, hRE⟩ := positive_matching_combination _ _ _ hright
  have hlpos (i : ι) (e : E) (he : e ∈ L i) : 0 < x e := by
    have h := single_le_sum (s := (univ : Finset ι))
      (f := fun j => p j * indicator (L j) e)
      (fun j _ => mul_nonneg (hp j).le (by simp [indicator, apply_ite])) (mem_univ i)
    rw [hLE, show indicator (L i) e = 1 by simp [indicator, he], mul_one] at h
    split at h
    · exact (not_lt_of_ge h (hp i)).elim
    · exact (hp i).trans_le h
  have hrpos (j : κ) (e : E) (he : e ∈ R j) : 0 < x e := by
    have h := single_le_sum (s := (univ : Finset κ))
      (f := fun k => q k * indicator (R k) e)
      (fun k _ => mul_nonneg (hq k).le (by simp [indicator, apply_ite])) (mem_univ j)
    rw [hRE, show indicator (R j) e = 1 by simp [indicator, he], mul_one] at h
    split at h
    · exact (not_lt_of_ge h (hq j)).elim
    · exact (hq j).trans_le h
  have hv (e : E) (h : 0 < x e) : valid g W e := by
    by_contra hn
    exact h.ne' (hx.2.1 e hn)
  have hvL (i : ι) (e : E) (he : e ∈ L i) := hv e (hlpos i e he)
  have hvR (j : κ) (e : E) (he : e ∈ R j) := hv e (hrpos j e he)
  have hcomp : W \ (W \ U) = U := by ext v; simp; aesop
  have hLc (i : ι) := contracted_matching_edge g W U r (L i) hr (hL i) (hvL i)
  have hRc (j : κ) := contracted_matching_edge g W (W \ U) l (R j) (hcomp.symm ▸ hl)
    (hR j) (hvR j)
  have hRcut (j : κ) : R j ∩ border g (W \ U) = R j ∩ border g U := by
    ext e
    simp only [mem_inter, border, mem_filter, mem_univ, true_and]
    by_cases he : e ∈ R j
    · have h := hvR j e he
      by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
        simp [he, h.1, h.2.1, ha, hb]
    · simp [he]
  choose a ha using fun i => (hLc i).2.1
  choose b hb using fun j => (hRcut j).symm ▸ (hRc j).2.1
  have hamem (i : ι) : a i ∈ L i ∩ border g U := by rw [ha]; simp
  have hbmem (j : κ) : b j ∈ R j ∩ border g U := by rw [hb]; simp
  have ha_pos (i : ι) : 0 < x (a i) := hlpos i _ (mem_inter.mp (hamem i)).1
  have hb_pos (j : κ) : 0 < x (b j) := hrpos j _ (mem_inter.mp (hbmem j)).1
  have hnotin (e : E) (he : e ∈ border g U) :
      e ∉ inside g U ∧ e ∉ inside g (W \ U) := by
    have he' := (mem_filter.mp he).2
    constructor <;> intro hi
    · have hh := (mem_filter.mp hi).2
      exact he' (iff_of_true hh.1 hh.2)
    · have hh := (mem_filter.mp hi).2
      exact he' (iff_of_false (mem_sdiff.mp hh.1).2 (mem_sdiff.mp hh.2).2)
  have hma (e : E) (he : e ∈ border g U) : (∑ i, if a i = e then p i else 0) = x e := by
    calc
      _ = ∑ i, p i * indicator (L i) e := by
        apply sum_congr rfl
        intro i _
        have hm : e ∈ L i ↔ a i = e := by
          rw [show (a i = e) ↔ e = a i from eq_comm, ← mem_singleton, ← ha, mem_inter]
          exact ⟨fun h => ⟨h, he⟩, And.left⟩
        simp [indicator, hm, mul_ite]
      _ = x e := by rw [hLE, if_neg (hnotin e he).2]
  have hmb (e : E) (he : e ∈ border g U) : (∑ j, if b j = e then q j else 0) = x e := by
    calc
      _ = ∑ j, q j * indicator (R j) e := by
        apply sum_congr rfl
        intro j _
        have hm : e ∈ R j ↔ b j = e := by
          rw [show (b j = e) ↔ e = b j from eq_comm, ← mem_singleton, ← hb, mem_inter]
          exact ⟨fun h => ⟨h, he⟩, And.left⟩
        simp [indicator, hm, mul_ite]
      _ = x e := by rw [hRE, if_neg (hnotin e he).1]
  let w (i : ι) (j : κ) := if a i = b j then p i * q j / x (a i) else 0
  have hrow (i : ι) : (∑ j, w i j) = p i := by
    calc
      _ = p i / x (a i) * ∑ j, if b j = a i then q j else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        by_cases h : a i = b j <;> simp [w, h, eq_comm, mul_div_right_comm]
      _ = p i := by rw [hmb _ (mem_inter.mp (hamem i)).2]; field_simp [(ha_pos i).ne']
  have hcol (j : κ) : (∑ i, w i j) = q j := by
    calc
      _ = q j / x (b j) * ∑ i, if a i = b j then p i else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        by_cases h : a i = b j
        · simp [w, h, mul_div_right_comm]
          ring
        · simp [w, h]
      _ = q j := by rw [hma _ (mem_inter.mp (hbmem j)).2]; field_simp [(hb_pos j).ne']
  have hsum : (∑ i, ∑ j, w i j) = 1 := by simp [hrow, hp₁]
  have hex : ∃ i j, a i = b j := by
    by_contra hn
    push Not at hn
    simp [w, hn] at hsum
  obtain ⟨i₀, j₀, h₀⟩ := hex
  have hglue {i j} (h : a i = b j) : Matching g W (L i ∪ R j) :=
    glue_matchings g W U (L i) (R j) (hvL i) (hvR j) (hLc i).1
      (fun e he => hcomp ▸ (hRc j).1 e he) (by rw [ha, hb, h]) (hLc i).2.2 (hRc j).2.2
  let M (ij : ι × κ) :=
    if a ij.1 = b ij.2 then L ij.1 ∪ R ij.2 else L i₀ ∪ R j₀
  refine mem_convexHull_of_exists_fintype (fun ij : ι × κ => w ij.1 ij.2)
    (fun ij => indicator (M ij)) ?_ ?_ ?_ ?_
  · intro ij
    by_cases h : a ij.1 = b ij.2 <;> simp [w, h]
    exact div_nonneg (mul_nonneg (hp _).le (hq _).le) (hb_pos _).le
  · simpa only [Fintype.sum_prod_type] using hsum
  · intro ij
    refine ⟨M ij, ?_, rfl⟩
    by_cases h : a ij.1 = b ij.2
    · simpa [M, h] using hglue h
    · simpa [M, h] using hglue h₀
  · ext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    by_cases he : e ∈ inside g (W \ U)
    · calc
        _ = ∑ i, ∑ j, w i j * indicator (R j) e := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          by_cases h : a i = b j
          · have hn : e ∉ L i := fun hmem => (hLc i).1 e hmem he
            simp [M, h, indicator, hn]
          · simp [w, h]
        _ = ∑ j, q j * indicator (R j) e := by
          rw [sum_comm]
          simp only [← sum_mul, hcol]
        _ = x e := by
          rw [hRE, if_neg]
          intro hi
          exact (mem_sdiff.mp (mem_filter.mp he).2.1).2 (mem_filter.mp hi).2.1
    · calc
        _ = ∑ i, ∑ j, w i j * indicator (L i) e := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          by_cases h : a i = b j
          · have himp (hm : e ∈ R j) : e ∈ L i := by
              have hv' := hvR j e hm
              have hout : e ∉ inside g U := hcomp ▸ (hRc j).1 e hm
              have hB : e ∈ border g U := by
                simp only [border, mem_filter, mem_univ, true_and]
                intro heq
                by_cases he₁ : (g e).1 ∈ U
                · exact hout (mem_filter.mpr ⟨mem_univ _, he₁, heq.mp he₁⟩)
                · exact he (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hv'.1, he₁⟩,
                    mem_sdiff.mpr ⟨hv'.2.1, fun h₂ => he₁ (heq.mpr h₂)⟩⟩)
              have heq : L i ∩ border g U = R j ∩ border g U := by rw [ha, hb, h]
              exact (mem_inter.mp (heq.symm ▸ mem_inter.mpr ⟨hm, hB⟩)).1
            simp [M, h, indicator, or_iff_left_of_imp himp]
          · simp [w, h]
        _ = _ := by simp only [← sum_mul, hrow, hLE, if_neg he]

omit [DecidableEq E] in
private lemma feasible_even (g : E → V × V) (W : Finset V) {x : E → ℝ}
    (hx : Feasible g W x) : Even W.card := by
  by_contra hn
  have ho := hx.2.2.2 W Subset.rfl (Nat.not_even_iff_odd.mp hn)
  have hz : weight (border g W) x = 0 := by
    unfold weight
    apply sum_eq_zero
    intro e he
    apply hx.2.1 e
    intro hv
    exact (mem_filter.mp he).2 (iff_of_true hv.1 hv.2.1)
  linarith

private lemma odd_compl {W U : Finset V} (hU : U ⊆ W) (hW : Even W.card)
    (ho : Odd U.card) : Odd (W \ U).card := by
  rw [card_sdiff_of_subset hU, Nat.odd_iff]
  have hle := card_le_card hU
  rw [Nat.even_iff] at hW
  rw [Nat.odd_iff] at ho
  omega

-- When all nontrivial odd cuts are slack, extend the segment from a supported matching
-- through the fractional point. Extremality forces the two points to coincide.
private lemma extreme_of_slack [Fintype V] (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : x ∈ ({x | Feasible g W x} : Set (E → ℝ)).extremePoints ℝ)
    (hslack : ∀ U ⊆ W, Odd U.card → 1 < U.card → 1 < (W \ U).card →
      1 < weight (border g U) x) :
    x ∈ matchingPoints g W := by
  rw [mem_extremePoints_iff_left] at hx
  have hx' : Feasible g W x := hx.1
  obtain ⟨M, hM, hpos⟩ := exists_matching_of_feasible g W x hx'
  let m := indicator M
  have hm : Feasible g W m := matching_feasible g W M hM
  let z : ℝ → E → ℝ := fun t => (1 + t) • x + (-t) • m
  have hz0 : z 0 = x := by simp [z]
  have hcont : Continuous z := by unfold z; fun_prop
  have hzero (t : ℝ) (e : E) (he : ¬ valid g W e) : z t e = 0 := by
    change (1 + t) * x e + (-t) * m e = 0
    simp [hx'.2.1 e he, hm.2.1 e he]
  have hdeg (t : ℝ) (v : V) (hv : v ∈ W) : weight (star g v) (z t) = 1 := by
    simp only [z, weight_add, weight_smul, hx'.2.2.1 v hv, hm.2.2.1 v hv]
    ring
  have hcoord : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, 0 ≤ z t e := by
    suffices h : ∀ᶠ t : ℝ in 𝓝 0, ∀ e ∈ (univ : Finset E), 0 ≤ z t e by simpa using h
    apply (Filter.eventually_all_finset _).mpr
    intro e _
    by_cases h : x e = 0
    · have hnot : e ∉ M := fun he => (hpos e he).ne' h
      filter_upwards [] with t
      change 0 ≤ (1 + t) * x e + (-t) * m e
      simp [h, m, indicator, hnot]
    · have ht : 0 < z 0 e := by rw [hz0]; exact lt_of_le_of_ne (hx'.1 e) (Ne.symm h)
      exact (continuous_const.continuousAt.eventually_lt
        (((continuous_apply e).comp hcont).continuousAt) ht).mono
        (fun _ h => le_of_lt h)
  have hcut : ∀ᶠ t : ℝ in 𝓝 0, ∀ U ⊆ W, Odd U.card → 1 ≤ weight (border g U) (z t) := by
    suffices h : ∀ᶠ t : ℝ in 𝓝 0, ∀ U ∈ (univ : Finset (Finset V)), U ⊆ W →
        Odd U.card → 1 ≤ weight (border g U) (z t) by simpa using h
    apply (Filter.eventually_all_finset _).mpr
    intro U _
    by_cases h : U ⊆ W ∧ Odd U.card
    · have ho := odd_compl h.1 (feasible_even g W hx') h.2
      by_cases hs : 1 < U.card ∧ 1 < (W \ U).card
      · have ht : 1 < weight (border g U) (z 0) := by
          rw [hz0]; exact hslack U h.1 h.2 hs.1 hs.2
        filter_upwards [continuous_const.continuousAt.eventually_lt
          (((continuous_weight (border g U)).comp hcont).continuousAt) ht] with t ht _ _
        exact ht.le
      · filter_upwards [] with t _ _
        have hcase : U.card = 1 ∨ (W \ U).card = 1 := by
          have h₁ := h.2.pos
          have h₂ := ho.pos
          omega
        rcases hcase with h₁ | h₂
        · obtain ⟨v, rfl⟩ := card_eq_one.mp h₁
          rw [border_singleton_weight g W _ (hzero t), hdeg t v (h.1 (by simp))]
        · obtain ⟨v, hv⟩ := card_eq_one.mp h₂
          have hmem : v ∈ W \ U := by rw [hv]; simp
          rw [← border_compl_weight g W U _ (hzero t), hv,
            border_singleton_weight g W _ (hzero t), hdeg t v (mem_sdiff.mp hmem).1]
    · filter_upwards [] with _ h₁ h₂
      exact (h ⟨h₁, h₂⟩).elim
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, Feasible g W (z t) := by
    filter_upwards [hcoord, hcut] with t ha hb
    exact ⟨ha, hzero t, hdeg t, hb⟩
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  obtain ⟨t, ht, htε⟩ := exists_between hε
  have hzt : Feasible g W (z t) := hnear (by simpa [Real.dist_eq, abs_of_pos ht])
  have hp : 0 < 1 + t := by positivity
  have hseg : x ∈ openSegment ℝ m (z t) := by
    refine ⟨t / (1 + t), 1 / (1 + t), div_pos ht hp, div_pos one_pos hp, ?_, ?_⟩
    · field_simp
      ring
    · ext e
      change t / (1 + t) * m e + 1 / (1 + t) * ((1 + t) * x e + (-t) * m e) = x e
      field_simp
      ring
  exact ⟨M, hM, (hx.2 m hm (z t) hzt hseg).symm⟩

/-- Edmonds' perfect matching polytope theorem for a graph with labelled edges. -/
private theorem fractional_matching [Fintype V] (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : Feasible g W x) :
    x ∈ convexHull ℝ (matchingPoints g W) := by
  classical
  suffices h : ∀ (n : ℕ) (W : Finset V), W.card = n → ∀ g : E → V × V,
      {x | Feasible g W x} ⊆ convexHull ℝ (matchingPoints g W) from h W.card W rfl g hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hW g
    have hfin : (matchingPoints g W).Finite := by
      refine (Set.finite_range (indicator (E := E))).subset ?_
      rintro y ⟨M, _, rfl⟩
      exact ⟨M, rfl⟩
    rw [← closure_convexHull_extremePoints (feasible_compact g W) (feasible_convex g W)]
    apply closure_minimal _ (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    apply convexHull_min (𝕜 := ℝ) _ (convex_convexHull ℝ _)
    intro y hy
    by_cases hs : ∀ U ⊆ W, Odd U.card → 1 < U.card → 1 < (W \ U).card →
        1 < weight (border g U) y
    · exact subset_convexHull ℝ _ (extreme_of_slack g W y hy hs)
    · push Not at hs
      obtain ⟨U, hU, ho, hc, hcc, ht⟩ := hs
      have hfeas : Feasible g W y := hy.1
      have he := feasible_even g W hfeas
      have hco := odd_compl hU he ho
      have ht' := le_antisymm ht (hfeas.2.2.2 U hU ho)
      obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < U.card)
      obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < (W \ U).card)
      have hrU : r ∉ U := (mem_sdiff.mp hr).2
      have hlU : l ∉ W \ U := by simp [hl]
      have hh := card_sdiff_of_subset hU
      refine tight_cut_glue g W U l r y hfeas hU hl hr ?_ ?_
      · apply ih (insert r U).card (by rw [card_insert_of_notMem hrU]; omega) _ rfl
        exact tight_cut_contraction g W U r y hfeas hU hr hco ht'
      · apply ih (insert l (W \ U)).card (by rw [card_insert_of_notMem hlU]; omega) _ rfl
        have hcompl : W \ (W \ U) = U := by ext v; simp; aesop
        have hh' := tight_cut_contraction g W (W \ U) l y hfeas sdiff_subset
          (hcompl.symm ▸ hl) (hcompl.symm ▸ ho)
          ((border_compl_weight g W U y hfeas.2.1).trans ht')
        simpa only [Set.mem_ofPred_eq, hcompl] using hh'

omit [Fintype E] in
private lemma weight_expectation {ι : Type} [Fintype ι] (S : Finset E)
    (w : ι → ℝ) (M : ι → Finset E) :
    weight S (∑ i, w i • indicator (M i)) =
      ∑ i, w i * ((M i ∩ S).card : ℝ) := by
  simp only [weight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  exact weight_indicator S (M i)

private lemma choose_matching_of_convex_combination (g : E → V × V) (W : Finset V)
    (x : E → ℝ) (C : Finset E) (hx : x ∈ convexHull ℝ (matchingPoints g W)) :
    ∃ M, Matching g W M ∧ ((M ∩ C).card : ℝ) ≤ weight C x ∧
      ∀ U ⊆ W, Odd U.card → weight (border g U) x = 1 →
        (M ∩ border g U).card = 1 := by
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hz' (i : ι) : ∃ M, Matching g W M ∧ z i = indicator M := hz i
  choose M hM hzi using hz'
  simp_rw [hzi] at hsum
  have havg (S : Finset E) :
      weight S x = ∑ i, w i * ((M i ∩ S).card : ℝ) := by
    rw [← hsum, weight_expectation]
  have hsome : ∃ i, 0 < w i := by
    by_contra hn
    push Not at hn
    have hzero (i : ι) : w i = 0 := le_antisymm (hn i) (hw₀ i)
    simp [hzero] at hw₁
  have hsmall : ∃ i, 0 < w i ∧ ((M i ∩ C).card : ℝ) ≤ weight C x := by
    by_contra hn
    push Not at hn
    obtain ⟨k, hk⟩ := hsome
    have hb (i : ι) : w i * weight C x ≤ w i * ((M i ∩ C).card : ℝ) := by
      rcases (hw₀ i).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hn i h).le (hw₀ i)
    have hlt : ∑ i, w i * weight C x < ∑ i, w i * ((M i ∩ C).card : ℝ) :=
      sum_lt_sum (fun i _ => hb i)
        ⟨k, mem_univ _, mul_lt_mul_of_pos_left (hn k hk) hk⟩
    rw [← sum_mul, hw₁, one_mul, ← havg] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨k, hk, hkC⟩ := hsmall
  refine ⟨M k, hM k, hkC, fun U hU hodd ht => ?_⟩
  have hbound (i : ι) : 1 ≤ ((M i ∩ border g U).card : ℝ) := by
    simpa [weight_indicator] using (matching_feasible g W (M i) (hM i)).2.2.2 U hU hodd
  have hle : ((M k ∩ border g U).card : ℝ) ≤ 1 := by
    by_contra hn
    have hlt : ∑ i, w i < ∑ i, w i * ((M i ∩ border g U).card : ℝ) :=
      sum_lt_sum (fun i _ => by simpa using mul_le_mul_of_nonneg_left (hbound i) (hw₀ i))
        ⟨k, mem_univ _, by simpa using mul_lt_mul_of_pos_left (lt_of_not_ge hn) hk⟩
    rw [hw₁, ← havg, ht] at hlt
    exact (lt_irrefl _ hlt)
  exact_mod_cast le_antisymm hle (hbound k)

end Fractional

section Ports

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def port (g : E → V × V) (p : E × Bool) : V :=
  if p.2 then (g p.1).2 else (g p.1).1

private def external (E : Type) (e : E) : (E × Bool) × (E × Bool) := ((e, false), (e, true))

private def internal (r : Equiv.Perm (E × Bool)) (p : E × Bool) :
    (E × Bool) × (E × Bool) := (p, r p)

private abbrev expanded (r : Equiv.Perm (E × Bool)) :
    E ⊕ (E × Bool) → (E × Bool) × (E × Bool) := Sum.elim (external E) (internal r)

private def liftPorts (g : E → V × V) (U : Finset V) : Finset (E × Bool) :=
  univ.filter (fun p => port g p ∈ U)

private lemma external_star (p : E × Bool) : star (external E) p = {p.1} := by
  obtain ⟨e, b⟩ := p
  cases b <;> ext f <;> simp [star, external]

private lemma internal_star (r : Equiv.Perm (E × Bool)) (p : E × Bool) :
    star (internal r) p = {p, r.symm p} := by
  ext q
  have h : q ∈ star (internal r) p ↔ q = p ∨ r q = p := mem_filter_univ _
  rw [h, mem_insert, mem_singleton]
  exact or_congr Iff.rfl r.eq_symm_apply.symm

private lemma border_expanded_left (r : Equiv.Perm (E × Bool)) (Q : Finset (E × Bool)) :
    (border (expanded r) Q).toLeft = border (external E) Q := by
  ext e
  simp only [mem_toLeft, border, mem_filter, mem_univ, true_and]
  rfl

private lemma border_expanded_right (r : Equiv.Perm (E × Bool)) (Q : Finset (E × Bool)) :
    (border (expanded r) Q).toRight = border (internal r) Q := by
  ext e
  simp only [mem_toRight, border, mem_filter, mem_univ, true_and]
  rfl

omit [Fintype V] in
private lemma border_external_lift (g : E → V × V) (U : Finset V) :
    border (external E) (liftPorts g U) = border g U := by
  ext e
  have h₁ : e ∈ border (external E) (liftPorts g U) ↔
      ¬ ((e, false) ∈ liftPorts g U ↔ (e, true) ∈ liftPorts g U) := mem_filter_univ _
  have h₂ : e ∈ border g U ↔ ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) := mem_filter_univ _
  have h₃ : (e, false) ∈ liftPorts g U ↔ (g e).1 ∈ U := by
    exact mem_filter_univ _
  have h₄ : (e, true) ∈ liftPorts g U ↔ (g e).2 ∈ U := by
    exact mem_filter_univ _
  rw [h₁, h₂, h₃, h₄]

omit [Fintype V] in
private lemma border_internal_lift (g : E → V × V) (r : Equiv.Perm (E × Bool))
    (hr : ∀ p, port g (r p) = port g p) (U : Finset V) :
    border (internal r) (liftPorts g U) = ∅ := by
  ext e
  simp [border, internal, liftPorts, hr]

private lemma sum_stars_card {P L : Type} [DecidableEq P] [Fintype L]
    (g : L → P × P) (U : Finset P) (h : ∀ e, (g e).1 ≠ (g e).2) :
    ∑ v ∈ U, (star g v).card = 2 * (inside g U).card + (border g U).card := by
  have hr := sum_stars g U (fun _ => 1) (fun e he => (h e he).elim)
  simp only [weight, sum_const, nsmul_eq_mul, mul_one] at hr
  exact_mod_cast hr

private lemma external_border_parity (Q : Finset (E × Bool)) :
    Q.card % 2 = (border (external E) Q).card % 2 := by
  have h := sum_stars_card (external E) Q (by simp [external])
  simp [external_star] at h
  omega

private lemma internal_border_even (r : Equiv.Perm (E × Bool)) (Q : Finset (E × Bool))
    (hr : ∀ p, r p ≠ p) : Even (border (internal r) Q).card := by
  have h := sum_stars_card (internal r) Q (fun p => (hr p).symm)
  have hs (p) : (star (internal r) p).card = 2 := by
    rw [internal_star, card_insert_of_notMem]
    · simp
    · simpa using fun hp : p = r.symm p => hr p (by rw [hp, r.apply_symm_apply, ← hp])
  simp only [hs, sum_const, smul_eq_mul] at h
  rw [Nat.even_iff]
  omega

omit [Fintype V] in
private lemma expanded_feasible (g : E → V × V) (r : Equiv.Perm (E × Bool))
    (hfix : ∀ p, r p ≠ p)
    (horbit : ∀ p q, port g p = port g q → ∃ n : ℕ, (r ^ n) p = q)
    (hbridge : ∀ U : Finset V, (border g U).card ≠ 1) :
    Feasible (expanded r) univ (fun _ => (1 / 3 : ℝ)) := by
  refine ⟨fun _ => by norm_num, fun e he => ?_, fun p _ => ?_, fun Q _ ho => ?_⟩
  · exfalso
    apply he
    cases e with
    | inl e => simp [valid, expanded, external]
    | inr p => simpa [valid, expanded, internal] using (hfix p).symm
  · have hs : (star (expanded r) p).card = 3 := by
      rw [← card_toLeft_add_card_toRight]
      have h₁ : (star (expanded r) p).toLeft = star (external E) p := by
        ext e
        simp only [mem_toLeft, star, mem_filter, mem_univ, true_and]
        rfl
      have h₂ : (star (expanded r) p).toRight = star (internal r) p := by
        ext e
        simp only [mem_toRight, star, mem_filter, mem_univ, true_and]
        rfl
      have hn : p ≠ r.symm p := fun hp => hfix p ((congrArg r hp).trans (r.apply_symm_apply p))
      simp [h₁, h₂, external_star, internal_star, hn]
    simp [weight, hs]
  · have hpar := external_border_parity Q
    rw [Nat.odd_iff] at ho
    have hpos : 1 ≤ (border (external E) Q).card := by omega
    have he := internal_border_even r Q hfix
    have htot : 3 ≤ (border (expanded r) Q).card := by
      rw [← card_toLeft_add_card_toRight, border_expanded_left, border_expanded_right]
      by_cases hz : (border (internal r) Q).card = 0
      · have hstep (p : E × Bool) : p ∈ Q ↔ r p ∈ Q := by
          by_contra hn
          have hm : p ∈ border (internal r) Q := mem_filter.mpr ⟨mem_univ _, hn⟩
          exact (card_pos.mpr ⟨p, hm⟩).ne' hz
        have hiter (n : ℕ) (p : E × Bool) : p ∈ Q ↔ (r ^ n) p ∈ Q := by
          induction n with
          | zero => simp
          | succ n ih =>
            simpa [pow_succ', Equiv.Perm.mul_apply] using ih.trans (hstep ((r ^ n) p))
        have hQ : Q = liftPorts g (Q.image (port g)) := by
          ext p
          simp only [liftPorts, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · exact fun hp => ⟨p, hp, rfl⟩
          · rintro ⟨q, hq, heq⟩
            obtain ⟨n, hn⟩ := horbit q p heq
            exact hn ▸ (hiter n q).mp hq
        have hne : (border (external E) Q).card ≠ 1 := by
          rw [hQ, border_external_lift]
          exact hbridge _
        omega
      · rw [Nat.even_iff] at he
        omega
    simp only [weight, sum_const, nsmul_eq_mul]
    have hreal : (3 : ℝ) ≤ ((border (expanded r) Q).card : ℝ) := by exact_mod_cast htot
    linarith

omit [Fintype V] in
private lemma exists_rotation (g : E → V × V) (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hbridge : ∀ U : Finset V, (border g U).card ≠ 1) :
    ∃ r : Equiv.Perm (E × Bool), (∀ p, port g (r p) = port g p) ∧ (∀ p, r p ≠ p) ∧
      ∀ p q, port g p = port g q → ∃ n : ℕ, (r ^ n) p = q := by
  let F (v : V) := {p : E × Bool // port g p = v}
  let c (v : V) : F v ≃ Fin (Fintype.card (F v)) := Fintype.equivFin _
  let rot (v : V) : Equiv.Perm (F v) := (c v).symm.permCongr (finRotate (Fintype.card (F v)))
  let r := (Equiv.sigmaFiberEquiv (port g)).permCongr (Equiv.Perm.sigmaCongrRight rot)
  have hr (v : V) (p : F v) : r p.val = (rot v p).val := by
    rcases p with ⟨p, hp⟩
    change port g p = v at hp
    subst v
    rfl
  have hcard (v : V) (p : F v) : 2 ≤ Fintype.card (F v) := by
    have hpos : 0 < Fintype.card (F v) := Fintype.card_pos_iff.mpr ⟨p⟩
    have hQ : (liftPorts g {v}).card = Fintype.card (F v) := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (by intro q; simp [liftPorts])
    have h := sum_stars_card (external E) (liftPorts g {v}) (by simp [external])
    have hi : inside (external E) (liftPorts g {v}) = ∅ := by
      ext e
      have hn : ¬ ((g e).1 = v ∧ (g e).2 = v) :=
        fun he => hloop e (he.1.trans he.2.symm)
      simp [inside, external, liftPorts, port, hn]
    simp [external_star, hi, border_external_lift, hQ] at h
    have hn := hbridge {v}
    omega
  have hfix (v : V) (p : F v) : finRotate (Fintype.card (F v)) (c v p) ≠ c v p := by
    have hm : c v p ∈ (finRotate (Fintype.card (F v))).support := by
      rw [support_finRotate_of_le (hcard v p)]
      exact mem_univ _
    simpa only [Equiv.Perm.mem_support] using hm
  have hcomm (v : V) (p : F v) : c v (rot v p) = finRotate (Fintype.card (F v)) (c v p) := by
    simp [rot]
  refine ⟨r, fun p => ?_, fun p => ?_, fun p q hpq => ?_⟩
  · let p' : F (port g p) := ⟨p, rfl⟩
    exact (congrArg (port g) (hr _ p')).trans (rot _ p').property
  · let p' : F (port g p) := ⟨p, rfl⟩
    intro hp
    have he : rot (port g p) p' = p' := Subtype.ext ((hr _ p').symm.trans hp)
    exact hfix _ p' ((hcomm _ p').symm.trans (congrArg (c _) he))
  · let v := port g p
    let p' : F v := ⟨p, rfl⟩
    let q' : F v := ⟨q, hpq.symm⟩
    obtain ⟨n, hn⟩ := (isCycle_finRotate_of_le (hcard v p')).exists_pow_eq
      (hfix v p') (hfix v q')
    have hpow (k : ℕ) :
        ∀ a : F v, (r ^ k) a.val =
          ((c v).symm ((finRotate (Fintype.card (F v)) ^ k) (c v a))).val := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro a
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hr]
        simp [pow_succ', Equiv.Perm.mul_apply, rot]
    refine ⟨n, ?_⟩
    have hp := hpow n p'
    rw [hn, Equiv.symm_apply_apply] at hp
    exact hp

omit [Fintype V] in
private theorem projected_matching (g : E → V × V)
    (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hbridge : ∀ U : Finset V, (border g U).card ≠ 1)
    (hfrac : ∀ (r : Equiv.Perm (E × Bool)),
      Feasible (expanded r) univ (fun _ => (1 / 3 : ℝ)) →
      (fun _ => (1 / 3 : ℝ)) ∈ convexHull ℝ (matchingPoints (expanded r) univ)) :
    ∃ J : Finset E, (∀ v, (J ∩ star g v).card % 2 = (star g v).card % 2) ∧
      3 * J.card ≤ Fintype.card E ∧
      ∀ U : Finset V, (border g U).card = 3 → (J ∩ border g U).card = 1 := by
  obtain ⟨r, hr, hfix, horbit⟩ := exists_rotation g hloop hbridge
  let C : Finset (E ⊕ (E × Bool)) := univ.map Function.Embedding.inl
  obtain ⟨M, hM, hsmall, htight⟩ := choose_matching_of_convex_combination (expanded r) univ
    (fun _ => (1 / 3 : ℝ)) C (hfrac r (expanded_feasible g r hfix horbit hbridge))
  have hweight (S : Finset (E ⊕ (E × Bool))) :
      weight S (fun _ => (1 / 3 : ℝ)) = S.card / 3 := by
    simp [weight, div_eq_mul_inv]
  have hc : (M ∩ C).card = M.toLeft.card := by
    rw [← card_toLeft_add_card_toRight, toLeft_inter, toRight_inter]
    have h₁ : C.toLeft = univ := by ext e; simp [C, mem_toLeft]
    have h₂ : C.toRight = ∅ := by ext e; simp [C, mem_toRight]
    simp [h₁, h₂]
  rw [hc, hweight, show C.card = Fintype.card E by simp [C]] at hsmall
  have hsize : 3 * M.toLeft.card ≤ Fintype.card E := by
    exact_mod_cast (show (3 : ℝ) * M.toLeft.card ≤ Fintype.card E by linarith)
  have hcut (U : Finset V) :
      (border (expanded r) (liftPorts g U)).card = (border g U).card := by
    rw [← card_toLeft_add_card_toRight, border_expanded_left, border_expanded_right,
      border_external_lift, border_internal_lift g r hr]
    simp
  have hproj (U : Finset V) :
      (M ∩ border (expanded r) (liftPorts g U)).card = (M.toLeft ∩ border g U).card := by
    rw [← card_toLeft_add_card_toRight, toLeft_inter, toRight_inter, border_expanded_left,
      border_expanded_right, border_external_lift, border_internal_lift g r hr]
    simp
  have hpar (U : Finset V) : (liftPorts g U).card % 2 = (border g U).card % 2 := by
    simpa only [border_external_lift] using external_border_parity (liftPorts g U)
  refine ⟨M.toLeft, fun v => ?_, hsize, fun U hU => ?_⟩
  · have hs : border g {v} = star g v := by
      ext e
      simp only [border, star, mem_filter, mem_univ, true_and, mem_singleton]
      by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v
      · exact (hloop e (h₁.trans h₂.symm)).elim
      all_goals simp [h₁, h₂]
    have h := matching_border (expanded r) univ M hM (liftPorts g {v}) (subset_univ _)
    rw [hproj, hpar, hs] at h
    exact h.symm
  · have ho : Odd (liftPorts g U).card := by rw [Nat.odd_iff, hpar, hU]
    have hw : weight (border (expanded r) (liftPorts g U)) (fun _ => (1 / 3 : ℝ)) = 1 := by
      rw [hweight, hcut, hU]
      norm_num
    exact hproj U ▸ htight (liftPorts g U) (subset_univ _) ho hw

end Ports

-- The complement of a parity-preserving join has the required vertex degrees.
private theorem target_of_join
    (hjoin : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBridgeless →
      ∃ J : Finset (Sym2 V), J ⊆ G.edgeFinset ∧
        (∀ v, (J.filter (v ∈ ·)).card % 2 = (G.edgeFinset.filter (v ∈ ·)).card % 2) ∧
        3 * J.card ≤ G.edgeFinset.card ∧
        ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
          (J.filter (crosses U)).card = 1) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBridgeless →
      ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
        (∀ v, Even (A.filter (v ∈ ·)).card) ∧
        2 * G.edgeFinset.card ≤ 3 * A.card ∧
        ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
          (A.filter (crosses U)).Nonempty := by
  intro V _ _ G _ hG
  obtain ⟨J, hJ, hpar, hcard, hcuts⟩ := hjoin V G hG
  have hdiff (p : Sym2 V → Prop) [DecidablePred p] :
      ((G.edgeFinset \ J).filter p).card =
        (G.edgeFinset.filter p).card - (J.filter p).card := by
    rw [show (G.edgeFinset \ J).filter p = (G.edgeFinset.filter p) \ (J.filter p) by
      ext e
      simp only [mem_filter, mem_sdiff]
      tauto,
      card_sdiff_of_subset (filter_subset_filter p hJ)]
  refine ⟨G.edgeFinset \ J, sdiff_subset, fun v => ?_, ?_, fun U hU => ?_⟩
  · rw [hdiff, Nat.even_iff]
    have hp := hpar v
    have hle := card_le_card (filter_subset_filter (v ∈ ·) hJ)
    omega
  · rw [card_sdiff_of_subset hJ]
    omega
  · apply card_pos.mp
    rw [hdiff, hU, hcuts U hU]
    decide

private def FractionalMatchingHull : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (W : Finset V) (x : E → ℝ),
    Feasible g W x → x ∈ convexHull ℝ (matchingPoints g W)

private theorem target_of_fractional_matching (hfrac : FractionalMatchingHull) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBridgeless →
      ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
        (∀ v, Even (A.filter (v ∈ ·)).card) ∧
        2 * G.edgeFinset.card ≤ 3 * A.card ∧
        ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
          (A.filter (crosses U)).Nonempty := by
  apply target_of_join
  intro V _ _ G _ hG
  let E := ↥G.edgeFinset
  have hg (e : E) : ∃ z : V × V, s(z.1, z.2) = e.val := Sym2.mk_surjective e.val
  choose g hrep using hg
  let excl : E ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  have hall : (univ : Finset E).map excl = G.edgeFinset := by
    ext e
    exact ⟨fun h => by obtain ⟨a, _, rfl⟩ := mem_map.mp h; exact a.property,
      fun h => mem_map.mpr ⟨⟨e, h⟩, mem_univ _, rfl⟩⟩
  have hloop (e : E) : (g e).1 ≠ (g e).2 := by
    have he := G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp e.property)
    rw [← hrep e, Sym2.mk_isDiag_iff] at he
    exact he
  have hcross (U : Finset V) (e : E) : e ∈ border g U ↔ crosses U (excl e) := by
    change e ∈ border g U ↔ crosses U e.val
    rw [← hrep e, crosses_mk]
    simp only [border, mem_filter, mem_univ, true_and]
    tauto
  have hstar (v : V) (e : E) : e ∈ star g v ↔ v ∈ excl e := by
    change e ∈ star g v ↔ v ∈ e.val
    rw [← hrep e]
    simp only [star, mem_filter, mem_univ, true_and, Sym2.mem_iff]
    exact or_congr eq_comm eq_comm
  have hcard {F : Finset E} {C : Finset E} {p : Sym2 V → Prop} [DecidablePred p]
      (hp : ∀ e, e ∈ C ↔ p (excl e)) : ((F.map excl).filter p).card = (F ∩ C).card := by
    rw [show (F.map excl).filter p = (F ∩ C).map excl by
      ext e
      simp only [mem_filter, mem_map, mem_inter]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, h⟩
        exact ⟨a, ⟨ha, (hp a).mpr h⟩, rfl⟩
      · rintro ⟨a, ⟨ha, h⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, (hp a).mp h⟩, card_map]
  have hb (U : Finset V) : (border g U).card ≠ 1 := by
    have hc := hcard (F := univ) (hcross U)
    rw [hall, univ_inter] at hc
    exact hc ▸ cut_card_ne_one hG U
  obtain ⟨J, hpar, hsize, hcuts⟩ := projected_matching g hloop hb (fun _ hx => hfrac _ _ _ _ _ hx)
  refine ⟨J.map excl, hall ▸ map_subset_map.mpr (subset_univ _), fun v => ?_, ?_, fun U hU => ?_⟩
  · have hs := hcard (F := univ) (p := fun e => v ∈ e) (hstar v)
    have h := (congrArg (fun S : Finset (Sym2 V) => (S.filter (v ∈ ·)).card) hall).symm.trans hs
    rw [univ_inter] at h
    rw [hcard (p := fun e => v ∈ e) (hstar v), h]
    exact hpar v
  · rw [card_map]
    change 3 * J.card ≤ Fintype.card ↥G.edgeFinset at hsize
    rwa [Fintype.card_coe] at hsize
  · rw [hcard (hcross U)]
    apply hcuts
    rwa [← hall, hcard (hcross U), univ_inter] at hU

theorem target :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBridgeless →
      ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
        (∀ v, Even (A.filter (v ∈ ·)).card) ∧
        2 * G.edgeFinset.card ≤ 3 * A.card ∧
        ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
          (A.filter (crosses U)).Nonempty :=
  target_of_fractional_matching (fun _ _ _ _ _ _ g W x hx => fractional_matching g W x hx)

end BJJH1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1.H1 := BJJH1.target
