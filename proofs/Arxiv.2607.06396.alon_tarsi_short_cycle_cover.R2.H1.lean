-- Credit: @longvvy
import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2
import Mathlib

/-!
# Shu–Zhang (2005) 6/5 Short Cycle Cover Bound for 5-Odd-Edge-Connected Graphs
-/

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace ShuZhang

noncomputable section

/- ### Part 1: Veblen's Theorem for Simple Graphs -/

private lemma degree_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {x y : V} (hxy : H.Adj x y) (z : V) :
    ((H.deleteEdges {s(x, y)}).degree z + (if z = x then 1 else 0) + (if z = y then 1 else 0)) % 2 =
      H.degree z % 2 := by
  have hne : x ≠ y := hxy.ne
  have hnf : (H.deleteEdges {s(x, y)}).neighborFinset z =
      if z = x then (H.neighborFinset x).erase y
      else if z = y then (H.neighborFinset y).erase x
      else H.neighborFinset z := by
    by_cases hzx : z = x
    · subst hzx; rw [if_pos rfl]
      ext w
      simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨hadj, hneq⟩
        exact ⟨fun hw => hneq (by rw [hw]), hadj⟩
      · rintro ⟨hw, hadj⟩
        refine ⟨hadj, fun h => ?_⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hw h2
        · exact hne h1
    · rw [if_neg hzx]
      by_cases hzy : z = y
      · subst hzy; rw [if_pos rfl]
        ext w
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase, ne_eq]
        constructor
        · rintro ⟨hadj, hneq⟩
          exact ⟨fun hw => hneq (by rw [hw, Sym2.eq_swap]), hadj⟩
        · rintro ⟨hw, hadj⟩
          refine ⟨hadj, fun h => ?_⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hne h1.symm
          · exact hw h2
      · rw [if_neg hzy]
        ext w
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff]
        constructor
        · exact fun h => h.1
        · intro hadj
          refine ⟨hadj, fun h => ?_⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hzx h1
          · exact hzy h1
  rw [← card_neighborFinset_eq_degree, hnf]
  by_cases hzx : z = x
  · subst hzx
    have hmem : y ∈ H.neighborFinset z := (H.mem_neighborFinset z y).mpr hxy
    have hcard := Finset.card_erase_add_one hmem
    rw [if_pos rfl, if_pos rfl, if_neg hne, card_neighborFinset_eq_degree] at *
    omega
  · by_cases hzy : z = y
    · subst hzy
      have hmem : x ∈ H.neighborFinset z := (H.mem_neighborFinset z x).mpr hxy.symm
      have hcard := Finset.card_erase_add_one hmem
      rw [if_neg hzx, if_pos rfl, if_neg hzx, if_pos rfl, card_neighborFinset_eq_degree] at *
      omega
    · rw [if_neg hzx, if_neg hzy, if_neg hzx, if_neg hzy, card_neighborFinset_eq_degree]
      omega

private lemma degree_eq_of_eq {V : Type*} [Fintype V] {H₁ H₂ : SimpleGraph V}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (h : H₁ = H₂) (v : V) :
    H₁.degree v = H₂.degree v := by
  subst h
  simp only [SimpleGraph.degree]
  congr 1
  ext x
  simp

private lemma degree_deleteEdges_walk {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (n : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] {x y : V} (w : H.Walk x y),
      w.length = n → w.edges.Nodup → ∀ z : V,
      ((H.deleteEdges {e | e ∈ w.edges}).degree z +
        (if z = x then 1 else 0) + (if z = y then 1 else 0)) % 2 = H.degree z % 2 := by
  intro n
  induction n with
  | zero =>
    intro H _ x y w hlen _ z
    cases w with
    | nil =>
      have hEq : H.deleteEdges {e | e ∈ (Walk.nil (G := H) (u := x)).edges} = H := by
        ext a b; simp
      rw [degree_eq_of_eq hEq z]
      split_ifs <;> omega
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro H _ x y w hlen hnodup z
    cases w with
    | nil => simp at hlen
    | @cons _ b _ hab p =>
      simp only [Walk.length_cons, Nat.succ.injEq] at hlen
      rw [Walk.edges_cons, List.nodup_cons] at hnodup
      obtain ⟨hnotmem, hnodup'⟩ := hnodup
      let H1 : SimpleGraph V := H.deleteEdges {s(x, b)}
      have hdel_eq : H.deleteEdges {e | e ∈ (Walk.cons hab p).edges} =
          H1.deleteEdges {e | e ∈ p.edges} := by
        ext u v
        simp only [H1, deleteEdges_adj, Set.mem_ofPred_eq, Walk.edges_cons, List.mem_cons,
          Set.mem_singleton_iff]
        tauto
      let p1 : H1.Walk b y := p.transfer H1 (fun e he => by
        have hed := p.edges_subset_edgeSet he
        simp only [H1, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨hed, fun h => hnotmem (h ▸ he)⟩)
      have hp1_e : p1.edges = p.edges := Walk.edges_transfer _ _
      have hp1_len : p1.length = n := by rw [Walk.length_transfer]; exact hlen
      have hih := ih H1 p1 hp1_len (by rwa [hp1_e]) z
      have hdeg_eq : (H.deleteEdges {e | e ∈ (Walk.cons hab p).edges}).degree z =
          (H1.deleteEdges {e | e ∈ p1.edges}).degree z :=
        degree_eq_of_eq (by rw [hdel_eq, hp1_e]) z
      have hstep := degree_deleteEdges_singleton H hab z
      have hH1_deg : H1.degree z = (H.deleteEdges {s(x, b)}).degree z :=
        degree_eq_of_eq rfl z
      rw [hdeg_eq]
      have hH1_mod : H1.degree z % 2 = (H.deleteEdges {s(x, b)}).degree z % 2 := by rw [hH1_deg]
      split_ifs at hih hstep ⊢ <;> omega

private lemma exists_cycle_of_even_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (heven : ∀ v : V, Even (H.degree v))
    (hne : H.edgeFinset.Nonempty) :
    Nonempty (Cycle H) := by
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k =>
    ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ p.length = k
  have hS_ne : S.Nonempty := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := Sym2.ind (fun x y => ⟨x, y, rfl⟩) e
    have hab : H.Adj a b := mem_edgeFinset.mp he
    have hle : 1 < Fintype.card V + 1 := by
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
      omega
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle,
      a, b, Walk.cons hab Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), rfl⟩⟩
  let k := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨a, b, p, hp_path, hp_len⟩ := (Finset.mem_filter.mp hk_mem).2
  have hk_pos : 1 ≤ k := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨x, y, rfl⟩ : ∃ x y, e = s(x, y) := Sym2.ind (fun u v => ⟨u, v, rfl⟩) e
    have hxy : H.Adj x y := mem_edgeFinset.mp he
    have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Fintype.card_pos_iff.mpr ⟨x⟩; omega),
      x, y, Walk.cons hxy Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hxy.ne]), rfl⟩
    exact Finset.le_max' S 1 h1_mem
  cases p with
  | nil => simp at hp_len; omega
  | @cons _ c _ hac q =>
    have hdeg_pos : 1 ≤ H.degree a := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨c, (H.mem_neighborFinset a c).mpr hac⟩
    have hdeg_ge2 : 2 ≤ H.degree a := by
      obtain ⟨t, ht⟩ := heven a
      omega
    have hne_other : ((H.neighborFinset a).erase c).Nonempty := by
      rw [← Finset.card_pos]
      have hmem : c ∈ H.neighborFinset a := (H.mem_neighborFinset a c).mpr hac
      have := Finset.card_erase_add_one hmem
      rw [card_neighborFinset_eq_degree] at this
      omega
    obtain ⟨w, hw_mem⟩ := hne_other
    rw [Finset.mem_erase, mem_neighborFinset] at hw_mem
    obtain ⟨hwc, haw⟩ := hw_mem
    have hw_supp : w ∈ (Walk.cons hac q).support := by
      by_contra hnot
      let p' : H.Walk w b := Walk.cons haw.symm (Walk.cons hac q)
      have hp'_path : p'.IsPath := Walk.IsPath.cons hp_path hnot
      have hp'_len : p'.length = k + 1 := by simp [p', hp_len]
      have hlen_lt : k + 1 < Fintype.card V + 1 := by
        have hcard : p'.support.length ≤ Fintype.card V :=
          List.Nodup.length_le_card hp'_path.support_nodup
        rw [Walk.length_support] at hcard
        omega
      have hmem' : k + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen_lt, w, b, p', hp'_path, hp'_len⟩
      have hle := Finset.le_max' S (k + 1) hmem'
      omega
    have hw_ne_a : w ≠ a := haw.ne.symm
    have hw_q : w ∈ q.support := by
      rw [Walk.support_cons, List.mem_cons] at hw_supp
      exact hw_supp.resolve_left hw_ne_a
    let r0 : H.Walk c w := q.takeUntil w hw_q
    let r : H.Walk a w := Walk.cons hac r0
    have hq_path : q.IsPath := hp_path.of_cons
    have hr0_path : r0.IsPath := hq_path.takeUntil hw_q
    have ha_not_q : a ∉ q.support := by
      have hnod := hp_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnod
      exact hnod.1
    have ha_not_r0 : a ∉ r0.support := fun h =>
      ha_not_q (Walk.support_takeUntil_subset_support q hw_q h)
    have hr_path : r.IsPath := Walk.IsPath.cons hr0_path ha_not_r0
    have hr_ne_edge : s(w, a) ∉ r.edges := by
      rw [show r.edges = s(a, c) :: r0.edges from rfl, List.mem_cons]
      rintro (h1 | h2)
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
        · exact hw_ne_a h
        · exact hwc h
      · exact ha_not_r0 (Walk.snd_mem_support_of_mem_edges r0 h2)
    let cyc : H.Walk w w := Walk.cons haw.symm r
    have hcyc : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      exact ⟨hr_path, hr_ne_edge⟩
    exact ⟨⟨w, cyc, hcyc⟩⟩

/-- **Veblen's Theorem** for simple graphs: any even subgraph `H ≤ G` decomposes into a
multiset of simple cycles of `G` covering all edges of `H` with total length `#H.edgeFinset`. -/
theorem veblen_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph V) [DecidableRel H.Adj] (hHG : H ≤ G)
    (heven : ∀ v : V, Even (H.degree v)) :
    ∃ C : Multiset (Cycle G),
      (∀ e ∈ H.edgeFinset, ∃ c ∈ C, e ∈ c.edges) ∧
      totalLength C = #H.edgeFinset := by
  suffices h : ∀ n : ℕ, ∀ (J : SimpleGraph V) [DecidableRel J.Adj], J ≤ G →
      (∀ v, Even (J.degree v)) → #J.edgeFinset = n →
      ∃ C : Multiset (Cycle G),
        (∀ e ∈ J.edgeFinset, ∃ c ∈ C, e ∈ c.edges) ∧
        totalLength C = #J.edgeFinset by
    exact h #H.edgeFinset H hHG heven rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ hJG hJeven hJn
    by_cases hne : J.edgeFinset.Nonempty
    · obtain ⟨c⟩ := exists_cycle_of_even_nonempty J hJeven hne
      let E_c : Finset (Sym2 V) := c.walk.edges.toFinset
      let J' : SimpleGraph V := J.deleteEdges {e | e ∈ c.walk.edges}
      have hJ'_le : J' ≤ J := deleteEdges_le _
      have hEc_sub : E_c ⊆ J.edgeFinset := by
        intro e he
        exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
      have hJ'_edges : J'.edgeFinset = J.edgeFinset \ E_c := by
        ext e
        simp only [J', E_c, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
          Set.mem_ofPred_eq, Finset.mem_sdiff, List.mem_toFinset]
      have hEc_card : E_c.card = c.length := by
        rw [List.toFinset_card_of_nodup c.isCycle.edges_nodup]
        exact Walk.length_edges c.walk
      have hEc_pos : 0 < E_c.card := by
        rw [hEc_card]
        exact lt_of_lt_of_le (by decide : 0 < 3) c.isCycle.three_le_length
      have hcard_sum : #J'.edgeFinset + E_c.card = #J.edgeFinset := by
        rw [hJ'_edges, Finset.card_sdiff_add_card_eq_card hEc_sub]
      have hJ'_lt : #J'.edgeFinset < n := by omega
      have hJ'_even : ∀ v : V, Even (J'.degree v) := by
        intro v
        have hmod := degree_deleteEdges_walk c.walk.length J c.walk rfl c.isCycle.edges_nodup v
        have hJv : J.degree v % 2 = 0 := Nat.even_iff.mp (hJeven v)
        have hdeg : J'.degree v = (J.deleteEdges {e | e ∈ c.walk.edges}).degree v :=
          degree_eq_of_eq rfl v
        rw [Nat.even_iff, hdeg]
        split_ifs at hmod <;> omega
      obtain ⟨C', hC'_cov, hC'_len⟩ := ih #J'.edgeFinset hJ'_lt J' (hJ'_le.trans hJG) hJ'_even rfl
      let cG : Cycle G := ⟨c.base, c.walk.mapLe hJG, c.isCycle.mapLe hJG⟩
      refine ⟨cG ::ₘ C', ?_, ?_⟩
      · intro e he
        by_cases hec : e ∈ E_c
        · refine ⟨cG, Multiset.mem_cons_self _ _, ?_⟩
          rw [show cG.edges = c.walk.edges from Walk.edges_mapLe_eq_edges hJG c.walk]
          exact List.mem_toFinset.mp hec
        · have he' : e ∈ J'.edgeFinset := by
            rw [hJ'_edges]; exact Finset.mem_sdiff.mpr ⟨he, hec⟩
          obtain ⟨c', hc', hce'⟩ := hC'_cov e he'
          exact ⟨c', Multiset.mem_cons_of_mem hc', hce'⟩
      · simp only [totalLength, Multiset.map_cons, Multiset.sum_cons]
        have hlenG : cG.length = c.length := Walk.length_mapLe hJG c.walk
        change cG.length + totalLength C' = #J.edgeFinset
        rw [hlenG, hC'_len, ← hEc_card]
        omega
    · have hempty : J.edgeFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨0, ?_, by simp [totalLength, hempty]⟩
      intro e he; rw [hempty] at he; exact absurd he (Finset.notMem_empty e)

/- ### Part 2: Finite Loopless Multigraphs -/

structure MG (V E : Type*) where
  edges : Finset E
  u : E → V
  v : E → V
  ne : ∀ e ∈ edges, u e ≠ v e

namespace MG

variable {V E : Type*}

def inc (G : MG V E) (e : E) (x : V) : Prop := G.u e = x ∨ G.v e = x

def deg (G : MG V E) (A : Finset E) (x : V) : ℕ :=
  (A.filter (fun e => G.inc e x)).card

def cut (G : MG V E) (A : Finset E) (S : Finset V) : Finset E :=
  A.filter (fun e => decide (G.u e ∈ S) ≠ decide (G.v e ∈ S))

def IsEven (G : MG V E) (A : Finset E) : Prop :=
  A ⊆ G.edges ∧ ∀ x : V, Even (G.deg A x)

def IsTJoin (G : MG V E) (T : Finset V) (A : Finset E) : Prop :=
  A ⊆ G.edges ∧ ∀ x : V, Odd (G.deg A x) ↔ x ∈ T

def IsTCut (T : Finset V) (S : Finset V) : Prop :=
  Odd (S ∩ T).card

lemma deg_empty (G : MG V E) (x : V) : G.deg ∅ x = 0 := by
  simp [deg]

lemma deg_insert_of_notMem (G : MG V E) {A : Finset E} {e : E} (he : e ∉ A) (x : V) :
    G.deg (insert e A) x = G.deg A x + if G.inc e x then 1 else 0 := by
  simp only [deg, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [he]
  · simp

lemma deg_union_disjoint (G : MG V E) {A B : Finset E} (h : Disjoint A B) (x : V) :
    G.deg (A ∪ B) x = G.deg A x + G.deg B x := by
  simp only [deg, Finset.filter_union]
  exact Finset.card_union_of_disjoint (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

lemma deg_symmDiff_mod2 (G : MG V E) (A B : Finset E) (x : V) :
    (G.deg (symmDiff A B) x) % 2 = (G.deg A x + G.deg B x) % 2 := by
  have h1 : A = (A \ B) ∪ (A ∩ B) := (Finset.sdiff_union_inter A B).symm
  have h2 : B = (B \ A) ∪ (A ∩ B) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter B A).symm
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have hd1 : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hd2 : Disjoint (B \ A) (A ∩ B) := by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have hd3 : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hA := congrArg (fun X => G.deg X x) h1
  have hB := congrArg (fun X => G.deg X x) h2
  have hS := congrArg (fun X => G.deg X x) hsd
  rw [deg_union_disjoint G hd1] at hA
  rw [deg_union_disjoint G hd2] at hB
  rw [deg_union_disjoint G hd3] at hS
  omega

lemma isEven_empty (G : MG V E) : G.IsEven ∅ :=
  ⟨Finset.empty_subset _, fun x => by simp [deg_empty]⟩

lemma isEven_symmDiff (G : MG V E) {A B : Finset E} (hA : G.IsEven A) (hB : G.IsEven B) :
    G.IsEven (symmDiff A B) := by
  refine ⟨?_, fun x => ?_⟩
  · intro e he
    rw [Finset.mem_symmDiff] at he
    rcases he with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact hA.1 ha
    · exact hB.1 hb
  · rw [Nat.even_iff, deg_symmDiff_mod2]
    have ha := Nat.even_iff.mp (hA.2 x)
    have hb := Nat.even_iff.mp (hB.2 x)
    omega

/-- Cut-degree parity identity: `∑ x ∈ S, deg_A(x) = 2 * |A inside S| + |cut_A(S)|`. -/
lemma sum_deg_eq_two_mul_inside_add_cut (G : MG V E) {A : Finset E} (hA : A ⊆ G.edges)
    (S : Finset V) :
    ∑ x ∈ S, G.deg A x =
      2 * (A.filter (fun e => G.u e ∈ S ∧ G.v e ∈ S)).card + (G.cut A S).card := by
  have hsum : ∑ x ∈ S, G.deg A x =
      ∑ e ∈ A, ((if G.u e ∈ S then 1 else 0) + (if G.v e ∈ S then 1 else 0)) := by
    calc ∑ x ∈ S, G.deg A x
        = ∑ x ∈ S, ∑ e ∈ A, (if G.inc e x then 1 else 0) := by
          simp only [deg, Finset.card_filter]
      _ = ∑ e ∈ A, ∑ x ∈ S, (if G.inc e x then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ A, ((if G.u e ∈ S then 1 else 0) + (if G.v e ∈ S then 1 else 0)) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hne : G.u e ≠ G.v e := G.ne e (hA he)
          have h1 : ∀ x ∈ S, (if G.inc e x then (1 : ℕ) else 0) =
              (if G.u e = x then 1 else 0) + (if G.v e = x then 1 else 0) := by
            intro x _
            unfold inc
            by_cases h1 : G.u e = x <;> by_cases h2 : G.v e = x
            · exact absurd (h1.trans h2.symm) hne
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq]
  rw [hsum]
  unfold cut
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S <;> simp [hu, hv]

lemma cut_card_mod2_eq_sum_deg (G : MG V E) {A : Finset E} (hA : A ⊆ G.edges) (S : Finset V) :
    (G.cut A S).card % 2 = (∑ x ∈ S, G.deg A x) % 2 := by
  have h := sum_deg_eq_two_mul_inside_add_cut G hA S
  omega

lemma even_cut_of_isEven (G : MG V E) {A : Finset E} (hA : G.IsEven A) (S : Finset V) :
    Even (G.cut A S).card := by
  rw [Nat.even_iff, cut_card_mod2_eq_sum_deg G hA.1 S]
  have : Even (∑ x ∈ S, G.deg A x) := Finset.even_sum _ (fun x _ => hA.2 x)
  exact Nat.even_iff.mp this

/-- Contraction along any vertex map `f : V → W`, automatically dropping loops. -/
def map {W : Type*} (G : MG V E) (f : V → W) : MG W E where
  edges := G.edges.filter (fun e => f (G.u e) ≠ f (G.v e))
  u := fun e => f (G.u e)
  v := fun e => f (G.v e)
  ne := fun _ he => (Finset.mem_filter.mp he).2

lemma map_cut_eq [Fintype V] {W : Type*} (G : MG V E) (f : V → W) (X : Finset W) :
    (G.map f).cut (G.map f).edges X = G.cut G.edges (Finset.univ.filter (fun v => f v ∈ X)) := by
  ext e
  rw [cut, cut, Finset.mem_filter, Finset.mem_filter]
  change (e ∈ G.edges.filter (fun e => f (G.u e) ≠ f (G.v e)) ∧
    decide (f (G.u e) ∈ X) ≠ decide (f (G.v e) ∈ X)) ↔
    (e ∈ G.edges ∧ decide (G.u e ∈ Finset.univ.filter (fun v => f v ∈ X)) ≠
      decide (G.v e ∈ Finset.univ.filter (fun v => f v ∈ X)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨he, _⟩, hne⟩
    exact ⟨he, hne⟩
  · rintro ⟨he, hne⟩
    refine ⟨⟨he, fun heq => hne (by rw [heq])⟩, hne⟩

/- ### Part 3: Reachability, Forests, Nash–Williams–Tutte (k = 2), and 3-Even-Subgraph Double Cover -/

def AdjStep (G : MG V E) (A : Finset E) (a b : V) : Prop :=
  ∃ e ∈ A, (G.u e = a ∧ G.v e = b) ∨ (G.u e = b ∧ G.v e = a)

def Reach (G : MG V E) (A : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (G.AdjStep A)

lemma adjStep_symm (G : MG V E) {A : Finset E} {a b : V} (h : G.AdjStep A a b) :
    G.AdjStep A b a := by
  obtain ⟨e, he, h1 | h2⟩ := h
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma reach_refl (G : MG V E) (A : Finset E) (x : V) : G.Reach A x x :=
  Relation.ReflTransGen.refl

lemma reach_symm (G : MG V E) {A : Finset E} {x y : V} (h : G.Reach A x y) :
    G.Reach A y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjStep_symm G hstep) ih

lemma reach_trans (G : MG V E) {A : Finset E} {x y z : V}
    (h1 : G.Reach A x y) (h2 : G.Reach A y z) : G.Reach A x z :=
  Relation.ReflTransGen.trans h1 h2

lemma reach_mono (G : MG V E) {A B : Finset E} (hAB : A ⊆ B) {x y : V}
    (h : G.Reach A x y) : G.Reach B x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e, he, hab⟩ := hstep
    exact Relation.ReflTransGen.tail ih ⟨e, hAB he, hab⟩

lemma reach_of_mem (G : MG V E) {A : Finset E} {e : E} (he : e ∈ A) :
    G.Reach A (G.u e) (G.v e) :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

def comp [Fintype V] (G : MG V E) (A : Finset E) (x : V) : Finset V :=
  Finset.univ.filter (fun y => G.Reach A x y)

def numComps [Fintype V] (G : MG V E) (A : Finset E) : ℕ :=
  (Finset.univ.image (G.comp A)).card

lemma mem_comp_iff [Fintype V] (G : MG V E) (A : Finset E) (x y : V) :
    y ∈ G.comp A x ↔ G.Reach A x y := by
  simp [comp]

lemma comp_eq_of_reach [Fintype V] (G : MG V E) {A : Finset E} {x y : V} (h : G.Reach A x y) :
    G.comp A x = G.comp A y := by
  ext z
  simp only [mem_comp_iff]
  exact ⟨fun hx => reach_trans G (reach_symm G h) hx, fun hy => reach_trans G h hy⟩

lemma cut_comp_eq_empty [Fintype V] (G : MG V E) (A : Finset E) (x : V) :
    G.cut A (G.comp A x) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [cut, Finset.mem_filter] at he
  obtain ⟨heA, hne⟩ := he
  have huv : G.Reach A (G.u e) (G.v e) := reach_of_mem G heA
  have hiff : G.u e ∈ G.comp A x ↔ G.v e ∈ G.comp A x := by
    simp only [mem_comp_iff]
    exact ⟨fun hu => reach_trans G hu huv, fun hv => reach_trans G hv (reach_symm G huv)⟩
  by_cases hu : G.u e ∈ G.comp A x
  · have hv : G.v e ∈ G.comp A x := hiff.mp hu
    simp [hu, hv] at hne
  · have hv : G.v e ∉ G.comp A x := fun h => hu (hiff.mpr h)
    simp [hu, hv] at hne

lemma reach_of_cut_empty_aux [Fintype V] (G : MG V E) {A : Finset E} (S : Finset V)
    (hcut : G.cut A S = ∅) {x y : V} (hxy : G.Reach A x y) (hx : x ∈ S) : y ∈ S := by
  induction hxy with
  | refl => exact hx
  | @tail b c _ hstep ih =>
    obtain ⟨e, heA, h1 | h2⟩ := hstep
    · have hnot : e ∉ G.cut A S := by rw [hcut]; simp
      rw [cut, Finset.mem_filter] at hnot
      have hb : G.u e ∈ S := h1.1.symm ▸ ih
      by_contra hc
      have hvc : G.v e ∉ S := h1.2.symm ▸ hc
      exact hnot ⟨heA, by simp [hb, hvc]⟩
    · have hnot : e ∉ G.cut A S := by rw [hcut]; simp
      rw [cut, Finset.mem_filter] at hnot
      have hb : G.v e ∈ S := h2.2.symm ▸ ih
      by_contra hc
      have huc : G.u e ∉ S := h2.1.symm ▸ hc
      exact hnot ⟨heA, by simp [hb, huc]⟩

lemma reach_empty_iff (G : MG V E) (x y : V) : G.Reach ∅ x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ => obtain ⟨e, he, _⟩ := hstep; simp at he
  · rintro rfl; exact reach_refl G ∅ x

lemma numComps_empty [Fintype V] (G : MG V E) : G.numComps ∅ = Fintype.card V := by
  unfold numComps
  have hinj : Function.Injective (G.comp ∅) := by
    intro x y h
    have hx : x ∈ G.comp ∅ y := by rw [← h, mem_comp_iff]; exact reach_refl G ∅ x
    exact ((reach_empty_iff G y x).mp ((mem_comp_iff G ∅ y x).mp hx)).symm
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

lemma reach_insert_of_reach (G : MG V E) {A : Finset E} {e : E}
    (hr : G.Reach A (G.u e) (G.v e)) (x y : V) :
    G.Reach (insert e A) x y ↔ G.Reach A x y := by
  constructor
  · intro h
    induction h with
    | refl => exact reach_refl G A x
    | @tail b c _ hstep ih =>
      obtain ⟨f, hf, h1 | h2⟩ := hstep
      rcases Finset.mem_insert.mp hf with rfl | hfA
      · exact reach_trans G ih (h1.1 ▸ h1.2 ▸ hr)
      · exact Relation.ReflTransGen.tail ih ⟨f, hfA, Or.inl h1⟩
      rcases Finset.mem_insert.mp hf with rfl | hfA
      · exact reach_trans G ih (h2.1 ▸ h2.2 ▸ reach_symm G hr)
      · exact Relation.ReflTransGen.tail ih ⟨f, hfA, Or.inr h2⟩
  · exact reach_mono G (Finset.subset_insert e A)

lemma reach_insert_iff (G : MG V E) (A : Finset E) (e : E) (x y : V) :
    G.Reach (insert e A) x y ↔
      G.Reach A x y ∨
      (G.Reach A x (G.u e) ∧ G.Reach A (G.v e) y) ∨
      (G.Reach A x (G.v e) ∧ G.Reach A (G.u e) y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (reach_refl G A x)
    | @tail b c _ hstep ih =>
      obtain ⟨f, hf, h1 | h2⟩ := hstep
      rcases Finset.mem_insert.mp hf with rfl | hfA
      · rcases ih with hxb | ⟨hxu, hvb⟩ | ⟨hxv, hub⟩
        · exact Or.inr (Or.inl ⟨h1.1 ▸ hxb, h1.2 ▸ reach_refl G A _⟩)
        · exact Or.inr (Or.inl ⟨hxu, h1.2 ▸ reach_refl G A _⟩)
        · exact Or.inl (h1.2 ▸ hxv)
      · have hbc : G.Reach A b c := Relation.ReflTransGen.single ⟨f, hfA, Or.inl h1⟩
        rcases ih with hxb | ⟨hxu, hvb⟩ | ⟨hxv, hub⟩
        · exact Or.inl (reach_trans G hxb hbc)
        · exact Or.inr (Or.inl ⟨hxu, reach_trans G hvb hbc⟩)
        · exact Or.inr (Or.inr ⟨hxv, reach_trans G hub hbc⟩)
      rcases Finset.mem_insert.mp hf with rfl | hfA
      · rcases ih with hxb | ⟨hxu, hvb⟩ | ⟨hxv, hub⟩
        · exact Or.inr (Or.inr ⟨h2.2 ▸ hxb, h2.1 ▸ reach_refl G A _⟩)
        · exact Or.inl (h2.1 ▸ hxu)
        · exact Or.inr (Or.inr ⟨hxv, h2.1 ▸ reach_refl G A _⟩)
      · have hbc : G.Reach A b c := Relation.ReflTransGen.single ⟨f, hfA, Or.inr h2⟩
        rcases ih with hxb | ⟨hxu, hvb⟩ | ⟨hxv, hub⟩
        · exact Or.inl (reach_trans G hxb hbc)
        · exact Or.inr (Or.inl ⟨hxu, reach_trans G hvb hbc⟩)
        · exact Or.inr (Or.inr ⟨hxv, reach_trans G hub hbc⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reach_mono G (Finset.subset_insert e A) h
    · exact reach_trans G (reach_mono G (Finset.subset_insert e A) h1)
        (reach_trans G (reach_of_mem G (Finset.mem_insert_self e A))
          (reach_mono G (Finset.subset_insert e A) h2))
    · exact reach_trans G (reach_mono G (Finset.subset_insert e A) h1)
        (reach_trans G (reach_symm G (reach_of_mem G (Finset.mem_insert_self e A)))
          (reach_mono G (Finset.subset_insert e A) h2))

lemma numComps_insert_of_reach [Fintype V] (G : MG V E) {A : Finset E} {e : E}
    (hr : G.Reach A (G.u e) (G.v e)) :
    G.numComps (insert e A) = G.numComps A := by
  unfold numComps
  congr 1
  ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hcomp : ∀ x : V, G.comp (insert e A) x = G.comp A x := by
    intro x; ext y; simp only [mem_comp_iff]; exact reach_insert_of_reach G hr x y
  simp [hcomp]

lemma numComps_insert_of_not_reach [Fintype V] (G : MG V E) {A : Finset E} {e : E}
    (hr : ¬ G.Reach A (G.u e) (G.v e)) :
    G.numComps (insert e A) + 1 = G.numComps A := by
  unfold numComps
  let Cu := G.comp A (G.u e)
  let Cv := G.comp A (G.v e)
  have hne_comp : Cu ≠ Cv := by
    intro heq
    have hv : G.v e ∈ Cu := by rw [heq, mem_comp_iff]; exact reach_refl G A _
    exact hr ((mem_comp_iff G A _ _).mp hv)
  have hCu_mem : Cu ∈ Finset.univ.image (G.comp A) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hCv_mem : Cv ∈ Finset.univ.image (G.comp A) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcomp_eq : ∀ x : V, G.comp (insert e A) x =
      if G.comp A x = Cu ∨ G.comp A x = Cv then Cu ∪ Cv else G.comp A x := by
    intro x
    ext y
    simp only [mem_comp_iff, reach_insert_iff]
    by_cases hx : G.comp A x = Cu ∨ G.comp A x = Cv
    · rw [if_pos hx, Finset.mem_union, mem_comp_iff, mem_comp_iff]
      rcases hx with hxu | hxv
      · have hrxu : G.Reach A x (G.u e) := by
          have : G.u e ∈ G.comp A x := by rw [hxu, mem_comp_iff]; exact reach_refl G A _
          exact (mem_comp_iff G A x _).mp this
        constructor
        · rintro (hxy | ⟨_, hvy⟩ | ⟨hxv', _⟩)
          · exact Or.inl (reach_trans G (reach_symm G hrxu) hxy)
          · exact Or.inr hvy
          · exact absurd (reach_trans G (reach_symm G hrxu) hxv') hr
        · rintro (huy | hvy)
          · exact Or.inl (reach_trans G hrxu huy)
          · exact Or.inr (Or.inl ⟨hrxu, hvy⟩)
      · have hrxv : G.Reach A x (G.v e) := by
          have : G.v e ∈ G.comp A x := by rw [hxv, mem_comp_iff]; exact reach_refl G A _
          exact (mem_comp_iff G A x _).mp this
        constructor
        · rintro (hxy | ⟨hxu', _⟩ | ⟨_, huy⟩)
          · exact Or.inr (reach_trans G (reach_symm G hrxv) hxy)
          · exact absurd (reach_trans G (reach_symm G hxu') hrxv) hr
          · exact Or.inl huy
        · rintro (huy | hvy)
          · exact Or.inr (Or.inr ⟨hrxv, huy⟩)
          · exact Or.inl (reach_trans G hrxv hvy)
    · rw [if_neg hx, mem_comp_iff]
      have hnxu : ¬ G.Reach A x (G.u e) := fun h => hx (Or.inl (comp_eq_of_reach G h))
      have hnxv : ¬ G.Reach A x (G.v e) := fun h => hx (Or.inr (comp_eq_of_reach G h))
      tauto
  -- Bijection between image(comp (insert e A)) and (image(comp A)).erase Cv
  let I := Finset.univ.image (G.comp A)
  let I' := Finset.univ.image (G.comp (insert e A))
  let phi : Finset V → Finset V := fun S => if S = Cu then Cu ∪ Cv else S
  have hI'_eq : I' = (I.erase Cv).image phi := by
    ext S
    simp only [I', I, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, phi]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hcomp_eq x]
      by_cases hx : G.comp A x = Cu ∨ G.comp A x = Cv
      · rw [if_pos hx]
        exact ⟨Cu, ⟨hne_comp, G.u e, rfl⟩, if_pos rfl⟩
      · rw [if_neg hx]
        push Not at hx
        exact ⟨G.comp A x, ⟨hx.2, x, rfl⟩, if_neg hx.1⟩
    · rintro ⟨T, ⟨hTne, x, rfl⟩, rfl⟩
      by_cases hTu : G.comp A x = Cu
      · rw [if_pos hTu]
        exact ⟨G.u e, by rw [hcomp_eq]; simp [Cu]⟩
      · rw [if_neg hTu]
        exact ⟨x, by rw [hcomp_eq, if_neg (by tauto)]⟩
  have hphi_inj : Set.InjOn phi (I.erase Cv : Set (Finset V)) := by
    intro S1 hS1 S2 hS2 heq
    rw [Finset.mem_coe, Finset.mem_erase] at hS1 hS2
    dsimp [phi] at heq
    by_cases h1 : S1 = Cu <;> by_cases h2 : S2 = Cu
    · exact h1.trans h2.symm
    · rw [if_pos h1, if_neg h2] at heq
      obtain ⟨x2, hx2⟩ := Finset.mem_image.mp hS2.2
      have hv_in : G.v e ∈ S2 := by rw [← heq]; exact Finset.mem_union_right _ (by simp [Cv, mem_comp_iff, reach_refl])
      have : G.comp A x2 = Cv := by
        have hv2 : G.Reach A x2 (G.v e) := by rwa [← hx2.2, mem_comp_iff] at hv_in
        exact comp_eq_of_reach G hv2
      exact absurd (hx2.2.symm.trans this) hS2.1
    · rw [if_neg h1, if_pos h2] at heq
      obtain ⟨x1, hx1⟩ := Finset.mem_image.mp hS1.2
      have hv_in : G.v e ∈ S1 := by rw [heq]; exact Finset.mem_union_right _ (by simp [Cv, mem_comp_iff, reach_refl])
      have : G.comp A x1 = Cv := by
        have hv1 : G.Reach A x1 (G.v e) := by rwa [← hx1.2, mem_comp_iff] at hv_in
        exact comp_eq_of_reach G hv1
      exact absurd (hx1.2.symm.trans this) hS1.1
    · rwa [if_neg h1, if_neg h2] at heq
  change I'.card + 1 = I.card
  rw [hI'_eq, Finset.card_image_of_injOn hphi_inj, Finset.card_erase_add_one hCv_mem]

lemma card_le_add_numComps [Fintype V] (G : MG V E) (A : Finset E) :
    Fintype.card V ≤ A.card + G.numComps A := by
  induction A using Finset.induction_on with
  | empty => simp [numComps_empty]
  | @insert e A he ih =>
    rw [Finset.card_insert_of_notMem he]
    by_cases hr : G.Reach A (G.u e) (G.v e)
    · rw [numComps_insert_of_reach G hr]; omega
    · have := numComps_insert_of_not_reach G hr; omega

def IsForest [Fintype V] (G : MG V E) (F : Finset E) : Prop :=
  F ⊆ G.edges ∧ F.card + G.numComps F = Fintype.card V

lemma isForest_empty [Fintype V] (G : MG V E) : G.IsForest ∅ :=
  ⟨Finset.empty_subset _, by simp [numComps_empty]⟩

lemma isForest_insert_iff [Fintype V] (G : MG V E) {F : Finset E} (hF : G.IsForest F)
    {e : E} (heG : e ∈ G.edges) (heF : e ∉ F) :
    G.IsForest (insert e F) ↔ ¬ G.Reach F (G.u e) (G.v e) := by
  have hsub : insert e F ⊆ G.edges := Finset.insert_subset heG hF.1
  constructor
  · intro hFin hr
    have h1 := hFin.2
    rw [Finset.card_insert_of_notMem heF, numComps_insert_of_reach G hr] at h1
    have h2 := hF.2
    omega
  · intro hnr
    refine ⟨hsub, ?_⟩
    rw [Finset.card_insert_of_notMem heF]
    have h1 := numComps_insert_of_not_reach G hnr
    have h2 := hF.2
    omega

lemma isForest_erase [Fintype V] (G : MG V E) {F : Finset E} (hF : G.IsForest F)
    {e : E} (he : e ∈ F) :
    G.IsForest (F.erase e) ∧ ¬ G.Reach (F.erase e) (G.u e) (G.v e) := by
  have hsub : F.erase e ⊆ G.edges := (Finset.erase_subset e F).trans hF.1
  have hins : insert e (F.erase e) = F := Finset.insert_erase he
  have hcard : (F.erase e).card + 1 = F.card := Finset.card_erase_add_one he
  have hle := card_le_add_numComps G (F.erase e)
  by_cases hr : G.Reach (F.erase e) (G.u e) (G.v e)
  · have hnc := numComps_insert_of_reach G hr
    rw [hins] at hnc
    have := hF.2
    omega
  · have hnc := numComps_insert_of_not_reach G hr
    rw [hins] at hnc
    have := hF.2
    exact ⟨⟨hsub, by omega⟩, hr⟩

lemma isForest_subset [Fintype V] (G : MG V E) {F F' : Finset E} (hF : G.IsForest F)
    (hsub : F' ⊆ F) : G.IsForest F' := by
  have hex : ∃ D : Finset E, Disjoint F' D ∧ F' ∪ D = F :=
    ⟨F \ F', Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub⟩
  obtain ⟨D, hdisj, hunion⟩ := hex
  clear hsub
  induction D using Finset.induction_on generalizing F with
  | empty =>
    rw [Finset.union_empty] at hunion
    exact hunion ▸ hF
  | @insert e D heD ih =>
    have heF : e ∈ F := by rw [← hunion]; simp
    have hF1 := (isForest_erase G hF heF).1
    have hdisj' : Disjoint F' D := hdisj.mono_right (Finset.subset_insert e D)
    have hunion' : F' ∪ D = F.erase e := by
      rw [← hunion]
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      constructor
      · intro hx
        refine ⟨?_, by rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
        rintro rfl
        rcases hx with h | h
        · exact (Finset.disjoint_left.mp hdisj h) (Finset.mem_insert_self _ _)
        · exact heD h
      · rintro ⟨hne, h | h | h⟩
        · exact Or.inl h
        · exact absurd h hne
        · exact Or.inr h
    exact ih hF1 hdisj' hunion'

/-- Symmetric-difference of two `T`-joins (with `T = {x, y}` or `∅`) for reachability. -/
def pairT (x y : V) : Finset V := if x = y then ∅ else {x, y}

lemma mem_pairT_iff (x y z : V) : z ∈ pairT x y ↔ (z = x) ≠ (z = y) := by
  unfold pairT
  by_cases h : x = y
  · subst h; simp
  · simp only [if_neg h, Finset.mem_insert, Finset.mem_singleton]
    by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all

lemma exists_pairJoin_of_reach (G : MG V E) {A : Finset E} (hA : A ⊆ G.edges)
    {x y : V} (h : G.Reach A x y) :
    ∃ P ⊆ A, G.IsTJoin (pairT x y) P := by
  induction h with
  | refl =>
    refine ⟨∅, Finset.empty_subset _, Finset.empty_subset _, fun z => ?_⟩
    simp [deg_empty, pairT]
  | @tail b c _ hstep ih =>
    obtain ⟨P, hPA, hPsub, hPdeg⟩ := ih
    obtain ⟨e, heA, hor⟩ := hstep
    let P' := symmDiff P {e}
    have hP'A : P' ⊆ A := by
      intro f hf
      rw [Finset.mem_symmDiff, Finset.mem_singleton] at hf
      rcases hf with ⟨hfP, _⟩ | ⟨rfl, _⟩
      · exact hPA hfP
      · exact heA
    refine ⟨P', hP'A, hP'A.trans hA, fun z => ?_⟩
    have hmod := deg_symmDiff_mod2 G P {e} z
    have he_deg : G.deg {e} z = if G.inc e z then 1 else 0 := by
      change G.deg (insert e ∅) z = if G.inc e z then 1 else 0
      rw [deg_insert_of_notMem G (Finset.notMem_empty e), deg_empty, zero_add]
    have hinc : G.inc e z ↔ z = b ∨ z = c := by
      unfold inc
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hbc : b ≠ c := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact G.ne e (hA heA)
      · exact (G.ne e (hA heA)).symm
    have hPodd : G.deg P z % 2 = 1 ↔ z ∈ pairT x b := by
      rw [← Nat.odd_iff]; exact hPdeg z
    rw [Nat.odd_iff, hmod, he_deg, mem_pairT_iff]
    rw [mem_pairT_iff] at hPodd
    by_cases hzx : z = x <;> by_cases hzb : z = b <;> by_cases hzc : z = c <;>
      simp_all [Nat.add_mod]

-- Handle the second orientation in `exists_pairJoin_of_reach` cleanly via a helper lemma!
lemma reach_of_pairJoin [Fintype V] (G : MG V E) {P : Finset E} {x y : V}
    (hP : G.IsTJoin (pairT x y) P) : G.Reach P x y := by
  by_cases hxy : x = y
  · subst hxy; exact reach_refl G P x
  · by_contra hnr
    have hcut := cut_comp_eq_empty G P x
    have hmod := cut_card_mod2_eq_sum_deg G hP.1 (G.comp P x)
    rw [hcut, Finset.card_empty] at hmod
    have hsum_odd : (∑ z ∈ G.comp P x, G.deg P z) % 2 = 1 := by
      have hx_in : x ∈ G.comp P x := (mem_comp_iff G P x x).mpr (reach_refl G P x)
      have hy_not : y ∉ G.comp P x := fun h => hnr ((mem_comp_iff G P x y).mp h)
      rw [← Finset.add_sum_erase _ _ hx_in]
      have hx_odd : G.deg P x % 2 = 1 :=
        Nat.odd_iff.mp ((hP.2 x).mpr ((mem_pairT_iff x y x).mpr (by simp [hxy])))
      have hrest_even : Even (∑ z ∈ (G.comp P x).erase x, G.deg P z) := by
        apply Finset.even_sum
        intro z hz
        rw [Finset.mem_erase] at hz
        have hzne : z ≠ y := fun h => hy_not (h ▸ hz.2)
        have hnotT : z ∉ pairT x y := by rw [mem_pairT_iff]; simp [hz.1, hzne]
        exact Nat.not_odd_iff_even.mp (mt (hP.2 z).mp hnotT)
      have hrm := Nat.even_iff.mp hrest_even
      omega
    omega

lemma isEven_subset_forest_eq_empty [Fintype V] (G : MG V E) {F H : Finset E}
    (hF : G.IsForest F) (hH : G.IsEven H) (hHF : H ⊆ F) : H = ∅ := by
  by_contra hne
  obtain ⟨e, heH⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have heF : e ∈ F := hHF heH
  have hnr := (isForest_erase G hF heF).2
  let P := H.erase e
  have hPsub : P ⊆ F.erase e := Finset.erase_subset_erase e hHF
  have hPjoin : G.IsTJoin (pairT (G.u e) (G.v e)) P := by
    refine ⟨hPsub.trans (Finset.erase_subset e F) |>.trans hF.1, fun z => ?_⟩
    have hH_eq : insert e P = H := Finset.insert_erase heH
    have hdeg := deg_insert_of_notMem G (Finset.notMem_erase e H) z
    rw [hH_eq] at hdeg
    have hHev := Nat.even_iff.mp (hH.2 z)
    rw [Nat.odd_iff, mem_pairT_iff]
    unfold inc at hdeg
    have hne_uv : G.u e ≠ G.v e := G.ne e (hF.1 heF)
    by_cases hzu : z = G.u e <;> by_cases hzv : z = G.v e
    · exact absurd (hzu.symm.trans hzv) hne_uv
    · have h1 : G.u e = z ∨ G.v e = z := Or.inl hzu.symm
      rw [if_pos h1] at hdeg
      have hrhs : (z = G.u e) ≠ (z = G.v e) := by simp [hzu, hne_uv]
      exact ⟨fun _ => hrhs, fun _ => by dsimp only [P]; omega⟩
    · have h1 : G.u e = z ∨ G.v e = z := Or.inr hzv.symm
      rw [if_pos h1] at hdeg
      have hrhs : (z = G.u e) ≠ (z = G.v e) := by simp [hzv, hne_uv.symm]
      exact ⟨fun _ => hrhs, fun _ => by dsimp only [P]; omega⟩
    · have h1 : ¬(G.u e = z ∨ G.v e = z) := by tauto
      rw [if_neg h1] at hdeg
      have hrhs : ¬((z = G.u e) ≠ (z = G.v e)) := by simp [hzu, hzv]
      exact ⟨fun h => absurd (by dsimp only [P] at h; omega) (by decide : ¬(0 = 1)), fun h => absurd h hrhs⟩
  have hrP := reach_of_pairJoin G hPjoin
  exact hnr (reach_mono G hPsub hrP)

lemma pairJoin_unique_of_forest [Fintype V] (G : MG V E) {F P₁ P₂ : Finset E}
    (hF : G.IsForest F) (h1 : P₁ ⊆ F) (h2 : P₂ ⊆ F) {x y : V}
    (hj1 : G.IsTJoin (pairT x y) P₁) (hj2 : G.IsTJoin (pairT x y) P₂) :
    P₁ = P₂ := by
  have hsd_sub : symmDiff P₁ P₂ ⊆ F := by
    intro e he
    rw [Finset.mem_symmDiff] at he
    exact he.elim (fun h => h1 h.1) (fun h => h2 h.1)
  have hsd_even : G.IsEven (symmDiff P₁ P₂) := by
    refine ⟨hsd_sub.trans hF.1, fun z => ?_⟩
    rw [Nat.even_iff, deg_symmDiff_mod2]
    by_cases hz : z ∈ pairT x y
    · have o1 := Nat.odd_iff.mp ((hj1.2 z).mpr hz)
      have o2 := Nat.odd_iff.mp ((hj2.2 z).mpr hz)
      omega
    · have e1 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt (hj1.2 z).mp hz))
      have e2 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt (hj2.2 z).mp hz))
      omega
  have hempty := isEven_subset_forest_eq_empty G hF hsd_even hsd_sub
  exact symmDiff_eq_bot.mp hempty

/-- **Jaeger's 4-flow lemma**: from two edge-disjoint spanning trees `T₁, T₂`, construct
three even subgraphs covering every edge of `G` exactly twice. -/
lemma three_even_double_cover_of_two_spanning_trees [Fintype V] (G : MG V E)
    {T₁ T₂ : Finset E} (hT₁ : G.IsForest T₁) (hT₂ : G.IsForest T₂)
    (hspan₁ : G.numComps T₁ = 1) (hspan₂ : G.numComps T₂ = 1)
    (hdisj : Disjoint T₁ T₂) :
    ∃ C₁ C₂ C₃ : Finset E,
      G.IsEven C₁ ∧ G.IsEven C₂ ∧ G.IsEven C₃ ∧
      ∀ e ∈ G.edges, (if e ∈ C₁ then 1 else 0) + (if e ∈ C₂ then 1 else 0) +
        (if e ∈ C₃ then 1 else 0) = 2 := by
  have reach_all : ∀ {T : Finset E}, G.numComps T = 1 → ∀ x y : V, G.Reach T x y := by
    intro T h1 x y
    have hcard : (Finset.univ.image (G.comp T)).card = 1 := h1
    have heq := Finset.card_le_one.mp hcard.le
      _ (Finset.mem_image_of_mem (G.comp T) (Finset.mem_univ x))
      _ (Finset.mem_image_of_mem (G.comp T) (Finset.mem_univ y))
    have hy : y ∈ G.comp T x := by rw [heq, mem_comp_iff]; exact reach_refl G T y
    exact (mem_comp_iff G T x y).mp hy
  have cover_outside : ∀ {T : Finset E}, G.IsForest T → G.numComps T = 1 →
      ∀ A : Finset E, A ⊆ G.edges \ T →
      ∃ H : Finset E, G.IsEven H ∧ A ⊆ H ∧ H \ T = A := by
    intro T hT hsp A hA
    induction A using Finset.induction_on with
    | empty => exact ⟨∅, isEven_empty G, Finset.empty_subset _, by simp⟩
    | @insert e A heA ih =>
      have he_mem : e ∈ G.edges \ T := hA (Finset.mem_insert_self e A)
      have heG : e ∈ G.edges := (Finset.mem_sdiff.mp he_mem).1
      have heT : e ∉ T := (Finset.mem_sdiff.mp he_mem).2
      obtain ⟨H, hHev, hAH, hHT⟩ := ih ((Finset.subset_insert e A).trans hA)
      obtain ⟨P, hPT, hPjoin⟩ := exists_pairJoin_of_reach G hT.1 (reach_all hsp (G.u e) (G.v e))
      have heP : e ∉ P := fun h => heT (hPT h)
      let C_e := insert e P
      have hCe_ev : G.IsEven C_e := by
        refine ⟨Finset.insert_subset heG (hPT.trans hT.1), fun z => ?_⟩
        rw [deg_insert_of_notMem G heP z, Nat.even_iff]
        have hPz := hPjoin.2 z
        rw [mem_pairT_iff] at hPz
        have hne : G.u e ≠ G.v e := G.ne e heG
        unfold inc
        by_cases hzu : z = G.u e <;> by_cases hzv : z = G.v e
        · exact absurd (hzu.symm.trans hzv) hne
        · have o := Nat.odd_iff.mp (hPz.mpr (by simp [hzu, hne]))
          have h1 : G.u e = z ∨ G.v e = z := Or.inl hzu.symm
          rw [if_pos h1]; omega
        · have o := Nat.odd_iff.mp (hPz.mpr (by simp [hzv, hne.symm]))
          have h1 : G.u e = z ∨ G.v e = z := Or.inr hzv.symm
          rw [if_pos h1]; omega
        · have ev := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt hPz.mp (by simp [hzu, hzv])))
          have h1 : ¬(G.u e = z ∨ G.v e = z) := by tauto
          rw [if_neg h1]; omega
      let H' := symmDiff H C_e
      have hH'T : H' \ T = insert e A := by
        ext f
        simp only [H', C_e, Finset.mem_sdiff, Finset.mem_symmDiff, Finset.mem_insert]
        constructor
        · rintro ⟨(⟨hfH, _⟩ | ⟨rfl | hfP, _⟩), hfT⟩
          · exact Or.inr (by rw [← hHT]; exact Finset.mem_sdiff.mpr ⟨hfH, hfT⟩)
          · exact Or.inl rfl
          · exact absurd (hPT hfP) hfT
        · rintro (hfe | hfA)
          · rw [hfe]
            have heH : e ∉ H := fun h => heA (by rw [← hHT]; exact Finset.mem_sdiff.mpr ⟨h, heT⟩)
            exact ⟨Or.inr ⟨Or.inl rfl, heH⟩, heT⟩
          · have hfT : f ∉ T := (Finset.mem_sdiff.mp (hA (Finset.mem_insert_of_mem hfA))).2
            have hfne : f ≠ e := fun h => heA (h ▸ hfA)
            have hfP : f ∉ P := fun h => hfT (hPT h)
            exact ⟨Or.inl ⟨hAH hfA, by tauto⟩, hfT⟩
      refine ⟨H', isEven_symmDiff G hHev hCe_ev, ?_, hH'T⟩
      intro f hf
      have : f ∈ H' \ T := by rw [hH'T]; exact hf
      exact (Finset.mem_sdiff.mp this).1
  obtain ⟨C₁, hC₁_ev, hC₁_sub, _⟩ := cover_outside hT₁ hspan₁ (G.edges \ T₁) Subset.rfl
  have hT₁_out : T₁ ⊆ G.edges \ T₂ :=
    fun e he => Finset.mem_sdiff.mpr ⟨hT₁.1 he, Finset.disjoint_left.mp hdisj he⟩
  obtain ⟨C₂, hC₂_ev, hC₂_sub, _⟩ := cover_outside hT₂ hspan₂ T₁ hT₁_out
  let C₃ := symmDiff C₁ C₂
  refine ⟨C₁, C₂, C₃, hC₁_ev, hC₂_ev, isEven_symmDiff G hC₁_ev hC₂_ev, fun e he => ?_⟩
  have hcov : e ∈ C₁ ∨ e ∈ C₂ := by
    by_cases heT₁ : e ∈ T₁
    · exact Or.inr (hC₂_sub heT₁)
    · exact Or.inl (hC₁_sub (Finset.mem_sdiff.mpr ⟨he, heT₁⟩))
  have hmem3 : e ∈ C₃ ↔ (e ∈ C₁ ∧ e ∉ C₂) ∨ (e ∈ C₂ ∧ e ∉ C₁) := Finset.mem_symmDiff
  by_cases h1 : e ∈ C₁ <;> by_cases h2 : e ∈ C₂ <;> simp_all

/- ### Pillar 2b: Multi-Edge Forest Swaps, Nash–Williams–Tutte ($k = 2$), and 2-Cut Reduction -/

lemma mem_cut_iff (G : MG V E) (A : Finset E) (S : Finset V) (e : E) :
    e ∈ G.cut A S ↔ e ∈ A ∧ ((G.u e ∈ S ∧ G.v e ∉ S) ∨ (G.u e ∉ S ∧ G.v e ∈ S)) := by
  rw [cut, Finset.mem_filter]
  by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S <;> simp [hu, hv]

lemma mem_map_edges_iff {W : Type*} (G : MG V E) (f : V → W) (e : E) :
    e ∈ (G.map f).edges ↔ e ∈ G.edges ∧ f (G.u e) ≠ f (G.v e) := by
  simp [MG.map]

lemma map_edges_subset {W : Type*} (G : MG V E) (f : V → W) :
    (G.map f).edges ⊆ G.edges := fun e he => ((mem_map_edges_iff G f e).mp he).1

lemma reach_insert_iff_of_reach (G : MG V E) {A : Finset E} {b : E}
    (hb : G.Reach A (G.u b) (G.v b)) (x y : V) :
    G.Reach (insert b A) x y ↔ G.Reach A x y := by
  constructor
  · intro h
    induction h with
    | refl => exact reach_refl G A x
    | @tail c d _ hstep ih =>
      obtain ⟨e, he, hor⟩ := hstep
      rw [Finset.mem_insert] at he
      rcases he with rfl | heA
      · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact reach_trans G ih hb
        · exact reach_trans G ih (reach_symm G hb)
      · exact Relation.ReflTransGen.tail ih ⟨e, heA, hor⟩
  · exact reach_mono G (Finset.subset_insert b A)

/-- Single-edge forest swap: replacing a tree-path edge `a` by `b` preserves both
`IsForest` and the exact reachability relation. -/
lemma forest_single_swap [Fintype V] (G : MG V E) {F : Finset E}
    (hF : G.IsForest F) {a b : E} (ha : a ∈ F) (hbG : b ∈ G.edges) (hbF : b ∉ F)
    (hr : G.Reach F (G.u b) (G.v b)) (hnr : ¬ G.Reach (F.erase a) (G.u b) (G.v b)) :
    G.IsForest (insert b (F.erase a)) ∧
    ∀ x y : V, G.Reach (insert b (F.erase a)) x y ↔ G.Reach F x y := by
  have hFe : G.IsForest (F.erase a) := (isForest_erase G hF ha).1
  have hbFe : b ∉ F.erase a := fun h => hbF (Finset.mem_of_mem_erase h)
  have hF' : G.IsForest (insert b (F.erase a)) :=
    (isForest_insert_iff G hFe hbG hbFe).mpr hnr
  refine ⟨hF', fun x y => ?_⟩
  constructor
  · intro h
    have hsub : insert b (F.erase a) ⊆ insert b F :=
      Finset.insert_subset_insert b (Finset.erase_subset a F)
    exact (reach_insert_iff_of_reach G hr x y).mp (reach_mono G hsub h)
  · intro h
    -- Show `G.Reach (insert b (F.erase a)) (G.u a) (G.v a)` using the fundamental cycle of `b`
    obtain ⟨P, hPF, hPjoin⟩ := exists_pairJoin_of_reach G hF.1 hr
    have haP : a ∈ P := by
      by_contra haP
      have hPsub : P ⊆ F.erase a := fun e he =>
        Finset.mem_erase.mpr ⟨fun h => haP (h ▸ he), hPF he⟩
      exact hnr (reach_mono G hPsub (reach_of_pairJoin G hPjoin))
    have hab : a ≠ b := fun h => hbF (h ▸ ha)
    have hbP : b ∉ P := fun h => hbF (hPF h)
    let Q := insert b (P.erase a)
    have hQF' : Q ⊆ insert b (F.erase a) :=
      Finset.insert_subset_insert b (Finset.erase_subset_erase a hPF)
    have hQjoin : G.IsTJoin (pairT (G.u a) (G.v a)) Q := by
      refine ⟨hQF'.trans hF'.1, fun z => ?_⟩
      have hbPe : b ∉ P.erase a := fun h => hbP (Finset.mem_of_mem_erase h)
      have hdeg1 := deg_insert_of_notMem G hbPe z
      have hdeg2 := deg_insert_of_notMem G (Finset.notMem_erase a P) z
      rw [Finset.insert_erase haP] at hdeg2
      have hPz := hPjoin.2 z
      rw [mem_pairT_iff] at hPz
      have hne_a : G.u a ≠ G.v a := G.ne a (hF.1 ha)
      have hne_b : G.u b ≠ G.v b := G.ne b hbG
      have hP_parity : G.deg P z % 2 = if G.inc b z then 1 else 0 := by
        unfold inc
        by_cases hzu : z = G.u b <;> by_cases hzv : z = G.v b
        · exact absurd (hzu.symm.trans hzv) hne_b
        · have o := Nat.odd_iff.mp (hPz.mpr (by simp [hzu, hne_b]))
          have hi : G.u b = z ∨ G.v b = z := Or.inl hzu.symm
          rw [if_pos hi]; exact o
        · have o := Nat.odd_iff.mp (hPz.mpr (by simp [hzv, hne_b.symm]))
          have hi : G.u b = z ∨ G.v b = z := Or.inr hzv.symm
          rw [if_pos hi]; exact o
        · have ev := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt hPz.mp (by simp [hzu, hzv])))
          have hi : ¬(G.u b = z ∨ G.v b = z) := by tauto
          rw [if_neg hi]; exact ev
      rw [Nat.odd_iff, mem_pairT_iff]
      change G.deg (insert b (P.erase a)) z % 2 = 1 ↔ (z = G.u a) ≠ (z = G.v a)
      rw [hdeg1]
      have hinc_a : G.inc a z ↔ (z = G.u a) ≠ (z = G.v a) := by
        unfold inc
        by_cases hzu : z = G.u a <;> by_cases hzv : z = G.v a
        · exact absurd (hzu.symm.trans hzv) hne_a
        · exact ⟨fun _ => by simp [hzu, hne_a], fun _ => Or.inl hzu.symm⟩
        · exact ⟨fun _ => by simp [hzv, hne_a.symm], fun _ => Or.inr hzv.symm⟩
        · have h1 : ¬ G.u a = z := fun h => hzu h.symm
          have h2 : ¬ G.v a = z := fun h => hzv h.symm
          simp [hzu, hzv, h1, h2]
      rw [← hinc_a]
      by_cases ha_z : G.inc a z <;> by_cases hb_z : G.inc b z <;>
        simp [ha_z, hb_z] at hdeg2 hP_parity ⊢ <;> omega
    have hr_a : G.Reach (insert b (F.erase a)) (G.u a) (G.v a) :=
      reach_mono G hQF' (reach_of_pairJoin G hQjoin)
    induction h with
    | refl => exact reach_refl G _ x
    | @tail c d _ hstep ih =>
      obtain ⟨e, heF, hor⟩ := hstep
      by_cases hea : e = a
      · subst hea
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact reach_trans G ih hr_a
        · exact reach_trans G ih (reach_symm G hr_a)
      · have heF' : e ∈ insert b (F.erase a) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hea, heF⟩)
        exact Relation.ReflTransGen.tail ih ⟨e, heF', hor⟩

/-- Forward-order multi-edge forest swap: if `pairs = [(a₁,b₁), ..., (aᵣ,bᵣ)]` satisfies
the chordless forward condition `aᵢ ∉ P_F(bⱼ)` for `i < j`, then replacing `{aᵢ}` with `{bᵢ}`
yields a forest with the exact same reachability relation. -/
lemma forest_multi_swap [Fintype V] (G : MG V E) :
    ∀ (pairs : List (E × E)) (F : Finset E),
      G.IsForest F →
      (pairs.map Prod.fst).Nodup →
      (pairs.map Prod.snd).Nodup →
      (∀ p ∈ pairs, p.1 ∈ F ∧ p.2 ∈ G.edges ∧ p.2 ∉ F) →
      (∀ p ∈ pairs, G.Reach F (G.u p.2) (G.v p.2) ∧ ¬ G.Reach (F.erase p.1) (G.u p.2) (G.v p.2)) →
      (∀ (i j : ℕ) (hi : i < pairs.length) (hj : j < pairs.length), i < j →
        G.Reach (F.erase (pairs[i]).1) (G.u (pairs[j]).2) (G.v (pairs[j]).2)) →
      let F' := (F \ (pairs.map Prod.fst).toFinset) ∪ (pairs.map Prod.snd).toFinset
      G.IsForest F' ∧ (∀ x y : V, G.Reach F' x y ↔ G.Reach F x y) := by
  intro pairs
  induction pairs with
  | nil =>
    intro F hF _ _ _ _ _
    simp [hF]
  | cons p rest ih =>
    intro F hF hnd1 hnd2 hmem hexch hfwd
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd1 hnd2
    have h0 := hmem (a, b) (by simp)
    have he0 := hexch (a, b) (by simp)
    obtain ⟨hF1, hreach1⟩ := forest_single_swap G hF h0.1 h0.2.1 h0.2.2 he0.1 he0.2
    let F₁ := insert b (F.erase a)
    -- Every `q ∈ rest` has its unique `F`-path inside `F.erase a ⊆ F₁`
    have hpath_in_F1 : ∀ (q : E × E) (hq : q ∈ rest),
        ∃ P ⊆ F.erase a, G.IsTJoin (pairT (G.u q.2) (G.v q.2)) P := by
      intro q hq
      obtain ⟨idx, hidx, hqeq⟩ := List.getElem_of_mem hq
      have h0lt : 0 < idx + 1 := Nat.succ_pos idx
      have hlt : idx + 1 < ((a, b) :: rest).length := Nat.succ_lt_succ hidx
      have hr := hfwd 0 (idx + 1) (Nat.succ_pos _) hlt h0lt
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, hqeq] at hr
      exact exists_pairJoin_of_reach G ((isForest_erase G hF h0.1).1.1) hr
    have hmem1 : ∀ q ∈ rest, q.1 ∈ F₁ ∧ q.2 ∈ G.edges ∧ q.2 ∉ F₁ := by
      intro q hq
      have hqm := hmem q (List.mem_cons_of_mem _ hq)
      have hne_a : q.1 ≠ a := fun h => hnd1.1 (h ▸ List.mem_map_of_mem hq)
      have hne_b : q.2 ≠ b := fun h => hnd2.1 (h ▸ List.mem_map_of_mem hq)
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_a, hqm.1⟩), hqm.2.1, ?_⟩
      intro hmemF1
      rw [Finset.mem_insert, Finset.mem_erase] at hmemF1
      rcases hmemF1 with h | ⟨_, h⟩
      · exact hne_b h
      · exact hqm.2.2 h
    have hexch1 : ∀ q ∈ rest,
        G.Reach F₁ (G.u q.2) (G.v q.2) ∧ ¬ G.Reach (F₁.erase q.1) (G.u q.2) (G.v q.2) := by
      intro q hq
      have hqe := hexch q (List.mem_cons_of_mem _ hq)
      refine ⟨(hreach1 _ _).mpr hqe.1, fun hr_bad => ?_⟩
      obtain ⟨P, hP_Fe, hPjoin⟩ := hpath_in_F1 q hq
      have hPF1 : P ⊆ F₁ := hP_Fe.trans (Finset.subset_insert b (F.erase a))
      obtain ⟨P', hP'_sub, hP'join⟩ :=
        exists_pairJoin_of_reach G ((Finset.erase_subset _ _).trans hF1.1) hr_bad
      have hP'F1 : P' ⊆ F₁ := hP'_sub.trans (Finset.erase_subset _ _)
      have hEq : P' = P := pairJoin_unique_of_forest G hF1 hP'F1 hPF1 hP'join hPjoin
      have hq1_not : q.1 ∉ P := by
        rw [← hEq]; intro h; exact (Finset.mem_erase.mp (hP'_sub h)).1 rfl
      have hP_Fq1 : P ⊆ F.erase q.1 := fun e he =>
        Finset.mem_erase.mpr ⟨fun h => hq1_not (h ▸ he), Finset.mem_of_mem_erase (hP_Fe he)⟩
      exact hqe.2 (reach_mono G hP_Fq1 (reach_of_pairJoin G hPjoin))
    have hfwd1 : ∀ (i j : ℕ) (hi : i < rest.length) (hj : j < rest.length), i < j →
        G.Reach (F₁.erase (rest[i]).1) (G.u (rest[j]).2) (G.v (rest[j]).2) := by
      intro i j hi hj hij
      have hq_mem : rest[j] ∈ rest := List.getElem_mem hj
      obtain ⟨P, hP_Fe, hPjoin⟩ := hpath_in_F1 (rest[j]) hq_mem
      have hPF : P ⊆ F := hP_Fe.trans (Finset.erase_subset a F)
      have hr_ij := hfwd (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij)
      simp only [List.getElem_cons_succ] at hr_ij
      obtain ⟨P', hP'_sub, hP'join⟩ :=
        exists_pairJoin_of_reach G ((Finset.erase_subset _ _).trans hF.1) hr_ij
      have hEq : P' = P := pairJoin_unique_of_forest G hF (hP'_sub.trans (Finset.erase_subset _ _)) hPF hP'join hPjoin
      have hi_not : (rest[i]).1 ∉ P := by
        rw [← hEq]; intro h; exact (Finset.mem_erase.mp (hP'_sub h)).1 rfl
      have hP_sub : P ⊆ F₁.erase (rest[i]).1 := fun e he =>
        Finset.mem_erase.mpr ⟨fun h => hi_not (h ▸ he), Finset.mem_insert_of_mem (hP_Fe he)⟩
      exact reach_mono G hP_sub (reach_of_pairJoin G hPjoin)
    obtain ⟨hF_final, hreach_final⟩ := ih F₁ hF1 hnd1.2 hnd2.2 hmem1 hexch1 hfwd1
    have hset_eq :
        (F₁ \ (rest.map Prod.fst).toFinset) ∪ (rest.map Prod.snd).toFinset =
        (F \ (((a, b) :: rest).map Prod.fst).toFinset) ∪ (((a, b) :: rest).map Prod.snd).toFinset := by
      ext e
      simp only [F₁, List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (⟨rfl | ⟨hea, heF⟩, henot⟩ | hebs)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨heF, by rintro (rfl | h); exact hea rfl; exact henot h⟩
        · exact Or.inr (Or.inr hebs)
      · rintro (⟨heF, henot⟩ | (rfl | hebs))
        · push Not at henot
          exact Or.inl ⟨Or.inr ⟨henot.1, heF⟩, henot.2⟩
        · refine Or.inl ⟨Or.inl rfl, fun hb_in => ?_⟩
          rw [List.mem_toFinset, List.mem_map] at hb_in
          obtain ⟨q, hq, hq1⟩ := hb_in
          exact h0.2.2 (hq1 ▸ (hmem q (List.mem_cons_of_mem _ hq)).1)
        · exact Or.inr hebs
    rw [hset_eq] at hF_final hreach_final
    exact ⟨hF_final, fun x y => (hreach_final x y).trans (hreach1 x y)⟩

/-- Helper: shortest augmenting path in the matroid-union exchange digraph starting in `X₁`
increases `|F₁| + |F₂|` by 1. -/
private lemma augment_from_X1 [Fintype V] (G : MG V E) {F₁ F₂ : Finset E}
    (hF₁ : G.IsForest F₁) (hF₂ : G.IsForest F₂) (hdisj : Disjoint F₁ F₂)
    (L : List E) (hne : L ≠ [])
    (hL_sub : ∀ e ∈ L, e ∈ G.edges)
    (hL0_notF₁ : L[0]'(List.length_pos_of_ne_nil hne) ∉ F₁)
    (hL0_nr : ¬ G.Reach F₁ (G.u (L[0]'(List.length_pos_of_ne_nil hne)))
                           (G.v (L[0]'(List.length_pos_of_ne_nil hne))))
    (hLlast : L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) ∉ F₁ ∪ F₂)
    (hmin_free : ∀ (i : ℕ) (hi : i + 1 < L.length), L[i]'(Nat.lt_of_succ_lt hi) ∈ F₁ ∪ F₂)
    (hmin_X1 : ∀ (i : ℕ) (hi : i < L.length), 0 < i → L[i] ∉ F₁ →
        G.Reach F₁ (G.u L[i]) (G.v L[i]))
    (hmin_X2 : ∀ (i : ℕ) (hi : i < L.length), 0 < i → L[i] ∉ F₂ →
        G.Reach F₂ (G.u L[i]) (G.v L[i]))
    (hnd : L.Nodup)
    (harc : ∀ (i : ℕ) (hi : i + 1 < L.length),
      (L[i]'(Nat.lt_of_succ_lt hi) ∈ F₁ ∧ L[i + 1] ∉ F₁ ∧
        G.Reach F₁ (G.u L[i + 1]) (G.v L[i + 1]) ∧
        ¬ G.Reach (F₁.erase (L[i]'(Nat.lt_of_succ_lt hi))) (G.u L[i + 1]) (G.v L[i + 1])) ∨
      (L[i]'(Nat.lt_of_succ_lt hi) ∈ F₂ ∧ L[i + 1] ∉ F₂ ∧
        G.Reach F₂ (G.u L[i + 1]) (G.v L[i + 1]) ∧
        ¬ G.Reach (F₂.erase (L[i]'(Nat.lt_of_succ_lt hi))) (G.u L[i + 1]) (G.v L[i + 1])))
    (hchord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j →
      ¬ ((L[i] ∈ F₁ ∧ L[j] ∉ F₁ ∧ G.Reach F₁ (G.u L[j]) (G.v L[j]) ∧
          ¬ G.Reach (F₁.erase L[i]) (G.u L[j]) (G.v L[j])) ∨
         (L[i] ∈ F₂ ∧ L[j] ∉ F₂ ∧ G.Reach F₂ (G.u L[j]) (G.v L[j]) ∧
          ¬ G.Reach (F₂.erase L[i]) (G.u L[j]) (G.v L[j])))) :
    ∃ F₁' F₂' : Finset E, G.IsForest F₁' ∧ G.IsForest F₂' ∧ Disjoint F₁' F₂' ∧
      F₁'.card + F₂'.card = F₁.card + F₂.card + 1 := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  -- Parity of membership along `L`: for `i + 1 < L.length`, even `i` is in `F₂`, odd `i` is in `F₁`
  have hpar : ∀ (i : ℕ) (hi : i + 1 < L.length),
      (i % 2 = 0 → L[i]'(Nat.lt_of_succ_lt hi) ∈ F₂) ∧
      (i % 2 = 1 → L[i]'(Nat.lt_of_succ_lt hi) ∈ F₁) := by
    intro i
    induction i with
    | zero =>
      intro h01
      refine ⟨fun _ => ?_, fun h => by omega⟩
      have hm := Finset.mem_union.mp (hmin_free 0 h01)
      exact hm.resolve_left hL0_notF₁
    | succ k ih =>
      intro hk1
      have hk : k + 1 < L.length := Nat.lt_of_succ_lt hk1
      have hkm := ih hk
      have harc_k := harc k hk
      have hmem_k1 := Finset.mem_union.mp (hmin_free (k + 1) hk1)
      refine ⟨fun hev => ?_, fun hodd => ?_⟩
      · have hk_odd : k % 2 = 1 := by omega
        have hkF1 : L[k]'(Nat.lt_of_succ_lt hk) ∈ F₁ := hkm.2 hk_odd
        have hk_notF2 : L[k]'(Nat.lt_of_succ_lt hk) ∉ F₂ := Finset.disjoint_left.mp hdisj hkF1
        have hstep := harc_k.resolve_right (fun h => hk_notF2 h.1)
        exact hmem_k1.resolve_left hstep.2.1
      · have hk_ev : k % 2 = 0 := by omega
        have hkF2 : L[k]'(Nat.lt_of_succ_lt hk) ∈ F₂ := hkm.1 hk_ev
        have hk_notF1 : L[k]'(Nat.lt_of_succ_lt hk) ∉ F₁ := Finset.disjoint_right.mp hdisj hkF2
        have hstep := harc_k.resolve_left (fun h => hk_notF1 h.1)
        exact hmem_k1.resolve_right hstep.2.1
  -- All even indices `< L.length` are NOT in `F₁`, and all odd indices `< L.length` are NOT in `F₂`
  have hev_notF1 : ∀ (i : ℕ) (hi : i < L.length), i % 2 = 0 → L[i] ∉ F₁ := by
    intro i hi hev
    by_cases hlast : i + 1 < L.length
    · exact Finset.disjoint_right.mp hdisj ((hpar i hlast).1 hev)
    · have : i = L.length - 1 := by omega
      subst this
      exact fun h => hLlast (Finset.mem_union_left F₂ h)
  have hodd_notF2 : ∀ (i : ℕ) (hi : i < L.length), i % 2 = 1 → L[i] ∉ F₂ := by
    intro i hi hodd
    by_cases hlast : i + 1 < L.length
    · exact Finset.disjoint_left.mp hdisj ((hpar i hlast).2 hodd)
    · have : i = L.length - 1 := by omega
      subst this
      exact fun h => hLlast (Finset.mem_union_right F₁ h)
  -- Build the two lists of swap pairs
  let m₂ := L.length / 2
  let pairs₂ : List (E × E) := (List.range m₂).attach.map fun ⟨k, hk⟩ =>
    have hk_lt : 2 * k + 1 < L.length := by
      have := List.mem_range.mp hk; omega
    (L[2 * k]'(by omega), L[2 * k + 1]'hk_lt)
  let m₁ := (L.length - 1) / 2
  let pairs₁ : List (E × E) := (List.range m₁).attach.map fun ⟨k, hk⟩ =>
    have hk_lt : 2 * k + 2 < L.length := by
      have := List.mem_range.mp hk; omega
    (L[2 * k + 1]'(by omega), L[2 * k + 2]'hk_lt)
  have hget_p2 : ∀ (k : ℕ) (hk : k < pairs₂.length),
      ∃ (h2 : 2 * k + 1 < L.length),
        pairs₂[k] = (L[2 * k]'(by omega), L[2 * k + 1]'h2) := by
    intro k hk
    have hlen2 : pairs₂.length = m₂ := by simp [pairs₂]
    have hkm : k < m₂ := hlen2 ▸ hk
    refine ⟨by omega, ?_⟩
    simp [pairs₂]
  have hget_p1 : ∀ (k : ℕ) (hk : k < pairs₁.length),
      ∃ (h2 : 2 * k + 2 < L.length),
        pairs₁[k] = (L[2 * k + 1]'(by omega), L[2 * k + 2]'h2) := by
    intro k hk
    have hlen1 : pairs₁.length = m₁ := by simp [pairs₁]
    have hkm : k < m₁ := hlen1 ▸ hk
    refine ⟨by omega, ?_⟩
    simp [pairs₁]
  -- Helper: injectivity of `L[·]` from `L.Nodup`
  have hL_inj : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), L[i] = L[j] → i = j := by
    intro i j hi hj heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  -- Verify `forest_multi_swap` hypotheses for `pairs₂` on `F₂`
  have hp2_nd1 : (pairs₂.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    obtain ⟨h2i, hi_eq⟩ := hget_p2 i.1 (by simpa using i.2)
    obtain ⟨h2j, hj_eq⟩ := hget_p2 j.1 (by simpa using j.2)
    simp only [List.getElem_map, hi_eq, hj_eq] at hij
    have := hL_inj (by omega) (by omega) hij
    exact Fin.ext (by omega)
  have hp2_nd2 : (pairs₂.map Prod.snd).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    obtain ⟨h2i, hi_eq⟩ := hget_p2 i.1 (by simpa using i.2)
    obtain ⟨h2j, hj_eq⟩ := hget_p2 j.1 (by simpa using j.2)
    simp only [List.getElem_map, hi_eq, hj_eq] at hij
    have := hL_inj h2i h2j hij
    exact Fin.ext (by omega)
  have hp2_mem : ∀ p ∈ pairs₂, p.1 ∈ F₂ ∧ p.2 ∈ G.edges ∧ p.2 ∉ F₂ := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨h2k, heq⟩ := hget_p2 k hk
    rw [heq]
    refine ⟨(hpar (2 * k) h2k).1 (by omega), hL_sub _ (List.getElem_mem h2k),
      hodd_notF2 (2 * k + 1) h2k (by omega)⟩
  have hp2_exch : ∀ p ∈ pairs₂,
      G.Reach F₂ (G.u p.2) (G.v p.2) ∧ ¬ G.Reach (F₂.erase p.1) (G.u p.2) (G.v p.2) := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨h2k, heq⟩ := hget_p2 k hk
    rw [heq]
    have hF2in : L[2 * k]'(by omega) ∈ F₂ := (hpar (2 * k) h2k).1 (by omega)
    have hF1not : L[2 * k]'(by omega) ∉ F₁ := Finset.disjoint_right.mp hdisj hF2in
    have hstep := (harc (2 * k) h2k).resolve_left (fun h => hF1not h.1)
    exact ⟨hstep.2.2.1, hstep.2.2.2⟩
  have hp2_fwd : ∀ (i j : ℕ) (hi : i < pairs₂.length) (hj : j < pairs₂.length), i < j →
      G.Reach (F₂.erase (pairs₂[i]).1) (G.u (pairs₂[j]).2) (G.v (pairs₂[j]).2) := by
    intro i j hi hj hij
    obtain ⟨h2i, hi_eq⟩ := hget_p2 i hi
    obtain ⟨h2j, hj_eq⟩ := hget_p2 j hj
    rw [hi_eq, hj_eq]
    by_contra hnr
    have hF2in : L[2 * i]'(by omega) ∈ F₂ := (hpar (2 * i) h2i).1 (by omega)
    have hnotF2 : L[2 * j + 1]'h2j ∉ F₂ := hodd_notF2 (2 * j + 1) h2j (by omega)
    have hrF2 : G.Reach F₂ (G.u L[2 * j + 1]) (G.v L[2 * j + 1]) :=
      hmin_X2 (2 * j + 1) h2j (by omega) hnotF2
    exact hchord (2 * i) (2 * j + 1) (by omega) h2j (by omega)
      (Or.inr ⟨hF2in, hnotF2, hrF2, hnr⟩)
  -- Verify `forest_multi_swap` hypotheses for `pairs₁` on `F₁`
  have hp1_nd1 : (pairs₁.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    obtain ⟨h2i, hi_eq⟩ := hget_p1 i.1 (by simpa using i.2)
    obtain ⟨h2j, hj_eq⟩ := hget_p1 j.1 (by simpa using j.2)
    simp only [List.getElem_map, hi_eq, hj_eq] at hij
    have := hL_inj (by omega) (by omega) hij
    exact Fin.ext (by omega)
  have hp1_nd2 : (pairs₁.map Prod.snd).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    obtain ⟨h2i, hi_eq⟩ := hget_p1 i.1 (by simpa using i.2)
    obtain ⟨h2j, hj_eq⟩ := hget_p1 j.1 (by simpa using j.2)
    simp only [List.getElem_map, hi_eq, hj_eq] at hij
    have := hL_inj h2i h2j hij
    exact Fin.ext (by omega)
  have hp1_mem : ∀ p ∈ pairs₁, p.1 ∈ F₁ ∧ p.2 ∈ G.edges ∧ p.2 ∉ F₁ := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨h2k, heq⟩ := hget_p1 k hk
    rw [heq]
    refine ⟨(hpar (2 * k + 1) h2k).2 (by omega), hL_sub _ (List.getElem_mem h2k),
      hev_notF1 (2 * k + 2) h2k (by omega)⟩
  have hp1_exch : ∀ p ∈ pairs₁,
      G.Reach F₁ (G.u p.2) (G.v p.2) ∧ ¬ G.Reach (F₁.erase p.1) (G.u p.2) (G.v p.2) := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨h2k, heq⟩ := hget_p1 k hk
    rw [heq]
    have hF1in : L[2 * k + 1]'(by omega) ∈ F₁ := (hpar (2 * k + 1) h2k).2 (by omega)
    have hF2not : L[2 * k + 1]'(by omega) ∉ F₂ := Finset.disjoint_left.mp hdisj hF1in
    have hstep := (harc (2 * k + 1) h2k).resolve_right (fun h => hF2not h.1)
    exact ⟨hstep.2.2.1, hstep.2.2.2⟩
  have hp1_fwd : ∀ (i j : ℕ) (hi : i < pairs₁.length) (hj : j < pairs₁.length), i < j →
      G.Reach (F₁.erase (pairs₁[i]).1) (G.u (pairs₁[j]).2) (G.v (pairs₁[j]).2) := by
    intro i j hi hj hij
    obtain ⟨h2i, hi_eq⟩ := hget_p1 i hi
    obtain ⟨h2j, hj_eq⟩ := hget_p1 j hj
    rw [hi_eq, hj_eq]
    by_contra hnr
    have hF1in : L[2 * i + 1]'(by omega) ∈ F₁ := (hpar (2 * i + 1) h2i).2 (by omega)
    have hnotF1 : L[2 * j + 2]'h2j ∉ F₁ := hev_notF1 (2 * j + 2) h2j (by omega)
    have hrF1 : G.Reach F₁ (G.u L[2 * j + 2]) (G.v L[2 * j + 2]) :=
      hmin_X1 (2 * j + 2) h2j (by omega) hnotF1
    exact hchord (2 * i + 1) (2 * j + 2) (by omega) h2j (by omega)
      (Or.inl ⟨hF1in, hnotF1, hrF1, hnr⟩)
  -- Apply `forest_multi_swap` to both `F₂` and `F₁`
  obtain ⟨hF₂', _⟩ := forest_multi_swap G pairs₂ F₂ hF₂ hp2_nd1 hp2_nd2 hp2_mem hp2_exch hp2_fwd
  obtain ⟨hF₁'', hreach₁''⟩ := forest_multi_swap G pairs₁ F₁ hF₁ hp1_nd1 hp1_nd2 hp1_mem hp1_exch hp1_fwd
  let as₂ := (pairs₂.map Prod.fst).toFinset
  let bs₂ := (pairs₂.map Prod.snd).toFinset
  let as₁ := (pairs₁.map Prod.fst).toFinset
  let bs₁ := (pairs₁.map Prod.snd).toFinset
  let F₂' := (F₂ \ as₂) ∪ bs₂
  let F₁'' := (F₁ \ as₁) ∪ bs₁
  let e₀ := L[0]'hlen
  have he₀_not_F₁'' : e₀ ∉ F₁'' := by
    intro h
    rw [Finset.mem_union, Finset.mem_sdiff] at h
    rcases h with ⟨hF1, _⟩ | hbs1
    · exact hL0_notF₁ hF1
    · rw [List.mem_toFinset, List.mem_map] at hbs1
      obtain ⟨p, hp, hpe⟩ := hbs1
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨h2k, heq⟩ := hget_p1 k hk
      rw [heq] at hpe
      have := hL_inj h2k hlen hpe
      omega
  have hF₁' : G.IsForest (insert e₀ F₁'') :=
    (isForest_insert_iff G hF₁'' (hL_sub e₀ (List.getElem_mem hlen)) he₀_not_F₁'').mpr
      (fun hr => hL0_nr ((hreach₁'' _ _).mp hr))
  -- Disjointness of `insert e₀ F₁''` and `F₂'`
  have hdisj' : Disjoint (insert e₀ F₁'') F₂' := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff] at he1
    rw [Finset.mem_union, Finset.mem_sdiff] at he2
    -- Characterize membership in `as₂, bs₂, as₁, bs₁`
    have mem_as2_idx : ∀ k (h2 : 2 * k + 1 < L.length), L[2 * k]'(by omega) ∈ as₂ := by
      intro k h2
      rw [List.mem_toFinset, List.mem_map]
      have hk : k < pairs₂.length := by simp [pairs₂, m₂]; omega
      obtain ⟨_, heq⟩ := hget_p2 k hk
      exact ⟨pairs₂[k], List.getElem_mem hk, by simp [heq]⟩
    have mem_as1_idx : ∀ k (h2 : 2 * k + 2 < L.length), L[2 * k + 1]'(by omega) ∈ as₁ := by
      intro k h2
      rw [List.mem_toFinset, List.mem_map]
      have hk : k < pairs₁.length := by simp [pairs₁, m₁]; omega
      obtain ⟨_, heq⟩ := hget_p1 k hk
      exact ⟨pairs₁[k], List.getElem_mem hk, by simp [heq]⟩
    rcases he1 with rfl | ⟨heF1, henot_as1⟩ | he_bs1
    · rcases he2 with ⟨he0F2, henot_as2⟩ | he0_bs2
      · by_cases h1 : 1 < L.length
        · exact henot_as2 (mem_as2_idx 0 h1)
        · have h0last : 0 = L.length - 1 := by omega
          exact hLlast (Finset.mem_union_right F₁ (by simpa [e₀, h0last] using he0F2))
      · rw [List.mem_toFinset, List.mem_map] at he0_bs2
        obtain ⟨p, hp, hpe⟩ := he0_bs2
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨h2k, heq⟩ := hget_p2 k hk
        rw [heq] at hpe
        have := hL_inj h2k hlen hpe
        omega
    · rcases he2 with ⟨heF2, _⟩ | he_bs2
      · exact Finset.disjoint_left.mp hdisj heF1 heF2
      · rw [List.mem_toFinset, List.mem_map] at he_bs2
        obtain ⟨p, hp, hpe⟩ := he_bs2
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨h2k, heq⟩ := hget_p2 k hk
        rw [heq] at hpe
        by_cases hnext : 2 * k + 2 < L.length
        · exact henot_as1 (hpe ▸ mem_as1_idx k hnext)
        · have hlast_eq : 2 * k + 1 = L.length - 1 := by omega
          exact hLlast (Finset.mem_union_left F₂ (by simpa [← hpe, hlast_eq] using heF1))
    · rw [List.mem_toFinset, List.mem_map] at he_bs1
      obtain ⟨p, hp, hpe⟩ := he_bs1
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨h2k, heq⟩ := hget_p1 k hk
      rw [heq] at hpe
      rcases he2 with ⟨heF2, henot_as2⟩ | he_bs2
      · by_cases hnext : 2 * (k + 1) + 1 < L.length
        · exact henot_as2 (hpe ▸ mem_as2_idx (k + 1) hnext)
        · have hlast_eq : 2 * k + 2 = L.length - 1 := by omega
          exact hLlast (Finset.mem_union_right F₁ (by simpa [← hpe, hlast_eq] using heF2))
      · rw [List.mem_toFinset, List.mem_map] at he_bs2
        obtain ⟨q, hq, hqe⟩ := he_bs2
        obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hq
        obtain ⟨h2l, heql⟩ := hget_p2 l hl
        rw [heql] at hqe
        have := hL_inj h2k h2l (hpe.trans hqe.symm)
        omega
  -- Cardinalities: `|F₂'| = |F₂|` and `|insert e₀ F₁''| = |F₁| + 1`
  have card_swap : ∀ (F : Finset E) (ps : List (E × E)),
      (ps.map Prod.fst).Nodup → (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, p.1 ∈ F ∧ p.2 ∉ F) →
      ((F \ (ps.map Prod.fst).toFinset) ∪ (ps.map Prod.snd).toFinset).card = F.card := by
    intro F ps h1 h2 hm
    have hsub : (ps.map Prod.fst).toFinset ⊆ F := by
      intro x hx; rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx; exact (hm p hp).1
    have hdis : Disjoint (F \ (ps.map Prod.fst).toFinset) (ps.map Prod.snd).toFinset := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [List.mem_toFinset, List.mem_map] at hx2
      obtain ⟨p, hp, rfl⟩ := hx2
      exact (hm p hp).2 (Finset.mem_sdiff.mp hx1).1
    rw [Finset.card_union_of_disjoint hdis, List.toFinset_card_of_nodup h2,
      Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup h1,
      List.length_map, List.length_map]
    have hle : ps.length ≤ F.card := by
      have := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup h1, List.length_map] at this
    omega
  have hc2 : F₂'.card = F₂.card :=
    card_swap F₂ pairs₂ hp2_nd1 hp2_nd2 (fun p hp => ⟨(hp2_mem p hp).1, (hp2_mem p hp).2.2⟩)
  have hc1 : F₁''.card = F₁.card :=
    card_swap F₁ pairs₁ hp1_nd1 hp1_nd2 (fun p hp => ⟨(hp1_mem p hp).1, (hp1_mem p hp).2.2⟩)
  refine ⟨insert e₀ F₁'', F₂', hF₁', hF₂', hdisj', ?_⟩
  rw [Finset.card_insert_of_notMem he₀_not_F₁'', hc1, hc2]; omega

/-- **Nash–Williams–Tutte Theorem ($k = 2$)**: Every 4-edge-connected finite multigraph
on a nonempty vertex set contains two edge-disjoint spanning trees. -/
lemma exists_two_disjoint_spanning_trees [Fintype V] [Nonempty V] (G : MG V E)
    (h4 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 4 ≤ (G.cut G.edges S).card) :
    ∃ T₁ T₂ : Finset E,
      G.IsForest T₁ ∧ G.IsForest T₂ ∧
      G.numComps T₁ = 1 ∧ G.numComps T₂ = 1 ∧
      Disjoint T₁ T₂ := by
  let valid := (G.edges.powerset ×ˢ G.edges.powerset).filter
    (fun p => G.IsForest p.1 ∧ G.IsForest p.2 ∧ Disjoint p.1 p.2)
  have hvalid_ne : valid.Nonempty := by
    refine ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
       Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,
      isForest_empty G, isForest_empty G, Finset.disjoint_empty_left ∅⟩⟩
  obtain ⟨⟨F₁, F₂⟩, hmem, hmax⟩ := valid.exists_max_image (fun p => p.1.card + p.2.card) hvalid_ne
  obtain ⟨hF₁, hF₂, hdisj⟩ := (Finset.mem_filter.mp hmem).2
  dsimp only at hF₁ hF₂ hdisj hmax
  have hmax' : ∀ A B : Finset E, G.IsForest A → G.IsForest B → Disjoint A B →
      A.card + B.card ≤ F₁.card + F₂.card := by
    intro A B hA hB hAB
    have hAB_mem : (A, B) ∈ valid := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA.1, Finset.mem_powerset.mpr hB.1⟩,
       hA, hB, hAB⟩
    exact hmax (A, B) hAB_mem
  have hnc_pos : ∀ A : Finset E, 1 ≤ G.numComps A := by
    intro A
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Finset.card_pos.mpr ⟨G.comp A v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩
  by_cases hdone : G.numComps F₁ = 1 ∧ G.numComps F₂ = 1
  · exact ⟨F₁, F₂, hF₁, hF₂, hdone.1, hdone.2, hdisj⟩
  exfalso
  have hsum_lt : F₁.card + F₂.card + 2 < 2 * Fintype.card V := by
    have h1 := hF₁.2; have h2 := hF₂.2
    have p1 := hnc_pos F₁; have p2 := hnc_pos F₂
    rcases not_and_or.mp hdone with h | h <;> omega
  -- Define exchange digraph arcs and source/free sets
  let exchArc : E → E → Prop := fun e f =>
    (e ∈ F₁ ∧ f ∈ G.edges ∧ f ∉ F₁ ∧ G.Reach F₁ (G.u f) (G.v f) ∧ ¬ G.Reach (F₁.erase e) (G.u f) (G.v f)) ∨
    (e ∈ F₂ ∧ f ∈ G.edges ∧ f ∉ F₂ ∧ G.Reach F₂ (G.u f) (G.v f) ∧ ¬ G.Reach (F₂.erase e) (G.u f) (G.v f))
  let X₁ := G.edges.filter (fun f => f ∉ F₁ ∧ ¬ G.Reach F₁ (G.u f) (G.v f))
  let X₂ := G.edges.filter (fun f => f ∉ F₂ ∧ ¬ G.Reach F₂ (G.u f) (G.v f))
  let X := X₁ ∪ X₂
  let Free := G.edges \ (F₁ ∪ F₂)
  by_cases hpath : ∃ L : List E, 0 < L.length ∧ (∀ e ∈ L, e ∈ G.edges) ∧
      (∀ h0 : 0 < L.length, L[0]'h0 ∈ X) ∧
      (∀ h1 : L.length - 1 < L.length, L[L.length - 1]'h1 ∈ Free) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), exchArc (L[i]'(Nat.lt_of_succ_lt hi)) L[i + 1])
  · -- Case 1: there exists an augmenting path; pick one of minimum length
    let P_len (n : ℕ) : Prop := ∃ L : List E, L.length = n ∧ 0 < n ∧
      (∀ e ∈ L, e ∈ G.edges) ∧
      (∀ h0 : 0 < L.length, L[0]'h0 ∈ X) ∧
      (∀ h1 : L.length - 1 < L.length, L[L.length - 1]'h1 ∈ Free) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length), exchArc (L[i]'(Nat.lt_of_succ_lt hi)) L[i + 1])
    have hex_n : ∃ n, P_len n := by
      obtain ⟨L, hpos, hsub, h0, hlast, harc⟩ := hpath
      exact ⟨L.length, L, rfl, hpos, hsub, h0, hlast, harc⟩
    let n₀ := Nat.find hex_n
    have hn₀_spec := Nat.find_spec hex_n
    have hn₀_min : ∀ m < n₀, ¬ P_len m := fun m hm => Nat.find_min hex_n hm
    obtain ⟨L, hLlen, hn₀_pos, hLsub, hL0, hLlast, hLarc⟩ := hn₀_spec
    have hLne : L ≠ [] := List.ne_nil_of_length_pos (hLlen ▸ hn₀_pos)
    have h0lt : 0 < L.length := hLlen ▸ hn₀_pos
    have hlast_lt : L.length - 1 < L.length := Nat.sub_lt h0lt Nat.one_pos
    -- Minimality properties of `L`:
    have hmin_free : ∀ (i : ℕ) (hi : i + 1 < L.length), L[i]'(Nat.lt_of_succ_lt hi) ∈ F₁ ∪ F₂ := by
      intro i hi
      by_contra hnot
      have hfree_i : L[i]'(Nat.lt_of_succ_lt hi) ∈ Free :=
        Finset.mem_sdiff.mpr ⟨hLsub _ (List.getElem_mem _), hnot⟩
      let L' := L.take (i + 1)
      have hL'len : L'.length = i + 1 := by simp [L', Nat.min_eq_left (Nat.le_of_lt hi)]
      have hlt_n0 : i + 1 < n₀ := by omega
      apply hn₀_min (i + 1) hlt_n0
      refine ⟨L', hL'len, Nat.succ_pos i, fun e he => hLsub e (List.mem_of_mem_take he),
        fun h => by simpa [L'] using hL0 h0lt,
        fun h => by
          have : L'[L'.length - 1]'h = L[i]'(Nat.lt_of_succ_lt hi) := by
            simp [L', hL'len]
          rw [this]; exact hfree_i,
        fun j hj => by
          have hj' : j + 1 < L.length := by omega
          simpa [L'] using hLarc j hj'⟩
    have hmin_notX : ∀ (i : ℕ) (hi : i < L.length), 0 < i → L[i] ∉ X := by
      intro i hi hipos hX
      let L' := L.drop i
      have hL'len : L'.length = L.length - i := by simp [L']
      have hlt_n0 : L.length - i < n₀ := by omega
      apply hn₀_min (L.length - i) hlt_n0
      refine ⟨L', hL'len, by omega, fun e he => hLsub e (List.mem_of_mem_drop he),
        fun h => by simpa [L'] using hX,
        fun h => by
          have heq : L'[L'.length - 1]'h = L[L.length - 1]'hlast_lt := by
            simp only [L', List.getElem_drop, hL'len]
            congr 1; omega
          rw [heq]; exact hLlast hlast_lt,
        fun j hj => by
          have hji : i + j + 1 < L.length := by omega
          simpa [L', Nat.add_assoc] using hLarc (i + j) hji⟩
    have hnd : L.Nodup := by
      have hshortcut : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
          a < b → L[a] = L[b] → False := by
        intro a b ha hb hlt_ab hab
        let L' := L.take (a + 1) ++ L.drop (b + 1)
        have htlen : (L.take (a + 1)).length = a + 1 :=
          by simp [Nat.min_eq_left (Nat.succ_le_of_lt ha)]
        have hL'len : L'.length = a + 1 + (L.length - (b + 1)) := by
          simp [L', htlen]
        have hlt_n0 : L'.length < n₀ := by omega
        apply hn₀_min L'.length hlt_n0
        refine ⟨L', rfl, by omega, ?_, ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with h | h
          · exact hLsub e (List.mem_of_mem_take h)
          · exact hLsub e (List.mem_of_mem_drop h)
        · intro h
          rw [List.getElem_append_left (by omega)]
          simpa using hL0 h0lt
        · intro h
          by_cases hbl : b + 1 < L.length
          · rw [List.getElem_append_right (by omega)]
            have heq : (L.drop (b + 1))[L'.length - 1 - (L.take (a + 1)).length]'(by simp [htlen]; omega) =
                L[L.length - 1]'hlast_lt := by
              simp only [List.getElem_drop, htlen, hL'len]; congr 1; omega
            rw [heq]; exact hLlast hlast_lt
          · have hb_eq : b = L.length - 1 := by omega
            have hdrop_empty : L.drop (b + 1) = [] := List.drop_eq_nil_of_le (by omega)
            have heq : L'[L'.length - 1]'h = L[a]'ha := by
              simp [L', hdrop_empty, Nat.min_eq_left (Nat.succ_le_of_lt ha)]
            rw [heq, hab]
            simpa [hb_eq] using hLlast hlast_lt
        · intro j hj
          by_cases hj1 : j + 1 < a + 1
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            simpa using hLarc j (by omega)
          · by_cases hj2 : j = a
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have h1 : (L.take (a + 1))[j]'(by omega) = L[b]'hb := by
                simp [hj2, hab]
              have h2 : (L.drop (b + 1))[j + 1 - (L.take (a + 1)).length]'(by simp [htlen]; omega) =
                  L[b + 1]'(by omega) := by
                simp only [List.getElem_drop, htlen, hj2]; congr 1; omega
              rw [h1, h2]
              exact hLarc b (by omega)
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have h1 : (L.drop (b + 1))[j - (L.take (a + 1)).length]'(by simp [htlen]; omega) =
                  L[b + 1 + (j - (a + 1))]'(by omega) := by
                simp only [List.getElem_drop, htlen]
              have h2 : (L.drop (b + 1))[j + 1 - (L.take (a + 1)).length]'(by simp [htlen]; omega) =
                  L[b + 1 + (j - (a + 1)) + 1]'(by omega) := by
                simp only [List.getElem_drop, htlen]; congr 1; omega
              rw [h1, h2]
              exact hLarc (b + 1 + (j - (a + 1))) (by omega)
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      by_contra hne_ab
      have hne_val : a.1 ≠ b.1 := fun h => hne_ab (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hshortcut a.1 b.1 a.2 b.2 hlt hab
      · exact hshortcut b.1 a.1 b.2 a.2 hgt hab.symm
    have hchord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j →
        ¬ exchArc L[i] L[j] := by
      intro i j hi hj hij hch
      let L' := L.take (i + 1) ++ L.drop j
      have hL'len : L'.length = i + 1 + (L.length - j) := by
        simp [L', Nat.min_eq_left (Nat.succ_le_of_lt hi)]
      have hlt_n0 : L'.length < n₀ := by omega
      apply hn₀_min L'.length hlt_n0
      refine ⟨L', rfl, by omega, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h | h
        · exact hLsub e (List.mem_of_mem_take h)
        · exact hLsub e (List.mem_of_mem_drop h)
      · intro h
        have htlen : (L.take (i + 1)).length = i + 1 := by simp [Nat.min_eq_left (Nat.succ_le_of_lt hi)]
        rw [List.getElem_append_left (by omega)]
        simpa using hL0 h0lt
      · intro h
        have htlen : (L.take (i + 1)).length = i + 1 := by simp [Nat.min_eq_left (Nat.succ_le_of_lt hi)]
        rw [List.getElem_append_right (by omega)]
        have heq : (L.drop j)[L'.length - 1 - (L.take (i + 1)).length]'(by simp; omega) =
            L[L.length - 1]'hlast_lt := by
          simp only [List.getElem_drop]; congr 1
          simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi), hL'len]; omega
        rw [heq]; exact hLlast hlast_lt
      · intro k hk
        have htlen : (L.take (i + 1)).length = i + 1 :=
          by simp [Nat.min_eq_left (Nat.succ_le_of_lt hi)]
        by_cases hk1 : k + 1 < i + 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simpa using hLarc k (by omega)
        · by_cases hk2 : k = i
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h1 : (L.take (i + 1))[k]'(by omega) = L[i]'hi := by simp [hk2]
            have h2 : (L.drop j)[k + 1 - (L.take (i + 1)).length]'(by simp [htlen]; omega) = L[j]'hj := by
              simp only [List.getElem_drop, htlen, hk2, Nat.sub_self, Nat.add_zero]
            rw [h1, h2]; exact hch
          · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
            have h1 : (L.drop j)[k - (L.take (i + 1)).length]'(by simp; omega) =
                L[j + (k - (i + 1))]'(by omega) := by
              simp only [List.getElem_drop, htlen]
            have h2 : (L.drop j)[k + 1 - (L.take (i + 1)).length]'(by simp; omega) =
                L[j + (k - (i + 1)) + 1]'(by omega) := by
              simp only [List.getElem_drop, htlen]; congr 1; omega
            rw [h1, h2]
            exact hLarc (j + (k - (i + 1))) (by omega)
    have hmin_X1 : ∀ (i : ℕ) (hi : i < L.length), 0 < i → L[i] ∉ F₁ →
        G.Reach F₁ (G.u L[i]) (G.v L[i]) := by
      intro i hi hipos hnotF1
      by_contra hnr
      exact hmin_notX i hi hipos (Finset.mem_union_left X₂
        (Finset.mem_filter.mpr ⟨hLsub _ (List.getElem_mem hi), hnotF1, hnr⟩))
    have hmin_X2 : ∀ (i : ℕ) (hi : i < L.length), 0 < i → L[i] ∉ F₂ →
        G.Reach F₂ (G.u L[i]) (G.v L[i]) := by
      intro i hi hipos hnotF2
      by_contra hnr
      exact hmin_notX i hi hipos (Finset.mem_union_right X₁
        (Finset.mem_filter.mpr ⟨hLsub _ (List.getElem_mem hi), hnotF2, hnr⟩))
    have hLlast_not : L[L.length - 1]'hlast_lt ∉ F₁ ∪ F₂ :=
      (Finset.mem_sdiff.mp (hLlast hlast_lt)).2
    have hLarc' : ∀ (i : ℕ) (hi : i + 1 < L.length),
      (L[i]'(Nat.lt_of_succ_lt hi) ∈ F₁ ∧ L[i + 1] ∉ F₁ ∧
        G.Reach F₁ (G.u L[i + 1]) (G.v L[i + 1]) ∧
        ¬ G.Reach (F₁.erase (L[i]'(Nat.lt_of_succ_lt hi))) (G.u L[i + 1]) (G.v L[i + 1])) ∨
      (L[i]'(Nat.lt_of_succ_lt hi) ∈ F₂ ∧ L[i + 1] ∉ F₂ ∧
        G.Reach F₂ (G.u L[i + 1]) (G.v L[i + 1]) ∧
        ¬ G.Reach (F₂.erase (L[i]'(Nat.lt_of_succ_lt hi))) (G.u L[i + 1]) (G.v L[i + 1])) := by
      intro i hi
      rcases hLarc i hi with h | h
      · exact Or.inl ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      · exact Or.inr ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    have hchord' : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 1 < j →
      ¬ ((L[i] ∈ F₁ ∧ L[j] ∉ F₁ ∧ G.Reach F₁ (G.u L[j]) (G.v L[j]) ∧
          ¬ G.Reach (F₁.erase L[i]) (G.u L[j]) (G.v L[j])) ∨
         (L[i] ∈ F₂ ∧ L[j] ∉ F₂ ∧ G.Reach F₂ (G.u L[j]) (G.v L[j]) ∧
          ¬ G.Reach (F₂.erase L[i]) (G.u L[j]) (G.v L[j]))) := by
      intro i j hi hj hij h
      apply hchord i j hi hj hij
      rcases h with h | h
      · exact Or.inl ⟨h.1, hLsub _ (List.getElem_mem hj), h.2.1, h.2.2.1, h.2.2.2⟩
      · exact Or.inr ⟨h.1, hLsub _ (List.getElem_mem hj), h.2.1, h.2.2.1, h.2.2.2⟩
    rcases Finset.mem_union.mp (hL0 h0lt) with hX1 | hX2
    · obtain ⟨_, hnot, hnr⟩ := Finset.mem_filter.mp hX1
      obtain ⟨F₁', F₂', h1, h2, hd, hcard⟩ :=
        augment_from_X1 G hF₁ hF₂ hdisj L hLne hLsub hnot hnr hLlast_not
          hmin_free hmin_X1 hmin_X2 hnd hLarc' hchord'
      have hle := hmax' F₁' F₂' h1 h2 hd
      omega
    · obtain ⟨_, hnot, hnr⟩ := Finset.mem_filter.mp hX2
      have hLlast_not' : L[L.length - 1]'hlast_lt ∉ F₂ ∪ F₁ := by
        simpa [Finset.union_comm] using hLlast_not
      have hmin_free' : ∀ (i : ℕ) (hi : i + 1 < L.length),
          L[i]'(Nat.lt_of_succ_lt hi) ∈ F₂ ∪ F₁ := by
        intro i hi; simpa [Finset.union_comm] using hmin_free i hi
      obtain ⟨F₂', F₁', h2, h1, hd, hcard⟩ :=
        augment_from_X1 G hF₂ hF₁ hdisj.symm L hLne hLsub hnot hnr hLlast_not'
          hmin_free' hmin_X2 hmin_X1 hnd
          (fun i hi => (hLarc' i hi).symm)
          (fun i j hi hj hij h => hchord' i j hi hj hij h.symm)
      have hle := hmax' F₁' F₂' h1 h2 hd.symm
      omega
  · -- Case 2: No augmenting path from `X` to `Free`
    let ArcReach := Relation.ReflTransGen exchArc
    -- Helper: `ArcReach s t` implies existence of a valid chain from `s` to `t`
    have arcReach_to_list : ∀ s t, s ∈ G.edges → ArcReach s t →
        ∃ L : List E, 0 < L.length ∧ (∀ e ∈ L, e ∈ G.edges) ∧
          (∀ h0 : 0 < L.length, L[0]'h0 = s) ∧
          (∀ h1 : L.length - 1 < L.length, L[L.length - 1]'h1 = t) ∧
          (∀ (i : ℕ) (hi : i + 1 < L.length), exchArc (L[i]'(Nat.lt_of_succ_lt hi)) L[i + 1]) := by
      intro s t hs hrt
      induction hrt with
      | refl =>
        refine ⟨[s], by simp, by simp [hs], fun _ => rfl, fun _ => rfl, fun i hi => by simp at hi⟩
      | @tail b c _ hbc ih =>
        obtain ⟨L, hpos, hsub, h0, hlast, harc⟩ := ih
        have hcG : c ∈ G.edges := hbc.elim (fun h => h.2.1) (fun h => h.2.1)
        refine ⟨L ++ [c], by simp, ?_, ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with h | h
          · exact hsub e h
          · simp only [List.mem_singleton] at h; exact h ▸ hcG
        · intro h; rw [List.getElem_append_left hpos]; exact h0 hpos
        · intro h; simp
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
            exact harc i hlt
          · have hi_eq : i = L.length - 1 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [hi_eq, hlast (Nat.sub_lt hpos Nat.one_pos)]
            have : L.length - 1 + 1 - L.length = 0 := by omega
            simp [this, hbc]
    let R := G.edges.filter (fun f => ∃ s ∈ X, ArcReach s f)
    have hR_sub_union : R ⊆ F₁ ∪ F₂ := by
      intro f hf
      obtain ⟨hfG, s, hsX, hst⟩ := Finset.mem_filter.mp hf
      by_contra hnot
      have hsG : s ∈ G.edges := by
        rcases Finset.mem_union.mp hsX with h | h <;> exact (Finset.mem_filter.mp h).1
      obtain ⟨L, hpos, hsub, h0, hlast, harc⟩ := arcReach_to_list s f hsG hst
      exact hpath ⟨L, hpos, hsub, fun h => (h0 h) ▸ hsX,
        fun h => (hlast h) ▸ Finset.mem_sdiff.mpr ⟨hfG, hnot⟩, harc⟩
    -- Every edge `f ∈ G.edges \ R` connects endpoints in BOTH `F₁ \ R` and `F₂ \ R`
    have hedge_reach₁ : ∀ f ∈ G.edges \ R, G.Reach (F₁ \ R) (G.u f) (G.v f) := by
      intro f hf
      obtain ⟨hfG, hfR⟩ := Finset.mem_sdiff.mp hf
      by_cases hfF1 : f ∈ F₁
      · exact Relation.ReflTransGen.single ⟨f, Finset.mem_sdiff.mpr ⟨hfF1, hfR⟩, Or.inl ⟨rfl, rfl⟩⟩
      · have hf_notX1 : f ∉ X₁ := fun h =>
          hfR (Finset.mem_filter.mpr ⟨hfG, f, Finset.mem_union_left X₂ h, Relation.ReflTransGen.refl⟩)
        have hrf : G.Reach F₁ (G.u f) (G.v f) := by
          by_contra hnr
          exact hf_notX1 (Finset.mem_filter.mpr ⟨hfG, hfF1, hnr⟩)
        obtain ⟨P, hPF1, hPjoin⟩ := exists_pairJoin_of_reach G hF₁.1 hrf
        have hP_sub : P ⊆ F₁ \ R := by
          intro e heP
          refine Finset.mem_sdiff.mpr ⟨hPF1 heP, fun heR => ?_⟩
          have hnr_e : ¬ G.Reach (F₁.erase e) (G.u f) (G.v f) := by
            intro hr_e
            obtain ⟨P', hP'sub, hP'join⟩ :=
              exists_pairJoin_of_reach G ((Finset.erase_subset e F₁).trans hF₁.1) hr_e
            have hEq := pairJoin_unique_of_forest G hF₁
              (hP'sub.trans (Finset.erase_subset e F₁)) hPF1 hP'join hPjoin
            exact (Finset.mem_erase.mp (hP'sub (hEq ▸ heP))).1 rfl
          obtain ⟨_, s, hsX, hse⟩ := Finset.mem_filter.mp heR
          have hearc : exchArc e f := Or.inl ⟨hPF1 heP, hfG, hfF1, hrf, hnr_e⟩
          exact hfR (Finset.mem_filter.mpr ⟨hfG, s, hsX, Relation.ReflTransGen.tail hse hearc⟩)
        exact reach_mono G hP_sub (reach_of_pairJoin G hPjoin)
    have hedge_reach₂ : ∀ f ∈ G.edges \ R, G.Reach (F₂ \ R) (G.u f) (G.v f) := by
      intro f hf
      obtain ⟨hfG, hfR⟩ := Finset.mem_sdiff.mp hf
      by_cases hfF2 : f ∈ F₂
      · exact Relation.ReflTransGen.single ⟨f, Finset.mem_sdiff.mpr ⟨hfF2, hfR⟩, Or.inl ⟨rfl, rfl⟩⟩
      · have hf_notX2 : f ∉ X₂ := fun h =>
          hfR (Finset.mem_filter.mpr ⟨hfG, f, Finset.mem_union_right X₁ h, Relation.ReflTransGen.refl⟩)
        have hrf : G.Reach F₂ (G.u f) (G.v f) := by
          by_contra hnr
          exact hf_notX2 (Finset.mem_filter.mpr ⟨hfG, hfF2, hnr⟩)
        obtain ⟨P, hPF2, hPjoin⟩ := exists_pairJoin_of_reach G hF₂.1 hrf
        have hP_sub : P ⊆ F₂ \ R := by
          intro e heP
          refine Finset.mem_sdiff.mpr ⟨hPF2 heP, fun heR => ?_⟩
          have hnr_e : ¬ G.Reach (F₂.erase e) (G.u f) (G.v f) := by
            intro hr_e
            obtain ⟨P', hP'sub, hP'join⟩ :=
              exists_pairJoin_of_reach G ((Finset.erase_subset e F₂).trans hF₂.1) hr_e
            have hEq := pairJoin_unique_of_forest G hF₂
              (hP'sub.trans (Finset.erase_subset e F₂)) hPF2 hP'join hPjoin
            exact (Finset.mem_erase.mp (hP'sub (hEq ▸ heP))).1 rfl
          obtain ⟨_, s, hsX, hse⟩ := Finset.mem_filter.mp heR
          have hearc : exchArc e f := Or.inr ⟨hPF2 heP, hfG, hfF2, hrf, hnr_e⟩
          exact hfR (Finset.mem_filter.mpr ⟨hfG, s, hsX, Relation.ReflTransGen.tail hse hearc⟩)
        exact reach_mono G hP_sub (reach_of_pairJoin G hPjoin)
    -- Therefore `(G.edges \ R)`, `(F₁ \ R)`, and `(F₂ \ R)` have the same `Reach` and `numComps`
    have hreach_eq₁ : ∀ x y, G.Reach (F₁ \ R) x y ↔ G.Reach (G.edges \ R) x y := by
      intro x y
      constructor
      · exact reach_mono G (Finset.sdiff_subset_sdiff hF₁.1 Subset.rfl)
      · intro h
        induction h with
        | refl => exact reach_refl G _ x
        | @tail b c _ hstep ih =>
          obtain ⟨f, hf, hor⟩ := hstep
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact reach_trans G ih (hedge_reach₁ f hf)
          · exact reach_trans G ih (reach_symm G (hedge_reach₁ f hf))
    have hreach_eq₂ : ∀ x y, G.Reach (F₂ \ R) x y ↔ G.Reach (G.edges \ R) x y := by
      intro x y
      constructor
      · exact reach_mono G (Finset.sdiff_subset_sdiff hF₂.1 Subset.rfl)
      · intro h
        induction h with
        | refl => exact reach_refl G _ x
        | @tail b c _ hstep ih =>
          obtain ⟨f, hf, hor⟩ := hstep
          rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact reach_trans G ih (hedge_reach₂ f hf)
          · exact reach_trans G ih (reach_symm G (hedge_reach₂ f hf))
    have hnc1 : G.numComps (F₁ \ R) = G.numComps (G.edges \ R) := by
      unfold numComps
      congr 1; ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hcomp_eq : ∀ x, G.comp (F₁ \ R) x = G.comp (G.edges \ R) x := by
        intro x; ext y; simp only [mem_comp_iff, hreach_eq₁]
      simp_rw [hcomp_eq]
    have hnc2 : G.numComps (F₂ \ R) = G.numComps (G.edges \ R) := by
      unfold numComps
      congr 1; ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hcomp_eq : ∀ x, G.comp (F₂ \ R) x = G.comp (G.edges \ R) x := by
        intro x; ext y; simp only [mem_comp_iff, hreach_eq₂]
      simp_rw [hcomp_eq]
    -- Component count `p` vs `R.card`
    let p := G.numComps (G.edges \ R)
    have hF1R := (isForest_subset G hF₁ (Finset.sdiff_subset (t := R))).2
    have hF2R := (isForest_subset G hF₂ (Finset.sdiff_subset (t := R))).2
    rw [hnc1] at hF1R; rw [hnc2] at hF2R
    have hR_card : R.card = (F₁ ∩ R).card + (F₂ ∩ R).card := by
      have hReq : R = (F₁ ∩ R) ∪ (F₂ ∩ R) := by
        ext e; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro he
          rcases Finset.mem_union.mp (hR_sub_union he) with h | h
          · exact Or.inl ⟨h, he⟩
          · exact Or.inr ⟨h, he⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      calc R.card = ((F₁ ∩ R) ∪ (F₂ ∩ R)).card := congrArg Finset.card hReq
        _ = (F₁ ∩ R).card + (F₂ ∩ R).card :=
          Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)
    have hF1_split := Finset.card_sdiff_add_card_inter F₁ R
    have hF2_split := Finset.card_sdiff_add_card_inter F₂ R
    have hR_lt : R.card + 2 < 2 * p := by omega
    have hp_ge2 : 2 ≤ p := by omega
    -- Double-counting cuts across components `𝒫`
    let Pcomps := Finset.univ.image (G.comp (G.edges \ R))
    have hP_card : Pcomps.card = p := rfl
    have hcut_ge4 : ∀ C ∈ Pcomps, 4 ≤ (G.cut G.edges C).card := by
      intro C hC
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
      have hne1 : (G.comp (G.edges \ R) x).Nonempty :=
        ⟨x, (mem_comp_iff G _ x x).mpr (reach_refl G _ x)⟩
      have hne2 : (G.comp (G.edges \ R) x)ᶜ.Nonempty := by
        have h1lt : 1 < Pcomps.card := by omega
        obtain ⟨C₁, hC1, C₂, hC2, hne12⟩ := Finset.one_lt_card.mp h1lt
        obtain ⟨C', hC', hneCC'⟩ : ∃ C' ∈ Pcomps, C' ≠ G.comp (G.edges \ R) x := by
          by_cases h1 : C₁ = G.comp (G.edges \ R) x
          · exact ⟨C₂, hC2, fun h => hne12 (h1.trans h.symm)⟩
          · exact ⟨C₁, hC1, h1⟩
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hC'
        refine ⟨y, Finset.mem_compl.mpr fun hy => hneCC' ?_⟩
        exact comp_eq_of_reach G (reach_symm G ((mem_comp_iff G _ x y).mp hy))
      exact h4 _ hne1 hne2
    have hsum_ge : 4 * p ≤ ∑ C ∈ Pcomps, (G.cut G.edges C).card := by
      calc 4 * p = ∑ _C ∈ Pcomps, 4 := by rw [Finset.sum_const, smul_eq_mul, hP_card, mul_comm]
        _ ≤ ∑ C ∈ Pcomps, (G.cut G.edges C).card := Finset.sum_le_sum hcut_ge4
    have hcut_sub_R : ∀ C ∈ Pcomps, G.cut G.edges C ⊆ R := by
      intro C hC e he
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
      have heG : e ∈ G.edges := (Finset.mem_filter.mp he).1
      by_contra heR
      have he_cut : e ∈ G.cut (G.edges \ R) (G.comp (G.edges \ R) x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heG, heR⟩, (Finset.mem_filter.mp he).2⟩
      rw [cut_comp_eq_empty] at he_cut
      exact Finset.notMem_empty e he_cut
    have hsum_le : ∑ C ∈ Pcomps, (G.cut G.edges C).card ≤ 2 * R.card := by
      have hstep1 : ∑ C ∈ Pcomps, (G.cut G.edges C).card =
          ∑ C ∈ Pcomps, ∑ e ∈ R, if e ∈ G.cut G.edges C then 1 else 0 := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hcut_sub_R C hC h, h⟩, fun h => h.2⟩
      rw [hstep1, Finset.sum_comm]
      calc ∑ e ∈ R, ∑ C ∈ Pcomps, (if e ∈ G.cut G.edges C then 1 else 0)
          ≤ ∑ _e ∈ R, 2 := by
            refine Finset.sum_le_sum fun e _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            have hsub2 : Pcomps.filter (fun C => e ∈ G.cut G.edges C) ⊆
                {G.comp (G.edges \ R) (G.u e), G.comp (G.edges \ R) (G.v e)} := by
              intro C hC
              obtain ⟨hCP, heC⟩ := Finset.mem_filter.mp hC
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCP
              have hside := ((mem_cut_iff G G.edges (G.comp (G.edges \ R) x) e).mp heC).2
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hside with ⟨hu, _⟩ | ⟨_, hv⟩
              · exact Or.inl (comp_eq_of_reach G ((mem_comp_iff G _ x _).mp hu))
              · exact Or.inr (comp_eq_of_reach G ((mem_comp_iff G _ x _).mp hv))
            calc (Pcomps.filter (fun C => e ∈ G.cut G.edges C)).card
                ≤ ({G.comp (G.edges \ R) (G.u e), G.comp (G.edges \ R) (G.v e)} : Finset (Finset V)).card :=
                  Finset.card_le_card hsub2
              _ ≤ 2 := Finset.card_le_two
        _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- Every finite multigraph with no 1-edge cuts and no 3-edge cuts admits a 3-even-subgraph
double cover (each edge covered exactly twice). Proved by induction on `|V|` via disconnected
splitting, 2-edge-cut contraction, Nash–Williams–Tutte ($k=2$), and Jaeger's 4-flow lemma. -/
lemma exists_three_even_double_cover :
    ∀ (n : ℕ) {V : Type} [Fintype V] (G : MG V E),
      Fintype.card V = n →
      (∀ S : Finset V, (G.cut G.edges S).card ≠ 1) →
      (∀ S : Finset V, (G.cut G.edges S).card ≠ 3) →
      ∃ C₁ C₂ C₃ : Finset E,
        G.IsEven C₁ ∧ G.IsEven C₂ ∧ G.IsEven C₃ ∧
        ∀ e ∈ G.edges, (if e ∈ C₁ then 1 else 0) + (if e ∈ C₂ then 1 else 0) +
          (if e ∈ C₃ then 1 else 0) = 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hcard hno1 hno3
    by_cases hle1 : n ≤ 1
    · -- Base case `|V| ≤ 1`: `G.edges = ∅`
      refine ⟨∅, ∅, ∅, isEven_empty G, isEven_empty G, isEven_empty G, fun e he => ?_⟩
      exfalso
      have hne := G.ne e he
      have hle : Fintype.card V ≤ 1 := by omega
      exact hne (Fintype.card_le_one_iff.mp hle (G.u e) (G.v e))
    have hge2 : 2 ≤ Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hdisc : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (G.cut G.edges S).card = 0
    · -- Case 1: Disconnected (`0`-edge cut)
      obtain ⟨S, hSne, hScne, hcut0⟩ := hdisc
      have hcut_empty : G.cut G.edges S = ∅ := Finset.card_eq_zero.mp hcut0
      have hno_cross : ∀ e ∈ G.edges, G.u e ∈ S ↔ G.v e ∈ S := by
        intro e he
        by_contra hiff
        have hmem : e ∈ G.cut G.edges S := by
          rw [cut, Finset.mem_filter]
          refine ⟨he, ?_⟩
          by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S <;> simp_all
        rw [hcut_empty] at hmem
        exact Finset.notMem_empty e hmem
      obtain ⟨s0, hs0⟩ := hSne
      obtain ⟨t0, ht0⟩ := hScne
      have ht0_not : t0 ∉ S := Finset.mem_compl.mp ht0
      -- Restrict to `S` and `Sᶜ`
      let V₁ := {x : V // x ∈ S}
      let V₂ := {x : V // x ∉ S}
      let E₁ := G.edges.filter (fun e => G.u e ∈ S)
      let E₂ := G.edges.filter (fun e => G.u e ∉ S)
      let G₁ : MG V₁ E := {
        edges := E₁
        u := fun e => if h : G.u e ∈ S then ⟨G.u e, h⟩ else ⟨s0, hs0⟩
        v := fun e => if h : G.v e ∈ S then ⟨G.v e, h⟩ else ⟨s0, hs0⟩
        ne := fun e he => by
          obtain ⟨heG, huS⟩ := Finset.mem_filter.mp he
          have hvS := (hno_cross e heG).mp huS
          simp only [dif_pos huS, dif_pos hvS]
          intro h; exact G.ne e heG (congrArg Subtype.val h)
      }
      let G₂ : MG V₂ E := {
        edges := E₂
        u := fun e => if h : G.u e ∉ S then ⟨G.u e, h⟩ else ⟨t0, ht0_not⟩
        v := fun e => if h : G.v e ∉ S then ⟨G.v e, h⟩ else ⟨t0, ht0_not⟩
        ne := fun e he => by
          obtain ⟨heG, huS⟩ := Finset.mem_filter.mp he
          have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
          simp only [dif_pos huS, dif_pos hvS]
          intro h; exact G.ne e heG (congrArg Subtype.val h)
      }
      have hcard1 : Fintype.card V₁ < n := by
        rw [Fintype.card_subtype, ← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun h => ht0_not (by rw [show S = Finset.univ by simpa using h]; exact Finset.mem_univ t0)⟩)
      have hcard2 : Fintype.card V₂ < n := by
        rw [Fintype.card_subtype, ← hcard]
        have hlt : (Finset.univ.filter (fun x : V => x ∉ S)).card < Finset.univ.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h => by
              have : s0 ∈ Finset.univ.filter (fun x : V => x ∉ S) := by rw [h]; exact Finset.mem_univ s0
              exact (Finset.mem_filter.mp this).2 hs0⟩)
        exact hlt
      have hcut1_eq : ∀ T : Finset V₁,
          G₁.cut G₁.edges T = G.cut G.edges (T.image Subtype.val) := by
        intro T; ext e
        rw [mem_cut_iff, mem_cut_iff]
        simp only [Finset.mem_filter, Finset.mem_image, G₁, E₁]
        constructor
        · rintro ⟨⟨heG, huS⟩, hside⟩
          have hvS := (hno_cross e heG).mp huS
          simp only [dif_pos huS, dif_pos hvS] at hside
          refine ⟨heG, ?_⟩
          rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨⟨⟨G.u e, huS⟩, hu, rfl⟩, fun ⟨a, ha, hval⟩ => hv ((show (⟨G.v e, hvS⟩ : V₁) = a from Subtype.ext hval.symm) ▸ ha)⟩
          · exact Or.inr ⟨fun ⟨a, ha, hval⟩ => hu ((show (⟨G.u e, huS⟩ : V₁) = a from Subtype.ext hval.symm) ▸ ha), ⟨⟨G.v e, hvS⟩, hv, rfl⟩⟩
        · rintro ⟨heG, hside⟩
          have huS : G.u e ∈ S := by
            rcases hside with ⟨⟨a, _, ha⟩, _⟩ | ⟨_, ⟨a, _, ha⟩⟩
            · exact ha ▸ a.2
            · exact (hno_cross e heG).mpr (ha ▸ a.2)
          have hvS := (hno_cross e heG).mp huS
          refine ⟨⟨heG, huS⟩, ?_⟩
          simp only [dif_pos huS, dif_pos hvS]
          rcases hside with ⟨⟨a, haT, ha⟩, hv⟩ | ⟨hu, ⟨a, haT, ha⟩⟩
          · exact Or.inl ⟨(show (⟨G.u e, huS⟩ : V₁) = a from Subtype.ext ha.symm) ▸ haT, fun h => hv ⟨⟨G.v e, hvS⟩, h, rfl⟩⟩
          · exact Or.inr ⟨fun h => hu ⟨⟨G.u e, huS⟩, h, rfl⟩, (show (⟨G.v e, hvS⟩ : V₁) = a from Subtype.ext ha.symm) ▸ haT⟩
      have hcut2_eq : ∀ T : Finset V₂,
          G₂.cut G₂.edges T = G.cut G.edges (T.image Subtype.val) := by
        intro T; ext e
        rw [mem_cut_iff, mem_cut_iff]
        simp only [Finset.mem_filter, Finset.mem_image, G₂, E₂]
        constructor
        · rintro ⟨⟨heG, huS⟩, hside⟩
          have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
          simp only [dif_pos huS, dif_pos hvS] at hside
          refine ⟨heG, ?_⟩
          rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨⟨⟨G.u e, huS⟩, hu, rfl⟩, fun ⟨a, ha, hval⟩ => hv ((show (⟨G.v e, hvS⟩ : V₂) = a from Subtype.ext hval.symm) ▸ ha)⟩
          · exact Or.inr ⟨fun ⟨a, ha, hval⟩ => hu ((show (⟨G.u e, huS⟩ : V₂) = a from Subtype.ext hval.symm) ▸ ha), ⟨⟨G.v e, hvS⟩, hv, rfl⟩⟩
        · rintro ⟨heG, hside⟩
          have huS : G.u e ∉ S := by
            rcases hside with ⟨⟨a, _, ha⟩, _⟩ | ⟨_, ⟨a, _, ha⟩⟩
            · exact ha ▸ a.2
            · exact mt (hno_cross e heG).mp (ha ▸ a.2)
          have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
          refine ⟨⟨heG, huS⟩, ?_⟩
          simp only [dif_pos huS, dif_pos hvS]
          rcases hside with ⟨⟨a, haT, ha⟩, hv⟩ | ⟨hu, ⟨a, haT, ha⟩⟩
          · exact Or.inl ⟨(show (⟨G.u e, huS⟩ : V₂) = a from Subtype.ext ha.symm) ▸ haT, fun h => hv ⟨⟨G.v e, hvS⟩, h, rfl⟩⟩
          · exact Or.inr ⟨fun h => hu ⟨⟨G.u e, huS⟩, h, rfl⟩, (show (⟨G.v e, hvS⟩ : V₂) = a from Subtype.ext ha.symm) ▸ haT⟩
      obtain ⟨A₁, A₂, A₃, hA1, hA2, hA3, hAcov⟩ := ih (Fintype.card V₁) hcard1 G₁ rfl
        (fun T => by rw [hcut1_eq]; exact hno1 _)
        (fun T => by rw [hcut1_eq]; exact hno3 _)
      obtain ⟨B₁, B₂, B₃, hB1, hB2, hB3, hBcov⟩ := ih (Fintype.card V₂) hcard2 G₂ rfl
        (fun T => by rw [hcut2_eq]; exact hno1 _)
        (fun T => by rw [hcut2_eq]; exact hno3 _)
      have hcomb_even : ∀ (A B : Finset E), G₁.IsEven A → G₂.IsEven B → G.IsEven (A ∪ B) := by
        intro A B hA hB
        refine ⟨Finset.union_subset (hA.1.trans (Finset.filter_subset _ _))
                                    (hB.1.trans (Finset.filter_subset _ _)), fun x => ?_⟩
        by_cases hxS : x ∈ S
        · have hdeg_eq : G.deg (A ∪ B) x = G₁.deg A ⟨x, hxS⟩ := by
            unfold deg; apply congrArg Finset.card; apply Finset.ext; intro e
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_union]
            simp only [inc, G₁]
            constructor
            · rintro ⟨heA | heB, hinc⟩
              · obtain ⟨heG, huS⟩ := Finset.mem_filter.mp (hA.1 heA)
                have hvS := (hno_cross e heG).mp huS
                simp only [dif_pos huS, dif_pos hvS]
                exact ⟨heA, hinc.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))⟩
              · obtain ⟨heG, huS⟩ := Finset.mem_filter.mp (hB.1 heB)
                have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
                rcases hinc with rfl | rfl <;> contradiction
            · rintro ⟨heA, hinc⟩
              obtain ⟨heG, huS⟩ := Finset.mem_filter.mp (hA.1 heA)
              have hvS := (hno_cross e heG).mp huS
              simp only [dif_pos huS, dif_pos hvS] at hinc
              exact ⟨Or.inl heA, hinc.elim (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))⟩
          rw [hdeg_eq]; exact hA.2 ⟨x, hxS⟩
        · have hdeg_eq : G.deg (A ∪ B) x = G₂.deg B ⟨x, hxS⟩ := by
            unfold deg; apply congrArg Finset.card; apply Finset.ext; intro e
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_union]
            simp only [inc, G₂]
            constructor
            · rintro ⟨heA | heB, hinc⟩
              · obtain ⟨heG, huS⟩ := Finset.mem_filter.mp (hA.1 heA)
                have hvS := (hno_cross e heG).mp huS
                rcases hinc with rfl | rfl <;> contradiction
              · obtain ⟨heG, huS⟩ := Finset.mem_filter.mp (hB.1 heB)
                have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
                simp only [dif_pos huS, dif_pos hvS]
                exact ⟨heB, hinc.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))⟩
            · rintro ⟨heB, hinc⟩
              obtain ⟨heG, huS⟩ := Finset.mem_filter.mp (hB.1 heB)
              have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
              simp only [dif_pos huS, dif_pos hvS] at hinc
              exact ⟨Or.inr heB, hinc.elim (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))⟩
          rw [hdeg_eq]; exact hB.2 ⟨x, hxS⟩
      refine ⟨A₁ ∪ B₁, A₂ ∪ B₂, A₃ ∪ B₃,
        hcomb_even A₁ B₁ hA1 hB1, hcomb_even A₂ B₂ hA2 hB2, hcomb_even A₃ B₃ hA3 hB3,
        fun e he => ?_⟩
      by_cases huS : G.u e ∈ S
      · have he1 : e ∈ G₁.edges := Finset.mem_filter.mpr ⟨he, huS⟩
        have hnotB : ∀ B, B ⊆ G₂.edges → e ∉ B := fun B hB h =>
          (Finset.mem_filter.mp (hB h)).2 huS
        have := hAcov e he1
        simp only [Finset.mem_union, hnotB B₁ hB1.1, hnotB B₂ hB2.1, hnotB B₃ hB3.1, or_false]
        exact this
      · have he2 : e ∈ G₂.edges := Finset.mem_filter.mpr ⟨he, huS⟩
        have hnotA : ∀ A, A ⊆ G₁.edges → e ∉ A := fun A hA h =>
          huS (Finset.mem_filter.mp (hA h)).2
        have := hBcov e he2
        simp only [Finset.mem_union, hnotA A₁ hA1.1, hnotA A₂ hA2.1, hnotA A₃ hA3.1, false_or]
        exact this
    · by_cases hcut2 : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (G.cut G.edges S).card = 2
      · -- Case 2: 2-edge cut `{e₁, e₂}` — contract `e₁`
        obtain ⟨S, _, _, hcut2_card⟩ := hcut2
        obtain ⟨e₁, e₂, hne12, hcut_eq⟩ := Finset.card_eq_two.mp hcut2_card
        have he1_cut : e₁ ∈ G.cut G.edges S := by rw [hcut_eq]; simp
        have he2_cut : e₂ ∈ G.cut G.edges S := by rw [hcut_eq]; simp
        have he1G : e₁ ∈ G.edges := (Finset.mem_filter.mp he1_cut).1
        have he2G : e₂ ∈ G.edges := (Finset.mem_filter.mp he2_cut).1
        let u₁ := G.u e₁
        let v₁ := G.v e₁
        have huv_ne : u₁ ≠ v₁ := G.ne e₁ he1G
        let V' := {x : V // x ≠ v₁}
        let f : V → V' := fun x => if h : x = v₁ then ⟨u₁, huv_ne⟩ else ⟨x, h⟩
        let G' := G.map f
        have hcard' : Fintype.card V' < n := by
          rw [Fintype.card_subtype, ← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, fun h => by
              have : v₁ ∈ Finset.univ.filter (fun x : V => x ≠ v₁) := by rw [h]; exact Finset.mem_univ v₁
              exact (Finset.mem_filter.mp this).2 rfl⟩)
        obtain ⟨C₁', C₂', C₃', hC1', hC2', hC3', hcov'⟩ := ih (Fintype.card V') hcard' G' rfl
          (fun T => by rw [map_cut_eq]; exact hno1 _)
          (fun T => by rw [map_cut_eq]; exact hno3 _)
        -- Helper facts about `f` and `G'`
        have hf_eq_iff : ∀ a b : V, f a = f b ↔
            a = b ∨ (a = u₁ ∧ b = v₁) ∨ (a = v₁ ∧ b = u₁) := by
          intro a b
          by_cases ha : a = v₁ <;> by_cases hb : b = v₁
          · subst ha; subst hb; simp [f]
          · subst ha; simp only [f, dif_pos rfl, dif_neg hb]
            constructor
            · intro h; exact Or.inr (Or.inr ⟨trivial, (congrArg Subtype.val h).symm⟩)
            · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
              · exact absurd h.symm hb
              · exact absurd h2 hb
              · exact Subtype.ext h2.symm
          · subst hb; simp only [f, dif_neg ha, dif_pos rfl]
            constructor
            · intro h; exact Or.inr (Or.inl ⟨congrArg Subtype.val h, trivial⟩)
            · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact absurd h ha
              · exact Subtype.ext h1
              · exact absurd h1 ha
          · simp only [f, dif_neg ha, dif_neg hb]
            constructor
            · intro h; exact Or.inl (congrArg Subtype.val h)
            · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
              · exact Subtype.ext h
              · exact absurd h2 hb
              · exact absurd h1 ha
        have he1_not_G' : e₁ ∉ G'.edges := by
          intro h
          exact ((mem_map_edges_iff G f e₁).mp h).2 ((hf_eq_iff u₁ v₁).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hdeg_other : ∀ (A : Finset E) (x : V) (hxu : x ≠ u₁) (hxv : x ≠ v₁),
            G.deg A x = G'.deg A ⟨x, hxv⟩ := by
          intro A x hxu hxv
          unfold deg; apply congrArg Finset.card; apply Finset.ext; intro e
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [inc, G', MG.map]
          constructor
          · rintro ⟨heA, rfl | rfl⟩
            · exact ⟨heA, Or.inl (by simp [f, hxv])⟩
            · exact ⟨heA, Or.inr (by simp [f, hxv])⟩
          · rintro ⟨heA, hu | hv⟩
            · refine ⟨heA, Or.inl ?_⟩
              have := (hf_eq_iff (G.u e) x).mp (by simpa [f, hxv] using hu)
              rcases this with h | ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact absurd h hxv
              · exact absurd h hxu
            · refine ⟨heA, Or.inr ?_⟩
              have := (hf_eq_iff (G.v e) x).mp (by simpa [f, hxv] using hv)
              rcases this with h | ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact absurd h hxv
              · exact absurd h hxu
        have hdeg_sum_uv : ∀ (A : Finset E), A ⊆ G'.edges →
            G.deg A u₁ + G.deg A v₁ = G'.deg A ⟨u₁, huv_ne⟩ := by
          intro A hA
          unfold deg
          rw [← Finset.card_union_of_disjoint]
          · apply congrArg Finset.card; apply Finset.ext; intro e
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
            simp only [inc, G', MG.map]
            constructor
            · rintro (⟨heA, hinc⟩ | ⟨heA, hinc⟩)
              · refine ⟨heA, ?_⟩
                rcases hinc with h | h
                · exact Or.inl (by simp [f, h, huv_ne])
                · exact Or.inr (by simp [f, h, huv_ne])
              · refine ⟨heA, ?_⟩
                rcases hinc with h | h
                · exact Or.inl (by simp [f, h])
                · exact Or.inr (by simp [f, h])
            · rintro ⟨heA, hu | hv⟩
              · have := (hf_eq_iff (G.u e) u₁).mp (by simpa [f, huv_ne] using hu)
                rcases this with h | ⟨_, h⟩ | ⟨h, _⟩
                · exact Or.inl ⟨heA, Or.inl h⟩
                · exact absurd h huv_ne
                · exact Or.inr ⟨heA, Or.inl h⟩
              · have := (hf_eq_iff (G.v e) u₁).mp (by simpa [f, huv_ne] using hv)
                rcases this with h | ⟨_, h⟩ | ⟨h, _⟩
                · exact Or.inl ⟨heA, Or.inr h⟩
                · exact absurd h huv_ne
                · exact Or.inr ⟨heA, Or.inr h⟩
          · rw [Finset.disjoint_left]
            intro e he1 he2
            obtain ⟨heA, hi1⟩ := Finset.mem_filter.mp he1
            obtain ⟨_, hi2⟩ := Finset.mem_filter.mp he2
            have hne_f := ((mem_map_edges_iff G f e).mp (hA heA)).2
            have hne_uv := G.ne e ((mem_map_edges_iff G f e).mp (hA heA)).1
            unfold inc at hi1 hi2
            rcases hi1 with hu1 | hv1 <;> rcases hi2 with hu2 | hv2
            · exact huv_ne (hu1.symm.trans hu2)
            · exact hne_f ((hf_eq_iff (G.u e) (G.v e)).mpr (Or.inr (Or.inl ⟨hu1, hv2⟩)))
            · exact hne_f ((hf_eq_iff (G.u e) (G.v e)).mpr (Or.inr (Or.inr ⟨hu2, hv1⟩)))
            · exact huv_ne (hv1.symm.trans hv2)
        have huv_one_in_S : (u₁ ∈ S ∧ v₁ ∉ S) ∨ (u₁ ∉ S ∧ v₁ ∈ S) :=
          ((mem_cut_iff G G.edges S e₁).mp he1_cut).2
        -- Helper: if `A ⊆ G.edges`, every `x ≠ u₁, v₁` has even `G.deg A x`,
        -- `(G.cut A S).card` is even, and `G.deg A u₁ + G.deg A v₁` is even, then `G.IsEven A`.
        have lift_even : ∀ (A : Finset E), A ⊆ G.edges →
            (∀ x, x ≠ u₁ → x ≠ v₁ → Even (G.deg A x)) →
            Even (G.cut A S).card →
            Even (G.deg A u₁ + G.deg A v₁) →
            G.IsEven A := by
          intro A hAG hother hcut_ev hsum_ev
          have hmod := cut_card_mod2_eq_sum_deg G hAG S
          have hcut_m : (G.cut A S).card % 2 = 0 := Nat.even_iff.mp hcut_ev
          have hsum_m : (∑ x ∈ S, G.deg A x) % 2 = 0 := by omega
          have hS_ev : ∀ w ∈ S, (w = u₁ ∧ v₁ ∉ S) ∨ (w = v₁ ∧ u₁ ∉ S) → Even (G.deg A w) := by
            intro w hwS hw_cond
            rw [← Finset.add_sum_erase _ _ hwS] at hsum_m
            have hrest_ev : Even (∑ x ∈ S.erase w, G.deg A x) := by
              apply Finset.even_sum
              intro x hx
              obtain ⟨hxw, hxS⟩ := Finset.mem_erase.mp hx
              rcases hw_cond with ⟨rfl, hvnot⟩ | ⟨rfl, hunot⟩
              · exact hother x hxw (fun h => hvnot (h ▸ hxS))
              · exact hother x (fun h => hunot (h ▸ hxS)) hxw
            have hrm := Nat.even_iff.mp hrest_ev
            exact Nat.even_iff.mpr (by omega)
          have hu_ev : Even (G.deg A u₁) ∧ Even (G.deg A v₁) := by
            rcases huv_one_in_S with ⟨huS, hvS⟩ | ⟨huS, hvS⟩
            · have h1 := hS_ev u₁ huS (Or.inl ⟨rfl, hvS⟩)
              have hm1 := Nat.even_iff.mp h1
              have hms := Nat.even_iff.mp hsum_ev
              exact ⟨h1, Nat.even_iff.mpr (by omega)⟩
            · have h2 := hS_ev v₁ hvS (Or.inr ⟨rfl, huS⟩)
              have hm2 := Nat.even_iff.mp h2
              have hms := Nat.even_iff.mp hsum_ev
              exact ⟨Nat.even_iff.mpr (by omega), h2⟩
          refine ⟨hAG, fun x => ?_⟩
          by_cases hxu : x = u₁
          · exact hxu ▸ hu_ev.1
          · by_cases hxv : x = v₁
            · exact hxv ▸ hu_ev.2
            · exact hother x hxu hxv
        -- Every edge `e ∈ G.edges \ G'.edges` lies in `{e₁, e₂}`
        have hnotG'_in_cut : ∀ e ∈ G.edges, e ∉ G'.edges → e = e₁ ∨ e = e₂ := by
          intro e heG henot
          have hfeq : f (G.u e) = f (G.v e) := by
            by_contra hne
            exact henot ((mem_map_edges_iff G f e).mpr ⟨heG, hne⟩)
          have hor := (hf_eq_iff (G.u e) (G.v e)).mp hfeq
          have hne_e := G.ne e heG
          have he_cut : e ∈ G.cut G.edges S := by
            rw [mem_cut_iff]
            refine ⟨heG, ?_⟩
            rcases hor with h | ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact absurd h hne_e
            · rwa [hu, hv]
            · rw [hu, hv]; rcases huv_one_in_S with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩
          rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at he_cut
          exact he_cut
        by_cases he2_G' : e₂ ∈ G'.edges
        · -- Subcase B2: `e₂ ∈ G'.edges` (non-parallel); put `e₁ ∈ Cᵢ ↔ e₂ ∈ Cᵢ'`
          let liftC : Finset E → Finset E := fun C' => if e₂ ∈ C' then insert e₁ C' else C'
          have hlift_even : ∀ C', G'.IsEven C' → G.IsEven (liftC C') := by
            intro C' hC'
            have hC'G : C' ⊆ G.edges := hC'.1.trans (map_edges_subset G f)
            have he1_not_C' : e₁ ∉ C' := fun h => he1_not_G' (hC'.1 h)
            by_cases he2C : e₂ ∈ C'
            · simp only [liftC, if_pos he2C]
              refine lift_even (insert e₁ C') (Finset.insert_subset he1G hC'G) ?_ ?_ ?_
              · intro x hxu hxv
                rw [deg_insert_of_notMem G he1_not_C' x]
                have hni : ¬ G.inc e₁ x := by unfold inc; simp [u₁, v₁] at hxu hxv; tauto
                rw [if_neg hni, add_zero, hdeg_other C' x hxu hxv]
                exact hC'.2 ⟨x, hxv⟩
              · have hcutC : G.cut (insert e₁ C') S = {e₁, e₂} := by
                  ext e; constructor
                  · intro he
                    have : e ∈ G.cut G.edges S :=
                      Finset.mem_filter.mpr ⟨(Finset.insert_subset he1G hC'G) (Finset.mem_filter.mp he).1,
                        (Finset.mem_filter.mp he).2⟩
                    rwa [hcut_eq] at this
                  · intro he
                    rw [Finset.mem_insert, Finset.mem_singleton] at he
                    rcases he with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, (Finset.mem_filter.mp he1_cut).2⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem he2C, (Finset.mem_filter.mp he2_cut).2⟩
                rw [hcutC, Finset.card_pair hne12]; exact ⟨1, rfl⟩
              · rw [deg_insert_of_notMem G he1_not_C' u₁, deg_insert_of_notMem G he1_not_C' v₁]
                have hiu : G.inc e₁ u₁ := Or.inl rfl
                have hiv : G.inc e₁ v₁ := Or.inr rfl
                rw [if_pos hiu, if_pos hiv]
                have hsum := hdeg_sum_uv C' hC'.1
                have hev := hC'.2 ⟨u₁, huv_ne⟩
                rw [Nat.even_iff] at hev ⊢; omega
            · simp only [liftC, if_neg he2C]
              refine lift_even C' hC'G ?_ ?_ ?_
              · intro x hxu hxv
                rw [hdeg_other C' x hxu hxv]; exact hC'.2 ⟨x, hxv⟩
              · have hcutC : G.cut C' S = ∅ := by
                  ext e; simp only [Finset.notMem_empty, iff_false]
                  intro he
                  have heGcut : e ∈ G.cut G.edges S :=
                    Finset.mem_filter.mpr ⟨hC'G (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
                  rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at heGcut
                  rcases heGcut with rfl | rfl
                  · exact he1_not_C' (Finset.mem_filter.mp he).1
                  · exact he2C (Finset.mem_filter.mp he).1
                rw [hcutC, Finset.card_empty]; exact ⟨0, rfl⟩
              · rw [hdeg_sum_uv C' hC'.1]; exact hC'.2 ⟨u₁, huv_ne⟩
          refine ⟨liftC C₁', liftC C₂', liftC C₃',
            hlift_even C₁' hC1', hlift_even C₂' hC2', hlift_even C₃' hC3', fun e he => ?_⟩
          by_cases he1 : e = e₁
          · rw [he1]
            have hnot1 : e₁ ∉ C₁' := fun hm => he1_not_G' (hC1'.1 hm)
            have hnot2 : e₁ ∉ C₂' := fun hm => he1_not_G' (hC2'.1 hm)
            have hnot3 : e₁ ∉ C₃' := fun hm => he1_not_G' (hC3'.1 hm)
            have h1 : e₁ ∈ liftC C₁' ↔ e₂ ∈ C₁' := by by_cases h : e₂ ∈ C₁' <;> simp [liftC, h, hnot1]
            have h2 : e₁ ∈ liftC C₂' ↔ e₂ ∈ C₂' := by by_cases h : e₂ ∈ C₂' <;> simp [liftC, h, hnot2]
            have h3 : e₁ ∈ liftC C₃' ↔ e₂ ∈ C₃' := by by_cases h : e₂ ∈ C₃' <;> simp [liftC, h, hnot3]
            simp only [h1, h2, h3]
            exact hcov' e₂ he2_G'
          · have heG' : e ∈ G'.edges := by
              by_contra hnot
              rcases hnotG'_in_cut e he hnot with rfl | rfl
              · exact he1 rfl
              · exact hnot he2_G'
            have hmem_lift : ∀ C', e ∈ liftC C' ↔ e ∈ C' := fun C' => by
              by_cases h : e₂ ∈ C' <;> simp [liftC, h, he1]
            simp only [hmem_lift]
            exact hcov' e heG'
        · -- Subcase B1: `e₂ ∉ G'.edges` (parallel to `e₁`); `{e₁, e₂}` is a 2-cycle!
          have he2_ends : (G.u e₂ = u₁ ∧ G.v e₂ = v₁) ∨ (G.u e₂ = v₁ ∧ G.v e₂ = u₁) := by
            have hfeq : f (G.u e₂) = f (G.v e₂) := by
              by_contra hne; exact he2_G' ((mem_map_edges_iff G f e₂).mpr ⟨he2G, hne⟩)
            exact ((hf_eq_iff (G.u e₂) (G.v e₂)).mp hfeq).resolve_left (G.ne e₂ he2G)
          have hlift_base : ∀ C', G'.IsEven C' → G.IsEven C' := by
            intro C' hC'
            refine lift_even C' (hC'.1.trans (map_edges_subset G f)) ?_ ?_ ?_
            · intro x hxu hxv; rw [hdeg_other C' x hxu hxv]; exact hC'.2 ⟨x, hxv⟩
            · have hcutC : G.cut C' S = ∅ := by
                ext e; simp only [Finset.notMem_empty, iff_false]
                intro he
                have heGcut : e ∈ G.cut G.edges S :=
                  Finset.mem_filter.mpr ⟨(hC'.1.trans (map_edges_subset G f)) (Finset.mem_filter.mp he).1,
                    (Finset.mem_filter.mp he).2⟩
                rw [hcut_eq, Finset.mem_insert, Finset.mem_singleton] at heGcut
                rcases heGcut with rfl | rfl
                · exact he1_not_G' (hC'.1 (Finset.mem_filter.mp he).1)
                · exact he2_G' (hC'.1 (Finset.mem_filter.mp he).1)
              rw [hcutC, Finset.card_empty]; exact ⟨0, rfl⟩
            · rw [hdeg_sum_uv C' hC'.1]; exact hC'.2 ⟨u₁, huv_ne⟩
          have h2cyc_ev : G.IsEven ({e₁, e₂} : Finset E) := by
            refine ⟨Finset.insert_subset he1G (Finset.singleton_subset_iff.mpr he2G), fun x => ?_⟩
            rw [deg_insert_of_notMem G (by simpa using hne12) x]
            change Even (G.deg (insert e₂ ∅) x + if G.inc e₁ x then 1 else 0)
            rw [deg_insert_of_notMem G (Finset.notMem_empty e₂) x, deg_empty, zero_add]
            have hinc_eq : G.inc e₁ x ↔ G.inc e₂ x := by
              unfold inc
              rcases he2_ends with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · simp only [hu, hv, u₁, v₁]
              · simp only [hu, hv, u₁, v₁]; exact or_comm
            by_cases h : G.inc e₁ x
            · rw [if_pos h, if_pos (hinc_eq.mp h)]; exact ⟨1, rfl⟩
            · rw [if_neg h, if_neg (mt hinc_eq.mpr h)]; exact ⟨0, rfl⟩
          have hadd_2cyc : ∀ C', G'.IsEven C' → G.IsEven (insert e₁ (insert e₂ C')) := by
            intro C' hC'
            have hbase := hlift_base C' hC'
            have hsd : symmDiff C' ({e₁, e₂} : Finset E) = insert e₁ (insert e₂ C') := by
              ext e; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
              have h1 : e₁ ∉ C' := fun h => he1_not_G' (hC'.1 h)
              have h2 : e₂ ∉ C' := fun h => he2_G' (hC'.1 h)
              constructor
              · rintro (⟨heC, _⟩ | ⟨rfl | rfl, _⟩)
                · exact Or.inr (Or.inr heC)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              · rintro (rfl | rfl | heC)
                · exact Or.inr ⟨Or.inl rfl, h1⟩
                · exact Or.inr ⟨Or.inr rfl, h2⟩
                · exact Or.inl ⟨heC, by rintro (rfl | rfl); exact h1 heC; exact h2 heC⟩
            rw [← hsd]
            exact isEven_symmDiff G hbase h2cyc_ev
          refine ⟨insert e₁ (insert e₂ C₁'), insert e₁ (insert e₂ C₂'), C₃',
            hadd_2cyc C₁' hC1', hadd_2cyc C₂' hC2', hlift_base C₃' hC3', fun e he => ?_⟩
          by_cases he1 : e = e₁
          · rw [he1]
            have h3 : e₁ ∉ C₃' := fun h => he1_not_G' (hC3'.1 h)
            simp [h3]
          · by_cases he2 : e = e₂
            · rw [he2]
              have h3 : e₂ ∉ C₃' := fun h => he2_G' (hC3'.1 h)
              simp [h3]
            · have heG' : e ∈ G'.edges := by
                by_contra hnot
                rcases hnotG'_in_cut e he hnot with rfl | rfl
                · exact he1 rfl
                · exact he2 rfl
              simp only [Finset.mem_insert, he1, he2, false_or]
              exact hcov' e heG'
      · -- Case 3: 4-edge-connected! Apply Nash–Williams–Tutte ($k = 2$) + Jaeger's 4-flow lemma!
        have h4 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 4 ≤ (G.cut G.edges S).card := by
          intro S hSne hScne
          have h0 : (G.cut G.edges S).card ≠ 0 := fun h => hdisc ⟨S, hSne, hScne, h⟩
          have h1 := hno1 S
          have h2 : (G.cut G.edges S).card ≠ 2 := fun h => hcut2 ⟨S, hSne, hScne, h⟩
          have h3 := hno3 S
          omega
        obtain ⟨T₁, T₂, hT₁, hT₂, hsp₁, hsp₂, hdisj⟩ := exists_two_disjoint_spanning_trees G h4
        exact three_even_double_cover_of_two_spanning_trees G hT₁ hT₂ hsp₁ hsp₂ hdisj

/- ### Pillar 3: Sebő (1987) Proof of Seymour's (1981) Bipartite T-Cut Packing Theorem -/

def oddSet [Fintype V] (G : MG V E) (A : Finset E) : Finset V :=
  Finset.univ.filter (fun x => Odd (G.deg A x))

lemma mem_oddSet_iff [Fintype V] (G : MG V E) (A : Finset E) (x : V) :
    x ∈ G.oddSet A ↔ Odd (G.deg A x) := by
  simp [oddSet]

lemma isTJoin_iff_oddSet [Fintype V] (G : MG V E) (T : Finset V) (A : Finset E) :
    G.IsTJoin T A ↔ A ⊆ G.edges ∧ G.oddSet A = T := by
  unfold IsTJoin
  constructor
  · rintro ⟨hsub, hdeg⟩
    refine ⟨hsub, Finset.ext fun x => ?_⟩
    rw [mem_oddSet_iff]; exact hdeg x
  · rintro ⟨hsub, heq⟩
    refine ⟨hsub, fun x => ?_⟩
    rw [← mem_oddSet_iff, heq]

lemma oddSet_empty [Fintype V] (G : MG V E) : G.oddSet ∅ = ∅ := by
  ext x; simp [mem_oddSet_iff, deg_empty]

lemma isEven_iff_oddSet_empty [Fintype V] (G : MG V E) (A : Finset E) :
    G.IsEven A ↔ A ⊆ G.edges ∧ G.oddSet A = ∅ := by
  unfold IsEven
  constructor
  · rintro ⟨hsub, hev⟩
    refine ⟨hsub, Finset.ext fun x => ?_⟩
    simp [mem_oddSet_iff, Nat.not_odd_iff_even.mpr (hev x)]
  · rintro ⟨hsub, hem⟩
    refine ⟨hsub, fun x => ?_⟩
    have hx : x ∉ G.oddSet A := by rw [hem]; exact Finset.notMem_empty x
    exact Nat.not_odd_iff_even.mp (mt (mem_oddSet_iff G A x).mpr hx)

lemma oddSet_symmDiff [Fintype V] (G : MG V E) (A B : Finset E) :
    G.oddSet (symmDiff A B) = symmDiff (G.oddSet A) (G.oddSet B) := by
  ext x
  rw [mem_oddSet_iff, Finset.mem_symmDiff, mem_oddSet_iff, mem_oddSet_iff]
  rw [Nat.odd_iff, Nat.odd_iff, Nat.odd_iff, deg_symmDiff_mod2]
  have ha := Nat.mod_two_eq_zero_or_one (G.deg A x)
  have hb := Nat.mod_two_eq_zero_or_one (G.deg B x)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, Nat.add_mod]

lemma isTJoin_symmDiff [Fintype V] (G : MG V E) {T₁ T₂ : Finset V} {A₁ A₂ : Finset E}
    (h1 : G.IsTJoin T₁ A₁) (h2 : G.IsTJoin T₂ A₂) :
    G.IsTJoin (symmDiff T₁ T₂) (symmDiff A₁ A₂) := by
  rw [isTJoin_iff_oddSet] at h1 h2 ⊢
  refine ⟨fun e he => ?_, by rw [oddSet_symmDiff, h1.2, h2.2]⟩
  rw [Finset.mem_symmDiff] at he
  exact he.elim (fun h => h1.1 h.1) (fun h => h2.1 h.1)

lemma oddSet_singleton [Fintype V] (G : MG V E) {e : E} (he : e ∈ G.edges) :
    G.oddSet {e} = pairT (G.u e) (G.v e) := by
  ext x
  rw [mem_oddSet_iff, mem_pairT_iff]
  have hdeg : G.deg {e} x = if G.inc e x then 1 else 0 := by
    change G.deg (insert e ∅) x = if G.inc e x then 1 else 0
    rw [deg_insert_of_notMem G (Finset.notMem_empty e) x, deg_empty, zero_add]
  rw [hdeg]
  have hne : G.u e ≠ G.v e := G.ne e he
  unfold inc
  by_cases hxu : x = G.u e <;> by_cases hxv : x = G.v e
  · exact absurd (hxu.symm.trans hxv) hne
  · have hi : G.u e = x ∨ G.v e = x := Or.inl hxu.symm
    rw [if_pos hi]; simp [hxu, hne]
  · have hi : G.u e = x ∨ G.v e = x := Or.inr hxv.symm
    rw [if_pos hi]; simp [hxv, hne.symm]
  · have hi : ¬(G.u e = x ∨ G.v e = x) := by tauto
    rw [if_neg hi]; simp [hxu, hxv]

lemma symmDiff_pairT (a b c : V) :
    symmDiff (pairT a b) (pairT b c) = pairT a c := by
  ext z
  rw [Finset.mem_symmDiff, mem_pairT_iff, mem_pairT_iff, mem_pairT_iff]
  have h : ∀ (P Q R : Prop), ((P ≠ Q) ∧ ¬(Q ≠ R)) ∨ ((Q ≠ R) ∧ ¬(P ≠ Q)) ↔ (P ≠ R) := by
    intro P Q R; by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]
  exact h (z = a) (z = b) (z = c)

lemma symmDiff_cancel_left (T A B : Finset V) :
    symmDiff (symmDiff T A) (symmDiff T B) = symmDiff A B := by
  rw [symmDiff_assoc, symmDiff_comm A (symmDiff T B), ← symmDiff_assoc,
    symmDiff_symmDiff_cancel_left, symmDiff_comm]

lemma filter_symmDiff (A B : Finset V) (p : V → Prop) [DecidablePred p] :
    symmDiff (A.filter p) (B.filter p) = (symmDiff A B).filter p := by
  ext x
  rw [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_symmDiff]
  tauto

lemma exists_min_tjoin [Fintype V] (G : MG V E) (T : Finset V) (h : ∃ J, G.IsTJoin T J) :
    ∃ J, G.IsTJoin T J ∧ ∀ J', G.IsTJoin T J' → J.card ≤ J'.card := by
  let S := G.edges.powerset.filter (fun J => G.IsTJoin T J)
  have hne : S.Nonempty := by
    obtain ⟨J, hJ⟩ := h
    exact ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ.1, hJ⟩⟩
  obtain ⟨J, hJS, hmin⟩ := S.exists_min_image Finset.card hne
  refine ⟨J, (Finset.mem_filter.mp hJS).2, fun J' hJ' => ?_⟩
  exact hmin J' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ'.1, hJ'⟩)

noncomputable def tau [Fintype V] (G : MG V E) (T : Finset V) : ℕ :=
  if h : ∃ J, G.IsTJoin T J then (exists_min_tjoin G T h).choose.card else 0

lemma tau_le [Fintype V] (G : MG V E) {T : Finset V} {J : Finset E} (hJ : G.IsTJoin T J) :
    G.tau T ≤ J.card := by
  have hex : ∃ J', G.IsTJoin T J' := ⟨J, hJ⟩
  simp only [tau, dif_pos hex]
  exact (exists_min_tjoin G T hex).choose_spec.2 J hJ

lemma exists_tjoin_card_eq_tau [Fintype V] (G : MG V E) {T : Finset V}
    (h : ∃ J, G.IsTJoin T J) :
    ∃ J, G.IsTJoin T J ∧ J.card = G.tau T := by
  refine ⟨(exists_min_tjoin G T h).choose, (exists_min_tjoin G T h).choose_spec.1, ?_⟩
  simp only [tau, dif_pos h]

lemma bipartite_tjoin_card_mod2 [Fintype V] (G : MG V E) (col : V → Bool)
    (hbip : ∀ e ∈ G.edges, col (G.u e) ≠ col (G.v e)) {T : Finset V} {J : Finset E}
    (hJ : G.IsTJoin T J) :
    J.card % 2 = (T.filter (fun x => col x = false)).card % 2 := by
  let S := Finset.univ.filter (fun x : V => col x = false)
  have hsum := sum_deg_eq_two_mul_inside_add_cut G hJ.1 S
  have hins : J.filter (fun e => G.u e ∈ S ∧ G.v e ∈ S) = ∅ := by
    ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, S, Finset.mem_univ, true_and]
    rintro ⟨heJ, hu, hv⟩
    exact hbip e (hJ.1 heJ) (hu.trans hv.symm)
  have hcut : G.cut J S = J := by
    ext e
    rw [mem_cut_iff]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.1
    · intro heJ
      refine ⟨heJ, ?_⟩
      have hne := hbip e (hJ.1 heJ)
      cases hu : col (G.u e) <;> cases hv : col (G.v e) <;> simp [hu, hv] at hne ⊢
  rw [hins, Finset.card_empty, hcut] at hsum
  -- Now `∑ x ∈ S, G.deg J x = J.card`, and modulo 2 this equals `(T.filter (col · = false)).card`
  have hmod_sum : ∀ (A : Finset V),
      (∑ x ∈ A, G.deg J x) % 2 = (A.filter (fun x => x ∈ T)).card % 2 := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases haT : a ∈ T
      · rw [if_pos haT, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
        have hodd := Nat.odd_iff.mp ((hJ.2 a).mpr haT)
        omega
      · rw [if_neg haT]
        have hev := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt (hJ.2 a).mp haT))
        omega
  have hfil : S.filter (fun x => x ∈ T) = T.filter (fun x => col x = false) := by
    ext x; simp [S, and_comm]
  have hms := hmod_sum S
  rw [hfil] at hms
  omega

/-- Signed edge weight relative to a base edge set `F₀`: `+1` outside `F₀`, `-1` inside `F₀`. -/
def wt (F₀ K : Finset E) : ℤ :=
  ((K \ F₀).card : ℤ) - ((K ∩ F₀).card : ℤ)

lemma card_eq_base_add_wt (F₀ J : Finset E) :
    (J.card : ℤ) = (F₀.card : ℤ) + wt F₀ (symmDiff J F₀) := by
  unfold wt
  have h1 : symmDiff J F₀ \ F₀ = J \ F₀ := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]; tauto
  have h2 : symmDiff J F₀ ∩ F₀ = F₀ \ J := by
    ext e; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_symmDiff]; tauto
  rw [h1, h2]
  have hJ := Finset.card_sdiff_add_card_inter J F₀
  have hF := Finset.card_sdiff_add_card_inter F₀ J
  rw [Finset.inter_comm] at hF
  omega

lemma card_symmDiff_eq_add_wt (F₀ P : Finset E) :
    ((symmDiff F₀ P).card : ℤ) = (F₀.card : ℤ) + wt F₀ P := by
  have h := card_eq_base_add_wt F₀ (symmDiff F₀ P)
  have hsd : symmDiff (symmDiff F₀ P) F₀ = P := by
    ext e; simp only [Finset.mem_symmDiff]; tauto
  rwa [hsd] at h

lemma wt_sdiff_add (F₀ : Finset E) {P K : Finset E} (hPK : P ⊆ K) :
    wt F₀ K = wt F₀ P + wt F₀ (K \ P) := by
  unfold wt
  have hd1 : Disjoint (P \ F₀) ((K \ P) \ F₀) :=
    Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
  have hu1 : (P \ F₀) ∪ ((K \ P) \ F₀) = K \ F₀ := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
      · exact ⟨hPK h1, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨heK, heF⟩
      by_cases heP : e ∈ P
      · exact Or.inl ⟨heP, heF⟩
      · exact Or.inr ⟨⟨heK, heP⟩, heF⟩
  have hd2 : Disjoint (P ∩ F₀) ((K \ P) ∩ F₀) :=
    Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
  have hu2 : (P ∩ F₀) ∪ ((K \ P) ∩ F₀) = K ∩ F₀ := by
    ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
      · exact ⟨hPK h1, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨heK, heF⟩
      by_cases heP : e ∈ P
      · exact Or.inl ⟨heP, heF⟩
      · exact Or.inr ⟨⟨heK, heP⟩, heF⟩
  have c1 := congrArg Finset.card hu1
  rw [Finset.card_union_of_disjoint hd1] at c1
  have c2 := congrArg Finset.card hu2
  rw [Finset.card_union_of_disjoint hd2] at c2
  omega

lemma exists_pairJoin_in_oddSet [Fintype V] (G : MG V E) {K : Finset E} (hK : K ⊆ G.edges)
    {x : V} (hx : x ∈ G.oddSet K) :
    ∃ y ∈ G.oddSet K, y ≠ x ∧ ∃ P ⊆ K, G.IsTJoin (pairT x y) P := by
  have hcut := cut_comp_eq_empty G K x
  have hmod := cut_card_mod2_eq_sum_deg G hK (G.comp K x)
  rw [hcut, Finset.card_empty] at hmod
  have hx_in : x ∈ G.comp K x := (mem_comp_iff G K x x).mpr (reach_refl G K x)
  have hx_odd : G.deg K x % 2 = 1 := Nat.odd_iff.mp ((mem_oddSet_iff G K x).mp hx)
  have hex_y : ∃ y ∈ (G.comp K x).erase x, Odd (G.deg K y) := by
    by_contra hno
    push Not at hno
    have hrest_ev : Even (∑ z ∈ (G.comp K x).erase x, G.deg K z) :=
      Finset.even_sum _ fun z hz => Nat.not_odd_iff_even.mp (hno z hz)
    rw [← Finset.add_sum_erase _ _ hx_in] at hmod
    have hrm := Nat.even_iff.mp hrest_ev
    omega
  obtain ⟨y, hy_mem, hy_odd⟩ := hex_y
  obtain ⟨hyne, hy_comp⟩ := Finset.mem_erase.mp hy_mem
  have hr : G.Reach K x y := (mem_comp_iff G K x y).mp hy_comp
  obtain ⟨P, hPK, hPjoin⟩ := exists_pairJoin_of_reach G hK hr
  exact ⟨y, (mem_oddSet_iff G K y).mpr hy_odd, hyne, P, hPK, hPjoin⟩

lemma weighted_decomp_nonneg [Fintype V] (G : MG V E) (F₀ : Finset E) (N : Finset V)
    (hev : ∀ A ⊆ G.edges, G.IsEven A → 0 ≤ wt F₀ A)
    (hpair : ∀ y₁ ∈ N, ∀ y₂ ∈ N, y₁ ≠ y₂ →
      ∀ P ⊆ G.edges, G.IsTJoin (pairT y₁ y₂) P → 0 ≤ wt F₀ P) :
    ∀ (k : ℕ) (K : Finset E), K ⊆ G.edges → G.oddSet K ⊆ N → (G.oddSet K).card = k →
      0 ≤ wt F₀ K := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro K hKG hodd_sub hcard
    by_cases hem : G.oddSet K = ∅
    · exact hev K hKG ((isEven_iff_oddSet_empty G K).mpr ⟨hKG, hem⟩)
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      obtain ⟨y, hy, hyx, P, hPK, hPjoin⟩ := exists_pairJoin_in_oddSet G hKG hx
      have hKP_eq : K \ P = symmDiff K P := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
        exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h2 => absurd (hPK h2.1) h2.2)⟩
      have hodd_KP : G.oddSet (K \ P) = ((G.oddSet K).erase x).erase y := by
        rw [hKP_eq, oddSet_symmDiff, (isTJoin_iff_oddSet G _ P).mp hPjoin |>.2]
        ext z
        simp only [Finset.mem_symmDiff, Finset.mem_erase, mem_pairT_iff]
        by_cases hzx : z = x <;> by_cases hzy : z = y
        · exact absurd (hzy.symm.trans hzx) hyx
        · subst hzx; simp [hx, hyx.symm]
        · subst hzy; simp [hy, hyx]
        · simp [hzx, hzy]
      have hsub_KP : G.oddSet (K \ P) ⊆ N := by
        rw [hodd_KP]
        exact (Finset.erase_subset y _).trans ((Finset.erase_subset x _).trans hodd_sub)
      have hy_in_er : y ∈ (G.oddSet K).erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
      have hcard_lt : (G.oddSet (K \ P)).card < k := by
        rw [hodd_KP, Finset.card_erase_of_mem hy_in_er, Finset.card_erase_of_mem hx]
        have hxpos : 2 ≤ (G.oddSet K).card :=
          Finset.one_lt_card.mpr ⟨x, hx, y, hy, hyx.symm⟩
        omega
      have hwP : 0 ≤ wt F₀ P := hpair x (hodd_sub hx) y (hodd_sub hy) hyx.symm P (hPK.trans hKG) hPjoin
      have hwKP : 0 ≤ wt F₀ (K \ P) :=
        ih (G.oddSet (K \ P)).card hcard_lt (K \ P) (Finset.sdiff_subset.trans hKG) hsub_KP rfl
      rw [wt_sdiff_add F₀ hPK]
      omega

lemma weighted_decomp_root [Fintype V] (G : MG V E) (F₀ : Finset E) (N : Finset V) (r : V) (c : ℤ)
    (hev : ∀ A ⊆ G.edges, G.IsEven A → 0 ≤ wt F₀ A)
    (hpair : ∀ y₁ ∈ N, ∀ y₂ ∈ N, y₁ ≠ y₂ →
      ∀ P ⊆ G.edges, G.IsTJoin (pairT y₁ y₂) P → 0 ≤ wt F₀ P)
    (hroot : ∀ y ∈ N, ∀ Q ⊆ G.edges, G.IsTJoin (pairT r y) Q → c ≤ wt F₀ Q)
    {K : Finset E} (hKG : K ⊆ G.edges) (hr : r ∈ G.oddSet K)
    (hrest : (G.oddSet K).erase r ⊆ N) :
    c ≤ wt F₀ K := by
  obtain ⟨y, hy, hyr, Q, hQK, hQjoin⟩ := exists_pairJoin_in_oddSet G hKG hr
  have hyN : y ∈ N := hrest (Finset.mem_erase.mpr ⟨hyr, hy⟩)
  have hwQ : c ≤ wt F₀ Q := hroot y hyN Q (hQK.trans hKG) hQjoin
  have hKQ_eq : K \ Q = symmDiff K Q := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h2 => absurd (hQK h2.1) h2.2)⟩
  have hodd_KQ : G.oddSet (K \ Q) = ((G.oddSet K).erase r).erase y := by
    rw [hKQ_eq, oddSet_symmDiff, (isTJoin_iff_oddSet G _ Q).mp hQjoin |>.2]
    ext z
    simp only [Finset.mem_symmDiff, Finset.mem_erase, mem_pairT_iff]
    by_cases hzr : z = r <;> by_cases hzy : z = y
    · exact absurd (hzy.symm.trans hzr) hyr
    · subst hzr; simp [hr, hyr.symm]
    · subst hzy; simp [hy, hyr]
    · simp [hzr, hzy]
  have hsub_KQ : G.oddSet (K \ Q) ⊆ N := by
    rw [hodd_KQ]; exact (Finset.erase_subset y _).trans hrest
  have hwKQ : 0 ≤ wt F₀ (K \ Q) :=
    weighted_decomp_nonneg G F₀ N hev hpair _ (K \ Q) (Finset.sdiff_subset.trans hKG) hsub_KQ rfl
  rw [wt_sdiff_add F₀ hQK]
  omega

/-- **Seymour (1981) / Sebő (1987) Bipartite $T$-Cut Packing Theorem**:
In every finite bipartite multigraph `G` with a `T`-join, the minimum size `τ(G, T)` of a `T`-join
equals the maximum number of pairwise edge-disjoint `T`-cuts. -/
lemma seymour_sebo_tcut_packing :
    ∀ (n : ℕ) {V : Type} [Fintype V] (G : MG V E) (col : V → Bool) (T : Finset V),
      Fintype.card V = n →
      (∀ e ∈ G.edges, col (G.u e) ≠ col (G.v e)) →
      (∃ J, G.IsTJoin T J) →
      ∃ L : List (Finset V),
        L.length = G.tau T ∧
        (∀ W ∈ L, IsTCut T W) ∧
        L.Pairwise (fun W₁ W₂ => Disjoint (G.cut G.edges W₁) (G.cut G.edges W₂)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G col T hcard hbip hexJ
    by_cases htau0 : G.tau T = 0
    · exact ⟨[], by simp [htau0], by simp, List.Pairwise.nil⟩
    have htau_pos : 1 ≤ G.tau T := Nat.pos_of_ne_zero htau0
    have hT_ne : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h
      have h0 : G.tau ∅ ≤ (∅ : Finset E).card :=
        tau_le G ⟨Finset.empty_subset _, fun x => by simp [deg_empty]⟩
      simp at h0; omega
    obtain ⟨r, hrT⟩ := hT_ne
    by_cases hconn : G.comp G.edges r = Finset.univ
    · -- Connected case: Sebő's (1987) shortest-path potential & neighborhood contraction!
      have hreach_all : ∀ v : V, G.Reach G.edges r v := by
        intro v
        have hv : v ∈ G.comp G.edges r := by rw [hconn]; exact Finset.mem_univ v
        exact (mem_comp_iff G G.edges r v).mp hv
      have hex_rv : ∀ v : V, ∃ J, G.IsTJoin (symmDiff T (pairT r v)) J := by
        intro v
        obtain ⟨J₀, hJ₀⟩ := hexJ
        obtain ⟨P, _, hP⟩ := exists_pairJoin_of_reach G Subset.rfl (hreach_all v)
        exact ⟨symmDiff J₀ P, isTJoin_symmDiff G hJ₀ hP⟩
      let d : V → ℤ := fun v => (G.tau (symmDiff T (pairT r v)) : ℤ) - (G.tau T : ℤ)
      have hdr : d r = 0 := by
        dsimp only [d]
        have hpr : pairT r r = ∅ := by simp [pairT]
        rw [hpr, ← Finset.bot_eq_empty, symmDiff_bot, sub_self]
      -- Along any edge `e = (a, b)`, `|d a - d b| = 1`
      have hd_step : ∀ e ∈ G.edges,
          d (G.v e) = d (G.u e) + 1 ∨ d (G.v e) = d (G.u e) - 1 := by
        intro e he
        have hstep_le : ∀ a b : V, ((G.u e = a ∧ G.v e = b) ∨ (G.u e = b ∧ G.v e = a)) →
            d b ≤ d a + 1 := by
          intro a b hab
          obtain ⟨Ja, hJa, hJa_card⟩ := exists_tjoin_card_eq_tau G (hex_rv a)
          have he_join : G.IsTJoin (pairT a b) {e} := by
            rw [isTJoin_iff_oddSet]
            refine ⟨Finset.singleton_subset_iff.mpr he, ?_⟩
            rw [oddSet_singleton G he]
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · ext z; rw [mem_pairT_iff, mem_pairT_iff]; tauto
          have hJb : G.IsTJoin (symmDiff T (pairT r b)) (symmDiff Ja {e}) := by
            have h := isTJoin_symmDiff G hJa he_join
            have hT_eq : symmDiff (symmDiff T (pairT r a)) (pairT a b) = symmDiff T (pairT r b) := by
              rw [symmDiff_assoc, symmDiff_pairT]
            rwa [hT_eq] at h
          have hle := tau_le G hJb
          have hcard_sd : (symmDiff Ja {e}).card ≤ Ja.card + 1 := by
            have hsub : symmDiff Ja {e} ⊆ insert e Ja := by
              intro f hf; rw [Finset.mem_symmDiff, Finset.mem_singleton] at hf
              rw [Finset.mem_insert]; tauto
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le e Ja)
          dsimp only [d]; omega
        have hle1 := hstep_le (G.u e) (G.v e) (Or.inl ⟨rfl, rfl⟩)
        have hle2 := hstep_le (G.v e) (G.u e) (Or.inr ⟨rfl, rfl⟩)
        -- Opposite parity from bipartiteness
        obtain ⟨Ju, hJu, hJu_card⟩ := exists_tjoin_card_eq_tau G (hex_rv (G.u e))
        obtain ⟨Jv, hJv, hJv_card⟩ := exists_tjoin_card_eq_tau G (hex_rv (G.v e))
        have hmu := bipartite_tjoin_card_mod2 G col hbip hJu
        have hmv := bipartite_tjoin_card_mod2 G col hbip hJv
        rw [hJu_card] at hmu; rw [hJv_card] at hmv
        have hsd_T : symmDiff (symmDiff T (pairT r (G.u e))) (symmDiff T (pairT r (G.v e))) =
            pairT (G.u e) (G.v e) := by
          have hpair_sym : pairT r (G.u e) = pairT (G.u e) r := by
            ext z; rw [mem_pairT_iff, mem_pairT_iff]; exact ne_comm
          rw [symmDiff_cancel_left, hpair_sym, symmDiff_pairT]
        -- Filter both sides by `col · = false`: `pairT (G.u e) (G.v e)` has EXACTLY 1 element with `col = false`
        have hne_par : G.tau (symmDiff T (pairT r (G.u e))) % 2 ≠
            G.tau (symmDiff T (pairT r (G.v e))) % 2 := by
          rw [hmu, hmv]
          set A := (symmDiff T (pairT r (G.u e))).filter (fun x => col x = false)
          set B := (symmDiff T (pairT r (G.v e))).filter (fun x => col x = false)
          have hsd_AB : symmDiff A B = (pairT (G.u e) (G.v e)).filter (fun x => col x = false) := by
            rw [filter_symmDiff, hsd_T]
          have hcard_1 : ((pairT (G.u e) (G.v e)).filter (fun x => col x = false)).card = 1 := by
            have hne_uv := G.ne e he
            have hbip_e := hbip e he
            unfold pairT
            rw [if_neg hne_uv]
            cases hu : col (G.u e) <;> cases hv : col (G.v e)
            · exact absurd (hu.trans hv.symm) hbip_e
            · have heq : ({G.u e, G.v e} : Finset V).filter (fun x => col x = false) = {G.u e} := by
                ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hz⟩
                  · rfl
                  · rw [hv] at hz; exact absurd hz (by decide)
                · rintro rfl; exact ⟨Or.inl rfl, hu⟩
              rw [heq, Finset.card_singleton]
            · have heq : ({G.u e, G.v e} : Finset V).filter (fun x => col x = false) = {G.v e} := by
                ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hz⟩
                  · rw [hu] at hz; exact absurd hz (by decide)
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, hv⟩
              rw [heq, Finset.card_singleton]
            · exact absurd (hu.trans hv.symm) hbip_e
          have hsd_card : (symmDiff A B).card = 1 := by rw [hsd_AB, hcard_1]
          have h1 : A.card = (A \ B).card + (A ∩ B).card := (Finset.card_sdiff_add_card_inter A B).symm
          have h2 : B.card = (B \ A).card + (A ∩ B).card := by
            rw [Finset.inter_comm]; exact (Finset.card_sdiff_add_card_inter B A).symm
          have h3 : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
            rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
            exact Finset.disjoint_left.mpr fun z hz1 hz2 =>
              (Finset.mem_sdiff.mp hz1).2 (Finset.mem_sdiff.mp hz2).1
          omega
        dsimp only [d] at hle1 hle2 ⊢
        omega
      -- Some neighbor of `r` has `d v ≤ -1`
      obtain ⟨F, hF, hF_card⟩ := exists_tjoin_card_eq_tau G hexJ
      have hex_neg : ∃ v : V, d v ≤ -1 := by
        have hr_odd : Odd (G.deg F r) := (hF.2 r).mpr hrT
        have hr_pos : 0 < G.deg F r := by
          obtain ⟨k, hk⟩ := hr_odd; omega
        obtain ⟨e, he_fil⟩ := Finset.card_pos.mp hr_pos
        obtain ⟨heF, hinc_r⟩ := Finset.mem_filter.mp he_fil
        have heG : e ∈ G.edges := hF.1 heF
        let v := if G.u e = r then G.v e else G.u e
        have huv : (G.u e = r ∧ G.v e = v) ∨ (G.u e = v ∧ G.v e = r) := by
          unfold inc at hinc_r
          by_cases hu : G.u e = r
          · exact Or.inl ⟨hu, by simp [v, hu]⟩
          · exact Or.inr ⟨by simp [v, hu], hinc_r.resolve_left hu⟩
        have he_join : G.IsTJoin (pairT r v) {e} := by
          rw [isTJoin_iff_oddSet]
          refine ⟨Finset.singleton_subset_iff.mpr heG, ?_⟩
          rw [oddSet_singleton G heG]
          rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]
          · rw [hu, hv]; ext z; rw [mem_pairT_iff, mem_pairT_iff]; exact ne_comm
        have hF_er : symmDiff F {e} = F.erase e := by
          ext f; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          exact ⟨fun h => h.elim (fun h1 => ⟨h1.2, h1.1⟩) (fun h2 => absurd (h2.1 ▸ heF) h2.2),
            fun h => Or.inl ⟨h.2, h.1⟩⟩
        have hjoin' : G.IsTJoin (symmDiff T (pairT r v)) (F.erase e) :=
          hF_er ▸ isTJoin_symmDiff G hF he_join
        have hle := tau_le G hjoin'
        rw [Finset.card_erase_of_mem heF, hF_card] at hle
        exact ⟨v, by dsimp only [d]; omega⟩
      -- Pick `x : V` minimizing `d`
      obtain ⟨x, _, hx_min⟩ := Finset.univ.exists_min_image d ⟨r, Finset.mem_univ r⟩
      let m := d x
      have hm_le : m ≤ -1 := by
        obtain ⟨v, hv⟩ := hex_neg
        exact (hx_min v (Finset.mem_univ v)).trans hv
      have hxr : x ≠ r := by
        intro h; subst h; dsimp only [m] at hm_le; rw [hdr] at hm_le; omega
      obtain ⟨Fx, hFx, hFx_card⟩ := exists_tjoin_card_eq_tau G (hex_rv x)
      have hFx_int : (Fx.card : ℤ) = (G.tau T : ℤ) + m := by
        dsimp only [m, d]; omega
      -- Claim 1: `Fx` has no edge incident to `x`
      have hFx_no_x : ∀ e ∈ Fx, ¬ G.inc e x := by
        intro e heFx hinc
        have heG : e ∈ G.edges := hFx.1 heFx
        let y := if G.u e = x then G.v e else G.u e
        have huv : (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x) := by
          unfold inc at hinc
          by_cases hu : G.u e = x
          · exact Or.inl ⟨hu, by simp [y, hu]⟩
          · exact Or.inr ⟨by simp [y, hu], hinc.resolve_left hu⟩
        have he_join : G.IsTJoin (pairT x y) {e} := by
          rw [isTJoin_iff_oddSet]
          refine ⟨Finset.singleton_subset_iff.mpr heG, ?_⟩
          rw [oddSet_singleton G heG]
          rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [hu, hv]
          · rw [hu, hv]; ext z; rw [mem_pairT_iff, mem_pairT_iff]; exact ne_comm
        have hFx_er : symmDiff Fx {e} = Fx.erase e := by
          ext f; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          exact ⟨fun h => h.elim (fun h1 => ⟨h1.2, h1.1⟩) (fun h2 => absurd (h2.1 ▸ heFx) h2.2),
            fun h => Or.inl ⟨h.2, h.1⟩⟩
        have hjoin' : G.IsTJoin (symmDiff T (pairT r y)) (Fx.erase e) := by
          have h := isTJoin_symmDiff G hFx he_join
          rw [symmDiff_assoc, symmDiff_pairT, hFx_er] at h
          exact h
        have hle := tau_le G hjoin'
        have hpos : 0 < Fx.card := Finset.card_pos.mpr ⟨e, heFx⟩
        rw [Finset.card_erase_of_mem heFx] at hle
        have hmin_y := hx_min y (Finset.mem_univ y)
        dsimp only [d] at hmin_y
        omega
      -- Claim 2: `x ∈ T`
      have hxT : x ∈ T := by
        have hdeg0 : G.deg Fx x = 0 := by
          unfold deg; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun e he => hFx_no_x e he
        have hnot : x ∉ symmDiff T (pairT r x) := by
          intro h
          have ho := (hFx.2 x).mpr h
          rw [hdeg0] at ho
          exact Nat.not_odd_zero ho
        have hx_in_pair : x ∈ pairT r x := (mem_pairT_iff r x x).mpr (by simp [hxr])
        by_contra hxnotT
        exact hnot (Finset.mem_symmDiff.mpr (Or.inr ⟨hx_in_pair, hxnotT⟩))
      -- Claim 3: Neighborhood `Nx` of `x`
      let Nx : Finset V := Finset.univ.filter (fun y =>
        ∃ e ∈ G.edges, (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x))
      have hx_not_Nx : x ∉ Nx := by
        intro h
        obtain ⟨_, e, heG, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := Finset.mem_filter.mp h
        · exact G.ne e heG (hu.trans hv.symm)
        · exact G.ne e heG (hu.trans hv.symm)
      have hNx_col : ∀ y ∈ Nx, col y = !col x := by
        intro y hy
        obtain ⟨_, e, heG, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := Finset.mem_filter.mp hy
        · have hne := hbip e heG; rw [hu, hv] at hne
          cases h1 : col x <;> cases h2 : col y <;> simp [h1, h2] at hne ⊢
        · have hne := hbip e heG; rw [hu, hv] at hne
          cases h1 : col x <;> cases h2 : col y <;> simp [h1, h2] at hne ⊢
      have hNx_d : ∀ y ∈ Nx, d y = m + 1 := by
        intro y hy
        obtain ⟨_, e, heG, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := Finset.mem_filter.mp hy
        · have hs := hd_step e heG; rw [hu, hv] at hs
          have hmin := hx_min y (Finset.mem_univ y)
          dsimp only [m] at *; omega
        · have hs := hd_step e heG; rw [hu, hv] at hs
          have hmin := hx_min y (Finset.mem_univ y)
          dsimp only [m] at *; omega
      have hNx_ne : Nx.Nonempty := by
        have hrx := hreach_all x
        -- Since `r ≠ x` and `G.Reach G.edges r x`, the cut `G.cut G.edges {x}` is nonempty
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have hcut0 : G.cut G.edges {x} = ∅ := by
          ext e; simp only [mem_cut_iff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨heG, ⟨hu, _⟩ | ⟨_, hv⟩⟩
          · have : G.v e ∈ Nx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heG, Or.inl ⟨hu, rfl⟩⟩
            rw [hem] at this; exact Finset.notMem_empty _ this
          · have : G.u e ∈ Nx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heG, Or.inr ⟨rfl, hv⟩⟩
            rw [hem] at this; exact Finset.notMem_empty _ this
        -- No edge leaves `{x}`, so `r` cannot reach `x`!
        have hstay : ∀ a b, G.Reach G.edges a b → (a = x ↔ b = x) := by
          intro a b hrab
          induction hrab with
          | refl => rfl
          | @tail c d _ hstep ih =>
            obtain ⟨e, heG, hor⟩ := hstep
            have he_not : e ∉ G.cut G.edges {x} := by rw [hcut0]; exact Finset.notMem_empty e
            rw [mem_cut_iff] at he_not
            have hiff : G.u e = x ↔ G.v e = x := by
              simp only [Finset.mem_singleton] at he_not
              by_cases hu : G.u e = x <;> by_cases hv : G.v e = x
              · simp [hu, hv]
              · exact absurd ⟨heG, Or.inl ⟨hu, hv⟩⟩ he_not
              · exact absurd ⟨heG, Or.inr ⟨hu, hv⟩⟩ he_not
              · simp [hu, hv]
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ih.trans hiff
            · exact ih.trans hiff.symm
        exact hxr ((hstay r x hrx).mpr rfl).symm
      -- Collapse `B := insert x Nx` into a single vertex `none : Option {w : V // w ∉ B}`
      let B : Finset V := insert x Nx
      let Vstar := Option {w : V // w ∉ B}
      let f : V → Vstar := fun w => if h : w ∈ B then none else some ⟨w, h⟩
      let Gstar := G.map f
      let colstar : Vstar → Bool := fun w => match w with
        | none => !col x
        | some a => col a.1
      have hcard_star : Fintype.card Vstar < n := by
        rw [Fintype.card_option, Fintype.card_subtype]
        have hB_ge2 : 2 ≤ B.card := by
          rw [Finset.card_insert_of_notMem hx_not_Nx]
          have := Finset.card_pos.mpr hNx_ne; omega
        have hcompl : (Finset.univ.filter (fun w : V => w ∉ B)).card + B.card = Fintype.card V := by
          have hu : Finset.univ.filter (fun w : V => w ∉ B) ∪ B = Finset.univ := by
            ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact (Classical.em (w ∈ B)).symm
          have hd : Disjoint (Finset.univ.filter (fun w : V => w ∉ B)) B :=
            Finset.disjoint_left.mpr fun w hw1 hw2 => (Finset.mem_filter.mp hw1).2 hw2
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
        omega
      -- Edges of `Gstar` are EXACTLY `G.edges \ G.cut G.edges {x}`
      have hGstar_edges : Gstar.edges = G.edges \ G.cut G.edges {x} := by
        ext e
        rw [mem_map_edges_iff, Finset.mem_sdiff, mem_cut_iff]
        simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨heG, hne_f⟩
          refine ⟨heG, fun hcut => ?_⟩
          rcases hcut.2 with ⟨hu, _⟩ | ⟨_, hv⟩
          · have hvB : G.v e ∈ B := Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heG, Or.inl ⟨hu, rfl⟩⟩)
            have huB : G.u e ∈ B := hu ▸ Finset.mem_insert_self x Nx
            exact hne_f (by simp [f, huB, hvB])
          · have huB : G.u e ∈ B := Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heG, Or.inr ⟨rfl, hv⟩⟩)
            have hvB : G.v e ∈ B := hv ▸ Finset.mem_insert_self x Nx
            exact hne_f (by simp [f, huB, hvB])
        · rintro ⟨heG, hnotcut⟩
          refine ⟨heG, fun hfeq => ?_⟩
          have hne_uv := G.ne e heG
          have hu_nx : G.u e ≠ x := fun hu => hnotcut ⟨heG, Or.inl ⟨hu, fun hv => hne_uv (hu.trans hv.symm)⟩⟩
          have hv_nx : G.v e ≠ x := fun hv => hnotcut ⟨heG, Or.inr ⟨fun hu => hne_uv (hu.trans hv.symm), hv⟩⟩
          by_cases huB : G.u e ∈ B <;> by_cases hvB : G.v e ∈ B
          · -- Both in `B \ {x} = Nx`, so same color `!col x`, contradicting `hbip`!
            have huN : G.u e ∈ Nx := (Finset.mem_insert.mp huB).resolve_left hu_nx
            have hvN : G.v e ∈ Nx := (Finset.mem_insert.mp hvB).resolve_left hv_nx
            exact hbip e heG ((hNx_col _ huN).trans (hNx_col _ hvN).symm)
          · simp [f, huB, hvB] at hfeq
          · simp [f, huB, hvB] at hfeq
          · simp only [f, dif_neg huB, dif_neg hvB] at hfeq
            exact hne_uv (congrArg Subtype.val (Option.some.inj hfeq))
      have hbip_star : ∀ e ∈ Gstar.edges, colstar (Gstar.u e) ≠ colstar (Gstar.v e) := by
        intro e he
        have heG : e ∈ G.edges := (map_edges_subset G f) he
        have hnotcut : e ∉ G.cut G.edges {x} := (Finset.mem_sdiff.mp (hGstar_edges ▸ he)).2
        have hne_uv := G.ne e heG
        have hu_nx : G.u e ≠ x := fun hu => hnotcut ((mem_cut_iff G G.edges {x} e).mpr
          ⟨heG, Or.inl ⟨Finset.mem_singleton.mpr hu, fun hv => hne_uv (hu.trans (Finset.mem_singleton.mp hv).symm)⟩⟩)
        have hv_nx : G.v e ≠ x := fun hv => hnotcut ((mem_cut_iff G G.edges {x} e).mpr
          ⟨heG, Or.inr ⟨fun hu => hne_uv ((Finset.mem_singleton.mp hu).trans hv.symm), Finset.mem_singleton.mpr hv⟩⟩)
        have hcol_eq : ∀ w : V, w ≠ x → colstar (f w) = col w := by
          intro w hwx
          by_cases hwB : w ∈ B
          · have hwN : w ∈ Nx := (Finset.mem_insert.mp hwB).resolve_left hwx
            simp only [f, dif_pos hwB, colstar, hNx_col w hwN]
          · simp only [f, dif_neg hwB, colstar]
        change colstar (f (G.u e)) ≠ colstar (f (G.v e))
        rw [hcol_eq (G.u e) hu_nx, hcol_eq (G.v e) hv_nx]
        exact hbip e heG
      -- Define `Tstar` on `Vstar`
      let Tstar : Finset Vstar := Finset.univ.filter (fun w => match w with
        | none => Odd (B ∩ T).card
        | some a => a.1 ∈ T)
      -- Degree relations between `G` and `Gstar` for any `A ⊆ Gstar.edges`
      have hdeg_star_some : ∀ (A : Finset E) (a : {w : V // w ∉ B}),
          Gstar.deg A (some a) = G.deg A a.1 := by
        intro A a
        unfold deg; apply congrArg Finset.card; apply Finset.ext; intro e
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [inc, Gstar, MG.map]
        have hf_eq_some : ∀ w : V, f w = some a ↔ w = a.1 := by
          intro w
          by_cases hwB : w ∈ B
          · simp only [f, dif_pos hwB, reduceCtorEq, false_iff]
            intro h; exact a.2 (h ▸ hwB)
          · simp only [f, dif_neg hwB]
            exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg Option.some (Subtype.ext h)⟩
        rw [hf_eq_some, hf_eq_some]
      have hdeg_star_none : ∀ (A : Finset E), A ⊆ Gstar.edges →
          Gstar.deg A none = (G.cut A B).card := by
        intro A hA
        unfold deg; apply congrArg Finset.card; apply Finset.ext; intro e
        rw [Finset.mem_filter, mem_cut_iff]
        simp only [inc, Gstar, MG.map]
        have hf_none : ∀ w : V, f w = none ↔ w ∈ B := by
          intro w; by_cases hwB : w ∈ B <;> simp [f, hwB]
        rw [hf_none, hf_none]
        constructor
        · rintro ⟨heA, hu | hv⟩
          · refine ⟨heA, Or.inl ⟨hu, fun hv => ?_⟩⟩
            exact ((mem_map_edges_iff G f e).mp (hA heA)).2 (by simp [f, hu, hv])
          · refine ⟨heA, Or.inr ⟨fun hu => ?_, hv⟩⟩
            exact ((mem_map_edges_iff G f e).mp (hA heA)).2 (by simp [f, hu, hv])
        · rintro ⟨heA, ⟨hu, _⟩ | ⟨_, hv⟩⟩
          · exact ⟨heA, Or.inl hu⟩
          · exact ⟨heA, Or.inr hv⟩
      -- `F \ G.cut G.edges {x}` is a `Tstar`-join of `Gstar`
      have hex_star : ∃ J', Gstar.IsTJoin Tstar J' := by
        let F' := F \ G.cut G.edges {x}
        have hF'sub : F' ⊆ Gstar.edges := by
          rw [hGstar_edges]; exact Finset.sdiff_subset_sdiff hF.1 Subset.rfl
        refine ⟨F', hF'sub, fun w => ?_⟩
        cases w with
        | some a =>
          rw [hdeg_star_some F' a]
          have hdeg_eq : G.deg F' a.1 = G.deg F a.1 := by
            unfold deg; apply congrArg Finset.card; apply Finset.ext; intro e
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [F', Finset.mem_sdiff]
            constructor
            · exact fun h => ⟨h.1.1, h.2⟩
            · rintro ⟨heF, hinc⟩
              refine ⟨⟨heF, fun hcut => ?_⟩, hinc⟩
              have heG := hF.1 heF
              have hside := ((mem_cut_iff G G.edges {x} e).mp hcut).2
              simp only [Finset.mem_singleton] at hside
              rcases hside with ⟨hu, _⟩ | ⟨_, hv⟩
              · rcases hinc with h1 | h2
                · exact a.2 (h1 ▸ hu ▸ Finset.mem_insert_self x Nx)
                · exact a.2 (h2 ▸ Finset.mem_insert_of_mem
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heG, Or.inl ⟨hu, rfl⟩⟩))
              · rcases hinc with h1 | h2
                · exact a.2 (h1 ▸ Finset.mem_insert_of_mem
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heG, Or.inr ⟨rfl, hv⟩⟩))
                · exact a.2 (h2 ▸ hv ▸ Finset.mem_insert_self x Nx)
          rw [hdeg_eq]
          simp only [Tstar, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hF.2 a.1
        | none =>
          rw [hdeg_star_none F' hF'sub]
          have hcut_eq : G.cut F' B = G.cut F B := by
            ext e
            rw [mem_cut_iff, mem_cut_iff]
            simp only [F', Finset.mem_sdiff]
            constructor
            · exact fun h => ⟨h.1.1, h.2⟩
            · rintro ⟨heF, hside⟩
              refine ⟨⟨heF, fun hcutx => ?_⟩, hside⟩
              have heG := hF.1 heF
              have hxside := ((mem_cut_iff G G.edges {x} e).mp hcutx).2
              simp only [Finset.mem_singleton] at hxside
              rcases hxside with ⟨hu, _⟩ | ⟨_, hv⟩
              · have huB : G.u e ∈ B := hu ▸ Finset.mem_insert_self x Nx
                have hvB : G.v e ∈ B := Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heG, Or.inl ⟨hu, rfl⟩⟩)
                tauto
              · have hvB : G.v e ∈ B := hv ▸ Finset.mem_insert_self x Nx
                have huB : G.u e ∈ B := Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heG, Or.inr ⟨rfl, hv⟩⟩)
                tauto
          rw [hcut_eq]
          simp only [Tstar, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmod := cut_card_mod2_eq_sum_deg G hF.1 B
          have hsum_mod : (∑ z ∈ B, G.deg F z) % 2 = (B ∩ T).card % 2 := by
            have hgen : ∀ (A : Finset V), (∑ z ∈ A, G.deg F z) % 2 = (A ∩ T).card % 2 := by
              intro A
              induction A using Finset.induction_on with
              | empty => simp
              | @insert a A ha ihA =>
                rw [Finset.sum_insert ha]
                by_cases haT : a ∈ T
                · have h1 : insert a A ∩ T = insert a (A ∩ T) := by
                    ext z; simp only [Finset.mem_inter, Finset.mem_insert]; exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩), fun h => h.elim (fun hz => ⟨Or.inl hz, hz ▸ haT⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
                  rw [h1, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_inter.mp h).1)]
                  have ho := Nat.odd_iff.mp ((hF.2 a).mpr haT)
                  omega
                · have h1 : insert a A ∩ T = A ∩ T := by
                    ext z; simp only [Finset.mem_inter, Finset.mem_insert]
                    exact ⟨fun h => ⟨h.1.resolve_left (fun hz => haT (hz ▸ h.2)), h.2⟩,
                      fun h => ⟨Or.inr h.1, h.2⟩⟩
                  rw [h1]
                  have hev := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt (hF.2 a).mp haT))
                  omega
            exact hgen B
          rw [Nat.odd_iff, Nat.odd_iff]; omega
      -- Key Sebő inequality: `G.tau T ≤ Gstar.tau Tstar + 1`!
      have htau_bound : G.tau T ≤ Gstar.tau Tstar + 1 := by
        obtain ⟨Jstar, hJstar, hJstar_card⟩ := exists_tjoin_card_eq_tau Gstar hex_star
        have hJstar_G : Jstar ⊆ G.edges := hJstar.1.trans (map_edges_subset G f)
        have hJstar_no_x : ∀ e ∈ Jstar, ¬ G.inc e x := by
          intro e heJ hinc
          have hnotcut : e ∉ G.cut G.edges {x} := (Finset.mem_sdiff.mp (hGstar_edges ▸ hJstar.1 heJ)).2
          have heG := hJstar_G heJ
          have hne_uv := G.ne e heG
          apply hnotcut
          rw [mem_cut_iff]; simp only [Finset.mem_singleton]
          refine ⟨heG, ?_⟩
          rcases hinc with hu | hv
          · exact Or.inl ⟨hu, fun hv => hne_uv (hu.trans hv.symm)⟩
          · exact Or.inr ⟨fun hu => hne_uv (hu.trans hv.symm), hv⟩
        have hJstar_deg_x : G.deg Jstar x = 0 := by
          unfold deg; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun e he => hJstar_no_x e he
        -- Set `K := symmDiff Jstar Fx`, compute `G.oddSet K`
        let K := symmDiff Jstar Fx
        have hKG : K ⊆ G.edges := by
          intro e he; rw [Finset.mem_symmDiff] at he
          exact he.elim (fun h => hJstar_G h.1) (fun h => hFx.1 h.1)
        let S := Nx.filter (fun y => (y ∈ G.oddSet Jstar) ≠ (y ∈ T))
        have hS_sub : S ⊆ Nx := Finset.filter_subset _ _
        have hodd_K : G.oddSet K = symmDiff S {r} := by
          rw [oddSet_symmDiff, (isTJoin_iff_oddSet G _ Fx).mp hFx |>.2]
          ext z
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, mem_pairT_iff, S, Finset.mem_filter]
          by_cases hzB : z ∈ B
          · rcases Finset.mem_insert.mp hzB with hzx | hzN
            · rw [hzx]
              have hx_not_J : x ∉ G.oddSet Jstar := by
                rw [mem_oddSet_iff, hJstar_deg_x]; exact Nat.not_odd_zero
              simp [hx_not_J, hxT, hxr, hx_not_Nx]
            · have hzx : z ≠ x := fun h => hx_not_Nx (h ▸ hzN)
              have hprop : ∀ (P Q R : Prop),
                  ((P ∧ ¬((Q ∧ ¬(R ≠ False)) ∨ ((R ≠ False) ∧ ¬Q))) ∨
                   (((Q ∧ ¬(R ≠ False)) ∨ ((R ≠ False) ∧ ¬Q)) ∧ ¬P)) ↔
                  (((P ≠ Q) ∧ ¬R) ∨ (R ∧ ¬(P ≠ Q))) := by
                intro P Q R; by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]
              simpa [hzN, hzx] using hprop (z ∈ G.oddSet Jstar) (z ∈ T) (z = r)
          · have hzx : z ≠ x := fun h => hzB (h ▸ Finset.mem_insert_self x Nx)
            have hzN : z ∉ Nx := fun h => hzB (Finset.mem_insert_of_mem h)
            have hz_agree : z ∈ G.oddSet Jstar ↔ z ∈ T := by
              rw [mem_oddSet_iff, ← hdeg_star_some Jstar ⟨z, hzB⟩]
              simpa [Tstar] using hJstar.2 (some ⟨z, hzB⟩)
            have hprop : ∀ (Q R : Prop),
                ((Q ∧ ¬((Q ∧ ¬(R ≠ False)) ∨ ((R ≠ False) ∧ ¬Q))) ∨
                 (((Q ∧ ¬(R ≠ False)) ∨ ((R ≠ False) ∧ ¬Q)) ∧ ¬Q)) ↔ R := by
              intro Q R; by_cases hQ : Q <;> by_cases hR : R <;> simp [hQ, hR]
            simpa [hzx, hzN, hz_agree] using hprop (z ∈ T) (z = r)
        -- Verify weight bounds relative to `Fx`
        have hev_wt : ∀ A ⊆ G.edges, G.IsEven A → 0 ≤ wt Fx A := by
          intro A hAG hAev
          have hAjoin : G.IsTJoin ∅ A :=
            (isTJoin_iff_oddSet G ∅ A).mpr ((isEven_iff_oddSet_empty G A).mp hAev)
          have hjoin' : G.IsTJoin (symmDiff T (pairT r x)) (symmDiff Fx A) := by
            have h := isTJoin_symmDiff G hFx hAjoin
            rwa [← Finset.bot_eq_empty, symmDiff_bot] at h
          have hle := tau_le G hjoin'
          have hcw := card_symmDiff_eq_add_wt Fx A
          omega
        have hpair_wt : ∀ y₁ ∈ Nx, ∀ y₂ ∈ Nx, y₁ ≠ y₂ →
            ∀ P ⊆ G.edges, G.IsTJoin (pairT y₁ y₂) P → 0 ≤ wt Fx P := by
          intro y₁ hy₁ y₂ hy₂ hne12 P hPG hPjoin
          obtain ⟨_, e₁, he₁G, he₁_ends⟩ := Finset.mem_filter.mp hy₁
          have he₁_join : G.IsTJoin (pairT x y₁) {e₁} := by
            rw [isTJoin_iff_oddSet]
            refine ⟨Finset.singleton_subset_iff.mpr he₁G, ?_⟩
            rw [oddSet_singleton G he₁G]
            rcases he₁_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · ext z; rw [mem_pairT_iff, mem_pairT_iff]; tauto
          have hjoin' : G.IsTJoin (symmDiff T (pairT r y₂)) (symmDiff (symmDiff Fx P) {e₁}) := by
            have h1 := isTJoin_symmDiff G hFx hPjoin
            have h2 := isTJoin_symmDiff G h1 he₁_join
            have hT_eq : symmDiff (symmDiff (symmDiff T (pairT r x)) (pairT y₁ y₂)) (pairT x y₁) =
                symmDiff T (pairT r y₂) := by
              rw [symmDiff_assoc, symmDiff_comm (pairT y₁ y₂) (pairT x y₁),
                ← symmDiff_assoc, symmDiff_assoc T (pairT r x) (pairT x y₁), symmDiff_pairT,
                symmDiff_assoc, symmDiff_pairT]
            rwa [hT_eq] at h2
          have hle := tau_le G hjoin'
          have hcard_le : (symmDiff (symmDiff Fx P) {e₁}).card ≤ (symmDiff Fx P).card + 1 := by
            have hsub : symmDiff (symmDiff Fx P) {e₁} ⊆ insert e₁ (symmDiff Fx P) := by
              intro f hf; rw [Finset.mem_symmDiff, Finset.mem_singleton] at hf
              rw [Finset.mem_insert]; tauto
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          have hcw := card_symmDiff_eq_add_wt Fx P
          have hdy₂ := hNx_d y₂ hy₂
          dsimp only [d, m] at hdy₂ hFx_int
          omega
        have hJ_wt := card_eq_base_add_wt Fx Jstar
        change (Jstar.card : ℤ) = (Fx.card : ℤ) + wt Fx K at hJ_wt
        by_cases hrN : r ∈ Nx
        · -- Case A: `r ∈ Nx`, so `0 = d r = m + 1`, hence `m = -1` and `oddSet K ⊆ Nx`!
          have hm_eq : m = -1 := by
            have := hNx_d r hrN; rw [hdr] at this; omega
          have hsub_K : G.oddSet K ⊆ Nx := by
            rw [hodd_K]
            intro z hz
            rw [Finset.mem_symmDiff, Finset.mem_singleton] at hz
            rcases hz with ⟨hzS, _⟩ | ⟨rfl, _⟩
            · exact hS_sub hzS
            · exact hrN
          have hwK := weighted_decomp_nonneg G Fx Nx hev_wt hpair_wt _ K hKG hsub_K rfl
          omega
        · -- Case B: `r ∉ Nx`, so `r ∈ oddSet K` and `(oddSet K).erase r = S ⊆ Nx`!
          have hr_not_S : r ∉ S := fun h => hrN (hS_sub h)
          have hr_in_K : r ∈ G.oddSet K := by
            rw [hodd_K, Finset.mem_symmDiff, Finset.mem_singleton]
            exact Or.inr ⟨rfl, hr_not_S⟩
          have hrest_K : (G.oddSet K).erase r ⊆ Nx := by
            intro z hz
            obtain ⟨hzr, hzK⟩ := Finset.mem_erase.mp hz
            rw [hodd_K, Finset.mem_symmDiff, Finset.mem_singleton] at hzK
            exact hS_sub (hzK.resolve_right (fun h => hzr h.1)).1
          have hroot_wt : ∀ y ∈ Nx, ∀ Q ⊆ G.edges, G.IsTJoin (pairT r y) Q →
              -m - 1 ≤ wt Fx Q := by
            intro y hy Q hQG hQjoin
            obtain ⟨_, ey, heyG, hey_ends⟩ := Finset.mem_filter.mp hy
            have hey_join : G.IsTJoin (pairT x y) {ey} := by
              rw [isTJoin_iff_oddSet]
              refine ⟨Finset.singleton_subset_iff.mpr heyG, ?_⟩
              rw [oddSet_singleton G heyG]
              rcases hey_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · ext z; rw [mem_pairT_iff, mem_pairT_iff]; tauto
            have hjoin' : G.IsTJoin T (symmDiff (symmDiff Fx Q) {ey}) := by
              have h1 := isTJoin_symmDiff G hFx hQjoin
              have h2 := isTJoin_symmDiff G h1 hey_join
              have hT_eq : symmDiff (symmDiff (symmDiff T (pairT r x)) (pairT r y)) (pairT x y) = T := by
                have h1 : symmDiff (pairT r x) (pairT r y) = pairT x y := by
                  have hsym : pairT r x = pairT x r := by
                    ext z; rw [mem_pairT_iff, mem_pairT_iff]; exact ne_comm
                  rw [hsym, symmDiff_pairT]
                rw [symmDiff_assoc T (pairT r x) (pairT r y), h1, symmDiff_assoc, symmDiff_self, symmDiff_bot]
              rwa [hT_eq] at h2
            have hle := tau_le G hjoin'
            have hcard_le : (symmDiff (symmDiff Fx Q) {ey}).card ≤ (symmDiff Fx Q).card + 1 := by
              have hsub : symmDiff (symmDiff Fx Q) {ey} ⊆ insert ey (symmDiff Fx Q) := by
                intro f hf; rw [Finset.mem_symmDiff, Finset.mem_singleton] at hf
                rw [Finset.mem_insert]; tauto
              exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
            have hcw := card_symmDiff_eq_add_wt Fx Q
            omega
          have hwK := weighted_decomp_root G Fx Nx r (-m - 1) hev_wt hpair_wt hroot_wt hKG hr_in_K hrest_K
          omega
      -- Apply IH to `(Gstar, colstar, Tstar)` and lift cuts back to `G`, prepending `{x}`!
      obtain ⟨Lstar, hLstar_len, hLstar_tcut, hLstar_disj⟩ :=
        ih (Fintype.card Vstar) hcard_star Gstar colstar Tstar rfl hbip_star hex_star
      let liftW : Finset Vstar → Finset V := fun Wstar => Finset.univ.filter (fun w => f w ∈ Wstar)
      let L_tail := (Lstar.take (G.tau T - 1)).map liftW
      refine ⟨{x} :: L_tail, ?_, ?_, ?_⟩
      · simp only [List.length_cons, L_tail, List.length_map, List.length_take, hLstar_len]
        omega
      · intro W hW
        rcases List.mem_cons.mp hW with rfl | hWtail
        · unfold IsTCut
          have h1 : ({x} ∩ T : Finset V) = {x} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hxT⟩⟩
          rw [h1, Finset.card_singleton]; exact ⟨0, rfl⟩
        · obtain ⟨Wstar, hWstar_take, rfl⟩ := List.mem_map.mp hWtail
          have hWstar_tcut := hLstar_tcut Wstar (List.mem_of_mem_take hWstar_take)
          unfold IsTCut at hWstar_tcut ⊢
          -- Parity of `(liftW Wstar ∩ T).card` equals parity of `(Wstar ∩ Tstar).card`
          let Wout := (Finset.univ.filter (fun w : V => w ∉ B)).filter (fun w => f w ∈ Wstar)
          have hWout_card : (Wout ∩ T).card = ((Wstar.erase none) ∩ Tstar).card := by
            refine Finset.card_bij (fun w _ => f w) ?_ ?_ ?_
            · intro w hw
              obtain ⟨hw_out, hwT⟩ := Finset.mem_inter.mp hw
              obtain ⟨hw_nb, hwW⟩ := Finset.mem_filter.mp hw_out
              have hnb : w ∉ B := (Finset.mem_filter.mp hw_nb).2
              refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hwW⟩, ?_⟩
              · simp [f, hnb]
              · simp [f, hnb, Tstar, hwT]
            · intro w₁ hw₁ w₂ hw₂ heq
              have hnb1 : w₁ ∉ B := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hw₁).1).1).2
              have hnb2 : w₂ ∉ B := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hw₂).1).1).2
              simp only [f, dif_neg hnb1, dif_neg hnb2] at heq
              exact congrArg Subtype.val (Option.some.inj heq)
            · intro a ha
              obtain ⟨ha_er, haT⟩ := Finset.mem_inter.mp ha
              obtain ⟨ha_ne, haW⟩ := Finset.mem_erase.mp ha_er
              cases a with
              | none => exact absurd rfl ha_ne
              | some b =>
                have hbT : b.1 ∈ T := by simpa [Tstar] using haT
                have hfb : f b.1 = some b := by simp [f, b.2]
                refine ⟨b.1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, hfb ▸ haW⟩, hbT⟩, hfb⟩
          by_cases hnone : none ∈ Wstar
          · have hsplit : liftW Wstar ∩ T = (B ∩ T) ∪ (Wout ∩ T) := by
              ext w; simp only [liftW, Wout, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
                Finset.mem_univ, true_and]
              by_cases hwB : w ∈ B
              · simp [f, hwB, hnone]
              · simp [f, hwB]
            have hdisj_BT : Disjoint (B ∩ T) (Wout ∩ T) :=
              Finset.disjoint_left.mpr fun w h1 h2 =>
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).1).2
                  (Finset.mem_inter.mp h1).1
            rw [hsplit, Finset.card_union_of_disjoint hdisj_BT, hWout_card]
            have hWstar_split : Wstar ∩ Tstar =
                (if none ∈ Tstar then {none} else ∅) ∪ ((Wstar.erase none) ∩ Tstar) := by
              ext a; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
              by_cases ha : a = none
              · subst ha; by_cases ht : none ∈ Tstar <;> simp [hnone, ht]
              · by_cases ht : none ∈ Tstar <;> simp [ha, ht]
            have hdisj_st : Disjoint (if none ∈ Tstar then ({none} : Finset Vstar) else ∅)
                ((Wstar.erase none) ∩ Tstar) := by
              split_ifs
              · exact Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_erase.mp (Finset.mem_inter.mp h).1).1 rfl
              · exact Finset.disjoint_empty_left _
            have hWstar_card : (Wstar ∩ Tstar).card =
                (if none ∈ Tstar then ({none} : Finset Vstar) else ∅).card + ((Wstar.erase none) ∩ Tstar).card := by
              rw [← Finset.card_union_of_disjoint hdisj_st, ← hWstar_split]
            have hWstar_odd : Odd (Wstar ∩ Tstar).card := by convert hWstar_tcut
            rw [hWstar_card] at hWstar_odd
            rw [Nat.odd_iff] at hWstar_odd ⊢
            by_cases hodd_BT : Odd (B ∩ T).card
            · have hnt : none ∈ Tstar := by simp [Tstar, hodd_BT]
              rw [if_pos hnt, Finset.card_singleton] at hWstar_odd
              have h1 := Nat.odd_iff.mp hodd_BT; omega
            · have hnt : none ∉ Tstar := by simp [Tstar, hodd_BT]
              rw [if_neg hnt, Finset.card_empty] at hWstar_odd
              have h1 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd_BT); omega
          · have heq_lift : liftW Wstar ∩ T = Wout ∩ T := by
              ext w; simp only [liftW, Wout, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hwB : w ∈ B
              · simp [f, hwB, hnone]
              · simp [f, hwB]
            have heq_er : Wstar.erase none = Wstar := Finset.erase_eq_of_notMem hnone
            rw [heq_lift, hWout_card, heq_er]
            convert hWstar_tcut
      · -- Pairwise disjointness of cuts in `{x} :: L_tail`
        have hlift_cut : ∀ Wstar : Finset Vstar,
            G.cut G.edges (liftW Wstar) = Gstar.cut Gstar.edges Wstar := by
          intro Wstar
          rw [map_cut_eq G f Wstar]
          congr 1; ext w; simp [liftW]
        rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro W hW
          obtain ⟨Wstar, _, rfl⟩ := List.mem_map.mp hW
          rw [hlift_cut Wstar]
          refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
          have heGstar : e ∈ Gstar.edges := (Finset.mem_filter.mp he2).1
          rw [hGstar_edges] at heGstar
          exact (Finset.mem_sdiff.mp heGstar).2 he1
        · rw [List.pairwise_map]
          have hpw_take : (Lstar.take (G.tau T - 1)).Pairwise
              (fun W₁ W₂ => Disjoint (Gstar.cut Gstar.edges W₁) (Gstar.cut Gstar.edges W₂)) :=
            hLstar_disj.sublist (List.take_sublist _ _)
          exact hpw_take.imp fun {W₁ W₂} h => by
            rw [hlift_cut W₁, hlift_cut W₂]; exact h
    · -- Disconnected case: split along `S := G.comp G.edges r` and `Sᶜ`
      let S := G.comp G.edges r
      have hrS : r ∈ S := (mem_comp_iff G G.edges r r).mpr (reach_refl G G.edges r)
      have hScne : Sᶜ.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hconn
        ext x; simp only [Finset.mem_univ, iff_true]
        by_contra hx
        have : x ∈ Sᶜ := Finset.mem_compl.mpr hx
        rw [h] at this; exact Finset.notMem_empty x this
      obtain ⟨t0, ht0c⟩ := hScne
      have ht0_not : t0 ∉ S := Finset.mem_compl.mp ht0c
      have hcut_empty : G.cut G.edges S = ∅ := cut_comp_eq_empty G G.edges r
      have hno_cross : ∀ e ∈ G.edges, G.u e ∈ S ↔ G.v e ∈ S := by
        intro e he
        by_contra hiff
        have hmem : e ∈ G.cut G.edges S := by
          rw [mem_cut_iff]; refine ⟨he, ?_⟩
          by_cases hu : G.u e ∈ S <;> by_cases hv : G.v e ∈ S
          · exact absurd (iff_of_true hu hv) hiff
          · exact Or.inl ⟨hu, hv⟩
          · exact Or.inr ⟨hu, hv⟩
          · exact absurd (iff_of_false hu hv) hiff
        rw [hcut_empty] at hmem; exact Finset.notMem_empty e hmem
      let V₁ := {x : V // x ∈ S}
      let V₂ := {x : V // x ∉ S}
      let E₁ := G.edges.filter (fun e => G.u e ∈ S)
      let E₂ := G.edges.filter (fun e => G.u e ∉ S)
      let G₁ : MG V₁ E := {
        edges := E₁
        u := fun e => if h : G.u e ∈ S then ⟨G.u e, h⟩ else ⟨r, hrS⟩
        v := fun e => if h : G.v e ∈ S then ⟨G.v e, h⟩ else ⟨r, hrS⟩
        ne := fun e he => by
          obtain ⟨heG, huS⟩ := Finset.mem_filter.mp he
          have hvS := (hno_cross e heG).mp huS
          simp only [dif_pos huS, dif_pos hvS]
          intro h; exact G.ne e heG (congrArg Subtype.val h)
      }
      let G₂ : MG V₂ E := {
        edges := E₂
        u := fun e => if h : G.u e ∉ S then ⟨G.u e, h⟩ else ⟨t0, ht0_not⟩
        v := fun e => if h : G.v e ∉ S then ⟨G.v e, h⟩ else ⟨t0, ht0_not⟩
        ne := fun e he => by
          obtain ⟨heG, huS⟩ := Finset.mem_filter.mp he
          have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
          simp only [dif_pos huS, dif_pos hvS]
          intro h; exact G.ne e heG (congrArg Subtype.val h)
      }
      let col₁ : V₁ → Bool := fun x => col x.1
      let col₂ : V₂ → Bool := fun x => col x.1
      let T₁ : Finset V₁ := Finset.univ.filter (fun x => x.1 ∈ T)
      let T₂ : Finset V₂ := Finset.univ.filter (fun x => x.1 ∈ T)
      have hcard1 : Fintype.card V₁ < n := by
        rw [Fintype.card_subtype, ← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun h => ht0_not (by rw [show S = Finset.univ by simpa using h]; exact Finset.mem_univ t0)⟩)
      have hcard2 : Fintype.card V₂ < n := by
        rw [Fintype.card_subtype, ← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun h => by
            have : r ∈ Finset.univ.filter (fun x : V => x ∉ S) := by rw [h]; exact Finset.mem_univ r
            exact (Finset.mem_filter.mp this).2 hrS⟩)
      have hbip1 : ∀ e ∈ G₁.edges, col₁ (G₁.u e) ≠ col₁ (G₁.v e) := by
        intro e he
        obtain ⟨heG, huS⟩ := Finset.mem_filter.mp he
        have hvS := (hno_cross e heG).mp huS
        simp only [col₁, G₁, dif_pos huS, dif_pos hvS]; exact hbip e heG
      have hbip2 : ∀ e ∈ G₂.edges, col₂ (G₂.u e) ≠ col₂ (G₂.v e) := by
        intro e he
        obtain ⟨heG, huS⟩ := Finset.mem_filter.mp he
        have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
        simp only [col₂, G₂, dif_pos huS, dif_pos hvS]; exact hbip e heG
      have hdeg1_eq : ∀ (J : Finset E) (x : V₁), J ⊆ G.edges →
          G₁.deg (J ∩ E₁) x = G.deg J x.1 := by
        intro J x hJG
        unfold deg; apply congrArg Finset.card; apply Finset.ext; intro e
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_inter, E₁, Finset.mem_filter, inc, G₁]
        constructor
        · rintro ⟨⟨heJ, heG, huS⟩, hinc⟩
          have hvS := (hno_cross e heG).mp huS
          simp only [dif_pos huS, dif_pos hvS] at hinc
          exact ⟨heJ, hinc.elim (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))⟩
        · rintro ⟨heJ, hinc⟩
          have heG := hJG heJ
          have huS : G.u e ∈ S := by
            rcases hinc with h | h
            · exact h ▸ x.2
            · exact (hno_cross e heG).mpr (h ▸ x.2)
          have hvS := (hno_cross e heG).mp huS
          simp only [dif_pos huS, dif_pos hvS]
          exact ⟨⟨heJ, heG, huS⟩, hinc.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))⟩
      have hdeg2_eq : ∀ (J : Finset E) (x : V₂), J ⊆ G.edges →
          G₂.deg (J ∩ E₂) x = G.deg J x.1 := by
        intro J x hJG
        unfold deg; apply congrArg Finset.card; apply Finset.ext; intro e
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_inter, E₂, Finset.mem_filter, inc, G₂]
        constructor
        · rintro ⟨⟨heJ, heG, huS⟩, hinc⟩
          have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
          simp only [dif_pos huS, dif_pos hvS] at hinc
          exact ⟨heJ, hinc.elim (fun h => Or.inl (congrArg Subtype.val h)) (fun h => Or.inr (congrArg Subtype.val h))⟩
        · rintro ⟨heJ, hinc⟩
          have heG := hJG heJ
          have huS : G.u e ∉ S := by
            rcases hinc with h | h
            · exact h ▸ x.2
            · exact mt (hno_cross e heG).mp (h ▸ x.2)
          have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
          simp only [dif_pos huS, dif_pos hvS]
          exact ⟨⟨heJ, heG, huS⟩, hinc.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))⟩
      have hsplit_join : ∀ J, G.IsTJoin T J →
          G₁.IsTJoin T₁ (J ∩ E₁) ∧ G₂.IsTJoin T₂ (J ∩ E₂) ∧ J.card = (J ∩ E₁).card + (J ∩ E₂).card := by
        intro J hJ
        refine ⟨⟨Finset.inter_subset_right, fun x => ?_⟩,
                ⟨Finset.inter_subset_right, fun x => ?_⟩, ?_⟩
        · rw [hdeg1_eq J x hJ.1]; simpa [T₁] using hJ.2 x.1
        · rw [hdeg2_eq J x hJ.1]; simpa [T₂] using hJ.2 x.1
        · have hu : (J ∩ E₁) ∪ (J ∩ E₂) = J := by
            ext e; simp only [Finset.mem_union, Finset.mem_inter, E₁, E₂, Finset.mem_filter]
            exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),
              fun heJ => by by_cases hu : G.u e ∈ S; exact Or.inl ⟨heJ, hJ.1 heJ, hu⟩; exact Or.inr ⟨heJ, hJ.1 heJ, hu⟩⟩
          have hd : Disjoint (J ∩ E₁) (J ∩ E₂) :=
            Finset.disjoint_left.mpr fun e h1 h2 =>
              (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
                (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
          rw [← Finset.card_union_of_disjoint hd, hu]
      have hcomb_join : ∀ J₁ J₂, G₁.IsTJoin T₁ J₁ → G₂.IsTJoin T₂ J₂ →
          G.IsTJoin T (J₁ ∪ J₂) ∧ (J₁ ∪ J₂).card = J₁.card + J₂.card := by
        intro J₁ J₂ h1 h2
        have hdisjE : Disjoint J₁ J₂ :=
          Finset.disjoint_left.mpr fun e he1 he2 =>
            (Finset.mem_filter.mp (h2.1 he2)).2 (Finset.mem_filter.mp (h1.1 he1)).2
        have hsub : J₁ ∪ J₂ ⊆ G.edges :=
          Finset.union_subset (h1.1.trans (Finset.filter_subset _ _)) (h2.1.trans (Finset.filter_subset _ _))
        have hi1 : (J₁ ∪ J₂) ∩ E₁ = J₁ := by
          ext e; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hu, he1⟩ => hu.resolve_right (fun he2 => (Finset.mem_filter.mp (h2.1 he2)).2 (Finset.mem_filter.mp he1).2),
            fun he1 => ⟨Or.inl he1, h1.1 he1⟩⟩
        have hi2 : (J₁ ∪ J₂) ∩ E₂ = J₂ := by
          ext e; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hu, he2⟩ => hu.resolve_left (fun he1 => (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp (h1.1 he1)).2),
            fun he2 => ⟨Or.inr he2, h2.1 he2⟩⟩
        refine ⟨⟨hsub, fun x => ?_⟩, Finset.card_union_of_disjoint hdisjE⟩
        by_cases hxS : x ∈ S
        · rw [← hdeg1_eq (J₁ ∪ J₂) ⟨x, hxS⟩ hsub, hi1]
          simpa [T₁] using h1.2 ⟨x, hxS⟩
        · rw [← hdeg2_eq (J₁ ∪ J₂) ⟨x, hxS⟩ hsub, hi2]
          simpa [T₂] using h2.2 ⟨x, hxS⟩
      obtain ⟨J₀, hJ₀⟩ := hexJ
      have hex1 : ∃ J₁, G₁.IsTJoin T₁ J₁ := ⟨J₀ ∩ E₁, (hsplit_join J₀ hJ₀).1⟩
      have hex2 : ∃ J₂, G₂.IsTJoin T₂ J₂ := ⟨J₀ ∩ E₂, (hsplit_join J₀ hJ₀).2.1⟩
      have htau_add : G.tau T = G₁.tau T₁ + G₂.tau T₂ := by
        apply le_antisymm
        · obtain ⟨J₁, h1, hc1⟩ := exists_tjoin_card_eq_tau G₁ hex1
          obtain ⟨J₂, h2, hc2⟩ := exists_tjoin_card_eq_tau G₂ hex2
          obtain ⟨hJ, hcard_u⟩ := hcomb_join J₁ J₂ h1 h2
          have := tau_le G hJ; omega
        · obtain ⟨J, hJ, hcJ⟩ := exists_tjoin_card_eq_tau G ⟨J₀, hJ₀⟩
          obtain ⟨h1, h2, hcard_s⟩ := hsplit_join J hJ
          have l1 := tau_le G₁ h1; have l2 := tau_le G₂ h2; omega
      obtain ⟨L₁, hL1_len, hL1_tcut, hL1_disj⟩ :=
        ih (Fintype.card V₁) hcard1 G₁ col₁ T₁ rfl hbip1 hex1
      obtain ⟨L₂, hL2_len, hL2_tcut, hL2_disj⟩ :=
        ih (Fintype.card V₂) hcard2 G₂ col₂ T₂ rfl hbip2 hex2
      have hcut1_eq : ∀ W : Finset V₁, G₁.cut G₁.edges W = G.cut G.edges (W.image Subtype.val) := by
        intro W; ext e
        rw [mem_cut_iff, mem_cut_iff]
        simp only [Finset.mem_filter, Finset.mem_image, G₁, E₁]
        constructor
        · rintro ⟨⟨heG, huS⟩, hside⟩
          have hvS := (hno_cross e heG).mp huS
          simp only [dif_pos huS, dif_pos hvS] at hside
          refine ⟨heG, ?_⟩
          rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨⟨⟨G.u e, huS⟩, hu, rfl⟩, fun ⟨a, ha, hval⟩ => hv ((show (⟨G.v e, hvS⟩ : V₁) = a from Subtype.ext hval.symm) ▸ ha)⟩
          · exact Or.inr ⟨fun ⟨a, ha, hval⟩ => hu ((show (⟨G.u e, huS⟩ : V₁) = a from Subtype.ext hval.symm) ▸ ha), ⟨⟨G.v e, hvS⟩, hv, rfl⟩⟩
        · rintro ⟨heG, hside⟩
          have huS : G.u e ∈ S := by
            rcases hside with ⟨⟨a, _, ha⟩, _⟩ | ⟨_, ⟨a, _, ha⟩⟩
            · exact ha ▸ a.2
            · exact (hno_cross e heG).mpr (ha ▸ a.2)
          have hvS := (hno_cross e heG).mp huS
          refine ⟨⟨heG, huS⟩, ?_⟩
          simp only [dif_pos huS, dif_pos hvS]
          rcases hside with ⟨⟨a, haW, ha⟩, hv⟩ | ⟨hu, ⟨a, haW, ha⟩⟩
          · exact Or.inl ⟨(show (⟨G.u e, huS⟩ : V₁) = a from Subtype.ext ha.symm) ▸ haW, fun h => hv ⟨⟨G.v e, hvS⟩, h, rfl⟩⟩
          · exact Or.inr ⟨fun h => hu ⟨⟨G.u e, huS⟩, h, rfl⟩, (show (⟨G.v e, hvS⟩ : V₁) = a from Subtype.ext ha.symm) ▸ haW⟩
      have hcut2_eq : ∀ W : Finset V₂, G₂.cut G₂.edges W = G.cut G.edges (W.image Subtype.val) := by
        intro W; ext e
        rw [mem_cut_iff, mem_cut_iff]
        simp only [Finset.mem_filter, Finset.mem_image, G₂, E₂]
        constructor
        · rintro ⟨⟨heG, huS⟩, hside⟩
          have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
          simp only [dif_pos huS, dif_pos hvS] at hside
          refine ⟨heG, ?_⟩
          rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Or.inl ⟨⟨⟨G.u e, huS⟩, hu, rfl⟩, fun ⟨a, ha, hval⟩ => hv ((show (⟨G.v e, hvS⟩ : V₂) = a from Subtype.ext hval.symm) ▸ ha)⟩
          · exact Or.inr ⟨fun ⟨a, ha, hval⟩ => hu ((show (⟨G.u e, huS⟩ : V₂) = a from Subtype.ext hval.symm) ▸ ha), ⟨⟨G.v e, hvS⟩, hv, rfl⟩⟩
        · rintro ⟨heG, hside⟩
          have huS : G.u e ∉ S := by
            rcases hside with ⟨⟨a, _, ha⟩, _⟩ | ⟨_, ⟨a, _, ha⟩⟩
            · exact ha ▸ a.2
            · exact mt (hno_cross e heG).mp (ha ▸ a.2)
          have hvS : G.v e ∉ S := mt (hno_cross e heG).mpr huS
          refine ⟨⟨heG, huS⟩, ?_⟩
          simp only [dif_pos huS, dif_pos hvS]
          rcases hside with ⟨⟨a, haW, ha⟩, hv⟩ | ⟨hu, ⟨a, haW, ha⟩⟩
          · exact Or.inl ⟨(show (⟨G.u e, huS⟩ : V₂) = a from Subtype.ext ha.symm) ▸ haW, fun h => hv ⟨⟨G.v e, hvS⟩, h, rfl⟩⟩
          · exact Or.inr ⟨fun h => hu ⟨⟨G.u e, huS⟩, h, rfl⟩, (show (⟨G.v e, hvS⟩ : V₂) = a from Subtype.ext ha.symm) ▸ haW⟩
      refine ⟨L₁.map (fun W => W.image Subtype.val) ++ L₂.map (fun W => W.image Subtype.val), ?_, ?_, ?_⟩
      · simp [hL1_len, hL2_len, htau_add]
      · intro W hW
        rcases List.mem_append.mp hW with h1 | h2
        · obtain ⟨W₁, hW1, rfl⟩ := List.mem_map.mp h1
          have ht := hL1_tcut W₁ hW1
          unfold IsTCut at ht ⊢
          have hcard_eq : (W₁.image Subtype.val ∩ T).card = (W₁ ∩ T₁).card := by
            refine Finset.card_bij (fun x hx => ⟨x, by
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1; exact a.2⟩) ?_ ?_ ?_
            · intro x hx
              obtain ⟨hximg, hxT⟩ := Finset.mem_inter.mp hx
              obtain ⟨a, haW, rfl⟩ := Finset.mem_image.mp hximg
              exact Finset.mem_inter.mpr ⟨haW, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩⟩
            · intro x₁ _ x₂ _ heq; exact congrArg Subtype.val heq
            · intro a ha
              obtain ⟨haW, haT⟩ := Finset.mem_inter.mp ha
              exact ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ haW, (Finset.mem_filter.mp haT).2⟩, rfl⟩
          rw [hcard_eq]; convert ht
        · obtain ⟨W₂, hW2, rfl⟩ := List.mem_map.mp h2
          have ht := hL2_tcut W₂ hW2
          unfold IsTCut at ht ⊢
          have hcard_eq : (W₂.image Subtype.val ∩ T).card = (W₂ ∩ T₂).card := by
            refine Finset.card_bij (fun x hx => ⟨x, by
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).1; exact a.2⟩) ?_ ?_ ?_
            · intro x hx
              obtain ⟨hximg, hxT⟩ := Finset.mem_inter.mp hx
              obtain ⟨a, haW, rfl⟩ := Finset.mem_image.mp hximg
              exact Finset.mem_inter.mpr ⟨haW, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩⟩
            · intro x₁ _ x₂ _ heq; exact congrArg Subtype.val heq
            · intro a ha
              obtain ⟨haW, haT⟩ := Finset.mem_inter.mp ha
              exact ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ haW, (Finset.mem_filter.mp haT).2⟩, rfl⟩
          rw [hcard_eq]; convert ht
      · rw [List.pairwise_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.pairwise_map]
          exact hL1_disj.imp fun {W₁ W₂} h => by rw [← hcut1_eq, ← hcut1_eq]; exact h
        · rw [List.pairwise_map]
          exact hL2_disj.imp fun {W₁ W₂} h => by rw [← hcut2_eq, ← hcut2_eq]; exact h
        · intro W₁ h1 W₂ h2
          obtain ⟨A₁, _, rfl⟩ := List.mem_map.mp h1
          obtain ⟨A₂, _, rfl⟩ := List.mem_map.mp h2
          rw [← hcut1_eq, ← hcut2_eq]
          exact Finset.disjoint_left.mpr fun e he1 he2 =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2

lemma pairwise_disjoint_cuts_sum_le (G : MG V E) (L : List (Finset V))
    (hpw : L.Pairwise (fun W₁ W₂ => Disjoint (G.cut G.edges W₁) (G.cut G.edges W₂))) :
    (L.map (fun W => (G.cut G.edges W).card)).sum ≤ G.edges.card := by
  suffices h : ∀ (A : Finset E),
      (∀ W ∈ L, G.cut G.edges W ⊆ A) →
      (L.map (fun W => (G.cut G.edges W).card)).sum ≤ A.card by
    exact h G.edges (fun W _ => Finset.filter_subset _ _)
  induction L with
  | nil => intro A _; simp
  | cons W rest ih =>
    intro A hsub
    rw [List.pairwise_cons] at hpw
    have hW_sub : G.cut G.edges W ⊆ A := hsub W (by simp)
    have hrest_sub : ∀ W' ∈ rest, G.cut G.edges W' ⊆ A \ G.cut G.edges W := by
      intro W' hW' e he
      exact Finset.mem_sdiff.mpr ⟨hsub W' (List.mem_cons_of_mem W hW') he,
        Finset.disjoint_right.mp (hpw.1 W' hW') he⟩
    have hih := ih hpw.2 (A \ G.cut G.edges W) hrest_sub
    have hcard_s := Finset.card_sdiff_add_card_eq_card hW_sub
    simp only [List.map_cons, List.sum_cons]
    omega

/- ### Pillar 4a: Edge Subdivision ⇒ Small Parity Subgraph (`5 * #P ≤ #G.edges`) -/

lemma exists_small_parity_subgraph {V E : Type} [Fintype V] (G : MG V E)
    (h5 : ∀ S : Finset V, Odd (G.cut G.edges S).card → 5 ≤ (G.cut G.edges S).card) :
    ∃ P : Finset E, P ⊆ G.edges ∧ G.IsEven (G.edges \ P) ∧ 5 * P.card ≤ G.edges.card := by
  let EdgeSub := {e : E // e ∈ G.edges}
  let Vsub := V ⊕ EdgeSub
  let Esub := EdgeSub × Bool
  let Gsub : MG Vsub Esub := {
    edges := Finset.univ
    u := fun p => if p.2 then Sum.inl (G.v p.1.1) else Sum.inl (G.u p.1.1)
    v := fun p => Sum.inr p.1
    ne := fun p _ => by cases p.2 <;> simp
  }
  let col : Vsub → Bool := fun x => match x with
    | Sum.inl _ => false
    | Sum.inr _ => true
  have hbip : ∀ p ∈ Gsub.edges, col (Gsub.u p) ≠ col (Gsub.v p) := by
    intro p _
    cases hb : p.2 <;> simp [Gsub, col, hb]
  let Tsub : Finset Vsub := Finset.univ.filter (fun x => match x with
    | Sum.inl v => Odd (G.deg G.edges v)
    | Sum.inr _ => false)
  -- Helper: degree of `Sum.inr e` in any `A : Finset Esub`
  have hdeg_inr : ∀ (A : Finset Esub) (e : EdgeSub),
      Gsub.deg A (Sum.inr e) =
        (if (e, false) ∈ A then 1 else 0) + (if (e, true) ∈ A then 1 else 0) := by
    intro A e
    have hfil : A.filter (fun p => Gsub.inc p (Sum.inr e)) =
        (if (e, false) ∈ A then {(e, false)} else ∅) ∪
        (if (e, true) ∈ A then {(e, true)} else ∅) := by
      ext ⟨e', b⟩
      rw [Finset.mem_filter, Finset.mem_union]
      have hinc : Gsub.inc (e', b) (Sum.inr e) ↔ e' = e := by
        unfold inc; simp only [Gsub]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_or] <;>
          exact ⟨fun h => Sum.inr.inj h, fun h => congrArg Sum.inr h⟩
      rw [hinc]
      cases b
      · by_cases h1 : (e, false) ∈ A <;> by_cases h2 : (e, true) ∈ A
        · rw [if_pos h1, if_pos h2, Finset.mem_singleton, Finset.mem_singleton]
          exact ⟨fun ⟨_, heq⟩ => Or.inl (Prod.ext heq rfl),
            fun h => h.elim (fun hp => ⟨hp ▸ h1, congrArg Prod.fst hp⟩) (fun hp => by cases congrArg Prod.snd hp)⟩
        · rw [if_pos h1, if_neg h2, Finset.mem_singleton]
          simp only [Finset.notMem_empty, or_false]
          exact ⟨fun ⟨_, heq⟩ => Prod.ext heq rfl, fun hp => ⟨hp ▸ h1, congrArg Prod.fst hp⟩⟩
        · rw [if_neg h1, if_pos h2, Finset.mem_singleton]
          simp only [Finset.notMem_empty, false_or]
          exact ⟨fun ⟨hA, heq⟩ => absurd (heq ▸ hA) h1, fun hp => by cases congrArg Prod.snd hp⟩
        · rw [if_neg h1, if_neg h2]
          simp only [Finset.notMem_empty, or_self, iff_false]
          exact fun ⟨hA, heq⟩ => h1 (heq ▸ hA)
      · by_cases h1 : (e, false) ∈ A <;> by_cases h2 : (e, true) ∈ A
        · rw [if_pos h1, if_pos h2, Finset.mem_singleton, Finset.mem_singleton]
          exact ⟨fun ⟨_, heq⟩ => Or.inr (Prod.ext heq rfl),
            fun h => h.elim (fun hp => by cases congrArg Prod.snd hp) (fun hp => ⟨hp ▸ h2, congrArg Prod.fst hp⟩)⟩
        · rw [if_pos h1, if_neg h2, Finset.mem_singleton]
          simp only [Finset.notMem_empty, or_false]
          exact ⟨fun ⟨hA, heq⟩ => absurd (heq ▸ hA) h2, fun hp => by cases congrArg Prod.snd hp⟩
        · rw [if_neg h1, if_pos h2, Finset.mem_singleton]
          simp only [Finset.notMem_empty, false_or]
          exact ⟨fun ⟨_, heq⟩ => Prod.ext heq rfl, fun hp => ⟨hp ▸ h2, congrArg Prod.fst hp⟩⟩
        · rw [if_neg h1, if_neg h2]
          simp only [Finset.notMem_empty, or_self, iff_false]
          exact fun ⟨hA, heq⟩ => h2 (heq ▸ hA)
    unfold deg; rw [hfil]
    have hdisj : Disjoint (if (e, false) ∈ A then ({(e, false)} : Finset Esub) else ∅)
        (if (e, true) ∈ A then ({(e, true)} : Finset Esub) else ∅) := by
      split_ifs <;> simp
    rw [Finset.card_union_of_disjoint hdisj]
    split_ifs <;> simp
  -- Helper: degree of `Sum.inl v` in a balanced subset `A` (`(e, false) ∈ A ↔ (e, true) ∈ A`)
  have hdeg_inl_balanced : ∀ (A : Finset Esub) (P : Finset E),
      P ⊆ G.edges →
      (∀ e : EdgeSub, (e, false) ∈ A ↔ e.1 ∈ P) →
      (∀ e : EdgeSub, (e, true) ∈ A ↔ e.1 ∈ P) →
      ∀ v : V, Gsub.deg A (Sum.inl v) = G.deg P v := by
    intro A P hPG hfalse htrue v
    unfold deg
    refine Finset.card_bij (fun p _ => p.1.1) ?_ ?_ ?_
    · intro ⟨e, b⟩ hp
      obtain ⟨hpA, hinc⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · cases b
        · exact (hfalse e).mp hpA
        · exact (htrue e).mp hpA
      · unfold inc at hinc ⊢; simp only [Gsub] at hinc
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, or_false] at hinc
          exact Or.inl (Sum.inl.inj hinc)
        · simp only [↓reduceIte, reduceCtorEq, or_false] at hinc
          exact Or.inr (Sum.inl.inj hinc)
    · intro ⟨e₁, b₁⟩ hp₁ ⟨e₂, b₂⟩ hp₂ heq
      have he12 : e₁ = e₂ := Subtype.ext heq
      subst he12
      have hinc1 := (Finset.mem_filter.mp hp₁).2
      have hinc2 := (Finset.mem_filter.mp hp₂).2
      unfold inc at hinc1 hinc2; simp only [Gsub] at hinc1 hinc2
      have hne := G.ne e₁.1 e₁.2
      cases b₁ <;> cases b₂
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, or_false] at hinc1
        simp only [↓reduceIte, reduceCtorEq, or_false] at hinc2
        exact absurd ((Sum.inl.inj hinc1).trans (Sum.inl.inj hinc2).symm) hne
      · simp only [↓reduceIte, reduceCtorEq, or_false] at hinc1
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, or_false] at hinc2
        exact absurd ((Sum.inl.inj hinc2).trans (Sum.inl.inj hinc1).symm) hne
      · rfl
    · intro e he
      obtain ⟨heP, hinc⟩ := Finset.mem_filter.mp he
      have heG : e ∈ G.edges := hPG heP
      rcases hinc with hu | hv
      · refine ⟨(⟨e, heG⟩, false), Finset.mem_filter.mpr ⟨(hfalse ⟨e, heG⟩).mpr heP, ?_⟩, rfl⟩
        unfold inc; simp [Gsub, hu]
      · refine ⟨(⟨e, heG⟩, true), Finset.mem_filter.mpr ⟨(htrue ⟨e, heG⟩).mpr heP, ?_⟩, rfl⟩
        unfold inc; simp [Gsub, hv]
  -- `Gsub.edges` itself is a `Tsub`-join of `Gsub`
  have hex_sub : ∃ J, Gsub.IsTJoin Tsub J := by
    refine ⟨Gsub.edges, Subset.rfl, fun x => ?_⟩
    cases x with
    | inl v =>
      rw [hdeg_inl_balanced Gsub.edges G.edges Subset.rfl
            (fun e => by simp [Gsub, e.2]) (fun e => by simp [Gsub, e.2]) v]
      simp [Tsub]
    | inr e =>
      rw [hdeg_inr Gsub.edges e]
      simp [Gsub, Tsub]
  -- Every `Tsub`-cut `W` of `Gsub` has size `≥ 5`
  have htcut_ge5 : ∀ W : Finset Vsub, IsTCut Tsub W → 5 ≤ (Gsub.cut Gsub.edges W).card := by
    intro W hW
    let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ W)
    have hcard_WT : (W ∩ Tsub).card = (S.filter (fun v => Odd (G.deg G.edges v))).card := by
      refine Finset.card_bij (fun x hx => match x with
        | Sum.inl v => v
        | Sum.inr e => False.elim (by
            have hT := (Finset.mem_inter.mp hx).2
            simp [Tsub] at hT)) ?_ ?_ ?_
      · intro x hx
        cases x with
        | inl v =>
          obtain ⟨hvW, hvT⟩ := Finset.mem_inter.mp hx
          have hodd : Odd (G.deg G.edges v) := by simpa [Tsub] using hvT
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvW⟩, hodd⟩
        | inr e =>
          have hT := (Finset.mem_inter.mp hx).2; simp [Tsub] at hT
      · intro x₁ hx₁ x₂ hx₂ heq
        cases x₁ with
        | inl v₁ =>
          cases x₂ with
          | inl v₂ => exact congrArg Sum.inl heq
          | inr e₂ => have hT := (Finset.mem_inter.mp hx₂).2; simp [Tsub] at hT
        | inr e₁ => have hT := (Finset.mem_inter.mp hx₁).2; simp [Tsub] at hT
      · intro v hv
        obtain ⟨hvS, hodd⟩ := Finset.mem_filter.mp hv
        have hvW : Sum.inl v ∈ W := (Finset.mem_filter.mp hvS).2
        refine ⟨Sum.inl v, Finset.mem_inter.mpr ⟨hvW, by simp [Tsub, hodd]⟩, rfl⟩
    have hcutS_odd : Odd (G.cut G.edges S).card := by
      have hmod := cut_card_mod2_eq_sum_deg G Subset.rfl S
      have hsum_mod : (∑ v ∈ S, G.deg G.edges v) % 2 =
          (S.filter (fun v => Odd (G.deg G.edges v))).card % 2 := by
        have hgen : ∀ A : Finset V, (∑ v ∈ A, G.deg G.edges v) % 2 =
            (A.filter (fun v => Odd (G.deg G.edges v))).card % 2 := by
          intro A
          induction A using Finset.induction_on with
          | empty => simp
          | @insert a A ha ihA =>
            rw [Finset.sum_insert ha, Finset.filter_insert]
            by_cases ho : Odd (G.deg G.edges a)
            · rw [if_pos ho, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
              have := Nat.odd_iff.mp ho; omega
            · rw [if_neg ho]
              have := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho); omega
        exact hgen S
      unfold IsTCut at hW
      have hW' : Odd (W ∩ Tsub).card := by convert hW
      rw [hcard_WT, Nat.odd_iff] at hW'
      rw [Nat.odd_iff]; omega
    have h5S : 5 ≤ (G.cut G.edges S).card := h5 S hcutS_odd
    -- Inject `G.cut G.edges S` into `Gsub.cut Gsub.edges W`
    have hle_cut : (G.cut G.edges S).card ≤ (Gsub.cut Gsub.edges W).card := by
      -- Map `Gsub.cut Gsub.edges W` onto a superset of `G.cut G.edges S` via `p ↦ p.1.1`!
      have hsurj : G.cut G.edges S ⊆ (Gsub.cut Gsub.edges W).image (fun p => p.1.1) := by
        intro e he
        obtain ⟨heG, hside⟩ := (mem_cut_iff G G.edges S e).mp he
        rw [Finset.mem_image]
        have huS : G.u e ∈ S ↔ Sum.inl (G.u e) ∈ W := by simp [S]
        have hvS : G.v e ∈ S ↔ Sum.inl (G.v e) ∈ W := by simp [S]
        by_cases hmid : Sum.inr (⟨e, heG⟩ : EdgeSub) ∈ W
        · rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · refine ⟨(⟨e, heG⟩, true), ?_, rfl⟩
            rw [mem_cut_iff]; refine ⟨Finset.mem_univ _, Or.inr ⟨?_, hmid⟩⟩
            simp [Gsub, ← hvS, hv]
          · refine ⟨(⟨e, heG⟩, false), ?_, rfl⟩
            rw [mem_cut_iff]; refine ⟨Finset.mem_univ _, Or.inr ⟨?_, hmid⟩⟩
            simp [Gsub, ← huS, hu]
        · rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · refine ⟨(⟨e, heG⟩, false), ?_, rfl⟩
            rw [mem_cut_iff]; refine ⟨Finset.mem_univ _, Or.inl ⟨?_, hmid⟩⟩
            simp [Gsub, ← huS, hu]
          · refine ⟨(⟨e, heG⟩, true), ?_, rfl⟩
            rw [mem_cut_iff]; refine ⟨Finset.mem_univ _, Or.inl ⟨?_, hmid⟩⟩
            simp [Gsub, ← hvS, hv]
      exact (Finset.card_le_card hsurj).trans Finset.card_image_le
    exact h5S.trans hle_cut
  -- Wait: replace the `injOn` above without needing a dummy fallback!
  -- Apply `seymour_sebo_tcut_packing` to `(Gsub, col, Tsub)`
  obtain ⟨L, hL_len, hL_tcut, hL_disj⟩ :=
    seymour_sebo_tcut_packing (Fintype.card Vsub) Gsub col Tsub rfl hbip hex_sub
  have h5_tau : 5 * Gsub.tau Tsub ≤ Gsub.edges.card := by
    have hsum_le := pairwise_disjoint_cuts_sum_le Gsub L hL_disj
    have hsum_ge : 5 * L.length ≤ (L.map (fun W => (Gsub.cut Gsub.edges W).card)).sum := by
      have hgen : ∀ M : List (Finset Vsub), (∀ W ∈ M, 5 ≤ (Gsub.cut Gsub.edges W).card) →
          5 * M.length ≤ (M.map (fun W => (Gsub.cut Gsub.edges W).card)).sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons W rest ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hM W (by simp)
          have h2 := ih (fun W' hW' => hM W' (List.mem_cons_of_mem W hW'))
          omega
      exact hgen L (fun W hW => htcut_ge5 W (hL_tcut W hW))
    rw [hL_len] at hsum_ge
    exact hsum_ge.trans hsum_le
  have hGsub_card : Gsub.edges.card = 2 * G.edges.card := by
    simp [Gsub, Esub, EdgeSub, mul_comm]
  -- Extract minimum `Tsub`-join `J'` and collapse back to `P ⊆ G.edges`
  obtain ⟨J', hJ', hJ'_card⟩ := exists_tjoin_card_eq_tau Gsub hex_sub
  have hbal : ∀ e : EdgeSub, (e, false) ∈ J' ↔ (e, true) ∈ J' := by
    intro e
    have hev : Even (Gsub.deg J' (Sum.inr e)) := by
      have hnotT : Sum.inr e ∉ Tsub := by simp [Tsub]
      exact Nat.not_odd_iff_even.mp (mt (hJ'.2 (Sum.inr e)).mp hnotT)
    rw [hdeg_inr J' e, Nat.even_iff] at hev
    by_cases h1 : (e, false) ∈ J' <;> by_cases h2 : (e, true) ∈ J' <;> simp_all
  let P : Finset E := G.edges.filter (fun e => ∃ h : e ∈ G.edges, (⟨e, h⟩, false) ∈ J')
  have hPG : P ⊆ G.edges := Finset.filter_subset _ _
  have hP_false : ∀ e : EdgeSub, (e, false) ∈ J' ↔ e.1 ∈ P := by
    intro e
    simp only [P, Finset.mem_filter]
    exact ⟨fun h => ⟨e.2, e.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  have hP_true : ∀ e : EdgeSub, (e, true) ∈ J' ↔ e.1 ∈ P :=
    fun e => (hbal e).symm.trans (hP_false e)
  have hJ'_double : J'.card = 2 * P.card := by
    have hsplit : J' = (J'.filter (fun p => p.2 = false)) ∪ (J'.filter (fun p => p.2 = true)) := by
      ext ⟨e, b⟩; cases b <;> simp
    have hdisj : Disjoint (J'.filter (fun p => p.2 = false)) (J'.filter (fun p => p.2 = true)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        rw [a] at b; exact absurd b (by decide)
    have hc1 : (J'.filter (fun p => p.2 = false)).card = P.card := by
      refine Finset.card_bij (fun p _ => p.1.1) ?_ ?_ ?_
      · intro ⟨e, b⟩ hp
        obtain ⟨hpJ, hb⟩ := Finset.mem_filter.mp hp
        subst hb; exact (hP_false e).mp hpJ
      · intro ⟨e₁, b₁⟩ hp₁ ⟨e₂, b₂⟩ hp₂ heq
        have hb1 := (Finset.mem_filter.mp hp₁).2
        have hb2 := (Finset.mem_filter.mp hp₂).2
        subst hb1; subst hb2
        exact Prod.ext (Subtype.ext heq) rfl
      · intro e heP
        have heG := hPG heP
        exact ⟨(⟨e, heG⟩, false), Finset.mem_filter.mpr ⟨(hP_false ⟨e, heG⟩).mpr heP, rfl⟩, rfl⟩
    have hc2 : (J'.filter (fun p => p.2 = true)).card = P.card := by
      refine Finset.card_bij (fun p _ => p.1.1) ?_ ?_ ?_
      · intro ⟨e, b⟩ hp
        obtain ⟨hpJ, hb⟩ := Finset.mem_filter.mp hp
        subst hb; exact (hP_true e).mp hpJ
      · intro ⟨e₁, b₁⟩ hp₁ ⟨e₂, b₂⟩ hp₂ heq
        have hb1 := (Finset.mem_filter.mp hp₁).2
        have hb2 := (Finset.mem_filter.mp hp₂).2
        subst hb1; subst hb2
        exact Prod.ext (Subtype.ext heq) rfl
      · intro e heP
        have heG := hPG heP
        exact ⟨(⟨e, heG⟩, true), Finset.mem_filter.mpr ⟨(hP_true ⟨e, heG⟩).mpr heP, rfl⟩, rfl⟩
    calc J'.card = (J'.filter (fun p => p.2 = false) ∪ J'.filter (fun p => p.2 = true)).card :=
          congrArg Finset.card hsplit
      _ = (J'.filter (fun p => p.2 = false)).card + (J'.filter (fun p => p.2 = true)).card :=
          Finset.card_union_of_disjoint hdisj
      _ = 2 * P.card := by omega
  have hHP_even : G.IsEven (G.edges \ P) := by
    refine ⟨Finset.sdiff_subset, fun v => ?_⟩
    have hsplit : G.edges = (G.edges \ P) ∪ P := (Finset.sdiff_union_of_subset hPG).symm
    have hdisj : Disjoint (G.edges \ P) P := Finset.sdiff_disjoint
    have hdeg_add := congrArg (fun X => G.deg X v) hsplit
    rw [deg_union_disjoint G hdisj v] at hdeg_add
    have hdegP_iff : Odd (G.deg P v) ↔ Odd (G.deg G.edges v) := by
      rw [← hdeg_inl_balanced J' P hPG hP_false hP_true v]
      simpa [Tsub] using hJ'.2 (Sum.inl v)
    rw [Nat.even_iff]
    by_cases ho : Odd (G.deg G.edges v)
    · have o1 := Nat.odd_iff.mp ho
      have o2 := Nat.odd_iff.mp (hdegP_iff.mpr ho)
      omega
    · have e1 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
      have e2 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mt hdegP_iff.mp ho))
      omega
  refine ⟨P, hPG, hHP_even, ?_⟩
  omega

/-- Combine the 3-even-subgraph double cover (Pillar 2) with the small parity subgraph
(Pillar 3) via symmetric differences `Hᵢ := (G.edges \ P) △ Cᵢ` to obtain three even
subgraphs covering all edges of `G` with total size `≤ (6/5) |E(G)|`. -/
lemma exists_shu_zhang_even_triple {V E : Type} [Fintype V] (G : MG V E)
    (h5 : ∀ S : Finset V, Odd (G.cut G.edges S).card → 5 ≤ (G.cut G.edges S).card) :
    ∃ H₁ H₂ H₃ : Finset E,
      G.IsEven H₁ ∧ G.IsEven H₂ ∧ G.IsEven H₃ ∧
      (∀ e ∈ G.edges, e ∈ H₁ ∨ e ∈ H₂ ∨ e ∈ H₃) ∧
      5 * (H₁.card + H₂.card + H₃.card) ≤ 6 * G.edges.card := by
  have hno1 : ∀ S : Finset V, (G.cut G.edges S).card ≠ 1 := by
    intro S h1; have := h5 S (h1 ▸ ⟨0, rfl⟩); omega
  have hno3 : ∀ S : Finset V, (G.cut G.edges S).card ≠ 3 := by
    intro S h3; have := h5 S (h3 ▸ ⟨1, rfl⟩); omega
  obtain ⟨C₁, C₂, C₃, hC1, hC2, hC3, hcov⟩ :=
    exists_three_even_double_cover (Fintype.card V) G rfl hno1 hno3
  obtain ⟨P, hPG, hH_ev, h5P⟩ := exists_small_parity_subgraph G h5
  let H := G.edges \ P
  let H₁ := symmDiff H C₁
  let H₂ := symmDiff H C₂
  let H₃ := symmDiff H C₃
  have hH1_ev : G.IsEven H₁ := isEven_symmDiff G hH_ev hC1
  have hH2_ev : G.IsEven H₂ := isEven_symmDiff G hH_ev hC2
  have hH3_ev : G.IsEven H₃ := isEven_symmDiff G hH_ev hC3
  have hcount : ∀ e ∈ G.edges,
      (if e ∈ H₁ then 1 else 0) + (if e ∈ H₂ then 1 else 0) + (if e ∈ H₃ then 1 else 0) =
        1 + if e ∈ P then 1 else 0 := by
    intro e he
    have hc := hcov e he
    have h1 : e ∈ H₁ ↔ (e ∈ H ∧ e ∉ C₁) ∨ (e ∈ C₁ ∧ e ∉ H) := Finset.mem_symmDiff
    have h2 : e ∈ H₂ ↔ (e ∈ H ∧ e ∉ C₂) ∨ (e ∈ C₂ ∧ e ∉ H) := Finset.mem_symmDiff
    have h3 : e ∈ H₃ ↔ (e ∈ H ∧ e ∉ C₃) ∨ (e ∈ C₃ ∧ e ∉ H) := Finset.mem_symmDiff
    have hHmem : e ∈ H ↔ e ∉ P := by simp [H, he]
    by_cases hp : e ∈ P <;> by_cases b1 : e ∈ C₁ <;> by_cases b2 : e ∈ C₂ <;> by_cases b3 : e ∈ C₃ <;>
      simp [hp, b1, b2, b3, h1, h2, h3, hHmem] at hc ⊢
  have hsum_card : H₁.card + H₂.card + H₃.card = G.edges.card + P.card := by
    have hsub_card : ∀ A : Finset E, A ⊆ G.edges →
        A.card = ∑ e ∈ G.edges, if e ∈ A then 1 else 0 := by
      intro A hA
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext e; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hA h, h⟩, fun h => h.2⟩
    rw [hsub_card H₁ hH1_ev.1, hsub_card H₂ hH2_ev.1, hsub_card H₃ hH3_ev.1, hsub_card P hPG]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ e ∈ G.edges, ((if e ∈ H₁ then 1 else 0) + (if e ∈ H₂ then 1 else 0) + (if e ∈ H₃ then 1 else 0))
        = ∑ e ∈ G.edges, (1 + if e ∈ P then 1 else 0) :=
          Finset.sum_congr rfl fun e he => hcount e he
      _ = (∑ _e ∈ G.edges, 1) + ∑ e ∈ G.edges, (if e ∈ P then 1 else 0) := Finset.sum_add_distrib
      _ = G.edges.card + ∑ e ∈ G.edges, (if e ∈ P then 1 else 0) := by simp
  refine ⟨H₁, H₂, H₃, hH1_ev, hH2_ev, hH3_ev, ?_, by omega⟩
  intro e he
  have hc := hcount e he
  by_contra hnone; push Not at hnone
  simp [hnone.1, hnone.2.1, hnone.2.2] at hc; omega

end MG

/- ### Pillar 4b: Bridge to `SimpleGraph V` and Final Shu–Zhang (2005) Theorem 1.2 -/

lemma shu_zhang_theorem :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsBridgeless →
      (∀ S : Finset V,
        let size := (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)).card
        Odd size → 5 ≤ size) →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 6 * #G.edgeFinset := by
  intro V _ _ G _ _ h5_sg
  have hout : ∀ e : Sym2 V, s(e.out.1, e.out.2) = e := fun e => Quot.out_eq e
  let GM : MG V (Sym2 V) := {
    edges := G.edgeFinset
    u := fun e => e.out.1
    v := fun e => e.out.2
    ne := fun e he => by
      have hadj : G.Adj e.out.1 e.out.2 := by
        have hmem : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
        rw [← hout e] at hmem
        exact hmem
      exact G.ne_of_adj hadj
  }
  have hcut_eq : ∀ S : Finset V,
      GM.cut GM.edges S = G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)) := by
    intro S; ext e
    rw [MG.mem_cut_iff, Finset.mem_filter]
    simp only [GM]
    constructor
    · rintro ⟨he, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ⟨he, e.out.1, hu, e.out.2, hv, (hout e).symm⟩
      · exact ⟨he, e.out.2, hv, e.out.1, hu, by rw [Sym2.eq_swap]; exact (hout e).symm⟩
    · rintro ⟨he, a, haS, b, hbS, hab⟩
      refine ⟨he, ?_⟩
      have hpair : s(e.out.1, e.out.2) = s(a, b) := by rw [hout e, hab]
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ haS, h2 ▸ hbS⟩
      · exact Or.inr ⟨h1 ▸ hbS, h2 ▸ haS⟩
  have h5_mg : ∀ S : Finset V, Odd (GM.cut GM.edges S).card → 5 ≤ (GM.cut GM.edges S).card := by
    intro S hodd
    rw [hcut_eq S] at hodd ⊢
    exact h5_sg S hodd
  obtain ⟨H₁, H₂, H₃, hH1_ev, hH2_ev, hH3_ev, hcov_H, h5_bound⟩ :=
    MG.exists_shu_zhang_even_triple GM h5_mg
  have lift_veblen : ∀ A : Finset (Sym2 V), GM.IsEven A →
      ∃ M : Multiset (Cycle G),
        (∀ e ∈ A, ∃ c ∈ M, e ∈ c.edges) ∧ totalLength M = A.card := by
    intro A hA
    let J : SimpleGraph V := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
    have hJ_le : J ≤ G := by
      intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      exact SimpleGraph.mem_edgeFinset.mp (hA.1 hxy.1)
    have hJ_deg : ∀ x : V, J.degree x = GM.deg A x := by
      intro x
      rw [SimpleGraph.degree]
      unfold MG.deg
      refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
      · intro y hy
        have hadj : J.Adj x y := (SimpleGraph.mem_neighborFinset J x y).mp hy
        rw [SimpleGraph.fromEdgeSet_adj] at hadj
        refine Finset.mem_filter.mpr ⟨hadj.1, ?_⟩
        unfold MG.inc; simp only [GM]
        have hpair : s(s(x, y).out.1, s(x, y).out.2) = s(x, y) := hout s(x, y)
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · intro y₁ _ y₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      · intro e he
        obtain ⟨heA, hinc⟩ := Finset.mem_filter.mp he
        have hne : e.out.1 ≠ e.out.2 := GM.ne e (hA.1 heA)
        unfold MG.inc at hinc; simp only [GM] at hinc
        rcases hinc with hu | hv
        · refine ⟨e.out.2, (SimpleGraph.mem_neighborFinset J x e.out.2).mpr ?_, ?_⟩
          · rw [SimpleGraph.fromEdgeSet_adj]
            refine ⟨by rw [← hu, hout e]; exact heA, fun h => hne (hu.trans h)⟩
          · rw [← hu, hout e]
        · refine ⟨e.out.1, (SimpleGraph.mem_neighborFinset J x e.out.1).mpr ?_, ?_⟩
          · rw [SimpleGraph.fromEdgeSet_adj]
            refine ⟨by rw [← hv, Sym2.eq_swap, hout e]; exact heA, fun h => hne (h.symm.trans hv.symm)⟩
          · rw [← hv, Sym2.eq_swap, hout e]
    have hJ_even : ∀ x : V, Even (J.degree x) := fun x => by rw [hJ_deg x]; exact hA.2 x
    obtain ⟨M, hMcov, hMlen⟩ := veblen_decomp G J hJ_le hJ_even
    refine ⟨M, fun e he => hMcov e ?_, ?_⟩
    · rw [@SimpleGraph.mem_edgeFinset _ J e J.fintypeEdgeSet, SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨he, fun hdiag => G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hA.1 he)) hdiag⟩
    · rw [hMlen]
      apply congrArg Finset.card
      ext e
      rw [@SimpleGraph.mem_edgeFinset _ J e J.fintypeEdgeSet, SimpleGraph.edgeSet_fromEdgeSet]
      simp only [Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h => h.1, fun heA =>
        ⟨heA, fun hdiag => G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hA.1 heA)) hdiag⟩⟩
  obtain ⟨M₁, hM1_cov, hM1_len⟩ := lift_veblen H₁ hH1_ev
  obtain ⟨M₂, hM2_cov, hM2_len⟩ := lift_veblen H₂ hH2_ev
  obtain ⟨M₃, hM3_cov, hM3_len⟩ := lift_veblen H₃ hH3_ev
  refine ⟨M₁ + M₂ + M₃, ?_, ?_⟩
  · intro e he
    rcases hcov_H e he with h1 | h2 | h3
    · obtain ⟨c, hcM, hce⟩ := hM1_cov e h1
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hcM))), hce⟩
    · obtain ⟨c, hcM, hce⟩ := hM2_cov e h2
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hcM))), hce⟩
    · obtain ⟨c, hcM, hce⟩ := hM3_cov e h3
      exact ⟨c, Multiset.mem_add.mpr (Or.inr hcM), hce⟩
  · rw [totalLength_add, totalLength_add, hM1_len, hM2_len, hM3_len]
    exact h5_bound

end
end ShuZhang

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2.H1 :=
  ShuZhang.shu_zhang_theorem
