import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace H1Disconnected
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def Native (ss : List (Finset (Sym2 V))) : Prop :=
  (∀ s ∈ ss, s ⊆ G.edgeFinset ∧ ∀ v, Even (s.filter (v ∈ ·)).card) ∧
  (∀ e ∈ G.edgeFinset, ∃ s ∈ ss, e ∈ s)

end H1Disconnected

namespace H1Dispatch
open SimpleGraph Finset

structure FactorRing {V : Type*} (F : SimpleGraph V) where
  root : V
  walk : F.Walk root root
  cyclic : walk.IsCycle

abbrev FactorRing.len {V : Type*} {F : SimpleGraph V} (p : FactorRing F) := p.walk.length
abbrev FactorRing.verts {V : Type*} {F : SimpleGraph V} (p : FactorRing F) := p.walk.toSubgraph.verts

def NoTwoEven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
    (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

abbrev NativeCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ ss, H1Disconnected.Native G ss ∧ 5 * (ss.map Finset.card).sum ≤ 7 * G.edgeFinset.card

end H1Dispatch

namespace H1Prefix.CycleIndex

open SimpleGraph

def polygonSucc {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (by have h := i.isLt; omega)⟩

def cycleVertex {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) : Fin p.length ↪ V where
  toFun i := p.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    apply hc.getVert_injOn'
    · change i.val ≤ p.length - 1
      have hi := i.isLt
      omega
    · change j.val ≤ p.length - 1
      have hj := j.isLt
      omega
    · exact h

theorem cycleVertex_range {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) :
    Set.range (cycleVertex p hc) = p.toSubgraph.verts := by
  ext v
  rw [Walk.mem_verts_toSubgraph]
  constructor
  · rintro ⟨i, rfl⟩
    exact Walk.getVert_mem_support p _
  · intro hv
    obtain ⟨i, hi, hb⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases h : i < p.length
    · exact ⟨⟨i, h⟩, hi⟩
    · have hei : i = p.length := by omega
      have hn := hc.three_le_length
      refine ⟨⟨0, by omega⟩, ?_⟩
      change p.getVert 0 = v
      simpa [hei, Walk.getVert_length, Walk.getVert_zero] using hi

private theorem cycleVertex_succ {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i : Fin p.length) :
    cycleVertex p hc (polygonSucc i) = p.getVert (i.val + 1) := by
  change p.getVert ((i.val + 1) % p.length) = p.getVert (i.val + 1)
  by_cases h : i.val + 1 < p.length
  · rw [Nat.mod_eq_of_lt h]
  · have hi := i.isLt
    have he : i.val + 1 = p.length := by omega
    simp [he, Walk.getVert_length, Walk.getVert_zero]

theorem cycleVertex_adj {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (i j : Fin p.length) :
    p.toSubgraph.Adj (cycleVertex p hc i) (cycleVertex p hc j) ↔
      j = polygonSucc i ∨ i = polygonSucc j := by
  constructor
  · intro h
    obtain ⟨k, he, hk⟩ := p.toSubgraph_adj_iff.mp h
    let a : Fin p.length := ⟨k, hk⟩
    change s(cycleVertex p hc a, p.getVert (a.val + 1)) =
      s(cycleVertex p hc i, cycleVertex p hc j) at he
    rw [← cycleVertex_succ p hc a, Sym2.eq_iff] at he
    rcases he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inl (hb.symm.trans (congrArg polygonSucc ha))
    · have ha := (cycleVertex p hc).injective h1
      have hb := (cycleVertex p hc).injective h2
      exact Or.inr (hb.symm.trans (congrArg polygonSucc ha))
  · rintro (h | h)
    · rw [h, cycleVertex_succ p hc i]
      exact p.toSubgraph_adj_getVert i.isLt
    · rw [h, cycleVertex_succ p hc j]
      exact (p.toSubgraph_adj_getVert j.isLt).symm

theorem orderedPentagon {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hc : p.IsCycle) (hl : p.length = 5) :
    ∃ f : Fin 5 ↪ V, Set.range f = p.toSubgraph.verts ∧
      ∀ i j, p.toSubgraph.Adj (f i) (f j) ↔ j = i + 1 ∨ i = j + 1 := by
  let e : Fin 5 ≃ Fin p.length := finCongr hl.symm
  let f : Fin 5 ↪ V := e.toEmbedding.trans (cycleVertex p hc)
  refine ⟨f, ?_, ?_⟩
  · rw [← cycleVertex_range p hc]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, rfl⟩
  · intro i j
    have hs (a : Fin 5) : polygonSucc (e a) = e (a+1) := by
      apply Fin.ext
      change (a.val+1) % p.length = (a+1).val
      rw [hl]
      simp [Fin.val_add]
    change p.toSubgraph.Adj (cycleVertex p hc (e i)) (cycleVertex p hc (e j)) ↔ _
    rw [cycleVertex_adj, hs i, hs j, e.injective.eq_iff, e.injective.eq_iff]

end H1Prefix.CycleIndex

namespace H1Prefix.FourSevenSeven
open Finset SimpleGraph
noncomputable def supportCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ a b : V, e = s(a,b) ∧ a ∈ S ∧ b ∉ S

def noSmallCyclicCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Set V, (∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.toSubgraph.verts ⊆ S) →
    (∃ (v : V) (q : G.Walk v v), q.IsCycle ∧ q.toSubgraph.verts ⊆ Sᶜ) →
    4 ≤ (supportCut G S).card

end H1Prefix.FourSevenSeven


namespace H1Dispatch

def boundedParts : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | fuel+1, lo, budget => [] :: ((List.range (budget+1)).filter (fun k => decide (lo ≤ k))).flatMap
      (fun k => (boundedParts fuel k (budget-k)).map (k :: ·))

theorem boundedParts_complete (fuel lo b : Nat) (p : List Nat)
    (hf : p.length ≤ fuel) (hs : p.sum ≤ b) (hlo : ∀ k ∈ p, lo ≤ k)
    (hp : p.Pairwise (· ≤ ·)) : p ∈ boundedParts fuel lo b := by
  induction fuel generalizing lo b p with
  | zero =>
    have h : p = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h,boundedParts]
  | succ f ih =>
    cases p with
    | nil => simp [boundedParts]
    | cons k p =>
      have hk : lo ≤ k := hlo k (by simp)
      have hsum : k + p.sum ≤ b := hs
      have hf' : p.length ≤ f := by simpa using hf
      have hs' : p.sum ≤ b-k := by omega
      obtain ⟨hkl,hp'⟩ := List.pairwise_cons.mp hp
      have hi := ih k (b-k) p hf' hs' hkl hp'
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simpa using hk⟩,
        List.mem_map.mpr ⟨p,hi,rfl⟩⟩

def potentialH1Parts : List (List Nat) :=
  (boundedParts 4 4 18).filter (fun p =>
    decide (p.sum % 2 = 0 ∧ 2 ≤ (p.filter (fun k => k%2==1)).length))

def shapeTable : List (List Nat) :=
  [[4,4,5,5],[4,5,5],[4,5,7],[4,5,9],[4,7,7],
   [5,5],[5,5,6],[5,5,8],[5,6,7],[5,7],[5,9],[5,11],[5,13],
   [7,7],[7,9],[7,11],[9,9]]

theorem potentialH1Parts_eq : potentialH1Parts = shapeTable := by decide +kernel

theorem sum_at_least_of_each (l : List Nat) (k : Nat) (h : ∀ x ∈ l, k ≤ x) :
    k*l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hi := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,List.sum_cons]
    omega

theorem triangleFree_h1_shapes (p : List Nat) (hs : p.sum ≤ 18) (he : p.sum % 2 = 0)
    (hk : ∀ k ∈ p, 4 ≤ k) (hn : 2 ≤ (p.filter (fun k => k%2==1)).length)
    (hp : p.Pairwise (· ≤ ·)) : p ∈ shapeTable := by
  rw [← potentialH1Parts_eq]
  have hlen : p.length ≤ 4 := by have hh := sum_at_least_of_each p 4 hk; omega
  exact List.mem_filter.mpr ⟨boundedParts_complete 4 4 18 p hlen hs hk hp,by simp [he,hn]⟩

theorem dispatch_shape {P : List Nat → Prop} (p : List Nat) (hs : p.sum ≤ 18)
    (he : p.sum % 2 = 0) (hk : ∀ k ∈ p, 4 ≤ k)
    (hn : 2 ≤ (p.filter (fun k => k%2==1)).length)
    (hp : p.Pairwise (· ≤ ·)) (branches : ∀ s ∈ shapeTable, P s) : P p :=
  branches p (triangleFree_h1_shapes p hs he hk hn hp)

end H1Dispatch




namespace H1CoreFactorComponents
open SimpleGraph

/-- Ambient vertices really split as disjoint exhaustive component supports. -/
def componentsEquiv {V : Type*} (R : SimpleGraph V) :
    (Σ c : R.ConnectedComponent, c.supp) ≃ V where
  toFun C := C.2.1
  invFun v := ⟨R.connectedComponentMk v,⟨v,(ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  left_inv := by
    rintro ⟨c,v,hv⟩
    have he := (c.mem_supp_iff v).mp hv
    subst c
    rfl
  right_inv _ := rfl

theorem component_card_sum {V : Type*} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj] [Fintype R.ConnectedComponent] :
    (∑ c : R.ConnectedComponent, Nat.card c.supp) = Fintype.card V := by
  classical
  letI (c : R.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (componentsEquiv R)

end H1CoreFactorComponents

namespace H1Dispatch
open SimpleGraph Finset

theorem core_cubic_order_at_h1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hs : G.edgeFinset.card < 30) :
    Fintype.card V ≤ 18 ∧ Fintype.card V % 2 = 0 := by
  have hf : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hc,Nat.mul_comm]
  omega

theorem core_triangle_free_factor_ring_min {V : Type*} (G F : SimpleGraph V)
    (hFG : F ≤ G) (hf : G.CliqueFree 3) {u : V}
    (p : F.Walk u u) (hp : p.IsCycle) : 4 ≤ p.length := by
  have h3 := hp.three_le_length
  by_contra! h
  have hlen : p.length = 3 := by omega
  obtain ⟨s,hs⟩ := (is3Clique_iff_exists_cycle_length_three (G := F)).mpr ⟨u,p,hp,hlen⟩
  exact hf s (hs.mono hFG)

theorem core_odd_rings_count_mod_two (p : List Nat) :
    (p.filter (fun k => k%2==1)).length % 2 = p.sum % 2 := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    simp only [List.filter_cons,List.sum_cons]
    by_cases h : n%2=1
    · simp only [h,beq_self_eq_true,if_true,List.length_cons]
      omega
    · have h0 : n%2=0 := by omega
      simp [h0]
      omega

theorem core_min_two_odd_rings (p : List Nat) (he : p.sum%2=0)
    (ho : ∃ n ∈ p, n%2=1) : 2 ≤ (p.filter (fun k => k%2==1)).length := by
  obtain ⟨n,hn,hmod⟩ := ho
  have hmem : n ∈ p.filter (fun k => k%2==1) := List.mem_filter.mpr ⟨hn,by simp [hmod]⟩
  have hne : p.filter (fun k => k%2==1) ≠ [] := by intro h; simp [h] at hmem
  have hlen := List.length_pos_iff.mpr hne
  have hpar := core_odd_rings_count_mod_two p
  omega

theorem core_cubic_factor_to_mate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (J : Finset (Sym2 V)) (hJ : J ⊆ G.edgeFinset) (h2 : ∀ v, (J.filter (v∈·)).card = 2) :
    ∃ (F : SimpleGraph V) (mate : V → V), F ≤ G ∧
      (∀ a, (F.neighborSet a).ncard = 2) ∧ Function.Involutive mate ∧
      (∀ a, mate a ≠ a) ∧ (∀ a, ¬ F.Adj a (mate a)) ∧
      ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b := by
  classical
  let F := fromEdgeSet (J : Set (Sym2 V))
  let K := fromEdgeSet ((G.edgeFinset \ J : Finset (Sym2 V)) : Set (Sym2 V))
  have sf (a b : V) : F.Adj a b ↔ s(a,b) ∈ J := by
    rw [fromEdgeSet_adj]
    exact ⟨And.left,fun h => ⟨h,(mem_edgeFinset.mp (hJ h)).ne⟩⟩
  have sk (a b : V) : K.Adj a b ↔ G.Adj a b ∧ ¬ F.Adj a b := by
    rw [fromEdgeSet_adj]
    simp only [Finset.mem_coe,Finset.mem_sdiff,mem_edgeFinset,sf]
    exact ⟨And.left,fun h => ⟨h,h.1.ne⟩⟩
  have hFL : F ≤ G := fun a b hab => mem_edgeFinset.mp (hJ ((sf a b).mp hab))
  have hF : F.edgeFinset = J := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b => exact mem_edgeFinset.trans (sf a b)
  have hK : K.edgeFinset = G.edgeFinset \ J := by
    ext e
    induction e using Sym2.inductionOn with
    | hf a b => simp [sk,sf]
  have hFdeg (v : V) : F.degree v = 2 := by
    rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,hF]
    exact h2 v
  have hKdeg (v : V) : K.degree v = 1 := by
    have hfilt : ((G.edgeFinset \ J).filter (v∈·)) =
        G.edgeFinset.filter (v∈·) \ J.filter (v∈·) := by ext e; simp [Finset.mem_sdiff]; tauto
    rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,hK,hfilt]
    have hsub : J.filter (v∈·) ⊆ G.edgeFinset.filter (v∈·) := filter_subset_filter _ hJ
    rw [card_sdiff_of_subset hsub,h2 v,← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,hc v]
  have huniq (a : V) : ∃ b, K.Adj a b ∧ ∀ c, K.Adj a c → c = b := by
    have hh : (K.neighborFinset a).card = 1 := by rw [card_neighborFinset_eq_degree,hKdeg]
    obtain ⟨b,hb⟩ := card_eq_one.mp hh
    exact ⟨b,by rw [← mem_neighborFinset,hb]; simp,
      fun c hc => by simpa [hb] using ((mem_neighborFinset K a c).mpr hc : c ∈ K.neighborFinset a)⟩
  choose mate hm hu using huniq
  have hfN (v : V) : (F.neighborSet v).ncard = 2 := by
    rw [← F.coe_neighborFinset v,Set.ncard_coe_finset,card_neighborFinset_eq_degree,hFdeg v]
  refine ⟨F,mate,hFL,hfN,fun v => (hu _ _ (hm v).symm).symm,
    fun a => (hm a).ne.symm,fun a => ((sk a _).mp (hm a)).2,?_⟩
  intro a b
  constructor
  · intro h
    by_cases hr : F.Adj a b
    · exact Or.inl hr
    · exact Or.inr (hu _ _ ((sk a b).mpr ⟨h,hr⟩)).symm
  · rintro (h | h)
    · exact hFL h
    · exact ((sk a b).mp (h ▸ hm a)).1

end H1Dispatch

namespace H1Dispatch
open SimpleGraph Finset

theorem core_component_ring {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (hF : ∀ a, (F.neighborSet a).ncard = 2) (c : F.ConnectedComponent) :
    ∃ r : FactorRing F, r.verts = c.supp ∧ r.len = Nat.card c.supp := by
  classical
  letI : Fintype c.supp := Fintype.ofFinite _
  obtain ⟨v,hv⟩ := c.nonempty_supp
  have hcyc : F.IsCycles := fun _ _ => hF _
  have hn : (F.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hF]; decide)
  obtain ⟨p,hp,hs⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
  have hsame : p.support.tail.toFinset = c.supp.toFinset := by
    ext a
    rw [List.mem_toFinset,Set.mem_toFinset,← hs,Walk.mem_verts_toSubgraph,← p.cons_tail_support]
    constructor
    · exact List.mem_cons_of_mem _
    · intro ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact p.end_mem_tail_support hp.not_nil
      · exact ha
  have hcard := congrArg Finset.card hsame
  rw [List.toFinset_card_of_nodup hp.support_nodup,Set.toFinset_card,List.length_tail,p.length_support,
    Nat.add_sub_cancel,← Nat.card_eq_fintype_card] at hcard
  exact ⟨⟨v,p,hp⟩,hs,hcard⟩

theorem core_sorted_factor_rings {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hF : ∀ a, (F.neighborSet a).ncard = 2) :
    ∃ rs : List (FactorRing F),
      rs.Pairwise (fun a b => Disjoint a.verts b.verts) ∧
      (∀ v, ∃ p ∈ rs, v ∈ p.verts) ∧
      (rs.map FactorRing.len).Pairwise (· ≤ ·) ∧
      (rs.map FactorRing.len).sum = Fintype.card V := by
  classical
  letI : Fintype F.ConnectedComponent := Fintype.ofFinite _
  letI : DecidableRel F.Adj := Classical.decRel _
  choose r hs hn using core_component_ring F hF
  let cs : List F.ConnectedComponent := univ.toList
  let le : F.ConnectedComponent → F.ConnectedComponent → Bool :=
    fun a b => decide ((r a).len ≤ (r b).len)
  let ord := cs.mergeSort le
  have hperm : ord.Perm cs := List.mergeSort_perm _ _
  have hd : ord.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsort : ord.Pairwise (fun a b => (r a).len ≤ (r b).len) := by
    have ht : ∀ a b c, le a b → le b c → le a c := by
      intro a b c h1 h2
      simp only [le,decide_eq_true_eq] at h1 h2 ⊢
      exact h1.trans h2
    have hh : ∀ a b, le a b || le b a := by
      intro a b
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      omega
    simpa [ord,le] using List.pairwise_mergeSort ht hh cs
  refine ⟨ord.map r,?_,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact hd.imp (fun {a b} hab => by
      rw [hs,hs]
      exact F.pairwise_disjoint_supp_connectedComponent hab)
  · intro v
    let c := F.connectedComponentMk v
    have hm : c ∈ ord := hperm.mem_iff.mpr (by simp [cs])
    exact ⟨r c,List.mem_map.mpr ⟨c,hm,rfl⟩,(hs c).symm ▸ (c.mem_supp_iff v).mpr rfl⟩
  · rw [List.map_map]
    exact List.pairwise_map.mpr hsort
  · rw [List.map_map]
    have hm := (hperm.map (FactorRing.len ∘ r)).sum_eq
    rw [hm]
    simpa [cs,Function.comp_def,Finset.sum_map_toList,hn] using (H1CoreFactorComponents.component_card_sum F)

end H1Dispatch


namespace H1Dispatch
open SimpleGraph Finset

/-- The output's case list is literally the list of actual walks, not a
    separately selected graph model, and all graph-facing common inputs are supplied. -/
theorem core_actual_factor_dispatch_data {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hs : G.edgeFinset.card < 30) (htri : G.CliqueFree 3)
    (J : Finset (Sym2 V)) (hJ : J ⊆ G.edgeFinset)
    (h2 : ∀ v, (J.filter (v∈·)).card = 2) :
    ∃ (F : SimpleGraph V) (mate : V → V) (rs : List (FactorRing F)),
      F ≤ G ∧
      (∀ a, (F.neighborSet a).ncard = 2) ∧ Function.Involutive mate ∧
      (∀ a, mate a ≠ a) ∧ (∀ a, ¬ F.Adj a (mate a)) ∧
      (∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b) ∧
      rs.Pairwise (fun a b => Disjoint a.verts b.verts) ∧
      (∀ v, ∃ p ∈ rs, v ∈ p.verts) ∧
      ((∀ p ∈ rs, p.len%2=0) ∨ (rs.map FactorRing.len) ∈ shapeTable) := by
  obtain ⟨F,mate,hFG,hF,hmi,hmn,hsep,hmate⟩ := core_cubic_factor_to_mate G hc J hJ h2
  obtain ⟨rs,hdis,hcov,hsort,hsum⟩ := core_sorted_factor_rings F hF
  obtain ⟨hV,heV⟩ := core_cubic_order_at_h1 G hc hs
  refine ⟨F,mate,rs,hFG,hF,hmi,hmn,hsep,hmate,hdis,hcov,?_⟩
  by_cases he : ∀ p ∈ rs, p.len%2=0
  · exact Or.inl he
  · right
    push_neg at he
    obtain ⟨q,hq,hodd⟩ := he
    have ho : ∃ n ∈ rs.map FactorRing.len, n%2=1 :=
      ⟨q.len,List.mem_map.mpr ⟨q,hq,rfl⟩,by omega⟩
    have hev : (rs.map FactorRing.len).sum%2=0 := hsum ▸ heV
    refine triangleFree_h1_shapes _ (hsum ▸ hV) hev ?_ (core_min_two_odd_rings _ hev ho) hsort
    intro n hn
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
    exact core_triangle_free_factor_ring_min G F hFG htri p.walk p.cyclic

end H1Dispatch

namespace H1Dispatch
open SimpleGraph Finset

def core_TwoActualRows {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
    S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v∈·)).card) ∧
    (∀ v, Even (T.filter (v∈·)).card)


end H1Dispatch



namespace H1Dispatch
open SimpleGraph Finset H1Prefix.CycleIndex

private def alternatingPair {n : Nat} (hn : n%2=0) (i : Fin n) : Fin n :=
  ⟨if i.val%2=0 then i.val+1 else i.val-1, by
    have hi := i.isLt
    split <;> omega⟩

private theorem alternatingPair_involutive {n : Nat} (hn : n%2=0) :
    Function.Involutive (alternatingPair hn) := by
  intro i
  apply Fin.ext
  change (if ((alternatingPair hn i).val)%2=0 then (alternatingPair hn i).val+1
    else (alternatingPair hn i).val-1)=i.val
  by_cases he : i.val%2=0
  · have hodd : (i.val+1)%2≠0 := by omega
    simp [alternatingPair,he,hodd]
  · have heven : (i.val-1)%2=0 := by omega
    simp only [alternatingPair,he,if_false,heven,if_true]
    omega

private theorem alternatingPair_neighbor {n : Nat} (hn : n%2=0) (i : Fin n) :
    alternatingPair hn i = polygonSucc i ∨ i = polygonSucc (alternatingPair hn i) := by
  by_cases he : i.val%2=0
  · left
    apply Fin.ext
    have hh : i.val+1<n := by have hi := i.isLt; omega
    simp [alternatingPair,polygonSucc,he,Nat.mod_eq_of_lt hh]
  · right
    apply Fin.ext
    have h : i.val-1+1=i.val := by omega
    simp [alternatingPair,polygonSucc,he,h,Nat.mod_eq_of_lt i.isLt]

theorem core_actual_all_even_factor_two_rows {V : Type} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] (m : V → V)
    (hmi : Function.Involutive m) (hmn : ∀ v, m v≠v)
    (hsep : ∀ v, ¬ F.Adj v (m v)) (hAdj : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ m a=b)
    (rs : List (FactorRing F)) (hdis : rs.Pairwise (fun a b => Disjoint a.verts b.verts))
    (hcov : ∀ v, ∃ r∈rs, v∈r.verts) (hF : ∀ v, (F.neighborSet v).ncard=2)
    (hEven : ∀ r∈rs, 4≤r.len ∧ r.len%2=0) : core_TwoActualRows G := by
  classical
  letI : DecidableRel F.Adj := Classical.decRel _
  have hFG : F ≤ G := fun a b h => (hAdj a b).mpr (Or.inl h)
  have df (v : V) : F.degree v=2 := by
    rw [← card_neighborFinset_eq_degree]
    change (F.neighborSet v).toFinset.card=2
    rw [← Set.ncard_eq_toFinset_card',hF]
  have dg (v : V) : G.degree v=3 := by
    have hg : G.neighborFinset v = insert (m v) (F.neighborFinset v) := by
      ext a
      rw [mem_neighborFinset,mem_insert,mem_neighborFinset,hAdj]
      tauto
    have hd : m v∉F.neighborFinset v := fun h => hsep v ((mem_neighborFinset _ _ _).mp h)
    rw [← card_neighborFinset_eq_degree,hg,card_insert_of_notMem hd,card_neighborFinset_eq_degree,df]
  have sameRing (a b : FactorRing F) (ha : a∈rs) (hb : b∈rs) {v : V}
      (hva : v∈a.verts) (hvb : v∈b.verts) : a=b := by
    clear hcov hEven
    induction rs with
    | nil => simp at ha
    | cons r rs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp hdis
      rcases List.mem_cons.mp ha with rfl|haTail
      · rcases List.mem_cons.mp hb with rfl|hbTail
        · rfl
        · exact False.elim ((Set.disjoint_left.mp (head _ hbTail)) hva hvb)
      · rcases List.mem_cons.mp hb with rfl|hbTail
        · exact False.elim ((Set.disjoint_left.mp (head _ haTail)) hvb hva)
        · exact ih tail haTail hbTail
  let atVertex (r : FactorRing F) := cycleVertex r.walk r.cyclic
  have rmem (r : FactorRing F) (i : Fin r.len) : atVertex r i∈r.verts := by
    change atVertex r i ∈ r.walk.toSubgraph.verts
    rw [← cycleVertex_range r.walk r.cyclic]
    exact ⟨i,rfl⟩
  let rel (a b : V) := ∃ r, ∃ hr : r∈rs, ∃ i : Fin r.len,
    atVertex r i=a ∧ atVertex r (alternatingPair (hEven r hr).2 i)=b
  let M : F.Subgraph :=
    { verts := Set.univ
      Adj := rel
      adj_sub := by
        intro a b h
        obtain ⟨r,hr,i,rfl,rfl⟩ := h
        exact ((cycleVertex_adj r.walk r.cyclic i _).mpr
          (alternatingPair_neighbor (hEven r hr).2 i)).adj_sub
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        intro a b h
        obtain ⟨r,hr,i,rfl,rfl⟩ := h
        exact ⟨r,hr,alternatingPair (hEven r hr).2 i,rfl,
          congrArg (atVertex r) (alternatingPair_involutive (hEven r hr).2 i)⟩⟩ }
  have hM : M.IsPerfectMatching := by
    apply Subgraph.isPerfectMatching_iff.mpr
    intro a
    obtain ⟨r,hr,ha⟩ := hcov a
    change a∈r.walk.toSubgraph.verts at ha
    rw [← cycleVertex_range r.walk r.cyclic] at ha
    obtain ⟨i,rfl⟩ := ha
    refine ⟨atVertex r (alternatingPair (hEven r hr).2 i),⟨r,hr,i,rfl,rfl⟩,?_⟩
    intro b hb
    obtain ⟨r',hr',j,hj,hbj⟩ := hb
    have eqr : r' = r := sameRing r' r hr' hr (hj ▸ rmem r' j) (rmem r i)
    subst r'
    have e := (atVertex r).injective hj
    subst j
    exact hbj.symm
  let K := M.spanningCoe
  let A := K.edgeFinset
  let S := F.edgeFinset
  let D := S \ A
  let T := G.edgeFinset \ D
  have hA : A⊆S := edgeFinset_mono M.spanningCoe_le
  have hS : S⊆G.edgeFinset := edgeFinset_mono hFG
  have hD : D⊆G.edgeFinset := sdiff_subset.trans hS
  have ds (X Y : Finset (Sym2 V)) (v : V) :
      (X\Y).filter (v∈·) = X.filter (v∈·) \ Y.filter (v∈·) := by
    ext e
    simp only [mem_filter,mem_sdiff]
    tauto
  have cs (v : V) : (S.filter (v∈·)).card=2 := by
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,df]
  have ca (v : V) : (A.filter (v∈·)).card=1 := by
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]
    exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ((Subgraph.isPerfectMatching_iff.mp hM) v)
  have cd (v : V) : (D.filter (v∈·)).card=1 := by
    change ((S\A).filter (v∈·)).card=1
    rw [ds,card_sdiff_of_subset (filter_subset_filter _ hA),cs,ca]
  have ct (v : V) : (T.filter (v∈·)).card=2 := by
    change ((G.edgeFinset\D).filter (v∈·)).card=2
    rw [ds,card_sdiff_of_subset (filter_subset_filter _ hD),
      ← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,dg,cd]
  refine ⟨S,T,hS,sdiff_subset,?_,fun v => ⟨1,cs v⟩,fun v => ⟨1,ct v⟩⟩
  ext e
  simp only [T,D,mem_union,mem_sdiff]
  constructor
  · exact fun h => h.elim (fun hx => hS hx) And.left
  · intro he
    by_cases h : e∈S
    · exact Or.inl h
    · exact Or.inr ⟨he,fun h' => h h'.1⟩

end H1Dispatch


namespace H1Dispatch
open SimpleGraph Finset

theorem actual_factor_dispatch_no_two_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hs : G.edgeFinset.card < 30) (htri : G.CliqueFree 3) (hN : NoTwoEven G)
    (J : Finset (Sym2 V)) (hJ : J ⊆ G.edgeFinset)
    (h2 : ∀ v, (J.filter (v∈·)).card = 2) :
    ∃ (F : SimpleGraph V) (mate : V → V) (rs : List (FactorRing F)),
      F ≤ G ∧
      (∀ a, (F.neighborSet a).ncard = 2) ∧ Function.Involutive mate ∧
      (∀ a, mate a ≠ a) ∧ (∀ a, ¬ F.Adj a (mate a)) ∧
      (∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b) ∧
      rs.Pairwise (fun a b => Disjoint a.verts b.verts) ∧
      (∀ v, ∃ p ∈ rs, v ∈ p.verts) ∧
      (rs.map FactorRing.len) ∈ shapeTable := by
  obtain ⟨F,m,rs,hFG,hF,hm,hn,hmsep,hmG,hd,hu,hshape⟩ :=
    core_actual_factor_dispatch_data G hc hs htri J hJ h2
  have hl (p : FactorRing F) (_ : p ∈ rs) : 4 ≤ p.len :=
    core_triangle_free_factor_ring_min G F hFG htri p.walk p.cyclic
  have hNotEven : ¬ (∀ p ∈ rs, p.len%2=0) := by
    intro he
    exact hN (core_actual_all_even_factor_two_rows G F m hm hn hmsep hmG rs hd hu hF
      (fun r hr => ⟨hl r hr, he r hr⟩))
  exact ⟨F,m,rs,hFG,hF,hm,hn,hmsep,hmG,hd,hu,hshape.resolve_left hNotEven⟩

end H1Dispatch


namespace H1Dispatch
open SimpleGraph Finset

theorem core_instantiate_small_factor {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hc : ∀ v, G.degree v = 3)
    (h2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ e ∈ H.edgeSet, ¬ H.IsBridge e) → (∀ v, H.degree v = 3) →
      ∀ p q, H.Adj p q →
      ∃ J : Finset (Sym2 W), J ⊆ H.edgeFinset ∧ s(p,q) ∈ J ∧ (∀ v, (J.filter (v ∈ ·)).card = 2)) :
    ∃ J : Finset (Sym2 V), J ⊆ G.edgeFinset ∧ (∀ v, (J.filter (v ∈ ·)).card = 2) := by
  classical
  let p : V := Classical.choice ‹Nonempty V›
  have hpos : 0 < (G.neighborFinset p).card := by rw [card_neighborFinset_eq_degree,hc]; decide
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hpos
  obtain ⟨J,hJ,_,hJ2⟩ := h2 V G hb hc p q ((G.mem_neighborFinset p q).mp hq)
  exact ⟨J,hJ,hJ2⟩

end H1Dispatch



open Finset SimpleGraph



open Finset SimpleGraph

namespace H1ShapeProofBank.H2

private lemma walk_cross {V : Type} {G : SimpleGraph V} (S : Set V)
    {a b : V} (P : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, s(x, y) ∈ P.edges := by
  revert ha
  induction P with
  | nil => intro h; exact (hb h).elim
  | cons h P ih =>
    rename_i u v w
    intro hu
    by_cases hv : v ∈ S
    · obtain ⟨x,hx,y,hy,he⟩ := ih hb hv
      exact ⟨x,hx,y,hy,by simp [SimpleGraph.Walk.edges_cons, he]⟩
    · exact ⟨u,hu,v,hv,by simp [SimpleGraph.Walk.edges_cons]⟩

private lemma opposite_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (h3 : ∀ v, G.degree v = 3) :
    ((S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)).card +
      2 * (G.induce (S : Set V)).edgeFinset.card = 3 * S.card := by
  classical
  let U := (S ×ˢ univ).filter (fun p => G.Adj p.1 p.2)
  let I := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  let B := (S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)
  have upart : B ∪ I = U := by
    ext p
    simp only [B,I,U,mem_union,mem_filter,mem_product,mem_sdiff,mem_univ,true_and]
    tauto
  have hdis : Disjoint B I := by
    rw [Finset.disjoint_left]
    intro p
    simp only [B,I,mem_filter,mem_product,mem_sdiff,mem_univ,true_and]
    tauto
  have ucard : U.card = 3 * S.card := by
    rw [show U = (S ×ˢ univ).filter (fun p => G.Adj p.1 p.2) by rfl, card_filter, sum_product]
    calc
      _ = ∑ x ∈ S, (G.neighborFinset x).card := by
        apply sum_congr rfl
        intro x _
        rw [← card_filter]
        congr 1
        ext y
        simp [SimpleGraph.mem_neighborFinset]
      _ = 3 * S.card := by simp [card_neighborFinset_eq_degree,h3,mul_comm]
  let J : Finset (↥(S : Set V) × ↥(S : Set V)) :=
    univ.filter (fun p => (G.induce (S : Set V)).Adj p.1 p.2)
  have icard : J.card = I.card := by
    apply Finset.card_bij (fun p _ => (p.1.val,p.2.val))
    · intro p hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.prop,p.2.prop⟩, (mem_filter.mp hp).2⟩
    · intro x hx y hy he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    · intro p hp
      obtain ⟨hh,ha⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp hh
      exact ⟨(⟨p.1,h1⟩,⟨p.2,h2⟩), mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hI : I.card = 2 * (G.induce (S : Set V)).edgeFinset.card :=
    icard.symm.trans ((G.induce (S : Set V)).two_mul_card_edgeFinset).symm
  change B.card + 2 * (G.induce (S : Set V)).edgeFinset.card = 3 * S.card
  rw [← hI, ← card_union_of_disjoint hdis, upart, ucard]

private lemma odd_boundary_three {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (S : Finset V) (ho : Odd S.card) :
    3 ≤ ((S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  let B := (S ×ˢ (univ \ S)).filter (fun p => G.Adj p.1 p.2)
  have hB (p : V × V) : p ∈ B ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := by
    simp [B,and_assoc]
  have hnot : B.card ≠ 1 := by
    intro hh
    obtain ⟨⟨a,b⟩,hab⟩ := card_eq_one.mp hh
    have ha := (hB (a,b)).mp (by rw [hab]; exact mem_singleton_self _)
    have hbridge : G.IsBridge s(a,b) := by
      rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
      intro P
      obtain ⟨x,hx,y,hy,he⟩ := walk_cross (S : Set V) P ha.1 ha.2.1
      have hxy : G.Adj x y := G.mem_edgeSet.mp (P.edges_subset_edgeSet he)
      have hmem : (x,y) ∈ B := (hB _).mpr ⟨hx,hy,hxy⟩
      have heq : (x,y) = (a,b) := mem_singleton.mp (hab ▸ hmem)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact he
    exact hb _ (G.mem_edgeSet.mpr ha.2.2) hbridge
  have hsum := opposite_card G S h3
  change B.card + 2 * _ = 3 * S.card at hsum
  change 3 ≤ B.card
  obtain ⟨k,hk⟩ := ho
  omega

private theorem pm_avoids {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (p q : V) :
    ∃ M : (G.deleteEdges {s(p,q)}).Subgraph, M.IsPerfectMatching := by
  classical
  let H := G.deleteEdges {s(p,q)}
  change ∃ M : H.Subgraph, M.IsPerfectMatching
  rw [SimpleGraph.tutte]
  intro U hv
  let K := (⊤ : H.Subgraph).deleteVerts U
  let O := K.coe.oddComponents
  let C (c : O) : Set V := Subtype.val '' c.val.supp
  let B (c : O) : Finset (V × V) :=
    ((C c).toFinset ×ˢ (univ \ (C c).toFinset)).filter (fun p => G.Adj p.1 p.2)
  have hB (c : O) (a : V × V) : a ∈ B c ↔
      a.1 ∈ C c ∧ a.2 ∉ C c ∧ G.Adj a.1 a.2 := by
    simp [B,and_assoc]
  have cnot {c : O} {x : V} (hx : x ∈ C c) : x ∉ U := by
    obtain ⟨v,-,rfl⟩ := hx
    exact ((Set.mem_sdiff _).mp v.prop).2
  have cadj {c : O} {x y : V} (hx : x ∈ C c) (hy : y ∉ U)
      (hxy : H.Adj x y) : y ∈ C c := by
    obtain ⟨v,hv,rfl⟩ := hx
    have hyK : y ∈ K.verts := by simp [K,hy]
    let w : K.verts := ⟨y,hyK⟩
    have hh : K.coe.Adj v w := by
      change ((⊤ : H.Subgraph).deleteVerts U).Adj v.val y
      rw [Subgraph.deleteVerts_adj]
      exact ⟨by simp,cnot (c := c) ⟨v,hv,rfl⟩,by simp,hy,hxy⟩
    exact ⟨w,(ConnectedComponent.mem_supp_congr_adj c.val hh).mp hv,rfl⟩
  have lower (c : O) : 3 ≤ (B c).card := by
    apply odd_boundary_three G h3 hb
    rw [← Set.ncard_eq_toFinset_card',Set.ncard_image_of_injective _ Subtype.val_injective]
    exact c.prop
  have pairwise : Set.PairwiseDisjoint (↑(univ : Finset O)) B := by
    intro c _ d _ hcd
    change Disjoint (B c) (B d)
    rw [Finset.disjoint_left]
    intro a hc hd
    obtain ⟨v,hv,hve⟩ := ((hB c a).mp hc).1
    obtain ⟨w,hw,hwe⟩ := ((hB d a).mp hd).1
    have h : v = w := Subtype.ext (hve.trans hwe.symm)
    exact hcd (Subtype.ext (ConnectedComponent.eq_of_common_vertex hv (h ▸ hw)))
  let D : Finset (V × V) := U.toFinset.biUnion
    (fun y => (G.neighborFinset y).image (fun x => (x,y)))
  have hsub : (univ : Finset O).biUnion B ⊆ D ∪ {(p,q),(q,p)} := by
    intro a ha
    obtain ⟨c,-,hc⟩ := mem_biUnion.mp ha
    obtain ⟨hx,hy,he⟩ := (hB c a).mp hc
    by_cases hU : a.2 ∈ U
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a.2,Set.mem_toFinset.mpr hU,
        mem_image.mpr ⟨a.1,(G.mem_neighborFinset _ _).mpr he.symm,Prod.eta a⟩⟩)
    · have heq : s(a.1,a.2) = s(p,q) := by
        by_contra hn
        apply hy (cadj hx hU ?_)
        rw [show H = G.deleteEdges {s(p,q)} by rfl, SimpleGraph.deleteEdges_adj]
        exact ⟨he, fun hf => hn (Set.mem_singleton_iff.mp hf)⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact mem_union_right _ (by rcases a with ⟨x,y⟩; simp_all)
      · exact mem_union_right _ (by rcases a with ⟨x,y⟩; simp_all)
  have hd : D.card ≤ 3 * U.ncard := by
    calc
      _ ≤ ∑ y ∈ U.toFinset, ((G.neighborFinset y).image (fun x => (x,y))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ y ∈ U.toFinset, (G.neighborFinset y).card :=
        sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by
        rw [sum_congr rfl (fun y _ => (card_neighborFinset_eq_degree G y).trans (h3 y))]
        rw [sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
  have hpairs : ({(p,q),(q,p)} : Finset (V × V)).card ≤ 2 := by
    calc
      _ ≤ ({(q,p)} : Finset (V × V)).card + 1 := card_insert_le _ _
      _ = 2 := by simp
  have hl : 3 * Fintype.card O ≤ ((univ : Finset O).biUnion B).card := by
    rw [card_biUnion pairwise]
    simpa [mul_comm] using (sum_le_sum (s := (univ : Finset O)) (fun c _ => lower c))
  have hu : ((univ : Finset O).biUnion B).card ≤ 3 * U.ncard + 2 :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hd hpairs))
  have ho : Fintype.card O = K.coe.oddComponents.ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  change U.ncard < K.coe.oddComponents.ncard at hv
  omega

/-- Deleting the prescribed edge leaves a perfect matching, whose complement is a 2-factor. -/
theorem main : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V _ _ G _ hb h3 p q hpq
  classical
  obtain ⟨M,hM⟩ := pm_avoids G h3 hb p q
  let N := M.spanningCoe
  have hNG : N ≤ G := fun _ _ h => (M.adj_sub h).1
  have hnot : s(p,q) ∉ N.edgeFinset := by
    intro he
    have h : (G.deleteEdges {s(p,q)}).Adj p q := M.adj_sub (mem_edgeFinset.mp he)
    exact ((SimpleGraph.deleteEdges_adj).mp h).2 (Set.mem_singleton _)
  refine ⟨G.edgeFinset \ N.edgeFinset,sdiff_subset,mem_sdiff.mpr ⟨mem_edgeFinset.mpr hpq,hnot⟩,?_⟩
  intro v
  have hNdeg : N.degree v = 1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    exact (Subgraph.isPerfectMatching_iff.mp hM) v
  have hFilt : ((G.edgeFinset \ N.edgeFinset).filter (v ∈ ·)) =
      G.edgeFinset.filter (v ∈ ·) \ N.edgeFinset.filter (v ∈ ·) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hSub : N.edgeFinset.filter (v ∈ ·) ⊆ G.edgeFinset.filter (v ∈ ·) := by
    intro e he
    exact mem_filter.mpr ⟨edgeFinset_mono hNG (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  rw [hFilt, Finset.card_sdiff_of_subset hSub, ← incidenceFinset_eq_filter,
    ← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree,
    card_incidenceFinset_eq_degree, h3, hNdeg]

end H1ShapeProofBank.H2




open Finset SimpleGraph

-- Credit: @sovrana
theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro V _ _ G _ hb hc he hNe hTri hN
  letI : Nonempty V := hNe
  obtain ⟨J,hJ,hJ2⟩ := H1Dispatch.core_instantiate_small_factor G hb hc H1ShapeProofBank.H2.main
  obtain ⟨F,m,rs,hFG,hF,hm,hn,hSep,hAdj,hd,hu,hShape⟩ :=
    H1Dispatch.actual_factor_dispatch_no_two_even G hc he hTri hN J hJ hJ2
  let pack (p : H1Dispatch.FactorRing F) : Σ a : V,F.Walk a a := ⟨p.root,p.walk⟩
  refine ⟨F,m,rs.map pack,?_,?_,?_,hF,hm,hn,hSep,hAdj,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact q.cyclic
  · exact List.pairwise_map.mpr hd
  · intro v
    obtain ⟨q,hq,hv⟩ := hu v
    exact ⟨pack q,List.mem_map.mpr ⟨q,hq,rfl⟩,hv⟩
  · change ((rs.map pack).map fun p=>p.2.length) ∈ [[5,5],[5,7],[5,9],[5,11],[5,13],[7,7],[7,9],[7,11],[9,9],[4,4,5,5],[4,5,5],[4,5,7],[4,5,9],[4,7,7],[5,5,6],[5,5,8],[5,6,7]]
    rw [List.map_map]
    change rs.map H1Dispatch.FactorRing.len ∈ _
    simp only [H1Dispatch.shapeTable,List.mem_cons,List.not_mem_nil,or_false] at hShape
    rcases hShape with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel

