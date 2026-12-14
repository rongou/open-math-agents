import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
/-!
# Connected triangle-free cubic graphs of order 6, 8 or 10

The bridge obstruction is handled by two disjoint cubic neighbourhoods per shore.
A perfect matching gives a 2-factor. Even rings yield a Tait colouring; otherwise
there are two pentagons. The latter are normalized to 24 spoke permutations,
with explicit kernel-checked colourings or Petersen reindexings.

The small-factor geometry, normalization, and table rows are adapted from the
Sovrana H1 certificate bank. The matching lemma inlines the accepted Sovrana
proof of the earlier every-edge-in-a-2-factor step, using Mathlib Tutte.
-/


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


namespace H1FiveFiveStandalone

namespace H1Prefix
namespace FiveFive

abbrev Edge := Nat × Nat

def rings : List Edge :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),
   (5,6),(6,7),(7,8),(8,9),(9,5)]

def graph (p : List Nat) : List Edge :=
  rings ++ (List.range 5).zip (p.map (· + 5))

def refGraph := graph [0,2,4,1,3]

inductive Cert where
  | tait : List Nat → Cert
  | petersen : List Nat → Cert

def query : List Nat → Option Cert
  | [0,1,2,3,4] => some (.tait [1,2,1,2,4,1,2,1,2,4,2,4,4,4,1])
  | [0,1,2,4,3] => some (.tait [1,2,1,4,2,2,1,2,4,1,4,4,4,2,1])
  | [0,1,3,2,4] => some (.tait [1,2,1,2,4,1,2,1,2,4,2,4,4,4,1])
  | [0,1,3,4,2] => some (.tait [1,2,4,1,2,2,1,2,4,1,4,4,1,2,4])
  | [0,1,4,2,3] => some (.tait [1,2,1,4,2,2,1,4,2,1,4,4,4,2,1])
  | [0,1,4,3,2] => some (.tait [1,2,1,4,2,1,2,4,1,2,4,4,4,2,1])
  | [0,2,1,3,4] => some (.tait [1,2,1,2,4,1,2,1,2,4,2,4,4,4,1])
  | [0,2,1,4,3] => some (.tait [1,2,1,4,2,2,1,2,4,1,4,4,4,2,1])
  | [0,2,3,1,4] => some (.tait [1,2,1,2,4,1,2,1,2,4,2,4,4,4,1])
  | [0,2,3,4,1] => some (.tait [1,2,1,2,4,4,2,1,2,1,2,4,4,4,1])
  | [0,2,4,1,3] => some (.petersen [4,3,2,1,0,8,7,6,5,9])
  | [0,2,4,3,1] => some (.tait [1,2,1,2,4,4,2,1,2,1,2,4,4,4,1])
  | [0,3,1,2,4] => some (.tait [1,2,1,2,4,1,2,1,2,4,2,4,4,4,1])
  | [0,3,1,4,2] => some (.petersen [4,3,2,1,0,8,9,5,6,7])
  | [0,3,2,1,4] => some (.tait [1,2,1,2,4,1,2,1,2,4,2,4,4,4,1])
  | [0,3,2,4,1] => some (.tait [1,2,1,2,4,4,2,1,2,1,2,4,4,4,1])
  | [0,3,4,1,2] => some (.tait [1,2,1,4,2,1,4,2,1,2,4,4,4,2,1])
  | [0,3,4,2,1] => some (.tait [1,2,1,2,4,4,2,1,2,1,2,4,4,4,1])
  | [0,4,1,2,3] => some (.tait [1,2,1,4,2,2,1,4,2,1,4,4,4,2,1])
  | [0,4,1,3,2] => some (.tait [1,2,1,4,2,1,2,4,1,2,4,4,4,2,1])
  | [0,4,2,1,3] => some (.tait [1,2,4,1,2,1,4,2,1,2,4,4,1,2,4])
  | [0,4,2,3,1] => some (.tait [1,2,1,2,4,4,2,1,2,1,2,4,4,4,1])
  | [0,4,3,1,2] => some (.tait [1,2,1,4,2,1,4,2,1,2,4,4,4,2,1])
  | [0,4,3,2,1] => some (.tait [1,2,1,2,4,4,2,1,2,1,2,4,4,4,1])
  | _ => none

def incident (v : Nat) (e : Edge) : Bool :=
  e.1 == v || e.2 == v

def taitCheck (edges : List Edge) (c : List Nat) : Bool :=
  c.length == edges.length &&
  (List.range 10).all fun v =>
    [1,2,4].all fun k =>
      ((edges.zip c).filter fun ec => incident v ec.1 && ec.2 == k).length == 1

def key (e : Edge) : Nat := 10 * min e.1 e.2 + max e.1 e.2

def isoCheck (edges : List Edge) (p : List Nat) : Bool :=
  p.length == 10 &&
  (List.range 10).all (fun x => (p.filter (· == x)).length == 1) &&
  let ep := edges.map (fun uv => (p[uv.1]!,p[uv.2]!))
  let ref := refGraph.map key
  ep.length == refGraph.length &&
  ref.all (fun k => ((ep.map key).filter (· == k)).length == 1)

def outcome (p : List Nat) : Bool :=
  match query p with
  | none => false
  | some (.tait c) => taitCheck (graph p) c
  | some (.petersen q) => isoCheck (graph p) q

-- An independent input enumeration, not extracted from the certificate table.
def tailPerms : List (List Nat) := [[1,2,3,4],[1,2,4,3],[1,3,2,4],[1,3,4,2],[1,4,2,3],[1,4,3,2],[2,1,3,4],[2,1,4,3],[2,3,1,4],[2,3,4,1],[2,4,1,3],[2,4,3,1],[3,1,2,4],[3,1,4,2],[3,2,1,4],[3,2,4,1],[3,4,1,2],[3,4,2,1],[4,1,2,3],[4,1,3,2],[4,2,1,3],[4,2,3,1],[4,3,1,2],[4,3,2,1]]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem first_block : tailPerms.all (fun p => outcome (0 :: p)) = true := by
  decide +kernel


set_option maxHeartbeats 5000000 in
private theorem permitted_digits (a b c d : Nat)
    (ha : a ∈ ([1,2,3,4] : List Nat)) (hb : b ∈ ([1,2,3,4] : List Nat))
    (hc : c ∈ ([1,2,3,4] : List Nat)) (hd : d ∈ ([1,2,3,4] : List Nat))
    (hn : ([a,b,c,d] : List Nat).Nodup) : [a,b,c,d] ∈ tailPerms := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc hd
  rcases ha with ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb <;>
    rcases hc with hc | hc | hc | hc <;>
    rcases hd with hd | hd | hd | hd <;>
    simp_all [tailPerms, List.nodup_cons]

theorem explicit_permutation_complete (p : List Nat) (hp : p.Perm [1,2,3,4]) :
    p ∈ tailPerms := by
  have hl : p.length = 4 := by simpa using hp.length_eq
  rcases p with _ | ⟨a,p⟩
  · simp at hl
  rcases p with _ | ⟨b,p⟩
  · simp at hl
  rcases p with _ | ⟨c,p⟩
  · simp at hl
  rcases p with _ | ⟨d,p⟩
  · simp at hl
  rcases p with _ | ⟨e,p⟩
  · apply permitted_digits a b c d
    · exact hp.mem_iff.mp (by simp)
    · exact hp.mem_iff.mp (by simp)
    · exact hp.mem_iff.mp (by simp)
    · exact hp.mem_iff.mp (by simp)
    · exact hp.nodup_iff.mpr (by decide)
  · simp at hl <;> omega



def coversFor : List Nat → List Nat
  | [0,1,2,3,4] => [16218,31413]
  | [0,1,2,4,3] => [15802,24397]
  | [0,1,3,2,4] => [16218,31413]
  | [0,1,3,4,2] => [28086,24397]
  | [0,1,4,2,3] => [15802,24269]
  | [0,1,4,3,2] => [16090,23981]
  | [0,2,1,3,4] => [16218,31413]
  | [0,2,1,4,3] => [15802,24397]
  | [0,2,3,1,4] => [16218,31413]
  | [0,2,3,4,1] => [15738,31413]
  | [0,2,4,1,3] => [31,3969,24776,12836]
  | [0,2,4,3,1] => [15738,31413]
  | [0,3,1,2,4] => [16218,31413]
  | [0,3,1,4,2] => [31,3297,24968,12836]
  | [0,3,2,1,4] => [16218,31413]
  | [0,3,2,4,1] => [15738,31413]
  | [0,3,4,1,2] => [16090,23917]
  | [0,3,4,2,1] => [15738,31413]
  | [0,4,1,2,3] => [15802,24269]
  | [0,4,1,3,2] => [16090,23981]
  | [0,4,2,1,3] => [28374,23917]
  | [0,4,2,3,1] => [15738,31413]
  | [0,4,3,1,2] => [16090,23917]
  | [0,4,3,2,1] => [15738,31413]
  | _ => []

def maskEdges (p : List Nat) (m : Nat) : List Edge :=
  ((graph p).zipIdx.filter fun ei => m.testBit ei.2).map Prod.fst

def coversCheck (p : List Nat) (ms : List Nat) : Bool :=
  ((List.range (graph p).length).all fun i => ms.any (fun m => m.testBit i)) &&
  (ms.all fun m => (List.range 10).all fun v =>
    ((maskEdges p m).filter (incident v)).length % 2 == 0) &&
  decide (((ms.map fun m => (maskEdges p m).length).sum) ≤ 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem mask_block : tailPerms.all (fun p => coversCheck (0::p) (coversFor (0::p))) = true := by
  decide +kernel

theorem mask_block_complete (p : List Nat) (hp : p.Perm [1,2,3,4]) :
    coversCheck (0::p) (coversFor (0::p)) = true := by
  exact List.all_eq_true.mp mask_block p (explicit_permutation_complete p hp)




def render (p : List Nat) (m : Nat) : List Edge :=
  ((List.range (graph p).length).filter m.testBit).map (fun i => (graph p)[i]!)

def renderCheck (p : List Nat) (ms : List Nat) : Bool :=
  ((List.range (graph p).length).all fun i => ms.any fun m => m.testBit i) &&
  ((ms.all fun m => (List.range 10).all fun v =>
    ((render p m).filter (incident v)).length % 2 == 0) &&
  decide (((ms.map fun m => (render p m).length).sum) ≤ 21))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem rendered_block :
    tailPerms.all (fun p => renderCheck (0::p) (coversFor (0::p))) = true := by
  decide +kernel

theorem render_sound (p : List Nat) (ms : List Nat) (h : renderCheck p ms = true) :
    let cs := ms.map (render p)
    (∀ i : Nat, i < (graph p).length → ∃ c ∈ cs, (graph p)[i]! ∈ c) ∧
    (∀ c ∈ cs, ∀ v : Nat, v < 10 → (c.filter (incident v)).length % 2 = 0) ∧
    (cs.map List.length).sum ≤ 21 := by
  simp only [renderCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, he, hl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hir := List.mem_range.mpr hi
    obtain ⟨m, hm, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc i hir)
    refine ⟨render p m, List.mem_map.mpr ⟨m, hm, rfl⟩, ?_⟩
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hir, hb⟩, rfl⟩
  · intro c hc' v hv
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc'
    have hv' := List.mem_range.mpr hv
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp he m hm) v hv')
  · rw [List.map_map]
    exact hl

theorem normalized_graph_cert (p : List Nat) (hp : p.Perm [1,2,3,4]) :
    ∃ cs : List (List Edge),
      (∀ i : Nat, i < (graph (0::p)).length → ∃ c ∈ cs, (graph (0::p))[i]! ∈ c) ∧
      (∀ c ∈ cs, ∀ v : Nat, v < 10 → (c.filter (incident v)).length % 2 = 0) ∧
      (cs.map List.length).sum ≤ 21 := by
  exact ⟨_, render_sound _ _ (List.all_eq_true.mp rendered_block p
    (explicit_permutation_complete p hp))⟩


end FiveFive
end H1Prefix

namespace H1Prefix.FiveFive

abbrev FE := Sym2 (Fin 10)

def encodeFinVertex (u : Nat) : Fin 10 := ⟨u % 10, by omega⟩

def encodeFinEdge (e : Edge) : FE := s(encodeFinVertex e.1, encodeFinVertex e.2)

def modelEdges (p : List Nat) : Finset FE := ((graph (0 :: p)).map encodeFinEdge).toFinset

def modelEvenSets (p : List Nat) : List (Finset FE) :=
  (coversFor (0 :: p)).map fun m => ((render (0 :: p) m).map encodeFinEdge).toFinset

def modelUnion (p : List Nat) : Finset FE := (modelEvenSets p).foldr (· ∪ ·) ∅

def modelCost (p : List Nat) : Nat := ((modelEvenSets p).map Finset.card).sum

def modelCheck (p : List Nat) : Bool :=
  ((decide ((modelEdges p).card = 15) &&
    (modelEvenSets p).all (fun S =>
      decide (S ⊆ modelEdges p) &&
      (List.finRange 10).all (fun v => decide (Even (S.filter (v ∈ ·)).card)))) &&
   decide (modelUnion p = modelEdges p)) &&
  decide (modelCost p ≤ 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem finiteModel_block : tailPerms.all modelCheck = true := by
  decide +kernel

theorem finiteModel_sound (p : List Nat) (hp : p.Perm [1,2,3,4]) :
    (modelEdges p).card = 15 ∧
    (∀ S ∈ modelEvenSets p, S ⊆ modelEdges p ∧ ∀ v : Fin 10, Even (S.filter (v ∈ ·)).card) ∧
    modelUnion p = modelEdges p ∧ modelCost p ≤ 21 := by
  have h := List.all_eq_true.mp finiteModel_block p (explicit_permutation_complete p hp)
  simp only [modelCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, ha⟩, hu⟩, hl⟩ := h
  refine ⟨hc, ?_, hu, hl⟩
  intro S hS
  have hh := List.all_eq_true.mp ha S hS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  refine ⟨hh.1, ?_⟩
  intro v
  exact of_decide_eq_true (List.all_eq_true.mp hh.2 v (by simp))

end H1Prefix.FiveFive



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

namespace H1Prefix.FiveFive
end H1Prefix.FiveFive

namespace H1Prefix.FiveFive

abbrev TwoRings := Sum (Fin 5) (Fin 5)

def fiveAdj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

def matchedAdj (m : Fin 5 ≃ Fin 5) : TwoRings → TwoRings → Prop
  | .inl i, .inl j => fiveAdj i j
  | .inr i, .inr j => fiveAdj i j
  | .inl i, .inr j => m i = j
  | .inr i, .inl j => m j = i

def rotate (k : Fin 5) : Fin 5 ≃ Fin 5 where
  toFun i := i + k
  invFun i := i - k
  left_inv i := by fin_cases k <;> fin_cases i <;> decide
  right_inv i := by fin_cases k <;> fin_cases i <;> decide

theorem rotate_adj (k i j : Fin 5) :
    fiveAdj (rotate k i) (rotate k j) ↔ fiveAdj i j := by
  unfold fiveAdj
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

def normalizedMatching (m : Fin 5 ≃ Fin 5) : Fin 5 ≃ Fin 5 :=
  m.trans (rotate (m 0)).symm

theorem normalizedMatching_zero (m : Fin 5 ≃ Fin 5) : normalizedMatching m 0 = 0 := by
  change (rotate (m 0)).symm (m 0) = 0
  apply (rotate (m 0)).injective
  rw [Equiv.apply_symm_apply]
  change m 0 = 0 + m 0
  exact (zero_add _).symm

def normalizedLabel (m : Fin 5 ≃ Fin 5) : TwoRings ≃ TwoRings :=
  Equiv.sumCongr (Equiv.refl (Fin 5)) (rotate (m 0))

theorem normalizedLabel_adj (m : Fin 5 ≃ Fin 5) (x y : TwoRings) :
    matchedAdj m (normalizedLabel m x) (normalizedLabel m y) ↔
    matchedAdj (normalizedMatching m) x y := by
  cases x with
  | inl i =>
    cases y with
    | inl j => rfl
    | inr j =>
      change m i = rotate (m 0) j ↔ (rotate (m 0)).symm (m i) = j
      constructor
      · intro h; rw [h, Equiv.symm_apply_apply]
      · intro h
        have h' := congrArg (rotate (m 0)) h
        rwa [Equiv.apply_symm_apply] at h'
  | inr i =>
    cases y with
    | inl j =>
      change m j = rotate (m 0) i ↔ (rotate (m 0)).symm (m j) = i
      constructor
      · intro h; rw [h, Equiv.symm_apply_apply]
      · intro h
        have h' := congrArg (rotate (m 0)) h
        rwa [Equiv.apply_symm_apply] at h'
    | inr j => exact rotate_adj (m 0) i j

def tailOf (q : Fin 5 ≃ Fin 5) : List Nat :=
  [(q 1).val, (q 2).val, (q 3).val, (q 4).val]

theorem tail_perm (q : Fin 5 ≃ Fin 5) (h0 : q 0 = 0) :
    (tailOf q).Perm [1,2,3,4] := by
  have ne (i j : Fin 5) (h : i ≠ j) : (q i).val ≠ (q j).val :=
    fun e => h (q.injective (Fin.ext e))
  have h12 := ne 1 2 (by decide)
  have h13 := ne 1 3 (by decide)
  have h14 := ne 1 4 (by decide)
  have h23 := ne 2 3 (by decide)
  have h24 := ne 2 4 (by decide)
  have h34 := ne 3 4 (by decide)
  have hn : (tailOf q).Nodup := by
    simp [tailOf, List.nodup_cons, h12, h13, h14, h23, h24, h34]
  have hz : (q 0).val = 0 := congrArg Fin.val h0
  have good (i : Fin 5) (hi : i ≠ 0) : 0 < (q i).val ∧ (q i).val < 5 := by
    have h := ne i 0 hi
    exact ⟨by omega, (q i).isLt⟩
  apply (List.perm_ext_iff_of_nodup hn (by decide)).2
  intro a
  simp only [tailOf, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · have h := good 1 (by decide); omega
    · have h := good 2 (by decide); omega
    · have h := good 3 (by decide); omega
    · have h := good 4 (by decide); omega
  · intro ha
    have hi : a < 5 := by omega
    obtain ⟨i, ei⟩ := q.surjective ⟨a, hi⟩
    have hv : (q i).val = a := congrArg Fin.val ei
    fin_cases i
    · change (q 0).val = a at hv; omega
    · exact Or.inl hv.symm
    · exact Or.inr (Or.inl hv.symm)
    · exact Or.inr (Or.inr (Or.inl hv.symm))
    · exact Or.inr (Or.inr (Or.inr hv.symm))

end H1Prefix.FiveFive

namespace H1Prefix.FiveFive

def vertexCode : TwoRings → Nat
  | .inl i => i.val
  | .inr i => i.val + 5

private def spokesOf (q : Fin 5 ≃ Fin 5) : List Edge :=
  (List.finRange 5).map fun i => (i.val, (q i).val + 5)

private theorem spokes_mem (q : Fin 5 ≃ Fin 5) (a b : Nat) :
    (a,b) ∈ spokesOf q ↔ ∃ i : Fin 5, i.val = a ∧ (q i).val + 5 = b := by
  simp only [spokesOf, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]

private theorem spokes_side (q : Fin 5 ≃ Fin 5) (a b : Nat)
    (h : (a,b) ∈ spokesOf q) : a < 5 ∧ 5 ≤ b := by
  obtain ⟨i, hi, hb⟩ := (spokes_mem q a b).1 h
  exact ⟨hi ▸ i.isLt, by omega⟩

private theorem rings_side (a b : Nat) (h : (a,b) ∈ rings) :
    (a < 5 ∧ b < 5) ∨ (5 ≤ a ∧ 5 ≤ b) := by
  have hc : rings.all (fun e => decide
      ((e.1 < 5 ∧ e.2 < 5) ∨ (5 ≤ e.1 ∧ 5 ≤ e.2))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc (a,b) h)

private theorem rings_left : ∀ i j : Fin 5,
    (j = i+1 ∨ i = j+1) ↔
      ((i.val,j.val) ∈ rings ∨ (j.val,i.val) ∈ rings) := by decide +kernel

private theorem rings_right : ∀ i j : Fin 5,
    (j = i+1 ∨ i = j+1) ↔
      ((i.val+5,j.val+5) ∈ rings ∨ (j.val+5,i.val+5) ∈ rings) := by decide +kernel

private theorem normalized_rings_spokes (q : Fin 5 ≃ Fin 5) (h0 : q 0 = 0) :
    graph (0 :: tailOf q) = rings ++ spokesOf q := by
  have hr : List.range 5 = [0,1,2,3,4] := by decide
  have hf : List.finRange 5 = ([0,1,2,3,4] : List (Fin 5)) := by decide
  have hz : (q 0).val = 0 := congrArg Fin.val h0
  unfold graph tailOf spokesOf
  rw [hr, hf]
  change rings ++ [(0,5),(1,(q 1).val+5),(2,(q 2).val+5),
    (3,(q 3).val+5),(4,(q 4).val+5)] =
    rings ++ [(0,(q 0).val+5),(1,(q 1).val+5),(2,(q 2).val+5),
    (3,(q 3).val+5),(4,(q 4).val+5)]
  rw [hz]

theorem encode_normalizedAdj (q : Fin 5 ≃ Fin 5) (h0 : q 0 = 0) (x y : TwoRings) :
    matchedAdj q x y ↔
      ((vertexCode x, vertexCode y) ∈ graph (0 :: tailOf q) ∨
      (vertexCode y, vertexCode x) ∈ graph (0 :: tailOf q)) := by
  have hg := normalized_rings_spokes q h0
  have mixed (i j : Fin 5) :
      q i = j ↔ ((i.val,j.val+5) ∈ graph (0 :: tailOf q) ∨
        (j.val+5,i.val) ∈ graph (0 :: tailOf q)) := by
    have hi := i.isLt
    have hrl : ¬ (i.val,j.val+5) ∈ rings := by
      intro h
      rcases rings_side _ _ h with h | h <;> omega
    have hrr : ¬ (j.val+5,i.val) ∈ rings := by
      intro h
      rcases rings_side _ _ h with h | h <;> omega
    have hs : ¬ (j.val+5,i.val) ∈ spokesOf q := by
      intro h
      have hh := spokes_side _ _ _ h
      omega
    simp only [hg, List.mem_append, hrl, hrr, hs, false_or, or_false, spokes_mem]
    constructor
    · intro h
      exact ⟨i, rfl, congrArg (fun x : Fin 5 => x.val+5) h⟩
    · rintro ⟨k, hk, hb⟩
      have e : k = i := Fin.ext hk
      subst k
      exact Fin.ext (by omega)
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hi := i.isLt
      have hj := j.isLt
      have hs1 : ¬ (i.val,j.val) ∈ spokesOf q := by
        intro h
        have hh := spokes_side _ _ _ h
        omega
      have hs2 : ¬ (j.val,i.val) ∈ spokesOf q := by
        intro h
        have hh := spokes_side _ _ _ h
        omega
      simpa only [matchedAdj, fiveAdj, vertexCode, hg, List.mem_append, hs1, hs2, or_false]
        using rings_left i j
    | inr j => exact mixed i j
  | inr i =>
    cases y with
    | inl j => exact (mixed j i).trans or_comm
    | inr j =>
      have hs1 : ¬ (i.val+5,j.val+5) ∈ spokesOf q := by
        intro h
        have hh := spokes_side _ _ _ h
        omega
      have hs2 : ¬ (j.val+5,i.val+5) ∈ spokesOf q := by
        intro h
        have hh := spokes_side _ _ _ h
        omega
      simpa only [matchedAdj, fiveAdj, vertexCode, hg, List.mem_append, hs1, hs2, or_false]
        using rings_right i j

theorem normalized_original_adj {V : Type*} (G : SimpleGraph V) (e : TwoRings ≃ V)
    (m : Fin 5 ≃ Fin 5) (h : ∀ x y, G.Adj (e x) (e y) ↔ matchedAdj m x y) :
    let e' := (normalizedLabel m).trans e
    let q := normalizedMatching m
    let p := tailOf q
    p.Perm [1,2,3,4] ∧ ∀ x y,
      G.Adj (e' x) (e' y) ↔
        ((vertexCode x, vertexCode y) ∈ graph (0 :: p) ∨
        (vertexCode y, vertexCode x) ∈ graph (0 :: p)) := by
  dsimp only
  refine ⟨tail_perm _ (normalizedMatching_zero _), ?_⟩
  intro x y
  exact (h _ _).trans ((normalizedLabel_adj m x y).trans
    (encode_normalizedAdj _ (normalizedMatching_zero _) x y))

end H1Prefix.FiveFive



namespace H1Prefix.CycleIndex

open SimpleGraph

abbrev PairPorts := Sum (Fin 5) (Fin 5)

def pairRingAdj : PairPorts → PairPorts → Prop
  | .inl i, .inl j => j = i + 1 ∨ i = j + 1
  | .inr i, .inr j => j = i + 1 ∨ i = j + 1
  | _, _ => False

theorem orderedPentagonPair {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u u) (q : G.Walk v v)
    (hp : p.IsCycle) (hq : q.IsCycle) (hp5 : p.length = 5) (hq5 : q.length = 5)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hs : p.toSubgraph.verts ∪ q.toSubgraph.verts = Set.univ) :
    ∃ e : PairPorts ≃ V,
      (∀ a, a ∈ p.toSubgraph.verts ↔ ∃ i, e (.inl i) = a) ∧
      (∀ a, a ∈ q.toSubgraph.verts ↔ ∃ i, e (.inr i) = a) ∧
      (∀ x y, (p.toSubgraph.Adj (e x) (e y) ∨ q.toSubgraph.Adj (e x) (e y)) ↔
        pairRingAdj x y) := by
  obtain ⟨f, hf, hfAdj⟩ := orderedPentagon p hp hp5
  obtain ⟨g, hg, hgAdj⟩ := orderedPentagon q hq hq5
  have mf (i : Fin 5) : f i ∈ p.toSubgraph.verts := by
    rw [← hf]; exact ⟨i, rfl⟩
  have mg (i : Fin 5) : g i ∈ q.toSubgraph.verts := by
    rw [← hg]; exact ⟨i, rfl⟩
  have dis (i j : Fin 5) : f i ≠ g j := by
    intro h
    exact Set.disjoint_left.mp hd (mf i) (h.symm ▸ mg j)
  let F : PairPorts → V := Sum.elim f g
  have hInj : Function.Injective F := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (f.injective h)
      | inr j => exact (dis i j h).elim
    | inr i =>
      cases b with
      | inl j => exact (dis j i h.symm).elim
      | inr j => exact congrArg Sum.inr (g.injective h)
  have hSurj : Function.Surjective F := by
    intro a
    have h : a ∈ p.toSubgraph.verts ∪ q.toSubgraph.verts := by rw [hs]; trivial
    rcases h with h | h
    · rw [← hf] at h
      obtain ⟨i, hi⟩ := h
      exact ⟨.inl i, hi⟩
    · rw [← hg] at h
      obtain ⟨i, hi⟩ := h
      exact ⟨.inr i, hi⟩
  let e : PairPorts ≃ V := Equiv.ofBijective F ⟨hInj, hSurj⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro a
    rw [← hf]
    rfl
  · intro a
    rw [← hg]
    rfl
  · have ng (i : Fin 5) : g i ∉ p.toSubgraph.verts :=
      fun h => Set.disjoint_left.mp hd h (mg i)
    have nf (i : Fin 5) : f i ∉ q.toSubgraph.verts :=
      fun h => Set.disjoint_left.mp hd (mf i) h
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        change (p.toSubgraph.Adj (f i) (f j) ∨ q.toSubgraph.Adj (f i) (f j)) ↔ _
        have hno : ¬ q.toSubgraph.Adj (f i) (f j) :=
          fun h => nf i (q.toSubgraph.edge_vert h)
        simpa only [pairRingAdj, hno, or_false] using hfAdj i j
      | inr j =>
        change (p.toSubgraph.Adj (f i) (g j) ∨ q.toSubgraph.Adj (f i) (g j)) ↔ False
        exact ⟨fun h => h.elim
          (fun h => ng j (p.toSubgraph.edge_vert h.symm))
          (fun h => nf i (q.toSubgraph.edge_vert h)), False.elim⟩
    | inr i =>
      cases y with
      | inl j =>
        change (p.toSubgraph.Adj (g i) (f j) ∨ q.toSubgraph.Adj (g i) (f j)) ↔ False
        exact ⟨fun h => h.elim
          (fun h => ng i (p.toSubgraph.edge_vert h))
          (fun h => nf j (q.toSubgraph.edge_vert h.symm)), False.elim⟩
      | inr j =>
        change (p.toSubgraph.Adj (g i) (g j) ∨ q.toSubgraph.Adj (g i) (g j)) ↔ _
        have hno : ¬ p.toSubgraph.Adj (g i) (g j) :=
          fun h => ng i (p.toSubgraph.edge_vert h)
        simpa only [pairRingAdj, hno, false_or] using hgAdj i j

end H1Prefix.CycleIndex

namespace H1Prefix.FiveFive

def ringsAdj : TwoRings → TwoRings → Prop
  | .inl i, .inl j => fiveAdj i j
  | .inr i, .inr j => fiveAdj i j
  | _, _ => False

theorem crossingMatching_equiv (f : TwoRings → TwoRings)
    (hi : Function.Involutive f)
    (hleft : ∀ i : Fin 5, ∃ j : Fin 5, f (.inl i) = .inr j)
    (hright : ∀ j : Fin 5, ∃ i : Fin 5, f (.inr j) = .inl i) :
    ∃ q : Fin 5 ≃ Fin 5, ∀ x y : TwoRings, (ringsAdj x y ∨ f x = y) ↔ matchedAdj q x y := by
  classical
  let a : Fin 5 → Fin 5 := fun i => Classical.choose (hleft i)
  let b : Fin 5 → Fin 5 := fun j => Classical.choose (hright j)
  have ha (i : Fin 5) : f (Sum.inl i) = Sum.inr (a i) :=
    Classical.choose_spec (hleft i)
  have hb (j : Fin 5) : f (Sum.inr j) = Sum.inl (b j) :=
    Classical.choose_spec (hright j)
  have hba (i : Fin 5) : b (a i) = i := by
    have h := hi (Sum.inl i)
    rw [ha, hb] at h
    exact Sum.inl.inj h
  have hab (j : Fin 5) : a (b j) = j := by
    have h := hi (Sum.inr j)
    rw [hb, ha] at h
    exact Sum.inr.inj h
  let q : Fin 5 ≃ Fin 5 := ⟨a,b,hba,hab⟩
  refine ⟨q, ?_⟩
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j => simp [ringsAdj, matchedAdj, ha]
    | inr j => simp [ringsAdj, matchedAdj, ha, q]
  | inr i =>
    cases y with
    | inl j =>
      simp only [ringsAdj, matchedAdj, hb, false_or, Sum.inl.injEq]
      change b i = j ↔ a j = i
      constructor
      · intro h
        rw [← h, hab]
      · intro h
        rw [← h, hba]
    | inr j => simp [ringsAdj, matchedAdj, hb]

end H1Prefix.FiveFive

namespace H1Prefix.FiveFive

open SimpleGraph
open H1Prefix.CycleIndex

private theorem pentagon_common_neighbor : ∀ i j : Fin 5,
    i ≠ j → ¬ (j = i+1 ∨ i = j+1) →
    ∃ k : Fin 5, (k = i+1 ∨ i = k+1) ∧ (k = j+1 ∨ j = k+1) := by
  decide +kernel

theorem twoCycle_adj_union {V : Type*} [Finite V] {F : SimpleGraph V}
    {u v : V} (p : F.Walk u u) (q : F.Walk v v)
    (hp : p.IsCycle) (hq : q.IsCycle)
    (hs : p.toSubgraph.verts ∪ q.toSubgraph.verts = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2) :
    ∀ a b, F.Adj a b ↔ p.toSubgraph.Adj a b ∨ q.toSubgraph.Adj a b := by
  have subEq {w : V} (r : F.Walk w w) (hr : r.IsCycle) (a : V)
      (ha : a ∈ r.toSubgraph.verts) : r.toSubgraph.neighborSet a = F.neighborSet a := by
    have hsub : r.toSubgraph.neighborSet a ⊆ F.neighborSet a :=
      fun _ h => h.adj_sub
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [hF, hr.ncard_neighborSet_toSubgraph_eq_two ((r.mem_verts_toSubgraph).mp ha)]
  intro a b
  constructor
  · intro h
    have hsp : a ∈ p.toSubgraph.verts ∪ q.toSubgraph.verts := by rw [hs]; trivial
    rcases hsp with ha | ha
    · left
      change b ∈ F.neighborSet a at h
      rwa [← subEq p hp a ha] at h
    · right
      change b ∈ F.neighborSet a at h
      rwa [← subEq q hq a ha] at h
  · rintro (h | h)
    · exact h.adj_sub
    · exact h.adj_sub

theorem twoPentagonalComponents_normalize {V : Type*} [Finite V]
    (G F : SimpleGraph V) {u v : V} (p : F.Walk u u) (q : F.Walk v v)
    (hp : p.IsCycle) (hq : q.IsCycle) (hp5 : p.length = 5) (hq5 : q.length = 5)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hs : p.toSubgraph.verts ∪ q.toSubgraph.verts = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2)
    (mate : V → V) (hm : Function.Involutive mate)
    (hnm : ∀ a, mate a ≠ a)
    (hsep : ∀ a, ¬ F.Adj a (mate a))
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b)
    (htri : G.CliqueFree 3) :
    ∃ (e : TwoRings ≃ V) (r : List Nat), r.Perm [1,2,3,4] ∧
      ∀ x y, G.Adj (e x) (e y) ↔
        ((vertexCode x, vertexCode y) ∈ graph (0 :: r) ∨
         (vertexCode y, vertexCode x) ∈ graph (0 :: r)) := by
  obtain ⟨e, _, _, he⟩ := orderedPentagonPair p q hp hq hp5 hq5 hd hs
  have hfr (x y : TwoRings) : F.Adj (e x) (e y) ↔ pairRingAdj x y :=
    (twoCycle_adj_union p q hp hq hs hF _ _).trans (he x y)
  let f : TwoRings → TwoRings := fun x => e.symm (mate (e x))
  have hf (x : TwoRings) : e (f x) = mate (e x) := e.apply_symm_apply _
  have hfi : Function.Involutive f := by
    intro x
    apply e.injective
    rw [hf (f x), hf x, hm]
  have hfn (x : TwoRings) : f x ≠ x := by
    intro h
    exact hnm (e x) ((hf x).symm.trans (congrArg e h))
  have hfa (x y : TwoRings) : G.Adj (e x) (e y) ↔ pairRingAdj x y ∨ f x = y := by
    rw [hdecomp, hfr, ← hf]
    exact or_congr Iff.rfl e.injective.eq_iff
  have hnonring (x y : TwoRings) (hxy : f x = y) : ¬ pairRingAdj x y := by
    intro h
    have hh := (hfr x y).2 h
    rw [← hxy, hf] at hh
    exact hsep (e x) hh
  have hforbid (x y z : TwoRings) (hxy : f x = y)
      (hxz : pairRingAdj x z) (hyz : pairRingAdj y z) : False := by
    have a := (hfa x y).2 (Or.inr hxy)
    have b := (hfa x z).2 (Or.inl hxz)
    have c := (hfa y z).2 (Or.inl hyz)
    exact (G.isIndepSet_neighborSet_of_triangleFree htri (e z)) b.symm c.symm a.ne a
  have hl (i : Fin 5) : ∃ j : Fin 5, f (.inl i) = .inr j := by
    cases h : f (.inl i) with
    | inl j =>
      have hn : i ≠ j := by
        intro hij
        subst j
        exact hfn _ h
      obtain ⟨k, hik, hjk⟩ := pentagon_common_neighbor i j hn (hnonring _ _ h)
      exact (hforbid (.inl i) (.inl j) (.inl k) h hik hjk).elim
    | inr j => exact ⟨j, rfl⟩
  have hr (i : Fin 5) : ∃ j : Fin 5, f (.inr i) = .inl j := by
    cases h : f (.inr i) with
    | inl j => exact ⟨j, rfl⟩
    | inr j =>
      have hn : i ≠ j := by
        intro hij
        subst j
        exact hfn _ h
      obtain ⟨k, hik, hjk⟩ := pentagon_common_neighbor i j hn (hnonring _ _ h)
      exact (hforbid (.inr i) (.inr j) (.inr k) h hik hjk).elim
  obtain ⟨m, hmat⟩ := crossingMatching_equiv f hfi hl hr
  have ringEq (x y : TwoRings) : pairRingAdj x y ↔ ringsAdj x y := by
    cases x <;> cases y <;> rfl
  have hmatch (x y : TwoRings) : G.Adj (e x) (e y) ↔ matchedAdj m x y :=
    (hfa x y).trans ((or_congr (ringEq x y) Iff.rfl).trans (hmat x y))
  exact ⟨(normalizedLabel m).trans e, tailOf (normalizedMatching m),
    normalized_original_adj G e m hmatch⟩

end H1Prefix.FiveFive



namespace H1EdgeTransport

theorem mem_equiv_edge {α β : Type*} (f : α ≃ β) (v : α) (z : Sym2 α) :
    f v ∈ f.toEmbedding.sym2Map z ↔ v ∈ z := by
  change f v ∈ Sym2.map f z ↔ v ∈ z
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨x, hx, heq⟩
    exact f.injective heq ▸ hx
  · intro hz
    exact ⟨v, hz, rfl⟩

theorem filter_map_edge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ≃ β) (s : Finset (Sym2 α)) (v : α) :
    ((s.map f.toEmbedding.sym2Map).filter (f v ∈ ·)) =
      (s.filter (v ∈ ·)).map f.toEmbedding.sym2Map := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hv⟩
    exact ⟨x,⟨hx,(mem_equiv_edge f v x).mp hv⟩,rfl⟩
  · rintro ⟨x,⟨hx,hv⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(mem_equiv_edge f v x).mpr hv⟩

theorem even_map_edge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ≃ β) (s : Finset (Sym2 α))
    (h : ∀ v : α, Even (s.filter (v ∈ ·)).card) :
    ∀ v : β, Even ((s.map f.toEmbedding.sym2Map).filter (v ∈ ·)).card := by
  intro v
  obtain ⟨x,rfl⟩ := f.surjective v
  rw [filter_map_edge, Finset.card_map]
  exact h x

theorem sum_card_map_edge {α β : Type*} (f : α ≃ β)
    (ss : List (Finset (Sym2 α))) :
    ((ss.map (fun s => (s.map f.toEmbedding.sym2Map).card)).sum) =
      (ss.map Finset.card).sum := by
  simp only [Finset.card_map]


end H1EdgeTransport

namespace H1Prefix.FiveFive

open SimpleGraph

theorem boundedGraph_checked :
    tailPerms.all (fun p => (graph (0::p)).all fun e =>
      decide (e.1 < 10 ∧ e.2 < 10)) = true := by
  decide +kernel

theorem boundedGraph {p : List Nat} (hp : p.Perm [1,2,3,4]) {e : Edge}
    (he : e ∈ graph (0::p)) : e.1 < 10 ∧ e.2 < 10 := by
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp boundedGraph_checked p (explicit_permutation_complete p hp)) e he)

def numberTwoRings : TwoRings ≃ Fin 10 := finSumFinEquiv

theorem numberTwoRings_val (x : TwoRings) : (numberTwoRings x).val = vertexCode x := by
  cases x with
  | inl i => rfl
  | inr i =>
    change 5 + i.val = i.val + 5
    exact Nat.add_comm _ _

theorem encode_numberTwoRings (x : TwoRings) : encodeFinVertex (vertexCode x) = numberTwoRings x := by
  apply Fin.ext
  change vertexCode x % 10 = (numberTwoRings x).val
  rw [← numberTwoRings_val x, Nat.mod_eq_of_lt (numberTwoRings x).isLt]

theorem encode_inj_bounded {a b : Nat} (ha : a < 10) (hb : b < 10)
    (h : encodeFinVertex a = encodeFinVertex b) : a = b := by
  have hz : a % 10 = b % 10 := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hz

theorem model_mem {p : List Nat} (hp : p.Perm [1,2,3,4]) (x y : TwoRings) :
    s(numberTwoRings x, numberTwoRings y) ∈ modelEdges p ↔
      ((vertexCode x,vertexCode y) ∈ graph (0::p) ∨
       (vertexCode y,vertexCode x) ∈ graph (0::p)) := by
  rw [modelEdges, List.mem_toFinset]
  simp only [List.mem_map]
  have hx : vertexCode x < 10 := numberTwoRings_val x ▸ (numberTwoRings x).isLt
  have hy : vertexCode y < 10 := numberTwoRings_val y ▸ (numberTwoRings y).isLt
  constructor
  · rintro ⟨⟨a,b⟩,he,hh⟩
    obtain ⟨ha,hb⟩ := boundedGraph hp he
    change s(encodeFinVertex a, encodeFinVertex b) = s(numberTwoRings x, numberTwoRings y) at hh
    rw [← encode_numberTwoRings x, ← encode_numberTwoRings y, Sym2.eq_iff] at hh
    rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ((encode_inj_bounded ha hx h₁) ▸ (encode_inj_bounded hb hy h₂) ▸ he)
    · exact Or.inr ((encode_inj_bounded ha hy h₁) ▸ (encode_inj_bounded hb hx h₂) ▸ he)
  · intro h
    rcases h with h | h
    · exact ⟨_,h,by simp [encodeFinEdge, encode_numberTwoRings]⟩
    · exact ⟨_,h,by simp [encodeFinEdge, encode_numberTwoRings, Sym2.eq_iff]⟩


end H1Prefix.FiveFive

namespace H1Prefix.FiveFive

open SimpleGraph

def reindexTwoRings {V : Type*} (e : TwoRings ≃ V) : Fin 10 ≃ V :=
  numberTwoRings.symm.trans e

theorem model_map_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : TwoRings ≃ V)
    (p : List Nat) (hp : p.Perm [1,2,3,4])
    (ha : ∀ x y, G.Adj (e x) (e y) ↔
        ((vertexCode x, vertexCode y) ∈ graph (0::p) ∨
         (vertexCode y, vertexCode x) ∈ graph (0::p))) :
    (modelEdges p).map (reindexTwoRings e).toEmbedding.sym2Map = G.edgeFinset := by
  ext z
  induction z using Sym2.inductionOn with
  | hf u v =>
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    let g := (reindexTwoRings e).toEmbedding.sym2Map
    have hh : g s(numberTwoRings x,numberTwoRings y) = s(e x,e y) := by
      change s(reindexTwoRings e (numberTwoRings x),reindexTwoRings e (numberTwoRings y)) = _
      simp [reindexTwoRings]
    rw [← hh, Finset.mem_map]
    have hg : g s(numberTwoRings x,numberTwoRings y) ∈ G.edgeFinset ↔ G.Adj (e x) (e y) := by
      rw [hh, SimpleGraph.mem_edgeFinset]
      rfl
    rw [hg, ha x y, ← model_mem hp x y]
    constructor
    · rintro ⟨a,ha',he⟩
      exact g.injective he ▸ ha'
    · intro ha'
      exact ⟨_,ha',rfl⟩

theorem union_fold_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : α ↪ β) (ss : List (Finset α)) :
    (ss.map (fun s => s.map g)).foldr (· ∪ ·) ∅ =
      (ss.foldr (· ∪ ·) ∅).map g := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp [ih, Finset.map_union]

theorem even_witnesses_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : TwoRings ≃ V)
    (p : List Nat) (hp : p.Perm [1,2,3,4])
    (ha : ∀ x y, G.Adj (e x) (e y) ↔
        ((vertexCode x, vertexCode y) ∈ graph (0::p) ∨
         (vertexCode y, vertexCode x) ∈ graph (0::p))) :
    G.edgeFinset.card = 15 ∧ ∃ ss : List (Finset (Sym2 V)),
      (∀ S ∈ ss, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      ss.foldr (· ∪ ·) ∅ = G.edgeFinset ∧ (ss.map Finset.card).sum ≤ 21 := by
  obtain ⟨hc,hs,hu,hl⟩ := finiteModel_sound p hp
  let f := reindexTwoRings e
  have hg : (modelEdges p).map f.toEmbedding.sym2Map = G.edgeFinset :=
    model_map_edges G e p hp ha
  refine ⟨?_, (modelEvenSets p).map (fun S => S.map f.toEmbedding.sym2Map), ?_, ?_, ?_⟩
  · rw [← hg, Finset.card_map, hc]
  · intro S hS
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hS
    obtain ⟨hsub,he⟩ := hs A hA
    exact ⟨hg ▸ Finset.map_subset_map.mpr hsub, H1EdgeTransport.even_map_edge f A he⟩
  · change ((modelEvenSets p).map
      (fun S => S.map f.toEmbedding.sym2Map)).foldr (· ∪ ·) ∅ = G.edgeFinset
    rw [union_fold_map]
    exact congrArg (fun A => A.map f.toEmbedding.sym2Map) hu |>.trans hg
  · rw [List.map_map]
    exact (H1EdgeTransport.sum_card_map_edge f (modelEvenSets p)).trans_le hl


end H1Prefix.FiveFive


namespace H1Prefix.FiveFive
open SimpleGraph Finset

private theorem member_fold_union {E : Type*} [DecidableEq E] (ls : List (Finset E)) (e : E) :
  e ∈ ls.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ ls,e ∈ s := by
  induction ls with
  | nil => simp
  | cons s ls ih =>
    simp only [List.foldr_cons,Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (h|⟨t,ht,he⟩)
      · exact ⟨s,Or.inl rfl,h⟩
      · exact ⟨t,Or.inr ht,he⟩
    · rintro ⟨t,rfl|ht,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨t,ht,he⟩

theorem ambient55_even_rows {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (p : F.Walk u u) (q : F.Walk v v)
    (hp : p.IsCycle) (hq : q.IsCycle) (hp5 : p.length = 5) (hq5 : q.length = 5)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hu : p.toSubgraph.verts ∪ q.toSubgraph.verts = Set.univ)
    (hF : ∀ a, (F.neighborSet a).ncard = 2)
    (mate : V → V) (hm : Function.Involutive mate)
    (hn : ∀ a, mate a ≠ a) (hsep : ∀ a, ¬ F.Adj a (mate a))
    (hdecomp : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a = b) (htri : G.CliqueFree 3) :
    G.edgeFinset.card = 15 ∧ ∃ ss : List (Finset (Sym2 V)),
      (∀ S ∈ ss, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ z ∈ G.edgeFinset, ∃ S ∈ ss,z ∈ S) ∧ (ss.map Finset.card).sum ≤ 21 := by
  obtain ⟨e,r,hr,ha⟩ := twoPentagonalComponents_normalize G F p q hp hq hp5 hq5 hd hu hF
    mate hm hn hsep hdecomp htri
  obtain ⟨hc,ss,hs,hu,hb⟩ := even_witnesses_map G e r hr ha
  refine ⟨hc,ss,hs,?_,hb⟩
  intro z hz
  exact (member_fold_union ss z).mp (hu.symm ▸ hz)
end H1Prefix.FiveFive
end H1FiveFiveStandalone


open Finset SimpleGraph

namespace SmallBridgeless

theorem local_shore {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : ∀ v, G.degree v = 3) (ht : G.CliqueFree 3) {u v : Fin n}
    (hb : ¬ (G.deleteEdges {s(u,v)}).Reachable u v) :
    ∃ A : Finset (Fin n), A.card = 6 ∧
      ∀ a ∈ A, (G.deleteEdges {s(u,v)}).Reachable u a := by
  classical
  let H := G.deleteEdges {s(u,v)}
  have hkeep {x y : Fin n} (h : G.Adj x y) (hxy : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) : H.Adj x y := by
    rw [show H = G.deleteEdges {s(u,v)} from rfl, SimpleGraph.deleteEdges_adj]
    exact ⟨h, fun h' => hxy (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h'))⟩
  have hcard (x : Fin n) : (G.neighborFinset x).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hc]
  have hpos : ((G.neighborFinset u).erase v).Nonempty := by
    apply Finset.card_pos.mp
    by_cases hv : v ∈ G.neighborFinset u
    · rw [Finset.card_erase_of_mem hv, hcard]; decide
    · rw [Finset.erase_eq_of_notMem hv, hcard]; decide
  obtain ⟨x,hx⟩ := hpos
  have hxv := (Finset.mem_erase.mp hx).1
  have hux := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hx).2
  have hxu := hux.ne.symm
  have hw : H.Reachable u x := (hkeep hux (by tauto)).reachable
  have hzpos : ((G.neighborFinset x).erase u).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hux.symm), hcard]; decide
  obtain ⟨z,hz⟩ := hzpos
  have hzu := (Finset.mem_erase.mp hz).1
  have hxz := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hz).2
  have hwz : H.Reachable u z := hw.trans (hkeep hxz (by tauto)).reachable
  have hzv : z ≠ v := by
    intro h
    apply hb
    change H.Reachable u v
    rw [← h]
    exact hwz
  have hd : Disjoint (G.neighborFinset x) (G.neighborFinset z) := by
    rw [Finset.disjoint_left]
    intro y hxy hzy
    exact ht {x,z,y} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨hxz, (G.mem_neighborFinset _ _).mp hxy, (G.mem_neighborFinset _ _).mp hzy⟩)
  refine ⟨G.neighborFinset x ∪ G.neighborFinset z, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, hcard, hcard]
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hw.trans (hkeep ((G.mem_neighborFinset _ _).mp ha) (by tauto)).reachable
    · exact hwz.trans (hkeep ((G.mem_neighborFinset _ _).mp ha) (by tauto)).reachable

theorem small_bridgeless {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : ∀ v, G.degree v = 3) (ht : G.CliqueFree 3) (hn : n ≤ 10) :
    ∀ e, ¬ G.IsBridge e := by
  classical
  intro e
  induction e using Sym2.inductionOn with
  | hf u v =>
    intro hb
    have h := SimpleGraph.isBridge_iff.mp hb
    obtain ⟨A,hA,hAr⟩ := local_shore G hc ht h
    have heq : s(v,u) = s(u,v) := Sym2.eq_swap
    obtain ⟨B,hB,hBr⟩ := local_shore G hc ht (u := v) (v := u) (by
      rw [heq, SimpleGraph.reachable_comm]; exact h)
    have hd : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have hr := hBr a hb
      rw [heq] at hr
      exact h ((hAr a ha).trans hr.symm)
    have hh : (A ∪ B).card ≤ n := by
      simpa using (Finset.card_le_univ (s := A ∪ B))
    rw [Finset.card_union_of_disjoint hd,hA,hB] at hh
    omega

end SmallBridgeless


open Finset SimpleGraph
namespace H1FiveFiveStandalone.H1Prefix.FiveFive

def namedPetersen : Finset FE :=
  (([(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3),
    (2, 7), (3, 4), (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)] :
    List (Fin 10 × Fin 10)).map fun p => s(p.1, p.2)).toFinset

def tableColour (p : List Nat) (e : FE) : Fin 3 :=
  match query (0 :: p) with
  | some (.tait c) =>
    match ((graph (0 :: p)).zip c).find? (fun ec => encodeFinEdge ec.1 == e) with
    | some (_,k) => if k = 1 then 0 else if k = 2 then 1 else 2
    | none => 0
  | _ => 0

def tableTait (p : List Nat) : Prop := ∀ v : Fin 10,
  let s := (modelEdges p).filter (v ∈ ·)
  (s.image (tableColour p)).card = s.card

instance (p : List Nat) : Decidable (tableTait p) := by
  unfold tableTait
  infer_instance

def tableCheck (p : List Nat) : Bool :=
  p == [2,4,1,3] || p == [3,1,4,2] || decide (tableTait p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem tableChecked : tailPerms.all tableCheck = true := by decide +kernel

def pa : Fin 10 → Fin 10 := ![0,1,2,3,4,5,7,9,6,8]
def pb : Fin 10 → Fin 10 := ![0,1,2,3,4,5,8,6,9,7]
def ea : Fin 10 ↪ Fin 10 := ⟨pa, by decide⟩
def eb : Fin 10 ↪ Fin 10 := ⟨pb, by decide⟩
theorem tableNoA : modelEdges [2,4,1,3] = namedPetersen.map ea.sym2Map := by decide +kernel
theorem tableNoB : modelEdges [3,1,4,2] = namedPetersen.map eb.sym2Map := by decide +kernel

theorem normalized_petersen_or_tait {p : List Nat} (hp : p.Perm [1,2,3,4]) :
    (∀ v : Fin 10, Set.InjOn (tableColour p) ↑((modelEdges p).filter (v ∈ ·))) ∨
    ∃ f : Fin 10 ↪ Fin 10, modelEdges p = namedPetersen.map f.sym2Map := by
  have h := List.all_eq_true.mp tableChecked p (explicit_permutation_complete p hp)
  simp only [tableCheck, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ht
  · exact Or.inr ⟨ea, tableNoA⟩
  · exact Or.inr ⟨eb, tableNoB⟩
  · exact Or.inl fun v => (Finset.card_image_iff.mp (ht v))
end H1FiveFiveStandalone.H1Prefix.FiveFive

open Finset SimpleGraph
open H1Dispatch
open H1FiveFiveStandalone.H1Prefix.FiveFive

namespace SmallFinish

theorem twoRows_tait {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hr : core_TwoActualRows G) :
    ∃ c : Sym2 V → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v) := by
  classical
  obtain ⟨S,T,hS,hT,hST,heS,heT⟩ := hr
  let c : Sym2 V → Fin 3 := fun e => if e ∈ S then (if e ∈ T then 0 else 1) else 2
  refine ⟨c, fun v => ?_⟩
  let A := S.filter (v ∈ ·)
  let B := T.filter (v ∈ ·)
  let D := G.incidenceFinset v
  have hAD : A ⊆ D := by
    change A ⊆ G.incidenceFinset v
    rw [incidenceFinset_eq_filter]
    exact filter_subset_filter _ hS
  have hBD : B ⊆ D := by
    change B ⊆ G.incidenceFinset v
    rw [incidenceFinset_eq_filter]
    exact filter_subset_filter _ hT
  have hAB : A ∪ B = D := by
    change A ∪ B = G.incidenceFinset v
    rw [incidenceFinset_eq_filter, ← hST, Finset.filter_union]
  have hD : D.card = 3 := by rw [card_incidenceFinset_eq_degree, hc]
  have hA := card_le_card hAD
  have hB := card_le_card hBD
  obtain ⟨k,hk⟩ := heS v
  obtain ⟨l,hl⟩ := heT v
  change A.card = k+k at hk
  change B.card = l+l at hl
  have hh := Finset.card_union_add_card_inter A B
  rw [hAB,hD] at hh
  rw [hD] at hA hB
  have ha : A.card = 2 := by omega
  have hb : B.card = 2 := by omega
  have hi : (A ∩ B).card = 1 := by omega
  have ha' : (A \ B).card = 1 := by rw [Finset.card_sdiff, ha, Finset.inter_comm B A, hi]
  have hb' : (B \ A).card = 1 := by rw [Finset.card_sdiff, hb, hi]
  apply Finset.card_image_iff.mp
  change (D.image c).card = D.card
  apply le_antisymm
  · exact Finset.card_image_le
  rw [hD]
  suffices D.image c = univ by rw [this]; decide
  apply Finset.eq_univ_of_forall
  intro i
  fin_cases i
  · obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [hi]; decide)
    have heA := (Finset.mem_inter.mp he).1
    have heB := (Finset.mem_inter.mp he).2
    exact Finset.mem_image.mpr ⟨e,hAD heA,by simp [c,(Finset.mem_filter.mp heA).1,(Finset.mem_filter.mp heB).1]⟩
  · obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [ha']; decide)
    have heA := (Finset.mem_sdiff.mp he).1
    have heB := (Finset.mem_sdiff.mp he).2
    have hn : e ∉ T := fun h => heB (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp heA).2⟩)
    exact Finset.mem_image.mpr ⟨e,hAD heA,by simp [c,(Finset.mem_filter.mp heA).1,hn]⟩
  · obtain ⟨e,he⟩ := Finset.card_pos.mp (by rw [hb']; decide)
    have heB := (Finset.mem_sdiff.mp he).1
    have heA := (Finset.mem_sdiff.mp he).2
    have hn : e ∉ S := fun h => heA (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp heB).2⟩)
    exact Finset.mem_image.mpr ⟨e,hBD heB,by simp [c,hn]⟩

theorem transport_tait {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin 10 ≃ Fin n) {p : List Nat}
    (hg : (modelEdges p).map f.toEmbedding.sym2Map = G.edgeFinset)
    (ht : ∀ v : Fin 10, Set.InjOn (tableColour p) ↑((modelEdges p).filter (v ∈ ·))) :
    ∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v) := by
  classical
  let c := fun z => tableColour p (f.symm.toEmbedding.sym2Map z)
  refine ⟨c,?_⟩
  intro v
  obtain ⟨u,rfl⟩ := f.surjective v
  rw [incidenceFinset_eq_filter, ← hg, H1FiveFiveStandalone.H1EdgeTransport.filter_map_edge]
  intro x hx y hy hh
  obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
  have hinv (z : FE) : f.symm.toEmbedding.sym2Map (f.toEmbedding.sym2Map z) = z := by
    induction z using Sym2.inductionOn with | hf a b => simp
  change tableColour p (f.symm.toEmbedding.sym2Map (f.toEmbedding.sym2Map x')) =
    tableColour p (f.symm.toEmbedding.sym2Map (f.toEmbedding.sym2Map y')) at hh
  rw [hinv,hinv] at hh
  rw [ht u hx' hy' hh]

theorem reduce_shapes (r : List ℕ) (hs : r.sum ≤ 10) (hr : r ∈ H1Dispatch.shapeTable) :
    r = [5,5] := by
  simp only [H1Dispatch.shapeTable,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> (try rfl) <;> simp at hs

end SmallFinish


open Finset SimpleGraph
open H1Dispatch
open H1FiveFiveStandalone.H1Prefix.FiveFive

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro n h6 hn hev G _ _ hc ht
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e :=
    fun e _ => SmallBridgeless.small_bridgeless G hc ht hn e
  obtain ⟨J,hJ,hJ2⟩ := core_instantiate_small_factor G hb hc H1ShapeProofBank.H2.main
  obtain ⟨F,m,hFG,hF,hm,hmn,hsep,had⟩ := core_cubic_factor_to_mate G hc J hJ hJ2
  obtain ⟨rs,hd,hcvr,hsort,hsum⟩ := core_sorted_factor_rings F hF
  have hsum' : (rs.map FactorRing.len).sum = n := by simpa using hsum
  have hl (p : FactorRing F) : 4 ≤ p.len :=
    core_triangle_free_factor_ring_min G F hFG ht p.walk p.cyclic
  by_cases hall : ∀ p ∈ rs, p.len%2=0
  · exact Or.inl (SmallFinish.twoRows_tait G hc
      (core_actual_all_even_factor_two_rows G F m hm hmn hsep had rs hd hcvr hF
        (fun p hp => ⟨hl p, hall p hp⟩)))
  · push_neg at hall
    obtain ⟨q,hq,hqo⟩ := hall
    have he0 : (rs.map FactorRing.len).sum % 2 = 0 := by
      rw [hsum']
      exact Nat.even_iff.mp hev
    have ho : ∃ a ∈ rs.map FactorRing.len, a % 2 = 1 :=
      ⟨q.len,List.mem_map.mpr ⟨q,hq,rfl⟩,by omega⟩
    have hpat := triangleFree_h1_shapes (rs.map FactorRing.len) (by omega) he0
      (by intro a ha; obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha; exact hl p)
      (core_min_two_odd_rings _ he0 ho) hsort
    have h55 := SmallFinish.reduce_shapes (rs.map FactorRing.len) (by omega) hpat
    obtain ⟨p,q,hr,hp5,hq5⟩ : ∃ p q : FactorRing F, rs = [p,q] ∧ p.len = 5 ∧ q.len = 5 := by
      cases rs with
      | nil => simp at h55
      | cons p rest =>
        cases rest with
        | nil => simp at h55
        | cons q rest =>
          cases rest with
          | nil =>
            have hh : p.len = 5 ∧ q.len = 5 := by simpa using h55
            exact ⟨p,q,rfl,hh.1,hh.2⟩
          | cons r rest => simp at h55
    subst rs
    have hdis : Disjoint p.verts q.verts := (List.pairwise_cons.mp hd).1 q (by simp)
    have hcov : p.verts ∪ q.verts = Set.univ := by
      ext v
      simp only [Set.mem_univ,iff_true]
      obtain ⟨r,hr,hvr⟩ := hcvr v
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inl hvr
      · exact Or.inr hvr
    obtain ⟨e,r,hperm,he⟩ := twoPentagonalComponents_normalize G F p.walk q.walk
      p.cyclic q.cyclic hp5 hq5 hdis hcov hF m hm hmn hsep had ht
    let f := reindexTwoRings e
    have hG : (modelEdges r).map f.toEmbedding.sym2Map = G.edgeFinset :=
      model_map_edges G e r hperm he
    rcases normalized_petersen_or_tait hperm with htait | ⟨j,hj⟩
    · exact Or.inl (SmallFinish.transport_tait G f hG htait)
    · refine Or.inr ⟨j.trans f.toEmbedding,?_⟩
      change G.edgeFinset = namedPetersen.map (j.trans f.toEmbedding).sym2Map
      rw [← hG,hj,Finset.map_map]
      congr 1
      ext a
      induction a using Sym2.inductionOn with
      | hf x y => rfl
