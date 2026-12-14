import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib


-- H1Disconnected

open SimpleGraph Finset
namespace H1Disconnected
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable local instance compFin (C : G.ConnectedComponent) : Fintype C := Fintype.ofFinite C
local instance compEq (C : G.ConnectedComponent) : DecidableEq C := Subtype.instDecidableEq
local instance compRel (C : G.ConnectedComponent) : DecidableRel C.toSimpleGraph.Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
noncomputable local instance : Fintype G.ConnectedComponent := Fintype.ofFinite _

def incl (C : G.ConnectedComponent) : C ↪ V := Function.Embedding.subtype _
def edgeIncl (C : G.ConnectedComponent) : Sym2 C ↪ Sym2 V := (incl G C).sym2Map

noncomputable def componentEdges (C : G.ConnectedComponent) : Finset (Sym2 V) :=
  C.toSimpleGraph.edgeFinset.map (edgeIncl G C)

theorem componentEdges_criterion (C : G.ConnectedComponent) (z : Sym2 V) :
    z ∈ componentEdges G C ↔ z ∈ G.edgeFinset ∧ ∀ v ∈ z, v ∈ C.supp := by
  constructor
  · intro hz0
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hz0
    refine ⟨?_,?_⟩
    · induction z using Sym2.ind with
      | h a b =>
        apply SimpleGraph.mem_edgeFinset.mpr
        change G.Adj a.val b.val
        rw [SimpleGraph.mem_edgeFinset] at hz
        exact hz
    · intro v hv
      change v ∈ Sym2.map (incl G C) z at hv
      obtain ⟨a,ha,rfl⟩ := Sym2.mem_map.mp hv
      exact a.property
  · rintro ⟨hz,hC⟩
    induction z using Sym2.ind with
    | h a b =>
      have ha := hC a (by simp)
      have hb := hC b (by simp)
      exact Finset.mem_map.mpr ⟨s(⟨a,ha⟩,⟨b,hb⟩),
        SimpleGraph.mem_edgeFinset.mpr (show G.Adj a b from SimpleGraph.mem_edgeFinset.mp hz), rfl⟩

theorem componentEdges_partition :
    (Finset.univ : Finset G.ConnectedComponent).biUnion (componentEdges G) = G.edgeFinset := by
  classical
  ext z
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨C,_,hz⟩
    exact ((componentEdges_criterion G C z).mp hz).1
  · intro hz
    induction z using Sym2.ind with
    | h a b =>
      refine ⟨G.connectedComponentMk a,Finset.mem_univ _,(componentEdges_criterion G _ _).mpr ⟨hz,?_⟩⟩
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl|rfl
      · rfl
      · exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (SimpleGraph.mem_edgeFinset.mp hz)).symm

theorem component_edge_sum :
    ∑ C : G.ConnectedComponent, C.toSimpleGraph.edgeFinset.card = G.edgeFinset.card := by
  classical
  have hd : (↑(Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
      (componentEdges G) := by
    intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    induction z using Sym2.ind with
    | h x y =>
      have hx : x ∈ s(x,y) := by simp
      exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex
        (((componentEdges_criterion G C s(x,y)).mp h1).2 x hx)
        (((componentEdges_criterion G D s(x,y)).mp h2).2 x hx))
  have h := Finset.card_biUnion hd
  rw [componentEdges_partition G] at h
  simpa [componentEdges] using h.symm

theorem component_vertex_lt (h : ¬G.Connected) (C : G.ConnectedComponent) :
    Fintype.card C < Fintype.card V := by
  apply Fintype.card_lt_of_injective_not_surjective (incl G C) (incl G C).injective
  intro hs
  apply h
  apply (connected_iff G).mpr
  obtain ⟨v,hv⟩ := C.nonempty_supp
  refine ⟨?_, ⟨v⟩⟩
  intro a b
  obtain ⟨x,rfl⟩ := hs a
  obtain ⟨y,rfl⟩ := hs b
  exact C.reachable_of_mem_supp x.property y.property

theorem mapped_row_even (C : G.ConnectedComponent) (s : Finset (Sym2 C))
    (hs : ∀ v : C, Even (s.filter (v ∈ ·)).card) (v : V) :
    Even ((s.map (edgeIncl G C)).filter (v ∈ ·)).card := by
  classical
  by_cases hv : v ∈ C.supp
  · let x : C := ⟨v,hv⟩
    have hmem (z : Sym2 C) : v ∈ edgeIncl G C z ↔ x ∈ z := by
      change (incl G C) x ∈ Sym2.map (incl G C) z ↔ x ∈ z
      rw [Sym2.mem_map]
      constructor
      · rintro ⟨y,hy,he⟩
        exact (incl G C).injective he ▸ hy
      · intro hz
        exact ⟨x,hz,rfl⟩
    have hEq : ((s.map (edgeIncl G C)).filter (v ∈ ·)) =
        (s.filter (x ∈ ·)).map (edgeIncl G C) := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_map]
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,hb⟩
        exact ⟨a,⟨ha,(hmem a).mp hb⟩,rfl⟩
      · rintro ⟨a,⟨ha,hb⟩,rfl⟩
        exact ⟨⟨a,ha,rfl⟩,(hmem a).mpr hb⟩
    rw [hEq,Finset.card_map]
    exact hs x
  · have hempty : ((s.map (edgeIncl G C)).filter (v ∈ ·)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨⟨a,ha,rfl⟩,hb⟩ := Finset.mem_filter.mp hz |>.imp Finset.mem_map.mp id
      change v ∈ Sym2.map (incl G C) a at hb
      obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hb
      exact hv x.property
    rw [hempty,Finset.card_empty]
    exact ⟨0,rfl⟩

def Native (ss : List (Finset (Sym2 V))) : Prop :=
  (∀ s ∈ ss, s ⊆ G.edgeFinset ∧ ∀ v, Even (s.filter (v ∈ ·)).card) ∧
  (∀ e ∈ G.edgeFinset, ∃ s ∈ ss, e ∈ s)

theorem combine_exact (ss : ∀ C : G.ConnectedComponent,List (Finset (Sym2 C)))
    (h : ∀ C, Native C.toSimpleGraph (ss C)) :
    ∃ tt : List (Finset (Sym2 V)), Native G tt ∧
      (tt.map Finset.card).sum = ∑ C : G.ConnectedComponent, ((ss C).map Finset.card).sum := by
  classical
  let L := (Finset.univ : Finset G.ConnectedComponent).toList
  let liftRows := fun C => (ss C).map fun s => s.map (edgeIncl G C)
  let tt := L.flatMap liftRows
  refine ⟨tt,⟨?_,?_⟩,?_⟩
  · intro s hs
    obtain ⟨C,hCL,hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    refine ⟨?_, mapped_row_even G C a ((h C).1 a ha).2⟩
    intro z hz
    have hm : z ∈ componentEdges G C := Finset.map_subset_map.mpr ((h C).1 a ha).1 hz
    exact ((componentEdges_criterion G C z).mp hm).1
  · intro z hz
    rw [←componentEdges_partition G,Finset.mem_biUnion] at hz
    obtain ⟨C,hC,hz⟩ := hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨s,hs,he⟩ := (h C).2 a ha
    exact ⟨s.map (edgeIncl G C),List.mem_flatMap.mpr
      ⟨C,Finset.mem_toList.mpr hC,List.mem_map.mpr ⟨s,hs,rfl⟩⟩,
      Finset.mem_map.mpr ⟨a,he,rfl⟩⟩
  · have hm (l : List G.ConnectedComponent) :
        ((l.flatMap liftRows).map Finset.card).sum =
          (l.map fun C => ((ss C).map Finset.card).sum).sum := by
      induction l with
      | nil => rfl
      | cons C l ih => simp [liftRows,List.flatMap_cons,List.map_append,List.sum_append,ih,Function.comp_def]
    rw [hm]
    simp only [L,Finset.sum_eq_multiset_sum]
    change ((List.map _ (Finset.univ : Finset G.ConnectedComponent).val.toList : List Nat) : Multiset Nat).sum = _
    rw [←Multiset.map_coe,Multiset.coe_toList]

theorem combine_budget (h : ∀ C : G.ConnectedComponent, ∃ ss,
    Native C.toSimpleGraph ss ∧ 5 * (ss.map Finset.card).sum ≤ 7 * C.toSimpleGraph.edgeFinset.card) :
    ∃ tt, Native G tt ∧ 5 * (tt.map Finset.card).sum ≤ 7 * G.edgeFinset.card := by
  classical
  choose ss ht hb using h
  obtain ⟨tt,hT,hM⟩ := combine_exact G ss ht
  refine ⟨tt,hT,?_⟩
  rw [hM,←component_edge_sum G,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun C _ => hb C

theorem component_degree (C : G.ConnectedComponent) (v : C) :
    C.toSimpleGraph.degree v = G.degree v.val := by
  let e : C.toSimpleGraph.neighborSet v ≃ G.neighborSet v.val :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val, C.mem_supp_of_adj_mem_supp v.property x.property⟩,x.property⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr e

private theorem closed_support {H : SimpleGraph V} (hle : H ≤ G) (C : G.ConnectedComponent)
    {a b : V} (p : H.Walk a b) (ha : a ∈ C.supp) :
    ∀ z ∈ p.support, z ∈ C.supp := by
  induction p with
  | nil => simpa
  | @cons a d b had q ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ha
    · exact ih (C.mem_supp_of_adj_mem_supp ha (hle had)) z hz

theorem component_bridgeless (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (C : G.ConnectedComponent) :
    ∀ e ∈ C.toSimpleGraph.edgeSet, ¬ C.toSimpleGraph.IsBridge e := by
  classical
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have had : G.Adj a.val b.val := he
    have hn := hb s(a.val,b.val) had
    rw [SimpleGraph.isBridge_iff, not_not] at hn ⊢
    obtain ⟨p⟩ := hn
    have hsup := closed_support G (SimpleGraph.deleteEdges_le _) C p a.property
    let H := (G.deleteEdges {s(a.val,b.val)}).induce C.supp
    have hle : H ≤ C.toSimpleGraph.deleteEdges {s(a,b)} := by
      intro x y hxy
      have hxy' : (G.deleteEdges {s(a.val,b.val)}).Adj x.val y.val := hxy
      rw [SimpleGraph.deleteEdges_adj] at hxy' ⊢
      refine ⟨hxy'.1,?_⟩
      intro hxyab
      apply hxy'.2
      exact congrArg (Sym2.map (incl G C)) hxyab
    have hp : H.Walk a b := p.induce C.supp hsup
    exact hp.reachable.mono hle

theorem reduce_disconnected (hdis : ¬G.Connected)
    (hcub : ∀ v, G.degree v = 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (smaller : ∀ (U : Type u) [Fintype U] [DecidableEq U]
        (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < Fintype.card V →
      (∀ v, H.degree v = 3) → (∀ e ∈ H.edgeSet, ¬ H.IsBridge e) →
      ∃ ss, Native H ss ∧ 5 * (ss.map Finset.card).sum ≤ 7 * H.edgeFinset.card) :
    ∃ tt, Native G tt ∧ 5 * (tt.map Finset.card).sum ≤ 7 * G.edgeFinset.card := by
  apply combine_budget G
  intro C
  apply smaller C C.toSimpleGraph (component_vertex_lt G hdis C)
  · intro v
    rw [component_degree G C]
    exact hcub _
  · exact component_bridgeless G hbr C

end H1Disconnected



-- H1SmallTaitCapMainGlue

namespace H1CapClosure
open SimpleGraph

theorem reachable_collapse {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ x y, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    {x y : V} (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons a b c hab p ih =>
      obtain h | h := hf a b hab
      · rw [h]
        exact ih
      · exact h.reachable.trans ih

def imageGraph {V W : Type*} (G : SimpleGraph V) (f : V → W) : SimpleGraph W where
  Adj a b := a ≠ b ∧ ∃ x y, G.Adj x y ∧ f x = a ∧ f y = b
  symm := ⟨by
    intro a b h
    obtain ⟨hne, x, y, hadj, hx, hy⟩ := h
    exact ⟨hne.symm, y, x, hadj.symm, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Contracting fibers of a vertex map preserves bridgelessness in its
    simple image graph, provided no two retained physical edges are
    identified. This condition explicitly excludes parallel-edge collapse. -/
theorem imageGraph_bridgeless {V W : Type*} (G : SimpleGraph V) (f : V → W)
    (hG : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hinj : ∀ a b x y, G.Adj a b → G.Adj x y → f a ≠ f b →
      s(f a, f b) = s(f x, f y) → s(a,b) = s(x,y)) :
    ∀ e ∈ (imageGraph G f).edgeSet, ¬ (imageGraph G f).IsBridge e := by
  intro e he
  induction e using Sym2.inductionOn with
  | hf u v =>
    obtain ⟨hne, a, b, hab, rfl, rfl⟩ := ((imageGraph G f).mem_edgeSet.mp he)
    have hreach : (G.deleteEdges {s(a,b)}).Reachable a b := by
      by_contra hn
      exact hG _ (G.mem_edgeSet.mpr hab) (SimpleGraph.isBridge_iff.mpr hn)
    apply fun h => SimpleGraph.isBridge_iff.mp h ?_
    apply reachable_collapse f _ hreach
    intro x y hxy
    have ⟨hg, hdel⟩ := SimpleGraph.deleteEdges_adj.mp hxy
    by_cases hEq : f x = f y
    · exact Or.inl hEq
    · refine Or.inr (SimpleGraph.deleteEdges_adj.mpr ⟨⟨hEq, x, y, hg, rfl, rfl⟩, ?_⟩)
      intro hed
      have he' := (Set.mem_singleton_iff.mp hed).symm
      exact hdel (Set.mem_singleton_iff.mpr (hinj a b x y hab hg hne he').symm)

end H1CapClosure


namespace H1CapClosure
open SimpleGraph

noncomputable def capMap {V : Type*} (L : Set V) (v : V) : Option L := by
  classical
  exact if h : v ∈ L then some ⟨v,h⟩ else none

theorem capMap_eq_iff {V : Type*} (L : Set V) (x y : V) :
    capMap L x = capMap L y ↔ x = y ∨ (x ∉ L ∧ y ∉ L) := by
  classical
  by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
  · simp [capMap,hx,hy,Subtype.ext_iff]
  · have h : x ≠ y := fun h => hy (h ▸ hx)
    simp [capMap,hx,hy,h]
  · have h : x ≠ y := fun h => hx (h.symm ▸ hy)
    simp [capMap,hx,hy,h]
  · simp [capMap,hx,hy]

noncomputable def capGraph {V : Type*} (G : SimpleGraph V) (L : Set V) : SimpleGraph (Option L) :=
  imageGraph G (capMap L)

theorem capGraph_bridgeless {V : Type*} (G : SimpleGraph V) (L : Set V)
    (hG : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hport : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b) :
    ∀ e ∈ (capGraph G L).edgeSet, ¬ (capGraph G L).IsBridge e := by
  apply imageGraph_bridgeless G (capMap L) hG
  have ordered (a b x y : V) (hab : G.Adj a b) (hxy : G.Adj x y)
      (hne : capMap L a ≠ capMap L b)
      (ha : capMap L a = capMap L x) (hb : capMap L b = capMap L y) :
      a = x ∧ b = y := by
    rcases (capMap_eq_iff L a x).mp ha with hax | ⟨ha, hx⟩
    · subst x
      rcases (capMap_eq_iff L b y).mp hb with hby | ⟨hb, hy⟩
      · exact ⟨rfl,hby⟩
      · have ha : a ∈ L := by
          by_contra h
          exact hne ((capMap_eq_iff L a b).mpr (Or.inr ⟨h,hb⟩))
        exact ⟨rfl, hport a ha b y hb hy hab hxy⟩
    · rcases (capMap_eq_iff L b y).mp hb with hby | ⟨hb, hy⟩
      · subst y
        have hb : b ∈ L := by
          by_contra h
          exact hne ((capMap_eq_iff L a b).mpr (Or.inr ⟨ha,h⟩))
        exact ⟨hport b hb a x ha hx hab.symm hxy.symm, rfl⟩
      · exact (hne ((capMap_eq_iff L a b).mpr (Or.inr ⟨ha,hb⟩))).elim
  intro a b x y hab hxy hne he
  rcases Sym2.eq_iff.mp he with ⟨hax,hby⟩ | ⟨hay,hbx⟩
  · obtain ⟨rfl,rfl⟩ := ordered a b x y hab hxy hne hax hby
    rfl
  · obtain ⟨rfl,rfl⟩ := ordered a b y x hab hxy.symm hne hay hbx
    exact Sym2.eq_swap

end H1CapClosure


namespace H1CapClosure
open SimpleGraph

theorem capMap_eq_some {V : Type*} (L : Set V) (x : V) (a : L) :
    capMap L x = some a ↔ x = a.val := by
  classical
  by_cases h : x ∈ L
  · simp [capMap,h,Subtype.ext_iff]
  · have hn : x ≠ a.val := fun he => h (he.symm ▸ a.property)
    simp [capMap,h,hn]

theorem capMap_eq_none {V : Type*} (L : Set V) (x : V) :
    capMap L x = none ↔ x ∉ L := by
  classical
  by_cases h : x ∈ L <;> simp [capMap,h]

theorem cap_neighbors_some {V : Type*} (G : SimpleGraph V) (L : Set V) (a : L) :
    (capGraph G L).neighborSet (some a) = capMap L '' G.neighborSet a.val := by
  ext w
  constructor
  · intro h
    change some a ≠ w ∧ ∃ x y, G.Adj x y ∧ capMap L x = some a ∧ capMap L y = w at h
    obtain ⟨-, x, y, hxy, hx, hy⟩ := h
    obtain rfl := (capMap_eq_some L x a).mp hx
    exact ⟨y,hxy,hy⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,a.val,y,hy,(capMap_eq_some L _ _).mpr rfl,rfl⟩
    intro h
    have h' := (capMap_eq_some L y a).mp h.symm
    exact hy.ne h'.symm

theorem cap_neighbors_ncard_some {V : Type*} (G : SimpleGraph V) (L : Set V) (a : L)
    (hport : ∀ v ∈ L, ∀ b c, b ∉ L → c ∉ L → G.Adj v b → G.Adj v c → b = c) :
    ((capGraph G L).neighborSet (some a)).ncard = (G.neighborSet a.val).ncard := by
  rw [cap_neighbors_some]
  apply Set.InjOn.ncard_image
  intro b hb c hc he
  rcases (capMap_eq_iff L b c).mp he with h | ⟨hbL,hcL⟩
  · exact h
  · exact hport a.val a.property b c hbL hcL hb hc

def portSet {V : Type*} (G : SimpleGraph V) (L : Set V) : Set L :=
  {a | ∃ b ∉ L, G.Adj a.val b}

theorem cap_neighbors_none {V : Type*} (G : SimpleGraph V) (L : Set V) :
    (capGraph G L).neighborSet none = some '' portSet G L := by
  ext w
  constructor
  · intro h
    change none ≠ w ∧ ∃ x y, G.Adj x y ∧ capMap L x = none ∧ capMap L y = w at h
    obtain ⟨hn,x,y,hxy,hx,hy⟩ := h
    have hxL := (capMap_eq_none L x).mp hx
    have hyL : y ∈ L := by
      by_contra h
      exact hn (((capMap_eq_none L y).mpr h).symm.trans hy)
    let a : L := ⟨y,hyL⟩
    exact ⟨a,⟨x,hxL,hxy.symm⟩,((capMap_eq_some L y a).mpr rfl).symm.trans hy⟩
  · rintro ⟨a,⟨b,hb,hab⟩,rfl⟩
    exact ⟨by simp,b,a.val,hab.symm,(capMap_eq_none L b).mpr hb,
      (capMap_eq_some L _ _).mpr rfl⟩

theorem cap_neighbors_ncard_none {V : Type*} (G : SimpleGraph V) (L : Set V) :
    ((capGraph G L).neighborSet none).ncard = (portSet G L).ncard := by
  rw [cap_neighbors_none]
  exact Set.ncard_image_of_injective _ (Option.some_injective _)

/-- Distinct terminal ports give cubic closure whenever there are three ports. -/
theorem cap_cubic {V : Type*} (G : SimpleGraph V) (L : Set V)
    (hG : ∀ a, (G.neighborSet a).ncard = 3)
    (hport : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (hcount : (portSet G L).ncard = 3) :
    ∀ a, ((capGraph G L).neighborSet a).ncard = 3 := by
  intro a
  cases a with
  | none => exact (cap_neighbors_ncard_none G L).trans hcount
  | some a => exact (cap_neighbors_ncard_some G L a hport).trans (hG a.val)

end H1CapClosure


namespace H1CapClosure
open SimpleGraph

theorem cap_order_lt {V : Type*} [Fintype V] (L : Set V) [Fintype (Option L)]
    (b c : V) (hb : b ∉ L) (hc : c ∉ L) (hne : b ≠ c) :
    Fintype.card (Option L) < Fintype.card V := by
  let lift : Option L → V := fun o => o.elim b Subtype.val
  have hl : Function.Injective lift := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        change b = y.val at he
        exact (hb (he.symm ▸ y.property)).elim
    | some x =>
      cases y with
      | none =>
        change x.val = b at he
        exact (hb (he ▸ x.property)).elim
      | some y =>
        change x.val = y.val at he
        exact congrArg some (Subtype.ext he)
  apply Fintype.card_lt_of_injective_not_surjective lift hl
  intro hs
  obtain ⟨x,hx⟩ := hs c
  cases x with
  | none => exact hne hx
  | some x =>
    change x.val = c at hx
    exact hc (hx ▸ x.property)

theorem cubic_edges_lt_of_order_lt {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : ∀ x, G.degree x = 3) (hH : ∀ x, H.degree x = 3)
    (hlt : Fintype.card W < Fintype.card V) :
    H.edgeFinset.card < G.edgeFinset.card := by
  have a : Fintype.card V * 3 = 2 * G.edgeFinset.card := by
    simpa [hG, Nat.mul_comm] using G.sum_degrees_eq_twice_card_edges
  have b : Fintype.card W * 3 = 2 * H.edgeFinset.card := by
    simpa [hH, Nat.mul_comm] using H.sum_degrees_eq_twice_card_edges
  omega

def orientedCross {V : Type*} (G : SimpleGraph V) (L : Set V) : Set (V × V) :=
  {p | p.1 ∈ L ∧ p.2 ∉ L ∧ G.Adj p.1 p.2}

def crossEdges {V : Type*} (G : SimpleGraph V) (L : Set V) : Set (Sym2 V) :=
  (fun p : V × V => s(p.1,p.2)) '' orientedCross G L

theorem cross_ncard_ports {V : Type*} (G : SimpleGraph V) (L : Set V)
    (hport : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b) :
    (crossEdges G L).ncard = (portSet G L).ncard := by
  have he : Set.InjOn (fun p : V × V => s(p.1,p.2)) (orientedCross G L) := by
    rintro ⟨a,b⟩ ha ⟨x,y⟩ hb h
    change a ∈ L ∧ b ∉ L ∧ G.Adj a b at ha
    change x ∈ L ∧ y ∉ L ∧ G.Adj x y at hb
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (hb.2.1 ha.1).elim
  have hf : Set.InjOn Prod.fst (orientedCross G L) := by
    rintro ⟨a,b⟩ ha ⟨x,y⟩ hb h
    change a = x at h
    subst x
    change a ∈ L ∧ b ∉ L ∧ G.Adj a b at ha
    change a ∈ L ∧ y ∉ L ∧ G.Adj a y at hb
    obtain rfl := hport a ha.1 b y ha.2.1 hb.2.1 ha.2.2 hb.2.2
    rfl
  have hproj : Prod.fst '' orientedCross G L = Subtype.val '' portSet G L := by
    ext a
    constructor
    · rintro ⟨⟨x,y⟩, hx, rfl⟩
      change x ∈ L ∧ y ∉ L ∧ G.Adj x y at hx
      exact ⟨⟨x,hx.1⟩,⟨y,hx.2.1,hx.2.2⟩,rfl⟩
    · rintro ⟨x,⟨y,hy,hxy⟩,rfl⟩
      exact ⟨(x.val,y),⟨x.property,hy,hxy⟩,rfl⟩
  calc
    _ = (orientedCross G L).ncard := he.ncard_image
    _ = (Prod.fst '' orientedCross G L).ncard := hf.ncard_image.symm
    _ = _ := by
      rw [hproj]
      exact Set.ncard_image_of_injective _ Subtype.val_injective

end H1CapClosure


namespace H1CapClosure
open SimpleGraph

theorem ncard_neighbor_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have h : (Set.toFinite (G.neighborSet v)).toFinset = G.neighborFinset v := by
    ext x
    simp
  rw [h, card_neighborFinset_eq_degree]

/-- The capped side of a three-edge cut with distinct inside terminals is
    an actual, smaller, bridgeless simple cubic graph. -/
theorem three_cap_valid {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableEq (Option L)]
    [DecidableRel (capGraph G L).Adj]
    (hG : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hcubic : ∀ v, G.degree v = 3)
    (hport : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (hcut : (crossEdges G L).ncard = 3)
    (b c : V) (hb : b ∉ L) (hc : c ∉ L) (hne : b ≠ c) :
    (∀ e ∈ (capGraph G L).edgeSet, ¬ (capGraph G L).IsBridge e) ∧
    (∀ v, (capGraph G L).degree v = 3) ∧
    (capGraph G L).edgeFinset.card < G.edgeFinset.card := by
  have hdeg (v : Option L) : (capGraph G L).degree v = 3 :=
    (ncard_neighbor_eq_degree (capGraph G L) v).symm.trans
      (cap_cubic G L (fun a => (ncard_neighbor_eq_degree G a).trans (hcubic a))
        hport ((cross_ncard_ports G L hport).symm.trans hcut) v)
  exact ⟨capGraph_bridgeless G L hG hport, hdeg,
    cubic_edges_lt_of_order_lt G (capGraph G L) hcubic hdeg (cap_order_lt L b c hb hc hne)⟩

end H1CapClosure



namespace H1CapClosure
open SimpleGraph Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → W)
variable [DecidableRel (imageGraph G f).Adj]

/-- Pull a binary capped edge set back, keeping precisely the physical edges
    projecting into it. Collapsed edges never enter a valid row. -/
def pullRow (S : Finset (Sym2 W)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => Sym2.map f e ∈ S

theorem pullRow_image (S : Finset (Sym2 W)) (hS : S ⊆ (imageGraph G f).edgeFinset) :
    (pullRow G f S).image (Sym2.map f) = S := by
  ext e
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp ha).2
  · intro he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have ha := SimpleGraph.mem_edgeFinset.mp (hS he)
      change x ≠ y ∧ ∃ a b, G.Adj a b ∧ f a = x ∧ f b = y at ha
      obtain ⟨_,a,b,hab,hx,hy⟩ := ha
      have heq : Sym2.map f s(a,b) = s(x,y) := by simpa only [Sym2.map_mk, hx,hy]
      exact Finset.mem_image.mpr ⟨s(a,b),Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hab, heq.symm ▸ he⟩, heq⟩

theorem pullRow_injective (S : Finset (Sym2 W)) (hS : S ⊆ (imageGraph G f).edgeFinset)
    (hinj : ∀ a b x y, G.Adj a b → G.Adj x y → f a ≠ f b →
      s(f a, f b) = s(f x, f y) → s(a,b) = s(x,y)) :
    Set.InjOn (Sym2.map f) (↑(pullRow G f S) : Set (Sym2 V)) := by
  intro e he t ht h
  induction e using Sym2.inductionOn with
  | hf a b =>
    induction t using Sym2.inductionOn with
    | hf x y =>
      have ⟨heG,heS⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      have ⟨htG,_⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      have hne : f a ≠ f b := by
        have hm := SimpleGraph.mem_edgeFinset.mp (hS heS)
        exact hm.1
      exact hinj a b x y (SimpleGraph.mem_edgeFinset.mp heG)
        (SimpleGraph.mem_edgeFinset.mp htG) hne h

theorem pullRow_card (S : Finset (Sym2 W)) (hS : S ⊆ (imageGraph G f).edgeFinset)
    (hinj : ∀ a b x y, G.Adj a b → G.Adj x y → f a ≠ f b →
      s(f a, f b) = s(f x, f y) → s(a,b) = s(x,y)) :
    (pullRow G f S).card = S.card := by
  exact (Finset.card_image_of_injOn (pullRow_injective G f S hS hinj)).symm.trans
    (congrArg Finset.card (pullRow_image G f S hS))

theorem pullRow_incidence_image (S : Finset (Sym2 W)) (hS : S ⊆ (imageGraph G f).edgeFinset)
    (v : V) (hunique : ∀ a, f a = f v → a = v) :
    ((pullRow G f S).filter (v ∈ ·)).image (Sym2.map f) = S.filter (f v ∈ ·) := by
  ext e
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, Sym2.mem_map.mpr ⟨v,hv,rfl⟩⟩
  · intro h
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp h
    have hm : e ∈ (pullRow G f S).image (Sym2.map f) := by
      rw [pullRow_image G f S hS]
      exact he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨b,hb,heq⟩ := Sym2.mem_map.mp hv
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hunique b heq ▸ hb⟩,rfl⟩

theorem pullRow_incidence_card (S : Finset (Sym2 W)) (hS : S ⊆ (imageGraph G f).edgeFinset)
    (v : V) (hunique : ∀ a, f a = f v → a = v)
    (hinj : ∀ a b x y, G.Adj a b → G.Adj x y → f a ≠ f b →
      s(f a, f b) = s(f x, f y) → s(a,b) = s(x,y)) :
    ((pullRow G f S).filter (v ∈ ·)).card = (S.filter (f v ∈ ·)).card := by
  rw [← pullRow_incidence_image G f S hS v hunique]
  have he := pullRow_injective G f S hS hinj
  exact (Finset.card_image_of_injOn (fun a ha b hb heq =>
    he (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 heq)).symm

end H1CapClosure


namespace H1CapClosure
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distinct shore terminals exclude parallel merge in the simple cap. -/
theorem capMap_retains_injective (G : SimpleGraph V) (L : Set V)
    (hport : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b) :
    ∀ a b x y, G.Adj a b → G.Adj x y → capMap L a ≠ capMap L b →
      s(capMap L a, capMap L b) = s(capMap L x, capMap L y) → s(a,b) = s(x,y) := by
  have ordered (a b x y : V) (hab : G.Adj a b) (hxy : G.Adj x y)
      (hne : capMap L a ≠ capMap L b)
      (ha : capMap L a = capMap L x) (hb : capMap L b = capMap L y) :
      a = x ∧ b = y := by
    rcases (capMap_eq_iff L a x).mp ha with hax | ⟨ha, hx⟩
    · subst x
      rcases (capMap_eq_iff L b y).mp hb with hby | ⟨hb, hy⟩
      · exact ⟨rfl,hby⟩
      · have ha : a ∈ L := by
          by_contra h
          exact hne ((capMap_eq_iff L a b).mpr (Or.inr ⟨h,hb⟩))
        exact ⟨rfl, hport a ha b y hb hy hab hxy⟩
    · rcases (capMap_eq_iff L b y).mp hb with hby | ⟨hb, hy⟩
      · subst y
        have hb : b ∈ L := by
          by_contra h
          exact hne ((capMap_eq_iff L a b).mpr (Or.inr ⟨ha,h⟩))
        exact ⟨hport b hb a x ha hx hab.symm hxy.symm, rfl⟩
      · exact (hne ((capMap_eq_iff L a b).mpr (Or.inr ⟨ha,hb⟩))).elim
  intro a b x y hab hxy hne he
  rcases Sym2.eq_iff.mp he with ⟨hax,hby⟩ | ⟨hay,hbx⟩
  · obtain ⟨rfl,rfl⟩ := ordered a b x y hab hxy hne hax hby
    rfl
  · obtain ⟨rfl,rfl⟩ := ordered a b y x hab hxy.symm hne hay hbx
    exact Sym2.eq_swap


theorem cap_pullRow_counts (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableEq (Option L)] [hi : DecidableRel (capGraph G L).Adj]
    (S : Finset (Sym2 (Option L))) (hs : S ⊆ (capGraph G L).edgeFinset)
    (hport : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b) :
    (pullRow G (capMap L) S).card = S.card ∧
      ∀ v ∈ L, ((pullRow G (capMap L) S).filter (v ∈ ·)).card =
        (S.filter (capMap L v ∈ ·)).card := by
  letI : DecidableRel (imageGraph G (capMap L)).Adj := hi
  have hinj := capMap_retains_injective G L hport
  refine ⟨pullRow_card G (capMap L) S hs hinj,?_⟩
  intro v hv
  refine pullRow_incidence_card G (capMap L) S hs v ?_ hinj
  intro a ha
  rcases (capMap_eq_iff L a v).mp ha with he | ⟨_,hn⟩
  · exact he
  · exact (hn hv).elim

end H1CapClosure


namespace H1CapClosure
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def touches (L : Set V) (e : Sym2 V) : Prop := ∃ v ∈ e, v ∈ L

theorem cap_pullRow_touches (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableEq (Option L)] [hi : DecidableRel (capGraph G L).Adj]
    (S : Finset (Sym2 (Option L))) (hs : S ⊆ (capGraph G L).edgeFinset)
    (e : Sym2 V) (he : e ∈ pullRow G (capMap L) S) : touches L e := by
  classical
  induction e using Sym2.inductionOn with
  | hf a b =>
    by_cases ha : a ∈ L
    · exact ⟨a, by simp, ha⟩
    · by_cases hb : b ∈ L
      · exact ⟨b,by simp,hb⟩
      · have hm := (Finset.mem_filter.mp he).2
        have hn := SimpleGraph.mem_edgeFinset.mp (hs hm)
        change (capGraph G L).Adj (capMap L a) (capMap L b) at hn
        rw [(capMap_eq_none L a).mpr ha,(capMap_eq_none L b).mpr hb] at hn
        exact ((capGraph G L).loopless.irrefl none hn).elim

/-- The two genuine capped rows can be glued by union on the original graph.
    Compatibility is agreement on every physical seam edge, not pointwise
    agreement of marginal probabilities. -/
theorem cap_glue_union_even (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableEq (Option L)] [DecidableRel (capGraph G L).Adj]
    [Fintype (Option (Lᶜ : Set V))] [DecidableEq (Option (Lᶜ : Set V))]
    [DecidableRel (capGraph G Lᶜ).Adj]
    (A : Finset (Sym2 (Option L))) (B : Finset (Sym2 (Option (Lᶜ : Set V))))
    (hA : A ⊆ (capGraph G L).edgeFinset) (hB : B ⊆ (capGraph G Lᶜ).edgeFinset)
    (pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (pR : ∀ v ∈ (Lᶜ : Set V), ∀ a b, a ∉ (Lᶜ : Set V) → b ∉ (Lᶜ : Set V) →
      G.Adj v a → G.Adj v b → a = b)
    (lEven : ∀ v, Even (A.filter (v ∈ ·)).card)
    (rEven : ∀ v, Even (B.filter (v ∈ ·)).card)
    (hmatch : ∀ e, touches L e → touches (Lᶜ : Set V) e →
      (e ∈ pullRow G (capMap L) A ↔ e ∈ pullRow G (capMap Lᶜ) B)) :
    ∀ v, Even (((pullRow G (capMap L) A) ∪ (pullRow G (capMap Lᶜ) B)).filter
      (v ∈ ·)).card := by
  let AL := pullRow G (capMap L) A
  let BR := pullRow G (capMap Lᶜ) B
  intro v
  by_cases hv : v ∈ L
  · have heq : ((AL ∪ BR).filter (v ∈ ·)) = AL.filter (v ∈ ·) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_union]
      refine ⟨?_,fun h => ⟨Or.inl h.1,h.2⟩⟩
      rintro ⟨ha | hb,he⟩
      · exact ⟨ha,he⟩
      · have hm := cap_pullRow_touches G Lᶜ B hB e (by simpa only [BR] using hb)
        exact ⟨(hmatch e ⟨v,he,hv⟩ hm).mpr hb,he⟩
    change Even (((AL ∪ BR).filter (v ∈ ·)).card)
    rw [heq]
    exact (cap_pullRow_counts G L A hA pL).2 v hv ▸ lEven (capMap L v)
  · have heq : ((AL ∪ BR).filter (v ∈ ·)) = BR.filter (v ∈ ·) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_union]
      refine ⟨?_,fun h => ⟨Or.inr h.1,h.2⟩⟩
      rintro ⟨ha | hb,he⟩
      · have hm := cap_pullRow_touches G L A hA e (by simpa only [AL] using ha)
        exact ⟨(hmatch e hm ⟨v,he,hv⟩).mp ha,he⟩
      · exact ⟨hb,he⟩
    change Even (((AL ∪ BR).filter (v ∈ ·)).card)
    rw [heq]
    exact (cap_pullRow_counts G Lᶜ B hB pR).2 v hv ▸ rEven (capMap Lᶜ v)

end H1CapClosure


namespace H1CapClosure
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem none_mem_capMap {L : Set V} {e : Sym2 V} :
    none ∈ Sym2.map (capMap L) e ↔ touches (Lᶜ : Set V) e := by
  rw [Sym2.mem_map]
  exact exists_congr fun v => and_congr_right fun _ => capMap_eq_none L v

theorem cap_glue_inter_card (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableEq (Option L)] [hi : DecidableRel (capGraph G L).Adj]
    [Fintype (Option (Lᶜ : Set V))] [DecidableEq (Option (Lᶜ : Set V))]
    [DecidableRel (capGraph G Lᶜ).Adj]
    (A : Finset (Sym2 (Option L))) (B : Finset (Sym2 (Option (Lᶜ : Set V))))
    (hA : A ⊆ (capGraph G L).edgeFinset) (hB : B ⊆ (capGraph G Lᶜ).edgeFinset)
    (pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (hmatch : ∀ e, touches L e → touches (Lᶜ : Set V) e →
      (e ∈ pullRow G (capMap L) A ↔ e ∈ pullRow G (capMap Lᶜ) B)) :
    ((pullRow G (capMap L) A) ∩ (pullRow G (capMap Lᶜ) B)).card =
       (A.filter (none ∈ ·)).card := by
  letI : DecidableRel (imageGraph G (capMap L)).Adj := hi
  let AL := pullRow G (capMap L) A
  let BR := pullRow G (capMap Lᶜ) B
  let f := Sym2.map (capMap L)
  have him : (AL ∩ BR).image f = A.filter (none ∈ ·) := by
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hl,hr⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).2,
        none_mem_capMap.mpr (cap_pullRow_touches G Lᶜ B hB a hr)⟩
    · intro he
      obtain ⟨heA,heRoot⟩ := Finset.mem_filter.mp he
      have hm : e ∈ AL.image f := by
        rw [pullRow_image G (capMap L) A hA]
        exact heA
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      have hTouchL := cap_pullRow_touches G L A hA a ha
      have hTouchR := none_mem_capMap.mp heRoot
      exact Finset.mem_image.mpr ⟨a,Finset.mem_inter.mpr
        ⟨ha,(hmatch a hTouchL hTouchR).mp ha⟩,rfl⟩
  have hinj := pullRow_injective G (capMap L) A hA (capMap_retains_injective G L pL)
  have hcard : ((AL ∩ BR).image f).card = (AL ∩ BR).card := by
    exact Finset.card_image_of_injOn (fun a ha b hb he =>
      hinj (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 he)
  exact hcard.symm.trans (congrArg Finset.card him)

theorem cap_glue_union_cost (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableEq (Option L)] [DecidableRel (capGraph G L).Adj]
    [Fintype (Option (Lᶜ : Set V))] [DecidableEq (Option (Lᶜ : Set V))]
    [DecidableRel (capGraph G Lᶜ).Adj]
    (A : Finset (Sym2 (Option L))) (B : Finset (Sym2 (Option (Lᶜ : Set V))))
    (hA : A ⊆ (capGraph G L).edgeFinset) (hB : B ⊆ (capGraph G Lᶜ).edgeFinset)
    (pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (pR : ∀ v ∈ (Lᶜ : Set V), ∀ a b, a ∉ (Lᶜ : Set V) → b ∉ (Lᶜ : Set V) →
      G.Adj v a → G.Adj v b → a = b)
    (hmatch : ∀ e, touches L e → touches (Lᶜ : Set V) e →
      (e ∈ pullRow G (capMap L) A ↔ e ∈ pullRow G (capMap Lᶜ) B)) :
    ((pullRow G (capMap L) A) ∪ (pullRow G (capMap Lᶜ) B)).card +
      (A.filter (none ∈ ·)).card = A.card + B.card := by
  rw [← cap_glue_inter_card G L A B hA hB pL hmatch, Finset.card_union_add_card_inter,
    (cap_pullRow_counts G L A hA pL).1, (cap_pullRow_counts G Lᶜ B hB pR).1]

end H1CapClosure


namespace H1CapClosure
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cap_image_edge_of_touch (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableRel (capGraph G L).Adj]
    (e : Sym2 V) (he : e ∈ G.edgeFinset) (hL : touches L e) :
    Sym2.map (capMap L) e ∈ (capGraph G L).edgeFinset := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hab := mem_edgeFinset.mp he
    have hne : capMap L a ≠ capMap L b := by
      intro h
      rcases (capMap_eq_iff L a b).mp h with h | ⟨ha,hb⟩
      · exact hab.ne h
      · obtain ⟨v,hv,hm⟩ := hL
        have h := Sym2.mem_iff.mp hv
        rcases h with h | h
        · exact ha (h ▸ hm)
        · exact hb (h ▸ hm)
    rw [Sym2.map_mk]
    exact mem_edgeFinset.mpr ⟨hne,a,b,hab,rfl,rfl⟩

section Families

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
variable [Fintype (Option L)] [DecidableEq (Option L)] [DecidableRel (capGraph G L).Adj]
variable [Fintype (Option (Lᶜ : Set V))] [DecidableEq (Option (Lᶜ : Set V))]
variable [DecidableRel (capGraph G Lᶜ).Adj]

abbrev CapPair (L : Set V) :=
  Finset (Sym2 (Option L)) × Finset (Sym2 (Option (Lᶜ : Set V)))

noncomputable def mergeCapPair (p : CapPair L) : Finset (Sym2 V) :=
    pullRow G (capMap L) p.1 ∪ pullRow G (capMap Lᶜ) p.2

theorem mergeCapPair_subset (p : CapPair L) : mergeCapPair G L p ⊆ G.edgeFinset := by
  intro e he
  rcases Finset.mem_union.mp he with hl | hr
  · exact (Finset.mem_filter.mp hl).1
  · exact (Finset.mem_filter.mp hr).1

theorem cap_family_cover (ps : List (CapPair L))
    (hL : ∀ e ∈ (capGraph G L).edgeFinset, ∃ p ∈ ps, e ∈ p.1)
    (hR : ∀ e ∈ (capGraph G Lᶜ).edgeFinset, ∃ p ∈ ps, e ∈ p.2) :
    ∀ e ∈ G.edgeFinset, ∃ A ∈ ps.map (mergeCapPair G L), e ∈ A := by
  intro e he
  induction e using Sym2.inductionOn with
  | hf a b =>
    by_cases ha : a ∈ L
    · have hcp := cap_image_edge_of_touch G L s(a,b) he ⟨a,by simp,ha⟩
      obtain ⟨p,hp,hm⟩ := hL _ hcp
      exact ⟨mergeCapPair G L p,List.mem_map.mpr ⟨p,hp,rfl⟩,
        Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨he,hm⟩))⟩
    · have hcp := cap_image_edge_of_touch G Lᶜ s(a,b) he ⟨a,by simp,ha⟩
      obtain ⟨p,hp,hm⟩ := hR _ hcp
      exact ⟨mergeCapPair G L p,List.mem_map.mpr ⟨p,hp,rfl⟩,
        Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨he,hm⟩))⟩

theorem cap_family_budget (ps : List (CapPair L))
    (pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (pR : ∀ v ∈ (Lᶜ : Set V), ∀ a b, a ∉ (Lᶜ : Set V) → b ∉ (Lᶜ : Set V) →
      G.Adj v a → G.Adj v b → a = b)
    (hsubL : ∀ p ∈ ps, p.1 ⊆ (capGraph G L).edgeFinset)
    (hsubR : ∀ p ∈ ps, p.2 ⊆ (capGraph G Lᶜ).edgeFinset)
    (hmatch : ∀ p ∈ ps, ∀ e, touches L e → touches (Lᶜ : Set V) e →
      (e ∈ pullRow G (capMap L) p.1 ↔ e ∈ pullRow G (capMap Lᶜ) p.2)) :
    ((ps.map (mergeCapPair G L)).map Finset.card).sum +
      (ps.map fun p => (p.1.filter (none ∈ ·)).card).sum =
      (ps.map fun p => p.1.card).sum + (ps.map fun p => p.2.card).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hP := cap_glue_union_cost G L p.1 p.2 (hsubL p (by simp)) (hsubR p (by simp))
      pL pR (hmatch p (by simp))
    have hQ := ih (fun q hq => hsubL q (List.mem_cons_of_mem _ hq))
      (fun q hq => hsubR q (List.mem_cons_of_mem _ hq))
      (fun q hq => hmatch q (List.mem_cons_of_mem _ hq))
    change (mergeCapPair G L p).card + (p.1.filter (none ∈ ·)).card =
      p.1.card + p.2.card at hP
    simp only [List.map_cons,List.sum_cons]
    omega

/-- All glued row supports and parity are physical. No cycle decomposition
    is required at this stage, and rows that do not cross the seam are allowed. -/
theorem cap_family_even_subsets (ps : List (CapPair L))
    (pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (pR : ∀ v ∈ (Lᶜ : Set V), ∀ a b, a ∉ (Lᶜ : Set V) → b ∉ (Lᶜ : Set V) →
      G.Adj v a → G.Adj v b → a = b)
    (hsubL : ∀ p ∈ ps, p.1 ⊆ (capGraph G L).edgeFinset)
    (hsubR : ∀ p ∈ ps, p.2 ⊆ (capGraph G Lᶜ).edgeFinset)
    (heL : ∀ p ∈ ps, ∀ v, Even (p.1.filter (v ∈ ·)).card)
    (heR : ∀ p ∈ ps, ∀ v, Even (p.2.filter (v ∈ ·)).card)
    (hmatch : ∀ p ∈ ps, ∀ e, touches L e → touches (Lᶜ : Set V) e →
      (e ∈ pullRow G (capMap L) p.1 ↔ e ∈ pullRow G (capMap Lᶜ) p.2)) :
    ∀ s ∈ ps.map (mergeCapPair G L), s ⊆ G.edgeFinset ∧
      ∀ v, Even (s.filter (v ∈ ·)).card := by
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  exact ⟨mergeCapPair_subset G L p,
    cap_glue_union_even G L p.1 p.2 (hsubL p hp) (hsubR p hp) pL pR
      (heL p hp) (heR p hp) (hmatch p hp)⟩

end Families
end H1CapClosure



namespace H1CapClosure
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem crossEdges_iff_physical (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Set V) (e : Sym2 V) :
    e ∈ crossEdges G L ↔ e ∈ G.edgeFinset ∧ touches L e ∧ touches Lᶜ e := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb,hab⟩,rfl⟩
    exact ⟨mem_edgeFinset.mpr hab,⟨a,by simp,ha⟩,⟨b,by simp,hb⟩⟩
  · rintro ⟨he,hL,hR⟩
    induction e using Sym2.inductionOn with
    | hf a b =>
      have hab := mem_edgeFinset.mp he
      obtain ⟨x,hx,hxL⟩ := hL
      obtain ⟨y,hy,hyR⟩ := hR
      rcases Sym2.mem_iff.mp hx with hx' | hx'
      · have ha : a ∈ L := hx' ▸ hxL
        rcases Sym2.mem_iff.mp hy with hy' | hy'
        · exact (hyR (hy'.symm ▸ ha)).elim
        · exact ⟨(a,b),⟨ha,hy' ▸ hyR,hab⟩,rfl⟩
      · have hb : b ∈ L := hx' ▸ hxL
        rcases Sym2.mem_iff.mp hy with hy' | hy'
        · exact ⟨(b,a),⟨hb,hy' ▸ hyR,hab.symm⟩,Sym2.eq_swap⟩
        · exact (hyR (hy'.symm ▸ hb)).elim

theorem three_origin_seam (G : SimpleGraph V) (L : Set V)
    (hcut : (crossEdges G L).ncard = 3) :
    ∃ seam : Fin 3 ↪ Sym2 V, ∀ e, e ∈ crossEdges G L ↔ ∃ i, seam i = e := by
  classical
  letI : Fintype (crossEdges G L) := Fintype.ofFinite _
  have hc : Fintype.card (crossEdges G L) = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcut]
  let q := (Fintype.equivFinOfCardEq hc).symm
  let seam : Fin 3 ↪ Sym2 V := ⟨fun i => (q i).val,fun _ _ h => q.injective (Subtype.ext h)⟩
  refine ⟨seam,?_⟩
  intro e
  constructor
  · intro he
    obtain ⟨i,hi⟩ := q.surjective ⟨e,he⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (q i).property

theorem capStub_exists (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableEq (Option L)] [hi : DecidableRel (capGraph G L).Adj]
    (seam : Fin 3 ↪ Sym2 V)
    (hm : ∀ e, e ∈ crossEdges G L ↔ ∃ i, seam i = e)
    (pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b) :
    ∃ stub : Fin 3 ↪ Sym2 (Option L),
      (∀ i, stub i = Sym2.map (capMap L) (seam i)) ∧
      (capGraph G L).incidenceFinset none = (univ : Finset (Fin 3)).map stub := by
  letI : DecidableRel (imageGraph G (capMap L)).Adj := hi
  have phys (i : Fin 3) := (crossEdges_iff_physical G L (seam i)).mp ((hm _).mpr ⟨i,rfl⟩)
  have img (i : Fin 3) := cap_image_edge_of_touch G L _ (phys i).1 (phys i).2.1
  let f := Sym2.map (capMap L)
  have hInj : Function.Injective (fun i => f (seam i)) := by
    intro i j h
    let A : Finset (Sym2 (Option L)) := {f (seam i)}
    have hA : A ⊆ (capGraph G L).edgeFinset := singleton_subset_iff.mpr (img i)
    have hpa : seam i ∈ pullRow G (capMap L) A :=
      Finset.mem_filter.mpr ⟨(phys i).1,Finset.mem_singleton_self _⟩
    have hpb : seam j ∈ pullRow G (capMap L) A :=
      Finset.mem_filter.mpr ⟨(phys j).1,Finset.mem_singleton.mpr h.symm⟩
    exact seam.injective (pullRow_injective G (capMap L) A hA
      (capMap_retains_injective G L pL) hpa hpb h)
  let stub : Fin 3 ↪ Sym2 (Option L) := ⟨fun i => f (seam i),hInj⟩
  refine ⟨stub, fun _ => rfl,?_⟩
  ext e
  constructor
  · intro he
    rw [incidenceFinset_eq_filter] at he
    obtain ⟨heG,heRoot⟩ := Finset.mem_filter.mp he
    let A : Finset (Sym2 (Option L)) := {e}
    have hA : A ⊆ (capGraph G L).edgeFinset := singleton_subset_iff.mpr heG
    have hr : e ∈ (pullRow G (capMap L) A).image f := by
      rw [pullRow_image G (capMap L) A hA]
      exact Finset.mem_singleton_self _
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    have hL := cap_pullRow_touches G L A hA a ha
    have hR := none_mem_capMap.mp heRoot
    obtain ⟨i,hi⟩ := (hm a).mp
      ((crossEdges_iff_physical G L a).mpr ⟨(Finset.mem_filter.mp ha).1,hL,hR⟩)
    exact Finset.mem_map.mpr ⟨i,mem_univ _,congrArg f hi⟩
  · intro he
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    rw [incidenceFinset_eq_filter]
    exact Finset.mem_filter.mpr ⟨img i,none_mem_capMap.mpr (phys i).2.2⟩

end H1CapClosure








open scoped BigOperators
namespace H1OrdinaryThreeCut
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def portProfile (stub : Fin 3 ↪ Sym2 V) (s : Finset (Sym2 V)) : Finset (Fin 3) :=
  univ.filter fun i => stub i ∈ s

omit [Fintype V] in
theorem profile_mem (stub : Fin 3 ↪ Sym2 V) (s : Finset (Sym2 V)) (i : Fin 3) :
    i ∈ portProfile stub s ↔ stub i ∈ s := by
  simp [portProfile]

theorem profile_map_incidence (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : V) (stub : Fin 3 ↪ Sym2 V)
    (hcap : G.incidenceFinset root = (univ : Finset (Fin 3)).map stub)
    (s : Finset (Sym2 V)) (hs : s ⊆ G.edgeFinset) :
    (portProfile stub s).map stub = s.filter (root ∈ ·) := by
  ext e
  constructor
  · rintro hm
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hm
    have hv : stub i ∈ (univ : Finset (Fin 3)).map stub := mem_map.mpr ⟨i, mem_univ _, rfl⟩
    rw [← hcap, incidenceFinset_eq_filter] at hv
    exact mem_filter.mpr ⟨(profile_mem stub s i).mp hi, (mem_filter.mp hv).2⟩
  · rintro he
    obtain ⟨hm,hv⟩ := mem_filter.mp he
    have hinc : e ∈ G.incidenceFinset root := by
      rw [incidenceFinset_eq_filter]
      exact mem_filter.mpr ⟨hs hm,hv⟩
    rw [hcap] at hinc
    obtain ⟨i,_,rfl⟩ := mem_map.mp hinc
    exact mem_map.mpr ⟨i,(profile_mem stub s i).mpr hm,rfl⟩

theorem profile_even (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : V) (stub : Fin 3 ↪ Sym2 V)
    (hcap : G.incidenceFinset root = (univ : Finset (Fin 3)).map stub)
    (s : Finset (Sym2 V)) (hs : s ⊆ G.edgeFinset) (he : Even (s.filter (root ∈ ·)).card) :
    Even (portProfile stub s).card := by
  rw [← profile_map_incidence G root stub hcap s hs, Finset.card_map] at he
  exact he

theorem even_profile_cases :
    ∀ P : Finset (Fin 3), Even P.card →
      P = ∅ ∨ P = {0,1} ∨ P = {0,2} ∨ P = {1,2} := by
  decide +kernel

end H1OrdinaryThreeCut


namespace H1OrdinaryThreeCut

abbrev Profile := Finset (Fin 3)

def hits (ps : List Profile) (i : Fin 3) : ℕ :=
  ps.countP fun P => decide (i ∈ P)

def turns (ps : List Profile) (T : Profile) : ℕ :=
  ps.countP fun P => decide (P = T)

theorem local_turn_histogram :
    ∀ P : Profile, Even P.card →
    (if (0 : Fin 3) ∈ P then 1 else 0) =
      (if P = {0,1} then 1 else 0) + (if P = {0,2} then 1 else 0) ∧
    (if (1 : Fin 3) ∈ P then 1 else 0) =
      (if P = {0,1} then 1 else 0) + (if P = {1,2} then 1 else 0) ∧
    (if (2 : Fin 3) ∈ P then 1 else 0) =
      (if P = {0,2} then 1 else 0) + (if P = {1,2} then 1 else 0) := by
  decide +kernel

theorem turn_histogram (ps : List Profile) (h : ∀ P ∈ ps, Even P.card) :
    hits ps 0 = turns ps {0,1} + turns ps {0,2} ∧
    hits ps 1 = turns ps {0,1} + turns ps {1,2} ∧
    hits ps 2 = turns ps {0,2} + turns ps {1,2} := by
  induction ps with
  | nil => simp [hits,turns]
  | cons P ps ih =>
    have ht := ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
    have hP := local_turn_histogram P (h P (by simp))
    simp only [hits,turns,List.countP_cons,decide_eq_true_eq] at ht ⊢
    omega

theorem hits_of_actual_rows {V : Type*} [DecidableEq V]
    (stub : Fin 3 ↪ Sym2 V) (rs : List (Finset (Sym2 V))) (i : Fin 3) :
    hits (rs.map (portProfile stub)) i =
      rs.countP (fun r => decide (stub i ∈ r)) := by
  rw [hits, List.countP_map]
  congr 1
  funext s
  change decide (i ∈ portProfile stub s) = decide (stub i ∈ s)
  rw [decide_eq_decide]
  exact profile_mem stub s i

end H1OrdinaryThreeCut


namespace H1OrdinaryThreeCut

def activeProfiles (ps : List Profile) : List Profile :=
  ps.filter fun P => decide (P ≠ ∅)

theorem hits_active (ps : List Profile) (i : Fin 3) :
    hits (activeProfiles ps) i = hits ps i := by
  rw [hits,hits,activeProfiles,List.countP_filter]
  apply List.countP_congr
  intro P _
  by_cases hi : i ∈ P
  · have hn : P ≠ ∅ := fun h => by rw [h] at hi; exact Finset.notMem_empty i hi
    simp [hi,hn]
  · simp [hi]

theorem count_eq_turns (ps : List Profile) (P : Profile) : ps.count P = turns ps P := by
  rw [List.count_eq_countP,turns]
  apply List.countP_congr
  intro T _
  simp

theorem turns_zero (ps : List Profile) (P : Profile) (h : ∀ T ∈ ps, T ≠ P) :
    turns ps P = 0 := by
  rw [turns, List.countP_eq_zero]
  intro T ht
  simpa using h T ht

theorem same_traffic_same_turns (ps qs : List Profile)
    (hp : ∀ P ∈ ps, Even P.card) (hq : ∀ P ∈ qs, Even P.card)
    (hh : ∀ i : Fin 3, hits ps i = hits qs i) :
    (activeProfiles ps).Perm (activeProfiles qs) := by
  let P := activeProfiles ps
  let Q := activeProfiles qs
  change P.Perm Q
  have ep : ∀ S ∈ P, Even S.card := fun S hs => hp S (List.mem_filter.mp hs).1
  have eq : ∀ S ∈ Q, Even S.card := fun S hs => hq S (List.mem_filter.mp hs).1
  have na : ∀ S ∈ P, S ≠ ∅ := fun S hs => of_decide_eq_true (List.mem_filter.mp hs).2
  have nb : ∀ S ∈ Q, S ≠ ∅ := fun S hs => of_decide_eq_true (List.mem_filter.mp hs).2
  have h' (i : Fin 3) : hits P i = hits Q i :=
    (hits_active ps i).trans ((hh i).trans (hits_active qs i).symm)
  have ⟨p0,p1,p2⟩ := turn_histogram P ep
  have ⟨q0,q1,q2⟩ := turn_histogram Q eq
  have t0 := h' 0
  have t1 := h' 1
  have t2 := h' 2
  apply List.perm_iff_count.mpr
  intro S
  rw [count_eq_turns,count_eq_turns]
  by_cases he : Even S.card
  · rcases even_profile_cases S he with rfl | rfl | rfl | rfl
    · rw [turns_zero P _ na, turns_zero Q _ nb]
    · omega
    · omega
    · omega
  · have hp' : ∀ T ∈ P, T ≠ S := by
      intro T ht e
      exact he (e ▸ ep T ht)
    have hq' : ∀ T ∈ Q, T ≠ S := by
      intro T ht e
      exact he (e ▸ eq T ht)
    rw [turns_zero P _ hp',turns_zero Q _ hq']

end H1OrdinaryThreeCut


namespace H1CapClosure
open SimpleGraph Finset H1OrdinaryThreeCut

theorem crossEdges_compl_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V) :
    crossEdges G Lᶜ = crossEdges G L := by
  ext e
  rw [crossEdges_iff_physical G Lᶜ, crossEdges_iff_physical G L]
  simp only [compl_compl]
  tauto

theorem cap_pair_profile_match {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [DecidableEq (Option L)] [DecidableEq (Option (Lᶜ : Set V))]
    (seam : Fin 3 ↪ Sym2 V) (stL : Fin 3 ↪ Sym2 (Option L))
    (stR : Fin 3 ↪ Sym2 (Option (Lᶜ : Set V)))
    (hm : ∀ e, e ∈ crossEdges G L ↔ ∃ i, seam i = e)
    (mapL : ∀ i, stL i = Sym2.map (capMap L) (seam i))
    (mapR : ∀ i, stR i = Sym2.map (capMap Lᶜ) (seam i))
    (A : Finset (Sym2 (Option L))) (B : Finset (Sym2 (Option (Lᶜ : Set V))))
    (hd : portProfile stL A = portProfile stR B) :
    ∀ e, touches L e → touches (Lᶜ : Set V) e →
      (e ∈ pullRow G (capMap L) A ↔ e ∈ pullRow G (capMap Lᶜ) B) := by
  intro e hL hR
  by_cases he : e ∈ G.edgeFinset
  · obtain ⟨i,rfl⟩ := (hm e).mp ((crossEdges_iff_physical G L e).mpr ⟨he,hL,hR⟩)
    simp only [pullRow,Finset.mem_filter,he,true_and,← mapL i,← mapR i]
    rw [← profile_mem stL A i,← profile_mem stR B i,hd]
  · simp [pullRow,he]

end H1CapClosure


namespace H1OrdinaryThreeCut

/-- Pair the nonempty cap-crossing members by their turn labels, without
    imposing any condition on how much private-only cover each side uses. -/
theorem align_profiles {A B P : Type*} (tagL : A → P) (tagR : B → P)
    (xs : List A) (ys : List B) (h : (xs.map tagL).Perm (ys.map tagR)) :
    ∃ paired : List (A × B),
      (paired.map Prod.fst).Perm xs ∧ (paired.map Prod.snd).Perm ys ∧
      ∀ ab ∈ paired, tagL ab.1 = tagR ab.2 := by
  induction xs generalizing ys with
  | nil =>
    have hlen : ys.length = 0 := by simpa using h.length_eq.symm
    have hy := List.length_eq_zero_iff.mp hlen
    exact ⟨[], List.Perm.nil, by simp [hy], by simp⟩
  | cons a xs ih =>
    have hm : tagL a ∈ ys.map tagR := h.mem_iff.mp (by simp)
    obtain ⟨b,hb,hlabel⟩ := List.mem_map.mp hm
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem hb
    have hpr : (pre ++ b :: post).Perm (b :: (pre ++ post)) := List.perm_middle
    have ht : (tagL a :: xs.map tagL).Perm (tagL a :: (pre ++ post).map tagR) := by
      simpa only [List.map_cons,hlabel] using h.trans (hpr.map tagR)
    obtain ⟨t,hL,hR,hh⟩ := ih (pre ++ post) ((List.perm_cons _).mp ht)
    refine ⟨(a,b)::t, (hL.cons a), (hR.cons b).trans hpr.symm, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hlabel.symm
    · exact hh _ hx

end H1OrdinaryThreeCut



namespace H1OrdinaryThreeCut

/-- Match nonempty cap turns, and preserve all private members using a
    none placeholder on the opposite side. Both lists remain exact up to
    permutation, including repetitions. -/
theorem align_profiles_with_private {A B P : Type*}
    (tagL : A → Option P) (tagR : B → Option P)
    (xs : List A) (ys : List B)
    (h : ((xs.filter (fun a => (tagL a).isSome)).map tagL).Perm
         ((ys.filter (fun b => (tagR b).isSome)).map tagR)) :
    ∃ paired : List (Option A × Option B),
      (paired.filterMap Prod.fst).Perm xs ∧ (paired.filterMap Prod.snd).Perm ys ∧
      ∀ ab ∈ paired, ab.1.bind tagL = ab.2.bind tagR := by
  let xpriv := xs.filter (fun a => !(tagL a).isSome)
  let ypriv := ys.filter (fun b => !(tagR b).isSome)
  obtain ⟨paired,hL,hR,hmatch⟩ := align_profiles tagL tagR _ _ h
  let both : List (Option A × Option B) := paired.map fun ab => (some ab.1,some ab.2)
  let left : List (Option A × Option B) := xpriv.map fun a => (some a,none)
  let right : List (Option A × Option B) := ypriv.map fun b => (none,some b)
  refine ⟨both ++ left ++ right, ?_, ?_, ?_⟩
  · have eq : ((both ++ left ++ right).filterMap Prod.fst) = paired.map Prod.fst ++ xpriv := by
      simp [both,left,right,List.filterMap_map,List.filterMap_append]
    rw [eq]
    exact (hL.append_right _).trans (List.filter_append_perm _ _)
  · have eq : ((both ++ left ++ right).filterMap Prod.snd) = paired.map Prod.snd ++ ypriv := by
      simp [both,left,right,List.filterMap_map,List.filterMap_append]
    rw [eq]
    exact (hR.append_right _).trans (List.filter_append_perm _ _)
  · intro ab hab
    have hm : ab ∈ both ∨ ab ∈ left ∨ ab ∈ right := by
      rcases List.mem_append.mp hab with h | h
      · exact (List.mem_append.mp h).imp id Or.inl
      · exact Or.inr (Or.inr h)
    rcases hm with h | h | h
    · obtain ⟨xy,hxy,rfl⟩ := List.mem_map.mp h
      exact hmatch xy hxy
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      have hn := (List.mem_filter.mp hx).2
      change (!(tagL x).isSome) = true at hn
      change tagL x = none
      cases h : tagL x <;> simp [h] at hn ⊢
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      have hn := (List.mem_filter.mp hy).2
      change (!(tagR y).isSome) = true at hn
      change none = tagR y
      cases h : tagR y <;> simp [h] at hn ⊢

end H1OrdinaryThreeCut




namespace H1OrdinaryThreeCut
open Finset

def nonemptyTag (P : Profile) : Option Profile := if P = ∅ then none else some P

theorem nonemptyTag_isSome (P : Profile) : (nonemptyTag P).isSome = decide (P ≠ ∅) := by
  by_cases h : P = ∅ <;> simp [nonemptyTag,h]

theorem nonemptyTag_get (P : Profile) : (nonemptyTag P).getD ∅ = P := by
  by_cases h : P = ∅ <;> simp [nonemptyTag,h]

theorem nonemptyTag_rows {A B : Type*} (p : A → Profile) (q : B → Profile)
    (xs : List A) (ys : List B)
    (h : (activeProfiles (xs.map p)).Perm (activeProfiles (ys.map q))) :
    ∃ paired : List (Option A × Option B),
      (paired.filterMap Prod.fst).Perm xs ∧ (paired.filterMap Prod.snd).Perm ys ∧
      ∀ ab ∈ paired, ab.1.bind (nonemptyTag ∘ p) = ab.2.bind (nonemptyTag ∘ q) := by
  apply align_profiles_with_private (nonemptyTag ∘ p) (nonemptyTag ∘ q) xs ys
  simpa only [activeProfiles,List.filter_map,List.map_map, Function.comp_def, nonemptyTag_isSome]
    using h.map nonemptyTag

theorem fill_profiles {A B : Type*} (p : A → Profile) (q : B → Profile)
    (a₀ : A) (b₀ : B) (hp : p a₀ = ∅) (hq : q b₀ = ∅)
    (ab : Option A × Option B)
    (h : ab.1.bind (nonemptyTag ∘ p) = ab.2.bind (nonemptyTag ∘ q)) :
    p (ab.1.getD a₀) = q (ab.2.getD b₀) := by
  have hh := congrArg (fun z : Option Profile => z.getD ∅) h
  rcases ab with ⟨a,b⟩
  cases a <;> cases b <;> simpa [hp,hq,nonemptyTag_get] using hh

theorem sum_fill {A : Type*} (xs : List (Option A)) (a₀ : A) (f : A → ℕ)
    (h₀ : f a₀ = 0) : (xs.map fun a => f (a.getD a₀)).sum = ((xs.filterMap id).map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [h₀,ih]

end H1OrdinaryThreeCut

namespace H1CapClosure
open SimpleGraph Finset H1OrdinaryThreeCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
variable [Fintype (Option L)] [DecidableEq (Option L)] [DecidableRel (capGraph G L).Adj]
variable [Fintype (Option (Lᶜ : Set V))] [DecidableEq (Option (Lᶜ : Set V))]
variable [DecidableRel (capGraph G Lᶜ).Adj]

abbrev RowAt (L : Set V) := Finset (Sym2 (Option L))

theorem from_same_cap_traffic
    (q : (crossEdges G L).ncard = 3)
    (pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (pR : ∀ v ∈ (Lᶜ : Set V), ∀ a b, a ∉ (Lᶜ : Set V) → b ∉ (Lᶜ : Set V) →
      G.Adj v a → G.Adj v b → a = b)
    (xs : List (RowAt L)) (ys : List (RowAt Lᶜ))
    (hx : ∀ A ∈ xs, A ⊆ (capGraph G L).edgeFinset ∧ ∀ v, Even (A.filter (v ∈ ·)).card)
    (hy : ∀ B ∈ ys, B ⊆ (capGraph G Lᶜ).edgeFinset ∧ ∀ v, Even (B.filter (v ∈ ·)).card)
    (cx : ∀ e ∈ (capGraph G L).edgeFinset, ∃ A ∈ xs, e ∈ A)
    (cy : ∀ e ∈ (capGraph G Lᶜ).edgeFinset, ∃ B ∈ ys, e ∈ B)
    (same : ∀ e ∈ crossEdges G L,
      xs.countP (fun A => decide (Sym2.map (capMap L) e ∈ A)) =
      ys.countP (fun B => decide (Sym2.map (capMap Lᶜ) e ∈ B))) :
    ∃ rs : List (Finset (Sym2 V)),
      (∀ A ∈ rs, A ⊆ G.edgeFinset ∧ ∀ v, Even (A.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ A ∈ rs, e ∈ A) ∧
      (rs.map Finset.card).sum + (xs.map fun A => (A.filter (none ∈ ·)).card).sum =
        (xs.map Finset.card).sum + (ys.map Finset.card).sum := by
  obtain ⟨s,hs⟩ := three_origin_seam G L q
  obtain ⟨stL,mapL,incL⟩ := capStub_exists G L s hs pL
  have hsr : ∀ e, e ∈ crossEdges G Lᶜ ↔ ∃ i, s i = e := by
    intro e
    rw [crossEdges_compl_eq]
    exact hs e
  obtain ⟨stR,mapR,incR⟩ := capStub_exists G Lᶜ s hsr pR
  let tagL := portProfile stL
  let tagR := portProfile stR
  have ex : ∀ P ∈ xs.map tagL, Even P.card := by
    intro P hP
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hP
    exact profile_even _ _ _ incL A (hx A hA).1 ((hx A hA).2 none)
  have ey : ∀ P ∈ ys.map tagR, Even P.card := by
    intro P hP
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hP
    exact profile_even _ _ _ incR A (hy A hA).1 ((hy A hA).2 none)
  have ht : ∀ i : Fin 3, hits (xs.map tagL) i = hits (ys.map tagR) i := by
    intro i
    dsimp [tagL,tagR]
    rw [hits_of_actual_rows, hits_of_actual_rows,mapL,mapR]
    exact same _ ((hs _).mpr ⟨i,rfl⟩)
  obtain ⟨opts, ox, oy, om⟩ :=
    nonemptyTag_rows tagL tagR xs ys (same_traffic_same_turns _ _ ex ey ht)
  let fill : Option (RowAt L) × Option (RowAt Lᶜ) → CapPair L :=
    fun z => (z.1.getD ∅, z.2.getD ∅)
  let ps := opts.map fill
  have lx : ∀ z ∈ opts, z.1.getD ∅ ⊆ (capGraph G L).edgeFinset ∧
      ∀ v, Even (((z.1.getD ∅).filter (v ∈ ·)).card) := by
    intro z hz
    cases he : z.1 with
    | none => simp [he]
    | some a =>
      have mem : a ∈ opts.filterMap Prod.fst := List.mem_filterMap.mpr ⟨z,hz,he⟩
      simpa [he] using hx a (ox.mem_iff.mp mem)
  have ly : ∀ z ∈ opts, z.2.getD ∅ ⊆ (capGraph G Lᶜ).edgeFinset ∧
      ∀ v, Even (((z.2.getD ∅).filter (v ∈ ·)).card) := by
    intro z hz
    cases he : z.2 with
    | none => simp [he]
    | some a =>
      have mem : a ∈ opts.filterMap Prod.snd := List.mem_filterMap.mpr ⟨z,hz,he⟩
      simpa [he] using hy a (oy.mem_iff.mp mem)
  have mm : ∀ z ∈ ps, ∀ e, touches L e → touches (Lᶜ : Set V) e →
      (e ∈ pullRow G (capMap L) z.1 ↔ e ∈ pullRow G (capMap Lᶜ) z.2) := by
    intro z hz
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hz
    apply cap_pair_profile_match G L s stL stR hs mapL mapR
    exact fill_profiles tagL tagR ∅ ∅ (by simp [tagL,portProfile])
      (by simp [tagR,portProfile]) o (om o ho)
  have sL : ∀ z ∈ ps, z.1 ⊆ (capGraph G L).edgeFinset := by
    intro z hz
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hz
    exact (lx o ho).1
  have sR : ∀ z ∈ ps, z.2 ⊆ (capGraph G Lᶜ).edgeFinset := by
    intro z hz
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hz
    exact (ly o ho).1
  have cL : ∀ e ∈ (capGraph G L).edgeFinset, ∃ z ∈ ps, e ∈ z.1 := by
    intro e he
    obtain ⟨a,ha,h⟩ := cx e he
    obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp (ox.mem_iff.mpr ha)
    exact ⟨fill z,List.mem_map.mpr ⟨z,hz,rfl⟩,by simpa [fill,hz'] using h⟩
  have cR : ∀ e ∈ (capGraph G Lᶜ).edgeFinset, ∃ z ∈ ps, e ∈ z.2 := by
    intro e he
    obtain ⟨a,ha,h⟩ := cy e he
    obtain ⟨z,hz,hz'⟩ := List.mem_filterMap.mp (oy.mem_iff.mpr ha)
    exact ⟨fill z,List.mem_map.mpr ⟨z,hz,rfl⟩,by simpa [fill,hz'] using h⟩
  have costL (f : RowAt L → ℕ) (hf : f ∅ = 0) :
      (ps.map fun z => f z.1).sum = (xs.map f).sum := by
    have hs := sum_fill (opts.map Prod.fst) ∅ f hf
    simp only [List.map_map,List.filterMap_map,Function.comp_apply,id_eq] at hs
    simpa [ps,fill,List.map_map,Function.comp_def] using hs.trans (ox.map f).sum_eq
  have costR (f : RowAt Lᶜ → ℕ) (hf : f ∅ = 0) :
      (ps.map fun z => f z.2).sum = (ys.map f).sum := by
    have hs := sum_fill (opts.map Prod.snd) ∅ f hf
    simp only [List.map_map,List.filterMap_map,Function.comp_apply,id_eq] at hs
    simpa [ps,fill,List.map_map,Function.comp_def] using hs.trans (oy.map f).sum_eq
  refine ⟨ps.map (mergeCapPair G L), cap_family_even_subsets G L ps pL pR sL sR ?_ ?_ mm,
    cap_family_cover G L ps cL cR, ?_⟩
  · intro z hz
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hz
    exact (lx o ho).2
  · intro z hz
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hz
    exact (ly o ho).2
  · have h := cap_family_budget G L ps pL pR sL sR mm
    rw [costL (fun A => (A.filter (none ∈ ·)).card) (by simp),
      costL Finset.card (by simp),costR Finset.card (by simp)] at h
    exact h

end H1CapClosure

namespace H1OrdinaryThreeCut
open Finset

theorem card_profile_three : ∀ P : Profile,
    P.card = (if (0 : Fin 3) ∈ P then 1 else 0) +
      (if (1 : Fin 3) ∈ P then 1 else 0) +
      (if (2 : Fin 3) ∈ P then 1 else 0) := by decide +kernel

theorem sum_profile_card (ps : List Profile) :
    (ps.map Finset.card).sum = hits ps 0 + hits ps 1 + hits ps 2 := by
  induction ps with
  | nil => simp [hits]
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,hits,List.countP_cons,decide_eq_true_eq] at ih ⊢
    have h := card_profile_three p
    omega

end H1OrdinaryThreeCut

namespace H1OrdinaryThreeCut
open SimpleGraph Finset

theorem sum_actual_root_traffic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : V) (stub : Fin 3 ↪ Sym2 V)
    (hcap : G.incidenceFinset root = (univ : Finset (Fin 3)).map stub)
    (rs : List (Finset (Sym2 V))) (hs : ∀ A ∈ rs, A ⊆ G.edgeFinset) :
    (rs.map fun A => (A.filter (root ∈ ·)).card).sum =
      rs.countP (fun A => decide (stub 0 ∈ A)) +
      rs.countP (fun A => decide (stub 1 ∈ A)) +
      rs.countP (fun A => decide (stub 2 ∈ A)) := by
  have hc : (rs.map fun A => (A.filter (root ∈ ·)).card) =
      (rs.map (portProfile stub)).map Finset.card := by
    rw [List.map_map]
    apply List.map_congr_left
    intro A hA
    rw [← profile_map_incidence G root stub hcap A (hs A hA),Finset.card_map]
    rfl
  rw [hc, sum_profile_card, hits_of_actual_rows, hits_of_actual_rows, hits_of_actual_rows]

end H1OrdinaryThreeCut

namespace H1CapClosure
open SimpleGraph

theorem cap_connected {V : Type*} (G : SimpleGraph V) (L : Set V) 
    (hG : G.Connected) (hout : ∃ x, x ∉ L) : (capGraph G L).Connected := by
  have surj : Function.Surjective (capMap L) := by
    intro x
    cases x with
    | none =>
      obtain ⟨v,hv⟩ := hout
      exact ⟨v,(capMap_eq_none L v).2 hv⟩
    | some a => exact ⟨a,(capMap_eq_some L a a).2 rfl⟩
  refine { preconnected := ?_, nonempty := ⟨none⟩ }
  intro a b
  obtain ⟨x,rfl⟩ := surj a
  obtain ⟨y,rfl⟩ := surj b
  apply reachable_collapse (capMap L) _ (hG.preconnected x y)
  intro x y hadj
  by_cases he : capMap L x = capMap L y
  · exact Or.inl he
  · exact Or.inr ⟨he,x,y,hadj,rfl,rfl⟩

theorem cap_triangles_use_root {V : Type*} (G : SimpleGraph V) (L : Set V)
    (ht : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ∀ a b c, (capGraph G L).Adj a b → (capGraph G L).Adj b c →
      (capGraph G L).Adj c a → a = none ∨ b = none ∨ c = none := by
  have he (a b : L) (h : (capGraph G L).Adj (some a) (some b)) : G.Adj a b := by
    obtain ⟨_,x,y,hg,hx,hy⟩ := h
    rw [(capMap_eq_some L x a).1 hx,(capMap_eq_some L y b).1 hy] at hg
    exact hg
  intro a b c hab hbc hca
  cases a <;> cases b <;> cases c <;> simp
  exact ht _ _ _ (he _ _ hab) (he _ _ hbc) (he _ _ hca)

end H1CapClosure


-- H1TwoWireSource
namespace H1TwoWire
open SimpleGraph H1CapClosure
open scoped Classical

structure Boundary {V : Type*} (G : SimpleGraph V) (S : Set V) where
  a : S
  b : S
  u : V
  v : V
  hu : u∉S
  hv : v∉S
  ab : a≠b
  uv : u≠v
  au : G.Adj a u
  bv : G.Adj b v
  cross : ∀ x∈S, ∀ y∉S, G.Adj x y →
    (x=a.val ∧ y=u) ∨ (x=b.val ∧ y=v)

variable {V : Type*} {G : SimpleGraph V} {S : Set V}
def Boundary.compl (C : Boundary G S) : Boundary G Sᶜ := by
  refine ⟨⟨C.u,C.hu⟩,⟨C.v,C.hv⟩,C.a,C.b,?_,?_,?_,?_,C.au.symm,C.bv.symm,?_⟩
  · exact fun h => h C.a.property
  · exact fun h => h C.b.property
  · exact fun e => C.uv (congrArg Subtype.val e)
  · exact fun e => C.ab (Subtype.ext e)
  · intro x hx y hy h
    have hy' : y∈S := not_not.mp hy
    exact (C.cross y hy' x hx h.symm).imp (fun t => ⟨t.2,t.1⟩) (fun t => ⟨t.2,t.1⟩)

theorem Boundary.portUnique (C : Boundary G S) :
    ∀ x∈S, ∀ y z, y∉S → z∉S → G.Adj x y → G.Adj x z → y=z := by
  intro x hx y z hy hz hxy hxz
  rcases C.cross x hx y hy hxy with ⟨h₁,rfl⟩|⟨h₁,rfl⟩ <;>
    rcases C.cross x hx z hz hxz with ⟨h₂,rfl⟩|⟨h₂,rfl⟩
  · rfl
  · exact (C.ab (Subtype.ext (h₁.symm.trans h₂))).elim
  · exact (C.ab (Subtype.ext (h₂.symm.trans h₁))).elim
  · rfl

noncomputable def collapse (C : Boundary G S) (x : V) : S := by
  classical
  exact if h : x∈S then ⟨x,h⟩ else C.a

theorem collapse_in (C : Boundary G S) (x : S) : collapse C x.val=x := by
  classical
  simp [collapse,x.property]
theorem collapse_out (C : Boundary G S) {x : V} (hx : x∉S) : collapse C x=C.a := by
  classical
  simp [collapse,hx]

noncomputable def wireGraph (C : Boundary G S) : SimpleGraph S := imageGraph G (collapse C)

private theorem retained (C : Boundary G S) {x y : V} (h : G.Adj x y)
    (hne : collapse C x≠collapse C y) :
    (x∈S ∧ y∈S) ∨
    (x=C.b.val ∧ y=C.v) ∨ (x=C.v ∧ y=C.b.val) := by
  by_cases hx : x∈S <;> by_cases hy : y∈S
  · exact Or.inl ⟨hx,hy⟩
  · rcases C.cross x hx y hy h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,collapse_in,collapse_out C hy] at hne
      contradiction
    · exact Or.inr (Or.inl ⟨h₁,h₂⟩)
  · rcases C.cross y hy x hx h.symm with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,collapse_in,collapse_out C hx] at hne
      contradiction
    · exact Or.inr (Or.inr ⟨h₂,h₁⟩)
  · rw [collapse_out C hx,collapse_out C hy] at hne
    contradiction

private theorem wireOr (C : Boundary G S) {x y : V} (h : G.Adj x y)
    (hne : collapse C x≠collapse C y) :
    (x∈S ∧ y∈S) ∨
    (s(x,y)=s(C.b.val,C.v) ∧ s(collapse C x,collapse C y)=s(C.a,C.b)) := by
  rcases retained C h hne with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl,by rw [collapse_in,collapse_out C C.hv]; exact Sym2.eq_swap⟩
  · exact Or.inr ⟨Sym2.eq_swap,by rw [collapse_in,collapse_out C C.hv]⟩

theorem wire_adj (C : Boundary G S) (a b : S) :
    (wireGraph C).Adj a b ↔ G.Adj a b ∨ (a=C.a ∧ b=C.b) ∨ (a=C.b ∧ b=C.a) := by
  constructor
  · rintro ⟨hne,x,y,h,rfl,rfl⟩
    rcases retained C h hne with ⟨hx,hy⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (by rw [show collapse C x=⟨x,hx⟩ from collapse_in C ⟨x,hx⟩,
          show collapse C y=⟨y,hy⟩ from collapse_in C ⟨y,hy⟩]; exact h)
    · exact Or.inr (Or.inr ⟨collapse_in C _,collapse_out C C.hv⟩)
    · exact Or.inr (Or.inl ⟨collapse_out C C.hv,collapse_in C _⟩)
  · rintro (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨fun e => h.ne (congrArg Subtype.val e),a,b,h,collapse_in C _,collapse_in C _⟩
    · exact ⟨C.ab,C.v,C.b,C.bv.symm,collapse_out C C.hv,collapse_in C _⟩
    · exact ⟨C.ab.symm,C.b,C.v,C.bv,collapse_in C _,collapse_out C C.hv⟩

private theorem distinct_kept (C : Boundary G S) (hgap : ¬G.Adj C.a C.b) :
    ∀ x y z t, G.Adj x y → G.Adj z t → collapse C x≠collapse C y →
      s(collapse C x,collapse C y)=s(collapse C z,collapse C t) → s(x,y)=s(z,t) := by
  intro x y z t hxy hzt hne hE
  have hne' : collapse C z≠collapse C t := by
    intro e
    rcases Sym2.eq_iff.mp hE with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact hne (h₁.trans (e.trans h₂.symm))
    · exact hne (h₁.trans (e.symm.trans h₂.symm))
  rcases wireOr C hxy hne with ⟨hx,hy⟩|⟨h₁,h₂⟩ <;>
    rcases wireOr C hzt hne' with ⟨hz,ht⟩|⟨h₃,h₄⟩
  · have e := congrArg (Sym2.map Subtype.val) hE
    rw [Sym2.map_pair_eq,Sym2.map_pair_eq] at e
    simpa only [(show collapse C x=⟨x,hx⟩ from collapse_in C ⟨x,hx⟩),
      (show collapse C y=⟨y,hy⟩ from collapse_in C ⟨y,hy⟩),
      (show collapse C z=⟨z,hz⟩ from collapse_in C ⟨z,hz⟩),
      (show collapse C t=⟨t,ht⟩ from collapse_in C ⟨t,ht⟩)] using e
  · have e := hE.trans h₄
    rw [show collapse C x=⟨x,hx⟩ from collapse_in C ⟨x,hx⟩,show collapse C y=⟨y,hy⟩ from collapse_in C ⟨y,hy⟩] at e
    rcases Sym2.eq_iff.mp e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact (hgap (by simpa only [←congrArg Subtype.val h₁,←congrArg Subtype.val h₂] using hxy)).elim
    · exact (hgap (by simpa only [←congrArg Subtype.val h₁,←congrArg Subtype.val h₂] using hxy.symm)).elim
  · have e := hE.symm.trans h₂
    rw [show collapse C z=⟨z,hz⟩ from collapse_in C ⟨z,hz⟩,show collapse C t=⟨t,ht⟩ from collapse_in C ⟨t,ht⟩] at e
    rcases Sym2.eq_iff.mp e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact (hgap (by simpa only [←congrArg Subtype.val h₁,←congrArg Subtype.val h₂] using hzt)).elim
    · exact (hgap (by simpa only [←congrArg Subtype.val h₁,←congrArg Subtype.val h₂] using hzt.symm)).elim
  · exact h₁.trans h₃.symm

theorem wire_bridgeless (C : Boundary G S) (hgap : ¬G.Adj C.a C.b)
    (hG : ∀ e∈G.edgeSet, ¬G.IsBridge e) :
    ∀ e∈(wireGraph C).edgeSet, ¬(wireGraph C).IsBridge e :=
  imageGraph_bridgeless G (collapse C) hG (distinct_kept C hgap)

theorem wire_smaller [Fintype V] [Fintype S] (C : Boundary G S) :
    Fintype.card S < Fintype.card V :=
  Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    (fun h => by obtain ⟨x,hx⟩ := h C.u; exact C.hu (hx ▸ x.property))

theorem wire_connected (C : Boundary G S) (hG : G.Connected) : (wireGraph C).Connected := by
  haveI : Nonempty S := ⟨C.a⟩
  refine ⟨fun a b => ?_⟩
  have h := reachable_collapse (collapse C)
    (fun x y h => if e : collapse C x=collapse C y then Or.inl e else
      Or.inr (show (wireGraph C).Adj (collapse C x) (collapse C y) from ⟨e,x,y,h,rfl,rfl⟩))
    (hG a.val b.val)
  rwa [collapse_in,collapse_in] at h

noncomputable def neighborSwap (C : Boundary G S) (x : S) (y : V) : S := by
  classical
  exact if h : y∈S then ⟨y,h⟩ else if x=C.a then C.b else C.a

private theorem neighborSwap_in (C : Boundary G S) (x y : S) :
    neighborSwap C x y.val=y := by
  classical
  simp [neighborSwap,y.property]
private theorem neighborSwap_out (C : Boundary G S) (x : S) (y : V) (h : y∉S) :
    neighborSwap C x y=(if x=C.a then C.b else C.a) := by
  classical
  simp [neighborSwap,h]

theorem wire_neighbor_image (C : Boundary G S) (x : S) :
    (wireGraph C).neighborSet x = neighborSwap C x '' G.neighborSet x.val := by
  classical
  ext y
  constructor
  · intro h
    rcases (wire_adj C x y).mp h with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨y.val,h,neighborSwap_in C x y⟩
    · rw [h₁,h₂]
      exact ⟨C.u,C.au,by rw [neighborSwap_out C _ _ C.hu,if_pos rfl]⟩
    · rw [h₁,h₂]
      exact ⟨C.v,C.bv,by rw [neighborSwap_out C _ _ C.hv,if_neg C.ab.symm]⟩
  · rintro ⟨z,hz,rfl⟩
    by_cases h : z∈S
    · let y : S := ⟨z,h⟩
      change (wireGraph C).Adj x (neighborSwap C x y.val)
      rw [neighborSwap_in]
      exact (wire_adj C x y).mpr (Or.inl hz)
    · rw [neighborSwap_out C _ _ h]
      obtain ⟨e,_⟩|⟨e,_⟩ := C.cross x x.property z h hz
      · have e' : x=C.a := Subtype.ext e
        rw [e',if_pos rfl]
        exact (wire_adj C _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
      · have e' : x=C.b := Subtype.ext e
        rw [e',if_neg C.ab.symm]
        exact (wire_adj C _ _).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))

theorem wire_neighbor_card (C : Boundary G S) (hgap : ¬G.Adj C.a C.b) (x : S) :
    ((wireGraph C).neighborSet x).ncard=(G.neighborSet x.val).ncard := by
  classical
  rw [wire_neighbor_image]
  apply Set.InjOn.ncard_image
  intro y hy z hz h
  by_cases hY : y∈S <;> by_cases hZ : z∈S
  · rw [show neighborSwap C x y=⟨y,hY⟩ from neighborSwap_in C x ⟨y,hY⟩,
      show neighborSwap C x z=⟨z,hZ⟩ from neighborSwap_in C x ⟨z,hZ⟩] at h
    exact congrArg Subtype.val h
  · obtain ⟨e,_⟩|⟨e,_⟩ := C.cross x x.property z hZ hz
    · have ex : x=C.a := Subtype.ext e
      rw [show neighborSwap C x y=⟨y,hY⟩ from neighborSwap_in C x ⟨y,hY⟩,
        neighborSwap_out C _ _ hZ,if_pos ex] at h
      have ey : y=C.b.val := congrArg Subtype.val h
      exact (hgap (by simpa only [SimpleGraph.mem_neighborSet,ex,ey] using hy)).elim
    · have ex : x=C.b := Subtype.ext e
      rw [show neighborSwap C x y=⟨y,hY⟩ from neighborSwap_in C x ⟨y,hY⟩,
        neighborSwap_out C _ _ hZ,if_neg (ex.trans_ne C.ab.symm)] at h
      have ey : y=C.a.val := congrArg Subtype.val h
      exact (hgap (by simpa only [SimpleGraph.mem_neighborSet,ex,ey] using hy.symm)).elim
  · obtain ⟨e,_⟩|⟨e,_⟩ := C.cross x x.property y hY hy
    · have ex : x=C.a := Subtype.ext e
      rw [show neighborSwap C x z=⟨z,hZ⟩ from neighborSwap_in C x ⟨z,hZ⟩,
        neighborSwap_out C _ _ hY,if_pos ex] at h
      have ez : z=C.b.val := congrArg Subtype.val h.symm
      exact (hgap (by simpa only [SimpleGraph.mem_neighborSet,ex,ez] using hz)).elim
    · have ex : x=C.b := Subtype.ext e
      rw [show neighborSwap C x z=⟨z,hZ⟩ from neighborSwap_in C x ⟨z,hZ⟩,
        neighborSwap_out C _ _ hY,if_neg (ex.trans_ne C.ab.symm)] at h
      have ez : z=C.a.val := congrArg Subtype.val h.symm
      exact (hgap (by simpa only [SimpleGraph.mem_neighborSet,ex,ez] using hz.symm)).elim
  · exact C.portUnique _ x.property y z hY hZ hy hz

theorem wire_cubic (C : Boundary G S) (hgap : ¬G.Adj C.a C.b)
    (hG : ∀ x, (G.neighborSet x).ncard=3) :
    ∀ x, ((wireGraph C).neighborSet x).ncard=3 :=
  fun x => (wire_neighbor_card C hgap x).trans (hG x.val)

end H1TwoWire


-- H1TwoWireRows
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Set V}
variable [Fintype S] [DecidableEq S] [Fintype (Option S)] [DecidableEq (Option S)]

def wire (C : Boundary G S) : Sym2 S := s(C.a,C.b)
def stub (x : S) : Sym2 (Option S) := s(some x,none)

private theorem stub_inj : Function.Injective (stub (S:=S)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨a,_⟩|⟨a,_⟩
  · exact Option.some.inj a
  · cases a

def someEmb (X : Type*) : X ↪ Option X := ⟨some,Option.some_injective _⟩

def chosen (C : Boundary G S) (r : Finset (Sym2 S)) : Finset (Sym2 (Option S)) :=
  if wire C∈r then {stub C.a,stub C.b} else ∅

def expand (C : Boundary G S) (r : Finset (Sym2 S)) : Finset (Sym2 (Option S)) :=
  (r.erase (wire C)).map (someEmb S).sym2Map ∪ chosen C r

theorem mem_some_edge (z : Sym2 S) : none ∉ (someEmb S).sym2Map z := by
  intro h
  obtain ⟨a,_,h⟩ := Sym2.mem_map.mp h
  cases h

theorem mem_stub (C : Boundary G S) (r : Finset (Sym2 S)) (x : S) :
    stub x∈expand C r ↔ wire C∈r ∧ (x=C.a ∨ x=C.b) := by
  have hn : stub x ∉ (r.erase (wire C)).map (someEmb S).sym2Map := by
    intro h
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp h
    exact mem_some_edge z (hz.symm ▸ (show none∈stub x by simp [stub]))
  rw [expand,Finset.mem_union,or_iff_right hn,chosen]
  by_cases h : wire C∈r <;> simp [h,stub_inj.eq_iff]

private theorem disjoint_chosen (C : Boundary G S) (r : Finset (Sym2 S)) :
    Disjoint ((r.erase (wire C)).map (someEmb S).sym2Map) (chosen C r) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hE
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp he
  by_cases h : wire C∈r
  · simp only [chosen,h,if_true,Finset.mem_insert,Finset.mem_singleton] at hE
    exact mem_some_edge z (hE.elim (fun hh=> hh ▸ (show none∈stub C.a by simp [stub]))
      (fun hh => hh ▸ (show none∈stub C.b by simp [stub])))
  · simp [chosen,h] at hE

theorem expand_card (C : Boundary G S) (r : Finset (Sym2 S)) :
    (expand C r).card=r.card+(if wire C∈r then 1 else 0) := by
  classical
  rw [expand,Finset.card_union_of_disjoint (disjoint_chosen C r),Finset.card_map,chosen]
  by_cases h : wire C∈r
  · have he : stub C.a ≠ stub C.b := fun e => C.ab (stub_inj e)
    have hh := Finset.card_erase_add_one h
    simp only [if_pos h,Finset.card_insert_of_notMem (show stub C.a∉({stub C.b}:Finset _) by simpa using he),
      Finset.card_singleton]
    omega
  · simp [h,Finset.erase_eq_of_notMem h]

theorem expand_inc_some (C : Boundary G S) (r : Finset (Sym2 S)) (x : S) :
    ((expand C r).filter (some x∈·)).card=(r.filter (x∈·)).card := by
  classical
  have same (e : Sym2 S) : some x ∈ (someEmb S).sym2Map e ↔ x∈e := by
    simp [Function.Embedding.sym2Map_apply,Sym2.mem_map,someEmb]
  have hE : (((r.erase (wire C)).map (someEmb S).sym2Map).filter (some x∈·)).card =
      ((r.filter (x∈·)).erase (wire C)).card := by
    rw [Finset.filter_map,Finset.card_map,←Finset.filter_erase]
    congr 1
    ext e
    simp only [Finset.mem_filter,Function.comp_apply,same]
  have hD : Disjoint (((r.erase (wire C)).map (someEmb S).sym2Map).filter (some x∈·))
      ((chosen C r).filter (some x∈·)) :=
    (disjoint_chosen C r).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have ha (a : S) : some x∈stub a ↔ x=a := by simp [stub,Sym2.mem_iff]
  rw [expand,Finset.filter_union,Finset.card_union_of_disjoint hD,hE]
  by_cases hr : wire C∈r
  · by_cases hx : x=C.a ∨ x=C.b
    · have hw : wire C∈r.filter (x∈·) := Finset.mem_filter.mpr ⟨hr,(Sym2.mem_iff.mpr hx)⟩
      have hcard := Finset.card_erase_add_one hw
      have hfin : ((chosen C r).filter (some x ∈ ·)).card=1 := by
        have e : (chosen C r).filter (some x∈·)={stub x} := by
          ext z
          simp only [chosen,if_pos hr,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
          constructor
          · rintro ⟨rfl|rfl,hz⟩
            · rw [(ha _).mp hz]
            · rw [(ha _).mp hz]
          · rintro rfl
            exact ⟨hx.imp (congrArg stub) (congrArg stub),(ha _).mpr rfl⟩
        rw [e,Finset.card_singleton]
      rw [hfin]
      exact hcard
    · have h : wire C∉r.filter (x∈·) := fun hh => hx (Sym2.mem_iff.mp (Finset.mem_filter.mp hh).2)
      have hfin : (chosen C r).filter (some x∈·)=∅ := by
        ext z
        simp only [chosen,if_pos hr,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
        rintro ⟨rfl|rfl,hz⟩
        · exact hx (Or.inl ((ha _).mp hz))
        · exact hx (Or.inr ((ha _).mp hz))
      simp [hfin,Finset.erase_eq_of_notMem h]
  · have hn : wire C∉r.filter (x∈·) := fun h=>hr (Finset.mem_filter.mp h).1
    simp [chosen,hr,Finset.erase_eq_of_notMem hn]

theorem expand_inc_none (C : Boundary G S) (r : Finset (Sym2 S)) :
    ((expand C r).filter (none∈·)).card=(if wire C∈r then 2 else 0) := by
  classical
  have hF : (expand C r).filter (none∈·)=chosen C r := by
    ext e
    simp only [expand,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨he|he,hn⟩
      · obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp he
        exact (mem_some_edge x hn).elim
      · exact he
    · intro h
      refine ⟨Or.inr h,?_⟩
      by_cases hh : wire C∈r
      · simp only [chosen,if_pos hh,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl <;> simp [stub]
      · simp [chosen,hh] at h
  rw [hF,chosen]
  by_cases h : wire C∈r
  · have he : stub C.a ≠ stub C.b := fun e => C.ab (stub_inj e)
    simp [h,Finset.card_insert_of_notMem (show stub C.a∉({stub C.b}:Finset _) by simpa using he)]
  · simp [h]

theorem expand_even (C : Boundary G S) (r : Finset (Sym2 S))
    (h : ∀ v : S, Even (r.filter (v∈·)).card) :
    ∀ x : Option S, Even ((expand C r).filter (x∈·)).card := by
  intro x
  cases x with
  | some x => rw [expand_inc_some]; exact h x
  | none =>
    rw [expand_inc_none]
    split <;> decide

end
end H1TwoWire


-- H1TwoWireExpand
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Set V}
variable [Fintype S] [DecidableEq S] [Fintype (Option S)] [DecidableEq (Option S)]
theorem cap_some_some (x y : S) :
    (capGraph G S).Adj (some x) (some y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨_,u,v,h,hu,hv⟩
    simpa only [(capMap_eq_some S u x).mp hu,(capMap_eq_some S v y).mp hv] using h
  · intro h
    exact ⟨fun e => h.ne (congrArg Subtype.val (Option.some.inj e)),x,y,h,
      (capMap_eq_some S _ _).mpr rfl,(capMap_eq_some S _ _).mpr rfl⟩

theorem cap_stub (C : Boundary G S) (x : S) :
    (capGraph G S).Adj (some x) none ↔ x=C.a ∨ x=C.b := by
  constructor
  · rintro ⟨_,u,v,h,hu,hv⟩
    have he := (capMap_eq_some S u x).mp hu
    subst u
    exact (C.cross x.val x.property v ((capMap_eq_none S v).mp hv) h).imp
      (fun h => Subtype.ext h.1) (fun h => Subtype.ext h.1)
  · rintro (rfl|rfl)
    · exact ⟨by simp,C.a,C.u,C.au,(capMap_eq_some _ _ _).mpr rfl,(capMap_eq_none _ _).mpr C.hu⟩
    · exact ⟨by simp,C.b,C.v,C.bv,(capMap_eq_some _ _ _).mpr rfl,(capMap_eq_none _ _).mpr C.hv⟩

theorem wire_mem (C : Boundary G S) [DecidableRel (wireGraph C).Adj] :
    wire C∈(wireGraph C).edgeFinset :=
  SimpleGraph.mem_edgeFinset.mpr ((wire_adj C _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))

private theorem wire_internal (C : Boundary G S) {x y : S} (h : (wireGraph C).Adj x y)
    (hne : s(x,y)≠wire C) : G.Adj x y := by
  rcases (wire_adj C x y).mp h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact (hne rfl).elim
  · exact (hne Sym2.eq_swap).elim

private theorem internal_not_wire (C : Boundary G S) (hgap : ¬G.Adj C.a C.b)
    {x y : S} (h : G.Adj x y) : s(x,y)≠wire C := by
  intro he
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hgap h
  · exact hgap h.symm

theorem expand_subset (C : Boundary G S) [DecidableRel (wireGraph C).Adj] [DecidableRel (capGraph G S).Adj]
    (r : Finset (Sym2 S)) (h : r⊆(wireGraph C).edgeFinset) :
    expand C r ⊆ (capGraph G S).edgeFinset := by
  intro e he
  rcases Finset.mem_union.mp he with he|he
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨hn,hr⟩ := Finset.mem_erase.mp hu
    induction u using Sym2.inductionOn with
    | hf x y =>
      apply SimpleGraph.mem_edgeFinset.mpr
      change (capGraph G S).Adj (some x) (some y)
      exact (cap_some_some x y).mpr (wire_internal C (SimpleGraph.mem_edgeFinset.mp (h hr)) hn)
  · by_cases hr : wire C∈r
    · simp only [chosen,hr,if_true,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl
      · exact SimpleGraph.mem_edgeFinset.mpr ((cap_stub C C.a).mpr (Or.inl rfl))
      · exact SimpleGraph.mem_edgeFinset.mpr ((cap_stub C C.b).mpr (Or.inr rfl))
    · simp [chosen,hr] at he

theorem expand_cover (C : Boundary G S) [DecidableRel (wireGraph C).Adj] [DecidableRel (capGraph G S).Adj]
    (hgap : ¬G.Adj C.a C.b) (rs : List (Finset (Sym2 S)))
    (h : ∀ e∈(wireGraph C).edgeFinset, ∃ r∈rs, e∈r) :
    ∀ e∈(capGraph G S).edgeFinset, ∃ r∈rs, e∈expand C r := by
  intro e he
  have hw := wire_mem C
  obtain ⟨w,hw₁,hw₂⟩ := h _ hw
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hG : (capGraph G S).Adj x y := SimpleGraph.mem_edgeFinset.mp he
    cases x <;> cases y
    · exact (hG.ne rfl).elim
    · rename_i y
      have hP := (cap_stub C y).mp hG.symm
      exact ⟨w,hw₁,by rw [Sym2.eq_swap]; exact (mem_stub C w y).mpr ⟨hw₂,hP⟩⟩
    · rename_i x
      have hP := (cap_stub C x).mp hG
      exact ⟨w,hw₁,(mem_stub C w x).mpr ⟨hw₂,hP⟩⟩
    · rename_i x y
      have hP := (cap_some_some x y).mp hG
      have hm : s(x,y)∈(wireGraph C).edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((wire_adj C x y).mpr (Or.inl hP))
      obtain ⟨r,hr,hI⟩ := h _ hm
      exact ⟨r,hr,Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s(x,y),
        Finset.mem_erase.mpr ⟨internal_not_wire C hgap hP,hI⟩,rfl⟩)⟩

end
end H1TwoWire


-- H1TwoWireAlign
namespace H1TwoWire

def loads {A : Type*} (f : A→Nat) (xs : List A) : Nat := (xs.map f).sum

def align {A B : Type*} (p : A→Bool) (q : B→Bool) (z : A) (w : B)
    (xs : List A) (ys : List B) : List (A×B) :=
  ((xs.filter p).zip (ys.filter q)) ++
    ((xs.filter fun a => !p a).map fun a => (a,w)) ++
    ((ys.filter fun b => !q b).map fun b => (z,b))

theorem align_mem {A B : Type*} (p : A→Bool) (q : B→Bool) (z : A) (w : B)
    (hz : p z=false) (hw : q w=false) (xs : List A) (ys : List B)
    (a : A) (b : B) (h : (a,b)∈align p q z w xs ys) :
    (a∈xs ∨ a=z) ∧ (b∈ys ∨ b=w) ∧ p a=q b := by
  simp only [align,List.mem_append] at h
  rcases h with (h|h)|h
  · obtain ⟨ha,hb⟩ := List.of_mem_zip h
    obtain ⟨hx,he⟩ := List.mem_filter.mp ha
    obtain ⟨hy,hf⟩ := List.mem_filter.mp hb
    exact ⟨Or.inl hx,Or.inl hy,he.trans hf.symm⟩
  · obtain ⟨a',ha,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hx,e⟩ := List.mem_filter.mp ha
    exact ⟨Or.inl hx,Or.inr rfl,(show p a'=false by simpa using e).trans hw.symm⟩
  · obtain ⟨b',hb,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hy,e⟩ := List.mem_filter.mp hb
    exact ⟨Or.inr rfl,Or.inl hy,hz.trans (show q b'=false by simpa using e).symm⟩

theorem align_left {A B : Type*} (p : A→Bool) (q : B→Bool) (z : A) (w : B)
    (xs : List A) (ys : List B) (h : (xs.filter p).length=(ys.filter q).length)
    (a : A) (ha : a∈xs) : ∃ b, (a,b)∈align p q z w xs ys := by
  cases e : p a
  · exact ⟨w,List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,by rw [e];rfl⟩,rfl⟩))⟩
  · have ha' : a∈xs.filter p := List.mem_filter.mpr ⟨ha,e⟩
    rw [←List.map_fst_zip (l₂:=ys.filter q) h.le] at ha'
    obtain ⟨⟨x,y⟩,hs,rfl⟩ := List.mem_map.mp ha'
    exact ⟨y,List.mem_append_left _ (List.mem_append_left _ hs)⟩

theorem align_right {A B : Type*} (p : A→Bool) (q : B→Bool) (z : A) (w : B)
    (xs : List A) (ys : List B) (h : (xs.filter p).length=(ys.filter q).length)
    (b : B) (hb : b∈ys) : ∃ a, (a,b)∈align p q z w xs ys := by
  cases e : q b
  · exact ⟨z,List.mem_append_right _
      (List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,by rw [e];rfl⟩,rfl⟩)⟩
  · have hb' : b∈ys.filter q := List.mem_filter.mpr ⟨hb,e⟩
    rw [←List.map_snd_zip (l₁:=xs.filter p) h.ge] at hb'
    obtain ⟨⟨x,y⟩,hs,rfl⟩ := List.mem_map.mp hb'
    exact ⟨x,List.mem_append_left _ (List.mem_append_left _ hs)⟩

private theorem zero_sum {X : Type*} (xs : List X) : (xs.map fun _ => (0 : Nat)).sum=0 := by
  induction xs <;> simp_all

theorem align_scores {A B : Type*} (p : A→Bool) (q : B→Bool) (z : A) (w : B)
    (f : A→Nat) (g : B→Nat) (hf : f z=0) (hg : g w=0)
    (xs : List A) (ys : List B) (h : (xs.filter p).length=(ys.filter q).length) :
    loads (f ∘ Prod.fst) (align p q z w xs ys)=loads f xs ∧
    loads (g ∘ Prod.snd) (align p q z w xs ys)=loads g ys := by
  have Hf : loads f (xs.filter p ++ xs.filter (fun a => !p a))=loads f xs :=
    (List.filter_append_perm p xs).map f |>.sum_eq
  have Hg : loads g (ys.filter q ++ ys.filter (fun a => !q a))=loads g ys :=
    (List.filter_append_perm q ys).map g |>.sum_eq
  have hfst := congrArg (loads f) (List.map_fst_zip (l₁:=xs.filter p) (l₂:=ys.filter q) h.le)
  have hsnd := congrArg (loads g) (List.map_snd_zip (l₁:=xs.filter p) (l₂:=ys.filter q) h.ge)
  unfold loads at *
  simp only [List.map_map] at hfst hsnd
  constructor
  · simp only [align,List.map_append,List.map_map,List.sum_append,Function.comp_def,hf,
      zero_sum,Nat.add_zero,Nat.zero_add] at *
    exact (congrArg (fun t=>t+(List.map f (xs.filter fun a=> !p a)).sum) hfst).trans Hf
  · simp only [align,List.map_append,List.map_map,List.sum_append,Function.comp_def,hg,
      zero_sum,Nat.add_zero,Nat.zero_add] at *
    exact (congrArg (fun t=>t+(List.map g (ys.filter fun a=> !q a)).sum) hsnd).trans Hg

theorem loads_add {A : Type*} (xs : List A) (f g : A→Nat) :
    loads (fun a => f a+g a) xs = loads f xs + loads g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [loads,List.map_cons,List.sum_cons] at ih ⊢
    omega

end H1TwoWire


-- H1TwoWireGlue
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
variable [Fintype S] [DecidableEq S] [Fintype (Sᶜ : Set V)] [DecidableEq (Sᶜ : Set V)]
variable [Fintype (Option S)] [DecidableEq (Option S)] [DecidableRel (capGraph G S).Adj]
variable [Fintype (Option (Sᶜ : Set V))] [DecidableEq (Option (Sᶜ : Set V))]
variable [DecidableRel (capGraph G Sᶜ).Adj]

def NativeCover {X : Type*} [Fintype X] [DecidableEq X] (P : SimpleGraph X)
    [DecidableRel P.Adj] (rs : List (Finset (Sym2 X))) : Prop :=
  (∀ r∈rs, r⊆P.edgeFinset ∧ ∀ x, Even (r.filter (x∈·)).card) ∧
  (∀ e∈P.edgeFinset,∃ r∈rs,e∈r)

theorem seam_match (C : Boundary G S) (r : Finset (Sym2 S)) (t : Finset (Sym2 (Sᶜ : Set V)))
    (hh : wire C∈r ↔ wire C.compl∈t) :
    ∀ e, touches S e → touches (Sᶜ : Set V) e →
      (e∈pullRow G (capMap S) (expand C r) ↔ e∈pullRow G (capMap Sᶜ) (expand C.compl t)) := by
  classical
  have crossing (x y : V) (hx : x∈S) (hy : y∉S) :
      s(x,y)∈pullRow G (capMap S) (expand C r) ↔
      s(x,y)∈pullRow G (capMap Sᶜ) (expand C.compl t) := by
    simp only [pullRow,Finset.mem_filter]
    constructor <;> intro ht <;> refine ⟨ht.1,?_⟩
    · have h : G.Adj x y := SimpleGraph.mem_edgeFinset.mp ht.1
      have C1 : capMap S x=some (⟨x,hx⟩ : S) := (capMap_eq_some _ _ _).mpr rfl
      have C2 : capMap S y=none := (capMap_eq_none _ _).mpr hy
      have D1 : capMap Sᶜ x=none := (capMap_eq_none _ _).mpr (fun h=>h hx)
      have D2 : capMap Sᶜ y=some (⟨y,hy⟩ : ↑(Sᶜ : Set V)) := (capMap_eq_some _ _ _).mpr rfl
      have ht' := ht.2
      rw [Sym2.map_mk,C1,C2] at ht'
      have hr := ((mem_stub C r ⟨x,hx⟩).mp ht').1
      rw [Sym2.map_mk,D1,D2,Sym2.eq_swap]
      exact (mem_stub C.compl t ⟨y,hy⟩).mpr ⟨hh.mp hr,
        (C.cross x hx y hy h).imp
          (fun e=>Subtype.ext e.2) (fun e=>Subtype.ext e.2)⟩
    · have h : G.Adj x y := SimpleGraph.mem_edgeFinset.mp ht.1
      have C1 : capMap S x=some (⟨x,hx⟩ : S) := (capMap_eq_some _ _ _).mpr rfl
      have C2 : capMap S y=none := (capMap_eq_none _ _).mpr hy
      have D1 : capMap Sᶜ x=none := (capMap_eq_none _ _).mpr (fun h=>h hx)
      have D2 : capMap Sᶜ y=some (⟨y,hy⟩ : ↑(Sᶜ : Set V)) := (capMap_eq_some _ _ _).mpr rfl
      have ht' := ht.2
      rw [Sym2.map_mk,D1,D2,Sym2.eq_swap] at ht'
      have hr := ((mem_stub C.compl t ⟨y,hy⟩).mp ht').1
      rw [Sym2.map_mk,C1,C2]
      exact (mem_stub C r ⟨x,hx⟩).mpr ⟨hh.mpr hr,
        (C.cross x hx y hy h).imp
          (fun e=>Subtype.ext e.1) (fun e=>Subtype.ext e.1)⟩
  intro e ha hb
  induction e using Sym2.inductionOn with
  | hf x y =>
    by_cases hx : x∈S <;> by_cases hy : y∈S
    · obtain ⟨z,hz,hn⟩ := hb
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact (hn hx).elim
      · exact (hn hy).elim
    · exact crossing x y hx hy
    · rw [Sym2.eq_swap]
      exact crossing y x hy hx
    · obtain ⟨z,hz,hn⟩ := ha
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact (hx hn).elim
      · exact (hy hn).elim

def mergeWire (C : Boundary G S)
    (r : Finset (Sym2 S)) (t : Finset (Sym2 (Sᶜ : Set V))) : Finset (Sym2 V) :=
  mergeCapPair G S (expand C r,expand C.compl t)

theorem mergeWire_even (C : Boundary G S)
    [DecidableRel (wireGraph C).Adj] [DecidableRel (wireGraph C.compl).Adj]
    (r : Finset (Sym2 S)) (t : Finset (Sym2 (Sᶜ : Set V)))
    (hr : r⊆(wireGraph C).edgeFinset ∧ ∀ x, Even (r.filter (x∈·)).card)
    (ht : t⊆(wireGraph C.compl).edgeFinset ∧ ∀ x, Even (t.filter (x∈·)).card)
    (hh : wire C∈r ↔ wire C.compl∈t) :
    mergeWire G S C r t ⊆ G.edgeFinset ∧ ∀ x, Even ((mergeWire G S C r t).filter (x∈·)).card := by
  refine ⟨mergeCapPair_subset G S _,?_⟩
  exact cap_glue_union_even G S _ _ (expand_subset C r hr.1) (expand_subset C.compl t ht.1)
    C.portUnique C.compl.portUnique (expand_even C r hr.2) (expand_even C.compl t ht.2)
    (seam_match G S C r t hh)

theorem mergeWire_mass (C : Boundary G S)
    [DecidableRel (wireGraph C).Adj] [DecidableRel (wireGraph C.compl).Adj]
    (r : Finset (Sym2 S)) (t : Finset (Sym2 (Sᶜ : Set V)))
    (hr : r⊆(wireGraph C).edgeFinset) (ht : t⊆(wireGraph C.compl).edgeFinset)
    (hh : wire C∈r ↔ wire C.compl∈t) :
    (mergeWire G S C r t).card + (if wire C∈r then 2 else 0) =
      (expand C r).card+(expand C.compl t).card := by
  have h := cap_glue_union_cost G S (expand C r) (expand C.compl t)
    (expand_subset C r hr) (expand_subset C.compl t ht) C.portUnique C.compl.portUnique
    (seam_match G S C r t hh)
  change (mergeWire G S C r t).card + ((expand C r).filter (none∈·)).card = _ at h
  simpa only [expand_inc_none] using h

theorem mergeWire_cost (C : Boundary G S)
    [DecidableRel (wireGraph C).Adj] [DecidableRel (wireGraph C.compl).Adj]
    (r : Finset (Sym2 S)) (t : Finset (Sym2 (Sᶜ : Set V)))
    (hr : r⊆(wireGraph C).edgeFinset) (ht : t⊆(wireGraph C.compl).edgeFinset)
    (hh : wire C∈r ↔ wire C.compl∈t) :
    (mergeWire G S C r t).card=r.card+t.card := by
  have h := mergeWire_mass G S C r t hr ht hh
  rw [expand_card,expand_card] at h
  by_cases e : wire C∈r
  · have e' := hh.mp e
    simp only [if_pos e,if_pos e'] at h
    omega
  · have e' := fun he => e (hh.mpr he)
    simp only [if_neg e,if_neg e'] at h
    omega

theorem glue_covers (C : Boundary G S)
    [DecidableRel (wireGraph C).Adj] [DecidableRel (wireGraph C.compl).Adj]
    (hg : ¬G.Adj C.a C.b) (hh : ¬G.Adj C.compl.a C.compl.b)
    (rs : List (Finset (Sym2 S))) (ts : List (Finset (Sym2 (Sᶜ : Set V))))
    (hr : NativeCover (wireGraph C) rs) (ht : NativeCover (wireGraph C.compl) ts)
    (hLoad : (rs.filter fun r=>decide (wire C∈r)).length=
      (ts.filter fun t=>decide (wire C.compl∈t)).length) :
    ∃ out, NativeCover G out ∧ loads Finset.card out=loads Finset.card rs+loads Finset.card ts := by
  let p (r : Finset (Sym2 S)) := decide (wire C∈r)
  let q (t : Finset (Sym2 (Sᶜ : Set V))) := decide (wire C.compl∈t)
  let ds := align p q ∅ ∅ rs ts
  have hvalid (s : _) (hs : s∈ds) :
      (s.1⊆(wireGraph C).edgeFinset ∧ ∀ x, Even (s.1.filter (x∈·)).card) ∧
      (s.2⊆(wireGraph C.compl).edgeFinset ∧ ∀ x, Even (s.2.filter (x∈·)).card) ∧
      (wire C∈s.1 ↔ wire C.compl∈s.2) := by
    obtain ⟨r,t⟩ := s
    obtain ⟨h₁,h₂,h₃⟩ := align_mem p q ∅ ∅ (by simp [p]) (by simp [q]) rs ts r t hs
    refine ⟨h₁.elim (hr.1 _) (by rintro rfl; simp), h₂.elim (ht.1 _) (by rintro rfl; simp),?_⟩
    simpa only [p,q,decide_eq_true_eq] using Bool.eq_iff_iff.mp h₃
  let ps : List (CapPair S) := ds.map fun s => (expand C s.1,expand C.compl s.2)
  have covL (e : Sym2 (Option S)) (he : e∈(capGraph G S).edgeFinset) :
      ∃ s∈ps,e∈s.1 := by
    obtain ⟨r,hr',he'⟩ := expand_cover C hg rs hr.2 e he
    obtain ⟨t,ht'⟩ := align_left p q ∅ ∅ rs ts hLoad r hr'
    exact ⟨_,List.mem_map.mpr ⟨(r,t),ht',rfl⟩,he'⟩
  have covR (e : Sym2 (Option (Sᶜ : Set V))) (he : e∈(capGraph G Sᶜ).edgeFinset) :
      ∃ s∈ps,e∈s.2 := by
    obtain ⟨t,ht',he'⟩ := expand_cover C.compl hh ts ht.2 e he
    obtain ⟨r,hr'⟩ := align_right p q ∅ ∅ rs ts hLoad t ht'
    exact ⟨_,List.mem_map.mpr ⟨(r,t),hr',rfl⟩,he'⟩
  refine ⟨ps.map (mergeCapPair G S),⟨?_,cap_family_cover G S ps covL covR⟩,?_⟩
  · intro r h
    rw [List.map_map] at h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    have hv := hvalid s hs
    exact mergeWire_even G S C s.1 s.2 hv.1 hv.2.1 hv.2.2
  · have he : (ps.map (mergeCapPair G S)).map Finset.card =
      ds.map (fun s => s.1.card+s.2.card) := by
      simp only [ps,List.map_map]
      apply List.map_congr_left
      intro s hs
      have hv := hvalid s hs
      exact mergeWire_cost G S C s.1 s.2 hv.1.1 hv.2.1.1 hv.2.2
    have hs := align_scores p q (∅ : Finset (Sym2 S)) (∅ : Finset (Sym2 (Sᶜ : Set V)))
      Finset.card Finset.card (by simp) (by simp) rs ts hLoad
    change _ = loads Finset.card rs + loads Finset.card ts
    unfold loads
    rw [he]
    rw [show (ds.map (fun s => s.1.card+s.2.card)).sum = loads (Finset.card ∘ Prod.fst) ds +
        loads (Finset.card ∘ Prod.snd) ds from loads_add _ _ _]
    rw [hs.1,hs.2]
    rfl
end
end H1TwoWire


-- H1TwoWireTait
namespace H1TwoWire
open SimpleGraph Finset
noncomputable section

noncomputable def excludeColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a) (k : Fin 3) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (Sym2.lift ⟨fun a b => color a b ≠ k,
    fun a b => propext (by change color a b ≠ k ↔ color b a ≠ k; rw [hsym a b])⟩)


private theorem twoDegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → V → Fin 3) (hsym : ∀ a b, color a b = color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a = color v b → a = b)
    (hcub : ∀ v, (G.neighborFinset v).card = 3) (v : V) (k : Fin 3) :
    let S := excludeColor G color hsym k
    (S.filter (v ∈ ·)).card = 2 := by
  classical
  let c := color v
  let R := (G.neighborFinset v).filter (fun a => c a ≠ k)
  let S := excludeColor G color hsym k
  change (S.filter (v ∈ ·)).card = 2
  have gInj : Set.InjOn c (G.neighborFinset v) := by
    intro a ha b hb h
    exact hinj v (G.mem_neighborFinset v a |>.mp ha) (G.mem_neighborFinset v b |>.mp hb) h
  have img : (G.neighborFinset v).image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn gInj, hcub]
    rfl
  have rimg : R.image c = Finset.univ.erase k := by
    ext x
    simp only [Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (Finset.mem_filter.mp ha).2
    · intro h
      have hx : x ∈ (G.neighborFinset v).image c := by rw [img]; exact Finset.mem_univ _
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,h⟩,rfl⟩
  have nr : R.card = 2 := by
    rw [← Finset.card_image_of_injOn (s := R) (f := c)
      (fun _ ha _ hb h => gInj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h),
      rimg,Finset.card_erase_of_mem (Finset.mem_univ k)]
    rfl
  have eqR : R.image (fun a => s(v,a)) = S.filter (v ∈ ·) := by
    ext z
    induction z using Sym2.inductionOn with
    | hf a b =>
      simp only [Finset.mem_image,Finset.mem_filter,S,R,excludeColor,SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet,Sym2.lift_mk,Sym2.mem_iff,Sym2.eq_iff]
      constructor
      · rintro ⟨x,⟨hx,hkx⟩, h | h⟩
        · rcases h with ⟨rfl,rfl⟩
          exact ⟨⟨(G.mem_neighborFinset _ _).mp hx,hkx⟩,Or.inl rfl⟩
        · rcases h with ⟨rfl,rfl⟩
          exact ⟨⟨((G.mem_neighborFinset _ _).mp hx).symm,by rwa [hsym]⟩,Or.inr rfl⟩
      · rintro ⟨⟨h,hk⟩, rfl | rfl⟩
        · exact ⟨b,⟨(G.mem_neighborFinset _ _).mpr h,hk⟩,Or.inl ⟨rfl,rfl⟩⟩
        · exact ⟨a,⟨(G.mem_neighborFinset _ _).mpr h.symm,by simpa only [c, ← hsym a v] using hk⟩,Or.inr ⟨rfl,rfl⟩⟩
  rw [← eqR, Finset.card_image_of_injective _ (fun a b h => by
    rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h₁,h₂⟩
    · exact h
    · exact h₂.trans h₁),nr]


private theorem bothTait {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : V→V→Fin 3) (hsym : ∀ a b, color a b=color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a=color v b → a=b)
    (hc : ∀ v, (G.neighborFinset v).card=3) (i j : Fin 3) (hij : i≠j) :
    NativeCover G [excludeColor G color hsym i,excludeColor G color hsym j] := by
  classical
  refine ⟨?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨Finset.filter_subset _ _,fun v=>by rw [twoDegree G color hsym hinj hc v i];decide⟩
    · exact ⟨Finset.filter_subset _ _,fun v=>by rw [twoDegree G color hsym hinj hc v j];decide⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | hf a b =>
      by_cases h : color a b=i
      · refine ⟨excludeColor G color hsym j,by simp,?_⟩
        change s(a,b)∈excludeColor G color hsym j
        simpa [excludeColor,he,Sym2.lift_mk,h] using hij
      · refine ⟨excludeColor G color hsym i,by simp,?_⟩
        change s(a,b)∈excludeColor G color hsym i
        simp [excludeColor,he,Sym2.lift_mk,h]

private theorem loadChoices : ∀ (k : Fin 3) (n : Fin 2), ∃ i j : Fin 3,
    i≠j ∧ (if k≠i then 1 else 0 : Nat)+(if k≠j then 1 else 0)=1+n.val := by
  decide +kernel

theorem tait_wire_traffic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : V→V→Fin 3) (hsym : ∀ a b, color a b=color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a=color v b → a=b)
    (hc : ∀ v, (G.neighborFinset v).card=3) {a b : V} (he : G.Adj a b) (n : Fin 2) :
    ∃ rs : List (Finset (Sym2 V)), NativeCover G rs ∧
      (rs.filter fun s=>decide (s(a,b)∈s)).length=1+n.val ∧
      rs.length=2 ∧ ∀ r∈rs, ∀ v, (r.filter (v∈·)).card=2 := by
  classical
  obtain ⟨i,j,hij,hm⟩ := loadChoices (color a b) n
  refine ⟨[excludeColor G color hsym i,excludeColor G color hsym j],
    bothTait G color hsym hinj hc i j hij,?_,rfl,?_⟩
  · have hg : s(a,b)∈G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
    have H (t : Fin 3) : s(a,b)∈excludeColor G color hsym t ↔ color a b≠t := by
      simp [excludeColor,Sym2.lift_mk,hg]
    by_cases hi : color a b≠i <;> by_cases hj : color a b≠j <;>
      simp [H,hi,hj] at hm ⊢ <;> omega
  · intro r hr v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact twoDegree G color hsym hinj hc v i
    · exact twoDegree G color hsym hinj hc v j
end
end H1TwoWire


-- H1TwoWireBudget
namespace H1TwoWire
open SimpleGraph Finset H1CapClosure
noncomputable section

theorem cubic_card {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (h : ∀ x,H.degree x=3) :
    2*H.edgeFinset.card=3*Fintype.card X := by
  rw [← H.sum_degrees_eq_twice_card_edges]
  simp [h,Nat.mul_comm]

theorem wire_edge_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableEq S]
    [Fintype (Sᶜ : Set V)] [DecidableEq (Sᶜ : Set V)]
    (C : Boundary G S) [DecidableRel (wireGraph C).Adj] [DecidableRel (wireGraph C.compl).Adj]
    (hg : ¬G.Adj C.a C.b) (hh : ¬G.Adj C.compl.a C.compl.b)
    (hG : ∀ x,G.degree x=3) :
    (wireGraph C).edgeFinset.card+(wireGraph C.compl).edgeFinset.card=G.edgeFinset.card := by
  classical
  have H (x : V) : (G.neighborSet x).ncard=3 := (ncard_neighbor_eq_degree G x).trans (hG x)
  have hA (x : S) : (wireGraph C).degree x=3 :=
    (ncard_neighbor_eq_degree (wireGraph C) x).symm.trans (wire_cubic C hg H x)
  have hB (x : ↑(Sᶜ : Set V)) : (wireGraph C.compl).degree x=3 :=
    (ncard_neighbor_eq_degree (wireGraph C.compl) x).symm.trans (wire_cubic C.compl hh H x)
  have ha := cubic_card (wireGraph C) hA
  have hb := cubic_card (wireGraph C.compl) hB
  have hc := cubic_card G hG
  have hcard := Fintype.card_congr (Equiv.Set.sumCompl S)
  rw [Fintype.card_sum] at hcard
  omega

theorem rowHandshake {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (r : Finset (Sym2 X))
    (hr : r⊆G.edgeFinset) : (∑ v : X, (r.filter (v ∈ ·)).card) = 2*r.card := by
  classical
  let H := SimpleGraph.fromEdgeSet (r : Set (Sym2 X))
  letI : Fintype H.edgeSet := H.fintypeEdgeSet
  have he : H.edgeFinset=r := by
    ext e
    rw [mem_edgeFinset]
    change e∈(SimpleGraph.fromEdgeSet (r : Set (Sym2 X))).edgeSet ↔ e∈r
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun h=>h.1,fun h=>⟨h,G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hr h))⟩⟩
  have hdeg (v : X) : (r.filter (v∈·)).card=H.degree v := by
    rw [←card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,he]
  calc
    _ = ∑ v : X, H.degree v := Finset.sum_congr rfl fun v _ => hdeg v
    _ = 2*H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    _ = 2*r.card := congrArg (fun t : Finset (Sym2 X) => 2*t.card) he

theorem tait_wire_budget {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (color : X→X→Fin 3) (hsym : ∀ a b, color a b=color b a)
    (hinj : ∀ v ⦃a b⦄, G.Adj v a → G.Adj v b → color v a=color v b → a=b)
    (hc : ∀ v, (G.neighborFinset v).card=3) {a b : X} (he : G.Adj a b) (n : Fin 2) :
    ∃ rs : List (Finset (Sym2 X)), NativeCover G rs ∧
      (rs.filter fun s=>decide (s(a,b)∈s)).length=1+n.val ∧
      5*loads Finset.card rs≤7*G.edgeFinset.card := by
  obtain ⟨rs,hR,hM,hL,hD⟩ := tait_wire_traffic G color hsym hinj hc he n
  have hcard : ∀ r∈rs, r.card=Fintype.card X := by
    intro r hr
    have h := rowHandshake G r (hR.1 r hr).1
    simp [hD r hr,Nat.mul_comm] at h
    omega
  have hc' (v : X) : G.degree v=3 := (G.card_neighborFinset_eq_degree v).symm.trans (hc v)
  have hn := cubic_card G hc'
  refine ⟨rs,hR,hM,?_⟩
  have e : rs.map Finset.card = rs.map (fun _ => Fintype.card X) := List.map_congr_left hcard
  unfold loads
  rw [e,List.map_const',hL]
  simp only [List.replicate_succ,List.replicate_zero,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

end
end H1TwoWire


-- H1TwoWireLight
namespace H1TwoWire
open SimpleGraph Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def traffic (rs : List (Finset (Sym2 V))) (e : Sym2 V) : Nat :=
  (rs.filter fun s=>decide (e∈s)).length

private theorem traffic_cons (r : Finset (Sym2 V)) (rs : List (Finset (Sym2 V))) (e : Sym2 V) :
    traffic (r::rs) e = (if e∈r then 1 else 0)+traffic rs e := by
  by_cases h : e∈r <;> simp [traffic,h,Nat.add_comm]

private theorem load_fiber (rs : List (Finset (Sym2 V))) (F : Finset (Sym2 V)) :
    loads (fun r=>(F.filter (·∈r)).card) rs = ∑ e∈F, traffic rs e := by
  induction rs with
  | nil => simp [traffic,loads]
  | cons r rs ih =>
    have h : loads (fun r=>(F.filter (·∈r)).card) (r::rs) =
        (F.filter (·∈r)).card+loads (fun r=>(F.filter (·∈r)).card) rs := rfl
    rw [h,ih]
    simp only [traffic_cons,Finset.sum_add_distrib,Finset.sum_boole]
    rfl

private theorem traffic_pos (H : SimpleGraph V) [DecidableRel H.Adj]
    (rs : List (Finset (Sym2 V))) (h : NativeCover H rs) {e : Sym2 V}
    (he : e∈H.edgeFinset) : 1≤traffic rs e := by
  obtain ⟨r,hr,hre⟩ := h.2 e he
  have hm : r∈rs.filter (fun t=>decide (e∈t)) := List.mem_filter.mpr ⟨hr,by simp [hre]⟩
  exact List.length_pos_of_mem hm

private def visit (rs : List (Finset (Sym2 V))) (v : V) :=
  loads (fun r=>(r.filter (v∈·)).card) rs

private theorem visit_eq (H : SimpleGraph V) [DecidableRel H.Adj]
    (rs : List (Finset (Sym2 V))) (h : NativeCover H rs) (v : V) :
    visit rs v = ∑ e∈H.edgeFinset.filter (v∈·), traffic rs e := by
  unfold visit
  rw [←load_fiber]
  unfold loads
  congr 1
  apply List.map_congr_left
  intro r hr
  congr 1
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun h' => ⟨⟨(h.1 r hr).1 h'.1,h'.2⟩,h'.1⟩,fun h' => ⟨h'.2,h'.1.2⟩⟩

private theorem load_even (rs : List (Finset (Sym2 V))) (v : V)
    (h : ∀ r∈rs, Even (r.filter (v∈·)).card) : Even (visit rs v) := by
  induction rs with
  | nil => exact ⟨0,rfl⟩
  | cons r rs ih =>
    change Even ((r.filter (v∈·)).card+visit rs v)
    exact (h r (by simp)).add (ih (fun t ht=> h t (by simp [ht])))

private theorem visit_sum (H : SimpleGraph V) [DecidableRel H.Adj]
    (rs : List (Finset (Sym2 V))) (h : ∀ r∈rs,r⊆H.edgeFinset) :
    (∑ v : V,visit rs v)=2*loads Finset.card rs := by
  induction rs with
  | nil => simp [visit,loads]
  | cons r rs ih =>
    have he (v : V) : visit (r::rs) v=(r.filter (v∈·)).card+visit rs v := rfl
    simp only [he,Finset.sum_add_distrib,rowHandshake H r (h _ (by simp))]
    rw [ih (fun t ht=>h t (by simp [ht]))]
    change 2*r.card+2*loads Finset.card rs = 2*(r.card+loads Finset.card rs)
    omega

theorem light_traffic (H : SimpleGraph V) [DecidableRel H.Adj]
    (hc : ∀ v,H.degree v=3) (hn : H.edgeFinset.card<30)
    (rs : List (Finset (Sym2 V))) (hr : NativeCover H rs)
    (hcost : 5*loads Finset.card rs≤7*H.edgeFinset.card)
    (e : Sym2 V) (he : e∈H.edgeFinset) :
    traffic rs e=1 ∨ traffic rs e=2 := by
  classical
  have hpositive := traffic_pos H rs hr he
  by_contra h
  have heavy : 3≤traffic rs e := by omega
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hne : a≠b := (show H.Adj a b from SimpleGraph.mem_edgeFinset.mp he).ne
    have hbase (v : V) : 3≤visit rs v := by
      rw [visit_eq H rs hr v]
      have hF : (H.edgeFinset.filter (v∈·)).card=3 := by
        rw [←incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,hc]
      have hL := Finset.sum_le_sum (s:=H.edgeFinset.filter (v∈·))
        (f:=fun _=>1) (g:=traffic rs) (fun f hf => traffic_pos H rs hr (Finset.mem_filter.mp hf).1)
      simpa [hF] using hL
    have hmore (v : V) (hv : v∈s(a,b)) : 5≤visit rs v := by
      let F := H.edgeFinset.filter (v∈·)
      have hb : F.card=3 := by dsimp [F]; rw [←incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,hc]
      have hf : s(a,b)∈F := Finset.mem_filter.mpr ⟨he,hv⟩
      have hL := Finset.sum_le_sum (s:=F.erase s(a,b)) (f:=fun _=>1) (g:=traffic rs)
        (fun f hf => traffic_pos H rs hr (Finset.mem_filter.mp (Finset.mem_erase.mp hf).2).1)
      have hcard : (F.erase s(a,b)).card=2 := by rw [Finset.card_erase_of_mem hf,hb]
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,hcard] at hL
      have hE := Finset.sum_erase_add F (traffic rs) hf
      change 5≤visit rs v
      rw [visit_eq H rs hr v]
      change 5≤∑ e∈F, traffic rs e
      omega
    have hv (v : V) : 4+(if v=a ∨ v=b then 2 else 0) ≤ visit rs v := by
      obtain ⟨z,hz⟩ := load_even rs v (fun r hr' => (hr.1 r hr').2 v)
      by_cases hv : v=a ∨ v=b
      · rw [if_pos hv]
        have H := hmore v (Sym2.mem_iff.mpr hv)
        omega
      · rw [if_neg hv]
        have H := hbase v
        omega
    have hS := Finset.sum_le_sum (s:=Finset.univ) (fun v (_ : v∈Finset.univ) => hv v)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,Finset.sum_const,nsmul_eq_mul,mul_zero,add_zero] at hS
    have hF : (Finset.univ.filter fun v : V => v=a ∨ v=b).card=2 := by
      have hE : (Finset.univ.filter fun v : V => v=a ∨ v=b) = {a,b} := by ext v; simp
      rw [hE]
      simp [hne]
    rw [hF,visit_sum H rs (fun r hr' => (hr.1 r hr').1)] at hS
    have hT := cubic_card H hc
    have hS' : 4*Fintype.card V+4 ≤ 2*loads Finset.card rs := by
      simpa [Nat.mul_comm 4] using hS
    have hN : Fintype.card V≤18 := by omega
    omega

end
end H1TwoWire


-- H1TwoWireReduce
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
variable [Fintype S] [DecidableEq S] [Fintype (Sᶜ : Set V)] [DecidableEq (Sᶜ : Set V)]
variable [Fintype (Option S)] [DecidableEq (Option S)] [DecidableRel (capGraph G S).Adj]
variable [Fintype (Option (Sᶜ : Set V))] [DecidableEq (Option (Sᶜ : Set V))]
variable [DecidableRel (capGraph G Sᶜ).Adj]

def BudgetCover {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    [DecidableRel G.Adj] : Prop :=
  ∃ rs : List (Finset (Sym2 X)), NativeCover G rs ∧
    5*loads Finset.card rs≤7*G.edgeFinset.card

theorem reduce_tait_left (C : Boundary G S)
    [DecidableRel (wireGraph C).Adj] [DecidableRel (wireGraph C.compl).Adj]
    (hg : ¬G.Adj C.a C.b) (hh : ¬G.Adj C.compl.a C.compl.b)
    (hG : ∀ v,G.degree v=3) (horder : G.edgeFinset.card<30)
    (color : S→S→Fin 3) (hsym : ∀ a b,color a b=color b a)
    (hinj : ∀ v ⦃a b⦄, (wireGraph C).Adj v a → (wireGraph C).Adj v b → color v a=color v b → a=b)
    (hr : BudgetCover (wireGraph C.compl)) :
    BudgetCover G := by
  obtain ⟨ts,ht,hcost⟩ := hr
  have hE := wire_edge_sum G S C hg hh hG
  have hR : (wireGraph C.compl).edgeFinset.card<30 := by omega
  have hN (v : V) : (G.neighborSet v).ncard=3 := (ncard_neighbor_eq_degree G v).trans (hG v)
  have hC (v : ↑(Sᶜ : Set V)) : (wireGraph C.compl).degree v=3 :=
    (ncard_neighbor_eq_degree (wireGraph C.compl) v).symm.trans (wire_cubic C.compl hh hN v)
  have hL (v : S) : ((wireGraph C).neighborFinset v).card=3 :=
    ((wireGraph C).card_neighborFinset_eq_degree v).trans
      ((ncard_neighbor_eq_degree (wireGraph C) v).symm.trans (wire_cubic C hg hN v))
  have he : (wireGraph C).Adj C.a C.b := (wire_adj C _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have H := light_traffic (wireGraph C.compl) hC hR ts ht hcost
    (wire C.compl) (wire_mem C.compl)
  have hNat : ∃ n : Fin 2, 1+n.val=traffic ts (wire C.compl) := by
    rcases H with h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
  obtain ⟨n,hn⟩ := hNat
  obtain ⟨rs,hrs,hrload,hrcost⟩ := tait_wire_budget (wireGraph C) color hsym hinj hL he n
  have heq : (rs.filter fun r=>decide (wire C∈r)).length =
      (ts.filter fun t=>decide (wire C.compl∈t)).length := hrload.trans hn
  obtain ⟨out,hout,hbill⟩ := glue_covers G S C hg hh rs ts hrs ht heq
  exact ⟨out,hout,by omega⟩

end
end H1TwoWire


-- H1TwoWireStrip
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S : Set V}

def rest (C : Boundary G S) : Set V := {x | x∈S ∧ x≠C.a.val ∧ x≠C.b.val}
theorem rest_mem (C : Boundary G S) (x : V) : x∈rest C ↔ x∈S ∧ x≠C.a.val ∧ x≠C.b.val := Iff.rfl
theorem a_not_rest (C : Boundary G S) : C.a.val ∉ rest C := fun h => h.2.1 rfl
theorem b_not_rest (C : Boundary G S) : C.b.val ∉ rest C := fun h => h.2.2 rfl

structure Rails (C : Boundary G S) where
  c : rest C
  d : rest C
  cd : c≠d
  across : G.Adj C.a C.b
  at_a : ∀ x, G.Adj C.a x ↔ x=C.b.val ∨ x=C.u ∨ x=c.val
  at_b : ∀ x, G.Adj C.b x ↔ x=C.a.val ∨ x=C.v ∨ x=d.val

theorem cap_port_ne (C : Boundary G S) : C.a.val≠C.b.val :=
  fun h=>C.ab (Subtype.ext h)

theorem Rails.first {C : Boundary G S} (r : Rails C) : G.Adj C.a r.c.val :=
  (r.at_a _).mpr (Or.inr (Or.inr rfl))
theorem Rails.second {C : Boundary G S} (r : Rails C) : G.Adj C.b r.d.val :=
  (r.at_b _).mpr (Or.inr (Or.inr rfl))

private theorem third_neighbor [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x a b : V} (hG : ∀ v,G.degree v=3) (ha : G.Adj x a) (hb : G.Adj x b) (hne : a≠b) :
    ∃ c, c≠a ∧ c≠b ∧ ∀ y, G.Adj x y ↔ y=a ∨ y=b ∨ y=c := by
  let R : Finset V := G.neighborFinset x
  have ha' : a∈R := (G.mem_neighborFinset x a).mpr ha
  have hb' : b∈R := (G.mem_neighborFinset x b).mpr hb
  have hR : R.card=3 := (G.card_neighborFinset_eq_degree x).trans (hG x)
  have hcard : ({a,b}:Finset V).card<R.card := by
    rw [hR]
    simp [hne]
  obtain ⟨c,hc,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hn : c≠a ∧ c≠b := by simpa using hnot
  have hsub : ({a,b,c}:Finset V) ⊆ R := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  have he : ({a,b,c}:Finset V)=R := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hR]
    simp [hne,hn.1.symm,hn.2.symm]
  refine ⟨c,hn.1,hn.2,?_⟩
  intro y
  rw [← G.mem_neighborFinset]
  change y∈R ↔ _
  rw [←he]
  simp

private theorem cut_single_bridge {x y : V} (hxy : G.Adj x y) (A : Set V)
    (hx : x∈A) (hy : y∉A) (hCut : ∀ u∈A, ∀ v∉A, G.Adj u v → s(u,v)=s(x,y)) :
    G.IsBridge s(x,y) := by
  apply SimpleGraph.isBridge_iff.mpr
  intro h
  let f (z : V) : Bool := decide (z∈A)
  have hm (u v : V) (he : (G.deleteEdges {s(x,y)}).Adj u v) :
      f u=f v ∨ (⊥ : SimpleGraph Bool).Adj (f u) (f v) := by
    obtain ⟨he,H⟩ := SimpleGraph.deleteEdges_adj.mp he
    apply Or.inl
    by_cases hu : u∈A <;> by_cases hv : v∈A
    · simp [f,hu,hv]
    · exact (H (Set.mem_singleton_iff.mpr (hCut u hu v hv he))).elim
    · exact (H (Set.mem_singleton_iff.mpr (Sym2.eq_swap.trans (hCut v hv u hu he.symm)))).elim
    · simp [f,hu,hv]
  have heq := SimpleGraph.reachable_bot.mp (reachable_collapse f hm h)
  simp [f,hx,hy] at heq

theorem adjacent_rails [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : Boundary G S) (hc : ∀ v,G.degree v=3)
    (hb : ∀ e∈G.edgeSet,¬G.IsBridge e) (ha : G.Adj C.a C.b) :
    Nonempty (Rails C) := by
  have hAB := cap_port_ne C
  obtain ⟨c,hcB,hcU,hA⟩ := third_neighbor hc ha C.au
    (fun h=>C.hu (h ▸ C.b.property))
  obtain ⟨d,hdA,hdV,hB⟩ := third_neighbor hc ha.symm C.bv
    (fun h=>C.hv (h ▸ C.a.property))
  have hac : G.Adj C.a c := (hA c).mpr (Or.inr (Or.inr rfl))
  have hbd : G.Adj C.b d := (hB d).mpr (Or.inr (Or.inr rfl))
  have hcS : c∈S := by
    by_contra hn
    exact hcU (C.portUnique C.a C.a.property c C.u hn C.hu hac C.au)
  have hdS : d∈S := by
    by_contra hn
    exact hdV (C.portUnique C.b C.b.property d C.v hn C.hv hbd C.bv)
  have hC : c∈rest C := ⟨hcS,hac.ne.symm,hcB⟩
  have hD : d∈rest C := ⟨hdS,hdA,hbd.ne.symm⟩
  have hne : c≠d := by
    rintro rfl
    obtain ⟨z,hzA,hzB,hz⟩ := third_neighbor hc hac.symm hbd.symm hAB
    have hcz : G.Adj c z := (hz z).mpr (Or.inr (Or.inr rfl))
    have hzS : z∈S := by
      by_contra hn
      rcases C.cross c hcS z hn hcz with e|e
      · exact hC.2.1 e.1
      · exact hC.2.2 e.1
    let A : Set V := {x | x∈rest C ∧ x≠c}
    have hzA' : z∈A := ⟨⟨hzS,hzA,hzB⟩,hcz.ne.symm⟩
    have hcA' : c∉A := fun h=>h.2 rfl
    have hCut (x : V) (hx : x∈A) (y : V) (hy : y∉A) (h : G.Adj x y) :
        s(x,y)=s(z,c) := by
      have hxS : x∈rest C := hx.1
      by_cases hyS : y∈S
      · by_cases hyc : y=c
        · subst y
          rcases (hz x).mp h.symm with e|e|e
          · exact (hxS.2.1 e).elim
          · exact (hxS.2.2 e).elim
          · rw [e]
        · by_cases hya : y=C.a.val
          · rw [hya] at h
            rcases (hA x).mp h.symm with e|e|e
            · exact (hxS.2.2 e).elim
            · exact (C.hu (e ▸ hxS.1)).elim
            · exact (hx.2 e).elim
          · by_cases hyb : y=C.b.val
            · rw [hyb] at h
              rcases (hB x).mp h.symm with e|e|e
              · exact (hxS.2.1 e).elim
              · exact (C.hv (e ▸ hxS.1)).elim
              · exact (hx.2 e).elim
            · exact (hy ⟨⟨hyS,hya,hyb⟩,hyc⟩).elim
      · rcases C.cross x hxS.1 y hyS h with e|e
        · exact (hxS.2.1 e.1).elim
        · exact (hxS.2.2 e.1).elim
    exact hb _ (G.mem_edgeSet.mpr hcz.symm)
      (cut_single_bridge hcz.symm A hzA' hcA' hCut)
  exact ⟨⟨⟨c,hC⟩,⟨d,hD⟩,fun e=>hne (congrArg Subtype.val e),ha,hA,hB⟩⟩

def Rails.strip {C : Boundary G S} (r : Rails C) : Boundary G (rest C) := by
  refine ⟨r.c,r.d,C.a,C.b,a_not_rest C,b_not_rest C,r.cd,cap_port_ne C,
    r.first.symm,r.second.symm,?_⟩
  intro x hx y hy h
  have hX := (rest_mem C x).mp hx
  have hy' : y∈S := by
    by_contra hn
    rcases C.cross x hX.1 y hn h with e|e
    · exact hX.2.1 e.1
    · exact hX.2.2 e.1
  by_cases e : y=C.a.val
  · have hA : G.Adj C.a x := by rw [e] at h; exact h.symm
    refine Or.inl ⟨?_,e⟩
    rcases (r.at_a x).mp hA with E|E|E
    · exact (hX.2.2 E).elim
    · exact (C.hu (E ▸ hX.1)).elim
    · exact E
  · have e' : y=C.b.val := by
      by_contra hn
      exact hy ((rest_mem C y).mpr ⟨hy',e,hn⟩)
    have hB : G.Adj C.b x := by rw [e'] at h; exact h.symm
    refine Or.inr ⟨?_,e'⟩
    rcases (r.at_b x).mp hB with E|E|E
    · exact (hX.2.1 E).elim
    · exact (C.hv (E ▸ hX.1)).elim
    · exact E

theorem strip_smaller [Fintype S] (C : Boundary G S) [Fintype (rest C)] :
    Fintype.card (rest C) < Fintype.card S := by
  let f (x : rest C) : S := ⟨x.val,x.property.1⟩
  apply Fintype.card_lt_of_injective_not_surjective f
  · intro x y h
    have e := congrArg (fun z : S => z.val) h
    exact Subtype.ext e
  · intro h
    obtain ⟨x,e⟩ := h C.a
    exact x.property.2.1 (congrArg Subtype.val e)
end H1TwoWire


-- H1TwoWirePatch
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Set V}
variable {C : Boundary G S} (r : Rails C)
variable [DecidableEq S] [DecidableEq (rest C)]
variable [DecidableEq (Option S)] [DecidableEq (Option (rest C))]

def restIn : rest C ↪ S where
  toFun x := ⟨x.val,x.property.1⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun w : S => w.val) h)

def capIn : Option (rest C) ↪ Option S where
  toFun := Option.map restIn
  inj' := by intro a b h; cases a <;> cases b <;> simp_all [Option.map,restIn,Subtype.ext_iff]

abbrev Rails.cS : S := restIn r.c
abbrev Rails.dS : S := restIn r.d

def patchVertex (r : Rails C) (i : Fin 5) : Option S :=
  if i=0 then some r.cS else if i=1 then some r.dS else if i=2 then some C.a else if i=3 then some C.b else none

def patchEmb (r : Rails C) : Fin 5 ↪ Option S where
  toFun := patchVertex r
  inj' := by
    have hcd : r.cS≠r.dS := fun e => r.cd (restIn.injective e)
    have hca : r.cS≠C.a := fun e => r.c.property.2.1 (congrArg Subtype.val e)
    have hcb : r.cS≠C.b := fun e => r.c.property.2.2 (congrArg Subtype.val e)
    have hda : r.dS≠C.a := fun e => r.d.property.2.1 (congrArg Subtype.val e)
    have hdb : r.dS≠C.b := fun e => r.d.property.2.2 (congrArg Subtype.val e)
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl |
      exact False.elim (by simpa [patchVertex,hcd,hcd.symm,hca,hca.symm,hcb,hcb.symm,
        hda,hda.symm,hdb,hdb.symm,C.ab,C.ab.symm] using h)

def oldPatch : Finset (Sym2 (Fin 5)) := {s(0,4),s(1,4)}
def shutPatch : Finset (Sym2 (Fin 5)) := {s(0,2),s(2,3),s(3,1)}
def openPatch : Finset (Sym2 (Fin 5)) := {s(0,2),s(2,4),s(4,3),s(3,1)}
def extraPatch : Finset (Sym2 (Fin 5)) := {s(2,3),s(3,4),s(4,2)}

def liftPatch (r : Rails C) (P : Finset (Sym2 (Fin 5))) : Finset (Sym2 (Option S)) :=
  P.map (patchEmb r).sym2Map

theorem patch_card (P : Finset (Sym2 (Fin 5))) : (liftPatch r P).card=P.card :=
  Finset.card_map _

private theorem patch_inc_present (P : Finset (Sym2 (Fin 5))) (i : Fin 5) :
    ((liftPatch r P).filter (patchEmb r i∈·)).card=(P.filter (i∈·)).card := by
  classical
  have h (e : Sym2 (Fin 5)) : patchEmb r i∈(patchEmb r).sym2Map e ↔ i∈e := by
    rw [Function.Embedding.sym2Map_apply,Sym2.mem_map]
    exact ⟨fun ⟨j,hj,e⟩ => (patchEmb r).injective e ▸ hj,fun h => ⟨i,h,rfl⟩⟩
  rw [liftPatch,Finset.filter_map,Finset.card_map]
  congr 1
  ext e
  simp only [Finset.mem_filter,Function.comp_apply,h]

private theorem patch_inc_absent (P : Finset (Sym2 (Fin 5))) (x : Option S)
    (h : ∀ i, patchEmb r i≠x) : ((liftPatch r P).filter (x∈·)).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp he
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨i,_,e⟩ := Sym2.mem_map.mp hb
  exact h i e

theorem patch_shut_parity (x : Option S) :
    ((liftPatch r shutPatch).filter (x∈·)).card%2 =
      ((liftPatch r oldPatch).filter (x∈·)).card%2 := by
  by_cases h : ∃ i, patchEmb r i=x
  · obtain ⟨i,rfl⟩ := h
    rw [patch_inc_present r,patch_inc_present r]
    exact (show ∀ i : Fin 5, (shutPatch.filter (i∈·)).card%2=(oldPatch.filter (i∈·)).card%2 by decide +kernel) i
  · rw [patch_inc_absent r _ _ (fun i hi => h ⟨i,hi⟩),
      patch_inc_absent r _ _ (fun i hi => h ⟨i,hi⟩)]

theorem patch_open_parity (x : Option S) :
    ((liftPatch r openPatch).filter (x∈·)).card%2 =
      ((liftPatch r oldPatch).filter (x∈·)).card%2 := by
  by_cases h : ∃ i, patchEmb r i=x
  · obtain ⟨i,rfl⟩ := h
    rw [patch_inc_present r,patch_inc_present r]
    exact (show ∀ i : Fin 5, (openPatch.filter (i∈·)).card%2=(oldPatch.filter (i∈·)).card%2 by decide +kernel) i
  · rw [patch_inc_absent r _ _ (fun i hi => h ⟨i,hi⟩),
      patch_inc_absent r _ _ (fun i hi => h ⟨i,hi⟩)]

theorem patch_extra_even (x : Option S) : Even ((liftPatch r extraPatch).filter (x∈·)).card := by
  by_cases h : ∃ i, patchEmb r i=x
  · obtain ⟨i,rfl⟩ := h
    rw [patch_inc_present r]
    have e (i : Fin 5) : (extraPatch.filter (i∈·)).card%2=0 :=
      (show ∀ i : Fin 5, (extraPatch.filter (i∈·)).card%2=0 by decide +kernel) i
    exact Nat.even_iff.mpr (e i)
  · rw [patch_inc_absent r _ _ (fun i hi => h ⟨i,hi⟩)]
    exact ⟨0,rfl⟩

theorem replace_parity {A : Type*} [DecidableEq A]
    (E I W : Finset (Sym2 A)) (hI : I⊆E) (hd : Disjoint (E\I) W)
    (h : ∀ x : A, Even (E.filter (x∈·)).card)
    (hl : ∀ x : A, (I.filter (x∈·)).card%2=(W.filter (x∈·)).card%2) :
    ∀ x : A, Even (((E\I)∪W).filter (x∈·)).card := by
  intro x
  have h₁ : Disjoint ((E\I).filter (x∈·)) (I.filter (x∈·)) :=
    disjoint_sdiff_self_left.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h₂ : Disjoint ((E\I).filter (x∈·)) (W.filter (x∈·)) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hC : (E.filter (x∈·)).card = ((E\I).filter (x∈·)).card+(I.filter (x∈·)).card := by
    nth_rw 1 [← Finset.sdiff_union_of_subset hI]
    rw [Finset.filter_union,Finset.card_union_of_disjoint h₁]
  have H := Nat.even_iff.mp (h x)
  rw [hC] at H
  apply Nat.even_iff.mpr
  rw [Finset.filter_union,Finset.card_union_of_disjoint h₂]
  have he := hl x
  omega
end
end H1TwoWire


-- H1TwoWirePatchPhysical
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Set V}
variable {C : Boundary G S} (r : Rails C)
variable [Fintype S] [DecidableEq S] [Fintype (rest C)] [DecidableEq (rest C)]
variable [Fintype (Option S)] [DecidableEq (Option S)] [DecidableRel (capGraph G S).Adj]
variable [Fintype (Option (rest C))] [DecidableEq (Option (rest C))]
variable [DecidableRel (capGraph G (rest C)).Adj]

def liftOld (p : Finset (Sym2 (Option (rest C)))) : Finset (Sym2 (Option S)) :=
  p.map (capIn (C:=C)).sym2Map

def innerStubs : Finset (Sym2 (Option (rest C))) := {stub r.c,stub r.d}
def outStubs : Finset (Sym2 (Option S)) := {stub C.a,stub C.b}
def base (p : Finset (Sym2 (Option (rest C)))) : Finset (Sym2 (Option S)) :=
  liftOld (p\innerStubs r)

theorem lifted_old (p : Finset (Sym2 (Option (rest C)))) :
    liftOld (innerStubs r) = liftPatch r oldPatch := by
  classical
  ext e
  simp only [liftOld,innerStubs,liftPatch,oldPatch,Finset.map_insert,Finset.map_singleton]
  rfl

theorem base_eq (p : Finset (Sym2 (Option (rest C)))) :
    base r p = liftOld p\liftPatch r oldPatch := by
  rw [←lifted_old r p]
  unfold base liftOld
  ext e
  simp only [Finset.mem_map,Finset.mem_sdiff]
  constructor
  · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro ⟨w,hw,he⟩
    exact hz' ((capIn (C:=C)).sym2Map.injective he ▸ hw)
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    exact ⟨z,⟨hz,fun hh=>h ⟨z,hh,rfl⟩⟩,rfl⟩

theorem lift_even (p : Finset (Sym2 (Option (rest C))))
    (h : ∀ v, Even (p.filter (v∈·)).card) :
    ∀ v, Even (((liftOld (C:=C) p).filter (v∈·)).card) := by
  classical
  intro v
  by_cases hv : ∃ x, capIn (C:=C) x=v
  · obtain ⟨x,rfl⟩ := hv
    have same (z : Sym2 (Option (rest C))) : capIn (C:=C) x∈(capIn (C:=C)).sym2Map z ↔ x∈z := by
      rw [Function.Embedding.sym2Map_apply,Sym2.mem_map]
      exact ⟨fun ⟨y,hy,h⟩ => (capIn (C:=C)).injective h ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
    unfold liftOld
    rw [Finset.filter_map,Finset.card_map]
    convert h x using 2
    ext z
    simp only [Finset.mem_filter,Function.comp_apply,same]
  · have e : (liftOld (C:=C) p).filter (v∈·)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,hv'⟩ := Finset.mem_filter.mp he
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨q,hz,e⟩ := Sym2.mem_map.mp hv'
      exact hv ⟨q,e⟩
    rw [e,Finset.card_empty]
    exact ⟨0,rfl⟩

private theorem roots_stubs (p : Finset (Sym2 (Option (rest C))))
    (h : p⊆(capGraph G (rest C)).edgeFinset) :
    (p.filter (none∈·)) ⊆ innerStubs r := by
  intro e he
  obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hg : (capGraph G (rest C)).Adj x y := SimpleGraph.mem_edgeFinset.mp (h hm)
    cases x <;> cases y
    · exact (hg.ne rfl).elim
    · rename_i y
      rcases (cap_stub r.strip y).mp hg.symm with e|e
      · have hh : y=r.c := e
        subst y
        unfold innerStubs
        rw [Sym2.eq_swap]
        exact Finset.mem_insert_self _ _
      · have hh : y=r.d := e
        subst y
        unfold innerStubs
        rw [Sym2.eq_swap]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rename_i x
      rcases (cap_stub r.strip x).mp hg with e|e
      · have hh : x=r.c := e
        subst x
        exact Finset.mem_insert_self _ _
      · have hh : x=r.d := e
        subst x
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · simp [Sym2.mem_iff] at ht

theorem both_or_neither (p : Finset (Sym2 (Option (rest C))))
    (h : p⊆(capGraph G (rest C)).edgeFinset ∧ ∀ v, Even (p.filter (v∈·)).card) :
    (innerStubs r⊆p) ∨ Disjoint (innerStubs r) p := by
  classical
  let F := p.filter (none∈·)
  have hh : F⊆innerStubs r := roots_stubs r p h.1
  have hStubs : (innerStubs r).card=2 := by
    have H := congrArg Finset.card (lifted_old r p)
    have h : (liftOld (innerStubs r)).card=(innerStubs r).card := by simp only [liftOld,Finset.card_map]
    rw [h,patch_card] at H
    exact H.trans (by decide +kernel)
  have hc : F.card≤2 := (Finset.card_le_card hh).trans hStubs.le
  obtain ⟨m,hm⟩ := h.2 none
  change F.card=m+m at hm
  by_cases hn : F.card=0
  · apply Or.inr
    apply Finset.disjoint_left.mpr
    intro e he hp
    have hx : none∈e := by
      change e∈{stub r.c,stub r.d} at he
      rcases Finset.mem_insert.mp he with rfl|he
      · simp [stub]
      · obtain rfl := Finset.mem_singleton.mp he
        simp [stub]
    have H : e∈F := Finset.mem_filter.mpr ⟨hp,hx⟩
    rw [Finset.card_eq_zero.mp hn] at H
    exact Finset.notMem_empty _ H
  · have hC : F.card=2 := by omega
    have eq := Finset.eq_of_subset_of_card_le hh (by omega : (innerStubs r).card≤F.card)
    exact Or.inl (fun e he => (Finset.mem_filter.mp (eq.symm ▸ he)).1)

theorem base_valid (p : Finset (Sym2 (Option (rest C))))
    (h : p⊆(capGraph G (rest C)).edgeFinset) :
    base r p⊆(capGraph G S).edgeFinset := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨hz₁,hz₂⟩ := Finset.mem_sdiff.mp hz
  induction z using Sym2.inductionOn with
  | hf a b =>
    have he : (capGraph G (rest C)).Adj a b := SimpleGraph.mem_edgeFinset.mp (h hz₁)
    cases a with
    | none =>
      cases b
      · exact (he.ne rfl).elim
      · exact (hz₂ (roots_stubs r p h (Finset.mem_filter.mpr ⟨hz₁,by simp⟩))).elim
    | some x =>
      cases b with
      | none => exact (hz₂ (roots_stubs r p h (Finset.mem_filter.mpr ⟨hz₁,by simp⟩))).elim
      | some y =>
        apply SimpleGraph.mem_edgeFinset.mpr
        change (capGraph G S).Adj (some (restIn x)) (some (restIn y))
        exact (cap_some_some _ _).mpr ((cap_some_some x y).mp he)


theorem base_avoids (p : Finset (Sym2 (Option (rest C)))) (e : Sym2 (Option S))
    (he : e∈base r p) : some C.a∉e ∧ some C.b∉e := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp he
  constructor
  · rintro h
    obtain ⟨q,hq,h⟩ := Sym2.mem_map.mp h
    cases q with
    | none => cases h
    | some q =>
      have e : restIn q=C.a := Option.some.inj h
      exact q.property.2.1 (congrArg (fun v : S=>v.val) e)
  · rintro h
    obtain ⟨q,hq,h⟩ := Sym2.mem_map.mp h
    cases q with
    | none => cases h
    | some q =>
      have e : restIn q=C.b := Option.some.inj h
      exact q.property.2.2 (congrArg (fun v : S=>v.val) e)

theorem patch_touch (P : Finset (Sym2 (Fin 5)))
    (hP : ∀ z∈P, (2 : Fin 5)∈z ∨ (3 : Fin 5)∈z) :
    ∀ z∈liftPatch r P, some C.a∈z ∨ some C.b∈z := by
  intro z h
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp h
  exact (hP e he).imp (fun h=>Sym2.mem_map.mpr ⟨2,h,rfl⟩)
    (fun h=>Sym2.mem_map.mpr ⟨3,h,rfl⟩)

theorem base_disjoint (p : Finset (Sym2 (Option (rest C)))) (P : Finset (Sym2 (Fin 5)))
    (h : ∀ z∈P, (2 : Fin 5)∈z ∨ (3 : Fin 5)∈z) :
    Disjoint (base r p) (liftPatch r P) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have h₀ := base_avoids r p e he
  exact (patch_touch r P h e he').elim h₀.1 h₀.2

theorem patch_edges :
    liftPatch r shutPatch ⊆ (capGraph G S).edgeFinset ∧
      liftPatch r openPatch ⊆ (capGraph G S).edgeFinset ∧
      liftPatch r extraPatch ⊆ (capGraph G S).edgeFinset := by
  have ac : s(some r.cS,some C.a)∈(capGraph G S).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ((cap_some_some _ _).mpr r.first.symm)
  have bd : s(some C.b,some r.dS)∈(capGraph G S).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ((cap_some_some _ _).mpr r.second)
  have ab : s(some C.a,some C.b)∈(capGraph G S).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ((cap_some_some _ _).mpr r.across)
  have w₂ : stub C.a∈(capGraph G S).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ((cap_stub C C.a).mpr (Or.inl rfl))
  have w₃ : s(none,some C.b)∈(capGraph G S).edgeFinset := by
    rw [Sym2.eq_swap]
    exact SimpleGraph.mem_edgeFinset.mpr ((cap_stub C C.b).mpr (Or.inr rfl))
  have w₄ : s(some C.b,none)∈(capGraph G S).edgeFinset := by rwa [Sym2.eq_swap]
  have w₅ : s(none,some C.a)∈(capGraph G S).edgeFinset := by rw [Sym2.eq_swap];exact w₂
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
    simp only [shutPatch,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact ac
    · exact ab
    · exact bd
  · intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
    simp only [openPatch,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ac
    · exact w₂
    · exact w₃
    · exact bd
  · intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
    simp only [extraPatch,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact ab
    · exact w₄
    · exact w₅

def reverseRow (p : Finset (Sym2 (Option (rest C)))) (b : Bool) : Finset (Sym2 (Option S)) :=
  base r p ∪ liftPatch r (if b then openPatch else shutPatch)

theorem reverseRow_valid (p : Finset (Sym2 (Option (rest C)))) (b : Bool)
    (h : p⊆(capGraph G (rest C)).edgeFinset ∧ ∀ v, Even (p.filter (v∈·)).card)
    (hI : innerStubs r⊆p) :
    reverseRow r p b⊆(capGraph G S).edgeFinset ∧
      ∀ v, Even ((reverseRow r p b).filter (v∈·)).card := by
  have hpatch : liftPatch r oldPatch⊆liftOld p := by
    rw [←lifted_old r p]
    exact Finset.map_subset_map.mpr hI
  have hdis : Disjoint (base r p) (liftPatch r (if b then openPatch else shutPatch)) :=
    base_disjoint r p _ (by
      cases b
      · exact (show ∀ z∈shutPatch, (2 : Fin 5)∈z ∨ (3 : Fin 5)∈z by decide +kernel)
      · exact (show ∀ z∈openPatch, (2 : Fin 5)∈z ∨ (3 : Fin 5)∈z by decide +kernel))
  refine ⟨Finset.union_subset (base_valid r p h.1) (by cases b;exact (patch_edges r).1;exact (patch_edges r).2.1),?_⟩
  intro x
  unfold reverseRow
  rw [base_eq]
  rw [base_eq] at hdis
  apply replace_parity _ _ _ hpatch hdis (lift_even p h.2)
  intro v
  cases b
  · exact (patch_shut_parity r v).symm
  · exact (patch_open_parity r v).symm

theorem reverseRow_card (p : Finset (Sym2 (Option (rest C)))) (b : Bool)
    (hI : innerStubs r⊆p) :
    (reverseRow r p b).card=p.card+(if b then 2 else 1) := by
  have hpatch : liftPatch r oldPatch⊆liftOld p := by
    rw [←lifted_old r p]
    exact Finset.map_subset_map.mpr hI
  have hd : Disjoint (base r p) (liftPatch r (if b then openPatch else shutPatch)) :=
    base_disjoint r p _ (by
      cases b
      · exact (show ∀ z∈shutPatch, (2 : Fin 5)∈z ∨ (3 : Fin 5)∈z by decide +kernel)
      · exact (show ∀ z∈openPatch, (2 : Fin 5)∈z ∨ (3 : Fin 5)∈z by decide +kernel))
  have h := Finset.card_sdiff_add_card_eq_card hpatch
  rw [←base_eq,patch_card,liftOld,Finset.card_map] at h
  have hp : oldPatch.card=2 := by decide +kernel
  rw [hp] at h
  rw [reverseRow,Finset.card_union_of_disjoint hd,patch_card]
  cases b
  · change (base r p).card+shutPatch.card=p.card+1
    rw [show shutPatch.card=3 by decide +kernel]
    omega
  · change (base r p).card+openPatch.card=p.card+2
    rw [show openPatch.card=4 by decide +kernel]
    omega

end
end H1TwoWire


-- H1TwoWireReverse
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Set V}
variable {C : Boundary G S} (r : Rails C)
variable [Fintype S] [DecidableEq S] [Fintype (rest C)] [DecidableEq (rest C)]
variable [Fintype (Option S)] [DecidableEq (Option S)] [DecidableRel (capGraph G S).Adj]
variable [Fintype (Option (rest C))] [DecidableEq (Option (rest C))]
variable [DecidableRel (capGraph G (rest C)).Adj]

abbrev InRow (C : Boundary G S) := Finset (Sym2 (Option (rest C)))
abbrev OutRow (S : Set V) := Finset (Sym2 (Option S))
def newStub : Sym2 (Option S) := stub C.a
def oldStub : Sym2 (Option (rest C)) := stub r.c

private theorem patch_stub (P : Finset (Sym2 (Fin 5))) :
    newStub (C:=C)∈liftPatch r P ↔ s((2 : Fin 5),4)∈P := by
  classical
  change (patchEmb r).sym2Map s((2 : Fin 5),4) ∈ P.map (patchEmb r).sym2Map ↔ _
  exact Finset.mem_map' (patchEmb r).sym2Map

private theorem base_no_stub (p : InRow C) : newStub (C:=C)∉base r p := by
  intro h
  exact (base_avoids r p _ h).1 (by simp [newStub,stub])

theorem reverse_stub (p : InRow C) (b : Bool) :
    newStub (C:=C)∈reverseRow r p b ↔ b=true := by
  rw [reverseRow,Finset.mem_union,or_iff_right (base_no_stub r p),patch_stub]
  cases b <;> decide +kernel

theorem extra_stub : newStub (C:=C)∈liftPatch r extraPatch := by
  rw [patch_stub]
  decide +kernel

theorem idleRow_valid (p : InRow C) (h : p⊆(capGraph G (rest C)).edgeFinset ∧
    ∀ x, Even (p.filter (x∈·)).card) (hs : oldStub r∉p) :
    base r p⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (((base r p).filter (x∈·)).card) := by
  have hd : Disjoint (innerStubs r) p :=
    (both_or_neither r p h).resolve_left (fun H=>hs (H (Finset.mem_insert_self _ _)))
  have he := Finset.sdiff_eq_self_of_disjoint hd.symm
  exact ⟨base_valid r p h.1,by simpa only [base,he] using lift_even p h.2⟩

theorem idleRow_card (p : InRow C) (h : p⊆(capGraph G (rest C)).edgeFinset ∧
    ∀ x, Even (p.filter (x∈·)).card) (hs : oldStub r∉p) :
    (base r p).card=p.card := by
  have hd : Disjoint (innerStubs r) p :=
    (both_or_neither r p h).resolve_left (fun H=>hs (H (Finset.mem_insert_self _ _)))
  rw [base,Finset.sdiff_eq_self_of_disjoint hd.symm,liftOld,Finset.card_map]

theorem both_old (p : InRow C) (h : p⊆(capGraph G (rest C)).edgeFinset ∧
    ∀ x, Even (p.filter (x∈·)).card) (hs : oldStub r∈p) : innerStubs r⊆p :=
  (both_or_neither r p h).resolve_right (fun H=>
    Finset.disjoint_left.mp H (Finset.mem_insert_self _ _) hs)

private def newPatch : Finset (Sym2 (Fin 5)) := shutPatch∪openPatch
private theorem union_patches :
    shutPatch∪extraPatch=newPatch ∧ openPatch∪extraPatch=newPatch := by decide +kernel

private theorem new_patch_sets :
    liftPatch r newPatch = {s(some r.cS,some C.a),s(some C.b,some r.dS),
      s(some C.a,some C.b),stub C.a,stub C.b} := by
  classical
  have h : newPatch = {s((0 : Fin 5),2),s(3,1),s(2,3),s(2,4),s(3,4)} := by decide +kernel
  rw [h]
  simp only [liftPatch,Finset.map_insert,Finset.map_singleton]
  rfl

theorem cap_edge_cases (e : Sym2 (Option S)) (he : e∈(capGraph G S).edgeFinset) :
    e∈liftPatch r newPatch ∨
    ∃ z∈(capGraph G (rest C)).edgeFinset, z∉innerStubs r ∧ (capIn (C:=C)).sym2Map z=e := by
  classical
  induction e using Sym2.inductionOn with
  | hf x y =>
    have h : (capGraph G S).Adj x y := SimpleGraph.mem_edgeFinset.mp he
    cases x <;> cases y
    · exact (h.ne rfl).elim
    · rename_i y
      apply Or.inl
      rw [new_patch_sets,Sym2.eq_swap]
      rcases (cap_stub C y).mp h.symm with rfl|rfl <;> simp [stub]
    · rename_i x
      apply Or.inl
      rw [new_patch_sets]
      rcases (cap_stub C x).mp h with rfl|rfl <;> simp [stub]
    · rename_i x y
      have h' := (cap_some_some x y).mp h
      have holder (x y : S) (hx : x=C.a ∨ x=C.b) (h : G.Adj x y) :
          s(some x,some y)∈liftPatch r newPatch := by
        rw [new_patch_sets]
        rcases hx with rfl|rfl
        · rcases (r.at_a y.val).mp h with e|e|e
          · have E : y=C.b := Subtype.ext e
            subst y
            simp
          · exact (C.hu (e ▸ y.property)).elim
          · have E : y=r.cS := Subtype.ext e
            subst y
            rw [Sym2.eq_swap]
            simp
        · rcases (r.at_b y.val).mp h with e|e|e
          · have E : y=C.a := Subtype.ext e
            subst y
            rw [Sym2.eq_swap]
            simp
          · exact (C.hv (e ▸ y.property)).elim
          · have E : y=r.dS := Subtype.ext e
            subst y
            simp
      by_cases hx : x=C.a ∨ x=C.b
      · exact Or.inl (holder _ _ hx h')
      · by_cases hy : y=C.a ∨ y=C.b
        · exact Or.inl (Sym2.eq_swap ▸ holder _ _ hy h'.symm)
        · have hx' : x.val∈rest C := ⟨x.property,fun h=>hx (Or.inl (Subtype.ext h)),
            fun h=>hx (Or.inr (Subtype.ext h))⟩
          have hy' : y.val∈rest C := ⟨y.property,fun h=>hy (Or.inl (Subtype.ext h)),
            fun h=>hy (Or.inr (Subtype.ext h))⟩
          let u : rest C := ⟨x.val,hx'⟩
          let v : rest C := ⟨y.val,hy'⟩
          refine Or.inr ⟨s(some u,some v),
            SimpleGraph.mem_edgeFinset.mpr ((cap_some_some u v).mpr h'),?_,rfl⟩
          intro H
          simp only [innerStubs,Finset.mem_insert,Finset.mem_singleton] at H
          rcases H with h|h
          · have hn : none∈s(some u,some v) := h.symm ▸ (show none∈stub r.c by simp [stub])
            simpa [Sym2.mem_iff] using hn
          · have hn : none∈s(some u,some v) := h.symm ▸ (show none∈stub r.d by simp [stub])
            simpa [Sym2.mem_iff] using hn

private def idle (xs : List (InRow C)) : List (OutRow S) := xs.map (base r)

private theorem base_covers (p : InRow C) {z : Sym2 (Option (rest C))}
    (hz : z∈p) (hn : z∉innerStubs r) :
    (capIn (C:=C)).sym2Map z∈base r p :=
  Finset.mem_map.mpr ⟨z,Finset.mem_sdiff.mpr ⟨hz,hn⟩,rfl⟩

theorem reverse_family (ps : List (InRow C)) (h : NativeCover (capGraph G (rest C)) ps)
    (n : Fin 2) (hn : traffic ps (oldStub r)=1+n.val)
    (w : Fin 2) (hw : n.val+w.val≤1) :
    ∃ qs : List (OutRow S), NativeCover (capGraph G S) qs ∧
      traffic qs (newStub (C:=C))=1+w.val ∧
      loads Finset.card qs+n.val = loads Finset.card ps+4+w.val := by
  classical
  let pred (p : InRow C) : Bool := decide (oldStub r∈p)
  let yes := ps.filter pred
  let no := ps.filter fun p => !pred p
  have hlen : yes.length=1+n.val := hn
  have hPart : (yes++no).Perm ps := List.filter_append_perm pred ps
  have yesValid (p : InRow C) (hp : p∈yes) :
      (p⊆(capGraph G (rest C)).edgeFinset ∧ ∀ x, Even (p.filter (x∈·)).card) ∧ innerStubs r⊆p := by
    obtain ⟨he,hs⟩ := List.mem_filter.mp hp
    exact ⟨h.1 p he,both_old r p (h.1 p he) (of_decide_eq_true hs)⟩
  have noValid (p : InRow C) (hp : p∈no) :
      (p⊆(capGraph G (rest C)).edgeFinset ∧ ∀ x, Even (p.filter (x∈·)).card) ∧ oldStub r∉p := by
    obtain ⟨he,hs⟩ := List.mem_filter.mp hp
    refine ⟨h.1 p he,?_⟩
    simpa [pred] using hs
  have hIdle (q : OutRow S) (hq : q∈idle r no) :
      (q⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (q.filter (x∈·)).card) ∧ newStub (C:=C)∉q := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ⟨idleRow_valid r p (noValid p hp).1 (noValid p hp).2,base_no_stub r p⟩
  have hIdleMass : loads Finset.card (idle r no)=loads Finset.card no := by
    unfold loads idle
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact idleRow_card r p (noValid p hp).1 (noValid p hp).2
  have hIdleTraffic : traffic (idle r no) (newStub (C:=C))=0 := by
    unfold traffic
    have hE : (idle r no).filter (fun z=>decide (newStub (C:=C)∈z))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hz
      exact (hIdle z h₁).2 (of_decide_eq_true h₂)
    rw [hE]
    rfl
  have hCost : loads Finset.card yes + loads Finset.card no=loads Finset.card ps := by
    have hP := (hPart.map Finset.card).sum_eq
    simpa only [loads,List.map_append,List.sum_append] using hP
  have assembly (out : List (OutRow S))
      (valid : ∀ q∈out,q⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (q.filter (x∈·)).card)
      (front : ∀ e∈liftPatch r newPatch, ∃ q∈out,e∈q)
      (core : ∀ p∈yes, ∃ q∈out, base r p⊆q)
      (mass : loads Finset.card out+n.val=loads Finset.card yes+4+w.val)
      (load : traffic out (newStub (C:=C))=1+w.val) :
      ∃ qs : List (OutRow S), NativeCover (capGraph G S) qs ∧
        traffic qs (newStub (C:=C))=1+w.val ∧
        loads Finset.card qs+n.val = loads Finset.card ps+4+w.val := by
    refine ⟨out++idle r no,⟨?_,?_⟩,?_,?_⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (valid q) (fun e=>(hIdle q e).1)
    · intro e he
      rcases cap_edge_cases r e he with hE|⟨z,hz,hn,hEq⟩
      · obtain ⟨q,hq,hm⟩ := front e hE
        exact ⟨q,List.mem_append_left _ hq,hm⟩
      · obtain ⟨p,hP,hz'⟩ := h.2 z hz
        rcases List.mem_append.mp (hPart.mem_iff.mpr hP) with hp|hp
        · obtain ⟨q,hq,hsub⟩ := core p hp
          exact ⟨q,List.mem_append_left _ hq,hsub (hEq ▸ base_covers r p hz' hn)⟩
        · exact ⟨base r p,List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩),hEq ▸ base_covers r p hz' hn⟩
    · unfold traffic at *
      rw [List.filter_append,List.length_append,hIdleTraffic,load,Nat.add_zero]
    · simp only [loads,List.map_append,List.sum_append] at *
      omega
  fin_cases n
  · obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hlen
    let b : Bool := w=1
    let A := reverseRow r p b
    let B := liftPatch r extraPatch
    have vp := yesValid p (by rw [hp];simp)
    have vA := reverseRow_valid r p b vp.1 vp.2
    have vB : B⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (B.filter (x∈·)).card :=
      ⟨(patch_edges r).2.2,patch_extra_even r⟩
    apply assembly [A,B]
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      exact hq.elim (fun e=>e.symm ▸ vA) (fun e=>e.symm ▸ vB)
    · intro e he
      have use : e∈liftPatch r (if b then openPatch else shutPatch) ∨ e∈B := by
        have ht : (if b then openPatch else shutPatch)∪extraPatch=newPatch := by
          cases b
          · exact union_patches.1
          · exact union_patches.2
        rw [←ht,liftPatch,Finset.map_union] at he
        exact Finset.mem_union.mp he
      exact use.elim (fun e' => ⟨A,by simp,Finset.mem_union_right _ e'⟩)
        (fun e' => ⟨B,by simp,e'⟩)
    · intro q hq
      have eq : q=p := List.mem_singleton.mp (hp ▸ hq)
      subst q
      exact ⟨A,by simp,Finset.subset_union_left⟩
    · have hA := reverseRow_card r p b vp.2
      have hB : B.card=3 := (patch_card r extraPatch).trans (by decide +kernel)
      change A.card=p.card+(if b then 2 else 1) at hA
      rw [hp]
      change A.card+B.card+0=p.card+4+w.val
      fin_cases w <;> simp [b,hA,hB] <;> omega
    · have hA : newStub (C:=C)∈A ↔ b=true := reverse_stub r p b
      have hB : newStub (C:=C)∈B := extra_stub r
      fin_cases w <;> simp [traffic,hA,hB,b]
  · obtain ⟨p,q,hp⟩ : ∃ p q : InRow C, yes=[p,q] := ⟨_,_,List.eq_getElem_of_length_eq_two _ hlen⟩
    have hw' : w=0 := Fin.ext (by change 1+w.val≤1 at hw; omega : w.val=0)
    let A := reverseRow r p false
    let B := reverseRow r q true
    have vp := yesValid p (by rw [hp]; simp)
    have vq := yesValid q (by rw [hp]; simp)
    have vA := reverseRow_valid r p false vp.1 vp.2
    have vB := reverseRow_valid r q true vq.1 vq.2
    apply assembly [A,B]
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      exact hq.elim (fun e=>e.symm ▸ vA) (fun e=>e.symm ▸ vB)
    · intro e he
      have he' : e∈liftPatch r shutPatch ∨ e∈liftPatch r openPatch := by
        rw [newPatch,liftPatch,Finset.map_union] at he
        exact Finset.mem_union.mp he
      exact he'.elim (fun h=>⟨A,by simp,Finset.mem_union_right _ h⟩)
        (fun h=>⟨B,by simp,Finset.mem_union_right _ h⟩)
    · intro z hz
      rw [hp] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact ⟨A,by simp,Finset.subset_union_left⟩
      · exact ⟨B,by simp,Finset.subset_union_left⟩
    · have hA : A.card=p.card+1 := reverseRow_card r p false vp.2
      have hB : B.card=q.card+2 := reverseRow_card r q true vq.2
      rw [hp,hw']
      change A.card+B.card+1=(p.card+q.card)+4+0
      omega
    · have hA : newStub (C:=C)∈A ↔ false=true := reverse_stub r p false
      have hB : newStub (C:=C)∈B ↔ true=true := reverse_stub r q true
      simp [traffic,hA,hB,hw']
end
end H1TwoWire


-- H1TwoWireChain
namespace H1TwoWire
open SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

inductive StripChain : (S : Set V) → Boundary G S → Prop
  | done (S : Set V) (C : Boundary G S) (h : ¬G.Adj C.a C.b) : StripChain S C
  | step (S : Set V) (C : Boundary G S) (r : Rails C) :
      StripChain (rest C) r.strip → StripChain S C

private def shoreSize (S : Set V) : Nat := @Fintype.card S (Fintype.ofFinite S)

theorem strip_terminates (hc : ∀ v,G.degree v=3)
    (hb : ∀ e∈G.edgeSet,¬G.IsBridge e) (S : Set V) (C : Boundary G S) :
    StripChain G S C := by
  classical
  have h (n : Nat) (S : Set V) (C : Boundary G S) (hn : shoreSize S = n) :
      StripChain G S C := by
    induction n using Nat.strongRecOn generalizing S C with
    | ind n ih =>
      by_cases h : G.Adj C.a C.b
      · obtain ⟨r⟩ := adjacent_rails C hc hb h
        apply StripChain.step S C r
        have hSm : shoreSize (rest C) < n := by
          rw [←hn]
          exact @strip_smaller V G S (Fintype.ofFinite S) C (Fintype.ofFinite (rest C))
        exact ih _ hSm _ _ rfl
      · exact StripChain.done S C h
  exact h (shoreSize S) S C rfl
end
end H1TwoWire


-- H1TwoWirePoleBudget
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {S : Set V}
variable [Fintype S] [DecidableEq S]
variable [Fintype (Option S)] [DecidableEq (Option S)] [DecidableRel (capGraph G S).Adj]

theorem portSet_two (C : Boundary G S) : portSet G S=({C.a,C.b} : Set S) := by
  ext x
  change (∃ y∉S,G.Adj x.val y) ↔ x∈({C.a,C.b} : Set S)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (C.cross x x.property y hy hxy).imp
      (fun h=>Subtype.ext h.1) (fun h=>Subtype.ext h.1)
  · rintro (rfl|rfl)
    · exact ⟨C.u,C.hu,C.au⟩
    · exact ⟨C.v,C.hv,C.bv⟩

theorem degree_two_stubs (C : Boundary G S) (hG : ∀ v,G.degree v=3) :
    (∀ x : S,(capGraph G S).degree (some x)=3) ∧ (capGraph G S).degree none=2 := by
  refine ⟨?_,?_⟩
  · intro x
    exact (ncard_neighbor_eq_degree (capGraph G S) (some x)).symm.trans <|
      (cap_neighbors_ncard_some G S x C.portUnique).trans <|
      (ncard_neighbor_eq_degree G x.val).trans (hG x.val)
  · rw [←ncard_neighbor_eq_degree,cap_neighbors_ncard_none,portSet_two C]
    simp [C.ab]

private theorem cardOption (X : Type*) [Fintype X] [Fintype (Option X)] :
    Fintype.card (Option X)=Fintype.card X+1 := by
  classical
  have h := @Fintype.card_congr (Option X) (Option X)
    ‹Fintype (Option X)› instFintypeOption (Equiv.refl _)
  exact h.trans Fintype.card_option

theorem cap_edges_exact (C : Boundary G S) (hG : ∀ v,G.degree v=3) :
    2*(capGraph G S).edgeFinset.card=3*Fintype.card S+2 := by
  classical
  let H := capGraph G S
  obtain ⟨hd,hn⟩ := degree_two_stubs C hG
  have h := H.sum_degrees_eq_twice_card_edges
  have hh (v : Option S) : H.degree v=(if v=none then 2 else 3) := by
    cases v with
    | none => simpa using hn
    | some v => simpa using hd v
  have hE : ∑ v∈(Finset.univ : Finset (Option S)).erase none,H.degree v =
      3*Fintype.card S := by
    calc
      _ = ∑ v∈(Finset.univ : Finset (Option S)).erase none,(3 : Nat) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hh,if_neg (Finset.mem_erase.mp hv).1]
      _ = 3*Fintype.card S := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ none),cardOption,Nat.mul_comm]
  have he := Finset.sum_erase_add (Finset.univ : Finset (Option S)) (fun x => H.degree x) (Finset.mem_univ none)
  rw [hE,hn,h] at he
  exact he.symm

theorem rest_card_exact (C : Boundary G S) [Fintype (rest C)] :
    Fintype.card (rest C)+2=Fintype.card S := by
  classical
  have eq : rest C = (S\{C.a.val})\{C.b.val} := by
    ext v
    simp only [rest_mem,Set.mem_diff,Set.mem_singleton_iff]
    tauto
  have hb : C.b.val∈S\{C.a.val} := ⟨C.b.property,(cap_port_ne C).symm⟩
  have ha : C.a.val∈S := C.a.property
  have h₁ := Set.ncard_sdiff_singleton_add_one ha
  have h₂ := Set.ncard_sdiff_singleton_add_one hb
  rw [←eq] at h₂
  have hS : S.ncard=Fintype.card S := by rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  have hR : (rest C).ncard=Fintype.card (rest C) := by rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  rw [hS] at h₁
  rw [hR] at h₂
  omega

variable {C : Boundary G S} (r : Rails C)
variable [Fintype (rest C)] [DecidableEq (rest C)]
variable [Fintype (Option (rest C))] [DecidableEq (Option (rest C))]
variable [DecidableRel (capGraph G (rest C)).Adj]

theorem reverse_edge_count (r : Rails C) (hG : ∀ v,G.degree v=3) :
    (capGraph G S).edgeFinset.card=(capGraph G (rest C)).edgeFinset.card+3 := by
  have h := cap_edges_exact C hG
  have h' := cap_edges_exact r.strip hG
  have hn := rest_card_exact C
  omega

def PoleCover (C : Boundary G S) (w : Fin 2) : Prop :=
  ∃ qs : List (Finset (Sym2 (Option S))), NativeCover (capGraph G S) qs ∧
    traffic qs (newStub (C:=C))=1+w.val ∧
    5*loads Finset.card qs≤7*((capGraph G S).edgeFinset.card-1)+5*(1+w.val)

theorem reverse_family_budget (hG : ∀ v,G.degree v=3)
    (n w : Fin 2) (hw : n.val+w.val≤1)
    (hin : PoleCover r.strip n) : PoleCover C w := by
  obtain ⟨ps,hp,htraffic,hcost⟩ := hin
  obtain ⟨qs,hQ,ht,hMass⟩ := reverse_family r ps hp n htraffic w hw
  have hc := reverse_edge_count r hG
  have hl : 1 ≤ (capGraph G (rest C)).edgeFinset.card := by
    have he : stub r.c∈(capGraph G (rest C)).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((cap_stub r.strip r.c).mpr (Or.inl rfl))
    exact Finset.card_pos.mpr ⟨_,he⟩
  refine ⟨qs,hQ,ht,?_⟩
  omega
end
end H1TwoWire


-- H1TwoWirePoleGlue
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
variable [Fintype S] [DecidableEq S] [Fintype (Sᶜ : Set V)] [DecidableEq (Sᶜ : Set V)]
variable [Fintype (Option S)] [DecidableEq (Option S)] [DecidableRel (capGraph G S).Adj]
variable [Fintype (Option (Sᶜ : Set V))] [DecidableEq (Option (Sᶜ : Set V))]
variable [DecidableRel (capGraph G Sᶜ).Adj]


theorem stub_row_root (C : Boundary G S) (r : Finset (Sym2 (Option S)))
    (h : r⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (r.filter (x∈·)).card) :
    r.filter (none∈·) = if newStub (C:=C)∈r then {stub C.a,stub C.b} else ∅ := by
  classical
  let F := r.filter (none∈·)
  let D : Finset (Sym2 (Option S)) := {stub C.a,stub C.b}
  have hD : F⊆D := by
    intro e he
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have he : (capGraph G S).Adj x y := SimpleGraph.mem_edgeFinset.mp (h.1 hm)
      cases x with
      | none =>
        cases y with
        | none => exact (he.ne rfl).elim
        | some y =>
          rw [Sym2.eq_swap]
          rcases (cap_stub C y).mp he.symm with rfl|rfl <;> simp [D,stub]
      | some x =>
        cases y with
        | none => rcases (cap_stub C x).mp he with rfl|rfl <;> simp [D,stub]
        | some y => simp [Sym2.mem_iff] at ht
  have hne : stub C.a≠stub C.b := by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨e,_⟩|⟨e,_⟩
    · exact C.ab (Option.some.inj e)
    · cases e
  have hDc : D.card=2 := by simp [D,hne]
  have hc : F.card≤2 := (Finset.card_le_card hD).trans hDc.le
  obtain ⟨k,hk⟩ := h.2 none
  change F.card=k+k at hk
  by_cases hs : newStub (C:=C)∈r
  · have hn : F.card>0 :=
      Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨hs,by simp [newStub,stub]⟩⟩
    have hEq := Finset.eq_of_subset_of_card_le hD (show D.card≤F.card by omega)
    change F = if newStub (C:=C)∈r then D else ∅
    rw [if_pos hs]
    exact hEq
  · have h0 : F.card=0 := by
      by_contra hh
      have hEq := Finset.eq_of_subset_of_card_le hD (show D.card≤F.card by omega)
      have hz : stub C.a∈F := hEq.symm ▸ (show stub C.a∈D by simp [D])
      exact hs (Finset.mem_filter.mp hz).1
    change F = if newStub (C:=C)∈r then D else ∅
    rw [if_neg hs]
    exact Finset.card_eq_zero.mp h0

theorem stub_traffic (C : Boundary G S) (r : Finset (Sym2 (Option S)))
    (h : r⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (r.filter (x∈·)).card)
    (x : S) (hx : x=C.a ∨ x=C.b) :
    stub x∈r ↔ newStub (C:=C)∈r := by
  have hs : stub x∈r ↔ stub x∈r.filter (none∈·) := by simp [stub]
  rw [hs,stub_row_root G S C r h]
  by_cases e : newStub (C:=C)∈r <;> simp [e,hx.imp (congrArg stub) (congrArg stub)]

theorem stub_row_count (C : Boundary G S) (r : Finset (Sym2 (Option S)))
    (h : r⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (r.filter (x∈·)).card) :
    (r.filter (none∈·)).card=(if newStub (C:=C)∈r then 2 else 0) := by
  classical
  have he : stub C.a≠stub C.b := by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨e,_⟩|⟨e,_⟩
    · exact C.ab (Option.some.inj e)
    · cases e
  rw [stub_row_root G S C r h]
  by_cases e : newStub (C:=C)∈r <;> simp [e,he]

theorem pole_seam_match (C : Boundary G S) (r : Finset (Sym2 (Option S))) (t : Finset (Sym2 (Option (Sᶜ : Set V))))
    (hR0 : r⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (r.filter (x∈·)).card)
    (hT0 : t⊆(capGraph G Sᶜ).edgeFinset ∧ ∀ x, Even (t.filter (x∈·)).card)
    (hh : newStub (C:=C)∈r ↔ newStub (C:=C.compl)∈t) :
    ∀ e, touches S e → touches (Sᶜ : Set V) e →
      (e∈pullRow G (capMap S) r ↔ e∈pullRow G (capMap Sᶜ) t) := by
  classical
  have crossing (x y : V) (hx : x∈S) (hy : y∉S) :
      s(x,y)∈pullRow G (capMap S) r ↔
      s(x,y)∈pullRow G (capMap Sᶜ) t := by
    simp only [pullRow,Finset.mem_filter]
    constructor <;> intro ht <;> refine ⟨ht.1,?_⟩
    · have h : G.Adj x y := SimpleGraph.mem_edgeFinset.mp ht.1
      have C1 : capMap S x=some (⟨x,hx⟩ : S) := (capMap_eq_some _ _ _).mpr rfl
      have C2 : capMap S y=none := (capMap_eq_none _ _).mpr hy
      have D1 : capMap Sᶜ x=none := (capMap_eq_none _ _).mpr (fun h=>h hx)
      have D2 : capMap Sᶜ y=some (⟨y,hy⟩ : ↑(Sᶜ : Set V)) := (capMap_eq_some _ _ _).mpr rfl
      have ht' := ht.2
      rw [Sym2.map_mk,C1,C2] at ht'
      have fromVertex : (⟨x,hx⟩ : S)=C.a ∨ (⟨x,hx⟩ : S)=C.b :=
        (C.cross x hx y hy h).imp (fun e=>Subtype.ext e.1) (fun e=>Subtype.ext e.1)
      have hR := (stub_traffic G S C r hR0 ⟨x,hx⟩ fromVertex).mp ht' 
      rw [Sym2.map_mk,D1,D2,Sym2.eq_swap]
      exact (stub_traffic G Sᶜ C.compl t hT0 ⟨y,hy⟩ (
        (C.cross x hx y hy h).imp
          (fun e=>Subtype.ext e.2) (fun e=>Subtype.ext e.2))).mpr (hh.mp hR)
    · have h : G.Adj x y := SimpleGraph.mem_edgeFinset.mp ht.1
      have C1 : capMap S x=some (⟨x,hx⟩ : S) := (capMap_eq_some _ _ _).mpr rfl
      have C2 : capMap S y=none := (capMap_eq_none _ _).mpr hy
      have D1 : capMap Sᶜ x=none := (capMap_eq_none _ _).mpr (fun h=>h hx)
      have D2 : capMap Sᶜ y=some (⟨y,hy⟩ : ↑(Sᶜ : Set V)) := (capMap_eq_some _ _ _).mpr rfl
      have ht' := ht.2
      rw [Sym2.map_mk,D1,D2,Sym2.eq_swap] at ht'
      have fromVertex : (⟨y,hy⟩ : ↑(Sᶜ : Set V))=C.compl.a ∨ (⟨y,hy⟩ : ↑(Sᶜ : Set V))=C.compl.b :=
        (C.cross x hx y hy h).imp (fun e=>Subtype.ext e.2) (fun e=>Subtype.ext e.2)
      have hR := (stub_traffic G Sᶜ C.compl t hT0 ⟨y,hy⟩ fromVertex).mp ht' 
      rw [Sym2.map_mk,C1,C2]
      exact (stub_traffic G S C r hR0 ⟨x,hx⟩ (
        (C.cross x hx y hy h).imp
          (fun e=>Subtype.ext e.1) (fun e=>Subtype.ext e.1))).mpr (hh.mpr hR)
  intro e ha hb
  induction e using Sym2.inductionOn with
  | hf x y =>
    by_cases hx : x∈S <;> by_cases hy : y∈S
    · obtain ⟨z,hz,hn⟩ := hb
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact (hn hx).elim
      · exact (hn hy).elim
    · exact crossing x y hx hy
    · rw [Sym2.eq_swap]
      exact crossing y x hy hx
    · obtain ⟨z,hz,hn⟩ := ha
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact (hx hn).elim
      · exact (hy hn).elim


private theorem pole_edge_sum (C : Boundary G S) (hG : ∀ v,G.degree v=3) :
    (capGraph G S).edgeFinset.card+(capGraph G Sᶜ).edgeFinset.card=G.edgeFinset.card+2 := by
  classical
  have h₀ := cubic_card G hG
  have h₁ := cap_edges_exact C hG
  have h₂ := cap_edges_exact C.compl hG
  have hcard := Fintype.card_congr (Equiv.Set.sumCompl S)
  rw [Fintype.card_sum] at hcard
  omega

private theorem load_stubs (C : Boundary G S) (rs : List (Finset (Sym2 (Option S))))
    (h : ∀ r∈rs,r⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (r.filter (x∈·)).card) :
    loads (fun r=>(r.filter (none∈·)).card) rs=2*traffic rs (newStub (C:=C)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have H := ih (fun a ha=>h a (by simp [ha]))
    have hx := stub_row_count G S C r hr
    unfold loads traffic at *
    simp only [List.map_cons,List.sum_cons,H,hx,List.filter_cons]
    by_cases he : newStub (C:=C)∈r <;> simp [he] <;> omega

theorem glue_poles_budget (C : Boundary G S) (hG : ∀ v,G.degree v=3)
    (w : Fin 2) (hL : PoleCover C w) (hR : PoleCover C.compl w) : BudgetCover G := by
  classical
  obtain ⟨rs,hr,hrLoad,hrCost⟩ := hL
  obtain ⟨ts,ht,htLoad,htCost⟩ := hR
  let p (r : Finset (Sym2 (Option S))) := decide (newStub (C:=C)∈r)
  let q (t : Finset (Sym2 (Option (Sᶜ : Set V)))) := decide (newStub (C:=C.compl)∈t)
  let ps : List (CapPair S) := align p q ∅ ∅ rs ts
  have hLoad : (rs.filter p).length=(ts.filter q).length := hrLoad.trans htLoad.symm
  have hvalid (s : CapPair S) (hs : s∈ps) :
      (s.1⊆(capGraph G S).edgeFinset ∧ ∀ x, Even (s.1.filter (x∈·)).card) ∧
      (s.2⊆(capGraph G Sᶜ).edgeFinset ∧ ∀ x, Even (s.2.filter (x∈·)).card) ∧
      (newStub (C:=C)∈s.1 ↔ newStub (C:=C.compl)∈s.2) := by
    obtain ⟨r,t⟩ := s
    obtain ⟨h₁,h₂,h₃⟩ := align_mem p q ∅ ∅ (by simp [p]) (by simp [q]) rs ts r t hs
    refine ⟨h₁.elim (hr.1 _) (by rintro rfl; simp), h₂.elim (ht.1 _) (by rintro rfl; simp),?_⟩
    simpa only [p,q,decide_eq_true_eq] using Bool.eq_iff_iff.mp h₃
  have hm (s : CapPair S) (hs : s∈ps) :=
    pole_seam_match G S C s.1 s.2 (hvalid s hs).1 (hvalid s hs).2.1 (hvalid s hs).2.2
  have covL (e : Sym2 (Option S)) (he : e∈(capGraph G S).edgeFinset) : ∃ s∈ps,e∈s.1 := by
    obtain ⟨r,hr',he'⟩ := hr.2 e he
    obtain ⟨t,ht'⟩ := align_left p q ∅ ∅ rs ts hLoad r hr'
    exact ⟨(r,t),ht',he'⟩
  have covR (e : Sym2 (Option (Sᶜ : Set V))) (he : e∈(capGraph G Sᶜ).edgeFinset) :
      ∃ s∈ps,e∈s.2 := by
    obtain ⟨t,ht',he'⟩ := ht.2 e he
    obtain ⟨r,hr'⟩ := align_right p q ∅ ∅ rs ts hLoad t ht'
    exact ⟨(r,t),hr',he'⟩
  refine ⟨ps.map (mergeCapPair G S),⟨?_,cap_family_cover G S ps covL covR⟩,?_⟩
  · exact cap_family_even_subsets G S ps C.portUnique C.compl.portUnique
      (fun s hs => (hvalid s hs).1.1) (fun s hs => (hvalid s hs).2.1.1)
      (fun s hs => (hvalid s hs).1.2) (fun s hs => (hvalid s hs).2.1.2) hm
  · have hbill := cap_family_budget G S ps C.portUnique C.compl.portUnique
      (fun s hs => (hvalid s hs).1.1) (fun s hs => (hvalid s hs).2.1.1) hm
    have hcc := pole_edge_sum G S C hG
    have hScores := align_scores p q (∅ : Finset (Sym2 (Option S)))
      (∅ : Finset (Sym2 (Option (Sᶜ : Set V)))) Finset.card Finset.card
      (by simp) (by simp) rs ts hLoad
    have hStub := (align_scores p q (∅ : Finset (Sym2 (Option S)))
      (∅ : Finset (Sym2 (Option (Sᶜ : Set V)))) (fun r=>(r.filter (none∈·)).card)
      (fun t=>(t.filter (none∈·)).card) (by simp) (by simp) rs ts hLoad).1
    change loads Finset.card (ps.map (mergeCapPair G S)) +
      loads ((fun r=>(r.filter (none∈·)).card) ∘ Prod.fst) ps =
      loads (Finset.card ∘ Prod.fst) ps+loads (Finset.card ∘ Prod.snd) ps at hbill
    change loads (Finset.card ∘ Prod.fst) ps=loads Finset.card rs ∧
      loads (Finset.card ∘ Prod.snd) ps=loads Finset.card ts at hScores
    change loads ((fun r=>(r.filter (none∈·)).card) ∘ Prod.fst) ps =
      loads (fun r=>(r.filter (none∈·)).card) rs at hStub
    rw [hScores.1,hScores.2,hStub,load_stubs G S C rs hr.1,hrLoad] at hbill
    have hPL : 1≤(capGraph G S).edgeFinset.card := by
      have he : stub C.a∈(capGraph G S).edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((cap_stub C C.a).mpr (Or.inl rfl))
      exact Finset.card_pos.mpr ⟨_,he⟩
    have hPR : 1≤(capGraph G Sᶜ).edgeFinset.card := by
      have he : stub C.compl.a∈(capGraph G Sᶜ).edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((cap_stub C.compl C.compl.a).mpr (Or.inl rfl))
      exact Finset.card_pos.mpr ⟨_,he⟩
    omega

end
end H1TwoWire


-- H1TwoWirePoleBase
namespace H1TwoWire
open SimpleGraph H1CapClosure Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {S : Set V}
variable [Fintype S] [DecidableEq S]
variable [Fintype (Option S)] [DecidableEq (Option S)] [DecidableRel (capGraph G S).Adj]

private theorem expand_stub (C : Boundary G S) (r : Finset (Sym2 S)) :
    newStub (C:=C)∈expand C r ↔ wire C∈r := by
  rw [newStub,mem_stub]
  simp

private theorem expand_traffic (C : Boundary G S) (rs : List (Finset (Sym2 S))) :
    traffic (rs.map (expand C)) (newStub (C:=C))=traffic rs (wire C) := by
  unfold traffic
  rw [List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro r hr
  simp [Function.comp_def,expand_stub]

private theorem expand_mass (C : Boundary G S) (rs : List (Finset (Sym2 S))) :
    loads Finset.card (rs.map (expand C))=loads Finset.card rs+traffic rs (wire C) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold loads traffic at *
    simp only [List.map_cons,List.sum_cons,expand_card,ih,List.filter_cons]
    by_cases e : wire C∈r <;> simp [e] <;> omega

theorem expand_into_pole (C : Boundary G S) [DecidableRel (wireGraph C).Adj]
    (hgap : ¬G.Adj C.a C.b) (hG : ∀ v,G.degree v=3) (w : Fin 2)
    (rs : List (Finset (Sym2 S))) (h : NativeCover (wireGraph C) rs)
    (he : traffic rs (wire C)=1+w.val)
    (hcost : 5*loads Finset.card rs≤7*(wireGraph C).edgeFinset.card) : PoleCover C w := by
  have wC (x : S) : (wireGraph C).degree x=3 :=
    (ncard_neighbor_eq_degree (wireGraph C) x).symm.trans
      (wire_cubic C hgap (fun v=>(ncard_neighbor_eq_degree G v).trans (hG v)) x)
  have he₁ := cubic_card (wireGraph C) wC
  have he₂ := cap_edges_exact C hG
  have hE : (capGraph G S).edgeFinset.card=(wireGraph C).edgeFinset.card+1 := by omega
  refine ⟨rs.map (expand C), ⟨?_,?_⟩, (expand_traffic C rs).trans he, ?_⟩
  · intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact ⟨expand_subset C z (h.1 z hz).1,expand_even C z (h.1 z hz).2⟩
  · intro e hE
    obtain ⟨r,hr,hm⟩ := expand_cover C hgap rs h.2 e hE
    exact ⟨expand C r,List.mem_map.mpr ⟨r,hr,rfl⟩,hm⟩
  · rw [expand_mass,he,hE]
    omega

end
end H1TwoWire


-- H1TwoWireAdjacentReduction
namespace H1TwoWire
open SimpleGraph H1CapClosure
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

def CanonPole {S : Set V} (C : Boundary G S) (w : Fin 2) : Prop := by
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (Option S) := Fintype.ofFinite (Option S)
  letI : DecidableRel (capGraph G S).Adj := Classical.decRel _
  exact PoleCover C w

private theorem canonical_reverse {S : Set V} {C : Boundary G S} (r : Rails C)
    (hG : ∀ v,G.degree v=3) (n w : Fin 2) (hw : n.val+w.val≤1)
    (h : CanonPole r.strip n) : CanonPole C w := by
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (Option S) := Fintype.ofFinite (Option S)
  letI : DecidableRel (capGraph G S).Adj := Classical.decRel _
  letI : Fintype (rest C) := Fintype.ofFinite (rest C)
  letI : Fintype (Option (rest C)) := Fintype.ofFinite (Option (rest C))
  letI : DecidableRel (capGraph G (rest C)).Adj := Classical.decRel _
  exact reverse_family_budget r hG n w hw h

theorem canonical_expand {S : Set V} (C : Boundary G S)
    (hgap : ¬G.Adj C.a C.b) (hG : ∀ v,G.degree v=3) (w : Fin 2)
    (rs : List (Finset (Sym2 S))) :
    letI : Fintype S := Fintype.ofFinite S
    letI : DecidableRel (wireGraph C).Adj := Classical.decRel _
    NativeCover (wireGraph C) rs →
    traffic rs (wire C)=1+w.val →
    5*loads Finset.card rs≤7*(wireGraph C).edgeFinset.card →
    CanonPole C w := by
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (Option S) := Fintype.ofFinite (Option S)
  letI : DecidableRel (wireGraph C).Adj := Classical.decRel _
  letI : DecidableRel (capGraph G S).Adj := Classical.decRel _
  exact expand_into_pole C hgap hG w rs

theorem flexible_ascend (hG : ∀ v,G.degree v=3) (A : Set V)
    (solve : ∀ T⊆A, ∀ C : Boundary G T, ¬G.Adj C.a C.b → ∀ w : Fin 2, CanonPole C w)
    {S : Set V} {C : Boundary G S} (hC : StripChain G S C) :
    S⊆A → ∀ w : Fin 2, CanonPole C w := by
  induction hC with
  | done S C hgap => exact fun sub => solve S sub C hgap
  | step S C r h ih =>
    intro sub w
    have hs : rest C⊆A := fun x hx => sub hx.1
    apply canonical_reverse r hG 0 w
    · have h := w.isLt
      change 0+w.val≤1
      omega
    · exact ih hs 0

theorem ordinary_ascend (hG : ∀ v,G.degree v=3) (A : Set V)
    (solve : ∀ T⊆A, ∀ C : Boundary G T, ¬G.Adj C.a C.b → ∃ w : Fin 2, CanonPole C w)
    {S : Set V} {C : Boundary G S} (hC : StripChain G S C) :
    S⊆A → ∃ w : Fin 2, CanonPole C w := by
  induction hC with
  | done S C hgap => exact fun sub => solve S sub C hgap
  | step S C r h ih =>
    intro sub
    have hs : rest C⊆A := fun x hx => sub hx.1
    obtain ⟨n,hn⟩ := ih hs
    refine ⟨0,canonical_reverse r hG n 0 ?_ hn⟩
    have h := n.isLt
    change n.val+0≤1
    omega

theorem reduce_any_two_cut_poles (hG : ∀ v,G.degree v=3)
    (hb : ∀ e∈G.edgeSet,¬G.IsBridge e) {S : Set V} (C : Boundary G S)
    (flex : ∀ T⊆S, ∀ D : Boundary G T, ¬G.Adj D.a D.b → ∀ w : Fin 2, CanonPole D w)
    (ord : ∀ T⊆(Sᶜ : Set V), ∀ D : Boundary G T, ¬G.Adj D.a D.b → ∃ w : Fin 2, CanonPole D w) :
    BudgetCover G := by
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (Option S) := Fintype.ofFinite (Option S)
  letI : DecidableRel (capGraph G S).Adj := Classical.decRel _
  letI : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  letI : Fintype (Option (Sᶜ : Set V)) := Fintype.ofFinite (Option (Sᶜ : Set V))
  letI : DecidableRel (capGraph G Sᶜ).Adj := Classical.decRel _
  have h₁ := strip_terminates G hG hb S C
  have h₂ := strip_terminates G hG hb Sᶜ C.compl
  obtain ⟨w,hw⟩ := ordinary_ascend hG Sᶜ ord h₂ Set.Subset.rfl
  exact glue_poles_budget G S C hG w (flexible_ascend hG S flex h₁ Set.Subset.rfl w) hw

end
end H1TwoWire


-- H1DiamondSmallShore
namespace H1TwoWire
open SimpleGraph Finset H1CapClosure

private def completeFourColor (a b : Fin 4) : Fin 3 :=
  if (a.val+b.val)%4=1 then 0 else if (a.val+b.val)%4=3 then 1 else 2

private theorem completeFourColor_ok :
    (∀ a b, completeFourColor a b=completeFourColor b a) ∧
    (∀ v a b, v≠a → v≠b → completeFourColor v a=completeFourColor v b → a=b) := by
  decide +kernel

theorem reduce_small_four_vertex_two_shore {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S]
    (C : Boundary G S) (hS : Fintype.card S≤4)
    (hc : ∀ v,G.degree v=3) (hb : ∀ E∈G.edgeSet, ¬ G.IsBridge E)
    (hsize : G.edgeFinset.card<30)
    (solve : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ E∈H.edgeSet, ¬ H.IsBridge E) → (∀ v,H.degree v=3) →
      H.edgeFinset.card<G.edgeFinset.card → BudgetCover H) : BudgetCover G := by
  classical
  apply reduce_any_two_cut_poles hc hb C
  · intro T hT D gap w
    letI : Fintype T := Fintype.ofFinite _
    letI : DecidableRel (wireGraph D).Adj := Classical.decRel _
    let P := wireGraph D
    have pc (v : T) : P.degree v=3 :=
      (ncard_neighbor_eq_degree _ _).symm.trans
        (wire_cubic D gap (fun v => (ncard_neighbor_eq_degree G v).trans (hc v)) v)
    let emb (x : T) : S := ⟨x,hT x.property⟩
    have hc4 : Fintype.card T=4 := by
      have hi : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (fun a : S => a.val) h)
      have hle := (Fintype.card_le_of_injective emb hi).trans hS
      have hlo := P.degree_lt_card_verts D.a
      rw [pc] at hlo
      omega
    let e := Fintype.equivFinOfCardEq hc4
    let col (a b : T) := completeFourColor (e a) (e b)
    have sym (a b : T) : col a b=col b a := completeFourColor_ok.1 _ _
    have inj (v : T) ⦃a b : T⦄ (h1 : P.Adj v a) (h2 : P.Adj v b)
        (h : col v a=col v b) : a=b :=
      e.injective (completeFourColor_ok.2 _ _ _ (fun eq => h1.ne (e.injective eq))
        (fun eq => h2.ne (e.injective eq)) h)
    have deg (v : T) : (P.neighborFinset v).card=3 :=
      (card_neighborFinset_eq_degree P v).trans (pc v)
    have hwire : P.Adj D.a D.b := (wire_adj D _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    obtain ⟨rs,hr,ht,hcost⟩ := tait_wire_budget P col sym inj deg hwire w
    exact canonical_expand D gap hc w rs hr ht hcost
  · intro T hT D gap
    letI : Fintype T := Fintype.ofFinite _
    letI : DecidableRel (wireGraph D).Adj := Classical.decRel _
    let P := wireGraph D
    have pc (v : T) : P.degree v=3 :=
      (ncard_neighbor_eq_degree _ _).symm.trans
        (wire_cubic D gap (fun v => (ncard_neighbor_eq_degree G v).trans (hc v)) v)
    have hlt := cubic_edges_lt_of_order_lt G P hc pc (wire_smaller D)
    have hB := wire_bridgeless D gap hb
    obtain ⟨rs,hr,hcost⟩ := solve T P hB pc hlt
    rcases light_traffic P pc (hlt.trans hsize) rs hr hcost (wire D) (wire_mem D) with h|h
    · exact ⟨0,canonical_expand D gap hc 0 rs hr h hcost⟩
    · exact ⟨1,canonical_expand D gap hc 1 rs hr h hcost⟩

end H1TwoWire


-- H1DiamondGeometry

namespace H1TwoWire
open SimpleGraph Finset H1CapClosure

theorem cubic_neighbors_of_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v a b c : V) (hc : G.degree v=3)
    (ha : G.Adj v a) (hb : G.Adj v b) (hz : G.Adj v c)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    G.neighborFinset v = ({a,b,c} : Finset V) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr ha
    · exact (G.mem_neighborFinset _ _).mpr hb
    · exact (G.mem_neighborFinset _ _).mpr hz
  · rw [card_neighborFinset_eq_degree,hc,
      Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩]

theorem cubic_third_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v a b : V) (hc : G.degree v=3)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a≠b) :
    ∃ t, G.Adj v t ∧ t≠a ∧ t≠b ∧ G.neighborFinset v = ({a,b,t} : Finset V) := by
  let N := G.neighborFinset v
  have hs : ({a,b} : Finset V) ⊆ N := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr ha
    · exact (G.mem_neighborFinset _ _).mpr hb
  have hd : (N \ {a,b}).card=1 := by
    rw [card_sdiff_of_subset hs,card_pair hab]
    change (G.neighborFinset v).card-2=1
    rw [card_neighborFinset_eq_degree,hc]
  obtain ⟨t,ht⟩ := card_eq_one.mp hd
  have ht' : t∈N \ {a,b} := by rw [ht]; simp
  obtain ⟨tn,tAB⟩ := mem_sdiff.mp ht'
  have ta : t≠a := fun h => tAB (by simp [h])
  have tb : t≠b := fun h => tAB (by simp [h])
  have hvt := (G.mem_neighborFinset _ _).mp tn
  exact ⟨t,hvt,ta,tb,cubic_neighbors_of_three G v a b t hc ha hb hvt hab ta.symm tb.symm⟩

private theorem crosses {V : Type*} {G : SimpleGraph V} (S : Set V)
    {a b : V} (ha : a∈S) (hb : b∉S) (h : G.Reachable a b) :
    ∃ x∈S, ∃ y∉S, G.Adj x y := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons x y z adj p ih =>
    by_cases h' : y∈S
    · exact ih h' hb
    · exact ⟨x,ha,y,h',adj⟩

private theorem onlyCrossBridge {V : Type*} (G : SimpleGraph V) (S : Set V)
    (a b : V) (ha : a∈S) (hb : b∉S)
    (only : ∀ x∈S, ∀ y∉S, G.Adj x y → x=a ∧ y=b) :
    G.IsBridge s(a,b) := by
  apply isBridge_iff.mpr
  intro h
  obtain ⟨x,hx,y,hy,hxy⟩ := crosses S ha hb h
  obtain ⟨adj,hn⟩ := deleteEdges_adj.mp hxy
  obtain ⟨rfl,rfl⟩ := only x hx y hy adj
  exact hn (Set.mem_singleton _)

theorem repeated_triangle_boundary {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (con : G.Connected) (hc : ∀ v,G.degree v=3) (hb : ∀ E∈G.edgeSet, ¬ G.IsBridge E)
    (a b c x : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hxc : x≠c) :
    Fintype.card V=4 ∨ ∃ S : Set V, Nat.card S≤4 ∧ Nonempty (Boundary G S) := by
  classical
  let X : Finset V := {a,b,c,x}
  let S : Set V := X
  have H1 := cubic_neighbors_of_three G a b c x (hc a) hab hac hax hbc.ne hbx.ne hxc.symm
  have H2 := cubic_neighbors_of_three G b a c x (hc b) hab.symm hbc hbx hac.ne hax.ne hxc.symm
  have mS (y : V) : y∈S ↔ y=a ∨ y=b ∨ y=c ∨ y=x := by
    simp [S,X]
  have hr (y : V) : y∉S ↔ y≠a ∧ y≠b ∧ y≠c ∧ y≠x := by rw [mS]; tauto
  have sz : X.card=4 := by simp [X,hab.ne,hac.ne,hbc.ne,hax.ne,hbx.ne,hxc.symm]
  have hcap : Nat.card S=4 := by
    change Nat.card (X : Set V)=4
    rw [Nat.card_coe_set_eq,Set.ncard_coe_finset,sz]
  have inA (y : V) (hy : G.Adj a y) : y∈S := by
    have h : y∈G.neighborFinset a := (G.mem_neighborFinset a y).mpr hy
    rw [H1] at h
    simp only [mem_insert,mem_singleton] at h
    exact (mS y).mpr (Or.inr h)
  have inB (y : V) (hy : G.Adj b y) : y∈S := by
    have h : y∈G.neighborFinset b := (G.mem_neighborFinset b y).mpr hy
    rw [H2] at h
    simp only [mem_insert,mem_singleton] at h
    exact (mS y).mpr (by tauto)
  have cS : c∈S := (mS c).mpr (by simp)
  have xS : x∈S := (mS x).mpr (by simp)
  by_cases hcx : G.Adj c x
  · left
    have H3 := cubic_neighbors_of_three G c a b x (hc c) hac.symm hbc.symm hcx hab.ne hax.ne hbx.ne
    have H4 := cubic_neighbors_of_three G x a b c (hc x) hax.symm hbx.symm hcx.symm hab.ne hac.ne hbc.ne
    have all (y : V) : y∈S := by
      by_contra h
      obtain ⟨u,hu,v,hv,huv⟩ := crosses S cS h (con.preconnected c y)
      rcases (mS u).mp hu with he|he|he|he
      · subst u
        exact hv (inA v huv)
      · subst u
        exact hv (inB v huv)
      · subst u
        have mem := (G.mem_neighborFinset c v).mpr huv
        rw [H3] at mem
        simp only [mem_insert,mem_singleton] at mem
        exact hv ((mS v).mpr (by tauto))
      · subst u
        have mem := (G.mem_neighborFinset x v).mpr huv
        rw [H4] at mem
        simp only [mem_insert,mem_singleton] at mem
        exact hv ((mS v).mpr (by tauto))
    have heq : X=Finset.univ := Finset.eq_univ_of_forall (fun y => all y)
    rwa [heq,card_univ] at sz
  · right
    obtain ⟨u,hcu,ua,ub,H3⟩ := cubic_third_neighbor G c a b (hc c) hac.symm hbc.symm hab.ne
    obtain ⟨v,hxv,va,vb,H4⟩ := cubic_third_neighbor G x a b (hc x) hax.symm hbx.symm hab.ne
    have uS : u∉S := (hr u).mpr ⟨ua,ub,hcu.ne.symm,fun h => hcx (h ▸ hcu)⟩
    have vS : v∉S := (hr v).mpr ⟨va,vb,fun h => hcx (h ▸ hxv.symm),hxv.ne.symm⟩
    have outC (t : V) (ht : t∉S) (ht' : G.Adj c t) : t=u := by
      have H := (G.mem_neighborFinset c t).mpr ht'
      rw [H3] at H
      simp only [mem_insert,mem_singleton] at H
      obtain ⟨ha,hb,_,_⟩ := (hr t).mp ht
      exact H.resolve_left ha |>.resolve_left hb
    have outX (t : V) (ht : t∉S) (ht' : G.Adj x t) : t=v := by
      have H := (G.mem_neighborFinset x t).mpr ht'
      rw [H4] at H
      simp only [mem_insert,mem_singleton] at H
      obtain ⟨ha,hb,_,_⟩ := (hr t).mp ht
      exact H.resolve_left ha |>.resolve_left hb
    have une : u≠v := by
      intro he
      subst v
      obtain ⟨z,huz,zc,zx,H5⟩ := cubic_third_neighbor G u c x (hc u) hcu.symm hxv.symm hxc.symm
      let R := insert u S
      have zR : z∉R := by
        intro hz
        rcases Set.mem_insert_iff.mp hz with rfl|hz
        · exact huz.ne rfl
        · rcases (mS z).mp hz with rfl|rfl|rfl|rfl
          · exact uS (inA _ huz.symm)
          · exact uS (inB _ huz.symm)
          · exact zc rfl
          · exact zx rfl
      have Ronly (k : V) (hk : k∈R) (t : V) (ht : t∉R) (hkt : G.Adj k t) :
          k=u ∧ t=z := by
        have htS : t∉S := fun h => ht (Set.mem_insert_of_mem _ h)
        have htU : t≠u := fun h => ht (h.symm ▸ Set.mem_insert u S)
        rcases Set.mem_insert_iff.mp hk with hku|hk
        · subst k
          have hm := (G.mem_neighborFinset u t).mpr hkt
          rw [H5] at hm
          simp only [mem_insert,mem_singleton] at hm
          obtain ⟨_,_,htC,htX⟩ := (hr t).mp htS
          exact ⟨rfl,hm.resolve_left htC |>.resolve_left htX⟩
        · rcases (mS k).mp hk with rfl|rfl|rfl|rfl
          · exact False.elim (htS (inA _ hkt))
          · exact False.elim (htS (inB _ hkt))
          · exact False.elim (htU (outC t htS hkt))
          · exact False.elim (htU (outX t htS hkt))
      exact hb _ (G.mem_edgeSet.mpr huz)
        (onlyCrossBridge G R u z (Set.mem_insert u S) zR Ronly)
    refine ⟨S,hcap.le,?_⟩
    refine ⟨⟨⟨c,cS⟩,⟨x,xS⟩,u,v,uS,vS,?_,une,hcu,hxv,?_⟩⟩
    · exact fun h => hxc (congrArg (fun y : S => y.val) h).symm
    intro k hk t ht adj
    rcases (mS k).mp hk with rfl|rfl|rfl|rfl
    · exact False.elim (ht (inA _ adj))
    · exact False.elim (ht (inB _ adj))
    · exact Or.inl ⟨rfl,outC _ ht adj⟩
    · exact Or.inr ⟨rfl,outX _ ht adj⟩

end H1TwoWire


-- H1DiamondReductionFinal

namespace H1TwoWire
open Finset SimpleGraph

private def fourCycleCol (a b : Fin 4) : Fin 3 :=
  if (a.val+b.val)%4=1 then 0 else if (a.val+b.val)%4=3 then 1 else 2

private theorem fourCycleCol_valid :
    (∀ a b, fourCycleCol a b=fourCycleCol b a) ∧
    (∀ v a b, v≠a → v≠b → fourCycleCol v a=fourCycleCol v b → a=b) := by
  decide +kernel

theorem cubic_four_vertex_budget {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h4 : Fintype.card V=4)
    (hc : ∀ v,G.degree v=3) (a b : V) (hab : G.Adj a b) : BudgetCover G := by
  let e := Fintype.equivFinOfCardEq h4
  let col (a b : V) := fourCycleCol (e a) (e b)
  have sym (a b : V) : col a b=col b a := fourCycleCol_valid.1 _ _
  have inj (v : V) ⦃a b : V⦄ (ha : G.Adj v a) (hb : G.Adj v b)
      (h : col v a=col v b) : a=b :=
    e.injective (fourCycleCol_valid.2 _ _ _ (fun eq => ha.ne (e.injective eq))
      (fun eq => hb.ne (e.injective eq)) h)
  have deg (v : V) : (G.neighborFinset v).card=3 :=
    (card_neighborFinset_eq_degree G v).trans (hc v)
  obtain ⟨rs,hr,_,hcost⟩ := tait_wire_budget G col sym inj deg hab 0
  exact ⟨rs,hr,hcost⟩

theorem reduce_repeated_neighbor_triangle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (con : G.Connected)
    (hc : ∀ v,G.degree v=3) (hb : ∀ E∈G.edgeSet, ¬ G.IsBridge E)
    (hsize : G.edgeFinset.card<30)
    (X : Finset V) (hX : G.IsNClique 3 X) (a b x : V)
    (ha : a∈X) (hb' : b∈X) (hab : a≠b) (hx : x∉X)
    (hax : G.Adj a x) (hbx : G.Adj b x)
    (solve : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ E∈H.edgeSet, ¬ H.IsBridge E) → (∀ v,H.degree v=3) →
      H.edgeFinset.card<G.edgeFinset.card → BudgetCover H) : BudgetCover G := by
  have subset : ({a,b} : Finset V) ⊆ X := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl <;> assumption
  have one : (X \ {a,b}).card=1 := by
    rw [card_sdiff_of_subset subset, card_pair hab,hX.card_eq]
  obtain ⟨c,eq⟩ := card_eq_one.mp one
  have hc' : c∈X \ {a,b} := by rw [eq]; simp
  obtain ⟨memC,nePair⟩ := mem_sdiff.mp hc'
  have hca : c≠a := fun h => nePair (by simp [h])
  have hcb : c≠b := fun h => nePair (by simp [h])
  have hxc : x≠c := fun h => hx (h.symm ▸ memC)
  have haB := hX.1 ha hb' hab
  rcases repeated_triangle_boundary G con hc hb a b c x haB
      (hX.1 ha memC hca.symm) (hX.1 hb' memC hcb.symm) hax hbx hxc with h4 | htwo
  · exact cubic_four_vertex_budget G h4 hc a b haB
  · obtain ⟨S,hS,⟨C⟩⟩ := htwo
    letI : Fintype S := Fintype.ofFinite _
    apply reduce_small_four_vertex_two_shore G S C
    · rw [← Nat.card_eq_fintype_card]
      exact hS
    · exact hc
    · exact hb
    · exact hsize
    · exact solve

end H1TwoWire


-- H1Aligned3CutBase

open scoped BigOperators
namespace H1OrdinaryThreeCut

/-- If every vertex is visited at least twice and the entire cover has at
    most one spare visit, no edge can have multiplicity three: its two
    different endpoints would each consume one of those spare visits. -/
theorem no_triple_simple {V : Type*} [Fintype V] [DecidableEq V]
    (visits : V → ℕ) (hbase : ∀ v, 2 ≤ visits v)
    (hbudget : (∑ v, visits v) ≤ 2 * Fintype.card V + 1)
    {a b : V} (hab : a ≠ b) {k : ℕ} (ha : k ≤ visits a) (hb : k ≤ visits b) :
    k ≤ 2 := by
  let excess : V → ℕ := fun v => visits v - 2
  have he : (∑ v, visits v) = (∑ v, excess v) + 2 * Fintype.card V := by
    calc
      _ = ∑ v, (excess v + 2) := by
        apply Finset.sum_congr rfl
        intro v _
        have hv := hbase v
        dsimp [excess]
        omega
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  have htot : (∑ v, excess v) ≤ 1 := by omega
  have hp : (∑ v ∈ ({a,b} : Finset V), excess v) ≤ (∑ v, excess v) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  have hsum : excess a + excess b ≤ 1 := by
    have hs : (∑ v ∈ ({a,b} : Finset V), excess v) = excess a + excess b := by
      simp [hab]
    omega
  dsimp [excess] at hsum
  omega

end H1OrdinaryThreeCut







open scoped BigOperators
namespace H1OrdinaryThreeCut
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def useCount (rs : List (Finset (Sym2 V))) (e : Sym2 V) : ℕ :=
  rs.countP fun r => decide (e ∈ r)

def incSum (rs : List (Finset (Sym2 V))) (v : V) : ℕ :=
  (rs.map fun r => (r.filter (v ∈ ·)).card).sum

def visitCount (rs : List (Finset (Sym2 V))) (v : V) : ℕ := incSum rs v / 2

theorem rowHandshake (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
    (∑ v : V, (S.filter (v ∈ ·)).card) = 2 * S.card := by
  classical
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  letI : Fintype H.edgeSet := H.fintypeEdgeSet
  have he : H.edgeFinset = S := by
    ext e
    rw [mem_edgeFinset]
    change e ∈ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeSet ↔ e ∈ S
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS h))⟩⟩
  have hdeg (v : V) : (S.filter (v ∈ ·)).card = H.degree v := by
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, he]
  calc
    _ = ∑ v : V, H.degree v := Finset.sum_congr rfl fun v _ => hdeg v
    _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    _ = 2 * S.card := congrArg (fun t : Finset (Sym2 V) => 2*t.card) he

theorem allHandshake (rs : List (Finset (Sym2 V)))
    (hsub : ∀ s ∈ rs, s ⊆ G.edgeFinset) :
    (∑ v : V, incSum rs v) = 2 * (rs.map Finset.card).sum := by
  induction rs with
  | nil => simp [incSum]
  | cons a rs ih =>
    have hs := rowHandshake G a (hsub _ (by simp))
    have ht := ih (fun s hm => hsub _ (List.mem_cons_of_mem _ hm))
    simp only [incSum, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at hs ht ⊢
    omega

theorem incSum_even (rs : List (Finset (Sym2 V))) (v : V)
    (h : ∀ s ∈ rs, Even (s.filter (v ∈ ·)).card) : Even (incSum rs v) := by
  induction rs with
  | nil => simp [incSum]
  | cons s ss ih =>
    exact (h _ (by simp)).add (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem twice_visits (rs : List (Finset (Sym2 V))) (v : V)
    (h : ∀ s ∈ rs, Even (s.filter (v ∈ ·)).card) :
    2 * visitCount rs v = incSum rs v := by
  obtain ⟨k,hk⟩ := incSum_even rs v h
  unfold visitCount
  omega

theorem visits_cost (rs : List (Finset (Sym2 V)))
    (hsub : ∀ s ∈ rs, s ⊆ G.edgeFinset)
    (he : ∀ s ∈ rs, ∀ v, Even (s.filter (v ∈ ·)).card) :
    (∑ v : V, visitCount rs v) = (rs.map Finset.card).sum := by
  have hmul : 2 * (∑ v : V, visitCount rs v) = ∑ v : V, incSum rs v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => twice_visits rs v (fun s hs => he s hs v)
  have h := allHandshake G rs hsub
  omega

theorem use_le_visits (rs : List (Finset (Sym2 V))) (v : V) (e : Sym2 V)
    (hv : v ∈ e) (he : ∀ s ∈ rs, Even (s.filter (v ∈ ·)).card) :
    useCount rs e ≤ visitCount rs v := by
  suffices hcut : 2 * useCount rs e ≤ incSum rs v by
    have hn := twice_visits rs v he
    omega
  induction rs with
  | nil => simp [useCount, incSum]
  | cons s ss ih =>
    have ht := ih (fun a ha => he a (List.mem_cons_of_mem _ ha))
    by_cases h : e ∈ s
    · have hp : 0 < (s.filter (v ∈ ·)).card :=
        Finset.card_pos.mpr ⟨e,mem_filter.mpr ⟨h,hv⟩⟩
      obtain ⟨k,hk⟩ := he s (by simp)
      simp [useCount,incSum,h] at ht ⊢
      omega
    · simp [useCount,incSum,h] at ht ⊢
      omega

end H1OrdinaryThreeCut


namespace H1OrdinaryThreeCut
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_union_fold {E : Type*} [DecidableEq E] (e : E)
    (rs : List (Finset E)) :
    e ∈ rs.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ rs, e ∈ s := by
  induction rs with
  | nil => simp
  | cons s rs ih =>
    rw [List.foldr_cons, mem_union, ih]
    constructor
    · rintro (hs | ⟨r,hr,he⟩)
      · exact ⟨s,by simp,hs⟩
      · exact ⟨r,List.mem_cons_of_mem _ hr,he⟩
    · rintro ⟨r,hr,he⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inl he
      · exact Or.inr ⟨r,hr,he⟩

theorem union_filter_budget (rs : List (Finset (Sym2 V))) (v : V) :
    ((rs.foldr (· ∪ ·) ∅).filter (v ∈ ·)).card ≤ incSum rs v := by
  induction rs with
  | nil => simp [incSum]
  | cons s rs ih =>
    rw [List.foldr_cons, Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem two_visits_of_cover (rs : List (Finset (Sym2 V))) (v : V)
    (hd : G.degree v = 3)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ s ∈ rs, e ∈ s)
    (he : ∀ s ∈ rs, Even ((s.filter (v ∈ ·)).card)) :
    2 ≤ visitCount rs v := by
  have hsub : G.incidenceFinset v ⊆ (rs.foldr (· ∪ ·) ∅).filter (v ∈ ·) := by
    intro e h
    rw [incidenceFinset_eq_filter] at h
    obtain ⟨he,hv⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_union_fold e rs).mpr (hcov e he),hv⟩
  have hd' : (G.incidenceFinset v).card = 3 :=
    (card_incidenceFinset_eq_degree _ _).trans hd
  have ht := (Finset.card_le_card hsub).trans (union_filter_budget rs v)
  have hm := twice_visits rs v he
  omega

end H1OrdinaryThreeCut


namespace H1OrdinaryThreeCut
open SimpleGraph Finset

theorem useCount_pos_of_cover {V : Type*} [DecidableEq V]
    (rs : List (Finset (Sym2 V))) (e : Sym2 V) (h : ∃ s ∈ rs, e ∈ s) :
    1 ≤ useCount rs e := by
  obtain ⟨s,hs,he⟩ := h
  exact List.countP_pos_iff.mpr ⟨s,hs,decide_eq_true he⟩

/-- The actual even edge-set certificate of size ≤ 2n+1 on a simple cubic
    graph uses every edge once or twice, with no restriction on its origin. -/
theorem row_useCount_small {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rs : List (Finset (Sym2 V)))
    (hcubic : ∀ v, G.degree v = 3)
    (hsub : ∀ s ∈ rs, s ⊆ G.edgeFinset)
    (he : ∀ s ∈ rs, ∀ v, Even (s.filter (v ∈ ·)).card)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ s ∈ rs, e ∈ s)
    (hb : (rs.map Finset.card).sum ≤ 2 * Fintype.card V + 1) :
    ∀ e ∈ G.edgeFinset, 1 ≤ useCount rs e ∧ useCount rs e ≤ 2 := by
  intro e hem
  refine ⟨useCount_pos_of_cover rs e (hcov e hem),?_⟩
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hne : u ≠ v := (mem_edgeFinset.mp hem).ne
    apply no_triple_simple (visitCount rs)
      (fun a => two_visits_of_cover G rs a (hcubic a) hcov (fun s hs => he s hs a))
      ((visits_cost G rs hsub he).trans_le hb) hne
    · exact use_le_visits rs u _ (by simp) (fun s hs => he s hs u)
    · exact use_le_visits rs v _ (by simp) (fun s hs => he s hs v)

end H1OrdinaryThreeCut



namespace H1Dispatch.K4
open SimpleGraph Finset

abbrev K4 := (⊤ : SimpleGraph (Fin 4))
abbrev ER := Finset (Sym2 (Fin 4))

def a : ER := {s(0,1),s(2,3)}
def b : ER := {s(0,2),s(1,3)}
def c : ER := {s(0,3),s(1,2)}

def tri (i j : Fin 4) : ER := {s(0,i),s(0,j),s(i,j)}

def rows222 : List ER := [tri 1 2, tri 1 3, tri 2 3]
def rows112 : Fin 3 → List ER
  | 0 => [a∪b,a∪c]
  | 1 => [b∪a,b∪c]
  | 2 => [c∪a,c∪b]

def port : Fin 3 → Sym2 (Fin 4)
  | 0 => s(0,1)
  | 1 => s(0,2)
  | 2 => s(0,3)

theorem k4_222 :
    (∀ R ∈ rows222, R ⊆ K4.edgeFinset ∧ ∀ v, Even (R.filter (v∈·)).card) ∧
    (∀ e ∈ K4.edgeFinset, ∃ R ∈ rows222, e∈R) ∧
    (∀ i : Fin 3, rows222.countP (fun R => decide (port i∈R))=2) ∧
    (rows222.map Finset.card).sum=9 := by decide +kernel

theorem k4_112 : ∀ d : Fin 3,
    (∀ R ∈ rows112 d, R ⊆ K4.edgeFinset ∧ ∀ v, Even (R.filter (v∈·)).card) ∧
    (∀ e ∈ K4.edgeFinset, ∃ R ∈ rows112 d, e∈R) ∧
    (∀ i : Fin 3, (rows112 d).countP (fun R => decide (port i∈R))=(if i=d then 2 else 1)) ∧
    ((rows112 d).map Finset.card).sum=8 := by decide +kernel

theorem k4_root_edges :
    ∀ e : Sym2 (Fin 4), e ∈ K4.edgeFinset →
      ((0 : Fin 4) ∈ e ↔ ∃ i : Fin 3, port i=e) := by decide +kernel

end H1Dispatch.K4


namespace H1Dispatch.K4
open SimpleGraph Finset

theorem complete_of_four_cubic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h4 : Fintype.card V = 4)
    (h3 : ∀ v, G.degree v = 3) : G = ⊤ := by
  have hn (v : V) : G.neighborFinset v = univ.erase v := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm,mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ _),card_univ,h4,card_neighborFinset_eq_degree,h3]
  ext v w
  rw [← G.mem_neighborFinset,hn,Finset.mem_erase]
  simp [ne_comm]

theorem transportK4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G = ⊤) (e : Fin 4 ≃ V)
    (rs : List ER)
    (hs : ∀ R ∈ rs, R ⊆ K4.edgeFinset ∧ ∀ v, Even (R.filter (v∈·)).card)
    (hc : ∀ f ∈ K4.edgeFinset, ∃ R ∈ rs, f∈R) :
    ∃ xs : List (Finset (Sym2 V)),
      (∀ R ∈ xs, R ⊆ G.edgeFinset ∧ ∀ v, Even (R.filter (v∈·)).card) ∧
      (∀ f ∈ G.edgeFinset, ∃ R ∈ xs, f ∈ R) ∧
      (xs.map Finset.card).sum = (rs.map Finset.card).sum ∧
      ∀ f : Sym2 (Fin 4), xs.countP (fun R => decide (Sym2.map e f∈R)) =
        rs.countP (fun R => decide (f∈R)) := by
  let E := e.toEmbedding.sym2Map
  let xs := rs.map (fun R => R.map E)
  have adj (a b : Fin 4) : G.Adj (e a) (e b) ↔ K4.Adj a b := by
    rw [hG]
    simp [e.injective.eq_iff]
  have emb (f : Sym2 (Fin 4)) : E f ∈ G.edgeFinset ↔ f ∈ K4.edgeFinset := by
    induction f using Sym2.inductionOn with
    | hf x y =>
      change s(e x,e y) ∈ G.edgeFinset ↔ s(x,y) ∈ K4.edgeFinset
      rw [mem_edgeFinset,mem_edgeFinset]
      exact adj x y
  refine ⟨xs,?_,?_,?_,?_⟩
  · intro R h
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp h
    constructor
    · intro f hf
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hf
      exact (emb a).mpr ((hs S hS).1 ha)
    · intro v
      obtain ⟨i,rfl⟩ := e.surjective v
      rw [Finset.filter_map,Finset.card_map]
      have hp : (S.filter (fun a => e i∈E a)) = S.filter (i∈·) := by
        ext a
        induction a using Sym2.inductionOn with
        | hf a b => simp [E,Sym2.mem_iff,e.injective.eq_iff]
      change Even (S.filter (fun a => e i∈E a)).card
      rw [hp]
      exact (hs S hS).2 i
  · intro f hf
    induction f using Sym2.inductionOn with
    | hf a b =>
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨j,rfl⟩ := e.surjective b
      obtain ⟨R,hR,hr⟩ := hc s(i,j) ((emb _).mp hf)
      exact ⟨R.map E,List.mem_map.mpr ⟨R,hR,rfl⟩,Finset.mem_map.mpr ⟨s(i,j),hr,rfl⟩⟩
  · simp [xs,List.map_map,Function.comp_def,Finset.card_map]
  · intro f
    rw [List.countP_map]
    apply List.countP_congr
    intro R _
    have hh : E f ∈ R.map E ↔ f ∈ R := by
      constructor
      · intro h
        obtain ⟨a,ha,hex⟩ := Finset.mem_map.mp h
        exact (E.injective hex) ▸ ha
      · intro h
        exact Finset.mem_map.mpr ⟨f,h,rfl⟩
    change decide (E f ∈ R.map E) = true ↔ decide (f∈R) = true
    simpa only [decide_eq_true_eq] using hh

end H1Dispatch.K4


namespace H1Dispatch.K4
open SimpleGraph Finset

theorem k4_for_matching_root_counts (τ : Fin 3 → ℕ)
    (hlo : ∀ i, 1 ≤ τ i) (hhi : ∀ i, τ i ≤ 2)
    (he : Even (τ 0+τ 1+τ 2)) :
    ∃ rs : List ER,
      (∀ R ∈ rs, R ⊆ K4.edgeFinset ∧ ∀ v, Even (R.filter (v∈·)).card) ∧
      (∀ e ∈ K4.edgeFinset, ∃ R ∈ rs, e∈R) ∧
      (∀ i, rs.countP (fun R => decide (port i∈R))=τ i) ∧
      (rs.map Finset.card).sum ≤ τ 0+τ 1+τ 2+4 := by
  obtain ⟨k,hk⟩ := he
  have hc : (τ 0=2 ∧ τ 1=1 ∧ τ 2=1) ∨ (τ 0=1 ∧ τ 1=2 ∧ τ 2=1) ∨
    (τ 0=1 ∧ τ 1=1 ∧ τ 2=2) ∨ (τ 0=2 ∧ τ 1=2 ∧ τ 2=2) := by
    have h0 := hlo 0
    have h1 := hlo 1
    have h2 := hlo 2
    have h0' := hhi 0
    have h1' := hhi 1
    have h2' := hhi 2
    omega
  rcases hc with h | h | h | h
  · obtain ⟨hs,hc,ht,hl⟩ := k4_112 0
    refine ⟨rows112 0,hs,hc,?_ ,by omega⟩
    intro i
    rw [ht]
    fin_cases i <;> simp_all
  · obtain ⟨hs,hc,ht,hl⟩ := k4_112 1
    refine ⟨rows112 1,hs,hc,?_ ,by omega⟩
    intro i
    rw [ht]
    fin_cases i <;> simp_all
  · obtain ⟨hs,hc,ht,hl⟩ := k4_112 2
    refine ⟨rows112 2,hs,hc,?_ ,by omega⟩
    intro i
    rw [ht]
    fin_cases i <;> simp_all
  · obtain ⟨hs,hc,ht,hl⟩ := k4_222
    refine ⟨rows222,hs,hc,?_ ,by omega⟩
    intro i
    rw [ht]
    fin_cases i <;> simp_all

end H1Dispatch.K4


namespace H1Dispatch
open SimpleGraph Finset H1OrdinaryThreeCut H1CapClosure
open H1Dispatch.K4

theorem glue_triangle_K4_labeled {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableEq (Option L)] [DecidableRel (capGraph G L).Adj]
    [Fintype (Option (Lᶜ : Set V))] [DecidableEq (Option (Lᶜ : Set V))]
    [DecidableRel (capGraph G Lᶜ).Adj]
    (pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (pR : ∀ v ∈ (Lᶜ : Set V), ∀ a b, a ∉ (Lᶜ : Set V) → b ∉ (Lᶜ : Set V) →
      G.Adj v a → G.Adj v b → a = b)
    (q : (crossEdges G L).ncard = 3)
    (seam : Fin 3 ↪ Sym2 V) (hm : ∀ E, E ∈ crossEdges G L ↔ ∃ i, seam i = E)
    (e : Fin 4 ≃ Option L) (hLcomplete : capGraph G L = ⊤)
    (hLport : ∀ i, Sym2.map e (port i) = Sym2.map (capMap L) (seam i))
    (hRcubic : ∀ a, (capGraph G Lᶜ).degree a = 3)
    (hsmall : Fintype.card (Option (Lᶜ : Set V)) ≤ 18)
    (hdiff : G.edgeFinset.card = (capGraph G Lᶜ).edgeFinset.card + 3)
    (ys : List (RowAt Lᶜ))
    (hy : ∀ B ∈ ys, B ⊆ (capGraph G Lᶜ).edgeFinset ∧ ∀ v, Even (B.filter (v ∈ ·)).card)
    (cy : ∀ E ∈ (capGraph G Lᶜ).edgeFinset, ∃ B ∈ ys, E ∈ B)
    (byCost : 5*(ys.map Finset.card).sum ≤ 7*(capGraph G Lᶜ).edgeFinset.card) :
    ∃ rs : List (Finset (Sym2 V)),
      (∀ A ∈ rs, A ⊆ G.edgeFinset ∧ ∀ v, Even (A.filter (v ∈ ·)).card) ∧
      (∀ E ∈ G.edgeFinset, ∃ A ∈ rs, E ∈ A) ∧
      5 * (rs.map Finset.card).sum ≤ 7 * G.edgeFinset.card := by
  let H := capGraph G Lᶜ
  have hc : 2*H.edgeFinset.card = 3*Fintype.card (Option (Lᶜ : Set V)) := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    simp [H,hRcubic,Nat.mul_comm]
  have hRnat : (ys.map Finset.card).sum ≤ 2 * Fintype.card (Option (Lᶜ : Set V)) + 1 := by
    change 5*(ys.map Finset.card).sum ≤ 7*H.edgeFinset.card at byCost
    omega
  have hmR : ∀ E, E ∈ crossEdges G Lᶜ ↔ ∃ i, seam i=E := by
    intro E
    rw [crossEdges_compl_eq]
    exact hm E
  obtain ⟨stR,stRe,stRi⟩ := capStub_exists G Lᶜ seam hmR pR
  obtain ⟨stL,stLe,stLi⟩ := capStub_exists G L seam hm pL
  let τ (i : Fin 3) := ys.countP (fun B => decide (stR i ∈ B))
  have bounds (i : Fin 3) : 1≤τ i ∧ τ i≤2 := by
    have hmem : stR i ∈ H.incidenceFinset none := by
      rw [stRi]
      exact Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩
    rw [incidenceFinset_eq_filter] at hmem
    exact row_useCount_small H ys hRcubic (fun B hB => (hy B hB).1)
      (fun B hB => (hy B hB).2) cy hRnat _ (mem_filter.mp hmem).1
  have rbill : (ys.map fun B => (B.filter (none∈·)).card).sum = τ 0+τ 1+τ 2 :=
    sum_actual_root_traffic H none stR stRi ys (fun B hB => (hy B hB).1)
  have evenR : Even (τ 0+τ 1+τ 2) := by
    rw [← rbill]
    exact incSum_even ys none (fun B hB => (hy B hB).2 none)
  obtain ⟨rt,hrt,crt,trt,lrt⟩ := k4_for_matching_root_counts τ
    (fun i => (bounds i).1) (fun i => (bounds i).2) evenR
  obtain ⟨xs,hx,cx,lx,tx⟩ := transportK4 (capGraph G L) hLcomplete e rt hrt crt
  have left (i : Fin 3) : xs.countP (fun A => decide (stL i ∈ A)) = τ i := by
    rw [stLe,← hLport,tx]
    exact trt i
  have same : ∀ E ∈ crossEdges G L,
      xs.countP (fun A => decide (Sym2.map (capMap L) E ∈ A)) =
      ys.countP (fun B => decide (Sym2.map (capMap Lᶜ) E ∈ B)) := by
    intro E hE
    obtain ⟨i,rfl⟩ := (hm E).mp hE
    rw [← stLe,← stRe,left]
  have lbill : (xs.map fun A => (A.filter (none∈·)).card).sum = τ 0+τ 1+τ 2 := by
    rw [sum_actual_root_traffic (capGraph G L) none stL stLi xs (fun A hA => (hx A hA).1),
      left,left,left]
  obtain ⟨rs,hs,hc,hbill⟩ := from_same_cap_traffic G L q pL pR xs ys hx hy cx cy same
  rw [lbill,lx] at hbill
  change G.edgeFinset.card = H.edgeFinset.card+3 at hdiff
  change 5*(ys.map Finset.card).sum ≤ 7*H.edgeFinset.card at byCost
  exact ⟨rs,hs,hc,by omega⟩

end H1Dispatch


namespace H1Dispatch.K4
open SimpleGraph Finset

theorem reindex_equal_range {α β : Type*} [Finite α]
    (s t : α ↪ β) (hh : Set.range s = Set.range t) :
    ∃ p : α ≃ α, ∀ i, s (p i) = t i := by
  classical
  have H (i : α) : ∃ j, s j=t i := by
    change t i ∈ Set.range s
    rw [hh]
    exact ⟨i,rfl⟩
  choose p hp using H
  have hi : Function.Injective p := by
    intro i j h
    exact t.injective ((hp i).symm.trans ((congrArg s h).trans (hp j)))
  exact ⟨Equiv.ofBijective p ⟨hi,Finite.surjective_of_injective hi⟩,hp⟩

theorem port_inj : Function.Injective port := by decide +kernel

theorem port_valid : ∀ k : Fin 3, port k ∈ K4.edgeFinset ∧ (0 : Fin 4) ∈ port k := by decide +kernel

theorem K4_root_reindex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G=⊤)
    (h4 : Fintype.card V=4) (root : V)
    (st : Fin 3 ↪ Sym2 V) (hinc : G.incidenceFinset root = (univ : Finset (Fin 3)).map st) :
    ∃ (e : Fin 4 ≃ V) (p : Fin 3 ≃ Fin 3), e 0=root ∧
      ∀ i, Sym2.map e (port i)=st (p i) := by
  classical
  let f : Fin 4 ≃ V := (Fintype.equivFinOfCardEq h4).symm
  let e := (Equiv.swap 0 (f.symm root)).trans f
  have e0 : e 0=root := by simp [e]
  let EE := e.toEmbedding.sym2Map
  let t : Fin 3 ↪ Sym2 V := (⟨port,port_inj⟩ : Fin 3 ↪ Sym2 (Fin 4)).trans EE
  have adj (a b : Fin 4) : G.Adj (e a) (e b) ↔ K4.Adj a b := by rw [hG]; simp [e.injective.eq_iff]
  have hR : Set.range st = Set.range t := by
    ext E
    have hst : E ∈ Set.range st ↔ E ∈ G.incidenceFinset root := by
      rw [hinc]
      simp [Set.mem_range,Finset.mem_map]
    rw [hst]
    induction E using Sym2.inductionOn with
    | hf a b =>
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨j,rfl⟩ := e.surjective b
      rw [incidenceFinset_eq_filter,Finset.mem_filter,mem_edgeFinset]
      change G.Adj (e i) (e j) ∧ root ∈ s(e i,e j) ↔ _
      rw [adj]
      simp only [← e0,Sym2.mem_iff,e.injective.eq_iff]
      constructor
      · rintro ⟨hij,hr⟩
        obtain ⟨k,hk⟩ := (k4_root_edges s(i,j) (mem_edgeFinset.mpr hij)).mp (by simpa using hr)
        exact ⟨k,congrArg EE hk⟩
      · rintro ⟨k,hk⟩
        have hk' : port k=s(i,j) := EE.injective hk
        have hf := port_valid k
        rw [hk'] at hf
        exact ⟨mem_edgeFinset.mp hf.1,by simpa using hf.2⟩
  obtain ⟨p,hp⟩ := reindex_equal_range st t hR
  exact ⟨e,p,e0,fun i => (hp i).symm⟩

end H1Dispatch.K4


namespace H1Dispatch
open SimpleGraph Finset

theorem cubic_order_at_h1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hs : G.edgeFinset.card < 30) :
    Fintype.card V ≤ 18 ∧ Fintype.card V % 2 = 0 := by
  have hf : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp [hc,Nat.mul_comm]
  omega

theorem triangle_free_factor_ring_min {V : Type*} (G F : SimpleGraph V)
    (hFG : F ≤ G) (hf : G.CliqueFree 3) {u : V}
    (p : F.Walk u u) (hp : p.IsCycle) : 4 ≤ p.length := by
  have h3 := hp.three_le_length
  by_contra! h
  have hlen : p.length = 3 := by omega
  obtain ⟨s,hs⟩ := (is3Clique_iff_exists_cycle_length_three (G := F)).mpr ⟨u,p,hp,hlen⟩
  exact hf s (hs.mono hFG)

theorem odd_rings_count_mod_two (p : List Nat) :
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

theorem min_two_odd_rings (p : List Nat) (he : p.sum%2=0)
    (ho : ∃ n ∈ p, n%2=1) : 2 ≤ (p.filter (fun k => k%2==1)).length := by
  obtain ⟨n,hn,hmod⟩ := ho
  have hmem : n ∈ p.filter (fun k => k%2==1) := List.mem_filter.mpr ⟨hn,by simp [hmod]⟩
  have hne : p.filter (fun k => k%2==1) ≠ [] := by intro h; simp [h] at hmem
  have hlen := List.length_pos_iff.mpr hne
  have hpar := odd_rings_count_mod_two p
  omega

theorem cubic_factor_to_mate {V : Type*} [Fintype V] [DecidableEq V]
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
open Finset

theorem cap_order_count {V : Type*} [Fintype V] (L : Set V)
    [Fintype (Option L)] [Fintype (Option (Lᶜ : Set V))] :
    Fintype.card (Option L) + Fintype.card (Option (Lᶜ : Set V)) = Fintype.card V + 2 := by
  classical
  have hn : Nat.card (L ⊕ (Lᶜ : Set V)) = Nat.card V :=
    Nat.card_congr (Equiv.Set.sumCompl L)
  rw [Nat.card_sum] at hn
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Finite.card_option,Finite.card_option,
    ← Nat.card_eq_fintype_card]
  omega

end H1Dispatch


namespace H1Dispatch
open SimpleGraph Finset

def NativeH1Cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ rows : List (Finset (Sym2 V)),
    (∀ r ∈ rows, r ⊆ G.edgeFinset ∧ ∀ v, Even (r.filter (v∈·)).card) ∧
    (∀ e ∈ G.edgeFinset, ∃ r ∈ rows, e∈r) ∧
    5*(rows.map Finset.card).sum ≤ 7*G.edgeFinset.card

end H1Dispatch


namespace H1Dispatch
open SimpleGraph Finset H1OrdinaryThreeCut

theorem existing_two_even_native_h1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v=3)
    (S T : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset)
    (hU : S ∪ T = G.edgeFinset)
    (hse : ∀ v, Even (S.filter (v∈·)).card) (hte : ∀ v, Even (T.filter (v∈·)).card) :
    NativeH1Cover G := by
  have hf (v : V) : (G.edgeFinset.filter (v∈·)).card = 3 := by
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,hc]
  have hLoc (v : V) : (S.filter (v∈·)).card=2 ∧ (T.filter (v∈·)).card=2 := by
    have hls := card_le_card (filter_subset_filter (fun e => v∈e) hS)
    have hlt := card_le_card (filter_subset_filter (fun e => v∈e) hT)
    have huo := congrArg (fun X : Finset (Sym2 V) => (X.filter (v∈·)).card) hU
    rw [filter_union,hf] at huo
    have hsum := Finset.card_union_le (S.filter (v∈·)) (T.filter (v∈·))
    rw [huo] at hsum
    obtain ⟨a,ha⟩ := hse v
    obtain ⟨b,hb⟩ := hte v
    rw [hf] at hls hlt
    omega
  have sl : S.card = Fintype.card V := by
    have h := rowHandshake G S hS
    simp [fun v => (hLoc v).1,Nat.mul_comm] at h
    omega
  have tl : T.card = Fintype.card V := by
    have h := rowHandshake G T hT
    simp [fun v => (hLoc v).2,Nat.mul_comm] at h
    omega
  have hg : 2*G.edgeFinset.card=3*Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]; simp [hc,Nat.mul_comm]
  refine ⟨[S,T],?_,?_,?_⟩
  · intro W hW
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl
    · exact ⟨hS,hse⟩
    · exact ⟨hT,hte⟩
  · intro e he
    rw [←hU,mem_union] at he
    rcases he with h | h
    · exact ⟨S,by simp,h⟩
    · exact ⟨T,by simp,h⟩
  · simp [sl,tl]
    omega

end H1Dispatch


namespace H1Dispatch
open SimpleGraph Finset H1CapClosure H1Dispatch.K4

theorem reduce_distinct_triangle_three_pole {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Set V)
    [Fintype (Option L)] [DecidableEq (Option L)] [DecidableRel (capGraph G L).Adj]
    [Fintype (Option (Lᶜ : Set V))] [DecidableEq (Option (Lᶜ : Set V))]
    [DecidableRel (capGraph G Lᶜ).Adj]
    (hb : ∀ E ∈ G.edgeSet, ¬ G.IsBridge E) (hc : ∀ v, G.degree v=3)
    (hs : G.edgeFinset.card < 30) (q : (crossEdges G L).ncard=3)
    (h4 : Fintype.card (Option L)=4)
    (pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a = b)
    (pR : ∀ v ∈ (Lᶜ : Set V), ∀ a b, a ∉ (Lᶜ : Set V) → b ∉ (Lᶜ : Set V) →
      G.Adj v a → G.Adj v b → a = b)
    (u v : V) (hu : u ∈ L) (hv : v ∈ L) (huv : u≠v)
    (solve : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ E ∈ H.edgeSet, ¬ H.IsBridge E) → (∀ a, H.degree a=3) →
      H.edgeFinset.card < G.edgeFinset.card → NativeH1Cover H) :
    NativeH1Cover G := by
  have qR : (crossEdges G Lᶜ).ncard=3 := by rw [crossEdges_compl_eq]; exact q
  obtain ⟨hrB,hrCub,hrLt⟩ :=
    three_cap_valid G Lᶜ hb hc pR qR u v (by simpa using hu) (by simpa using hv) huv
  obtain ⟨ys,hy,cy,byCost⟩ := solve _ (capGraph G Lᶜ) hrB hrCub hrLt
  have hLC (a : Option L) : (capGraph G L).degree a=3 :=
    (ncard_neighbor_eq_degree _ a).symm.trans
      (cap_cubic G L (fun a => (ncard_neighbor_eq_degree G a).trans (hc a)) pL
        ((cross_ncard_ports G L pL).symm.trans q) a)
  have hLcom := complete_of_four_cubic (capGraph G L) h4 hLC
  obtain ⟨seam,hm⟩ := three_origin_seam G L q
  obtain ⟨stub,hstem,hstub⟩ := capStub_exists G L seam hm pL
  obtain ⟨e,p,_,hlabel⟩ := K4_root_reindex (capGraph G L) hLcom h4 none stub hstub
  let seam' := p.toEmbedding.trans seam
  have seamCov : ∀ E, E ∈ crossEdges G L ↔ ∃ i, seam' i=E := by
    intro E
    rw [hm]
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := p.surjective i
      exact ⟨j,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨p i,rfl⟩
  have he (i : Fin 3) : Sym2.map e (port i) = Sym2.map (capMap L) (seam' i) :=
    (hlabel i).trans (hstem (p i))
  have hn := (cubic_order_at_h1 G hc hs).1
  have hcOrder := cap_order_count L
  have hdiff : G.edgeFinset.card = (capGraph G Lᶜ).edgeFinset.card + 3 := by
    have h0 : 2*G.edgeFinset.card = 3*Fintype.card V := by
      rw [← G.sum_degrees_eq_twice_card_edges]; simp [hc,Nat.mul_comm]
    have h1 : 2*(capGraph G Lᶜ).edgeFinset.card =
        3*Fintype.card (Option (Lᶜ : Set V)) := by
      rw [← (capGraph G Lᶜ).sum_degrees_eq_twice_card_edges]; simp [hrCub,Nat.mul_comm]
    omega
  exact glue_triangle_K4_labeled G L pL pR q seam' seamCov e hLcom he hrCub (by omega)
    hdiff ys hy cy byCost

end H1Dispatch

namespace H1Dispatch
open SimpleGraph Finset H1CapClosure

theorem cubic_triangle_cap_geometry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v=3)
    (X : Finset V) (ht : G.IsNClique 3 X) [Fintype (Option (X : Set V))] :
    (∀ v ∈ (X : Set V), ∀ a b, a ∉ (X : Set V) → b ∉ (X : Set V) →
      G.Adj v a → G.Adj v b → a=b) ∧
    (crossEdges G (X : Set V)).ncard=3 ∧ Fintype.card (Option (X : Set V))=4 ∧
    ∃ u ∈ X, ∃ v ∈ X, u≠v := by
  classical
  let L : Set V := X
  have hX : X.card=3 := ht.card_eq
  have internal (v : V) (hv : v∈X) : G.neighborFinset v ∩ X = X.erase v := by
    ext a
    rw [mem_inter,mem_neighborFinset,mem_erase]
    exact ⟨fun ⟨ha,hxa⟩ => ⟨ha.ne.symm,hxa⟩,fun ⟨hne,hxa⟩ => ⟨ht.1 hv hxa hne.symm,hxa⟩⟩
  have unique (v : V) (hv : v∈X) :
      ∃ a, a∉X ∧ G.Adj v a ∧ ∀ b, b∉X → G.Adj v b → b=a := by
    let N := G.neighborFinset v
    have hN : N.card=3 := (card_neighborFinset_eq_degree G v).trans (hc v)
    have hcard : (N \ X).card=1 := by
      have hE : N \ X = N \ (N ∩ X) := by ext a; simp [Finset.mem_sdiff]
      rw [hE,card_sdiff_of_subset inter_subset_left]
      change N.card - (G.neighborFinset v ∩ X).card=1
      rw [hN,internal v hv,card_erase_of_mem hv,hX]
    obtain ⟨a,ha⟩ := card_eq_one.mp hcard
    have hmem : a ∈ N \ X := by rw [ha]; simp
    obtain ⟨han,hax⟩ := mem_sdiff.mp hmem
    refine ⟨a,hax,(mem_neighborFinset _ _ _).mp han,?_⟩
    intro b hbx hb
    have hh : b ∈ N \ X := mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hb,hbx⟩
    rw [ha,Finset.mem_singleton] at hh
    exact hh
  have pL : ∀ v ∈ L, ∀ a b, a ∉ L → b ∉ L → G.Adj v a → G.Adj v b → a=b := by
    intro v hv a b ha hb hva hvb
    obtain ⟨x,_,_,hf⟩ := unique v hv
    exact (hf a ha hva).trans (hf b hb hvb).symm
  have hp : portSet G L = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨a,ha,hva,_⟩ := unique v.val v.property
    exact ⟨a,ha,hva⟩
  have hCL : Nat.card L=3 := by
    rw [← Set.ncard_univ]
    simp [L,hX]
  refine ⟨pL,?_,?_,?_⟩
  · rw [cross_ncard_ports G L pL,hp,Set.ncard_univ,hCL]
  · rw [← Nat.card_eq_fintype_card,Finite.card_option,hCL]
  · have hpos : 1<X.card := by omega
    obtain ⟨u,hu,v,hv,hd⟩ := Finset.one_lt_card.mp hpos
    exact ⟨u,hu,v,hv,hd⟩

end H1Dispatch

namespace H1Dispatch
open SimpleGraph Finset H1CapClosure

theorem reduce_distinct_neighbor_triangle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    [Fintype (Option (X : Set V))] [DecidableEq (Option (X : Set V))]
    [DecidableRel (capGraph G (X : Set V)).Adj]
    [Fintype (Option ((X : Set V)ᶜ : Set V))] [DecidableEq (Option ((X : Set V)ᶜ : Set V))]
    [DecidableRel (capGraph G (X : Set V)ᶜ).Adj]
    (hb : ∀ E ∈ G.edgeSet, ¬ G.IsBridge E) (hc : ∀ v, G.degree v=3)
    (hs : G.edgeFinset.card < 30) (hx : G.IsNClique 3 X)
    (hdist : ∀ y ∉ X, ∀ u v, u∈X → v∈X → G.Adj y u → G.Adj y v → u=v)
    (solve : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ E ∈ H.edgeSet, ¬ H.IsBridge E) → (∀ a, H.degree a=3) →
      H.edgeFinset.card < G.edgeFinset.card → NativeH1Cover H) :
    NativeH1Cover G := by
  obtain ⟨pL,q,h4,u,hu,v,hv,huv⟩ := cubic_triangle_cap_geometry G hc X hx
  have pR : ∀ y ∈ ((X : Set V)ᶜ : Set V), ∀ a b,
      a ∉ ((X : Set V)ᶜ : Set V) → b ∉ ((X : Set V)ᶜ : Set V) →
      G.Adj y a → G.Adj y b → a=b := by
    intro y hy a b ha hb
    exact hdist y hy a b (by simpa using ha) (by simpa using hb)
  exact reduce_distinct_triangle_three_pole G (X : Set V) hb hc hs q h4 pL pR u v hu hv huv solve

end H1Dispatch


-- H1AlignedTriangle3CutFinal
namespace H1Dispatch
open SimpleGraph Finset H1CapClosure

theorem reduce_every_triangle_verified {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (con : G.Connected)
    (hc : ∀ v,G.degree v=3) (hb : ∀ E∈G.edgeSet, ¬ G.IsBridge E)
    (hsize : G.edgeFinset.card<30) (X : Finset V) (hX : G.IsNClique 3 X)
    (solve : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ E∈H.edgeSet, ¬ H.IsBridge E) → (∀ v,H.degree v=3) →
      H.edgeFinset.card<G.edgeFinset.card → NativeH1Cover H) : NativeH1Cover G := by
  classical
  by_cases hdist : ∀ y∉X, ∀ a b, a∈X → b∈X → G.Adj y a → G.Adj y b → a=b
  · letI : Fintype (Option (X : Set V)) := Fintype.ofFinite _
    letI : Fintype (Option ((X : Set V)ᶜ : Set V)) := Fintype.ofFinite _
    letI : DecidableRel (capGraph G (X : Set V)).Adj := Classical.decRel _
    letI : DecidableRel (capGraph G (X : Set V)ᶜ).Adj := Classical.decRel _
    exact reduce_distinct_neighbor_triangle G X hb hc hsize hX hdist solve
  · push_neg at hdist
    obtain ⟨x,hx,a,b,ha,hb',hxa,hxb,hab⟩ := hdist
    have solve' (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (hh : ∀ E∈H.edgeSet, ¬H.IsBridge E) (hC : ∀ v,H.degree v=3)
        (hlt : H.edgeFinset.card<G.edgeFinset.card) : H1TwoWire.BudgetCover H := by
      obtain ⟨rs,hr,he,hcost⟩ := solve W H hh hC hlt
      exact ⟨rs,⟨hr,he⟩,hcost⟩
    obtain ⟨rs,hr,hcost⟩ := H1TwoWire.reduce_repeated_neighbor_triangle G con hc hb hsize
      X hX a b x ha hb' hab hx hxa.symm hxb.symm solve'
    exact ⟨rs,hr.1,hr.2,hcost⟩

end H1Dispatch


open SimpleGraph

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro V _ _ G _ hb hc hsize hkind solve
  rcases hkind with ⟨_, hdis⟩ | ⟨hcon, X, hX⟩
  · have smaller (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
          (hlt : Fintype.card W < Fintype.card V) (hc' : ∀ v, J.degree v = 3)
          (hb' : J.IsBridgeless) :
          ∃ ss, H1Disconnected.Native J ss ∧ 5 * (ss.map Finset.card).sum ≤ 7 * J.edgeFinset.card := by
        have edge_lt : J.edgeFinset.card < G.edgeFinset.card := by
          have hk : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
            rw [← G.sum_degrees_eq_twice_card_edges]
            simp [hc, Nat.mul_comm]
          have hj : 2 * J.edgeFinset.card = 3 * Fintype.card W := by
            rw [← J.sum_degrees_eq_twice_card_edges]
            simp [hc', Nat.mul_comm]
          omega
        obtain ⟨rs, hr, he, hp⟩ := solve W J hb' hc' edge_lt
        exact ⟨rs, ⟨hr, he⟩, hp⟩
    obtain ⟨rs, hr, hcost⟩ := H1Disconnected.reduce_disconnected G hdis hc hb smaller
    exact ⟨rs, hr.1, hr.2, hcost⟩
  · exact H1Dispatch.reduce_every_triangle_verified G hcon hc hb hsize X hX solve
