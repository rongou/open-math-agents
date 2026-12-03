import OMAStatements.S_opg_domination_in_cubic_graphs
import Mathlib

/-!
# Reducing 3-connected cubic domination to orders divisible by six

Replace vertices of the six-vertex complete bipartite graph with copies
of the original graph minus one vertex. The construction has order
divisible by six and stays cubic and 3-connected. From a dominating set
in the expanded graph, restrict to a least-used copy and restore the
removed vertex. This yields the required rounded bound in the original graph.
-/

namespace OMA.R_opg_domination_in_cubic_graphs_R3

open OMA.S_opg_domination_in_cubic_graphs (IsKConnected IsDominating)

open Finset SimpleGraph

private abbrev Block := Bool × Fin 3

private abbrev Old {V : Type} (v : V) := {x : V // x ≠ v}

private def Across {V : Type} {v : V} (label : Fin 3 → Old v) (p q : Block × Old v) : Prop :=
  p.1.1 ≠ q.1.1 ∧ p.2 = label q.1.2 ∧ q.2 = label p.1.2

private def copies {V : Type} (G : SimpleGraph V) {v : V}
    (label : Fin 3 → Old v) : SimpleGraph (Block × Old v) where
  Adj p q := (p.1 = q.1 ∧ G.Adj p.2.val q.2.val) ∨ Across label p q
  symm := ⟨by
    intro p q h
    exact h.elim (fun h => Or.inl ⟨h.1.symm,h.2.symm⟩)
      (fun h => Or.inr ⟨h.1.symm,h.2.2,h.2.1⟩)⟩
  loopless := ⟨by intro p h; exact h.elim (fun h => G.loopless.irrefl _ h.2) (fun h => h.1 rfl)⟩

private instance {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (label : Fin 3 → Old v) : DecidableRel (copies G label).Adj :=
  fun p q => by unfold copies Across; infer_instance

private theorem localReach {V : Type} (G : SimpleGraph V) {v : V}
    (label : Fin 3 → Old v) (S : Finset (Block × Old v)) (b : Block)
    (P : Set V) (hin : ∀ x ∈ P, x ≠ v)
    (good : ∀ x (h : x ∈ P), (b,(⟨x,hin x h⟩ : Old v)) ∉ S)
    {x y : P} (h : (G.induce P).Reachable x y) :
    ((copies G label).induce ((S : Set (Block × Old v))ᶜ)).Reachable
      ⟨(b,⟨x.val,hin _ x.2⟩),good _ x.2⟩
      ⟨(b,⟨y.val,hin _ y.2⟩),good _ y.2⟩ := by
  let f : (G.induce P) →g ((copies G label).induce ((S : Set (Block × Old v))ᶜ)) :=
    { toFun := fun x => ⟨(b,⟨ x.val,hin _ x.2⟩),good _ x.2⟩
      map_rel' := fun h => Or.inl ⟨rfl,h⟩ }
  exact h.map f

/-- Restrict to one copy and add the deleted vertex back. -/
private theorem dominates_original {V : Type} [DecidableEq V] (G : SimpleGraph V) {v : V}
    (label : Fin 3 → Old v) (isPort : ∀ i, G.Adj (label i).val v)
    (D : Finset (Block × Old v)) (hd : IsDominating (copies G label) D) (b : Block) :
    ∃ T : Finset V, IsDominating G T ∧
      T.card ≤ (D.filter fun p => p.1 = b).card + 1 := by
  classical
  let Q := D.filter fun p => p.1 = b
  let F := Q.image (fun p => p.2.val)
  refine ⟨insert v F,?_,?_⟩
  · intro w
    by_cases h : w = v
    · exact Or.inl (by simp [h])
    let x : Old v := ⟨w,h⟩
    rcases hd (b,x) with hD | ⟨⟨c,y⟩,hD,hAdj⟩
    · exact Or.inl (mem_insert_of_mem (mem_image.mpr ⟨(b,x),mem_filter.mpr ⟨hD,rfl⟩,rfl⟩))
    · rcases hAdj with ⟨hbc,hxy⟩ | ⟨_,hlabel,_⟩
      · exact Or.inr ⟨y.val,mem_insert_of_mem (mem_image.mpr
          ⟨(c,y),mem_filter.mpr ⟨hD,hbc.symm⟩,rfl⟩),hxy⟩
      · exact Or.inr ⟨v,mem_insert_self _ _,by simpa [← hlabel] using isPort c.2⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

private theorem port_label {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : G.IsRegularOfDegree 3) (v : V) :
    ∃ label : Fin 3 → Old v, Function.Injective label ∧
      ∀ x : Old v, G.Adj x.val v ↔ ∃ i, x = label i := by
  let e : Fin 3 ≃ G.neighborSet v :=
    Fintype.equivOfCardEq (by rw [card_neighborSet_eq_degree,hg v,Fintype.card_fin])
  let label (i : Fin 3) : Old v := ⟨(e i).val,(e i).property.ne.symm⟩
  refine ⟨label,fun i j hij => ?_,fun x => ?_⟩
  · apply e.injective
    exact Subtype.ext (congrArg (fun w : Old v => w.val) hij)
  · constructor
    · intro h
      let y : G.neighborSet v := ⟨x.val,h.symm⟩
      obtain ⟨i,hi⟩ := e.surjective y
      exact ⟨i,Subtype.ext (congrArg (fun w : G.neighborSet v => w.val) hi.symm)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property.symm

private theorem copies_cubic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : G.IsRegularOfDegree 3) {v : V}
    (label : Fin 3 → Old v) (hl : Function.Injective label)
    (hp : ∀ x : Old v, G.Adj x.val v ↔ ∃ i, x = label i) :
    (copies G label).IsRegularOfDegree 3 := by
  classical
  intro p
  let H := copies G label
  let F (q : H.neighborSet p) : G.neighborSet p.2.val := ⟨
    if p.1 = q.val.1 then q.val.2.val else v,
    by
      rcases q.property with ⟨he,hA⟩ | ⟨he,hp',_⟩
      · simpa [he] using hA
      · have hn : p.1 ≠ q.val.1 := fun hh => he (congrArg Prod.fst hh)
        simp only [if_neg hn]
        exact (hp _).mpr ⟨q.val.1.2,hp'⟩⟩
  have hfint {q : H.neighborSet p} (h : p.1 = q.val.1) : (F q).val = q.val.2.val := if_pos h
  have hfext {q : H.neighborSet p} (h : p.1 ≠ q.val.1) : (F q).val = v := if_neg h
  have hAext {q : H.neighborSet p} (h : p.1 ≠ q.val.1) : Across label p q.val :=
    (show _ ∨ _ from q.property).resolve_left (fun h' => h h'.1)
  have finj : Function.Injective F := by
    intro a b h
    have Hval : (F a).val = (F b).val := congrArg Subtype.val h
    by_cases ha : p.1 = a.val.1 <;> by_cases hb : p.1 = b.val.1
    · rw [hfint ha,hfint hb] at Hval
      exact Subtype.ext (Prod.ext (ha.symm.trans hb) (Subtype.ext Hval))
    · rw [hfint ha,hfext hb] at Hval
      exact (a.val.2.property Hval).elim
    · rw [hfext ha,hfint hb] at Hval
      exact (b.val.2.property Hval.symm).elim
    · have ha' := hAext ha
      have hb' := hAext hb
      have hbool : a.val.1.1 = b.val.1.1 := by
        cases h₁ : p.1.1 <;> cases h₂ : a.val.1.1 <;> cases h₃ : b.val.1.1 <;>
          simp_all [Across]
      exact Subtype.ext (Prod.ext (Prod.ext hbool (hl (ha'.2.1.symm.trans hb'.2.1)))
        (ha'.2.2.trans hb'.2.2.symm))
  have fsurj : Function.Surjective F := by
    intro w
    by_cases hw : w.val = v
    · have hAdj : G.Adj p.2.val v := by
        simpa only [← hw] using (show G.Adj p.2.val w.val from w.property)
      obtain ⟨j,hj⟩ := (hp p.2).mp hAdj
      let q : Block × Old v := ((!p.1.1,j),label p.1.2)
      have hc : Across label p q := by
        refine ⟨?_,hj,rfl⟩
        change p.1.1 ≠ !p.1.1
        cases p.1.1 <;> decide
      let q' : H.neighborSet p := ⟨q,Or.inr hc⟩
      refine ⟨q',Subtype.ext ((hfext ?_).trans hw.symm)⟩
      exact fun he => hc.1 (congrArg Prod.fst he)
    · let q : H.neighborSet p := ⟨(p.1,⟨w.val,hw⟩),Or.inl ⟨rfl,w.property⟩⟩
      exact ⟨q,Subtype.ext (hfint rfl)⟩
  have hc := Fintype.card_congr (Equiv.ofBijective F ⟨finj,fsurj⟩)
  rw [card_neighborSet_eq_degree,card_neighborSet_eq_degree] at hc
  exact hc.trans (hg p.2.val)


private abbrev Kept {V : Type} {v : V} (S : Finset (Block × Old v)) :=
  {p : Block × Old v // p ∉ S}

private def deletedLocal {V : Type} [DecidableEq V] {v : V}
    (S : Finset (Block × Old v)) (b : Block) : Finset V :=
  (S.filter fun p => p.1 = b).image fun p => p.2.val

private theorem deletedLocal_iff {V : Type} [DecidableEq V] {v : V}
    (S : Finset (Block × Old v)) (b : Block) (x : Old v) :
    x.val ∈ deletedLocal S b ↔ (b,x) ∈ S := by
  unfold deletedLocal
  rw [mem_image]
  constructor
  · rintro ⟨⟨c,y⟩,h1,h2⟩
    obtain ⟨h1,hc⟩ := mem_filter.mp h1
    change c = b at hc
    have hy : y = x := Subtype.ext h2
    subst c
    subst y
    exact h1
  · intro h
    exact ⟨(b,x),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

private theorem within_block {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsKConnected G 3) {v : V} (label : Fin 3 → Old v)
    (S : Finset (Block × Old v)) (b : Block) (hS : (S.filter fun p => p.1 = b).card ≤ 1)
    (x y : Old v) (hx : (b,x) ∉ S) (hy : (b,y) ∉ S) :
    ((copies G label).induce ((S : Set (Block × Old v))ᶜ)).Reachable
      ⟨(b,x),hx⟩ ⟨(b,y),hy⟩ := by
  let T := insert v (deletedLocal S b)
  have hT : T.card < 3 := by
    have ht₁ := card_insert_le v (deletedLocal S b)
    have ht₂ : (deletedLocal S b).card ≤ (S.filter fun p => p.1 = b).card :=
      card_image_le
    change (insert v (deletedLocal S b)).card < 3
    omega
  let P := (T : Set V)ᶜ
  have hin (w : V) (h : w ∈ P) : w ≠ v := by
    intro hh
    subst w
    exact h (mem_insert_self _ _)
  have hgood (w : V) (h : w ∈ P) : (b,(⟨w,hin w h⟩ : Old v)) ∉ S := by
    intro hh
    exact h (mem_insert_of_mem ((deletedLocal_iff S b _).mpr hh))
  have hx' : x.val ∈ P := by
    change x.val ∉ T
    simp only [T,mem_insert,not_or]
    exact ⟨x.property,fun h => hx ((deletedLocal_iff S b x).mp h)⟩
  have hy' : y.val ∈ P := by
    change y.val ∉ T
    simp only [T,mem_insert,not_or]
    exact ⟨y.property,fun h => hy ((deletedLocal_iff S b y).mp h)⟩
  exact localReach G label S b P hin hgood ((hG.2 T hT).preconnected ⟨x.val,hx'⟩ ⟨y.val,hy'⟩)

private abbrev Stub := Block × Fin 3

private def safe (r s : Option Stub) (x y : Block) : Prop :=
  x.1 ≠ y.1 ∧
  r ≠ some (x,y.2) ∧ s ≠ some (x,y.2) ∧
  r ≠ some (y,x.2) ∧ s ≠ some (y,x.2)

private instance (r s : Option Stub) (x y : Block) : Decidable (safe r s x y) := by
  unfold safe
  infer_instance

private theorem find_free_label :
    ∀ r s : Option (Fin 3), ∃ i : Fin 3, r ≠ some i ∧ s ≠ some i := by decide

private theorem same_side_alive (r s : Option Stub) (x y : Block) (hxy : x.1 = y.1) :
    ∃ z : Block, safe r s x z ∧ safe r s z y := by
  let bad (t : Stub) : Fin 3 := if t.1.1 = x.1 then t.2 else t.1.2
  obtain ⟨i,hr,hs⟩ := find_free_label (r.map bad) (s.map bad)
  let z : Block := (!x.1,i)
  have hne : z.1 ≠ x.1 := by
    change (!x.1) ≠ x.1
    cases x.1 <;> decide
  have badX : bad (x,z.2) = i := by simp [bad,z]
  have badY : bad (y,z.2) = i := by simp [bad,z,← hxy]
  have badZX : bad (z,x.2) = i := by simp [bad,z,hne]
  have badZY : bad (z,y.2) = i := by simp [bad,z,hne]
  have nev (t : Stub) (hh : bad t = i) :
      r ≠ some t ∧ s ≠ some t := by
    constructor
    · intro h
      exact hr (by simp [h,hh])
    · intro h
      exact hs (by simp [h,hh])
  exact ⟨z,⟨hne.symm,(nev _ badX).1,(nev _ badX).2,(nev _ badZX).1,(nev _ badZX).2⟩,
    ⟨(hxy ▸ hne),(nev _ badZY).1,(nev _ badZY).2,(nev _ badY).1,(nev _ badY).2⟩⟩

private theorem some_alive (r s : Option Stub) (x : Block) : ∃ z : Block, safe r s x z := by
  obtain ⟨z,h,_⟩ := same_side_alive r s x x rfl
  exact ⟨z,h⟩

private theorem code_deleted_stubs {V : Type} [DecidableEq V] {v : V}
    (label : Fin 3 → Old v) (hl : Function.Injective label)
    (S : Finset (Block × Old v)) (hS : S.card < 3) :
    ∃ r s : Option Stub, ∀ b i, (b,label i) ∈ S → r = some (b,i) ∨ s = some (b,i) := by
  classical
  let code (x : Block × Old v) : Option Stub :=
    if he : ∃ i, x.2 = label i then some (x.1,Classical.choose he) else none
  have hc (b : Block) (i : Fin 3) : code (b,label i) = some (b,i) := by
    let he : ∃ j, (b,label i).2 = label j := ⟨i,rfl⟩
    have hi : Classical.choose he = i := hl (Classical.choose_spec he).symm
    simp [code,he,hi]
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h | h | h
  · have hs := card_eq_zero.mp h
    exact ⟨none,none,fun b i h' => (by simpa [hs] using h' : False).elim⟩
  · obtain ⟨p,rfl⟩ := card_eq_one.mp h
    refine ⟨code p,none,fun b i h' => Or.inl ?_⟩
    have he := mem_singleton.mp h'
    rw [← he,hc]
  · obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp h
    refine ⟨code p,code q,fun b i h' => ?_⟩
    rcases mem_insert.mp h' with he | he
    · exact Or.inl (by rw [← he,hc])
    · have hq := mem_singleton.mp he
      exact Or.inr (by rw [← hq,hc])

private abbrev survivingGraph {V : Type} (G : SimpleGraph V) {v : V}
    (label : Fin 3 → Old v) (S : Finset (Block × Old v)) :
    SimpleGraph (Kept S) :=
  (copies G label).induce ((S : Set (Block × Old v))ᶜ)

private theorem across_reach {V : Type} (G : SimpleGraph V) {v : V}
    (label : Fin 3 → Old v) (S : Finset (Block × Old v))
    {b c : Block} (hn : b.1 ≠ c.1)
    (hb : (b,label c.2) ∉ S) (hc : (c,label b.2) ∉ S) :
    (survivingGraph G label S).Reachable ⟨(b,label c.2),hb⟩ ⟨(c,label b.2),hc⟩ :=
  SimpleGraph.Adj.reachable (Or.inr ⟨hn,rfl,rfl⟩)

private theorem reach_in_normal_blocks {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsKConnected G 3) {v : V} (label : Fin 3 → Old v)
    (S : Finset (Block × Old v)) {b c : Block}
    (hb : (S.filter fun p => p.1 = b).card ≤ 1) (hc : (S.filter fun p => p.1 = c).card ≤ 1)
    (hn : b.1 ≠ c.1) (hbc : (b,label c.2) ∉ S) (hcb : (c,label b.2) ∉ S)
    (x y : Old v) (hx : (b,x) ∉ S) (hy : (c,y) ∉ S) :
    (survivingGraph G label S).Reachable ⟨(b,x),hx⟩ ⟨(c,y),hy⟩ :=
  (within_block G hG label S b hb x _ hx hbc).trans
    ((across_reach G label S hn hbc hcb).trans
      (within_block G hG label S c hc _ y hcb hy))

private theorem preconnected_if_small_per_block {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsKConnected G 3) {v : V} (label : Fin 3 → Old v)
    (hl : Function.Injective label) (S : Finset (Block × Old v)) (hS : S.card < 3)
    (each : ∀ b : Block, (S.filter fun p => p.1 = b).card ≤ 1) :
    (survivingGraph G label S).Preconnected := by
  obtain ⟨r,s,hs⟩ := code_deleted_stubs label hl S hS
  have alive {b c : Block} (h : safe r s b c) :
      (b,label c.2) ∉ S ∧ (c,label b.2) ∉ S := by
    exact ⟨fun hh => (hs b c.2 hh).elim h.2.1 h.2.2.1,
      fun hh => (hs c b.2 hh).elim h.2.2.2.1 h.2.2.2.2⟩
  have connect {b c : Block} {x y : Old v} (hx : (b,x) ∉ S) (hy : (c,y) ∉ S)
      (h : safe r s b c) : (survivingGraph G label S).Reachable ⟨(b,x),hx⟩ ⟨(c,y),hy⟩ :=
    reach_in_normal_blocks G hG label S (each b) (each c) h.1 (alive h).1 (alive h).2 x y hx hy
  have same {b c : Block} {x y : Old v} (hx : (b,x) ∉ S) (hy : (c,y) ∉ S)
      (h : b.1 = c.1) : (survivingGraph G label S).Reachable ⟨(b,x),hx⟩ ⟨(c,y),hy⟩ := by
    obtain ⟨z,h₁,h₂⟩ := same_side_alive r s b c h
    exact (connect hx (alive h₁).2 h₁).trans (connect (alive h₁).2 hy h₂)
  rintro ⟨⟨b,x⟩,hx⟩ ⟨⟨c,y⟩,hy⟩
  by_cases h : b.1 = c.1
  · exact same hx hy h
  · obtain ⟨z,hz⟩ := some_alive r s b
    have hsame : z.1 = c.1 := by
      exact (Bool.eq_not_iff.mpr hz.1.symm).trans (Bool.eq_not_iff.mpr (Ne.symm h)).symm
    exact (connect hx (alive hz).2 hz).trans (same (alive hz).2 hy hsame)


/-- Reach a neighbor of the terminal without having entered that terminal. -/
private theorem reach_before_root {V : Type} (G : SimpleGraph V)
    {x r : V} (hx : x ≠ r) (h : G.Reachable x r) :
    ∃ y : {w : V // w ≠ r}, G.Adj y.val r ∧
      (G.induce {w : V | w ≠ r}).Reachable ⟨x,hx⟩ y := by
  let S := {w : V | w ≠ r}
  let H := G.induce S
  let Q := ∃ y : S, G.Adj y.val r ∧ H.Reachable ⟨x,hx⟩ y
  have reach (z : V) (h' : Relation.ReflTransGen G.Adj x z) :
      Q ∨ ∃ hz : z ≠ r, H.Reachable ⟨x,hx⟩ ⟨z,hz⟩ := by
    induction h' with
    | refl => exact Or.inr ⟨hx,.rfl⟩
    | @tail a b _ hab ih =>
      rcases ih with hQ | ⟨ha,hwalk⟩
      · exact Or.inl hQ
      · by_cases hb : b = r
        · exact Or.inl ⟨⟨a,ha⟩,by simpa [hb] using hab,hwalk⟩
        · exact Or.inr ⟨hb,hwalk.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨a,ha⟩ ⟨b,hb⟩ from hab))⟩
  rcases reach r ((G.reachable_iff_reflTransGen _ _).mp h) with hQ | ⟨hr,_⟩
  · exact hQ
  · exact (hr rfl).elim

set_option maxHeartbeats 1200000 in
private theorem path_to_live_port {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsKConnected G 3) {v : V}
    (label : Fin 3 → Old v) (hp : ∀ x : Old v, G.Adj x.val v ↔ ∃ i, x = label i)
    (S : Finset (Block × Old v)) (hS : S.card < 3) (b : Block)
    (x : Old v) (hx : (b,x) ∉ S) :
    ∃ i, ∃ hi : (b,label i) ∉ S,
      (survivingGraph G label S).Reachable ⟨(b,x),hx⟩ ⟨(b,label i),hi⟩ := by
  let T := deletedLocal S b
  let P := (T : Set V)ᶜ
  have hT : T.card < 3 := by
    change ((S.filter (fun p => p.1 = b)).image (fun p => p.2.val)).card < 3
    exact (card_image_le.trans (card_filter_le _ _)).trans_lt hS
  have hv : v ∈ P := by
    change v ∉ deletedLocal S b
    intro h
    obtain ⟨p,_,hv'⟩ := mem_image.mp h
    exact p.2.property hv'
  have hx' : x.val ∈ P := fun h => hx ((deletedLocal_iff S b x).mp h)
  let r : P := ⟨v,hv⟩
  let x' : P := ⟨x.val,hx'⟩
  have hn : x' ≠ r := fun h => x.property (congrArg Subtype.val h)
  obtain ⟨w,hwr,hw⟩ := reach_before_root (G.induce P) hn ((hG.2 T hT).preconnected x' r)
  let a : Old v := ⟨w.val.val,fun h => w.property (Subtype.ext h)⟩
  obtain ⟨i,hi⟩ := (hp a).mp hwr
  have ha : (b,a) ∉ S := fun h => w.val.property ((deletedLocal_iff S b a).mpr h)
  let f : ((G.induce P).induce {q : P | q ≠ r}) →g survivingGraph G label S :=
    { toFun := fun q =>
        let y : Old v := ⟨q.val.val,fun h => q.property (Subtype.ext h)⟩
        ⟨(b,y),fun h => q.val.property ((deletedLocal_iff S b y).mpr h)⟩
      map_rel' := fun h => Or.inl ⟨rfl,h⟩ }
  have hpath : (survivingGraph G label S).Reachable ⟨(b,x),hx⟩ ⟨(b,a),ha⟩ := hw.map f
  have hlabel : (b,label i) ∉ S := hi ▸ ha
  have hq : (⟨(b,a),ha⟩ : Kept S) = ⟨(b,label i),hlabel⟩ := Subtype.ext (Prod.ext rfl hi)
  exact ⟨i,hlabel,hq ▸ hpath⟩

private theorem all_deleted_in_damaged {V : Type} [DecidableEq V] {v : V}
    (S : Finset (Block × Old v)) (hS : S.card < 3) (b : Block)
    (hb : ¬ (S.filter fun p => p.1 = b).card ≤ 1) :
    ∀ x ∈ S, (x : Block × Old v).1 = b := by
  have hall : S.filter (fun p => p.1 = b) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  intro x hx
  rw [← hall] at hx
  exact (mem_filter.mp hx).2

private theorem preconnected_if_damaged_block {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsKConnected G 3) {v : V}
    (label : Fin 3 → Old v) (hp : ∀ x : Old v, G.Adj x.val v ↔ ∃ i, x = label i)
    (S : Finset (Block × Old v)) (hS : S.card < 3) (a : Block)
    (ha : ¬ (S.filter fun p => p.1 = a).card ≤ 1) :
    (survivingGraph G label S).Preconnected := by
  let H := survivingGraph G label S
  have hall := all_deleted_in_damaged S hS a ha
  have intact {b : Block} (hb : b ≠ a) (x : Old v) : (b,x) ∉ S := fun h => hb (hall _ h)
  have cap {b : Block} (hb : b ≠ a) : (S.filter fun p => p.1 = b).card ≤ 1 := by
    have h0 : S.filter (fun p => p.1 = b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp'
      obtain ⟨hmem,heq⟩ := mem_filter.mp hp'
      exact hb (heq.symm.trans (hall _ hmem))
    simp [h0]
  have hop {p q : Kept S} (hp : p.val.1 ≠ a) (hq : q.val.1 ≠ a)
      (h : p.val.1.1 ≠ q.val.1.1) : H.Reachable p q :=
    reach_in_normal_blocks G hG label S (cap hp) (cap hq) h
      (intact hp _) (intact hq _) p.val.2 q.val.2 p.property q.property
  have outer (p q : Kept S) (hp : p.val.1 ≠ a) (hq : q.val.1 ≠ a) : H.Reachable p q := by
    by_cases h : p.val.1.1 = q.val.1.1
    · let i : Fin 3 := if a.2 = 0 then 1 else 0
      let b : Block := (!p.val.1.1,i)
      have hb : b ≠ a := fun he => by
        have hi : i = a.2 := congrArg Prod.snd he
        by_cases h0 : a.2 = 0
        · simp [i,h0] at hi
        · simp [i,h0,Ne.symm h0] at hi
      let z : Kept S := ⟨(b,label 0),intact hb _⟩
      have hne : b.1 ≠ p.val.1.1 := by
        change (!p.val.1.1) ≠ p.val.1.1
        cases p.val.1.1 <;> decide
      have hz₁ : z.val.1.1 ≠ p.val.1.1 := hne
      have hz₂ : z.val.1.1 ≠ q.val.1.1 := h ▸ hz₁
      exact (hop (q := z) hp hb hz₁.symm).trans (hop (p := z) hb hq hz₂)
    · exact hop hp hq h
  have exit (p : Kept S) : ∃ q : Kept S, q.val.1 ≠ a ∧ H.Reachable p q := by
    by_cases hp' : p.val.1 = a
    · rcases p with ⟨⟨b,x⟩,hx⟩
      change b = a at hp'
      subst b
      obtain ⟨i,hi,hpath⟩ := path_to_live_port G hG label hp S hS a x hx
      let c : Block := (!a.1,i)
      have hne : a.1 ≠ c.1 := by
        change a.1 ≠ !a.1
        cases a.1 <;> decide
      have hc : c ≠ a := fun h => hne (congrArg Prod.fst h).symm
      exact ⟨⟨(c,label a.2),intact hc _⟩,hc,
        hpath.trans (across_reach G label S hne hi (intact hc _))⟩
    · exact ⟨p,hp',.rfl⟩
  intro p q
  obtain ⟨p',hp,hr⟩ := exit p
  obtain ⟨q',hq,hs⟩ := exit q
  exact (hr.trans (outer p' q' hp hq)).trans hs.symm


private theorem old_card {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card (Old v) = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl (fun x => x = v),Fintype.card_subtype_eq]

private theorem copies_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsKConnected G 3) {v : V} (label : Fin 3 → Old v)
    (hl : Function.Injective label) (hp : ∀ x : Old v, G.Adj x.val v ↔ ∃ i, x = label i) :
    IsKConnected (copies G label) 3 := by
  have hsize := hG.1
  refine ⟨?_,?_⟩
  · change 3 < Fintype.card (Block × Old v)
    rw [Fintype.card_prod,old_card]
    norm_num [Block,Fintype.card_prod]
    omega
  · intro S hS
    have hcard : 3 < Fintype.card (Block × Old v) := by
      rw [Fintype.card_prod,old_card]
      norm_num [Block,Fintype.card_prod]
      omega
    have hn : Nonempty (Kept S) := by
      have H : S ≠ univ := by
        intro he
        rw [he,card_univ] at hS
        omega
      have hmiss : ∃ p : Block × Old v, p ∉ S := by
        by_contra! hm
        exact H (eq_univ_of_forall hm)
      obtain ⟨p,hp'⟩ := hmiss
      exact ⟨⟨p,hp'⟩⟩
    refine @SimpleGraph.Connected.mk _ (survivingGraph G label S) ?_ hn
    by_cases h : ∀ b : Block, (S.filter fun p => p.1 = b).card ≤ 1
    · exact preconnected_if_small_per_block G hG label hl S hS h
    · push Not at h
      obtain ⟨b,hb⟩ := h
      exact preconnected_if_damaged_block G hG label hp S hS b (by omega)

/-- Reed's bound for all cubic 3-connected graphs follows from its restriction
to orders divisible by six. -/
private theorem reduce_to_multiple_of_six
    (core : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → IsKConnected G 3 →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3 := by
  intro V _ _ G _ hg hconn
  classical
  have hs := hconn.1
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨label,hl,hp⟩ := port_label G hg v
  let W := Block × Old v
  let H := copies G label
  have hcard : Fintype.card W = 6 * (Fintype.card V - 1) := by
    change Fintype.card (Block × Old v) = _
    rw [Fintype.card_prod,old_card]
    norm_num [Block,Fintype.card_prod]
  obtain ⟨D,hD,hd⟩ := core W H (copies_cubic G hg label hl hp)
    (copies_connected G hconn label hl hp) ⟨_,hcard⟩
  have hp' : D.card ≤ 2 * (Fintype.card V - 1) := by omega
  have hB : Fintype.card Block = 6 := by decide
  obtain ⟨b,hb⟩ : ∃ b : Block, (D.filter fun p => p.1 = b).card ≤ (Fintype.card V - 1) / 3 := by
    have hsum := card_eq_sum_card_fiberwise (f := fun p : Block × Old v => p.1)
      (s := D) (t := univ) (fun _ _ => mem_univ _)
    by_contra! hbad
    have hlow : ∑ b : Block, ((Fintype.card V - 1) / 3 + 1) ≤
        ∑ b : Block, (D.filter fun p => p.1 = b).card :=
      sum_le_sum (fun b _ => by have := hbad b; omega)
    rw [← hsum] at hlow
    simp only [sum_const,card_univ,nsmul_eq_mul,hB] at hlow
    omega
  obtain ⟨T,hT,ht⟩ := dominates_original G label
    (fun i => (hp _).mpr ⟨i,rfl⟩) D hD b
  have hb' : T.card ≤ (Fintype.card V - 1) / 3 + 1 := ht.trans (Nat.add_le_add_right hb 1)
  exact ⟨T,hT,by omega⟩


/-- The bipartite case of the one-third bound at orders divisible by six.
This is a restriction of Kostochka's conjecture. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → G.Colorable 2 →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- The nonbipartite case of the one-third bound at orders divisible by six. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → ¬ G.Colorable 2 →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main : H1 → H2 → type_of% @OMA.S_opg_domination_in_cubic_graphs.main := by
  intro h₁ h₂
  apply reduce_to_multiple_of_six
  intro V _ _ G _ hreg hcon hord
  classical
  by_cases h : G.Colorable 2
  · exact h₁ V G hreg hcon hord h
  · exact h₂ V G hreg hcon hord h

end OMA.R_opg_domination_in_cubic_graphs_R3
