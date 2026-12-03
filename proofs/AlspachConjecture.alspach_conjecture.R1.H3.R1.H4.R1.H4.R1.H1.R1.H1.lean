import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.IntervalCases

/-! Ancestor lists with at most one Hamilton cycle. -/

/- BHPSwitch_PolygonSwitch -/
section
namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

def route (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ route x xs b

theorem route_split (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem route_reverse (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a := by
  induction xs generalizing a b with
  | nil => simp [route, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, route_split, ih, route, route, add_comm, singleton_add]
    congr 1
    exact Sym2.eq_swap

private theorem zip_route (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])) := by
  cases xs <;> rfl

private theorem coe_zip_route (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Multiset (Sym2 V)) =
      route a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [zip_route]; exact congrArg (s(a,x) ::ₘ ·) (ih x)

theorem realize_polygon (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V), C.length = xs.length + 1 ∧
      (C.edges : Multiset (Sym2 V)) = route u xs u := by
  have ht : (xs ++ [u]).Nodup := by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2, fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj := by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)), ht.isChain⟩
  let p := Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u := p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1 := by
    have h := q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup, List.tail_cons]
    exact ht
  refine ⟨⟨u, q, cyc⟩, hlen, ?_⟩
  change (q.edges : Multiset (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support, hsup, List.tail_cons, coe_zip_route]

theorem read_polygon [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V, (u :: xs).Nodup ∧ 2 ≤ xs.length ∧
      C.length = xs.length + 1 ∧ (C.edges : Multiset (Sym2 V)) = route u xs u ∧
      ∀ x, x ∈ u :: xs ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u hu
  have h := C.isCycle.rotate hu
  change p.IsCycle at h
  let xs := p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have hn := h.nodup_dropLast_support
  rw [eqs, ← List.cons_append, List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1 := by
    have e := p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have h3 := C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs, hn, by omega, hl, ?_, ?_⟩
  · change (C.walk.edges : Multiset (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Multiset (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support, eqs, List.tail_cons, coe_zip_route]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs, or_comm]

theorem switch_two_arcs (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Multiset (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u) := by
  let orient (flag : Bool) (xs : List V) := if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs := by
    cases flag <;> simp [orient]
  have hp := (perm i A).append ((perm j B).cons v)
  obtain ⟨C, hlen, he⟩ := realize_polygon u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C, hlen.trans (congrArg (· + 1) hp.length_eq), ?_⟩
  rw [he, route_split]
  cases i <;> cases j <;> simp [orient, route_reverse]

end OMA.AlspachSwitch
end

/- BHPSwitch_PinList -/
section
namespace OMA.AlspachSwitch

def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchArcs -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (Outside u v x) := inferInstanceAs (Decidable (_ ∧ _))

def incidence (u v x : V) (E : Multiset (Sym2 V)) : ℕ :=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0

theorem incidence_add (u v x : V) (E F : Multiset (Sym2 V)) :
    incidence u v x (E + F) = incidence u v x E + incidence u v x F := by
  by_cases h : Outside u v x <;> simp [incidence, h]
  omega

private theorem incidence_cross {u v a x : V} (hne : u ≠ v)
    (ha : a = u ∨ a = v) (hx : Outside u v x) (t : V) :
    incidence u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [incidence, Outside, count_singleton, hne, Ne.symm hne] <;> grind

private theorem incidence_same {u v a b : V}
    (h : (Outside u v a ∧ Outside u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    incidence u v t {s(a,b)} = 0 := by
  simp [incidence, Outside, count_singleton]
  unfold Outside at h
  grind

private def inner (x : V) : List V → Multiset (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys

omit [DecidableEq V] in
private theorem ends_inner (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys := by
  induction ys generalizing a x with
  | nil => simp [route, inner, Sym2.eq_swap]
  | cons y ys ih =>
    rw [route, ih x y]
    simp [inner, add_comm]

structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a ∧ Outside u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∉ S → f s(a,x) = s(a,x)

private theorem inner_fixed {u v x : V} {S : Set V} {f : Sym2 V → Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys, Outside u v t) :
    (inner x ys).map f = inner x ys := by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner, map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private theorem inner_incidence {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys, Outside u v k) : incidence u v t (inner x ys) = 0 := by
  induction ys generalizing x with
  | nil => simp [inner, incidence]
  | cons y ys ih =>
    rw [inner, ← singleton_add, incidence_add,
      incidence_same (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), zero_add]

def compatible (S : Set V) (ps : List (V × V)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ S ↔ p.2 ∈ S

theorem arc_pairs {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (xs : List V) (outside : ∀ t ∈ xs, Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t, (pins ps).count t = incidence u v t (route a xs b)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ i : Bool, (route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b := by
  cases xs with
  | nil =>
    refine ⟨[], fun t => ?_, fun S f rule _ => ⟨false, ?_⟩⟩
    · simp [route, pins, incidence_same (Or.inr ⟨ha, hb⟩)]
    · simp [route, rule.fixed a b (Or.inr ⟨ha, hb⟩)]
  | cons x ys =>
    let y := (x :: ys).getLast (by simp)
    have hx := outside x (by simp)
    have hy := outside y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [ends_inner, incidence_add, incidence_add, incidence_cross hne ha hx,
        incidence_cross hne hb hy, inner_incidence t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins, y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S := hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.flip a x ha hx sel, rule.flip b y hb hy (hxy.mp sel),
          inner_fixed rule ys outside]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.keep a x ha hx sel, rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          inner_fixed rule ys outside]

def CyclePairs (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop :=
  (∀ t, (pins ps).count t = incidence u v t (C.edges : Multiset (Sym2 V))) ∧
  ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
    ∃ C' : Cycle (completeGraph V), C'.length = C.length ∧
      (C'.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f

private theorem cycle_pairs_rooted {u v a b : V} (hne : u ≠ v)
    (order : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps, CyclePairs u v C ps := by
  have pa : a = u ∨ a = v := by tauto
  have pb : b = u ∨ b = v := by tauto
  have swapA : Equiv.swap u v a = b := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs, nd, sz, len, ed, _⟩ := read_polygon C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp present
    have extA : ∀ t ∈ A, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a b pa pb A extA
    obtain ⟨qs, hq, sq⟩ := arc_pairs hne b a pb pa B extB
    rw [route_split] at ed
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro t
      rw [ed, incidence_add, ← hp, ← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i, hi⟩ := sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, hj⟩ := sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C', hl, he⟩ := switch_two_arcs a b A B nd sz i j
      refine ⟨C', hl.trans len.symm, ?_⟩
      rw [ed, Multiset.map_add, hi, hj, swapA, swapB, he]
  · have ext : ∀ t ∈ xs, Outside u v t := by
      have := (List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a a pa pa xs ext
    refine ⟨ps, fun t => ed ▸ hp t, ?_⟩
    intro S f rule comp
    obtain ⟨i, hi⟩ := sp S f rule comp
    rw [ed, hi, swapA]
    cases i with
    | false => exact ⟨C, rfl, ed⟩
    | true =>
      obtain ⟨C', hl, he⟩ := realize_polygon b xs
        (List.nodup_cons.mpr ⟨present, (List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C', hl.trans len.symm, he⟩

theorem cycle_pairs {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps, CyclePairs u v C ps := by
  by_cases hu : u ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a ∧ Outside u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := fun h => (outside _ _ h).1.2 rfl
    simp [pins, incidence, h₁, h₂]
  · intro S f rule _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Multiset (Sym2 V))]
    apply Multiset.map_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b => exact (rule.fixed _ _ (Or.inl (outside _ _ he))).symm

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchEndpoints -/
section
namespace OMA.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem connected_other_end (con : G.Connected) (bound : ∀ v, G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  classical
  let ends := Finset.univ.filter (fun v => G.degree v = 1)
  have hL := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hL
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := bound v <;> omega)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2 := by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y, hy, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1 := by have := bound y; omega
  have hxmem : x ∈ ends := by simp [ends, hx]
  have he := Finset.card_erase_of_mem hxmem
  have small := Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y, ⟨hy, hy1⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact small z (by simp [ends, hz, hz1]) y (by simp [ends, hy, hy1])

theorem unique_other_end (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  classical
  let C := G.connectedComponentMk x
  let : Fintype C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have hs : G.neighborSet v.val ⊆ C.supp := by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨hne, hy⟩, unique⟩ := connected_other_end C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val, ⟨fun e => hne (Subtype.ext e), C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e), (deg z').trans hz1⟩)

end OMA.AlspachSwitch
end

/- BHPSwitch_PackingSwitch -/
section
namespace OMA.AlspachSwitch

open SimpleGraph

private def incidenceGraph {V D : Type*} (label : D → V) (mate : D → D)
    (inv : Function.Involutive mate) (free : ∀ d, mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => label d = x
    | .inr c, .inr d => mate c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d

theorem select_pairs {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D → V) (mate : D → D) (inv : Function.Involutive mate)
    (free : ∀ d, mate d ≠ d)
    (count : V → ℕ) (hc : ∀ v, count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v, count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, label d ∈ S ↔ label (mate d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  classical
  let G := incidenceGraph label mate inv free
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← hc]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d), Sum.inr (mate d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have hb : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y, ⟨hne, hr, hy⟩, unique⟩ := unique_other_end G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z, fun h => hne (congrArg Sum.inl h), (left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)) := rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q), h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr

private def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V :=
  if d.2 then pairs[d.1].1 else pairs[d.1].2

private theorem pin_fiber {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n := ps.length) (fun x => ∑ y : Bool, if pinAt (p :: ps) (x, y) = v then 1 else 0)]
    simp only [pinAt, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins, h₁, h₂] <;> omega

theorem select_from_list {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x, (pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z, z ≠ w ∧ (pins pairs).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ pairs, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (pins pairs).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let mate (d : Fin pairs.length × Bool) := (d.1, !d.2)
  obtain ⟨z, hne, hz, S, hp, hs⟩ := select_pairs (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (pin_fiber pairs x).symm)
    bound w hw
  refine ⟨z, hne, hz, S, ?_, hs⟩
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact hp (⟨i, hi⟩, true)

open Multiset

variable {V : Type*} [DecidableEq V]

abbrev Family (V : Type*) := Multiset (Cycle (completeGraph V))

def covered (P : Family V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))

theorem family_pairs {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = incidence u v x (covered P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          covered P' = (covered P).map f ∧
          P.Rel (fun C D => D.length = C.length ∧
            (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f) P' := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, incidence, covered], fun _ _ _ _ => ⟨0, by simp, by simp [covered], .zero⟩⟩
  | cons C P ih =>
    obtain ⟨ps, hc, sc⟩ := cycle_pairs hne C
    obtain ⟨qs, hp, sp⟩ := ih
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro x
      simp only [covered, cons_bind, incidence_add, ← hc, show incidence u v x
        (P.bind fun c => (c.edges : Multiset (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C', hC', eC'⟩ := sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P', hP', eP', related⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [covered, cons_bind, Multiset.map_add] at *
        rw [eC', eP'], .cons ⟨hC',eC'⟩ related⟩

noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V := by
  classical
  exact if ∃ x ∈ e, Outside u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

theorem edgeSwap_rule (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S) := by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [edgeSwap, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap, Outside]
  · intro a x ha hx hs
    rw [edgeSwap, if_pos ⟨x, Sym2.mem_mk_right .., hx, hs⟩, Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap, if_neg]
    rintro ⟨t, ht, ht', st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st

theorem edgeSwap_involutive (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S) := by
  classical
  let g := Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x := by
    by_cases e : x = u
    · simp [g, e, Outside]
    by_cases e' : x = v
    · simp [g, e', Outside]
    simp [g, Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V) := ∃ x ∈ e, Outside u v x ∧ x ∈ S
  have he : sel (e.map g) ↔ sel e := by
    constructor
    · rintro ⟨x, hx, ho, hs⟩
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have h := (outside y).mp ho
      exact ⟨y, hy, h, by simpa [g, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x, hx, ho, hs⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩, ho, hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g := if_pos h
    rw [step, edgeSwap, if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e := if_neg h
    rw [step, step]

theorem switch_count {u v : V} (S : Set V) (E : Multiset (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e) := by
  let f := edgeSwap u v S
  have inv := edgeSwap_involutive u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))

theorem equal_swap_image {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x, incidence u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T) := by
  classical
  let rS := edgeSwap_rule u v S
  let rT := edgeSwap_rule u v T
  have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)) := by
    by_cases e : incidence u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h, rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h, rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁ := nodup_iff_count_le_one.mp hE s(u,x)
      have h₂ := nodup_iff_count_le_one.mp hE s(v,x)
      simp [incidence, hx] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx, rT.flip _ _ ha hx, rS.keep _ _ ha hx,
          rT.keep _ _ ha hx, hs, ht, not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [switch_count, switch_count]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩), rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a := a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both), rT.fixed _ _ (Or.inr both)]

theorem packing_switch_tracked [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) ∧
        ∃ S : Set V, P.Rel (fun C D => D.length = C.length ∧
          (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) P' := by
  obtain ⟨ps, hc, hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := select_from_list ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he, related⟩ := hp S _ (edgeSwap_rule u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_, S, related⟩
  · rw [he, nodup_map_iff_of_injective (edgeSwap_involutive u v S).injective]
    exact pack
  · apply equal_swap_image _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

theorem packing_switch [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  obtain ⟨z,hz,hi,Q,nd,lQ,eQ,_⟩ := packing_switch_tracked hne P pack w hw
  exact ⟨z,hz,hi,Q,nd,lQ,eQ⟩

theorem packing_switch_avoiding [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x (covered P) = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  classical
  obtain ⟨ps,hc,hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc,incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  choose mate ne hm sel comp ends using
    (fun x : O => select_from_list ps bound x ((hc x).trans (odd x x.property)))
  have flip (x : O) (z : V) (S : Set V) (c : compatible S ps)
      (h : ∀ t, (pins ps).count t = 1 → (t ∈ S ↔ t = x.val ∨ t = z)) :
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {x.val,z}) := by
    obtain ⟨P',lP,eP,_⟩ := hp S _ (edgeSwap_rule ..) c
    refine ⟨P',lP,eP.trans (equal_swap_image _ pack _ _ ?_)⟩
    intro t ht
    simpa using h t ((hc t).trans ht)
  by_cases h : ∃ x, mate x ∉ F
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,x.property,mate x,hx,ne x,(hc _).symm.trans (hm x),flip x _ _ (comp x) (ends x)⟩
  push Not at h
  have collision : ¬ Function.Injective (fun x : O => (⟨mate x,h x⟩ : F)) := by
    intro inj
    have := Fintype.card_le_of_injective _ inj
    simp at this
    omega
  simp only [Function.Injective,Subtype.ext_iff] at collision
  push Not at collision
  obtain ⟨x,y,same,distinct⟩ := collision
  have outside := Finset.disjoint_left.mp sep y.property
  refine ⟨x,x.property,y,outside,Ne.symm distinct,odd y y.property,?_⟩
  let S := {t : V | ¬ (t ∈ sel x ↔ t ∈ sel y)}
  apply flip x y S
  · intro p hmem
    change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _))
    rw [comp x p hmem,comp y p hmem]
  · intro t ht
    change (¬ (_ ↔ _)) ↔ _
    rw [ends x _ ht,ends y _ ht]
    have mx := ne x
    have my := ne y
    grind

end OMA.AlspachSwitch
end

/- BHPSwitch_LeaveSwitch -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev allEdges (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

theorem full_count (a b : V) :
    (allEdges V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [allEdges, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

theorem full_swap (u v : V) (S : Set V) : (allEdges V).map (edgeSwap u v S) = allEdges V := by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [switch_count]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk, full_count]
    · rfl

theorem switch_leave {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered P' + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have pack : (covered P).Nodup :=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h := nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (allEdges V).count e ≤ 1 at h
      rw [← full, count_add] at h
      omega
  have diff (x : V) : incidence u v x E = 1 ↔ incidence u v x (covered P) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence, hx, full_count, Ne.symm hx.1, Ne.symm hx.2]
      omega
    · simp [incidence, hx]
  obtain ⟨z, hz, h1, P', _, hl, hp⟩ := packing_switch hne P pack w ((diff w).mp hw)
  exact ⟨z, hz, (diff z).mpr h1, P', hl, by rw [hp, ← Multiset.map_add, full, full_swap]⟩

end OMA.AlspachSwitch
end

/- SwitchEquivalence -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

def CycleAgreesOn {V : Type*} (U : Set V) (C D : Cycle (completeGraph V)) : Prop :=
  C.length = D.length ∧
  (∀ x ∈ U, x ∈ C.walk.support ↔ x ∈ D.walk.support) ∧
  (∀ x ∈ U, ∀ y ∈ U, s(x,y) ∈ C.edges ↔ s(x,y) ∈ D.edges)

private theorem vertex_preserved {V : Type*} [DecidableEq V] {u v x : V}
    (hx : Outside u v x) (S : Set V) (e : Sym2 V) : x ∈ edgeSwap u v S e ↔ x ∈ e := by
  classical
  rw [edgeSwap]
  split
  · rw [Sym2.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have fix := Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      exact (Equiv.swap u v).injective (h.trans fix.symm) ▸ hy
    · exact fun h => ⟨x,h,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
  · rfl

theorem switched_cycle_agrees {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) :
    CycleAgreesOn {t | Outside u v t} C D := by
  refine ⟨hl.symm,?_,?_⟩
  · intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil D.isCycle.not_nil]
    change (∃ e ∈ (C.edges : Multiset (Sym2 V)), x ∈ e) ↔ ∃ e ∈ (D.edges : Multiset (Sym2 V)), x ∈ e
    rw [he]
    constructor
    · rintro ⟨e,em,xe⟩
      exact ⟨_,mem_map_of_mem _ em,(vertex_preserved hx S e).mpr xe⟩
    · rintro ⟨e,em,xe⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp em
      exact ⟨i,hi,(vertex_preserved hx S i).mp xe⟩
  · intro x hx y hy
    change s(x,y) ∈ (C.edges : Multiset (Sym2 V)) ↔ s(x,y) ∈ (D.edges : Multiset (Sym2 V))
    rw [he]
    have fix := (edgeSwap_rule u v S).fixed x y (.inl ⟨hx,hy⟩)
    constructor
    · intro h
      exact fix ▸ mem_map_of_mem _ h
    · intro h
      obtain ⟨e,he',eq⟩ := mem_map.mp h
      exact (edgeSwap_involutive u v S).injective (eq.trans fix.symm) ▸ he'

def CycleTrace {V : Type*} [DecidableEq V] (u v : V) (C D : SimpleGraph.Cycle (completeGraph V)) :=
  CycleAgreesOn {t | Outside u v t} C D ∧
  ∀ e ∈ D.edges, e ∈ C.edges ∨ e.map (Equiv.swap u v) ∈ C.edges

theorem switched_cycle_trace {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : SimpleGraph.Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) :
    CycleTrace u v C D := by
  classical
  refine ⟨switched_cycle_agrees S C D hl he,?_⟩
  intro e hm
  change e ∈ (D.edges : Multiset (Sym2 V)) at hm
  rw [he] at hm
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hm
  rw [edgeSwap]
  split
  · right
    induction a using Sym2.ind with
    | h x y => simpa using ha
  · exact Or.inl ha

theorem packing_switch_equivalent {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (P : Family V) (pack : (covered P).Nodup) (w : V)
    (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧ ∃ Q : Family V,
      (covered Q).Nodup ∧ covered Q = (covered P).map (edgeSwap u v {w,z}) ∧
      P.Rel (CycleTrace u v) Q := by
  obtain ⟨z,ne,hi,Q,nd,_,eQ,S,rel⟩ := packing_switch_tracked hne P pack w hw
  refine ⟨z,ne,hi,Q,nd,eQ,?_⟩
  exact rel.mono (fun _ _ _ _ step => switched_cycle_trace S _ _ step.1 step.2)

end BHP
end

/- MatchingSwitch -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

private theorem matching_pairs (u v : V) (M : Multiset (Sym2 V)) (mate : V → V)
    (inv : Function.Involutive mate) (free : ∀ a, mate a ≠ a)
    (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V), (∀ t, (pins ps).count t = incidence u v t M) ∧
      ∀ S, compatible S ps →
        M.map (edgeSwap u v S) = M ∨ M.map (edgeSwap u v S) = M.map (Sym2.map (Equiv.swap u v)) := by
  classical
  let ps : List (V × V) := if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u := ⟨fun h => h ▸ inv u, fun h => h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,pins,incidence,edge,symm.mp h,Outside]
      grind
    · have h' := mt symm.mpr h
      by_cases ht : Outside u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,pins,incidence,ht,edge,hu,hv,ht.2]
      · unfold Outside at ht
        have hu := free u
        have hv := free v
        rcases (show t = u ∨ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,pins,incidence,Outside,h',hu,hv]
  · intro S comp
    have agree : mate u ≠ v → (mate u ∈ S ↔ mate v ∈ S) := by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on := mate u ∈ S ∧ mate u ≠ v
    let perm : V ≃ V := if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) (hm : s(a,x) ∈ M) :
        edgeSwap u v S s(a,x) = s(perm a,perm x) := by
      have hc := count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x := by split at hc <;> simp_all
      have h : mate u ≠ v := by rcases ha with rfl|rfl <;> grind [Outside]
      have iffS : x ∈ S ↔ on := by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,agree h]
      have px : perm x = x := by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(edgeSwap_rule u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(edgeSwap_rule u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have mapped : M.map (edgeSwap u v S) = M.map (Sym2.map perm) := by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
        · rw [(edgeSwap_rule ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a := a)] at hm ⊢
          rw [Sym2.eq_swap (a := perm a)]
          exact cross b a (by unfold Outside at hb; tauto) ha hm
        · exact cross a b (by unfold Outside at ha; tauto) hb hm
        · have aa : a = u ∨ a = v := by unfold Outside at ha; tauto
          have bb : b = u ∨ b = v := by unfold Outside at hb; tauto
          rw [(edgeSwap_rule ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b := by
            rintro rfl
            have := count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using mapped)
    · exact Or.inl (by simpa [perm,h] using mapped)

theorem packing_switch_with_matching [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M : Multiset (Sym2 V)) (mate : V → V) (inv : Function.Involutive mate)
    (free : ∀ a, mate a ≠ a) (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (covered P + M).Nodup) (w : V) (hw : incidence u v w (covered P + M) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P + M) = 1 ∧ ∃ Q N,
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}) := by
  obtain ⟨cs,hc,changeC⟩ := family_pairs hne P
  obtain ⟨ms,hm,changeM⟩ := matching_pairs u v M mate inv free edge
  have counts (t) : (pins (cs ++ ms)).count t = incidence u v t (covered P + M) := by
    rw [incidence_add, ← hc, ← hm]
    simp [pins]
  have bound (t) : (pins (cs ++ ms)).count t ≤ 2 := by
    rw [counts,incidence]
    have h₁ := nodup_iff_count_le_one.mp nd s(u,t)
    have h₂ := nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩ := select_from_list _ bound w ((counts w).trans hw)
  obtain ⟨Q,_,eq,rel⟩ := changeC S _ (edgeSwap_rule ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (edgeSwap u v S),
    rel.mono (fun _ _ _ _ h => switched_cycle_trace S _ _ h.1 h.2),
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq, ← Multiset.map_add]
  apply equal_swap_image _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)

end BHP
end

/- MixedLeaveSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

def MatchingOrEmpty (M : Multiset (Sym2 V)) : Prop :=
  M = 0 ∨ ∃ mate : V → V, Function.Involutive mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0

theorem matchingOrEmpty_map {M : Multiset (Sym2 V)} (h : MatchingOrEmpty M) (g : V ≃ V) :
    MatchingOrEmpty (M.map (Sym2.map g)) := by
  rcases h with rfl|⟨m,hi,hf,he⟩
  · exact Or.inl (by simp)
  refine Or.inr ⟨fun x => g (m (g.symm x)),fun x => by simp [hi _],
    fun x h => hf (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := g.surjective a
  obtain ⟨b,rfl⟩ := g.surjective b
  rw [← Sym2.map_mk g a b, count_map_eq_count' _ M (Sym2.map.injective g.injective),he]
  simp

theorem switch_mixed_leave [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M E : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : (covered P + M) + E = allEdges V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      (covered Q + N) + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have nd : (covered P + M).Nodup :=
    nodup_of_le (show covered P + M ≤ allEdges V by rw [← full]; exact Multiset.le_add_right ..)
      (completeGraph V).edgeFinset.nodup
  have diff (x) : incidence u v x E = 1 ↔ incidence u v x (covered P + M) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence,hx,full_count,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [incidence,hx]
  have chooseSwitch : ∃ z, z ≠ w ∧ incidence u v z (covered P + M) = 1 ∧ ∃ Q N,
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}) := by
    rcases matchOK with rfl|⟨m,inv,free,edge⟩
    · simp only [add_zero,Multiset.map_zero,or_self] at nd diff ⊢
      obtain ⟨z,zw,hz,Q,_,eq,rel⟩ := packing_switch_equivalent hne P nd w ((diff w).mp hw)
      exact ⟨z,zw,hz,Q,0,rel,rfl,by simpa using eq⟩
    · exact packing_switch_with_matching hne P M m inv free edge nd w ((diff w).mp hw)
  obtain ⟨z,hz,hi,Q,N,rel,hm,eq⟩ := chooseSwitch
  have lengths {A B : Family V} (h : A.Rel (CycleTrace u v) B) :
      B.map SimpleGraph.Cycle.length = A.map SimpleGraph.Cycle.length := by
    induction h with
    | zero => rfl
    | cons a _ ih => simp only [map_cons,a.1.1,ih]
  exact ⟨z,hz,(diff z).mpr hi,Q,N,lengths rel,rel,hm,
    by rw [eq,← Multiset.map_add,full,full_swap]⟩

end BHP
end

/- BHPSwitch_PairMap -/
section
namespace OMA.AlspachSwitch

open Multiset

def pairSwitch {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V → Sym2 V :=
  Sym2.lift ⟨fun a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Sym2.eq_swap]
      · rw [if_neg h, if_neg (by tauto), Sym2.eq_swap]⟩

theorem map_route {V W : Type*} (f : V → W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b) := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem pairSwitch_embed {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Multiset (Sym2 V)) :
    (E.map (Sym2.map f)).map (pairSwitch (f u) (f v) (f w) (f z)) =
      (E.map (pairSwitch u v w z)).map (Sym2.map f) := by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def, hx, hy, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, pairSwitch, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]

end OMA.AlspachSwitch
end

/- BHPSwitch_EmbeddedSwitch -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem incidence_embed (f : V ↪ W) (u v x : V) (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) (f x) (E.map (Sym2.map f)) = incidence u v x E := by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x := by
    simp [Outside]
  unfold incidence
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))

omit [DecidableEq V] in
theorem no_incidence_off_image (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have hm : x ∈ e.map f := he ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [incidence, count_eq_zero_of_notMem (no u), count_eq_zero_of_notMem (no v)]

theorem pairSwitch_eq {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = pairSwitch u v w z := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      pairSwitch, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind

theorem route_avoids_poles {u v a b : V} (xs : List V) (ha : Outside u v a)
    (hb : Outside u v b) (hx : ∀ t ∈ xs, Outside u v t) :
    (∀ x, incidence u v x (route a xs b) = 0) ∧
      ∀ S : Set V, (route a xs b).map (edgeSwap u v S) = route a xs b := by
  have one (i j : V) (hi : Outside u v i) (hj : Outside u v j) (x : V) :
      incidence u v x {s(i,j)} = 0 := by
    simp [incidence, Outside, count_singleton]
    unfold Outside at hi hj
    grind
  induction xs generalizing a with
  | nil =>
    exact ⟨one _ _ ha hb, fun S => by simp [route, (edgeSwap_rule u v S).fixed a b (Or.inl ⟨ha,hb⟩)]⟩
  | cons c cs ih =>
    have hc := hx c (by simp)
    obtain ⟨h₁, h₂⟩ := ih hc (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    refine ⟨fun x => ?_, fun S => ?_⟩
    · rw [route, ← singleton_add, incidence_add, one _ _ ha hc, h₁, zero_add]
    · rw [route, map_cons, (edgeSwap_rule u v S).fixed _ _ (Or.inl ⟨ha,hc⟩), h₂]

end OMA.AlspachSwitch
end

/- EmbeddedMatchingSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem embedded_mixed_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (M : Multiset (Sym2 W)) (hm : MatchingOrEmpty M)
    (full : (covered P + M) + (E.map (Sym2.map f) + D) = allEdges W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ (P' : Family W) (N : Multiset (Sym2 W)),
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap (f u) (f v)))) ∧
      P.Rel (CycleTrace (f u) (f v)) P' ∧
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      (covered P' + N) + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) = allEdges W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', N, hl, rel, hN, hf⟩ := switch_mixed_leave (fun e => hne (f.injective e)) P M _ hm full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f := by
    by_contra off
    rw [incidence_add, clear, no_incidence_off_image f u v x off E] at hx
    omega
  obtain ⟨z, rfl⟩ := inside
  have hz := (h z).symm.trans hx
  have out (t : V) (ht : incidence u v t E = 1) : Outside (f u) (f v) (f t) := by
    have base : Outside u v t := by
      by_contra bad
      simp [incidence, bad] at ht
    exact ⟨fun e => base.1 (f.injective e), fun e => base.2 (f.injective e)⟩
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', N, hN, rel, hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

end BHP
end

/- RestoreMatching -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

theorem restore_matching {V : Type*} [Fintype V] [DecidableEq V] (g : V ≃ V)
    (M N : Multiset (Sym2 V)) (C : Family V) (hn : N = M ∨ N = M.map (Sym2.map g))
    (full : covered C + N = allEdges V) :
    ∃ D : Family V, covered D + M = allEdges V ∧
      D.map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
  rcases hn with rfl|rfl
  · exact ⟨C,full,rfl⟩
  let f : completeGraph V →g completeGraph V := ⟨g.symm,fun h => g.symm.injective.ne h⟩
  have inj : Function.Injective f := g.symm.injective
  let lift (c : SimpleGraph.Cycle (completeGraph V)) : SimpleGraph.Cycle (completeGraph V) :=
    ⟨f c.base,c.walk.map f,(Walk.isCycle_map_iff_of_injective inj).mpr c.isCycle⟩
  have lengths : (C.map lift).map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk
  have cov (P : Family V) : covered (P.map lift) =
      (covered P).map (Sym2.map g.symm) := by
    induction P using Multiset.induction_on with
    | empty => simp [covered]
    | cons c P ih =>
      rw [map_cons,show covered (lift c ::ₘ _) = _ from cons_bind ..,
        show covered (c ::ₘ P) = _ from cons_bind ..,Multiset.map_add]
      change _ + covered (P.map lift) = _ + (covered P).map _
      rw [← ih]
      exact congrArg (· + covered (P.map lift))
        (congrArg (fun l : List (Sym2 V) => (l : Multiset (Sym2 V))) (Walk.edges_map f c.walk))
  refine ⟨_,?_,lengths⟩
  rw [cov]
  have cancel : (M.map (Sym2.map g)).map (Sym2.map g.symm) = M := by
    rw [Multiset.map_map]
    simp [Sym2.map_map]
  rw [← cancel,← Multiset.map_add,full]
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    have eq : Sym2.map g.symm s(g a,g b) = s(a,b) := by simp
    rw [← eq,count_map_eq_count' _ _ (Sym2.map.injective g.symm.injective),eq,full_count,full_count]
    simp

end BHP
end

/- PentagonFinite -/
section
namespace BHP.FiveGame
open Multiset SimpleGraph OMA.AlspachSwitch

abbrev W := Fin 15
abbrev Pairs := List (W × W)
def ed (p : W × W) : Sym2 W := s(p.1,p.2)
def graph (L : Pairs) : Multiset (Sym2 W) := ↑(L.map ed)

def ord (a b : W) : W × W := if a ≤ b then (a,b) else (b,a)
theorem ed_ord (a b : W) : ed (ord a b) = s(a,b) := by
  rw [ord]; split <;> first | rfl | exact Sym2.eq_swap

def relabel (f : W → W) (p : W × W) := ord (f p.1) (f p.2)
theorem graph_map (f : W → W) (L : Pairs) :
    graph (L.map (relabel f)) = (graph L).map (Sym2.map f) := by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  exact ed_ord (f u) (f v)

def switchPair (a b w z : W) (p : W × W) : W × W :=
  if p.1 = w ∨ p.1 = z ∨ p.2 = w ∨ p.2 = z then
    ord (Equiv.swap a b p.1) (Equiv.swap a b p.2) else p

theorem graph_switch (L : Pairs) (a b w z : W) :
    graph (L.map (switchPair a b w z)) = (graph L).map (pairSwitch a b w z) := by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  change ed (switchPair a b w z (u,v)) = pairSwitch a b w z s(u,v)
  simp only [switchPair,pairSwitch,Sym2.lift_mk]
  split <;> first | exact ed_ord .. | rfl

def countPair (L : Pairs) (a b : W) := L.countP fun p =>
  (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

private theorem countPair_eq (L : Pairs) (a b : W) : countPair L a b = (graph L).count s(a,b) := by
  induction L with
  | nil => simp [countPair,graph]
  | cons p ps ih =>
    simp only [countPair,List.countP_cons] at ih ⊢
    rw [show graph (p::ps) = ed p ::ₘ graph ps from rfl,count_cons,← ih]
    rcases p with ⟨u,v⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ed,Sym2.eq_iff]
    grind

def one (L : Pairs) (a b x : W) :=
  x != a && x != b && countPair L a x + countPair L b x == 1

theorem one_iff (L : Pairs) (a b x : W) :
    one L a b x = true ↔ incidence a b x (graph L) = 1 := by
  simp only [one,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,countPair_eq,incidence,Outside]
  by_cases h : x ≠ a ∧ x ≠ b <;> simp [h]

def pathPairs (a : W) : List W → W → Pairs
  | [],b => [ord a b]
  | x::xs,b => ord a x :: pathPairs x xs b

theorem path_graph (a b : W) (xs : List W) : graph (pathPairs a xs b) = route a xs b := by
  induction xs generalizing a with
  | nil => simp [graph,pathPairs,route,ed_ord]
  | cons x xs ih =>
    change ed (ord a x) ::ₘ graph (pathPairs x xs b) = _
    rw [ed_ord,ih,route]

structure Five where
  root : W
  tail : List W

def good (p : Five) := decide ((p.root :: p.tail).Nodup ∧ p.tail.length = 4)
def draw (ps : List Five) := ps.flatMap fun p => pathPairs p.root p.tail p.root

private theorem realize_words {V : Type*} (f : W ↪ V) (ps : List Five) (ok : ps.all good = true) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = replicate ps.length 5 ∧
      covered Q = (graph (draw ps)).map (Sym2.map f) := by
  induction ps with
  | nil => exact ⟨0,by simp,by simp [covered,draw,graph]⟩
  | cons p ps ih =>
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨nd,size⟩ := of_decide_eq_true valid
    obtain ⟨R,lR,eR⟩ := ih rest
    obtain ⟨C,lC,eC⟩ := realize_polygon (f p.root) (p.tail.map f) ((List.nodup_map_iff f.injective).mpr nd)
      (by simp [size])
    refine ⟨C ::ₘ R,by simp [lC,size,lR],?_⟩
    have add : graph (draw (p::ps)) = graph (pathPairs p.root p.tail p.root) + graph (draw ps) := by
      simp [draw,graph]
    rw [add,Multiset.map_add,path_graph,map_route,← eR,← eC]
    exact cons_bind ..

def Wins (m : ℕ) (E : Multiset (Sym2 W)) := ∀ {n : ℕ} (f : W ↪ Fin n)
    (P : Family (Fin n)) (M : Multiset (Sym2 (Fin n))), MatchingOrEmpty M →
    (covered P + M) + E.map (Sym2.map f) = allEdges (Fin n) →
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length

inductive Plan where
  | finish (words : List Five)
  | switch (a b w : W) (next : W → Plan)

end BHP.FiveGame
end

/- BHPSwitch_LabelEmbedding -/
section
namespace OMA.AlspachSwitch

theorem embed_front {n k : ℕ} (front : List (Fin n)) (nodup : front.Nodup)
    (S : Finset (Fin n)) (sub : front.toFinset ⊆ S) (small : S.card ≤ k) (kn : k ≤ n) :
    ∃ f : Fin k ↪ Fin n, (∀ (i : ℕ) (hi : i < front.length),
      ∃ h : i < k, f ⟨i,h⟩ = front[i]) ∧ ∀ x ∈ S, x ∈ Set.range f := by
  classical
  obtain ⟨U, hSU, _, hk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) small
    (by simpa using kn)
  let rem := U \ front.toFinset
  let names := front ++ rem.toList
  have subU : front.toFinset ⊆ U := sub.trans hSU
  have nr : names.Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup, rem.nodup_toList, ?_⟩
    intro x hx y hy e
    subst y
    exact (Finset.mem_sdiff.mp ((Finset.mem_toList).mp hy)).2 (List.mem_toFinset.mpr hx)
  have len : names.length = k := by
    simp only [names, List.length_append, Finset.length_toList, rem,
      Finset.card_sdiff_of_subset subU, List.toFinset_card_of_nodup nodup, hk]
    have hle := Finset.card_le_card subU
    rw [List.toFinset_card_of_nodup nodup, hk] at hle
    omega
  let f : Fin k ↪ Fin n :=
    ⟨fun i => names.get (i.cast len.symm), fun i j h => Fin.ext (congrArg (fun t : Fin names.length => t.val) (nr.injective_get h))⟩
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    have hi' : i < k := by rw [← len]; exact Nat.lt_of_lt_of_le hi (by simp [names])
    exact ⟨hi', by simp [f,names, List.getElem_append_left hi]⟩
  · intro x hx
    have mem : x ∈ names := by
      by_cases h : x ∈ front
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨hSU hx, by simpa using h⟩))
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem mem
    exact ⟨⟨i, by omega⟩, e⟩

end OMA.AlspachSwitch
end

/- PentagonClosure -/
section
namespace BHP.FiveGame
open SimpleGraph Multiset OMA.AlspachSwitch

def Simple (E : Multiset (Sym2 W)) := E.Nodup ∧ ∀ e ∈ E, ¬e.IsDiag
def rename (E : Multiset (Sym2 W)) (f : W → W) := E.map (Sym2.map f)
def Closed (m : ℕ) (L : Pairs) := ∀ f : W → W, Simple (rename (graph L) f) → Wins m (rename (graph L) f)
def merge (i j x : W) := if x = j then i else x
def decode (code : ℕ) (x : W) : W := ⟨(code / 16 ^ x.val % 16) % 15,Nat.mod_lt _ (by decide)⟩

private theorem rename_twice (E : Multiset (Sym2 W)) (f g : W → W) :
    rename (rename E f) g = rename E (g ∘ f) := by
  simp only [rename,Multiset.map_map,Function.comp_def,Sym2.map_map]

def simpleTest (L : Pairs) := L.all (fun p => p.1 != p.2) && decide L.Nodup

private theorem simpleTest_of (L : Pairs) (h : Simple (graph L)) : simpleTest L = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,decide_eq_true (List.Nodup.of_map ed h.1)⟩
  intro p hp
  apply bne_iff_ne.mpr
  exact h.2 (ed p) (List.mem_map_of_mem hp)

abbrev Cert (m : ℕ) := {L : Pairs // Closed m L}
abbrev Row (m : ℕ) := ℕ → Option (Cert m × ℕ)

def verifyRow {m} (L : Pairs) (k : ℕ) (row : Row m) : Bool :=
  (List.range k).all fun j => (List.range j).all fun i =>
    let Q := L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))
    !simpleTest Q || match row (15*j+i) with
      | none => false
      | some (child,w) => Q.isPerm (child.val.map (relabel (decode w)))

theorem run {m n} (hn : 15 ≤ n) (c : Cert m) (g : W → Fin n) (P : Family (Fin n))
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : (covered P + M) + (graph c.val).map (Sym2.map g) = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length := by
  classical
  let S := Finset.univ.image g
  obtain ⟨f,_,hit⟩ := embed_front [] List.nodup_nil S (by simp)
    (show S.card ≤ 15 by simpa [S] using Finset.card_image_le (s := Finset.univ) (f := g)) hn
  let h := Function.invFun f ∘ g
  have factor : g = f ∘ h := by
    funext x
    exact (Function.invFun_eq (hit (g x) (Finset.mem_image_of_mem _ (Finset.mem_univ x)))).symm
  have rep : (graph c.val).map (Sym2.map g) = (rename (graph c.val) h).map (Sym2.map f) := by
    rw [factor,rename,Multiset.map_map]; simp only [Function.comp_def,Sym2.map_map]
  rw [rep] at full
  have sub : (rename (graph c.val) h).map (Sym2.map f) ≤ allEdges (Fin n) := full ▸ Multiset.le_add_left .. 
  apply c.property h _ f P M hm full
  refine ⟨(nodup_of_le sub (completeGraph (Fin n)).edgeFinset.nodup).of_map _,?_⟩
  intro e he d
  have mem := Multiset.mem_of_le sub (Multiset.mem_map_of_mem (Sym2.map f) he)
  exact (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp mem) d.map

end BHP.FiveGame
end

/- TriangleOutside -/
section
namespace BHP.TriangleOutside
open Multiset SimpleGraph OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

def internal (U : Finset V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun a b => a ∈ U ∧ b ∈ U,fun _ _ => propext and_comm⟩

instance (U : Finset V) (e : Sym2 V) : Decidable (internal U e) :=
  Sym2.rec (fun a b => inferInstanceAs (Decidable (a ∈ U ∧ b ∈ U))) (by intros; apply Subsingleton.elim) e

def edgeCount (U : Finset V) (E : Multiset (Sym2 V)) := (E.filter (internal U)).card

private theorem path_bound (U : Finset V) (b : V) (hb : b ∉ U) (xs : List V) (a : V) :
    edgeCount U (route a xs b) +
      (if a ∉ U ∧ ∃ x ∈ xs, x ∈ U then 1 else 0) ≤ (xs.filter (· ∈ U)).length := by
  classical
  have edge (p q : V) : internal U s(p,q) ↔ p ∈ U ∧ q ∈ U := Iff.rfl
  induction xs generalizing a with
  | nil => simp [edgeCount,route,edge,hb]
  | cons x xs ih =>
    have next := ih x
    by_cases ha : a ∈ U <;> by_cases hx : x ∈ U <;>
      by_cases tail : ∃ t ∈ xs, t ∈ U <;>
      simp [edgeCount,route,edge,ha,hx,tail] at next ⊢ <;> omega

theorem cycle_internal_lt (U : Finset V) (C : SimpleGraph.Cycle (completeGraph V))
    {a b : V} (ha : a ∉ U) (ca : a ∈ C.walk.support) (hb : b ∈ U) (cb : b ∈ C.walk.support) :
    edgeCount U C.edges < U.card := by
  classical
  obtain ⟨xs,nd,_,_,he,hm⟩ := read_polygon C a ca
  have bx : b ∈ xs := (List.mem_cons.mp ((hm b).mpr cb)).resolve_left (fun eq => ha (eq ▸ hb))
  have cnt := path_bound U a ha xs a
  rw [if_pos ⟨ha,b,bx,hb⟩] at cnt
  have hn := ((List.nodup_cons.mp nd).2.filter (fun x => decide (x ∈ U)))
  have lim : (xs.filter (· ∈ U)).toFinset ⊆ U := by simp [Finset.subset_iff]
  have card := Finset.card_le_card lim
  rw [List.toFinset_card_of_nodup hn] at card
  rw [he]
  omega

end BHP.TriangleOutside
end

/- OutsideCounts -/
section
namespace BHP.TriangleOutside

open Multiset SimpleGraph OMA.AlspachSwitch
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edgeCount_full (U : Finset V) : edgeCount U (allEdges V) = U.card.choose 2 := by
  classical
  let f : Sym2 U ↪ Sym2 V := ⟨Sym2.map Subtype.val,Sym2.map.injective Subtype.val_injective⟩
  have eq : (completeGraph V).edgeFinset.filter (internal U) =
      (completeGraph U).edgeFinset.map f := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [Finset.mem_filter,mem_edgeFinset,mem_edgeSet,Finset.mem_map]
      change (a ≠ b ∧ a ∈ U ∧ b ∈ U) ↔ _
      constructor
      · rintro ⟨ne,ha,hb⟩
        exact ⟨s((⟨a,ha⟩ : U),(⟨b,hb⟩ : U)),fun h => ne (congrArg Subtype.val h),rfl⟩
      · rintro ⟨e,he,ef⟩
        induction e using Sym2.ind with
        | h c d =>
          change c ≠ d at he
          change s(c.val,d.val) = s(a,b) at ef
          have ne := fun eq => he (Subtype.ext eq)
          rcases Sym2.eq_iff.mp ef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨ne,c.property,d.property⟩
          · exact ⟨Ne.symm ne,d.property,c.property⟩
  change ((completeGraph V).edgeFinset.filter (internal U)).card = _
  rw [eq, Finset.card_map]
  simpa using card_edgeFinset_top_eq_card_choose_two (V := U)

omit [Fintype V] in
theorem edgeCount_matching (U : Finset V) {M : Multiset (Sym2 V)}
    (ok : MatchingOrEmpty M) : 2 * edgeCount U M ≤ U.card := by
  classical
  rcases ok with rfl|⟨mate,_,free,edge⟩
  · simp [edgeCount]
  let E := (M.filter (internal U)).toFinset
  have mk (e : E) : ∃ a b : V, e.val = s(a,b) := by
    induction e.val using Sym2.ind with
    | h a b => exact ⟨a,b,rfl⟩
  choose a b pair using mk
  have facts (e : E) : a e ∈ U ∧ b e ∈ U ∧ a e ≠ b e ∧ mate (a e) = b e ∧ mate (b e) = a e := by
    have h := e.property
    change e.val ∈ (M.filter (internal U)).toFinset at h
    rw [pair,mem_toFinset,mem_filter] at h
    change _ ∧ (a e ∈ U ∧ b e ∈ U) at h
    have hc := count_pos.mpr h.1
    have hc' := hc
    rw [edge] at hc
    rw [Sym2.eq_swap,edge] at hc'
    split at hc <;> split at hc' <;> grind
  let pick (p : E × Bool) : U := if p.2 then ⟨a p.1,(facts p.1).1⟩ else ⟨b p.1,(facts p.1).2.1⟩
  have inj : Function.Injective pick := by
    rintro ⟨e,i⟩ ⟨d,j⟩ h
    have v := congrArg Subtype.val h
    have he := facts e
    have hd := facts d
    have eq : e = d := by
      apply Subtype.ext
      rw [pair,pair]
      cases i <;> cases j <;> simp [pick] at v <;> simp <;> grind
    subst d
    have ne : a e ≠ b e := (facts e).2.2.1
    cases i <;> cases j
    · rfl
    · exact (ne v.symm).elim
    · exact (ne v).elim
    · rfl
  have bound := Fintype.card_le_of_injective pick inj
  have nd : M.Nodup := nodup_iff_count_le_one.mpr (fun e => by
    induction e using Sym2.ind with
    | h a b => rw [edge]; split <;> decide)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at bound
  dsimp only [E] at bound
  rw [Nat.mul_comm,Multiset.toFinset_card_of_nodup (nd.filter _)] at bound
  exact bound

end BHP.TriangleOutside
end

/- AddThreeSelection -/
section
namespace BHP.TriangleOutside

open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem support_size (C : SimpleGraph.Cycle (completeGraph V)) :
    C.walk.support.toFinset.card = C.length := by
  obtain ⟨L,nd,_,len,_,mem⟩ := read_polygon C C.base C.walk.start_mem_support
  rw [show C.walk.support.toFinset = (C.base :: L).toFinset by ext x; simpa using (mem x).symm,
    List.toFinset_card_of_nodup nd,len,List.length_cons]

omit [Fintype V] in
theorem meets_once (U : Finset V) (A C : SimpleGraph.Cycle (completeGraph V))
    (off : ∀ x ∈ U, x ∉ C.walk.support) (tri : A.length = 3) (hit : 0 < edgeCount U A.edges) :
    ∀ x ∈ A.walk.support, x ∈ C.walk.support →
      ∀ y ∈ A.walk.support, y ∈ C.walk.support → x = y := by
  obtain ⟨L,_,_,l,ed,mem⟩ := read_polygon A A.base A.walk.start_mem_support
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two L (by omega)⟩
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp hit
  obtain ⟨he,ein⟩ := mem_filter.mp he
  change e ∈ (A.edges : Multiset (Sym2 V)) at he
  rw [ed] at he
  simp only [route,mem_cons,mem_singleton] at he
  intro x hx cx y hy cy
  have sx := (mem x).mpr hx
  have sy := (mem y).mpr hy
  have ox : x ∉ U := fun h => off _ h cx
  have oy : y ∉ U := fun h => off _ h cy
  rcases he with rfl|rfl|rfl <;> change _ ∈ U ∧ _ ∈ U at ein <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sx sy <;> grind

omit [Fintype V] in
private theorem extract_hit (U : Finset V) (P : Family V) (hit : 0 < edgeCount U (covered P)) :
    ∃ A R, P = A ::ₘ R ∧ 0 < edgeCount U A.edges := by
  induction P using Multiset.induction_on with
  | empty => simp [covered,edgeCount] at hit
  | cons c P ih =>
    by_cases h : 0 < edgeCount U c.edges
    · exact ⟨c,P,rfl,h⟩
    · have positive : 0 < edgeCount U (covered P) := by
        have eq : edgeCount U (covered (c ::ₘ P)) = edgeCount U c.edges + edgeCount U (covered P) := by
          simp [edgeCount,covered]
        omega
      obtain ⟨a,r,rfl,ha⟩ := ih positive
      exact ⟨a,c ::ₘ r,cons_swap ..,ha⟩

theorem internal_budget (P : Family V) (C H : SimpleGraph.Cycle (completeGraph V))
    (M : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : covered (C ::ₘ H ::ₘ P) + M = allEdges V) (ham : H.length = Fintype.card V)
    (U : Finset V) (nonempty : U.Nonempty) (off : ∀ x ∈ U, x ∉ C.walk.support) :
    U.card.choose 2 ≤ (U.card - 1) + U.card / 2 + edgeCount U (covered P) := by
  classical
  have allH (x : V) : x ∈ H.walk.support := by
    have eq : H.walk.support.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ ((support_size H).trans ham)
    exact List.mem_toFinset.mp (eq ▸ Finset.mem_univ x)
  have o : C.base ∉ U := fun h => off _ h C.walk.start_mem_support
  obtain ⟨b,hb⟩ := nonempty
  have countH := cycle_internal_lt U H o (allH _) hb (allH _)
  have countM := edgeCount_matching U matchOK
  have zeroC : edgeCount U C.edges = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp pos
    obtain ⟨em,inside⟩ := mem_filter.mp he
    induction e using Sym2.ind with
    | h a b => exact off a inside.1 (C.walk.fst_mem_support_of_mem_edges em)
  have add (E F : Multiset (Sym2 V)) : edgeCount U (E+F) = edgeCount U E + edgeCount U F := by
    simp [edgeCount]
  have count := congrArg (edgeCount U) full
  simp only [covered,cons_bind] at count
  change edgeCount U ((↑C.edges + (↑H.edges + covered P)) + M) = _ at count
  rw [add,add,add,zeroC,edgeCount_full] at count
  omega

end BHP.TriangleOutside
end

/- CycleNeighbors -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

private theorem on_route {V : Type*} {x z a b : V} {T : List V} (h : s(x,z) ∈ route a T b) :
    x ∈ a :: T ++ [b] := by
  induction T generalizing a with
  | nil =>
    simp only [route,mem_singleton,Sym2.eq_iff] at h
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  | cons t T ih =>
    rcases mem_cons.mp h with h|h
    · rcases Sym2.eq_iff.mp h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem cycle_two_neighbors {V : Type*} [DecidableEq V] (C : SimpleGraph.Cycle (completeGraph V))
    (a : V) : ∃ x y, ∀ z, s(a,z) ∈ C.edges → z = x ∨ z = y := by
  by_cases h : a ∈ C.walk.support
  · obtain ⟨T,nd,sz,_,ed,_⟩ := read_polygon C a h
    obtain ⟨x,S,rfl⟩ := List.exists_cons_of_ne_nil (show T ≠ [] by rintro rfl; simp at sz)
    obtain ⟨y,R,eq⟩ := List.exists_cons_of_ne_nil (show S.reverse ≠ [] by simp; rintro rfl; simp at sz)
    have es : S = R.reverse ++ [y] := by simpa using congrArg List.reverse eq
    subst S
    refine ⟨x,y,?_⟩
    intro z hz
    change s(a,z) ∈ (C.edges : Multiset (Sym2 V)) at hz
    rw [ed,route,route_split x y a R.reverse [],route] at hz
    simp only [mem_cons,mem_add,mem_singleton,Sym2.eq_iff] at hz
    have no := (List.nodup_cons.mp nd).1
    rcases hz with h|(h|h)
    · grind
    · exact (no (on_route h)).elim
    · grind
  · exact ⟨a,a,fun z hz => (h (C.walk.fst_mem_support_of_mem_edges hz)).elim⟩

end BHP
end

/- TriangleDetach -/
section
namespace BHP.TriangleDetach

open Multiset SimpleGraph OMA.AlspachSwitch

def joinCore (p q : Fin 6) := route p [2,3] p + route 5 [q] 4

end BHP.TriangleDetach
end

/- TriangleEdgeFacts -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]

theorem triangle_word_at (A : SimpleGraph.Cycle (completeGraph V)) (u : V) (hu : u ∈ A.walk.support)
    (lA : A.length = 3) : ∃ a b, [u,a,b].Nodup ∧ (A.edges : Multiset (Sym2 V)) = route u [a,b] u ∧
      ∀ t, t ∈ [u,a,b] ↔ t ∈ A.walk.support := by
  obtain ⟨L,nd,_,l,ed,mem⟩ := read_polygon A u hu
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two L (by omega)⟩
  exact ⟨a,b,nd,ed,mem⟩

theorem matching_misses_one (N : Multiset (Sym2 V)) (h : MatchingOrEmpty N) (u a b : V) (ne : a ≠ b) :
    ∃ t, (t = a ∨ t = b) ∧ s(u,t) ∉ N := by
  rcases h with rfl|⟨m,_,_,edge⟩
  · exact ⟨a,.inl rfl,by simp⟩
  by_cases e : m u = a
  · exact ⟨b,.inr rfl,count_eq_zero.mp (by simp [edge,e,ne])⟩
  · exact ⟨a,.inl rfl,count_eq_zero.mp (by simp [edge,e])⟩

end BHP
end

/- PentagonPatterns -/
section
namespace BHP.PentagonPatterns
open Multiset SimpleGraph OMA.AlspachSwitch FiveGame

def trianglePairs (a b c : W) := pathPairs a [b,c] a
def squarePairs (a b c d : W) := pathPairs a [b,c,d] a
def fivePairs (a b c d e : W) := pathPairs a [b,c,d,e] a

def meetTT := trianglePairs 0 1 2 ++ trianglePairs 0 3 4 ++ squarePairs 5 6 7 8
def meetTQ := trianglePairs 0 1 2 ++ trianglePairs 3 4 5 ++ squarePairs 0 6 7 8
def bridgeTT := trianglePairs 0 1 2 ++ trianglePairs 3 4 5 ++ squarePairs 6 7 8 9 ++ fivePairs 0 3 10 11 12
def bridgeTQ := trianglePairs 0 1 2 ++ trianglePairs 3 4 5 ++ squarePairs 6 7 8 9 ++ fivePairs 0 6 10 11 12

structure Certificates : Prop where
  tt : Closed 2 meetTT
  tq : Closed 2 meetTQ
  ttf : Closed 3 bridgeTT
  tqf : Closed 3 bridgeTQ

private theorem read3 {V : Type*} [DecidableEq V] (A : SimpleGraph.Cycle (completeGraph V)) (u : V)
    (hu : u ∈ A.walk.support) (len : A.length = 3) :
    ∃ a b, (A.edges : Multiset (Sym2 V)) = route u [a,b] u := by
  obtain ⟨a,b,_,ed,_⟩ := triangle_word_at A u hu len
  exact ⟨a,b,ed⟩

private theorem read4 {V : Type*} [DecidableEq V] (A : SimpleGraph.Cycle (completeGraph V)) (u : V)
    (hu : u ∈ A.walk.support) (len : A.length = 4) :
    ∃ a b c, (A.edges : Multiset (Sym2 V)) = route u [a,b,c] u := by
  obtain ⟨L,_,_,l,ed,_⟩ := read_polygon A u hu
  have size : L.length = 3 := by omega
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, L=[a,b,c] := by
    refine ⟨L[0],L[1],L[2],List.ext_getElem (by simpa) ?_⟩
    intro i h _
    have hi : i < 3 := by omega
    interval_cases i <;> rfl
  exact ⟨a,b,c,ed⟩

private theorem read5_edge {V : Type*} [DecidableEq V] (A : SimpleGraph.Cycle (completeGraph V))
    (u v : V) (huv : s(u,v) ∈ A.edges) (len : A.length = 5) :
    ∃ a b c, (A.edges : Multiset (Sym2 V)) = route u [v,a,b,c] u := by
  obtain ⟨L,nd,_,l,ed,_⟩ := read_polygon A u (A.walk.fst_mem_support_of_mem_edges huv)
  have size : L.length = 4 := by omega
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, L=[a,b,c,d] := by
    refine ⟨L[0],L[1],L[2],L[3],List.ext_getElem (by simpa) ?_⟩
    intro i h _
    have hi : i < 4 := by omega
    interval_cases i <;> rfl
  change s(u,v) ∈ (A.edges : Multiset (Sym2 V)) at huv
  rw [ed] at huv
  simp only [route,mem_cons,mem_singleton,Sym2.eq_iff] at huv
  obtain rfl|rfl : v = a ∨ v = d := by simp [List.nodup_cons] at nd; grind
  · exact ⟨b,c,d,ed⟩
  · exact ⟨c,b,a,ed.trans (route_reverse u u [v,c,b,a])⟩

private theorem map_append (A B : Pairs) : graph (A++B) = graph A + graph B := by simp [graph]

theorem mergeTT (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w : Fin n) (aRoot : w ∈ A.walk.support) (bRoot : w ∈ B.walk.support)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + P.map SimpleGraph.Cycle.length := by
  obtain ⟨a,b,eA⟩ := read3 A w aRoot lA
  obtain ⟨c,d,eB⟩ := read3 B w bRoot lB
  obtain ⟨e,f,i,eC⟩ := read4 C C.base C.walk.start_mem_support lC
  let g : W → Fin n := ![w,a,b,c,d,C.base,e,f,i,w,w,w,w,w,w]
  apply FiveGame.run hn (⟨meetTT,cert.tt⟩ : Cert 2) g P M hm
  change (covered P + M) + (graph meetTT).map (Sym2.map g) = _
  simp only [meetTT,trianglePairs,squarePairs,map_append,path_graph,Multiset.map_add,map_route]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC] at full
  change _ + (route w [a,b] w + route w [c,d] w + route C.base [e,f,i] C.base) = _
  convert full using 1
  ac_rfl

theorem mergeTQ (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w : Fin n) (aRoot : w ∈ A.walk.support) (cRoot : w ∈ C.walk.support)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + P.map SimpleGraph.Cycle.length := by
  obtain ⟨a,b,eA⟩ := read3 A w aRoot lA
  obtain ⟨c,d,eB⟩ := read3 B B.base B.walk.start_mem_support lB
  obtain ⟨e,f,i,eC⟩ := read4 C w cRoot lC
  let g : W → Fin n := ![w,a,b,B.base,c,d,e,f,i,w,w,w,w,w,w]
  apply FiveGame.run hn (⟨meetTQ,cert.tq⟩ : Cert 2) g P M hm
  change (covered P + M) + (graph meetTQ).map (Sym2.map g) = _
  simp only [meetTQ,trianglePairs,squarePairs,map_append,path_graph,Multiset.map_add,map_route]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC] at full
  change _ + (route w [a,b] w + route B.base [c,d] B.base + route w [e,f,i] w) = _
  convert full using 1
  ac_rfl

theorem connectTT (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w z : Fin n) (aRoot : w ∈ A.walk.support) (bRoot : z ∈ B.walk.support) (de : s(w,z) ∈ D.edges) (lD : D.length = 5)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 3 5 + P.map SimpleGraph.Cycle.length := by
  obtain ⟨a,b,eA⟩ := read3 A w aRoot lA
  obtain ⟨c,d,eB⟩ := read3 B z bRoot lB
  obtain ⟨e,f,i,eC⟩ := read4 C C.base C.walk.start_mem_support lC
  obtain ⟨j,k,l,eD⟩ := read5_edge D w z de lD
  let g : W → Fin n := ![w,a,b,z,c,d,C.base,e,f,i,j,k,l,w,w]
  apply FiveGame.run hn (⟨bridgeTT,cert.ttf⟩ : Cert 3) g P M hm
  change (covered P + M) + (graph bridgeTT).map (Sym2.map g) = _
  simp only [bridgeTT,trianglePairs,squarePairs,fivePairs,map_append,path_graph,Multiset.map_add,map_route]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC,eD] at full
  change _ + (route w [a,b] w + route z [c,d] z + route C.base [e,f,i] C.base + route w [z,j,k,l] w) = _
  convert full using 1
  ac_rfl

theorem connectTQ (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w z : Fin n) (aRoot : w ∈ A.walk.support) (cRoot : z ∈ C.walk.support) (de : s(w,z) ∈ D.edges) (lD : D.length = 5)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 3 5 + P.map SimpleGraph.Cycle.length := by
  obtain ⟨a,b,eA⟩ := read3 A w aRoot lA
  obtain ⟨c,d,eB⟩ := read3 B B.base B.walk.start_mem_support lB
  obtain ⟨e,f,i,eC⟩ := read4 C z cRoot lC
  obtain ⟨j,k,l,eD⟩ := read5_edge D w z de lD
  let g : W → Fin n := ![w,a,b,B.base,c,d,z,e,f,i,j,k,l,w,w]
  apply FiveGame.run hn (⟨bridgeTQ,cert.tqf⟩ : Cert 3) g P M hm
  change (covered P + M) + (graph bridgeTQ).map (Sym2.map g) = _
  simp only [bridgeTQ,trianglePairs,squarePairs,fivePairs,map_append,path_graph,Multiset.map_add,map_route]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC,eD] at full
  change _ + (route w [a,b] w + route B.base [c,d] B.base + route z [e,f,i] z + route w [z,j,k,l] w) = _
  convert full using 1
  ac_rfl

end BHP.PentagonPatterns
end

/- PentagonBridge -/
section
namespace BHP.PentagonBridge
open Multiset SimpleGraph OMA.AlspachSwitch TriangleOutside

private theorem cycle_internal_le {V : Type*} [DecidableEq V] (U : Finset V)
    (C : SimpleGraph.Cycle (completeGraph V)) : edgeCount U C.edges ≤ U.card := by
  by_cases inside : ∀ a ∈ C.walk.support, a ∈ U
  · have sub : C.walk.support.toFinset ⊆ U := fun _ ha => inside _ (List.mem_toFinset.mp ha)
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((show (C.edges : Multiset (Sym2 V)).card = C.walk.support.toFinset.card from
        C.walk.length_edges.trans (support_size C).symm).le.trans (Finset.card_le_card sub))
  · push Not at inside
    obtain ⟨a,ca,oa⟩ := inside
    by_cases meet : ∃ b ∈ U, b ∈ C.walk.support
    · obtain ⟨b,hb,cb⟩ := meet
      exact (cycle_internal_lt U C oa ca hb cb).le
    · have zero : edgeCount U C.edges = 0 := by
        by_contra! h
        obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < edgeCount U C.edges by omega)
        obtain ⟨em,hit⟩ := mem_filter.mp he
        induction e using Sym2.ind with
        | h x y => exact meet ⟨x,hit.1,C.walk.fst_mem_support_of_mem_edges em⟩
      omega

def crossEdges : Finset (Sym2 (Fin 10)) :=
  Finset.univ.filter (Sym2.lift ⟨fun (i j : Fin 10) =>
    decide ((if i < 3 then 0 else if i < 6 then 1 else 2 : ℕ) ≠
      (if j < 3 then 0 else if j < 6 then 1 else 2 : ℕ)),fun _ _ => by simp [ne_comm]⟩ · = true)

theorem cross_size : crossEdges.card = 33 := by decide

private theorem cross_not_diag (e : Sym2 (Fin 10)) (h : e ∈ crossEdges) : ¬e.IsDiag := by
  have ok : ∀ e ∈ crossEdges, ¬ e.IsDiag := by decide
  exact ok e h

theorem short_cycle_bridges {V : Type*} [Fintype V] [DecidableEq V] (f : Fin 10 ↪ V)
    (P X : Family V) (M : Multiset (Sym2 V)) (hm : MatchingOrEmpty M) (few : X.card ≤ 2)
    (full : covered P + covered X + M = allEdges V) :
    ∃ C ∈ P, ∃ e ∈ crossEdges, e.map f ∈ C.edges := by
  classical
  let emb : Sym2 (Fin 10) ↪ Sym2 V := ⟨Sym2.map f,Sym2.map.injective f.injective⟩
  let E := crossEdges.map emb
  let U := Finset.univ.map f
  have size : U.card = 10 := by simp [U]
  have valid (e : Sym2 V) (he : e ∈ E) : e ∈ allEdges V ∧ internal U e := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he
    induction d using Sym2.ind with
    | h i j =>
      have ne : i ≠ j := by rintro rfl; exact cross_not_diag _ hd (by simp)
      exact ⟨mem_edgeFinset.mpr (f.injective.ne ne),by change f i ∈ U ∧ f j ∈ U; simp [U]⟩
  have bound (R : Multiset (Sym2 V)) : (R.filter (· ∈ E)).card ≤ edgeCount U R := by
    apply Multiset.card_le_card
    exact Multiset.monotone_filter_right _ (fun t ht => (valid t ht).2)
  have ex (Q : Family V) : edgeCount U (covered Q) ≤ Q.card * U.card := by
    induction Q using Multiset.induction_on with
    | empty => simp [edgeCount,covered]
    | cons C Q ih =>
      have add : edgeCount U (covered (C ::ₘ Q)) = edgeCount U C.edges + edgeCount U (covered Q) := by
        simp [edgeCount,covered]
      rw [add,card_cons,Nat.add_mul,Nat.one_mul]
      have := cycle_internal_le U C
      omega
  have right : ((allEdges V).filter (· ∈ E)).card = 33 := by
    have eq : (completeGraph V).edgeFinset.filter (· ∈ E) = E := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨(valid x h).1,h⟩⟩
    change ((completeGraph V).edgeFinset.filter (· ∈ E)).card = _
    rw [eq,Finset.card_map,cross_size]
  have counts := congrArg (fun R : Multiset (Sym2 V) => (R.filter (· ∈ E)).card) full
  simp only [filter_add,card_add,right] at counts
  have xlim := ex X
  rw [size] at xlim
  have mlim := edgeCount_matching U hm
  rw [size] at mlim
  have hit : 0 < ((covered P).filter (· ∈ E)).card := by
    have := bound (covered X)
    have := bound M
    omega
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp hit
  obtain ⟨pack,inE⟩ := mem_filter.mp he
  obtain ⟨C,cm,em⟩ := mem_bind.mp pack
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp inE
  exact ⟨C,cm,d,hd,em⟩

end BHP.PentagonBridge
end

/- PentagonUseBridge -/
section
namespace BHP.PentagonPatterns
open SimpleGraph Multiset OMA.AlspachSwitch

theorem use_bridge (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (la : A.length = 3)
    (lb : B.length = 3) (lc : C.length = 4) (ld : D.length = 3 ∨ D.length = 4 ∨ D.length = 5)
    (w z : Fin n) (wa : w ∈ A.walk.support) (other : z ∈ B.walk.support ∨ z ∈ C.walk.support)
    (de : s(w,z) ∈ D.edges) (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + (D.length ::ₘ P.map SimpleGraph.Cycle.length) := by
  have wd := D.walk.fst_mem_support_of_mem_edges de
  rcases ld with l3|l4|l5
  · obtain ⟨Q,eQ,lQ⟩ := mergeTT cert hn (B ::ₘ P) A D C la l3 lc w wa wd M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
    exact ⟨Q,eQ,by simpa only [map_cons,lb,l3] using lQ⟩
  · obtain ⟨Q,eQ,lQ⟩ := mergeTQ cert hn (C ::ₘ P) A B D la lb l4 w wa wd M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
    exact ⟨Q,eQ,by simpa only [map_cons,lc,l4] using lQ⟩
  · have finish : replicate 3 5 + P.map SimpleGraph.Cycle.length =
        replicate 2 5 + (D.length ::ₘ P.map SimpleGraph.Cycle.length) := by
      rw [l5,show replicate 3 5 = (5 : ℕ) ::ₘ replicate 2 5 from rfl]
      simp only [← singleton_add]
      ac_rfl
    rcases other with zb|zc
    · obtain ⟨Q,eq,len⟩ := connectTT cert hn P A B C D la lb lc w z wa zb de l5 M hm full
      exact ⟨Q,eq,len.trans finish⟩
    · obtain ⟨Q,eq,len⟩ := connectTQ cert hn P A B C D la lb lc w z wa zc de l5 M hm full
      exact ⟨Q,eq,len.trans finish⟩

def Bridges {V : Type*} (A B C D : SimpleGraph.Cycle (completeGraph V)) : Prop :=
  ∃ w z, s(w,z) ∈ D.edges ∧ ((w ∈ A.walk.support ∧ (z ∈ B.walk.support ∨ z ∈ C.walk.support)) ∨
    (w ∈ B.walk.support ∧ z ∈ C.walk.support))

theorem disjoint_bridge {V : Type*} [Fintype V] [DecidableEq V] (P X : Family V)
    (A B C : SimpleGraph.Cycle (completeGraph V)) (la : A.length = 3)
    (lb : B.length = 3) (lc : C.length = 4)
    (ab : ∀ x ∈ A.walk.support, x ∉ B.walk.support) (ac : ∀ x ∈ A.walk.support, x ∉ C.walk.support)
    (bc : ∀ x ∈ B.walk.support, x ∉ C.walk.support) (M : Multiset (Sym2 V))
    (hm : MatchingOrEmpty M) (few : X.card ≤ 2)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + covered X + M = allEdges V) :
    ∃ D ∈ P, Bridges A B C D := by
  classical
  obtain ⟨a,b,na,_,ma⟩ := triangle_word_at A A.base A.walk.start_mem_support la
  obtain ⟨c,d,nb,_,mb⟩ := triangle_word_at B B.base B.walk.start_mem_support lb
  obtain ⟨L,nc,_,l,_,mc⟩ := read_polygon C C.base C.walk.start_mem_support
  obtain ⟨e,h,i,rfl⟩ : ∃ e h i, L=[e,h,i] := by
    have size : L.length = 3 := by omega
    refine ⟨L[0],L[1],L[2],List.ext_getElem (by simpa) ?_⟩
    intro i hi _
    have lt : i < 3 := by omega
    interval_cases i <;> rfl
  let sA := [A.base,a,b]
  let sB := [B.base,c,d]
  let sC := [C.base,e,h,i]
  let order := sA ++ sB ++ sC
  have nodup : order.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨na,nb,?_⟩,nc,?_⟩
    · rintro x ha _ hb rfl
      exact ab x ((ma x).mp ha) ((mb x).mp hb)
    · rintro x hx _ hc rfl
      rcases List.mem_append.mp hx with ha|hb
      · exact ac x ((ma x).mp ha) ((mc x).mp hc)
      · exact bc x ((mb x).mp hb) ((mc x).mp hc)
  let f : Fin 10 ↪ V := ⟨order.get,nodup.injective_get⟩
  have sides (j : Fin 10) : (j.val < 3 → f j ∈ A.walk.support) ∧
      (3 ≤ j.val → j.val < 6 → f j ∈ B.walk.support) ∧ (6 ≤ j.val → f j ∈ C.walk.support) := by
    fin_cases j <;> simp [f,order,sA,sB,sC,← ma,← mb,← mc]
  obtain ⟨D,dm,p,pm,edge⟩ := PentagonBridge.short_cycle_bridges f (A ::ₘ B ::ₘ C ::ₘ P) X M hm few full
  have crosses : Bridges A B C D := by
    induction p using Sym2.ind with
    | h j k =>
      change s(f j,f k) ∈ D.edges at edge
      have ne : (if j < 3 then 0 else if j < 6 then 1 else 2 : ℕ) ≠
          (if k < 3 then 0 else if k < 6 then 1 else 2) := of_decide_eq_true (Finset.mem_filter.mp pm).2
      have swap : s(f k,f j) ∈ D.edges := Sym2.eq_swap ▸ edge
      have fj := sides j
      have fk := sides k
      change (if j.val < 3 then 0 else if j.val < 6 then 1 else 2 : ℕ) ≠
          (if k.val < 3 then 0 else if k.val < 6 then 1 else 2) at ne
      split_ifs at ne <;> first | contradiction | (unfold Bridges; grind)
  obtain ⟨w,z,de,sites⟩ := crosses
  have wd := D.walk.fst_mem_support_of_mem_edges de
  have zd := D.walk.snd_mem_support_of_mem_edges de
  have rest : D ∈ P := by
    simp only [mem_cons] at dm
    rcases dm with rfl|rfl|rfl|done
    · grind
    · grind
    · grind
    · exact done
  exact ⟨D,rest,w,z,de,sites⟩

end BHP.PentagonPatterns
end

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem lengths_lift (f : G →g H) (hf : Function.Injective f) (C : Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf)) = lengths C := by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk

open Classical in
noncomputable def coverage (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

theorem decomposition_iff_coverage [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, coverage C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem coverage_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage, h, Nat.add_comm]

theorem coverage_add (C D : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (C+D) e = coverage C e + coverage D e := by
  classical simp [coverage]

theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f : G →g H) (hf : Function.Injective f) {C : Multiset (Cycle G)}
    (hC : IsCycleDecomposition G C) (e : Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d ∈ G.edgeSet, d.map f = e then 1 else 0) := by
  classical
  rw [coverage, Multiset.filter_map, Multiset.card_map]
  split_ifs with he
  · obtain ⟨d, hd, rfl⟩ := he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges, liftCycle, Walk.edges_map, Sym2.map.injective hf]
  · suffices h : (C.filter ((fun c => e ∈ c.edges) ∘ liftCycle f hf)) = 0 by rw [h]; rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e ∈ (c.walk.map f).edges at hc
    rw [Walk.edges_map, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact he ⟨d, c.walk.edges_subset_edgeSet hd, rfl⟩

open Classical in
noncomputable def indexedFamily {ι : Type*} [Fintype ι] (f : ι → Cycle G) :
    Multiset (Cycle G) := Finset.univ.val.map f

open Classical in
theorem coverage_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) (e : Sym2 V) :
    coverage (indexedFamily f) e = (Finset.univ.filter (fun i => e ∈ (f i).edges)).card := by
  simp [coverage, indexedFamily, Multiset.filter_map, Finset.card]

theorem lengths_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) {k : ℕ}
    (h : ∀ i, (f i).length = k) :
    lengths (indexedFamily f) = Multiset.replicate (Fintype.card ι) k := by
  classical
  simp [lengths, indexedFamily, Multiset.map_map, h]

open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r : V ≃ W)
    (hr : ∀ x y, G.Adj x y ↔ H.Adj (r x) (r y))
    {a : Multiset ℕ} {C : Multiset (Cycle G)} (hc : IsCycleDecomposition G C)
    (hl : lengths C = a) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = a := by
  classical
  let f : G →g H := ⟨r, fun {x y} h => (hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective), ?_, (lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc, if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y), (hr _ _).mpr ?_, ?_⟩
    · simpa using (mem_edgeFinset.mp he : H.Adj x y)
    · change s(r (r.symm x), r (r.symm y)) = _
      simp

end BHP
end

/- Packing -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G H : SimpleGraph V}

theorem transfer_family (C : Multiset (Cycle G))
    (hs : ∀ c ∈ C, ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    ∃ D : Multiset (Cycle H), lengths D = lengths C ∧ ∀ e, coverage D e = coverage C e := by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H :=
    ⟨c.val.base, c.val.walk.transfer H (hs _ c.property), c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges := Walk.edges_transfer .. 
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map pull, ?_, ?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ => hl c).trans (C.attach_map_val' _)
  · intro e
    unfold coverage
    rw [Multiset.filter_map, Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun c _ => by simp [he]))

theorem edge_of_positive_coverage {C : Multiset (Cycle G)} {e : Sym2 V} (hc : 0 < coverage C e) :
    e ∈ G.edgeSet := by
  classical
  obtain ⟨c,hc⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2

open Classical in
theorem realize_packing [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Multiset (Cycle G)) (hc : ∀ e, coverage C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = lengths C := by
  classical
  have hdec : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet := by
    by_contra hn
    have hx : 0 < coverage C e := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩ := transfer_family C hs
  refine ⟨D,(decomposition_iff_coverage _).mpr (fun e he => ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]

end BHP
end

/- MatchingEdgeModel -/
section
namespace BHP
open Multiset SimpleGraph AlspachConjecture OMA.AlspachSwitch

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
theorem perfect_matching_edges (I : (completeGraph V).Subgraph) (hI : I.IsPerfectMatching) :
    MatchingOrEmpty I.spanningCoe.edgeFinset.val := by
  classical
  let m (x : V) := (Subgraph.isPerfectMatching_iff.mp hI x).choose
  have adj (x) : I.Adj x (m x) := (Subgraph.isPerfectMatching_iff.mp hI x).choose_spec.1
  have inv (x) : m (m x) = x := hI.1.eq_of_adj_left (adj _) (adj x).symm
  refine Or.inr ⟨m,inv,fun x => (I.adj_sub (adj x)).symm,?_⟩
  intro a b
  by_cases h : m a = b
  · rw [if_pos h]
    exact nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
      (mem_edgeFinset.mpr (h ▸ adj a))
  · rw [if_neg h,count_eq_zero]
    intro he
    exact h (hI.1.eq_of_adj_left (adj a) (mem_edgeFinset.mp he))

omit [Fintype V] in
theorem count_covered_eq_coverage (C : Family V) (e : Sym2 V) :
    (covered C).count e = coverage C e := by
  classical
  induction C using Multiset.induction_on with
  | empty => simp [covered,coverage]
  | cons c C ih =>
    rw [show covered (c ::ₘ C) = (c.edges : Multiset _) + covered C from cons_bind ..,
      count_add, ih,coverage_cons]
    by_cases h : e ∈ c.edges
    · rw [if_pos h, nodup_iff_count_eq_one.mp (show (c.edges : Multiset (Sym2 V)).Nodup from c.isCycle.isTrail.edges_nodup) _ h]
    · rw [if_neg h, count_eq_zero_of_notMem h]

open Classical in
open Classical in
theorem matching_complement_edges (I : (completeGraph V).Subgraph) :
    (completeGraph V \ I.spanningCoe).edgeFinset.val + I.spanningCoe.edgeFinset.val = allEdges V := by
  classical
  have cnt (s : Finset (Sym2 V)) (e : Sym2 V) : s.val.count e = if e ∈ s then 1 else 0 := by
    by_cases h : e ∈ s
    · exact (nodup_iff_count_eq_one.mp s.nodup _ h).trans (if_pos h).symm
    · rw [if_neg h,count_eq_zero]; exact h
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    rw [count_add,full_count]
    simp only [cnt,mem_edgeFinset,mem_edgeSet]
    change (if a ≠ b ∧ ¬ I.Adj a b then 1 else 0) + (if I.Adj a b then 1 else 0) =
      if a = b then 0 else 1
    have ne : I.Adj a b → a ≠ b := fun h => I.adj_sub h
    split_ifs <;> grind

open Classical in
theorem packing_from_decomposition {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Multiset (Sym2 V)) (model : G.edgeFinset.val + M = allEdges V)
    {D : Multiset (SimpleGraph.Cycle G)} (hd : IsCycleDecomposition G D) :
    ∃ P : Family V, lengths P = lengths D ∧ covered P + M = allEdges V := by
  classical
  obtain ⟨P,lp,cov⟩ := transfer_family (H := completeGraph V) D (fun c _ e he =>
    (SimpleGraph.edgeSet_mono (show G ≤ completeGraph V from le_top)) (c.walk.edges_subset_edgeSet he))
  refine ⟨P,lp,?_⟩
  suffices eq : covered P = G.edgeFinset.val by rw [eq,model]
  apply Multiset.ext.mpr
  intro e
  rw [count_covered_eq_coverage,cov]
  by_cases h : e ∈ G.edgeFinset
  · exact ((decomposition_iff_coverage _).mp hd e h).trans
      (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ h).symm
  · rw [count_eq_zero_of_notMem h]
    by_contra! pos
    exact h (mem_edgeFinset.mpr (edge_of_positive_coverage (by omega : 0 < coverage D e)))

end BHP
end

/- Ancestor -/
section
namespace BHP
open SimpleGraph AlspachConjecture

def edgeBudget (n : ℕ) := if Odd n then n.choose 2 else n.choose 2 - n / 2

open Classical in
def Realizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C ∧ lengths C = a) ∧
  (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C ∧ lengths C = a)

structure IsAncestorList (n : ℕ) (a : Multiset ℕ) : Prop where
  bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n
  total : a.sum = edgeBudget n
  middle : (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4 → ∀ x, n ≤ x + 2 → x < n → a.count x = 0
  five_gap : 1 ≤ a.count 5 → ∀ x, n ≤ x + 4 → x < n → a.count x = 0

def middleSum (n : ℕ) (a : Multiset ℕ) :=
  (a.filter (fun x => 6 ≤ x ∧ x < n)).sum

end BHP
end

/- PackingTransfer -/
section
namespace BHP
open SimpleGraph Multiset AlspachConjecture OMA.AlspachSwitch

theorem realizes_of_packing_transfer {n : ℕ} {L R : Multiset ℕ} (old : Realizes n L)
    (trade : ∀ (P : Family (Fin n)) (M : Multiset (Sym2 (Fin n))), MatchingOrEmpty M →
      covered P + M = allEdges (Fin n) → lengths P = L →
      ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧ lengths Q = R) : Realizes n R := by
  classical
  have solve (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : Multiset (Sym2 (Fin n)))
      (model : G.edgeFinset.val + M = allEdges (Fin n)) (hm : MatchingOrEmpty M)
      (D : Multiset (SimpleGraph.Cycle G)) (hd : IsCycleDecomposition G D) (lD : lengths D = L) :
      ∃ F : Multiset (SimpleGraph.Cycle G), IsCycleDecomposition G F ∧ lengths F = R := by
    obtain ⟨P,hP,full⟩ := packing_from_decomposition M model hd
    obtain ⟨Q,eQ,lQ⟩ := trade P M hm full (hP.trans lD)
    obtain ⟨F,hF,lF⟩ := realize_packing (H := G) Q (by
      intro e
      have cov := add_right_cancel (eQ.trans model.symm)
      rw [← count_covered_eq_coverage,cov]
      by_cases he : e ∈ G.edgeSet
      · rw [if_pos he]
        exact nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ (mem_edgeFinset.mpr he)
      · rw [if_neg he,count_eq_zero]
        exact fun h => he (mem_edgeFinset.mp h))
    exact ⟨F,hF,lF.trans lQ⟩
  constructor
  · intro odd
    obtain ⟨D,hd,len⟩ := old.1 odd
    exact solve _ 0 (by simp [allEdges]) (Or.inl rfl) D hd len
  · intro even I hi
    obtain ⟨D,hd,len⟩ := old.2 even I hi
    let G := completeGraph (Fin n) \ I.spanningCoe
    have same (a b : Fintype G.edgeSet) : (@SimpleGraph.edgeFinset _ G a).val = (@SimpleGraph.edgeFinset _ G b).val :=
      congrArg (fun i => (@SimpleGraph.edgeFinset _ G i).val) (Subsingleton.elim a b)
    apply solve G _ _ (perfect_matching_edges I hi) D hd len
    exact (congrArg (· + _) (same _ _)).trans (matching_complement_edges I)

end BHP
end

/- CycleRemoval -/
section
namespace BHP
open SimpleGraph AlspachConjecture

variable {V : Type*} {G : SimpleGraph V}

theorem extract_cycle {C : Multiset (Cycle G)} {a : Multiset ℕ} {k : ℕ}
    (hl : lengths C = a + {k}) :
    ∃ (c : Cycle G) (D : Multiset (Cycle G)), C = c ::ₘ D ∧ c.length = k ∧ lengths D = a := by
  have hm : k ∈ lengths C := by simp [hl]
  obtain ⟨c,hc,hk⟩ := Multiset.mem_map.mp hm
  obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem hc
  refine ⟨c,D,rfl,hk,add_left_cancel (a := ({k} : Multiset ℕ)) ?_⟩
  simpa only [lengths, Multiset.map_cons, hk, Multiset.singleton_add, add_comm a] using hl

open Classical in
def cyclicVertex (c : Cycle G) {m : ℕ} (hm : c.length = m) : Fin m ↪ V where
  toFun i := c.walk.getVert i
  inj' := by
    intro i j h
    apply Fin.ext
    have hl : c.walk.length = m := hm
    apply c.isCycle.getVert_injOn' _ _ h <;> simp only [Set.mem_ofPred_eq] <;> omega

private theorem cyclic_succ (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m)
    (i : Fin m) :
    cyclicVertex c hm (i + 1) = c.walk.getVert (i.val+1) := by
  change c.walk.getVert ((i + 1 : Fin m).val) = _
  have hl : c.walk.length = m := hm
  have h3 := c.isCycle.three_le_length
  have hone : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
  rw [Fin.val_add, hone]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
  · have hi : i.val+1 = m := by omega
    rw [hi, Nat.mod_self, ← hl, Walk.getVert_zero, Walk.getVert_length]

theorem cyclic_edges (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m) (e : Sym2 V) :
    e ∈ c.edges ↔ ∃ i : Fin m, s(cyclicVertex c hm i, cyclicVertex c hm (i+1)) = e := by
  induction e using Sym2.ind with
  | h u v =>
    change s(u,v) ∈ c.walk.edges ↔ _
    rw [Walk.mk_mem_edges_iff_exists]
    have hl : c.walk.length = m := hm
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨⟨j,hl ▸ hj⟩,by rwa [cyclic_succ]⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,hl ▸ i.isLt,by rwa [cyclic_succ] at hi⟩

end BHP
end

/- PentagonPairTrade -/
section
namespace BHP.PentagonPatterns
open SimpleGraph Multiset AlspachConjecture OMA.AlspachSwitch

theorem merge_pair (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (la : A.length = 3)
    (lb : B.length = 3) (lc : C.length = 4) (few : (P.filter fun D => 5 < D.length).card ≤ 2)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + P.map SimpleGraph.Cycle.length := by
  classical
  by_cases meets : ∃ w, w ∈ A.walk.support ∧ w ∈ B.walk.support
  · obtain ⟨w,wa,wb⟩ := meets
    exact mergeTT cert hn P A B C la lb lc w wa wb M hm full
  by_cases ac : ∃ w, w ∈ A.walk.support ∧ w ∈ C.walk.support
  · obtain ⟨w,wa,wc⟩ := ac
    exact mergeTQ cert hn P A B C la lb lc w wa wc M hm full
  by_cases bc : ∃ w, w ∈ B.walk.support ∧ w ∈ C.walk.support
  · obtain ⟨w,wb,wc⟩ := bc
    exact mergeTQ cert hn P B A C lb la lc w wb wc M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
  let X := P.filter fun D => 5 < D.length
  let S := P.filter fun D => ¬5 < D.length
  have splitP : S + X = P := (add_comm ..).trans (Multiset.filter_add_not _ _)
  obtain ⟨D,dm,w,z,ed,cross⟩ := disjoint_bridge S X A B C la lb lc
    (fun x h h' => meets ⟨x,h,h'⟩) (fun x h h' => ac ⟨x,h,h'⟩) (fun x h h' => bc ⟨x,h,h'⟩)
    M hm few (by
      rw [← splitP] at full
      simp only [covered,cons_bind,add_bind] at full ⊢
      convert full using 1
      ac_rfl)
  have len := (mem_filter.mp dm).2
  have minL := D.isCycle.three_le_length
  change 3 ≤ D.length at minL
  have ld : D.length = 3 ∨ D.length = 4 ∨ D.length = 5 := by omega
  obtain ⟨R,pr⟩ := exists_cons_of_mem (mem_filter.mp dm).1
  rw [pr] at full ⊢
  rw [map_cons]
  rcases cross with ⟨wa,hz⟩|⟨wb,wc⟩
  · exact use_bridge cert hn R A B C D la lb lc ld w z wa hz ed M hm full
  · exact use_bridge cert hn R B A C D lb la lc ld w z wb (.inr wc) ed M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)

theorem pair_trade (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (r : Multiset ℕ)
    (few : (r.filter (5 < ·)).card ≤ 2) :
    Realizes n (3 ::ₘ 3 ::ₘ 4 ::ₘ r) → Realizes n (5 ::ₘ 5 ::ₘ r) := by
  intro old
  apply realizes_of_packing_transfer old
  intro P M hm full list
  have take {j} {r : Multiset ℕ} {P' : Family (Fin n)} (eq : lengths P' = j ::ₘ r) :
      ∃ c S, P' = c ::ₘ S ∧ c.length = j ∧ lengths S = r :=
    extract_cycle (k := j) (a := r) (by rw [eq,add_comm,singleton_add])
  obtain ⟨A,S,rfl,la,rest⟩ := take list
  obtain ⟨B,S,rfl,lb,rest⟩ := take rest
  obtain ⟨C,S,rfl,lc,rest⟩ := take rest
  have bound : (S.filter fun D => 5 < D.length).card ≤ 2 := by
    rw [← rest] at few
    simpa only [lengths,filter_map,card_map,Function.comp_def] using few
  obtain ⟨Q,eq,lQ⟩ := merge_pair cert hn S A B C la lb lc bound M hm full
  change S.map SimpleGraph.Cycle.length = r at rest
  exact ⟨Q,eq,by rw [lengths,lQ,rest]; simp [replicate_succ]⟩

end BHP.PentagonPatterns
end

open BHP BHP.FiveGame BHP.PentagonPatterns

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1]
  rintro ⟨a,b,c,d⟩ k hk r hr
  have move {m L K} (h : Closed m L) (eq : graph L = graph K) : Closed m K := by
    intro f hs
    rw [← eq] at hs ⊢
    exact h f hs
  exact pair_trade ⟨move a (by decide +kernel),move b (by decide +kernel),
    move c (by decide +kernel),move d (by decide +kernel)⟩ hk r hr
