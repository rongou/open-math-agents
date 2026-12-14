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

def pbit (p : W × W) : ℕ := 15 * p.1.val + p.2.val

theorem pbit_inj {p q : W × W} (h : pbit p = pbit q) : p = q := by
  have hp1 := p.1.isLt; have hp2 := p.2.isLt
  have hq1 := q.1.isLt; have hq2 := q.2.isLt
  simp only [pbit] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def addMask : Option ℕ → W × W → Option ℕ
  | none, _ => none
  | some m, p =>
    if p.1 == p.2 then none
    else
      let k := pbit p
      if m.testBit k then none else some (m ||| (1 <<< k))

def pairMask (L : Pairs) : Option ℕ := L.foldl addMask (some 0)

private theorem foldl_addMask_none (L : Pairs) : L.foldl addMask none = none := by
  induction L with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldl_addMask_some (L : Pairs) (m0 m : ℕ)
    (h : L.foldl addMask (some m0) = some m) :
    L.Nodup ∧ (∀ p ∈ L, p.1 ≠ p.2 ∧ m0.testBit (pbit p) = false) ∧
      ∀ k, m.testBit k = (m0.testBit k || decide (∃ p ∈ L, pbit p = k)) := by
  induction L generalizing m0 with
  | nil =>
    cases h
    exact ⟨List.nodup_nil, fun _ hp => (by cases hp), fun k => by simp⟩
  | cons p ps ih =>
    simp only [List.foldl_cons, addMask] at h
    split at h
    · rw [foldl_addMask_none] at h; cases h
    · split at h
      · rw [foldl_addMask_none] at h; cases h
      · rename_i hne htb
        have hne' : p.1 ≠ p.2 := by simpa using hne
        have htb' : m0.testBit (pbit p) = false := by simpa using htb
        obtain ⟨hnd, hmem, hbit⟩ := ih (m0 ||| (1 <<< pbit p)) h
        have hnotmem : p ∉ ps := by
          intro hp
          have h1 := (hmem p hp).2
          simp [Nat.testBit_or, Nat.testBit_shiftLeft] at h1
        refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnd⟩, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hne', htb'⟩
          · obtain ⟨hq1, hq2⟩ := hmem q hq
            simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hq2
            exact ⟨hq1, hq2.1⟩
        · intro k
          rw [hbit k, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hk : pbit p = k
          · subst hk; simp
          · have hlt : ¬ (k ≥ pbit p ∧ (1 : ℕ).testBit (k - pbit p) = true) := by
              intro ⟨hge, h1⟩
              have : k - pbit p = 0 := by
                by_contra h0
                have : (1 : ℕ).testBit (k - pbit p) = false := by
                  rw [Nat.testBit_eq_decide_div_mod_eq]
                  have : 1 / 2 ^ (k - pbit p) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow h0)
                  simp [this]
                rw [this] at h1; cases h1
              omega
            have hfalse : (decide (pbit p ≤ k) && (1 : ℕ).testBit (k - pbit p)) = false := by
              cases h1 : decide (pbit p ≤ k) <;> cases h2 : (1 : ℕ).testBit (k - pbit p) <;> simp_all; omega
            rw [hfalse, Bool.or_false]
            congr 1
            simp only [decide_eq_decide]
            constructor
            · rintro ⟨q, hq, hqk⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hqk⟩
            · rintro ⟨q, hq, hqk⟩
              rcases List.mem_cons.mp hq with rfl | hq
              · exact (hk hqk).elim
              · exact ⟨q, hq, hqk⟩

theorem pairMask_perm {Q R : Pairs} {m : ℕ} (hQ : pairMask Q = some m) (hR : pairMask R = some m) :
    Q.Perm R := by
  obtain ⟨ndQ, _, bitQ⟩ := foldl_addMask_some Q 0 m hQ
  obtain ⟨ndR, _, bitR⟩ := foldl_addMask_some R 0 m hR
  refine (List.perm_ext_iff_of_nodup ndQ ndR).mpr fun p => ?_
  have h1 := bitQ (pbit p)
  have h2 := bitR (pbit p)
  rw [h1] at h2
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_decide] at h2
  constructor
  · intro hp
    obtain ⟨q, hq, hqp⟩ := h2.mp ⟨p, hp, rfl⟩
    exact pbit_inj hqp ▸ hq
  · intro hp
    obtain ⟨q, hq, hqp⟩ := h2.mpr ⟨p, hp, rfl⟩
    exact pbit_inj hqp ▸ hq

private theorem foldl_addMask_isSome (L : Pairs) (m0 : ℕ) (hnd : L.Nodup)
    (hmem : ∀ p ∈ L, p.1 ≠ p.2 ∧ m0.testBit (pbit p) = false) :
    ∃ m, L.foldl addMask (some m0) = some m := by
  induction L generalizing m0 with
  | nil => exact ⟨m0, rfl⟩
  | cons p ps ih =>
    obtain ⟨hnp, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hne, htb⟩ := hmem p (List.mem_cons_self ..)
    simp only [List.foldl_cons, addMask, beq_iff_eq, hne, ↓reduceIte, htb, Bool.false_eq_true]
    apply ih (m0 ||| (1 <<< pbit p)) hnd'
    intro q hq
    obtain ⟨hq1, hq2⟩ := hmem q (List.mem_cons_of_mem _ hq)
    refine ⟨hq1, ?_⟩
    rw [Nat.testBit_or, hq2, Bool.false_or, Nat.testBit_shiftLeft]
    have hneq : pbit q ≠ pbit p := fun heq => hnp (pbit_inj heq ▸ hq)
    by_cases hle : pbit p ≤ pbit q
    · have h0 : pbit q - pbit p ≠ 0 := by omega
      have : (1 : ℕ).testBit (pbit q - pbit p) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ (pbit q - pbit p) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow h0)
        simp [this]
      simp [this]
    · simp [hle]

theorem pairMask_of_simple (L : Pairs) (hnd : L.Nodup) (hdiag : ∀ p ∈ L, p.1 ≠ p.2) :
    ∃ m, pairMask L = some m :=
  foldl_addMask_isSome L 0 hnd (fun p hp => ⟨hdiag p hp, Nat.zero_testBit _⟩)

inductive Plan where
  | finish (words : List Five)
  | switch (a b w : W) (next : W → Plan)

def Plan.check (m : ℕ) (E : Pairs) : Plan → Bool
  | .finish ps => (ps.length == m) && ps.all good &&
      match pairMask E, pairMask (draw ps) with
      | some m1, some m2 => m1 == m2
      | _, _ => false
  | .switch a b w next => a != b && one E a b w &&
      (List.finRange 15).all fun z => z == w || !(one E a b z) ||
        (next z).check m (E.map (switchPair a b w z))

theorem Plan.sound (m : ℕ) (p : Plan) (E : Pairs) (ok : p.check m E = true) : Wins m (graph E) := by
  intro n f P M hm full
  induction p generalizing E P M with
  | finish ps =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨len,valid⟩,hm⟩ := ok
    have perm : E.Perm (draw ps) := by
      cases h1 : pairMask E <;> cases h2 : pairMask (draw ps) <;> simp_all
      exact pairMask_perm h1 (hm ▸ h2)
    obtain ⟨Q,lQ,eQ⟩ := realize_words f ps valid
    have g : graph E = graph (draw ps) := Quot.sound (perm.map _)
    refine ⟨Q+P,?_,by rw [Multiset.map_add,lQ,len]⟩
    rw [show covered (Q+P) = covered Q + covered P by simp [covered],eQ,← g]
    convert full using 1
    ac_rfl
  | switch a b w next ih =>
    simp only [check,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨z,zw,hi,Q,N,hN,_,lQ,eQ⟩ := embedded_mixed_switch f a b w ok.1.1 (graph E)
      ((one_iff ..).mp ok.1.2) 0 (by simp [incidence]) (by simp) P M hm (by simpa using full)
    have branch := List.all_eq_true.mp ok.2 z (List.mem_finRange z)
    have goodN : MatchingOrEmpty N := hN.elim (fun h => h ▸ hm) (fun h => h ▸ matchingOrEmpty_map hm _)
    obtain ⟨R,eR,lR⟩ := ih z _ (by simpa [zw,(one_iff ..).mpr hi] using branch) Q N goodN
      (by simpa only [graph_switch,add_zero] using eQ)
    obtain ⟨S,eS,lS⟩ := restore_matching _ M N R hN eR
    exact ⟨S,eS,by rw [lS,lR,lQ]⟩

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
private theorem rename_twice (E : Multiset (Sym2 W)) (f g : W → W) :
    rename (rename E f) g = rename E (g ∘ f) := by
  simp only [rename,Multiset.map_map,Function.comp_def,Sym2.map_map]

end BHP.FiveGame
end

namespace BHP.FiveGame.Packed
private def decE : ℕ → ℕ → Pairs
  | 0, _ => []
  | k + 1, n => (Fin.ofNat 15 (n / 16 % 16), Fin.ofNat 15 (n % 16)) :: decE k (n / 256)

private def maxV (L : Pairs) : ℕ := L.foldl (fun m p => max m (max p.1.val p.2.val)) 0

private theorem maxV_le (L : Pairs) (m : ℕ) :
    ∀ p ∈ L, p.1.val ≤ L.foldl (fun m p => max m (max p.1.val p.2.val)) m ∧
      p.2.val ≤ L.foldl (fun m p => max m (max p.1.val p.2.val)) m := by
  induction L generalizing m with
  | nil => intro p hp; cases hp
  | cons q qs ih =>
    intro p hp
    have hge : ∀ (a : ℕ) (l : Pairs), a ≤ l.foldl (fun m p => max m (max p.1.val p.2.val)) a := by
      intro a l
      induction l generalizing a with
      | nil => exact le_rfl
      | cons x xs ihx => exact le_trans (le_max_left _ _) (ihx _)
    rcases List.mem_cons.mp hp with rfl | hp
    · have h1 := hge (max m (max p.1.val p.2.val)) qs
      exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1,
             le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1⟩
    · exact ih _ p hp

private theorem bound_maxV (L : Pairs) :
    L.all (fun p => p.1.val < maxV L + 1 && p.2.val < maxV L + 1) = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨h1, h2⟩ := maxV_le L 0 p hp
  simp only [maxV, Bool.and_eq_true]
  exact ⟨decide_eq_true (Nat.lt_succ_of_le h1), decide_eq_true (Nat.lt_succ_of_le h2)⟩

private def decW (v : ℕ) : Five :=
  ⟨Fin.ofNat 15 (v / 65536), [Fin.ofNat 15 (v / 4096 % 16), Fin.ofNat 15 (v / 256 % 16), Fin.ofNat 15 (v / 16 % 16), Fin.ofNat 15 (v % 16)]⟩

private def mkBr : ℕ → ℕ → List Plan → List (ℕ × Plan) × List Plan
  | 0, _, st => ([], st)
  | k + 1, zs, p :: st =>
    let r := mkBr k (zs / 16) st
    ((zs % 16, p) :: r.1, r.2)
  | _ + 1, _, [] => ([], [])

private def parseRPN : List ℕ → List Plan → Plan
  | [], p :: _ => p
  | [], [] => .finish []
  | x :: xs, st =>
    if x ≥ 2 ^ 40 then
      parseRPN xs (Plan.finish [decW (x / 2 ^ 40), decW (x / 2 ^ 20 % 2 ^ 20), decW (x % 2 ^ 20)] :: st)
    else
      let r := mkBr (x / 4096 % 16) (x / 65536) st
      parseRPN xs (Plan.switch (Fin.ofNat 15 (x / 256 % 16)) (Fin.ofNat 15 (x / 16 % 16)) (Fin.ofNat 15 (x % 16))
        (fun z => (r.1.lookup z.val).getD (.finish [])) :: r.2)

private def decodeX (wx : ℕ) (x : W) : W :=
  ⟨((wx / 16 ^ x.val % 16) ^^^ x.val) % 15, Nat.mod_lt _ (by decide)⟩

private def mergePairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun j => (List.range j).map fun i => (i, j)

private theorem mem_mergePairs {k i j : ℕ} (hj : j < k) (hi : i < j) : (i, j) ∈ mergePairs k := by
  simp only [mergePairs, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨j, hj, i, hi, rfl⟩

private def eL0 : List ℕ := [0x373418171615141312080605030201,0x473424231615141312070605030201,0x453425231615141312060504030201,0x473427231615141312060504030201,0x573425231615141312070605030201,0x783427231615141312080605030201,0x373428271615141312080605030201,0x484737341615141312080605030201,0x784837341615141312060504030201,0x897837341615141312090605030201,0x373426251817141312080605030201,0x373635341817141312080605030201,0x464537341817141312080605030201,0x675638341918141312090705030201,0x673426252423141312070504030201,0x783427262523141312080605030201,0x675635342524141312070504030201,0x575636342524141312070504030201,0x786736342524141312080504030201,0x474535342625141312070605030201,0x484737342625141312080605030201,0x564635342625141312060504030201,0x574735342625141312060504030201,0x784837342625141312060504030201,0x675635342625141312070605030201,0x785735342625141312080605030201,0x585737342625141312080605030201,0x897837342625141312090605030201,0x575645342523141312070604030201,0x785645342723141312080604030201]
private def eL1 : List ℕ := [0x474645342423141312070605030201,0x574645342523141312070605030201,0x784645342723141312080605030201,0x675646342423141312070605030201,0x675648342423141312080705030201,0x675648342823141312070504030201,0x675856342523141312080705030201,0x686756342623141312080705030201,0x686756342823141312070605030201,0x896756342823141312090705030201,0x373635342827141312080605030201,0x564537342827141312080604030201,0x464537342827141312080605030201,0x675636342826141312080705030201,0x675638342826141312070605030201,0x675638342928141312090705030201,0x585737363534141312080605030201,0x897837363534141312090605030201,0x564847453734141312080604030201,0x785756453534141312080604030201,0x585756453734141312080604030201,0x785856453734141312060504030201,0x786756453634141312080604030201,0x686756453734141312080604030201,0x897856453734141312090604030201,0x484746453734141312080605030201,0x675646453534141312070605030201,0x785746453534141312080605030201,0x585746453734141312080605030201,0x897846453734141312090605030201]
private def eL2 : List ℕ := [0x675648463634141312080705030201,0x675648463834141312070605030201,0x675649483834141312090705030201,0x896756493834141312070504030201,0x686758563534141312070605030201,0x896758563534141312090705030201,0x675958563834141312090705030201,0x896867563634141312090705030201,0x696867563834141312090705030201,0x896967563834141312070605030201,0x9a89675638341413120a0705030201,0x894535341817161312090706030201,0x453835341918171612090706030201,0x684535342623171612080706030201,0x894535342823171612090706030201,0x453835342928171612090706030201,0x494845383534171612090706030201,0x894945383534171612070604030201,0x9a89453835341716120a0706030201,0x684537363534161312080706030201,0x894537363534181312090706030201,0x686746453534181312070604030201,0x896746453534181312090704030201,0x684746453534161312080706030201,0x894746453534181312090706030201,0x786967453534161312090806030201,0x797867453534171312090806030201,0x797867453534191312080706030201,0x9a78674535341913120a0806030201,0x453837363534191812090706030201]
private def eL3 : List ℕ := [0x674645363534181612080704030201,0x674645383534191812090704030201,0x474645383534191812090706030201,0x786745373534191712090806030201,0x7867453935341a19120a0806030201,0x696845383736353412090706030201,0x9a89453837363534120a0706030201,0x674948464538353412090704030201,0x786756464536353412080504030201,0x686756464537353412080504030201,0x786856464537353412060504030201,0x897856464537353412090504030201,0x675856464536353412080704030201,0x675756464537353412070604030201,0x675856464538353412070604030201,0x675857464537353412080704030201,0x675958464538353412090704030201,0x786758464537353412070504030201,0x896759464538353412070504030201,0x896867464536353412090704030201,0x696867464538353412090704030201,0x786867464537353412070604030201,0x896967464538353412070604030201,0x897867464537353412090704030201,0x797867464538353412090704030201,0x9a89674645383534120a0704030201,0x494847464538353412090706030201,0x595847464538353412090706030201,0x895947464538353412070605030201,0x696847464538353412090706030201]
private def eL4 : List ℕ := [0x9a89474645383534120a0706030201,0x786749474539353412080706030201,0x78674a4945393534120a0806030201,0x9a78674a4539353412080604030201,0x797869674536353412080706030201,0x9a78696745363534120a0806030201,0x786a696745393534120a0806030201,0x9a79786745373534120a0806030201,0x7a79786745393534120a0806030201,0x9a7a78674539353412080706030201,0xab9a786745393534120b0806030201,0x373426251817161514131208030201,0x675638341918171514131209030201,0x785735342625161514131208030201,0x585737342625161514131208030201,0x897837342625161514131209030201,0x786758563534171514131207030201,0x896758563534171514131209030201,0x675958563834171514131209030201,0x896867563634171514131209030201,0x696867563834171514131209030201,0x9a896756383417151413120a030201,0x564536342624161514131205030201,0x564537342624171514131205030201,0x564537342624181714131208030201,0x675638342725181614131206030201,0x675638342725191814131209030201,0x7867585639341a191413120a030201,0x675756453534262414131206030201,0x785756453534262414131208030201]
private def eL5 : List ℕ := [0x585756453734262414131208030201,0x675756453634262414131205030201,0x785856453734262414131205030201,0x897856453734262414131209030201,0x675646453534262514131207030201,0x675746453534262514131206030201,0x785746453534262514131208030201,0x585746453734262514131208030201,0x897846453734262514131209030201,0x675648453534272514131208030201,0x675648453834272514131205030201,0x675648463634272514131208030201,0x675648463834272514131206030201,0x675649483834272514131209030201,0x675756473534272514131204030201,0x675856483534272514131204030201,0x686756483634272514131204030201,0x896756493834272514131204030201,0x686758563534272514131206030201,0x786757563534272514131208030201,0x896758563534272514131209030201,0x675857563834272514131207030201,0x675958563834272514131209030201,0x686758563634272514131205030201,0x896759563834272514131205030201,0x896867563634272514131209030201,0x696867563834272514131209030201,0x896967563834272514131206030201,0x9a896756383427251413120a030201,0x786758564534242314131205030201]
private def eL6 : List ℕ := [0x786758564934242314131209030201,0x786758575634252314131207030201,0x786759585634252314131209030201,0x9a786758563429231413120a030201,0x786758563534292514131209030201,0x7867585639342a291413120a030201,0x786967595856353414131206030201,0x797867585756353414131209030201,0x797867595856353414131207030201,0x9a786759585635341413120a030201,0x78675a59585639341413120a030201,0xab9a7867585639341413120b030201,0x453835342726191817161209030201,0x674645383534191817141209030201,0x474645383534191817161209030201,0x786745373534191817161209030201,0x7867453935341a191816120a030201,0x786745363534252415141208030201,0x575645363534262416141207030201,0x585745373534262416141208030201,0x785845373534262416141205030201,0x786745363534262416141208030201,0x686745373534262416141208030201,0x786845373534262416141206030201,0x897845373534262416141209030201,0x494845383534272617161209030201,0x894945383534272617161204030201,0x786745363534272617161208030201,0x896845363534272617161209030201,0x686745383534272617161207030201]
private def eL7 : List ℕ := [0x696845383534272617161209030201,0x896945383534272617161206030201,0x9a894538353427261716120a030201,0x686746453534262317141208030201,0x786746453534272317141208030201,0x896746453534282317141209030201,0x684746453534262317161208030201,0x894746453534282317161209030201,0x786867453534262318161208030201,0x786967453534262318161209030201,0x797867453534272318161209030201,0x9a786745353429231816120a030201,0x674645363534282617141208030201,0x674645383534282617141206030201,0x674645383534282717141207030201,0x674645383534292817141209030201,0x474645383534292817161209030201,0x786745363534272618161207030201,0x786745363534292618161209030201,0x786745393534292618161206030201,0x786745373534292718161209030201,0x786745393534292718161207030201,0x7867453935342a291816120a030201,0x786867464536353417141207030201,0x896867464536353417141209030201,0x696867464538353417141209030201,0x786867464537353417141206030201,0x896967464538353417141206030201,0x9a896746453835341714120a030201,0x896847464536353417161209030201]
private def eL8 : List ℕ := [0x696847464538353417161209030201,0x9a894746453835341716120a030201,0x786749464539353418161206030201,0x786749474539353418161207030201,0x78674a49453935341816120a030201,0x786967494536353418161204030201,0x797867494537353418161204030201,0x9a78674a4539353418161204030201,0x797869674536353418161207030201,0x897868674536353418161209030201,0x9a786967453635341816120a030201,0x786968674539353418161208030201,0x786a6967453935341816120a030201,0x9a786a674539353418161206030201,0x9a797867453735341816120a030201,0x7a797867453935341816120a030201,0x9a7a78674539353418161207030201,0xab9a7867453935341816120b030201,0x897869686745353416131208030201,0x89786a69674535341613120a030201,0xab897869674535341a13120b030201,0x89786967453635341a16120a030201,0x89786967453a35341b1a120b030201,0x897a786a6967453635341207030201,0x8a897869686745363534120a030201,0x8a89786a6967453635341208030201,0xab89786a696745363534120b030201,0x89786b6a6967453a3534120b030201,0xbcab89786967453a3534120c030201]
private def eL : List ℕ := eL0 ++ eL1 ++ eL2 ++ eL3 ++ eL4 ++ eL5 ++ eL6 ++ eL7 ++ eL8
private def pL0 : List (List ℕ) := [[0x14320371605318,0x14320371506318,0x14320371506138,0x5683132],[0x12430231506147],[0x12340251305416],[0x12740231503416],[0x12570231503416],[0x12780231503416],[0x13720341506128],[0x12430614813745,0x12430514813746,0x12430513706148,0x5673042],[0x12340351613784,0x12340361513784,0x14870321504316,0x5673032],[0x14320378905316,0x14320378905136,0x17890231503416,0x5673132],[0x14260371812543,0x14250371812643,0x14250312617348,0x5683042],[0x14350213603718],[0x13450214603718],[0x13650216703819,0x13450216703819,0x13470216503819,0x3573461],[0x12340241305267],[0x13250214306278],[0x12430256704135],[0x12570241304365],[0x13420367804125],[0x13450214703526],[0x14260374812543,0x14250374812643,0x14250312607348,0x5673042],[0x12560264304135],[0x13520347504126],[0x12340352613784,0x12340362513784,0x13250348704126,0x5673032],[0x13560214305267],[0x14350257803126],[0x13750214306258],[0x14260378912543,0x14250378912643,0x14250312634987,0x5693042],[0x12560231403457],[0x12780231403456]]
private def pL1 : List (List ℕ) := [[0x12450234603147],[0x12570234503146],[0x12780234503146],[0x12340246703156,0x12340246503167,0x12340246503176,0x5673014],[0x14230256705348,0x13450256703248,0x14250234803167,0x3463152],[0x32650416712843,0x21650436713284,0x21650346713284,0x2343061],[0x13250214307658],[0x15670213403268,0x17650213403268,0x18650213403267,0x5783014],[0x12340286703156,0x12340286503167,0x12340286503176,0x5673014],[0x14320356705289,0x13450256703289,0x14320316705289,0x3463152],[0x14350213603728],[0x13720345604128],[0x13450214603728],[0x13650214307628],[0x12670283403156,0x12650283403167,0x12650283403176,0x5673014],[0x15670213403829,0x13820356704129,0x13820346704129,0x1363450],[0x13580214305736],[0x14350213603789],[0x13740214306548],[0x13540214306578],[0x14560213403758],[0x14560213403785],[0x14560213403678],[0x13760214304568],[0x14560213403789],[0x13450214603748],[0x13450214603567],[0x13450214603578],[0x13450214603758],[0x13450214603789]]
private def pL2 : List (List ℕ) := [[0x13650214307648],[0x13840215603467,0x13840216503467,0x13840217603465,0x5673014],[0x13650214307649,0x13670214305849,0x13650214307849,0x4573683],[0x13670214304985,0x13650214304987,0x13650214304967,0x5793683],[0x13560214305867],[0x15670213403589,0x17650213403589,0x19850213403567,0x5793014],[0x13850214307659],[0x13650214307689],[0x15670213403869,0x17650213403869,0x19650213403867,0x5793014],[0x13650214307698,0x13850214307698,0x13870214305698,0x3573680],[0x1365021670389a,0x1345021670389a,0x1347021650389a,0x3573461],[0x13540341607189,0x13540321607189,0x12530431607189,0x1353240],[0x15420381706319,0x18360245307319,0x18360245307139,0x5793136,0x14520381706319,0x18360254307319,0x18360254307139,0x4793136,0x13540281703419,0x13540281703619,0x16530281704319,0x1353640,0x4583231],[0x14530432607168,0x12340352607168,0x12340354607168,0x1563240],[0x24530431706289,0x21340351706289,0x21340354706289,0x2573140,0x12890231703546,0x12890231703456,0x2453361],[0x13820354607129,0x13820345607129,0x24530431706829,0x21340351706829,0x21340354706829,0x2573140,0x4583361],[0x24160384905317,0x24560384905317,0x24570384905316,0x4673150,0x25430613807149,0x25430684907138,0x25430613807849,0x4673180,0x28430531607149,0x28430531706549,0x28430531607549,0x4673150,0x4583231],[0x32160431735498,0x43160521735498,0x38940521713456,0x38940521613457,0x3673052,0x21340361735498,0x21340371635498,0x34980451605317,0x32160431705498,0x34980421605317,0x1343250,0x256785031],[0x24560389a05317,0x1356024170389a,0x1356024570389a,0x473156,0x25460389a04317,0x1346025170389a,0x1346025470389a,0x573146,0x289a0351604317,0x289a0354604317,0x289a0354704316,0x5673140,0x4583231],[0x24360316804537,0x21340351607368,0x21340354607368,0x2563140],[0x14360218904537,0x13460218904537,0x13470218904536,0x1673340],[0x13540218603467],[0x13540218903467],[0x13460216803547],[0x13460218903547],[0x24530431608769,0x21340351608769,0x21340354608769,0x2563140],[0x13540217803679,0x12340317805679,0x12340317935678,0x12340317835679,0x5893302,0x13540217803479,0x3573460],[0x13540219703678,0x19780213403567,0x13540219703478,0x3573460],[0x13760219a03578,0x13780219a03546,0x13760219a03548,0x5683473],[0x14360381904537,0x12360381904537,0x18360734912539,0x18340736912539,0x18340637912539,0x4673093,0x1353240]]
private def pL3 : List (List ℕ) := [[0x34670451812536,0x21530461834576,0x21530436716458,0x2783051],[0x34670451912538,0x21540381934675,0x21540346718359,0x2793051],[0x35460741912438,0x21460381905347,0x21460354718349,0x2593041],[0x14530237608719,0x15430237608719,0x14320357608739,0x17320357806439,0x17320357608439,0x1683475,0x4593132],[0x1453023760871a,0x1453023960871a,0x1453023980671a,0x3683971,0x1543023760871a,0x1543023960871a,0x1543023980671a,0x3683971,0x1932035760873a,0x1932035460873a,0x1932035480673a,0x5683473,0x45a3132],[0x24360386904537,0x21360386904537,0x21530436906837,0x2353140],[0x289a0453706438,0x289a0453607438,0x289a0453607348,0x6783340,0x2136035980739a,0x2136035480739a,0x21360354a07398,0x58a3493,0x219a0453706438,0x219a0453607438,0x219a0453607348,0x6783340,0x2393180],[0x14530238407649,0x15430238407649,0x18430235407649,0x4583132],[0x14530236405678,0x15430236405678,0x16430235405678,0x4563132],[0x14680213534567,0x15680213435467,0x18640213534567,0x4583013],[0x13450214635687,0x13460215435687,0x13450216435687,0x4563013],[0x14650235403789,0x15640234503789,0x17890234503564,0x4573132],[0x14530236407658,0x15430236407658,0x16430235407658,0x4563132],[0x13570214634567,0x13540216734657,0x13540217634657,0x4673013],[0x14670235403856,0x15670234603854,0x18530234604567,0x4583132],[0x14580213734675,0x17580213435467,0x18540213734675,0x4783013],[0x12540385934675,0x38540725934675,0x38570435912546,0x263175,0x21540385934675,0x21540346708359,0x2783051],[0x14350213745876,0x15340213745876,0x17340213545876,0x4573013],[0x28340359805467,0x21340359805467,0x21950346704538,0x2393180],[0x14530236407689,0x15430236407689,0x16430235407689,0x4563132],[0x14670216934568,0x14370216935468,0x14390216735468,0x5793361,0x17690213435468,0x19670213435468,0x4793013],[0x14530237604687,0x15430237604687,0x17860235403467,0x4573132],[0x28340354607698,0x21340354607698,0x21960346704538,0x2393180],[0x14670218935487,0x14370218945876,0x14390218735467,0x4593381,0x17890213435467,0x19870213435467,0x4793013],[0x14530238704679,0x15430238704679,0x18790235403467,0x4583132],[0x12540389a34675,0x389a0435725467,0x389a0435712546,0x263175,0x21540389a34675,0x21540346735a98,0x27a3051],[0x21470354923846,0x21460354923847,0x21460354723849,0x6793021,0x15460234703849,0x18460234703549,0x4583132],[0x18530234607459,0x14320354706859,0x14320354607859,0x1673843,0x15460234703859,0x18530234607459,0x4583132],[0x15360214734598,0x15370214634598,0x15460214734895,0x6783341,0x16470213534598,0x17460213534598,0x5673013],[0x14530238607469,0x15430238607469,0x18690234603547,0x4583132]]
private def pL4 : List (List ℕ) := [[0x21470389a23546,0x21460389a23547,0x2146035472389a,0x67a3021,0x1546023470389a,0x189a0234603547,0x4583132],[0x16780354712493,0x16780394712543,0x16780354712943,0x4593230,0x13540217836749,0x13940217834765,0x13540217834769,0x3593460,0x18760354712493,0x18760394712543,0x18760354712943,0x4593230,0x6783013],[0x1476023780394a,0x1456023780394a,0x1458023760394a,0x4683573,0x1543023760874a,0x1543023960874a,0x1543023980674a,0x3683974,0x1943023760874a,0x1943023560874a,0x1943023580674a,0x3683574,0x4593132],[0x147602378039a4,0x145602378039a4,0x145802376039a4,0x4683573,0x15430237804a96,0x15430239604a98,0x15430239604a78,0x38a3796,0x19a40237603478,0x19a40237803456,0x19a40237603458,0x4683573,0x4593132],[0x14530236706978,0x15430236706978,0x16780239603597,0x16780239703546,0x16780239603547,0x5673493,0x4563132],[0x26780369a12354,0x28760369a12354,0x2a960367812354,0x68a3021,0x26780369a12345,0x28760369a12345,0x2a960367812345,0x68a3021,0x169a0237603578,0x169a0237803546,0x169a0237603548,0x5683473,0x4563132],[0x1453023960876a,0x1543023960876a,0x196a0237603578,0x196a0237803546,0x196a0237603548,0x5683473,0x4593132],[0x2453043760879a,0x1354023760879a,0x1376021540879a,0x1354021760879a,0x2573130,0x2153043760879a,0x2353140],[0x26780397a12354,0x14530267a23978,0x1453026782397a,0x18a3026,0x26780397a12345,0x15430267a23978,0x1543026782397a,0x18a3026,0x1978023540367a,0x19780267a04356,0x1978023560467a,0x1978023560437a,0x2473360,0x1978023540347a,0x3573460,0x4593132],[0x145302376087a9,0x145302396087a9,0x145302398067a9,0x3683790,0x154302376087a9,0x154302396087a9,0x154302398067a9,0x3683790,0x19a70235403678,0x19a70267804356,0x19a70235604678,0x19a70235604378,0x2473360,0x19a70235403478,0x3573460,0x4593132],[0x147602378039ab,0x147802356039ab,0x147602358039ab,0x3683574,0x157602378039ab,0x157802346039ab,0x157602348039ab,0x3683475,0x19ab0237603578,0x19ab0237803546,0x19ab0237603548,0x5683473,0x4593132],[0x12430251816237,0x12730251814326,0x15280214316237,0x4783123],[0x17650213403819,0x15670213403819,0x15630213806719,0x15430213806719,0x17430213806519,0x3573460,0x5783014],[0x15780214313526],[0x12580261314375],[0x13520378914326,0x13620378914325,0x17890251314326,0x5673132],[0x15670214313587],[0x15890214313567],[0x17650213403859,0x15670213403859,0x15830213417659,0x5793014],[0x17630213405689,0x15630213407689,0x15630213417689,0x5793014],[0x15690214313867],[0x159a0214313897,0x159a0214313867,0x176a0214313895,0x78a3695],[0x12430261513654],[0x12650241315437],[0x13420371812654],[0x21430527616538,0x21830527613456,0x21430527613856,0x3483150],[0x16520381912763,0x16720381912543,0x16520381912743,0x3573461],[0x17650391a13785,0x17850391a13465,0x17650391a13485,0x3683471,0x13850391a12678,0x13450391a12678,0x12670581a17439,0x12630581a17439,0x17430581a12679,0x693371,0x3573841,0x13650391a12876,0x13450391a12876,0x12870561a17439,0x12830561a17439,0x17430561a12879,0x893371,0x3573641,0x1683250],[0x13420357612654],[0x13420357812654]]
private def pL5 : List (List ℕ) := [[0x12430265813754],[0x12430267513654],[0x12650241334587],[0x13420378912654],[0x12670254313564],[0x14520312634675],[0x14520357812643],[0x12580264313754],[0x14520378912643],[0x13450214823567,0x13480256712354,0x14521284323567,0x5783023],[0x14830276512543],[0x13480256312764],[0x13840325612764,0x14831256323467,0x12560314823467,0x4683032],[0x13490256312764,0x13490276312584,0x13490256312784,0x4573683],[0x13421257423567,0x12340276513574,0x12340256713574,0x4573023],[0x13421258423567,0x12340276513584,0x12340256713584,0x4573023],[0x14321256324867,0x12340276513684,0x12340256713684,0x4573023],[0x14321276324985,0x14321256324987,0x14321256324967,0x5793683,0x12340276513894,0x12340256713894,0x4573023],[0x13560214325867],[0x25781273413567,0x21430527813567,0x21430657813527,0x3563071],[0x25891273413567,0x21430658913527,0x21431352756798,0x3693071],[0x25671273413857,0x27650341712583,0x21430652713857,0x3563071],[0x21430725937658,0x25670385912743,0x21430725913856,0x3463170],[0x13650214325867],[0x12430276523895,0x14320389512765,0x14320389512567,0x4573123],[0x14320568912763,0x14320768912563,0x14321256327689,0x5793023],[0x12430256923867,0x14320386912765,0x14320386912567,0x4573123],[0x21430527635698,0x27650389612543,0x21430527613896,0x3463150],[0x16520389a12763,0x16720389a12543,0x16520389a12743,0x3573461],[0x21430587613245,0x12430587613254,0x13420587612354,0x12340241305876,0x14230267805436,0x13450267803246,0x14260234503178,0x3473162,0x123485056]]
private def pL6 : List (List ℕ) := [[0x23490376524785,0x23490378514256,0x23490376514258,0x4683713,0x27650324934785,0x27850324914356,0x27650324914358,0x4683712,0x23490376524587,0x23490316524587,0x23490318524567,0x3683172,0x23490378514276,0x27850324913476,0x23490318514276,0x3483172,0x23490376514278,0x27650324913478,0x23490316514278,0x3463172,0x234685150],[0x21430658723675,0x14320365725876,0x34671257823658,0x12572365834678,0x12570346523678,0x1353082,0x15870214323675,0x14320365712587,0x24575163],[0x25630785914327,0x27130785923465,0x25130785914327,0x3453167,0x21430765923785,0x25670321934785,0x25870321913476,0x25670321913478,0x3683519,0x21430785913256,0x21430765913258,0x234685170],[0x231503587256a9,0x231503567258a9,0x23150356725879,0x68937a0,0x21350329a15876,0x21350329a15678,0x2683150,0x21580329a34678,0x15820329a34678,0x158302346129a7,0x15830217a234a9,0x15830217a23469,0x4936a7,0x273183,0x21560329a34876,0x15620329a34876,0x156302348129a7,0x15630217a234a9,0x15630217a23489,0x4938a7,0x273163,0x3683451],[0x16520312935876,0x13520345812876,0x13520345912876,0x16790254312853,0x573982,0x16520312934785,0x3573461],[0x13920356712785,0x13920358712a65,0x13920356712a85,0x26837a0,0x13920346712785,0x15870346a1392a,0x15870312a26439,0x15870312a346a9,0x16932a0,0x13920346712a85,0x2683a70,0x13920348712765,0x13920348712a65,0x15670348a1392a,0x15670312a28439,0x15670312a348a9,0x18932a0,0x2683a70,0x3683451],[0x13560214358769],[0x31791276534785,0x31791276434785,0x31791278434765,0x1683457,0x21791356434587,0x21791358434567,0x21491356734587,0x6893745,0x21430567913587,0x21430657913587,0x21430857913567,0x235685071],[0x34671278513597,0x34871276513597,0x34971276513587,0x6893451,0x21371658734795,0x21471358736597,0x21371458734795,0x1353647,0x21430658713597,0x21430765813597,0x21430765913587,0x236895071],[0x21430659a13587,0x12780659a14358,0x12780659a13584,0x13560859a12734,0x1473380,0x13780659a12534,0x13520659a14378,0x13520659a12734,0x173825,0x1356021430859a,0x135602143587a9,0x1238a5076],[0x21430785a13956,0x165a0278313958,0x18720345a13956,0x165a0274313958,0x3573481,0x165a0214337859,0x16580395a13478,0x125a0347813956,0x16580395a12743,0x1573280,0x165a0214313958,0x23485176],[0x1765039ab13785,0x1785039ab13465,0x1765039ab13485,0x3683471,0x1785039ab12673,0x1785039ab12643,0x1765039ab12843,0x1265039ab13467,0x1265039ab13487,0x2473865,0x3683471,0x1765039ab12873,0x1785039ab12643,0x1285039ab13487,0x1285039ab13467,0x2473685,0x1765039ab12843,0x3683471,0x1683250],[0x12430271914538,0x12630271914538,0x17290218324356,0x17290214316538,0x17290214326538,0x4683219,0x2353461],[0x14350381912467,0x12430671914538,0x12431453817649,0x5693042],[0x35191254617438,0x21530461917438,0x21531643817459,0x2493051],[0x34191247615378,0x34191245615378,0x34191245815376,0x4683571,0x21430761915378,0x21430561915378,0x21430581915376,0x683751,0x21431537618749,0x21431537816549,0x21431537618549,0x4683571,0x2593041],[0x341a1247618739,0x341a1245618739,0x341a1245816739,0x4683573,0x21430761a18739,0x21430781a16539,0x21430761a18539,0x3683750,0x2143167391874a,0x21431654a18739,0x2143167391854a,0x4683573,0x25a3041],[0x14520367812435],[0x12430265714536],[0x37581243514526,0x26140375812435,0x21430735815426,0x2473051],[0x37851235413426,0x26140378512453,0x21450358713426,0x2473031],[0x12430267814536],[0x12680245314376],[0x37861243514526,0x26140378612435,0x21431542635687,0x2463051],[0x37891243514526,0x26140378912435,0x21431542635987,0x2493051],[0x38491342614527,0x38491452724356,0x38491452624357,0x3673152,0x26150384914327,0x21650384914327,0x21750384914326,0x1673523,0x26180354914327,0x21680354914327,0x21780354914326,0x1673823,0x2583041],[0x16230271435498,0x15420389416327,0x15420389416237,0x16230289415427,0x6783234,0x17230263435498,0x16230273435498,0x17260235413498,0x17260235416498,0x18940271623456,0x1453360,0x456785132],[0x12780245314367,0x12780265314367,0x14530217826347,0x2573461],[0x12430268914536,0x12730268914536,0x16890214326357,0x2353471],[0x16270245334768,0x26172453734768,0x27160354724386,0x1363074,0x16270245313867,0x16720351724386,0x17620342735468,0x16270245334768,0x35675142]]
private def pL7 : List (List ℕ) := [[0x12690245314386,0x14530216926837,0x12690275314386,0x2353471],[0x34261452735698,0x38961265413427,0x34261275435698,0x2373156,0x26150389614357,0x21430571623896,0x21430571635698,0x1363257,0x27531452634698,0x21431389626457,0x21432645735698,0x2363157,0x2563041],[0x389a1342614527,0x389a1452724356,0x389a1452624357,0x3673152,0x26150389a14327,0x27150389a14356,0x26150389a14357,0x3673251,0x26131452734a98,0x26531452734a98,0x27531452634a98,0x3673152,0x25a3041],[0x17620346812354],[0x14530217823467],[0x12891432735467,0x12890354614327,0x14531289723467,0x3693072],[0x17430216823546],[0x12890234613547,0x12890234713546,0x19821234613547,0x6793013],[0x18620357812376,0x18730216823546,0x18620354812376,0x5683473],[0x23540316912678,0x23450316912678,0x26131237835769,0x26131237835469,0x26731239613548,0x5683473,0x4593031],[0x18720367912354,0x18790214323567,0x18720347912354,0x3573461],[0x187602354129a3,0x18760213a235a9,0x18760213a23549,0x5934a3,0x167802354129a3,0x16780213a235a9,0x16780213a23549,0x5934a3,0x1a921237613578,0x1a921237813546,0x1a921237613548,0x5683473,0x68a3013],[0x35281263415467,0x21430462815367,0x21431536726458,0x2483051],[0x14530217626438],[0x14350382712467,0x12760341724538,0x14531246727438,0x5673042],[0x14530217626438,0x14530217628349,0x17920354612834,0x2473690],[0x38291254615347,0x21640382915347,0x21541634728359,0x21541643728359,0x21641534728459,0x6783430,0x2493051],[0x34271267814536,0x21430536716278,0x21431627835476,0x2573041],[0x34291267814536,0x16350342912678,0x14350362912876,0x14350361912678,0x4893210,0x29431267814536,0x2593041],[0x34161267824539,0x29350341612678,0x16431267824539,0x24531287626439,0x24531267816439,0x893124,0x2563041],[0x16720354912378,0x16720345912378,0x18720367912354,0x18790214323567,0x18720347912354,0x3573461,0x4573392],[0x14530218727639,0x18720356712934,0x14530218727439,0x3573461],[0x16720318724539,0x16a20318724539,0x18a20316724539,0x2683a70,0x16720318725439,0x16a20318725439,0x18a20316725439,0x2683a70,0x16730293a13578,0x18730293a13546,0x16730293a13548,0x5683473,0x45a3231],[0x36871253415467,0x21430468715367,0x21431536745786,0x2473051],[0x36891253415467,0x21430468915367,0x21431536745986,0x2493051],[0x17690214335468],[0x14530217634687],[0x14530217634698],[0x14350389a12467,0x12460389a14567,0x12460389a14537,0x14530689a12467,0x5783364,0x14531246734a98,0x56a3042],[0x36891254615347,0x21530468916347,0x21531634745986,0x2493051]]
private def pL8 : List (List ℕ) := [[0x17430216935468],[0x389a1254615347,0x21640389a15347,0x16431254735a98,0x15431264735a98,0x15431274635a98,0x5673120,0x24a3051],[0x18760245313946,0x18760254313946,0x18760294313546,0x4593231],[0x14530218736749,0x14930218734765,0x14530218734769,0x3593461],[0x394a1247614378,0x394a1247814356,0x394a1247614358,0x3683574,0x21670394a14378,0x21650394a14378,0x21850394a14376,0x683573,0x21670354a14378,0x21690354a14378,0x21890354a14376,0x683973,0x2593041],[0x16740218735496,0x16340218745769,0x18340216735496,0x4583370],[0x16730218734975,0x16430218735497,0x18430216735497,0x5683470],[0x167403187354a9,0x162403187354a9,0x182403167354a9,0x4683270,0x187402543139a6,0x167402543139a8,0x16740254313978,0x68937a4,0x1673029a413478,0x1873029a413456,0x1673029a413458,0x4683573,0x4593231],[0x14530216736978,0x16970214335876,0x14530216734796,0x3573481],[0x16890245313678,0x16890254313678,0x18620378913546,0x16430268913578,0x16430268913548,0x3583746,0x4563231],[0x169a0245313678,0x169a0254313678,0x18730269a13546,0x16430269a13578,0x16430269a13548,0x3583476,0x4563231],[0x16780245313968,0x16780254313968,0x16730296813578,0x18730296813546,0x16730296813548,0x5683473,0x4593231],[0x18730216a35769,0x18730216a35469,0x16730218a35469,0x16930218a35487,0x16730218a35489,0x479368a,0x5683473],[0x187602453139a6,0x187602543139a6,0x1673029a613578,0x1873029a613546,0x1673029a613548,0x5683473,0x4593231],[0x21870379a15346,0x21640379a15348,0x21640349a15378,0x893746,0x16430279a15378,0x16720379a15348,0x16720349a15378,0x6893742,0x1873021350679a,0x1673021350879a,0x1673021351879a,0x68a3015,0x21430679a15378,0x12430679a15378,0x18760215334a97,0x12a3406,0x21430879a15376,0x12430879a15376,0x16780215334a97,0x12a3408,0x23685145],[0x14530267a13978,0x14520397a12678,0x14530267a12978,0x1593326,0x187a0214335679,0x187a0214335479,0x3573461],[0x145302187367a9,0x1432039a715678,0x143203567387a9,0x143203567187a9,0x5893312,0x145302187347a9,0x3573461],[0x1672039ab13578,0x1872039ab13546,0x1672039ab13548,0x5683472,0x1672039ab13478,0x1872039ab13456,0x1672039ab13458,0x4683572,0x1673029ab13578,0x1873029ab13546,0x1673029ab13548,0x5683473,0x4593231],[0x12681354636987,0x16981264335786,0x12681354634896,0x3583476,0x12680398713596,0x12680398713546,0x16870354812693,0x5683493,0x12680378913576,0x12680378913546,0x16890354812673,0x5683473,0x3793062],[0x16730896a13548,0x18430896a13576,0x16430896a13548,0x3563478,0x12430896a13546,0x12730896a13546,0x16430896a12753,0x2353476,0x12430876a13546,0x12930876a13546,0x16430876a12953,0x2353496,0x1793280],[0x21ab0387613698,0x21ab0389613675,0x21ab0387613695,0x1793583,0x1876031ab35896,0x1896031ab25367,0x1876031ab25369,0x5793821,0x187603698135ba,0x127603698135ba,0x129603678135ba,0x1793280,0x12b3506,0x187403698135ba,0x135b03698187ba,0x135b036981874a,0x7a34b5,0x127403698135ba,0x127b03698135ba,0x135b036981274a,0x7a34b5,0x1478035ab12963,0x1a53087ab12963,0x1a530874b12963,0x17b34a5,0x1793280,0x189403678135ba,0x135b03678189ba,0x135b036781894a,0x9a34b5,0x1498035ab12763,0x1a53089ab12763,0x1a530894b12763,0x19b34a5,0x129403678135ba,0x129b03678135ba,0x135b036781294a,0x9a34b5,0x1793280,0x5793463],[0x21670381a35896,0x16720381a35896,0x167a0218335896,0x2a3178,0x21690381a35476,0x16920381a35476,0x169a0218335476,0x2a3918,0x21670381a35496,0x16720381a35496,0x167a0218335496,0x2a3718,0x5793483],[0x1876036981453a,0x1b76036981453a,0x1b96036781453a,0x1793b80,0x1453069871723a,0x1453069871a32b,0x1453069871a38b,0x1b87032961453a,0x1453069871a32b,0x39b3287,0x12837b0,0x1453067891923a,0x1453067891a32b,0x1453067891a38b,0x1b89032761453a,0x1453067891a32b,0x37b3289,0x12839b0,0x3793260,0x1876036981543a,0x1b76036981543a,0x1b96036781543a,0x1793b80,0x1543069871723a,0x1543069871a32b,0x1543069871a38b,0x1b87032961543a,0x1543069871a32b,0x39b3287,0x12837b0,0x1543067891923a,0x1543067891a32b,0x1543067891a38b,0x1b89032761543a,0x1543067891a32b,0x37b3289,0x12839b0,0x3793260,0x1a3b0367835698,0x1a3b0276335698,0x1a3b0296335678,0x793283,0x1a3b0354736987,0x1a3b0245336987,0x1a3b0247335896,0x1a3b0245336987,0x1a3b0245336947,0x5793482,0x483723,0x1a3b0367835498,0x1a3b0276335498,0x1a3b0276335478,0x1a3b0278335496,0x1a3b0276335498,0x4683792,0x793823,0x5793463,0x45b3132],[0x2453043676987a,0x1354027636987a,0x2354127636987a,0x2453127636987a,0x1343027,0x2153043676987a,0x2353140],[0x1243358764698a,0x1243358964578a,0x1243358764598a,0x4793658,0x342a357864698a,0x342a358764698a,0x342a359864678a,0x7893564,0x354a1267834896,0x354a1269824367,0x354a1267824369,0x4793826,0x2831a4,0x21430678a35896,0x21430578a35896,0x21430598a35876,0x793658,0x2143358764698a,0x2143358964578a,0x2143358764598a,0x4793658,0x25a3041],[0x8a692498735476,0x36a82496745987,0x36a82496735478,0x583394,0x36a81243545987,0x35981243646a87,0x35981243645a87,0x14a3659,0x3698126a834765,0x36a81249834765,0x3698124a834765,0x29a3645,0x2683174,0x214305698376a8,0x2143056a835967,0x21430569835a67,0x39a3856,0x2143053686798a,0x21430536867a89,0x39a3678,0x214337698456a8,0x214335967456a8,0x214335a6745698,0x39a3856,0x2143354866798a,0x21433548667a89,0x39a3678,0x2583041],[0x2183076ab35896,0x1835036ab27698,0x183502763096ab,0x183502763698ba,0x29b3085,0x16ab0218335896,0x263178,0x2183096ab35476,0x16ab0298335476,0x1892036ab35478,0x1892038ab35476,0x17a3689,0x16ab0218335476,0x263918,0x2183076ab35496,0x16ab0278335496,0x1872036ab35498,0x1872038ab35496,0x19a3687,0x16ab0218335496,0x263718,0x5793483],[0x254803a6b27698,0x276b035483896a,0x276b035482896a,0x58a3327,0x28430896b3576a,0x28430896b3546a,0x3563478,0x24530896b13a67,0x21530896b13a67,0x35470896b13a67,0x3a670896b12453,0x35470896b126a3,0x1463270,0x2573413,0x24530876b13a69,0x21530876b13a69,0x35490876b13a69,0x3a690876b12453,0x35490876b126a3,0x1463290,0x2593413,0x2793180],[0x287603abc35896,0x289603abc35476,0x287603abc35496,0x5793482,0x287603abc34896,0x289603abc34576,0x287603abc34596,0x4793582,0x2abc0387635896,0x2abc0389635476,0x2abc0387635496,0x5793483,0x45a3236,0x2abc0359613987,0x2abc0359813467,0x2abc0317634895,0x2abc0317634695,0x493867,0x2abc0359613487,0x3683495,0x2abc038963587a,0x2abc038963547a,0x2abc038963547a,0x2a7603abc35498,0x2a9603abc35498,0x46a3798,0x5793483,0x3596071bc2893a,0x3a28071bc34695,0x3596071bc2643a,0x3596071bc2843a,0x243869,0x3596071bc2843a,0x3683495,0x1453028962a3bc,0x28960354c2a3bc,0x289603a2c1453b,0x4b31c2,0x2896035bc12a3b,0x28960354c12a3b,0x15c34b3,0x2896035bc143a7,0x2896035bc17a3b,0x17a30289634cb5,0x2896035bc143a7,0x2896035bc34c7a,0x4731cb,0x13c34b5,0x1a3728,0x37b31a2,0x2abc0357613789,0x2abc0357813469,0x2abc0319634875,0x2abc0319634675,0x473869,0x2abc0357613489,0x3683475,0x2abc038763589a,0x2abc038763549a,0x2a9603abc35478,0x2a7603abc35478,0x46a3978,0x2abc038763549a,0x5793483,0x3576091bc2873a,0x3a28091bc34675,0x3576091bc2643a,0x3576091bc2843a,0x243867,0x3576091bc2843a,0x3683475,0x1453028762a3bc,0x28760354c2a3bc,0x287603a2c1453b,0x4b31c2,0x2876035bc12a3b,0x28760354c12a3b,0x15c34b3,0x2876035bc143a9,0x2876035bc19a3b,0x19a30287634cb5,0x2876035bc143a9,0x2876035bc34c9a,0x4931cb,0x13c34b5,0x1a3928,0x39b31a2,0x2793160]]
private def pL : List (List ℕ) := pL0 ++ pL1 ++ pL2 ++ pL3 ++ pL4 ++ pL5 ++ pL6 ++ pL7 ++ pL8
private def rL0 : List (List ℕ) := [[],[],[],[0x2,0x660000002],[0x2],[0x1e000000001,0x1e000000004,0x1e660000004,0x3],[0x1e0e00e0004,0x1e6e0080004,0xee00003],[0x1e000000001,0x1e0e0c20001,0x1e6e0a20001],[0x1e000000003,0x1e0e20c0003,0x1e6e40c0003,0xee00003,0xe2e20003,0x6e4e20003],[0x3e000000005,0x3e0e00e0005,0x3e6e0080005,0x20000000000,0x20000000006,0x20000000007,0x200e00e0006,0x206e0080006,0x8],[0x3ce60c0004,0x5ce60c0004,0x3ce00e0004,0x5ce0080004],[],[0x3ce0c20001,0x5ce0a20001],[0x1e3ef80c0005,0x3e200000000,0x3e20000000a,0x3e20000000b,0x3e20000000c,0x1a3ef80c0005,0x1e3ee00e0005,0x2620400000c,0x1a3ee00a0005,0x15e20008000a],[],[0x1e26000000e,0x1e20000000e,0x1e000066001,0x62401],[0x20ee00002,0x2c226a002],[],[0x1e20000000e,0x1e200000010,0x5ce40c0004,0x3c0ee62401,0x5ce406a004,0x1e000000011],[0x2c226a002],[0x3ce606a004,0x5ce606a004,0x1e000066001,0x1e000000013,0x1e660000013],[],[0x15],[0x1e000062401,0x1e000000016,0x1e660000016,0xee62401,0xee00016,0x66ee00016],[0x2c226a002,0x15],[0x1e200000010,0x3ce00e0004,0x1e000000013,0x1e000000018,0x16],[0x3ce606a004,0x1e200000011,0x1e660000018,0xee00016],[0x3e260000012,0x3e200000012,0x3e00000000f,0x3e000000019,0x3e660000019,0x2000000000a,0x1e7e6e4e2407,0x20000000014,0x2000000001a,0x2066000001a,0x17],[],[0x1e26000000e,0x27ae2c000e,0x1e00000001c,0x1e66ee00011,0x220e2c0011]]
private def rL1 : List (List ℕ) := [[],[],[0x1e00000001e,0x1e00000001f,0x1e66000001f,0xc062801],[],[0x1ae2c000e,0x1e200000001,0x1e200066001,0x1e200264001,0x1e20000001e,0x41ae2c000e,0x21],[0x1e200000003,0x1e200062401,0x1e200404003,0x1e20c062801,0xee00010,0x66000001c,0x404ee00010],[0x1ae2c000e,0x1e200000004,0x1e200404004,0x1e20000001f,0x1e00ee00011,0xee00010],[0x1e26000001c,0x1e20000001e,0x1e66000001c,0x66000001c],[0x1c6e2c0011,0x1e20c062801,0x5c6e2c0011,0x21],[0x3e26000001d,0x3e200000005,0x3e20000000f,0x3e200404005,0x3e200000020,0x3e66000001d,0x20000000022,0x20000000024,0x20000000025,0x24040000024,0x23,0x26],[0xce62601],[0x1c6ee62401,0x1e0e2e6401f,0x5c60000016,0xee4ea016],[0x3c00000013,0x5c60000013,0xe40a003],[0x1e2e4e6401f,0x1e6e4e6401f,0x66ee0001c],[0x1e2ee48a016,0x1e20e40a003,0x1e6ee48a016,0x18,0x4040000018],[0x3e260000029,0x3e200000006,0x7e4e4e2407,0x3e200000028,0x3e20000002a,0x3e660000029,0x1e3e00000019,0x2000000002b,0x1a3e40000019,0xee00023,0x2c],[0x1e000404004,0xa086cc4004],[0x3e000404005,0x2000000000b,0x20000000028,0x1fc00c6c0628,0x2000000002e,0x2066000002e,0x1fe00c4c2605],[0x3ce606a004,0x27ae2c000e,0xbc82a2a004],[0x1e26000000e,0x3ce2e20001,0x1e0e2e6401f],[0x1c6ee62401,0x1e00000001c],[0x3c0e2c0011,0xaed8ac8018,0x28060c0004,0xee4ea016],[0x1e260000010,0x5ce40c0003,0x5c60000016,0xbc82a2a004,0xaec6ac8018],[0x1e260000011,0x1e66ee00011],[0x3e260000012,0x3e00000001d,0x3e000000031,0x3e000000034,0x1c5ee60c0005,0x20000000029,0x20000000030,0x20000000032,0x20000000035,0x33],[0x1e00000001e],[],[0x3ce0c20001,0x3c00000013,0x1e000000038,0xa086c2a004],[0x1e00000001f,0x1e660000038],[0x3e000000020,0x3e000000039,0x3e660000039,0x2000000000c,0x2000000002a,0x20000000037,0x2000000003a,0x2066000003a,0xc422805]]
private def rL2 : List (List ℕ) := [[0x1e200066001],[0x21,0x38,0x4040000038],[0x3e260000030,0x3e200000007,0x3e200000014,0x1c20c6c0628,0x3e200000037,0x3e660000030,0x20000000022,0x1e3e00000039,0x2000000003c,0x1a3e40000039,0x3d],[0x3e200000008,0x3e200000017,0x1c20c4c2605,0x3e20c422805,0x20000000023,0x1e2780000034,0x1fc66ee00032,0x1a2380000034,0xee00023,0x1e27aee00034,0x1fe660000032,0x1a23aee00034],[0xa298c2a004,0xae38a28018,0x8600e0004,0x18,0x38],[0x3e2e00e0005,0x3e200000019,0x3e200000039,0x3e660000034,0x1e3ee00e0005,0x1e3e00000019,0x1e3e00000039,0x1dc200000040,0x1e27a0000034,0x40],[0x3e260000030,0x3e2e00e0006,0x3e20000001a,0x3e20000002e,0x3e20000003a,0x3e660000035,0x20000000024,0x1dc640000040,0x1e27aee00034],[0x3e260000031,0x3e20000000f,0x3e660000031,0x2620400000c,0x2000000002b,0x2000000003c,0x1fe66ee00032],[0x3e260000032,0x3e200000000,0x7e4e4e2407,0x3e200000037,0x3e660000032,0x20000000025,0x1fe660000032],[0x3e260000033,0x3e20c422805,0x3e660000033,0x20000000026,0x20000000040,0x24040000040,0x15e20008000a,0x2c,0x3d],[0x63e260000036,0x63e200000009,0x63e20000001b,0x63e20000002f,0x63e20000003b,0x63e660000036,0x620000000027,0x620000000041,0x620000000043,0x624040000041,0x60000000000d,0x60000000002d,0x60000000003e,0x600000000042,0x600000000044,0x604040000042,0x3f,0x45],[0x3e26206600f,0x3e26006600f,0x3e2e2e6400f,0x3e2e0c6400f,0x3e0e2e6400f,0x3e0e0c6400f,0x24260000007,0x26262000007,0x4260002207,0x6262002207],[0x3e262000000,0x5e4e282207,0x3e260000000,0x7e4e282207,0x5e4ee02207,0x7e4ec02207,0x5e6ee02207,0x7e6ec02207,0x426ee02207,0x626ec02207],[0x1e262000004,0x1e260000004,0x1c8200a004,0x1c80008004,0x1e082e04018,0x1e080c04018,0xe62e04018,0xe60c04018],[0x3e262000005,0x3e260000005,0x3e2e206a019,0x3e2e0068019,0x3e0e206a019,0x3e0e0068019,0x24260066014,0x26262066014,0x20000000049,0x22200000049,0xe62e0402c,0xe60c0402c],[0x3e262000006,0x3e26206600a,0x3e260000006,0x3e26006600a,0x3e2e206a01a,0x3e2e006801a,0x3e0e206a01a,0x3e0e006801a,0x20800080049,0x228000a0049,0xe6200a02c,0xe6000802c],[0x3e262000000,0x3e26206600a,0x3e260000007,0x3e260066014,0x3e2e206a00a,0x3e2e0068014,0x3e0e206a00a,0x3e0e0068014,0x24260000007,0x24260066014,0x242e006e014,0x240e006c014],[0x3e260000008,0x3e260066017,0x3e2e0068017,0x3e0e0068017,0x24260002207,0x20e62e0402c,0x20ee2e8402c,0x22ee2ea402c,0x426ee02207,0xe6200a02c,0xee208a02c,0x2ee20aa02c],[0x63e262000009,0x63e26206601b,0x63e260000009,0x63e26006601b,0x63e2e206a01b,0x63e2e006801b,0x63e0e206a01b,0x63e0e006801b,0x620000000047,0x62000000004a,0x62080008004a,0x6228000a004a,0x600000000048,0x60000000004b,0x60000000004c,0x60002200004c,0x60080008004b,0x6028000a004b,0x4d,0x2200004d],[0x1e262264004,0x1e260264004,0xa282e84004,0xa280c84004],[0x3e262264005,0x3e260264005,0x1bc26c6c0628,0x19c26c6e0628,0x2000000004f,0x2220000004f,0x15e262e64006,0x15e260c64006],[0x1c6e4c6011,0xbc82a2a011,0x22000038],[0x3e26006601d,0x3e2e2e6400f,0x3e28200a019,0x15dc84c2a024,0x24260000030,0x1e3e22000039,0x15c042e6402b,0x22842e6401a,0x15e260c64029,0x51],[0x1e262066004,0x1e26006601f,0x860c64013],[0x3e262066005,0x3e260066020,0x24260000037,0x2046200003c,0x20000000053,0x22200000053,0x15e262e64028,0x15e260c6402a],[0x3e262066024,0x3e260066024,0x25c40000030,0x27c42000030,0x3e000066049,0x3e00000004f,0x3e000000053,0x3e022000053,0x20862e6401a,0x20860c6401a,0x862e64019,0x860c64019],[0x3e262066025,0x3e260066025,0x15c3a2e6402b,0x15c3a0c6402b,0x25c60000037,0x27c62000037,0x15c262e6402b,0x15c260c6402b,0x15e262e6402b,0x15e260c6402b],[0x3e262066026,0x3e260066026,0x3e200000051,0x3e222000051,0x15dc62e64028,0x15dc60c64028,0x22200000051,0x22222000051,0x1be26000003d,0x19e26200003d],[0x63e262066027,0x63e260066027,0x63e200000052,0x63e222000052,0x63e000000047,0x63e00006604a,0x63e000000050,0x63e000000054,0x63e022000054,0x622200000052,0x622222000052,0x7be26000003e,0x79e26200003e,0x600000000055,0x600000000056,0x7c1c00000055,0x163e262e6402d,0x163e260c6402d,0x57],[0x3e26200000b,0x3e262066028,0x3e26000000b,0x3e260066028,0x15e26206a028,0x15e260068028]]
private def rL3 : List (List ℕ) := [[0x1ce4e20001,0x1e284e0401f,0x1eee4cc4021,0xa284ee401f],[0x1e3ef80c0005,0x3e260066029,0x5e4ee02207,0x3e28200a01a,0x1cee4c2a026,0x2000000005a,0x1dcee2ea402c,0x15e260068029,0x15e28208a01a],[0x3e262000000,0x3e262066006,0x3e26000000c,0x3e26006602a,0x1e5ee006e014,0x1c5ee006c014,0x15e26206a006,0x15e26006802a],[0x25c6600000c,0x3e26206602b,0x27c6600000c,0x3e26006602b,0x3e20000005a,0x3e22200005a,0x2220000005a,0x2222200005a,0x15e26206a02b,0x15e26006802b],[0x63e26200000d,0x63e26206602d,0x63e26000000d,0x63e26006602d,0x63e20000005b,0x63e22200005b,0x63e000000048,0x63e00006604b,0x63e000000059,0x63e00000005c,0x63e02200005c,0x62220000005b,0x62222200005b,0x3fa80008004a,0x60000000005d,0x1ffa80014004a,0x163e26206a02d,0x163e26006802d,0x163e00006c04b],[0x3e26200002e,0x3e26206602e,0x3e26000002e,0x3e26006602e,0x2000000004f,0x2000006604f,0xea6ea64f,0xea6c864f],[0x63e26200002f,0x63e26206602f,0x63e26000002f,0x63e26006602f,0x620000000050,0x620000066050,0x600000000059,0x600000066059,0x2400ea6ea659,0x2400ea6c8659,0x60000000005f,0x60220000005f,0x2200ea6ea650,0x2200ea6c8650],[0x3e260000030,0x3e260066030,0x3e2e206a00a,0x3e28200a00a,0x1dc6ea74484f,0x24260000030,0x24260066030,0x1dc2ea6e484f],[0x1e2e2e6400e,0x1e282e0400e,0x1eee4cc4021,0x1e884cc4021],[0x1ceecc2201,0x1c8ecc2401,0xbc84c2a01f,0xdce4c2a01f],[0xbc82a2a011,0xdce2a2a011,0xa28208a011,0xc2e208a011],[0x3e2e206a012,0x3e28200a012,0x15dc84c2a024,0x13dce4c2a024,0x3e000000062,0x1fcee4c2a026,0x1fc884c2a026,0x1dc6ea6a484f,0x1dc4ea6a4a4f,0x20000000063,0x64],[0x1ce4e20001,0x1c84e26001,0x1e2e2e20001,0x1e282e26001],[0x844e20002,0xe44e26002],[0x8780c0004,0xe780c6004,0x22000038,0x22066038,0x67],[0x3ce60c0003,0x3c860c6003,0x1e84206a013,0x1ee4200a013,0x67],[0x1e3ef80c0005,0x1e3e980c6005,0x3e2e206a014,0x3e28200a014,0x1dc4ea744a4f,0x1e3e22000039,0x1e3e22066039,0x20000000066,0x20000000069,0x68],[0x1e84206a016,0x1ee4200a016,0x2840068016,0x2e40008016],[0x3e2e206a017,0x3e28200a017,0x15c260c64029,0x13c260c04029,0x1fc02ec00063,0x2000000006b,0x15e260068029,0x13e260008029,0x1fe000000063,0x1c1c2ec0006b],[0x3e260000031,0x3e260066031,0x3e2e2e6400f,0x3e282e0400f,0x3e000000062,0x2000000005a,0x2000006605a,0x20000000066,0x1fe02ec00063],[0x3e260000032,0x3e260066032,0x5e4ee02207,0x5e4ee62407,0x3e000000063,0x15c042e6402b,0x13c042e0402b,0x1fe000000063],[0xaed88ce018,0xc8d88ce018,0xae62ea4018,0xc862ea4018,0x67],[0x3e260000033,0x3e260066033,0x3e000000064,0x20000000051,0x20000066051,0x2000000006f,0x15e28208a01a,0x13e2e208a01a,0x68],[0x3e260000034,0x3e260066034,0x3e84206a019,0x3ee4200a019,0x1dcee2ea402c,0x1dc882ea402c,0x1dc2ea6e484f,0x20000000069,0x6b,0x6f],[0x3e260000035,0x3e260066035,0x3e84206a01a,0x3ee4200a01a,0x1dc4ea744a4f,0x22842e6401a,0x22e42e0401a,0x1c1c2ec0006b],[0x63e260000036,0x63e260066036,0x63e2e206a01b,0x63e28200a01b,0x63e000000065,0x620000000052,0x620000066052,0x62000000006d,0x620000000071,0x60000000005b,0x60000006605b,0x600000000061,0x60000000006a,0x60000000006e,0x600000000072,0x6c,0x70],[0x3e262000000,0x3e262066000,0x3e260000037,0x3e260066037,0x24260000037,0x24260066037],[0x3e262000007,0x3e262066007,0x3e26000000c,0x3e26006600c,0x2046200003c,0x2046206603c,0x1fc624000066,0x1dc626000066],[0x3e262000008,0x3e262066008,0x15c260c6402a,0x13c260c0402a,0x1e3e22000069,0x1c1e22000069,0x15e26006802a,0x13e26000802a,0x1e3c2ec00069,0x1c1c2ec00069],[0x3e2e2080006,0x3e282086006,0x3e26000003a,0x3e26006603a,0x20000000053,0x20000066053,0x1bc026000068,0x1e3c2ec00069]]
private def rL4 : List (List ℕ) := [[0x63e262000009,0x63e262066009,0x63e26000003b,0x63e26006603b,0x620000000054,0x620000066054,0x1dbbe2400006a,0x1fbbe2600006a,0x60000000005c,0x60000006605c,0x600000000074,0x600000000075,0x600000000077,0x602200000077,0xea6e4850,0x76],[0x15dc620a000a,0x13dc620a600a,0x3e26000003d,0x3e26006603d,0x3e222000068,0x22222000068,0x1be26000003d,0x1be26006603d,0x1be224000068,0x1a2238000068],[0x63e26200000d,0x63e26206600d,0x63e26000003e,0x63e26006603e,0x63e200000061,0x63e22200006a,0x63e00000004c,0x63e00006604c,0x5e0ea6ea659,0x63e000000074,0x63e022000075,0x622200000061,0x62222200006a,0x7be26000003e,0x7be26006603e,0x7be22400006a,0x7be026000075,0x7a223800006a,0x79],[0x63e26000003f,0x63e26006603f,0x63e22200006c,0x63e00000004d,0x63e00006604d,0x5e0ea6ea650,0x63e0ea6e4850,0x63e022000076,0x62222200006c,0x165e262e6402d,0x105e262e0402d,0x3e3800000071,0x24220ee0006e,0x1fff800000071,0x163e26206a02d,0x103e26200a02d,0x3e3e0ee00071,0x22220000006e,0x1fffe0ee00071],[0x3e262000040,0x3e262066040,0x3e260000040,0x3e260066040,0x3e0ea6e484f,0x3e0ea6c4a4f,0x2220000006f,0x2222200006f,0xa200080049,0xc200086049,0x1be224000068,0x19e204000068],[0x63e262000041,0x63e262066041,0x63e260000041,0x63e260066041,0x63e80008004a,0x63ee0008604a,0x3bbe2400006a,0x39be0400006a,0x622200000071,0x622222000071,0x3fa80008004a,0x3fae0008604a,0x7be22400006a,0x79e20400006a,0x1c5e00000007c,0x3e3e00000071,0x3e3e22000071,0x7c],[0x63e262000042,0x63e262066042,0x63e260000042,0x63e260066042,0x63e200000061,0x63e222000061,0x63e80008004b,0x63ee0008604b,0x63e00000005f,0x63e000000077,0x63e022000077,0x622200000072,0x622222000072,0x600000000055,0x600000066055,0x1c43c0000007c,0x3e3e0ee00071,0x3e3e2ec00071],[0x63e262000043,0x63e262066043,0x63e260000043,0x63e260066043,0x63e20000006d,0x63e22200006d,0x63e000000047,0x63e000066047,0x62220000006d,0x62222200006d,0x60000000005d,0x60000006605d,0x7be026000075,0x79e006000075,0x22220ee0006e,0x22222ec0006e],[0x63e262000044,0x63e262066044,0x63e260000044,0x63e260066044,0x63e20000006e,0x63e22200006e,0x63e000000048,0x63e000066048,0x63e000000074,0x63e022000074,0x62220000006e,0x62222200006e,0x600000000056,0x600000066056,0x22220000006e,0x22222200006e],[0x63e262000045,0x63e262066045,0x63e260000045,0x63e260066045,0x63e200000070,0x63e222000070,0x63e0ea6e4850,0x63e0ea6c4a50,0x622200000070,0x622222000070,0x600000000057,0x600000066057,0x60000000007c,0x7c1c0000007c,0x163e00006c04b,0x103e00000c04b,0x79,0x22000079],[0x263e262000046,0x263e262066046,0x263e260000046,0x263e260066046,0x263e200000073,0x263e222000073,0x263e00000004e,0x263e00006604e,0x263e000000060,0x263e000000078,0x263e022000078,0x2622200000073,0x2622222000073,0x2600000000058,0x2600000066058,0x260000000007d,0x260000000007f,0x27c1c0000007d,0x200000000005e,0x200000006605e,0x200000000007a,0x200002200007a,0x200000000007e,0x2000000000080,0x21c1c0000007e,0x7b,0x2200007b,0x81],[],[0x3e200000000,0x3e200000083,0x1c20c6c0600,0x1ee2e40683,0x181ee2a40683,0x141c22a20083],[0x1e0a0008216,0x1e4a4228216,0x2216,0x404222216],[0x1e4a222e216,0xee02216,0x62c4c46211],[0x1c000040405,0x3e000000085,0x3e660000085,0x20000000083,0x18001a222228,0x22806e4422c,0x20000000086,0x20660000086,0x2217,0x1fe4c8c86233,0x1fe4c8ae6233],[0x1e406222216,0x1e842e44216,0x2406222216,0x2842e44216],[0x3e2e00e0005,0x3e200000085,0x3e8aecaa233,0x1e241a222219,0x15c262e44229,0x15c4a482821a,0x1e27a0002234,0x140da4cc4253,0x88],[0x3e2e00e0006,0x3e200000086,0x15c238c44206,0x1c20c6c0686,0x1e27882c4234,0x15c4a4c2c21a,0x1e27aee02234,0x19e8c4c4c21a],[0x1c200040405,0x181ee2a40683,0x18001a22222b,0x15c204e4422a,0x1fe66ee02232,0x180ba4c02253,0x184ba4802253],[0x19e21a222228,0x15c218e44228,0x1fc66c6c4232,0x1fe660002232],[0x63e200000009,0x63e200000087,0x23a20c6c0609,0x23a20c6c0687,0x4000c6c423f,0x620000000089,0x62000000008b,0x624040000089,0x600000000084,0x1a0001c22222d,0x1640018e4422d,0x60000000008a,0x60000000008c,0x60404000008a,0x223f,0x22000c6c0689,0x22000c6c068b,0x22404c6c0689],[],[0x200244202,0x8e],[0x3ce60c0004,0x1e2a2e04204,0x3ce2e44216,0x1e66e6c048f,0x8f,0x4224222216],[0x1c24604203,0x1e26000008f,0x5c24604203,0x1e66000008f,0x626200008f,0x666600008f],[0x1c1c3a600605,0x3e260000090,0x3e20000000a,0x3e200000083,0x1c20c6c060c,0x1ea638160088,0x1c5c3a600605,0x3e660000090,0x26262000090,0x1ea660160088,0x26666000090,0x1c1c22222217,0x91,0x1c5c26222217],[0x63e26000000d,0x63e260000084,0x63e260000092,0x5e26c6c060d,0x5e26c6c0692,0x621c0000000d,0x621c00000084,0x621c00000092,0x41c0c6c060d,0x41c0c6c0692,0x63e66000000d,0x63e660000084,0x63e660000092,0x5e66c6c060d,0x5e66c6c0692,0x62000000000d,0x620000000084,0x620000000092,0x4000c6c060d,0x4000c6c0692,0x1a5e26c6e0692,0x1a41c0c680692,0x1a5e66c6a0692,0x1a4000c740692,0x163e2600e0092,0x1621c00080092,0x163e6600a0092,0x1620000140092],[0x624222215],[0x3ce2e44216,0x262e542438,0xa222811,0x94]]
private def rL5 : List (List ℕ) := [[0x1c0c6c0611,0x3c0e6c0411],[0x8e],[0x1c0ce40610,0x1e00004041c,0x1e000000097,0x8f,0x2e4e2413],[0x3e260000012,0x1ffe0c6c0612,0x1c00004041d,0x3e000000095,0x1c66e6c0498,0x20000000090,0x1c422e562439,0x1a3ee84a4839,0x20000000096,0x1e5e6ce40696,0x1a3c4e40281d,0x98,0x1fe66c6c0695],[],[0x404222215],[0x3ce0c44216,0x1e00000009a,0xc42281f,0x9b],[0x1e66000009a,0x66c6c069a],[0x1c000040420,0x3e00000009c,0x3e66000009c,0x1ca626160088,0x1e240e56243c,0x228084a483c,0x2000000009d,0x2066000009d,0xc422820,0x1fe00c6c069c,0x1fe66c6c069c],[0x1e200000013,0x1e2a0008216,0x1e0284e6616,0x1e0c84e6813,0x862e4429b,0x220000009b],[0x818e44218,0x1c0c6c0613,0x1e02226261f,0x26e8544838,0xee40410,0x2e4e249a,0x264000009b],[0x2e4e249a,0x402e4a249a],[0x1c6c6c0616,0x5c6c6c0616,0x66004041c,0x862e4429b,0x4866e4429b],[0x1c04c6c0629,0x1c1ee8544839,0x3e200000014,0x20818e4422c,0x1c20c6c062a,0x2080854483c,0x1c00c6c0629,0x1c5ee8544839,0x20000040423,0x2000000009f,0x200000000a1,0x2404000009f,0xa0,0xa2,0x40400000a0],[0x200000015,0x200002215],[0x1e200000016,0x1e200002216,0x1e20c42281f,0x3c0ae02611,0x1e00e40281c,0xa4],[0x1e26a222811,0x1e66a222811,0xee62421],[0x1c1d8040261d,0x1c1fae40281d,0x3e200000017,0x3e200002217,0x1c20c4c2620,0x3e20c422820,0x1c5d8040261d,0x1c5fae40281d,0x20000062422,0x200000000a5,0x200000000a6,0x240400000a5,0xee62422,0xee000a5,0xee000a6,0x404ee000a5],[0x1e20c42281f,0x6eb8a08618,0x1e00ee40497,0x626200008f,0x862e4429b],[0x1e200000018,0x1e4a6228216,0x1e20000009a,0x1e0c84e6813,0xa4],[0x3e200000019,0x3e200000085,0x3e20000009c,0x1c00c6c0633,0x1c00e6c0498,0x26262000090,0x2000000009f,0x200000000a9,0xa5,0xa8,0x19e66e4a24a2],[0x22e8544838,0x7cc6c46211,0x1e64c6c0638,0x1e64c6c069a,0x3c0a002811],[0x1c1ee8544839,0x3e20000001a,0x3e200000086,0x1c20c6c063a,0x3e20000009d,0x1c00c6c0632,0x3e0ce40696,0x240400000a9,0xee000a5,0xab],[0x1e26a222811,0x1e00c6c0694,0x46cc22216,0x2e4e249a],[0x1c1fae40281d,0x1c4c8ca6233,0x1c20c6c0639,0x1c20c6c069c,0x1c00c6c0631,0x1c00c6c0695,0x20000040424,0x200000000ad,0x19c26e4e24a2,0x1c1c22222217,0xa0,0x40400000ab],[0x3e260000095,0x3e660000095,0x1ea660160088,0x18000e56243d,0x200000000a1,0xa6,0xad,0x40400000ad],[0x1c04c6c0635,0x3e260000096,0x3e200000083,0x2080854483c,0x1c00c6c0635,0x3e660000096,0x20000040426,0xee000a6],[0x1c04c6c0634,0x3e260000098,0x3e20c422820,0x1c00c6c0634,0x3e660000098,0x20000040425,0x200000000a8,0x240400000a8,0x91,0x620e482414,0xa2],[0x23a04c6c0636,0x63e260000099,0x63e20000001b,0x63e200000087,0x23a20c6c063b,0x63e20000009e,0x23a00c6c0636,0x63e660000099,0x40000040427,0x6200000000aa,0x6200000000af,0x6240400000aa,0x600000000092,0x38000e50243e,0x6000000000a3,0x6000000000ac,0x6000000000b0,0x6040400000ac,0xa7,0xae,0xb1,0x40400000ae],[0x1c0ee46210,0x1c0ee40410,0x1c0ce40610,0x1e660000021,0x1e00004621c,0x1e00004041c,0x1e00024061c,0x1e668000821,0xee46210,0xee40410,0xce40610]]
private def rL6 : List (List ℕ) := [[0x3e260000022,0x3e260046223,0x3e260040423,0x3e260240623,0x3e268000822,0x21c00000022,0x21c00046223,0x21c00040423,0x21c00240623,0x21c08000822,0x3e660000022,0x3e660046223,0x3e660040423,0x3e660240623,0x3e668000822,0x20000000022,0x20000046223,0x20000040423,0x20000240623,0x20008000822,0xb3,0x1fe6600000b3,0x40400000b3,0x1e27a00000b3],[0x1e268000821,0x6ab8808218,0x6eb8808618,0x5c4c6c42a4,0x1e66c062821,0x6aa4808218,0x6ea4808618,0x404c6c42a4],[0x3e268000822,0x21c00000024,0x1fe7882c4234,0x1fe7882c0634,0x21c082c42a5,0x3e660000025,0x1c00c6c4232,0x3e660040426,0x1c00c6c0632,0x3e6682c42a6,0x20000000024,0x1e27882c4234,0x1e27882c0634,0x200082c42a5,0x624b3,0xb5],[0x63e260000027,0x5e26c6c423f,0x5e260040427,0x5e26c6c063f,0x5e26c6c42a7,0x621c00000027,0x41c0c6c423f,0x41c00040427,0x41c0c6c063f,0x41c0c6c42a7,0x63e660000027,0x5e66c6c423f,0x5e660040427,0x5e66c6c063f,0x5e66c6c42a7,0x620000000027,0x4000c6c423f,0x40000040427,0x4000c6c063f,0x4000c6c42a7,0x6000000000b4,0x6000000000b6,0x7fe6600000b6,0x6040400000b6,0x7e27a00000b6,0x624b4,0x404b6,0x1fe6600404b6,0x40400404b6,0x1e27a00404b6],[0x1ffe00000019,0x1fe41a222219,0x21c0c6c06a0,0x3e66000002b,0x19e67a22222b,0x19e66e56243d,0x3e66c6c063d,0x3e66c6c06a2,0x1e3e00000019,0x1e241a222219,0x2000c6c06a0,0xee624b3,0x181c0e4824a0,0x19e66e4a24a2,0x18000e5424a0],[0x63e26000002d,0x1a3e27c22222d,0x19e26e50243e,0x5e26c6c063e,0x5e26c6c06a3,0x621c0000002d,0x1a21c1c22222d,0x181c0e50243e,0x41c0c6c063e,0x41c0c6c06a3,0x63e66000002d,0x1a3e67c22222d,0x19e66e50243e,0x5e66c6c063e,0x5e66c6c06a3,0x62000000002d,0x1a2001c22222d,0x18000e50243e,0x4000c6c063e,0x4000c6c06a3,0x6000000000b8,0x7fe6600000b8,0x6040400000b8,0x7e27a00000b8,0xee624b4,0x19e26e4e24a3,0x181c0e4824a3,0x19e66e4a24a3,0x18000e5424a3],[0x3e260040424,0x21c0c422824,0x19eb82a02253,0x3e6600000ad,0x3e66c6c0640,0x3e66c6c06a8,0x20000000040,0x140d84cc4253,0x200000000a8,0x2000c6c06ad,0x1463a2080090,0x181c0e4824a0,0x15e2684e48a0],[0x3e260040426,0x1c200000040,0x15c4b882821a,0x21c000000a9,0x25c4c6c06ab,0x19fee4c40683,0x19e66e56243d,0x2bc684e4814,0x1dc200000040,0x15c4a482821a,0x200000000a9,0x2404c6c06ab,0x404c4c26b5],[0x3e260040425,0x21c00000088,0x19c7ae4a24a2,0x15c3a84e48a2,0x3e66c422825,0x20000000088,0x19c66e4a24a2,0x15c2684e48a2,0x88,0x19e66e4a24a2,0x15e2684e48a2],[0x5e260040427,0x621c00000041,0x621c00000089,0x621c000000aa,0x41c0c6c06ae,0x63e660000043,0x63e66000008b,0x63e6600000af,0x5e66c6c0645,0x5e66c6c06b1,0x620000000041,0x620000000089,0x6200000000aa,0x4000c6c06ae,0x1a5e26c6e0692,0x6000000000b8,0x75e2684e48a3,0x6000000000bb,0xc4228b6,0xba,0xbc,0x1c1c000000ba],[0x63e260000084,0x19e26e50243e,0x75e26856483e,0x621c00000042,0x621c0000008a,0x621c000000ac,0x41c0c6c0642,0x41c0c6c06ac,0x63e660000044,0x63e66000008c,0x63e6600000b0,0x5e66c6c0644,0x5e66c6c06b0,0x620000000042,0x62000000008a,0x6200000000ac,0x4000c6c0642,0x4000c6c06ac,0x6000000000b6,0x6040400000bb,0xc4c26b6,0x404c6c06bb],[0x263e260000046,0x263e26000008d,0x263e2600000b2,0x667e26c6c0646,0x667e26c6c06b2,0x2621c00000046,0x2621c0000008d,0x2621c000000b2,0x6661c0c6c0646,0x6661c0c6c06b2,0x263e660000046,0x263e66000008d,0x263e6600000b2,0x667e66c6c0646,0x667e66c6c06b2,0x2620000000046,0x262000000008d,0x26200000000b2,0x666000c6c0646,0x666000c6c06b2,0x26000000000b7,0x26000000000bd,0x27fe6600000bd,0x26040400000bd,0x27e27a00000bd,0x2000000000093,0x20000000000b9,0x1040001ae442b9,0x20000000000be,0x21fe6600000be,0x20040400000be,0x21e27a00000be,0x660000c4c26b7,0x660000c6c06bd,0x67fe66c6c06bd,0x660404c6c06bd,0x67e27ac6c06bd],[0x3e262000083,0x1be27a422428,0x3e260000083,0x19e27a422428,0x1fe80016224f,0x3ec0eea6253,0x3ec2eca6253,0x1de80016224f,0x3ec0ee86253,0x3ec2ec86253,0x426ee02214,0x626ec02214],[0x1e3c2e362239,0x5e4ee02207,0x3ec0eea6253,0x3ee2e4420a,0x3ea62e0225a,0x1bcceeeae23d,0x1e3c2ec02239,0x15ec0eeae253],[0x1be27a422428,0x1ee4e40683,0x46e36223c,0x1be26c422828,0x46ec0223c],[0x1bfee4840683,0x1be26e36223d,0x19fee4840683,0x19e26e36223d,0x1bcceef4c23d,0x19cceed4c23d,0x1bcceee8c23d,0x19cceec8c23d,0x1be26ee0223d,0x19e26ec0223d],[0x63e262000084,0x1be26e30223e,0x63e260000084,0x19e26e30223e,0x41cea6ea661,0x63e2000000c1,0x63e2220000c1,0x63e000000048,0x63e0000000c0,0x5e0ea6ea674,0x63e0000000c2,0x63e0220000c2,0x400ea6ea661,0x6222000000c1,0x6222220000c1,0x6000000000c3,0x1be26ee0223e,0x19e26ec0223e,0x163e0000a00c0],[0x1ca200a210,0x1ca206a410,0x1e0aec0a21f,0x1e0aec6a41f,0x3cc82e081f,0x3cc82c0a1f,0xccc40810,0xcce40a10],[],[0x1c0c6c0611,0x1cc82c0a1f,0x1e0a200a216,0x1e0a206a416,0x1e0000000c6,0x42c46c62a4],[0x1c0ce40610,0x1e2cce40a10,0x1e022002213,0x1e022062413,0x1e408000cc6,0x2ec02213,0x2ec62413,0x4c8c00cc6],[0x5cc828081f,0x1e0000000c6,0x42c424081f,0x408000cc6],[0x1cc82c0a1f,0x42cca40811,0x4c8c00cc6],[0x1e2cce40a10,0x1e0e2e44218,0x1e082e44418,0xa08a00821,0x42c46c62a4],[0x1ffe0c6c0612,0x3e2000000c5,0x1c0a200a219,0x1c0a206a419,0x3e0000000c9,0x20c0ee86253,0x20c0ee80453,0x1fcc6c4e485a,0x200000000c7,0x200000000ca,0x1be2c4240824,0xc8,0xcb],[0x3e262000083,0x3e262066083,0x20878e4422c,0x20e78e4442c,0x3e406240626,0x1cc4c4e485a,0x3e2220000c7,0x3e404240626,0x1cc6c4e485a,0x3e0220000c7,0x20862e4422c,0x20e62e4442c,0x242240000c7,0x240260000c7,0x86262800b5,0x86242a00b5],[0x3e260002217,0x3e260062417,0x1bfe26240624,0x1bdcc6240824,0x3e2220000c8,0x1bfe24240624,0x1bdcc4240824,0x3e0220000c8,0x24260002214,0x24260062414,0x24228000cc7,0x24028000ec7,0x426ee02214,0x426ee62414,0x42c8e00cc7,0x40c8e00ec7],[0x1e6a622e216,0x1e6a642e416,0x1e4a622e216,0x1e4a642e416,0x5cc828081f,0x7cc8280a1f,0x66c6a462a4,0x44c6a462a4],[0x3e262000085,0x3e262066085,0x3e260000085,0x3e260066085,0x1c0ea6ea664,0x3e0000000c9,0x3e0220000c9,0x242240000c7,0x262040000c7,0x200000000cf,0x4228000cc7,0x6208000cc7,0xc00000ccf],[0x5cc6a46211,0x5cc6a40411,0x7cc6a46211,0x7cc6a40411,0x1ea08800821,0x1ea28800a21,0x5ccca40811,0x7ccca40a11]]
private def rL7 : List (List ℕ) := [[0x3e262000086,0x3e262066086,0x3e260000086,0x3e260066086,0x1cc4c4e485a,0x1cc4c4c4a5a,0x1c0ea6ea663,0x3e0000000ca,0x3e0220000ca,0x222000000cf,0x42c8e00cc7,0x62c8c00cc7,0xd1],[0x1c6c8aa6233,0x1c6c8aa0433,0x1c4c8aa6233,0x1c4c8aa0433,0x1bdcc6240824,0x19dcc6240a24,0x1c0ea6ea662,0x3e0000000cb,0x3e0220000cb,0x20000046249,0x20000040449,0x22c00000ecf,0x86262800b5,0x84062800b5,0x22000000d1],[0x63e262000087,0x63e262066087,0x63e260000087,0x63e260066087,0x23a2ea6ea665,0x63e2000000cc,0x63e2220000cc,0x23a0ea6ea665,0x63e0000000cc,0x63e0220000cc,0x4000004624a,0x4000004044a,0x6200000000d0,0x6222000000d0,0x6000000000c0,0x6000000660c0,0x6000000000cd,0x6000220000cd,0x6000000000d2,0x6022000000d2,0xce,0x220000ce,0xd3,0x22000000d3],[0x1e6682c0616,0x1eaaa2eacc6,0xe60c0409b],[0x1e282e04018,0x1e0c82c0a13,0x228c6e4838,0x222206249b],[0x3e2e206a019,0x1c2a206a419,0x1c00c6c0617,0x1c0ee6ea2c8,0x1c1e882e4839,0x2002206609f,0x200000000d5,0x200000000d6,0x1c1c8c6e4839,0x2206249f,0x404d5,0x404d6],[0x1e2682c4216,0x40e68629a,0x44c82a0c94],[0x1c26c6c4217,0x20e682e483c,0x204620660a1,0x200000000d8,0x222000000d8,0xe6c6e483c,0x4620624a1,0x404d8,0x22000404d8],[0x4aa760e218,0x6aa760e218,0x1c882e4838,0x1c882c4a38,0x1e08c6ea667,0x44c8340c94,0x66c8340c94,0x8c6e4838,0x8c6c4a38],[0x1882e4234,0x1882c4234,0x1ffe882e4839,0x1ffe882c4a39,0x3e000000049,0x3e882ea669,0x3e0000000d8,0x3e0220000d8,0x1fc0ea6ea663,0x222000000d6,0x222220000d6,0x1be2600624a0,0x19e2620624a0,0xda],[0x1c04c6e4232,0x1c04c6c4232,0x1e882ea66b,0x3e2000000d5,0x3e2220000d5,0x3ee682e483c,0x3ee682c4a3c,0x1c1e882ea66b,0x222000000d5,0x222220000d5,0x1be2600624a2,0x19e2620624a2],[0x5e26c6e423f,0x5e26c6c423f,0x41cea6ea66c,0x63e2000000d7,0x63e2220000d7,0x63e00000004a,0x5e00004044a,0x5e0ea6ea676,0x63e0000000d9,0x63e0220000d9,0x400ea6ea66c,0x6222000000d7,0x6222220000d7,0x7be2600660a3,0x79e2620660a3,0x6000000000db,0x6000000000dc,0x7c1c000000db,0x1be2600624a3,0x19e2620624a3,0x404db,0x404dc,0x1c1c000404db],[0x1c84e44416,0xbca40688a4,0x66a222816,0xe6000809b,0x66ca68c4a4],[0x1e26006608f,0x1e66c6c0613,0x1e0ea6ea6c6,0x44c6a66097],[0x3c26422416,0x1e0cc6c0a16,0x66ca68c4a4],[0x3e260066090,0x3e2e206a01a,0x3ec0eea0453,0x1c00c6c0614,0x1c0ea6ea6c7,0x200000000de,0x1a24da6a62a8,0x1be04a222829,0x2ec6249f,0xdf,0xe0],[0x3e262066083,0x47a22222c,0x1ec038166088,0x1e66da6862a9,0x1c66da6a62a9,0x1be26a22282a,0x46ec624a1,0xc20000e0e0,0xc00000c0e0],[0x1e666222213,0x5c4406608f,0x1e466222213,0x7c4406608f,0x1e66a222813,0x1e46a222a13,0xea6ea667,0x44c4866097,0x66c4866097],[0x67a222219,0x25c44066090,0x47a222219,0x27c44066090,0x3e800080049,0x66da6862a9,0x44da6862a9,0x200ea6ea668,0x1a04da6862a8,0x1806da6862a8,0x1be26ee624a0,0x19e26ec624a0,0xe3,0x1fec00000ccf],[0x1bdc44222229,0x1ffe04422417,0x19dc44222229,0x1ffe24422417,0x1bc3aa222829,0x19c3aa222a29,0x1c8846ea666,0x2dc0000e0e0,0x2dc2200e0e0,0x200ea6ea666,0x222000000e0,0x222220000e0,0xcc00086ecf,0x1e2c000010cf],[0x1be27a22222b,0xc042166088,0x19e27a22222b,0xc040166088,0x3e2000000de,0x3e2220000de,0x222000000de,0x222220000de,0x1be26ee624a2,0x19e26ec624a2,0xcc00086ecf,0x1ccc00146ecf],[0x1bdc6622222a,0x3e262066091,0x19dc6622222a,0x3e260066091,0x21cea6ea669,0x3e2000000df,0x3e2220000df,0x1bdc6a22282a,0x19dc6a222a2a,0x200ea6ea669,0x222000000df,0x222220000df,0xe3,0x1c1c000000e3],[0x183e27c22222d,0x63e262066092,0x1a3e27c22222d,0x63e260066092,0x41cea6ea66a,0x63e2000000e1,0x63e2220000e1,0x63e00000004b,0x63e0000660c0,0x5e0ea6ea675,0x63e0000000e2,0x63e0220000e2,0x400ea6ea66a,0x6222000000e1,0x6222220000e1,0x6000000000e4,0x6000000000e6,0x7c1c000000e4,0x1be26ee624a3,0x19e26ec624a3,0xe5,0xe7,0x1c1c000000e5],[0x1e260066094,0x1e282e44418,0x1e02c422a18,0x66ca68c4a4,0xc8a00aeaa4],[0x3e260066095,0x1c2a206a419,0x1c0ea6ea6cb,0x1bcceeeae23d,0x200000000de,0x222ea6ea6e0,0x66c42281a,0x22ea62aad6,0xe9],[0x3e260066096,0x3ec0eea0453,0x1c66c6c061a,0x1c0ea6ea6ca,0x20000002251,0x200000000d5,0x22ea6ea6d6],[0x1e260066097,0x44c6a66097,0xaea48c8697],[0x3e260066098,0x1c66c6c0619,0x1c0ea6ea6c9,0x15c042e4422b,0x200000404d5,0x200000000ec,0x15ec0eeae253,0xdf,0x140eb80888a8],[0x63e260066099,0x63e2e206a01b,0x63e2000000cc,0x23a00c6c061b,0x23a0ea6ea6cc,0x40000002252,0x6200000000d7,0x6200000000ea,0x422ea6ea6ed,0x6000000000c1,0x6000000000e1,0x2422ea6ea6c1,0x2422ea6ea6e1,0x6000000000eb,0x2422ea6ea6eb,0x22ea6e4852,0x2222ea6ea6d7,0xed,0x2222ea6ea6ea],[0x3e262066085,0x3e8aeaaa233,0x3e26006609c,0x1e66da6862a9,0x262ea6ee6e0,0x15cc820aacad,0xea6e4853,0xea62aad8,0x1be2ea6ce6de]]
private def rL8 : List (List ℕ) := [[0x3e262066086,0x1c26c6c0686,0x3e26006609d,0x200000000d8,0x15cc8208aead,0xea6ea6d8,0x1bea2c680ead],[0x63e262066087,0x23a26c6c0687,0x63e26006609e,0x40000002254,0x6200000000d9,0x6200000000ef,0x6222000000ef,0x6000000000c2,0x6000000000e2,0x2400ea6ea6c2,0x2400ea6ea6e2,0x6000000000f0,0x6022000000f0,0xea6e4854,0x2200ea6ea6d9,0x2200ea6ea6ef,0x2222ea6ea6ef],[0x1ffe04422417,0x87ae44219,0x3e2600660a0,0x286382800b5,0xbe0a6ce614,0xc8ba08aaa9,0x200ea6ea65a,0x15ca084ae83d,0x200ea6c86de,0x862e44219,0x1be2600660a0,0xc8a208aea9,0x1a00ea6d26de],[0x15fe04820083,0x3e262066091,0x15e27ae4422b,0x3e2600660a2,0x1c40c4a262c,0x15eeba0aaaa8,0x1dc40c4a262c,0x142eba0aaaa8,0x15e262e4422b,0x1be2600660a2,0x15eea20aaca8,0x142ea20ab0a8],[0x63e262000084,0x63e262066092,0x165e27ae4422d,0x63e2600660a3,0x41cea6ea65b,0x41cea6ea6c1,0x41cea6c86e1,0x63e00000004c,0x63e0000000cd,0x5e0ea6ea65c,0x5e0ea6ea6c2,0x5e0ea6c86e2,0x400ea6ea65b,0x400ea6ea6c1,0x400ea6c86e1,0x165e262e4422d,0x7be2600660a3,0x1841cea6ce6e1,0x185e0ea6cc6e2,0x18400ea6d26e1,0xf2,0xf3,0x1c1c000000f2],[0x180002234,0x3e2600660a5,0x3eee2e8402c,0x25c28000cc7,0x3e0ea6e4853,0x3e0ea6288d8,0x200ea6ea651,0x1bc04c42282b,0x200ea6288d5,0x1be26ee624a0,0x14ee58aea6e9],[0x1c04ee02232,0x3e2600660a6,0x3e64c42281a,0x21cea6288d6,0x25c60062414,0x2264c42281a,0x200ea6288d6,0x1be26ee0223d,0x1be26ee624a2],[0x63e26000223f,0x63e2600660a7,0x41cea6ea652,0x621cea6e4852,0x41cea6c86d7,0x63e00000004d,0x63e0000000ce,0x5e0ea6ea654,0x63e0ea6e4854,0x5e0ea6c86d9,0x400ea6ea652,0x6200ea6e4852,0x400ea6c86d7,0x7be26000223e,0x7be2600624a3,0x6000000000f5,0x6000000000f6,0x7c1c000000f5,0x1be26ee0223e,0x1be26ee624a3,0xee000f5,0xee000f6,0x1c1c0ee000f5],[0x15ed86ae4253,0x3e2620660a8,0x15ed86ac4253,0x3e2600660a8,0x3e0ea6e4853,0x3e0ea6c4a53,0x200ea6ea66f,0x222000000ec,0x222220000ec,0xe3,0x15eea20aaca8,0x15eea00a8ca8],[0x15c6a762e21a,0x3e2620660a9,0x15c4a762e21a,0x3e2600660a9,0x2bc00080049,0x3e0000000cf,0x15cc8214acad,0x15cc80148cad,0x1bcae84ae853,0x19cae84aea53,0x14ee58aea6e9,0x14ee58ac86e9],[0x63e262000089,0x63e2620660aa,0x63e260000089,0x63e2600660aa,0x63e80008004a,0x63e0000000d0,0x63e0000000ef,0x63e0220000ef,0x400ea6ea670,0x400ea6ea6ed,0x400ea6c86ed,0x6000000000e4,0x1841cea6ce6e1,0x1a41cea6ee6e1,0x6000000000f9,0xf5,0x220000f5,0xf8,0x16222000720e6],[0x1bc8c6a5221a,0x3e2620660ab,0x19c8c6a5221a,0x3e2600660ab,0x15ca084b283d,0x15ca284b2a3d,0x3e0000000d1,0x15c0986ea668,0x1bca2c6810ad,0x19ca0c6810ad,0x200ea6e4851,0x200ea6c4a51,0xda],[0x63e26200008a,0x63e2620660ac,0x63e26000008a,0x63e2600660ac,0x41cea6ea6c1,0x41cea6c86c1,0x63e80008004b,0x63e0000000d2,0x5e0ea6ea677,0x63e0000000f0,0x63e0220000f0,0x400ea6ea66e,0x400ea6ea6eb,0x400ea6c86eb,0x6000000000db,0x7c1c000000f9,0xee000f5,0x2ec000f5,0xfb],[0x5e26c6e0689,0x63e2620660ae,0x5e26c6c0689,0x63e2600660ae,0x621cea6e4852,0x621cea6c4a52,0x63e0000000d3,0x35d8846ea66a,0x5e0ea6ea6ef,0x5e0ea6c86ef,0x400ea6ea66d,0x400ea6ea6ea,0x400ea6c86ea,0x600000002255,0x6000000404db,0x32ac0010eef9,0x165e20006e0e6,0xe5,0xf2,0x220000f2,0x1c1c000000fb],[0x63e26200008b,0x63e2620660af,0x63e26000008b,0x63e2600660af,0x63e2000000ea,0x63e2220000ea,0x5e00004044a,0x6222000000ea,0x6222220000ea,0x6000000000c3,0x6000000000e6,0x185e0ea6cc6e2,0x1a5e0ea6ec6e2,0xf6,0x220000f6,0x32ac0016eef9,0x1f2ac00172ef9],[0x63e26200008c,0x63e2620660b0,0x63e26000008c,0x63e2600660b0,0x41cea6ea672,0x63e2000000eb,0x63e2220000eb,0x63e0000660c0,0x5e0ea6ea6c2,0x5e0ea6c86c2,0x400ea6ea672,0x6222000000eb,0x6222220000eb,0x600000002257,0x6000000000dc,0xee000f6,0x2ec000f6],[0x5e26c6e068b,0x63e2620660b1,0x5e26c6c068b,0x63e2600660b1,0x41cea6ea671,0x63e2000000ed,0x63e2220000ed,0x63e0ea6e4854,0x63e0ea6c4a54,0x400ea6ea671,0x6222000000ed,0x6222220000ed,0x600000002256,0x6000000404dc,0x6000000000f8,0x7c1c000000f8,0x163e0000a00c0,0xe7,0xf3,0x220000f3],[0x263e26200008d,0x263e2620660b2,0x263e26000008d,0x263e2600660b2,0x6661cea6ea673,0x263e2000000ee,0x263e2220000ee,0x263e00000004e,0x263e0000000d4,0x667e0ea6ea678,0x263e0000000f1,0x263e0220000f1,0x66600ea6ea673,0x26222000000ee,0x26222220000ee,0x400000002258,0x26000000000dd,0x26000000000fa,0x26000000000fe,0x27c1c000000fa,0x20000000000c4,0x20000000000e8,0x20000000000f4,0x20000220000f4,0x20000000000fc,0x20000000000ff,0x21c1c000000fc,0xf7,0x220000f7,0xfd,0x100,0x1c1c000000fd],[0x3e2620660b5,0x3e2600660b5,0x15dc484e483d,0x15dc484c4a3d,0x1c0000660da,0x3e0ea6ea66f,0x1a85856000e9,0x1887856000e9,0x15c04a6e483d,0x15c04a6c4a3d,0x660da,0x1fe0ea6ea66f,0x1a84456000e9,0x1886456000e9],[0x63e2620660b6,0x63e2600660b6,0x75dc484e483e,0x75dc484c4a3e,0x61c000000055,0x61c0000660db,0x2238e84ea671,0x61c0e84ea6f5,0x61c0e84c86f5,0x622200000056,0x622200002257,0x6222000660dc,0x400ea6ea66e,0x6222e84ea6f6,0x6222e84c86f6,0x600000000055,0x6000000660db,0x3e38e84ea671,0x6000e84ea6f5,0x6000e84c86f5,0x163e262e640b8,0x163e260c640b8,0x102],[0x263e2620660b7,0x263e2600660b7,0x263e200000058,0x43e200002258,0x263e2000660dd,0x43e2ea6ea67b,0x43e2ea6ea6f7,0x43e2ea6c86f7,0x261c000000058,0x41c000002258,0x261c0000660dd,0x41c0ea6ea67b,0x41c0ea6ea6f7,0x41c0ea6c86f7,0x2622200000058,0x422200002258,0x26222000660dd,0x4222ea6ea67b,0x4222ea6ea6f7,0x4222ea6c86f7,0x2600000000058,0x400000002258,0x26000000660dd,0x4000ea6ea67b,0x4000ea6ea6f7,0x4000ea6c86f7,0x1043e262e442b9,0x1043e260c442b9,0x2000000000103,0x2222200000103,0x21c1c00000103,0x23e3e00000103,0x1063e262e640b9,0x1063e260c640b9,0x2303,0x222200002303,0x1c1c00002303,0x3e3e00002303],[0x185dc4c680692,0x63e2620660b8,0x1a5dc4c680692,0x63e2600660b8,0x23a80008004a,0x61c0000660e4,0x61c0ea6ea6f2,0x61c0ea6c86f2,0x62220000005d,0x6222000000c3,0x6222000660e6,0x6222ea6ea679,0x6222ea6ea6f3,0x6222ea6c86f3,0x3fa80008004a,0x6000000660e4,0x6000ea6ea6f2,0x6000ea6c86f2,0x163e26206a0b8,0x163e2600680b8,0x161c00006c0e4,0x16222000720e6,0x16000000700e4],[0x263e262000093,0x263e2620660b9,0x263e260000093,0x263e2600660b9,0x263e20000005e,0x263e2000000c4,0x263e2000660e8,0x43e2ea6ea67a,0x43e2ea6ea6f4,0x43e2ea6c86f4,0x261c00000005e,0x261c0000000c4,0x261c0000660e8,0x41c0ea6ea67a,0x41c0ea6ea6f4,0x41c0ea6c86f4,0x262220000005e,0x26222000000c4,0x26222000660e8,0x4222ea6ea67a,0x4222ea6ea6f4,0x4222ea6c86f4,0x260000000005e,0x26000000000c4,0x26000000660e8,0x4000ea6ea67a,0x4000ea6ea6f4,0x4000ea6c86f4,0x2000000000105,0x2222200000105,0x21c1c00000105,0x23e3e00000105,0x1063e26206a0b9,0x1063e2600680b9,0x1063e20006e0e8,0x1061c00006c0e8,0x106222000720e8,0x106000000700e8],[0x63e2620000ba,0x63e2620660ba,0x63e2600000ba,0x63e2600660ba,0x63e200002255,0x63e200062455,0x61c0ea6e4855,0x61c0ea6c4a55,0x12ac0010ccf9,0x14cc0010ccf9,0x6222ea6ea67c,0x6222ea6ea6f8,0x6222ea6c86f8,0x60000000007c,0x6000000000f8,0x6000000660f8,0x384aea70eef9,0x3a6aea70eef9,0x161c00006c0e4,0x101c00000c0e4,0x183e2ea6ce6e4,0x1a3e2ea6ee6e4],[0x63e2620000bb,0x63e2620660bb,0x63e2600000bb,0x63e2600660bb,0x63e200002257,0x63e200062457,0x5e00000007c,0x61c0000000f9,0x61c0000660f9,0x7ddcea6ea6fb,0x7ddcea6c86fb,0x6222000000c3,0x6222000660c3,0x185c2ea68a6c0,0x1a5c2ea6886c0,0x1c5e00000007c,0x6000000000f9,0x6000000660f9,0x7c1cea6ea6fb,0x7c1cea6c86fb,0x1c1cea6ea702,0x1c1cea6c8702],[0x63e2620000bc,0x63e2620660bc,0x63e2600000bc,0x63e2600660bc,0x63e200002256,0x63e200062456,0x1643e000720e6,0x1043e000120e6,0x185feea6ce6e6,0x1a5feea6ee6e6,0x6222ea6e4856,0x6222ea6c4a56,0x16422000720e6,0x10422000120e6,0x185e2ea6ce6e6,0x1a5e2ea6ee6e6,0x16222000720e6,0x10222000120e6,0x183e2ea6ce6e6,0x1a3e2ea6ee6e6],[0x263e2620000bd,0x263e2620660bd,0x263e2600000bd,0x263e2600660bd,0x43e200002258,0x43e200062458,0x261c00000007d,0x261c0000000fa,0x261c0000660fa,0x41c0ea6ea6fd,0x41c0ea6c86fd,0x262220000007f,0x26222000000fe,0x26222000660fe,0x4222ea6ea681,0x4222ea6ea700,0x4222ea6c8700,0x260000000007d,0x26000000000fa,0x26000000660fa,0x4000ea6ea6fd,0x4000ea6c86fd,0x2000000000105,0x2000000066105,0x1e43e2ea6ce6e8,0x1c43e2ea6ee6e8,0x2000000000108,0xea6e4903,0xea6c4b03,0x107,0x109,0x1c1c000000107],[0x263e2620000be,0x263e2620660be,0x263e2600000be,0x263e2600660be,0x263e2000000c4,0x263e2000660c4,0x43e2ea6ea6c4,0x43e2ea6c86c4,0x261c00000007e,0x261c0000000fc,0x261c0000660fc,0x41c0ea6ea67e,0x41c0ea6ea6fc,0x41c0ea6c86fc,0x2622200000080,0x26222000000ff,0x26222000660ff,0x4222ea6ea680,0x4222ea6ea6ff,0x4222ea6c86ff,0x260000000007e,0x26000000000fc,0x26000000660fc,0x4000ea6ea67e,0x4000ea6ea6fc,0x4000ea6c86fc,0x2000000000103,0x2000000066103,0x21c1c00000108,0xea6ea703,0xea6c8703,0x1c1cea6ea708],[0xe263e2620000bf,0xe263e2620660bf,0xe263e2600000bf,0xe263e2600660bf,0xe263e200000082,0xe263e200000101,0xe263e200066101,0x22a3e2ea6ea682,0x22a3e2ea6ea701,0x22a3e2ea6c8701,0xe261c000000082,0xe261c000000101,0xe261c000066101,0x22a1c0ea6ea682,0x22a1c0ea6ea701,0x22a1c0ea6c8701,0xe2622200000082,0xe2622200000101,0xe2622200066101,0x22a222ea6ea682,0x22a222ea6ea701,0x22a222ea6c8701,0xe2600000000082,0xe2600000000101,0xe2600000066101,0x22a000ea6ea682,0x22a000ea6ea701,0x22a000ea6c8701,0xe2000000000104,0xe2000000066104,0xe200000000010a,0xe222220000010a,0xe21c1c0000010a,0xe23e3e0000010a,0xe0000000000106,0xe0000000066106,0x2c0000ea6ea706,0x2c0000ea6c8706,0xe000000000010b,0xe022220000010b,0xe01c1c0000010b,0xe03e3e0000010b,0x220000ea6ea704,0x220000ea6c8704,0x220000ea6ea70a,0x222222ea6ea70a,0x221c1cea6ea70a,0x223e3eea6ea70a]]
private def rL : List (List ℕ) := rL0 ++ rL1 ++ rL2 ++ rL3 ++ rL4 ++ rL5 ++ rL6 ++ rL7 ++ rL8

private def checkMerges (L : Pairs) (idx : ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | (i, j) :: rest, rs =>
    match pairMask (L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))) with
    | none => checkMerges L idx rest rs
    | some m => match rs with
      | [] => false
      | r :: rs' =>
        let ci := r % 512
        ci < idx &&
          pairMask ((decE 15 (eL.getD ci 0)).map (relabel (decodeX (r / 512)))) == some m &&
          checkMerges L idx rest rs'

private theorem checkMerges_sound (L : Pairs) (idx : ℕ) (ps : List (ℕ × ℕ)) (rs : List ℕ)
    (ok : checkMerges L idx ps rs = true) {i j m : ℕ} (hmem : (i, j) ∈ ps)
    (hm : pairMask (L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))) = some m) :
    ∃ ci wx, ci < idx ∧
      (L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))).Perm
        ((decE 15 (eL.getD ci 0)).map (relabel (decodeX wx))) := by
  induction ps generalizing rs with
  | nil => cases hmem
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [checkMerges] at ok
    cases hpm : pairMask (L.map (relabel (merge (Fin.ofNat 15 a) (Fin.ofNat 15 b)))) with
    | none =>
      simp only [hpm] at ok
      rcases List.mem_cons.mp hmem with h | h
      · cases h; rw [hm] at hpm; cases hpm
      · exact ih rs ok h
    | some m' =>
      simp only [hpm] at ok
      cases rs with
      | nil => simp at ok
      | cons r rs' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
        rcases List.mem_cons.mp hmem with h | h
        · cases h
          rw [hm] at hpm; cases hpm
          exact ⟨r % 512, r / 512, ok.1.1, pairMask_perm hm ok.1.2⟩
        · exact ih rs' ok.2 h

private def checkIdx (idx : ℕ) : Bool :=
  let E := decE 15 (eL.getD idx 0)
  let k := maxV E + 1
  (parseRPN (pL.getD idx []) []).check 3 E && decide (k ≤ 15) &&
    checkMerges E idx (mergePairs k) (rL.getD idx [])

set_option maxHeartbeats 0 in
private theorem ok0 : ∀ i : Fin 34, checkIdx (8 * i.val) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok1 : ∀ i : Fin 34, checkIdx (8 * i.val + 1) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok2 : ∀ i : Fin 34, checkIdx (8 * i.val + 2) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok3 : ∀ i : Fin 34, checkIdx (8 * i.val + 3) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok4 : ∀ i : Fin 34, checkIdx (8 * i.val + 4) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok5 : ∀ i : Fin 33, checkIdx (8 * i.val + 5) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok6 : ∀ i : Fin 33, checkIdx (8 * i.val + 6) = true := by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok7 : ∀ i : Fin 33, checkIdx (8 * i.val + 7) = true := by
  intro i; fin_cases i <;> decide +kernel

private theorem allOk (idx : ℕ) (h : idx < 269) : checkIdx idx = true := by
  match hmod : idx % 8 with
  | 0 =>
    have e : 8 * (idx / 8) = idx := by omega
    rw [← e]; exact ok0 ⟨idx / 8, by omega⟩
  | 1 =>
    have e : 8 * (idx / 8) + 1 = idx := by omega
    rw [← e]; exact ok1 ⟨idx / 8, by omega⟩
  | 2 =>
    have e : 8 * (idx / 8) + 2 = idx := by omega
    rw [← e]; exact ok2 ⟨idx / 8, by omega⟩
  | 3 =>
    have e : 8 * (idx / 8) + 3 = idx := by omega
    rw [← e]; exact ok3 ⟨idx / 8, by omega⟩
  | 4 =>
    have e : 8 * (idx / 8) + 4 = idx := by omega
    rw [← e]; exact ok4 ⟨idx / 8, by omega⟩
  | 5 =>
    have e : 8 * (idx / 8) + 5 = idx := by omega
    rw [← e]; exact ok5 ⟨idx / 8, by omega⟩
  | 6 =>
    have e : 8 * (idx / 8) + 6 = idx := by omega
    rw [← e]; exact ok6 ⟨idx / 8, by omega⟩
  | 7 =>
    have e : 8 * (idx / 8) + 7 = idx := by omega
    rw [← e]; exact ok7 ⟨idx / 8, by omega⟩
  | _ + 8 => omega

private theorem closeCore (E : Pairs) (t : Plan) (cert : t.check 3 E = true)
    (k : ℕ) (hk : k ≤ 15) (bound : E.all (fun p => p.1.val < k && p.2.val < k) = true)
    (idx : ℕ) (rs : List ℕ) (hmok : checkMerges E idx (mergePairs k) rs = true)
    (ih : ∀ c < idx, Closed 3 (decE 15 (eL.getD c 0))) : Closed 3 E := by
  intro f simple n em P M hm full
  let g (i : Fin k) := f (i.castLE hk)
  by_cases inj : Function.Injective g
  · obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hk) g (Fin.castLE_injective hk) inj
    have rep : rename (graph E) f = rename (graph E) σ := by
      apply Multiset.map_congr rfl
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (show e ∈ E.map ed from he)
      have b := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bound p hp)
      change s(f p.1, f p.2) = s(σ p.1, σ p.2)
      exact congrArg₂ (fun a b : W => s(a, b))
        (hσ ⟨p.1.val, of_decide_eq_true b.1⟩).symm (hσ ⟨p.2.val, of_decide_eq_true b.2⟩).symm
    rw [rep] at full
    exact t.sound 3 E cert (σ.toEmbedding.trans em) P M hm
      (by
        rw [rename, Multiset.map_map] at full
        convert full using 3
        rename_i e _
        induction e using Sym2.ind with
        | h x y => rfl)
  · have pair : ∃ i j : Fin k, i < j ∧ g i = g j := by
      simp only [Function.Injective] at inj
      push Not at inj
      obtain ⟨i, j, eq, ne⟩ := inj
      rcases lt_or_gt_of_ne ne with h | h
      · exact ⟨i, j, h, eq⟩
      · exact ⟨j, i, h, eq.symm⟩
    obtain ⟨i, j, hij, h⟩ := pair
    let F := rename (graph E) (merge (i.castLE hk) (j.castLE hk))
    have same : rename F f = rename (graph E) f := by
      dsimp only [F]; rw [rename_twice]
      congr 1; funext x
      by_cases e : x = j.castLE hk
      · subst x; simpa [merge, g] using h
      · simp [merge, e]
    have hs : Simple F := by
      have s := same.symm ▸ simple
      exact ⟨s.1.of_map _, fun e he d => s.2 _ (Multiset.mem_map_of_mem _ he) d.map⟩
    have hcast (a : Fin k) : Fin.ofNat 15 a.val = a.castLE hk :=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hk))
    let Q := E.map (relabel (merge (Fin.ofNat 15 i.val) (Fin.ofNat 15 j.val)))
    have ge : graph Q = F := by simp only [Q, hcast, F]; exact graph_map ..
    have hsQ : Simple (graph Q) := ge.symm ▸ hs
    obtain ⟨m, hpm⟩ := pairMask_of_simple Q (List.Nodup.of_map ed hsQ.1)
      (fun p hp => hsQ.2 (ed p) (List.mem_map_of_mem hp))
    obtain ⟨ci, wx, hci, hperm⟩ := checkMerges_sound E idx (mergePairs k) rs hmok
      (mem_mergePairs j.isLt hij) hpm
    have e : F = rename (graph (decE 15 (eL.getD ci 0))) (decodeX wx) := by
      rw [← ge, rename, ← graph_map]
      exact Quot.sound (hperm.map _)
    rw [e, rename_twice] at same
    rw [← same] at simple full
    exact ih ci hci _ simple em P M hm full

private theorem allClosed (n : ℕ) (hn : n < 269) : Closed 3 (decE 15 (eL.getD n 0)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hok := allOk n hn
    simp only [checkIdx, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact closeCore _ _ hok.1.1 _ hok.1.2 (bound_maxV _) n _ hok.2 (fun c hc => ih c hc (Nat.lt_trans hc hn))

private theorem rootEq :
    decE 15 (eL.getD 268 0) = [(0,1),(0,2),(0,3),(0,12),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11),(11,12)] := by
  decide +kernel

end BHP.FiveGame.Packed
open BHP.FiveGame.Packed

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 :=
  have h : BHP.FiveGame.Closed 3 [(0,1),(0,2),(0,3),(0,12),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11),(11,12)] :=
    rootEq ▸ allClosed 268 (by decide)
  h
