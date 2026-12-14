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

theorem endpoint_pairing (bound : ∀ v, G.degree v ≤ 2) :
    ∃ partner : {v // G.degree v = 1} → {v // G.degree v = 1},
      Function.Involutive partner ∧ ∀ x, partner x ≠ x ∧
        ∃ p : G.Walk x.val (partner x).val, p.IsPath := by
  classical
  let mate (x : {v // G.degree v = 1}) := (unique_other_end G bound x.val x.property).exists.choose
  have spec (x : {v // G.degree v = 1}) :
      mate x ≠ x.val ∧ G.Reachable x.val (mate x) ∧ G.degree (mate x) = 1 :=
    (unique_other_end G bound x.val x.property).exists.choose_spec
  let partner (x : {v // G.degree v = 1}) : {v // G.degree v = 1} := ⟨mate x, (spec x).2.2⟩
  refine ⟨partner, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    exact (unique_other_end G bound (partner x).val (partner x).property).unique
      (spec (partner x)) ⟨(spec x).1.symm, (spec x).2.1.symm, x.property⟩
  · intro x
    exact ⟨fun e => (spec x).1 (congrArg Subtype.val e), (spec x).2.1.exists_isPath⟩

theorem toggle_component [DecidableEq V] (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃ y : V, y ≠ x ∧ ∃ selected : Finset V, ∀ v,
      Odd ((G.neighborFinset v).filter (· ∈ selected)).card ↔ v = x ∨ v = y := by
  classical
  obtain ⟨y, ⟨hy, hxy, hy1⟩, unique⟩ := unique_other_end G bound x hx
  let selected := Finset.univ.filter (G.Reachable x)
  refine ⟨y, hy, selected, ?_⟩
  intro v
  by_cases hr : G.Reachable x v
  · have hf : (G.neighborFinset v).filter (· ∈ selected) = G.neighborFinset v := by
      apply Finset.filter_true_of_mem
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.trans ((G.mem_neighborFinset v w).mp hw).reachable⟩
    rw [hf, G.card_neighborFinset_eq_degree]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hv : v = x
      · exact Or.inl hv
      · have := bound v
        exact Or.inr (unique v ⟨hv, hr, by omega⟩)
    · rintro (rfl | rfl) <;> simp [*]
  · have hf : (G.neighborFinset v).filter (· ∈ selected) = ∅ := by
      apply Finset.filter_false_of_mem
      intro w hw hw'
      have hreach := (Finset.mem_filter.mp hw').2
      exact hr (hreach.trans ((G.mem_neighborFinset v w).mp hw).symm.reachable)
    have hvx : v ≠ x := by rintro rfl; exact hr Reachable.rfl
    have hvy : v ≠ y := by rintro rfl; exact hr hxy
    simp [hf, hvx, hvy]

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

theorem switch_leave_avoiding {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x E = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + E.map (edgeSwap u v {w,z}) = allEdges V := by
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
  obtain ⟨w,hw,z,hz,ne,hi,Q,lQ,hQ⟩ := packing_switch_avoiding hne P pack O F cut sep
    (fun x hx => (diff x).mp (odd x hx))
  exact ⟨w,hw,z,hz,ne,(diff z).mpr hi,Q,lQ,by rw [hQ,← Multiset.map_add,full,full_swap]⟩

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

theorem embedded_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (full : covered P + (E.map (Sym2.map f) + D) = allEdges W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family W,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) = allEdges W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', hl, hf⟩ := switch_leave (fun e => hne (f.injective e)) P _ full (f w)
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
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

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

def nodupW : List W → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && nodupW xs

private theorem nodupW_sound : ∀ {xs : List W}, nodupW xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupW, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodupW_sound h.2⟩

def good (p : Five) := nodupW (p.root :: p.tail) && (p.tail.length == 4)
def draw (ps : List Five) := ps.flatMap fun p => pathPairs p.root p.tail p.root

private theorem realize_words {V : Type*} (f : W ↪ V) (ps : List Five) (ok : ps.all good = true) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = replicate ps.length 5 ∧
      covered Q = (graph (draw ps)).map (Sym2.map f) := by
  induction ps with
  | nil => exact ⟨0,by simp,by simp [covered,draw,graph]⟩
  | cons p ps ih =>
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ndb, sizeb⟩ := Bool.and_eq_true_iff.mp valid
    have nd := nodupW_sound ndb
    have size : p.tail.length = 4 := beq_iff_eq.mp sizeb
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

def Plan.check (m : ℕ) (E : Pairs) : Plan → Bool
  | .finish ps => (ps.length == m) && ps.all good && E.isPerm (draw ps)
  | .switch a b w next => a != b && one E a b w &&
      (List.finRange 15).all fun z => z == w || !(one E a b z) ||
        (next z).check m (E.map (switchPair a b w z))

theorem Plan.sound (m : ℕ) (p : Plan) (E : Pairs) (ok : p.check m E = true) : Wins m (graph E) := by
  intro n f P M hm full
  induction p generalizing E P M with
  | finish ps =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at ok
    obtain ⟨⟨len,valid⟩,perm⟩ := ok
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
def decode (j code : ℕ) (x : W) : W := ⟨((code / 16 ^ x.val + (if x.val < j then x.val else x.val + 1)) % 16) % 15,Nat.mod_lt _ (by decide)⟩

private theorem rename_twice (E : Multiset (Sym2 W)) (f g : W → W) :
    rename (rename E f) g = rename E (g ∘ f) := by
  simp only [rename,Multiset.map_map,Function.comp_def,Sym2.map_map]

def nodupP : Pairs → Bool
  | [] => true
  | p :: ps => !(ps.any (· == p)) && nodupP ps

private theorem nodupP_of : ∀ {L : Pairs}, L.Nodup → nodupP L = true
  | [], _ => rfl
  | p :: ps, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    simp only [nodupP, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    exact ⟨fun q hq heq => h1 (heq ▸ hq), nodupP_of h2⟩

def simpleTest (L : Pairs) := L.all (fun p => p.1 != p.2) && nodupP L

private theorem simpleTest_of (L : Pairs) (h : Simple (graph L)) : simpleTest L = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,nodupP_of (List.Nodup.of_map ed h.1)⟩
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
      | some (child,w) => Q.isPerm (child.val.map (relabel (decode j w)))

theorem close {m} (L : Pairs) (t : Plan) (cert : t.check m L = true)
    (k : ℕ) (hk : k ≤ 15) (bound : L.all (fun p => p.1.val < k && p.2.val < k) = true)
    (row : Row m) (ok : verifyRow L k row = true) : Closed m L := by
  intro f simple n em P M hm full
  let g (i : Fin k) := f (i.castLE hk)
  by_cases inj : Function.Injective g
  · obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hk) g (Fin.castLE_injective hk) inj
    have rep : rename (graph L) f = rename (graph L) σ := by
      apply Multiset.map_congr rfl
      intro e he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (show e ∈ L.map ed from he)
      have b := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bound p hp)
      change s(f p.1,f p.2) = s(σ p.1,σ p.2)
      exact congrArg₂ (fun a b : W => s(a,b))
        (hσ ⟨p.1.val,of_decide_eq_true b.1⟩).symm (hσ ⟨p.2.val,of_decide_eq_true b.2⟩).symm
    rw [rep] at full
    exact t.sound m L cert (σ.toEmbedding.trans em) P M hm
      (by
        rw [rename,Multiset.map_map] at full
        convert full using 3
        rename_i e _
        induction e using Sym2.ind with
        | h x y => rfl)
  · have pair : ∃ i j : Fin k, i < j ∧ g i = g j := by
      simp only [Function.Injective] at inj
      push Not at inj
      obtain ⟨i,j,eq,ne⟩ := inj
      rcases lt_or_gt_of_ne ne with h|h
      · exact ⟨i,j,h,eq⟩
      · exact ⟨j,i,h,eq.symm⟩
    obtain ⟨i,j,hij,h⟩ := pair
    let F := rename (graph L) (merge (i.castLE hk) (j.castLE hk))
    have same : rename F f = rename (graph L) f := by
      dsimp only [F]; rw [rename_twice]
      congr 1
      funext x
      by_cases e : x = j.castLE hk
      · subst x; simpa [merge,g] using h
      · simp [merge,e]
    have hs : Simple F := by
      have s := same.symm ▸ simple
      exact ⟨s.1.of_map _,fun e he d => s.2 _ (Multiset.mem_map_of_mem _ he) d.map⟩
    have hj := List.all_eq_true.mp ok j.val (List.mem_range.mpr j.isLt)
    have hit := List.all_eq_true.mp hj i.val (List.mem_range.mpr hij)
    have hcast (a : Fin k) : Fin.ofNat 15 a.val = a.castLE hk := Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hk))
    simp only [hcast] at hit
    let Q := L.map (relabel (merge (i.castLE hk) (j.castLE hk)))
    have ge : graph Q = F := graph_map .. 
    have valid := simpleTest_of Q (ge.symm ▸ hs)
    change (!simpleTest Q || _) = true at hit
    simp only [valid,Bool.not_true,Bool.false_or] at hit
    cases hrow : row (15*j.val+i.val) with
    | none => simp [hrow] at hit
    | some p =>
      obtain ⟨child,w⟩ := p
      simp only [hrow] at hit
      have e : F = rename (graph child.val) (decode j.val w) := by
        rw [← ge,rename,← graph_map]
        exact Quot.sound ((List.isPerm_iff.mp hit).map _)
      rw [e,rename_twice] at same
      rw [← same] at simple full
      exact child.property _ simple em P M hm full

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

namespace BHP.FiveGame.Packed
private def word (v : ℕ) : Five :=
  ⟨Fin.ofNat 15 (v/65536%16), [Fin.ofNat 15 (v/4096%16),Fin.ofNat 15 (v/256%16),Fin.ofNat 15 (v/16%16),Fin.ofNat 15 (v%16)]⟩
private def f (v : ℕ) := Plan.finish [word (v / 1099511627776), word (v / 1048576 % 1048576), word (v % 1048576)]
private def f2 (v : ℕ) := Plan.finish [word (v / 1048576), word (v % 1048576)]
private def s (h : ℕ) (cs : List (ℕ × Plan)) :=
  Plan.switch (Fin.ofNat 15 (h/256)) (Fin.ofNat 15 (h/16%16)) (Fin.ofNat 15 (h%16))
    (fun z => (cs.lookup z.val).getD (.finish []))
private def g (h : ℕ) (cs : List ℕ) :=
  Plan.switch (Fin.ofNat 15 (h/256)) (Fin.ofNat 15 (h/16%16)) (Fin.ofNat 15 (h%16))
    (fun z => match cs.find? (fun v => v / 1152921504606846976 == z.val) with
      | some v => f (v % 1152921504606846976)
      | none => .finish [])
private def unEAux (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Pairs
  | 0, _, _, _ => []
  | _ + 1, _, _, 0 => []
  | f + 1, a, b, bm =>
    if b < k then
      let rest := unEAux k f a (b + 1) (bm / 2)
      if bm % 2 == 1 then (Fin.ofNat 15 a, Fin.ofNat 15 b) :: rest else rest
    else unEAux k f (a + 1) (a + 2) bm
private def unE (k bm : ℕ) : Pairs := unEAux k 120 0 1 bm
private def lk (rows : List (Cert 3 × List ℕ)) (idx : ℕ) : Option (Cert 3 × ℕ) :=
  rows.findSome? fun (c, ks) => ks.findSome? fun k => if k % 256 == idx then some (c, k / 256) else none
private def ck (k bm : ℕ) (t : Plan) (rows : List (Cert 3 × List ℕ))
    (ok : let E := unE k bm; (decide (k ≤ 15) && E.all (fun p => p.1.val < k && p.2.val < k) &&
      t.check 3 E && verifyRow E k (lk rows)) = true := by decide +kernel) : Cert 3 :=
  ⟨unE k bm, by
    dsimp only at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact close (unE k bm) t ok.1.2 k ok.1.1.1 ok.1.1.2 (lk rows) ok.2⟩
private def c69 := ck 9 0x1267f87 (g 0x123 [0x4012430251816237,0x7012730251814326,0x8015280214316237]) []
private def c70 := ck 9 0x4c02019ff (g 0x31 [0x2032150431607568,0x5021340351607568,0x6021340361507568,0x7021340375605168,0x8021340386506157]) []
private def c47 := ck 10 0x10180100937f (g 0x36 [0x1021340365705189,0x2012340365705189,0x5015340218903657,0x7015630218904375,0x9018930215704365]) [(c69,[0x903f221f17b,0x903e222f17c]),(c70,[0x7e,0xf10000007f])]
private def c131 := ck 10 0x380101837f (s 0x32 [(1,g 0x162 [0x18570326504319,0x3036570432605819,0x5031570432605819,0x8032650431906857,0x9031850432607569]),(5,f 0x18560321904357),(6,f 0x12340365705819),(7,f 0x12340375605819),(9,g 0x24 [0x5018560325712439,0x6018570326512439,0x7018560327512439])]) [(c69,[0xb03d22ff37b,0xa03d22ff47c])]
private def c239 := ck 10 0x3380100037f (s 0x13 [(4,g 0x381 [0x4014850218607569,0x5014350218607569,0x6014360218507569]),(5,f 0x15690213406857),(6,f 0x16570213405869),(7,f 0x17560213405869),(9,f 0x19650213406857)]) [(c70,[0x79,0xf107a,0xee2207b,0xee1307c])]
private def c304 := ck 11 0x5007000800067f (s 0x13 [(4,s 0x360 [(1,f 0x1657021430589a),(4,g 0x160 [0x202657031460589a,0x302146036570589a,0x502146031570589a]),(5,f 0x1357021430589a)]),(5,g 0x381 [0x401856021570489a,0x50189a0215604357,0x901856021570439a]),(6,f 0x1657021340589a),(7,f 0x1756021340589a),(10,g 0x590 [0x601a960213407589,0x701a970213406589,0xa01a560213407589])]) [(c47,[0x79,0xf107a,0xee2207b,0xee1307c]),(c131,[0x88,0xf1089,0xee2208a,0xee1308b]),(c239,[0x8d,0xf10000008e])]
private def c12 := ck 8 0x1046ff7 (f 0x12430231506147) []
private def c166 := ck 7 0x4afff (f 0x12340251305416) []
private def c82 := ck 8 0x1062fbf (f 0x12740231503416) [(c166,[0x6e,0xf1000006f])]
private def c2 := ck 8 0x404aff7 (f 0x12570231503416) [(c166,[0x6d])]
private def c7 := ck 9 0x800289fb7 (f 0x12780231503416) [(c12,[0x6d]),(c82,[0x7c]),(c2,[0x6e,0xf1000006f])]
private def c18 := ck 9 0x1f807b7 (f 0x14350213603728) [(c12,[0xe1ff37c])]
private def c92 := ck 9 0x1381fb7 (f 0x13720341506128) [(c82,[0xf10007c]),(c2,[0xd003006e,0xfd004006f])]
private def c4 := ck 9 0x405e013e7 (g 0x140 [0x2024360316804537,0x5021340351607368,0x6021340354607368]) [(c2,[0xff203e,0xff204d,0xb1c114207c,0xb1c024207d])]
private def c51 := ck 10 0x10004f008767 (g 0x340 [0x1014360218904537,0x6013460218904537,0x7013470218904536]) [(c7,[0xff203e,0xff204d]),(c18,[0xc211ed2037c,0xb211ed3037d]),(c92,[0xa11111f208b,0xa11102f208c]),(c4,[0x7e,0xf10000007f])]
private def c132 := ck 8 0x805e3df (f 0x12340241305267) []
private def c52 := ck 8 0xa0cc3df (f 0x12430256704135) [(c166,[0xf10005b,0xe1ff305e])]
private def c8 := ck 8 0x614c3df (f 0x12570241304365) []
private def c115 := ck 9 0xa00a3079f (f 0x13420367804125) [(c2,[0xd2d202006a,0xd2d20f306d]),(c132,[0x5c]),(c12,[0xe20f1ff26b]),(c52,[0x5f]),(c8,[0x6e])]
private def c19 := ck 8 0x4c4a3f7 (f 0x12570234503146) []
private def c60 := ck 9 0x3402287d7 (f 0x13250214307658) [(c2,[0x5b,0xe0205d]),(c132,[0xff2ff2004f]),(c19,[0x5e]),(c8,[0xf10006d]),(c52,[0xf10007c])]
private def c109 := ck 8 0xa8463f7 (g 0x14 [0x5012340246703156,0x6012340246503167,0x7012340246503176]) []
private def c96 := ck 9 0x640308777 (g 0x14 [0x5012340286703156,0x6012340286503167,0x7012340286503176]) [(c8,[0xf10ff2004f,0xd21ff2006d]),(c12,[0xe0ff45e]),(c109,[0x7c])]
private def c133 := ck 9 0xa4ce0019f (g 0x132 [0x4014530236405678,0x5015430236405678,0x6016430235405678]) [(c132,[0xd11f205b,0xc110205c]),(c109,[0xbd222206a,0xcc222206b])]
private def c61 := ck 9 0x64d60019f (g 0x13 [0x4014680213534567,0x5015680213435467,0x8018640213534567]) [(c12,[0xf1df22f15b,0xf1cf22f25c]),(c19,[0xa2c221306a,0x92d221306b])]
private def c93 := ck 9 0xc4d60013f (g 0x13 [0x4013450214635687,0x5013460215435687,0x6013450216435687]) [(c8,[0xa2c131306a,0xb1c1043079,0x92d131306b,0xa1d104307a])]
private def c134 := ck 10 0x1408cb00031f (g 0x132 [0x4014650235403789,0x5015640234503789,0x7017890234503564]) [(c115,[0xd10f305b,0xc100305c]),(c60,[0x912c221306a,0x812d221306b]),(c96,[0xe2bd2213079,0xe2cc221307a]),(c4,[0xd2fddd5247c,0xd2eddd5257d]),(c133,[0x6f]),(c61,[0x7e]),(c93,[0x8d])]
private def c273 := ck 7 0x19e1ff (f 0x12560264304135) []
private def c0 := ck 8 0x50d83bf (f 0x13520347504126) [(c273,[0x6f])]
private def c71 := ck 9 0x82126073f (g 0x32 [0x5012340352613784,0x6012340362513784,0x7013250348704126]) [(c12,[0xff26b,0xf1ff27a]),(c0,[0x6e,0xf10007d,0xf1000006f,0xf1f10007e])]
private def c14 := ck 9 0x453807af (f 0x13720345604128) [(c12,[0xf10f1ff24d]),(c19,[0xd11f206e]),(c0,[0xdfe3307d,0xd21000006f])]
private def c62 := ck 9 0xb0d60015f (g 0x13 [0x4014350213745876,0x5015340213745876,0x7017340213545876]) [(c0,[0xb210f305b,0xfc200f4079,0xa2100305c,0xfb2000407a])]
private def c41 := ck 10 0x10c0d300025f (g 0x180 [0x2028340359805467,0x3021340359805467,0x9021950346704538]) [(c71,[0xd10f305b,0xc100305c]),(c14,[0x921102f2079,0xa11100f4088,0x8211020207a,0x91110004089]),(c61,[0xe20ff20007e,0xf100000008d]),(c62,[0x7f,0xe02ff20008e])]
private def c394 := ck 7 0x16d7d7 (f 0x12430261513654) []
private def c72 := ck 8 0x2655797 (f 0x12650241315437) [(c166,[0xfe215d]),(c394,[0x6f])]
private def c135 := ck 9 0xc0b80b9f (f 0x15630213405728) [(c2,[0xc1e32f105c,0xed22f206c]),(c72,[0xf1f16d,0xd10200f17e])]
private def c35 := ck 8 0xacc03f7 (f 0x13450214603567) []
private def c136 := ck 9 0x80f8199f (f 0x15340216305728) [(c0,[0xe2cf20306d,0xe0ee1507e]),(c35,[0xcd02e6106f])]
private def c116 := ck 9 0x45256787 (f 0x13420371812654) [(c2,[0xe1c302004b,0xb110215d]),(c0,[0xe2d11e216e,0xe1f2f1f17e]),(c72,[0x7d,0xf1fd2026f])]
private def c42 := ck 8 0xeec00ef (g 0x13 [0x4013570214634567,0x6013540216734657,0x7013540217634657]) [(c166,[0xb1211004c,0xa1211104d])]
private def c1 := ck 9 0x34e60016f (g 0x132 [0x4014670235403856,0x5015670234603854,0x8018530234604567]) [(c2,[0xfb0402004c,0xfa0402104d]),(c35,[0xf1000079,0xf10f107a]),(c42,[0x7f])]
private def c240 := ck 9 0x38038195f (g 0x132 [0x4015720328504167,0x5016720328504357,0x6015720328504367]) [(c72,[0xc10300f15d,0xd0210ff27b,0xb10310f15e,0xc0211ff27c]),(c42,[0xe11ee2207e])]
private def c11 := ck 10 0xb001c0331f (g 0x351 [0x4016750285403129,0x7016730213405829,0x8016750213403829]) [(c4,[0xf1fffd4026b]),(c135,[0x5d,0xf10005e]),(c136,[0x6c,0xf10006d]),(c116,[0xd0210ff27b,0xc0211ff27c]),(c1,[0xe2c1d22207e]),(c62,[0xfe21ee2208d]),(c240,[0x8e])]
private def c97 := ck 9 0x752007af (f 0x13740214306548) [(c2,[0xe1c30f304d,0xa2c131306f]),(c132,[0xef3ff2006b])]
private def c63 := ck 9 0xd2067b7 (f 0x13450214603718) [(c12,[0xe2d021006e,0xd2d031006f])]
private def c25 := ck 8 0x14d83f7 (f 0x13450214703526) [(c166,[0xe1ff305e])]
private def c137 := ck 9 0x854a00b9f (f 0x13650215403478) [(c82,[0xe2d111006a]),(c52,[0xfe21005c]),(c72,[0xf1f16b,0xb111e2f37e]),(c25,[0xc021f206f])]
private def c21 := ck 9 0x181261f87 (f 0x12580261314375) [(c0,[0xf10f17c,0xeb1f1516f]),(c8,[0xd1e22e117e])]
private def c5 := ck 9 0x41c6013e7 (f 0x13460216803547) [(c2,[0xf103e]),(c19,[0xf104d]),(c25,[0xc102f207d])]
private def c167 := ck 10 0x14180500171f (f 0x15630213405789) [(c92,[0xbf3d3210079]),(c115,[0xfe21005c]),(c14,[0xbe33e21006b]),(c135,[0x7a]),(c97,[0xbe33f20006c]),(c63,[0xb111e2f37b]),(c137,[0x6d]),(c21,[0xd0c051ff37c]),(c5,[0xb2d2220007e]),(c116,[0xad13203f18d])]
private def c168 := ck 9 0xa40e0199f (f 0x15340216305678) [(c35,[0xcd02e6106b,0xee220006d])]
private def c110 := ck 9 0x680e0199f (f 0x15340216305768) [(c19,[0xc2e2f3006b,0xa2c213206d])]
private def c117 := ck 9 0x880661f87 (f 0x15780214313526) [(c0,[0xb000416d,0xf17c,0xeb2f1416f,0xe02f1f17e])]
private def c341 := ck 10 0x14100700331f (f 0x15340216305789) [(c18,[0xbf3d3e14079,0x9f3f30f407b]),(c14,[0xbe33ee1406b,0x9e3300f406d]),(c136,[0x7a,0xee2207c]),(c168,[0x6f]),(c110,[0x7e]),(c117,[0xf1c100ff58d])]
private def c30 := ck 9 0xa8160199f (f 0x16750215304378) [(c2,[0xc2e2e3106b]),(c25,[0xb030f305e])]
private def c118 := ck 10 0x10901300331f (f 0x16750215304389) [(c7,[0xd03d003f179]),(c60,[0xb12e2f3006b]),(c116,[0xd0210ff27a]),(c97,[0xbf23f20005d]),(c137,[0xf10005e]),(c14,[0x9e33f1f406d]),(c110,[0x7e]),(c21,[0xf1c100ff58d]),(c30,[0x7f]),(c135,[0xaf2200f408e])]
private def c6 := ck 9 0x26a200777 (g 0x14 [0x5013840215603467,0x6013840216503467,0x7013840217603465]) [(c109,[0x7a]),(c35,[0x7d,0xe02000007f])]
private def c169 := ck 10 0xb03100331f (g 0x13 [0x4016750213914385,0x6015760213405839,0x9016750213415839]) [(c96,[0xf1df2f3006b]),(c71,[0xef3f1e1107a]),(c63,[0xa121e2f35d]),(c18,[0x9e3f40f406c]),(c21,[0xe0b050ff45e,0xf1c000ff68d]),(c136,[0xee1306d,0xaf2200f408e]),(c6,[0xe2df220007e])]
private def c36 := ck 10 0x11980100331f (g 0x370 [0x4015740216507689,0x5015340216507689,0x6016340215705689]) [(c133,[0xee2206b]),(c1,[0xe2c1d22207a,0xbb1142208e]),(c97,[0xbf23f20005d,0xaf23020005e]),(c168,[0x6c,0xf10006d]),(c6,[0xe2df220007b,0xe2ee220007c])]
private def c37 := ck 10 0x3b00100331f (g 0x370 [0x4015740216705869,0x5015340216705869,0x6016340215705869]) [(c61,[0xdd22206b,0xdd22207a]),(c63,[0xa121e2f35d,0xa121e1f45e]),(c110,[0x6c,0x7b,0xf10006d,0xf10007c])]
private def c53 := ck 10 0x12b00100323f (g 0x31 [0x2032150431657698,0x5021340351657698,0x6021340361557698]) [(c93,[0xdd22206b]),(c62,[0xef30ee2207a,0xfe21ee22089]),(c117,[0xf1c100ff56c,0xf1c1f1ff56d]),(c21,[0xe2c100ff57b,0xf1c000ff68a,0xe2c1f1ff57c,0xf1c0f1ff68b])]
private def c43 := ck 10 0xcb00100331f (s 0x31 [(2,g 0x73 [0x4058791237513476,0x6043160587912375,0x8043150857912376]),(5,f 0x21340357915876),(9,f 0x21340397515876)]) [(c4,[0xf1fffd4026b]),(c61,[0xf10ee2207a]),(c5,[0xb1c3320005d,0xa1d3320005e]),(c18,[0x9e3f40f406c,0x9e3e41f406d]),(c30,[0x7b,0xf10007c])]
private def c119 := ck 11 0x5026000800661f (g 0x370 [0x401574021670589a,0x501534021670589a,0x601634021570589a]) [(c51,[0xcf3cffd64188]),(c134,[0xdd22206b]),(c41,[0xdd330ee2207a]),(c11,[0x89,0x9e22200f409d]),(c167,[0x5d,0xf10005e]),(c341,[0x6c,0xf10006d]),(c118,[0x7b,0xf10007c]),(c169,[0x8a,0xf10008b]),(c36,[0x7e]),(c37,[0x8d]),(c53,[0x9c]),(c43,[0x8e])]
private def c98 := ck 9 0x12667b7 (g 0x42 [0x5014260371812543,0x6014250371812643,0x8014250312617348]) [(c2,[0xe1c302004f,0xd1d302005e,0xe2d003006e,0xd2d004006f])]
private def c94 := ck 10 0x86d300034f (g 0x132 [0x4014530238407649,0x5015430238407649,0x8018430235407649]) [(c97,[0x4c,0xe110000079,0xf104d,0xe1100f107a]),(c98,[0xd10f305b,0xc100305c]),(c4,[0xd1fddd6246e,0xd21ddd3247f])]
private def c149 := ck 10 0x380101e31f (g 0x354 [0x6017540216305819,0x7016540217305819,0x8016540217503819]) [(c63,[0xc12100f15d,0xc21100f16c,0xd11100f17b,0xb12110f15e,0xb21110f16d,0xc11110f17c])]
private def c209 := ck 9 0x2422a5727 (g 0x150 [0x3021430527616538,0x4021830527613456,0x8021430527613856]) [(c82,[0xf1e2d0214e,0xd2f2d0216c]),(c72,[0x4f,0xf1000006d,0xd11100007d,0xdf1300007f])]
private def c26 := ck 9 0x38d6001cf (g 0x13 [0x4014580213734675,0x7017580213435467,0x8018540213734675]) [(c82,[0xe1c302004c,0xe1b302104d]),(c25,[0xb210f305b,0xa2100305c]),(c42,[0x7e])]
private def c170 := ck 10 0x10180148631f (g 0x132 [0x4016520328904175,0x6017520328904365,0x7016520328904375]) [(c137,[0xee2205d,0xee2206c,0xee1305e,0xee1306d]),(c209,[0xf100ff27b,0xf1f1ff27c]),(c26,[0xe11df2207e,0xe02df2207f]),(c240,[0xe11000008d,0xe02000008e])]
private def c120 := ck 9 0xb40602f47 (f 0x15670214313587) [(c0,[0xd03f1f15c,0xfe03f1f17a,0xb211e215e,0xfc211e217c])]
private def c54 := ck 10 0x3801c0631f (g 0x354 [0x6017540216305829,0x7016540217305829,0x8016540217503829]) [(c21,[0xe0d05f1f15d,0xd0e05f1f16c,0xe0c05f2f15e,0xd0d05f2f16d]),(c120,[0xea00007f27b,0xea00f17f27c]),(c62,[0xe1dd32208d,0xe0dd42208e])]
private def c22 := ck 9 0x18d2007b7 (f 0x13450214603758) [(c19,[0x6b]),(c35,[0xf1000006f])]
private def c150 := ck 10 0x10181300631f (f 0x16530217504389) [(c63,[0xd11100f179]),(c120,[0xea00007f27a]),(c14,[0x9f23f2f305e,0x9e33f2f306d]),(c22,[0x903c222207e,0x9f3c322207f]),(c136,[0xc111ee1408d,0xc102ee1408e])]
private def c210 := ck 10 0x383100631f (g 0x62 [0x3016340583912657,0x4016430583912657,0x9016930438512657]) [(c98,[0x903f2210079]),(c209,[0xf100ff27a]),(c92,[0x9f2f42f205d,0x9e3f42f206c]),(c135,[0x9f1050f305e,0x9e2050f306d,0xa02000f508d,0xaf2000f608e])]
private def c9 := ck 10 0x301d3000367 (g 0x132 [0x4014530238607469,0x5015430238607469,0x8018690234603547]) [(c92,[0xc004003d,0xb004103e]),(c22,[0x4c,0xf104d]),(c5,[0x79,0xf107a]),(c26,[0xff2ff20008c]),(c1,[0xc20f300007f])]
private def c183 := ck 11 0x5007000800c61f (g 0x354 [0x601754021630589a,0x701654021730589a,0x801654021750389a]) [(c94,[0x8e331d222079]),(c149,[0x88]),(c170,[0x7a]),(c54,[0x89]),(c167,[0xee2205d,0xee2206c,0xee1305e,0xee1306d]),(c150,[0x7b,0xf10007c]),(c210,[0x8a,0xf10008b]),(c9,[0x8f3b3222208d,0x8e3b3322208e]),(c11,[0x9f13000f509c,0x9e13000f609d])]
private def c184 := ck 10 0x8811298f07 (g 0x461 [0x3016520381912763,0x5016720381912543,0x7016520381912743]) [(c98,[0x5a]),(c69,[0x5b]),(c7,[0xdf1e5d0034e,0xdd2f5d0036c]),(c63,[0xf100ed2035d]),(c116,[0x4f,0xf1000006d,0xd11100007d,0xdf1300007f]),(c120,[0xeaef407005e,0xebf1007007e]),(c71,[0xe02f1f1f18c,0xee2f3f1f18e]),(c209,[0x8d])]
private def c44 := ck 10 0x6a80100331f (g 0x370 [0x4015670216904785,0x6015870216504369,0x8015670216904385]) [(c70,[0x69]),(c26,[0xd21ee2206b]),(c61,[0xdf2207a]),(c7,[0xe02fee3f35d,0xe02eee3f45e]),(c22,[0xb03e220006c,0xa03f220006d]),(c30,[0xf10ee2207b,0xf10ee1307c]),(c1,[0xfbb1152208f])]
private def c101 := ck 11 0x4225000802261f (g 0x370 [0x4015670219a04785,0x6015870219a04365,0x8015670219a04385]) [(c47,[0x69]),(c94,[0x8f231d22206a]),(c41,[0xee220df2205c,0xce330df2207a]),(c170,[0xf106b]),(c118,[0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c150,[0xee2206c,0xee1306d]),(c184,[0x82111003f18a,0x82111f13f18b]),(c44,[0x8d,0xe020000008f]),(c11,[0x9102100f409c,0x9100300f409e]),(c37,[0xf10000008e]),(c54,[0x9110200f409d])]
private def c20 := ck 10 0x485630002e7 (s 0x13 [(6,g 0x230 [0x4016780354712493,0x5016780394712543,0x9016780354712943]),(7,g 0x460 [0x3013540217836749,0x5013940217834765,0x9013540217834769]),(8,g 0x230 [0x4018760354712493,0x5018760394712543,0x9018760354712943])]) [(c98,[0x9110005003d,0x8110005103e]),(c6,[0x4c,0xd1110000088,0xf104d,0xd11100f1089]),(c1,[0xf100005f,0xf1f100007d,0xd11f200008d,0xdf1f400008f])]
private def c185 := ck 11 0x22d000806061f (s 0x31 [(2,g 0x273 [0x1037650431a17859,0x6037850431a12659,0x8037650431a12859]),(5,g 0x721 [0x35670431a17859,0x6026530431a17859,0x8028530431a17659]),(10,g 0xa73 [0x1021340376517859,0x602134037851956a,0x802134037651958a])]) [(c131,[0x69]),(c51,[0xdf2bffd7415b,0xdd3cffd74179]),(c149,[0x6a]),(c11,[0xf105c,0xf1000f107a,0x9111000f509c,0x91f1000f709e]),(c54,[0xf106b,0x9110000f609d]),(c169,[0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c210,[0xee2206c,0xee1306d]),(c184,[0xa2111ee3f38a,0x92111ee3f48b]),(c20,[0xe2ac1322208e])]
private def c211 := ck 10 0x7e80100029f (s 0x13 [(4,s 0x361 [(4,f 0x14650216858769),(5,f 0x14350216858769),(7,g 0x946 [0x1016580219534687,0x3014650216837859,0x5014580216534687]),(8,f 0x14380216558769),(9,g 0x746 [0x1016850217834659,0x3014650216837859,0x8014650216834859])]),(5,f 0x15680213458769),(8,f 0x18650213458769)]) [(c4,[0xea1ffd7415b,0xe91ffd7425c,0xec1ddd7435d,0xeb1ddd7445e]),(c1,[0xab1422206a,0xfbb11522088,0x9c1422206b,0xfac11522089,0xcd1420006c,0xfdd1150008a,0xbe1420006d,0xfce1150008b])]
private def c305 := ck 11 0x3ad000800061f (s 0x13 [(4,s 0x3a0 [(1,f 0x1a650214358769),(4,g 0x1a0 [0x202a650314a58769,0x30214a03a6558769,0x60214a0316558769]),(6,f 0x13650214358769)]),(5,f 0x156a0213458769),(10,f 0x1a650213458769)]) [(c239,[0x69]),(c51,[0xdf2bffd7415b,0xdf2affd7425c,0xdf2dddd7435d,0xdf2cddd7445e]),(c9,[0x8f2b4222206a,0x7f2c4222206b,0xaf2d4220006c,0x9f2e4220006d]),(c43,[0xf100000079,0xf1000f107a,0xf10ee2207b,0xf10ee1307c]),(c44,[0x88,0xf1089,0xee2208a,0xee1308b]),(c211,[0x9e])]
private def c306 := ck 11 0x432d000800043f (s 0x152 [(6,s 0x738 [(0,g 0x690 [0x10195204385076a9,0x50165204385076a9,0x7016a90259704385]),(4,f 0x167402583059a6),(6,f 0x163402583059a6)]),(8,g 0x3a0 [0x4018760256a04a95,0x6018760259a04365,0x9018760256a04395]),(9,g 0x370 [0x4019a60256704785,0x6019a60258704365,0x8019a60256704385])]) [(c11,[0x8f14000f506a,0x8e33100f4079,0x8202100f4088,0x9111000f5097,0x7f140000506b,0x7e331000407a,0x720210004089,0x811100005098,0xaf140ee1506c,0xae331ee1407b,0xa2021ee1408a,0xb1110ee15099,0x9f140ee2506d,0x9e331ee2407c,0x92021ee2408b,0xa1110ee2509a]),(c211,[0xee310000008e,0xe020000009e])]
private def c342 := ck 11 0x4627000800061f (s 0x13 [(4,s 0x391 [(4,g 0x251 [0x60149a0267515879,0x70149a0276515879,0x80149a0287515679]),(7,g 0x745 [0x1017650219a34587,0x6014650219a34587,0x8014850219a34567]),(10,g 0x527 [0x10143a0276515879,0x60143a0278512679,0x80143a0276512879])]),(5,g 0x7a5 [0x1567021345879a,0x60156a021345879a,0x80158a021345679a]),(10,g 0x7a5 [0x101765021345879a,0x601a65021345879a,0x801a85021345679a])]) [(c36,[0x5b,0xf100000079,0xf105c,0xf1000f107a,0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c94,[0x8f231d22206a,0x7f231e22206b,0xaf231f20006c,0x9f231020006d]),(c20,[0xe2ac13222088,0xe2bb13222089,0xe2ce1320008a,0xe2dd1320008b]),(c211,[0xfe210000009c,0xd0210000009e])]
private def c343 := ck 11 0xe2d000800061f (s 0x13 [(4,s 0x361 [(4,g 0x81 [0x20597a1285614678,0x7021670597a14658,0xa021651467858a79]),(5,g 0x528 [0x1014350287a15976,0x3014320597a12876,0x9014350287a12976]),(7,g 0x512 [0x4016520587a34597,0x8016520597a14378,0x9016520587a14379])]),(5,g 0x7a0 [0x6015870213456a79,0x8015670213458a79,0x90156702134587a9]),(10,g 0x7a1 [0x6017850213456a79,0x8017650213458a79,0x90176502134587a9])]) [(c37,[0x5b,0xf100000079,0xf100000088,0xf105c,0xf1000f107a,0xf1000f1089,0xee2205d,0xf10ee2207b,0xf10ee2208a,0xee1305e,0xf10ee1307c,0xf10ee1308b]),(c149,[0x6a,0xf106b,0xee2206c,0xee1306d])]
private def c344 := ck 11 0x4a2d000800045f (s 0x13 [(4,g 0x361 [0x40146502167587a9,0x50143502167587a9,0x70143702165587a9]),(5,f 0x156702134587a9),(7,f 0x176502134587a9)]) [(c53,[0x5b,0xf100000079,0xf105c,0xf1000f107a,0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c54,[0x8210200f4088,0x9110000f6097,0x721020004089,0x811000006098,0xa2102ee1408a,0xb1100ee16099,0x92102ee2408b,0xa1100ee2609a])]
private def c378 := ck 12 0x28109a00040000c1f (s 0x152 [(6,s 0x370 [(4,f 0x167402587059ab),(6,f 0x163402587059ab),(8,g 0x863 [0x10185204367059ab,0x50163402567059ab,0x70163402587059ab])]),(8,s 0x370 [(4,f 0x187402567059ab),(6,g 0x683 [0x10165204387059ab,0x50183402587059ab,0x70183402567059ab]),(8,f 0x183402567059ab)]),(9,g 0x370 [0x4019ab0256704785,0x6019ab0258704365,0x8019ab0256704385])]) [(c304,[0x69]),(c119,[0x5b,0xf100000079,0xf105c,0xf1000f107a,0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c183,[0x6a,0xf106b,0xee2206c,0xee1306d]),(c101,[0x88,0xf1089,0xee2208a,0xee1308b]),(c185,[0x97,0xf1098,0xee22099,0xee1309a]),(c305,[0x9c,0xe020000009e]),(c306,[0xab,0xe02000000ad]),(c342,[0x8e]),(c343,[0x9d]),(c344,[0xac])]
private def c345 := ck 9 0x1e067b7 (f 0x14350213603718) []
private def c83 := ck 10 0x5f018367 (s 0x240 [(1,f 0x14360381904537),(3,f 0x12360381904537),(5,g 0x93 [0x4018360734912539,0x6018340736912539,0x7018340637912539])]) [(c345,[0x3d,0x4c]),(c18,[0xf103e,0xf104d,0xa11110f308b,0xa11100f408c])]
private def c13 := ck 8 0xa0d83f7 (f 0x13560214305267) [(c166,[0xe1ff305e]),(c273,[0x6d])]
private def c3 := ck 9 0x8806607b7 (f 0x14350257803126) [(c2,[0xe2d003006a]),(c52,[0x5e]),(c25,[0x6d]),(c0,[0x7c]),(c13,[0x6f])]
private def c15 := ck 9 0x312607b7 (g 0x42 [0x5014260374812543,0x6014250374812643,0x7014250312607348]) [(c12,[0xf106b]),(c2,[0xe1c30f304f,0xd1d30f305e]),(c25,[0x6e,0xf1000006f])]
private def c16 := ck 9 0x242340777 (g 0x14 [0x5012670283403156,0x6012650283403167,0x7012650283403176]) [(c0,[0xcfe4304f,0xfdfe4306d]),(c82,[0xfe0305e]),(c13,[0x7d,0xe02000007f])]
private def c17 := ck 9 0x40464b1e7 (g 0x240 [0x1014530432607168,0x5012340352607168,0x6012340354607168]) [(c2,[0x3d,0x4c,0xf1c100305e,0xf1c000405f]),(c13,[0xc110206d,0xb1110207c,0xc020206e,0xb1020207d])]
private def c28 := ck 10 0x100043426367 (s 0x361 [(2,g 0x140 [0x2024530431706289,0x5021340351706289,0x7021340354706289]),(4,f 0x12890231703546),(5,f 0x12890231703456)]) [(c7,[0x3d,0x4c]),(c3,[0xd10f305e,0xd10f306d,0xd00f405f,0xd00f406e]),(c15,[0xe1100f107c,0xd1110f107d]),(c16,[0xb1110208b,0xb1020208c]),(c17,[0x7e,0xf10000007f])]
private def c111 := ck 9 0x60c60436f (f 0x13540218603467) [(c8,[0xf10fe2104d,0xa2c131306e]),(c35,[0xf100007d])]
private def c55 := ck 10 0xc80430106e7 (g 0x460 [0x3013540219703678,0x5019780213403567,0x7013540219703478]) [(c96,[0xf103e,0xf104d]),(c111,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c18,[0x912111f206d,0x912102f206e]),(c6,[0xd111000008b,0xc111100008c])]
private def c102 := ck 9 0x181e007b7 (f 0x13580214305736) [(c2,[0xe0206b,0xb0c322207c])]
private def c241 := ck 10 0x14000f000f37 (f 0x14350213603789) [(c345,[0x79]),(c7,[0xe0206b,0xf100ee2f38b]),(c18,[0x7a,0xe200ed2037c]),(c102,[0x7d,0xf1000007e])]
private def c27 := ck 9 0x94520073f (f 0x14560213403785) [(c2,[0xfc03020079]),(c8,[0xe20ff2006b]),(c0,[0xdfe3307a]),(c13,[0xabe432406f])]
private def c38 := ck 9 0x740600777 (f 0x13560214305867) [(c2,[0xc10030079,0xa0c421305e]),(c13,[0x7a,0xabf431406d]),(c35,[0x7c])]
private def c186 := ck 10 0x141803000f37 (f 0x13560214305789) [(c97,[0x9c33d04406a]),(c18,[0xd03d0e32079]),(c3,[0xd0e3206b]),(c111,[0xeffffe7107a]),(c102,[0xd030000007b]),(c115,[0xd02f205e]),(c168,[0xee220006d]),(c30,[0xd1eee4407c]),(c27,[0xf100f10008b]),(c38,[0xe200000007e])]
private def c138 := ck 9 0x4c0e007f3 (f 0x14350213607568) [(c35,[0xf10006d,0xf1f10007c])]
private def c151 := ck 10 0x101813000f73 (g 0x450 [0x1013560215704389,0x6013570214604389,0x7013560214704389]) [(c6,[0xb0f1fe7107a,0xf1f10008b]),(c168,[0xcf320005e,0xdf220006d]),(c138,[0x7e,0xf10000007f])]
private def c242 := ck 10 0x3831000f73 (g 0x364 [0x14650213903857,0x1016570214605839,0x5013570214605839,0x8014650213906857,0x9013850214607569]) [(c15,[0xd11fe3107a]),(c102,[0xe020000005d,0xd030000006c]),(c18,[0xf100ed1044f]),(c30,[0xb1fee5405e,0xb2fee4406d])]
private def c171 := ck 10 0x128811000e77 (g 0x680 [0x3013650214307698,0x5013850214307698,0x7013870214305698]) [(c98,[0xa1100040088]),(c96,[0x7a]),(c16,[0x89]),(c27,[0x4f,0xf1000006d]),(c7,[0xee1f45e]),(c6,[0x8b]),(c38,[0x7d,0xe02000007f])]
private def c187 := ck 10 0x33801000f73 (g 0x381 [0x4014850218607569,0x5014350218607569,0x6014360218507569]) [(c4,[0xb0ffe54079]),(c17,[0xffe0407a]),(c102,[0x4e,0xe020000005d,0xf10004f,0xe020f10005e]),(c38,[0xf100000006c,0xf1000008a,0xf100f10006d,0xf1f10008b]),(c138,[0x7b,0xf10007c])]
private def c243 := ck 11 0x50070008001e73 (s 0x360 [(1,f 0x1657021430589a),(4,g 0x160 [0x202657031460589a,0x302146036570589a,0x502146031570589a]),(5,f 0x1357021430589a)]) [(c94,[0x8e241c222179]),(c83,[0xd03cffe44088]),(c28,[0xffe0407a]),(c55,[0xefe0ffe81089]),(c241,[0x4e,0xf10004f]),(c186,[0x5d,0x6c,0xf10005e,0xf10006d]),(c151,[0x7b,0xf10007c]),(c242,[0x8a,0xf10008b]),(c171,[0xf10f10000099,0xf10f1f10009a]),(c187,[0x8d,0xf10000008e])]
private def c10 := ck 9 0x1812607b7 (f 0x13750214306258) [(c2,[0xe1c30f304f]),(c8,[0x5e]),(c0,[0xf10007c]),(c13,[0xf1000006f])]
private def c31 := ck 10 0x680430027a7 (g 0x140 [0x2024530431608769,0x5021340351608769,0x6021340354608769]) [(c60,[0xf103e,0xf104d]),(c17,[0xf106b]),(c4,[0x6c]),(c97,[0xd12000005e,0xc12100005f]),(c5,[0x6d,0xf100006e]),(c10,[0xc111f207c,0xc102f207d]),(c3,[0xc111f208b,0xc102f208c])]
private def c67 := ck 10 0x5331e307 (s 0x461 [(2,f 0x12430271914538),(3,f 0x12630271914538),(5,g 0x219 [0x4017290218324356,0x6017290214316538,0x8017290214326538])]) [(c69,[0x3d,0x4c]),(c18,[0xc0004e1f23e,0xb0005e1f24d]),(c4,[0xe0b0007f15d,0xd0c0007f16c]),(c5,[0x90f15115e,0xa0f14116d,0x9ff25115f,0xaff24116e]),(c15,[0xe11f10f18b,0xd11f20f18c])]
private def c32 := ck 10 0x53c06367 (s 0x361 [(4,f 0x13820354607129),(5,f 0x13820345607129),(8,g 0x140 [0x2024530431706829,0x5021340351706829,0x7021340354706829])]) [(c92,[0x3d,0x4c]),(c98,[0xf103e,0xf104d]),(c10,[0xd10f305e,0xd10f306d,0xd00f405f,0xd00f406e]),(c16,[0xb1100308b,0xb1000408c]),(c17,[0xc0004007e,0xfc0005007f])]
private def c172 := ck 10 0x980430063e3 (s 0x230 [(1,g 0x140 [0x5035160431708679,0x6035460431708679,0x7035470431608679]),(4,g 0x140 [0x5035160421708679,0x6035460421708679,0x7035470421608679]),(5,g 0x150 [0x4034160521708679,0x6034560521708679,0x7034570521608679])]) [(c70,[0x2d,0x3c,0x4b]),(c4,[0xa0ffd6502e,0xa0fee6503d,0xa0efe6504c,0x5d,0xf100000006c,0xf10005e,0xf100f10006d,0xff20005f,0xf10ff20006e]),(c17,[0xffef502f,0xfeff503e,0xefff504d,0xb10004007b,0xb00005008a,0xb10f14007c,0xb00f15008b,0xb1ff24007d,0xb0ff25008c])]
private def c139 := ck 11 0x406004180246e3 (s 0x370 [(4,g 0x640 [0x1014530219a04768,0x5016530219a04768,0x8016740219a03548]),(5,g 0x650 [0x1015430219a05768,0x4016430219a05768,0x8016750219a03458]),(6,g 0x640 [0x1014530219a04368,0x5016340219a03568,0x8016340219a03548])]) [(c47,[0x2d,0x3c,0x4b]),(c94,[0x8f131b23312e,0x8f131b33213d,0x8f131c32214c]),(c28,[0xffef502f,0xfeff503e,0xefff504d]),(c51,[0x5d,0xf10005e,0xff20005f]),(c31,[0x811b0006506c,0x812b0005507b,0x811b0f16506d,0x812b0f15507c,0x811bff26506e,0x812bff25507d]),(c67,[0x82110004f18a,0x82110f14f18b,0x8211ff24f18c]),(c32,[0x9111000f5099,0x91110f1f509a,0x9111ff2f509b]),(c172,[0x8e,0xf100000008f])]
private def c188 := ck 10 0x4804b01e307 (s 0x41 [(2,g 0x571 [0x4034191247615378,0x6034191245615378,0x8034191245815376]),(5,g 0x751 [0x21430761915378,0x6021430561915378,0x8021430581915376]),(9,g 0x571 [0x4021431537618749,0x6021431537816549,0x8021431537618549])]) [(c69,[0xc02c14e033d,0xb02c24e034c]),(c6,[0xc000ef7f13e,0xb000ff7f14d,0xc19df16615e,0xc2adf14617c,0xd111f10f18b,0xb19df26615f,0xb2adf24617d,0xc111f20f18c])]
private def c379 := ck 11 0xe004180606e3 (s 0x230 [(1,g 0x470 [0x301354037680691a,0x501968035760431a,0x601354034680691a]),(4,s 0x740 [(2,g 0x951 [0x301276039680451a,0x4012760351a04968,0x6012760351a04568]),(5,f 0x1968035760421a),(6,f 0x1968035460421a)]),(5,s 0x750 [(2,g 0x941 [0x301276039680541a,0x5012760341a05968,0x6012760341a05468]),(4,f 0x1968034760521a),(6,f 0x1968034560521a)])]) [(c131,[0x2d,0x3c,0x4b]),(c83,[0xe02bffd5502e,0xe02bfee5503d,0xe02befe5504c,0x5d,0xf10005e,0xff20005f]),(c55,[0xffe0ffe8002f,0xffe0fef8003e,0xffe0eff8004d,0xf19c0006506c,0xf1ac0005507b,0xf100000099,0xf19c0f16506d,0xf1ac0f15507c,0xf10f10009a,0xf19cff26506e,0xf1acff25507d,0xf1ff20009b]),(c188,[0xf10000f18a,0xf10f10f18b,0xf1ff20f18c])]
private def c121 := ck 10 0x3005f000367 (g 0x140 [0x2024360386904537,0x3021360386904537,0x5021530436906837]) [(c102,[0x3d,0x4c,0xf103e,0xf104d]),(c4,[0x79,0xf107a,0xddd3338b,0xddd2438c])]
private def c346 := ck 11 0x500004f8000667 (s 0x180 [(2,g 0x340 [0x60289a0453706438,0x70289a0453607438,0x80289a0453607348]),(3,g 0x493 [0x502136035980739a,0x802136035480739a,0xa021360354a07398]),(9,g 0x340 [0x60219a0453706438,0x70219a0453607438,0x80219a0453607348])]) [(c241,[0x3d,0x4c,0xf103e,0xf104d]),(c51,[0x79,0xf107a,0xf100ddd3339a,0xf100ddd2439b]),(c83,[0x88,0xf1089,0xe200ddd3338b,0xe200ddd2438c]),(c121,[0x8d,0xf10000008e])]
private def c173 := ck 9 0xe0d60016f (g 0x132 [0x4014530237604687,0x5015430237604687,0x7017860235403467]) [(c13,[0xaad442504c,0xbb11152079,0x9bd442504d,0xac1115207a]),(c42,[0x7d])]
private def c73 := ck 10 0x1280d300026f (g 0x180 [0x2028340354607698,0x3021340354607698,0x9021960346704538]) [(c27,[0x4c,0xf104d]),(c111,[0x79,0xf107a]),(c10,[0xa11c1043088,0x911d1043089]),(c93,[0x6e]),(c1,[0x8c]),(c173,[0x7f])]
private def c39 := ck 10 0xe80470002e7 (s 0x132 [(4,f 0x14530236706978),(5,f 0x15430236706978),(6,g 0x493 [0x5016780239603597,0x6016780239703546,0x7016780239603547])]) [(c38,[0x3d,0x4c,0xf103e,0xf104d]),(c17,[0xb100040088,0xa100041089]),(c4,[0xddd3246d,0xddd2256e]),(c173,[0xf10000007c,0xf1f100007d]),(c1,[0xd11f200008b,0xc110200008c])]
private def c244 := ck 11 0x50600438000667 (s 0x140 [(2,f 0x2453043670689a),(3,g 0x7a [0x2031270453667a98,0x3021360453767a98,0x4021360354767a98]),(5,f 0x2153043670689a)]) [(c186,[0x3d,0x4c,0xf103e,0xf104d]),(c31,[0x812b00055079,0x712c0005507a]),(c55,[0xe2ac00055088,0xe2bb00055089]),(c121,[0xd0300000008a]),(c134,[0xfff30006d,0xe0f30006e]),(c36,[0xeeeee5507c,0xdfeee5507d]),(c43,[0xdd2eee5508b,0xce2eee5508c]),(c73,[0xf1000f10009a,0xf100ff20009b]),(c39,[0xe2000000008e])]
private def c174 := ck 10 0x9804f0003e3 (s 0x140 [(2,f 0x24360453708679),(3,f 0x21360453708679),(5,g 0x356 [0x1021340653708679,0x4021540653708679,0x7021560435708679])]) [(c70,[0xde3203c,0xee2204b]),(c4,[0xa0ffd6502e,0x90ffe6502f]),(c138,[0x3d,0x4c,0xf103e,0xf104d]),(c1,[0xc21e210007c,0xd10e310008b,0xb21e220007d,0xc10e320008c])]
private def c189 := ck 11 0x406005380006e3 (s 0x140 [(2,g 0x560 [0x402467043680539a,0x702457043680539a,0x802458043670539a]),(3,s 0x631 [(0,g 0x530 [0x402167043680539a,0x602167045680539a,0x9021670459a05368]),(5,f 0x2167045680639a),(7,f 0x2168045360739a),(8,f 0x2167045360839a),(9,f 0x2167045360869a)]),(5,g 0x561 [0x2167043680539a,0x702168043570639a,0x802167043580639a])]) [(c47,[0xde3203c,0xee2204b]),(c94,[0x8f131b23312e,0x7f131b23322f]),(c151,[0x3d,0x4c,0xf103e,0xf104d]),(c188,[0xf10000f188,0xf1000ff289]),(c36,[0xddfee6506d,0xedfee5507c,0xcd0ee6506e,0xdd0ee5507d]),(c20,[0xf10f10009a,0xf1ff20009b]),(c174,[0x8e,0xf100000008f])]
private def c347 := ck 11 0xe007180006e3 (s 0x470 [(3,s 0x315 [(0,f 0x2154037680693a),(2,g 0x756 [0x101732045680693a,0x301532045680693a,0x401568023740693a]),(7,f 0x1768021540693a),(9,f 0x1968021540673a),(10,g 0x230 [0x101376039680451a,0x701276039680451a,0x901296037680451a])]),(5,s 0x153 [(0,f 0x2134057680693a),(2,g 0x81 [0x2043180693a25768,0x4025760813a34869,0xa02576043183968a]),(7,f 0x1768021340693a)]),(6,s 0x16 [(4,f 0x143a0216835469),(8,g 0x31 [0x20453a1234613968,0x5021640543a13968,0x9021690453a13468]),(10,f 0x1a340216835469)])]) [(c131,[0xde3203c,0xee2204b]),(c83,[0xe02bffd5502e,0xe02affe5502f,0xf100ddd3245e,0xf100ddd2255f]),(c242,[0x3d,0x4c,0xf103e,0xf104d]),(c67,[0x82110004f188,0x72110004f289]),(c121,[0xe0200000006c,0xd0300000007b]),(c43,[0xcb3fee6506d,0xcc3fee5507c,0xbb30ee6506e,0xbc30ee5507d])]
private def c212 := ck 11 0x4a2005180004e7 (s 0x132 [(4,g 0x790 [0x30145302376087a9,0x60145302396087a9,0x80145302398067a9]),(5,g 0x790 [0x30154302376087a9,0x60154302396087a9,0x80154302398067a9]),(9,s 0x460 [(3,f 0x19a70235403678),(5,g 0x360 [0x2019a70267804356,0x4019a70235604678,0x7019a70235604378]),(7,f 0x19a70235403478)])]) [(c171,[0x3d,0x4c,0xf103e,0xf104d]),(c55,[0x88,0xf1089]),(c32,[0x9110000f6097,0x811000006098]),(c73,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c51,[0xddd3246d,0xddd2256e]),(c20,[0x9a,0xf100009b]),(c39,[0x8d,0xe020000008f])]
private def c380 := ck 11 0xce004180006e3 (s 0x130 [(2,g 0x493 [0x502396035970867a,0x602397035460867a,0x702396035470867a]),(4,g 0x946 [0x102197035460867a,0x502146035970867a,0x702146035470867a]),(5,g 0x956 [0x102197034560867a,0x402156034970867a,0x702156034570867a])]) [(c239,[0x2d,0x3c,0x4b]),(c187,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c172,[0x88,0xf1089]),(c121,[0x5d,0xe0200000006c,0xf10005e,0xe0200f10006d,0xff20005f,0xe020ff20006e]),(c39,[0xf1000000007b,0xf100000099,0xf1000f10007c,0xf10f10009a,0xf100ff20007d,0xf1ff20009b]),(c174,[0x8a,0xf10008b,0xff20008c])]
private def c405 := ck 12 0x280380040c0000ce3 (s 0x370 [(4,s 0x140 [(2,f 0x245304768069ab),(5,f 0x215304768069ab),(7,g 0x751 [0x30215403768069ab,0x40215304768069ab,0x60215304568069ab])]),(5,s 0x150 [(2,f 0x254305768069ab),(4,f 0x214305768069ab),(7,g 0x741 [0x30214503768069ab,0x50214305768069ab,0x60214305468069ab])]),(6,s 0x140 [(2,f 0x245304368069ab),(3,g 0x8b [0x2031280453668ba9,0x3021360453868ba9,0x4021360354868ba9]),(5,f 0x215304368069ab)])]) [(c304,[0x2d,0x3c,0x4b]),(c243,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c139,[0x88,0xf1089]),(c379,[0x97,0xf1098]),(c346,[0x5d,0xf10005e,0xff20005f]),(c244,[0x6c,0x7b,0xf10006d,0xf10007c,0xff20006e,0xff20007d]),(c189,[0x8a,0xf10008b,0xff20008c]),(c347,[0x99,0xf10009a,0xff20009b]),(c212,[0xf10f1000000a8,0xf10f10f1000a9,0xf10f1ff2000aa]),(c380,[0x9d,0xf100000009e])]
private def c103 := ck 9 0x6452007af (f 0x13760214304568) [(c8,[0x4d,0xf1f10006b])]
private def c190 := ck 10 0x141001183f13 (g 0x130 [0x2025130578914326,0x5021430578913526,0x6021430578913625]) [(c70,[0xeffd007f179]),(c4,[0xeffffe7f27a]),(c27,[0xf1ee1d4116c,0xeec24118a,0xf1df1d4116d,0xdfc24118b]),(c103,[0xb2d21d4117b,0xa2e21d4117c]),(c93,[0xf100ed2216f,0xdc22218d]),(c62,[0xef30cf2217e])]
private def c64 := ck 9 0xa44a007af (f 0x14560213403678) [(c82,[0xd2d202006a]),(c52,[0x4d]),(c0,[0xd21000006b]),(c2,[0xa2c131306d]),(c13,[0xbbe332407d])]
private def c56 := ck 10 0x1480cb00034f (s 0x13 [(4,g 0x381 [0x4014670218935487,0x5014370218945876,0x9014390218735467]),(7,f 0x17890213435467),(9,f 0x19870213435467)]) [(c64,[0x4c,0xf104d]),(c3,[0xb210f305b,0xa2100305c]),(c16,[0xd2bd1152079,0xd2cc115207a]),(c4,[0xd21ddd3247c]),(c26,[0x7d]),(c62,[0x8c]),(c173,[0x8d])]
private def c191 := ck 10 0x140009183f07 (g 0x132 [0x5013520378914326,0x6013620378914325,0x7017890251314326]) [(c69,[0x79]),(c7,[0xf10000e026b]),(c18,[0xb0005f1f17a]),(c16,[0xfc031e217c]),(c71,[0xf18b]),(c117,[0x6e,0xf1000006f]),(c21,[0x7d,0xf1000007e]),(c27,[0xf1eec24118c,0xf1eec33118d])]
private def c274 := ck 10 0x109013003f13 (g 0x13 [0x4016750215304389,0x6015760214305389,0x9016750214315389]) [(c27,[0xf1ee1d4116b,0xcb104316d]),(c3,[0xd0e05d1117a,0xe0c040e318b]),(c21,[0xe2e1ed1057e,0xf1c100e058d]),(c30,[0xd030000f17f,0xe020ed2218e])]
private def c213 := ck 10 0xb031003f13 (f 0x16750213914385) [(c103,[0xb1d31d4116b]),(c14,[0xb2021d1117a]),(c18,[0x910f40e416c]),(c21,[0xf10eed2056d,0xf1c000e068d]),(c111,[0xdd2220f17e]),(c22,[0xc10e320f18e])]
private def c214 := ck 10 0x10a803005f07 (f 0x15890214313567) [(c7,[0xd003005a]),(c117,[0x5c]),(c3,[0xefe05f1f17a]),(c27,[0xbbf25315e]),(c14,[0x921111e217c]),(c64,[0xfff3000f18b]),(c5,[0xa0a3222218d]),(c10,[0x92eb241417f]),(c120,[0x8e])]
private def c245 := ck 11 0x50260008007e13 (s 0x13 [(4,g 0x370 [0x401574021670589a,0x501534021670589a,0x601634021570589a]),(6,f 0x1576021430589a),(10,f 0x1675021431589a)]) [(c47,[0xcf3cb0064188]),(c190,[0x6b]),(c41,[0xf1f1d1d2217a]),(c56,[0xcfe25ed22189]),(c191,[0xe020fed1056c,0xe020eed2056d]),(c274,[0x7b,0xf10007c]),(c213,[0x8a,0xf10008b]),(c214,[0xf10ed20399,0xf10ed1049a]),(c73,[0xba2132217e]),(c54,[0x8211100e418d]),(c53,[0xf19c]),(c43,[0xc0040000f18e]),(c44,[0xd0210000f19d])]
private def c152 := ck 9 0x1207fb7 (g 0x132 [0x5014320371605318,0x6014320371506318,0x8014320371506138]) []
private def c175 := ck 10 0x380101ef13 (s 0x130 [(2,g 0x253 [0x6026130571914358,0x7027130561914358,0x8028130561914357]),(6,f 0x21430571913658),(7,f 0x21430561913758),(8,f 0x21430561913857),(9,g 0x953 [0x6021690317514358,0x7021650317914358,0x8021650318914357])]) [(c152,[0xf100ed2034e,0xf100ed1044f])]
private def c307 := ck 9 0x821201f3f (g 0x32 [0x5012340351613784,0x6012340361513784,0x7014870321504316]) [(c82,[0x6b,0xf10007a,0xd102006e,0xd111007d,0xfd202006f,0xfd211007e])]
private def c84 := ck 9 0xd3807b7 (f 0x13450214603728) [(c82,[0xfe0307c]),(c25,[0xe20000006e,0xd21000006f])]
private def c153 := ck 10 0x1041d3000277 (s 0x13 [(5,g 0x341 [0x6015360214734598,0x7015370214634598,0x8015460214734895]),(6,f 0x16470213534598),(7,f 0x17460213534598)]) [(c307,[0x3d,0xf103e]),(c84,[0x921102f2079,0xa11100f4088,0x8211020207a,0x91110004089]),(c26,[0xef3f100007e,0xff2ff20008d,0xd03f100007f,0xe02ff20008e])]
private def c122 := ck 8 0x644a3ef (f 0x12560231403457) []
private def c104 := ck 9 0x1c52007af (f 0x14560213403758) [(c12,[0xf10f1ff24d]),(c122,[0x6b])]
private def c29 := ck 9 0x31201fb7 (g 0x42 [0x5012430614813745,0x6012430514813746,0x7012430513706148]) [(c12,[0x6b,0xd021006e,0xfd031006f])]
private def c23 := ck 9 0x240b407d7 (f 0x13650214307628) [(c19,[0xc21f204f,0xfd21f206d]),(c122,[0xf1f10007c])]
private def c85 := ck 10 0x380d300034f (s 0x13 [(4,g 0x361 [0x5014670216934568,0x7014370216935468,0x9014390216735468]),(7,f 0x17690213435468),(9,f 0x19670213435468)]) [(c104,[0x4c,0xf104d]),(c29,[0xfd22f10f15b,0xfd22f1ff25c]),(c23,[0x920211f2079,0x8202110207a]),(c61,[0x6e,0xf100000008c])]
private def c246 := ck 10 0x140009003f37 (g 0x132 [0x5014320378905316,0x6014320378905136,0x7017890231503416]) [(c152,[0x79]),(c7,[0x6b,0xd003006e,0xfd004006f]),(c92,[0x7a,0xd003007d,0xfd004007e]),(c29,[0x7c]),(c307,[0x8b])]
private def c308 := ck 10 0x101813006f13 (f 0x13890216514357) [(c23,[0xb0f15d1117a,0xa0f140e318b]),(c22,[0x921b132217e,0xc11e130f18d,0x920b142217f,0xc10e140f18e])]
private def c247 := ck 10 0x3831006f13 (f 0x14390216513857) [(c84,[0xb2111d1117a]),(c92,[0x910040e314f]),(c30,[0xfe21ed2218d,0xee22ed2218e])]
private def c248 := ck 10 0x118805005f07 (g 0x14 [0x5017630213405689,0x7015630213407689,0x9015630213417689]) [(c69,[0xb03d13e0379]),(c7,[0xf10000e025c]),(c23,[0xb0005f1f17a]),(c84,[0x921021e217c]),(c104,[0xf1f1f10f18b]),(c5,[0xc0d3220f18c,0xced3240f18e])]
private def c275 := ck 11 0x5007000800de13 (s 0x130 [(2,g 0x253 [0x6026130589a14357,0x7027130589a14356,0x80289a0316514357]),(6,f 0x21430589a13657),(7,f 0x21430589a13756)]) [(c47,[0xf1000000f179]),(c175,[0x88]),(c153,[0xf100d1d2217a]),(c85,[0xd0ff5cf22189]),(c246,[0xe0200ed2034e,0xe0200ed1044f]),(c308,[0x7b,0xf10007c]),(c247,[0x8a,0xf10008b]),(c248,[0xf1ed20399,0xf1ed1049a]),(c9,[0x820a3132218d,0x82fa3142218e]),(c44,[0xe11f1000f19c,0xd11f2000f19d])]
private def c249 := ck 10 0x8811018f57 (g 0x461 [0x3013650216703819,0x5013450216703819,0x7013470216503819]) [(c152,[0x5b]),(c98,[0x5c,0xa110004008d]),(c345,[0x5d]),(c7,[0xee2c402004f,0xce3d402006d,0xef3d003007d,0xcf3d005007f]),(c63,[0x5e,0xd10200007e])]
private def c105 := ck 9 0x20ce051cf (g 0x51 [0x2034670451812536,0x7021530461834576,0x8021530436716458]) [(c12,[0xf1c211004c]),(c19,[0xb210204d,0xb1c213207d]),(c109,[0xbd222206e])]
private def c192 := ck 10 0xb007018f13 (g 0x71 [0x2053191275814367,0x6021360571914358,0x9021351436718579]) [(c18,[0xe02d0e3205a]),(c69,[0xfe3d00e056a]),(c110,[0xffed007f15c,0xf1000f18d]),(c22,[0xbe2e1f7f16b,0xcf2e140f18e]),(c105,[0xf1000f16d]),(c6,[0xe2ad132217e])]
private def c250 := ck 10 0x380d018f13 (g 0x61 [0x2056191263413758,0x3021430561913758,0x9021651375814369]) [(c30,[0xfd0d5d2215c,0xfd0d5d2216b,0xe11ed2218d,0xe02ed2218e]),(c98,[0xff2c20e314f])]
private def c276 := ck 11 0x22d0008061e13 (s 0x270 [(1,g 0x361 [0x4014650761a17859,0x5014350761a17859,0x7014370561a17859]),(6,g 0x837 [0x1014370581a12659,0x4012650731a14859,0x5012650731a14359]),(8,g 0x637 [0x1014370561a12859,0x4012850731a14659,0x5012850731a14359])]) [(c83,[0xe02cffe44069]),(c47,[0xdf2bb007415b,0xdd3cb0074179]),(c175,[0x6a]),(c44,[0xfe0ed008f15c,0xfeffd008f17a,0xf1f1000f19c,0xfff3000f19e]),(c37,[0xffefd008f16b,0xff2000f19d]),(c249,[0xf1000ed2034e,0xf1000ed1044f]),(c192,[0x5d,0xf10000007b,0xf10005e,0xf10f10007c]),(c250,[0x6c,0xf10006d]),(c20,[0xe29c1142218e])]
private def c309 := ck 9 0x8442887af (f 0x12780231403456) [(c132,[0x4d,0xef3ff2006d]),(c122,[0x6e]),(c8,[0xf10ff2007d,0xf1f10006f])]
private def c154 := ck 9 0x8c46007af (f 0x13540214306578) [(c12,[0xe2d111006a]),(c132,[0x4d]),(c19,[0xd11f206b])]
private def c277 := ck 10 0x140849000f2f (f 0x14560213403789) [(c7,[0xde3d3020079]),(c115,[0x4d]),(c309,[0x6b]),(c14,[0x7a]),(c97,[0x7c]),(c154,[0x6e]),(c104,[0x7d]),(c27,[0x8c]),(c64,[0x6f]),(c103,[0x7e])]
private def c106 := ck 9 0x268a007d7 (f 0x13650214307648) [(c12,[0xf105c])]
private def c112 := ck 8 0xacd83c7 (f 0x12670254313564) []
private def c123 := ck 8 0xccd83a7 (f 0x14520312634675) [(c273,[0xe02f1f16a])]
private def c176 := ck 9 0x88c660787 (f 0x14520357812643) [(c0,[0xe2d02e216a]),(c19,[0xee1f47c]),(c112,[0x6f]),(c123,[0x7e])]
private def c310 := ck 9 0xf0a28793 (f 0x13250214834756) [(c112,[0xfbee4247e])]
private def c193 := ck 8 0xe4d43a7 (f 0x13420357612654) [(c273,[0xff2f1f16a])]
private def c311 := ck 9 0x8c4650787 (f 0x13420357812654) [(c0,[0xe2d11e216a]),(c35,[0xefffe6f26b]),(c8,[0xdf1f47c]),(c193,[0x7e])]
private def c33 := ck 9 0x740aa0717 (f 0x13650214325867) [(c0,[0xe1e21f179]),(c8,[0xdf1f44f]),(c193,[0xed2036d]),(c112,[0xffe3f27c])]
private def c68 := ck 9 0x2662a0717 (f 0x14830276512543) [(c13,[0xfb041e215b]),(c52,[0xf1e027a]),(c25,[0xf10ed2035d]),(c19,[0xf1fff36c]),(c35,[0xefdce6246d]),(c112,[0xffe3f27e]),(c123,[0xff2000007f])]
private def c278 := ck 10 0x1418050a0f13 (f 0x14320578912563) [(c14,[0xbe24c21116a]),(c30,[0xee0d5d22179]),(c10,[0xef3000e027a]),(c168,[0xf1ad222036c]),(c106,[0xf1cf2037b]),(c154,[0xed2038a]),(c115,[0xe020ed1044f]),(c176,[0xffe3106d]),(c310,[0x7c]),(c311,[0xed1048b]),(c33,[0xe20000e027e]),(c68,[0xc021fe3108d])]
private def c251 := ck 9 0x83e60793 (f 0x13520573812634) []
private def c86 := ck 9 0x88c6007b7 (f 0x13450214603578) [(c12,[0xe2d021006a]),(c25,[0xe20000006b]),(c2,[0xb0c321307c]),(c35,[0x6f])]
private def c155 := ck 8 0x65d4ac7 (f 0x12430265714536) []
private def c381 := ck 9 0x814e60793 (f 0x13520547812634) [(c25,[0xe20f1e026b,0xf10ed2037b]),(c155,[0xfbdf2266f,0xffd00f67e])]
private def c348 := ck 9 0xb0e60793 (f 0x13480263512574) [(c112,[0xee22f106f]),(c155,[0xfd00f57e])]
private def c349 := ck 9 0xa40e60793 (f 0x13520567812634) [(c35,[0xcd11f6f16a,0xed2037b]),(c112,[0xee22f106d,0xed1047c])]
private def c74 := ck 9 0x60c64a587 (f 0x17620346812354) [(c0,[0xf1cf2036c]),(c155,[0xdbdf3366e]),(c123,[0xb1020207d])]
private def c194 := ck 9 0xa04e51587 (f 0x12430267814536) [(c19,[0xd2ecf4046d,0xe1e2fe047c]),(c155,[0x6e,0xe0c00067d])]
private def c312 := ck 10 0x141007180f13 (f 0x13520578912634) [(c14,[0xbe24cf1416a]),(c22,[0xbf1e1f7f179]),(c5,[0xeffffe7f27a]),(c251,[0x7b]),(c86,[0xed2038a]),(c381,[0x6d]),(c348,[0x7c]),(c176,[0xed1048b]),(c349,[0x6f]),(c74,[0xffe0407e]),(c194,[0xf10fd00f58d])]
private def c140 := ck 9 0x605651587 (f 0x12680245314376) [(c8,[0xe1ee3e047c]),(c19,[0xf1ecf2055f]),(c155,[0xeec20067d])]
private def c215 := ck 9 0xa81660793 (f 0x13750267812534) [(c112,[0xe0e3105e,0xf1e0e3f27c])]
private def c107 := ck 9 0xa0c68a587 (f 0x14530217823467) [(c13,[0xc110205a]),(c35,[0xf1ced3247c]),(c25,[0xecf2056e]),(c123,[0xf1f10ff27d])]
private def c195 := ck 10 0x109013180f13 (f 0x13890267512534) [(c27,[0xf1ee1d4116a]),(c3,[0xd03000e027a]),(c168,[0xf19d322035d]),(c176,[0xe0e3105e]),(c381,[0xf10006d]),(c68,[0xf10f10008b]),(c74,[0xffe0407e]),(c140,[0xf10fd00f58d]),(c215,[0x7f]),(c107,[0xe02ffee428e])]
private def c99 := ck 9 0x41c64b187 (f 0x17430216823546) [(c0,[0xcf2214c]),(c112,[0xe0fd4117d]),(c193,[0xeeecf5067f])]
private def c279 := ck 10 0xb031180f13 (f 0x14390267512583) [(c103,[0xb1d31d4116a]),(c106,[0xe2cf2035d]),(c251,[0x6c]),(c14,[0xf100ed1044f]),(c310,[0xf10005e]),(c348,[0xf10006d]),(c33,[0xb2dc33e427e]),(c140,[0xf1ffd00f68d]),(c99,[0xe11ffee428e])]
private def c65 := ck 9 0x26a2a0727 (g 0x32 [0x4013840325612764,0x6014831256323467,0x8012560314823467]) [(c122,[0xf100e027a]),(c0,[0xf10ed2034e,0xd21ed2036c]),(c123,[0xc111e217d,0xec131e217f])]
private def c216 := ck 9 0x3c22a0747 (g 0x71 [0x3025671273413857,0x5027650341712583,0x6021430652713857]) [(c8,[0xc1e32e115b,0xe20d00f46d]),(c35,[0xe2ed2035d,0xe0cce6244f]),(c112,[0xe2ed2035e])]
private def c280 := ck 10 0x10c811280e17 (g 0x123 [0x4012430276523895,0x5014320389512765,0x7014320389512567]) [(c27,[0xf1dec25115b]),(c71,[0xe02f1f1f188]),(c60,[0xe027a]),(c86,[0xf100ed2035d]),(c154,[0xf100ed2036c]),(c309,[0xdf22fe0f44f]),(c176,[0xf100ed2035e]),(c311,[0xf100ed2036d]),(c68,[0x8b]),(c33,[0x7e]),(c65,[0xb211fe3f27f]),(c216,[0xe02000008e])]
private def c75 := ck 9 0xe0464d187 (g 0x473 [0x5018620357812376,0x6018730216823546,0x8018620354812376]) [(c13,[0xdca250513d,0xcca350514c]),(c42,[0xced3336c]),(c35,[0xf1ccf3245e,0xced3247c,0xf1ccf2255f,0xced2257d]),(c193,[0xdeecf6066d,0xcfecf6066e])]
private def c141 := ck 10 0x119801180f13 (g 0x371 [0x4014750268912567,0x5014350268912567,0x6017520568912634]) [(c93,[0xf100ed2216a]),(c1,[0xe2a0e322179]),(c27,[0xf100ed2034e,0xf100ed1044f]),(c168,[0xf19d322035d,0xf19d321045e]),(c349,[0x6c,0xf10006d]),(c33,[0xb2dc33e427b,0xa2ec33e427c]),(c216,[0xe11000008a,0xe11f10008b]),(c75,[0xf10ffe0408e])]
private def c124 := ck 10 0xc804322a307 (g 0x461 [0x3018720367912354,0x5018790214323567,0x7018720347912354]) [(c104,[0xf1f1dd3213d,0xf1f1ed2214c]),(c62,[0xff2ccf3335d,0xd03ccf3337b]),(c74,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c106,[0xb1cf3246d,0xb1cf2256e]),(c65,[0xd11100ff28b,0xc11110ff28c])]
private def c281 := ck 10 0x12b001180e33 (g 0x32 [0x4013250412657698,0x5013261253457698,0x6013251263457698]) [(c93,[0xdc22216a]),(c61,[0xdc222179,0xfdc322188]),(c154,[0xf100ed2034e,0xed2035d,0xf100ed1044f,0xed1045e]),(c194,[0xf10fd00f56c,0xf10ed10f56d]),(c140,[0xe20fd00f57b,0xf1ffd00f68a,0xe20ed10f57c,0xf1fed10f68b])]
private def c313 := ck 10 0xcb001180f13 (g 0x374 [0x1014750217925876,0x5013520587912674,0x6013620587912574,0x8013850257912674,0x9014750213925876]) [(c70,[0xfefd007f16a]),(c62,[0xd03dc222179]),(c103,[0xf100ed2034e,0xf100ed1044f]),(c33,[0xf10000e025d,0xf10000008a,0xf100f1e025e,0xf10f10008b]),(c251,[0x6c,0xf10006d]),(c215,[0x7b,0xf10007c])]
private def c87 := ck 10 0x6804312a307 (s 0x31 [(4,f 0x23540316912678),(5,f 0x23450316912678),(9,g 0x473 [0x5026131237835769,0x6026131237835469,0x8026731239613548])]) [(c17,[0x69]),(c64,[0xfff3bf3213d,0xfff3cf2214c]),(c26,[0xfe3ccf3336c]),(c61,[0xe20ddd3337b]),(c86,[0xe02ccf3245e,0xe02ccf2255f]),(c99,[0x6d,0xf100006e]),(c107,[0xf10000007c,0xf1f100007d]),(c68,[0xd11100ff28b,0xc11110ff28c]),(c75,[0x8f])]
private def c314 := ck 11 0x50260008601e13 (g 0x371 [0x4017520589a12674,0x5017620589a12534,0x6017520589a12634]) [(c190,[0x6a]),(c41,[0xdd240cf22179]),(c44,[0xee0fd008f188]),(c31,[0xee0fffe8f289]),(c277,[0xe0200ed2034e,0xe0200ed1044f]),(c278,[0x5d,0xf10005e]),(c312,[0x6c,0xf10006d]),(c195,[0x7b,0xf10007c]),(c279,[0x8a,0xf10008b]),(c280,[0xf1f100000099,0xf1f10f10009a]),(c141,[0x7e]),(c124,[0xf1ffe0408d]),(c281,[0x9c]),(c313,[0x8e]),(c87,[0xd021ffee429d])]
private def c350 := ck 8 0x1c463f7 (f 0x12450234603147) []
private def c217 := ck 9 0x6402487d7 (g 0x14 [0x5015670213403268,0x7017650213403268,0x8018650213403267]) [(c122,[0x4f,0xf1000006d,0xf1000007c]),(c350,[0x5e])]
private def c177 := ck 9 0x3d2007b7 (f 0x13450214603748) [(c350,[0x6b])]
private def c95 := ck 10 0xc80430047a7 (s 0x460 [(3,f 0x13540217803679),(5,g 0x302 [0x5012340317805679,0x8012340317935678,0x9012340317835679]),(7,f 0x13540217803479)]) [(c217,[0xf103e,0xf104d]),(c23,[0x910311f205e,0x921111f207c,0xa11111f208b,0x910302f205f,0x921102f207d,0xa11102f208c]),(c177,[0xd21000006d,0xc21100006e])]
private def c351 := ck 9 0x80c2887b7 (f 0x12780234503146) [(c350,[0x6d]),(c12,[0xe0ff47c]),(c19,[0x6e,0xf1000006f])]
private def c315 := ck 10 0x1400c9000f37 (f 0x13450214603789) [(c63,[0x79]),(c351,[0x6b]),(c84,[0x7a]),(c177,[0x7c]),(c7,[0xee1f48b]),(c86,[0x6e,0xf1000006f]),(c22,[0x7d,0xf1000007e])]
private def c395 := ck 9 0xa04e30d87 (f 0x14520367812435) [(c52,[0xf1b100315b,0xf1b10f325c,0xee2e047c,0xee1e057d]),(c19,[0xbf20316a,0xbf2f326b,0xe2ecf3046d,0xe2ecf2056e])]
private def c316 := ck 9 0xf0648793 (f 0x12650234813574) [(c0,[0xb0e3226b]),(c19,[0xf10cf1045e]),(c123,[0xfffe4107e])]
private def c218 := ck 8 0xe554397 (f 0x12430267513654) [(c394,[0x6a])]
private def c317 := ck 9 0x945250717 (f 0x12650241334587) [(c72,[0x79]),(c122,[0xe026b]),(c25,[0xffe3f27a]),(c52,[0xf10e1e035d]),(c218,[0x6f])]
private def c24 := ck 9 0x7406a0727 (f 0x13560214325867) [(c72,[0xd111000079]),(c13,[0xcbb430436c]),(c19,[0xee1f45e]),(c218,[0xf1e026d]),(c123,[0xc111e217c])]
private def c252 := ck 10 0x141803120f13 (f 0x14320578912653) [(c137,[0xf100cf2216a]),(c110,[0xeffd007f179]),(c3,[0xf10b0e3226b]),(c23,[0xf100e027a]),(c22,[0xef30cf2037b]),(c64,[0xf1ed2038a]),(c395,[0xff20005e]),(c176,[0xf10bee3246d]),(c316,[0x7c]),(c317,[0xf100f10008b]),(c24,[0xe20000e027e]),(c68,[0xc110fe4108d])]
private def c282 := ck 9 0x4c0ec0793 (g 0x13 [0x4012650275304368,0x5012680275314365,0x8012650275314368]) [(c123,[0xa1100316d,0xc020e317c]),(c193,[0xddced4657f])]
private def c253 := ck 10 0x101813300f13 (g 0x123 [0x4012650238924357,0x6012750238914356,0x7012650238914357]) [(c23,[0xf100e027a]),(c176,[0xf10bee3335e,0xf10bee3336d]),(c65,[0xf1f10008b]),(c282,[0x7e,0xf10000007f]),(c99,[0xf1fffee528d,0xe1fffee628e])]
private def c318 := ck 10 0x3831300f13 (g 0x123 [0x4012650243923857,0x6014320583912756,0x7014320583912657]) [(c16,[0xf100e027a]),(c22,[0xff20cf2035d,0xfe30cf2036c]),(c84,[0xf100ed1044f]),(c316,[0xf10005e,0xf10006d]),(c107,[0xfe2ffee528d,0xee2ffee628e])]
private def c319 := ck 10 0x128811280e27 (g 0x150 [0x3021430527635698,0x4027650389612543,0x6021430527613896]) [(c209,[0x88]),(c217,[0xe027a]),(c15,[0xd10fe4f289]),(c64,[0xf1f1ed2034e,0xf100ed2036c]),(c317,[0x4f,0xf1000006d]),(c351,[0xee1f45e]),(c65,[0x8b]),(c24,[0x7d,0xe02000007f])]
private def c113 := ck 10 0x33801300f13 (s 0x13 [(4,g 0x354 [0x6012630275405869,0x7012730265405869,0x8012650275403869]),(5,f 0x15690214326857),(9,f 0x19650214326857)]) [(c240,[0xe1100e1179]),(c22,[0xf100ed2034e,0xff20cf2035d,0xf100ed1044f,0xff20cf1045e]),(c24,[0xf10000e026c,0xf1000008a,0xf100f1e026d,0xf1f10008b]),(c282,[0x7b,0xf10007c]),(c75,[0xd10ffe0608e])]
private def c352 := ck 11 0x50070008c01e13 (s 0x361 [(2,f 0x14320589a12756),(4,f 0x14620589a12756),(5,g 0x251 [0x3014320589a15726,0x6015720589a14356,0x8014350289a15726])]) [(c170,[0xf100000e1179]),(c37,[0xefffd008f188]),(c28,[0xf100ffee427a]),(c95,[0xefe0ffe8f289]),(c315,[0xe0200ed2034e,0xe0200ed1044f]),(c252,[0x5d,0x6c,0xf10005e,0xf10006d]),(c253,[0x7b,0xf10007c]),(c318,[0x8a,0xf10008b]),(c319,[0xf10f10000099,0xf10f1f10009a]),(c113,[0x8d,0xf10000008e]),(c87,[0xe11fffee529c,0xd11fffee629d])]
private def c320 := ck 9 0x26030875f (g 0x61 [0x2032650416712843,0x3021650436713284,0x4021650346713284]) [(c82,[0x5b,0xe0205d]),(c12,[0xff25c,0xe0ff45e]),(c52,[0xf10007d,0xe02f10007f]),(c122,[0xf1000007e])]
private def c321 := ck 10 0x108c11000e5f (g 0x683 [0x5013670214304985,0x7013650214304987,0x9013650214304967]) [(c307,[0x5b]),(c71,[0x5c]),(c320,[0x7a,0xf100089]),(c7,[0xf100ee2f35d,0xee1f45e]),(c64,[0xeff4000007d,0xfff3f10008c,0xcf14000007f,0xdf13f10008e]),(c104,[0xe2f1f10007e,0xf1f1000008d])]
private def c283 := ck 9 0x905651517 (g 0x31 [0x2037851235413426,0x4026140378512453,0x7021450358713426]) [(c25,[0xf100f16a,0xff20f179,0xf10ff26b,0xff2ff27a]),(c52,[0xf10e1e035d,0xee1e055f]),(c155,[0xe0c00066f,0xeec20067e])]
private def c254 := ck 9 0x2646a0787 (g 0x23 [0x5013450214823567,0x7013480256712354,0x8014521284323567]) [(c25,[0x5a,0xece3146d]),(c0,[0xb000415b,0xfce3136c]),(c123,[0xc111e217e,0xf10000007f])]
private def c255 := ck 10 0x1080c3424b07 (g 0x72 [0x3012891432735467,0x6012890354614327,0x9014531289723467]) [(c3,[0xd10f305a,0xf10b10f325c]),(c71,[0xf100ed2036c]),(c86,[0xd03ccf3247c,0xe02ced3248b]),(c283,[0xf10dfd3316e]),(c254,[0xf10f107d,0xf10ff28c]),(c74,[0x7e,0xe028d]),(c107,[0x7f,0xe028e])]
private def c284 := ck 9 0x268aa0787 (f 0x13480256312764) [(c112,[0xffe3f27d,0xe0ffe5f27f])]
private def c322 := ck 10 0x1001c3426307 (g 0x13 [0x6012890234613547,0x7012890234713546,0x9019821234613547]) [(c71,[0xf100ed2214c]),(c106,[0xb1cf3247c,0xb1ed3248b]),(c284,[0xe110f107d,0xe110ff28c]),(c99,[0x7e,0xe028d,0xf10000007f,0xf1000e028e])]
private def c219 := ck 10 0x8e11280f07 (g 0x683 [0x4013490256312764,0x5013490276312584,0x7013490256312784]) [(c15,[0x5a]),(c16,[0xfb041e215b]),(c320,[0xe027a]),(c14,[0xf1f1ed2034e,0xf100ed2036c]),(c84,[0xf100ed2035d]),(c86,[0xdf2cce6244f,0xdd3dce6246d]),(c106,[0xfb0ce6245e]),(c254,[0x7d,0xe02000007f]),(c68,[0x8c,0xe02000008e]),(c284,[0x7e]),(c65,[0x8d])]
private def c353 := ck 11 0x4220041a094607 (s 0x13 [(6,g 0x4a3 [0x187602354129a3,0x5018760213a235a9,0x9018760213a23549]),(8,g 0x4a3 [0x167802354129a3,0x5016780213a235a9,0x9016780213a23549]),(10,g 0x473 [0x501a921237613578,0x601a921237813546,0x801a921237613548])]) [(c28,[0x69,0xf100000e026b]),(c321,[0xf1000dd3213d,0xf1000ed2214c]),(c41,[0xf1f1ddd3335d,0xf100ddd3337b]),(c153,[0xf100ddd3336c]),(c255,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c322,[0x6d,0xf100006e]),(c219,[0xd11100f108b,0xd11100ff29a,0xc11110f108c,0xc11110ff29b]),(c87,[0x8d,0xe029c,0xe020000008f,0xe02000e029e]),(c124,[0x8e,0xe029d])]
private def c382 := ck 9 0x2602187d7 (g 0x152 [0x3014230256705348,0x4013450256703248,0x6014250234803167]) [(c12,[0x5b,0xf105c,0xff205d]),(c132,[0xff2ff2004f,0xd03ff2006d]),(c350,[0x5e]),(c109,[0x7e])]
private def c125 := ck 8 0xf0e838f (g 0x23 [0x4013421257423567,0x5012340276513574,0x7012340256713574]) [(c273,[0x5a,0xf15b])]
private def c354 := ck 9 0x3606a070f (g 0x23 [0x4013421258423567,0x5012340276513584,0x7012340256713584]) [(c0,[0x5a,0xf15b]),(c8,[0xe20d10f36c]),(c19,[0xee1f45e]),(c122,[0xfe0f46d]),(c125,[0x7f])]
private def c383 := ck 9 0x660aa070f (g 0x23 [0x4014321256324867,0x5012340276513684,0x7012340256713684]) [(c109,[0xf1ff27a]),(c8,[0xdf1f44f,0xf1df1f46d])]
private def c396 := ck 9 0xb44218717 (s 0x56 [(1,f 0x21430587613245),(2,f 0x12430587613254),(3,f 0x13420587612354),(4,f 0x12340241305876),(8,g 0x162 [0x3014230267805436,0x4013450267803246,0x7014260234503178])]) [(c109,[0xf10000069,0xf1c00046d]),(c52,[0xf10f1e115b,0xf1e1179,0xf10f1e025c,0xf1e027a,0xf10e1e035d,0xe1e037b]),(c122,[0xe116a,0xe026b,0xfe036c])]
private def c196 := ck 9 0xbc0228747 (s 0x163 [(0,f 0x21430658723675),(2,f 0x14320365725876),(4,g 0x82 [0x1034671257823658,0x3012572365834678,0x5012570346523678]),(5,f 0x15870214323675),(7,f 0x14320365712587)]) [(c13,[0xccb440415b,0xddb2404179,0xcab440435d,0xdbb240437b]),(c109,[0xc00044f,0xf1e0ff46d]),(c125,[0xd12ed2215e,0xe02ed2217c])]
private def c384 := ck 10 0x4e8010a0f07 (s 0x170 [(2,g 0x167 [0x3025630785914327,0x4027130785923465,0x5025130785914327]),(3,f 0x21430765923785),(4,g 0x519 [0x3025670321934785,0x6025870321913476,0x8025670321913478]),(6,f 0x21430785913256),(8,f 0x21430765913258)]) [(c60,[0xf10000005a,0x78]),(c217,[0xf10000069]),(c64,[0xe0e4cf2215b,0xeff4cf22179,0xe0e4cf2035d,0xeff4cf2037b]),(c104,[0xf100ed2216a,0xf100ed2036c]),(c96,[0xf100e026b]),(c382,[0xc00044f]),(c354,[0xf10cf2215e,0xcf2217c]),(c383,[0xf1cf2216d]),(c396,[0xff28b]),(c196,[0x8e])]
private def c197 := ck 10 0x8e11000f57 (g 0x683 [0x4013650214307649,0x5013670214305849,0x7013650214307849]) [(c29,[0x5b]),(c15,[0x5c]),(c382,[0x7a]),(c18,[0xf100ed2035d]),(c97,[0x4f,0xf1000006d]),(c177,[0x5e]),(c86,[0xef30000007d,0xcf32000007f]),(c106,[0x7e]),(c6,[0x8d])]
private def c57 := ck 9 0x185651587 (g 0x51 [0x2037581243514526,0x4026140375812435,0x7021430735815426]) [(c0,[0xb100316a,0xb10f326b]),(c8,[0xf10ed2035d]),(c19,[0xf1ecf2055f]),(c155,[0x6f]),(c125,[0xe1e2d2117e])]
private def c198 := ck 9 0xe0ce02547 (g 0x51 [0x2036871253415467,0x4021430468715367,0x7021431536745786]) [(c193,[0xf104d]),(c13,[0xc11e225c,0xfee1f56e]),(c125,[0xdfedd4627a,0xacb005557d])]
private def c156 := ck 10 0x6844700a20f (g 0x370 [0x4016740218735496,0x5016340218745769,0x8018340216735496]) [(c16,[0xbd1142069]),(c64,[0xfff3000f14c]),(c354,[0xf104d]),(c57,[0xd2fc00066b]),(c68,[0xd111f1ff289]),(c111,[0xddd3337b]),(c5,[0xddd3246d]),(c23,[0xc202ee1f47c]),(c99,[0xddd1446e]),(c74,[0xddd1447d]),(c198,[0xa9b2433338f])]
private def c199 := ck 10 0xc844b00a20f (g 0x470 [0x5016730218734975,0x6016430218735497,0x8018430216735497]) [(c104,[0xf1f1f10f14c]),(c6,[0xd111f10f188]),(c383,[0xf104d]),(c15,[0xd2100ff26b]),(c65,[0xd111f1ff289]),(c10,[0xe2ee1f45e,0xff2ee1f47c]),(c107,[0xf1ddd1445f,0xddd1447d])]
private def c200 := ck 10 0x4a803880f07 (s 0x461 [(3,f 0x16520312935876),(5,g 0x982 [0x13520345812876,0x5013520345912876,0x7016790254312853]),(7,f 0x16520312934785)]) [(c3,[0xe020000005a,0xef300000078,0xe0d05f1f15b,0xefe05f1f179]),(c23,[0xf10000069,0xb0f15f1f16a]),(c6,[0xb0f1fe7f26b,0xf1ed2036c]),(c68,[0xf10ed2035e,0xed2037c,0xc020fe4f28d,0xc000fe6f28f]),(c65,[0xf1ed2036d,0xc1f1fe5f28e]),(c396,[0xf1ff28b])]
private def c76 := ck 10 0x178043002687 (s 0x62 [(3,g 0x476 [0x3012681354636987,0x5016981264335786,0x8012681354634896]),(7,g 0x493 [0x5012680398713596,0x6012680398713546,0x8016870354812693]),(9,g 0x473 [0x5012680378913576,0x6012680378913546,0x8016890354812673])]) [(c196,[0xf103e,0xf104d]),(c75,[0xf10000f106b,0xf1089]),(c173,[0xddd3336c,0xf10ddd3338a]),(c6,[0x9112ce3245e,0x9202dd3247c,0x9112ce2255f,0x9202dd2257d]),(c198,[0xcbe4250006d,0xdce2250008b,0xbbf4250006e,0xccf2250008c])]
private def c201 := ck 11 0x13a00418004e07 (s 0x280 [(1,g 0x478 [0x3016730896a13548,0x5018430896a13576,0x6016430896a13548]),(7,g 0x476 [0x2012430896a13546,0x3012730896a13546,0x5016430896a12753]),(9,g 0x496 [0x2012430876a13546,0x3012930876a13546,0x5016430876a12953])]) [(c31,[0xf1000000069,0x87]),(c95,[0xf100000078]),(c55,[0xf10000f179]),(c384,[0xf103e,0xf104d]),(c87,[0xf10000f106b,0xf1089]),(c124,[0xf1000f107a]),(c56,[0xe0e4dce3336c,0xeff4dce3338a]),(c85,[0xf100ddd3337b]),(c197,[0x9112ce3245e,0x9112ce2255f]),(c156,[0xf10dce3336d,0xdce3338b,0xf10dce2436e,0xdce2438c]),(c199,[0xf1dce3337c,0xf1dce2437d]),(c200,[0x9111111f209a,0x9111102f209b]),(c76,[0x9e])]
private def c142 := ck 9 0x8002e87b7 (f 0x13250214306278) [(c132,[0x4f,0x5e]),(c12,[0xf106d,0xff27c])]
private def c143 := ck 10 0x140009180f37 (g 0x42 [0x5014260378912543,0x6014250378912643,0x9014250312634987]) [(c98,[0x79]),(c142,[0x6b]),(c29,[0xed31fe3f27a]),(c115,[0x4f,0x5e]),(c15,[0x7c]),(c71,[0x8b]),(c3,[0x6e,0xf1000006f]),(c10,[0x7d,0xf1000007e])]
private def c355 := ck 10 0x108801420f57 (g 0x152 [0x3014320356705289,0x4013450256703289,0x6014320316705289]) [(c7,[0x5b,0xe0205d]),(c142,[0x5c]),(c309,[0x4f,0xf1000006d]),(c351,[0x5e]),(c382,[0x7c]),(c320,[0x8b]),(c60,[0x7d,0xe02000007f]),(c217,[0x7e]),(c96,[0x8d])]
private def c114 := ck 10 0x8811c00f57 (g 0x450 [0x1015670213403829,0x3013820356704129,0x6013820346704129]) [(c92,[0x5b]),(c29,[0xfc22fe3f25c]),(c18,[0x5d]),(c14,[0x4f,0xf1000006d]),(c84,[0x5e]),(c320,[0xf10008b]),(c3,[0xef30000007d,0xcf32000007f]),(c23,[0x7e]),(c16,[0x8d])]
private def c126 := ck 10 0x10a803000f57 (g 0x14 [0x5015670213403589,0x7017650213403589,0x9019850213403567]) [(c7,[0xd003005b,0xef3d0030079]),(c3,[0x5c,0xef30000007a]),(c86,[0x5e,0xef30000007c]),(c64,[0xf1000006d,0xfff3000008b]),(c38,[0x8d,0xd210000007f])]
private def c220 := ck 10 0xe811000f57 (f 0x13850214307659) [(c92,[0xd003005b]),(c10,[0x5c]),(c60,[0x7a]),(c102,[0x5d]),(c97,[0x4f]),(c22,[0x5e]),(c103,[0xf1000006d]),(c64,[0xfff3f10008b]),(c38,[0xd2f2000007f])]
private def c157 := ck 10 0x118805000f57 (f 0x13650214307689) [(c63,[0xd102000079]),(c142,[0x5c]),(c23,[0x7a]),(c154,[0x4f,0xf1000006d]),(c106,[0x7c]),(c104,[0xf1f1f10008b])]
private def c256 := ck 10 0x38811000f57 (g 0x14 [0x5015670213403869,0x7017650213403869,0x9019650213403867]) [(c152,[0x5b]),(c29,[0xfc22fe3f25c]),(c217,[0x7a]),(c104,[0x4f,0xf1000006d,0xf1f1000008b]),(c177,[0x5e])]
private def c285 := ck 11 0x50210088001e57 (g 0x461 [0x301365021670389a,0x501345021670389a,0x701347021650389a]) [(c246,[0x5b]),(c249,[0x88]),(c143,[0x5c]),(c355,[0x7a]),(c114,[0x89]),(c241,[0x5d]),(c277,[0x4f,0xf1000006d]),(c315,[0x5e]),(c197,[0x8b]),(c321,[0x9a]),(c126,[0x7d,0xe02000007f]),(c220,[0x8c,0xe02000008e]),(c157,[0x7e]),(c256,[0x8d]),(c171,[0x9c])]
private def c202 := ck 10 0xb037000f13 (f 0x14350213936758) [(c102,[0xe020000005a]),(c18,[0x910f40e416a]),(c22,[0xff20cf2035c]),(c251,[0x6b]),(c86,[0xd030cf2037a]),(c5,[0xf1fdce4336d]),(c138,[0xe110ed2038e])]
private def c178 := ck 9 0xc05651527 (g 0x51 [0x2037861243514526,0x4026140378612435,0x6021431542635687]) [(c13,[0xd11e216a,0xc11e226b]),(c109,[0xd0c30047c]),(c52,[0xee1e055f]),(c125,[0xe1e2d2117d])]
private def c257 := ck 10 0x14004b142b07 (g 0x51 [0x2037891243514526,0x4026140378912435,0x9021431542635987]) [(c3,[0xf10b100316a,0xf10b10f326b]),(c5,[0xa0f141179,0xa0f14027a]),(c115,[0xe020ed2035d]),(c105,[0xe2a1ee3247c]),(c60,[0xd11e2fe048b]),(c395,[0x5f]),(c57,[0x7d]),(c283,[0x8c]),(c194,[0x6f]),(c140,[0x7e]),(c178,[0x8d])]
private def c323 := ck 10 0xb607000f13 (g 0x71 [0x2053491276314857,0x6021350634914857,0x9021351436748579]) [(c30,[0xc1eee5405a]),(c21,[0xf10fed1056a]),(c316,[0x5c]),(c348,[0x6b]),(c254,[0xe0e3107a]),(c5,[0xf1fdce4246d]),(c33,[0x92ac322537e]),(c74,[0xfdce1548d]),(c282,[0xff2ed1048e])]
private def c48 := ck 9 0xac06a0787 (g 0x71 [0x3025781273413567,0x5021430527813567,0x6021430657813527]) [(c13,[0x5a]),(c0,[0xdb3f1415b]),(c112,[0x5e]),(c25,[0xece3146d]),(c125,[0x7c])]
private def c324 := ck 10 0x10a803280f07 (g 0x71 [0x3025891273413567,0x6021430658913527,0x9021431352756798]) [(c3,[0x5a]),(c117,[0x5b]),(c116,[0xd111000079]),(c27,[0xf100ed2036c]),(c176,[0x5e]),(c317,[0xf100fd2026d]),(c254,[0x7c]),(c354,[0x8b]),(c24,[0x8d]),(c48,[0x7f]),(c65,[0xc1f1fe5f28e])]
private def c127 := ck 9 0xec0e00753 (g 0x71 [0x2056871275314367,0x6021360568714357,0x8021350756814367]) [(c35,[0xdd1140f179]),(c13,[0xe025c,0xeee3f46d]),(c193,[0xddced4657a,0xbbb322537c])]
private def c203 := ck 10 0x119807000f13 (g 0x71 [0x2056891275314367,0x6021360568914357,0x9021351436756897]) [(c27,[0xcb132216a]),(c6,[0xe2ad1322179]),(c3,[0xf10b0e3225c]),(c349,[0x6b]),(c198,[0xbcb4ed5557a]),(c38,[0xf100ed2038a]),(c178,[0xf10ddd2256d]),(c33,[0x92ac322537c]),(c48,[0xf10ed1048b]),(c127,[0x8e])]
private def c88 := ck 10 0x3b007000f13 (g 0x71 [0x2058691275314367,0x6021360586914357,0x9021351436757968]) [(c21,[0xf1e1ed1056a,0xe2e1ed10579]),(c23,[0xe200e025c]),(c74,[0xffe0406b,0xffe0407a]),(c140,[0xf10ddd2256d,0xe20ddd2257c]),(c65,[0xa1f2ce4338b])]
private def c204 := ck 10 0x12b007000e33 (f 0x14350213657698) [(c117,[0xf1c100e056a]),(c110,[0xf179,0xf1000f188]),(c194,[0xf10fd00f56b,0xf10ddd2256d]),(c74,[0xffee427a,0xfffee5289,0xdce1447c,0xfdce1548b])]
private def c258 := ck 10 0xcb007000f13 (g 0x71 [0x2058791275314367,0x6021360587914357,0x8021350857914367]) [(c38,[0xf100000005a,0xf10ed2038a]),(c69,[0xfe3d00e056a]),(c135,[0x920200e4179]),(c24,[0xf10000e025c,0xf10ed1048b]),(c5,[0xfefffe7f26b,0xf1fdce4246d]),(c107,[0xffe0407a,0xd03dce2437c])]
private def c49 := ck 10 0x18b007000e53 (g 0x71 [0x2058971275314367,0x6021360589714357,0x9021350758914367]) [(c30,[0xed22179]),(c22,[0xcf2e140f188]),(c68,[0xb110fe5105c]),(c107,[0xffee427a]),(c99,[0xffffee6289]),(c138,[0xe110ed2038a]),(c3,[0xed1046d]),(c215,[0xd030ed2037c]),(c282,[0xff2ed1048b]),(c127,[0x7e])]
private def c221 := ck 11 0x50260038001e13 (g 0x71 [0x20589a1275314367,0x6021360589a14357,0xa021351436757a98]) [(c186,[0x5a]),(c191,[0xe020fed1056a]),(c118,[0xf1000ed22179]),(c192,[0x88]),(c252,[0x5c]),(c312,[0x6b]),(c255,[0xffe0407a]),(c156,[0xee0f5ed22189]),(c202,[0x8a]),(c126,[0xf10ed20399]),(c257,[0xe020ddd2256d]),(c195,[0xf1000ed1047c]),(c323,[0x8b]),(c324,[0xf10ed1049a]),(c203,[0x7e]),(c88,[0x8d]),(c204,[0x9c]),(c258,[0x8e]),(c49,[0x9d])]
private def c222 := ck 10 0x383d000f13 (g 0x251 [0x6013620573914385,0x7013650273914385,0x8013650283914375]) [(c106,[0xe2cf2035c,0xf1cf2036b,0xf1cf2037a]),(c29,[0xa11ce4334f])]
private def c356 := ck 10 0x3e0d000f13 (f 0x13650214934857) [(c310,[0x5c,0x6b]),(c284,[0xd10e3107a]),(c215,[0xfe21ed2038d,0xee22ed2038e])]
private def c357 := ck 10 0x118805280f07 (g 0x23 [0x5014320568912763,0x7014320768912563,0x9014321256327689]) [(c120,[0xebf10070079]),(c6,[0xb000fe7f27a]),(c311,[0x4f,0xf1000006d]),(c284,[0x7c]),(c383,[0x8b]),(c33,[0x8c,0xe02000008e])]
private def c223 := ck 10 0x3380d000f13 (g 0x251 [0x6013620586914375,0x7013720586914365,0x8013650286914375]) [(c136,[0x921100e4179]),(c10,[0xff2000e025c,0xf100ed1044f]),(c33,[0xf10000e026b,0xf1ed1048b]),(c99,[0xffe0407a,0xe2fdce2537c]),(c127,[0xe02000008e])]
private def c286 := ck 11 0x50070068001e13 (g 0x251 [0x6013620589a14375,0x7013720589a14365,0x8013650289a14375]) [(c150,[0xf1000ed22179]),(c250,[0x88]),(c278,[0x5c,0x6b]),(c322,[0xffe0407a]),(c199,[0xefe05ed22189]),(c151,[0xf1000ed2037b]),(c222,[0x8a]),(c157,[0xf1ed20399]),(c143,[0xe0200ed1044f]),(c253,[0xf1000ed1047c]),(c356,[0x8b]),(c357,[0xf1ed1049a]),(c223,[0x8d,0xf10000008e]),(c49,[0xf1e11000009c,0xf1e02000009d])]
private def c287 := ck 11 0x42250118001e13 (s 0x176 [(0,g 0x837 [0x1021650739a14358,0x4021350739a14856,0x9021370589a14356]),(2,f 0x139a0278514356),(3,g 0x807 [0x1021650739a14358,0x2012850739a14356,0xa0143702165358a9]),(4,f 0x139a0216534785),(8,f 0x139a0216514358)]) [(c151,[0x69,0xf1000ed2036c]),(c274,[0x5b,0xf100000079]),(c308,[0x6a]),(c195,[0x5c,0xf10000007a,0xf1000ed2035e,0xf1f10ed2037c]),(c253,[0x6b,0xf1000ed2036d]),(c200,[0xa00006d11189,0x9000050e319a]),(c49,[0xd0f40ed2038d,0xe0f30000009c,0xde140ed2038f,0xee130000009e]),(c88,[0xf10000008e,0xf10ed2039d])]
private def c259 := ck 10 0x4b829000f13 (g 0x251 [0x6014390267513785,0x7014390276513785,0x8014390287513765]) [(c111,[0xcc3320f15b,0xdd1320f179]),(c33,[0xb1cc44e425c,0xb2dc24e427a,0x919c421645e,0x92ac221647c]),(c16,[0xf100e026b,0xed1044f]),(c127,[0xe11000008d,0xee13000008f])]
private def c288 := ck 11 0x22d0308001e13 (g 0x471 [0x3017650213a37859,0x6017850213a34659,0x8017650213a34859]) [(c242,[0x69]),(c213,[0x5b,0xf100000079]),(c247,[0x6a]),(c279,[0x5c,0xf10000007a]),(c318,[0x6b]),(c219,[0xc111fe31089]),(c202,[0x5d,0xf10000007b]),(c222,[0x6c]),(c114,[0xf1000ed1044f]),(c323,[0xf10005e,0xf10f10007c]),(c356,[0xf10006d]),(c49,[0xffe31000009c,0xdfe33000009e]),(c259,[0x8e]),(c88,[0xff2ed2039d])]
private def c224 := ck 10 0x6e803000e27 (f 0x13560214358769) [(c38,[0x78,0xf1ed2036c]),(c5,[0xb0d4130f16a,0x90a42222179]),(c116,[0xad131040088]),(c60,[0xe024d,0xf10ee1f45e]),(c33,[0xf1000006b,0xed2037c]),(c24,[0x7a,0xf1ed2036d]),(c68,[0xc020fe4f289,0xa111ce3248b])]
private def c260 := ck 10 0xcb803000f07 (s 0x71 [(2,g 0x457 [0x1031791276534785,0x6031791276434785,0x8031791278434765]),(3,g 0x745 [0x6021791356434587,0x8021791358434567,0x9021491356734587]),(5,f 0x21430567913587),(6,f 0x21430657913587),(8,f 0x21430857913567)]) [(c38,[0xf100000005a,0xd2100000078]),(c10,[0x91db441415b,0x92eb2414179]),(c69,[0xb03d22e036a]),(c96,[0xe024d]),(c48,[0xf10000005c,0x7a]),(c6,[0xb0f1fe7f26b]),(c216,[0xd12ed2035e,0xe02ed2037c]),(c15,[0xa21ce3246d]),(c196,[0xe02ee2f38b])]
private def c261 := ck 10 0xce803000e47 (s 0x71 [(2,g 0x451 [0x6034671278513597,0x8034871276513597,0x9034971276513587]),(3,g 0x647 [0x1021371658734795,0x3021471358736597,0x5021371458734795]),(6,f 0x21430658713597),(8,f 0x21430765813597),(9,f 0x21430765913587)]) [(c120,[0xf10000005b,0x79,0x88]),(c217,[0xe024d,0xf1ee1f46d]),(c65,[0xb1e3fe5f25c,0xb2f1fe5f27a,0xc1f1fe5f289,0x9103ce3245e,0x9211ce3247c,0xa111ce3248b])]
private def c289 := ck 11 0x422d0018001e07 (s 0x76 [(1,f 0x21430659a13587),(2,g 0x380 [0x1012780659a14358,0x4012780659a13584,0x7013560859a12734]),(3,g 0x825 [0x13780659a12534,0x1013520659a14378,0x7013520659a12734]),(8,f 0x1356021430859a),(10,f 0x135602143587a9)]) [(c126,[0xf10000005a,0x78]),(c157,[0xf10000069]),(c214,[0xf10000005b,0x79]),(c248,[0xf1000006a]),(c184,[0xa2111ed30388]),(c355,[0xf100000e024d]),(c324,[0xf10000005c,0x7a]),(c357,[0xf1000006b]),(c200,[0x89]),(c171,[0xf10f1ed2036c]),(c280,[0xf1f10ed2035e,0xf1000ed2037c]),(c319,[0xf10f1ed2036d]),(c219,[0xa111ce3248b]),(c384,[0xee1f49a]),(c224,[0x9c,0xe020000009e]),(c260,[0x8e]),(c261,[0x9d])]
private def c158 := ck 10 0x7e801000e93 (s 0x361 [(4,f 0x14650216858769),(5,f 0x14350216858769),(7,g 0x946 [0x1016580219534687,0x3014650216837859,0x5014580216534687]),(8,f 0x14380216558769),(9,g 0x746 [0x1016850217834659,0x3014650216837859,0x8014650216834859])]) [(c70,[0xe110000f15b]),(c1,[0xaa0432216a,0xfba31322188]),(c17,[0xe11ffee425c]),(c75,[0xc10ffe0706b,0xffe04089]),(c38,[0xe1f2ed2034e,0xed2037b,0xe1f2ed1044f,0xed1047c]),(c138,[0xe110ed2035d,0xe110ed1045e]),(c127,[0xd03000006c,0xf100000008a,0xd03f10006d,0xf100f10008b])]
private def c225 := ck 11 0x3ad0008001e13 (s 0x3a0 [(1,f 0x1a650214358769),(4,g 0x1a0 [0x202a650314a58769,0x30214a03a6558769,0x60214a0316558769]),(6,f 0x13650214358769)]) [(c187,[0x69]),(c47,[0xdf2bb007415b]),(c9,[0x810a4132216a]),(c43,[0xd0f40000f179]),(c11,[0x8202100e4188]),(c31,[0xfe0effe8f25c]),(c113,[0x6b]),(c313,[0xf10000007a]),(c87,[0xffe04089]),(c220,[0xf1000ed2034e,0xf1000ed1044f]),(c202,[0x5d,0xf10005e]),(c223,[0x6c,0xf10006d]),(c258,[0xf10000007b,0xf10f10007c]),(c49,[0xd0f40ed2038a,0xd0f40ed1048b]),(c224,[0xf1f10000099,0xf1f1f10009a]),(c158,[0x9e])]
private def c226 := ck 11 0x432d0008001c33 (s 0x371 [(4,g 0x51 [0x2059a61256714785,0x802178059a614765,0x902176056a914785]),(6,s 0x587 [(0,g 0x2a6 [0x14360859a12657,0x101436026581759a,0x9014360265812957]),(6,f 0x143602175586a9),(9,f 0x14360217556a98)]),(8,g 0xa46 [0x101a950217634658,0x301465021763859a,0x9014650217634958])]) [(c44,[0xe11f1000f16a,0xd0300000f179,0xf188,0xf1f1000f197]),(c87,[0xe11fffee526b,0xd030ffee427a,0xffee4289,0xf1fffee5298]),(c126,[0xf1000ed2034e,0xf10ed2035d,0xf1000ed1044f,0xf10ed1045e]),(c49,[0xf1d21000006c,0xf10000007b,0xd0f40000008a,0xffe310000099,0xf1d21f10006d,0xf10f10007c,0xd0f40f10008b,0xffe31f10009a]),(c158,[0xee310000008e,0xe020000009e])]
private def c262 := ck 11 0x46270008001e13 (s 0x391 [(4,g 0x251 [0x60149a0267515879,0x70149a0276515879,0x80149a0287515679]),(7,g 0x745 [0x1017650219a34587,0x6014650219a34587,0x8014850219a34567]),(10,g 0x527 [0x10143a0276515879,0x60143a0278512679,0x80143a0276512879])]) [(c73,[0xa93142215b,0xba11422179]),(c47,[0xf1000000f16a]),(c20,[0xe29c11422188]),(c141,[0x5c,0xf10000007a]),(c28,[0xf100ffee426b]),(c76,[0xedf1ffe81089]),(c171,[0xf1000ed2034e,0xf1000ed1044f]),(c203,[0x5d,0xf10000007b,0xf10005e,0xf10f10007c]),(c151,[0xf1000ed2036c,0xf1000ed1046d]),(c259,[0x8a,0xf10008b]),(c260,[0xed20399,0xed1049a]),(c158,[0xfe210000009c,0xd0210000009e])]
private def c263 := ck 11 0xe2d0008001e13 (s 0x361 [(4,g 0x81 [0x20597a1285614678,0x7021670597a14658,0xa021651467858a79]),(5,g 0x528 [0x1014350287a15976,0x3014320597a12876,0x9014350287a12976]),(7,g 0x512 [0x4016520587a34597,0x8016520597a14378,0x9016520587a14379])]) [(c54,[0x8111200e415b,0x8120200e4179,0x8210200e4188]),(c175,[0x6a]),(c124,[0xf1ffe0405c,0xffe0407a,0xffe04089]),(c95,[0xffd0ffe8f26b]),(c256,[0xf1000ed2034e,0xf1000ed1044f]),(c88,[0x5d,0xf10000007b,0xf10000008a,0xf10005e,0xf10f10007c,0xf10f10008b]),(c222,[0x6c,0xf10006d]),(c261,[0xe020000099,0xe02f10009a])]
private def c264 := ck 11 0x4a2d0008001c53 (g 0x361 [0x40146502167587a9,0x50143502167587a9,0x70143702165587a9]) [(c53,[0xf15b,0xf10000f179]),(c37,[0xf10000f188,0xff2000f197]),(c281,[0x5c,0xf10000007a]),(c124,[0xffee4289,0xe0ffee6298]),(c157,[0xf1000ed2034e,0xf1ed2036c,0xf1000ed1044f,0xf1ed1046d]),(c204,[0x5d,0xf10000007b,0xf10005e,0xf10f10007c]),(c88,[0xf10ed2038a,0xff2ed20399,0xf10ed1048b,0xff2ed1049a])]
private def c290 := ck 12 0x28109a00040003c13 (s 0x7b0 [(6,g 0x381 [0x4014850218756ba9,0x5014350218756ba9,0x7014370218556ba9]),(8,g 0x361 [0x4014650216758ba9,0x5014350216758ba9,0x7014370216558ba9]),(10,g 0x361 [0x40146502167587a9,0x50143502167587a9,0x70143702165587a9])]) [(c243,[0x69]),(c245,[0x5b,0xf100000079]),(c275,[0x6a]),(c101,[0xf10000000f188]),(c276,[0x97]),(c314,[0x5c,0xf10000007a]),(c352,[0x6b]),(c353,[0xffe04089]),(c201,[0xeffffffe9f298]),(c285,[0xe02000ed2034e,0xe02000ed1044f]),(c221,[0x5d,0xf10000007b,0xf10005e,0xf10f10007c]),(c286,[0x6c,0xf10006d]),(c287,[0x8a,0xf10008b]),(c288,[0x99,0xf10009a]),(c289,[0xed203a8,0xed104a9]),(c225,[0x9c,0xe020000009e]),(c226,[0xab,0xe02000000ad]),(c262,[0x8e]),(c263,[0x9d]),(c264,[0xac])]
private def c144 := ck 9 0x34ce001cf (g 0x132 [0x4014530236407658,0x5015430236407658,0x6016430235407658]) [(c12,[0xf1c211004c,0xd111005b,0xf1b211104d,0xc111105c])]
private def c325 := ck 9 0x2346493a3 (g 0x81 [0x2061281354823476,0x4023540621813476,0x6021681354823476]) [(c8,[0xee31004b,0xf1fed1055f])]
private def c358 := ck 10 0x148043122723 (g 0x140 [0x2023540678913426,0x5021340678915326,0x6021340678923546]) [(c115,[0xfd31003c,0xee31004b,0xe020ed1045e,0xe02fed1055f]),(c17,[0xe200000f179,0xe20000ff27a]),(c133,[0xf1a1ee3336c,0xddd3338a]),(c144,[0xbee3337b]),(c178,[0xa0f10066d,0xf100f10008b,0xaff20066e,0xf10ff20008c]),(c325,[0x7c,0xf100007d])]
private def c89 := ck 9 0xa04ec3187 (g 0x461 [0x2012780245314367,0x5012780265314367,0x7014530217826347]) [(c0,[0xea2f1513d,0xda3f1514c,0xea2e1523e,0xda3e1524d]),(c19,[0xd2ecf4046d,0xc2ecf4056e]),(c125,[0xdfe33e117c,0xeee33e117d])]
private def c159 := ck 9 0x6066c3147 (s 0x142 [(0,g 0x74 [0x1016270245334768,0x3026172453734768,0x6027160354724386]),(3,f 0x16270245313867),(5,f 0x16720351724386),(6,f 0x17620342735468),(7,f 0x16270245334768)]) [(c8,[0xd1d23e113d,0xc1d33e114c,0xd1d23e023e,0xc1d33e024d,0xd2ee3e046d,0xc2ee3e056e]),(c109,[0xc0c40045e,0xcfc40055f])]
private def c145 := ck 10 0x120053306227 (s 0x41 [(2,g 0x156 [0x2034261452735698,0x3038961265413427,0x7034261275435698]),(5,g 0x257 [0x1026150389614357,0x3021430571623896,0x6021430571635698]),(6,g 0x157 [0x2027531452634698,0x3021431389626457,0x6021432645735698])]) [(c27,[0xf1edb35113d,0xf1ddc35114c,0xf1edb35023e,0xf1ddc35024d]),(c17,[0xe1179,0xe027a]),(c133,[0xf10ddd3336c]),(c60,[0xc11e3fe045e,0xb11e3fe055f]),(c178,[0x6d,0xf100006e]),(c196,[0xcff3f4008b,0xce03f4008c]),(c89,[0xfa0000077f]),(c159,[0xf10000008e])]
private def c359 := ck 10 0x10073306323 (s 0x34 [(1,f 0x27160453912683),(2,f 0x17260453912386),(5,g 0x465 [0x1012650271406839,0x2017240216506839,0x8012650271604839]),(6,g 0x180 [0x2026380453916827,0x3021680453913627,0x7021680453926387]),(8,f 0x12680271604539)]) [(c96,[0xf1cf2f4003c,0xf1ce3f4004b,0xc03fe045e,0xcf3fe055f]),(c70,[0xfffc007f12e,0xfffb007f22f]),(c103,[0xc1c21d5113d,0xb1c22d5114c,0xc1c21d5023e,0xb1c22d5024d]),(c144,[0xbee3336c]),(c325,[0xf10006d,0xff20006e]),(c159,[0xfa0000077f,0xb0000ff78e])]
private def c360 := ck 10 0x148043306323 (s 0x130 [(2,g 0x413 [0x5026130678915327,0x6027130678923546,0x7026130678923547]),(4,g 0x237 [0x1026130678914537,0x5021730678914526,0x6021630678914537]),(5,g 0x237 [0x1026130678915437,0x4021730678915426,0x6021630678915437]),(6,g 0x413 [0x2024530678913627,0x5021530678913627,0x7027890312635476]),(7,g 0x412 [0x3024530678913726,0x5027890342615376,0x6024530678926437])]) [(c133,[0xdd3302d,0xde3203c,0xee2204b,0xf1a1ee3336c,0xf1a1ee3246d,0xf1a1ee2256e]),(c93,[0xf100dc3312e,0xf100dd3213d,0xf100ed2214c,0xf100cc3322f,0xf100cd3223e,0xf100dd2224d,0xf10ddd3335d,0xf10ddd3245e,0xf10ddd2255f]),(c159,[0xfa0000077b,0xf10000008a,0xfa0f10077c,0xf10f10008b,0xfaff20077d,0xf1ff20008c])]
private def c160 := ck 10 0xd0043306323 (s 0x384 [(5,g 0x461 [0x12790268414587,0x2012790248614587,0x5014860217926587]),(6,g 0x651 [0x12790263515487,0x2012790253615487,0x4015360217926487]),(7,g 0x641 [0x12790268414537,0x2012790248614537,0x5014860217926537])]) [(c61,[0xcc23302d,0xcc33203c,0xcd32204b,0xf10ddd3335d,0xf10ddd3245e,0xf10ddd2255f]),(c62,[0xff20be3312e,0xff20bf3213d,0xff20cf2214c,0xff20bd3322f,0xff20be3223e,0xff20ce2224d]),(c144,[0xbee3336c,0xbee3246d,0xbee2256e]),(c89,[0x900000077b,0xfa0000078a,0x900f10077c,0xfa0f10078b,0x90ff20077d,0xfaff20078c])]
private def c406 := ck 11 0x50400418c0c623 (s 0x371 [(2,g 0x140 [0x2023540689a13426,0x5021340689a15326,0x6021340689a23546]),(4,g 0x150 [0x2027450689a13526,0x4021350689a14726,0x6021350689a26547]),(5,g 0x140 [0x2027540689a13426,0x5021340689a15726,0x6021340689a26457])]) [(c134,[0xcc23302d,0xcc33203c,0xcd32204b,0xe020ddd3335d,0xe020ddd3245e,0xe020ddd2255f]),(c190,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c172,[0xeffc0008f188,0xeffb0008f289]),(c358,[0x6c,0xf10006d,0xff20006e]),(c145,[0xa0000067b,0xf10000000099,0xa0f10067c,0xf1000f10009a,0xaff20067d,0xf100ff20009b]),(c359,[0x8a,0xf10008b,0xff20008c]),(c360,[0x7f,0xf10c000ff69d]),(c160,[0x8e])]
private def c161 := ck 9 0x20e782547 (g 0x42 [0x5014350382712467,0x6012760341724538,0x7014531246727438]) [(c0,[0xe1e3e1f24d,0xeed2056e]),(c125,[0xdfedd4627e])]
private def c66 := ck 10 0x4806390a227 (s 0x41 [(2,f 0x34161267824539),(5,f 0x29350341612678),(6,g 0x124 [0x16431267824539,0x8024531287626439,0x9024531267816439])]) [(c14,[0xc1111f1f13d,0xb1112f1f14c,0xc103df1f45e,0xb103df1f55f]),(c71,[0xe02f1e1f23e,0xe02e2e1f24d]),(c144,[0xf1cc2d3336c,0xddd3337b]),(c161,[0x920000506d,0xf10000007c,0x92f100506e,0xf1f100007d]),(c89,[0xaa0004178e,0xffa0000088f])]
private def c385 := ck 11 0x4240041a40c623 (s 0x371 [(4,s 0x156 [(0,f 0x21350629a45687),(2,f 0x13520629a45687),(4,g 0x7a4 [0x135602687129a4,0x8013560214a268a9,0x9013560214a26879])]),(5,s 0x146 [(0,f 0x21340629a45786),(2,f 0x13420629a45786),(5,g 0x7a5 [0x134602687129a5,0x8013460215a268a9,0x9013460215a26879])]),(8,s 0x140 [(2,g 0x64 [0x1013420629a35468,0x8024380629a13546,0xa029a61342635468]),(5,f 0x21340629a15386),(6,f 0x21340629a35468)])]) [(c41,[0xee220dd3302d,0xee220de3203c,0xee220ee2204b,0xf1f1c1c3312e,0xf1f1c1d3213d,0xf1f1c2d2214c,0xee130bd3322f,0xee130be3223e,0xee130ce2224d,0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c66,[0xe11c0004f16c,0xd12c000ff67b,0xf10000e028a,0xf1000000099,0xe11c0f14f16d,0xd12c0f1ff67c,0xf100f1e028b,0xf100f10009a,0xe11cff24f16e,0xd12cff2ff67d,0xf10ff2e028c,0xf10ff20009b]),(c160,[0x8e,0xff29d,0xf1b0004108f,0xe11c0004f19e])]
private def c58 := ck 10 0xe0d300034f (s 0x51 [(2,g 0x175 [0x12540385934675,0x2038540725934675,0x6038570435912546]),(7,f 0x21540385934675),(8,f 0x21540346708359)]) [(c7,[0xee2c402004c,0xee2b402104d]),(c15,[0xd10f305b,0xc100305c]),(c86,[0xef3f1000079,0xef3f10f107a]),(c4,[0xd1eddd6256e]),(c144,[0x7e]),(c1,[0x8d]),(c26,[0x7f])]
private def c128 := ck 9 0xa04ec5147 (g 0x41 [0x2034271267814536,0x5021430536716278,0x7021431627835476]) [(c25,[0xe02f1f13d,0xd03f1f14c,0xf1df1f46d,0xe1df1f56e]),(c72,[0xd1110f103e,0xc1120f104d]),(c42,[0xddd3337b]),(c218,[0xeee24f107c,0xdfe24f107d])]
private def c77 := ck 10 0x1804bc02723 (s 0x140 [(2,g 0x264 [0x1021340682935467,0x7027340682913546,0x9028690431635467]),(5,f 0x21340682915376),(6,f 0x21340682935467)]) [(c135,[0x3c,0x4b]),(c30,[0xfe0b4d3223e,0xfe0b5d2224d]),(c17,[0xf10000ff26b]),(c1,[0xbdf3337b]),(c61,[0xf10ccf3338a]),(c15,[0xf100ed1045e,0xf10fed1055f]),(c24,[0xc0df5f4f17c,0xb0d05f4f17d]),(c107,[0xf10f1e028b,0xf1ff2e028c]),(c128,[0xf1000e118e])]
private def c78 := ck 10 0x1004fc06323 (s 0x490 [(2,f 0x16820453612437),(3,f 0x16820453612937),(5,g 0x29 [0x4016820635912437,0x6016820435912637,0x8017340216806359])]) [(c136,[0x3c,0x4b]),(c16,[0xffcf4f4f13d,0xffce5f4f14c]),(c70,[0xfffb007f22f]),(c22,[0xcf1d1e7f23e,0xbf1d2e7f24d]),(c26,[0xff2ced3338a]),(c48,[0xecff5f4f17c,0xece05f4f17d]),(c99,[0xf1e028b,0xff2e028c]),(c75,[0x72c0005067f]),(c89,[0xb1000ff68e])]
private def c79 := ck 10 0x4804790a307 (s 0x41 [(2,f 0x34291267814536),(5,g 0x210 [0x4016350342912678,0x8014350362912876,0x9014350361912678]),(9,f 0x29431267814536)]) [(c17,[0xc00040069]),(c3,[0xffe04f1f13d,0xffd05f1f14c]),(c116,[0xd1110f103e,0xc1120f104d]),(c1,[0xddd3337b]),(c48,[0xfcfe5d4116d,0xfdee5d4116e]),(c24,[0xc0ee5d4117c,0xb0fe5d4117d]),(c68,[0xd111f1ff28b,0xc111f2ff28c]),(c128,[0x8e]),(c89,[0xf1a0000068f])]
private def c397 := ck 9 0xe047831a3 (s 0x31 [(2,g 0x403 [0x5031760532812786,0x6032781286713546,0x8031761278623548]),(4,g 0x52 [0x3031760452812786,0x6045281278613567,0x8045861287613527]),(5,g 0x42 [0x3031760542812786,0x6054281278613467,0x8054861287613427]),(6,g 0x403 [0x2036781245316827,0x5021350367816827,0x8027131287635486]),(8,g 0x142 [0x5028761342715386,0x6027861346724538,0x7027861347624538])]) [(c42,[0xe11dd3302d,0xe11de3203c,0xe11ee2204b,0xe02dc3312e,0xe02dd3213d,0xe02ed2214c,0xcc3322f,0xcd3223e,0xdd2224d,0xddd3335d,0xe2bee3336c,0xf1ced3337b,0xddd3245e,0xe2bee3246d,0xf1ced3247c,0xddd2255f,0xe2bee2256e,0xf1ced2257d])]
private def c146 := ck 10 0x58043a06323 (s 0x134 [(0,g 0x836 [0x21760872914536,0x5021630672914587,0x7021630672914537]),(2,g 0x837 [0x2016720682914537,0x5017290237614586,0x6016320672914537]),(5,g 0x465 [0x16720412915687,0x7014720612915687,0x8017290215614876]),(6,g 0x930 [0x2014530217623687,0x5017630278612954,0x6014530217627869]),(7,g 0x932 [0x14530237612786,0x5014590237612786,0x7016720687912354])]) [(c1,[0xf1b1c23302d,0xf1b1c33203c,0xf1b1d32204b,0xf190c33322f,0xf190c43223e,0xf190d42224d,0xddd3335d,0xbdf3336c,0xddd3245e,0xbdf3246d,0xddd2255f,0xbdf2256e]),(c173,[0x8b2223312e,0x8b2233213d,0x8b2332214c]),(c75,[0x72c0005067b,0xe110000008a,0x72c0f15067c,0xe110f10008b,0x72cff25067d,0xe11ff20008c]),(c397,[0x8f])]
private def c291 := ck 10 0x70043c062a3 (s 0x371 [(4,g 0x152 [0x29680531625478,0x4013520692814786,0x6013520692845687]),(5,g 0x142 [0x29680431624578,0x5013420692815786,0x6013420692845786]),(8,g 0x142 [0x29680431624538,0x5013420692815386,0x6013420692835468])]) [(c240,[0x2d,0x3c,0x4b]),(c26,[0xee22dc3312e,0xee22dd3213d,0xee22ed2214c,0xcc3322f,0xcd3223e,0xdd2224d,0xddd3335d,0xef3ced3337b,0xddd3245e,0xef3ced3247c,0xddd2255f,0xef3ced2257d]),(c128,[0xe2000e116c,0xf10000e028a,0xe20f1e116d,0xf100f1e028b,0xe2ff2e116e,0xf10ff2e028c]),(c397,[0x8e])]
private def c59 := ck 11 0x2c0041e00c623 (s 0x371 [(4,s 0xa40 [(2,f 0x16920478612453),(5,f 0x16920478612a53),(7,g 0x2a0 [0x1013540687a1692a,0x7013540612a27869,0x9013540612a687a9])]),(5,s 0xa50 [(2,f 0x16920578612543),(4,f 0x16920578612a43),(7,g 0x2a0 [0x1013450687a1692a,0x7013450612a27869,0x9013450612a687a9])]),(8,s 0x140 [(2,g 0x264 [0x1021340692a35468,0x8028340692a13546,0xa0296a0431635468]),(5,f 0x21340692a15386),(6,f 0x21340692a35468)])]) [(c11,[0x2d,0x3c,0x4b]),(c56,[0xdfe24dc3312e,0xdfe24dd3213d,0xdfe24ed2214c]),(c44,[0xfe0fb008f22f,0xfe0fb008f23e,0xfe0fb008f24d]),(c172,[0xfefb0008f27a]),(c58,[0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c77,[0x6c,0xf10006d,0xff20006e]),(c78,[0x7b,0xf10007c,0xff20007d]),(c79,[0xf10000e028a,0xf100f1e028b,0xf10ff2e028c]),(c87,[0xf10000e0299,0xf100f1e029a,0xf10ff2e029b]),(c146,[0x8e]),(c160,[0xf1000ff29d]),(c291,[0x9e])]
private def c227 := ck 10 0x1080c300874f (f 0x13540218903467) [(c142,[0xd11f205b]),(c309,[0xf104d]),(c3,[0xc100305c]),(c97,[0xe11000007c]),(c60,[0x912c221306e]),(c86,[0xef3f100007d]),(c14,[0xa11102f208c]),(c23,[0x920211f207e]),(c111,[0x8d]),(c10,[0xfc211f207f])]
private def c228 := ck 10 0x80d301834f (g 0x51 [0x2034670451912538,0x7021540381934675,0x9021540346718359]) [(c7,[0xee2c402004c]),(c29,[0xfd22f10f15b]),(c14,[0xf104d,0xa11100f408c]),(c10,[0xc100305c,0xa11c104308d]),(c96,[0xf1bd221306e]),(c105,[0x7e]),(c16,[0xd2bd115207f])]
private def c129 := ck 10 0x1180c700034f (g 0x132 [0x4014530236407689,0x5015430236407689,0x6016430235407689]) [(c154,[0x4c,0xf104d]),(c142,[0xd11f205b,0xc110205c]),(c105,[0x79,0xf107a]),(c133,[0x6e]),(c144,[0x7d]),(c61,[0xf10ff20008c])]
private def c292 := ck 10 0xc80d300034f (g 0x132 [0x4014530238704679,0x5015430238704679,0x8018790235403467]) [(c103,[0x4c,0xf104d]),(c10,[0xb210f305b,0xfc211f2079,0xa2100305c,0xfb2110207a]),(c4,[0xd1eddd6256e]),(c62,[0xe02ff20008c])]
private def c265 := ck 11 0x50200c9800064f (s 0x51 [(2,g 0x175 [0x12540389a34675,0x20389a0435725467,0x60389a0435712546]),(7,f 0x21540389a34675),(10,f 0x21540346735a98)]) [(c277,[0x4c,0xf104d]),(c143,[0xd10f305b,0xc100305c]),(c227,[0x79,0xf107a]),(c228,[0x88,0xf1089]),(c94,[0x8b]),(c134,[0x6e]),(c58,[0x8c]),(c41,[0x9b]),(c129,[0x7e]),(c85,[0x8d]),(c73,[0x9c]),(c56,[0x7f]),(c292,[0x8e])]
private def c80 := ck 10 0x61d3000367 (s 0x132 [(4,g 0x843 [0x1018530234607459,0x6014320354706859,0x7014320354607859]),(5,f 0x15460234703859),(8,f 0x18530234607459)]) [(c29,[0x3d,0xf103e]),(c63,[0x4c,0xf104d]),(c106,[0xe11000079,0xe110f107a]),(c144,[0xe2ff200007e,0xd2ff300007f])]
private def c147 := ck 9 0x20cf42587 (g 0x51 [0x2035281263415467,0x4021430462815367,0x8021431536726458]) [(c0,[0xf1b21e224d,0xf1df1f47c]),(c125,[0xa2b20f446e,0xdfedd4627f]),(c123,[0xb1000407d])]
private def c179 := ck 10 0x1082cb002723 (g 0x81 [0x2061891284335467,0x4021340618935467,0x6021891348635467]) [(c137,[0x4b]),(c16,[0xe2ad1043179]),(c14,[0xcf13b31023e]),(c176,[0xeff4004d]),(c178,[0xa0f10066b]),(c24,[0xc0df5f4f17a,0xd1eeee5f68e]),(c105,[0xddd3338a]),(c147,[0xddd2258c]),(c48,[0x9cc104377f])]
private def c229 := ck 10 0x1864b002723 (g 0x150 [0x2025490531634867,0x4021350614934867,0x6021350654934867]) [(c21,[0xe0b051ff34b]),(c30,[0xfe0b4d3223e]),(c310,[0xf104d]),(c325,[0x6b]),(c161,[0xe930004117a]),(c10,[0xf10fed1055f]),(c48,[0xdfeee5f68e])]
private def c230 := ck 10 0x1180c7004b07 (g 0x51 [0x2036891253415467,0x4021430468915367,0x9021431536745986]) [(c6,[0xc2adf155179]),(c311,[0xf104d]),(c3,[0xf10b10f325c]),(c147,[0x7a]),(c10,[0xf1ee1f48b]),(c178,[0xf10ddd3336e]),(c161,[0xf1ddd3337d]),(c107,[0xf1ddd1358c]),(c198,[0x8e])]
private def c40 := ck 10 0x15804700a307 (s 0x231 [(4,f 0x16890245313678),(5,f 0x16890254313678),(6,g 0x746 [0x3018620378913546,0x5016430268913578,0x8016430268913548])]) [(c17,[0xa200040069]),(c10,[0x91ea251513d,0x91da351514c]),(c48,[0xf103e,0xf104d]),(c89,[0x6b]),(c33,[0x91ac106366d,0x91ac006466e]),(c5,[0xc2ddce5547c,0xb2ddce5557d]),(c198,[0xa9b2433338b,0xa9b2432438c])]
private def c266 := ck 11 0x50600458004e23 (s 0x140 [(2,g 0x264 [0x1021340689a35467,0x7027340689a13546,0x80289a0431635467]),(5,f 0x21340689a15376),(6,f 0x21340689a35467)]) [(c167,[0x3c,0x4b]),(c32,[0xef3c0004f188]),(c278,[0xf103e,0xf104d]),(c358,[0x6b]),(c66,[0xd12c0004f17a]),(c77,[0x89]),(c36,[0xf1bac115537b]),(c80,[0xa11b2e3338a]),(c129,[0xddd33399]),(c143,[0xe0200ed1045e,0xe020fed1055f]),(c179,[0x7c,0xf100007d]),(c229,[0x8b,0xf100008c]),(c230,[0xddd3249a,0xddd2259b]),(c40,[0x8bb0006578e]),(c79,[0x9021000e519d])]
private def c267 := ck 10 0x1007f006323 (g 0x240 [0x1014360453916837,0x3012360453916837,0x5016340683912537]) [(c18,[0x9f2f30f503c,0x9f2e40f504b,0x910f30e513d,0x910e40e514c]),(c70,[0xfffb007f22f]),(c251,[0xf103e,0xf104d]),(c144,[0xbb2f3337a])]
private def c361 := ck 10 0x1002cf006323 (g 0x250 [0x1015360548916437,0x3012360548916437,0x4016350648912437]) [(c14,[0x9f2200f504b,0xcf13be1523e]),(c27,[0xba215214c,0xf1ee1c5022f]),(c15,[0xee3df1e5179,0xfb20dd2538a]),(c381,[0xf104d]),(c48,[0xecff5f4f17a,0xfacb424338c]),(c57,[0xbfb2e2277f,0xecf20ff78e])]
private def c293 := ck 10 0x1064f006323 (g 0x130 [0x2023490371635486,0x4021490371635486,0x5021630684915437]) [(c136,[0xee2204b]),(c69,[0xff2c00e063d]),(c21,[0xf10eed1064c]),(c103,[0xc1d21c5022f]),(c22,[0xcf1d1e7f23e]),(c348,[0xf104d]),(c161,[0xa10f1e527a]),(c216,[0xcffed5067f]),(c57,[0xecf30ff68e])]
private def c294 := ck 10 0x1101c7006307 (g 0x51 [0x2036891254615347,0x4021530468916347,0x9021531634745986]) [(c27,[0xbaf35314c]),(c117,[0xf103e]),(c176,[0xf104d]),(c48,[0xedfe5d4117a]),(c5,[0xddd3248b]),(c161,[0xd1ddd3537d]),(c99,[0xddd1358c]),(c33,[0x92ac105367f]),(c147,[0xd11ddd2538e])]
private def c34 := ck 10 0xd004f006323 (s 0x130 [(2,g 0x475 [0x1023790341635786,0x8023790348616357,0x9023490371635786]),(4,f 0x21630687914537),(5,f 0x21630687915437)]) [(c110,[0x3c,0x4b]),(c21,[0xf1e1dd1063d,0xf1d1ed1064c]),(c62,[0xff20bd3322f]),(c74,[0xfeff503e,0xefff504d]),(c89,[0x900000077a]),(c57,[0xbfb2e2277c,0xbeb2e3277d]),(c147,[0xd10ddd1648b,0xc10ddd1658c])]
private def c162 := ck 10 0x110047306307 (g 0x471 [0x2012430268914536,0x3012730268914536,0x5016890214326357]) [(c117,[0x3d,0x4c,0xf103e,0xf104d]),(c93,[0xf10ddd3336c]),(c194,[0x6d,0xf100006e]),(c57,[0xe1f200007c,0xe1fc00068b,0xd10200007d,0xd10c00068c]),(c89,[0x7f,0xa0000068e])]
private def c326 := ck 11 0x5040047800c623 (s 0x240 [(1,f 0x16340689a14537),(3,g 0x354 [0x2016340689a12537,0x6012340689a16537,0x7012340689a16357]),(5,f 0x16340689a12537)]) [(c341,[0x3c,0x4b]),(c191,[0xe020fdd1063d,0xe020eed1064c]),(c67,[0xef3c000e0688]),(c190,[0xf102f]),(c312,[0xf103e,0xf104d]),(c66,[0xd12c000ff67a]),(c78,[0x89]),(c267,[0x8a]),(c58,[0xea22c2d33399]),(c361,[0x7c,0xf100007d]),(c293,[0x8b,0xf100008c]),(c294,[0xddd3249a,0xddd2259b]),(c141,[0xf1bac114277f]),(c34,[0x8e]),(c162,[0xf1b1000ff69d])]
private def c180 := ck 10 0x484e300a227 (g 0x231 [0x4018760245313946,0x5018760254313946,0x9018760294313546]) [(c3,[0xffb051e214c,0xc111e2188]),(c71,[0xe02f1e1f23e]),(c68,[0xf104d,0xd11100f1089]),(c196,[0xbff4f4006b]),(c15,[0xfa30dd2536c]),(c105,[0xddd3337b]),(c6,[0x92d0ce5547c]),(c48,[0xf9cb504356e,0xacb104378e]),(c147,[0xddd2437d,0xd00ddd2738f])]
private def c108 := ck 10 0x30053306307 (g 0x471 [0x2012690245314386,0x3014530216926837,0x5012690275314386]) [(c21,[0x3d,0x4c,0xf103e,0xf104d]),(c61,[0xf10ddd3336c]),(c105,[0xf192ee3245e,0xf192ee2255f]),(c140,[0x6d,0xf100006e]),(c57,[0xe1ec10068b,0xd1ec20068c]),(c89,[0xf10000007f]),(c159,[0x8e])]
private def c231 := ck 10 0x150057006323 (g 0x240 [0x1016890453614387,0x3016890453612387,0x5017860438912536]) [(c30,[0x3c,0x4b,0xe020000f13d,0xe020000f14c]),(c62,[0xe02bb23322f]),(c215,[0xf103e,0xf104d]),(c17,[0xe2b0004f27a]),(c48,[0x8cc114286d,0xfacb114288b,0x8cc024286e,0xfacb024288c])]
private def c130 := ck 11 0x4240053800c623 (s 0x240 [(1,f 0x17860439a14536),(3,g 0x102 [0x4017860239a14536,0x701687023540639a,0xa01786023541639a]),(5,f 0x17860439a12536)]) [(c118,[0x3c,0x4b]),(c274,[0x3d,0x4c]),(c28,[0xd03c0004f188]),(c41,[0xee130bd3322f]),(c195,[0xf103e,0xf104d]),(c145,[0xa0000067a]),(c79,[0xf10000e0289]),(c36,[0xf1aac116536c]),(c179,[0xf10006d,0xff20006e]),(c361,[0xf10007c,0xff20007d]),(c180,[0xf100f10009a,0xf10ff20009b]),(c34,[0x8e]),(c108,[0xf1b1000ff69d]),(c231,[0x8f]),(c77,[0x9f22000f509e])]
private def c50 := ck 10 0x7806300a287 (s 0x231 [(4,f 0x16780245313968),(5,f 0x16780254313968),(9,g 0x473 [0x5016730296813578,0x6018730296813546,0x8016730296813548])]) [(c10,[0xc1bd23e713d,0xb1bd33e714c]),(c216,[0xf103e,0xf104d]),(c159,[0x6b]),(c75,[0x89]),(c1,[0x910c4d3336c]),(c6,[0x91c0ce5745e,0x91cfce5755f]),(c33,[0xc1dfed4086d,0xb1d0ed4086e]),(c111,[0xddd3247c,0xddd2257d])]
private def c268 := ck 11 0x2c0071800c623 (s 0x240 [(1,f 0x17860453a14396),(3,f 0x17860453a12396),(5,g 0x104 [0x2017860253a14396,0x7016870693a12534,0xa01786125341693a])]) [(c169,[0x3c,0x4b]),(c47,[0xdf2ba007512e]),(c213,[0x3d,0x4c]),(c44,[0xfe0fb008f22f]),(c279,[0xf103e,0xf104d]),(c359,[0x7a]),(c66,[0xf10000e0289]),(c80,[0x912b2e3336c]),(c267,[0x7b]),(c228,[0xf100ddd3245e,0xf100ddd2255f]),(c229,[0xf10006d,0xff20006e]),(c293,[0xf10007c,0xff20007d]),(c50,[0x9ba0006578e]),(c108,[0xf1b0000ff79d]),(c78,[0x9f22000f509e])]
private def c45 := ck 10 0x4804ba0a307 (s 0x392 [(4,f 0x16720354912378),(5,f 0x16720345912378),(7,g 0x461 [0x3018720367912354,0x5018790214323567,0x7018720347912354])]) [(c23,[0xc0004f1f13d,0xb0005f1f14c]),(c120,[0xf9f1007103e,0xf9f1007104d]),(c147,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c65,[0xd111f1ff28b,0xc111f2ff28c]),(c89,[0xaa0004178d,0xeaa0006178f])]
private def c269 := ck 11 0x43200518014427 (s 0x231 [(4,f 0x187602453139a6),(5,f 0x187602543139a6),(9,g 0x473 [0x501673029a613578,0x601873029a613546,0x801673029a613548])]) [(c214,[0xf1000dd3033d,0xf1000ed2034c]),(c31,[0xf188]),(c280,[0xf103e,0xf104d]),(c145,[0x6b]),(c87,[0xe0289]),(c66,[0x98]),(c58,[0xe914c2d3336c]),(c129,[0xf100ddd3337b]),(c227,[0xf1ddd3245e,0xf1ddd2255f]),(c294,[0xf100ddd3336d,0xf100ddd2436e]),(c230,[0xf100ddd3337c,0xf100ddd2437d]),(c180,[0x9a,0xf100009b]),(c40,[0xe9ba0008578e]),(c45,[0x8211000f508f]),(c50,[0xe020000009e])]
private def c327 := ck 11 0x4660041800c623 (s 0x230 [(1,g 0x483 [0x5016830679a13587,0x6017830679a13546,0x7016830679a13547]),(4,g 0x854 [0x3016830679a12487,0x6016530679a12487,0x7017530679a12486]),(5,g 0x845 [0x3016830679a12587,0x6016430679a12587,0x7017430679a12586])]) [(c36,[0x2d,0x3c,0x4b,0xf1aac116536c,0xf1aac106546d,0xf1aac006556e]),(c73,[0xa92133312e,0xa92143213d,0xa92242214c,0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c141,[0xf102f,0xf103e,0xf104d,0xf1bac114277b,0xf1bac104377c,0xf1bac004477d]),(c360,[0x7a]),(c146,[0x89,0xa9b0006579e]),(c50,[0x9ba0006578a,0xe1100000099,0x9ba0f16578b,0xe110f10009a,0x9baff26578c,0xe11ff20009b])]
private def c100 := ck 11 0xec0041800c623 (s 0x230 [(1,g 0x486 [0x3017830697a13546,0x5016430697a13587,0x7016430697a13547]),(4,g 0x856 [0x3017830697a12456,0x4016530697a12487,0x7016530697a12457]),(5,g 0x846 [0x3017830697a12546,0x5016430697a12587,0x7016430697a12547])]) [(c37,[0x2d,0x3c,0x4b]),(c54,[0x8111100e512e,0x8111100e513d,0x8111100e514c]),(c124,[0xf1ffef502f,0xf1feff503e,0xf1efff504d]),(c160,[0x7a,0x89]),(c85,[0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c80,[0x912b2e3336c,0x912b2e3246d,0x912b2e2256e]),(c34,[0x7b,0x8a,0xf10007c,0xf10008b,0xff20007d,0xff20008c]),(c45,[0x9102000f5099,0x91020f1f509a,0x9102ff2f509b])]
private def c328 := ck 11 0x4ac0041800c463 (s 0x230 [(1,g 0x41 [0x50341605317687a9,0x60341713546687a9,0x70341613547687a9]),(4,g 0x51 [0x40351604217687a9,0x60351712456687a9,0x70351612457687a9]),(5,g 0x41 [0x50341605217687a9,0x60341712546687a9,0x70341612547687a9])]) [(c53,[0x2d,0x3c,0x4b,0xf12e,0xf13d,0xf14c]),(c281,[0xf102f,0xf103e,0xf104d]),(c360,[0xf10c000ff67a]),(c160,[0xff289,0xf1000ff298]),(c129,[0xf100ddd3335d,0xddd3336c,0xf100ddd3245e,0xddd3246d,0xf100ddd2255f,0xddd2256e]),(c162,[0xf1b1000ff67b,0xf1b10f1ff67c,0xf1b1ff2ff67d]),(c108,[0xe2b1000ff68a,0xf1b0000ff799,0xe2b10f1ff68b,0xf1b00f1ff79a,0xe2b1ff2ff68c,0xf1b0ff2ff79b])]
private def c386 := ck 11 0x32c0041800c623 (s 0x394 [(5,g 0x240 [0x10168a0459614987,0x5017860498a12596,0x90168a0459612987]),(6,g 0x245 [0x17860498a12536,0x10168a0253614987,0x90168a0253612987]),(8,g 0x254 [0x17860538a12496,0x10168a0249615387,0x30168a0249612387])]) [(c43,[0x2d,0x3c,0x4b,0xd0030000f12e,0xd0030000f13d,0xd0030000f14c]),(c313,[0xf102f,0xf103e,0xf104d]),(c172,[0xfefb0008f27a]),(c160,[0xf1b00041089]),(c292,[0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c40,[0x7ab0007586c,0xe9ba00075899,0x7ab0f17586d,0xe9ba0f17589a,0x7abff27586e,0xe9baff27589b]),(c267,[0x7b,0xf10007c,0xff20007d]),(c231,[0x8a,0xf10008b,0xff20008c])]
private def c362 := ck 12 0x281300040c0018c23 (s 0x230 [(1,g 0x483 [0x501683069ab13587,0x601783069ab13546,0x701683069ab13547]),(4,g 0x583 [0x401683069ab12487,0x601783069ab12456,0x701683069ab12457]),(5,g 0x483 [0x501683069ab12587,0x601783069ab12546,0x701683069ab12547])]) [(c119,[0x2d,0x3c,0x4b]),(c245,[0x2e,0x3d,0x4c]),(c139,[0xcf3ba00075197]),(c314,[0xf102f,0xf103e,0xf104d]),(c406,[0x7a]),(c385,[0x89]),(c59,[0x98,0x8e222000f50ad]),(c265,[0xe0200ddd3335d,0xe0200ddd3245e,0xe0200ddd2255f]),(c266,[0x6c,0xf10006d,0xff20006e]),(c326,[0x7b,0xf10007c,0xff20007d]),(c130,[0x8a,0xf10008b,0xff20008c]),(c268,[0x99,0xf10009a,0xff20009b]),(c269,[0xf1f10000000a8,0xf1f100f1000a9,0xf1f10ff2000aa]),(c327,[0x8e]),(c100,[0x9d]),(c328,[0xac]),(c386,[0x9e])]
private def c270 := ck 10 0x7d3000367 (s 0x132 [(4,g 0x21 [0x6021470354923846,0x7021460354923847,0x9021460354723849]),(5,f 0x15460234703849),(8,f 0x18460234703549)]) [(c152,[0x3d,0xf103e]),(c177,[0x4c,0xe110000079,0xf104d,0xe1100f107a])]
private def c90 := ck 10 0x4804b0143a7 (s 0x132 [(4,f 0x14530237608719),(5,f 0x15430237608719),(9,g 0x475 [0x1014320357608739,0x6017320357806439,0x8017320357608439])]) [(c63,[0xd10200003d,0xc10300004c]),(c23,[0xf103e,0xf104d,0xa11110f308b,0xa11100f408c]),(c105,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d])]
private def c363 := ck 11 0xe00418078623 (s 0x371 [(4,s 0x71 [(2,f 0x681a1276913547),(4,g 0x465 [0x7021740681a13569,0x8021760481a13569,0x9021760491a13568]),(10,f 0x2186135471967a)]),(5,s 0x71 [(2,f 0x681a1276913457),(5,g 0x564 [0x7021750681a13469,0x8021760581a13469,0x9021760591a13468]),(10,f 0x2186134571967a)]),(6,s 0x32 [(4,f 0x13540681a12369),(5,f 0x13450681a12369),(10,g 0x465 [0x1234135681963a,0x801236135691843a,0x901236135681943a])])]) [(c149,[0x2d,0x3c,0x4b]),(c175,[0x2e,0x3d,0x4c]),(c95,[0xffe0ffe8f12f,0xffe0fef8f13e,0xffe0eff8f14d,0xf10000f199,0xf10f10f19a,0xf1ff20f19b]),(c270,[0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c90,[0xe20000f16c,0xf10000f17b,0xf10000f18a,0xe20f10f16d,0xf10f10f17c,0xf10f10f18b,0xe2ff20f16e,0xf1ff20f17d,0xf1ff20f18c])]
private def c163 := ck 9 0x20e742527 (f 0x14530217626438) [(c72,[0xf104d]),(c25,[0xf1ed2036c]),(c155,[0xddd3336e]),(c218,[0xeee33f107f])]
private def c232 := ck 10 0x108047504723 (s 0x32 [(4,f 0x12890453613267),(5,f 0x12890543613267),(9,g 0x142 [0x45361326724398,0x5013261536724398,0x7013262439835476])]) [(c137,[0xde3203c,0xee2204b,0xf100be3223e,0xf100ce2224d]),(c26,[0xf1bdf3337b,0xf1ddd3338a]),(c283,[0xf1fd2d2216d,0xf1ed2d3216e]),(c163,[0xf1e027c,0xf10008b,0xff2e027d,0xff20008c]),(c128,[0xf17f,0xe118e])]
private def c205 := ck 10 0x48063a0a247 (g 0x461 [0x3014530218727639,0x5018720356712934,0x7014530218727439]) [(c84,[0xc1102f1f13d,0xb1103f1f14c,0xc121df1f46d,0xb121df1f56e]),(c209,[0xf103e,0xf104d]),(c26,[0xf1ddd3335d,0xddd3337b]),(c163,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c128,[0x8d,0xe020000008f])]
private def c398 := ck 11 0x4060041a418623 (s 0x392 [(4,g 0x741 [0x50149a0218623576,0x60149a0218623546,0x9018620679a12354]),(5,g 0x751 [0x40159a0218623476,0x60159a0218623456,0x9018620679a12345]),(10,g 0x471 [0x3018620673a12354,0x50143a0218623576,0x60143a0218623546])]) [(c170,[0x2d,0x3c,0x4b,0xf100000e022f,0xf100000e023e,0xf100000e024d]),(c153,[0xf100c1c3312e,0xf100c1d3213d,0xf100c2d2214c,0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c232,[0x6c,0x7b,0xf10006d,0xf10007c,0xff20006e,0xff20007d]),(c205,[0xf1000e028a,0xf100000099,0xf10f1e028b,0xf10f10009a,0xf1ff2e028c,0xf1ff20009b]),(c291,[0xe11000e028e,0xe110000009d,0xe02000e028f,0xe020000009e])]
private def c295 := ck 10 0x1001c3008767 (f 0x13460218903547) [(c7,[0xf103e]),(c351,[0xf104d]),(c177,[0xe11000007c]),(c18,[0xa11111f208b]),(c106,[0xe1100007d]),(c84,[0xa11102f208c]),(c5,[0x7e,0xf10000007f])]
private def c296 := ck 10 0x1d3018367 (g 0x41 [0x2035460741912438,0x5021460381905347,0x9021460354718349]) [(c152,[0x3d]),(c63,[0x4c]),(c92,[0xf103e,0xa11110f308b]),(c84,[0xf104d,0xa11100f408c]),(c15,[0xee3d00f507e,0xde3d00f607f])]
private def c329 := ck 11 0x50001c98000667 (s 0x132 [(4,g 0x21 [0x6021470389a23546,0x7021460389a23547,0xa02146035472389a]),(5,f 0x1546023470389a),(8,f 0x189a0234603547)]) [(c246,[0x3d,0xf103e]),(c315,[0x4c,0xf104d]),(c295,[0x79,0xf107a]),(c296,[0x88,0xf1089]),(c270,[0x8b]),(c51,[0xddd3249a]),(c80,[0x8c]),(c153,[0x9b]),(c58,[0xdc33f200007e,0xcc33f300007f]),(c9,[0x8d,0xf10000008e])]
private def c233 := ck 10 0x18647004723 (f 0x13490217635486) [(c135,[0x9f1051f204b]),(c10,[0x921b1142179]),(c110,[0xfffb007f23e]),(c316,[0xf104d]),(c163,[0xf1e027a]),(c5,[0xf10dce3246d]),(c140,[0xf1eddd3266e]),(c24,[0xd1eeee4f78e])]
private def c387 := ck 9 0xe0d602527 (f 0x14530217634687) [(c218,[0xf104d,0xeee33f107a,0xbbb242437d])]
private def c234 := ck 10 0x1280d3004a27 (f 0x14530217634698) [(c23,[0x920211e2179]),(c5,[0xa1a0f155188]),(c317,[0xf104d]),(c74,[0xe027a]),(c163,[0x89]),(c3,[0xf1f1ed2036c]),(c194,[0xf10ddd3336e]),(c24,[0xa0bb404448c]),(c387,[0x7f])]
private def c91 := ck 10 0xe804700a247 (g 0x481 [0x3014530216736978,0x5016970214335876,0x7014530216734796]) [(c5,[0x9093233213d,0x9093332214c,0xddd3246d,0xddd2256e]),(c24,[0xf103e,0xf104d,0xa1bb105368b,0xa1bb005468c]),(c128,[0x89]),(c173,[0xddd3337b]),(c387,[0xf10000007c,0xf1f100007d])]
private def c235 := ck 11 0x50600438008e23 (s 0x32 [(4,f 0x13540689a12367),(5,f 0x13450689a12367),(10,g 0x465 [0x1234135673689a,0x701356123473689a,0x801236135673489a])]) [(c167,[0xde3203c,0xee2204b]),(c31,[0x803a00055179]),(c90,[0xf10000f188]),(c252,[0xf103e,0xf104d]),(c232,[0x7a]),(c34,[0xeffb0008f289]),(c9,[0xef30dce3338a]),(c56,[0xf1ddd33399]),(c257,[0xe02fddd2266d,0xe02eddd3266e]),(c179,[0xf100dce3247c,0xf100dce2257d]),(c233,[0x8b,0xf100008c]),(c234,[0xf1000f10009a,0xf100ff20009b]),(c91,[0xe2000000f18e]),(c79,[0x9110000e619d])]
private def c236 := ck 10 0x4856300a247 (g 0x461 [0x3014530218736749,0x5014930218734765,0x9014530218734769]) [(c69,[0x902f141003d]),(c23,[0x900051e214c,0xa11111e2188]),(c209,[0xf103e]),(c65,[0xf104d,0xd11100f1089]),(c16,[0xf1d0ee5f35d,0xd2e0ee5f37b]),(c24,[0x90ab505355f,0x9fbb505357d,0xa1bb105368d,0xafbb105388f])]
private def c206 := ck 11 0x40600538018623 (s 0x143 [(0,g 0x71 [0x2013540639a12768,0x40139a0218635476,0xa0135402186367a9]),(2,g 0x270 [0x1018670639a12453,0x40139a0681735476,0x60139a0681724536]),(5,f 0x139a0217615368),(7,f 0x139a0218635476),(8,f 0x139a0217635486)]) [(c150,[0x3c,0x4b]),(c47,[0xf1000000f12e]),(c308,[0x3d,0x4c]),(c90,[0xf10000f188]),(c170,[0xf100000e022f]),(c253,[0xf103e,0xf104d]),(c45,[0xf1000e0289]),(c179,[0xf100dce3336d,0xf100dce3337c,0xf100dce2436e,0xf100dce2437d]),(c236,[0xf10f10009a,0xf1ff20009b]),(c113,[0xea3bb115268e,0xda3bb116268f]),(c78,[0x9020000f609d,0x9f20000f709e])]
private def c330 := ck 11 0xe00718018623 (s 0x471 [(3,g 0x612 [0x4018620673a35469,0x7018620693a14537,0x9018620673a14539]),(5,f 0x143a0218635769),(6,f 0x143a0218635469)]) [(c210,[0x3c,0x4b]),(c175,[0x2e]),(c247,[0x3d,0x4c]),(c32,[0x8211000e5188]),(c37,[0xffffb008f22f]),(c318,[0xf103e,0xf104d]),(c205,[0xf1000e0289]),(c9,[0xff20dce3336c,0xfe30dce3337b]),(c296,[0xf100ddd3245e,0xf100ddd2255f]),(c233,[0xf10006d,0xf10007c,0xff20006e,0xff20007d]),(c77,[0x9020000f609d,0x9f20000f709e])]
private def c331 := ck 11 0x4a200518014447 (s 0x461 [(3,f 0x145302187367a9),(5,g 0x312 [0x501432039a715678,0x80143203567387a9,0x90143203567187a9]),(7,f 0x145302187347a9)]) [(c248,[0xf1000dd3033d,0xf1000ed2034c]),(c95,[0xf188]),(c67,[0x911000050097]),(c319,[0xf103e,0xf104d]),(c124,[0xe0289]),(c205,[0x98]),(c56,[0xf1f1ddd3335d,0xf100ddd3337b]),(c234,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c295,[0xddd3246d,0xddd2256e]),(c236,[0x9a,0xf100009b]),(c91,[0x8d,0xe020000008f])]
private def c364 := ck 11 0xce00418018623 (s 0x381 [(4,s 0x81 [(2,f 0x697a1286713548),(4,g 0x73a [0x50213a0457617968,0x6021360453a17968,0x9021760453a13968]),(10,f 0x21761354868a79)]),(5,s 0x81 [(2,f 0x697a1286713458),(5,g 0x73a [0x40213a0547617968,0x6021360543a17968,0x9021760543a13968]),(10,f 0x21761345868a79)]),(6,g 0x4a0 [0x301354021763697a,0x5017960213435a76,0x7013540217634796])]) [(c9,[0x8f2a3223302d,0x8f2a3233203c,0x8f2a3332204b,0x81093133312e,0x81093143213d,0x81093242214c,0xf100ddd3335d,0xff20dce3336c,0xf100ddd3245e,0xff20dce3246d,0xf100ddd2255f,0xff20dce2256e]),(c113,[0xf102f,0xf103e,0xf104d,0xea3bb115268a,0xea3bb105368b,0xea3bb005468c]),(c291,[0xe11000e0289]),(c91,[0xf1000000f17b,0xf100000099,0xf1000f10f17c,0xf10f10009a,0xf100ff20f17d,0xf1ff20009b]),(c146,[0xaaa0005769e])]
private def c399 := ck 12 0x280380040c0030c23 (s 0x230 [(1,s 0x473 [(1,f 0x1453069ab13768),(5,f 0x1753069ab13768),(6,g 0x163 [0x401453069ab17368,0x701863069ab35467,0x9019ab0354617368])]),(4,s 0x120 [(4,g 0x365 [0x702173069ab14568,0x802183069ab14567,0x902176039ab14568]),(7,f 0x2453069ab12768),(8,f 0x2453069ab12867)]),(5,s 0x120 [(5,g 0x364 [0x702173069ab15468,0x802183069ab15467,0x902176039ab15468]),(7,f 0x2543069ab12768),(8,f 0x2543069ab12867)])]) [(c183,[0x2d,0x3c,0x4b]),(c275,[0x2e,0x3d,0x4c]),(c139,[0xf10000000f188]),(c363,[0x97]),(c352,[0xf102f,0xf103e,0xf104d]),(c398,[0x89]),(c100,[0xefffb0009f298]),(c329,[0xe0200ddd3335d,0xe0200ddd3245e,0xe0200ddd2255f]),(c235,[0x6c,0x7b,0xf10006d,0xf10007c,0xff20006e,0xff20007d]),(c206,[0x8a,0xf10008b,0xff20008c]),(c330,[0x99,0xf10009a,0xff20009b]),(c331,[0xf10f1000000a8,0xf10f10f1000a9,0xf10f1ff2000aa]),(c364,[0x9d,0xf100000009e]),(c59,[0x8f130000f60ac,0x8e130000f70ad])]
private def c297 := ck 10 0x10045300626f (s 0x31 [(2,f 0x32160431735498),(5,g 0x52 [0x3043160521735498,0x6038940521713456,0x7038940521613457]),(6,f 0x21340361735498),(7,f 0x21340371635498),(8,g 0x250 [0x1034980451605317,0x3032160431705498,0x4034980421605317])]) [(c307,[0x4c]),(c29,[0xe11000f179,0xe11f10f188]),(c71,[0xf104d,0xd00f405f,0xd00f406e]),(c16,[0xb1110207a,0xb11003089,0xbd114207e,0xbd104308d,0xfbd115207f,0xfbd105308e])]
private def c332 := ck 11 0x422085180004af (s 0x132 [(4,g 0x573 [0x40147602378039a4,0x60145602378039a4,0x80145802376039a4]),(5,g 0x796 [0x3015430237804a96,0x8015430239604a98,0xa015430239604a78]),(9,g 0x573 [0x4019a40237603478,0x6019a40237803456,0x8019a40237603458])]) [(c321,[0x4c,0xf104d]),(c297,[0x6a,0xf106b]),(c114,[0x8211111f2088,0x9111110f3097,0x721111102089,0x811111003098]),(c51,[0xf100ddd3336c,0xddd3246d]),(c41,[0xf100005f,0xf1f100007d]),(c153,[0xf100006e]),(c56,[0xeff40000008d,0xfff30f10009c,0xcf140000008f,0xdf130f10009e]),(c85,[0xe2f10f10008e,0xf1f10000009d])]
private def c365 := ck 10 0x10045330620f (s 0x132 [(4,f 0x16230271435498),(5,g 0x234 [0x6015420389416327,0x7015420389416237,0x8016230289415427]),(6,f 0x17230263435498),(7,f 0x16230273435498),(8,g 0x360 [0x1017260235413498,0x4017260235416498,0x5018940271623456])]) [(c71,[0xf14c,0xff24d]),(c15,[0xe11000f179,0xe11f10f188,0xe1100ff27a,0xe11f1ff289]),(c60,[0xc02f3fe035d,0xc03f2fe036c,0xc11e3fe045e,0xc12e2fe046d]),(c283,[0xf100005f,0xf100006e]),(c57,[0xe1fc00067e,0xe1ec10068d,0xe0fc00077f,0xe0ec10078e])]
private def c148 := ck 10 0x80d3c04b07 (g 0x690 [0x2014530217626438,0x4014530217628349,0x7017920354612834]) [(c10,[0xd10f305a]),(c116,[0xf104d]),(c5,[0x90f15025c]),(c15,[0xf100ed2036c]),(c14,[0xd102df1f48b]),(c57,[0xf10ddd3336e]),(c254,[0xff2ff28c]),(c147,[0x7e]),(c163,[0x8d]),(c24,[0xcfee5d5117f]),(c161,[0x8e])]
private def c237 := ck 11 0x42400478024623 (s 0x240 [(1,g 0x81 [0x40619a1436835487,0x7045370619a14368,0xa0453614378168a9]),(3,g 0x81 [0x40619a1236835487,0x7045370619a12368,0xa0453612378168a9]),(5,g 0x180 [0x2043680619a25378,0x7043680619a12537,0x9043780689a12536])]) [(c118,[0xde3203c,0xee2204b,0xf1000dd3213d,0xf1000ed2214c]),(c31,[0x811b00065069,0x802a0006516a]),(c41,[0xf1f1b1c3322f]),(c255,[0xfeff503e,0xefff504d]),(c232,[0xf106b]),(c66,[0xd12b0000f67a]),(c58,[0xa02b2e3338a,0xa02c2d33399]),(c365,[0xf10fddd2267c,0xf10eddd3267d]),(c148,[0x82110f1e518b,0x91110f1f509a,0x8211ff2e518c,0x9111ff2f509b]),(c34,[0x8e,0xf19d]),(c77,[0x8202000e518f,0x9102000f509e])]
private def c181 := ck 10 0x1d3c06307 (s 0x51 [(2,f 0x38291254615347),(4,f 0x21640382915347),(9,g 0x430 [0x6021541634728359,0x7021541643728359,0x8021641534728459])]) [(c16,[0xffd05f1f14c]),(c69,[0xf103e]),(c120,[0xe9fe407104d]),(c84,[0xd111df1f48b]),(c284,[0xe1f2ff28c]),(c48,[0xedfe5d4117e,0xddfe5d5117f]),(c161,[0xa10000508d,0xa00000608e])]
private def c333 := ck 11 0x406004d8024623 (s 0x240 [(1,g 0x64 [0x7014370619a35468,0x8014380619a35467,0xa019a61437635468]),(3,g 0x67 [0x4012370619a35468,0x801237045380619a,0xa019a60453712386]),(5,g 0x167 [0x2017340619a25386,0x8017340619a12538,0x90169a0438612537])]) [(c47,[0x2d,0xf1000000f12e]),(c150,[0xde3203c,0xee2204b,0xf1000dd3213d,0xf1000ed2214c]),(c153,[0xf100b1c3322f]),(c322,[0xfeff503e,0xefff504d]),(c66,[0xe11b0004f26b,0xd12b0004f27a]),(c80,[0xa11b2e3338a,0xa11c2d33399]),(c297,[0xf100ddd3245e,0xf100ddd2255f]),(c181,[0x82110f1e518b,0x91110f1f509a,0x8211ff2e518c,0x9111ff2f509b]),(c78,[0x8211000e518e,0x9111000f509d,0x8202000e518f,0x9102000f509e])]
private def c182 := ck 11 0x220051e014607 (s 0x231 [(4,g 0xa70 [0x2016720318724539,0x6016a20318724539,0x8018a20316724539]),(5,g 0xa70 [0x2016720318725439,0x6016a20318725439,0x8018a20316725439]),(10,g 0x473 [0x5016730293a13578,0x6018730293a13546,0x8016730293a13548])]) [(c32,[0x69]),(c114,[0xb00005f1f13d,0xa00006f1f14c]),(c184,[0xf103e,0xf104d]),(c67,[0xf106b]),(c58,[0xf1f1ddd3335d,0xf100ddd3337b]),(c80,[0xf100ddd3336c]),(c148,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c181,[0x6d,0xf100006e]),(c219,[0xd111f1ff29a,0xc111f2ff29b]),(c79,[0x8d,0xe020000008f]),(c66,[0x9c,0xe020000009e]),(c45,[0x8e]),(c205,[0x9d])]
private def c400 := ck 12 0x211280040c0088c23 (s 0x62 [(7,s 0x236 [(1,g 0x4b3 [0x135406987163ba,0x50135b06987163ba,0xa0163b069871354a]),(4,g 0x5b3 [0x124506987163ba,0x40124b06987163ba,0xa0163b069871245a]),(5,g 0x4b3 [0x125406987163ba,0x50125b06987163ba,0xa0163b069871254a])]),(9,s 0x236 [(1,g 0x4b3 [0x135406789163ba,0x50135b06789163ba,0xa0163b067891354a]),(4,g 0x5b3 [0x124506789163ba,0x40124b06789163ba,0xa0163b067891245a]),(5,g 0x4b3 [0x125406789163ba,0x50125b06789163ba,0xa0163b067891254a])]),(11,s 0x36 [(1,g 0x483 [0x5126ba1387635896,0x7126ba1389635476,0x9126ba1387635496]),(4,g 0x840 [0x501678126ba35896,0x701698126ba35476,0x901678126ba35496]),(5,g 0x850 [0x401678126ba34896,0x701698126ba34576,0x901678126ba34596])])]) [(c101,[0x2d,0x3c,0x4b,0xf10000000f12e,0xf10000000f13d,0xf10000000f14c]),(c139,[0x78,0xf10000000f179]),(c353,[0xffef502f,0xfeff503e,0xefff504d]),(c385,[0xf106b,0xf10000f1089]),(c398,[0xf107a]),(c332,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c237,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c333,[0x7b,0xf10007c,0xff20007d]),(c182,[0x72111000e5199,0x81111000f50a8,0x721110f1e519a,0x811110f1f50a9,0x72111ff2e519b,0x81111ff2f50aa]),(c59,[0x72021000e519d,0x81021000f50ac,0x72003000e519f,0x81003000f50ae]),(c100,[0xf100000009e,0xf100000f1ad])]
private def c298 := ck 10 0x653006367 (s 0x231 [(4,g 0x150 [0x4024160384905317,0x6024560384905317,0x7024570384905316]),(5,g 0x180 [0x4025430613807149,0x6025430684907138,0x7025430613807849]),(8,g 0x150 [0x4028430531607149,0x6028430531706549,0x7028430531607549])]) [(c152,[0x3d]),(c29,[0x4c,0xe110000079]),(c98,[0xf103e,0xd10f305e,0xd10f306d]),(c15,[0xf104d,0xe1100f107a,0xd00f405f,0xd00f406e,0xe1d00f507e,0xe0d00f607f])]
private def c334 := ck 11 0x220c5180006a7 (s 0x132 [(4,g 0x573 [0x401476023780394a,0x601456023780394a,0x801458023760394a]),(5,g 0x974 [0x301543023760874a,0x601543023960874a,0x801543023980674a]),(9,g 0x574 [0x301943023760874a,0x601943023560874a,0x801943023580674a])]) [(c249,[0x3d,0xf103e]),(c197,[0x4c,0xd1110000088,0xf104d,0xd11100f1089]),(c298,[0x6a,0xf106b]),(c83,[0xf100ddd3336c]),(c94,[0x5e,0xf10000007c]),(c270,[0x6d]),(c58,[0xf100005f,0xf1f100007d,0xd11f200008d,0xdf1f400008f]),(c80,[0xf100006e,0xd10f300008e]),(c20,[0x9d])]
private def c366 := ck 10 0x653306307 (s 0x41 [(2,g 0x152 [0x3038491342614527,0x6038491452724356,0x7038491452624357]),(5,g 0x523 [0x1026150384914327,0x6021650384914327,0x7021750384914326]),(8,g 0x823 [0x1026180354914327,0x6021680354914327,0x7021780354914326])]) [(c69,[0x3d,0xf103e]),(c16,[0xfb041e214c,0xc111e2179,0xfa041e224d,0xb111e227a]),(c96,[0xd03fe035d,0xe02fe036c]),(c105,[0xf192ee3245e,0xf1a1ee3246d]),(c57,[0xf100005f,0xf100006e,0xe1f200007e,0xe0f300007f]),(c196,[0xcff3f4008d,0xcff2f5008e])]
private def c238 := ck 11 0x2c00478060623 (s 0x140 [(2,g 0x84 [0x20691a2436835487,0x7024370691a35486,0xa024361968a35487]),(3,g 0x87 [0x2045360731a12869,0x4021370691a35486,0xa02136045371968a]),(5,g 0x286 [0x43780621a15369,0x1026340691a15378,0x7026340691a12735]),(9,g 0x173 [0x2027860431a35496,0x8021340681a35496,0xa021340687a35496]),(10,g 0x84 [0x20634a1286935487,0x7021960734a35486,0xa0219634a8635487])]) [(c169,[0xde3203c,0xee2204b]),(c55,[0xf19c00065069]),(c47,[0xdf2ba007512e]),(c192,[0x3d,0x4c]),(c90,[0xe20000f16a]),(c67,[0xfe3c000e0679]),(c56,[0xdfe24cc3322f,0xe0f3ddd33399]),(c156,[0xfe0f4cd3223e,0xfe0f4dd2224d,0xf10ddd3249a,0xf10ddd2259b]),(c34,[0xffec0008f16b,0xf10000f19d]),(c78,[0xf107a,0x9100000f709e]),(c366,[0xf10fddd2267c,0xf10eddd3267d]),(c180,[0xf10dce3248b,0xf10dce2258c]),(c76,[0x8bb0006668e])]
private def c335 := ck 11 0xe004d8060623 (s 0x240 [(1,g 0x164 [0x7017340691a35468,0x8018340691a35467,0xa0196a0437635468]),(3,s 0x357 [(2,f 0x12540691a35768),(4,f 0x12340691a35768),(8,g 0x61a [0x20196a0457623586,0x70196a0458612357,0x80196a0457612358])]),(5,g 0x61a [0x20196a0437625386,0x70196a0438612537,0x80196a0437612538])]) [(c131,[0x2d]),(c210,[0xde3203c,0xee2204b]),(c175,[0x2e]),(c250,[0x3d,0x4c]),(c32,[0xff2c0004f16a,0xfe3c0004f179]),(c85,[0xe0ff4bd3322f,0xf100dce33399]),(c199,[0xffe04cd3223e,0xffe04dd2224d,0xf1ddd3249a,0xf1ddd2259b]),(c77,[0xf106b,0xf107a,0x9110000f609d,0x9100000f709e]),(c20,[0xf1dce3338a]),(c298,[0xf100ddd3245e,0xf100ddd2255f]),(c236,[0xf1dce3248b,0xf1dce2258c])]
private def c207 := ck 11 0x12a00438044607 (s 0x483 [(5,g 0x178 [0x21670381a35896,0x2016720381a35896,0xa0167a0218335896]),(7,g 0x918 [0x21690381a35476,0x2016920381a35476,0xa0169a0218335476]),(9,g 0x718 [0x21670381a35496,0x2016720381a35496,0xa0167a0218335496])]) [(c28,[0xe02c00040069,0xef3c00040087]),(c90,[0xf100000078]),(c184,[0xb1111dd4033d,0xa1111ed4034c]),(c188,[0xf100000079]),(c200,[0xf103e,0xf104d,0x9111110f309a,0x9111100f409b]),(c79,[0xf10000f106b,0xf1089,0x9020000f609d,0x9000000f809f]),(c45,[0xf1000f107a,0x91f1000f709e]),(c20,[0xf1ddd3337b]),(c180,[0xf10ddd3336d,0xddd3338b,0xf10ddd2436e,0xddd2438c]),(c236,[0xf1ddd3337c,0xf1ddd2437d])]
private def c388 := ck 11 0x12e00418050623 (s 0x71 [(2,s 0x231 [(4,g 0x954 [0x30671a1396824987,0x60671a1356824987,0x80681a1358724967]),(5,g 0x945 [0x30671a1396825987,0x60671a1346825987,0x80681a1348725967]),(7,g 0x493 [0x50671a1359837869,0x60681a1398735467,0x80671a1354837869])]),(8,s 0x936 [(4,g 0x250 [0x1053680671a15498,0x3054980671a12368,0x4053680671a12498]),(5,g 0x240 [0x1043680671a14598,0x3045980671a12368,0x5043680671a12598]),(8,g 0x420 [0x1043680671a14538,0x3045380671a12368,0x5043680671a12538])]),(10,s 0xa31 [(4,g 0x954 [0x302176139684987a,0x602176135684987a,0x802186135874967a]),(5,g 0x945 [0x302176139685987a,0x602176134685987a,0x802186134875967a]),(7,g 0x493 [0x5021761359837869,0x6021861398735467,0x8021761354837869])])]) [(c20,[0xf19b1323302d,0xf19b1333203c,0xf19b1432204b,0xf18b1143312e,0xf18b1153213d,0xf18b1252214c,0xddd3335d,0xf1dce3337b,0xddd3245e,0xf1dce3247c,0xddd2255f,0xf1dce2257d]),(c76,[0xfdf1ffe8002f,0xfdf1fef8003e,0xfdf1eff8004d,0x7ab0007766c,0x8bb0005768a,0xe0200000099,0x7ab0f17766d,0x8bb0f15768b,0xe020f10009a,0x7abff27766e,0x8bbff25768c,0xe02ff20009b]),(c146,[0xf106b,0xf10000f1089,0xaaa0006669d,0xeaaa0006869f])]
private def c401 := ck 12 0x11680040c0180c23 (s 0x230 [(1,s 0xb81 [(0,g 0x478 [0x301376035481896a,0x501348035761896a,0x601346035481896a]),(7,g 0x476 [0x30137b035461896a,0x5013460357b1896a,0xb013460354b1896a]),(9,g 0x496 [0x30139b035461876a,0x5013460359b1876a,0xb013460354b1876a])]),(4,s 0x14a [(0,g 0x583 [0x4038760421b4896a,0x7038960421b4576a,0x9038760421b4596a]),(5,g 0x821 [0x4018760351b4896a,0x7018960351b24a67,0x9018760351b24a69]),(11,g 0x281 [0x4018760354b4896a,0x7018960354b24a67,0x9018760354b24a69])]),(5,s 0x15a [(0,g 0x483 [0x5038760521b5896a,0x7038960521b45a67,0x9038760521b45a69]),(4,g 0x821 [0x5018760341b5896a,0x7018960341b25a67,0x9018760341b25a69]),(11,g 0x281 [0x5018760345b5896a,0x7018960345b25a67,0x9018760345b25a69])])]) [(c185,[0x2d,0x3c,0x4b]),(c379,[0x78]),(c276,[0x2e,0x3d,0x4c]),(c139,[0xdf2aa0008516a,0xdd3ba00085188]),(c363,[0x79]),(c201,[0xfffffffe9f12f,0xffffffef9f13e,0xfffffeff9f14d,0xf1a8,0xf10f1a9,0xff20f1aa]),(c59,[0xf106b,0xf10000f1089,0x81110000f60ac,0x81f10000f80ae]),(c100,[0xffefc0009f17a,0xff20000f1ad]),(c334,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c238,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c335,[0x7b,0xf10007c,0xff20007d]),(c207,[0xf199,0xf10f19a,0xff20f19b]),(c388,[0x9e])]
private def c367 := ck 10 0x10004300e767 (g 0x240 [0x1013540341607189,0x3013540321607189,0x5012530431607189]) [(c142,[0xf103e,0xf104d,0xd11f205e,0xd11f206d,0xd02f205f,0xd02f206e]),(c29,[0xe11000007c,0xe11000f18b,0xd11100007d,0xd11100f18c])]
private def c299 := ck 10 0x5301e367 (s 0x231 [(4,g 0x136 [0x5015420381706319,0x7018360245307319,0x9018360245307139]),(5,g 0x136 [0x4014520381706319,0x7018360254307319,0x9018360254307139]),(8,g 0x640 [0x1013540281703419,0x3013540281703619,0x5016530281704319])]) [(c152,[0x3d,0x4c]),(c29,[0xfd21ef4f13e,0xfc21ff4f14d,0xfd22f10f15e,0xfd31f10f16d,0xe11f10f18b,0xfc22f20f15f,0xfc31f20f16e,0xd11f20f18c])]
private def c368 := ck 11 0x5000049800c667 (s 0x231 [(4,g 0x156 [0x24560389a05317,0x401356024170389a,0x701356024570389a]),(5,g 0x146 [0x25460389a04317,0x501346025170389a,0x701346025470389a]),(8,g 0x140 [0x50289a0351604317,0x60289a0354604317,0x70289a0354704316])]) [(c246,[0x3d,0x4c]),(c367,[0x79]),(c299,[0x88]),(c143,[0xf103e,0xf104d,0xd10f305e,0xd10f306d,0xd00f405f,0xd00f406e]),(c28,[0x7a,0xc0004007e,0xfc0005007f]),(c32,[0x89,0xc0004008d,0xfc0005008e]),(c298,[0x8b,0xf100008c]),(c297,[0x9a,0xf100009b])]
private def c369 := ck 11 0x42200418020ea7 (g 0x473 [0x5013760219a03578,0x6013780219a03546,0x8013760219a03548]) [(c367,[0x6a]),(c355,[0xf103e,0xf104d]),(c28,[0xf106b]),(c51,[0x6c]),(c227,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c295,[0x6d,0xf100006e]),(c197,[0xd111000008b,0xc111100008c]),(c114,[0x9111111f209a,0x9111102f209b]),(c31,[0x8d,0xe020000008f]),(c95,[0x8e]),(c55,[0x9d])]
private def c370 := ck 11 0x22005180606a7 (s 0x132 [(4,g 0x971 [0x301453023760871a,0x601453023960871a,0x801453023980671a]),(5,g 0x971 [0x301543023760871a,0x601543023960871a,0x801543023980671a]),(10,g 0x473 [0x501932035760873a,0x601932035460873a,0x801932035480673a])]) [(c249,[0x3d,0x4c]),(c299,[0x6a]),(c114,[0xf103e,0xf104d,0x9111110f309a,0x9111100f409b]),(c32,[0xf106b,0x9110000f609d]),(c83,[0x6c]),(c228,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c296,[0x6d,0xf100006e]),(c28,[0xef3c0004008d,0xcf3c0006008f]),(c90,[0x8e])]
private def c164 := ck 11 0x42a004380006a7 (s 0x132 [(4,g 0x21 [0x6026780369a12354,0x8028760369a12354,0xa02a960367812354]),(5,g 0x21 [0x6026780369a12345,0x8028760369a12345,0xa02a960367812345]),(6,g 0x473 [0x50169a0237603578,0x60169a0237803546,0x80169a0237603548])]) [(c126,[0x3d,0x4c,0xf103e,0xf104d]),(c28,[0xc0004006a,0xef3c00040088,0xb0004106b,0xef3b00041089]),(c58,[0xec23f200006d,0xd11f200008b,0xeb230200006e,0xc110200008c]),(c56,[0xf10000007c,0xfff30000009a,0xf1f100007d,0xfff3f100009b]),(c39,[0x9d,0xd2100000008f])]
private def c336 := ck 11 0x3a005180006a7 (s 0x132 [(4,f 0x1453023960876a),(5,f 0x1543023960876a),(9,g 0x473 [0x50196a0237603578,0x60196a0237803546,0x80196a0237603548])]) [(c220,[0x3d,0x4c,0xf103e,0xf104d]),(c32,[0xc0004006a,0xb0004106b]),(c31,[0x88,0xf1089]),(c121,[0x6c]),(c94,[0x5e,0xf100005f]),(c9,[0x6d,0xf100006e]),(c292,[0xf10000007c,0xf1f100007d]),(c56,[0xfff30f10009a,0xfff3ff20009b]),(c39,[0xd2f20000008f])]
private def c208 := ck 11 0x462004580006a7 (s 0x140 [(2,f 0x2453043760879a),(3,g 0x130 [0x201354023760879a,0x501376021540879a,0x701354021760879a]),(5,f 0x2153043760879a)]) [(c157,[0x3d,0x4c,0xf103e,0xf104d]),(c367,[0x6a,0xf106b]),(c90,[0x88,0xf1089]),(c129,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c80,[0xd10f300008b,0xc100300008c]),(c85,[0xf1f10f10009a,0xf1f1ff20009b])]
private def c371 := ck 11 0xe2005180006a7 (s 0x132 [(4,g 0x26 [0x1026780397a12354,0x8014530267a23978,0xa01453026782397a]),(5,g 0x26 [0x1026780397a12345,0x8015430267a23978,0xa01543026782397a]),(9,s 0x460 [(3,f 0x1978023540367a),(5,g 0x360 [0x2019780267a04356,0x401978023560467a,0x701978023560437a]),(7,f 0x1978023540347a)])]) [(c256,[0x3d,0x4c,0xf103e,0xf104d]),(c299,[0x6a,0xf106b]),(c95,[0x88,0xf1089]),(c85,[0x5e,0xf10000007c,0xf1f10000009a,0xf100005f,0xf1f100007d,0xf1f1f100009b]),(c270,[0x6d,0xf100006e])]
private def c389 := ck 12 0x281080048c0000ca7 (s 0x132 [(4,g 0x574 [0x30147602378039ab,0x60147802356039ab,0x80147602358039ab]),(5,g 0x475 [0x30157602378039ab,0x60157802346039ab,0x80157602348039ab]),(9,g 0x473 [0x5019ab0237603578,0x6019ab0237803546,0x8019ab0237603548])]) [(c285,[0x3d,0x4c,0xf103e,0xf104d]),(c368,[0x6a,0xf106b]),(c369,[0x88,0xf1089]),(c370,[0x97,0xf1098]),(c346,[0x6c]),(c265,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c329,[0x6d,0xf100006e]),(c334,[0x9a,0xf100009b]),(c332,[0xa9,0xf10000aa]),(c164,[0x8d,0xe020000008f]),(c336,[0x9c,0xe020000009e]),(c208,[0x8e]),(c371,[0x9d]),(c212,[0xac])]
private def c300 := ck 11 0x2c00778000623 (s 0x140 [(2,f 0x24360453a37869),(3,f 0x21360453a37869),(5,g 0x826 [0x43780693a12635,0x1026340693a15378,0x7026340693a12735])]) [(c51,[0xdf2eccd7533c,0xdf2dcdd7534b]),(c121,[0xe02000000069]),(c47,[0xdf2ba007512e,0xdf2aa007522f]),(c202,[0x3d,0x4c,0xf103e,0xf104d]),(c9,[0xff20dce3336a,0xff20ccf3336b]),(c267,[0x79,0xf107a]),(c58,[0xa02b2e33388,0x902b2f33389]),(c67,[0xf10fddd2267c,0xf10eddd3267d]),(c174,[0xe110ddd3339e])]
private def c402 := ck 11 0x50000498c0c607 (s 0x41 [(2,g 0x152 [0x30389a1342614527,0x60389a1452724356,0x70389a1452624357]),(5,g 0x251 [0x3026150389a14327,0x6027150389a14356,0x7026150389a14357]),(10,g 0x152 [0x3026131452734a98,0x6026531452734a98,0x7027531452634a98])]) [(c191,[0x3d,0x4c,0xf103e,0xf104d]),(c28,[0xf100000e1179,0xf100000e027a]),(c67,[0x88,0xf1089]),(c134,[0xe020ddd3335d,0xe020ddd3336c]),(c257,[0x5e,0x6d,0xf100005f,0xf100006e]),(c366,[0x8b,0xf100008c]),(c365,[0x9a,0xf100009b]),(c162,[0x7e,0xf10000007f]),(c108,[0x8d,0xf10000008e]),(c145,[0x9c,0xf10000009d])]
private def c301 := ck 11 0x2c0c478000623 (s 0x170 [(2,f 0x27860734a35496),(3,g 0x837 [0x1021860734a35496,0x4021370684a35496,0x5021360734a45869]),(8,f 0x21860734a35496)]) [(c11,[0xee2204b]),(c43,[0xcc3eee65069]),(c213,[0x2e,0xf102f]),(c192,[0x3d,0xf103e]),(c323,[0x4c,0xf104d]),(c233,[0x6a,0xf106b]),(c293,[0x79,0xf107a]),(c148,[0x82110f1e5188,0x72110f1e5289]),(c67,[0xf10fddd1367c]),(c108,[0xf10eddd3267d]),(c50,[0xbeeddd6668e]),(c34,[0xf1ddd3249d]),(c113,[0xd0eeee6f69e])]
private def c302 := ck 11 0x42a00438014607 (s 0x231 [(4,f 0x169a0245313678),(5,f 0x169a0254313678),(6,g 0x476 [0x3018730269a13546,0x5016430269a13578,0x8016430269a13548])]) [(c28,[0xc00040069]),(c214,[0x3d,0x4c]),(c324,[0xf103e,0xf104d]),(c162,[0x6b]),(c79,[0x89]),(c73,[0xf100ddd3337b]),(c294,[0x6d,0xf100006e]),(c234,[0xf100ddd3337c,0xf100ddd2437d]),(c148,[0xb202ddd2538b,0xa202ddd3538c]),(c156,[0x9a,0xf100009b]),(c91,[0x9d]),(c40,[0x8f]),(c45,[0x91f1000f709e])]
private def c165 := ck 10 0x1d804f0002a3 (s 0x140 [(2,g 0x84 [0x2067982436835487,0x7024370679835486,0x9024360867935487]),(3,g 0x87 [0x2045370679812863,0x4021370679835486,0x9021360453708679]),(5,g 0x756 [0x1021780435636897,0x8021560435836897,0x9021560436835987])]) [(c1,[0xdc1150003c,0xcc1250004b,0xa92133312e,0x992133322f]),(c127,[0x3d,0x4c,0xf103e,0xf104d]),(c17,[0xa20004f16a,0x920004f26b,0xe1ddd4247c,0xd1ddd4257d]),(c75,[0x8bb00057688,0x8ac00057689,0xbeeddd6668b,0xbdfddd6668c])]
private def c271 := ck 11 0x46600478000623 (s 0x140 [(2,g 0x84 [0x20679a2436835487,0x7024370679a35486,0xa0243635487679a8]),(3,g 0x807 [0x2045370679a12863,0x4021370679a35486,0xa0213604537679a8]),(5,g 0x821 [0x43680679a15378,0x6026340679a15378,0x7027340679a15368])]) [(c36,[0xde3203c,0xee2204b]),(c73,[0xa92133312e,0x992133322f]),(c203,[0x3d,0x4c,0xf103e,0xf104d]),(c31,[0x802a0006516a,0x702a0006526b]),(c141,[0xf1bac1142779,0xf1aad114277a]),(c76,[0x8bb00066688,0x8ac00066689]),(c39,[0xf100ddd33399]),(c145,[0xf1e1ddd2267c,0xf1d1ddd3267d]),(c50,[0xbeeddd6668b,0xbdfddd6668c]),(c40,[0xf10ddd3249a,0xf10ddd2259b]),(c165,[0x9e])]
private def c81 := ck 11 0xec00478000623 (s 0x140 [(2,g 0x84 [0x20697a2436835487,0x7024370697a35486,0xa024363548768a79]),(3,g 0x87 [0x2045370697a12863,0x4021370697a35486,0xa021360453768a79]),(5,g 0x280 [0x1043680697a15378,0x6043780697a12635,0x7043680697a12735])]) [(c37,[0xde3203c,0xee2204b]),(c54,[0x8111100e512e,0x7111100e522f]),(c88,[0x3d,0x4c,0xf103e,0xf104d]),(c90,[0xe20000f16a,0xe2000ff26b]),(c34,[0x79,0x88,0xf107a,0xf1089]),(c108,[0xf1e1ddd2267c,0xe2e1ddd2268b,0xf1d1ddd3267d,0xe2d1ddd3268c]),(c45,[0xc1f2ddd1649a,0xb1f2ddd1659b])]
private def c272 := ck 11 0x4ac00478000463 (s 0x140 [(2,f 0x243604537687a9),(3,f 0x213604537687a9),(5,g 0x24 [0x10153602437687a9,0x60243712635687a9,0x70243612735687a9])]) [(c53,[0xde3203c,0xee2204b,0xf12e,0xff22f]),(c204,[0x3d,0x4c,0xf103e,0xf104d]),(c162,[0xf1b1000ff679,0xf1a10000f67a,0xf1e1ddd2267c,0xf1d1ddd3267d]),(c34,[0xf188,0xf10000f197,0xff289,0xf1000ff298,0xddd3248b,0xf1ddd3249a,0xddd2258c,0xf1ddd2259b])]
private def c372 := ck 11 0x32c00478000623 (s 0x140 [(2,g 0x84 [0x20698a2436835487,0x7024370698a35486,0x9024360968a35487]),(3,g 0x89 [0x2045360968a12873,0x4021360968a35487,0x702136045370968a]),(5,s 0x24 [(1,g 0x89 [0x1024360968a15378,0x2015360968a24378,0x701536024370968a]),(6,f 0x268a1243536987),(10,f 0x2a861243536987)])]) [(c43,[0xde3203c,0xee2204b,0xd0030000f12e,0xd003000ff22f]),(c39,[0xf10000000069,0xf10ddd33399]),(c258,[0x3d,0x4c,0xf103e,0xf104d]),(c91,[0xf1000000f16a,0xf100000ff26b,0xf10ddd3249a,0xf10ddd2259b]),(c67,[0xfe3c000e0679,0xfe3b000e167a,0xf10fddd1367c,0xf10eddd1467d]),(c77,[0x8202000e5188,0x7202000e5289,0xbf32ddd1548b,0xaf32ddd1558c])]
private def c46 := ck 11 0x62c004780004a3 (s 0x140 [(2,g 0x84 [0x2069a82436835487,0x702437069a835486,0xa024360869a35487]),(3,g 0x807 [0x204537069a812863,0x402137069a835486,0xa02136045370869a]),(5,g 0x1a2 [0x502a860437835a96,0x802a960436815378,0x902a860437815369])]) [(c11,[0xbe222de1503c,0xae222ee1504b]),(c44,[0xd0210000f12e,0xd021000ff22f]),(c49,[0x3d,0x4c,0xf103e,0xf104d]),(c79,[0x8110000e716a,0x7110000e726b]),(c77,[0x8202000f5088,0x720200005089]),(c78,[0x9100000f7097,0x810000007098]),(c174,[0xe110ddd33399]),(c28,[0xfddd4247c,0xeddd4257d]),(c231,[0xd030ddd3338b,0xd030ddd2438c]),(c113,[0xd0eeee6f69a,0xc0feee6f69b]),(c165,[0x8e])]
private def c303 := ck 12 0x281300043c0000c23 (s 0x140 [(2,g 0x84 [0x2069ab2436835487,0x702437069ab35486,0xb024363548768ba9]),(3,g 0x82 [0x4069ab1286335487,0x704537069ab12863,0xb045361287368ba9]),(5,g 0x280 [0x104368069ab15378,0x604378069ab12635,0x704368069ab12735])]) [(c119,[0xde3203c,0xee2204b]),(c244,[0x69]),(c245,[0x2e,0xf102f]),(c221,[0x3d,0x4c,0xf103e,0xf104d]),(c235,[0x6a,0xf106b]),(c326,[0x79,0xf107a]),(c237,[0x88,0xf1089]),(c238,[0x97,0xf1098]),(c300,[0x99]),(c164,[0xf10ddd333a8]),(c402,[0xe020fddd2267c,0xe020eddd3267d]),(c130,[0xf1000ddd3248b,0xf1000ddd2258c]),(c301,[0x9a,0xf100009b]),(c302,[0xf10ddd324a9,0xf10ddd225aa]),(c271,[0x8e]),(c81,[0x9d]),(c272,[0xac]),(c372,[0x9e]),(c46,[0xad])]
private def c337 := ck 11 0xe007d8000623 (s 0x71 [(2,s 0x413 [(2,f 0x683a1396724537),(5,f 0x683a1273513967),(7,g 0x273 [0x10683a1354723967,0x40683a1245323967,0x60683a1269323547])]),(3,s 0x340 [(8,f 0x21760453a34869),(9,f 0x21760453a34968),(10,g 0xa64 [0x70217a0438635469,0x8021760438a35469,0x9021760439a35468])]),(10,s 0x347 [(8,f 0x2176348693547a),(9,f 0x2176349683547a),(10,g 0xa64 [0x217a3476835469,0x802176347a835469,0x902176347a935468])])]) [(c149,[0xde3203c,0xee2204b]),(c175,[0x2e,0xf102f]),(c222,[0x3d,0x4c,0xf103e,0xf104d]),(c80,[0x912b2e3336a,0x921b2e33379,0xa11b2e33388,0x812b2f3336b,0x821b2f3337a,0x911b2f33389]),(c299,[0xf100ddd3245e,0xf100ddd2255f])]
private def c373 := ck 11 0xe0c4d8000623 (s 0x130 [(2,f 0x23760354a34968),(4,g 0x350 [0x40214a0537634968,0x7021450694a35768,0x8021450694a35867]),(5,g 0x574 [0x1021730674a34968,0x3021530674a34968,0x6021560374a34968]),(7,f 0x21760354a34968),(8,f 0x21860354a34967)]) [(c131,[0xdd3302d]),(c54,[0xee2204b]),(c247,[0x2e,0xf102f]),(c250,[0x3d,0xf103e]),(c356,[0x4c,0xf104d]),(c229,[0x6a,0x79,0xf106b,0xf107a]),(c181,[0x82110f1e5188,0x72110f1e5289]),(c32,[0xf100ddd2255f]),(c231,[0xfe21ddd3339d,0xee22ddd3339e])]
private def c374 := ck 11 0x46200458014607 (s 0x145 [(0,g 0x746 [0x21870379a15346,0x8021640379a15348,0x9021640349a15378]),(2,g 0x742 [0x6016430279a15378,0x8016720379a15348,0x9016720349a15378]),(3,g 0x15 [0x601873021350679a,0x801673021350879a,0xa01673021351879a]),(6,g 0x406 [0x1021430679a15378,0x2012430679a15378,0xa018760215334a97]),(8,g 0x408 [0x1021430879a15376,0x2012430879a15376,0xa016780215334a97])]) [(c248,[0x3d,0x4c]),(c188,[0x88]),(c357,[0xf103e,0xf104d]),(c28,[0xf100000e026b]),(c45,[0x89]),(c230,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c181,[0xb210ddd2638b,0xa210ddd3638c]),(c199,[0x9a,0xf100009b]),(c40,[0xf9ba0007579c,0xd9ba0007779e])]
private def c338 := ck 11 0xce004d8000623 (s 0x140 [(2,g 0x264 [0x7027340697a35468,0x8028340697a35467,0x9029760437a35468]),(3,s 0x21 [(4,g 0x75a [0x40135a0247637968,0x6013560245a37968,0x9013760245a35968]),(6,f 0x13540267a37968),(10,f 0x135402a7637968)]),(5,g 0x75a [0x1021760435a37968,0x6021560435a37968,0x90215a0437635968])]) [(c239,[0x2d]),(c9,[0xbf2c3230003c,0xaf2c3330004b,0x81093133312e,0x71093133322f]),(c223,[0x3d,0x4c,0xf103e,0xf104d]),(c32,[0xff2c0004f16a,0xff2b0004f26b,0xf10eddd5245e,0xf10dddd5255f]),(c40,[0x7bb00075779,0x7ac0007577a,0xfbeeddd7669a,0xfbdfddd7669b]),(c78,[0x8211000e5188,0x7211000e5289,0xb030ddd1648b,0xa030ddd1658c]),(c165,[0xe020000009e])]
private def c390 := ck 12 0x280380046c0000c23 (s 0x140 [(2,g 0x264 [0x702734069ab35468,0x802834069ab35467,0x9029ab0437635468]),(3,s 0x132 [(5,g 0x465 [0x702374069ab13865,0x802384069ab13765,0x902376049ab13865]),(7,f 0x2354069ab13867),(8,f 0x2354069ab13768)]),(5,g 0x261 [0x702734069ab15386,0x802834069ab15376,0x9029ab0437615386])]) [(c304,[0x2d]),(c183,[0xde3203c,0xee2204b]),(c275,[0x2e,0xf102f]),(c286,[0x3d,0x4c,0xf103e,0xf104d]),(c266,[0x6a,0x79,0xf106b,0xf107a]),(c333,[0x88,0xf1089]),(c335,[0x97,0xf1098]),(c189,[0xf1000ddd3338a]),(c337,[0x99]),(c208,[0xf1ddd333a8]),(c368,[0xe0200ddd3245e,0xe0200ddd2255f]),(c206,[0xf1000ddd3248b,0xf1000ddd2258c]),(c373,[0x9a,0xf100009b]),(c374,[0xf1ddd324a9,0xf1ddd225aa]),(c338,[0x9d,0xf100000009e]),(c46,[0xf1e11000000ac,0xf1e02000000ad])]
private def c391 := ck 12 0x211280051c0000c23 (s 0x180 [(2,s 0x843 [(0,g 0x78 [0x204536083ab27698,0x402896083ab35476,0xb0289604538367ba]),(2,g 0x270 [0x4063ab0769835478,0x606987083ab24536,0x8063ab0769824538]),(5,f 0x2876083ab35896),(7,f 0x2896083ab35476),(9,f 0x2876083ab35496)]),(7,s 0x849 [(0,f 0x2176043ab35496),(3,f 0x2176083ab35496),(5,g 0x98 [0x2063ab1296734985,0x402176043ab35896,0xb0217634985369ba])]),(9,s 0x847 [(0,f 0x2196043ab35476),(3,f 0x2196083ab35476),(5,g 0x78 [0x2063ab1276934785,0x402196043ab35876,0xb0219634785367ba])])]) [(c101,[0xde3203c,0xee2204b,0xf10000000f12e,0xf1000000ff22f]),(c189,[0x78,0xf1000ddd3337b]),(c287,[0x3d,0x4c,0xf103e,0xf104d]),(c130,[0x6a,0xf1000000088,0xf106b,0xf10000f1089,0xf1000ddd3336d,0xf1f10ddd3338b,0xf1000ddd2436e,0xf1f10ddd2438c]),(c206,[0x79,0xf107a,0xf1000ddd3337c,0xf1000ddd2437d]),(c207,[0xf197,0xff298,0xddd324a9,0xddd225aa]),(c46,[0xd0f40ddd3339d,0xe0f30000000ac,0xde140ddd3339f,0xee130000000ae]),(c81,[0xf100000009e,0xf10ddd333ad])]
private def c375 := ck 11 0x12e00698000623 (s 0x140 [(2,g 0x264 [0x7027860453a34698,0x8028760453a34698,0x9029860453a34678]),(3,g 0x182 [0x6028760453a13896,0x7028960453a13867,0x9028760453a13869]),(5,s 0x21 [(4,g 0x482 [0x60153a0287634698,0x70153a0289634768,0x90153a0287634968]),(6,g 0x840 [0x60153a0267834698,0x70153a0269834768,0x90153a0267834968]),(10,g 0x581 [0x60187602a3435698,0x70189602a3435768,0x90187602a3435968])])]) [(c20,[0xf1be1330003c,0xf1bd1430004b,0xf18b1143312e,0xf18a1143322f]),(c259,[0x3d,0x4c,0xf103e,0xf104d]),(c50,[0x8aa0007586a,0x9ba00055888,0x99a0007586b,0xaaa00055889,0xbddddd7766d,0xcedddd5768b,0xccdddd7766e,0xdddddd5768c]),(c32,[0x8121000e5179,0x7121000e527a,0xb110ddd1745e,0xa110ddd1755f]),(c165,[0xe110000009d,0xee130000009f])]
private def c392 := ck 12 0x11680070c0000c23 (s 0x140 [(2,g 0x584 [0x30243b048763896a,0x70243b048963576a,0x90243b048763596a]),(3,g 0x182 [0x3028760453b3896a,0x7028960453b13a67,0x9028760453b13a69]),(5,s 0x24 [(1,g 0x482 [0x30153b028763896a,0x70153b028963476a,0x90153b028763496a]),(6,g 0x581 [0x30243b126783896a,0x70243b126983576a,0x90243b126783596a]),(11,g 0x482 [0x30287612b353896a,0x70289612b353476a,0x90287612b353496a])])]) [(c185,[0xde3203c,0xee2204b]),(c347,[0x78]),(c276,[0x2e,0xf102f]),(c288,[0x3d,0x4c,0xf103e,0xf104d]),(c268,[0x6a,0xf1000000088,0xf106b,0xf10000f1089]),(c330,[0x79,0xf107a]),(c182,[0x72111000e5197,0x62111000e5298]),(c300,[0x6c,0xf100000008a]),(c337,[0x7b]),(c370,[0xf1000ddd3245e,0xf1000ddd2255f]),(c301,[0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c373,[0xf10007c,0xff20007d]),(c46,[0xffe31000000ac,0xdfe33000000ae]),(c375,[0x9e]),(c81,[0xff2ddd333ad])]
private def c339 := ck 11 0x1ba00438000447 (s 0x140 [(2,f 0x2453043676987a),(3,g 0x27 [0x101354027636987a,0x302354127636987a,0x402453127636987a]),(5,f 0x2153043676987a)]) [(c39,[0x87,0xf1ddd3337b]),(c224,[0x3d,0x4c,0xf103e,0xf104d]),(c31,[0xf15b,0xff25c,0xf10ddd3246d,0xf10ddd2256e]),(c40,[0xf8ba00086679,0xf9aa0008667a,0xecedddd8578b,0xedddddd8578c]),(c91,[0x88,0xf1089,0xf1ddd3337c,0xf1ddd2437d]),(c79,[0x9020000f6097,0x802000006098,0xc111ddd2539a,0xb111ddd3539b])]
private def c376 := ck 11 0x32e00438000607 (s 0x41 [(2,s 0x1a4 [(0,g 0x658 [0x401243358764698a,0x701243358964578a,0x901243358764598a]),(2,g 0x564 [0x70342a357864698a,0x80342a358764698a,0x90342a359864678a]),(8,g 0x826 [0x40354a1267834896,0x70354a1269824367,0x90354a1267824369])]),(5,g 0x658 [0x21430678a35896,0x7021430578a35896,0x9021430598a35876]),(10,g 0x658 [0x402143358764698a,0x702143358964578a,0x902143358764598a])]) [(c39,[0xf10000000069,0xd21000000087]),(c260,[0x3d,0x4c,0xf103e,0xf104d]),(c55,[0xf15b,0xff25c]),(c40,[0xf100000006a,0x88,0xf10000f106b,0xf1089]),(c188,[0xf100000079,0xf1000f107a]),(c50,[0xd12ddd3336d,0xe02ddd3338b,0xd12ddd2436e,0xe02ddd2438c]),(c67,[0xb121ddd4337c,0xa121ddd4437d]),(c76,[0xe02ddd3339a,0xe02ddd2439b])]
private def c377 := ck 11 0x33a00438000487 (s 0x41 [(2,s 0x174 [(2,g 0x394 [0x8a692498735476,0x5036a82496745987,0x8036a82496735478]),(6,g 0x659 [0x1036a81243545987,0x4035981243646a87,0xa035981243645a87]),(8,g 0x645 [0x203698126a834765,0x9036a81249834765,0xa03698124a834765])]),(5,s 0x678 [(3,g 0x856 [0x30214305698376a8,0x902143056a835967,0xa021430569835a67]),(9,f 0x2143053686798a),(10,f 0x21430536867a89)]),(8,s 0x678 [(3,g 0x856 [0x30214337698456a8,0x90214335967456a8,0xa0214335a6745698]),(9,f 0x2143354866798a),(10,f 0x21433548667a89)])]) [(c261,[0x3d,0x4c,0xf103e,0xf104d]),(c95,[0xf15b,0xff25c,0xf1ddd3247c,0xf1ddd2257d]),(c45,[0x81e3000f706a,0x82f1000f7088,0x91f1000f7097,0x71e30000706b,0x72f100007089,0x81f100007098,0xb103ddd2536d,0xb211ddd2538b,0xc111ddd2539a,0xa103ddd3536e,0xa211ddd3538c,0xb111ddd3539b])]
private def c393 := ck 12 0x211680041c0000c07 (s 0x483 [(5,s 0x178 [(0,f 0x2183076ab35896),(2,g 0x85 [0x201835036ab27698,0x90183502763096ab,0xb0183502763698ba]),(6,f 0x16ab0218335896)]),(7,s 0x918 [(0,f 0x2183096ab35476),(2,g 0x689 [0x1016ab0298335476,0x701892036ab35478,0xa01892038ab35476]),(6,f 0x16ab0218335476)]),(9,s 0x718 [(0,f 0x2183076ab35496),(2,g 0x687 [0x1016ab0278335496,0x901872036ab35498,0xa01872038ab35496]),(6,f 0x16ab0218335496)])]) [(c164,[0xf1000000069,0x87]),(c208,[0xf100000078]),(c289,[0x3d,0x4c,0xf103e,0xf104d]),(c369,[0xf10000000f15b,0xf1000000ff25c]),(c302,[0xf100000006a,0x88,0xf10000f106b,0xf1089]),(c374,[0xf100000079,0xf1000f107a]),(c207,[0x97,0xf1098]),(c212,[0xf10f1ddd3337b]),(c269,[0xf1f10ddd3336d,0xf1000ddd3338b,0xf1f10ddd2436e,0xf1000ddd2438c]),(c331,[0xf10f1ddd3337c,0xf10f1ddd2437d]),(c182,[0xa2111ddd2539a,0x92111ddd3539b]),(c201,[0xddd324a9,0xddd225aa]),(c339,[0xac,0xe020000000ae]),(c376,[0x9e]),(c377,[0xad])]
private def c340 := ck 11 0x1fa00418000523 (s 0x130 [(2,s 0x473 [(5,f 0x2376035796987a),(6,f 0x2379035466987a),(8,g 0xa57 [0x30237603a6945798,0x402376035794896a,0x6023560376945798]),(9,f 0x2376035496987a),(10,g 0x857 [0x302379038964576a,0x402376035794896a,0x902359037964576a])]),(4,s 0x741 [(5,f 0x2176035796987a),(6,f 0x2179035466987a),(8,g 0xa54 [0x30217603a694897a,0x602176035694897a,0x702176035794896a]),(9,f 0x2176035496987a),(10,g 0x854 [0x302176038794896a,0x702176035794896a,0x902179035964876a])]),(5,s 0x751 [(4,f 0x2176034796987a),(6,f 0x2179034566987a),(8,g 0xa45 [0x30217603a695897a,0x602176034695897a,0x702176034795896a]),(9,f 0x2176034596987a),(10,g 0x845 [0x302176038795896a,0x702176034795896a,0x902179034965876a])])]) [(c211,[0x2d,0x3c,0x4b]),(c158,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c172,[0xe1100000f16a,0xe110000ff26b]),(c146,[0x9aa00058679,0xfa9b00075797,0x8ba0005867a,0xf99c00075798]),(c39,[0xe1f2ddd3335d,0xddd3338a,0xe1f2ddd3245e,0xddd3248b,0xe1f2ddd2255f,0xddd2258c]),(c174,[0xe110ddd3336c,0xe110ddd3246d,0xe110ddd2256e]),(c165,[0xd030000007b,0xf10000000099,0xd030f10007c,0xf1000f10009a,0xd03ff20007d,0xf100ff20009b])]
private def c403 := ck 12 0x1d680040c0000c23 (s 0x3b0 [(4,s 0x140 [(2,f 0x245304b766987a),(5,f 0x215304b766987a),(11,g 0x5b7 [0x102153045766987a,0x3021b3045766987a,0x4021b4035766987a])]),(5,s 0x150 [(2,f 0x254305b766987a),(4,f 0x214305b766987a),(11,g 0x4b7 [0x102143054766987a,0x3021b3054766987a,0x5021b5034766987a])]),(7,s 0x140 [(2,f 0x2453043766987a),(3,g 0x26 [0x101354026736987a,0x302354126736987a,0x402453126736987a]),(5,f 0x2153043766987a)])]) [(c305,[0x2d,0x3c,0x4b]),(c380,[0x78]),(c225,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c139,[0xdf2aa0008516a,0xdf29a0008526b]),(c364,[0x79,0xf107a]),(c386,[0xf1000000088,0xf10000f1089]),(c59,[0x72021000e5197,0x62021000e5298]),(c336,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c300,[0x6c,0xf10006d,0xff20006e]),(c338,[0x7b,0xf10007c,0xff20007d]),(c372,[0xf100000008a,0xf100f10008b,0xf10ff20008c]),(c46,[0xd0f40ddd33399,0xd0f40ddd3249a,0xd0f40ddd2259b]),(c339,[0xf1f1000000a8,0xf1f10f1000a9,0xf1f1ff2000aa]),(c340,[0xae])]
private def c404 := ck 12 0x219680040c0000863 (s 0x130 [(2,s 0x483 [(5,g 0x63 [0x206ab72387635896,0x90238906ab735876,0xa02387067ba35896]),(7,s 0x698 [(0,g 0x2b7 [0x3547096ab23867,0x30276903547386ab,0xa02769035472386a]),(7,f 0x238603547697ba),(10,f 0x23860354767ba9)]),(9,g 0xb57 [0x30238703ba645769,0x40235703876496ab,0xa023570387645a69])]),(4,s 0x841 [(5,g 0x609 [0x20358906ab712678,0x30218906ab735876,0xa0218703589067ba]),(7,g 0x1b2 [0x702ba60354717698,0x802b7603547698ba,0xa02b76035471896a]),(9,g 0x5b3 [0x40218703b76496ab,0x70218703ba645769,0xa0218703b7645a69])]),(5,s 0x851 [(4,g 0x609 [0x20348906ab712678,0x30218906ab734876,0xa0218703489067ba]),(7,g 0x1b2 [0x702ba60345717698,0x802b7603457698ba,0xa02b76034571896a]),(9,g 0x4b3 [0x50218703b76596ab,0x70218703ba645967,0xa0218703b764596a])])]) [(c306,[0x2d,0x3c,0x4b]),(c226,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c59,[0x7f140000f6079,0x7e331000f5088,0x72021000f5097,0x81110000f60a6,0x6f1400000607a,0x6e33100005089,0x6202100005098,0x71110000060a7]),(c164,[0xf1000ddd3335d,0xf10ddd3336c,0xf1000ddd3245e,0xf10ddd3246d,0xf1000ddd2255f,0xf10ddd2256e]),(c46,[0xf1d210000007b,0xf100000008a,0xd0f4000000099,0xffe31000000a8,0xf1d210f10007c,0xf100f10008b,0xd0f400f10009a,0xffe310f1000a9,0xf1d21ff20007d,0xf10ff20008c,0xd0f40ff20009b,0xffe31ff2000aa]),(c340,[0xee3100000009e,0xe020000000ae])]
private def c407 := ck 12 0x231380040c0000c23 (s 0x71 [(2,s 0x132 [(4,g 0x953 [0x4068ab1496723987,0x6068ab1456723987,0x8068ab1458723967]),(5,g 0x943 [0x5068ab1596723987,0x6068ab1546723987,0x8068ab1548723967]),(7,g 0x493 [0x5068ab2396735987,0x6068ab2398735467,0x8068ab2396735487])]),(8,s 0x936 [(4,g 0x5b3 [0x217605498368ab,0x4021760863b498ab,0xa021760863b45a89]),(5,g 0x4b3 [0x217604598368ab,0x5021760863b598ab,0xa021760863b4598a]),(8,g 0x4b3 [0x217604538368ab,0x5021760835b368ab,0xa021760863b354a8])]),(11,s 0x936 [(4,g 0x5b3 [0x4021763687b498ab,0x702176368ab45789,0xa021763687b45a89]),(5,g 0x4b3 [0x5021763687b598ab,0x702176368ab45987,0xa021763687b4598a]),(8,g 0x4b3 [0x50217635b78368ab,0x70217635478368ab,0xa02176354a83687b])])]) [(c342,[0x2d,0x3c,0x4b]),(c262,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c327,[0x6a,0xf1000000088,0xf106b,0xf10000f1089]),(c139,[0xf10000000f179,0xf1000000ff27a]),(c388,[0x97,0xf1098]),(c212,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c271,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c189,[0xf1000ddd3337b,0xf1000ddd3247c,0xf1000ddd2257d]),(c375,[0x99,0xf10009a,0xff20009b]),(c376,[0xddd333a8,0xddd324a9,0xddd225aa]),(c340,[0xfe210000000ac,0xd0210000000ae])]
private def c408 := ck 12 0x71680040c0000c23 (s 0x130 [(2,s 0x473 [(5,g 0x93 [0x206a8b2376935789,0x80237806a8b35769,0xb023763578969b8a]),(6,g 0x629 [0x30298b0354636a87,0x40245306a8b23789,0xa0298b035462378a]),(8,g 0x632 [0x5026730698b456a8,0x90267306a8b35489,0xa026730698b3548a])]),(4,s 0x741 [(5,g 0x98 [0x20357806a8b12967,0x30217806a8b35769,0xb021760357869b8a]),(6,g 0x261 [0x4024530698b16a87,0x90298b0354616a87,0xa02a8b0354616987]),(8,g 0x365 [0x7021730698b456a8,0x9021760398b456a8,0xa0217603a8b45698])]),(5,s 0x751 [(4,g 0x98 [0x20347806a8b12967,0x30217806a8b34769,0xb021760347869b8a]),(6,g 0x261 [0x5025430698b16a87,0x90298b0345616a87,0xa02a8b0345616987]),(8,g 0x364 [0x7021730698b458a6,0x9021760398b458a6,0xa0217603a8b45896])])]) [(c343,[0x2d,0x3c,0x4b]),(c263,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c100,[0x6a,0xf1000000088,0xf1000000097,0xf106b,0xf10000f1089,0xf10000f1098]),(c363,[0x79,0xf107a]),(c371,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c81,[0x6c,0xf100000008a,0xf1000000099,0xf10006d,0xf100f10008b,0xf100f10009a,0xff20006e,0xf10ff20008c,0xf10ff20009b]),(c337,[0x7b,0xf10007c,0xff20007d]),(c377,[0xe02000000a8,0xe020f1000a9,0xe02ff2000aa])]
private def c409 := ck 12 0x251680040c00008a3 (s 0x130 [(2,g 0x473 [0x50237603578698ba,0x60237803546698ba,0x80237603548698ba]),(4,g 0x741 [0x50217603578698ba,0x60217803546698ba,0x80217603548698ba]),(5,g 0x751 [0x40217603478698ba,0x60217803456698ba,0x80217603458698ba])]) [(c344,[0x2d,0x3c,0x4b]),(c264,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c328,[0x6a,0xf1000000088,0xf106b,0xf10000f1089]),(c100,[0xf100000f197,0xff20000f1a6,0xf10000ff298,0xff2000ff2a7]),(c208,[0xf1000ddd3335d,0xf1ddd3337b,0xf1000ddd3245e,0xf1ddd3247c,0xf1000ddd2255f,0xf1ddd2257d]),(c272,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c81,[0xf10ddd33399,0xff2ddd333a8,0xf10ddd3249a,0xff2ddd324a9,0xf10ddd2259b,0xff2ddd225aa])]
private def c410 := ck 13 0x28109a00040600001823 (s 0x130 [(2,s 0x8c0 [(7,g 0x493 [0x5023960359867cba,0x6023980354667cba,0x8023960354867cba]),(9,g 0x473 [0x5023760357869cba,0x6023780354669cba,0x8023760354869cba]),(11,g 0x473 [0x50237603578698ba,0x60237803546698ba,0x80237603548698ba])]),(4,s 0x4b1 [(5,g 0x182 [0x702896035bc176ab,0x902876035bc196ab,0xb02876035bc698ba]),(10,g 0x584 [0x3021bc038764896a,0x7021bc035764896a,0x9021bc035964876a]),(12,g 0x18b [0x2028760354c698ba,0x7021760354c698ba,0x9021960354c678ba])]),(5,s 0x5b1 [(4,g 0x182 [0x702896034bc176ab,0x902876034bc196ab,0xb02876034bc698ba]),(10,g 0x485 [0x3021bc038765896a,0x7021bc034765896a,0x9021bc034965876a]),(12,g 0x18b [0x2028760345c698ba,0x7021760345c698ba,0x9021960345c678ba])])]) [(c378,[0x2d,0x3c,0x4b]),(c405,[0x78]),(c290,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c362,[0x6a,0xf1000000088,0xf106b,0xf10000f1089]),(c399,[0x79,0xf107a]),(c400,[0x97,0xf1098]),(c401,[0xa6,0xf10a7]),(c389,[0xe02000ddd3335d,0xe02000ddd3245e,0xe02000ddd2255f]),(c303,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c390,[0x7b,0xf10007c,0xff20007d]),(c391,[0x99,0xf10009a,0xff20009b]),(c392,[0xa8,0xf1000a9,0xff2000aa]),(c393,[0xddd333b7,0xddd324b8,0xddd225b9]),(c403,[0xac,0xe020000000ae]),(c404,[0xbb,0xe020000000bd]),(c407,[0x9e]),(c408,[0xad]),(c409,[0xbc])]
end BHP.FiveGame.Packed
open BHP.FiveGame.Packed

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := c410.property
