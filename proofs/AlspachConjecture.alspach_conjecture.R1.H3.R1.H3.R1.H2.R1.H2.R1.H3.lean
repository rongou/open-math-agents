import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic

                                       

               
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def v74 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] lemma v61 (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] lemma v50 (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private lemma v58 [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter λ c ↦ e ∈ c.edges).card =
      (C.filter λ c ↦ e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private lemma v47 [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter λ c ↦ e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (λ c ↦ e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

lemma join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : v74 G m) (b : v74 H r) : v74 K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, v58, v58,
      v47 A hA, v47 B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

              
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def v103 (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

               
section
namespace TwoHams

def v100 (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

                    
section
open SimpleGraph
namespace TwoHams

def v21 (n : ℕ) (a : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    v74 (completeGraph (Fin n) \ J.spanningCoe) a

def v15 (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (v100 w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    v74 ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (v100 w)) b

end TwoHams
end

                             
section
namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

def v106 (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ v106 x xs b

lemma v51 (a b c : V) (xs ys : List V) :
    v106 a (xs ++ b :: ys) c = v106 a xs b + v106 b ys c := by
  induction xs generalizing a with
  | nil => simp [v106]
  | cons x xs ih => simp [v106, ih]

lemma v40 (a b : V) (xs : List V) :
    v106 a xs.reverse b = v106 b xs a := by
  induction xs generalizing a b with
  | nil => simp [v106, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, v51, ih, v106, v106, add_comm, singleton_add]
    congr 1
    exact Sym2.eq_swap

private lemma v73 (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])) := by
  cases xs <;> rfl

private lemma v35 (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Multiset (Sym2 V)) =
      v106 a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [v73]; exact congrArg (s(a,x) ::ₘ ·) (ih x)

lemma v26 (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V), C.length = xs.length + 1 ∧
      (C.edges : Multiset (Sym2 V)) = v106 u xs u := by
  have ht : (xs ++ [u]).Nodup := by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2, λ _ h e ↦ (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have v95 : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj := by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨λ e ↦ (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)), ht.isChain⟩
  let p := Walk.ofSupport (u :: (xs ++ [u])) (by simp) v95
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
  rw [Walk.edges_eq_zipWith_support, hsup, List.tail_cons, v35]

lemma v43 [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V, (u :: xs).Nodup ∧ 2 ≤ xs.length ∧
      C.length = xs.length + 1 ∧ (C.edges : Multiset (Sym2 V)) = v106 u xs u ∧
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
    rw [Walk.edges_eq_zipWith_support, eqs, List.tail_cons, v35]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs, or_comm]

lemma v27 (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Multiset (Sym2 V)) =
        (if i then v106 v A u else v106 u A v) +
        (if j then v106 u B v else v106 v B u) := by
  let orient (flag : Bool) (xs : List V) := if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs := by
    cases flag <;> simp [orient]
  have hp := (perm i A).append ((perm j B).cons v)
  obtain ⟨C, hlen, he⟩ := v26 u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C, hlen.trans (congrArg (· + 1) hp.length_eq), ?_⟩
  rw [he, v51]
  cases i <;> cases j <;> simp [orient, v40]

end OMA.AlspachSwitch
end

                       
section
namespace OMA.AlspachSwitch

def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap λ p ↦ [p.1, p.2]

end OMA.AlspachSwitch
end

                          
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def v80 (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (v80 u v x) := inferInstanceAs (Decidable (_ ∧ _))

def v67 (u v x : V) (E : Multiset (Sym2 V)) : ℕ :=
  if v80 u v x then E.count s(u,x) + E.count s(v,x) else 0

lemma v38 (u v x : V) (E F : Multiset (Sym2 V)) :
    v67 u v x (E + F) = v67 u v x E + v67 u v x F := by
  by_cases h : v80 u v x <;> simp [v67, h]
  omega

private lemma v22 {u v a x : V} (hne : u ≠ v)
    (ha : a = u ∨ a = v) (hx : v80 u v x) (t : V) :
    v67 u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases ha with rfl | rfl <;> unfold v80 at hx <;>
    simp [v67, v80, count_singleton, hne, Ne.symm hne] <;> grind

private lemma v31 {u v a b : V}
    (h : (v80 u v a ∧ v80 u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    v67 u v t {s(a,b)} = 0 := by
  simp [v67, v80, count_singleton]
  unfold v80 at h
  grind

private def v99 (x : V) : List V → Multiset (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ v99 y ys

omit [DecidableEq V] in
private lemma v59 (a b x : V) (ys : List V) :
    v106 a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + v99 x ys := by
  induction ys generalizing a x with
  | nil => simp [v106, v99, Sym2.eq_swap]
  | cons y ys ih =>
    rw [v106, ih x y]
    simp [v99, add_comm]

structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((v80 u v a ∧ v80 u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → v80 u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → v80 u v x →
    x ∉ S → f s(a,x) = s(a,x)

private lemma v49 {u v x : V} {S : Set V} {f : Sym2 V → Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys, v80 u v t) :
    (v99 x ys).map f = v99 x ys := by
  induction ys generalizing x with
  | nil => simp [v99]
  | cons y ys ih =>
    simp only [v99, map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (λ t ht ↦ h t (List.mem_cons_of_mem _ ht))]

private lemma v24 {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys, v80 u v k) : v67 u v t (v99 x ys) = 0 := by
  induction ys generalizing x with
  | nil => simp [v99, v67]
  | cons y ys ih =>
    rw [v99, ← singleton_add, v38,
      v31 (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (λ k hk ↦ h k (List.mem_cons_of_mem _ hk)), zero_add]

def v57 (S : Set V) (ps : List (V × V)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ S ↔ p.2 ∈ S

lemma v65 {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (xs : List V) (outside : ∀ t ∈ xs, v80 u v t) :
    ∃ ps : List (V × V),
      (∀ t, (pins ps).count t = v67 u v t (v106 a xs b)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → v57 S ps →
        ∃ i : Bool, (v106 a xs b).map f =
          if i then v106 (Equiv.swap u v a) xs (Equiv.swap u v b) else v106 a xs b := by
  cases xs with
  | nil =>
    refine ⟨[], λ t ↦ ?_, λ S f rule _ ↦ ⟨false, ?_⟩⟩
    · simp [v106, pins, v31 (Or.inr ⟨ha, hb⟩)]
    · simp [v106, rule.fixed a b (Or.inr ⟨ha, hb⟩)]
  | cons x ys =>
    let y := (x :: ys).getLast (by simp)
    have hx := outside x (by simp)
    have hy := outside y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [v59, v38, v38, v22 hne ha hx,
        v22 hne hb hy, v24 t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins, y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S := hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, v59, Multiset.map_add, map_singleton]
        rw [rule.flip a x ha hx sel, rule.flip b y hb hy (hxy.mp sel),
          v49 rule ys outside]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, v59, Multiset.map_add, map_singleton]
        rw [rule.keep a x ha hx sel, rule.keep b y hb hy (λ h ↦ sel (hxy.mpr h)),
          v49 rule ys outside]

def v55 (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop :=
  (∀ t, (pins ps).count t = v67 u v t (C.edges : Multiset (Sym2 V))) ∧
  ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → v57 S ps →
    ∃ C' : Cycle (completeGraph V), C'.length = C.length ∧
      (C'.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f

private lemma v12 {u v a b : V} (hne : u ≠ v)
    (order : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps, v55 u v C ps := by
  have pa : a = u ∨ a = v := by tauto
  have pb : b = u ∨ b = v := by tauto
  have v110 : Equiv.swap u v a = b := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have v111 : Equiv.swap u v b = a := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs, nd, sz, len, ed, _⟩ := v43 C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp present
    have extA : ∀ t ∈ A, v80 u v t := by
      simp [List.nodup_append] at nd
      unfold v80
      grind
    have extB : ∀ t ∈ B, v80 u v t := by
      simp [List.nodup_append] at nd
      unfold v80
      grind
    obtain ⟨ps, hp, sp⟩ := v65 hne a b pa pb A extA
    obtain ⟨qs, hq, sq⟩ := v65 hne b a pb pa B extB
    rw [v51] at ed
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro t
      rw [ed, v38, ← hp, ← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i, hi⟩ := sp S f rule (λ p h ↦ comp p (List.mem_append_left _ h))
      obtain ⟨j, hj⟩ := sq S f rule (λ p h ↦ comp p (List.mem_append_right _ h))
      obtain ⟨C', hl, he⟩ := v27 a b A B nd sz i j
      refine ⟨C', hl.trans len.symm, ?_⟩
      rw [ed, Multiset.map_add, hi, hj, v110, v111, he]
  · have ext : ∀ t ∈ xs, v80 u v t := by
      have := (List.nodup_cons.mp nd).1
      unfold v80
      grind
    obtain ⟨ps, hp, sp⟩ := v65 hne a a pa pa xs ext
    refine ⟨ps, λ t ↦ ed ▸ hp t, ?_⟩
    intro S f rule comp
    obtain ⟨i, hi⟩ := sp S f rule comp
    rw [ed, hi, v110]
    cases i with
    | false => exact ⟨C, rfl, ed⟩
    | true =>
      obtain ⟨C', hl, he⟩ := v26 b xs
        (List.nodup_cons.mpr ⟨present, (List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C', hl.trans len.symm, he⟩

lemma v48 {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps, v55 u v C ps := by
  by_cases hu : u ∈ C.walk.support
  · exact v12 hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact v12 hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : v80 u v a ∧ v80 u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold v80
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := λ h ↦ (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := λ h ↦ (outside _ _ h).1.2 rfl
    simp [pins, v67, h₁, h₂]
  · intro S f rule _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Multiset (Sym2 V))]
    apply Multiset.map_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b => exact (rule.fixed _ _ (Or.inl (outside _ _ he))).symm

end OMA.AlspachSwitch
end

                               
section
namespace OMA.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma v9 (con : G.Connected) (bound : ∀ v, G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  classical
  let ends := Finset.univ.filter (λ v ↦ G.degree v = 1)
  have hL := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hL
  have hsum := Finset.sum_le_sum (s := Finset.univ) (λ v _ ↦
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := bound v <;> omega)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2 := by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y, hy, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1 := by have := bound y; omega
  have v98 : x ∈ ends := by simp [ends, hx]
  have he := Finset.card_erase_of_mem v98
  have v108 := Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y, ⟨hy, hy1⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact v108 z (by simp [ends, hz, hz1]) y (by simp [ends, hy, hy1])

lemma v19 (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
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
  let v109 : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨hne, hy⟩, unique⟩ := v9 C.toSimpleGraph C.connected_toSimpleGraph
    (λ v ↦ (deg v).trans_le (bound _)) v109 ((deg v109).trans hx)
  refine ⟨y.val, ⟨λ e ↦ hne (Subtype.ext e), C.reachable_of_mem_supp v109.property y.property,
    (deg y).symm.trans hy⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨λ e ↦ hz (congrArg Subtype.val e), (deg z').trans hz1⟩)

end OMA.AlspachSwitch
end

                             
section
namespace OMA.AlspachSwitch

open SimpleGraph

private def v30 {V D : Type*} (label : D → V) (mate : D → D)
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

lemma v45 {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D → V) (mate : D → D) (inv : Function.Involutive mate)
    (free : ∀ d, mate d ≠ d)
    (count : V → ℕ) (hc : ∀ v, count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v, count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, label d ∈ S ↔ label (mate d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  classical
  let G := v30 label mate inv free
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, v30]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← hc]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d), Sum.inr (mate d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, v30, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have hb : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y, ⟨hne, hr, hy⟩, unique⟩ := v19 G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z, λ h ↦ hne (congrArg Sum.inl h), (left z).symm.trans hy,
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
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨λ q ↦ e (Sum.inl.inj q), h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr

private def v104 {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V :=
  if d.2 then pairs[d.1].1 else pairs[d.1].2

private lemma v72 {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (λ d ↦ v104 pairs d = v)).card = (pins pairs).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n := ps.length) (λ x ↦ ∑ y : Bool, if v104 (p :: ps) (x, y) = v then 1 else 0)]
    simp only [v104, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins, h₁, h₂] <;> omega

lemma v18 {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x, (pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z, z ≠ w ∧ (pins pairs).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ pairs, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (pins pairs).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let mate (d : Fin pairs.length × Bool) := (d.1, !d.2)
  obtain ⟨z, hne, hz, S, hp, hs⟩ := v45 (v104 pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (λ x ↦ (v72 pairs x).symm)
    bound w hw
  refine ⟨z, hne, hz, S, ?_, hs⟩
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact hp (⟨i, hi⟩, true)

open Multiset

variable {V : Type*} [DecidableEq V]

abbrev v84 (V : Type*) := Multiset (Cycle (completeGraph V))

def v82 (P : v84 V) : Multiset (Sym2 V) :=
  P.bind λ C ↦ (C.edges : Multiset (Sym2 V))

lemma v42 {u v : V} (hne : u ≠ v) (P : v84 V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = v67 u v x (v82 P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → v57 S ps →
        ∃ P' : v84 V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          v82 P' = (v82 P).map f ∧
          P.Rel (λ C D ↦ D.length = C.length ∧
            (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f) P' := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, v67, v82], λ _ _ _ _ ↦ ⟨0, by simp, by simp [v82], .zero⟩⟩
  | cons C P ih =>
    obtain ⟨ps, hc, sc⟩ := v48 hne C
    obtain ⟨qs, hp, sp⟩ := ih
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro x
      simp only [v82, cons_bind, v38, ← hc, show v67 u v x
        (P.bind λ c ↦ (c.edges : Multiset (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C', hC', eC'⟩ := sc S f rule (λ p h ↦ comp p (List.mem_append_left _ h))
      obtain ⟨P', hP', eP', related⟩ := sp S f rule (λ p h ↦ comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [v82, cons_bind, Multiset.map_add] at *
        rw [eC', eP'], .cons ⟨hC',eC'⟩ related⟩

noncomputable def v77 (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V := by
  classical
  exact if ∃ x ∈ e, v80 u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

lemma v37 (u v : V) (S : Set V) : EdgeRule u v S (v77 u v S) := by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [v77, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [v77, v80]
  · intro a x ha hx hs
    rw [v77, if_pos ⟨x, Sym2.mem_mk_right .., hx, hs⟩, Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [v77, if_neg]
    rintro ⟨t, ht, ht', st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [v80] at ht'
    · exact hs st

lemma v10 (u v : V) (S : Set V) :
    Function.Involutive (v77 u v S) := by
  classical
  let g := Equiv.swap u v
  have outside (x : V) : v80 u v (g x) ↔ v80 u v x := by
    by_cases e : x = u
    · simp [g, e, v80]
    by_cases e' : x = v
    · simp [g, e', v80]
    simp [g, Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V) := ∃ x ∈ e, v80 u v x ∧ x ∈ S
  have he : sel (e.map g) ↔ sel e := by
    constructor
    · rintro ⟨x, hx, ho, hs⟩
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have h := (outside y).mp ho
      exact ⟨y, hy, h, by simpa [g, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x, hx, ho, hs⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩, ho, hs⟩
  by_cases h : sel e
  · have step : v77 u v S e = e.map g := if_pos h
    rw [step, v77, if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : v77 u v S e = e := if_neg h
    rw [step, step]

lemma v46 {u v : V} (S : Set V) (E : Multiset (Sym2 V)) (e : Sym2 V) :
    (E.map (v77 u v S)).count e = E.count (v77 u v S e) := by
  let f := v77 u v S
  have inv := v10 u v S
  exact (congrArg (λ k ↦ (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))

lemma v16 {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x, v67 u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (v77 u v S) = E.map (v77 u v T) := by
  classical
  let rS := v37 u v S
  let rT := v37 u v T
  have cross (a x : V) (ha : a = u ∨ a = v) (hx : v80 u v x) :
      E.count (v77 u v S s(a,x)) = E.count (v77 u v T s(a,x)) := by
    by_cases e : v67 u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h, rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h, rT.keep _ _ ha hx (λ h' ↦ h ((same x e).mpr h'))]
    · have h₁ := nodup_iff_count_le_one.mp hE s(u,x)
      have h₂ := nodup_iff_count_le_one.mp hE s(v,x)
      simp [v67, hx] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx, rT.flip _ _ ha hx, rS.keep _ _ ha hx,
          rT.keep _ _ ha hx, hs, ht, not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [v46, v46]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : v80 u v a <;> by_cases hb : v80 u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩), rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a := a)]
      exact cross b a (by unfold v80 at hb; tauto) ha
    · exact cross a b (by unfold v80 at ha; tauto) hb
    · have both : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold v80 at *; tauto
      rw [rS.fixed _ _ (Or.inr both), rT.fixed _ _ (Or.inr both)]

lemma v6 [Fintype V] {u v : V} (hne : u ≠ v) (P : v84 V)
    (pack : (v82 P).Nodup) (w : V) (hw : v67 u v w (v82 P) = 1) :
    ∃ z, z ≠ w ∧ v67 u v z (v82 P) = 1 ∧
      ∃ P' : v84 V, (v82 P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        v82 P' = (v82 P).map (v77 u v {w,z}) ∧
        ∃ S : Set V, P.Rel (λ C D ↦ D.length = C.length ∧
          (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (v77 u v S)) P' := by
  obtain ⟨ps, hc, hp⟩ := v42 hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, v67]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := v18 ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he, related⟩ := hp S _ (v37 u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_, S, related⟩
  · rw [he, nodup_map_iff_of_injective (v10 u v S).injective]
    exact pack
  · apply v16 _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

end OMA.AlspachSwitch
end

                           
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev v75 (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

lemma v60 (a b : V) :
    (v75 V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [v75, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

lemma v66 (u v : V) (S : Set V) : (v75 V).map (v77 u v S) = v75 V := by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [v46]
  induction e using Sym2.ind with
  | h a b =>
    rw [v77]
    split
    · simp [Sym2.map_mk, v60]
    · rfl

end OMA.AlspachSwitch
end

                       
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

def v34 {V : Type*} (U : Set V) (C D : Cycle (completeGraph V)) : Prop :=
  C.length = D.length ∧
  (∀ x ∈ U, x ∈ C.walk.support ↔ x ∈ D.walk.support) ∧
  (∀ x ∈ U, ∀ y ∈ U, s(x,y) ∈ C.edges ↔ s(x,y) ∈ D.edges)

private lemma v20 {V : Type*} [DecidableEq V] {u v x : V}
    (hx : v80 u v x) (S : Set V) (e : Sym2 V) : x ∈ v77 u v S e ↔ x ∈ e := by
  classical
  rw [v77]
  split
  · rw [Sym2.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have fix := Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      exact (Equiv.swap u v).injective (h.trans fix.symm) ▸ hy
    · exact λ h ↦ ⟨x,h,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
  · rfl

lemma v7 {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (v77 u v S)) :
    v34 {t | v80 u v t} C D := by
  refine ⟨hl.symm,?_,?_⟩
  · intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil D.isCycle.not_nil]
    change (∃ e ∈ (C.edges : Multiset (Sym2 V)), x ∈ e) ↔ ∃ e ∈ (D.edges : Multiset (Sym2 V)), x ∈ e
    rw [he]
    constructor
    · rintro ⟨e,em,xe⟩
      exact ⟨_,mem_map_of_mem _ em,(v20 hx S e).mpr xe⟩
    · rintro ⟨e,em,xe⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp em
      exact ⟨i,hi,(v20 hx S i).mp xe⟩
  · intro x hx y hy
    change s(x,y) ∈ (C.edges : Multiset (Sym2 V)) ↔ s(x,y) ∈ (D.edges : Multiset (Sym2 V))
    rw [he]
    have fix := (v37 u v S).fixed x y (.inl ⟨hx,hy⟩)
    constructor
    · intro h
      exact fix ▸ mem_map_of_mem _ h
    · intro h
      obtain ⟨e,he',eq⟩ := mem_map.mp h
      exact (v10 u v S).injective (eq.trans fix.symm) ▸ he'

def v56 {V : Type*} [DecidableEq V] (u v : V) (C D : SimpleGraph.Cycle (completeGraph V)) :=
  v34 {t | v80 u v t} C D ∧
  ∀ e ∈ D.edges, e ∈ C.edges ∨ e.map (Equiv.swap u v) ∈ C.edges

lemma v8 {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : SimpleGraph.Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (v77 u v S)) :
    v56 u v C D := by
  classical
  refine ⟨v7 S C D hl he,?_⟩
  intro e hm
  change e ∈ (D.edges : Multiset (Sym2 V)) at hm
  rw [he] at hm
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hm
  rw [v77]
  split
  · right
    induction a using Sym2.ind with
    | h x y => simpa using ha
  · exact Or.inl ha

lemma v4 {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (P : v84 V) (pack : (v82 P).Nodup) (w : V)
    (hw : v67 u v w (v82 P) = 1) :
    ∃ z, z ≠ w ∧ v67 u v z (v82 P) = 1 ∧ ∃ Q : v84 V,
      (v82 Q).Nodup ∧ v82 Q = (v82 P).map (v77 u v {w,z}) ∧
      P.Rel (v56 u v) Q := by
  obtain ⟨z,ne,hi,Q,nd,_,eQ,S,rel⟩ := v6 hne P pack w hw
  refine ⟨z,ne,hi,Q,nd,eQ,?_⟩
  exact rel.mono (λ _ _ _ _ step ↦ v8 S _ _ step.1 step.2)

end BHP
end

                    
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

private lemma v32 (u v : V) (M : Multiset (Sym2 V)) (mate : V → V)
    (inv : Function.Involutive mate) (free : ∀ a, mate a ≠ a)
    (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V), (∀ t, (pins ps).count t = v67 u v t M) ∧
      ∀ S, v57 S ps →
        M.map (v77 u v S) = M ∨ M.map (v77 u v S) = M.map (Sym2.map (Equiv.swap u v)) := by
  classical
  let ps : List (V × V) := if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u := ⟨λ h ↦ h ▸ inv u, λ h ↦ h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,pins,v67,edge,symm.mp h,v80]
      grind
    · have h' := mt symm.mpr h
      by_cases ht : v80 u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,pins,v67,ht,edge,hu,hv,ht.2]
      · unfold v80 at ht
        have hu := free u
        have hv := free v
        rcases (show t = u ∨ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,pins,v67,v80,h',hu,hv]
  · intro S comp
    have v93 : mate u ≠ v → (mate u ∈ S ↔ mate v ∈ S) := by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on := mate u ∈ S ∧ mate u ≠ v
    let perm : V ≃ V := if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u ∨ a = v) (hx : v80 u v x) (hm : s(a,x) ∈ M) :
        v77 u v S s(a,x) = s(perm a,perm x) := by
      have hc := count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x := by split at hc <;> simp_all
      have h : mate u ≠ v := by rcases ha with rfl|rfl <;> grind [v80]
      have iffS : x ∈ S ↔ on := by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,v93 h]
      have px : perm x = x := by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(v37 u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(v37 u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have v91 : M.map (v77 u v S) = M.map (Sym2.map perm) := by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : v80 u v a <;> by_cases hb : v80 u v b
        · rw [(v37 ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a := a)] at hm ⊢
          rw [Sym2.eq_swap (a := perm a)]
          exact cross b a (by unfold v80 at hb; tauto) ha hm
        · exact cross a b (by unfold v80 at ha; tauto) hb hm
        · have aa : a = u ∨ a = v := by unfold v80 at ha; tauto
          have bb : b = u ∨ b = v := by unfold v80 at hb; tauto
          rw [(v37 ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b := by
            rintro rfl
            have := count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using v91)
    · exact Or.inl (by simpa [perm,h] using v91)

lemma v0 [Fintype V] {u v : V} (hne : u ≠ v) (P : v84 V)
    (M : Multiset (Sym2 V)) (mate : V → V) (inv : Function.Involutive mate)
    (free : ∀ a, mate a ≠ a) (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (v82 P + M).Nodup) (w : V) (hw : v67 u v w (v82 P + M) = 1) :
    ∃ z, z ≠ w ∧ v67 u v z (v82 P + M) = 1 ∧ ∃ Q N,
      P.Rel (v56 u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      v82 Q + N = (v82 P + M).map (v77 u v {w,z}) := by
  obtain ⟨cs,hc,changeC⟩ := v42 hne P
  obtain ⟨ms,hm,changeM⟩ := v32 u v M mate inv free edge
  have counts (t) : (pins (cs ++ ms)).count t = v67 u v t (v82 P + M) := by
    rw [v38, ← hc, ← hm]
    simp [pins]
  have bound (t) : (pins (cs ++ ms)).count t ≤ 2 := by
    rw [counts,v67]
    have h₁ := nodup_iff_count_le_one.mp nd s(u,t)
    have h₂ := nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩ := v18 _ bound w ((counts w).trans hw)
  obtain ⟨Q,_,eq,rel⟩ := changeC S _ (v37 ..)
    (λ p hp ↦ comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (v77 u v S),
    rel.mono (λ _ _ _ _ h ↦ v8 S _ _ h.1 h.2),
    changeM S (λ p hp ↦ comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq, ← Multiset.map_add]
  apply v16 _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)

end BHP
end

                      
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

def MatchingOrEmpty (M : Multiset (Sym2 V)) : Prop :=
  M = 0 ∨ ∃ mate : V → V, Function.Involutive mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0

lemma v13 [Fintype V] {u v : V} (hne : u ≠ v) (P : v84 V)
    (M E : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : (v82 P + M) + E = v75 V) (w : V) (hw : v67 u v w E = 1) :
    ∃ z, z ≠ w ∧ v67 u v z E = 1 ∧ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      P.Rel (v56 u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      (v82 Q + N) + E.map (v77 u v {w,z}) = v75 V := by
  have nd : (v82 P + M).Nodup :=
    nodup_of_le (show v82 P + M ≤ v75 V by rw [← full]; exact Multiset.le_add_right ..)
      (completeGraph V).edgeFinset.nodup
  have diff (x) : v67 u v x E = 1 ↔ v67 u v x (v82 P + M) = 1 := by
    by_cases hx : v80 u v x
    · have h := congrArg (v67 u v x) full
      rw [v38] at h
      have ht : v67 u v x (v75 V) = 2 := by
        simp [v67,hx,v60,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [v67,hx]
  have v41 : ∃ z, z ≠ w ∧ v67 u v z (v82 P + M) = 1 ∧ ∃ Q N,
      P.Rel (v56 u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      v82 Q + N = (v82 P + M).map (v77 u v {w,z}) := by
    rcases matchOK with rfl|⟨m,inv,free,edge⟩
    · simp only [add_zero,Multiset.map_zero,or_self] at nd diff ⊢
      obtain ⟨z,zw,hz,Q,_,eq,rel⟩ := v4 hne P nd w ((diff w).mp hw)
      exact ⟨z,zw,hz,Q,0,rel,rfl,by simpa using eq⟩
    · exact v0 hne P M m inv free edge nd w ((diff w).mp hw)
  obtain ⟨z,hz,hi,Q,N,rel,hm,eq⟩ := v41
  have lengths {A B : v84 V} (h : A.Rel (v56 u v) B) :
      B.map SimpleGraph.Cycle.length = A.map SimpleGraph.Cycle.length := by
    induction h with
    | zero => rfl
    | cons a _ ih => simp only [map_cons,a.1.1,ih]
  exact ⟨z,hz,(diff z).mpr hi,Q,N,lengths rel,rel,hm,
    by rw [eq,← Multiset.map_add,full,v66]⟩

end BHP
end

                       
section
namespace OMA.AlspachSwitch

open Multiset

def v64 {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V → Sym2 V :=
  Sym2.lift ⟨λ a b ↦
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    λ a b ↦ by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Sym2.eq_swap]
      · rw [if_neg h, if_neg (by tauto), Sym2.eq_swap]⟩

lemma v17 {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Multiset (Sym2 V)) :
    (E.map (Sym2.map f)).map (v64 (f u) (f v) (f w) (f z)) =
      (E.map (v64 u v w z)).map (Sym2.map f) := by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def, hx, hy, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, v64, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]

end OMA.AlspachSwitch
end

                              
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

lemma v23 (f : V ↪ W) (u v x : V) (E : Multiset (Sym2 V)) :
    v67 (f u) (f v) (f x) (E.map (Sym2.map f)) = v67 u v x E := by
  have out : v80 (f u) (f v) (f x) ↔ v80 u v x := by
    simp [v80]
  unfold v67
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))

omit [DecidableEq V] in
lemma v5 (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Multiset (Sym2 V)) :
    v67 (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have hm : x ∈ e.map f := he ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [v67, count_eq_zero_of_notMem (no u), count_eq_zero_of_notMem (no v)]

lemma v39 {u v w z : V} (hw : v80 u v w) (hz : v80 u v z) :
    v77 u v {w,z} = v64 u v w z := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [v77, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      v64, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind

end OMA.AlspachSwitch
end

                            
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

lemma embedded_mixed_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : v67 u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, v67 (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (v77 (f u) (f v) S) = D)
    (P : v84 W) (M : Multiset (Sym2 W)) (hm : MatchingOrEmpty M)
    (full : (v82 P + M) + (E.map (Sym2.map f) + D) = v75 W) :
    ∃ z, z ≠ w ∧ v67 u v z E = 1 ∧ ∃ (P' : v84 W) (N : Multiset (Sym2 W)),
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap (f u) (f v)))) ∧
      P.Rel (v56 (f u) (f v)) P' ∧
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      (v82 P' + N) + ((E.map (v64 u v w z)).map (Sym2.map f) + D) = v75 W := by
  have h (t : V) : v67 (f u) (f v) (f t) (E.map (Sym2.map f) + D) = v67 u v t E := by
    rw [v38, clear, v23, Nat.add_zero]
  obtain ⟨x, hne', hx, P', N, hl, rel, hN, hf⟩ := v13 (λ e ↦ hne (f.injective e)) P M _ hm full (f w)
    ((h w).trans hw)
  have v90 : x ∈ Set.range f := by
    by_contra off
    rw [v38, clear, v5 f u v x off E] at hx
    omega
  obtain ⟨z, rfl⟩ := v90
  have hz := (h z).symm.trans hx
  have out (t : V) (ht : v67 u v t E = 1) : v80 (f u) (f v) (f t) := by
    have base : v80 u v t := by
      by_contra bad
      simp [v67, bad] at ht
    exact ⟨λ e ↦ base.1 (f.injective e), λ e ↦ base.2 (f.injective e)⟩
  refine ⟨z, λ e ↦ hne' (congrArg f e), hz, P', N, hN, rel, hl, ?_⟩
  rwa [Multiset.map_add, fixed, v39 (out w hw) (out z hz), v17] at hf

end BHP
end

                     
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

lemma restore_matching {V : Type*} [Fintype V] [DecidableEq V] (g : V ≃ V)
    (M N : Multiset (Sym2 V)) (C : v84 V) (hn : N = M ∨ N = M.map (Sym2.map g))
    (full : v82 C + N = v75 V) :
    ∃ D : v84 V, v82 D + M = v75 V ∧
      D.map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
  rcases hn with rfl|rfl
  · exact ⟨C,full,rfl⟩
  let f : completeGraph V →g completeGraph V := ⟨g.symm,λ h ↦ g.symm.injective.ne h⟩
  have inj : Function.Injective f := g.symm.injective
  let lift (c : SimpleGraph.Cycle (completeGraph V)) : SimpleGraph.Cycle (completeGraph V) :=
    ⟨f c.base,c.walk.map f,(Walk.isCycle_map_iff_of_injective inj).mpr c.isCycle⟩
  have lengths : (C.map lift).map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl λ c _ ↦ Walk.length_map f c.walk
  have cov (P : v84 V) : v82 (P.map lift) =
      (v82 P).map (Sym2.map g.symm) := by
    induction P using Multiset.induction_on with
    | empty => simp [v82]
    | cons c P ih =>
      rw [map_cons,show v82 (lift c ::ₘ _) = _ from cons_bind ..,
        show v82 (c ::ₘ P) = _ from cons_bind ..,Multiset.map_add]
      change _ + v82 (P.map lift) = _ + (v82 P).map _
      rw [← ih]
      exact congrArg (· + v82 (P.map lift))
        (congrArg (λ l : List (Sym2 V) ↦ (l : Multiset (Sym2 V))) (Walk.edges_map f c.walk))
  refine ⟨_,?_,lengths⟩
  rw [cov]
  have v85 : (M.map (Sym2.map g)).map (Sym2.map g.symm) = M := by
    rw [Multiset.map_map]
    simp [Sym2.map_map]
  rw [← v85,← Multiset.map_add,full]
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    have eq : Sym2.map g.symm s(g a,g b) = s(a,b) := by simp
    rw [← eq,count_map_eq_count' _ _ (Sym2.map.injective g.symm.injective),eq,v60,v60]
    simp

end BHP
end

                   
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

lemma lengths_lift (f : G →g H) (hf : Function.Injective f) (C : Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf)) = lengths C := by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl λ c _ ↦ Walk.length_map f c.walk

open Classical in
noncomputable def v76 (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter λ c ↦ e ∈ c.edges).card

lemma change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

lemma v1 [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, v76 C e = 1 := by
  have h : dv = (λ x y ↦ Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
lemma v36 (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    v76 (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + v76 C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [v76, h, Nat.add_comm]

end BHP
end

                
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def v92 (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def v79 (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

lemma v53 {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : v79 p d = v79 q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

lemma v11 (v107 : v92 n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = v79 p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [v79]⟩
      · exact ⟨_,hba,a,by simp [v79]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := v107 d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

end TwoHams
end

                    
section
open SimpleGraph AlspachConjecture

namespace TwoHams

lemma v44 {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {G : SimpleGraph V} {m : Multiset ℕ} (h : v74 G m) :
    v74 (G.map f) m := by
  classical
  let hom := (Embedding.map f G).toHom
  let move (c : Cycle G) : Cycle (G.map f) :=
    ⟨f c.base,c.walk.map hom,c.isCycle.map f.injective⟩
  have edge (c : Cycle G) (e : Sym2 V) :
      f.sym2Map e ∈ (move c).edges ↔ e ∈ c.edges := by
    change _ ∈ (c.walk.map hom).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    exact ⟨λ ⟨d,hd,eq⟩ ↦ f.sym2Map.injective eq ▸ hd,λ he ↦ ⟨_,he,rfl⟩⟩
  obtain ⟨C,dec,rfl⟩ := h
  refine ⟨C.map move,?_,?_⟩
  · intro e he
    have mem : e ∈ (G.map f).edgeSet := by
      apply mem_edgeFinset.mp
      convert he using 0
      congr!
    rw [edgeSet_map] at mem
    obtain ⟨d,hd,rfl⟩ := mem
    rw [Multiset.filter_map,Multiset.card_map]
    simpa only [Function.comp_def,edge] using dec d (mem_edgeFinset.mpr hd)
  · change Multiset.map _ (Multiset.map move C) = Multiset.map _ C
    rw [Multiset.map_map]
    exact congrArg (λ g ↦ Multiset.map g C) (funext λ c ↦ c.walk.length_map hom)

end TwoHams
end

            
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def v89 (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (v89 v b vs).map (.cons h) else none

def v97? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← v89 G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (v97? G)

lemma realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (v76 : ∀ x y, G.Adj x y →
      ((cycles G rows).filter λ c ↦ decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : v74 G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact v76 x y (mem_edgeFinset.mp he)
  unfold v74
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

            
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def cell (n : ℕ) [NeZero n] (o : ℕ → ℕ) (i d : ℕ) :=
  v79 ((i + o d : ℕ) : Fin n) d

def v94 (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (a t : ℕ) :
    SimpleGraph (Fin n) :=
  fromEdgeSet {e | ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d}

lemma v68 (hs : v92 n S) (o : ℕ → ℕ) (a t : ℕ) (e) :
    e ∈ (v94 n S o a t).edgeSet ↔
    ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d := by
  rw [v94,edgeSet_fromEdgeSet]
  refine ⟨λ h ↦ h.1,λ h ↦ ⟨h,?_⟩⟩
  obtain ⟨i,d,_,_,hd,rfl⟩ := h
  have he := (v11 hs (cell n o i d)).mpr ⟨d,hd,_,rfl⟩
  exact (Circulant n S).not_isDiag_of_mem_edgeSet he

lemma full (hs : v92 n S) (o : ℕ → ℕ) :
    v94 n S o 0 n = Circulant n S := by
  apply edgeSet_inj.mp
  ext e
  rw [v68 hs,v11 hs]
  constructor
  · rintro ⟨i,d,_,_,hd,rfl⟩
    exact ⟨d,hd,_,rfl⟩
  · rintro ⟨d,hd,p,rfl⟩
    let i := p - (o d : Fin n)
    refine ⟨i.val,d,Nat.zero_le _,by simp,hd,?_⟩
    simp [cell,i]

lemma v52 (hs : v92 n S) (o : ℕ → ℕ) {a t u : ℕ} (room : a+t+u ≤ n) :
    v94 n S o a (t+u) = v94 n S o a t ⊔ v94 n S o (a+t) u ∧
    Disjoint (v94 n S o a t).edgeSet (v94 n S o (a+t) u).edgeSet := by
  constructor
  · apply edgeSet_inj.mp
    ext e
    simp only [edgeSet_sup,Set.mem_union,v68 hs]
    constructor
    · rintro ⟨i,d,lo,hi,hd,h⟩
      by_cases c : i < a+t
      · exact Or.inl ⟨i,d,lo,c,hd,h⟩
      · exact Or.inr ⟨i,d,by omega,by omega,hd,h⟩
    · rintro (⟨i,d,lo,hi,hd,h⟩|⟨i,d,lo,hi,hd,h⟩) <;>
        exact ⟨i,d,by omega,by omega,hd,h⟩
  · apply Set.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨j,f,jl,jh,hf,eq'⟩ := (v68 hs o a t e).mp h₁
    obtain ⟨i,d,il,ih,hd,eq⟩ := (v68 hs o (a+t) u e).mp h₂
    obtain ⟨p,rfl⟩ := v53 (hs _ hd) (hs _ hf) (eq.symm.trans eq')
    push_cast at p
    have v := congrArg Fin.val (add_right_cancel p)
    simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i<n by omega),
      Nat.mod_eq_of_lt (show j<n by omega)] at v
    omega

lemma v86 (hs : v92 n S) (o : ℕ → ℕ) {a t u : ℕ}
    (room : a+t+u ≤ n) {m r : Multiset ℕ}
    (left : v74 (v94 n S o a t) m)
    (right : v74 (v94 n S o (a+t) u) r) :
    v74 (v94 n S o a (t+u)) (m+r) := by
  obtain ⟨eq,dis⟩ := v52 hs o room
  rw [eq]
  apply join le_sup_left le_sup_right _ left right
  intro e he
  rw [edgeSet_sup,Set.mem_union] at he
  exact ⟨λ h₂ h₁ ↦ Set.disjoint_left.mp dis h₁ h₂,he.resolve_left⟩

def v83 (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Prop :=
  x < y ∧ y-x ∈ S ∧ o (y-x) ≤ x ∧ x < t+o (y-x)

instance (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Decidable (v83 S o t x y) := by
  unfold v83; infer_instance

def window (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : SimpleGraph (Fin k) where
  Adj x y := v83 S o t x.val y.val ∨ v83 S o t y.val x.val
  symm := ⟨λ _ _ ↦ Or.symm⟩
  loopless := ⟨λ _ h ↦ by rcases h with h|h <;> exact (lt_irrefl _ h.1)⟩

instance (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : DecidableRel (window k S o t).Adj :=
  λ _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

def v29 {k n : ℕ} [NeZero n] (a : ℕ) (hk : k≤n) : Fin k ↪ Fin n := {
    toFun x := (a : Fin n) + (x.val : Fin n)
    inj' := by
      intro x y eq
      have v := congrArg Fin.val (add_left_cancel eq)
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (x.isLt.trans_le hk),
        Nat.mod_eq_of_lt (y.isLt.trans_le hk),Fin.val_inj] using v }

lemma v62 (hs : v92 n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) :
    (window k S o t).map (v29 a hk) = v94 n S o a t := by
  let f := v29 a hk
  change (window k S o t).map f = _
  apply edgeSet_inj.mp
  ext e
  rw [edgeSet_map,Set.mem_image,v68 hs]
  have next (x y : Fin k) (d : ℕ) (eq : x.val+d=y.val) :
      s(f x,f y) = v79 (f x) d := by
    change s((a:Fin n)+(x.val:Fin n),(a:Fin n)+(y.val:Fin n)) = s((a:Fin n)+(x.val:Fin n),((a:Fin n)+(x.val:Fin n))+(d:Fin n))
    rw [←eq,Nat.cast_add,add_assoc]
  have fwd (x y : Fin k) (hxy : v83 S o t x.val y.val) :
      ∃ i d, a ≤ i ∧ i<a+t ∧ d∈S ∧ s(f x,f y) = cell n o i d := by
    let d := y.val-x.val
    obtain ⟨lt,hd,lo,hi⟩ := hxy
    refine ⟨a+(x.val-o d),d,by omega,by dsimp [d]; omega,hd,?_⟩
    rw [next x y d (by dsimp [d]; omega)]
    unfold cell
    congr 1
    change (a:Fin n)+(x.val:Fin n) = _
    rw [← Nat.cast_add]
    congr 1
    dsimp [d]
    omega
  constructor
  · rintro ⟨q,hq,rfl⟩
    induction q using Sym2.ind with
    | h x y =>
      rcases hq with hxy|hyx
      · exact fwd x y hxy
      · obtain ⟨i,d,lo,hi,hd,eq⟩ := fwd y x hyx
        exact ⟨i,d,lo,hi,hd,Sym2.eq_swap.trans eq⟩
  · rintro ⟨i,d,lo,hi,hd,rfl⟩
    have lim := bound d hd
    have pos := (hs d hd).1
    let x : Fin k := ⟨i-a+o d,by omega⟩
    let y : Fin k := ⟨x.val+d,by dsimp [x]; omega⟩
    refine ⟨s(x,y),Or.inl ?_,?_⟩
    · dsimp [v83,x,y]
      simpa only [Nat.add_sub_cancel_left] using
        (show i-a+o d < i-a+o d+d ∧ d∈S ∧ o d ≤ i-a+o d ∧ i-a+o d<t+o d from
          ⟨by omega,hd,by omega,by omega⟩)
    · change s(f x,f y) = _
      rw [next x y d rfl]
      unfold cell
      congr 1
      change (a:Fin n)+((i-a+o d : ℕ):Fin n) = _
      rw [← Nat.cast_add]
      congr 1
      omega

lemma v105 (hs : v92 n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) {m : Multiset ℕ}
    (h : v74 (window k S o t) m) : v74 (v94 n S o a t) m := by
  exact v62 hs o hk bound a ▸ v44 (v29 a hk) h

end TwoHams.JGraph
end

                   
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

variable {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}

def Pack (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) (m : Multiset ℕ) :=
  ∀ a, a+t ≤ n → v74 (v94 n S o a t) m

lemma v70 (hs : v92 n S) : Pack n S o 0 0 := by
  classical
  intro a _
  refine ⟨0,?_,rfl⟩
  intro e he
  have h := (v68 hs o a 0 e).mp (mem_edgeFinset.mp he)
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega

lemma Pack.add {t u : ℕ} {m r : Multiset ℕ} (h : Pack n S o t m)
    (g : Pack n S o u r) (hs : v92 n S) : Pack n S o (t+u) (m+r) := by
  intro a room
  exact v86 hs o (by omega) (h a (by omega)) (g (a+t) (by omega))

lemma v71 (x y z i j k : ℕ) :
    v103 (x+i) (y+j) (z+k) = v103 x y z + v103 i j k := by
  simp only [v103,rep,Multiset.replicate_add]
  ac_rfl

lemma v69 {t x y z b i j k : ℕ} (hs : v92 n S)
    (tile : Pack n S o b (v103 i j k))
    (bg : b ≤ t) (ix : i ≤ x) (jy : j ≤ y) (kz : k ≤ z)
    (rest : Pack n S o (t-b) (v103 (x-i) (y-j) (z-k))) :
    Pack n S o t (v103 x y z) := by
  simpa only [←v71,Nat.sub_add_cancel bg,Nat.sub_add_cancel ix,
    Nat.sub_add_cancel jy,Nat.sub_add_cancel kz] using rest.add tile hs

structure v54 where
  cells : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  rows : List (List ℕ)
  deriving DecidableEq

def v54.vertices (p : v54) (k : ℕ) [NeZero k] : List (List (Fin k)) :=
  p.rows.map (List.map λ v : ℕ ↦ (v : Fin k))

def v54.CheckedWith (p : v54) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  let k := p.cells+pad+1
  let G := window k S o p.cells
  let C := Table.cycles G (p.vertices k)
  (∀ i j, G.Adj i j → (C.filter λ c ↦ decide (s(i,j) ∈ c.edges)).length = 1) ∧
    (C.map SimpleGraph.Cycle.length : Multiset ℕ) = v103 p.x p.y p.z + extra ∧
    0 < p.cells ∧ 3*p.x+4*p.y+5*p.z+extra.sum=w*p.cells

instance (p : v54) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.CheckedWith extra w pad S o) := by unfold v54.CheckedWith; infer_instance

abbrev v54.Checked (p : v54) := p.CheckedWith 0

lemma v54.packWith {p : v54} {extra : Multiset ℕ} {w pad : ℕ} (hs : v92 n S)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1) (room : p.cells+pad+1 ≤ n)
    (h : p.CheckedWith extra w pad S o) : Pack n S o p.cells (v103 p.x p.y p.z + extra) := by
  intro a _
  apply v105 hs o room (λ d hd ↦ by have := bound d hd; omega)
  exact Table.realizes _ (p.vertices _) _ h.1 h.2.1

def v54.Usable (p : v54) (P : ℕ → ℕ → ℕ → Prop) (x y z : ℕ) : Prop :=
  p.x ≤ x ∧ p.y ≤ y ∧ p.z ≤ z ∧ P (x-p.x) (y-p.y) (z-p.z)

instance (p : v54) (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] (x y z : ℕ) :
    Decidable (p.Usable P x y z) := by unfold v54.Usable; infer_instance

lemma v33 (hs : v92 n S) {w pad : ℕ} (positive : 0 < w)
    (B : List v54) (P : ℕ → ℕ → ℕ → Prop)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (available : ∀ p ∈ B, Pack n S o p.cells (v103 p.x p.y p.z))
    (peel : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    Pack n S o t (v103 x y z) := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases zero : x+y+z=0
    · obtain ⟨rfl,rfl,rfl⟩ : x=0 ∧ y=0 ∧ z=0 := by omega
      have ht : t=0 := by simpa [Nat.ne_of_gt positive] using total.symm
      subst t
      simpa [v103,rep] using (v70 (o := o) hs)
    obtain ⟨p,hp,hx,hy,hz,hP⟩ := peel x y z ok (by omega) (by simp [total])
    have v96 := tables p hp
    have eq : 3*p.x+4*p.y+5*p.z = w*p.cells := by simpa using v96.2.2.2
    have v101 : p.cells ≤ t := by
      by_contra! lt
      have := Nat.mul_lt_mul_of_pos_left lt positive
      omega
    apply v69 (i := p.x) (j := p.y) (k := p.z) (b := p.cells) hs (available p hp) v101 hx hy hz
    apply ih _ (by have hc : 0 < p.cells := v96.2.2.1; omega) _ _ _ _ hP
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
    omega

lemma v63 (hs : v92 n S) {w pad : ℕ} (positive : 0 < w)
    (B : List v54) (P : ℕ → ℕ → ℕ → Prop)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (room : ∀ p ∈ B, p.cells+pad+1 ≤ n)
    (peel : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    Pack n S o t (v103 x y z) := by
  apply v33 hs positive B P tables _ peel t x y z total ok
  intro p hp
  simpa using v54.packWith hs bound (room p hp) (tables p hp)

end TwoHams.JGraph
end

             
section
open SimpleGraph

namespace TwoHams.JGraph.Width5

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev S : Finset ℕ := {1,2,3,4,6}
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def o : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | _ => 0

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def v112 : List v54 := [
  ⟨1,0,0,1,
    [[0,6,3,2,4]]⟩,
  ⟨3,1,3,0,
    [[0,6,2,4], [1,7,4,5], [2,8,5,3], [3,4,6]]⟩,
  ⟨3,2,1,1,
    [[0,6,4], [1,7,4,3,5], [3,2,6], [2,8,5,4]]⟩,
  ⟨4,0,5,0,
    [[0,6,2,4], [1,7,4,5], [2,8,5,3], [3,7,5,6], [3,9,6,4]]⟩,
  ⟨4,4,2,0,
    [[0,6,2,4], [1,7,5], [2,8,5,3], [4,3,7], [3,9,6], [4,6,5]]⟩,
  ⟨5,3,4,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,6,5], [4,10,7], [5,7,6,8]]⟩,
  ⟨5,5,0,2,
    [[0,6,7,3,4], [2,8,6,9,3], [2,6,4], [5,4,8], [1,7,5], [3,5,6], [4,10,7]]⟩,
  ⟨5,7,1,0,
    [[0,6,4], [3,9,6,5], [4,10,7], [1,7,5], [3,7,6], [2,4,3], [5,4,8], [2,8,6]]⟩,
  ⟨6,2,6,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,10,7,6], [5,6,8], [4,5,9,7], [5,11,8,7]]⟩,
  ⟨6,6,3,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,6,5], [4,10,7], [5,9,7], [5,11,8], [6,8,7]]⟩,
  ⟨6,10,0,0,
    [[0,6,4], [1,7,5], [2,8,4], [3,2,6], [3,9,7], [3,5,4], [4,10,7], [5,11,8], [6,5,9], [6,8,7]]⟩,
  ⟨7,5,5,0,
    [[0,6,2,4], [1,7,3,5], [2,8,4,3], [3,9,6], [4,6,5], [5,9,7], [5,11,8], [6,12,9,8], [7,6,10], [4,10,8,7]]⟩,
  ⟨7,9,2,0,
    [[0,6,2,4], [1,7,5], [2,8,4,3], [3,7,6], [4,6,5], [5,11,8], [3,9,5], [6,12,9], [6,10,8], [4,10,7], [7,9,8]]⟩,
  ⟨8,12,1,0,
    [[0,6,7,4], [2,8,4], [3,2,6], [3,9,7], [3,5,4], [4,10,6], [5,6,8], [5,11,9], [1,7,5], [6,12,9], [7,13,10], [8,7,11], [8,10,9]]⟩]

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev Good (x y z : ℕ) : Prop :=
  (x ≠ 2 ∨ y ≠ 1 ∨ z ≠ 0) ∧ (x % 10 ≠ 5 ∨ y ≠ 0 ∨ 2 ≤ z)

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma v81 : ∀ p ∈ v112, p.Checked 5 5 S o := by decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma peel (x y z : ℕ) (ok : Good x y z) (pos : 0 < x+y+z)
    (eq : (3*x+4*y+5*z)%5=0) : ∃ p ∈ v112, p.Usable Good x y z := by
  by_cases large : 13 ≤ x
  · refine ⟨v112[10],by decide,?_⟩
    change 10 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ Good (x-10) (y-0) (z-0)
    unfold Good at *
    omega
  by_cases large : 7 ≤ y
  · refine ⟨v112[3],by decide,?_⟩
    change 0 ≤ x ∧ 5 ≤ y ∧ 0 ≤ z ∧ Good (x-0) (y-5) (z-0)
    unfold Good at *
    omega
  by_cases large : 3 ≤ z
  · refine ⟨v112[0],by decide,?_⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 1 ≤ z ∧ Good (x-0) (y-0) (z-1)
    unfold Good at *
    omega
  have v88 : ∀ i : Fin 13, ∀ j : Fin 7, ∀ k : Fin 3, Good i j k →
      0 < i.val+j.val+k.val → (3*i.val+4*j.val+5*k.val)%5=0 →
      ∃ p ∈ v112, p.Usable Good i j k := by decide +kernel
  exact v88 ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ok pos eq

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pack345 {n : ℕ} [NeZero n] (hn : 15 ≤ n) (t x y z : ℕ)
    (total : 3*x+4*y+5*z=5*t) (ok : (x ≠ 2 ∨ y ≠ 1 ∨ z ≠ 0) ∧ (x % 10 ≠ 5 ∨ y ≠ 0 ∨ 2 ≤ z)) : Pack n S o t (v103 x y z) := by
  have hs : v92 n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fits : ∀ p ∈ v112, p.cells+5+1 ≤ 15 := by decide
  exact v63 hs (by decide) v112 Good (by decide) v81
    (λ p hp ↦ (fits p hp).trans hn) peel t x y z total ok

end TwoHams.JGraph.Width5
end

                    
section
open SimpleGraph AlspachConjecture OMA.AlspachSwitch Multiset
namespace TwoHams.FiveSwitch

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev W := Fin 10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev headGraph := JGraph.window 10 JGraph.Width5.S JGraph.Width5.o 4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev headEdges := headGraph.edgeFinset.val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def rows (z : W) : List (List W) :=
  if z=5 then [[0,2,8,5,4],[0,5,6],[1,5,7],[2,4,6],[3,4,7],[3,6,9]]
  else if z=7 then [[0,2,8,5,6],[0,4,7],[1,5,7],[2,4,6],[3,4,5],[3,6,9]]
  else [[0,2,8,5,4],[0,6,9],[1,5,7],[2,4,6],[3,4,7],[3,5,6]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def v87 (z : W) : v84 W := Table.cycles (completeGraph W) (rows z)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma v109 : v67 (0 : W) 3 2 headEdges = 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma v78 : ∀ z : W, z≠2 → v67 0 3 z headEdges=1 →
    v82 (v87 z) = headEdges.map (v64 0 3 2 z) ∧
    lengths (v87 z) = rep 5 3 + {5} := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma repair {n : ℕ} (f : W ↪ Fin n) (P : v84 (Fin n))
    (M : Multiset (Sym2 (Fin n))) (hm : BHP.MatchingOrEmpty M)
    (full : v82 P + M + headEdges.map (Sym2.map f) = v75 (Fin n)) :
    ∃ Q : v84 (Fin n), v82 Q + M = v75 (Fin n) ∧
      lengths Q = (rep 5 3 + {5}) + lengths P := by
  classical
  obtain ⟨z,ne,inc,R,N,matching,_,len,cover⟩ := BHP.embedded_mixed_switch f 0 3 2
    (by decide) headEdges v109 0 (by simp [v67]) (by simp) P M hm (by simpa using full)
  obtain ⟨cert,size⟩ := v78 z ne inc
  let g : completeGraph W →g completeGraph (Fin n) := ⟨f,λ h ↦ f.injective.ne h⟩
  let lift := BHP.liftCycle g f.injective
  have transport (C : v84 W) : v82 (C.map lift) = (v82 C).map (Sym2.map f) := by
    induction C using Multiset.induction_on with
    | empty => rfl
    | cons c C ih =>
      rw [map_cons,show v82 (lift c ::ₘ _) = ((lift c).edges : Multiset _) + v82 (C.map lift) from cons_bind ..,
        show v82 (c ::ₘ C) = (c.edges : Multiset _) + v82 C from cons_bind .., Multiset.map_add,ih]
      congr 1
      exact congrArg (λ L : List (Sym2 (Fin n)) ↦ (L : Multiset (Sym2 (Fin n)))) (c.walk.edges_map g)
  let F := (v87 z).map lift
  have done : v82 (F+R) + N = v75 (Fin n) := by
    rw [show v82 (F+R)=v82 F+v82 R from add_bind .., add_assoc,add_comm (v82 F)]
    simpa [F,transport,cert] using cover
  obtain ⟨Q,hQ,lQ⟩ := BHP.restore_matching _ M N (F+R) matching done
  refine ⟨Q,hQ,?_⟩
  change lengths Q = lengths (F+R) at lQ
  change lengths R = lengths P at len
  rw [lQ, lengths, Multiset.map_add]
  exact congrArg₂ (·+·) ((BHP.lengths_lift g f.injective _).trans size) len

end TwoHams.FiveSwitch
end

             
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G H : SimpleGraph V}

lemma v28 (C : Multiset (Cycle G))
    (hs : ∀ c ∈ C, ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    ∃ D : Multiset (Cycle H), lengths D = lengths C ∧ ∀ e, v76 D e = v76 C e := by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H :=
    ⟨c.val.base, c.val.walk.transfer H (hs _ c.property), c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges := Walk.edges_transfer .. 
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map pull, ?_, ?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl λ c _ ↦ hl c).trans (C.attach_map_val' _)
  · intro e
    unfold v76
    rw [Multiset.filter_map, Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (λ c _ ↦ by simp [he]))

lemma v3 {C : Multiset (Cycle G)} {e : Sym2 V} (hc : 0 < v76 C e) :
    e ∈ G.edgeSet := by
  classical
  obtain ⟨c,hc⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2

open Classical in
lemma v25 [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Multiset (Cycle G)) (hc : ∀ e, v76 C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = lengths C := by
  classical
  have hdec : dv = (λ x y ↦ Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet := by
    by_contra hn
    have hx : 0 < v76 C e := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩ := v28 C hs
  refine ⟨D,(v1 _).mpr (λ e he ↦ ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]

end BHP
end

                       
section
namespace BHP
open Multiset SimpleGraph AlspachConjecture OMA.AlspachSwitch

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
lemma perfect_matching_edges (I : (completeGraph V).Subgraph) (hI : I.IsPerfectMatching) :
    MatchingOrEmpty I.spanningCoe.edgeFinset.val := by
  classical
  let m (x : V) := (Subgraph.isPerfectMatching_iff.mp hI x).choose
  have adj (x) : I.Adj x (m x) := (Subgraph.isPerfectMatching_iff.mp hI x).choose_spec.1
  have inv (x) : m (m x) = x := hI.1.eq_of_adj_left (adj _) (adj x).symm
  refine Or.inr ⟨m,inv,λ x ↦ (I.adj_sub (adj x)).symm,?_⟩
  intro a b
  by_cases h : m a = b
  · rw [if_pos h]
    exact nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
      (mem_edgeFinset.mpr (h ▸ adj a))
  · rw [if_neg h,count_eq_zero]
    intro he
    exact h (hI.1.eq_of_adj_left (adj a) (mem_edgeFinset.mp he))

omit [Fintype V] in
lemma v2 (C : v84 V) (e : Sym2 V) :
    (v82 C).count e = v76 C e := by
  classical
  induction C using Multiset.induction_on with
  | empty => simp [v82,v76]
  | cons c C ih =>
    rw [show v82 (c ::ₘ C) = (c.edges : Multiset _) + v82 C from cons_bind ..,
      count_add, ih,v36]
    by_cases h : e ∈ c.edges
    · rw [if_pos h, nodup_iff_count_eq_one.mp (show (c.edges : Multiset (Sym2 V)).Nodup from c.isCycle.isTrail.edges_nodup) _ h]
    · rw [if_neg h, count_eq_zero_of_notMem h]

open Classical in
lemma realizes_off_matching (I : (completeGraph V).Subgraph) (P : v84 V)
    (full : v82 P + I.spanningCoe.edgeFinset.val = v75 V) :
    ∃ D : Multiset (SimpleGraph.Cycle (completeGraph V \ I.spanningCoe)),
      IsCycleDecomposition _ D ∧ lengths D = lengths P := by
  classical
  apply v25 P
  intro e
  have h := congrArg (count e) full
  rw [count_add,v2] at h
  induction e using Sym2.ind with
  | h a b =>
    rw [v60] at h
    by_cases hi : I.Adj a b
    · have one := nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
        (mem_edgeFinset.mpr hi : s(a,b) ∈ I.spanningCoe.edgeFinset)
      change v76 P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [if_neg (λ hh ↦ hh.2 hi)]
      rw [one,if_neg (I.adj_sub hi)] at h
      omega
    · have zero := count_eq_zero_of_notMem (show s(a,b) ∉ I.spanningCoe.edgeFinset.val from
        λ hm ↦ hi (mem_edgeFinset.mp hm))
      change v76 P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [zero,add_zero] at h
      by_cases eq : a = b <;> simpa [eq,hi] using h

open Classical in
lemma matching_complement_edges (I : (completeGraph V).Subgraph) :
    (completeGraph V \ I.spanningCoe).edgeFinset.val + I.spanningCoe.edgeFinset.val = v75 V := by
  classical
  have cnt (s : Finset (Sym2 V)) (e : Sym2 V) : s.val.count e = if e ∈ s then 1 else 0 := by
    by_cases h : e ∈ s
    · exact (nodup_iff_count_eq_one.mp s.nodup _ h).trans (if_pos h).symm
    · rw [if_neg h,count_eq_zero]; exact h
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    rw [count_add,v60]
    simp only [cnt,mem_edgeFinset,mem_edgeSet]
    change (if a ≠ b ∧ ¬ I.Adj a b then 1 else 0) + (if I.Adj a b then 1 else 0) =
      if a = b then 0 else 1
    have ne : I.Adj a b → a ≠ b := λ h ↦ I.adj_sub h
    split_ifs <;> grind

open Classical in
lemma packing_from_decomposition {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Multiset (Sym2 V)) (v102 : G.edgeFinset.val + M = v75 V)
    {D : Multiset (SimpleGraph.Cycle G)} (hd : IsCycleDecomposition G D) :
    ∃ P : v84 V, lengths P = lengths D ∧ v82 P + M = v75 V := by
  classical
  obtain ⟨P,lp,cov⟩ := v28 (H := completeGraph V) D (λ c _ e he ↦
    (SimpleGraph.edgeSet_mono (show G ≤ completeGraph V from le_top)) (c.walk.edges_subset_edgeSet he))
  refine ⟨P,lp,?_⟩
  suffices eq : v82 P = G.edgeFinset.val by rw [eq,v102]
  apply Multiset.ext.mpr
  intro e
  rw [v2,cov]
  by_cases h : e ∈ G.edgeFinset
  · exact ((v1 _).mp hd e h).trans
      (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ h).symm
  · rw [count_eq_zero_of_notMem h]
    by_contra! pos
    exact h (mem_edgeFinset.mpr (v3 (by omega : 0 < v76 D e)))

end BHP
end

              
section
open SimpleGraph AlspachConjecture OMA.AlspachSwitch
namespace TwoHams
open JGraph

lemma v14 {n x : ℕ} [NeZero n] (hn : 16 ≤ n) (mod : n%6=4)
    (wt : 3*x+5=5*n) {b : Multiset ℕ} (bulkPart : v15 n 5 b) :
    v21 n ((rep x 3 + {5}) + b) := by
  classical
  obtain ⟨J,hJ,sub,bulkCycles⟩ := bulkPart
  let K := completeGraph (Fin n) \ J.spanningCoe
  let S := Width5.S
  let o := Width5.o
  let H := v94 n S o 0 4
  let T := v94 n S o 4 (n-4)
  let f := v29 (n:=n) 0 (by omega : 10 ≤ n)
  have v107 : v92 n S := by
    intro j hj
    simp only [S,Width5.S,Finset.mem_insert,Finset.mem_singleton] at hj
    omega
  have split : Circulant n (v100 5) = H ⊔ T ∧ Disjoint H.edgeSet T.edgeSet := by
    have split := v52 v107 o (a:=0) (t:=4) (u:=n-4) (by omega)
    simpa only [Nat.zero_add,show 4+(n-4)=n by omega,full v107 o,show v100 5=S by decide] using split
  have head : FiveSwitch.headGraph.map f = H :=
    v62 v107 o (by omega) (by decide) 0
  have cycles : v74 T (rep (10*(n/6)) 3) := by
    have t := Width5.pack345 (n:=n) (by omega) (n-4) (10*(n/6)) 0 0 (by omega)
      (by constructor <;> omega)
    simpa [T,v103,rep] using t 4 (by omega)
  have hH : H ≤ K := le_sup_left.trans (split.1 ▸ sub)
  have hT : T ≤ K := le_sup_right.trans (split.1 ▸ sub)
  have off : v74 (K \ H) (rep (10*(n/6)) 3 + b) := by
    rw [split.1] at bulkCycles
    apply join (G:=T) (H:=K \ (H ⊔ T)) _ _ _ cycles bulkCycles
    · intro u v ht
      exact ⟨hT ht,λ hh ↦ (Set.disjoint_left.mp split.2 : ∀ ⦃e⦄, e∈H.edgeSet → e∈T.edgeSet → False) (show s(u,v)∈H.edgeSet from hh) ht⟩
    · intro u v ht
      exact ⟨ht.1,λ hh ↦ ht.2 (Or.inl hh)⟩
    · intro e he
      induction e using Sym2.ind with
      | h u v =>
        change K.Adj u v ∧ ¬H.Adj u v at he
        change (K.Adj u v ∧ ¬(H.Adj u v ∨ T.Adj u v)) ↔ ¬T.Adj u v
        tauto
  obtain ⟨C,cov,sizes⟩ := off
  let M := J.spanningCoe.edgeFinset.val
  have headEdges : H.edgeFinset.val = FiveSwitch.headEdges.map (Sym2.map f) := by
    apply (Multiset.Nodup.ext H.edgeFinset.nodup (Multiset.Nodup.map (Sym2.map.injective f.injective)
      (show FiveSwitch.headEdges.Nodup from Finset.nodup _))).mpr
    intro e
    simp only [Multiset.mem_map,Finset.mem_val,mem_edgeFinset,←head,edgeSet_map,Set.mem_image]
    rfl
  have v102 : (K \ H).edgeFinset.val + (M + FiveSwitch.headEdges.map (Sym2.map f)) = v75 (Fin n) := by
    rw [←headEdges,add_comm M H.edgeFinset.val,←add_assoc]
    have subE : H.edgeFinset ⊆ K.edgeFinset := λ _ h ↦ mem_edgeFinset.mpr
      (edgeSet_mono hH (mem_edgeFinset.mp h))
    rw [edgeFinset_sdiff]
    change (K.edgeFinset.val-H.edgeFinset.val+H.edgeFinset.val)+M = _
    rw [tsub_add_cancel_of_le (Finset.val_le_iff.mpr subE)]
    exact BHP.matching_complement_edges J
  obtain ⟨P,len,cover⟩ := BHP.packing_from_decomposition (G:=K \ H) (M + FiveSwitch.headEdges.map (Sym2.map f))
    (by convert v102 using 2; congr!) (BHP.change_decomposition_instances cov)
  obtain ⟨Q,done,lQ⟩ := FiveSwitch.repair f P M (BHP.perfect_matching_edges J hJ) (by
    simpa only [add_assoc] using cover)
  obtain ⟨F,hF,fSize⟩ := BHP.realizes_off_matching J Q done
  refine ⟨J,hJ,F,BHP.change_decomposition_instances hF,?_⟩
  rw [fSize,lQ,len,sizes,show x=5+10*(n/6) by omega]
  simp only [rep,Multiset.replicate_add]
  abel

end TwoHams
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3]
  intro n ev hn inst x b mod wt bulk
  exact v14 hn mod wt bulk
