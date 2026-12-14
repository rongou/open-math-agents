import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H4.R1.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H4.R1.H2,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Ancestor lists with at most one Hamilton cycle. -/

-- The next block (three isomorphism lemmas) is copied unchanged from the reduction file
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/AlspachConjecture.alspach_conjecture.variants.even.R2.lean (via LTS Wiki)

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2

open SimpleGraph AlspachConjecture
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem iso_decomposition [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H)
    {m : Multiset ℕ} {C : Multiset (Cycle G)}
    (hc : IsCycleDecomposition G C) (hl : lengths C = m) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = m := by
  classical
  let move (c : Cycle G) : Cycle H :=
    ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩
  have mem (c : Cycle G) (a b : V) :
      s(f a, f b) ∈ (move c).edges ↔ s(a, b) ∈ c.edges := by
    change s(f a, f b) ∈ (c.walk.map f.toHom).edges ↔ _
    rw [Walk.edges_map]
    change Sym2.map f s(a, b) ∈ List.map (Sym2.map f) c.edges ↔ s(a, b) ∈ c.edges
    exact List.mem_map_of_injective (Sym2.map.injective f.injective)
  refine ⟨C.map move, ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨a, rfl⟩ := f.surjective x
      obtain ⟨b, rfl⟩ := f.surjective y
      intro he
      have hxy : H.Adj (f a) (f b) := H.mem_edgeFinset.mp he
      have hab : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (f.map_rel_iff.mp hxy)
      rw [Multiset.filter_map, Multiset.card_map]
      simpa [Function.comp_def, mem] using hc s(a, b) hab
  · have len (c : Cycle G) : (move c).length = c.length := Walk.length_map _ _
    simpa [lengths, Multiset.map_map, Function.comp_def, len] using hl

open Finset

theorem matching_iso {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 1)
    {k : ℕ} (hk : G.edgeFinset.card = k) :
    ∃ M : SimpleGraph (Fin k × Bool),
      (∀ x y, M.Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2) ∧ Nonempty (M ≃g G) := by
  let number : Fin k ≃ G.edgeFinset := (Finset.equivFinOfCardEq hk).symm
  let endpt (e : G.edgeFinset) : Bool ≃ e.val.toFinset :=
    finTwoEquiv.symm.trans (Finset.equivFinOfCardEq (G.card_toFinset_mem_edgeFinset e)).symm
  let f (p : Fin k × Bool) : V := (endpt (number p.1) p.2).val
  have incident (p : Fin k × Bool) : (number p.1).val ∈ G.incidenceFinset (f p) :=
    (G.mem_incidenceFinset _ _).mpr ⟨G.mem_edgeFinset.mp (number p.1).property,
      Sym2.mem_toFinset.mp (endpt (number p.1) p.2).property⟩
  have unique (x : V) : ∀ e ∈ G.incidenceFinset x, ∀ d ∈ G.incidenceFinset x, e = d := by
    apply card_le_one.mp
    rw [card_incidenceFinset_eq_degree,regular]
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have ie := incident (i,a)
    rw [eq] at ie
    have same : (number i).val = (number j).val := unique _ _ ie _ (incident (j,b))
    have ij := number.injective (Subtype.ext same)
    subst j
    have ab := (endpt (number i)).injective (Subtype.ext eq)
    exact congrArg (Prod.mk i) ab
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨e,he⟩ := card_pos.mp (by rw [card_incidenceFinset_eq_degree,regular]; decide :
      0 < (G.incidenceFinset x).card)
    let E : G.edgeFinset := ⟨e,G.incidenceFinset_subset x he⟩
    obtain ⟨i,hi⟩ := number.surjective E
    have hx : x ∈ (number i).val.toFinset := by
      rw [hi]
      exact Sym2.mem_toFinset.mpr ((G.mem_incidenceFinset _ _).mp he).2
    exact ⟨(i,(endpt (number i)).symm ⟨x,hx⟩),congrArg Subtype.val ((endpt (number i)).apply_symm_apply _)⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨G.comap e,?_,⟨SimpleGraph.Iso.comap e G⟩⟩
  intro p q
  change G.Adj (f p) (f q) ↔ _
  constructor
  · intro h
    have edgep : s(f p,f q) ∈ G.incidenceFinset (f p) :=
      (G.mem_incidenceFinset _ _).mpr (G.mk'_mem_incidenceSet_left_iff.mpr h)
    have edgeq : s(f p,f q) ∈ G.incidenceFinset (f q) :=
      (G.mem_incidenceFinset _ _).mpr (G.mk'_mem_incidenceSet_right_iff.mpr h)
    have index : p.1 = q.1 := number.injective (Subtype.ext
      ((unique _ _ (incident p) _ edgep).trans (unique _ _ edgeq _ (incident q))))
    exact ⟨index,fun same => h.ne (congrArg f (Prod.ext index same))⟩
  · rintro ⟨index,different⟩
    have ne : f p ≠ f q := fun same => different (congrArg Prod.snd (inj same))
    have hi := (G.mem_incidenceFinset _ _).mp (incident p)
    have hj := (G.mem_incidenceFinset _ _).mp (incident q)
    rw [← index] at hj
    exact G.adj_of_mem_incidenceSet ne hi hj


theorem matchings_complements_iso {n : ℕ}
    (I J : (completeGraph (Fin n)).Subgraph) (hi : I.IsPerfectMatching)
    (hj : J.IsPerfectMatching) :
    Nonempty ((completeGraph (Fin n) \ I.spanningCoe) ≃g
      (completeGraph (Fin n) \ J.spanningCoe)) := by
  classical
  have regular (T : (completeGraph (Fin n)).Subgraph) (ht : T.IsPerfectMatching)
      (v : Fin n) : T.spanningCoe.degree v = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr (Subgraph.isPerfectMatching_iff.mp ht v)
  have card (T : (completeGraph (Fin n)).Subgraph) (ht : T.IsPerfectMatching) :
      T.spanningCoe.edgeFinset.card = n / 2 := by
    have h := T.spanningCoe.sum_degrees_eq_twice_card_edges
    simp only [regular T ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    omega
  obtain ⟨A, ha, ⟨fa⟩⟩ := matching_iso I.spanningCoe (regular I hi) (card I hi)
  obtain ⟨B, hb, ⟨fb⟩⟩ := matching_iso J.spanningCoe (regular J hj) (card J hj)
  have hab : A = B := by ext u v; exact (ha u v).trans (hb u v).symm
  subst B
  let f : I.spanningCoe ≃g J.spanningCoe := fa.symm.trans fb
  exact ⟨{ toEquiv := f.toEquiv
           map_rel_iff' := fun {a b} =>
             and_congr f.injective.ne_iff (not_congr f.map_rel_iff) }⟩


end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let realizes := fun (k : ℕ) (m : Multiset ℕ) =>
      (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))), IsCycleDecomposition _ C ∧ lengths C = m) ∧
      (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C = m)
    let holds := fun k : ℕ => ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ k) →
      m.sum = (if Odd k then k.choose 2 else k.choose 2 - k / 2) → realizes k m
    holds (n - 1) → holds (n - 2) → holds (n - 3) →
    ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) →
      a.sum = (if Odd n then n.choose 2 else n.choose 2 - n / 2) → a.count n ≤ 1 →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      (a.count n = 1 ∧ (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ) ∧ 3 ≤ a.count 5 ∧ (n = 24 → 2 ≤ a.count 4))) → n ≤ 20 → realizes n a

def H2 : Prop :=
  ∀ (n : ℕ), 15 ≤ n →
    let realizes := fun (k : ℕ) (m : Multiset ℕ) =>
      (Odd k → ∃ C : Multiset (Cycle (completeGraph (Fin k))), IsCycleDecomposition _ C ∧ lengths C = m) ∧
      (Even k → ∀ I : (completeGraph (Fin k)).Subgraph, I.IsPerfectMatching →
        ∃ C : Multiset (Cycle (completeGraph (Fin k) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C = m)
    let holds := fun k : ℕ => ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ k) →
      m.sum = (if Odd k then k.choose 2 else k.choose 2 - k / 2) → realizes k m
    holds (n - 1) → holds (n - 2) → holds (n - 3) →
    ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) →
      a.sum = (if Odd n then n.choose 2 else n.choose 2 - n / 2) → a.count n ≤ 1 →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      (a.count n = 1 ∧ (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ) ∧ 3 ≤ a.count 5 ∧ (n = 24 → 2 ≤ a.count 4))) → 20 < n → realizes n a

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1.H2]
  intro lo hi n hn h1 h2 h3 a hb ht hc ha hs
  by_cases h : n ≤ 20
  · exact lo n hn h1 h2 h3 a hb ht hc ha hs h
  · exact hi n hn h1 h2 h3 a hb ht hc ha hs (by omega)

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1


namespace OMACombCase1


namespace M2AlspachSmall

open SimpleGraph

def host (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a≠b ∧ (n%2=1 ∨ a.val/2≠b.val/2)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp id Ne.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (host n).Adj :=
  fun a b => inferInstanceAs (Decidable (a≠b ∧ (n%2=1 ∨ a.val/2≠b.val/2)))

def edgeEnds {n : ℕ} (e : Sym2 (Fin n)) : ℕ × ℕ :=
  Sym2.lift ⟨fun a b => (min a.val b.val,max a.val b.val),
    fun a b => Prod.ext (min_comm _ _) (max_comm _ _)⟩ e

def symLE {n : ℕ} (a b : Sym2 (Fin n)) : Prop :=
  (edgeEnds a).1<(edgeEnds b).1 ∨
    ((edgeEnds a).1=(edgeEnds b).1 ∧ (edgeEnds a).2≤(edgeEnds b).2)

instance symLEDecidable (n : ℕ) : DecidableRel (@symLE n) :=
  fun a b => inferInstanceAs (Decidable ((edgeEnds a).1<(edgeEnds b).1 ∨
    ((edgeEnds a).1=(edgeEnds b).1 ∧ (edgeEnds a).2≤(edgeEnds b).2)))

structure CertCycle {V : Type*} (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  isCycle : walk.IsCycle

def CertCycle.edges {V : Type*} {G : SimpleGraph V} (c : CertCycle G) : List (Sym2 V) :=
  c.walk.edges

def CertCycle.length {V : Type*} {G : SimpleGraph V} (c : CertCycle G) : ℕ :=
  c.walk.length

section Parser

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def readWalk (a b : V) (l : List V) : Option (G.Walk a b) :=
  match l with
  | [] => if h : G.Adj a b then some (Walk.cons h Walk.nil) else none
  | x::xs => if h : G.Adj a x then (readWalk x b xs).map (Walk.cons h) else none

def readCycle (l : List V) : Option (CertCycle G) :=
  match l with
  | [] => none
  | a::xs =>
    match readWalk G a a xs with
    | none => none
    | some w =>
      if h : w.edges.Nodup ∧ 0<w.length ∧ w.support.tail.Nodup then
        some ⟨a,w,(Walk.isCycle_def w).mpr
          ⟨(Walk.isTrail_def w).mpr h.1,
            (by intro hn; have hh:=h.2.1; simpa [hn] using hh),h.2.2⟩⟩
      else none

def readFamily (data : List (List V)) : Option (List (CertCycle G)) :=
  data.mapM (readCycle G)

def hit (e : Sym2 V) (c : CertCycle G) : Bool := decide (e∈c.edges)

lemma card_filter (C : List (CertCycle G)) (e : Sym2 V)
    [d : DecidablePred (fun c : CertCycle G => e∈c.edges)] :
    (((C : List (CertCycle G)) : Multiset (CertCycle G)).filter (fun c => e∈c.edges)).card =
      C.countP (hit G e) := by
  have hf : (fun c : CertCycle G => @decide (e∈c.edges) (d c))=hit G e := by
    funext c
    by_cases hm : e∈c.edges <;> simp [hit,hm]
  change (C.filter (fun c : CertCycle G => @decide (e∈c.edges) (d c))).length =
    C.countP (hit G e)
  rw [hf]
  all_goals
    induction C with
    | nil => rfl
    | cons c C ih =>
      cases hh : hit G e c <;> simp [hh,ih]

lemma count_edges (C : List (CertCycle G)) (e : Sym2 V) :
    (C.flatMap CertCycle.edges).count e =
      C.countP (hit G e) := by
  induction C with
  | nil => simp
  | cons c C ih =>
    have hn : c.walk.edges.Nodup := (Walk.isTrail_def _).mp c.isCycle.isCircuit.isTrail
    have hbound : c.walk.edges.count e ≤ 1 :=
      (List.nodup_iff_count_le_one.mp hn) e
    by_cases hm : e∈c.walk.edges
    · have hp : 0<c.walk.edges.count e := List.count_pos_iff.mpr hm
      have hc : c.walk.edges.count e=1 := by omega
      simpa [List.flatMap_cons,List.count_append,CertCycle.edges,hit,hc,hm,Nat.add_comm] using congrArg Nat.succ ih
    · have hc : c.walk.edges.count e=0 := List.count_eq_zero.mpr hm
      simpa [List.flatMap_cons,List.count_append,CertCycle.edges,hit,hc,hm] using ih

end Parser

def mergeFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α → List α
  | 0,as,bs => as++bs
  | fuel+1,[],bs => bs
  | fuel+1,as,[] => as
  | fuel+1,a::as,b::bs =>
    if cmp a b then a::mergeFuel cmp fuel as (b::bs)
    else b::mergeFuel cmp fuel (a::as) bs

lemma mergeFuel_perm {α : Type*} (cmp : α → α → Bool) (fuel : ℕ) (as bs : List α) :
    (mergeFuel cmp fuel as bs).Perm (as++bs) := by
  induction fuel generalizing as bs with
  | zero => exact List.Perm.refl _
  | succ fuel ih =>
    cases as with
    | nil => exact List.Perm.refl _
    | cons a as =>
      cases bs with
      | nil => simpa [mergeFuel] using (List.Perm.refl (a::as))
      | cons b bs =>
        cases hc : cmp a b
        · have hp := ((ih (a::as) bs).cons b).trans List.perm_middle.symm
          simpa [mergeFuel,hc] using hp
        · simpa [mergeFuel,hc] using (ih as (b::bs)).cons a

def sortFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α
  | 0,l => l
  | fuel+1,[] => []
  | fuel+1,[a] => [a]
  | fuel+1,a::b::bs =>
    let l := a::b::bs
    let m := l.length/2
    mergeFuel cmp l.length (sortFuel cmp fuel (l.take m)) (sortFuel cmp fuel (l.drop m))

lemma sortFuel_perm {α : Type*} (cmp : α → α → Bool) (fuel : ℕ) (l : List α) :
    (sortFuel cmp fuel l).Perm l := by
  induction fuel generalizing l with
  | zero => exact List.Perm.refl _
  | succ fuel ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a as =>
      cases as with
      | nil => exact List.Perm.refl _
      | cons b bs =>
        let l := a::b::bs
        let m := l.length/2
        change (mergeFuel cmp l.length
          (sortFuel cmp fuel (l.take m)) (sortFuel cmp fuel (l.drop m))).Perm l
        have ht : (l.take m++l.drop m).Perm l := by
          simpa only [List.take_append_drop] using (List.Perm.refl l)
        exact (mergeFuel_perm cmp l.length _ _).trans
          (((ih (l.take m)).append (ih (l.drop m))).trans ht)

def checkedSort {α : Type*} (l : List α) (cmp : α → α → Bool) : List α :=
  sortFuel cmp 32 l

lemma checkedSort_perm {α : Type*} (l : List α) (cmp : α → α → Bool) :
    (checkedSort l cmp).Perm l := sortFuel_perm cmp 32 l

def EdgePair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1<p.2 ∧ (n%2=1 ∨ p.1.val/2≠p.2.val/2)}

def edgePairEmbedding (n : ℕ) : EdgePair n ↪ Sym2 (Fin n) where
  toFun p := s(p.val.1,p.val.2)
  inj' := by
    intro x y h
    change s(x.val.1,x.val.2)=s(y.val.1,y.val.2) at h
    have hp := congrArg edgeEnds h
    change (min x.val.1.val x.val.2.val,max x.val.1.val x.val.2.val)=
      (min y.val.1.val y.val.2.val,max y.val.1.val y.val.2.val) at hp
    have hx : x.val.1.val≤x.val.2.val := x.property.1.le
    have hy : y.val.1.val≤y.val.2.val := y.property.1.le
    simp only [min_eq_left hx,max_eq_right hx,min_eq_left hy,max_eq_right hy,Prod.mk.injEq] at hp
    apply Subtype.ext
    exact Prod.ext (Fin.ext hp.1) (Fin.ext hp.2)

def edgePairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter
    (fun p => decide (p.1<p.2 ∧ (n%2=1 ∨ p.1.val/2≠p.2.val/2)))

def rawEdges (n : ℕ) : List (Sym2 (Fin n)) :=
  (edgePairs n).map (fun p => s(p.1,p.2))

lemma rawEdges_nodup (n : ℕ) : (rawEdges n).Nodup := by
  unfold rawEdges
  apply List.Nodup.map_on
  · intro p hp q hq he
    have hpa : p.1<p.2 ∧ (n%2=1 ∨ p.1.val/2≠p.2.val/2) :=
      of_decide_eq_true (List.mem_filter.mp hp).2
    have hqa : q.1<q.2 ∧ (n%2=1 ∨ q.1.val/2≠q.2.val/2) :=
      of_decide_eq_true (List.mem_filter.mp hq).2
    have hh : (⟨p,hpa⟩ : EdgePair n)=(⟨q,hqa⟩ : EdgePair n) :=
      (edgePairEmbedding n).injective he
    exact congrArg (fun z : EdgePair n => z.val) hh
  · unfold edgePairs
    exact ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

lemma mem_rawEdges {n : ℕ} {e : Sym2 (Fin n)} :
    e∈rawEdges n ↔ e∈(host n).edgeFinset := by
  unfold rawEdges
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    unfold edgePairs at hp
    have hpa : p.1<p.2 ∧ (n%2=1 ∨ p.1.val/2≠p.2.val/2) :=
      of_decide_eq_true (List.mem_filter.mp hp).2
    exact (host n).mem_edgeFinset.mpr ⟨ne_of_lt hpa.1,hpa.2⟩
  · intro he
    induction e using Sym2.ind with
    | h a b =>
      have hab := (host n).mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne hab.1 with hl|hr
      · apply List.mem_map.mpr
        refine ⟨(a,b),?_,rfl⟩
        unfold edgePairs
        apply List.mem_filter.mpr
        exact ⟨List.mem_product.mpr ⟨List.mem_finRange a,List.mem_finRange b⟩,
          by simp [hl,hab.2]⟩
      · apply List.mem_map.mpr
        refine ⟨(b,a),?_,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
        unfold edgePairs
        apply List.mem_filter.mpr
        have hs : n%2=1 ∨ b.val/2≠a.val/2 := hab.2.imp id Ne.symm
        exact ⟨List.mem_product.mpr ⟨List.mem_finRange b,List.mem_finRange a⟩,
          by simp [hr,hs]⟩

def sortedEdges {n : ℕ} (C : List (CertCycle (host n))) : List (Sym2 (Fin n)) :=
  checkedSort (C.flatMap CertCycle.edges) (fun a b => decide (symLE a b))

def edgeCheck {n : ℕ} (C : List (CertCycle (host n))) : Prop :=
  sortedEdges C = checkedSort (rawEdges n) (fun a b => decide (symLE a b))

instance {n : ℕ} (C : List (CertCycle (host n))) : Decidable (edgeCheck C) :=
  inferInstanceAs (Decidable (sortedEdges C = checkedSort (rawEdges n) (fun a b => decide (symLE a b))))

lemma edgeCheck_sound {n : ℕ} (C : List (CertCycle (host n))) (h : edgeCheck C) :
    ∀ e∈(host n).edgeFinset, C.countP (hit (host n) e)=1 := by
  have hms : ((C.flatMap CertCycle.edges : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) =
      ((rawEdges n : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) := by
    have h0 : ((C.flatMap CertCycle.edges : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) =
        ((sortedEdges C : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) :=
      Quot.sound (checkedSort_perm _ _).symm
    have h1 : ((sortedEdges C : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) =
        ((checkedSort (rawEdges n) (fun a b => decide (symLE a b)) : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) :=
      congrArg (fun l : List (Sym2 (Fin n)) => (l:Multiset (Sym2 (Fin n)))) h
    have h2 : ((checkedSort (rawEdges n) (fun a b => decide (symLE a b)) : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) =
        ((rawEdges n : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) :=
      Quot.sound (checkedSort_perm _ _)
    exact h0.trans (h1.trans h2)
  intro e he
  rw [←count_edges (host n) C e]
  have hh := congrArg (Multiset.count e) hms
  have hcounts : (C.flatMap CertCycle.edges).count e=(rawEdges n).count e := by
    simpa using hh
  have hl : (rawEdges n).count e≤1 := List.nodup_iff_count_le_one.mp (rawEdges_nodup n) e
  have hp : 0<(rawEdges n).count e := List.count_pos_iff.mpr (mem_rawEdges.mpr he)
  omega

def unpackCycleAux : ℕ → ℕ → List ℕ
  | 0,_ => []
  | fuel+1,code => if code<32 then [] else code%32::unpackCycleAux fuel (code/32)

def unpackCycle (code : ℕ) : List ℕ := unpackCycleAux 32 code

structure Entry where
  n : ℕ
  t3 : ℕ
  t4 : ℕ
  t5 : ℕ
  k : ℕ
  data : List (List ℕ)

def Entry.wanted (e : Entry) : List ℕ :=
  [e.n]++List.replicate e.t3 3++List.replicate e.t4 4++
    List.replicate e.t5 5++(if e.k=0 then [] else [e.k])

def Entry.typed (e : Entry) (hn : 0<e.n) : List (List (Fin e.n)) :=
  e.data.map (List.map (fun v => ⟨v%e.n,Nat.mod_lt v hn⟩))

def checkEntry (e : Entry) : Bool :=
  if hn : 0<e.n then
    match readFamily (host e.n) (e.typed hn) with
    | none => false
    | some C => decide (edgeCheck C ∧
        checkedSort (C.map CertCycle.length) (fun a b : ℕ => decide (a≤b)) =
          checkedSort e.wanted (fun a b : ℕ => decide (a≤b)))
  else false

lemma checkEntry_sound (e : Entry) (h : checkEntry e=true) :
    ∃ C : List (CertCycle (host e.n)), edgeCheck C ∧
      ((C.map CertCycle.length : List ℕ) : Multiset ℕ) =
        ((e.wanted : List ℕ) : Multiset ℕ) := by
  unfold checkEntry at h
  split_ifs at h with hn
  · cases hd : readFamily (host e.n) (e.typed hn) with
    | none => simp [hd] at h
    | some C =>
      have hh : edgeCheck C ∧
          checkedSort (C.map CertCycle.length) (fun a b : ℕ => decide (a≤b)) =
            checkedSort e.wanted (fun a b : ℕ => decide (a≤b)) :=
        of_decide_eq_true (by simpa only [hd] using h)
      have hp := (checkedSort_perm (C.map CertCycle.length) (fun a b : ℕ => decide (a≤b))).symm
      rw [hh.2] at hp
      have hperm := hp.trans (checkedSort_perm e.wanted (fun a b : ℕ => decide (a≤b)))
      exact ⟨C,hh.1,Quot.sound hperm⟩

end M2AlspachSmall

namespace M2AlspachSmall

def profile (n a b c k : ℕ) : Multiset ℕ :=
  {n}+Multiset.replicate a 3+Multiset.replicate b 4+
    Multiset.replicate c 5+(if k=0 then 0 else {k})

lemma natList_coe_append (a b : List ℕ) :
    ((a++b : List ℕ) : Multiset ℕ)=(a:Multiset ℕ)+(b:Multiset ℕ) := rfl

lemma natList_coe_cons (n : ℕ) (a : List ℕ) :
    ((n::a : List ℕ) : Multiset ℕ)=n::ₘ(a:Multiset ℕ) := rfl

lemma natList_coe_nil : (([] : List ℕ) : Multiset ℕ)=0 := rfl

lemma wanted_profile (e : Entry) :
    ((e.wanted : List ℕ) : Multiset ℕ)=profile e.n e.t3 e.t4 e.t5 e.k := by
  by_cases hk : e.k=0 <;>
    simp [Entry.wanted,profile,hk,natList_coe_append,natList_coe_cons,
      natList_coe_nil,Multiset.coe_replicate,add_assoc]

lemma profile_sum (n a b c k : ℕ) :
    (profile n a b c k).sum=n+3*a+4*b+5*c+k := by
  by_cases hk : k=0 <;> simp [profile,hk,Multiset.sum_replicate,smul_eq_mul] <;> omega

lemma normalize {n : ℕ} (a : Multiset ℕ) (hn : 15≤n)
    (ha : ∀ x∈a,3≤x ∧ x≤n) (hcount : a.count n=1) :
    a=Multiset.replicate (a.count 3) 3+Multiset.replicate (a.count 4) 4+
      Multiset.replicate (a.count 5) 5+a.filter (fun x => 6≤x ∧ x<n)+{n} := by
  apply Multiset.ext.mpr
  intro x
  have hn3 : n≠3 := by omega
  have hn4 : n≠4 := by omega
  have hn5 : n≠5 := by omega
  by_cases h3 : x=3
  · subst x
    simp [Multiset.count_filter,Multiset.count_replicate,hn3,Ne.symm hn3]
  by_cases h4 : x=4
  · subst x
    simp [Multiset.count_filter,Multiset.count_replicate,hn4,Ne.symm hn4]
  by_cases h5 : x=5
  · subst x
    simp [Multiset.count_filter,Multiset.count_replicate,hn5,Ne.symm hn5]
  by_cases hxn : x=n
  · subst x
    simp [Multiset.count_filter,Multiset.count_replicate,hcount,hn3,hn4,hn5,Ne.symm hn3,Ne.symm hn4,Ne.symm hn5]
  by_cases hh : 6≤x ∧ x<n
  · simp [Multiset.count_filter,Multiset.count_replicate,hh,h3,h4,h5,hxn,
      Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm hxn]
  · have hx : x∉a := by intro hx; have := ha x hx; omega
    have hc : a.count x=0 := Multiset.count_eq_zero.mpr hx
    simp [Multiset.count_filter,Multiset.count_replicate,hh,hc,h3,h4,h5,hxn,
      Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm hxn]

lemma shape {n : ℕ} (a : Multiset ℕ) (hn : 15≤n)
    (ha : ∀ x∈a,3≤x ∧ x≤n) (hcount : a.count n=1)
    (hheavy : (a.filter (fun x => 6≤x ∧ x<n)).card≤1)
    (hnear : ∀ x, n≤x+4 → x<n → a.count x=0) :
    ∃ k : ℕ, (k=0 ∨ (6≤k ∧ k+5≤n)) ∧
      a=profile n (a.count 3) (a.count 4) (a.count 5) k := by
  let heavy := a.filter (fun x => 6≤x ∧ x<n)
  have hnormal := normalize a hn ha hcount
  change a=Multiset.replicate (a.count 3) 3+Multiset.replicate (a.count 4) 4+
    Multiset.replicate (a.count 5) 5+heavy+{n} at hnormal
  by_cases hz : heavy.card=0
  · have he : heavy=0 := Multiset.card_eq_zero.mp hz
    refine ⟨0,Or.inl rfl,?_⟩
    calc a=_ := hnormal
         _=profile n (a.count 3) (a.count 4) (a.count 5) 0 := by
           simp only [profile,he,if_pos rfl,add_zero]
           ac_rfl
  · have hc : heavy.card=1 := by change heavy.card≤1 at hheavy; omega
    obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp hc
    have hm : k∈a ∧ (6≤k ∧ k<n) :=
      Multiset.mem_filter.mp (show k∈heavy by rw [hk]; simp)
    have hp : 0<a.count k := Multiset.count_pos.mpr hm.1
    have hu : k+5≤n := by
      by_contra! hu
      have hzero := hnear k (by omega) hm.2.2
      omega
    have hknz : k≠0 := by omega
    refine ⟨k,Or.inr ⟨hm.2.1,hu⟩,?_⟩
    calc a=_ := hnormal
         _=profile n (a.count 3) (a.count 4) (a.count 5) k := by
           simp only [profile,hk,if_neg hknz]
           ac_rfl

def orders : List ℕ := [15,16,17,18,19,20]

def budget (n : ℕ) : ℕ := if n%2=1 then n.choose 2 else n.choose 2-n/2

def ValidKey (n a b c k : ℕ) : Prop :=
  n∈orders ∧ 3*a+10≤n ∧ 2*b+6≤n ∧ 3≤c ∧
    (n=24 → 2≤b) ∧ (k=0 ∨ (6≤k ∧ k+5≤n)) ∧
    n+3*a+4*b+5*c+k=budget n

instance (n a b c k : ℕ) : Decidable (ValidKey n a b c k) :=
  inferInstanceAs (Decidable (n∈orders ∧ 3*a+10≤n ∧ 2*b+6≤n ∧ 3≤c ∧
    (n=24 → 2≤b) ∧ (k=0 ∨ (6≤k ∧ k+5≤n)) ∧ n+3*a+4*b+5*c+k=budget n))

def countFive (n a b k : ℕ) : ℕ := (budget n-n-3*a-4*b-k)/5

lemma validKey_bounds {n a b c k : ℕ} (h : ValidKey n a b c k) :
    n<27 ∧ a<6 ∧ b<11 ∧ k<22 ∧ c=countFive n a b k := by
  rcases h with ⟨hn,ha,hb,hc,h24,hk,hsum⟩
  have hnb : n≤26 := by
    simp [orders] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hsub : budget n-n-3*a-4*b-k=5*c := by omega
  refine ⟨by omega,by omega,by omega,by rcases hk with hk|hk <;> omega,?_⟩
  simp [countFive,hsub]

end M2AlspachSmall

namespace M2AlspachSmall

open SimpleGraph

def matching (n : ℕ) : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj a b := a≠b ∧ a.val/2=b.val/2
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩

lemma host_odd {n : ℕ} (hn : Odd n) : host n=completeGraph (Fin n) := by
  ext a b
  simp [host,Nat.odd_iff.mp hn]

lemma host_even {n : ℕ} (hn : Even n) :
    host n=completeGraph (Fin n) \ (matching n).spanningCoe := by
  have hn0 : n%2=0 := Nat.even_iff.mp hn
  ext a b
  change (a≠b ∧ (n%2=1 ∨ a.val/2≠b.val/2)) ↔
    (a≠b ∧ ¬(a≠b ∧ a.val/2=b.val/2))
  constructor
  · intro h
    exact ⟨h.1,fun hh => (h.2.resolve_left (by omega)) hh.2⟩
  · intro h
    exact ⟨h.1,Or.inr (fun hh => h.2 ⟨h.1,hh⟩)⟩

lemma matching_perfect {n : ℕ} (hn : Even n) : (matching n).IsPerfectMatching := by
  have hn0 : n%2=0 := Nat.even_iff.mp hn
  apply Subgraph.isPerfectMatching_iff.mpr
  intro v
  let w : Fin n := ⟨if v.val%2=0 then v.val+1 else v.val-1,by
    split_ifs <;> omega⟩
  refine ⟨w,?_,?_⟩
  · change v≠w ∧ v.val/2=w.val/2
    constructor
    · intro h
      have hv := congrArg Fin.val h
      dsimp [w] at hv
      split_ifs at hv <;> omega
    · change v.val/2=(if v.val%2=0 then v.val+1 else v.val-1)/2
      split_ifs <;> omega
  · intro y hy
    change v≠y ∧ v.val/2=y.val/2 at hy
    have hne : v.val≠y.val := fun h => hy.1 (Fin.ext h)
    apply Fin.ext
    change y.val=(if v.val%2=0 then v.val+1 else v.val-1)
    split_ifs <;> omega

end M2AlspachSmall
namespace M2AlspachSmall

def SameKey (e : Entry) (n a b c k : ℕ) : Prop :=
  e.n=n ∧ e.t3=a ∧ e.t4=b ∧ e.t5=c ∧ e.k=k

def Entry.key (e : Entry) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (e.n,e.t3,e.t4,e.t5,e.k)

def admissibleKeys : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  orders.flatMap (fun n =>
    (List.range 6).flatMap (fun a =>
      (List.range 11).flatMap (fun b =>
        (List.range 22).filterMap (fun k =>
          let c := countFive n a b k
          if ValidKey n a b c k then some (n,a,b,c,k) else none))))

def coverCheck (catalog : List Entry) : Bool :=
  decide (catalog.map Entry.key=admissibleKeys)

lemma validKey_mem {n a b c k : ℕ} (hvalid : ValidKey n a b c k) :
    (n,a,b,c,k)∈admissibleKeys := by
  obtain ⟨hn,ha,hb,hk,hc⟩ := validKey_bounds hvalid
  unfold admissibleKeys
  apply List.mem_flatMap.mpr
  refine ⟨n,hvalid.1,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr ha,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr hb,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨k,List.mem_range.mpr hk,?_⟩
  simp only [←hc,if_pos hvalid]

lemma lookup {catalog : List Entry} (hcover : coverCheck catalog=true)
    {n a b c k : ℕ} (hvalid : ValidKey n a b c k) :
    ∃ e∈catalog, SameKey e n a b c k := by
  unfold coverCheck at hcover
  have heq : catalog.map Entry.key=admissibleKeys := of_decide_eq_true hcover
  have hm := validKey_mem hvalid
  rw [←heq] at hm
  obtain ⟨e,hem,hkey⟩ := List.mem_map.mp hm
  refine ⟨e,hem,?_⟩
  simpa only [SameKey,Entry.key,Prod.mk.injEq] using hkey

lemma catalog_sound {catalog : List Entry}
    (hverified : catalog.all checkEntry=true) (hcover : coverCheck catalog=true)
    {n a b c k : ℕ} (hvalid : ValidKey n a b c k) :
    ∃ C : List (CertCycle (host n)), edgeCheck C ∧
      ((C.map CertCycle.length : List ℕ) : Multiset ℕ)=profile n a b c k := by
  obtain ⟨e,hem,hkey⟩ := lookup hcover hvalid
  have heCheck : checkEntry e=true := List.all_eq_true.mp hverified e hem
  obtain ⟨C,hEdge,hLen⟩ := checkEntry_sound e heCheck
  rcases e with ⟨en,ea,eb,ec,ek,data⟩
  dsimp [SameKey] at hkey
  rcases hkey with ⟨hen,hea,heb,hec,hek⟩
  subst en
  subst ea
  subst eb
  subst ec
  subst ek
  exact ⟨C,hEdge,hLen.trans (wanted_profile _)⟩

end M2AlspachSmall

namespace M2AlspachSmall

open SimpleGraph
open scoped Classical

def Decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Multiset (SimpleGraph.Cycle G)) : Prop :=
  ∀ e∈G.edgeFinset, (C.filter (fun c => e∈c.edges)).card=1

def lengths {V : Type*} {G : SimpleGraph V}
    (C : Multiset (SimpleGraph.Cycle G)) : Multiset ℕ :=
  C.map SimpleGraph.Cycle.length

def unwrap {V : Type*} {G : SimpleGraph V} (c : CertCycle G) : SimpleGraph.Cycle G :=
  ⟨c.base,c.walk,c.isCycle⟩

lemma family_decomposition {n : ℕ} (C : List (CertCycle (host n))) (h : edgeCheck C) :
    Decomp (host n) (((C : List (CertCycle (host n))) : Multiset (CertCycle (host n))).map unwrap) := by
  intro e he
  rw [Multiset.filter_map,Multiset.card_map]
  change ((((C : List (CertCycle (host n))) : Multiset (CertCycle (host n))).filter
    (fun c => e∈c.edges))).card=1
  rw [card_filter]
  exact edgeCheck_sound C h e he

lemma family_lengths {n : ℕ} (C : List (CertCycle (host n))) :
    lengths (((C : List (CertCycle (host n))) : Multiset (CertCycle (host n))).map unwrap) =
      ((C.map CertCycle.length : List ℕ) : Multiset ℕ) := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    change c.walk.length::ₘ lengths ((C:Multiset (CertCycle (host n))).map unwrap) =
      c.walk.length::ₘ((C.map CertCycle.length:List ℕ):Multiset ℕ)
    exact congrArg (fun m : Multiset ℕ => c.walk.length::ₘm) ih

def GraphTransport : Prop :=
  ∀ {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj],
    (G ≃g H) → ∀ C : Multiset (SimpleGraph.Cycle G), Decomp G C →
      ∃ D : Multiset (SimpleGraph.Cycle H), Decomp H D ∧ lengths D=lengths C

def MatchingIso : Prop :=
  ∀ {n : ℕ}, Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    Nonempty ((host n) ≃g (completeGraph (Fin n) \ I.spanningCoe))

def isoEq {V : Type*} {G H : SimpleGraph V} (h : G=H) : G ≃g H := by
  subst H
  exact SimpleGraph.Iso.refl

def Realizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  (Odd n → ∃ C : Multiset (SimpleGraph.Cycle (completeGraph (Fin n))),
    Decomp (completeGraph (Fin n)) C ∧ lengths C=a) ∧
  (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    ∃ C : Multiset (SimpleGraph.Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      Decomp (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C=a)

lemma realizes_profile {catalog : List Entry}
    (hverified : catalog.all checkEntry=true) (hcover : coverCheck catalog=true)
    (htransport : GraphTransport) (hmatching : MatchingIso)
    {n a b c k : ℕ} (hvalid : ValidKey n a b c k) :
    Realizes n (profile n a b c k) := by
  obtain ⟨C,hEdge,hLen⟩ := catalog_sound hverified hcover hvalid
  let D := (((C : List (CertCycle (host n))) : Multiset (CertCycle (host n))).map unwrap)
  have hd : Decomp (host n) D := family_decomposition C hEdge
  have hl : lengths D=profile n a b c k := (family_lengths C).trans hLen
  constructor
  · intro ho
    obtain ⟨E,hE,hEL⟩ := htransport (isoEq (host_odd ho)) D hd
    exact ⟨E,hE,hEL.trans hl⟩
  · intro he I hi
    obtain ⟨f⟩ := hmatching he I hi
    obtain ⟨E,hE,hEL⟩ := htransport f D hd
    exact ⟨E,hE,hEL.trans hl⟩

lemma exceptional_realizes {catalog : List Entry}
    (hverified : catalog.all checkEntry=true) (hcover : coverCheck catalog=true)
    (htransport : GraphTransport) (hmatching : MatchingIso)
    {n : ℕ} (a : Multiset ℕ) (hn : 15≤n)
    (ha : ∀ x∈a,3≤x ∧ x≤n) (hsum : a.sum=budget n) (hcount : a.count n=1)
    (hheavy : (a.filter (fun x => 6≤x ∧ x<n)).card≤1)
    (hb3 : 3*a.count 3+10≤n) (hb4 : 2*a.count 4+6≤n)
    (hnear : ∀ x, n≤x+4 → x<n → a.count x=0)
    (hnlist : n∈orders) (h5 : 3≤a.count 5) (h24 : n=24 → 2≤a.count 4) :
    Realizes n a := by
  obtain ⟨k,hk,hshape⟩ := shape a hn ha hcount hheavy hnear
  have hs : n+3*a.count 3+4*a.count 4+5*a.count 5+k=budget n := by
    rw [←profile_sum,←hshape]
    exact hsum
  have hvalid : ValidKey n (a.count 3) (a.count 4) (a.count 5) k :=
    ⟨hnlist,hb3,hb4,h5,h24,hk,hs⟩
  have hh := realizes_profile hverified hcover htransport hmatching hvalid
  rw [←hshape] at hh
  exact hh

end M2AlspachSmall
namespace M2AlspachSmall
def catalog0 : List Entry := [
⟨15,0,0,18,0,([54801072858441502001184,43226176,42283104,39888000,41223328,45387072,47298944,47259745,46209153,42142945,48468321,45260930,44249314,48411938,45363363,46437700,48442788,47528230,47462759].map unpackCycle)⟩
]
def catalog1 : List Entry := [
⟨15,0,0,16,10,([54801072858441502001184,1521863086181378,44139776,44305697,48510277,44183810,47358145,46344417,45330593,46599330,46437600,47295648,43224256,45397120,47429926,41040066,48599330,47552642].map unpackCycle)⟩
]
def catalog2 : List Entry := [
⟨15,0,1,16,6,([54801072858441502001184,1478959428,1221677,44218658,48367777,46479717,46603427,43393184,46348385,46368064,45328577,42015873,44473635,41006144,45354178,39988320,45298816,47487232,43365636].map unpackCycle)⟩
]
def catalog3 : List Entry := [
⟨15,0,2,15,7,([54801072858441502001184,46614482182,1376430,1280137,43366627,48373091,45260100,45363424,48531809,38156352,47462596,43028736,42116290,42272929,46445664,47263936,47362369,46246081,40282275].map unpackCycle)⟩
]
def catalog4 : List Entry := [
⟨15,0,3,14,8,([54801072858441502001184,1377790497058,1245516,1288238,1120708,48503106,48566467,47522150,45556929,46601539,42085473,46275938,45384832,46435553,38843488,47460578,47420480,46310624,43422976].map unpackCycle)⟩
]
def catalog5 : List Entry := [
⟨15,0,4,13,9,([54801072858441502001184,42884447545417,1479915,1095948,1222786,1158156,46377218,44437731,44473408,41365665,47266113,45396162,47298720,43425955,38180961,45262017,43134209,42154112,43461824].map unpackCycle)⟩
]
def catalog6 : List Entry := [
⟨15,1,0,16,7,([54801072858441502001184,36954976490,42113,43424896,41201794,47328480,41357507,42084448,44080288,40185920,47528321,47458467,43168962,45199522,48443650,43455747,45365345,40152225,48601345].map unpackCycle)⟩
]
def catalog7 : List Entry := [
⟨15,1,1,15,8,([54801072858441502001184,1249842870594,1156456,46251,46607589,46369121,45234403,45299776,46250146,43458754,47395074,43395300,47424675,39954593,39060576,43034816,47487105,44315776,47517952].map unpackCycle)⟩
]
def catalog8 : List Entry := [
⟨15,1,2,14,9,([54801072858441502001184,39931629373453,1148104,1514636,33059,40999040,45229248,46207232,46348417,44248224,41268418,45199585,47493447,48603525,44508323,48507299,47450401,44119201,48305409].map unpackCycle)⟩
]
def catalog9 : List Entry := [
⟨15,1,3,15,0,([54801072858441502001184,1415305,1288581,1510440,46082,44305569,47453507,44477602,44250272,48566689,48477477,45553924,42023040,45363329,46207201,43462849,40966240,46376128,45321504,45199650].map unpackCycle)⟩
]
def catalog10 : List Entry := [
⟨15,1,3,13,10,([54801072858441502001184,1419483779894598,1093892,1124523,1127648,33998,47458529,44469505,45520993,43136161,44507296,42013792,46469312,43190400,48601474,43167970,45232419,46600419,48540901].map unpackCycle)⟩
]
def catalog11 : List Entry := [
⟨15,1,4,13,6,([54801072858441502001184,1114745864,1192137,1128618,1258787,1291596,34955,44281028,41363650,41040064,45556965,43360449,48346465,46604611,47318336,39231616,47263905,46437473,36967488,46401824].map unpackCycle)⟩
]
def catalog12 : List Entry := [
⟨16,0,0,18,6,([1791373951229701579280448,1147535784,47292802,46251073,43400418,48476514,44183714,49647841,45366599,45194497,42120416,45555840,45301029,47332513,43432065,48571523,39888992,43455683,43198624,48444736].map unpackCycle)⟩
]
def catalog13 : List Entry := [
⟨16,0,0,17,11,([1791373951229701579280448,44204904504364490,49683587,42089699,46246016,47649123,43136195,44543200,48477440,42436833,47496384,45353248,48502178,47520097,45556933,46500033,46348450,39102529,44216609].map unpackCycle)⟩
]
def catalog14 : List Entry := [
⟨16,0,1,17,7,([1791373951229701579280448,40167120271,1517673,49620129,44475589,44121377,43133122,43387040,48307520,45260865,46315713,40940736,46400640,45488224,47652096,45300964,46281955,47462755,49651843,48381187].map unpackCycle)⟩
]
def catalog15 : List Entry := [
⟨16,0,2,16,8,([1791373951229701579280448,1177205128428,1153194,1062028,49681764,49656101,45297923,45133920,49388898,40345761,49617185,43104450,40275072,43137184,44348578,37991489,48307520,42383584,44179681,47528193].map unpackCycle)⟩
]
def catalog16 : List Entry := [
⟨16,0,3,15,9,([1791373951229701579280448,44090064384367,1447337,1292644,1115560,45363426,46208353,46636387,45297792,48504226,49357985,40935584,43028736,44537025,48408803,47332544,48544864,44251267,47655203,44472612].map unpackCycle)⟩
]
def catalog17 : List Entry := [
⟨16,0,4,16,0,([1791373951229701579280448,1416677,1062179,1378758,1322049,45287584,49646850,46512354,45235393,47387938,43495616,49620163,49557793,42411136,48668896,48567556,48410851,46271808,46249121,47425665,44470497].map unpackCycle)⟩
]
def catalog18 : List Entry := [
⟨16,0,4,14,10,([1791373951229701579280448,1415424863832556,1212838,1414191,1520744,1088898,47352065,47453474,49526085,47496452,46315809,43396352,41002178,45332802,45551840,48443488,46284096,44154049,39955584,45295745].map unpackCycle)⟩
]
def catalog19 : List Entry := [
⟨16,0,5,14,6,([1791373951229701579280448,1585521706,1512653,1441892,1547659,1311077,1282465,46633313,49459457,40346785,38864000,44217604,48443684,46244194,48504163,49394914,41364675,43100384,47523008,48306496,47495490].map unpackCycle)⟩
]
def catalog20 : List Entry := [
⟨16,0,5,13,11,([1791373951229701579280448,38747893853625670,1159470,1224843,1479873,1390818,1312096,44337313,43169857,46638209,43202691,46414178,48670880,49614082,46371136,49455524,49656003,41167968,47426752,47398115].map unpackCycle)⟩
]
def catalog21 : List Entry := [
⟨16,1,0,17,8,([1791373951229701579280448,1311378769120,48492,46309732,45134080,49552741,42413250,46370146,47451520,40248481,38864000,48411874,48468256,49523140,44349536,40318083,49362241,47398177,44152098,49617187].map unpackCycle)⟩
]
def catalog22 : List Entry := [
⟨16,1,1,16,9,([1791373951229701579280448,47329808823398,1054084,47405,47523009,44250241,44217572,47462720,39921760,48436516,46349443,45552900,48305504,43104480,46501120,41008289,43490561,46640386,46378049,49557794].map unpackCycle)⟩
]
def catalog23 : List Entry := [
⟨16,1,2,17,0,([1791373951229701579280448,1345984,1182924,41381,43463877,48440740,47522944,47418657,39924832,49590630,46176576,42053792,45201632,49461571,42413217,38081601,45235521,44273922,45366498,49361121,45592839].map unpackCycle)⟩
]
def catalog24 : List Entry := [
⟨16,1,2,15,10,([1791373951229701579280448,1478993664818466,1160647,1223752,36294,42404033,46406721,41289889,49389986,49422689,47387937,49491333,44544294,45587587,46246112,48602533,39134304,43427968,45234496,48533920].map unpackCycle)⟩
]
def catalog25 : List Entry := [
⟨16,1,3,15,6,([1791373951229701579280448,1425087619,1480865,1453193,1416640,41381,41330816,47325411,41303169,44285024,47649152,43419808,42339520,48413955,45263139,46349605,49645953,43199746,42412225,43456577,45549889].map unpackCycle)⟩
]
def catalog26 : List Entry := [
⟨16,1,3,14,11,([1791373951229701579280448,45470794575577315,1094884,1115339,1224813,35306,45592801,49523873,46210369,48472419,45235296,43203841,44183843,46337152,47528196,48441636,43157696,47483136,48668832,48404898].map unpackCycle)⟩
]
def catalog27 : List Entry := [
⟨16,1,4,14,7,([1791373951229701579280448,34744873219,1292449,1520962,1544294,1087848,46304,49515873,45497607,49396066,45268292,47296738,44273955,47452545,38215745,42120320,44250401,48531840,43157696,44505248,46343493].map unpackCycle)⟩
]
def catalog28 : List Entry := [
⟨16,1,5,13,8,([1791373951229701579280448,1315342231621,1195047,1513824,1479049,1127745,1447368,40291,39070849,45551873,46513410,48534882,47455617,43485377,43133154,44338304,47429957,47647936,49617315,39301216,46349536].map unpackCycle)⟩
]
def catalog29 : List Entry := [
⟨16,2,0,18,0,([1791373951229701579280448,43017,36331,44252451,49625378,44213442,47517985,44285089,46445765,49679553,49550756,48409792,46348384,47646880,47462531,47418626,41364608,45486336,46410977,37990465,45161729].map unpackCycle)⟩
]
def catalog30 : List Entry := [
⟨16,2,0,16,10,([1791373951229701579280448,1518785371578594,46532,48166,45584611,45333764,49687813,43485441,45555808,45294721,47460483,48343168,41290944,47416704,44284064,47266113,39196737,46445730,44242210,48540070].map unpackCycle)⟩
]
def catalog31 : List Entry := [
⟨16,2,1,16,6,([1791373951229701579280448,1286781001,1326468,43431,36192,48508132,49527140,49656034,45162721,42339552,48341152,44512513,40313987,49615267,44219683,40338560,44242208,43321537,47352192,46347329,47493281].map unpackCycle)⟩
]
def catalog32 : List Entry := [
⟨16,2,1,15,11,([1791373951229701579280448,47393673845310852,1228046,46215,44225,47649120,48563328,48440451,43071713,42089537,49591457,47393059,49624323,43400389,46513379,45363395,42174656,44114080,46312672,46377122].map unpackCycle)⟩
]
def catalog33 : List Entry := [
⟨16,2,2,15,7,([1791373951229701579280448,41107700992,1378724,1290401,37230,38342,40211521,49482081,42315971,44250369,45326496,46211201,49684930,47417633,49456516,47496517,46251232,44506240,48670947,48533600,47294752].map unpackCycle)⟩
]
def catalog34 : List Entry := [
⟨16,2,3,14,8,([1791373951229701579280448,1351846668705,1182991,1259810,1323493,32972,35239,47462624,48664832,48372994,38123616,42315905,44282144,49515906,46303585,43132993,44543169,49392801,47392069,47486147,44252451].map unpackCycle)⟩
]
def catalog35 : List Entry := [
⟨16,2,4,13,9,([1791373951229701579280448,48566452292617,1288328,1193995,1477059,1483818,44239,34184,40273024,41034945,45488289,47651136,46281984,41303171,41269408,45266146,49620423,45365571,49583426,43098274,46251266].map unpackCycle)⟩
]
def catalog36 : List Entry := [
⟨16,2,5,14,0,([1791373951229701579280448,1290496,1246510,1476931,1228171,1189347,36874,38310,43391072,46245056,47522976,46282018,47650177,48568672,40347810,44277921,48510179,45551875,37992513,45235425,49645825,49556706].map unpackCycle)⟩
]
def catalog37 : List Entry := [
⟨16,2,5,12,10,([1791373951229701579280448,1316195354673377,1543528,1256684,1552645,1123334,1484942,36160,42022,48441637,46445765,41237699,49648961,47430947,48466080,49421570,47221088,46281984,46217473,45550721,46502147].map unpackCycle)⟩
]
def catalog38 : List Entry := [
⟨17,0,0,22,9,([58612145460442042151831584,42299321200907,46671202,45222145,48770210,50572706,45194304,43139266,48610532,47720673,49585601,43424929,50508929,44318817,46605505,43104416,46437636,49450176,46348613,48503200,46471296,49424803,46642435,42444896].map unpackCycle)⟩
]
def catalog39 : List Entry := [
⟨17,0,1,23,0,([58612145460442042151831584,1192394,44570754,44220545,45295876,47324480,50440610,46480512,50794785,41427008,45625570,47719783,49517954,46439521,47462625,47686019,40254626,43071584,49581312,48434336,49392897,45586693,45556928,45524129,48411841].map unpackCycle)⟩
]
def catalog40 : List Entry := [
⟨17,0,1,21,10,([58612145460442042151831584,1164606398693774,1321442,41336000,49517888,47365248,45202720,42446944,48340032,49652961,50732355,45554818,43455747,45517985,48374946,50798981,47397186,43395266,50762114,47454593,44475588,50474241,43524225,44575937].map unpackCycle)⟩
]
def catalog41 : List Entry := [
⟨17,0,2,21,6,([58612145460442042151831584,1255258378,1278255,1130852,44508323,48769413,48644256,48475297,48372898,44537092,45553986,44286080,44473441,46277858,50639073,47716481,46252289,49427809,43355329,47484160,40254560,49488256,42448066,45294656,49652130].map unpackCycle)⟩
]
def catalog42 : List Entry := [
⟨17,0,2,20,11,([58612145460442042151831584,39600389254953194,1246508,1424802,46607655,43199712,45519073,42308835,47485283,47431973,48544994,43104418,49393825,38246497,37830752,39299136,46631168,46404932,46665922,44081344,48447904,50801064,48507265,50665889].map unpackCycle)⟩
]
def catalog43 : List Entry := [
⟨17,0,3,20,7,([58612145460442042151831584,49607447620,1346607,1063180,1485287,49714499,49450400,49488292,42445920,49693090,47486209,48414979,38836352,50566531,43191520,40214592,44306721,45615424,41298114,48765314,46434657,45391172,50673889,48545921,46607588].map unpackCycle)⟩
]
def catalog44 : List Entry := [
⟨17,0,3,19,12,([58612145460442042151831584,1274670441192203781,1097998,1259819,1479937,50536867,41432259,50797988,50740650,43429123,37077056,48343296,38026337,48574722,49616324,45560036,45260097,44246146,45160576,41270434,43069601,40346784,43386080,49322368].map unpackCycle)⟩
]
def catalog45 : List Entry := [
⟨17,0,4,19,8,([58612145460442042151831584,1451010343105,1519688,1179757,1446991,1516773,48476450,41040066,50801794,48564576,40154176,48342369,43166916,46269728,44576004,50731492,45521219,46405729,44436704,47416480,49529088,50499041,50763011,49558853,47687937].map unpackCycle)⟩
]
def catalog46 : List Entry := [
⟨17,0,5,18,9,([58612145460442042151831584,51692116027464,1415557,1254640,1516679,1162656,1452200,44251395,48570563,42089664,42373313,48772290,50605508,39268482,50663779,44532864,44272801,47484289,50509153,43070689,50631906,39300160,46218464,45330720,49693033].map unpackCycle)⟩
]
def catalog47 : List Entry := [
⟨17,1,0,22,6,([58612145460442042151831584,1560422885,44456,40377472,48578820,50698369,50631010,39335042,49658244,46665056,48278816,45332773,43071681,48503075,49585542,47493446,46304450,47260033,49679682,44211264,41399457,47418624,49555680,39060576,49395009].map unpackCycle)⟩
]
def catalog48 : List Entry := [
⟨17,1,0,21,11,([58612145460442042151831584,47781872160455688,37964,42152163,46410947,50740484,50608513,40185985,46436544,42378434,49386753,49627590,49594788,50511266,49647938,43366530,37994592,45168928,39132224,48346432,43166945,39036001,47364320,47549761].map unpackCycle)⟩
]
def catalog49 : List Entry := [
⟨17,1,1,21,7,([58612145460442042151831584,36789420335,1248590,45217,44115041,50403617,40241281,48533857,49484001,47393025,44570884,44281024,50634180,49653124,47486306,46470208,48631010,49693098,49557733,50576803,42317024,48513187,47364448,48770144,49389728].map unpackCycle)⟩
]
def catalog50 : List Entry := [
⟨17,1,1,20,12,([58612145460442042151831584,1485138131194788976,1415501,47179,45268032,42319042,49580448,44545154,50763138,49526020,42447072,43420832,40272992,48341312,43458755,43368705,46436707,45332673,44515555,44570917,48372097,50729281,41042081,48638181].map unpackCycle)⟩
]
def catalog51 : List Entry := [
⟨17,1,2,20,8,([58612145460442042151831584,1284738490818,1540417,1291401,42338,47359362,43423808,47293632,47563041,49725897,42379394,50445634,49463522,50665956,50609505,49684807,46348611,46470240,48632001,41288864,48601344,45332608,42308836,42121313,41004161].map unpackCycle)⟩
]
def catalog52 : List Entry := [
⟨17,1,3,19,9,([58612145460442042151831584,39590485336450,1260867,1512738,1413159,43532,46380356,47324482,50472162,39992482,48479492,48567523,44313664,47679744,44245153,50607267,47397123,50640229,43495584,49390976,45581408,45199553,50706817,48276672,50799974].map unpackCycle)⟩
]
def catalog53 : List Entry := [
⟨17,1,4,20,0,([58612145460442042151831584,1287523,1196234,1054188,1128749,47361,43102369,48637091,48415012,48761120,48479526,50706755,44576997,47717733,50606273,46276770,46467297,49618049,42284256,47285568,47398241,49713506,45523040,40214592,49387648,40123522].map unpackCycle)⟩
]
def catalog54 : List Entry := [
⟨17,1,4,18,10,([58612145460442042151831584,1304312177372397,1096006,1576229,1129668,1157536,45582,50476226,48447906,47554755,45593894,45166784,47462753,45400323,50697473,42287328,46403811,48536640,49580352,43137184,46381153,43395201,49616260,41389217,49454401].map unpackCycle)⟩
]
def catalog55 : List Entry := [
⟨17,1,5,18,6,([58612145460442042151831584,1612920042,1092617,1194088,1381763,1542368,1347629,39279,47290690,49624419,43496611,50761955,47449184,44317921,49424833,44448928,39895168,46279841,42143808,48447872,46414118,48766338,43399397,43232514,45400226,48611589].map unpackCycle)⟩
]
def catalog56 : List Entry := [
⟨17,1,5,17,11,([58612145460442042151831584,36277599481565453,1458415,1092677,1390640,1450310,1058211,48269,46380353,47261921,40288385,45520196,49623329,44139776,46308644,46603394,46241920,41264291,48535811,49397954,40348832,49594629,50801922,49559616,48415072].map unpackCycle)⟩
]
def catalog57 : List Entry := [
⟨17,2,0,21,8,([58612145460442042151831584,1480740452357,43431,39401,45227296,40936544,49524004,41362595,47493349,49660130,47300898,49720515,45564066,48341345,44150945,49461441,49546656,46639233,48502082,50674056,44439808,47393028,40372352,46274624,46675202].map unpackCycle)⟩
]
def catalog58 : List Entry := [
⟨17,2,1,20,9,([58612145460442042151831584,37801622339886,1091821,36111,41286,44153088,44504324,47460674,50673000,47687840,48275520,47724901,47397091,38184032,49428864,41258176,45585505,50442530,45622434,49589442,39028865,41304257,50576769,49484065,46343396].map unpackCycle)⟩
]
def catalog59 : List Entry := [
⟨17,2,2,21,0,([58612145460442042151831584,1379681,1548678,47172,40357,43170020,44278980,42089698,38116449,50475233,43401440,45397120,46632225,46480674,50641250,48631201,49321344,49720482,50707619,40214624,42272961,48339360,39138368,50542853,44578054,44515584].map unpackCycle)⟩
]
def catalog60 : List Entry := [
⟨17,2,2,19,10,([58612145460442042151831584,1589180920831360,1543617,1579049,37984,37068,40930496,43199616,45553920,49715264,48497984,49490180,45200513,50470305,48575780,46637217,42380515,46416195,49660322,50576675,50511170,48637282,43235490,46470370,46676261].map unpackCycle)⟩
]
def catalog61 : List Entry := [
⟨17,2,3,19,6,([58612145460442042151831584,1577166989,1446990,1327307,1086697,37350,36078,48378048,43451520,43530500,41422912,45557988,42154144,47392096,46176576,40966241,45330753,50765281,47515905,44577029,46639363,46435682,49558821,50445602,49649058,47562915].map unpackCycle)⟩
]
def catalog62 : List Entry := [
⟨17,2,3,18,11,([58612145460442042151831584,46377448209818019,1390951,1245296,1327522,47340,44325,45522210,50630882,41422912,47496421,43453665,48312608,44579010,48415073,45365376,50729377,45299012,47681792,49646976,44076192,49483009,49557827,46342469,40189089].map unpackCycle)⟩
]
def catalog63 : List Entry := [
⟨17,2,4,18,7,([58612145460442042151831584,34677635596,1289473,1477956,1425602,1225929,40975,45185,49420641,40348800,47689921,49617155,45553760,47267040,43428961,39167040,48272704,50607425,50765091,48546019,50498946,50671844,43399428,48469250,41236610,44314786].map unpackCycle)⟩
]
def catalog64 : List Entry := [
⟨17,2,4,17,12,([58612145460442042151831584,1626299822909169679,1156577,1415246,1376390,1345037,36075,41358,43453632,48446560,48768193,50510147,50540834,47390883,46243904,41200800,47352160,49456258,47562114,45620385,50667876,46478593,47419713,41237633,46382340].map unpackCycle)⟩
]
def catalog65 : List Entry := [
⟨17,2,5,17,8,([58612145460442042151831584,1660445524039,1344972,1215691,1553578,1195111,1128457,44552,45098,48376067,44508256,50797891,44251394,39267425,47453571,46415008,49682689,39334018,49583328,49651074,47430850,41205953,47712608,40283264,45389953,50472353].map unpackCycle)⟩
]
def catalog66 : List Entry := [
⟨18,0,0,24,6,([1914234025367423132845150272,1379022017,47425826,44475586,47753413,44512352,50660768,43529472,48533827,44544293,49595846,49393856,50834627,51593443,48500064,41269408,46184576,49552834,49514849,46515428,41304193,51523074,49463556,42512545,51552321,46410914].map unpackCycle)⟩
]
def catalog67 : List Entry := [
⟨18,0,0,23,11,([1914234025367423132845150272,43958594270671886,44151969,48416161,51721409,38189121,49625377,45550849,51845411,42405984,47418562,51744258,51688966,40256640,45295908,44287236,43526306,50563392,49583458,49459488,46284960,49557732,50740584,45628640,46505218].map unpackCycle)⟩
]
def catalog68 : List Entry := [
⟨18,0,1,23,7,([1914234025367423132845150272,47546993936,1550887,50564288,39108704,49817824,47716672,42185856,48468352,50474210,40222882,44151009,43427971,49588675,43067553,51519907,48678180,48413825,51848389,47395077,47269057,48446722,46640385,45264961,51743201,51785160].map unpackCycle)⟩
]
def catalog69 : List Entry := [
⟨18,0,1,22,12,([1914234025367423132845150272,1380615245962447340,1151488,48440448,43451584,43432065,48407874,51849638,48611619,46447811,47257952,50533795,44578016,49427712,46677152,44220644,50598242,51555716,45333827,45588641,49399105,51645665,46705922,46406721,51622050].map unpackCycle)⟩
]
def catalog70 : List Entry := [
⟨18,0,2,22,8,([1914234025367423132845150272,1388495340880,1540553,1164516,47662209,51812801,48376227,48504229,42318049,47266112,50767175,42089699,50474208,42509440,42447074,43393185,46705857,49497153,49464642,45590722,49812803,50436482,43522210,45196480,43167840,46673056].map unpackCycle)⟩
]
def catalog71 : List Entry := [
⟨18,0,2,21,13,([1914234025367423132845150272,56965058662922136040,1580045,1259689,51721671,48797089,51524833,51488162,42375233,46705857,44352709,44508289,49496225,43388096,49594695,45321536,44179682,49819876,50475170,50444416,48508000,49656067,46634240,49360032,48611586].map unpackCycle)⟩
]
def catalog72 : List Entry := [
⟨18,0,3,21,9,([1914234025367423132845150272,45162699464718,1556844,1246339,1449509,48803905,51462529,49497441,43551969,42342561,51812804,50537859,46285088,50563264,50665829,48677122,49461602,44507298,48472419,45333764,41328736,47360228,45589664,49620384,44153984,47517987].map unpackCycle)⟩
]
def catalog73 : List Entry := [
⟨18,0,4,22,0,([1914234025367423132845150272,1088622,1223753,1180074,1057168,49425793,46269728,49685635,46349603,46703938,44282016,45622464,48542816,49811680,45551875,51524803,50511171,50605543,49562818,45301825,51748097,48578983,47265953,44251397,44602561,51852450,42386658].map unpackCycle)⟩
]
def catalog74 : List Entry := [
⟨18,0,4,20,10,([1914234025367423132845150272,1656122562971011,1256896,1385645,1291816,1577446,44254436,41236673,48467138,46382405,44149984,48793921,48404771,47394947,38215776,51495329,43463940,47498596,42353825,47252768,49327488,46448898,43494562,50504034,50740384,45628672].map unpackCycle)⟩
]
def catalog75 : List Entry := [
⟨18,0,5,20,6,([1914234025367423132845150272,1449560104,1360207,1147281,1416645,1195281,1063205,51850757,47498592,51809634,51589473,47433025,47365476,48668833,50768034,46414021,44503296,48341218,50596032,46213345,49490210,43191425,49529025,50470275,41002112,49819936,49680707].map unpackCycle)⟩
]
def catalog76 : List Entry := [
⟨18,0,5,19,11,([1914234025367423132845150272,40938606510026992,1057830,1556585,1260805,1225969,1059882,50698533,50640066,51685894,46446918,51820739,43133090,51659170,50742400,51715137,49614274,42020001,47233184,47331555,48598400,49459329,46513377,41263200,49385728,49684708].map unpackCycle)⟩
]
def catalog77 : List Entry := [
⟨18,0,6,19,7,([1914234025367423132845150272,49970000905,1219080,1443172,1549634,1492033,1514848,1380869,39105665,47649058,48575650,48510177,48611750,39259264,51556580,49458436,44271873,42056928,50569602,49645761,49562982,51711265,51687779,50742464,44548390,49682528,46252352].map unpackCycle)⟩
]
def catalog78 : List Entry := [
⟨18,0,6,18,12,([1914234025367423132845150272,1379416506649258531,1086735,1491335,1584233,1096104,1391808,1126955,49687779,41168992,46447841,46348516,50578691,48603267,48565664,49461504,49430786,45596832,50414880,45302084,47757604,45270145,51590433,47522881,44206273,47356226].map unpackCycle)⟩
]
def catalog79 : List Entry := [
⟨18,1,0,23,8,([1914234025367423132845150272,1286694020497,49293,48378017,44213377,39300224,47361409,51451137,45618369,41035841,46633218,46351491,49557730,46677216,45202626,49580480,50543010,45367590,50571456,50672835,45550912,51748259,47757568,43556960,43336931,48542983].map unpackCycle)⟩
]
def catalog80 : List Entry := [
⟨18,1,0,22,13,([1914234025367423132845150272,49044659580274349060,44102,51775649,51753218,46631233,48307584,50729250,48801158,48383169,43461761,47650145,42412229,49463553,51815749,47530277,51623043,43201632,47725792,49581376,42306752,50571750,50699523,50478432,49549539].map unpackCycle)⟩
]
def catalog81 : List Entry := [
⟨18,1,1,22,9,([1914234025367423132845150272,39039679868295,1542568,43169,44475584,47392864,43334851,47296705,49650115,44569794,51822947,42185859,41366688,50571712,41461889,49516800,48377058,46633248,50832772,49464673,45565221,50733410,48546053,46303489,48514113,51775777].map unpackCycle)⟩
]
def catalog82 : List Entry := [
⟨18,1,2,23,0,([1914234025367423132845150272,1131565,1218960,43015,44213442,51587525,40306849,50637222,47365312,47656131,48279712,48502115,44611873,48480580,43493472,43435139,42509441,45491265,49661153,51777795,50607332,50762208,46214272,45628672,46410979,50445538,49683714].map unpackCycle)⟩
]
def catalog83 : List Entry := [
⟨18,1,2,21,10,([1914234025367423132845150272,1318318980056134,1385517,1421830,50222,40414337,46701921,49431809,39364673,44183777,43562244,46347395,50700740,45265154,46637218,45203712,46438496,49658182,47265984,43432162,50765282,50662624,48346272,44218656,49812771,50642247].map unpackCycle)⟩
]
def catalog84 : List Entry := [
⟨18,1,3,21,6,([1914234025367423132845150272,1208135760,1153357,1549864,1514539,45201,46403680,43388160,50736355,50573792,46350593,41168064,47725920,48502080,42383554,48578915,45269282,51745059,49516867,49356097,47433026,49620390,49464740,51451297,40417345,43169921,48535713].map unpackCycle)⟩
]
def catalog85 : List Entry := [
⟨18,1,3,20,11,([1914234025367423132845150272,49858805895303592,1158694,1507754,1459312,41999,44348512,44246147,49627427,44611873,51680580,42513635,48501123,51614177,51558818,48382369,42445952,49493154,46645509,50575717,45619360,50411712,46335200,41299138,42183745,46211425].map unpackCycle)⟩
]
def catalog86 : List Entry := [
⟨18,1,4,20,7,([1914234025367423132845150272,52690294177,1282560,1161382,1314127,1444299,33135,49458241,41388193,50826466,42351810,47432002,49594756,50699651,50601285,47716736,46699777,44082336,48481633,40209537,45368644,51525923,42087520,40182912,51849641,48666912,51814854].map unpackCycle)⟩
]
def catalog87 : List Entry := [
⟨18,1,4,19,12,([1914234025367423132845150272,1477474768489156833,1491022,1613283,1425795,1517640,37894,50825600,50675077,49496160,50569700,49594625,41296000,45499712,48474528,46435649,47491203,42513635,51552676,47361250,48339361,51591297,45229249,39109697,43461826,45660322].map unpackCycle)⟩
]
def catalog88 : List Entry := [
⟨18,1,5,19,8,([1914234025367423132845150272,1599170886989,1286288,1221708,1475971,1346897,1416239,49346,45294913,44238112,48567361,51456129,42408097,45623522,47400194,49458626,42315971,48533859,48411904,51624067,51552740,39337056,50606307,47755392,47496420,46675168,50639328].map unpackCycle)⟩
]
def catalog89 : List Entry := [
⟨18,1,5,18,13,([1914234025367423132845150272,55883237285999935685,1159217,1346893,1552936,1292706,1085958,33093,49526017,47718625,44286017,43528353,50437504,41464928,44576002,47358080,46402914,51524802,48348322,40250499,48407940,48797024,49424672,49661254,48577830,51689830].map unpackCycle)⟩
]
def catalog90 : List Entry := [
⟨18,1,6,18,9,([1914234025367423132845150272,45088041469187,1227854,1485348,1153425,1225962,1518630,1548809,45568,40385632,50674819,47714627,50501954,45201728,46513379,49489217,49680832,47651968,42083488,51847526,48542785,45659330,42118370,47455617,43074785,51654817,46449826].map unpackCycle)⟩
]
def catalog91 : List Entry := [
⟨18,2,0,24,0,([1914234025367423132845150272,48297,35978,51723779,50707552,47463811,49515808,42089667,49361153,48504163,42307808,50599300,47334658,46498944,48601380,48802976,45168960,47427776,43401442,48547201,41366721,50542754,51815750,43529377,51620257,44210241,51560770].map unpackCycle)⟩
]
def catalog92 : List Entry := [
⟨18,2,0,22,10,([1914234025367423132845150272,1496616866455939,49568,47239,43432001,47752578,51456417,42120418,46663841,44533953,41170049,49457601,48404899,50665861,46705824,49683780,49816896,50572676,50698723,43204864,43494531,51591460,41394304,45368416,48598208,42419427].map unpackCycle)⟩
]
def catalog93 : List Entry := [
⟨18,2,1,22,6,([1914234025367423132845150272,1356932619,1164495,46250,37255,44341410,48444709,46446918,43030624,47649059,49595841,49614272,41364674,40380544,44272896,44608737,45203680,46240097,47262880,50834816,42189889,50765282,46667010,51658881,47334561,49459460,49694120].map unpackCycle)⟩
]
def catalog94 : List Entry := [
⟨18,2,1,21,11,([1914234025367423132845150272,52108474370342059,1286193,32909,34178,50736224,45232352,50700675,45592865,45658274,49523904,48467200,44286112,49809633,50607332,49594790,49549602,47529091,42503362,48502178,51820866,48342433,51714341,44185793,39011457,48801093].map unpackCycle)⟩
]
def catalog95 : List Entry := [
⟨18,2,2,21,7,([1914234025367423132845150272,43132691600,1257825,1475050,40014,36324,50832832,48610564,49357249,47655041,48446851,47365348,41988224,51618148,51655745,47722755,41338017,44609825,51590434,45649218,46219488,50508003,44239008,44570917,45258848,43101376,45622599].map unpackCycle)⟩
]
def catalog96 : List Entry := [
⟨18,2,2,20,12,([1914234025367423132845150272,1343770350526247041,1121647,1248592,33253,50474,50445440,46665824,47725856,45620544,50509122,41396416,44512484,49485121,47463814,47326402,47493345,43104449,51624226,51519715,45234241,45303043,48400769,51742977,51781989,46512389].map unpackCycle)⟩
]
def catalog97 : List Entry := [
⟨18,2,3,20,8,([1914234025367423132845150272,1107402441838,1196425,1123754,1541574,33192,45412,43549824,47331617,51820772,47423619,44186849,51626402,48798117,41239714,45658339,45365313,45557954,46218497,50629890,40156321,46310723,39140448,50606275,50707840,49812672,45302080].map unpackCycle)⟩
]
def catalog98 : List Entry := [
⟨18,2,3,19,13,([1914234025367423132845150272,38458612345138096354,1188332,1054795,1227085,40064,41345,48668834,47429890,47226112,47334659,50775400,48799076,51455425,48442464,51687651,51790181,49656003,50576706,49361056,50630016,44210464,40385697,44252291,49588353,44568865].map unpackCycle)⟩
]
def catalog99 : List Entry := [
⟨18,2,4,19,9,([1914234025367423132845150272,52783338492973,1424775,1610019,1247689,1151456,49477,44590,44533920,51559938,46339426,43170018,46314561,50734566,49529121,49561955,50474371,46695776,40214657,48378113,40937600,47324416,48510240,44352771,51623366,48575683,47753443].map unpackCycle)⟩
]
def catalog100 : List Entry := [
⟨18,2,5,20,0,([1914234025367423132845150272,1123777,1477648,1550539,1328259,1613186,41134,46246,51816902,47662402,51755233,48350368,48379138,47498624,44086496,41231554,50440354,40380544,49483106,43102401,49388896,43523328,43171044,49590433,45269121,46502145,46645608,49561988].map unpackCycle)⟩
]
def catalog101 : List Entry := [
⟨18,2,5,18,10,([1914234025367423132845150272,1566087122532613,1121382,1089969,1160207,1128609,1579492,40331,50569,46403680,42053760,46637281,46345474,50611552,41026752,43101344,47331681,49645857,48795969,51586499,50575683,43432133,49594530,50764098,47430981,51620258,51724773].map unpackCycle)⟩
]
def catalog102 : List Entry := [
⟨18,2,6,18,6,([1914234025367423132845150272,1192304041,1060332,1325200,1226758,1091659,1255949,1450033,42469,40419,49558848,49616289,50825632,49494436,39367776,42510464,43333856,48799043,48546945,48612546,45227267,46309507,43135201,50572483,46673154,40157249,46434465,50540901].map unpackCycle)⟩
]
def catalog103 : List Entry := [
⟨18,2,6,17,11,([1914234025367423132845150272,43152812343340272,1061957,1095788,1154377,1125857,1611208,1065350,46224,33071,46645504,50704645,45265120,50434434,48546112,38117472,49428835,45300897,42024161,47455361,51624260,43168994,48436546,51852482,51492161,43435201,44606659].map unpackCycle)⟩
]
def catalog104 : List Entry := [
⟨19,0,0,29,7,([62574584129372145924557604896,45240862194,47496548,49432866,43203808,49618213,49685856,49725731,49556577,48547170,47258977,52803111,52861285,50706661,51557603,42372257,47518784,52642017,50732161,46315713,51585184,48827713,48514432,44503298,52825282,42471616,52967816,50667616,51842562,44435584,51714436].map unpackCycle)⟩
]
def catalog105 : List Entry := [
⟨19,0,0,28,12,([62574584129372145924557604896,1768314184762758509,46347589,47486179,50509283,50759841,50404768,51552673,52859201,41404576,49627589,49660129,50644456,50537956,49695010,51714528,44288194,48580865,44146752,46473346,48384354,52895267,51653860,46435521,43366656,45652097,48631136,46708832,40120448,45300004].map unpackCycle)⟩
]
def catalog106 : List Entry := [
⟨19,0,1,28,8,([62574584129372145924557604896,1113983400195,1100164,52924707,45682883,50645155,49629603,43435105,46352611,48841027,52696354,51681701,44218656,46439585,50765285,40348832,47526050,47334593,45523270,44505348,48382146,49359073,50414913,41462914,37989440,49841504,49693032,48800128,42481888,51781120,48630017].map unpackCycle)⟩
]
def catalog107 : List Entry := [
⟨19,0,1,27,13,([62574584129372145924557604896,50855013267154352177,1414386,48476421,46604640,48596224,48579843,48832642,49661380,50800040,46637377,46469474,46673092,52827684,44249376,52740225,51679456,47555680,51813731,49366208,50923680,41467075,49727813,44541122,52639237,49394849,50563489,41194593,43073729,52927811].map unpackCycle)⟩
]
def catalog108 : List Entry := [
⟨19,0,2,27,9,([62574584129372145924557604896,37640472892998,1191370,1615233,43233537,47465697,47433984,41071744,48837959,47291522,50572546,47753478,52802852,48501122,52535778,50678244,52967553,51517730,48646432,49326144,48400737,44448864,46344352,46316867,51842240,51881123,50367840,40348833,51750405,50542883,51790182].map unpackCycle)⟩
]
def catalog109 : List Entry := [
⟨19,0,2,26,14,([62574584129372145924557604896,1330706991467598037324,1361959,1220672,46416034,50740486,48515462,48645377,42053856,50800900,50376992,46315648,51520960,48828611,50775490,45620544,52962791,47285440,49490016,51681697,52636835,51553635,43429091,45582625,44186785,49884289,45661506,52606178,51726754,47518948].map unpackCycle)⟩
]
def catalog110 : List Entry := [
⟨19,0,3,28,0,([62574584129372145924557604896,1426592,1128772,1329453,51619268,46613796,41364608,48271776,52896260,51581184,49594596,51493377,48442597,49848640,43163840,50700384,46343232,43102465,42447010,51783010,50775366,46209121,45271233,49883558,52829665,50735330,50664867,47267137,41335969,41500835,52792642,52866531].map unpackCycle)⟩
]
def catalog111 : List Entry := [
⟨19,0,3,26,10,([62574584129372145924557604896,1457249405189191,1053806,1194508,1256497,48802017,50674055,48481666,48542021,48610696,52894085,46734691,46175584,51680480,51813861,49844451,51495074,47683845,42443873,50922976,52924739,47292770,47224928,42379328,44319009,44246144,50403457,52793602,43368640,43594882,52639236].map unpackCycle)⟩
]
def catalog112 : List Entry := [
⟨19,0,4,26,6,([62574584129372145924557604896,1355060269,1065198,1542282,1092722,1260561,46646597,49455425,51784101,45269312,41225378,48580837,47552834,41404576,49726691,49652964,51690754,48602498,51524833,45649186,42514528,38125632,52797634,46249248,47711424,52861316,43139169,48435457,46676097,42542275,52897286,50934216].map unpackCycle)⟩
]
def catalog113 : List Entry := [
⟨19,0,4,25,11,([62574584129372145924557604896,49800808867769864,1153359,1245314,1293475,1190157,51645858,43424002,47237376,45520129,49719752,50775395,49422690,45598916,49491169,51881317,51491296,48351584,43189344,44147872,51619334,50796932,46698785,48541858,46600416,50671680,52838629,48831813,39340161,50415937,44611810].map unpackCycle)⟩
]
def catalog114 : List Entry := [
⟨19,0,5,25,7,([62574584129372145924557604896,38165352897,1411561,1579596,1321184,1445025,1644039,51556641,49616097,45585665,39892128,52923713,50710657,52729187,52967586,52771176,48837991,49530208,43134147,48512419,47464544,42153187,50761986,49848708,51851750,48542784,48443618,50633856,51724418,46209344,51517728,44451106].map unpackCycle)⟩
]
def catalog115 : List Entry := [
⟨19,0,5,24,12,([62574584129372145924557604896,1805030320279402665,1323083,1129805,1645924,1261900,1162793,49489120,43494592,49458468,49718657,52933163,46382340,50627936,46605376,47563141,45564131,50514307,50935938,38281312,42535072,47782208,52763777,48566466,42153186,48448769,51847490,44602465,51814561,47301857,48469315].map unpackCycle)⟩
]
def catalog116 : List Entry := [
⟨19,0,6,24,8,([62574584129372145924557604896,1390027509130,1582210,1475047,1087595,1220978,1350797,1514026,50678022,52961766,52933892,51825032,42059840,51693794,47384833,47520034,44117184,49420674,48772258,47562019,44544289,39103616,43461856,51877216,49391745,39132257,48382048,50562432,50499009,51788005,51757444,48799109].map unpackCycle)⟩
]
def catalog117 : List Entry := [
⟨19,0,6,23,13,([62574584129372145924557604896,40624772700403347749,1127690,1423910,1392781,1293387,1212626,1314860,50404513,45269217,51757479,50732483,52967586,50634054,48304352,51452353,51689797,51726788,44450913,47751361,41985088,46337282,46309731,47365443,46633280,46742820,49563942,43423872,47555680,49400160,52870500].map unpackCycle)⟩
]
def catalog118 : List Entry := [
⟨19,1,0,28,9,([62574584129372145924557604896,38776191827361,45349,48835872,52865481,52759841,52929957,52635139,48375011,51677633,46743713,50415873,45564033,49559745,44253409,44218594,51851591,51724645,50599136,46371136,45331520,49619332,49693094,46342274,42319008,45517986,49853698,51776992,37962848,47328448,51743938].map unpackCycle)⟩
]
def catalog119 : List Entry := [
⟨19,1,0,27,14,([62574584129372145924557604896,1663720275942952667505,40260,51611040,41330848,47357316,47561954,50767207,43224225,48482661,52861445,51885317,49623202,51783137,49693024,50668003,49889540,50644226,50474240,46418210,45550849,52828515,48631105,48825728,39953537,48384322,52630050,40322144,44238976,51722534].map unpackCycle)⟩
]
def catalog120 : List Entry := [
⟨19,1,1,29,0,([62574584129372145924557604896,1558724,47399,48382274,52570306,47526018,44637313,44549248,47360260,45333796,52862275,48579811,52600321,50933986,48628960,48833953,47466848,49395042,49725829,48612774,39272545,49694152,49497377,51424736,42116289,51653923,46220448,43524192,42345536,50498752,42151074,46350691].map unpackCycle)⟩
]
def catalog121 : List Entry := [
⟨19,1,1,27,10,([62574584129372145924557604896,1620216355339404,1349899,50607,52929922,49695015,49463681,49623266,51782118,49645824,46344256,44150944,47532226,51724418,48567586,43133185,51423456,52610339,52864520,43468928,45685856,50693312,48766368,50766278,50438305,38028385,47364321,48383331,47550659,47394020,45565157].map unpackCycle)⟩
]
def catalog122 : List Entry := [
⟨19,1,2,27,6,([62574584129372145924557604896,1581517317,1061190,1161451,50217,43520227,51520736,38224992,47329568,52737348,45589700,48531585,48604322,48770208,49842528,44608768,50448448,49720514,45692129,47462722,46672098,48643397,48841126,51593477,42540193,46702913,52928001,47368385,49551457,44642563,49492131,47750531].map unpackCycle)⟩
]
def catalog123 : List Entry := [
⟨19,1,2,26,11,([62574584129372145924557604896,54433023210455492,1350701,1460707,38922,38252608,49365376,47685984,42087648,50600224,51781728,49662209,43369730,48510274,47398114,52739234,40443010,47780035,51817926,41432227,45301857,46378113,51556545,51523907,44287268,50808133,45267235,52773157,50924993,52894881,44511521].map unpackCycle)⟩
]
def catalog124 : List Entry := [
⟨19,1,3,26,7,([62574584129372145924557604896,36926947506,1553960,1186913,1418446,43237,49450305,42404001,48406721,51689861,47359361,52794881,51857697,45163745,49581504,48477476,47724872,47399171,45517056,49422691,50930052,47530340,47788128,50448706,50578624,51521731,51453312,41261184,44612672,40355970,52673926,49661322].map unpackCycle)⟩
]
def catalog125 : List Entry := [
⟨19,1,3,25,12,([62574584129372145924557604896,1527359414742519880,1492326,1051951,1618177,51306,52735073,49662145,47792481,48831777,52568418,49881539,39234689,46381377,48602437,47420768,50576547,41466051,42109152,48316576,51556804,44187936,46449856,50766912,49617188,46282050,51648640,51884226,49548706,51724675,50607590].map unpackCycle)⟩
]
def catalog126 : List Entry := [
⟨19,1,4,25,8,([62574584129372145924557604896,1256528023016,1222731,1451430,1062440,1088069,50244,50612642,52770050,47720709,47323393,52965635,48833896,45691204,52922817,47562915,50574820,50628768,50542945,38219840,41034946,49459329,48569637,41075809,48544963,48803008,51711328,49650784,51776801,46646560,44085472,51625286].map unpackCycle)⟩
]
def catalog127 : List Entry := [
⟨19,1,4,24,13,([62574584129372145924557604896,38563313742342601928,1651874,1450320,1195120,1262957,51598,52959684,52806090,50514114,52740515,52705377,49880514,50605249,50566592,44611878,39954592,37957728,51486881,41234595,45262049,49464576,45397312,43034688,47326592,47463714,47433089,42086626,49645697,51821954,51879268].map unpackCycle)⟩
]
def catalog128 : List Entry := [
⟨19,1,5,24,9,([62574584129372145924557604896,39800676000781,1518081,1119472,1152273,1441993,1194538,46663,48772256,50504928,48546181,51563012,42478720,50545955,51877184,49321312,37135424,48604290,45205793,52806884,51817697,46382434,51778018,47259777,41235650,49494243,48643496,52830530,46471265,44540097,52890881,46352707].map unpackCycle)⟩
]
def catalog129 : List Entry := [
⟨19,1,5,23,14,([62574584129372145924557604896,1601679533922387889602,1197071,1320965,1475823,1120708,1644035,44520,50795940,47718528,50575622,50696416,50672898,50733153,41980096,52708740,47485250,48837728,47757702,48548033,44510403,46635296,45140032,45686051,49883297,51680641,46482793,46378146,51494178,49845474,41237667].map unpackCycle)⟩
]
def catalog130 : List Entry := [
⟨19,1,6,25,0,([62574584129372145924557604896,1558569,1608046,1179981,1281296,1065349,1122790,36018,37111872,46614720,49678624,48315808,51779840,45134048,52797828,46480745,45533478,44638370,50929058,41073794,49522945,50546147,47452355,50665893,40314977,45322531,50709729,50634180,51823049,44182689,51553697,48350337,48514373].map unpackCycle)⟩
]
def catalog131 : List Entry := [
⟨19,1,6,23,10,([62574584129372145924557604896,1559263365375410,1289696,1510662,1581102,1248642,1615200,1553733,39983,46439521,49683779,46601312,46415141,51779875,52572675,47295648,43586816,43136161,50566208,48545920,44089536,52964769,51724711,45659329,47462626,42289380,51878017,44254466,49879396,52803714,48832866,51849698].map unpackCycle)⟩
]
def catalog132 : List Entry := [
⟨19,2,0,28,6,([62574584129372145924557604896,1460021345,48197,33063,50576514,43494626,52662626,51614978,48569730,47687874,38283328,48477505,49843425,51521792,49562944,46647621,49497539,47755524,46187872,45270307,42152065,52569475,52836865,43454657,38843488,50504896,48604576,52896102,42546371,50542755,52961701,52803081].map unpackCycle)⟩
]
def catalog133 : List Entry := [
⟨19,2,0,27,11,([62574584129372145924557604896,56587953497145835,42160,33933,44288196,52762884,45299008,51720384,44538145,39954593,44568802,42352834,42469504,43138112,48383072,50696577,50570624,47728800,50809219,51657090,48545157,48346369,42448099,45659298,52735394,48598306,51846501,45356129,52542689,51615201,51890601].map unpackCycle)⟩
]
def catalog134 : List Entry := [
⟨19,2,1,27,7,([62574584129372145924557604896,38159122955,1651970,38337,39049,46404833,48645380,48503170,46284035,49694976,46670181,50800897,48834953,50933190,48480419,48797792,52636163,43520227,51462561,52602977,49394882,39894176,49618278,43501792,51682724,51756453,47486016,44612834,51817600,45125952,44468513,45402242].map unpackCycle)⟩
]
def catalog135 : List Entry := [
⟨19,2,1,26,12,([62574584129372145924557604896,1778128231408347553,1449090,38147,47696,47746432,51783936,51722632,48799043,51682756,51580130,49845698,48279712,49559904,43065536,38250560,50664672,47786178,44187873,52673732,45331618,52702722,52838657,46347524,45233441,39298177,50645347,50514017,47551779,49685697,50773350].map unpackCycle)⟩
]
def catalog136 : List Entry := [
⟨19,2,2,26,8,([62574584129372145924557604896,1216924950535,1094084,1654053,45610,36208,52837928,46680424,52634116,46348548,48834819,42387681,47398149,52533761,52726946,39992417,40153184,44254500,51559747,49524897,49365152,49725899,50628992,48578789,51746113,48313633,45398242,47324448,51619904,48793728,47747425,45331776].map unpackCycle)⟩
]
def catalog137 : List Entry := [
⟨19,2,2,25,13,([62574584129372145924557604896,38339583446734809669,1281035,1129039,34340,36134,43587712,45302052,50701796,52574497,43231362,47397092,50934053,52804802,40968385,40241312,50612642,52672003,41403456,51743040,50566625,46384449,48769408,49624320,46637219,48348577,45270113,47755523,47561093,45365571,48800069].map unpackCycle)⟩
]
def catalog138 : List Entry := [
⟨19,2,3,25,9,([62574584129372145924557604896,53269644971561,1391660,1651719,1255505,36133,38962,51724517,49854791,51653031,44639457,41003170,52829637,51417408,51759556,48645537,48497824,45168928,46250176,49644640,50925857,42119296,50478144,52925858,47715683,42536130,50705538,45366468,46347554,43495686,50607587,50734438].map unpackCycle)⟩
]
def catalog139 : List Entry := [
⟨19,2,3,24,14,([62574584129372145924557604896,1820732223161493469769,1311152,1608069,1356230,43506,36363,51589600,46709856,48794816,51657924,46384451,51812609,46418113,50540004,50729312,52832516,43496707,52532705,47792355,52604162,45555873,47565028,41200704,43424928,47360225,41363586,43137186,50410817,48764193,48546114].map unpackCycle)⟩
]
def catalog140 : List Entry := [
⟨19,2,4,26,0,([62574584129372145924557604896,1379878,1289484,1195425,1130962,32997,42096,48513154,44503298,47751492,51529985,51777826,44604544,51744960,48807174,43554048,47451362,48633920,48400769,50694624,47532416,45298784,48473475,45556931,52864486,41500865,49882469,52532513,50514273,44285025,49686689,47432069,50769386].map unpackCycle)⟩
]
def catalog141 : List Entry := [
⟨19,2,4,24,10,([62574584129372145924557604896,1132618680775914,1090952,1655086,1545607,1558730,35885,47360,46700673,49426625,49686982,50739558,46740674,50600228,46246016,50794849,52568385,51726564,50664898,44482786,48349345,50701536,51846306,51547361,45335843,52708773,49367136,43592965,45593888,39171136,51880352,43486466].map unpackCycle)⟩
]
def catalog142 : List Entry := [
⟨19,2,5,24,6,([62574584129372145924557604896,1218692144,1477925,1126854,1543424,1360242,1607822,41285,44525,48578978,47515936,44449856,52759714,49617250,51709024,46401760,50510176,48840896,39367808,50800039,48349441,52863431,47398049,52600163,46342501,51660995,42447076,46277859,45235425,46705953,49846401,52930084,52831425].map unpackCycle)⟩
]
def catalog143 : List Entry := [
⟨19,2,5,23,11,([62574584129372145924557604896,36541597941436967,1359915,1483075,1392801,1512552,1424519,42528,35346,51757153,48644225,41369793,47431937,50776416,52661633,49400097,48805219,51890371,46376032,52764133,47356992,52708740,51721346,51591525,47688073,49492128,45366566,46403938,42018944,48374946,44212416,43460802].map unpackCycle)⟩
]
def catalog144 : List Entry := [
⟨19,2,6,23,7,([62574584129372145924557604896,41916313134,1212802,1490248,1412402,1648868,1523875,1050767,34093,41361,46634305,39200865,51724675,46380358,44183840,48646401,52607298,49517921,52860449,50443393,42116323,50579552,49849539,47750498,47712480,52932006,50936169,50609444,51591458,48306304,45234432,51519680,49491202].map unpackCycle)⟩
]
def catalog145 : List Entry := [
⟨19,2,6,22,12,([62574584129372145924557604896,1378186536563576835,1294508,1392206,1416207,1452166,1587363,1095145,50626,41517,51745251,51877124,51789029,51592448,42288355,49360129,46413953,50612612,43399396,46249090,48447872,48343265,52738403,45124896,47424704,41495746,50697506,50768033,44643521,52962725,44255296,50661536].map unpackCycle)⟩
]
def catalog146 : List Entry := [
⟨19,3,0,27,8,([62574584129372145924557604896,1480700894276,34097,45586,38344,39362657,51620003,44611811,41305217,51748130,51879072,52643237,50579813,50794720,52925825,52569250,52735395,45369665,47790434,50707873,48273760,41991296,43421888,47452544,49584192,49494338,47719814,48532866,50674946,50606563,48638147,50536772].map unpackCycle)⟩
]
def catalog147 : List Entry := [
⟨19,3,0,26,13,([62574584129372145924557604896,43181863575935361033,51243,35373,37167,51546625,49849570,46701698,48383298,45649186,51660864,39919745,38345824,45622468,50931108,48541921,46312737,49650849,44222561,47788289,52927910,41361568,48834947,48644522,46635328,47463587,49614176,47680704,50605477,50539968,48769286].map unpackCycle)⟩
]
def catalog148 : List Entry := [
⟨19,3,1,26,9,([62574584129372145924557604896,55461298612655,1155622,40098,45609,34828,52627713,52697602,47728930,49695042,45533314,51812802,52795779,52673893,45366465,45389952,50604224,49628515,44510436,51881476,49320192,49455492,43136224,47462789,48771392,47228000,51626144,47486275,41238625,48350369,51846529,41203875].map unpackCycle)⟩
]
def catalog149 : List Entry := [
⟨19,3,1,25,14,([62574584129372145924557604896,1328498248557305907370,1509648,34150,43424,40337,52764162,44452067,44239073,52898273,50661665,52938056,49596834,45695138,52638948,41259072,47495397,49725828,46412929,47555745,50472323,50644064,48611524,51586145,51558660,48643329,51746176,48348320,45192448,49651904,42514627].map unpackCycle)⟩
]
def catalog150 : List Entry := [
⟨19,3,2,27,0,([62574584129372145924557604896,1220168,1127942,43121,34091,47116,51759397,50927973,52773253,52831746,52866564,52904033,49876322,50608480,50563457,46701924,45592904,41290913,49717638,48413953,47360193,49612960,49389697,44090624,40110208,51881376,49526084,41039043,37012544,48372002,43460832,48448931,51846436].map unpackCycle)⟩
]
def catalog151 : List Entry := [
⟨19,3,2,25,10,([62574584129372145924557604896,1522281514798290,1477061,1148305,48428,37186,38439,50414784,46676162,50540996,37960768,46471428,51522753,43201665,46731552,41296034,50632067,45565218,52727042,51750344,45626663,45598016,51817632,48467297,48840867,48565664,50666977,42289376,52865507,47466657,52933857,44219649].map unpackCycle)⟩
]
def catalog152 : List Entry := [
⟨19,3,3,25,6,([62574584129372145924557604896,1449607209,1605959,1480163,1313356,37387,35121,39980,40971360,45333792,45524197,47434081,49658084,48546019,49851648,49882274,49685601,47683876,51723521,48399488,52577729,44156097,50775200,42512547,50506115,52701379,52771077,47452224,46216384,44572866,50540994,46680260,48837956].map unpackCycle)⟩
]
def catalog153 : List Entry := [
⟨19,3,3,24,11,([62574584129372145924557604896,56625090892477647,1158288,1051173,1316330,45318,51236,40241,49844480,51657856,51821953,49661315,46613600,40413281,49515777,47267104,43103393,47329601,50607457,45681856,48375971,50538720,41339076,45626662,39330946,43366594,45365541,48777474,52895074,44504290,50678146,52674949].map unpackCycle)⟩
]
def catalog154 : List Entry := [
⟨19,3,4,24,7,([62574584129372145924557604896,34478301543,1585194,1230991,1358019,1058157,45330,40417,35142,49489122,43068609,52929958,51694086,50707849,45229217,46710022,45650112,49628416,49727843,51850400,52676002,51546561,37797952,52765089,50448832,42412129,46207296,50803013,46371075,41427107,47420804,48474531,50763204].map unpackCycle)⟩
]
def catalog155 : List Entry := [
⟨19,3,4,23,12,([62574584129372145924557604896,1491059896278520395,1164737,1294496,1411366,1152328,46624,45647,33931,49714465,47299745,52739429,51754213,51880098,48603525,49515872,49497348,50699552,52864551,47462692,47531398,51523809,52536833,44124417,46614721,50931940,46676194,46246016,40188034,42025056,39958592,48447808].map unpackCycle)⟩
]
def catalog156 : List Entry := [
⟨19,3,5,23,8,([62574584129372145924557604896,1412183606658,1065007,1188430,1452449,1223751,1359281,36296,32902,51402,47785315,52802855,52573411,50927010,52931714,52838753,51749286,47714592,45556896,41428161,43392129,51526753,46636356,41365600,48762177,42503329,46350597,46415168,51560770,42285250,51878144,48413760,48801954].map unpackCycle)⟩
]
def catalog157 : List Entry := [
⟨19,3,5,22,13,([62574584129372145924557604896,56900134109941400716,1325248,1226065,1186304,1486401,1216041,41035,42375,48530,52730404,43436227,52957474,52897285,52695459,43032672,50607297,44577030,49725798,48766370,47751488,40249474,49550788,45263076,44150946,49625472,46210209,39306304,49651139,51850337,45137120,51611072].map unpackCycle)⟩
]
def catalog158 : List Entry := [
⟨19,3,6,22,9,([62574584129372145924557604896,55459144181968,1545224,1164524,1282369,1230924,1513609,1575981,44047,41393,37376,47420771,47394052,52866596,39238786,48466336,45234337,48771201,50706693,50612583,51554818,50628801,48800931,46606400,46631169,51716486,43489539,52769313,43403456,49387809,44550371,41207904,51879232].map unpackCycle)⟩
]
def catalog159 : List Entry := [
⟨19,3,6,21,14,([62574584129372145924557604896,1344543027780738100528,1460647,1424557,1548460,1245508,1345027,1123886,39982,46598,32847,39265410,50802981,48839968,47499424,50570434,50673920,48602275,45621573,46680288,38348896,52708578,52791681,47269025,49726791,51744995,45364550,45200513,40418401,46276803,49492225,51784164].map unpackCycle)⟩
]
def catalog160 : List Entry := [
⟨20,0,0,32,0,([2041959551668366052728347234368,42514497,51710433,51625218,50833634,45326498,43076833,52674978,46209345,53878209,40279169,44469472,50664865,45727905,51563844,53946662,48679235,50449824,47500548,45659395,53978628,50605510,46673091,48417024,52830660,48842121,49497381,46503104,49680672,52637856,45598816,51494016,43592835].map unpackCycle)⟩
]
def catalog161 : List Entry := [
⟨20,0,0,30,10,([2041959551668366052728347234368,1314167866867817,49588675,44677409,51712449,51844419,50678208,44480770,44538976,45554819,53724739,46703811,42054881,41174144,47499490,46383392,51760418,38056001,52573728,49464514,42305696,53617218,49680736,50711012,47781056,53692805,50613669,53887393,50969953,40280225,49491329,50831750].map unpackCycle)⟩
]
def catalog162 : List Entry := [
⟨20,0,0,29,15,([2041959551668366052728347234368,41958428156004275585547,47299872,52864192,49620064,46451008,44153121,48309408,53946889,45566176,51820672,48799046,51713473,47462626,52809026,52573411,46713027,52828709,53580322,42511588,50763011,47816065,50543841,42188929,50736322,40022081,49652100,53741729,49812833,49910114,54010341].map unpackCycle)⟩
]
def catalog163 : List Entry := [
⟨20,0,1,30,6,([2041959551668366052728347234368,1444399214,1197066,53856705,48581728,43469952,48680228,48516290,49913286,53656098,49827200,40221856,45497568,47329536,52702720,49385826,42438882,52674820,42385537,49627529,45654243,51778819,52829541,50531713,50502018,44155170,47400227,52993442,41227329,51553697,44484902,44610721,43337921].map unpackCycle)⟩
]
def catalog164 : List Entry := [
⟨20,0,1,29,11,([2041959551668366052728347234368,56592248065765519,1612865,44254337,51723456,52999492,44156192,51759426,51780933,53819944,47720742,52640160,52890818,53922182,48316609,48547936,48416996,53943717,49362048,45166752,42093792,43425954,53784834,47288609,50828644,46245025,50642145,49398113,53841153,53977315,50740583,50966888].map unpackCycle)⟩
]
def catalog165 : List Entry := [
⟨20,0,2,29,7,([2041959551668366052728347234368,50552030625,1513864,1065315,45265985,51742881,53647906,48413890,44118176,43172098,44641541,40976577,48601409,50572673,45712672,42576001,45590820,54012326,53946921,50732355,40157312,49821129,47499459,43404419,47824260,53720323,49531296,46731520,48383363,52924643,51978723,52905184,51649984].map unpackCycle)⟩
]
def catalog166 : List Entry := [
⟨20,0,2,28,12,([2041959551668366052728347234368,1773756396760305931,1573452,1125482,51492992,48566368,53000548,51591460,49887460,48664962,47300737,53944547,52872483,49628547,42505411,51453409,49498336,46640353,42436800,50832711,53719398,46451014,46319968,45723905,44570913,53758017,45626629,50596001,50967842,47533216,44220704,53777826].map unpackCycle)⟩
]
def catalog167 : List Entry := [
⟨20,0,3,28,8,([2041959551668366052728347234368,1729985987630,1580041,1445188,1509645,51847264,48340224,48481540,51558691,45567107,53819587,49431971,51973634,45658340,44606593,52573504,45367424,49565088,46418112,50372768,53854535,53882081,47417697,53980354,50963878,52871655,50743589,49681826,49449345,44249378,40355905,52765893,43493537].map unpackCycle)⟩
]
def catalog168 : List Entry := [
⟨20,0,3,27,13,([2041959551668366052728347234368,40976334989128472068,1409447,1343938,1088071,41526400,54009380,48872676,48472193,49424611,47329506,52571587,53918019,53754145,50679171,53841090,47754499,44475488,48810405,52894018,49629478,46732609,52794560,47399265,51687782,51559778,50631938,50766304,46631072,51429632,42512545,49819713].map unpackCycle)⟩
]
def catalog169 : List Entry := [
⟨20,0,4,27,9,([2041959551668366052728347234368,43372777680420,1647074,1058182,1681570,1324321,50473250,51691842,48535970,41461954,46708994,51588161,51562816,51649859,49890730,43595973,52645155,40346753,47431875,41497731,48384387,52804704,53920003,47656197,48858528,48418017,50962560,49918208,53850596,46667108,46185632,45628640,45330593].map unpackCycle)⟩
]
def catalog170 : List Entry := [
⟨20,0,4,26,14,([2041959551668366052728347234368,1815167358695561629131,1224905,1450035,1065032,1358884,50829377,46681281,43522209,48415137,45621473,50571459,51451201,40312992,47782245,49465698,53659042,48680162,46380322,49916328,47324515,53757155,43628768,53846596,46502147,45598816,49426723,51789123,46744704,52771369,51712448,52897088].map unpackCycle)⟩
]
def catalog171 : List Entry := [
⟨20,0,5,28,0,([2041959551668366052728347234368,1556652,1517771,1151218,1101101,1122309,49878372,49662149,52892932,51980709,39110721,45716801,52857184,45500679,49392897,50709960,51658052,46412929,43142403,50475297,50641024,51681729,41366721,47753504,48872738,51580352,51793315,51625154,49361088,53690755,46377056,44578016,54004962,50580802].map unpackCycle)⟩
]
def catalog172 : List Entry := [
⟨20,0,5,26,10,([2041959551668366052728347234368,1591615324165459,1120752,1191985,1508722,1450355,1520778,53940481,41176193,50608356,49432835,50766305,47751233,39888000,54013059,44354721,53978534,53717410,49614240,52860386,50678247,50740579,44253474,50513216,52729952,43403461,48547042,51975522,41289888,48340320,51588483,51845504,48612741].map unpackCycle)⟩
]
def catalog173 : List Entry := [
⟨20,0,5,25,15,([2041959551668366052728347234368,58276122142095143115276,1540389,1646189,1245577,1097962,1322061,45726945,49650753,49393026,49682788,49819078,45265120,46415137,46768356,46741731,47432961,48272640,51978369,54010306,40482978,52738594,50515234,53811779,52771237,52569504,43336899,51812512,51691845,50480224,44469376,50762051].map unpackCycle)⟩
]
def catalog174 : List Entry := [
⟨20,0,6,26,6,([2041959551668366052728347234368,1083231435,1613970,1588396,1281474,1376677,1120781,1461519,52595200,42486944,51560576,43527429,50441377,49627360,48515269,46400704,48668768,45162721,48613761,49655873,47426689,51760610,51846465,52673826,53724482,49421699,52926787,46451012,47790409,53818921,53621955,51780036,51586179,47823139].map unpackCycle)⟩
]
def catalog175 : List Entry := [
⟨20,0,6,25,11,([2041959551668366052728347234368,44518142447827075,1458342,1411464,1198496,1672712,1378727,1348975,49811682,49529124,50958594,47721860,50441440,45302084,41305217,45718785,48482656,51755073,46762273,51451264,52831426,46648611,48450977,39963809,49620390,52738374,52905152,44480672,51978691,42513504,51726821,44217603,52601315].map unpackCycle)⟩
]
def catalog176 : List Entry := [
⟨20,0,7,25,7,([2041959551668366052728347234368,47759507782,1181097,1161458,1646769,1461666,1379335,1322064,1349646,52831552,46287136,49883264,51464608,42420384,46516421,46401857,47531395,50732453,48567586,49630370,42383521,49595749,51822881,51858723,47397220,48383169,49562849,45304897,53975553,41389250,53624323,42572931,45727971,50699524].map unpackCycle)⟩
]
def catalog177 : List Entry := [
⟨20,0,7,24,12,([2041959551668366052728347234368,1676907491281372774,1187171,1122317,1453222,1581475,1295694,1195625,1247808,52865318,51979686,44252451,52773059,44182721,45686082,44665120,52897316,51562755,48407939,51813472,49401249,47656196,45626528,51760257,50376160,48514113,48382336,40939648,50580930,49827079,49459426,42355873,46637218].map unpackCycle)⟩
]
def catalog178 : List Entry := [
⟨20,1,0,30,7,([2041959551668366052728347234368,54201321760,38161,51726752,44217600,47752519,47500614,50968010,50762049,52727106,47290657,39330944,43402437,50832832,41042112,45625440,49388928,51846659,51462401,53724515,52990211,48515203,41498753,53976420,48603362,48446849,48865669,49547617,53875170,52828517,40473665,53853345,46516418].map unpackCycle)⟩
]
def catalog179 : List Entry := [
⟨20,1,0,29,12,([2041959551668366052728347234368,1592571210780253739,43469,48800962,51591458,51717505,49694121,51482912,51661093,52990338,52645155,52825280,46668096,46773445,47787201,47427842,49883298,47335584,42420448,45266016,50766304,48417920,50599396,49627297,53744067,53842241,48867393,54013383,44281091,45194497,50445537,45596898].map unpackCycle)⟩
]
def catalog180 : List Entry := [
⟨20,1,1,29,8,([2041959551668366052728347234368,1566628685894,1322496,40338,46513410,49684898,42183745,53756130,43557026,51623426,52695490,48499937,51518945,51760352,51846467,46713185,47749476,47298912,52860259,47663393,48543040,37797984,44504257,53942853,52761888,40355971,40189088,49430912,44584228,53814660,49584515,53985571,50548101].map unpackCycle)⟩
]
def catalog181 : List Entry := [
⟨20,1,1,28,13,([2041959551668366052728347234368,49655986364478862609,1188975,52645,47486017,51808545,46449825,51586370,53000480,53787842,50645474,52577666,50596289,51610752,51721731,53887457,45618433,54008228,47431811,47782048,46319876,45500741,49684933,44150976,52668611,48835811,42576992,53685507,45551840,45600068,49552832,53946855].map unpackCycle)⟩
]
def catalog182 : List Entry := [
⟨20,1,2,28,9,([2041959551668366052728347234368,37423535404038,1511922,1163499,42090,51588608,51745985,45237408,49694155,51982690,46253280,48579872,52797536,46452065,42404992,49401152,52670659,47402211,52642180,46774434,48548166,44538149,53659905,52860386,43521282,50830786,49919425,53755172,54015298,43419873,50598209,47455361,50666916].map unpackCycle)⟩
]
def catalog183 : List Entry := [
⟨20,1,2,27,14,([2041959551668366052728347234368,1192159725013129871526,1290507,1490990,33189,53687425,47818945,49624289,51492097,43435169,47793346,46635361,46769347,53942661,52642117,53724483,53855618,53754404,51661184,46446916,45498661,44644514,43488512,52668707,49549602,52927746,45596931,49421408,52803808,50696642,48349312,50563424].map unpackCycle)⟩
]
def catalog184 : List Entry := [
⟨20,1,3,29,0,([2041959551668366052728347234368,1147372,1475790,1188402,52522,48792864,48547137,51487872,51586468,51625250,51790117,46451012,45659364,47529091,53908932,42385537,47790400,47387970,50666947,44249315,48499906,53947971,50695649,50580966,40938688,53692642,45596935,50398368,50966885,53846501,49885442,46189824,52595040,52696450].map unpackCycle)⟩
]
def catalog185 : List Entry := [
⟨20,1,3,27,10,([2041959551668366052728347234368,1604744805423648,1358083,1228178,1412238,51208,49890755,48679008,44644547,47401187,53941635,51620355,48575751,48318817,44353664,51723492,47435076,47748418,50758880,47498597,51780962,51644577,46209184,49365184,53686562,45286688,53975333,50646277,53853476,53887233,50827649,49556609,50704644].map unpackCycle)⟩
]
def catalog186 : List Entry := [
⟨20,1,3,26,15,([2041959551668366052728347234368,46750152265345540626513,1097297,1324480,1544198,34990,51845541,47749281,51524928,47498336,46702949,45656224,52601344,49463680,43200736,52862310,47818978,41042115,44584129,50575683,52734439,49662274,50405601,46645538,46415137,49915011,52705571,48352513,46288227,53889153,45566017,53940578].map unpackCycle)⟩
]
def catalog187 : List Entry := [
⟨20,1,4,27,6,([2041959551668366052728347234368,1596230888,1583147,1610341,1644558,1444167,46184,37989472,52531552,46516547,51755203,53846467,50445666,44248224,52570562,48417028,51983815,49531268,47823140,48805089,50464160,43419872,53723558,47531205,51685856,46696704,53810433,51662337,46416165,50734565,50842918,49481889,40258625,46631201].map unpackCycle)⟩
]
def catalog188 : List Entry := [
⟨20,1,4,26,11,([2041959551668366052728347234368,37233295241684077,1655818,1544467,1513874,1361098,44036,52641123,49884357,52694496,49596577,42436800,44544261,52863330,52666884,47367426,50510081,43207842,48312480,51812866,45616321,54015298,50640096,50677095,48614689,47812896,46708832,47654276,53873889,46377089,51514689,53943843,48581860].map unpackCycle)⟩
]
def catalog189 : List Entry := [
⟨20,1,5,26,7,([2041959551668366052728347234368,39777289359,1291372,1575115,1681423,1354317,1458408,42436,52736487,51792361,49496353,49617186,50826528,52706659,46353701,50481347,46516386,52514176,50958721,47715521,44572737,53910049,40324192,45716737,41263233,42572931,51745091,45266048,45550818,48416066,51620000,51657122,47528160,48805120].map unpackCycle)⟩
]
def catalog190 : List Entry := [
⟨20,1,5,25,12,([2041959551668366052728347234368,1739587419199967475,1260811,1446181,1165549,1682945,1063080,43110,45332801,48867553,49658145,42408097,47646913,48797987,46353537,52743590,43434176,53978434,53880357,53753379,47532389,47781188,50674850,47269216,51527840,46744834,45499618,52695522,49877347,46369920,50740448,49815648,50569603].map unpackCycle)⟩
]
def catalog191 : List Entry := [
⟨20,1,6,25,8,([2041959551668366052728347234368,1253407195719,1442889,1226272,1560067,1415682,1677870,1281608,43053,49498560,49526978,47645888,48535970,48408771,49885381,48613796,52737250,51975554,41240704,44111136,53906690,50766176,46638176,49817889,46415203,51679555,53788803,53822852,50732389,53882375,50611425,51519649,42577025,53658977].map unpackCycle)⟩
]
def catalog192 : List Entry := [
⟨20,1,6,24,13,([2041959551668366052728347234368,57142002001211047233,1197159,1674607,1316043,1446919,1360210,1672333,41038,39956608,46665824,50540803,49696195,50377056,52839843,47484224,48611584,51843552,54009092,50510146,52704580,45332772,48839937,53757254,49597765,53717282,53855525,43205857,45171873,52794786,49525953,47782977,49498274].map unpackCycle)⟩
]
def catalog193 : List Entry := [
⟨20,1,7,24,9,([2041959551668366052728347234368,50628120644200,1573289,1295760,1087813,1390596,1129638,1483107,1460531,50317,47825058,50763010,53818821,51562913,51590370,46310722,44575904,52774178,42514497,51977539,52899360,44550273,48449796,53939713,46446817,45717793,43499712,43134147,53715460,49651078,45485312,46415072,49680480,53973219].map unpackCycle)⟩
]
def catalog194 : List Entry := [
⟨20,1,7,23,14,([2041959551668366052728347234368,1785889007544797533766,1686632,1459463,1425455,1640999,1199433,1063525,1191021,39215,49827204,49692800,42445028,52927940,49463522,51512544,53710338,53845409,50646112,46416195,52874435,51979715,52801824,44642496,45566209,45267200,46309441,47662440,51714497,44117185,40282274,47367458,43435205].map unpackCycle)⟩
]
def catalog195 : List Entry := [
⟨20,2,0,29,9,([2041959551668366052728347234368,43417163085889,46664,38929,52996519,51822919,48680163,47258753,47292640,50611655,51748226,51688579,44217539,46698816,51559745,50448706,53811587,50740320,45486371,39198848,52823296,48382304,49433888,52571394,42413253,49564833,49827170,53548545,43174082,50645478,48863521,45267137,49662409].map unpackCycle)⟩
]
def catalog196 : List Entry := [
⟨20,2,0,28,14,([2041959551668366052728347234368,1704676089041228562609,34195,37099,46449888,51781120,49618176,48466240,52774311,47533281,38090848,52577472,45500704,51983491,51747137,52603394,51646850,52932867,53856708,40255617,49423555,50533763,43101249,53589186,50960865,45626625,48545953,47369506,49559909,42580130,49919426,43494661].map unpackCycle)⟩
]
def catalog197 : List Entry := [
⟨20,2,1,30,0,([2041959551668366052728347234368,1259081,45572,50280,47419681,46445697,43337859,49595716,51525922,53818628,47361152,48680229,43529312,47750466,51580224,51550529,49661386,52998304,50664931,48351393,48467328,53954915,48603298,49494273,50515137,53844033,45500641,50841792,50541026,49547488,52698466,45632768,53976450,53879303].map unpackCycle)⟩
]
def catalog198 : List Entry := [
⟨20,2,1,28,10,([2041959551668366052728347234368,1167138682452392,1067116,48363,50602,46773541,53843361,53720645,51546528,39007328,53622275,53744962,49461568,50843072,50964969,42477792,45197504,43591808,44338305,50564578,49548737,51985603,50704868,50729185,52568418,51661156,48836871,43206882,40312897,51779937,46220577,48612546,51848583].map unpackCycle)⟩
]
def catalog199 : List Entry := [
⟨20,2,1,27,15,([2041959551668366052728347234368,52259753412989062094405,1343823,47155,39433,53000384,44517570,52705570,48613762,48679203,48481573,52766115,52932900,51465505,41305250,49431810,40190017,51709152,45659459,46353732,44285125,53718211,46773475,46669057,46501984,49389696,47318176,49922465,50828641,50482432,50707717,53846437].map unpackCycle)⟩
]
def catalog200 : List Entry := [
⟨20,2,2,28,6,([2041959551668366052728347234368,1186415689,1219056,1474962,40257,52328,53677570,47729987,52642179,44571744,50466273,51714499,50595008,51757350,53844385,51779649,46773537,48864609,39201921,53784804,49911138,52797826,45588608,51625348,47332674,52929860,48678180,49461536,52729376,52994469,41494688,48305408,42547426,47528199].map unpackCycle)⟩
]
def catalog201 : List Entry := [
⟨20,2,2,27,11,([2041959551668366052728347234368,51337314872371689,1132718,1656044,37355,42195,44580096,49913984,52927840,40975520,48446848,49389793,47466688,51647776,42014881,48509121,51588161,47385985,53811713,43528321,46514338,53855621,50966818,47434085,47748418,53618210,50580932,50761955,45555011,52905289,52771107,48670851,51530147].map unpackCycle)⟩
]
def catalog202 : List Entry := [
⟨20,2,3,27,7,([2041959551668366052728347234368,47616332357,1389763,1318432,1344001,38510,52643,49922469,53821602,53679425,42577057,53777668,53887463,49628320,50700774,52930056,50572771,49682785,50476290,45232387,51981768,45650144,40177760,44106880,48375168,52771232,41231553,51677569,48833953,51591459,52825314,52872583,48351426,51846562].map unpackCycle)⟩
]
def catalog203 : List Entry := [
⟨20,2,3,26,12,([2041959551668366052728347234368,1773759178109977888,1675718,1550467,1575347,47464,45129,53752162,46276673,53888257,46382336,46309603,53981379,45334787,49663204,41241762,49597890,52673058,40942784,45287744,50711008,51559940,47754368,39011424,52987328,44606593,47335585,50677953,47716643,50645443,52860227,47654214,48575781].map unpackCycle)⟩
]
def catalog204 : List Entry := [
⟨20,2,4,26,8,([2041959551668366052728347234368,1530456968463,1508787,1362058,1121318,1409555,46630,51584,52806022,50539905,45232417,46407011,46768482,42119396,50834888,42025089,52704775,42501280,53788993,49910849,53810660,53679394,53720195,51562948,47364387,38059104,43198688,51688903,52772067,48810410,47267008,51485122,49875264,51711424].map unpackCycle)⟩
]
def catalog205 : List Entry := [
⟨20,2,4,25,13,([2041959551668366052728347234368,42950238707595496737,1409474,1651242,1188877,1091667,37360,51560,46637185,45232385,49655873,50734273,49355136,46316835,47824097,51454401,52930978,50611490,41176226,42378400,50645413,47654214,50699683,50679142,50968768,53679459,44289155,41044163,52899363,53000288,52672837,51558528,44188896].map unpackCycle)⟩
]
def catalog206 : List Entry := [
⟨20,2,5,25,9,([2041959551668366052728347234368,56401748099277,1323553,1292419,1119599,1517707,1674639,49157,43433,49819012,46219393,46675072,54010084,51622180,52827396,53877249,50666979,49466593,49558752,52710759,53689666,44645665,48867489,40214593,47368545,43173120,42407107,45160768,48448835,51976483,52905315,51459168,48679202,48547232].map unpackCycle)⟩
]
def catalog207 : List Entry := [
⟨20,2,5,24,14,([2041959551668366052728347234368,1665478760378863272133,1674247,1328432,1214698,1446155,1478225,38927,52398,50503908,49529221,46378144,51628325,41339041,46708963,52823552,52710786,52896134,45694208,45626625,44567810,49827170,51744194,53619906,48662816,51525952,53913030,47228032,51590465,51723395,53775553,49391745,44678438].map unpackCycle)⟩
]
def catalog208 : List Entry := [
⟨20,2,6,26,0,([2041959551668366052728347234368,1649184,1318373,1448019,1577419,1156141,1542372,41571,46254,47498500,51816740,47812930,47466624,46279938,41980000,50776552,52830658,47434022,45693218,51497122,46713027,51593281,51753253,48799104,43495584,50646471,48578945,48441571,44149985,50445632,53810529,45305056,49808576,53853381,49922209].map unpackCycle)⟩
]
def catalog209 : List Entry := [
⟨20,2,6,24,10,([2041959551668366052728347234368,1355256949711214,1638500,1094794,1548745,1449071,1645925,1350064,34867,33322,47419747,42051809,52698659,48480643,53722627,43626691,42338528,46514436,50464128,48836900,53912100,50679045,48872576,51760321,50408929,48798049,45696288,43435169,47528096,48679202,47359298,49629376,52926626,49457346].map unpackCycle)⟩
]
def catalog210 : List Entry := [
⟨20,2,6,23,15,([2041959551668366052728347234368,43774127332225840617962,1089966,1179949,1578187,1124584,1094131,1183177,35378,33354,52907334,48578754,48444740,48516288,53655778,44144929,53921097,40248385,47730018,53625123,49583490,51693989,50443489,47234208,51497121,45260929,49877347,46385411,46416100,51790308,49562976,42319072,51621248].map unpackCycle)⟩
]
def catalog211 : List Entry := [
⟨20,2,7,24,6,([2041959551668366052728347234368,1389495557,1507718,1392147,1164658,1095751,1187400,1064131,1119600,34412,42538,50370880,44570785,51415232,45304097,49912225,52992288,47532192,45164672,42412256,47748419,51844514,50776453,53955045,52574498,51656135,53910914,53785124,49663234,53718467,46506211,49582435,43528323,50576643,50606564].map unpackCycle)⟩
]
def catalog212 : List Entry := [
⟨20,2,7,23,11,([2041959551668366052728347234368,48843762995332302,1640997,1482768,1390735,1543538,1222145,1678410,1481088,50450,38406,49498533,39931040,43199650,48863557,49681666,52741315,47818114,50969954,53753921,50744680,46415139,49810689,49520768,46285153,43335904,45660452,52895072,51792192,48284768,47648065,41235585,41337987,52675908].map unpackCycle)⟩
]
def catalog213 : List Entry := [
⟨20,3,0,29,6,([2041959551668366052728347234368,1410575365,36048,41553,35433,51746978,45270209,39426113,51811617,54007265,48410881,52803845,46517377,50700705,50598242,53886307,49565090,51775744,48864515,44678370,52828610,51848579,48677252,46384256,52898345,49814976,50637284,50665760,52641059,40279136,44634336,44475523,52923808,47783236].map unpackCycle)⟩
]
def catalog214 : List Entry := [
⟨20,3,0,28,11,([2041959551668366052728347234368,50948330227182048,36043,52748,38191,49914241,49563011,46640386,49885543,49426658,50829701,46448896,50706695,45686913,42118275,45653088,48483682,52573408,50470208,43109504,51679680,40372384,52990275,50776515,51582371,50677921,47499458,53651746,51816513,48416065,53786817,47814945,47664454].map unpackCycle)⟩
]
def catalog215 : List Entry := [
⟨20,3,1,28,7,([2041959551668366052728347234368,42422322216,1448403,51205,46218,44035,48382208,50831488,49415360,51518784,43135200,47459712,52705636,51661955,45658370,52827395,52933131,46438753,50442305,53853411,50506978,51629574,49627553,43562209,51977669,47662403,53922113,48826529,48548034,49490371,43324611,47402306,53978533,53777890].map unpackCycle)⟩
]
def catalog216 : List Entry := [
⟨20,3,1,27,12,([2041959551668366052728347234368,1343323295398304833,1679876,39311,48650,46664,50761186,50509123,50377856,47497408,47432038,47825282,38869088,44256546,44210464,52734406,44647617,51727849,44284196,49325440,52514016,51559680,53955051,52575459,46732643,53649859,51514626,48410978,53875041,48612612,48804065,46406785,51621121].map unpackCycle)⟩
]
def catalog217 : List Entry := [
⟨20,3,2,27,8,([2041959551668366052728347234368,1283190172073,1290340,1263886,48499,33318,43047,47230176,45352224,51981505,48802945,53587329,48611712,50824352,49529088,52543616,44637280,51792327,52579554,51813636,49886660,44222756,47730052,50540802,46317858,43400451,48865701,49628421,49588675,39961762,53647842,47814979,51681698,48549186].map unpackCycle)⟩
]
def catalog218 : List Entry := [
⟨20,3,2,26,13,([2041959551668366052728347234368,54624550801340670378,1218578,1526855,48296,33994,51633,49433761,47823937,48446689,43486337,50841953,49661056,51596673,53720259,45721894,52743428,50546916,51622082,44602660,51843488,45499655,41006240,47717698,48670085,42320034,50664800,50608482,46664994,43460704,48318784,46254336,48836867].map unpackCycle)⟩
]
def catalog219 : List Entry := [
⟨20,3,3,26,9,([2041959551668366052728347234368,54062099208804,1125833,1377767,1414528,39954,52301,43215,46513314,46648481,49550786,50832709,49387680,49878308,42476738,51687938,44124448,43621441,46347555,42354880,51780966,50711940,50371008,47720544,50964935,51980416,51759530,53594561,45369473,48664931,48865508,51847299,51809505,47432961].map unpackCycle)⟩
]
def catalog220 : List Entry := [
⟨20,3,3,25,14,([2041959551668366052728347234368,1602741679791665094895,1592612,1448359,1556739,46414,50354,37217,49909985,53845313,48483489,40482881,50679201,46311713,49696005,49617058,47366370,45301029,49562948,49876288,42026208,41492611,52797892,51814788,48837760,52738242,48801187,51593632,50742626,46212288,45500611,45622368,50442528].map unpackCycle)⟩
]
def catalog221 : List Entry := [
⟨20,3,4,27,0,([2041959551668366052728347234368,1425731,1192529,1094926,1547337,49765,38926,33994,50416897,46669889,53625057,49820801,43522209,51646817,50442496,53882115,45726981,46647559,46349666,51779042,46436576,49428832,38091872,52563488,52636899,51759431,47434947,48482595,51727654,48837826,52602178,47823010,51689893,43428000,47757632].map unpackCycle)⟩
]
def catalog222 : List Entry := [
⟨20,3,4,25,10,([2041959551668366052728347234368,1458417518845299,1311203,1198281,1678860,1443023,43584,49506,36977,52839650,52997511,46254432,48833922,52703429,46312708,47791462,45565123,51424384,43550912,48514374,50548160,41040032,47429728,48565473,43490562,43103297,53558529,50449889,43332869,53913096,47332513,44584065,50763076,53820933].map unpackCycle)⟩
]
def catalog223 : List Entry := [
⟨20,3,4,24,15,([2041959551668366052728347234368,58276989163285533243430,1056266,1324140,1542314,1153040,41553,44068,52685,51816896,47236224,51712418,48799142,51790249,51558627,48373059,43468931,50706692,53823780,44337377,43198529,43517184,50963842,42183874,53742946,52797927,45596933,49496225,49907072,45488288,52608096,53886531,53692805].map unpackCycle)⟩
]
def catalog224 : List Entry := [
⟨20,3,5,25,6,([2041959551668366052728347234368,1349529707,1583279,1127470,1678916,1125585,1457481,33189,47715,50313,48797060,45658340,51655015,51820771,51722592,51980513,50574660,42089698,44151936,44240001,45721665,52804704,50697664,49887488,43594944,53913030,52704771,43203843,52642053,49367425,42570945,40255650,46775586,50416929,54011041].map unpackCycle)⟩
]
def catalog225 : List Entry := [
⟨20,3,5,24,11,([2041959551668366052728347234368,52967882388704458,1575305,1291346,1414723,1396128,1425676,42127,47655,38502,53583330,45599970,46681447,46761184,45567264,49814656,49552707,40349792,52925952,51589280,46705924,46738561,50764129,48447619,50663843,48384194,42050753,44507201,51814562,52734504,47515937,51688609,48679237,51984677].map unpackCycle)⟩
]
def catalog226 : List Entry := [
⟨20,3,6,24,7,([2041959551668366052728347234368,51979592064,1119815,1511978,1246345,1158642,1513481,1608065,41136,46314,44646,51780000,52992096,51824837,47360194,49496453,41466016,45655201,49399040,45272384,48613504,52833802,52895074,47653220,47499521,48870659,48308449,42447076,46285027,53880295,43100225,53612034,53973313,50629089,54017353].map unpackCycle)⟩
]
def catalog227 : List Entry := [
⟨20,3,6,23,12,([2041959551668366052728347234368,1235570845022493969,1518707,1638543,1678405,1358095,1611110,1379794,49165,48513,33059,49399232,51624096,44512480,46217408,45330688,48368865,52673731,50565379,47334787,47754630,46744869,51712289,53880388,50646372,52634949,52696258,49662373,40485025,45364546,49630626,44572737,50416897,53985633].map unpackCycle)⟩
]
def catalog228 : List Entry := [
⟨20,3,7,23,8,([2041959551668366052728347234368,1690578230354,1575947,1264780,1515757,1516883,1541196,1392899,1231273,33092,50530,39953,44516514,47753410,50768354,51647809,52764102,48350498,53654786,51779012,48273568,52899008,45269187,50633121,47809792,43103361,46681441,50580768,52739588,49423744,53987688,53879363,42446052,41299075,49531267].map unpackCycle)⟩
]
def catalog229 : List Entry := [
⟨20,3,7,22,13,([2041959551668366052728347234368,49113201484772117744,1460299,1325377,1296817,1191982,1316363,1120307,1057905,48332,36192,41186,45658177,51655170,51556577,52995459,46763264,44611746,43072673,48313504,48829635,44215427,50443393,49658273,45725990,52796870,41340096,50767174,53753159,44539008,52761088,53789156,52739332,52940296].map unpackCycle)⟩
]
def joined0 : List Entry := catalog1++catalog2
def joined1 : List Entry := catalog0++joined0
def joined2 : List Entry := catalog3++catalog4
def joined3 : List Entry := catalog5++catalog6
def joined4 : List Entry := joined2++joined3
def joined5 : List Entry := joined1++joined4
def joined6 : List Entry := catalog8++catalog9
def joined7 : List Entry := catalog7++joined6
def joined8 : List Entry := catalog10++catalog11
def joined9 : List Entry := catalog12++catalog13
def joined10 : List Entry := joined8++joined9
def joined11 : List Entry := joined7++joined10
def joined12 : List Entry := joined5++joined11
def joined13 : List Entry := catalog15++catalog16
def joined14 : List Entry := catalog14++joined13
def joined15 : List Entry := catalog17++catalog18
def joined16 : List Entry := catalog19++catalog20
def joined17 : List Entry := joined15++joined16
def joined18 : List Entry := joined14++joined17
def joined19 : List Entry := catalog22++catalog23
def joined20 : List Entry := catalog21++joined19
def joined21 : List Entry := catalog24++catalog25
def joined22 : List Entry := catalog26++catalog27
def joined23 : List Entry := joined21++joined22
def joined24 : List Entry := joined20++joined23
def joined25 : List Entry := joined18++joined24
def joined26 : List Entry := joined12++joined25
def joined27 : List Entry := catalog29++catalog30
def joined28 : List Entry := catalog28++joined27
def joined29 : List Entry := catalog31++catalog32
def joined30 : List Entry := catalog33++catalog34
def joined31 : List Entry := joined29++joined30
def joined32 : List Entry := joined28++joined31
def joined33 : List Entry := catalog36++catalog37
def joined34 : List Entry := catalog35++joined33
def joined35 : List Entry := catalog38++catalog39
def joined36 : List Entry := catalog40++catalog41
def joined37 : List Entry := joined35++joined36
def joined38 : List Entry := joined34++joined37
def joined39 : List Entry := joined32++joined38
def joined40 : List Entry := catalog43++catalog44
def joined41 : List Entry := catalog42++joined40
def joined42 : List Entry := catalog45++catalog46
def joined43 : List Entry := catalog47++catalog48
def joined44 : List Entry := joined42++joined43
def joined45 : List Entry := joined41++joined44
def joined46 : List Entry := catalog49++catalog50
def joined47 : List Entry := catalog51++catalog52
def joined48 : List Entry := joined46++joined47
def joined49 : List Entry := catalog53++catalog54
def joined50 : List Entry := catalog55++catalog56
def joined51 : List Entry := joined49++joined50
def joined52 : List Entry := joined48++joined51
def joined53 : List Entry := joined45++joined52
def joined54 : List Entry := joined39++joined53
def joined55 : List Entry := joined26++joined54
def joined56 : List Entry := catalog58++catalog59
def joined57 : List Entry := catalog57++joined56
def joined58 : List Entry := catalog60++catalog61
def joined59 : List Entry := catalog62++catalog63
def joined60 : List Entry := joined58++joined59
def joined61 : List Entry := joined57++joined60
def joined62 : List Entry := catalog65++catalog66
def joined63 : List Entry := catalog64++joined62
def joined64 : List Entry := catalog67++catalog68
def joined65 : List Entry := catalog69++catalog70
def joined66 : List Entry := joined64++joined65
def joined67 : List Entry := joined63++joined66
def joined68 : List Entry := joined61++joined67
def joined69 : List Entry := catalog72++catalog73
def joined70 : List Entry := catalog71++joined69
def joined71 : List Entry := catalog74++catalog75
def joined72 : List Entry := catalog76++catalog77
def joined73 : List Entry := joined71++joined72
def joined74 : List Entry := joined70++joined73
def joined75 : List Entry := catalog78++catalog79
def joined76 : List Entry := catalog80++catalog81
def joined77 : List Entry := joined75++joined76
def joined78 : List Entry := catalog82++catalog83
def joined79 : List Entry := catalog84++catalog85
def joined80 : List Entry := joined78++joined79
def joined81 : List Entry := joined77++joined80
def joined82 : List Entry := joined74++joined81
def joined83 : List Entry := joined68++joined82
def joined84 : List Entry := catalog87++catalog88
def joined85 : List Entry := catalog86++joined84
def joined86 : List Entry := catalog89++catalog90
def joined87 : List Entry := catalog91++catalog92
def joined88 : List Entry := joined86++joined87
def joined89 : List Entry := joined85++joined88
def joined90 : List Entry := catalog94++catalog95
def joined91 : List Entry := catalog93++joined90
def joined92 : List Entry := catalog96++catalog97
def joined93 : List Entry := catalog98++catalog99
def joined94 : List Entry := joined92++joined93
def joined95 : List Entry := joined91++joined94
def joined96 : List Entry := joined89++joined95
def joined97 : List Entry := catalog101++catalog102
def joined98 : List Entry := catalog100++joined97
def joined99 : List Entry := catalog103++catalog104
def joined100 : List Entry := catalog105++catalog106
def joined101 : List Entry := joined99++joined100
def joined102 : List Entry := joined98++joined101
def joined103 : List Entry := catalog107++catalog108
def joined104 : List Entry := catalog109++catalog110
def joined105 : List Entry := joined103++joined104
def joined106 : List Entry := catalog111++catalog112
def joined107 : List Entry := catalog113++catalog114
def joined108 : List Entry := joined106++joined107
def joined109 : List Entry := joined105++joined108
def joined110 : List Entry := joined102++joined109
def joined111 : List Entry := joined96++joined110
def joined112 : List Entry := joined83++joined111
def joined113 : List Entry := joined55++joined112
def joined114 : List Entry := catalog116++catalog117
def joined115 : List Entry := catalog115++joined114
def joined116 : List Entry := catalog118++catalog119
def joined117 : List Entry := catalog120++catalog121
def joined118 : List Entry := joined116++joined117
def joined119 : List Entry := joined115++joined118
def joined120 : List Entry := catalog123++catalog124
def joined121 : List Entry := catalog122++joined120
def joined122 : List Entry := catalog125++catalog126
def joined123 : List Entry := catalog127++catalog128
def joined124 : List Entry := joined122++joined123
def joined125 : List Entry := joined121++joined124
def joined126 : List Entry := joined119++joined125
def joined127 : List Entry := catalog130++catalog131
def joined128 : List Entry := catalog129++joined127
def joined129 : List Entry := catalog132++catalog133
def joined130 : List Entry := catalog134++catalog135
def joined131 : List Entry := joined129++joined130
def joined132 : List Entry := joined128++joined131
def joined133 : List Entry := catalog137++catalog138
def joined134 : List Entry := catalog136++joined133
def joined135 : List Entry := catalog139++catalog140
def joined136 : List Entry := catalog141++catalog142
def joined137 : List Entry := joined135++joined136
def joined138 : List Entry := joined134++joined137
def joined139 : List Entry := joined132++joined138
def joined140 : List Entry := joined126++joined139
def joined141 : List Entry := catalog144++catalog145
def joined142 : List Entry := catalog143++joined141
def joined143 : List Entry := catalog146++catalog147
def joined144 : List Entry := catalog148++catalog149
def joined145 : List Entry := joined143++joined144
def joined146 : List Entry := joined142++joined145
def joined147 : List Entry := catalog151++catalog152
def joined148 : List Entry := catalog150++joined147
def joined149 : List Entry := catalog153++catalog154
def joined150 : List Entry := catalog155++catalog156
def joined151 : List Entry := joined149++joined150
def joined152 : List Entry := joined148++joined151
def joined153 : List Entry := joined146++joined152
def joined154 : List Entry := catalog158++catalog159
def joined155 : List Entry := catalog157++joined154
def joined156 : List Entry := catalog160++catalog161
def joined157 : List Entry := catalog162++catalog163
def joined158 : List Entry := joined156++joined157
def joined159 : List Entry := joined155++joined158
def joined160 : List Entry := catalog164++catalog165
def joined161 : List Entry := catalog166++catalog167
def joined162 : List Entry := joined160++joined161
def joined163 : List Entry := catalog168++catalog169
def joined164 : List Entry := catalog170++catalog171
def joined165 : List Entry := joined163++joined164
def joined166 : List Entry := joined162++joined165
def joined167 : List Entry := joined159++joined166
def joined168 : List Entry := joined153++joined167
def joined169 : List Entry := joined140++joined168
def joined170 : List Entry := catalog173++catalog174
def joined171 : List Entry := catalog172++joined170
def joined172 : List Entry := catalog175++catalog176
def joined173 : List Entry := catalog177++catalog178
def joined174 : List Entry := joined172++joined173
def joined175 : List Entry := joined171++joined174
def joined176 : List Entry := catalog180++catalog181
def joined177 : List Entry := catalog179++joined176
def joined178 : List Entry := catalog182++catalog183
def joined179 : List Entry := catalog184++catalog185
def joined180 : List Entry := joined178++joined179
def joined181 : List Entry := joined177++joined180
def joined182 : List Entry := joined175++joined181
def joined183 : List Entry := catalog187++catalog188
def joined184 : List Entry := catalog186++joined183
def joined185 : List Entry := catalog189++catalog190
def joined186 : List Entry := catalog191++catalog192
def joined187 : List Entry := joined185++joined186
def joined188 : List Entry := joined184++joined187
def joined189 : List Entry := catalog193++catalog194
def joined190 : List Entry := catalog195++catalog196
def joined191 : List Entry := joined189++joined190
def joined192 : List Entry := catalog197++catalog198
def joined193 : List Entry := catalog199++catalog200
def joined194 : List Entry := joined192++joined193
def joined195 : List Entry := joined191++joined194
def joined196 : List Entry := joined188++joined195
def joined197 : List Entry := joined182++joined196
def joined198 : List Entry := catalog202++catalog203
def joined199 : List Entry := catalog201++joined198
def joined200 : List Entry := catalog204++catalog205
def joined201 : List Entry := catalog206++catalog207
def joined202 : List Entry := joined200++joined201
def joined203 : List Entry := joined199++joined202
def joined204 : List Entry := catalog209++catalog210
def joined205 : List Entry := catalog208++joined204
def joined206 : List Entry := catalog211++catalog212
def joined207 : List Entry := catalog213++catalog214
def joined208 : List Entry := joined206++joined207
def joined209 : List Entry := joined205++joined208
def joined210 : List Entry := joined203++joined209
def joined211 : List Entry := catalog216++catalog217
def joined212 : List Entry := catalog215++joined211
def joined213 : List Entry := catalog218++catalog219
def joined214 : List Entry := catalog220++catalog221
def joined215 : List Entry := joined213++joined214
def joined216 : List Entry := joined212++joined215
def joined217 : List Entry := catalog222++catalog223
def joined218 : List Entry := catalog224++catalog225
def joined219 : List Entry := joined217++joined218
def joined220 : List Entry := catalog226++catalog227
def joined221 : List Entry := catalog228++catalog229
def joined222 : List Entry := joined220++joined221
def joined223 : List Entry := joined219++joined222
def joined224 : List Entry := joined216++joined223
def joined225 : List Entry := joined210++joined224
def joined226 : List Entry := joined197++joined225
def joined227 : List Entry := joined169++joined226
def joined228 : List Entry := joined113++joined227
def catalog : List Entry := joined228
lemma append_checked (as bs : List Entry) (ha : as.all checkEntry=true)
    (hb : bs.all checkEntry=true) : (as++bs).all checkEntry=true := by
  rw [List.all_append,ha,hb]
  rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 200000000 in
lemma catalog_ok : catalog.all checkEntry=true ∧ coverCheck catalog=true := by
  have verified0 : catalog0.all checkEntry=true := by decide +kernel
  have verified1 : catalog1.all checkEntry=true := by decide +kernel
  have verified2 : catalog2.all checkEntry=true := by decide +kernel
  have verified3 : catalog3.all checkEntry=true := by decide +kernel
  have verified4 : catalog4.all checkEntry=true := by decide +kernel
  have verified5 : catalog5.all checkEntry=true := by decide +kernel
  have verified6 : catalog6.all checkEntry=true := by decide +kernel
  have verified7 : catalog7.all checkEntry=true := by decide +kernel
  have verified8 : catalog8.all checkEntry=true := by decide +kernel
  have verified9 : catalog9.all checkEntry=true := by decide +kernel
  have verified10 : catalog10.all checkEntry=true := by decide +kernel
  have verified11 : catalog11.all checkEntry=true := by decide +kernel
  have verified12 : catalog12.all checkEntry=true := by decide +kernel
  have verified13 : catalog13.all checkEntry=true := by decide +kernel
  have verified14 : catalog14.all checkEntry=true := by decide +kernel
  have verified15 : catalog15.all checkEntry=true := by decide +kernel
  have verified16 : catalog16.all checkEntry=true := by decide +kernel
  have verified17 : catalog17.all checkEntry=true := by decide +kernel
  have verified18 : catalog18.all checkEntry=true := by decide +kernel
  have verified19 : catalog19.all checkEntry=true := by decide +kernel
  have verified20 : catalog20.all checkEntry=true := by decide +kernel
  have verified21 : catalog21.all checkEntry=true := by decide +kernel
  have verified22 : catalog22.all checkEntry=true := by decide +kernel
  have verified23 : catalog23.all checkEntry=true := by decide +kernel
  have verified24 : catalog24.all checkEntry=true := by decide +kernel
  have verified25 : catalog25.all checkEntry=true := by decide +kernel
  have verified26 : catalog26.all checkEntry=true := by decide +kernel
  have verified27 : catalog27.all checkEntry=true := by decide +kernel
  have verified28 : catalog28.all checkEntry=true := by decide +kernel
  have verified29 : catalog29.all checkEntry=true := by decide +kernel
  have verified30 : catalog30.all checkEntry=true := by decide +kernel
  have verified31 : catalog31.all checkEntry=true := by decide +kernel
  have verified32 : catalog32.all checkEntry=true := by decide +kernel
  have verified33 : catalog33.all checkEntry=true := by decide +kernel
  have verified34 : catalog34.all checkEntry=true := by decide +kernel
  have verified35 : catalog35.all checkEntry=true := by decide +kernel
  have verified36 : catalog36.all checkEntry=true := by decide +kernel
  have verified37 : catalog37.all checkEntry=true := by decide +kernel
  have verified38 : catalog38.all checkEntry=true := by decide +kernel
  have verified39 : catalog39.all checkEntry=true := by decide +kernel
  have verified40 : catalog40.all checkEntry=true := by decide +kernel
  have verified41 : catalog41.all checkEntry=true := by decide +kernel
  have verified42 : catalog42.all checkEntry=true := by decide +kernel
  have verified43 : catalog43.all checkEntry=true := by decide +kernel
  have verified44 : catalog44.all checkEntry=true := by decide +kernel
  have verified45 : catalog45.all checkEntry=true := by decide +kernel
  have verified46 : catalog46.all checkEntry=true := by decide +kernel
  have verified47 : catalog47.all checkEntry=true := by decide +kernel
  have verified48 : catalog48.all checkEntry=true := by decide +kernel
  have verified49 : catalog49.all checkEntry=true := by decide +kernel
  have verified50 : catalog50.all checkEntry=true := by decide +kernel
  have verified51 : catalog51.all checkEntry=true := by decide +kernel
  have verified52 : catalog52.all checkEntry=true := by decide +kernel
  have verified53 : catalog53.all checkEntry=true := by decide +kernel
  have verified54 : catalog54.all checkEntry=true := by decide +kernel
  have verified55 : catalog55.all checkEntry=true := by decide +kernel
  have verified56 : catalog56.all checkEntry=true := by decide +kernel
  have verified57 : catalog57.all checkEntry=true := by decide +kernel
  have verified58 : catalog58.all checkEntry=true := by decide +kernel
  have verified59 : catalog59.all checkEntry=true := by decide +kernel
  have verified60 : catalog60.all checkEntry=true := by decide +kernel
  have verified61 : catalog61.all checkEntry=true := by decide +kernel
  have verified62 : catalog62.all checkEntry=true := by decide +kernel
  have verified63 : catalog63.all checkEntry=true := by decide +kernel
  have verified64 : catalog64.all checkEntry=true := by decide +kernel
  have verified65 : catalog65.all checkEntry=true := by decide +kernel
  have verified66 : catalog66.all checkEntry=true := by decide +kernel
  have verified67 : catalog67.all checkEntry=true := by decide +kernel
  have verified68 : catalog68.all checkEntry=true := by decide +kernel
  have verified69 : catalog69.all checkEntry=true := by decide +kernel
  have verified70 : catalog70.all checkEntry=true := by decide +kernel
  have verified71 : catalog71.all checkEntry=true := by decide +kernel
  have verified72 : catalog72.all checkEntry=true := by decide +kernel
  have verified73 : catalog73.all checkEntry=true := by decide +kernel
  have verified74 : catalog74.all checkEntry=true := by decide +kernel
  have verified75 : catalog75.all checkEntry=true := by decide +kernel
  have verified76 : catalog76.all checkEntry=true := by decide +kernel
  have verified77 : catalog77.all checkEntry=true := by decide +kernel
  have verified78 : catalog78.all checkEntry=true := by decide +kernel
  have verified79 : catalog79.all checkEntry=true := by decide +kernel
  have verified80 : catalog80.all checkEntry=true := by decide +kernel
  have verified81 : catalog81.all checkEntry=true := by decide +kernel
  have verified82 : catalog82.all checkEntry=true := by decide +kernel
  have verified83 : catalog83.all checkEntry=true := by decide +kernel
  have verified84 : catalog84.all checkEntry=true := by decide +kernel
  have verified85 : catalog85.all checkEntry=true := by decide +kernel
  have verified86 : catalog86.all checkEntry=true := by decide +kernel
  have verified87 : catalog87.all checkEntry=true := by decide +kernel
  have verified88 : catalog88.all checkEntry=true := by decide +kernel
  have verified89 : catalog89.all checkEntry=true := by decide +kernel
  have verified90 : catalog90.all checkEntry=true := by decide +kernel
  have verified91 : catalog91.all checkEntry=true := by decide +kernel
  have verified92 : catalog92.all checkEntry=true := by decide +kernel
  have verified93 : catalog93.all checkEntry=true := by decide +kernel
  have verified94 : catalog94.all checkEntry=true := by decide +kernel
  have verified95 : catalog95.all checkEntry=true := by decide +kernel
  have verified96 : catalog96.all checkEntry=true := by decide +kernel
  have verified97 : catalog97.all checkEntry=true := by decide +kernel
  have verified98 : catalog98.all checkEntry=true := by decide +kernel
  have verified99 : catalog99.all checkEntry=true := by decide +kernel
  have verified100 : catalog100.all checkEntry=true := by decide +kernel
  have verified101 : catalog101.all checkEntry=true := by decide +kernel
  have verified102 : catalog102.all checkEntry=true := by decide +kernel
  have verified103 : catalog103.all checkEntry=true := by decide +kernel
  have verified104 : catalog104.all checkEntry=true := by decide +kernel
  have verified105 : catalog105.all checkEntry=true := by decide +kernel
  have verified106 : catalog106.all checkEntry=true := by decide +kernel
  have verified107 : catalog107.all checkEntry=true := by decide +kernel
  have verified108 : catalog108.all checkEntry=true := by decide +kernel
  have verified109 : catalog109.all checkEntry=true := by decide +kernel
  have verified110 : catalog110.all checkEntry=true := by decide +kernel
  have verified111 : catalog111.all checkEntry=true := by decide +kernel
  have verified112 : catalog112.all checkEntry=true := by decide +kernel
  have verified113 : catalog113.all checkEntry=true := by decide +kernel
  have verified114 : catalog114.all checkEntry=true := by decide +kernel
  have verified115 : catalog115.all checkEntry=true := by decide +kernel
  have verified116 : catalog116.all checkEntry=true := by decide +kernel
  have verified117 : catalog117.all checkEntry=true := by decide +kernel
  have verified118 : catalog118.all checkEntry=true := by decide +kernel
  have verified119 : catalog119.all checkEntry=true := by decide +kernel
  have verified120 : catalog120.all checkEntry=true := by decide +kernel
  have verified121 : catalog121.all checkEntry=true := by decide +kernel
  have verified122 : catalog122.all checkEntry=true := by decide +kernel
  have verified123 : catalog123.all checkEntry=true := by decide +kernel
  have verified124 : catalog124.all checkEntry=true := by decide +kernel
  have verified125 : catalog125.all checkEntry=true := by decide +kernel
  have verified126 : catalog126.all checkEntry=true := by decide +kernel
  have verified127 : catalog127.all checkEntry=true := by decide +kernel
  have verified128 : catalog128.all checkEntry=true := by decide +kernel
  have verified129 : catalog129.all checkEntry=true := by decide +kernel
  have verified130 : catalog130.all checkEntry=true := by decide +kernel
  have verified131 : catalog131.all checkEntry=true := by decide +kernel
  have verified132 : catalog132.all checkEntry=true := by decide +kernel
  have verified133 : catalog133.all checkEntry=true := by decide +kernel
  have verified134 : catalog134.all checkEntry=true := by decide +kernel
  have verified135 : catalog135.all checkEntry=true := by decide +kernel
  have verified136 : catalog136.all checkEntry=true := by decide +kernel
  have verified137 : catalog137.all checkEntry=true := by decide +kernel
  have verified138 : catalog138.all checkEntry=true := by decide +kernel
  have verified139 : catalog139.all checkEntry=true := by decide +kernel
  have verified140 : catalog140.all checkEntry=true := by decide +kernel
  have verified141 : catalog141.all checkEntry=true := by decide +kernel
  have verified142 : catalog142.all checkEntry=true := by decide +kernel
  have verified143 : catalog143.all checkEntry=true := by decide +kernel
  have verified144 : catalog144.all checkEntry=true := by decide +kernel
  have verified145 : catalog145.all checkEntry=true := by decide +kernel
  have verified146 : catalog146.all checkEntry=true := by decide +kernel
  have verified147 : catalog147.all checkEntry=true := by decide +kernel
  have verified148 : catalog148.all checkEntry=true := by decide +kernel
  have verified149 : catalog149.all checkEntry=true := by decide +kernel
  have verified150 : catalog150.all checkEntry=true := by decide +kernel
  have verified151 : catalog151.all checkEntry=true := by decide +kernel
  have verified152 : catalog152.all checkEntry=true := by decide +kernel
  have verified153 : catalog153.all checkEntry=true := by decide +kernel
  have verified154 : catalog154.all checkEntry=true := by decide +kernel
  have verified155 : catalog155.all checkEntry=true := by decide +kernel
  have verified156 : catalog156.all checkEntry=true := by decide +kernel
  have verified157 : catalog157.all checkEntry=true := by decide +kernel
  have verified158 : catalog158.all checkEntry=true := by decide +kernel
  have verified159 : catalog159.all checkEntry=true := by decide +kernel
  have verified160 : catalog160.all checkEntry=true := by decide +kernel
  have verified161 : catalog161.all checkEntry=true := by decide +kernel
  have verified162 : catalog162.all checkEntry=true := by decide +kernel
  have verified163 : catalog163.all checkEntry=true := by decide +kernel
  have verified164 : catalog164.all checkEntry=true := by decide +kernel
  have verified165 : catalog165.all checkEntry=true := by decide +kernel
  have verified166 : catalog166.all checkEntry=true := by decide +kernel
  have verified167 : catalog167.all checkEntry=true := by decide +kernel
  have verified168 : catalog168.all checkEntry=true := by decide +kernel
  have verified169 : catalog169.all checkEntry=true := by decide +kernel
  have verified170 : catalog170.all checkEntry=true := by decide +kernel
  have verified171 : catalog171.all checkEntry=true := by decide +kernel
  have verified172 : catalog172.all checkEntry=true := by decide +kernel
  have verified173 : catalog173.all checkEntry=true := by decide +kernel
  have verified174 : catalog174.all checkEntry=true := by decide +kernel
  have verified175 : catalog175.all checkEntry=true := by decide +kernel
  have verified176 : catalog176.all checkEntry=true := by decide +kernel
  have verified177 : catalog177.all checkEntry=true := by decide +kernel
  have verified178 : catalog178.all checkEntry=true := by decide +kernel
  have verified179 : catalog179.all checkEntry=true := by decide +kernel
  have verified180 : catalog180.all checkEntry=true := by decide +kernel
  have verified181 : catalog181.all checkEntry=true := by decide +kernel
  have verified182 : catalog182.all checkEntry=true := by decide +kernel
  have verified183 : catalog183.all checkEntry=true := by decide +kernel
  have verified184 : catalog184.all checkEntry=true := by decide +kernel
  have verified185 : catalog185.all checkEntry=true := by decide +kernel
  have verified186 : catalog186.all checkEntry=true := by decide +kernel
  have verified187 : catalog187.all checkEntry=true := by decide +kernel
  have verified188 : catalog188.all checkEntry=true := by decide +kernel
  have verified189 : catalog189.all checkEntry=true := by decide +kernel
  have verified190 : catalog190.all checkEntry=true := by decide +kernel
  have verified191 : catalog191.all checkEntry=true := by decide +kernel
  have verified192 : catalog192.all checkEntry=true := by decide +kernel
  have verified193 : catalog193.all checkEntry=true := by decide +kernel
  have verified194 : catalog194.all checkEntry=true := by decide +kernel
  have verified195 : catalog195.all checkEntry=true := by decide +kernel
  have verified196 : catalog196.all checkEntry=true := by decide +kernel
  have verified197 : catalog197.all checkEntry=true := by decide +kernel
  have verified198 : catalog198.all checkEntry=true := by decide +kernel
  have verified199 : catalog199.all checkEntry=true := by decide +kernel
  have verified200 : catalog200.all checkEntry=true := by decide +kernel
  have verified201 : catalog201.all checkEntry=true := by decide +kernel
  have verified202 : catalog202.all checkEntry=true := by decide +kernel
  have verified203 : catalog203.all checkEntry=true := by decide +kernel
  have verified204 : catalog204.all checkEntry=true := by decide +kernel
  have verified205 : catalog205.all checkEntry=true := by decide +kernel
  have verified206 : catalog206.all checkEntry=true := by decide +kernel
  have verified207 : catalog207.all checkEntry=true := by decide +kernel
  have verified208 : catalog208.all checkEntry=true := by decide +kernel
  have verified209 : catalog209.all checkEntry=true := by decide +kernel
  have verified210 : catalog210.all checkEntry=true := by decide +kernel
  have verified211 : catalog211.all checkEntry=true := by decide +kernel
  have verified212 : catalog212.all checkEntry=true := by decide +kernel
  have verified213 : catalog213.all checkEntry=true := by decide +kernel
  have verified214 : catalog214.all checkEntry=true := by decide +kernel
  have verified215 : catalog215.all checkEntry=true := by decide +kernel
  have verified216 : catalog216.all checkEntry=true := by decide +kernel
  have verified217 : catalog217.all checkEntry=true := by decide +kernel
  have verified218 : catalog218.all checkEntry=true := by decide +kernel
  have verified219 : catalog219.all checkEntry=true := by decide +kernel
  have verified220 : catalog220.all checkEntry=true := by decide +kernel
  have verified221 : catalog221.all checkEntry=true := by decide +kernel
  have verified222 : catalog222.all checkEntry=true := by decide +kernel
  have verified223 : catalog223.all checkEntry=true := by decide +kernel
  have verified224 : catalog224.all checkEntry=true := by decide +kernel
  have verified225 : catalog225.all checkEntry=true := by decide +kernel
  have verified226 : catalog226.all checkEntry=true := by decide +kernel
  have verified227 : catalog227.all checkEntry=true := by decide +kernel
  have verified228 : catalog228.all checkEntry=true := by decide +kernel
  have verified229 : catalog229.all checkEntry=true := by decide +kernel
  have checked0 : joined0.all checkEntry=true :=
    append_checked catalog1 catalog2 verified1 verified2
  have checked1 : joined1.all checkEntry=true :=
    append_checked catalog0 joined0 verified0 checked0
  have checked2 : joined2.all checkEntry=true :=
    append_checked catalog3 catalog4 verified3 verified4
  have checked3 : joined3.all checkEntry=true :=
    append_checked catalog5 catalog6 verified5 verified6
  have checked4 : joined4.all checkEntry=true :=
    append_checked joined2 joined3 checked2 checked3
  have checked5 : joined5.all checkEntry=true :=
    append_checked joined1 joined4 checked1 checked4
  have checked6 : joined6.all checkEntry=true :=
    append_checked catalog8 catalog9 verified8 verified9
  have checked7 : joined7.all checkEntry=true :=
    append_checked catalog7 joined6 verified7 checked6
  have checked8 : joined8.all checkEntry=true :=
    append_checked catalog10 catalog11 verified10 verified11
  have checked9 : joined9.all checkEntry=true :=
    append_checked catalog12 catalog13 verified12 verified13
  have checked10 : joined10.all checkEntry=true :=
    append_checked joined8 joined9 checked8 checked9
  have checked11 : joined11.all checkEntry=true :=
    append_checked joined7 joined10 checked7 checked10
  have checked12 : joined12.all checkEntry=true :=
    append_checked joined5 joined11 checked5 checked11
  have checked13 : joined13.all checkEntry=true :=
    append_checked catalog15 catalog16 verified15 verified16
  have checked14 : joined14.all checkEntry=true :=
    append_checked catalog14 joined13 verified14 checked13
  have checked15 : joined15.all checkEntry=true :=
    append_checked catalog17 catalog18 verified17 verified18
  have checked16 : joined16.all checkEntry=true :=
    append_checked catalog19 catalog20 verified19 verified20
  have checked17 : joined17.all checkEntry=true :=
    append_checked joined15 joined16 checked15 checked16
  have checked18 : joined18.all checkEntry=true :=
    append_checked joined14 joined17 checked14 checked17
  have checked19 : joined19.all checkEntry=true :=
    append_checked catalog22 catalog23 verified22 verified23
  have checked20 : joined20.all checkEntry=true :=
    append_checked catalog21 joined19 verified21 checked19
  have checked21 : joined21.all checkEntry=true :=
    append_checked catalog24 catalog25 verified24 verified25
  have checked22 : joined22.all checkEntry=true :=
    append_checked catalog26 catalog27 verified26 verified27
  have checked23 : joined23.all checkEntry=true :=
    append_checked joined21 joined22 checked21 checked22
  have checked24 : joined24.all checkEntry=true :=
    append_checked joined20 joined23 checked20 checked23
  have checked25 : joined25.all checkEntry=true :=
    append_checked joined18 joined24 checked18 checked24
  have checked26 : joined26.all checkEntry=true :=
    append_checked joined12 joined25 checked12 checked25
  have checked27 : joined27.all checkEntry=true :=
    append_checked catalog29 catalog30 verified29 verified30
  have checked28 : joined28.all checkEntry=true :=
    append_checked catalog28 joined27 verified28 checked27
  have checked29 : joined29.all checkEntry=true :=
    append_checked catalog31 catalog32 verified31 verified32
  have checked30 : joined30.all checkEntry=true :=
    append_checked catalog33 catalog34 verified33 verified34
  have checked31 : joined31.all checkEntry=true :=
    append_checked joined29 joined30 checked29 checked30
  have checked32 : joined32.all checkEntry=true :=
    append_checked joined28 joined31 checked28 checked31
  have checked33 : joined33.all checkEntry=true :=
    append_checked catalog36 catalog37 verified36 verified37
  have checked34 : joined34.all checkEntry=true :=
    append_checked catalog35 joined33 verified35 checked33
  have checked35 : joined35.all checkEntry=true :=
    append_checked catalog38 catalog39 verified38 verified39
  have checked36 : joined36.all checkEntry=true :=
    append_checked catalog40 catalog41 verified40 verified41
  have checked37 : joined37.all checkEntry=true :=
    append_checked joined35 joined36 checked35 checked36
  have checked38 : joined38.all checkEntry=true :=
    append_checked joined34 joined37 checked34 checked37
  have checked39 : joined39.all checkEntry=true :=
    append_checked joined32 joined38 checked32 checked38
  have checked40 : joined40.all checkEntry=true :=
    append_checked catalog43 catalog44 verified43 verified44
  have checked41 : joined41.all checkEntry=true :=
    append_checked catalog42 joined40 verified42 checked40
  have checked42 : joined42.all checkEntry=true :=
    append_checked catalog45 catalog46 verified45 verified46
  have checked43 : joined43.all checkEntry=true :=
    append_checked catalog47 catalog48 verified47 verified48
  have checked44 : joined44.all checkEntry=true :=
    append_checked joined42 joined43 checked42 checked43
  have checked45 : joined45.all checkEntry=true :=
    append_checked joined41 joined44 checked41 checked44
  have checked46 : joined46.all checkEntry=true :=
    append_checked catalog49 catalog50 verified49 verified50
  have checked47 : joined47.all checkEntry=true :=
    append_checked catalog51 catalog52 verified51 verified52
  have checked48 : joined48.all checkEntry=true :=
    append_checked joined46 joined47 checked46 checked47
  have checked49 : joined49.all checkEntry=true :=
    append_checked catalog53 catalog54 verified53 verified54
  have checked50 : joined50.all checkEntry=true :=
    append_checked catalog55 catalog56 verified55 verified56
  have checked51 : joined51.all checkEntry=true :=
    append_checked joined49 joined50 checked49 checked50
  have checked52 : joined52.all checkEntry=true :=
    append_checked joined48 joined51 checked48 checked51
  have checked53 : joined53.all checkEntry=true :=
    append_checked joined45 joined52 checked45 checked52
  have checked54 : joined54.all checkEntry=true :=
    append_checked joined39 joined53 checked39 checked53
  have checked55 : joined55.all checkEntry=true :=
    append_checked joined26 joined54 checked26 checked54
  have checked56 : joined56.all checkEntry=true :=
    append_checked catalog58 catalog59 verified58 verified59
  have checked57 : joined57.all checkEntry=true :=
    append_checked catalog57 joined56 verified57 checked56
  have checked58 : joined58.all checkEntry=true :=
    append_checked catalog60 catalog61 verified60 verified61
  have checked59 : joined59.all checkEntry=true :=
    append_checked catalog62 catalog63 verified62 verified63
  have checked60 : joined60.all checkEntry=true :=
    append_checked joined58 joined59 checked58 checked59
  have checked61 : joined61.all checkEntry=true :=
    append_checked joined57 joined60 checked57 checked60
  have checked62 : joined62.all checkEntry=true :=
    append_checked catalog65 catalog66 verified65 verified66
  have checked63 : joined63.all checkEntry=true :=
    append_checked catalog64 joined62 verified64 checked62
  have checked64 : joined64.all checkEntry=true :=
    append_checked catalog67 catalog68 verified67 verified68
  have checked65 : joined65.all checkEntry=true :=
    append_checked catalog69 catalog70 verified69 verified70
  have checked66 : joined66.all checkEntry=true :=
    append_checked joined64 joined65 checked64 checked65
  have checked67 : joined67.all checkEntry=true :=
    append_checked joined63 joined66 checked63 checked66
  have checked68 : joined68.all checkEntry=true :=
    append_checked joined61 joined67 checked61 checked67
  have checked69 : joined69.all checkEntry=true :=
    append_checked catalog72 catalog73 verified72 verified73
  have checked70 : joined70.all checkEntry=true :=
    append_checked catalog71 joined69 verified71 checked69
  have checked71 : joined71.all checkEntry=true :=
    append_checked catalog74 catalog75 verified74 verified75
  have checked72 : joined72.all checkEntry=true :=
    append_checked catalog76 catalog77 verified76 verified77
  have checked73 : joined73.all checkEntry=true :=
    append_checked joined71 joined72 checked71 checked72
  have checked74 : joined74.all checkEntry=true :=
    append_checked joined70 joined73 checked70 checked73
  have checked75 : joined75.all checkEntry=true :=
    append_checked catalog78 catalog79 verified78 verified79
  have checked76 : joined76.all checkEntry=true :=
    append_checked catalog80 catalog81 verified80 verified81
  have checked77 : joined77.all checkEntry=true :=
    append_checked joined75 joined76 checked75 checked76
  have checked78 : joined78.all checkEntry=true :=
    append_checked catalog82 catalog83 verified82 verified83
  have checked79 : joined79.all checkEntry=true :=
    append_checked catalog84 catalog85 verified84 verified85
  have checked80 : joined80.all checkEntry=true :=
    append_checked joined78 joined79 checked78 checked79
  have checked81 : joined81.all checkEntry=true :=
    append_checked joined77 joined80 checked77 checked80
  have checked82 : joined82.all checkEntry=true :=
    append_checked joined74 joined81 checked74 checked81
  have checked83 : joined83.all checkEntry=true :=
    append_checked joined68 joined82 checked68 checked82
  have checked84 : joined84.all checkEntry=true :=
    append_checked catalog87 catalog88 verified87 verified88
  have checked85 : joined85.all checkEntry=true :=
    append_checked catalog86 joined84 verified86 checked84
  have checked86 : joined86.all checkEntry=true :=
    append_checked catalog89 catalog90 verified89 verified90
  have checked87 : joined87.all checkEntry=true :=
    append_checked catalog91 catalog92 verified91 verified92
  have checked88 : joined88.all checkEntry=true :=
    append_checked joined86 joined87 checked86 checked87
  have checked89 : joined89.all checkEntry=true :=
    append_checked joined85 joined88 checked85 checked88
  have checked90 : joined90.all checkEntry=true :=
    append_checked catalog94 catalog95 verified94 verified95
  have checked91 : joined91.all checkEntry=true :=
    append_checked catalog93 joined90 verified93 checked90
  have checked92 : joined92.all checkEntry=true :=
    append_checked catalog96 catalog97 verified96 verified97
  have checked93 : joined93.all checkEntry=true :=
    append_checked catalog98 catalog99 verified98 verified99
  have checked94 : joined94.all checkEntry=true :=
    append_checked joined92 joined93 checked92 checked93
  have checked95 : joined95.all checkEntry=true :=
    append_checked joined91 joined94 checked91 checked94
  have checked96 : joined96.all checkEntry=true :=
    append_checked joined89 joined95 checked89 checked95
  have checked97 : joined97.all checkEntry=true :=
    append_checked catalog101 catalog102 verified101 verified102
  have checked98 : joined98.all checkEntry=true :=
    append_checked catalog100 joined97 verified100 checked97
  have checked99 : joined99.all checkEntry=true :=
    append_checked catalog103 catalog104 verified103 verified104
  have checked100 : joined100.all checkEntry=true :=
    append_checked catalog105 catalog106 verified105 verified106
  have checked101 : joined101.all checkEntry=true :=
    append_checked joined99 joined100 checked99 checked100
  have checked102 : joined102.all checkEntry=true :=
    append_checked joined98 joined101 checked98 checked101
  have checked103 : joined103.all checkEntry=true :=
    append_checked catalog107 catalog108 verified107 verified108
  have checked104 : joined104.all checkEntry=true :=
    append_checked catalog109 catalog110 verified109 verified110
  have checked105 : joined105.all checkEntry=true :=
    append_checked joined103 joined104 checked103 checked104
  have checked106 : joined106.all checkEntry=true :=
    append_checked catalog111 catalog112 verified111 verified112
  have checked107 : joined107.all checkEntry=true :=
    append_checked catalog113 catalog114 verified113 verified114
  have checked108 : joined108.all checkEntry=true :=
    append_checked joined106 joined107 checked106 checked107
  have checked109 : joined109.all checkEntry=true :=
    append_checked joined105 joined108 checked105 checked108
  have checked110 : joined110.all checkEntry=true :=
    append_checked joined102 joined109 checked102 checked109
  have checked111 : joined111.all checkEntry=true :=
    append_checked joined96 joined110 checked96 checked110
  have checked112 : joined112.all checkEntry=true :=
    append_checked joined83 joined111 checked83 checked111
  have checked113 : joined113.all checkEntry=true :=
    append_checked joined55 joined112 checked55 checked112
  have checked114 : joined114.all checkEntry=true :=
    append_checked catalog116 catalog117 verified116 verified117
  have checked115 : joined115.all checkEntry=true :=
    append_checked catalog115 joined114 verified115 checked114
  have checked116 : joined116.all checkEntry=true :=
    append_checked catalog118 catalog119 verified118 verified119
  have checked117 : joined117.all checkEntry=true :=
    append_checked catalog120 catalog121 verified120 verified121
  have checked118 : joined118.all checkEntry=true :=
    append_checked joined116 joined117 checked116 checked117
  have checked119 : joined119.all checkEntry=true :=
    append_checked joined115 joined118 checked115 checked118
  have checked120 : joined120.all checkEntry=true :=
    append_checked catalog123 catalog124 verified123 verified124
  have checked121 : joined121.all checkEntry=true :=
    append_checked catalog122 joined120 verified122 checked120
  have checked122 : joined122.all checkEntry=true :=
    append_checked catalog125 catalog126 verified125 verified126
  have checked123 : joined123.all checkEntry=true :=
    append_checked catalog127 catalog128 verified127 verified128
  have checked124 : joined124.all checkEntry=true :=
    append_checked joined122 joined123 checked122 checked123
  have checked125 : joined125.all checkEntry=true :=
    append_checked joined121 joined124 checked121 checked124
  have checked126 : joined126.all checkEntry=true :=
    append_checked joined119 joined125 checked119 checked125
  have checked127 : joined127.all checkEntry=true :=
    append_checked catalog130 catalog131 verified130 verified131
  have checked128 : joined128.all checkEntry=true :=
    append_checked catalog129 joined127 verified129 checked127
  have checked129 : joined129.all checkEntry=true :=
    append_checked catalog132 catalog133 verified132 verified133
  have checked130 : joined130.all checkEntry=true :=
    append_checked catalog134 catalog135 verified134 verified135
  have checked131 : joined131.all checkEntry=true :=
    append_checked joined129 joined130 checked129 checked130
  have checked132 : joined132.all checkEntry=true :=
    append_checked joined128 joined131 checked128 checked131
  have checked133 : joined133.all checkEntry=true :=
    append_checked catalog137 catalog138 verified137 verified138
  have checked134 : joined134.all checkEntry=true :=
    append_checked catalog136 joined133 verified136 checked133
  have checked135 : joined135.all checkEntry=true :=
    append_checked catalog139 catalog140 verified139 verified140
  have checked136 : joined136.all checkEntry=true :=
    append_checked catalog141 catalog142 verified141 verified142
  have checked137 : joined137.all checkEntry=true :=
    append_checked joined135 joined136 checked135 checked136
  have checked138 : joined138.all checkEntry=true :=
    append_checked joined134 joined137 checked134 checked137
  have checked139 : joined139.all checkEntry=true :=
    append_checked joined132 joined138 checked132 checked138
  have checked140 : joined140.all checkEntry=true :=
    append_checked joined126 joined139 checked126 checked139
  have checked141 : joined141.all checkEntry=true :=
    append_checked catalog144 catalog145 verified144 verified145
  have checked142 : joined142.all checkEntry=true :=
    append_checked catalog143 joined141 verified143 checked141
  have checked143 : joined143.all checkEntry=true :=
    append_checked catalog146 catalog147 verified146 verified147
  have checked144 : joined144.all checkEntry=true :=
    append_checked catalog148 catalog149 verified148 verified149
  have checked145 : joined145.all checkEntry=true :=
    append_checked joined143 joined144 checked143 checked144
  have checked146 : joined146.all checkEntry=true :=
    append_checked joined142 joined145 checked142 checked145
  have checked147 : joined147.all checkEntry=true :=
    append_checked catalog151 catalog152 verified151 verified152
  have checked148 : joined148.all checkEntry=true :=
    append_checked catalog150 joined147 verified150 checked147
  have checked149 : joined149.all checkEntry=true :=
    append_checked catalog153 catalog154 verified153 verified154
  have checked150 : joined150.all checkEntry=true :=
    append_checked catalog155 catalog156 verified155 verified156
  have checked151 : joined151.all checkEntry=true :=
    append_checked joined149 joined150 checked149 checked150
  have checked152 : joined152.all checkEntry=true :=
    append_checked joined148 joined151 checked148 checked151
  have checked153 : joined153.all checkEntry=true :=
    append_checked joined146 joined152 checked146 checked152
  have checked154 : joined154.all checkEntry=true :=
    append_checked catalog158 catalog159 verified158 verified159
  have checked155 : joined155.all checkEntry=true :=
    append_checked catalog157 joined154 verified157 checked154
  have checked156 : joined156.all checkEntry=true :=
    append_checked catalog160 catalog161 verified160 verified161
  have checked157 : joined157.all checkEntry=true :=
    append_checked catalog162 catalog163 verified162 verified163
  have checked158 : joined158.all checkEntry=true :=
    append_checked joined156 joined157 checked156 checked157
  have checked159 : joined159.all checkEntry=true :=
    append_checked joined155 joined158 checked155 checked158
  have checked160 : joined160.all checkEntry=true :=
    append_checked catalog164 catalog165 verified164 verified165
  have checked161 : joined161.all checkEntry=true :=
    append_checked catalog166 catalog167 verified166 verified167
  have checked162 : joined162.all checkEntry=true :=
    append_checked joined160 joined161 checked160 checked161
  have checked163 : joined163.all checkEntry=true :=
    append_checked catalog168 catalog169 verified168 verified169
  have checked164 : joined164.all checkEntry=true :=
    append_checked catalog170 catalog171 verified170 verified171
  have checked165 : joined165.all checkEntry=true :=
    append_checked joined163 joined164 checked163 checked164
  have checked166 : joined166.all checkEntry=true :=
    append_checked joined162 joined165 checked162 checked165
  have checked167 : joined167.all checkEntry=true :=
    append_checked joined159 joined166 checked159 checked166
  have checked168 : joined168.all checkEntry=true :=
    append_checked joined153 joined167 checked153 checked167
  have checked169 : joined169.all checkEntry=true :=
    append_checked joined140 joined168 checked140 checked168
  have checked170 : joined170.all checkEntry=true :=
    append_checked catalog173 catalog174 verified173 verified174
  have checked171 : joined171.all checkEntry=true :=
    append_checked catalog172 joined170 verified172 checked170
  have checked172 : joined172.all checkEntry=true :=
    append_checked catalog175 catalog176 verified175 verified176
  have checked173 : joined173.all checkEntry=true :=
    append_checked catalog177 catalog178 verified177 verified178
  have checked174 : joined174.all checkEntry=true :=
    append_checked joined172 joined173 checked172 checked173
  have checked175 : joined175.all checkEntry=true :=
    append_checked joined171 joined174 checked171 checked174
  have checked176 : joined176.all checkEntry=true :=
    append_checked catalog180 catalog181 verified180 verified181
  have checked177 : joined177.all checkEntry=true :=
    append_checked catalog179 joined176 verified179 checked176
  have checked178 : joined178.all checkEntry=true :=
    append_checked catalog182 catalog183 verified182 verified183
  have checked179 : joined179.all checkEntry=true :=
    append_checked catalog184 catalog185 verified184 verified185
  have checked180 : joined180.all checkEntry=true :=
    append_checked joined178 joined179 checked178 checked179
  have checked181 : joined181.all checkEntry=true :=
    append_checked joined177 joined180 checked177 checked180
  have checked182 : joined182.all checkEntry=true :=
    append_checked joined175 joined181 checked175 checked181
  have checked183 : joined183.all checkEntry=true :=
    append_checked catalog187 catalog188 verified187 verified188
  have checked184 : joined184.all checkEntry=true :=
    append_checked catalog186 joined183 verified186 checked183
  have checked185 : joined185.all checkEntry=true :=
    append_checked catalog189 catalog190 verified189 verified190
  have checked186 : joined186.all checkEntry=true :=
    append_checked catalog191 catalog192 verified191 verified192
  have checked187 : joined187.all checkEntry=true :=
    append_checked joined185 joined186 checked185 checked186
  have checked188 : joined188.all checkEntry=true :=
    append_checked joined184 joined187 checked184 checked187
  have checked189 : joined189.all checkEntry=true :=
    append_checked catalog193 catalog194 verified193 verified194
  have checked190 : joined190.all checkEntry=true :=
    append_checked catalog195 catalog196 verified195 verified196
  have checked191 : joined191.all checkEntry=true :=
    append_checked joined189 joined190 checked189 checked190
  have checked192 : joined192.all checkEntry=true :=
    append_checked catalog197 catalog198 verified197 verified198
  have checked193 : joined193.all checkEntry=true :=
    append_checked catalog199 catalog200 verified199 verified200
  have checked194 : joined194.all checkEntry=true :=
    append_checked joined192 joined193 checked192 checked193
  have checked195 : joined195.all checkEntry=true :=
    append_checked joined191 joined194 checked191 checked194
  have checked196 : joined196.all checkEntry=true :=
    append_checked joined188 joined195 checked188 checked195
  have checked197 : joined197.all checkEntry=true :=
    append_checked joined182 joined196 checked182 checked196
  have checked198 : joined198.all checkEntry=true :=
    append_checked catalog202 catalog203 verified202 verified203
  have checked199 : joined199.all checkEntry=true :=
    append_checked catalog201 joined198 verified201 checked198
  have checked200 : joined200.all checkEntry=true :=
    append_checked catalog204 catalog205 verified204 verified205
  have checked201 : joined201.all checkEntry=true :=
    append_checked catalog206 catalog207 verified206 verified207
  have checked202 : joined202.all checkEntry=true :=
    append_checked joined200 joined201 checked200 checked201
  have checked203 : joined203.all checkEntry=true :=
    append_checked joined199 joined202 checked199 checked202
  have checked204 : joined204.all checkEntry=true :=
    append_checked catalog209 catalog210 verified209 verified210
  have checked205 : joined205.all checkEntry=true :=
    append_checked catalog208 joined204 verified208 checked204
  have checked206 : joined206.all checkEntry=true :=
    append_checked catalog211 catalog212 verified211 verified212
  have checked207 : joined207.all checkEntry=true :=
    append_checked catalog213 catalog214 verified213 verified214
  have checked208 : joined208.all checkEntry=true :=
    append_checked joined206 joined207 checked206 checked207
  have checked209 : joined209.all checkEntry=true :=
    append_checked joined205 joined208 checked205 checked208
  have checked210 : joined210.all checkEntry=true :=
    append_checked joined203 joined209 checked203 checked209
  have checked211 : joined211.all checkEntry=true :=
    append_checked catalog216 catalog217 verified216 verified217
  have checked212 : joined212.all checkEntry=true :=
    append_checked catalog215 joined211 verified215 checked211
  have checked213 : joined213.all checkEntry=true :=
    append_checked catalog218 catalog219 verified218 verified219
  have checked214 : joined214.all checkEntry=true :=
    append_checked catalog220 catalog221 verified220 verified221
  have checked215 : joined215.all checkEntry=true :=
    append_checked joined213 joined214 checked213 checked214
  have checked216 : joined216.all checkEntry=true :=
    append_checked joined212 joined215 checked212 checked215
  have checked217 : joined217.all checkEntry=true :=
    append_checked catalog222 catalog223 verified222 verified223
  have checked218 : joined218.all checkEntry=true :=
    append_checked catalog224 catalog225 verified224 verified225
  have checked219 : joined219.all checkEntry=true :=
    append_checked joined217 joined218 checked217 checked218
  have checked220 : joined220.all checkEntry=true :=
    append_checked catalog226 catalog227 verified226 verified227
  have checked221 : joined221.all checkEntry=true :=
    append_checked catalog228 catalog229 verified228 verified229
  have checked222 : joined222.all checkEntry=true :=
    append_checked joined220 joined221 checked220 checked221
  have checked223 : joined223.all checkEntry=true :=
    append_checked joined219 joined222 checked219 checked222
  have checked224 : joined224.all checkEntry=true :=
    append_checked joined216 joined223 checked216 checked223
  have checked225 : joined225.all checkEntry=true :=
    append_checked joined210 joined224 checked210 checked224
  have checked226 : joined226.all checkEntry=true :=
    append_checked joined197 joined225 checked197 checked225
  have checked227 : joined227.all checkEntry=true :=
    append_checked joined169 joined226 checked169 checked226
  have checked228 : joined228.all checkEntry=true :=
    append_checked joined113 joined227 checked113 checked227
  exact ⟨checked228,by decide +kernel⟩
lemma catalog_verified : catalog.all checkEntry=true := catalog_ok.1
lemma catalog_cover : coverCheck catalog=true := catalog_ok.2
end M2AlspachSmall
theorem AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_case1Proof :
    OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1.H1 := by
  have ht : M2AlspachSmall.GraphTransport := by
    intro n G H dG dH f C hC
    have hc : AlspachConjecture.IsCycleDecomposition G C := by
      simpa only [M2AlspachSmall.Decomp,AlspachConjecture.IsCycleDecomposition] using hC
    have hh := OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2.iso_decomposition
      f (m:=AlspachConjecture.lengths C) (C:=C) hc rfl
    simpa only [M2AlspachSmall.Decomp,M2AlspachSmall.lengths,
      AlspachConjecture.IsCycleDecomposition,AlspachConjecture.lengths] using hh
  have hm : M2AlspachSmall.MatchingIso := by
    intro n hn I hi
    obtain ⟨f⟩ :=
      OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2.matchings_complements_iso
        (M2AlspachSmall.matching n) I (M2AlspachSmall.matching_perfect hn) hi
    exact ⟨(M2AlspachSmall.isoEq (M2AlspachSmall.host_even hn)).trans f⟩
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1.H1]
  intro n hn h1 h2 h3 a ha hsum hc hanc hex hsmall
  rcases hex with ⟨hcn,hnorders,h5,h24⟩
  have hnordersSmall : n∈M2AlspachSmall.orders := by
    simp only [M2AlspachSmall.orders,List.mem_cons,List.not_mem_nil,or_false] at hnorders ⊢
    omega
  have hs : a.sum=M2AlspachSmall.budget n := by
    by_cases ho : Odd n
    · rw [if_pos ho] at hsum
      simpa only [M2AlspachSmall.budget,if_pos (Nat.odd_iff.mp ho)] using hsum
    · rw [if_neg ho] at hsum
      have hmod : ¬n%2=1 := fun h => ho (Nat.odd_iff.mpr h)
      simpa only [M2AlspachSmall.budget,if_neg hmod] using hsum
  have hnear := hanc.2.2.2.2.2 (by omega : 1≤a.count 5)
  have hh := M2AlspachSmall.exceptional_realizes
    M2AlspachSmall.catalog_verified M2AlspachSmall.catalog_cover ht hm
    a hn ha hs hcn hanc.1 (hanc.2.2.1 (by omega)) (hanc.2.1 h5)
    hnear hnordersSmall h5 h24
  simpa only [M2AlspachSmall.Realizes,M2AlspachSmall.Decomp,M2AlspachSmall.lengths,
    AlspachConjecture.IsCycleDecomposition,AlspachConjecture.lengths] using hh

end OMACombCase1


namespace OMACombCase2

namespace BHP
open SimpleGraph AlspachConjecture
variable {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
def liftCycle (f:G →g H) (hf:Function.Injective f) (c:Cycle G):Cycle H where
  base:=f c.base
  walk:=c.walk.map f
  isCycle:=(Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle
theorem lengths_lift (f:G →g H) (hf:Function.Injective f) (C:Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf))=lengths C:=by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _=>Walk.length_map f c.walk
open Classical in
noncomputable def coverage (C:Multiset (Cycle G)) (e:Sym2 V):ℕ :=
  (C.filter fun c=>e∈c.edges).card
theorem decomposition_iff_coverage [Fintype V] [dv:DecidableEq V] [DecidableRel G.Adj]
    (C:Multiset (Cycle G)):IsCycleDecomposition G C ↔
      ∀ e∈G.edgeFinset,coverage C e=1:=by
  have h:dv=(fun x y=>Classical.propDecidable (x=y)):=Subsingleton.elim _ _
  subst dv
  rfl
open Classical in
theorem coverage_cons (c:Cycle G) (C:Multiset (Cycle G)) (e:Sym2 V) :
    coverage (c ::ₘ C) e=(if e∈c.edges then 1 else 0)+coverage C e:=by
  classical
  by_cases h:e∈c.edges <;> simp [coverage,h,Nat.add_comm]
theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f:G →g H) (hf:Function.Injective f) {C:Multiset (Cycle G)}
    (hC:IsCycleDecomposition G C) (e:Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d∈G.edgeSet,d.map f=e then 1 else 0):=by
  classical
  rw [coverage,Multiset.filter_map,Multiset.card_map]
  split_ifs with he
  · obtain ⟨d,hd,rfl⟩:=he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges,liftCycle,Walk.edges_map,Sym2.map.injective hf]
  · suffices h:(C.filter ((fun c=>e∈c.edges) ∘ liftCycle f hf))=0 by rw [h];rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e∈(c.walk.map f).edges at hc
    rw [Walk.edges_map,List.mem_map] at hc
    obtain ⟨d,hd,rfl⟩:=hc
    exact he ⟨d,c.walk.edges_subset_edgeSet hd,rfl⟩
open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r:V ≃ W)
    (hr:∀ x y,G.Adj x y↔H.Adj (r x) (r y))
    {a:Multiset ℕ} {C:Multiset (Cycle G)} (hc:IsCycleDecomposition G C)
    (hl:lengths C=a) :
    ∃ D:Multiset (Cycle H),IsCycleDecomposition H D∧lengths D=a:=by
  classical
  let f:G →g H:=⟨r,fun {x y} h=>(hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective),?_,(lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc,if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y),(hr _ _).mpr ?_,?_⟩
    · simpa using (mem_edgeFinset.mp he:H.Adj x y)
    · change s(r (r.symm x),r (r.symm y))=_
      simp
def edgeBudget (n:ℕ):=if Odd n then n.choose 2 else n.choose 2 - n / 2
open Classical in
def Realizes (n:ℕ) (a:Multiset ℕ):Prop :=
  (Odd n → ∃ C:Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C∧lengths C=a) ∧
  (Even n → ∀ I:(completeGraph (Fin n)).Subgraph,I.IsPerfectMatching →
    ∃ C:Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C∧lengths C=a)
structure IsAncestorList (n:ℕ) (a:Multiset ℕ):Prop where
  bounds:∀ x∈a,3 ≤ x∧x ≤ n
  total:a.sum=edgeBudget n
  middle:(a.filter (fun x=>6 ≤ x∧x < n)).card ≤ 1
  fives_fours:3 ≤ a.count 5 → 2 * a.count 4+6 ≤ n
  fives_threes:2 ≤ a.count 5 → 3 * a.count 3+10 ≤ n
  mixed:1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3+9 ≤ n
  four_gap:1 ≤ a.count 4 → ∀ x,n ≤ x+2 → x < n → a.count x=0
  five_gap:1 ≤ a.count 5 → ∀ x,n ≤ x+4 → x < n → a.count x=0
def shape (n t f p k:ℕ):Multiset ℕ :=
  Multiset.replicate t 3+Multiset.replicate f 4+Multiset.replicate p 5 +
    (if k=0 then 0 else {k})+{n}
theorem one_ham_shape {n:ℕ} (hn:15 ≤ n) {a:Multiset ℕ}
    (ha:IsAncestorList n a) (hh:a.count n=1) :
    ∃ k,(k=0∨6 ≤ k∧k < n∧k∈a) ∧
      a=shape n (a.count 3) (a.count 4) (a.count 5) k:=by
  let s:=a.filter (fun x=>6 ≤ x∧x < n)
  have hs:s.card ≤ 1:=ha.middle
  have hshape:a=Multiset.replicate (a.count 3) 3+Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5+s+{n}:=by
    ext x
    simp only [s,Multiset.count_add,Multiset.count_replicate,Multiset.count_filter,
      Multiset.count_singleton]
    have hb:=ha.bounds x
    by_cases hm:x∈a
    · have h:=hb hm
      split_ifs <;> simp_all <;> omega
    · have hz:=Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩:=Multiset.card_eq_one.mp (show s.card=1 by omega)
    have hmem:k∈s:=by simp [hk]
    obtain ⟨hm,hl,hu⟩:=Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k≠0 by omega] using hshape⟩
theorem matching_coordinates {n:ℕ} (I:(completeGraph (Fin n)).Subgraph)
    (hI:I.IsPerfectMatching) :
    ∃ e:Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q,I.Adj (e p) (e q)↔p.1=q.1∧p.2≠q.2:=by
  classical
  let mate (u:Fin n):=(Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u):I.Adj u (mate u):=(Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u):mate (mate u)=u:=hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u):u≠mate u:=I.adj_sub (hm u)
  let R:={u:Fin n // u < mate u}
  let label:R × Bool → Fin n:=fun (u,b)=>if b then mate u else u
  have inject:Function.Injective label:=by
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    have hu:=u.property
    have hv:=v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h,hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h,hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject:Function.Surjective label:=by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩,false),rfl⟩
    · exact ⟨(⟨mate u,by rwa [hi]⟩,true),hi u⟩
  let e:=Equiv.ofBijective label ⟨inject,surject⟩
  have hcard:=Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hcard
  let r:Fin (n/2) ≃ R:=Fintype.equivOfCardEq (by simp only [Fintype.card_fin];omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e,?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c))↔i=j∧b≠c
  have other:mate (label (r i,b))=label (r i,!b):=by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h':=hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha:=@inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha),by
      have:=congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl,h⟩
    have hb:c=!b:=by cases b <;> cases c <;> simp_all
    rw [hb,← other]
    exact hm _
def Smallish (n fours fives:ℕ):Prop :=
  (n∈([15,16,17,18,19,20,22,24,26]:List ℕ)) ∧
    3 ≤ fives∧(n=24 → 2 ≤ fours)
namespace SmallishVerifier
def graph (n:ℕ):SimpleGraph (Fin n) where
  Adj x y:=x≠y∧(n % 2=1∨x.val / 2≠y.val / 2)
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.imp id Ne.symm⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
instance (n:ℕ):DecidableRel (graph n).Adj :=
  fun x y=>inferInstanceAs (Decidable (x≠y∧(n % 2=1∨x.val/2≠y.val/2)))
private def cpair (a b:ℕ):ℕ:=
  if a ≤ b then b*(b-1)/2+a else a*(a-1)/2+b
private theorem cpair_comm (a b:ℕ):cpair a b=cpair b a:=by
  unfold cpair
  split_ifs with h1 h2
  · have : a = b := by omega
    subst this; rfl
  · rfl
  · rfl
  · omega
def code {n:ℕ}:Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b=>cpair a.val b.val,fun a b=>cpair_comm a.val b.val⟩
private theorem cpair_step (b:ℕ) (hb:1 ≤ b):(b+1)*b/2=b*(b-1)/2+b:=by
  have h1:(b+1)*b=b*(b-1)+2*b:=by cases b with | zero => omega | succ k => simp; ring
  rw [h1,Nat.add_mul_div_left _ _ (by decide)]
private theorem cpair_inj {a b c d:ℕ} (hab:a < b) (hcd:c < d)
    (h:b*(b-1)/2+a=d*(d-1)/2+c):a=c∧b=d:=by
  have hb:∀ x y:ℕ,x < y → (x+1)*x/2 ≤ y*(y-1)/2:=fun x y hxy=>
    Nat.div_le_div_right (Nat.mul_le_mul hxy (by omega))
  by_contra hne
  rcases lt_trichotomy b d with hbd | rfl | hbd
  · have:=hb b d hbd;have:=cpair_step b (by omega);omega
  · omega
  · have:=hb d b hbd;have:=cpair_step d (by omega);omega
private theorem code_inj {n:ℕ} {e d:Sym2 (Fin n)} (he:¬e.IsDiag) (hd:¬d.IsDiag)
    (h:code e=code d):e=d:=by
  induction e using Sym2.ind with
  | h a b =>
    induction d using Sym2.ind with
    | h c d =>
      simp only [Sym2.mk_isDiag_iff] at he hd
      change cpair a.val b.val=cpair c.val d.val at h
      have hab:a.val≠b.val:=fun h'=>he (Fin.ext h')
      have hcd:c.val≠d.val:=fun h'=>hd (Fin.ext h')
      unfold cpair at h
      split_ifs at h with h1 h2 h2
      · obtain ⟨r1,r2⟩:=cpair_inj (by omega) (by omega) h
        rw [Sym2.eq_iff];exact Or.inl ⟨Fin.ext r1,Fin.ext r2⟩
      · obtain ⟨r1,r2⟩:=cpair_inj (by omega) (by omega) h
        rw [Sym2.eq_iff];exact Or.inr ⟨Fin.ext r1,Fin.ext r2⟩
      · obtain ⟨r1,r2⟩:=cpair_inj (by omega) (by omega) h
        rw [Sym2.eq_iff];exact Or.inr ⟨Fin.ext r2,Fin.ext r1⟩
      · obtain ⟨r1,r2⟩:=cpair_inj (by omega) (by omega) h
        rw [Sym2.eq_iff];exact Or.inl ⟨Fin.ext r2,Fin.ext r1⟩
private def pathOK {n} (b:Fin n):Fin n → List (Fin n) → Prop
  | u,[]=>(graph n).Adj u b
  | u,v :: vs=>(graph n).Adj u v∧pathOK b v vs
private def path {n} (b:Fin n):(u:Fin n) → (vs:List (Fin n)) →
    pathOK b u vs → (graph n).Walk u b
  | _,[],h=>.cons h .nil
  | _,v::vs,h=>.cons h.1 (path b v vs h.2)
private def edgeList {n} (b:Fin n):Fin n → List (Fin n) → List (Sym2 (Fin n))
  | u,[]=>[s(u,b)]
  | u,v::vs=>s(u,v) :: edgeList b v vs
private theorem path_edges {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).edges=edgeList b u vs:=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
private theorem path_support {n} (b u:Fin n) (vs) (h) :
    (path b u vs h).support=u :: (vs ++ [b]):=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih _ _)
private def codesAux {n} (b:Fin n):Fin n → List (Fin n) → List ℕ
  | u,[]=>[cpair u.val b.val]
  | u,v::vs=>cpair u.val v.val :: codesAux b v vs
private theorem codesAux_eq {n} (b u:Fin n) (vs:List (Fin n)) :
    codesAux b u vs=(edgeList b u vs).map code:=by
  induction vs generalizing u with
  | nil=>rfl
  | cons v vs ih=>exact congrArg _ (ih v)
def codes {n}:List (Fin n) → List ℕ
  | []=>[]
  | u :: vs=>codesAux u u vs
private def adjB (n:ℕ) (u v:Fin n):Bool:=
  u.val != v.val && (n % 2 == 1 || u.val / 2 != v.val / 2)
private theorem adjB_ok {n} {u v:Fin n} (h:adjB n u v=true):(graph n).Adj u v:=by
  simp only [adjB,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact ⟨fun he=>h.1 (congrArg Fin.val he),h.2⟩
private def pathB {n} (b:Fin n):Fin n → List (Fin n) → Bool
  | u,[]=>adjB n u b
  | u,v::vs=>adjB n u v && pathB b v vs
private theorem pathB_ok {n} {b u:Fin n} {vs:List (Fin n)} (h:pathB b u vs=true) :
    pathOK b u vs:=by
  induction vs generalizing u with
  | nil=>exact adjB_ok h
  | cons v vs ih=>
    simp only [pathB,Bool.and_eq_true] at h
    exact ⟨adjB_ok h.1,ih h.2⟩
private def nodupB {n}:ℕ → List (Fin n) → Bool
  | _,[]=>true
  | vm,v::vs=>
    let p:=2 ^ v.val
    (vm / p) % 2 == 0 && nodupB (vm + p) vs
private theorem bit_add_pow2 {m x e:ℕ} (h:(m / 2 ^ x) % 2=0) :
    ((m + 2 ^ x) / 2 ^ e) % 2=if e=x then 1 else (m / 2 ^ e) % 2:=by
  split_ifs with he
  · subst he
    rw [Nat.add_div_right _ (Nat.two_pow_pos _)];omega
  · rcases lt_or_gt_of_ne he with hlt | hgt
    · have hd:2 ^ e ∣ 2 ^ x:=Nat.pow_dvd_pow 2 hlt.le
      obtain ⟨k,hk⟩:=hd
      have hev:2 ∣ k:=by
        have h2:2 ^ (e + 1) ∣ 2 ^ x:=Nat.pow_dvd_pow 2 hlt
        rw [Nat.pow_succ,hk] at h2
        exact (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos e)).mp h2
      rw [hk,Nat.add_mul_div_left _ _ (Nat.two_pow_pos e)]
      omega
    · have hd:2 ^ (x + 1) ∣ 2 ^ e:=Nat.pow_dvd_pow 2 hgt
      have h1:m % 2 ^ e + 2 ^ x < 2 ^ e:=by
        obtain ⟨k,hk⟩:=hd
        set r:=m % 2 ^ e
        have heq:2 ^ e = 2 ^ x * (2 * k):=by rw [hk,Nat.pow_succ];ring
        have hdiv:m / 2 ^ x = 2 * k * (m / 2 ^ e) + r / 2 ^ x:=by
          set q:=m / 2 ^ e
          have h0:2 ^ e * q + r = m:=Nat.div_add_mod m (2 ^ e)
          rw [heq,Nat.mul_assoc] at h0
          rw [← h0,Nat.mul_add_div (Nat.two_pow_pos x)]
        have hq:r / 2 ^ x % 2 = 0:=by
          rw [hdiv,Nat.mul_assoc,Nat.mul_add_mod] at h;exact h
        have hlt2:r < 2 ^ x * (2 * k):=by rw [← heq];exact Nat.mod_lt m (Nat.two_pow_pos e)
        have hlt3:r / 2 ^ x < 2 * k:=Nat.div_lt_of_lt_mul hlt2
        have hlt1:r / 2 ^ x + 1 < 2 * k:=by omega
        have:=Nat.div_add_mod r (2 ^ x)
        have:=Nat.mod_lt r (Nat.two_pow_pos x)
        rw [heq];nlinarith
      have hdiv:(m + 2 ^ x) / 2 ^ e = m / 2 ^ e:=by
        conv_lhs => rw [← Nat.div_add_mod m (2 ^ e),Nat.add_assoc]
        rw [Nat.mul_add_div (Nat.two_pow_pos e),Nat.div_eq_of_lt h1,Nat.add_zero]
      rw [hdiv]
private theorem nodupB_ok {n} {vm:ℕ} {vs:List (Fin n)} (h:nodupB vm vs=true) :
    vs.Nodup ∧ ∀ v∈vs,(vm / 2 ^ v.val) % 2=0:=by
  induction vs generalizing vm with
  | nil=>exact ⟨List.nodup_nil,fun _ h=>nomatch h⟩
  | cons v vs ih=>
    simp only [nodupB,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨hnd,hall⟩:=ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hm=>?_,hnd⟩,fun u hu=>?_⟩
    · have:=hall v hm
      rw [bit_add_pow2 h.1,if_pos rfl] at this;omega
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact h.1
      · have:=hall u hu
        rw [bit_add_pow2 h.1] at this
        split_ifs at this
        exact this
def valid {n} (row:List (Fin n)):Bool :=
  match row with
  | []=>false
  | u :: vs=>pathB u u vs && nodupB 0 (u :: vs)
private theorem row_cycle {n} (row:List (Fin n)) (h:valid row=true)
    (he:(codes row).Nodup) :
    ∃ c:Cycle (graph n),c.length=row.length∧c.edges.map code=codes row:=by
  cases row with
  | nil=>contradiction
  | cons u vs =>
    simp only [valid,Bool.and_eq_true] at h
    have ha:=pathB_ok h.1
    have hnd:=(nodupB_ok h.2).1
    have hv:(vs ++ [u]).Nodup:=by
      rw [List.nodup_cons] at hnd
      exact List.nodup_append.mpr ⟨hnd.2,List.nodup_singleton _,fun x hx y hy=>by
        rw [List.mem_singleton.mp hy];exact fun eq=>hnd.1 (eq ▸ hx)⟩
    let w:=path u u vs ha
    have hs:w.support=u :: (vs ++ [u]):=path_support ..
    have hw:w.edges=edgeList u u vs:=path_edges ..
    have hc:w.edges.map code=codes (u::vs):=by rw [hw,← codesAux_eq];rfl
    have hl:=w.length_support
    simp only [hs,List.length_cons,List.length_append,List.length_nil] at hl
    refine ⟨⟨u,w,Walk.isCycle_def w |>.mpr ⟨⟨?_⟩,?_,?_⟩⟩,?_,hc⟩
    · rw [← hc] at he
      exact List.Nodup.of_map _ he
    · intro hn
      simp [hn] at hl
    · simpa only [hs,List.tail_cons] using hv
    · change w.length=vs.length+1
      omega
def expected (n:ℕ):List ℕ :=
  (List.range n).flatMap fun j =>
    ((List.range j).filter fun i=>n % 2 == 1 || i/2 != j/2).map fun i=>j*(j-1)/2+i
private theorem expected_mem {n} {u v:Fin n} (h:(graph n).Adj u v) :
    code s(u,v)∈expected n:=by
  have aux (x y:ℕ) (hy:y < n) (hxy:x < y) (ha:n%2=1∨x/2≠y/2) :
      y*(y-1)/2+x∈expected n:=by
    simp only [expected,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
      Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
    exact ⟨y,hy,x,⟨hxy,ha⟩,rfl⟩
  change cpair u.val v.val∈expected n
  unfold cpair
  rcases lt_trichotomy u.val v.val with hu | hu | hu
  · rw [if_pos hu.le];exact aux _ _ v.isLt hu h.2
  · exact (h.1 (Fin.ext hu)).elim
  · rw [if_neg (by omega)];exact aux _ _ u.isLt hu (h.2.imp id Ne.symm)
private theorem family_of_rows {n} (rows:List (List (Fin n)))
    (h:∀ r∈rows,valid r=true) (hnd:(rows.flatMap codes).Nodup) :
    ∃ C:Multiset (Cycle (graph n)),lengths C=↑(rows.map List.length) ∧
      ∀ e,¬e.IsDiag → coverage C e=(rows.flatMap codes).count (code e):=by
  classical
  induction rows with
  | nil=>exact ⟨0,rfl,fun _ _=>by simp [coverage]⟩
  | cons r rs ih =>
    rw [List.flatMap_cons,List.nodup_append] at hnd
    obtain ⟨c,hl,he⟩:=row_cycle r (h _ (by simp)) hnd.1
    obtain ⟨D,hD,hc⟩:=ih (fun s hs=>h s (by simp [hs])) hnd.2.1
    refine ⟨c ::ₘ D,?_,fun e hed=>?_⟩
    · simp only [lengths,Multiset.map_cons,List.map_cons,hl]
      exact congrArg (Multiset.cons r.length) hD
    · rw [coverage_cons,hc e hed,List.flatMap_cons,List.count_append,← he]
      have hinj:∀ d∈c.edges,code d=code e → d=e:=fun d hd eq=>
        code_inj ((graph n).not_isDiag_of_mem_edgeSet (c.walk.edges_subset_edgeSet hd)) hed eq
      have hcnt:(c.edges.map code).count (code e)=c.edges.count e:=by
        rw [List.count_eq_length_filter,List.count_eq_length_filter,List.filter_map,List.length_map]
        congr 1;apply List.filter_congr
        intro d hd;simp only [Function.comp_def]
        exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq];exact ⟨hinj d hd,congrArg code⟩)
      rw [hcnt]
      split_ifs with hm
      · rw [List.count_eq_one_of_mem (l:=c.edges) c.isCycle.edges_nodup hm]
      · rw [List.count_eq_zero_of_not_mem hm]
private def mask:List ℕ → ℕ
  | []=>0
  | x :: xs=>(1 <<< x) ||| mask xs
private theorem mem_mask (xs:List ℕ) (e:ℕ) :
    (mask xs / 2 ^ e) % 2=1↔e∈xs:=by
  rw [← decide_eq_true_iff (p:=(mask xs / 2 ^ e) % 2=1),← Nat.testBit_eq_decide_div_mod_eq]
  induction xs with
  | nil=>simp [mask]
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl
private def consume:ℕ → List ℕ → Bool
  | m,[]=>m == 0
  | m,x :: xs=>
    let p:=2 ^ x
    (m / p) % 2 == 1 && consume (m - p) xs
private theorem bit_sub_pow2 {m x e:ℕ} (h:(m / 2 ^ x) % 2=1) :
    ((m - 2 ^ x) / 2 ^ e) % 2=if e=x then 0 else (m / 2 ^ e) % 2:=by
  have hge:2 ^ x ≤ m:=by
    by_contra hlt;have:=Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt);omega
  have h0:((m - 2 ^ x) / 2 ^ x) % 2=0:=by
    have h1:(m - 2 ^ x) + 2 ^ x = m:=Nat.sub_add_cancel hge
    have h2:m / 2 ^ x = (m - 2 ^ x) / 2 ^ x + 1:=by
      conv_lhs => rw [← h1]
      exact Nat.add_div_right _ (Nat.two_pow_pos x)
    omega
  have hb:=bit_add_pow2 (e:=e) h0
  rw [Nat.sub_add_cancel hge] at hb
  split_ifs at hb ⊢ with he
  · subst he;exact h0
  · exact hb.symm
private theorem count_consume {xs:List ℕ} {m:ℕ} (h:consume m xs=true) (e:ℕ) :
    xs.count e=(m / 2 ^ e) % 2:=by
  induction xs generalizing m with
  | nil =>
    have hm:m=0:=by simpa [consume] using h
    simp [hm]
  | cons x xs ih =>
    simp only [consume,Bool.and_eq_true,beq_iff_eq] at h
    have hc:=ih h.2
    rw [bit_sub_pow2 h.1] at hc
    rw [List.count_cons]
    split_ifs at hc ⊢ with he <;> simp_all
private theorem nodup_of_count_le_one {α:Type*} [BEq α] [LawfulBEq α] {xs:List α}
    (h:∀ x,xs.count x ≤ 1):xs.Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons x xs ih=>
    rw [List.nodup_cons]
    refine ⟨fun hm=>?_,ih fun y=>?_⟩
    · have h1:=h x;rw [List.count_cons_self] at h1
      have h2:=List.count_pos_iff.mpr hm;omega
    · have h1:=h y;rw [List.count_cons] at h1;omega
theorem certified {n} (rows:List (List (Fin n))) (m:ℕ) (hm:m=mask (expected n))
    (hv:rows.all valid=true)
    (hc:consume m (rows.flatMap codes)=true) :
    ∃ C:Multiset (Cycle (graph n)),IsCycleDecomposition _ C∧lengths C=↑(rows.map List.length):=by
  have hnd:(rows.flatMap codes).Nodup:=nodup_of_count_le_one fun e=>by
    rw [count_consume hc e];omega
  obtain ⟨C,hL,hE⟩:=family_of_rows rows (List.all_eq_true.mp hv) hnd
  refine ⟨C,(decomposition_iff_coverage _).mpr ?_,hL⟩
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hadj:(graph n).Adj u v:=mem_edgeFinset.mp he
    have hne:¬(s(u,v):Sym2 (Fin n)).IsDiag:=by simp [hadj.ne]
    rw [hE _ hne,count_consume hc,hm,(mem_mask _ _).2 (expected_mem hadj)]
private def pairCoordinates {n:ℕ} (h:Even n):Fin n ≃ Fin (n/2) × Bool where
  toFun x:=(⟨x.val / 2,by obtain ⟨k,hk⟩:=h;omega⟩,decide (x.val % 2=1))
  invFun:=fun (i,b)=>⟨2*i.val+b.toNat,by cases b <;> simp <;> omega⟩
  left_inv:=by
    intro x
    apply Fin.ext
    by_cases hx:x.val % 2=1 <;> simp [hx] <;> omega
  right_inv:=by
    rintro ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff]
    omega
private theorem transfer {n:ℕ} {a:Multiset ℕ} {C:Multiset (Cycle (graph n))}
    (hC:IsCycleDecomposition _ C) (hL:lengths C=a):Realizes n a:=by
  classical
  constructor
  · intro ho
    refine transport_decomposition (Equiv.refl _) ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨_))↔u≠v
    simp [Nat.odd_iff.mp ho]
  · intro he I hI
    obtain ⟨r,hr⟩:=matching_coordinates I hI
    let q:=pairCoordinates he
    let g:=q.trans r
    refine transport_decomposition g ?_ hC hL
    intro u v
    change (u≠v∧(n%2=1∨u.val/2≠v.val/2)) ↔
      g u≠g v∧¬ I.Adj (r (q u)) (r (q v))
    rw [hr,g.injective.ne_iff]
    have hp:(q u).1=(q v).1↔u.val/2=v.val/2:=Fin.ext_iff
    have hn:n%2≠1:=by obtain ⟨k,hk⟩:=he;omega
    simp only [hn,false_or]
    constructor
    · exact fun h=>⟨h.1,fun hh=>h.2 (hp.mp hh.1)⟩
    · rintro ⟨hne,hm⟩
      exact ⟨hne,fun h=>hm ⟨hp.mpr h,fun hs=>hne (q.injective (Prod.ext (hp.mpr h) hs))⟩⟩
structure Key where
  t:ℕ
  f:ℕ
  p:ℕ
  k:ℕ
  deriving DecidableEq,BEq,Repr
def Key.lengths (v:Key) (n:ℕ):List ℕ :=
  List.replicate v.t 3 ++ List.replicate v.f 4 ++ List.replicate v.p 5 ++
    (if v.k=0 then [] else [v.k]) ++ [n]
private theorem shape_eq (v:Key) (n:ℕ) :
    (v.lengths n:Multiset ℕ)=shape n v.t v.f v.p v.k:=by
  by_cases h:v.k=0 <;> simp only [Key.lengths,shape,h,if_true,if_false,← Multiset.coe_add,
    Multiset.coe_replicate,Multiset.coe_singleton]
  rfl
private def unpackRow (n:ℕ) [NeZero n]:ℕ → ℕ → List (Fin n) × ℕ
  | 0,w=>([],w)
  | l+1,w=>
    let p:=unpackRow n l (w/n)
    (Fin.ofNat n (w%n) :: p.1,p.2)
private theorem unpackRow_len (n:ℕ) [NeZero n] (l w:ℕ):(unpackRow n l w).1.length=l:=by
  induction l generalizing w with
  | zero=>rfl
  | succ l ih=>simpa [unpackRow] using ih (w/n)
private def unpackAll (n:ℕ) [NeZero n]:List ℕ → ℕ → List (List (Fin n))
  | [],_=>[]
  | l :: ls,w=>
    let p:=unpackRow n l w
    p.1 :: unpackAll n ls p.2
private theorem unpackAll_len (n:ℕ) [NeZero n] (ls:List ℕ) (w:ℕ) :
    (unpackAll n ls w).map List.length=ls:=by
  induction ls generalizing w with
  | nil=>rfl
  | cons l ls ih=>simp [unpackAll,unpackRow_len,ih]
def verify (n:ℕ) [NeZero n] (m:ℕ) (v:Key) (w:ℕ):Bool :=
  let rows:=unpackAll n (v.lengths n) w
  rows.all valid && consume m (rows.flatMap codes)
theorem verify_sound (n:ℕ) [NeZero n] (m:ℕ) (hm:m=mask (expected n)) (v:Key) (w:ℕ)
    (h:verify n m v w=true):Realizes n (shape n v.t v.f v.p v.k):=by
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨C,hC,hL⟩:=certified _ m hm h.1 h.2
  rw [unpackAll_len] at hL
  exact transfer hC (hL.trans (shape_eq v n))
def keys (n:ℕ):List Key :=
  (List.range ((n-10)/3+1)).flatMap fun t =>
  (List.range ((n-6)/2+1)).flatMap fun f =>
  (List.range (n-4)).flatMap fun k =>
  let p:=(edgeBudget n - (n+3*t+4*f+k))/5
  if (k=0∨6 ≤ k)∧(n=24 → 2 ≤ f)∧3 ≤ p ∧
      3*t+4*f+5*p+k+n=edgeBudget n then
    [⟨t,f,p,k⟩]
  else []
theorem smallish_key {n:ℕ} {a:Multiset ℕ} (hn:17 ≤ n)
    (ha:IsAncestorList n a) (hh:a.count n=1) (hs:Smallish n (a.count 4) (a.count 5)) :
    ∃ v∈keys n,a=shape n v.t v.f v.p v.k:=by
  obtain ⟨k,hk,he⟩:=one_ham_shape (by omega) ha hh
  obtain ⟨_,hp,h24⟩:=hs
  have ht:=ha.fives_threes (by omega:2 ≤ a.count 5)
  have hf:=ha.fives_fours hp
  have hkm:k ≤ n-5:=by
    rcases hk with rfl | ⟨_,hku,hkm⟩
    · omega
    · have:=ha.five_gap (by omega) k
      have:=Multiset.count_pos.mpr hkm
      omega
  have hsum:=(congrArg Multiset.sum he).symm.trans ha.total
  simp only [shape,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton] at hsum
  have ht':3*a.count 3+4*a.count 4+5*a.count 5+k+n=edgeBudget n:=by
    split_ifs at hsum <;> simp only [Multiset.sum_zero,Multiset.sum_singleton] at hsum <;> omega
  have heq:(edgeBudget n - (n+3*a.count 3+4*a.count 4+k))/5=a.count 5:=by omega
  refine ⟨⟨_,_,_,k⟩,?_,he⟩
  simp only [keys,List.mem_flatMap,List.mem_range]
  refine ⟨a.count 3,by omega,a.count 4,by omega,k,by omega,?_⟩
  rw [heq,if_pos ⟨hk.imp id (fun h=>h.1),h24,hp,ht'⟩]
  exact List.mem_singleton_self _
private theorem all_realize (n:ℕ) [NeZero n] (em:ℕ) (hem:em=mask (expected n)) (m:ℕ) (ws:List ℕ)
    (hk:(keys n).length=m) (hw:ws.length=m)
    (hv:∀ i:Fin m,verify n em ((keys n)[i.1]'(Nat.lt_of_lt_of_eq i.2 hk.symm))
      (ws[i.1]'(Nat.lt_of_lt_of_eq i.2 hw.symm))=true)
    {v:Key} (h:v∈keys n):Realizes n (shape n v.t v.f v.p v.k):=by
  obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h
  exact verify_sound n em hem _ _ (hv ⟨i,Nat.lt_of_lt_of_eq hi hk⟩)

private def em22:ℕ:=0x3fffffffffdffffffffeffffffff7ffffffbfffffdffffeffff7ffbfde
private def em24:ℕ:=0x7ffffffffffbfffffffffdffffffffeffffffff7ffffffbfffffdffffeffff7ffbfde
private def em26:ℕ:=0xffffffffffff7ffffffffffbfffffffffdffffffffeffffffff7ffffffbfffffdffffeffff7ffbfde

private def ws22_0 : List ℕ := [
0x77a40755fa26825eac08856c6cecbbdbe147b4be74cbeac30d7ced89c69b2ff7d1a5f9d5c9ffa7a179bd23a243f976b62efe733acd1b9af5dd0add3bac53d44b3bdbca170bb424cf769b4c53b7a9ff88d4789d9b4523948f0aafbdbd98754706ff0194d9533d3429db9c1712d970b73bab2d3577a63ca2be0a185,
0x17768c63952d065db17ae6effbb128d1a6f9c50371f55bf2a282ffcbf2f53cf7b76c0a00471ffb2a2b561cbea1abe471d7ba324138f3044b948e98e182ac5ea275f5ff3a9d96968aebb17c76495fd8bf7a6f3543b48ff8010d4da31aba6265ad4b172ca7a2ee3220c74625b26dde6be4a79e2e9d340d20df79ebe7,
0x1ff9c4d74ce49b563c69290ce51287d021bbe39c79d2f39115b299d6e0e4d8fcede61fcac970954fa19eaf8c968ba977da14a2bedade292f2aca7260a696873a9938b9422d68ff548553ac720b818c84fccbadd3d363e6f2c051d9e87c8f8b1d5ce838f5f85eddf50db3871ef42baeed90a0718cbca37e19816dbb,
0x7e3de32c66ffccc437e8f169ef34a36cb46bb2d973ab6233080b64200bd79cc43caaf5b4d474933d946c90103cf95eac725dccfb78db6305b87cef4738a092c45cef4b9c80cf19b4648c0edd2e547fa788dd9b5e7752ce626442752e7c93894d5172656d9604f46346a3b5401d62388d6370df90cfd07312b435,
0xbda7c1d0179c8303176c90497a3bff6f80c492eb476eee12301495b9d44d25bd9809cb99a677d4390d57cafffbaec3284a781c6a96f2f18e9ad7879cc9582360ffd9087d5b3490c0b45de9904956a5533b9d258ba911ea41fca1d34819df54778d203e28ff1e9f645261da62f9f114e0f218bb40d210655bebfca,
0x73b153a01c9cbf7a040287ce911b7a9094e133d35aa681e3a01afe04019e722c4a30b97e127e4543a4261ec8c787abf7b9d0541ef1c18d8ce27b0fddab7dd3c2b3a3657b4618fccaa13cbeb3def703ceaa13afba153fbdb85fad09831b3d42630b7e8b541cd9dd3271e9a70e8eab47f917a785f463ac9842003cf,
0x4401705c3fbcd5be29ebaacd60bfee0088ef1065009e9a6e4b9a48fe2f7ddc59de8a41c7a6b8affed337ab4cda5da884367b2ab3b182c6cbc7dbbc3b7d3fae37b60993f08eec755fe93f580a9255ba5344490f840f7104abb071cda06b7a593c95fa29638e334d57aa73f144bfba058be8cd40e82f22105e5f240,
0x5ea1604abc1bab7f688b83a64c0043d8d6ef2ea16af0e07ee70bd88ca37918ab294a6fa1124708c8e13d414838db692c0b12dc998827a9f22728e6de0b7a9d9f608cd6526dd3a400805d036bdd1de909a25882554490e0ca4d561c19f9cecca839592f5c7b9341df877e717cd445b9488bf4e25c7916e4a260cdc,
0x180bccc73d18e242e62393bb321a422bf8dae98bf9c54adfe1be5e73f31621e3f497011a08b544d74868f71b662daf3f66e7bf85624fda6f55a74e349d9bb0feb4bf0e5198530909f75940c911f0c5961f70b388fbdf0e34d654c2434bd506529b54c6f2a7703e97261262e42488d030c9b2fab04609bd7df8db4,
0xe63f7a826f48cdf2a18db32c149d284d790f3a7476152edeba850cc07a328f2642257d90db3aa5b30dc08497329e37e33031fc3944baa666b3f572b3f30738ff16edd58abe2a24a625708e8834470ede2bf5e7c89702e1760966dceb6ae38ab0f31d17e059e1e101dd90e09742c71cdc763b1ffce3ac6f5df29c,
0x8a5c6597a2a28731ccd1094d01d23a9e2eafb17ace369a943ce0600f97bc418702d3fdfe5f3a41df2d5a3d02b6b21bbc4f8876b774f48d5259db1fc3febe98492c862b25cf7e725e2b74c2f0e0bb65959b7d49283f93d8e176118d5c393288000c254416cfbea370690a47e9c989ba02616c5434fe89d75c7e0bc,
0xd7accbc4ea2ff0a3e91a7d3254bac289241da382f12a16351e2182ff1eb6ce1ab632c7ffbc535f29ecd14bd24b25e905845568b4cabbd3602cf87f18d66f34f3ec7dd7a1e175c1f56adfc1a4b7bbeaaee061b9aa9e98b562fecae1ee21fe710065e8687f6b8e5b2a776a432de948807b9d45e60f9799b13aa1b64,
0x19138614cc33469c2fc8be8085c816137abce56c1576bdf1e0ec3d67bd524b486712f301629cff2bf5d9575feaeca991c5692fe5bea525194ebbe82099e5a3a8d18d9675ee29478cc827addfdb206d0eaf9b6966e46a7f95a24d6eaeac18b1a3c5beed6f07f82e6fe12dffe1b1901ba3cae81f94a44e6fb591ecb4,
0x8ce814feda27db8c5f7f743184ebf9cf498950f1cfe3f866145a71f68570896cc34897e5b74b33a1f2b8563d3f0a4f01bb869e254236eb47fb0080c6a1404f6b091650ccd79e1023e52be9b5343ed4925652376fcecd4140eaa74bdce6a841c6f60bbe042a55f44c5232ac6f043017d32b391d6be87c5a58ab6a7,
0xf65f1c44c3195b24ba778a2bb65bc1dc048180180f2c8ac0b5f16b31ab79a89c10c7ae207c9f262bb0182983eaa8f269a208d21700813c21895c46575494f0f0248ab4ffe426b41dad7f1d6d79614bcd9f42494026ab16b4622d847d38edccded3e228b74798b633af4385aa8f438c899f317aceffef5eb96837d,
0x1f3779c58468a9dfdca6e35c6287d05bb15ce452216de29c8d2aead18980c544cd2db5eab7e278687b3ae82e80bab51385e2e34d3d034c63cde7884ee2276630e34da5dcf9246f71a7b211f4c469ee0abf6f6eb9e1ab2d44c6733f060e88f198230e3056027ed20a201eaa2f19a0a5a519ef0b9df7ba6670fba09a,
0x10bbf5dd90de06358dddceae223ac18bcacc41bf3b0f42400fb5285e62138bbb80d78f8a4f48a7c9390000931cd3d06e62bc691c3c203edb17d3d8038572fb0d792a562fd1d80ef43f803764b1f54fc371d4614f05000d04a45b6c6d8aa5542f9fe091a1d0c9b5199ce08bdccb40a1f0e56cb1d8d15af0d43f921f,
0x105eb1b3a2993030cff3465c4a1e0e71066c67c997995c26db55177d031bc8d6055856508b7757b8f897888974d725f5c6893c9a905003d938b701701194ff0618c87d310d5b803cf47151ea804aab003e41c61504b891d0773e6304861a884a651ff167fc9450659fb6d2f766acdb88d24300b57ac6b145dca269,
0x1c8a4645c4c2b94e59d9f9cc8d35a30e965538171ab6e28ebd2b5a35acb2f90ecf0f8dfc9e24aa482b05de2eaed6cb05911731d1743c0948505eb14d52952509aa24abf5c4c15e7ff8b13da4a389e04c6c98a559a88f17409a5a24847452e88d073b34d1d43baaf51e1942b73dd20effd662ecd754b99fd849db02,
0x124a454210e52165f87489e62bf8e66a2be7f9b5d270de5993b4885958a927245c29811ae752dbc7838ecd447c10330918d07f399374cf7cac53e650349a993269ff9ce733d7e50cfedc2a55d7f021fb388497861acf637561507283f3ff0e648c1e33eb78013a13be36dc68fb0b911016b7ae21a09c6ec2067765,
0x906f30340de29efa105a6bc088ef42d908e52f35b4c1ff6211d0a79c427274ed17a6aceee0a0c08230223e9478cfa1971773fccf91bbd226b36f915703d95b396a26fe0dc34aa8ca51a5becb6dc46be449e5e2ff9c13d11fc236eb17c84fb8fa25414154f77c01398b1347cc0674f6711cd5513994846ddd0c317,
0x107bf30805eab052cb1e94c08969dda8b5b83f07ce765218d67b98f708d77ea04e8a92a5fcd845519daa7ab2605ca8b37172fa64787c860cde38dc944e9391b797d4eb40792445647041ceaea3ffe8e13deda89c493f5769e88010f2a1406c9e0f979334307b160a689ea49423195c9d8efaa57500eeb7fbab736,
0x1e358420533091670907d682635f3be30f2f9daf31fcd66acf7450820ad038c19a06fd380a7781dd15974dd15fd0d440b33d9f1b4253a5521d26df4063d89f25c82fdb3654732b6bb676b5871b68dff289a3f04aaec21d64da4d2b0cb30abb7ea58c68a1530182dad442e46262864d84fc2815aa02e9f63f7e0db3,
0x423fa54b7e87c844448ea3758cf178f6fe48a54e081d824ad920233f784754ace152215dff5084fc7d5037851cb1b9b25537516a39d1f24cb4d0951d208767dcf394e64e57ac5d59f9815c7cf0b19df2fa446c42bd797a19715091c56180206fd78de5ac2ce6601e2c104792643e85f99a6dd88df408e355c1d17,
0x1e3b842f7d027ce3c918183b6314861077cc9f69c049003b582612d45bf0a69a545552a5a50c562b6ba2c157574b2cad3bcac06bc79af0e1896e6be35067c5a23a7c86cd21364983e8041938f3f439de9ee40178de5eaf75737c2b59c376e3e8e182fd456e7b098d2159b6dd7ca9b74aa83588273fcd1fa8fc12b8,
0x98630a3c0cf31988e43ccd06a9ee1e605f7d5705e0d81c733f4ada073e2d24d3341fdc706ee3fcff24557bd1d4ff73d3a13edf1774407a4466635cefc2b7a520b5cb7ffef0b04a880f009f806f4f91a8ef07c1a1b9b5a27a860dbc4aa6f799edd5b1320c857c6ca629a9baa877b0b5f00f712546dbac510175e5b,
0xdb4edca0704842e7a998356d64c096eab00ac06044d916f15fb50daa86016151d8d1485e8c8f4c819d21fedefe12646bb1d44394149edb178ff72b72ee84053eb4d7e3f9973d3b713741008a17fb977b5d7eb084e16cbe723145024a7c78cf8bba838961262d39d58c05c8eff23ae0c5318864dd7477d70be60b5,
0xf93ae4543d9b5ab4be015cfa6c2fc1170fc70754bb9a4a51843f29f30da10b3310d92365a379b746e28c190799d41727d4c0921ff84014eb122843441958a96969c7770c68f75ab312700da23ab37577b01b8596a003b57907f8583208faa04fcdd312dca63ea1ff312845c23dfd34beb273bd9354bf4c1fe301f,
0x36150096081b41618de36cec8bc3225b2c44eaff68c40dabce1b98bb816765bb8aca585b6ea27e5ca1c5c2eb022846d5f0ffb0666f02defd6894cf121af37c92a44b62fd93911cce1a8e31cc8aed8ca32a74cf266dc46b6de395bc2489551e1e58bc412199663b130d05437794b01b4c0bad708abd88e7f8140a0,
0xfc52359b44052bc8eba34c8b0c4bd58ee1dcc8c3af9d2e58ee4bd4105acdfb85f1301e0e640eda1e83a4a7bc505b888e8b3c35b0263ec3cb94a8aa4ee33da2ced4d7d224b603b0d6bb487ef1d733e674f4a1592269b6dd7524a9c448c597501b86f6873f2720cf44ef99699dc30b32b2ec94b7dd276aa281e3f7f,
0xdf3fec070d871ab03336b8283f9b8da3034d14d5359be0cf553bd5aa62a9ad95de017b6f008b2afa1c24310c79c14927137eca93fed80ea534480971831976642076cfb6116713eb467ada919be6414a5230ff9436cce79dabe086f10603539c12fc1deb08158f73b8102f5aab9c84defe2149ae2be10f429963f,
0x4f3385c8a39c7d6461ce293aed5d814e894be7f3894c7ac6ffab34cbaf33d89a1112386adef451ca37afac52add2f49177ac4a0920ccd70f58169dfa70c7211b6549e39674a9dd83be400bb61550d11cd479eec15eca56418b153cb16493aed99e3c7a4688df2a513fe6035c40309bb061a3600736e48628e9f30,
0x77eafd195b90f7fe68bf9b88bae9e80a3d0af57bbc681c770800208a466ab4d6eade9d3646df662127bee071a82161e7f8e134e744ed9bfa82f1dcb33eee7b6fc71836d0434ae2b492fe6fa930f3da928d109360ec022bce703b24ca8b0aa67ccba4a04efd97c7517202ee02f457dda1930d040590c271463a131,
0xd1719d988e1a6bbad785471bbb0d3d304a34ac14237ffd8a54c548fc86b55ad99ac5560a0d15d84f96eb5faf0280ef9e0dd9e126974ccd0b299b315ae048d78190af40319bc0dcb3fff0d4679768fb761873ca1e0295b0f05f3d155f83a471af292407b3fc9708a668406d72a22e24bf8334b3a49a543bac6ab81,
0xd3ab966bad10fcba0da6b188048a11b9bf33ce26f56b95ad31aef618d276a1b06006d11583a87e110be4a1a7d1c3cc4d970058df28924616786998f6af3f597b5ff8defca854b0ae1e22dce1ab448660cdf170b7b40b653d47fd616d83aa8226be9df07ff209f2485c78ca9c44500c9f9be78fc13a2085298fb89,
0x878a98e44238826d0fee84c885fde30f4ebccccb0af58c0b1ee723e5379f8be5017d5e2472ed7b7daf66131d789461f416e291eaa15ead857c2aa6a02db8043395a3800d601d3c6038eaf09b20434133b27d0cb29772f83c965e22ea681cc9e301bd4db2045d5b651a68a012b908099546b90ef5c9add38036466,
0x13b21340c1b0373690c447d54ed9228ad4eee1e9dd4764481fc9191ee61c748bc183b2485994cc10eb52c3c5bcfbbcaf5403bd052f9d41b03767793fa64018da09257bc7dfbc0190b7f23eb7dc25eefb49fa936c764f7b005d7c759a6a3fa108eef01fb551bb958ed0bc8e415f4a550a9e10047414134d31b49996,
0x16fec9811c05411f43b9f0cab1f8f32b0b346c6d556924484b5c910e4ecb3e24cbbde0373bafbad62801750eb1eb2a49f017dc7140aa7dcdd43603c729d0a5e6d66dbcb53e5ef63027e060115a9eef3aaa1e6ce95d6723166faf7f3a365a45d12d31fa946d5addebce8007e3d1a26612201824fc1372520571110f,
0x1e0b3fe930ea3fc2f448f19b95e4b2f4025a3c1687588582d178a5d96986f2ea920bcc6b04c34027366c3100fa30764bb3afe868f252ca94c809edb9d9126fa61731eef98bb73e2cc1d521c27e8819730cf0422b4461d170589099fcad57386d1092bac3b0db284ad181a1e3ccc668bf2347d1ffe43e04b5d04fee,
0x1706e7c78a6798e19a9040b52d514e4fcd154f45fda2b84eadd96660e442003ffaabd3508d47582a817258a87ee11626f8c96a1a051f0786508b20b8f18ce028d8f3468128394fa9a80ae123167733296c9073ea1a53e0ce0b06ba3527fddc3a0b54f96c75cf040b133ee9a7c01f26019561a636b56a42d3af1fc4,
0xdb1e25e4590e504d627334efbd4afbc89374aea185817e1806f2dc2d699f14a0648be785cd083ac5a40d638bb3fcad86698af1a42a6fbdb1648a14ef22441ed12e9d43e97ac8ae62e0b71d57cf7234b47958cb2f4153eaa41b8d7e9624d2636e9bd82667fd8b9b88c151b88705f45d8936f93b747db60478d0632,
0x1c4046b9e87fc6e0e474ab6184ad10f32dfc8c9522666ddc79933d1bb1fb387add4e7c231804a3cab43093f3b7f02d4380c41c75e250bbd6548251a818be5cba98b82a56278529a22c9976fe4a0058b4b1a3a8361811d99320a3c58b2ba2bddfad8b3d2e643783ab937b213e41cf221eaff4a801d70cab22568784,
0xc87e5c487be3ac6da8fa1b381a7260c796b81e16bd15ab0f5b339b8348063542ff904d60b67012893cc232a1abcc91ea158af1f3ac72506117c8193f7cc417a9f4df23151e14caa9ca040b661fb3143f9727a37d3008bec60ed02ad6f2f3def7b95b74b20291b20d9779997e7f2febcd95ba7b8dec4943c3e93a1,
0x18d43ac6629d647ebd95ce593ab5fcb69de1e1c93ce741dfa2ec0b64fe7bc7a840c006b6278e1a83ffa830c3df432213a5a7de540d4a0955ce29d39b57208a9adde8426a2dad9659eaf4f76dc77fcbd185e06bd12392e90d878a8db37b796b4cbae254a60a79cecbc30d4e43c1cc20cbc77852381b276dede22e3d,
0x1150dece82dbce78e15d573f10bb1e757e36bb80bdaa06fa0a8fc500c84152cd2b0ede3168eaddacd4f7cd8313912985261c86023a0584398dbf6d8716cb6d29f21730f045c9a78365fefb36bf4ad63343ad6c60d415282e76e467d38a6c4c2fe2286c9b4569ab577b8231d7ab1457a30c11aba056b4afab0cb69e,
0xf805eaf2039c2c4b53e4cc5a77071ed4588536425706f6b717ccba1879001d6f5306415fd43fdc1dc1b43dae736a66f13b412b109c7c9a0e6623762d23b6948e3c9fd691bced70e8c8113acd023dd84c39818c90ee113ec7055957228f997d97de90ffa0667b3abc86744df354f27bf52425a68f0cc87db175a8d,
0x1a8634871ee1c29cf3c3f31f0788a34a88ce98994775775df72b8d373de04774c27487fb81197bd4ecf40a3d1949a75d2ceb0e7c60bcf63d1c2d3298b1855447f74e95a377d476a607d308d692452cda9b658b09dc4f641ba7276464d301d24e8931bf7fcf55f91a5ca266fcaeffcf0f7dbefe20dfb79f77d9f272,
0x21084e5391df797c3c82c5ca593d3454b8f5af604187f9a3f66a9df5972732db83b1541c95470ca99a79fff21b3b485ffac42957c7a24060188fb32fdc948ad35174c2e384235e31dafd7f7711b86f6f845e654fab895e7d037dbea2836e0c7b627d05ae74157051057d3e3c894c07cc3e08a5f259cf4be93eac2e,
0x1c8c54a6fdef18f0df2c4a1d803c5379d56b6edf04e0a403de0cf392116b4e2f10cd671c9d2fcafcd2120c0ba2f36c65d89234e0920ea666235fcb25360116af67d035b0a7dab3214ddb2c7277dd0468951a5a2582ef7bcb848d53aa0b312c2f240b7c808e508f692f176f86cf6af296124526db1da63530c4e248,
0xc49cefb5f7d4c047a2acfd608ce714fe833aa1ada71c79177aa6aa8b8a1addcd8837b79b14c51c42c9d91a7650e992a60da4b071ee604441eeae48b0199cd97816d54fddc54cbf058dd8122dddd4f7b2049971adf00a7d02bba4af47f6fc7946bacbe5146e14e57f23e412932a37ebad9bd71a183a789266d1e73,
0x1286dc30c79d5f7b8fb2db2b892c4b1f6ddc2c2a2c1e2db9fc2c8957810d7ad6b41f03710c18214d01c3a451415c237d7fa1e9bf1770bdfc2116ae33cef2e53a9738b9d1ab27db0237bb4675f14fb5552d1d2f8b8dc1fc585d0ae8d3fccafd3f9aff26e44372c7c991e2d18da8c82aa58d58af79c7415abc24421a,
0x157ba6b74e526b124142b76f608a744b1c7b96c2b1439ca7362e540d4f7945d79bce63c3348287f8d80fbe63bd31c16313ac698154ca6f651de0b3c2dfd5f23ab6cfbb80ad17132dd3bdb39e1364b4576ab5685223827d5c566368953082ecacefe28191d92e2d6c85b26bbb8ea6ea94d952528a67fbe5dab05d41,
0x83a130e12ba96d9fc77a4882623b8a78e79a30d790e7e7f1b6e694fdd24a002773cbd7d83791b10602d95085c6d28fa89035a9a670155443f1d4149ae7b4d7e77e076e0ea5e824b9344b5e782c4ad6f64aac3355380093a2ef7bdecd6ac039b56d8327c6bb1807599efe3acf5e055c865b003a57c9697d009100e,
0x1dad3d215ab402f4c7776dc8b661334ed8bd3c406fd9423f747ff213ba7a3aeb54fe291b99b8b3ce34b26d8ed5b7d70d03039abd5061d14e9b55cee26c4ab87e622a65873e60a9a7e3d2041e0559c5c876d2ccb7626a0b1fbf0258c4e565fae78ca0d83e3d68399f0bd32d9b25ccc7befda84734ac3fb7b2a93606,
0x2965290011df4253b04c0bea84e64ba0503175151c77bc807711d9867c7632024e9172c616f686d1e5c5f0e9cd24f560f19896de2809eff29f250c967a0bc39e61ceb89d6e5c48c380606598c0119117b1a4108a05447a4d3fd2c57c56482d559b1983f3c57b816cd0d11f04bd9a41086f8a90b4152f2a0be04c,
0xeb3c658bbf2af5ed5204e246e0dfbc740735c21fb09683b1509f265282f12a021732498f21f5f126e021e010b283baaa91e8582f79b2f19e6d71d0479ed1afb1ba9edf3476dab5dc88d8fd2de2a3e2d015c9be75771f8b4ee643783e5070e1510a04a7adfe5472b9dbb7647ec2e115aed851902b115b409fd80f5,
0x58bf4b5da60ea96ad94bd70001fbf07d82a948f99fdb1831a3dad9d347a9242b7b133d3e2678a99001f55eb8bb308ee295391c73149e03da9197b7648872f48214d8c00e86eb68cb3b527a7c49ad0b48e5c7cfb3819780461230860734a2a4e99e85e9a635518708e5264e7e82ecd32c5c7f6d73cb104cbbad1ae,
0x18e91134f3f350e3a34a1da27fcd69ffffe4923803a12f04a9be563e7a3e61b57d8af32874a47421284d11d0f81660c4d09dd5f826d8c2051205678818f61fffd4f7752b01c018df9e9b552f7c3e7e33a1e473d7c1052e63e4cfa7ba5a04b9ab3d2ce1c06fa8196b19c5e37f7c00ffd544c88c758a3f59082b2989,
0x6181f4a9185a26c84fe448d5cad7ae1d7cdedbbc33a432a4b7ef671f46221b1398829078d1cbe559a3d68d77ec78dd7ddd086ca9ffcd32e8825cb9668cbfba82ff327ce724ae425cfcc5dc1385a3ef751231196e5b9037e42e235cb8c89ec612c9fe481881304a2e750078a55ec32712975669f81859e018fe14a,
0x1e072a9ea45a8ce3a0137823570397ecc9cbf15f5d797093059a30813d69aef0d90f7febb21510207fbd8afd86de740f5326bf596bd07382cad8add43268020fc320a6ac9c02b53802193c4c4961463e6b4b173d201ca146f0965f369b8ca2571c805d89e573c32399c46026642010c2baca8c574d187bf406c63,
0x874ac58636e6bfebc0d02fdf34140d845ffbe83abf2f52e813ee6d059710808005c59ddcf7003d11c0d8d01ff0312704a40c6398496b4ed5eae1b3bd50e80d66b2402fc4aa662f14dc87721b6305d5b8cf72aba210b2ac6ec7d177810a9ed6a909cbb1c86546f6906eec8c067fb0197a6fc29bf110feff1bfdb9c,
0xf8c41b800c7c7ef67553531514e92450feb8dcec6b3980c25a4328a399aed8553e9a22dacc9d0b900e6077db22a6db02148c057fa7fbc817bc98b316075734136d2261c72315cb53a0c87d2742b561d26db83445879535c7f26316834464a43f22565749b1d288fe613e66c69d388275fff8d38696c3f4e083ca1,
0xfe4824f80dd0e13f3cbb89ab585ee65f9c2bf2c0770f5d4acb612a32808fa6512cebc8f65eaa4d3d504fb7ccaf77932c091f0d31690b5337b76e71476fa23d1180a063763fa86e9ba09b085cbdfb71a5bfeba1d95dc1aeb61195091fa06e31dc3c372a0ed8f161d4ab705f8ab94e4e095c4a8b320e9367222fc3a,
0x13fb3d56f57f59a066bcae1347d0e8ef2247aab30c69a959d8b6c8a7d5af5ec92769bfdd0b8ef8cd0aada0d998e22591bc1ac4a63519282eb5689f736aa49a0771d9abcb106458ec32d4f866a4d2af5d5c1e5c7eb00811f7e2e96801aa4d224c4719644d47b183374f81c4d8e99ba3a283fd4e7801ddc89b69601f,
0xb1b5bd593a1f8d935aa3bc95285ce5eaac44a4673f526f4be5eb796153eff9bcca1277a9fabb168c4a85259bd89be15a7713b3d15b89d4805ac11907ea2aff649ee9542a749e669cfe8896dcb39ce0265160867a3368220bbbddf77244f59fe38aa568b3ce36a8fb4a3b3d814958bdb27b2e0f9fde5194248a2b7,
0x1953374ef8ed297269bdb8f26acf193ee180543ec2d6d9d0ba3965db343d925add24dd5bda993bbdcf1152f0150abe5d48f77b39cb8eebb6dc011132dabaf1395a79369a35091b5b9ac46912e3a5acfb2208a062cfdc19e5a202adf730b4e33cbe792271758d05657769bde86d83bd80cd4fa0c33eb02a1384dccf,
0x199a2a15a83b0499e4f2d9b3b8935697ddb09e1792383f71cb4d43922aece0a7b10841199fed3cead9ef1398f0f7e672665d4825263cfb52f23a48699eae044abaf01bc16041ed6f333e83bcb66b21c54a1a1ab910685f09f506dff196e81a41e9ed0750c72e2400f02a92510e31ee3ab1e806a0ff0da128001a1f,
0xc8290f810222c719913d7428ace1c0f547594984d394842aa470a32aa15cb1c6d9ca798ef5b7040e814d23c0601b76a94289b4a143ad9903401a1fd2956f33fdfe3200b80de008ef404c86f67288bda0d6d19f494fef834a49e4af5426fee4a826bea1511bc0d1ee17a7057373ee628011d7d38d1e96f453cc97f,
0x1106eac74b2932b1417fd5ddfc9b82273467b1e6215183997518a2804e4217156baa7a5a6bc6a96a3434a1d771c91c51e7816cc3bfe91dc931c1eafa82b3f9a98c9131d130c901fcf52c8232a5eb5d96c4264805656c2c65bb99f126039cd709afc96ebf03b7da6b1ac2bca91cc32f6e70d511141e65054653b21b,
0x1620c76d8f9f63e8f83199fb12dde400e7b9ce3ccb614ff58c22ec003bd1852059ac375d4bf1ce9548dff2a4e5c6654bb0ceab3ce7cae11083e97b9a057c9f53718d8e25d15c4ed60292c1915d7e80c4146453f7f2233266be92259b70bb23fc64c52f0b873462c50ba5ab47c78ba8f19fca74242cb9ff395bb215,
0x96d5e66119a586b6fe1cd107ba1ea37d256b0e0434f3fb6cbaf3d03ba4827e687f26563926ec5620177c3fe8b693685886e7e7d06166bb0e86ba4d75ac6abbae6bb3e44fb99500d1a7828e8d843e0989edd0f0fe28bf27e8da21925057a3e6f827143ba193c22692dd94d558ae8a31ff94c6a9e274ccfe6168004,
0x1908e945328718783a3b5522a6a3a217f26acd95e1a9dc6b49f1d0fe1d1da86e21d71a3459ac1238ea991dece10e980f8f28c9079ef699a56748110ec117a829e200a855ef8f0659b7fd81a03ccd671884cc629fcf9514065977b7e918de3cd4edde5aa3e9a2c84b1ced080536674bc91ff785fea4a7ab8b20e547,
0x11027686cbd7def536289c4d969e2d4370c5efaa29613b14b41e2daaeed5164b35c59d5b7d3e7a62516133515a2bf7bd207843e96a05121c99faa01ab5e436961b64854541acbe113d6e4fb4b41975b073cf8ad556da055cac8a4271bc6939cdb5f5af31e569574496e9ea80cef57c6b6f40667ab31e4dd24873a6,
0x7c0b1435aed805c5f6370ee22e060750bd4e47080e171bfdc8dc925104b02b6c0b37bc9d61915bf57b29d112251f766b70926249ff70787569e3d862585711f1d761862818ec8bb2305f28697398e911bcd9cbbeaa02cad08886ee245761a0263974d4fb38ab10528357e2e17ebb3f3d2fb5d3439cd545c2219bb,
0x25118ddc35fcd2eee2ebb33b69e31c3ac5a915ca85d7e5e3b4b2606b155cbd6219b8eab0b3ca87e39f2c546604ad32de2cf58d191946b5d7cc63842d5bc78cff4fba0842e77aac98bc2989c453ce7903f817317df9f52f1ac3aa9c04a538ec5bbdf2b7f2cbdd4ebc61c5b155de1094ebf211b1c9d06a79f0d99a1,
0x211d77934edf2167163f2a96cd197cd0c8c945f7f93d5be759edeaa92696ba4a6c422612cf4a7c8064cb8c2e7b1d5e536ab2df545cf1ed2769a88060049b0e567baae07596068aeee1e47e44f64f364d651a30b6d2777376a27f16c8738ab1a7b52612bcf2c61806bb014f03f1e1881bd6af94c68adf75ea2cad05,
0xe543af5368203fd73b5f52980e8b3c26b54ac89ceabbe01b3ca3ccc4a5bf8019746d4d83b7f0f21870ca116235799033c6f96170ffd1ecdf4972ce30f5ab99d054e0404bad99093e11823f430a1259426d9f35c12c351ce3124dcd42e2aca58eb4c1bbccbc44b0f9cd42235b9f4774c203bbaa2cd1210f6a934fb,
0x48b2db4f33efffd8a61dde5e13d2b1b8c32df5dfd37375ffa1fe6b28614f61c5e126632018272855c2d29d1c7debfda8409bd2d170029238078471d6e62f9586fde981a3cc80906a78f3fcb301ac0b799b502e32bca82b2439c5a76882c39b9b8be3a73ce8b1b70b12ddab1fae8deb3f09e507ae6dd821b6015a8,
0x10600baa9e52ad59db7f796ad79179e99dda35b6d00a5c34b4bc648445f90255f0bf6d849455d9ee3d194f1a40ea039bc1b5a78f3712215474b5c74ee0d4c8b623a5306be031c6294956855a934546221272b56fe771e8e3b1fc9382178f0a769b62a2e1158f4c135af317e56e9c79ac59a8c23ff81ef9c2094bbf,
0x13d56da5f12f9de26d8e119087b495154bfb5ea9fb281fcd0582024a6caba4522e9801e0c733ee64256f8055553b78f619814968981c05679055865a40109fb173340f203de278ecc12282394376a6a3f7660ed7a813486a22b4d90078d6736616e36c560f37eb8030367848af2dbc391368aa19364dd634f04daf
]
private def ws22_1 : List ℕ := [
0x115b88154a4386f54f5fbb7ce2b8ec020dfeaa3c45ef013a69eacb0642770ed340b9654c8e6b3198b959903be6548f58b9e6dead9ed1c45c660edef6bced389e1504e4c0b999174d2cc90ebb84ffc9eecd1a1b9cf4404ede322f290290c74387d8115562cbe87ae32268ea0956d353ce8a4c5b64ae1cc0eed5eb27,
0x3b9ac6bf941ba790339228e355baeb8afeb9078aee792f7f2d91e044d45d29fcfddd24adbbbf00f5798f3c5e399d50165359e0d2b20239d4c701d5042e241085865858f9cbd80791f954f4e57c7cd2589accfb07c77b42a70632a933c51a16ef4c07d6f871de66793174115074b4f5c2c5f8ba70a18aa6287a7b7,
0xa3f5f45ef7512da87609714bc2297449303edb8e99dabfb737571b42ed6b473cf84413ac325f7cb2616d7d24bed14edcc8e3e00e5ef54434068739a0d0057ca9361e36541668f8b85c3a94bd0d0b51da0c4f47e6038d29179c8ec0a37ca1a16b43db6bb69901e5957d3425b88ecc53c7e9ade3ec112afe8cb643e,
0x9519e21d79ca6daa4dad82501e1b3f24fe39ec9ec8c6ae1b48ae51a5a77084c7b05003a35a7b9a63e883c092b61b04224f8b5355568a5c843acacff51bc1806ec99e8139557e89cf846493c2bd02a572e8ed6dbc3e47588692fb411d6795e3203cb6868fcf28a5f79556ce263adc19f5395e1a66c92beeb16112f,
0xd416007f1cf98887e5903f207ed5dbfb517e3bb27ab7fbed0fc514f71fe87a7784510b656c62ec30d777c797c0a183a7925362d54b90fec803c038d75cf5c7e414d941c91483ad5057a0264c9eb3b6c7be069daa3a0d3fd0e323b295ded58c1469a627e3d13a063620e4d1d53f17f5092cdc123666feede0f758e,
0x1c452ecfad2074dfe435249f36fec306c846d9127019e8125ecd8f10e804c7231eebe17e3b2e1a9ed6588022d67ee50ded384d7a89e91a75d9da0ed11b7809223d461ad8a9ae95b3bd77142de2de85d24bb68f073c29c95aafab875d3fb8c49a7076ec410f8fbd416c7d9db33247bf59ce8652450925ead199540f,
0x18c7e68985bda87064483e2cebcb37b2b39dbd766a8e743156e8f926aa57173467692b5813facd98a6ecd2fb70f812fcd4de771985fd1fa61b861b77eba965a4b54e6d8635aa205cd4befc9a88c2e88e074d6c48b634d3054eb531382bf36d386cfd3ad7ad6474a4fb132b154d14a144bdaaf3575adf14667883cb,
0x109050408c0da171566cb259a50c2991259b69b7979f81a9bb20dfa2ccacc60e993c71f26569eb4b25c31f784d00bf9018c22942970e1c016d2fc1494f1681d79cab40a17885ec539959f93ec714b867928e7101921dc1e7ebdc5e0aafc9f9456b0e8ee2a6d955e5574415be0b41391e84596d266ff832b90b77b6,
0x18bd1bbcf6839c68e7757012d2e9500d8a8951f1ad98778f98a6641468e3664f540689da1e1555ff0fd674d488693dbc7529e24eda16c8967a2bcc2022bc5ef24dde6c0f6450de21775d60b011b7e162d0b817047aef7c7f2ccc040b159aebc157e3c8b6184b5bc880e467cb3a0242bfc4a2a7a5484e5bbfab68a5,
0x7ab885cd007b64554f10bdc51cab0e2f3501b2480c508b118d562aee1afe6a0d0cd7b7f079c074811ae2f2237c255a51b5562e2ba8ebf7e0e2ec4d88956db59b20f67ac654b27801f2a42ea64e24015327466052328dacbf90641307d85d819fad5aac491bb76892e456a4a74458abd1e273d908cb866c6b5496b,
0x1bce8d53b133517887e660bbb861156d8a1d5d3e0915408f8e1b2da22e3e111a23d38e839cba9edc5a8c50efde604c9e7db95bf2af5ff1a7b2581df0eae165b04e8f79013825f7d7f8b39e4165015b6c58d0011e2a58d1c398b7b4de4f865929583b52707eb037ee8e97501634b9b362c4f641038634513faedf4e,
0x1300aaac16b209b649a25a6a02beeb19b4e88a2cadc217db6d7f609d98a96b0fbacb7473b85b5c663d15dba900172815eaeea9cb16b4a7ab0471342a9b084edaa11c5491bac7ea50313375785ffe3acd85e33f55ac80ab7dce2d0961d81eea287ef455f4c4796492abe50f5f07ca5fdaf6f21ea91a53e268d3b6f9,
0x8cbb2efad677ecd23e5db4aabe80dcdc03902a947305cd1d92b1532bdac2cba1e2962036d60bdb5903524ba6d896a432cdeac224c73e3e2064051ed6fe65cbd513a2f8ea28446fb2f4293b10ef46df207d4d7e8fc8b3f17cf7354ce47298860055a7e1fa886df2989fc61b4a719cbcf692f340ceca5e4a55c4b06,
0x151fad85e88270ed6b434b53758d994cbcdb91fbb69ddf0fc8439cf3e769626cc96c09b7a7fee6181020ff7fa725286b98a0c9b8ee31d49896cbc568fd42d985c454039300ecd1aabba21e6fa06de99009648213b9955415dcc1aa232f0f81ed53c26731cd0af02733d6c57eea72247a6e843921eedc5232d7591c,
0x126fd7d93923c0e54c4738ba9f073c477eb69c467baa379a4a3d4bc5e9da7105496ead6e1ae858030bb64bc3f840321eaa2322f80aaafdcc08782900aa3e5a0ba509dbf43b64384d5c908472cce303edc7e8f6dc9227e26f981758e3d0c34cc2870699eca90fb4ed7aae0d10bd1f8c6d96c5588b1669eb3b43fbf3,
0xa0f6530e9cfad404f27b364c2bac698186be51db161a50bef2ccda690d0bbfc317c04c8d875f7d11915f7879681b8e47d6c0a1e374b03e398477575a6c1d4236df39dc9c97822463fc3b64d0f881b3dce1e05f46d8893ba0b391c74cf811cc0dbc4e23660bcb9ac082c63b982110768cf1e44f76a41ea51b05dd1,
0x3a82f68b05d534e40bfabd1d0cb53a102bfd1368c60f3c42671d1e3820397863f4193997a6e5ac073a17a0f30e865cf63930b8a2aad3d1ea40f63fe752859f689b2be8a999cca389768abc560e71abb19c2bb6a897f42e816e8122b1e6ca444bdee40c97df9104911b6d4d22b2bb0a0e6654a2b941a960e4a32c4,
0x18d2684350b1d5d1a78cdc9e3809f79d425df820d7f7c886cccb7a7339c9a2aa49cb1fde2d6cc47a7d438a17027301c0fd8c199516be20755cf37ac254176e632414ea062fa99024010504801146c0ab5a3deb90f10cfae95d44aba3c3bd8bf6a723db6fcd64f0da1b2e7b8a73c2493154269eebe8ae3354447430,
0x1ed3b47e7e70bbabfb9db7f63f8718cfeb9f82b3de145e88e9513f640295a4daba664f4d61bab403cf5fb25c7173b0ae97172b5371c92b6c5ea60f3998ea6834b1cbe4023c59469b2f3287e8b7fc1ceda58cc0431a654e5a6bc5555c58350216b059d273627a3ff69a95238e59e7d6e3102cd76873edbeb4271816,
0x492195b921e40902dd7c35200bd48c4fae41e4c142682a9e68d45e8bd1ce6d49a82082d84a56db5dc43d1bf990ce72067c92225668384ef5c51a911e18eaf749e670fc7282ca53c987fb8e6f66376289d6d78599d4413979634c9516e355e1184bb8c077f7f2a40207d644527400ad1495a3797042dfbddb5d172,
0x11246b0804a49671db3546dcee21940bdde5dd6f706a7e6408682347e020e81002302ef851e5b2e4da69a6fe9da313844fc802038f706f64dfc052f9d993115786204ff7f458b05d328e20afbd010531f2aa85f30ac48b22ba1c13afecb1dbe9dae9c15bae34eab3273995e87e7c36242634a58ed6b84d5fdcf176,
0xd9be9ccd7b902ad033b47b6c3bd4984b8e487e57e872817be1f35df6bf5d50beaa803b35942f57458c90dfe1ab1638a7906d789a1e66e682aacfa5ff264456346ebf13ca16812cfe7632edf4c8c2d06a861e180dfd2e4819e2b4114ef55ef741cfc00dea4bfecebdbca073bec4b5be9af1b590692a08f9907b7d8,
0x1f7c79398b5a1910ad35db4cd289aa3cf8a0083bd46f7967e94f6938acde7f8d1e6aae24ef6e5b4bd80475bd228eacf39cbefa821a99794128e7bed05f2ac13740ce18e749e38960cafabec276111e8e31f0f8c9c859da6121883b45570fd28bf1c335430f8e074b81aa17e385361925786815c2e4d3379501862c,
0xcb9196f2a13dab398ff0748a17a6855b791c6fc1fd1557911a9a600b55d8fc3c5bba8f6a5eae1dac5a972ecd9a9a64c92eb2020d2faf483d3a21ff128602e32d137f3592648fb9b55c817a901971c8f093e24f78e1c6a0f019335ab9f3ee064f91779fd05ac6d10f30f6925b8442354473c37c20914aef64b6a9a,
0xbc7d07979bfcf8a15ad619e49f1ac8a2a2b78f3ec76849d28736149de715b1d2a5388c939dff48d5022b458e7eba2bd0fa028b8044c4e1bce1db1a1232227cd08833fdbf627d35c46160c7162da0320f76feb3ffae4080050175c34195e65920b57fbd4e2d7baac4eebbb6b71fd1bcb8a8c4027fca4321a39ee2b,
0xc4bb2d6cf2b54757a1a68e10aa3c2ac9dae38d56ab27ed1c40a0165606cbf85151f54c2c70c723644e0a789e9bea5c67e8a3d724a968c2a45f803f6e920312e3711ed942cfddd3d2a96e37f56e7830524a88c74d82e4d2e8477b06255427574aad0b55a2037af3082d5fbab539199bb0ac2e0db2d0a2c32503186,
0x1e5740d82809ed665c0f26e81b6a0faa07b1b2142ebc2364dae2276638374c2d45960bc40117e0aa3e66cbf6c1e698facc8994e036690a9ad8fa798219cb48dd34a170a48744ed1f96093db364aa44835947ec8ca3a0e5b6d2f2b56854e33ea02c004ffa2a6fd20410e165f450816a8659659f1ca8b7f0994231b6,
0x172e525bcd382f13de5b67d7ebe91970c3d6cdc751e124d0811eb95f1b41cada58718314e906888c6346cae0eff820ff8597b56d0fee0bd88d87452daa51bf7bb7fe8029eea61521b585c628bc2ecc9ba23561ba1185a4b7dd27defef59f7b4315e158aaeeb037cd270cc1381f0197bad57d857b53270ce5781488,
0x197f6c9e919ae36c060c0314db124afa6095c2918a86f51e7318f476605b58af41dd728a9beb7276ea9df4e0dfb022104609fc325991de2075ecfe7446e2fb108630db41238dee17986eaeefa848c02594383131182817ab28fe394b740eb13484eb8afe4f4b2cb4c02ae0e348ea99aadc4823ed6b5602cedf8940,
0x760964f9b2280ac64bccdc2910f8bfe2048f8b4c7fda2175d7237e3f775c02953a65347926cf4aa17db2e4d3806f270e6a2fe6abf7910b64a86fc6ad5ca1ed46f8f865c7b98927aec4dfd20729e60d0285fb7f2d42aeb23cdfacb71c6761dee4c911f43a60aa2593d4015467a183c4b706ff9d41e8c0d3bebfdf0,
0x106f484f72b222180277dc10a92dd009301d445b22988a13ca262ebb1881de9fe6e8c75de3bfbdca3ee80853d51ec8a8ed4e5d46b0dfda84da2c0ac0ca6e4af3ae6f637898ce69ba4c8da676dafb88245b52e643867dd7fb504088de0d00d65a947f4134d9657c87c4b2d575f943f4844ef759d6fda89aa78298f8,
0x1c376cfe01ae96749182ba7d52f849abf32bb9a9ba7f65d0889a351b867a7d3a217be8a8686365ccb74a15485bac95d0e0a587015663202501aec1d3e792119f849e196533d32fca45a5b52d344556bc54082fba695c1b45b1072fb344d0be0b819faf978dacdb196db157de906619425a52132cea0b75dc40c538,
0x1b27142cb8b110d193d4b21a7e30798e12a7416e0845adcba3397874060d150701b8a94f7e259ebf09a1891c0b5671e53230a0fc7f2fc5a017ca5c66815a5a0d66e99100c5344f17cc492b3d429e3b052eaa90c41a617c0e8c9bcf35401ffae16e4f791bb52afee3e42b10a5557dae78e432a3105bc60005241b09,
0x1e1f8e3bdb3aec207a2db8211f3c7eef441a0dc80b8829cc80d77bd8efc3b3dbfef6f36d3e26cc68d3cbd4e7b5b75bbee6eecd0588fe56b3b1737a2d38331a9d19cf4025c276a96c03753ff7b248a03eda03b47953d55c944f59fd08bdf2f0a8af95d86798474734af3ce04048e9f386a90a68f3a8bcf5afab2d96,
0x21268ff2df4cdabb578f750db33f44c40fefc60d25d6f87a15f6dab9fd1df3fbd7fc02169defe7260aaf8d80d1dcec55a23500cdb4be077589edc90bc1273310ed49ee707d55ac5f79255dde7c47f15040ff896275acf942d7cfd72eb78a2f2717f53707b55e82ed750ff2e8744d21ec3e50893e630d7c76d08125,
0x18d616de29c4342c96573b2b4811ab4abfeb420cbb9716696e29f4b1be99a42f7353944320c7c5c3c5dff946265e1a437f24297e05fb7fa8628dfe189529732eea132789c0b06d819d6ac395e157fcb86e5df9851c133f2d16412d4b003354bef0ba9f519b7b29b90e3a652f489ea4634f87610be52da77155c0f4,
0xaa8a8a7ff2be0cf7c90d30c05939b7f6546a14e244ed395bdeff2173436bc6a33228ca34d68159c846ed85f6dc934c349a9e90eaeedd24ab95a4d2602f92d8cbe5292f5e3965260918908cd88fc8223dc5dd6cad987149a93aff0e6ea7789f27e3ca6f965475f0a0d880d61a853f4d557e87b7a466243976bdfb6
]
private def ws22 : List ℕ := ws22_0 ++ ws22_1
private def ws24_0 : List ℕ := [
0x6ca95bbdbba921a3e3e27c516102f3ddbd88af2b07dc2efbea6094054597f29e2de2830c6c8811cb5f18e5f339cc090ec4f7cfe3a49c7366076fc87847e8ba1b6cb5ea7d86af365870971e8629a766b95ad946d0ca76c0c22c4bb56f45e65479c885dda904e9bd4e7871e0d113e0cfc2910d9951f47ced5a4d842f6ef91106b53f150691315955a45e89fe0602c813b00d42ee23aac8c8,
0x242f1dad7ad8833894ddc843c496117118fcf9faafeaa98aae0e288b5f99b82bb699dfa577887fa128bfbc12374df258493c52dc1d2afe2e6a83497c234a1d954cfb2adb785c88115a895f1c319e45d77494b1e662c1c4acecd0204c5d91fa45838def7d2cd165aad6cbc01f459190e3a6732b08c79dd505d3536d9fe0d4b6a7aee41b90f1e367f39b6fa896cd18b5adeb96c80f0ff36c6,
0x32cade0059e6a193bfc8248f8ab4c85cd9be758aeb142b7f4cea3284ad2d83309640669acb133a06bf0d14101ab437d7a45bc118454349abfed161447d93a57cd9c0603abf07c391df43b39b5c2b836f12634434e912a01e961e350f1dba82252148e324fccd4a5c4e23dc00e5c83a269a9ce9288b17d917534926de32ed14ea3e8eb50c308c0aa3fd4a04c11dcc0993b66ccee176b76d0,
0x1b7a20f38a4027416bc07ea0aeea57d4a4fd606d60a5df71ffaa6d6398f793f8c0c8e3f92ae0ec25781f3ef49a6589588981e64331e7cf13a2a390b603150d0db8a01467511949dd3a1b53d47ab0b683e36dc2d02dbe36465e086007d16fa0f4d56c440bb562eee62117a88b1ca317480f2677c0dc791525a1ea087a74f76d785766175f55fb6bc9d963dcc93cc1dbc4acbd56a84025dab,
0x2e8881803d86b204deb088457dc456827c67604a0d1e4f76cc1ead8695c395909976bd553a3429975c321476a98e7ced927d3c4fb5dca768350b942f22ebde730206b955a7bd1d3cb102b1e3ef86e81a1c7c66204f0c0575b42f6507f0c23e612785c530eafa221eff0f7ac2bb4a962b5aa253a71d811adc7655bf0850f01e8f21edc5b3cac664ed2124861af6993b87f0fbbd69c1c0615,
0x4c4cb8b1f1d2647cbdf7c43a7cd4b308b51ec1a82357be38d42f519e1ff0f9d2204fe4cd7c384c37b6ba2fb40e4345dffee09daaa2d5f747ce1179c34b20e39e0b0ad96389046867df89129fdd014591fb6519276bbbfa3b63290b8b34cd47d835f653e97560411955abfa888d3658ed55f7f3bbc8b497ee2ceb3ee72b1a13ac961d79d5ccf3c92405d583a87c4f35ab7a1603befeda72d,
0x20f095499e4205cc9ee9a37b5553580e083f1308aed4eb75efb599cc7b8364d9bdd57ac88e8672eb0719f2797a3232c7dff966dcd90a318ef851fefc9a76b94b8c84fe1be90c0ef0223893d40feaa4589d7d424fba3659874dabebf87a92b8aa9c5d92504507f743ca87e27c66ebd572cb4fc5bdeb58d923e246e3358f5c76b6c9a07d88e68e91e60ec0b25721c73175a4cec8d067b3a21,
0x55da13f074c3c8956b3ff7a3e1f32a7c97ddb8673173b67f0351e01cd733537e7302dbcb9903cf10b3867826104b679fa10a44d24a887adefdec477a73926d5eab028e5a8066955b6ad9191f9cadb6e66717b9ed5aeec0d7d788b16e1e09ecebec6311c0fda34aece3e04e946cb7c15028ada5c3d934a1284e24c1db5ee91261bca8f93c56cb9eb5d8c53e89330b80ea7491d403246f611,
0x2f5e9108d323778e68a07b9ffbc251ed55c825a8dadbb4c2a2d54f6ff0f3404769f525fc43dbae66a8b686619fb19dbef804e4985a4e0205fbca1b6da53576ea5ed4395fa0b5879d6fe85f32f3854f5aa0d7d10fc17f497b2dbfce0d2e535cc047322614df004abe6c97691e3297925a3538c58147e3889367f9c1d15940ac07e7df7229f42d3cc550ce6da97ef3c93e45775bbca2a5395,
0x352fd64de6b1ea64ca613ebbc0010c2d3231c286fb160697e7cb7e16b192f6771e93d1b24ee5c6465d7f190deaaadf2c54b8328fa0450abbfa0abb7528d6c877ba05670695bd07b6db538e885400a03a24ef298e4957db8579b77b5a80ba36589f0bfd57d33f5bff3db02ff7add48c0d85b51ac85e583985e38caee911d3d3192d8be79b824ae07af19b0e5375caf082ef781887820def3,
0x4546576409c5e20fb8b91c1b5205023a0c7bca9b3dbb737cdf2bbf5ae07af8755b8ca7e736a05be9387d0d711fb2ffe59b47d71fb53f889834e1a2a6c65a2d6f47f46ed511bf7be0c37b990ec5e6b83af00874c80d2f0f93db418d4188a8c0337d967c17f1dcca449a26cbf904ab271569fd9564bcecee351a0855616cd22f2b9c69aab1a36b4725c1836c15ca898c1f769d8d5e3db181d,
0x3f3a35fb3449f871f6a827addab9ddf2fe5f9a26d4f4937c2a5a9b37253e6b9f1fc40fe8177c2108f2f4ab8258a4a0be1b1f51d48ff2e6a033a1e57e80c27234d765aa210b85f9c2c7ee6f3479f3d983d8ee05106eab0c973f1c525ca3a22d775bfcfb169ee1258b981af1fa3431e38930bc8a66b4700b0d254af7448d94aae5dc331b6c71c961f76846cfc077dcc1c4325f16db708fe8,
0xc5c758b1d593af309b37d242c0233ad4068393316026f43d59977dade430edfa1e18db7b7d52ff04c83f303d751fe2ac00673f7b0f133bd1d9528946228ab633c420d4c4d138b3bd486c729e812e3bcfc1d77ca16501df4c91a62ee88f694cd85c04a09654ac2cfb26ddf45e8918961c7c51be6fc9751c1bb60aceb849ead7dfd9fd8d3d1604b01e29c7b99c80ded499b2c61cbdd69b8e,
0x4f6428dff126ff691f85b56f5a3ef51e5fecb23139c663b4a179037dfe587e222ad534422725431300bf8733d7430ca130f50becec32daca438028fc5128c0d98dfbc2f9c3e693ba0bb3f3ed08c38211f60ce872ac6a76bf4ae882d86feac3400c585f7675a4d05b57f4183c80f1a5a8115410bb4798815fe1be6880ff3536459a9c5f5bf2cab11d44c82f94dbacfd2b40ed42795d9e645,
0x148e520effb2d37fc2a97424fe9a14af66a1fa2d00f05f583091bab99e2602a32514c958634f392f246e79e881c9a96f1d3c4a5f0a1513021019aa398eb978a8d486268769fed2aad12c66e3b1f801693d1601679546b86a3bb82b2018eacdace9b362a972e4a59049e9cadd74857529d1631d5ca1f257d727f9ba567d72b37b3e3403060f76fe06cf4e075a32ef10de06962efca3d1dd3,
0x3f64c1414b75b7e6f843283173918bdfc3d790157291bcdf537ea99f98a7e199c3f37f6469cc5d8fddc9864eaf31c4c79796d1a85959acafba0922ce56a8db0411c774ea9b883868808d06c9fd86ad43588e54abff0f1a17381467b55cf48fb6bdd0ff587dc5150d070159c52307e94b4f62f584db8ce5b7b4c21c16d0493387b6bc1b1d25c25b01b412a5c01230ce984e0b92ab1f43dc,
0x390eab931b4322b28ddc98ada559c5cc3b199adfd59fb08ca4eaafacab4e7f07d9b65e716926f5d75aaf87cbf9a3a542cf5458daeef9403e86a0c1fde0d4bfa8fb593929c6002dd5fabf8114e994f736214db8493bad0623ad21d47493d5af3cffce10e1b0d0e829e470dd12bdaf4f5ac75d76509ef67d376b02abb8878c1a63ed6376d4f6b01d7cdde0d4ec7c6f5b80f182c73c85eac1f,
0x419b6d8a879c5353b5c976237e768f76dda5d9826a61aa74d9421f3a97d38ffc16719435d05994f4a605a1a6087da1d9751c89edfadec01e039d0dd2a47dcf4d12df2f6edad67382376b4694f8fe43e211f37f4dcdfe7e4283326a5f1bceb9f4ee3c2d16674aedb527896636478a2b86240c4b9a93ebc4b653054d04717c2c8f614af33ed32245b4e330a007a2ba438493331592437029d,
0x111a0f1d3af0abe233b84aab2ca43f97e4a1c5de1854d4f89b6ec00d32936dcbae069c941ae27e8b415aac3560b944ccec4c061184609f7d2e09c8f9f0ed62fa0e381af83f2d37f191ee52cf99078922d48f65490474b3f2d66d54cc5642f429c35fabaaea9b31b4cf54432d0c2516108aa01af21cad52017889bb7091fdcad6ec013104ecc54867078bed940b2e1c52a9a5a977842a2f2,
0x498be86754a66b77cc65cf2bcde7741f7ee7000b4b63a2d6f3782cf5cdf628faf48b571c98211f71b292b8e73f2f8afd8dd5d91c581a9fe5b83de0dee842750ca97ae382ad5037abe37c62d8abe35170df5658c484303af05e9cb77b314e17f4d81320226891f3d7e3d2f4019776c778fe2a5e929632d497f85532cbc2e1adb52d10e6aea2792a4d08c13738f08555a4c998b151854078,
0x466fe658b510de1ec9d8386a3f52695bfbdef57f71377895be122d1d32b724ed75010d8f8f4b780a4e229b1ad45d8ef79b6b47516b394f4b36a14eeaf1e77b9f2bce5512d3329b778d4b97f436dc9362276b2a23da7da842091cb3135536db07bff79c00a46fde0f13fde1f0fb0ed2dc28d6156bc3902008ae52b1115fa1c7b8f4ddfa1209aa3e5c00f4ecec948da8aa84049b0ca4da4f2,
0x508c25210bf1c8e13b9e2c99e742140e14e24342a60a76b40de9fa22b930d7505b9071b5bdb6ad1532045df87d0fc1fff9f02a30b16ff80ab83bb95863f85d3926c1bf7cbe99307d1d11b5f60877297ae29b7251d693680c16756dc3ae9af995e6c7ceb46f374eadbeede0fc1af2e205c9a8f8a387080858701c62041352ebb9432018786f7f1a66654b83e49f6cca22730c16b4fcec484,
0x137e0f831919cdda2fe2efc62ec13e0f8659597779549b2b0982d1238dd6551e185acad0bafda336157e6fdb4e9dc2be15f9356a726421f655a1fe1ce671dc4e6a80e964fb63bed7aa22a7aec07e9e0b0e0cc11a98ca1c4e2a54c1ad27386388c58153a52dacbdf13304442b8a52275b269782b52d5a1be5ba430f3d44da1e73568e01e6a95a6f5f2bd16ece55b65b86d03909f1c2cad7b,
0x1f9e85cb2433bec323175db211da3c6852820e40c5b8e3e79d7744b3152a5bce07127b082173256a97e8ffe3c1a658b6b1e986934436ff2f5e3a93d22c81c8945ef30237bd7573741edf5f8eba4aff2cf6962006ed428f75f9a81b32cdc395b1f0269d69fcb18b0cdcce7cd0f7f2b57e182d647e91fb3958174a46aebac2f9e4314f130569e355eb40714f0ddd7eeef906d2ea86e306cda,
0x186327e519c3fe6951800e957615ae69ecb8d03c294baa7319a7196f61950d2488d0247549f57ca7952bd986df52887d9f5e372ac1fe493991d1fa0983e1c97b74b87d0ec0ca68eb88d47c7f73cf897daad34bad5cc8fd94d159db8b81de459c9834ece0643478731e1f47cb29e20f8c9f2397533cf2ee46e8f97ecfeb04a76c71750239bac06c994ef8531298bb851d1a4b1518b27d31b,
0x38a095df5c133965a5697663629e83967dc5f7cda2928b115908de1fbb1a61d0260a4e76a5eec80699e9eed3fbc8ef9feb903676b44d15cfd37d95c0b3bbd6c70f7675bf478b560cf967cb039af20bfc0292ef477674ea8351beaeae5eb917c4b903147658a2153b681dbe250575c8a98f3b8036fc7771eea982f8c3ef78f2b55e49522a2ba087df340f68cf2772f44ae5f308c1069d29c,
0x4fedc4885b488f71ceeac83b00ce647bba0e99d4695e71c24fbae235645c6d04785b4b97f6bafe6f3124881f8467ff66a60a27b5344c5cafba4cb355e8763738c54a4e68ca2b0badd7a523a6723f2285113f0d1dc1796ee3be62082e0e709725258aff139fba3fcf8cfbe51ea1bac3189e02b8d8fdede3513aa957e49c556caca2ab76e0d8ea2946367c882e2905b9cf4f7f4b22b28d6aa,
0x19f0cdac9188e4f2a7786ced489e0d9b47333c7ddebecd30971f27e1ec9c221d5e99953786ba6484a3a95d8fd45cfc4560a716be7664004ffa29912bc13bb82702c8e73dd7a1ddce6a10ab179d313e749da77badb8fd5b345b5bdc9f145574f836563518f89a162436835d134bb7be02a7be21a0561868824a86c21e12ae1e6bb32bc5b830557723cf6a108c553e48f5f0b1f29f518f99b,
0x3718bd9b5325a3dc8f816927016cdc3e85b168707ccb0e62eee676ae2bcb54ff047436c3225e8ec24842f351aa5da7899ccf9f9417de9f2a1e73810c80493b3f5564dc2c6728668dcd3cad351bd95fc0b72b466e4d5dacfe76d886ba423e211c6d500703b58420f811493c09ed86d222cef7122d0518105a5f718213533f432b7b50bf1b9b386ffaffce558ac039ab9a484991801dc9a0c,
0x4b3b7b051e7b6bb602115770d0718c69472c201a122428ab4231f4743a344422d6bda48d3eccb91af6dd07017d6234ef8ae867f47481a92b604c68939d149488a4389a29e9fb40b8bd606b7544acef892f488433ab0a741bb4fadcfeb08d1d55cadc15a5b869a393a31830477b59991e7d538dd2d2502387825234cd8857fe36428799d50d84236e175f7a59a14e188a9623c48bbdac156,
0x54bb901fe9cebef87347a337bb0a4cbd27b732c6d1f183fb57edfbd6fd6649e61530601527ba7ead69d70fa0507166bffb2d12db084661961e865254a4daa66e64bb0285303ee526e436a7f7bbbb4a7171b93e860556eafa249d8c3bbcf044951633a05f41a72fff63e35dc4cd50f33741c1e74814c1655996cb10647c3326bd2af69390e8555ad823bed7e4284b47242cdf9f22cd818c7,
0x26f5b03eb6a1e8c7db69dde33184df06058e1c81d10769793b0a0b7ffff553adf571ab59e4aef7cecb54be95bb23ba7ca864261bda6f4b8503bed3798a967cf78b2ec60c09a79a1dd9a05919286a7fcc08c7133e2cbfce8f793c023ab0d6d22b62b1b9dcc0d8a31e99a4883a0261d4bddff58c23f9cadd6b870e41c917beb1056bfbf1d160de99a5b9cc83064bd4e2f8dd27461402f1d32,
0xdde2c2a1a1518a098f78756bd8c8a7784a32e4a4da59f3eaa5e599a173df2a72299e512b24421d73f04308041d6ae45d2c6d659580defee9d2dc53c81950ae1fee38dfe73d326749bff0aa506b66951fecbab5f4455fbefc8f92c02a7387b3ad860222029afa1da51181445a4f92baabddb2fd77d70295a74ce7e7057f354bcc18bed700392cbcfba5475cbb934a5663263be5a69bfd78,
0x4d830324de70a5d32fb773c4f1548f3a31c788260a4d553cb173f184167145b9cbadc0d1d3f9151c8e65e953b39d29a0355cd5c6a8f3466ee93978747f311eeb5b961c76d2d9cb34fffc06b6f553dd23f295bf0870a48ad85eaafe75be5c9adb4617fb05ea4a10d81add8a9d913a58966081e656948cfa7db9d6b4bfbc9db7cd4b0218bab60a00d316646f5bdbbfeebff7fddb675a03533,
0x467c4e1d5fd1dea0da4af12eb0b74a95d21abefcb6188d0e7621f1c2fac01478a704c1553720e4b3f6797cc2f2d898c0e79af5d847514331127cb1f54ef8485c1451156ca28ecd4855c58bfc707931f0810c8a795d3b71310745e4b12bac3f67736e39b51471785553544f82c9fdd337e1a19e7f2e0e1e1a8b4de22b066f0f1f20738a8d8afba43e15f7fc1215c77d10883407d98c7b21d,
0x5044c93091d269aab9da7bbf1957843d0d42dded259cabb36452efb0d4595906faf839cc18204316deff15d00e917486a2c58aaf142f2406956015f0fe09b4bd04df4711c5a05db6eef0cbcd8a481ab086470b240639413c29b5f8d5b23eff1512ecb5c52db2d20ac1beef86d615048a3961397bab20b9bf18a2e1c7f0aed3fe83159b2a623aeca4e79a65487373aa2f3e019a7beafc4d0,
0x3d5dc9cc837160b3ada66b6d108ad66259043d21267c4fee8e17006c432139209dc6d92b35bd6aa43c9f6dbf93e004de410fe622bad7e3b1c4a01f6eb3e64890644ba7b02e901f9a03f8dd32103c4c3033f10351672399427a1537b01379dfaa6eecb25c2bdd20ad48144a004678e68976dd0dd40010bce11d0db16102b35e58c5c10cb9c2c31dd20ff1626446cc4b8a91fdf6cd572b6a7,
0x41051fecfbee3427e276f59a8702226ee8bdeb0a54cc55956cb49ec1505bb4fbfdd2af86de4d3dcb7cb2e5e950cc07795357de1d853e3e348a0cb98fc14ea5bf97b483188711d7a49aac6ac60f67eedd3db8c085d2656eca2ebfc181316a4a770f03027c3570f22f88da957fb66071e7316d6396f67acb27773d8c4f343272ae80f691c79b531e13d37e37a6517b435f2a3ccc2efabb17a,
0x3fa30e52963c5a57e290ed4f30ae8a3d8ec590d7f329afb997b85387df81e47b4ed7646005095c39768f3a54efad1e13234ee75bfd456775108451b17c208821239173e0c865414a5e46313dd0fdb0f0aa29dc0d6eace16f6bdd284a48df90a0401ff83dffba743a84030c2b1da43ff6a2d034a82255772b238e82f76491f2e2f573f3227bfc0c0b9efad8d15ddcab52f8571408c3d7b7,
0xa87811c7bd8b56da4e72e4c181f63bf22c8f02ef7621b14626f5a1d6fb31c61677184e27dffadd785045cdcf01ce3e41beea2d79a6c152c3838c0d1b2d6858ef02cafc3ba3e396fa1de94ea21764f5e6d66db019b6d3b4939aff73b667833ed7ec51fd757c22061b7e786138d6752472a98f36424be30b84adc3931662c55004320b3046f7a4b9ca04a4eac9a595dc50e772bf137be69,
0x302798800095a9a5ce86ea1094e0b7efdf44adfd6537c7e94cadf1a4202b58cb315a3057b2f61a5b8005bb474c953476a3edbd2d735c4575d227b82a0696c354445c153f2f667357dcf871aab835ae12c15bfbefd4cb5780af143255b8fc4e217407c887e8ecdc62ecd1df165fbe949f1be81318f870e50916b826db95fb1e4e624e1f5b37e44262a798031fd461f4d072ea1ffc721bd54,
0x4b799bde515c15b884e03a4b7d6acc8d185c6d39f5f0582fce5344a71a3e8ed6c34066272946090bce18bb5d339512e4ebb1e169f69b6a2361bc2411d9c213445ee143b32d2973673075beabe1f0e53d8f88c113c05603146c8904b8e5408e97d3abe383a087d1b92244fb1b7523fffb129f28ec93f08c09a4c40dd2c29f10af4e909a7b902aedd931ce6a8b543892599af1e208b9b5057,
0x3e9153c61b869f40b0844f45dbe7ed49cafc836dafc8adbc74a360972f61f2062991b8d050713b343f99e967fc0c9b7a20e9dadf1230015cbf352ab6357c18c80890c0903636ec81b4138014a5739861db8bee789535a29d59a194ab6b4d7ee1ca5e77ce74eaed2b73dc0de55fc50def056430d1a9ad7519afb1245756613ccedb05dc9b515b24cc5a4e2ce1bd0792355297c2eef47b361,
0x19b0c74b040fc2033a87a566d6b3ad1c773c9f9cba2a64c667ff4730ff7cd7695cb4c90d011f357a9b2e2fb5fc9b8303b9649493102cbea6c663b8c94e8a25ccfde860c970fe909834d0d32a01ea17a5230a77d4ec535bdfd09883b65224064ea1329a04f19270e1cb1b2b22b7ce596979a1b4e72a6fe636a4480e4ffe7379b61349804d123a341651e31214ca6804f752ce4598400ebd,
0x328912f7c53325808295b44cf1e8a76ff361dd8232dbed03a526c358b61fe9fcd084eb593a4142b3e0a3cd8903d4943e22ebe4c7449699656c9ee8e3746e71a9ea2eb53ca34c5588edbc9975a75c7e08acb9ee961ee2cc75437b094bb1faca3d3a86855f260370b6e1762e709b6be5657e46abc457557066f0dcf701729631e76a37c35cd8fc9cf422ab18bc3a0c4023ac9ecd3abbecb3c,
0x1c482b33bf7ccd2869eeb73d1005c28d4331bf93b4214a74a25deb836da296cc13fe6595303669e9186e470847898369a370159b0132e6c4b81bf3387224ba2368ee45ea62875b64bb17a667979c7833e93669f3052fabe11ab55253e9a143617c660c373aa1b209474811da279d21309988dff82f0482e70edec217238a141d9f2e39cfe96e685c71a03fe3a0c289dea4689baa5dc0a97,
0x1c7c1373745c0fcc20f6c9e21fb205cb6eed0aaeb4935dabbad238f1d124d26eef674f9cd3abfe393c71cece6b73b1943050dc3ee2aca3b44ce4f5cb8370aeb1686e1ee82a3c92acd5ddb990f8257e265e1c8e5a2aa79568dad5b3fce5a780bdd0f33774e7c1340f7c171fa0ab09f3fecd746e5e267414e990b5a2422d8179cd7d28a2db009a5989db33f52dfae6130551b6a02e07e03cd,
0x3b8ab82b8892121bc16428020b46f32114e50f80c308d25fc5c341105ce624605745eae64d8bb124125b31cbe8930ee3a533726b49ed487d7385df61b514e9cb577d2346783fac096006e79990d9d9b3b71702b724caededdd68731f771ea6b98c427d4c6bc1eb0a21892bf73ceab215abcdee3cb0f9b797bf50006b7f25ad0b118c1c446b7cba2fdca576bcfd4be10845d656f29020a10,
0x3509939f85d7960cdb3e38ed55f97d7d8cf2ea1bd2fb588290c477a8ad07c7188c06a78a442d69a79a1878945234e543f5cd686f22dff567a03ab5a2507e58b4b1061fbcf93a591082e719239b1a218886bfd448c436dac2da5b32aea56b81013bd3e929439687c6c5e21885e35cf094ab61e94ff353d97eccd3477a83f1135f8e32f75b26b34a38dd57521e31511a31f7ecfcdbd1cc630,
0x3b18ba767270f2563e9f856b14b06d4753028cb7ab6db160ea528de3798340a50b163c400c23a9262e4459edc1af1f8ff305ab9843a2c54e12db9b0a96d26be67c23e3a5bd2bdb797022b599d061e23590f2462841552b6183d0a4482d52efa6719850c595f69a87a20bd89e7eb5a3df60913f15e92cc072308d5950ee853048975cb7ceaf721219cac5e623cf555ffe2a1e14cfe14db87,
0x2523f9161f2cfa1444c3bd6cc4c87f150d579fd8d42d761f9cac5e63671c79303ed2f7675536653d7b4285601467959be58db245a26aead8cb23c2d46f968e2f4e975fdc88ee6c87653d29653719b513aa10cc0b71debe6688eb11f16676a0068fcdb3cc292724f1ee37e62c7ad7e0c35403149a557be241893f0d43a11fac1d1ee6bc89d14d1450fad3015176b49ee2e618854f0480e15,
0x52d979782985f91cc970cc67861c47fc1da20a923770626af73d99d8cc5d843048fa4f68a361786d961d3cade17ade81c6272bb861adeab19edf1fec954568ace9a5ff348aae5f57f3b1f3746ac9c0771e45e3ecf68af6ff4398fc1224eeeef2d6308f6fa865532a19cfb0c277745115a525f57176d1a41a075223963cfc0cfe6778bd4ccbe420f0c6750e46b2ce863d7fb95eb8402e3e7,
0x165c3319fb200e138f6f0ca9797d5a6ca62b06e6f157a5f7d105ce11f17f5d2b22c4cc67b2fd7809a53851f004d4636c0922c74241d838637cfe74d2bbbeb8bf8836a9b4778a1d1486f0725be0d59572d187f7f17f3b7eea2d3c6f8df690aee391322e8defa665a9112386131d0708f78a093362abe1c3c330850cc9918a38162578feb9f77ca0c207af2a91cf89c04cbe75b973f5622d3,
0x1eabdfcaaa18e0557d2d474664e43bb6d819bc1aed1e48f76279889b68f4a676e913bfc66c5e34d66e51f188ad9a6409c974cb0ae1e1eb69b9ef6e7b7a5881bab951e9d569a45ba400158df18079e10172231f62618ca43bf19a5820348145b60ef996a2015a747c54a8af3b8cdce4d43a48e57ed9ee78e5b300f235b6e0026d112536acf2e302accb4bbe8231f7c0ab9e55713f7124927,
0x2e9750efc8b6f824b88983bd29685fcefbaf90765efff99fc3f593d26063fffc891f337319780da9184ad0d3b67f2ebec5be88faf1d3c4cda32b3f27327dac50b8175db934aa45b17d882a1f101951ac684f47ad9aa96252177c149408978cdeb002b8e042fa99f9baaac819760a89204384b429b6242af3223c9b76aed428bd916de852dc3acf247e22bb195e52bd490bf945cb8b271b5,
0x1c6924bb8e7615b22517824ed5c6e10f20cb1415429c38011eec911d1848522dec7c1f2ec813efd6a92a727afc0936c02ae054e83cf4120fdb722306559a4c7ae612d7223894d5bc37219cd1ad03ec1978da4f1082c5a9d4f706629dee00ef40b6cc8c108a55f061257172bb07fea519042846218aae345a032e4e66352116ea0818e5f0c5fe24b506afb4f0e23a264b46e892d8d2e59bb,
0x872926e76af47f707691f4fa02dbf3347bd1e02d5e88ac45f6d92b5e839e3300a97cc48890bb7d5db0f105a935b2c07f64864a986eba8182e18d784519bfccf305cfa846410df236f6be6b2dbff43325cc9d024bc10ff6ade11e0af5963aa52ac51dbb3d07e227fbfb2332fc97be6a84209f799c42166dadce60a98771929e4a37446670b75be46740e86e72a2cd4ffcb10310358e3124,
0x18dae59eac3a8845a3a0464a920196a7a95366980cc0a2817f1f69f064c2055c74d42f6ac9eaf922b6345fb2923d0b2d721698cc8d4fe31ee5e078551ab11fbe0c637676b98cf65ca3c72fd9ffd212898ca806c0a964c7005e757db097dbca78d4baa5c65ba1a40dd5f4394490cafce82f1a416f9cf44a1780e73bd7b7fc2739f9b6828553e6cee4ef4b48603d5a222f28930ddf42d8f74,
0x2e0248e7d3790d1301da088b0a91c2a735fd4c104e1f9c4a3fe00e7322beafda4bb6d005d53ee91d724da04e2505ffeb1a6f91f6d0de05f1af3594ff1da9ae5467972a4c8422f2c61f32d43551364ea7b97c7b3089a090f48baaa97736d752bceeba8780bbec0e51e04957b8d86b0751b79139ddbc6911ce5ac7ffa28929dbbcab252d62502d37450ddd80ff5de2bb2627bebfdde374e4b,
0x966575fde5a0c6559df07317b3c9e5201fd45c39f9eade52af3d1f07212e2ddd09476b01a2d41f2661a8d52aacc2c452a18f68bbc7406265d5843edeeb65ed49e3585dd06e54b3b5180939a9eb892bd592fbffa262b855a2f348435a407556ac902dd2b6ab73ec7b2717a21db203ea292639fe7d395568c3452270d8fd933af883d2ece103e8d351b295f1265e02962948a4c825f84643,
0x1f81aa41e35c594d384b3bd3504409543429f21779603981fe56c060511cfc1657b07f50db5f262b90f58f87ba64ae82f684c0fa8df8416d6d61600acc2559e723a0a00b65d1ba906b7a07e52f1654cfc608eec8d4164324a6ecbc66726eee1fde7e6a73557d784d1da941cb80a122a02ee694a3d136170dae5b79ccff4a0153bf933e3b6988ef33f926156688cbbb729b6ba4b8b4e6c75,
0x226b007fb3e64508da46d32e3e139912ba974d5997c153a22951b1673a2c2951acf025f000690d025964e73927402fd58f0ef4ba30101930ab6a86786de0457e2112fcfd3a850649ef5fab2debf05d7d51f2d2b5b3c102288514de582258bbd7d01b2577854890d9339c421322641c4607d70a23296297b633305d158cbb1b18f9fea9cb68d8cbc26290955607e34cd708b41ff5facedf3,
0x5520dd8152e9ace009304f853a19695dca29c0cece4e03f1aacd54132d350b4049cf6a8e2a6b631390ea4ce7e01ad0f8e5bb7095b05954c2b53ab89b23ec687b5204f806921d5e6c6ffbd4eea21e4c7c8c9eef220ca005609e45ce9c8aa7d260caaaef7dcbd07ca3d318b8514c77bade55068b59b0ea53f01c90cbfe1a00556c83586fedabe39778cbac70fde397ff968e28c2ebad77ae,
0x3f005ce6cf655ee68c81bd82e79eedad29750cdccec6a3061c427703f3ace8a489672ae42d0ad6ea607213ab722bcce41988eaf11fc65e25a61ee5671a5e38158b1aef51f3080fa2fee59541acfa5d369358f5fff48601c8d882d3f2a73dfc75a8d82c7e8b1f51ce3c4adfe4a85cf46ad3d6b5c970ddff99b562f433c28c83d5c4272d44b62d97897f12fb482f47fe9232dc1d944e22de8,
0x350cbb4f0c2f0a0162b4e03913b7ce38c5f16143651ede6c96ef21326db862dc6d2bf40860455656d8c283f4b5f9dfae85a4c27d9be24b57be86e9860494e8d9f55573d449df59417744c0f2983ab7ee2f2d3e42266ddb9ba4a8c7064517a88237082d57b2b666ac00bf2e75296a8cdbbda2d28e5bc71652a063f6cfd46cfaa2ff58df34523b8b0966e2392fc24c8c42ec3f90e51bfc6f0,
0x1bb518b7eece274d8df26d1a77d220e404092a972c944628a056cc8f62b6c54d04298e586c57f83944311a40d7c5b416e91c38bc26031630b1b4a7551dbf8547790976795af86063a96ad2b8e07daf4ae83382cb4526f6ed2b97f41eb6da659b76320745b5aa9971f102e915d879bd2795bf88c38ad76eaed327715569d909663e34bc572563fae7caa5dcd901d29535bd5bae05c6b81ea,
0x20fb4bd05b90e86ce7d7ad4dddd38fb89288bbf9147bdf87a7636c3468a99ffd98edc2ed31f363a3562488e9235c1d86093c68efebd8d69531c9d182633419f7a0817889d2f49774e9c8c1766e5fe5a7e4fcc681859ad173924631713661a44e5278f55d8a17478d473039da3ebbaf5e33b079d3969a9046952b253a5119ba6fca54b578193b31465995cf336a1efd6a5bf245016917db9,
0x98d6b06cab7237db53171704351ec9109106d29b2ccf9842569ecfbe782d61e61a2026f262555786f37dd19bdf6bfad119d567a8a1c265eeba7785103bad8aa3e015200113d0b3c47c6b6cc4d507ded1fec55f8cf1bf1187bb8234c26553e80807d08883ee8259b8472f63fc3ec5f5d8ec7718c51e7507872edad16345c5398896eb9d1dc741b1ab6de6b3ddeb289dfaa2e2a3ba3e474b,
0x23fc6da1c33b411240e1f5be8b1faf722ee55f41e64fd946a97190aba30b78d44f5648eaa356267f558c649b97b3ecfe14efbe60849861f1cc88393e40fb09bdbe2a1ce9ccf8b2e50891f1f5cf680227975e74f2128147194ea7cbd4b2202b17e35312c8a6030cc4c760523b1ee4e2224bbf341370ae2576fe1944f56ca15f64b3ae202240b7b4745cd43fae31c17154b34db4f1cd6d2a2,
0x47f2e40f38174563d6908e47463b718500e0b74cf43c6676ee17bc983af27eda57ddeda461539cc74595e7fd2faa32f61de35062c05c4c89aa1d9f5e78b53f436072a0e339b77ca15d013b4ffca8d48493cfd5a82a802f974e50af430403e7625ab229e9d216e7c6b5cf3a041cbfe3c374c5d97f0c7098093cdbc81622adc57c8b68f4307568967ae8b2c8a2b969906cee68eafb246f42,
0x47a3635143ea799b5faceb858d27013bcabf5725ae4fbccf0ecd73e9533d30bce0c52f6cd1c8f036772466d22982f894443680b68ea51872d49d7843a7e29315d78d32f8b9e11cedd25986bcf816a5619ecb5f0bb02399a9115a590bc063d862672fd357f7e1fe344c7ae1f4faea395185e1065bafae1b3cf3374b8943bfe2972cbf650c37cac0b8ed34d77a9411ac749183a5fc8d1f138,
0x18c817a2121380ccd9365f7a719a410943642368aab130dba91f7b7cd22e018ff8274c35f3f3e8aec38a0fa690acd614d40d1c7dba7a0ab1116ccbc785505933f60d570720b8b55199e6e1b49459492f85ec94438f034e0f0345738de8fcff1809929b2d277e37faf12d9017344eb9f6792e7003af978b8538a8be33000ea863aed59d52a55ef40752e66cd799950d9bbe1f62e08f27e6d,
0x17da4e57d26af51b933555afa8c98bbd83cc41fd01513669dbe22e8a692a3f0bad4d659853a2a1bd05f76b45ebc3c59ae7211c8aaff0e3b3ceedf11d8ca0b3adf379886697bf7158c222a1595652078dda8a4677044c8f28bb973f1b74a8358a2f7ff2fdc2dbb37dab0efcc542f89ea9b7aba8cedb2a5e0e6e3d6718f8445e62106a7ff95e2dbcc6a2c2b01e16d4b4e8ad9030406fc74cc,
0x212b84ed5352bdebe039505ffa31eceb2a3a44f7a7a1fe7155ab4acfd35c0d592fcc2eecb1f135ff3cda3c325648ad8a7d4f72857d279b7ceb37e652535cc79f7c2fa044eb971aac9772a761027df8db7846ab6c1a927677a403fb0089103d048a1e7fbb101d292978ca5420f8acad2558272da059d6a9ec8775a05a2dc6e53482bae56c9fe8bf1040ae8b6322b5c74ac1f2e4cac95cf1a,
0x4bb9cb6ab694762b97e2be13885f3c94b0dbe98508c4c93ebeed787f2fe28602ea2e9fbc1fe82e476f604d4491732bccaec8ba5d40d76bf1962cd1c239e5068f61abe396f1b9d6d0ccd19bf6ce5b5e37dc4434cf1dd7912c7a0b2af76ca83a9677aef042c00b4816fca9b6e80feb0d0ea83fc73fa04373e6a244171171b8ab899e9ea43f674152920e840324492442d090dc612cfb31130,
0x1dc852ffff764bc144c48dc1ea8b3d4d8edd14a2936013eaebf00191cb5c8a74bd9cd4821354a655488e632a4cc49bac6f33065718506e90098be636988f8f5f2f933a53b80bf5a3b8352887b1dce91437d3f8498a1de02c9feea884df278d6a438b73f77e4f66d14c6e61a3b4929bb718aede845c6f829b34913609778ff0390afe871c48fde38bb6ef91f65333eef7be1c20ca4a9d07,
0x1444cb0307daa31df720b4eabf3014211ccf567547e015f4ea877a301a45f9fe8aba51fb7d4e4a985e885e531826c8ec1d452a8235acac5cdd61ed2de3f9d9982d12d3d06e75fb6fc98816bee834cb3600128ed71d457c9b97ddf0bc37c6eb203aa7f686ad388a0424c7e7ce7d21d75288e70eaa3de88c0dc63c08fa2bc9ae5fb10b95cd242db52b641c1c2706e996833824a6044e329ee,
0x2eb4d0b4f824c3e0d9ad8f70da28d83a45594d27ed2a633b9d647de272065acb921dd2b5b512fb8008a73f22545c304a2758733a226a08200831040f27c819cb077f3efce30a5f9ed7ccd1c7a187393202bdea00a2edaa573b182377c51aa0815ecaf4ec4b70f4cfe0c3ca31943a6a27b5796f0020e45a5a5f495a1dcb3ada529628960ed2c7198069ed3896052307a512da9b88f9091c,
0x3b30b38c632d73d5fc52dd028ee9cb7f7f92cafeaaf40afc3583515daa71124b55e53c31993917275f58a1ef49c83587e3e1cd57222c2911b665c65c09fa33320e7795f6ce489c6f09d8240e826d3eeae209c68520f380c770cceed2075510269a2a0cdca5c17871aba507a59781c2e4b777be66d84e3f2d92943506761fa99eba04870639a3d9fdc38074fe0ca83d16183b177cea3fcf2,
0x12401022d94b040395e883f3bca452bfcfb3d56e6d6c000bcf0fa5ef3b31e2ea4bfd9fdc43f355e305993ea6796d155aae86f299f0bdb01d39ac0d8ebcfbe40927672713c847d849a52998bdaa586b8d928f4965ef37c4cfbe3e9d3b15991577014030ad891bb77bc44569730adb65e17374bcd342236a265fc4f36242477ebf1c88017902e4946ffaed0f90e90e3e012e40234f9855a3e
]
private def ws24_1 : List ℕ := [
0x42eb513194d793e415e94df25e8b01bcace025df71908bac88aeac294f8b964208c71c8bfdaeeb14faff54a756f5bf15bcc09485f5b006de815b2aaff4be6298e1db803f48c7e94d09065be6a1ac7c3f6411e264fd9a5e7ed06e63440cfbd2f35774778dde9fca159bb678e504eb804bfba0184bd03263e0a0c8db0b26083cee67534834d6cb622cf8e412fa1495a4234c0523c5b0b1fde,
0x1d8a710211cad08bac06abd121cf0dd238930be4f86f8084046b0655385ad2acfeeb97977d75ed0eab3f1d62d5a4c242e6297ce011fb597b2044b43fb32fcfef30b9bef9843d1d0c101111dd7a9197227175abea05d442242eb27ceb9cf566e710697a80c30536021d53727b7fba44624a54283631de146d182abef4ed772c13348e10f44a1b8e395cd1b5a366d1febe904a075825da5ed,
0x132ab2d4c062a23aa4dc94263e5876185ea1c19d31e21fd1f65486bcde1d237baadd50eefcc758282e26dd93620f2f6c5dff8371c218c72954c7ae8469a6e9481d774046213847fa0296b7fde945a1dc4d0f027d8daa95de1be5ce87928bcc1cbe74fb7174f4223a9a918c4494565d3d719715060d1e4c4cb2bb50dee62699c22a690b2b928fff9af82f9f89491b29406ba0a566e0e9557,
0x3b9e313d405f5b9cd7b0305b6438724de76f1fc9524aa1d06d34efd917bb4cd4865ffa3d3c22c7ba13368c4ddfe30fbbab77334cc332d0ebc9353021a14d3ff8df58975c99803fea1c07925e765574624aab2558f1a956c709ff5cd25a9db45526eaf40d978ec5f090c964d3b39e1457fea7c029fc426e3d766f53958bc05a5201abfc4b74a1c980cbd29c5a5cd22e365314a5a2576a6ad,
0x6574b53cff6ac2ce5fe4e0f7d4a8b467b7a272bf81c86e77b4bca6e4e87e32cb61b7e5db4e6c2528dbbe09e30fe5c6cfc6a3ab7a3b3760dca1e3f1b6ec943b26bd000a5545fe22e136545ac65a31e62b5627fad3861c6679a96004e95d69c1ad21b7335b67bf3e17e21d57428ea79859d20f33c71430d04ae8f0fc6c3d444c2da33f8baf2714160b8b5e0e918513b573fe2f0f8ecb95dd,
0x1905837b139bf61a215fe23f043525b890fc1948f20bc14d4e05de1929a6fe2b6743bd5d62d3da4c5fdf7cbc146158c5479ef775d9824742997476c5f1d62e58388017ac3a2d3a9bac00fb52b1a3498665da9ad41df42a181b2ec8ca9255dbb611b680c1bacbefc7454fb57db4ed679b1ba3d3355f4411e7d9b0819763ca5d44f09e09308043940b52fd65a31d6fabc3ec3149ee49f3818,
0x2c1a394d627418ae2a8e95d3fdbc28dcf835cfc27f40d8eb8453fdca71c9a89c535f755995a292b827c31fbbbc2d8bfefbb1b902b387ae55bdb8ef3a61887ccc550fb6971a5b46dee3c179330b546a79e2adcd3dd7ccc351603f65500761438f72e261c9b54a75be7f7ecee8b76993865dec22ad354e13320a3b66b016dae6df62e86fa0a3ac5db0cc40372c8e9d08bed738b9989f8babf,
0x4fc6d2aee0b9e291e3502a5c345adfb17560a1872d21fcfc2966563ab8bcfbb581c8cec9102499780729902dc100e97cfad06bd988df51ae10b1e1c422bdcc2c3d8188d77df5573a94c969790144d4ba396fc464402aa56a93b3352d78f03f5fb31b84c8b51ae43bbc2b3f63502cbc373bf66088acde0779c176bd977a4250dc6da34c38e95b4f8a8c67fa455402a81835814be41036c88,
0x3f35ed384157e8449f8779d49ad21c5e7a8206c5398a842341ac35b592b68ce571e94721e6c32f4484352d042a07020231c2bd40361f1069dec5738fd65453f5b02b2b6214167f8e313bad7a3e434ece89a3ba41f1f111ff2fd32f942146397be22217a30264c3befcc0d0db619daef45cf3c4858e53d01f8506320e39fdccb78a0473c4c8bf0e43476655af85474f9e9e2bd06478728cf,
0x30e95ee9873dfccb027fa10f6e0a6472b870fbe6bed0c86ee0458b47b498acca8ed3b25f7385d2a54289ea57fc668d8fa9bd59b45e480354340b39d2661743cc524c964898a8e61bc5686b6339999a09c97dc9844631a3e49ee4b3a5205efa9993bd51d05f37b3c32f680e607a75aaeb35d00433856dd0d06302f85d7b948034dc827748ef4bcf43dc3fc7fa8ec8bc19bf0344eb8c138aa,
0x4164bf027d37388d6cf0c8a14baea92fbb1688a7588b08a762b6097ebe5b4625373232b2a580804a92fb60e23fdda87bacfa6119da03ef964c0e7b2b3a20eeffa48f53aa9f676b5fb06698ca635133b86458e353bf500af036fccedaf7b14cccd8f15299e52a2f1fe6a39452a53c76ddce5f8a1de686da9e92db267e2e499b86a5cc99d3111b2ae434cd6505ea5f679e3cd5a9e0908cb46,
0x143c5eda2f4815ecb6cdf90209c5f1950543e50839446ddf746df4cb2136635d1e61d420b1967c0b238939bf2ac4bbcbe8b11947abbf22cf99406a3b950bfe42ce747a90a5e59c57d8f9a9160752a18ec5e91e1729dd9dfb0aa7860b0c0129f220d20f9f5cdb00b508f17402d35afe575d898b73fe478d38a213db1be9c2ff930703285ef9fcf6a684b51a1c5ed3172b5d3f86f9f02b65e,
0x34d91b3809a2d12d222666fac4304f1b17a8805192e4613c8b01f2e569f83dc4baa8d53628f1ca6aac9b5e37328fd130472d89d7cef82635e0d419bfc75bc2b3c640b980407f9f4288e054cdd19e331e1a6288f13887908804fcf9fdce035f282bde78c6021a26bd48d9375bc64e5427473b99ef1c471632c8e68ad7ff96d65f909caf2e3276547301aa1d675a588efadab31ab6f22b6c1,
0x10b4dd622e5eb9f89cc3af64bc2e372e9ed1b1fc86352f9f254d129a6d3bf30bd50bda9b63fe97d615065150b0f5ee96cb44d965336e8878fdd6c3db437003b1dec50b3241348f49805ef8ee5ea96e9e40ffd606e71f808ce53cce917f40af556c647e78d9d1ddea3990cd0e785ec3d96a9be17e6d40dac5fc30beb22d66c04ea8465c9a746275b0adc8a227d79c2bdb682178c42cf937,
0x1be5b7a02d8369b33685ef7ec8b5e5d3f8be77b12c0ea9cc105d3945518c600cb081146d4cfd537eb9b2335cdd8ed2a0390271c0ad3a611a07e1d2ee476605f328aa834f477c1f2ab96bcc4135dccd4fe4473db0745a157ebd7323dc76b0c6e7c68fe39574d6bf1501f5b907f5ad0eee8a9c76ac4d66f315fc4ebbd41292989f70b5aead3fa94d787c02b10d94d85a9b850fa370811366b,
0x20a0ce082f59cba22254e70ef3bd5f5d723ec2d5e5c1675e7a9fc6582bc36c64c5e46545728438dbe4079845ec0f018fb51b591dc17d4c0fe3e33b4c279c9bb030f31bb1f4f42935575cfc444f07db503fb01d5506bfdad30e0c750444b906341f4e5a8d95a46f273c6b34194eeaa1a6e7a392f7f5df0d5d4cdd229752486c5f1a4e136042d7998babf76a3b87cf5c11f0ff4c9c7e6af8b,
0xfd26ec6d4e5b49505bc1ebfefa649a3a9fba73ccbe7be184df4f63f1aff5ef72c00845bf0a8e37572994dc8b2074c21a0aa3c311b0fbfcda7d7c38e71ae331c6183ddd15ed286a35e228f587025d7e7ce0c9f474735292478725d3e9611c2722978bac681f70c333bf330f8c45d21e897d7a632763bd6f462f51d63b545aac479c789e686d7dd4c6f60ea627b0c41045855daf12600c22,
0x384c666d56c25db7bd0eb2abfd359855940cceba1d1905d267c87e2021841f3f6d9207fe5a3dc1cce9448fe0a04284cf3a13201ae370e6a2588aa8fc6753c36e12f92e19107d6c87b760caef3ca3e67ee09c788251007682569074cf7a2c95f3ed42e23a6d69c8f6d945d5eb9f0404f62a9a079864ddb7c2a90a908bf2c2cf350f7a84183214623d51af6353da5aa7b2f7c847505a3d24e,
0x3c830b72e10e2e6473f9c4d0d56e0d567bfafaee1066c372c3007e1d092cb87e3986edf05967632b6c079bbc7c0dbe1e14dfcb5dcb0eb47ca085f97d567d169d51c743cbd748cdb571a31ecdea7708a2438edd56cb8323368ca02d9b3a5a3e31331769aa5c778aceb2ed3bb6ee9abd5ccb55d46f1949680170737b220afdb206ec710d3f04ccf1e309f6294774d3ee91d5542cd7d236f17,
0x113d29b7fa9c4e4b17d2bb4ca3068373e6fdb02d63432cc87d099b83786a2aaeceaa19736e6cde3badea3dbb5c10fd4d7438a37a826fc8f06335cf9a2ca7032d3f8c3adf777d2eeda532b753e38b30c75e3a7e1f5fc172c9139e3c377b9bf1cc80c5a9f2a30d79c595ca2d702fc7f444b5745419efcf268d684ad8ce4ec165f7beef22379987527c6db70e0dbe6c0ff527172320e6b789f,
0x35002b1e8aa18abde4bb199f4df708dd98f79ac9920b5384773e3e4b700709422f62ead4dec5b85da90a6f67233eb839607803f7fc2acd130b0b3d691387ee7b89e75763dc38698080cf84c7c0bc3a6916bcd95c25398f2c34512fcb2d071b21e66652da83c4e5f6056b1387eb9663ead54aca86f89cad60a5c17b091aba17e89dfec48818edc08eedee5d2cfabaf5e4ca8c083802a73ca,
0x141b6bb523ef44b164ceacf2bdf1b62a3051bfcb62add28670f258b9b830f4b59103b74ad4a9a00619ffeeae73beb01ae67041cffb8afdf44b9a6483f2146a969b904a2b8878edd81b7c79ef10c2fd61a07c61c5d5652c59e0b902e9466f8d6c389c062895825d84075111b58e909a45bb5fecf56d4c1d64399f9ba249e0bdf76a8cd8293fe24c2c25b3cbe4577763bc3642da2e182a814,
0x4a3d1605057d2c0301f3160366570855d7091c934c3125511711246ad951b91371d3bbc9e2a26e8990ac2b6616d078fecf4afbf5673a383118cea02faf41d86e07e548d270a15dfaa54a66af1fb3a6d7ae9bf60ac4520c72d5b8cea5936a8bedf33029124c76537b6b90ac26c8b59eba4c4c08114a3840cfa5aef1005d73b8660fef46b8e49d918ac821184ac62f6d7ac3d90a7766e8bc0,
0x2ce712907cd0d463ca2f878e8865f581b268ec6533953329b342b9313fbfdde7ba45ea9ce4a10c17bb57517ccc54c7cff35aa22263b56da4c4ce400b381b65ed5ee842080a61cbf22c90e9871437fbfd91dced00376e405d3bc72ac2be9a0b83aade5fa1c8bab9b8b5304e735a9d9956168a9873d63f378d2a7a3c9be00a0a8b5ea14f58ab00987a4ac8b12dc90f235d1c2ef8a2775db51,
0x1100fadabc7325c71218bdd305bb7608503783f9585c3462da495fe8220ccf0bee190d52f892241e63a7dabda7289f6225ad9523f6f4cd945c9dad2256d2aa2885467d36ba4a42994947133d30df14ff129faa38229d30e31779d963502dad79377baccf635cc5c137395dbc9089d3b8e9f9748142dfde847f8cf5813b03d994e602bb6f6ac53dd01a72ad8ee83460b0c0e6e988361b4cc,
0x192b2ac71af731f354753d5d569d1312f41048475db408832563531ddc54927193c5c8de698023eae826fa91f7bfe975f8c673c7a7488017bd1f1508dd3d62a4ecebbb17642788ebd9b30a824af46036506119fe70de196d44ab07c655bd29968831c7319f3820c487abdb47c3b35bbe8994535d55539a2c00937588b9e4bc5af93b2ef0e7962aea158b92043917a3102d4dfce6c471a19,
0x14e24fc64e21aae4494aa2b5acbcd01755ce0dc60878a11587984ca1b168fa543ee8fc1f36051fe5832dbf20f54d23c2f45e67b7828c72833e2272708ef5e12d52c14bcfabfa79a3318eb677909781d5b77ba8e0eba639aa5a890b2be5d43124841a16645e672a68e0a298e5f0967ee3f1e59351188316ae2a9f0f1201f56d2c994f8c4f4ecb47941a8361dd5720f450f1ecc581bb799b1,
0x2bfb2e2bd184f03ade97f57ea5479ece27c65e567c955d2a30913c73584b0edbe137816669424fbe6cae8654e5cf236095a9411f04790431148dc73b7c493a353fc94d8488e48b6012482117a1e929bb4548f07f7542e4e91e397bd9dc829d26f0190df3a5e7b7371fdd5c40fb3c79704fe503ba23182a0055f72349875e79f192438eb4be6bc1c0051193c996463a993b9816788f95c2,
0x4bbf0ba6c595156cc4fbd4ab4fcff0e8cf9b652c7ed6f2aefbb5755fa8ca1ab9cacea7b4232dc790df44864366b2f3eb57ed1141e3e2cc99e8c7a2c889ad27fecb163a36c51b4aabb402a364a68c3f56fb7bea6279fe24ed81990e5d585d829b6849f115e26286bda49d8d6b66e7504e723ed99c0f7d66892f86457bc46b697b1fa4fcefa3e2c2c3e827edc8873194571b4d8acdfd9b8d4,
0x3c6c413a3328dc212fbf08b358869764c73445f24d757d4fe590fe541783a889a273da135b82b60f5dab54c199982c21a61a0c0f560e780271c2ae54ec073b396b989dca0e1282c2358aeb288bf0797cea2e95d7478fe2b3ffcc3d00cff88847a839dd974799bc9baa3a56e20ed10cf76b8eaca1b55ac595199e737a9d8f7dd1c4efd7e77f673b24fd4596a4900bee8dba1c4b755e104c0,
0x1fe94c25c547a30eef1c6284db47ad5e3cc7e96c3351b580c015e7adbfb73e92f699554d4dc16719daa7d77f0fa08002be1caf80904b6c4d73d8baf0a42321559d11101e8f61892adca694e150b91b8b3f20059fa4ed7f0716f47094cd58bd47b39ba41458e37f68de305b6148df3864ce27a9d9599b4b76d794c5cf3f7553cc370f6fc46510084ee5d3e68d1752bc7c81a8d90ade1f538,
0x4f9b44c6edadeb9c0ea021a5c3537a29698870646983bcf0f6cc5f87a20b2ea31d1a8df6d41601dac30daa6c31d3a71b3843c61395b52d86ce10e335afaa8a78f2d13933822fea5bf849559b3a06f86002f77e7c89f0f7f5e100ffbd754ffd45278300b0e26f9f7b2320c7a39148143cb9a8716c9c496e5b7097979fe5d987be7f819d108b2202011f08916c3dd9a9945cdec6f6d098f66,
0x3018d74ed89402be2fc4a612ab6b7fbe1104910e662b4ef2ae7caf5447aa420702f089c25868eedf13fd6d276a63567da6e70484be714d4f4f6e46e94d8e4352aa4af170b325ec222628b43f485a17e50156c60b3dd859de0372ba75f87e1bfcce3617fdeaacdee667b5f468014a1838b7e3722b04f492d1ac685ca8a4d5c7b834ab02d992adb50460a59644fc4ff0a5dabbb33b8b53b02,
0x4b4e4488e4a291f58512a0c62b0f8749e86acc6d6dc72c0840c2bc114caeb0436bacdb63978d48fc2dd92087cf03007a53eb26cbaa327e7cf2efac2756d005524ef8ac929c4990cc815ba91b134852a9ff371bfda1d3c2d951e2aa0e5c5fab8b08b2f5acb6159a00c8f8c1470d69bac1274a02fbdeb2835c12c9b5986cce9d49b9b3b0a2506c09b88daeda58e5d386da6b9f34ad310963a,
0x424e95400001e2b63f3483a1faf595d8fe312ae8aa9b14de802196aac3420fa58067a2ff7372c5ce638af408fc59134787c0ce925c0cbc0840332abb8237d29045398a419bf6c65ec7bb47c72768c450c7f1952b1d1ade914adb4574d604a176d4af34725aae66e4ae7bc78e8b98bb3e5120d869f5bea219814fb7a5fd30732761413967167913e16323783e7f95c139972f2fd40b79e21,
0x1b6c887c3683c06dcc7d286dbdf589567b4e6ba671c5738589c7ca1201ce0088ffce9d279847ac39f3631066f7c741ef9442da0ae950cdc5cb496e3789106886fe8fb6299cf9767cea61418af403e6ab72a96689efed36d67bdc027f13e3a1063ced567550bf9b711d6caadd93a217185374bf897aa6e1003404b1ad7a39dae2b79e419da4d30bf524ee2e8ab015bbf64855ea20a9ba3a0,
0x12165c236e4828ee57f12464983111bd11c20ebb7cc2751eb00b7f3a108673a2f160c4244b2e8b47a51dda0624ac934d01d6d6eb52ca1298c7f1f88de6cb1a98d140e5db59f1e68fc2ccf4835baba9c3e7b7cbf419e402961de06130e79c3ced7f670580c0d7773df037696524a1756a7f287e02e8818a97cf3d8e1399da421a8eb1f0d9ec7687bde2f3997cb64af7033f69c7a59c0a80d,
0x699fb4978a6cef5dd24585b66867377a900153765b038b22c64418262b42b1e9f4b17058bb31c5cff21b3517577e0038bfc3b02470447f16ac883c0443378f8fd9a0ad4455102c77454992f5ddae8b5d9b09e3e54da7b8eb598ff7364a65af9f58943fca0fd40fcb8b488d0d180f9fb4bf5cb87db1f703f40c91c5b625be8d09f35b6da23c13a571e05ecb93ee79f7eb2b658cfada257b,
0x20a3a7a02079a20cd76dc6e4a47d15d48d73e2b8bc3117f1e6bc7dedf0133dea9bbc307eebe2efe77fb2aa76b7eca40eb31d218c607ac6643ae5c6db02b2a9ef6071694c5f5f5ef6f69298bf809070338611f7047510f7df98b63d8e6e2d0f6272c6a99af350f7201752488ece541800511530b242eaefc32ac70884e9d7c8bc9e40e1b223ab3fb1537c54f30a33d4a914736a35f32194c,
0xced16cb3b8c51da289231feea365516fdc4c5dfcac4fd4f75ad145644240c8f9cb9c4dd53d3297de2ac72ebbe97500af85aacfd5e4b5b1a5b91f65587fb4200ad0e36b5903039dff4935c250b1133f02f64f500c81ba57e09dc376660e421664d1f662df804a04ef647650d28ef94f9adbe40ef52fc5164417eee1418020e58134ed78ddca8d44c343fd150189146f06df728747bf20f1
]
private def ws24 : List ℕ := ws24_0 ++ ws24_1
private def ws26_0 : List ℕ := [
0x3c8d40df531e31dbdfb47be56e0cee60ffa1fe7ebd1922ccd11346df6b1f9cdf487519d665e754cf760f77668dfdf02227c26bb90f03e17e42d517eae7d5ae2d7ea2cf10913e570439b332dde964a8b7afdee05c6631dd88d0da68828c6ca5d0d563af0569a9fb6867aa46b192850be6bb24ba978e0cf6fcaa4a76401ac6db7729b159a6785c3716f3a630b5d23de9bb0f842f49ffb0d3cd12d156e426a160b3a6c280036563c6e8fc8e14394fcf75f6d0a242742b5e087,
0x1b15bf981054dac62ef923ad9d6925e166d3726ccabf187f692b200336c38f78f842b42334c4074357f99346da2621f550962b47d14216c84b36c9d46c85398f77301b6e4a6d07d6f65348de06efcdd1ea8fd87a6d62e6597568686af32dc35e621d37051ca4281a32404cfd50cab52474a6dc7b55d04f3a2c92ac401aed430eb11082bb43d89246415a0e8efa9be1075b9e6936d18fd3edf50cbcfa72b45d4d4228f3fc4f63a2e29f495743cc8da9f584a2d1e31db6340,
0x4ce11ddf29c9acbedc096730d51e552c541c881655174057892fe098c9de01f28e694103e914d798ca17d920f76ad0e0a568802278e970600440c3a2f6ec6ec56b3ee953f9dbee7701e2580680c9717285b3f8e9516f88b5c01810e36e5c304e7961dcf66c570b3453ad0c159a15b9219080d5c12cd1a3683d49b604f381db25403e72088acbbb3d05d6799e95afc96284fc1abc206f1994676466aaa4fadc621c18585fa6471e1f1901ca2723eeafc5c31393d909238b5,
0x8cbf393fb5a44404db821e6173bda3e365d3ce60380ba34f6ee57a1dce10ae016c74de6bcc745ca8d9636b9e86e80112ff0cca19e62d23bea73092e132bc803f5e9c4b1fba4e141c0bf6d4d6d648fcbacb22cdb03aefc8db7c3b219d9b5267dfe129157d06130550b72272847dc58b612891f677cad79286b95969697e1c07ec3ad55fe7650864577fba9267572eb04f8358e7b2d278622865334dd2bfc5b136af3a8be74747483e112e8af7eec598303b37c770106cc8,
0x50c796c07932e81e8c8c54bb3b2012342c026e636bcc38f27c6a9b73c2b525c83080ccf4ab2d694f3ccd338326a917fbf51510a2a39f515743535ee6bb2e932e2ecbdf88b9a27bcbfaa64e592919c9128a18a630dbc664a53cee881f292ecdcc8ba15be0adbc256cdbe4af1906e7b6ee2c65937d511568f7f4d0ba7625019e8670046a775086b735571a4f603e9ee3d524363699dfb270d7498a20ae1fe339b9fe9608059aecf3519b8da6c2340d7b274cb85717cb6569e,
0x4bb829b3c4031ac027a75e652742b366bfdca62a7c32f77bd09ade88ee0f2ecb61495e0bdb7b434bf6dc34f1cca1ebae5c4369120c5f13efbe00e39482656e327face3e8d8f47b5bed26909b9435676147666bc33cf4921255c93cfbb25013d2cd8c85fa67d6be61c35a3c61ce36616a75cea8b3a75c463726e728fecc283c24375eb5468f88882fea9d66b1fdbabc2360ed9d1632ab7cc111c7bb10566d1801d88d9645384249b338ff8f1841441e1c9232ddac26bc048,
0xc51ac19cfbdbb3466b12f843c4caad4ffa1695fc7978178dac10d4c61ae7a85f490b7dbe1b16dbd128162d606d01e0a02a768425a12c0cd419cea484b7197a0a5322cb5e23c0f640e1966f5418411cfc3ad2e1404bd45a26c7fee09a2bfe6bb371fb428b65bf536d0857678ca62b474794abe5f83af928cd535e169d17772e4235e8ceacb014d57fa880ec39fdb8b23be459fa86b4bc920671e858914c3fe8d35514abc83385017c04c2e64443e90a06dd09830f1a16f5,
0x4a0ef6883e2dedcb1cb3e71d4b153e1d296bafa250450c57df716b72884e2b8496ec96bc8bee056eab452dc0909a1e7f310a2c54cd5fbc1b5c26ce6c265893b5d5c13eba353bfc88d333a331acffda5f98476d13ff28884683b4371dc392eec1e4792f54349611e983e76fb61a4aa86ff0ff644915da4bd1d8a2c53fcd574fa01e9f6d5daf28c26110773ee546511cb7fe331e4608e6e7b1f3a45e65ce7d571ccdae94c3ec06c9735bd40cc3b455cd3811028cec6be70fb,
0x1d34adc0c2712d2b9794c27435df7ba546f7a863befc603f67b4b7e62af5d1aa96a6756bf4b1f59fcc76513c3e6bde6e0f58a576d0567614ad8c4be0b39baf703ac0c7e2f6a9de1e2b3fe14fde3bfb6b36fae79b61498d6963aa24b2a296de8bb5b73a6c368ccc4a2003fbcaff4a77fbce065ea6578545d4d77d0b2198be0ccabaadebda37d9bd7db4ddf97effe01bb1fa93177ba4beca7620c42b72a5eace4a2f59e874275f5abced6f89bb1cc5d74fea72cf9d6e22689,
0x32d86b2fe6c6add022242e2459153c80f498744896e45395d8f9a5e1c3b485f1f44eb5af352196c2ed423cfb2419a3443fb2d7c18d11a172655513359148bcbb5691eeaebc0a3a33767facaf3f06d5778e8fb85e1be748b09fdf095950e461d5cbd9feb76af62315ef4c6cd0bfecd66c206eab4c0ad64221eba955b76761f64ad8d9a7f8d178ccf209a4755b6313b53f71059943e6b05499fa39e5ce824dddaaedddb4d38f3c1501fddb33cf22a2e534a13aa9fdcb6c562,
0x5c3a54496f702146d99124f0a6a13ac2f0352f2ed57338b12a41e0b2c79a12825cd7078685b56de2504ead759ed7e3e1f692cccd5ebdc67f39cdf740f2618bb67c2c867437de1c2fc029649c7d702f86252d50e77444c4b2cce8a31b4b32023c3a9a6e60d0d4897e45853b7ac6798f313562611172f259667df0c356147498736b948a527773fa0d7c972cb8e3a7b6e5452ddf5f59a639777854bde4833cd043629e059ac869f782faa0c45badf6b4af7cf14e55d273f9e,
0x1720778188bcaf7ff8d8180ed7013cab00fbfa666b0783d04f3ff5a09eae8e22d3d747003935bf0ad3b4c2a2cd9c3dc78c0b1260fe770af2d8dc280db917ebdbfa1019256628f0f937ec817490a015565e84eef750c04174ad1588ed32091db007861c4c54fc69a268de24bc077df11ca8cd78408c1cb964d1854c8f23480b63081ab250f82f77a67badcd156510924063f4cca878162e2ae93de44b46f492b8a9946bb24fd9c2d950fc9869a87b982db613ce26106126c,
0x1a7d7ed222a417041498a5d0ee4a011cd47380ff41020c26bf39c0d2144fc050d64266987b7765049f02b80c0e56b2981a4bba6b05fabdbf31c2b8cb0617421c35facc767df2ea77378a98383ecdbcb05a463efece37ceedbe15eb9c7a054b0c2e56b7a8efbc01d5d4db4d26dbe498aa3a5e73e4153f76011a86283de24b885f67faef29ae0cce42952f7ff2c11e5aa57b11317f5e01b474024943c5036e509cdedaa76ffd0a07107cd56707dc8959d22a86cb35db2dba3,
0x485dd8feb0cde7b1bd68087678f05b1d6f92eb4541cdd9c4cc80c011083fb7f151ea9ef8b7f046298118a49fa8fc7c65209e30bb88fc2db7cb6a47f87f9df2fc98b73c43214b2cf9e7ede8ccfcfd31259c47cd42600aa12b303a99ce75cc423c2268139adb0cf63ac836ea050d635abc502fd8b6feac3b49a47efa9bac5bb203d318a35767fd260255de267eab304a915ef1c84e21c0d0f7a20361f193a3fb5556f16df4b49e33939a81a044be7f4cb4e24e1a7b1c5203c,
0x5a21574c2f325363b82b5aa6f73dc944a9c4994fc658c8ad1e15eceb699a9ffc112aa73b0dd8aa06d1660875085052b5bacd6ca2411dee46a847b57c72c01fc5b3144329222eb8394ba359c212851c66332f8841811364c1990d15b3344cf9b486bace7860b96c916068b25e236bde7a66694b94a9bebc96380bed58bbc9112318eccfbfa5b8057c2f7c8c1cdb8099b10289e8f4ad149877f886bac30f6e839868b5d44f3337874507448987a4932e8dd5dbe18964b4458,
0x1c3b9d25fe6cd96622f52e5d565bfd35a52fcaf5e4a02a302a5895c973471f50d1cdde1c0dff9f4edf7e50e586dcbfcefbfe7857eae5a2a072aae6c56b10130f141c63cefda425d2c85cca84d3f3b8a9c29ea25ffec1668e0e8f46fd5cba71f20fcaf04681cbc39f41358509731a92a7ed8e70e02cf2db3562f1203a2a9ad2548cd3ad6c7558ce01417a7ba00b6fd66f7c6b6a64a033e64ee4eab8e196b39d968ab4e7cf2a3b00f3b415f92a49e55e88d5cf4fcfbf0b2a0,
0x9b5bb6946b72f4c727c7fcde973b2c47f463834fe681b5a6e1917ef7908fb3af237c30b4bce7817dba8fa18e642d897d3d90f84aeed723b2e6d424f02f97b69db15fe0d03afedb78f59232bec238111d65dd42612fce3376f899fb43338702a9535bd866170e5076127142a87982168670e44cb368b9127d77c22c96f3702e94eace4e2b0b516b164423166cc7cd3e079fc80e750c30e46bb925f77fd834e0125e4ecb27c29e52186e9150948b450ec21808353babca81,
0x47eb5f4ad67816dafa79376a37b6b5d15f8a8316fa2101c41b143da4001ece4b08ff59fece5e75da435c08c434175ebe15082e9299ac52ccd5bdc945c164395a5695f3bdd1d2b6e5d5e165d5c341bab24a728ee3ac4114bfb447d5a665fb2bbbbc155e95c95e7a5e66ef40a271c277c81caba51fa0ec0f0e913bb57cd9fb1667b81b4825e3fede06d29bdc9a20f9e5d8c46fdb5c6758a2712bea99bd8a01ef213ff35c0310f9ce335d8c4d4d9b6fb5a670a1f5651bfe5d9,
0xdf88dcf501fec829f14f669ec18e13ce71c3327a2f7e793fe30b5eef3f323fc2a5de443c5afa3a5d47918932d45efab699869387cddbb4aa055c7b461ec605c20894f2af0f20661c38b2c7ec01b2265075651b527909e0b91809d6812dc434c6b228ce374e9febece599b42c18825890d433371025aff6e14c4c8a58b7febd2d9bb51f04d0fae546ace855e7e06075cadb770a9152e528b503f2ce186c099058ec3b1587e511a3589ba7dc7d362358a1f8841639e7b722,
0x1c8537635647ac7c10a4da702bcacf4863eb37c31f82e17c533800a0890882df898fee603c3850ce11b3dcbcab1ed143317bc9130d0db9e9d3f88f21039c7eca50583e06ae735a81e7ec797ef21dd38b2af3e20032eb04527238019bc4e27070e390be297cab77a97aa6c8982b5c672d10a33a820731b5833fcf381fc69766818459b96aafeb4c732ea52f2373befc16ea9f25373813c270ea18eff5125b046f75921859907373a87a3d1cc2384d4867a3b040bcf74b41d,
0x4fa884005f1bff51820386c7d4154db906b4c6e16db3c3895b51006db613711c1fd00a2d3fc20e2ab9b738268e4e5a8df4801f199a1be066825cc8380060c05f1f9b7e6db616b2bc8a67848a2ff1fe9f0ca67ce51d54dc111242b99a97dbc0cae8412492bb89ad7e7d05e915e64c67bcb821ea30cb5dab40e9b6866054693e79fcd91d2eeb98c59920e88a4c9227d9c199da93c86c4cf2c351fc9a0c10410c01f9c53cf2e151136bb18cab8e547eeec081154c3997a29c0,
0x30af3b06356367f55277a5a73c052678f962e2c36af25799544d533d488850af7050dcdd0fd14306a599c4abc701e7b4ce1b578a6da562d03e02108ab92be1166edb89ffbc5f6ff0de3ffdcec7f414eca8bd8d73e7d649878d19cf95842e1117cc398b03240d49c2ae980ae901fd9c717015d54499c24e8bbab16e60c7e9f000d2fe92edba20cfcad52727c8fb2a1e14af4cbb21ba00cd6d64b19c5eae42de2e149ca0112223ba31166cb5b6f594e04500c84de35e0f0f8,
0x381e55a12e618152de939b6dcf4972a5a351b883c37c301b2d99cb478d9a9ed20e5b43f49ceefccca4ac4248d2f143896a61d152b01c3b00c805a0d0bd3c0a16a94a26deb5d5b77ba4d74715e63e0d2da34120a85c30b841697bd8725acbd38c88f00ead1932f722c58d7a91eb585cfabec32af8db125a27a087e3fe7dcd3e0b6a6cce556392ac8ddab0e0963f0032c8954b423ce6cfd80800873dca299de2dd3386cd7b5650af23b99aae13ac7e38bfcb08a7b4d290b4f,
0x118064b3e10055e287e8868b27ec3a11e109491d1c84c862700331b7ddea621faa25c7377754c2e086c1e0f867db0eae48465532bd0f6df4c414ab919d0f12a5023f72a5b3d4e71e44c0cdc399fb89b36b87f0b16c07f3fea6820ba08efa724987f06eea46c8b229126d6dbb6a07bc3a8095907b1e5bddf8ff64fc4c3671b3ee5cfb6e10f1b56ef207bf8673ba9ccb4085ef4af15c725208660331f3f838c8e6913a72fde94724a7a07f878ad742744d6592e3dd5f6d2ae,
0x24863aac9957ebb23c320adcbb0bf95728f84635d58bc67212edbc92a8bf473c87fdf54b4e23389042dd513d598ab7619d99c324576ab31b4d454e08981848c127a4bc97609348534998fb7d5114955d9c408262846f96260573a3eca8b3b6c40a7e64ac7ee2f9703e2b6f6f4554799da0f39dcf648c54ddd9e48e2f5eb32a3b91140031fc3642eece279f0770cf3f231ad10220fb0f0bedba5a8a9d0e3d02a194a2c8609ef3273b030f024184d32f6f65a515aec9919d9,
0x12c749239df6c67a22220e8591c368a844532bc4a1aaafff2fad969d015ad20d43ce534107964526e86a17d16ff35dd3db2f4b01b98d21b606f6cda7e478f923f5c1dd9950f507bc196b2183cb39a458a7a6a50263a5041da9ffaf219447a0942b72645b4dcc95efa36c3e94b55668f737e9089bdbb0a2009199b061f46a24d7a762220394247f0b1ebbe1e71586617247c8e4a4efe7a48600d40e02bad4324ee6a8e8ab9b5e5c224abc061298d3fe103e25328ac6eef3,
0x23ec3a6c638a3a40dc2dc578647db72d2f95ebfd1d2a2389701378a177dcc0b7f399719f6b8dec00cb044b4e95b1408adb2af5b759d2d4c9f15c2df4b83ef7a9b83b0024fbdbd27d0013dc0797929c11206e8e70c9a5b6cfb488e971c4932c1c0bc112e693fad1b4b38d988729e9261a3a3dfb90e6810acb0e0e3eaa7993a96dd3501878b1077003f6b6e59fa00a8f046bbb5216cb275e6bbbf0c9827d520316773de7d8e92ffcd663138716f7d3eb0ae4afa99fae43bb,
0x399d23fa0781b7deb7ee4b6baedcb3634c5ac5645c3f34864a76eb85c39c4abba8007ab8040f6bd3fc09289bc5b8f6fb57c57e4d360ceb05ce76d690c6fab13ae267d118afe64655f29aad1306ba00f9f8e28d01115fa7d89da240959c844986e10a88a340de0bc35de8df621aca7cc5c9787d601269c05d0d62bf4344ecaf1edbc45da795614f41b3894b0f3499b6bf8bf97f5c2b691522a8a990bfe7285b6c6bf38cfd0b32c7de284b693a744ba642b8bde4c66b7efa9,
0x1ee9ba46c3355e25049fa3e94645ce4eee5edda783b0a90cbd4d415dc3a156baa2de1cb72a4566bec0a1de6664e96aa4b5d22ff8c265cc113cd15a15af1fbdde2b9ae2508ab8578e1c9859245896983b6fb654637c922d559fe91e442b5cec88c58d589c33b0b0d60aa84f1a167cf2c3f330462e1a72d75c6628ad211fe8a3816132284536cd460b29ffe0976f4338dc61fcaf7f1e8451c819d78d984bd083a9eb80daaf171f61378106d6929a455a60cf27503194bcf07,
0x31f29b997de3c51c5ffd531992d069c6cb104c30cd59da0c835fd5fa5bb0bb776b05998bc635e1fa0ec406042f49903065cb8580b7c9e08d44a524af9c3a491febfa84cc3a63daede1a0a57e9d167b232a8251cf6d748eab39783c6d5f117c8442322bcdbc8c89c4c456af91033367af59b36b06060f2a18d74cb67d9cbf726f6aac10fd04b688af9b417f0eb07d37e59b6d7dda8294feebf1ad6b15aaff07d68886d3863f5da7a6f268c895a1e3cf1d07b31bad327aeed,
0x4ed48a26fc02a655b6252d9738a8e17f7f2867fb3164d0fc16aea415063bcf950495ccf8f71e311cf4f3553849fa8e91dcb46da56d7994793d0560e0e13ae58d61603991687ce2a36f3fbc42cea05c17abb0c16c936e512d4ced19d74f327fffc8139ef464939ffb4abd18e9135d2106a114aa7dac300e15be35258e536afac2441321f1b2fa7a7838f39b8c307542ff0c405743dc1075f5c0a98018830d5061ed6544d74111136566237948ace09573be8822d1068b862,
0x1d2d47b637b43ec9018d34134e29a6e8d9778089b73a5a8001e3dacd51ad4913a1542f412d5526da0df55019997f2326553591c3dde0eb14bf4f430e2f5df78d66f193f47c082b1a63051e8f6d1bcdfb5a5ce0167cad09ae1270a1788483e58cfe527501fb9a78fb5a07597eb74350e3c2d6823968bccac11a0e53cc279f9d9634c0d42cfde235de7c4d0910d8e2702ba2c4cc5e821f62201c80f0ade7b57fc53a99d5d8cd470a45a7883309777e5f8b3d01532b41346ac,
0x34bf24dd72aeae162ec2db89cd9fe31bc1e68d446909acd902374cc802fe37134eea44757369ef56043aaabd773454d11e99abd626b64997cd6659ea3b9937babb7d92d8c8b5be19b46f7ed0c2744d398485d6db2418faa675e7ce2542bee83e0eb37bc838a81c286e1b5e59bb5a8237d76ca871618db6d1b0f1c508e7503d2f78d1d8d1f399970e81791f634ba85e85b00ff65358ca2d2604aa2af886125d9f6d82bfe2298b593652194e33e5915c1063f78e98b15dac9,
0x1608ed63c34bc544e476daac246eee7a1b9d8662cf53543189314e9b854044e57fcef592d13bf681d376e53880fbcab354cc895293065e21a837986ea863e9caaef4132383ecc2ea5df92da7cb854b3add4be9f83894160f590f25419112a8ab466c0ae6cc6561a8142d80777ae7bd8032d838dcd7c885d066c8fd8100c0d6419eac24d385601934ee22bded82c5451786a702ba6eba85cea7712f0ffe6c98df8b04502910e9d40024d2148b7acc5f34dc1121f394a68f5,
0x3116192c3fc9fc9664eb6aed818fdcdbba82ace057a94202ed6fe2c0c74eb610de450ec7cd590e9570dd2e03da1ac1835e586f6939111ba4f09e049a04ff85085301407a3861d8df7f66e3335c38b76e0206a4c255b8973d507c146f52d0d85d6e9d83c94bdaef4d4e013d1e97530ab6bfb708e9505f81477cade40f49ee449a7181d43c51e717bc50f77d2778b6feb5ed1a35a7597597d7b0352cd8b0a4e68a38312b22aa86cee7fb993434e95a4f5fd29eeeca9a0eb7b,
0x522d652725e07f7652f0c7ec5428deebea8c8e8e18ffd0e6401609a412efc54fd37a926607c36c1c5883db621a9c15fba6495f9ffed20cb4f25d13b22c337426658295e3ceca12c2f63765417eb2d67bf83626078d638ad931fe73b13730d30a813a3651d0e3c35b3c901afc0b1b4098a8f7f3d4ba7de084d39a02ea6359ed4c57ce1ff58cca8929046fa02145636e07b5b3b8228ea0083b9af93b7f0450f3dc49d5f173426c034f22910bb7ada8b021de835d7f3eb5ae3,
0x3232ebcc75cde056141fd254f7ea6ea54a5d766e746c564155f41e183f85b31bb6531258cd7e4eee3b9b318249a0d048155e74632ed1b3028bc12e17c101ae1e87fd0c1ce2c3b8cf21b74e0718c49d815a0535f8898f8339a25ad917067bc0fcf9801a66f548e581323d1e653c2382f3318962a2e46962b57a68809998f9d49c2dc002ac5f6bd6a95b145eb1d751eab2a943c5ebee970d338a331af5a58a31516875b5a3e2a1805237f1ee8acbd225bff7fd41ecdd928d0,
0x552d23646c9e4269f3989f88a084f0f22a9237feb49f9ff6a88fd8c6bb372d1b5a33666031f121521b082bd4e82331d41b700f7458e64b4b7b829d4b8ff12e871c9cefaa4b3888e2abb2749a481dc188ae0af004f79a70905d90faaa8e89caf4a906c350df9bcbbd254bc2aefbb197c89d036b3feaaf2491d42d19c167374bb4f3634c0bdfee3ff4daf15afbc656dc2783d36d6cc7e48980a1d49cdf673a14a1dd4d89932da9d866c57e5ddcc85b474487cf7aab630bf37,
0x33541ff0701eaf11a8113fbad9462eb12c77eb6a8aac00c0a7b113939ad8035d66d04829f21438b62fd779e7a12c4120dbc978024a9af1896bce887b824e49be56e58f9d31a68e5e139a7f3af8c2504f1c30e4c4f0c83fb6fb6bfcd35e17bf6b0d2b6bc953842605c28bbd41e79f18e862ffcb2705be99ce6ed587611efb9235f4000efdd6b004006c7ba9af321f00152ede20219f93bc45e03ee0f9799b5621ee2d8f74fbf0d57f49c4d56764f9602737e638a9007bbc9,
0xdd2b283fb2f903c04d7a047948bf8bd5c71a5e1966fcd4e269212085a4e912572be1e8476b3024ff2b97f0fc8955defbda32ba337466088aa2243c5f048778ca50796d346d00a7fa0522f359c2efcdba1ec894c00832187872fbe39c8b0019f41f3b3e0fd688303284c8264394e4a0c05ed904982b2f5e4f6f5f67eb20440d8bae42810f5fe5181fcad02f642e892db213fe1bdafb27c4c8520e874ec581f45fb5772df1664d421f8a4e1ae54f8004375418d26b555f8c,
0x3d804915a7d0915e04ecb5f7c7eb664fb93fdc675055c38a24cccc45e01a5f9959278a97f3411f2823b29183192fe947e3170d9ac85283e05ca94e6506aabc810b4418298485d7d941ef012b80f25a5790c031201157cf233962364cbc94b18efd4bd389b8bfac813944fbcd63e53018047742b77ae7fa3bfad32c1eae10a42443fa4c541bb7a06d69ef771b86dbec7eab1bcce9172d1f436a15474f6311c5bf3499530e5e345d9e7e67cf2d26276785ab63aee596c1022,
0x1df4f517420802684447b0f7b440711a8e4386f587d28aa56022725fb10b1120ca60ec43604e4cc1e80d043acae4832818ac7076c99c6456f16ff834c030b6c05e61123c90c909591d6b61f15f56ca4089e88aa4e5fbb5162dfd7d9e44830ca4a9cbb75eb524d2e81c8a3ee3fbed1c3f08616746ceda72884a93db7f854ea0c70f86f02072e960e66ad19ea029457637359729cf834a5e28567afbce2213cb8c8e9556189786a46d3d6fa61be88186a8ad5c6385c6e640d,
0x2c3206f203baa783a061782de91c5ee2348f8e565ac62cf9339774ec81b7e6edad90d908f0da5df482b2b97ce7a10946aa4218c2c84662247ca7951e3fbd14cae28883c1ebee69b00e78849dd08192bd55b8e257bc44621e802a0b7cc0f58e83ee7b677bb95a8cf88babfa12e8720a4e5e26bd1b116ee0bdaa93e94fb798626d1d46797892ca8c3ac0485a46966e49fcb9927bdea10b9d31fce79107362bdf02983c4bc1b5240d47a7a02a40379e1aa40769a36d3582b15,
0x4bd6292b6216f3570e07aea22a78d6cd92aed718a52b303962ec981f801ebd23ba189f122c1a7db7679a6ae502209bde9a073835e521e4e7339e8cfaa7cbe40a19754a0df7f3d8f93e22aceab20b279fc42c8990efc76cd7f756249b3f202bce2d1f4923ce8f370c70341e937896b3b76e8525569338d8fe02938c698979206071145ad8a6c2e63dc221170be0bb37ca724f47fb1c0239cf0367a85773f056b98d50704df835a84a5d0c9531cb712831179a9cc9430a0f,
0x7bf1bcf6a8692c63290c3efdc89273ecd62fb6f05efd8cfabde219190f273b83e226e939ffa03929a80d1fe3ab19d87c4b700146bb0d5a908b6472ee3f8e7ca1e6b01c67d27827f7386365fefe134eebd3479aeb48a25ad23d928b306274ada52aeb353419b1a4bb299d6d3326d40793c6608ca5bc42d8a7d5dc90512ea84624e4aee332466709bd1e079e49077d47b7891beeaf72b8727bb47d674b879a7b21c50b08ae5223e5b1c757c6c2b52a4190b17c569eb8820f,
0x46d4593150afa4ab3daa5de3f207b33b67efcdffe488571c08fec61736558bf185484014ced66c6330c3f9693154ff9670e4d23d3a8ff941e79f7ba4e51f6c8351fecff5857dda07922899ce0c57da976d5e6a6a493751048c504cfb667df8e0cdf2da9139863b8d0ade9331c0bfbcd26ca3e724dd3d8a4a07c60a059e96769037fba70a94d2f00a04af6807c89b22d790b950863f8febb7ddffb138d25a4e11587fcbb575dc2ea82f0b60bf740ed036c7a9b6b27892d48,
0x33381d939dbd797056dc92b9ea8d8efb4e16da71685ccb621e2b4cb3a5ff66edc0ef3357f7712f88327f4e80e3300d941c21b78e1eb575e58b41fa8b05df82569b8aefba0767b014ad5b50068661e7ed3b368bed66f9af622857a0a5394a04899fc3ccdca0455e7811457542e82ef20bd3ae18d354e4d673a91534a757f49bb796e39442388e9737ec0684d1d5f3a5d8aff8183d2b31bde2f86d671c86f711992844694565857d08f6f80d5b9c9d815664a43148396f5cd,
0x4a3f9a56de5c79d3c76af15451dabaa5689e59b7a6801d9e51f8181e5948417773705ce4ee64f630bf48a0af7278767d3d77391c4f678b486a99c6322481f68806fa3b6c6e0aaa9ae4e71f8c1b38830f586b32b26d8d98cbbaa2d1e4e2d2886e017a89e8bfaa4cec3f1a9f2498da6f945213a471574493f181d3535bbad8f0f5f6094aa157942d6d59a645acb98461e5fc47571493864e6ccf6553812b96b9ac99820c434573b4f63550d6fedb45127b75af16c423f20d,
0x1cc9101d1a22b0a54379ea72f179c2a9a0bc23d073b951dcd7d39951c31701da05bf8e0b1fa9dbd02621bfceea5aa1a77d0ab3b7370bba2dfdbbba10a589285c55704aec0dae501fd97297e7e46a6288821b24cc116cb65841268b504ec23b17564687aa20c39cefc83ea643deae6c78642049f5a3458a20b6c3a45129cce33a0be837657143ada5bd4c6a1c6cc2b5cd1f0ac3344578eeb39867089e5539390456a4a0b4c4ab6750c926286f82bef93c5b88eae40357216,
0xa15e4eae687f8870e0c88c95705fc9ec866223d31b964bc903707a569c95f43e96f121d9e2485393f95c0c1f85000f2769916eae59c5d4f925c4a2e875041bc0512b95028b7ea135be83993a1a5b6e0e222862998b342d281bbc39e8b74001687d6c18b4f2f3737638eb7eb5e5b11f70fe31bc7b49671ea94976e013ca739bbd28911b43f62bb39a63a4a12c833d9dd350ac8ab4ccfb76620a11abee27ceaf49724863e20694e9d6cb1a49ff5c220c32a212a476b6b0d0,
0x1c6175d2f6ead101b191df34e6f662f786ad36af5bda73d38162d15bedb23ac3e5c5ad0683a8d0181831c8d24ccb7230d16c3ea1c72310d4af06580a49636b5d74df013fa79cf83393b89f430b26ca085bb6e815d2b5d048dc480515ded3797ebcb69f721a62127ba733a67a836b80952cd3cc22a4178a30db328dc80b1d4e27f5266dc5af434850ae271d1070e0334e729da4edf12e8a8e0c10d297768713221b89a6063494d9f43e1aa5c49f43136a3701079c7ffe731,
0x4bab21c16d72c4d246f4a082c89ef6c548213e280ea020c56579719ce699d4d9d3b52518f7fb40c698ee7235890762092a88a310166e1fbac48f1859bdb1cef9fe2ea49010ad49e7c2eb51c94e69b4ba302b8e9c299514d0524a884951b7ebe3f3ea963705c622f78a6398072158da4c08cd61c5fc19ac634a45e146826b8c1d1af9916e3a87d8e4acf7ad367e78b42f36b518631040e430c8646d54240a2d18142c8dc0571d10dd6696af42906c7e2dd16f564876209d7,
0xb8dc5dda1fd05e4f60f25c2c2713818ffe6470bc019a57431096c9d1877e8f3678e53ec740430687ec39b2b4d5fadd338afa41694c7bea95f10b809758b53eec23797f5da966771b409d3694eb8daef015091dca28f3c09b096f37e1c5ec14dcea6bd1c2a32db8b597dcb6d884c5dbe371116ac95b20bc5f20dfdcc8ae84e3d33988790c391935dff7db646513492023a5281d2d28012993c52c4bd075734090075f7943042a6750fd8698f831d99c71c27b3fc7b9e48a,
0x21f1bd1564614e7f4ec104295037ada6e3fdd37177b5fefff13525cd31f2b2a9db1b84cee36fac57c1e5ff72390dc87967a4edfc5d3ee29cd03d31716727a1afe07df9851d02ba4e1138f08dbf2e2f581bcd70632afbf61b42eac9472ca02b7f2c09864e98e0d98d9dc9244902a7bd0e677b97cde020b79323183c223ba290573c9905d7028be98b98f9cf35128c24ac0048a411316c6e0bad03f23e6f406227db7a07c7becbdd67a41d8c4809ed872da03b79bafc5e038,
0x43c2ef5f46cc2ed2114490250b1e1e1576c70183a00d8d815a3bf0cab2ec4cff4c0361e3aa3fc32963fec25497292c75b2d9aba7f8f467ac5e06db22c63940da190a2c00160f6581eee1f06420196b088f15f55f9bb0bc0b92511078a6f2dcabe91d62d25f62240838c80c0b493a098254af44e586be8a94ff91b8743c2c89af5b66e2a3d221aa04464bcf910fcfba0486b4bdd4b6f96389be25783820c84306b34016a3b07f28874a4c7716aa53d2e62696a669ed7877a,
0x48751686b1cbdfec9e63cef9e0a44373e68e489f83b8d8c8d2bb1479924170c67d4ef101d64c00e34d00c2261615f81f56e13affcf5a8d700fd9207cf7c99424559e646970100f8967abc7e3d1fa4d467fe7d01fbd745a5d86d06d4ea9ba3ba1d3e06df6e551c2941cb9a8ce89b7f1a113e4ed3e094957dd1b6366e8aa62c445a563761791348a676adbbb580f11af1a271b450463e9bc23750056cf5adf4097cf97c92debd8a7687a22611da8c56d5b8b28313e25e6503,
0x1c35654d55c2202596f7c56f99457cdac67e52d4f33cee18be549d3388f62f05f2ad4119872b97610311a557b9732c7e19766e0d146fd92055dc0a9ac3347d8fdfbabd17d4bfbd4c23842a061df31856fb1a1bebc57cb259c891a35fb4199605d035b9e3f7178b56fb8d13b9986a227151b3668b9c8fd138e6e193500efa469e3d30febee69823dc91ff75cf11a9c6993af80124bc08cd744c8c84eb8f19077affaffda1c72e822ebb5cf29d7df545cc71113b8d9e0ab48,
0x2d4e2ce44a1d0c79ac28626d11cd6f277f263c221fb91323f6bc6d27ae763489eb30432765839e49d726f978628d4224f8faea4a30eb6c3bbc60a10441c9a4657a48fc68a52b6f4531b67eec63cabcee15098b61317d6826d9b0b8eec58da629724ad49cfb86a1e777886932f5f07290e7bd77ae75e4e2718db0737cfbef2d04d001618bf4c7c521401da0a10208d87fe897f6f0de3af0918efc618625f12bf8a92321e16a1c9670ae9db09178caefabd4051ae350456f2,
0x2c017f91974d16190ea17d9b25e42ddbee42f16e6f477933b7db67bc6f17188949eefbd1c5ac2a25310149e6c91f0d1c00657be027047e12034b48630d42006712e99451cde9eb820c91f67f727199935e716be3eac860dce98023d7cfc5f1e2d923756b42421288157d10e093e2e91d91d23c58c5a836d15932371a35976b58c2781bdea816f5863d1ab172bcd274d97b0cf778bfe376ddd7a551e7c5d6b55e0cece3c2bd3484be7532d8d5327f23b3999712dd24de3a4,
0x5792400be69e109cfb6bf2ed894347ef1260a47d0d063dc4b78f560a88b98f7ab3d50295dcd232d254bffc5116ea40910c05f0488349511cdde2f8a335483ebdf242d32fafb71f2198f8d1b5dff08b9f32688f109429ead621cbe966e5cb57a6c9aa053f5893887d5c3a07dd560e4f4817668529da0bac9066a063d3e93abf4a4354a3b0a73933e22ee04f97088476ea64f591ddf73c662a129a096c5d53eb2d49294e73b57fc38d09e22b20a16f4e127fc69223fd55454,
0x20433e23d7826b7dd008f8c3236e6d50d0f0398a6535f2d3476a14271caceefad7f04d139c5c21abfdd835e759efacf2d83dbe7ae5f58294abc012ec603a0002ccc9e3777a15bf498c13f4b8d8797faa98cc23e8061190f78e2d7a79bb9171f92fa5f4c037822e923081739492c16e3ce438e4c497e47cef89ba2547dcc7fa057e6f92f6ced072c1425d24e121c95394d38ef5a9a89aab8499b7e73f4c65d0cafbbfaf5239f9b45078cd86f68c67a44f3ef9e2ca3888a9e,
0x2f0568e6f4f972757a34a953434e1a4f9d2c2f8e5794d2f8568352533afc9889b5d1508255e6616481f311738592937327f7b863d5f28ab539779e567b143070803bfbedacad0e8c5d96e245e6bd11367b18edf0803d8723c703a1ec275650329db5caa856a7260d45ae15685caa52031430542c53c72568d50d47a60d25642a5ea6d167bb1810ce9a994a4ebb47a03c0f6c116aabaaafaa22a61aed5859130702928ee328829648cba61b0b3d99d16e2a382589cc99a90,
0x12f3a9424f9569d55f7014b4760bae8f6b1106da2de96a9caa239a865015d020f03363733cda8d520ac1f00927af7ea4cfb456ab4271a87e2411d0ca6c743b01aee3be72c381b2c8dece5e2c5c6a27e6a7cf13daa3516fe0b8899392a7c356a0e5e4947b10546d10453695a3001093b793d10f2b0fdd40d630bba165d3184569372a2b923b82571578c799f80f111fe51cbc295745e2f16baf0030795e1d8a0a8e4c48da9798c325026e0da396504c673dca62a09977a16,
0x2bb538589def416651a2c6aa4465cfc6d01603d8fa0177555a513082e612afefce3191d273c9f19604805a2f0e8640d814b7290429003f51213bfe1ea89a4c40f8fb1da468566cad2313ad176b56c98bf2a2fea9e9f33c15a8e5d81a8dd69e75259d90e87e836b84426bad6b8641da07e7d4fc4a29a68a451ce362cff5fcb46bd471d7df25dd8e9839bd5e93daae9c5c9e1d8e8e575f3f1c231d3e17c982344a9481160865585848d4612f891a95795bc8cc24a686e391,
0x329b2f6edefadc36ec2d0176a1a392b38b3b482e1292935c539e43cb78019bd2a83a1b34b7321d88fe5637d1332c907a59709fc5a9d757d74f05b11c31d889884a0f5d737c0b10552280dd7efc8d742faa7c0466e8296446e33cafb328ff3aeceba3412f45da5554db925261463135251ae8463bc3eecdfd5643d2d07c90e252cf51e88f27ca147f228ffed6f1e100dbd4f29f13f214a6bdace1c1b399a16f3b9c591b7d47556764368a76bc3328d33bab03bae1f99f3ff,
0x35e0f5a18d9eb60914b7ccf81e609366e6b575ed0ba991e315097797b84f3357be41a0c7a699cad035da37000b1612b379f7893475b102b78bdbffede0b4e05f37b10697f161ea5158b5b7b575f720efacc62d6f185825b8dc8cd80a68bd26c3039a0529199f8e18c666e3da80e4381edab5c6aa97b6ca320ca80ff21394498e2d74f5633a0c0aba760cbcbdf30bb4bf9b5d2ebb83e27220c5527f72332330534a3cce8e38984ea5c350418c09bb7caccd6689e3104a59f,
0x3907304cffebe4563ff6cf02f347be4408459ec37f39d6abb26cde2edfddf9649365afb8a30a85f56fe4ae87bfc67513b4828c13801eb81a1136145a9a6fa1bba51c34179d21e76efb5850004c73c269da1158e3693539b0a5f84ada5ca48a970252b7c1b04f5445d9afbd7a3cce5b0742f3543a6df0400a226259a9ed081e547165e5dc9fe20d567e745c914a3d8a350abe53ac6df84f5fa4964ab475393d6a50898aa0ee2244da1f458ff586a4ae001f6342cffe7a068,
0x57770e2f58b03e22696aef469809aa450ddc2ed7f8e436de115afc5b4d5aae8e33b60c618956a7fb8b81f1a49e50ea55c00fce112907e3a60e2160f4690e331c7bc84095bd329d6943c470d21212e677485e25d7b10f6820aabd45d0b46366025b1d0e9f03bfd82cb1935a49e0dcc1d17f1ad5fd1438575f074f7d707e915efcecf0586dc96e3484e38eac156c4347e572111cc383e2d164b124c44480caaea4ce361ea4b95fd62956b139baf383e6b7645760a2eec70f2,
0x4f8dd6e26ca1f8bf53027ba8752241f8c6c99dfb8b53af8ff2ea97f32aef20cc7067c4c83f514e898f898b59b17f140b462808660bc925e910a623f37e076ca9b8811ccb4938dec94c989c351461d91d9a32529096be1dda52b7c7d6479ba135697159d57b96ead1457e717104ea5b2d60753dc58744d9b4ad2ab14435a655bf3912f0b3100313e162cebe25f8769d0dfb0a9bd19e861fd8db5a7cbffdc1d4de13a626d34a73fcbdbe4f58ec4becd8ead9de2e93c511cc5,
0x2e49e07086bfa1a9a0e319c84630e0f66a2da8bb6a031f5453d6bc7e7ed0bcd0dc01e0ec05f7703ce61a013f6c67588450a848e2e953eccdca75d378aa944e2b0a1a1ba6ee7c53373fb1a5b1400043222c8d82d304854fbf3e0d607d6972fbdbabd6f5ea2684ab1d8175a4481718dcf7f1b88c58d0e2f48c5c934e9365dc71a95111a0920b99faa339af7317365c6d888d20e7addaeba510c43fab8e1a1dc3c9998946fa6c0ddc5452188e381378e260bf52a662e9e02d9,
0x9f729c064603bc019736c351f041d1f9a5abbf74e8f03d722e1571f466663af40691f3fa80812a4f17afdd7d0d9b27cbfd0085f3134a2cf4f73883f8621f8376ba2ea439501890e1024815842fbbb6f0465f14948dbdca1f6bd666e70c97322f6d3cfdaee2e3fd6c432ad365c3a1913de61467828402c36b283f2bc5aeb82830b70d5e429ab1bc7f894d2c1ee7c5d4b8b17169f2e54624066c7404d5c7d7e872744685390da99ec4d6fc104e7450b1fc75ec71f367f80d,
0x5346fade8495de32aa53c280da14b132788ea8d846ea9fdc99ff706a259f4231cd4502b8a1b25431057102a7718f90ec6ec8eb7d9306afe3264b128cb0451cac28b34c73d532b98495107ca298a9d22434497f953a3e496fc56fdbd5cca058ecc8e8414bd80d9bc36dc0f5404d99526ee72e1977e58e24e6cf392a147fa1384a39c7cba47d0f18908ac0442f221047709fbbc00b54b57ad16acc5fc743692b382686b6457e34fb63b46253edcbc28d8b4b42582ddeb06bf,
0x30d4888838a400e5c9b362063142ab6d5381c3e924aab96c5dac5f046d1facc0793684de6da20db7d580618e03e883d8c96e144602c83e151e7418fad2b729b297c99f2634c8af67fdba084bbcd1af53e47e242d4b5725cd15e27dee29f0753cfd55cf68c5dd09a1b00be6f26b74deaa7398ee7fc7506e55a2ff012c4b62dd2246afd32c0d0c2840c88041ed7ff74329495ba283a48ce8f39770c8c0e461357d4ea2275594b58cc8b19b2bc7657edf39cd8e2b216dce550,
0x2188402d92137ccc9f1ddfd32d9d6fe145d68a4b81681de7a195bfc753a8083978bfba283364d8aaeda60d186634d3e30ac3e86b9b10c9668a5d0693ef25ba7eb30db5e44f827364c2c0c4c371f64f33d9b81994e08497de5aab4e0a43ad56acbaa64068a60c1e525f70af99dc2df49d070e3118e8e9f73e16ed174716ab9ae7b52d6ec29aaf90e6d7606003f619457940333fe6a40fbd42a579b420bc21d2709f7bba3401d08e9cf2542fca8d6653e36b45c212bfb852a,
0x52c426df17e1ca81c8a1587e3e1cf9c809dcfb5facd819937b871f0eb18c16308e4cc77820f48fa0d9282ec224bb3afd5ca6ceabe6b265fa5be12e34863216367bdcc6c3c3cfc80d0a87b3f9217e7465242bffed3dbc9c369341698b9d5920faaf3e706ba71053ef77cd7e45112e4e5bbe3fd94158377909e5baa13f18afec208d51d929d95d89edf0c19ada08314694670ce529fe36f45cdc60fa5737c4aa611bae354ba89c3ac1684249a40f46938f52f138df37394dc,
0x21a04171c511029515b15808fe96c90ba3bf90f4e16bdb83c4985d4dd27d2360f6f3cd4e9f0abe3215fd3b4a7fae6b0ef5979a5c4753d4ca88523a58a36351f4829bac35add0c874a9e466d49c1701daf0cd2e6f8f133578a6e1357d48631c3d59423e00539679ac3bcecf8336c1c73719c86f5704f8c3c64c3e61cf150da282e808da72487fbbbd58e886c3ecf497e204cbae3b2178e288abdc2ecbee84dac8ff807f9da5740cea8e1387a1b3411516d2410c7c49d3d2b,
0x5b39ef19c3800aa7b5ed2865b5bf18fc03417aa2a36da0afc27b882a02c003f469dcd17c212d236a45aaf4e5ec704ee403d187043b6c978cb49dc7495f2be6cfcf3f27b4816362de303714d9a1f9193f7336932428be96e4d2f9399baa171118a64626aa985a0ad576f7b13115f4b7152ad2f173eabd3b6672fc6c905925108ddc83e45f7bf8e6f29f315646a368664a202ee59d7ed2d4407801115cad3b625c311170b8eca1fb2cdfe9861f0cac69c3d97fc8e29e12d5d,
0x52bd8ca2ff16ab0f3388693a06c7efa37fc7f2f957124bb2b4c31c1fa658d036f14f6d86b91b46df2072eee51fdd55c7b3caa98ef815367729e867446fcb73b5fa7207cc7cdf2429b6f1ba006a9289266284fc80a3ff7d8744bb9438fa51611dda8c526eea234ee375b2d8c0c2a003583b634c4ceb2db1f7e7511ad22a574d918a3a29d547946eb81f5818abc315f7416bb387d75cbb62cae43ed76ec743844d83a2a39fc61033d3a306d784be65f626e58a47f54c8f937,
0x501230555f0087e28fcd14d57bd46223aab5152a3c6627a47f2f1dc430968ae076fb6bd3eed1824e205a447969b437678661227a9e2e460a87bf53900aaf215c0a3e6264999e6468889ef1dd08340c4241c1c2e78e39bc6f193db1194b9a6cd04c7c764cbdab9e3cfd8d137346ddbb87952afe4e4df0906ecf3ed814fb2142e315bb628bd5d54c0246f1cee03f84a951c18d46c1625885b8826b55a04db94dadd104b9a0e65c950eaaf70eba3b1cae758ed22b226a4956d,
0x336590f5ee3ef359224ace8c3eea868d883297b058a32613b1bc7b06ff58e12af04da3dc6527dec00a047e2a2281063def91e4bbe5b4a0484d9eb1789db8b231fff5df8ada6a4110ce2f9b4d3884c4b0c65a92a9185cb403463ff80456d1c7e7b1695d7f0d6dbd7b4b544baaeffe700e58ab7e5bf906ce55d8ca650009e65eee9901b6ed8b3378be6dff1c69ab24de71578574c11f218598da209062e89e635640458d9ad59921b995bc368e833c870eabd6d6c43770e95
]
private def ws26_1 : List ℕ := [
0x5c142c4dd353bbc24f7e0558193bbf03a1cf496fa401f53d0dc98212d4ecb73b0afdbfc5f73116099b4428ed198eccbb6d896107ef1fdf80d9e268456ba73d785339d6bac5b5d06fcb44d79e7b02050ca322ca301bd35d072a4473d295e0c5df3b6838d45bfc501c6f57fb50da07752900648b5f662369a65f618ba974337b28afa97184f05a3ae1181b6cbff665432f9c4a5ffcb213d6f20e4f3d6b4fc437c06d92b260756f01e28b336fab21ef537ac0cd7d977373cde,
0x23455f494a65c2c5789a00aa6ea4753c042bab597133c2f724d069136b61568aec1e5f3d6c573c41093a38397049732b8674c76376dce50077eccc3448f5ffd75e0a6df0ff1c4901977f2dc29eb5dfb410add763b0d3d009264533a29ca5cd949dd3d0bcaef8fe6dd7e37ab26a4fb37c5febea77cd26ba560cbdd3778d0cfc640dc3f3fea76e062f682faae0eb9fbcfff019374c9a517e7aaadab501abc9fd3fd4449b6b6e33060a1295e9db2d51acac844ac2e4c4bfc04,
0x2a4e2edcc16f62103ead264bc24d0a5b3c1fb72ead9c99ece82359112ad974d766341e05b33dd82f03e2d04d8f65eaebab9e9940b665a70f06bed26123c20d0024245120542c149f4bc5e742f495fc81a1f0c106cd70bb08735c704c4051f5113123bc69ed13803d2a7ea2ba71a96fe6085fb895fb0a22c3a777eea2b761f86d2a603b4d2c051d2f0d16a95841b4b71fcb140bba4951dede15ae90e6f586250483946bb1f6a03c0af000158698120ca1636b9220b9630cc,
0x2669d879037f8b7f0e7463ad822f5e46017d6195fc62865ac3851a7e827063bbac177a418ba9a7e260577f9bbbac21aa4fdaadc0cab761ef9b7e9373e7eb6c3db562f33add3175e4487c0059b7c4a6184961b986005fd8c3856389963499744eda0e137fd38b9bfedb031b514e2849704b9f3c90949370562e909d27a9e6c06746ec9cd2885d2a3c4f1429260cc3ac1860e94f8fe2eb49a6eda98ad4f6df9c2ba54a73f2d00ce427707e30d70c8dd20eff772442478c231,
0x1588a66e1d775a1e3e1f8db957ff0fe17146e15588ed1eefe0118f272d2afdbae4dce0b249a29892e08c85e6c80994f576474df2a9ab4aa16fe933fe78a3f12c547081620a9a5103fd54ba9dc9af983e15d5942873c025c462e0c43aa3729bdb4ecb79ef9520cc834652cfaed88d0f0190bb42aeb1cbb86bcef01599f08766241c1be1acb51ab03c84914f893a60da9eebe773031a3a0ff0711e719d146e7e3b6cee6ec0d80030567c6d4117914123fcb3579ffee5fa457,
0x3c9c97e465b048524c92ebd67c239c36c0bd4da6ad46297da7989b1c04ad0908fcb243625970dbf83db70034f99bcc2764bfdd30f4e6c041908f6583dff9759b59c710cca9ceec5fa7fed87913632c95b8090d2bfb538d6f2859fde6716f44fe94b086d2de2db91e016777e2db62e552114ed8785b97b5d73452559847fb2e67557f4bfab37078acd95998d19d5112a5008a68af8cd10d1333340a1d35ba87ce212f64f31ec5a8f5eea2dbad3b13c7f05473e33dfb70a88,
0x5790dd50badc5e23892ed1a8573873c1dbd57574f95787c18f1318059683df5a6dea2e2731b0489835f156e48474272f5ae1ba8d6542f759d583c2488473a22cbde43e03bc0cce0583b2ff24b3155f24e4389770ba73ea98a32f8805172000d9ea9bc3e4edd220990cb4b94fbdc5aac785adf640ac05646c44ae6b820218e23c9964f53b60da8abe1b31f990b9ee2fbd4a80bad57886e0278c0fe9b416595615df1b38a9f5c0808d600672fb15910f5ad002b3603942857,
0x559fbdfa470917287ba0f4e8b3c8f883960f84da8519318eac2eb5b5e4899698a62b0f9cb32f38a8776c361539214c9313cb417c6fd4d6ac447701874de67341cae761d86eb9094357d0c024cf3523303b0449bc5ac96520f201fb94ea66ea70e3f2a7b1c7e3aaec47c8f31239421d46a2fae50067ca0988d873f6ff0c45dc2bed064825932323303394cad2cf253f3a406a3f6421012267d6ccd93832cb3a10066733f0a4fec5d23d05807699892ea12c3b896b3072ea3,
0x49a6329383bd83d7fe2ce9cf63d897ed64de51c1041e1a8ea8f22fef656641f53b150d45fe6e1d67d80a44c91f3db8a2efc1911ccaf265b8d32fecc1f601fb43a9e7f0be3bc12c29147986b2ec5fef374a5017f7d263c15f23d3a85ee74174dd05165e12e109c16a8f9b52ccfa38fe72b5a5837a8ec8915a6c339c6627b2bd2d5842451774d409a58d8d83d7749e51d7489a0eb23631cbd8eb633391f436bd024670f71e9c8838f607f9e64a67c76bdfe0ab54217f774e6,
0x56adc15d20391073b0b5667573ada7842c94448180680bc689f4dde8859dfc4b958de8682d0dbd274d9baa8876e6cb73f2757ba60fcb81a3378beecb05a812e048eae3fdb3889419e87732bd316560db6d8bf5f2348690d62806d6458d0b742821b154e4bc5b136b7b52ccd8c554466742345fed5a1208d4f7c8da2e28e79516ba869e1c5d9c98fb97b1096019a23e9933bf88289f4fc5cf3afb07d914029b2ae6c594c2aa8e627a20034aff7776764c1bf31c5ed6ccd1a,
0x23d6029d258bd2adea2432b861ec3a547777ce72fa8f4a26eff83b0a81dec48d8edf499e4693973a86ee45085a29e5359e6d36fc300ba857e57c8796a1f26d95b68479870668784bf518319506252196829ab71c89082fc79d3b29c92b104ec755c39c8de0c59e8c5e22abbba6a15658bea36ee3e667fd90b4166ebbebafc5b8822b76bbe46352789e358ee56bdfb4265420952128387d0f23ca36a50567b5b0a17e2f1ff2524d9e296bc5dc8a30bdd894f94d2c8bde9c9,
0x435760b0e8927cc2f83f6b9fccb50e8596b2f78f88f779233e47666998fdeb2625e969834e09b5ebe7d29151e002653e32a43be335bbdbf6889fed3a30e0c078dce9a9fe5e3fccc344e771949ce88632c4c227b2d3f693154ba826aba7103880e4fa2dab88867b02ec718a2e0fea06c14ed46a5a15be359a33799be382e248027ef539e28e90319804f55376a8ec058c3a06055d9197d150a5b1876cbd3f6006c7b76df4df9456e2f32fdfa4dba6bb98a5027b830d575d8,
0x3f3784ed879f8a02879545d6d57e1a23c879a158a0f1b3baf2d5b15795f52e14e5df40f41b3fa126e249035df0db3a6bafb6222eb9107dccef05ea8cd46c641d7d9d31e56d5cf8ae641e30f78628b18e86e110b7fba51d698ce72a90b7f9749d74c36bd5d27b8d99a4be148f8de630ab2b25af7dd3811be6cbdf374754a43cce6ac0d010becb3b15c805e326290a1bfb09ecf3936e00cb47796f6e4e13886259c2bd5be50cbfc8e67c84deebcf1fdc4acb34d3b7a2f06b2,
0xc9ea6566e47e5c95333cc3eb3e2591e2df17b501f8aff16818000cacae9ac0d09d3ad487576cafa51e475d56b9840be4c0f783f65fbf895720a3d6662de0514ce8756e349cb4e015f7e96266a251d9115fc379e7682ca36717f13cea35ad6d739687175b790c292e3ca39d7521fb09a60c8ea5c9a71803db1b93eb585c0d6e7433b21bb271e4c5c603fb34b4f3f4eb1a12b3be871fd39b1b55b7710e38e2105fc5ce145e8276dee406d2d76b184c311b06c7ea14eceac6,
0x46007f22847a26f0a640eb68037d7f6b45e3c3ed026b696e85b3818a503bfd40aeec68002a4ebc940a1fa04a10f1e713732d08e751827c3547c23fbc385bb294740430a1ca3de77f2ce716799830958e3b7e414ec88acd1690e711d2095d77ed6a96331f584741eca0eda2737a1de8f084b1d9e85321ff0e125928e8f2344a3a0d479499278fe0426bf953a398ec99457e283f635f63e67f08953bf1b4eaf2d61ae9e50f21d5ba206e688e3209b8b688c5f5a82dae4bda,
0x36f53e286fc74f6e9981b8b053b7544fa422cf5a1d183fe1826c9c91de029712257b0173a28549b2a2e6e5f5f9fe465acda379c3998c37d905d875665dbbc4ee0966c75917fddbe7e9afd45e6f635bec88b76c96df6257b201ec8c724314f582c27ce182cd1c4fc863d55d22686cc780cc4ecb918778e7e13d723fe308b6d7943d44555e5ed3224db31dc7d63d69b98ab0c90975736899b84916b82bccc06c8851188ff5b02323742e58b110616cb6a73a59165f368bf19,
0x272b25a2da44aa4651c7b184d0fc74370b621594ddb90750a9e6d8b720f807efacce0756f5036eb5ea27e70c66d5949cdf21bb23b241f93230feb41779f1c1b49234f86cc21dc2d0f1bf049c67a1e7a849dc65bac8e329c890521b2decb070880dfd408960a7f25d93d04a1117b1cff2d3d95dbd81961418fca1abe908af5529795db36045d69514f3b192d9dfa0e60234f87dce9dc8d709a3c81b9829c2c95cf9cd14dc6657bad8d7c045cab08f21b75177dbd739808a8,
0x73248aaece045b589b71a57858328d11976128cc69300b1663213b7441a338d75fc846e87d67019bd454dd7ec3d04e7c4fb37979b177b6e1fff5c1d8c232740f71f200952b5ec0975822a31ba0d50a8b1e21031fc0b7531e62fe13416b7d4228d1f286b28e571b1b0d244c68ac971523bbb62b72db670309e5446d007d80c49a7a1bfffd280be3badb85566d98806f3390866c37e463ca1c490dad63b0e149663eddb720ddce716ae5be68197630c3b5012251230ac52d,
0x4c2d3be6b14d0155dc1b3a455471ca14dba3fc2b8158db11ca502edfe8c352200dbad1791a8aaf85fba05d4aa9bdb19dd9b4c593e865cb9937028ed1fb7bcdcb88c4f1857679fed681c38b9474eb16f28a0a79851660ee8445f322a114c4eedad4c898a501cedb575893df1635c1d65e7426202791d327dc9bded1de3cb95bd48694c2c85292d09440cc3bd807ed41e2ea1426a8b507b095dc714a5a3f33f2065fb6be5a245215f64602e297d9a0a399e47e3f00b915908,
0x3a6413d866b47f6b8a13785320e2c2dc7ffaa9b33d6306dce88d3718306f819e6661b62408e186486bf7b567311e1e7518e6693b2d27c5e6541198ba3de24127a49c18c95c7be84cc6546fdb18f8909fd82b6b624d0515348febf5cf2243703413ca54dce3ef5065a62821a30322e1dc209ef58140f62445bc985694d6d6ad8cd721dfa00cd504cb833ec1b9e6324a3549044f878fc0fb6b92ae136fff62322c2ac1d4d0400b4accb98e2ae0ad97779b08c02c7957f3ac4,
0x2bf662845efeb79bbb4baf4109f18dd5b5b6e499eb79f370f06fccd9b51b8febd5af40661c57302245c3cd31a9690501b062a7af433359fe2fe1a5f7aca82e2ac2b4f1b9093cbd566926dc9fe361506a643897691c1a73539dea8e108d0302c2b50139477bdb546c62e0746ea6640b50ecdb334c62653d24604ac28230fb1fc90f97e73f87d2b16971cbccf7ef21404178f82730b2aeb57c97b12e541c667667952e26d8d83ac4e81447191aa85caaa72f4506f2c3cae33,
0x241b2a0223124e1ce7154fbb25c6512cf30033f5e091372b107ea8763c4602f190a760d3d18b6cd6cf7f1853ab7cb280ee4eb5ed5fd1f205d8d454a848b2520162213dca6b6191ddb6f67ce551ee10f03e8a6e0257682c9f9274bd6c45e905039a420a6960c310b3b0070165c586890698b9a3c1ba3944fa956e3d7f56917e48f5f1ca067653b9d5b64ace38c63fc083bb99c29f428d73e22609a5449be7d672543b0d1a411a09f675e770ecd0a193fd1fab902dd2cd73c,
0x339137b9e485352a30c37b2a97fe94fe7b56c8eee395f7ee6bdb53a0d581775b3217572c9b764a7b9e7ab55ecb79de48370b18229cf73f010ec670e71275cf1c4832fb44008a4e19222e4865a8ad78e230bc6979a441e7a905324ddb70b65026b6f5b3a55cb350fe78766f40b67684a7ec03ec830c8883ec3cb4a2bbf782b10d64a9628a014c9ccca03877ce407c38470d60375482d2126a2ae5bc8e5aab43fcba6f4be8aeb8a7f924197838f4f694c3c16ed6cd0f5d15,
0x267537fe5b9e77a277b2c7acc3d90236cfc59c46e41035e74d236beea9aaf95c434ea4a4490853db2af92fa7fcd955741c1a3f0bbdbde9fafaace9e2eee98f5285a68317290db0da8e7db1871f0439841c931e310fb2df42dd4d0d0901469cbaa276d0ca159622e872c66a005e344af01376c7bcd2731e8a282e610e52ec004f59d7fbf7a2da81f3881928e044271ff3128af37e62df800bcb0f2000fc3096fa435ecdbccfdc21bf7b83d69f18155cdc1c3add4e113e24f,
0x47c541df779e1de4d8f6543b543ff399b44fdab7b27009741e29ff6980251b6826b0d4b9a6fb4de631284f5b3655812351b74ad3e9779996c44d3b6f471a4078024c70b1b28678b3371d75904df1bb7ac350f2b8e06d3c03ad4c9e698f5b027db2c5999eaf358811a9030922898cf0b9a901f0e43f040ff98a2e8086557dc8e426a2ee339c1764c572b74629de1bf4ca6ffc7a728dc259640c36f96766a407f5cea9f5bcc004eaf29f30cd7e0d0768862624f31c254dbf,
0x351245971dec093f62ab6635fa63afe0bd1ada275bd3620dd49f9dcbe57303a9d16eda736969c75e5c98d8c3d347ddf3c33a2c87ae72378e1209b4970d8e36125fbebbfeb0d0aa89cddb58a61f36646883d486cf78d3778a3390f838b8f17791ad49b5f8c0fd8b4fbca976fe1fbdfb10ae67fab54b2ca41224f21996ac2a223ab2fc79107be128eb4aab804ac4dc84ef857fa288b3c5ccc5462031d25913bb208f05c70ef59ae491558461195c81fa2ec9b4eff98b5b720,
0x1d064331a6a6c3862bae1d1d3bf36182d294cc06ed391299b339cee90223fbe7752de751bdf04762e7da512aeb80f8e1c361d498656b529259e7b067612f3d87728015471ac5ffb808ff5dd1da24d524738a800391208f7d547a23b7bc1c2377df513241cc2e321bcfcf311aebfad80bf17ef566c0b713b381ab703b06d84f3577e25c6c40beb9ed9d807b963e06e977aa459e64bdeee247713af6588614cd00d4d18d2d35c654e143e983b8bef5349850ce9a907d0f664,
0x44f7a4a88c164e92d0c351232e52428537705801ce8ce4e6da31929fb36cf3315dbc8a5190cf1dbbd16053ed65058cc0d90aa4aa8209b9e8445de95efcbb1152fc96869733bc8c6dbb26c48ef270b7bdfd23f40a652b51e658da69cc0292e8d6d900557ef9ec403e29d4ec97689d879b0a5fee144e1572c3e9339b627f6dac842fafcee98fc4dbec4e4b92ccccd7961aa8485e49b314cfa6ffb3bdbf23210243ec3bb11891007af6b6877b816bd2408724df831ad48910b,
0x21c97feedd35cd826530cb460ff0b30c301d3d7f40f7afacfa5d7ecfc66129c588d3b650e9b357823f17795632781625892d5dc7757ca85a19d8e469374f3c630f2d6994702d1e2d50bf1b17bdbd9ad6d58b76a15f6c97d01b7b9a9d6d0341da633c29658df9f5df7c6417ed1e5b875884cd9a39634fb889b5eb5a0d3d015740d3a71cffc483851d3da1ba6ccece4d9cd4ec69bb2897631a5e55b97ee457d7555e167bf510f69fbc1f51ae5c189fa06fe8c8d9fa017c74d,
0x1baee344a8115f796bb9a7b324097b7143226b293c509b24cfa66ae3d086561c3c0f8635f5e999e1ec72edebab88fa1b4796a6ef168c9e91b59617ea5227c55ce54d92b33a6f7b580a0acf9f77c76d67b2fd36bd26dd273e7f2899f13863b4bc17c39ec7c95d6717838e4b3fa0e1efa33e8ee7293de5e9ab42abacca1b726c936db3ff0ddda89cf78b99cb0f71f613186f18e24cc6c9638697232fd6a8de6e7cad63e823dc9605e898b2d3ca1253a60b0e6c73662621a2,
0xbcb70385a3abf3d9e6f9c5ef85b68d6c38dc0fe26907d8c11953706f301358c6e4fec8e21c9c389c91a1cc7ad26d3992e47155128f78147473f49c90f3e25cc67a01dba897d67a000751d1bef5b554f9505ac5c38bc871a2fcf82064217a716e3dd29f8565a7a41294d36426e71de1416b7dd829fe6e9911a26f9708b80b6c6de81751d4c604ec668225989dae6fc8d46ec3f93002f0336439748d6d19a8d93a4fcccf13c5f8ea7fb6c9deb1e1c128e47a10b0e118037f,
0x353bb2b62b94233e2bdb7040422a82f2036a6fd4cc4e8d69ad51326f37c43773085e18a7211154746eb8ebc4fbd9ea7988ee5d92eec8b090acf34ad5b28c84a3b0dedba9c58a9ce6f64ad4936b0f43e225630ebe088236d6f3282b9fa7585190a89d37b4c4322ab93136bf206229131bbc81d65b5fceffc389da2b3f1d1f4ce44fcf7ffa768caf4bcee4c5302025edd4c7480d7b1bd96fd045d73ed3c5b0792f2fcdd77f19fa88416f7192a4a6299f717981bbb74d177b8,
0x6d572b17bc03749a4603508e01d61461770c7b6ae01731652dc514108897d4a657818c14bbbe54b9150160aa83b938a3954d143d32b3ec7f49901b460030bf4f6f3dc503c99b366c607fa710c7789b5793b56e4943a9c51798d79800d687071f4c48eef5896669362f39024cbed436d1839475d3b94528e342be41ad01b68a279a4e98b8394b5d9f908c6315c0547db996b372dd7f095267c3ccce80cbab249cf079607d3c4d1c2807593ee845fb6b3d8c06111e3874b9,
0x4919857b1ad6f32af352c2f0befd81e002c1d195225774fc91424b8240b0341a927fc0d8be4db1041072dff0f3ca30231f01ddd61c19c2fcaa8b207cebbb734bf27bb606c322fb03e44393f08f2e57762698726f0ca3ee8bc1fca7d67aee4bc0753210100be1aa50a9a5ac36de0c6bf4b3a6f6f15fd5cb184d0337018a9daab94dd54b6d5bb1c9582bf32b959f6e40240d0f25540c531efa33f89a36685963a44cd8eb6929d7e0275640632ecb4dd5f3fffad6c925360ea,
0x13e84edbb8b6660197986cb05efd429d6fbb16ccba9ac261ba623d683911da4289439dc6a18ff385928b9d0d50756591952d57f70a2edc8d895987ac1e2a81f510106841a8fc32d0fdf22c1f4c7573618b352ff72517842fbb58383d4183a48236488aa94322fa2dc9156b26c1ac313666fcf1fa02af42949bd707ff94f210bed699f80881dcc326195e74cf7d058c9e7c41fdb2bb1e10caf81d35aa0ae85a450cff8245856cc9054676cdc189064146769ffe0a9a01d1b,
0x384dd37003a26336c9f0a85762f8a79c92e6a31c4b606ba27cdfa9c48ad72248154fd15dadc9a3cbc65c6b77b72064fa1a10ce150a56a2dbed307dfdd938c7372a7f05a42052e2648b36bd4392a8a069a23329f6d67490f516076255748f048ec0d4107d2d2e8df4b597ff098f6f1a23f36c84704e759a1d4c81468138122e2a1f38046fc77400b064bc7972ca1ceb2bd673f0187466a58ac5c70fb1612da44b2a26fdac95d5a6b91e5dd9d48423602484e145bf4c634bd,
0x576836d8ae35367e974fd1ecceef9f31db7273fbd95a0b17775c8c35b72494abe7f63a18dab05ca0f9c7e54d5b26bd3ebe24ebbf7a690d8a386c09134ae4112654ba776b31dc8ce9b0c999bdb15b565d89bf074b89cf77d75a16e0edd64a819a21511431f028dc09372658cfa2844640d2045450cf6df5a7757be6d43b58622aa21b4e4112ed43ebeece82c2f76f67d15c1a2bdbf684f1ca211c79fd329de0540730ae73d863f7386634d66b47bf701b43abd242c094d0c,
0x397b0d5430d27ac253e660838eee98c617ea023d0447fea34b6b8930c29f5c623fcb8de9a93f164cc5760b918e29f67f9656d5d963924b9f90d847f8473292bc4afa3053039171e425f73d45bd1ae834a4ff9951d1187d572cd41a8b567c74cf2ac029fe553dafcb307c769e348532fbb0a59727dc0705cca22702ea5d7a0962622bab5f39959907fb8ac295203d6209411cb788672e4cb52851d3d4f5eb14ddb326f2af62c8cc3a9bc26544ad31c6d03f35704eb5d0eac,
0x585f75ee2ebcfb68676da2cf1ce39474cf436549c6514aed4ddff10d43f61b720277cbc801ae7b1d5b4c24852cc58bf0e9879304daf9f3f94df4dbf3d67e57a1380c00a59621f586cd34d7da80595d43162a188f1c0dc20aee2bad5c1c2d0fa20c7790a11da3227b5d828c162d4bfe94179844ceafee182959fd9eee3f4bd040bb30f66dfef27e05b67d84ad619c2b7349adae25ff90d2fef05bdb59bbcace9ce9e278b90d39d9d8b87b2eb703ac6b51329b7ee682a7d0d,
0x14eeebe04c36006116d2265e01aad5991ff3fee02f851d87ffccbec1d0349db844a169888b79107f3a5787aef45e846425d885599f3e35fff4475cffaf51ece3ead839551d5f637dda8acb920e9ddee22b6527f4fc2feed8cc7147fae262c2080236cffe4164300c7e1c140755437b850ca6289dfd28cc91fc5fba18655b7715adc529f3b293a4040ff304e4ffef61e19f40fa56dcdf42f84cc31c51f3a67846e15f78bbc9fcf2e4aad3994e83e8bb341de0d0340b2e34a,
0x43e809ad4f707ba7b395d4d957052056647eedc99c6604bbd031017832b775f0d515622fec372fa337dd15096bdfb6e7bd52285727b06fc94171edbb2604f6e9d4426b4c551e9dbee04874c6e1b322c12eb12aa8776207081f0fa8724f369a98343aa3c27c546d2217fc99325f285ee7abb0bbaa39977d0f3bd4b9540642158c2073e67bf750eb178e425256cc5e5ff873ca85e4be48376f36e1078a9dbe010f6b23fbb79a721b2f2131cf54036b69e7bfd34f70d71234b,
0x3746af175c9ca7779302d01b7992538bb643e3930b322c64e29797026708dca16a64518bcd7f98e97c518c968b180fceafce61a959b25375e21e2d154b6fc9518cd60c57ae5fa4e53bcc5e89fcf65a6880c97572c66790ff83e21723738adbe89f7136fdaa9da7a3915a4cf8647d74fc72ec66ed4c6d27b61d05e6ac924dee83f4b0aa4e6ac23ce16d7ae1222099294d7730546f16b09714116b7c2127366c356f015360e31797e2b210c9de76fa112413409717595cc69,
0x4be37a0db1ef208d20f34a6ab95c950358ec9faed6a56407957f8aeea78b5476c99e665e78b4032fed79555f0bd487af89a64c41fabe7439ab1c290beb808996b0dd8f91b9f02a98022d1b33e48cd653459227f9fd0061e67f37d0be197589892614e50c86daeadb9bb0b1ff8bdb1d5dfaa25235d8d2e875b1d2d2878e08e25eb63853e0516728e806664c866cd38eed971ac7f3878c75d29ad0851b24ecf04e887c1f675ad99f8172b7dbc8ed4d82ac6f8a1fec7d8fa04,
0x19866f2a3991bc16bd4fd1fcecc36b26dfa0f42b6f2bb03323a5335fabc2542cb1c23aacab26156bc10b6e65f334f1336e082d61c88b32669b6e461c965664423f17179247da5cdc15ce45138cc5d3423609ad9c21b44eb7ec6a4d6bec56d911c7ccd60d807a717ddf83bf5fd6f81def160f6c8c48b00e9891d2d09520ebc9347ea6ed655f70968b3722641a7ba24f0f3a03ee049212851a3d5883fc1096ed9862ac9248c44d8538d60c1875adc486746cb868d9f451722,
0x4f132de4b453b2928ce5cfb707d47706f6f15e14392678bb1bddc7492ff9326471176d1791c6d37d650f8412003f8215922acadadb592b232ab3803aceeb8a1b1bb2bf3baf40e6b5b92dd7f916323290a01429400eb596a93cee2d02a47e657c51c89b45f6133e5839247c4d2b6c4e4b460b6d370baed68a3795126630bd14f0808b8c7186b70ee04d202cb87ea85c56d81c8e7f50cac8e3b39ebdf3b054b193a02b3d6f0132bb700051dfd070a2f0662ad0bf3bc237659,
0x36358c7b4c234a657e70abc25cb0e70dc4ffeb697537f80eb627af89eb56b2ae47d07446fdc94ea235c671b8ad8e7c197891b221b321d97e10d6455b6b5816c8a25fec79310005facd7db0078205a9e04731458e81cf26091239fc15d37d2f78585a28b55f91d1fecb1bda2a997a6d3bdeb2841b7bc482e87b2c855a26c7790af6b4e698a5f38ac17aa80e832c23908c5d75c532d682f43eb90a540d5e29322fd2e39fdcab62246467aa9a89db2e36ffc173d4be77bf520,
0x150af9bdc3ddb834933debdcd252948880663ec2a5ce4b603c0de45741822d921780bcd117ca16ee54c2559da14d6ebe2421ff2457f86056fd6dedc6aebf4c5ee3755ec61ad13f72dd0d75a55bb554df8c14909d8e6419eccea943195df03826751abd18034476b8fb6af7908c54ea71c2d18bb7318408c619219aa6a6bb4ec1bbf149bbd3c5a04b700e58af1a95ef645e9976084875d4c5a5b1ffe3de46276f094c946f7dda5cf1a5256ab9cdd0c29e0cf57e79065bb0e,
0x5624afade6f18a27bb44a8341d2a2e17d08e5936eb36a4b1319e56ca6bad9f69eb60141dc8488c2ace7702cf5841f5618cdb714f353126c2bc9d6994eb36d926cc05b0fac82a02f77b3d0cb571a51e688a132fd33f928bd18d96c1a26c48e0f40aa21dcfdb5f0be281f18119878eb720bb0d61ea2240c6eee7e422165dacad2563459dcc2b3526fbb125cf268f9433b61fc7564dfc8f5007b3b1e734ccf18ea663e8b30f5ebfd6ec823d134e852a793e8e1fe80570af49e,
0x5c1cebca77149a81f46b4104e9f5281e47a96039b5de629965cf64a84fb22187158ce4795dc1f0e7629f8d5584997f05e07ead2a4792e756ed09aca374baf5ea8b839bf3054f5a578290eeaabfa01ae2cc72d86b5b19a3f89d226ae8e4a42cf6984b61bacdb5d7c004e12301c788e3f1ab4bc24288933ba0886cde97684dd190f80506807f1f34eb62b01e4c1ed7655ae21a14f3f7c5d6ff58978d17f9a9ffbbac652bf844479d0a2345193d318f7ca71145ac2ba0f97a0,
0x52ed6f51f9d1dd71207c44cee9cdc3716241072a6db2405e63be8cf3ba25da8dcba73267295b3302775598a95bbbc11f7d013de10ee224d8694de2eec8626ead0f9a41a876ceb6d0ce90d0d248081974603653d15f968260de7615b578845b2c390a19c9a3e1593d422fe76cc19e8323a483e082d30bf8877c142029ab4931e9100986f54f5d3f51d078037713454594e4acaa05bc8b5c250489d4e9c9182c1f67427c68e4993073dd007e9aee5229c6e83de674a99613,
0x1eed61295b08f3fb42afef1aab7ebdcbec074ccc46cb8841148f71da74569fddb79404499211f15299cb65e328774ea7ed982d6124704e0af18abad7a58bcf9253afeffed8e714258a45bb8f13e378eaba70f50fe3880ebe8981675fc5f1d56ac0bbbac437599521d1744f42756dcefc5ab3b27fa4db66de56e5454aea60e75961e579a3cb55c2f81311672bc1a7fcd610cb18d91712e001151313edd16edc3cfc319f6028aec4d58e2e3131818b94c2dbb2e01985c6dab,
0x184ff1d76702deb90d5d081da2fab86c50eb2c50a9ff7f08d7c10f2edc7d093a380443795d9791e507e5693c8fb06a1a533035aab3bf97f30e4ca98f8f4733f115b75b892f5b248cec4d1546cce8ebd2e2bffc39a23327acea530d460287f72771c42baab7ccee88e90ba793a650e4344db34286fbcabbccd65719a80d9e9df2c872d88369681514f7df7df2077f1efc23e72bebc6f75d88e4e3a7651fafc0a0ace6230ad334ab3ba7bb8414b3ee89ef15a985c301bd4c3,
0x3119e4ee7cd152c3bce8138fbe1eb71157a132051883a5bd1dfe285a305d1168da05edb9ead99e980a72ade4dbd6f3c706a2180f770f4d2135c3ce2be488ed66f18b36f7c5f382f06ee0fd4cdb90ca7d707bae96876097b15475ee9e0db4dc81bf5fc1233cd1fcdffa00daffe6100ea2a2dfea78ebca82642deb9ab92c2a49f251f2285b83d3480bac42b31a0dcc479929b1da109e2339fea840573427398a4decc9716e2d3952f51a10ec73ad202efaf9268a11ee1fc98,
0x2e90981844b0c6142fc313f53fc2620010e5734cacb9bef7e7c7464935cfca006c1219882d3e6db0602e4fd0b23670181cfce1516e9a0783a7ea78087d3bc8c7d718a25753fd117bdfda11ec4268d81c68866c2da4f98677dfd57f6991627389e9c5629ebdd0ea3d3ccbe52b55ac086a9bc9ebaa5cea104d7212e4b41f75c0c5247242aeec303b1b1006f540e1004442ab59118346f4dbc5380502a31f3d704ca6b22d19276184b6d7d6ff3fb2eac972a6cbf63e8580575,
0x4b8e4797bc6760f6499aba451b95ed63343c91f7deced69f90e712f34e065edbbb8bdf5416f5a7eab5aef4805becedd9b5e3971508a282fbe0b93c6c85968168c6cdeba0f061a22ce24cb70529e22ba5ba7b89ba55ce43805a2f92517b052d132e9833fc52a59e5dec6c9d71964e81304ef29b4edefbdc4061a0adbd70f9bb7659e73422ac043644e7f6c4ada1c81aeb09feef2789579b0bea3487d5587c8ca8130fc7eb81eaa191353f0e2691adbd1d7816a214bd6924d,
0x56f4184738f8a05635d42467e75c43b87bb37ad217cfcf55e01b51dddc24b33e1bc044970733cba37e02328c2c7086ff82d018c6eea958a3b5f90d59c22af45bb50cb300a4403714f82b0e330ff9abc755a3bf44c9a85e4bad945d2b22a848628e8467e5cd8673e17766bdab622fcd1e2e08615f927d48fec4b605f7878b27ca9414e1ff22b7b5483407d28f81e326da74440daa23f225562edceae25658aaa5e8f5927668b23f9f38576a558bd7e4c9fd00f3e5322eedd,
0x58afd9742ec4afb2cf2a732884165508b0dff351347e9eef42fd68760d047cb8111dbff32cd9c7b02d4caf0ff8f866e6263508aa8b4df93bb178f7ae7a40b633a9925de705fbf836dead2465f2bec1288a422ad97d0eeeab982bea4ed29ae6d3adf4fca04c9a1f13b49af318752a398501e5d3a8322021e64eddc00d46d64ef419d322521fc275233e8f21616676798549a7328dbb3cd618072101763abd8e41814bc4175983bf8329e891ac1e6708bb9f752a987a742f9,
0x44f3081227275863eb5b91ce601c4b7f65fb40e5eea89cd4dfb1f728e0920b1b188f684c6ebf523fad1dc49c38b7e36e499963a43b00eac44b8eea8a8d3e856dcdec78bdc9e948464963897042b527acd3da9eb85f18c2ae2b8dffc555de5b5b6d3e45abe14731c91d0fa1c6227fb80b9021b5af70cfedb58f43fc34a5fd2a8a71c74e15936bfc1bec91307e083bbcbedfd6b39e6ff0142c60bbb4869fc5d7b78df3c4ba0cfd2d2f1227788b0503ca5057fd961d831658c,
0x223e6de576f516cf70e88cab99d598183d04216b66781ed941fc6053e89da5a42c0fb6d66f906be5232f3bd72f33415aeae2a019908710837f7096f3a3f41ade70125d7bfa9da91bfd83f91bbef238aebed046006c8128658a68c8c5a998b5e3bb458723051124616ec0778ec8e6bf5c81808ebde27a7f650abc81666691ccfb9a709deae04799e9395ada7b00dc82fbb16dc778bdc58ba38330df63ce78924707e63aede7eea5d4a4964da18fe85b5cd683bc6b77f7aa6,
0x37cf748ac51d95c7dc181da6c86ff57f43301b9483acb30946602a4f086406673f0d301efda29f0414d279d4d3202f50096c6856522ea80ff99d4a2455abb6cf4c1f108dc069f42baabece9863f89e95b4872b582b3c09e5ff93b212f8f5c5eb11befd6239d5d29bfc9aefd4b40ff1064aeb9f8f773781b11cd32c0b7aee42f2e5183bd38c605e25c0b4ab3038966b661c1ad0809e3118bd27c4dfab3b102f4c91484aa80ac5fab78d2a906dcdbc8e2e0f1c438c012c13b,
0x11a1433cffc25483d5b4e9f3cf0babef376f3306b03c285406b7268afa4b868658888f44b00acdaa8e5a58ebf9d4076d62a81e9bf6fbb6c853468fc00c3c9a992842cd5b9215c744865a0b2077aafac545bfa9706c7d8d6a1fbb7c8d82499eb33244a85ef5e3bec00456673c9e4dac2b6606cc9dd41d4fcde5837cb09072b5fd180541bdf467b14b0a895487de7e71a938fe7564920542c34098a10538e09d832dc6f32956ff78341c6f7416bea5896b7f0b08744b5415c,
0x26603f52d0fecef82ee33afeb576ba945eb6055cfb00768357f685cce7ba9551a11ac4d154f18eb80680e6195b1f0292c4558e92c47ae02e93a2d3161e63ac55b28d9529a8100508f4c8d93282a94f18b844beca239556b7bb9f807ccccc670a1cd317c93991649a1ed5581c317641337b8995b2c7709f611106ec130b6a8b5ddcdced32ceceb92364b38dd53fd0954994ce7aa3e306ed797764ba7c3e6a835782c6e2185f594bcd3df642450c28319a621109861766407,
0x3ace7e45f13f770c907bc05c864e0b6b4c73f6809643c2f93c674528bbbf9b547f163ef134d53fc061abb69e1e1606f3faf61ee748033c6fd972c8649ee508eb5f856a590d5e493b7d779db3d5ed138645e2209a392bfe2d7f6ff2e847b919e5ad7facf40ce33526fc0824fb712364e2d2cb1beba6b79c5e2337deafa4712c8be9d7743d6a8c7bc7009235da72893cbddd54ee0b14e02adc74e5cfa3e0e55c0130aefc27c0c09edc5869f0769b891506140af1be8abfdac,
0x1d728b9571a116c42129f2c7ed1c1a25f3262253c22cd9c66968cd8a525c609fa024c1f1b4c0fbe41d47776879f19075cb4c37e5adf486266726c42575f80af7246c316d462f83786a7528705cf34bf31bf69e402bbcb4fa33dfaded1507651e1672d312caa320673eab7fb524e139cf013958887059a3c58c5e7d5d65ca1315cfa22e88b5d7c9b881eb32695fddb27b5626306a08aca8588261bae01559478b9ad7c7d8439b9d28ffc99123733afd2b2aad198c2a2131,
0x2223f8c8473d80ff0e9c249f044de51290ff941fcdbe0a61e1c9a76b3244cf7b0f588214656f9551388f801f293e47b5437b6aa1dc650ceeb7b8a42362e0825a2a512adb4aa29e25da227a9417b2eac7478143e4ac0b64e813e7e58be763047bb5b4e57a75fdc9425083317ca4959232cfda1115d90bd75f22a59a864668a66b942cf1e7adc0684edcac606e94dff3c135b0e860ee97d1cef8030e4e6d6552e74e45d0c69fa41eb84eb6eafc278283df22f70641b57fd37,
0x2fb498fe4950c3143d9901545766dad24a5ab2c9a9c6a28c2e1530c6b1c3920445cd13e0c6d2f4dddb16cbf55753d8074c7acd07c604b41308b67bf453cf059f63073cd2c184fa2258c9edb0114a0b1019d456b5796c9608c36e9baa2c41de67c37d0c3f05bddd0f81fe981765fde4c61e1928d5ba0013f7fedcce8ce3a0a02acae3a5b9f26f243d0b62aacbbfa0b45f80f591efb18106958be2cb6429e1168ce282ef0cca8f865bbe308a5a82c5d15884e9f18873910e1,
0x139d37463fa4749d8c07d0aa8904c789d9e16401ba56d8d91eae3a5063bef0c3fb16edd4aa92f90150d9148b116ce7a231e17d1da61bdcc3e7b50c4a8db7b444c327eb93774de87aeb7727724b6bcfdb145b7d1225f6c2665493d62c51d0e82db1b24e04986262c7c1f253315e76392b964f6475dad3af7aa25da129de62574ec6f47e1a29868ae2b65d4deb465c5051ad401ef83570ff9bd9b2c26c39412e020c07a02824b3a468b55d4419afe25b1f250e9cf3f447b6a,
0xa1b6c3cb4e7c7a044e179f4ff9d5b55ef661db3d054e3f4d3f7a32883efdc82470e8c2b4bf9cda403dd4ea48d21cc380dae882566f958cf71aacd23256cd908855c7be6586068b17c34b4779644ce73bc2d09d0c267d256a184c6d46ede70032159efac7d0180bc96e02f5b5c2921730fc7c298c87960200531cb6edcf875052857cdfcb2249d6b59f72b6e0f27d5e3bafadc03cf43ed34bd679383d9d02fe60b1f46f0f2e5aaf9e17067cb6100006cfea967e79fad824,
0x1a9d18c0b0c461daca0c30fc57ce5dd91e195397573c64e2ab68c34036228678fac79f5acc3e3c36819b680420a408555b79f4dfb2e17eaea9d761e42493c309e59a0d31e548c9f874cb8f4a6e2e1d95ef4dbbc7e8cd5839ffa7eebc1f3da6c500a02f0f78c53e2cbdc8c7ffaa0b7d99d06a1011000d99b227c5359d6683bc29f4b597b4506c5021229d939a4a171f6e178c04865e2be614deb69441c3549ee6e48641fc671365176980559d1ce668bc63447c9a63d7362,
0x24a889b5f03f6748fedfbc25677fe4793bf37220c3c4e48381bca6952f66d9a7e5c91b0d52d952102b962409bca9d8388f0a83ff7c6e6b2cf5f13eb00e9ea8bea5d38c00e7c117ab7944fd905ce791e9608a6769a66255cb0191b12e5bce1b8b0415bfb3abfd7c5a9abe10467eb05851bbcb23854d245dd7798741dc5f129749564e3429cf68dd6b033c592bf887b88ef7ac80c254f2296c27815e214bd6be59566e5fb704006ad81e7dc7adf60ee40d32f8cb9af6c8049,
0xc9bef6b2854e52b0deb256fecde8998694b7eac6782830b0f8551038f9df561b0736a8ba9b67b1af6ee9598a22874b311c653bb5979030a5bed53aa373d0e7a4273dea9cc1761ed14582f9900c1332bccb15d390ec64f252bcdba4653e6ff6c90ce8a32c1270c3fb683792d3714ddc9106810835cb571009ffc634e1660a185a828b7cfee24f2730a4ce04b29280a01db7900df8cf6d77822a2a438ebd54849be8d5a918b2c40264bd2c21af872c8326073df271232e81,
0x21986c6011e25a4429427496d6e1a9246b89ad129564b3b942642debe85802d6d52d66be7d3bce6d7a8fcd3f53191d9a485a6f186097e4d86b12b803addbc4bb5395678b2b158d56e898b6e9fa5da4bdb314336bae8435d34475df5816625d94965b20dd25215d7841f761ff495a8a92c2763170b12039c7b521349d8cbb9e24222c5b60d718cc8482ff149dcdbaab0bda680675f644dd1f5b00366da6941683100f613b08bbaa0905bef790aabc405ece57ef069e4e0f7,
0x42b33d607bcc5dd18cc216ce3038322873224a801ce216d6b10e4a717586d6ef64d91ac6bbcdb6f16c5c678afc0af9c58f3793f07cfcc9672bc3e2125f2054186960ffafdba9ad6372056d0c6baca786daae20be4741147b2b66f406e0bf3d33e245c7a78be1764da7a70a67be79effd8c6f2e71550e448ecbdd40453a6b330667d990203796be4f0139e0217698e142fbd9dcac3d086965ca68f49169c649b983ae437ecab49ac039a40b34d7a4abfc38fa54ce6731791,
0x3909de591604950e2b2a9eb7f5181b5b4c274f8c4013719825059374874ac7272e71e56b9f200f016b77893c09a9fdc94ed2cbf44499b1f8aec0baf4b92143538209942333b1998f966dc7fb0d7f0e3e4a59be2ee897d09e4f03bdc4f6cf1249c64e31d0eb4e40d5fc4058986ed9d37ae63c21bb27751f3d14a56ed355f57f1c0f4dbd95c340a3fe4779d0c3a9d50540322396fc3b6a54c56e5b7411985e003980dfca84eec1eb72c1d7040768abe1283126a550177c962,
0x50aeac3d87ee8fcdc41bc4eb550c165d71bbfbaa58c118d35352f1cb07a502d178f5f8af5e0033367b68069316ed93283416aa1c2ffd2a75362b4d3af22418b605a9f36da1db90b370e9c923a79d57c81d7ad0788d8ba2f90129fa6f30245261fa6e9018d81b3c322295b7abb18e8242ed7c13961808d5d79596dcec012c3e2a3d6e925d80dcad36026775c2cab9102065b63b57076ac531e74a33c6206fb623db5310c7644e3e4349adbce25ed9d2dde2b9b8b41638fd8,
0x57772c85e7be7a63e6905ec42da80653dfd140125a7962aa817bbf910b88f2ee886968840fc429af5ec19704264b6a3080c8218d9d4b5a5bab725199047cada9360df48d58bf3842c24e314df15a462d1083d6897a59d4e09a6080b22f5516b716bc3e145031afefbd23d518a9fa4ebc2cadd8367dd93cc1aaf66290bffd03e8958e5f2772313176fa2b3f0b9fcff6065bfd77e8196539760ff061ce4f51ef4bc87e73aa63a27f5d8a942fbe2a569438f98c1920c2a2c73,
0x35c56748668051db839959dd4168a7a80cc861db59847787a4c82a381adae3ef3600aab26023ea1ccdc18c72426ae7c3630940efe3506464659ccd306809ad5c4d045050c9d29f62176656fc8e264b04ff334e94e2c12b419ca29db2f86656155323761c996b1690db59e5088513c2e51ad2c07f00aec642dae686aeb298fc1ca3b453f331de48bb08c2c2a82d69f850db6c2ca6ce88c760f95bcf3f50aa1889f8926441ce9ebb28770f48d0a3ea8da1b1e836de3189507,
0x3843dfe7c587708c29984ca4b953f1907d7605f5eba1b73eeff162fe891683cf60ba8a84bf9908df8da8cd2990f318b2949c178a15f2fcc9d26f2f2fb06e45e713edfdb7601217657af774090d274014feb66a080c3059d91cad01fcf7074d476a36e31e588307ae953e7602b6e567333850187f46b4c9a8792bb1c82f6bfee2670ee3667c603c0e4bdcca00a6bfe73a1f79742fce34eb4ff194afb64bacd2e55fc355d1d3b0835b5c51bbcfedc02d0a00b17daf7cbbb24,
0x220b3f51277c429cd5c6222abe372152eed1861bfee2c719dbd088161c55392fcc455be18d2677d2721e3126cf5db7566171da87e0631a3618445bcc331efe814c36628cec9f35c5c1861de5e5cc7266ab79c262804e1d41234ba0a6dfd2953a54ac74237fd764ff9547dccd238ac28612a0bee6385d8a8d166d80abe18e92795f7c373ee38456996ed3c09905b20316b5513e6db14d4b36004490201d655e7d3e2f5b928f7bc719950a7af8f011563fcf6ee1b1618f917,
0x105533b9276a425e2756d18d1163d3518f9a952f063f6bc463584aa4285864bda2bc26ffd89db9eb704045fe8f5962482da9a6e0e869a1fa11c9799573e7406bfeed328cafebeb36c0c37a14e5be0eccec1113875669648aaeca88dd611db27c96543bf5e444e14f18ff09c3e03737a0bdcfbe98def9cf823e906f60b8e0ddcd27003d46b97a274f271bc9d13d03a058952b0ab2ad41b2134ca3d8893210c7b3c36fcd1f57c782389a3f91929aa64ca38cdb48e9cbb3395
]
private def ws26_2 : List ℕ := [
0x3aeeb0f1c09f4d240cc67c297b04d67e4fa8048dcf238b90bdea7386cdf1a34d8af417b048b6ab458d7ad56ebbf72afbfb378aa06fe55a5e623231982e39be26fc646c801cad08f7916c0198537468dc657de57285436ba5e6b1d803cbe57728bdd109f5b51c0ce7bcf533563281d61d0906b2f32031fbd95a9f6e7dd645b19b0062a55bb6c175e49e03c4e3b856ec51ec0faedcb8bc3852190990c09ab0864fb17090041b960e703001047670dd5c101a51dfd5c1b082c,
0x52416c91d3af741a37cd9440f492d3a87691302c1fba0e3b5e8ec725457a444ce43a47df2b65e5650ac19adef71e450ed6c9dbec67b740598e8d7205df7fec0866580ecb0fe68c72108af4a4961d5c82eef6fc1a1988da925195f8d5865744e67e18b4649048a220fc6af2d588c57629c884e5bc8b5827b0057e2e74a2f76e2cb3a343be38dfadaf1d57a23253f7d5c25e0e18d5450677c97443dd3542ebc0fdbad6411532da00e099de371a6427d4f7c3a31a1c853eeba,
0x6c753c82fd8efc2af8e2181f0d84fc22fcadfe43d46c5f629c15b1ac812f1dd9afe166ea72813457bf12dbe8bc9b69c8def7e5d0b07155e460c0a5ee7b7146084eb3b54c64a6aa29af2a43841fcf16d9791f583c2381a7c37452fb3b9636b267e132e5091d3449214e43e4ddbced606446ef182f463a0b47b547bd8b52ecaa22c9874e6a4e51654420ce9b609f5dbef391d9b5c3363ded97e4502d337a5e63b523ee8ef1dbacc251d16c10ddc19fbafd9bf04eca17638a,
0x50895e91dee4d05e09f1f1e284e960756edb187380ee0d8c8444b4f21647e76d09dd3be01cfea43a559d496c7728e5cbf6615d9537e8dd147f07ff911b13c21daea2fe11a80d776956237dd0195a61512cbfa0ebdde326b0f87bef45a6c9440dbc393097024aab916b010ea7dbdc8013acf2924490aaf7084d0ea0abab50daac0f4894714319cd7d1c845238d285c3640c0c57e2354f9dd1a1337a518b9521cf557edd2e96760aec84e0b76650b72a7c817fa30c5f7d331,
0x2dddb4a496418cb30538de8741b9ab9b8d9be7c218638082a95551b7198e6a48b1ac6d4bb1bfa57be290830f27c919be7e0b7a30c64d09933d01cb4ad2bf814e67762612211ca7596dfa5b1318c6f598f5167c03a7be3ba7732ae019162287c520edde821cd55f985ff123f629cf7902066abdfe6a4f5ca5b45c643f7a12ed26de57f615a596396ea885961bb54b3b4783db057866a4a788af8e16d7d9b1002df5d3f08dd0ea0f5bc8b4a0f339dad6ffaa620e382217b6c,
0x426d6a2d61dd71293cb863d34847ffc2613ff83a36e2e9cbac880c86656749d3d2457c168a6b417fbe1502d48b4e3b34f9ae27689986dfa08cfd8be0dbf4eb8302b666d3142e3b21d571c98b22f393f8b95d5430e511c677c654f5d81670101846d206d2b71031e63d05e81927416298143c2e56d42fd20071ad6cd9e18fcb8f2ce4525c880bc7e941cad799112eeca3fb7fea7a09e6f4ff8bda4459c585b5d2f557a0cd93c7de66bb23e76f578230eed3d58b4f8b02893,
0x867ff3d4624aa607c0d0d6eea97d3e222adfabf626f9115c98b8b8a0533d6465c4b3a4cada4477e0cdbaedd72be5abbbd1ae18ca2f64264dd12f4c3c4516be9c3037e5cc651927d7c9d7db216d8dc2ae4c5789fbad5e5bb522c54aea68c37b9b7af13e3704744a687a29d1ec3ea3f3cda2c1aa0b510da1a74d1f3fa4c5167d92ae7c0655b00dffba9cdd88d025549a61be004e5585bd4b9581af3019e9bdaa99b7216aa2e4082abaceb0a00044f4ced9f9413a90fb13a7,
0x170574d05689284cc295b66080d0326f5ac8f32f2d0ae6dc205871e4403e42f31b516701788b116b03bc57c5b491e268199203cd28cc77f78f1824f6e79ef0911f4ccca636af12d2dac87f8a3c8327a6e10e74d09821827c889775230a12a1ab06a2b0a1efa64186d7b8b2ea44ba552b392f667c7bc1ef6e0e377e03d5d9bcdfba4d63782f96820b2a3a55c4ceb9e33f38d4379bd0cb8c29e614bdc9ede4cd1fb7f4e3f6fa1b6cc1a51dca8293baacb033f5cb16a7775e4,
0x25165cd2d9d1ad98042c3ebd66d8119ccf8fbde8b218503f8cd1cdeb5383d7bbd9ade9764981cee3f3b822329d8dc7db41ddbf1dbbe04dc55c829a9059650597a45dd4c31760e7b9fb04c7935e291c46cc73c0262c3b76d5c423c34ba76851ef9634d5a6e0deef2137f87900234365b41cc2190f875dea01e0967cfb3beb8fc7c5c71011b3e389511cdb308a2d0c0b28811881586d973c93e1f5f6caa93dd8d0195d2ce799cec703ad2f6b4d46ff9f47237c8ac60189bee,
0x57cb2a2dde364fad801aedaacac738c808030d8195d1c60cf616c1079ee71079a2beef5323c30d1e071f8c660f62cbca815aefff8fb57bc72a2c0a365b71debf6139f44fcae12845dd131123e32dac597bec2be443a7d83e363f6e6c0a7c97ac782c3f961ffa49605bfbc39ebe341bdc43de31e8e369ef23a4493b9533cf51cc6ede00a7cc2dc490804e52ad0c8721ed8f456fcf830f7745b00e4398fafc1ed63afc7b221007e99abe08e775381a022f5db8a3372589b41,
0x2e2fca9d97272c1c6b83652ca0debe6565e82d06a7173e23edebdeafb92e01f8259667e78d20e37f5a7542a9201c59525720c1fbe019135192698cb9afe93a3efdab62ae9b72504592fa705eab61aa9e1b8514c8d84f882def1178ee9f85bbddd0d2990f9df47b6458498ecb074f3b84dcd9881fc875124efd19fdbd1c24adfb014f326dc60d388124aab516013d477589dd434df7321eadcefd04d8d7c034911f1128c2910e8e3cf569f1172d1814eb5c6f693afa4e095,
0x5607d14e5830789f0917a5c09f6921a373903d178f10a1d0ce59cfd2082aa6f0bac282e63eadb1ccb6fc4e979b8f2d38f8fae9b94e7c80993f9ea9f1eed5a4e485e8520aed23fd378d7e8b81959bb5606f1c0b17148671802142a0fc7e79438b740d313d6041c781bd9303a3e162953a90514e0aad130d0d0425a3fa850701aa9ad1c129d2ce191eca8d0c9079c8c26e7dee5116bd62ae2c907396652cd239e340f39403348ea3a63f5a2040b0ba80eaa7ea692299999e1,
0xcff5d65ecaedaeb55fc9690e6cb6b05c285e07b0f54ca995c75c2c07906d06eee1e10642c26245be5fd54975dc1b2a0fdef3e2e3335b146f07c5ff26558f0537023ba20a50c8db743a846624fc6df4e046de040c0ae8fa347738126aada2991ca24ed4f41d94d766cfdf422f311f5421a44472b1ccedde94482ae1c63d212817cacbe2b1fe07cefb6823ae1323a15db0fbac9dd15e26d530827b73322cdd15934c4eb6aa228b3f1ffd582647c8bae028ad2ebf7f424a8d,
0x41393ed809b036665ee91c62fec21f2053feca2d23b6ef83b072f9eaacd301db718f659e3cba22c048cbe725246603beb853496ce708db8e2cc44850a638bc47f11a4e9422138957ccfffa6b1a0ee3e9b4ae21775f39e2af81edbe07c510df2ac8f6f2f4a1ec962fea924154d5dc97bf6c429fb079749f07bcab4e21474087fed8276180ad16372863f4d517238eae17773ff9eaa296b23ebb1c58a314543ab2e55a78ec1d682057098b5275023a50e5c9e8158bc621e57,
0x1819df94e9aba8a6ac33dcdf2e4c82d912be1013038d25ecd5a125995f1315d80507cfc33841aa107e5e2e0a9b40daeb6ae19a95d625453e4bd76e07c74a1962f8c803c8fb97fa8bc67b821b0f0191a4eeb4a250cab8a5c282dc153f1542930d92c83dfdd590557b4da35059b3681ae1aa2f02af675a35d4839a4d02e1cd3e46db22cdd50320cb17900858dec20a07bf3031d78f94ec00192abe41372bdd0200db75f4d5a5db02d5b6bf1d093577e820d2c6dd7c3978b9,
0x132fa20f66f1b6d71835e0259fc94264711e61870a0d5fab0c30ecd56f83b7f6afa20d5faacac310297279d39db025619db6f252f62d3ff67d28306ff3233a8893b89b61d8aad7d5438fd3ecc1e385068d6e1db1001ee296d817c1d6a3cf7c8fbc811cab86728677b008b57d15cb23de20fde336794472e4ef847ea3bf2bf111378a831080aa2afc589e56ab7f7246dcb0b6b2f9c4eeb42e7620eb560322e10aadcdcc7fc61d6d878542beb460256a9ee3143ae729f73ff,
0x5714da005cb4c1de903c32ca7c0308c9139f21802c226d9e7ad56aee4e75d4835b98bab231bb547184e159a74830157f89da4e597c5dc60537f0206453bc515352ee3e76391ab039cbd01f5ed01022166f0e847e28688edee9dd46f483fbba7a137e019a055bf9e2e9fd2a38aa5629d16336c9625c15fcae1f8ec99655d3924cb54f84a11a3568d5232af68b4754bdec38f49b15ac0bec054f2b5b4ac956c5ce2145d63f1dd04e3fb34998fe813c7c295cac5fab8a80d45,
0x38f9f821181ea2afbca36652a67f5cac686a03747f977c0c9896beb62c6e422a6feaeef97a3ab9955bb34f7ec5975ff887f9c0428aa10baa34b27a8878ed9501efd50c269cc8c36365e1c81eb262f54f98460bdd9650cdef034e86350b81b245b009b76d703b0aff2da3fcb3b0caabdf0d86a7e374e5b1dbca8858229ad087ddca1655a5f1bdee4e7e63d3e87eeb0db25a4d674f7d3c758f54697fb3fbdcfae239d147c3738d4cffbf2de999ed7519edefa9f2a0395061b,
0x28910ec7fc05004be42e141a4a96356189648ffe5b17721e3a548caa354a66bf619c3861b15b8df4037e7a239570e0009329b586b06923f82d304a5e2f7f5f2b60087fe0097d372031ed4eac5be9cfcb90dcba4e9a26b83696a50188679b111e4c90f3ee7d03a35876e3f91cd0aefc2b9287f69a6beef0d94abc474476b27551953de0aefa8237c24c50a2128634f3cd826badd6b683161720156c9b3530de87c34a382015b9ef2553d9c4a01c924aaf0d7dc2a3357a788,
0x10917bff49203ce5081890526f5b20fbc8a40c47a9f129cb4a51f70c1803eadbffd492008f911b4c8013ff8a213d6edbea2a3f57a11aa3797e56babaf88531b528e929aa9f30ce35be6147a743f55a78c3efd796562f6eadcd318a2e6ff6edc22c5e2b360bd8e27b855f959ee71525c93be58db4f4d12187b1caabd79f61d78d306db4d6a4bf8521b28f1c4ce04a6787ffe2f04aa1a5a6c486012382a1117a5744845d78418ed04d3e795b93a4ab3a468402ca37fa4f458,
0xaa76ae2521600335c085b5c71e606d1f3982336b179aba51a1656fc1a8d5db89283d2ecab9334f4378de5307596287968faec1dd867f05376d8fc3b5872661d5632fd8f0189de750ac9e7c9d886464659959eaf0a828ef599f1d686639cc01505dfee80409e3075b50272b48401ffae93f8f77d82369d3889e8dffa60fc313ecbff591e61137acd6d45dec1f5f570719a34435aafb2089401b0c64f12cab92ab1c97d15b3418942cd0de092c9ce354f71106d96217b606,
0x4e8312c1386a77753390a6735b2233f84508e1328a2fc6e30901e302f713a223883363a2c74691ff2852c940e8b91aefa08447881ae216d564a8681fa218ffcc6ef2c1e80bf84e3e8a5781fc8a38a9e024a248a5aeddff23ae2ee5de06cb85acf43bc75d9eca2d98dffb22c2f885047a7cc0987cf6ea67ddbb95b51ac4541e08f67ba8ee60835836bb95779af579c56b2e4ca680d4416df85f6b171f1abf8c0d0a77677fce6a1c79af09973e3a8734e4ed76e6bf64ffe2f,
0x5197d9b5ef14d0a025faea8352731a20fff2319228e64d77bf4b6a66caaacd731b73dbf396a7a366ce9291048057f978d6409ae3a82f4f0b40c457d80293912fcb93cd0f4bc8578e7b87b279f6ccf8e1033b937f42f41a5b1ec2d578cd7c730b30cb57c138fa3dff237a07a366f9d4a238d86c641f552e29ce9fcc67dc3a10aada81ad7c26794409e84198dd8a75fd69505da99d58c683d38c70d96b7f96edae3691a024d1f3a8b657362ef8dd28d350e9e8f49d5e2a456,
0x2657e06e3eca14a648d7ae96174758fb92e6edbd771f96b3cdaf9fefd4c65d0f5495f3bfd3d67cf125fde418ace92f8326d2cf4b86eb8fe72043568077cb567386c1793427f701f29ac915f1788fcb01df2478af4c2ca21480454999800df2113b14ac6bb95b532ddef0fa6ecad157995dfdb304233cc76f03daa29a993cace4ead0bed14083a88cc50adca40304db8a69b9913758f6c435d3246cf8cb8e4d299cc0a72b0801fef47d1723e0bd3a9ab2cab9bcf97f425ac,
0x3cd952c4fe1f874f4f9cef62fdcba14c008b927dd0b4098b7ad4a1ab00453858ca6e90c3a8c2b41d4fcb88a3b5613fc16c028f9c16066b85abfd785b2534893bde01c7deed1ac950feec4abfd8da147d9be40307f834e7dce2b1e2a3c11dd2a275afd03a4d0251e5b60783b860cd17f3e98e4e0198973a4161f814dbf15286221fa0b6ed21dec0e05cdadf088726124632b6ff2da990b85bb4f4b28b46840d46108ed518bbf6b532aecbac3b5851455d1a127fccb10b8fe,
0x1d6e8878fb550ce3ad78974a50b5703434955ad78df960d3c16bccbea92047da6990381a7cb0c18835749f797dd8b1a6b649bca2552dcf35faba53a18889886ebb79a5a5fc9983ea1463daf867c507c5296762cc2b8ae1f2250234c9a5946fa623d9918237f7c9e4adcf4bd815ea5a7cbace6e74c3af9b8c9c489cfb51039bfdcb5691159d7317be776936c976e0bc91816469e47e1f667e7496db92f68021372adbed7ce4dc2b91946acd87083b95c37bb00b770794f10,
0x57e5c4fd6c7f303e6ec7f38ad6e462d30c9e9d7b141af03f2b5b9aa1963eb9bca788bffada3fdf8135de1a91b741cae61834b4c71a55dfe20b94e02ef3c99d60b3aaa0e87fa765ba72cbf7e199daf0b468f2a05182d3e0b98c5ebadcee9ea568974bde83758bdb1ad130263de50aba7be073fbf3d146a8c16c986b176c273f1dcd6d3e00620816c5c9597bf6b6ac715986a8d2620e7ac9f9196fe88ce9b83779877d6cb809d7aa46119079be7921927c236a74790d1aa0a,
0x2937cc63872a0aa36aee3503d790c0c1e8cd3a20030c077e13c7be885415bf133b5306a949cc03bd07f03d206707e7b97fa57e3a1854fb8fcc2d3849a212acbd192492d4d8c62a59a579366e8e5318d460f44d8ad79afaec2cb840c4fd941bad90a5d7d743c06319df56f61b811f148a96712a90bda510203bddb368fb389a98ef8d98f9001a91d5fb05104804fecd4dc21e35c6fc26ebad6a7b1396cfe4f594e1acb30be988af39e15d6954afd4461ae57ef4cec9a86a5,
0x5167aec46d35ca61ce6e8aee14b9a647d6899cea26f0240c7100b97de128ea68413b7b17fb9a965af9d9f4c88654a4dcd4e74d781a7fe2af73f3504478a09d66b556c1f863b27e66985f0e733d75275dbcffcdd0bb8b3a40af41981593f3d2578de8ec3fea55304d24085069a422cad465f77598ac1a55f8ba15bac0490ec2f2843294660095b8b7ede4a06956a45f608ffea45fd0b1348888f3b290aad88f39ed785d6b5e0442cefd5d0fd45188d27ae58795a565fd127,
0x18f363ba4484af0f26594200da0a186db0af03b7e461354801d71f1eba2ff8dbae9df15048af4fd08e3629e590bf9fb46cab4dacd94b69ed7fa3ec6394a90d1307bc53a127fd3f5b0737a54a72ed26f1d01ff05da6c4252c37080a4918a44102772d5b8b3e0d56ae644bf6fd476d72baea4c82117c0dd299cd800cbd2bc5ae975a88200b8d63cccc7232286c98a737fb76804dec2c3ae4df88b296a96edd379964a07cfba5301947ad4172dd97cdadb3626270ed454e3d1,
0x53b42ed22bda5cb91561d402f832bb2f2004efe85d0b12e3bae0d140bfb53e0db1145e8ca0815e63b0e9e6053b285024788d327e34601090a75ff2bfedf2f6dce1d295b3aafefe436102761158b4f0616e90ae0cff4188070509268cbdcd1790d2f5eda93fdcba0638dd255a5fd1b3dffefbdd6f18a80b3be0935a6d80b87c77c25dc020d9d43dcae136a4875ae99e712cc9dd7920ef07313735743afddbd06854bbacbac9af61661212aaf88b3bc80c3b977778c826b98,
0x3300234aa8cf16e160e8fb4cf747eb56a4a1c225756ed359baba43e8372f9c4dce9aacfbd46477dd42bfa93c60122a89cf7727c6f2dac68f0fba6b8f0a77a10ff46b6907dc31feacdf99857a515addea3757d0245d55fb03c97343b40a90f6c02859a1a682448652dadd87fb47f4c21cfb81885b0be6135106f0ee5cf2ce81a710e3fef7b2b46ec465550e57724879b2368beac2e0439300b8e8046759429aa3011304d5f44226e118bef49b34edd624dd39368139ee0d3,
0x49d17ac8e9695ab19b4a83bbaf32515e9d13b26c08d574877036ae473fb59d1e3c9241c69fa3a74600cc1fd8e4f927ff709ef15299c8dd15ca50648dd1f5eac65d883d38385ec4d2d553779186642ae4fb56dbef1bda5ae1bc8412ba432056f63c82488b2140579b1e2e83db3032036865314a6dc9e91f3bbef298e8de123707e78a7dadf70562713f65e8292e1cdcbec8bdf5b84f6b4b6a26eee2238d5b2673d1cef7b65580fd51c67ad7931b6384f94d8e81a18deffde,
0x37656dac8ad194cc1c4cd9999eebee38428a3ca962589bf29b68a6f0c84c6d2b666a44891fa7b4dcf284c0811d531fd6c8645b86ef5e2f201c80d00b9e29a959296b9f9f49e2bb7660e9d1bb4b1bdddd58d9429426dd631b7fad5f312fc7fb8b32771e60aa336a9aa5ff85b66a0c200e6df2dbd15f8e6292921e7bf00f18e91592609a0aaf91329d4d830275dcbf1f4ed641ab2576b2b40e7be6e50050815f5e658bdfed7df544de1d2a4e1c001b871f28ab9f434099cbd,
0x6215a4f4629e016c757c512b0ad124ab2eeb80b3b83903077c3764e95a2c390b185771e73b2a4609da343a8fdc9b68010f6c1b968ebb17ed92ebda0e38390c09f7dbf77f8600f5ffa7e09f0bf928158bcb80853bd20c3a4dfdd4c1fe1fb248b89454a820abe9c307f5161c7cb01f1e3e1c836ad262a7ae1b1d24d624bc3f72ee07bfdf409e120f367c19d531524e3253eca32d1680e31b2261c57ce1ff44837cbc3ae9fb0e7b001d1b83d9c92fc0ecebcf33974bfbffa7,
0x2cfc126735e43d176722f5a927e5641070f3b9b89df938f355538e367675e221fef38b33cf0f0a553fd500cd2f0a64685f1ec6591cc0461851f060577e24462610b211a326e76a7a03eb84daa9aa1da648b1c4577343b40a1b70d8271854012d96909a3464d9619fa58d39019457cdd1ece0ed884536b8bb5251b23a2238dc9099da6f3cf1fd493f70667e30ab90d5943126c60da3d7483f028b1303cb1074f2a44656ab5ca68802074cb13b0f73c81f5fd7027e83a0565,
0xd914852b6ea84e4ccd471f7994eb92fc1f5598062a1ce7024c6c3deb4f7b21903393f205f3e0fc45bd06c56e2a03b74aaad626361de1b60c711dbf14bc39f7ee73473c32463e4241f6b9cac42bee81f02fdde97275c946715c626837bc3f5c31b3192bad609683031f569ea41a88bdc29ed60bbdcac9a23b3fa82a6e94ff07f8e62029513ee52e89c81c1df4cdb5bdafc98ec6ce9298b1c203c964502d6196fe1de53435fed9946084a546113d60260d2b4c3a0874cf20,
0x37799307a040d96635b383a7194d1cdd3eaeb2f8ebb25cde475c82e7cf763a7b4ce4b714d35bb74f3fb267e3be2fcd321684983b820a8521c799032f9440cd67d13965b918cc243ee199f5fade9e8e26cde74810ee239cf8556479d690316b9db5e3bd029cf630823c45b6edc31ba541764beb5be7324a952d6812baa3b9593b70014964e5c386434e1e1d2833cb70cf948458b51568e56e8eb4fdcc7c29c706f4b37d824bcace15c05f0d0166f6ee6678af7fc2dcbf554,
0x16c5787065b073fc3e8e624b7e12a9afc91f9c4e157e4f3c17d25e733574e51cbdc13034e0824e5ced452c9f7dabaf25ec45e09f3864d253852511f09cc48061408842c034b44f0d0f54f4f0083b714a6aff5684a73ed9c8d879625217b59c3c3c287a6ede4a51fa130607cf45a31aa93a11312ca947d67b6c961e6382bb0dc880d451a5465873b19e028dafec293e49a15118eb227c373d29395f6b508b977c51989d06225d36de971eb502be3ee3ce1eae6a2db7c8725,
0x41d5f34b6f4077d914d4c03d3a77848548c118617894cc44b221c0aab6ebe2ee48cd41968d79ab4603eae30b18f5aabb0de34362f8f8d12a803f943d0bffaa4f1efdb2778077ddb6fac4ec8eba4a31ad7338e39d4154cd141d3abd4dac14ca8168290b1f00c9bca1621ca242c2779b3d7e19d00fa75c404b909aa310989783a158ec20de1eb9f0ab57302c60a66dffea690ef57fef500a7401afc1d20d23e1c889ce953bd5e9ac666ae4e098969a52fbb905690e51a9cd,
0x478f8c9c1dff55ed6f11bb5c1566a21f036947706edbeff93b45ab5c9fd5f7d2d571d40269d233fbfc9db2f3c5564afa559b6f20a666189faa520e8859a3abe75c1bf020631ac0d8dc8322005771cbc59e03e9e75d5509e4f1adb1d42173708220da3b8f2b0f878f90cac156ae64ff7e641e4dd6f768d8e970aa3c81f1ee9a1a6ccea8fb247d1a0449559d2eadc54e6a6949ce2f7d276e61058f680003938cab0d1c3f9112ad2ce3b3e047c4d81fce72a64caf7d975ae68,
0x38126f872a6e5fb87549f911fa1094d107ef9d40758c4b7d2a3b9caf142552b17d1c563a41c33ae31d452885f4fff60727487a55b92483e2334526aeeac8978dd7da79d8d555c93d86cb2f610d85be7ec85b7508d9d5f2d29298e2598fe3d91b98c797f3984acf7a87766970802d21a8c7f203c259984f5d1e722bf8dd7658ec592204f534e1ef7ded57d071c6a936f585580e106c351958495423ade86300ea147dd4af75248e9b22309393b9cc2423708412519dc7dd6,
0x6d0f023006459f1463e3ab9faa4e1d5d53c350e6dda98e86e77cd49dad934abff76685ca261324b651cf80897e2ff69f029cf1424f77911d3b8c712638667b42007b7cfbc355c4342caf676b79520d67f8e33fe0f470cf22e0a53fdfe86931d293da77171efe012a335b0060a8cbb89617f31fbecd682f2df879ec9531926e2c3a96fb80484ea05e240fb680eb13a75466ff1923b9e7b33ab3783fc206002e11da21a3d84800f6c33d89c09d4645adb9e2f375842c3396,
0x3305f61c9cd42ad813341c04f9533f54b371e257da7eb99a164fb5a8ee351c24d90d9cebc238da6449c0a59bf95d8df078ff1038611648f44ac00f851368831e28c18bacf2f9d7dd06209cc6ce391addf46dac897d8d7a2a3202de50b3cad8634b803a312d5634766b3d368648be2f69e5d6e8e25d9437de62d3f8da055f28d44fbf1d68b131c804865a23c8b1a173b53e41ecdecf6de191ef81a13cf922f11b0a5bbb3e5ddcce4660e04381377a11cf7f86f54c0072dee,
0x56de7f1ad0a5cef6150a2b8c719524f5b3f69974a3961603140c49ab61a3b9813f9ee39f1fec3070215b13f3b377944698083795880b4b422174909bc484cb251a08d4d3bf4a40a8baedc981a2625b9f20b670817af9eaf41b84ddea449a0bf4b96ba93b820a6e3d80963321bfa526e988f23ed5cb22365399c74319692012529b4c13c05fa8c90d7c8b1fe61bf485212be72743452fb274ad37a9776bf40ab78050fd0013a4cad8b6f34103d93cda449b0b89acf473964,
0x1854353b55b06dbb5291e7595584f78a13a26a34678646676109cae21b061f184949fee51efb8259b253519ae7f38cbd16f4377fa93d140028a7f56e0f6325f1f7b9b9832cda3f7cedad0b0430bbe8e219c10cfdbd49a36048c69e25a78a7f979979e5f8debfbe2d66686ea3a354f1b1c2f59c255dba30d66918731739ade124dff6052f063d2193751370712a622b58754e86a3531ef7763fea1f341dd383e17128d11e8ad7d73ad471fef0ef7cb098c7640ed6149f0de,
0x6168c8c77b3972d6f4fcf7810ce18eb543909da4a9e4e3e23c83ed4ec4ab3b70b3d628faeaea59d6fe27e79be967853ac1f23e95ab86cf41774a89a4156af92b75708fc18179379ccdcdbddb4af2923f1f9070362de23d9d6219bba833ff95d5b5749470dc684e63f3bb0b4c22223c0920f82b062367abad014026f9a129a2946892ed9bf1cad23110244c8968f12392f1adef9c148eddbb25549f77555b3d61ae885eb653d99f98821cf02dfa2cdfa377ad109a91890a,
0x27d910d202cae07183f05fb0d1d375bc2271de47488b4cf9a3096d267458e991e661f4c0884ee499ed914ebcfe1de187b71db14d188c0eba3b8481bfa970100e95d8b0d85c2a1af568c77d2733305b7cb9bb7a30eeb252ffcfbd1c058cf303db404e8ccae29d84939fff84e8ce622b7e17ef4923cf105faea0ead56da10c363a2df60bcdf0e9b624e85560d27232e6a7efed16fe5449a34367b504c9fe4dd23669dcbfcde49fe9ca6ffedce638c4229ca5d6df00a894d68,
0x2b9b9758ee622bc495fdf3406610207b2e05214e2c8421869c168fc4d7bd51a5f54c666c047c1fe16c5aeb76cefc09ef443a2f01871056cf14d773658183efa7e18382a0bbf2a38656ff85f1acc4790960c0f8db92beb3e6d52a0d7feabe87b4765466b80685ca29a71905aaeeb891a7525a731917b4f79746162c09747c119efe74d798b6446d8f6be1a1bbab9f8d508e4c70a8c6add2f9315a80c2b9e5de49f2e3c33ebd24dd132dc4536347432fbc757b1f7489a76f7,
0x557e16c41cd9d65f1099aece16d6d63d0115529e65912532932ac38f6875275a0e9c857b8e8251b82adb66eb2911288e892f674c676c9659a13591db2c2d6771df002f468779d889e2afed06e3b6aa3d8c2f2f3af4eeecc0b50b94e0c281627d9f40a443f17d8055357f2c907f3ad0f18093bb58d6914e52f8ecf324027c3aad9748e3a5327dc6b9d1133bdfcf6f2123ce2dfdb2e26a21181aae5427bfc8f160851dfa27581688321bdb5f8fbd8342b5f8396b315387eb6,
0x2e98f4886c08f6faa7a26023d793570d1e50bb76b11c3c4a6fae59aafab1907208b9ba958b12c060f8f9d41b4ea42e22bfcea7072d8371fccad092fa367e07f92070d49b62addb30f58dd2ed9add5f8e2b83cf78bb211693f4a53684e5654a7c8b0fd00c7e07cc31fbcc79029e711fa84c63d2661c212d77c544488568e1a748eb14b418801f2cc5bdef407e3bbf05541eb574afa37a9fccc68a11128383705fccf4526af72e4a833c25beab9944ba683db09b5a41c4ce2,
0xd5ceca8b91c93643f741aa2b93d765f073f32d797537ea41d70e12267dd8ccf09b23dbc05b1bce0f3e32e42b1e32873e06631729964288e314369b93cf67c795af3a86a76a1bc3f5de7c3d9a27500f5279b967c4bbc0b566011c8b17a67c12fc1734d9f3948643ae7c6b6c57baa2a543f4f4f229bc9828902e4382689664bb76e6fc317b6a7dfecc9f01a99580358d6c5548bd313b34039cfdfa0f64ee6e4b9c5752c3aa0c807adf9fb457090533533fd020fc447368e3,
0x43da9a3e69de27593c47a59b053c5b702fb862ebdeb1bdea7910f0c88cb70e4d8416f93f9ebae162b592de7d329cdabe7e49bf1de81c0b880cbd1b0bf779832cdd58b059d0739ca6a9f336a9c1573a4f19881efae409159b6e29a50a3e3cfe81c2106a46b306548b5bb3971133770074e3ea6547ee69b115a7bf56f0b92d3b81db59fb2cb93528d74ae86ef89d9e0240739e5b3e7e9a3506d46520cba20f0c5d5c2fbb00839ea64c1fcfbc38e8c3243a0cb54974135222b,
0x291fe4f92b2dc36ca1855b409d1e9823c275a68383966d9f57955371dbd42a1412a5d057c3f79d07091a4167f6300b58346bcd0bcfd675db181b6d549a11088b5cefcad5cd4848875e80a736567398ff32b46bdeec919c31b2ad2b470a25d13397ecc0e65fc93f8d11bc7c169c73a596fdb54e1b918bcf1b42587d17073c7a9a98680d68a6709199ddfedb6625d4dd9905638f27f0d27a96c97a9571ac537d1fed3d89f3f144cdec7fc02d461764c15173d974f1b728467,
0x5840f7ba14105721951eac40bdb2f764a518d92fa967394d3714b343e644b974cc822b646747e533d65dc2a11049826eb0ee562da6dc68eca6a7d19c3b88f1d2efb9acb521d5108db619e3f606f3c24b4798ac7cde296d2ff90415e9391f9c5cb82c59f55f477a517fb67775a322cbfcd3b73ba0818c2659d46d0c4caf9b6519e447fcf0e5c18aacfcd8c3c5d6d45cdf5a8ddff4300dc14d96bf403c2c8c9a078570d1032c5913087eae2e52b7ad1308e891235e53f7a01,
0x2d9b266a61fd28b6ea800e62e0818a00ff97117c9738966c7a500026982681c9235e47186d237aafef204bf8e9f7fb9618199fd3efeab8d0b01bfc7092f49daef8f81d28c8ab438f29c2799b2dd5236a34663933aed4f21dad3b3ce4c52bbad3a1292a2fab709b644e27ccc6c1a350ea1efd220fb0f854ea71d7df7e5a268bd7c985c2c613855e36b2ff963a5ba2d1d7582c6c2598f21794f6c0c09ded6daa9c76674f85860e96b346a2472c737fa184ed5f836d154338e,
0x32cf4b1641875c5bd04d573656b5f4333c4e1e694c4e7046ab3853fca7619f4e1936711f7e9eb04524dec18904b3ab762ecc331f9cec00690b76c31430f4c66256a58953bc9f04edccc76b8bc05fd053ecbd4cb00d33aabd3af286c361f33c6565d921c5e0135bfff1922b948bebd3ce57652c15d1007f2445350e9e3869f4b73224419d00fc8b33e28575401bd041bb764aafc5b46c692fabe38bf2c2b8d4d00933255ddeb437ca5ebcbbad41407ade3aa02aab6d2856d,
0x40827267f63b5704243f79a73f3ec1e730d2351658da503f9994f758f5d9bd08e5d28bf789467547b592b6efb7cb4fb68fe3b9f10b62a9b3432e2ff79067df6bcbf305fa564d2953431b41732f2cb8c56bdbed79bcd02e1a45b71c40903036312ad254318e6d04fd1defe8f10728ffccc32307f0bb1916a29078cb59e814a56f0efd05c46c224fcba9c20d8594a3ef32a55ca3a9ae4749e91c315ff545713852e84347d3ec4a11cc61514170b0d23048f9a8b3956ab4365,
0x223e4ce9e9e201c7fedb99b1238652b067441516383aeb0d2b6c44eccc0e00262b8f6052899287402f119f223ecebcb5c186714c08cc7df2859e65908b92f1af7b324716bec4f0cd57710193b1352f7e0e4590154dc79d8791707f15b4335cd68f6c1e2f54ebf3072acda1dd85479945d639b72e1802048c04d1dc098643f950ba2059dd72647f2b7be3a94e589e898468be54133a37b30963c79be1e334b9caa863170b1a271743780d5db3bfb0324ccde608afa26b861,
0x2d9bb905024414383635be9b75e18b15aa30a5613efac98035880ab0337507ac069abbaa093a532f6d1cc41e45262308d287ee87484b3655f97cb0e45aba07b2b27f0f079ee4271734743142f49464f0552494b49a4de171c121b82f1ce15f225faf83b38801d673c1f4a61b55b39dfcd48b24574e3ff71855bbf7abfbb3326b75812258d6dce53f2e5401aee61739adae202db57c2387af7b37871b35037714944aef9afd0c9db63cb917a665e749881181a318c6b2f12,
0x144e61e649326a28e58744bd4edd704a0dd291067f7a4805ba818cf5905db66c199e1a68c4a84f059217c7e9d0fa23a0dfb70b7696761c02d9fa3508126339d27b82d8d900ae89acb29e7623c9ab926c513d848fabc6768a89199eef8d1e04816d95fa73ba3ae65062aa86f3f368c32e8027302a0318cba9bfbb9908bec00c08a998ac9cb1098c78bbf98026bc70547d6fc4ece0251bc7f46369a4f84a6f1cb7c3bfec3076ef6a9ab1500b5b11777e59ae03e5e77ed1ac9,
0x2462f6d700e76dec4ac3a6029a994027e2f3710f79792909b54531a4838c72a74f2a848dbe73be310706961ef7ffa79e7f9aad3662075e1a91e60579521bae0bc043252411691861c48a3c7fc27f6beca5300ba254ca92b8831072fff51219e154200779490fcedb8ba493696db43f064a826773470d99823f996744d248a0b2dfbe63795d0e4a906a4ad35cce6398f16c12618d03da14dae56e69884abc9e166258817eed14a6a85b32e845e53106c9d8780ae0adbdf00,
0xc722af9e8172f5af6f523c1191ad86145b97a79a73b0345e84d0759599ceb08a253201a3622e0d29d88c0bd2e02be82bd2b2b1c5f01b9208c75e34ae9adab5663f8e509524e09076eba4c5015cf7447ff7a7a62ae3f30684e52cc54418b179f52e36bb40a75f46098a5685d8d6ae55f1ec5a9a5f49de0fc4f023bde9811dde3d9cf1e4e3cbe53d3b2371f4d8dfbc8baa2dc4dc0a560d22a0b93564047eda608c6f3926b5ba4e745d5e178fe60286dd23b71791ec4e596f,
0x4556e4fe2bfc19aad94defa27c4d038b88e1b51095a99559429653002a7e7f7b3fe28bb3a7c13d35018bc1acb49065d7e402ee544eb58179d720bf5ed83fc79e82fd1ac7f6355d1049d28d5fb1f5620aeb06180237d13191e99aa627184563f5b98a568783f52748a46ba912a60981a75e642d1f3999ae211d6127aba8b3362fdb552cf8f24e870972dda0ecf51df4fe1a01ff1d8d79bd6af2049ecd6d48a749dc8bb3734cc17fb6bbf23885e7812d795ed36d66f26e33e,
0x19a64c0b2190e6a0b3f703edb35511e4bb6c5895ccd9bc1675abcb8017d6ba1c1c270ada0daa10e3de6114833c458324c80fc7041c4992b40e09d269f3a686137e4e9095e7edda03256b9b292f4b7f08f219709f99a157681930341c9b26cfb2e4cae9dc5eb15a7cc789b2c5a066f681aa7e727f8b2e7ff177a269be08b4cffc2d52222c847b7cc96e1cdb92be59b5bb08e9a2a3feaaa32e9bf484c2c62586c0bf6f5dcfdeaa9aef37b0f7624fce7937965cff0af2b8985
]
private def ws26 : List ℕ := ws26_0 ++ ws26_1 ++ ws26_2

set_option maxHeartbeats 0 in
private theorem ok22 (i:Fin 117) :
    verify 22 em22 ((keys 22)[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:(keys 22).length=117).symm))
      (ws22[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:ws22.length=117).symm))=true:=by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem ok24 (i:Fin 120) :
    verify 24 em24 ((keys 24)[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:(keys 24).length=120).symm))
      (ws24[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:ws24.length=120).symm))=true:=by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem ok26a (i:Fin 113) :
    verify 26 em26 ((keys 26)[i.1]'(Nat.lt_of_lt_of_eq (Nat.lt_trans i.2 (by decide:113 < 225)) (by decide +kernel:(keys 26).length=225).symm))
      (ws26[i.1]'(Nat.lt_of_lt_of_eq (Nat.lt_trans i.2 (by decide:113 < 225)) (by decide +kernel:ws26.length=225).symm))=true:=by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem ok26b (i:Fin 112) :
    verify 26 em26 ((keys 26)[i.1+113]'(Nat.lt_of_lt_of_eq (by omega:i.1+113 < 225) (by decide +kernel:(keys 26).length=225).symm))
      (ws26[i.1+113]'(Nat.lt_of_lt_of_eq (by omega:i.1+113 < 225) (by decide +kernel:ws26.length=225).symm))=true:=by
  fin_cases i <;> decide +kernel

private theorem ok26 (i:Fin 225) :
    verify 26 em26 ((keys 26)[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:(keys 26).length=225).symm))
      (ws26[i.1]'(Nat.lt_of_lt_of_eq i.2 (by decide +kernel:ws26.length=225).symm))=true:=by
  by_cases h:i.1 < 113
  · exact ok26a ⟨i.1,h⟩
  · have:=ok26b ⟨i.1-113,by omega⟩
    simpa [Nat.sub_add_cancel (Nat.le_of_not_lt h)] using this

end SmallishVerifier
end BHP

theorem AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_case2Proof:OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1.H2:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1.H2]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ cut
  have member:=hs.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  obtain rfl | rfl | rfl:n=22∨n=24∨n=26:=by omega
  · obtain ⟨v,hv,rfl⟩:=BHP.SmallishVerifier.smallish_key (by decide) ⟨hb,ht,u,v,w,x,y,z⟩ hh hs
    exact BHP.SmallishVerifier.all_realize 22 _ (by decide +kernel) 117 _ (by decide +kernel) (by decide +kernel) BHP.SmallishVerifier.ok22 hv
  · obtain ⟨v,hv,rfl⟩:=BHP.SmallishVerifier.smallish_key (by decide) ⟨hb,ht,u,v,w,x,y,z⟩ hh hs
    exact BHP.SmallishVerifier.all_realize 24 _ (by decide +kernel) 120 _ (by decide +kernel) (by decide +kernel) BHP.SmallishVerifier.ok24 hv
  · obtain ⟨v,hv,rfl⟩:=BHP.SmallishVerifier.smallish_key (by decide) ⟨hb,ht,u,v,w,x,y,z⟩ hh hs
    exact BHP.SmallishVerifier.all_realize 26 _ (by decide +kernel) 225 _ (by decide +kernel) (by decide +kernel) BHP.SmallishVerifier.ok26 hv

end OMACombCase2


theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1.H2 :=
  OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1.main OMACombCase1.AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_case1Proof OMACombCase2.AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_case2Proof
