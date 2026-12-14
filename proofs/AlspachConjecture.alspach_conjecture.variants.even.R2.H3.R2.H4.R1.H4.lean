import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/AlspachConjecture.alspach_conjecture.R1.H3.R1.H4.R1.H4.lean (via LTS Wiki)
-- This step has word for word the same statement as step AlspachConjecture.alspach_conjecture.R1.H3.R1.H4.R1.H4,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

abbrev Fs:=Finset
abbrev Zm:=ZMod
abbrev Ms:=Multiset
namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
def H1 : Prop:=
  let realizes:=fun (k : ℕ) (m : Ms ℕ) =>
      (Odd k->∃ C : Ms (Cycle (completeGraph (Fin k))),IsCycleDecomposition _ C /\ lengths C = m) /\
      (Even k->∀ I : (completeGraph (Fin k)).Subgraph,I.IsPerfectMatching->
        ∃ C : Ms (Cycle (completeGraph (Fin k) \ I.spanningCoe)),IsCycleDecomposition _ C /\ lengths C = m)
    ∀ (k : ℕ),15 ≤ k->∀ r : Ms ℕ,(r.filter (5 < ·)).card ≤ 2->realizes k (3 ::ₘ 3 ::ₘ 4 ::ₘ r)->realizes k (5 ::ₘ 5 ::ₘ r)
def H2 : Prop:=
  ∀ (n : ℕ),15 ≤ n->
    let realizes:=fun (k : ℕ) (m : Ms ℕ) =>
      (Odd k->∃ C : Ms (Cycle (completeGraph (Fin k))),IsCycleDecomposition _ C /\ lengths C = m) /\
      (Even k->∀ I : (completeGraph (Fin k)).Subgraph,I.IsPerfectMatching->
        ∃ C : Ms (Cycle (completeGraph (Fin k) \ I.spanningCoe)),IsCycleDecomposition _ C /\ lengths C = m)
    (∀ (k : ℕ),15 ≤ k->∀ r : Ms ℕ,(r.filter (5 < ·)).card ≤ 2->realizes k (3 ::ₘ 3 ::ₘ 4 ::ₘ r)->realizes k (5 ::ₘ 5 ::ₘ r))->
    let holds:=fun k : ℕ => ∀ m : Ms ℕ,(∀ x ∈ m,3 ≤ x /\ x ≤ k)->
      m.sum = (if Odd k then k.choose 2 else k.choose 2 - k / 2)->realizes k m
    holds (n - 1)->holds (n - 2)->holds (n - 3)->
    ∀ a : Ms ℕ,(∀ x ∈ a,3 ≤ x /\ x ≤ n)->
      a.sum = (if Odd n then n.choose 2 else n.choose 2 - n / 2)->a.count n ≤ 1->
      ((a.filter (fun x => 6 ≤ x /\ x < n)).card ≤ 1 /\
       (3 ≤ a.count 5->2 * a.count 4 + 6 ≤ n) /\
       (2 ≤ a.count 5->3 * a.count 3 + 10 ≤ n) /\
       (1 ≤ a.count 4->1 ≤ a.count 5->3 * a.count 3 + 9 ≤ n) /\
       (1 ≤ a.count 4->∀ x : ℕ,n ≤ x + 2->x < n->a.count x = 0) /\
       (1 ≤ a.count 5->∀ x : ℕ,n ≤ x + 4->x < n->a.count x = 0))->
      (a.count n = 1 /\ ((Odd n /\ (3*n-11)/2 ≤ a.count 5) \/ (Even n /\ 2*n-9 ≤ a.count 5)))->realizes n a
theorem main : H1->H2->OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1.H4:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1.H4]
  intro trade transfer n hn
  exact transfer n hn trade
end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1
namespace OMAOuterCase1
namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
def H1 : Prop:=
  let W:=Fin 15
    let closed:=fun (m : ℕ) (L : List (W × W)) => ∀ h : W->W,
      let E : Ms (Sym2 W):=(L.map (fun p => s(p.1,p.2)) : Ms _).map (Sym2.map h)
      E.Nodup /\ (∀ e ∈ E,¬e.IsDiag)->∀ {k : ℕ} (f : W ↪ Fin k),
      let F:=Ms (Cycle (completeGraph (Fin k)))
      let cov:=fun P : F => P.bind fun c => (c.edges : Ms (Sym2 (Fin k)))
      let full:=(completeGraph (Fin k)).edgeFinset.val
      ∀ (P : F) (M : Ms (Sym2 (Fin k))),
      (M = 0 \/ ∃ g : Fin k->Fin k,Function.Involutive g /\ (∀ a,g a ≠ a) /\
        ∀ a b,M.count s(a,b) = if g a = b then 1 else 0)->
      (cov P + M) + E.map (Sym2.map f) = full->
      ∃ Q : F,cov Q + M = full /\ Q.map SimpleGraph.Cycle.length = Multiset.replicate m 5 + P.map SimpleGraph.Cycle.length
    (closed 2 [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4),(5,6),(5,8),(6,7),(7,8)] /\ closed 2 [(0,1),(0,2),(0,6),(0,8),(1,2),(3,4),(3,5),(4,5),(6,7),(7,8)] /\ closed 3 [(0,1),(0,2),(0,3),(0,12),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11),(11,12)] /\ closed 3 [(0,1),(0,2),(0,6),(0,12),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9),(10,11),(11,12)])->
    let realizes:=fun (k : ℕ) (m : Ms ℕ) =>
      (Odd k->∃ C : Ms (Cycle (completeGraph (Fin k))),IsCycleDecomposition _ C /\ lengths C = m) /\
      (Even k->∀ I : (completeGraph (Fin k)).Subgraph,I.IsPerfectMatching->
        ∃ C : Ms (Cycle (completeGraph (Fin k) \ I.spanningCoe)),IsCycleDecomposition _ C /\ lengths C = m)
    ∀ (k : ℕ),15 ≤ k->∀ r : Ms ℕ,(r.filter (5 < ·)).card ≤ 2->realizes k (3 ::ₘ 3 ::ₘ 4 ::ₘ r)->realizes k (5 ::ₘ 5 ::ₘ r)
def H2 : Prop:=
  let W:=Fin 15
    let closed:=fun (m : ℕ) (L : List (W × W)) => ∀ h : W->W,
      let E : Ms (Sym2 W):=(L.map (fun p => s(p.1,p.2)) : Ms _).map (Sym2.map h)
      E.Nodup /\ (∀ e ∈ E,¬e.IsDiag)->∀ {k : ℕ} (f : W ↪ Fin k),
      let F:=Ms (Cycle (completeGraph (Fin k)))
      let cov:=fun P : F => P.bind fun c => (c.edges : Ms (Sym2 (Fin k)))
      let full:=(completeGraph (Fin k)).edgeFinset.val
      ∀ (P : F) (M : Ms (Sym2 (Fin k))),
      (M = 0 \/ ∃ g : Fin k->Fin k,Function.Involutive g /\ (∀ a,g a ≠ a) /\
        ∀ a b,M.count s(a,b) = if g a = b then 1 else 0)->
      (cov P + M) + E.map (Sym2.map f) = full->
      ∃ Q : F,cov Q + M = full /\ Q.map SimpleGraph.Cycle.length = Multiset.replicate m 5 + P.map SimpleGraph.Cycle.length
    closed 2 [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4),(5,6),(5,8),(6,7),(7,8)] /\ closed 2 [(0,1),(0,2),(0,6),(0,8),(1,2),(3,4),(3,5),(4,5),(6,7),(7,8)]
def H3 : Prop:=
  let W:=Fin 15
    let closed:=fun (m : ℕ) (L : List (W × W)) => ∀ h : W->W,
      let E : Ms (Sym2 W):=(L.map (fun p => s(p.1,p.2)) : Ms _).map (Sym2.map h)
      E.Nodup /\ (∀ e ∈ E,¬e.IsDiag)->∀ {k : ℕ} (f : W ↪ Fin k),
      let F:=Ms (Cycle (completeGraph (Fin k)))
      let cov:=fun P : F => P.bind fun c => (c.edges : Ms (Sym2 (Fin k)))
      let full:=(completeGraph (Fin k)).edgeFinset.val
      ∀ (P : F) (M : Ms (Sym2 (Fin k))),
      (M = 0 \/ ∃ g : Fin k->Fin k,Function.Involutive g /\ (∀ a,g a ≠ a) /\
        ∀ a b,M.count s(a,b) = if g a = b then 1 else 0)->
      (cov P + M) + E.map (Sym2.map f) = full->
      ∃ Q : F,cov Q + M = full /\ Q.map SimpleGraph.Cycle.length = Multiset.replicate m 5 + P.map SimpleGraph.Cycle.length
    closed 3 [(0,1),(0,2),(0,3),(0,12),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11),(11,12)]
def H4 : Prop:=
  let W:=Fin 15
    let closed:=fun (m : ℕ) (L : List (W × W)) => ∀ h : W->W,
      let E : Ms (Sym2 W):=(L.map (fun p => s(p.1,p.2)) : Ms _).map (Sym2.map h)
      E.Nodup /\ (∀ e ∈ E,¬e.IsDiag)->∀ {k : ℕ} (f : W ↪ Fin k),
      let F:=Ms (Cycle (completeGraph (Fin k)))
      let cov:=fun P : F => P.bind fun c => (c.edges : Ms (Sym2 (Fin k)))
      let full:=(completeGraph (Fin k)).edgeFinset.val
      ∀ (P : F) (M : Ms (Sym2 (Fin k))),
      (M = 0 \/ ∃ g : Fin k->Fin k,Function.Involutive g /\ (∀ a,g a ≠ a) /\
        ∀ a b,M.count s(a,b) = if g a = b then 1 else 0)->
      (cov P + M) + E.map (Sym2.map f) = full->
      ∃ Q : F,cov Q + M = full /\ Q.map SimpleGraph.Cycle.length = Multiset.replicate m 5 + P.map SimpleGraph.Cycle.length
    closed 3 [(0,1),(0,2),(0,6),(0,12),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9),(10,11),(11,12)]
theorem main : H1->H2->H3->H4->OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.H1:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.H1]
  intro transfer meets tt tq
  exact transfer ⟨meets.1,meets.2,tt,tq⟩
end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1
namespace OMACombCase1
section
namespace OMA.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*}
def route (a : V) : List V->V->Ms (Sym2 V)
  | [],b => {s(a,b)}
  | x :: xs,b => s(a,x) ::ₘ route x xs b
theorem aJ (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c:=by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route,ih]
theorem bl (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a:=by
  induction xs generalizing a b with
  | nil => simp [route,Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons,aJ,ih,route,route,add_comm,singleton_add]
    congr 1
    exact Sym2.eq_swap
theorem bS (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])):=by
  cases xs <;> rfl
theorem aM (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Ms (Sym2 V)) =
      route a xs b:=by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [bS]; exact congrArg (s(a,x) ::ₘ ·) (ih x)
theorem aG [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V,(u :: xs).Nodup /\ 2 ≤ xs.length /\
      C.length = xs.length + 1 /\ (C.edges : Ms (Sym2 V)) = route u xs u /\
      ∀ x,x ∈ u :: xs ↔ x ∈ C.walk.support:=by
  let p:=C.walk.rotate u hu
  have h:=C.isCycle.rotate hu
  change p.IsCycle at h
  let xs:=p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]):=by
    rw [← p.cons_tail_support,← p.support_tail_of_not_nil h.not_nil,← p.tail.dropLast_support_concat]
  have hn:=h.nodup_dropLast_support
  rw [eqs,← List.cons_append,List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1:=by
    have e:=p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p,Nat.add_assoc] using e.symm
  have h3:=C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs,hn,by omega,hl,?_,?_⟩
  · change (C.walk.edges : Ms (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Ms (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support,eqs,List.tail_cons,aM]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs,or_comm]
end OMA.AlspachSwitch
end
section
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V : Type*} [DecidableEq V]
def Outside (u v x : V) : Prop:=x ≠ u /\ x ≠ v
instance (u v x : V) : Decidable (Outside u v x):=inferInstanceAs (Decidable (_ /\ _))
structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V->Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a /\ Outside u v b) \/
    ((a = u \/ a = v) /\ (b = u \/ b = v)))->f s(a,b) = s(a,b)
  flip (a x : V) : (a = u \/ a = v)->Outside u v x->
    x ∈ S->f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u \/ a = v)->Outside u v x->
    x ∉ S->f s(a,x) = s(a,x)
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open SimpleGraph
open Multiset
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*):=Ms (Cycle (completeGraph V))
def covered (P : Family V) : Ms (Sym2 V):=
  P.bind fun C => (C.edges : Ms (Sym2 V))
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev ae (V : Type*) [Fintype V] [DecidableEq V] : Ms (Sym2 V):=
  (completeGraph V).edgeFinset.val
theorem aq (a b : V) :
    (ae V).count s(a,b) = if a = b then 0 else 1:=by
  by_cases h : a = b
  · simp [ae,h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)
end OMA.AlspachSwitch
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
end BHP
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
end BHP
end
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
def af (M : Ms (Sym2 V)) : Prop:=
  M = 0 \/ ∃ mate : V->V,Function.Involutive mate /\ (∀ a,mate a ≠ a) /\
    ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0
end BHP
end
section
namespace OMA.AlspachSwitch
open Multiset
theorem bw {V W : Type*} (f : V->W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b):=by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route,ih]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
end OMA.AlspachSwitch
end
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
end BHP
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
end BHP
end
section
namespace BHP.FiveGame
open Multiset SimpleGraph OMA.AlspachSwitch
abbrev W:=Fin 15
abbrev Pairs:=List (W × W)
def ed (p : W × W) : Sym2 W:=s(p.1,p.2)
def graph (L : Pairs) : Ms (Sym2 W):=↑(L.map ed)
def ord (a b : W) : W × W:=if a ≤ b then (a,b) else (b,a)
theorem ed_ord (a b : W) : ed (ord a b) = s(a,b):=by
  rw [ord]; split <;> first | rfl | exact Sym2.eq_swap
def al (a : W) : List W->W->Pairs
  | [],b => [ord a b]
  | x::xs,b => ord a x :: al x xs b
theorem bn (a b : W) (xs : List W) : graph (al a xs b) = route a xs b:=by
  induction xs generalizing a with
  | nil => simp [graph,al,route,ed_ord]
  | cons x xs ih =>
    change ed (ord a x) ::ₘ graph (al x xs b) = _
    rw [ed_ord,ih,route]
structure Five where
  root : W
  tail : List W
def Wins (m : ℕ) (E : Ms (Sym2 W)):=∀ {n : ℕ} (f : W ↪ Fin n)
    (P : Family (Fin n)) (M : Ms (Sym2 (Fin n))),af M->
    (covered P + M) + E.map (Sym2.map f) = ae (Fin n)->
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length
inductive Plan where
  | finish (words : List Five)
  | switch (a b w : W) (next : W->Plan)
end BHP.FiveGame
end
section
namespace OMA.AlspachSwitch
theorem cp {n k : ℕ} (front : List (Fin n)) (nodup : front.Nodup)
    (S : Fs (Fin n)) (sub : front.toFinset ⊆ S) (small : S.card ≤ k) (kn : k ≤ n) :
    ∃ f : Fin k ↪ Fin n,(∀ (i : ℕ) (hi : i < front.length),
      ∃ h : i < k,f ⟨i,h⟩ = front[i]) /\ ∀ x ∈ S,x ∈ Set.range f:=by
  classical
  obtain ⟨U,hSU,_,hk⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ S) small
    (by simpa using kn)
  let rem:=U \ front.toFinset
  let names:=front ++ rem.toList
  have subU : front.toFinset ⊆ U:=sub.trans hSU
  have nr : names.Nodup:=by
    rw [List.nodup_append]
    refine ⟨nodup,rem.nodup_toList,?_⟩
    intro x hx y hy e
    subst y
    exact (Finset.mem_sdiff.mp ((Finset.mem_toList).mp hy)).2 (List.mem_toFinset.mpr hx)
  have len : names.length = k:=by
    simp only [names,List.length_append,Finset.length_toList,rem,
      Finset.card_sdiff_of_subset subU,List.toFinset_card_of_nodup nodup,hk]
    have hle:=Finset.card_le_card subU
    rw [List.toFinset_card_of_nodup nodup,hk] at hle
    omega
  let f : Fin k ↪ Fin n:=
    ⟨fun i => names.get (i.cast len.symm),fun i j h => Fin.ext (congrArg (fun t : Fin names.length => t.val) (nr.injective_get h))⟩
  refine ⟨f,?_,?_⟩
  · intro i hi
    have hi' : i < k:=by rw [← len]; exact Nat.lt_of_lt_of_le hi (by simp [names])
    exact ⟨hi',by simp [f,names,List.getElem_append_left hi]⟩
  · intro x hx
    have mem : x ∈ names:=by
      by_cases h : x ∈ front
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨hSU hx,by simpa using h⟩))
    obtain ⟨i,hi,e⟩:=List.getElem_of_mem mem
    exact ⟨⟨i,by omega⟩,e⟩
end OMA.AlspachSwitch
end
section
namespace BHP.FiveGame
open SimpleGraph Multiset OMA.AlspachSwitch
def Simple (E : Ms (Sym2 W)):=E.Nodup /\ ∀ e ∈ E,¬e.IsDiag
def rename (E : Ms (Sym2 W)) (f : W->W):=E.map (Sym2.map f)
def Closed (m : ℕ) (L : Pairs):=∀ f : W->W,Simple (rename (graph L) f)->Wins m (rename (graph L) f)
abbrev Cert (m : ℕ):={L : Pairs // Closed m L}
theorem run {m n} (hn : 15 ≤ n) (c : Cert m) (g : W->Fin n) (P : Family (Fin n))
    (M : Ms (Sym2 (Fin n))) (hm : af M)
    (full : (covered P + M) + (graph c.val).map (Sym2.map g) = ae (Fin n)) :
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length:=by
  classical
  let S:=Finset.univ.image g
  obtain ⟨f,_,hit⟩:=cp [] List.nodup_nil S (by simp)
    (show S.card ≤ 15 by simpa [S] using Finset.card_image_le (s:=Finset.univ) (f:=g)) hn
  let h:=Function.invFun f ∘ g
  have factor : g = f ∘ h:=by
    funext x
    exact (Function.invFun_eq (hit (g x) (Finset.mem_image_of_mem _ (Finset.mem_univ x)))).symm
  have rep : (graph c.val).map (Sym2.map g) = (rename (graph c.val) h).map (Sym2.map f):=by
    rw [factor,rename,Multiset.map_map]; simp only [Function.comp_def,Sym2.map_map]
  rw [rep] at full
  have sub : (rename (graph c.val) h).map (Sym2.map f) ≤ ae (Fin n):=full ▸ Multiset.le_add_left ..
  apply c.property h _ f P M hm full
  refine ⟨(nodup_of_le sub (completeGraph (Fin n)).edgeFinset.nodup).of_map _,?_⟩
  intro e he d
  have mem:=Multiset.mem_of_le sub (Multiset.mem_map_of_mem (Sym2.map f) he)
  exact (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp mem) d.map
end BHP.FiveGame
end
section
namespace BHP.TriangleOutside
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
def cu (U : Fs V) : Sym2 V->Prop:=
  Sym2.lift ⟨fun a b => a ∈ U /\ b ∈ U,fun _ _ => propext and_comm⟩
instance (U : Fs V) (e : Sym2 V) : Decidable (cu U e):=
  Sym2.rec (fun a b => inferInstanceAs (Decidable (a ∈ U /\ b ∈ U))) (by intros; apply Subsingleton.elim) e
def aR (U : Fs V) (E : Ms (Sym2 V)):=(E.filter (cu U)).card
theorem dA (U : Fs V) (b : V) (hb : b ∉ U) (xs : List V) (a : V) :
    aR U (route a xs b) +
      (if a ∉ U /\ ∃ x ∈ xs,x ∈ U then 1 else 0) ≤ (xs.filter (· ∈ U)).length:=by
  classical
  have edge (p q : V) : cu U s(p,q) ↔ p ∈ U /\ q ∈ U:=Iff.rfl
  induction xs generalizing a with
  | nil => simp [aR,route,edge,hb]
  | cons x xs ih =>
    have next:=ih x
    by_cases ha : a ∈ U <;> by_cases hx : x ∈ U <;>
      by_cases tail : ∃ t ∈ xs,t ∈ U <;>
      simp [aR,route,edge,ha,hx,tail] at next ⊢ <;> omega
theorem cT (U : Fs V) (C : SimpleGraph.Cycle (completeGraph V))
    {a b : V} (ha : a ∉ U) (ca : a ∈ C.walk.support) (hb : b ∈ U) (cb : b ∈ C.walk.support) :
    aR U C.edges < U.card:=by
  classical
  obtain ⟨xs,nd,_,_,he,hm⟩:=aG C a ca
  have bx : b ∈ xs:=(List.mem_cons.mp ((hm b).mpr cb)).resolve_left (fun eq => ha (eq ▸ hb))
  have cnt:=dA U a ha xs a
  rw [if_pos ⟨ha,b,bx,hb⟩] at cnt
  have hn:=((List.nodup_cons.mp nd).2.filter (fun x => decide (x ∈ U)))
  have lim : (xs.filter (· ∈ U)).toFinset ⊆ U:=by simp [Finset.subset_iff]
  have card:=Finset.card_le_card lim
  rw [List.toFinset_card_of_nodup hn] at card
  rw [he]
  omega
end BHP.TriangleOutside
end
section
namespace BHP.TriangleOutside
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] in
theorem cQ (U : Fs V) {M : Ms (Sym2 V)}
    (ok : af M) : 2 * aR U M ≤ U.card:=by
  classical
  rcases ok with rfl|⟨mate,_,free,edge⟩
  · simp [aR]
  let E:=(M.filter (cu U)).toFinset
  have mk (e : E) : ∃ a b : V,e.val = s(a,b):=by
    induction e.val using Sym2.ind with
    | h a b => exact ⟨a,b,rfl⟩
  choose a b pair using mk
  have facts (e : E) : a e ∈ U /\ b e ∈ U /\ a e ≠ b e /\ mate (a e) = b e /\ mate (b e) = a e:=by
    have h:=e.property
    change e.val ∈ (M.filter (cu U)).toFinset at h
    rw [pair,mem_toFinset,mem_filter] at h
    change _ /\ (a e ∈ U /\ b e ∈ U) at h
    have hc:=count_pos.mpr h.1
    have hc':=hc
    rw [edge] at hc
    rw [Sym2.eq_swap,edge] at hc'
    split at hc <;> split at hc' <;> grind
  let pick (p : E × Bool) : U:=if p.2 then ⟨a p.1,(facts p.1).1⟩ else ⟨b p.1,(facts p.1).2.1⟩
  have inj : Function.Injective pick:=by
    rintro ⟨e,i⟩ ⟨d,j⟩ h
    have v:=congrArg Subtype.val h
    have he:=facts e
    have hd:=facts d
    have eq : e = d:=by
      apply Subtype.ext
      rw [pair,pair]
      cases i <;> cases j <;> simp [pick] at v <;> simp <;> grind
    subst d
    have ne : a e ≠ b e:=(facts e).2.2.1
    cases i <;> cases j
    · rfl
    · exact (ne v.symm).elim
    · exact (ne v).elim
    · rfl
  have bound:=Fintype.card_le_of_injective pick inj
  have nd : M.Nodup:=nodup_iff_count_le_one.mpr (fun e => by
    induction e using Sym2.ind with
    | h a b => rw [edge]; split <;> decide)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at bound
  dsimp only [E] at bound
  rw [Nat.mul_comm,Multiset.toFinset_card_of_nodup (nd.filter _)] at bound
  exact bound
end BHP.TriangleOutside
end
section
namespace BHP.TriangleOutside
open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] in
theorem du (C : SimpleGraph.Cycle (completeGraph V)) :
    C.walk.support.toFinset.card = C.length:=by
  obtain ⟨L,nd,_,len,_,mem⟩:=aG C C.base C.walk.start_mem_support
  rw [show C.walk.support.toFinset = (C.base :: L).toFinset by ext x; simpa using (mem x).symm,
    List.toFinset_card_of_nodup nd,len,List.length_cons]
end BHP.TriangleOutside
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
end BHP
end
section
namespace BHP.TriangleDetach
open Multiset SimpleGraph OMA.AlspachSwitch
end BHP.TriangleDetach
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
theorem bT (A : SimpleGraph.Cycle (completeGraph V)) (u : V) (hu : u ∈ A.walk.support)
    (lA : A.length = 3) : ∃ a b,[u,a,b].Nodup /\ (A.edges : Ms (Sym2 V)) = route u [a,b] u /\
      ∀ t,t ∈ [u,a,b] ↔ t ∈ A.walk.support:=by
  obtain ⟨L,nd,_,l,ed,mem⟩:=aG A u hu
  obtain ⟨a,b,rfl⟩ : ∃ a b,L = [a,b]:=⟨_,_,List.eq_getElem_of_length_eq_two L (by omega)⟩
  exact ⟨a,b,nd,ed,mem⟩
end BHP
end
section
namespace BHP.PentagonPatterns
open Multiset SimpleGraph OMA.AlspachSwitch FiveGame
def ax (a b c : W):=al a [b,c] a
def br (a b c d : W):=al a [b,c,d] a
def cI (a b c d e : W):=al a [b,c,d,e] a
def meetTT:=ax 0 1 2 ++ ax 0 3 4 ++ br 5 6 7 8
def meetTQ:=ax 0 1 2 ++ ax 3 4 5 ++ br 0 6 7 8
def bridgeTT:=ax 0 1 2 ++ ax 3 4 5 ++ br 6 7 8 9 ++ cI 0 3 10 11 12
def bridgeTQ:=ax 0 1 2 ++ ax 3 4 5 ++ br 6 7 8 9 ++ cI 0 6 10 11 12
structure Certificates : Prop where
  tt : Closed 2 meetTT
  tq : Closed 2 meetTQ
  ttf : Closed 3 bridgeTT
  tqf : Closed 3 bridgeTQ
theorem read3 {V : Type*} [DecidableEq V] (A : SimpleGraph.Cycle (completeGraph V)) (u : V)
    (hu : u ∈ A.walk.support) (len : A.length = 3) :
    ∃ a b,(A.edges : Ms (Sym2 V)) = route u [a,b] u:=by
  obtain ⟨a,b,_,ed,_⟩:=bT A u hu len
  exact ⟨a,b,ed⟩
theorem read4 {V : Type*} [DecidableEq V] (A : SimpleGraph.Cycle (completeGraph V)) (u : V)
    (hu : u ∈ A.walk.support) (len : A.length = 4) :
    ∃ a b c,(A.edges : Ms (Sym2 V)) = route u [a,b,c] u:=by
  obtain ⟨L,_,_,l,ed,_⟩:=aG A u hu
  have size : L.length = 3:=by omega
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c,L=[a,b,c]:=by
    refine ⟨L[0],L[1],L[2],List.ext_getElem (by simpa) ?_⟩
    intro i h _
    have hi : i < 3:=by omega
    interval_cases i <;> rfl
  exact ⟨a,b,c,ed⟩
theorem dk {V : Type*} [DecidableEq V] (A : SimpleGraph.Cycle (completeGraph V))
    (u v : V) (huv : s(u,v) ∈ A.edges) (len : A.length = 5) :
    ∃ a b c,(A.edges : Ms (Sym2 V)) = route u [v,a,b,c] u:=by
  obtain ⟨L,nd,_,l,ed,_⟩:=aG A u (A.walk.fst_mem_support_of_mem_edges huv)
  have size : L.length = 4:=by omega
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d,L=[a,b,c,d]:=by
    refine ⟨L[0],L[1],L[2],L[3],List.ext_getElem (by simpa) ?_⟩
    intro i h _
    have hi : i < 4:=by omega
    interval_cases i <;> rfl
  change s(u,v) ∈ (A.edges : Ms (Sym2 V)) at huv
  rw [ed] at huv
  simp only [route,mem_cons,mem_singleton,Sym2.eq_iff] at huv
  obtain rfl|rfl : v = a \/ v = d:=by simp [List.nodup_cons] at nd; grind
  · exact ⟨b,c,d,ed⟩
  · exact ⟨c,b,a,ed.trans (bl u u [v,c,b,a])⟩
theorem cz (A B : Pairs) : graph (A++B) = graph A + graph B:=by simp [graph]
theorem mergeTT (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w : Fin n) (aRoot : w ∈ A.walk.support) (bRoot : w ∈ B.walk.support)
    (M : Ms (Sym2 (Fin n))) (hm : af M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = ae (Fin n)) :
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + P.map SimpleGraph.Cycle.length:=by
  obtain ⟨a,b,eA⟩:=read3 A w aRoot lA
  obtain ⟨c,d,eB⟩:=read3 B w bRoot lB
  obtain ⟨e,f,i,eC⟩:=read4 C C.base C.walk.start_mem_support lC
  let g : W->Fin n:=![w,a,b,c,d,C.base,e,f,i,w,w,w,w,w,w]
  apply FiveGame.run hn (⟨meetTT,cert.tt⟩ : Cert 2) g P M hm
  change (covered P + M) + (graph meetTT).map (Sym2.map g) = _
  simp only [meetTT,ax,br,cz,bn,Multiset.map_add,bw]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC] at full
  change _ + (route w [a,b] w + route w [c,d] w + route C.base [e,f,i] C.base) = _
  convert full using 1
  ac_rfl
theorem mergeTQ (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w : Fin n) (aRoot : w ∈ A.walk.support) (cRoot : w ∈ C.walk.support)
    (M : Ms (Sym2 (Fin n))) (hm : af M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = ae (Fin n)) :
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + P.map SimpleGraph.Cycle.length:=by
  obtain ⟨a,b,eA⟩:=read3 A w aRoot lA
  obtain ⟨c,d,eB⟩:=read3 B B.base B.walk.start_mem_support lB
  obtain ⟨e,f,i,eC⟩:=read4 C w cRoot lC
  let g : W->Fin n:=![w,a,b,B.base,c,d,e,f,i,w,w,w,w,w,w]
  apply FiveGame.run hn (⟨meetTQ,cert.tq⟩ : Cert 2) g P M hm
  change (covered P + M) + (graph meetTQ).map (Sym2.map g) = _
  simp only [meetTQ,ax,br,cz,bn,Multiset.map_add,bw]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC] at full
  change _ + (route w [a,b] w + route B.base [c,d] B.base + route w [e,f,i] w) = _
  convert full using 1
  ac_rfl
theorem dH (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w z : Fin n) (aRoot : w ∈ A.walk.support) (bRoot : z ∈ B.walk.support) (de : s(w,z) ∈ D.edges) (lD : D.length = 5)
    (M : Ms (Sym2 (Fin n))) (hm : af M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) + M = ae (Fin n)) :
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate 3 5 + P.map SimpleGraph.Cycle.length:=by
  obtain ⟨a,b,eA⟩:=read3 A w aRoot lA
  obtain ⟨c,d,eB⟩:=read3 B z bRoot lB
  obtain ⟨e,f,i,eC⟩:=read4 C C.base C.walk.start_mem_support lC
  obtain ⟨j,k,l,eD⟩:=dk D w z de lD
  let g : W->Fin n:=![w,a,b,z,c,d,C.base,e,f,i,j,k,l,w,w]
  apply FiveGame.run hn (⟨bridgeTT,cert.ttf⟩ : Cert 3) g P M hm
  change (covered P + M) + (graph bridgeTT).map (Sym2.map g) = _
  simp only [bridgeTT,ax,br,cI,cz,bn,Multiset.map_add,bw]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC,eD] at full
  change _ + (route w [a,b] w + route z [c,d] z + route C.base [e,f,i] C.base + route w [z,j,k,l] w) = _
  convert full using 1
  ac_rfl
theorem dI (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w z : Fin n) (aRoot : w ∈ A.walk.support) (cRoot : z ∈ C.walk.support) (de : s(w,z) ∈ D.edges) (lD : D.length = 5)
    (M : Ms (Sym2 (Fin n))) (hm : af M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) + M = ae (Fin n)) :
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate 3 5 + P.map SimpleGraph.Cycle.length:=by
  obtain ⟨a,b,eA⟩:=read3 A w aRoot lA
  obtain ⟨c,d,eB⟩:=read3 B B.base B.walk.start_mem_support lB
  obtain ⟨e,f,i,eC⟩:=read4 C z cRoot lC
  obtain ⟨j,k,l,eD⟩:=dk D w z de lD
  let g : W->Fin n:=![w,a,b,B.base,c,d,z,e,f,i,j,k,l,w,w]
  apply FiveGame.run hn (⟨bridgeTQ,cert.tqf⟩ : Cert 3) g P M hm
  change (covered P + M) + (graph bridgeTQ).map (Sym2.map g) = _
  simp only [bridgeTQ,ax,br,cI,cz,bn,Multiset.map_add,bw]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC,eD] at full
  change _ + (route w [a,b] w + route B.base [c,d] B.base + route z [e,f,i] z + route w [z,j,k,l] w) = _
  convert full using 1
  ac_rfl
end BHP.PentagonPatterns
end
section
namespace BHP.PentagonBridge
open Multiset SimpleGraph OMA.AlspachSwitch TriangleOutside
theorem cU {V : Type*} [DecidableEq V] (U : Fs V)
    (C : SimpleGraph.Cycle (completeGraph V)) : aR U C.edges ≤ U.card:=by
  by_cases inside : ∀ a ∈ C.walk.support,a ∈ U
  · have sub : C.walk.support.toFinset ⊆ U:=fun _ ha => inside _ (List.mem_toFinset.mp ha)
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((show (C.edges : Ms (Sym2 V)).card = C.walk.support.toFinset.card from
        C.walk.length_edges.trans (du C).symm).le.trans (Finset.card_le_card sub))
  · push Not at inside
    obtain ⟨a,ca,oa⟩:=inside
    by_cases meet : ∃ b ∈ U,b ∈ C.walk.support
    · obtain ⟨b,hb,cb⟩:=meet
      exact (cT U C oa ca hb cb).le
    · have zero : aR U C.edges = 0:=by
        by_contra! h
        obtain ⟨e,he⟩:=Multiset.card_pos_iff_exists_mem.mp (show 0 < aR U C.edges by omega)
        obtain ⟨em,hit⟩:=mem_filter.mp he
        induction e using Sym2.ind with
        | h x y => exact meet ⟨x,hit.1,C.walk.fst_mem_support_of_mem_edges em⟩
      omega
def cl : Fs (Sym2 (Fin 10)):=
  Finset.univ.filter (Sym2.lift ⟨fun (i j : Fin 10) =>
    decide ((if i < 3 then 0 else if i < 6 then 1 else 2 : ℕ) ≠
      (if j < 3 then 0 else if j < 6 then 1 else 2 : ℕ)),fun _ _ => by simp [ne_comm]⟩ · = true)
theorem dC : cl.card = 33:=by decide
theorem dq (e : Sym2 (Fin 10)) (h : e ∈ cl) : ¬e.IsDiag:=by
  have ok : ∀ e ∈ cl,¬ e.IsDiag:=by decide
  exact ok e h
theorem short_cycle_bridges {V : Type*} [Fintype V] [DecidableEq V] (f : Fin 10 ↪ V)
    (P X : Family V) (M : Ms (Sym2 V)) (hm : af M) (few : X.card ≤ 2)
    (full : covered P + covered X + M = ae V) :
    ∃ C ∈ P,∃ e ∈ cl,e.map f ∈ C.edges:=by
  classical
  let emb : Sym2 (Fin 10) ↪ Sym2 V:=⟨Sym2.map f,Sym2.map.injective f.injective⟩
  let E:=cl.map emb
  let U:=Finset.univ.map f
  have size : U.card = 10:=by simp [U]
  have valid (e : Sym2 V) (he : e ∈ E) : e ∈ ae V /\ cu U e:=by
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp he
    induction d using Sym2.ind with
    | h i j =>
      have ne : i ≠ j:=by rintro rfl; exact dq _ hd (by simp)
      exact ⟨mem_edgeFinset.mpr (f.injective.ne ne),by change f i ∈ U /\ f j ∈ U; simp [U]⟩
  have bound (R : Ms (Sym2 V)) : (R.filter (· ∈ E)).card ≤ aR U R:=by
    apply Multiset.card_le_card
    exact Multiset.monotone_filter_right _ (fun t ht => (valid t ht).2)
  have ex (Q : Family V) : aR U (covered Q) ≤ Q.card * U.card:=by
    induction Q using Multiset.induction_on with
    | empty => simp [aR,covered]
    | cons C Q ih =>
      have add : aR U (covered (C ::ₘ Q)) = aR U C.edges + aR U (covered Q):=by
        simp [aR,covered]
      rw [add,card_cons,Nat.add_mul,Nat.one_mul]
      have:=cU U C
      omega
  have right : ((ae V).filter (· ∈ E)).card = 33:=by
    have eq : (completeGraph V).edgeFinset.filter (· ∈ E) = E:=by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨(valid x h).1,h⟩⟩
    change ((completeGraph V).edgeFinset.filter (· ∈ E)).card = _
    rw [eq,Finset.card_map,dC]
  have counts:=congrArg (fun R : Ms (Sym2 V) => (R.filter (· ∈ E)).card) full
  simp only [filter_add,card_add,right] at counts
  have xlim:=ex X
  rw [size] at xlim
  have mlim:=cQ U hm
  rw [size] at mlim
  have hit : 0 < ((covered P).filter (· ∈ E)).card:=by
    have:=bound (covered X)
    have:=bound M
    omega
  obtain ⟨e,he⟩:=Multiset.card_pos_iff_exists_mem.mp hit
  obtain ⟨pack,inE⟩:=mem_filter.mp he
  obtain ⟨C,cm,em⟩:=mem_bind.mp pack
  obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp inE
  exact ⟨C,cm,d,hd,em⟩
end BHP.PentagonBridge
end
section
namespace BHP.PentagonPatterns
open SimpleGraph Multiset OMA.AlspachSwitch
theorem dj (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (la : A.length = 3)
    (lb : B.length = 3) (lc : C.length = 4) (ld : D.length = 3 \/ D.length = 4 \/ D.length = 5)
    (w z : Fin n) (wa : w ∈ A.walk.support) (other : z ∈ B.walk.support \/ z ∈ C.walk.support)
    (de : s(w,z) ∈ D.edges) (M : Ms (Sym2 (Fin n))) (hm : af M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) + M = ae (Fin n)) :
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + (D.length ::ₘ P.map SimpleGraph.Cycle.length):=by
  have wd:=D.walk.fst_mem_support_of_mem_edges de
  rcases ld with l3|l4|l5
  · obtain ⟨Q,eQ,lQ⟩:=mergeTT cert hn (B ::ₘ P) A D C la l3 lc w wa wd M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
    exact ⟨Q,eQ,by simpa only [map_cons,lb,l3] using lQ⟩
  · obtain ⟨Q,eQ,lQ⟩:=mergeTQ cert hn (C ::ₘ P) A B D la lb l4 w wa wd M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
    exact ⟨Q,eQ,by simpa only [map_cons,lc,l4] using lQ⟩
  · have finish : replicate 3 5 + P.map SimpleGraph.Cycle.length =
        replicate 2 5 + (D.length ::ₘ P.map SimpleGraph.Cycle.length):=by
      rw [l5,show replicate 3 5 = (5 : ℕ) ::ₘ replicate 2 5 from rfl]
      simp only [← singleton_add]
      ac_rfl
    rcases other with zb|zc
    · obtain ⟨Q,eq,len⟩:=dH cert hn P A B C D la lb lc w z wa zb de l5 M hm full
      exact ⟨Q,eq,len.trans finish⟩
    · obtain ⟨Q,eq,len⟩:=dI cert hn P A B C D la lb lc w z wa zc de l5 M hm full
      exact ⟨Q,eq,len.trans finish⟩
def Bridges {V : Type*} (A B C D : SimpleGraph.Cycle (completeGraph V)) : Prop:=
  ∃ w z,s(w,z) ∈ D.edges /\ ((w ∈ A.walk.support /\ (z ∈ B.walk.support \/ z ∈ C.walk.support)) \/
    (w ∈ B.walk.support /\ z ∈ C.walk.support))
theorem di {V : Type*} [Fintype V] [DecidableEq V] (P X : Family V)
    (A B C : SimpleGraph.Cycle (completeGraph V)) (la : A.length = 3)
    (lb : B.length = 3) (lc : C.length = 4)
    (ab : ∀ x ∈ A.walk.support,x ∉ B.walk.support) (ac : ∀ x ∈ A.walk.support,x ∉ C.walk.support)
    (bc : ∀ x ∈ B.walk.support,x ∉ C.walk.support) (M : Ms (Sym2 V))
    (hm : af M) (few : X.card ≤ 2)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + covered X + M = ae V) :
    ∃ D ∈ P,Bridges A B C D:=by
  classical
  obtain ⟨a,b,na,_,ma⟩:=bT A A.base A.walk.start_mem_support la
  obtain ⟨c,d,nb,_,mb⟩:=bT B B.base B.walk.start_mem_support lb
  obtain ⟨L,nc,_,l,_,mc⟩:=aG C C.base C.walk.start_mem_support
  obtain ⟨e,h,i,rfl⟩ : ∃ e h i,L=[e,h,i]:=by
    have size : L.length = 3:=by omega
    refine ⟨L[0],L[1],L[2],List.ext_getElem (by simpa) ?_⟩
    intro i hi _
    have lt : i < 3:=by omega
    interval_cases i <;> rfl
  let sA:=[A.base,a,b]
  let sB:=[B.base,c,d]
  let sC:=[C.base,e,h,i]
  let order:=sA ++ sB ++ sC
  have nodup : order.Nodup:=by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨na,nb,?_⟩,nc,?_⟩
    · rintro x ha _ hb rfl
      exact ab x ((ma x).mp ha) ((mb x).mp hb)
    · rintro x hx _ hc rfl
      rcases List.mem_append.mp hx with ha|hb
      · exact ac x ((ma x).mp ha) ((mc x).mp hc)
      · exact bc x ((mb x).mp hb) ((mc x).mp hc)
  let f : Fin 10 ↪ V:=⟨order.get,nodup.injective_get⟩
  have sides (j : Fin 10) : (j.val < 3->f j ∈ A.walk.support) /\
      (3 ≤ j.val->j.val < 6->f j ∈ B.walk.support) /\ (6 ≤ j.val->f j ∈ C.walk.support):=by
    fin_cases j <;> simp [f,order,sA,sB,sC,← ma,← mb,← mc]
  obtain ⟨D,dm,p,pm,edge⟩:=PentagonBridge.short_cycle_bridges f (A ::ₘ B ::ₘ C ::ₘ P) X M hm few full
  have crosses : Bridges A B C D:=by
    induction p using Sym2.ind with
    | h j k =>
      change s(f j,f k) ∈ D.edges at edge
      have ne : (if j < 3 then 0 else if j < 6 then 1 else 2 : ℕ) ≠
          (if k < 3 then 0 else if k < 6 then 1 else 2):=of_decide_eq_true (Finset.mem_filter.mp pm).2
      have swap : s(f k,f j) ∈ D.edges:=Sym2.eq_swap ▸ edge
      have fj:=sides j
      have fk:=sides k
      change (if j.val < 3 then 0 else if j.val < 6 then 1 else 2 : ℕ) ≠
          (if k.val < 3 then 0 else if k.val < 6 then 1 else 2) at ne
      split_ifs at ne <;> first | contradiction | (unfold Bridges; grind)
  obtain ⟨w,z,de,sites⟩:=crosses
  have wd:=D.walk.fst_mem_support_of_mem_edges de
  have zd:=D.walk.snd_mem_support_of_mem_edges de
  have rest : D ∈ P:=by
    simp only [mem_cons] at dm
    rcases dm with rfl|rfl|rfl|done
    · grind
    · grind
    · grind
    · exact done
  exact ⟨D,rest,w,z,de,sites⟩
end BHP.PentagonPatterns
end
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
open Classical in
noncomputable def coverage (C : Ms (Cycle G)) (e : Sym2 V) : ℕ:=
  (C.filter fun c => e ∈ c.edges).card
theorem aj [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Ms (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset,coverage C e = 1:=by
  have h : dv = (fun x y => Classical.propDecidable (x = y)):=Subsingleton.elim _ _
  subst dv
  rfl
open Classical in
theorem aV (c : Cycle G) (C : Ms (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e:=by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage,h,Nat.add_comm]
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G H : SimpleGraph V}
theorem bH (C : Ms (Cycle G))
    (hs : ∀ c ∈ C,∀ e ∈ c.edges,e ∈ H.edgeSet) :
    ∃ D : Ms (Cycle H),lengths D = lengths C /\ ∀ e,coverage D e = coverage C e:=by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H:=
    ⟨c.val.base,c.val.walk.transfer H (hs _ c.property),c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges:=Walk.edges_transfer ..
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length:=Walk.length_transfer ..
  refine ⟨C.attach.map pull,?_,?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ => hl c).trans (C.attach_map_val' _)
  · intro e
    unfold coverage
    rw [Multiset.filter_map,Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val,Multiset.filter_map,Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun c _ => by simp [he]))
theorem bg {C : Ms (Cycle G)} {e : Sym2 V} (hc : 0 < coverage C e) :
    e ∈ G.edgeSet:=by
  classical
  obtain ⟨c,hc⟩:=Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2
open Classical in
theorem bI [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Ms (Cycle G)) (hc : ∀ e,coverage C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Ms (Cycle H),IsCycleDecomposition H D /\ lengths D = lengths C:=by
  classical
  have hdec : dv = (fun x y => Classical.propDecidable (x = y)):=Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet:=by
    by_contra hn
    have hx : 0 < coverage C e:=Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩:=bH C hs
  refine ⟨D,(aj _).mpr (fun e he => ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]
end BHP
end
section
namespace BHP
open Multiset SimpleGraph AlspachConjecture OMA.AlspachSwitch
variable {V : Type*} [Fintype V] [DecidableEq V]
open Classical in
theorem cw (I : (completeGraph V).Subgraph) (hI : I.IsPerfectMatching) :
    af I.spanningCoe.edgeFinset.val:=by
  classical
  let m (x : V):=(Subgraph.isPerfectMatching_iff.mp hI x).choose
  have adj (x) : I.Adj x (m x):=(Subgraph.isPerfectMatching_iff.mp hI x).choose_spec.1
  have inv (x) : m (m x) = x:=hI.1.eq_of_adj_left (adj _) (adj x).symm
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
theorem bC (C : Family V) (e : Sym2 V) :
    (covered C).count e = coverage C e:=by
  classical
  induction C using Multiset.induction_on with
  | empty => simp [covered,coverage]
  | cons c C ih =>
    rw [show covered (c ::ₘ C) = (c.edges : Ms _) + covered C from cons_bind ..,
      count_add,ih,aV]
    by_cases h : e ∈ c.edges
    · rw [if_pos h,nodup_iff_count_eq_one.mp (show (c.edges : Ms (Sym2 V)).Nodup from c.isCycle.isTrail.edges_nodup) _ h]
    · rw [if_neg h,count_eq_zero_of_notMem h]
open Classical in
open Classical in
theorem cn (I : (completeGraph V).Subgraph) :
    (completeGraph V \ I.spanningCoe).edgeFinset.val + I.spanningCoe.edgeFinset.val = ae V:=by
  classical
  have cnt (s : Fs (Sym2 V)) (e : Sym2 V) : s.val.count e = if e ∈ s then 1 else 0:=by
    by_cases h : e ∈ s
    · exact (nodup_iff_count_eq_one.mp s.nodup _ h).trans (if_pos h).symm
    · rw [if_neg h,count_eq_zero]; exact h
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    rw [count_add,aq]
    simp only [cnt,mem_edgeFinset,mem_edgeSet]
    change (if a ≠ b /\ ¬ I.Adj a b then 1 else 0) + (if I.Adj a b then 1 else 0) =
      if a = b then 0 else 1
    have ne : I.Adj a b->a ≠ b:=fun h => I.adj_sub h
    split_ifs <;> grind
open Classical in
theorem cf {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Ms (Sym2 V)) (model : G.edgeFinset.val + M = ae V)
    {D : Ms (SimpleGraph.Cycle G)} (hd : IsCycleDecomposition G D) :
    ∃ P : Family V,lengths P = lengths D /\ covered P + M = ae V:=by
  classical
  obtain ⟨P,lp,cov⟩:=bH (H:=completeGraph V) D (fun c _ e he =>
    (SimpleGraph.edgeSet_mono (show G ≤ completeGraph V from le_top)) (c.walk.edges_subset_edgeSet he))
  refine ⟨P,lp,?_⟩
  suffices eq : covered P = G.edgeFinset.val by rw [eq,model]
  apply Multiset.ext.mpr
  intro e
  rw [bC,cov]
  by_cases h : e ∈ G.edgeFinset
  · exact ((aj _).mp hd e h).trans
      (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ h).symm
  · rw [count_eq_zero_of_notMem h]
    by_contra! pos
    exact h (mem_edgeFinset.mpr (bg (by omega : 0 < coverage D e)))
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
def aF (n : ℕ):=if Odd n then n.choose 2 else n.choose 2 - n / 2
open Classical in
def aE (n : ℕ) (a : Ms ℕ) : Prop:=
  (Odd n->∃ C : Ms (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C /\ lengths C = a) /\
  (Even n->∀ I : (completeGraph (Fin n)).Subgraph,I.IsPerfectMatching->
    ∃ C : Ms (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C /\ lengths C = a)
structure IsAncestorList (n : ℕ) (a : Ms ℕ) : Prop where
  bounds : ∀ x ∈ a,3 ≤ x /\ x ≤ n
  total : a.sum = aF n
  middle : (a.filter (fun x => 6 ≤ x /\ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5->2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5->3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4->1 ≤ a.count 5->3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4->∀ x,n ≤ x + 2->x < n->a.count x = 0
  five_gap : 1 ≤ a.count 5->∀ x,n ≤ x + 4->x < n->a.count x = 0
end BHP
end
section
namespace BHP
open SimpleGraph Multiset AlspachConjecture OMA.AlspachSwitch
theorem bW {n : ℕ} {L R : Ms ℕ} (old : aE n L)
    (trade : ∀ (P : Family (Fin n)) (M : Ms (Sym2 (Fin n))),af M->
      covered P + M = ae (Fin n)->lengths P = L->
      ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\ lengths Q = R) : aE n R:=by
  classical
  have solve (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : Ms (Sym2 (Fin n)))
      (model : G.edgeFinset.val + M = ae (Fin n)) (hm : af M)
      (D : Ms (SimpleGraph.Cycle G)) (hd : IsCycleDecomposition G D) (lD : lengths D = L) :
      ∃ F : Ms (SimpleGraph.Cycle G),IsCycleDecomposition G F /\ lengths F = R:=by
    obtain ⟨P,hP,full⟩:=cf M model hd
    obtain ⟨Q,eQ,lQ⟩:=trade P M hm full (hP.trans lD)
    obtain ⟨F,hF,lF⟩:=bI (H:=G) Q (by
      intro e
      have cov:=add_right_cancel (eQ.trans model.symm)
      rw [← bC,cov]
      by_cases he : e ∈ G.edgeSet
      · rw [if_pos he]
        exact nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ (mem_edgeFinset.mpr he)
      · rw [if_neg he,count_eq_zero]
        exact fun h => he (mem_edgeFinset.mp h))
    exact ⟨F,hF,lF.trans lQ⟩
  constructor
  · intro odd
    obtain ⟨D,hd,len⟩:=old.1 odd
    exact solve _ 0 (by simp [ae]) (Or.inl rfl) D hd len
  · intro even I hi
    obtain ⟨D,hd,len⟩:=old.2 even I hi
    let G:=completeGraph (Fin n) \ I.spanningCoe
    have same (a b : Fintype G.edgeSet) : (@SimpleGraph.edgeFinset _ G a).val = (@SimpleGraph.edgeFinset _ G b).val:=
      congrArg (fun i => (@SimpleGraph.edgeFinset _ G i).val) (Subsingleton.elim a b)
    apply solve G _ _ (cw I hi) D hd len
    exact (congrArg (· + _) (same _ _)).trans (cn I)
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G : SimpleGraph V}
theorem bE {C : Ms (Cycle G)} {a : Ms ℕ} {k : ℕ}
    (hl : lengths C = a + {k}) :
    ∃ (c : Cycle G) (D : Ms (Cycle G)),C = c ::ₘ D /\ c.length = k /\ lengths D = a:=by
  have hm : k ∈ lengths C:=by simp [hl]
  obtain ⟨c,hc,hk⟩:=Multiset.mem_map.mp hm
  obtain ⟨D,rfl⟩:=Multiset.exists_cons_of_mem hc
  refine ⟨c,D,rfl,hk,add_left_cancel (a:=({k} : Ms ℕ)) ?_⟩
  simpa only [lengths,Multiset.map_cons,hk,Multiset.singleton_add,add_comm a] using hl
end BHP
end
section
namespace BHP.PentagonPatterns
open SimpleGraph Multiset AlspachConjecture OMA.AlspachSwitch
theorem dB (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (la : A.length = 3)
    (lb : B.length = 3) (lc : C.length = 4) (few : (P.filter fun D => 5 < D.length).card ≤ 2)
    (M : Ms (Sym2 (Fin n))) (hm : af M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = ae (Fin n)) :
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + P.map SimpleGraph.Cycle.length:=by
  classical
  by_cases meets : ∃ w,w ∈ A.walk.support /\ w ∈ B.walk.support
  · obtain ⟨w,wa,wb⟩:=meets
    exact mergeTT cert hn P A B C la lb lc w wa wb M hm full
  by_cases ac : ∃ w,w ∈ A.walk.support /\ w ∈ C.walk.support
  · obtain ⟨w,wa,wc⟩:=ac
    exact mergeTQ cert hn P A B C la lb lc w wa wc M hm full
  by_cases bc : ∃ w,w ∈ B.walk.support /\ w ∈ C.walk.support
  · obtain ⟨w,wb,wc⟩:=bc
    exact mergeTQ cert hn P B A C lb la lc w wb wc M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
  let X:=P.filter fun D => 5 < D.length
  let S:=P.filter fun D => ¬5 < D.length
  have splitP : S + X = P:=(add_comm ..).trans (Multiset.filter_add_not _ _)
  obtain ⟨D,dm,w,z,ed,cross⟩:=di S X A B C la lb lc
    (fun x h h' => meets ⟨x,h,h'⟩) (fun x h h' => ac ⟨x,h,h'⟩) (fun x h h' => bc ⟨x,h,h'⟩)
    M hm few (by
      rw [← splitP] at full
      simp only [covered,cons_bind,add_bind] at full ⊢
      convert full using 1
      ac_rfl)
  have len:=(mem_filter.mp dm).2
  have minL:=D.isCycle.three_le_length
  change 3 ≤ D.length at minL
  have ld : D.length = 3 \/ D.length = 4 \/ D.length = 5:=by omega
  obtain ⟨R,pr⟩:=exists_cons_of_mem (mem_filter.mp dm).1
  rw [pr] at full ⊢
  rw [map_cons]
  rcases cross with ⟨wa,hz⟩|⟨wb,wc⟩
  · exact dj cert hn R A B C D la lb lc ld w z wa hz ed M hm full
  · exact dj cert hn R B A C D lb la lc ld w z wb (.inr wc) ed M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
theorem cO (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (r : Ms ℕ)
    (few : (r.filter (5 < ·)).card ≤ 2) :
    aE n (3 ::ₘ 3 ::ₘ 4 ::ₘ r)->aE n (5 ::ₘ 5 ::ₘ r):=by
  intro old
  apply bW old
  intro P M hm full list
  have take {j} {r : Ms ℕ} {P' : Family (Fin n)} (eq : lengths P' = j ::ₘ r) :
      ∃ c S,P' = c ::ₘ S /\ c.length = j /\ lengths S = r:=
    bE (k:=j) (a:=r) (by rw [eq,add_comm,singleton_add])
  obtain ⟨A,S,rfl,la,rest⟩:=take list
  obtain ⟨B,S,rfl,lb,rest⟩:=take rest
  obtain ⟨C,S,rfl,lc,rest⟩:=take rest
  have bound : (S.filter fun D => 5 < D.length).card ≤ 2:=by
    rw [← rest] at few
    simpa only [lengths,filter_map,card_map,Function.comp_def] using few
  obtain ⟨Q,eq,lQ⟩:=dB cert hn S A B C la lb lc bound M hm full
  change S.map SimpleGraph.Cycle.length = r at rest
  exact ⟨Q,eq,by rw [lengths,lQ,rest]; simp [replicate_succ]⟩
end BHP.PentagonPatterns
end
open BHP BHP.FiveGame BHP.PentagonPatterns
open SimpleGraph AlspachConjecture
open scoped Classical
theorem AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_case1Proof : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1]
  rintro ⟨a,b,c,d⟩ k hk r hr
  have move {m L K} (h : Closed m L) (eq : graph L = graph K) : Closed m K:=by
    intro f hs
    rw [← eq] at hs ⊢
    exact h f hs
  exact cO ⟨move a (by decide +kernel),move b (by decide +kernel),
    move c (by decide +kernel),move d (by decide +kernel)⟩ hk r hr
end OMACombCase1
namespace OMACombCase2
section
namespace OMA.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*}
def route (a : V) : List V->V->Ms (Sym2 V)
  | [],b => {s(a,b)}
  | x :: xs,b => s(a,x) ::ₘ route x xs b
theorem aJ (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c:=by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route,ih]
theorem bl (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a:=by
  induction xs generalizing a b with
  | nil => simp [route,Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons,aJ,ih,route,route,add_comm,singleton_add]
    congr 1
    exact Sym2.eq_swap
theorem bS (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])):=by
  cases xs <;> rfl
theorem aM (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Ms (Sym2 V)) =
      route a xs b:=by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [bS]; exact congrArg (s(a,x) ::ₘ ·) (ih x)
theorem ar (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V),C.length = xs.length + 1 /\
      (C.edges : Ms (Sym2 V)) = route u xs u:=by
  have ht : (xs ++ [u]).Nodup:=by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2,fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj:=by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)),ht.isChain⟩
  let p:=Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u:=p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]):=by rw [show q.support = p.support from Walk.support_copy ..,Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1:=by
    have h:=q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle:=by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_,by omega⟩
    rw [Walk.isPath_def,q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup,List.tail_cons]
    exact ht
  refine ⟨⟨u,q,cyc⟩,hlen,?_⟩
  change (q.edges : Ms (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support,hsup,List.tail_cons,aM]
theorem aG [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V,(u :: xs).Nodup /\ 2 ≤ xs.length /\
      C.length = xs.length + 1 /\ (C.edges : Ms (Sym2 V)) = route u xs u /\
      ∀ x,x ∈ u :: xs ↔ x ∈ C.walk.support:=by
  let p:=C.walk.rotate u hu
  have h:=C.isCycle.rotate hu
  change p.IsCycle at h
  let xs:=p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]):=by
    rw [← p.cons_tail_support,← p.support_tail_of_not_nil h.not_nil,← p.tail.dropLast_support_concat]
  have hn:=h.nodup_dropLast_support
  rw [eqs,← List.cons_append,List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1:=by
    have e:=p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p,Nat.add_assoc] using e.symm
  have h3:=C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs,hn,by omega,hl,?_,?_⟩
  · change (C.walk.edges : Ms (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Ms (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support,eqs,List.tail_cons,aM]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs,or_comm]
theorem bt (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V),C.length = (A ++ v :: B).length + 1 /\
      (C.edges : Ms (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u):=by
  let orient (flag : Bool) (xs : List V):=if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs:=by
    cases flag <;> simp [orient]
  have hp:=(perm i A).append ((perm j B).cons v)
  obtain ⟨C,hlen,he⟩:=ar u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C,hlen.trans (congrArg (· + 1) hp.length_eq),?_⟩
  rw [he,aJ]
  cases i <;> cases j <;> simp [orient,bl]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
def pins {V : Type*} (pairs : List (V × V)) : List V:=
  pairs.flatMap fun p => [p.1,p.2]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V : Type*} [DecidableEq V]
def Outside (u v x : V) : Prop:=x ≠ u /\ x ≠ v
instance (u v x : V) : Decidable (Outside u v x):=inferInstanceAs (Decidable (_ /\ _))
def ad (u v x : V) (E : Ms (Sym2 V)) : ℕ:=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0
theorem ag (u v x : V) (E F : Ms (Sym2 V)) :
    ad u v x (E + F) = ad u v x E + ad u v x F:=by
  by_cases h : Outside u v x <;> simp [ad,h]
  omega
theorem aS {u v a x : V} (hne : u ≠ v)
    (ha : a = u \/ a = v) (hx : Outside u v x) (t : V) :
    ad u v t {s(a,x)} = if x = t then 1 else 0:=by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [ad,Outside,count_singleton,hne,Ne.symm hne] <;> grind
theorem aW {u v a b : V}
    (h : (Outside u v a /\ Outside u v b) \/
      ((a = u \/ a = v) /\ (b = u \/ b = v))) (t : V) :
    ad u v t {s(a,b)} = 0:=by
  simp [ad,Outside,count_singleton]
  unfold Outside at h
  grind
def inner (x : V) : List V->Ms (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys
omit [DecidableEq V] in
theorem bf (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys:=by
  induction ys generalizing a x with
  | nil => simp [route,inner,Sym2.eq_swap]
  | cons y ys ih =>
    rw [route,ih x y]
    simp [inner,add_comm]
structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V->Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a /\ Outside u v b) \/
    ((a = u \/ a = v) /\ (b = u \/ b = v)))->f s(a,b) = s(a,b)
  flip (a x : V) : (a = u \/ a = v)->Outside u v x->
    x ∈ S->f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u \/ a = v)->Outside u v x->
    x ∉ S->f s(a,x) = s(a,x)
theorem bs {u v x : V} {S : Set V} {f : Sym2 V->Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys,Outside u v t) :
    (inner x ys).map f = inner x ys:=by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner,map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp),h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
theorem bu {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys,Outside u v k) : ad u v t (inner x ys) = 0:=by
  induction ys generalizing x with
  | nil => simp [inner,ad]
  | cons y ys ih =>
    rw [inner,← singleton_add,ag,
      aW (Or.inl ⟨h _ (by simp),h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)),zero_add]
def aH (S : Set V) (ps : List (V × V)) : Prop:=
  ∀ p ∈ ps,p.1 ∈ S ↔ p.2 ∈ S
theorem bq {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u \/ a = v)
    (hb : b = u \/ b = v) (xs : List V) (outside : ∀ t ∈ xs,Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t,(pins ps).count t = ad u v t (route a xs b)) /\
      ∀ (S : Set V) (f : Sym2 V->Sym2 V),EdgeRule u v S f->aH S ps->
        ∃ i : Bool,(route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b:=by
  cases xs with
  | nil =>
    refine ⟨[],fun t => ?_,fun S f rule _ => ⟨false,?_⟩⟩
    · simp [route,pins,aW (Or.inr ⟨ha,hb⟩)]
    · simp [route,rule.fixed a b (Or.inr ⟨ha,hb⟩)]
  | cons x ys =>
    let y:=(x :: ys).getLast (by simp)
    have hx:=outside x (by simp)
    have hy:=outside y (List.getLast_mem _)
    refine ⟨[(x,y)],?_,?_⟩
    · intro t
      rw [bf,ag,ag,aS hne ha hx,
        aS hne hb hy,bu t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins,y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S:=hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true,?_⟩
        simp only [if_true,bf,Multiset.map_add,map_singleton]
        rw [rule.flip a x ha hx sel,rule.flip b y hb hy (hxy.mp sel),
          bs rule ys outside]
      · refine ⟨false,?_⟩
        simp only [Bool.false_eq_true,if_false,bf,Multiset.map_add,map_singleton]
        rw [rule.keep a x ha hx sel,rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          bs rule ys outside]
def bB (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop:=
  (∀ t,(pins ps).count t = ad u v t (C.edges : Ms (Sym2 V))) /\
  ∀ (S : Set V) (f : Sym2 V->Sym2 V),EdgeRule u v S f->aH S ps->
    ∃ C' : Cycle (completeGraph V),C'.length = C.length /\
      (C'.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map f
theorem aw {u v a b : V} (hne : u ≠ v)
    (order : (a = u /\ b = v) \/ (a = v /\ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps,bB u v C ps:=by
  have pa : a = u \/ a = v:=by tauto
  have pb : b = u \/ b = v:=by tauto
  have swapA : Equiv.swap u v a = b:=by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a:=by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs,nd,sz,len,ed,_⟩:=aG C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A,B,rfl⟩:=List.mem_iff_append.mp present
    have extA : ∀ t ∈ A,Outside u v t:=by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B,Outside u v t:=by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps,hp,sp⟩:=bq hne a b pa pb A extA
    obtain ⟨qs,hq,sq⟩:=bq hne b a pb pa B extB
    rw [aJ] at ed
    refine ⟨ps ++ qs,?_,?_⟩
    · intro t
      rw [ed,ag,← hp,← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i,hi⟩:=sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j,hj⟩:=sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C',hl,he⟩:=bt a b A B nd sz i j
      refine ⟨C',hl.trans len.symm,?_⟩
      rw [ed,Multiset.map_add,hi,hj,swapA,swapB,he]
  · have ext : ∀ t ∈ xs,Outside u v t:=by
      have:=(List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps,hp,sp⟩:=bq hne a a pa pa xs ext
    refine ⟨ps,fun t => ed ▸ hp t,?_⟩
    intro S f rule comp
    obtain ⟨i,hi⟩:=sp S f rule comp
    rw [ed,hi,swapA]
    cases i with
    | false => exact ⟨C,rfl,ed⟩
    | true =>
      obtain ⟨C',hl,he⟩:=ar b xs
        (List.nodup_cons.mpr ⟨present,(List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C',hl.trans len.symm,he⟩
theorem bV {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps,bB u v C ps:=by
  by_cases hu : u ∈ C.walk.support
  · exact aw hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact aw hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a /\ Outside u v b:=by
    have:=C.walk.fst_mem_support_of_mem_edges h
    have:=C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[],?_,?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges:=fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges:=fun h => (outside _ _ h).1.2 rfl
    simp [pins,ad,h₁,h₂]
  · intro S f rule _
    refine ⟨C,rfl,?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Ms (Sym2 V))]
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
theorem aY (con : G.Connected) (bound : ∀ v,G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y,y ≠ x /\ G.degree y = 1:=by
  classical
  let ends:=Finset.univ.filter (fun v => G.degree v = 1)
  have hL:=con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← G.edgeFinset_card] at hL
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have:=bound v <;> omega)
  rw [Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2:=by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y,hy,k,hodd⟩:=G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1:=by have:=bound y; omega
  have hxmem : x ∈ ends:=by simp [ends,hx]
  have he:=Finset.card_erase_of_mem hxmem
  have small:=Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y,⟨hy,hy1⟩,?_⟩
  rintro z ⟨hz,hz1⟩
  exact small z (by simp [ends,hz,hz1]) y (by simp [ends,hy,hy1])
theorem ay (bound : ∀ v,G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y,y ≠ x /\ G.Reachable x y /\ G.degree y = 1:=by
  classical
  let C:=G.connectedComponentMk x
  let : Fintype C:=Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val:=by
    have hs : G.neighborSet v.val ⊆ C.supp:=by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v:=v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C:=⟨x,rfl⟩
  obtain ⟨y,⟨hne,hy⟩,unique⟩:=aY C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val,⟨fun e => hne (Subtype.ext e),C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩,?_⟩
  rintro z ⟨hz,hr,hz1⟩
  let z' : C:=⟨z,ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e),(deg z').trans hz1⟩)
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open SimpleGraph
def av {V D : Type*} (label : D->V) (mate : D->D)
    (inv : Function.Involutive mate) (free : ∀ d,mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b:=match a,b with
    | .inl _,.inl _ => False
    | .inl x,.inr d | .inr d,.inl x => label d = x
    | .inr c,.inr d => mate c = d
  symm:=by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless:=by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d
theorem bN {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D->V) (mate : D->D) (inv : Function.Involutive mate)
    (free : ∀ d,mate d ≠ d)
    (count : V->ℕ) (hc : ∀ v,count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v,count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V,z ≠ w /\ count z = 1 /\ ∃ S : Set V,
      (∀ d,label d ∈ S ↔ label (mate d) ∈ S) /\
      ∀ x,count x = 1->(x ∈ S ↔ x = w \/ x = z):=by
  classical
  let G:=av label mate inv free
  have left (v : V) : G.degree (.inl v) = count v:=by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr):=by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G,av]
    rw [← G.card_neighborFinset_eq_degree,h,Finset.card_map,← hc]
  have right (d : D) : G.degree (.inr d) = 2:=by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d),Sum.inr (mate d)}:=by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G,av,eq_comm]
    rw [← G.card_neighborFinset_eq_degree,h]
    simp
  have hb : ∀ v,G.degree v ≤ 2:=by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y,⟨hne,hr,hy⟩,unique⟩:=ay G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z,fun h => hne (congrArg Sum.inl h),(left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)},?_,?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d):=rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)):=rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))):=rfl
      have h:=(h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h),(·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q),h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr
def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V:=
  if d.2 then pairs[d.1].1 else pairs[d.1].2
theorem cr {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v:=by
  rw [Finset.card_filter,Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n:=ps.length) (fun x => ∑ y : Bool,if pinAt (p :: ps) (x,y) = v then 1 else 0)]
    simp only [pinAt,Fin.getElem_fin,List.getElem_cons_succ,Fin.val_succ,
      Fin.val_zero,List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins,h₁,h₂] <;> omega
theorem az {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x,(pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z,z ≠ w /\ (pins pairs).count z = 1 /\ ∃ S : Set V,
      (∀ p ∈ pairs,p.1 ∈ S ↔ p.2 ∈ S) /\
      ∀ x,(pins pairs).count x = 1->(x ∈ S ↔ x = w \/ x = z):=by
  let mate (d : Fin pairs.length × Bool):=(d.1,!d.2)
  obtain ⟨z,hne,hz,S,hp,hs⟩:=bN (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (cr pairs x).symm)
    bound w hw
  refine ⟨z,hne,hz,S,?_,hs⟩
  intro p h
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem h
  exact hp (⟨i,hi⟩,true)
open Multiset
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*):=Ms (Cycle (completeGraph V))
def covered (P : Family V) : Ms (Sym2 V):=
  P.bind fun C => (C.edges : Ms (Sym2 V))
theorem aZ {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V),(∀ x,(pins ps).count x = ad u v x (covered P)) /\
      ∀ (S : Set V) (f : Sym2 V->Sym2 V),EdgeRule u v S f->aH S ps->
        ∃ P' : Family V,P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
          covered P' = (covered P).map f /\
          P.Rel (fun C D => D.length = C.length /\
            (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map f) P':=by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[],by simp [pins,ad,covered],fun _ _ _ _ => ⟨0,by simp,by simp [covered],.zero⟩⟩
  | cons C P ih =>
    obtain ⟨ps,hc,sc⟩:=bV hne C
    obtain ⟨qs,hp,sp⟩:=ih
    refine ⟨ps ++ qs,?_,?_⟩
    · intro x
      simp only [covered,cons_bind,ag,← hc,show ad u v x
        (P.bind fun c => (c.edges : Ms (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C',hC',eC'⟩:=sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P',hP',eP',related⟩:=sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P',by simp [hC',hP'],by
        simp only [covered,cons_bind,Multiset.map_add] at *
        rw [eC',eP'],.cons ⟨hC',eC'⟩ related⟩
noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V:=by
  classical
  exact if ∃ x ∈ e,Outside u v x /\ x ∈ S then e.map (Equiv.swap u v) else e
theorem ah (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S):=by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [edgeSwap,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap,Outside]
  · intro a x ha hx hs
    rw [edgeSwap,if_pos ⟨x,Sym2.mem_mk_right ..,hx,hs⟩,Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap,if_neg]
    rintro ⟨t,ht,ht',st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st
theorem ak (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S):=by
  classical
  let g:=Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x:=by
    by_cases e : x = u
    · simp [g,e,Outside]
    by_cases e' : x = v
    · simp [g,e',Outside]
    simp [g,Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V):=∃ x ∈ e,Outside u v x /\ x ∈ S
  have he : sel (e.map g) ↔ sel e:=by
    constructor
    · rintro ⟨x,hx,ho,hs⟩
      obtain ⟨y,hy,rfl⟩:=Sym2.mem_map.mp hx
      have h:=(outside y).mp ho
      exact ⟨y,hy,h,by simpa [g,Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x,hx,ho,hs⟩
      exact ⟨x,Sym2.mem_map.mpr ⟨x,hx,Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩,ho,hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g:=if_pos h
    rw [step,edgeSwap,if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e:=if_neg h
    rw [step,step]
theorem aN {u v : V} (S : Set V) (E : Ms (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e):=by
  let f:=edgeSwap u v S
  have inv:=ak u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))
theorem aC {u v : V} (E : Ms (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x,ad u v x E = 1->(x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T):=by
  classical
  let rS:=ah u v S
  let rT:=ah u v T
  have cross (a x : V) (ha : a = u \/ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)):=by
    by_cases e : ad u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h,rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h,rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁:=nodup_iff_count_le_one.mp hE s(u,x)
      have h₂:=nodup_iff_count_le_one.mp hE s(v,x)
      simp [ad,hx] at e
      have eq : E.count s(u,x) = E.count s(v,x):=by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx,rT.flip _ _ ha hx,rS.keep _ _ ha hx,
          rT.keep _ _ ha hx,hs,ht,not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [aN,aN]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩),rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a:=a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u \/ a = v) /\ (b = u \/ b = v):=by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both),rT.fixed _ _ (Or.inr both)]
theorem ap [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : ad u v w (covered P) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P) = 1 /\
      ∃ P' : Family V,(covered P').Nodup /\ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
        covered P' = (covered P).map (edgeSwap u v {w,z}) /\
        ∃ S : Set V,P.Rel (fun C D => D.length = C.length /\
          (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map (edgeSwap u v S)) P':=by
  obtain ⟨ps,hc,hp⟩:=aZ hne P
  have bound (x : V) : (pins ps).count x ≤ 2:=by
    rw [hc,ad]
    have h₁:=nodup_iff_count_le_one.mp pack s(u,x)
    have h₂:=nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z,hzw,hz,S,comp,ends⟩:=az ps bound w ((hc w).trans hw)
  obtain ⟨P',hl,he,related⟩:=hp S _ (ah u v S) comp
  refine ⟨z,hzw,(hc z).symm.trans hz,P',?_,hl,he.trans ?_,S,related⟩
  · rw [he,nodup_map_iff_of_injective (ak u v S).injective]
    exact pack
  · apply aC _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev ae (V : Type*) [Fintype V] [DecidableEq V] : Ms (Sym2 V):=
  (completeGraph V).edgeFinset.val
theorem aq (a b : V) :
    (ae V).count s(a,b) = if a = b then 0 else 1:=by
  by_cases h : a = b
  · simp [ae,h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)
theorem bL (u v : V) (S : Set V) : (ae V).map (edgeSwap u v S) = ae V:=by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [aN]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk,aq]
    · rfl
end OMA.AlspachSwitch
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
def ba {V : Type*} (U : Set V) (C D : Cycle (completeGraph V)) : Prop:=
  C.length = D.length /\
  (∀ x ∈ U,x ∈ C.walk.support ↔ x ∈ D.walk.support) /\
  (∀ x ∈ U,∀ y ∈ U,s(x,y) ∈ C.edges ↔ s(x,y) ∈ D.edges)
theorem aI {V : Type*} [DecidableEq V] {u v x : V}
    (hx : Outside u v x) (S : Set V) (e : Sym2 V) : x ∈ edgeSwap u v S e ↔ x ∈ e:=by
  classical
  rw [edgeSwap]
  split
  · rw [Sym2.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have fix:=Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      exact (Equiv.swap u v).injective (h.trans fix.symm) ▸ hy
    · exact fun h => ⟨x,h,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
  · rfl
theorem aT {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map (edgeSwap u v S)) :
    ba {t | Outside u v t} C D:=by
  refine ⟨hl.symm,?_,?_⟩
  · intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil D.isCycle.not_nil]
    change (∃ e ∈ (C.edges : Ms (Sym2 V)),x ∈ e) ↔ ∃ e ∈ (D.edges : Ms (Sym2 V)),x ∈ e
    rw [he]
    constructor
    · rintro ⟨e,em,xe⟩
      exact ⟨_,mem_map_of_mem _ em,(aI hx S e).mpr xe⟩
    · rintro ⟨e,em,xe⟩
      obtain ⟨i,hi,rfl⟩:=mem_map.mp em
      exact ⟨i,hi,(aI hx S i).mp xe⟩
  · intro x hx y hy
    change s(x,y) ∈ (C.edges : Ms (Sym2 V)) ↔ s(x,y) ∈ (D.edges : Ms (Sym2 V))
    rw [he]
    have fix:=(ah u v S).fixed x y (.inl ⟨hx,hy⟩)
    constructor
    · intro h
      exact fix ▸ mem_map_of_mem _ h
    · intro h
      obtain ⟨e,he',eq⟩:=mem_map.mp h
      exact (ak u v S).injective (eq.trans fix.symm) ▸ he'
def am {V : Type*} [DecidableEq V] (u v : V) (C D : SimpleGraph.Cycle (completeGraph V)):=
  ba {t | Outside u v t} C D /\
  ∀ e ∈ D.edges,e ∈ C.edges \/ e.map (Equiv.swap u v) ∈ C.edges
theorem an {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : SimpleGraph.Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map (edgeSwap u v S)) :
    am u v C D:=by
  classical
  refine ⟨aT S C D hl he,?_⟩
  intro e hm
  change e ∈ (D.edges : Ms (Sym2 V)) at hm
  rw [he] at hm
  obtain ⟨a,ha,rfl⟩:=mem_map.mp hm
  rw [edgeSwap]
  split
  · right
    induction a using Sym2.ind with
    | h x y => simpa using ha
  · exact Or.inl ha
theorem aD {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (P : Family V) (pack : (covered P).Nodup) (w : V)
    (hw : ad u v w (covered P) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P) = 1 /\ ∃ Q : Family V,
      (covered Q).Nodup /\ covered Q = (covered P).map (edgeSwap u v {w,z}) /\
      P.Rel (am u v) Q:=by
  obtain ⟨z,ne,hi,Q,nd,_,eQ,S,rel⟩:=ap hne P pack w hw
  refine ⟨z,ne,hi,Q,nd,eQ,?_⟩
  exact rel.mono (fun _ _ _ _ step => an S _ _ step.1 step.2)
end BHP
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
theorem bA (u v : V) (M : Ms (Sym2 V)) (mate : V->V)
    (inv : Function.Involutive mate) (free : ∀ a,mate a ≠ a)
    (edge : ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V),(∀ t,(pins ps).count t = ad u v t M) /\
      ∀ S,aH S ps->
        M.map (edgeSwap u v S) = M \/ M.map (edgeSwap u v S) = M.map (Sym2.map (Equiv.swap u v)):=by
  classical
  let ps : List (V × V):=if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u:=⟨fun h => h ▸ inv u,fun h => h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,pins,ad,edge,symm.mp h,Outside]
      grind
    · have h':=mt symm.mpr h
      by_cases ht : Outside u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,pins,ad,ht,edge,hu,hv,ht.2]
      · unfold Outside at ht
        have hu:=free u
        have hv:=free v
        rcases (show t = u \/ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,pins,ad,Outside,h',hu,hv]
  · intro S comp
    have agree : mate u ≠ v->(mate u ∈ S ↔ mate v ∈ S):=by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on:=mate u ∈ S /\ mate u ≠ v
    let perm : V ≃ V:=if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u \/ a = v) (hx : Outside u v x) (hm : s(a,x) ∈ M) :
        edgeSwap u v S s(a,x) = s(perm a,perm x):=by
      have hc:=count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x:=by split at hc <;> simp_all
      have h : mate u ≠ v:=by rcases ha with rfl|rfl <;> grind [Outside]
      have iffS : x ∈ S ↔ on:=by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,agree h]
      have px : perm x = x:=by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(ah u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(ah u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have mapped : M.map (edgeSwap u v S) = M.map (Sym2.map perm):=by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
        · rw [(ah ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a:=a)] at hm ⊢
          rw [Sym2.eq_swap (a:=perm a)]
          exact cross b a (by unfold Outside at hb; tauto) ha hm
        · exact cross a b (by unfold Outside at ha; tauto) hb hm
        · have aa : a = u \/ a = v:=by unfold Outside at ha; tauto
          have bb : b = u \/ b = v:=by unfold Outside at hb; tauto
          rw [(ah ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b:=by
            rintro rfl
            have:=count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using mapped)
    · exact Or.inl (by simpa [perm,h] using mapped)
theorem as [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M : Ms (Sym2 V)) (mate : V->V) (inv : Function.Involutive mate)
    (free : ∀ a,mate a ≠ a) (edge : ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (covered P + M).Nodup) (w : V) (hw : ad u v w (covered P + M) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P + M) = 1 /\ ∃ Q N,
      P.Rel (am u v) Q /\
      (N = M \/ N = M.map (Sym2.map (Equiv.swap u v))) /\
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}):=by
  obtain ⟨cs,hc,changeC⟩:=aZ hne P
  obtain ⟨ms,hm,changeM⟩:=bA u v M mate inv free edge
  have counts (t) : (pins (cs ++ ms)).count t = ad u v t (covered P + M):=by
    rw [ag,← hc,← hm]
    simp [pins]
  have bound (t) : (pins (cs ++ ms)).count t ≤ 2:=by
    rw [counts,ad]
    have h₁:=nodup_iff_count_le_one.mp nd s(u,t)
    have h₂:=nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩:=az _ bound w ((counts w).trans hw)
  obtain ⟨Q,_,eq,rel⟩:=changeC S _ (ah ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (edgeSwap u v S),
    rel.mono (fun _ _ _ _ h => an S _ _ h.1 h.2),
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq,← Multiset.map_add]
  apply aC _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)
end BHP
end
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
def af (M : Ms (Sym2 V)) : Prop:=
  M = 0 \/ ∃ mate : V->V,Function.Involutive mate /\ (∀ a,mate a ≠ a) /\
    ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0
theorem aX {M : Ms (Sym2 V)} (h : af M) (g : V ≃ V) :
    af (M.map (Sym2.map g)):=by
  rcases h with rfl|⟨m,hi,hf,he⟩
  · exact Or.inl (by simp)
  refine Or.inr ⟨fun x => g (m (g.symm x)),fun x => by simp [hi _],
    fun x h => hf (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩:=g.surjective a
  obtain ⟨b,rfl⟩:=g.surjective b
  rw [← Sym2.map_mk g a b,count_map_eq_count' _ M (Sym2.map.injective g.injective),he]
  simp
theorem be [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M E : Ms (Sym2 V)) (matchOK : af M)
    (full : (covered P + M) + E = ae V) (w : V) (hw : ad u v w E = 1) :
    ∃ z,z ≠ w /\ ad u v z E = 1 /\ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
      P.Rel (am u v) Q /\
      (N = M \/ N = M.map (Sym2.map (Equiv.swap u v))) /\
      (covered Q + N) + E.map (edgeSwap u v {w,z}) = ae V:=by
  have nd : (covered P + M).Nodup:=
    nodup_of_le (show covered P + M ≤ ae V by rw [← full]; exact Multiset.le_add_right ..)
      (completeGraph V).edgeFinset.nodup
  have diff (x) : ad u v x E = 1 ↔ ad u v x (covered P + M) = 1:=by
    by_cases hx : Outside u v x
    · have h:=congrArg (ad u v x) full
      rw [ag] at h
      have ht : ad u v x (ae V) = 2:=by
        simp [ad,hx,aq,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [ad,hx]
  have chooseSwitch : ∃ z,z ≠ w /\ ad u v z (covered P + M) = 1 /\ ∃ Q N,
      P.Rel (am u v) Q /\
      (N = M \/ N = M.map (Sym2.map (Equiv.swap u v))) /\
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}):=by
    rcases matchOK with rfl|⟨m,inv,free,edge⟩
    · simp only [add_zero,Multiset.map_zero,or_self] at nd diff ⊢
      obtain ⟨z,zw,hz,Q,_,eq,rel⟩:=aD hne P nd w ((diff w).mp hw)
      exact ⟨z,zw,hz,Q,0,rel,rfl,by simpa using eq⟩
    · exact as hne P M m inv free edge nd w ((diff w).mp hw)
  obtain ⟨z,hz,hi,Q,N,rel,hm,eq⟩:=chooseSwitch
  have lengths {A B : Family V} (h : A.Rel (am u v) B) :
      B.map SimpleGraph.Cycle.length = A.map SimpleGraph.Cycle.length:=by
    induction h with
    | zero => rfl
    | cons a _ ih => simp only [map_cons,a.1.1,ih]
  exact ⟨z,hz,(diff z).mpr hi,Q,N,lengths rel,rel,hm,
    by rw [eq,← Multiset.map_add,full,bL]⟩
end BHP
end
section
namespace OMA.AlspachSwitch
open Multiset
def ai {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V->Sym2 V:=
  Sym2.lift ⟨fun a b =>
    if a = w \/ a = z \/ b = w \/ b = z then s(Equiv.swap u v a,Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w \/ a = z \/ b = w \/ b = z
      · rw [if_pos h,if_pos (by tauto),Sym2.eq_swap]
      · rw [if_neg h,if_neg (by tauto),Sym2.eq_swap]⟩
theorem bw {V W : Type*} (f : V->W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b):=by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route,ih]
theorem bd {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Ms (Sym2 V)) :
    (E.map (Sym2.map f)).map (ai (f u) (f v) (f w) (f z)) =
      (E.map (ai u v w z)).map (Sym2.map f):=by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x):=by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def,hx,hy,f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply,Sym2.map_mk,ai,Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
theorem bh (f : V ↪ W) (u v x : V) (E : Ms (Sym2 V)) :
    ad (f u) (f v) (f x) (E.map (Sym2.map f)) = ad u v x E:=by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x:=by
    simp [Outside]
  unfold ad
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))
omit [DecidableEq V] in
theorem aA (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Ms (Sym2 V)) :
    ad (f u) (f v) x (E.map (Sym2.map f)) = 0:=by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f):=by
    rintro h
    obtain ⟨e,_,he⟩:=Multiset.mem_map.mp h
    have hm : x ∈ e.map f:=he ▸ Sym2.mem_mk_right ..
    obtain ⟨b,_,e⟩:=Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [ad,count_eq_zero_of_notMem (no u),count_eq_zero_of_notMem (no v)]
theorem bv {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = ai u v w z:=by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap,Sym2.mem_iff,Set.mem_insert_iff,Set.mem_singleton_iff,
      ai,Sym2.lift_mk,Sym2.map_mk]
    split <;> split <;> first | rfl | grind
end OMA.AlspachSwitch
end
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
theorem aU [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Ms (Sym2 V)) (hw : ad u v w E = 1) (D : Ms (Sym2 W))
    (clear : ∀ t,ad (f u) (f v) t D = 0)
    (fixed : ∀ S,D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (M : Ms (Sym2 W)) (hm : af M)
    (full : (covered P + M) + (E.map (Sym2.map f) + D) = ae W) :
    ∃ z,z ≠ w /\ ad u v z E = 1 /\ ∃ (P' : Family W) (N : Ms (Sym2 W)),
      (N = M \/ N = M.map (Sym2.map (Equiv.swap (f u) (f v)))) /\
      P.Rel (am (f u) (f v)) P' /\
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
      (covered P' + N) + ((E.map (ai u v w z)).map (Sym2.map f) + D) = ae W:=by
  have h (t : V) : ad (f u) (f v) (f t) (E.map (Sym2.map f) + D) = ad u v t E:=by
    rw [ag,clear,bh,Nat.add_zero]
  obtain ⟨x,hne',hx,P',N,hl,rel,hN,hf⟩:=be (fun e => hne (f.injective e)) P M _ hm full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f:=by
    by_contra off
    rw [ag,clear,aA f u v x off E] at hx
    omega
  obtain ⟨z,rfl⟩:=inside
  have hz:=(h z).symm.trans hx
  have out (t : V) (ht : ad u v t E = 1) : Outside (f u) (f v) (f t):=by
    have base : Outside u v t:=by
      by_contra bad
      simp [ad,bad] at ht
    exact ⟨fun e => base.1 (f.injective e),fun e => base.2 (f.injective e)⟩
  refine ⟨z,fun e => hne' (congrArg f e),hz,P',N,hN,rel,hl,?_⟩
  rwa [Multiset.map_add,fixed,bv (out w hw) (out z hz),bd] at hf
end BHP
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
theorem bp {V : Type*} [Fintype V] [DecidableEq V] (g : V ≃ V)
    (M N : Ms (Sym2 V)) (C : Family V) (hn : N = M \/ N = M.map (Sym2.map g))
    (full : covered C + N = ae V) :
    ∃ D : Family V,covered D + M = ae V /\
      D.map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length:=by
  rcases hn with rfl|rfl
  · exact ⟨C,full,rfl⟩
  let f : completeGraph V →g completeGraph V:=⟨g.symm,fun h => g.symm.injective.ne h⟩
  have inj : Function.Injective f:=g.symm.injective
  let lift (c : SimpleGraph.Cycle (completeGraph V)) : SimpleGraph.Cycle (completeGraph V):=
    ⟨f c.base,c.walk.map f,(Walk.isCycle_map_iff_of_injective inj).mpr c.isCycle⟩
  have lengths : (C.map lift).map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length:=by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk
  have cov (P : Family V) : covered (P.map lift) =
      (covered P).map (Sym2.map g.symm):=by
    induction P using Multiset.induction_on with
    | empty => simp [covered]
    | cons c P ih =>
      rw [map_cons,show covered (lift c ::ₘ _) = _ from cons_bind ..,
        show covered (c ::ₘ P) = _ from cons_bind ..,Multiset.map_add]
      change _ + covered (P.map lift) = _ + (covered P).map _
      rw [← ih]
      exact congrArg (· + covered (P.map lift))
        (congrArg (fun l : List (Sym2 V) => (l : Ms (Sym2 V))) (Walk.edges_map f c.walk))
  refine ⟨_,?_,lengths⟩
  rw [cov]
  have cancel : (M.map (Sym2.map g)).map (Sym2.map g.symm) = M:=by
    rw [Multiset.map_map]
    simp [Sym2.map_map]
  rw [← cancel,← Multiset.map_add,full]
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    have eq : Sym2.map g.symm s(g a,g b) = s(a,b):=by simp
    rw [← eq,count_map_eq_count' _ _ (Sym2.map.injective g.symm.injective),eq,aq,aq]
    simp
end BHP
end
section
namespace BHP.FiveGame
open Multiset SimpleGraph OMA.AlspachSwitch
abbrev W:=Fin 15
abbrev Pairs:=List (W × W)
def ed (p : W × W) : Sym2 W:=s(p.1,p.2)
def graph (L : Pairs) : Ms (Sym2 W):=↑(L.map ed)
def ord (a b : W) : W × W:=if a ≤ b then (a,b) else (b,a)
theorem ed_ord (a b : W) : ed (ord a b) = s(a,b):=by
  rw [ord]; split <;> first | rfl | exact Sym2.eq_swap
def relabel (f : W->W) (p : W × W):=ord (f p.1) (f p.2)
theorem bK (f : W->W) (L : Pairs) :
    graph (L.map (relabel f)) = (graph L).map (Sym2.map f):=by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  exact ed_ord (f u) (f v)
def aO (a b w z : W) (p : W × W) : W × W:=
  if p.1 = w \/ p.1 = z \/ p.2 = w \/ p.2 = z then
    ord (Equiv.swap a b p.1) (Equiv.swap a b p.2) else p
theorem bP (L : Pairs) (a b w z : W) :
    graph (L.map (aO a b w z)) = (graph L).map (ai a b w z):=by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  change ed (aO a b w z (u,v)) = ai a b w z s(u,v)
  simp only [aO,ai,Sym2.lift_mk]
  split <;> first | exact ed_ord .. | rfl
def aL (L : Pairs) (a b : W):=L.countP fun p =>
  (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)
theorem bR (L : Pairs) (a b : W) : aL L a b = (graph L).count s(a,b):=by
  induction L with
  | nil => simp [aL,graph]
  | cons p ps ih =>
    simp only [aL,List.countP_cons] at ih ⊢
    rw [show graph (p::ps) = ed p ::ₘ graph ps from rfl,count_cons,← ih]
    rcases p with ⟨u,v⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ed,Sym2.eq_iff]
    grind
def one (L : Pairs) (a b x : W):=
  x != a && x != b && aL L a x + aL L b x == 1
theorem one_iff (L : Pairs) (a b x : W) :
    one L a b x = true ↔ ad a b x (graph L) = 1:=by
  simp only [one,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,bR,ad,Outside]
  by_cases h : x ≠ a /\ x ≠ b <;> simp [h]
def al (a : W) : List W->W->Pairs
  | [],b => [ord a b]
  | x::xs,b => ord a x :: al x xs b
theorem bn (a b : W) (xs : List W) : graph (al a xs b) = route a xs b:=by
  induction xs generalizing a with
  | nil => simp [graph,al,route,ed_ord]
  | cons x xs ih =>
    change ed (ord a x) ::ₘ graph (al x xs b) = _
    rw [ed_ord,ih,route]
structure Five where
  root : W
  tail : List W
def good (p : Five):=decide ((p.root :: p.tail).Nodup /\ p.tail.length = 4)
def draw (ps : List Five):=ps.flatMap fun p => al p.root p.tail p.root
theorem bD {V : Type*} (f : W ↪ V) (ps : List Five) (ok : ps.all good = true) :
    ∃ Q : Family V,Q.map SimpleGraph.Cycle.length = replicate ps.length 5 /\
      covered Q = (graph (draw ps)).map (Sym2.map f):=by
  induction ps with
  | nil => exact ⟨0,by simp,by simp [covered,draw,graph]⟩
  | cons p ps ih =>
    obtain ⟨valid,rest⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨nd,size⟩:=of_decide_eq_true valid
    obtain ⟨R,lR,eR⟩:=ih rest
    obtain ⟨C,lC,eC⟩:=ar (f p.root) (p.tail.map f) ((List.nodup_map_iff f.injective).mpr nd)
      (by simp [size])
    refine ⟨C ::ₘ R,by simp [lC,size,lR],?_⟩
    have add : graph (draw (p::ps)) = graph (al p.root p.tail p.root) + graph (draw ps):=by
      simp [draw,graph]
    rw [add,Multiset.map_add,bn,bw,← eR,← eC]
    exact cons_bind ..
def Wins (m : ℕ) (E : Ms (Sym2 W)):=∀ {n : ℕ} (f : W ↪ Fin n)
    (P : Family (Fin n)) (M : Ms (Sym2 (Fin n))),af M->
    (covered P + M) + E.map (Sym2.map f) = ae (Fin n)->
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length
inductive Plan where
  | finish (words : List Five)
  | switch (a b w : W) (next : W->Plan)
def Plan.check (m : ℕ) (E : Pairs) : Plan->Bool
  | .finish ps => (ps.length == m) && ps.all good && E.isPerm (draw ps)
  | .switch a b w next => a != b && one E a b w &&
      (List.finRange 15).all fun z => z == w || !(one E a b z) ||
        (next z).check m (E.map (aO a b w z))
theorem Plan.sound (m : ℕ) (p : Plan) (E : Pairs) (ok : p.check m E = true) : Wins m (graph E):=by
  intro n f P M hm full
  induction p generalizing E P M with
  | finish ps =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at ok
    obtain ⟨⟨len,valid⟩,perm⟩:=ok
    obtain ⟨Q,lQ,eQ⟩:=bD f ps valid
    have g : graph E = graph (draw ps):=Quot.sound (perm.map _)
    refine ⟨Q+P,?_,by rw [Multiset.map_add,lQ,len]⟩
    rw [show covered (Q+P) = covered Q + covered P by simp [covered],eQ,← g]
    convert full using 1
    ac_rfl
  | switch a b w next ih =>
    simp only [check,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨z,zw,hi,Q,N,hN,_,lQ,eQ⟩:=aU f a b w ok.1.1 (graph E)
      ((one_iff ..).mp ok.1.2) 0 (by simp [ad]) (by simp) P M hm (by simpa using full)
    have branch:=List.all_eq_true.mp ok.2 z (List.mem_finRange z)
    have goodN : af N:=hN.elim (fun h => h ▸ hm) (fun h => h ▸ aX hm _)
    obtain ⟨R,eR,lR⟩:=ih z _ (by simpa [zw,(one_iff ..).mpr hi] using branch) Q N goodN
      (by simpa only [bP,add_zero] using eQ)
    obtain ⟨S,eS,lS⟩:=bp _ M N R hN eR
    exact ⟨S,eS,by rw [lS,lR,lQ]⟩
end BHP.FiveGame
end
section
namespace OMA.AlspachSwitch
end OMA.AlspachSwitch
end
section
namespace BHP.FiveGame
open SimpleGraph Multiset OMA.AlspachSwitch
def Simple (E : Ms (Sym2 W)):=E.Nodup /\ ∀ e ∈ E,¬e.IsDiag
def rename (E : Ms (Sym2 W)) (f : W->W):=E.map (Sym2.map f)
def Closed (m : ℕ) (L : Pairs):=∀ f : W->W,Simple (rename (graph L) f)->Wins m (rename (graph L) f)
def merge (i j x : W):=if x = j then i else x
def decode (code : ℕ) (x : W) : W:=⟨(code / 16 ^ x.val % 16) % 15,Nat.mod_lt _ (by decide)⟩
theorem bk (E : Ms (Sym2 W)) (f g : W->W) :
    rename (rename E f) g = rename E (g ∘ f):=by
  simp only [rename,Multiset.map_map,Function.comp_def,Sym2.map_map]
def bJ (L : Pairs):=L.all (fun p => p.1 != p.2) && decide L.Nodup
theorem cq (L : Pairs) (h : Simple (graph L)) : bJ L = true:=by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,decide_eq_true (List.Nodup.of_map ed h.1)⟩
  intro p hp
  apply bne_iff_ne.mpr
  exact h.2 (ed p) (List.mem_map_of_mem hp)
abbrev Cert (m : ℕ):={L : Pairs // Closed m L}
abbrev Row (m : ℕ):=ℕ->Option (Cert m × ℕ)
def cG {m} (L : Pairs) (k : ℕ) (row : Row m) : Bool:=
  (List.range k).all fun j => (List.range j).all fun i =>
    let Q:=L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))
    !bJ Q || match row (15*j+i) with
      | none => false
      | some (child,w) => Q.isPerm (child.val.map (relabel (decode w)))
theorem close {m} (L : Pairs) (t : Plan) (cert : t.check m L = true)
    (k : ℕ) (hk : k ≤ 15) (bound : L.all (fun p => p.1.val < k && p.2.val < k) = true)
    (row : Row m) (ok : cG L k row = true) : Closed m L:=by
  intro f simple n em P M hm full
  let g (i : Fin k):=f (i.castLE hk)
  by_cases inj : Function.Injective g
  · obtain ⟨σ,hσ⟩:=Equiv.Perm.exists_extending_pair (Fin.castLE hk) g (Fin.castLE_injective hk) inj
    have rep : rename (graph L) f = rename (graph L) σ:=by
      apply Multiset.map_congr rfl
      intro e he
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (show e ∈ L.map ed from he)
      have b:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp bound p hp)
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
  · have pair : ∃ i j : Fin k,i < j /\ g i = g j:=by
      simp only [Function.Injective] at inj
      push Not at inj
      obtain ⟨i,j,eq,ne⟩:=inj
      rcases lt_or_gt_of_ne ne with h|h
      · exact ⟨i,j,h,eq⟩
      · exact ⟨j,i,h,eq.symm⟩
    obtain ⟨i,j,hij,h⟩:=pair
    let F:=rename (graph L) (merge (i.castLE hk) (j.castLE hk))
    have same : rename F f = rename (graph L) f:=by
      dsimp only [F]; rw [bk]
      congr 1
      funext x
      by_cases e : x = j.castLE hk
      · subst x; simpa [merge,g] using h
      · simp [merge,e]
    have hs : Simple F:=by
      have s:=same.symm ▸ simple
      exact ⟨s.1.of_map _,fun e he d => s.2 _ (Multiset.mem_map_of_mem _ he) d.map⟩
    have hj:=List.all_eq_true.mp ok j.val (List.mem_range.mpr j.isLt)
    have hit:=List.all_eq_true.mp hj i.val (List.mem_range.mpr hij)
    have hcast (a : Fin k) : Fin.ofNat 15 a.val = a.castLE hk:=Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hk))
    simp only [hcast] at hit
    let Q:=L.map (relabel (merge (i.castLE hk) (j.castLE hk)))
    have ge : graph Q = F:=bK ..
    have valid:=cq Q (ge.symm ▸ hs)
    change (!bJ Q || _) = true at hit
    simp only [valid,Bool.not_true,Bool.false_or] at hit
    cases hrow : row (15*j.val+i.val) with
    | none => simp [hrow] at hit
    | some p =>
      obtain ⟨child,w⟩:=p
      simp only [hrow] at hit
      have e : F = rename (graph child.val) (decode w):=by
        rw [← ge,rename,← bK]
        exact Quot.sound ((List.isPerm_iff.mp hit).map _)
      rw [e,bk] at same
      rw [← same] at simple full
      exact child.property _ simple em P M hm full
end BHP.FiveGame
end
namespace BHP.FiveGame.Packed
def word (v : ℕ) : Five:=
  ⟨Fin.ofNat 15 (v/65536),[Fin.ofNat 15 (v/4096%16),Fin.ofNat 15 (v/256%16),Fin.ofNat 15 (v/16%16),Fin.ofNat 15 (v%16)]⟩
def fin2 (a b : ℕ):=Plan.finish [word a,word b]
def sw (a b w : W) (next : ℕ->Plan):=Plan.switch a b w (fun z => next z.val)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_002 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,5),(1,6),(3,4)]
  let t : Plan:=sw 0 3 1 (fun | 2 => fin2 0x03215 0x04316 | 5 => fin2 0x02134 0x03516 | 6 => fin2 0x02134 0x03615 | _ => .finish [])
  let rows : List (ℕ × (Cert 2 × ℕ)):=[]
  ⟨E,close E t (by decide +kernel) 7 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_001 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(3,4),(5,6),(6,7)]
  let t : Plan:=sw 0 1 3 (fun | 4 => sw 3 6 1 (fun | 4 => fin2 0x01465 0x02167 | 5 => fin2 0x01435 0x02167 | 7 => fin2 0x01437 0x02165 | _ => .finish []) | 5 => fin2 0x01567 0x02134 | 7 => fin2 0x01765 0x02134 | _ => .finish [])
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(91,(c2_002,1070935975138701840)),(92,(c2_002,1070935975138701600)),(93,(c2_002,1070935975138563120)),(94,(c2_002,1070935975138562880))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_006 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
  let t : Plan:=fin2 0x01234 0x02413
  let rows : List (ℕ × (Cert 2 × ℕ)):=[]
  ⟨E,close E t (by decide +kernel) 5 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_005 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,3),(2,5),(3,4)]
  let t : Plan:=fin2 0x01234 0x02513
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(79,(c2_006,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 6 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_004 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,5),(2,6),(3,4)]
  let t : Plan:=sw 1 3 2 (fun | 4 => fin2 0x01523 0x02614 | 5 => fin2 0x01623 0x02534 | 6 => fin2 0x01523 0x02634 | _ => .finish [])
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(78,(c2_005,1070935975374631440)),(93,(c2_005,1070935975390360080)),(79,(c2_005,1070935975374570000)),(94,(c2_005,1070935975390298640))]
  ⟨E,close E t (by decide +kernel) 7 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_007 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,6),(3,4),(3,5),(5,6)]
  let t : Plan:=fin2 0x01653 0x02134
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(77,(c2_005,1070935975374631440)),(94,(c2_005,1070935975390221360))]
  ⟨E,close E t (by decide +kernel) 7 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_008 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(3,4),(3,5),(3,6)]
  let t : Plan:=fin2 0x01534 0x02163
  let rows : List (ℕ × (Cert 2 × ℕ)):=[]
  ⟨E,close E t (by decide +kernel) 7 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_003 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,7),(3,4),(5,6),(6,7)]
  let t : Plan:=sw 3 6 0 (fun | 4 => fin2 0x01564 0x02176 | 5 => fin2 0x01534 0x02176 | 7 => fin2 0x01734 0x02156 | _ => .finish [])
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(90,(c2_002,1070935975138701840)),(92,(c2_004,1070935975138701840)),(78,(c2_007,1070935974871314960)),(93,(c2_008,1070935975138701840)),(108,(c2_007,1070935975374631440)),(79,(c2_007,1070935974871253520)),(94,(c2_008,1070935975138640400)),(109,(c2_007,1070935975374570000))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_000 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,4),(1,2),(3,4),(5,6),(5,8),(6,7),(7,8)]
  let t : Plan:=sw 1 5 0 (fun | 2 => sw 3 7 0 (fun | 4 => fin2 0x02567 0x04785 | 6 => fin2 0x02587 0x04365 | 8 => fin2 0x02567 0x04385 | _ => .finish []) | 6 => sw 3 6 0 (fun | 1 => fin2 0x02134 0x05876 | 4 => fin2 0x02164 0x05876 | 7 => sw 7 1 3 (fun | 2 => fin2 0x02785 0x04316 | 6 => fin2 0x02134 0x05876 | 8 => fin2 0x02134 0x05816 | _ => .finish []) | _ => .finish []) | 8 => sw 3 8 0 (fun | 1 => fin2 0x02134 0x05678 | 4 => fin2 0x02184 0x05678 | 7 => sw 7 1 3 (fun | 2 => fin2 0x02765 0x04318 | 6 => fin2 0x02134 0x05618 | 8 => fin2 0x02134 0x05678 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(75,(c2_001,1070935962791719440)),(90,(c2_001,1070935966833979920)),(105,(c2_001,1070935971348099600)),(120,(c2_001,1070935975390360080)),(76,(c2_003,1070935962791719440)),(91,(c2_003,1070935966833979920)),(106,(c2_003,1070935971348099600)),(121,(c2_003,1070935975390360080)),(77,(c2_003,1070935962791719200)),(92,(c2_003,1070935966833979680)),(107,(c2_003,1070935971348099360)),(122,(c2_003,1070935975390359840)),(78,(c2_003,1070935962791580720)),(93,(c2_003,1070935966833841200)),(108,(c2_003,1070935971347960880)),(123,(c2_003,1070935975390221360)),(79,(c2_003,1070935962791580480)),(94,(c2_003,1070935966833840960)),(109,(c2_003,1070935971347960640)),(124,(c2_003,1070935975390221120))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_010 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,6),(0,7),(1,2),(1,6),(1,7),(3,4),(3,5),(4,5)]
  let t : Plan:=sw 2 3 0 (fun | 1 => sw 0 4 1 (fun | 5 => fin2 0x03416 0x05317 | 6 => fin2 0x03417 0x13546 | 7 => fin2 0x03416 0x13547 | _ => .finish []) | 4 => sw 0 5 1 (fun | 4 => fin2 0x03516 0x04217 | 6 => fin2 0x03517 0x12456 | 7 => fin2 0x03516 0x12457 | _ => .finish []) | 5 => sw 0 4 1 (fun | 5 => fin2 0x03416 0x05217 | 6 => fin2 0x03417 0x12546 | 7 => fin2 0x03416 0x12547 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(45,(c2_002,1070935974334513680)),(60,(c2_002,1070935974602945040)),(75,(c2_002,1070935974871314960)),(46,(c2_002,1070935974334513665)),(61,(c2_002,1070935974602945025)),(76,(c2_002,1070935974871314945)),(47,(c2_004,1070935974334513410)),(62,(c2_004,1070935974602944770)),(77,(c2_004,1070935974871314690)),(93,(c2_004,1070935975135625475)),(108,(c2_004,1070935975387283715)),(94,(c2_004,1070935975135621380)),(109,(c2_004,1070935975387279620)),(95,(c2_004,1070935975135555845)),(110,(c2_004,1070935975387214085))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_011 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,3),(0,7),(1,2),(3,4),(3,5),(3,6),(4,5),(6,7)]
  let t : Plan:=sw 0 4 1 (fun | 2 => sw 1 7 4 (fun | 0 => fin2 0x01243 0x35476 | 2 => fin2 0x03427 0x35476 | 6 => fin2 0x03547 0x12436 | _ => .finish []) | 5 => fin2 0x02143 0x05367 | 7 => fin2 0x02143 0x35476 | _ => .finish [])
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(61,(c2_007,1070935974602945025)),(76,(c2_007,1070935974871314945)),(91,(c2_004,1070935975135625475)),(62,(c2_007,1070935974602944770)),(77,(c2_007,1070935974871314690)),(92,(c2_004,1070935975134577155)),(109,(c2_004,1070935975390221360)),(110,(c2_004,1070935975389173040))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_012 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,6),(0,7),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5)]
  let t : Plan:=sw 1 4 0 (fun | 2 => fin2 0x02436 0x04537 | 3 => fin2 0x02136 0x04537 | 5 => sw 0 2 4 (fun | 1 => fin2 0x01536 0x02437 | 6 => fin2 0x02437 0x12635 | 7 => fin2 0x02436 0x12735 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(60,(c2_002,1070935974602741040)),(75,(c2_002,1070935974871176240)),(46,(c2_002,1070935974334513665)),(61,(c2_008,1070935974602945025)),(76,(c2_008,1070935974871314945)),(47,(c2_002,1070935974334513410)),(62,(c2_008,1070935974602944770)),(77,(c2_008,1070935974871314690))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
def c2_009 : Cert 2:=
  let E : Pairs:=[(0,1),(0,2),(0,6),(0,8),(1,2),(3,4),(3,5),(4,5),(6,7),(7,8)]
  let t : Plan:=sw 1 3 0 (fun | 2 => sw 4 7 3 (fun | 5 => fin2 0x02376 0x03578 | 6 => fin2 0x02378 0x03546 | 8 => fin2 0x02376 0x03548 | _ => .finish []) | 4 => sw 4 7 1 (fun | 5 => fin2 0x02176 0x03578 | 6 => fin2 0x02178 0x03546 | 8 => fin2 0x02176 0x03548 | _ => .finish []) | 5 => sw 5 7 1 (fun | 4 => fin2 0x02176 0x03478 | 6 => fin2 0x02178 0x03456 | 8 => fin2 0x02176 0x03458 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 2 × ℕ)):=[(45,(c2_001,1070935954201854480)),(60,(c2_001,1070935958496817680)),(75,(c2_001,1070935962791719440)),(46,(c2_003,1070935954201854465)),(61,(c2_003,1070935958496817665)),(76,(c2_003,1070935962791719425)),(106,(c2_010,1070935971363828240)),(47,(c2_003,1070935954201854210)),(62,(c2_003,1070935958496817410)),(77,(c2_003,1070935962791719170)),(107,(c2_010,1070935971363828000)),(93,(c2_011,1070935967085638160)),(108,(c2_012,1070935971363828240)),(123,(c2_011,1070935975138701840)),(94,(c2_011,1070935967085576720)),(109,(c2_012,1070935971363766800)),(124,(c2_011,1070935975138640400)),(95,(c2_011,1070935967084532240)),(110,(c2_012,1070935971362722320)),(125,(c2_011,1070935975137595920))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩
end BHP.FiveGame.Packed
open BHP.FiveGame.Packed
open SimpleGraph AlspachConjecture
open scoped Classical
theorem AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_case2Proof : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2:=⟨c2_000.property,c2_009.property⟩
end OMACombCase2
namespace OMACombCase3
section
namespace OMA.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*}
def route (a : V) : List V->V->Ms (Sym2 V)
  | [],b => {s(a,b)}
  | x :: xs,b => s(a,x) ::ₘ route x xs b
theorem aJ (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c:=by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route,ih]
theorem bl (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a:=by
  induction xs generalizing a b with
  | nil => simp [route,Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons,aJ,ih,route,route,add_comm,singleton_add]
    congr 1
    exact Sym2.eq_swap
theorem bS (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])):=by
  cases xs <;> rfl
theorem aM (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Ms (Sym2 V)) =
      route a xs b:=by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [bS]; exact congrArg (s(a,x) ::ₘ ·) (ih x)
theorem ar (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V),C.length = xs.length + 1 /\
      (C.edges : Ms (Sym2 V)) = route u xs u:=by
  have ht : (xs ++ [u]).Nodup:=by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2,fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj:=by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)),ht.isChain⟩
  let p:=Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u:=p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]):=by rw [show q.support = p.support from Walk.support_copy ..,Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1:=by
    have h:=q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle:=by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_,by omega⟩
    rw [Walk.isPath_def,q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup,List.tail_cons]
    exact ht
  refine ⟨⟨u,q,cyc⟩,hlen,?_⟩
  change (q.edges : Ms (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support,hsup,List.tail_cons,aM]
theorem aG [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V,(u :: xs).Nodup /\ 2 ≤ xs.length /\
      C.length = xs.length + 1 /\ (C.edges : Ms (Sym2 V)) = route u xs u /\
      ∀ x,x ∈ u :: xs ↔ x ∈ C.walk.support:=by
  let p:=C.walk.rotate u hu
  have h:=C.isCycle.rotate hu
  change p.IsCycle at h
  let xs:=p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]):=by
    rw [← p.cons_tail_support,← p.support_tail_of_not_nil h.not_nil,← p.tail.dropLast_support_concat]
  have hn:=h.nodup_dropLast_support
  rw [eqs,← List.cons_append,List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1:=by
    have e:=p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p,Nat.add_assoc] using e.symm
  have h3:=C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs,hn,by omega,hl,?_,?_⟩
  · change (C.walk.edges : Ms (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Ms (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support,eqs,List.tail_cons,aM]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs,or_comm]
theorem bt (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V),C.length = (A ++ v :: B).length + 1 /\
      (C.edges : Ms (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u):=by
  let orient (flag : Bool) (xs : List V):=if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs:=by
    cases flag <;> simp [orient]
  have hp:=(perm i A).append ((perm j B).cons v)
  obtain ⟨C,hlen,he⟩:=ar u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C,hlen.trans (congrArg (· + 1) hp.length_eq),?_⟩
  rw [he,aJ]
  cases i <;> cases j <;> simp [orient,bl]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
def pins {V : Type*} (pairs : List (V × V)) : List V:=
  pairs.flatMap fun p => [p.1,p.2]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V : Type*} [DecidableEq V]
def Outside (u v x : V) : Prop:=x ≠ u /\ x ≠ v
instance (u v x : V) : Decidable (Outside u v x):=inferInstanceAs (Decidable (_ /\ _))
def ad (u v x : V) (E : Ms (Sym2 V)) : ℕ:=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0
theorem ag (u v x : V) (E F : Ms (Sym2 V)) :
    ad u v x (E + F) = ad u v x E + ad u v x F:=by
  by_cases h : Outside u v x <;> simp [ad,h]
  omega
theorem aS {u v a x : V} (hne : u ≠ v)
    (ha : a = u \/ a = v) (hx : Outside u v x) (t : V) :
    ad u v t {s(a,x)} = if x = t then 1 else 0:=by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [ad,Outside,count_singleton,hne,Ne.symm hne] <;> grind
theorem aW {u v a b : V}
    (h : (Outside u v a /\ Outside u v b) \/
      ((a = u \/ a = v) /\ (b = u \/ b = v))) (t : V) :
    ad u v t {s(a,b)} = 0:=by
  simp [ad,Outside,count_singleton]
  unfold Outside at h
  grind
def inner (x : V) : List V->Ms (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys
omit [DecidableEq V] in
theorem bf (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys:=by
  induction ys generalizing a x with
  | nil => simp [route,inner,Sym2.eq_swap]
  | cons y ys ih =>
    rw [route,ih x y]
    simp [inner,add_comm]
structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V->Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a /\ Outside u v b) \/
    ((a = u \/ a = v) /\ (b = u \/ b = v)))->f s(a,b) = s(a,b)
  flip (a x : V) : (a = u \/ a = v)->Outside u v x->
    x ∈ S->f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u \/ a = v)->Outside u v x->
    x ∉ S->f s(a,x) = s(a,x)
theorem bs {u v x : V} {S : Set V} {f : Sym2 V->Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys,Outside u v t) :
    (inner x ys).map f = inner x ys:=by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner,map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp),h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
theorem bu {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys,Outside u v k) : ad u v t (inner x ys) = 0:=by
  induction ys generalizing x with
  | nil => simp [inner,ad]
  | cons y ys ih =>
    rw [inner,← singleton_add,ag,
      aW (Or.inl ⟨h _ (by simp),h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)),zero_add]
def aH (S : Set V) (ps : List (V × V)) : Prop:=
  ∀ p ∈ ps,p.1 ∈ S ↔ p.2 ∈ S
theorem bq {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u \/ a = v)
    (hb : b = u \/ b = v) (xs : List V) (outside : ∀ t ∈ xs,Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t,(pins ps).count t = ad u v t (route a xs b)) /\
      ∀ (S : Set V) (f : Sym2 V->Sym2 V),EdgeRule u v S f->aH S ps->
        ∃ i : Bool,(route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b:=by
  cases xs with
  | nil =>
    refine ⟨[],fun t => ?_,fun S f rule _ => ⟨false,?_⟩⟩
    · simp [route,pins,aW (Or.inr ⟨ha,hb⟩)]
    · simp [route,rule.fixed a b (Or.inr ⟨ha,hb⟩)]
  | cons x ys =>
    let y:=(x :: ys).getLast (by simp)
    have hx:=outside x (by simp)
    have hy:=outside y (List.getLast_mem _)
    refine ⟨[(x,y)],?_,?_⟩
    · intro t
      rw [bf,ag,ag,aS hne ha hx,
        aS hne hb hy,bu t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins,y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S:=hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true,?_⟩
        simp only [if_true,bf,Multiset.map_add,map_singleton]
        rw [rule.flip a x ha hx sel,rule.flip b y hb hy (hxy.mp sel),
          bs rule ys outside]
      · refine ⟨false,?_⟩
        simp only [Bool.false_eq_true,if_false,bf,Multiset.map_add,map_singleton]
        rw [rule.keep a x ha hx sel,rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          bs rule ys outside]
def bB (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop:=
  (∀ t,(pins ps).count t = ad u v t (C.edges : Ms (Sym2 V))) /\
  ∀ (S : Set V) (f : Sym2 V->Sym2 V),EdgeRule u v S f->aH S ps->
    ∃ C' : Cycle (completeGraph V),C'.length = C.length /\
      (C'.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map f
theorem aw {u v a b : V} (hne : u ≠ v)
    (order : (a = u /\ b = v) \/ (a = v /\ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps,bB u v C ps:=by
  have pa : a = u \/ a = v:=by tauto
  have pb : b = u \/ b = v:=by tauto
  have swapA : Equiv.swap u v a = b:=by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a:=by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs,nd,sz,len,ed,_⟩:=aG C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A,B,rfl⟩:=List.mem_iff_append.mp present
    have extA : ∀ t ∈ A,Outside u v t:=by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B,Outside u v t:=by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps,hp,sp⟩:=bq hne a b pa pb A extA
    obtain ⟨qs,hq,sq⟩:=bq hne b a pb pa B extB
    rw [aJ] at ed
    refine ⟨ps ++ qs,?_,?_⟩
    · intro t
      rw [ed,ag,← hp,← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i,hi⟩:=sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j,hj⟩:=sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C',hl,he⟩:=bt a b A B nd sz i j
      refine ⟨C',hl.trans len.symm,?_⟩
      rw [ed,Multiset.map_add,hi,hj,swapA,swapB,he]
  · have ext : ∀ t ∈ xs,Outside u v t:=by
      have:=(List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps,hp,sp⟩:=bq hne a a pa pa xs ext
    refine ⟨ps,fun t => ed ▸ hp t,?_⟩
    intro S f rule comp
    obtain ⟨i,hi⟩:=sp S f rule comp
    rw [ed,hi,swapA]
    cases i with
    | false => exact ⟨C,rfl,ed⟩
    | true =>
      obtain ⟨C',hl,he⟩:=ar b xs
        (List.nodup_cons.mpr ⟨present,(List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C',hl.trans len.symm,he⟩
theorem bV {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps,bB u v C ps:=by
  by_cases hu : u ∈ C.walk.support
  · exact aw hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact aw hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a /\ Outside u v b:=by
    have:=C.walk.fst_mem_support_of_mem_edges h
    have:=C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[],?_,?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges:=fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges:=fun h => (outside _ _ h).1.2 rfl
    simp [pins,ad,h₁,h₂]
  · intro S f rule _
    refine ⟨C,rfl,?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Ms (Sym2 V))]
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
theorem aY (con : G.Connected) (bound : ∀ v,G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y,y ≠ x /\ G.degree y = 1:=by
  classical
  let ends:=Finset.univ.filter (fun v => G.degree v = 1)
  have hL:=con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← G.edgeFinset_card] at hL
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have:=bound v <;> omega)
  rw [Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2:=by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y,hy,k,hodd⟩:=G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1:=by have:=bound y; omega
  have hxmem : x ∈ ends:=by simp [ends,hx]
  have he:=Finset.card_erase_of_mem hxmem
  have small:=Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y,⟨hy,hy1⟩,?_⟩
  rintro z ⟨hz,hz1⟩
  exact small z (by simp [ends,hz,hz1]) y (by simp [ends,hy,hy1])
theorem ay (bound : ∀ v,G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y,y ≠ x /\ G.Reachable x y /\ G.degree y = 1:=by
  classical
  let C:=G.connectedComponentMk x
  let : Fintype C:=Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val:=by
    have hs : G.neighborSet v.val ⊆ C.supp:=by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v:=v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C:=⟨x,rfl⟩
  obtain ⟨y,⟨hne,hy⟩,unique⟩:=aY C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val,⟨fun e => hne (Subtype.ext e),C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩,?_⟩
  rintro z ⟨hz,hr,hz1⟩
  let z' : C:=⟨z,ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e),(deg z').trans hz1⟩)
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open SimpleGraph
def av {V D : Type*} (label : D->V) (mate : D->D)
    (inv : Function.Involutive mate) (free : ∀ d,mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b:=match a,b with
    | .inl _,.inl _ => False
    | .inl x,.inr d | .inr d,.inl x => label d = x
    | .inr c,.inr d => mate c = d
  symm:=by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless:=by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d
theorem bN {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D->V) (mate : D->D) (inv : Function.Involutive mate)
    (free : ∀ d,mate d ≠ d)
    (count : V->ℕ) (hc : ∀ v,count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v,count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V,z ≠ w /\ count z = 1 /\ ∃ S : Set V,
      (∀ d,label d ∈ S ↔ label (mate d) ∈ S) /\
      ∀ x,count x = 1->(x ∈ S ↔ x = w \/ x = z):=by
  classical
  let G:=av label mate inv free
  have left (v : V) : G.degree (.inl v) = count v:=by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr):=by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G,av]
    rw [← G.card_neighborFinset_eq_degree,h,Finset.card_map,← hc]
  have right (d : D) : G.degree (.inr d) = 2:=by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d),Sum.inr (mate d)}:=by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G,av,eq_comm]
    rw [← G.card_neighborFinset_eq_degree,h]
    simp
  have hb : ∀ v,G.degree v ≤ 2:=by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y,⟨hne,hr,hy⟩,unique⟩:=ay G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z,fun h => hne (congrArg Sum.inl h),(left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)},?_,?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d):=rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)):=rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))):=rfl
      have h:=(h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h),(·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q),h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr
def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V:=
  if d.2 then pairs[d.1].1 else pairs[d.1].2
theorem cr {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v:=by
  rw [Finset.card_filter,Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n:=ps.length) (fun x => ∑ y : Bool,if pinAt (p :: ps) (x,y) = v then 1 else 0)]
    simp only [pinAt,Fin.getElem_fin,List.getElem_cons_succ,Fin.val_succ,
      Fin.val_zero,List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins,h₁,h₂] <;> omega
theorem az {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x,(pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z,z ≠ w /\ (pins pairs).count z = 1 /\ ∃ S : Set V,
      (∀ p ∈ pairs,p.1 ∈ S ↔ p.2 ∈ S) /\
      ∀ x,(pins pairs).count x = 1->(x ∈ S ↔ x = w \/ x = z):=by
  let mate (d : Fin pairs.length × Bool):=(d.1,!d.2)
  obtain ⟨z,hne,hz,S,hp,hs⟩:=bN (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (cr pairs x).symm)
    bound w hw
  refine ⟨z,hne,hz,S,?_,hs⟩
  intro p h
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem h
  exact hp (⟨i,hi⟩,true)
open Multiset
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*):=Ms (Cycle (completeGraph V))
def covered (P : Family V) : Ms (Sym2 V):=
  P.bind fun C => (C.edges : Ms (Sym2 V))
theorem aZ {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V),(∀ x,(pins ps).count x = ad u v x (covered P)) /\
      ∀ (S : Set V) (f : Sym2 V->Sym2 V),EdgeRule u v S f->aH S ps->
        ∃ P' : Family V,P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
          covered P' = (covered P).map f /\
          P.Rel (fun C D => D.length = C.length /\
            (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map f) P':=by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[],by simp [pins,ad,covered],fun _ _ _ _ => ⟨0,by simp,by simp [covered],.zero⟩⟩
  | cons C P ih =>
    obtain ⟨ps,hc,sc⟩:=bV hne C
    obtain ⟨qs,hp,sp⟩:=ih
    refine ⟨ps ++ qs,?_,?_⟩
    · intro x
      simp only [covered,cons_bind,ag,← hc,show ad u v x
        (P.bind fun c => (c.edges : Ms (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C',hC',eC'⟩:=sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P',hP',eP',related⟩:=sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P',by simp [hC',hP'],by
        simp only [covered,cons_bind,Multiset.map_add] at *
        rw [eC',eP'],.cons ⟨hC',eC'⟩ related⟩
noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V:=by
  classical
  exact if ∃ x ∈ e,Outside u v x /\ x ∈ S then e.map (Equiv.swap u v) else e
theorem ah (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S):=by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [edgeSwap,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap,Outside]
  · intro a x ha hx hs
    rw [edgeSwap,if_pos ⟨x,Sym2.mem_mk_right ..,hx,hs⟩,Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap,if_neg]
    rintro ⟨t,ht,ht',st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st
theorem ak (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S):=by
  classical
  let g:=Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x:=by
    by_cases e : x = u
    · simp [g,e,Outside]
    by_cases e' : x = v
    · simp [g,e',Outside]
    simp [g,Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V):=∃ x ∈ e,Outside u v x /\ x ∈ S
  have he : sel (e.map g) ↔ sel e:=by
    constructor
    · rintro ⟨x,hx,ho,hs⟩
      obtain ⟨y,hy,rfl⟩:=Sym2.mem_map.mp hx
      have h:=(outside y).mp ho
      exact ⟨y,hy,h,by simpa [g,Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x,hx,ho,hs⟩
      exact ⟨x,Sym2.mem_map.mpr ⟨x,hx,Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩,ho,hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g:=if_pos h
    rw [step,edgeSwap,if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e:=if_neg h
    rw [step,step]
theorem aN {u v : V} (S : Set V) (E : Ms (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e):=by
  let f:=edgeSwap u v S
  have inv:=ak u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))
theorem aC {u v : V} (E : Ms (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x,ad u v x E = 1->(x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T):=by
  classical
  let rS:=ah u v S
  let rT:=ah u v T
  have cross (a x : V) (ha : a = u \/ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)):=by
    by_cases e : ad u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h,rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h,rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁:=nodup_iff_count_le_one.mp hE s(u,x)
      have h₂:=nodup_iff_count_le_one.mp hE s(v,x)
      simp [ad,hx] at e
      have eq : E.count s(u,x) = E.count s(v,x):=by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx,rT.flip _ _ ha hx,rS.keep _ _ ha hx,
          rT.keep _ _ ha hx,hs,ht,not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [aN,aN]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩),rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a:=a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u \/ a = v) /\ (b = u \/ b = v):=by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both),rT.fixed _ _ (Or.inr both)]
theorem ap [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : ad u v w (covered P) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P) = 1 /\
      ∃ P' : Family V,(covered P').Nodup /\ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
        covered P' = (covered P).map (edgeSwap u v {w,z}) /\
        ∃ S : Set V,P.Rel (fun C D => D.length = C.length /\
          (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map (edgeSwap u v S)) P':=by
  obtain ⟨ps,hc,hp⟩:=aZ hne P
  have bound (x : V) : (pins ps).count x ≤ 2:=by
    rw [hc,ad]
    have h₁:=nodup_iff_count_le_one.mp pack s(u,x)
    have h₂:=nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z,hzw,hz,S,comp,ends⟩:=az ps bound w ((hc w).trans hw)
  obtain ⟨P',hl,he,related⟩:=hp S _ (ah u v S) comp
  refine ⟨z,hzw,(hc z).symm.trans hz,P',?_,hl,he.trans ?_,S,related⟩
  · rw [he,nodup_map_iff_of_injective (ak u v S).injective]
    exact pack
  · apply aC _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)
theorem ce [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : ad u v w (covered P) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P) = 1 /\
      ∃ P' : Family V,(covered P').Nodup /\ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
        covered P' = (covered P).map (edgeSwap u v {w,z}):=by
  obtain ⟨z,hz,hi,Q,nd,lQ,eQ,_⟩:=ap hne P pack w hw
  exact ⟨z,hz,hi,Q,nd,lQ,eQ⟩
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev ae (V : Type*) [Fintype V] [DecidableEq V] : Ms (Sym2 V):=
  (completeGraph V).edgeFinset.val
theorem aq (a b : V) :
    (ae V).count s(a,b) = if a = b then 0 else 1:=by
  by_cases h : a = b
  · simp [ae,h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)
theorem bL (u v : V) (S : Set V) : (ae V).map (edgeSwap u v S) = ae V:=by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [aN]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk,aq]
    · rfl
theorem cR {u v : V} (hne : u ≠ v) (P : Family V) (E : Ms (Sym2 V))
    (full : covered P + E = ae V) (w : V) (hw : ad u v w E = 1) :
    ∃ z,z ≠ w /\ ad u v z E = 1 /\ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\ covered P' + E.map (edgeSwap u v {w,z}) = ae V:=by
  have pack : (covered P).Nodup:=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h:=nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (ae V).count e ≤ 1 at h
      rw [← full,count_add] at h
      omega
  have diff (x : V) : ad u v x E = 1 ↔ ad u v x (covered P) = 1:=by
    by_cases hx : Outside u v x
    · have h:=congrArg (ad u v x) full
      rw [ag] at h
      have ht : ad u v x (ae V) = 2:=by
        simp [ad,hx,aq,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [ad,hx]
  obtain ⟨z,hz,h1,P',_,hl,hp⟩:=ce hne P pack w ((diff w).mp hw)
  exact ⟨z,hz,(diff z).mpr h1,P',hl,by rw [hp,← Multiset.map_add,full,bL]⟩
end OMA.AlspachSwitch
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
def ba {V : Type*} (U : Set V) (C D : Cycle (completeGraph V)) : Prop:=
  C.length = D.length /\
  (∀ x ∈ U,x ∈ C.walk.support ↔ x ∈ D.walk.support) /\
  (∀ x ∈ U,∀ y ∈ U,s(x,y) ∈ C.edges ↔ s(x,y) ∈ D.edges)
theorem aI {V : Type*} [DecidableEq V] {u v x : V}
    (hx : Outside u v x) (S : Set V) (e : Sym2 V) : x ∈ edgeSwap u v S e ↔ x ∈ e:=by
  classical
  rw [edgeSwap]
  split
  · rw [Sym2.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have fix:=Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      exact (Equiv.swap u v).injective (h.trans fix.symm) ▸ hy
    · exact fun h => ⟨x,h,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
  · rfl
theorem aT {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map (edgeSwap u v S)) :
    ba {t | Outside u v t} C D:=by
  refine ⟨hl.symm,?_,?_⟩
  · intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil D.isCycle.not_nil]
    change (∃ e ∈ (C.edges : Ms (Sym2 V)),x ∈ e) ↔ ∃ e ∈ (D.edges : Ms (Sym2 V)),x ∈ e
    rw [he]
    constructor
    · rintro ⟨e,em,xe⟩
      exact ⟨_,mem_map_of_mem _ em,(aI hx S e).mpr xe⟩
    · rintro ⟨e,em,xe⟩
      obtain ⟨i,hi,rfl⟩:=mem_map.mp em
      exact ⟨i,hi,(aI hx S i).mp xe⟩
  · intro x hx y hy
    change s(x,y) ∈ (C.edges : Ms (Sym2 V)) ↔ s(x,y) ∈ (D.edges : Ms (Sym2 V))
    rw [he]
    have fix:=(ah u v S).fixed x y (.inl ⟨hx,hy⟩)
    constructor
    · intro h
      exact fix ▸ mem_map_of_mem _ h
    · intro h
      obtain ⟨e,he',eq⟩:=mem_map.mp h
      exact (ak u v S).injective (eq.trans fix.symm) ▸ he'
def am {V : Type*} [DecidableEq V] (u v : V) (C D : SimpleGraph.Cycle (completeGraph V)):=
  ba {t | Outside u v t} C D /\
  ∀ e ∈ D.edges,e ∈ C.edges \/ e.map (Equiv.swap u v) ∈ C.edges
theorem an {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : SimpleGraph.Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map (edgeSwap u v S)) :
    am u v C D:=by
  classical
  refine ⟨aT S C D hl he,?_⟩
  intro e hm
  change e ∈ (D.edges : Ms (Sym2 V)) at hm
  rw [he] at hm
  obtain ⟨a,ha,rfl⟩:=mem_map.mp hm
  rw [edgeSwap]
  split
  · right
    induction a using Sym2.ind with
    | h x y => simpa using ha
  · exact Or.inl ha
theorem aD {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (P : Family V) (pack : (covered P).Nodup) (w : V)
    (hw : ad u v w (covered P) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P) = 1 /\ ∃ Q : Family V,
      (covered Q).Nodup /\ covered Q = (covered P).map (edgeSwap u v {w,z}) /\
      P.Rel (am u v) Q:=by
  obtain ⟨z,ne,hi,Q,nd,_,eQ,S,rel⟩:=ap hne P pack w hw
  refine ⟨z,ne,hi,Q,nd,eQ,?_⟩
  exact rel.mono (fun _ _ _ _ step => an S _ _ step.1 step.2)
end BHP
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
theorem bA (u v : V) (M : Ms (Sym2 V)) (mate : V->V)
    (inv : Function.Involutive mate) (free : ∀ a,mate a ≠ a)
    (edge : ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V),(∀ t,(pins ps).count t = ad u v t M) /\
      ∀ S,aH S ps->
        M.map (edgeSwap u v S) = M \/ M.map (edgeSwap u v S) = M.map (Sym2.map (Equiv.swap u v)):=by
  classical
  let ps : List (V × V):=if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u:=⟨fun h => h ▸ inv u,fun h => h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,pins,ad,edge,symm.mp h,Outside]
      grind
    · have h':=mt symm.mpr h
      by_cases ht : Outside u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,pins,ad,ht,edge,hu,hv,ht.2]
      · unfold Outside at ht
        have hu:=free u
        have hv:=free v
        rcases (show t = u \/ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,pins,ad,Outside,h',hu,hv]
  · intro S comp
    have agree : mate u ≠ v->(mate u ∈ S ↔ mate v ∈ S):=by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on:=mate u ∈ S /\ mate u ≠ v
    let perm : V ≃ V:=if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u \/ a = v) (hx : Outside u v x) (hm : s(a,x) ∈ M) :
        edgeSwap u v S s(a,x) = s(perm a,perm x):=by
      have hc:=count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x:=by split at hc <;> simp_all
      have h : mate u ≠ v:=by rcases ha with rfl|rfl <;> grind [Outside]
      have iffS : x ∈ S ↔ on:=by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,agree h]
      have px : perm x = x:=by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(ah u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(ah u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have mapped : M.map (edgeSwap u v S) = M.map (Sym2.map perm):=by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
        · rw [(ah ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a:=a)] at hm ⊢
          rw [Sym2.eq_swap (a:=perm a)]
          exact cross b a (by unfold Outside at hb; tauto) ha hm
        · exact cross a b (by unfold Outside at ha; tauto) hb hm
        · have aa : a = u \/ a = v:=by unfold Outside at ha; tauto
          have bb : b = u \/ b = v:=by unfold Outside at hb; tauto
          rw [(ah ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b:=by
            rintro rfl
            have:=count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using mapped)
    · exact Or.inl (by simpa [perm,h] using mapped)
theorem as [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M : Ms (Sym2 V)) (mate : V->V) (inv : Function.Involutive mate)
    (free : ∀ a,mate a ≠ a) (edge : ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (covered P + M).Nodup) (w : V) (hw : ad u v w (covered P + M) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P + M) = 1 /\ ∃ Q N,
      P.Rel (am u v) Q /\
      (N = M \/ N = M.map (Sym2.map (Equiv.swap u v))) /\
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}):=by
  obtain ⟨cs,hc,changeC⟩:=aZ hne P
  obtain ⟨ms,hm,changeM⟩:=bA u v M mate inv free edge
  have counts (t) : (pins (cs ++ ms)).count t = ad u v t (covered P + M):=by
    rw [ag,← hc,← hm]
    simp [pins]
  have bound (t) : (pins (cs ++ ms)).count t ≤ 2:=by
    rw [counts,ad]
    have h₁:=nodup_iff_count_le_one.mp nd s(u,t)
    have h₂:=nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩:=az _ bound w ((counts w).trans hw)
  obtain ⟨Q,_,eq,rel⟩:=changeC S _ (ah ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (edgeSwap u v S),
    rel.mono (fun _ _ _ _ h => an S _ _ h.1 h.2),
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq,← Multiset.map_add]
  apply aC _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)
end BHP
end
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
def af (M : Ms (Sym2 V)) : Prop:=
  M = 0 \/ ∃ mate : V->V,Function.Involutive mate /\ (∀ a,mate a ≠ a) /\
    ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0
theorem aX {M : Ms (Sym2 V)} (h : af M) (g : V ≃ V) :
    af (M.map (Sym2.map g)):=by
  rcases h with rfl|⟨m,hi,hf,he⟩
  · exact Or.inl (by simp)
  refine Or.inr ⟨fun x => g (m (g.symm x)),fun x => by simp [hi _],
    fun x h => hf (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩:=g.surjective a
  obtain ⟨b,rfl⟩:=g.surjective b
  rw [← Sym2.map_mk g a b,count_map_eq_count' _ M (Sym2.map.injective g.injective),he]
  simp
theorem be [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M E : Ms (Sym2 V)) (matchOK : af M)
    (full : (covered P + M) + E = ae V) (w : V) (hw : ad u v w E = 1) :
    ∃ z,z ≠ w /\ ad u v z E = 1 /\ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
      P.Rel (am u v) Q /\
      (N = M \/ N = M.map (Sym2.map (Equiv.swap u v))) /\
      (covered Q + N) + E.map (edgeSwap u v {w,z}) = ae V:=by
  have nd : (covered P + M).Nodup:=
    nodup_of_le (show covered P + M ≤ ae V by rw [← full]; exact Multiset.le_add_right ..)
      (completeGraph V).edgeFinset.nodup
  have diff (x) : ad u v x E = 1 ↔ ad u v x (covered P + M) = 1:=by
    by_cases hx : Outside u v x
    · have h:=congrArg (ad u v x) full
      rw [ag] at h
      have ht : ad u v x (ae V) = 2:=by
        simp [ad,hx,aq,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [ad,hx]
  have chooseSwitch : ∃ z,z ≠ w /\ ad u v z (covered P + M) = 1 /\ ∃ Q N,
      P.Rel (am u v) Q /\
      (N = M \/ N = M.map (Sym2.map (Equiv.swap u v))) /\
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}):=by
    rcases matchOK with rfl|⟨m,inv,free,edge⟩
    · simp only [add_zero,Multiset.map_zero,or_self] at nd diff ⊢
      obtain ⟨z,zw,hz,Q,_,eq,rel⟩:=aD hne P nd w ((diff w).mp hw)
      exact ⟨z,zw,hz,Q,0,rel,rfl,by simpa using eq⟩
    · exact as hne P M m inv free edge nd w ((diff w).mp hw)
  obtain ⟨z,hz,hi,Q,N,rel,hm,eq⟩:=chooseSwitch
  have lengths {A B : Family V} (h : A.Rel (am u v) B) :
      B.map SimpleGraph.Cycle.length = A.map SimpleGraph.Cycle.length:=by
    induction h with
    | zero => rfl
    | cons a _ ih => simp only [map_cons,a.1.1,ih]
  exact ⟨z,hz,(diff z).mpr hi,Q,N,lengths rel,rel,hm,
    by rw [eq,← Multiset.map_add,full,bL]⟩
end BHP
end
section
namespace OMA.AlspachSwitch
open Multiset
def ai {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V->Sym2 V:=
  Sym2.lift ⟨fun a b =>
    if a = w \/ a = z \/ b = w \/ b = z then s(Equiv.swap u v a,Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w \/ a = z \/ b = w \/ b = z
      · rw [if_pos h,if_pos (by tauto),Sym2.eq_swap]
      · rw [if_neg h,if_neg (by tauto),Sym2.eq_swap]⟩
theorem bw {V W : Type*} (f : V->W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b):=by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route,ih]
theorem bd {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Ms (Sym2 V)) :
    (E.map (Sym2.map f)).map (ai (f u) (f v) (f w) (f z)) =
      (E.map (ai u v w z)).map (Sym2.map f):=by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x):=by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def,hx,hy,f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply,Sym2.map_mk,ai,Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
theorem bh (f : V ↪ W) (u v x : V) (E : Ms (Sym2 V)) :
    ad (f u) (f v) (f x) (E.map (Sym2.map f)) = ad u v x E:=by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x:=by
    simp [Outside]
  unfold ad
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))
omit [DecidableEq V] in
theorem aA (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Ms (Sym2 V)) :
    ad (f u) (f v) x (E.map (Sym2.map f)) = 0:=by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f):=by
    rintro h
    obtain ⟨e,_,he⟩:=Multiset.mem_map.mp h
    have hm : x ∈ e.map f:=he ▸ Sym2.mem_mk_right ..
    obtain ⟨b,_,e⟩:=Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [ad,count_eq_zero_of_notMem (no u),count_eq_zero_of_notMem (no v)]
theorem bv {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = ai u v w z:=by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap,Sym2.mem_iff,Set.mem_insert_iff,Set.mem_singleton_iff,
      ai,Sym2.lift_mk,Sym2.map_mk]
    split <;> split <;> first | rfl | grind
end OMA.AlspachSwitch
end
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
theorem aU [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Ms (Sym2 V)) (hw : ad u v w E = 1) (D : Ms (Sym2 W))
    (clear : ∀ t,ad (f u) (f v) t D = 0)
    (fixed : ∀ S,D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (M : Ms (Sym2 W)) (hm : af M)
    (full : (covered P + M) + (E.map (Sym2.map f) + D) = ae W) :
    ∃ z,z ≠ w /\ ad u v z E = 1 /\ ∃ (P' : Family W) (N : Ms (Sym2 W)),
      (N = M \/ N = M.map (Sym2.map (Equiv.swap (f u) (f v)))) /\
      P.Rel (am (f u) (f v)) P' /\
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
      (covered P' + N) + ((E.map (ai u v w z)).map (Sym2.map f) + D) = ae W:=by
  have h (t : V) : ad (f u) (f v) (f t) (E.map (Sym2.map f) + D) = ad u v t E:=by
    rw [ag,clear,bh,Nat.add_zero]
  obtain ⟨x,hne',hx,P',N,hl,rel,hN,hf⟩:=be (fun e => hne (f.injective e)) P M _ hm full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f:=by
    by_contra off
    rw [ag,clear,aA f u v x off E] at hx
    omega
  obtain ⟨z,rfl⟩:=inside
  have hz:=(h z).symm.trans hx
  have out (t : V) (ht : ad u v t E = 1) : Outside (f u) (f v) (f t):=by
    have base : Outside u v t:=by
      by_contra bad
      simp [ad,bad] at ht
    exact ⟨fun e => base.1 (f.injective e),fun e => base.2 (f.injective e)⟩
  refine ⟨z,fun e => hne' (congrArg f e),hz,P',N,hN,rel,hl,?_⟩
  rwa [Multiset.map_add,fixed,bv (out w hw) (out z hz),bd] at hf
end BHP
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
theorem bp {V : Type*} [Fintype V] [DecidableEq V] (g : V ≃ V)
    (M N : Ms (Sym2 V)) (C : Family V) (hn : N = M \/ N = M.map (Sym2.map g))
    (full : covered C + N = ae V) :
    ∃ D : Family V,covered D + M = ae V /\
      D.map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length:=by
  rcases hn with rfl|rfl
  · exact ⟨C,full,rfl⟩
  let f : completeGraph V →g completeGraph V:=⟨g.symm,fun h => g.symm.injective.ne h⟩
  have inj : Function.Injective f:=g.symm.injective
  let lift (c : SimpleGraph.Cycle (completeGraph V)) : SimpleGraph.Cycle (completeGraph V):=
    ⟨f c.base,c.walk.map f,(Walk.isCycle_map_iff_of_injective inj).mpr c.isCycle⟩
  have lengths : (C.map lift).map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length:=by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk
  have cov (P : Family V) : covered (P.map lift) =
      (covered P).map (Sym2.map g.symm):=by
    induction P using Multiset.induction_on with
    | empty => simp [covered]
    | cons c P ih =>
      rw [map_cons,show covered (lift c ::ₘ _) = _ from cons_bind ..,
        show covered (c ::ₘ P) = _ from cons_bind ..,Multiset.map_add]
      change _ + covered (P.map lift) = _ + (covered P).map _
      rw [← ih]
      exact congrArg (· + covered (P.map lift))
        (congrArg (fun l : List (Sym2 V) => (l : Ms (Sym2 V))) (Walk.edges_map f c.walk))
  refine ⟨_,?_,lengths⟩
  rw [cov]
  have cancel : (M.map (Sym2.map g)).map (Sym2.map g.symm) = M:=by
    rw [Multiset.map_map]
    simp [Sym2.map_map]
  rw [← cancel,← Multiset.map_add,full]
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    have eq : Sym2.map g.symm s(g a,g b) = s(a,b):=by simp
    rw [← eq,count_map_eq_count' _ _ (Sym2.map.injective g.symm.injective),eq,aq,aq]
    simp
end BHP
end
section
namespace BHP.FiveGame
open Multiset SimpleGraph OMA.AlspachSwitch
abbrev W:=Fin 15
abbrev Pairs:=List (W × W)
def ed (p : W × W) : Sym2 W:=s(p.1,p.2)
def graph (L : Pairs) : Ms (Sym2 W):=↑(L.map ed)
def ord (a b : W) : W × W:=if a ≤ b then (a,b) else (b,a)
theorem ed_ord (a b : W) : ed (ord a b) = s(a,b):=by
  rw [ord]; split <;> first | rfl | exact Sym2.eq_swap
def relabel (f : W->W) (p : W × W):=ord (f p.1) (f p.2)
theorem bK (f : W->W) (L : Pairs) :
    graph (L.map (relabel f)) = (graph L).map (Sym2.map f):=by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  exact ed_ord (f u) (f v)
def aO (a b w z : W) (p : W × W) : W × W:=
  if p.1 = w \/ p.1 = z \/ p.2 = w \/ p.2 = z then
    ord (Equiv.swap a b p.1) (Equiv.swap a b p.2) else p
theorem bP (L : Pairs) (a b w z : W) :
    graph (L.map (aO a b w z)) = (graph L).map (ai a b w z):=by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  change ed (aO a b w z (u,v)) = ai a b w z s(u,v)
  simp only [aO,ai,Sym2.lift_mk]
  split <;> first | exact ed_ord .. | rfl
def aL (L : Pairs) (a b : W):=L.countP fun p =>
  (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)
theorem bR (L : Pairs) (a b : W) : aL L a b = (graph L).count s(a,b):=by
  induction L with
  | nil => simp [aL,graph]
  | cons p ps ih =>
    simp only [aL,List.countP_cons] at ih ⊢
    rw [show graph (p::ps) = ed p ::ₘ graph ps from rfl,count_cons,← ih]
    rcases p with ⟨u,v⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ed,Sym2.eq_iff]
    grind
def one (L : Pairs) (a b x : W):=
  x != a && x != b && aL L a x + aL L b x == 1
theorem one_iff (L : Pairs) (a b x : W) :
    one L a b x = true ↔ ad a b x (graph L) = 1:=by
  simp only [one,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,bR,ad,Outside]
  by_cases h : x ≠ a /\ x ≠ b <;> simp [h]
def al (a : W) : List W->W->Pairs
  | [],b => [ord a b]
  | x::xs,b => ord a x :: al x xs b
theorem bn (a b : W) (xs : List W) : graph (al a xs b) = route a xs b:=by
  induction xs generalizing a with
  | nil => simp [graph,al,route,ed_ord]
  | cons x xs ih =>
    change ed (ord a x) ::ₘ graph (al x xs b) = _
    rw [ed_ord,ih,route]
structure Five where
  root : W
  tail : List W
def good (p : Five):=decide ((p.root :: p.tail).Nodup /\ p.tail.length = 4)
def draw (ps : List Five):=ps.flatMap fun p => al p.root p.tail p.root
theorem bD {V : Type*} (f : W ↪ V) (ps : List Five) (ok : ps.all good = true) :
    ∃ Q : Family V,Q.map SimpleGraph.Cycle.length = replicate ps.length 5 /\
      covered Q = (graph (draw ps)).map (Sym2.map f):=by
  induction ps with
  | nil => exact ⟨0,by simp,by simp [covered,draw,graph]⟩
  | cons p ps ih =>
    obtain ⟨valid,rest⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨nd,size⟩:=of_decide_eq_true valid
    obtain ⟨R,lR,eR⟩:=ih rest
    obtain ⟨C,lC,eC⟩:=ar (f p.root) (p.tail.map f) ((List.nodup_map_iff f.injective).mpr nd)
      (by simp [size])
    refine ⟨C ::ₘ R,by simp [lC,size,lR],?_⟩
    have add : graph (draw (p::ps)) = graph (al p.root p.tail p.root) + graph (draw ps):=by
      simp [draw,graph]
    rw [add,Multiset.map_add,bn,bw,← eR,← eC]
    exact cons_bind ..
def Wins (m : ℕ) (E : Ms (Sym2 W)):=∀ {n : ℕ} (f : W ↪ Fin n)
    (P : Family (Fin n)) (M : Ms (Sym2 (Fin n))),af M->
    (covered P + M) + E.map (Sym2.map f) = ae (Fin n)->
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length
def pbit (p : W × W) : ℕ:=15 * p.1.val + p.2.val
theorem dl {p q : W × W} (h : pbit p = pbit q) : p = q:=by
  have hp1:=p.1.isLt; have hp2:=p.2.isLt
  have hq1:=q.1.isLt; have hq2:=q.2.isLt
  simp only [pbit] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
def addMask : Option ℕ->W × W->Option ℕ
  | none,_ => none
  | some m,p =>
    if p.1 == p.2 then none
    else
      let k:=pbit p
      if m.testBit k then none else some (m ||| (1 <<< k))
def bz (L : Pairs) : Option ℕ:=L.foldl addMask (some 0)
theorem cj (L : Pairs) : L.foldl addMask none = none:=by
  induction L with
  | nil => rfl
  | cons _ _ ih => exact ih
theorem ch (L : Pairs) (m0 m : ℕ)
    (h : L.foldl addMask (some m0) = some m) :
    L.Nodup /\ (∀ p ∈ L,p.1 ≠ p.2 /\ m0.testBit (pbit p) = false) /\
      ∀ k,m.testBit k = (m0.testBit k || decide (∃ p ∈ L,pbit p = k)):=by
  induction L generalizing m0 with
  | nil =>
    cases h
    exact ⟨List.nodup_nil,fun _ hp => (by cases hp),fun k => by simp⟩
  | cons p ps ih =>
    simp only [List.foldl_cons,addMask] at h
    split at h
    · rw [cj] at h; cases h
    · split at h
      · rw [cj] at h; cases h
      · rename_i hne htb
        have hne' : p.1 ≠ p.2:=by simpa using hne
        have htb' : m0.testBit (pbit p) = false:=by simpa using htb
        obtain ⟨hnd,hmem,hbit⟩:=ih (m0 ||| (1 <<< pbit p)) h
        have hnotmem : p ∉ ps:=by
          intro hp
          have h1:=(hmem p hp).2
          simp [Nat.testBit_or,Nat.testBit_shiftLeft] at h1
        refine ⟨List.nodup_cons.mpr ⟨hnotmem,hnd⟩,?_,?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hne',htb'⟩
          · obtain ⟨hq1,hq2⟩:=hmem q hq
            simp only [Nat.testBit_or,Bool.or_eq_false_iff] at hq2
            exact ⟨hq1,hq2.1⟩
        · intro k
          rw [hbit k,Nat.testBit_or,Nat.testBit_shiftLeft]
          by_cases hk : pbit p = k
          · subst hk; simp
          · have hlt : ¬ (k ≥ pbit p /\ (1 : ℕ).testBit (k - pbit p) = true):=by
              intro ⟨hge,h1⟩
              have : k - pbit p = 0:=by
                by_contra h0
                have : (1 : ℕ).testBit (k - pbit p) = false:=by
                  rw [Nat.testBit_eq_decide_div_mod_eq]
                  have : 1 / 2 ^ (k - pbit p) = 0:=Nat.div_eq_of_lt (Nat.one_lt_two_pow h0)
                  simp [this]
                rw [this] at h1; cases h1
              omega
            have hfalse : (decide (pbit p ≤ k) && (1 : ℕ).testBit (k - pbit p)) = false:=by
              cases h1 : decide (pbit p ≤ k) <;> cases h2 : (1 : ℕ).testBit (k - pbit p) <;> simp_all; omega
            rw [hfalse,Bool.or_false]
            congr 1
            simp only [decide_eq_decide]
            constructor
            · rintro ⟨q,hq,hqk⟩; exact ⟨q,List.mem_cons_of_mem _ hq,hqk⟩
            · rintro ⟨q,hq,hqk⟩
              rcases List.mem_cons.mp hq with rfl | hq
              · exact (hk hqk).elim
              · exact ⟨q,hq,hqk⟩
theorem cJ {Q R : Pairs} {m : ℕ} (hQ : bz Q = some m) (hR : bz R = some m) :
    Q.Perm R:=by
  obtain ⟨ndQ,_,bitQ⟩:=ch Q 0 m hQ
  obtain ⟨ndR,_,bitR⟩:=ch R 0 m hR
  refine (List.perm_ext_iff_of_nodup ndQ ndR).mpr fun p => ?_
  have h1:=bitQ (pbit p)
  have h2:=bitR (pbit p)
  rw [h1] at h2
  simp only [Nat.zero_testBit,Bool.false_or,decide_eq_decide] at h2
  constructor
  · intro hp
    obtain ⟨q,hq,hqp⟩:=h2.mp ⟨p,hp,rfl⟩
    exact dl hqp ▸ hq
  · intro hp
    obtain ⟨q,hq,hqp⟩:=h2.mpr ⟨p,hp,rfl⟩
    exact dl hqp ▸ hq
theorem cF (L : Pairs) (m0 : ℕ) (hnd : L.Nodup)
    (hmem : ∀ p ∈ L,p.1 ≠ p.2 /\ m0.testBit (pbit p) = false) :
    ∃ m,L.foldl addMask (some m0) = some m:=by
  induction L generalizing m0 with
  | nil => exact ⟨m0,rfl⟩
  | cons p ps ih =>
    obtain ⟨hnp,hnd'⟩:=List.nodup_cons.mp hnd
    obtain ⟨hne,htb⟩:=hmem p (List.mem_cons_self ..)
    simp only [List.foldl_cons,addMask,beq_iff_eq,hne,↓reduceIte,htb,Bool.false_eq_true]
    apply ih (m0 ||| (1 <<< pbit p)) hnd'
    intro q hq
    obtain ⟨hq1,hq2⟩:=hmem q (List.mem_cons_of_mem _ hq)
    refine ⟨hq1,?_⟩
    rw [Nat.testBit_or,hq2,Bool.false_or,Nat.testBit_shiftLeft]
    have hneq : pbit q ≠ pbit p:=fun heq => hnp (dl heq ▸ hq)
    by_cases hle : pbit p ≤ pbit q
    · have h0 : pbit q - pbit p ≠ 0:=by omega
      have : (1 : ℕ).testBit (pbit q - pbit p) = false:=by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ (pbit q - pbit p) = 0:=Nat.div_eq_of_lt (Nat.one_lt_two_pow h0)
        simp [this]
      simp [this]
    · simp [hle]
theorem cP (L : Pairs) (hnd : L.Nodup) (hdiag : ∀ p ∈ L,p.1 ≠ p.2) :
    ∃ m,bz L = some m:=
  cF L 0 hnd (fun p hp => ⟨hdiag p hp,Nat.zero_testBit _⟩)
inductive Plan where
  | finish (words : List Five)
  | switch (a b w : W) (next : W->Plan)
def Plan.check (m : ℕ) (E : Pairs) : Plan->Bool
  | .finish ps => (ps.length == m) && ps.all good &&
      match bz E,bz (draw ps) with
      | some m1,some m2 => m1 == m2
      | _,_ => false
  | .switch a b w next => a != b && one E a b w &&
      (List.finRange 15).all fun z => z == w || !(one E a b z) ||
        (next z).check m (E.map (aO a b w z))
theorem Plan.sound (m : ℕ) (p : Plan) (E : Pairs) (ok : p.check m E = true) : Wins m (graph E):=by
  intro n f P M hm full
  induction p generalizing E P M with
  | finish ps =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨len,valid⟩,hm⟩:=ok
    have perm : E.Perm (draw ps):=by
      cases h1 : bz E <;> cases h2 : bz (draw ps) <;> simp_all
      exact cJ h1 (hm ▸ h2)
    obtain ⟨Q,lQ,eQ⟩:=bD f ps valid
    have g : graph E = graph (draw ps):=Quot.sound (perm.map _)
    refine ⟨Q+P,?_,by rw [Multiset.map_add,lQ,len]⟩
    rw [show covered (Q+P) = covered Q + covered P by simp [covered],eQ,← g]
    convert full using 1
    ac_rfl
  | switch a b w next ih =>
    simp only [check,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨z,zw,hi,Q,N,hN,_,lQ,eQ⟩:=aU f a b w ok.1.1 (graph E)
      ((one_iff ..).mp ok.1.2) 0 (by simp [ad]) (by simp) P M hm (by simpa using full)
    have branch:=List.all_eq_true.mp ok.2 z (List.mem_finRange z)
    have goodN : af N:=hN.elim (fun h => h ▸ hm) (fun h => h ▸ aX hm _)
    obtain ⟨R,eR,lR⟩:=ih z _ (by simpa [zw,(one_iff ..).mpr hi] using branch) Q N goodN
      (by simpa only [bP,add_zero] using eQ)
    obtain ⟨S,eS,lS⟩:=bp _ M N R hN eR
    exact ⟨S,eS,by rw [lS,lR,lQ]⟩
end BHP.FiveGame
end
section
namespace OMA.AlspachSwitch
theorem cp {n k : ℕ} (front : List (Fin n)) (nodup : front.Nodup)
    (S : Fs (Fin n)) (sub : front.toFinset ⊆ S) (small : S.card ≤ k) (kn : k ≤ n) :
    ∃ f : Fin k ↪ Fin n,(∀ (i : ℕ) (hi : i < front.length),
      ∃ h : i < k,f ⟨i,h⟩ = front[i]) /\ ∀ x ∈ S,x ∈ Set.range f:=by
  classical
  obtain ⟨U,hSU,_,hk⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ S) small
    (by simpa using kn)
  let rem:=U \ front.toFinset
  let names:=front ++ rem.toList
  have subU : front.toFinset ⊆ U:=sub.trans hSU
  have nr : names.Nodup:=by
    rw [List.nodup_append]
    refine ⟨nodup,rem.nodup_toList,?_⟩
    intro x hx y hy e
    subst y
    exact (Finset.mem_sdiff.mp ((Finset.mem_toList).mp hy)).2 (List.mem_toFinset.mpr hx)
  have len : names.length = k:=by
    simp only [names,List.length_append,Finset.length_toList,rem,
      Finset.card_sdiff_of_subset subU,List.toFinset_card_of_nodup nodup,hk]
    have hle:=Finset.card_le_card subU
    rw [List.toFinset_card_of_nodup nodup,hk] at hle
    omega
  let f : Fin k ↪ Fin n:=
    ⟨fun i => names.get (i.cast len.symm),fun i j h => Fin.ext (congrArg (fun t : Fin names.length => t.val) (nr.injective_get h))⟩
  refine ⟨f,?_,?_⟩
  · intro i hi
    have hi' : i < k:=by rw [← len]; exact Nat.lt_of_lt_of_le hi (by simp [names])
    exact ⟨hi',by simp [f,names,List.getElem_append_left hi]⟩
  · intro x hx
    have mem : x ∈ names:=by
      by_cases h : x ∈ front
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨hSU hx,by simpa using h⟩))
    obtain ⟨i,hi,e⟩:=List.getElem_of_mem mem
    exact ⟨⟨i,by omega⟩,e⟩
end OMA.AlspachSwitch
end
section
namespace BHP.FiveGame
open SimpleGraph Multiset OMA.AlspachSwitch
def Simple (E : Ms (Sym2 W)):=E.Nodup /\ ∀ e ∈ E,¬e.IsDiag
def rename (E : Ms (Sym2 W)) (f : W->W):=E.map (Sym2.map f)
def Closed (m : ℕ) (L : Pairs):=∀ f : W->W,Simple (rename (graph L) f)->Wins m (rename (graph L) f)
def merge (i j x : W):=if x = j then i else x
theorem bk (E : Ms (Sym2 W)) (f g : W->W) :
    rename (rename E f) g = rename E (g ∘ f):=by
  simp only [rename,Multiset.map_map,Function.comp_def,Sym2.map_map]
end BHP.FiveGame
end
namespace BHP.FiveGame.Packed
def decE : ℕ->ℕ->Pairs
  | 0,_ => []
  | k + 1,n => (Fin.ofNat 15 (n / 16 % 16),Fin.ofNat 15 (n % 16)) :: decE k (n / 256)
def maxV (L : Pairs) : ℕ:=L.foldl (fun m p => max m (max p.1.val p.2.val)) 0
theorem maxV_le (L : Pairs) (m : ℕ) :
    ∀ p ∈ L,p.1.val ≤ L.foldl (fun m p => max m (max p.1.val p.2.val)) m /\
      p.2.val ≤ L.foldl (fun m p => max m (max p.1.val p.2.val)) m:=by
  induction L generalizing m with
  | nil => intro p hp; cases hp
  | cons q qs ih =>
    intro p hp
    have hge : ∀ (a : ℕ) (l : Pairs),a ≤ l.foldl (fun m p => max m (max p.1.val p.2.val)) a:=by
      intro a l
      induction l generalizing a with
      | nil => exact le_rfl
      | cons x xs ihx => exact le_trans (le_max_left _ _) (ihx _)
    rcases List.mem_cons.mp hp with rfl | hp
    · have h1:=hge (max m (max p.1.val p.2.val)) qs
      exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1,
             le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1⟩
    · exact ih _ p hp
theorem dE (L : Pairs) :
    L.all (fun p => p.1.val < maxV L + 1 && p.2.val < maxV L + 1) = true:=by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨h1,h2⟩:=maxV_le L 0 p hp
  simp only [maxV,Bool.and_eq_true]
  exact ⟨decide_eq_true (Nat.lt_succ_of_le h1),decide_eq_true (Nat.lt_succ_of_le h2)⟩
def decW (v : ℕ) : Five:=
  ⟨Fin.ofNat 15 (v / 65536),[Fin.ofNat 15 (v / 4096 % 16),Fin.ofNat 15 (v / 256 % 16),Fin.ofNat 15 (v / 16 % 16),Fin.ofNat 15 (v % 16)]⟩
def mkBr : ℕ->ℕ->List Plan->List (ℕ × Plan) × List Plan
  | 0,_,st => ([],st)
  | k + 1,zs,p :: st =>
    let r:=mkBr k (zs / 16) st
    ((zs % 16,p) :: r.1,r.2)
  | _ + 1,_,[] => ([],[])
def dn : List ℕ->List Plan->Plan
  | [],p :: _ => p
  | [],[] => .finish []
  | x :: xs,st =>
    if x ≥ 2 ^ 40 then
      dn xs (Plan.finish [decW (x / 2 ^ 40),decW (x / 2 ^ 20 % 2 ^ 20),decW (x % 2 ^ 20)] :: st)
    else
      let r:=mkBr (x / 4096 % 16) (x / 65536) st
      dn xs (Plan.switch (Fin.ofNat 15 (x / 256 % 16)) (Fin.ofNat 15 (x / 16 % 16)) (Fin.ofNat 15 (x % 16))
        (fun z => (r.1.lookup z.val).getD (.finish [])) :: r.2)
def decodeX (wx : ℕ) (x : W) : W:=
  ⟨((wx / 16 ^ x.val % 16) ^^^ x.val) % 15,Nat.mod_lt _ (by decide)⟩
def cg (k : ℕ) : List (ℕ × ℕ):=
  (List.range k).flatMap fun j => (List.range j).map fun i => (i,j)
theorem dp {k i j : ℕ} (hj : j < k) (hi : i < j) : (i,j) ∈ cg k:=by
  simp only [cg,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨j,hj,i,hi,rfl⟩
def eL0 : List ℕ:=[0x373418171615141312080605030201,0x473424231615141312070605030201,0x453425231615141312060504030201,0x473427231615141312060504030201,0x573425231615141312070605030201,0x783427231615141312080605030201,0x373428271615141312080605030201,0x484737341615141312080605030201,0x784837341615141312060504030201,0x897837341615141312090605030201,0x373426251817141312080605030201,0x373635341817141312080605030201,0x464537341817141312080605030201,0x675638341918141312090705030201,0x673426252423141312070504030201,0x783427262523141312080605030201,0x675635342524141312070504030201,0x575636342524141312070504030201,0x786736342524141312080504030201,0x474535342625141312070605030201,0x484737342625141312080605030201,0x564635342625141312060504030201,0x574735342625141312060504030201,0x784837342625141312060504030201,0x675635342625141312070605030201,0x785735342625141312080605030201,0x585737342625141312080605030201,0x897837342625141312090605030201,0x575645342523141312070604030201,0x785645342723141312080604030201]
def eL1 : List ℕ:=[0x474645342423141312070605030201,0x574645342523141312070605030201,0x784645342723141312080605030201,0x675646342423141312070605030201,0x675648342423141312080705030201,0x675648342823141312070504030201,0x675856342523141312080705030201,0x686756342623141312080705030201,0x686756342823141312070605030201,0x896756342823141312090705030201,0x373635342827141312080605030201,0x564537342827141312080604030201,0x464537342827141312080605030201,0x675636342826141312080705030201,0x675638342826141312070605030201,0x675638342928141312090705030201,0x585737363534141312080605030201,0x897837363534141312090605030201,0x564847453734141312080604030201,0x785756453534141312080604030201,0x585756453734141312080604030201,0x785856453734141312060504030201,0x786756453634141312080604030201,0x686756453734141312080604030201,0x897856453734141312090604030201,0x484746453734141312080605030201,0x675646453534141312070605030201,0x785746453534141312080605030201,0x585746453734141312080605030201,0x897846453734141312090605030201]
def eL2 : List ℕ:=[0x675648463634141312080705030201,0x675648463834141312070605030201,0x675649483834141312090705030201,0x896756493834141312070504030201,0x686758563534141312070605030201,0x896758563534141312090705030201,0x675958563834141312090705030201,0x896867563634141312090705030201,0x696867563834141312090705030201,0x896967563834141312070605030201,0x9a89675638341413120a0705030201,0x894535341817161312090706030201,0x453835341918171612090706030201,0x684535342623171612080706030201,0x894535342823171612090706030201,0x453835342928171612090706030201,0x494845383534171612090706030201,0x894945383534171612070604030201,0x9a89453835341716120a0706030201,0x684537363534161312080706030201,0x894537363534181312090706030201,0x686746453534181312070604030201,0x896746453534181312090704030201,0x684746453534161312080706030201,0x894746453534181312090706030201,0x786967453534161312090806030201,0x797867453534171312090806030201,0x797867453534191312080706030201,0x9a78674535341913120a0806030201,0x453837363534191812090706030201]
def eL3 : List ℕ:=[0x674645363534181612080704030201,0x674645383534191812090704030201,0x474645383534191812090706030201,0x786745373534191712090806030201,0x7867453935341a19120a0806030201,0x696845383736353412090706030201,0x9a89453837363534120a0706030201,0x674948464538353412090704030201,0x786756464536353412080504030201,0x686756464537353412080504030201,0x786856464537353412060504030201,0x897856464537353412090504030201,0x675856464536353412080704030201,0x675756464537353412070604030201,0x675856464538353412070604030201,0x675857464537353412080704030201,0x675958464538353412090704030201,0x786758464537353412070504030201,0x896759464538353412070504030201,0x896867464536353412090704030201,0x696867464538353412090704030201,0x786867464537353412070604030201,0x896967464538353412070604030201,0x897867464537353412090704030201,0x797867464538353412090704030201,0x9a89674645383534120a0704030201,0x494847464538353412090706030201,0x595847464538353412090706030201,0x895947464538353412070605030201,0x696847464538353412090706030201]
def eL4 : List ℕ:=[0x9a89474645383534120a0706030201,0x786749474539353412080706030201,0x78674a4945393534120a0806030201,0x9a78674a4539353412080604030201,0x797869674536353412080706030201,0x9a78696745363534120a0806030201,0x786a696745393534120a0806030201,0x9a79786745373534120a0806030201,0x7a79786745393534120a0806030201,0x9a7a78674539353412080706030201,0xab9a786745393534120b0806030201,0x373426251817161514131208030201,0x675638341918171514131209030201,0x785735342625161514131208030201,0x585737342625161514131208030201,0x897837342625161514131209030201,0x786758563534171514131207030201,0x896758563534171514131209030201,0x675958563834171514131209030201,0x896867563634171514131209030201,0x696867563834171514131209030201,0x9a896756383417151413120a030201,0x564536342624161514131205030201,0x564537342624171514131205030201,0x564537342624181714131208030201,0x675638342725181614131206030201,0x675638342725191814131209030201,0x7867585639341a191413120a030201,0x675756453534262414131206030201,0x785756453534262414131208030201]
def eL5 : List ℕ:=[0x585756453734262414131208030201,0x675756453634262414131205030201,0x785856453734262414131205030201,0x897856453734262414131209030201,0x675646453534262514131207030201,0x675746453534262514131206030201,0x785746453534262514131208030201,0x585746453734262514131208030201,0x897846453734262514131209030201,0x675648453534272514131208030201,0x675648453834272514131205030201,0x675648463634272514131208030201,0x675648463834272514131206030201,0x675649483834272514131209030201,0x675756473534272514131204030201,0x675856483534272514131204030201,0x686756483634272514131204030201,0x896756493834272514131204030201,0x686758563534272514131206030201,0x786757563534272514131208030201,0x896758563534272514131209030201,0x675857563834272514131207030201,0x675958563834272514131209030201,0x686758563634272514131205030201,0x896759563834272514131205030201,0x896867563634272514131209030201,0x696867563834272514131209030201,0x896967563834272514131206030201,0x9a896756383427251413120a030201,0x786758564534242314131205030201]
def eL6 : List ℕ:=[0x786758564934242314131209030201,0x786758575634252314131207030201,0x786759585634252314131209030201,0x9a786758563429231413120a030201,0x786758563534292514131209030201,0x7867585639342a291413120a030201,0x786967595856353414131206030201,0x797867585756353414131209030201,0x797867595856353414131207030201,0x9a786759585635341413120a030201,0x78675a59585639341413120a030201,0xab9a7867585639341413120b030201,0x453835342726191817161209030201,0x674645383534191817141209030201,0x474645383534191817161209030201,0x786745373534191817161209030201,0x7867453935341a191816120a030201,0x786745363534252415141208030201,0x575645363534262416141207030201,0x585745373534262416141208030201,0x785845373534262416141205030201,0x786745363534262416141208030201,0x686745373534262416141208030201,0x786845373534262416141206030201,0x897845373534262416141209030201,0x494845383534272617161209030201,0x894945383534272617161204030201,0x786745363534272617161208030201,0x896845363534272617161209030201,0x686745383534272617161207030201]
def eL7 : List ℕ:=[0x696845383534272617161209030201,0x896945383534272617161206030201,0x9a894538353427261716120a030201,0x686746453534262317141208030201,0x786746453534272317141208030201,0x896746453534282317141209030201,0x684746453534262317161208030201,0x894746453534282317161209030201,0x786867453534262318161208030201,0x786967453534262318161209030201,0x797867453534272318161209030201,0x9a786745353429231816120a030201,0x674645363534282617141208030201,0x674645383534282617141206030201,0x674645383534282717141207030201,0x674645383534292817141209030201,0x474645383534292817161209030201,0x786745363534272618161207030201,0x786745363534292618161209030201,0x786745393534292618161206030201,0x786745373534292718161209030201,0x786745393534292718161207030201,0x7867453935342a291816120a030201,0x786867464536353417141207030201,0x896867464536353417141209030201,0x696867464538353417141209030201,0x786867464537353417141206030201,0x896967464538353417141206030201,0x9a896746453835341714120a030201,0x896847464536353417161209030201]
def eL8 : List ℕ:=[0x696847464538353417161209030201,0x9a894746453835341716120a030201,0x786749464539353418161206030201,0x786749474539353418161207030201,0x78674a49453935341816120a030201,0x786967494536353418161204030201,0x797867494537353418161204030201,0x9a78674a4539353418161204030201,0x797869674536353418161207030201,0x897868674536353418161209030201,0x9a786967453635341816120a030201,0x786968674539353418161208030201,0x786a6967453935341816120a030201,0x9a786a674539353418161206030201,0x9a797867453735341816120a030201,0x7a797867453935341816120a030201,0x9a7a78674539353418161207030201,0xab9a7867453935341816120b030201,0x897869686745353416131208030201,0x89786a69674535341613120a030201,0xab897869674535341a13120b030201,0x89786967453635341a16120a030201,0x89786967453a35341b1a120b030201,0x897a786a6967453635341207030201,0x8a897869686745363534120a030201,0x8a89786a6967453635341208030201,0xab89786a696745363534120b030201,0x89786b6a6967453a3534120b030201,0xbcab89786967453a3534120c030201]
def eL : List ℕ:=eL0 ++ eL1 ++ eL2 ++ eL3 ++ eL4 ++ eL5 ++ eL6 ++ eL7 ++ eL8
def pL0 : List (List ℕ):=[[0x14320371605318,0x14320371506318,0x14320371506138,0x5683132],[0x12430231506147],[0x12340251305416],[0x12740231503416],[0x12570231503416],[0x12780231503416],[0x13720341506128],[0x12430614813745,0x12430514813746,0x12430513706148,0x5673042],[0x12340351613784,0x12340361513784,0x14870321504316,0x5673032],[0x14320378905316,0x14320378905136,0x17890231503416,0x5673132],[0x14260371812543,0x14250371812643,0x14250312617348,0x5683042],[0x14350213603718],[0x13450214603718],[0x13650216703819,0x13450216703819,0x13470216503819,0x3573461],[0x12340241305267],[0x13250214306278],[0x12430256704135],[0x12570241304365],[0x13420367804125],[0x13450214703526],[0x14260374812543,0x14250374812643,0x14250312607348,0x5673042],[0x12560264304135],[0x13520347504126],[0x12340352613784,0x12340362513784,0x13250348704126,0x5673032],[0x13560214305267],[0x14350257803126],[0x13750214306258],[0x14260378912543,0x14250378912643,0x14250312634987,0x5693042],[0x12560231403457],[0x12780231403456]]
def pL1 : List (List ℕ):=[[0x12450234603147],[0x12570234503146],[0x12780234503146],[0x12340246703156,0x12340246503167,0x12340246503176,0x5673014],[0x14230256705348,0x13450256703248,0x14250234803167,0x3463152],[0x32650416712843,0x21650436713284,0x21650346713284,0x2343061],[0x13250214307658],[0x15670213403268,0x17650213403268,0x18650213403267,0x5783014],[0x12340286703156,0x12340286503167,0x12340286503176,0x5673014],[0x14320356705289,0x13450256703289,0x14320316705289,0x3463152],[0x14350213603728],[0x13720345604128],[0x13450214603728],[0x13650214307628],[0x12670283403156,0x12650283403167,0x12650283403176,0x5673014],[0x15670213403829,0x13820356704129,0x13820346704129,0x1363450],[0x13580214305736],[0x14350213603789],[0x13740214306548],[0x13540214306578],[0x14560213403758],[0x14560213403785],[0x14560213403678],[0x13760214304568],[0x14560213403789],[0x13450214603748],[0x13450214603567],[0x13450214603578],[0x13450214603758],[0x13450214603789]]
def pL2 : List (List ℕ):=[[0x13650214307648],[0x13840215603467,0x13840216503467,0x13840217603465,0x5673014],[0x13650214307649,0x13670214305849,0x13650214307849,0x4573683],[0x13670214304985,0x13650214304987,0x13650214304967,0x5793683],[0x13560214305867],[0x15670213403589,0x17650213403589,0x19850213403567,0x5793014],[0x13850214307659],[0x13650214307689],[0x15670213403869,0x17650213403869,0x19650213403867,0x5793014],[0x13650214307698,0x13850214307698,0x13870214305698,0x3573680],[0x1365021670389a,0x1345021670389a,0x1347021650389a,0x3573461],[0x13540341607189,0x13540321607189,0x12530431607189,0x1353240],[0x15420381706319,0x18360245307319,0x18360245307139,0x5793136,0x14520381706319,0x18360254307319,0x18360254307139,0x4793136,0x13540281703419,0x13540281703619,0x16530281704319,0x1353640,0x4583231],[0x14530432607168,0x12340352607168,0x12340354607168,0x1563240],[0x24530431706289,0x21340351706289,0x21340354706289,0x2573140,0x12890231703546,0x12890231703456,0x2453361],[0x13820354607129,0x13820345607129,0x24530431706829,0x21340351706829,0x21340354706829,0x2573140,0x4583361],[0x24160384905317,0x24560384905317,0x24570384905316,0x4673150,0x25430613807149,0x25430684907138,0x25430613807849,0x4673180,0x28430531607149,0x28430531706549,0x28430531607549,0x4673150,0x4583231],[0x32160431735498,0x43160521735498,0x38940521713456,0x38940521613457,0x3673052,0x21340361735498,0x21340371635498,0x34980451605317,0x32160431705498,0x34980421605317,0x1343250,0x256785031],[0x24560389a05317,0x1356024170389a,0x1356024570389a,0x473156,0x25460389a04317,0x1346025170389a,0x1346025470389a,0x573146,0x289a0351604317,0x289a0354604317,0x289a0354704316,0x5673140,0x4583231],[0x24360316804537,0x21340351607368,0x21340354607368,0x2563140],[0x14360218904537,0x13460218904537,0x13470218904536,0x1673340],[0x13540218603467],[0x13540218903467],[0x13460216803547],[0x13460218903547],[0x24530431608769,0x21340351608769,0x21340354608769,0x2563140],[0x13540217803679,0x12340317805679,0x12340317935678,0x12340317835679,0x5893302,0x13540217803479,0x3573460],[0x13540219703678,0x19780213403567,0x13540219703478,0x3573460],[0x13760219a03578,0x13780219a03546,0x13760219a03548,0x5683473],[0x14360381904537,0x12360381904537,0x18360734912539,0x18340736912539,0x18340637912539,0x4673093,0x1353240]]
def pL3 : List (List ℕ):=[[0x34670451812536,0x21530461834576,0x21530436716458,0x2783051],[0x34670451912538,0x21540381934675,0x21540346718359,0x2793051],[0x35460741912438,0x21460381905347,0x21460354718349,0x2593041],[0x14530237608719,0x15430237608719,0x14320357608739,0x17320357806439,0x17320357608439,0x1683475,0x4593132],[0x1453023760871a,0x1453023960871a,0x1453023980671a,0x3683971,0x1543023760871a,0x1543023960871a,0x1543023980671a,0x3683971,0x1932035760873a,0x1932035460873a,0x1932035480673a,0x5683473,0x45a3132],[0x24360386904537,0x21360386904537,0x21530436906837,0x2353140],[0x289a0453706438,0x289a0453607438,0x289a0453607348,0x6783340,0x2136035980739a,0x2136035480739a,0x21360354a07398,0x58a3493,0x219a0453706438,0x219a0453607438,0x219a0453607348,0x6783340,0x2393180],[0x14530238407649,0x15430238407649,0x18430235407649,0x4583132],[0x14530236405678,0x15430236405678,0x16430235405678,0x4563132],[0x14680213534567,0x15680213435467,0x18640213534567,0x4583013],[0x13450214635687,0x13460215435687,0x13450216435687,0x4563013],[0x14650235403789,0x15640234503789,0x17890234503564,0x4573132],[0x14530236407658,0x15430236407658,0x16430235407658,0x4563132],[0x13570214634567,0x13540216734657,0x13540217634657,0x4673013],[0x14670235403856,0x15670234603854,0x18530234604567,0x4583132],[0x14580213734675,0x17580213435467,0x18540213734675,0x4783013],[0x12540385934675,0x38540725934675,0x38570435912546,0x263175,0x21540385934675,0x21540346708359,0x2783051],[0x14350213745876,0x15340213745876,0x17340213545876,0x4573013],[0x28340359805467,0x21340359805467,0x21950346704538,0x2393180],[0x14530236407689,0x15430236407689,0x16430235407689,0x4563132],[0x14670216934568,0x14370216935468,0x14390216735468,0x5793361,0x17690213435468,0x19670213435468,0x4793013],[0x14530237604687,0x15430237604687,0x17860235403467,0x4573132],[0x28340354607698,0x21340354607698,0x21960346704538,0x2393180],[0x14670218935487,0x14370218945876,0x14390218735467,0x4593381,0x17890213435467,0x19870213435467,0x4793013],[0x14530238704679,0x15430238704679,0x18790235403467,0x4583132],[0x12540389a34675,0x389a0435725467,0x389a0435712546,0x263175,0x21540389a34675,0x21540346735a98,0x27a3051],[0x21470354923846,0x21460354923847,0x21460354723849,0x6793021,0x15460234703849,0x18460234703549,0x4583132],[0x18530234607459,0x14320354706859,0x14320354607859,0x1673843,0x15460234703859,0x18530234607459,0x4583132],[0x15360214734598,0x15370214634598,0x15460214734895,0x6783341,0x16470213534598,0x17460213534598,0x5673013],[0x14530238607469,0x15430238607469,0x18690234603547,0x4583132]]
def pL4 : List (List ℕ):=[[0x21470389a23546,0x21460389a23547,0x2146035472389a,0x67a3021,0x1546023470389a,0x189a0234603547,0x4583132],[0x16780354712493,0x16780394712543,0x16780354712943,0x4593230,0x13540217836749,0x13940217834765,0x13540217834769,0x3593460,0x18760354712493,0x18760394712543,0x18760354712943,0x4593230,0x6783013],[0x1476023780394a,0x1456023780394a,0x1458023760394a,0x4683573,0x1543023760874a,0x1543023960874a,0x1543023980674a,0x3683974,0x1943023760874a,0x1943023560874a,0x1943023580674a,0x3683574,0x4593132],[0x147602378039a4,0x145602378039a4,0x145802376039a4,0x4683573,0x15430237804a96,0x15430239604a98,0x15430239604a78,0x38a3796,0x19a40237603478,0x19a40237803456,0x19a40237603458,0x4683573,0x4593132],[0x14530236706978,0x15430236706978,0x16780239603597,0x16780239703546,0x16780239603547,0x5673493,0x4563132],[0x26780369a12354,0x28760369a12354,0x2a960367812354,0x68a3021,0x26780369a12345,0x28760369a12345,0x2a960367812345,0x68a3021,0x169a0237603578,0x169a0237803546,0x169a0237603548,0x5683473,0x4563132],[0x1453023960876a,0x1543023960876a,0x196a0237603578,0x196a0237803546,0x196a0237603548,0x5683473,0x4593132],[0x2453043760879a,0x1354023760879a,0x1376021540879a,0x1354021760879a,0x2573130,0x2153043760879a,0x2353140],[0x26780397a12354,0x14530267a23978,0x1453026782397a,0x18a3026,0x26780397a12345,0x15430267a23978,0x1543026782397a,0x18a3026,0x1978023540367a,0x19780267a04356,0x1978023560467a,0x1978023560437a,0x2473360,0x1978023540347a,0x3573460,0x4593132],[0x145302376087a9,0x145302396087a9,0x145302398067a9,0x3683790,0x154302376087a9,0x154302396087a9,0x154302398067a9,0x3683790,0x19a70235403678,0x19a70267804356,0x19a70235604678,0x19a70235604378,0x2473360,0x19a70235403478,0x3573460,0x4593132],[0x147602378039ab,0x147802356039ab,0x147602358039ab,0x3683574,0x157602378039ab,0x157802346039ab,0x157602348039ab,0x3683475,0x19ab0237603578,0x19ab0237803546,0x19ab0237603548,0x5683473,0x4593132],[0x12430251816237,0x12730251814326,0x15280214316237,0x4783123],[0x17650213403819,0x15670213403819,0x15630213806719,0x15430213806719,0x17430213806519,0x3573460,0x5783014],[0x15780214313526],[0x12580261314375],[0x13520378914326,0x13620378914325,0x17890251314326,0x5673132],[0x15670214313587],[0x15890214313567],[0x17650213403859,0x15670213403859,0x15830213417659,0x5793014],[0x17630213405689,0x15630213407689,0x15630213417689,0x5793014],[0x15690214313867],[0x159a0214313897,0x159a0214313867,0x176a0214313895,0x78a3695],[0x12430261513654],[0x12650241315437],[0x13420371812654],[0x21430527616538,0x21830527613456,0x21430527613856,0x3483150],[0x16520381912763,0x16720381912543,0x16520381912743,0x3573461],[0x17650391a13785,0x17850391a13465,0x17650391a13485,0x3683471,0x13850391a12678,0x13450391a12678,0x12670581a17439,0x12630581a17439,0x17430581a12679,0x693371,0x3573841,0x13650391a12876,0x13450391a12876,0x12870561a17439,0x12830561a17439,0x17430561a12879,0x893371,0x3573641,0x1683250],[0x13420357612654],[0x13420357812654]]
def pL5 : List (List ℕ):=[[0x12430265813754],[0x12430267513654],[0x12650241334587],[0x13420378912654],[0x12670254313564],[0x14520312634675],[0x14520357812643],[0x12580264313754],[0x14520378912643],[0x13450214823567,0x13480256712354,0x14521284323567,0x5783023],[0x14830276512543],[0x13480256312764],[0x13840325612764,0x14831256323467,0x12560314823467,0x4683032],[0x13490256312764,0x13490276312584,0x13490256312784,0x4573683],[0x13421257423567,0x12340276513574,0x12340256713574,0x4573023],[0x13421258423567,0x12340276513584,0x12340256713584,0x4573023],[0x14321256324867,0x12340276513684,0x12340256713684,0x4573023],[0x14321276324985,0x14321256324987,0x14321256324967,0x5793683,0x12340276513894,0x12340256713894,0x4573023],[0x13560214325867],[0x25781273413567,0x21430527813567,0x21430657813527,0x3563071],[0x25891273413567,0x21430658913527,0x21431352756798,0x3693071],[0x25671273413857,0x27650341712583,0x21430652713857,0x3563071],[0x21430725937658,0x25670385912743,0x21430725913856,0x3463170],[0x13650214325867],[0x12430276523895,0x14320389512765,0x14320389512567,0x4573123],[0x14320568912763,0x14320768912563,0x14321256327689,0x5793023],[0x12430256923867,0x14320386912765,0x14320386912567,0x4573123],[0x21430527635698,0x27650389612543,0x21430527613896,0x3463150],[0x16520389a12763,0x16720389a12543,0x16520389a12743,0x3573461],[0x21430587613245,0x12430587613254,0x13420587612354,0x12340241305876,0x14230267805436,0x13450267803246,0x14260234503178,0x3473162,0x123485056]]
def pL6 : List (List ℕ):=[[0x23490376524785,0x23490378514256,0x23490376514258,0x4683713,0x27650324934785,0x27850324914356,0x27650324914358,0x4683712,0x23490376524587,0x23490316524587,0x23490318524567,0x3683172,0x23490378514276,0x27850324913476,0x23490318514276,0x3483172,0x23490376514278,0x27650324913478,0x23490316514278,0x3463172,0x234685150],[0x21430658723675,0x14320365725876,0x34671257823658,0x12572365834678,0x12570346523678,0x1353082,0x15870214323675,0x14320365712587,0x24575163],[0x25630785914327,0x27130785923465,0x25130785914327,0x3453167,0x21430765923785,0x25670321934785,0x25870321913476,0x25670321913478,0x3683519,0x21430785913256,0x21430765913258,0x234685170],[0x231503587256a9,0x231503567258a9,0x23150356725879,0x68937a0,0x21350329a15876,0x21350329a15678,0x2683150,0x21580329a34678,0x15820329a34678,0x158302346129a7,0x15830217a234a9,0x15830217a23469,0x4936a7,0x273183,0x21560329a34876,0x15620329a34876,0x156302348129a7,0x15630217a234a9,0x15630217a23489,0x4938a7,0x273163,0x3683451],[0x16520312935876,0x13520345812876,0x13520345912876,0x16790254312853,0x573982,0x16520312934785,0x3573461],[0x13920356712785,0x13920358712a65,0x13920356712a85,0x26837a0,0x13920346712785,0x15870346a1392a,0x15870312a26439,0x15870312a346a9,0x16932a0,0x13920346712a85,0x2683a70,0x13920348712765,0x13920348712a65,0x15670348a1392a,0x15670312a28439,0x15670312a348a9,0x18932a0,0x2683a70,0x3683451],[0x13560214358769],[0x31791276534785,0x31791276434785,0x31791278434765,0x1683457,0x21791356434587,0x21791358434567,0x21491356734587,0x6893745,0x21430567913587,0x21430657913587,0x21430857913567,0x235685071],[0x34671278513597,0x34871276513597,0x34971276513587,0x6893451,0x21371658734795,0x21471358736597,0x21371458734795,0x1353647,0x21430658713597,0x21430765813597,0x21430765913587,0x236895071],[0x21430659a13587,0x12780659a14358,0x12780659a13584,0x13560859a12734,0x1473380,0x13780659a12534,0x13520659a14378,0x13520659a12734,0x173825,0x1356021430859a,0x135602143587a9,0x1238a5076],[0x21430785a13956,0x165a0278313958,0x18720345a13956,0x165a0274313958,0x3573481,0x165a0214337859,0x16580395a13478,0x125a0347813956,0x16580395a12743,0x1573280,0x165a0214313958,0x23485176],[0x1765039ab13785,0x1785039ab13465,0x1765039ab13485,0x3683471,0x1785039ab12673,0x1785039ab12643,0x1765039ab12843,0x1265039ab13467,0x1265039ab13487,0x2473865,0x3683471,0x1765039ab12873,0x1785039ab12643,0x1285039ab13487,0x1285039ab13467,0x2473685,0x1765039ab12843,0x3683471,0x1683250],[0x12430271914538,0x12630271914538,0x17290218324356,0x17290214316538,0x17290214326538,0x4683219,0x2353461],[0x14350381912467,0x12430671914538,0x12431453817649,0x5693042],[0x35191254617438,0x21530461917438,0x21531643817459,0x2493051],[0x34191247615378,0x34191245615378,0x34191245815376,0x4683571,0x21430761915378,0x21430561915378,0x21430581915376,0x683751,0x21431537618749,0x21431537816549,0x21431537618549,0x4683571,0x2593041],[0x341a1247618739,0x341a1245618739,0x341a1245816739,0x4683573,0x21430761a18739,0x21430781a16539,0x21430761a18539,0x3683750,0x2143167391874a,0x21431654a18739,0x2143167391854a,0x4683573,0x25a3041],[0x14520367812435],[0x12430265714536],[0x37581243514526,0x26140375812435,0x21430735815426,0x2473051],[0x37851235413426,0x26140378512453,0x21450358713426,0x2473031],[0x12430267814536],[0x12680245314376],[0x37861243514526,0x26140378612435,0x21431542635687,0x2463051],[0x37891243514526,0x26140378912435,0x21431542635987,0x2493051],[0x38491342614527,0x38491452724356,0x38491452624357,0x3673152,0x26150384914327,0x21650384914327,0x21750384914326,0x1673523,0x26180354914327,0x21680354914327,0x21780354914326,0x1673823,0x2583041],[0x16230271435498,0x15420389416327,0x15420389416237,0x16230289415427,0x6783234,0x17230263435498,0x16230273435498,0x17260235413498,0x17260235416498,0x18940271623456,0x1453360,0x456785132],[0x12780245314367,0x12780265314367,0x14530217826347,0x2573461],[0x12430268914536,0x12730268914536,0x16890214326357,0x2353471],[0x16270245334768,0x26172453734768,0x27160354724386,0x1363074,0x16270245313867,0x16720351724386,0x17620342735468,0x16270245334768,0x35675142]]
def pL7 : List (List ℕ):=[[0x12690245314386,0x14530216926837,0x12690275314386,0x2353471],[0x34261452735698,0x38961265413427,0x34261275435698,0x2373156,0x26150389614357,0x21430571623896,0x21430571635698,0x1363257,0x27531452634698,0x21431389626457,0x21432645735698,0x2363157,0x2563041],[0x389a1342614527,0x389a1452724356,0x389a1452624357,0x3673152,0x26150389a14327,0x27150389a14356,0x26150389a14357,0x3673251,0x26131452734a98,0x26531452734a98,0x27531452634a98,0x3673152,0x25a3041],[0x17620346812354],[0x14530217823467],[0x12891432735467,0x12890354614327,0x14531289723467,0x3693072],[0x17430216823546],[0x12890234613547,0x12890234713546,0x19821234613547,0x6793013],[0x18620357812376,0x18730216823546,0x18620354812376,0x5683473],[0x23540316912678,0x23450316912678,0x26131237835769,0x26131237835469,0x26731239613548,0x5683473,0x4593031],[0x18720367912354,0x18790214323567,0x18720347912354,0x3573461],[0x187602354129a3,0x18760213a235a9,0x18760213a23549,0x5934a3,0x167802354129a3,0x16780213a235a9,0x16780213a23549,0x5934a3,0x1a921237613578,0x1a921237813546,0x1a921237613548,0x5683473,0x68a3013],[0x35281263415467,0x21430462815367,0x21431536726458,0x2483051],[0x14530217626438],[0x14350382712467,0x12760341724538,0x14531246727438,0x5673042],[0x14530217626438,0x14530217628349,0x17920354612834,0x2473690],[0x38291254615347,0x21640382915347,0x21541634728359,0x21541643728359,0x21641534728459,0x6783430,0x2493051],[0x34271267814536,0x21430536716278,0x21431627835476,0x2573041],[0x34291267814536,0x16350342912678,0x14350362912876,0x14350361912678,0x4893210,0x29431267814536,0x2593041],[0x34161267824539,0x29350341612678,0x16431267824539,0x24531287626439,0x24531267816439,0x893124,0x2563041],[0x16720354912378,0x16720345912378,0x18720367912354,0x18790214323567,0x18720347912354,0x3573461,0x4573392],[0x14530218727639,0x18720356712934,0x14530218727439,0x3573461],[0x16720318724539,0x16a20318724539,0x18a20316724539,0x2683a70,0x16720318725439,0x16a20318725439,0x18a20316725439,0x2683a70,0x16730293a13578,0x18730293a13546,0x16730293a13548,0x5683473,0x45a3231],[0x36871253415467,0x21430468715367,0x21431536745786,0x2473051],[0x36891253415467,0x21430468915367,0x21431536745986,0x2493051],[0x17690214335468],[0x14530217634687],[0x14530217634698],[0x14350389a12467,0x12460389a14567,0x12460389a14537,0x14530689a12467,0x5783364,0x14531246734a98,0x56a3042],[0x36891254615347,0x21530468916347,0x21531634745986,0x2493051]]
def pL8 : List (List ℕ):=[[0x17430216935468],[0x389a1254615347,0x21640389a15347,0x16431254735a98,0x15431264735a98,0x15431274635a98,0x5673120,0x24a3051],[0x18760245313946,0x18760254313946,0x18760294313546,0x4593231],[0x14530218736749,0x14930218734765,0x14530218734769,0x3593461],[0x394a1247614378,0x394a1247814356,0x394a1247614358,0x3683574,0x21670394a14378,0x21650394a14378,0x21850394a14376,0x683573,0x21670354a14378,0x21690354a14378,0x21890354a14376,0x683973,0x2593041],[0x16740218735496,0x16340218745769,0x18340216735496,0x4583370],[0x16730218734975,0x16430218735497,0x18430216735497,0x5683470],[0x167403187354a9,0x162403187354a9,0x182403167354a9,0x4683270,0x187402543139a6,0x167402543139a8,0x16740254313978,0x68937a4,0x1673029a413478,0x1873029a413456,0x1673029a413458,0x4683573,0x4593231],[0x14530216736978,0x16970214335876,0x14530216734796,0x3573481],[0x16890245313678,0x16890254313678,0x18620378913546,0x16430268913578,0x16430268913548,0x3583746,0x4563231],[0x169a0245313678,0x169a0254313678,0x18730269a13546,0x16430269a13578,0x16430269a13548,0x3583476,0x4563231],[0x16780245313968,0x16780254313968,0x16730296813578,0x18730296813546,0x16730296813548,0x5683473,0x4593231],[0x18730216a35769,0x18730216a35469,0x16730218a35469,0x16930218a35487,0x16730218a35489,0x479368a,0x5683473],[0x187602453139a6,0x187602543139a6,0x1673029a613578,0x1873029a613546,0x1673029a613548,0x5683473,0x4593231],[0x21870379a15346,0x21640379a15348,0x21640349a15378,0x893746,0x16430279a15378,0x16720379a15348,0x16720349a15378,0x6893742,0x1873021350679a,0x1673021350879a,0x1673021351879a,0x68a3015,0x21430679a15378,0x12430679a15378,0x18760215334a97,0x12a3406,0x21430879a15376,0x12430879a15376,0x16780215334a97,0x12a3408,0x23685145],[0x14530267a13978,0x14520397a12678,0x14530267a12978,0x1593326,0x187a0214335679,0x187a0214335479,0x3573461],[0x145302187367a9,0x1432039a715678,0x143203567387a9,0x143203567187a9,0x5893312,0x145302187347a9,0x3573461],[0x1672039ab13578,0x1872039ab13546,0x1672039ab13548,0x5683472,0x1672039ab13478,0x1872039ab13456,0x1672039ab13458,0x4683572,0x1673029ab13578,0x1873029ab13546,0x1673029ab13548,0x5683473,0x4593231],[0x12681354636987,0x16981264335786,0x12681354634896,0x3583476,0x12680398713596,0x12680398713546,0x16870354812693,0x5683493,0x12680378913576,0x12680378913546,0x16890354812673,0x5683473,0x3793062],[0x16730896a13548,0x18430896a13576,0x16430896a13548,0x3563478,0x12430896a13546,0x12730896a13546,0x16430896a12753,0x2353476,0x12430876a13546,0x12930876a13546,0x16430876a12953,0x2353496,0x1793280],[0x21ab0387613698,0x21ab0389613675,0x21ab0387613695,0x1793583,0x1876031ab35896,0x1896031ab25367,0x1876031ab25369,0x5793821,0x187603698135ba,0x127603698135ba,0x129603678135ba,0x1793280,0x12b3506,0x187403698135ba,0x135b03698187ba,0x135b036981874a,0x7a34b5,0x127403698135ba,0x127b03698135ba,0x135b036981274a,0x7a34b5,0x1478035ab12963,0x1a53087ab12963,0x1a530874b12963,0x17b34a5,0x1793280,0x189403678135ba,0x135b03678189ba,0x135b036781894a,0x9a34b5,0x1498035ab12763,0x1a53089ab12763,0x1a530894b12763,0x19b34a5,0x129403678135ba,0x129b03678135ba,0x135b036781294a,0x9a34b5,0x1793280,0x5793463],[0x21670381a35896,0x16720381a35896,0x167a0218335896,0x2a3178,0x21690381a35476,0x16920381a35476,0x169a0218335476,0x2a3918,0x21670381a35496,0x16720381a35496,0x167a0218335496,0x2a3718,0x5793483],[0x1876036981453a,0x1b76036981453a,0x1b96036781453a,0x1793b80,0x1453069871723a,0x1453069871a32b,0x1453069871a38b,0x1b87032961453a,0x1453069871a32b,0x39b3287,0x12837b0,0x1453067891923a,0x1453067891a32b,0x1453067891a38b,0x1b89032761453a,0x1453067891a32b,0x37b3289,0x12839b0,0x3793260,0x1876036981543a,0x1b76036981543a,0x1b96036781543a,0x1793b80,0x1543069871723a,0x1543069871a32b,0x1543069871a38b,0x1b87032961543a,0x1543069871a32b,0x39b3287,0x12837b0,0x1543067891923a,0x1543067891a32b,0x1543067891a38b,0x1b89032761543a,0x1543067891a32b,0x37b3289,0x12839b0,0x3793260,0x1a3b0367835698,0x1a3b0276335698,0x1a3b0296335678,0x793283,0x1a3b0354736987,0x1a3b0245336987,0x1a3b0247335896,0x1a3b0245336987,0x1a3b0245336947,0x5793482,0x483723,0x1a3b0367835498,0x1a3b0276335498,0x1a3b0276335478,0x1a3b0278335496,0x1a3b0276335498,0x4683792,0x793823,0x5793463,0x45b3132],[0x2453043676987a,0x1354027636987a,0x2354127636987a,0x2453127636987a,0x1343027,0x2153043676987a,0x2353140],[0x1243358764698a,0x1243358964578a,0x1243358764598a,0x4793658,0x342a357864698a,0x342a358764698a,0x342a359864678a,0x7893564,0x354a1267834896,0x354a1269824367,0x354a1267824369,0x4793826,0x2831a4,0x21430678a35896,0x21430578a35896,0x21430598a35876,0x793658,0x2143358764698a,0x2143358964578a,0x2143358764598a,0x4793658,0x25a3041],[0x8a692498735476,0x36a82496745987,0x36a82496735478,0x583394,0x36a81243545987,0x35981243646a87,0x35981243645a87,0x14a3659,0x3698126a834765,0x36a81249834765,0x3698124a834765,0x29a3645,0x2683174,0x214305698376a8,0x2143056a835967,0x21430569835a67,0x39a3856,0x2143053686798a,0x21430536867a89,0x39a3678,0x214337698456a8,0x214335967456a8,0x214335a6745698,0x39a3856,0x2143354866798a,0x21433548667a89,0x39a3678,0x2583041],[0x2183076ab35896,0x1835036ab27698,0x183502763096ab,0x183502763698ba,0x29b3085,0x16ab0218335896,0x263178,0x2183096ab35476,0x16ab0298335476,0x1892036ab35478,0x1892038ab35476,0x17a3689,0x16ab0218335476,0x263918,0x2183076ab35496,0x16ab0278335496,0x1872036ab35498,0x1872038ab35496,0x19a3687,0x16ab0218335496,0x263718,0x5793483],[0x254803a6b27698,0x276b035483896a,0x276b035482896a,0x58a3327,0x28430896b3576a,0x28430896b3546a,0x3563478,0x24530896b13a67,0x21530896b13a67,0x35470896b13a67,0x3a670896b12453,0x35470896b126a3,0x1463270,0x2573413,0x24530876b13a69,0x21530876b13a69,0x35490876b13a69,0x3a690876b12453,0x35490876b126a3,0x1463290,0x2593413,0x2793180],[0x287603abc35896,0x289603abc35476,0x287603abc35496,0x5793482,0x287603abc34896,0x289603abc34576,0x287603abc34596,0x4793582,0x2abc0387635896,0x2abc0389635476,0x2abc0387635496,0x5793483,0x45a3236,0x2abc0359613987,0x2abc0359813467,0x2abc0317634895,0x2abc0317634695,0x493867,0x2abc0359613487,0x3683495,0x2abc038963587a,0x2abc038963547a,0x2abc038963547a,0x2a7603abc35498,0x2a9603abc35498,0x46a3798,0x5793483,0x3596071bc2893a,0x3a28071bc34695,0x3596071bc2643a,0x3596071bc2843a,0x243869,0x3596071bc2843a,0x3683495,0x1453028962a3bc,0x28960354c2a3bc,0x289603a2c1453b,0x4b31c2,0x2896035bc12a3b,0x28960354c12a3b,0x15c34b3,0x2896035bc143a7,0x2896035bc17a3b,0x17a30289634cb5,0x2896035bc143a7,0x2896035bc34c7a,0x4731cb,0x13c34b5,0x1a3728,0x37b31a2,0x2abc0357613789,0x2abc0357813469,0x2abc0319634875,0x2abc0319634675,0x473869,0x2abc0357613489,0x3683475,0x2abc038763589a,0x2abc038763549a,0x2a9603abc35478,0x2a7603abc35478,0x46a3978,0x2abc038763549a,0x5793483,0x3576091bc2873a,0x3a28091bc34675,0x3576091bc2643a,0x3576091bc2843a,0x243867,0x3576091bc2843a,0x3683475,0x1453028762a3bc,0x28760354c2a3bc,0x287603a2c1453b,0x4b31c2,0x2876035bc12a3b,0x28760354c12a3b,0x15c34b3,0x2876035bc143a9,0x2876035bc19a3b,0x19a30287634cb5,0x2876035bc143a9,0x2876035bc34c9a,0x4931cb,0x13c34b5,0x1a3928,0x39b31a2,0x2793160]]
def pL : List (List ℕ):=pL0 ++ pL1 ++ pL2 ++ pL3 ++ pL4 ++ pL5 ++ pL6 ++ pL7 ++ pL8
def rL0 : List (List ℕ):=[[],[],[],[0x2,0x660000002],[0x2],[0x1e000000001,0x1e000000004,0x1e660000004,0x3],[0x1e0e00e0004,0x1e6e0080004,0xee00003],[0x1e000000001,0x1e0e0c20001,0x1e6e0a20001],[0x1e000000003,0x1e0e20c0003,0x1e6e40c0003,0xee00003,0xe2e20003,0x6e4e20003],[0x3e000000005,0x3e0e00e0005,0x3e6e0080005,0x20000000000,0x20000000006,0x20000000007,0x200e00e0006,0x206e0080006,0x8],[0x3ce60c0004,0x5ce60c0004,0x3ce00e0004,0x5ce0080004],[],[0x3ce0c20001,0x5ce0a20001],[0x1e3ef80c0005,0x3e200000000,0x3e20000000a,0x3e20000000b,0x3e20000000c,0x1a3ef80c0005,0x1e3ee00e0005,0x2620400000c,0x1a3ee00a0005,0x15e20008000a],[],[0x1e26000000e,0x1e20000000e,0x1e000066001,0x62401],[0x20ee00002,0x2c226a002],[],[0x1e20000000e,0x1e200000010,0x5ce40c0004,0x3c0ee62401,0x5ce406a004,0x1e000000011],[0x2c226a002],[0x3ce606a004,0x5ce606a004,0x1e000066001,0x1e000000013,0x1e660000013],[],[0x15],[0x1e000062401,0x1e000000016,0x1e660000016,0xee62401,0xee00016,0x66ee00016],[0x2c226a002,0x15],[0x1e200000010,0x3ce00e0004,0x1e000000013,0x1e000000018,0x16],[0x3ce606a004,0x1e200000011,0x1e660000018,0xee00016],[0x3e260000012,0x3e200000012,0x3e00000000f,0x3e000000019,0x3e660000019,0x2000000000a,0x1e7e6e4e2407,0x20000000014,0x2000000001a,0x2066000001a,0x17],[],[0x1e26000000e,0x27ae2c000e,0x1e00000001c,0x1e66ee00011,0x220e2c0011]]
def rL1 : List (List ℕ):=[[],[],[0x1e00000001e,0x1e00000001f,0x1e66000001f,0xc062801],[],[0x1ae2c000e,0x1e200000001,0x1e200066001,0x1e200264001,0x1e20000001e,0x41ae2c000e,0x21],[0x1e200000003,0x1e200062401,0x1e200404003,0x1e20c062801,0xee00010,0x66000001c,0x404ee00010],[0x1ae2c000e,0x1e200000004,0x1e200404004,0x1e20000001f,0x1e00ee00011,0xee00010],[0x1e26000001c,0x1e20000001e,0x1e66000001c,0x66000001c],[0x1c6e2c0011,0x1e20c062801,0x5c6e2c0011,0x21],[0x3e26000001d,0x3e200000005,0x3e20000000f,0x3e200404005,0x3e200000020,0x3e66000001d,0x20000000022,0x20000000024,0x20000000025,0x24040000024,0x23,0x26],[0xce62601],[0x1c6ee62401,0x1e0e2e6401f,0x5c60000016,0xee4ea016],[0x3c00000013,0x5c60000013,0xe40a003],[0x1e2e4e6401f,0x1e6e4e6401f,0x66ee0001c],[0x1e2ee48a016,0x1e20e40a003,0x1e6ee48a016,0x18,0x4040000018],[0x3e260000029,0x3e200000006,0x7e4e4e2407,0x3e200000028,0x3e20000002a,0x3e660000029,0x1e3e00000019,0x2000000002b,0x1a3e40000019,0xee00023,0x2c],[0x1e000404004,0xa086cc4004],[0x3e000404005,0x2000000000b,0x20000000028,0x1fc00c6c0628,0x2000000002e,0x2066000002e,0x1fe00c4c2605],[0x3ce606a004,0x27ae2c000e,0xbc82a2a004],[0x1e26000000e,0x3ce2e20001,0x1e0e2e6401f],[0x1c6ee62401,0x1e00000001c],[0x3c0e2c0011,0xaed8ac8018,0x28060c0004,0xee4ea016],[0x1e260000010,0x5ce40c0003,0x5c60000016,0xbc82a2a004,0xaec6ac8018],[0x1e260000011,0x1e66ee00011],[0x3e260000012,0x3e00000001d,0x3e000000031,0x3e000000034,0x1c5ee60c0005,0x20000000029,0x20000000030,0x20000000032,0x20000000035,0x33],[0x1e00000001e],[],[0x3ce0c20001,0x3c00000013,0x1e000000038,0xa086c2a004],[0x1e00000001f,0x1e660000038],[0x3e000000020,0x3e000000039,0x3e660000039,0x2000000000c,0x2000000002a,0x20000000037,0x2000000003a,0x2066000003a,0xc422805]]
def rL2 : List (List ℕ):=[[0x1e200066001],[0x21,0x38,0x4040000038],[0x3e260000030,0x3e200000007,0x3e200000014,0x1c20c6c0628,0x3e200000037,0x3e660000030,0x20000000022,0x1e3e00000039,0x2000000003c,0x1a3e40000039,0x3d],[0x3e200000008,0x3e200000017,0x1c20c4c2605,0x3e20c422805,0x20000000023,0x1e2780000034,0x1fc66ee00032,0x1a2380000034,0xee00023,0x1e27aee00034,0x1fe660000032,0x1a23aee00034],[0xa298c2a004,0xae38a28018,0x8600e0004,0x18,0x38],[0x3e2e00e0005,0x3e200000019,0x3e200000039,0x3e660000034,0x1e3ee00e0005,0x1e3e00000019,0x1e3e00000039,0x1dc200000040,0x1e27a0000034,0x40],[0x3e260000030,0x3e2e00e0006,0x3e20000001a,0x3e20000002e,0x3e20000003a,0x3e660000035,0x20000000024,0x1dc640000040,0x1e27aee00034],[0x3e260000031,0x3e20000000f,0x3e660000031,0x2620400000c,0x2000000002b,0x2000000003c,0x1fe66ee00032],[0x3e260000032,0x3e200000000,0x7e4e4e2407,0x3e200000037,0x3e660000032,0x20000000025,0x1fe660000032],[0x3e260000033,0x3e20c422805,0x3e660000033,0x20000000026,0x20000000040,0x24040000040,0x15e20008000a,0x2c,0x3d],[0x63e260000036,0x63e200000009,0x63e20000001b,0x63e20000002f,0x63e20000003b,0x63e660000036,0x620000000027,0x620000000041,0x620000000043,0x624040000041,0x60000000000d,0x60000000002d,0x60000000003e,0x600000000042,0x600000000044,0x604040000042,0x3f,0x45],[0x3e26206600f,0x3e26006600f,0x3e2e2e6400f,0x3e2e0c6400f,0x3e0e2e6400f,0x3e0e0c6400f,0x24260000007,0x26262000007,0x4260002207,0x6262002207],[0x3e262000000,0x5e4e282207,0x3e260000000,0x7e4e282207,0x5e4ee02207,0x7e4ec02207,0x5e6ee02207,0x7e6ec02207,0x426ee02207,0x626ec02207],[0x1e262000004,0x1e260000004,0x1c8200a004,0x1c80008004,0x1e082e04018,0x1e080c04018,0xe62e04018,0xe60c04018],[0x3e262000005,0x3e260000005,0x3e2e206a019,0x3e2e0068019,0x3e0e206a019,0x3e0e0068019,0x24260066014,0x26262066014,0x20000000049,0x22200000049,0xe62e0402c,0xe60c0402c],[0x3e262000006,0x3e26206600a,0x3e260000006,0x3e26006600a,0x3e2e206a01a,0x3e2e006801a,0x3e0e206a01a,0x3e0e006801a,0x20800080049,0x228000a0049,0xe6200a02c,0xe6000802c],[0x3e262000000,0x3e26206600a,0x3e260000007,0x3e260066014,0x3e2e206a00a,0x3e2e0068014,0x3e0e206a00a,0x3e0e0068014,0x24260000007,0x24260066014,0x242e006e014,0x240e006c014],[0x3e260000008,0x3e260066017,0x3e2e0068017,0x3e0e0068017,0x24260002207,0x20e62e0402c,0x20ee2e8402c,0x22ee2ea402c,0x426ee02207,0xe6200a02c,0xee208a02c,0x2ee20aa02c],[0x63e262000009,0x63e26206601b,0x63e260000009,0x63e26006601b,0x63e2e206a01b,0x63e2e006801b,0x63e0e206a01b,0x63e0e006801b,0x620000000047,0x62000000004a,0x62080008004a,0x6228000a004a,0x600000000048,0x60000000004b,0x60000000004c,0x60002200004c,0x60080008004b,0x6028000a004b,0x4d,0x2200004d],[0x1e262264004,0x1e260264004,0xa282e84004,0xa280c84004],[0x3e262264005,0x3e260264005,0x1bc26c6c0628,0x19c26c6e0628,0x2000000004f,0x2220000004f,0x15e262e64006,0x15e260c64006],[0x1c6e4c6011,0xbc82a2a011,0x22000038],[0x3e26006601d,0x3e2e2e6400f,0x3e28200a019,0x15dc84c2a024,0x24260000030,0x1e3e22000039,0x15c042e6402b,0x22842e6401a,0x15e260c64029,0x51],[0x1e262066004,0x1e26006601f,0x860c64013],[0x3e262066005,0x3e260066020,0x24260000037,0x2046200003c,0x20000000053,0x22200000053,0x15e262e64028,0x15e260c6402a],[0x3e262066024,0x3e260066024,0x25c40000030,0x27c42000030,0x3e000066049,0x3e00000004f,0x3e000000053,0x3e022000053,0x20862e6401a,0x20860c6401a,0x862e64019,0x860c64019],[0x3e262066025,0x3e260066025,0x15c3a2e6402b,0x15c3a0c6402b,0x25c60000037,0x27c62000037,0x15c262e6402b,0x15c260c6402b,0x15e262e6402b,0x15e260c6402b],[0x3e262066026,0x3e260066026,0x3e200000051,0x3e222000051,0x15dc62e64028,0x15dc60c64028,0x22200000051,0x22222000051,0x1be26000003d,0x19e26200003d],[0x63e262066027,0x63e260066027,0x63e200000052,0x63e222000052,0x63e000000047,0x63e00006604a,0x63e000000050,0x63e000000054,0x63e022000054,0x622200000052,0x622222000052,0x7be26000003e,0x79e26200003e,0x600000000055,0x600000000056,0x7c1c00000055,0x163e262e6402d,0x163e260c6402d,0x57],[0x3e26200000b,0x3e262066028,0x3e26000000b,0x3e260066028,0x15e26206a028,0x15e260068028]]
def rL3 : List (List ℕ):=[[0x1ce4e20001,0x1e284e0401f,0x1eee4cc4021,0xa284ee401f],[0x1e3ef80c0005,0x3e260066029,0x5e4ee02207,0x3e28200a01a,0x1cee4c2a026,0x2000000005a,0x1dcee2ea402c,0x15e260068029,0x15e28208a01a],[0x3e262000000,0x3e262066006,0x3e26000000c,0x3e26006602a,0x1e5ee006e014,0x1c5ee006c014,0x15e26206a006,0x15e26006802a],[0x25c6600000c,0x3e26206602b,0x27c6600000c,0x3e26006602b,0x3e20000005a,0x3e22200005a,0x2220000005a,0x2222200005a,0x15e26206a02b,0x15e26006802b],[0x63e26200000d,0x63e26206602d,0x63e26000000d,0x63e26006602d,0x63e20000005b,0x63e22200005b,0x63e000000048,0x63e00006604b,0x63e000000059,0x63e00000005c,0x63e02200005c,0x62220000005b,0x62222200005b,0x3fa80008004a,0x60000000005d,0x1ffa80014004a,0x163e26206a02d,0x163e26006802d,0x163e00006c04b],[0x3e26200002e,0x3e26206602e,0x3e26000002e,0x3e26006602e,0x2000000004f,0x2000006604f,0xea6ea64f,0xea6c864f],[0x63e26200002f,0x63e26206602f,0x63e26000002f,0x63e26006602f,0x620000000050,0x620000066050,0x600000000059,0x600000066059,0x2400ea6ea659,0x2400ea6c8659,0x60000000005f,0x60220000005f,0x2200ea6ea650,0x2200ea6c8650],[0x3e260000030,0x3e260066030,0x3e2e206a00a,0x3e28200a00a,0x1dc6ea74484f,0x24260000030,0x24260066030,0x1dc2ea6e484f],[0x1e2e2e6400e,0x1e282e0400e,0x1eee4cc4021,0x1e884cc4021],[0x1ceecc2201,0x1c8ecc2401,0xbc84c2a01f,0xdce4c2a01f],[0xbc82a2a011,0xdce2a2a011,0xa28208a011,0xc2e208a011],[0x3e2e206a012,0x3e28200a012,0x15dc84c2a024,0x13dce4c2a024,0x3e000000062,0x1fcee4c2a026,0x1fc884c2a026,0x1dc6ea6a484f,0x1dc4ea6a4a4f,0x20000000063,0x64],[0x1ce4e20001,0x1c84e26001,0x1e2e2e20001,0x1e282e26001],[0x844e20002,0xe44e26002],[0x8780c0004,0xe780c6004,0x22000038,0x22066038,0x67],[0x3ce60c0003,0x3c860c6003,0x1e84206a013,0x1ee4200a013,0x67],[0x1e3ef80c0005,0x1e3e980c6005,0x3e2e206a014,0x3e28200a014,0x1dc4ea744a4f,0x1e3e22000039,0x1e3e22066039,0x20000000066,0x20000000069,0x68],[0x1e84206a016,0x1ee4200a016,0x2840068016,0x2e40008016],[0x3e2e206a017,0x3e28200a017,0x15c260c64029,0x13c260c04029,0x1fc02ec00063,0x2000000006b,0x15e260068029,0x13e260008029,0x1fe000000063,0x1c1c2ec0006b],[0x3e260000031,0x3e260066031,0x3e2e2e6400f,0x3e282e0400f,0x3e000000062,0x2000000005a,0x2000006605a,0x20000000066,0x1fe02ec00063],[0x3e260000032,0x3e260066032,0x5e4ee02207,0x5e4ee62407,0x3e000000063,0x15c042e6402b,0x13c042e0402b,0x1fe000000063],[0xaed88ce018,0xc8d88ce018,0xae62ea4018,0xc862ea4018,0x67],[0x3e260000033,0x3e260066033,0x3e000000064,0x20000000051,0x20000066051,0x2000000006f,0x15e28208a01a,0x13e2e208a01a,0x68],[0x3e260000034,0x3e260066034,0x3e84206a019,0x3ee4200a019,0x1dcee2ea402c,0x1dc882ea402c,0x1dc2ea6e484f,0x20000000069,0x6b,0x6f],[0x3e260000035,0x3e260066035,0x3e84206a01a,0x3ee4200a01a,0x1dc4ea744a4f,0x22842e6401a,0x22e42e0401a,0x1c1c2ec0006b],[0x63e260000036,0x63e260066036,0x63e2e206a01b,0x63e28200a01b,0x63e000000065,0x620000000052,0x620000066052,0x62000000006d,0x620000000071,0x60000000005b,0x60000006605b,0x600000000061,0x60000000006a,0x60000000006e,0x600000000072,0x6c,0x70],[0x3e262000000,0x3e262066000,0x3e260000037,0x3e260066037,0x24260000037,0x24260066037],[0x3e262000007,0x3e262066007,0x3e26000000c,0x3e26006600c,0x2046200003c,0x2046206603c,0x1fc624000066,0x1dc626000066],[0x3e262000008,0x3e262066008,0x15c260c6402a,0x13c260c0402a,0x1e3e22000069,0x1c1e22000069,0x15e26006802a,0x13e26000802a,0x1e3c2ec00069,0x1c1c2ec00069],[0x3e2e2080006,0x3e282086006,0x3e26000003a,0x3e26006603a,0x20000000053,0x20000066053,0x1bc026000068,0x1e3c2ec00069]]
def rL4 : List (List ℕ):=[[0x63e262000009,0x63e262066009,0x63e26000003b,0x63e26006603b,0x620000000054,0x620000066054,0x1dbbe2400006a,0x1fbbe2600006a,0x60000000005c,0x60000006605c,0x600000000074,0x600000000075,0x600000000077,0x602200000077,0xea6e4850,0x76],[0x15dc620a000a,0x13dc620a600a,0x3e26000003d,0x3e26006603d,0x3e222000068,0x22222000068,0x1be26000003d,0x1be26006603d,0x1be224000068,0x1a2238000068],[0x63e26200000d,0x63e26206600d,0x63e26000003e,0x63e26006603e,0x63e200000061,0x63e22200006a,0x63e00000004c,0x63e00006604c,0x5e0ea6ea659,0x63e000000074,0x63e022000075,0x622200000061,0x62222200006a,0x7be26000003e,0x7be26006603e,0x7be22400006a,0x7be026000075,0x7a223800006a,0x79],[0x63e26000003f,0x63e26006603f,0x63e22200006c,0x63e00000004d,0x63e00006604d,0x5e0ea6ea650,0x63e0ea6e4850,0x63e022000076,0x62222200006c,0x165e262e6402d,0x105e262e0402d,0x3e3800000071,0x24220ee0006e,0x1fff800000071,0x163e26206a02d,0x103e26200a02d,0x3e3e0ee00071,0x22220000006e,0x1fffe0ee00071],[0x3e262000040,0x3e262066040,0x3e260000040,0x3e260066040,0x3e0ea6e484f,0x3e0ea6c4a4f,0x2220000006f,0x2222200006f,0xa200080049,0xc200086049,0x1be224000068,0x19e204000068],[0x63e262000041,0x63e262066041,0x63e260000041,0x63e260066041,0x63e80008004a,0x63ee0008604a,0x3bbe2400006a,0x39be0400006a,0x622200000071,0x622222000071,0x3fa80008004a,0x3fae0008604a,0x7be22400006a,0x79e20400006a,0x1c5e00000007c,0x3e3e00000071,0x3e3e22000071,0x7c],[0x63e262000042,0x63e262066042,0x63e260000042,0x63e260066042,0x63e200000061,0x63e222000061,0x63e80008004b,0x63ee0008604b,0x63e00000005f,0x63e000000077,0x63e022000077,0x622200000072,0x622222000072,0x600000000055,0x600000066055,0x1c43c0000007c,0x3e3e0ee00071,0x3e3e2ec00071],[0x63e262000043,0x63e262066043,0x63e260000043,0x63e260066043,0x63e20000006d,0x63e22200006d,0x63e000000047,0x63e000066047,0x62220000006d,0x62222200006d,0x60000000005d,0x60000006605d,0x7be026000075,0x79e006000075,0x22220ee0006e,0x22222ec0006e],[0x63e262000044,0x63e262066044,0x63e260000044,0x63e260066044,0x63e20000006e,0x63e22200006e,0x63e000000048,0x63e000066048,0x63e000000074,0x63e022000074,0x62220000006e,0x62222200006e,0x600000000056,0x600000066056,0x22220000006e,0x22222200006e],[0x63e262000045,0x63e262066045,0x63e260000045,0x63e260066045,0x63e200000070,0x63e222000070,0x63e0ea6e4850,0x63e0ea6c4a50,0x622200000070,0x622222000070,0x600000000057,0x600000066057,0x60000000007c,0x7c1c0000007c,0x163e00006c04b,0x103e00000c04b,0x79,0x22000079],[0x263e262000046,0x263e262066046,0x263e260000046,0x263e260066046,0x263e200000073,0x263e222000073,0x263e00000004e,0x263e00006604e,0x263e000000060,0x263e000000078,0x263e022000078,0x2622200000073,0x2622222000073,0x2600000000058,0x2600000066058,0x260000000007d,0x260000000007f,0x27c1c0000007d,0x200000000005e,0x200000006605e,0x200000000007a,0x200002200007a,0x200000000007e,0x2000000000080,0x21c1c0000007e,0x7b,0x2200007b,0x81],[],[0x3e200000000,0x3e200000083,0x1c20c6c0600,0x1ee2e40683,0x181ee2a40683,0x141c22a20083],[0x1e0a0008216,0x1e4a4228216,0x2216,0x404222216],[0x1e4a222e216,0xee02216,0x62c4c46211],[0x1c000040405,0x3e000000085,0x3e660000085,0x20000000083,0x18001a222228,0x22806e4422c,0x20000000086,0x20660000086,0x2217,0x1fe4c8c86233,0x1fe4c8ae6233],[0x1e406222216,0x1e842e44216,0x2406222216,0x2842e44216],[0x3e2e00e0005,0x3e200000085,0x3e8aecaa233,0x1e241a222219,0x15c262e44229,0x15c4a482821a,0x1e27a0002234,0x140da4cc4253,0x88],[0x3e2e00e0006,0x3e200000086,0x15c238c44206,0x1c20c6c0686,0x1e27882c4234,0x15c4a4c2c21a,0x1e27aee02234,0x19e8c4c4c21a],[0x1c200040405,0x181ee2a40683,0x18001a22222b,0x15c204e4422a,0x1fe66ee02232,0x180ba4c02253,0x184ba4802253],[0x19e21a222228,0x15c218e44228,0x1fc66c6c4232,0x1fe660002232],[0x63e200000009,0x63e200000087,0x23a20c6c0609,0x23a20c6c0687,0x4000c6c423f,0x620000000089,0x62000000008b,0x624040000089,0x600000000084,0x1a0001c22222d,0x1640018e4422d,0x60000000008a,0x60000000008c,0x60404000008a,0x223f,0x22000c6c0689,0x22000c6c068b,0x22404c6c0689],[],[0x200244202,0x8e],[0x3ce60c0004,0x1e2a2e04204,0x3ce2e44216,0x1e66e6c048f,0x8f,0x4224222216],[0x1c24604203,0x1e26000008f,0x5c24604203,0x1e66000008f,0x626200008f,0x666600008f],[0x1c1c3a600605,0x3e260000090,0x3e20000000a,0x3e200000083,0x1c20c6c060c,0x1ea638160088,0x1c5c3a600605,0x3e660000090,0x26262000090,0x1ea660160088,0x26666000090,0x1c1c22222217,0x91,0x1c5c26222217],[0x63e26000000d,0x63e260000084,0x63e260000092,0x5e26c6c060d,0x5e26c6c0692,0x621c0000000d,0x621c00000084,0x621c00000092,0x41c0c6c060d,0x41c0c6c0692,0x63e66000000d,0x63e660000084,0x63e660000092,0x5e66c6c060d,0x5e66c6c0692,0x62000000000d,0x620000000084,0x620000000092,0x4000c6c060d,0x4000c6c0692,0x1a5e26c6e0692,0x1a41c0c680692,0x1a5e66c6a0692,0x1a4000c740692,0x163e2600e0092,0x1621c00080092,0x163e6600a0092,0x1620000140092],[0x624222215],[0x3ce2e44216,0x262e542438,0xa222811,0x94]]
def rL5 : List (List ℕ):=[[0x1c0c6c0611,0x3c0e6c0411],[0x8e],[0x1c0ce40610,0x1e00004041c,0x1e000000097,0x8f,0x2e4e2413],[0x3e260000012,0x1ffe0c6c0612,0x1c00004041d,0x3e000000095,0x1c66e6c0498,0x20000000090,0x1c422e562439,0x1a3ee84a4839,0x20000000096,0x1e5e6ce40696,0x1a3c4e40281d,0x98,0x1fe66c6c0695],[],[0x404222215],[0x3ce0c44216,0x1e00000009a,0xc42281f,0x9b],[0x1e66000009a,0x66c6c069a],[0x1c000040420,0x3e00000009c,0x3e66000009c,0x1ca626160088,0x1e240e56243c,0x228084a483c,0x2000000009d,0x2066000009d,0xc422820,0x1fe00c6c069c,0x1fe66c6c069c],[0x1e200000013,0x1e2a0008216,0x1e0284e6616,0x1e0c84e6813,0x862e4429b,0x220000009b],[0x818e44218,0x1c0c6c0613,0x1e02226261f,0x26e8544838,0xee40410,0x2e4e249a,0x264000009b],[0x2e4e249a,0x402e4a249a],[0x1c6c6c0616,0x5c6c6c0616,0x66004041c,0x862e4429b,0x4866e4429b],[0x1c04c6c0629,0x1c1ee8544839,0x3e200000014,0x20818e4422c,0x1c20c6c062a,0x2080854483c,0x1c00c6c0629,0x1c5ee8544839,0x20000040423,0x2000000009f,0x200000000a1,0x2404000009f,0xa0,0xa2,0x40400000a0],[0x200000015,0x200002215],[0x1e200000016,0x1e200002216,0x1e20c42281f,0x3c0ae02611,0x1e00e40281c,0xa4],[0x1e26a222811,0x1e66a222811,0xee62421],[0x1c1d8040261d,0x1c1fae40281d,0x3e200000017,0x3e200002217,0x1c20c4c2620,0x3e20c422820,0x1c5d8040261d,0x1c5fae40281d,0x20000062422,0x200000000a5,0x200000000a6,0x240400000a5,0xee62422,0xee000a5,0xee000a6,0x404ee000a5],[0x1e20c42281f,0x6eb8a08618,0x1e00ee40497,0x626200008f,0x862e4429b],[0x1e200000018,0x1e4a6228216,0x1e20000009a,0x1e0c84e6813,0xa4],[0x3e200000019,0x3e200000085,0x3e20000009c,0x1c00c6c0633,0x1c00e6c0498,0x26262000090,0x2000000009f,0x200000000a9,0xa5,0xa8,0x19e66e4a24a2],[0x22e8544838,0x7cc6c46211,0x1e64c6c0638,0x1e64c6c069a,0x3c0a002811],[0x1c1ee8544839,0x3e20000001a,0x3e200000086,0x1c20c6c063a,0x3e20000009d,0x1c00c6c0632,0x3e0ce40696,0x240400000a9,0xee000a5,0xab],[0x1e26a222811,0x1e00c6c0694,0x46cc22216,0x2e4e249a],[0x1c1fae40281d,0x1c4c8ca6233,0x1c20c6c0639,0x1c20c6c069c,0x1c00c6c0631,0x1c00c6c0695,0x20000040424,0x200000000ad,0x19c26e4e24a2,0x1c1c22222217,0xa0,0x40400000ab],[0x3e260000095,0x3e660000095,0x1ea660160088,0x18000e56243d,0x200000000a1,0xa6,0xad,0x40400000ad],[0x1c04c6c0635,0x3e260000096,0x3e200000083,0x2080854483c,0x1c00c6c0635,0x3e660000096,0x20000040426,0xee000a6],[0x1c04c6c0634,0x3e260000098,0x3e20c422820,0x1c00c6c0634,0x3e660000098,0x20000040425,0x200000000a8,0x240400000a8,0x91,0x620e482414,0xa2],[0x23a04c6c0636,0x63e260000099,0x63e20000001b,0x63e200000087,0x23a20c6c063b,0x63e20000009e,0x23a00c6c0636,0x63e660000099,0x40000040427,0x6200000000aa,0x6200000000af,0x6240400000aa,0x600000000092,0x38000e50243e,0x6000000000a3,0x6000000000ac,0x6000000000b0,0x6040400000ac,0xa7,0xae,0xb1,0x40400000ae],[0x1c0ee46210,0x1c0ee40410,0x1c0ce40610,0x1e660000021,0x1e00004621c,0x1e00004041c,0x1e00024061c,0x1e668000821,0xee46210,0xee40410,0xce40610]]
def rL6 : List (List ℕ):=[[0x3e260000022,0x3e260046223,0x3e260040423,0x3e260240623,0x3e268000822,0x21c00000022,0x21c00046223,0x21c00040423,0x21c00240623,0x21c08000822,0x3e660000022,0x3e660046223,0x3e660040423,0x3e660240623,0x3e668000822,0x20000000022,0x20000046223,0x20000040423,0x20000240623,0x20008000822,0xb3,0x1fe6600000b3,0x40400000b3,0x1e27a00000b3],[0x1e268000821,0x6ab8808218,0x6eb8808618,0x5c4c6c42a4,0x1e66c062821,0x6aa4808218,0x6ea4808618,0x404c6c42a4],[0x3e268000822,0x21c00000024,0x1fe7882c4234,0x1fe7882c0634,0x21c082c42a5,0x3e660000025,0x1c00c6c4232,0x3e660040426,0x1c00c6c0632,0x3e6682c42a6,0x20000000024,0x1e27882c4234,0x1e27882c0634,0x200082c42a5,0x624b3,0xb5],[0x63e260000027,0x5e26c6c423f,0x5e260040427,0x5e26c6c063f,0x5e26c6c42a7,0x621c00000027,0x41c0c6c423f,0x41c00040427,0x41c0c6c063f,0x41c0c6c42a7,0x63e660000027,0x5e66c6c423f,0x5e660040427,0x5e66c6c063f,0x5e66c6c42a7,0x620000000027,0x4000c6c423f,0x40000040427,0x4000c6c063f,0x4000c6c42a7,0x6000000000b4,0x6000000000b6,0x7fe6600000b6,0x6040400000b6,0x7e27a00000b6,0x624b4,0x404b6,0x1fe6600404b6,0x40400404b6,0x1e27a00404b6],[0x1ffe00000019,0x1fe41a222219,0x21c0c6c06a0,0x3e66000002b,0x19e67a22222b,0x19e66e56243d,0x3e66c6c063d,0x3e66c6c06a2,0x1e3e00000019,0x1e241a222219,0x2000c6c06a0,0xee624b3,0x181c0e4824a0,0x19e66e4a24a2,0x18000e5424a0],[0x63e26000002d,0x1a3e27c22222d,0x19e26e50243e,0x5e26c6c063e,0x5e26c6c06a3,0x621c0000002d,0x1a21c1c22222d,0x181c0e50243e,0x41c0c6c063e,0x41c0c6c06a3,0x63e66000002d,0x1a3e67c22222d,0x19e66e50243e,0x5e66c6c063e,0x5e66c6c06a3,0x62000000002d,0x1a2001c22222d,0x18000e50243e,0x4000c6c063e,0x4000c6c06a3,0x6000000000b8,0x7fe6600000b8,0x6040400000b8,0x7e27a00000b8,0xee624b4,0x19e26e4e24a3,0x181c0e4824a3,0x19e66e4a24a3,0x18000e5424a3],[0x3e260040424,0x21c0c422824,0x19eb82a02253,0x3e6600000ad,0x3e66c6c0640,0x3e66c6c06a8,0x20000000040,0x140d84cc4253,0x200000000a8,0x2000c6c06ad,0x1463a2080090,0x181c0e4824a0,0x15e2684e48a0],[0x3e260040426,0x1c200000040,0x15c4b882821a,0x21c000000a9,0x25c4c6c06ab,0x19fee4c40683,0x19e66e56243d,0x2bc684e4814,0x1dc200000040,0x15c4a482821a,0x200000000a9,0x2404c6c06ab,0x404c4c26b5],[0x3e260040425,0x21c00000088,0x19c7ae4a24a2,0x15c3a84e48a2,0x3e66c422825,0x20000000088,0x19c66e4a24a2,0x15c2684e48a2,0x88,0x19e66e4a24a2,0x15e2684e48a2],[0x5e260040427,0x621c00000041,0x621c00000089,0x621c000000aa,0x41c0c6c06ae,0x63e660000043,0x63e66000008b,0x63e6600000af,0x5e66c6c0645,0x5e66c6c06b1,0x620000000041,0x620000000089,0x6200000000aa,0x4000c6c06ae,0x1a5e26c6e0692,0x6000000000b8,0x75e2684e48a3,0x6000000000bb,0xc4228b6,0xba,0xbc,0x1c1c000000ba],[0x63e260000084,0x19e26e50243e,0x75e26856483e,0x621c00000042,0x621c0000008a,0x621c000000ac,0x41c0c6c0642,0x41c0c6c06ac,0x63e660000044,0x63e66000008c,0x63e6600000b0,0x5e66c6c0644,0x5e66c6c06b0,0x620000000042,0x62000000008a,0x6200000000ac,0x4000c6c0642,0x4000c6c06ac,0x6000000000b6,0x6040400000bb,0xc4c26b6,0x404c6c06bb],[0x263e260000046,0x263e26000008d,0x263e2600000b2,0x667e26c6c0646,0x667e26c6c06b2,0x2621c00000046,0x2621c0000008d,0x2621c000000b2,0x6661c0c6c0646,0x6661c0c6c06b2,0x263e660000046,0x263e66000008d,0x263e6600000b2,0x667e66c6c0646,0x667e66c6c06b2,0x2620000000046,0x262000000008d,0x26200000000b2,0x666000c6c0646,0x666000c6c06b2,0x26000000000b7,0x26000000000bd,0x27fe6600000bd,0x26040400000bd,0x27e27a00000bd,0x2000000000093,0x20000000000b9,0x1040001ae442b9,0x20000000000be,0x21fe6600000be,0x20040400000be,0x21e27a00000be,0x660000c4c26b7,0x660000c6c06bd,0x67fe66c6c06bd,0x660404c6c06bd,0x67e27ac6c06bd],[0x3e262000083,0x1be27a422428,0x3e260000083,0x19e27a422428,0x1fe80016224f,0x3ec0eea6253,0x3ec2eca6253,0x1de80016224f,0x3ec0ee86253,0x3ec2ec86253,0x426ee02214,0x626ec02214],[0x1e3c2e362239,0x5e4ee02207,0x3ec0eea6253,0x3ee2e4420a,0x3ea62e0225a,0x1bcceeeae23d,0x1e3c2ec02239,0x15ec0eeae253],[0x1be27a422428,0x1ee4e40683,0x46e36223c,0x1be26c422828,0x46ec0223c],[0x1bfee4840683,0x1be26e36223d,0x19fee4840683,0x19e26e36223d,0x1bcceef4c23d,0x19cceed4c23d,0x1bcceee8c23d,0x19cceec8c23d,0x1be26ee0223d,0x19e26ec0223d],[0x63e262000084,0x1be26e30223e,0x63e260000084,0x19e26e30223e,0x41cea6ea661,0x63e2000000c1,0x63e2220000c1,0x63e000000048,0x63e0000000c0,0x5e0ea6ea674,0x63e0000000c2,0x63e0220000c2,0x400ea6ea661,0x6222000000c1,0x6222220000c1,0x6000000000c3,0x1be26ee0223e,0x19e26ec0223e,0x163e0000a00c0],[0x1ca200a210,0x1ca206a410,0x1e0aec0a21f,0x1e0aec6a41f,0x3cc82e081f,0x3cc82c0a1f,0xccc40810,0xcce40a10],[],[0x1c0c6c0611,0x1cc82c0a1f,0x1e0a200a216,0x1e0a206a416,0x1e0000000c6,0x42c46c62a4],[0x1c0ce40610,0x1e2cce40a10,0x1e022002213,0x1e022062413,0x1e408000cc6,0x2ec02213,0x2ec62413,0x4c8c00cc6],[0x5cc828081f,0x1e0000000c6,0x42c424081f,0x408000cc6],[0x1cc82c0a1f,0x42cca40811,0x4c8c00cc6],[0x1e2cce40a10,0x1e0e2e44218,0x1e082e44418,0xa08a00821,0x42c46c62a4],[0x1ffe0c6c0612,0x3e2000000c5,0x1c0a200a219,0x1c0a206a419,0x3e0000000c9,0x20c0ee86253,0x20c0ee80453,0x1fcc6c4e485a,0x200000000c7,0x200000000ca,0x1be2c4240824,0xc8,0xcb],[0x3e262000083,0x3e262066083,0x20878e4422c,0x20e78e4442c,0x3e406240626,0x1cc4c4e485a,0x3e2220000c7,0x3e404240626,0x1cc6c4e485a,0x3e0220000c7,0x20862e4422c,0x20e62e4442c,0x242240000c7,0x240260000c7,0x86262800b5,0x86242a00b5],[0x3e260002217,0x3e260062417,0x1bfe26240624,0x1bdcc6240824,0x3e2220000c8,0x1bfe24240624,0x1bdcc4240824,0x3e0220000c8,0x24260002214,0x24260062414,0x24228000cc7,0x24028000ec7,0x426ee02214,0x426ee62414,0x42c8e00cc7,0x40c8e00ec7],[0x1e6a622e216,0x1e6a642e416,0x1e4a622e216,0x1e4a642e416,0x5cc828081f,0x7cc8280a1f,0x66c6a462a4,0x44c6a462a4],[0x3e262000085,0x3e262066085,0x3e260000085,0x3e260066085,0x1c0ea6ea664,0x3e0000000c9,0x3e0220000c9,0x242240000c7,0x262040000c7,0x200000000cf,0x4228000cc7,0x6208000cc7,0xc00000ccf],[0x5cc6a46211,0x5cc6a40411,0x7cc6a46211,0x7cc6a40411,0x1ea08800821,0x1ea28800a21,0x5ccca40811,0x7ccca40a11]]
def rL7 : List (List ℕ):=[[0x3e262000086,0x3e262066086,0x3e260000086,0x3e260066086,0x1cc4c4e485a,0x1cc4c4c4a5a,0x1c0ea6ea663,0x3e0000000ca,0x3e0220000ca,0x222000000cf,0x42c8e00cc7,0x62c8c00cc7,0xd1],[0x1c6c8aa6233,0x1c6c8aa0433,0x1c4c8aa6233,0x1c4c8aa0433,0x1bdcc6240824,0x19dcc6240a24,0x1c0ea6ea662,0x3e0000000cb,0x3e0220000cb,0x20000046249,0x20000040449,0x22c00000ecf,0x86262800b5,0x84062800b5,0x22000000d1],[0x63e262000087,0x63e262066087,0x63e260000087,0x63e260066087,0x23a2ea6ea665,0x63e2000000cc,0x63e2220000cc,0x23a0ea6ea665,0x63e0000000cc,0x63e0220000cc,0x4000004624a,0x4000004044a,0x6200000000d0,0x6222000000d0,0x6000000000c0,0x6000000660c0,0x6000000000cd,0x6000220000cd,0x6000000000d2,0x6022000000d2,0xce,0x220000ce,0xd3,0x22000000d3],[0x1e6682c0616,0x1eaaa2eacc6,0xe60c0409b],[0x1e282e04018,0x1e0c82c0a13,0x228c6e4838,0x222206249b],[0x3e2e206a019,0x1c2a206a419,0x1c00c6c0617,0x1c0ee6ea2c8,0x1c1e882e4839,0x2002206609f,0x200000000d5,0x200000000d6,0x1c1c8c6e4839,0x2206249f,0x404d5,0x404d6],[0x1e2682c4216,0x40e68629a,0x44c82a0c94],[0x1c26c6c4217,0x20e682e483c,0x204620660a1,0x200000000d8,0x222000000d8,0xe6c6e483c,0x4620624a1,0x404d8,0x22000404d8],[0x4aa760e218,0x6aa760e218,0x1c882e4838,0x1c882c4a38,0x1e08c6ea667,0x44c8340c94,0x66c8340c94,0x8c6e4838,0x8c6c4a38],[0x1882e4234,0x1882c4234,0x1ffe882e4839,0x1ffe882c4a39,0x3e000000049,0x3e882ea669,0x3e0000000d8,0x3e0220000d8,0x1fc0ea6ea663,0x222000000d6,0x222220000d6,0x1be2600624a0,0x19e2620624a0,0xda],[0x1c04c6e4232,0x1c04c6c4232,0x1e882ea66b,0x3e2000000d5,0x3e2220000d5,0x3ee682e483c,0x3ee682c4a3c,0x1c1e882ea66b,0x222000000d5,0x222220000d5,0x1be2600624a2,0x19e2620624a2],[0x5e26c6e423f,0x5e26c6c423f,0x41cea6ea66c,0x63e2000000d7,0x63e2220000d7,0x63e00000004a,0x5e00004044a,0x5e0ea6ea676,0x63e0000000d9,0x63e0220000d9,0x400ea6ea66c,0x6222000000d7,0x6222220000d7,0x7be2600660a3,0x79e2620660a3,0x6000000000db,0x6000000000dc,0x7c1c000000db,0x1be2600624a3,0x19e2620624a3,0x404db,0x404dc,0x1c1c000404db],[0x1c84e44416,0xbca40688a4,0x66a222816,0xe6000809b,0x66ca68c4a4],[0x1e26006608f,0x1e66c6c0613,0x1e0ea6ea6c6,0x44c6a66097],[0x3c26422416,0x1e0cc6c0a16,0x66ca68c4a4],[0x3e260066090,0x3e2e206a01a,0x3ec0eea0453,0x1c00c6c0614,0x1c0ea6ea6c7,0x200000000de,0x1a24da6a62a8,0x1be04a222829,0x2ec6249f,0xdf,0xe0],[0x3e262066083,0x47a22222c,0x1ec038166088,0x1e66da6862a9,0x1c66da6a62a9,0x1be26a22282a,0x46ec624a1,0xc20000e0e0,0xc00000c0e0],[0x1e666222213,0x5c4406608f,0x1e466222213,0x7c4406608f,0x1e66a222813,0x1e46a222a13,0xea6ea667,0x44c4866097,0x66c4866097],[0x67a222219,0x25c44066090,0x47a222219,0x27c44066090,0x3e800080049,0x66da6862a9,0x44da6862a9,0x200ea6ea668,0x1a04da6862a8,0x1806da6862a8,0x1be26ee624a0,0x19e26ec624a0,0xe3,0x1fec00000ccf],[0x1bdc44222229,0x1ffe04422417,0x19dc44222229,0x1ffe24422417,0x1bc3aa222829,0x19c3aa222a29,0x1c8846ea666,0x2dc0000e0e0,0x2dc2200e0e0,0x200ea6ea666,0x222000000e0,0x222220000e0,0xcc00086ecf,0x1e2c000010cf],[0x1be27a22222b,0xc042166088,0x19e27a22222b,0xc040166088,0x3e2000000de,0x3e2220000de,0x222000000de,0x222220000de,0x1be26ee624a2,0x19e26ec624a2,0xcc00086ecf,0x1ccc00146ecf],[0x1bdc6622222a,0x3e262066091,0x19dc6622222a,0x3e260066091,0x21cea6ea669,0x3e2000000df,0x3e2220000df,0x1bdc6a22282a,0x19dc6a222a2a,0x200ea6ea669,0x222000000df,0x222220000df,0xe3,0x1c1c000000e3],[0x183e27c22222d,0x63e262066092,0x1a3e27c22222d,0x63e260066092,0x41cea6ea66a,0x63e2000000e1,0x63e2220000e1,0x63e00000004b,0x63e0000660c0,0x5e0ea6ea675,0x63e0000000e2,0x63e0220000e2,0x400ea6ea66a,0x6222000000e1,0x6222220000e1,0x6000000000e4,0x6000000000e6,0x7c1c000000e4,0x1be26ee624a3,0x19e26ec624a3,0xe5,0xe7,0x1c1c000000e5],[0x1e260066094,0x1e282e44418,0x1e02c422a18,0x66ca68c4a4,0xc8a00aeaa4],[0x3e260066095,0x1c2a206a419,0x1c0ea6ea6cb,0x1bcceeeae23d,0x200000000de,0x222ea6ea6e0,0x66c42281a,0x22ea62aad6,0xe9],[0x3e260066096,0x3ec0eea0453,0x1c66c6c061a,0x1c0ea6ea6ca,0x20000002251,0x200000000d5,0x22ea6ea6d6],[0x1e260066097,0x44c6a66097,0xaea48c8697],[0x3e260066098,0x1c66c6c0619,0x1c0ea6ea6c9,0x15c042e4422b,0x200000404d5,0x200000000ec,0x15ec0eeae253,0xdf,0x140eb80888a8],[0x63e260066099,0x63e2e206a01b,0x63e2000000cc,0x23a00c6c061b,0x23a0ea6ea6cc,0x40000002252,0x6200000000d7,0x6200000000ea,0x422ea6ea6ed,0x6000000000c1,0x6000000000e1,0x2422ea6ea6c1,0x2422ea6ea6e1,0x6000000000eb,0x2422ea6ea6eb,0x22ea6e4852,0x2222ea6ea6d7,0xed,0x2222ea6ea6ea],[0x3e262066085,0x3e8aeaaa233,0x3e26006609c,0x1e66da6862a9,0x262ea6ee6e0,0x15cc820aacad,0xea6e4853,0xea62aad8,0x1be2ea6ce6de]]
def rL8 : List (List ℕ):=[[0x3e262066086,0x1c26c6c0686,0x3e26006609d,0x200000000d8,0x15cc8208aead,0xea6ea6d8,0x1bea2c680ead],[0x63e262066087,0x23a26c6c0687,0x63e26006609e,0x40000002254,0x6200000000d9,0x6200000000ef,0x6222000000ef,0x6000000000c2,0x6000000000e2,0x2400ea6ea6c2,0x2400ea6ea6e2,0x6000000000f0,0x6022000000f0,0xea6e4854,0x2200ea6ea6d9,0x2200ea6ea6ef,0x2222ea6ea6ef],[0x1ffe04422417,0x87ae44219,0x3e2600660a0,0x286382800b5,0xbe0a6ce614,0xc8ba08aaa9,0x200ea6ea65a,0x15ca084ae83d,0x200ea6c86de,0x862e44219,0x1be2600660a0,0xc8a208aea9,0x1a00ea6d26de],[0x15fe04820083,0x3e262066091,0x15e27ae4422b,0x3e2600660a2,0x1c40c4a262c,0x15eeba0aaaa8,0x1dc40c4a262c,0x142eba0aaaa8,0x15e262e4422b,0x1be2600660a2,0x15eea20aaca8,0x142ea20ab0a8],[0x63e262000084,0x63e262066092,0x165e27ae4422d,0x63e2600660a3,0x41cea6ea65b,0x41cea6ea6c1,0x41cea6c86e1,0x63e00000004c,0x63e0000000cd,0x5e0ea6ea65c,0x5e0ea6ea6c2,0x5e0ea6c86e2,0x400ea6ea65b,0x400ea6ea6c1,0x400ea6c86e1,0x165e262e4422d,0x7be2600660a3,0x1841cea6ce6e1,0x185e0ea6cc6e2,0x18400ea6d26e1,0xf2,0xf3,0x1c1c000000f2],[0x180002234,0x3e2600660a5,0x3eee2e8402c,0x25c28000cc7,0x3e0ea6e4853,0x3e0ea6288d8,0x200ea6ea651,0x1bc04c42282b,0x200ea6288d5,0x1be26ee624a0,0x14ee58aea6e9],[0x1c04ee02232,0x3e2600660a6,0x3e64c42281a,0x21cea6288d6,0x25c60062414,0x2264c42281a,0x200ea6288d6,0x1be26ee0223d,0x1be26ee624a2],[0x63e26000223f,0x63e2600660a7,0x41cea6ea652,0x621cea6e4852,0x41cea6c86d7,0x63e00000004d,0x63e0000000ce,0x5e0ea6ea654,0x63e0ea6e4854,0x5e0ea6c86d9,0x400ea6ea652,0x6200ea6e4852,0x400ea6c86d7,0x7be26000223e,0x7be2600624a3,0x6000000000f5,0x6000000000f6,0x7c1c000000f5,0x1be26ee0223e,0x1be26ee624a3,0xee000f5,0xee000f6,0x1c1c0ee000f5],[0x15ed86ae4253,0x3e2620660a8,0x15ed86ac4253,0x3e2600660a8,0x3e0ea6e4853,0x3e0ea6c4a53,0x200ea6ea66f,0x222000000ec,0x222220000ec,0xe3,0x15eea20aaca8,0x15eea00a8ca8],[0x15c6a762e21a,0x3e2620660a9,0x15c4a762e21a,0x3e2600660a9,0x2bc00080049,0x3e0000000cf,0x15cc8214acad,0x15cc80148cad,0x1bcae84ae853,0x19cae84aea53,0x14ee58aea6e9,0x14ee58ac86e9],[0x63e262000089,0x63e2620660aa,0x63e260000089,0x63e2600660aa,0x63e80008004a,0x63e0000000d0,0x63e0000000ef,0x63e0220000ef,0x400ea6ea670,0x400ea6ea6ed,0x400ea6c86ed,0x6000000000e4,0x1841cea6ce6e1,0x1a41cea6ee6e1,0x6000000000f9,0xf5,0x220000f5,0xf8,0x16222000720e6],[0x1bc8c6a5221a,0x3e2620660ab,0x19c8c6a5221a,0x3e2600660ab,0x15ca084b283d,0x15ca284b2a3d,0x3e0000000d1,0x15c0986ea668,0x1bca2c6810ad,0x19ca0c6810ad,0x200ea6e4851,0x200ea6c4a51,0xda],[0x63e26200008a,0x63e2620660ac,0x63e26000008a,0x63e2600660ac,0x41cea6ea6c1,0x41cea6c86c1,0x63e80008004b,0x63e0000000d2,0x5e0ea6ea677,0x63e0000000f0,0x63e0220000f0,0x400ea6ea66e,0x400ea6ea6eb,0x400ea6c86eb,0x6000000000db,0x7c1c000000f9,0xee000f5,0x2ec000f5,0xfb],[0x5e26c6e0689,0x63e2620660ae,0x5e26c6c0689,0x63e2600660ae,0x621cea6e4852,0x621cea6c4a52,0x63e0000000d3,0x35d8846ea66a,0x5e0ea6ea6ef,0x5e0ea6c86ef,0x400ea6ea66d,0x400ea6ea6ea,0x400ea6c86ea,0x600000002255,0x6000000404db,0x32ac0010eef9,0x165e20006e0e6,0xe5,0xf2,0x220000f2,0x1c1c000000fb],[0x63e26200008b,0x63e2620660af,0x63e26000008b,0x63e2600660af,0x63e2000000ea,0x63e2220000ea,0x5e00004044a,0x6222000000ea,0x6222220000ea,0x6000000000c3,0x6000000000e6,0x185e0ea6cc6e2,0x1a5e0ea6ec6e2,0xf6,0x220000f6,0x32ac0016eef9,0x1f2ac00172ef9],[0x63e26200008c,0x63e2620660b0,0x63e26000008c,0x63e2600660b0,0x41cea6ea672,0x63e2000000eb,0x63e2220000eb,0x63e0000660c0,0x5e0ea6ea6c2,0x5e0ea6c86c2,0x400ea6ea672,0x6222000000eb,0x6222220000eb,0x600000002257,0x6000000000dc,0xee000f6,0x2ec000f6],[0x5e26c6e068b,0x63e2620660b1,0x5e26c6c068b,0x63e2600660b1,0x41cea6ea671,0x63e2000000ed,0x63e2220000ed,0x63e0ea6e4854,0x63e0ea6c4a54,0x400ea6ea671,0x6222000000ed,0x6222220000ed,0x600000002256,0x6000000404dc,0x6000000000f8,0x7c1c000000f8,0x163e0000a00c0,0xe7,0xf3,0x220000f3],[0x263e26200008d,0x263e2620660b2,0x263e26000008d,0x263e2600660b2,0x6661cea6ea673,0x263e2000000ee,0x263e2220000ee,0x263e00000004e,0x263e0000000d4,0x667e0ea6ea678,0x263e0000000f1,0x263e0220000f1,0x66600ea6ea673,0x26222000000ee,0x26222220000ee,0x400000002258,0x26000000000dd,0x26000000000fa,0x26000000000fe,0x27c1c000000fa,0x20000000000c4,0x20000000000e8,0x20000000000f4,0x20000220000f4,0x20000000000fc,0x20000000000ff,0x21c1c000000fc,0xf7,0x220000f7,0xfd,0x100,0x1c1c000000fd],[0x3e2620660b5,0x3e2600660b5,0x15dc484e483d,0x15dc484c4a3d,0x1c0000660da,0x3e0ea6ea66f,0x1a85856000e9,0x1887856000e9,0x15c04a6e483d,0x15c04a6c4a3d,0x660da,0x1fe0ea6ea66f,0x1a84456000e9,0x1886456000e9],[0x63e2620660b6,0x63e2600660b6,0x75dc484e483e,0x75dc484c4a3e,0x61c000000055,0x61c0000660db,0x2238e84ea671,0x61c0e84ea6f5,0x61c0e84c86f5,0x622200000056,0x622200002257,0x6222000660dc,0x400ea6ea66e,0x6222e84ea6f6,0x6222e84c86f6,0x600000000055,0x6000000660db,0x3e38e84ea671,0x6000e84ea6f5,0x6000e84c86f5,0x163e262e640b8,0x163e260c640b8,0x102],[0x263e2620660b7,0x263e2600660b7,0x263e200000058,0x43e200002258,0x263e2000660dd,0x43e2ea6ea67b,0x43e2ea6ea6f7,0x43e2ea6c86f7,0x261c000000058,0x41c000002258,0x261c0000660dd,0x41c0ea6ea67b,0x41c0ea6ea6f7,0x41c0ea6c86f7,0x2622200000058,0x422200002258,0x26222000660dd,0x4222ea6ea67b,0x4222ea6ea6f7,0x4222ea6c86f7,0x2600000000058,0x400000002258,0x26000000660dd,0x4000ea6ea67b,0x4000ea6ea6f7,0x4000ea6c86f7,0x1043e262e442b9,0x1043e260c442b9,0x2000000000103,0x2222200000103,0x21c1c00000103,0x23e3e00000103,0x1063e262e640b9,0x1063e260c640b9,0x2303,0x222200002303,0x1c1c00002303,0x3e3e00002303],[0x185dc4c680692,0x63e2620660b8,0x1a5dc4c680692,0x63e2600660b8,0x23a80008004a,0x61c0000660e4,0x61c0ea6ea6f2,0x61c0ea6c86f2,0x62220000005d,0x6222000000c3,0x6222000660e6,0x6222ea6ea679,0x6222ea6ea6f3,0x6222ea6c86f3,0x3fa80008004a,0x6000000660e4,0x6000ea6ea6f2,0x6000ea6c86f2,0x163e26206a0b8,0x163e2600680b8,0x161c00006c0e4,0x16222000720e6,0x16000000700e4],[0x263e262000093,0x263e2620660b9,0x263e260000093,0x263e2600660b9,0x263e20000005e,0x263e2000000c4,0x263e2000660e8,0x43e2ea6ea67a,0x43e2ea6ea6f4,0x43e2ea6c86f4,0x261c00000005e,0x261c0000000c4,0x261c0000660e8,0x41c0ea6ea67a,0x41c0ea6ea6f4,0x41c0ea6c86f4,0x262220000005e,0x26222000000c4,0x26222000660e8,0x4222ea6ea67a,0x4222ea6ea6f4,0x4222ea6c86f4,0x260000000005e,0x26000000000c4,0x26000000660e8,0x4000ea6ea67a,0x4000ea6ea6f4,0x4000ea6c86f4,0x2000000000105,0x2222200000105,0x21c1c00000105,0x23e3e00000105,0x1063e26206a0b9,0x1063e2600680b9,0x1063e20006e0e8,0x1061c00006c0e8,0x106222000720e8,0x106000000700e8],[0x63e2620000ba,0x63e2620660ba,0x63e2600000ba,0x63e2600660ba,0x63e200002255,0x63e200062455,0x61c0ea6e4855,0x61c0ea6c4a55,0x12ac0010ccf9,0x14cc0010ccf9,0x6222ea6ea67c,0x6222ea6ea6f8,0x6222ea6c86f8,0x60000000007c,0x6000000000f8,0x6000000660f8,0x384aea70eef9,0x3a6aea70eef9,0x161c00006c0e4,0x101c00000c0e4,0x183e2ea6ce6e4,0x1a3e2ea6ee6e4],[0x63e2620000bb,0x63e2620660bb,0x63e2600000bb,0x63e2600660bb,0x63e200002257,0x63e200062457,0x5e00000007c,0x61c0000000f9,0x61c0000660f9,0x7ddcea6ea6fb,0x7ddcea6c86fb,0x6222000000c3,0x6222000660c3,0x185c2ea68a6c0,0x1a5c2ea6886c0,0x1c5e00000007c,0x6000000000f9,0x6000000660f9,0x7c1cea6ea6fb,0x7c1cea6c86fb,0x1c1cea6ea702,0x1c1cea6c8702],[0x63e2620000bc,0x63e2620660bc,0x63e2600000bc,0x63e2600660bc,0x63e200002256,0x63e200062456,0x1643e000720e6,0x1043e000120e6,0x185feea6ce6e6,0x1a5feea6ee6e6,0x6222ea6e4856,0x6222ea6c4a56,0x16422000720e6,0x10422000120e6,0x185e2ea6ce6e6,0x1a5e2ea6ee6e6,0x16222000720e6,0x10222000120e6,0x183e2ea6ce6e6,0x1a3e2ea6ee6e6],[0x263e2620000bd,0x263e2620660bd,0x263e2600000bd,0x263e2600660bd,0x43e200002258,0x43e200062458,0x261c00000007d,0x261c0000000fa,0x261c0000660fa,0x41c0ea6ea6fd,0x41c0ea6c86fd,0x262220000007f,0x26222000000fe,0x26222000660fe,0x4222ea6ea681,0x4222ea6ea700,0x4222ea6c8700,0x260000000007d,0x26000000000fa,0x26000000660fa,0x4000ea6ea6fd,0x4000ea6c86fd,0x2000000000105,0x2000000066105,0x1e43e2ea6ce6e8,0x1c43e2ea6ee6e8,0x2000000000108,0xea6e4903,0xea6c4b03,0x107,0x109,0x1c1c000000107],[0x263e2620000be,0x263e2620660be,0x263e2600000be,0x263e2600660be,0x263e2000000c4,0x263e2000660c4,0x43e2ea6ea6c4,0x43e2ea6c86c4,0x261c00000007e,0x261c0000000fc,0x261c0000660fc,0x41c0ea6ea67e,0x41c0ea6ea6fc,0x41c0ea6c86fc,0x2622200000080,0x26222000000ff,0x26222000660ff,0x4222ea6ea680,0x4222ea6ea6ff,0x4222ea6c86ff,0x260000000007e,0x26000000000fc,0x26000000660fc,0x4000ea6ea67e,0x4000ea6ea6fc,0x4000ea6c86fc,0x2000000000103,0x2000000066103,0x21c1c00000108,0xea6ea703,0xea6c8703,0x1c1cea6ea708],[0xe263e2620000bf,0xe263e2620660bf,0xe263e2600000bf,0xe263e2600660bf,0xe263e200000082,0xe263e200000101,0xe263e200066101,0x22a3e2ea6ea682,0x22a3e2ea6ea701,0x22a3e2ea6c8701,0xe261c000000082,0xe261c000000101,0xe261c000066101,0x22a1c0ea6ea682,0x22a1c0ea6ea701,0x22a1c0ea6c8701,0xe2622200000082,0xe2622200000101,0xe2622200066101,0x22a222ea6ea682,0x22a222ea6ea701,0x22a222ea6c8701,0xe2600000000082,0xe2600000000101,0xe2600000066101,0x22a000ea6ea682,0x22a000ea6ea701,0x22a000ea6c8701,0xe2000000000104,0xe2000000066104,0xe200000000010a,0xe222220000010a,0xe21c1c0000010a,0xe23e3e0000010a,0xe0000000000106,0xe0000000066106,0x2c0000ea6ea706,0x2c0000ea6c8706,0xe000000000010b,0xe022220000010b,0xe01c1c0000010b,0xe03e3e0000010b,0x220000ea6ea704,0x220000ea6c8704,0x220000ea6ea70a,0x222222ea6ea70a,0x221c1cea6ea70a,0x223e3eea6ea70a]]
def rL : List (List ℕ):=rL0 ++ rL1 ++ rL2 ++ rL3 ++ rL4 ++ rL5 ++ rL6 ++ rL7 ++ rL8
def bM (L : Pairs) (idx : ℕ) : List (ℕ × ℕ)->List ℕ->Bool
  | [],_ => true
  | (i,j) :: rest,rs =>
    match bz (L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))) with
    | none => bM L idx rest rs
    | some m => match rs with
      | [] => false
      | r :: rs' =>
        let ci:=r % 512
        ci < idx &&
          bz ((decE 15 (eL.getD ci 0)).map (relabel (decodeX (r / 512)))) == some m &&
          bM L idx rest rs'
theorem cV (L : Pairs) (idx : ℕ) (ps : List (ℕ × ℕ)) (rs : List ℕ)
    (ok : bM L idx ps rs = true) {i j m : ℕ} (hmem : (i,j) ∈ ps)
    (hm : bz (L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))) = some m) :
    ∃ ci wx,ci < idx /\
      (L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))).Perm
        ((decE 15 (eL.getD ci 0)).map (relabel (decodeX wx))):=by
  induction ps generalizing rs with
  | nil => cases hmem
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [bM] at ok
    cases hpm : bz (L.map (relabel (merge (Fin.ofNat 15 a) (Fin.ofNat 15 b)))) with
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
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        rcases List.mem_cons.mp hmem with h | h
        · cases h
          rw [hm] at hpm; cases hpm
          exact ⟨r % 512,r / 512,ok.1.1,cJ hm ok.1.2⟩
        · exact ih rs' ok.2 h
def bG (idx : ℕ) : Bool:=
  let E:=decE 15 (eL.getD idx 0)
  let k:=maxV E + 1
  (dn (pL.getD idx []) []).check 3 E && decide (k ≤ 15) &&
    bM E idx (cg k) (rL.getD idx [])
set_option maxHeartbeats 0 in
theorem ok0 : ∀ i : Fin 34,bG (8 * i.val) = true:=by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
theorem ok1 : ∀ i : Fin 34,bG (8 * i.val + 1) = true:=by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
theorem ok2 : ∀ i : Fin 34,bG (8 * i.val + 2) = true:=by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
theorem ok3 : ∀ i : Fin 34,bG (8 * i.val + 3) = true:=by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
theorem ok4 : ∀ i : Fin 34,bG (8 * i.val + 4) = true:=by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
theorem ok5 : ∀ i : Fin 33,bG (8 * i.val + 5) = true:=by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
theorem ok6 : ∀ i : Fin 33,bG (8 * i.val + 6) = true:=by
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
theorem ok7 : ∀ i : Fin 33,bG (8 * i.val + 7) = true:=by
  intro i; fin_cases i <;> decide +kernel
theorem allOk (idx : ℕ) (h : idx < 269) : bG idx = true:=by
  match hmod : idx % 8 with
  | 0 =>
    have e : 8 * (idx / 8) = idx:=by omega
    rw [← e]; exact ok0 ⟨idx / 8,by omega⟩
  | 1 =>
    have e : 8 * (idx / 8) + 1 = idx:=by omega
    rw [← e]; exact ok1 ⟨idx / 8,by omega⟩
  | 2 =>
    have e : 8 * (idx / 8) + 2 = idx:=by omega
    rw [← e]; exact ok2 ⟨idx / 8,by omega⟩
  | 3 =>
    have e : 8 * (idx / 8) + 3 = idx:=by omega
    rw [← e]; exact ok3 ⟨idx / 8,by omega⟩
  | 4 =>
    have e : 8 * (idx / 8) + 4 = idx:=by omega
    rw [← e]; exact ok4 ⟨idx / 8,by omega⟩
  | 5 =>
    have e : 8 * (idx / 8) + 5 = idx:=by omega
    rw [← e]; exact ok5 ⟨idx / 8,by omega⟩
  | 6 =>
    have e : 8 * (idx / 8) + 6 = idx:=by omega
    rw [← e]; exact ok6 ⟨idx / 8,by omega⟩
  | 7 =>
    have e : 8 * (idx / 8) + 7 = idx:=by omega
    rw [← e]; exact ok7 ⟨idx / 8,by omega⟩
  | _ + 8 => omega
theorem dJ (E : Pairs) (t : Plan) (cert : t.check 3 E = true)
    (k : ℕ) (hk : k ≤ 15) (bound : E.all (fun p => p.1.val < k && p.2.val < k) = true)
    (idx : ℕ) (rs : List ℕ) (hmok : bM E idx (cg k) rs = true)
    (ih : ∀ c < idx,Closed 3 (decE 15 (eL.getD c 0))) : Closed 3 E:=by
  intro f simple n em P M hm full
  let g (i : Fin k):=f (i.castLE hk)
  by_cases inj : Function.Injective g
  · obtain ⟨σ,hσ⟩:=Equiv.Perm.exists_extending_pair (Fin.castLE hk) g (Fin.castLE_injective hk) inj
    have rep : rename (graph E) f = rename (graph E) σ:=by
      apply Multiset.map_congr rfl
      intro e he
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (show e ∈ E.map ed from he)
      have b:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp bound p hp)
      change s(f p.1,f p.2) = s(σ p.1,σ p.2)
      exact congrArg₂ (fun a b : W => s(a,b))
        (hσ ⟨p.1.val,of_decide_eq_true b.1⟩).symm (hσ ⟨p.2.val,of_decide_eq_true b.2⟩).symm
    rw [rep] at full
    exact t.sound 3 E cert (σ.toEmbedding.trans em) P M hm
      (by
        rw [rename,Multiset.map_map] at full
        convert full using 3
        rename_i e _
        induction e using Sym2.ind with
        | h x y => rfl)
  · have pair : ∃ i j : Fin k,i < j /\ g i = g j:=by
      simp only [Function.Injective] at inj
      push Not at inj
      obtain ⟨i,j,eq,ne⟩:=inj
      rcases lt_or_gt_of_ne ne with h | h
      · exact ⟨i,j,h,eq⟩
      · exact ⟨j,i,h,eq.symm⟩
    obtain ⟨i,j,hij,h⟩:=pair
    let F:=rename (graph E) (merge (i.castLE hk) (j.castLE hk))
    have same : rename F f = rename (graph E) f:=by
      dsimp only [F]; rw [bk]
      congr 1; funext x
      by_cases e : x = j.castLE hk
      · subst x; simpa [merge,g] using h
      · simp [merge,e]
    have hs : Simple F:=by
      have s:=same.symm ▸ simple
      exact ⟨s.1.of_map _,fun e he d => s.2 _ (Multiset.mem_map_of_mem _ he) d.map⟩
    have hcast (a : Fin k) : Fin.ofNat 15 a.val = a.castLE hk:=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hk))
    let Q:=E.map (relabel (merge (Fin.ofNat 15 i.val) (Fin.ofNat 15 j.val)))
    have ge : graph Q = F:=by simp only [Q,hcast,F]; exact bK ..
    have hsQ : Simple (graph Q):=ge.symm ▸ hs
    obtain ⟨m,hpm⟩:=cP Q (List.Nodup.of_map ed hsQ.1)
      (fun p hp => hsQ.2 (ed p) (List.mem_map_of_mem hp))
    obtain ⟨ci,wx,hci,hperm⟩:=cV E idx (cg k) rs hmok
      (dp j.isLt hij) hpm
    have e : F = rename (graph (decE 15 (eL.getD ci 0))) (decodeX wx):=by
      rw [← ge,rename,← bK]
      exact Quot.sound (hperm.map _)
    rw [e,bk] at same
    rw [← same] at simple full
    exact ih ci hci _ simple em P M hm full
theorem dK (n : ℕ) (hn : n < 269) : Closed 3 (decE 15 (eL.getD n 0)):=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hok:=allOk n hn
    simp only [bG,Bool.and_eq_true,decide_eq_true_eq] at hok
    exact dJ _ _ hok.1.1 _ hok.1.2 (dE _) n _ hok.2 (fun c hc => ih c hc (Nat.lt_trans hc hn))
theorem rootEq :
    decE 15 (eL.getD 268 0) = [(0,1),(0,2),(0,3),(0,12),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11),(11,12)]:=by
  decide +kernel
end BHP.FiveGame.Packed
open BHP.FiveGame.Packed
open SimpleGraph AlspachConjecture
open scoped Classical
theorem AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_case3Proof : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3:=
  have h : BHP.FiveGame.Closed 3 [(0,1),(0,2),(0,3),(0,12),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11),(11,12)]:=
    rootEq ▸ dK 268 (by decide)
  h
end OMACombCase3
namespace OMACombCase4
section
namespace OMA.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*}
def route (a : V) : List V->V->Ms (Sym2 V)
  | [],b => {s(a,b)}
  | x :: xs,b => s(a,x) ::ₘ route x xs b
theorem aJ (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c:=by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route,ih]
theorem bl (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a:=by
  induction xs generalizing a b with
  | nil => simp [route,Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons,aJ,ih,route,route,add_comm,singleton_add]
    congr 1
    exact Sym2.eq_swap
theorem bS (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])):=by
  cases xs <;> rfl
theorem aM (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Ms (Sym2 V)) =
      route a xs b:=by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [bS]; exact congrArg (s(a,x) ::ₘ ·) (ih x)
theorem ar (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V),C.length = xs.length + 1 /\
      (C.edges : Ms (Sym2 V)) = route u xs u:=by
  have ht : (xs ++ [u]).Nodup:=by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2,fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj:=by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)),ht.isChain⟩
  let p:=Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u:=p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]):=by rw [show q.support = p.support from Walk.support_copy ..,Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1:=by
    have h:=q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle:=by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_,by omega⟩
    rw [Walk.isPath_def,q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup,List.tail_cons]
    exact ht
  refine ⟨⟨u,q,cyc⟩,hlen,?_⟩
  change (q.edges : Ms (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support,hsup,List.tail_cons,aM]
theorem aG [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V,(u :: xs).Nodup /\ 2 ≤ xs.length /\
      C.length = xs.length + 1 /\ (C.edges : Ms (Sym2 V)) = route u xs u /\
      ∀ x,x ∈ u :: xs ↔ x ∈ C.walk.support:=by
  let p:=C.walk.rotate u hu
  have h:=C.isCycle.rotate hu
  change p.IsCycle at h
  let xs:=p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]):=by
    rw [← p.cons_tail_support,← p.support_tail_of_not_nil h.not_nil,← p.tail.dropLast_support_concat]
  have hn:=h.nodup_dropLast_support
  rw [eqs,← List.cons_append,List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1:=by
    have e:=p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p,Nat.add_assoc] using e.symm
  have h3:=C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs,hn,by omega,hl,?_,?_⟩
  · change (C.walk.edges : Ms (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Ms (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support,eqs,List.tail_cons,aM]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs,or_comm]
theorem bt (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V),C.length = (A ++ v :: B).length + 1 /\
      (C.edges : Ms (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u):=by
  let orient (flag : Bool) (xs : List V):=if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs:=by
    cases flag <;> simp [orient]
  have hp:=(perm i A).append ((perm j B).cons v)
  obtain ⟨C,hlen,he⟩:=ar u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C,hlen.trans (congrArg (· + 1) hp.length_eq),?_⟩
  rw [he,aJ]
  cases i <;> cases j <;> simp [orient,bl]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
def pins {V : Type*} (pairs : List (V × V)) : List V:=
  pairs.flatMap fun p => [p.1,p.2]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V : Type*} [DecidableEq V]
def Outside (u v x : V) : Prop:=x ≠ u /\ x ≠ v
instance (u v x : V) : Decidable (Outside u v x):=inferInstanceAs (Decidable (_ /\ _))
def ad (u v x : V) (E : Ms (Sym2 V)) : ℕ:=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0
theorem ag (u v x : V) (E F : Ms (Sym2 V)) :
    ad u v x (E + F) = ad u v x E + ad u v x F:=by
  by_cases h : Outside u v x <;> simp [ad,h]
  omega
theorem aS {u v a x : V} (hne : u ≠ v)
    (ha : a = u \/ a = v) (hx : Outside u v x) (t : V) :
    ad u v t {s(a,x)} = if x = t then 1 else 0:=by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [ad,Outside,count_singleton,hne,Ne.symm hne] <;> grind
theorem aW {u v a b : V}
    (h : (Outside u v a /\ Outside u v b) \/
      ((a = u \/ a = v) /\ (b = u \/ b = v))) (t : V) :
    ad u v t {s(a,b)} = 0:=by
  simp [ad,Outside,count_singleton]
  unfold Outside at h
  grind
def inner (x : V) : List V->Ms (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys
omit [DecidableEq V] in
theorem bf (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys:=by
  induction ys generalizing a x with
  | nil => simp [route,inner,Sym2.eq_swap]
  | cons y ys ih =>
    rw [route,ih x y]
    simp [inner,add_comm]
structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V->Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a /\ Outside u v b) \/
    ((a = u \/ a = v) /\ (b = u \/ b = v)))->f s(a,b) = s(a,b)
  flip (a x : V) : (a = u \/ a = v)->Outside u v x->
    x ∈ S->f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u \/ a = v)->Outside u v x->
    x ∉ S->f s(a,x) = s(a,x)
theorem bs {u v x : V} {S : Set V} {f : Sym2 V->Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys,Outside u v t) :
    (inner x ys).map f = inner x ys:=by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner,map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp),h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
theorem bu {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys,Outside u v k) : ad u v t (inner x ys) = 0:=by
  induction ys generalizing x with
  | nil => simp [inner,ad]
  | cons y ys ih =>
    rw [inner,← singleton_add,ag,
      aW (Or.inl ⟨h _ (by simp),h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)),zero_add]
def aH (S : Set V) (ps : List (V × V)) : Prop:=
  ∀ p ∈ ps,p.1 ∈ S ↔ p.2 ∈ S
theorem bq {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u \/ a = v)
    (hb : b = u \/ b = v) (xs : List V) (outside : ∀ t ∈ xs,Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t,(pins ps).count t = ad u v t (route a xs b)) /\
      ∀ (S : Set V) (f : Sym2 V->Sym2 V),EdgeRule u v S f->aH S ps->
        ∃ i : Bool,(route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b:=by
  cases xs with
  | nil =>
    refine ⟨[],fun t => ?_,fun S f rule _ => ⟨false,?_⟩⟩
    · simp [route,pins,aW (Or.inr ⟨ha,hb⟩)]
    · simp [route,rule.fixed a b (Or.inr ⟨ha,hb⟩)]
  | cons x ys =>
    let y:=(x :: ys).getLast (by simp)
    have hx:=outside x (by simp)
    have hy:=outside y (List.getLast_mem _)
    refine ⟨[(x,y)],?_,?_⟩
    · intro t
      rw [bf,ag,ag,aS hne ha hx,
        aS hne hb hy,bu t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins,y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S:=hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true,?_⟩
        simp only [if_true,bf,Multiset.map_add,map_singleton]
        rw [rule.flip a x ha hx sel,rule.flip b y hb hy (hxy.mp sel),
          bs rule ys outside]
      · refine ⟨false,?_⟩
        simp only [Bool.false_eq_true,if_false,bf,Multiset.map_add,map_singleton]
        rw [rule.keep a x ha hx sel,rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          bs rule ys outside]
def bB (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop:=
  (∀ t,(pins ps).count t = ad u v t (C.edges : Ms (Sym2 V))) /\
  ∀ (S : Set V) (f : Sym2 V->Sym2 V),EdgeRule u v S f->aH S ps->
    ∃ C' : Cycle (completeGraph V),C'.length = C.length /\
      (C'.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map f
theorem aw {u v a b : V} (hne : u ≠ v)
    (order : (a = u /\ b = v) \/ (a = v /\ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps,bB u v C ps:=by
  have pa : a = u \/ a = v:=by tauto
  have pb : b = u \/ b = v:=by tauto
  have swapA : Equiv.swap u v a = b:=by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a:=by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs,nd,sz,len,ed,_⟩:=aG C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A,B,rfl⟩:=List.mem_iff_append.mp present
    have extA : ∀ t ∈ A,Outside u v t:=by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B,Outside u v t:=by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps,hp,sp⟩:=bq hne a b pa pb A extA
    obtain ⟨qs,hq,sq⟩:=bq hne b a pb pa B extB
    rw [aJ] at ed
    refine ⟨ps ++ qs,?_,?_⟩
    · intro t
      rw [ed,ag,← hp,← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i,hi⟩:=sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j,hj⟩:=sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C',hl,he⟩:=bt a b A B nd sz i j
      refine ⟨C',hl.trans len.symm,?_⟩
      rw [ed,Multiset.map_add,hi,hj,swapA,swapB,he]
  · have ext : ∀ t ∈ xs,Outside u v t:=by
      have:=(List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps,hp,sp⟩:=bq hne a a pa pa xs ext
    refine ⟨ps,fun t => ed ▸ hp t,?_⟩
    intro S f rule comp
    obtain ⟨i,hi⟩:=sp S f rule comp
    rw [ed,hi,swapA]
    cases i with
    | false => exact ⟨C,rfl,ed⟩
    | true =>
      obtain ⟨C',hl,he⟩:=ar b xs
        (List.nodup_cons.mpr ⟨present,(List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C',hl.trans len.symm,he⟩
theorem bV {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps,bB u v C ps:=by
  by_cases hu : u ∈ C.walk.support
  · exact aw hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact aw hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a /\ Outside u v b:=by
    have:=C.walk.fst_mem_support_of_mem_edges h
    have:=C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[],?_,?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges:=fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges:=fun h => (outside _ _ h).1.2 rfl
    simp [pins,ad,h₁,h₂]
  · intro S f rule _
    refine ⟨C,rfl,?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Ms (Sym2 V))]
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
theorem aY (con : G.Connected) (bound : ∀ v,G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y,y ≠ x /\ G.degree y = 1:=by
  classical
  let ends:=Finset.univ.filter (fun v => G.degree v = 1)
  have hL:=con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← G.edgeFinset_card] at hL
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have:=bound v <;> omega)
  rw [Finset.sum_add_distrib,G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2:=by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y,hy,k,hodd⟩:=G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1:=by have:=bound y; omega
  have hxmem : x ∈ ends:=by simp [ends,hx]
  have he:=Finset.card_erase_of_mem hxmem
  have small:=Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y,⟨hy,hy1⟩,?_⟩
  rintro z ⟨hz,hz1⟩
  exact small z (by simp [ends,hz,hz1]) y (by simp [ends,hy,hy1])
theorem ay (bound : ∀ v,G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y,y ≠ x /\ G.Reachable x y /\ G.degree y = 1:=by
  classical
  let C:=G.connectedComponentMk x
  let : Fintype C:=Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val:=by
    have hs : G.neighborSet v.val ⊆ C.supp:=by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v:=v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C:=⟨x,rfl⟩
  obtain ⟨y,⟨hne,hy⟩,unique⟩:=aY C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val,⟨fun e => hne (Subtype.ext e),C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩,?_⟩
  rintro z ⟨hz,hr,hz1⟩
  let z' : C:=⟨z,ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e),(deg z').trans hz1⟩)
theorem endpoint_pairing (bound : ∀ v,G.degree v ≤ 2) :
    ∃ partner : {v // G.degree v = 1}->{v // G.degree v = 1},
      Function.Involutive partner /\ ∀ x,partner x ≠ x /\
        ∃ p : G.Walk x.val (partner x).val,p.IsPath:=by
  classical
  let mate (x : {v // G.degree v = 1}):=(ay G bound x.val x.property).exists.choose
  have spec (x : {v // G.degree v = 1}) :
      mate x ≠ x.val /\ G.Reachable x.val (mate x) /\ G.degree (mate x) = 1:=
    (ay G bound x.val x.property).exists.choose_spec
  let partner (x : {v // G.degree v = 1}) : {v // G.degree v = 1}:=⟨mate x,(spec x).2.2⟩
  refine ⟨partner,?_,?_⟩
  · intro x
    apply Subtype.ext
    exact (ay G bound (partner x).val (partner x).property).unique
      (spec (partner x)) ⟨(spec x).1.symm,(spec x).2.1.symm,x.property⟩
  · intro x
    exact ⟨fun e => (spec x).1 (congrArg Subtype.val e),(spec x).2.1.exists_isPath⟩
theorem toggle_component [DecidableEq V] (bound : ∀ v,G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃ y : V,y ≠ x /\ ∃ selected : Fs V,∀ v,
      Odd ((G.neighborFinset v).filter (· ∈ selected)).card ↔ v = x \/ v = y:=by
  classical
  obtain ⟨y,⟨hy,hxy,hy1⟩,unique⟩:=ay G bound x hx
  let selected:=Finset.univ.filter (G.Reachable x)
  refine ⟨y,hy,selected,?_⟩
  intro v
  by_cases hr : G.Reachable x v
  · have hf : (G.neighborFinset v).filter (· ∈ selected) = G.neighborFinset v:=by
      apply Finset.filter_true_of_mem
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.trans ((G.mem_neighborFinset v w).mp hw).reachable⟩
    rw [hf,G.card_neighborFinset_eq_degree]
    constructor
    · rintro ⟨k,hk⟩
      by_cases hv : v = x
      · exact Or.inl hv
      · have:=bound v
        exact Or.inr (unique v ⟨hv,hr,by omega⟩)
    · rintro (rfl | rfl) <;> simp [*]
  · have hf : (G.neighborFinset v).filter (· ∈ selected) = ∅:=by
      apply Finset.filter_false_of_mem
      intro w hw hw'
      have hreach:=(Finset.mem_filter.mp hw').2
      exact hr (hreach.trans ((G.mem_neighborFinset v w).mp hw).symm.reachable)
    have hvx : v ≠ x:=by rintro rfl; exact hr Reachable.rfl
    have hvy : v ≠ y:=by rintro rfl; exact hr hxy
    simp [hf,hvx,hvy]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open SimpleGraph
def av {V D : Type*} (label : D->V) (mate : D->D)
    (inv : Function.Involutive mate) (free : ∀ d,mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b:=match a,b with
    | .inl _,.inl _ => False
    | .inl x,.inr d | .inr d,.inl x => label d = x
    | .inr c,.inr d => mate c = d
  symm:=by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless:=by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d
theorem bN {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D->V) (mate : D->D) (inv : Function.Involutive mate)
    (free : ∀ d,mate d ≠ d)
    (count : V->ℕ) (hc : ∀ v,count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v,count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V,z ≠ w /\ count z = 1 /\ ∃ S : Set V,
      (∀ d,label d ∈ S ↔ label (mate d) ∈ S) /\
      ∀ x,count x = 1->(x ∈ S ↔ x = w \/ x = z):=by
  classical
  let G:=av label mate inv free
  have left (v : V) : G.degree (.inl v) = count v:=by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr):=by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G,av]
    rw [← G.card_neighborFinset_eq_degree,h,Finset.card_map,← hc]
  have right (d : D) : G.degree (.inr d) = 2:=by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d),Sum.inr (mate d)}:=by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G,av,eq_comm]
    rw [← G.card_neighborFinset_eq_degree,h]
    simp
  have hb : ∀ v,G.degree v ≤ 2:=by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y,⟨hne,hr,hy⟩,unique⟩:=ay G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z,fun h => hne (congrArg Sum.inl h),(left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)},?_,?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d):=rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)):=rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))):=rfl
      have h:=(h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h),(·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q),h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr
def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V:=
  if d.2 then pairs[d.1].1 else pairs[d.1].2
theorem cr {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v:=by
  rw [Finset.card_filter,Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n:=ps.length) (fun x => ∑ y : Bool,if pinAt (p :: ps) (x,y) = v then 1 else 0)]
    simp only [pinAt,Fin.getElem_fin,List.getElem_cons_succ,Fin.val_succ,
      Fin.val_zero,List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins,h₁,h₂] <;> omega
theorem az {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x,(pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z,z ≠ w /\ (pins pairs).count z = 1 /\ ∃ S : Set V,
      (∀ p ∈ pairs,p.1 ∈ S ↔ p.2 ∈ S) /\
      ∀ x,(pins pairs).count x = 1->(x ∈ S ↔ x = w \/ x = z):=by
  let mate (d : Fin pairs.length × Bool):=(d.1,!d.2)
  obtain ⟨z,hne,hz,S,hp,hs⟩:=bN (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (cr pairs x).symm)
    bound w hw
  refine ⟨z,hne,hz,S,?_,hs⟩
  intro p h
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem h
  exact hp (⟨i,hi⟩,true)
open Multiset
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*):=Ms (Cycle (completeGraph V))
def covered (P : Family V) : Ms (Sym2 V):=
  P.bind fun C => (C.edges : Ms (Sym2 V))
theorem aZ {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V),(∀ x,(pins ps).count x = ad u v x (covered P)) /\
      ∀ (S : Set V) (f : Sym2 V->Sym2 V),EdgeRule u v S f->aH S ps->
        ∃ P' : Family V,P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
          covered P' = (covered P).map f /\
          P.Rel (fun C D => D.length = C.length /\
            (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map f) P':=by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[],by simp [pins,ad,covered],fun _ _ _ _ => ⟨0,by simp,by simp [covered],.zero⟩⟩
  | cons C P ih =>
    obtain ⟨ps,hc,sc⟩:=bV hne C
    obtain ⟨qs,hp,sp⟩:=ih
    refine ⟨ps ++ qs,?_,?_⟩
    · intro x
      simp only [covered,cons_bind,ag,← hc,show ad u v x
        (P.bind fun c => (c.edges : Ms (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C',hC',eC'⟩:=sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P',hP',eP',related⟩:=sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P',by simp [hC',hP'],by
        simp only [covered,cons_bind,Multiset.map_add] at *
        rw [eC',eP'],.cons ⟨hC',eC'⟩ related⟩
noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V:=by
  classical
  exact if ∃ x ∈ e,Outside u v x /\ x ∈ S then e.map (Equiv.swap u v) else e
theorem ah (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S):=by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [edgeSwap,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap,Outside]
  · intro a x ha hx hs
    rw [edgeSwap,if_pos ⟨x,Sym2.mem_mk_right ..,hx,hs⟩,Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap,if_neg]
    rintro ⟨t,ht,ht',st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st
theorem ak (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S):=by
  classical
  let g:=Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x:=by
    by_cases e : x = u
    · simp [g,e,Outside]
    by_cases e' : x = v
    · simp [g,e',Outside]
    simp [g,Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V):=∃ x ∈ e,Outside u v x /\ x ∈ S
  have he : sel (e.map g) ↔ sel e:=by
    constructor
    · rintro ⟨x,hx,ho,hs⟩
      obtain ⟨y,hy,rfl⟩:=Sym2.mem_map.mp hx
      have h:=(outside y).mp ho
      exact ⟨y,hy,h,by simpa [g,Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x,hx,ho,hs⟩
      exact ⟨x,Sym2.mem_map.mpr ⟨x,hx,Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩,ho,hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g:=if_pos h
    rw [step,edgeSwap,if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e:=if_neg h
    rw [step,step]
theorem aN {u v : V} (S : Set V) (E : Ms (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e):=by
  let f:=edgeSwap u v S
  have inv:=ak u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))
theorem aC {u v : V} (E : Ms (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x,ad u v x E = 1->(x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T):=by
  classical
  let rS:=ah u v S
  let rT:=ah u v T
  have cross (a x : V) (ha : a = u \/ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)):=by
    by_cases e : ad u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h,rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h,rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁:=nodup_iff_count_le_one.mp hE s(u,x)
      have h₂:=nodup_iff_count_le_one.mp hE s(v,x)
      simp [ad,hx] at e
      have eq : E.count s(u,x) = E.count s(v,x):=by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx,rT.flip _ _ ha hx,rS.keep _ _ ha hx,
          rT.keep _ _ ha hx,hs,ht,not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [aN,aN]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩),rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a:=a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u \/ a = v) /\ (b = u \/ b = v):=by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both),rT.fixed _ _ (Or.inr both)]
theorem ap [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : ad u v w (covered P) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P) = 1 /\
      ∃ P' : Family V,(covered P').Nodup /\ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
        covered P' = (covered P).map (edgeSwap u v {w,z}) /\
        ∃ S : Set V,P.Rel (fun C D => D.length = C.length /\
          (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map (edgeSwap u v S)) P':=by
  obtain ⟨ps,hc,hp⟩:=aZ hne P
  have bound (x : V) : (pins ps).count x ≤ 2:=by
    rw [hc,ad]
    have h₁:=nodup_iff_count_le_one.mp pack s(u,x)
    have h₂:=nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z,hzw,hz,S,comp,ends⟩:=az ps bound w ((hc w).trans hw)
  obtain ⟨P',hl,he,related⟩:=hp S _ (ah u v S) comp
  refine ⟨z,hzw,(hc z).symm.trans hz,P',?_,hl,he.trans ?_,S,related⟩
  · rw [he,nodup_map_iff_of_injective (ak u v S).injective]
    exact pack
  · apply aC _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)
theorem ce [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : ad u v w (covered P) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P) = 1 /\
      ∃ P' : Family V,(covered P').Nodup /\ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
        covered P' = (covered P).map (edgeSwap u v {w,z}):=by
  obtain ⟨z,hz,hi,Q,nd,lQ,eQ,_⟩:=ap hne P pack w hw
  exact ⟨z,hz,hi,Q,nd,lQ,eQ⟩
theorem ct [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (O F : Fs V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O,ad u v x (covered P) = 1) :
    ∃ w ∈ O,∃ z ∉ F,z ≠ w /\ ad u v z (covered P) = 1 /\
      ∃ P' : Family V,P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
        covered P' = (covered P).map (edgeSwap u v {w,z}):=by
  classical
  obtain ⟨ps,hc,hp⟩:=aZ hne P
  have bound (x : V) : (pins ps).count x ≤ 2:=by
    rw [hc,ad]
    have h₁:=nodup_iff_count_le_one.mp pack s(u,x)
    have h₂:=nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  choose mate ne hm sel comp ends using
    (fun x : O => az ps bound x ((hc x).trans (odd x x.property)))
  have flip (x : O) (z : V) (S : Set V) (c : aH S ps)
      (h : ∀ t,(pins ps).count t = 1->(t ∈ S ↔ t = x.val \/ t = z)) :
      ∃ P' : Family V,P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
        covered P' = (covered P).map (edgeSwap u v {x.val,z}):=by
    obtain ⟨P',lP,eP,_⟩:=hp S _ (ah ..) c
    refine ⟨P',lP,eP.trans (aC _ pack _ _ ?_)⟩
    intro t ht
    simpa using h t ((hc t).trans ht)
  by_cases h : ∃ x,mate x ∉ F
  · obtain ⟨x,hx⟩:=h
    exact ⟨x,x.property,mate x,hx,ne x,(hc _).symm.trans (hm x),flip x _ _ (comp x) (ends x)⟩
  push Not at h
  have collision : ¬ Function.Injective (fun x : O => (⟨mate x,h x⟩ : F)):=by
    intro inj
    have:=Fintype.card_le_of_injective _ inj
    simp at this
    omega
  simp only [Function.Injective,Subtype.ext_iff] at collision
  push Not at collision
  obtain ⟨x,y,same,distinct⟩:=collision
  have outside:=Finset.disjoint_left.mp sep y.property
  refine ⟨x,x.property,y,outside,Ne.symm distinct,odd y y.property,?_⟩
  let S:={t : V | ¬ (t ∈ sel x ↔ t ∈ sel y)}
  apply flip x y S
  · intro p hmem
    change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _))
    rw [comp x p hmem,comp y p hmem]
  · intro t ht
    change (¬ (_ ↔ _)) ↔ _
    rw [ends x _ ht,ends y _ ht]
    have mx:=ne x
    have my:=ne y
    grind
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev ae (V : Type*) [Fintype V] [DecidableEq V] : Ms (Sym2 V):=
  (completeGraph V).edgeFinset.val
theorem aq (a b : V) :
    (ae V).count s(a,b) = if a = b then 0 else 1:=by
  by_cases h : a = b
  · simp [ae,h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)
theorem bL (u v : V) (S : Set V) : (ae V).map (edgeSwap u v S) = ae V:=by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [aN]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk,aq]
    · rfl
theorem cR {u v : V} (hne : u ≠ v) (P : Family V) (E : Ms (Sym2 V))
    (full : covered P + E = ae V) (w : V) (hw : ad u v w E = 1) :
    ∃ z,z ≠ w /\ ad u v z E = 1 /\ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\ covered P' + E.map (edgeSwap u v {w,z}) = ae V:=by
  have pack : (covered P).Nodup:=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h:=nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (ae V).count e ≤ 1 at h
      rw [← full,count_add] at h
      omega
  have diff (x : V) : ad u v x E = 1 ↔ ad u v x (covered P) = 1:=by
    by_cases hx : Outside u v x
    · have h:=congrArg (ad u v x) full
      rw [ag] at h
      have ht : ad u v x (ae V) = 2:=by
        simp [ad,hx,aq,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [ad,hx]
  obtain ⟨z,hz,h1,P',_,hl,hp⟩:=ce hne P pack w ((diff w).mp hw)
  exact ⟨z,hz,(diff z).mpr h1,P',hl,by rw [hp,← Multiset.map_add,full,bL]⟩
theorem switch_leave_avoiding {u v : V} (hne : u ≠ v) (P : Family V) (E : Ms (Sym2 V))
    (full : covered P + E = ae V) (O F : Fs V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O,ad u v x E = 1) :
    ∃ w ∈ O,∃ z ∉ F,z ≠ w /\ ad u v z E = 1 /\ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
      covered P' + E.map (edgeSwap u v {w,z}) = ae V:=by
  have pack : (covered P).Nodup:=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h:=nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (ae V).count e ≤ 1 at h
      rw [← full,count_add] at h
      omega
  have diff (x : V) : ad u v x E = 1 ↔ ad u v x (covered P) = 1:=by
    by_cases hx : Outside u v x
    · have h:=congrArg (ad u v x) full
      rw [ag] at h
      have ht : ad u v x (ae V) = 2:=by
        simp [ad,hx,aq,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [ad,hx]
  obtain ⟨w,hw,z,hz,ne,hi,Q,lQ,hQ⟩:=ct hne P pack O F cut sep
    (fun x hx => (diff x).mp (odd x hx))
  exact ⟨w,hw,z,hz,ne,(diff z).mpr hi,Q,lQ,by rw [hQ,← Multiset.map_add,full,bL]⟩
end OMA.AlspachSwitch
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
def ba {V : Type*} (U : Set V) (C D : Cycle (completeGraph V)) : Prop:=
  C.length = D.length /\
  (∀ x ∈ U,x ∈ C.walk.support ↔ x ∈ D.walk.support) /\
  (∀ x ∈ U,∀ y ∈ U,s(x,y) ∈ C.edges ↔ s(x,y) ∈ D.edges)
theorem aI {V : Type*} [DecidableEq V] {u v x : V}
    (hx : Outside u v x) (S : Set V) (e : Sym2 V) : x ∈ edgeSwap u v S e ↔ x ∈ e:=by
  classical
  rw [edgeSwap]
  split
  · rw [Sym2.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have fix:=Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      exact (Equiv.swap u v).injective (h.trans fix.symm) ▸ hy
    · exact fun h => ⟨x,h,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
  · rfl
theorem aT {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map (edgeSwap u v S)) :
    ba {t | Outside u v t} C D:=by
  refine ⟨hl.symm,?_,?_⟩
  · intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil D.isCycle.not_nil]
    change (∃ e ∈ (C.edges : Ms (Sym2 V)),x ∈ e) ↔ ∃ e ∈ (D.edges : Ms (Sym2 V)),x ∈ e
    rw [he]
    constructor
    · rintro ⟨e,em,xe⟩
      exact ⟨_,mem_map_of_mem _ em,(aI hx S e).mpr xe⟩
    · rintro ⟨e,em,xe⟩
      obtain ⟨i,hi,rfl⟩:=mem_map.mp em
      exact ⟨i,hi,(aI hx S i).mp xe⟩
  · intro x hx y hy
    change s(x,y) ∈ (C.edges : Ms (Sym2 V)) ↔ s(x,y) ∈ (D.edges : Ms (Sym2 V))
    rw [he]
    have fix:=(ah u v S).fixed x y (.inl ⟨hx,hy⟩)
    constructor
    · intro h
      exact fix ▸ mem_map_of_mem _ h
    · intro h
      obtain ⟨e,he',eq⟩:=mem_map.mp h
      exact (ak u v S).injective (eq.trans fix.symm) ▸ he'
def am {V : Type*} [DecidableEq V] (u v : V) (C D : SimpleGraph.Cycle (completeGraph V)):=
  ba {t | Outside u v t} C D /\
  ∀ e ∈ D.edges,e ∈ C.edges \/ e.map (Equiv.swap u v) ∈ C.edges
theorem an {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : SimpleGraph.Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Ms (Sym2 V)) = (C.edges : Ms (Sym2 V)).map (edgeSwap u v S)) :
    am u v C D:=by
  classical
  refine ⟨aT S C D hl he,?_⟩
  intro e hm
  change e ∈ (D.edges : Ms (Sym2 V)) at hm
  rw [he] at hm
  obtain ⟨a,ha,rfl⟩:=mem_map.mp hm
  rw [edgeSwap]
  split
  · right
    induction a using Sym2.ind with
    | h x y => simpa using ha
  · exact Or.inl ha
theorem aD {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (P : Family V) (pack : (covered P).Nodup) (w : V)
    (hw : ad u v w (covered P) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P) = 1 /\ ∃ Q : Family V,
      (covered Q).Nodup /\ covered Q = (covered P).map (edgeSwap u v {w,z}) /\
      P.Rel (am u v) Q:=by
  obtain ⟨z,ne,hi,Q,nd,_,eQ,S,rel⟩:=ap hne P pack w hw
  refine ⟨z,ne,hi,Q,nd,eQ,?_⟩
  exact rel.mono (fun _ _ _ _ step => an S _ _ step.1 step.2)
end BHP
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
theorem bA (u v : V) (M : Ms (Sym2 V)) (mate : V->V)
    (inv : Function.Involutive mate) (free : ∀ a,mate a ≠ a)
    (edge : ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V),(∀ t,(pins ps).count t = ad u v t M) /\
      ∀ S,aH S ps->
        M.map (edgeSwap u v S) = M \/ M.map (edgeSwap u v S) = M.map (Sym2.map (Equiv.swap u v)):=by
  classical
  let ps : List (V × V):=if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u:=⟨fun h => h ▸ inv u,fun h => h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,pins,ad,edge,symm.mp h,Outside]
      grind
    · have h':=mt symm.mpr h
      by_cases ht : Outside u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,pins,ad,ht,edge,hu,hv,ht.2]
      · unfold Outside at ht
        have hu:=free u
        have hv:=free v
        rcases (show t = u \/ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,pins,ad,Outside,h',hu,hv]
  · intro S comp
    have agree : mate u ≠ v->(mate u ∈ S ↔ mate v ∈ S):=by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on:=mate u ∈ S /\ mate u ≠ v
    let perm : V ≃ V:=if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u \/ a = v) (hx : Outside u v x) (hm : s(a,x) ∈ M) :
        edgeSwap u v S s(a,x) = s(perm a,perm x):=by
      have hc:=count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x:=by split at hc <;> simp_all
      have h : mate u ≠ v:=by rcases ha with rfl|rfl <;> grind [Outside]
      have iffS : x ∈ S ↔ on:=by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,agree h]
      have px : perm x = x:=by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(ah u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(ah u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have mapped : M.map (edgeSwap u v S) = M.map (Sym2.map perm):=by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
        · rw [(ah ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a:=a)] at hm ⊢
          rw [Sym2.eq_swap (a:=perm a)]
          exact cross b a (by unfold Outside at hb; tauto) ha hm
        · exact cross a b (by unfold Outside at ha; tauto) hb hm
        · have aa : a = u \/ a = v:=by unfold Outside at ha; tauto
          have bb : b = u \/ b = v:=by unfold Outside at hb; tauto
          rw [(ah ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b:=by
            rintro rfl
            have:=count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using mapped)
    · exact Or.inl (by simpa [perm,h] using mapped)
theorem as [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M : Ms (Sym2 V)) (mate : V->V) (inv : Function.Involutive mate)
    (free : ∀ a,mate a ≠ a) (edge : ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (covered P + M).Nodup) (w : V) (hw : ad u v w (covered P + M) = 1) :
    ∃ z,z ≠ w /\ ad u v z (covered P + M) = 1 /\ ∃ Q N,
      P.Rel (am u v) Q /\
      (N = M \/ N = M.map (Sym2.map (Equiv.swap u v))) /\
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}):=by
  obtain ⟨cs,hc,changeC⟩:=aZ hne P
  obtain ⟨ms,hm,changeM⟩:=bA u v M mate inv free edge
  have counts (t) : (pins (cs ++ ms)).count t = ad u v t (covered P + M):=by
    rw [ag,← hc,← hm]
    simp [pins]
  have bound (t) : (pins (cs ++ ms)).count t ≤ 2:=by
    rw [counts,ad]
    have h₁:=nodup_iff_count_le_one.mp nd s(u,t)
    have h₂:=nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩:=az _ bound w ((counts w).trans hw)
  obtain ⟨Q,_,eq,rel⟩:=changeC S _ (ah ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (edgeSwap u v S),
    rel.mono (fun _ _ _ _ h => an S _ _ h.1 h.2),
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq,← Multiset.map_add]
  apply aC _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)
end BHP
end
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]
def af (M : Ms (Sym2 V)) : Prop:=
  M = 0 \/ ∃ mate : V->V,Function.Involutive mate /\ (∀ a,mate a ≠ a) /\
    ∀ a b,M.count s(a,b) = if mate a = b then 1 else 0
theorem aX {M : Ms (Sym2 V)} (h : af M) (g : V ≃ V) :
    af (M.map (Sym2.map g)):=by
  rcases h with rfl|⟨m,hi,hf,he⟩
  · exact Or.inl (by simp)
  refine Or.inr ⟨fun x => g (m (g.symm x)),fun x => by simp [hi _],
    fun x h => hf (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩:=g.surjective a
  obtain ⟨b,rfl⟩:=g.surjective b
  rw [← Sym2.map_mk g a b,count_map_eq_count' _ M (Sym2.map.injective g.injective),he]
  simp
theorem be [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M E : Ms (Sym2 V)) (matchOK : af M)
    (full : (covered P + M) + E = ae V) (w : V) (hw : ad u v w E = 1) :
    ∃ z,z ≠ w /\ ad u v z E = 1 /\ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
      P.Rel (am u v) Q /\
      (N = M \/ N = M.map (Sym2.map (Equiv.swap u v))) /\
      (covered Q + N) + E.map (edgeSwap u v {w,z}) = ae V:=by
  have nd : (covered P + M).Nodup:=
    nodup_of_le (show covered P + M ≤ ae V by rw [← full]; exact Multiset.le_add_right ..)
      (completeGraph V).edgeFinset.nodup
  have diff (x) : ad u v x E = 1 ↔ ad u v x (covered P + M) = 1:=by
    by_cases hx : Outside u v x
    · have h:=congrArg (ad u v x) full
      rw [ag] at h
      have ht : ad u v x (ae V) = 2:=by
        simp [ad,hx,aq,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [ad,hx]
  have chooseSwitch : ∃ z,z ≠ w /\ ad u v z (covered P + M) = 1 /\ ∃ Q N,
      P.Rel (am u v) Q /\
      (N = M \/ N = M.map (Sym2.map (Equiv.swap u v))) /\
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}):=by
    rcases matchOK with rfl|⟨m,inv,free,edge⟩
    · simp only [add_zero,Multiset.map_zero,or_self] at nd diff ⊢
      obtain ⟨z,zw,hz,Q,_,eq,rel⟩:=aD hne P nd w ((diff w).mp hw)
      exact ⟨z,zw,hz,Q,0,rel,rfl,by simpa using eq⟩
    · exact as hne P M m inv free edge nd w ((diff w).mp hw)
  obtain ⟨z,hz,hi,Q,N,rel,hm,eq⟩:=chooseSwitch
  have lengths {A B : Family V} (h : A.Rel (am u v) B) :
      B.map SimpleGraph.Cycle.length = A.map SimpleGraph.Cycle.length:=by
    induction h with
    | zero => rfl
    | cons a _ ih => simp only [map_cons,a.1.1,ih]
  exact ⟨z,hz,(diff z).mpr hi,Q,N,lengths rel,rel,hm,
    by rw [eq,← Multiset.map_add,full,bL]⟩
end BHP
end
section
namespace OMA.AlspachSwitch
open Multiset
def ai {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V->Sym2 V:=
  Sym2.lift ⟨fun a b =>
    if a = w \/ a = z \/ b = w \/ b = z then s(Equiv.swap u v a,Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w \/ a = z \/ b = w \/ b = z
      · rw [if_pos h,if_pos (by tauto),Sym2.eq_swap]
      · rw [if_neg h,if_neg (by tauto),Sym2.eq_swap]⟩
theorem bw {V W : Type*} (f : V->W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b):=by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route,ih]
theorem bd {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Ms (Sym2 V)) :
    (E.map (Sym2.map f)).map (ai (f u) (f v) (f w) (f z)) =
      (E.map (ai u v w z)).map (Sym2.map f):=by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x):=by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def,hx,hy,f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply,Sym2.map_mk,ai,Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]
end OMA.AlspachSwitch
end
section
namespace OMA.AlspachSwitch
open Multiset SimpleGraph
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
theorem bh (f : V ↪ W) (u v x : V) (E : Ms (Sym2 V)) :
    ad (f u) (f v) (f x) (E.map (Sym2.map f)) = ad u v x E:=by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x:=by
    simp [Outside]
  unfold ad
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))
omit [DecidableEq V] in
theorem aA (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Ms (Sym2 V)) :
    ad (f u) (f v) x (E.map (Sym2.map f)) = 0:=by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f):=by
    rintro h
    obtain ⟨e,_,he⟩:=Multiset.mem_map.mp h
    have hm : x ∈ e.map f:=he ▸ Sym2.mem_mk_right ..
    obtain ⟨b,_,e⟩:=Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [ad,count_eq_zero_of_notMem (no u),count_eq_zero_of_notMem (no v)]
theorem bv {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = ai u v w z:=by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap,Sym2.mem_iff,Set.mem_insert_iff,Set.mem_singleton_iff,
      ai,Sym2.lift_mk,Sym2.map_mk]
    split <;> split <;> first | rfl | grind
theorem route_avoids_poles {u v a b : V} (xs : List V) (ha : Outside u v a)
    (hb : Outside u v b) (hx : ∀ t ∈ xs,Outside u v t) :
    (∀ x,ad u v x (route a xs b) = 0) /\
      ∀ S : Set V,(route a xs b).map (edgeSwap u v S) = route a xs b:=by
  have one (i j : V) (hi : Outside u v i) (hj : Outside u v j) (x : V) :
      ad u v x {s(i,j)} = 0:=by
    simp [ad,Outside,count_singleton]
    unfold Outside at hi hj
    grind
  induction xs generalizing a with
  | nil =>
    exact ⟨one _ _ ha hb,fun S => by simp [route,(ah u v S).fixed a b (Or.inl ⟨ha,hb⟩)]⟩
  | cons c cs ih =>
    have hc:=hx c (by simp)
    obtain ⟨h₁,h₂⟩:=ih hc (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    refine ⟨fun x => ?_,fun S => ?_⟩
    · rw [route,← singleton_add,ag,one _ _ ha hc,h₁,zero_add]
    · rw [route,map_cons,(ah u v S).fixed _ _ (Or.inl ⟨ha,hc⟩),h₂]
theorem embedded_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Ms (Sym2 V)) (hw : ad u v w E = 1) (D : Ms (Sym2 W))
    (clear : ∀ t,ad (f u) (f v) t D = 0)
    (fixed : ∀ S,D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (full : covered P + (E.map (Sym2.map f) + D) = ae W) :
    ∃ z,z ≠ w /\ ad u v z E = 1 /\ ∃ P' : Family W,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
      covered P' + ((E.map (ai u v w z)).map (Sym2.map f) + D) = ae W:=by
  have h (t : V) : ad (f u) (f v) (f t) (E.map (Sym2.map f) + D) = ad u v t E:=by
    rw [ag,clear,bh,Nat.add_zero]
  obtain ⟨x,hne',hx,P',hl,hf⟩:=cR (fun e => hne (f.injective e)) P _ full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f:=by
    by_contra off
    rw [ag,clear,aA f u v x off E] at hx
    omega
  obtain ⟨z,rfl⟩:=inside
  have hz:=(h z).symm.trans hx
  have out (t : V) (ht : ad u v t E = 1) : Outside (f u) (f v) (f t):=by
    have base : Outside u v t:=by
      by_contra bad
      simp [ad,bad] at ht
    exact ⟨fun e => base.1 (f.injective e),fun e => base.2 (f.injective e)⟩
  refine ⟨z,fun e => hne' (congrArg f e),hz,P',hl,?_⟩
  rwa [Multiset.map_add,fixed,bv (out w hw) (out z hz),bd] at hf
end OMA.AlspachSwitch
end
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
theorem aU [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Ms (Sym2 V)) (hw : ad u v w E = 1) (D : Ms (Sym2 W))
    (clear : ∀ t,ad (f u) (f v) t D = 0)
    (fixed : ∀ S,D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (M : Ms (Sym2 W)) (hm : af M)
    (full : (covered P + M) + (E.map (Sym2.map f) + D) = ae W) :
    ∃ z,z ≠ w /\ ad u v z E = 1 /\ ∃ (P' : Family W) (N : Ms (Sym2 W)),
      (N = M \/ N = M.map (Sym2.map (Equiv.swap (f u) (f v)))) /\
      P.Rel (am (f u) (f v)) P' /\
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length /\
      (covered P' + N) + ((E.map (ai u v w z)).map (Sym2.map f) + D) = ae W:=by
  have h (t : V) : ad (f u) (f v) (f t) (E.map (Sym2.map f) + D) = ad u v t E:=by
    rw [ag,clear,bh,Nat.add_zero]
  obtain ⟨x,hne',hx,P',N,hl,rel,hN,hf⟩:=be (fun e => hne (f.injective e)) P M _ hm full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f:=by
    by_contra off
    rw [ag,clear,aA f u v x off E] at hx
    omega
  obtain ⟨z,rfl⟩:=inside
  have hz:=(h z).symm.trans hx
  have out (t : V) (ht : ad u v t E = 1) : Outside (f u) (f v) (f t):=by
    have base : Outside u v t:=by
      by_contra bad
      simp [ad,bad] at ht
    exact ⟨fun e => base.1 (f.injective e),fun e => base.2 (f.injective e)⟩
  refine ⟨z,fun e => hne' (congrArg f e),hz,P',N,hN,rel,hl,?_⟩
  rwa [Multiset.map_add,fixed,bv (out w hw) (out z hz),bd] at hf
end BHP
end
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
theorem bp {V : Type*} [Fintype V] [DecidableEq V] (g : V ≃ V)
    (M N : Ms (Sym2 V)) (C : Family V) (hn : N = M \/ N = M.map (Sym2.map g))
    (full : covered C + N = ae V) :
    ∃ D : Family V,covered D + M = ae V /\
      D.map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length:=by
  rcases hn with rfl|rfl
  · exact ⟨C,full,rfl⟩
  let f : completeGraph V →g completeGraph V:=⟨g.symm,fun h => g.symm.injective.ne h⟩
  have inj : Function.Injective f:=g.symm.injective
  let lift (c : SimpleGraph.Cycle (completeGraph V)) : SimpleGraph.Cycle (completeGraph V):=
    ⟨f c.base,c.walk.map f,(Walk.isCycle_map_iff_of_injective inj).mpr c.isCycle⟩
  have lengths : (C.map lift).map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length:=by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk
  have cov (P : Family V) : covered (P.map lift) =
      (covered P).map (Sym2.map g.symm):=by
    induction P using Multiset.induction_on with
    | empty => simp [covered]
    | cons c P ih =>
      rw [map_cons,show covered (lift c ::ₘ _) = _ from cons_bind ..,
        show covered (c ::ₘ P) = _ from cons_bind ..,Multiset.map_add]
      change _ + covered (P.map lift) = _ + (covered P).map _
      rw [← ih]
      exact congrArg (· + covered (P.map lift))
        (congrArg (fun l : List (Sym2 V) => (l : Ms (Sym2 V))) (Walk.edges_map f c.walk))
  refine ⟨_,?_,lengths⟩
  rw [cov]
  have cancel : (M.map (Sym2.map g)).map (Sym2.map g.symm) = M:=by
    rw [Multiset.map_map]
    simp [Sym2.map_map]
  rw [← cancel,← Multiset.map_add,full]
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    have eq : Sym2.map g.symm s(g a,g b) = s(a,b):=by simp
    rw [← eq,count_map_eq_count' _ _ (Sym2.map.injective g.symm.injective),eq,aq,aq]
    simp
end BHP
end
section
namespace BHP.FiveGame
open Multiset SimpleGraph OMA.AlspachSwitch
abbrev W:=Fin 15
abbrev Pairs:=List (W × W)
def ed (p : W × W) : Sym2 W:=s(p.1,p.2)
def graph (L : Pairs) : Ms (Sym2 W):=↑(L.map ed)
def ord (a b : W) : W × W:=if a ≤ b then (a,b) else (b,a)
theorem ed_ord (a b : W) : ed (ord a b) = s(a,b):=by
  rw [ord]; split <;> first | rfl | exact Sym2.eq_swap
def relabel (f : W->W) (p : W × W):=ord (f p.1) (f p.2)
theorem bK (f : W->W) (L : Pairs) :
    graph (L.map (relabel f)) = (graph L).map (Sym2.map f):=by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  exact ed_ord (f u) (f v)
def aO (a b w z : W) (p : W × W) : W × W:=
  if p.1 = w \/ p.1 = z \/ p.2 = w \/ p.2 = z then
    ord (Equiv.swap a b p.1) (Equiv.swap a b p.2) else p
theorem bP (L : Pairs) (a b w z : W) :
    graph (L.map (aO a b w z)) = (graph L).map (ai a b w z):=by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  change ed (aO a b w z (u,v)) = ai a b w z s(u,v)
  simp only [aO,ai,Sym2.lift_mk]
  split <;> first | exact ed_ord .. | rfl
def aL (L : Pairs) (a b : W):=L.countP fun p =>
  (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)
theorem bR (L : Pairs) (a b : W) : aL L a b = (graph L).count s(a,b):=by
  induction L with
  | nil => simp [aL,graph]
  | cons p ps ih =>
    simp only [aL,List.countP_cons] at ih ⊢
    rw [show graph (p::ps) = ed p ::ₘ graph ps from rfl,count_cons,← ih]
    rcases p with ⟨u,v⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ed,Sym2.eq_iff]
    grind
def one (L : Pairs) (a b x : W):=
  x != a && x != b && aL L a x + aL L b x == 1
theorem one_iff (L : Pairs) (a b x : W) :
    one L a b x = true ↔ ad a b x (graph L) = 1:=by
  simp only [one,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,bR,ad,Outside]
  by_cases h : x ≠ a /\ x ≠ b <;> simp [h]
def al (a : W) : List W->W->Pairs
  | [],b => [ord a b]
  | x::xs,b => ord a x :: al x xs b
theorem bn (a b : W) (xs : List W) : graph (al a xs b) = route a xs b:=by
  induction xs generalizing a with
  | nil => simp [graph,al,route,ed_ord]
  | cons x xs ih =>
    change ed (ord a x) ::ₘ graph (al x xs b) = _
    rw [ed_ord,ih,route]
structure Five where
  root : W
  tail : List W
def nodupW : List W->Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && nodupW xs
theorem cS : ∀ {xs : List W},nodupW xs = true->xs.Nodup
  | [],_ => List.nodup_nil
  | x :: xs,h => by
    simp only [nodupW,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl,cS h.2⟩
def good (p : Five):=nodupW (p.root :: p.tail) && (p.tail.length == 4)
def draw (ps : List Five):=ps.flatMap fun p => al p.root p.tail p.root
theorem bD {V : Type*} (f : W ↪ V) (ps : List Five) (ok : ps.all good = true) :
    ∃ Q : Family V,Q.map SimpleGraph.Cycle.length = replicate ps.length 5 /\
      covered Q = (graph (draw ps)).map (Sym2.map f):=by
  induction ps with
  | nil => exact ⟨0,by simp,by simp [covered,draw,graph]⟩
  | cons p ps ih =>
    obtain ⟨valid,rest⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨ndb,sizeb⟩:=Bool.and_eq_true_iff.mp valid
    have nd:=cS ndb
    have size : p.tail.length = 4:=beq_iff_eq.mp sizeb
    obtain ⟨R,lR,eR⟩:=ih rest
    obtain ⟨C,lC,eC⟩:=ar (f p.root) (p.tail.map f) ((List.nodup_map_iff f.injective).mpr nd)
      (by simp [size])
    refine ⟨C ::ₘ R,by simp [lC,size,lR],?_⟩
    have add : graph (draw (p::ps)) = graph (al p.root p.tail p.root) + graph (draw ps):=by
      simp [draw,graph]
    rw [add,Multiset.map_add,bn,bw,← eR,← eC]
    exact cons_bind ..
def Wins (m : ℕ) (E : Ms (Sym2 W)):=∀ {n : ℕ} (f : W ↪ Fin n)
    (P : Family (Fin n)) (M : Ms (Sym2 (Fin n))),af M->
    (covered P + M) + E.map (Sym2.map f) = ae (Fin n)->
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length
inductive Plan where
  | finish (words : List Five)
  | switch (a b w : W) (next : W->Plan)
def Plan.check (m : ℕ) (E : Pairs) : Plan->Bool
  | .finish ps => (ps.length == m) && ps.all good && E.isPerm (draw ps)
  | .switch a b w next => a != b && one E a b w &&
      (List.finRange 15).all fun z => z == w || !(one E a b z) ||
        (next z).check m (E.map (aO a b w z))
theorem Plan.sound (m : ℕ) (p : Plan) (E : Pairs) (ok : p.check m E = true) : Wins m (graph E):=by
  intro n f P M hm full
  induction p generalizing E P M with
  | finish ps =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at ok
    obtain ⟨⟨len,valid⟩,perm⟩:=ok
    obtain ⟨Q,lQ,eQ⟩:=bD f ps valid
    have g : graph E = graph (draw ps):=Quot.sound (perm.map _)
    refine ⟨Q+P,?_,by rw [Multiset.map_add,lQ,len]⟩
    rw [show covered (Q+P) = covered Q + covered P by simp [covered],eQ,← g]
    convert full using 1
    ac_rfl
  | switch a b w next ih =>
    simp only [check,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨z,zw,hi,Q,N,hN,_,lQ,eQ⟩:=aU f a b w ok.1.1 (graph E)
      ((one_iff ..).mp ok.1.2) 0 (by simp [ad]) (by simp) P M hm (by simpa using full)
    have branch:=List.all_eq_true.mp ok.2 z (List.mem_finRange z)
    have goodN : af N:=hN.elim (fun h => h ▸ hm) (fun h => h ▸ aX hm _)
    obtain ⟨R,eR,lR⟩:=ih z _ (by simpa [zw,(one_iff ..).mpr hi] using branch) Q N goodN
      (by simpa only [bP,add_zero] using eQ)
    obtain ⟨S,eS,lS⟩:=bp _ M N R hN eR
    exact ⟨S,eS,by rw [lS,lR,lQ]⟩
end BHP.FiveGame
end
section
namespace OMA.AlspachSwitch
theorem cp {n k : ℕ} (front : List (Fin n)) (nodup : front.Nodup)
    (S : Fs (Fin n)) (sub : front.toFinset ⊆ S) (small : S.card ≤ k) (kn : k ≤ n) :
    ∃ f : Fin k ↪ Fin n,(∀ (i : ℕ) (hi : i < front.length),
      ∃ h : i < k,f ⟨i,h⟩ = front[i]) /\ ∀ x ∈ S,x ∈ Set.range f:=by
  classical
  obtain ⟨U,hSU,_,hk⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ S) small
    (by simpa using kn)
  let rem:=U \ front.toFinset
  let names:=front ++ rem.toList
  have subU : front.toFinset ⊆ U:=sub.trans hSU
  have nr : names.Nodup:=by
    rw [List.nodup_append]
    refine ⟨nodup,rem.nodup_toList,?_⟩
    intro x hx y hy e
    subst y
    exact (Finset.mem_sdiff.mp ((Finset.mem_toList).mp hy)).2 (List.mem_toFinset.mpr hx)
  have len : names.length = k:=by
    simp only [names,List.length_append,Finset.length_toList,rem,
      Finset.card_sdiff_of_subset subU,List.toFinset_card_of_nodup nodup,hk]
    have hle:=Finset.card_le_card subU
    rw [List.toFinset_card_of_nodup nodup,hk] at hle
    omega
  let f : Fin k ↪ Fin n:=
    ⟨fun i => names.get (i.cast len.symm),fun i j h => Fin.ext (congrArg (fun t : Fin names.length => t.val) (nr.injective_get h))⟩
  refine ⟨f,?_,?_⟩
  · intro i hi
    have hi' : i < k:=by rw [← len]; exact Nat.lt_of_lt_of_le hi (by simp [names])
    exact ⟨hi',by simp [f,names,List.getElem_append_left hi]⟩
  · intro x hx
    have mem : x ∈ names:=by
      by_cases h : x ∈ front
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨hSU hx,by simpa using h⟩))
    obtain ⟨i,hi,e⟩:=List.getElem_of_mem mem
    exact ⟨⟨i,by omega⟩,e⟩
end OMA.AlspachSwitch
end
section
namespace BHP.FiveGame
open SimpleGraph Multiset OMA.AlspachSwitch
def Simple (E : Ms (Sym2 W)):=E.Nodup /\ ∀ e ∈ E,¬e.IsDiag
def rename (E : Ms (Sym2 W)) (f : W->W):=E.map (Sym2.map f)
def Closed (m : ℕ) (L : Pairs):=∀ f : W->W,Simple (rename (graph L) f)->Wins m (rename (graph L) f)
def merge (i j x : W):=if x = j then i else x
def decode (j code : ℕ) (x : W) : W:=⟨((code / 16 ^ x.val + (if x.val < j then x.val else x.val + 1)) % 16) % 15,Nat.mod_lt _ (by decide)⟩
theorem bk (E : Ms (Sym2 W)) (f g : W->W) :
    rename (rename E f) g = rename E (g ∘ f):=by
  simp only [rename,Multiset.map_map,Function.comp_def,Sym2.map_map]
def nodupP : Pairs->Bool
  | [] => true
  | p :: ps => !(ps.any (· == p)) && nodupP ps
theorem ds : ∀ {L : Pairs},L.Nodup->nodupP L = true
  | [],_ => rfl
  | p :: ps,h => by
    obtain ⟨h1,h2⟩:=List.nodup_cons.mp h
    simp only [nodupP,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false,beq_iff_eq]
    exact ⟨fun q hq heq => h1 (heq ▸ hq),ds h2⟩
def bJ (L : Pairs):=L.all (fun p => p.1 != p.2) && nodupP L
theorem cq (L : Pairs) (h : Simple (graph L)) : bJ L = true:=by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,ds (List.Nodup.of_map ed h.1)⟩
  intro p hp
  apply bne_iff_ne.mpr
  exact h.2 (ed p) (List.mem_map_of_mem hp)
abbrev Cert (m : ℕ):={L : Pairs // Closed m L}
abbrev Row (m : ℕ):=ℕ->Option (Cert m × ℕ)
def cG {m} (L : Pairs) (k : ℕ) (row : Row m) : Bool:=
  (List.range k).all fun j => (List.range j).all fun i =>
    let Q:=L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))
    !bJ Q || match row (15*j+i) with
      | none => false
      | some (child,w) => Q.isPerm (child.val.map (relabel (decode j w)))
theorem close {m} (L : Pairs) (t : Plan) (cert : t.check m L = true)
    (k : ℕ) (hk : k ≤ 15) (bound : L.all (fun p => p.1.val < k && p.2.val < k) = true)
    (row : Row m) (ok : cG L k row = true) : Closed m L:=by
  intro f simple n em P M hm full
  let g (i : Fin k):=f (i.castLE hk)
  by_cases inj : Function.Injective g
  · obtain ⟨σ,hσ⟩:=Equiv.Perm.exists_extending_pair (Fin.castLE hk) g (Fin.castLE_injective hk) inj
    have rep : rename (graph L) f = rename (graph L) σ:=by
      apply Multiset.map_congr rfl
      intro e he
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (show e ∈ L.map ed from he)
      have b:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp bound p hp)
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
  · have pair : ∃ i j : Fin k,i < j /\ g i = g j:=by
      simp only [Function.Injective] at inj
      push Not at inj
      obtain ⟨i,j,eq,ne⟩:=inj
      rcases lt_or_gt_of_ne ne with h|h
      · exact ⟨i,j,h,eq⟩
      · exact ⟨j,i,h,eq.symm⟩
    obtain ⟨i,j,hij,h⟩:=pair
    let F:=rename (graph L) (merge (i.castLE hk) (j.castLE hk))
    have same : rename F f = rename (graph L) f:=by
      dsimp only [F]; rw [bk]
      congr 1
      funext x
      by_cases e : x = j.castLE hk
      · subst x; simpa [merge,g] using h
      · simp [merge,e]
    have hs : Simple F:=by
      have s:=same.symm ▸ simple
      exact ⟨s.1.of_map _,fun e he d => s.2 _ (Multiset.mem_map_of_mem _ he) d.map⟩
    have hj:=List.all_eq_true.mp ok j.val (List.mem_range.mpr j.isLt)
    have hit:=List.all_eq_true.mp hj i.val (List.mem_range.mpr hij)
    have hcast (a : Fin k) : Fin.ofNat 15 a.val = a.castLE hk:=Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hk))
    simp only [hcast] at hit
    let Q:=L.map (relabel (merge (i.castLE hk) (j.castLE hk)))
    have ge : graph Q = F:=bK ..
    have valid:=cq Q (ge.symm ▸ hs)
    change (!bJ Q || _) = true at hit
    simp only [valid,Bool.not_true,Bool.false_or] at hit
    cases hrow : row (15*j.val+i.val) with
    | none => simp [hrow] at hit
    | some p =>
      obtain ⟨child,w⟩:=p
      simp only [hrow] at hit
      have e : F = rename (graph child.val) (decode j.val w):=by
        rw [← ge,rename,← bK]
        exact Quot.sound ((List.isPerm_iff.mp hit).map _)
      rw [e,bk] at same
      rw [← same] at simple full
      exact child.property _ simple em P M hm full
theorem run {m n} (hn : 15 ≤ n) (c : Cert m) (g : W->Fin n) (P : Family (Fin n))
    (M : Ms (Sym2 (Fin n))) (hm : af M)
    (full : (covered P + M) + (graph c.val).map (Sym2.map g) = ae (Fin n)) :
    ∃ Q : Family (Fin n),covered Q + M = ae (Fin n) /\
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length:=by
  classical
  let S:=Finset.univ.image g
  obtain ⟨f,_,hit⟩:=cp [] List.nodup_nil S (by simp)
    (show S.card ≤ 15 by simpa [S] using Finset.card_image_le (s:=Finset.univ) (f:=g)) hn
  let h:=Function.invFun f ∘ g
  have factor : g = f ∘ h:=by
    funext x
    exact (Function.invFun_eq (hit (g x) (Finset.mem_image_of_mem _ (Finset.mem_univ x)))).symm
  have rep : (graph c.val).map (Sym2.map g) = (rename (graph c.val) h).map (Sym2.map f):=by
    rw [factor,rename,Multiset.map_map]; simp only [Function.comp_def,Sym2.map_map]
  rw [rep] at full
  have sub : (rename (graph c.val) h).map (Sym2.map f) ≤ ae (Fin n):=full ▸ Multiset.le_add_left ..
  apply c.property h _ f P M hm full
  refine ⟨(nodup_of_le sub (completeGraph (Fin n)).edgeFinset.nodup).of_map _,?_⟩
  intro e he d
  have mem:=Multiset.mem_of_le sub (Multiset.mem_map_of_mem (Sym2.map f) he)
  exact (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp mem) d.map
end BHP.FiveGame
end
namespace BHP.FiveGame.Packed
def word (v : ℕ) : Five:=
  ⟨Fin.ofNat 15 (v/65536%16),[Fin.ofNat 15 (v/4096%16),Fin.ofNat 15 (v/256%16),Fin.ofNat 15 (v/16%16),Fin.ofNat 15 (v%16)]⟩
def f (v : ℕ):=Plan.finish [word (v / 1099511627776),word (v / 1048576 % 1048576),word (v % 1048576)]
def f2 (v : ℕ):=Plan.finish [word (v / 1048576),word (v % 1048576)]
def s (h : ℕ) (cs : List (ℕ × Plan)):=
  Plan.switch (Fin.ofNat 15 (h/256)) (Fin.ofNat 15 (h/16%16)) (Fin.ofNat 15 (h%16))
    (fun z => (cs.lookup z.val).getD (.finish []))
def g (h : ℕ) (cs : List ℕ):=
  Plan.switch (Fin.ofNat 15 (h/256)) (Fin.ofNat 15 (h/16%16)) (Fin.ofNat 15 (h%16))
    (fun z => match cs.find? (fun v => v / 1152921504606846976 == z.val) with
      | some v => f (v % 1152921504606846976)
      | none => .finish [])
def unEAux (k : ℕ) : ℕ->ℕ->ℕ->ℕ->Pairs
  | 0,_,_,_ => []
  | _ + 1,_,_,0 => []
  | f + 1,a,b,bm =>
    if b < k then
      let rest:=unEAux k f a (b + 1) (bm / 2)
      if bm % 2 == 1 then (Fin.ofNat 15 a,Fin.ofNat 15 b) :: rest else rest
    else unEAux k f (a + 1) (a + 2) bm
def unE (k bm : ℕ) : Pairs:=unEAux k 120 0 1 bm
def lk (rows : List (Cert 3 × List ℕ)) (idx : ℕ) : Option (Cert 3 × ℕ):=
  rows.findSome? fun (c,ks) => ks.findSome? fun k => if k % 256 == idx then some (c,k / 256) else none
def ck (k bm : ℕ) (t : Plan) (rows : List (Cert 3 × List ℕ))
    (ok : let E:=unE k bm; (decide (k ≤ 15) && E.all (fun p => p.1.val < k && p.2.val < k) &&
      t.check 3 E && cG E k (lk rows)) = true:=by decide +kernel) : Cert 3:=
  ⟨unE k bm,by
    dsimp only at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact close (unE k bm) t ok.1.2 k ok.1.1.1 ok.1.1.2 (lk rows) ok.2⟩
def c69:=ck 9 0x1267f87 (g 0x123 [0x4012430251816237,0x7012730251814326,0x8015280214316237]) []
def c70:=ck 9 0x4c02019ff (g 0x31 [0x2032150431607568,0x5021340351607568,0x6021340361507568,0x7021340375605168,0x8021340386506157]) []
def c47:=ck 10 0x10180100937f (g 0x36 [0x1021340365705189,0x2012340365705189,0x5015340218903657,0x7015630218904375,0x9018930215704365]) [(c69,[0x903f221f17b,0x903e222f17c]),(c70,[0x7e,0xf10000007f])]
def c131:=ck 10 0x380101837f (s 0x32 [(1,g 0x162 [0x18570326504319,0x3036570432605819,0x5031570432605819,0x8032650431906857,0x9031850432607569]),(5,f 0x18560321904357),(6,f 0x12340365705819),(7,f 0x12340375605819),(9,g 0x24 [0x5018560325712439,0x6018570326512439,0x7018560327512439])]) [(c69,[0xb03d22ff37b,0xa03d22ff47c])]
def c239:=ck 10 0x3380100037f (s 0x13 [(4,g 0x381 [0x4014850218607569,0x5014350218607569,0x6014360218507569]),(5,f 0x15690213406857),(6,f 0x16570213405869),(7,f 0x17560213405869),(9,f 0x19650213406857)]) [(c70,[0x79,0xf107a,0xee2207b,0xee1307c])]
def c304:=ck 11 0x5007000800067f (s 0x13 [(4,s 0x360 [(1,f 0x1657021430589a),(4,g 0x160 [0x202657031460589a,0x302146036570589a,0x502146031570589a]),(5,f 0x1357021430589a)]),(5,g 0x381 [0x401856021570489a,0x50189a0215604357,0x901856021570439a]),(6,f 0x1657021340589a),(7,f 0x1756021340589a),(10,g 0x590 [0x601a960213407589,0x701a970213406589,0xa01a560213407589])]) [(c47,[0x79,0xf107a,0xee2207b,0xee1307c]),(c131,[0x88,0xf1089,0xee2208a,0xee1308b]),(c239,[0x8d,0xf10000008e])]
def c12:=ck 8 0x1046ff7 (f 0x12430231506147) []
def c166:=ck 7 0x4afff (f 0x12340251305416) []
def c82:=ck 8 0x1062fbf (f 0x12740231503416) [(c166,[0x6e,0xf1000006f])]
def c2:=ck 8 0x404aff7 (f 0x12570231503416) [(c166,[0x6d])]
def c7:=ck 9 0x800289fb7 (f 0x12780231503416) [(c12,[0x6d]),(c82,[0x7c]),(c2,[0x6e,0xf1000006f])]
def c18:=ck 9 0x1f807b7 (f 0x14350213603728) [(c12,[0xe1ff37c])]
def c92:=ck 9 0x1381fb7 (f 0x13720341506128) [(c82,[0xf10007c]),(c2,[0xd003006e,0xfd004006f])]
def c4:=ck 9 0x405e013e7 (g 0x140 [0x2024360316804537,0x5021340351607368,0x6021340354607368]) [(c2,[0xff203e,0xff204d,0xb1c114207c,0xb1c024207d])]
def c51:=ck 10 0x10004f008767 (g 0x340 [0x1014360218904537,0x6013460218904537,0x7013470218904536]) [(c7,[0xff203e,0xff204d]),(c18,[0xc211ed2037c,0xb211ed3037d]),(c92,[0xa11111f208b,0xa11102f208c]),(c4,[0x7e,0xf10000007f])]
def c132:=ck 8 0x805e3df (f 0x12340241305267) []
def c52:=ck 8 0xa0cc3df (f 0x12430256704135) [(c166,[0xf10005b,0xe1ff305e])]
def c8:=ck 8 0x614c3df (f 0x12570241304365) []
def c115:=ck 9 0xa00a3079f (f 0x13420367804125) [(c2,[0xd2d202006a,0xd2d20f306d]),(c132,[0x5c]),(c12,[0xe20f1ff26b]),(c52,[0x5f]),(c8,[0x6e])]
def c19:=ck 8 0x4c4a3f7 (f 0x12570234503146) []
def c60:=ck 9 0x3402287d7 (f 0x13250214307658) [(c2,[0x5b,0xe0205d]),(c132,[0xff2ff2004f]),(c19,[0x5e]),(c8,[0xf10006d]),(c52,[0xf10007c])]
def c109:=ck 8 0xa8463f7 (g 0x14 [0x5012340246703156,0x6012340246503167,0x7012340246503176]) []
def c96:=ck 9 0x640308777 (g 0x14 [0x5012340286703156,0x6012340286503167,0x7012340286503176]) [(c8,[0xf10ff2004f,0xd21ff2006d]),(c12,[0xe0ff45e]),(c109,[0x7c])]
def c133:=ck 9 0xa4ce0019f (g 0x132 [0x4014530236405678,0x5015430236405678,0x6016430235405678]) [(c132,[0xd11f205b,0xc110205c]),(c109,[0xbd222206a,0xcc222206b])]
def c61:=ck 9 0x64d60019f (g 0x13 [0x4014680213534567,0x5015680213435467,0x8018640213534567]) [(c12,[0xf1df22f15b,0xf1cf22f25c]),(c19,[0xa2c221306a,0x92d221306b])]
def c93:=ck 9 0xc4d60013f (g 0x13 [0x4013450214635687,0x5013460215435687,0x6013450216435687]) [(c8,[0xa2c131306a,0xb1c1043079,0x92d131306b,0xa1d104307a])]
def c134:=ck 10 0x1408cb00031f (g 0x132 [0x4014650235403789,0x5015640234503789,0x7017890234503564]) [(c115,[0xd10f305b,0xc100305c]),(c60,[0x912c221306a,0x812d221306b]),(c96,[0xe2bd2213079,0xe2cc221307a]),(c4,[0xd2fddd5247c,0xd2eddd5257d]),(c133,[0x6f]),(c61,[0x7e]),(c93,[0x8d])]
def c273:=ck 7 0x19e1ff (f 0x12560264304135) []
def c0:=ck 8 0x50d83bf (f 0x13520347504126) [(c273,[0x6f])]
def c71:=ck 9 0x82126073f (g 0x32 [0x5012340352613784,0x6012340362513784,0x7013250348704126]) [(c12,[0xff26b,0xf1ff27a]),(c0,[0x6e,0xf10007d,0xf1000006f,0xf1f10007e])]
def c14:=ck 9 0x453807af (f 0x13720345604128) [(c12,[0xf10f1ff24d]),(c19,[0xd11f206e]),(c0,[0xdfe3307d,0xd21000006f])]
def c62:=ck 9 0xb0d60015f (g 0x13 [0x4014350213745876,0x5015340213745876,0x7017340213545876]) [(c0,[0xb210f305b,0xfc200f4079,0xa2100305c,0xfb2000407a])]
def c41:=ck 10 0x10c0d300025f (g 0x180 [0x2028340359805467,0x3021340359805467,0x9021950346704538]) [(c71,[0xd10f305b,0xc100305c]),(c14,[0x921102f2079,0xa11100f4088,0x8211020207a,0x91110004089]),(c61,[0xe20ff20007e,0xf100000008d]),(c62,[0x7f,0xe02ff20008e])]
def c394:=ck 7 0x16d7d7 (f 0x12430261513654) []
def c72:=ck 8 0x2655797 (f 0x12650241315437) [(c166,[0xfe215d]),(c394,[0x6f])]
def c135:=ck 9 0xc0b80b9f (f 0x15630213405728) [(c2,[0xc1e32f105c,0xed22f206c]),(c72,[0xf1f16d,0xd10200f17e])]
def c35:=ck 8 0xacc03f7 (f 0x13450214603567) []
def c136:=ck 9 0x80f8199f (f 0x15340216305728) [(c0,[0xe2cf20306d,0xe0ee1507e]),(c35,[0xcd02e6106f])]
def c116:=ck 9 0x45256787 (f 0x13420371812654) [(c2,[0xe1c302004b,0xb110215d]),(c0,[0xe2d11e216e,0xe1f2f1f17e]),(c72,[0x7d,0xf1fd2026f])]
def c42:=ck 8 0xeec00ef (g 0x13 [0x4013570214634567,0x6013540216734657,0x7013540217634657]) [(c166,[0xb1211004c,0xa1211104d])]
def c1:=ck 9 0x34e60016f (g 0x132 [0x4014670235403856,0x5015670234603854,0x8018530234604567]) [(c2,[0xfb0402004c,0xfa0402104d]),(c35,[0xf1000079,0xf10f107a]),(c42,[0x7f])]
def c240:=ck 9 0x38038195f (g 0x132 [0x4015720328504167,0x5016720328504357,0x6015720328504367]) [(c72,[0xc10300f15d,0xd0210ff27b,0xb10310f15e,0xc0211ff27c]),(c42,[0xe11ee2207e])]
def c11:=ck 10 0xb001c0331f (g 0x351 [0x4016750285403129,0x7016730213405829,0x8016750213403829]) [(c4,[0xf1fffd4026b]),(c135,[0x5d,0xf10005e]),(c136,[0x6c,0xf10006d]),(c116,[0xd0210ff27b,0xc0211ff27c]),(c1,[0xe2c1d22207e]),(c62,[0xfe21ee2208d]),(c240,[0x8e])]
def c97:=ck 9 0x752007af (f 0x13740214306548) [(c2,[0xe1c30f304d,0xa2c131306f]),(c132,[0xef3ff2006b])]
def c63:=ck 9 0xd2067b7 (f 0x13450214603718) [(c12,[0xe2d021006e,0xd2d031006f])]
def c25:=ck 8 0x14d83f7 (f 0x13450214703526) [(c166,[0xe1ff305e])]
def c137:=ck 9 0x854a00b9f (f 0x13650215403478) [(c82,[0xe2d111006a]),(c52,[0xfe21005c]),(c72,[0xf1f16b,0xb111e2f37e]),(c25,[0xc021f206f])]
def c21:=ck 9 0x181261f87 (f 0x12580261314375) [(c0,[0xf10f17c,0xeb1f1516f]),(c8,[0xd1e22e117e])]
def c5:=ck 9 0x41c6013e7 (f 0x13460216803547) [(c2,[0xf103e]),(c19,[0xf104d]),(c25,[0xc102f207d])]
def c167:=ck 10 0x14180500171f (f 0x15630213405789) [(c92,[0xbf3d3210079]),(c115,[0xfe21005c]),(c14,[0xbe33e21006b]),(c135,[0x7a]),(c97,[0xbe33f20006c]),(c63,[0xb111e2f37b]),(c137,[0x6d]),(c21,[0xd0c051ff37c]),(c5,[0xb2d2220007e]),(c116,[0xad13203f18d])]
def c168:=ck 9 0xa40e0199f (f 0x15340216305678) [(c35,[0xcd02e6106b,0xee220006d])]
def c110:=ck 9 0x680e0199f (f 0x15340216305768) [(c19,[0xc2e2f3006b,0xa2c213206d])]
def c117:=ck 9 0x880661f87 (f 0x15780214313526) [(c0,[0xb000416d,0xf17c,0xeb2f1416f,0xe02f1f17e])]
def c341:=ck 10 0x14100700331f (f 0x15340216305789) [(c18,[0xbf3d3e14079,0x9f3f30f407b]),(c14,[0xbe33ee1406b,0x9e3300f406d]),(c136,[0x7a,0xee2207c]),(c168,[0x6f]),(c110,[0x7e]),(c117,[0xf1c100ff58d])]
def c30:=ck 9 0xa8160199f (f 0x16750215304378) [(c2,[0xc2e2e3106b]),(c25,[0xb030f305e])]
def c118:=ck 10 0x10901300331f (f 0x16750215304389) [(c7,[0xd03d003f179]),(c60,[0xb12e2f3006b]),(c116,[0xd0210ff27a]),(c97,[0xbf23f20005d]),(c137,[0xf10005e]),(c14,[0x9e33f1f406d]),(c110,[0x7e]),(c21,[0xf1c100ff58d]),(c30,[0x7f]),(c135,[0xaf2200f408e])]
def c6:=ck 9 0x26a200777 (g 0x14 [0x5013840215603467,0x6013840216503467,0x7013840217603465]) [(c109,[0x7a]),(c35,[0x7d,0xe02000007f])]
def c169:=ck 10 0xb03100331f (g 0x13 [0x4016750213914385,0x6015760213405839,0x9016750213415839]) [(c96,[0xf1df2f3006b]),(c71,[0xef3f1e1107a]),(c63,[0xa121e2f35d]),(c18,[0x9e3f40f406c]),(c21,[0xe0b050ff45e,0xf1c000ff68d]),(c136,[0xee1306d,0xaf2200f408e]),(c6,[0xe2df220007e])]
def c36:=ck 10 0x11980100331f (g 0x370 [0x4015740216507689,0x5015340216507689,0x6016340215705689]) [(c133,[0xee2206b]),(c1,[0xe2c1d22207a,0xbb1142208e]),(c97,[0xbf23f20005d,0xaf23020005e]),(c168,[0x6c,0xf10006d]),(c6,[0xe2df220007b,0xe2ee220007c])]
def c37:=ck 10 0x3b00100331f (g 0x370 [0x4015740216705869,0x5015340216705869,0x6016340215705869]) [(c61,[0xdd22206b,0xdd22207a]),(c63,[0xa121e2f35d,0xa121e1f45e]),(c110,[0x6c,0x7b,0xf10006d,0xf10007c])]
def c53:=ck 10 0x12b00100323f (g 0x31 [0x2032150431657698,0x5021340351657698,0x6021340361557698]) [(c93,[0xdd22206b]),(c62,[0xef30ee2207a,0xfe21ee22089]),(c117,[0xf1c100ff56c,0xf1c1f1ff56d]),(c21,[0xe2c100ff57b,0xf1c000ff68a,0xe2c1f1ff57c,0xf1c0f1ff68b])]
def c43:=ck 10 0xcb00100331f (s 0x31 [(2,g 0x73 [0x4058791237513476,0x6043160587912375,0x8043150857912376]),(5,f 0x21340357915876),(9,f 0x21340397515876)]) [(c4,[0xf1fffd4026b]),(c61,[0xf10ee2207a]),(c5,[0xb1c3320005d,0xa1d3320005e]),(c18,[0x9e3f40f406c,0x9e3e41f406d]),(c30,[0x7b,0xf10007c])]
def c119:=ck 11 0x5026000800661f (g 0x370 [0x401574021670589a,0x501534021670589a,0x601634021570589a]) [(c51,[0xcf3cffd64188]),(c134,[0xdd22206b]),(c41,[0xdd330ee2207a]),(c11,[0x89,0x9e22200f409d]),(c167,[0x5d,0xf10005e]),(c341,[0x6c,0xf10006d]),(c118,[0x7b,0xf10007c]),(c169,[0x8a,0xf10008b]),(c36,[0x7e]),(c37,[0x8d]),(c53,[0x9c]),(c43,[0x8e])]
def c98:=ck 9 0x12667b7 (g 0x42 [0x5014260371812543,0x6014250371812643,0x8014250312617348]) [(c2,[0xe1c302004f,0xd1d302005e,0xe2d003006e,0xd2d004006f])]
def c94:=ck 10 0x86d300034f (g 0x132 [0x4014530238407649,0x5015430238407649,0x8018430235407649]) [(c97,[0x4c,0xe110000079,0xf104d,0xe1100f107a]),(c98,[0xd10f305b,0xc100305c]),(c4,[0xd1fddd6246e,0xd21ddd3247f])]
def c149:=ck 10 0x380101e31f (g 0x354 [0x6017540216305819,0x7016540217305819,0x8016540217503819]) [(c63,[0xc12100f15d,0xc21100f16c,0xd11100f17b,0xb12110f15e,0xb21110f16d,0xc11110f17c])]
def c209:=ck 9 0x2422a5727 (g 0x150 [0x3021430527616538,0x4021830527613456,0x8021430527613856]) [(c82,[0xf1e2d0214e,0xd2f2d0216c]),(c72,[0x4f,0xf1000006d,0xd11100007d,0xdf1300007f])]
def c26:=ck 9 0x38d6001cf (g 0x13 [0x4014580213734675,0x7017580213435467,0x8018540213734675]) [(c82,[0xe1c302004c,0xe1b302104d]),(c25,[0xb210f305b,0xa2100305c]),(c42,[0x7e])]
def c170:=ck 10 0x10180148631f (g 0x132 [0x4016520328904175,0x6017520328904365,0x7016520328904375]) [(c137,[0xee2205d,0xee2206c,0xee1305e,0xee1306d]),(c209,[0xf100ff27b,0xf1f1ff27c]),(c26,[0xe11df2207e,0xe02df2207f]),(c240,[0xe11000008d,0xe02000008e])]
def c120:=ck 9 0xb40602f47 (f 0x15670214313587) [(c0,[0xd03f1f15c,0xfe03f1f17a,0xb211e215e,0xfc211e217c])]
def c54:=ck 10 0x3801c0631f (g 0x354 [0x6017540216305829,0x7016540217305829,0x8016540217503829]) [(c21,[0xe0d05f1f15d,0xd0e05f1f16c,0xe0c05f2f15e,0xd0d05f2f16d]),(c120,[0xea00007f27b,0xea00f17f27c]),(c62,[0xe1dd32208d,0xe0dd42208e])]
def c22:=ck 9 0x18d2007b7 (f 0x13450214603758) [(c19,[0x6b]),(c35,[0xf1000006f])]
def c150:=ck 10 0x10181300631f (f 0x16530217504389) [(c63,[0xd11100f179]),(c120,[0xea00007f27a]),(c14,[0x9f23f2f305e,0x9e33f2f306d]),(c22,[0x903c222207e,0x9f3c322207f]),(c136,[0xc111ee1408d,0xc102ee1408e])]
def c210:=ck 10 0x383100631f (g 0x62 [0x3016340583912657,0x4016430583912657,0x9016930438512657]) [(c98,[0x903f2210079]),(c209,[0xf100ff27a]),(c92,[0x9f2f42f205d,0x9e3f42f206c]),(c135,[0x9f1050f305e,0x9e2050f306d,0xa02000f508d,0xaf2000f608e])]
def c9:=ck 10 0x301d3000367 (g 0x132 [0x4014530238607469,0x5015430238607469,0x8018690234603547]) [(c92,[0xc004003d,0xb004103e]),(c22,[0x4c,0xf104d]),(c5,[0x79,0xf107a]),(c26,[0xff2ff20008c]),(c1,[0xc20f300007f])]
def c183:=ck 11 0x5007000800c61f (g 0x354 [0x601754021630589a,0x701654021730589a,0x801654021750389a]) [(c94,[0x8e331d222079]),(c149,[0x88]),(c170,[0x7a]),(c54,[0x89]),(c167,[0xee2205d,0xee2206c,0xee1305e,0xee1306d]),(c150,[0x7b,0xf10007c]),(c210,[0x8a,0xf10008b]),(c9,[0x8f3b3222208d,0x8e3b3322208e]),(c11,[0x9f13000f509c,0x9e13000f609d])]
def c184:=ck 10 0x8811298f07 (g 0x461 [0x3016520381912763,0x5016720381912543,0x7016520381912743]) [(c98,[0x5a]),(c69,[0x5b]),(c7,[0xdf1e5d0034e,0xdd2f5d0036c]),(c63,[0xf100ed2035d]),(c116,[0x4f,0xf1000006d,0xd11100007d,0xdf1300007f]),(c120,[0xeaef407005e,0xebf1007007e]),(c71,[0xe02f1f1f18c,0xee2f3f1f18e]),(c209,[0x8d])]
def c44:=ck 10 0x6a80100331f (g 0x370 [0x4015670216904785,0x6015870216504369,0x8015670216904385]) [(c70,[0x69]),(c26,[0xd21ee2206b]),(c61,[0xdf2207a]),(c7,[0xe02fee3f35d,0xe02eee3f45e]),(c22,[0xb03e220006c,0xa03f220006d]),(c30,[0xf10ee2207b,0xf10ee1307c]),(c1,[0xfbb1152208f])]
def c101:=ck 11 0x4225000802261f (g 0x370 [0x4015670219a04785,0x6015870219a04365,0x8015670219a04385]) [(c47,[0x69]),(c94,[0x8f231d22206a]),(c41,[0xee220df2205c,0xce330df2207a]),(c170,[0xf106b]),(c118,[0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c150,[0xee2206c,0xee1306d]),(c184,[0x82111003f18a,0x82111f13f18b]),(c44,[0x8d,0xe020000008f]),(c11,[0x9102100f409c,0x9100300f409e]),(c37,[0xf10000008e]),(c54,[0x9110200f409d])]
def c20:=ck 10 0x485630002e7 (s 0x13 [(6,g 0x230 [0x4016780354712493,0x5016780394712543,0x9016780354712943]),(7,g 0x460 [0x3013540217836749,0x5013940217834765,0x9013540217834769]),(8,g 0x230 [0x4018760354712493,0x5018760394712543,0x9018760354712943])]) [(c98,[0x9110005003d,0x8110005103e]),(c6,[0x4c,0xd1110000088,0xf104d,0xd11100f1089]),(c1,[0xf100005f,0xf1f100007d,0xd11f200008d,0xdf1f400008f])]
def c185:=ck 11 0x22d000806061f (s 0x31 [(2,g 0x273 [0x1037650431a17859,0x6037850431a12659,0x8037650431a12859]),(5,g 0x721 [0x35670431a17859,0x6026530431a17859,0x8028530431a17659]),(10,g 0xa73 [0x1021340376517859,0x602134037851956a,0x802134037651958a])]) [(c131,[0x69]),(c51,[0xdf2bffd7415b,0xdd3cffd74179]),(c149,[0x6a]),(c11,[0xf105c,0xf1000f107a,0x9111000f509c,0x91f1000f709e]),(c54,[0xf106b,0x9110000f609d]),(c169,[0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c210,[0xee2206c,0xee1306d]),(c184,[0xa2111ee3f38a,0x92111ee3f48b]),(c20,[0xe2ac1322208e])]
def c211:=ck 10 0x7e80100029f (s 0x13 [(4,s 0x361 [(4,f 0x14650216858769),(5,f 0x14350216858769),(7,g 0x946 [0x1016580219534687,0x3014650216837859,0x5014580216534687]),(8,f 0x14380216558769),(9,g 0x746 [0x1016850217834659,0x3014650216837859,0x8014650216834859])]),(5,f 0x15680213458769),(8,f 0x18650213458769)]) [(c4,[0xea1ffd7415b,0xe91ffd7425c,0xec1ddd7435d,0xeb1ddd7445e]),(c1,[0xab1422206a,0xfbb11522088,0x9c1422206b,0xfac11522089,0xcd1420006c,0xfdd1150008a,0xbe1420006d,0xfce1150008b])]
def c305:=ck 11 0x3ad000800061f (s 0x13 [(4,s 0x3a0 [(1,f 0x1a650214358769),(4,g 0x1a0 [0x202a650314a58769,0x30214a03a6558769,0x60214a0316558769]),(6,f 0x13650214358769)]),(5,f 0x156a0213458769),(10,f 0x1a650213458769)]) [(c239,[0x69]),(c51,[0xdf2bffd7415b,0xdf2affd7425c,0xdf2dddd7435d,0xdf2cddd7445e]),(c9,[0x8f2b4222206a,0x7f2c4222206b,0xaf2d4220006c,0x9f2e4220006d]),(c43,[0xf100000079,0xf1000f107a,0xf10ee2207b,0xf10ee1307c]),(c44,[0x88,0xf1089,0xee2208a,0xee1308b]),(c211,[0x9e])]
def c306:=ck 11 0x432d000800043f (s 0x152 [(6,s 0x738 [(0,g 0x690 [0x10195204385076a9,0x50165204385076a9,0x7016a90259704385]),(4,f 0x167402583059a6),(6,f 0x163402583059a6)]),(8,g 0x3a0 [0x4018760256a04a95,0x6018760259a04365,0x9018760256a04395]),(9,g 0x370 [0x4019a60256704785,0x6019a60258704365,0x8019a60256704385])]) [(c11,[0x8f14000f506a,0x8e33100f4079,0x8202100f4088,0x9111000f5097,0x7f140000506b,0x7e331000407a,0x720210004089,0x811100005098,0xaf140ee1506c,0xae331ee1407b,0xa2021ee1408a,0xb1110ee15099,0x9f140ee2506d,0x9e331ee2407c,0x92021ee2408b,0xa1110ee2509a]),(c211,[0xee310000008e,0xe020000009e])]
def c342:=ck 11 0x4627000800061f (s 0x13 [(4,s 0x391 [(4,g 0x251 [0x60149a0267515879,0x70149a0276515879,0x80149a0287515679]),(7,g 0x745 [0x1017650219a34587,0x6014650219a34587,0x8014850219a34567]),(10,g 0x527 [0x10143a0276515879,0x60143a0278512679,0x80143a0276512879])]),(5,g 0x7a5 [0x1567021345879a,0x60156a021345879a,0x80158a021345679a]),(10,g 0x7a5 [0x101765021345879a,0x601a65021345879a,0x801a85021345679a])]) [(c36,[0x5b,0xf100000079,0xf105c,0xf1000f107a,0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c94,[0x8f231d22206a,0x7f231e22206b,0xaf231f20006c,0x9f231020006d]),(c20,[0xe2ac13222088,0xe2bb13222089,0xe2ce1320008a,0xe2dd1320008b]),(c211,[0xfe210000009c,0xd0210000009e])]
def c343:=ck 11 0xe2d000800061f (s 0x13 [(4,s 0x361 [(4,g 0x81 [0x20597a1285614678,0x7021670597a14658,0xa021651467858a79]),(5,g 0x528 [0x1014350287a15976,0x3014320597a12876,0x9014350287a12976]),(7,g 0x512 [0x4016520587a34597,0x8016520597a14378,0x9016520587a14379])]),(5,g 0x7a0 [0x6015870213456a79,0x8015670213458a79,0x90156702134587a9]),(10,g 0x7a1 [0x6017850213456a79,0x8017650213458a79,0x90176502134587a9])]) [(c37,[0x5b,0xf100000079,0xf100000088,0xf105c,0xf1000f107a,0xf1000f1089,0xee2205d,0xf10ee2207b,0xf10ee2208a,0xee1305e,0xf10ee1307c,0xf10ee1308b]),(c149,[0x6a,0xf106b,0xee2206c,0xee1306d])]
def c344:=ck 11 0x4a2d000800045f (s 0x13 [(4,g 0x361 [0x40146502167587a9,0x50143502167587a9,0x70143702165587a9]),(5,f 0x156702134587a9),(7,f 0x176502134587a9)]) [(c53,[0x5b,0xf100000079,0xf105c,0xf1000f107a,0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c54,[0x8210200f4088,0x9110000f6097,0x721020004089,0x811000006098,0xa2102ee1408a,0xb1100ee16099,0x92102ee2408b,0xa1100ee2609a])]
def c378:=ck 12 0x28109a00040000c1f (s 0x152 [(6,s 0x370 [(4,f 0x167402587059ab),(6,f 0x163402587059ab),(8,g 0x863 [0x10185204367059ab,0x50163402567059ab,0x70163402587059ab])]),(8,s 0x370 [(4,f 0x187402567059ab),(6,g 0x683 [0x10165204387059ab,0x50183402587059ab,0x70183402567059ab]),(8,f 0x183402567059ab)]),(9,g 0x370 [0x4019ab0256704785,0x6019ab0258704365,0x8019ab0256704385])]) [(c304,[0x69]),(c119,[0x5b,0xf100000079,0xf105c,0xf1000f107a,0xee2205d,0xf10ee2207b,0xee1305e,0xf10ee1307c]),(c183,[0x6a,0xf106b,0xee2206c,0xee1306d]),(c101,[0x88,0xf1089,0xee2208a,0xee1308b]),(c185,[0x97,0xf1098,0xee22099,0xee1309a]),(c305,[0x9c,0xe020000009e]),(c306,[0xab,0xe02000000ad]),(c342,[0x8e]),(c343,[0x9d]),(c344,[0xac])]
def c345:=ck 9 0x1e067b7 (f 0x14350213603718) []
def c83:=ck 10 0x5f018367 (s 0x240 [(1,f 0x14360381904537),(3,f 0x12360381904537),(5,g 0x93 [0x4018360734912539,0x6018340736912539,0x7018340637912539])]) [(c345,[0x3d,0x4c]),(c18,[0xf103e,0xf104d,0xa11110f308b,0xa11100f408c])]
def c13:=ck 8 0xa0d83f7 (f 0x13560214305267) [(c166,[0xe1ff305e]),(c273,[0x6d])]
def c3:=ck 9 0x8806607b7 (f 0x14350257803126) [(c2,[0xe2d003006a]),(c52,[0x5e]),(c25,[0x6d]),(c0,[0x7c]),(c13,[0x6f])]
def c15:=ck 9 0x312607b7 (g 0x42 [0x5014260374812543,0x6014250374812643,0x7014250312607348]) [(c12,[0xf106b]),(c2,[0xe1c30f304f,0xd1d30f305e]),(c25,[0x6e,0xf1000006f])]
def c16:=ck 9 0x242340777 (g 0x14 [0x5012670283403156,0x6012650283403167,0x7012650283403176]) [(c0,[0xcfe4304f,0xfdfe4306d]),(c82,[0xfe0305e]),(c13,[0x7d,0xe02000007f])]
def c17:=ck 9 0x40464b1e7 (g 0x240 [0x1014530432607168,0x5012340352607168,0x6012340354607168]) [(c2,[0x3d,0x4c,0xf1c100305e,0xf1c000405f]),(c13,[0xc110206d,0xb1110207c,0xc020206e,0xb1020207d])]
def c28:=ck 10 0x100043426367 (s 0x361 [(2,g 0x140 [0x2024530431706289,0x5021340351706289,0x7021340354706289]),(4,f 0x12890231703546),(5,f 0x12890231703456)]) [(c7,[0x3d,0x4c]),(c3,[0xd10f305e,0xd10f306d,0xd00f405f,0xd00f406e]),(c15,[0xe1100f107c,0xd1110f107d]),(c16,[0xb1110208b,0xb1020208c]),(c17,[0x7e,0xf10000007f])]
def c111:=ck 9 0x60c60436f (f 0x13540218603467) [(c8,[0xf10fe2104d,0xa2c131306e]),(c35,[0xf100007d])]
def c55:=ck 10 0xc80430106e7 (g 0x460 [0x3013540219703678,0x5019780213403567,0x7013540219703478]) [(c96,[0xf103e,0xf104d]),(c111,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c18,[0x912111f206d,0x912102f206e]),(c6,[0xd111000008b,0xc111100008c])]
def c102:=ck 9 0x181e007b7 (f 0x13580214305736) [(c2,[0xe0206b,0xb0c322207c])]
def c241:=ck 10 0x14000f000f37 (f 0x14350213603789) [(c345,[0x79]),(c7,[0xe0206b,0xf100ee2f38b]),(c18,[0x7a,0xe200ed2037c]),(c102,[0x7d,0xf1000007e])]
def c27:=ck 9 0x94520073f (f 0x14560213403785) [(c2,[0xfc03020079]),(c8,[0xe20ff2006b]),(c0,[0xdfe3307a]),(c13,[0xabe432406f])]
def c38:=ck 9 0x740600777 (f 0x13560214305867) [(c2,[0xc10030079,0xa0c421305e]),(c13,[0x7a,0xabf431406d]),(c35,[0x7c])]
def c186:=ck 10 0x141803000f37 (f 0x13560214305789) [(c97,[0x9c33d04406a]),(c18,[0xd03d0e32079]),(c3,[0xd0e3206b]),(c111,[0xeffffe7107a]),(c102,[0xd030000007b]),(c115,[0xd02f205e]),(c168,[0xee220006d]),(c30,[0xd1eee4407c]),(c27,[0xf100f10008b]),(c38,[0xe200000007e])]
def c138:=ck 9 0x4c0e007f3 (f 0x14350213607568) [(c35,[0xf10006d,0xf1f10007c])]
def c151:=ck 10 0x101813000f73 (g 0x450 [0x1013560215704389,0x6013570214604389,0x7013560214704389]) [(c6,[0xb0f1fe7107a,0xf1f10008b]),(c168,[0xcf320005e,0xdf220006d]),(c138,[0x7e,0xf10000007f])]
def c242:=ck 10 0x3831000f73 (g 0x364 [0x14650213903857,0x1016570214605839,0x5013570214605839,0x8014650213906857,0x9013850214607569]) [(c15,[0xd11fe3107a]),(c102,[0xe020000005d,0xd030000006c]),(c18,[0xf100ed1044f]),(c30,[0xb1fee5405e,0xb2fee4406d])]
def c171:=ck 10 0x128811000e77 (g 0x680 [0x3013650214307698,0x5013850214307698,0x7013870214305698]) [(c98,[0xa1100040088]),(c96,[0x7a]),(c16,[0x89]),(c27,[0x4f,0xf1000006d]),(c7,[0xee1f45e]),(c6,[0x8b]),(c38,[0x7d,0xe02000007f])]
def c187:=ck 10 0x33801000f73 (g 0x381 [0x4014850218607569,0x5014350218607569,0x6014360218507569]) [(c4,[0xb0ffe54079]),(c17,[0xffe0407a]),(c102,[0x4e,0xe020000005d,0xf10004f,0xe020f10005e]),(c38,[0xf100000006c,0xf1000008a,0xf100f10006d,0xf1f10008b]),(c138,[0x7b,0xf10007c])]
def c243:=ck 11 0x50070008001e73 (s 0x360 [(1,f 0x1657021430589a),(4,g 0x160 [0x202657031460589a,0x302146036570589a,0x502146031570589a]),(5,f 0x1357021430589a)]) [(c94,[0x8e241c222179]),(c83,[0xd03cffe44088]),(c28,[0xffe0407a]),(c55,[0xefe0ffe81089]),(c241,[0x4e,0xf10004f]),(c186,[0x5d,0x6c,0xf10005e,0xf10006d]),(c151,[0x7b,0xf10007c]),(c242,[0x8a,0xf10008b]),(c171,[0xf10f10000099,0xf10f1f10009a]),(c187,[0x8d,0xf10000008e])]
def c10:=ck 9 0x1812607b7 (f 0x13750214306258) [(c2,[0xe1c30f304f]),(c8,[0x5e]),(c0,[0xf10007c]),(c13,[0xf1000006f])]
def c31:=ck 10 0x680430027a7 (g 0x140 [0x2024530431608769,0x5021340351608769,0x6021340354608769]) [(c60,[0xf103e,0xf104d]),(c17,[0xf106b]),(c4,[0x6c]),(c97,[0xd12000005e,0xc12100005f]),(c5,[0x6d,0xf100006e]),(c10,[0xc111f207c,0xc102f207d]),(c3,[0xc111f208b,0xc102f208c])]
def c67:=ck 10 0x5331e307 (s 0x461 [(2,f 0x12430271914538),(3,f 0x12630271914538),(5,g 0x219 [0x4017290218324356,0x6017290214316538,0x8017290214326538])]) [(c69,[0x3d,0x4c]),(c18,[0xc0004e1f23e,0xb0005e1f24d]),(c4,[0xe0b0007f15d,0xd0c0007f16c]),(c5,[0x90f15115e,0xa0f14116d,0x9ff25115f,0xaff24116e]),(c15,[0xe11f10f18b,0xd11f20f18c])]
def c32:=ck 10 0x53c06367 (s 0x361 [(4,f 0x13820354607129),(5,f 0x13820345607129),(8,g 0x140 [0x2024530431706829,0x5021340351706829,0x7021340354706829])]) [(c92,[0x3d,0x4c]),(c98,[0xf103e,0xf104d]),(c10,[0xd10f305e,0xd10f306d,0xd00f405f,0xd00f406e]),(c16,[0xb1100308b,0xb1000408c]),(c17,[0xc0004007e,0xfc0005007f])]
def c172:=ck 10 0x980430063e3 (s 0x230 [(1,g 0x140 [0x5035160431708679,0x6035460431708679,0x7035470431608679]),(4,g 0x140 [0x5035160421708679,0x6035460421708679,0x7035470421608679]),(5,g 0x150 [0x4034160521708679,0x6034560521708679,0x7034570521608679])]) [(c70,[0x2d,0x3c,0x4b]),(c4,[0xa0ffd6502e,0xa0fee6503d,0xa0efe6504c,0x5d,0xf100000006c,0xf10005e,0xf100f10006d,0xff20005f,0xf10ff20006e]),(c17,[0xffef502f,0xfeff503e,0xefff504d,0xb10004007b,0xb00005008a,0xb10f14007c,0xb00f15008b,0xb1ff24007d,0xb0ff25008c])]
def c139:=ck 11 0x406004180246e3 (s 0x370 [(4,g 0x640 [0x1014530219a04768,0x5016530219a04768,0x8016740219a03548]),(5,g 0x650 [0x1015430219a05768,0x4016430219a05768,0x8016750219a03458]),(6,g 0x640 [0x1014530219a04368,0x5016340219a03568,0x8016340219a03548])]) [(c47,[0x2d,0x3c,0x4b]),(c94,[0x8f131b23312e,0x8f131b33213d,0x8f131c32214c]),(c28,[0xffef502f,0xfeff503e,0xefff504d]),(c51,[0x5d,0xf10005e,0xff20005f]),(c31,[0x811b0006506c,0x812b0005507b,0x811b0f16506d,0x812b0f15507c,0x811bff26506e,0x812bff25507d]),(c67,[0x82110004f18a,0x82110f14f18b,0x8211ff24f18c]),(c32,[0x9111000f5099,0x91110f1f509a,0x9111ff2f509b]),(c172,[0x8e,0xf100000008f])]
def c188:=ck 10 0x4804b01e307 (s 0x41 [(2,g 0x571 [0x4034191247615378,0x6034191245615378,0x8034191245815376]),(5,g 0x751 [0x21430761915378,0x6021430561915378,0x8021430581915376]),(9,g 0x571 [0x4021431537618749,0x6021431537816549,0x8021431537618549])]) [(c69,[0xc02c14e033d,0xb02c24e034c]),(c6,[0xc000ef7f13e,0xb000ff7f14d,0xc19df16615e,0xc2adf14617c,0xd111f10f18b,0xb19df26615f,0xb2adf24617d,0xc111f20f18c])]
def c379:=ck 11 0xe004180606e3 (s 0x230 [(1,g 0x470 [0x301354037680691a,0x501968035760431a,0x601354034680691a]),(4,s 0x740 [(2,g 0x951 [0x301276039680451a,0x4012760351a04968,0x6012760351a04568]),(5,f 0x1968035760421a),(6,f 0x1968035460421a)]),(5,s 0x750 [(2,g 0x941 [0x301276039680541a,0x5012760341a05968,0x6012760341a05468]),(4,f 0x1968034760521a),(6,f 0x1968034560521a)])]) [(c131,[0x2d,0x3c,0x4b]),(c83,[0xe02bffd5502e,0xe02bfee5503d,0xe02befe5504c,0x5d,0xf10005e,0xff20005f]),(c55,[0xffe0ffe8002f,0xffe0fef8003e,0xffe0eff8004d,0xf19c0006506c,0xf1ac0005507b,0xf100000099,0xf19c0f16506d,0xf1ac0f15507c,0xf10f10009a,0xf19cff26506e,0xf1acff25507d,0xf1ff20009b]),(c188,[0xf10000f18a,0xf10f10f18b,0xf1ff20f18c])]
def c121:=ck 10 0x3005f000367 (g 0x140 [0x2024360386904537,0x3021360386904537,0x5021530436906837]) [(c102,[0x3d,0x4c,0xf103e,0xf104d]),(c4,[0x79,0xf107a,0xddd3338b,0xddd2438c])]
def c346:=ck 11 0x500004f8000667 (s 0x180 [(2,g 0x340 [0x60289a0453706438,0x70289a0453607438,0x80289a0453607348]),(3,g 0x493 [0x502136035980739a,0x802136035480739a,0xa021360354a07398]),(9,g 0x340 [0x60219a0453706438,0x70219a0453607438,0x80219a0453607348])]) [(c241,[0x3d,0x4c,0xf103e,0xf104d]),(c51,[0x79,0xf107a,0xf100ddd3339a,0xf100ddd2439b]),(c83,[0x88,0xf1089,0xe200ddd3338b,0xe200ddd2438c]),(c121,[0x8d,0xf10000008e])]
def c173:=ck 9 0xe0d60016f (g 0x132 [0x4014530237604687,0x5015430237604687,0x7017860235403467]) [(c13,[0xaad442504c,0xbb11152079,0x9bd442504d,0xac1115207a]),(c42,[0x7d])]
def c73:=ck 10 0x1280d300026f (g 0x180 [0x2028340354607698,0x3021340354607698,0x9021960346704538]) [(c27,[0x4c,0xf104d]),(c111,[0x79,0xf107a]),(c10,[0xa11c1043088,0x911d1043089]),(c93,[0x6e]),(c1,[0x8c]),(c173,[0x7f])]
def c39:=ck 10 0xe80470002e7 (s 0x132 [(4,f 0x14530236706978),(5,f 0x15430236706978),(6,g 0x493 [0x5016780239603597,0x6016780239703546,0x7016780239603547])]) [(c38,[0x3d,0x4c,0xf103e,0xf104d]),(c17,[0xb100040088,0xa100041089]),(c4,[0xddd3246d,0xddd2256e]),(c173,[0xf10000007c,0xf1f100007d]),(c1,[0xd11f200008b,0xc110200008c])]
def c244:=ck 11 0x50600438000667 (s 0x140 [(2,f 0x2453043670689a),(3,g 0x7a [0x2031270453667a98,0x3021360453767a98,0x4021360354767a98]),(5,f 0x2153043670689a)]) [(c186,[0x3d,0x4c,0xf103e,0xf104d]),(c31,[0x812b00055079,0x712c0005507a]),(c55,[0xe2ac00055088,0xe2bb00055089]),(c121,[0xd0300000008a]),(c134,[0xfff30006d,0xe0f30006e]),(c36,[0xeeeee5507c,0xdfeee5507d]),(c43,[0xdd2eee5508b,0xce2eee5508c]),(c73,[0xf1000f10009a,0xf100ff20009b]),(c39,[0xe2000000008e])]
def c174:=ck 10 0x9804f0003e3 (s 0x140 [(2,f 0x24360453708679),(3,f 0x21360453708679),(5,g 0x356 [0x1021340653708679,0x4021540653708679,0x7021560435708679])]) [(c70,[0xde3203c,0xee2204b]),(c4,[0xa0ffd6502e,0x90ffe6502f]),(c138,[0x3d,0x4c,0xf103e,0xf104d]),(c1,[0xc21e210007c,0xd10e310008b,0xb21e220007d,0xc10e320008c])]
def c189:=ck 11 0x406005380006e3 (s 0x140 [(2,g 0x560 [0x402467043680539a,0x702457043680539a,0x802458043670539a]),(3,s 0x631 [(0,g 0x530 [0x402167043680539a,0x602167045680539a,0x9021670459a05368]),(5,f 0x2167045680639a),(7,f 0x2168045360739a),(8,f 0x2167045360839a),(9,f 0x2167045360869a)]),(5,g 0x561 [0x2167043680539a,0x702168043570639a,0x802167043580639a])]) [(c47,[0xde3203c,0xee2204b]),(c94,[0x8f131b23312e,0x7f131b23322f]),(c151,[0x3d,0x4c,0xf103e,0xf104d]),(c188,[0xf10000f188,0xf1000ff289]),(c36,[0xddfee6506d,0xedfee5507c,0xcd0ee6506e,0xdd0ee5507d]),(c20,[0xf10f10009a,0xf1ff20009b]),(c174,[0x8e,0xf100000008f])]
def c347:=ck 11 0xe007180006e3 (s 0x470 [(3,s 0x315 [(0,f 0x2154037680693a),(2,g 0x756 [0x101732045680693a,0x301532045680693a,0x401568023740693a]),(7,f 0x1768021540693a),(9,f 0x1968021540673a),(10,g 0x230 [0x101376039680451a,0x701276039680451a,0x901296037680451a])]),(5,s 0x153 [(0,f 0x2134057680693a),(2,g 0x81 [0x2043180693a25768,0x4025760813a34869,0xa02576043183968a]),(7,f 0x1768021340693a)]),(6,s 0x16 [(4,f 0x143a0216835469),(8,g 0x31 [0x20453a1234613968,0x5021640543a13968,0x9021690453a13468]),(10,f 0x1a340216835469)])]) [(c131,[0xde3203c,0xee2204b]),(c83,[0xe02bffd5502e,0xe02affe5502f,0xf100ddd3245e,0xf100ddd2255f]),(c242,[0x3d,0x4c,0xf103e,0xf104d]),(c67,[0x82110004f188,0x72110004f289]),(c121,[0xe0200000006c,0xd0300000007b]),(c43,[0xcb3fee6506d,0xcc3fee5507c,0xbb30ee6506e,0xbc30ee5507d])]
def c212:=ck 11 0x4a2005180004e7 (s 0x132 [(4,g 0x790 [0x30145302376087a9,0x60145302396087a9,0x80145302398067a9]),(5,g 0x790 [0x30154302376087a9,0x60154302396087a9,0x80154302398067a9]),(9,s 0x460 [(3,f 0x19a70235403678),(5,g 0x360 [0x2019a70267804356,0x4019a70235604678,0x7019a70235604378]),(7,f 0x19a70235403478)])]) [(c171,[0x3d,0x4c,0xf103e,0xf104d]),(c55,[0x88,0xf1089]),(c32,[0x9110000f6097,0x811000006098]),(c73,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c51,[0xddd3246d,0xddd2256e]),(c20,[0x9a,0xf100009b]),(c39,[0x8d,0xe020000008f])]
def c380:=ck 11 0xce004180006e3 (s 0x130 [(2,g 0x493 [0x502396035970867a,0x602397035460867a,0x702396035470867a]),(4,g 0x946 [0x102197035460867a,0x502146035970867a,0x702146035470867a]),(5,g 0x956 [0x102197034560867a,0x402156034970867a,0x702156034570867a])]) [(c239,[0x2d,0x3c,0x4b]),(c187,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c172,[0x88,0xf1089]),(c121,[0x5d,0xe0200000006c,0xf10005e,0xe0200f10006d,0xff20005f,0xe020ff20006e]),(c39,[0xf1000000007b,0xf100000099,0xf1000f10007c,0xf10f10009a,0xf100ff20007d,0xf1ff20009b]),(c174,[0x8a,0xf10008b,0xff20008c])]
def c405:=ck 12 0x280380040c0000ce3 (s 0x370 [(4,s 0x140 [(2,f 0x245304768069ab),(5,f 0x215304768069ab),(7,g 0x751 [0x30215403768069ab,0x40215304768069ab,0x60215304568069ab])]),(5,s 0x150 [(2,f 0x254305768069ab),(4,f 0x214305768069ab),(7,g 0x741 [0x30214503768069ab,0x50214305768069ab,0x60214305468069ab])]),(6,s 0x140 [(2,f 0x245304368069ab),(3,g 0x8b [0x2031280453668ba9,0x3021360453868ba9,0x4021360354868ba9]),(5,f 0x215304368069ab)])]) [(c304,[0x2d,0x3c,0x4b]),(c243,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c139,[0x88,0xf1089]),(c379,[0x97,0xf1098]),(c346,[0x5d,0xf10005e,0xff20005f]),(c244,[0x6c,0x7b,0xf10006d,0xf10007c,0xff20006e,0xff20007d]),(c189,[0x8a,0xf10008b,0xff20008c]),(c347,[0x99,0xf10009a,0xff20009b]),(c212,[0xf10f1000000a8,0xf10f10f1000a9,0xf10f1ff2000aa]),(c380,[0x9d,0xf100000009e])]
def c103:=ck 9 0x6452007af (f 0x13760214304568) [(c8,[0x4d,0xf1f10006b])]
def c190:=ck 10 0x141001183f13 (g 0x130 [0x2025130578914326,0x5021430578913526,0x6021430578913625]) [(c70,[0xeffd007f179]),(c4,[0xeffffe7f27a]),(c27,[0xf1ee1d4116c,0xeec24118a,0xf1df1d4116d,0xdfc24118b]),(c103,[0xb2d21d4117b,0xa2e21d4117c]),(c93,[0xf100ed2216f,0xdc22218d]),(c62,[0xef30cf2217e])]
def c64:=ck 9 0xa44a007af (f 0x14560213403678) [(c82,[0xd2d202006a]),(c52,[0x4d]),(c0,[0xd21000006b]),(c2,[0xa2c131306d]),(c13,[0xbbe332407d])]
def c56:=ck 10 0x1480cb00034f (s 0x13 [(4,g 0x381 [0x4014670218935487,0x5014370218945876,0x9014390218735467]),(7,f 0x17890213435467),(9,f 0x19870213435467)]) [(c64,[0x4c,0xf104d]),(c3,[0xb210f305b,0xa2100305c]),(c16,[0xd2bd1152079,0xd2cc115207a]),(c4,[0xd21ddd3247c]),(c26,[0x7d]),(c62,[0x8c]),(c173,[0x8d])]
def c191:=ck 10 0x140009183f07 (g 0x132 [0x5013520378914326,0x6013620378914325,0x7017890251314326]) [(c69,[0x79]),(c7,[0xf10000e026b]),(c18,[0xb0005f1f17a]),(c16,[0xfc031e217c]),(c71,[0xf18b]),(c117,[0x6e,0xf1000006f]),(c21,[0x7d,0xf1000007e]),(c27,[0xf1eec24118c,0xf1eec33118d])]
def c274:=ck 10 0x109013003f13 (g 0x13 [0x4016750215304389,0x6015760214305389,0x9016750214315389]) [(c27,[0xf1ee1d4116b,0xcb104316d]),(c3,[0xd0e05d1117a,0xe0c040e318b]),(c21,[0xe2e1ed1057e,0xf1c100e058d]),(c30,[0xd030000f17f,0xe020ed2218e])]
def c213:=ck 10 0xb031003f13 (f 0x16750213914385) [(c103,[0xb1d31d4116b]),(c14,[0xb2021d1117a]),(c18,[0x910f40e416c]),(c21,[0xf10eed2056d,0xf1c000e068d]),(c111,[0xdd2220f17e]),(c22,[0xc10e320f18e])]
def c214:=ck 10 0x10a803005f07 (f 0x15890214313567) [(c7,[0xd003005a]),(c117,[0x5c]),(c3,[0xefe05f1f17a]),(c27,[0xbbf25315e]),(c14,[0x921111e217c]),(c64,[0xfff3000f18b]),(c5,[0xa0a3222218d]),(c10,[0x92eb241417f]),(c120,[0x8e])]
def c245:=ck 11 0x50260008007e13 (s 0x13 [(4,g 0x370 [0x401574021670589a,0x501534021670589a,0x601634021570589a]),(6,f 0x1576021430589a),(10,f 0x1675021431589a)]) [(c47,[0xcf3cb0064188]),(c190,[0x6b]),(c41,[0xf1f1d1d2217a]),(c56,[0xcfe25ed22189]),(c191,[0xe020fed1056c,0xe020eed2056d]),(c274,[0x7b,0xf10007c]),(c213,[0x8a,0xf10008b]),(c214,[0xf10ed20399,0xf10ed1049a]),(c73,[0xba2132217e]),(c54,[0x8211100e418d]),(c53,[0xf19c]),(c43,[0xc0040000f18e]),(c44,[0xd0210000f19d])]
def c152:=ck 9 0x1207fb7 (g 0x132 [0x5014320371605318,0x6014320371506318,0x8014320371506138]) []
def c175:=ck 10 0x380101ef13 (s 0x130 [(2,g 0x253 [0x6026130571914358,0x7027130561914358,0x8028130561914357]),(6,f 0x21430571913658),(7,f 0x21430561913758),(8,f 0x21430561913857),(9,g 0x953 [0x6021690317514358,0x7021650317914358,0x8021650318914357])]) [(c152,[0xf100ed2034e,0xf100ed1044f])]
def c307:=ck 9 0x821201f3f (g 0x32 [0x5012340351613784,0x6012340361513784,0x7014870321504316]) [(c82,[0x6b,0xf10007a,0xd102006e,0xd111007d,0xfd202006f,0xfd211007e])]
def c84:=ck 9 0xd3807b7 (f 0x13450214603728) [(c82,[0xfe0307c]),(c25,[0xe20000006e,0xd21000006f])]
def c153:=ck 10 0x1041d3000277 (s 0x13 [(5,g 0x341 [0x6015360214734598,0x7015370214634598,0x8015460214734895]),(6,f 0x16470213534598),(7,f 0x17460213534598)]) [(c307,[0x3d,0xf103e]),(c84,[0x921102f2079,0xa11100f4088,0x8211020207a,0x91110004089]),(c26,[0xef3f100007e,0xff2ff20008d,0xd03f100007f,0xe02ff20008e])]
def c122:=ck 8 0x644a3ef (f 0x12560231403457) []
def c104:=ck 9 0x1c52007af (f 0x14560213403758) [(c12,[0xf10f1ff24d]),(c122,[0x6b])]
def c29:=ck 9 0x31201fb7 (g 0x42 [0x5012430614813745,0x6012430514813746,0x7012430513706148]) [(c12,[0x6b,0xd021006e,0xfd031006f])]
def c23:=ck 9 0x240b407d7 (f 0x13650214307628) [(c19,[0xc21f204f,0xfd21f206d]),(c122,[0xf1f10007c])]
def c85:=ck 10 0x380d300034f (s 0x13 [(4,g 0x361 [0x5014670216934568,0x7014370216935468,0x9014390216735468]),(7,f 0x17690213435468),(9,f 0x19670213435468)]) [(c104,[0x4c,0xf104d]),(c29,[0xfd22f10f15b,0xfd22f1ff25c]),(c23,[0x920211f2079,0x8202110207a]),(c61,[0x6e,0xf100000008c])]
def c246:=ck 10 0x140009003f37 (g 0x132 [0x5014320378905316,0x6014320378905136,0x7017890231503416]) [(c152,[0x79]),(c7,[0x6b,0xd003006e,0xfd004006f]),(c92,[0x7a,0xd003007d,0xfd004007e]),(c29,[0x7c]),(c307,[0x8b])]
def c308:=ck 10 0x101813006f13 (f 0x13890216514357) [(c23,[0xb0f15d1117a,0xa0f140e318b]),(c22,[0x921b132217e,0xc11e130f18d,0x920b142217f,0xc10e140f18e])]
def c247:=ck 10 0x3831006f13 (f 0x14390216513857) [(c84,[0xb2111d1117a]),(c92,[0x910040e314f]),(c30,[0xfe21ed2218d,0xee22ed2218e])]
def c248:=ck 10 0x118805005f07 (g 0x14 [0x5017630213405689,0x7015630213407689,0x9015630213417689]) [(c69,[0xb03d13e0379]),(c7,[0xf10000e025c]),(c23,[0xb0005f1f17a]),(c84,[0x921021e217c]),(c104,[0xf1f1f10f18b]),(c5,[0xc0d3220f18c,0xced3240f18e])]
def c275:=ck 11 0x5007000800de13 (s 0x130 [(2,g 0x253 [0x6026130589a14357,0x7027130589a14356,0x80289a0316514357]),(6,f 0x21430589a13657),(7,f 0x21430589a13756)]) [(c47,[0xf1000000f179]),(c175,[0x88]),(c153,[0xf100d1d2217a]),(c85,[0xd0ff5cf22189]),(c246,[0xe0200ed2034e,0xe0200ed1044f]),(c308,[0x7b,0xf10007c]),(c247,[0x8a,0xf10008b]),(c248,[0xf1ed20399,0xf1ed1049a]),(c9,[0x820a3132218d,0x82fa3142218e]),(c44,[0xe11f1000f19c,0xd11f2000f19d])]
def c249:=ck 10 0x8811018f57 (g 0x461 [0x3013650216703819,0x5013450216703819,0x7013470216503819]) [(c152,[0x5b]),(c98,[0x5c,0xa110004008d]),(c345,[0x5d]),(c7,[0xee2c402004f,0xce3d402006d,0xef3d003007d,0xcf3d005007f]),(c63,[0x5e,0xd10200007e])]
def c105:=ck 9 0x20ce051cf (g 0x51 [0x2034670451812536,0x7021530461834576,0x8021530436716458]) [(c12,[0xf1c211004c]),(c19,[0xb210204d,0xb1c213207d]),(c109,[0xbd222206e])]
def c192:=ck 10 0xb007018f13 (g 0x71 [0x2053191275814367,0x6021360571914358,0x9021351436718579]) [(c18,[0xe02d0e3205a]),(c69,[0xfe3d00e056a]),(c110,[0xffed007f15c,0xf1000f18d]),(c22,[0xbe2e1f7f16b,0xcf2e140f18e]),(c105,[0xf1000f16d]),(c6,[0xe2ad132217e])]
def c250:=ck 10 0x380d018f13 (g 0x61 [0x2056191263413758,0x3021430561913758,0x9021651375814369]) [(c30,[0xfd0d5d2215c,0xfd0d5d2216b,0xe11ed2218d,0xe02ed2218e]),(c98,[0xff2c20e314f])]
def c276:=ck 11 0x22d0008061e13 (s 0x270 [(1,g 0x361 [0x4014650761a17859,0x5014350761a17859,0x7014370561a17859]),(6,g 0x837 [0x1014370581a12659,0x4012650731a14859,0x5012650731a14359]),(8,g 0x637 [0x1014370561a12859,0x4012850731a14659,0x5012850731a14359])]) [(c83,[0xe02cffe44069]),(c47,[0xdf2bb007415b,0xdd3cb0074179]),(c175,[0x6a]),(c44,[0xfe0ed008f15c,0xfeffd008f17a,0xf1f1000f19c,0xfff3000f19e]),(c37,[0xffefd008f16b,0xff2000f19d]),(c249,[0xf1000ed2034e,0xf1000ed1044f]),(c192,[0x5d,0xf10000007b,0xf10005e,0xf10f10007c]),(c250,[0x6c,0xf10006d]),(c20,[0xe29c1142218e])]
def c309:=ck 9 0x8442887af (f 0x12780231403456) [(c132,[0x4d,0xef3ff2006d]),(c122,[0x6e]),(c8,[0xf10ff2007d,0xf1f10006f])]
def c154:=ck 9 0x8c46007af (f 0x13540214306578) [(c12,[0xe2d111006a]),(c132,[0x4d]),(c19,[0xd11f206b])]
def c277:=ck 10 0x140849000f2f (f 0x14560213403789) [(c7,[0xde3d3020079]),(c115,[0x4d]),(c309,[0x6b]),(c14,[0x7a]),(c97,[0x7c]),(c154,[0x6e]),(c104,[0x7d]),(c27,[0x8c]),(c64,[0x6f]),(c103,[0x7e])]
def c106:=ck 9 0x268a007d7 (f 0x13650214307648) [(c12,[0xf105c])]
def c112:=ck 8 0xacd83c7 (f 0x12670254313564) []
def c123:=ck 8 0xccd83a7 (f 0x14520312634675) [(c273,[0xe02f1f16a])]
def c176:=ck 9 0x88c660787 (f 0x14520357812643) [(c0,[0xe2d02e216a]),(c19,[0xee1f47c]),(c112,[0x6f]),(c123,[0x7e])]
def c310:=ck 9 0xf0a28793 (f 0x13250214834756) [(c112,[0xfbee4247e])]
def c193:=ck 8 0xe4d43a7 (f 0x13420357612654) [(c273,[0xff2f1f16a])]
def c311:=ck 9 0x8c4650787 (f 0x13420357812654) [(c0,[0xe2d11e216a]),(c35,[0xefffe6f26b]),(c8,[0xdf1f47c]),(c193,[0x7e])]
def c33:=ck 9 0x740aa0717 (f 0x13650214325867) [(c0,[0xe1e21f179]),(c8,[0xdf1f44f]),(c193,[0xed2036d]),(c112,[0xffe3f27c])]
def c68:=ck 9 0x2662a0717 (f 0x14830276512543) [(c13,[0xfb041e215b]),(c52,[0xf1e027a]),(c25,[0xf10ed2035d]),(c19,[0xf1fff36c]),(c35,[0xefdce6246d]),(c112,[0xffe3f27e]),(c123,[0xff2000007f])]
def c278:=ck 10 0x1418050a0f13 (f 0x14320578912563) [(c14,[0xbe24c21116a]),(c30,[0xee0d5d22179]),(c10,[0xef3000e027a]),(c168,[0xf1ad222036c]),(c106,[0xf1cf2037b]),(c154,[0xed2038a]),(c115,[0xe020ed1044f]),(c176,[0xffe3106d]),(c310,[0x7c]),(c311,[0xed1048b]),(c33,[0xe20000e027e]),(c68,[0xc021fe3108d])]
def c251:=ck 9 0x83e60793 (f 0x13520573812634) []
def c86:=ck 9 0x88c6007b7 (f 0x13450214603578) [(c12,[0xe2d021006a]),(c25,[0xe20000006b]),(c2,[0xb0c321307c]),(c35,[0x6f])]
def c155:=ck 8 0x65d4ac7 (f 0x12430265714536) []
def c381:=ck 9 0x814e60793 (f 0x13520547812634) [(c25,[0xe20f1e026b,0xf10ed2037b]),(c155,[0xfbdf2266f,0xffd00f67e])]
def c348:=ck 9 0xb0e60793 (f 0x13480263512574) [(c112,[0xee22f106f]),(c155,[0xfd00f57e])]
def c349:=ck 9 0xa40e60793 (f 0x13520567812634) [(c35,[0xcd11f6f16a,0xed2037b]),(c112,[0xee22f106d,0xed1047c])]
def c74:=ck 9 0x60c64a587 (f 0x17620346812354) [(c0,[0xf1cf2036c]),(c155,[0xdbdf3366e]),(c123,[0xb1020207d])]
def c194:=ck 9 0xa04e51587 (f 0x12430267814536) [(c19,[0xd2ecf4046d,0xe1e2fe047c]),(c155,[0x6e,0xe0c00067d])]
def c312:=ck 10 0x141007180f13 (f 0x13520578912634) [(c14,[0xbe24cf1416a]),(c22,[0xbf1e1f7f179]),(c5,[0xeffffe7f27a]),(c251,[0x7b]),(c86,[0xed2038a]),(c381,[0x6d]),(c348,[0x7c]),(c176,[0xed1048b]),(c349,[0x6f]),(c74,[0xffe0407e]),(c194,[0xf10fd00f58d])]
def c140:=ck 9 0x605651587 (f 0x12680245314376) [(c8,[0xe1ee3e047c]),(c19,[0xf1ecf2055f]),(c155,[0xeec20067d])]
def c215:=ck 9 0xa81660793 (f 0x13750267812534) [(c112,[0xe0e3105e,0xf1e0e3f27c])]
def c107:=ck 9 0xa0c68a587 (f 0x14530217823467) [(c13,[0xc110205a]),(c35,[0xf1ced3247c]),(c25,[0xecf2056e]),(c123,[0xf1f10ff27d])]
def c195:=ck 10 0x109013180f13 (f 0x13890267512534) [(c27,[0xf1ee1d4116a]),(c3,[0xd03000e027a]),(c168,[0xf19d322035d]),(c176,[0xe0e3105e]),(c381,[0xf10006d]),(c68,[0xf10f10008b]),(c74,[0xffe0407e]),(c140,[0xf10fd00f58d]),(c215,[0x7f]),(c107,[0xe02ffee428e])]
def c99:=ck 9 0x41c64b187 (f 0x17430216823546) [(c0,[0xcf2214c]),(c112,[0xe0fd4117d]),(c193,[0xeeecf5067f])]
def c279:=ck 10 0xb031180f13 (f 0x14390267512583) [(c103,[0xb1d31d4116a]),(c106,[0xe2cf2035d]),(c251,[0x6c]),(c14,[0xf100ed1044f]),(c310,[0xf10005e]),(c348,[0xf10006d]),(c33,[0xb2dc33e427e]),(c140,[0xf1ffd00f68d]),(c99,[0xe11ffee428e])]
def c65:=ck 9 0x26a2a0727 (g 0x32 [0x4013840325612764,0x6014831256323467,0x8012560314823467]) [(c122,[0xf100e027a]),(c0,[0xf10ed2034e,0xd21ed2036c]),(c123,[0xc111e217d,0xec131e217f])]
def c216:=ck 9 0x3c22a0747 (g 0x71 [0x3025671273413857,0x5027650341712583,0x6021430652713857]) [(c8,[0xc1e32e115b,0xe20d00f46d]),(c35,[0xe2ed2035d,0xe0cce6244f]),(c112,[0xe2ed2035e])]
def c280:=ck 10 0x10c811280e17 (g 0x123 [0x4012430276523895,0x5014320389512765,0x7014320389512567]) [(c27,[0xf1dec25115b]),(c71,[0xe02f1f1f188]),(c60,[0xe027a]),(c86,[0xf100ed2035d]),(c154,[0xf100ed2036c]),(c309,[0xdf22fe0f44f]),(c176,[0xf100ed2035e]),(c311,[0xf100ed2036d]),(c68,[0x8b]),(c33,[0x7e]),(c65,[0xb211fe3f27f]),(c216,[0xe02000008e])]
def c75:=ck 9 0xe0464d187 (g 0x473 [0x5018620357812376,0x6018730216823546,0x8018620354812376]) [(c13,[0xdca250513d,0xcca350514c]),(c42,[0xced3336c]),(c35,[0xf1ccf3245e,0xced3247c,0xf1ccf2255f,0xced2257d]),(c193,[0xdeecf6066d,0xcfecf6066e])]
def c141:=ck 10 0x119801180f13 (g 0x371 [0x4014750268912567,0x5014350268912567,0x6017520568912634]) [(c93,[0xf100ed2216a]),(c1,[0xe2a0e322179]),(c27,[0xf100ed2034e,0xf100ed1044f]),(c168,[0xf19d322035d,0xf19d321045e]),(c349,[0x6c,0xf10006d]),(c33,[0xb2dc33e427b,0xa2ec33e427c]),(c216,[0xe11000008a,0xe11f10008b]),(c75,[0xf10ffe0408e])]
def c124:=ck 10 0xc804322a307 (g 0x461 [0x3018720367912354,0x5018790214323567,0x7018720347912354]) [(c104,[0xf1f1dd3213d,0xf1f1ed2214c]),(c62,[0xff2ccf3335d,0xd03ccf3337b]),(c74,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c106,[0xb1cf3246d,0xb1cf2256e]),(c65,[0xd11100ff28b,0xc11110ff28c])]
def c281:=ck 10 0x12b001180e33 (g 0x32 [0x4013250412657698,0x5013261253457698,0x6013251263457698]) [(c93,[0xdc22216a]),(c61,[0xdc222179,0xfdc322188]),(c154,[0xf100ed2034e,0xed2035d,0xf100ed1044f,0xed1045e]),(c194,[0xf10fd00f56c,0xf10ed10f56d]),(c140,[0xe20fd00f57b,0xf1ffd00f68a,0xe20ed10f57c,0xf1fed10f68b])]
def c313:=ck 10 0xcb001180f13 (g 0x374 [0x1014750217925876,0x5013520587912674,0x6013620587912574,0x8013850257912674,0x9014750213925876]) [(c70,[0xfefd007f16a]),(c62,[0xd03dc222179]),(c103,[0xf100ed2034e,0xf100ed1044f]),(c33,[0xf10000e025d,0xf10000008a,0xf100f1e025e,0xf10f10008b]),(c251,[0x6c,0xf10006d]),(c215,[0x7b,0xf10007c])]
def c87:=ck 10 0x6804312a307 (s 0x31 [(4,f 0x23540316912678),(5,f 0x23450316912678),(9,g 0x473 [0x5026131237835769,0x6026131237835469,0x8026731239613548])]) [(c17,[0x69]),(c64,[0xfff3bf3213d,0xfff3cf2214c]),(c26,[0xfe3ccf3336c]),(c61,[0xe20ddd3337b]),(c86,[0xe02ccf3245e,0xe02ccf2255f]),(c99,[0x6d,0xf100006e]),(c107,[0xf10000007c,0xf1f100007d]),(c68,[0xd11100ff28b,0xc11110ff28c]),(c75,[0x8f])]
def c314:=ck 11 0x50260008601e13 (g 0x371 [0x4017520589a12674,0x5017620589a12534,0x6017520589a12634]) [(c190,[0x6a]),(c41,[0xdd240cf22179]),(c44,[0xee0fd008f188]),(c31,[0xee0fffe8f289]),(c277,[0xe0200ed2034e,0xe0200ed1044f]),(c278,[0x5d,0xf10005e]),(c312,[0x6c,0xf10006d]),(c195,[0x7b,0xf10007c]),(c279,[0x8a,0xf10008b]),(c280,[0xf1f100000099,0xf1f10f10009a]),(c141,[0x7e]),(c124,[0xf1ffe0408d]),(c281,[0x9c]),(c313,[0x8e]),(c87,[0xd021ffee429d])]
def c350:=ck 8 0x1c463f7 (f 0x12450234603147) []
def c217:=ck 9 0x6402487d7 (g 0x14 [0x5015670213403268,0x7017650213403268,0x8018650213403267]) [(c122,[0x4f,0xf1000006d,0xf1000007c]),(c350,[0x5e])]
def c177:=ck 9 0x3d2007b7 (f 0x13450214603748) [(c350,[0x6b])]
def c95:=ck 10 0xc80430047a7 (s 0x460 [(3,f 0x13540217803679),(5,g 0x302 [0x5012340317805679,0x8012340317935678,0x9012340317835679]),(7,f 0x13540217803479)]) [(c217,[0xf103e,0xf104d]),(c23,[0x910311f205e,0x921111f207c,0xa11111f208b,0x910302f205f,0x921102f207d,0xa11102f208c]),(c177,[0xd21000006d,0xc21100006e])]
def c351:=ck 9 0x80c2887b7 (f 0x12780234503146) [(c350,[0x6d]),(c12,[0xe0ff47c]),(c19,[0x6e,0xf1000006f])]
def c315:=ck 10 0x1400c9000f37 (f 0x13450214603789) [(c63,[0x79]),(c351,[0x6b]),(c84,[0x7a]),(c177,[0x7c]),(c7,[0xee1f48b]),(c86,[0x6e,0xf1000006f]),(c22,[0x7d,0xf1000007e])]
def c395:=ck 9 0xa04e30d87 (f 0x14520367812435) [(c52,[0xf1b100315b,0xf1b10f325c,0xee2e047c,0xee1e057d]),(c19,[0xbf20316a,0xbf2f326b,0xe2ecf3046d,0xe2ecf2056e])]
def c316:=ck 9 0xf0648793 (f 0x12650234813574) [(c0,[0xb0e3226b]),(c19,[0xf10cf1045e]),(c123,[0xfffe4107e])]
def c218:=ck 8 0xe554397 (f 0x12430267513654) [(c394,[0x6a])]
def c317:=ck 9 0x945250717 (f 0x12650241334587) [(c72,[0x79]),(c122,[0xe026b]),(c25,[0xffe3f27a]),(c52,[0xf10e1e035d]),(c218,[0x6f])]
def c24:=ck 9 0x7406a0727 (f 0x13560214325867) [(c72,[0xd111000079]),(c13,[0xcbb430436c]),(c19,[0xee1f45e]),(c218,[0xf1e026d]),(c123,[0xc111e217c])]
def c252:=ck 10 0x141803120f13 (f 0x14320578912653) [(c137,[0xf100cf2216a]),(c110,[0xeffd007f179]),(c3,[0xf10b0e3226b]),(c23,[0xf100e027a]),(c22,[0xef30cf2037b]),(c64,[0xf1ed2038a]),(c395,[0xff20005e]),(c176,[0xf10bee3246d]),(c316,[0x7c]),(c317,[0xf100f10008b]),(c24,[0xe20000e027e]),(c68,[0xc110fe4108d])]
def c282:=ck 9 0x4c0ec0793 (g 0x13 [0x4012650275304368,0x5012680275314365,0x8012650275314368]) [(c123,[0xa1100316d,0xc020e317c]),(c193,[0xddced4657f])]
def c253:=ck 10 0x101813300f13 (g 0x123 [0x4012650238924357,0x6012750238914356,0x7012650238914357]) [(c23,[0xf100e027a]),(c176,[0xf10bee3335e,0xf10bee3336d]),(c65,[0xf1f10008b]),(c282,[0x7e,0xf10000007f]),(c99,[0xf1fffee528d,0xe1fffee628e])]
def c318:=ck 10 0x3831300f13 (g 0x123 [0x4012650243923857,0x6014320583912756,0x7014320583912657]) [(c16,[0xf100e027a]),(c22,[0xff20cf2035d,0xfe30cf2036c]),(c84,[0xf100ed1044f]),(c316,[0xf10005e,0xf10006d]),(c107,[0xfe2ffee528d,0xee2ffee628e])]
def c319:=ck 10 0x128811280e27 (g 0x150 [0x3021430527635698,0x4027650389612543,0x6021430527613896]) [(c209,[0x88]),(c217,[0xe027a]),(c15,[0xd10fe4f289]),(c64,[0xf1f1ed2034e,0xf100ed2036c]),(c317,[0x4f,0xf1000006d]),(c351,[0xee1f45e]),(c65,[0x8b]),(c24,[0x7d,0xe02000007f])]
def c113:=ck 10 0x33801300f13 (s 0x13 [(4,g 0x354 [0x6012630275405869,0x7012730265405869,0x8012650275403869]),(5,f 0x15690214326857),(9,f 0x19650214326857)]) [(c240,[0xe1100e1179]),(c22,[0xf100ed2034e,0xff20cf2035d,0xf100ed1044f,0xff20cf1045e]),(c24,[0xf10000e026c,0xf1000008a,0xf100f1e026d,0xf1f10008b]),(c282,[0x7b,0xf10007c]),(c75,[0xd10ffe0608e])]
def c352:=ck 11 0x50070008c01e13 (s 0x361 [(2,f 0x14320589a12756),(4,f 0x14620589a12756),(5,g 0x251 [0x3014320589a15726,0x6015720589a14356,0x8014350289a15726])]) [(c170,[0xf100000e1179]),(c37,[0xefffd008f188]),(c28,[0xf100ffee427a]),(c95,[0xefe0ffe8f289]),(c315,[0xe0200ed2034e,0xe0200ed1044f]),(c252,[0x5d,0x6c,0xf10005e,0xf10006d]),(c253,[0x7b,0xf10007c]),(c318,[0x8a,0xf10008b]),(c319,[0xf10f10000099,0xf10f1f10009a]),(c113,[0x8d,0xf10000008e]),(c87,[0xe11fffee529c,0xd11fffee629d])]
def c320:=ck 9 0x26030875f (g 0x61 [0x2032650416712843,0x3021650436713284,0x4021650346713284]) [(c82,[0x5b,0xe0205d]),(c12,[0xff25c,0xe0ff45e]),(c52,[0xf10007d,0xe02f10007f]),(c122,[0xf1000007e])]
def c321:=ck 10 0x108c11000e5f (g 0x683 [0x5013670214304985,0x7013650214304987,0x9013650214304967]) [(c307,[0x5b]),(c71,[0x5c]),(c320,[0x7a,0xf100089]),(c7,[0xf100ee2f35d,0xee1f45e]),(c64,[0xeff4000007d,0xfff3f10008c,0xcf14000007f,0xdf13f10008e]),(c104,[0xe2f1f10007e,0xf1f1000008d])]
def c283:=ck 9 0x905651517 (g 0x31 [0x2037851235413426,0x4026140378512453,0x7021450358713426]) [(c25,[0xf100f16a,0xff20f179,0xf10ff26b,0xff2ff27a]),(c52,[0xf10e1e035d,0xee1e055f]),(c155,[0xe0c00066f,0xeec20067e])]
def c254:=ck 9 0x2646a0787 (g 0x23 [0x5013450214823567,0x7013480256712354,0x8014521284323567]) [(c25,[0x5a,0xece3146d]),(c0,[0xb000415b,0xfce3136c]),(c123,[0xc111e217e,0xf10000007f])]
def c255:=ck 10 0x1080c3424b07 (g 0x72 [0x3012891432735467,0x6012890354614327,0x9014531289723467]) [(c3,[0xd10f305a,0xf10b10f325c]),(c71,[0xf100ed2036c]),(c86,[0xd03ccf3247c,0xe02ced3248b]),(c283,[0xf10dfd3316e]),(c254,[0xf10f107d,0xf10ff28c]),(c74,[0x7e,0xe028d]),(c107,[0x7f,0xe028e])]
def c284:=ck 9 0x268aa0787 (f 0x13480256312764) [(c112,[0xffe3f27d,0xe0ffe5f27f])]
def c322:=ck 10 0x1001c3426307 (g 0x13 [0x6012890234613547,0x7012890234713546,0x9019821234613547]) [(c71,[0xf100ed2214c]),(c106,[0xb1cf3247c,0xb1ed3248b]),(c284,[0xe110f107d,0xe110ff28c]),(c99,[0x7e,0xe028d,0xf10000007f,0xf1000e028e])]
def c219:=ck 10 0x8e11280f07 (g 0x683 [0x4013490256312764,0x5013490276312584,0x7013490256312784]) [(c15,[0x5a]),(c16,[0xfb041e215b]),(c320,[0xe027a]),(c14,[0xf1f1ed2034e,0xf100ed2036c]),(c84,[0xf100ed2035d]),(c86,[0xdf2cce6244f,0xdd3dce6246d]),(c106,[0xfb0ce6245e]),(c254,[0x7d,0xe02000007f]),(c68,[0x8c,0xe02000008e]),(c284,[0x7e]),(c65,[0x8d])]
def c353:=ck 11 0x4220041a094607 (s 0x13 [(6,g 0x4a3 [0x187602354129a3,0x5018760213a235a9,0x9018760213a23549]),(8,g 0x4a3 [0x167802354129a3,0x5016780213a235a9,0x9016780213a23549]),(10,g 0x473 [0x501a921237613578,0x601a921237813546,0x801a921237613548])]) [(c28,[0x69,0xf100000e026b]),(c321,[0xf1000dd3213d,0xf1000ed2214c]),(c41,[0xf1f1ddd3335d,0xf100ddd3337b]),(c153,[0xf100ddd3336c]),(c255,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c322,[0x6d,0xf100006e]),(c219,[0xd11100f108b,0xd11100ff29a,0xc11110f108c,0xc11110ff29b]),(c87,[0x8d,0xe029c,0xe020000008f,0xe02000e029e]),(c124,[0x8e,0xe029d])]
def c382:=ck 9 0x2602187d7 (g 0x152 [0x3014230256705348,0x4013450256703248,0x6014250234803167]) [(c12,[0x5b,0xf105c,0xff205d]),(c132,[0xff2ff2004f,0xd03ff2006d]),(c350,[0x5e]),(c109,[0x7e])]
def c125:=ck 8 0xf0e838f (g 0x23 [0x4013421257423567,0x5012340276513574,0x7012340256713574]) [(c273,[0x5a,0xf15b])]
def c354:=ck 9 0x3606a070f (g 0x23 [0x4013421258423567,0x5012340276513584,0x7012340256713584]) [(c0,[0x5a,0xf15b]),(c8,[0xe20d10f36c]),(c19,[0xee1f45e]),(c122,[0xfe0f46d]),(c125,[0x7f])]
def c383:=ck 9 0x660aa070f (g 0x23 [0x4014321256324867,0x5012340276513684,0x7012340256713684]) [(c109,[0xf1ff27a]),(c8,[0xdf1f44f,0xf1df1f46d])]
def c396:=ck 9 0xb44218717 (s 0x56 [(1,f 0x21430587613245),(2,f 0x12430587613254),(3,f 0x13420587612354),(4,f 0x12340241305876),(8,g 0x162 [0x3014230267805436,0x4013450267803246,0x7014260234503178])]) [(c109,[0xf10000069,0xf1c00046d]),(c52,[0xf10f1e115b,0xf1e1179,0xf10f1e025c,0xf1e027a,0xf10e1e035d,0xe1e037b]),(c122,[0xe116a,0xe026b,0xfe036c])]
def c196:=ck 9 0xbc0228747 (s 0x163 [(0,f 0x21430658723675),(2,f 0x14320365725876),(4,g 0x82 [0x1034671257823658,0x3012572365834678,0x5012570346523678]),(5,f 0x15870214323675),(7,f 0x14320365712587)]) [(c13,[0xccb440415b,0xddb2404179,0xcab440435d,0xdbb240437b]),(c109,[0xc00044f,0xf1e0ff46d]),(c125,[0xd12ed2215e,0xe02ed2217c])]
def c384:=ck 10 0x4e8010a0f07 (s 0x170 [(2,g 0x167 [0x3025630785914327,0x4027130785923465,0x5025130785914327]),(3,f 0x21430765923785),(4,g 0x519 [0x3025670321934785,0x6025870321913476,0x8025670321913478]),(6,f 0x21430785913256),(8,f 0x21430765913258)]) [(c60,[0xf10000005a,0x78]),(c217,[0xf10000069]),(c64,[0xe0e4cf2215b,0xeff4cf22179,0xe0e4cf2035d,0xeff4cf2037b]),(c104,[0xf100ed2216a,0xf100ed2036c]),(c96,[0xf100e026b]),(c382,[0xc00044f]),(c354,[0xf10cf2215e,0xcf2217c]),(c383,[0xf1cf2216d]),(c396,[0xff28b]),(c196,[0x8e])]
def c197:=ck 10 0x8e11000f57 (g 0x683 [0x4013650214307649,0x5013670214305849,0x7013650214307849]) [(c29,[0x5b]),(c15,[0x5c]),(c382,[0x7a]),(c18,[0xf100ed2035d]),(c97,[0x4f,0xf1000006d]),(c177,[0x5e]),(c86,[0xef30000007d,0xcf32000007f]),(c106,[0x7e]),(c6,[0x8d])]
def c57:=ck 9 0x185651587 (g 0x51 [0x2037581243514526,0x4026140375812435,0x7021430735815426]) [(c0,[0xb100316a,0xb10f326b]),(c8,[0xf10ed2035d]),(c19,[0xf1ecf2055f]),(c155,[0x6f]),(c125,[0xe1e2d2117e])]
def c198:=ck 9 0xe0ce02547 (g 0x51 [0x2036871253415467,0x4021430468715367,0x7021431536745786]) [(c193,[0xf104d]),(c13,[0xc11e225c,0xfee1f56e]),(c125,[0xdfedd4627a,0xacb005557d])]
def c156:=ck 10 0x6844700a20f (g 0x370 [0x4016740218735496,0x5016340218745769,0x8018340216735496]) [(c16,[0xbd1142069]),(c64,[0xfff3000f14c]),(c354,[0xf104d]),(c57,[0xd2fc00066b]),(c68,[0xd111f1ff289]),(c111,[0xddd3337b]),(c5,[0xddd3246d]),(c23,[0xc202ee1f47c]),(c99,[0xddd1446e]),(c74,[0xddd1447d]),(c198,[0xa9b2433338f])]
def c199:=ck 10 0xc844b00a20f (g 0x470 [0x5016730218734975,0x6016430218735497,0x8018430216735497]) [(c104,[0xf1f1f10f14c]),(c6,[0xd111f10f188]),(c383,[0xf104d]),(c15,[0xd2100ff26b]),(c65,[0xd111f1ff289]),(c10,[0xe2ee1f45e,0xff2ee1f47c]),(c107,[0xf1ddd1445f,0xddd1447d])]
def c200:=ck 10 0x4a803880f07 (s 0x461 [(3,f 0x16520312935876),(5,g 0x982 [0x13520345812876,0x5013520345912876,0x7016790254312853]),(7,f 0x16520312934785)]) [(c3,[0xe020000005a,0xef300000078,0xe0d05f1f15b,0xefe05f1f179]),(c23,[0xf10000069,0xb0f15f1f16a]),(c6,[0xb0f1fe7f26b,0xf1ed2036c]),(c68,[0xf10ed2035e,0xed2037c,0xc020fe4f28d,0xc000fe6f28f]),(c65,[0xf1ed2036d,0xc1f1fe5f28e]),(c396,[0xf1ff28b])]
def c76:=ck 10 0x178043002687 (s 0x62 [(3,g 0x476 [0x3012681354636987,0x5016981264335786,0x8012681354634896]),(7,g 0x493 [0x5012680398713596,0x6012680398713546,0x8016870354812693]),(9,g 0x473 [0x5012680378913576,0x6012680378913546,0x8016890354812673])]) [(c196,[0xf103e,0xf104d]),(c75,[0xf10000f106b,0xf1089]),(c173,[0xddd3336c,0xf10ddd3338a]),(c6,[0x9112ce3245e,0x9202dd3247c,0x9112ce2255f,0x9202dd2257d]),(c198,[0xcbe4250006d,0xdce2250008b,0xbbf4250006e,0xccf2250008c])]
def c201:=ck 11 0x13a00418004e07 (s 0x280 [(1,g 0x478 [0x3016730896a13548,0x5018430896a13576,0x6016430896a13548]),(7,g 0x476 [0x2012430896a13546,0x3012730896a13546,0x5016430896a12753]),(9,g 0x496 [0x2012430876a13546,0x3012930876a13546,0x5016430876a12953])]) [(c31,[0xf1000000069,0x87]),(c95,[0xf100000078]),(c55,[0xf10000f179]),(c384,[0xf103e,0xf104d]),(c87,[0xf10000f106b,0xf1089]),(c124,[0xf1000f107a]),(c56,[0xe0e4dce3336c,0xeff4dce3338a]),(c85,[0xf100ddd3337b]),(c197,[0x9112ce3245e,0x9112ce2255f]),(c156,[0xf10dce3336d,0xdce3338b,0xf10dce2436e,0xdce2438c]),(c199,[0xf1dce3337c,0xf1dce2437d]),(c200,[0x9111111f209a,0x9111102f209b]),(c76,[0x9e])]
def c142:=ck 9 0x8002e87b7 (f 0x13250214306278) [(c132,[0x4f,0x5e]),(c12,[0xf106d,0xff27c])]
def c143:=ck 10 0x140009180f37 (g 0x42 [0x5014260378912543,0x6014250378912643,0x9014250312634987]) [(c98,[0x79]),(c142,[0x6b]),(c29,[0xed31fe3f27a]),(c115,[0x4f,0x5e]),(c15,[0x7c]),(c71,[0x8b]),(c3,[0x6e,0xf1000006f]),(c10,[0x7d,0xf1000007e])]
def c355:=ck 10 0x108801420f57 (g 0x152 [0x3014320356705289,0x4013450256703289,0x6014320316705289]) [(c7,[0x5b,0xe0205d]),(c142,[0x5c]),(c309,[0x4f,0xf1000006d]),(c351,[0x5e]),(c382,[0x7c]),(c320,[0x8b]),(c60,[0x7d,0xe02000007f]),(c217,[0x7e]),(c96,[0x8d])]
def c114:=ck 10 0x8811c00f57 (g 0x450 [0x1015670213403829,0x3013820356704129,0x6013820346704129]) [(c92,[0x5b]),(c29,[0xfc22fe3f25c]),(c18,[0x5d]),(c14,[0x4f,0xf1000006d]),(c84,[0x5e]),(c320,[0xf10008b]),(c3,[0xef30000007d,0xcf32000007f]),(c23,[0x7e]),(c16,[0x8d])]
def c126:=ck 10 0x10a803000f57 (g 0x14 [0x5015670213403589,0x7017650213403589,0x9019850213403567]) [(c7,[0xd003005b,0xef3d0030079]),(c3,[0x5c,0xef30000007a]),(c86,[0x5e,0xef30000007c]),(c64,[0xf1000006d,0xfff3000008b]),(c38,[0x8d,0xd210000007f])]
def c220:=ck 10 0xe811000f57 (f 0x13850214307659) [(c92,[0xd003005b]),(c10,[0x5c]),(c60,[0x7a]),(c102,[0x5d]),(c97,[0x4f]),(c22,[0x5e]),(c103,[0xf1000006d]),(c64,[0xfff3f10008b]),(c38,[0xd2f2000007f])]
def c157:=ck 10 0x118805000f57 (f 0x13650214307689) [(c63,[0xd102000079]),(c142,[0x5c]),(c23,[0x7a]),(c154,[0x4f,0xf1000006d]),(c106,[0x7c]),(c104,[0xf1f1f10008b])]
def c256:=ck 10 0x38811000f57 (g 0x14 [0x5015670213403869,0x7017650213403869,0x9019650213403867]) [(c152,[0x5b]),(c29,[0xfc22fe3f25c]),(c217,[0x7a]),(c104,[0x4f,0xf1000006d,0xf1f1000008b]),(c177,[0x5e])]
def c285:=ck 11 0x50210088001e57 (g 0x461 [0x301365021670389a,0x501345021670389a,0x701347021650389a]) [(c246,[0x5b]),(c249,[0x88]),(c143,[0x5c]),(c355,[0x7a]),(c114,[0x89]),(c241,[0x5d]),(c277,[0x4f,0xf1000006d]),(c315,[0x5e]),(c197,[0x8b]),(c321,[0x9a]),(c126,[0x7d,0xe02000007f]),(c220,[0x8c,0xe02000008e]),(c157,[0x7e]),(c256,[0x8d]),(c171,[0x9c])]
def c202:=ck 10 0xb037000f13 (f 0x14350213936758) [(c102,[0xe020000005a]),(c18,[0x910f40e416a]),(c22,[0xff20cf2035c]),(c251,[0x6b]),(c86,[0xd030cf2037a]),(c5,[0xf1fdce4336d]),(c138,[0xe110ed2038e])]
def c178:=ck 9 0xc05651527 (g 0x51 [0x2037861243514526,0x4026140378612435,0x6021431542635687]) [(c13,[0xd11e216a,0xc11e226b]),(c109,[0xd0c30047c]),(c52,[0xee1e055f]),(c125,[0xe1e2d2117d])]
def c257:=ck 10 0x14004b142b07 (g 0x51 [0x2037891243514526,0x4026140378912435,0x9021431542635987]) [(c3,[0xf10b100316a,0xf10b10f326b]),(c5,[0xa0f141179,0xa0f14027a]),(c115,[0xe020ed2035d]),(c105,[0xe2a1ee3247c]),(c60,[0xd11e2fe048b]),(c395,[0x5f]),(c57,[0x7d]),(c283,[0x8c]),(c194,[0x6f]),(c140,[0x7e]),(c178,[0x8d])]
def c323:=ck 10 0xb607000f13 (g 0x71 [0x2053491276314857,0x6021350634914857,0x9021351436748579]) [(c30,[0xc1eee5405a]),(c21,[0xf10fed1056a]),(c316,[0x5c]),(c348,[0x6b]),(c254,[0xe0e3107a]),(c5,[0xf1fdce4246d]),(c33,[0x92ac322537e]),(c74,[0xfdce1548d]),(c282,[0xff2ed1048e])]
def c48:=ck 9 0xac06a0787 (g 0x71 [0x3025781273413567,0x5021430527813567,0x6021430657813527]) [(c13,[0x5a]),(c0,[0xdb3f1415b]),(c112,[0x5e]),(c25,[0xece3146d]),(c125,[0x7c])]
def c324:=ck 10 0x10a803280f07 (g 0x71 [0x3025891273413567,0x6021430658913527,0x9021431352756798]) [(c3,[0x5a]),(c117,[0x5b]),(c116,[0xd111000079]),(c27,[0xf100ed2036c]),(c176,[0x5e]),(c317,[0xf100fd2026d]),(c254,[0x7c]),(c354,[0x8b]),(c24,[0x8d]),(c48,[0x7f]),(c65,[0xc1f1fe5f28e])]
def c127:=ck 9 0xec0e00753 (g 0x71 [0x2056871275314367,0x6021360568714357,0x8021350756814367]) [(c35,[0xdd1140f179]),(c13,[0xe025c,0xeee3f46d]),(c193,[0xddced4657a,0xbbb322537c])]
def c203:=ck 10 0x119807000f13 (g 0x71 [0x2056891275314367,0x6021360568914357,0x9021351436756897]) [(c27,[0xcb132216a]),(c6,[0xe2ad1322179]),(c3,[0xf10b0e3225c]),(c349,[0x6b]),(c198,[0xbcb4ed5557a]),(c38,[0xf100ed2038a]),(c178,[0xf10ddd2256d]),(c33,[0x92ac322537c]),(c48,[0xf10ed1048b]),(c127,[0x8e])]
def c88:=ck 10 0x3b007000f13 (g 0x71 [0x2058691275314367,0x6021360586914357,0x9021351436757968]) [(c21,[0xf1e1ed1056a,0xe2e1ed10579]),(c23,[0xe200e025c]),(c74,[0xffe0406b,0xffe0407a]),(c140,[0xf10ddd2256d,0xe20ddd2257c]),(c65,[0xa1f2ce4338b])]
def c204:=ck 10 0x12b007000e33 (f 0x14350213657698) [(c117,[0xf1c100e056a]),(c110,[0xf179,0xf1000f188]),(c194,[0xf10fd00f56b,0xf10ddd2256d]),(c74,[0xffee427a,0xfffee5289,0xdce1447c,0xfdce1548b])]
def c258:=ck 10 0xcb007000f13 (g 0x71 [0x2058791275314367,0x6021360587914357,0x8021350857914367]) [(c38,[0xf100000005a,0xf10ed2038a]),(c69,[0xfe3d00e056a]),(c135,[0x920200e4179]),(c24,[0xf10000e025c,0xf10ed1048b]),(c5,[0xfefffe7f26b,0xf1fdce4246d]),(c107,[0xffe0407a,0xd03dce2437c])]
def c49:=ck 10 0x18b007000e53 (g 0x71 [0x2058971275314367,0x6021360589714357,0x9021350758914367]) [(c30,[0xed22179]),(c22,[0xcf2e140f188]),(c68,[0xb110fe5105c]),(c107,[0xffee427a]),(c99,[0xffffee6289]),(c138,[0xe110ed2038a]),(c3,[0xed1046d]),(c215,[0xd030ed2037c]),(c282,[0xff2ed1048b]),(c127,[0x7e])]
def c221:=ck 11 0x50260038001e13 (g 0x71 [0x20589a1275314367,0x6021360589a14357,0xa021351436757a98]) [(c186,[0x5a]),(c191,[0xe020fed1056a]),(c118,[0xf1000ed22179]),(c192,[0x88]),(c252,[0x5c]),(c312,[0x6b]),(c255,[0xffe0407a]),(c156,[0xee0f5ed22189]),(c202,[0x8a]),(c126,[0xf10ed20399]),(c257,[0xe020ddd2256d]),(c195,[0xf1000ed1047c]),(c323,[0x8b]),(c324,[0xf10ed1049a]),(c203,[0x7e]),(c88,[0x8d]),(c204,[0x9c]),(c258,[0x8e]),(c49,[0x9d])]
def c222:=ck 10 0x383d000f13 (g 0x251 [0x6013620573914385,0x7013650273914385,0x8013650283914375]) [(c106,[0xe2cf2035c,0xf1cf2036b,0xf1cf2037a]),(c29,[0xa11ce4334f])]
def c356:=ck 10 0x3e0d000f13 (f 0x13650214934857) [(c310,[0x5c,0x6b]),(c284,[0xd10e3107a]),(c215,[0xfe21ed2038d,0xee22ed2038e])]
def c357:=ck 10 0x118805280f07 (g 0x23 [0x5014320568912763,0x7014320768912563,0x9014321256327689]) [(c120,[0xebf10070079]),(c6,[0xb000fe7f27a]),(c311,[0x4f,0xf1000006d]),(c284,[0x7c]),(c383,[0x8b]),(c33,[0x8c,0xe02000008e])]
def c223:=ck 10 0x3380d000f13 (g 0x251 [0x6013620586914375,0x7013720586914365,0x8013650286914375]) [(c136,[0x921100e4179]),(c10,[0xff2000e025c,0xf100ed1044f]),(c33,[0xf10000e026b,0xf1ed1048b]),(c99,[0xffe0407a,0xe2fdce2537c]),(c127,[0xe02000008e])]
def c286:=ck 11 0x50070068001e13 (g 0x251 [0x6013620589a14375,0x7013720589a14365,0x8013650289a14375]) [(c150,[0xf1000ed22179]),(c250,[0x88]),(c278,[0x5c,0x6b]),(c322,[0xffe0407a]),(c199,[0xefe05ed22189]),(c151,[0xf1000ed2037b]),(c222,[0x8a]),(c157,[0xf1ed20399]),(c143,[0xe0200ed1044f]),(c253,[0xf1000ed1047c]),(c356,[0x8b]),(c357,[0xf1ed1049a]),(c223,[0x8d,0xf10000008e]),(c49,[0xf1e11000009c,0xf1e02000009d])]
def c287:=ck 11 0x42250118001e13 (s 0x176 [(0,g 0x837 [0x1021650739a14358,0x4021350739a14856,0x9021370589a14356]),(2,f 0x139a0278514356),(3,g 0x807 [0x1021650739a14358,0x2012850739a14356,0xa0143702165358a9]),(4,f 0x139a0216534785),(8,f 0x139a0216514358)]) [(c151,[0x69,0xf1000ed2036c]),(c274,[0x5b,0xf100000079]),(c308,[0x6a]),(c195,[0x5c,0xf10000007a,0xf1000ed2035e,0xf1f10ed2037c]),(c253,[0x6b,0xf1000ed2036d]),(c200,[0xa00006d11189,0x9000050e319a]),(c49,[0xd0f40ed2038d,0xe0f30000009c,0xde140ed2038f,0xee130000009e]),(c88,[0xf10000008e,0xf10ed2039d])]
def c259:=ck 10 0x4b829000f13 (g 0x251 [0x6014390267513785,0x7014390276513785,0x8014390287513765]) [(c111,[0xcc3320f15b,0xdd1320f179]),(c33,[0xb1cc44e425c,0xb2dc24e427a,0x919c421645e,0x92ac221647c]),(c16,[0xf100e026b,0xed1044f]),(c127,[0xe11000008d,0xee13000008f])]
def c288:=ck 11 0x22d0308001e13 (g 0x471 [0x3017650213a37859,0x6017850213a34659,0x8017650213a34859]) [(c242,[0x69]),(c213,[0x5b,0xf100000079]),(c247,[0x6a]),(c279,[0x5c,0xf10000007a]),(c318,[0x6b]),(c219,[0xc111fe31089]),(c202,[0x5d,0xf10000007b]),(c222,[0x6c]),(c114,[0xf1000ed1044f]),(c323,[0xf10005e,0xf10f10007c]),(c356,[0xf10006d]),(c49,[0xffe31000009c,0xdfe33000009e]),(c259,[0x8e]),(c88,[0xff2ed2039d])]
def c224:=ck 10 0x6e803000e27 (f 0x13560214358769) [(c38,[0x78,0xf1ed2036c]),(c5,[0xb0d4130f16a,0x90a42222179]),(c116,[0xad131040088]),(c60,[0xe024d,0xf10ee1f45e]),(c33,[0xf1000006b,0xed2037c]),(c24,[0x7a,0xf1ed2036d]),(c68,[0xc020fe4f289,0xa111ce3248b])]
def c260:=ck 10 0xcb803000f07 (s 0x71 [(2,g 0x457 [0x1031791276534785,0x6031791276434785,0x8031791278434765]),(3,g 0x745 [0x6021791356434587,0x8021791358434567,0x9021491356734587]),(5,f 0x21430567913587),(6,f 0x21430657913587),(8,f 0x21430857913567)]) [(c38,[0xf100000005a,0xd2100000078]),(c10,[0x91db441415b,0x92eb2414179]),(c69,[0xb03d22e036a]),(c96,[0xe024d]),(c48,[0xf10000005c,0x7a]),(c6,[0xb0f1fe7f26b]),(c216,[0xd12ed2035e,0xe02ed2037c]),(c15,[0xa21ce3246d]),(c196,[0xe02ee2f38b])]
def c261:=ck 10 0xce803000e47 (s 0x71 [(2,g 0x451 [0x6034671278513597,0x8034871276513597,0x9034971276513587]),(3,g 0x647 [0x1021371658734795,0x3021471358736597,0x5021371458734795]),(6,f 0x21430658713597),(8,f 0x21430765813597),(9,f 0x21430765913587)]) [(c120,[0xf10000005b,0x79,0x88]),(c217,[0xe024d,0xf1ee1f46d]),(c65,[0xb1e3fe5f25c,0xb2f1fe5f27a,0xc1f1fe5f289,0x9103ce3245e,0x9211ce3247c,0xa111ce3248b])]
def c289:=ck 11 0x422d0018001e07 (s 0x76 [(1,f 0x21430659a13587),(2,g 0x380 [0x1012780659a14358,0x4012780659a13584,0x7013560859a12734]),(3,g 0x825 [0x13780659a12534,0x1013520659a14378,0x7013520659a12734]),(8,f 0x1356021430859a),(10,f 0x135602143587a9)]) [(c126,[0xf10000005a,0x78]),(c157,[0xf10000069]),(c214,[0xf10000005b,0x79]),(c248,[0xf1000006a]),(c184,[0xa2111ed30388]),(c355,[0xf100000e024d]),(c324,[0xf10000005c,0x7a]),(c357,[0xf1000006b]),(c200,[0x89]),(c171,[0xf10f1ed2036c]),(c280,[0xf1f10ed2035e,0xf1000ed2037c]),(c319,[0xf10f1ed2036d]),(c219,[0xa111ce3248b]),(c384,[0xee1f49a]),(c224,[0x9c,0xe020000009e]),(c260,[0x8e]),(c261,[0x9d])]
def c158:=ck 10 0x7e801000e93 (s 0x361 [(4,f 0x14650216858769),(5,f 0x14350216858769),(7,g 0x946 [0x1016580219534687,0x3014650216837859,0x5014580216534687]),(8,f 0x14380216558769),(9,g 0x746 [0x1016850217834659,0x3014650216837859,0x8014650216834859])]) [(c70,[0xe110000f15b]),(c1,[0xaa0432216a,0xfba31322188]),(c17,[0xe11ffee425c]),(c75,[0xc10ffe0706b,0xffe04089]),(c38,[0xe1f2ed2034e,0xed2037b,0xe1f2ed1044f,0xed1047c]),(c138,[0xe110ed2035d,0xe110ed1045e]),(c127,[0xd03000006c,0xf100000008a,0xd03f10006d,0xf100f10008b])]
def c225:=ck 11 0x3ad0008001e13 (s 0x3a0 [(1,f 0x1a650214358769),(4,g 0x1a0 [0x202a650314a58769,0x30214a03a6558769,0x60214a0316558769]),(6,f 0x13650214358769)]) [(c187,[0x69]),(c47,[0xdf2bb007415b]),(c9,[0x810a4132216a]),(c43,[0xd0f40000f179]),(c11,[0x8202100e4188]),(c31,[0xfe0effe8f25c]),(c113,[0x6b]),(c313,[0xf10000007a]),(c87,[0xffe04089]),(c220,[0xf1000ed2034e,0xf1000ed1044f]),(c202,[0x5d,0xf10005e]),(c223,[0x6c,0xf10006d]),(c258,[0xf10000007b,0xf10f10007c]),(c49,[0xd0f40ed2038a,0xd0f40ed1048b]),(c224,[0xf1f10000099,0xf1f1f10009a]),(c158,[0x9e])]
def c226:=ck 11 0x432d0008001c33 (s 0x371 [(4,g 0x51 [0x2059a61256714785,0x802178059a614765,0x902176056a914785]),(6,s 0x587 [(0,g 0x2a6 [0x14360859a12657,0x101436026581759a,0x9014360265812957]),(6,f 0x143602175586a9),(9,f 0x14360217556a98)]),(8,g 0xa46 [0x101a950217634658,0x301465021763859a,0x9014650217634958])]) [(c44,[0xe11f1000f16a,0xd0300000f179,0xf188,0xf1f1000f197]),(c87,[0xe11fffee526b,0xd030ffee427a,0xffee4289,0xf1fffee5298]),(c126,[0xf1000ed2034e,0xf10ed2035d,0xf1000ed1044f,0xf10ed1045e]),(c49,[0xf1d21000006c,0xf10000007b,0xd0f40000008a,0xffe310000099,0xf1d21f10006d,0xf10f10007c,0xd0f40f10008b,0xffe31f10009a]),(c158,[0xee310000008e,0xe020000009e])]
def c262:=ck 11 0x46270008001e13 (s 0x391 [(4,g 0x251 [0x60149a0267515879,0x70149a0276515879,0x80149a0287515679]),(7,g 0x745 [0x1017650219a34587,0x6014650219a34587,0x8014850219a34567]),(10,g 0x527 [0x10143a0276515879,0x60143a0278512679,0x80143a0276512879])]) [(c73,[0xa93142215b,0xba11422179]),(c47,[0xf1000000f16a]),(c20,[0xe29c11422188]),(c141,[0x5c,0xf10000007a]),(c28,[0xf100ffee426b]),(c76,[0xedf1ffe81089]),(c171,[0xf1000ed2034e,0xf1000ed1044f]),(c203,[0x5d,0xf10000007b,0xf10005e,0xf10f10007c]),(c151,[0xf1000ed2036c,0xf1000ed1046d]),(c259,[0x8a,0xf10008b]),(c260,[0xed20399,0xed1049a]),(c158,[0xfe210000009c,0xd0210000009e])]
def c263:=ck 11 0xe2d0008001e13 (s 0x361 [(4,g 0x81 [0x20597a1285614678,0x7021670597a14658,0xa021651467858a79]),(5,g 0x528 [0x1014350287a15976,0x3014320597a12876,0x9014350287a12976]),(7,g 0x512 [0x4016520587a34597,0x8016520597a14378,0x9016520587a14379])]) [(c54,[0x8111200e415b,0x8120200e4179,0x8210200e4188]),(c175,[0x6a]),(c124,[0xf1ffe0405c,0xffe0407a,0xffe04089]),(c95,[0xffd0ffe8f26b]),(c256,[0xf1000ed2034e,0xf1000ed1044f]),(c88,[0x5d,0xf10000007b,0xf10000008a,0xf10005e,0xf10f10007c,0xf10f10008b]),(c222,[0x6c,0xf10006d]),(c261,[0xe020000099,0xe02f10009a])]
def c264:=ck 11 0x4a2d0008001c53 (g 0x361 [0x40146502167587a9,0x50143502167587a9,0x70143702165587a9]) [(c53,[0xf15b,0xf10000f179]),(c37,[0xf10000f188,0xff2000f197]),(c281,[0x5c,0xf10000007a]),(c124,[0xffee4289,0xe0ffee6298]),(c157,[0xf1000ed2034e,0xf1ed2036c,0xf1000ed1044f,0xf1ed1046d]),(c204,[0x5d,0xf10000007b,0xf10005e,0xf10f10007c]),(c88,[0xf10ed2038a,0xff2ed20399,0xf10ed1048b,0xff2ed1049a])]
def c290:=ck 12 0x28109a00040003c13 (s 0x7b0 [(6,g 0x381 [0x4014850218756ba9,0x5014350218756ba9,0x7014370218556ba9]),(8,g 0x361 [0x4014650216758ba9,0x5014350216758ba9,0x7014370216558ba9]),(10,g 0x361 [0x40146502167587a9,0x50143502167587a9,0x70143702165587a9])]) [(c243,[0x69]),(c245,[0x5b,0xf100000079]),(c275,[0x6a]),(c101,[0xf10000000f188]),(c276,[0x97]),(c314,[0x5c,0xf10000007a]),(c352,[0x6b]),(c353,[0xffe04089]),(c201,[0xeffffffe9f298]),(c285,[0xe02000ed2034e,0xe02000ed1044f]),(c221,[0x5d,0xf10000007b,0xf10005e,0xf10f10007c]),(c286,[0x6c,0xf10006d]),(c287,[0x8a,0xf10008b]),(c288,[0x99,0xf10009a]),(c289,[0xed203a8,0xed104a9]),(c225,[0x9c,0xe020000009e]),(c226,[0xab,0xe02000000ad]),(c262,[0x8e]),(c263,[0x9d]),(c264,[0xac])]
def c144:=ck 9 0x34ce001cf (g 0x132 [0x4014530236407658,0x5015430236407658,0x6016430235407658]) [(c12,[0xf1c211004c,0xd111005b,0xf1b211104d,0xc111105c])]
def c325:=ck 9 0x2346493a3 (g 0x81 [0x2061281354823476,0x4023540621813476,0x6021681354823476]) [(c8,[0xee31004b,0xf1fed1055f])]
def c358:=ck 10 0x148043122723 (g 0x140 [0x2023540678913426,0x5021340678915326,0x6021340678923546]) [(c115,[0xfd31003c,0xee31004b,0xe020ed1045e,0xe02fed1055f]),(c17,[0xe200000f179,0xe20000ff27a]),(c133,[0xf1a1ee3336c,0xddd3338a]),(c144,[0xbee3337b]),(c178,[0xa0f10066d,0xf100f10008b,0xaff20066e,0xf10ff20008c]),(c325,[0x7c,0xf100007d])]
def c89:=ck 9 0xa04ec3187 (g 0x461 [0x2012780245314367,0x5012780265314367,0x7014530217826347]) [(c0,[0xea2f1513d,0xda3f1514c,0xea2e1523e,0xda3e1524d]),(c19,[0xd2ecf4046d,0xc2ecf4056e]),(c125,[0xdfe33e117c,0xeee33e117d])]
def c159:=ck 9 0x6066c3147 (s 0x142 [(0,g 0x74 [0x1016270245334768,0x3026172453734768,0x6027160354724386]),(3,f 0x16270245313867),(5,f 0x16720351724386),(6,f 0x17620342735468),(7,f 0x16270245334768)]) [(c8,[0xd1d23e113d,0xc1d33e114c,0xd1d23e023e,0xc1d33e024d,0xd2ee3e046d,0xc2ee3e056e]),(c109,[0xc0c40045e,0xcfc40055f])]
def c145:=ck 10 0x120053306227 (s 0x41 [(2,g 0x156 [0x2034261452735698,0x3038961265413427,0x7034261275435698]),(5,g 0x257 [0x1026150389614357,0x3021430571623896,0x6021430571635698]),(6,g 0x157 [0x2027531452634698,0x3021431389626457,0x6021432645735698])]) [(c27,[0xf1edb35113d,0xf1ddc35114c,0xf1edb35023e,0xf1ddc35024d]),(c17,[0xe1179,0xe027a]),(c133,[0xf10ddd3336c]),(c60,[0xc11e3fe045e,0xb11e3fe055f]),(c178,[0x6d,0xf100006e]),(c196,[0xcff3f4008b,0xce03f4008c]),(c89,[0xfa0000077f]),(c159,[0xf10000008e])]
def c359:=ck 10 0x10073306323 (s 0x34 [(1,f 0x27160453912683),(2,f 0x17260453912386),(5,g 0x465 [0x1012650271406839,0x2017240216506839,0x8012650271604839]),(6,g 0x180 [0x2026380453916827,0x3021680453913627,0x7021680453926387]),(8,f 0x12680271604539)]) [(c96,[0xf1cf2f4003c,0xf1ce3f4004b,0xc03fe045e,0xcf3fe055f]),(c70,[0xfffc007f12e,0xfffb007f22f]),(c103,[0xc1c21d5113d,0xb1c22d5114c,0xc1c21d5023e,0xb1c22d5024d]),(c144,[0xbee3336c]),(c325,[0xf10006d,0xff20006e]),(c159,[0xfa0000077f,0xb0000ff78e])]
def c360:=ck 10 0x148043306323 (s 0x130 [(2,g 0x413 [0x5026130678915327,0x6027130678923546,0x7026130678923547]),(4,g 0x237 [0x1026130678914537,0x5021730678914526,0x6021630678914537]),(5,g 0x237 [0x1026130678915437,0x4021730678915426,0x6021630678915437]),(6,g 0x413 [0x2024530678913627,0x5021530678913627,0x7027890312635476]),(7,g 0x412 [0x3024530678913726,0x5027890342615376,0x6024530678926437])]) [(c133,[0xdd3302d,0xde3203c,0xee2204b,0xf1a1ee3336c,0xf1a1ee3246d,0xf1a1ee2256e]),(c93,[0xf100dc3312e,0xf100dd3213d,0xf100ed2214c,0xf100cc3322f,0xf100cd3223e,0xf100dd2224d,0xf10ddd3335d,0xf10ddd3245e,0xf10ddd2255f]),(c159,[0xfa0000077b,0xf10000008a,0xfa0f10077c,0xf10f10008b,0xfaff20077d,0xf1ff20008c])]
def c160:=ck 10 0xd0043306323 (s 0x384 [(5,g 0x461 [0x12790268414587,0x2012790248614587,0x5014860217926587]),(6,g 0x651 [0x12790263515487,0x2012790253615487,0x4015360217926487]),(7,g 0x641 [0x12790268414537,0x2012790248614537,0x5014860217926537])]) [(c61,[0xcc23302d,0xcc33203c,0xcd32204b,0xf10ddd3335d,0xf10ddd3245e,0xf10ddd2255f]),(c62,[0xff20be3312e,0xff20bf3213d,0xff20cf2214c,0xff20bd3322f,0xff20be3223e,0xff20ce2224d]),(c144,[0xbee3336c,0xbee3246d,0xbee2256e]),(c89,[0x900000077b,0xfa0000078a,0x900f10077c,0xfa0f10078b,0x90ff20077d,0xfaff20078c])]
def c406:=ck 11 0x50400418c0c623 (s 0x371 [(2,g 0x140 [0x2023540689a13426,0x5021340689a15326,0x6021340689a23546]),(4,g 0x150 [0x2027450689a13526,0x4021350689a14726,0x6021350689a26547]),(5,g 0x140 [0x2027540689a13426,0x5021340689a15726,0x6021340689a26457])]) [(c134,[0xcc23302d,0xcc33203c,0xcd32204b,0xe020ddd3335d,0xe020ddd3245e,0xe020ddd2255f]),(c190,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c172,[0xeffc0008f188,0xeffb0008f289]),(c358,[0x6c,0xf10006d,0xff20006e]),(c145,[0xa0000067b,0xf10000000099,0xa0f10067c,0xf1000f10009a,0xaff20067d,0xf100ff20009b]),(c359,[0x8a,0xf10008b,0xff20008c]),(c360,[0x7f,0xf10c000ff69d]),(c160,[0x8e])]
def c161:=ck 9 0x20e782547 (g 0x42 [0x5014350382712467,0x6012760341724538,0x7014531246727438]) [(c0,[0xe1e3e1f24d,0xeed2056e]),(c125,[0xdfedd4627e])]
def c66:=ck 10 0x4806390a227 (s 0x41 [(2,f 0x34161267824539),(5,f 0x29350341612678),(6,g 0x124 [0x16431267824539,0x8024531287626439,0x9024531267816439])]) [(c14,[0xc1111f1f13d,0xb1112f1f14c,0xc103df1f45e,0xb103df1f55f]),(c71,[0xe02f1e1f23e,0xe02e2e1f24d]),(c144,[0xf1cc2d3336c,0xddd3337b]),(c161,[0x920000506d,0xf10000007c,0x92f100506e,0xf1f100007d]),(c89,[0xaa0004178e,0xffa0000088f])]
def c385:=ck 11 0x4240041a40c623 (s 0x371 [(4,s 0x156 [(0,f 0x21350629a45687),(2,f 0x13520629a45687),(4,g 0x7a4 [0x135602687129a4,0x8013560214a268a9,0x9013560214a26879])]),(5,s 0x146 [(0,f 0x21340629a45786),(2,f 0x13420629a45786),(5,g 0x7a5 [0x134602687129a5,0x8013460215a268a9,0x9013460215a26879])]),(8,s 0x140 [(2,g 0x64 [0x1013420629a35468,0x8024380629a13546,0xa029a61342635468]),(5,f 0x21340629a15386),(6,f 0x21340629a35468)])]) [(c41,[0xee220dd3302d,0xee220de3203c,0xee220ee2204b,0xf1f1c1c3312e,0xf1f1c1d3213d,0xf1f1c2d2214c,0xee130bd3322f,0xee130be3223e,0xee130ce2224d,0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c66,[0xe11c0004f16c,0xd12c000ff67b,0xf10000e028a,0xf1000000099,0xe11c0f14f16d,0xd12c0f1ff67c,0xf100f1e028b,0xf100f10009a,0xe11cff24f16e,0xd12cff2ff67d,0xf10ff2e028c,0xf10ff20009b]),(c160,[0x8e,0xff29d,0xf1b0004108f,0xe11c0004f19e])]
def c58:=ck 10 0xe0d300034f (s 0x51 [(2,g 0x175 [0x12540385934675,0x2038540725934675,0x6038570435912546]),(7,f 0x21540385934675),(8,f 0x21540346708359)]) [(c7,[0xee2c402004c,0xee2b402104d]),(c15,[0xd10f305b,0xc100305c]),(c86,[0xef3f1000079,0xef3f10f107a]),(c4,[0xd1eddd6256e]),(c144,[0x7e]),(c1,[0x8d]),(c26,[0x7f])]
def c128:=ck 9 0xa04ec5147 (g 0x41 [0x2034271267814536,0x5021430536716278,0x7021431627835476]) [(c25,[0xe02f1f13d,0xd03f1f14c,0xf1df1f46d,0xe1df1f56e]),(c72,[0xd1110f103e,0xc1120f104d]),(c42,[0xddd3337b]),(c218,[0xeee24f107c,0xdfe24f107d])]
def c77:=ck 10 0x1804bc02723 (s 0x140 [(2,g 0x264 [0x1021340682935467,0x7027340682913546,0x9028690431635467]),(5,f 0x21340682915376),(6,f 0x21340682935467)]) [(c135,[0x3c,0x4b]),(c30,[0xfe0b4d3223e,0xfe0b5d2224d]),(c17,[0xf10000ff26b]),(c1,[0xbdf3337b]),(c61,[0xf10ccf3338a]),(c15,[0xf100ed1045e,0xf10fed1055f]),(c24,[0xc0df5f4f17c,0xb0d05f4f17d]),(c107,[0xf10f1e028b,0xf1ff2e028c]),(c128,[0xf1000e118e])]
def c78:=ck 10 0x1004fc06323 (s 0x490 [(2,f 0x16820453612437),(3,f 0x16820453612937),(5,g 0x29 [0x4016820635912437,0x6016820435912637,0x8017340216806359])]) [(c136,[0x3c,0x4b]),(c16,[0xffcf4f4f13d,0xffce5f4f14c]),(c70,[0xfffb007f22f]),(c22,[0xcf1d1e7f23e,0xbf1d2e7f24d]),(c26,[0xff2ced3338a]),(c48,[0xecff5f4f17c,0xece05f4f17d]),(c99,[0xf1e028b,0xff2e028c]),(c75,[0x72c0005067f]),(c89,[0xb1000ff68e])]
def c79:=ck 10 0x4804790a307 (s 0x41 [(2,f 0x34291267814536),(5,g 0x210 [0x4016350342912678,0x8014350362912876,0x9014350361912678]),(9,f 0x29431267814536)]) [(c17,[0xc00040069]),(c3,[0xffe04f1f13d,0xffd05f1f14c]),(c116,[0xd1110f103e,0xc1120f104d]),(c1,[0xddd3337b]),(c48,[0xfcfe5d4116d,0xfdee5d4116e]),(c24,[0xc0ee5d4117c,0xb0fe5d4117d]),(c68,[0xd111f1ff28b,0xc111f2ff28c]),(c128,[0x8e]),(c89,[0xf1a0000068f])]
def c397:=ck 9 0xe047831a3 (s 0x31 [(2,g 0x403 [0x5031760532812786,0x6032781286713546,0x8031761278623548]),(4,g 0x52 [0x3031760452812786,0x6045281278613567,0x8045861287613527]),(5,g 0x42 [0x3031760542812786,0x6054281278613467,0x8054861287613427]),(6,g 0x403 [0x2036781245316827,0x5021350367816827,0x8027131287635486]),(8,g 0x142 [0x5028761342715386,0x6027861346724538,0x7027861347624538])]) [(c42,[0xe11dd3302d,0xe11de3203c,0xe11ee2204b,0xe02dc3312e,0xe02dd3213d,0xe02ed2214c,0xcc3322f,0xcd3223e,0xdd2224d,0xddd3335d,0xe2bee3336c,0xf1ced3337b,0xddd3245e,0xe2bee3246d,0xf1ced3247c,0xddd2255f,0xe2bee2256e,0xf1ced2257d])]
def c146:=ck 10 0x58043a06323 (s 0x134 [(0,g 0x836 [0x21760872914536,0x5021630672914587,0x7021630672914537]),(2,g 0x837 [0x2016720682914537,0x5017290237614586,0x6016320672914537]),(5,g 0x465 [0x16720412915687,0x7014720612915687,0x8017290215614876]),(6,g 0x930 [0x2014530217623687,0x5017630278612954,0x6014530217627869]),(7,g 0x932 [0x14530237612786,0x5014590237612786,0x7016720687912354])]) [(c1,[0xf1b1c23302d,0xf1b1c33203c,0xf1b1d32204b,0xf190c33322f,0xf190c43223e,0xf190d42224d,0xddd3335d,0xbdf3336c,0xddd3245e,0xbdf3246d,0xddd2255f,0xbdf2256e]),(c173,[0x8b2223312e,0x8b2233213d,0x8b2332214c]),(c75,[0x72c0005067b,0xe110000008a,0x72c0f15067c,0xe110f10008b,0x72cff25067d,0xe11ff20008c]),(c397,[0x8f])]
def c291:=ck 10 0x70043c062a3 (s 0x371 [(4,g 0x152 [0x29680531625478,0x4013520692814786,0x6013520692845687]),(5,g 0x142 [0x29680431624578,0x5013420692815786,0x6013420692845786]),(8,g 0x142 [0x29680431624538,0x5013420692815386,0x6013420692835468])]) [(c240,[0x2d,0x3c,0x4b]),(c26,[0xee22dc3312e,0xee22dd3213d,0xee22ed2214c,0xcc3322f,0xcd3223e,0xdd2224d,0xddd3335d,0xef3ced3337b,0xddd3245e,0xef3ced3247c,0xddd2255f,0xef3ced2257d]),(c128,[0xe2000e116c,0xf10000e028a,0xe20f1e116d,0xf100f1e028b,0xe2ff2e116e,0xf10ff2e028c]),(c397,[0x8e])]
def c59:=ck 11 0x2c0041e00c623 (s 0x371 [(4,s 0xa40 [(2,f 0x16920478612453),(5,f 0x16920478612a53),(7,g 0x2a0 [0x1013540687a1692a,0x7013540612a27869,0x9013540612a687a9])]),(5,s 0xa50 [(2,f 0x16920578612543),(4,f 0x16920578612a43),(7,g 0x2a0 [0x1013450687a1692a,0x7013450612a27869,0x9013450612a687a9])]),(8,s 0x140 [(2,g 0x264 [0x1021340692a35468,0x8028340692a13546,0xa0296a0431635468]),(5,f 0x21340692a15386),(6,f 0x21340692a35468)])]) [(c11,[0x2d,0x3c,0x4b]),(c56,[0xdfe24dc3312e,0xdfe24dd3213d,0xdfe24ed2214c]),(c44,[0xfe0fb008f22f,0xfe0fb008f23e,0xfe0fb008f24d]),(c172,[0xfefb0008f27a]),(c58,[0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c77,[0x6c,0xf10006d,0xff20006e]),(c78,[0x7b,0xf10007c,0xff20007d]),(c79,[0xf10000e028a,0xf100f1e028b,0xf10ff2e028c]),(c87,[0xf10000e0299,0xf100f1e029a,0xf10ff2e029b]),(c146,[0x8e]),(c160,[0xf1000ff29d]),(c291,[0x9e])]
def c227:=ck 10 0x1080c300874f (f 0x13540218903467) [(c142,[0xd11f205b]),(c309,[0xf104d]),(c3,[0xc100305c]),(c97,[0xe11000007c]),(c60,[0x912c221306e]),(c86,[0xef3f100007d]),(c14,[0xa11102f208c]),(c23,[0x920211f207e]),(c111,[0x8d]),(c10,[0xfc211f207f])]
def c228:=ck 10 0x80d301834f (g 0x51 [0x2034670451912538,0x7021540381934675,0x9021540346718359]) [(c7,[0xee2c402004c]),(c29,[0xfd22f10f15b]),(c14,[0xf104d,0xa11100f408c]),(c10,[0xc100305c,0xa11c104308d]),(c96,[0xf1bd221306e]),(c105,[0x7e]),(c16,[0xd2bd115207f])]
def c129:=ck 10 0x1180c700034f (g 0x132 [0x4014530236407689,0x5015430236407689,0x6016430235407689]) [(c154,[0x4c,0xf104d]),(c142,[0xd11f205b,0xc110205c]),(c105,[0x79,0xf107a]),(c133,[0x6e]),(c144,[0x7d]),(c61,[0xf10ff20008c])]
def c292:=ck 10 0xc80d300034f (g 0x132 [0x4014530238704679,0x5015430238704679,0x8018790235403467]) [(c103,[0x4c,0xf104d]),(c10,[0xb210f305b,0xfc211f2079,0xa2100305c,0xfb2110207a]),(c4,[0xd1eddd6256e]),(c62,[0xe02ff20008c])]
def c265:=ck 11 0x50200c9800064f (s 0x51 [(2,g 0x175 [0x12540389a34675,0x20389a0435725467,0x60389a0435712546]),(7,f 0x21540389a34675),(10,f 0x21540346735a98)]) [(c277,[0x4c,0xf104d]),(c143,[0xd10f305b,0xc100305c]),(c227,[0x79,0xf107a]),(c228,[0x88,0xf1089]),(c94,[0x8b]),(c134,[0x6e]),(c58,[0x8c]),(c41,[0x9b]),(c129,[0x7e]),(c85,[0x8d]),(c73,[0x9c]),(c56,[0x7f]),(c292,[0x8e])]
def c80:=ck 10 0x61d3000367 (s 0x132 [(4,g 0x843 [0x1018530234607459,0x6014320354706859,0x7014320354607859]),(5,f 0x15460234703859),(8,f 0x18530234607459)]) [(c29,[0x3d,0xf103e]),(c63,[0x4c,0xf104d]),(c106,[0xe11000079,0xe110f107a]),(c144,[0xe2ff200007e,0xd2ff300007f])]
def c147:=ck 9 0x20cf42587 (g 0x51 [0x2035281263415467,0x4021430462815367,0x8021431536726458]) [(c0,[0xf1b21e224d,0xf1df1f47c]),(c125,[0xa2b20f446e,0xdfedd4627f]),(c123,[0xb1000407d])]
def c179:=ck 10 0x1082cb002723 (g 0x81 [0x2061891284335467,0x4021340618935467,0x6021891348635467]) [(c137,[0x4b]),(c16,[0xe2ad1043179]),(c14,[0xcf13b31023e]),(c176,[0xeff4004d]),(c178,[0xa0f10066b]),(c24,[0xc0df5f4f17a,0xd1eeee5f68e]),(c105,[0xddd3338a]),(c147,[0xddd2258c]),(c48,[0x9cc104377f])]
def c229:=ck 10 0x1864b002723 (g 0x150 [0x2025490531634867,0x4021350614934867,0x6021350654934867]) [(c21,[0xe0b051ff34b]),(c30,[0xfe0b4d3223e]),(c310,[0xf104d]),(c325,[0x6b]),(c161,[0xe930004117a]),(c10,[0xf10fed1055f]),(c48,[0xdfeee5f68e])]
def c230:=ck 10 0x1180c7004b07 (g 0x51 [0x2036891253415467,0x4021430468915367,0x9021431536745986]) [(c6,[0xc2adf155179]),(c311,[0xf104d]),(c3,[0xf10b10f325c]),(c147,[0x7a]),(c10,[0xf1ee1f48b]),(c178,[0xf10ddd3336e]),(c161,[0xf1ddd3337d]),(c107,[0xf1ddd1358c]),(c198,[0x8e])]
def c40:=ck 10 0x15804700a307 (s 0x231 [(4,f 0x16890245313678),(5,f 0x16890254313678),(6,g 0x746 [0x3018620378913546,0x5016430268913578,0x8016430268913548])]) [(c17,[0xa200040069]),(c10,[0x91ea251513d,0x91da351514c]),(c48,[0xf103e,0xf104d]),(c89,[0x6b]),(c33,[0x91ac106366d,0x91ac006466e]),(c5,[0xc2ddce5547c,0xb2ddce5557d]),(c198,[0xa9b2433338b,0xa9b2432438c])]
def c266:=ck 11 0x50600458004e23 (s 0x140 [(2,g 0x264 [0x1021340689a35467,0x7027340689a13546,0x80289a0431635467]),(5,f 0x21340689a15376),(6,f 0x21340689a35467)]) [(c167,[0x3c,0x4b]),(c32,[0xef3c0004f188]),(c278,[0xf103e,0xf104d]),(c358,[0x6b]),(c66,[0xd12c0004f17a]),(c77,[0x89]),(c36,[0xf1bac115537b]),(c80,[0xa11b2e3338a]),(c129,[0xddd33399]),(c143,[0xe0200ed1045e,0xe020fed1055f]),(c179,[0x7c,0xf100007d]),(c229,[0x8b,0xf100008c]),(c230,[0xddd3249a,0xddd2259b]),(c40,[0x8bb0006578e]),(c79,[0x9021000e519d])]
def c267:=ck 10 0x1007f006323 (g 0x240 [0x1014360453916837,0x3012360453916837,0x5016340683912537]) [(c18,[0x9f2f30f503c,0x9f2e40f504b,0x910f30e513d,0x910e40e514c]),(c70,[0xfffb007f22f]),(c251,[0xf103e,0xf104d]),(c144,[0xbb2f3337a])]
def c361:=ck 10 0x1002cf006323 (g 0x250 [0x1015360548916437,0x3012360548916437,0x4016350648912437]) [(c14,[0x9f2200f504b,0xcf13be1523e]),(c27,[0xba215214c,0xf1ee1c5022f]),(c15,[0xee3df1e5179,0xfb20dd2538a]),(c381,[0xf104d]),(c48,[0xecff5f4f17a,0xfacb424338c]),(c57,[0xbfb2e2277f,0xecf20ff78e])]
def c293:=ck 10 0x1064f006323 (g 0x130 [0x2023490371635486,0x4021490371635486,0x5021630684915437]) [(c136,[0xee2204b]),(c69,[0xff2c00e063d]),(c21,[0xf10eed1064c]),(c103,[0xc1d21c5022f]),(c22,[0xcf1d1e7f23e]),(c348,[0xf104d]),(c161,[0xa10f1e527a]),(c216,[0xcffed5067f]),(c57,[0xecf30ff68e])]
def c294:=ck 10 0x1101c7006307 (g 0x51 [0x2036891254615347,0x4021530468916347,0x9021531634745986]) [(c27,[0xbaf35314c]),(c117,[0xf103e]),(c176,[0xf104d]),(c48,[0xedfe5d4117a]),(c5,[0xddd3248b]),(c161,[0xd1ddd3537d]),(c99,[0xddd1358c]),(c33,[0x92ac105367f]),(c147,[0xd11ddd2538e])]
def c34:=ck 10 0xd004f006323 (s 0x130 [(2,g 0x475 [0x1023790341635786,0x8023790348616357,0x9023490371635786]),(4,f 0x21630687914537),(5,f 0x21630687915437)]) [(c110,[0x3c,0x4b]),(c21,[0xf1e1dd1063d,0xf1d1ed1064c]),(c62,[0xff20bd3322f]),(c74,[0xfeff503e,0xefff504d]),(c89,[0x900000077a]),(c57,[0xbfb2e2277c,0xbeb2e3277d]),(c147,[0xd10ddd1648b,0xc10ddd1658c])]
def c162:=ck 10 0x110047306307 (g 0x471 [0x2012430268914536,0x3012730268914536,0x5016890214326357]) [(c117,[0x3d,0x4c,0xf103e,0xf104d]),(c93,[0xf10ddd3336c]),(c194,[0x6d,0xf100006e]),(c57,[0xe1f200007c,0xe1fc00068b,0xd10200007d,0xd10c00068c]),(c89,[0x7f,0xa0000068e])]
def c326:=ck 11 0x5040047800c623 (s 0x240 [(1,f 0x16340689a14537),(3,g 0x354 [0x2016340689a12537,0x6012340689a16537,0x7012340689a16357]),(5,f 0x16340689a12537)]) [(c341,[0x3c,0x4b]),(c191,[0xe020fdd1063d,0xe020eed1064c]),(c67,[0xef3c000e0688]),(c190,[0xf102f]),(c312,[0xf103e,0xf104d]),(c66,[0xd12c000ff67a]),(c78,[0x89]),(c267,[0x8a]),(c58,[0xea22c2d33399]),(c361,[0x7c,0xf100007d]),(c293,[0x8b,0xf100008c]),(c294,[0xddd3249a,0xddd2259b]),(c141,[0xf1bac114277f]),(c34,[0x8e]),(c162,[0xf1b1000ff69d])]
def c180:=ck 10 0x484e300a227 (g 0x231 [0x4018760245313946,0x5018760254313946,0x9018760294313546]) [(c3,[0xffb051e214c,0xc111e2188]),(c71,[0xe02f1e1f23e]),(c68,[0xf104d,0xd11100f1089]),(c196,[0xbff4f4006b]),(c15,[0xfa30dd2536c]),(c105,[0xddd3337b]),(c6,[0x92d0ce5547c]),(c48,[0xf9cb504356e,0xacb104378e]),(c147,[0xddd2437d,0xd00ddd2738f])]
def c108:=ck 10 0x30053306307 (g 0x471 [0x2012690245314386,0x3014530216926837,0x5012690275314386]) [(c21,[0x3d,0x4c,0xf103e,0xf104d]),(c61,[0xf10ddd3336c]),(c105,[0xf192ee3245e,0xf192ee2255f]),(c140,[0x6d,0xf100006e]),(c57,[0xe1ec10068b,0xd1ec20068c]),(c89,[0xf10000007f]),(c159,[0x8e])]
def c231:=ck 10 0x150057006323 (g 0x240 [0x1016890453614387,0x3016890453612387,0x5017860438912536]) [(c30,[0x3c,0x4b,0xe020000f13d,0xe020000f14c]),(c62,[0xe02bb23322f]),(c215,[0xf103e,0xf104d]),(c17,[0xe2b0004f27a]),(c48,[0x8cc114286d,0xfacb114288b,0x8cc024286e,0xfacb024288c])]
def c130:=ck 11 0x4240053800c623 (s 0x240 [(1,f 0x17860439a14536),(3,g 0x102 [0x4017860239a14536,0x701687023540639a,0xa01786023541639a]),(5,f 0x17860439a12536)]) [(c118,[0x3c,0x4b]),(c274,[0x3d,0x4c]),(c28,[0xd03c0004f188]),(c41,[0xee130bd3322f]),(c195,[0xf103e,0xf104d]),(c145,[0xa0000067a]),(c79,[0xf10000e0289]),(c36,[0xf1aac116536c]),(c179,[0xf10006d,0xff20006e]),(c361,[0xf10007c,0xff20007d]),(c180,[0xf100f10009a,0xf10ff20009b]),(c34,[0x8e]),(c108,[0xf1b1000ff69d]),(c231,[0x8f]),(c77,[0x9f22000f509e])]
def c50:=ck 10 0x7806300a287 (s 0x231 [(4,f 0x16780245313968),(5,f 0x16780254313968),(9,g 0x473 [0x5016730296813578,0x6018730296813546,0x8016730296813548])]) [(c10,[0xc1bd23e713d,0xb1bd33e714c]),(c216,[0xf103e,0xf104d]),(c159,[0x6b]),(c75,[0x89]),(c1,[0x910c4d3336c]),(c6,[0x91c0ce5745e,0x91cfce5755f]),(c33,[0xc1dfed4086d,0xb1d0ed4086e]),(c111,[0xddd3247c,0xddd2257d])]
def c268:=ck 11 0x2c0071800c623 (s 0x240 [(1,f 0x17860453a14396),(3,f 0x17860453a12396),(5,g 0x104 [0x2017860253a14396,0x7016870693a12534,0xa01786125341693a])]) [(c169,[0x3c,0x4b]),(c47,[0xdf2ba007512e]),(c213,[0x3d,0x4c]),(c44,[0xfe0fb008f22f]),(c279,[0xf103e,0xf104d]),(c359,[0x7a]),(c66,[0xf10000e0289]),(c80,[0x912b2e3336c]),(c267,[0x7b]),(c228,[0xf100ddd3245e,0xf100ddd2255f]),(c229,[0xf10006d,0xff20006e]),(c293,[0xf10007c,0xff20007d]),(c50,[0x9ba0006578e]),(c108,[0xf1b0000ff79d]),(c78,[0x9f22000f509e])]
def c45:=ck 10 0x4804ba0a307 (s 0x392 [(4,f 0x16720354912378),(5,f 0x16720345912378),(7,g 0x461 [0x3018720367912354,0x5018790214323567,0x7018720347912354])]) [(c23,[0xc0004f1f13d,0xb0005f1f14c]),(c120,[0xf9f1007103e,0xf9f1007104d]),(c147,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c65,[0xd111f1ff28b,0xc111f2ff28c]),(c89,[0xaa0004178d,0xeaa0006178f])]
def c269:=ck 11 0x43200518014427 (s 0x231 [(4,f 0x187602453139a6),(5,f 0x187602543139a6),(9,g 0x473 [0x501673029a613578,0x601873029a613546,0x801673029a613548])]) [(c214,[0xf1000dd3033d,0xf1000ed2034c]),(c31,[0xf188]),(c280,[0xf103e,0xf104d]),(c145,[0x6b]),(c87,[0xe0289]),(c66,[0x98]),(c58,[0xe914c2d3336c]),(c129,[0xf100ddd3337b]),(c227,[0xf1ddd3245e,0xf1ddd2255f]),(c294,[0xf100ddd3336d,0xf100ddd2436e]),(c230,[0xf100ddd3337c,0xf100ddd2437d]),(c180,[0x9a,0xf100009b]),(c40,[0xe9ba0008578e]),(c45,[0x8211000f508f]),(c50,[0xe020000009e])]
def c327:=ck 11 0x4660041800c623 (s 0x230 [(1,g 0x483 [0x5016830679a13587,0x6017830679a13546,0x7016830679a13547]),(4,g 0x854 [0x3016830679a12487,0x6016530679a12487,0x7017530679a12486]),(5,g 0x845 [0x3016830679a12587,0x6016430679a12587,0x7017430679a12586])]) [(c36,[0x2d,0x3c,0x4b,0xf1aac116536c,0xf1aac106546d,0xf1aac006556e]),(c73,[0xa92133312e,0xa92143213d,0xa92242214c,0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c141,[0xf102f,0xf103e,0xf104d,0xf1bac114277b,0xf1bac104377c,0xf1bac004477d]),(c360,[0x7a]),(c146,[0x89,0xa9b0006579e]),(c50,[0x9ba0006578a,0xe1100000099,0x9ba0f16578b,0xe110f10009a,0x9baff26578c,0xe11ff20009b])]
def c100:=ck 11 0xec0041800c623 (s 0x230 [(1,g 0x486 [0x3017830697a13546,0x5016430697a13587,0x7016430697a13547]),(4,g 0x856 [0x3017830697a12456,0x4016530697a12487,0x7016530697a12457]),(5,g 0x846 [0x3017830697a12546,0x5016430697a12587,0x7016430697a12547])]) [(c37,[0x2d,0x3c,0x4b]),(c54,[0x8111100e512e,0x8111100e513d,0x8111100e514c]),(c124,[0xf1ffef502f,0xf1feff503e,0xf1efff504d]),(c160,[0x7a,0x89]),(c85,[0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c80,[0x912b2e3336c,0x912b2e3246d,0x912b2e2256e]),(c34,[0x7b,0x8a,0xf10007c,0xf10008b,0xff20007d,0xff20008c]),(c45,[0x9102000f5099,0x91020f1f509a,0x9102ff2f509b])]
def c328:=ck 11 0x4ac0041800c463 (s 0x230 [(1,g 0x41 [0x50341605317687a9,0x60341713546687a9,0x70341613547687a9]),(4,g 0x51 [0x40351604217687a9,0x60351712456687a9,0x70351612457687a9]),(5,g 0x41 [0x50341605217687a9,0x60341712546687a9,0x70341612547687a9])]) [(c53,[0x2d,0x3c,0x4b,0xf12e,0xf13d,0xf14c]),(c281,[0xf102f,0xf103e,0xf104d]),(c360,[0xf10c000ff67a]),(c160,[0xff289,0xf1000ff298]),(c129,[0xf100ddd3335d,0xddd3336c,0xf100ddd3245e,0xddd3246d,0xf100ddd2255f,0xddd2256e]),(c162,[0xf1b1000ff67b,0xf1b10f1ff67c,0xf1b1ff2ff67d]),(c108,[0xe2b1000ff68a,0xf1b0000ff799,0xe2b10f1ff68b,0xf1b00f1ff79a,0xe2b1ff2ff68c,0xf1b0ff2ff79b])]
def c386:=ck 11 0x32c0041800c623 (s 0x394 [(5,g 0x240 [0x10168a0459614987,0x5017860498a12596,0x90168a0459612987]),(6,g 0x245 [0x17860498a12536,0x10168a0253614987,0x90168a0253612987]),(8,g 0x254 [0x17860538a12496,0x10168a0249615387,0x30168a0249612387])]) [(c43,[0x2d,0x3c,0x4b,0xd0030000f12e,0xd0030000f13d,0xd0030000f14c]),(c313,[0xf102f,0xf103e,0xf104d]),(c172,[0xfefb0008f27a]),(c160,[0xf1b00041089]),(c292,[0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c40,[0x7ab0007586c,0xe9ba00075899,0x7ab0f17586d,0xe9ba0f17589a,0x7abff27586e,0xe9baff27589b]),(c267,[0x7b,0xf10007c,0xff20007d]),(c231,[0x8a,0xf10008b,0xff20008c])]
def c362:=ck 12 0x281300040c0018c23 (s 0x230 [(1,g 0x483 [0x501683069ab13587,0x601783069ab13546,0x701683069ab13547]),(4,g 0x583 [0x401683069ab12487,0x601783069ab12456,0x701683069ab12457]),(5,g 0x483 [0x501683069ab12587,0x601783069ab12546,0x701683069ab12547])]) [(c119,[0x2d,0x3c,0x4b]),(c245,[0x2e,0x3d,0x4c]),(c139,[0xcf3ba00075197]),(c314,[0xf102f,0xf103e,0xf104d]),(c406,[0x7a]),(c385,[0x89]),(c59,[0x98,0x8e222000f50ad]),(c265,[0xe0200ddd3335d,0xe0200ddd3245e,0xe0200ddd2255f]),(c266,[0x6c,0xf10006d,0xff20006e]),(c326,[0x7b,0xf10007c,0xff20007d]),(c130,[0x8a,0xf10008b,0xff20008c]),(c268,[0x99,0xf10009a,0xff20009b]),(c269,[0xf1f10000000a8,0xf1f100f1000a9,0xf1f10ff2000aa]),(c327,[0x8e]),(c100,[0x9d]),(c328,[0xac]),(c386,[0x9e])]
def c270:=ck 10 0x7d3000367 (s 0x132 [(4,g 0x21 [0x6021470354923846,0x7021460354923847,0x9021460354723849]),(5,f 0x15460234703849),(8,f 0x18460234703549)]) [(c152,[0x3d,0xf103e]),(c177,[0x4c,0xe110000079,0xf104d,0xe1100f107a])]
def c90:=ck 10 0x4804b0143a7 (s 0x132 [(4,f 0x14530237608719),(5,f 0x15430237608719),(9,g 0x475 [0x1014320357608739,0x6017320357806439,0x8017320357608439])]) [(c63,[0xd10200003d,0xc10300004c]),(c23,[0xf103e,0xf104d,0xa11110f308b,0xa11100f408c]),(c105,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d])]
def c363:=ck 11 0xe00418078623 (s 0x371 [(4,s 0x71 [(2,f 0x681a1276913547),(4,g 0x465 [0x7021740681a13569,0x8021760481a13569,0x9021760491a13568]),(10,f 0x2186135471967a)]),(5,s 0x71 [(2,f 0x681a1276913457),(5,g 0x564 [0x7021750681a13469,0x8021760581a13469,0x9021760591a13468]),(10,f 0x2186134571967a)]),(6,s 0x32 [(4,f 0x13540681a12369),(5,f 0x13450681a12369),(10,g 0x465 [0x1234135681963a,0x801236135691843a,0x901236135681943a])])]) [(c149,[0x2d,0x3c,0x4b]),(c175,[0x2e,0x3d,0x4c]),(c95,[0xffe0ffe8f12f,0xffe0fef8f13e,0xffe0eff8f14d,0xf10000f199,0xf10f10f19a,0xf1ff20f19b]),(c270,[0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c90,[0xe20000f16c,0xf10000f17b,0xf10000f18a,0xe20f10f16d,0xf10f10f17c,0xf10f10f18b,0xe2ff20f16e,0xf1ff20f17d,0xf1ff20f18c])]
def c163:=ck 9 0x20e742527 (f 0x14530217626438) [(c72,[0xf104d]),(c25,[0xf1ed2036c]),(c155,[0xddd3336e]),(c218,[0xeee33f107f])]
def c232:=ck 10 0x108047504723 (s 0x32 [(4,f 0x12890453613267),(5,f 0x12890543613267),(9,g 0x142 [0x45361326724398,0x5013261536724398,0x7013262439835476])]) [(c137,[0xde3203c,0xee2204b,0xf100be3223e,0xf100ce2224d]),(c26,[0xf1bdf3337b,0xf1ddd3338a]),(c283,[0xf1fd2d2216d,0xf1ed2d3216e]),(c163,[0xf1e027c,0xf10008b,0xff2e027d,0xff20008c]),(c128,[0xf17f,0xe118e])]
def c205:=ck 10 0x48063a0a247 (g 0x461 [0x3014530218727639,0x5018720356712934,0x7014530218727439]) [(c84,[0xc1102f1f13d,0xb1103f1f14c,0xc121df1f46d,0xb121df1f56e]),(c209,[0xf103e,0xf104d]),(c26,[0xf1ddd3335d,0xddd3337b]),(c163,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c128,[0x8d,0xe020000008f])]
def c398:=ck 11 0x4060041a418623 (s 0x392 [(4,g 0x741 [0x50149a0218623576,0x60149a0218623546,0x9018620679a12354]),(5,g 0x751 [0x40159a0218623476,0x60159a0218623456,0x9018620679a12345]),(10,g 0x471 [0x3018620673a12354,0x50143a0218623576,0x60143a0218623546])]) [(c170,[0x2d,0x3c,0x4b,0xf100000e022f,0xf100000e023e,0xf100000e024d]),(c153,[0xf100c1c3312e,0xf100c1d3213d,0xf100c2d2214c,0xf100ddd3335d,0xf100ddd3245e,0xf100ddd2255f]),(c232,[0x6c,0x7b,0xf10006d,0xf10007c,0xff20006e,0xff20007d]),(c205,[0xf1000e028a,0xf100000099,0xf10f1e028b,0xf10f10009a,0xf1ff2e028c,0xf1ff20009b]),(c291,[0xe11000e028e,0xe110000009d,0xe02000e028f,0xe020000009e])]
def c295:=ck 10 0x1001c3008767 (f 0x13460218903547) [(c7,[0xf103e]),(c351,[0xf104d]),(c177,[0xe11000007c]),(c18,[0xa11111f208b]),(c106,[0xe1100007d]),(c84,[0xa11102f208c]),(c5,[0x7e,0xf10000007f])]
def c296:=ck 10 0x1d3018367 (g 0x41 [0x2035460741912438,0x5021460381905347,0x9021460354718349]) [(c152,[0x3d]),(c63,[0x4c]),(c92,[0xf103e,0xa11110f308b]),(c84,[0xf104d,0xa11100f408c]),(c15,[0xee3d00f507e,0xde3d00f607f])]
def c329:=ck 11 0x50001c98000667 (s 0x132 [(4,g 0x21 [0x6021470389a23546,0x7021460389a23547,0xa02146035472389a]),(5,f 0x1546023470389a),(8,f 0x189a0234603547)]) [(c246,[0x3d,0xf103e]),(c315,[0x4c,0xf104d]),(c295,[0x79,0xf107a]),(c296,[0x88,0xf1089]),(c270,[0x8b]),(c51,[0xddd3249a]),(c80,[0x8c]),(c153,[0x9b]),(c58,[0xdc33f200007e,0xcc33f300007f]),(c9,[0x8d,0xf10000008e])]
def c233:=ck 10 0x18647004723 (f 0x13490217635486) [(c135,[0x9f1051f204b]),(c10,[0x921b1142179]),(c110,[0xfffb007f23e]),(c316,[0xf104d]),(c163,[0xf1e027a]),(c5,[0xf10dce3246d]),(c140,[0xf1eddd3266e]),(c24,[0xd1eeee4f78e])]
def c387:=ck 9 0xe0d602527 (f 0x14530217634687) [(c218,[0xf104d,0xeee33f107a,0xbbb242437d])]
def c234:=ck 10 0x1280d3004a27 (f 0x14530217634698) [(c23,[0x920211e2179]),(c5,[0xa1a0f155188]),(c317,[0xf104d]),(c74,[0xe027a]),(c163,[0x89]),(c3,[0xf1f1ed2036c]),(c194,[0xf10ddd3336e]),(c24,[0xa0bb404448c]),(c387,[0x7f])]
def c91:=ck 10 0xe804700a247 (g 0x481 [0x3014530216736978,0x5016970214335876,0x7014530216734796]) [(c5,[0x9093233213d,0x9093332214c,0xddd3246d,0xddd2256e]),(c24,[0xf103e,0xf104d,0xa1bb105368b,0xa1bb005468c]),(c128,[0x89]),(c173,[0xddd3337b]),(c387,[0xf10000007c,0xf1f100007d])]
def c235:=ck 11 0x50600438008e23 (s 0x32 [(4,f 0x13540689a12367),(5,f 0x13450689a12367),(10,g 0x465 [0x1234135673689a,0x701356123473689a,0x801236135673489a])]) [(c167,[0xde3203c,0xee2204b]),(c31,[0x803a00055179]),(c90,[0xf10000f188]),(c252,[0xf103e,0xf104d]),(c232,[0x7a]),(c34,[0xeffb0008f289]),(c9,[0xef30dce3338a]),(c56,[0xf1ddd33399]),(c257,[0xe02fddd2266d,0xe02eddd3266e]),(c179,[0xf100dce3247c,0xf100dce2257d]),(c233,[0x8b,0xf100008c]),(c234,[0xf1000f10009a,0xf100ff20009b]),(c91,[0xe2000000f18e]),(c79,[0x9110000e619d])]
def c236:=ck 10 0x4856300a247 (g 0x461 [0x3014530218736749,0x5014930218734765,0x9014530218734769]) [(c69,[0x902f141003d]),(c23,[0x900051e214c,0xa11111e2188]),(c209,[0xf103e]),(c65,[0xf104d,0xd11100f1089]),(c16,[0xf1d0ee5f35d,0xd2e0ee5f37b]),(c24,[0x90ab505355f,0x9fbb505357d,0xa1bb105368d,0xafbb105388f])]
def c206:=ck 11 0x40600538018623 (s 0x143 [(0,g 0x71 [0x2013540639a12768,0x40139a0218635476,0xa0135402186367a9]),(2,g 0x270 [0x1018670639a12453,0x40139a0681735476,0x60139a0681724536]),(5,f 0x139a0217615368),(7,f 0x139a0218635476),(8,f 0x139a0217635486)]) [(c150,[0x3c,0x4b]),(c47,[0xf1000000f12e]),(c308,[0x3d,0x4c]),(c90,[0xf10000f188]),(c170,[0xf100000e022f]),(c253,[0xf103e,0xf104d]),(c45,[0xf1000e0289]),(c179,[0xf100dce3336d,0xf100dce3337c,0xf100dce2436e,0xf100dce2437d]),(c236,[0xf10f10009a,0xf1ff20009b]),(c113,[0xea3bb115268e,0xda3bb116268f]),(c78,[0x9020000f609d,0x9f20000f709e])]
def c330:=ck 11 0xe00718018623 (s 0x471 [(3,g 0x612 [0x4018620673a35469,0x7018620693a14537,0x9018620673a14539]),(5,f 0x143a0218635769),(6,f 0x143a0218635469)]) [(c210,[0x3c,0x4b]),(c175,[0x2e]),(c247,[0x3d,0x4c]),(c32,[0x8211000e5188]),(c37,[0xffffb008f22f]),(c318,[0xf103e,0xf104d]),(c205,[0xf1000e0289]),(c9,[0xff20dce3336c,0xfe30dce3337b]),(c296,[0xf100ddd3245e,0xf100ddd2255f]),(c233,[0xf10006d,0xf10007c,0xff20006e,0xff20007d]),(c77,[0x9020000f609d,0x9f20000f709e])]
def c331:=ck 11 0x4a200518014447 (s 0x461 [(3,f 0x145302187367a9),(5,g 0x312 [0x501432039a715678,0x80143203567387a9,0x90143203567187a9]),(7,f 0x145302187347a9)]) [(c248,[0xf1000dd3033d,0xf1000ed2034c]),(c95,[0xf188]),(c67,[0x911000050097]),(c319,[0xf103e,0xf104d]),(c124,[0xe0289]),(c205,[0x98]),(c56,[0xf1f1ddd3335d,0xf100ddd3337b]),(c234,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c295,[0xddd3246d,0xddd2256e]),(c236,[0x9a,0xf100009b]),(c91,[0x8d,0xe020000008f])]
def c364:=ck 11 0xce00418018623 (s 0x381 [(4,s 0x81 [(2,f 0x697a1286713548),(4,g 0x73a [0x50213a0457617968,0x6021360453a17968,0x9021760453a13968]),(10,f 0x21761354868a79)]),(5,s 0x81 [(2,f 0x697a1286713458),(5,g 0x73a [0x40213a0547617968,0x6021360543a17968,0x9021760543a13968]),(10,f 0x21761345868a79)]),(6,g 0x4a0 [0x301354021763697a,0x5017960213435a76,0x7013540217634796])]) [(c9,[0x8f2a3223302d,0x8f2a3233203c,0x8f2a3332204b,0x81093133312e,0x81093143213d,0x81093242214c,0xf100ddd3335d,0xff20dce3336c,0xf100ddd3245e,0xff20dce3246d,0xf100ddd2255f,0xff20dce2256e]),(c113,[0xf102f,0xf103e,0xf104d,0xea3bb115268a,0xea3bb105368b,0xea3bb005468c]),(c291,[0xe11000e0289]),(c91,[0xf1000000f17b,0xf100000099,0xf1000f10f17c,0xf10f10009a,0xf100ff20f17d,0xf1ff20009b]),(c146,[0xaaa0005769e])]
def c399:=ck 12 0x280380040c0030c23 (s 0x230 [(1,s 0x473 [(1,f 0x1453069ab13768),(5,f 0x1753069ab13768),(6,g 0x163 [0x401453069ab17368,0x701863069ab35467,0x9019ab0354617368])]),(4,s 0x120 [(4,g 0x365 [0x702173069ab14568,0x802183069ab14567,0x902176039ab14568]),(7,f 0x2453069ab12768),(8,f 0x2453069ab12867)]),(5,s 0x120 [(5,g 0x364 [0x702173069ab15468,0x802183069ab15467,0x902176039ab15468]),(7,f 0x2543069ab12768),(8,f 0x2543069ab12867)])]) [(c183,[0x2d,0x3c,0x4b]),(c275,[0x2e,0x3d,0x4c]),(c139,[0xf10000000f188]),(c363,[0x97]),(c352,[0xf102f,0xf103e,0xf104d]),(c398,[0x89]),(c100,[0xefffb0009f298]),(c329,[0xe0200ddd3335d,0xe0200ddd3245e,0xe0200ddd2255f]),(c235,[0x6c,0x7b,0xf10006d,0xf10007c,0xff20006e,0xff20007d]),(c206,[0x8a,0xf10008b,0xff20008c]),(c330,[0x99,0xf10009a,0xff20009b]),(c331,[0xf10f1000000a8,0xf10f10f1000a9,0xf10f1ff2000aa]),(c364,[0x9d,0xf100000009e]),(c59,[0x8f130000f60ac,0x8e130000f70ad])]
def c297:=ck 10 0x10045300626f (s 0x31 [(2,f 0x32160431735498),(5,g 0x52 [0x3043160521735498,0x6038940521713456,0x7038940521613457]),(6,f 0x21340361735498),(7,f 0x21340371635498),(8,g 0x250 [0x1034980451605317,0x3032160431705498,0x4034980421605317])]) [(c307,[0x4c]),(c29,[0xe11000f179,0xe11f10f188]),(c71,[0xf104d,0xd00f405f,0xd00f406e]),(c16,[0xb1110207a,0xb11003089,0xbd114207e,0xbd104308d,0xfbd115207f,0xfbd105308e])]
def c332:=ck 11 0x422085180004af (s 0x132 [(4,g 0x573 [0x40147602378039a4,0x60145602378039a4,0x80145802376039a4]),(5,g 0x796 [0x3015430237804a96,0x8015430239604a98,0xa015430239604a78]),(9,g 0x573 [0x4019a40237603478,0x6019a40237803456,0x8019a40237603458])]) [(c321,[0x4c,0xf104d]),(c297,[0x6a,0xf106b]),(c114,[0x8211111f2088,0x9111110f3097,0x721111102089,0x811111003098]),(c51,[0xf100ddd3336c,0xddd3246d]),(c41,[0xf100005f,0xf1f100007d]),(c153,[0xf100006e]),(c56,[0xeff40000008d,0xfff30f10009c,0xcf140000008f,0xdf130f10009e]),(c85,[0xe2f10f10008e,0xf1f10000009d])]
def c365:=ck 10 0x10045330620f (s 0x132 [(4,f 0x16230271435498),(5,g 0x234 [0x6015420389416327,0x7015420389416237,0x8016230289415427]),(6,f 0x17230263435498),(7,f 0x16230273435498),(8,g 0x360 [0x1017260235413498,0x4017260235416498,0x5018940271623456])]) [(c71,[0xf14c,0xff24d]),(c15,[0xe11000f179,0xe11f10f188,0xe1100ff27a,0xe11f1ff289]),(c60,[0xc02f3fe035d,0xc03f2fe036c,0xc11e3fe045e,0xc12e2fe046d]),(c283,[0xf100005f,0xf100006e]),(c57,[0xe1fc00067e,0xe1ec10068d,0xe0fc00077f,0xe0ec10078e])]
def c148:=ck 10 0x80d3c04b07 (g 0x690 [0x2014530217626438,0x4014530217628349,0x7017920354612834]) [(c10,[0xd10f305a]),(c116,[0xf104d]),(c5,[0x90f15025c]),(c15,[0xf100ed2036c]),(c14,[0xd102df1f48b]),(c57,[0xf10ddd3336e]),(c254,[0xff2ff28c]),(c147,[0x7e]),(c163,[0x8d]),(c24,[0xcfee5d5117f]),(c161,[0x8e])]
def c237:=ck 11 0x42400478024623 (s 0x240 [(1,g 0x81 [0x40619a1436835487,0x7045370619a14368,0xa0453614378168a9]),(3,g 0x81 [0x40619a1236835487,0x7045370619a12368,0xa0453612378168a9]),(5,g 0x180 [0x2043680619a25378,0x7043680619a12537,0x9043780689a12536])]) [(c118,[0xde3203c,0xee2204b,0xf1000dd3213d,0xf1000ed2214c]),(c31,[0x811b00065069,0x802a0006516a]),(c41,[0xf1f1b1c3322f]),(c255,[0xfeff503e,0xefff504d]),(c232,[0xf106b]),(c66,[0xd12b0000f67a]),(c58,[0xa02b2e3338a,0xa02c2d33399]),(c365,[0xf10fddd2267c,0xf10eddd3267d]),(c148,[0x82110f1e518b,0x91110f1f509a,0x8211ff2e518c,0x9111ff2f509b]),(c34,[0x8e,0xf19d]),(c77,[0x8202000e518f,0x9102000f509e])]
def c181:=ck 10 0x1d3c06307 (s 0x51 [(2,f 0x38291254615347),(4,f 0x21640382915347),(9,g 0x430 [0x6021541634728359,0x7021541643728359,0x8021641534728459])]) [(c16,[0xffd05f1f14c]),(c69,[0xf103e]),(c120,[0xe9fe407104d]),(c84,[0xd111df1f48b]),(c284,[0xe1f2ff28c]),(c48,[0xedfe5d4117e,0xddfe5d5117f]),(c161,[0xa10000508d,0xa00000608e])]
def c333:=ck 11 0x406004d8024623 (s 0x240 [(1,g 0x64 [0x7014370619a35468,0x8014380619a35467,0xa019a61437635468]),(3,g 0x67 [0x4012370619a35468,0x801237045380619a,0xa019a60453712386]),(5,g 0x167 [0x2017340619a25386,0x8017340619a12538,0x90169a0438612537])]) [(c47,[0x2d,0xf1000000f12e]),(c150,[0xde3203c,0xee2204b,0xf1000dd3213d,0xf1000ed2214c]),(c153,[0xf100b1c3322f]),(c322,[0xfeff503e,0xefff504d]),(c66,[0xe11b0004f26b,0xd12b0004f27a]),(c80,[0xa11b2e3338a,0xa11c2d33399]),(c297,[0xf100ddd3245e,0xf100ddd2255f]),(c181,[0x82110f1e518b,0x91110f1f509a,0x8211ff2e518c,0x9111ff2f509b]),(c78,[0x8211000e518e,0x9111000f509d,0x8202000e518f,0x9102000f509e])]
def c182:=ck 11 0x220051e014607 (s 0x231 [(4,g 0xa70 [0x2016720318724539,0x6016a20318724539,0x8018a20316724539]),(5,g 0xa70 [0x2016720318725439,0x6016a20318725439,0x8018a20316725439]),(10,g 0x473 [0x5016730293a13578,0x6018730293a13546,0x8016730293a13548])]) [(c32,[0x69]),(c114,[0xb00005f1f13d,0xa00006f1f14c]),(c184,[0xf103e,0xf104d]),(c67,[0xf106b]),(c58,[0xf1f1ddd3335d,0xf100ddd3337b]),(c80,[0xf100ddd3336c]),(c148,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c181,[0x6d,0xf100006e]),(c219,[0xd111f1ff29a,0xc111f2ff29b]),(c79,[0x8d,0xe020000008f]),(c66,[0x9c,0xe020000009e]),(c45,[0x8e]),(c205,[0x9d])]
def c400:=ck 12 0x211280040c0088c23 (s 0x62 [(7,s 0x236 [(1,g 0x4b3 [0x135406987163ba,0x50135b06987163ba,0xa0163b069871354a]),(4,g 0x5b3 [0x124506987163ba,0x40124b06987163ba,0xa0163b069871245a]),(5,g 0x4b3 [0x125406987163ba,0x50125b06987163ba,0xa0163b069871254a])]),(9,s 0x236 [(1,g 0x4b3 [0x135406789163ba,0x50135b06789163ba,0xa0163b067891354a]),(4,g 0x5b3 [0x124506789163ba,0x40124b06789163ba,0xa0163b067891245a]),(5,g 0x4b3 [0x125406789163ba,0x50125b06789163ba,0xa0163b067891254a])]),(11,s 0x36 [(1,g 0x483 [0x5126ba1387635896,0x7126ba1389635476,0x9126ba1387635496]),(4,g 0x840 [0x501678126ba35896,0x701698126ba35476,0x901678126ba35496]),(5,g 0x850 [0x401678126ba34896,0x701698126ba34576,0x901678126ba34596])])]) [(c101,[0x2d,0x3c,0x4b,0xf10000000f12e,0xf10000000f13d,0xf10000000f14c]),(c139,[0x78,0xf10000000f179]),(c353,[0xffef502f,0xfeff503e,0xefff504d]),(c385,[0xf106b,0xf10000f1089]),(c398,[0xf107a]),(c332,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c237,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c333,[0x7b,0xf10007c,0xff20007d]),(c182,[0x72111000e5199,0x81111000f50a8,0x721110f1e519a,0x811110f1f50a9,0x72111ff2e519b,0x81111ff2f50aa]),(c59,[0x72021000e519d,0x81021000f50ac,0x72003000e519f,0x81003000f50ae]),(c100,[0xf100000009e,0xf100000f1ad])]
def c298:=ck 10 0x653006367 (s 0x231 [(4,g 0x150 [0x4024160384905317,0x6024560384905317,0x7024570384905316]),(5,g 0x180 [0x4025430613807149,0x6025430684907138,0x7025430613807849]),(8,g 0x150 [0x4028430531607149,0x6028430531706549,0x7028430531607549])]) [(c152,[0x3d]),(c29,[0x4c,0xe110000079]),(c98,[0xf103e,0xd10f305e,0xd10f306d]),(c15,[0xf104d,0xe1100f107a,0xd00f405f,0xd00f406e,0xe1d00f507e,0xe0d00f607f])]
def c334:=ck 11 0x220c5180006a7 (s 0x132 [(4,g 0x573 [0x401476023780394a,0x601456023780394a,0x801458023760394a]),(5,g 0x974 [0x301543023760874a,0x601543023960874a,0x801543023980674a]),(9,g 0x574 [0x301943023760874a,0x601943023560874a,0x801943023580674a])]) [(c249,[0x3d,0xf103e]),(c197,[0x4c,0xd1110000088,0xf104d,0xd11100f1089]),(c298,[0x6a,0xf106b]),(c83,[0xf100ddd3336c]),(c94,[0x5e,0xf10000007c]),(c270,[0x6d]),(c58,[0xf100005f,0xf1f100007d,0xd11f200008d,0xdf1f400008f]),(c80,[0xf100006e,0xd10f300008e]),(c20,[0x9d])]
def c366:=ck 10 0x653306307 (s 0x41 [(2,g 0x152 [0x3038491342614527,0x6038491452724356,0x7038491452624357]),(5,g 0x523 [0x1026150384914327,0x6021650384914327,0x7021750384914326]),(8,g 0x823 [0x1026180354914327,0x6021680354914327,0x7021780354914326])]) [(c69,[0x3d,0xf103e]),(c16,[0xfb041e214c,0xc111e2179,0xfa041e224d,0xb111e227a]),(c96,[0xd03fe035d,0xe02fe036c]),(c105,[0xf192ee3245e,0xf1a1ee3246d]),(c57,[0xf100005f,0xf100006e,0xe1f200007e,0xe0f300007f]),(c196,[0xcff3f4008d,0xcff2f5008e])]
def c238:=ck 11 0x2c00478060623 (s 0x140 [(2,g 0x84 [0x20691a2436835487,0x7024370691a35486,0xa024361968a35487]),(3,g 0x87 [0x2045360731a12869,0x4021370691a35486,0xa02136045371968a]),(5,g 0x286 [0x43780621a15369,0x1026340691a15378,0x7026340691a12735]),(9,g 0x173 [0x2027860431a35496,0x8021340681a35496,0xa021340687a35496]),(10,g 0x84 [0x20634a1286935487,0x7021960734a35486,0xa0219634a8635487])]) [(c169,[0xde3203c,0xee2204b]),(c55,[0xf19c00065069]),(c47,[0xdf2ba007512e]),(c192,[0x3d,0x4c]),(c90,[0xe20000f16a]),(c67,[0xfe3c000e0679]),(c56,[0xdfe24cc3322f,0xe0f3ddd33399]),(c156,[0xfe0f4cd3223e,0xfe0f4dd2224d,0xf10ddd3249a,0xf10ddd2259b]),(c34,[0xffec0008f16b,0xf10000f19d]),(c78,[0xf107a,0x9100000f709e]),(c366,[0xf10fddd2267c,0xf10eddd3267d]),(c180,[0xf10dce3248b,0xf10dce2258c]),(c76,[0x8bb0006668e])]
def c335:=ck 11 0xe004d8060623 (s 0x240 [(1,g 0x164 [0x7017340691a35468,0x8018340691a35467,0xa0196a0437635468]),(3,s 0x357 [(2,f 0x12540691a35768),(4,f 0x12340691a35768),(8,g 0x61a [0x20196a0457623586,0x70196a0458612357,0x80196a0457612358])]),(5,g 0x61a [0x20196a0437625386,0x70196a0438612537,0x80196a0437612538])]) [(c131,[0x2d]),(c210,[0xde3203c,0xee2204b]),(c175,[0x2e]),(c250,[0x3d,0x4c]),(c32,[0xff2c0004f16a,0xfe3c0004f179]),(c85,[0xe0ff4bd3322f,0xf100dce33399]),(c199,[0xffe04cd3223e,0xffe04dd2224d,0xf1ddd3249a,0xf1ddd2259b]),(c77,[0xf106b,0xf107a,0x9110000f609d,0x9100000f709e]),(c20,[0xf1dce3338a]),(c298,[0xf100ddd3245e,0xf100ddd2255f]),(c236,[0xf1dce3248b,0xf1dce2258c])]
def c207:=ck 11 0x12a00438044607 (s 0x483 [(5,g 0x178 [0x21670381a35896,0x2016720381a35896,0xa0167a0218335896]),(7,g 0x918 [0x21690381a35476,0x2016920381a35476,0xa0169a0218335476]),(9,g 0x718 [0x21670381a35496,0x2016720381a35496,0xa0167a0218335496])]) [(c28,[0xe02c00040069,0xef3c00040087]),(c90,[0xf100000078]),(c184,[0xb1111dd4033d,0xa1111ed4034c]),(c188,[0xf100000079]),(c200,[0xf103e,0xf104d,0x9111110f309a,0x9111100f409b]),(c79,[0xf10000f106b,0xf1089,0x9020000f609d,0x9000000f809f]),(c45,[0xf1000f107a,0x91f1000f709e]),(c20,[0xf1ddd3337b]),(c180,[0xf10ddd3336d,0xddd3338b,0xf10ddd2436e,0xddd2438c]),(c236,[0xf1ddd3337c,0xf1ddd2437d])]
def c388:=ck 11 0x12e00418050623 (s 0x71 [(2,s 0x231 [(4,g 0x954 [0x30671a1396824987,0x60671a1356824987,0x80681a1358724967]),(5,g 0x945 [0x30671a1396825987,0x60671a1346825987,0x80681a1348725967]),(7,g 0x493 [0x50671a1359837869,0x60681a1398735467,0x80671a1354837869])]),(8,s 0x936 [(4,g 0x250 [0x1053680671a15498,0x3054980671a12368,0x4053680671a12498]),(5,g 0x240 [0x1043680671a14598,0x3045980671a12368,0x5043680671a12598]),(8,g 0x420 [0x1043680671a14538,0x3045380671a12368,0x5043680671a12538])]),(10,s 0xa31 [(4,g 0x954 [0x302176139684987a,0x602176135684987a,0x802186135874967a]),(5,g 0x945 [0x302176139685987a,0x602176134685987a,0x802186134875967a]),(7,g 0x493 [0x5021761359837869,0x6021861398735467,0x8021761354837869])])]) [(c20,[0xf19b1323302d,0xf19b1333203c,0xf19b1432204b,0xf18b1143312e,0xf18b1153213d,0xf18b1252214c,0xddd3335d,0xf1dce3337b,0xddd3245e,0xf1dce3247c,0xddd2255f,0xf1dce2257d]),(c76,[0xfdf1ffe8002f,0xfdf1fef8003e,0xfdf1eff8004d,0x7ab0007766c,0x8bb0005768a,0xe0200000099,0x7ab0f17766d,0x8bb0f15768b,0xe020f10009a,0x7abff27766e,0x8bbff25768c,0xe02ff20009b]),(c146,[0xf106b,0xf10000f1089,0xaaa0006669d,0xeaaa0006869f])]
def c401:=ck 12 0x11680040c0180c23 (s 0x230 [(1,s 0xb81 [(0,g 0x478 [0x301376035481896a,0x501348035761896a,0x601346035481896a]),(7,g 0x476 [0x30137b035461896a,0x5013460357b1896a,0xb013460354b1896a]),(9,g 0x496 [0x30139b035461876a,0x5013460359b1876a,0xb013460354b1876a])]),(4,s 0x14a [(0,g 0x583 [0x4038760421b4896a,0x7038960421b4576a,0x9038760421b4596a]),(5,g 0x821 [0x4018760351b4896a,0x7018960351b24a67,0x9018760351b24a69]),(11,g 0x281 [0x4018760354b4896a,0x7018960354b24a67,0x9018760354b24a69])]),(5,s 0x15a [(0,g 0x483 [0x5038760521b5896a,0x7038960521b45a67,0x9038760521b45a69]),(4,g 0x821 [0x5018760341b5896a,0x7018960341b25a67,0x9018760341b25a69]),(11,g 0x281 [0x5018760345b5896a,0x7018960345b25a67,0x9018760345b25a69])])]) [(c185,[0x2d,0x3c,0x4b]),(c379,[0x78]),(c276,[0x2e,0x3d,0x4c]),(c139,[0xdf2aa0008516a,0xdd3ba00085188]),(c363,[0x79]),(c201,[0xfffffffe9f12f,0xffffffef9f13e,0xfffffeff9f14d,0xf1a8,0xf10f1a9,0xff20f1aa]),(c59,[0xf106b,0xf10000f1089,0x81110000f60ac,0x81f10000f80ae]),(c100,[0xffefc0009f17a,0xff20000f1ad]),(c334,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c238,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c335,[0x7b,0xf10007c,0xff20007d]),(c207,[0xf199,0xf10f19a,0xff20f19b]),(c388,[0x9e])]
def c367:=ck 10 0x10004300e767 (g 0x240 [0x1013540341607189,0x3013540321607189,0x5012530431607189]) [(c142,[0xf103e,0xf104d,0xd11f205e,0xd11f206d,0xd02f205f,0xd02f206e]),(c29,[0xe11000007c,0xe11000f18b,0xd11100007d,0xd11100f18c])]
def c299:=ck 10 0x5301e367 (s 0x231 [(4,g 0x136 [0x5015420381706319,0x7018360245307319,0x9018360245307139]),(5,g 0x136 [0x4014520381706319,0x7018360254307319,0x9018360254307139]),(8,g 0x640 [0x1013540281703419,0x3013540281703619,0x5016530281704319])]) [(c152,[0x3d,0x4c]),(c29,[0xfd21ef4f13e,0xfc21ff4f14d,0xfd22f10f15e,0xfd31f10f16d,0xe11f10f18b,0xfc22f20f15f,0xfc31f20f16e,0xd11f20f18c])]
def c368:=ck 11 0x5000049800c667 (s 0x231 [(4,g 0x156 [0x24560389a05317,0x401356024170389a,0x701356024570389a]),(5,g 0x146 [0x25460389a04317,0x501346025170389a,0x701346025470389a]),(8,g 0x140 [0x50289a0351604317,0x60289a0354604317,0x70289a0354704316])]) [(c246,[0x3d,0x4c]),(c367,[0x79]),(c299,[0x88]),(c143,[0xf103e,0xf104d,0xd10f305e,0xd10f306d,0xd00f405f,0xd00f406e]),(c28,[0x7a,0xc0004007e,0xfc0005007f]),(c32,[0x89,0xc0004008d,0xfc0005008e]),(c298,[0x8b,0xf100008c]),(c297,[0x9a,0xf100009b])]
def c369:=ck 11 0x42200418020ea7 (g 0x473 [0x5013760219a03578,0x6013780219a03546,0x8013760219a03548]) [(c367,[0x6a]),(c355,[0xf103e,0xf104d]),(c28,[0xf106b]),(c51,[0x6c]),(c227,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c295,[0x6d,0xf100006e]),(c197,[0xd111000008b,0xc111100008c]),(c114,[0x9111111f209a,0x9111102f209b]),(c31,[0x8d,0xe020000008f]),(c95,[0x8e]),(c55,[0x9d])]
def c370:=ck 11 0x22005180606a7 (s 0x132 [(4,g 0x971 [0x301453023760871a,0x601453023960871a,0x801453023980671a]),(5,g 0x971 [0x301543023760871a,0x601543023960871a,0x801543023980671a]),(10,g 0x473 [0x501932035760873a,0x601932035460873a,0x801932035480673a])]) [(c249,[0x3d,0x4c]),(c299,[0x6a]),(c114,[0xf103e,0xf104d,0x9111110f309a,0x9111100f409b]),(c32,[0xf106b,0x9110000f609d]),(c83,[0x6c]),(c228,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c296,[0x6d,0xf100006e]),(c28,[0xef3c0004008d,0xcf3c0006008f]),(c90,[0x8e])]
def c164:=ck 11 0x42a004380006a7 (s 0x132 [(4,g 0x21 [0x6026780369a12354,0x8028760369a12354,0xa02a960367812354]),(5,g 0x21 [0x6026780369a12345,0x8028760369a12345,0xa02a960367812345]),(6,g 0x473 [0x50169a0237603578,0x60169a0237803546,0x80169a0237603548])]) [(c126,[0x3d,0x4c,0xf103e,0xf104d]),(c28,[0xc0004006a,0xef3c00040088,0xb0004106b,0xef3b00041089]),(c58,[0xec23f200006d,0xd11f200008b,0xeb230200006e,0xc110200008c]),(c56,[0xf10000007c,0xfff30000009a,0xf1f100007d,0xfff3f100009b]),(c39,[0x9d,0xd2100000008f])]
def c336:=ck 11 0x3a005180006a7 (s 0x132 [(4,f 0x1453023960876a),(5,f 0x1543023960876a),(9,g 0x473 [0x50196a0237603578,0x60196a0237803546,0x80196a0237603548])]) [(c220,[0x3d,0x4c,0xf103e,0xf104d]),(c32,[0xc0004006a,0xb0004106b]),(c31,[0x88,0xf1089]),(c121,[0x6c]),(c94,[0x5e,0xf100005f]),(c9,[0x6d,0xf100006e]),(c292,[0xf10000007c,0xf1f100007d]),(c56,[0xfff30f10009a,0xfff3ff20009b]),(c39,[0xd2f20000008f])]
def c208:=ck 11 0x462004580006a7 (s 0x140 [(2,f 0x2453043760879a),(3,g 0x130 [0x201354023760879a,0x501376021540879a,0x701354021760879a]),(5,f 0x2153043760879a)]) [(c157,[0x3d,0x4c,0xf103e,0xf104d]),(c367,[0x6a,0xf106b]),(c90,[0x88,0xf1089]),(c129,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c80,[0xd10f300008b,0xc100300008c]),(c85,[0xf1f10f10009a,0xf1f1ff20009b])]
def c371:=ck 11 0xe2005180006a7 (s 0x132 [(4,g 0x26 [0x1026780397a12354,0x8014530267a23978,0xa01453026782397a]),(5,g 0x26 [0x1026780397a12345,0x8015430267a23978,0xa01543026782397a]),(9,s 0x460 [(3,f 0x1978023540367a),(5,g 0x360 [0x2019780267a04356,0x401978023560467a,0x701978023560437a]),(7,f 0x1978023540347a)])]) [(c256,[0x3d,0x4c,0xf103e,0xf104d]),(c299,[0x6a,0xf106b]),(c95,[0x88,0xf1089]),(c85,[0x5e,0xf10000007c,0xf1f10000009a,0xf100005f,0xf1f100007d,0xf1f1f100009b]),(c270,[0x6d,0xf100006e])]
def c389:=ck 12 0x281080048c0000ca7 (s 0x132 [(4,g 0x574 [0x30147602378039ab,0x60147802356039ab,0x80147602358039ab]),(5,g 0x475 [0x30157602378039ab,0x60157802346039ab,0x80157602348039ab]),(9,g 0x473 [0x5019ab0237603578,0x6019ab0237803546,0x8019ab0237603548])]) [(c285,[0x3d,0x4c,0xf103e,0xf104d]),(c368,[0x6a,0xf106b]),(c369,[0x88,0xf1089]),(c370,[0x97,0xf1098]),(c346,[0x6c]),(c265,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c329,[0x6d,0xf100006e]),(c334,[0x9a,0xf100009b]),(c332,[0xa9,0xf10000aa]),(c164,[0x8d,0xe020000008f]),(c336,[0x9c,0xe020000009e]),(c208,[0x8e]),(c371,[0x9d]),(c212,[0xac])]
def c300:=ck 11 0x2c00778000623 (s 0x140 [(2,f 0x24360453a37869),(3,f 0x21360453a37869),(5,g 0x826 [0x43780693a12635,0x1026340693a15378,0x7026340693a12735])]) [(c51,[0xdf2eccd7533c,0xdf2dcdd7534b]),(c121,[0xe02000000069]),(c47,[0xdf2ba007512e,0xdf2aa007522f]),(c202,[0x3d,0x4c,0xf103e,0xf104d]),(c9,[0xff20dce3336a,0xff20ccf3336b]),(c267,[0x79,0xf107a]),(c58,[0xa02b2e33388,0x902b2f33389]),(c67,[0xf10fddd2267c,0xf10eddd3267d]),(c174,[0xe110ddd3339e])]
def c402:=ck 11 0x50000498c0c607 (s 0x41 [(2,g 0x152 [0x30389a1342614527,0x60389a1452724356,0x70389a1452624357]),(5,g 0x251 [0x3026150389a14327,0x6027150389a14356,0x7026150389a14357]),(10,g 0x152 [0x3026131452734a98,0x6026531452734a98,0x7027531452634a98])]) [(c191,[0x3d,0x4c,0xf103e,0xf104d]),(c28,[0xf100000e1179,0xf100000e027a]),(c67,[0x88,0xf1089]),(c134,[0xe020ddd3335d,0xe020ddd3336c]),(c257,[0x5e,0x6d,0xf100005f,0xf100006e]),(c366,[0x8b,0xf100008c]),(c365,[0x9a,0xf100009b]),(c162,[0x7e,0xf10000007f]),(c108,[0x8d,0xf10000008e]),(c145,[0x9c,0xf10000009d])]
def c301:=ck 11 0x2c0c478000623 (s 0x170 [(2,f 0x27860734a35496),(3,g 0x837 [0x1021860734a35496,0x4021370684a35496,0x5021360734a45869]),(8,f 0x21860734a35496)]) [(c11,[0xee2204b]),(c43,[0xcc3eee65069]),(c213,[0x2e,0xf102f]),(c192,[0x3d,0xf103e]),(c323,[0x4c,0xf104d]),(c233,[0x6a,0xf106b]),(c293,[0x79,0xf107a]),(c148,[0x82110f1e5188,0x72110f1e5289]),(c67,[0xf10fddd1367c]),(c108,[0xf10eddd3267d]),(c50,[0xbeeddd6668e]),(c34,[0xf1ddd3249d]),(c113,[0xd0eeee6f69e])]
def c302:=ck 11 0x42a00438014607 (s 0x231 [(4,f 0x169a0245313678),(5,f 0x169a0254313678),(6,g 0x476 [0x3018730269a13546,0x5016430269a13578,0x8016430269a13548])]) [(c28,[0xc00040069]),(c214,[0x3d,0x4c]),(c324,[0xf103e,0xf104d]),(c162,[0x6b]),(c79,[0x89]),(c73,[0xf100ddd3337b]),(c294,[0x6d,0xf100006e]),(c234,[0xf100ddd3337c,0xf100ddd2437d]),(c148,[0xb202ddd2538b,0xa202ddd3538c]),(c156,[0x9a,0xf100009b]),(c91,[0x9d]),(c40,[0x8f]),(c45,[0x91f1000f709e])]
def c165:=ck 10 0x1d804f0002a3 (s 0x140 [(2,g 0x84 [0x2067982436835487,0x7024370679835486,0x9024360867935487]),(3,g 0x87 [0x2045370679812863,0x4021370679835486,0x9021360453708679]),(5,g 0x756 [0x1021780435636897,0x8021560435836897,0x9021560436835987])]) [(c1,[0xdc1150003c,0xcc1250004b,0xa92133312e,0x992133322f]),(c127,[0x3d,0x4c,0xf103e,0xf104d]),(c17,[0xa20004f16a,0x920004f26b,0xe1ddd4247c,0xd1ddd4257d]),(c75,[0x8bb00057688,0x8ac00057689,0xbeeddd6668b,0xbdfddd6668c])]
def c271:=ck 11 0x46600478000623 (s 0x140 [(2,g 0x84 [0x20679a2436835487,0x7024370679a35486,0xa0243635487679a8]),(3,g 0x807 [0x2045370679a12863,0x4021370679a35486,0xa0213604537679a8]),(5,g 0x821 [0x43680679a15378,0x6026340679a15378,0x7027340679a15368])]) [(c36,[0xde3203c,0xee2204b]),(c73,[0xa92133312e,0x992133322f]),(c203,[0x3d,0x4c,0xf103e,0xf104d]),(c31,[0x802a0006516a,0x702a0006526b]),(c141,[0xf1bac1142779,0xf1aad114277a]),(c76,[0x8bb00066688,0x8ac00066689]),(c39,[0xf100ddd33399]),(c145,[0xf1e1ddd2267c,0xf1d1ddd3267d]),(c50,[0xbeeddd6668b,0xbdfddd6668c]),(c40,[0xf10ddd3249a,0xf10ddd2259b]),(c165,[0x9e])]
def c81:=ck 11 0xec00478000623 (s 0x140 [(2,g 0x84 [0x20697a2436835487,0x7024370697a35486,0xa024363548768a79]),(3,g 0x87 [0x2045370697a12863,0x4021370697a35486,0xa021360453768a79]),(5,g 0x280 [0x1043680697a15378,0x6043780697a12635,0x7043680697a12735])]) [(c37,[0xde3203c,0xee2204b]),(c54,[0x8111100e512e,0x7111100e522f]),(c88,[0x3d,0x4c,0xf103e,0xf104d]),(c90,[0xe20000f16a,0xe2000ff26b]),(c34,[0x79,0x88,0xf107a,0xf1089]),(c108,[0xf1e1ddd2267c,0xe2e1ddd2268b,0xf1d1ddd3267d,0xe2d1ddd3268c]),(c45,[0xc1f2ddd1649a,0xb1f2ddd1659b])]
def c272:=ck 11 0x4ac00478000463 (s 0x140 [(2,f 0x243604537687a9),(3,f 0x213604537687a9),(5,g 0x24 [0x10153602437687a9,0x60243712635687a9,0x70243612735687a9])]) [(c53,[0xde3203c,0xee2204b,0xf12e,0xff22f]),(c204,[0x3d,0x4c,0xf103e,0xf104d]),(c162,[0xf1b1000ff679,0xf1a10000f67a,0xf1e1ddd2267c,0xf1d1ddd3267d]),(c34,[0xf188,0xf10000f197,0xff289,0xf1000ff298,0xddd3248b,0xf1ddd3249a,0xddd2258c,0xf1ddd2259b])]
def c372:=ck 11 0x32c00478000623 (s 0x140 [(2,g 0x84 [0x20698a2436835487,0x7024370698a35486,0x9024360968a35487]),(3,g 0x89 [0x2045360968a12873,0x4021360968a35487,0x702136045370968a]),(5,s 0x24 [(1,g 0x89 [0x1024360968a15378,0x2015360968a24378,0x701536024370968a]),(6,f 0x268a1243536987),(10,f 0x2a861243536987)])]) [(c43,[0xde3203c,0xee2204b,0xd0030000f12e,0xd003000ff22f]),(c39,[0xf10000000069,0xf10ddd33399]),(c258,[0x3d,0x4c,0xf103e,0xf104d]),(c91,[0xf1000000f16a,0xf100000ff26b,0xf10ddd3249a,0xf10ddd2259b]),(c67,[0xfe3c000e0679,0xfe3b000e167a,0xf10fddd1367c,0xf10eddd1467d]),(c77,[0x8202000e5188,0x7202000e5289,0xbf32ddd1548b,0xaf32ddd1558c])]
def c46:=ck 11 0x62c004780004a3 (s 0x140 [(2,g 0x84 [0x2069a82436835487,0x702437069a835486,0xa024360869a35487]),(3,g 0x807 [0x204537069a812863,0x402137069a835486,0xa02136045370869a]),(5,g 0x1a2 [0x502a860437835a96,0x802a960436815378,0x902a860437815369])]) [(c11,[0xbe222de1503c,0xae222ee1504b]),(c44,[0xd0210000f12e,0xd021000ff22f]),(c49,[0x3d,0x4c,0xf103e,0xf104d]),(c79,[0x8110000e716a,0x7110000e726b]),(c77,[0x8202000f5088,0x720200005089]),(c78,[0x9100000f7097,0x810000007098]),(c174,[0xe110ddd33399]),(c28,[0xfddd4247c,0xeddd4257d]),(c231,[0xd030ddd3338b,0xd030ddd2438c]),(c113,[0xd0eeee6f69a,0xc0feee6f69b]),(c165,[0x8e])]
def c303:=ck 12 0x281300043c0000c23 (s 0x140 [(2,g 0x84 [0x2069ab2436835487,0x702437069ab35486,0xb024363548768ba9]),(3,g 0x82 [0x4069ab1286335487,0x704537069ab12863,0xb045361287368ba9]),(5,g 0x280 [0x104368069ab15378,0x604378069ab12635,0x704368069ab12735])]) [(c119,[0xde3203c,0xee2204b]),(c244,[0x69]),(c245,[0x2e,0xf102f]),(c221,[0x3d,0x4c,0xf103e,0xf104d]),(c235,[0x6a,0xf106b]),(c326,[0x79,0xf107a]),(c237,[0x88,0xf1089]),(c238,[0x97,0xf1098]),(c300,[0x99]),(c164,[0xf10ddd333a8]),(c402,[0xe020fddd2267c,0xe020eddd3267d]),(c130,[0xf1000ddd3248b,0xf1000ddd2258c]),(c301,[0x9a,0xf100009b]),(c302,[0xf10ddd324a9,0xf10ddd225aa]),(c271,[0x8e]),(c81,[0x9d]),(c272,[0xac]),(c372,[0x9e]),(c46,[0xad])]
def c337:=ck 11 0xe007d8000623 (s 0x71 [(2,s 0x413 [(2,f 0x683a1396724537),(5,f 0x683a1273513967),(7,g 0x273 [0x10683a1354723967,0x40683a1245323967,0x60683a1269323547])]),(3,s 0x340 [(8,f 0x21760453a34869),(9,f 0x21760453a34968),(10,g 0xa64 [0x70217a0438635469,0x8021760438a35469,0x9021760439a35468])]),(10,s 0x347 [(8,f 0x2176348693547a),(9,f 0x2176349683547a),(10,g 0xa64 [0x217a3476835469,0x802176347a835469,0x902176347a935468])])]) [(c149,[0xde3203c,0xee2204b]),(c175,[0x2e,0xf102f]),(c222,[0x3d,0x4c,0xf103e,0xf104d]),(c80,[0x912b2e3336a,0x921b2e33379,0xa11b2e33388,0x812b2f3336b,0x821b2f3337a,0x911b2f33389]),(c299,[0xf100ddd3245e,0xf100ddd2255f])]
def c373:=ck 11 0xe0c4d8000623 (s 0x130 [(2,f 0x23760354a34968),(4,g 0x350 [0x40214a0537634968,0x7021450694a35768,0x8021450694a35867]),(5,g 0x574 [0x1021730674a34968,0x3021530674a34968,0x6021560374a34968]),(7,f 0x21760354a34968),(8,f 0x21860354a34967)]) [(c131,[0xdd3302d]),(c54,[0xee2204b]),(c247,[0x2e,0xf102f]),(c250,[0x3d,0xf103e]),(c356,[0x4c,0xf104d]),(c229,[0x6a,0x79,0xf106b,0xf107a]),(c181,[0x82110f1e5188,0x72110f1e5289]),(c32,[0xf100ddd2255f]),(c231,[0xfe21ddd3339d,0xee22ddd3339e])]
def c374:=ck 11 0x46200458014607 (s 0x145 [(0,g 0x746 [0x21870379a15346,0x8021640379a15348,0x9021640349a15378]),(2,g 0x742 [0x6016430279a15378,0x8016720379a15348,0x9016720349a15378]),(3,g 0x15 [0x601873021350679a,0x801673021350879a,0xa01673021351879a]),(6,g 0x406 [0x1021430679a15378,0x2012430679a15378,0xa018760215334a97]),(8,g 0x408 [0x1021430879a15376,0x2012430879a15376,0xa016780215334a97])]) [(c248,[0x3d,0x4c]),(c188,[0x88]),(c357,[0xf103e,0xf104d]),(c28,[0xf100000e026b]),(c45,[0x89]),(c230,[0x5e,0xf10000007c,0xf100005f,0xf1f100007d]),(c181,[0xb210ddd2638b,0xa210ddd3638c]),(c199,[0x9a,0xf100009b]),(c40,[0xf9ba0007579c,0xd9ba0007779e])]
def c338:=ck 11 0xce004d8000623 (s 0x140 [(2,g 0x264 [0x7027340697a35468,0x8028340697a35467,0x9029760437a35468]),(3,s 0x21 [(4,g 0x75a [0x40135a0247637968,0x6013560245a37968,0x9013760245a35968]),(6,f 0x13540267a37968),(10,f 0x135402a7637968)]),(5,g 0x75a [0x1021760435a37968,0x6021560435a37968,0x90215a0437635968])]) [(c239,[0x2d]),(c9,[0xbf2c3230003c,0xaf2c3330004b,0x81093133312e,0x71093133322f]),(c223,[0x3d,0x4c,0xf103e,0xf104d]),(c32,[0xff2c0004f16a,0xff2b0004f26b,0xf10eddd5245e,0xf10dddd5255f]),(c40,[0x7bb00075779,0x7ac0007577a,0xfbeeddd7669a,0xfbdfddd7669b]),(c78,[0x8211000e5188,0x7211000e5289,0xb030ddd1648b,0xa030ddd1658c]),(c165,[0xe020000009e])]
def c390:=ck 12 0x280380046c0000c23 (s 0x140 [(2,g 0x264 [0x702734069ab35468,0x802834069ab35467,0x9029ab0437635468]),(3,s 0x132 [(5,g 0x465 [0x702374069ab13865,0x802384069ab13765,0x902376049ab13865]),(7,f 0x2354069ab13867),(8,f 0x2354069ab13768)]),(5,g 0x261 [0x702734069ab15386,0x802834069ab15376,0x9029ab0437615386])]) [(c304,[0x2d]),(c183,[0xde3203c,0xee2204b]),(c275,[0x2e,0xf102f]),(c286,[0x3d,0x4c,0xf103e,0xf104d]),(c266,[0x6a,0x79,0xf106b,0xf107a]),(c333,[0x88,0xf1089]),(c335,[0x97,0xf1098]),(c189,[0xf1000ddd3338a]),(c337,[0x99]),(c208,[0xf1ddd333a8]),(c368,[0xe0200ddd3245e,0xe0200ddd2255f]),(c206,[0xf1000ddd3248b,0xf1000ddd2258c]),(c373,[0x9a,0xf100009b]),(c374,[0xf1ddd324a9,0xf1ddd225aa]),(c338,[0x9d,0xf100000009e]),(c46,[0xf1e11000000ac,0xf1e02000000ad])]
def c391:=ck 12 0x211280051c0000c23 (s 0x180 [(2,s 0x843 [(0,g 0x78 [0x204536083ab27698,0x402896083ab35476,0xb0289604538367ba]),(2,g 0x270 [0x4063ab0769835478,0x606987083ab24536,0x8063ab0769824538]),(5,f 0x2876083ab35896),(7,f 0x2896083ab35476),(9,f 0x2876083ab35496)]),(7,s 0x849 [(0,f 0x2176043ab35496),(3,f 0x2176083ab35496),(5,g 0x98 [0x2063ab1296734985,0x402176043ab35896,0xb0217634985369ba])]),(9,s 0x847 [(0,f 0x2196043ab35476),(3,f 0x2196083ab35476),(5,g 0x78 [0x2063ab1276934785,0x402196043ab35876,0xb0219634785367ba])])]) [(c101,[0xde3203c,0xee2204b,0xf10000000f12e,0xf1000000ff22f]),(c189,[0x78,0xf1000ddd3337b]),(c287,[0x3d,0x4c,0xf103e,0xf104d]),(c130,[0x6a,0xf1000000088,0xf106b,0xf10000f1089,0xf1000ddd3336d,0xf1f10ddd3338b,0xf1000ddd2436e,0xf1f10ddd2438c]),(c206,[0x79,0xf107a,0xf1000ddd3337c,0xf1000ddd2437d]),(c207,[0xf197,0xff298,0xddd324a9,0xddd225aa]),(c46,[0xd0f40ddd3339d,0xe0f30000000ac,0xde140ddd3339f,0xee130000000ae]),(c81,[0xf100000009e,0xf10ddd333ad])]
def c375:=ck 11 0x12e00698000623 (s 0x140 [(2,g 0x264 [0x7027860453a34698,0x8028760453a34698,0x9029860453a34678]),(3,g 0x182 [0x6028760453a13896,0x7028960453a13867,0x9028760453a13869]),(5,s 0x21 [(4,g 0x482 [0x60153a0287634698,0x70153a0289634768,0x90153a0287634968]),(6,g 0x840 [0x60153a0267834698,0x70153a0269834768,0x90153a0267834968]),(10,g 0x581 [0x60187602a3435698,0x70189602a3435768,0x90187602a3435968])])]) [(c20,[0xf1be1330003c,0xf1bd1430004b,0xf18b1143312e,0xf18a1143322f]),(c259,[0x3d,0x4c,0xf103e,0xf104d]),(c50,[0x8aa0007586a,0x9ba00055888,0x99a0007586b,0xaaa00055889,0xbddddd7766d,0xcedddd5768b,0xccdddd7766e,0xdddddd5768c]),(c32,[0x8121000e5179,0x7121000e527a,0xb110ddd1745e,0xa110ddd1755f]),(c165,[0xe110000009d,0xee130000009f])]
def c392:=ck 12 0x11680070c0000c23 (s 0x140 [(2,g 0x584 [0x30243b048763896a,0x70243b048963576a,0x90243b048763596a]),(3,g 0x182 [0x3028760453b3896a,0x7028960453b13a67,0x9028760453b13a69]),(5,s 0x24 [(1,g 0x482 [0x30153b028763896a,0x70153b028963476a,0x90153b028763496a]),(6,g 0x581 [0x30243b126783896a,0x70243b126983576a,0x90243b126783596a]),(11,g 0x482 [0x30287612b353896a,0x70289612b353476a,0x90287612b353496a])])]) [(c185,[0xde3203c,0xee2204b]),(c347,[0x78]),(c276,[0x2e,0xf102f]),(c288,[0x3d,0x4c,0xf103e,0xf104d]),(c268,[0x6a,0xf1000000088,0xf106b,0xf10000f1089]),(c330,[0x79,0xf107a]),(c182,[0x72111000e5197,0x62111000e5298]),(c300,[0x6c,0xf100000008a]),(c337,[0x7b]),(c370,[0xf1000ddd3245e,0xf1000ddd2255f]),(c301,[0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c373,[0xf10007c,0xff20007d]),(c46,[0xffe31000000ac,0xdfe33000000ae]),(c375,[0x9e]),(c81,[0xff2ddd333ad])]
def c339:=ck 11 0x1ba00438000447 (s 0x140 [(2,f 0x2453043676987a),(3,g 0x27 [0x101354027636987a,0x302354127636987a,0x402453127636987a]),(5,f 0x2153043676987a)]) [(c39,[0x87,0xf1ddd3337b]),(c224,[0x3d,0x4c,0xf103e,0xf104d]),(c31,[0xf15b,0xff25c,0xf10ddd3246d,0xf10ddd2256e]),(c40,[0xf8ba00086679,0xf9aa0008667a,0xecedddd8578b,0xedddddd8578c]),(c91,[0x88,0xf1089,0xf1ddd3337c,0xf1ddd2437d]),(c79,[0x9020000f6097,0x802000006098,0xc111ddd2539a,0xb111ddd3539b])]
def c376:=ck 11 0x32e00438000607 (s 0x41 [(2,s 0x1a4 [(0,g 0x658 [0x401243358764698a,0x701243358964578a,0x901243358764598a]),(2,g 0x564 [0x70342a357864698a,0x80342a358764698a,0x90342a359864678a]),(8,g 0x826 [0x40354a1267834896,0x70354a1269824367,0x90354a1267824369])]),(5,g 0x658 [0x21430678a35896,0x7021430578a35896,0x9021430598a35876]),(10,g 0x658 [0x402143358764698a,0x702143358964578a,0x902143358764598a])]) [(c39,[0xf10000000069,0xd21000000087]),(c260,[0x3d,0x4c,0xf103e,0xf104d]),(c55,[0xf15b,0xff25c]),(c40,[0xf100000006a,0x88,0xf10000f106b,0xf1089]),(c188,[0xf100000079,0xf1000f107a]),(c50,[0xd12ddd3336d,0xe02ddd3338b,0xd12ddd2436e,0xe02ddd2438c]),(c67,[0xb121ddd4337c,0xa121ddd4437d]),(c76,[0xe02ddd3339a,0xe02ddd2439b])]
def c377:=ck 11 0x33a00438000487 (s 0x41 [(2,s 0x174 [(2,g 0x394 [0x8a692498735476,0x5036a82496745987,0x8036a82496735478]),(6,g 0x659 [0x1036a81243545987,0x4035981243646a87,0xa035981243645a87]),(8,g 0x645 [0x203698126a834765,0x9036a81249834765,0xa03698124a834765])]),(5,s 0x678 [(3,g 0x856 [0x30214305698376a8,0x902143056a835967,0xa021430569835a67]),(9,f 0x2143053686798a),(10,f 0x21430536867a89)]),(8,s 0x678 [(3,g 0x856 [0x30214337698456a8,0x90214335967456a8,0xa0214335a6745698]),(9,f 0x2143354866798a),(10,f 0x21433548667a89)])]) [(c261,[0x3d,0x4c,0xf103e,0xf104d]),(c95,[0xf15b,0xff25c,0xf1ddd3247c,0xf1ddd2257d]),(c45,[0x81e3000f706a,0x82f1000f7088,0x91f1000f7097,0x71e30000706b,0x72f100007089,0x81f100007098,0xb103ddd2536d,0xb211ddd2538b,0xc111ddd2539a,0xa103ddd3536e,0xa211ddd3538c,0xb111ddd3539b])]
def c393:=ck 12 0x211680041c0000c07 (s 0x483 [(5,s 0x178 [(0,f 0x2183076ab35896),(2,g 0x85 [0x201835036ab27698,0x90183502763096ab,0xb0183502763698ba]),(6,f 0x16ab0218335896)]),(7,s 0x918 [(0,f 0x2183096ab35476),(2,g 0x689 [0x1016ab0298335476,0x701892036ab35478,0xa01892038ab35476]),(6,f 0x16ab0218335476)]),(9,s 0x718 [(0,f 0x2183076ab35496),(2,g 0x687 [0x1016ab0278335496,0x901872036ab35498,0xa01872038ab35496]),(6,f 0x16ab0218335496)])]) [(c164,[0xf1000000069,0x87]),(c208,[0xf100000078]),(c289,[0x3d,0x4c,0xf103e,0xf104d]),(c369,[0xf10000000f15b,0xf1000000ff25c]),(c302,[0xf100000006a,0x88,0xf10000f106b,0xf1089]),(c374,[0xf100000079,0xf1000f107a]),(c207,[0x97,0xf1098]),(c212,[0xf10f1ddd3337b]),(c269,[0xf1f10ddd3336d,0xf1000ddd3338b,0xf1f10ddd2436e,0xf1000ddd2438c]),(c331,[0xf10f1ddd3337c,0xf10f1ddd2437d]),(c182,[0xa2111ddd2539a,0x92111ddd3539b]),(c201,[0xddd324a9,0xddd225aa]),(c339,[0xac,0xe020000000ae]),(c376,[0x9e]),(c377,[0xad])]
def c340:=ck 11 0x1fa00418000523 (s 0x130 [(2,s 0x473 [(5,f 0x2376035796987a),(6,f 0x2379035466987a),(8,g 0xa57 [0x30237603a6945798,0x402376035794896a,0x6023560376945798]),(9,f 0x2376035496987a),(10,g 0x857 [0x302379038964576a,0x402376035794896a,0x902359037964576a])]),(4,s 0x741 [(5,f 0x2176035796987a),(6,f 0x2179035466987a),(8,g 0xa54 [0x30217603a694897a,0x602176035694897a,0x702176035794896a]),(9,f 0x2176035496987a),(10,g 0x854 [0x302176038794896a,0x702176035794896a,0x902179035964876a])]),(5,s 0x751 [(4,f 0x2176034796987a),(6,f 0x2179034566987a),(8,g 0xa45 [0x30217603a695897a,0x602176034695897a,0x702176034795896a]),(9,f 0x2176034596987a),(10,g 0x845 [0x302176038795896a,0x702176034795896a,0x902179034965876a])])]) [(c211,[0x2d,0x3c,0x4b]),(c158,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c172,[0xe1100000f16a,0xe110000ff26b]),(c146,[0x9aa00058679,0xfa9b00075797,0x8ba0005867a,0xf99c00075798]),(c39,[0xe1f2ddd3335d,0xddd3338a,0xe1f2ddd3245e,0xddd3248b,0xe1f2ddd2255f,0xddd2258c]),(c174,[0xe110ddd3336c,0xe110ddd3246d,0xe110ddd2256e]),(c165,[0xd030000007b,0xf10000000099,0xd030f10007c,0xf1000f10009a,0xd03ff20007d,0xf100ff20009b])]
def c403:=ck 12 0x1d680040c0000c23 (s 0x3b0 [(4,s 0x140 [(2,f 0x245304b766987a),(5,f 0x215304b766987a),(11,g 0x5b7 [0x102153045766987a,0x3021b3045766987a,0x4021b4035766987a])]),(5,s 0x150 [(2,f 0x254305b766987a),(4,f 0x214305b766987a),(11,g 0x4b7 [0x102143054766987a,0x3021b3054766987a,0x5021b5034766987a])]),(7,s 0x140 [(2,f 0x2453043766987a),(3,g 0x26 [0x101354026736987a,0x302354126736987a,0x402453126736987a]),(5,f 0x2153043766987a)])]) [(c305,[0x2d,0x3c,0x4b]),(c380,[0x78]),(c225,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c139,[0xdf2aa0008516a,0xdf29a0008526b]),(c364,[0x79,0xf107a]),(c386,[0xf1000000088,0xf10000f1089]),(c59,[0x72021000e5197,0x62021000e5298]),(c336,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c300,[0x6c,0xf10006d,0xff20006e]),(c338,[0x7b,0xf10007c,0xff20007d]),(c372,[0xf100000008a,0xf100f10008b,0xf10ff20008c]),(c46,[0xd0f40ddd33399,0xd0f40ddd3249a,0xd0f40ddd2259b]),(c339,[0xf1f1000000a8,0xf1f10f1000a9,0xf1f1ff2000aa]),(c340,[0xae])]
def c404:=ck 12 0x219680040c0000863 (s 0x130 [(2,s 0x483 [(5,g 0x63 [0x206ab72387635896,0x90238906ab735876,0xa02387067ba35896]),(7,s 0x698 [(0,g 0x2b7 [0x3547096ab23867,0x30276903547386ab,0xa02769035472386a]),(7,f 0x238603547697ba),(10,f 0x23860354767ba9)]),(9,g 0xb57 [0x30238703ba645769,0x40235703876496ab,0xa023570387645a69])]),(4,s 0x841 [(5,g 0x609 [0x20358906ab712678,0x30218906ab735876,0xa0218703589067ba]),(7,g 0x1b2 [0x702ba60354717698,0x802b7603547698ba,0xa02b76035471896a]),(9,g 0x5b3 [0x40218703b76496ab,0x70218703ba645769,0xa0218703b7645a69])]),(5,s 0x851 [(4,g 0x609 [0x20348906ab712678,0x30218906ab734876,0xa0218703489067ba]),(7,g 0x1b2 [0x702ba60345717698,0x802b7603457698ba,0xa02b76034571896a]),(9,g 0x4b3 [0x50218703b76596ab,0x70218703ba645967,0xa0218703b764596a])])]) [(c306,[0x2d,0x3c,0x4b]),(c226,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c59,[0x7f140000f6079,0x7e331000f5088,0x72021000f5097,0x81110000f60a6,0x6f1400000607a,0x6e33100005089,0x6202100005098,0x71110000060a7]),(c164,[0xf1000ddd3335d,0xf10ddd3336c,0xf1000ddd3245e,0xf10ddd3246d,0xf1000ddd2255f,0xf10ddd2256e]),(c46,[0xf1d210000007b,0xf100000008a,0xd0f4000000099,0xffe31000000a8,0xf1d210f10007c,0xf100f10008b,0xd0f400f10009a,0xffe310f1000a9,0xf1d21ff20007d,0xf10ff20008c,0xd0f40ff20009b,0xffe31ff2000aa]),(c340,[0xee3100000009e,0xe020000000ae])]
def c407:=ck 12 0x231380040c0000c23 (s 0x71 [(2,s 0x132 [(4,g 0x953 [0x4068ab1496723987,0x6068ab1456723987,0x8068ab1458723967]),(5,g 0x943 [0x5068ab1596723987,0x6068ab1546723987,0x8068ab1548723967]),(7,g 0x493 [0x5068ab2396735987,0x6068ab2398735467,0x8068ab2396735487])]),(8,s 0x936 [(4,g 0x5b3 [0x217605498368ab,0x4021760863b498ab,0xa021760863b45a89]),(5,g 0x4b3 [0x217604598368ab,0x5021760863b598ab,0xa021760863b4598a]),(8,g 0x4b3 [0x217604538368ab,0x5021760835b368ab,0xa021760863b354a8])]),(11,s 0x936 [(4,g 0x5b3 [0x4021763687b498ab,0x702176368ab45789,0xa021763687b45a89]),(5,g 0x4b3 [0x5021763687b598ab,0x702176368ab45987,0xa021763687b4598a]),(8,g 0x4b3 [0x50217635b78368ab,0x70217635478368ab,0xa02176354a83687b])])]) [(c342,[0x2d,0x3c,0x4b]),(c262,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c327,[0x6a,0xf1000000088,0xf106b,0xf10000f1089]),(c139,[0xf10000000f179,0xf1000000ff27a]),(c388,[0x97,0xf1098]),(c212,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c271,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c189,[0xf1000ddd3337b,0xf1000ddd3247c,0xf1000ddd2257d]),(c375,[0x99,0xf10009a,0xff20009b]),(c376,[0xddd333a8,0xddd324a9,0xddd225aa]),(c340,[0xfe210000000ac,0xd0210000000ae])]
def c408:=ck 12 0x71680040c0000c23 (s 0x130 [(2,s 0x473 [(5,g 0x93 [0x206a8b2376935789,0x80237806a8b35769,0xb023763578969b8a]),(6,g 0x629 [0x30298b0354636a87,0x40245306a8b23789,0xa0298b035462378a]),(8,g 0x632 [0x5026730698b456a8,0x90267306a8b35489,0xa026730698b3548a])]),(4,s 0x741 [(5,g 0x98 [0x20357806a8b12967,0x30217806a8b35769,0xb021760357869b8a]),(6,g 0x261 [0x4024530698b16a87,0x90298b0354616a87,0xa02a8b0354616987]),(8,g 0x365 [0x7021730698b456a8,0x9021760398b456a8,0xa0217603a8b45698])]),(5,s 0x751 [(4,g 0x98 [0x20347806a8b12967,0x30217806a8b34769,0xb021760347869b8a]),(6,g 0x261 [0x5025430698b16a87,0x90298b0345616a87,0xa02a8b0345616987]),(8,g 0x364 [0x7021730698b458a6,0x9021760398b458a6,0xa0217603a8b45896])])]) [(c343,[0x2d,0x3c,0x4b]),(c263,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c100,[0x6a,0xf1000000088,0xf1000000097,0xf106b,0xf10000f1089,0xf10000f1098]),(c363,[0x79,0xf107a]),(c371,[0xf1000ddd3335d,0xf1000ddd3245e,0xf1000ddd2255f]),(c81,[0x6c,0xf100000008a,0xf1000000099,0xf10006d,0xf100f10008b,0xf100f10009a,0xff20006e,0xf10ff20008c,0xf10ff20009b]),(c337,[0x7b,0xf10007c,0xff20007d]),(c377,[0xe02000000a8,0xe020f1000a9,0xe02ff2000aa])]
def c409:=ck 12 0x251680040c00008a3 (s 0x130 [(2,g 0x473 [0x50237603578698ba,0x60237803546698ba,0x80237603548698ba]),(4,g 0x741 [0x50217603578698ba,0x60217803546698ba,0x80217603548698ba]),(5,g 0x751 [0x40217603478698ba,0x60217803456698ba,0x80217603458698ba])]) [(c344,[0x2d,0x3c,0x4b]),(c264,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c328,[0x6a,0xf1000000088,0xf106b,0xf10000f1089]),(c100,[0xf100000f197,0xff20000f1a6,0xf10000ff298,0xff2000ff2a7]),(c208,[0xf1000ddd3335d,0xf1ddd3337b,0xf1000ddd3245e,0xf1ddd3247c,0xf1000ddd2255f,0xf1ddd2257d]),(c272,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c81,[0xf10ddd33399,0xff2ddd333a8,0xf10ddd3249a,0xff2ddd324a9,0xf10ddd2259b,0xff2ddd225aa])]
def c410:=ck 13 0x28109a00040600001823 (s 0x130 [(2,s 0x8c0 [(7,g 0x493 [0x5023960359867cba,0x6023980354667cba,0x8023960354867cba]),(9,g 0x473 [0x5023760357869cba,0x6023780354669cba,0x8023760354869cba]),(11,g 0x473 [0x50237603578698ba,0x60237803546698ba,0x80237603548698ba])]),(4,s 0x4b1 [(5,g 0x182 [0x702896035bc176ab,0x902876035bc196ab,0xb02876035bc698ba]),(10,g 0x584 [0x3021bc038764896a,0x7021bc035764896a,0x9021bc035964876a]),(12,g 0x18b [0x2028760354c698ba,0x7021760354c698ba,0x9021960354c678ba])]),(5,s 0x5b1 [(4,g 0x182 [0x702896034bc176ab,0x902876034bc196ab,0xb02876034bc698ba]),(10,g 0x485 [0x3021bc038765896a,0x7021bc034765896a,0x9021bc034965876a]),(12,g 0x18b [0x2028760345c698ba,0x7021760345c698ba,0x9021960345c678ba])])]) [(c378,[0x2d,0x3c,0x4b]),(c405,[0x78]),(c290,[0x2e,0x3d,0x4c,0xf102f,0xf103e,0xf104d]),(c362,[0x6a,0xf1000000088,0xf106b,0xf10000f1089]),(c399,[0x79,0xf107a]),(c400,[0x97,0xf1098]),(c401,[0xa6,0xf10a7]),(c389,[0xe02000ddd3335d,0xe02000ddd3245e,0xe02000ddd2255f]),(c303,[0x6c,0xf100000008a,0xf10006d,0xf100f10008b,0xff20006e,0xf10ff20008c]),(c390,[0x7b,0xf10007c,0xff20007d]),(c391,[0x99,0xf10009a,0xff20009b]),(c392,[0xa8,0xf1000a9,0xff2000aa]),(c393,[0xddd333b7,0xddd324b8,0xddd225b9]),(c403,[0xac,0xe020000000ae]),(c404,[0xbb,0xe020000000bd]),(c407,[0x9e]),(c408,[0xad]),(c409,[0xbc])]
end BHP.FiveGame.Packed
open BHP.FiveGame.Packed
open SimpleGraph AlspachConjecture
open scoped Classical
theorem AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_case4Proof : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4:=c410.property
end OMACombCase4
theorem omp1 : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.H1:=
  OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.main OMACombCase1.AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_case1Proof OMACombCase2.AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_case2Proof OMACombCase3.AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_case3Proof OMACombCase4.AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_case4Proof
end OMAOuterCase1
namespace OMAOuterCase2
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
def aB (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base:=f c.base
  walk:=c.walk.map f
  isCycle:=(Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle
theorem bZ (f : G →g H) (hf : Function.Injective f) (C : Ms (Cycle G)) :
    lengths (C.map (aB f hf)) = lengths C:=by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk
open Classical in
noncomputable def coverage (C : Ms (Cycle G)) (e : Sym2 V) : ℕ:=
  (C.filter fun c => e ∈ c.edges).card
theorem aj [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Ms (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset,coverage C e = 1:=by
  have h : dv = (fun x y => Classical.propDecidable (x = y)):=Subsingleton.elim _ _
  subst dv
  rfl
open Classical in
theorem aV (c : Cycle G) (C : Ms (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e:=by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage,h,Nat.add_comm]
theorem cc (C D : Ms (Cycle G)) (e : Sym2 V) :
    coverage (C+D) e = coverage C e + coverage D e:=by
  classical simp [coverage]
theorem bF [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f : G →g H) (hf : Function.Injective f) {C : Ms (Cycle G)}
    (hC : IsCycleDecomposition G C) (e : Sym2 W) :
    coverage (C.map (aB f hf)) e =
      (open Classical in if ∃ d ∈ G.edgeSet,d.map f = e then 1 else 0):=by
  classical
  rw [coverage,Multiset.filter_map,Multiset.card_map]
  split_ifs with he
  · obtain ⟨d,hd,rfl⟩:=he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges,aB,Walk.edges_map,Sym2.map.injective hf]
  · suffices h : (C.filter ((fun c => e ∈ c.edges) ∘ aB f hf)) = 0 by rw [h]; rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e ∈ (c.walk.map f).edges at hc
    rw [Walk.edges_map,List.mem_map] at hc
    obtain ⟨d,hd,rfl⟩:=hc
    exact he ⟨d,c.walk.edges_subset_edgeSet hd,rfl⟩
open Classical in
noncomputable def indexedFamily {ι : Type*} [Fintype ι] (f : ι->Cycle G) :
    Ms (Cycle G):=Finset.univ.val.map f
open Classical in
theorem cv {ι : Type*} [Fintype ι] (f : ι->Cycle G) (e : Sym2 V) :
    coverage (indexedFamily f) e = (Finset.univ.filter (fun i => e ∈ (f i).edges)).card:=by
  simp [coverage,indexedFamily,Multiset.filter_map,Finset.card]
theorem dh {ι : Type*} [Fintype ι] (f : ι->Cycle G) {k : ℕ}
    (h : ∀ i,(f i).length = k) :
    lengths (indexedFamily f) = Multiset.replicate (Fintype.card ι) k:=by
  classical
  simp [lengths,indexedFamily,Multiset.map_map,h]
open Classical in
theorem bo [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r : V ≃ W)
    (hr : ∀ x y,G.Adj x y ↔ H.Adj (r x) (r y))
    {a : Ms ℕ} {C : Ms (Cycle G)} (hc : IsCycleDecomposition G C)
    (hl : lengths C = a) :
    ∃ D : Ms (Cycle H),IsCycleDecomposition H D /\ lengths D = a:=by
  classical
  let f : G →g H:=⟨r,fun {x y} h => (hr x y).mp h⟩
  refine ⟨C.map (aB f r.injective),?_,(bZ ..).trans hl⟩
  apply (aj _).mpr
  intro e he
  rw [bF f r.injective hc,if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y),(hr _ _).mpr ?_,?_⟩
    · simpa using (mem_edgeFinset.mp he : H.Adj x y)
    · change s(r (r.symm x),r (r.symm y)) = _
      simp
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
theorem cM {U : Type*} {G : SimpleGraph U} (c : Cycle G) :
    ∃ (x y : U) (P : List (Sym2 U)) (H : Cycle (completeGraph (Option U))),
      x = c.base /\ G.Adj x y /\ s(x,y) ∉ P /\ c.edges = s(x,y) :: P /\
      H.length = c.length+1 /\ H.edges = s(some x,none) :: s(none,some y) :: P.map (Sym2.map some):=by
  obtain ⟨x,w,hw⟩:=c
  cases w with
  | nil => exact (hw.not_nil .nil).elim
  | @cons _ y _ h p =>
    let g : G →g completeGraph (Option U):=⟨some,fun h => Option.some_injective _ |>.ne h.ne⟩
    let rest:=p.map g
    let middle : (completeGraph (Option U)).Walk none (some x):=.cons (v:=some y) (by simp) rest
    let loop : (completeGraph (Option U)).Walk (some x) (some x):=.cons (by simp) middle
    have hp:=(Walk.cons_isCycle_iff p h).mp hw
    have hpath : middle.IsPath:=by
      apply Walk.IsPath.mk'
      change (none :: (p.map g).support).Nodup
      rw [Walk.support_map,List.nodup_cons]
      exact ⟨by simp [g],hp.1.support_nodup.map (Option.some_injective _)⟩
    have hlen : loop.length = (Walk.cons h p).length + 1:=by
      simp [loop,middle,rest]
    have hc : loop.IsCycle:=by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      exact ⟨by simpa [loop] using hpath,by have:=hw.three_le_length; omega⟩
    exact ⟨x,y,p.edges,⟨_,loop,hc⟩,rfl,h,hp.2,rfl,hlen,by simp [Cycle.edges,loop,middle,rest,g]⟩
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G : SimpleGraph V}
theorem bE {C : Ms (Cycle G)} {a : Ms ℕ} {k : ℕ}
    (hl : lengths C = a + {k}) :
    ∃ (c : Cycle G) (D : Ms (Cycle G)),C = c ::ₘ D /\ c.length = k /\ lengths D = a:=by
  have hm : k ∈ lengths C:=by simp [hl]
  obtain ⟨c,hc,hk⟩:=Multiset.mem_map.mp hm
  obtain ⟨D,rfl⟩:=Multiset.exists_cons_of_mem hc
  refine ⟨c,D,rfl,hk,add_left_cancel (a:=({k} : Ms ℕ)) ?_⟩
  simpa only [lengths,Multiset.map_cons,hk,Multiset.singleton_add,add_comm a] using hl
open Classical in
theorem cB [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : Cycle G} {D : Ms (Cycle G)} (hc : IsCycleDecomposition G (c ::ₘ D))
    {e : Sym2 V} (he : e ∈ G.edgeSet) : coverage D e = if e ∈ c.edges then 0 else 1:=by
  classical
  have h:=(aj _).mp hc e (mem_edgeFinset.mpr he)
  by_cases hmem : e ∈ c.edges <;> simp only [coverage,Multiset.filter_cons,hmem,if_true,if_false,Multiset.card_add,
    Multiset.card_singleton,Multiset.card_zero] at h ⊢ <;> omega
def bQ (c : Cycle G) {m : ℕ} (hm : c.length = m) : Fin m ↪ V where
  toFun i:=c.walk.getVert i
  inj':=by
    intro i j h
    apply Fin.ext
    have hl : c.walk.length = m:=hm
    apply c.isCycle.getVert_injOn' _ _ h <;> simp only [Set.mem_ofPred_eq] <;> omega
theorem dg (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m)
    (i : Fin m) :
    bQ c hm (i + 1) = c.walk.getVert (i.val+1):=by
  change c.walk.getVert ((i + 1 : Fin m).val) = _
  have hl : c.walk.length = m:=hm
  have h3:=c.isCycle.three_le_length
  have hone : (1 : Fin m).val = 1:=Nat.mod_eq_of_lt (show 1 < m by omega)
  rw [Fin.val_add,hone]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
  · have hi : i.val+1 = m:=by omega
    rw [hi,Nat.mod_self,← hl,Walk.getVert_zero,Walk.getVert_length]
theorem cA (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m) (e : Sym2 V) :
    e ∈ c.edges ↔ ∃ i : Fin m,s(bQ c hm i,bQ c hm (i+1)) = e:=by
  induction e using Sym2.ind with
  | h u v =>
    change s(u,v) ∈ c.walk.edges ↔ _
    rw [Walk.mk_mem_edges_iff_exists]
    have hl : c.walk.length = m:=hm
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨⟨j,hl ▸ hj⟩,by rwa [dg]⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,hl ▸ i.isLt,by rwa [dg] at hi⟩
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
end BHP
end
section
namespace BHP.Certificate
open SimpleGraph AlspachConjecture
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def walkTo (base : V) : (u : V)->List V->Option (G.Walk u base)
  | u,[] => if h : G.Adj u base then some (.cons h .nil) else none
  | u,v :: vs => if h : G.Adj u v then (walkTo base v vs).map (.cons h) else none
def readCycle : List V->Option (Cycle G)
  | [] => none
  | u :: vs => do
    let w ← walkTo G u u vs
    if h : w.edges.Nodup /\ 0 < w.length /\ w.support.tail.Nodup then
      return ⟨u,w,(Walk.isCycle_def w).mpr ⟨⟨h.1⟩,fun eq => by simp [eq] at h,h.2.2⟩⟩
    else none
def Covers (C : Ms (Cycle G)) : Prop:=
  ∀ x y : V,G.Adj x y->(C.filter fun c => s(x,y) ∈ c.edges).card = 1
instance [Fintype V] (C : Ms (Cycle G)) : Decidable (Covers G C):=
  inferInstanceAs (Decidable (∀ x y : V,G.Adj x y->(C.filter fun c => s(x,y) ∈ c.edges).card = 1))
end BHP.Certificate
end
section
namespace BHP
open SimpleGraph AlspachConjecture
theorem cO {V : Type*} {G : SimpleGraph V} (c d c' d' : Cycle G)
    (h : (c.edges : Ms (Sym2 V)) + d.edges = (c'.edges : Ms (Sym2 V)) + d'.edges)
    (R : Ms (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ d ::ₘ R) e = coverage (c' ::ₘ d' ::ₘ R) e:=by
  classical
  have flag (z : Cycle G) :
      (if e ∈ z.edges then 1 else 0) = (z.edges : Ms (Sym2 V)).count e:=by
    rw [Multiset.coe_count]
    split_ifs with he
    · exact (List.count_eq_one_of_mem (l:=z.edges) z.isCycle.edges_nodup he).symm
    · exact (List.count_eq_zero_of_not_mem he).symm
  have hc:=congrArg (Multiset.count e) h
  simp only [Multiset.count_add] at hc
  simp only [aV,flag,← Nat.add_assoc,hc]
namespace CycleTrade
def poly5 : Cycle (completeGraph (Fin 5)):=
  (Certificate.readCycle (completeGraph (Fin 5)) [0,1,2,3,4]).get (by decide)
theorem pentagon {V : Type*} (f : Fin 5 ↪ V) :
    ∃ c : Cycle (completeGraph V),c.length = 5 /\
      c.edges = [s(f 0,f 1),s(f 1,f 2),s(f 2,f 3),s(f 3,f 4),s(f 4,f 0)]:=by
  let g : completeGraph (Fin 5) →g completeGraph V:=⟨f,fun h => f.injective.ne h⟩
  refine ⟨aB g f.injective poly5,(Walk.length_map ..).trans rfl,?_⟩
  exact (Walk.edges_map ..).trans rfl
end CycleTrade
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G H : SimpleGraph V}
theorem bH (C : Ms (Cycle G))
    (hs : ∀ c ∈ C,∀ e ∈ c.edges,e ∈ H.edgeSet) :
    ∃ D : Ms (Cycle H),lengths D = lengths C /\ ∀ e,coverage D e = coverage C e:=by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H:=
    ⟨c.val.base,c.val.walk.transfer H (hs _ c.property),c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges:=Walk.edges_transfer ..
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length:=Walk.length_transfer ..
  refine ⟨C.attach.map pull,?_,?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ => hl c).trans (C.attach_map_val' _)
  · intro e
    unfold coverage
    rw [Multiset.filter_map,Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val,Multiset.filter_map,Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun c _ => by simp [he]))
theorem bg {C : Ms (Cycle G)} {e : Sym2 V} (hc : 0 < coverage C e) :
    e ∈ G.edgeSet:=by
  classical
  obtain ⟨c,hc⟩:=Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2
open Classical in
theorem bI [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Ms (Cycle G)) (hc : ∀ e,coverage C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Ms (Cycle H),IsCycleDecomposition H D /\ lengths D = lengths C:=by
  classical
  have hdec : dv = (fun x y => Classical.propDecidable (x = y)):=Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet:=by
    by_contra hn
    have hx : 0 < coverage C e:=Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩:=bH C hs
  refine ⟨D,(aj _).mpr (fun e he => ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
theorem dr {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] (f : A ↪ V)
    (h : Fintype.card A + Fintype.card B = Fintype.card V) :
    ∃ q : A ⊕ B ≃ V,∀ a,q (.inl a) = f a:=by
  classical
  let r:=Equiv.ofInjective f f.injective
  let s:=Equiv.Set.sumCompl (Set.range f)
  have hc:=Fintype.card_congr s
  have hr:=Fintype.card_congr r
  rw [Fintype.card_sum] at hc
  let t : B ≃ ((Set.range f)ᶜ : Set V):=Fintype.equivOfCardEq (by omega)
  exact ⟨(r.sumCongr t).trans s,fun _ => rfl⟩
theorem bO {A V : Type*} {G : SimpleGraph A} {H : SimpleGraph V}
    (f : G →g H) (x y : V) :
    (∃ e ∈ G.edgeSet,e.map f = s(x,y)) ↔ ∃ u v,f u = x /\ f v = y /\ G.Adj u v:=by
  constructor
  · rintro ⟨e,he,hf⟩
    induction e using Sym2.ind with
    | h u v =>
      change s(f u,f v) = s(x,y) at hf
      rcases Sym2.eq_iff.mp hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨u,v,rfl,rfl,he⟩
      · exact ⟨v,u,rfl,rfl,G.adj_symm he⟩
  · rintro ⟨u,v,rfl,rfl,h⟩
    exact ⟨s(u,v),h,rfl⟩
def bY {V : Type*} {G : SimpleGraph V} (c : Cycle G) : SimpleGraph V where
  Adj x y:=G.Adj x y /\ s(x,y) ∉ c.edges
  symm:=⟨fun _ _ h => ⟨G.adj_symm h.1,Sym2.eq_swap ▸ h.2⟩⟩
  loopless:=⟨fun x h => G.loopless.irrefl x h.1⟩
open Classical in
theorem cd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : Cycle G} {D : Ms (Cycle G)}
    (hc : IsCycleDecomposition G (c ::ₘ D)) :
    ∃ E : Ms (Cycle (bY c)),IsCycleDecomposition _ E /\ lengths E = lengths D:=by
  classical
  apply bI D
  intro e
  induction e using Sym2.ind with
  | h x y =>
    simp only [mem_edgeSet]
    have had : (bY c).Adj x y ↔ G.Adj x y /\ s(x,y) ∉ c.edges:=Iff.rfl
    simp only [had]
    by_cases ha : G.Adj x y
    · have h:=cB hc (show s(x,y) ∈ G.edgeSet from ha)
      by_cases hcy : s(x,y) ∈ c.edges <;> simp_all
    · have hz : coverage D s(x,y) = 0:=by
        by_contra! h
        exact ha (bg (C:=D) (e:=s(x,y)) (by omega))
      simp [hz,ha]
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
def db (k : ℕ) : Fin k × Bool ≃ Fin (2*k) where
  toFun p:=⟨2*p.1.val+p.2.toNat,by rcases p with ⟨i,b⟩; cases b <;> simp; omega⟩
  invFun x:=(⟨x.val/2,by omega⟩,decide (x.val%2 = 1))
  left_inv:=by
    rintro ⟨i,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b <;> simp; omega
    · cases b <;> simp
  right_inv:=by
    intro i
    apply Fin.ext
    by_cases h : i.val%2 = 1 <;> simp [h] <;> omega
def aK {ι V : Type*} (f : ι × Bool->V) (i : ι) : Sym2 V:=s(f (i,false),f (i,true))
theorem dF {k : ℕ} [NeZero (2*k)] (i : Fin k) :
    db k (i,false) + 1 = db k (i,true):=by
  apply Fin.ext
  have hpos:=i.isLt
  have ho : (1 : Fin (2*k)).val = 1:=Nat.mod_eq_of_lt (show 1 < 2*k by omega)
  rw [Fin.val_add,ho]
  change (2*i.val+0+1) % (2*k) = 2*i.val+1
  rw [Nat.mod_eq_of_lt (by omega)]
theorem cW {V : Type*} {G : SimpleGraph V} (c : Cycle G) {k : ℕ}
    (hl : c.length = 2*k) :
    ∃ f g : Fin k × Bool ↪ V,Set.range f = Set.range g /\
      (∀ e,e ∈ c.edges ↔ (∃ i,aK f i = e) \/ (∃ i,aK g i = e)) /\
      (∀ i j,aK f i ≠ aK g j):=by
  classical
  have hlen : c.walk.length = 2*k:=hl
  have hc:=c.isCycle.three_le_length
  let : NeZero (2*k):=⟨by omega⟩
  let v:=bQ c hl
  let a:=db k
  let b:=a.trans (finRotate (2*k))
  let f:=a.toEmbedding.trans v
  let g:=b.toEmbedding.trans v
  have h0 (i : Fin k) : a (i,false)+1 = a (i,true):=dF i
  have hg (i : Fin k) (z : Bool) : g (i,z) = v (a (i,z)+1):=by
    change v ((finRotate (2*k)) _) = _
    rw [finRotate_apply]
  refine ⟨f,g,?_,?_,?_⟩
  · change Set.range (v ∘ a) = Set.range (v ∘ b)
    rw [Set.range_comp,Set.range_comp,a.surjective.range_eq,b.surjective.range_eq]
  · intro e
    rw [cA c hl]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨⟨j,z⟩,rfl⟩:=a.surjective i
      cases z
      · exact Or.inl ⟨j,by rw [h0] at hi; exact hi⟩
      · apply Or.inr
        refine ⟨j,?_⟩
        rwa [aK,hg,hg,h0]
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨a (i,false),by rw [h0]; rfl⟩
      · exact ⟨a (i,true),by rw [aK,hg,hg,h0]⟩
  · intro i j h
    rw [aK,aK,hg,hg,h0,Sym2.eq_iff] at h
    change (v (a (i,false)) = v (a (j,true)) /\ _) \/
      (v (a (i,false)) = v (a (j,true)+1) /\ v (a (i,true)) = v (a (j,true))) at h
    rcases h with ⟨h,_⟩ | ⟨h,h'⟩
    · have hz:=a.injective (v.injective h)
      exact Bool.false_ne_true (congrArg Prod.snd hz)
    · obtain rfl : i = j:=congrArg Prod.fst (a.injective (v.injective h'))
      have hz:=v.injective h
      rw [← h0] at hz
      have he : (1+1 : Fin (2*k)) = 0:=by
        rw [add_assoc,eq_comm,add_eq_left] at hz
        exact hz
      have ho : (1 : Fin (2*k)).val = 1:=Nat.mod_eq_of_lt (show 1 < 2*k by omega)
      have ht:=congrArg Fin.val he
      rw [Fin.val_add,ho,Nat.mod_eq_of_lt (show 1+1 < 2*k by omega)] at ht
      exact (by decide : (2 : ℕ) ≠ 0) ht
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
def aP (ι : Type*) : SimpleGraph (Option (ι × Bool)) where
  Adj u v:=match u,v with
    | none,none => False
    | some p,some q => p.1 = q.1 /\ p.2 ≠ q.2
    | _,_ => True
  symm:=⟨by rintro (_|p) (_|q) h <;> first | trivial | exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless:=⟨by rintro (_|p) h; exact h; exact h.2 rfl⟩
def cN {ι : Type*} (i : ι) : Cycle (aP ι) where
  base:=none
  walk:=Walk.cons (G:=aP ι) (v:=some (i,false)) trivial
    (Walk.cons (G:=aP ι) (v:=some (i,true)) ⟨rfl,Bool.false_ne_true⟩
      (Walk.cons (G:=aP ι) (v:=none) trivial Walk.nil))
  isCycle:=by
    rw [Walk.isCycle_def,Walk.isTrail_def]
    refine ⟨?_,(fun h => by cases h),?_⟩
    · change ([s(none,some (i,false)),s(some (i,false),some (i,true)),
        s(some (i,true),none)] : List (Sym2 (Option (ι × Bool)))).Nodup
      simp
    · change [some (i,false),some (i,true),none].Nodup
      simp
theorem bU {ι : Type*} (i : ι) : (cN i).edges =
    [s(none,some (i,false)),s(some (i,false),some (i,true)),s(some (i,true),none)]:=rfl
open Classical in
theorem cy (ι : Type*) [Fintype ι] :
    IsCycleDecomposition (aP ι) (indexedFamily cN):=by
  classical
  apply (aj _).mpr
  intro e
  induction e using Sym2.ind with
  | h p q =>
    intro he
    have hh : (aP ι).Adj p q:=mem_edgeFinset.mp he
    rw [cv]
    cases p with
    | none =>
      cases q with
      | none => exact hh.elim
      | some q =>
        obtain ⟨j,b⟩:=q
        cases b <;> simp [bU,Finset.filter_eq]
    | some p =>
      obtain ⟨i,b⟩:=p
      cases q with
      | none => cases b <;> simp [bU,Finset.filter_eq]
      | some q =>
        obtain ⟨j,c⟩:=q
        change i = j /\ b ≠ c at hh
        obtain ⟨rfl,hbc⟩:=hh
        cases b <;> cases c <;> simp_all [bU,Finset.filter_eq]
def au {ι V : Type*} (f : ι × Bool->V) : Option V->Option V->Prop
  | none,none => False
  | none,some x | some x,none => x ∈ Set.range f
  | some x,some y => ∃ i,aK f i = s(x,y)
open Classical in
theorem dw {ι V : Type*} [Fintype ι] (f : ι × Bool ↪ V) :
    ∃ T : Ms (Cycle (completeGraph (Option V))),
      lengths T = Multiset.replicate (Fintype.card ι) 3 /\
        ∀ x y,coverage T s(x,y) = if au f x y then 1 else 0:=by
  classical
  let g : aP ι →g completeGraph (Option V):=
    ⟨Option.map f,fun h => (Option.map_injective f.injective).ne h.ne⟩
  have hg : Function.Injective g:=Option.map_injective f.injective
  refine ⟨(indexedFamily cN).map (aB g hg),?_,?_⟩
  · exact (bZ ..).trans (dh _ (fun _ => rfl))
  · intro x y
    rw [bF g hg (cy ι)]
    simp only [bO]
    congr 1
    apply propext
    change (∃ u v : Option (ι × Bool),u.map f = x /\ v.map f = y /\ (aP ι).Adj u v) ↔ _
    cases x with
    | none =>
      cases y with
      | none => simp [aP,au]
      | some y => simp [Option.exists,aP,au,Set.mem_range]
    | some x =>
      cases y with
      | none => simp [Option.exists,aP,au,Set.mem_range]
      | some y =>
        simp only [Option.exists,Option.map,reduceCtorEq,false_and,and_false,exists_false,
          false_or,Option.some.injEq,au]
        constructor
        · rintro ⟨⟨i,b⟩,⟨j,c⟩,rfl,rfl,h⟩
          change i = j /\ b ≠ c at h
          obtain ⟨rfl,h⟩:=h
          cases b <;> cases c <;> first | contradiction | exact ⟨_,rfl⟩ | exact ⟨_,Sym2.eq_swap⟩
        · rintro ⟨i,h⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,_,rfl,rfl,⟨rfl,Bool.false_ne_true⟩⟩
          · exact ⟨_,_,rfl,rfl,⟨rfl,Ne.symm Bool.false_ne_true⟩⟩
end BHP
end
section
namespace BHP
open SimpleGraph
def cx {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (completeGraph (Fin m)).Subgraph where
  verts:=Set.univ
  Adj x y:=(q x).1 = (q y).1 /\ (q x).2 ≠ (q y).2
  adj_sub:=by intro x y h he; subst y; exact h.2 rfl
  edge_vert:=by simp
  symm:=⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
theorem cC {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (cx q).IsPerfectMatching:=by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  refine ⟨q.symm ((q x).1,!(q x).2),?_,?_⟩
  · change (q x).1 = _ /\ (q x).2 ≠ _
    simp
  · intro y hy
    change (q x).1 = (q y).1 /\ (q x).2 ≠ (q y).2 at hy
    apply q.injective
    rw [q.apply_symm_apply]
    exact Prod.ext hy.1.symm (by cases h : (q x).2 <;> cases h' : (q y).2 <;> simp_all)
theorem cD {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) :
    ∃ e : Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q,I.Adj (e p) (e q) ↔ p.1 = q.1 /\ p.2 ≠ q.2:=by
  classical
  let mate (u : Fin n):=(Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u) : I.Adj u (mate u):=(Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u) : mate (mate u) = u:=hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u) : u ≠ mate u:=I.adj_sub (hm u)
  let R:={u : Fin n // u < mate u}
  let label : R × Bool->Fin n:=fun (u,b) => if b then mate u else u
  have inject : Function.Injective label:=by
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
  have surject : Function.Surjective label:=by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩,false),rfl⟩
    · exact ⟨(⟨mate u,by rwa [hi]⟩,true),hi u⟩
  let e:=Equiv.ofBijective label ⟨inject,surject⟩
  have hcard:=Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hcard
  let r : Fin (n/2) ≃ R:=Fintype.equivOfCardEq (by simp only [Fintype.card_fin]; omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e,?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c)) ↔ i = j /\ b ≠ c
  have other : mate (label (r i,b)) = label (r i,!b):=by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h':=hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha:=@inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha),by
      have:=congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl,h⟩
    have hb : c = !b:=by cases b <;> cases c <;> simp_all
    rw [hb,← other]
    exact hm _
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
def aF (n : ℕ):=if Odd n then n.choose 2 else n.choose 2 - n / 2
open Classical in
def aE (n : ℕ) (a : Ms ℕ) : Prop:=
  (Odd n->∃ C : Ms (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C /\ lengths C = a) /\
  (Even n->∀ I : (completeGraph (Fin n)).Subgraph,I.IsPerfectMatching->
    ∃ C : Ms (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C /\ lengths C = a)
def cX (n : ℕ) : Prop:=
  ∀ a : Ms ℕ,(∀ x ∈ a,3 ≤ x /\ x ≤ n)->a.sum = aF n->aE n a
structure IsAncestorList (n : ℕ) (a : Ms ℕ) : Prop where
  bounds : ∀ x ∈ a,3 ≤ x /\ x ≤ n
  total : a.sum = aF n
  middle : (a.filter (fun x => 6 ≤ x /\ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5->2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5->3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4->1 ≤ a.count 5->3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4->∀ x,n ≤ x + 2->x < n->a.count x = 0
  five_gap : 1 ≤ a.count 5->∀ x,n ≤ x + 4->x < n->a.count x = 0
end BHP
end
section
namespace BHP
theorem bX {n : ℕ} (hn : 3 ≤ n) :
    (Odd n->
      aF n = aF (n-1) + 3*((n-1)/2) /\
      aF n = aF (n-2) + (2*n-3)) /\
    (Even n->
      aF n = aF (n-1) + (n-2)/2 /\
      aF n = aF (n-2) + 2*(n-2)):=by
  have h1:=Nat.choose_succ_succ (n-1) 1
  have h2:=Nat.choose_succ_succ (n-2) 1
  rw [show (n-1).succ = n by omega] at h1
  rw [show (n-2).succ = n-1 by omega] at h2
  simp only [show Nat.succ 1 = 2 by rfl,Nat.choose_one_right] at h1 h2
  have hl : (n-1) ≤ n.choose 2:=by omega
  have hx : (n-2) ≤ (n-1).choose 2:=by omega
  have h3:=Nat.choose_succ_succ (n-3) 1
  rw [show (n-3).succ = n-2 by omega] at h3
  simp only [show Nat.succ 1 = 2 by rfl,Nat.choose_one_right] at h3
  constructor
  · intro ho
    obtain ⟨k,hk⟩:=ho
    simp only [aF,if_pos (show Odd n from ⟨k,hk⟩),
      if_neg (show ¬ Odd (n-1) by rintro ⟨j,hj⟩; omega),
      if_pos (show Odd (n-2) from ⟨k-1,by omega⟩)]
    omega
  · intro he
    obtain ⟨k,hk⟩:=he
    simp only [aF,if_neg (show ¬ Odd n by rintro ⟨j,hj⟩; omega),
      if_pos (show Odd (n-1) from ⟨k-1,by omega⟩),
      if_neg (show ¬ Odd (n-2) by rintro ⟨j,hj⟩; omega)]
    omega
end BHP
end
section
namespace BHP
theorem prepare {n p : ℕ} {a : Ms ℕ} (ha : IsAncestorList n a)
    (hh : a.count n = 1) (hold : cX p) (removed extra : Ms ℕ)
    (hr : removed ≤ a) (hn : n ∈ removed)
    (hu : ∀ x ∈ a,x < n->x ≤ p) (hx : ∀ x ∈ extra,3 ≤ x /\ x ≤ p)
    (hs : aF n + extra.sum = aF p + removed.sum) :
    ∃ b,a = b + removed /\ aE p (b + extra):=by
  let b:=a - removed
  have hb : b + removed = a:=tsub_add_cancel_of_le hr
  refine ⟨b,hb.symm,hold _ ?_ ?_⟩
  · intro x hm
    rcases Multiset.mem_add.mp hm with hm | hm
    · have hm' : x ∈ a:=hb ▸ Multiset.mem_add.mpr (.inl hm)
      have hbn : b.count n = 0:=by
        have hc:=congrArg (Multiset.count n) hb
        rw [Multiset.count_add,hh] at hc
        have:=Multiset.count_pos.mpr hn
        omega
      have hne : x ≠ n:=fun eq => Multiset.count_eq_zero.mp hbn (eq ▸ hm)
      have h:=ha.bounds x hm'
      exact ⟨h.1,hu x hm' (by omega)⟩
    · exact hx _ hm
  · have h:=(congrArg Multiset.sum hb).trans ha.total
    rw [Multiset.sum_add] at h ⊢
    omega
theorem enough {n c d t : ℕ} {a : Ms ℕ} (hc : c ≠ n) (hd : d ≠ n)
    (hcd : c ≠ d) (ht : t ≤ a.count c) (hd' : 1 ≤ a.count d) (hn : 1 ≤ a.count n) :
    Multiset.replicate t c + {d} + {n} ≤ a:=by
  apply Multiset.le_iff_count.mpr
  intro x
  simp only [Multiset.count_add,Multiset.count_replicate,Multiset.count_singleton]
  split_ifs <;> subst_vars <;> omega
end BHP
end
section
namespace BHP.HamTrianglePentagon
open SimpleGraph AlspachConjecture
def parts (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj a b:=a.1 ≠ b.1
  symm:=⟨fun _ _ h => h.symm⟩
  loopless:=⟨fun _ h => h rfl⟩
def mate {k} (p : Fin k × Bool):=(p.1,!p.2)
def cZ {k} (x y : Fin k × Bool) : List (Sym2 (Option (Fin k × Bool))):=
  [s(none,some (mate x)),s(some (mate x),some x),s(some x,some y),
   s(some y,some (mate y)),s(some (mate y),none)]
theorem patch {k} (x y : Fin k × Bool) (hxy : x.1 ≠ y.1) :
    ∃ c : Cycle (completeGraph (Option (Fin k × Bool))),c.length = 5 /\ c.edges = cZ x y:=by
  let f : Fin 5->Option (Fin k × Bool):=![none,some (mate x),some x,some y,some (mate y)]
  have inj : Function.Injective f:=by
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,c⟩
    change i ≠ j at hxy
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [f,mate,Ne.symm hxy]
  exact CycleTrade.pentagon ⟨f,inj⟩
abbrev cH {k} (x y : Fin k × Bool):=
  {i : Fin k // i ≠ x.1 /\ i ≠ y.1}
def others {k} (x y : Fin k × Bool) : cH x y × Bool ↪ Fin k × Bool:=
  (Function.Embedding.subtype _).prodMap (Function.Embedding.refl Bool)
theorem dD {k} {x y : Fin k × Bool} (hxy : x.1 ≠ y.1) :
    Fintype.card (cH x y) = k-2:=by
  classical
  let s : Fs (Fin k):={x.1,y.1}
  have eq : cH x y ≃ (sᶜ : Fs (Fin k)):=Equiv.subtypeEquivProp (by simp [s])
  rw [Fintype.card_congr eq,Fintype.card_coe,Finset.card_compl]
  simp [s,hxy]
theorem dy {k} (x y u v : Fin k × Bool) :
    au (others x y) (some u) (some v) ↔
      u.1 ≠ x.1 /\ u.1 ≠ y.1 /\ u.1 = v.1 /\ u.2 ≠ v.2:=by
  change (∃ i : cH x y,s((i.val,false),(i.val,true)) = s(u,v)) ↔ _
  constructor
  · rintro ⟨i,h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [i.property.1,i.property.2]
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨⟨u.1,h1,h2⟩,?_⟩
    rcases u with ⟨i,b⟩
    rcases v with ⟨j,c⟩
    cases b <;> cases c <;> simp_all
theorem dz {k} (x y u : Fin k × Bool) :
    au (others x y) none (some u) ↔ u.1 ≠ x.1 /\ u.1 ≠ y.1:=by
  change (∃ p,(others x y) p = u) ↔ _
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    exact i.property
  · exact fun h => ⟨(⟨u.1,h⟩,u.2),rfl⟩
theorem matched {k} (p u v : Fin k × Bool) (hne : u ≠ v) :
    s(mate p,p) = s(u,v) ↔ u.1 = p.1 /\ v.1 = p.1:=by
  rcases p with ⟨i,b⟩
  rcases u with ⟨j,c⟩
  rcases v with ⟨l,d⟩
  cases b <;> cases c <;> cases d <;> simp_all [mate] <;> grind
def Trade {k} (c : Cycle (parts k)) (long short : ℕ) : Prop:=
  ∀ x y P (H Q : Cycle (completeGraph (Option (Fin k × Bool)))),
    x = c.base->x.1 ≠ y.1->c.edges = s(x,y) :: P->H.length = c.length+1->
    H.edges = s(some x,none) :: s(none,some y) :: P.map (Sym2.map some)->
    Q.length = 5->Q.edges = cZ x y->
    ∃ J K : Cycle (completeGraph (Option (Fin k × Bool))),J.length = long /\ K.length = short /\
      (J.edges : Ms (Sym2 (Option (Fin k × Bool)))) + K.edges =
        (H.edges : Ms (Sym2 (Option (Fin k × Bool)))) + Q.edges
set_option maxHeartbeats 800000 in
theorem dL {k} {D : Ms (Cycle (parts k))}
    {c : Cycle (parts k)} (hC : open Classical in IsCycleDecomposition _ (c ::ₘ D)) :
    ∀ {long short},Trade c long short->
    ∃ B : Ms (Cycle (completeGraph (Option (Fin k × Bool)))),
      (open Classical in IsCycleDecomposition _ B) /\
      lengths B = lengths D + (Multiset.replicate (k-2) 3 + {short} + {long}):=by
  classical
  intro long short trade
  obtain ⟨x,y,P,H,hbase,hxy,hnP,hOld,hH,hEdges⟩:=cM c
  change x.1 ≠ y.1 at hxy
  obtain ⟨Q,hQ,hEqQ⟩:=patch x y hxy
  have hQE (e) : e ∈ Q.edges ↔ s(none,some (mate x)) = e \/ s(some (mate x),some x) = e \/
      s(some x,some y) = e \/ s(some y,some (mate y)) = e \/ s(some (mate y),none) = e:=by
    rw [hEqQ]
    simp only [cZ,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  obtain ⟨T,hT,hTE⟩:=dw (others x y)
  let g : parts k →g completeGraph (Option (Fin k × Bool)):=
    ⟨some,fun h => (Option.some_injective _).ne h.ne⟩
  have hg : Function.Injective g:=Option.some_injective _
  let E:=D.map (aB g hg)
  let B:=H ::ₘ Q ::ₘ (E+T)
  have old_im (u v : Fin k × Bool) :
      (∃ d ∈ (parts k).edgeSet,d.map g = s(some u,some v)) ↔ u.1 ≠ v.1:=by
    rw [bO]
    change (∃ a b,some a = some u /\ some b = some v /\ a.1 ≠ b.1) ↔ _
    simp
  have adj_im (u : Fin k × Bool) :
      ¬ ∃ d ∈ (parts k).edgeSet,d.map g = s(none,some u):=by
    rw [bO]
    simp [g]
  have mem (L : List (Sym2 (Fin k × Bool))) (u v : Fin k × Bool) :
      s(some u,some v) ∈ L.map (Sym2.map some) ↔ s(u,v) ∈ L:=
    by
      change (Sym2.map some s(u,v)) ∈ L.map (Sym2.map some) ↔ s(u,v) ∈ L
      exact List.mem_map_of_injective (Sym2.map.injective (Option.some_injective _))
  have not_mem (L : List (Sym2 (Fin k × Bool))) (u : Fin k × Bool) :
      s(none,some u) ∉ L.map (Sym2.map some):=by
    rintro h
    obtain ⟨z,_,hz⟩:=List.mem_map.mp h
    induction z using Sym2.ind with
    | h p q => simp at hz
  have oldEdges : (aB g hg c).edges = c.edges.map (Sym2.map some):=Walk.edges_map ..
  have both (u v : Fin k × Bool) (huv : u ≠ v) : coverage B s(some u,some v) = 1:=by
    have oc:=bF g hg hC s(some u,some v)
    simp only [Multiset.map_cons,aV,oldEdges,mem,hOld,List.mem_cons,old_im] at oc
    change (if _ then 1 else 0) + coverage E _ = _ at oc
    have qeq : s(some u,some v) ∈ Q.edges ↔ s(x,y) = s(u,v) \/
        (u.1 = x.1 /\ v.1 = x.1) \/ (u.1 = y.1 /\ v.1 = y.1):=by
      rw [hQE]
      have inj (a b : Fin k × Bool) : s(some a,some b) = s(some u,some v) ↔ s(a,b) = s(u,v):=
        (Sym2.map.injective (Option.some_injective _)).eq_iff (a:=s(a,b)) (b:=s(u,v))
      simp only [inj,matched _ _ _ huv,show s(y,mate y) = s(mate y,y) from Sym2.eq_swap]
      have hz (p : Fin k × Bool) : s(none,some p) ≠ s(some u,some v):=by simp
      simp only [hz,show s(some (mate y),none) = s(none,some (mate y)) from Sym2.eq_swap,false_or,or_false]
      tauto
    have hHam : s(some u,some v) ∈ H.edges ↔ s(u,v) ∈ P:=by
      simp [hEdges,mem]
    change coverage (H ::ₘ Q ::ₘ (E+T)) _ = _
    simp only [aV,cc,hTE,dy,hHam,qeq]
    have hne : u.1 = v.1->u.2 ≠ v.2:=fun h h' => huv (Prod.ext h h')
    by_cases eq : s(x,y) = s(u,v)
    · have hnp : s(u,v) ∉ P:=eq ▸ hnP
      have hdiff : u.1 ≠ v.1:=by rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind
      have hr : s(u,v) = s(x,y):=eq.symm
      split_ifs at oc ⊢ <;> grind
    · have hr:=Ne.symm eq
      split_ifs at oc ⊢ <;> grind
  have cross (u : Fin k × Bool) : coverage B s(none,some u) = 1:=by
    have oc:=bF g hg hC s(none,some u)
    simp only [Multiset.map_cons,aV,oldEdges,not_mem,adj_im,if_false,zero_add] at oc
    change coverage E _ = 0 at oc
    change coverage (H ::ₘ Q ::ₘ (E+T)) _ = _
    simp only [aV,cc,hTE,dz,oc,hEdges,List.mem_cons,not_mem,hQE]
    clear * - x y u hxy
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,d⟩
    rcases u with ⟨l,z⟩
    change i ≠ j at hxy
    by_cases hi : l = i <;> by_cases hj : l = j
    all_goals cases b <;> cases d <;> cases z <;> simp_all [mate] <;> grind
  obtain ⟨J,K,hj,hk,htrade⟩:=trade x y P H Q hbase hxy hOld hH hEdges hQ hEqQ
  refine ⟨J ::ₘ K ::ₘ (E+T),(aj _).mpr ?_,?_⟩
  · intro e he
    rw [cO _ _ _ _ htrade]
    induction e using Sym2.ind with
    | h u v =>
      have hne : u ≠ v:=mem_edgeFinset.mp he
      cases u with
      | none =>
        cases v with
        | none => exact (hne rfl).elim
        | some v => exact cross v
      | some u =>
        cases v with
        | none => simpa only [Sym2.eq_swap] using cross u
        | some v => exact both _ _ (fun h => hne (congrArg some h))
  · have cL (d : Cycle (completeGraph (Option (Fin k × Bool)))) (A) :
        lengths (d ::ₘ A) = d.length ::ₘ lengths A:=Multiset.map_cons ..
    have lET : lengths (E+T) = lengths E + lengths T:=Multiset.map_add ..
    rw [cL,cL,lET,hT,dD hxy,hk,hj]
    change _ ::ₘ _ ::ₘ (lengths (D.map _) + _) = _
    rw [bZ]
    simp only [← Multiset.singleton_add]
    ac_rfl
theorem odd_extension {n : ℕ} (hn : 15 ≤ n) (ho : Odd n) (b : Ms ℕ)
    (h : aE (n-1) (b+{n-1})) :
    aE n (b+(Multiset.replicate ((n-5)/2) 3 + {5} + {n})):=by
  classical
  obtain ⟨k,hk⟩:=ho
  let q : Fin (n-1) ≃ Fin k × Bool:=Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨C,hC,hL⟩:=h.2 ⟨k,by omega⟩ (cx q) (cC q)
  have adj (u v : Fin (n-1)) :
      (completeGraph _ \ (cx q).spanningCoe).Adj u v ↔ (parts k).Adj (q u) (q v):=by
    change (u ≠ v /\ ¬ ((q u).1 = (q v).1 /\ (q u).2 ≠ (q v).2)) ↔ (q u).1 ≠ (q v).1
    constructor
    · exact fun hh h => hh.2 ⟨h,fun h' => hh.1 (q.injective (Prod.ext h h'))⟩
    · exact fun hh => ⟨fun h => hh (h ▸ rfl),fun h => hh h.1⟩
  obtain ⟨C',hC',hl'⟩:=bo q adj hC hL
  obtain ⟨c,D,rfl,hl,hD⟩:=bE hl'
  have trade : Trade c (c.length+1) 5:=by
    intro x y P H Q _ _ _ hl _ hq _
    exact ⟨H,Q,hl,hq,rfl⟩
  obtain ⟨B,hB,hBL⟩:=dL hC' trade
  let r : Option (Fin k × Bool) ≃ Fin n:=Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun _ => bo r (fun _ _ => r.injective.ne_iff.symm) hB ?_,?_⟩
  · rw [hBL,hD,hl,show k-2 = (n-5)/2 by omega,show n-1+1 = n by omega]
  · rintro ⟨j,hj⟩
    omega
end BHP.HamTrianglePentagon
namespace BHP
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
def cY {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Fin 3->Option U:=
  ![none,some (f (i,false)),some (f (i,true))]
theorem tri_inj {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Function.Injective (cY f i):=by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [cY,f.injective.eq_iff]
def ao {ι U : Type*} (f : ι × Bool ↪ U) (i : ι) : Cycle (completeGraph (Option U)):=
  aB ⟨cY f i,fun h => (tri_inj f i).ne h⟩ (tri_inj f i) triangle
theorem aQ {ι U : Type*} (f : ι × Bool ↪ U) (i) :
    (ao f i).edges = [s(none,some (f (i,false))),s(some (f (i,false)),some (f (i,true))),
      s(some (f (i,true)),none)]:=rfl
theorem dd {ι U : Type*} (f : ι × Bool ↪ U) {i j} {e}
    (hi : e ∈ (ao f i).edges) (hj : e ∈ (ao f j).edges) : i = j:=by
  simp only [aQ,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl <;> simp_all [f.injective.eq_iff]
theorem dt {ι U : Type*} (f : ι × Bool ↪ U) (p q : Option U) :
    (∃ i,s(p,q) ∈ (ao f i).edges) ↔ au f p q:=by
  cases p with
  | none =>
    cases q with
    | none => simp [au,aQ]
    | some q =>
      simp only [aQ,List.mem_cons,List.not_mem_nil,or_false,au,Set.mem_range]
      constructor
      · rintro ⟨i,h⟩
        simp at h
        rcases h with h|h <;> first | exact ⟨(i,false),h.symm⟩ | exact ⟨(i,true),h.symm⟩
      · rintro ⟨⟨i,b⟩,rfl⟩
        cases b <;> exact ⟨i,by simp⟩
  | some p =>
    cases q with
    | none =>
      simp only [aQ,List.mem_cons,List.not_mem_nil,or_false,au,Set.mem_range]
      constructor
      · rintro ⟨i,h⟩
        simp at h
        rcases h with h|h <;> first | exact ⟨(i,false),h.symm⟩ | exact ⟨(i,true),h.symm⟩
      · rintro ⟨⟨i,b⟩,rfl⟩
        cases b <;> exact ⟨i,by simp⟩
    | some q =>
      simp only [aQ,List.mem_cons,List.not_mem_nil,or_false,au,aK]
      apply exists_congr
      intro i
      simp
      tauto
theorem cE {ι U : Type*} [Fintype ι] (f : ι × Bool ↪ U) (u v : Option U) :
    coverage (indexedFamily (ao f)) s(u,v) =
      (open Classical in if au f u v then 1 else 0):=by
  classical
  rw [cv]
  by_cases h : au f u v
  · obtain ⟨i,hi⟩:=(dt f u v).mpr h
    have eq (j) : s(u,v) ∈ (ao f j).edges ↔ j = i:=
      ⟨fun hj => dd f hj hi,fun hj => hj ▸ hi⟩
    rw [if_pos h]
    apply Finset.card_eq_one.mpr
    exact ⟨i,Finset.ext (fun j => by simp [eq])⟩
  · have hn (i) : s(u,v) ∉ (ao f i).edges:=fun hi => h ((dt f u v).mp ⟨i,hi⟩)
    simp [h,hn]
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
theorem dG {k : ℕ} {U : Type*} {G : SimpleGraph U} (f : Fin k × Bool ↪ U)
    (c : Cycle G) (g : G →g completeGraph (Option U)) (hg : Function.Injective g)
    (gs : ∀ u,g u = some u)
    (hc : ∀ y,s(c.base,y) ∈ c.edges->
      ∃ (p q : Fin k × Bool),f p = c.base /\ f q = y /\ p.1 ≠ q.1) :
    ∃ B : Ms (Cycle (completeGraph (Option U))),
      lengths B = Multiset.replicate (k-2) 3 + {5} + {c.length+1} /\
      ∀ e,coverage B e = coverage (aB g hg c ::ₘ indexedFamily (ao f)) e:=by
  classical
  obtain ⟨x,y,P,H,hx,_,_,he,hl,hE⟩:=cM c
  obtain ⟨⟨i,b⟩,⟨j,d⟩,hi,hj,hne⟩:=hc y (by rw [← hx,he]; simp)
  change i ≠ j at hne
  have hx' : f (i,b) = x:=hi.trans hx.symm
  let v : Fin 5->Option U:=
    ![none,some (f (i,!b)),some (f (i,b)),some (f (j,d)),some (f (j,!d))]
  have inj : Function.Injective v:=by
    clear * - f i j hne b d v
    intro a c h
    fin_cases a <;> fin_cases c <;> simp_all [v,f.injective.eq_iff,Ne.symm hne]
  obtain ⟨K,hK,hKE⟩:=CycleTrade.pentagon ⟨v,inj⟩
  change K.edges = [s(none,some (f (i,!b))),s(some (f (i,!b)),some (f (i,b))),
    s(some (f (i,b)),some (f (j,d))),s(some (f (j,d)),some (f (j,!d))),s(some (f (j,!d)),none)] at hKE
  let un:=(Finset.univ : Fs (Fin k)).val
  obtain ⟨R,hr⟩:=Multiset.exists_cons_of_mem (show i ∈ un from (Finset.mem_val.mpr (Finset.mem_univ i)))
  have hjr : j ∈ R:=by
    have h : j ∈ un:=Finset.mem_val.mpr (Finset.mem_univ j)
    rw [hr,Multiset.mem_cons] at h
    exact h.resolve_left hne.symm
  obtain ⟨S,hs⟩:=Multiset.exists_cons_of_mem hjr
  let L:=S.map (ao f)
  have hsplit : indexedFamily (ao f) = ao f i ::ₘ ao f j ::ₘ L:=by
    change un.map _ = _
    rw [hr,hs,Multiset.map_cons,Multiset.map_cons]
  have cards : S.card = k-2:=by
    have hc' : un.card = k:=by simp [un]
    rw [hr,hs,Multiset.card_cons,Multiset.card_cons] at hc'
    omega
  have hlen : lengths L = Multiset.replicate (k-2) 3:=by
    change Multiset.map SimpleGraph.Cycle.length (S.map (ao f)) = _
    rw [Multiset.map_map,← cards]
    rw [show (SimpleGraph.Cycle.length ∘ ao f) = fun _ => 3 from funext (fun _ => rfl)]
    exact Multiset.map_const' _ _
  have hold : (aB g hg c).edges = s(some x,some y) :: P.map (Sym2.map some):=by
    change (c.walk.map g).edges = _
    rw [Walk.edges_map]
    change c.edges.map (Sym2.map (⇑g)) = _
    rw [show (⇑g) = some from funext gs,he]
    rfl
  have comb : (H.edges : Ms (Sym2 (Option U))) + K.edges =
      ((aB g hg c).edges : Ms (Sym2 (Option U))) + (ao f i).edges + ((ao f j).edges : Ms (Sym2 (Option U))):=by
    rw [hE,hKE,hold,aQ,aQ,← hx',← hj]
    cases b <;> cases d <;>
      simp only [Bool.not_false,Bool.not_true,← Multiset.cons_coe,← Multiset.singleton_add,Multiset.coe_nil,
        add_zero,Sym2.eq_swap] <;> abel
  refine ⟨H ::ₘ K ::ₘ L,?_,fun e => ?_⟩
  · have consL (a : Cycle (completeGraph (Option U))) (D) :
        lengths (a ::ₘ D) = a.length ::ₘ lengths D:=Multiset.map_cons ..
    rw [consL,consL,hlen,hl,hK]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · have flag (z : Cycle (completeGraph (Option U))) :
        (if e ∈ z.edges then 1 else 0) = (z.edges : Ms (Sym2 (Option U))).count e:=by
      rw [Multiset.coe_count]
      split_ifs with h
      · exact (List.count_eq_one_of_mem (l:=z.edges) z.isCycle.edges_nodup h).symm
      · exact (List.count_eq_zero_of_not_mem h).symm
    have co:=congrArg (Multiset.count e) comb
    simp only [Multiset.count_add] at co
    simp only [hsplit,aV,← Nat.add_assoc]
    apply congrArg (· + coverage L e)
    simp only [← flag] at co
    split_ifs at co ⊢ <;> omega
end BHP
end
section
namespace BHP
open SimpleGraph AlspachConjecture
theorem dx {U : Type*} {G : SimpleGraph U} (c : Cycle G) (z : U) (hlen : 4 ≤ c.length) :
    ∃ d : Cycle G,d.length = c.length /\ (∀ e,e ∈ d.edges ↔ e ∈ c.edges) /\
      d.base ≠ z /\ s(d.base,z) ∉ d.edges:=by
  classical
  let m:=c.length
  let : NeZero m:=⟨by dsimp [m]; omega⟩
  let f:=bQ c (m:=m) rfl
  have hsize : 4 ≤ m:=hlen
  have hs (i : Fin m) : (i+1 : Fin m).val = if i.val+1 = m then 0 else i.val+1:=by
    have h1 : (1 : Fin m).val = 1:=Nat.mod_eq_of_lt (show 1 < m by omega)
    rw [Fin.val_add,h1]
    split_ifs with h
    · rw [h,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have exists_i : ∃ i : Fin m,f i ≠ z /\ s(f i,z) ∉ c.edges:=by
    by_cases hz : z ∈ Set.range f
    · obtain ⟨i,rfl⟩:=hz
      have h2 : i+1+1 ≠ i:=by
        intro eq
        have hh:=congrArg Fin.val eq
        simp only [hs] at hh
        split_ifs at hh <;> omega
      have h3 : i+1+1+1 ≠ i:=by
        intro eq
        have hh:=congrArg Fin.val eq
        simp only [hs] at hh
        split_ifs at hh <;> omega
      have hdiff : i+1+1 ≠ i+1:=by
        intro eq
        have hh:=congrArg Fin.val eq
        simp only [hs] at hh
        split_ifs at hh <;> omega
      refine ⟨i+1+1,f.injective.ne h2,?_⟩
      intro hm
      obtain ⟨j,hj⟩:=(cA c (m:=m) rfl _).mp hm
      change s(f j,f (j+1)) = s(f (i+1+1),f i) at hj
      simp only [Sym2.eq_iff,f.injective.eq_iff] at hj
      grind
    · refine ⟨0,(fun h => hz ⟨0,h⟩),?_⟩
      intro hm
      obtain ⟨j,hj⟩:=(cA c (m:=m) rfl _).mp hm
      rcases Sym2.eq_iff.mp hj with h|h
      · exact hz ⟨j+1,h.2⟩
      · exact hz ⟨j,h.1⟩
  obtain ⟨i,hi,he⟩:=exists_i
  have hmem : f i ∈ c.walk.support:=c.walk.getVert_mem_support i.val
  let d : Cycle G:=⟨f i,c.walk.rotate (f i) hmem,c.isCycle.rotate hmem⟩
  have edge (e) : e ∈ d.edges ↔ e ∈ c.edges:=(c.walk.rotate_edges _ hmem).perm.mem_iff
  exact ⟨d,Walk.length_rotate ..,edge,hi,fun hh => he ((edge _).mp hh)⟩
end BHP
end
section
namespace BHP.EvenHamTriangle
open SimpleGraph AlspachConjecture
def df (ι : Type*) : Option ((ι × Bool) ⊕ Unit) ≃ Option ι × Bool where
  toFun
    | none => (none,false)
    | some (.inr _) => (none,true)
    | some (.inl (i,b)) => (some i,b)
  invFun
    | (none,false) => none
    | (none,true) => some (.inr ())
    | (some i,b) => some (.inl (i,b))
  left_inv:=by rintro (_| (⟨_,_⟩|⟨⟩)) <;> rfl
  right_inv:=by rintro ⟨(_|_),(_|_)⟩ <;> rfl
def apart {V T : Type*} (p : V->T) : SimpleGraph V where
  Adj x y:=p x ≠ p y
  symm:=⟨fun _ _ h => h.symm⟩
  loopless:=⟨fun _ h => h rfl⟩
set_option maxHeartbeats 1200000 in
theorem extend {n : ℕ} (hn : 15 ≤ n) (he : Even n) (b : Ms ℕ)
    (hb : aE (n-1) ((b + {n-1}) + {n-2})) :
    aE n (b + (Multiset.replicate ((n-6)/2) 3 + {5} + {n})):=by
  classical
  obtain ⟨t,ht⟩:=he
  obtain ⟨C,hC,hl⟩:=hb.1 ⟨t-1,by omega⟩
  obtain ⟨c,D,rfl,hcl,hD⟩:=bE hl
  obtain ⟨E,hE,hLE⟩:=cd hC
  let k:=(n-2)/2
  have hlen : c.length = 2*k:=by dsimp [k]; omega
  obtain ⟨f,g,hr,hcy,hdis⟩:=cW c hlen
  obtain ⟨q,hq⟩:=dr (B:=Unit) f (by simp [k]; omega)
  let enc:=(Equiv.optionCongr q.symm).trans (df (Fin k))
  let tag (x):=(enc x).1
  have tagN : tag none = none:=rfl
  have tagL (i : Fin k) (v) : tag (some (q (.inl (i,v)))) = some i:=by
    change ((df _) (some (q.symm (q (.inl (i,v)))))).1 = _
    rw [q.symm_apply_apply]; rfl
  have tagR : tag (some (q (.inr ()))) = none:=by
    change ((df _) (some (q.symm (q (.inr ()))))).1 = _
    rw [q.symm_apply_apply]; rfl
  have hRange (x) : x ∈ Set.range g ↔ tag (some x) ≠ none:=by
    rw [← hr]
    obtain ⟨(⟨i,v⟩|⟨⟩),rfl⟩:=q.surjective x
    · simp [tagL,Set.mem_range,← hq]
    · simp [tagR,Set.mem_range,← hq]
  have hPair (x y) (hne : x ≠ y) :
      (∃ i,aK f i = s(x,y)) ↔ tag (some x) = tag (some y):=by
    obtain ⟨(⟨i,(_|_)⟩|⟨⟩),rfl⟩:=q.surjective x <;>
      obtain ⟨(⟨j,(_|_)⟩|⟨⟩),rfl⟩:=q.surjective y <;>
      simp [aK,← hq,tagL,tagR] at hne ⊢ <;> grind
  let old : bY c →g completeGraph (Option (Fin (n-1))):=
    ⟨some,fun h => fun h' => h.1 (Option.some.inj h')⟩
  have hi : Function.Injective old:=Option.some_injective _
  let T:=indexedFamily (ao g)
  have hTc (u v) : coverage T s(u,v) = if au g u v then 1 else 0:=cE g u v
  obtain ⟨H,R,eqE,hH,hR⟩:=bE (hLE.trans hD)
  subst E
  let z:=q (.inr ())
  obtain ⟨d,hd,hed,hbase,haway⟩:=dx H z (by omega)
  have covered (u : Fin (n-1)) (hu : u ≠ z) : ∃ p,g p = u:=by
    change u ∈ Set.range g
    rw [← hr]
    obtain ⟨a,rfl⟩:=q.surjective u
    cases a with
    | inl p => exact ⟨p,(hq p).symm⟩
    | inr u => cases u; exact (hu rfl).elim
  have select (y) (hy : s(d.base,y) ∈ d.edges) : ∃ p t,g p = d.base /\ g t = y /\ p.1 ≠ t.1:=by
    obtain ⟨p,hp⟩:=covered _ hbase
    obtain ⟨t,ht'⟩:=covered y (fun hh => haway (hh ▸ hy))
    refine ⟨p,t,hp,ht',?_⟩
    intro eq
    have hadj:=d.walk.edges_subset_edgeSet hy
    change d.base ≠ y /\ s(d.base,y) ∉ c.edges at hadj
    have hdif : p ≠ t:=fun heq => hadj.1 (hp.symm.trans ((congrArg g heq).trans ht'))
    rcases p with ⟨i,bi⟩
    rcases t with ⟨j,bj⟩
    change i = j at eq
    subst j
    have hmem:=(hcy s(d.base,y)).2
    apply hadj.2 (hmem (.inr ⟨i,?_⟩))
    cases bi <;> cases bj <;> simp_all [aK]
  obtain ⟨S,hSL,hSC⟩:=dG g d old hi (fun _ => rfl) select
  let P:=(H ::ₘ R).map (aB old hi) + T
  have hp (x y) : coverage P s(x,y) = if tag x ≠ tag y then 1 else 0:=by
    rw [show coverage P s(x,y) = _ from cc ..,bF old hi hE,hTc]
    simp only [bO]
    have app (x) : old x = some x:=rfl
    have adj (x y) : (bY c).Adj x y ↔ x ≠ y /\ s(x,y) ∉ c.edges:=Iff.rfl
    simp only [app,adj,hcy]
    cases x with
    | none =>
      cases y with
      | none => simp [au]
      | some y => simp [au,hRange,tagN,ne_comm]
    | some x =>
      cases y with
      | none => simp [au,hRange,tagN]
      | some y =>
        by_cases hne : x = y
        · subst y
          have hh : ¬ ∃ i,aK g i = s(x,x):=by
            rintro ⟨i,hh⟩
            rcases Sym2.eq_iff.mp hh with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
              exact Bool.false_ne_true (congrArg Prod.snd (g.injective (h.trans h'.symm)))
          simp [au,hh]
        · by_cases hm : ∃ i,aK f i = s(x,y)
          · obtain ⟨i,heq⟩:=hm
            have hg : ¬ ∃ j,aK g j = s(x,y):=by
              rintro ⟨j,hj⟩
              exact hdis i j (heq.trans hj.symm)
            have ht':=(hPair x y hne).mp ⟨i,heq⟩
            have hfPair : ∃ j,aK f j = s(x,y):=⟨i,heq⟩
            have hno : ¬ ∃ u v : Fin (n-1),some u = some x /\ some v = some y /\ u ≠ v /\
                ¬ ((∃ j,aK f j = s(u,v)) \/ ∃ j,aK g j = s(u,v)):=by
              rintro ⟨u,v,hu,hv,_,h⟩
              exact h (Option.some.inj hu ▸ Option.some.inj hv ▸ Or.inl hfPair)
            rw [if_neg hno,if_neg (show ¬au g (some x) (some y) from hg),if_neg (not_not_intro ht')]
          · have ht':=mt (hPair x y hne).mpr hm
            by_cases hg : ∃ j,aK g j = s(x,y) <;> simp [au,hg,hm,ht',hne]
  let W:=R.map (aB old hi) + S
  have equal (e) : coverage W e = coverage P e:=by
    have eh : e ∈ (aB old hi d).edges ↔ e ∈ (aB old hi H).edges:=by
      change e ∈ (d.walk.map old).edges ↔ e ∈ (H.walk.map old).edges
      simp only [Walk.edges_map,List.mem_map]
      exact exists_congr (fun a => and_congr_left (fun _ => hed a))
    by_cases hm : e ∈ (aB old hi H).edges <;>
      simp only [W,P,T,cc,hSC,Multiset.map_cons,aV,eh,hm,if_true,if_false] <;> omega
  obtain ⟨B,hB,hLB⟩:=bI (H:=apart tag) W (by
    intro e
    induction e using Sym2.ind with
    | h x y => simpa only [equal,mem_edgeSet,apart] using hp x y)
  have plen : lengths W = b + (Multiset.replicate ((n-6)/2) 3 + {5} + {n}):=by
    have lW : lengths W = lengths (R.map (aB old hi)) + lengths S:=Multiset.map_add ..
    rw [lW,bZ,hR,hSL,hd,hH,show k-2 = (n-6)/2 by dsimp [k]; omega,
      show n-1+1 = n by omega]
  refine ⟨?_,fun _ I hI => ?_⟩
  · rintro ⟨j,hj⟩
    omega
  · obtain ⟨r,hr'⟩:=cD I hI
    let s : Option (Fin k) ≃ Fin (n/2):=Fintype.equivOfCardEq (by simp [k]; omega)
    let z:=enc.trans ((s.prodCongr (Equiv.refl Bool)).trans r)
    refine bo z ?_ hB (hLB.trans plen)
    intro u v
    change (enc u).1 ≠ (enc v).1 ↔ z u ≠ z v /\ ¬ I.Adj (r (s (enc u).1,(enc u).2))
      (r (s (enc v).1,(enc v).2))
    rw [hr',z.injective.ne_iff,s.injective.eq_iff]
    constructor
    · exact fun h => ⟨fun e => h (e ▸ rfl),fun hh => h hh.1⟩
    · rintro ⟨h,hh⟩ heq
      exact hh ⟨heq,fun hv => h (enc.injective (Prod.ext heq hv))⟩
end BHP.EvenHamTriangle
namespace BHP
end BHP
end
section
namespace BHP
def shape (n t f p k : ℕ) : Ms ℕ:=
  Multiset.replicate t 3 + Multiset.replicate f 4 + Multiset.replicate p 5 +
    (if k = 0 then 0 else {k}) + {n}
end BHP
end
section
namespace BHP.PentagonPatterns
open Multiset
theorem cK (trade : ∀ {n : ℕ},15 ≤ n->∀ r : Ms ℕ,(r.filter (5 < ·)).card ≤ 2->aE n (3 ::ₘ 3 ::ₘ 4 ::ₘ r)->aE n (5 ::ₘ 5 ::ₘ r)) {n} (hn : 15 ≤ n) (s : ℕ) (b : Ms ℕ)
    (few : (b.filter (5 < ·)).card ≤ 2) :
    aE n (b + (replicate (2*s) 3 + replicate s 4))->aE n (b + replicate (2*s) 5):=by
  induction s generalizing b with
  | zero => simp
  | succ s ih =>
    intro start
    let r:=b + (replicate (2*s) 3 + replicate s 4)
    have source : b + (replicate (2*(s+1)) 3 + replicate (s+1) 4) = 3 ::ₘ 3 ::ₘ 4 ::ₘ r:=by
      rw [show 2*(s+1) = 2*s+1+1 by omega]
      simp only [r,replicate_succ,← singleton_add]
      ac_rfl
    have no (v q : ℕ) (hv : v ≤ 5) : (replicate q v).filter (5 < ·) = 0:=
      filter_eq_nil.mpr fun x hx => by have:=eq_of_mem_replicate hx; omega
    have short : (r.filter (5 < ·)).card ≤ 2:=by
      simpa [r,filter_add,no 3 _ (by decide),no 4 _ (by decide)] using few
    have next:=trade hn r short (source ▸ start)
    let c:=5 ::ₘ 5 ::ₘ b
    have good : (c.filter (5 < ·)).card ≤ 2:=by simpa [c] using few
    have before : 5 ::ₘ 5 ::ₘ r = c + (replicate (2*s) 3 + replicate s 4):=by simp [r,c]
    have after : c + replicate (2*s) 5 = b + replicate (2*(s+1)) 5:=by
      rw [show 2*(s+1) = 2*s+1+1 by omega]
      simp [c]
    rw [← after]
    exact ih c good (before ▸ next)
theorem prepare {n : ℕ} {a : Ms ℕ} (hn : 15 ≤ n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (s : ℕ) (enough : 2*s+1 ≤ a.count 5) :
    ∃ d,a = d + replicate (2*s+1) 5 + {n} /\ (∀ x ∈ d,3 ≤ x /\ x ≤ n-1) /\
      ((d + {5} + {n}).filter (5 < ·)).card ≤ 2:=by
  have sub : replicate (2*s+1) 5 + {n} ≤ a:=by
    apply le_iff_count.mpr
    intro x
    simp only [count_add,count_replicate,count_singleton]
    split_ifs <;> subst_vars <;> omega
  let d:=a - (replicate (2*s+1) 5 + {n})
  have eq : d + replicate (2*s+1) 5 + {n} = a:=(add_assoc ..).trans (tsub_add_cancel_of_le sub)
  have dc : d.count n = 0:=by
    have e : d.count n + 0 + 1 = 1:=calc
      _ = count n (d + replicate (2*s+1) 5 + {n}):=by
        rw [count_add,count_add,count_singleton_self,count_replicate,if_neg (show 5 ≠ n by omega)]
      _ = count n a:=congrArg (count n) eq
      _ = 1:=hh
    omega
  have bounds (x) (hx : x ∈ d) : 3 ≤ x /\ x ≤ n-1:=by
    have inA : x ∈ a:=eq ▸ (by simp [hx])
    have:=ha.bounds x inA
    have ne : x ≠ n:=fun e => count_eq_zero.mp dc (e ▸ hx)
    omega
  let p (x : ℕ):=6 ≤ x /\ x < n
  have da : d ≤ a:=by
    rw [← eq,add_assoc]
    exact Multiset.le_add_right ..
  have small : (d.filter p).card ≤ 1:=
    (card_le_card (filter_le_filter p da)).trans ha.middle
  have same : d.filter (5 < ·) = d.filter p:=
    Multiset.filter_congr (fun x hx => by have:=bounds x hx; dsimp [p]; omega)
  refine ⟨d,eq.symm,bounds,?_⟩
  rw [filter_add,filter_add,same]
  have zero : ({5} : Ms ℕ).filter (5 < ·) = 0:=
    filter_eq_nil.mpr (by simp)
  have one : ({n} : Ms ℕ).filter (5 < ·) = {n}:=
    filter_eq_self.mpr (by simpa using (show 5 < n by omega))
  rw [zero,one,add_zero,card_add,card_singleton]
  omega
theorem many_fives_of_pair_trade (trade : ∀ {n : ℕ},15 ≤ n->∀ r : Ms ℕ,(r.filter (5 < ·)).card ≤ 2->aE n (3 ::ₘ 3 ::ₘ 4 ::ₘ r)->aE n (5 ::ₘ 5 ::ₘ r)) {n : ℕ} (hn : 15 ≤ n)
    (hold : cX (n-1)) {a : Ms ℕ} (ha : IsAncestorList n a) (hh : a.count n = 1)
    (threshold : (Odd n /\ (3*n-11)/2 ≤ a.count 5) \/ (Even n /\ 2*n-9 ≤ a.count 5)) :
    aE n a:=by
  rcases threshold with ⟨odd,many⟩|⟨even,many⟩
  · let s:=(n-5)/2
    obtain ⟨d,shape,bounds,few⟩:=prepare hn ha hh s (by dsimp [s]; omega)
    let c:=d + (replicate s 3 + replicate s 4)
    have total:=ha.total
    rw [shape] at total
    have budget:=((bX (n:=n) (by omega)).1 odd).1
    have pred : aE (n-1) (c+{n-1}):=by
      apply hold
      · intro x hx
        rcases (show x ∈ d \/ 3 = x \/ 4 = x \/ x = n-1 by
          simp [c] at hx; grind [eq_of_mem_replicate]) with h|h|h|h
        · exact bounds x h
        all_goals omega
      · obtain ⟨k,hk⟩:=odd
        simp only [c,sum_add,sum_replicate,smul_eq_mul,sum_singleton] at total ⊢
        dsimp [s] at *
        omega
    have init:=HamTrianglePentagon.odd_extension hn odd c pred
    let b:=d + {5} + {n}
    have start : aE n (b + (replicate (2*s) 3 + replicate s 4)):=by
      convert init using 1
      rw [show 2*s=s+s by omega,replicate_add]
      dsimp [b,c,s]
      ac_rfl
    have endList : a = b + replicate (2*s) 5:=by
      rw [shape]; simp only [b,replicate_succ,← singleton_add]; ac_rfl
    rw [endList]
    exact cK trade hn s b few start
  · let s:=(n-6)/2
    obtain ⟨d,shape,bounds,few⟩:=prepare hn ha hh s (by dsimp [s]; omega)
    let c:=d + (replicate s 3 + replicate s 4)
    have total:=ha.total
    rw [shape] at total
    have budget:=((bX (n:=n) (by omega)).2 even).1
    have pred : aE (n-1) ((c+{n-1})+{n-2}):=by
      apply hold
      · intro x hx
        rcases (show x ∈ d \/ 3 = x \/ 4 = x \/ x = n-1 \/ x = n-2 by
          simp [c] at hx; grind [eq_of_mem_replicate]) with h|h|h|h|h
        · exact bounds x h
        all_goals omega
      · obtain ⟨k,hk⟩:=even
        simp only [c,sum_add,sum_replicate,smul_eq_mul,sum_singleton] at total ⊢
        dsimp [s] at *
        omega
    have init:=EvenHamTriangle.extend hn even c pred
    let b:=d + {5} + {n}
    have start : aE n (b + (replicate (2*s) 3 + replicate s 4)):=by
      convert init using 1
      rw [show 2*s=s+s by omega,replicate_add]
      dsimp [b,c,s]
      ac_rfl
    have endList : a = b + replicate (2*s) 5:=by
      rw [shape]; simp only [b,replicate_succ,← singleton_add]; ac_rfl
    rw [endList]
    exact cK trade hn s b few start
end BHP.PentagonPatterns
end
open BHP
open SimpleGraph AlspachConjecture
open scoped Classical
theorem omp2 : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.H2:=by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.H2]
  intro n hn trade h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ caseH
  have ha : BHP.IsAncestorList n a:=⟨hb,ht,u,v,w,x,y,z⟩
  exact PentagonPatterns.many_fives_of_pair_trade (fun {_} => trade _) hn h1 ha caseH.1 caseH.2
end OMAOuterCase2
theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1.H4:=
  OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1.main OMAOuterCase1.omp1 OMAOuterCase2.omp2
