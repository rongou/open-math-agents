import OMAStatements.S_opg_stable_set_meeting_all_longest_directed_paths
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Prod

namespace LPX
open OMA.S_opg_stable_set_meeting_all_longest_directed_paths (IsDirectedPath)
universe u
abbrev I := Fin 28
abbrev J := Fin 15
structure Node : Type u where
  i : I
  j : J
  deriving DecidableEq
instance : Finite Node := Finite.of_injective (fun v : Node => (v.i, v.j)) (by intro x y h; cases x; cases y; simpa using h)
inductive Seg {α : Type*} (r : α → α → Prop) : α → α → List α → Prop where
  | one (x) : Seg r x x [x]
  | step {x y z p} : r x y → Seg r y z p → Seg r x z (x :: p)
lemma fromChain {α : Type*} {r : α → α → Prop} {x : α} {l : List α} (h : List.IsChain r (x::l)) : ∃ z, Seg r x z (x::l) := by
  induction l generalizing x with
  | nil => exact ⟨_, .one _⟩
  | cons y l ih =>
    obtain ⟨e,ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨z,hz⟩ := ih ht
    exact ⟨z,.step e hz⟩
lemma smem {α : Type*} {r : α → α → Prop} {x y p} (h : Seg r x y p) : x ∈ p := by cases h <;> simp
lemma summary {α : Type*} {r c : α → α → Prop} (a b : α → ℕ)
    (edge : ∀ x y, r x y → c x y ∨ b x < a y)
    (chunk : ∀ {x y p}, Seg c x y p → p.Nodup → p.length + a x ≤ b y + 1)
    {x z p} (h : Seg r x z p) (hn : p.Nodup) : ∃ y q, Seg c x y q ∧ q.Sublist p ∧ p.length + b y ≤ q.length + b z := by
  induction h with
  | one x => exact ⟨x,[x],.one _,.refl _,by simp⟩
  | @step x y z p e hp ih =>
    obtain ⟨t,q,hq,hs,hl⟩ := ih hn.of_cons
    rcases edge x y e with hc | he
    · exact ⟨t,x::q,.step hc hq,hs.cons_cons _,by simp only [List.length_cons]; omega⟩
    · have hq' := chunk hq (hn.of_cons.sublist hs)
      exact ⟨x,[x],.one _,(List.nil_sublist p).cons_cons _,by simp only [List.length_cons,List.length_nil]; omega⟩

def cert {α : Type*} [DecidableEq α] (f : α → List α) (ok : α → ℕ → Bool) : ℕ → α → List α → Bool
  | 0,_,_ => false
  | n+1,x,l => ok x l.length && (f x).all (fun y => decide (y ∈ x::l) || cert f ok n y (x::l))
lemma cert_sound {α : Type*} [DecidableEq α] {f : α → List α} {ok : α → ℕ → Bool} {x z p} (h : Seg (fun u v => v ∈ f u) x z p) (hn : p.Nodup) {n l} (hd : ∀ v ∈ p, v ∉ l) (hc : cert f ok n x l = true) : ∃ k, l.length + p.length = k+1 ∧ ok z k = true := by
  induction h generalizing n l with
  | one x => cases n with
    | zero => contradiction
    | succ n => exact ⟨_, by simp, (Bool.and_eq_true_iff.mp hc).1⟩
  | @step x y z p e hp ih => cases n with
    | zero => contradiction
    | succ n =>
      have fresh : ∀ v ∈ p, v ∉ x::l := by
        intro v hv hh
        rcases List.mem_cons.mp hh with eq | hl
        · exact hn.notMem (eq ▸ hv)
        · exact hd v (List.mem_cons_of_mem _ hv) hl
      have htest := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 y e
      have hnext : cert f ok n y (x::l) = true := by simpa [fresh y (smem hp)] using htest
      obtain ⟨k,hk,hb⟩ := ih hn.of_cons fresh hnext
      exact ⟨k,by simp only [List.length_cons] at *; omega,hb⟩

def forward (x : J) : List J :=
  [[1,6],[2,7],[0,8],[6,9],[7,10],[8,11],[1,4],[2,5],[0,3],[4,12],[5,12],[3,12],[13],[9,10,11],[]][x.val]!
def next (rev : Bool) (x : J) : List J := if rev then (List.finRange 15).filter (fun v => x ∈ forward v) else forward x
def left (x : J) : ℕ := if x=14 then 14 else if 3 ≤ x.val ∧ x.val < 6 then 3 else 0
def right (x : J) : ℕ := if x.val < 3 ∨ x=14 then 14 else 13
def lo (r : Bool) (x : J) := if r then 14 - right x else left x
def hi (r : Bool) (x : J) := if r then 14 - left x else right x
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
lemma tested : ∀ (r : Bool) (x : J), cert (next r) (fun y k => decide (lo r x + k ≤ hi r y)) 16 x [] = true := by decide
lemma local_bound {r x y p} (h : Seg (fun u v => v ∈ next r u) x y p) (hn : p.Nodup) : p.length + lo r x ≤ hi r y + 1 := by
  obtain ⟨k,hk,hb⟩ := cert_sound h hn (l := []) (by simp) (tested r x)
  simp only [List.length_nil,Nat.zero_add] at hk
  have hh := of_decide_eq_true hb
  omega

def rev (i : I) : Bool := i.val < 14
def off (i : I) := if rev i then i.val else i.val - 14
def a (x : Node) := off x.i + lo (rev x.i) x.j
def b (x : Node) := off x.i + hi (rev x.i) x.j
abbrev inner (x y : Node) := x.i=y.i ∧ y.j ∈ next (rev x.i) x.j
def D : Digraph Node where Adj x y := inner x y ∨ b x < a y
instance (x y : Node) : Decidable (D.Adj x y) := inferInstanceAs (Decidable (inner x y ∨ b x < a y))
lemma project {x y : Node} {p} (h : Seg inner x y p) : y.i=x.i ∧ ∃ q, p=q.map (Node.mk x.i) ∧ Seg (fun u v => v ∈ next (rev x.i) u) x.j y.j q := by
  induction h with
  | one x => exact ⟨rfl,[x.j],rfl,.one _⟩
  | @step x y z p e h ih =>
    obtain ⟨hz,q,hq,hseg⟩ := ih
    obtain ⟨he,ha⟩ := e
    rw [← he] at hz hq hseg
    exact ⟨hz,x.j::q,by simp [hq],.step ha hseg⟩
lemma chunk {x y : Node} {p} (h : Seg inner x y p) (hn : p.Nodup) : p.length + a x ≤ b y + 1 := by
  obtain ⟨he,q,rfl,hq⟩ := project h
  have hh := local_bound hq hn.of_map
  simp only [List.length_map,a,b,he]
  omega
lemma bound {p : List Node} (hn : p.Nodup) (hc : List.IsChain D.Adj p) : p.length ≤ 28 := by
  cases p with
  | nil => simp
  | cons x l =>
    obtain ⟨z,hz⟩ := fromChain hc
    obtain ⟨y,q,hq,hs,hl⟩ := summary a b (c := inner) (r := D.Adj) (fun _ _ e => e) chunk hz hn
    have hh := chunk hq (hn.sublist hs)
    have test : ∀ (i : I) (j : J), off i + hi (rev i) j < 28 := by decide
    have hb : b z < 28 := test z.i z.j
    omega

lemma pathList {α : Type*} {G : Digraph α} {n : ℕ} {p : Fin (n+1) → α} (h : IsDirectedPath G p) :
    (List.ofFn p).Nodup ∧ List.IsChain G.Adj (List.ofFn p) := by
  refine ⟨?_, List.isChain_ofFn.mpr ?_⟩
  · rw [List.Nodup, List.pairwise_ofFn]
    exact fun i j hij eq => (ne_of_lt hij) (h.1 eq)
  · intro i hi
    exact h.2 ⟨i, by omega⟩

def root (i : I) : Node := ⟨i,14⟩
def spine : List Node := (List.finRange 28).map root
def tri (i : I) (t : Fin 3) : Node := ⟨i,⟨t.val,by omega⟩⟩
def small (t : Fin 3) : List J :=
  [[5,11,12,13,9,4,7,2,8,3,6,1],[3,9,12,13,10,5,8,0,6,4,7,2],[4,10,12,13,11,3,6,1,7,5,8,0]][t.val]!
def avoid (i : I) (t : Fin 3) : List Node :=
  let start := if rev i then i.val else i.val-11
  spine.take start ++ ((if rev i then (small t).reverse else small t).map (Node.mk i)) ++ spine.drop (start+12)
abbrev Good (p : List Node) := p.Nodup ∧ List.IsChain D.Adj p ∧ p.length=28
lemma spineGood : Good spine := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
lemma avoidGood : ∀ i t, Good (avoid i t) := by decide
abbrev near (x y : Node) := D.Adj x y ∨ D.Adj y x
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
lemma cover : ∀ (i : I) (t : Fin 3), ∀ v ∈ avoid i t, near (root i) v ∨ ∃ s : Fin 3, s ≠ t ∧ v = tri i s := by decide
lemma triNear : ∀ i (s t : Fin 3), s ≠ t → near (tri i s) (tri i t) := by decide
lemma irr (x : Node.{u}) : ¬(D.{u}).Adj x x := by
  have h : ∀ (i : I) (j : J), ¬(D.{u}).Adj ⟨i,j⟩ ⟨i,j⟩ := by decide
  exact h x.i x.j
lemma isolated {S : Set Node} (hs : S.Pairwise (fun x y => ¬D.Adj x y)) {x y : Node} (hx : x ∈ S) (hy : y ∈ S) : ¬ near x y := by
  intro e
  by_cases hh : x=y
  · subst y; exact e.elim (irr x) (irr x)
  · exact e.elim (hs hx hy hh) (hs hy hx (fun he => hh he.symm))

lemma goodPath {p : List Node} (hp : Good p) :
    ∃ f : Fin (27+1) → Node, IsDirectedPath D f ∧ List.ofFn f = p := by
  obtain ⟨hn,hc,hl⟩ := hp
  let f : Fin (27+1) → Node := fun i => p.get (Fin.cast hl.symm i)
  refine ⟨f, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i j eq
      have he := List.nodup_iff_injective_get.mp hn eq
      exact Fin.ext (congrArg (fun k : Fin p.length => k.val) he)
    · intro i
      exact List.isChain_iff_getElem.mp hc i.val (by have := i.isLt; omega)
  · apply List.ext_getElem
    · simpa only [List.length_ofFn] using hl.symm
    · intro i hi hp'
      simp only [List.getElem_ofFn, f, List.get_eq_getElem] <;> rfl
end LPX

open LPX in
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_stable_set_meeting_all_longest_directed_paths.main) := by
  intro h
  obtain ⟨S,hs,hit⟩ := @h Node _ D irr
  have meet : ∀ p, Good p → ∃ v ∈ S, v ∈ p := by
    intro p hp
    obtain ⟨f,hf,hp'⟩ := goodPath hp
    obtain ⟨i,hi⟩ := hit 27 f hf (by
      intro m q hq
      obtain ⟨hn,hc⟩ := pathList hq
      have hb := bound hn hc
      simp only [List.length_ofFn] at hb
      omega)
    have hm : f i ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i,rfl⟩
    exact ⟨f i,hi,hp' ▸ hm⟩
  obtain ⟨z,hz,hp⟩ := meet spine spineGood
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  have ht : ∃ t : Fin 3, ∀ s, tri i s ∈ S → s=t := by
    by_cases hex : ∃ t, tri i t ∈ S
    · obtain ⟨t,ht⟩ := hex
      exact ⟨t,fun s hs' => by by_contra e; exact isolated hs hs' ht (triNear i s t e)⟩
    · exact ⟨0,fun s hs' => (hex ⟨s,hs'⟩).elim⟩
  obtain ⟨t,ht⟩ := ht
  obtain ⟨v,hv,hp⟩ := meet (avoid i t) (avoidGood i t)
  rcases cover i t v hp with e | ⟨s,ne,rfl⟩
  · exact isolated hs hz hv e
  · exact ne (ht s hv)
