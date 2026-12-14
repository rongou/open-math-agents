import OMAReductions.R_oeis_a331562_R1
import Mathlib

/-!
# Reconstructing balanced nearest-neighbor words from ordered departures

The last departure at each vertex other than the terminal vertex points
toward that terminal vertex. Removing it leaves exactly k destinations per
vertex for a word having k+1 copies of each letter. Conversely, following
the departure stacks uses every entry: becoming stuck forces the current
vertex to be the prescribed end, and a nonempty residual row would force a
nonempty row at a smaller distance from the end. Thus the product of row
polynomials and two endpoint choices counts exactly the original words.

The original OEIS conjecture is due to Peter Bala. This proof specializes
the last-departure observation also described in project note #686680.

For the rational generating function, the companion `principal_minor_ratio`
shows that every principal minor of the band adjacency divides the same minor
of the band adjacency minus the all-ones matrix. A set of centers meets each
closed neighborhood exactly once. This gives an integral matrix factorization
and supplies the monomial-multiple hypothesis in Beukers, Houben and Straub,
Gauss congruences for rational functions in several variables, Proposition 5.1
(https://arxiv.org/abs/1710.00423). The application of their theorem is separate
from the Lean proof of the coefficient identity.
-/

namespace WordStacks
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The order of departures from each vertex of a word. The head of the word
    is kept separately so that the tail is a list of edge destinations. -/
def queues (s : V) : List V → V → List V
  | [] => fun _ => []
  | b::w => Function.update (queues b w) s (b::queues b w s)

def stop (s : V) : List V → V
  | [] => s
  | b::w => stop b w

def indic (x y : V) : ℤ := if x=y then 1 else 0

private def balance (Q : V→List V) (s t : V) : Prop :=
  ∀ i, ((Q i).length:ℤ)+indic t i = (∑ j,((Q j).count i:ℤ))+indic s i

private def rooted (Q : V→List V) (t : V) (height : V→ℕ) : Prop :=
  ∀ i, i≠t → Q i≠[] → ∃ pre j, Q i=pre++[j] ∧ height j<height i

def length (Q : V→List V) := ∑ i,(Q i).length

omit [Fintype V] in
theorem queues_visits (s : V) (w : List V) (i : V) :
    ((queues s w i).length:ℤ)+indic (stop s w) i = ((s::w).count i:ℤ) := by
  induction w generalizing s with
  | nil => by_cases e : s=i <;> simp [queues,stop,indic,e]
  | cons b w ih =>
    by_cases h : s=i
    · subst i
      simp only [queues,Function.update_self,List.length_cons,stop,List.count_cons_self,Nat.cast_succ]
      linarith only [ih b]
    · simp [queues,stop,Function.update_of_ne (Ne.symm h),List.count_cons,h,ih]

private theorem target_sum (Q : V→List V) (s b i : V) (l : List V) (e : Q s=b::l) :
    (∑ j, ((Q j).count i:ℤ)) = (∑ j, (((Function.update Q s l) j).count i:ℤ))+indic b i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  simp only [Function.update_self]
  have tail : ∑ j ∈ Finset.univ.erase s, ((Q j).count i:ℤ) = ∑ j ∈ Finset.univ.erase s, (((Function.update Q s l) j).count i:ℤ) := by
    apply Finset.sum_congr rfl; intro j hj; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e,tail]; by_cases h : b=i <;> simp [indic,h] <;> ring

private theorem pop_balance {Q : V→List V} {s b t : V} {l : List V} (e : Q s=b::l) (flow : balance Q s t) :
    balance (Function.update Q s l) b t := by
  intro i; have f := flow i; rw [target_sum _ _ _ _ _ e] at f
  by_cases h : i=s
  · subst i; rw [e] at f; simp [indic] at f ⊢; linarith
  · rw [Function.update_of_ne h]; simp [indic,Ne.symm h] at f ⊢; linarith

omit [Fintype V] in
private theorem pop_rooted {Q : V→List V} {s b t : V} {l : List V} {height : V→ℕ} (e : Q s=b::l) (tree : rooted Q t height) :
    rooted (Function.update Q s l) t height := by
  intro i it nonempty
  by_cases h : i=s
  · subst i; rw [Function.update_self] at nonempty ⊢
    obtain ⟨pre,j,eq,hj⟩ := tree s it (by rw [e]; simp)
    rw [e] at eq
    cases pre with
    | nil => simp at eq; exact False.elim (nonempty eq.2)
    | cons a pre => simp only [List.cons_append,List.cons.injEq] at eq; exact ⟨pre,j,eq.2,hj⟩
  · rw [Function.update_of_ne h] at nonempty ⊢; exact tree i it nonempty

private theorem pop_length {Q : V→List V} {s b : V} {l : List V} (e : Q s=b::l) : length Q = length (Function.update Q s l)+1 := by
  unfold length
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have tail : ∑ i ∈ Finset.univ.erase s,(Q i).length = ∑ i ∈ Finset.univ.erase s, ((Function.update Q s l) i).length := by
    apply Finset.sum_congr rfl; intro i hi; rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [tail,e,Function.update_self,List.length_cons]; omega

private theorem blocked {Q : V→List V} {s t : V} {height : V→ℕ} (empty : Q s=[]) (flow : balance Q s t) (tree : rooted Q t height) :
    s=t ∧ ∀ i,Q i=[] := by
  have atS := flow s
  rw [empty,List.length_nil,Nat.cast_zero,zero_add] at atS
  have nonneg : 0 ≤ ∑ j, ((Q j).count s:ℤ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have eq : s=t := by by_contra h; simp [indic,Ne.symm h] at atS; omega
  subst t; refine ⟨rfl,?_⟩
  by_contra! h
  let filled:=Finset.univ.filter (fun i => Q i≠[])
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,hv,minimal⟩ := filled.exists_min_image height ⟨w,by simpa [filled] using hw⟩
  have used : Q v≠[] := (Finset.mem_filter.mp hv).2
  obtain ⟨pre,j,last,small⟩ := tree v (fun h => used (h ▸ empty)) used
  have hj : 0<(Q v).count j := List.count_pos_iff.mpr (by rw [last]; simp)
  have one := Finset.single_le_sum (f:=fun a => ((Q a).count j:ℤ)) (fun _ _ => by positivity) (Finset.mem_univ v)
  have fj := flow j
  have qj : Q j≠[] := by intro q0; rw [q0] at fj; simp only [List.length_nil,Nat.cast_zero,zero_add] at fj; omega
  have := minimal j (by simpa [filled] using qj); omega

/-- Following the departure stacks reconstructs a unique walk using all of
    them if they have the stated imbalance and their final departures point
    strictly down a rank towards the prescribed terminal vertex. -/
theorem exists_word {Q : V→List V} {s t : V} {height : V→ℕ}
    (flow : ∀ i, ((Q i).length:ℤ)+(if t=i then 1 else 0) = (∑ j,((Q j).count i:ℤ))+(if s=i then 1 else 0))
    (tree : ∀ i, i≠t → Q i≠[] → ∃ pre j, Q i=pre++[j] ∧ height j<height i) :
    ∃! w : List V, queues s w=Q ∧ stop s w=t := by
  change balance Q s t at flow; change rooted Q t height at tree
  induction h : length Q using Nat.strong_induction_on generalizing s Q with
  | h n ih =>
    cases e : Q s with
    | nil =>
      obtain ⟨st,all⟩ := blocked e flow tree
      refine ⟨[],⟨funext (fun i => (all i).symm),st⟩,?_⟩
      intro w hw; cases w with
      | nil => rfl
      | cons b w => have z := congrFun hw.1 s; simp [queues,e] at z
    | cons b l =>
      let P:=Function.update Q s l
      have len := pop_length e
      obtain ⟨w,⟨qw,tw⟩,uniq⟩ := ih (length P) (by change length (Function.update Q s l)<n; omega) (Q:=P) (s:=b) (pop_balance e flow) (pop_rooted e tree) rfl
      refine ⟨b::w,⟨?_,tw⟩,?_⟩
      · funext i; by_cases eq : i=s
        · subst i; simp [queues,qw,P,e]
        · simp [queues,qw,P,Function.update_of_ne eq]
      · intro w' props; cases w' with
        | nil => have z:=congrFun props.1 s; simp [queues,e] at z
        | cons a w' =>
          have z:=congrFun props.1 s; simp [queues,e] at z
          obtain ⟨rfl,atS⟩ := z
          congr 1; apply uniq; refine ⟨?_,props.2⟩
          funext i; by_cases eq : i=s
          · subst i; simpa [P] using atS
          · have atI:=congrFun props.1 i; simpa [queues,P,Function.update_of_ne eq] using atI

end WordStacks


namespace WordStacks
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def validWalk (adj : V→V→Prop) (s : V) : List V → Prop
  | [] => True
  | b::w => adj s b ∧ validWalk adj b w

omit [Fintype V] in
theorem valid_queues (adj : V→V→Prop) (s : V) (w : List V) :
    validWalk adj s w ↔ ∀ i j, j∈queues s w i → adj i j := by
  induction w generalizing s with
  | nil => simp [validWalk,queues]
  | cons b w ih =>
    rw [validWalk,ih]
    constructor
    · rintro ⟨h,all⟩ i j mem
      by_cases eq : i=s
      · subst i; simp only [queues,Function.update_self,List.mem_cons] at mem
        exact mem.elim (fun e => e ▸ h) (all s j)
      · simpa only [queues,Function.update_of_ne eq] using all i j (by simpa only [queues,Function.update_of_ne eq] using mem)
    · intro all
      refine ⟨all s b (by simp [queues]),?_⟩; intro i j mem
      apply all
      by_cases eq : i=s
      · subst i; simp [queues,mem]
      · simpa only [queues,Function.update_of_ne eq] using mem

theorem queues_incoming (s : V) (w : List V) (j : V) :
    (∑ i, (queues s w i).count j) = w.count j := by
  induction w generalizing s with
  | nil => simp [queues]
  | cons b w ih =>
    have h := ih b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at h ⊢
    simp only [queues,Function.update_self,List.count_cons]
    have e : ∑ i ∈ Finset.univ.erase s, ((Function.update (queues b w) s (b::queues b w s)) i).count j = ∑ i ∈ Finset.univ.erase s, (queues b w i).count j := by
      apply Finset.sum_congr rfl; intro i hi; rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [e]; omega

variable {n : ℕ}
abbrev Vert (n : ℕ) := Fin (n+1)
abbrev near (x y : Vert n) : Prop := |(x.val:ℤ)-(y.val:ℤ)|≤1

def toward (i t : Vert n) : Vert n := ⟨if i.val<t.val then i.val+1 else i.val-1, by split_ifs <;> omega⟩

def height (t i : Vert n) := if i.val<t.val then t.val-i.val else i.val-t.val

theorem toward_lower {i t : Vert n} (ne : i≠t) : height t (toward i t) < height t i := by
  have nv : i.val≠t.val := fun h => ne (Fin.ext h)
  unfold height toward; dsimp; split_ifs <;> omega

theorem near_toward (i t : Vert n) : near i (toward i t) := by
  unfold near toward; dsimp; split_ifs <;> rw [abs_le] <;> omega

private theorem avoids (s i : Vert n) (w : List (Vert n)) (smooth : validWalk near s w) (absent : i∉s::w) :
    (s.val < i.val ↔ (stop s w).val < i.val) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨step,rest⟩ := smooth
    simp only [List.mem_cons,not_or] at absent
    have hs : s.val≠i.val := fun h => absent.1 (Fin.ext h).symm
    have hb : b.val≠i.val := fun h => absent.2.1 (Fin.ext h).symm
    have mid : s.val < i.val ↔ b.val < i.val := by rw [near,abs_le] at step; omega
    exact mid.trans (ih b rest (by simpa only [List.mem_cons,not_or] using absent.2))

theorem last_toward (s : Vert n) (w : List (Vert n)) (i : Vert n) (smooth : validWalk near s w)
    (ne : i≠stop s w) (nonempty : queues s w i ≠ []) : ∃ pre, queues s w i = pre++[toward i (stop s w)] := by
  induction w generalizing s with
  | nil => simp [queues] at nonempty
  | cons b w ih =>
    obtain ⟨step,rest⟩ := smooth
    change i≠stop b w at ne
    by_cases h : i=s
    · subst i; by_cases q0 : queues b w s=[]
      · have visits := queues_visits b w s
        rw [q0] at visits; unfold indic at visits
        have nz : stop b w≠s := Ne.symm ne
        simp [nz] at visits
        have absent : s∉b::w := List.count_eq_zero.mp (by omega)
        have side := avoids b s w rest absent
        have sb : s.val≠b.val := fun e => absent (List.mem_cons.mpr (Or.inl (Fin.ext e)))
        have st : s.val≠(stop b w).val := fun e => ne (Fin.ext e)
        have eq : b=toward s (stop b w) := by
          apply Fin.ext; unfold toward; dsimp; rw [near,abs_le] at step; split_ifs <;> omega
        refine ⟨[],?_⟩; simp only [queues,Function.update_self,q0,List.nil_append,stop]; rw [← eq]
      · obtain ⟨l,e⟩ := ih b rest ne q0
        exact ⟨b::l,by simp [queues,stop,e]⟩
    · simp only [queues,Function.update_of_ne h] at nonempty ⊢; exact ih b rest ne nonempty

end WordStacks


namespace WordStacks
open Finset
variable {n : ℕ}

def addLast (t : Vert n) (R : Vert n → List (Vert n)) (i : Vert n) : List (Vert n) :=
  if i=t then R i else R i ++ [toward i t]

private def selected (i t j : Vert n) : ℤ := if i=t then 0 else indic (toward i t) j

private theorem selected_eq (i t j : Vert n) : selected i t j =
    (if i.val+1=j.val ∧ j.val≤t.val then 1 else 0) + (if j.val+1=i.val ∧ t.val≤j.val then 1 else 0) := by
  simp only [selected,indic,toward,Fin.ext_iff]
  split_ifs <;> omega

private theorem left_count (j : Vert n) : (∑ i : Vert n, if i.val+1=j.val then (1:ℤ) else 0) = if j.val=0 then 0 else 1 := by
  by_cases z : j.val=0
  · simp [z]
  · let v : Vert n := ⟨j.val-1,by omega⟩
    have iff (i : Vert n) : i.val+1=j.val ↔ i=v := by change _ ↔ i=⟨_,_⟩; rw [Fin.ext_iff]; dsimp; omega
    simp [iff,z]

private theorem right_count (j : Vert n) : (∑ i : Vert n, if j.val+1=i.val then (1:ℤ) else 0) = if j.val=n then 0 else 1 := by
  by_cases z : j.val=n
  · have h (i : Vert n) : j.val+1≠i.val := by omega
    rw [if_pos z]; exact Finset.sum_eq_zero (fun i _ => if_neg (h i))
  · let v : Vert n := ⟨j.val+1,by omega⟩
    have iff (i : Vert n) : j.val+1=i.val ↔ i=v := by rw [Fin.ext_iff]; dsimp [v]; omega
    simp [iff,z]

/-- The extra departures form the path oriented towards t. The two boundary
    contributions remain valid for a path consisting of a single vertex. -/
theorem tree_degrees (t j : Vert n) :
    (∑ i, selected i t j) + indic 0 j + indic (Fin.last n) j = 1 + indic t j := by
  simp_rw [selected_eq]; rw [Finset.sum_add_distrib]
  by_cases lo : j.val≤t.val <;> by_cases hi : t.val≤j.val <;>
    simp only [lo,hi,and_true,and_false,if_false,Finset.sum_const_zero,left_count,right_count,indic,Fin.ext_iff,Fin.val_zero,Fin.val_last] <;> split_ifs <;> omega

theorem targets (t : Vert n) (R : Vert n → List (Vert n)) (j : Vert n) :
    (∑ i, ((addLast t R i).count j :ℤ)) + indic 0 j + indic (Fin.last n) j =
       (∑ i, ((R i).count j : ℤ)) + 1 + indic t j := by
  have atI (i : Vert n) : ((addLast t R i).count j:ℤ) = ((R i).count j : ℤ)+selected i t j := by
    by_cases h : i=t <;> by_cases d : toward i t=j <;> simp [addLast,selected,indic,h,d]
  simp_rw [atI]; rw [Finset.sum_add_distrib]; linear_combination tree_degrees t j

theorem queue_length (k : ℕ) (t : Vert n) (R : Vert n → List (Vert n)) (len : ∀ i,(R i).length=k) (j : Vert n) :
    ((addLast t R j).length:ℤ)+indic t j = k+1 := by
  by_cases h : t=j
  · subst j; simp [addLast,indic,len]
  · simp [addLast,indic,len,h,Ne.symm h]

def StackCondition (k : ℕ) (s t : Vert n) (R : Vert n→List (Vert n)) : Prop :=
  (∀ i,(R i).length=k) ∧ (∀ i j, j∈R i → near i j) ∧
  ∀ j, (∑ i, ((R i).count j : ℤ))+indic s j+indic t j = k+indic 0 j+indic (Fin.last n) j

def WordCondition (k : ℕ) (s : Vert n) (w : List (Vert n)) : Prop :=
  validWalk near s w ∧ ∀ j, (s::w).count j = k+1

/-- Each pair of endpoints and each admissible stack of k departures per
    vertex recovers exactly one balanced word with k+1 visits per vertex. -/
theorem recover {k : ℕ} {s t : Vert n} {R : Vert n→List (Vert n)} (h : StackCondition k s t R) :
    ∃! w : List (Vert n), WordCondition k s w ∧ queues s w=addLast t R ∧ stop s w=t := by
  obtain ⟨len,nearby,deg⟩ := h
  have flow (j : Vert n) : ((addLast t R j).length:ℤ)+indic t j = (∑ i, ((addLast t R i).count j:ℤ))+indic s j := by
    rw [queue_length k t R len]; linear_combination -(targets t R j) - deg j
  have tree (i : Vert n) (it : i≠t) (_ : addLast t R i≠[]) :
      ∃ pre j,addLast t R i=pre++[j] ∧ height t j<height t i := ⟨R i,toward i t,by simp [addLast,it],toward_lower it⟩
  obtain ⟨w,⟨qw,tw⟩,unique⟩ := exists_word (s:=s) (t:=t) (height:=height t) flow tree
  refine ⟨w,⟨⟨?_,?_⟩,qw,tw⟩,fun v hv => unique v hv.2⟩
  · rw [valid_queues,qw]; intro i j mem
    by_cases it : i=t
    · apply nearby; simpa [addLast,it] using mem
    · rcases (by simpa [addLast,it] using mem : j∈R i ∨ j=toward i t) with old|eq
      · exact nearby i j old
      · rw [eq]; exact near_toward i t
  · intro j; have visits := queues_visits s w j; rw [qw,tw,queue_length k t R len] at visits; exact_mod_cast visits.symm

def trim (s : Vert n) (w : List (Vert n)) (i : Vert n) := if i=stop s w then queues s w i else (queues s w i).dropLast

theorem restore {k : ℕ} {s : Vert n} {w : List (Vert n)} (h : WordCondition k s w) :
    addLast (stop s w) (trim s w) = queues s w := by
  funext i; by_cases eq : i=stop s w
  · simp [addLast,trim,eq]
  · have visit := queues_visits s w i; rw [h.2 i] at visit; simp [indic,Ne.symm eq] at visit
    have used : queues s w i≠[] := by intro nil; rw [nil] at visit; simp at visit; omega
    obtain ⟨pre,last⟩ := last_toward s w i h.1 eq used
    simp [addLast,trim,eq,last]

theorem encode_condition {k : ℕ} {s : Vert n} {w : List (Vert n)} (h : WordCondition k s w) :
    StackCondition k s (stop s w) (trim s w) := by
  let t:=stop s w
  let R:=trim s w
  have recov : addLast t R=queues s w := restore h
  have len (i : Vert n) : (R i).length=k := by
    have v := queues_visits s w i; rw [h.2 i] at v
    by_cases it : i=t
    · have eq : i=stop s w := it
      simp [R,trim,eq,indic] at *; omega
    · have ne : stop s w≠i := Ne.symm it
      simp [R,trim,show i≠stop s w from it,List.length_dropLast,indic,ne] at v ⊢; omega
  refine ⟨len,?_,?_⟩
  · intro i j hj; apply (valid_queues near s w).mp h.1 i j
    by_cases it : i=t
    · simpa [trim,show i=stop s w from it] using hj
    · change j∈(trim s w i) at hj
      rw [trim,if_neg (show i≠stop s w from it)] at hj
      exact (List.dropLast_subset _) hj
  · intro j; have incoming := queues_incoming s w j
    have tgt := targets t R j; rw [recov] at tgt
    have inc : (∑ i, ((queues s w i).count j:ℤ)) = (w.count j:ℤ) := by exact_mod_cast incoming
    rw [inc] at tgt
    have bal := h.2 j
    have first : ((w.count j:ℤ))+indic s j=k+1 := by
      by_cases eq : s=j <;> simp [indic,eq] at bal ⊢ <;> omega
    linear_combination -tgt+first

end WordStacks


namespace WordStacks
open Finset OMA.S_oeis_a331562
noncomputable section

abbrev Words (n k : ℕ) := {w : Vert n × List (Vert n) // WordCondition k w.1 w.2}
abbrev Stacks (n k : ℕ) := {p : Vert n × Vert n × (Vert n→List (Vert n)) // StackCondition k p.1 p.2.1 p.2.2}

def encode {n k : ℕ} (p : Words n k) : Stacks n k :=
  ⟨(p.val.1,stop p.val.1 p.val.2,trim p.val.1 p.val.2), encode_condition p.property⟩

private theorem compatible {n k : ℕ} (w : Words n k) (p : Stacks n k) : encode w=p ↔
    w.val.1=p.val.1 ∧ stop w.val.1 w.val.2=p.val.2.1 ∧ queues w.val.1 w.val.2 = addLast p.val.2.1 p.val.2.2 := by
  obtain ⟨⟨s,w⟩,hw⟩ := w; obtain ⟨⟨v,t,R⟩,hp⟩ := p
  simp only [encode,Subtype.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,(restore hw).symm⟩
  · rintro ⟨rfl,rfl,eq⟩; refine ⟨rfl,rfl,?_⟩
    funext i; by_cases h : i=stop s w <;> simp [trim,eq,addLast,h]

def wordsEquivStacks (n k : ℕ) : Words n k ≃ Stacks n k := Equiv.ofBijective encode (by
  constructor
  · intro w v eq
    let p:=encode w
    obtain ⟨s,t,q⟩ := (compatible w p).mp rfl
    obtain ⟨s',t',q'⟩ := (compatible v p).mp eq.symm
    have ex := recover p.property
    apply Subtype.ext; apply Prod.ext (s.trans s'.symm)
    exact ex.unique (y₁:=w.val.2) (y₂:=v.val.2)
      (by rw [← s]; exact ⟨w.property,q,t⟩) (by rw [← s']; exact ⟨v.property,q',t'⟩)
  · intro p; obtain ⟨w,⟨hw,qs,stop⟩,_⟩ := recover p.property
    exact ⟨⟨(p.val.1,w),hw⟩,(compatible _ _).mpr ⟨rfl,stop,qs⟩⟩)

abbrev IndexedWords (n k : ℕ) := {f : Fin ((n+1)*(k+1)) → Vert n // Balanced (n+1) (k+1) f ∧ Smooth (n+1) (k+1) f}

theorem count_ofFn {α : Type*} [DecidableEq α] {m : ℕ} (f : Fin m→α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter (fun i => f i=a)).card := by
  have toSum : ∀ {s : ℕ} (g : Fin s → α), (List.ofFn g).count a = ∑ i : Fin s, if g i=a then 1 else 0 := by
    intro s g; induction s with
    | zero => simp
    | succ s ih => rw [List.ofFn_succ,Fin.sum_univ_succ,List.count_cons,ih]; split_ifs <;> simp_all <;> omega
  simpa using toSum f

private theorem chain_iff {V : Type*} (adj : V→V→Prop) (s : V) (w : List V) : (s::w).IsChain adj ↔ validWalk adj s w := by
  induction w generalizing s with
  | nil => simp [validWalk]
  | cons b w ih => simp only [List.isChain_cons_cons,ih,validWalk]

private theorem smooth_iff (n k : ℕ) (f : Fin ((n+1)*(k+1)) → Vert n) :
    Smooth (n+1) (k+1) f ↔ (List.ofFn f).IsChain near := by
  rw [List.isChain_ofFn]; constructor
  · intro h i hi; exact h ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl
  · intro h i j hj; obtain ⟨i,hi⟩ := i; obtain ⟨j,hj'⟩ := j; dsimp at hj; subst j; exact h i hj'

private theorem sum_count {n : ℕ} (l : List (Vert n)) : ∑ i, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.count_cons,Finset.sum_add_distrib,ih,List.length_cons]; simp

private theorem correct_length {n k : ℕ} (s : Vert n) (w : List (Vert n)) (hw : WordCondition k s w) :
    (s::w).length = (n+1)*(k+1) := by
  rw [← sum_count,Finset.sum_congr rfl fun i _ => hw.2 i]; simp

private def full (n k : ℕ) := {l : List (Vert n) // l.length=(n+1)*(k+1) ∧ l.IsChain near ∧ ∀ j,l.count j=k+1}

def readList {α : Type*} (l : List α) {N : ℕ} (h : l.length=N) (i : Fin N) := l.get (Fin.cast h.symm i)

theorem ofFn_read {α : Type*} (l : List α) {N : ℕ} (h : l.length=N) : List.ofFn (readList l h)=l := by
  subst N; have same : readList l rfl = l.get := by funext i; rfl
  rw [same]; exact List.ofFn_get l

private def indexedEquiv (n k : ℕ) : IndexedWords n k ≃ full n k where
  toFun := fun ⟨f,h⟩ => ⟨List.ofFn f,List.length_ofFn,h.2 |> (smooth_iff n k f).mp,fun j => (count_ofFn f j).trans (h.1 j)⟩
  invFun := fun ⟨l,h⟩ =>
    let f := readList l h.1
    have e : List.ofFn f=l := ofFn_read l h.1
    ⟨f,fun j => (count_ofFn f j).symm.trans (by rw [e]; exact h.2.2 j), (smooth_iff n k f).mpr (by rw [e]; exact h.2.1)⟩
  left_inv := by rintro ⟨f,h⟩; apply Subtype.ext; apply List.ofFn_injective; exact ofFn_read (List.ofFn f) List.length_ofFn
  right_inv := by rintro ⟨l,h⟩; apply Subtype.ext; exact ofFn_read l h.1

private def fullEquiv (n k : ℕ) : Words n k ≃ full n k := Equiv.ofBijective
  (fun w => ⟨w.val.1::w.val.2,correct_length _ _ w.property,(chain_iff _ _ _).mpr w.property.1,w.property.2⟩) (by
    constructor
    · intro a b eq; apply Subtype.ext; exact Prod.ext (List.cons.inj (congrArg Subtype.val eq)).1 (List.cons.inj (congrArg Subtype.val eq)).2
    · rintro ⟨l,len,chain,counts⟩; cases l with
      | nil => simp at len
      | cons s w => exact ⟨⟨(s,w),(chain_iff _ _ _).mp chain,counts⟩,rfl⟩)

/-- The registered balanced-word count is the cardinality of the independent
    row stacks subject to a single collection of target multiplicities. -/
theorem count_stacks (n k : ℕ) : A (n+1) (k+1) = Nat.card (Stacks n k) := by
  classical
  have e : IndexedWords n k ≃ Stacks n k := ((indexedEquiv n k).trans (fullEquiv n k).symm).trans (wordsEquivStacks n k)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  unfold A; rw [Finset.filter_filter]; exact (Fintype.card_of_subtype _ (by simp)).symm

end
end WordStacks


namespace WordStacks
open Finset MvPolynomial OMA.S_oeis_a331562
noncomputable section

abbrev Slot (n k : ℕ) := Fin 2 ⊕ Vert n × Fin k
abbrev Fill (n k : ℕ) := Slot n k → Vert n

private def options {n k : ℕ} (a : Slot n k) : Finset (Vert n) := match a with
  | .inl _ => univ
  | .inr (i,_) => univ.filter (near i)

/-- The two endpoints have one extra occurrence in the target monomial. -/
def target (n k : ℕ) : Vert n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j =>
  k+(if (0:Vert n)=j then 1 else 0)+(if Fin.last n=j then 1 else 0))

/-- Each vertex supplies `k` independent choices of a neighbor or itself.
    The remaining two variables choose the two (possibly equal) word endpoints. -/
def numerator (n k : ℕ) : MvPolynomial (Vert n) ℕ :=
  (∑ j : Vert n, X j)^2 * ∏ i : Vert n, (∑ j ∈ univ.filter (near i), X j)^k

private def exponent {n k : ℕ} (f : Fill n k) : Vert n →₀ ℕ := ∑ d, Finsupp.single (f d) 1
private def rows {n k : ℕ} (f : Fill n k) (i : Vert n) := List.ofFn (fun l : Fin k => f (.inr (i,l)))
private def admissible (n k : ℕ) : Finset (Fill n k) :=
  (Fintype.piFinset options).filter (fun f => exponent f = target n k)

private theorem expansion (n k : ℕ) : (numerator n k).coeff (target n k) = (admissible n k).card := by
  have product : (∏ d : Slot n k, ∑ j ∈ options d, (X j : MvPolynomial (Vert n) ℕ)) = numerator n k := by
    rw [Fintype.prod_sum_type,Fintype.prod_prod_type]; simp [options,numerator]
  have mono (f : Fill n k) : (∏ d, (X (f d) : MvPolynomial (Vert n) ℕ)) = monomial (exponent f) 1 :=
    (monomial_sum_one Finset.univ (fun d => Finsupp.single (f d) 1)).symm
  rw [← product,Finset.prod_univ_sum,coeff_sum]; simp only [mono,coeff_monomial]; simp [admissible]

private theorem histogram {n k : ℕ} (f : Fill n k) (j : Vert n) :
    exponent f j = (∑ i, (rows f i).count j) + (if f (.inl 0)=j then 1 else 0) + (if f (.inl 1)=j then 1 else 0) := by
  rw [exponent,Finsupp.finsetSum_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  have part (i : Vert n) : ∑ l : Fin k, Finsupp.single (f (.inr (i,l))) (1:ℕ) j = (rows f i).count j := by
    rw [rows,count_ofFn]; simp [Finsupp.single_apply]
  have sumrow (i : Vert n) : (∑ l : Fin k, if f (.inr (i,l))=j then 1 else 0) = (rows f i).count j := by simpa only [Finsupp.single_apply] using part i
  simp only [Finsupp.single_apply,sumrow]; omega

private theorem pack_test {n k : ℕ} (f : Fill n k) : f ∈ admissible n k ↔ StackCondition k (f (.inl 0)) (f (.inl 1)) (rows f) := by
  rw [admissible,Finset.mem_filter,Fintype.mem_piFinset]
  have near_iff : (∀ a, f a ∈ options a) ↔ ∀ i j, j∈rows f i → near i j := by
    constructor
    · intro h i j hj; obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hj; simpa [options] using h (.inr (i,l))
    · intro h d; cases d with
      | inl a => simp [options]
      | inr p => apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _,h p.1 _ (List.mem_ofFn.mpr ⟨p.2,rfl⟩)⟩
  have atJ (j : Vert n) : exponent f j=target n k j ↔
      (∑ i,((rows f i).count j:ℤ))+indic (f (.inl 0)) j+indic (f (.inl 1)) j=k+indic 0 j+indic (Fin.last n) j := by
    rw [histogram]; unfold target indic; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    constructor <;> intro h <;> exact_mod_cast h
  rw [near_iff, DFunLike.ext_iff]
  unfold StackCondition
  constructor
  · rintro ⟨hn,hs⟩; exact ⟨fun _ => List.length_ofFn,hn,fun j => (atJ j).mp (hs j)⟩
  · rintro ⟨_,hn,hs⟩; exact ⟨hn,fun j => (atJ j).mpr (hs j)⟩

private def packed {n k : ℕ} (f : ↥(admissible n k)) : Stacks n k :=
  ⟨(f.val (.inl 0), f.val (.inl 1),rows f.val),(pack_test f.val).mp f.property⟩

private theorem bijective_packed (n k : ℕ) : Function.Bijective (@packed n k) := by
  constructor
  · rintro ⟨f,hf⟩ ⟨g,hg⟩ same
    have e := congrArg Subtype.val same
    change (f (.inl 0),f (.inl 1),rows f) = (g (.inl 0),g (.inl 1),rows g) at e
    obtain ⟨a,b,c⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    apply Subtype.ext; funext d; cases d with
    | inl i => fin_cases i <;> assumption
    | inr p => exact congrFun (List.ofFn_injective (congrFun c p.1)) p.2
  · rintro ⟨⟨s,t,R⟩,hp⟩
    let f : Fill n k := Sum.elim (fun d => if d=0 then s else t) (fun ⟨i,l⟩ => readList (R i) (hp.1 i) l)
    have start : f (.inl 0)=s := by simp [f]
    have finish : f (.inl 1)=t := by simp [f]
    have e : rows f=R := by funext i; exact ofFn_read (R i) (hp.1 i)
    have ok : f∈admissible n k := (pack_test _).mpr (by rw [start,finish,e]; exact hp)
    refine ⟨⟨f,ok⟩,Subtype.ext ?_⟩; change (f (.inl 0),f (.inl 1),rows f) = (s,t,R); rw [start,finish,e]

/-- A uniform single-coefficient formula for every positive row and column of A331562. -/
theorem word_coefficient (n k : ℕ) : A (n+1) (k+1) = (numerator n k).coeff (target n k) := by
  rw [count_stacks,expansion,← Nat.card_congr (Equiv.ofBijective _ (bijective_packed n k)),Nat.card_eq_fintype_card,Fintype.card_coe]

end
end WordStacks


namespace PathCenters
open Finset Matrix

/-- Any finite union of paths admits a set of centers meeting the closed
    neighborhood of each vertex exactly once. -/
theorem centers (S : Finset ℤ) : ∃ D : Finset ℤ, D⊆S ∧ ∀ x∈S, ∑ d∈D,(if |x-d|≤1 then (1:ℤ) else 0) = 1 := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases empty : S=∅
  · subst S; exact ⟨∅,Finset.Subset.rfl,by simp⟩
  have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  let a:=S.min' nonempty
  have ha : a∈S := Finset.min'_mem _ _
  have least (x : ℤ) (hx : x∈S) : a ≤ x := Finset.min'_le _ _ hx
  by_cases next : a+1∈S
  · let T:=S.filter (fun x => a+3≤x)
    have st : T⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun eq => by
      have no : a∉T := by simp [T]
      exact no (eq ▸ ha)⟩
    obtain ⟨D,sub,cover⟩ := ih T st
    have bound (z : ℤ) (hz : z∈D) := (Finset.mem_filter.mp (sub hz)).2
    let c:=if a+3∈D then a else a+1
    have cm : c∈S := by dsimp [c]; split_ifs <;> assumption
    have lc : a≤c := by dsimp [c]; split_ifs <;> omega
    have uc : c≤a+1 := by dsimp [c]; split_ifs <;> omega
    have nc : c∉D := fun h => (by have := bound c h; omega)
    refine ⟨insert c D,Finset.insert_subset cm (fun _ hx => (Finset.mem_filter.mp (sub hx)).1),?_⟩
    intro x hx; rw [Finset.sum_insert nc]
    by_cases inT : a+3≤x
    · have h := cover x (Finset.mem_filter.mpr ⟨hx,inT⟩)
      rw [h,if_neg (by rw [abs_le]; omega),zero_add]
    have ll := least x hx
    by_cases close : x≤a+1
    · have zero : ∑ d∈D,(if |x-d|≤1 then (1:ℤ) else 0)=0 := Finset.sum_eq_zero (fun d hd => if_neg (by have := bound d hd; rw [abs_le]; omega))
      rw [zero,if_pos (by rw [abs_le]; omega),add_zero]
    · have xx : x=a+2 := by omega
      have eq (d : ℤ) (hd : d∈D) : (if |x-d|≤1 then (1:ℤ) else 0)=(if d=a+3 then 1 else 0) := by
        have hd' := bound d hd; simp only [abs_le]; split_ifs <;> omega
      rw [Finset.sum_congr rfl eq]; by_cases inside : a+3∈D <;> simp [inside,c,xx]
  · let T:=S.erase a
    obtain ⟨D,sub,cover⟩ := ih T (Finset.erase_ssubset ha)
    have bound (z : ℤ) (hz : z∈T) : a+2≤z := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
      have le := least z mem; have no : z≠a+1 := fun e => next (e ▸ mem); omega
    have nc : a∉D := fun h => (by have := bound a (sub h); omega)
    refine ⟨insert a D,Finset.insert_subset ha (sub.trans (Finset.erase_subset _ _)),?_⟩
    intro x hx; rw [Finset.sum_insert nc]; by_cases eq : x=a
    · subst x; have zero : ∑ d∈D,(if |a-d|≤1 then (1:ℤ) else 0)=0 := Finset.sum_eq_zero (fun d hd => if_neg (by have := bound d (sub hd); rw [abs_le]; omega))
      simp [zero]
    · have h : x∈T := Finset.mem_erase.mpr ⟨eq,hx⟩
      rw [cover x h,if_neg (by have := bound x h; rw [abs_le]; omega),zero_add]

variable {I : Type*} [Fintype I] [DecidableEq I]

def band (pos : I→ℤ) : Matrix I I ℤ := fun i j => if |pos i-pos j|≤1 then 1 else 0

omit [DecidableEq I] in
private theorem weight_vector (pos : I→ℤ) (inj : Function.Injective pos) :
    ∃ w : I→ℤ, (∀ i,w i=0 ∨ w i=1) ∧ band pos *ᵥ w=fun _ => 1 := by
  classical
  let S:=Finset.univ.image pos
  obtain ⟨D,sub,cover⟩ := centers S
  let w (i : I) : ℤ := if pos i∈D then 1 else 0
  refine ⟨w,fun i => by dsimp [w]; split_ifs <;> simp,?_⟩
  funext i
  let h (z : ℤ) := if |pos i-z|≤1 then (1:ℤ) else 0
  have d := cover (pos i) (Finset.mem_image_of_mem pos (Finset.mem_univ _))
  have eq : ∑ z∈S,(if z∈D then h z else 0) = 1 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub]; exact d
  rw [show S=Finset.univ.image pos from rfl,Finset.sum_image (g:=pos) (f:=fun z => if z∈D then h z else 0) (fun _ _ _ _ h => inj h)] at eq
  change (∑ j, (if |pos i-pos j|≤1 then (1:ℤ) else 0)*w j) = 1
  simpa only [w,mul_ite,mul_one,mul_zero,h] using eq

/-- The numerator minor is an integer multiple of the corresponding
    denominator minor, including when that minor is singular. -/
theorem principal_minor_ratio (pos : I→ℤ) (inj : Function.Injective pos) :
    (band pos).det ∣ (band pos - (Matrix.of fun _ _ => (1:ℤ))).det := by
  classical
  obtain ⟨w,_,solve⟩ := weight_vector pos inj
  let C := Matrix.replicateCol (Fin 1) w
  let R := Matrix.replicateRow (Fin 1) (fun _ : I => (1:ℤ))
  have u : band pos * C * R = Matrix.of (fun _ _ => (1:ℤ)) := by
    ext i j; simp only [Matrix.mul_apply,Fin.sum_univ_one,C,R,replicateRow_apply,replicateCol_apply,mul_one,Matrix.of_apply]
    exact congrFun solve i
  have factor : band pos * (1-C*R) = band pos-Matrix.of (fun _ _ => (1:ℤ)) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,u]
  exact ⟨(1-C*R).det,by rw [← factor,Matrix.det_mul]⟩

end PathCenters

theorem OMA.solution : OMA.R_oeis_a331562_R1.H1 := WordStacks.word_coefficient
