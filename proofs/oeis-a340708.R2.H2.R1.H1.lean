import OMAReductions.R_oeis_a340708_R2_H2_R1
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Filter
import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Range

namespace ResistorRows

abbrev Row := List Nat
abbrev Table := List Row

def span (n i : Nat) : List Nat := List.range' (i+1) (n-(i+1))

def incoming (rows : Table) (i : Nat) : Nat :=
  (rows.filter (fun r => r.contains i)).length

def same (left : Table) (j k : Nat) : Bool :=
  left.all (fun r => r.contains j == r.contains k)

def canonical (n : Nat) (D : Nat → Nat) (left : Table) (row : Row) : Bool :=
  row.all (fun k => (span n left.length).all (fun j =>
    !(decide (j < k) && (D j == D k) && same left j k) || row.contains j))

def choices (n : Nat) (D : Nat → Nat) (left : Table) : List Row :=
  if incoming left left.length ≤ D left.length then
    ((span n left.length).sublistsLen (D left.length - incoming left left.length)).filter
      (canonical n D left)
  else []

def dfs (n : Nat) (D : Nat → Nat) : Nat → Table → List Table
  | 0,left => [left]
  | m+1,left => (choices n D left).flatMap (fun r => dfs n D m (left ++ [r]))

theorem mem_dfs_of_options (n : Nat) (D : Nat → Nat) (left tail : Table)
    (h : ∀ t : Fin tail.length, tail[t] ∈ choices n D (left ++ tail.take t)) :
    left ++ tail ∈ dfs n D tail.length left := by
  induction tail generalizing left with
  | nil => simp [dfs]
  | cons r tail ih =>
    simp only [List.length_cons, dfs, List.mem_flatMap]
    refine ⟨r, ?_, ?_⟩
    · simpa using h ⟨0,Nat.zero_lt_succ _⟩
    · simpa [List.append_assoc] using ih (left ++ [r]) (fun t => by
        simpa [List.take_succ_cons, List.append_assoc] using h t.succ)

theorem option_of_filter (n i : Nat) (D : Nat → Nat) (left : Table) (keep : Nat → Bool)
    (hi : i = left.length)
    (heq : ((span n i).filter keep).length + incoming left i = D i)
    (hc : canonical n D left ((span n i).filter keep) = true) :
    (span n i).filter keep ∈ choices n D left := by
  subst i
  unfold choices
  rw [if_pos (by omega)]
  apply List.mem_filter.mpr
  exact ⟨List.mem_sublistsLen.mpr ⟨List.filter_sublist, by omega⟩, hc⟩

def up (n : Nat) (G : Nat → Nat → Bool) (i : Nat) : Row := (span n i).filter (G i)

def tab (n : Nat) (G : Nat → Nat → Bool) : Table := (List.range n).map (up n G)

private theorem prefix_rows (n : Nat) (G : Nat → Nat → Bool) (i : Fin n) :
    (tab n G).take i = (List.range i).map (up n G) := by
  rw [tab, ← List.map_take, List.take_range]
  simp [Nat.min_eq_left i.isLt.le]

private theorem prefix_same_iff (n : Nat) (G : Nat → Nat → Bool) (i j k : Nat)
    (hij : i < j) (hik : i<k) (hj : j < n) (hk : k < n) :
    same ((List.range i).map (up n G)) j k = true ↔
      ∀ a : Nat, a<(i:Nat) → G a j = G a k := by
  simp only [same, List.all_map, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor <;> intro h a ha
  · have h' := h a ha
    have hj' : j ∈ span n a := by
      simp [span, List.mem_range'_1]; omega
    have hk' : k ∈ span n a := by
      simp [span, List.mem_range'_1]; omega
    simpa [up, List.contains_iff_mem, List.mem_filter, hj',hk'] using h'
  · have hj' : j ∈ span n a := by
      simp [span, List.mem_range'_1]; omega
    have hk' : k ∈ span n a := by
      simp [span, List.mem_range'_1]; omega
    simp [up, List.contains_iff_mem, List.mem_filter, hj',hk', h a ha]

theorem canonical_tab (n : Nat) (D : Nat → Nat) (G : Nat → Nat → Bool) (i : Fin n)
    (H : ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true) :
    canonical n D ((tab n G).take i) (up n G i) = true := by
  rw [prefix_rows]
  simp only [canonical, List.length_map, List.length_range, List.all_eq_true]
  intro k hk j hj
  have hk' : k ∈ span n i := (List.mem_filter.mp hk).1
  have hj' := hj
  have hsk : i<k ∧ k < n := by
    simp [span,List.mem_range'_1] at hk'; omega
  have hsj : i < j ∧ j < n := by
    simp [span,List.mem_range'_1] at hj'; omega
  have hgk : G i k = true := (List.mem_filter.mp hk).2
  simp only [Bool.or_eq_true, List.contains_iff_mem]
  by_cases hlt : j < k
  · by_cases hD : D j = D k
    · by_cases hs : same ((List.range i).map (up n G)) j k = true
      · exact Or.inr (List.mem_filter.mpr ⟨hj, H j k hsj.1 hlt hsk.2 hD
          ((prefix_same_iff n G i j k hsj.1 hsk.1 hsj.2 hsk.2).mp hs) hgk⟩)
      · cases hh : same ((List.range i).map (up n G)) j k <;> simp_all
    · simp [hlt,hD]
  · simp [hlt]

theorem tab_mem_dfs (n : Nat) (D : Nat → Nat) (G : Nat → Nat → Bool)
    (deg : ∀ i : Fin n, (up n G i).length + incoming ((tab n G).take i) i = D i)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true) :
    tab n G ∈ dfs n D n [] := by
  have hn : (tab n G).length = n := by simp [tab]
  have H := mem_dfs_of_options n D [] (tab n G)
  simp only [List.nil_append, hn] at H
  apply H
  intro t
  let u : Fin n := ⟨t.val,by simpa [hn] using t.isLt⟩
  have hs : (tab n G)[t] = up n G t := by
    change (tab n G)[t.val]'t.isLt = up n G t.val
    simp [tab]
  rw [hs]
  exact option_of_filter n t D _ (G t) (by have ht : t.val ≤ n := u.isLt.le; simp only [List.length_take, hn, min_eq_left ht]) 
    (deg u) (canonical_tab n D G u (canon u))


private theorem range_split (n : Nat) (i : Fin n) :
    List.range n = List.range i ++ (i.val :: span n i) := by
  have he : List.range n = List.range (i+1) ++ span n i := by
    simp only [List.range_eq_range', span]
    simpa only [Nat.zero_add, Nat.add_sub_of_le i.isLt] using
      (List.range'_append_1 (s := 0) (m := i.val+1) (n := n-(i.val+1))).symm
  rw [he, List.range_succ, List.append_assoc]
  rfl

theorem counts_match_degree (n : Nat) (G : Nat → Nat → Bool) (i : Fin n)
    (symm : ∀ a b : Nat, G a b = G b a) (diag : G i i = false) :
    (up n G i).length + incoming ((tab n G).take i) i = ((List.range n).filter (G i)).length := by
  have hleft : incoming ((tab n G).take i) i = ((List.range i).filter (G i)).length := by
    rw [prefix_rows, incoming, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro a ha
    have hsi : i.val ∈ span n a := by
      simp only [span,List.mem_range'_1]
      have hlt := List.mem_range.mp ha
      have hn := i.isLt
      omega
    simp [up,Function.comp_def,hsi,symm a i]
  rw [hleft,range_split n i]
  simp [up,diag,Nat.add_comm]


def restore (T : Table) (i j : Nat) : Bool :=
  if i < j then (T[i]?.getD []).contains j else
    if j < i then (T[j]?.getD []).contains i else false

private theorem get_row (n : Nat) (G : Nat → Nat → Bool) (i : Fin n) :
    (tab n G)[i.val]?.getD [] = up n G i := by
  have hh : i.val < (tab n G).length := by simpa [tab] using i.isLt
  rw [List.getElem?_eq_getElem hh]
  simp [tab]

theorem restore_tab (n : Nat) (G : Nat → Nat → Bool) (i j : Fin n)
    (symm : ∀ a b : Nat, G a b = G b a) (diag : ∀ a : Fin n, G a a = false) :
    restore (tab n G) i.val j.val = G i j := by
  unfold restore
  rcases lt_trichotomy i.val j.val with h|h|h
  · rw [if_pos h, get_row n G i]
    have hh : j.val ∈ span n i.val := by
      simp only [span,List.mem_range'_1]
      have hn := j.isLt
      omega
    simp [up,hh]
  · have h' : i=j := Fin.ext h
    subst j
    simp [diag]
  · rw [if_neg (not_lt_of_ge h.le), if_pos h, get_row n G j]
    have hh : i.val ∈ span n j.val := by
      simp only [span,List.mem_range'_1]
      have hn := i.isLt
      omega
    simp [up,hh,symm j i]

def d4433 (i : Nat) : Nat := [4,4,4,4,3,3][i]?.getD 0
example : (dfs 6 d4433 6 []).length = 6 := by decide +kernel

end ResistorRows





namespace ResistorShared
open ResistorRows

abbrev Triangle := List (List Int)

def init (n : Nat) (D : Nat → Nat) : Triangle :=
  (List.range' 1 (n-1)).map (fun i => Int.ofNat (D i) :: List.replicate (n-i-1) 0)

def updateRow (p c d : Int) : List Int → List Int → Option (List Int)
  | [],[] => some []
  | b::bs,v::vs =>
    let y := p*b-c*v
    let q := y/d
    if q*d = y then (updateRow p c d bs vs).map (q :: ·) else none
  | _,_ => none

def update (p d : Int) : List Int → Triangle → Option Triangle
  | [],[] => some []
  | u::us,r::rs => do
    let row ← updateRow p u d r (u::us)
    let rest ← update p d us rs
    return row :: rest
  | _,_ => none

def correct (i : Nat) (d : Int) (row : Row) (a : List Int) : List Int :=
  (a.zipIdx (i+1)).map fun (b,j) => if row.contains j then b-d else b

def verify (n : Nat) (D : Nat → Nat) (bound : Int) :
    Nat → Table → Triangle → Int → Bool
  | 0,_,_,prev => decide (prev ≤ bound)
  | fuel+1,left,A,prev =>
    (choices n D left).all fun e =>
      let next := left ++ [e]
      if left.isEmpty then verify n D bound fuel next A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p = 0 then (col.all (· == 0)) && decide (0 ≤ bound)
          else if prev = 0 then false else
            match update p prev col B with
            | none => false
            | some C => verify n D bound fuel next C p
        | _ => false

def certify (n : Nat) (D : Nat → Nat) (bound : Int) : Bool :=
  verify n D bound n [] (init n D) 1

def d3333 (i : Nat) : Nat := [4,3,3,3,3,3,3][i]?.getD 0
example : certify 6 d4433 225 = true := by decide +kernel
example : certify 6 d4433 224 = false := by decide +kernel
example : certify 7 d3333 231 = true := by decide +kernel

def hard (i : Nat) : Nat := [4,4,4,4,4,3,3,3,3,3,3][i]?.getD 0


theorem updateRow_sound (p c d : Int) (a b out : List Int)
    (h : updateRow p c d a b = some out) :
    List.Forall₂ (fun q (xy : Int × Int) => q*d = p*xy.1-c*xy.2) out (a.zip b) := by
  induction a generalizing b out with
  | nil =>
    cases b <;> simp [updateRow] at h
    subst out
    exact List.Forall₂.nil
  | cons x xs ih =>
    cases b with
    | nil => simp [updateRow] at h
    | cons y ys =>
      simp only [updateRow] at h
      split at h
      · rename_i hq
        cases ht : updateRow p c d xs ys with
        | none => simp [ht] at h
        | some tail =>
          simp [ht] at h
          subst out
          exact List.Forall₂.cons hq (ih ys tail ht)
      · simp at h

end ResistorShared


namespace ResistorShared

theorem correct_length (i : Nat) (d : Int) (row : ResistorRows.Row) (a : List Int) :
    (correct i d row a).length = a.length := by simp [correct]

theorem correct_entry (i : Nat) (d : Int) (row : ResistorRows.Row) (a : List Int)
    (j : Nat) (hj : j < a.length) :
    (correct i d row a)[j]'(by simpa [correct_length] using hj) =
      if row.contains (i+1+j) then a[j]-d else a[j] := by
  simp [correct, List.getElem_zipIdx, Nat.add_comm j]

theorem updateRow_lengths (p c d : Int) (a b out : List Int)
    (h : updateRow p c d a b = some out) :
    a.length = b.length ∧ out.length = a.length := by
  induction a generalizing b out with
  | nil =>
    cases b <;> simp [updateRow] at h
    subst out
    simp
  | cons x xs ih =>
    cases b with
    | nil => simp [updateRow] at h
    | cons y ys =>
      simp only [updateRow] at h
      split at h
      · cases ht : updateRow p c d xs ys with
        | none => simp [ht] at h
        | some t =>
          simp [ht] at h
          subst out
          simp [ih ys t ht]
      · simp at h

theorem update_lengths (p d : Int) (col : List Int) (A C : Triangle)
    (h : update p d col A = some C) :
    col.length = A.length ∧ C.length = A.length := by
  induction col generalizing A C with
  | nil =>
    cases A <;> simp [update] at h
    subst C
    simp
  | cons c col ih =>
    cases A with
    | nil => simp [update] at h
    | cons a A =>
      cases hr : updateRow p c d a (c::col) with
      | none => simp [update, hr] at h
      | some r =>
        cases ht : update p d col A with
        | none => simp [update, hr, ht] at h
        | some t =>
          simp [update, hr, ht] at h
          subst C
          simp [ih A t ht]

theorem update_get (p d : Int) (col : List Int) (A C : Triangle)
    (h : update p d col A = some C) (i : Nat) (hi : i < A.length) :
    updateRow p (col[i]'(by rw [(update_lengths p d col A C h).1]; exact hi)) d
      A[i] (col.drop i) =
      some (C[i]'(by rw [(update_lengths p d col A C h).2]; exact hi)) := by
  induction col generalizing A C i with
  | nil => cases A <;> simp [update] at h hi
  | cons c col ih =>
    cases A with
    | nil => simp at hi
    | cons a A =>
      cases hr : updateRow p c d a (c::col) with
      | none => simp [update, hr] at h
      | some r =>
        cases ht : update p d col A with
        | none => simp [update, hr, ht] at h
        | some t =>
          simp [update, hr, ht] at h
          subst C
          cases i with
          | zero => simpa using hr
          | succ i => simpa using ih A t ht i (by simpa using hi)

end ResistorShared

namespace ResistorRows

def viable (n : Nat) (D : Nat → Nat) (left : Table) : Bool :=
  (List.range' left.length (n-left.length)).all fun j =>
    let c := incoming left j
    decide (c ≤ D j ∧ D j < c + (n-left.length))

theorem viable_tab (n m : Nat) (D : Nat → Nat) (G : Nat → Nat → Bool)
    (hm : m ≤ n) (symm : ∀ a b : Nat, G a b = G b a)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (diag : ∀ j < n, G j j = false) :
    viable n D ((tab n G).take m) = true := by
  have hp : (tab n G).take m = (List.range m).map (up n G) := by
    rw [tab, ← List.map_take, List.take_range]
    simp [Nat.min_eq_left hm]
  rw [hp]
  simp only [viable, List.length_map, List.length_range, List.all_eq_true, decide_eq_true_eq]
  intro j hj
  have hj' : m ≤ j ∧ j < n := by
    simp only [List.mem_range'_1] at hj
    omega
  have hleft : incoming ((List.range m).map (up n G)) j =
      ((List.range m).filter (G j)).length := by
    rw [incoming, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro a ha
    have hsj : j ∈ span n a := by
      simp only [span, List.mem_range'_1]
      have ha' := List.mem_range.mp ha
      omega
    simp [up,hsj,symm a j]
  have hs : List.range n = List.range m ++ List.range' m (n-m) := by
    simp only [List.range_eq_range']
    simpa only [Nat.zero_add, Nat.add_sub_of_le hm] using
      (List.range'_append_1 (s := 0) (m := m) (n := n-m)).symm
  have hd := deg j hj'.2
  rw [hs,List.filter_append,List.length_append] at hd
  have hf : ((List.range' m (n-m)).filter (G j)).length < (List.range' m (n-m)).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨j, hj, by simp [diag j hj'.2]⟩
  rw [List.length_range'] at hf
  rw [hleft]
  omega

end ResistorRows




namespace ResistorShared
open ResistorRows

theorem updateRow_entry (p c d : Int) (a b out : List Int)
    (h : updateRow p c d a b = some out) (i : Nat) (hi : i < a.length) :
    (out[i]'(by rw [(updateRow_lengths p c d a b out h).2]; exact hi))*d =
      p*a[i]-c*(b[i]'(by rw [← (updateRow_lengths p c d a b out h).1]; exact hi)) := by
  have hl := updateRow_lengths p c d a b out h
  have ho : i < out.length := by omega
  have hz : i < (a.zip b).length := by simp [List.length_zip, ← hl.1, hi]
  simpa using (updateRow_sound p c d a b out h).get ho hz

def verifyPruned (n : Nat) (D : Nat → Nat) (bound : Int) :
    Nat → Table → Triangle → Int → Bool
  | 0,_,_,prev => decide (prev ≤ bound)
  | fuel+1,left,A,prev =>
    (choices n D left).all fun e =>
      let next := left ++ [e]
      if !viable n D next then true else
      if left.isEmpty then verifyPruned n D bound fuel next A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p = 0 then (col.all (· == 0)) && decide (0 ≤ bound)
          else if prev = 0 then false else
            match update p prev col B with
            | none => false
            | some C => verifyPruned n D bound fuel next C p
        | _ => false

def certifyPruned (n : Nat) (D : Nat → Nat) (bound : Int) : Bool :=
  verifyPruned n D bound n [] (init n D) 1

example : certifyPruned 6 d4433 225 = true := by decide +kernel
example : certifyPruned 6 d4433 224 = false := by decide +kernel
example : certifyPruned 7 d3333 231 = true := by decide +kernel

end ResistorShared


namespace ResistorShared

def Shaped (A : Triangle) : Prop :=
  ∀ i : Nat, ∀ hi : i < A.length, A[i].length = A.length-i

theorem update_shaped (p d : Int) (col : List Int) (A C : Triangle)
    (h : update p d col A = some C) : Shaped C := by
  intro i hi
  have hl := update_lengths p d col A C h
  have ha : i < A.length := by omega
  have he := update_get p d col A C h i ha
  have hr := updateRow_lengths p (col[i]'(by omega)) d A[i] (col.drop i) C[i] he
  rw [hr.2,hr.1,List.length_drop,hl.1,hl.2]

theorem head_shape (p : Int) (raw : List Int) (B : Triangle)
    (h : Shaped ((p::raw)::B)) : raw.length = B.length ∧ Shaped B := by
  constructor
  · have hh := h 0 (by simp)
    change raw.length+1 = B.length+1-0 at hh
    omega
  · intro i hi
    have hh := h (i+1) (by simpa using hi)
    change B[i].length = B.length+1-(i+1) at hh
    omega

theorem init_shaped (n : Nat) (D : Nat → Nat) : Shaped (init n D) := by
  intro i hi
  simp only [init, List.length_map, List.length_range'] at hi ⊢
  simp only [List.getElem_map, List.getElem_range', Nat.add_mul, Nat.mul_one,
    List.length_cons, List.length_replicate]
  omega

end ResistorShared



namespace ResistorOrdered
abbrev Key := Nat × List Bool

def gen (key : Nat → Key) : List Nat → List Key → Nat → List (List Nat)
  | [],_,k => if k=0 then [[]] else []
  | x::xs,banned,k =>
    if k=0 then [[]] else if xs.length+1<k then [] else
    gen key xs (key x::banned) k ++
      (if banned.contains (key x) then [] else
        (gen key xs banned (k-1)).map (x::·))

theorem mem_gen (key : Nat → Key) (keep : Nat → Bool) (xs : List Nat) (banned : List Key)
    (hb : ∀ x ∈ xs, keep x = true → key x ∉ banned)
    (hc : xs.Pairwise (fun x y => key x = key y → keep y = true → keep x = true)) :
    xs.filter keep ∈ gen key xs banned (xs.filter keep).length := by
  induction xs generalizing banned with
  | nil => simp [gen]
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp hc
    have hb' : ∀ y ∈ xs, keep y = true → key y ∉ banned :=
      fun y hy hk => hb y (List.mem_cons_of_mem x hy) hk
    cases hx : keep x with
    | true =>
      simp only [List.filter_cons, hx, Bool.true_eq, if_true, List.length_cons, gen, Nat.add_one_ne_zero, if_false]
      have hn := List.length_filter_le keep xs
      rw [if_neg (by omega)]
      apply List.mem_append.mpr
      right
      rw [if_neg (by simpa using hb x (by simp) hx)]
      exact List.mem_map.mpr ⟨xs.filter keep, by simpa using ih banned hb' hh.2, rfl⟩
    | false =>
      simp only [List.filter_cons, hx, Bool.false_eq_true, if_false, gen]
      split
      · rename_i hzero
        simp [List.length_eq_zero_iff.mp hzero]
      · have hn := List.length_filter_le keep xs
        rw [if_neg (by omega)]
        apply List.mem_append.mpr
        left
        apply ih _ _ hh.2
        intro y hy hyk hmem
        rcases List.mem_cons.mp hmem with heq|hin
        · simp [hx] at hh
          exact Bool.noConfusion (hyk.symm.trans (hh.1 y hy heq.symm))
        · exact hb' y hy hyk hin

end ResistorOrdered


namespace ResistorRows

def key (D : Nat → Nat) (left : Table) (j : Nat) : ResistorOrdered.Key :=
  (D j,left.map fun r => r.contains j)

def choicesFast (n : Nat) (D : Nat → Nat) (left : Table) : List Row :=
  if incoming left left.length ≤ D left.length then
    ResistorOrdered.gen (key D left) (span n left.length) []
      (D left.length - incoming left left.length)
  else []

theorem up_mem_fast_of_canonical (n : Nat) (D : Nat → Nat) (G : Nat → Nat → Bool) (i : Fin n)
    (deg : (up n G i).length + incoming ((tab n G).take i) i = D i)
    (hc : canonical n D ((tab n G).take i) (up n G i) = true) :
    up n G i ∈ choicesFast n D ((tab n G).take i) := by
  let left := (tab n G).take i
  have hl : left.length = i.val := by simp [left, tab, Nat.min_eq_left i.isLt.le]
  change (up n G i).length + incoming left i.val = D i.val at deg
  unfold choicesFast
  change _ ∈ (if incoming left left.length ≤ D left.length then _ else [])
  rw [hl,if_pos (by omega)]
  have hs : D i.val - incoming left i.val = (up n G i).length := by omega
  rw [hs]
  apply ResistorOrdered.mem_gen
  · simp
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab he hk
    have H : (span n i.val)[a] < (span n i.val)[b] := by simp [span]; omega
    have he₁ : D (span n i.val)[a] = D (span n i.val)[b] := congrArg Prod.fst he
    have he₂ : same left (span n i.val)[a] (span n i.val)[b] = true := by
      have he' := congrArg Prod.snd he
      have h : left.map (fun r => r.contains (span n i.val)[a]) =
          left.map (fun r => r.contains (span n i.val)[b]) := he'
      simp only [same, List.all_eq_true, beq_iff_eq]
      exact List.map_inj_left.mp h
    have hiA : (span n i.val)[a] ∈ span n i.val := List.getElem_mem _
    have hiB : (span n i.val)[b] ∈ span n i.val := List.getElem_mem _
    change canonical n D left (up n G i) = true at hc
    simp only [canonical, hl, List.all_eq_true] at hc
    have hit : (span n i.val)[b] ∈ up n G i := List.mem_filter.mpr ⟨hiB,hk⟩
    have H' := hc _ hit _ hiA
    simp [H,he₁,he₂] at H'
    exact (List.mem_filter.mp H').2

end ResistorRows


namespace ResistorShared

def lookup (l : List Int) (i : Nat) : Int := l[i]?.getD 0
def arow (A : Triangle) (i : Nat) : List Int := A[i]?.getD []
def entry (A : Triangle) (i j : Nat) : Int :=
  lookup (arow A (min i j)) (max i j - min i j)

theorem entry_symm (A : Triangle) (i j : Nat) : entry A i j = entry A j i := by
  simp [entry,min_comm,max_comm]

theorem update_entry (p d : Int) (col : List Int) (A C : Triangle)
    (h : update p d col A = some C) (shape : Shaped A)
    (i j : Nat) (hi : i < A.length) (hj : j < A.length) :
    d*entry C i j = p*entry A i j-lookup col i*lookup col j := by
  have hdir : ∀ a b : Nat, a < A.length → b < A.length → a ≤ b →
      d*entry C a b = p*entry A a b-lookup col a*lookup col b := by
    intro a b ha hb hab
    have hl := update_lengths p d col A C h
    have hci : a < C.length := by omega
    have hca : a < col.length := by omega
    have hcb : b < col.length := by omega
    have hA : b-a < A[a].length := by
      rw [shape a ha]
      omega
    have hC : b-a < C[a].length := by
      rw [update_shaped p d col A C h a hci]
      omega
    have hup := update_get p d col A C h a ha
    have hh := updateRow_entry p col[a] d A[a] (col.drop a) C[a] hup (b-a) hA
    have he : a+(b-a)=b := by omega
    simp only [List.getElem_drop,he] at hh
    simp only [entry, min_eq_left hab, max_eq_right hab, lookup, arow,
      List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hci,
      List.getElem?_eq_getElem hca, List.getElem?_eq_getElem hcb,
      List.getElem?_eq_getElem hA, List.getElem?_eq_getElem hC, Option.getD_some]
    rw [Int.mul_comm d]
    exact hh
  rcases le_total i j with hle | hle
  · exact hdir i j hi hj hle
  · simpa only [entry_symm C j i, entry_symm A j i, Int.mul_comm (lookup col j)] using hdir j i hj hi hle

end ResistorShared


namespace ResistorShared
open ResistorRows

def realized (G : Nat → Nat → Bool) (s : Nat) (d : Int) (A : Triangle)
    (i j : Nat) : Int := entry A i j - if G (s+i) (s+j) then d else 0

theorem correct_lookup (s : Nat) (d : Int) (e : Row) (raw : List Int)
    (j : Nat) (hj : j < raw.length) :
    lookup (correct s d e raw) j = lookup raw j -
      (if e.contains (s+1+j) then d else 0) := by
  have hc : j < (correct s d e raw).length := by simpa [correct_length]
  simp only [lookup, List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [correct_entry s d e raw j hj]
  cases e.contains (s+1+j) <;> simp

theorem entry_tail (head : List Int) (A : Triangle) (i j : Nat) :
    entry (head::A) (i+1) (j+1) = entry A i j := by
  have hm : min (i+1) (j+1) = min i j+1 := by omega
  have hx : max (i+1) (j+1) = max i j+1 := by omega
  simp [entry,hm,hx,arow]

theorem entry_zero_zero (p : Int) (raw : List Int) (B : Triangle) :
    entry ((p::raw)::B) 0 0 = p := by simp [entry,lookup,arow]

theorem entry_zero_tail (p : Int) (raw : List Int) (B : Triangle) (j : Nat) :
    entry ((p::raw)::B) 0 (j+1) = lookup raw j := by simp [entry,lookup,arow]

theorem realized_zero_tail (G : Nat → Nat → Bool) (s : Nat) (p d : Int)
    (e : Row) (raw : List Int) (B : Triangle) (j : Nat) (hj : j < raw.length)
    (hr : e.contains (s+1+j) = G s (s+1+j)) :
    realized G s d ((p::raw)::B) 0 (j+1) = lookup (correct s d e raw) j := by
  simp only [realized, entry_zero_tail,Nat.add_zero]
  rw [correct_lookup s d e raw j hj,hr]
  rw [show s+(j+1)=s+1+j by omega]

theorem realized_update (G : Nat → Nat → Bool) (s : Nat) (p d : Int) (col : List Int)
    (B C : Triangle) (h : update p d col B = some C) (shape : Shaped B)
    (i j : Nat) (hi : i < B.length) (hj : j < B.length) :
    d*realized G (s+1) p C i j =
      p*realized G (s+1) d B i j-lookup col i*lookup col j := by
  have H := update_entry p d col B C h shape i j hi hj
  unfold realized
  split <;> simp only [Int.mul_sub, Int.sub_zero, Int.mul_comm d p] <;> omega

end ResistorShared



open Matrix
namespace ResistorCertificate

variable {J : Type*} [Fintype J] [DecidableEq J]

def pivotBlock (p : ℤ) : Matrix Unit Unit ℤ := of fun _ _ => p
def column (c : J → ℤ) : Matrix J Unit ℤ := of fun i _ => c i
def row (r : J → ℤ) : Matrix Unit J ℤ := of fun _ j => r j

def pivoted (p : ℤ) (r c : J → ℤ) (A : Matrix J J ℤ) : Matrix (Unit ⊕ J) (Unit ⊕ J) ℤ :=
  fromBlocks (pivotBlock p) (row r) (column c) A

/-- A simultaneous fraction-free elimination step, without division in the proof. -/
theorem schur_scaled (p d : ℤ) (r c : J → ℤ) (A B : Matrix J J ℤ)
    (valid : ∀ i j, d * B i j = p * A i j - c i * r j) :
    p * d^(Fintype.card J) * B.det = p^(Fintype.card J) * (pivoted p r c A).det := by
  let T : Matrix (Unit ⊕ J) (Unit ⊕ J) ℤ :=
    fromBlocks (1 : Matrix Unit Unit ℤ) 0 (-column c) (p • (1 : Matrix J J ℤ))
  have hT : T.det = p^(Fintype.card J) := by
    dsimp only [T]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_smul,
      Matrix.det_one, mul_one]
  have hz : (-column c) * pivotBlock p + (p • (1 : Matrix J J ℤ)) * column c = 0 := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext i j
    cases j
    simp [column,pivotBlock, Matrix.mul_apply, mul_comm]
  have he : (-column c) * row r + (p • (1 : Matrix J J ℤ)) * A = d • B := by
    ext i j
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    have h₁ : (column c * row r) i j = c i * r j := by
      simp [column,row,Matrix.mul_apply]
    rw [h₁,valid]
    ring
  have hprod : T * pivoted p r c A =
      fromBlocks (pivotBlock p) (row r) 0 (d • B) := by
    simp only [T,pivoted,Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.zero_mul,add_zero,hz,he]
  have H := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hT, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul] at H
  have pp : (pivotBlock p).det = p := by simp [pivotBlock, Matrix.det_unique]
  rw [pp, ← mul_assoc] at H
  exact H.symm

/-- Once the scale invariant holds, successful elimination preserves it. -/
theorem schur_scale_invariant [Nonempty J] (p d original : ℤ) (hp : p ≠ 0) (hd : d ≠ 0)
    (r c : J → ℤ) (A B : Matrix J J ℤ)
    (valid : ∀ i j, d * B i j = p * A i j - c i * r j)
    (prev : (pivoted p r c A).det = d^(Fintype.card J) * original) :
    B.det = p^(Fintype.card J - 1)*original := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero : Fintype.card J ≠ 0)
  have H := schur_scaled p d r c A B valid
  rw [prev,hk] at H
  have H' : (p*d^(k+1))*B.det = (p*d^(k+1))*(p^k*original) := calc
    _ = p^(k+1)*(d^(k+1)*original) := H
    _ = _ := by rw [pow_succ p k]; ring
  have he := mul_left_cancel₀ (mul_ne_zero hp (pow_ne_zero _ hd)) H'
  simpa [hk] using he


theorem zero_column_scale (d original : ℤ) (hd : d ≠ 0)
    (r : J → ℤ) (A : Matrix J J ℤ)
    (inv : (pivoted 0 r (fun _ => 0) A).det = d^(Fintype.card J) * original) :
    original = 0 := by
  have hc : column (J := J) (fun _ => 0) = 0 := rfl
  rw [pivoted,hc,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique] at inv
  change 0 * A.det = _ at inv
  rw [zero_mul] at inv
  exact (mul_eq_zero.mp inv.symm).resolve_left (pow_ne_zero _ hd)

end ResistorCertificate




namespace ResistorShared
open ResistorRows Matrix ResistorCertificate

def pivotEquiv (m : Nat) : (Unit ⊕ Fin m) ≃ Fin (m+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) (.inr)
  left_inv := by
    intro x; rcases x with ⟨⟨⟩⟩ | j <;> simp
  right_inv := by
    intro x; refine Fin.cases ?_ (fun j => ?_) x <;> simp

def mat (G : Nat → Nat → Bool) (s : Nat) (d : Int) (A : Triangle) (m : Nat) :
    Matrix (Fin m) (Fin m) Int := Matrix.of fun i j => realized G s d A i j

theorem realized_symm (G : Nat → Nat → Bool) (sg : ∀ a b, G a b = G b a)
    (s : Nat) (d : Int) (A : Triangle) (i j : Nat) :
    realized G s d A i j = realized G s d A j i := by
  rw [realized,realized,entry_symm A i j,sg (s+i) (s+j)]

theorem det_pivot (G : Nat → Nat → Bool) (sg : ∀ a b, G a b = G b a)
    (s m : Nat) (p d : Int) (e : Row) (raw : List Int) (B : Triangle)
    (hm : B.length=m) (hr : raw.length=m) (diag : G s s = false)
    (matchRow : ∀ j < m, e.contains (s+1+j)=G s (s+1+j)) :
    (mat G s d ((p::raw)::B) (m+1)).det =
      (pivoted p (fun j : Fin m => lookup (correct s d e raw) j)
        (fun j : Fin m => lookup (correct s d e raw) j) (mat G (s+1) d B m)).det := by
  rw [← Matrix.det_submatrix_equiv_self (pivotEquiv m) (mat G s d ((p::raw)::B) (m+1))]
  congr 1
  ext i j
  rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j
  · change realized G s d ((p::raw)::B) 0 0 = p
    simp [realized,entry_zero_zero,diag]
  · change realized G s d ((p::raw)::B) 0 (j.val+1) = lookup (correct s d e raw) j
    exact realized_zero_tail G s p d e raw B j (by simpa [hr] using j.isLt) (matchRow j j.isLt)
  · change realized G s d ((p::raw)::B) (i.val+1) 0 = lookup (correct s d e raw) i
    rw [realized_symm G sg]
    exact realized_zero_tail G s p d e raw B i (by simpa [hr] using i.isLt) (matchRow i i.isLt)
  · change realized G s d ((p::raw)::B) (i.val+1) (j.val+1) = realized G (s+1) d B i j
    simp [realized,entry_tail,Nat.add_assoc,Nat.add_comm 1]

theorem step_invariant (G : Nat → Nat → Bool) (sg : ∀ a b, G a b = G b a)
    (s m : Nat) (p d orig : Int) (e : Row) (raw : List Int) (B C : Triangle)
    (hm : B.length=m) (shape : Shaped ((p::raw)::B)) (pos : 0 < m)
    (diag : G s s = false) (matchRow : ∀ j < m, e.contains (s+1+j) = G s (s+1+j))
    (hp : p ≠ 0) (hd : d ≠ 0)
    (h : update p d (correct s d e raw) B = some C)
    (inv : (mat G s d ((p::raw)::B) (m+1)).det = d^m*orig) :
    (mat G (s+1) p C m).det = p^(m-1)*orig := by
  have hshape := head_shape p raw B shape
  letI : Nonempty (Fin m) := ⟨⟨0,pos⟩⟩
  let c : Fin m → Int := fun j => lookup (correct s d e raw) j
  have hprev : (pivoted p c c (mat G (s+1) d B m)).det = d^(Fintype.card (Fin m))*orig := by
    rw [← det_pivot G sg s m p d e raw B hm (hshape.1.trans hm) diag matchRow]
    simpa using inv
  have hh := schur_scale_invariant p d orig hp hd c c (mat G (s+1) d B m)
      (mat G (s+1) p C m) (fun i j =>
        realized_update G s p d (correct s d e raw) B C h hshape.2 i j
          (by simpa [hm] using i.isLt) (by simpa [hm] using j.isLt)) hprev
  simpa using hh

end ResistorShared


namespace ResistorShared
open ResistorRows Matrix ResistorCertificate

theorem stop_zero (G : Nat → Nat → Bool) (sg : ∀ a b, G a b = G b a)
    (s m : Nat) (d orig : Int) (e : Row) (raw : List Int) (B : Triangle)
    (hm : B.length=m) (hr : raw.length=m) (diag : G s s = false)
    (matchRow : ∀ j < m, e.contains (s+1+j)=G s (s+1+j)) (hd : d ≠ 0)
    (hcol : (correct s d e raw).all (· == 0) = true)
    (inv : (mat G s d ((0::raw)::B) (m+1)).det = d^m*orig) :
    orig = 0 := by
  let c : Fin m → Int := fun j => lookup (correct s d e raw) j
  have hc : c = fun _ => 0 := by
    funext j
    have hJ : j.val < (correct s d e raw).length := by simpa [correct_length, hr] using j.isLt
    have hz := List.all_eq_true.mp hcol _ (List.getElem_mem hJ)
    simpa [c,lookup,List.getElem?_eq_getElem hJ] using hz
  have he := det_pivot G sg s m 0 d e raw B hm hr diag matchRow
  change (mat G s d ((0::raw)::B) (m+1)).det = (pivoted 0 c c (mat G (s+1) d B m)).det at he
  rw [he,hc] at inv
  apply zero_column_scale d orig hd (fun _ : Fin m => 0) (mat G (s+1) d B m)
  simpa using inv

theorem stop_last (G : Nat → Nat → Bool) (s : Nat) (p d orig : Int)
    (diag : G s s = false) (inv : (mat G s d [[p]] 1).det = orig) :
    p=orig := by
  rw [Matrix.det_unique] at inv
  change realized G s d [[p]] 0 0 = orig at inv
  simpa [realized,diag,entry_zero_zero] using inv

end ResistorShared



namespace ResistorShared
open ResistorRows Matrix
def verifyFast (n : Nat) (D : Nat → Nat) (bound : Int) :
    Nat → Table → Triangle → Int → Bool
  | 0,_,_,prev => decide (prev ≤ bound)
  | fuel+1,left,A,prev =>
    (choicesFast n D left).all fun e =>
      let next := left ++ [e]
      if !viable n D next then true else
      if left.isEmpty then verifyFast n D bound fuel next A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p = 0 then (col.all (· == 0)) && decide (0 ≤ bound)
          else if prev = 0 then false else
            match update p prev col B with
            | none => false
            | some C => verifyFast n D bound fuel next C p
        | _ => false


theorem verify_sound (n : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (orig : Int) (m s : Nat) (A : Triangle) (d : Int)
    (hs : 0<s) (hn : s+(m+1)=n) (hA : A.length=m+1)
    (shape : Shaped A) (hd : d ≠ 0)
    (inv : (mat G s d A (m+1)).det = d^m*orig)
    (good : verifyFast n D bound (m+1) ((tab n G).take s) A d = true) :
    orig ≤ bound := by
  induction m generalizing s A d with
  | zero | succ m ih =>
    all_goals
      let left := (tab n G).take s
      have hleft : left.length=s := by simp [left,tab,Nat.min_eq_left (by omega : s≤n)]
      have hsN : s<n := by omega
      let i : Fin n := ⟨s,hsN⟩
      let e := up n G s
      have drow : (up n G i).length + incoming ((tab n G).take i) i = D i :=
        (counts_match_degree n G i sg (diag s hsN)).trans (deg s hsN)
      have high : e ∈ choicesFast n D left :=
        up_mem_fast_of_canonical n D G i drow (canonical_tab n D G i (canon i))
      have hnext : left++[e]=(tab n G).take (s+1) := by
        rw [List.take_succ_eq_append_getElem (l := tab n G) (by simpa [tab] using hsN)]
        simp [left,e,tab]
      have hv : viable n D (left++[e]) = true :=
        hnext ▸ viable_tab n (s+1) D G (by omega) sg deg diag
      have hne : left.isEmpty = false := by
        cases hh : left <;> simp_all [hs.ne']
      simp only [verifyFast,List.all_eq_true] at good
      have hh := good e high
      simp only [left] at hv hne hleft
      simp only [hv, Bool.not_true, Bool.false_eq_true, if_false, hne, hleft] at hh
      clear good
      cases A with
      | nil => simp at hA
      | cons r B =>
        cases r with
        | nil => simp at hh
        | cons p raw =>
          simp only [List.length_cons,Nat.add_right_cancel_iff] at hA
          have hshape := head_shape p raw B shape
          have hr := hshape.1.trans hA
          let col := correct s d e raw
          have hmatch : ∀ j<B.length, e.contains (s+1+j)=G s (s+1+j) := by
            intro j hj
            have hspan : s+1+j ∈ span n s := by
              simp only [span,List.mem_range'_1]
              omega
            simp [e,up,hspan]
          change (if p = 0 then col.all (· == 0) && decide (0 ≤ bound)
            else if d = 0 then false else
              match update p d col B with
              | none => false
              | some C => verifyFast n D bound (by first | exact m+1 | exact 0) (left++[e]) C p) = true at hh
          by_cases hp : p=0
          · subst p
            simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
            rw [stop_zero G sg s _ d orig e raw B hA hr (diag s hsN)
              (fun j hj => hmatch j (by omega)) hd hh.1 inv]
            exact hh.2
          · rw [if_neg hp,if_neg hd] at hh
            cases hu : update p d col B with
            | none => simp [hu] at hh
            | some C =>
              simp only [hu] at hh
              have hc := update_lengths p d col B C hu
              first
              | have hB : B=[] := List.length_eq_zero_iff.mp hA
                have hraw : raw=[] := List.length_eq_zero_iff.mp hr
                subst raw
                subst B
                simp only [verifyFast,decide_eq_true_eq] at hh
                have hpOrig := stop_last G s p d orig (diag s hsN) (by simpa using inv)
                simpa [hpOrig] using hh
              | rw [hnext] at hh
                apply ih (s+1) C p (by omega) (by omega) (by omega)
                  (update_shaped p d col B C hu) hp _ hh
                have H := step_invariant G sg s _ p d orig e raw B C hA shape (by omega)
                  (diag s hsN) (fun j hj => hmatch j (by omega)) hp hd hu inv
                simpa using H

end ResistorShared


namespace ResistorShared
open ResistorRows Matrix

theorem init_length (n : Nat) (D : Nat → Nat) : (init n D).length=n-1 := by simp [init]

theorem entry_init (n : Nat) (D : Nat → Nat) (i j : Nat)
    (hi : i<n-1) (hj : j < n-1) :
    entry (init n D) i j = if i=j then (D (i+1):Int) else 0 := by
  have hh : min i j < (init n D).length := by rw [init_length]; omega
  have he : arow (init n D) (min i j) =
      Int.ofNat (D (min i j+1)) :: List.replicate (n-(min i j+1)-1) 0 := by
    unfold arow
    rw [List.getElem?_eq_getElem hh]
    simp [init,Nat.add_comm 1]
  rw [entry,he]
  by_cases hij : i=j
  · subst j
    simp [lookup]
  · rw [if_neg hij]
    have ht : max i j-min i j > 0 := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [lookup,hk,List.getElem?_cons_succ,List.getElem?_replicate]
    split <;> rfl

theorem init_realized (n m : Nat) (D : Nat → Nat) (G : Nat → Nat → Bool)
    (hm : n=m+1) (diag : ∀ j < n, G j j=false) :
    mat G 1 1 (init n D) m =
      Matrix.of (fun i j : Fin m => if i=j then (D (i.val+1):Int) else
        if G (i.val+1) (j.val+1) then -1 else 0) := by
  ext a b
  change realized G 1 1 (init n D) a b = _
  rw [realized,entry_init n D a b (by omega) (by omega)]
  have h₁ : 1+a.val=a.val+1 := by omega
  have h₂ : 1+b.val=b.val+1 := by omega
  rw [h₁,h₂]
  by_cases he : a=b
  · subst b
    have ha : a.val+1 < n := by omega
    simp [diag _ ha]
  · have hne : a.val ≠ b.val := fun h => he (Fin.ext h)
    simp [hne,he]
    cases G (a.val+1) (b.val+1) <;> decide

def certifyFast (n : Nat) (D : Nat → Nat) (bound : Int) : Bool :=
  verifyFast n D bound n [] (init n D) 1

theorem certify_sound (n m : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (hn : n=m+2) (good : certifyFast n D bound = true) :
    (mat G 1 1 (init n D) (m+1)).det ≤ bound := by
  let i : Fin n := ⟨0,by omega⟩
  have drow := (counts_match_degree n G i sg (diag 0 (by omega))).trans (deg 0 (by omega))
  have he := up_mem_fast_of_canonical n D G i drow (canonical_tab n D G i (canon i))
  let e := up n G 0
  have he' : e ∈ choicesFast n D [] := he
  have hnxt : [e]=(tab n G).take 1 := by
    rw [show 1=0+1 by rfl, List.take_succ_eq_append_getElem (by simp [tab, hn])]
    simp [tab,e]
  have hv : viable n D [e] = true := hnxt ▸ viable_tab n 1 D G (by omega) sg deg diag
  unfold certifyFast at good
  rw [hn] at good
  rw [verifyFast,List.all_eq_true] at good
  have hh := good e (by simpa [hn] using he')
  simp only [List.nil_append,List.isEmpty_nil,hv, Bool.not_true, Bool.false_eq_true,
    if_false, if_true] at hh
  rw [← hn] at hh
  rw [hnxt] at hh
  have hv' := viable_tab n 1 D G (by omega) sg deg diag
  simp only [hv',Bool.not_true,Bool.false_eq_true,if_false] at hh
  exact verify_sound n D bound G sg diag deg canon _ m 1 (init n D) 1 (by omega) (by omega)
    (by rw [init_length]; omega) (init_shaped n D) (by decide) (by simp) hh

end ResistorShared



namespace ResistorCertificate

abbrev Grid (n : ℕ) := Fin n → Fin n → ℕ

def reorder {n : ℕ} (M : Grid n) (p : Equiv.Perm (Fin n)) : Grid n :=
  fun a b => M (p a) (p b)

def key {n : ℕ} (M : Grid n) : Lex (Fin n → Lex (Fin n → ℕ)) :=
  toLex (fun a => toLex (M a))

theorem swap_increases {n : ℕ} (M : Grid n) {i j k : Fin n}
    (hij : i < j) (hjk : j < k)
    (pre : ∀ a, a < i → M a j = M a k) (inc : M i j < M i k) :
    key M < key (reorder M (Equiv.swap j k)) := by
  change Pi.Lex (· < ·) (· < ·) (fun a => toLex (M a))
    (fun a => toLex (reorder M (Equiv.swap j k) a))
  refine ⟨i, ?_, ?_⟩
  · intro a ha
    congr 1
    funext c
    change M a c = M (Equiv.swap j k a) (Equiv.swap j k c)
    rw [Equiv.swap_apply_of_ne_of_ne (ha.trans hij).ne (ha.trans (hij.trans hjk)).ne]
    by_cases hc : c = j
    · subst c
      rw [Equiv.swap_apply_left]
      exact pre a ha
    · by_cases hc₂ : c = k
      · subst c
        rw [Equiv.swap_apply_right]
        exact (pre a ha).symm
      · rw [Equiv.swap_apply_of_ne_of_ne hc hc₂]
  · change Pi.Lex (· < ·) (· < ·) (M i) (reorder M (Equiv.swap j k) i)
    refine ⟨j, ?_, ?_⟩
    · intro c hc
      simp only [reorder, Equiv.swap_apply_of_ne_of_ne hij.ne (hij.trans hjk).ne,
        Equiv.swap_apply_of_ne_of_ne hc.ne (hc.trans hjk).ne]
    · simpa [reorder, Equiv.swap_apply_of_ne_of_ne hij.ne (hij.trans hjk).ne] using inc

/-- Within nodes of equal degree label and equal earlier incidences,
a lex-maximal relabeling puts neighbors first. -/
theorem choose_canonical {n : ℕ} (M : Grid n) (D : Fin n → ℕ) :
    ∃ p : Equiv.Perm (Fin n), (∀ a, D (p a) = D a) ∧
      ∀ i j k : Fin n, i < j → j < k → D j = D k →
        (∀ a, a < i → reorder M p a j = reorder M p a k) →
        reorder M p i k ≤ reorder M p i j := by
  classical
  let pool := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun q => ∀ a, D (q a) = D a)
  have Hpool : pool.Nonempty := ⟨Equiv.refl _, by simp [pool]⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image pool (fun q => key (reorder M q)) Hpool
  have hprop : ∀ a, D (p a) = D a := (Finset.mem_filter.mp hp).2
  refine ⟨p,hprop,?_⟩
  intro i j k hij hjk hd pre
  by_contra! inc
  have H := swap_increases (reorder M p) hij hjk pre inc
  have swapD (a : Fin n) : D (Equiv.swap j k a) = D a := by
    by_cases aj : a=j
    · subst a; simpa using hd.symm
    · by_cases ak : a=k
      · subst a; simpa using hd
      · rw [Equiv.swap_apply_of_ne_of_ne aj ak]
  have hmem : ((Equiv.swap j k).trans p) ∈ pool :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a => (hprop _).trans (swapD a)⟩
  exact (not_lt_of_ge (hmax _ hmem)) H


theorem choose_canonical_max {n : ℕ} (M : Grid n) (D : Fin n → ℕ) :
    ∃ p : Equiv.Perm (Fin n), (∀ a, D (p a) = D a) ∧
      (∀ q : Equiv.Perm (Fin n), (∀ a, D (q a) = D a) → key (reorder M q) ≤ key (reorder M p)) ∧
      ∀ i j k : Fin n, i < j → j < k → D j = D k →
        (∀ a, a < i → reorder M p a j = reorder M p a k) →
        reorder M p i k ≤ reorder M p i j := by
  classical
  let pool := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun q => ∀ a, D (q a) = D a)
  have Hpool : pool.Nonempty := ⟨Equiv.refl _, by simp [pool]⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image pool (fun q => key (reorder M q)) Hpool
  have hprop : ∀ a, D (p a) = D a := (Finset.mem_filter.mp hp).2
  refine ⟨p,hprop, ?_, ?_⟩
  · intro q hq
    exact hmax q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  intro i j k hij hjk hd pre
  by_contra! inc
  have H := swap_increases (reorder M p) hij hjk pre inc
  have swapD (a : Fin n) : D (Equiv.swap j k a) = D a := by
    by_cases aj : a=j
    · subst a; simpa using hd.symm
    · by_cases ak : a=k
      · subst a; simpa using hd
      · rw [Equiv.swap_apply_of_ne_of_ne aj ak]
  have hmem : ((Equiv.swap j k).trans p) ∈ pool :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a => (hprop _).trans (swapD a)⟩
  exact (not_lt_of_ge (hmax _ hmem)) H

end ResistorCertificate



namespace ResistorCertificate
open ResistorRows

def boolGrid {n : Nat} (M : Grid n) (a b : Nat) : Bool :=
  if ha : a < n then if hb : b < n then decide (M ⟨a,ha⟩ ⟨b,hb⟩ = 1) else false
  else false

theorem boolGrid_symm {n : Nat} (M : Grid n) (hs : ∀ a b, M a b = M b a) :
    ∀ a b, boolGrid M a b = boolGrid M b a := by
  intro a b
  by_cases ha : a<n <;> by_cases hb : b<n <;> simp [boolGrid,ha,hb,hs]

theorem boolGrid_diag {n : Nat} (M : Grid n) (hd : ∀ a, M a a=0) :
    ∀ j < n, boolGrid M j j=false := by
  intro j hj
  simp [boolGrid,hj,hd]

theorem boolGrid_cast {n : Nat} (M : Grid n) (hc : ∀ a b, M a b ≤ 1)
    (a b : Fin n) : (if boolGrid M a b then 1 else 0) = M a b := by
  have h := hc a b
  have h' : M a b=0 ∨ M a b=1 := by omega
  rcases h' with hh|hh <;> simp [boolGrid,a.isLt,b.isLt,hh]

theorem boolGrid_canon {n : Nat} (M : Grid n) (D : Nat → Nat)
    (hc : ∀ a b, M a b ≤ 1)
    (hlex : ∀ i j k : Fin n, i < j → j < k → D j=D k →
      (∀ a, a < i → M a j=M a k) → M i k ≤ M i j) :
    ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → boolGrid M a j=boolGrid M a k) →
      boolGrid M i k=true → boolGrid M i j=true := by
  intro i j k hij hjk hk hD hprev htrue
  let J : Fin n := ⟨j,by omega⟩
  let K : Fin n := ⟨k,hk⟩
  have hp : ∀ a : Fin n, a < i → M a J = M a K := by
    intro a ha
    rw [← boolGrid_cast M hc a J,← boolGrid_cast M hc a K,hprev a ha]
  have hh := hlex i J K hij hjk hD hp
  rw [← boolGrid_cast M hc i J,← boolGrid_cast M hc i K,htrue] at hh
  cases h : boolGrid M i j <;> simp_all [J,K]

end ResistorCertificate



open Matrix Finset
namespace ResistorCertificate

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem trim_padding (S : Finset V) (M : Matrix V V ℤ) :
    (Matrix.of (fun a b =>
      if a ∈ S ∧ b ∈ S then M a b else if a = b then 1 else 0)).det =
      (Matrix.of (fun a b : {v // v ∈ S} => M a b)).det := by
  let T : Matrix V V ℤ := Matrix.of (fun a b =>
    if a ∈ S ∧ b ∈ S then M a b else if a = b then 1 else 0)
  change T.det = _
  rw [Matrix.twoBlockTriangular_det T (fun v => v∈S)]
  · have ha : Matrix.toSquareBlockProp T (fun v => v ∈ S) =
        Matrix.of (fun a b : {v // v ∈ S} => M a b) := by
      ext i j
      simp [Matrix.toSquareBlockProp,Matrix.toBlock,T,i.prop,j.prop]
    have hb : Matrix.toSquareBlockProp T (fun v => v ∉ S) = 1 := by
      ext i j
      simp [Matrix.toSquareBlockProp,Matrix.toBlock,T,i.prop,j.prop,Matrix.one_apply,Subtype.ext_iff]
    rw [ha,hb,Matrix.det_one,mul_one]
    rw [Subsingleton.elim (Subtype.fintype (fun v : V => v ∈ S)) (Finset.Subtype.fintype S)]
  · intro i hi j hj
    simp [T,hi,hj,show i≠j from fun e => hi (e ▸ hj)]

private theorem count {T : Type*} [Fintype T] (u : T → ℕ) (k : ℕ) :
      (Finset.univ.val.map u).count k = Fintype.card {x // u x = k} := by
  classical
  simp only [Fintype.card_subtype, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
    Multiset.card_map, Function.comp_apply, eq_comm]
  rfl

theorem relabel_degree_fibers {α β : Type*} [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ)
    (h : (Finset.univ.val.map f) = (Finset.univ.val.map g)) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  have H (k : ℕ) : Fintype.card {x // f x = k} = Fintype.card {x // g x = k} := by
    rw [← count f k, ← count g k, h]
  let E (k : ℕ) := Fintype.equivOfCardEq (H k)
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

theorem relabel_on_finset {α : Type*} [Fintype α] (S : Finset V)
    (f : α → ℕ) (d : V → ℕ) (H : Finset.univ.val.map f = S.val.map d) :
    ∃ e : α ≃ {v // v ∈ S}, ∀ a, d (e a) = f a := by
  apply relabel_degree_fibers f (fun v : {v // v ∈ S} => d v)
  rw [Finset.univ_eq_attach S, Finset.attach_val]
  exact H.trans (Multiset.attach_map_val' S.val d).symm

end ResistorCertificate



namespace A340708F

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def deg (w : V → V → ℕ) (A : Finset V) (a : V) : ℕ := ∑ c ∈ A.erase a, w a c

def gmat (w : V → V → ℕ) (A S : Finset V) : Matrix V V ℤ :=
  fun a b => if a ∈ S ∧ b ∈ S then (if a = b then (deg w A a : ℤ) else -(w a b : ℤ))
    else if a = b then 1 else 0

def tau (w : V → V → ℕ) (A : Finset V) (g : V) : ℤ := (gmat w A (A.erase g)).det

def Symm (w : V → V → ℕ) : Prop := ∀ a b, w a b = w b a

theorem det_eq_of_unit_row {M M' : Matrix V V ℤ} (y : V)
    (hy : ∀ b, M y b = if b = y then 1 else 0) (hy' : ∀ b, M' y b = if b = y then 1 else 0)
    (h : ∀ a b, b ≠ y → M a b = M' a b) : M.det = M'.det := by
  have key : ∀ N : Matrix V V ℤ, (∀ b, N y b = if b = y then 1 else 0) →
      N.det = (Matrix.of fun a b => if b = y then (if a = y then (1 : ℤ) else 0) else N a b).det := by
    intro N hN
    refine det_eq_of_forall_row_eq_smul_add_const (fun a => if a = y then 0 else N a y) y
      (by simp) ?_
    intro a b
    by_cases hay : a = y
    · subst hay
      by_cases hb : b = a
      · subst hb; simp [hN]
      · simp [hN, hb]
    · by_cases hb : b = y
      · subst hb; simp [hay]
      · simp [hay, hb, hN]
  rw [key M hy, key M' hy']
  congr 1
  ext a b
  by_cases hb : b = y
  · simp [hb]
  · simp [hb, h a b hb]

theorem det_row_add_unit (M : Matrix V V ℤ) (y : V) :
    (M.updateRow y (M y + Pi.single y 1)).det = M.det + (M.updateRow y (Pi.single y 1)).det := by
  rw [det_updateRow_add, updateRow_eq_self]

theorem gmat_row_not_mem {w : V → V → ℕ} {A S : Finset V} {a : V} (ha : a ∉ S) (b : V) :
    gmat w A S a b = if b = a then 1 else 0 := by
  unfold gmat
  simp only [ha, false_and, if_false]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem gmat_full_symm {w : V → V → ℕ} (hw : Symm w) (A : Finset V) :
    (gmat w A A)ᵀ = gmat w A A := by
  ext a b
  simp only [transpose_apply]
  unfold gmat
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    by_cases h : a ∈ A ∧ b ∈ A
    · have h' : b ∈ A ∧ a ∈ A := ⟨h.2, h.1⟩
      simp [h, h', hab, hba, hw b a]
    · have h' : ¬(b ∈ A ∧ a ∈ A) := fun x => h ⟨x.2, x.1⟩
      simp [h, h', hab, hba]

theorem gmat_full_mulVec {w : V → V → ℕ} (A : Finset V) :
    (gmat w A A) *ᵥ (fun a => if a ∈ A then (1 : ℤ) else 0) = 0 := by
  ext a
  simp only [mulVec, dotProduct, Pi.zero_apply]
  by_cases ha : a ∈ A
  · have h1 : ∑ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) = ∑ b ∈ A, gmat w A A a b := by
      have e : ∀ b, gmat w A A a b * (if b ∈ A then (1 : ℤ) else 0) =
          if b ∈ A then gmat w A A a b else 0 := by
        intro b; split_ifs <;> simp
      simp_rw [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.add_sum_erase _ _ ha]
    have h2 : gmat w A A a a = (deg w A a : ℤ) := by simp [gmat, ha]
    have h3 : ∑ b ∈ A.erase a, gmat w A A a b = -(deg w A a : ℤ) := by
      unfold deg
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hb' : b ∈ A := Finset.mem_of_mem_erase hb
      have hne : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
      simp [gmat, ha, hb', hne]
    rw [h2, h3]; ring
  · refine Finset.sum_eq_zero ?_
    intro b _
    rw [gmat_row_not_mem ha]
    by_cases hb : b = a
    · subst hb; simp [ha]
    · simp [hb]

theorem tau_eq_adjugate {w : V → V → ℕ} {A : Finset V} {g : V} :
    tau w A g = adjugate (gmat w A A) g g := by
  rw [adjugate_apply]
  unfold tau
  refine det_eq_of_unit_row g ?_ ?_ ?_
  · intro b
    exact gmat_row_not_mem (by simp) b
  · intro b
    rw [updateRow_self]
    by_cases hb : b = g
    · subst hb; simp
    · simp [hb, Pi.single_apply]
  · intro a b hb
    by_cases ha : a = g
    · subst ha
      rw [updateRow_self, gmat_row_not_mem (by simp)]
      simp [hb, Pi.single_apply]
    · rw [updateRow_ne ha]
      unfold gmat
      simp [Finset.mem_erase, ha, hb]

theorem adjugate_col_const {w : V → V → ℕ} {A : Finset V} {g a : V} (hg : g ∈ A) (ha : a ∈ A) :
    adjugate (gmat w A A) a g = adjugate (gmat w A A) g g := by
  set K := gmat w A A with hK
  set one : V → ℤ := fun a => if a ∈ A then (1 : ℤ) else 0 with hone
  set K' := K.updateRow g (K g + Pi.single g 1) with hK'
  have hmul : K' *ᵥ one = Pi.single g 1 := by
    ext c
    by_cases hc : c = g
    · subst hc
      have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_self, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Pi.single_eq_same]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hone, hg]
    · have h0 := congrFun (gmat_full_mulVec (w := w) A) c
      simp only [mulVec, dotProduct, Pi.zero_apply] at h0
      simp only [mulVec, dotProduct, hK', updateRow_ne hc]
      have h0' : ∑ x, K c x * one x = 0 := h0
      rw [h0']
      simp [Pi.single_apply, hc]
  have hadj : ∀ c, adjugate K' c g = adjugate K c g := by
    intro c
    rw [adjugate_apply, adjugate_apply, hK', updateRow_idem]
  have hcol : ∀ c, c ∈ A → adjugate K' c g = K'.det := by
    intro c hc
    have h1 : (adjugate K' * K') *ᵥ one = K'.det • one := by
      rw [adjugate_mul, smul_mulVec, one_mulVec]
    rw [← mulVec_mulVec, hmul] at h1
    have h2 := congrFun h1 c
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [Finset.sum_eq_single g] at h2
    · simpa [hone, hc] using h2
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ g) h
  rw [← hadj a, ← hadj g, hcol a ha, hcol g hg]

theorem tau_ground {w : V → V → ℕ} (hw : Symm w) {A : Finset V} {g g' : V} (hg : g ∈ A)
    (hg' : g' ∈ A) : tau w A g = tau w A g' := by
  rw [tau_eq_adjugate, tau_eq_adjugate]
  have hsymm : ∀ a b, adjugate (gmat w A A) a b = adjugate (gmat w A A) b a := by
    intro a b
    have := adjugate_transpose (gmat w A A)
    rw [gmat_full_symm hw] at this
    have h2 := congrFun (congrFun this a) b
    simpa [transpose_apply] using h2.symm
  rw [← adjugate_col_const (w := w) hg hg', hsymm g' g, adjugate_col_const (w := w) hg' hg]

end A340708F


namespace ResistorCertificate
open Finset Matrix ResistorShared

private theorem filter_range_count (n : Nat) (f : Nat → Bool) :
    ((List.range n).filter f).length = ∑ i ∈ Finset.range n, if f i then (1:Nat) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,Finset.sum_range_succ]
    cases h : f n <;> simp [h]

theorem boolGrid_degree {n : Nat} (M : Grid n) (D : Nat → Nat)
    (hc : ∀ a b, M a b ≤ 1) (hd : ∀ a, ∑ b : Fin n, M a b = D a) :
    ∀ j < n, ((List.range n).filter (boolGrid M j)).length = D j := by
  intro j hj
  let a : Fin n := ⟨j,hj⟩
  rw [filter_range_count, ← Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_congr rfl (fun b _ => boolGrid_cast M hc a b)).trans (hd a)

variable {V : Type*} [Fintype V] [DecidableEq V]

def gridOf {n : Nat} {A : Finset V} (w : V → V → Nat) (e : Fin n ≃ {v // v ∈ A}) : Grid n :=
  fun a b => if a=b then 0 else w (e a) (e b)

theorem gridOf_degree {n : Nat} {A : Finset V} (w : V → V → Nat)
    (e : Fin n ≃ {v // v ∈ A}) (a : Fin n) :
    ∑ b, gridOf w e a b = A340708F.deg w A (e a) := by
  classical
  unfold gridOf A340708F.deg
  calc
    (∑ b : Fin n, if a=b then 0 else w (e a) (e b)) =
      ∑ v : {v // v ∈ A}, if (e a).val=v.val then 0 else w (e a) v := by
        rw [← Equiv.sum_comp e (fun v : {v // v ∈ A} => if (e a).val=v.val then 0 else w (e a) v)]
        apply Finset.sum_congr rfl
        intro b _
        simp [Subtype.val_inj]
    _ = ∑ v ∈ A, if (e a).val=v then 0 else w (e a) v := by
      rw [← Finset.sum_attach A]
      simp [Finset.univ_eq_attach A]
    _ = ∑ v ∈ A.erase (e a).val, w (e a) v := by
      rw [← Finset.add_sum_erase _ _ (e a).prop]
      simp only [ite_true, zero_add]
      apply Finset.sum_congr rfl
      intro b hb
      simp [(Finset.ne_of_mem_erase hb).symm]

end ResistorCertificate



namespace ResistorCertificate
open Finset Matrix ResistorShared
variable {V : Type*} [Fintype V] [DecidableEq V]

def eraseEquiv {m : Nat} {A : Finset V} (e : Fin (m+1) ≃ {v // v ∈ A}) :
    Fin m ≃ {v // v ∈ A.erase (e 0).val} where
  toFun a := ⟨e a.succ, Finset.mem_erase.mpr
      ⟨fun h => Fin.succ_ne_zero a (e.injective (Subtype.ext h)), (e a.succ).prop⟩⟩
  invFun x :=
    let xA : {v // v ∈ A} := ⟨x.val,Finset.mem_of_mem_erase x.prop⟩
    (e.symm xA).pred (fun h => Finset.ne_of_mem_erase x.prop
      (congrArg Subtype.val (e.apply_symm_apply xA ▸ congrArg e h)))
  left_inv := by
    intro a
    simp [Fin.pred_succ]
  right_inv := by
    intro x
    apply Subtype.ext
    simp [Fin.succ_pred]

theorem tau_gridOf {m : Nat} {A : Finset V} (w : V → V → Nat)
    (e : Fin (m+1) ≃ {v // v ∈ A}) (g : V) (hg : g ∈ A) (sw : A340708F.Symm w)
    (D : Nat → Nat) (hd : ∀ a : Fin (m+1), A340708F.deg w A (e a) = D a)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a≠b → w a b ≤ 1) :
    A340708F.tau w A g =
      (Matrix.of (fun a b : Fin m => if a=b then (D (a.val+1):Int) else
        if boolGrid (gridOf w e) (a.val+1) (b.val+1) then -1 else 0)).det := by
  rw [A340708F.tau_ground sw hg (e 0).prop]
  unfold A340708F.tau A340708F.gmat
  rw [show (fun a b : V =>
    if a ∈ A.erase (e 0).val ∧ b ∈ A.erase (e 0).val then
      (if a=b then (A340708F.deg w A a : Int) else -(w a b : Int))
    else if a=b then 1 else 0) =
    Matrix.of (fun a b : V =>
    if a ∈ A.erase (e 0).val ∧ b ∈ A.erase (e 0).val then
      (if a=b then (A340708F.deg w A a : Int) else -(w a b : Int))
    else if a=b then 1 else 0) from rfl]
  have H : (Matrix.of (fun a b : V =>
    if a ∈ A.erase (e 0).val ∧ b ∈ A.erase (e 0).val then
      (if a=b then (A340708F.deg w A a : Int) else -(w a b : Int))
    else if a=b then 1 else 0)).det =
    (Matrix.of (fun a b : {v // v ∈ A.erase (e 0).val} =>
      if a.val=b.val then (A340708F.deg w A a : Int) else -(w a b : Int))).det :=
    trim_padding (A.erase (e 0).val) (Matrix.of (fun a b : V =>
      if a=b then (A340708F.deg w A a : Int) else -(w a b : Int)))
  rw [H]
  let M := Matrix.of (fun a b : {v // v ∈ A.erase (e 0).val} =>
    if a.val=b.val then (A340708F.deg w A a : Int) else -(w a b : Int))
  change M.det = _
  rw [← Matrix.det_submatrix_equiv_self (eraseEquiv e) M]
  congr 1
  ext a b
  change (if (e a.succ).val=(e b.succ).val then (A340708F.deg w A (e a.succ) : Int) else
      -(w (e a.succ) (e b.succ) : Int)) =
    (if a=b then (D (a.val+1):Int) else
      if boolGrid (gridOf w e) (a.val+1) (b.val+1) then -1 else 0)
  by_cases he : a=b
  · subst b
    simp [hd a.succ]
  · have hab : a.succ ≠ b.succ := fun h => he (Fin.succ_inj.mp h)
    have hab' : (e a.succ).val ≠ (e b.succ).val := fun h => hab (e.injective (Subtype.ext h))
    have hb := hS (e a.succ).val (e a.succ).prop (e b.succ).val (e b.succ).prop hab'
    have hs : w (e a.succ) (e b.succ) = 0 ∨ w (e a.succ) (e b.succ) = 1 := by omega
    have hbool : boolGrid (gridOf w e) (a.val+1) (b.val+1) =
        decide (w (e a.succ) (e b.succ) = 1) := by
      unfold boolGrid
      rw [dif_pos (show a.val+1 < m+1 from a.succ.isLt),dif_pos (show b.val+1 < m+1 from b.succ.isLt)]
      change decide (gridOf w e a.succ b.succ = 1) = _
      simp [gridOf,hab]
    rw [hbool]
    rcases hs with hs|hs <;> simp [he,hab',hs]

end ResistorCertificate


namespace ResistorCertificate
open Finset Matrix ResistorShared
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem bound_of_certificate (m : Nat) (D : Nat → Nat) (bound : Int)
    (w : V → V → Nat) (A : Finset V) (g : V) (hg : g ∈ A) (sw : A340708F.Symm w)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1)
    (hd : (Finset.univ.val.map (fun a : Fin (m+2) => D a)) = A.val.map (A340708F.deg w A))
    (good : certifyFast (m+2) D bound = true) :
    A340708F.tau w A g ≤ bound := by
  obtain ⟨e,he⟩ := relabel_on_finset A (fun a : Fin (m+2) => D a) (A340708F.deg w A) hd
  obtain ⟨p,hp,hlex⟩ := choose_canonical (gridOf w e) (fun a => D a)
  let ep := p.trans e
  let M := gridOf w ep
  have hd' : ∀ a : Fin (m+2), A340708F.deg w A (ep a) = D a :=
    fun a => (he (p a)).trans (hp a)
  have hm : ∀ a b, M a b ≤ 1 := by
    intro a b
    by_cases h : a=b
    · simp [M,gridOf,h]
    · have hn : (ep a).val ≠ (ep b).val := fun h' => h (ep.injective (Subtype.ext h'))
      simpa [M,gridOf,h] using hS (ep a).val (ep a).prop (ep b).val (ep b).prop hn
  have hsM : ∀ a b, M a b = M b a := by
    intro a b
    simp [M,gridOf,eq_comm,sw (ep a).val (ep b).val]
  have hdM : ∀ a, M a a = 0 := by simp [M,gridOf]
  have hM : reorder (gridOf w e) p = M := by
    funext a b
    by_cases h : a=b
    · subst b
      simp [M,ep,reorder,gridOf]
    · have hp' : p a ≠ p b := fun x => h (p.injective x)
      simp [M,ep,reorder,gridOf,h,hp']
  rw [hM] at hlex
  have hG := boolGrid_canon M D hm hlex
  have hcount := boolGrid_degree M D hm (fun a => (gridOf_degree w ep a).trans (hd' a))
  have hc := certify_sound (m+2) m D bound (boolGrid M)
    (boolGrid_symm M hsM) (boolGrid_diag M hdM) hcount hG rfl good
  rw [init_realized (m+2) (m+1) D (boolGrid M) rfl (boolGrid_diag M hdM)] at hc
  rw [tau_gridOf w ep g hg sw D hd' hS]
  exact hc

end ResistorCertificate

namespace ResistorDominance

def better : List (Nat × Option Nat) → Bool
  | [] => false
  | (_,none)::_ => false
  | (x,some y)::tail => if x < y then true else if x=y then better tail else false

theorem better_sound (X : List (Nat × Option Nat)) (g : Nat → Nat)
    (reliable : ∀ i, ∀ hi : i < X.length, ∀ v, X[i].2 = some v → g i = v)
    (h : better X = true) :
    ∃ i, ∃ hi : i < X.length,
      X[i].1 < g i ∧ ∀ j, ∀ hj : j < i, (X[j]'(by omega)).1 = g j := by
  induction X generalizing g with
  | nil => simp [better] at h
  | cons row tail ih =>
    rcases row with ⟨x,v⟩
    cases v with
    | none => simp [better] at h
    | some y =>
      have h0 : g 0 = y := reliable 0 (by simp) y rfl
      by_cases hxy : x < y
      · exact ⟨0,by simp,by simpa [h0] using hxy,by omega⟩
      · by_cases he : x=y
        · simp only [better,if_neg hxy,if_pos he] at h
          have ri : ∀ i, ∀ hi : i < tail.length, ∀ v, tail[i].2 = some v → g (i+1) = v := by
            intro i hi v hv
            exact reliable (i+1) (by simpa using hi) v hv
          obtain ⟨i,hi,lt,eqs⟩ := ih (fun i=>g (i+1)) ri h
          refine ⟨i+1,by simpa using hi,lt,?_⟩
          intro j hj
          cases j with
          | zero => exact he.trans h0.symm
          | succ j => exact eqs j (by omega)
        · simp [better,hxy,he] at h

end ResistorDominance


namespace ResistorCertificate
open ResistorDominance

def flatIdx (n : Nat) (a b : Nat) : Nat := a*n+b

theorem flatIdx_in_row (n a b : Nat) (ha : a < n) (hb : b < n) :
    flatIdx n a b < n*n := by
  unfold flatIdx
  have h := Nat.mul_le_mul_right n ha
  rw [Nat.succ_mul] at h
  omega

theorem flatIdx_before (n a b c d : Nat) (ha : a < c) (hb : b < n) :
    flatIdx n a b < flatIdx n c d := by
  unfold flatIdx
  have h := Nat.mul_le_mul_right n ha
  rw [Nat.succ_mul] at h
  omega

def unflat {n : Nat} (i : Fin (n*n)) : Fin n × Fin n :=
  finProdFinEquiv.symm i

theorem unflat_flatIdx (n : Nat) (a b : Fin n) :
    unflat ⟨flatIdx n a b, flatIdx_in_row n a b a.isLt b.isLt⟩ = (a,b) := by
  apply finProdFinEquiv.injective
  rw [unflat,Equiv.apply_symm_apply]
  apply Fin.ext
  change a.val*n+b.val = b.val+n*a.val
  ac_rfl

def getFlat {n : Nat} (M : Grid n) (i : Nat) : Nat :=
  if h : i < n*n then M (unflat ⟨i,h⟩).1 (unflat ⟨i,h⟩).2 else 0

theorem getFlat_idx {n : Nat} (M : Grid n) (a b : Fin n) :
    getFlat M (flatIdx n a b) = M a b := by
  simp [getFlat,flatIdx_in_row n a b a.isLt b.isLt,unflat_flatIdx]

theorem grid_lt_of_flat {n : Nat} (M N : Grid n)
    (i : Nat) (hi : i < n*n) (hl : getFlat M i < getFlat N i)
    (he : ∀ j < i, getFlat M j = getFlat N j) : key M < key N := by
  let w := unflat (n := n) ⟨i,hi⟩
  have hw : flatIdx n w.1 w.2 = i := by
    have q := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨i,hi⟩ : Fin (n*n)))
    simpa [flatIdx,w,unflat,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using q
  change Pi.Lex (· < ·) (· < ·) (fun a => toLex (M a)) (fun a => toLex (N a))
  refine ⟨w.1, ?_, ?_⟩
  · intro a ha
    change M a = N a
    funext b
    rw [← getFlat_idx M a b, ← getFlat_idx N a b]
    exact he _ (by rw [← hw]; exact flatIdx_before n a b w.1 w.2 ha b.isLt)
  · change Pi.Lex (· < ·) (· < ·) (M w.1) (N w.1)
    refine ⟨w.2, ?_, ?_⟩
    · intro b hb
      rw [← getFlat_idx M w.1 b, ← getFlat_idx N w.1 b]
      apply he
      rw [← hw]
      exact Nat.add_lt_add_left hb _
    · rw [← getFlat_idx M w.1 w.2, ← getFlat_idx N w.1 w.2, hw]
      exact hl

end ResistorCertificate


namespace ResistorCertificate
open ResistorRows ResistorDominance

def bit (b : Bool) : Nat := if b then 1 else 0

def part (left : Table) (a b : Nat) : Option Nat :=
  if a=b then some 0 else
  if min a b < left.length then some (bit (restore left a b)) else none

theorem restore_take {n s : Nat} (G : Nat → Nat → Bool) (a b : Fin n)
    (sym : ∀ a b, G a b=G b a) (diag : ∀ a : Fin n, G a a=false)
    (h : min a.val b.val < s) :
    restore ((tab n G).take s) a b = G a b := by
  rw [← restore_tab n G a b sym diag]
  unfold restore
  split
  · rename_i hab
    rw [List.getElem?_take_of_lt (by simpa [min_eq_left hab.le] using h)]
  · rename_i hnot
    split
    · rename_i hba
      rw [List.getElem?_take_of_lt (by simpa [min_eq_right hba.le] using h)]
    · rfl

theorem part_reliable {n s : Nat} (G : Nat → Nat → Bool) (a b : Fin n)
    (sym : ∀ a b, G a b=G b a) (diag : ∀ a : Fin n, G a a=false)
    (hs : s ≤ n) (v : Nat) (h : part ((tab n G).take s) a b = some v) :
    bit (G a b) = v := by
  unfold part at h
  by_cases hab : a=b
  · subst b
    simpa [diag,bit] using h
  · have hne : a.val ≠ b.val := fun hp => hab (Fin.ext hp)
    simp only [if_neg hne, List.length_take, tab, List.length_map, List.length_range, min_eq_left hs] at h
    split at h
    · rename_i hb
      change some (bit (restore ((tab n G).take s) a b)) = some v at h
      rw [restore_take G a b sym diag hb] at h
      exact Option.some.inj h
    · simp at h

def swapNat (a b i : Nat) := if i=a then b else if i=b then a else i

def comparePrefix (n : Nat) (left : Table) (a b : Nat) : Bool :=
  better ((List.range (left.length*n)).map fun i =>
    let r := i/n
    let c := i%n
    (bit (restore left r c), part left (swapNat a b r) (swapNat a b c)))

theorem swapNat_eq {n : Nat} (a b i : Fin n) :
    swapNat a b i = (Equiv.swap a b i).val := by
  simp only [swapNat, Equiv.swap_apply_def, Fin.ext_iff]
  split
  · rfl
  · split <;> rfl

theorem comparePrefix_sound {n s : Nat} (hs : s≤n) (M : Grid n)
    (G : Nat → Nat → Bool) (sym : ∀ a b, G a b=G b a)
    (diag : ∀ a : Fin n, G a a=false)
    (rel : ∀ a b : Fin n, M a b = bit (G a b))
    (a b : Fin n) (h : comparePrefix n ((tab n G).take s) a b = true) :
    key M < key (reorder M (Equiv.swap a b)) := by
  let N := reorder M (Equiv.swap a b)
  let X := (List.range (s*n)).map fun i =>
    (bit (restore ((tab n G).take s) (i/n) (i%n)),
      part ((tab n G).take s) (swapNat a b (i/n)) (swapNat a b (i%n)))
  have hx : X.length=s*n := by simp [X]
  have hX : better X=true := by
    simpa [comparePrefix,X,tab, Nat.min_eq_left hs] using h
  have hiN : ∀ i < s*n, i < n*n := fun i hi => hi.trans_le (Nat.mul_le_mul_right n hs)
  have coord : ∀ i (hi : i < n*n),
      ((unflat ⟨i,hi⟩).1.val, (unflat ⟨i,hi⟩).2.val) = (i/n,i%n) := by
    intro i hi
    simp [unflat,finProdFinEquiv,Fin.divNat,Fin.modNat]
  have hf : ∀ i, ∀ hi : i < X.length, X[i].1 = getFlat M i := by
    intro i hi
    have his : i<s*n := by omega
    let w := unflat (n:=n) ⟨i,hiN i his⟩
    have hw : (w.1.val,w.2.val) = (i/n,i%n) := coord i (hiN i his)
    have hmin : min w.1.val w.2.val < s := by
      apply lt_of_le_of_lt (min_le_left _ _)
      rw [show w.1.val=i/n from congrArg Prod.fst hw]
      exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt w.1.isLt)).mpr his
    have hj := restore_take G w.1 w.2 sym diag hmin
    change _ = getFlat M i
    rw [getFlat,dif_pos (hiN i his)]
    change _ = M w.1 w.2
    rw [rel]
    have hr : w.1.val=i/n := congrArg Prod.fst hw
    have hc : w.2.val=i%n := congrArg Prod.snd hw
    simp only [X,List.getElem_map,List.getElem_range]
    rw [← hr,← hc,hj]
  have hf₂ : ∀ i, ∀ hi : i < X.length, ∀ v, X[i].2 = some v → getFlat N i = v := by
    intro i hi v hh
    have his : i<s*n := by omega
    let z := unflat (n:=n) ⟨i,hiN i his⟩
    have hz : (z.1.val,z.2.val) = (i/n,i%n) := coord i (hiN i his)
    let q := Equiv.swap a b
    have hh' : part ((tab n G).take s) (q z.1) (q z.2) = some v := by
      have hr : z.1.val=i/n := congrArg Prod.fst hz
      have hc : z.2.val=i%n := congrArg Prod.snd hz
      simp only [X,List.getElem_map,List.getElem_range] at hh
      rwa [← hr,← hc,swapNat_eq a b z.1,swapNat_eq a b z.2] at hh
    rw [getFlat,dif_pos (hiN i his)]
    change M (q z.1) (q z.2) = v
    rw [rel]
    exact part_reliable G (q z.1) (q z.2) sym diag hs v hh'
  obtain ⟨i,hi,hlt,heq⟩ := better_sound X (getFlat N) hf₂ hX
  apply grid_lt_of_flat M N i (hiN i (by omega))
  · simpa only [hf i hi] using hlt
  · intro j hj
    rw [← hf j (by omega)]
    exact heq j hj

end ResistorCertificate


namespace ResistorShared
open ResistorRows Matrix
def verifyWith (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) :
    Nat → Table → Triangle → Int → Bool
  | 0,_,_,prev => decide (prev ≤ bound)
  | fuel+1,left,A,prev =>
    (choicesFast n D left).all fun e =>
      let next := left ++ [e]
      if !(viable n D next && allowBranch next) then true else
      if left.isEmpty then verifyWith n D bound allowBranch fuel next A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p = 0 then (col.all (· == 0)) && decide (0 ≤ bound)
          else if prev = 0 then false else
            match update p prev col B with
            | none => false
            | some C => verifyWith n D bound allowBranch fuel next C p
        | _ => false


theorem verify_with_sound (n : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (allowBranch : Table → Bool) (admitted : ∀ s ≤ n, allowBranch ((tab n G).take s) = true)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (orig : Int) (m s : Nat) (A : Triangle) (d : Int)
    (hs : 0<s) (hn : s+(m+1)=n) (hA : A.length=m+1)
    (shape : Shaped A) (hd : d ≠ 0)
    (inv : (mat G s d A (m+1)).det = d^m*orig)
    (good : verifyWith n D bound allowBranch (m+1) ((tab n G).take s) A d = true) :
    orig ≤ bound := by
  induction m generalizing s A d with
  | zero | succ m ih =>
    all_goals
      let left := (tab n G).take s
      have hleft : left.length=s := by simp [left,tab,Nat.min_eq_left (by omega : s≤n)]
      have hsN : s<n := by omega
      let i : Fin n := ⟨s,hsN⟩
      let e := up n G s
      have drow : (up n G i).length + incoming ((tab n G).take i) i = D i :=
        (counts_match_degree n G i sg (diag s hsN)).trans (deg s hsN)
      have high : e ∈ choicesFast n D left :=
        up_mem_fast_of_canonical n D G i drow (canonical_tab n D G i (canon i))
      have hnext : left++[e]=(tab n G).take (s+1) := by
        rw [List.take_succ_eq_append_getElem (l := tab n G) (by simpa [tab] using hsN)]
        simp [left,e,tab]
      have hv : viable n D (left++[e]) = true :=
        hnext ▸ viable_tab n (s+1) D G (by omega) sg deg diag
      have hAdmit : allowBranch (left++[e]) = true := hnext ▸ admitted (s+1) (by omega)
      have hne : left.isEmpty = false := by
        cases hh : left <;> simp_all [hs.ne']
      simp only [verifyWith,List.all_eq_true] at good
      have hh := good e high
      simp only [left] at hv hAdmit hne hleft
      simp only [hv,hAdmit,Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, hne, hleft] at hh
      clear good
      cases A with
      | nil => simp at hA
      | cons r B =>
        cases r with
        | nil => simp at hh
        | cons p raw =>
          simp only [List.length_cons,Nat.add_right_cancel_iff] at hA
          have hshape := head_shape p raw B shape
          have hr := hshape.1.trans hA
          let col := correct s d e raw
          have hmatch : ∀ j<B.length, e.contains (s+1+j)=G s (s+1+j) := by
            intro j hj
            have hspan : s+1+j ∈ span n s := by
              simp only [span,List.mem_range'_1]
              omega
            simp [e,up,hspan]
          change (if p = 0 then col.all (· == 0) && decide (0 ≤ bound)
            else if d = 0 then false else
              match update p d col B with
              | none => false
              | some C => verifyWith n D bound allowBranch (by first | exact m+1 | exact 0) (left++[e]) C p) = true at hh
          by_cases hp : p=0
          · subst p
            simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
            rw [stop_zero G sg s _ d orig e raw B hA hr (diag s hsN)
              (fun j hj => hmatch j (by omega)) hd hh.1 inv]
            exact hh.2
          · rw [if_neg hp,if_neg hd] at hh
            cases hu : update p d col B with
            | none => simp [hu] at hh
            | some C =>
              simp only [hu] at hh
              have hc := update_lengths p d col B C hu
              first
              | have hB : B=[] := List.length_eq_zero_iff.mp hA
                have hraw : raw=[] := List.length_eq_zero_iff.mp hr
                subst raw
                subst B
                simp only [verifyWith,decide_eq_true_eq] at hh
                have hpOrig := stop_last G s p d orig (diag s hsN) (by simpa using inv)
                simpa [hpOrig] using hh
              | rw [hnext] at hh
                apply ih (s+1) C p (by omega) (by omega) (by omega)
                  (update_shaped p d col B C hu) hp _ hh
                have H := step_invariant G sg s _ p d orig e raw B C hA shape (by omega)
                  (diag s hsN) (fun j hj => hmatch j (by omega)) hp hd hu inv
                simpa using H


def certifyWith (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) : Bool :=
  verifyWith n D bound allowBranch n [] (init n D) 1

theorem certify_with_sound (n m : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (allowBranch : Table → Bool) (admitted : ∀ s ≤ n, allowBranch ((tab n G).take s) = true)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (hn : n=m+2) (good : certifyWith n D bound allowBranch = true) :
    (mat G 1 1 (init n D) (m+1)).det ≤ bound := by
  let i : Fin n := ⟨0,by omega⟩
  have drow := (counts_match_degree n G i sg (diag 0 (by omega))).trans (deg 0 (by omega))
  have he := up_mem_fast_of_canonical n D G i drow (canonical_tab n D G i (canon i))
  let e := up n G 0
  have he' : e ∈ choicesFast n D [] := he
  have hnxt : [e]=(tab n G).take 1 := by
    rw [show 1=0+1 by rfl, List.take_succ_eq_append_getElem (by simp [tab, hn])]
    simp [tab,e]
  have hv : viable n D [e] = true := hnxt ▸ viable_tab n 1 D G (by omega) sg deg diag
  unfold certifyWith at good
  rw [hn] at good
  rw [verifyWith,List.all_eq_true] at good
  have hh := good e (by simpa [hn] using he')
  simp only [List.nil_append,List.isEmpty_nil,hv, Bool.not_true, Bool.false_eq_true,
    if_false, if_true] at hh
  rw [← hn] at hh
  rw [hnxt] at hh
  have hv' := viable_tab n 1 D G (by omega) sg deg diag
  have ha' := admitted 1 (by omega)
  simp only [hv',ha',Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false] at hh
  exact verify_with_sound n D bound G allowBranch admitted sg diag deg canon _ m 1 (init n D) 1 (by omega) (by omega)
    (by rw [init_length]; omega) (init_shaped n D) (by decide) (by simp) hh


end ResistorShared


namespace ResistorCertificate
open ResistorRows Matrix ResistorShared

def unswappable (n : Nat) (D : Nat → Nat) (left : Table) : Bool :=
  (List.range (min left.length n)).all fun a =>
    (span n a).all fun b => !(D a == D b && comparePrefix n left a b)

theorem admits_canonical {n : Nat} (M : Grid n) (D : Nat → Nat)
    (G : Nat → Nat → Bool) (sym : ∀ a b, G a b=G b a)
    (diag : ∀ a : Fin n, G a a=false)
    (rel : ∀ a b : Fin n, M a b=bit (G a b))
    (hmax : ∀ q : Equiv.Perm (Fin n), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M) :
    ∀ s ≤ n, unswappable n D ((tab n G).take s)=true := by
  intro s hs
  simp only [unswappable,List.all_eq_true,List.mem_range,Bool.not_eq_true',Bool.and_eq_false_iff,
    List.length_take,tab,List.length_map,List.length_range,min_eq_left hs]
  intro a ha b hb
  have hh : a < b ∧ b < n := by
    simp only [span,List.mem_range'_1] at hb
    omega
  let A : Fin n := ⟨a,by omega⟩
  let B : Fin n := ⟨b,hh.2⟩
  by_cases he : D a=D b
  · right
    by_contra h
    have ht : comparePrefix n ((tab n G).take s) A B=true := by simpa [tab] using h
    have H := comparePrefix_sound hs M G sym diag rel A B ht
    apply (not_lt_of_ge (hmax (Equiv.swap A B) _)) H
    intro x
    by_cases ax : x=A
    · subst x
      simpa [A,B] using he.symm
    · by_cases bx : x=B
      · subst x
        simpa [A,B] using he
      · rw [Equiv.swap_apply_of_ne_of_ne ax bx]
  · left
    simp [he]

variable {V : Type*} [Fintype V] [DecidableEq V]
theorem bound_of_sparse_certificate (m : Nat) (D : Nat → Nat) (bound : Int)
    (w : V → V → Nat) (A : Finset V) (g : V) (hg : g ∈ A) (sw : A340708F.Symm w)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1)
    (hd : (Finset.univ.val.map (fun a : Fin (m+2) => D a)) = A.val.map (A340708F.deg w A))
    (good : certifyWith (m+2) D bound (unswappable (m+2) D) = true) :
    A340708F.tau w A g ≤ bound := by
  obtain ⟨e,he⟩ := relabel_on_finset A (fun a : Fin (m+2) => D a) (A340708F.deg w A) hd
  obtain ⟨p,hp,hmax,hlex⟩ := choose_canonical_max (gridOf w e) (fun a => D a)
  let ep := p.trans e
  let M := gridOf w ep
  have hd' : ∀ a : Fin (m+2), A340708F.deg w A (ep a) = D a :=
    fun a => (he (p a)).trans (hp a)
  have hm : ∀ a b, M a b ≤ 1 := by
    intro a b
    by_cases h : a=b
    · simp [M,gridOf,h]
    · have hn : (ep a).val ≠ (ep b).val := fun h' => h (ep.injective (Subtype.ext h'))
      simpa [M,gridOf,h] using hS (ep a).val (ep a).prop (ep b).val (ep b).prop hn
  have hsM : ∀ a b, M a b = M b a := by
    intro a b
    simp [M,gridOf,eq_comm,sw (ep a).val (ep b).val]
  have hdM : ∀ a, M a a = 0 := by simp [M,gridOf]
  have hM : reorder (gridOf w e) p = M := by
    funext a b
    by_cases h : a=b
    · subst b
      simp [M,ep,reorder,gridOf]
    · have hp' : p a ≠ p b := fun x => h (p.injective x)
      simp [M,ep,reorder,gridOf,h,hp']
  rw [hM] at hlex
  have hloc : ∀ q : Equiv.Perm (Fin (m+2)), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M := by
    intro q hq
    rw [← hM]
    exact hmax (q.trans p) (fun a => (hp (q a)).trans (hq a))
  have hG := boolGrid_canon M D hm hlex
  have hcount := boolGrid_degree M D hm (fun a => (gridOf_degree w ep a).trans (hd' a))
  have hGs := boolGrid_symm M hsM
  have hGd := boolGrid_diag M hdM
  have allowBranch := admits_canonical M D (boolGrid M) hGs (fun a => hGd a a.isLt)
    (fun a b => (boolGrid_cast M hm a b).symm) hloc
  have hc := certify_with_sound (m+2) m D bound (boolGrid M)
    (unswappable (m+2) D) allowBranch hGs hGd hcount hG rfl good
  rw [init_realized (m+2) (m+1) D (boolGrid M) rfl hGd] at hc
  rw [tau_gridOf w ep g hg sw D hd' hS]
  exact hc

end ResistorCertificate


namespace ResistorShared
open ResistorRows

def verifyCached (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool)
    (cache : Table → Option Triangle) :
    Nat → Table → Triangle → Int → Bool
  | 0,_,_,prev => decide (prev ≤ bound)
  | fuel+1,left,A,prev =>
    (choicesFast n D left).all fun e =>
      let next := left ++ [e]
      if !(viable n D next && allowBranch next) then true else
      if left.isEmpty then verifyCached n D bound allowBranch cache fuel next A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p = 0 then (col.all (· == 0)) && decide (0 ≤ bound)
          else if prev = 0 then false else
            match update p prev col B with
            | none => false
            | some C => match cache next with
              | none => verifyCached n D bound allowBranch cache fuel next C p
              | some cached =>
                if cached = C then verifyCached n D bound allowBranch cache fuel next cached p
                else false
        | _ => false

theorem verify_cached_sound (n : Nat) (D : Nat → Nat) (bound : Int)
    (allowBranch : Table → Bool) (cache : Table → Option Triangle)
    (fuel : Nat) (left : Table) (A : Triangle) (d : Int)
    (h : verifyCached n D bound allowBranch cache fuel left A d = true) :
    verifyWith n D bound allowBranch fuel left A d = true := by
  induction fuel generalizing left A d with
  | zero => exact h
  | succ fuel ih =>
    simp only [verifyCached,List.all_eq_true] at h
    simp only [verifyWith,List.all_eq_true]
    intro e he
    have H := h e he
    let next := left ++ [e]
    by_cases hv : (viable n D next && allowBranch next) = true
    · have hv' : (viable n D (left ++ [e]) && allowBranch (left ++ [e])) = true := hv
      try simp only [hv',Bool.not_true,Bool.false_eq_true,if_false] at H ⊢
      by_cases hl : left.isEmpty = true
      · simp only [hl,if_true] at H ⊢
        exact ih _ _ _ H
      · simp only [if_neg hl] at H ⊢
        cases A with
        | nil => exact H
        | cons hd rest =>
          cases hd with
          | nil => exact H
          | cons p raw =>
            let col := correct left.length d e raw
            by_cases hp : p=0
            · simpa [hp] using H
            · by_cases hd : d=0
              · simpa [hp,hd] using H
              · simp only [hp,hd,if_false] at H ⊢
                cases hu : update p d col rest with
                | none => simpa [col,hu] using H
                | some C =>
                  have hu' : update p d (correct left.length d e raw) rest = some C := hu
                  simp only [hu'] at H ⊢
                  cases hcache : cache (left ++ [e]) with
                  | none =>
                    simp only [hcache] at H
                    exact ih _ _ _ H
                  | some c =>
                    simp only [hcache] at H
                    split at H
                    · rename_i hEq
                      subst c
                      exact ih _ _ _ H
                    · simp at H
    · have hv' : ¬((viable n D (left ++ [e]) && allowBranch (left ++ [e])) = true) := hv
      cases hc : viable n D (left ++ [e]) && allowBranch (left ++ [e]) <;> simp_all

def certifyCached (n : Nat) (D : Nat → Nat) (bound : Int)
    (allowBranch : Table → Bool) (cache : Table → Option Triangle) : Bool :=
  verifyCached n D bound allowBranch cache n [] (init n D) 1

theorem certify_cached_sound (n : Nat) (D : Nat → Nat) (bound : Int)
    (allowBranch : Table → Bool) (cache : Table → Option Triangle)
    (h : certifyCached n D bound allowBranch cache = true) :
    certifyWith n D bound allowBranch = true :=
  verify_cached_sound n D bound allowBranch cache n [] (init n D) 1 h

end ResistorShared


namespace ResistorShared
open ResistorRows Matrix ResistorCertificate

def tailDemand (D : Nat → Nat) (left : Table) (u : Nat) : Int :=
  (D u : Int) - (incoming left u : Int)

def tailEdge (a b c : Int) : Int := (a+b-c)/2

def det3 (a b c x y z : Int) : Int :=
  a*(b*c-z*z)-x*(x*c-y*z)+y*(x*z-y*b)

def possibleTail (a b c x y z : Int) : Prop :=
  (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) ∧ (0 ≤ z ∧ z ≤ 1) ∧ x+y=a ∧ x+z=b ∧ y+z=c

instance (a b c x y z : Int) : Decidable (possibleTail a b c x y z) :=
  inferInstanceAs (Decidable ((0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) ∧ (0 ≤ z ∧ z ≤ 1) ∧
    x+y=a ∧ x+z=b ∧ y+z=c))

def finish3 (D : Nat → Nat) (bound : Int) (left : Table) (A : Triangle) (d : Int) : Bool :=
  let s := left.length
  let a := tailDemand D left s
  let b := tailDemand D left (s+1)
  let c := tailDemand D left (s+2)
  let x := tailEdge a b c
  let y := tailEdge a c b
  let z := tailEdge b c a
  if possibleTail a b c x y z then
    decide (det3 (entry A 0 0) (entry A 1 1) (entry A 2 2)
      (entry A 0 1-d*x) (entry A 0 2-d*y) (entry A 1 2-d*z) ≤ d^2*bound)
  else true

theorem incoming_prefix {n s j : Nat} (G : Nat → Nat → Bool) (h : s ≤ j) (hj : j < n)
    (sym : ∀ a b, G a b=G b a) :
    incoming ((tab n G).take s) j = ((List.range s).filter (G j)).length := by
  have hp : (tab n G).take s = (List.range s).map (up n G) := by
    rw [tab,← List.map_take,List.take_range]
    simp [Nat.min_eq_left (h.trans hj.le)]
  rw [hp,incoming,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro a ha
  have ha' := List.mem_range.mp ha
  have hm : j ∈ span n a := by simp only [span,List.mem_range'_1]; omega
  simp [up,hm,sym a j]

theorem demand3 (s : Nat) (D : Nat → Nat) (G : Nat → Nat → Bool)
    (sym : ∀ a b, G a b=G b a)
    (deg : ∀ j < s+3, ((List.range (s+3)).filter (G j)).length = D j)
    (j : Nat) (h : s ≤ j) (hj : j < s+3) :
    tailDemand D ((tab (s+3) G).take s) j =
      (bit (G j s):Int)+(bit (G j (s+1)):Int)+(bit (G j (s+2)):Int) := by
  have hsplit : List.range (s+3)=List.range s++[s,s+1,s+2] := by
    rw [List.range_succ,List.range_succ,List.range_succ]
    simp [List.append_assoc]
  have hpre := incoming_prefix G h hj sym
  have hall := deg j hj
  rw [hsplit,List.filter_append,List.length_append] at hall
  unfold tailDemand
  rw [hpre,← hall]
  cases h0 : G j s <;> cases h1 : G j (s+1) <;> cases h2 : G j (s+2) <;>
    simp [h0,h1,h2,bit] <;> omega

theorem finish3_sound (s : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (sym : ∀ a b, G a b=G b a) (diag : ∀ j < s+3, G j j=false)
    (deg : ∀ j < s+3, ((List.range (s+3)).filter (G j)).length = D j)
    (A : Triangle) (d orig : Int) (hd : d ≠ 0)
    (inv : (mat G s d A 3).det = d^2*orig)
    (good : finish3 D bound ((tab (s+3) G).take s) A d = true) :
    orig ≤ bound := by
  have hlen : ((tab (s+3) G).take s).length=s := by simp [tab]
  let u : Int := bit (G s (s+1))
  let v : Int := bit (G s (s+2))
  let w : Int := bit (G (s+1) (s+2))
  have hda : tailDemand D ((tab (s+3) G).take s) s = u+v := by
    rw [demand3 s D G sym deg s (by omega) (by omega)]
    simp [diag s (by omega),bit,u,v]
  have hdb : tailDemand D ((tab (s+3) G).take s) (s+1) = u+w := by
    rw [demand3 s D G sym deg (s+1) (by omega) (by omega), sym (s+1) s]
    simp [diag (s+1) (by omega),bit,u,w]
  have hdc : tailDemand D ((tab (s+3) G).take s) (s+2) = v+w := by
    rw [demand3 s D G sym deg (s+2) (by omega) (by omega), sym (s+2) s, sym (s+2) (s+1)]
    simp [diag (s+2) (by omega),bit,v,w]
  have hdet : (mat G s d A 3).det =
      det3 (entry A 0 0) (entry A 1 1) (entry A 2 2)
       (entry A 0 1-d*u) (entry A 0 2-d*v) (entry A 1 2-d*w) := by
    rw [Matrix.det_fin_three]
    change realized G s d A 0 0*realized G s d A 1 1*realized G s d A 2 2 -
      realized G s d A 0 0*realized G s d A 1 2*realized G s d A 2 1 -
      realized G s d A 0 1*realized G s d A 1 0*realized G s d A 2 2 +
      realized G s d A 0 1*realized G s d A 1 2*realized G s d A 2 0 +
      realized G s d A 0 2*realized G s d A 1 0*realized G s d A 2 1 -
      realized G s d A 0 2*realized G s d A 1 1*realized G s d A 2 0 = _
    rw [realized_symm G sym s d A 2 1,realized_symm G sym s d A 1 0,realized_symm G sym s d A 2 0]
    simp only [realized,Nat.add_zero,diag s (by omega),diag (s+1) (by omega),diag (s+2) (by omega),
      Bool.false_eq_true,if_false,Int.sub_zero,det3]
    have x (b : Bool) : (if b then d else 0) = d*(bit b : Int) := by cases b <;> simp [bit]
    simp [x,u,v,w]
    <;> ring
  have hx : tailEdge (u+v) (u+w) (v+w) = u := by unfold tailEdge; omega
  have hy : tailEdge (u+v) (v+w) (u+w) = v := by unfold tailEdge; omega
  have hz : tailEdge (u+w) (v+w) (u+v) = w := by unfold tailEdge; omega
  have bitbound (b : Bool) : 0 ≤ (bit b : Int) ∧ (bit b : Int) ≤ 1 := by cases b <;> decide
  have hpossible : possibleTail (u+v) (u+w) (v+w) u v w :=
    ⟨bitbound (G s (s+1)),bitbound (G s (s+2)),bitbound (G (s+1) (s+2)),rfl,rfl,rfl⟩
  simp only [finish3,hlen,hda,hdb,hdc,hx,hy,hz, hpossible, if_true, decide_eq_true_eq, ← hdet, inv] at good
  exact (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hd)).mp good

end ResistorShared


namespace ResistorForced
abbrev Key := Nat × List Bool

def gen (key : Nat → Key) (ok : Nat → Bool → Bool) : List Nat → List Key → Nat → List (List Nat)
  | [],_,k => if k=0 then [[]] else []
  | x::xs,banned,k =>
    if k=0 then
      if (x::xs).all (fun v => ok v false) then [[]] else []
    else if xs.length+1<k then [] else
    (if ok x false then gen key ok xs (key x::banned) k else []) ++
      (if banned.contains (key x) || !ok x true then [] else
        (gen key ok xs banned (k-1)).map (x::·))

theorem mem_gen (key : Nat → Key) (ok : Nat → Bool → Bool) (keep : Nat → Bool)
    (xs : List Nat) (banned : List Key)
    (hb : ∀ x ∈ xs, keep x = true → key x ∉ banned)
    (hc : xs.Pairwise (fun x y => key x = key y → keep y = true → keep x = true))
    (hm : ∀ x ∈ xs, ok x (keep x) = true) :
    xs.filter keep ∈ gen key ok xs banned (xs.filter keep).length := by
  induction xs generalizing banned with
  | nil => simp [gen]
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp hc
    have hb' : ∀ y ∈ xs, keep y = true → key y ∉ banned :=
      fun y hy hk => hb y (List.mem_cons_of_mem x hy) hk
    have hm' : ∀ y ∈ xs, ok y (keep y) = true :=
      fun y hy => hm y (List.mem_cons_of_mem x hy)
    have hxok := hm x (by simp)
    cases hx : keep x with
    | true =>
      simp only [List.filter_cons, hx, if_true, List.length_cons, gen, Nat.add_one_ne_zero, if_false]
      have hn := List.length_filter_le keep xs
      rw [if_neg (by omega)]
      have hc' : banned.contains (key x)=false := by simpa using hb x (by simp) hx
      rw [hx] at hxok
      simp only [hc',hxok,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨xs.filter keep, by simpa using ih banned hb' hh.2 hm',rfl⟩))
    | false =>
      simp only [List.filter_cons, hx, Bool.false_eq_true, if_false, gen]
      split
      · rename_i hzero
        have hnil := List.length_eq_zero_iff.mp hzero
        have hn : ∀ y ∈ x::xs, keep y = false := by
          intro y hy
          cases hyk : keep y
          · rfl
          · have hmem : y ∈ (x::xs).filter keep := List.mem_filter.mpr ⟨hy,hyk⟩
            simp [hnil,hx] at hmem
        have hok : (x::xs).all (fun v => ok v false)=true :=
          List.all_eq_true.mpr (fun y hy => by simpa [hn y hy] using hm y hy)
        simp [hnil,hok]
      · have hn := List.length_filter_le keep xs
        rw [if_neg (by omega)]
        apply List.mem_append.mpr
        left
        rw [hx] at hxok
        rw [if_pos hxok]
        apply ih _ _ hh.2 hm'
        intro y hy hyk hmem
        rcases List.mem_cons.mp hmem with heq|hin
        · have absurdEq := hh.1 y hy heq.symm hyk
          simp [hx] at absurdEq
        · exact hb' y hy hyk hin

end ResistorForced


namespace ResistorRows

def feas (n : Nat) (D : Nat → Nat) (left : Table) (v : Nat) (e : Bool) : Bool :=
  let c := incoming left v + if e then 1 else 0
  decide (c ≤ D v ∧ D v < c + (n-(left.length+1)))

theorem incoming_append_row (left : Table) (r : Row) (v : Nat) :
    incoming (left++[r]) v = incoming left v + if r.contains v then 1 else 0 := by
  simp [incoming]
  by_cases h : v ∈ r <;> simp [h]

theorem feas_of_viable (n : Nat) (D : Nat → Nat) (left : Table) (e : Row)
    (hv : viable n D (left++[e]) = true)
    (v : Nat) (hv' : v ∈ span n left.length) :
    feas n D left v (e.contains v)=true := by
  simp only [viable,List.all_eq_true] at hv
  have h : v ∈ List.range' (left++[e]).length (n-(left++[e]).length) := by
    simpa [span] using hv'
  have hh := hv v h
  simpa [feas,incoming_append_row] using hh

def choicesForced (n : Nat) (D : Nat → Nat) (left : Table) : List Row :=
  if incoming left left.length ≤ D left.length then
    ResistorForced.gen (key D left) (feas n D left) (span n left.length) []
      (D left.length - incoming left left.length)
  else []

theorem up_mem_forced (n : Nat) (D : Nat → Nat) (G : Nat → Nat → Bool) (i : Fin n)
    (deg : (up n G i).length + incoming ((tab n G).take i) i = D i)
    (hc : canonical n D ((tab n G).take i) (up n G i) = true)
    (hv : viable n D ((tab n G).take i ++ [up n G i])=true) :
    up n G i ∈ choicesForced n D ((tab n G).take i) := by
  let left := (tab n G).take i
  have hl : left.length = i.val := by simp [left, tab]
  change (up n G i).length + incoming left i.val = D i.val at deg
  unfold choicesForced
  change _ ∈ (if incoming left left.length ≤ D left.length then _ else [])
  rw [hl,if_pos (by omega)]
  have hs : D i.val - incoming left i.val = (up n G i).length := by omega
  rw [hs]
  apply ResistorForced.mem_gen
  · simp
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab he hk
    have H : (span n i.val)[a] < (span n i.val)[b] := by simp [span]; omega
    have he₁ : D (span n i.val)[a] = D (span n i.val)[b] := congrArg Prod.fst he
    have he₂ : same left (span n i.val)[a] (span n i.val)[b] = true := by
      have he' := congrArg Prod.snd he
      have h : left.map (fun r => r.contains (span n i.val)[a]) =
          left.map (fun r => r.contains (span n i.val)[b]) := he'
      simp only [same, List.all_eq_true, beq_iff_eq]
      exact List.map_inj_left.mp h
    have hiA : (span n i.val)[a] ∈ span n i.val := List.getElem_mem _
    have hiB : (span n i.val)[b] ∈ span n i.val := List.getElem_mem _
    change canonical n D left (up n G i) = true at hc
    simp only [canonical, hl, List.all_eq_true] at hc
    have hit : (span n i.val)[b] ∈ up n G i := List.mem_filter.mpr ⟨hiB,hk⟩
    have H' := hc _ hit _ hiA
    simp [H,he₁,he₂] at H'
    exact (List.mem_filter.mp H').2
  · intro v hm
    have hvi := feas_of_viable n D left (up n G i) hv v (by simpa [hl] using hm)
    have he : (up n G i).contains v = G i v := by
      cases hh : G i v <;> simp [up,List.contains_iff_mem,hm,hh]
    rw [he] at hvi
    exact hvi

end ResistorRows


namespace ResistorShared
open ResistorRows Matrix
def verifyForced (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) :
    Nat → Table → Triangle → Int → Bool
  | 0,_,_,prev => decide (prev ≤ bound)
  | fuel+1,left,A,prev =>
    if fuel=2 ∧ left.isEmpty=false then finish3 D bound left A prev else
    (choicesForced n D left).all fun e =>
      let next := left ++ [e]
      if !allowBranch next then true else
      if left.isEmpty then verifyForced n D bound allowBranch fuel next A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p = 0 then (col.all (· == 0)) && decide (0 ≤ bound)
          else if prev = 0 then false else
            match update p prev col B with
            | none => false
            | some C => verifyForced n D bound allowBranch fuel next C p
        | _ => false


theorem verify_forced_sound (n : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (allowBranch : Table → Bool) (admitted : ∀ s ≤ n, allowBranch ((tab n G).take s) = true)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (orig : Int) (m s : Nat) (A : Triangle) (d : Int)
    (hs : 0<s) (hn : s+(m+1)=n) (hA : A.length=m+1)
    (shape : Shaped A) (hd : d ≠ 0)
    (inv : (mat G s d A (m+1)).det = d^m*orig)
    (good : verifyForced n D bound allowBranch (m+1) ((tab n G).take s) A d = true) :
    orig ≤ bound := by
  induction m generalizing s A d with
  | zero | succ m ih =>
    all_goals
      let left := (tab n G).take s
      have hleft : left.length=s := by simp [left,tab,Nat.min_eq_left (by omega : s≤n)]
      have hsN : s<n := by omega
      let i : Fin n := ⟨s,hsN⟩
      let e := up n G s
      have drow : (up n G i).length + incoming ((tab n G).take i) i = D i :=
        (counts_match_degree n G i sg (diag s hsN)).trans (deg s hsN)
      have hnext : left++[e]=(tab n G).take (s+1) := by
        rw [List.take_succ_eq_append_getElem (l := tab n G) (by simpa [tab] using hsN)]
        simp [left,e,tab]
      have hv : viable n D (left++[e]) = true :=
        hnext ▸ viable_tab n (s+1) D G (by omega) sg deg diag
      have high : e ∈ choicesForced n D left :=
        up_mem_forced n D G i drow (canonical_tab n D G i (canon i)) hv
      have hAdmit : allowBranch (left++[e]) = true := hnext ▸ admitted (s+1) (by omega)
      have hne : left.isEmpty = false := by
        cases hh : left <;> simp_all [hs.ne']
      rw [verifyForced] at good
      split at good
      · rename_i hstop
        first
        | omega
        | have hN : n=s+3 := by omega
          have H : (mat G s d A 3).det = d^2*orig := by
            rw [hstop.1] at inv
            exact inv
          rw [hN] at diag deg good
          exact finish3_sound s D bound G sg diag deg A d orig hd H good
      simp only [List.all_eq_true] at good
      have hh := good e high
      simp only [left] at hv hAdmit hne hleft
      simp only [hAdmit, Bool.not_true, Bool.false_eq_true, if_false, hne, hleft] at hh
      clear good
      cases A with
      | nil => simp at hA
      | cons r B =>
        cases r with
        | nil => simp at hh
        | cons p raw =>
          simp only [List.length_cons,Nat.add_right_cancel_iff] at hA
          have hshape := head_shape p raw B shape
          have hr := hshape.1.trans hA
          let col := correct s d e raw
          have hmatch : ∀ j<B.length, e.contains (s+1+j)=G s (s+1+j) := by
            intro j hj
            have hspan : s+1+j ∈ span n s := by
              simp only [span,List.mem_range'_1]
              omega
            simp [e,up,hspan]
          simp only [] at hh
          by_cases hp : p=0
          · subst p
            simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
            rw [stop_zero G sg s _ d orig e raw B hA hr (diag s hsN)
              (fun j hj => hmatch j (by omega)) hd hh.1 inv]
            exact hh.2
          · simp only [if_neg hp,if_neg hd] at hh
            cases hu : update p d col B with
            | none => 
              have hu' : update p d (correct s d e raw) B = none := hu
              simp [hu'] at hh
            | some C =>
              have hu' : update p d (correct s d e raw) B = some C := hu
              simp only [hu'] at hh
              have hc := update_lengths p d col B C hu
              first
              | have hB : B=[] := List.length_eq_zero_iff.mp hA
                have hraw : raw=[] := List.length_eq_zero_iff.mp hr
                subst raw
                subst B
                simp only [verifyForced,decide_eq_true_eq] at hh
                have hpOrig := stop_last G s p d orig (diag s hsN) (by simpa using inv)
                simpa [hpOrig] using hh
              | rw [hnext] at hh
                apply ih (s+1) C p (by omega) (by omega) (by omega)
                  (update_shaped p d col B C hu) hp _ hh
                have H := step_invariant G sg s _ p d orig e raw B C hA shape (by omega)
                  (diag s hsN) (fun j hj => hmatch j (by omega)) hp hd hu inv
                simpa using H


def certifyForced (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) : Bool :=
  verifyForced n D bound allowBranch n [] (init n D) 1

theorem certify_forced_sound (n m : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (allowBranch : Table → Bool) (admitted : ∀ s ≤ n, allowBranch ((tab n G).take s) = true)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (hn : n=m+2) (good : certifyForced n D bound allowBranch = true) :
    (mat G 1 1 (init n D) (m+1)).det ≤ bound := by
  let i : Fin n := ⟨0,by omega⟩
  have drow := (counts_match_degree n G i sg (diag 0 (by omega))).trans (deg 0 (by omega))
  let e := up n G 0
  have hnxt : [e]=(tab n G).take 1 := by
    rw [show 1=0+1 by rfl, List.take_succ_eq_append_getElem (by simp [tab, hn])]
    simp [tab,e]
  have hv : viable n D [e] = true := hnxt ▸ viable_tab n 1 D G (by omega) sg deg diag
  have hv₀ : viable n D ((tab n G).take i ++ [up n G i])=true := hv
  have he := up_mem_forced n D G i drow (canonical_tab n D G i (canon i)) hv₀
  have he' : e ∈ choicesForced n D [] := he
  unfold certifyForced at good
  rw [hn] at good
  rw [verifyForced] at good
  simp only [List.isEmpty_nil,Bool.true_eq_false,and_false,if_false,List.all_eq_true] at good
  have hh := good e (by simpa [hn] using he')
  simp only [List.nil_append,List.isEmpty_nil,hv, Bool.not_true, Bool.false_eq_true,
    if_false, if_true] at hh
  rw [← hn] at hh
  rw [hnxt] at hh
  have ha' := admitted 1 (by omega)
  simp only [ha',Bool.not_true,Bool.false_eq_true,if_false] at hh
  exact verify_forced_sound n D bound G allowBranch admitted sg diag deg canon _ m 1 (init n D) 1 (by omega) (by omega)
    (by rw [init_length]; omega) (init_shaped n D) (by decide) (by simp) hh



end ResistorShared


namespace ResistorCertificate
open ResistorRows Matrix ResistorShared
variable {V : Type*} [Fintype V] [DecidableEq V]
def admission (n : Nat) (D : Nat → Nat) (p : Bool) : Table → Bool := if p then unswappable n D else fun _ => true
theorem bound_of_forced_certificate (m : Nat) (D : Nat → Nat) (bound : Int)
    (w : V → V → Nat) (A : Finset V) (g : V) (hg : g ∈ A) (sw : A340708F.Symm w)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1)
    (hd : (Finset.univ.val.map (fun a : Fin (m+2) => D a)) = A.val.map (A340708F.deg w A))
    (prune : Bool)
    (good : certifyForced (m+2) D bound (admission (m+2) D prune) = true) :
    A340708F.tau w A g ≤ bound := by
  obtain ⟨e,he⟩ := relabel_on_finset A (fun a : Fin (m+2) => D a) (A340708F.deg w A) hd
  obtain ⟨p,hp,hmax,hlex⟩ := choose_canonical_max (gridOf w e) (fun a => D a)
  let ep := p.trans e
  let M := gridOf w ep
  have hd' : ∀ a : Fin (m+2), A340708F.deg w A (ep a) = D a :=
    fun a => (he (p a)).trans (hp a)
  have hm : ∀ a b, M a b ≤ 1 := by
    intro a b
    by_cases h : a=b
    · simp [M,gridOf,h]
    · have hn : (ep a).val ≠ (ep b).val := fun h' => h (ep.injective (Subtype.ext h'))
      simpa [M,gridOf,h] using hS (ep a).val (ep a).prop (ep b).val (ep b).prop hn
  have hsM : ∀ a b, M a b = M b a := by
    intro a b
    simp [M,gridOf,eq_comm,sw (ep a).val (ep b).val]
  have hdM : ∀ a, M a a = 0 := by simp [M,gridOf]
  have hM : reorder (gridOf w e) p = M := by
    funext a b
    by_cases h : a=b
    · subst b
      simp [M,ep,reorder,gridOf]
    · have hp' : p a ≠ p b := fun x => h (p.injective x)
      simp [M,ep,reorder,gridOf,h,hp']
  rw [hM] at hlex
  have hloc : ∀ q : Equiv.Perm (Fin (m+2)), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M := by
    intro q hq
    rw [← hM]
    exact hmax (q.trans p) (fun a => (hp (q a)).trans (hq a))
  have hG := boolGrid_canon M D hm hlex
  have hcount := boolGrid_degree M D hm (fun a => (gridOf_degree w ep a).trans (hd' a))
  have hGs := boolGrid_symm M hsM
  have hGd := boolGrid_diag M hdM
  have h_admit : ∀ s ≤ m+2, admission (m+2) D prune ((tab (m+2) (boolGrid M)).take s) = true := by
    intro x hx
    cases prune
    · rfl
    · exact admits_canonical M D (boolGrid M) hGs (fun a => hGd a a.isLt)
        (fun a b => (boolGrid_cast M hm a b).symm) hloc x hx
  have hc := certify_forced_sound (m+2) m D bound (boolGrid M)
    (admission (m+2) D prune) h_admit hGs hGd hcount hG rfl good
  rw [init_realized (m+2) (m+1) D (boolGrid M) rfl hGd] at hc
  rw [tau_gridOf w ep g hg sw D hd' hS]
  exact hc

end ResistorCertificate

namespace ResistorListBridge
def lookup (L : List Nat) (i : Nat) : Nat := L[i]?.getD 0

theorem multiset_lookup (L : List Nat) (k : Nat) (h : L.length=k) :
    ((Finset.univ : Finset (Fin k)).val.map (fun a : Fin k => lookup L a)) = (L : Multiset Nat) := by
  subst k
  rw [Finset.val_univ_fin]
  change ((List.finRange L.length).map (fun a : Fin L.length => lookup L a) : Multiset Nat) = _
  apply congrArg (fun l : List Nat => (l : Multiset Nat))
  simp only [List.finRange,List.map_ofFn,Function.comp_apply]
  calc
    List.ofFn (fun a : Fin L.length => lookup L a) =
        List.ofFn (fun a : Fin L.length => L[a.val]) := by
      apply congrArg List.ofFn
      funext a
      simp [lookup,List.getElem?_eq_getElem a.isLt]
    _ = L := List.ofFn_getElem
end ResistorListBridge



namespace ResistBits

def packed : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0)+packed bs

theorem packed_lt_pow (l : List Bool) : packed l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b t ih =>
    simp only [packed,List.length_cons,pow_succ']
    cases b <;> simp_all <;> omega

theorem packed_test (l : List Bool) (i : Nat) (hi : i<l.length) :
    (packed l).testBit (l.length-1-i) = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b t ih =>
    cases i with
    | zero =>
      have hu := Nat.testBit_lt_two_pow (packed_lt_pow t)
      cases b <;> simp [packed,Nat.testBit_two_pow_add_eq,hu] <;> rfl
    | succ j =>
      have hj : j<t.length := by simpa using hi
      have ht : t.length-1-j<t.length := by omega
      have hh : (b::t).length-1-(j+1)=t.length-1-j := by simp;omega
      rw [hh]
      cases b
      · simpa [packed] using ih j hj
      · simp only [packed,if_true]
        rw [Nat.testBit_two_pow_add_gt ht]
        exact ih j hj

theorem packed_first_lt (a b : List Bool) (hlen : a.length=b.length)
    (hlt : packed a < packed b) :
    ∃ j, ∃ ha : j<a.length, ∃ hb : j<b.length,
      a[j]=false ∧ b[j]=true ∧
        ∀ i, ∀ hi : i<j, a[i]'(by omega)=b[i]'(by omega) := by
  induction a generalizing b with
  | nil =>
    have hb : b=[] := List.length_eq_zero_iff.mp hlen.symm
    subst b
    exact (Nat.lt_irrefl _ hlt).elim
  | cons u a ih =>
    cases b with
    | nil => simp at hlen
    | cons v b =>
      have hl : a.length=b.length := by simpa using hlen
      have ha := packed_lt_pow a
      have hb := packed_lt_pow b
      cases u <;> cases v <;> simp only [packed, Bool.false_eq_true, if_false, if_true, zero_add] at hlt
      · obtain ⟨j,hja,hjb,hu,hv,he⟩ := ih b hl hlt
        refine ⟨j+1,by simpa using hja,by simpa using hjb,hu,hv,?_⟩
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact he i (by omega)
      · exact ⟨0,by simp,by simp,rfl,rfl,by omega⟩
      · rw [← hl] at hb
        omega
      · rw [hl] at hlt
        have h : packed a < packed b := by omega
        obtain ⟨j,hja,hjb,hu,hv,he⟩ := ih b hl h
        refine ⟨j+1,by simpa using hja,by simpa using hjb,hu,hv,?_⟩
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact he i (by omega)

def swapBits (x a b : Nat) : Nat :=
  if x.testBit a == x.testBit b then x
  else x ^^^ (2^a ^^^ 2^b)

theorem swapBits_test (x a b i : Nat) :
    (swapBits x a b).testBit i =
      if i=a then x.testBit b else if i=b then x.testBit a else x.testBit i := by
  by_cases hab : a=b
  · subst b
    by_cases h : i=a <;> simp [swapBits,h]
  · by_cases ha : i=a
    · subst i
      cases hx : x.testBit a <;> cases hy : x.testBit b <;>
        simp [swapBits,hx,hy,Nat.testBit_two_pow,hab,Ne.symm hab]
    · by_cases hb : i=b
      · subst i
        cases hx : x.testBit a <;> cases hy : x.testBit b <;>
          simp [swapBits,hx,hy,Nat.testBit_two_pow,hab,Ne.symm hab]
      · simp [swapBits,ha,hb]
        split <;> simp [Nat.testBit_two_pow,Ne.symm ha,Ne.symm hb]

end ResistBits




namespace ResistBits
def encode {n : Nat} (f : Fin n → Bool) : Nat := packed (List.ofFn f)

theorem encode_test {n : Nat} (f : Fin n → Bool) (j : Fin n) :
    (encode f).testBit (n-1-j.val) = f j := by
  have H := packed_test (List.ofFn f) j.val (by simpa using j.isLt)
  simpa [encode] using H

theorem encode_high {n : Nat} (f : Fin n → Bool) (k : Nat) (hk : n ≤ k) :
    (encode f).testBit k = false :=
  Nat.testBit_lt_two_pow ((packed_lt_pow (List.ofFn f)).trans_le
    (by rw [List.length_ofFn]; exact Nat.pow_le_pow_right (by decide) hk))

theorem encode_congr {n : Nat} (a b : Fin n → Bool) (h : encode a = encode b) :
    ∀ i, a i = b i := by
  intro i
  rw [← encode_test a i, ← encode_test b i, h]

theorem encode_lt {n : Nat} (a b : Fin n → Bool) (h : encode a < encode b) :
    ∃ i : Fin n, a i = false ∧ b i = true ∧ ∀ j : Fin n, j < i → a j=b j := by
  obtain ⟨j,hja,hjb,hf,ht,he⟩ := packed_first_lt (List.ofFn a) (List.ofFn b) (by simp) h
  let i : Fin n := ⟨j,by simpa using hja⟩
  refine ⟨i, by simpa [i] using hf, by simpa [i] using ht, ?_⟩
  intro k hk
  simpa using he k (show k.val<j from hk)

theorem encode_swap {n : Nat} (f : Fin n → Bool) (a b : Fin n) :
    swapBits (encode f) (n-1-a.val) (n-1-b.val) =
      encode (fun j => f (Equiv.swap a b j)) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [swapBits_test]
  by_cases hk : n ≤ k
  · have hka : k ≠ n-1-a.val := by have := a.isLt; omega
    have hkb : k ≠ n-1-b.val := by have := b.isLt; omega
    simp [hka,hkb,encode_high _ k hk]
  · let j : Fin n := ⟨n-1-k,by omega⟩
    have hj : k=n-1-j.val := by dsimp [j]; omega
    rw [hj,encode_test f a,encode_test f b,encode_test f j,encode_test]
    have ha : n-1-j.val=n-1-a.val ↔ j=a := by
      constructor
      · intro h
        apply Fin.ext
        have := j.isLt
        have := a.isLt
        omega
      · rintro rfl
        rfl
    have hb : n-1-j.val=n-1-b.val ↔ j=b := by
      constructor
      · intro h
        apply Fin.ext
        have := j.isLt
        have := b.isLt
        omega
      · rintro rfl
        rfl
    simp only [ha,hb,Equiv.swap_apply_def]
    split
    · rfl
    · split <;> rfl

end ResistBits



namespace ResistorCertificate
open ResistorRows ResistorDominance ResistBits

def rowCode (n : Nat) (left : Table) (i : Nat) : Nat :=
  packed ((List.range n).map (restore left i))

def rowCodes (n : Nat) (left : Table) : List Nat :=
  (List.range left.length).map (rowCode n left)

def packedCompare (n : Nat) (R : List Nat) (a b : Nat) : Bool :=
  better (R.zipIdx.map fun (ri,i) =>
    (ri, some (swapBits (R[swapNat a b i]?.getD 0) (n-1-a) (n-1-b))))

def packedAdmissible (n : Nat) (D : Nat → Nat) (left : Table) : Bool :=
  let R := rowCodes n left
  (List.range (min left.length n)).all fun a =>
    (span (min left.length n) a).all fun b =>
      !(D a == D b && packedCompare n R a b)

theorem rowCode_tab {n s : Nat} (G : Nat → Nat → Bool)
    (sym : ∀ a b, G a b=G b a)
    (diag : ∀ a : Fin n, G a a=false)
    (i : Fin n) (hi : i.val < s) :
    rowCode n ((tab n G).take s) i = encode (fun j : Fin n => G i j) := by
  unfold rowCode encode
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hk
    have hj' : j < n := by simpa using hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact restore_take G i ⟨j,hj'⟩ sym diag (lt_of_le_of_lt (min_le_left _ _) hi)

theorem packed_compare_sound {n s : Nat} (hs : s ≤ n) (M : Grid n)
    (G : Nat → Nat → Bool) (sym : ∀ a b, G a b=G b a)
    (diag : ∀ a : Fin n, G a a=false)
    (rel : ∀ a b : Fin n, M a b=bit (G a b))
    (a b : Fin n) (ha : a.val < s) (hb : b.val < s)
    (h : packedCompare n (rowCodes n ((tab n G).take s)) a b = true) :
    key M < key (reorder M (Equiv.swap a b)) := by
  let R := rowCodes n ((tab n G).take s)
  let e := Equiv.swap a b
  let X := R.zipIdx.map fun (ri,i) =>
    (ri,some (swapBits (R[swapNat a b i]?.getD 0) (n-1-a.val) (n-1-b.val)))
  have hR : R.length=s := by simp [R,rowCodes,tab,Nat.min_eq_left hs]
  have hX : X.length=s := by simp [X,hR]
  let F : Nat → Nat := fun i => if hi : i<n then encode (fun j : Fin n => G (e ⟨i,hi⟩) (e j)) else 0
  have rawEq : ∀ i (hR' : i<R.length) (hn : i<n), R[i] = encode (fun j : Fin n => G i j) := by
    intro i hi hn
    change (rowCodes n ((tab n G).take s))[i] = _
    simp only [rowCodes,List.getElem_map,List.getElem_range]
    exact rowCode_tab G sym diag ⟨i,hn⟩ (hi.trans_eq hR)
  have firstEq : ∀ i (hi : i<X.length) (hn : i<n), X[i].1 = encode (fun j : Fin n => G i j) := by
    intro i hi hn
    simp only [X,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    exact rawEq i (by omega) hn
  have secondEq : ∀ i, ∀ hi : i<X.length, ∀ v, X[i].2 = some v → F i = v := by
    intro i hi v hv
    have hn : i<n := by omega
    let I : Fin n := ⟨i,hn⟩
    have hiSwap : (e I).val<s := by
      simp only [e,Equiv.swap_apply_def]
      split
      · exact hb
      · split
        · exact ha
        · exact (show i<s by omega)
    have hiR : (e I).val<R.length := by omega
    have hh : swapNat a b i = (e I).val := swapNat_eq a b I
    simp only [X,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,hh,List.getElem?_eq_getElem hiR,
      Option.getD_some,Option.some.injEq] at hv
    rw [rawEq _ hiR (e I).isLt,encode_swap] at hv
    simpa [F,hn,e,I] using hv
  obtain ⟨j,hj,hlt,he⟩ := better_sound X F secondEq h
  have hjn : j<n := by omega
  let J : Fin n := ⟨j,hjn⟩
  change Pi.Lex (· < ·) (· < ·) (fun i => toLex (M i))
    (fun i => toLex (reorder M e i))
  refine ⟨J, ?_, ?_⟩
  · intro i hi
    change M i = reorder M e i
    funext k
    simp only [reorder,rel]
    have eq := he i.val (show i.val<j from hi)
    have hiX : i.val < X.length := (show i.val<j from hi).trans hj
    rw [firstEq _ hiX i.isLt] at eq
    have heq : encode (fun k : Fin n => G i k) = encode (fun k : Fin n => G (e i) (e k)) := by
      simpa [F,i.isLt] using eq
    rw [encode_congr _ _ heq k]
  · have hl : encode (fun k : Fin n => G J k) <
        encode (fun k : Fin n => G (e J) (e k)) := by
      rw [firstEq _ hj hjn] at hlt
      simpa [F,hjn,J] using hlt
    obtain ⟨k,hfk,htk,heq⟩ := encode_lt _ _ hl
    change Pi.Lex (· < ·) (· < ·) (M J) (reorder M e J)
    refine ⟨k, ?_, ?_⟩
    · intro q hq
      simp only [reorder,rel,heq q hq]
    · simp [reorder,rel,bit,hfk,htk]

theorem packed_admits {n : Nat} (M : Grid n) (D : Nat → Nat)
    (G : Nat → Nat → Bool) (sym : ∀ a b, G a b=G b a)
    (diag : ∀ a : Fin n, G a a=false)
    (rel : ∀ a b : Fin n, M a b=bit (G a b))
    (hmax : ∀ q : Equiv.Perm (Fin n), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M) :
    ∀ s ≤ n, packedAdmissible n D ((tab n G).take s)=true := by
  intro s hs
  simp only [packedAdmissible,List.all_eq_true,List.mem_range,Bool.not_eq_true',Bool.and_eq_false_iff,
    List.length_take,tab,List.length_map,List.length_range,min_eq_left hs]
  intro a ha b hb
  have hh : a < b ∧ b < s := by
    simp only [span,List.mem_range'_1] at hb
    omega
  let A : Fin n := ⟨a,by omega⟩
  let B : Fin n := ⟨b,by omega⟩
  by_cases he : D a=D b
  · right
    by_contra h
    have ht : packedCompare n (rowCodes n ((tab n G).take s)) A B=true := by simpa [tab] using h
    have H := packed_compare_sound hs M G sym diag rel A B ha hh.2 ht
    apply (not_lt_of_ge (hmax (Equiv.swap A B) _)) H
    intro x
    by_cases ax : x=A
    · subst x
      simpa [A,B] using he.symm
    · by_cases bx : x=B
      · subst x
        simpa [A,B] using he
      · rw [Equiv.swap_apply_of_ne_of_ne ax bx]
  · left
    simp [he]
end ResistorCertificate


namespace ResistBits

theorem packed_inj (a b : List Bool) (hlen : a.length=b.length)
    (hs : packed a=packed b) : a=b := by
  apply List.ext_getElem hlen
  intro i ha hb
  rw [← packed_test a i ha,← packed_test b i hb,hs,hlen]

def token (c : Nat) (bits : List Bool) : Nat := c*2^bits.length+packed bits

theorem token_inj (a b : Nat) (u v : List Bool) (h : u.length=v.length)
    (he : token a u=token b v) : a=b ∧ u=v := by
  rw [token,token,h] at he
  have hu : packed u<2^v.length := by simpa [h] using packed_lt_pow u
  have hv : packed v<2^v.length := packed_lt_pow v
  have hm : packed u=packed v := by
    have hh := congrArg (fun t : Nat => t % 2^v.length) he
    simp [Nat.add_mod,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at hh
    exact hh
  have ha : a * 2 ^ v.length = b * 2 ^ v.length := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity) ha,packed_inj u v h hm⟩

end ResistBits


namespace ResistorTokenGen
abbrev Key := Nat

def gen (key : Nat → Key) (ok : Nat → Bool → Bool) : List Nat → List Key → Nat → List (List Nat)
  | [],_,k => if k=0 then [[]] else []
  | x::xs,banned,k =>
    if k=0 then
      if (x::xs).all (fun v => ok v false) then [[]] else []
    else if xs.length+1<k then [] else
    (if ok x false then gen key ok xs (key x::banned) k else []) ++
      (if banned.contains (key x) || !ok x true then [] else
        (gen key ok xs banned (k-1)).map (x::·))

theorem mem_gen (key : Nat → Key) (ok : Nat → Bool → Bool) (keep : Nat → Bool)
    (xs : List Nat) (banned : List Key)
    (hb : ∀ x ∈ xs, keep x = true → key x ∉ banned)
    (hc : xs.Pairwise (fun x y => key x = key y → keep y = true → keep x = true))
    (hm : ∀ x ∈ xs, ok x (keep x) = true) :
    xs.filter keep ∈ gen key ok xs banned (xs.filter keep).length := by
  induction xs generalizing banned with
  | nil => simp [gen]
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp hc
    have hb' : ∀ y ∈ xs, keep y = true → key y ∉ banned :=
      fun y hy hk => hb y (List.mem_cons_of_mem x hy) hk
    have hm' : ∀ y ∈ xs, ok y (keep y) = true :=
      fun y hy => hm y (List.mem_cons_of_mem x hy)
    have hxok := hm x (by simp)
    cases hx : keep x with
    | true =>
      simp only [List.filter_cons, hx, if_true, List.length_cons, gen, Nat.add_one_ne_zero, if_false]
      have hn := List.length_filter_le keep xs
      rw [if_neg (by omega)]
      have hc' : banned.contains (key x)=false := by simpa using hb x (by simp) hx
      rw [hx] at hxok
      simp only [hc',hxok,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
        ⟨xs.filter keep, by simpa using ih banned hb' hh.2 hm',rfl⟩))
    | false =>
      simp only [List.filter_cons, hx, Bool.false_eq_true, if_false, gen]
      split
      · rename_i hzero
        have hnil := List.length_eq_zero_iff.mp hzero
        have hn : ∀ y ∈ x::xs, keep y = false := by
          intro y hy
          cases hyk : keep y
          · rfl
          · have hmem : y ∈ (x::xs).filter keep := List.mem_filter.mpr ⟨hy,hyk⟩
            simp [hnil,hx] at hmem
        have hok : (x::xs).all (fun v => ok v false)=true :=
          List.all_eq_true.mpr (fun y hy => by simpa [hn y hy] using hm y hy)
        simp [hnil,hok]
      · have hn := List.length_filter_le keep xs
        rw [if_neg (by omega)]
        apply List.mem_append.mpr
        left
        rw [hx] at hxok
        rw [if_pos hxok]
        apply ih _ _ hh.2 hm'
        intro y hy hyk hmem
        rcases List.mem_cons.mp hmem with heq|hin
        · have absurdEq := hh.1 y hy heq.symm hyk
          simp [hx] at absurdEq
        · exact hb' y hy hyk hin

end ResistorTokenGen
namespace ResistorRows
def tokenKey (D : Nat → Nat) (left : Table) (v : Nat) : Nat :=
  ResistBits.token (D v) (left.map fun r => r.contains v)
def choicesToken (n : Nat) (D : Nat → Nat) (left : Table) : List Row :=
  if incoming left left.length ≤ D left.length then
    ResistorTokenGen.gen (tokenKey D left) (feas n D left) (span n left.length) []
      (D left.length - incoming left left.length)
  else []

theorem up_mem_token (n : Nat) (D : Nat → Nat) (G : Nat → Nat → Bool) (i : Fin n)
    (deg : (up n G i).length + incoming ((tab n G).take i) i = D i)
    (hc : canonical n D ((tab n G).take i) (up n G i) = true)
    (hv : viable n D ((tab n G).take i ++ [up n G i])=true) :
    up n G i ∈ choicesToken n D ((tab n G).take i) := by
  let left := (tab n G).take i
  have hl : left.length = i.val := by simp [left, tab]
  change (up n G i).length + incoming left i.val = D i.val at deg
  unfold choicesToken
  change _ ∈ (if incoming left left.length ≤ D left.length then _ else [])
  rw [hl,if_pos (by omega)]
  have hs : D i.val - incoming left i.val = (up n G i).length := by omega
  rw [hs]
  apply ResistorTokenGen.mem_gen
  · simp
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab he hk
    have H : (span n i.val)[a] < (span n i.val)[b] := by simp [span]; omega
    have hh : D (span n i.val)[a] = D (span n i.val)[b] ∧
      left.map (fun r => r.contains (span n i.val)[a]) =
      left.map (fun r => r.contains (span n i.val)[b]) :=
      ResistBits.token_inj _ _ _ _ (by simp) he
    have he₁ := hh.1
    have he₂ : same left (span n i.val)[a] (span n i.val)[b] = true := by
      have h : left.map (fun r => r.contains (span n i.val)[a]) =
          left.map (fun r => r.contains (span n i.val)[b]) := hh.2
      simp only [same, List.all_eq_true, beq_iff_eq]
      exact List.map_inj_left.mp h
    have hiA : (span n i.val)[a] ∈ span n i.val := List.getElem_mem _
    have hiB : (span n i.val)[b] ∈ span n i.val := List.getElem_mem _
    change canonical n D left (up n G i) = true at hc
    simp only [canonical, hl, List.all_eq_true] at hc
    have hit : (span n i.val)[b] ∈ up n G i := List.mem_filter.mpr ⟨hiB,hk⟩
    have H' := hc _ hit _ hiA
    simp [H,he₁,he₂] at H'
    exact (List.mem_filter.mp H').2
  · intro v hm
    have hvi := feas_of_viable n D left (up n G i) hv v (by simpa [hl] using hm)
    have he : (up n G i).contains v = G i v := by
      cases hh : G i v <;> simp [up,List.contains_iff_mem,hm,hh]
    rw [he] at hvi
    exact hvi


end ResistorRows


namespace ResistorShared
open ResistorRows Matrix
def verifyToken (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) :
    Nat → Table → Triangle → Int → Bool
  | 0,_,_,prev => decide (prev ≤ bound)
  | fuel+1,left,A,prev =>
    if fuel=2 ∧ left.isEmpty=false then finish3 D bound left A prev else
    (choicesToken n D left).all fun e =>
      let next := left ++ [e]
      if !allowBranch next then true else
      if left.isEmpty then verifyToken n D bound allowBranch fuel next A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p = 0 then (col.all (· == 0)) && decide (0 ≤ bound)
          else if prev = 0 then false else
            match update p prev col B with
            | none => false
            | some C => verifyToken n D bound allowBranch fuel next C p
        | _ => false


theorem verify_token_sound (n : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (allowBranch : Table → Bool) (admitted : ∀ s ≤ n, allowBranch ((tab n G).take s) = true)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (orig : Int) (m s : Nat) (A : Triangle) (d : Int)
    (hs : 0<s) (hn : s+(m+1)=n) (hA : A.length=m+1)
    (shape : Shaped A) (hd : d ≠ 0)
    (inv : (mat G s d A (m+1)).det = d^m*orig)
    (good : verifyToken n D bound allowBranch (m+1) ((tab n G).take s) A d = true) :
    orig ≤ bound := by
  induction m generalizing s A d with
  | zero | succ m ih =>
    all_goals
      let left := (tab n G).take s
      have hleft : left.length=s := by simp [left,tab,Nat.min_eq_left (by omega : s≤n)]
      have hsN : s<n := by omega
      let i : Fin n := ⟨s,hsN⟩
      let e := up n G s
      have drow : (up n G i).length + incoming ((tab n G).take i) i = D i :=
        (counts_match_degree n G i sg (diag s hsN)).trans (deg s hsN)
      have hnext : left++[e]=(tab n G).take (s+1) := by
        rw [List.take_succ_eq_append_getElem (l := tab n G) (by simpa [tab] using hsN)]
        simp [left,e,tab]
      have hv : viable n D (left++[e]) = true :=
        hnext ▸ viable_tab n (s+1) D G (by omega) sg deg diag
      have high : e ∈ choicesToken n D left :=
        up_mem_token n D G i drow (canonical_tab n D G i (canon i)) hv
      have hAdmit : allowBranch (left++[e]) = true := hnext ▸ admitted (s+1) (by omega)
      have hne : left.isEmpty = false := by
        cases hh : left <;> simp_all [hs.ne']
      rw [verifyToken] at good
      split at good
      · rename_i hstop
        first
        | omega
        | have hN : n=s+3 := by omega
          have H : (mat G s d A 3).det = d^2*orig := by
            rw [hstop.1] at inv
            exact inv
          rw [hN] at diag deg good
          exact finish3_sound s D bound G sg diag deg A d orig hd H good
      simp only [List.all_eq_true] at good
      have hh := good e high
      simp only [left] at hv hAdmit hne hleft
      simp only [hAdmit, Bool.not_true, Bool.false_eq_true, if_false, hne, hleft] at hh
      clear good
      cases A with
      | nil => simp at hA
      | cons r B =>
        cases r with
        | nil => simp at hh
        | cons p raw =>
          simp only [List.length_cons,Nat.add_right_cancel_iff] at hA
          have hshape := head_shape p raw B shape
          have hr := hshape.1.trans hA
          let col := correct s d e raw
          have hmatch : ∀ j<B.length, e.contains (s+1+j)=G s (s+1+j) := by
            intro j hj
            have hspan : s+1+j ∈ span n s := by
              simp only [span,List.mem_range'_1]
              omega
            simp [e,up,hspan]
          simp only [] at hh
          by_cases hp : p=0
          · subst p
            simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
            rw [stop_zero G sg s _ d orig e raw B hA hr (diag s hsN)
              (fun j hj => hmatch j (by omega)) hd hh.1 inv]
            exact hh.2
          · simp only [if_neg hp,if_neg hd] at hh
            cases hu : update p d col B with
            | none => 
              have hu' : update p d (correct s d e raw) B = none := hu
              simp [hu'] at hh
            | some C =>
              have hu' : update p d (correct s d e raw) B = some C := hu
              simp only [hu'] at hh
              have hc := update_lengths p d col B C hu
              first
              | have hB : B=[] := List.length_eq_zero_iff.mp hA
                have hraw : raw=[] := List.length_eq_zero_iff.mp hr
                subst raw
                subst B
                simp only [verifyToken,decide_eq_true_eq] at hh
                have hpOrig := stop_last G s p d orig (diag s hsN) (by simpa using inv)
                simpa [hpOrig] using hh
              | rw [hnext] at hh
                apply ih (s+1) C p (by omega) (by omega) (by omega)
                  (update_shaped p d col B C hu) hp _ hh
                have H := step_invariant G sg s _ p d orig e raw B C hA shape (by omega)
                  (diag s hsN) (fun j hj => hmatch j (by omega)) hp hd hu inv
                simpa using H


def certifyToken (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) : Bool :=
  verifyToken n D bound allowBranch n [] (init n D) 1

theorem certify_token_sound (n m : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (allowBranch : Table → Bool) (admitted : ∀ s ≤ n, allowBranch ((tab n G).take s) = true)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (hn : n=m+2) (good : certifyToken n D bound allowBranch = true) :
    (mat G 1 1 (init n D) (m+1)).det ≤ bound := by
  let i : Fin n := ⟨0,by omega⟩
  have drow := (counts_match_degree n G i sg (diag 0 (by omega))).trans (deg 0 (by omega))
  let e := up n G 0
  have hnxt : [e]=(tab n G).take 1 := by
    rw [show 1=0+1 by rfl, List.take_succ_eq_append_getElem (by simp [tab, hn])]
    simp [tab,e]
  have hv : viable n D [e] = true := hnxt ▸ viable_tab n 1 D G (by omega) sg deg diag
  have hv₀ : viable n D ((tab n G).take i ++ [up n G i])=true := hv
  have he := up_mem_token n D G i drow (canonical_tab n D G i (canon i)) hv₀
  have he' : e ∈ choicesToken n D [] := he
  unfold certifyToken at good
  rw [hn] at good
  rw [verifyToken] at good
  simp only [List.isEmpty_nil,Bool.true_eq_false,and_false,if_false,List.all_eq_true] at good
  have hh := good e (by simpa [hn] using he')
  simp only [List.nil_append,List.isEmpty_nil,hv, Bool.not_true, Bool.false_eq_true,
    if_false, if_true] at hh
  rw [← hn] at hh
  rw [hnxt] at hh
  have ha' := admitted 1 (by omega)
  simp only [ha',Bool.not_true,Bool.false_eq_true,if_false] at hh
  exact verify_token_sound n D bound G allowBranch admitted sg diag deg canon _ m 1 (init n D) 1 (by omega) (by omega)
    (by rw [init_length]; omega) (init_shaped n D) (by decide) (by simp) hh



end ResistorShared


namespace ResistorCertificate
open ResistorRows

def depthCheck (n : Nat) (D : Nat → Nat) (d : Nat) (left : Table) : Bool :=
  if left.length = d then packedAdmissible n D left else true

theorem depthCheck_sound {n : Nat} (M : Grid n) (D : Nat → Nat) (d : Nat)
    (G : Nat → Nat → Bool) (sym : ∀ a b, G a b=G b a)
    (diag : ∀ a : Fin n, G a a=false)
    (rel : ∀ a b : Fin n, M a b=bit (G a b))
    (hmax : ∀ q : Equiv.Perm (Fin n), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M) :
    ∀ s ≤ n, depthCheck n D d ((tab n G).take s)=true := by
  intro s hs
  simp [depthCheck,packed_admits M D G sym diag rel hmax s hs]

end ResistorCertificate



namespace ResistorRows

def keyCode (k : ResistorForced.Key) : Nat := ResistBits.token k.1 k.2

theorem tokenKey_match (D : Nat → Nat) (left : Table) (v : Nat) :
    tokenKey D left v = keyCode (key D left v) := rfl

theorem token_mem (D : Nat → Nat) (left : Table) (v : Nat) (ban : List ResistorForced.Key)
    (hs : ∀ k ∈ ban, k.2.length = left.length) :
    tokenKey D left v ∈ ban.map keyCode ↔ key D left v ∈ ban := by
  constructor
  · rw [List.mem_map]
    rintro ⟨k,hk,he⟩
    rw [tokenKey_match] at he
    have hh : k.2.length = (key D left v).2.length := by simpa [key] using hs k hk
    obtain ⟨h₁,h₂⟩ := ResistBits.token_inj _ _ _ _ hh he
    have hKey : k = key D left v := Prod.ext h₁ h₂
    exact hKey ▸ hk
  · intro hh
    exact List.mem_map.mpr ⟨key D left v,hh,(tokenKey_match D left v).symm⟩

theorem tokenGen_eq (n : Nat) (D : Nat → Nat) (left : Table) (xs : List Nat)
    (ban : List ResistorForced.Key) (r : Nat)
    (hs : ∀ k ∈ ban, k.2.length = left.length) :
    ResistorTokenGen.gen (tokenKey D left) (feas n D left) xs (ban.map keyCode) r =
      ResistorForced.gen (key D left) (feas n D left) xs ban r := by
  induction xs generalizing ban r with
  | nil => rfl
  | cons x xs ih =>
    simp only [ResistorTokenGen.gen,ResistorForced.gen]
    split
    · rfl
    · split
      · rfl
      · have hBan : (ban.map keyCode).contains (tokenKey D left x) =
            ban.contains (key D left x) := by
          simp [token_mem D left x ban hs]
        have hs' : ∀ k ∈ key D left x :: ban, k.2.length = left.length := by
          intro k hk
          rcases List.mem_cons.mp hk with he|hm
          · subst k
            simp [key]
          · exact hs k hm
        rw [hBan,tokenKey_match D left x,← List.map_cons]
        rw [ih _ r hs',ih _ (r-1) hs]

theorem choices_token_eq (n : Nat) (D : Nat → Nat) (left : Table) :
    choicesToken n D left=choicesForced n D left := by
  simp only [choicesToken,choicesForced]
  split
  · exact tokenGen_eq n D left _ [] _ (by simp)
  · rfl

end ResistorRows

namespace ResistorShared
open ResistorRows

theorem verify_token_eq (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool)
    (fuel : Nat) (left : Table) (A : Triangle) (d : Int) :
    verifyToken n D bound allowBranch fuel left A d =
      verifyForced n D bound allowBranch fuel left A d := by
  induction fuel generalizing left A d with
  | zero => rfl
  | succ f ih =>
    simp only [verifyToken,verifyForced,choices_token_eq]
    split
    · rfl
    · congr 1
      funext e
      split
      · rfl
      · split
        · exact ih _ _ _
        · cases A with
          | nil => rfl
          | cons row rest =>
            cases row with
            | nil => rfl
            | cons p raw =>
              dsimp only
              split
              · rfl
              · split
                · rfl
                · split
                  · rfl
                  · exact ih _ _ _

theorem certify_token_eq (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) :
    certifyToken n D bound allowBranch = certifyForced n D bound allowBranch :=
  verify_token_eq n D bound allowBranch n [] (init n D) 1

end ResistorShared



namespace ResistorCertificate
open ResistorRows Matrix ResistorShared
variable {V : Type*} [Fintype V] [DecidableEq V]
def admissionDepth (n : Nat) (D : Nat → Nat) (d : Nat) : Table → Bool :=
  if d=0 then fun _ => true else depthCheck n D d
theorem bound_of_depth_certificate (m : Nat) (D : Nat → Nat) (bound : Int)
    (w : V → V → Nat) (A : Finset V) (g : V) (hg : g ∈ A) (sw : A340708F.Symm w)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1)
    (hd : (Finset.univ.val.map (fun a : Fin (m+2) => D a)) = A.val.map (A340708F.deg w A))
    (depth : Nat)
    (good : certifyForced (m+2) D bound (admissionDepth (m+2) D depth) = true) :
    A340708F.tau w A g ≤ bound := by
  obtain ⟨e,he⟩ := relabel_on_finset A (fun a : Fin (m+2) => D a) (A340708F.deg w A) hd
  obtain ⟨p,hp,hmax,hlex⟩ := choose_canonical_max (gridOf w e) (fun a => D a)
  let ep := p.trans e
  let M := gridOf w ep
  have hd' : ∀ a : Fin (m+2), A340708F.deg w A (ep a) = D a :=
    fun a => (he (p a)).trans (hp a)
  have hm : ∀ a b, M a b ≤ 1 := by
    intro a b
    by_cases h : a=b
    · simp [M,gridOf,h]
    · have hn : (ep a).val ≠ (ep b).val := fun h' => h (ep.injective (Subtype.ext h'))
      simpa [M,gridOf,h] using hS (ep a).val (ep a).prop (ep b).val (ep b).prop hn
  have hsM : ∀ a b, M a b = M b a := by
    intro a b
    simp [M,gridOf,eq_comm,sw (ep a).val (ep b).val]
  have hdM : ∀ a, M a a = 0 := by simp [M,gridOf]
  have hM : reorder (gridOf w e) p = M := by
    funext a b
    by_cases h : a=b
    · subst b
      simp [M,ep,reorder,gridOf]
    · have hp' : p a ≠ p b := fun x => h (p.injective x)
      simp [M,ep,reorder,gridOf,h,hp']
  rw [hM] at hlex
  have hloc : ∀ q : Equiv.Perm (Fin (m+2)), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M := by
    intro q hq
    rw [← hM]
    exact hmax (q.trans p) (fun a => (hp (q a)).trans (hq a))
  have hG := boolGrid_canon M D hm hlex
  have hcount := boolGrid_degree M D hm (fun a => (gridOf_degree w ep a).trans (hd' a))
  have hGs := boolGrid_symm M hsM
  have hGd := boolGrid_diag M hdM
  have h_admit : ∀ s ≤ m+2, admissionDepth (m+2) D depth ((tab (m+2) (boolGrid M)).take s) = true := by
    intro x hx
    by_cases h0 : depth=0
    · simp [admissionDepth,h0]
    · simp only [admissionDepth,h0,if_false]
      exact depthCheck_sound M D depth (boolGrid M) hGs (fun a => hGd a a.isLt)
        (fun a b => (boolGrid_cast M hm a b).symm) hloc x hx
  have hc := certify_forced_sound (m+2) m D bound (boolGrid M)
    (admissionDepth (m+2) D depth) h_admit hGs hGd hcount hG rfl good
  rw [init_realized (m+2) (m+1) D (boolGrid M) rfl hGd] at hc
  rw [tau_gridOf w ep g hg sw D hd' hS]
  exact hc

end ResistorCertificate

namespace BlockMax
open ResistorCertificate

def initial (b n : Nat) (h : b ≤ n) : Fin b ≃ {i : Fin n // i.val < b} where
  toFun := fun i => ⟨i.castLE h,i.isLt⟩
  invFun := fun i => ⟨i.val.val,i.prop⟩
  left_inv := by intro i; rfl
  right_inv := by intro i; rfl

theorem maxFirst {n b : Nat} (hb : 0<b) (hbn : b≤n)
    (M : Grid n) (D : Fin n → Nat)
    (diag : ∀ i, M i i=0) (binary : ∀ i j, M i j ≤ 1)
    (same : ∀ i : Fin n, i.val<b → D i=D ⟨0,hb.trans_le hbn⟩)
    (maximal : ∀ q : Equiv.Perm (Fin n), (∀ i, D (q i)=D i) → key (reorder M q) ≤ key M)
    (v : Fin b) :
    ((Finset.univ : Finset (Fin b)).filter (fun j => M (v.castLE hbn) (j.castLE hbn)=1)).card ≤
    ((Finset.univ : Finset (Fin b)).filter (fun j => M ⟨0,hb.trans_le hbn⟩ (j.castLE hbn)=1)).card := by
  classical
  let r : Fin n := ⟨0,hb.trans_le hbn⟩
  let S (a : Fin n) := (Finset.univ : Finset (Fin b)).filter (fun j => M a (j.castLE hbn)=1)
  let k := (S (v.castLE hbn)).card
  let T := S (v.castLE hbn)
  change k ≤ (S r).card
  by_contra! hk
  have hvT : v ∉ T := by simp [T,S,diag]
  have hkb : k+1≤b := by
    have hcard := Finset.card_le_card (show insert v T ⊆ (Finset.univ : Finset (Fin b)) from Finset.subset_univ _)
    simpa [Finset.card_insert_of_notMem hvT,k,T] using hcard
  let f : Fin (k+1) → Fin b := fun i => i.castLE hkb
  let g : Fin (k+1) → Fin b := Fin.cases v (T.orderEmbOfFin rfl)
  have Hg : ∀ j : Fin k, g j.succ ∈ T := by
    intro j
    exact T.orderEmbOfFin_mem rfl j
  have hg : Function.Injective g := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        have H : v = g j.succ := hij
        exact (hvT (H.symm ▸ Hg j)).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have H : g i.succ = v := hij
        exact (hvT (H ▸ Hg i)).elim
      | succ j =>
        congr 1
        exact (T.orderEmbOfFin rfl).injective hij
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g (Fin.castLE_injective hkb) hg
  let e := initial b n hbn
  let q := p.extendDomain e
  have act (i : Fin (k+1)) : q ((f i).castLE hbn) = (g i).castLE hbn := by
    change q (e (f i)).val = (e (g i)).val
    exact (p.extendDomain_apply_image e (f i)).trans (congrArg (fun u : Fin b => (e u).val) (hp i))
  have qroot : q r = v.castLE hbn := act 0
  have qD (i : Fin n) : D (q i)=D i := by
    by_cases h : i.val<b
    · have hq : (q i).val<b := by
        rw [Equiv.Perm.extendDomain_apply_subtype p e h]
        exact (e _).prop
      exact (same _ hq).trans (same _ h).symm
    · rw [Equiv.Perm.extendDomain_apply_not_subtype p e h]
  have grow (i : Fin n) (hi : 0 < i.val) (hik : i.val≤k) : reorder M q r i = 1 := by
    let j : Fin k := ⟨i.val-1,by omega⟩
    have hj : (f j.succ).castLE hbn = i := Fin.ext (by dsimp [f,j]; omega)
    have H := (Finset.mem_filter.mp (Hg j)).2
    simpa only [reorder,qroot,←hj,act] using H
  have ex : ∃ i : Fin n, 0 < i.val ∧ i.val≤k ∧ M r i=0 := by
    by_contra! hh
    let z : Fin k → Fin b := fun j => f j.succ
    have zz (j : Fin k) : z j ∈ S r := by
      have hv := hh ((z j).castLE hbn) (by simp [z,f]) (by have := j.isLt; simp [z,f])
      have hbin := binary r ((z j).castLE hbn)
      have : M r ((z j).castLE hbn)=1 := by omega
      simp [S,this]
    let inj : Fin k → (S r : Type) := fun j => ⟨z j,zz j⟩
    have hinj : Function.Injective inj := by
      intro a b hh
      have hval := congrArg (fun x : (S r : Type) => x.val.val) hh
      apply Fin.ext
      change a.val+1=b.val+1 at hval
      omega
    have H := Fintype.card_le_of_injective inj hinj
    exact (not_le_of_gt hk) (by simpa using H)
  let J := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < i.val ∧ i.val≤k ∧ M r i=0)
  obtain ⟨i,hi⟩ := ex
  have hJ : J.Nonempty := ⟨i,by simpa [J] using hi⟩
  let j := J.min' hJ
  have hj := (Finset.mem_filter.mp (J.min'_mem hJ)).2
  have hj' : 0 < j.val ∧ j.val≤k ∧ M r j=0 := hj
  have hrow : Pi.Lex (· < ·) (· < ·) (M r) (reorder M q r) := by
    refine ⟨j,?_ ,?_⟩
    · intro x hx
      by_cases hxr : x=r
      · simp [hxr,diag,reorder]
      · have hx0 : 0 < x.val := by
          by_contra! H
          exact hxr (Fin.ext (by dsimp [r]; omega))
        have hxk : x.val≤k := by exact (show x.val ≤ j.val from hx.le).trans hj'.2.1
        have hn : M r x ≠ 0 := by
          intro he
          exact (not_le_of_gt hx) (J.min'_le x (by simp [J,hx0,hxk,he]))
        have hbin := binary r x
        have he : M r x=1 := by omega
        rw [he,grow x hx0 hxk]
    · rw [hj'.2.2,grow j hj'.1 hj'.2.1]
      exact Nat.zero_lt_one
  have hl : key M < key (reorder M q) := by
    change Pi.Lex (· < ·) (· < ·) (fun a => toLex (M a)) (fun a => toLex (reorder M q a))
    exact ⟨r,fun x hx => False.elim (Nat.not_lt_zero _ hx), hrow⟩
  exact (not_lt_of_ge (maximal q qD)) hl
end BlockMax

namespace BlockMax
open ResistorCertificate ResistorRows

def known (left : Table) (a b : Nat) : Bool :=
  min a b < left.length && restore left a b

def seen (b : Nat) (left : Table) (v : Nat) : Nat :=
  ((List.finRange b).filter (fun j : Fin b => known left v j.val)).length

def allows (b : Nat) (left : Table) : Bool :=
  if left.isEmpty then true else
    (List.finRange b).all (fun v => seen b left v ≤ seen b left 0)

theorem countFin (b : Nat) (p : Fin b → Bool) :
    ((List.finRange b).filter p).length =
    ((Finset.univ : Finset (Fin b)).filter (fun j => p j=true)).card := by
  have h : (List.finRange b).toFinset = (Finset.univ : Finset (Fin b)) := by
    ext j
    simp
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange b).filter p), List.toFinset_filter, h]

theorem allows_sound {n b : Nat} (hb : 0 < b) (hbn : b ≤ n)
    (M : Grid n) (D : Fin n → Nat)
    (G : Nat → Nat → Bool) (sym : ∀ a b, G a b = G b a)
    (diag : ∀ a : Fin n, G a a = false)
    (rel : ∀ a b : Fin n, M a b = bit (G a b))
    (same : ∀ i : Fin n, i.val < b → D i = D ⟨0,hb.trans_le hbn⟩)
    (maximal : ∀ q : Equiv.Perm (Fin n), (∀ i, D (q i)=D i) → key (reorder M q) ≤ key M)
    (s : Nat) (hs : s≤n) :
    allows b ((tab n G).take s)=true := by
  unfold allows
  split
  · rfl
  rename_i hne
  let left := (tab n G).take s
  have hlen : left.length=s := by simp [left,tab,Nat.min_eq_left hs]
  have hsPos : 0<s := by
    by_contra! H
    have h0 : s=0 := by omega
    simp [h0] at hne
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro v hv
  let r : Fin n := ⟨0,hb.trans_le hbn⟩
  have rootKnown (u : Fin b) : known left 0 u = G r (u.castLE hbn) := by
    have hh : min r.val (u.castLE hbn).val < s := by simpa [r] using hsPos
    simpa [known, left, r, Nat.zero_min, hlen, hsPos] using restore_take G r (u.castLE hbn) sym diag hh
  have knownImp (w u : Fin b) : known left w u = true → M (w.castLE hbn) (u.castLE hbn) = 1 := by
    intro ok
    have H : min w.val u.val < s ∧ restore left w u = true := by
      simpa [known, hlen] using ok
    have E := restore_take G (w.castLE hbn) (u.castLE hbn) sym diag H.1
    have E' : G (w.castLE hbn) (u.castLE hbn) = true := E.symm.trans H.2
    rw [rel]
    change bit (G w.val u.val) = 1
    have E'' : G w.val u.val = true := E'
    simp [bit,E'']
  have eqRoot (u : Fin b) : known left 0 u = true ↔ M r (u.castLE hbn) = 1 := by
    rw [rootKnown, rel]
    cases G r (u.castLE hbn) <;> simp [bit]
  change seen b left v ≤ seen b left 0
  unfold seen
  rw [countFin, countFin]
  have hR : ((Finset.univ : Finset (Fin b)).filter (fun u : Fin b => known left 0 u.val = true)) =
      Finset.univ.filter (fun u : Fin b => M r (u.castLE hbn)=1) := by
    ext u
    simp [eqRoot]
  rw [hR]
  apply le_trans _ (maxFirst hb hbn M D (fun i => by simp [rel,diag,bit])
    (fun a b => by rw [rel]; cases G a b <;> simp [bit]) same maximal v)
  apply Finset.card_le_card
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, knownImp v u (Finset.mem_filter.mp hu).2⟩
end BlockMax


namespace BlockMax
open ResistorCertificate ResistorRows

def guard (n : Nat) (D : Nat → Nat) (left : Table) : Bool :=
  if 5 ≤ n ∧ left.length = 3 ∧ ((List.finRange 5).all (fun i => D i == D 0)) = true then
    allows 5 left
  else true

theorem guard_sound {n : Nat} (M : Grid n) (D : Nat → Nat)
    (G : Nat → Nat → Bool) (sym : ∀ a b, G a b=G b a)
    (diag : ∀ a : Fin n, G a a=false)
    (rel : ∀ a b : Fin n, M a b=bit (G a b))
    (maximal : ∀ q : Equiv.Perm (Fin n), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M)
    (s : Nat) (hs : s ≤ n) :
    guard n D ((tab n G).take s) = true := by
  unfold guard
  split
  · rename_i use
    apply allows_sound (by decide : 0 < 5) use.1 M (fun i => D i) G sym diag rel _ maximal s hs
    intro i hi
    have H := List.all_eq_true.mp use.2.2 (⟨i.val,hi⟩ : Fin 5) (by simp)
    exact beq_iff_eq.mp H
  · rfl

end BlockMax
namespace ResistorBuckets
open ResistorRows ResistorCertificate A340708F

def rowTag (r : Row) : Nat := r.foldl (fun m i => m + 2^i) 0

def tag (left : Table) (m : Nat) : Nat :=
  (rowTag (left[0]?.getD []) * 1031 + rowTag (left[1]?.getD []) * 971 + rowTag (left[2]?.getD [])) % m

def allowBucket (n : Nat) (D : Nat → Nat) (depth m k : Nat) (left : Table) : Bool :=
  (left.length != 3 || tag left m == k) &&
  (ResistorCertificate.depthCheck n D depth left && BlockMax.guard n D left)

theorem admit_sound {n : Nat} (M : Grid n) (D : Nat → Nat) (depth m : Nat)
    (G : Nat → Nat → Bool) (sym : ∀ a b, G a b=G b a)
    (diag : ∀ a : Fin n, G a a=false)
    (rel : ∀ a b : Fin n, M a b=bit (G a b))
    (hmax : ∀ q : Equiv.Perm (Fin n), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M) :
    ∀ s ≤ n, allowBucket n D depth m (tag ((tab n G).take 3) m) ((tab n G).take s)=true := by
  intro s hs
  have hlen : ((tab n G).take s).length = s := by simp [tab, Nat.min_eq_left hs]
  unfold allowBucket
  rw [ResistorCertificate.depthCheck_sound M D depth G sym diag rel hmax s hs,
    BlockMax.guard_sound M D G sym diag rel hmax s hs, hlen]
  by_cases h : s=3 <;> simp [h]

theorem select {n m : Nat} (h : 0 < m) (G : Nat → Nat → Bool) :
    tag ((tab n G).take 3) m < m :=
  Nat.mod_lt _ h

theorem cover47 (P : Nat → Bool)
    (h0 : P 0 = true)
    (h1 : P 1 = true)
    (h2 : P 2 = true)
    (h3 : P 3 = true)
    (h4 : P 4 = true)
    (h5 : P 5 = true)
    (h6 : P 6 = true)
    (h7 : P 7 = true)
    (h8 : P 8 = true)
    (h9 : P 9 = true)
    (h10 : P 10 = true)
    (h11 : P 11 = true)
    (h12 : P 12 = true)
    (h13 : P 13 = true)
    (h14 : P 14 = true)
    (h15 : P 15 = true)
    (h16 : P 16 = true)
    (h17 : P 17 = true)
    (h18 : P 18 = true)
    (h19 : P 19 = true)
    (h20 : P 20 = true)
    (h21 : P 21 = true)
    (h22 : P 22 = true)
    (h23 : P 23 = true)
    (h24 : P 24 = true)
    (h25 : P 25 = true)
    (h26 : P 26 = true)
    (h27 : P 27 = true)
    (h28 : P 28 = true)
    (h29 : P 29 = true)
    (h30 : P 30 = true)
    (h31 : P 31 = true)
    (h32 : P 32 = true)
    (h33 : P 33 = true)
    (h34 : P 34 = true)
    (h35 : P 35 = true)
    (h36 : P 36 = true)
    (h37 : P 37 = true)
    (h38 : P 38 = true)
    (h39 : P 39 = true)
    (h40 : P 40 = true)
    (h41 : P 41 = true)
    (h42 : P 42 = true)
    (h43 : P 43 = true)
    (h44 : P 44 = true)
    (h45 : P 45 = true)
    (h46 : P 46 = true) (k : Fin 47) : P k = true := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46

end ResistorBuckets


namespace ResistorCertificate
open ResistorRows Matrix ResistorShared
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem bound_of_bucket_certificates (m : Nat) (D : Nat → Nat) (bound : Int)
    (w : V → V → Nat) (A : Finset V) (g : V) (hg : g ∈ A) (sw : A340708F.Symm w)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1)
    (hd : (Finset.univ.val.map (fun a : Fin (m+2) => D a)) = A.val.map (A340708F.deg w A))
    (depth buckets : Nat) (hb : 0 < buckets)
    (good : ∀ k : Fin buckets, certifyToken (m+2) D bound
      (ResistorBuckets.allowBucket (m+2) D depth buckets k) = true) :
    A340708F.tau w A g ≤ bound := by
  obtain ⟨e,he⟩ := relabel_on_finset A (fun a : Fin (m+2) => D a) (A340708F.deg w A) hd
  obtain ⟨p,hp,hmax,hlex⟩ := choose_canonical_max (gridOf w e) (fun a => D a)
  let ep := p.trans e
  let M := gridOf w ep
  have hd' : ∀ a : Fin (m+2), A340708F.deg w A (ep a) = D a :=
    fun a => (he (p a)).trans (hp a)
  have hm : ∀ a b, M a b ≤ 1 := by
    intro a b
    by_cases h : a=b
    · simp [M,gridOf,h]
    · have hn : (ep a).val ≠ (ep b).val := fun h' => h (ep.injective (Subtype.ext h'))
      simpa [M,gridOf,h] using hS (ep a).val (ep a).prop (ep b).val (ep b).prop hn
  have hsM : ∀ a b, M a b = M b a := by
    intro a b
    simp [M,gridOf,eq_comm,sw (ep a).val (ep b).val]
  have hdM : ∀ a, M a a = 0 := by simp [M,gridOf]
  have hM : reorder (gridOf w e) p = M := by
    funext a b
    by_cases h : a=b
    · subst b
      simp [M,ep,reorder,gridOf]
    · have hp' : p a ≠ p b := fun x => h (p.injective x)
      simp [M,ep,reorder,gridOf,h,hp']
  rw [hM] at hlex
  have hloc : ∀ q : Equiv.Perm (Fin (m+2)), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M := by
    intro q hq
    rw [← hM]
    exact hmax (q.trans p) (fun a => (hp (q a)).trans (hq a))
  have hG := boolGrid_canon M D hm hlex
  have hcount := boolGrid_degree M D hm (fun a => (gridOf_degree w ep a).trans (hd' a))
  have hGs := boolGrid_symm M hsM
  have hGd := boolGrid_diag M hdM
  let k : Fin buckets := ⟨ResistorBuckets.tag ((tab (m+2) (boolGrid M)).take 3) buckets,
    ResistorBuckets.select hb (boolGrid M)⟩
  have h_admit : ∀ s ≤ m+2, ResistorBuckets.allowBucket (m+2) D depth buckets k
      ((tab (m+2) (boolGrid M)).take s) = true :=
    ResistorBuckets.admit_sound M D depth buckets (boolGrid M) hGs (fun a => hGd a a.isLt)
      (fun a b => (boolGrid_cast M hm a b).symm) hloc
  have hc := certify_token_sound (m+2) m D bound (boolGrid M)
    (ResistorBuckets.allowBucket (m+2) D depth buckets k) h_admit hGs hGd hcount hG rfl (good k)
  rw [init_realized (m+2) (m+1) D (boolGrid M) rfl hGd] at hc
  rw [tau_gridOf w ep g hg sw D hd' hS]
  exact hc


end ResistorCertificate


namespace ResistorDecorated
open ResistorRows ResistorShared
structure Candidate where
  index : Nat
  key : Nat
  skip : Bool
  keep : Bool

def decorate (key : Nat → Nat) (ok : Nat → Bool → Bool) (x : Nat) : Candidate :=
  ⟨x,key x,ok x false,ok x true⟩

def gen : List Candidate → List Nat → Nat → List (List Nat)
  | [],_,k => if k=0 then [[]] else []
  | x::xs,banned,k =>
    if k=0 then
      if (x::xs).all Candidate.skip then [[]] else []
    else if xs.length+1<k then [] else
    (if x.skip then gen xs (x.key::banned) k else []) ++
      (if banned.contains x.key || !x.keep then [] else
        (gen xs banned (k-1)).map (x.index::·))

theorem gen_eq (key : Nat → Nat) (ok : Nat → Bool → Bool) (xs : List Nat)
    (banned : List Nat) (k : Nat) :
    gen (xs.map (decorate key ok)) banned k = ResistorTokenGen.gen key ok xs banned k := by
  induction xs generalizing banned k with
  | nil => simp [gen,ResistorTokenGen.gen]
  | cons x xs ih =>
    simp only [List.map_cons,gen,ResistorTokenGen.gen,List.length_map,List.all_map,Function.comp_def,
      List.all_cons,Candidate.skip,decorate,ih]
    rfl

def choices (n : Nat) (D : Nat → Nat) (left : Table) : List Row :=
  if incoming left left.length ≤ D left.length then
    gen ((span n left.length).map (decorate (tokenKey D left) (feas n D left))) []
      (D left.length - incoming left left.length)
  else []

theorem choices_eq (n : Nat) (D : Nat → Nat) (left : Table) :
    choices n D left = choicesToken n D left := by
  simp [choices, choicesToken, gen_eq]

def verify (n : Nat) (D : Nat → Nat) (bound : Int) (allowBucket : Table → Bool) :
    Nat → Table → Triangle → Int → Bool
  | 0,_,_,prev => decide (prev ≤ bound)
  | fuel+1,left,A,prev =>
    if fuel=2 ∧ left.isEmpty=false then finish3 D bound left A prev else
    (choices n D left).all fun e =>
      let next := left ++ [e]
      if !allowBucket next then true else
      if left.isEmpty then verify n D bound allowBucket fuel next A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p = 0 then (col.all (· == 0)) && decide (0 ≤ bound)
          else if prev = 0 then false else
            match update p prev col B with
            | none => false
            | some C => verify n D bound allowBucket fuel next C p
        | _ => false

theorem verify_eq (n : Nat) (D : Nat → Nat) (bound : Int) (allowBucket : Table → Bool)
    (fuel : Nat) (left : Table) (A : Triangle) (d : Int) :
    verify n D bound allowBucket fuel left A d = verifyToken n D bound allowBucket fuel left A d := by
  induction fuel generalizing left A d with
  | zero => rfl
  | succ f ih =>
    simp only [verify,verifyToken,choices_eq,ih]

end ResistorDecorated


namespace ResistorStream
open ResistorRows ResistorShared ResistorDecorated

def allGen (P : Row → Bool) : List Candidate → List Nat → Nat → Bool
  | [],_,k => if k=0 then P [] else true
  | x::xs,banned,k =>
    if k=0 then
      if (x::xs).all Candidate.skip then P [] else true
    else if xs.length+1<k then true else
      (if x.skip then allGen P xs (x.key::banned) k else true) &&
      (if banned.contains x.key || !x.keep then true else
        allGen (fun r => P (x.index::r)) xs banned (k-1))

theorem allGen_eq (P : Row → Bool) (xs : List Candidate) (banned : List Nat) (k : Nat) :
    allGen P xs banned k = (ResistorDecorated.gen xs banned k).all P := by
  induction xs generalizing P banned k with
  | nil =>
    by_cases h : k=0 <;> simp [allGen,ResistorDecorated.gen,h]
  | cons x xs ih =>
    by_cases h : k=0
    · by_cases hg : (x::xs).all Candidate.skip = true <;>
        simp [allGen,ResistorDecorated.gen,h,hg]
    · by_cases hl : xs.length+1<k
      · simp [allGen,ResistorDecorated.gen,h,hl]
      · by_cases hs : x.skip=true <;>
          by_cases hk : (banned.contains x.key || !x.keep)=true <;>
          simp only [allGen,ResistorDecorated.gen,h,hl,hs,hk,if_true,if_false,ih,
            List.all_append,Bool.false_eq_true,List.all_nil,List.all_map,Function.comp_def] <;> rfl

def allChoices (n : Nat) (D : Nat → Nat) (left : Table) (P : Row → Bool) : Bool :=
  if incoming left left.length ≤ D left.length then
    allGen P ((span n left.length).map (decorate (tokenKey D left) (feas n D left))) []
      (D left.length - incoming left left.length)
  else true

theorem allChoices_eq (n : Nat) (D : Nat → Nat) (left : Table) (P : Row → Bool) :
    allChoices n D left P = (ResistorDecorated.choices n D left).all P := by
  unfold allChoices ResistorDecorated.choices
  split
  · exact allGen_eq _ _ _ _
  · rfl

def verify (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) :
    Nat → Table → Triangle → Int → Bool
  | 0,_,_,prev => decide (prev ≤ bound)
  | fuel+1,left,A,prev =>
    if fuel=2 ∧ left.isEmpty=false then finish3 D bound left A prev else
    allChoices n D left fun e =>
      let next := left ++ [e]
      if !allowBranch next then true else
      if left.isEmpty then verify n D bound allowBranch fuel next A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p = 0 then (col.all (· == 0)) && decide (0 ≤ bound)
          else if prev = 0 then false else
            match update p prev col B with
            | none => false
            | some C => verify n D bound allowBranch fuel next C p
        | _ => false

theorem verify_eq (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool)
    (fuel : Nat) (left : Table) (A : Triangle) (d : Int) :
    verify n D bound allowBranch fuel left A d = ResistorDecorated.verify n D bound allowBranch fuel left A d := by
  induction fuel generalizing left A d with
  | zero => rfl
  | succ k ih =>
    simp only [verify,ResistorDecorated.verify,allChoices_eq,ih] <;> rfl
end ResistorStream


namespace ResistorFastProfiles
open ResistorRows ResistorShared ResistorDecorated

structure Profile where
  vertex : Nat
  signature : Nat
  need : Int

def build (D : Nat → Nat) (left : Table) (v : Nat) : Profile :=
  ⟨v,tokenKey D left v,(D v : Int)-(incoming left v : Int)⟩

def refresh (e : Row) (p : Profile) : Profile :=
  let b := e.contains p.vertex
  ⟨p.vertex, p.signature*2+(if b then 1 else 0), p.need-(if b then 1 else 0)⟩

theorem packedSnoc (xs : List Bool) (b : Bool) :
    ResistBits.packed (xs++[b]) = ResistBits.packed xs*2+(if b then 1 else 0) := by
  induction xs with
  | nil => cases b <;> rfl
  | cons t xs ih =>
    cases t <;> simp [ResistBits.packed, List.length_append, pow_succ, ih] <;> omega

theorem keySnoc (D : Nat → Nat) (left : Table) (e : Row) (v : Nat) :
    tokenKey D (left++[e]) v = tokenKey D left v*2+(if e.contains v then 1 else 0) := by
  unfold tokenKey ResistBits.token
  simp only [List.map_append,List.map_cons,List.map_nil,packedSnoc,List.length_append,
    List.length_cons,List.length_nil,zero_add,List.length_map,pow_succ]
  ring

theorem refresh_eq (D : Nat → Nat) (left : Table) (e : Row) (v : Nat) :
    refresh e (build D left v) = build D (left++[e]) v := by
  unfold refresh build
  simp only [keySnoc,incoming_append_row]
  cases e.contains v <;> simp <;> omega

def initProfiles (n : Nat) (D : Nat → Nat) (left : Table) : List Profile :=
  (List.range' left.length (n-left.length)).map (build D left)

theorem headTail (n : Nat) (D : Nat → Nat) (left : Table) (hs : left.length < n) :
    initProfiles n D left =
      build D left left.length :: (span n left.length).map (build D left) := by
  unfold initProfiles span
  have he : n-left.length=(n-(left.length+1))+1 := by omega
  rw [he,List.range'_succ]
  simp

def advance (e : Row) (ps : List Profile) : List Profile := ps.tail.map (refresh e)

theorem tailAdvance (n : Nat) (D : Nat → Nat) (left : Table) (e : Row)
    (hs : left.length<n) :
    advance e (initProfiles n D left)=initProfiles n D (left++[e]) := by
  rw [headTail n D left hs]
  simp [advance,initProfiles,span,Function.comp_def,refresh_eq]

def test (lim : Nat) (p : Profile) (e : Bool) : Bool :=
  let k : Int := p.need - if e then 1 else 0
  decide (0≤k ∧ k < (lim:Int))

theorem test_eq (n : Nat) (D : Nat → Nat) (left : Table) (v : Nat) (e : Bool) :
    test (n-(left.length+1)) (build D left v) e = feas n D left v e := by
  unfold test build feas
  apply decide_eq_decide.mpr
  cases e <;> simp <;> omega

def toCandidate (lim : Nat) (p : Profile) : Candidate :=
  ⟨p.vertex,p.signature,test lim p false,test lim p true⟩

theorem toCandidate_eq (n : Nat) (D : Nat → Nat) (left : Table) (v : Nat) :
    toCandidate (n-(left.length+1)) (build D left v) =
      decorate (tokenKey D left) (feas n D left) v := by
  unfold toCandidate decorate
  simp only [test_eq]
  rfl

def rows (lim : Nat) (ps : List Profile) : List Row :=
  match ps with
  | [] => []
  | p::rest => if 0≤p.need then
      ResistorDecorated.gen (rest.map (toCandidate lim)) [] p.need.toNat
    else []

theorem rows_eq (n : Nat) (D : Nat → Nat) (left : Table) (hs : left.length<n) :
    rows (n-(left.length+1)) (initProfiles n D left) = ResistorDecorated.choices n D left := by
  rw [headTail n D left hs]
  simp only [rows,ResistorDecorated.choices,List.map_map,Function.comp_def,toCandidate_eq]
  by_cases h : incoming left left.length ≤ D left.length
  · have h' : 0≤(build D left left.length).need := by simp [build]; omega
    have h'' : (build D left left.length).need.toNat = D left.length - incoming left left.length := by
      simp [build]
    rw [if_pos h,if_pos h',h'']
  · have h' : ¬0≤(build D left left.length).need := by simp [build]; omega
    rw [if_neg h,if_neg h']

def finishProfiles (bound : Int) (ps : List Profile) (A : Triangle) (d : Int) : Bool :=
  match ps with
  | a0::b0::c0::[] =>
    let a := a0.need
    let b := b0.need
    let c := c0.need
    let x := tailEdge a b c
    let y := tailEdge a c b
    let z := tailEdge b c a
    if possibleTail a b c x y z then
      decide (det3 (entry A 0 0) (entry A 1 1) (entry A 2 2)
        (entry A 0 1-d*x) (entry A 0 2-d*y) (entry A 1 2-d*z) ≤ d^2*bound)
    else true
  | _ => false

theorem finishProfiles_eq (n : Nat) (D : Nat → Nat) (bound : Int) (left : Table)
    (A : Triangle) (d : Int) (hn : n=left.length+3) :
    finishProfiles bound (initProfiles n D left) A d = finish3 D bound left A d := by
  unfold initProfiles
  rw [show n-left.length=3 by omega]
  have ee : List.range' left.length 3 = [left.length,left.length+1,left.length+2] := by
    simp [List.range'_succ,Nat.add_assoc]
  rw [ee,List.map_cons,List.map_cons,List.map_cons,List.map_nil]
  rfl

def allRows (lim : Nat) (ps : List Profile) (P : Row → Bool) : Bool :=
  match ps with
  | [] => true
  | p::rest => if 0≤p.need then
      ResistorStream.allGen P (rest.map (toCandidate lim)) [] p.need.toNat
    else true

theorem allRows_eq (lim : Nat) (ps : List Profile) (P : Row → Bool) :
    allRows lim ps P = (rows lim ps).all P := by
  cases ps with
  | nil => rfl
  | cons q qs =>
    simp only [allRows,rows,ResistorStream.allGen_eq]
    split <;> rfl

def verify (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) :
    Nat → Table → List Profile → Triangle → Int → Bool
  | 0,_,_,_,prev => decide (prev≤bound)
  | fuel+1,left,ps,A,prev =>
    if fuel=2 ∧ left.isEmpty=false then finishProfiles bound ps A prev else
    allRows fuel ps fun e =>
      let next := left++[e]
      if !allowBranch next then true else
      let nextPs := advance e ps
      if left.isEmpty then verify n D bound allowBranch fuel next nextPs A prev else
        match A with
        | ((p::raw)::B) =>
          let col := correct left.length prev e raw
          if p=0 then (col.all (·==0)) && decide (0≤bound)
          else if prev=0 then false else
            match update p prev col B with
            | none => false
            | some C => verify n D bound allowBranch fuel next nextPs C p
        | _ => false

theorem verify_eq (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool)
    (fuel : Nat) (left : Table) (A : Triangle) (d : Int) (hlen : n=left.length+fuel) :
    verify n D bound allowBranch fuel left (initProfiles n D left) A d =
      ResistorDecorated.verify n D bound allowBranch fuel left A d := by
  induction fuel generalizing left A d with
  | zero => rfl
  | succ k ih =>
    have hs : left.length<n := by omega
    have hf : n-(left.length+1)=k := by omega
    have eH (e : Row) : n=(left++[e]).length+k := by simp; omega
    rw [verify,ResistorDecorated.verify]
    have eqRows := (rows_eq n D left hs)
    rw [hf] at eqRows
    split
    · rename_i ht
      exact finishProfiles_eq n D bound left A d (by omega)
    · simp only [allRows_eq,eqRows,tailAdvance n D left _ hs,ih _ _ _ (eH _)] <;> rfl
end ResistorFastProfiles



namespace ResistorTailFour

def det4 (a b c e x y z u v w : Int) : Int :=
    let ce := c*e-w*w
    let ye := y*e-w*z
    let yw := y*w-c*z
    let yv := y*v-u*z
    a*(b*ce-u*(u*e-v*w)+v*(u*w-c*v))
      - x*(x*ce-u*ye+v*yw)
      + y*(x*(u*e-v*w)-b*ye+v*yv)
      - z*(x*(u*w-c*v)-b*yw+u*yv)

theorem det_four (M : Matrix (Fin 4) (Fin 4) Int) (sym : ∀ i j, M i j = M j i) :
    M.det = det4 (M 0 0) (M 1 1) (M 2 2) (M 3 3)
      (M 0 1) (M 0 2) (M 0 3) (M 1 2) (M 1 3) (M 2 3) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, det4]
  rw [sym 1 0,sym 2 0,sym 2 1,sym 3 0,sym 3 1,sym 3 2]
  ring

structure Data where
  a : Int
  b : Int
  c : Int
  e : Int
  x : Int
  y : Int
  z : Int
  u : Int
  v : Int
  w : Int

def bit (b : Bool) : Int := if b then 1 else 0

def triples : List (Bool × Bool × Bool) :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def one (A : Data) (a b c e d cap : Int) (bits : Bool × Bool × Bool) : Bool :=
  let x := bit bits.1
  let y := bit bits.2.1
  let z := bit bits.2.2
  if x+y+z=a then
    let B := b-x
    let C := c-y
    let E := e-z
    let u := (B+C-E)/2
    let v := (B+E-C)/2
    let w := (C+E-B)/2
    if 0≤u ∧ u≤1 ∧ 0≤v ∧ v≤1 ∧ 0≤w ∧ w≤1 ∧ u+v=B ∧ u+w=C ∧ v+w=E then
      decide (det4 A.a A.b A.c A.e (A.x-d*x) (A.y-d*y) (A.z-d*z)
        (A.u-d*u) (A.v-d*v) (A.w-d*w) ≤ cap)
    else true
  else true

def search (A : Data) (a b c e d cap : Int) : Bool :=
  triples.all (one A a b c e d cap)

theorem search_sound (A : Data) (a b c e d cap : Int)
    (x y z u v w : Bool)
    (ha : bit x + bit y + bit z=a)
    (hb : bit x + bit u + bit v=b)
    (hc : bit y + bit u + bit w=c)
    (he : bit z + bit v + bit w=e)
    (H : search A a b c e d cap = true) :
    det4 A.a A.b A.c A.e (A.x-d*bit x) (A.y-d*bit y) (A.z-d*bit z)
      (A.u-d*bit u) (A.v-d*bit v) (A.w-d*bit w) ≤ cap := by
  have hu : (b-bit x + (c-bit y) - (e-bit z))/2 = bit u := by omega
  have hv : (b-bit x + (e-bit z) - (c-bit y))/2 = bit v := by omega
  have hw : (c-bit y + (e-bit z) - (b-bit x))/2 = bit w := by omega
  have bounds (q : Bool) : 0≤bit q ∧ bit q≤1 := by cases q <;> decide
  have huB := bounds u
  have hvB := bounds v
  have hwB := bounds w
  have hmem : (x,y,z) ∈ triples := by cases x <;> cases y <;> cases z <;> decide
  have good := List.all_eq_true.mp H _ hmem
  change one A a b c e d cap (x,y,z) = true at good
  simp only [one,ha,if_true,hu,hv,hw,huB.1,huB.2,hvB.1,hvB.2,hwB.1,hwB.2,
    true_and] at good
  rw [show bit u + bit v=b-bit x by omega,show bit u + bit w=c-bit y by omega,
    show bit v + bit w=e-bit z by omega] at good
  simpa using good


end ResistorTailFour
namespace ResistorTailFour
open ResistorRows ResistorShared Matrix

def fromTriangle (A : Triangle) : Data :=
  ⟨entry A 0 0, entry A 1 1, entry A 2 2, entry A 3 3,
    entry A 0 1, entry A 0 2, entry A 0 3, entry A 1 2, entry A 1 3, entry A 2 3⟩

def finish4 (D : Nat → Nat) (bound : Int) (left : Table) (A : Triangle) (d : Int) : Bool :=
  let s := left.length
  search (fromTriangle A) (tailDemand D left s) (tailDemand D left (s+1))
    (tailDemand D left (s+2)) (tailDemand D left (s+3)) d (d^3*bound)

theorem demand4 (s : Nat) (D : Nat → Nat) (G : Nat → Nat → Bool)
    (sym : ∀ a b, G a b=G b a)
    (deg : ∀ j < s+4, ((List.range (s+4)).filter (G j)).length = D j)
    (j : Nat) (h : s ≤ j) (hj : j < s+4) :
    tailDemand D ((tab (s+4) G).take s) j =
      bit (G j s)+bit (G j (s+1))+bit (G j (s+2))+bit (G j (s+3)) := by
  have hsplit : List.range (s+4)=List.range s++[s,s+1,s+2,s+3] := by
    rw [List.range_succ,List.range_succ,List.range_succ,List.range_succ]
    simp [List.append_assoc]
  have hpre := incoming_prefix G h hj sym
  have hall := deg j hj
  rw [hsplit,List.filter_append,List.length_append] at hall
  unfold tailDemand
  rw [hpre,← hall]
  cases h0 : G j s <;> cases h1 : G j (s+1) <;> cases h2 : G j (s+2) <;>
    cases h3 : G j (s+3) <;> simp [h0,h1,h2,h3,bit] <;> omega

theorem finish4_sound (s : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (sym : ∀ a b, G a b=G b a) (diag : ∀ j < s+4, G j j=false)
    (deg : ∀ j < s+4, ((List.range (s+4)).filter (G j)).length = D j)
    (A : Triangle) (d orig : Int) (hd : 0 < d)
    (inv : (mat G s d A 4).det = d^3*orig)
    (good : finish4 D bound ((tab (s+4) G).take s) A d = true) :
    orig ≤ bound := by
  have hlen : ((tab (s+4) G).take s).length=s := by simp [tab]
  let x := G s (s+1)
  let y := G s (s+2)
  let z := G s (s+3)
  let u := G (s+1) (s+2)
  let v := G (s+1) (s+3)
  let w := G (s+2) (s+3)
  let left := (tab (s+4) G).take s
  have hda : bit x + bit y + bit z = tailDemand D left s := by
    rw [demand4 s D G sym deg s (by omega) (by omega)]
    simp [diag s (by omega),bit,x,y,z]
  have hdb : bit x + bit u + bit v = tailDemand D left (s+1) := by
    rw [demand4 s D G sym deg (s+1) (by omega) (by omega), sym (s+1) s]
    simp [diag (s+1) (by omega),bit,x,u,v]
  have hdc : bit y + bit u + bit w = tailDemand D left (s+2) := by
    rw [demand4 s D G sym deg (s+2) (by omega) (by omega), sym (s+2) s, sym (s+2) (s+1)]
    simp [diag (s+2) (by omega),bit,y,u,w]
  have hde : bit z + bit v + bit w = tailDemand D left (s+3) := by
    rw [demand4 s D G sym deg (s+3) (by omega) (by omega), sym (s+3) s, sym (s+3) (s+1),
      sym (s+3) (s+2)]
    simp [diag (s+3) (by omega),bit,z,v,w]
  have hgood : search (fromTriangle A) (tailDemand D left s) (tailDemand D left (s+1))
      (tailDemand D left (s+2)) (tailDemand D left (s+3)) d (d^3*bound) = true := by
    simpa only [finish4,hlen] using good
  have ok := search_sound (fromTriangle A) _ _ _ _ d (d^3*bound) x y z u v w hda hdb hdc hde hgood
  have hsM (i j : Fin 4) : mat G s d A 4 i j = mat G s d A 4 j i :=
    realized_symm G sym s d A i j
  rw [det_four (mat G s d A 4) hsM] at inv
  change det4 (realized G s d A 0 0) (realized G s d A 1 1)
    (realized G s d A 2 2) (realized G s d A 3 3)
    (realized G s d A 0 1) (realized G s d A 0 2) (realized G s d A 0 3)
    (realized G s d A 1 2) (realized G s d A 1 3) (realized G s d A 2 3) = d^3*orig at inv
  simp only [realized,Nat.add_zero,diag s (by omega),diag (s+1) (by omega),
    diag (s+2) (by omega),diag (s+3) (by omega), Bool.false_eq_true,if_false,Int.sub_zero] at inv
  have hx (q : Bool) : (if q then d else 0) = d*bit q := by cases q <;> simp [bit]
  simp only [hx] at inv
  simp only [fromTriangle,x,y,z,u,v,w] at ok
  rw [inv] at ok
  exact le_of_mul_le_mul_left ok (by positivity)

end ResistorTailFour
namespace ResistorTailFour
open ResistorRows ResistorShared ResistorFastProfiles Matrix

def finishProfiles (bound : Int) (ps : List Profile) (A : Triangle) (d : Int) : Bool :=
  match ps with
  | a::b::c::e::[] =>
    search (fromTriangle A) a.need b.need c.need e.need d (d^3*bound)
  | _ => false

theorem finishProfiles_eq (n : Nat) (D : Nat → Nat) (bound : Int) (left : Table)
    (A : Triangle) (d : Int) (hn : n=left.length+4) :
    finishProfiles bound (initProfiles n D left) A d = finish4 D bound left A d := by
  unfold initProfiles
  rw [show n-left.length=4 by omega]
  have ee : List.range' left.length 4 = [left.length,left.length+1,left.length+2,left.length+3] := by
    simp [List.range'_succ,Nat.add_assoc]
  rw [ee,List.map_cons,List.map_cons,List.map_cons,List.map_cons,List.map_nil]
  rfl

def verify (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) :
    Nat → Table → List Profile → Triangle → Int → Bool
  | 0,_,_,_,d => decide (d ≤ bound)
  | f+1,left,ps,A,d =>
    if f=3 ∧ left.isEmpty=false then decide (0<d) && finishProfiles bound ps A d else
    allRows f ps fun e =>
      let next := left++[e]
      if !allowBranch next then true else
      let nextPs := advance e ps
      if left.isEmpty then verify n D bound allowBranch f next nextPs A d else
        match A with
        | (p::raw)::B =>
          let col := correct left.length d e raw
          if p=0 then (col.all (·==0)) && decide (0≤bound)
          else if d=0 then false else
            match update p d col B with
            | none => false
            | some C => verify n D bound allowBranch f next nextPs C p
        | _ => false

theorem verify_four_sound (n : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (allowBranch : Table → Bool) (admitted : ∀ s ≤ n, allowBranch ((tab n G).take s) = true)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (orig : Int) (m s : Nat) (A : Triangle) (d : Int)
    (hs : 0<s) (hn : s+(m+1)=n) (hA : A.length=m+1)
    (shape : Shaped A) (hd : d ≠ 0)
    (inv : (mat G s d A (m+1)).det = d^m*orig)
    (good : verify n D bound allowBranch (m+1) ((tab n G).take s) (initProfiles n D ((tab n G).take s)) A d = true) :
    orig ≤ bound := by
  induction m generalizing s A d with
  | zero | succ m ih =>
    all_goals
      let left := (tab n G).take s
      have hleft : left.length=s := by simp [left,tab,Nat.min_eq_left (by omega : s≤n)]
      have hsN : s<n := by omega
      let i : Fin n := ⟨s,hsN⟩
      let e := up n G s
      have drow : (up n G i).length + incoming ((tab n G).take i) i = D i :=
        (counts_match_degree n G i sg (diag s hsN)).trans (deg s hsN)
      have hnext : left++[e]=(tab n G).take (s+1) := by
        rw [List.take_succ_eq_append_getElem (l := tab n G) (by simpa [tab] using hsN)]
        simp [left,e,tab]
      have hv : viable n D (left++[e]) = true :=
        hnext ▸ viable_tab n (s+1) D G (by omega) sg deg diag
      have high₀ : e ∈ choicesForced n D left :=
        up_mem_forced n D G i drow (canonical_tab n D G i (canon i)) hv
      have high : e ∈ ResistorDecorated.choices n D left := by
        rwa [ResistorDecorated.choices_eq, choices_token_eq]
      have hAdmit : allowBranch (left++[e]) = true := hnext ▸ admitted (s+1) (by omega)
      have hne : left.isEmpty = false := by
        cases hh : left <;> simp_all [hs.ne']
      rw [verify] at good
      split at good
      · rename_i hstop
        first
        | omega
        | have hN : n=s+4 := by omega
          have H : (mat G s d A 4).det = d^3*orig := by
            rw [hstop.1] at inv
            exact inv
          have fEq := finishProfiles_eq n D bound left A d (by omega)
          simp only [Bool.and_eq_true,decide_eq_true_eq] at good
          have posD : 0<d := good.1
          have evalGood : finish4 D bound left A d = true := fEq ▸ good.2
          change finish4 D bound ((tab n G).take s) A d = true at evalGood
          rw [hN] at diag deg evalGood
          exact finish4_sound s D bound G sg diag deg A d orig posD H evalGood
      have hRows (fuel : Nat) (hf : s+(fuel+1)=n) :
          rows fuel (initProfiles n D ((tab n G).take s)) = ResistorDecorated.choices n D left := by
        have rEq := rows_eq n D left (by omega)
        rw [show n-(left.length+1)=fuel by omega] at rEq
        simpa only [left] using rEq
      simp only [allRows_eq, hRows _ hn, List.all_eq_true] at good
      have hh := good e high
      have hprof := tailAdvance n D left e (by omega)
      simp only [left] at hv hAdmit hne hleft hprof
      simp only [hAdmit, Bool.not_true, Bool.false_eq_true, if_false, hne,hprof,hleft] at hh
      clear good
      cases A with
      | nil => simp at hA
      | cons r B =>
        cases r with
        | nil => simp at hh
        | cons p raw =>
          simp only [List.length_cons,Nat.add_right_cancel_iff] at hA
          have hshape := head_shape p raw B shape
          have hr := hshape.1.trans hA
          let col := correct s d e raw
          have hmatch : ∀ j<B.length, e.contains (s+1+j)=G s (s+1+j) := by
            intro j hj
            have hspan : s+1+j ∈ span n s := by
              simp only [span,List.mem_range'_1]
              omega
            simp [e,up,hspan]
          simp only [] at hh
          by_cases hp : p=0
          · subst p
            simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at hh
            rw [stop_zero G sg s _ d orig e raw B hA hr (diag s hsN)
              (fun j hj => hmatch j (by omega)) hd hh.1 inv]
            exact hh.2
          · simp only [if_neg hp,if_neg hd] at hh
            cases hu : update p d col B with
            | none => 
              have hu' : update p d (correct s d e raw) B = none := hu
              simp [hu'] at hh
            | some C =>
              have hu' : update p d (correct s d e raw) B = some C := hu
              simp only [hu'] at hh
              have hc := update_lengths p d col B C hu
              first
              | have hB : B=[] := List.length_eq_zero_iff.mp hA
                have hraw : raw=[] := List.length_eq_zero_iff.mp hr
                subst raw
                subst B
                simp only [verify,decide_eq_true_eq] at hh
                have hpOrig := stop_last G s p d orig (diag s hsN) (by simpa using inv)
                simpa [hpOrig] using hh
              | rw [hnext] at hh
                apply ih (s+1) C p (by omega) (by omega) (by omega)
                  (update_shaped p d col B C hu) hp _ hh
                have H := step_invariant G sg s _ p d orig e raw B C hA shape (by omega)
                  (diag s hsN) (fun j hj => hmatch j (by omega)) hp hd hu inv
                simpa using H


def certifyFour (n : Nat) (D : Nat → Nat) (bound : Int) (allowBranch : Table → Bool) : Bool :=
  verify n D bound allowBranch n [] (initProfiles n D []) (init n D) 1

theorem certify_four_sound (n m : Nat) (D : Nat → Nat) (bound : Int) (G : Nat → Nat → Bool)
    (allowBranch : Table → Bool) (admitted : ∀ s ≤ n, allowBranch ((tab n G).take s) = true)
    (sg : ∀ a b, G a b = G b a) (diag : ∀ j < n, G j j = false)
    (deg : ∀ j < n, ((List.range n).filter (G j)).length = D j)
    (canon : ∀ i : Fin n, ∀ j k : Nat, (i:Nat)<j → j < k → k < n → D j = D k →
      (∀ a : Nat, a<(i:Nat) → G a j = G a k) → G i k = true → G i j = true)
    (hn : n=m+2) (good : certifyFour n D bound allowBranch = true) :
    (mat G 1 1 (init n D) (m+1)).det ≤ bound := by
  let i : Fin n := ⟨0,by omega⟩
  have drow := (counts_match_degree n G i sg (diag 0 (by omega))).trans (deg 0 (by omega))
  let e := up n G 0
  have hnxt : [e]=(tab n G).take 1 := by
    rw [show 1=0+1 by rfl, List.take_succ_eq_append_getElem (by simp [tab, hn])]
    simp [tab,e]
  have hv : viable n D [e] = true := hnxt ▸ viable_tab n 1 D G (by omega) sg deg diag
  have hv₀ : viable n D ((tab n G).take i ++ [up n G i])=true := hv
  have he := up_mem_forced n D G i drow (canonical_tab n D G i (canon i)) hv₀
  have he' : e ∈ choicesForced n D [] := he
  have heD : e ∈ ResistorDecorated.choices n D [] := by
    rwa [ResistorDecorated.choices_eq,choices_token_eq]
  unfold certifyFour at good
  have hp := tailAdvance n D ([] : Table) e (by simp; omega)
  have rr := rows_eq n D ([] : Table) (by simp; omega)
  rw [hn] at good hp rr
  rw [verify] at good
  simp only [List.isEmpty_nil,Bool.true_eq_false,and_false,if_false,allRows_eq] at good
  have rr' : rows (m+1) (initProfiles (m+2) D []) = ResistorDecorated.choices (m+2) D [] := by
    convert rr using 1 <;> simp <;> omega
  rw [rr',List.all_eq_true] at good
  have hh := good e (by simpa [hn] using heD)
  simp only [List.nil_append,List.isEmpty_nil,hv, Bool.not_true, Bool.false_eq_true,
    if_false, if_true] at hh
  rw [← hn] at hh
  rw [← hn] at hp
  rw [show ([] : Table)++[e]=[e] by rfl] at hp
  rw [hp, hnxt] at hh
  have ha' := admitted 1 (by omega)
  simp only [ha',Bool.not_true,Bool.false_eq_true,if_false] at hh
  exact verify_four_sound n D bound G allowBranch admitted sg diag deg canon _ m 1 (init n D) 1 (by omega) (by omega)
    (by rw [init_length]; omega) (init_shaped n D) (by decide) (by simp) hh

end ResistorTailFour

namespace ResistorCertificate
open ResistorRows Matrix ResistorShared
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem bound_of_bucket_four (m : Nat) (D : Nat → Nat) (bound : Int)
    (w : V → V → Nat) (A : Finset V) (g : V) (hg : g ∈ A) (sw : A340708F.Symm w)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1)
    (hd : (Finset.univ.val.map (fun a : Fin (m+2) => D a)) = A.val.map (A340708F.deg w A))
    (depth buckets : Nat) (hb : 0 < buckets)
    (good : ∀ k : Fin buckets, ResistorTailFour.certifyFour (m+2) D bound
      (ResistorBuckets.allowBucket (m+2) D depth buckets k) = true) :
    A340708F.tau w A g ≤ bound := by
  obtain ⟨e,he⟩ := relabel_on_finset A (fun a : Fin (m+2) => D a) (A340708F.deg w A) hd
  obtain ⟨p,hp,hmax,hlex⟩ := choose_canonical_max (gridOf w e) (fun a => D a)
  let ep := p.trans e
  let M := gridOf w ep
  have hd' : ∀ a : Fin (m+2), A340708F.deg w A (ep a) = D a :=
    fun a => (he (p a)).trans (hp a)
  have hm : ∀ a b, M a b ≤ 1 := by
    intro a b
    by_cases h : a=b
    · simp [M,gridOf,h]
    · have hn : (ep a).val ≠ (ep b).val := fun h' => h (ep.injective (Subtype.ext h'))
      simpa [M,gridOf,h] using hS (ep a).val (ep a).prop (ep b).val (ep b).prop hn
  have hsM : ∀ a b, M a b = M b a := by
    intro a b
    simp [M,gridOf,eq_comm,sw (ep a).val (ep b).val]
  have hdM : ∀ a, M a a = 0 := by simp [M,gridOf]
  have hM : reorder (gridOf w e) p = M := by
    funext a b
    by_cases h : a=b
    · subst b
      simp [M,ep,reorder,gridOf]
    · have hp' : p a ≠ p b := fun x => h (p.injective x)
      simp [M,ep,reorder,gridOf,h,hp']
  rw [hM] at hlex
  have hloc : ∀ q : Equiv.Perm (Fin (m+2)), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M := by
    intro q hq
    rw [← hM]
    exact hmax (q.trans p) (fun a => (hp (q a)).trans (hq a))
  have hG := boolGrid_canon M D hm hlex
  have hcount := boolGrid_degree M D hm (fun a => (gridOf_degree w ep a).trans (hd' a))
  have hGs := boolGrid_symm M hsM
  have hGd := boolGrid_diag M hdM
  let k : Fin buckets := ⟨ResistorBuckets.tag ((tab (m+2) (boolGrid M)).take 3) buckets,
    ResistorBuckets.select hb (boolGrid M)⟩
  have h_admit : ∀ s ≤ m+2, ResistorBuckets.allowBucket (m+2) D depth buckets k
      ((tab (m+2) (boolGrid M)).take s) = true :=
    ResistorBuckets.admit_sound M D depth buckets (boolGrid M) hGs (fun a => hGd a a.isLt)
      (fun a b => (boolGrid_cast M hm a b).symm) hloc
  have hc := ResistorTailFour.certify_four_sound (m+2) m D bound (boolGrid M)
    (ResistorBuckets.allowBucket (m+2) D depth buckets k) h_admit hGs hGd hcount hG rfl (good k)
  rw [init_realized (m+2) (m+1) D (boolGrid M) rfl hGd] at hc
  rw [tau_gridOf w ep g hg sw D hd' hS]
  exact hc



end ResistorCertificate

namespace ResistorFormal
open ResistorCertificate ResistorShared Matrix
def Need (p : Nat × Nat) : Prop :=
  ∃ L : List Nat, ∃ depth : Nat, 2 ≤ L.length ∧
    (L : Multiset Nat) = (Nat.digits 10 p.1 : Multiset Nat) ∧
    (certifyForced L.length (ResistorListBridge.lookup L) p.2
      (admissionDepth L.length (ResistorListBridge.lookup L) depth) = true ∨
    ∃ bins : Nat, 0 < bins ∧ ∀ k : Fin bins,
      ResistorTailFour.certifyFour L.length (ResistorListBridge.lookup L) (p.2:Int)
        (ResistorBuckets.allowBucket L.length (ResistorListBridge.lookup L) depth bins k) = true)


theorem case_bound {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → Nat)
    (A : Finset V) (g : V) (sw : ∀ a b, w a b=w b a)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1) (hg : g ∈ A) (p : Nat × Nat)
    (he : A.val.map (A340708F.deg w A) = (Nat.digits 10 p.1 : Multiset Nat))
    (h : Need p) : A340708F.tau w A g ≤ (p.2:Int) := by
  obtain ⟨L, depth, hl, hd, cert⟩ := h
  let m := L.length - 2
  have hm : L.length=m+2 := by dsimp [m]; omega
  have hs := (ResistorListBridge.multiset_lookup L (m+2) hm).trans (hd.trans he.symm)
  rcases cert with cert | ⟨bins,hbins,cert⟩
  · apply bound_of_depth_certificate m (ResistorListBridge.lookup L) (p.2:Int) w A g hg sw hS hs depth
    rwa [←hm]
  · apply bound_of_bucket_four m (ResistorListBridge.lookup L) (p.2:Int) w A g hg sw hS hs depth bins hbins
    intro k
    rw [←hm]
    exact cert k


theorem exact_H1 (h : Need (44444333333, 21952)) : OMA.R_oeis_a340708_R2_H2_R1.H1 := by
  intro V _ _ w A g sw hS hg p hp he
  have e : p=(44444333333,21952) := by simpa using hp
  subst p
  exact case_bound w A g sw hS hg _ he h

theorem exact_H2 (h : ∀ p ∈ ([(43333333333,6020), (433333333,1200), (44433333333,11760), (633333333,1728), (5443333333,6552), (543333333,2016), (53333333,640), (4333333,231), (44333333,720), (444333333,2223), (55333333,1080), (544433333,3765), (54433333,1215), (74433333,1568), (65433333,1782), (44443333,1280), (444443333,4032), (644443333,6000), (55443333,2025), (6443333,585), (544444333,6776), (54444333,2112), (74444333,2800), (5444333,657), (65444333,3096), (6544333,960), (444433,225), (4444444433,22720), (64444433,3256), (55444433,3480), (6444433,1024), (65544433,5088), (6544443,1648)] : List (Nat × Nat)), Need p) :
    OMA.R_oeis_a340708_R2_H2_R1.H2 := by
  intro V _ _ w A g sw hS hg p hp he
  exact case_bound w A g sw hS hg p he (h p hp)

end ResistorFormal

namespace ResistorTailFour

open ResistorRows ResistorShared ResistorFastProfiles

-- Once all depth guards have been checked, future row choices and the
-- determinant recurrence depend only on the cached profiles, not the prefix.
def verifyAfterFour (bound : Int) : Nat → Nat → List Profile → Triangle → Int → Bool
  | 0, _, _, _, d => decide (d ≤ bound)
  | f+1, s, ps, A, d =>
    if f=3 then decide (0<d) && finishProfiles bound ps A d else
    allRows f ps fun e =>
      match A with
      | (p::raw)::B =>
        let col := correct s d e raw
        if p=0 then (col.all (·==0)) && decide (0≤bound)
        else if d=0 then false else
          match update p d col B with
          | none => false
          | some C => verifyAfterFour bound f (s+1) (advance e ps) C p
      | _ => false

theorem verifyAfterFour_eq (n : Nat) (D : Nat → Nat) (bound : Int)
    (allowBranch : Table → Bool) (fuel : Nat) (left : Table)
    (ps : List Profile) (A : Triangle) (d : Int) (hnot : left ≠ [])
    (hallow : ∀ t : Table, t ≠ [] → allowBranch (left++t) = true) :
    verifyAfterFour bound fuel left.length ps A d =
      verify n D bound allowBranch fuel left ps A d := by
  induction fuel generalizing left ps A d with
  | zero => rfl
  | succ f ih =>
    have hne : left.isEmpty = false := by cases left <;> simp_all
    have branch (e : Row) : allowBranch (left++[e]) = true := hallow _ (by simp)
    have next (e : Row) (C : Triangle) (p : Int) :
        verifyAfterFour bound f (left.length+1) (advance e ps) C p =
        verify n D bound allowBranch f (left++[e]) (advance e ps) C p := by
      rw [show left.length+1=(left++[e]).length by simp]
      apply ih
      · simp
      · intro t ht
        rw [List.append_assoc]
        exact hallow _ (by simp)
    simp only [verifyAfterFour,verify,hne,and_true,branch,Bool.not_true,if_false]
    split
    · rfl
    · congr 1
      funext e
      cases A with
      | nil => rfl
      | cons row B =>
        cases row with
        | nil => rfl
        | cons p raw =>
          dsimp only
          split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · exact next _ _ _

def verifyFourCut (n : Nat) (D : Nat → Nat) (cut : Nat) (allowBranch : Table → Bool) (bound : Int) :
    Nat → Table → List Profile → Triangle → Int → Bool
  | 0, _, _, _, d => decide (d ≤ bound)
  | f+1, left, ps, A, d =>
    if cut ≤ left.length then verifyAfterFour bound (f+1) left.length ps A d else
    if f=3 ∧ left.isEmpty=false then decide (0<d) && finishProfiles bound ps A d else
    allRows f ps fun e =>
      let next := left++[e]
      if !allowBranch next then true else
      let nextPs := advance e ps
      if left.isEmpty then verifyFourCut n D cut allowBranch bound f next nextPs A d else
        match A with
        | (p::raw)::B =>
          let col := correct left.length d e raw
          if p=0 then (col.all (·==0)) && decide (0≤bound)
          else if d=0 then false else
            match update p d col B with
            | none => false
            | some C => verifyFourCut n D cut allowBranch bound f next nextPs C p
        | _ => false

theorem verifyFourCut_eq (n : Nat) (D : Nat → Nat) (cut : Nat) (allowBranch : Table → Bool) (bound : Int)
    (hc : 0 < cut) (hal : ∀ l : Table, cut < l.length → allowBranch l=true)
    (fuel : Nat) (left : Table) (ps : List Profile) (A : Triangle) (d : Int) :
    verifyFourCut n D cut allowBranch bound fuel left ps A d =
      verify n D bound allowBranch fuel left ps A d := by
  induction fuel generalizing left ps A d with
  | zero => rfl
  | succ f ih =>
    rw [verifyFourCut]
    split
    · rename_i h
      apply verifyAfterFour_eq
      · intro he
        simp [he] at h
        omega
      · intro t ht
        have hp : 0 < t.length := by cases t <;> simp_all
        apply hal
        simp only [List.length_append]
        omega
    · rw [verify]
      simp only [ih]

end ResistorTailFour

namespace ResistorFactored
open ResistorRows ResistorShared

abbrev Mark := Int × Bool

def selected (d : Int) (a : Mark) : Int := if a.2 then a.1-d else a.1

def offset (d : Int) (a b : Mark) : Int :=
  if a.2 then (if b.2 then a.1+b.1-d else b.1)
  else (if b.2 then a.1 else 0)

theorem numerator (p r d : Int) (a b : Mark) :
    p*r-selected d a*selected d b = (p*r-a.1*b.1)+offset d a b*d := by
  rcases a with ⟨a,f⟩
  rcases b with ⟨b,g⟩
  cases f <;> cases g <;> simp [selected,offset] <;> ring

def fixRow (d : Int) (a : Mark) (r : List Int) (xs : List Mark) : List Int :=
  List.zipWith (fun q b => q+offset d a b) r xs

def fix (d : Int) : List Mark → Triangle → Triangle
  | a::as, r::rs => fixRow d a r (a::as)::fix d as rs
  | _,_ => []

theorem rowEq (p d : Int) (hd : d≠0) (a : Mark) (T : List Int) (xs : List Mark) :
    ResistorShared.updateRow p (selected d a) d T (xs.map (selected d)) =
    (ResistorShared.updateRow p a.1 d T (xs.map Prod.fst)).map (fun r => fixRow d a r xs) := by
  induction T generalizing xs with
  | nil => cases xs <;> rfl
  | cons t ts ih =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      simp only [List.map_cons,ResistorShared.updateRow,numerator,Int.add_mul_ediv_right _ _ hd,ih]
      simp only [Int.add_mul,add_right_cancel_iff]
      split
      · cases ResistorShared.updateRow p a.1 d ts (List.map Prod.fst rest) <;> rfl
      · rfl

theorem updateEq (p d : Int) (hd : d≠0) (A : Triangle) (xs : List Mark) :
    ResistorShared.update p d (xs.map (selected d)) A =
      (ResistorShared.update p d (xs.map Prod.fst) A).map (fix d xs) := by
  induction A generalizing xs with
  | nil => cases xs <;> rfl
  | cons r rs ih =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      simp only [List.map_cons,ResistorShared.update]
      have hr := rowEq p d hd x r (x::rest)
      rw [List.map_cons,List.map_cons] at hr
      rw [hr,ih rest]
      cases ResistorShared.updateRow p x.1 d r (x.1::List.map Prod.fst rest) <;>
        cases ResistorShared.update p d (List.map Prod.fst rest) rs <;> rfl

def marks (i : Nat) (e : Row) (raw : List Int) : List Mark :=
  (raw.zipIdx (i+1)).map (fun (a,j) => (a,e.contains j))

theorem marks_fst (i : Nat) (e : Row) (raw : List Int) :
    (marks i e raw).map Prod.fst = raw := by
  simp [marks,List.map_map,Function.comp_def]

theorem marks_selected (i : Nat) (d : Int) (e : Row) (raw : List Int) :
    (marks i e raw).map (selected d) = ResistorShared.correct i d e raw := by
  simp [marks,selected,ResistorShared.correct,List.map_map,Function.comp_def]

theorem updateCorrect (s : Nat) (p d : Int) (e : Row) (raw : List Int) (A : Triangle)
    (hd : d≠0) :
    ResistorShared.update p d (ResistorShared.correct s d e raw) A =
      (ResistorShared.update p d raw A).map (fix d (marks s e raw)) := by
  rw [← marks_selected,updateEq _ _ hd, marks_fst]

end ResistorFactored

namespace ResistorFactored
open ResistorRows ResistorShared ResistorFastProfiles

def verifyTail (bound : Int) : Nat → Nat → List Profile → Triangle → Int → Bool
  | 0, _, _, _, prev => decide (prev ≤ bound)
  | f+1, s, ps, A, prev =>
    if f=3 then decide (0 < prev) && ResistorTailFour.finishProfiles bound ps A prev else
    match A with
    | (p::raw)::B =>
      if p=0 then allRows f ps (fun e =>
        (ResistorShared.correct s prev e raw).all (·==0) && decide (0≤bound))
      else if prev=0 then allRows f ps (fun _ => false)
      else
        match ResistorShared.update p prev raw B with
        | none => allRows f ps (fun _ => false)
        | some base => allRows f ps fun e =>
          verifyTail bound f (s+1) (advance e ps) (fix prev (marks s e raw) base) p
    | _ => allRows f ps (fun _ => false)

theorem verifyTail_eq (bound : Int) (fuel s : Nat) (ps : List Profile) (A : Triangle) (d : Int) :
    verifyTail bound fuel s ps A d = ResistorTailFour.verifyAfterFour bound fuel s ps A d := by
  induction fuel generalizing s ps A d with
  | zero => rfl
  | succ f ih =>
    simp only [verifyTail,ResistorTailFour.verifyAfterFour]
    split
    · rfl
    · cases A with
      | nil => rfl
      | cons row B =>
        cases row with
        | nil => rfl
        | cons p raw =>
          by_cases hp : p=0
          · simp [hp]
          · by_cases hd : d=0
            · simp [hp,hd]
            · simp only [hp,hd,if_false]
              cases h : ResistorShared.update p d raw B <;> simp only [h] <;> congr 1 <;>
                funext e <;> rw [updateCorrect _ _ _ _ _ _ hd,h] <;> simp [ih]

end ResistorFactored

namespace ResistorFactored
open ResistorRows ResistorShared ResistorFastProfiles ResistorTailFour

def verifyCut (n : Nat) (D : Nat → Nat) (cut : Nat) (allowBranch : Table → Bool) (bound : Int) :
    Nat → Table → List Profile → Triangle → Int → Bool
  | 0, _, _, _, d => decide (d ≤ bound)
  | f+1, left, ps, A, d =>
    if cut ≤ left.length then verifyTail bound (f+1) left.length ps A d else
    if f=3 ∧ left.isEmpty=false then decide (0<d) && ResistorTailFour.finishProfiles bound ps A d else
    allRows f ps fun e =>
      let next := left++[e]
      if !allowBranch next then true else
      let nextPs := advance e ps
      if left.isEmpty then verifyCut n D cut allowBranch bound f next nextPs A d else
        match A with
        | (p::raw)::B =>
          let col := ResistorShared.correct left.length d e raw
          if p=0 then (col.all (·==0)) && decide (0≤bound)
          else if d=0 then false else
            match ResistorShared.update p d col B with
            | none => false
            | some C => verifyCut n D cut allowBranch bound f next nextPs C p
        | _ => false

theorem verifyCut_eq (n : Nat) (D : Nat → Nat) (cut : Nat) (allowBranch : Table → Bool)
    (bound : Int) (fuel : Nat) (left : Table) (ps : List Profile) (A : Triangle) (d : Int) :
    verifyCut n D cut allowBranch bound fuel left ps A d =
      ResistorTailFour.verifyFourCut n D cut allowBranch bound fuel left ps A d := by
  induction fuel generalizing left ps A d with
  | zero => rfl
  | succ f ih =>
    simp only [verifyCut,ResistorTailFour.verifyFourCut,verifyTail_eq,ih]

end ResistorFactored

namespace ResistorSplitBucket
open ResistorRows ResistorCertificate ResistorBuckets A340708F

def heavy (k : Nat) : Bool := [0,7,10,19,21,25,30,32,37,38,45,46].contains k

def subBins (k : Nat) : Nat := if heavy k then 3 else 1

theorem subBins_pos (k : Nat) : 0 < subBins k := by
  unfold subBins
  split <;> decide

def subTag (k : Nat) (left : Table) : Nat :=
  (2 * rowTag (left[1]?.getD []) + rowTag (left[3]?.getD [])) % subBins k

def allowSplit (n : Nat) (D : Nat → Nat) (depth k j : Nat) (left : Table) : Bool :=
  allowBucket n D depth 47 k left &&
    (!heavy k || left.length != 4 || subTag k left == j)

theorem subAdmit {n : Nat} (M : Grid n) (D : Nat → Nat) (depth : Nat)
    (G : Nat → Nat → Bool) (sym : ∀ a b, G a b=G b a)
    (diag : ∀ a : Fin n, G a a=false)
    (rel : ∀ a b : Fin n, M a b=bit (G a b))
    (hmax : ∀ q : Equiv.Perm (Fin n), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M) :
    ∀ s ≤ n, allowSplit n D depth (tag ((tab n G).take 3) 47)
      (subTag (tag ((tab n G).take 3) 47) ((tab n G).take 4)) ((tab n G).take s) = true := by
  intro s hs
  have hlen : ((tab n G).take s).length = s := by simp [tab, Nat.min_eq_left hs]
  unfold allowSplit
  rw [admit_sound M D depth 47 G sym diag rel hmax s hs, hlen]
  by_cases h : s=4 <;> simp [h]

end ResistorSplitBucket

namespace ResistorCertificate
open ResistorRows Matrix ResistorShared
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem bound_of_split_four (m : Nat) (D : Nat → Nat) (bound : Int)
    (w : V → V → Nat) (A : Finset V) (g : V) (hg : g ∈ A) (sw : A340708F.Symm w)
    (hS : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → w a b ≤ 1)
    (hd : (Finset.univ.val.map (fun a : Fin (m+2) => D a)) = A.val.map (A340708F.deg w A))
    (depth : Nat)
    (good : ∀ (k : Fin 47) (j : Fin (ResistorSplitBucket.subBins k)),
      ResistorTailFour.certifyFour (m+2) D bound
        (ResistorSplitBucket.allowSplit (m+2) D depth k j) = true) :
    A340708F.tau w A g ≤ bound := by
  obtain ⟨e,he⟩ := relabel_on_finset A (fun a : Fin (m+2) => D a) (A340708F.deg w A) hd
  obtain ⟨p,hp,hmax,hlex⟩ := choose_canonical_max (gridOf w e) (fun a => D a)
  let ep := p.trans e
  let M := gridOf w ep
  have hd' : ∀ a : Fin (m+2), A340708F.deg w A (ep a) = D a :=
    fun a => (he (p a)).trans (hp a)
  have hm : ∀ a b, M a b ≤ 1 := by
    intro a b
    by_cases h : a=b
    · simp [M,gridOf,h]
    · have hn : (ep a).val ≠ (ep b).val := fun h' => h (ep.injective (Subtype.ext h'))
      simpa [M,gridOf,h] using hS (ep a).val (ep a).prop (ep b).val (ep b).prop hn
  have hsM : ∀ a b, M a b = M b a := by
    intro a b
    simp [M,gridOf,eq_comm,sw (ep a).val (ep b).val]
  have hdM : ∀ a, M a a = 0 := by simp [M,gridOf]
  have hM : reorder (gridOf w e) p = M := by
    funext a b
    by_cases h : a=b
    · subst b
      simp [M,ep,reorder,gridOf]
    · have hp' : p a ≠ p b := fun x => h (p.injective x)
      simp [M,ep,reorder,gridOf,h,hp']
  rw [hM] at hlex
  have hloc : ∀ q : Equiv.Perm (Fin (m+2)), (∀ a, D (q a)=D a) → key (reorder M q) ≤ key M := by
    intro q hq
    rw [← hM]
    exact hmax (q.trans p) (fun a => (hp (q a)).trans (hq a))
  have hG := boolGrid_canon M D hm hlex
  have hcount := boolGrid_degree M D hm (fun a => (gridOf_degree w ep a).trans (hd' a))
  have hGs := boolGrid_symm M hsM
  have hGd := boolGrid_diag M hdM
  let k : Fin 47 := ⟨ResistorBuckets.tag ((tab (m+2) (boolGrid M)).take 3) 47,
    ResistorBuckets.select (by decide : 0 < 47) (boolGrid M)⟩
  let j : Fin (ResistorSplitBucket.subBins k) := ⟨
    ResistorSplitBucket.subTag k ((tab (m+2) (boolGrid M)).take 4),
    Nat.mod_lt _ (ResistorSplitBucket.subBins_pos k)⟩
  have h_admit : ∀ s ≤ m+2, ResistorSplitBucket.allowSplit (m+2) D depth k j
      ((tab (m+2) (boolGrid M)).take s) = true :=
    ResistorSplitBucket.subAdmit M D depth (boolGrid M) hGs (fun a => hGd a a.isLt)
      (fun a b => (boolGrid_cast M hm a b).symm) hloc
  have hc := ResistorTailFour.certify_four_sound (m+2) m D bound (boolGrid M)
    (ResistorSplitBucket.allowSplit (m+2) D depth k j) h_admit hGs hGd hcount hG rfl (good k j)
  rw [init_realized (m+2) (m+1) D (boolGrid M) rfl hGd] at hc
  rw [tau_gridOf w ep g hg sw D hd' hS]
  exact hc




end ResistorCertificate

namespace ResistorSplitFinite
open ResistorRows ResistorShared ResistorCertificate ResistorSplitBucket

def seq11 : List Nat := [4,4,4,4,4,3,3,3,3,3,3]
def D11 : Nat → Nat := ResistorListBridge.lookup seq11

def test11 (k j : Nat) : Bool :=
  ResistorFactored.verifyCut 11 D11 4 (allowSplit 11 D11 4 k j) 21952
    11 [] (ResistorFastProfiles.initProfiles 11 D11 []) (init 11 D11) 1

theorem exactFrom (cert : ∀ (k : Fin 47) (j : Fin (subBins k)), test11 k j = true) :
    OMA.R_oeis_a340708_R2_H2_R1.H1 := by
  intro V _ _ w A g sw hS hg p hp he
  have e : p=(44444333333,21952) := by simpa using hp
  subst p
  have hd : (seq11 : Multiset Nat) = (Nat.digits 10 44444333333 : Multiset Nat) :=
    by decide +kernel
  have hs := (ResistorListBridge.multiset_lookup seq11 11 (by decide)).trans (hd.trans he.symm)
  apply bound_of_split_four 9 D11 21952 w A g hg sw hS hs 4
  intro k j
  have h := cert k j
  have hal (l : ResistorRows.Table) (hl : 4 < l.length) : allowSplit 11 D11 4 k j l = true := by
    simp [allowSplit,ResistorBuckets.allowBucket,ResistorCertificate.depthCheck,BlockMax.guard,
      show l.length ≠ 3 by omega, show l.length ≠ 4 by omega]
  have eq := ResistorTailFour.verifyFourCut_eq 11 D11 4
    (allowSplit 11 D11 4 k j) 21952 (by decide) hal
    11 [] (ResistorFastProfiles.initProfiles 11 D11 []) (init 11 D11) 1
  unfold test11 at h
  rw [ResistorFactored.verifyCut_eq,eq] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_0_0 : test11 0 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_0_1 : test11 0 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_0_2 : test11 0 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_1_0 : test11 1 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_2_0 : test11 2 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_3_0 : test11 3 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_4_0 : test11 4 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_5_0 : test11 5 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_6_0 : test11 6 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_7_0 : test11 7 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_7_1 : test11 7 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_7_2 : test11 7 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_8_0 : test11 8 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_9_0 : test11 9 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_10_0 : test11 10 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_10_1 : test11 10 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_10_2 : test11 10 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_11_0 : test11 11 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_12_0 : test11 12 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_13_0 : test11 13 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_14_0 : test11 14 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_15_0 : test11 15 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_16_0 : test11 16 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_17_0 : test11 17 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_18_0 : test11 18 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_19_0 : test11 19 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_19_1 : test11 19 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_19_2 : test11 19 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_20_0 : test11 20 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_21_0 : test11 21 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_21_1 : test11 21 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_21_2 : test11 21 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_22_0 : test11 22 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_23_0 : test11 23 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_24_0 : test11 24 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_25_0 : test11 25 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_25_1 : test11 25 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_25_2 : test11 25 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_26_0 : test11 26 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_27_0 : test11 27 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_28_0 : test11 28 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_29_0 : test11 29 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_30_0 : test11 30 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_30_1 : test11 30 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_30_2 : test11 30 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_31_0 : test11 31 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_32_0 : test11 32 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_32_1 : test11 32 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_32_2 : test11 32 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_33_0 : test11 33 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_34_0 : test11 34 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_35_0 : test11 35 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_36_0 : test11 36 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_37_0 : test11 37 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_37_1 : test11 37 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_37_2 : test11 37 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_38_0 : test11 38 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_38_1 : test11 38 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_38_2 : test11 38 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_39_0 : test11 39 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_40_0 : test11 40 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_41_0 : test11 41 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_42_0 : test11 42 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_43_0 : test11 43 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_44_0 : test11 44 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_45_0 : test11 45 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_45_1 : test11 45 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_45_2 : test11 45 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_46_0 : test11 46 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_46_1 : test11 46 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_46_2 : test11 46 2 = true := by decide +kernel

theorem allChecks (k : Fin 47) (j : Fin (subBins k)) : test11 k j = true := by
  fin_cases k
  · change Fin 3 at j
    fin_cases j
    · exact check_0_0
    · exact check_0_1
    · exact check_0_2
  · change Fin 1 at j
    fin_cases j
    · exact check_1_0
  · change Fin 1 at j
    fin_cases j
    · exact check_2_0
  · change Fin 1 at j
    fin_cases j
    · exact check_3_0
  · change Fin 1 at j
    fin_cases j
    · exact check_4_0
  · change Fin 1 at j
    fin_cases j
    · exact check_5_0
  · change Fin 1 at j
    fin_cases j
    · exact check_6_0
  · change Fin 3 at j
    fin_cases j
    · exact check_7_0
    · exact check_7_1
    · exact check_7_2
  · change Fin 1 at j
    fin_cases j
    · exact check_8_0
  · change Fin 1 at j
    fin_cases j
    · exact check_9_0
  · change Fin 3 at j
    fin_cases j
    · exact check_10_0
    · exact check_10_1
    · exact check_10_2
  · change Fin 1 at j
    fin_cases j
    · exact check_11_0
  · change Fin 1 at j
    fin_cases j
    · exact check_12_0
  · change Fin 1 at j
    fin_cases j
    · exact check_13_0
  · change Fin 1 at j
    fin_cases j
    · exact check_14_0
  · change Fin 1 at j
    fin_cases j
    · exact check_15_0
  · change Fin 1 at j
    fin_cases j
    · exact check_16_0
  · change Fin 1 at j
    fin_cases j
    · exact check_17_0
  · change Fin 1 at j
    fin_cases j
    · exact check_18_0
  · change Fin 3 at j
    fin_cases j
    · exact check_19_0
    · exact check_19_1
    · exact check_19_2
  · change Fin 1 at j
    fin_cases j
    · exact check_20_0
  · change Fin 3 at j
    fin_cases j
    · exact check_21_0
    · exact check_21_1
    · exact check_21_2
  · change Fin 1 at j
    fin_cases j
    · exact check_22_0
  · change Fin 1 at j
    fin_cases j
    · exact check_23_0
  · change Fin 1 at j
    fin_cases j
    · exact check_24_0
  · change Fin 3 at j
    fin_cases j
    · exact check_25_0
    · exact check_25_1
    · exact check_25_2
  · change Fin 1 at j
    fin_cases j
    · exact check_26_0
  · change Fin 1 at j
    fin_cases j
    · exact check_27_0
  · change Fin 1 at j
    fin_cases j
    · exact check_28_0
  · change Fin 1 at j
    fin_cases j
    · exact check_29_0
  · change Fin 3 at j
    fin_cases j
    · exact check_30_0
    · exact check_30_1
    · exact check_30_2
  · change Fin 1 at j
    fin_cases j
    · exact check_31_0
  · change Fin 3 at j
    fin_cases j
    · exact check_32_0
    · exact check_32_1
    · exact check_32_2
  · change Fin 1 at j
    fin_cases j
    · exact check_33_0
  · change Fin 1 at j
    fin_cases j
    · exact check_34_0
  · change Fin 1 at j
    fin_cases j
    · exact check_35_0
  · change Fin 1 at j
    fin_cases j
    · exact check_36_0
  · change Fin 3 at j
    fin_cases j
    · exact check_37_0
    · exact check_37_1
    · exact check_37_2
  · change Fin 3 at j
    fin_cases j
    · exact check_38_0
    · exact check_38_1
    · exact check_38_2
  · change Fin 1 at j
    fin_cases j
    · exact check_39_0
  · change Fin 1 at j
    fin_cases j
    · exact check_40_0
  · change Fin 1 at j
    fin_cases j
    · exact check_41_0
  · change Fin 1 at j
    fin_cases j
    · exact check_42_0
  · change Fin 1 at j
    fin_cases j
    · exact check_43_0
  · change Fin 1 at j
    fin_cases j
    · exact check_44_0
  · change Fin 3 at j
    fin_cases j
    · exact check_45_0
    · exact check_45_1
    · exact check_45_2
  · change Fin 3 at j
    fin_cases j
    · exact check_46_0
    · exact check_46_1
    · exact check_46_2

end ResistorSplitFinite

theorem OMA.solution : OMA.R_oeis_a340708_R2_H2_R1.H1 :=
  ResistorSplitFinite.exactFrom ResistorSplitFinite.allChecks
