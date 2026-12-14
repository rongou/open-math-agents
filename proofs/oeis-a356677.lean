import OMAStatements.S_oeis_a356677
-- OEIS A356677 (Sudharsan Rajendiran); formalization after Berera et al., arXiv:2210.00508.
namespace OMA.S_oeis_a356677

namespace UnitedLeft
theorem ends_mono (k : ℕ) (w : List ℕ) (h : EndsSq w) : EndsSq (k::w) := by
  obtain ⟨l,hl,hw,he⟩ := h
  refine ⟨l, hl, by simp; omega, ?_⟩
  simp only [List.length_cons]
  rw [show w.length + 1 - l = (w.length - l)+1 by omega,
    show w.length + 1 - 2*l = (w.length - 2*l)+1 by omega]
  simpa using he
theorem ends_new (k : ℕ) (w : List ℕ) (h : EndsSq (k::w)) (hw : ¬ EndsSq w) :
    ∃ l, 0 < l ∧ 2*l = w.length+1 ∧ w.drop (l-1) = (k::w).take l := by
  obtain ⟨l,hl,hn,he⟩ := h
  simp only [List.length_cons] at hn he
  by_cases ha : 2*l ≤ w.length
  · exfalso; apply hw; refine ⟨l,hl,ha,?_⟩
    rw [show w.length+1-l = (w.length-l)+1 by omega,
      show w.length+1-2*l = (w.length-2*l)+1 by omega] at he
    simpa using he
  · refine ⟨l,hl,by omega,?_⟩
    rw [show w.length+1-l = (l-1)+1 by omega, show w.length+1-2*l=0 by omega] at he
    simpa using he
def Good (k : ℕ) (w : List ℕ) : Prop := ∀ j, w[j]? = some k → w[j+1]? ≠ some 1
theorem safe_prepend {k : ℕ} {w : List ℕ} (hk : 2 < k) (h1 : w[0]? = some 1) (hg : Good k w) (hs : ¬ EndsSq w) : ¬ EndsSq (k::w) := by
  intro h
  obtain ⟨l,hl,_,he⟩ := ends_new k w h hs
  have ha := congrArg (fun z : List ℕ => z[0]?) he
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_take_of_lt hl, List.getElem?_cons_zero] at ha
  have hl2 : 1 < l := by
    by_contra! hn
    have : l=1 := by omega
    subst l; simp at ha; rw [h1] at ha; simp at ha; omega
  have hb := congrArg (fun z : List ℕ => z[1]?) he
  simp only [List.getElem?_drop, List.getElem?_take_of_lt hl2, List.getElem?_cons_succ] at hb
  exact hg _ ha (hb.trans h1)
theorem next_ok (w : List ℕ) : ¬ EndsSq (w ++ [next w]) := by
  apply Nat.sInf_mem (s := {m : ℕ | ¬ EndsSq (w ++ [m])})
  refine ⟨w.sum + 1, ?_⟩
  intro ⟨l, hl, hn, he⟩
  simp only [List.length_append, List.length_singleton] at he hn
  have e := congrArg (fun t : List ℕ => t[l-1]?) he
  rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop] at e
  rw [show w.length+1-l+(l-1)=w.length by omega, List.getElem?_append_right (by omega), Nat.sub_self] at e
  rw [List.getElem?_append_left (by omega)] at e
  simp only [List.getElem?_cons_zero] at e
  have hh := List.mem_of_getElem? e.symm
  have := List.le_sum_of_mem hh
  omega
theorem next_cons_eq {w : List ℕ} {k : ℕ} (hs : ¬ EndsSq (k::(w ++ [next w]))) : next (k::w) = next w := by
  apply le_antisymm
  · exact Nat.sInf_le (s := {m : ℕ | ¬ EndsSq ((k::w) ++ [m])}) hs
  · apply Nat.sInf_le (s := {m : ℕ | ¬ EndsSq (w ++ [m])})
    intro he; exact next_ok (k::w) (ends_mono k _ he)
theorem len_one (n : ℕ) : (word [1] n).length = n+1 := by
  induction n with | zero => rfl | succ n ih => simp [word, ih]
theorem first_one (n : ℕ) : (word [1] n)[0]? = some 1 := by
  induction n with | zero => rfl | succ n ih => rw [word, List.getElem?_append_left (show 0 < (word [1] n).length by rw [len_one]; omega)]; exact ih
theorem of_good (HG : ∀ k, 2 < k → ∀ n, Good k (word [1] n)) : ∀ k : ℕ, 2 < k → ∀ i, s [k,1] (i+1) = s [1] i := by
  intro k hk
  have he : ∀ n, word [k,1] n = k :: word [1] n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      have h := safe_prepend hk (first_one (n+1)) (HG _ hk _) (next_ok (word [1] n))
      simp only [word, ih, next_cons_eq h, List.cons_append]
  intro i
  simp only [s, he, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [word, List.getElem?_append_left (by rw [len_one]; omega)]

def scan : ℕ → List ℕ → Bool
  | _, [] => true
  | p, x::w => (!(decide (2 < p) && decide (x = 1))) && scan x w
theorem scan_cat {u v : List ℕ} {p : ℕ} (hu : scan p u) (hv : ∀ q, scan q v) : scan p (u++v) := by
  induction u generalizing p with
  | nil => exact hv p
  | cons a u ih => simp only [List.cons_append, scan, Bool.and_eq_true] at hu ⊢; exact ⟨hu.1, ih hu.2⟩
theorem scan_good {u : List ℕ} {p k : ℕ} (hs : scan p u) (hk : 2 < k) : Good k u := by
  induction u generalizing p with
  | nil => simp [Good]
  | cons a w ih =>
    simp only [scan, Bool.and_eq_true] at hs
    intro j hj; cases j with
    | zero => simp at hj; subst a; cases w with
              | nil => simp
              | cons b w => simp [scan, hk] at hs; simpa using hs.2.1
    | succ j => exact ih hs.2 j hj
def pairs : List ℕ → List ℕ
  | [] => []
  | x::xs => 0::(x+1)::pairs xs
theorem scan_pairs (p) (xs) : scan p (pairs xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simpa [pairs, scan] using ih (x+1)
def liftLast (xs : List ℕ) := xs.modifyLast (·+1)
def ruler : ℕ → List ℕ
  | 0 => [0]
  | n+1 => pairs (ruler n)
def positiveCode (b : List ℕ) : ℕ → List ℕ
  | 0 => let h := b ++ ruler 3; h ++ [0,1,2,0,1] ++ h
  | n+1 => let h := liftLast (positiveCode b n) ++ ruler (n+4); h ++ [0,1,2,0,1] ++ h
def morph (z b : List ℕ) : ℕ → List ℕ
  | 0 => z
  | n+1 => pairs (positiveCode b n)
theorem scan_morphic (p) (z b u : List ℕ) (hz : ∀ q, scan q z) : scan p (u.flatMap (morph z b)) := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons]; apply scan_cat _ ih
    cases a with
    | zero => exact hz p
    | succ n => exact scan_pairs p _
theorem scan_of_prefix {a b : List ℕ} {p} (h : a <+: b) (hs : scan p b) : scan p a := by
  obtain ⟨t,rfl⟩ := h
  induction a generalizing p with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, scan, Bool.and_eq_true] at hs ⊢; exact ⟨hs.1, ih hs.2⟩

def Peak (w : List ℕ) (m : ℕ) := ∃ u, w = u ++ [m] ∧ ∀ x ∈ u, x ≤ m
theorem pk_mem {w m} (h : Peak w m) : ∀ x ∈ w, x ≤ m := by
  obtain ⟨u,rfl,hu⟩ := h
  intro x hx; simp at hx; rcases hx with hx | rfl; exact hu _ hx; rfl
theorem pk_app {u v : List ℕ} {m} (hu : ∀ x ∈ u, x ≤ m) (hv : Peak v m) : Peak (u++v) m := by
  obtain ⟨t,rfl,ht⟩ := hv
  exact ⟨u++t, by simp, by intro x hx; exact (List.mem_append.mp hx).elim (hu x) (ht x)⟩
theorem pairs_app (u v : List ℕ) : pairs (u++v) = pairs u ++ pairs v := by
  induction u with | nil => rfl | cons x xs ih => simp [pairs,ih]
theorem pairs_le {u : List ℕ} {m} (hu : ∀ x ∈ u, x ≤ m) : ∀ x ∈ pairs u, x ≤ m+1 := by
  induction u with
  | nil => simp [pairs]
  | cons x xs ih => simp only [List.mem_cons, forall_eq_or_imp] at hu; simpa [pairs] using And.intro hu.1 (ih hu.2)
theorem pk_pairs {u m} (h : Peak u m) : Peak (pairs u) (m+1) := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨pairs v ++ [0], ?_, ?_⟩
  · simp [pairs_app,pairs]
  · intro x hx; simp at hx; rcases hx with hx | rfl; exact pairs_le hv _ hx; omega
theorem pk_ruler (n) : Peak (ruler n) n := by
  induction n with | zero => exact ⟨[], rfl, by simp⟩ | succ n ih => exact pk_pairs ih
theorem pk_lift {u m} (h : Peak u m) : Peak (liftLast u) (m+1) := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨v, ?_, fun x hx => Nat.le_succ_of_le (hv x hx)⟩
  exact List.modifyLast_concat _ _ _
theorem pk_code {b : List ℕ} (hb : ∀ x ∈ b, x ≤ 3) (n) : Peak (positiveCode b n) (n+3) := by
  induction n with
  | zero =>
    have hh := pk_app hb (pk_ruler 3)
    apply pk_app _ hh
    intro x hx; rcases List.mem_append.mp hx with hx | hx
    · exact pk_mem hh _ hx
    · simp at hx; omega
  | succ n ih =>
    have hh := pk_app (pk_mem (pk_lift ih)) (pk_ruler (n+4))
    apply pk_app _ hh
    simp only [List.mem_append, forall_eq_or_imp, List.mem_cons,List.not_mem_nil, or_false]
    intro x hx
    rcases hx with hx | hx
    · exact pk_mem hh x (List.mem_append.mpr hx)
    · rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
theorem pk_morph {b : List ℕ} (hb : ∀ x ∈ b, x ≤ 3) (z n) : Peak (morph z b (n+1)) (n+4) := pk_pairs (pk_code hb n)

theorem lift_cat (u v : List ℕ) (h : v ≠ []) : liftLast (u ++ v) = u ++ liftLast v := List.modifyLast_append_of_right_ne_nil _ _ _ h
theorem lift_pairs (w : List ℕ) : liftLast (pairs w) = pairs (liftLast w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x ih =>
    rw [pairs_app, lift_cat _ _ (by simp [pairs]), show liftLast (u ++ [x]) = u ++ [x+1] from List.modifyLast_concat _ _ _, pairs_app]; rfl
theorem ruler_double (n : ℕ) : ruler (n+1) = ruler n ++ liftLast (ruler n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairs (ruler (n+1)) = _
    conv_lhs => rw [ih, pairs_app, ← lift_pairs]
    rfl
theorem ruler_ne (n : ℕ) : ruler n ≠ [] := by
  obtain ⟨t,h,_⟩ := pk_ruler n; simp [h]
def big (b : List ℕ) (n : ℕ) := pairs (positiveCode b n)
def center : List ℕ := [0,1,0,2,0,3,0,1,0,2]
theorem big_step (b n) : big b (n+1) = (liftLast (big b n) ++ ruler (n+5)) ++ center ++ (liftLast (big b n) ++ ruler (n+5)) := by
  simp only [big, positiveCode,pairs_app, lift_pairs]; rfl
def rot : List ℕ := [0,1,0,2,0,1]

theorem border_all {b : List ℕ} (h : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big b 0) = u ++ v) (n : ℕ) :
    ∃ u v, ruler (n+5) = rot ++ v ∧ liftLast (big b n) = u ++ v := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u,v,hr,hb⟩ := ih
    let t := liftLast (ruler (n+5))
    refine ⟨((liftLast (big b n) ++ ruler (n+5)) ++ center) ++ u, v ++ t, ?_, ?_⟩
    · rw [ruler_double (n+5)]; unfold t; conv_lhs => lhs; rw [hr]
      simp
    · rw [big_step,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
      conv_lhs => rhs; lhs; rw [hb]
      simp [t]

theorem border_base (d : List ℕ) : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big (d ++ [2,0,1,0,3]) 0) = u ++ v := by
  let b := d ++ [2,0,1,0,3]
  let h := pairs b ++ ruler 4
  have e : big b 0 = (h ++ center) ++ h := by simp only [h,big,positiveCode,pairs_app]; rfl
  refine ⟨(h ++ center) ++ pairs d, pairs [2,0,1,0,3] ++ liftLast (ruler 4), by decide, ?_⟩
  change liftLast (big b 0) = _
  rw [e,lift_cat _ _ (by simp [h,ruler_ne]),show liftLast h = pairs b ++ liftLast (ruler 4) from lift_cat _ _ (ruler_ne _)]
  simp [b,pairs_app,List.append_assoc]
theorem ends_twice (p t : List ℕ) (h : t ≠ []) : EndsSq (p ++ t ++ t) := by
  refine ⟨t.length, by have := List.length_pos_iff.mpr h; omega, by simp; omega, ?_⟩
  simp only [List.length_append]
  rw [show p.length+t.length+t.length-t.length = (p++t).length by simp, List.drop_left,
    show p.length+t.length+t.length-2*t.length = p.length by omega, List.append_assoc,List.drop_left,List.take_left]
theorem blocked_rot (d : List ℕ) (n : ℕ) : EndsSq ((liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)) ++ rot) := by
  obtain ⟨u,v,hr,hb⟩ := border_all (border_base d) n
  rw [hr,hb]; simpa only [List.append_assoc] using ends_twice u (v++rot) (by simp [rot])

theorem border_sharp {b : List ℕ} (h : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big b 0) = u ++ (2::v)) (n : ℕ) :
    ∃ u v, ruler (n+5) = rot ++ v ∧ liftLast (big b n) = u ++ (2::v) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u,v,hr,hb⟩ := ih
    let t := liftLast (ruler (n+5))
    refine ⟨((liftLast (big b n) ++ ruler (n+5)) ++ center) ++ u, v ++ t, ?_, ?_⟩
    · rw [ruler_double (n+5)]; unfold t; conv_lhs => lhs; rw [hr]
      simp
    · rw [big_step,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
      conv_lhs => rhs; lhs; rw [hb]
      simp [t]

theorem base_sharp (d : List ℕ) : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big (d ++ [1,2,0,1,0,3]) 0) = u ++ (2::v) := by
  let b := d ++ [1,2,0,1,0,3]
  let h := pairs b ++ ruler 4
  have e : big b 0 = (h ++ center) ++ h := by simp only [h,big,positiveCode,pairs_app]; rfl
  refine ⟨((h ++ center) ++ pairs d) ++ [0], pairs [2,0,1,0,3] ++ liftLast (ruler 4), by decide, ?_⟩
  change liftLast (big b 0) = _
  rw [e,lift_cat _ _ (by simp [h,ruler_ne]),show liftLast h = pairs b ++ liftLast (ruler 4) from lift_cat _ _ (ruler_ne _)]
  simp [b,pairs_app,List.append_assoc,pairs]
theorem not_suffix (d : List ℕ) (n : ℕ) : ¬ ruler (n+5) <:+ liftLast (big (d++[1,2,0,1,0,3]) n) := by
  obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
  rintro ⟨p,he⟩
  rw [hr,hb] at he
  have e : (p ++ rot) ++ v = (u ++ [2]) ++ v := by simpa [List.append_assoc] using he
  have hh := congrArg List.getLast? (List.append_cancel_right e)
  simp [rot] at hh

def NoSq (w : List ℕ) := ∀ a p : ℕ, 0 < p → a+2*p ≤ w.length →
  (∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) → False
theorem cross37 {u v : List ℕ} (hu : NoSq u) (hv : NoSq v) {a p : ℕ}
    (hp : 0 < p) (hb : a+2*p ≤ (u++v).length)
    (h : ∀ i, a ≤ i → i < a+p → (u++v)[i]? = (u++v)[i+p]?) : a < u.length ∧ u.length < a+2*p := by
  simp only [List.length_append] at hb
  constructor
  · by_contra! ha
    apply hv (a-u.length) p hp (by omega)
    intro i hi hj
    have e := h (u.length+i) (by omega) (by omega)
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at e
    simpa [Nat.add_assoc] using e
  · by_contra! ha
    apply hu a p hp ha
    intro i hi hj
    simpa only [List.getElem?_append_left (show i < u.length by omega),List.getElem?_append_left (show i+p < u.length by omega)] using h i hi hj
theorem paired37 {w : List ℕ} {a p j : ℕ} (hp : 0 < p) (hj : a ≤ j) (hk : j < a+2*p)
    (h : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) :
    ∃ i, a ≤ i ∧ i < a+2*p ∧ (i+p=j ∨ j+p=i) ∧ w[i]? = w[j]? := by
  by_cases e : j < a+p
  · exact ⟨j+p,by omega,by omega,Or.inr rfl,(h j hj e).symm⟩
  · refine ⟨j-p,by omega,by omega,Or.inl (by omega),?_⟩
    simpa only [Nat.sub_add_cancel (show p ≤ j by omega)] using h (j-p) (by omega) (by omega)
theorem marker_join {u v : List ℕ} {m : ℕ} (hu : NoSq u) (hv : NoSq v)
    (eu : u.length ≠ 0) (ev : v.length ≠ 0)
    (endU : (u++v)[u.length-1]? = some m)
    (onlyM : ∀ i, (u++v)[i]? = some m → i+1=u.length ∨ i+1=u.length+v.length)
    (hn : ¬ v <:+ u) : NoSq (u++v) := by
  intro a p hp hb h
  obtain ⟨hl,hr⟩ := cross37 hu hv hp hb h
  obtain ⟨j,hj,hk,dist,eq⟩ := paired37 (j:=u.length-1) hp (by omega) (by omega) h
  have he := onlyM j (eq.trans endU)
  simp only [List.length_append] at hb
  have per : p=v.length := by omega
  have mid : a+p=u.length := by omega
  apply hn
  have aux : u.drop a = v := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < p
    · have e := h (a+i) (by omega) (by omega)
      rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show a+i+p-u.length=i by omega] at e
      simpa only [List.getElem?_drop] using e
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  exact aux ▸ List.drop_suffix a u

def TopEnd (w : List ℕ) (m : ℕ) := ∃ t, w=t++[m] ∧ ∀ x ∈ t, x < m
theorem top_at {w m} (h : TopEnd w m) : w[w.length-1]? = some m := by
  obtain ⟨t,rfl,_⟩ := h; simp
theorem top_only {w m} (h : TopEnd w m) {i : ℕ} (e : w[i]? = some m) : i+1=w.length := by
  obtain ⟨t,rfl,ht⟩ := h
  by_cases hi : i<t.length
  · rw [List.getElem?_append_left hi] at e
    exact False.elim ((Nat.lt_irrefl _) (ht _ (List.mem_of_getElem? e)))
  · by_contra hn
    simp only [List.length_append,List.length_singleton] at hn
    rw [List.getElem?_eq_none (by simp; omega)] at e; contradiction
theorem top_ruler (n : ℕ) : TopEnd (ruler n) n := by
  induction n with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,hh⟩ := ih
    rw [ruler_double,ht,show liftLast (t++[n]) = t++[n+1] from List.modifyLast_concat _ _ _]
    refine ⟨(t++[n])++t,by simp,?_⟩
    intro x hx; simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with (h|rfl)|h <;> first | omega | exact Nat.lt_succ_of_lt (hh _ h)
theorem single_join {u v : List ℕ} {m} (hu : NoSq u) (hv : NoSq v) (top : TopEnd u m) (absent : m ∉ v) : NoSq (u++v) := by
  intro a p hp hb h
  obtain ⟨hl,hr⟩ := cross37 hu hv hp hb h
  obtain ⟨i,_,_,dist,eq⟩ := paired37 (j:=u.length-1) hp (by omega) (by omega) h
  rw [List.getElem?_append_left (show u.length-1 < u.length by omega),top_at top] at eq
  by_cases hi : i<u.length
  · rw [List.getElem?_append_left hi] at eq; have := top_only top eq; omega
  · rw [List.getElem?_append_right (by omega)] at eq; exact absent (List.mem_of_getElem? eq)
theorem raise_safe {t : List ℕ} {m : ℕ} (h : NoSq (t++[m])) (hn : m+1 ∉ t) : NoSq (t++[m+1]) := by
  intro a p hp hb eq
  simp only [List.length_append,List.length_singleton] at hb
  by_cases e : a+2*p ≤ t.length
  · apply h a p hp (by simp; omega)
    intro i ha hi
    simpa only [List.getElem?_append_left (show i<t.length by omega),List.getElem?_append_left (show i+p<t.length by omega)] using eq i ha hi
  · have hh := eq (t.length-p) (by omega) (by omega)
    rw [show t.length-p+p=t.length by omega,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega)] at hh
    simp at hh; exact hn (List.mem_of_getElem? hh)
theorem ruler_safe (n : ℕ) : NoSq (ruler n) := by
  induction n with
  | zero => intro a p hp hb; change a+2*p ≤ 1 at hb; omega
  | succ n ih =>
    rw [ruler_double]
    refine single_join ih ?_ (top_ruler n) ?_
    all_goals obtain ⟨t,ht,hh⟩ := top_ruler n; rw [ht, show liftLast (t++[n]) = t++[n+1] from List.modifyLast_concat _ _ _]
    · rw [ht] at ih; apply raise_safe ih; intro hm; have := hh _ hm; omega
    · simp; intro hm; exact (Nat.lt_irrefl _) (hh _ hm)

theorem join_tops {u v : List ℕ} {m : ℕ} (hu : NoSq u) (hv : NoSq v)
    (ht : TopEnd u m) (hs : TopEnd v m) (hn : ¬ v <:+ u) : NoSq (u++v) := by
  have eu : u.length ≠ 0 := by obtain ⟨t,rfl,_⟩ := ht; simp
  have ev : v.length ≠ 0 := by obtain ⟨t,rfl,_⟩ := hs; simp
  refine marker_join (m:=m) hu hv eu ev ?_ ?_ hn
  · rw [List.getElem?_append_left (by omega),top_at ht]
  · intro i hi; by_cases e : i < u.length
    · rw [List.getElem?_append_left e] at hi; exact Or.inl (top_only ht hi)
    · rw [List.getElem?_append_right (by omega)] at hi; have := top_only hs hi; right; omega
theorem stepOne37 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
    (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
    NoSq ((center ++ liftLast (big (d++[1,2,0,1,0,3]) n)) ++ ruler (n+5)) := by
  refine join_tops ih (ruler_safe _) ?_ (top_ruler _) ?_
  · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
    change big _ n = _ at e
    rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
    refine ⟨center++t, by simp, ?_⟩
    intro x hx; rcases List.mem_append.mp hx with h|h
    · simp [center] at h; omega
    · have := ht x h; omega
  · obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
    rintro ⟨p,he⟩; rw [hr,hb] at he
    have e : (p ++ rot) ++ v = ((center ++ u) ++ [2]) ++ v := by simpa [List.append_assoc] using he
    have hh := congrArg List.getLast? (List.append_cancel_right e); simp [rot] at hh

theorem two_defects {w : List ℕ} {a p j t : ℕ}
    (h : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?)
    (m1 : a ≤ j) (m2 : j < a+p) (before : t ≤ j) (after : j ≤ t+p)
    (d1 : w[t]? ≠ w[t+p]?) (d2 : w[t+p]? ≠ w[t+p+p]?) : False := by
  by_cases e : a ≤ t
  · exact d1 (h t e (by omega))
  · exact d2 (h (t+p) (by omega) (by omega))
theorem extend37 {u v c : List ℕ} {m t : ℕ} (hs : NoSq (u++v)) (hc : NoSq c)
    (ht : TopEnd u m) (hv : TopEnd v m) (hn : m ∉ c)
    (before : t < u.length) (after : u.length ≤ t+v.length+1)
    (d1 : ((u++v)++c)[t]? ≠ ((u++v)++c)[t+v.length]?)
    (d2 : ((u++v)++c)[t+v.length]? ≠ ((u++v)++c)[t+v.length+v.length]?) : NoSq ((u++v)++c) := by
  intro a p hp hb h
  obtain ⟨hl,hr⟩ := cross37 hs hc hp hb h
  let b := (u++v).length-1
  have ve : 0 < v.length := by obtain ⟨q,rfl,_⟩ := hv; simp
  have be : b+1=u.length+v.length := by simp [b];omega
  have atb : ((u++v)++c)[b]? = some m := by
    rw [List.getElem?_append_left (by dsimp [b];omega),List.getElem?_append_right (by omega),show b-u.length=v.length-1 by omega,top_at hv]
  obtain ⟨i,ha,hi,dist,eq⟩ := paired37 (j:=b) hp (by dsimp [b];omega) (by dsimp [b];omega) h
  have em := eq.trans atb
  have ei : i < (u++v).length := by
    by_contra! e; rw [List.getElem?_append_right e] at em; exact hn (List.mem_of_getElem? em)
  rw [List.getElem?_append_left ei] at em
  by_cases e : i < u.length
  · rw [List.getElem?_append_left e] at em; have hm := top_only ht em
    have ep : p=v.length := by omega
    subst p
    apply two_defects (j:=i) h ha (by omega) (by omega) (by omega) d1 d2
  · rw [List.getElem?_append_right (by omega)] at em; have hm := top_only hv em; omega

theorem center_safe : NoSq center := by
  intro a p hp hb h
  change a+2*p ≤ 10 at hb
  have ha : a ≤ 8 := by omega
  have hp' : p ≤ 5 := by omega
  interval_cases a <;> interval_cases p <;> first | omega | exact absurd (h 0 (by decide) (by decide)) (by decide) | exact absurd (h 1 (by decide) (by decide)) (by decide) | exact absurd (h 2 (by decide) (by decide)) (by decide) | exact absurd (h 3 (by decide) (by decide)) (by decide) | exact absurd (h 4 (by decide) (by decide)) (by decide) | exact absurd (h 5 (by decide) (by decide)) (by decide) | exact absurd (h 6 (by decide) (by decide)) (by decide) | exact absurd (h 7 (by decide) (by decide)) (by decide) | exact absurd (h 8 (by decide) (by decide)) (by decide) | exact absurd (h 9 (by decide) (by decide)) (by decide) 

theorem stepTwo37 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
    (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
    NoSq (((center ++ liftLast (big (d++[1,2,0,1,0,3]) n)) ++ ruler (n+5)) ++ center) := by
  obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
  refine extend37 (t:=(center++u).length) (stepOne37 d n hB ih) center_safe ?_ (top_ruler _) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
    change big _ n = _ at e
    rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
    refine ⟨center++t, by simp, ?_⟩
    intro x hx; rcases List.mem_append.mp hx with h|h
    · simp [center] at h <;> omega
    · have := ht x h <;> omega
  · simp [center] <;> omega
  · rw [hb]; simp <;> omega
  · rw [hb,hr]; simp [rot] <;> omega
  all_goals
    rw [hb,hr]
    let q := center++u
    have ep : (rot++v).length=6+v.length := by simp [rot] <;> omega
    have ea : center ++ (u ++ 2::v) = q ++ (2::v) := by simp [q]
    rw [ea,ep]
    have e0 : (((q ++ 2::v) ++ (rot++v)) ++ center)[q.length]? = some 2 := by simp [List.getElem?_append_left,List.getElem?_append_right]
    have e1 : (((q ++ 2::v) ++ (rot++v)) ++ center)[q.length+(6+v.length)]? = some 1 := by
      rw [List.getElem?_append_left (by simp [rot] <;> omega),List.getElem?_append_right (by simp <;> omega),show q.length+(6+v.length)-(q++2::v).length=5 by simp <;> omega,List.getElem?_append_left (by decide : 5 < rot.length)];rfl
    have e2 : (((q ++ 2::v) ++ (rot++v)) ++ center)[q.length+(6+v.length)+(6+v.length)]? = some 3 := by
      rw [List.getElem?_append_right (by simp [rot] <;> omega),show q.length+(6+v.length)+(6+v.length)-((q++2::v)++(rot++v)).length=5 by simp [rot] <;> omega];rfl
    first | rw [e0,e1]; decide | rw [e1,e2]; decide

def BadPair (w : List ℕ) (j p : ℕ) := ∃ t z,
  t ≤ j ∧ j ≤ z ∧ z ≤ t+p ∧ w[t]? ≠ w[t+p]? ∧ w[z]? ≠ w[z+p]?
theorem no_bad_half {w a p j} (h : ∀ i : ℕ, a ≤ i → i < a+p → (w : List ℕ)[i]? = w[i+p]?)
    (e : a ≤ j) (f : j < a+p) (q : BadPair w j p) : False := by
  obtain ⟨t,z,ht,hz,hp,d1,d2⟩ := q
  by_cases k : a ≤ t
  · exact d1 (h t k (by omega))
  · exact d2 (h z (by omega) (by omega))
theorem three_markers {w : List ℕ} {j k l m : ℕ} (jk : j < k) (kl : k < l)
    (short : w.length < 2*(l-j))
    (marks : ∀ i, w[i]? = some m ↔ i=j ∨ i=k ∨ i=l)
    (def1 : BadPair w j (k-j)) (def2 : BadPair w k (l-k))
    (seg : ∀ a p, 0 < p → a+2*p ≤ w.length →
      (∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) → ∃ i, a ≤ i ∧ i < a+2*p ∧ w[i]? = some m) : NoSq w := by
  intro a p hp hb h
  obtain ⟨i,ha,hi,hm⟩ := seg a p hp hb h
  obtain ⟨i',ha',hi',dist,eq⟩ := paired37 hp ha hi h
  have mm := (marks i').mp (eq.trans hm)
  have ii := (marks i).mp hm
  have f1 : p=k-j → a ≤ j → j < a+p → False := by rintro rfl; exact fun e f => no_bad_half h e f def1
  have f2 : p=l-k → a ≤ k → k < a+p → False := by rintro rfl; exact fun e f => no_bad_half h e f def2
  rcases ii with he|he|he <;> rcases mm with he'|he'|he' <;> first | omega | (apply f1 <;> omega) | (apply f2 <;> omega)

def Marked (w : List ℕ) (m : ℕ) := ∀ a p, 0 < p → a+2*p ≤ w.length →
  (∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) → ∃ i, a ≤ i ∧ i < a+2*p ∧ w[i]? = some m
theorem marked_sf {w m} (hs : NoSq w) : Marked w m := fun _ _ hp hb h => (hs _ _ hp hb h).elim
theorem marked_cat {u v m} (hu : Marked u m) (hv : Marked v m)
    (endM : u[u.length-1]? = some m) : Marked (u++v) m := by
  intro a p hp hb h
  simp only [List.length_append] at hb
  by_cases hl : a+2*p ≤ u.length
  · obtain ⟨i,ha,hi,hm⟩ := hu a p hp hl (fun i e f => by simpa only [List.getElem?_append_left (show i<u.length by omega),List.getElem?_append_left (show i+p<u.length by omega)] using h i e f)
    exact ⟨i,ha,hi,by rw [List.getElem?_append_left (by omega),hm]⟩
  by_cases hr : u.length ≤ a
  · obtain ⟨i,ha,hi,hm⟩ := hv (a-u.length) p hp (by omega) (by
      intro j e f; have eq := h (u.length+j) (by omega) (by omega)
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at eq
      simpa [Nat.add_assoc] using eq)
    exact ⟨u.length+i,by omega,by omega,by simpa [List.getElem?_append_right] using hm⟩
  · exact ⟨u.length-1,by omega,by omega,by rw [List.getElem?_append_left (by omega),endM]⟩
theorem noSq_prefix {u v : List ℕ} (h : NoSq (u++v)) : NoSq u := by
  intro a p hp hb he; apply h a p hp (by simp; omega)
  intro i hi hj; rw [List.getElem?_append_left (show i<u.length by omega),List.getElem?_append_left (show i+p<u.length by omega)]; exact he i hi hj

theorem top_loc {w : List ℕ} {m i} (t : TopEnd w m) : w[i]? = some m ↔ i+1=w.length := by
  refine ⟨top_only t,fun e => ?_⟩; rw [show i=w.length-1 by omega];exact top_at t
theorem last_cat_at {u v : List ℕ} {m} (hv : TopEnd v m) : (u++v)[(u++v).length-1]?=some m := by
  have e : 0<v.length := by obtain ⟨q,rfl,_⟩ := hv;simp
  rw [List.getElem?_append_right (by simp;omega), show (u++v).length-1-u.length=v.length-1 by simp;omega];exact top_at hv
theorem triple_join {A B C : List ℕ} {m : ℕ} (a : NoSq A) (b : NoSq B) (c : NoSq C)
    (ta : TopEnd A m) (tb : TopEnd B m) (nc : m ∉ C) (len : C.length < B.length)
    (d1 : BadPair (((A++B)++A)++C) (A.length-1) B.length)
    (d2 : BadPair (((A++B)++A)++C) (A.length+B.length-1) A.length) : NoSq (((A++B)++A)++C) := by
  have ea : 0<A.length := by obtain ⟨q,rfl,_⟩ := ta;simp
  have eb : 0<B.length := by omega
  let j:=A.length-1
  let k:=A.length+B.length-1
  let l:=A.length+B.length+A.length-1
  refine three_markers (m:=m) (j:=j) (k:=k) (l:=l) (by dsimp [j,k];omega) (by dsimp [k,l];omega) (by simp [j,l];omega) ?_ (by simpa only [show k-j=B.length by dsimp [j,k];omega] using d1) (by simpa only [show l-k=A.length by dsimp [k,l];omega] using d2) ?_
  · intro i; dsimp [j,k,l]
    by_cases h1 : i < ((A++B)++A).length
    · rw [List.getElem?_append_left h1];simp only [List.length_append] at h1
      by_cases h2 : i < (A++B).length
      · rw [List.getElem?_append_left h2];simp only [List.length_append] at h2
        by_cases h3 : i < A.length
        · rw [List.getElem?_append_left h3,top_loc ta];omega
        · rw [List.getElem?_append_right (by omega),top_loc tb];omega
      · rw [List.getElem?_append_right (by omega),top_loc ta];simp only [List.length_append] at *;omega
    · rw [List.getElem?_append_right (by omega)];simp only [List.length_append] at h1
      constructor
      · intro h;exact (nc (List.mem_of_getElem? h)).elim
      · omega
  · exact marked_cat (marked_cat (marked_cat (marked_sf a) (marked_sf b) (top_at ta)) (marked_sf a) (last_cat_at tb)) (marked_sf c) (last_cat_at ta)

theorem pair_defects {A B C u v : List ℕ}
    (ha : A=(center++u)++2::v) (hb : B=rot++v) (hc : C[5]?=some 1) :
    BadPair (((A++B)++A)++C) (A.length-1) B.length ∧
    BadPair (((A++B)++A)++C) (A.length+B.length-1) A.length := by
  let w:=((A++B)++A)++C
  let a:=A.length
  let b:=B.length
  let t:=(center++u).length
  have al : a=t+1+v.length := by simp [a,t,ha] <;> omega
  have bl : b=6+v.length := by simp [b,hb,rot] <;> omega
  have tl : 10 ≤ t := by simp [t,center]
  have at0 : A[t]? = some 2 := by rw [ha,List.getElem?_append_right (show (center++u).length ≤ t from Nat.le_refl _ )];simp [t]
  have at5 : A[5]?=some 3 := by rw [ha,List.getElem?_append_left (by change 5<t <;> omega),List.getElem?_append_left (by decide : 5<center.length)];rfl
  have bt5 : B[5]?=some 1 := by rw [hb,List.getElem?_append_left (by decide : 5<rot.length)];rfl
  have la : A.length=a := rfl
  have lb : B.length=b := rfl
  have w1 : w[t]?=some 2 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_left (by omega),at0]
  have w2 : w[a+5]?=some 1 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_right (by omega),show a+5-A.length=5 by omega,bt5]
  have w3 : w[a+b+5]?=some 3 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_right (by simp [la,lb] <;> omega),show a+b+5-(A++B).length=5 by simp [la,lb],at5]
  have w4 : w[a+b+t]?=some 2 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_right (by simp [la,lb] <;> omega),show a+b+t-(A++B).length=t by simp [la,lb],at0]
  have w5 : w[a+b+a+5]?=some 1 := by
    unfold w; rw [List.getElem?_append_right (by simp [la,lb] <;> omega),show a+b+a+5-((A++B)++A).length=5 by simp [la,lb] <;> omega,hc]
  change BadPair w (a-1) b ∧ BadPair w (a+b-1) a
  constructor
  · refine ⟨t,a+5,by omega,by omega,by omega,?_,?_⟩
    · rw [w1,show t+b=a+5 by omega,w2];decide
    · rw [w2,show a+5+b=a+b+5 by omega,w3];decide
  · refine ⟨a+5,a+b+5,by omega,by omega,by omega,?_,?_⟩
    · rw [w2,show a+5+a=a+b+t by omega,w4];decide
    · rw [w3,show a+b+5+a=a+b+a+5 by omega,w5];decide

theorem append_fresh37 {w : List ℕ} {x} (h : NoSq w) (hn : x ∉ w) : NoSq (w++[x]) := by
  intro a p hp hb he
  simp only [List.length_append,List.length_singleton] at hb
  by_cases e : a+2*p ≤ w.length
  · apply h a p hp e;intro i ha hi
    simpa only [List.getElem?_append_left (show i<w.length by omega),List.getElem?_append_left (show i+p<w.length by omega)] using he i ha hi
  · have eq := he (w.length-p) (by omega) (by omega)
    rw [show w.length-p+p=w.length by omega,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega)] at eq
    simp at eq;exact hn (List.mem_of_getElem? eq)
theorem ruler_len37 (n : ℕ) : 32 ≤ (ruler (n+5)).length := by
  induction n with
  | zero => decide +kernel
  | succ n ih => rw [show n+1+5=(n+5)+1 by omega,ruler_double,List.length_append];omega
theorem induction37 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
    (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
    NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) (n+1))) := by
  let D:=d++[1,2,0,1,0,3]; let A:=center++liftLast (big D n);let B:=ruler (n+5)
  obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
  have ha : A=(center++u)++2::v := by simp [A,D,hb]
  obtain ⟨preB,hc,ltc⟩ := top_ruler (n+5)
  change B=preB++[n+5] at hc
  have tc : TopEnd A (n+5) := by
    obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
    change big D n = _ at e
    unfold A;rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
    refine ⟨center++t, by simp, ?_⟩
    intro x hx; rcases List.mem_append.mp hx with h|h
    · simp [center] at h;omega
    · have := ht x h; omega
  have le : 5 < preB.length := by have hh := ruler_len37 n;change 32 ≤ B.length at hh;rw [hc,List.length_append,List.length_singleton] at hh;omega
  have fifth : preB[5]?=some 1 := by
    rw [← List.getElem?_append_left (l₂:=[n+5]) le,←hc];change (ruler (n+5))[5]? = _
    rw [hr,List.getElem?_append_left (by decide : 5<rot.length)];rfl
  obtain ⟨d1,d2⟩ := pair_defects ha hr fifth
  have sb : NoSq B := ruler_safe _
  have sc : NoSq preB := noSq_prefix (hc ▸ sb)
  have st := triple_join ih sb sc tc (top_ruler _) (fun h => (Nat.lt_irrefl _) (ltc _ h)) (show preB.length < B.length by simp [hc]) d1 d2
  have bound : ∀ x ∈ A, x ≤ n+5 := by obtain ⟨t,ht,hh⟩ := tc;rw [ht];intro x h;rcases List.mem_append.mp h with h|h;exact (hh x h).le;simpa using (List.mem_singleton.mp h).le
  have nb : n+6 ∉ B := by intro h;have := pk_mem (pk_ruler (n+5)) _ h;omega
  have na : n+6 ∉ A := fun h => by have := bound _ h;omega
  have nc : n+6 ∉ preB := fun h => by have := ltc _ h;omega
  change NoSq (((A++B)++A)++preB) at st
  have res := append_fresh37 st (x:=n+6) (by simpa [List.mem_append,na,nb,nc])
  change NoSq (center++liftLast (big D (n+1)))
  rw [big_step,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
  change NoSq (center ++ (((liftLast (big D n) ++ B) ++ center) ++ (liftLast (big D n) ++ liftLast B)))
  have el : liftLast B=preB++[n+6] := by rw [hc];exact List.modifyLast_concat _ _ _
  rw [el];simpa only [A,List.append_assoc] using res

theorem end_guard38 {u v : List ℕ} {m p₀ : ℕ}
 (hpre : ∀ a p : ℕ, 0 < p → a+2*p < (u++v).length → (∀ i, a ≤ i → i < a+p → (u++v)[i]? = (u++v)[i+p]?) → False)
 (hv : NoSq v) (cut : ℕ) (huv : u.length < v.length + 2*cut) (absent : ∀ i, i < u.length → u.length ≤ i+cut → u[i]? ≠ some m) (ht : v[v.length-1]? = some m)
 (hmark : ∀ i, v[i]? = some m → i+1=v.length ∨ i+1+p₀=v.length)
 (hshort : 2*p₀ ≤ v.length) : NoSq (u++v) := by
 intro a p hp hb hs
 by_cases endp : a+2*p = (u++v).length
 · simp only [List.length_append] at endp
   have hm := hs (a+p-1) (by omega) (by omega)
   have pos : v.length > 0 := by
     by_contra! e
     have el : v=[] := List.length_eq_zero_iff.mp (by omega)
     simp [el] at ht
   rw [List.getElem?_append_right (show u.length ≤ a+p-1+p by omega),show a+p-1+p-u.length=v.length-1 by omega,ht] at hm
   have rightp : u.length ≤ a+p-1 := by
     by_contra! hh
     rw [List.getElem?_append_left hh] at hm
     exact absent _ hh (by omega) hm
   rw [List.getElem?_append_right rightp] at hm
   obtain hh | hh := hmark _ hm
   · omega
   · have ep : p=p₀ := by omega
     apply hv (a-u.length) p hp (by omega)
     intro i hi hj
     have e:=hs (u.length+i) (by omega) (by omega)
     rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at e
     simpa [Nat.add_assoc] using e
 · exact hpre a p hp (by omega) hs

theorem suffix38 {u v : List ℕ} (h : NoSq (u++v)) : NoSq v := by
 intro a p hp hb hs
 apply h (u.length+a) p hp (by simp;omega)
 intro i hi hj
 rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show i+p-u.length=i-u.length+p by omega];apply hs <;> omega
theorem unraise38 {q : List ℕ} {m : ℕ} (h : NoSq (q++[m+1])) :
 ∀ a p : ℕ, 0 < p → a+2*p < (q++[m]).length → (∀ i, a ≤ i → i < a+p → (q++[m])[i]? = (q++[m])[i+p]?) → False := by
 intro a p hp hb hs
 simp only [List.length_append,List.length_singleton] at hb
 apply noSq_prefix h a p hp (by omega)
 intro i hi hj
 simpa only [List.getElem?_append_left (show i<q.length by omega),List.getElem?_append_left (show i+p<q.length by omega)] using hs i hi hj
theorem double38 {A B : List ℕ} {m : ℕ} (ta : TopEnd A m) (tb : TopEnd B m)
 (len : B.length ≤ A.length) (hm : m ∉ center) (hh : NoSq (A++B))
 (hr : NoSq (liftLast (((A++B)++center)++(A++B)))) : NoSq (((A++B)++center)++(A++B)) := by
 let H := A++B
 change NoSq ((H++center)++H)
 apply end_guard38 (m:=m) (p₀:=B.length) _ hh 10 (by simp [center,H];omega) _ (last_cat_at tb) _ (by simp [H];omega)
 · obtain ⟨b,eb,_⟩ := tb
   have eq : ((H++center)++H) = (((H++center)++A)++b)++[m] := by simp [H,eb]
   change NoSq (liftLast ((H++center)++H)) at hr
   rw [eq,show liftLast ((((H++center)++A)++b)++[m]) = (((H++center)++A)++b)++[m+1] from List.modifyLast_concat _ _ _] at hr
   rw [eq];exact unraise38 hr
 · intro i _ hi
   have le : H.length ≤ i := by simp only [List.length_append] at hi;change H.length+10 ≤ i+10 at hi;omega
   rw [List.getElem?_append_right le];intro e;exact hm (List.mem_of_getElem? e)
 · intro i e
   change (A++B)[i]? = _ at e
   simp only [H,List.length_append]
   by_cases e1 : i<A.length
   · rw [List.getElem?_append_left e1] at e;right;have := top_only ta e;omega
   · rw [List.getElem?_append_right (by omega)] at e;left;have := top_only tb e;omega

theorem lift_len38 (w : List ℕ) : (liftLast w).length = w.length := by
 induction w using List.reverseRecOn with
 | nil => rfl
 | append_singleton u x => rw [show liftLast (u++[x]) = u++[x+1] from List.modifyLast_concat _ _ _];simp
theorem ruler_le38 (b : List ℕ) (base : 32 ≤ (big b 0).length) (n : ℕ) :
 (ruler (n+5)).length ≤ (liftLast (big b n)).length := by
 induction n with
 | zero => rw [lift_len38];exact base
 | succ n ih => rw [show n+1+5=(n+5)+1 by omega,ruler_double,lift_len38,big_step];simp only [List.length_append,lift_len38];omega
theorem unraisedSucc38 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
 (base : 32 ≤ (big (d++[1,2,0,1,0,3]) 0).length)
 (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
 NoSq (big (d++[1,2,0,1,0,3]) (n+1)) := by
 let b := d++[1,2,0,1,0,3]
 have hs := suffix38 (induction37 d n hB ih)
 rw [big_step] at hs ⊢
 apply double38 (m:=n+5) _ (top_ruler _) (ruler_le38 b base n) (by simp [center]) _ hs
 · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
   change big _ n = _ at e
   rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
   exact ⟨t,rfl,fun x h => by have := ht x h;omega⟩
 · apply suffix38 (u:=center)
   simpa only [List.append_assoc] using stepOne37 d n hB ih

theorem odd_guard39 {u : List ℕ} {m : ℕ} (hv : NoSq (u++[m])) (odd : u.length % 2 = 1)
 (hpre : NoSq ((2::u)++[m+1])) : NoSq (2::(u++[m])) := by
 intro a p hp hb hs
 by_cases e : a=0
 · subst a
   simp only [List.length_cons,List.length_append,List.length_singleton,List.length_nil,Nat.zero_add] at hb
   have lt : 2*p < ((2::u)++[m]).length := by simp;omega
   exact unraise38 hpre 0 p hp (by simpa using lt) hs
 · apply hv (a-1) p hp (by simp only [List.length_cons] at hb;omega)
   intro i hi hj
   have hh:=hs (i+1) (by omega) (by omega)
   simpa only [List.getElem?_cons_succ,show i+1+p=i+p+1 by omega] using hh
theorem twoBig39 {b : List ℕ} (n : ℕ) (hb : ∀ x ∈ b, x ≤ 3)
 (hs : NoSq (big b n)) (raised : NoSq (center++liftLast (big b n))) : NoSq (2::big b n) := by
 obtain ⟨t,e,_⟩ := pk_pairs (pk_code hb n)
 change big b n = t++[n+3+1] at e
 have even (w : List ℕ) : (pairs w).length=2*w.length := by
   induction w with | nil => rfl | cons x xs ih => simp [pairs,ih];omega
 have he := even (positiveCode b n)
 change (big b n).length = _ at he
 rw [e,List.length_append,List.length_singleton] at he
 rw [e] at hs raised ⊢
 apply odd_guard39 hs (by omega)
 rw [show liftLast (t++[n+3+1]) = t++[n+3+1+1] from List.modifyLast_concat _ _ _] at raised
 exact suffix38 (u:=[0,1,0,2,0,3,0,1,0]) (by simpa [center] using raised)
theorem grounded39 (w : List ℕ) (j : ℕ) : (pairs w)[j]? = some 1 → (pairs w)[j+1]? ≠ some 2 := by
 induction w generalizing j with
 | nil => simp [pairs]
 | cons x w ih => cases j with
                  | zero => simp [pairs]
                  | succ j => cases j with
                              | zero => cases w <;> simp [pairs]
                              | succ j => exact ih j

theorem stable39 {b : List ℕ} (hb : ∀ x ∈ b, x ≤ 3) {k i : ℕ} (base : k < (big b i).length) (n : ℕ) :
 (big b (i+n)).take k = (big b i).take k ∧ k < (big b (i+n)).length := by
 induction n with
 | zero => exact ⟨rfl,base⟩
 | succ n ih =>
   rw [show i+(n+1)=i+n+1 by omega,big_step]
   obtain ⟨t,et,_⟩ := pk_pairs (pk_code hb (i+n))
   change big b (i+n) = _ at et
   rw [et] at ih ⊢
   rw [show liftLast (t++[i+n+3+1]) = t++[i+n+3+1+1] from List.modifyLast_concat _ _ _]
   simp only [List.length_append,List.length_singleton] at ih ⊢
   constructor
   · rw [← ih.1];simp only [List.append_assoc];rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]
   · omega

theorem left39 {q v : List ℕ} (hv : NoSq (2::v))
 (ground : ∀ j, v[j]? = some 1 → v[j+1]? ≠ some 2)
 (small : NoSq ((q++[1,2])++v.take (2*(q.length+2)))) : NoSq ((q++[1,2])++v) := by
 let z:=q++[1,2]
 have zl : z.length=q.length+2 := by simp [z]
 intro a p hp hb hs
 change a+2*p ≤ (z++v).length at hb
 change ∀ i, a ≤ i → i<a+p → (z++v)[i]?=(z++v)[i+p]? at hs
 simp only [List.length_append] at hb
 by_cases inside : q.length+1 ≤ a
 · have e : z++v = (q++[1])++(2::v) := by simp [z]
   rw [e] at hs
   apply hv (a-(q.length+1)) p hp (by simp;omega)
   intro j hj hk
   have hh:=hs ((q++[1]).length+j) (by simp;omega) (by simp;omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at hh
   simp only [List.length_append,List.length_singleton] at hh
   convert hh using 2 <;> omega
 by_cases sh : p ≤ z.length
 · change NoSq (z++v.take (2*(q.length+2))) at small
   apply small a p hp (by simp;omega)
   intro i hi hj
   have eq (j : ℕ) (h : j<a+2*p) : (z++v.take (2*(q.length+2)))[j]?=(z++v)[j]? := by
     by_cases c : j<z.length
     · rw [List.getElem?_append_left c,List.getElem?_append_left c]
     · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_take_of_lt (by omega)]
   rw [eq i (by omega),eq (i+p) (by omega)];exact hs _ hi hj
 · have e1:=hs q.length (by omega) (by omega)
   have e2:=hs (q.length+1) (by omega) (by omega)
   rw [List.getElem?_append_left (l₁:=z) (by omega),List.getElem?_append_right (l₁:=z) (by omega)] at e1 e2
   have q1 : z[q.length]?=some 1 := by simp [z]
   have q2 : z[q.length+1]?=some 2 := by simp [z]
   apply ground (q.length+p-z.length) (e1.symm.trans q1)
   rw [show q.length+p-z.length+1=q.length+1+p-z.length by omega];exact e2.symm.trans q2

theorem large39 (d q : List ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
 (base : 32 ≤ (big (d++[1,2,0,1,0,3]) 0).length)
 (raised : ∀ n, NoSq (center++liftLast (big (d++[1,2,0,1,0,3]) n)))
 (len : 2*(q.length+2) < (big (d++[1,2,0,1,0,3]) 2).length)
 (finite : NoSq ((q++[1,2])++(big (d++[1,2,0,1,0,3]) 2).take (2*(q.length+2)))) (n : ℕ) :
 NoSq ((q++[1,2])++big (d++[1,2,0,1,0,3]) (2+n)) := by
 apply left39
 · apply twoBig39 _ hB _ (raised _)
   rw [show 2+n=(1+n)+1 by omega];exact unraisedSucc38 d _ hB base (raised _)
 · apply grounded39
 · rw [(stable39 hB len n).1];exact finite

theorem prefix_two39 (b : List ℕ) :
    (big b 2).take ((big b 1).length+6) = liftLast (big b 1) ++ rot := by
  let u := liftLast (big b 1)
  have h : (big b 2) = u ++ (ruler 6 ++ (center ++ (u ++ ruler 6))) := by
    rw [big_step b 1]; simp only [u,List.append_assoc]
  rw [h, ← lift_len38 (big b 1)]
  change (u ++ _).take (u.length+6) = _
  rw [List.take_append]; simp only [Nat.add_sub_cancel_left]
  rw [List.take_of_length_le (by omega : u.length ≤ u.length+6)]
  have e : (ruler 6 ++ (center ++ (u ++ ruler 6))).take 6 = rot := by rfl
  rw [e]

theorem lift_succ39 (b : List ℕ) (n : ℕ) :
    liftLast (big b (n+1)) = ((liftLast (big b n) ++ ruler (n+5)) ++ center) ++ (liftLast (big b n) ++ liftLast (ruler (n+5))) := by
  rw [big_step, lift_cat _ _ (by simp [ruler_ne]), lift_cat _ _ (ruler_ne _)]
theorem lift_zero39 (b : List ℕ) :
    liftLast (big b 0) = ((pairs b ++ ruler 4) ++ center) ++ (pairs b ++ liftLast (ruler 4)) := by
  have h : big b 0 = ((pairs b ++ ruler 4) ++ center) ++ (pairs b ++ ruler 4) := by
    simp only [big,positiveCode,pairs_app]; rfl
  rw [h,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]

def spread37 (x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n=0 then 0 else x
  | d+1, n => let z := spread37 x d (n/2); (z ||| (z / 2 ^ (n/2))) ||| (if n%2=1 then x / 2 ^ (n-1) else 0)
theorem spread_sound {x : ℕ} (d n i : ℕ) (h : ∀ t, t<n → x.testBit (i+t) = false) :
    (spread37 x d n).testBit i = false := by
  induction d generalizing n i with
  | zero => by_cases e : n=0
            · simp [spread37,e]
            · simpa [spread37,e] using h 0 (by omega)
  | succ d ih =>
    simp only [spread37,Nat.testBit_or,Nat.testBit_div_two_pow]
    rw [ih (n/2) i (by intro t ht;apply h;omega), ih (n/2) (i+n/2) (by
      intro t ht;rw [Nat.add_assoc];apply h;omega)]
    by_cases e : n%2=1
    · simp only [e,if_true,Nat.testBit_div_two_pow,Bool.false_or];apply h;omega
    · simp [e]

def plane (k : ℕ) : List ℕ → ℕ
 | [] => 0
 | x::xs => 2*plane k xs + (if x.testBit k then 1 else 0)
theorem plane_bit (k : ℕ) (w : List ℕ) (i : ℕ) :
 (plane k w).testBit i = (w[i]?.getD 0).testBit k := by
 induction w generalizing i with
 | nil => simp [plane]
 | cons x xs ih =>
   cases i with
   | zero => simp only [plane,Nat.testBit_zero,List.getElem?_cons_zero,Option.getD_some]; cases e : x.testBit k <;> simp [e]
   | succ i => simp only [plane,Nat.testBit_succ,List.getElem?_cons_succ]; rw [← ih]; congr 1; split <;> omega
def diff37 (x p : ℕ) := x ^^^ (x / 2 ^ p)
def mask37 (x y z p : ℕ) := diff37 x p ||| diff37 y p ||| diff37 z p
def check37 (x y z len p : ℕ) : Bool :=
 let m := 2 ^ (len - 2 * p + 1) - 1
 decide ((spread37 (mask37 x y z p) 12 p &&& m) = m)
theorem finite_sound (w : List ℕ) (hc : ∀ p, 0 < p → 2*p ≤ w.length → check37 (plane 0 w) (plane 1 w) (plane 2 w) w.length p) :
 ∀ a p : ℕ, 0 < p → a+2*p ≤ w.length → (∀ i, a ≤ i → i < a+p → w[i]?=w[i+p]?) → False := by
 intro a p hp hb he
 have hm := of_decide_eq_true (hc p hp (by omega))
 have eq := congrArg (fun x : ℕ => x.testBit a) hm
 simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (show a<w.length-2*p+1 by omega),Bool.and_true] at eq
 have h := spread_sound (x:=mask37 (plane 0 w) (plane 1 w) (plane 2 w) p) 12 p a (by
   intro t ht
   have hd (k : ℕ) : (diff37 (plane k w) p).testBit (a+t) = false := by
     simp only [diff37,Nat.testBit_xor,Nat.testBit_div_two_pow,plane_bit,he (a+t) (by omega) (by omega),Bool.xor_self]
   simp [mask37,hd])
 simp [h] at eq

theorem plane_cat (k : ℕ) (u v : List ℕ) : plane k (u++v) = plane k u + 2^u.length*plane k v := by
 induction u with
 | nil => simp [plane]
 | cons a u ih => simp only [List.cons_append,plane,ih,List.length_cons,pow_succ];ring

def unpack2 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => (v % 4) :: unpack2 n (v / 4)

def patch4 : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], w => w
  | _, _, [] => []
  | i, p :: ps, x :: xs => if i == p then 4 :: patch4 (i + 1) ps xs else x :: patch4 (i + 1) (p :: ps) xs

def pl (w : List ℕ) : ℕ × ℕ × ℕ × ℕ := (w.length, plane 0 w, plane 1 w, plane 2 w)

def pCombine : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (l1, a1, b1, c1), (l2, a2, b2, c2) =>
    (l1 + l2, a1 + a2 * 2 ^ l1, b1 + b2 * 2 ^ l1, c1 + c2 * 2 ^ l1)

def planes32 : List ℕ → ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 0, 0)
  | x :: xs =>
    match planes32 xs with
    | (l, a, b, c) =>
      (l + 1, 2 * a + (if x.testBit 0 then 1 else 0),
              2 * b + (if x.testBit 1 then 1 else 0),
              2 * c + (if x.testBit 2 then 1 else 0))

def planesFold : List (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 0, 0)
  | p :: ps => pCombine p (planesFold ps)

def mergeP : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | p :: q :: rest => pCombine p q :: mergeP rest
  | ps => ps

def mergeAll : ℕ → List (ℕ × ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ
  | _, [] => (0, 0, 0, 0)
  | _, [p] => p
  | 0, ps => planesFold ps
  | fuel + 1, ps => mergeAll fuel (mergeP ps)

def plFlat (f : ℕ → List ℕ) (xs : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  mergeAll 10 (xs.map (fun x => planes32 (f x)))

theorem pCombine_assoc (p q r : ℕ × ℕ × ℕ × ℕ) :
    pCombine (pCombine p q) r = pCombine p (pCombine q r) := by
  rcases p with ⟨l1, a1, b1, c1⟩; rcases q with ⟨l2, a2, b2, c2⟩; rcases r with ⟨l3, a3, b3, c3⟩
  simp only [pCombine, Prod.mk.injEq]
  refine ⟨by omega, ?_, ?_, ?_⟩ <;> (rw [Nat.pow_add]; ring)

theorem pl_append (u v : List ℕ) : pl (u ++ v) = pCombine (pl u) (pl v) := by
  simp only [pl, pCombine, List.length_append, plane_cat, Nat.mul_comm]

theorem planes32_eq (w : List ℕ) : planes32 w = pl w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [planes32, ih, pl, plane]

theorem planesFold_mergeP (ps : List (ℕ × ℕ × ℕ × ℕ)) : planesFold (mergeP ps) = planesFold ps := by
  match ps with
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest =>
    simp only [mergeP, planesFold, planesFold_mergeP rest, pCombine_assoc]

theorem mergeAll_eq (fuel : ℕ) (ps : List (ℕ × ℕ × ℕ × ℕ)) : mergeAll fuel ps = planesFold ps := by
  induction fuel generalizing ps with
  | zero =>
    match ps with
    | [] => rfl
    | [p] => rcases p with ⟨l, a, b, c⟩; simp [mergeAll, planesFold, pCombine]
    | p :: q :: rest => rfl
  | succ fuel ih =>
    match ps with
    | [] => rfl
    | [p] => rcases p with ⟨l, a, b, c⟩; simp [mergeAll, planesFold, pCombine]
    | p :: q :: rest => dsimp only [mergeAll]; rw [ih, planesFold_mergeP]

theorem plFlat_eq (f : ℕ → List ℕ) (xs : List ℕ) : plFlat f xs = pl (xs.flatMap f) := by
  rw [plFlat, mergeAll_eq]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, planesFold, ih, planes32_eq, List.flatMap_cons, pl_append]

theorem pairs_flatMap (f : ℕ → List ℕ) (xs : List ℕ) :
    pairs (xs.flatMap f) = xs.flatMap (fun x => pairs (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, pairs_app, ih]

def checkRangeP (p : ℕ × ℕ × ℕ × ℕ) (a l : ℕ) : Bool :=
  match p with
  | (n, m0, m1, m2) =>
    (List.range l).all (fun i =>
      let q := a + i + 1
      decide (n < 2 * q) || check37 m0 m1 m2 n q)

theorem noSq_of_planes (w : List ℕ) (p : ℕ × ℕ × ℕ × ℕ) (hp : p = pl w)
    (step k : ℕ) (hk : p.1 ≤ 2 * (k * step) := by decide +kernel)
    (h : ∀ i : Fin k, checkRangeP p (i.1 * step) step = true) : NoSq w := by
  subst hp
  apply finite_sound
  intro q hq hb
  have hlt : q - 1 < k * step := by simp only [pl] at hk; omega
  have hstep : 0 < step := by
    by_contra hs; have : step = 0 := by omega
    subst this; simp at hlt
  have hd : (q - 1) / step < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr : (q - 1) % step < step := Nat.mod_lt _ hstep
  have hi := h ⟨(q - 1) / step, hd⟩
  simp only [checkRangeP, pl, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hi
  have h1 := hi ((q - 1) % step) hr
  have hqeq : (q - 1) / step * step + (q - 1) % step + 1 = q := by
    have := Nat.div_add_mod (q - 1) step; rw [Nat.mul_comm] at this; omega
  rw [hqeq] at h1
  rcases h1 with hgt | hok
  · have := of_decide_eq_true hgt; omega
  · exact hok

def Q_chunks : List ℕ := [0xe248491892124c84, 0x189212462484c484, 0x89212462484c484d, 0x3484918921246121, 0x4624849189213121, 0xe248491892131213, 0x4c9212462484c484, 0xc484c848c4c84c48, 0x18921246248c4c84, 0x4849189213121389, 0x8491892131213462, 0x1246248491848624, 0x9212462484c484d2, 0x212462484c484d18, 0x4849189213121389, 0x1321231321312132, 0x4849189231321312, 0x9212462484c484e2, 0x212462484c484d18, 0x8491892124612189, 0x2484918921312134, 0x4849189213121346, 0x9212462484c484e2, 0x84c848c4c84c484c, 0x131246248c4c84c4, 0x3892124624849312, 0x4624849189213121, 0x6248491892131213, 0x4d21246248491848, 0xd189212462484c48, 0x389212462484c484, 0x1324849189213121, 0x3121321231321312, 0x4624849189231321, 0x9212462484c484e2, 0x212462484c484d18, 0x8491892124612189, 0x2484918921312134, 0x4849189213121346, 0x9212462484c484e2, 0x84c848c4c84c484c, 0x921246248c4c84c4, 0x2484918921312138, 0x4849189213121346, 0x2124624849184862, 0x89212462484c484d, 0x9212462484c484d1, 0x2484918921312138, 0x2132123132131213, 0x84c4918923132131, 0xc4c84c484c848c4c, 0x248491892124c848, 0x89212462484c484e, 0x9212462484c484d1, 0x4849189212461218, 0x6248491892131213, 0x2484918921312134, 0xc9212462484c484e, 0x484c848c4c84c484, 0x8921246248c4c84c, 0x8491892131213891, 0x4918921312134624, 0x2462484918486248, 0x212462484c484d21, 0x12462484c484d189, 0x8491892131213892, 0x3212313213121324, 0x8491892313213121, 0x212462484c484e24, 0x12462484c484d189, 0x4918921246121892, 0x4849189213121348, 0x8491892131213462, 0x212462484c484e24, 0x4c848c4c84c484c9, 0x31246248c4c84c48, 0x8921246248493121, 0x6248491892131213, 0x2484918921312134, 0xd212462484918486, 0x189212462484c484, 0x89212462484c484d, 0x3248491892131213, 0x1213212313213121, 0x6248491892313213, 0x212462484c484e24, 0x12462484c484d189, 0x4918921246121892, 0x4849189213121348, 0x8491892131213462, 0x212462484c484e24, 0x4c848c4c84c484c9, 0x21246248c4c84c48, 0x4849189213121389, 0x8491892131213462, 0x1246248491848624, 0x9212462484c484d2, 0x212462484c484d18, 0x4849189213121389, 0x1321231321312132]
def Q : List ℕ := Q_chunks.flatMap (unpack2 32) ++ unpack2 24 0x189231321312
def Z : List ℕ := Q ++ [1, 2]
def D_chunks : List ℕ := [0x1312138921246248, 0x3121346248491892, 0x9184862484918921, 0x84c484d212462484, 0x4c484d1892124624, 0x1312138921246248, 0x2131213248491892, 0x3132131213212313, 0x484e246248491892, 0x84d189212462484c, 0x12189212462484c4, 0x1213484918921246, 0x2134624849189213, 0x484e248491892131, 0xc484c9212462484c, 0xc84c484c848c4c84, 0x12138921246248c4, 0x2134624849189213, 0x8486248491892131, 0xc484d21246248491, 0x484d189212462484, 0x121389212462484c, 0x3121324849189213, 0x3213121321231321]
def D : List ℕ := D_chunks.flatMap (unpack2 32) ++ unpack2 12 0x189231
def B : List ℕ := D ++ [1, 2, 0, 1, 0, 3]
def baseD : List ℕ := B
def frontD : List ℕ := D
def actualD : List ℕ := D ++ [1]
def baseWord := center ++ liftLast (big baseD 0)

def pQ : ℕ × ℕ × ℕ × ℕ := pCombine (plFlat (unpack2 32) Q_chunks) (planes32 (unpack2 24 0x189231321312))
def pZ : ℕ × ℕ × ℕ × ℕ := pCombine pQ (planes32 [1, 2])
def pPB : ℕ × ℕ × ℕ × ℕ := pCombine (plFlat (fun x => pairs (unpack2 32 x)) D_chunks) (planes32 (pairs (unpack2 12 0x189231 ++ [1, 2, 0, 1, 0, 3])))
def pC : ℕ × ℕ × ℕ × ℕ := planes32 center
def pR4 : ℕ × ℕ × ℕ × ℕ := planes32 (ruler 4)
def pR4L : ℕ × ℕ × ℕ × ℕ := planes32 (liftLast (ruler 4))
def pR5 : ℕ × ℕ × ℕ × ℕ := planes32 (ruler 5)
def pR5L : ℕ × ℕ × ℕ × ℕ := planes32 (liftLast (ruler 5))
def pRot : ℕ × ℕ × ℕ × ℕ := planes32 rot
def pBig0 : ℕ × ℕ × ℕ × ℕ := pCombine (pCombine (pCombine pPB pR4) pC) (pCombine pPB pR4)
def pBig0L : ℕ × ℕ × ℕ × ℕ := pCombine (pCombine (pCombine pPB pR4) pC) (pCombine pPB pR4L)
def pBig1 : ℕ × ℕ × ℕ × ℕ := pCombine (pCombine (pCombine pBig0L pR5) pC) (pCombine pBig0L pR5)
def pBig1L : ℕ × ℕ × ℕ × ℕ := pCombine (pCombine (pCombine pBig0L pR5) pC) (pCombine pBig0L pR5L)

theorem pZ_eq : pZ = pl Z := by
  simp only [pZ, pQ, Z, Q, pl_append, plFlat_eq, planes32_eq]

theorem pPB_eq : pPB = pl (pairs B) := by
  simp only [pPB, B, D, List.append_assoc, pairs_app, pairs_flatMap, pl_append, plFlat_eq, planes32_eq]

theorem pBig0_eq : pBig0 = pl (big B 0) := by
  have h : big B 0 = ((pairs B ++ ruler 4) ++ center) ++ (pairs B ++ ruler 4) := by
    simp only [big, positiveCode, pairs_app]; rfl
  rw [h]; simp only [pBig0, pPB_eq, pR4, pC, pl_append, planes32_eq]

theorem pBig0L_eq : pBig0L = pl (liftLast (big B 0)) := by
  rw [lift_zero39]; simp only [pBig0L, pPB_eq, pR4, pR4L, pC, pl_append, planes32_eq]

theorem pBig1_eq : pBig1 = pl (big B 1) := by
  rw [big_step]; simp only [pBig1, pBig0L_eq, pR5, pC, pl_append, planes32_eq]

theorem pBig1L_eq : pBig1L = pl (liftLast (big B 1)) := by
  rw [lift_succ39]; simp only [pBig1L, pBig0L_eq, pR5, pR5L, pC, pl_append, planes32_eq]

private def cert_pl : PLift (NoSq (Z ++ (liftLast (big B 1) ++ rot))) :=
  ⟨noSq_of_planes _ (pCombine pZ (pCombine pBig1L pRot)) (by simp only [pZ_eq, pBig1L_eq, pRot, pl_append, planes32_eq])
    410 12 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)⟩

theorem cert : NoSq (Z ++ (liftLast (big B 1) ++ rot)) := cert_pl.down

theorem concreteLeft39 (raised : ∀ n, NoSq (center ++ liftLast (big B n))) (n : ℕ) : NoSq (Z ++ big B (2 + n)) := by
  have bnd : ∀ x ∈ B, x ≤ 3 := by
    have e : B.all (· ≤ 3) := by decide +kernel
    exact fun x hx => of_decide_eq_true (List.all_eq_true.mp e x hx)
  have l0 : (big B 0).length = 3186 := by decide +kernel
  have l1 : (big B 1).length = 6446 := by rw [big_step B 0]; simp only [List.length_append, lift_len38, l0]; decide
  have l2 : (big B 2).length = 13030 := by rw [big_step B 1]; simp only [List.length_append, lift_len38, l1]; decide
  have ql : Q.length = 3224 := by decide +kernel
  apply large39 D Q bnd _ raised _ _ n
  · change 32 ≤ (big B 0).length; omega
  · change 2 * (Q.length + 2) < (big B 2).length; omega
  · change NoSq (Z ++ (big B 2).take (2 * (Q.length + 2)))
    rw [show 2 * (Q.length + 2) = (big B 1).length + 6 by omega, prefix_two39]; exact cert

private def actualBase37_pl : PLift (NoSq baseWord) :=
  ⟨noSq_of_planes _ (pCombine pC pBig0L) (by simp only [baseWord, baseD, pC, pBig0L_eq, pl_append, planes32_eq])
    400 4 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)⟩

theorem actualBase37 : NoSq baseWord := actualBase37_pl.down

def Forced (p : List ℕ) : List ℕ → Prop
  | [] => True
  | c::cs => (∀ b < c, EndsSq (p ++ [b])) ∧ Forced (p ++ [c]) cs

theorem noSq_ends {w : List ℕ} (h : NoSq w) : ¬ EndsSq w := by
 intro ⟨p,hp,hb,he⟩;apply h (w.length-2*p) p hp (by omega);intro i ha hi
 let t:=i-(w.length-2*p)
 have ht : t<p := by dsimp [t];omega
 have e:=congrArg (fun l : List ℕ => l[t]?) he
 simp only [List.getElem?_drop,List.getElem?_take_of_lt ht] at e
 rw [show w.length-p+t=i+p by dsimp [t];omega,show w.length-2*p+t=i by dsimp [t];omega] at e
 exact e.symm

theorem noSq_pre {u v : List ℕ} (h : NoSq (u++v)) : NoSq u := by
 intro a p hp hb he;apply h a p hp (by simp; omega);intro i ha hi
 simpa only [List.getElem?_append_left (show i<u.length by omega), List.getElem?_append_left (show i+p<u.length by omega)] using he i ha hi

theorem greedy_steps {init : List ℕ} (m : ℕ) (v : List ℕ) (hf : Forced (word init m) v) (hs : NoSq (word init m ++ v)) : word init (m+v.length) = word init m ++ v := by
 induction v generalizing m with
 | nil => simp
 | cons c cs ih =>
   have hc : NoSq ((word init m ++ [c]) ++ cs) := by simpa using hs
   have e : next (word init m) = c := le_antisymm (Nat.sInf_le (s:={b : ℕ | ¬ EndsSq (word init m ++ [b])}) (noSq_ends (noSq_pre hc))) (by by_contra! h;exact next_ok _ (hf.1 _ h))
   have ee : word init (m+1) = word init m ++ [c] := by simp only [word,e]
   have out:=ih (m+1) (ee ▸ hf.2) (ee ▸ hc)
   rw [ee] at out;simpa [Nat.add_assoc,Nat.add_comm 1] using out

theorem ends_pad (p w : List ℕ) (h : EndsSq w) : EndsSq (p++w) := by
  induction p with | nil => exact h | cons k t ih => exact ends_mono k _ ih

theorem force_center (p : List ℕ) (hb : EndsSq (p ++ rot)) : Forced p center := by
  simp only [center, Forced, Nat.not_lt_zero, false_implies, implies_true, forall_const, true_and,List.append_assoc,List.cons_append,List.nil_append] 
  repeat' apply And.intro
  all_goals try exact True.intro
  all_goals intro m hm; interval_cases m
  all_goals first | exact hb | apply ends_pad p _; first | exact ⟨1,by decide,by decide,by decide⟩ | exact ⟨2,by decide,by decide,by decide⟩ | exact ⟨4,by decide,by decide,by decide⟩

theorem lemma42 (d : List ℕ) (n : ℕ) : Forced (liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)) center := force_center _ (blocked_rot d n)

def gHead : List ℕ := [0,1,0,2,0,3,0,1]

theorem gBlocked (d : List ℕ) (n : ℕ) (p : List ℕ) :
    Forced ((p ++ [2]) ++ big (d++[2,0,1,0,3]) (n+1)) (gHead ++ [2]) := by
  let h := liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)
  rw [big_step]; change Forced ((p ++ [2]) ++ ((h ++ center) ++ h)) (gHead ++ [2])
  let ctx := (p ++ [2]) ++ ((h ++ center) ++ h)
  have hb : EndsSq (ctx ++ rot) := by
    change EndsSq (((p ++ [2]) ++ ((h ++ center) ++ h)) ++ rot)
    have he : EndsSq (h ++ rot) := blocked_rot d n
    have he2 : EndsSq (((p ++ [2]) ++ (h ++ center)) ++ (h ++ rot)) := ends_pad _ _ he
    simpa only [List.append_assoc] using he2
  have hz : EndsSq (ctx ++ (gHead ++ [0])) := by
    let t := [2] ++ h ++ (gHead ++ [0])
    have hh := ends_twice p t (by simp [t])
    simpa only [t,ctx,gHead,center,List.append_assoc,List.cons_append,List.nil_append] using hh
  change Forced ctx (gHead ++ [2])
  simp only [gHead, List.cons_append,List.nil_append, Forced, Nat.not_lt_zero, false_implies, implies_true, true_and,List.append_assoc]
  repeat' apply And.intro
  all_goals try exact True.intro
  all_goals intro m hm; interval_cases m
  all_goals first | exact hb | exact hz | apply ends_pad ctx _; first | exact ⟨1,by decide,by decide,by decide⟩ | exact ⟨2,by decide,by decide,by decide⟩

theorem ends_decompose {w : List ℕ} (h : EndsSq w) : ∃ p t, t ≠ [] ∧ w = p ++ t ++ t := by
  obtain ⟨l,hl,hn,he⟩ := h
  let p := w.take (w.length-2*l)
  let t := (w.drop (w.length-2*l)).take l
  have split : w = p ++ w.drop (w.length-2*l) := (List.take_append_drop ..).symm
  have ed : (w.drop (w.length-2*l)).drop l = t := by rw [List.drop_drop,show w.length-2*l+l=w.length-l by omega]; exact he
  have et : w.drop (w.length-2*l) = t ++ t := by
    conv_rhs => rhs; rw [← ed]
    exact (List.take_append_drop l _).symm
  refine ⟨p,t,?_,by simpa only [List.append_assoc] using split.trans (congrArg (p++·) et)⟩
  intro ht; have hh := congrArg List.length ht; simp [t] at hh; omega

theorem ends_pairs {w : List ℕ} (h : EndsSq w) : EndsSq (pairs w) := by
  obtain ⟨p,t,ht,rfl⟩ := ends_decompose h
  rw [pairs_app,pairs_app]; apply ends_twice; cases t with | nil => contradiction | cons _ _ => simp [pairs]

theorem force_pairs {p v} (h : Forced p v) : Forced (pairs p) (pairs v) := by
  induction v generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := h
    change (_ ∧ _ ∧ _)
    refine ⟨by omega, ?_, ?_⟩
    · intro b hb; cases b with
      | zero => simpa only [List.append_assoc,List.cons_append,List.nil_append] using ends_twice (pairs p) [0] (by decide)
      | succ b => simpa [pairs_app,pairs,List.append_assoc] using ends_pairs (hx b (by omega))
    · simpa [pairs_app,pairs,List.append_assoc] using ih ht

theorem force_ruler (n : ℕ) : Forced [] (ruler n) := by
  induction n with
  | zero => exact ⟨by omega, trivial⟩
  | succ n ih => exact force_pairs ih

theorem force_pad {p v} (h : Forced p v) (u) : Forced (u++p) v := by
  induction v generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨fun b hb => by simpa only [List.append_assoc] using ends_pad u _ (h.1 b hb), by simpa only [List.append_assoc] using ih h.2⟩

theorem force_cat {p u v} : Forced p (u++v) ↔ Forced p u ∧ Forced (p++u) v := by
  induction u generalizing p with
  | nil => simp [Forced]
  | cons x xs ih => simp only [List.cons_append, Forced, ih,List.append_assoc,List.cons_append,List.nil_append,and_assoc]

theorem force_raise {p u : List ℕ} {m} (hf : Forced p (u++[m])) (he : EndsSq (p++u++[m])) : Forced p (u++[m+1]) := by
  obtain ⟨hu, hm⟩ := force_cat.mp hf
  refine force_cat.mpr ⟨hu, fun b hb => ?_, trivial⟩
  by_cases e : b=m
  · simpa [e] using he
  · exact hm.1 b (by omega)

theorem raised_double {p v : List ℕ} (h : Forced p v) (hp : EndsSq (p++v)) : Forced p (liftLast v) := by
  induction v using List.reverseRecOn with
  | nil => trivial
  | append_singleton u x ih =>
    rw [show liftLast (u++[x]) = u++[x+1] from List.modifyLast_concat _ _ _]
    exact force_raise h (by simpa only [List.append_assoc] using hp)

theorem lemma43_ind (d : List ℕ) (base : Forced center (liftLast (big (d++[2,0,1,0,3]) 0))) (n : ℕ) : Forced center (liftLast (big (d++[2,0,1,0,3]) n)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let v := liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)
    have hv : Forced center v := force_cat.mpr ⟨ih, by simpa using force_pad (force_ruler (n+5)) (center ++ liftLast (big (d++[2,0,1,0,3]) n))⟩
    have hc : Forced (center++v) center := force_pad (lemma42 d n) center
    have hv2 : Forced ((center++v)++center) v := force_pad hv (center++v)
    rw [big_step]; change Forced center (liftLast ((v ++ center) ++ v)); apply raised_double
    · exact force_cat.mpr ⟨force_cat.mpr ⟨hv,hc⟩, by simpa only [List.append_assoc] using hv2⟩
    · have hh := ends_twice [] (center ++ v) (by simp [center])
      simpa only [List.nil_append,List.append_assoc] using hh

def certRow (w : List ℕ) (m : ℕ) : List ℕ → Bool
  | [] => true
  | k::ks => (decide (0 < k ∧ (((m::w).drop k).take k).length = k) && decide ((m::w).take k = ((m::w).drop k).take k)) && certRow w (m+1) ks

def certBlock (w : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | ks::rs => certRow w 0 ks && certBlock (ks.length :: w) rs

theorem sq_rev {p : List ℕ} {k} (hk : 0 < k ∧ 2*k ≤ p.length) (he : p.take k = (p.drop k).take k) : EndsSq p.reverse := by
  let t := p.take k
  have e : p = t ++ t ++ p.drop (k+k) := by
    conv_rhs => lhs; rhs; change p.take k; rw [he]
    simp [t,List.append_assoc,← List.drop_drop]
  have hn : t.reverse ≠ [] := by intro h; have hh := congrArg List.length h; simp only [List.length_reverse,t,List.length_take,List.length_nil] at hh; omega
  have eqr := congrArg List.reverse e
  simp only [List.reverse_append] at eqr
  rw [eqr, ← List.append_assoc]; exact ends_twice _ _ hn


def tryKs : List ℕ := [1, 2, 3, 4, 6, 8, 12, 13, 16, 26, 31, 34, 52, 62, 68, 84, 255, 261, 510, 522, 622, 799, 1598, 1634, 2320]

def eqPrefix : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _, [] => false
  | k + 1, x :: xs, y :: ys => (x == y) && eqPrefix k xs ys

def hasSq (w : List ℕ) (b : ℕ) : List ℕ → Bool
  | [] => false
  | k :: ks => (decide (0 < k) && eqPrefix k (b :: w) ((b :: w).drop k)) || hasSq w b ks

def checkRow (w : List ℕ) (b : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => hasSq w b tryKs && checkRow w (b + 1) m

def checkForced (w : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => checkRow w 0 x && checkForced (x :: w) xs

theorem eqPrefix_sound : ∀ k (a c : List ℕ), eqPrefix k a c = true → k ≤ c.length ∧ a.take k = c.take k
  | 0, _, _, _ => ⟨Nat.zero_le _, rfl⟩
  | _ + 1, [], _, h => by simp [eqPrefix] at h
  | _ + 1, _ :: _, [], h => by simp [eqPrefix] at h
  | k + 1, x :: xs, y :: ys, h => by
    simp only [eqPrefix, Bool.and_eq_true, beq_iff_eq] at h
    have ih := eqPrefix_sound k xs ys h.2
    exact ⟨Nat.succ_le_succ ih.1, by simp [h.1, ih.2]⟩

theorem hasSq_sound {w : List ℕ} {b : ℕ} {ks : List ℕ} (h : hasSq w b ks = true) : EndsSq ((b :: w).reverse) := by
  induction ks with
  | nil => simp [hasSq] at h
  | cons k ks ih =>
    simp only [hasSq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hk, heq⟩ | h2
    · have hs := eqPrefix_sound k (b :: w) ((b :: w).drop k) heq
      rw [List.length_drop] at hs
      exact sq_rev ⟨hk, by omega⟩ hs.2
    · exact ih h2

theorem checkRow_sound {w : List ℕ} : ∀ a m, checkRow w a m = true → ∀ b, a ≤ b → b < a + m → EndsSq ((b :: w).reverse)
  | _, 0, _, _, hab, hlt => by omega
  | a, m + 1, h, b, hab, hlt => by
    simp only [checkRow, Bool.and_eq_true] at h
    by_cases e : b = a
    · subst e; exact hasSq_sound h.1
    · exact checkRow_sound (a + 1) m h.2 b (by omega) (by omega)

theorem checkForced_sound : ∀ (w u : List ℕ), checkForced w u = true → Forced w.reverse u
  | _, [], _ => trivial
  | w, x :: xs, h => by
    simp only [checkForced, Bool.and_eq_true] at h
    refine ⟨fun b hb => ?_, ?_⟩
    · simpa using checkRow_sound 0 x h.1 b (Nat.zero_le _) (by simpa using hb)
    · simpa using checkForced_sound (x :: w) xs h.2

theorem forced_of_check (p u : List ℕ) (h : checkForced p.reverse u = true := by decide +kernel) : Forced p u := by
  simpa using checkForced_sound p.reverse u h

theorem real43 (n : ℕ) : Forced center (liftLast (big (actualD ++ [2, 0, 1, 0, 3]) n)) := by
  apply lemma43_ind; unfold big; rw [lift_pairs]
  have hl : liftLast (positiveCode (actualD ++ [2, 0, 1, 0, 3]) 0) =
      (((actualD ++ [2, 0, 1, 0, 3]) ++ ruler 3) ++ [0, 1, 2, 0, 1]) ++ ((actualD ++ [2, 0, 1, 0, 3]) ++ liftLast (ruler 3)) := by
    unfold positiveCode
    rw [lift_cat _ _ (by simp [show ruler 3 ≠ [] by decide]), lift_cat _ _ (by decide : ruler 3 ≠ [])]
  rw [hl]
  change Forced (pairs [0, 1, 2, 0, 1]) _
  exact force_pairs (forced_of_check _ _)

theorem forced45 (n : ℕ) : let b := actualD ++ [2, 0, 1, 0, 3]; let p := liftLast (big b n); Forced p (ruler (n + 5) ++ center ++ (p ++ ruler (n + 5))) := by
  dsimp only
  let b := actualD ++ [2, 0, 1, 0, 3]
  let p := liftLast (big b n)
  let r := ruler (n + 5)
  change Forced p ((r ++ center) ++ (p ++ r))
  have hr : ∀ u, Forced u r := fun u => by simpa using force_pad (force_ruler (n + 5)) u
  have hc : Forced (p ++ r) center := lemma42 actualD n
  have hp : Forced ((p ++ r) ++ center) p := force_pad (real43 n) (p ++ r)
  exact force_cat.mpr ⟨force_cat.mpr ⟨hr _, hc⟩, by rw [← List.append_assoc]; exact force_cat.mpr ⟨hp, hr _⟩⟩

theorem bd37 : baseD = frontD ++ [1, 2, 0, 1, 0, 3] := rfl

theorem allRaised37 (n : ℕ) : NoSq (center ++ liftLast (big baseD n)) := by
  induction n with
  | zero => exact actualBase37
  | succ n ih =>
    rw [bd37] at ih ⊢; apply induction37 _ _ _ ih; intro x hx
    have h : (frontD ++ [1, 2, 0, 1, 0, 3]).all (· ≤ 3) := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem everyLeft (n : ℕ) : NoSq (Z ++ big B (2 + n)) := by
  apply concreteLeft39 _ n
  exact allRaised37
end UnitedLeft

namespace TagPositions
open UnitedLeft (Z)
def tag : List ℕ := [0,1,0,2,0,3,0,1,2]
def checkTag (j : ℕ) : List ℕ → Bool
 | [] => true
 | a::l => (!tag.isPrefixOf (a::l) || (j == 0 || j == 1634)) && checkTag (j+1) l
theorem checkTag_sound (j i : ℕ) (l : List ℕ) (h : checkTag j l)
 (e : tag.isPrefixOf (l.drop i)) : j+i=0 ∨ j+i=1634 := by
 induction l generalizing j i with
 | nil => simp [tag] at e
 | cons a l ih =>
   simp only [checkTag,Bool.and_eq_true] at h
   cases i with
   | zero => simp only [List.drop_zero] at e;simpa [e] using h.1
   | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1) i h.2 (by simpa using e)

theorem tagPositions (i : ℕ) (e : tag.isPrefixOf (Z.drop i)) : i=0 ∨ i=1634 := by
 simpa using checkTag_sound 0 i Z (by decide +kernel) e
end TagPositions

namespace SeamTag
open TagPositions (tag)
open UnitedLeft (Z)

theorem seamTagTable : ∀ i : Fin 8,
    Z.drop (3226-(i.val+1)) ≠ tag.take (i.val+1) ∧
    Z.take (9-(i.val+1)) ≠ tag.drop (i.val+1) := by decide +kernel
theorem noStraddlingTag (k : ℕ) (hk : 0<k) (hk' : k<9) :
    Z.drop (Z.length-k) ≠ tag.take k ∧ Z.take (9-k) ≠ tag.drop k := by
 have len : Z.length=3226 := by decide +kernel
 have h := seamTagTable ⟨k-1,by omega⟩
 simpa only [len,show k-1+1=k by omega] using h
end SeamTag

namespace TagLocal
open TagPositions (tag tagPositions)
open UnitedLeft (Z B big positiveCode grounded39)
open SeamTag (noStraddlingTag)

def AtTag (w : List ℕ) (i : ℕ) := ∀ j<9, w[i+j]?=tag[j]?
theorem tagZloc (i : ℕ) (h : AtTag Z i) : i=0 ∨ i=1634 := by
 apply tagPositions i
 apply List.isPrefixOf_iff_prefix.mpr
 apply List.prefix_iff_eq_take.mpr
 apply List.ext_getElem?;intro j
 change tag[j]?=((Z.drop i).take 9)[j]?
 rw [List.getElem?_take,List.getElem?_drop]
 split
 next hj => exact (h _ hj).symm
 next hj => apply List.getElem?_eq_none;change 9 ≤ j;omega
theorem notPositive (n i : ℕ) (h : AtTag (big B n) i) : False := by
 have e := h 7 (by decide);have f:=h 8 (by decide)
 exact grounded39 (positiveCode B n) (i+7) e f
theorem rightStraddle (w : List ℕ) (i : ℕ) (hi : i<Z.length) (endp : Z.length < i+9) (h : AtTag (Z++w) i) : False := by
 let k:=Z.length-i
 apply (noStraddlingTag k (by dsimp [k];omega) (by dsimp [k];omega)).1
 rw [show Z.length-k=i by dsimp [k];omega];apply List.ext_getElem?;intro j
 rw [List.getElem?_take,List.getElem?_drop];split
 next hj => have e:=h j (by dsimp [k] at hj;omega);rwa [List.getElem?_append_left (by dsimp [k] at hj;omega)] at e
 next hj => apply List.getElem?_eq_none;dsimp [k] at hj;omega
theorem leftStraddle (v w : List ℕ) (i : ℕ) (hi : i<v.length) (endp : v.length < i+9) (h : AtTag (v++(Z++w)) i) : False := by
 let k:=v.length-i
 have hk : k<9 := by dsimp [k];omega
 have zl : 9 ≤ Z.length := by decide +kernel
 apply (noStraddlingTag k (by dsimp [k];omega) hk).2
 apply List.ext_getElem?;intro j;rw [List.getElem?_take,List.getElem?_drop];split
 next hj =>
   have e:=h (k+j) (by omega)
   rw [show i+(k+j)=v.length+j by dsimp [k];omega,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)] at e
   exact e
 next hj => symm;apply List.getElem?_eq_none;change 9 ≤ k+j;omega
end TagLocal

namespace PeriodAlias
open UnitedLeft (Z B big)

theorem periodAlias (w : List ℕ) (a u : ℕ) (ha : a ≤ u) (he : u+3226 ≤ a+3268)
 (left : a < u → w[u-1]? ≠ w[u+1633]?) (right : w[u+1633]? ≠ w[u+3267]?) :
 ¬ (∀ i, a ≤ i → i < a+1634 → w[i]? = w[i+1634]?) := by
 intro h
 by_cases e : a=u
 · subst a; apply right; simpa only [show u+1633+1634=u+3267 by omega] using h (u+1633) (by omega) (by omega)
 · apply left (by omega); simpa only [show u-1+1634=u+1633 by omega] using h (u-1) (by omega) (by omega)
theorem actualAlias (l r : List ℕ) (a : ℕ) (ha : a ≤ l.length) (he : l.length+3226 ≤ a+3268)
 (left : a < l.length → l[l.length-1]? ≠ some 2) (right : r[41]? ≠ some 2) :
 ¬ (∀ i, a ≤ i → i < a+1634 → (l++(Z++r))[i]? = (l++(Z++r))[i+1634]?) := by
 have len : Z.length=3226 := by decide +kernel
 have atZ : (l++(Z++r))[l.length+1633]?=some 2 := by
   rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)]; decide +kernel
 apply periodAlias _ a l.length ha he
 · intro h; rw [atZ,List.getElem?_append_left (by omega)];exact left h
 · rw [atZ,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_right (by omega),len];exact Ne.symm right
end PeriodAlias

namespace PositiveAlias
open UnitedLeft (Z B big big_step stable39 ruler top_ruler last_cat_at)
open PeriodAlias (actualAlias)

theorem after41 (n : ℕ) : (big B n)[41]? = some 4 := by
 have h:= (stable39 (b:=B) (by
   intro x hx
   have hb : B.all (· ≤ 3) := by decide +kernel
   exact of_decide_eq_true (List.all_eq_true.mp hb x hx)) (k:=42) (i:=0) (by decide +kernel) n).1
 simp only [Nat.zero_add] at h
 have e := congrArg (fun t : List ℕ => t[41]?) h
 simp only [List.getElem?_take_of_lt (by decide : 41<42)] at e
 exact e.trans (by decide)
theorem beforeLast (n : ℕ) : (big B n)[(big B n).length-1]? = some (n+4) := by
 cases n with
 | zero => decide +kernel
 | succ n =>
   rw [big_step,← List.append_assoc];exact last_cat_at (top_ruler (n+5))
theorem positiveAlias (m n a : ℕ) (ha : a ≤ (big B m).length) (he : (big B m).length+3226 ≤ a+3268) :
 ¬ (∀ i, a ≤ i → i < a+1634 → (big B m++(Z++big B n))[i]? = (big B m++(Z++big B n))[i+1634]?) := by
 apply actualAlias _ _ _ ha he
 · intro _;rw [beforeLast];simp
 · rw [after41];decide
end PositiveAlias

namespace TwinWindow
def sameAt (w : List ℕ) (x y k : ℕ) := ∀ j < k, w[x+j]?  = w[y+j]? 

theorem twinWindow (w : List ℕ) (a p x y k : ℕ) (hp : 0<p) (ax : a ≤ x)
 (xy : x+k ≤ y) (ye : y+k ≤ a+2*p)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? =w[i+p]? ) :
 ∃ z t, (z=x ∨ z=y) ∧ a ≤ t ∧ t+k ≤ a+2*p ∧ (t+p=z ∨ z+p=t) ∧ sameAt w z t k := by
 have copy (z) (az : a ≤ z) (ze : z+k ≤ a+2*p) (side : z+k ≤ a+p ∨ a+p ≤ z) :
     ∃ t, a ≤ t ∧ t+k ≤ a+2*p ∧ (t+p=z ∨ z+p=t) ∧ sameAt w z t k := by
   rcases side with l|r
   · refine ⟨z+p,by omega,by omega,Or.inr rfl,?_⟩
     intro j hj; simpa only [show z+p+j=z+j+p by omega] using sq (z+j) (by omega) (by omega)
   · refine ⟨z-p,by omega,by omega,Or.inl (by omega),?_⟩
     intro j hj; have h:=sq (z-p+j) (by omega) (by omega)
     rwa [show z-p+j+p=z+j by omega, eq_comm] at h
 by_cases h : x+k ≤ a+p ∨ a+p ≤ x
 · obtain ⟨t,ht⟩:=copy x ax (by omega) h; exact ⟨x,t,Or.inl rfl,ht⟩
 · obtain ⟨t,ht⟩:=copy y (by omega) ye (Or.inr (by omega)); exact ⟨y,t,Or.inr rfl,ht⟩
end TwinWindow

namespace MiddlePZP
open TagLocal (AtTag tagZloc notPositive rightStraddle leftStraddle)
open UnitedLeft (Z B big)
open TagPositions (tag)
open TwinWindow (twinWindow sameAt)
open PositiveAlias (positiveAlias)

theorem locPZP (m n i : ℕ) (h : AtTag (big B m ++ (Z ++ big B n)) i) :
 i=(big B m).length ∨ i=(big B m).length+1634 := by
 let l:=big B m;let r:=big B n
 change AtTag (l++(Z++r)) i at h
 by_cases hl : i<l.length
 · by_cases e : i+9 ≤ l.length
   · exfalso;apply notPositive m i; intro j hj; have v:=h j hj; rwa [List.getElem?_append_left (by omega)] at v
   · exact (leftStraddle l r i hl (by omega) h).elim
 · let d:=i-l.length
   have ih : AtTag (Z++r) d := by
     intro j hj;have v:=h j hj; rw [List.getElem?_append_right (by omega),show i+j-l.length=d+j by dsimp [d];omega] at v;exact v
   by_cases hz : d < Z.length
   · by_cases e : d+9 ≤ Z.length
     · have zz:= tagZloc d (by intro j hj;have v:=ih j hj;rwa [List.getElem?_append_left (by omega)] at v)
       change i=l.length ∨ i=l.length+1634;dsimp [d] at zz;omega
     · exact (rightStraddle r d hz (by omega) ih).elim
   · exfalso;apply notPositive n (d-Z.length);intro j hj; have v:=ih j hj
     rwa [List.getElem?_append_right (by omega),show d+j-Z.length=d-Z.length+j by omega] at v
theorem tagAtBoth (i : ℕ) (hi : i=0 ∨ i=1634) : AtTag Z i := by
 rcases hi with rfl|rfl <;> intro j hj <;> interval_cases j <;> decide +kernel
theorem middlePZP (m n a p : ℕ) (hp : 0<p) (ha : a ≤ (big B m).length) (he : (big B m).length+3226 ≤ a+2*p) :
 ¬ (∀ i, a ≤ i → i<a+p → (big B m++(Z++big B n))[i]?=(big B m++(Z++big B n))[i+p]?) := by
 let l:=big B m;let r:=big B n;let w:=l++(Z++r)
 change a ≤ l.length at ha;change l.length+3226 ≤ a+2*p at he
 intro sq
 obtain ⟨z,t,which,_,_,dist,eq⟩:=twinWindow w a p l.length (l.length+1634) 9 hp ha (by omega) (by omega) sq
 have marker (d) (hd : d=0 ∨ d=1634) : AtTag w (l.length+d) := by
   have zl : Z.length=3226 := by decide +kernel
   intro j hj;change (l++(Z++r))[l.length+d+j]?=tag[j]?
   rw [List.getElem?_append_right (by omega),show l.length+d+j-l.length=d+j by omega,List.getElem?_append_left (by omega)];exact tagAtBoth d hd j hj
 have hz : AtTag w z := by
   rcases which with h|h
   · simpa [h] using marker 0 (Or.inl rfl)
   · simpa [h] using marker 1634 (Or.inr rfl)
 have ht := locPZP m n t (by intro j hj;exact (eq j hj).symm.trans (hz j hj))
 change t=l.length ∨ t=l.length+1634 at ht
 have per : p=1634 := by omega
 subst p;exact positiveAlias m n a ha he sq
end MiddlePZP

namespace AlignChunk
theorem alignChunk (w : List ℕ) (start : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?)
 (first : ∀ t, (∀ j < 1634, w[x+j]? = w[t+j]?) → start t)
 (second : ∀ t, (∀ j < 10, w[x+1633+j]? = w[t+j]?) → ∃ y, start y ∧ t=y+1633) :
 ∃ y, start y ∧ (y+p=x ∨ x+p=y) := by
 have copy (z k : ℕ) (az : a≤z) (ze : z+k≤a+2*p) (side : z+k≤a+p ∨ a+p≤z) :
     ∃ t, (t+p=z ∨ z+p=t) ∧ ∀ j<k, w[z+j]?=w[t+j]? := by
   rcases side with l|r
   · refine ⟨z+p,Or.inr rfl,?_⟩
     intro j hj; simpa only [show z+p+j=z+j+p by omega] using sq (z+j) (by omega) (by omega)
   · refine ⟨z-p,Or.inl (by omega),?_⟩
     intro j hj; have h:=sq (z-p+j) (by omega) (by omega)
     rwa [show z-p+j+p=z+j by omega, eq_comm] at h
 by_cases h : x+1634≤a+p ∨ a+p≤x
 · obtain ⟨t,ht,he⟩:=copy x 1634 ax (by omega) h
   exact ⟨t,first t he,ht⟩
 · obtain ⟨t,ht,he⟩:=copy (x+1633) 10 (by omega) (by omega) (Or.inr (by omega))
   obtain ⟨y,hy,ety⟩:=second t he
   exact ⟨y,hy,by omega⟩
end AlignChunk

namespace AlignMarked
open AlignChunk (alignChunk)

theorem alignMarked (w : List ℕ) (start T : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (tags : ∀ y, start y → T y ∧ T (y+1634))
 (loc : ∀ t, T t → ∃ y, start y ∧ (t=y ∨ t=y+1634))
 (copyTag : ∀ z t, T z → (∀ j<9, w[z+j]?=w[t+j]?) → T t)
 (mid : ∀ y, start y → w[y+1633]? = some 2)
 (post : ∀ y, start y → w[y+3267]? ≠ some 2)
 (pre : ∀ y, start (y+1) → w[y]? ≠ some 2)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) :
 ∃ y, start y ∧ (y+p=x ∨ x+p=y) := by
 apply alignChunk w start a p x ax xe origin sq
 · intro t eq
   obtain ⟨y,hy,h|h⟩ := loc t (copyTag x t (tags x origin).1 (fun j hj => eq j (by omega)))
   · simpa [h] using hy
   · exfalso;apply post y hy
     have h' := eq 1633 (by decide)
     rw [mid x origin,h,show y+1634+1633=y+3267 by omega] at h';exact h'.symm
 · intro t eq
   have ht : T (t+1) := copyTag (x+1634) (t+1) (tags x origin).2 (by
     intro j hj;simpa only [show x+1633+(1+j)=x+1634+j by omega,show t+(1+j)=t+1+j by omega] using eq (1+j) (by omega))
   obtain ⟨y,hy,h|h⟩ := loc _ ht
   · exfalso;apply pre t (h.symm ▸ hy)
     have e:=eq 0 (by decide);simp only [Nat.add_zero,mid x origin] at e;exact e.symm
   · exact ⟨y,hy,by omega⟩
end AlignMarked

namespace ChainLoc
open TagLocal (AtTag tagZloc notPositive rightStraddle leftStraddle)
open UnitedLeft (Z B big)
def chain : List ℕ → List ℕ
 | [] => Z
 | n::ns => Z ++ (big B n ++ chain ns)
def starts : List ℕ → ℕ → Prop
 | [],y => y=0
 | n::ns,y => y=0 ∨ ∃ t, starts ns t ∧ y=Z.length+(big B n).length+t
theorem tailFrom (ns) : ∃ v, chain ns=Z++v := by cases ns <;> simp [chain]
theorem locChain (ns : List ℕ) (i) (h : AtTag (chain ns) i) :
 ∃ y, starts ns y ∧ (i=y ∨ i=y+1634) := by
 induction ns generalizing i with
 | nil => exact ⟨0,rfl,tagZloc i h⟩
 | cons n ns ih =>
   let p:=big B n
   change AtTag (Z++(p++chain ns)) i at h
   by_cases hz : i < Z.length
   · by_cases he : i+9 ≤ Z.length
     · refine ⟨0,Or.inl rfl,tagZloc i ?_⟩; intro j hj;have e:=h j hj;rwa [List.getElem?_append_left (by omega)] at e
     · exact (rightStraddle _ i hz (by omega) h).elim
   · let d:=i-Z.length
     have h' : AtTag (p++chain ns) d := by
       intro j hj;have e:=h j hj;rwa [List.getElem?_append_right (by omega),show i+j-Z.length=d+j by dsimp [d];omega] at e
     by_cases hd : d<p.length
     · by_cases he : d+9 ≤ p.length
       · exfalso;apply notPositive n d;intro j hj;have e:=h' j hj;rwa [List.getElem?_append_left (by omega)] at e
       · obtain ⟨v,hv⟩:=tailFrom ns;rw [hv] at h';exact (leftStraddle p v d hd (by omega) h').elim
     · have tail : AtTag (chain ns) (d-p.length) := by
         intro j hj;have e:=h' j hj;rwa [List.getElem?_append_right (by omega),show d+j-p.length=d-p.length+j by omega] at e
       obtain ⟨t,ht,hor⟩:=ih _ tail
       refine ⟨Z.length+p.length+t,Or.inr ⟨t,ht,rfl⟩,?_⟩;dsimp [d] at *;omega
end ChainLoc

namespace ChainAlignment
open ChainLoc (chain starts locChain)
open TagLocal (AtTag)
open UnitedLeft (Z B big)
open PositiveAlias (beforeLast after41)
open MiddlePZP (tagAtBoth)
open AlignMarked (alignMarked)

theorem marksChain (ns : List ℕ) (y : ℕ) (hy : starts ns y) :
 (∀ j < 3226, (chain ns)[y+j]?=Z[j]?) ∧ (chain ns)[y+3267]? ≠ some 2 ∧ (∀ u, y=u+1 → (chain ns)[u]? ≠ some 2) := by
 have zl : Z.length=3226 := by decide +kernel
 induction ns generalizing y with
 | nil =>
   change y=0 at hy;subst y
   refine ⟨by simp [chain],?_,by omega⟩
   change Z[3267]? ≠ some 2;rw [List.getElem?_eq_none (by omega)];decide
 | cons n ns ih =>
   let p:=big B n
   change _ ∧ (Z++(p++chain ns))[y+3267]? ≠ some 2 ∧ _
   rcases hy with h|⟨t,ht,h⟩
   · subst y; refine ⟨?_,?_,by omega⟩
     · intro j hj;change (Z++(p++chain ns))[0+j]?=Z[j]?;rw [Nat.zero_add,List.getElem?_append_left (by omega)]
     · rw [List.getElem?_append_right (by omega),zl];change (p++chain ns)[41]? ≠ some 2
       have e:=after41 n;change p[41]?=some 4 at e
       have bound : 41<p.length := by by_contra! bad;rw [List.getElem?_eq_none bad] at e; cases e
       rw [List.getElem?_append_left bound,e];decide
   · change y=Z.length+p.length+t at h
     obtain ⟨hz,hr,hl⟩:=ih _ ht
     have shift (j) : (chain (n::ns))[y+j]? = (chain ns)[t+j]? := by
       change (Z++(p++chain ns))[y+j]?=_
       rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show y+j-Z.length-p.length=t+j by omega]
     refine ⟨fun j hj => (shift j).trans (hz j hj),?_,?_⟩
     · change (chain (n::ns))[y+3267]? ≠ some 2;rw [shift];exact hr
     · intro u hu;cases t with
       | zero =>
         have e:=beforeLast n;change p[p.length-1]?=some (n+4) at e
         have pos : 0<p.length := by by_contra! bad;rw [List.getElem?_eq_none (by omega)] at e; cases e
         change (Z++(p++chain ns))[u]? ≠ some 2
         rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show u-Z.length=p.length-1 by omega,e];simp
       | succ v =>
         change (Z++(p++chain ns))[u]? ≠ some 2
         rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show u-Z.length-p.length=v by omega];exact hl v rfl
theorem chainAlignment (ns : List ℕ) (a p x) (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (hx : starts ns x)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ y, starts ns y ∧ (y+p=x ∨ x+p=y) := by
 apply alignMarked (chain ns) (starts ns) (AtTag (chain ns)) a p x ax xe hx _ (locChain ns) _ _ _ _ sq
 · intro y hy;have e:=(marksChain ns y hy).1
   constructor
   · intro j hj;exact (e j (by omega)).trans (by simpa only [Nat.zero_add] using tagAtBoth 0 (Or.inl rfl) j hj)
   · intro j hj;rw [Nat.add_assoc];exact (e _ (by omega)).trans (tagAtBoth _ (Or.inr rfl) j hj)
 · intro z t hz eq j hj;exact (eq j hj).symm.trans (hz j hj)
 · intro y hy;exact ((marksChain ns y hy).1 1633 (by decide)).trans (by decide +kernel)
 · intro y hy;exact (marksChain ns y hy).2.1
 · intro y hy;exact (marksChain ns (y+1) hy).2.2 y rfl
end ChainAlignment

namespace NoThreeTag
open ChainLoc (starts chain locChain)
open UnitedLeft (Z B big)
open ChainAlignment (marksChain)
open TagLocal (AtTag)
open PositiveAlias (beforeLast)

theorem beforeThree (ns : List ℕ) (x) (hx : starts ns (x+1)) : (chain ns)[x]? ≠ some 3 := by
 induction ns generalizing x with
 | nil => change x+1=0 at hx;omega
 | cons n ns ih =>
   let u := big B n
   rcases hx with h|⟨t,ht,he⟩
   · omega
   · change x+1=Z.length+u.length+t at he
     change (Z++(u++chain ns))[x]? ≠ some 3
     cases t with
     | zero =>
       have h:=beforeLast n;change u[u.length-1]?=some (n+4) at h
       have pos : 0<u.length := by by_contra! h';rw [List.getElem?_eq_none (by omega)] at h; cases h
       rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show x-Z.length=u.length-1 by omega,h];simp
     | succ t =>
       rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show x-Z.length-u.length=t by omega];exact ih t ht
theorem noThreeTag (ns : List ℕ) (i) (ht : AtTag (chain ns) (i+1)) : (chain ns)[i]? ≠ some 3 := by
 obtain ⟨y,hy,h|h⟩:=locChain ns (i+1) ht
 · exact beforeThree _ _ (h.symm ▸ hy)
 · have e:=(marksChain ns y hy).1 1633 (by decide)
   rw [show i=y+1633 by omega,e]; decide +kernel
end NoThreeTag

namespace SeedBound
open UnitedLeft (Z B big NoSq)
open ChainLoc (chain)
open TagLocal (AtTag)
open TagPositions (tag)
open NoThreeTag (noThreeTag)
open ChainAlignment (marksChain)
open MiddlePZP (tagAtBoth)
open ChainLoc (starts)
theorem seedBound (y : List ℕ) (last : y[y.length-1]?=some 3) (ns : List ℕ)
 (a p : ℕ) (cross : a<y.length) (sq : ∀ i, a ≤ i → i < a+p → (y++chain ns)[i]?=(y++chain ns)[i+p]?) : a+2*p ≤ 2*y.length+16 := by
 by_contra! bad
 have mid : y.length+9 ≤ a+p := by omega
 have starts0 : starts ns 0 := by cases ns <;> simp [starts]
 have tags (j) (hj:j<9) : (chain ns)[j]?=tag[j]? := ((by simpa using (marksChain ns 0 starts0).1 j (by omega)) : (chain ns)[j]?=Z[j]?).trans (by simpa using tagAtBoth 0 (Or.inl rfl) j hj)
 have ht : AtTag (chain ns) ((p-1)+1) := by
   intro j hj
   have e:=sq (y.length+j) (by omega) (by omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show y.length+j-y.length=j by omega,show y.length+j+p-y.length=p-1+1+j by omega] at e
   exact e.symm.trans (tags j hj)
 apply noThreeTag ns (p-1) ht
 have e:=sq (y.length-1) (by omega) (by omega)
 rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show y.length-1+p-y.length=p-1 by omega,last] at e;exact e.symm
end SeedBound

namespace SeedShortCore
open UnitedLeft
def unpack3 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => (v % 8) :: unpack3 n (v / 8)
def Y_chunks : List ℕ := [0x4220a088408441, 0x610218210218442, 0x608408610210608, 0x20a088418218408, 0x43411050442042, 0x211050442043042, 0xc10810c8282210, 0x88408441411081, 0x8840844140840a, 0x60840864204220a, 0x44204220a088408, 0x210218210219050, 0x43411081088282, 0x211050442043042, 0x810c10810c2210, 0x42043081083043, 0x504420c10c2043, 0x21a088282210211, 0x88282210218210, 0x608408641411081, 0x44204220a088408, 0x44204220a042050, 0x42043210211050, 0x210211050442043, 0x810c10810c8282, 0x21a088408441411, 0x210218210220210, 0x81088282210220, 0x408608408641411, 0x5044204220a088, 0x218210220210219, 0x88282210220210, 0x608408641411081, 0x44204220a088408, 0x44204220a042050, 0x42043210211050, 0x210211050442043, 0x810c10810c8282, 0x21a088408441411, 0x88282210218210, 0x408608408611081, 0x210218408418218, 0x282210608610218, 0xd0441411081088, 0x4414110810c1081, 0x4204320a088408, 0x210211050442043, 0x210211050210282, 0x210219081088282, 0x81088282210218, 0x408608408641411, 0xd044204220a088, 0x4414110810c1081, 0x43042043088408, 0x810c20420c10c2, 0x4110830430810c1, 0x68220a088408441, 0x408608408808408, 0x4220a088408808, 0x218210219050442, 0x411081088282210, 0x608408808408641, 0x20a088408808408, 0x210219050442042, 0x81088282210218, 0x81088281081411, 0x810c8408441411, 0x4084414110810c1, 0x4304204320a088, 0x682210211050442, 0x20a088408608408, 0x218210218442042, 0x408610210608610, 0x88418218408608, 0x41105044204220a, 0x50442043042043, 0x810c8282210211, 0x4084414110810c1, 0x40844140840a088, 0x40864204220a088, 0x4220a088408608, 0x218210219050442, 0x411081088282210, 0x50442043042043, 0xc10810c2210211, 0x43081083043081, 0x4420c10c2043042, 0x408682210211050, 0x4220a088408608, 0x218210219050442, 0x411081088282210, 0x411081088281081, 0xc10810c8408441, 0x88408441411081, 0x44204304204320a, 0x408682210211050, 0x4220a088408608, 0x610218210218442, 0x608408610210608, 0x20a088418218408, 0x408443042043042, 0xd044204220a088, 0x4414110810c1081, 0x4204320a088408, 0x210211050442043, 0x210211050210282, 0x210219081088282, 0x81088282210218, 0x408608408641411, 0xd044204220a088, 0x4414110810c1081, 0x43042043088408, 0x810c20420c10c2, 0x4110830430810c1, 0x68220a088408441, 0x20a088408608408, 0x210219050442042, 0x81088282210218, 0x81088281081411, 0x810c8408441411, 0x4084414110810c1, 0x4304204320a088, 0x682210211050442, 0x20a088408608408, 0x218210218442042, 0x408610210608610, 0x88418218408608, 0x810d044204220a, 0x4084414110810c1, 0x4304204320a088, 0x282210211050442, 0x282210211050210, 0x218210219081088, 0x411081088282210, 0x88408608408641, 0x810d044204220a, 0x4084414110810c1, 0xc2043042043088, 0xc10810c20420c1, 0x441411083043081, 0x81088608408608, 0x21a088408441411, 0x210218210220210, 0x81088282210220, 0x408608408641411, 0x5044204220a088, 0x218210220210219, 0x88282210220210, 0x608408641411081, 0x44204220a088408, 0x44204220a042050, 0x42043210211050, 0x210211050442043, 0x810c10810c8282, 0x21a088408441411, 0x88282210218210, 0x408608408611081, 0x210218408418218, 0x282210608610218, 0xd0441411081088, 0x4414110810c1081, 0x4204320a088408, 0x210211050442043, 0x210211050210282, 0x210219081088282, 0x81088282210218, 0x408608408641411, 0xd044204220a088, 0x4414110810c1081, 0x43042043088408, 0x810c20420c10c2, 0x4110830430810c1, 0x68220a088408441, 0x408608408808408, 0x4220a088408808, 0x218210219050442, 0x411081088282210, 0x608408808408641, 0x20a088408808408, 0x210219050442042, 0x81088282210218, 0x81088281081411, 0x810c8408441411, 0x4084414110810c1, 0x4304204320a088, 0x682210211050442, 0x20a088408608408, 0x218210218442042, 0x408610210608610, 0x88418218408608, 0x41105044204220a, 0x50442043042043, 0x810c8282210211, 0x4084414110810c1, 0x40844140840a088, 0x40864204220a088, 0x4220a088408608, 0x218210219050442, 0x411081088282210, 0x50442043042043, 0xc10810c2210211, 0x43081083043081, 0x4420c10c2043042, 0x408682210211050, 0x4220a088408608, 0x218210219050442, 0x411081088282210, 0x411081088281081, 0xc10810c8408441, 0x88408441411081, 0x44204304204320a, 0x408682210211050, 0x4220a088408608, 0x610218210218442, 0x608408610210608, 0x20a088418218408, 0x408443042043042, 0xd044204220a088, 0x4414110810c1081, 0x4204320a088408, 0x210211050442043, 0x210211050210282, 0x210219081088282, 0x81088282210218, 0x408608408641411, 0xd044204220a088, 0x4414110810c1081, 0x43042043088408, 0x810c20420c10c2, 0x4110830430810c1, 0x68220a088408441, 0x20a088408608408, 0x210219050442042, 0x81088282210218, 0x81088281081411, 0x810c8408441411, 0x4084414110810c1, 0x4304204320a088, 0x682210211050442, 0x20a088408608408, 0x218210218442042, 0x408610210608610, 0x88418218408608, 0x810d044204220a, 0x4084414110810c1, 0x4304204320a088, 0x282210211050442, 0x282210211050210, 0x218210219081088, 0x411081088282210, 0x88408608408641, 0x810d044204220a, 0x4084414110810c1, 0xc2043042043088, 0xc10810c20420c1, 0x441411083043081, 0x420c8608408608, 0x430810c10810c2]
def t226x : List ℕ := Y_chunks.flatMap (unpack3 20) ++ unpack3 17 0x3042043081083
def t460x := Z
def t571x := (big B 0).take 1967
def target := t226x ++ t460x ++ t571x
def pY : ℕ × ℕ × ℕ × ℕ := pCombine (plFlat (unpack3 20) Y_chunks) (planes32 (unpack3 17 0x3042043081083))
def pT571 : ℕ × ℕ × ℕ × ℕ := pCombine (pCombine (pCombine pPB pR4) pC) (planes32 ((pairs B).take 369))
theorem pT571_eq : pT571 = pl t571x := by
  have h0 : big B 0 = ((pairs B ++ ruler 4) ++ center) ++ (pairs B ++ ruler 4) := by
    simp only [big, positiveCode, pairs_app]; rfl
  have h1 : (((pairs B ++ ruler 4) ++ center).length) = 1598 := by decide +kernel
  have h2 : 369 ≤ (pairs B).length := by decide +kernel
  have ht : t571x = ((pairs B ++ ruler 4) ++ center) ++ (pairs B).take 369 := by
    rw [t571x, h0, List.take_append, List.take_of_length_le (by omega), h1, List.take_append_of_le_length (by omega)]
  rw [ht]; simp only [pT571, pPB_eq, pR4, pC, pl_append, planes32_eq]
private def cert_pl : PLift (NoSq target) :=
  ⟨noSq_of_planes _ (pCombine (pCombine pY pZ) pT571)
    (by simp only [target, pY, t226x, t460x, pZ_eq, pT571_eq, pl_append, plFlat_eq, planes32_eq])
    440 12 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)⟩
theorem cert : NoSq target := cert_pl.down
theorem t226xl : t226x.length = 5177 := by decide +kernel
theorem t460xl : t460x.length = 3226 := by decide +kernel
theorem t571xl : t571x.length = 1967 := by decide +kernel
end SeedShortCore

namespace PieceOne
open UnitedLeft (Z B big NoSq noSq_of_planes pCombine pZ pBig1 pZ_eq pBig1_eq pl_append)
private def smallLocal1_pl : PLift (NoSq ((Z ++ big B 1) ++ Z)) :=
  ⟨noSq_of_planes _ (pCombine (pCombine pZ pBig1) pZ)
    (by simp only [pZ_eq, pBig1_eq, pl_append])
    410 16 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)⟩
theorem smallLocal1 : NoSq ((Z ++ big B 1) ++ Z) := smallLocal1_pl.down
end PieceOne

namespace SmallLocal0
open UnitedLeft (Z B big NoSq noSq_of_planes pCombine pZ pBig0 pZ_eq pBig0_eq pl_append)
private def smallLocal0_pl : PLift (NoSq ((Z ++ big B 0) ++ Z)) :=
  ⟨noSq_of_planes _ (pCombine (pCombine pZ pBig0) pZ)
    (by simp only [pZ_eq, pBig0_eq, pl_append])
    410 12 (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel)⟩
theorem smallLocal0 : NoSq ((Z ++ big B 0) ++ Z) := smallLocal0_pl.down
end SmallLocal0

namespace PrefixMismatch
open UnitedLeft (Z B big big_step stable39 pk_pairs pk_code liftLast center ruler)

theorem Bbound (x) (hx : x ∈ B) : x ≤ 3 := by
 have hb : B.all (· ≤ 3) := by decide +kernel
 exact of_decide_eq_true (List.all_eq_true.mp hb x hx)
theorem largerMismatch (n k : ℕ) : ∃ j, j<(big B n).length ∧ j<(big B (n+1+k)).length ∧
 (big B n)[j]? ≠ (big B (n+1+k))[j]? := by
 obtain ⟨t,ht,_⟩ := pk_pairs (pk_code Bbound n)
 change big B n = t++[n+3+1] at ht
 have step : big B (n+1) = ((t++[n+3+1+1]) ++ ruler (n+5)) ++ center ++ ((t++[n+3+1+1]) ++ ruler (n+5)) := by
   rw [big_step,ht];rw [show liftLast (t++[n+3+1])=t++[n+3+1+1] from List.modifyLast_concat _ _ _]
 have b : t.length+1 < (big B (n+1)).length := by rw [step];simp only [List.length_append,List.length_singleton];omega
 obtain ⟨h,b'⟩:=stable39 Bbound b k
 refine ⟨t.length,by rw [ht];simp,by omega,?_⟩
 have e:=congrArg (fun w : List ℕ => w[t.length]?) h
 simp only [List.getElem?_take_of_lt (Nat.lt_succ_self _)] at e
 rw [e,ht,step];simp only [List.append_assoc,List.getElem?_append_right (le_refl t.length),Nat.sub_self,List.cons_append,List.nil_append,List.getElem?_cons_zero,ne_eq,Option.some.injEq];omega
end PrefixMismatch

namespace EndpointD
open UnitedLeft (Z B big)
open PositiveAlias (beforeLast)
open PrefixMismatch (largerMismatch)
def D (n : ℕ) := Z ++ big B n
theorem posBig (n : ℕ) : 0 < (big B n).length := by
 have h:=beforeLast n
 by_contra! bad
 rw [List.getElem?_eq_none (by omega)] at h; contradiction
theorem endD (n : ℕ) : (D n)[(D n).length-1]?=some (n+4) := by
 have h:=posBig n
 simp only [D,List.length_append]
 rw [List.getElem?_append_right (by omega),show Z.length+(big B n).length-1-Z.length=(big B n).length-1 by omega,beforeLast]
theorem symMis (m n : ℕ) (ne : m ≠ n) : ∃ j, j<(big B m).length ∧ j<(big B n).length ∧ (big B m)[j]? ≠ (big B n)[j]? := by
 rcases lt_or_gt_of_ne ne with h|h
 · obtain ⟨k,hk⟩ : ∃ k, n=m+1+k := ⟨n-(m+1),by omega⟩;subst n;exact largerMismatch _ _
 · obtain ⟨k,hk⟩ : ∃ k, m=n+1+k := ⟨m-(n+1),by omega⟩;subst m
   obtain ⟨j,h₁,h₂,h₃⟩:=largerMismatch n k;exact ⟨j,h₂,h₁,Ne.symm h₃⟩
theorem prefixD (m n : ℕ) (v w : List ℕ) (eq : D m ++ v = D n ++ w) : m=n := by
 by_contra ne
 obtain ⟨j,hj,hk,bad⟩:=symMis _ _ ne
 simp [D,List.append_assoc] at eq
 have e:=congrArg (fun t : List ℕ => t[j]?) eq
 exact bad (by simpa only [List.getElem?_append_left hj,List.getElem?_append_left hk] using e)
theorem suffixD (m n : ℕ) (v w : List ℕ) (eq : v ++ D m = w ++ D n) : m=n := by
 have len:=congrArg List.length eq
 simp only [List.length_append] at len
 have hm : 0<(D m).length := by simp [D]; have := posBig m;omega
 have hn : 0<(D n).length := by simp [D]; have := posBig n;omega
 have e:=congrArg (fun t : List ℕ => t[v.length+(D m).length-1]?) eq
 change (v++D m)[v.length+(D m).length-1]? = (w++D n)[v.length+(D m).length-1]? at e
 rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show v.length+(D m).length-1-v.length=(D m).length-1 by omega,show v.length+(D m).length-1-w.length=(D n).length-1 by omega,endD,endD] at e
 simp_all
end EndpointD

namespace DecodeRev
open EndpointD (D posBig endD prefixD)
open UnitedLeft (Z)
def enc (u : List ℕ) := u.flatMap D
theorem dpos (n) : 0<(D n).length := by simp [D];have := posBig n;omega

theorem revHead (n) : (D n).reverse[0]?=some (n+4) := by
 rw [List.getElem?_reverse (by have := dpos n;omega)];simpa using endD n
def revEnc (u : List ℕ) := u.flatMap (fun n => (D n).reverse)
theorem peelRev (u l : List ℕ) (k : ℕ) (h : (revEnc u).take k = (revEnc l).take k)
 (cover : ∀ a n b, u=a++n::b → (revEnc a).length<k) : u <+: l := by
 induction u generalizing l k with
 | nil => simp
 | cons n ns ih =>
   have hk : 0<k := cover [] n ns rfl
   have e:=congrArg (fun w : List ℕ => w[0]?) h
   simp only [List.getElem?_take_of_lt hk] at e
   cases l with
   | nil =>
     change ((D n).reverse++revEnc ns)[0]?=none at e
     rw [List.getElem?_append_left (by simpa using dpos n),revHead] at e;contradiction
   | cons m ms =>
     change ((D n).reverse++revEnc ns)[0]?=((D m).reverse++revEnc ms)[0]? at e
     rw [List.getElem?_append_left (by simpa using dpos n),List.getElem?_append_left (by simpa using dpos m),revHead,revHead] at e
     have eq : n=m := by simpa using e
     subst m;simp only [List.cons_prefix_cons,true_and]
     apply ih ms (k-(D n).reverse.length)
     · change ((D n).reverse++revEnc ns).take k=((D n).reverse++revEnc ms).take k at h
       simpa [List.take_append] using h
     · intro a i b he;have hv:=cover (n::a) i b (by simp [he]);change ((D n).reverse++revEnc a).length<k at hv;rw [List.length_append] at hv;omega
end DecodeRev

namespace DecodeCut
open EndpointD (D symMis posBig)
open DecodeRev (enc revEnc peelRev dpos)
open UnitedLeft (Z B big)
theorem revId (u : List ℕ) : revEnc u.reverse=(enc u).reverse := by simp [revEnc,enc,List.reverse_flatMap,Function.comp_def]
theorem enc_app (u v : List ℕ) : enc (u++v)=enc u++enc v := by simp [enc]
theorem decodeCut (u l r : List ℕ) (d k : ℕ) (len : d+k=(enc u).length)
 (right : (enc u).take d=(enc r++Z).take d)
 (left : (revEnc u.reverse).take k=(revEnc l.reverse).take k) :
 ∃ a b, u=a++b ∧ a <+: r ∧ b.reverse <+: l.reverse := by
 induction u generalizing r d with
 | nil => exact ⟨[],[],rfl,by simp,by simp⟩
 | cons n ns ih =>
   change d+k=(D n++enc ns).length at len
   rw [List.length_append] at len
   by_cases hd : (D n).length ≤ d
   · cases r with
     | nil =>
       have h:=congrArg List.length right
       change ((D n++enc ns).take d).length=(Z.take d).length at h
       rw [List.length_take,List.length_take,List.length_append] at h
       have hp:=posBig n;change (Z++big B n).length ≤ d at hd
       change min d ((Z++big B n).length+(enc ns).length)=_ at h
       simp only [List.length_append] at hd h;omega
     | cons m ms =>
       have eq : n=m := by
         by_contra ne
         obtain ⟨i,hn,hm,bad⟩:=symMis n m ne
         let j:=Z.length+i
         have bound : j<d := by change (Z++big B n).length ≤ d at hd;rw [List.length_append] at hd;dsimp [j];omega
         have e:=congrArg (fun w : List ℕ => w[j]?) right
         simp only [List.getElem?_take_of_lt bound] at e
         change ((Z++big B n)++enc ns)[j]?=(((Z++big B m)++enc ms)++Z)[j]? at e
         simp only [List.append_assoc,List.getElem?_append_right (show Z.length ≤ j by dsimp [j];omega),show j-Z.length=i by dsimp [j];omega,List.getElem?_append_left hn,List.getElem?_append_left hm] at e
         exact bad e
       subst m
       have rr : (enc ns).take (d-(D n).length)=(enc ms++Z).take (d-(D n).length) := by
         change (D n++enc ns).take d=((D n++enc ms)++Z).take d at right
         simpa [List.append_assoc,List.take_append] using right
       have ll : (revEnc ns.reverse).take k=(revEnc l.reverse).take k := by
         rw [←left,revId,revId];change (enc ns).reverse.take k=(D n++enc ns).reverse.take k
         simp only [List.reverse_append,List.take_append,List.length_reverse];rw [Nat.sub_eq_zero_of_le (by omega)];simp
       obtain ⟨a,b,hab,ha,hb⟩:=ih ms (d-(D n).length) (by omega) rr ll
       exact ⟨n::a,b,by simp [hab],by simpa using ha,hb⟩
   · refine ⟨[],n::ns,rfl,by simp,peelRev _ _ _ left ?_⟩
     intro a m b eq
     have h:=congrArg List.reverse eq
     simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons] at h
     have e : (D n).length + (revEnc a).length ≤ (D n).length+(enc ns).length := by
       apply Nat.add_le_add_left
       have suf : a.reverse <:+ ns := by
         have e : n::ns = (b.reverse++[m])++a.reverse := h
         generalize hc : b.reverse++[m]=c at e
         cases c with
         | nil => have hlen:=congrArg List.length hc;simp at hlen
         | cons v vs => exact ⟨vs,List.cons.inj e |>.2.symm⟩
       obtain ⟨z,hz⟩:=suf
       rw [←hz,enc_app];have hr:=revId a.reverse;simp only [List.reverse_reverse] at hr;rw [hr,List.length_reverse,List.length_append];omega
     omega
end DecodeCut

namespace SourceSquare
open DecodeCut (decodeCut)
open DecodeRev (enc revEnc)
open UnitedLeft (Z)
theorem sourceSquare (u l r : List ℕ) (hu : u ≠ []) (d k : ℕ) (len : d+k=(enc u).length)
 (right : (enc u).take d=(enc r++Z).take d)
 (left : (revEnc u.reverse).take k=(revEnc l.reverse).take k) :
 ∃ pre v post, v ≠ [] ∧ l++u++r=pre++v++v++post := by
 obtain ⟨a,b,hab,⟨post,hr⟩,⟨x,hx⟩⟩:=decodeCut u l r d k len right left
 have hl:=congrArg List.reverse hx
 simp only [List.reverse_append,List.reverse_reverse] at hl
 refine ⟨x.reverse,b++a,post,?_,?_⟩
 · intro e;apply hu;simp_all
 · rw [←hl,←hr,hab];simp [List.append_assoc]
end SourceSquare

namespace ChainBounds
open ChainLoc (chain starts locChain)
open TagLocal (AtTag)
open UnitedLeft (Z B big)
open PositiveAlias (beforeLast after41)
open MiddlePZP (tagAtBoth)
open AlignMarked (alignMarked)
open ChainAlignment (marksChain)

theorem alignBounds (w : List ℕ) (start : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?)
 (first : ∀ t, (∀ j < 1634, w[x+j]? = w[t+j]?) → start t)
 (second : ∀ t, (∀ j < 10, w[x+1633+j]? = w[t+j]?) → ∃ y, start y ∧ t=y+1633) :
 ∃ z, start z ∧ start (z+p) ∧ z ≤ a+p ∧ (a ≤ z ∨ a ≤ z+3226) ∧ a ≤ z+p := by
 by_cases h : x+1634≤a+p
 · have he (j) (hj:j<1634) : w[x+j]?=w[x+p+j]? := by simpa only [show x+p+j=x+j+p by omega] using sq (x+j) (by omega) (by omega)
   exact ⟨x,origin,first _ he,by omega,Or.inl ax,by omega⟩
 by_cases h' : a+p≤x
 · have he (j) (hj:j<1634) : w[x+j]?=w[x-p+j]? := by have e:=sq (x-p+j) (by omega) (by omega);rwa [show x-p+j+p=x+j by omega,eq_comm] at e
   exact ⟨x-p,first _ he,by rwa [Nat.sub_add_cancel (by omega)],by omega,Or.inl (by omega),by omega⟩
 · have he' (j) (hj:j<10) : w[x+1633+j]?=w[x+1633-p+j]? := by have e:=sq (x+1633-p+j) (by omega) (by omega);rwa [show x+1633-p+j+p=x+1633+j by omega,eq_comm] at e
   obtain ⟨v,hv,ev⟩:=second _ he'
   exact ⟨v,hv,by rwa [show v+p=x by omega],by omega,Or.inr (by omega),by omega⟩

theorem markedBounds (w : List ℕ) (start T : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (tags : ∀ y, start y → T y ∧ T (y+1634))
 (loc : ∀ t, T t → ∃ y, start y ∧ (t=y ∨ t=y+1634))
 (copyTag : ∀ z t, T z → (∀ j<9, w[z+j]?=w[t+j]?) → T t)
 (mid : ∀ y, start y → w[y+1633]? = some 2)
 (post : ∀ y, start y → w[y+3267]? ≠ some 2)
 (pre : ∀ y, start (y+1) → w[y]? ≠ some 2)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) :
 ∃ z, start z ∧ start (z+p) ∧ z ≤ a+p ∧ (a ≤ z ∨ a ≤ z+3226) ∧ a ≤ z+p := by
 apply alignBounds w start a p x ax xe origin sq
 · intro t eq
   obtain ⟨y,hy,h|h⟩ := loc t (copyTag x t (tags x origin).1 (fun j hj => eq j (by omega)))
   · simpa [h] using hy
   · exfalso;apply post y hy
     have h' := eq 1633 (by decide)
     rw [mid x origin,h,show y+1634+1633=y+3267 by omega] at h';exact h'.symm
 · intro t eq
   have ht : T (t+1) := copyTag (x+1634) (t+1) (tags x origin).2 (by
     intro j hj;simpa only [show x+1633+(1+j)=x+1634+j by omega,show t+(1+j)=t+1+j by omega] using eq (1+j) (by omega))
   obtain ⟨y,hy,h|h⟩ := loc _ ht
   · exfalso;apply pre t (h.symm ▸ hy)
     have e:=eq 0 (by decide);simp only [Nat.add_zero,mid x origin] at e;exact e.symm
   · exact ⟨y,hy,by omega⟩
theorem chainBounds (ns : List ℕ) (a p x) (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (hx : starts ns x)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ z, starts ns z ∧ starts ns (z+p) ∧ z ≤ a+p ∧ (a ≤ z ∨ a ≤ z+3226) ∧ a ≤ z+p := by
 apply markedBounds (chain ns) (starts ns) (AtTag (chain ns)) a p x ax xe hx _ (locChain ns) _ _ _ _ sq
 · intro y hy;have e:=(marksChain ns y hy).1
   constructor
   · intro j hj;exact (e j (by omega)).trans (by simpa only [Nat.zero_add] using tagAtBoth 0 (Or.inl rfl) j hj)
   · intro j hj;rw [Nat.add_assoc];exact (e _ (by omega)).trans (tagAtBoth _ (Or.inr rfl) j hj)
 · intro z t hz eq j hj;exact (eq j hj).symm.trans (hz j hj)
 · intro y hy;exact ((marksChain ns y hy).1 1633 (by decide)).trans (by decide +kernel)
 · intro y hy;exact (marksChain ns y hy).2.1
 · intro y hy;exact (marksChain ns (y+1) hy).2.2 y rfl
end ChainBounds

namespace NormalizedCuts
open ChainLoc (starts chain)
open ChainAlignment (marksChain)
open ChainBounds (chainBounds)
theorem normalizedCuts (ns : List ℕ) (a p x) (ax : a  ≤  x) (xe : x+3226  ≤  a+2*p) (hx : starts ns x)
 (sq : ∀ i, a  ≤  i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ (s z : ℕ), s ≤ a ∧ s ≤ z ∧ z ≤ s+p ∧ starts ns z ∧ starts ns (z+p) ∧
 (∀ i, s ≤ i → i < s+p → (chain ns)[i]?=(chain ns)[i+p]?) := by
 obtain ⟨z,hz,hy,zm,az,ay⟩:=chainBounds ns a p x ax xe hx sq
 by_cases le : a ≤ z
 · exact ⟨a,z,le_refl _,le,zm,hz,hy,sq⟩
 · refine ⟨z,z,by omega,by omega,by omega,hz,hy,?_⟩
   intro i zi ie
   by_cases ai : a ≤ i
   · exact sq i ai (by omega)
   · have j : i-z<3226 := by omega
     have h:=(marksChain ns z hz).1 (i-z) j
     have g:=(marksChain ns (z+p) hy).1 (i-z) j
     rwa [show z+(i-z)=i by omega,←g,show z+p+(i-z)=i+p by omega] at h
end NormalizedCuts

namespace CutsSplit
open ChainLoc (starts chain)
open EndpointD (D)
open DecodeRev (enc)
open DecodeCut (enc_app)
open UnitedLeft (Z B big)
theorem chainEnc (ns : List ℕ) : chain ns=enc ns++Z := by
 induction ns with
 | nil => rfl
 | cons n ns ih => simp [chain,enc,List.flatMap_cons,D,ih,List.append_assoc]
theorem cutsSplit (ns : List ℕ) (x y : ℕ) (lt : x < y) (hx : starts ns x) (hy : starts ns y) :
 ∃ l u r, ns=l++u++r ∧ x=(enc l).length ∧ y=x+(enc u).length := by
 have one (v : List ℕ) (z : ℕ) (hz : starts v z) : ∃ pre post, v=pre++post ∧ z=(enc pre).length := by
   induction v generalizing z with
   | nil => exact ⟨[],[],rfl,hz⟩
   | cons n ns ih =>
     rcases hz with h|⟨t,ht,h⟩
     · exact ⟨[],n::ns,rfl,h⟩
     · obtain ⟨pre,post,he,hp⟩:=ih t ht
       exact ⟨n::pre,post,by simp [he],by simpa [enc,D,List.length_append,Nat.add_assoc] using h.trans (congrArg (_+·) hp)⟩
 induction ns generalizing x y with
 | nil => change x=0 at hx;change y=0 at hy;omega
 | cons n ns ih =>
   rcases hx with h|⟨v,hv,ev⟩
   · obtain ⟨pre,post,he,hp⟩:=one _ y hy;exact ⟨[],pre,post,he,h,by simpa [h] using hp⟩
   · rcases hy with h|⟨w,hw,ew⟩
     · omega
     · obtain ⟨l,u,r,he,el,eu⟩:=ih v w (by omega) hv hw
       exact ⟨n::l,u,r,by simp [he],by simp [enc,D,List.length_append] at *;omega,by omega⟩
end CutsSplit

namespace FullZSource
open NormalizedCuts (normalizedCuts)
open CutsSplit (cutsSplit chainEnc)
open DecodeRev (enc revEnc)
open DecodeCut (revId enc_app)
open SourceSquare (sourceSquare)
open ChainLoc (starts chain)
open UnitedLeft (Z)
theorem fullZSource (ns : List ℕ) (a p x : ℕ) (hp : 0<p) (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (hx : starts ns x)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ pre v post, v ≠ [] ∧ ns=pre++v++v++post := by
 obtain ⟨s,z,_,sz,zm,hz,hy,ss⟩:=normalizedCuts ns a p x ax xe hx sq
 obtain ⟨l,u,r,he,el,eu⟩:=cutsSplit ns z (z+p) (by omega) hz hy
 have pu : (enc u).length=p := by omega
 have w : chain ns=enc l++(enc u++(enc r++Z)) := by rw [chainEnc,he,enc_app,enc_app];simp [List.append_assoc]
 let d:=s+p-z
 let k:=z-s
 have dk : d+k=(enc u).length := by dsimp [d,k];omega
 have hu : u≠[] := by rintro rfl;change 0=p at pu;omega
 rw [he];apply sourceSquare u l r hu d k dk
 · apply List.ext_getElem?;intro j
   by_cases h : j<d
   · simp only [List.getElem?_take_of_lt h]
     have b : z+j<s+p := by dsimp [d] at h;omega
     have e:=ss (z+j) (by omega) b
     rw [w,List.getElem?_append_right (by omega),show z+j-(enc l).length=j by omega,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show z+j+p-(enc l).length=p+j by omega,List.getElem?_append_right (by omega),show p+j-(enc u).length=j by omega] at e
     exact e
   · simp [List.getElem?_take,show ¬ j<d from h]
 · rw [revId,revId];apply List.ext_getElem?;intro j
   by_cases h : j<k
   · simp only [List.getElem?_take_of_lt h]
     have jl : j<(enc l).length := by dsimp [k] at h;omega
     have ju : j<(enc u).length := by omega
     rw [List.getElem?_reverse ju,List.getElem?_reverse jl]
     have e:=ss (z-1-j) (by dsimp [k] at h;omega) (by omega)
     rw [w,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),List.getElem?_append_left (by omega)] at e
     convert e.symm using 1 <;> congr 1 <;> omega
   · simp [List.getElem?_take,show ¬ j<k from h]
end FullZSource

namespace HalfEight40
open UnitedLeft (NoSq liftLast big B ruler Z baseD bd37 allRaised37 frontD stepTwo37 center noSq_prefix suffix38)

theorem halfEight40 (n : ℕ) : NoSq ((liftLast (big B n) ++ ruler (n+5)) ++ Z.take 8) := by
 have eb : B = baseD := rfl
 rw [eb,bd37]
 have ih := allRaised37 n
 rw [bd37] at ih
 have hB : ∀ x ∈ frontD ++ [1,2,0,1,0,3], x ≤ 3 := by
   have h : (frontD ++ [1,2,0,1,0,3]).all (· ≤ 3) := by decide +kernel
   exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
 have h := stepTwo37 frontD n hB ih
 have ez : center = Z.take 8 ++ [0,2] := by decide
 apply noSq_prefix (v:=[0,2])
 apply suffix38 (u:=center)
 simpa only [List.append_assoc,← ez] using h
end HalfEight40

namespace FullEight40
open UnitedLeft (NoSq liftLast big B ruler Z baseD bd37 allRaised37 frontD center TopEnd top_only last_cat_at unraisedSucc38 pk_pairs pk_code top_ruler ruler_le38 big_step)
open HalfEight40 (halfEight40)

theorem short40 {A B t : List ℕ} {m : ℕ} (ta : TopEnd A m) (tb : TopEnd B m)
 (len : B.length ≤ A.length) (hm : m ∉ center) (ht : m ∉ t) (tl : t.length<10)
 (hw : NoSq (((A++B)++center)++(A++B))) (hs : NoSq ((A++B)++t)) : NoSq ((((A++B)++center)++(A++B))++t) := by
 let H:=A++B;let U:=H++center;let w:=U++H
 change NoSq (w++t);change NoSq w at hw;change NoSq (H++t) at hs
 intro a p hp hb eq
 simp only [List.length_append] at hb
 have ulen : U.length=H.length+10 := by simp [U,center]
 have wlen : w.length=U.length+H.length := List.length_append
 have hlen : H.length=A.length+B.length := List.length_append
 by_cases small : a+2*p ≤ w.length
 · apply hw a p hp small;intro i hi hj
   simpa only [List.getElem?_append_left (show i<w.length by omega),List.getElem?_append_left (show i+p<w.length by omega)] using eq i hi hj
 by_cases inside : U.length ≤ a
 · have ee : w++t = U++(H++t) := List.append_assoc ..
   rw [ee] at eq
   apply hs (a-U.length) p hp (by simp;omega);intro i hi hj
   have e:=eq (U.length+i) (by omega) (by omega)
   rw [List.getElem?_append_right (l₁:=U) (by omega),List.getElem?_append_right (l₁:=U) (by omega)] at e;simpa [Nat.add_assoc] using e
 have last : (w++t)[w.length-1]?=some m := by
   rw [List.getElem?_append_left (by omega)];change (U++H)[(U++H).length-1]?=_
   have pos : B.length>0 := by obtain ⟨v,h,_⟩ := tb;simp [h]
   rw [List.getElem?_append_right (by simp;omega),show (U++H).length-1-U.length=H.length-1 by simp;omega];exact last_cat_at tb
 have mid : a+p ≤ w.length-1 := by
   by_contra! e;have h:=eq (w.length-1) (by omega) e
   rw [last,List.getElem?_append_right (by omega)] at h;exact ht (List.mem_of_getElem? h.symm)
 let j:=w.length-1-p
 have jj : j+p=w.length-1 := by dsimp [j];omega
 have e:=eq j (by dsimp [j];omega) (by dsimp [j];omega)
 rw [jj,last,List.getElem?_append_left (by omega)] at e
 change (U++H)[j]?=some m at e
 have bound : H.length ≤ j := by omega
 have inH : U.length ≤ j := by
   by_contra! h;rw [List.getElem?_append_left h] at e;change (H++center)[j]?=_ at e
   rw [List.getElem?_append_right bound] at e;exact hm (List.mem_of_getElem? e)
 rw [List.getElem?_append_right inH] at e
 change (A++B)[j-U.length]?=some m at e
 by_cases x : j-U.length<A.length
 · rw [List.getElem?_append_left x] at e;have := top_only ta e;omega
 · rw [List.getElem?_append_right (by omega)] at e;have := top_only tb e;omega
theorem fullEight40 (n : ℕ) : NoSq (big B (n+1) ++ Z.take 8) := by
 have eB : B = frontD ++ [1,2,0,1,0,3] := (show B=baseD from rfl).trans bd37
 have hB : ∀ x ∈ frontD ++ [1,2,0,1,0,3], x ≤ 3 := by
   have h : (frontD ++ [1,2,0,1,0,3]).all (· ≤ 3) := by decide +kernel
   exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
 have ih := allRaised37 n
 rw [bd37] at ih
 have base : 32 ≤ (big B 0).length := by decide +kernel
 have hw : NoSq (big B (n+1)) := by
   rw [eB] at base ⊢; exact unraisedSucc38 _ _ hB base ih
 have hs := halfEight40 n
 rw [big_step] at hw ⊢
 apply short40 (m:=n+5) _ (top_ruler _) (ruler_le38 B base n) (by simp [center]) _ _ hw hs
 · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
   change big _ n = _ at e
   rw [eB,e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
   exact ⟨t,rfl,fun x hx => by have := ht x hx;omega⟩
 · rw [show Z.take 8=[0,1,0,2,0,3,0,1] by decide];simp
 · exact lt_of_le_of_lt (List.length_take_le ..) (by decide : 8<10)
end FullEight40

namespace EveryRight40
open UnitedLeft (NoSq big B Z D everyLeft noSq_prefix big_step last_cat_at top_ruler grounded39)
open FullEight40 (fullEight40)

theorem right40 {w z : List ℕ} {m : ℕ} (tailm : w[w.length-1]?=some m) (absent : m ∉ z)
 (sfz : NoSq z) (small : NoSq (w++z.take 8)) (ground : ∀ j, w[j]?=some 1 → w[j+1]?≠some 2)
 (one : z[7]?=some 1) (two : z[8]?=some 2) : NoSq (w++z) := by
 intro a p hp hb hs
 simp only [List.length_append] at hb
 by_cases zz : w.length ≤ a
 · apply sfz (a-w.length) p hp (by omega);intro j hj hk
   have e:=hs (w.length+j) (by omega) (by omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at e;simpa [Nat.add_assoc] using e
 by_cases short : a+2*p ≤ w.length+8
 · apply small a p hp (by simp;omega);intro i hi hj
   have eq (j : ℕ) (h : j < a+2*p) : (w++z.take 8)[j]?=(w++z)[j]? := by
     by_cases e : j<w.length
     · rw [List.getElem?_append_left e,List.getElem?_append_left e]
     · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_take_of_lt (by omega)]
   rw [eq i (by omega),eq (i+p) (by omega)];exact hs i hi hj
 have mid : a+p ≤ w.length-1 := by
   by_contra! h
   have e:=hs (w.length-1) (by omega) h
   rw [List.getElem?_append_left (by omega),tailm,List.getElem?_append_right (by omega)] at e
   exact absent (List.mem_of_getElem? e.symm)
 have eq (j : ℕ) (hj : j=7 ∨ j=8) : w[w.length+j-p]? = z[j]? := by
   have e:=hs (w.length+j-p) (by omega) (by omega)
   rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show w.length+j-p+p-w.length=j by omega] at e;exact e
 apply ground _ ((eq 7 (Or.inl rfl)).trans one)
 rw [show w.length+7-p+1=w.length+8-p by omega];exact (eq 8 (Or.inr rfl)).trans two
theorem everyRight (n : ℕ) : NoSq (big B (n+1) ++ Z) := by
 apply right40 (m:=n+5) _ _ (noSq_prefix (everyLeft 0)) (fullEight40 n) (grounded39 _) (by decide) (by decide)
 · rw [big_step]; simp only [← List.append_assoc];exact last_cat_at (top_ruler _)
 · intro hx
   have h : Z.all (· ≤ 3) := by decide +kernel
   have := of_decide_eq_true (List.all_eq_true.mp h _ hx);omega
end EveryRight40

namespace Span33
open UnitedLeft (NoSq center)
theorem span33 {Z H : List ℕ} (w : List ℕ) (ew : w = (H++center)++H)
 (long : 4*Z.length < w.length) (left : NoSq (Z++w)) (right : NoSq (w++Z))
 (ground : ∀ j, w[j]?=some 1 → w[j+1]?≠some 2)
 (end1 : Z[Z.length-2]?=some 1) (end2 : Z[Z.length-1]?=some 2)
 (start : Z.take 9=[0,1,0,2,0,3,0,1,2]) : NoSq ((Z++w)++Z) := by
 intro a p hp hb hs
 let L := Z.length; let N := w.length
 have hz : 9 ≤ L := by have t:=congrArg List.length start;simp [L] at t ⊢;omega
 have wn : N=2*H.length+10 := by simp [N,ew,center];omega
 change 4*L<N at long
 simp only [List.length_append] at hb
 change a+2*p ≤ L+N+L at hb
 by_cases h : a+2*p ≤ L+N
 · apply left a p hp (by simpa [L,N] using h);intro i hi hj
   simpa only [List.getElem?_append_left (l₁:=Z++w) (show i<(Z++w).length by simp only [List.length_append]; change i<L+N;omega), List.getElem?_append_left (l₁:=Z++w) (show i+p<(Z++w).length by simp; change i+p<L+N;omega)] using hs i hi hj
 by_cases k : L ≤ a
 · rw [List.append_assoc] at hs; apply right (a-L) p hp (by simp;change a-L+2*p≤N+L;omega);intro i hi hj
   have e:=hs (L+i) (by omega) (by omega)
   rw [List.getElem?_append_right (l₁:=Z) (by change L≤_;omega),List.getElem?_append_right (l₁:=Z) (by change L≤_;omega)] at e;simpa [L,Nat.add_assoc] using e
 let u:=(Z++w)++Z
 have leftAt (j) (hj:j<L) : u[j]?=Z[j]? := by simp only [u,List.getElem?_append_left (l₁:=Z++w) (show j<(Z++w).length by simp;change j<L+N;omega),List.getElem?_append_left hj]
 have midAt (j) (hj:L≤j) (hj':j<L+N) : u[j]?=w[j-L]? := by simp only [u,List.getElem?_append_left (l₁:=Z++w) (show j<(Z++w).length by simpa [L,N] using hj'),List.getElem?_append_right hj];rfl
 have endAt (j) (hj:L+N≤j) : u[j]?=Z[j-(L+N)]? := by simpa only [u,List.length_append,L,N] using (List.getElem?_append_right (l₁:=Z++w) (l₂:=Z) (by simpa [L,N] using hj))
 change ∀ i, _ → _ → u[i]?=u[i+p]? at hs
 have aa : a=L-1 := by
   by_contra! ne
   have e:=hs (L-2) (by omega) (by omega);have f:=hs (L-1) (by omega) (by omega)
   rw [leftAt _ (by omega),midAt _ (by omega) (by omega),end1] at e
   rw [leftAt _ (by omega),midAt _ (by omega) (by omega),end2] at f
   exact ground _ e.symm (by rw [show L-2+p-L+1=L-1+p-L by omega];exact f.symm)
 have getZ (j) (hj:j<9) : Z[j]?=([0,1,0,2,0,3,0,1,2]:List ℕ)[j]? := by rw [←start,List.getElem?_take_of_lt hj]
 have transfer (j) (hj : L+N+j<a+2*p) : w[N+j-p]?=Z[j]? := by
   have e:=hs (L+N+j-p) (by omega) (by omega)
   rw [midAt _ (by omega) (by omega),endAt _ (by omega)] at e
   simpa only [show L+N+j-p-L=N+j-p by omega,show L+N+j-p+p-(L+N)=j by omega] using e
 have bound : a+2*p≤L+N+8 := by
   by_contra! neg;have e:=transfer 7 (by omega);have f:=transfer 8 (by omega)
   rw [getZ 7 (by decide)] at e;rw [getZ 8 (by decide)] at f
   exact ground _ e (by rw [show N+7-p+1=N+8-p by omega];exact f)
 have midC (j) (lo:H.length≤j) (hi:j<H.length+10) : w[j]?=center[j-H.length]? := by
   rw [ew,List.getElem?_append_left (by simpa [center] using hi),List.getElem?_append_right lo]
 have e:=hs a (by omega) (by omega)
 rw [leftAt _ (by omega),aa,end2,midAt _ (by omega) (by omega),midC _ (by omega) (by omega)] at e
 let d:=p-H.length
 have ed : L-1+p-L-H.length=d-1 := by dsimp [d];omega
 rw [ed] at e
 have r : 6≤d ∧ d≤9 := by dsimp [d];omega
 have dd : d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
 rcases dd with hd|hd|hd|hd <;> rw [hd] at e <;> contradiction
end Span33

namespace DoubleSeam33
open UnitedLeft (NoSq Z big B center ruler liftLast lift_len38 big_step everyLeft grounded39)
open EveryRight40 (everyRight)
open Span33 (span33)

theorem doubleSeam33 (n : ℕ) : NoSq ((Z ++ big B (2+n)) ++ Z) := by
 have long : 4*Z.length < (big B (2+n)).length := by
   induction n with
   | zero =>
     have z : Z.length=3226 := by decide +kernel
     have l : (big B 0).length=3186 := by decide +kernel
     have l1 : (big B 1).length=6446 := by rw [big_step B 0];simp only [List.length_append,lift_len38,l];decide
     have l2 : (big B 2).length=13030 := by rw [big_step B 1];simp only [List.length_append,lift_len38,l1];decide
     change 4*Z.length<(big B 2).length;omega
   | succ n ih => rw [show 2+(n+1)=(2+n)+1 by omega,big_step];simp only [List.length_append,lift_len38];omega
 have zl : Z.length=3226 := by decide +kernel
 have e1 : Z[Z.length-2]?=some 1 := by rw [zl]; decide +kernel
 have e2 : Z[Z.length-1]?=some 2 := by rw [zl]; decide +kernel
 have e9 : Z.take 9=[0,1,0,2,0,3,0,1,2] := by decide
 apply span33 (Z:=Z) (big B (2+n)) (H:=liftLast (big B (1+n)) ++ ruler (1+n+5)) _ long (everyLeft n) _ (grounded39 _) e1 e2 e9
 · rw [show 2+n=(1+n)+1 by omega,big_step]
 · rw [show 2+n=(1+n)+1 by omega];exact everyRight _
end DoubleSeam33

namespace ChainSafe
open ChainLoc (starts chain tailFrom)
open UnitedLeft (Z B big NoSq)

open FullZSource (fullZSource)
theorem localOrFull (ns : List ℕ) (localOK : ∀ n∈ns, NoSq ((Z++big B n)++Z)) (zok : NoSq Z)
 (a p : ℕ) (hp : 0<p) (hb : a+2*p ≤ (chain ns).length)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ x, starts ns x ∧ a ≤ x ∧ x+Z.length ≤ a+2*p := by
 induction ns generalizing a with
 | nil => exact (zok a p hp hb sq).elim
 | cons n ns ih =>
   let u:=Z++big B n
   have w : chain (n::ns)=u++chain ns := by simp [u,chain,List.append_assoc]
   obtain ⟨post,tail⟩:=tailFrom ns
   by_cases before : a+2*p ≤ u.length+Z.length
   · exfalso;apply localOK n (by simp) a p hp (by change _ ≤ (u++Z).length;simpa using before)
     intro i ai ip;have e:=sq i ai ip
     rw [w,tail,←List.append_assoc,List.getElem?_append_left (show i < (u++Z).length by rw [List.length_append];omega),List.getElem?_append_left (show i+p < (u++Z).length by rw [List.length_append];omega)] at e;exact e
   · by_cases cross : a ≤ u.length
     · exact ⟨u.length,Or.inr ⟨0,by cases ns <;> simp [starts],by simp [u]⟩,cross,by omega⟩
     · have b : a-u.length+2*p ≤ (chain ns).length := by rw [w,List.length_append] at hb;omega
       have e (i) (ai : a-u.length ≤ i) (ip : i<a-u.length+p) : (chain ns)[i]?=(chain ns)[i+p]? := by
         have h:=sq (u.length+i) (by omega) (by omega)
         rw [w,List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show u.length+i-u.length=i by omega,show u.length+i+p-u.length=i+p by omega] at h;exact h
       obtain ⟨x,hx,ax,xe⟩:=ih (fun m hm => localOK m (by simp [hm])) (a-u.length) b e
       exact ⟨u.length+x,Or.inr ⟨x,hx,by simp [u]⟩,by omega,by omega⟩
theorem chainSafe (ns : List ℕ) (localOK : ∀ n∈ns, NoSq ((Z++big B n)++Z)) (zok : NoSq Z)
 (source : ∀ pre v post : List ℕ, v≠[] → ns≠pre++v++v++post) : NoSq (chain ns) := by
 intro a p hp hb sq
 obtain ⟨x,hx,ax,xe⟩:=localOrFull ns localOK zok a p hp hb sq
 have zl : Z.length=3226 := by decide +kernel
 obtain ⟨pre,v,post,ne,he⟩:=fullZSource ns a p x hp ax (by omega) hx sq
 exact source pre v post ne he
end ChainSafe

namespace RulerChain
open UnitedLeft (NoSq ruler ruler_safe Z big B noSq_prefix)
open DoubleSeam33 (doubleSeam33)
open ChainSafe (chainSafe)
open ChainLoc (chain)
theorem noFactorSq {ns : List ℕ} (h : NoSq ns) (pre v post : List ℕ) (hne : v≠[]) : ns ≠ pre++v++v++post := by
 rintro rfl
 have pos : 0<v.length := List.length_pos_iff.mpr hne
 apply h pre.length v.length pos (by simp;omega)
 intro i hi ie
 simp only [List.append_assoc,List.getElem?_append_right (show pre.length ≤ i by omega),List.getElem?_append_right (show pre.length ≤ i+v.length by omega)]
 rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show i+v.length-pre.length-v.length=i-pre.length by omega]
theorem rulerChain (k : ℕ) (small₀ : NoSq ((Z++big B 0)++Z)) (small₁ : NoSq ((Z++big B 1)++Z)) : NoSq (chain (ruler k)) := by
 apply chainSafe
 · intro n _;cases n with
   | zero => exact small₀
   | succ n => cases n with
     | zero => exact small₁
     | succ n => have h:=doubleSeam33 n;simpa only [Nat.add_comm 2 n] using h
 · exact noSq_prefix (noSq_prefix small₀)
 · exact noFactorSq (ruler_safe k)
end RulerChain

namespace Seeded
open UnitedLeft (NoSq B Z big ruler ruler_double)
open ChainLoc (chain)
open SeedBound (seedBound)
open SmallLocal0 (smallLocal0)
open PieceOne (smallLocal1)
open RulerChain (rulerChain)
open SeedShortCore (cert target t226x t226xl t460x t571x t460xl t571xl)

def Y := t226x
theorem initial (k : ℕ) : ∃ r, ruler k = 0::r := by
 induction k with
 | zero => exact ⟨[],rfl⟩
 | succ k ih => obtain ⟨r,h⟩:=ih;rw [ruler_double,h];exact ⟨_,rfl⟩
theorem seedPre (k : ℕ) : target <+: Y++chain (ruler k) := by
 obtain ⟨r,h⟩:=initial k
 have hz : t460x=Z := rfl
 have hp : t571x = (big B 0).take 1967 := rfl
 rw [target,hz,hp,h,chain];unfold Y
 refine ⟨(big B 0).drop 1967 ++ chain r,?_⟩
 simp only [List.append_assoc];rw [←List.append_assoc ((big B 0).take 1967),List.take_append_drop]
theorem seeded (k : ℕ) : NoSq (Y++chain (ruler k)) := by
 have chainOK:=rulerChain k smallLocal0 smallLocal1
 intro a p hp hb he
 by_cases hy : a<Y.length
 · have hylen : Y.length=5177 := t226xl
   have hy3 : Y[Y.length-1]?=some 3 := by rw [hylen]; decide +kernel
   have endpt:=seedBound Y hy3 _ a p hy he
   have len : target.length=10370 := by simp only [target,List.length_append,t226xl,t460xl,t571xl]
   obtain ⟨r,hr⟩:=seedPre k
   apply cert a p hp (by omega);intro i hi hj
   have eq:=he i hi hj;rw [←hr,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)] at eq;exact eq
 · apply chainOK (a-Y.length) p hp (by simp only [List.length_append] at hb;omega)
   intro i hi hj;have eq:=he (Y.length+i) (by omega) (by omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show Y.length+i-Y.length=i by omega,show Y.length+i+p-Y.length=i+p by omega] at eq;exact eq
end Seeded

namespace ForcedSeedJoin
open UnitedLeft (gHead Forced forced_of_check)
open Seeded (Y)
theorem seedStart : Forced [1] (Y.drop 1 ++ (gHead ++ [2])) :=
  forced_of_check [1] (Y.drop 1 ++ (gHead ++ [2]))
end ForcedSeedJoin

namespace ForceLevel
open UnitedLeft (B Z big big_step ruler center liftLast Forced actualD forced45 raised_double force_pad force_cat ends_decompose ends_twice force_ruler)
open DecodeRev (enc)
open EndpointD (D)
open DecodeRev (dpos)
open DecodeCut (enc_app)

theorem endsEnc (l : List ℕ) (h : EndsSq l) : EndsSq (enc l) := by
 obtain ⟨p,t,ne,ht⟩:=ends_decompose h;rw [ht,enc_app,enc_app];apply ends_twice
 cases t with
 | nil => contradiction
 | cons m ms =>
   intro he;have e:=congrArg List.length he;change (D m++enc ms).length=0 at e;rw [List.length_append] at e;have := dpos m;omega
theorem forceLevel (l : List ℕ) (n : ℕ) (ok : ∀ b<n, EndsSq (l++[b])) (base : Forced Z (big B 0)) : Forced (enc l++Z) (big B n) := by
 induction n with
 | zero => exact force_pad base _
 | succ n ih =>
   have old:=ih (fun b hb => ok b (by omega))
   have es:=endsEnc _ (ok n (by omega));rw [enc_app] at es
   have raise:=raised_double old (by simpa [enc,D,List.append_assoc] using es)
   have idB : B=actualD++[2,0,1,0,3] := by simp [B, actualD]
   have f:=forced45 n;change Forced (liftLast (big (actualD++[2,0,1,0,3]) n)) _ at f;rw [←idB] at f
   rw [big_step];simp only [List.append_assoc];apply force_cat.mpr
   exact ⟨raise,by simpa only [List.append_assoc] using force_pad f (enc l++Z)⟩
end ForceLevel

namespace ForceSequence
open UnitedLeft (B Z big ruler Forced force_pad force_cat force_ruler)
open ForceLevel (forceLevel)
open DecodeRev (enc)
open DecodeCut (enc_app)
open EndpointD (D)
def extra (r : List ℕ) := r.flatMap (fun n => big B n++Z)
theorem forceSequence (l r : List ℕ) (source : Forced l r)
 (base : Forced Z (big B 0)) (zero : ∀ n, Forced (Z++big B n) Z) : Forced (enc l++Z) (extra r) := by
 induction r generalizing l with
 | nil => trivial
 | cons n r ih =>
   change Forced (enc l++Z) ((big B n++Z)++extra r)
   apply force_cat.mpr;constructor
   · apply force_cat.mpr;exact ⟨forceLevel l n source.1 base,by simpa only [List.append_assoc] using force_pad (zero n) (enc l)⟩
   · have h:=ih (l++[n]) source.2
     simpa [enc_app,enc,D,List.append_assoc] using h
theorem forceRulerChain (k : ℕ) (base : Forced Z (big B 0)) (zero : ∀ n, Forced (Z++big B n) Z) : Forced Z (extra (ruler k)) := forceSequence [] _ (force_ruler k) base zero
end ForceSequence

namespace ForceTail
open UnitedLeft (gHead Z Forced forced_of_check)
theorem ForceTail : Forced (gHead ++ [2]) (Z.drop 9) :=
  forced_of_check (gHead ++ [2]) (Z.drop 9)
end ForceTail

namespace ForceBase
open UnitedLeft (Z B big Forced forced_of_check)
theorem ForceBase : Forced Z (big B 0) :=
  forced_of_check Z (big B 0)
end ForceBase

namespace ForceNine
open UnitedLeft (gHead Z B big Forced forced_of_check)
theorem ForceNine : Forced (Z ++ big B 0) (gHead ++ [2]) :=
  forced_of_check (Z ++ big B 0) (gHead ++ [2])
end ForceNine

namespace CofinalCoverage
open UnitedLeft (NoSq Forced greedy_steps scan scan_good scan_of_prefix of_good)
theorem prefix_time (init : List ℕ) (a d : ℕ) : word init a <+: word init (a+d) := by
 induction d with
 | zero => exact ⟨[],by simp⟩
 | succ d ih => exact ih.trans (List.prefix_append ..)
theorem cofinal_coverage (m : ℕ)
 (blocks : ∀ t, ∃ v : List ℕ, t ≤ m+v.length ∧ Forced (word [1] m) v ∧
    NoSq (word [1] m ++ v) ∧ scan 0 (word [1] m ++ v)) :
 ∀ k : ℕ, 2<k → ∀ i, s [k,1] (i+1)=s [1] i := by
 apply of_good;intro k hk t
 obtain ⟨v,ht,hf,hs,hscan⟩ := blocks t
 have h:=prefix_time [1] t (m+v.length-t)
 rw [show t+(m+v.length-t)=m+v.length by omega,greedy_steps m v hf hs] at h
 exact scan_good (scan_of_prefix h hscan) hk
end CofinalCoverage

namespace CompleteRoot
open UnitedLeft (Z Q B big actualD gHead gBlocked force_pad force_cat Forced scan scan_cat scan_pairs ruler ruler_double lift_len38)
open Seeded (Y seeded)
open ForcedSeedJoin (seedStart)
open ChainLoc (chain)
open ForceSequence (extra forceRulerChain)
open ForceNine (ForceNine)
open ForceBase (ForceBase)
open ForceTail (ForceTail)
open CofinalCoverage (cofinal_coverage)

theorem zcut : (gHead++[2])++Z.drop 9 = Z := by
 change Z.take 9 ++ Z.drop 9 = Z;exact List.take_append_drop ..
theorem zeroAppend (n : ℕ) : Forced (Z++big B n) Z := by
 have h : Forced (Z++big B n) (gHead++[2]) := by
  cases n with
  | zero => exact ForceNine
  | succ m => have e : B=actualD++[2,0,1,0,3] := by simp [B, actualD]
              rw [e, show Z = (Q ++ [1]) ++ [2] by simp [Z]]; exact gBlocked actualD m (Q ++ [1])
 conv_rhs => rw [←zcut]
 exact force_cat.mpr ⟨h,force_pad ForceTail _⟩
theorem chainExtra (ns : List ℕ) : chain ns=Z++extra ns := by
 induction ns with
 | nil => simp [chain,extra]
 | cons n ns ih => simp [chain,extra,ih,List.append_assoc]
theorem scanZ (q : ℕ) : scan q Z := by have h0 : Z = 0 :: Z.drop 1 := (by decide +kernel); rw [h0]; simp only [scan, show decide (0 = 1) = false from rfl, Bool.and_false, Bool.not_false, Bool.true_and]; exact (by decide +kernel : scan 0 (Z.drop 1) = true)
theorem chainScan (q) (ns : List ℕ) : scan q (chain ns) := by
 induction ns generalizing q with
 | nil => exact scanZ q
 | cons n ns ih => exact scan_cat (scanZ q) (fun p => scan_cat (scan_pairs p _) ih)
theorem rulerLen (k : ℕ) : k+1 ≤ (ruler k).length := by
 induction k with
 | zero => decide +kernel
 | succ k ih => rw [ruler_double,List.length_append,lift_len38];omega
theorem extraLen (ns : List ℕ) : ns.length ≤ (extra ns).length := by
 induction ns with
 | nil => decide
 | cons n ns ih => change ns.length+1 ≤ ((big B n ++ Z) ++ extra ns).length
                   simp only [List.length_append];have hz : Z.length=3226 := by decide +kernel
                   omega
theorem completeRoot : ∀ k : ℕ, 2 < k → ∀ i, s [k,1] (i+1) = s [1] i := by
 apply cofinal_coverage 0;intro t
 let a:=Y.drop 1
 let b:=Z.drop 9
 let g:=gHead++[2]
 let e:=extra (ruler t)
 have ya : [1]++a = Y := by change Y.take 1 ++ Y.drop 1 = Y;exact List.take_append_drop ..
 have zg : g++b=Z := zcut
 have shape : [1] ++ (((a++g)++b)++e) = Y++chain (ruler t) := by
   rw [chainExtra];simp only [List.append_assoc] at ya zg ⊢;rw [←zg,←ya];simp only [List.append_assoc];rfl
 refine ⟨((a++g)++b)++e,?_,?_,?_,?_⟩
 · have h:=extraLen (ruler t);have hh:=rulerLen t;simp only [List.length_append,Nat.zero_add];change _ ≤ _+ (extra (ruler t)).length;omega
 · change Forced [1] _;apply force_cat.mpr;constructor
   · apply force_cat.mpr;exact ⟨seedStart,by
       change Forced ([1] ++ (a ++ g)) b
       rw [←List.append_assoc];exact force_pad ForceTail ([1]++a)⟩
   · have f:=force_pad (forceRulerChain t ForceBase zeroAppend) Y
     have eq : [1]++((a++g)++b)=Y++Z := by rw [←ya,←zg];simp only [List.append_assoc]
     rw [eq];exact f
 · change _;rw [show word [1] 0=[1] by rfl,shape];exact seeded t
 · rw [show word [1] 0=[1] by rfl,shape];exact scan_cat (by decide +kernel : scan 0 Y) (fun p => chainScan p _)
end CompleteRoot
end OMA.S_oeis_a356677
theorem OMA.solution : type_of% @OMA.S_oeis_a356677.main := OMA.S_oeis_a356677.CompleteRoot.completeRoot
