import OMAStatements.S_mo_22067

/-!
Two adjacent starts would create two distinct vertices with three different
common neighbors. The coordinate calculation below rules this out in every
dimension. For the converse we construct a walk in the plane. It moves east
on the middle step of each requested contact, and vertically otherwise.
The vertical direction reverses in each successive column. This walk visits
each site at most once and has exactly the specified contacts at separation
three. Projecting all contact maps onto those pairs then reduces their
enumeration to the Fibonacci recurrence for subsets with no consecutive
members. Parity gives the exact counts through four steps.
-/
section
namespace OMA.S_mo_22067
lemma direction_ne (s : Bool) : direction s ≠ 0 := by cases s <;> decide
lemma direction_cases (s : Bool) : direction s=1 ∨ direction s= -1 := by cases s <;> decide
lemma direction_inj : Function.Injective direction := by intro a b; cases a <;> cases b <;> decide
lemma direction_flip (s : Bool) : direction (!s) = -direction s := by cases s <;> decide
lemma opposite_unit {d : ℕ} (i : Fin d) (s : Bool) : unit i (!s) = -unit i s := by
  funext m; by_cases hm : m=i <;> simp [unit,hm,direction_flip]
lemma near_symm {d : ℕ} {p q : Site d} (h : Near p q) : Near q p := by
  obtain ⟨i,s,rfl⟩ := h
  exact ⟨i,!s,by rw [opposite_unit];abel⟩

/-- In a nondegenerate length-two route, any other common neighbor closes a parallelogram. -/
lemma square {d : ℕ} {o a b x : Site d} (hoa : Near o a) (hob : Near o b)
    (hax : Near a x) (hbx : Near b x) (hab : a≠b) (hxo : x≠o) : x=a+b-o := by
  obtain ⟨i,r,rfl⟩ := hoa
  obtain ⟨j,s,rfl⟩ := hob
  obtain ⟨k,t,rfl⟩ := hax
  obtain ⟨l,u,e⟩ := hbx
  have h0 : unit i r + unit k t ≠ 0 := by intro h;apply hxo;rw [add_assoc,h,add_zero]
  have h1 : unit j s + unit l u ≠ 0 := by intro h;apply hxo;rw [e,add_assoc,h,add_zero]
  have units : unit i r+unit k t=unit j s+unit l u := by simpa only [add_assoc,add_right_inj] using e
  have atj := congrFun units j
  simp only [Pi.add_apply,unit,if_pos rfl] at atj
  by_cases hij : i=j
  · subst j
    have hrs : r ≠ s := by intro v;subst s;exact hab rfl
    have diff : direction r ≠ direction s := fun eq => hrs (direction_inj eq)
    have br := direction_cases r
    have bs := direction_cases s
    have bt := direction_cases t
    have bu := direction_cases u
    have kt : k=i := by
      by_contra hk
      simp [Ne.symm hk] at atj
      split_ifs at atj <;> omega
    subst k
    have hcancel : direction r+direction t=0 := by
      simp at atj
      split_ifs at atj <;> omega
    exact (h0 (by funext m;by_cases h : m=i <;> simp [unit,h,hcancel])).elim
  · have hjl : j ≠ l := by
      intro v;subst l
      have notzero : direction s+direction u≠0 := by
        intro h;apply h1;funext m;by_cases hm : m=j <;> simp [unit,hm,h]
      simp only [if_neg (Ne.symm hij),zero_add,if_pos rfl] at atj
      rcases direction_cases s with h|h <;> rcases direction_cases u with v|v <;>
        rcases direction_cases t with w|w <;> split_ifs at atj <;> omega
    simp only [if_neg (Ne.symm hij),zero_add,if_neg hjl,add_zero] at atj
    have hjk : j=k := by by_contra h;simp [h] at atj;exact direction_ne s atj.symm
    subst k
    simp at atj
    have v : unit j t=unit j s := by funext m;simp [unit,atj]
    rw [v];abel

lemma no_overlapping_squares {d : ℕ} (w : ℕ → Site d) (t : ℕ)
    (h01 : Near (w t) (w (t+1))) (h12 : Near (w (t+1)) (w (t+2)))
    (h23 : Near (w (t+2)) (w (t+3))) (h34 : Near (w (t+3)) (w (t+4)))
    (h03 : Near (w t) (w (t+3))) (h14 : Near (w (t+1)) (w (t+4)))
    (h13 : w (t+1)≠w (t+3)) (h02 : w t≠w (t+2)) (h42 : w (t+4)≠w (t+2)) : w t=w (t+4) := by
  exact (square (near_symm h12) h23 (near_symm h01) (near_symm h03) h13 h02).trans
    (square (near_symm h12) h23 h14 h34 h13 h42).symm
end OMA.S_mo_22067
end

section
namespace OMA.S_mo_22067

def adjacent₂ (a b : ℤ × ℤ) : Prop :=
  (b.1=a.1+1 ∧ b.2=a.2) ∨ (b.1=a.1-1 ∧ b.2=a.2) ∨
  (b.1=a.1 ∧ b.2=a.2+1) ∨ (b.1=a.1 ∧ b.2=a.2-1)

def sign (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

def advance (b : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if b then (p.1+1,p.2) else (p.1,p.2+sign p.1)

def sweep (go : ℕ → Bool) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | n+1 => advance (go n) (sweep go n)

lemma adjacent_advance (b : Bool) (p : ℤ × ℤ) : adjacent₂ p (advance b p) := by
  cases b <;> simp [advance,adjacent₂,sign] <;> split <;> omega

lemma left_mono (go : ℕ → Bool) : Monotone (fun k => (sweep go k).1) := by
  apply monotone_nat_of_le_succ
  intro n
  cases h : go n <;> simp [sweep,advance,h]

lemma within_column (go : ℕ → Bool) (t k : ℕ) (h : (sweep go (t+k)).1=(sweep go t).1) :
    (sweep go (t+k)).2=(sweep go t).2+(k:ℤ)*sign (sweep go t).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcol : (sweep go (t+k)).1=(sweep go t).1 := by
      have h₁ := left_mono go (show t≤t+k by omega)
      have h₂ := left_mono go (show t+k≤t+k.succ by omega)
      exact le_antisymm (h₂.trans h.le) h₁
    have hj := ih hcol
    cases e : go (t+k) with
    | true => simp [sweep,advance,e,hcol] at h
    | false => change (advance (go (t+k)) (sweep go (t+k))).2 = _
               rw [e]; change (sweep go (t+k)).2 + sign (sweep go (t+k)).1 = _
               rw [hj,hcol];push_cast;ring

lemma injective_sweep (go : ℕ → Bool) : Function.Injective (sweep go) := by
  have forward (t k : ℕ) (h : sweep go (t+k)=sweep go t) : k=0 := by
    have hx := within_column go t k (congrArg Prod.fst h)
    have hy := congrArg Prod.snd h
    change (sweep go (t+k)).2=(sweep go t).2 at hy
    rw [hy] at hx
    unfold sign at hx
    split at hx <;> omega
  intro i j h
  rcases le_total i j with hle|hle
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [forward i k h.symm,Nat.add_zero]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [forward j k h,Nat.add_zero]

lemma triple_step (a b c : Bool) (p : ℤ × ℤ) :
    adjacent₂ p (advance c (advance b (advance a p))) ↔ a=false ∧ b=true ∧ c=false := by
  rcases p with ⟨x,y⟩
  cases a <;> cases b <;> cases c <;> simp [advance,adjacent₂,sign] <;> (try split_ifs) <;> omega

lemma sweep_contact (go : ℕ → Bool) (t : ℕ) :
    adjacent₂ (sweep go t) (sweep go (t+3)) ↔ go t=false ∧ go (t+1)=true ∧ go (t+2)=false := by
  exact triple_step _ _ _ _

/-- Mark the middle step of each requested three-step contact. -/
def divider (s : Finset ℕ) : ℕ → Bool
  | 0 => false
  | t+1 => decide (t∈s)

theorem realize_planar (s : Finset ℕ) (hs : ∀ k ∈ s, k+1 ∉ s) :
    Function.Injective (sweep (divider s)) ∧ (sweep (divider s) 0 = (0,0)) ∧
    (∀ k, adjacent₂ (sweep (divider s) k) (sweep (divider s) (k+1))) ∧
    ∀ k, adjacent₂ (sweep (divider s) k) (sweep (divider s) (k+3)) ↔ k∈s := by
  refine ⟨injective_sweep _,rfl,fun k => adjacent_advance _ _,?_⟩
  intro k; rw [sweep_contact]
  cases k with
  | zero => simp [divider];exact fun h => hs 0 h
  | succ i => simp only [divider,decide_eq_false_iff_not,decide_eq_true_eq]
              constructor
              · exact fun h => h.2.1
              · intro h;exact ⟨fun hi => hs i hi h,h,hs _ h⟩
end OMA.S_mo_22067
end

section
namespace OMA.S_mo_22067
noncomputable section

def encode₂ (d : ℕ) (p : ℤ × ℤ) : Site d := fun i =>
  if i.val=0 then p.1 else if i.val=1 then p.2 else 0

lemma encode_inj {d : ℕ} (hd : 2≤d) : Function.Injective (encode₂ d) := by
  intro p q h
  exact Prod.ext (by simpa [encode₂] using congrFun h (⟨0,by omega⟩ : Fin d))
    (by simpa [encode₂] using congrFun h (⟨1,by omega⟩ : Fin d))

lemma encode_step {d : ℕ} (hd : 2≤d) {a b : ℤ × ℤ} :
    Near (encode₂ d a) (encode₂ d b) ↔ adjacent₂ a b := by
  let x : Fin d := ⟨0,by omega⟩
  let y : Fin d := ⟨1,by omega⟩
  have hxy : x≠y := by intro h;have := congrArg Fin.val h;change 0=1 at this;omega
  constructor
  · rintro ⟨i,s,e⟩
    have ex := congrFun e x;have ey := congrFun e y
    simp only [Pi.add_apply,unit,encode₂,x,y] at ex ey
    have ei := congrFun e i
    by_cases hi : i=x
    · subst i;cases s <;> simp [x,y,direction,Fin.ext_iff] at ex ey <;> unfold adjacent₂ <;> omega
    by_cases hj : i=y
    · subst i;cases s <;> simp [x,y,direction,Fin.ext_iff] at ex ey <;> unfold adjacent₂ <;> omega
    have h₁ : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have h₂ : i.val ≠ 1 := fun h => hj (Fin.ext h)
    simp [unit,encode₂,h₁,h₂] at ei
    exact (direction_ne s ei.symm).elim
  · intro h
    have changeX (v : Bool) (hx : b.1 = a.1+direction v) (hy : b.2=a.2) : Near (encode₂ d a) (encode₂ d b) := by
      refine ⟨x,v,?_⟩;funext i
      by_cases hi : i=x
      · subst i;simp [encode₂,unit,x,hx]
      · have hn : i.val≠0 := fun e => hi (Fin.ext e)
        simp [encode₂,unit,hi,hn,hy]
    have changeY (v : Bool) (hx : b.1=a.1) (hy : b.2=a.2+direction v) : Near (encode₂ d a) (encode₂ d b) := by
      refine ⟨y,v,?_⟩;funext i
      by_cases hi : i=y
      · subst i;simp [encode₂,unit,y,hy]
      · have hn : i.val≠1 := fun e => hi (Fin.ext e)
        simp [encode₂,unit,hi,hn,hx]
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩
    · exact changeX true hx hy
    · exact changeX false (by simpa [direction,sub_eq_add_neg] using hx) hy
    · exact changeY true hx hy
    · exact changeY false hx (by simpa [direction,sub_eq_add_neg] using hy)

def localContacts {d : ℕ} (n : ℕ) (w : ℕ → Site d) : Finset ℕ := by
  classical exact (Finset.range (n-2)).filter fun i => Near (w i) (w (i+3))

lemma admissible_projection {d n : ℕ} {w : ℕ → Site d} (hw : IsWalk n w) :
    ∀ k∈localContacts n w, k+1 ∉ localContacts n w := by
  classical
  intro k hk hk1
  simp only [localContacts,Finset.mem_filter,Finset.mem_range] at hk hk1
  obtain ⟨_,inj,step⟩ := hw
  have unique {a b : ℕ} (ha : a≤n) (hb : b≤n) (h : a ≠ b) : w a ≠ w b :=
    fun e => h (inj ha hb e)
  have e := no_overlapping_squares w k (step _ (by omega)) (step _ (by omega)) (step _ (by omega))
    (step _ (by omega)) hk.2 hk1.2 (unique (by omega) (by omega) (by omega))
    (unique (by omega) (by omega) (by omega)) (unique (by omega) (by omega) (by omega))
  exact unique (by omega) (by omega) (by omega) e

theorem projection_iff {d : ℕ} (hd : 2≤d) (n : ℕ) (s : Finset ℕ) :
    (∃ w : ℕ → Site d, IsWalk n w ∧ localContacts n w = s) ↔
    s⊆Finset.range (n-2) ∧ ∀ k∈s, k+1∉s := by
  classical
  constructor
  · rintro ⟨w,hw,rfl⟩;exact ⟨Finset.filter_subset ..,admissible_projection hw⟩
  · rintro ⟨bounded,hs⟩
    obtain ⟨hi,h0,ha,contact⟩ := realize_planar s hs
    let w := fun k => encode₂ d (sweep (divider s) k)
    refine ⟨w,⟨?_,((encode_inj hd).comp hi).injOn,fun k _ => (encode_step hd).mpr (ha k)⟩,?_⟩
    · funext i;simp [w,h0,encode₂]
    · ext k;simp only [localContacts,Finset.mem_filter,w,encode_step hd,contact]
      exact ⟨And.right,fun h => ⟨bounded h,h⟩⟩
end
end OMA.S_mo_22067
end

section
namespace OMA.S_mo_22067
noncomputable section

lemma mem_independent (m : ℕ) (s : Finset ℕ) : s∈independent m ↔
    (∀ i : ℕ, i ∈ s → i < m) ∧ ∀ i ∈ s, i+1 ∉ s := by
  classical
  simp only [independent,Finset.mem_filter,Finset.mem_powerset,Finset.subset_iff,Finset.mem_range]

lemma independent_split (m : ℕ) : independent (m+2)=independent (m+1) ∪
    (independent m).image (insert (m+1)) := by
  classical
  ext s
  simp only [Finset.mem_union,Finset.mem_image,mem_independent]
  constructor
  · rintro ⟨ha,hb⟩
    by_cases he : m+1∈s
    · right;refine ⟨s.erase (m+1),⟨?_,?_⟩,Finset.insert_erase he⟩
      · intro i hi
        obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hi
        have hn := ha i hh
        have hn' : i≠m := by rintro rfl;exact hb _ hh he
        omega
      · intro i hi hj
        exact hb _ (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)
    · left;refine ⟨?_,hb⟩;intro i hi;have := ha i hi
      have : i≠m+1 := fun h => he (h ▸ hi)
      omega
  · rintro (⟨ha,hb⟩|⟨t,⟨ha,hb⟩,rfl⟩)
    · exact ⟨fun i hi => lt_trans (ha i hi) (by omega),hb⟩
    · constructor
      · intro i hi;rcases Finset.mem_insert.mp hi with rfl|hh
        · omega
        · have := ha i hh;omega
      · intro i hi hj
        rcases Finset.mem_insert.mp hi with h|h <;> rcases Finset.mem_insert.mp hj with z|z
        · omega
        · have := ha _ z;omega
        · have := ha _ h;omega
        · exact hb _ h z

lemma independent_count_step (m : ℕ) : (independent (m+2)).card=(independent (m+1)).card+(independent m).card := by
  classical
  have absent (s : Finset ℕ) (hs : s∈independent m) : m+1∉s := by
    intro h;have := ((mem_independent _ _).mp hs).1 _ h;omega
  have dis : Disjoint (independent (m+1)) ((independent m).image (insert (m+1))) := by
    apply Finset.disjoint_left.mpr
    intro s hs hi
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    exact (lt_irrefl _) (((mem_independent _ _).mp hs).1 _ (Finset.mem_insert_self ..))
  rw [independent_split,Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn]
  intro a ha b hb e
  have v := congrArg (fun t : Finset ℕ => t.erase (m+1)) e
  simpa [absent a ha,absent b hb] using v

theorem independent_count (m : ℕ) : (independent m).card=Nat.fib (m+2) := by
  induction m using Nat.twoStepInduction with
  | zero => have h : independent 0 = {∅} := by ext s;simp +contextual [independent]
            rw [h];decide
  | one => have h : independent 1 = {∅,{0}} := by
             ext s
             simp only [mem_independent,Finset.mem_insert,Finset.mem_singleton]
             constructor
             · rintro ⟨ha,hb⟩;by_cases h : 0∈s
               · right;ext i;simp only [Finset.mem_singleton];constructor
                 · intro hi;have := ha i hi;omega
                 · rintro rfl;exact h
               · left;apply Finset.eq_empty_iff_forall_notMem.mpr
                 intro i hi;have := ha i hi;have : i=0 := by omega
                 exact h (this ▸ hi)
             · rintro (rfl|rfl) <;> simp
           rw [h];decide
  | more m h₁ h₂ => rw [independent_count_step,h₁,h₂,Nat.fib_add_two (n:=m+2)];exact Nat.add_comm _ _
end
end OMA.S_mo_22067
end

section
namespace OMA.S_mo_22067
noncomputable section

lemma is_conformation (n d : ℕ) (s : Finset (Fin (n+1) × Fin (n+1))) :
    s∈conformations n d ↔ ∃ w : ℕ → Site d, IsWalk n w ∧ contacts n w=s := by classical simp [conformations]

lemma projection_contacts {d : ℕ} (n : ℕ) (w : ℕ → Site d) : projection (contacts n w) = localContacts n w := by
  classical
  ext k
  simp only [projection,Finset.mem_image,Finset.mem_filter,contacts,Finset.mem_univ,true_and,localContacts,Finset.mem_range]
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨_,h⟩,hb⟩,rfl⟩
    have := b.isLt;exact ⟨by omega,hb ▸ h⟩
  · rintro ⟨hk,ha⟩
    exact ⟨(⟨k,by omega⟩,⟨k+3,by omega⟩),⟨⟨by dsimp;omega,ha⟩,rfl⟩,rfl⟩

lemma image_projection {n d : ℕ} (hd : 2≤d) : (conformations n d).image projection=independent (n-2) := by
  classical
  ext s
  rw [Finset.mem_image,mem_independent]
  have eqv := projection_iff hd n s
  simp only [Finset.subset_iff,Finset.mem_range] at eqv
  constructor
  · rintro ⟨m,hm,rfl⟩;obtain ⟨w,hw,rfl⟩ := (is_conformation ..).mp hm
    exact eqv.mp ⟨w,hw,(projection_contacts n w).symm⟩
  · intro h;obtain ⟨w,hw,rfl⟩ := eqv.mpr h
    exact ⟨contacts n w,(is_conformation ..).mpr ⟨w,hw,rfl⟩,projection_contacts n w⟩

abbrev Direction (d : ℕ) := Fin d × Bool

def traceWord {n d : ℕ} (word : Fin n → Direction d) : ℕ → Site d
  | 0 => 0
  | k+1 => if h : k<n then traceWord word k + unit (word ⟨k,h⟩).1 (word ⟨k,h⟩).2 else traceWord word k

lemma encode_walk {n d : ℕ} {w : ℕ → Site d} (hw : IsWalk n w) :
    ∃ a : Fin n → Direction d, ∀ k≤n, traceWord a k=w k := by
  classical
  have h (k : Fin n) : ∃ v : Direction d, w (k.val+1)=w k.val+unit v.1 v.2 := by
    obtain ⟨i,b,h⟩ := hw.2.2 k k.isLt;exact ⟨(i,b),h⟩
  choose a ha using h
  refine ⟨a,?_⟩
  intro k;induction k with
  | zero => exact fun _ => hw.1.symm
  | succ k ih => intro hk
                 have hkn : k<n := by omega
                 rw [traceWord,dif_pos hkn,ih (by omega)]
                 exact (ha ⟨k,hkn⟩).symm

lemma count_upper (n d : ℕ) : (conformations n d).card ≤ (2*d)^n := by
  classical
  let maps := fun (a : Fin n → Direction d) => contacts n (traceWord a)
  have h : conformations n d ⊆ Finset.univ.image maps := by
    intro m hm;obtain ⟨w,hw,rfl⟩ := (is_conformation ..).mp hm
    obtain ⟨a,ha⟩ := encode_walk hw
    apply Finset.mem_image.mpr;refine ⟨a,Finset.mem_univ _,?_⟩
    ext p;simp only [maps,contacts,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [ha _ (Nat.lt_succ_iff.mp p.1.isLt),ha _ (Nat.lt_succ_iff.mp p.2.isLt)]
  calc (conformations n d).card ≤ (Finset.univ.image maps).card := Finset.card_le_card h
       _ ≤ _ := Finset.card_image_le
       _ = _ := by simp [Direction,Nat.mul_comm]

theorem contact_bounds {n d : ℕ} (hd : 2≤d) :
    Nat.fib (n-2+2) ≤ (conformations n d).card ∧ (conformations n d).card ≤ (2*d)^n := by
  refine ⟨?_,count_upper ..⟩
  rw [← independent_count,← image_projection (n:=n) hd]
  exact Finset.card_image_le

end
end OMA.S_mo_22067
end

section
namespace OMA.S_mo_22067
open Finset

def level {d : ℕ} (p : Site d) : ℤ := ∑ i, p i

lemma level_unit {d : ℕ} (i : Fin d) (b : Bool) : level (unit i b)=direction b := by simp [level,unit]
lemma level_near {d : ℕ} {p q : Site d} (h : Near p q) : (level q)%2=(level p+1)%2 := by
  obtain ⟨i,b,rfl⟩ := h
  have : level (p+unit i b)=level p+direction b := by
    simp only [level,Pi.add_apply,Finset.sum_add_distrib];rw [← level_unit];rfl
  rw [this];rcases direction_cases b with h|h <;> omega

lemma walk_parity {d n : ℕ} {w : ℕ → Site d} (hw : IsWalk n w) {k : ℕ} (hk : k≤n) :
    level (w k) % 2 = (k:ℤ)%2 := by
  induction k with
  | zero => simp [hw.1,level]
  | succ k ih => have h := level_near (hw.2.2 k (by omega))
                 have h' := ih (by omega)
                 push_cast;omega

lemma contact_parity {d n : ℕ} {w : ℕ → Site d} (hw : IsWalk n w) {i j : ℕ} (hi : i≤n) (hj : j≤n)
    (ha : Near (w i) (w j)) : i%2 ≠ j%2 := by
  have h := level_near ha
  have a := walk_parity hw hi;have b := walk_parity hw hj
  omega
end OMA.S_mo_22067
end

section
namespace OMA.S_mo_22067
noncomputable section

lemma four_steps_card {d n : ℕ} (hd : 2≤d) (hn : n≤4) :
    (conformations n d).card=Nat.fib (n-2+2) := by
  classical
  rw [← independent_count,← image_projection (n:=n) hd]
  symm;apply Finset.card_image_of_injOn
  intro s hs v hv eqm
  obtain ⟨w,hw,rfl⟩ := (is_conformation ..).mp hs
  obtain ⟨u,hu,rfl⟩ := (is_conformation ..).mp hv
  rw [projection_contacts,projection_contacts] at eqm
  ext p
  simp only [contacts,Finset.mem_filter,Finset.mem_univ,true_and]
  have hi := p.1.isLt;have hj := p.2.isLt
  by_cases hj3 : p.2.val=p.1.val+3
  · have hmem := Finset.ext_iff.mp eqm p.1.val
    simp only [localContacts,Finset.mem_filter,Finset.mem_range] at hmem
    rw [hj3];simpa [show p.1.val<n-2 by omega,show p.1.val+1<p.1.val+3 by omega] using hmem
  · constructor <;> rintro ⟨h,ha⟩
    · have := contact_parity hw (Nat.lt_succ_iff.mp hi) (Nat.lt_succ_iff.mp hj) ha;omega
    · have := contact_parity hu (Nat.lt_succ_iff.mp hi) (Nat.lt_succ_iff.mp hj) ha;omega

lemma one_step {p q : Site 1} (h : Near p q) : q 0-p 0=1 ∨ q 0-p 0= -1 := by
  obtain ⟨i,b,rfl⟩ := h
  have : i=0 := Subsingleton.elim ..
  simpa [unit,this] using direction_cases b

lemma no_line_contacts {n : ℕ} {w : ℕ → Site 1} (hw : IsWalk n w) : contacts n w=∅ := by
  classical
  let z : ℕ → ℤ := fun k => w k 0
  let v := z 1-z 0
  have diff (k : ℕ) (hk : k<n) : z (k+1)-z k=v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have diff₁ := ih (by omega)
      have p : z (k+1)-z k=1 ∨ z (k+1)-z k= -1 := one_step (hw.2.2 k (by omega))
      have q : z (k+2)-z (k+1)=1 ∨ z (k+2)-z (k+1)= -1 := one_step (hw.2.2 (k+1) hk)
      have ne : z (k+2)≠z k := by
        intro eqv;have hv : w (k+2)=w k := by funext i;rw [show i=0 by exact Subsingleton.elim ..];exact eqv
        have := hw.2.1 (show k+2∈Set.Iic n by exact Nat.succ_le_of_lt hk) (show k∈Set.Iic n by change k≤n;omega) hv
        omega
      change z (k+2)-z (k+1)=v
      omega
  have affine (k : ℕ) (hk : k≤n) : z k=z 0+(k:ℤ)*v := by
    induction k with
    | zero => simp
    | succ k ih => have a := diff k (by omega);have b:=ih (by omega);push_cast;linear_combination a+b
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p h
  simp only [contacts,Finset.mem_filter,Finset.mem_univ,true_and] at h
  have ha : z p.2.val-z p.1.val=1 ∨ z p.2.val-z p.1.val= -1 := one_step h.2
  have i := p.1.isLt;have j := p.2.isLt
  have h0 : 0<n := by have := h.1;omega
  have hv : v=1 ∨ v= -1 := one_step (hw.2.2 0 h0)
  rw [affine p.2.val (by omega),affine p.1.val (by omega)] at ha
  have := h.1;rcases hv with h|h <;> simp [h] at ha <;> omega

lemma line_count (n : ℕ) : (conformations n 1).card=1 := by
  classical
  let w := fun k : ℕ => fun _ : Fin 1 => (k:ℤ)
  have hw : IsWalk n w := by
    refine ⟨rfl,?_,?_⟩
    · intro i _ j _ e
      have eqv : (i : ℤ)=(j : ℤ) := congrFun e (0 : Fin 1)
      exact_mod_cast eqv
    · intro k _;refine ⟨0,true,?_⟩;funext i;have h : i=0 := Subsingleton.elim ..;simp [w,unit,h,direction]
  have hs : conformations n 1={∅} := by
    ext s;rw [is_conformation,Finset.mem_singleton]
    constructor
    · rintro ⟨u,hu,rfl⟩;exact no_line_contacts hu
    · rintro rfl;exact ⟨w,hw,no_line_contacts hw⟩
  simp [hs]
end
end OMA.S_mo_22067
end

open OMA.S_mo_22067 in
theorem OMA.solution : type_of% @OMA.S_mo_22067.main := by
  refine ⟨line_count, ?_⟩
  intro n d hd
  have proj := image_projection (n:=n) hd
  have bounds := contact_bounds (n:=n) hd
  exact ⟨proj, proj ▸ independent_count _, bounds.1, bounds.2, four_steps_card hd⟩
