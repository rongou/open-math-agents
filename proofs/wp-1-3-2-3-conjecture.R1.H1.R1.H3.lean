import OMAReductions.R_wp_1_3_2_3_conjecture_R1_H1_R1

-- Credit: @damred
/-
Fix the relative order on the outsiders of the five-element antichain.
A central element is early if it precedes the last lower outsider, and
late if it follows the first upper outsider. There are at most two of
each. At a fixed positive early count, specifying the first element and
whether it jumps two outsiders determines the entire early segment:
at most two choices can jump one and at most one can jump two. The
dual statement controls the late segment.

The free middle block then gives factorial bounds by cell, whereas the
(0,0) cell has all 120 orders. Consequently the expected number of
early plus late elements is at most 4/3. In the majority order, four
consecutive pairs cannot all have gaps greater than 1/3: swap the
two labels unless the first is early or the second is late.
-/
noncomputable section
open scoped Classical
open Finset
namespace FiveSlots

variable {P : Type} [Fintype P]
abbrev Rank (P : Type) [Fintype P] := P ≃ Fin (Fintype.card P)

def Good (r : P → P → Prop) := ∃ x y : P, x ≠ y ∧ (∀ k, r k x ↔ r k y) ∧
  ∀ p ∈ [(x,y),(y,x)], ∀ a b, r p.1 a → ¬ r p.2 a → r p.1 b → ¬ r p.2 b →
    r a b ∨ a = b ∨ r b a

variable [PartialOrder P] {s : Finset P}

def below (s : Finset P) := univ.filter (fun k => ∃ a ∈ s, k < a)
def above (s : Finset P) := below (P := Pᵒᵈ) s
def holes (s : Finset P) (a : P) := univ.filter (fun k => k ∉ s ∧ ¬ a ≤ k ∧ ¬ k ≤ a)
def missing (s : Finset P) (k : P) := s.filter (fun a => k ∈ holes s a)

lemma mem_below {k : P} : k ∈ below s ↔ ∃ a ∈ s, k < a := by
  simp [below]

lemma mem_above {k : P} : k ∈ above s ↔ ∃ a ∈ s, a < k :=
  mem_below (P := Pᵒᵈ) (s := s) (k := k)

lemma miss_mem {k a : P} : a ∈ missing s k ↔ a ∈ s ∧ k ∈ holes s a := mem_filter

structure Frame (s : Finset P) : Prop where
  anti : ∀ {a b}, a ∈ s → b ∈ s → ¬ a < b
  five : s.card = 5
  thin : ∀ a ∈ s, (holes s a).card ≤ 2
  cover : ∀ k, k ∈ s ∨ k ∈ below s ∨ k ∈ above s
  lower : ¬ Good ((· < ·) : P → P → Prop)
  upper : ¬ Good ((· > ·) : P → P → Prop)

lemma holes_mem {a k : P} : k ∈ holes s a ↔ k ∉ s ∧ ¬ a ≤ k ∧ ¬ k ≤ a := by
  simp [holes]

lemma holes_dual (s : Finset P) (a : P) : holes (P := Pᵒᵈ) s a = holes s a := by
  apply Finset.ext
  intro k
  exact ((holes_mem (P := Pᵒᵈ) (s := s) (a := a) (k := k)).trans
    (and_congr_right (fun _ => and_comm))).trans (holes_mem (s := s) (a := a) (k := k)).symm

lemma Frame.dual (h : Frame s) : Frame (P := Pᵒᵈ) s := by
  refine ⟨fun ha hb => h.anti hb ha, h.five, ?_, ?_, h.upper, h.lower⟩
  · intro a ha
    exact (congrArg Finset.card (holes_dual s a)).trans_le (h.thin a ha)
  · intro k
    exact (h.cover k).imp_right Or.symm

lemma Frame.outer (h : Frame s) {k} (hk : k ∈ below s) : k ∉ s := by
  obtain ⟨a, ha, ka⟩ := (mem_filter.mp hk).2
  exact fun hs => h.anti hs ha ka

lemma Frame.sep (h : Frame s) {k} (hk : k ∈ below s) : k ∉ above s := by
  obtain ⟨a, ha, ka⟩ := (mem_filter.mp hk).2
  intro hi
  obtain ⟨b, hb, bk⟩ := mem_above.mp hi
  exact h.anti hb ha (lt_trans bk ka)

lemma Frame.hole (h : Frame s) {a k} (ha : a ∈ s) (hk : k ∈ below s) :
    k ∈ holes s a ↔ ¬ k < a := by
  refine ⟨fun hm lt => (mem_filter.mp hm).2.2.2 lt.le, fun hn => ?_⟩
  have ne : k ≠ a := fun e => h.outer hk (e ▸ ha)
  exact mem_filter.mpr ⟨mem_univ _, h.outer hk,
    fun le => h.sep hk (mem_above.mpr ⟨a, ha, lt_of_le_of_ne le ne.symm⟩),
    fun le => hn (lt_of_le_of_ne le ne)⟩

lemma Frame.two (h : Frame s) {a k l u} (ha : a ∈ s)
    (hk : k ∈ holes s a) (hl : l ∈ holes s a) (hu : u ∈ holes s a)
    (kl : k ≠ l) (ku : k ≠ u) : l = u := by
  have sub : ({k,l,u} : Finset P) ⊆ holes s a := insert_subset hk (insert_subset hl (singleton_subset_iff.mpr hu))
  by_contra lu
  have three : ({k,l,u} : Finset P).card = 3 := card_eq_three.mpr ⟨k,l,u,kl,ku,lu,rfl⟩
  exact absurd ((card_le_card sub).trans (h.thin a ha)) (by omega)

-- Two rows sharing a hole cannot agree on their lower or upper profiles:
-- the difference in either direction is a singleton at most.
lemma Frame.unique (h : Frame s) {a b k} (ha : a ∈ s) (hb : b ∈ s)
    (ak : k ∈ holes s a) (bk : k ∈ holes s b)
    (eq : ∀ z, z < a ↔ z < b) : a = b := by
  by_contra ne
  have aux {x y : P} (hx : x ∈ s) (hy : y ∈ s) (xk : k ∈ holes s x)
      {v : P} (xv : x < v) (yv : ¬ y < v) :
      v ∈ holes s y ∧ k ≠ v := by
    have hv : v ∈ above s := mem_above.mpr ⟨x,hx,xv⟩
    refine ⟨?_, fun e => (mem_filter.mp xk).2.2.1 (e.symm ▸ xv.le)⟩
    rw [← holes_dual]
    exact (h.dual.hole hy hv).mpr yv
  apply h.lower
  refine ⟨a,b,ne,eq,?_⟩
  intro p hp v w av bv aw bw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have V := aux ha hb ak av bv
    have W := aux ha hb ak aw bw
    exact .inr (.inl (h.two hb bk V.1 W.1 V.2 W.2))
  · have V := aux hb ha bk av bv
    have W := aux hb ha bk aw bw
    exact .inr (.inl (h.two ha ak V.1 W.1 V.2 W.2))

def double (s : Finset P) (k a : P) := ∃ l ∈ below s, l ≠ k ∧ l ∈ holes s a

lemma Frame.double_eq (h : Frame s) {a b k} (ak : a ∈ missing s k)
    (bk : b ∈ missing s k) (hk : k ∈ below s)
    (da : double s k a) (db : double s k b) : a = b := by
  have allUp {x} (hx : x ∈ missing s k) (dx : double s k x) {u} (hu : u ∈ above s) :
      x < u := by
    obtain ⟨l,hl,lk,lx⟩ := dx
    obtain ⟨hs,hx'⟩ := mem_filter.mp hx
    by_contra no
    have ux := (h.dual.hole hs hu).mpr no
    rw [holes_dual] at ux
    exact h.sep hl ((h.two hs hx' lx ux lk.symm (fun e => h.sep hk (e ▸ hu))) ▸ hu)
  obtain ⟨ha,ax⟩ := mem_filter.mp ak
  obtain ⟨hb,bx⟩ := mem_filter.mp bk
  rw [← holes_dual] at ax bx
  apply h.dual.unique ha hb ax bx
  change ∀ z : P, a < z ↔ b < z
  intro z
  exact ⟨fun az => allUp bk db ((mem_above (P := P) (s := s) (k := z)).mpr ⟨a,ha,az⟩),
    fun bz => allUp ak da ((mem_above (P := P) (s := s) (k := z)).mpr ⟨b,hb,bz⟩)⟩

lemma Frame.miss_le (h : Frame s) {k} (hk : k ∈ below s) : (missing s k).card ≤ 2 := by
  have first : ((missing s k).filter (double s k)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact h.double_eq (mem_filter.mp ha).1 (mem_filter.mp hb).1 hk
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have second : ((missing s k).filter (fun a => ¬ double s k a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ma,na⟩ := mem_filter.mp ha
    obtain ⟨mb,nb⟩ := mem_filter.mp hb
    obtain ⟨sa,ak⟩ := mem_filter.mp ma
    obtain ⟨sb,bk⟩ := mem_filter.mp mb
    apply h.unique sa sb ak bk
    intro z
    constructor
    · intro za
      by_contra zb
      have hz : z ∈ below s := mem_filter.mpr ⟨mem_univ _,a,sa,za⟩
      exact nb ⟨z,hz,fun e => (h.hole sa hk).mp ak (e ▸ za),(h.hole sb hz).mpr zb⟩
    · intro zb
      by_contra za
      have hz : z ∈ below s := mem_filter.mpr ⟨mem_univ _,b,sb,zb⟩
      exact na ⟨z,hz,fun e => (h.hole sb hk).mp bk (e ▸ zb),(h.hole sa hz).mpr za⟩
  rw [← card_filter_add_card_filter_not (double s k)]
  omega

lemma Frame.cross (h : Frame s) {k u} (hk : k ∈ below s) (hu : u ∈ above s) : k < u := by
  by_contra no
  have sub : s ⊆ missing s k ∪ missing (P := Pᵒᵈ) s u := by
    intro a ha
    by_cases ka : k < a
    · exact mem_union.mpr (.inr ((miss_mem (P := Pᵒᵈ) (s := s) (k := u) (a := a)).mpr ⟨ha,(h.dual.hole ha hu).mpr
        (fun au => no (lt_trans ka au))⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨ha,(h.hole ha hk).mpr ka⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := this.trans (Nat.add_le_add (h.miss_le hk) (h.dual.miss_le hu))
  have := h.five
  omega
end FiveSlots


namespace FiveSlots

variable {P : Type} [Fintype P] [PartialOrder P] {s : Finset P}

def early (s : Finset P) (r : Rank P) := s.filter (fun x => ∃ k ∈ below s, r x < r k)

def Last (s : Finset P) (k : P) (r : Rank P) := ∀ t ∈ below s, k ∈ below s ∧ r t ≤ r k

def long (s : Finset P) (k : P) (r : Rank P) (x : P) :=
  ∃ t ∈ below s, t ≠ k ∧ r x < r t

def first (s : Finset P) (k : P) (r : Rank P) : P :=
  if he : (early s r).Nonempty then (exists_min_image (early s r) r he).choose else k

def tag (s : Finset P) (k : P) (r : Rank P) := (first s k r, long s k r (first s k r))

lemma first_min {k : P} {r : Rank P} (he : (early s r).Nonempty) :
    first s k r ∈ early s r ∧ ∀ x ∈ early s r, r (first s k r) ≤ r x := by
  rw [first, dif_pos he]
  exact (exists_min_image (early s r) r he).choose_spec

lemma early_mem {x : P} {r : Rank P} :
    x ∈ early s r ↔ x ∈ s ∧ ∃ k ∈ below s, r x < r k := mem_filter

variable {k x y : P} {r q : Rank P}

lemma Last.lt (l : Last s k r) (hx : x ∈ early s r) : k ∈ below s ∧ r x < r k := by
  obtain ⟨t,ht,xt⟩ := (early_mem.mp hx).2
  exact ⟨(l t ht).1, xt.trans_le (l t ht).2⟩

lemma Frame.skip (h : Frame s) (mr : StrictMono r) (hx : x ∈ s) (hk : k ∈ below s)
    (lt : r x < r k) : k ∈ holes s x :=
  (h.hole hx hk).mpr fun kx => lt.not_gt (mr kx)

lemma Frame.skip_last (h : Frame s) (mr : StrictMono r) (l : Last s k r)
    (hx : x ∈ early s r) : x ∈ missing s k := by
  have xs := (early_mem.mp hx).1
  exact miss_mem.mpr ⟨xs,h.skip mr xs (l.lt hx).1 (l.lt hx).2⟩

lemma Frame.early_card (h : Frame s) (mr : StrictMono r) (l : Last s k r) :
    (early s r).card ≤ 2 := by
  rcases (early s r).eq_empty_or_nonempty with e | ⟨x,hx⟩
  · simp [e]
  exact (card_le_card (show early s r ⊆ missing s k from fun _ => h.skip_last mr l)).trans
    (h.miss_le (l.lt hx).1)

lemma Frame.early_double (h : Frame s) (mr : StrictMono r)
    (hx : x ∈ early s r) (lg : long s k r x) : double s k x := by
  obtain ⟨t,ht,ne,lt⟩ := lg
  exact ⟨t,ht,ne,h.skip mr (early_mem.mp hx).1 ht lt⟩

lemma Frame.long_first (h : Frame s) (mr : StrictMono r) (l : Last s k r)
    (hx : x ∈ early s r) (lg : long s k r x) : first s k r = x := by
  obtain ⟨hf,low⟩ := first_min (k := k) ⟨x,hx⟩
  apply h.double_eq (h.skip_last mr l hf) (h.skip_last mr l hx) (l.lt hx).1 _
    (h.early_double mr hx lg)
  obtain ⟨t,ht,ne,lt⟩ := lg
  exact h.early_double mr hf ⟨t,ht,ne,lt_of_le_of_lt (low x hx) lt⟩

lemma Frame.tags (h : Frame s) (C : Finset (Rank P)) (i : ℕ) (k : P)
    (ok : ∀ r ∈ C, StrictMono r ∧ Last s k r ∧ (early s r).card = i) :
    (C.image (tag s k)).card ≤ if i = 0 then 1 else 3 := by
  split_ifs with iz
  · apply card_le_one.mpr
    have eq (r : Rank P) (hr : r ∈ C) : tag s k r = (k,False) := by
      have empty := card_eq_zero.mp ((ok r hr).2.2.trans iz)
      have no : ¬ long s k r k := by
        rintro ⟨t,ht,_,kt⟩
        exact kt.not_ge ((ok r hr).2.1 t ht).2
      simp [tag,first,empty,no]
    intro a ha b hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact (eq r hr).trans (eq q hq).symm
  rcases C.eq_empty_or_nonempty with e | ⟨r,hr⟩
  · simp [e]
  have first_mem (q : Rank P) (hq : q ∈ C) : first s k q ∈ early s q :=
    (first_min (card_pos.mp (by rw [(ok q hq).2.2]; omega))).1
  have hk := ((ok r hr).2.1.lt (first_mem r hr)).1
  have prop (z : P × Prop) (hz : z ∈ C.image (tag s k)) :
      z.1 ∈ missing s k ∧ (z.2 → double s k z.1) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨mq,lq,_⟩ := ok q hq
    exact ⟨h.skip_last mq lq (first_mem q hq), h.early_double mq (first_mem q hq)⟩
  have one : ((C.image (tag s k)).filter Prod.snd).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ma,la⟩ := mem_filter.mp ha
    obtain ⟨mb,lb⟩ := mem_filter.mp hb
    have pa := prop a ma
    have pb := prop b mb
    exact Prod.ext (h.double_eq pa.1 pb.1 hk (pa.2 la) (pb.2 lb)) (propext (iff_of_true la lb))
  have two : ((C.image (tag s k)).filter (fun a => ¬a.2)).card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (h.miss_le hk)
    · intro a ha
      exact (prop a (mem_filter.mp ha).1).1
    intro a ha b hb eq
    exact Prod.ext eq (propext (iff_of_false (mem_filter.mp ha).2 (mem_filter.mp hb).2))
  rw [← card_filter_add_card_filter_not Prod.snd]
  omega
end FiveSlots

namespace FiveSlots

variable {P : Type} [Fintype P] [PartialOrder P] {s : Finset P}


structure Same (s : Finset P) (k : P) (r q : Rank P) : Prop where
  mr : StrictMono r
  mq : StrictMono q
  lr : Last s k r
  lq : Last s k q
  size : (early s r).card = (early s q).card
  code : tag s k r = tag s k q

variable {k x y : P} {r q : Rank P}

lemma Same.symm (e : Same s k r q) : Same s k q r :=
  ⟨e.mq,e.mr,e.lq,e.lr,e.size.symm,e.code.symm⟩

lemma Same.first_eq (e : Same s k r q) : first s k r = first s k q := congrArg Prod.fst e.code

lemma Same.set_eq (e : Same s k r q) (h : Frame s) : early s r = early s q := by
  rcases (early s r).eq_empty_or_nonempty with z | ne
  · rw [z,card_eq_zero.mp (e.size.symm.trans (card_eq_zero.mpr z))]
  have hf := (first_min (k := k) ne).1
  have hf' := (first_min (k := k) (s := s) (r := q)
    (card_pos.mp (e.size ▸ card_pos.mpr ne))).1
  by_cases small : (early s r).card ≤ 1
  · have eq : early s r = {first s k r} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hf) (by simpa using small)).symm
    rw [eq,e.first_eq]
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hf') (by simpa [←e.size] using small)
  have miss := h.miss_le (e.lr.lt hf).1
  have eq : early s r = missing s k :=
    eq_of_subset_of_card_le (fun _ => h.skip_last e.mr e.lr) (by omega)
  exact eq.trans (eq_of_subset_of_card_le (show early s q ⊆ missing s k from
    fun _ => h.skip_last e.mq e.lq) (by rw [←eq,e.size])).symm

lemma Same.below_lt (e : Same s k r q) (h : Frame s) (hx : x ∈ s)
    (hy : y ∈ below s) (xy : r x < r y) : q x < q y := by
  have hr := early_mem.mpr ⟨hx,y,hy,xy⟩
  have hq : x ∈ early s q := e.set_eq h ▸ hr
  by_cases yk : y = k
  · exact yk.symm ▸ (e.lq.lt hq).2
  have lg : long s k r x := ⟨y,hy,yk,xy⟩
  have xf := h.long_first e.mr e.lr hr lg
  have lq : long s k q (first s k q) :=
    (show long s k r (first s k r) = long s k q (first s k q) from congrArg Prod.snd e.code)
      ▸ (xf.symm ▸ lg : long s k r (first s k r))
  rw [←e.first_eq,xf] at lq
  obtain ⟨t,ht,tk,xt⟩ := lq
  have ty := h.two hx (miss_mem.mp (h.skip_last e.mq e.lq hq)).2
    (h.skip e.mq hx ht xt) (h.skip e.mr hx hy xy) tk.symm (Ne.symm (show y ≠ k from yk))
  exact ty ▸ xt

lemma Same.center (e : Same s k r q) (h : Frame s) (hx : x ∈ early s r)
    (hy : y ∈ s) (xy : r x < r y) : q x < q y := by
  have hq : x ∈ early s q := e.set_eq h ▸ hx
  by_cases he : y ∈ early s r
  · have hy' : y ∈ early s q := e.set_eq h ▸ he
    obtain ⟨hf,low⟩ := first_min (k := k) ⟨x,hx⟩
    have one : ((early s r).erase y).card ≤ 1 := by
      rw [card_erase_of_mem he]
      have := h.early_card e.mr e.lr
      omega
    have xf := card_le_one_iff.mp one (mem_erase.mpr
      ⟨show first s k r ≠ y from fun eq => (lt_of_le_of_lt (low x hx) xy).ne (congrArg r eq),hf⟩)
      (mem_erase.mpr ⟨show x ≠ y from fun eq => xy.ne (congrArg r eq),hx⟩)
    have le := (first_min (k := k) ⟨x,hq⟩).2 y hy'
    rw [←e.first_eq,xf] at le
    exact lt_of_le_of_ne le (fun eq => xy.ne (congrArg r (q.injective eq)))
  by_contra! yx
  have hh := e.lq.lt hq
  rw [e.set_eq h] at he
  exact he (early_mem.mpr ⟨hy,k,hh.1,lt_of_le_of_lt yx hh.2⟩)

def flipRank (r : Rank P) : Rank Pᵒᵈ := r.trans Fin.revPerm

omit [PartialOrder P] in
lemma flip_lt (r : Rank P) (x y : P) : flipRank r x < flipRank r y ↔ r y < r x :=
  Fin.rev_lt_rev

lemma flip_mono (mr : StrictMono r) : StrictMono (flipRank r) :=
  fun _ _ lt => (flip_lt _ _ _).mpr (mr lt)

def late (s : Finset P) (r : Rank P) := early (P := Pᵒᵈ) s (flipRank r)
def mid (s : Finset P) (r : Rank P) := s \ (early s r ∪ late s r)

lemma late_mem : x ∈ late s r ↔ x ∈ s ∧ ∃ k ∈ above s, r k < r x := by
  constructor
  · intro hm
    obtain ⟨hs,t,ht,lt⟩ := (early_mem (P := Pᵒᵈ) (s := s) (r := flipRank r) (x := x)).mp hm
    exact ⟨hs,t,ht,(flip_lt r x t).mp lt⟩
  · rintro ⟨hs,t,ht,lt⟩
    exact (early_mem (P := Pᵒᵈ) (s := s) (r := flipRank r) (x := x)).mpr
      ⟨hs,t,ht,(flip_lt r x t).mpr lt⟩

lemma Frame.mid_card (h : Frame s) (mr : StrictMono r) :
    (mid s r).card = 5 - (early s r).card - (late s r).card := by
  have dj : Disjoint (early s r) (late s r) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,l,hl,xl⟩ := early_mem.mp hx
    obtain ⟨_,u,hu,ux⟩ := late_mem.mp hy
    exact (mr (h.cross hl hu)).not_gt (ux.trans xl)
  have sub : early s r ∪ late s r ⊆ s :=
    union_subset (fun _ a => (early_mem.mp a).1) (fun _ a => (late_mem.mp a).1)
  rw [mid,card_sdiff_of_subset sub,card_union_of_disjoint dj,h.five,Nat.sub_sub]
  rfl
end FiveSlots



namespace FiveSlots

variable {P : Type} [Fintype P]

-- Replace a linearly ordered labeling by its rank permutation.
lemma mk_rank {A : Type} [LinearOrder A] (f : P → A) (hf : Function.Injective f) :
    ∃ r : Rank P, ∀ x y, r x < r y ↔ f x < f y := by
  let := LinearOrder.lift' f hf
  let e := (Fintype.orderIsoFinOfCardEq P rfl).symm
  exact ⟨e.toEquiv, fun x y => e.lt_iff_lt⟩

lemma rank_eq {r q : Rank P} (same : ∀ x y, r x < r y ↔ q x < q y) : r = q := by
  ext x
  have eq : (Iio (r x)).card = (Iio (q x)).card := by
    apply card_equiv (r.symm.trans q)
    intro i
    simpa [mem_Iio] using same (r.symm i) x
  simpa only [Fin.card_Iio] using eq

def outside (s : Finset P) (r : Rank P) := fun x y : P => x ∉ s ∧ y ∉ s ∧ r x < r y

lemma outside_lt {s : Finset P} {r q : Rank P} (e : outside s r = outside s q)
    {x y : P} (hx : x ∉ s) (hy : y ∉ s) (xy : r x < r y) : q x < q y := by
  have t : outside s r x y := ⟨hx,hy,xy⟩
  rw [e] at t
  exact t.2.2

lemma reverse_lt {r q : Rank P} {x y : P} (xy : r x < r y)
    (rev : q y < q x → r y < r x) : q x < q y :=
  lt_of_not_ge (fun yx => xy.not_gt (rev (lt_of_le_of_ne yx
    (fun e => xy.ne (congrArg r (q.injective e.symm))))))

variable [PartialOrder P] {s : Finset P} {r q : Rank P} {x y k u : P}

def label (s : Finset P) (k u : P) (r : Rank P) :=
  (tag s k r,tag (P := Pᵒᵈ) s u (flipRank r))

structure Match (s : Finset P) (k u : P) (r q : Rank P) : Prop where
  out : outside s r = outside s q
  lo : Same s k r q
  hi : Same (P := Pᵒᵈ) s u (flipRank r) (flipRank q)

lemma Match.symm (e : Match s k u r q) : Match s k u q r := ⟨e.out.symm,e.lo.symm,e.hi.symm⟩

lemma Match.mid_eq (e : Match s k u r q) (h : Frame s) : mid s r = mid s q := by
  have late_eq : late s r = late s q := e.hi.set_eq h.dual
  rw [mid,mid,e.lo.set_eq h,late_eq]

lemma Match.mixed (e : Match s k u r q) (h : Frame s)
    (hx : x ∈ s) (hy : y ∉ s) (xy : r x < r y) : q x < q y := by
  rcases h.cover y with hs | hl | hu
  · exact (hy hs).elim
  · exact e.lo.below_lt h hx hl xy
  apply reverse_lt xy
  intro yx
  exact (flip_lt r x y).mp (e.hi.symm.below_lt h.dual hx hu ((flip_lt q x y).mpr yx))

lemma Match.central (e : Match s k u r q) (h : Frame s)
    (hx : x ∈ s) (hy : y ∈ s) (xy : r x < r y)
    (mm : ∀ x ∈ mid s r, ∀ y ∈ mid s r, r x < r y ↔ q x < q y) : q x < q y := by
  by_cases ex : x ∈ early s r
  · exact e.lo.center h ex hy xy
  by_cases ly : y ∈ late s r
  · exact (flip_lt q y x).mp (e.hi.center h.dual ly hx ((flip_lt r y x).mpr xy))
  have ey : y ∉ early s r := by
    intro ey
    obtain ⟨_,l,hl,yl⟩ := early_mem.mp ey
    exact ex (early_mem.mpr ⟨hx,l,hl,xy.trans yl⟩)
  have lx : x ∉ late s r := by
    intro lx
    obtain ⟨_,v,hv,vx⟩ := late_mem.mp lx
    exact ly (late_mem.mpr ⟨hy,v,hv,vx.trans xy⟩)
  exact (mm x (mem_sdiff.mpr ⟨hx,fun m => (mem_union.mp m).elim ex lx⟩)
    y (mem_sdiff.mpr ⟨hy,fun m => (mem_union.mp m).elim ey ly⟩)).mp xy

lemma Match.lt (e : Match s k u r q) (h : Frame s)
    (mm : ∀ x ∈ mid s r, ∀ y ∈ mid s r, r x < r y ↔ q x < q y)
    (xy : r x < r y) : q x < q y := by
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · exact e.central h hx hy xy mm
    exact e.mixed h hx hy xy
  by_cases hy : y ∈ s
  · exact reverse_lt xy (e.symm.mixed h hy hx)
  exact outside_lt e.out hx hy xy

lemma Match.eq (e : Match s k u r q) (h : Frame s)
    (mm : ∀ x ∈ mid s r, ∀ y ∈ mid s r, r x < r y ↔ q x < q y) : r = q := by
  apply rank_eq
  intro x y
  exact ⟨e.lt h mm, fun xy => reverse_lt xy (e.lt h mm)⟩

lemma Frame.permutations (h : Frame s) {C : Finset (Rank P)}
    (e : ∀ r ∈ C, ∀ q ∈ C, Match s k u r q) (hr : r ∈ C) :
    C.card ≤ (mid s r).card.factorial := by
  let M := mid s r
  have ex (p : Rank P) : ∃ f : Rank M, ∀ x y : M, f x < f y ↔ p x < p y :=
    mk_rank (fun x : M => p x) (p.injective.comp Subtype.val_injective)
  choose f mf using ex
  have inj : Set.InjOn f (C : Set (Rank P)) := by
    intro p hp q hq pq
    apply (e p hp q hq).eq h
    rw [(e p hp r hr).mid_eq h]
    intro x hx y hy
    exact (mf p ⟨x,hx⟩ ⟨y,hy⟩).symm.trans
      ((congrArg (fun z : Rank M => z ⟨x,hx⟩ < z ⟨y,hy⟩) pq).to_iff.trans
      (mf q ⟨x,hx⟩ ⟨y,hy⟩))
  have bd := card_le_card_of_injOn (s := C) (t := univ) f (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_equiv (Fintype.equivFin M),Fintype.card_coe] at bd
  exact bd
end FiveSlots

namespace FiveSlots

variable {P : Type} [Fintype P] [PartialOrder P] {s : Finset P}


lemma Frame.last (h : Frame s) (r : Rank P) :
    ∃ k, ∀ q : Rank P, outside s q = outside s r → Last s k q := by
  rcases (below s).eq_empty_or_nonempty with z | ne
  · obtain ⟨k,_⟩ := card_pos.mp (show 0 < s.card by rw [h.five]; decide)
    exact ⟨k, fun _ _ t ht => by simp [z] at ht⟩
  obtain ⟨k,hk,last⟩ := exists_max_image (below s) r ne
  refine ⟨k, fun q eq t ht => ⟨hk, ?_⟩⟩
  exact le_of_not_gt (fun lt => (last t ht).not_gt (outside_lt eq (h.outer hk) (h.outer ht) lt))

omit [PartialOrder P] in
lemma flip_outside {r q : Rank P} (eq : outside s q = outside s r) :
    outside (P := Pᵒᵈ) s (flipRank q) = outside (P := Pᵒᵈ) s (flipRank r) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨hx,hy,lt⟩
    exact ⟨hx,hy,(flip_lt r x y).mpr (outside_lt eq hy hx ((flip_lt q x y).mp lt))⟩
  · rintro ⟨hx,hy,lt⟩
    exact ⟨hx,hy,(flip_lt q x y).mpr (outside_lt eq.symm hy hx ((flip_lt r x y).mp lt))⟩

def choices (i : ℕ) := if i = 0 then 1 else 3

lemma Frame.upper_bound (h : Frame s) (C : Finset (Rank P)) (i j : ℕ) (k u : P)
    (ok : ∀ r ∈ C, StrictMono r ∧ Last s k r ∧ Last (P := Pᵒᵈ) s u (flipRank r) ∧
      (early s r).card = i ∧ (late s r).card = j)
    (out : ∀ r ∈ C, ∀ q ∈ C, outside s r = outside s q) :
    C.card ≤ choices i * choices j * (5-i-j : ℕ).factorial := by
  let f := label s k u
  let g := tag s k
  let l := tag (P := Pᵒᵈ) s u
  have lg : (C.image g).card ≤ choices i := h.tags C i k (by
    intro r hr
    obtain ⟨m,a,_,b,_⟩ := ok r hr
    exact ⟨m,a,b⟩)
  have ul : ((C.image flipRank).image l).card ≤ choices j := h.dual.tags _ j u (by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨m,_,a,_,b⟩ := ok q hq
    exact ⟨flip_mono m,a,b⟩)
  have sub : C.image f ⊆ (C.image g) ×ˢ ((C.image flipRank).image l) := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem g hr,mem_image_of_mem l (mem_image_of_mem flipRank hr)⟩
  have bound := card_le_card sub
  rw [card_product] at bound
  have size (a) (ha : a ∈ C.image f) : (C.filter (fun r => f r = a)).card ≤ (5-i-j : ℕ).factorial := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨m,_,_,ei,lj⟩ := ok r hr
    rw [←ei,←lj,←h.mid_card m]
    refine h.permutations (k := k) (u := u) ?_ (mem_filter.mpr ⟨hr,rfl⟩)
    intro p hp q hq
    obtain ⟨cp,ep⟩ := mem_filter.mp hp
    obtain ⟨cq,eq⟩ := mem_filter.mp hq
    obtain ⟨mp,lp,up,ip,jp⟩ := ok p cp
    obtain ⟨mq,lq,uq,iq,jq⟩ := ok q cq
    exact ⟨out p cp q cq,⟨mp,mq,lp,lq,ip.trans iq.symm,congrArg Prod.fst (ep.trans eq.symm)⟩,
      ⟨flip_mono mp,flip_mono mq,up,uq,jp.trans jq.symm,congrArg Prod.snd (ep.trans eq.symm)⟩⟩
  calc
    C.card = ∑ a ∈ C.image f, (C.filter (fun r => f r = a)).card :=
      card_eq_sum_card_fiberwise (fun _ hr => mem_image_of_mem f hr)
    _ ≤ ∑ _ ∈ C.image f, (5-i-j : ℕ).factorial := sum_le_sum size
    _ = (C.image f).card * (5-i-j : ℕ).factorial := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (bound.trans (Nat.mul_le_mul lg ul))
end FiveSlots

namespace FiveSlots

variable {P : Type} [Fintype P] [PartialOrder P] {s : Finset P}


-- The central block contributes all 5! permutations for every fixed
-- order of the outsiders, even if some outsiders are incomparable.
def pack (s : Finset P) (r : Rank P) (p : Rank s) (x : P) : ℕ ×ₗ ℕ :=
  if hx : x ∈ s then toLex (1,(p ⟨x,hx⟩).val)
  else toLex ((if x ∈ below s then 0 else 2),(r x).val)

lemma Frame.packed (h : Frame s) {r : Rank P} (mr : StrictMono r) (p : Rank s) :
    ∃ q : Rank P, StrictMono q ∧ outside s q = outside s r ∧
      (early s q).card = 0 ∧ (late s q).card = 0 ∧
      ∀ x y : s, q x < q y ↔ p x < p y := by
  have inj : Function.Injective (pack s r p) := by
    intro x y he
    have fst := congrArg (fun z : ℕ ×ₗ ℕ => (ofLex z).1) he
    have snd := congrArg (fun z : ℕ ×ₗ ℕ => (ofLex z).2) he
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
      simp [pack,hx,hy] at fst snd
    · exact congrArg Subtype.val (p.injective (Fin.ext snd))
    · split_ifs at fst; omega
    · split_ifs at fst; omega
    · exact r.injective (Fin.ext snd)
  obtain ⟨q,ord⟩ := mk_rank _ inj
  have left {x y : P} (hx : x ∈ below s) (hy : y ∈ s) : q x < q y := by
    rw [ord]
    simp [pack,h.outer hx,hy,hx,Prod.Lex.lt_iff]
  have right {x y : P} (hx : x ∈ s) (hy : y ∈ above s) : q x < q y := by
    have no : y ∉ below s := fun l => h.sep l hy
    have out : y ∉ s := h.dual.outer hy
    rw [ord]
    simp [pack,hx,out,no,Prod.Lex.lt_iff]
  have same {x y : P} (hx : x ∉ s) (hy : y ∉ s) (lt : r x < r y) : q x < q y := by
    rw [ord,pack,pack,dif_neg hx,dif_neg hy,Prod.Lex.toLex_lt_toLex]
    by_cases a : x ∈ below s <;> by_cases b : y ∈ below s
    · exact .inr ⟨by simp [a,b],lt⟩
    · exact .inl (by simp [a,b])
    · have xu := ((h.cover x).resolve_left hx).resolve_left a
      exact (lt.not_gt (mr (h.cross b xu))).elim
    · exact .inr ⟨by simp [a,b],lt⟩
  refine ⟨q,?_,?_,?_,?_,?_⟩
  · intro x y xy
    by_cases hx : x ∈ s
    · exact right hx (mem_above.mpr ⟨x,hx,xy⟩)
    by_cases hy : y ∈ s
    · exact left (mem_below.mpr ⟨y,hy,xy⟩) hy
    exact same hx hy (mr xy)
  · funext x y
    apply propext
    exact ⟨fun ⟨hx,hy,xy⟩ => ⟨hx,hy,reverse_lt xy (same hy hx)⟩,
      fun ⟨hx,hy,xy⟩ => ⟨hx,hy,same hx hy xy⟩⟩
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x ex
    obtain ⟨hx,t,ht,xt⟩ := early_mem.mp ex
    exact xt.not_gt (left ht hx)
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x lx
    obtain ⟨hx,t,ht,tx⟩ := (late_mem (P := P) (s := s) (r := q) (x := x)).mp lx
    exact tx.not_gt (right hx ht)
  · intro x y
    rw [ord]
    simp [pack,x.property,y.property,Prod.Lex.lt_iff]

def extensions (P : Type) [Fintype P] [PartialOrder P] : Finset (Rank P) :=
  univ.filter (fun r => StrictMono r)
def fiber (s : Finset P) (o : P → P → Prop) :=
  (extensions P).filter (fun r => outside s r = o)
def cell (s : Finset P) (C : Finset (Rank P)) (ij : ℕ × ℕ) :=
  C.filter (fun r => ((early s r).card,(late s r).card) = ij)

lemma Frame.lower_bound (h : Frame s) {r : Rank P} (mr : StrictMono r) :
    120 ≤ (cell s (fiber s (outside s r)) (0,0)).card := by
  choose f mf using h.packed mr
  have inj : Function.Injective f := by
    intro p q eq
    apply rank_eq
    intro x y
    rw [←(mf p).2.2.2.2,←(mf q).2.2.2.2,eq]
  have mem (p : Rank s) : f p ∈ cell s (fiber s (outside s r)) (0,0) := by
    obtain ⟨m,e,a,b,_⟩ := mf p
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,m⟩,e⟩,Prod.ext a b⟩
  have le := card_le_card_of_injOn (s := univ) f (fun p _ => mem p) inj.injOn
  rw [card_univ,Fintype.card_equiv (Fintype.equivFin s),Fintype.card_coe,h.five] at le
  exact le
end FiveSlots


namespace FiveSlots

variable {P : Type} [Fintype P] [PartialOrder P] {s : Finset P}


-- Negative contribution of (0,0) pays for every cell with i+j ≥ 2.
lemma weight (n : ℕ × ℕ → ℕ)
    (lo : 120 ≤ n (0,0))
    (hi : ∀ i j : ℕ, n (i,j) ≤ choices i * choices j * (5-i-j : ℕ).factorial) :
    3 * (∑ z ∈ range 3 ×ˢ range 3, n z * (z.1+z.2)) ≤
    4 * (∑ z ∈ range 3 ×ˢ range 3, n z) := by
  have n20 : n (2,0) ≤ 18 := hi 2 0
  have n02 : n (0,2) ≤ 18 := hi 0 2
  have n11 : n (1,1) ≤ 54 := hi 1 1
  have n21 : n (2,1) ≤ 18 := hi 2 1
  have n12 : n (1,2) ≤ 18 := hi 1 2
  have n22 : n (2,2) ≤ 9 := hi 2 2
  simp only [sum_product,sum_range_succ,sum_range_zero]
  omega

lemma Frame.total_fiber (h : Frame s) {r : Rank P} (mr : StrictMono r) :
    let C := fiber s (outside s r)
    3 * (∑ q ∈ C, ((early s q).card + (late s q).card)) ≤ 4 * C.card := by
  intro C
  obtain ⟨k,lk⟩ := h.last r
  obtain ⟨u,lu⟩ := h.dual.last (flipRank r)
  have OK (q : Rank P) (hq : q ∈ C) : StrictMono q ∧ Last s k q ∧
      Last (P := Pᵒᵈ) s u (flipRank q) ∧ outside s q = outside s r := by
    obtain ⟨m,e⟩ := mem_filter.mp hq
    exact ⟨(mem_filter.mp m).2,lk q e,lu _ (flip_outside e),e⟩
  let f (q : Rank P) := ((early s q).card,(late s q).card)
  let t := range 3 ×ˢ range 3
  have bounded (q) (hq : q ∈ C) : f q ∈ t := by
    obtain ⟨m,l,a,_⟩ := OK q hq
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.early_card m l)),
      mem_range.mpr (Nat.lt_succ_of_le (h.dual.early_card (flip_mono m) a))⟩
  have sum : (∑ q ∈ C, ((early s q).card + (late s q).card)) =
      ∑ z ∈ t, (cell s C z).card * (z.1+z.2) := by
    rw [←sum_fiberwise_of_maps_to bounded]
    refine sum_congr rfl ?_
    intro z _
    rw [←smul_eq_mul,←sum_const]
    refine sum_congr rfl ?_
    intro q hq
    exact congrArg (fun z : ℕ × ℕ => z.1 + z.2) (show f q = z from (mem_filter.mp hq).2)
  have count : C.card = ∑ z ∈ t, (cell s C z).card :=
    card_eq_sum_card_fiberwise (s := C) (t := t) (f := f) bounded
  rw [sum,count]
  refine weight (fun z => (cell s C z).card) (h.lower_bound mr) ?_
  intro i j
  apply h.upper_bound _ i j k u
  · intro q hq
    obtain ⟨cq,eq⟩ := mem_filter.mp hq
    obtain ⟨m,l,a,_⟩ := OK q cq
    exact ⟨m,l,a,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · intro p hp q hq
    exact (OK p (mem_filter.mp hp).1).2.2.2.trans (OK q (mem_filter.mp hq).1).2.2.2.symm

lemma Frame.total (h : Frame s) :
    3 * (∑ q ∈ extensions P, ((early s q).card + (late s q).card)) ≤ 4 * (extensions P).card := by
  let T := (extensions P).image (outside s)
  have b (q) (hq : q ∈ extensions P) : outside s q ∈ T := mem_image_of_mem _ hq
  have count : (extensions P).card = ∑ o ∈ T, (fiber s o).card :=
    card_eq_sum_card_fiberwise (s := extensions P) (t := T) (f := outside s) b
  rw [←sum_fiberwise_of_maps_to b,count,mul_sum,mul_sum]
  apply sum_le_sum
  intro o ho
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ho
  exact h.total_fiber (r := r) (mem_filter.mp hr).2
end FiveSlots

namespace FiveSlots

variable {P : Type} [Fintype P] [PartialOrder P] {s : Finset P}


def vote (x y : P) := ((extensions P).filter (fun r => r x < r y)).card
def hits (A : Rank P → Finset P) (x : P) := (extensions P).filter (fun r => x ∈ A r)
def freq (A : Rank P → Finset P) (x : P) := (hits A x).card
lemma hits_mem {A : Rank P → Finset P} {x : P} {r : Rank P} :
    r ∈ hits A x ↔ r ∈ extensions P ∧ x ∈ A r := mem_filter

-- On extensions not charged to an early x or a late y, the transposition
-- is a valid injection into the opposite orientation.
lemma Frame.exchange (h : Frame s) {x y : P} (hx : x ∈ s) (hy : y ∈ s) :
    vote x y ≤ vote y x + freq (early s) x + freq (late s) y := by
  let swap := Equiv.swap x y
  let T := (extensions P).filter (fun r => r x < r y ∧ x ∉ early s r ∧ y ∉ late s r)
  have valid (r : Rank P) (hr : r ∈ T) : StrictMono (swap.trans r) := by
    obtain ⟨mr,xy,ex,ly⟩ := mem_filter.mp hr
    have mono : StrictMono r := (mem_filter.mp mr).2
    intro a b ab
    change r (swap a) < r (swap b)
    by_cases ax : a = x
    · subst a
      have by' : b ≠ y := fun e => h.anti hx (e ▸ hy) ab
      rw [show swap x = y from Equiv.swap_apply_left _ _,
        show swap b = b from Equiv.swap_apply_of_ne_of_ne ab.ne.symm by']
      apply lt_of_le_of_ne _ (fun e => by' (r.injective e.symm))
      exact le_of_not_gt (fun lt => ly ((late_mem (P := P) (s := s) (x := y) (r := r)).mpr ⟨hy,b,(mem_above (P := P) (s := s) (k := b)).mpr ⟨x,hx,ab⟩,lt⟩))
    by_cases by' : b = y
    · subst b
      rw [show swap y = x from Equiv.swap_apply_right _ _,
        show swap a = a from Equiv.swap_apply_of_ne_of_ne ax ab.ne]
      apply lt_of_le_of_ne _ (fun e => ax (r.injective e))
      exact le_of_not_gt (fun lt => ex (early_mem.mpr ⟨hx,a,mem_below.mpr ⟨y,hy,ab⟩,lt⟩))
    have lhs : r (swap a) ≤ r a := by
      by_cases ay : a = y
      · simpa [swap,ay] using xy.le
      simp [swap,Equiv.swap_apply_of_ne_of_ne ax ay]
    have rhs : r b ≤ r (swap b) := by
      by_cases bx : b = x
      · simpa [swap,bx] using xy.le
      simp [swap,Equiv.swap_apply_of_ne_of_ne bx by']
    exact lt_of_le_of_lt lhs ((mono ab).trans_le rhs)
  have size : T.card ≤ vote y x := by
    apply card_le_card_of_injOn (fun r => swap.trans r)
    · intro r hr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,valid r hr⟩,?_⟩
      simpa [swap] using (mem_filter.mp hr).2.1
    intro r hr q hq eq
    apply Equiv.ext
    intro a
    have same := congrArg (fun z : Rank P => z (swap.symm a)) eq
    simpa using same
  let A := hits (early s) x
  let B := hits (late s) y
  have sub : (extensions P).filter (fun r => r x < r y) ⊆ T ∪ A ∪ B := by
    intro r hr
    obtain ⟨m,xy⟩ := mem_filter.mp hr
    by_cases ex : x ∈ early s r
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (hits_mem.mpr ⟨m,ex⟩))))
    by_cases ly : y ∈ late s r
    · exact mem_union.mpr (.inr (hits_mem.mpr ⟨m,ly⟩))
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨m,xy,ex,ly⟩))))
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right
    ((card_union_le T A).trans (Nat.add_le_add_right size _)) _)

lemma sum_freq (A : Rank P → Finset P) (sub : ∀ r, A r ⊆ s) :
    ∑ x ∈ s, freq A x = ∑ r ∈ extensions P, (A r).card := by
  simp only [freq,hits,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [←card_filter]
  congr 1
  ext x
  exact mem_filter.trans (and_iff_right_of_imp (fun hx => sub r hx))

lemma Frame.frequencies (h : Frame s) :
    3 * ((∑ x : s, freq (early s) x) + (∑ x : s, freq (late s) x)) ≤
      4 * (extensions P).card := by
  have a : ∀ r, early s r ⊆ s := fun _ _ e => (early_mem.mp e).1
  have b : ∀ r, late s r ⊆ s := fun r x e => ((late_mem (P := P) (s := s) (r := r) (x := x)).mp e).1
  have f := h.total
  rw [sum_add_distrib] at f
  rw [← Finset.attach_eq_univ,Finset.sum_attach,Finset.sum_attach]
  rw [sum_freq (P := P) (early s) a,sum_freq (P := P) (late s) b]
  exact f
end FiveSlots


namespace FiveSlots

lemma path {A : Type} [Fintype A] (size : Fintype.card A = 5)
    (R : A → A → Prop) (irr : ∀ a, ¬ R a a)
    (total : ∀ a b, a ≠ b → R a b ∨ R b a) (tr : ∀ {a b c}, R a b → R b c → R a c) :
    ∃ e : Fin 5 ≃ A, ∀ i j, i < j → R (e i) (e j) := by
  let pred (a : A) := univ.filter (fun b => R b a)
  let f (a : A) := (pred a).card
  have inc {a b} (ab : R a b) : f a < f b := by
    have sub : pred a ⊆ pred b := fun _ hz =>
      mem_filter.mpr ⟨mem_univ _, tr (mem_filter.mp hz).2 ab⟩
    apply card_lt_card ((ssubset_iff_of_subset sub).2 ?_)
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ab⟩,fun ha => irr a (mem_filter.mp ha).2⟩
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    exact (total a b ne).elim (fun h => (inc h).ne eq) (fun h => (inc h).ne eq.symm)
  obtain ⟨r,ord⟩ := mk_rank f inj
  let c := Fin.castOrderIso size.symm
  let e := c.toEquiv.trans r.symm
  refine ⟨e,?_⟩
  intro i j ij
  have cmp : f (e i) < f (e j) := (ord _ _).mp (by
    simpa [e] using c.strictMono ij)
  exact (total _ _ (e.injective.ne ij.ne)).resolve_right (fun ji => cmp.not_gt (inc ji))

variable {P : Type} [Fintype P] [PartialOrder P] {s : Finset P}

-- Summing over four consecutive majorities charges each potential
-- early element at most once and each late element at most once.
lemma Frame.balanced (h : Frame s) (R : P → P → Prop)
    (irr : ∀ a, ¬ R a a) (total : ∀ a b, a ≠ b → R a b ∨ R b a)
    (tr : ∀ {a b c}, R a b → R b c → R a c)
    (split : ∀ x y : P, x ≠ y → vote x y + vote y x = (extensions P).card) :
    ∃ x y, R x y ∧ 3 * vote x y ≤ 2 * (extensions P).card := by
  obtain ⟨e,ord⟩ := path (A := s) (by rw [Fintype.card_coe,h.five]) (fun x y => R x y)
    (fun x => irr x) (fun x y ne => total x y (fun eq => ne (Subtype.ext eq))) (fun a b => tr a b)
  by_contra no
  let a (i : Fin 5) := freq (early s) (e i)
  let b (i : Fin 5) := freq (late s) (e i)
  have gap (i j : Fin 5) (lt : i < j) : (extensions P).card < 3 * (a i + b j) := by
    have lose : ¬ 3 * vote (e i).val (e j).val ≤ 2 * (extensions P).card :=
      fun ok => no ⟨_,_,ord i j lt,ok⟩
    have sp := split _ _ (show (e i).val ≠ (e j).val from
      fun eq => lt.ne (e.injective (Subtype.ext eq)))
    have ex : vote (e i).val (e j).val ≤ vote (e j).val (e i).val + a i + b j :=
      h.exchange (e i).property (e j).property
    omega
  have bound : 3 * ((∑ i, a i) + (∑ i, b i)) ≤ 4 * (extensions P).card := by
    dsimp only [a,b]
    rw [e.sum_comp (fun x : s => freq (early s) x),e.sum_comp (fun x : s => freq (late s) x)]
    exact h.frequencies
  have g0 := gap 0 1 (by decide)
  have g1 := gap 1 2 (by decide)
  have g2 := gap 2 3 (by decide)
  have g3 := gap 3 4 (by decide)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] at bound
  change 3 * ((a 0 + (a 1 + (a 2 + (a 3 + (a 4 + 0))))) +
    (b 0 + (b 1 + (b 2 + (b 3 + (b 4 + 0)))))) ≤ 4 * (extensions P).card at bound
  omega
end FiveSlots

open FiveSlots
open OMA.R_wp_1_3_2_3_conjecture_R1

theorem OMA.solution : OMA.R_wp_1_3_2_3_conjecture_R1_H1_R1.H3 := by
  intro P _ _ _ _ _ width _ _ _ vg gold ext
  obtain ⟨s,anti,five,thin,_,_,_,maximal⟩ := width
  have frame : Frame s := by
    refine ⟨fun ha hb ab => anti ha hb ab.ne ab.le,five,?_,?_,vg.1,vg.2⟩
    · intro a ha
      have eq : (holes s a : Set P) = {k | k ∉ s ∧ ¬ a ≤ k ∧ ¬ k ≤ a} := by
        ext k
        exact holes_mem
      simpa only [←eq,Set.ncard_coe_finset] using thin a ha
    intro k
    by_cases hk : k ∈ s
    · exact .inl hk
    right
    by_contra no
    have pair : ((insert k s : Finset P) : Set P).Pairwise (fun a b => ¬ a ≤ b) := by
      intro a ha b hb ne le
      rcases mem_insert.mp ha with rfl | sa <;> rcases mem_insert.mp hb with rfl | sb
      · exact ne rfl
      · exact no (.inl (mem_below.mpr ⟨b,sb,lt_of_le_of_ne le ne⟩))
      · exact no (.inr (mem_above.mpr ⟨a,sa,lt_of_le_of_ne le ne⟩))
      · exact anti sa sb ne le
    have bad := maximal _ pair
    rw [card_insert_of_notMem hk,five] at bad
    omega
  obtain ⟨den,num,split,_⟩ := comparison_counts P
  obtain ⟨irr,total,tr⟩ := no_gold_majority_order P gold
  have sp (x y : P) (ne : x ≠ y) : vote x y + vote y x = (extensions P).card := by
    have eq := split [] x y ne
    rw [List.nil_append,List.nil_append,num,num,den] at eq
    exact eq
  obtain ⟨x,y,win,upper⟩ := frame.balanced _ irr total tr sp
  have ne : x ≠ y := fun eq => irr y (eq ▸ win)
  rw [den,num] at win
  change (extensions P).card < 2 * vote x y at win
  have part := sp x y ne
  have lower : (extensions P).card ≤ 3 * vote x y := by omega
  have pos : 0 < (extensions P).card := by omega
  have low : (ext.card : ℚ) ≤ 3 * (vote x y : ℚ) := by exact_mod_cast lower
  have high : 3 * (vote x y : ℚ) ≤ 2 * (ext.card : ℚ) := by exact_mod_cast upper
  have posq : (0 : ℚ) < ext.card := by exact_mod_cast pos
  refine ⟨x,y,ne,?_⟩
  change 1 / 3 ≤ (vote x y : ℚ) / ext.card ∧ (vote x y : ℚ) / ext.card ≤ 2 / 3
  exact ⟨(le_div_iff₀ posq).mpr (by linarith), (div_le_iff₀ posq).mpr (by linarith)⟩
end
