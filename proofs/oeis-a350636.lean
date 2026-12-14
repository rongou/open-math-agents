import OMAStatements.S_oeis_a350636
import Mathlib

namespace OMA.S_oeis_a350636

abbrev GoodRows (l : List ℕ) : Prop := l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x

def toRows {n : ℕ} (p : Nat.Partition n) := p.parts.sort.reverse

lemma toRows_good {n : ℕ} (p : Nat.Partition n) : GoodRows (toRows p) := by
  constructor
  · exact List.pairwise_reverse.mpr (Multiset.pairwise_sort _ _)
  · intro x hx
    exact p.parts_pos (by simpa [toRows] using hx)

lemma toRows_parts {n : ℕ} (p : Nat.Partition n) : (toRows p : Multiset ℕ) = p.parts := by simp [toRows]

def partOf {n : ℕ} (l : List ℕ) (hl : GoodRows l) (hs : l.sum = n) : Nat.Partition n where
  parts := l
  parts_pos := fun {x} hx => hl.2 x hx
  parts_sum := hs

lemma toRows_partOf {n : ℕ} {l : List ℕ} (hl : GoodRows l) (hs : l.sum = n) : toRows (partOf l hl hs) = l := by
  apply List.Perm.eq_of_pairwise' (toRows_good _).1 hl.1
  exact Multiset.coe_eq_coe.mp (toRows_parts (partOf l hl hs))

@[simp] lemma toRows_sum {n : ℕ} (p : Nat.Partition n) : (toRows p).sum = n := by
  simpa using congrArg Multiset.sum (toRows_parts p) |>.trans p.parts_sum

def coreRows (l : List ℕ) : List ℕ := (l.filter (1 < ·)).map (· - 1)

@[simp] lemma coreRows_nil : coreRows [] = [] := rfl

lemma coreRows_cons (x : ℕ) (l : List ℕ) : coreRows (x :: l) = if 1 < x then (x - 1) :: coreRows l else coreRows l := by
  by_cases h : 1 < x <;> simp [coreRows, h]

lemma coreRows_good {l : List ℕ} (h : GoodRows l) : GoodRows (coreRows l) := by
  constructor
  · apply List.pairwise_map.mpr
    exact ((h.1.filter _)).imp (fun h => Nat.sub_le_sub_right h _)
  · simp only [coreRows, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rintro x ⟨y, ⟨_, hy⟩, rfl⟩
    omega

lemma coreRows_cons_get {l : List ℕ} (h : l.Pairwise (· ≥ ·)) (i : ℕ) :
    ((coreRows l)[i]?).getD 0 = (l[i]?).getD 0 - 1 := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp h
    by_cases hh : 1 < x
    · cases i <;> simp [coreRows_cons, hh, ih hl]
    · have hf : l.filter (1 < ·) = [] := List.filter_eq_nil_iff.mpr (by
        intro y hy
        have := hx y hy
        simpa using show ¬ 1 < y by omega)
      rw [coreRows_cons, if_neg hh]
      have hnil : coreRows l = [] := by simp [coreRows, hf]
      rw [hnil]
      cases i with
      | zero => simp; omega
      | succ i =>
        simp only [List.getElem?_cons_succ]
        cases he : l[i]? with
        | none => simp
        | some y =>
          have := hx y (List.mem_of_getElem? he)
          simp
          omega

def lranks (l : List ℕ) (i : ℕ) : Option ℤ :=
  let r := l[i]?.getD 0
  if i < r then some ((r : ℤ) - (l.filter (i < ·)).length) else none

lemma ranks_filterMap (l : List ℕ) (is : List ℕ) :
    is.filterMap (lranks l) = (is.filter (fun i => i < l[i]?.getD 0)).map
      (fun i => let r : ℕ := l[i]?.getD 0; (r : ℤ) - (l.filter (i < ·)).length) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i < l[i]?.getD 0 <;> simp [lranks, h, ih]

lemma rank_toRows {n : ℕ} (p : Nat.Partition n) :
    (List.range (toRows p).length).filterMap (lranks (toRows p)) = successiveRanks p := by
  rw [ranks_filterMap]
  rfl

lemma lranks_oob (l : List ℕ) (i : ℕ) (h : l.length ≤ i) : lranks l i = none := by
  simp [lranks, List.getElem?_eq_none h]

lemma ranks_pad (l : List ℕ) (k : ℕ) (h : l.length ≤ k) :
    (List.range k).filterMap (lranks l) = (List.range l.length).filterMap (lranks l) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.filterMap_append, ih]
    have ho := lranks_oob l (l.length + d) (by omega)
    simp [ho]

lemma ranks_eq {n m : ℕ} {p : Nat.Partition n} {q : Nat.Partition m}
    (h : lranks (toRows p) = lranks (toRows q)) : successiveRanks p = successiveRanks q := by
  let k := max (toRows p).length (toRows q).length
  rw [← rank_toRows p, ← rank_toRows q, ← ranks_pad _ k (le_max_left _ _), ← ranks_pad _ k (le_max_right _ _), h]

lemma coreRows_filter (l : List ℕ) (i : ℕ) :
    ((coreRows l).filter (i < ·)).length = (l.filter (i+1 < ·)).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : 1 < x
    · by_cases hh : i + 1 < x
      · have hh' : i < x - 1 := by omega
        simp [coreRows_cons, h, hh, hh', ih]
      · have hh' : ¬ i < x - 1 := by omega
        simp [coreRows_cons, h, hh, hh', ih]
    · have hh : ¬ i + 1 < x := by omega
      simp [coreRows_cons, h, hh, ih]

lemma lranks_succ {x : ℕ} {l : List ℕ} (h : GoodRows (x :: l)) (i : ℕ) :
    lranks (x :: l) (i+1) = lranks (coreRows l) i := by
  rw [lranks, lranks, coreRows_cons_get (List.pairwise_cons.mp h.1).2, coreRows_filter]
  simp only [List.getElem?_cons_succ]
  by_cases hh : i + 1 < l[i]?.getD 0
  · have hx : i+1 < x := by
      have hb : l[i]?.getD 0 ≤ x := by
        cases he : l[i]? with
        | none => simp
        | some y => simpa [he] using (List.pairwise_cons.mp h.1).1 y (List.mem_of_getElem? he)
      omega
    have ha : i < l[i]?.getD 0 - 1 := by omega
    simp [hh, hx, ha]
    omega
  · have ha : ¬ i < l[i]?.getD 0 - 1 := by omega
    simp [hh, ha]

lemma lranks_zero {x : ℕ} {l : List ℕ} (h : GoodRows (x :: l)) : lranks (x :: l) 0 = some ((x : ℤ) - ((x :: l).length : ℤ)) := by
  have hpos : 0 < x := h.2 x (by simp)
  have hfil : (x :: l).filter (0 < ·) = x :: l := List.filter_eq_self.mpr (by simpa using h.2)
  simp only [lranks, List.getElem?_cons_zero, Option.getD_some, hpos, if_pos, hfil]

lemma coreRows_length_le (l : List ℕ) : (coreRows l).length ≤ l.length := by
  simpa [coreRows] using List.length_filter_le (p := fun x : ℕ => decide (1 < x)) l

lemma coreRows_cancel {l : List ℕ} (h : GoodRows l) :
    (coreRows l).map (· + 1) ++ List.replicate (l.length - (coreRows l).length) 1 = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hl : GoodRows l := ⟨(List.pairwise_cons.mp h.1).2, fun y hy => h.2 y (by simp [hy])⟩
    by_cases hx : 1 < x
    · have he : x - 1 + 1 = x := by omega
      simpa [coreRows_cons, hx, he] using congrArg (List.cons x) (ih hl)
    · have ha : ∀ y ∈ x :: l, y = 1 := by
        intro y hy
        have hp := h.2 y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := (List.pairwise_cons.mp h.1).1 y hy
          omega
      have hrep : x :: l = List.replicate (x :: l).length 1 := List.eq_replicate_of_mem (by simpa using ha)
      have hf : (x :: l).filter (1 < ·) = [] := List.filter_eq_nil_iff.mpr (by
        intro y hy
        simp [ha y hy])
      simpa [coreRows, hf] using hrep.symm

abbrev Delta := ℕ × ℕ

def extend (d : Delta) (l : List ℕ) : List ℕ :=
  (l.headD 0 + d.1 + 1) :: (l.map (·+1) ++ List.replicate d.2 1)

lemma coreRows_extend (d : Delta) {l : List ℕ} (h : GoodRows l) : coreRows (extend d l).tail = l := by
  simp only [extend, List.tail_cons, coreRows, List.filter_append, List.map_append]
  simpa [List.filter_map, Function.comp_def, List.map_map] using h.2

lemma extend_good {d : Delta} {l : List ℕ} (h : GoodRows l) : GoodRows (extend d l) := by
  constructor
  · apply List.pairwise_cons.mpr
    have hhead : ∀ y ∈ l, y ≤ l.headD 0 := by
      cases l with
      | nil => simp
      | cons x xs =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · exact (List.pairwise_cons.mp h.1).1 y hy
    constructor
    · simp only [List.mem_append, List.mem_map, List.mem_replicate]
      rintro x (⟨y, hy, rfl⟩ | ⟨_, rfl⟩)
      · have := hhead y hy
        omega
      · omega
    · apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr (h.1.imp (by omega)), List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      simp only [List.mem_map, List.mem_replicate]
      rintro _ ⟨y, _, rfl⟩ _ ⟨_, rfl⟩
      omega
  · simp only [extend, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate]
    rintro _ (rfl | ⟨y, hy, rfl⟩ | ⟨_, rfl⟩) <;> omega

def build : List Delta → List ℕ
  | [] => []
  | d :: ds => extend d (build ds)

lemma build_good (ds : List Delta) : GoodRows (build ds) := by
  induction ds with
  | nil => simp [build, GoodRows]
  | cons d ds ih => exact extend_good ih

lemma build_exists (l : List ℕ) (h : GoodRows l) : ∃ ds, build ds = l := by
  cases l with
  | nil => exact ⟨[], rfl⟩
  | cons x l =>
    have hc := coreRows_length_le l
    have hl : GoodRows l := ⟨(List.pairwise_cons.mp h.1).2, fun y hy => h.2 y (by simp [hy])⟩
    obtain ⟨ds, hd⟩ := build_exists (coreRows l) (coreRows_good hl)
    have hh : (coreRows l).headD 0 ≤ x-1 := by
      have ha : (coreRows l).headD 0 = l.headD 0 - 1 := by
        simpa [List.head?_eq_getElem?] using coreRows_cons_get hl.1 0
      have hb : l.headD 0 ≤ x := by
        cases l with
        | nil => simp
        | cons y ys => exact (List.pairwise_cons.mp h.1).1 y (by simp)
      omega
    have hp := h.2 x (by simp)
    refine ⟨(x-1-(coreRows l).headD 0, l.length-(coreRows l).length)::ds, ?_⟩
    have he : (coreRows l).headD 0 + (x - 1 - (coreRows l).headD 0) + 1 = x := by omega
    rw [build, hd]
    change _ :: ((coreRows l).map (·+1) ++ List.replicate (l.length-(coreRows l).length) 1) = x :: l
    rw [coreRows_cancel hl, he]
termination_by l.length
decreasing_by simp_all <;> omega

@[simp] lemma head_extend (d : Delta) (l : List ℕ) : (extend d l).headD 0 = l.headD 0+d.1+1 := rfl
@[simp] lemma length_extend (d : Delta) (l : List ℕ) : (extend d l).length = l.length+d.2+1 := by simp [extend]

lemma sum_extend (d : Delta) (l : List ℕ) : (extend d l).sum = l.sum + l.headD 0 + l.length + d.1 + d.2 + 1 := by
  simp [extend, List.sum_append, List.sum_replicate]
  omega

def axis (d : Delta) : Delta := (d.1 - d.2, d.2 - d.1)
def skew (d : Delta) : ℤ := (d.1 : ℤ) - d.2

lemma build_axis (ds : List Delta) :
    (build (ds.map axis)).headD 0 ≤ (build ds).headD 0 ∧
    (build (ds.map axis)).length ≤ (build ds).length ∧
    (build (ds.map axis)).sum ≤ (build ds).sum ∧
    ((build ds).sum ≤ (build (ds.map axis)).sum → ds.map axis = ds) := by
  induction ds with
  | nil => simp [build]
  | cons d ds ih =>
    simp only [List.map_cons, build, head_extend, length_extend, sum_extend]
    have ha : (axis d).1 ≤ d.1 := Nat.sub_le ..
    have hb : (axis d).2 ≤ d.2 := Nat.sub_le ..
    refine ⟨by omega, by omega, by omega, fun h => ?_⟩
    have hi := ih.2.2.2 (by omega)
    have he : axis d = d := Prod.ext (by omega) (by omega)
    rw [hi, he]

lemma lranks_extend_zero (d : Delta) {l : List ℕ} (h : GoodRows l) :
    lranks (extend d l) 0 = some (((extend d l).headD 0 : ℤ) - (extend d l).length) := by
  exact lranks_zero (extend_good (d := d) h)

lemma build_rank_zero (ds : List Delta) : (lranks (build ds) 0).getD 0 = ((build ds).headD 0 : ℤ) - (build ds).length := by
  cases ds with
  | nil => rfl
  | cons d ds => rw [build, lranks_extend_zero d (build_good ds)]; rfl

lemma build_rank_cons_zero (d : Delta) (ds : List Delta) :
    lranks (build (d::ds)) 0 = some ((lranks (build ds) 0).getD 0 + skew d) := by
  rw [build_rank_zero, build, lranks_extend_zero d (build_good ds)]
  simp only [head_extend, length_extend, skew, Option.some.injEq]
  omega

lemma build_rank_cons_succ (d : Delta) (ds : List Delta) (i : ℕ) :
    lranks (build (d::ds)) (i+1) = lranks (build ds) i := by
  calc
    _ = lranks (coreRows (extend d (build ds)).tail) i := lranks_succ (build_good (d::ds)) i
    _ = _ := by rw [coreRows_extend d (build_good ds)]

lemma build_rank_same (ds : List Delta) : lranks (build (ds.map axis)) = lranks (build ds) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    funext i
    simp only [List.map_cons]
    cases i with
    | zero =>
      have hs : skew (axis d) = skew d := by simp [axis, skew]; omega
      simp [build_rank_cons_zero, ih, hs]
    | succ i => rw [build_rank_cons_succ, build_rank_cons_succ, ih]

lemma basis_build {n : ℕ} {p : Nat.Partition n} (hp : IsBasis p) :
    ∃ ds, build ds = toRows p ∧ ds.map axis = ds := by
  obtain ⟨ds, hd⟩ := build_exists (toRows p) (toRows_good p)
  refine ⟨ds,hd,(build_axis ds).2.2.2 ?_⟩
  let l := build (ds.map axis)
  let q := partOf l (build_good _) rfl
  have hr : lranks (toRows q) = lranks (toRows p) := by
    rw [toRows_partOf, ← hd]
    exact build_rank_same ds
  rw [hd, toRows_sum]
  exact Nat.le_of_not_gt (fun h => hp _ h q (ranks_eq hr))

abbrev Cluster := Bool × ℕ

def extSum (ds : List Delta) : ℕ := (ds.map (fun d => d.1+d.2)).sum

def labels : List Delta → List Cluster
  | [] => []
  | d :: ds => (decide (0 < d.2), extSum (d::ds)) :: labels ds

lemma build_weight (ds : List Delta) :
    (build ds).headD 0 + (build ds).length = 2 * ds.length + extSum ds ∧
    (build ds).sum = ds.length^2 + ((labels ds).map Prod.snd).sum := by
  induction ds with
  | nil => simp [build, extSum, labels]
  | cons d ds ih =>
    have he : extSum (d::ds) = d.1+d.2+extSum ds := rfl
    simp only [build, head_extend, length_extend, sum_extend, List.length_cons, labels, List.map_cons, List.sum_cons, he]
    exact ⟨by omega, by nlinarith [ih.1, ih.2]⟩

def key (c : Cluster) : ℕ := 2*c.2 + (if c.1 then 0 else 1)

lemma labels_le (ds : List Delta) : ∀ c ∈ labels ds, c.2 ≤ extSum ds ∧ (c.1 = true → 0 < c.2) := by
  induction ds with
  | nil => simp [labels]
  | cons d ds ih =>
    have he : extSum (d::ds) = d.1+d.2+extSum ds := rfl
    simp only [labels, List.mem_cons]
    intro c hc
    rcases hc with rfl | hc
    · simp [he]; omega
    · have := ih c hc
      grind

lemma labels_order (ds : List Delta) : (labels ds).Pairwise (fun a b => key b ≤ key a) := by
  induction ds with
  | nil => exact List.Pairwise.nil
  | cons d ds ih =>
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_, ih⟩
    have hc' := (labels_le ds c hc).1
    have he : extSum (d::ds) = d.1+d.2+extSum ds := rfl
    unfold key
    simp only [he, decide_eq_true_eq]
    split_ifs <;> omega

lemma labels_green_order (ds : List Delta) : ((labels ds).filter Prod.fst).Pairwise (fun a b => b.2 < a.2) := by
  induction ds with
  | nil => exact List.Pairwise.nil
  | cons d ds ih =>
    by_cases hd : 0 < d.2
    · simp only [labels, List.filter_cons, hd, decide_true, if_true]
      refine List.pairwise_cons.mpr ⟨fun c hc => ?_, ih⟩
      have hc' := (labels_le ds c (List.mem_filter.mp hc).1).1
      change c.2 < d.1+d.2+extSum ds
      omega
    · simpa [labels, hd] using ih

def choices (ds : List Delta) (b : Bool) : List ℕ := (((labels ds).filter (fun c => c.1 == b)).map Prod.snd).reverse

lemma choices_order (ds : List Delta) : (choices ds false).Pairwise (· ≤ ·) ∧
    (choices ds true).Pairwise (· < ·) ∧ ∀ z ∈ choices ds true, 0 < z := by
  simp only [choices, List.pairwise_reverse, List.pairwise_map]
  refine ⟨?_, ?_, ?_⟩
  · exact (((labels_order ds).filter _).imp_of_mem (by
      intro a b ha hb hh
      have h1 : a.1 = false := by simpa using (List.mem_filter.mp ha).2
      have h2 : b.1 = false := by simpa using (List.mem_filter.mp hb).2
      simp [key, h1, h2] at hh
      omega))
  · simpa using labels_green_order ds
  · simp only [List.mem_reverse, List.mem_map, List.mem_filter, beq_iff_eq]
    rintro z ⟨c, ⟨hc,hb⟩, rfl⟩
    exact (labels_le ds c hc).2 hb

lemma labels_inv {ds es : List Delta} (hd : ds.map axis = ds) (he : es.map axis = es)
    (h : labels ds = labels es) : ds = es := by
  induction ds generalizing es with
  | nil => cases es <;> simp [labels] at h ⊢
  | cons d ds ih =>
    cases es with
    | nil => simp [labels] at h
    | cons e es =>
      simp only [List.map_cons, List.cons.injEq] at hd he
      simp only [labels, List.cons.injEq, Prod.mk.injEq] at h
      obtain rfl := ih hd.2 he.2 h.2
      have hw : d.1+d.2 = e.1+e.2 := by
        have hw := h.1.2
        change d.1+d.2+extSum ds = e.1+e.2+extSum ds at hw
        omega
      have ha := congrArg Prod.fst hd.1
      have hb := congrArg Prod.fst he.1
      change d.1-d.2 = d.1 at ha
      change e.1-e.2 = e.1 at hb
      have ht : (0 < d.2) ↔ (0 < e.2) := by simpa using h.1.1
      have hde : d=e := Prod.ext (by omega) (by omega)
      rw [hde]

lemma labels_perm (ds : List Delta) :
    (((choices ds false).reverse.map (fun n => (false,n))) ++ ((choices ds true).reverse.map (fun n => (true,n)))).Perm (labels ds) := by
  have hm (b : Bool) : ((choices ds b).reverse.map (fun n => (b,n))) = (labels ds).filter (fun c => c.1 == b) := by
    simp only [choices, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id ((labels ds).filter (fun c => c.1 == b))]
    apply List.map_congr_left
    intro c hc
    have hc' : c.1 = b := by simpa using (List.mem_filter.mp hc).2
    exact Prod.ext hc'.symm rfl
  rw [hm, hm]
  simpa using List.filter_append_perm (fun c : Cluster => !c.1) (labels ds)

lemma choices_inv {ds es : List Delta} (hd : ds.map axis = ds) (he : es.map axis = es)
    (h1 : choices ds false = choices es false) (h2 : choices ds true = choices es true) : ds = es := by
  have hk : Function.Injective key := by
    rintro ⟨_|_,a⟩ ⟨_|_,b⟩ <;> simp [key] <;> omega
  letI : Std.Antisymm (fun a b => key b ≤ key a) := ⟨fun _ _ hab hba => hk (Nat.le_antisymm hba hab)⟩
  apply labels_inv hd he
  apply List.Perm.eq_of_pairwise' (labels_order _) (labels_order _)
  apply (labels_perm ds).symm.trans
  rw [h1,h2]
  exact labels_perm es

lemma labels_len (ds : List Delta) : (labels ds).length = ds.length := by
  induction ds <;> simp_all [labels]

lemma choices_size (ds : List Delta) :
    (choices ds false).length + (choices ds true).length = ds.length ∧
    (choices ds false).sum + (choices ds true).sum = ((labels ds).map Prod.snd).sum := by
  have h := labels_perm ds
  constructor
  · simpa [labels_len] using h.length_eq
  · simpa [List.map_append, List.map_map, Function.comp_def, List.map_reverse] using (h.map Prod.snd).sum_eq

def low (c : Cluster) : ℕ := if c.1 then c.2 / 2 else c.2
def high (c : Cluster) : ℕ := if c.1 then (c.2+1) / 2 else c.2

def apart (a b : Cluster) : Prop := high a + (if b.1 then 1 else 2) ≤ low b

def block (c : Cluster) : List ℕ := if c.1 then [high c, low c] else [c.2]
def expand (cs : List Cluster) : List ℕ := cs.flatMap block

lemma expand_cons (c : Cluster) (cs : List Cluster) : expand (c::cs) = block c ++ expand cs := rfl

inductive Packed : ℕ → List ℕ → List ℕ → List Cluster → Prop
  | nil (o : ℕ) : Packed o [] [] []
  | red {o x v xs ys cs} (hv : v = x+o) (h : ∀ y ∈ ys, 2*(x+o) ≤ y+o) (tail : Packed (o+2) xs ys cs) :
      Packed o (x :: xs) ys ((false, v) :: cs)
  | green {o y v xs ys cs} (hv : v = y+o) (h : ∀ x ∈ xs, y+o < 2*(x+o)) (tail : Packed (o+2) xs ys cs) :
      Packed o xs (y :: ys) ((true, v) :: cs)

lemma packed_exists (o : ℕ) (xs ys : List ℕ) (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· < ·)) :
    ∃ cs, Packed o xs ys cs := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact ⟨[], .nil o⟩
    | cons y ys =>
      obtain ⟨cs, h⟩ := packed_exists (o+2) [] ys hx (List.pairwise_cons.mp hy).2
      exact ⟨_, .green rfl (by simp) h⟩
  | cons x xs =>
    cases ys with
    | nil =>
      obtain ⟨cs, h⟩ := packed_exists (o+2) xs [] (List.pairwise_cons.mp hx).2 hy
      exact ⟨_, .red rfl (by simp) h⟩
    | cons y ys =>
      by_cases h : 2*(x+o) ≤ y+o
      · obtain ⟨cs, ht⟩ := packed_exists (o+2) xs (y::ys) (List.pairwise_cons.mp hx).2 hy
        refine ⟨_, .red rfl (fun z hz => ?_) ht⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h
        · have := (List.pairwise_cons.mp hy).1 z hz
          omega
      · obtain ⟨cs, ht⟩ := packed_exists (o+2) (x::xs) ys hx (List.pairwise_cons.mp hy).2
        refine ⟨_, .green rfl (fun z hz => ?_) ht⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · have := (List.pairwise_cons.mp hx).1 z hz
          omega
termination_by xs.length + ys.length

lemma packed_mem {o xs ys cs} (h : Packed o xs ys cs) {c : Cluster} (hc : c ∈ cs) :
    ∃ z ∈ (if c.1 then ys else xs), ∃ i ≥ o, c.2 = z+i := by
  induction h with
  | nil => simp at hc
  | @red o x v xs ys cs hv _ _ ih =>
    rcases List.mem_cons.mp hc with rfl | ht
    · exact ⟨x, by simp, o, le_rfl, hv⟩
    · obtain ⟨z,hz,i,hi,he⟩ := ih ht
      refine ⟨z, ?_, i, by omega, he⟩
      rcases c with ⟨_|_, t⟩ <;> simp_all
  | @green o y v xs ys cs hv _ _ ih =>
    rcases List.mem_cons.mp hc with rfl | ht
    · exact ⟨y, by simp, o, le_rfl, hv⟩
    · obtain ⟨z,hz,i,hi,he⟩ := ih ht
      refine ⟨z, ?_, i, by omega, he⟩
      rcases c with ⟨_|_, t⟩ <;> simp_all

lemma packed_apart {o xs ys cs} (h : Packed o xs ys cs) (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· < ·)) :
    cs.Pairwise apart := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @red o x v xs ys cs hv hr ht ih =>
    obtain ⟨hx,hxt⟩ := List.pairwise_cons.mp hx
    refine List.pairwise_cons.mpr ⟨?_, ih hxt hy⟩
    intro c hc
    obtain ⟨z,hz,i,hi,he⟩ := packed_mem ht hc
    rcases c with ⟨_|_, t⟩
    · simp only [Bool.false_eq_true, if_false] at hz
      have := hx z hz
      simp [apart, high, low]
      omega
    · simp only [if_true] at hz
      have := hr z hz
      simp [apart, high, low]
      omega
  | @green o y v xs ys cs hv hr ht ih =>
    obtain ⟨hy,hyt⟩ := List.pairwise_cons.mp hy
    refine List.pairwise_cons.mpr ⟨?_, ih hx hyt⟩
    intro c hc
    obtain ⟨z,hz,i,hi,he⟩ := packed_mem ht hc
    rcases c with ⟨_|_, t⟩
    · simp only [Bool.false_eq_true, if_false] at hz
      have := hr z hz
      simp [apart, high, low]
      omega
    · simp only [if_true] at hz
      have := hy z hz
      simp [apart, high, low]
      omega

lemma packed_pos {o xs ys cs} (h : Packed o xs ys cs) (ho : 0 < o) (hy : ∀ z ∈ ys, 0 < z) :
    ∀ c ∈ cs, 0 < low c := by
  intro c hc
  obtain ⟨z,hz,i,hi,he⟩ := packed_mem h hc
  rcases c with ⟨_|_, t⟩
  · simp [low]; omega
  · have := hy z (by simpa using hz)
    simp [low]; omega

lemma packed_data {o xs ys cs} (h : Packed o xs ys cs) :
    cs.length = xs.length + ys.length ∧
      (cs.map Prod.snd).sum + cs.length = xs.sum + ys.sum + cs.length*o + cs.length^2 := by
  induction h with
  | nil => simp
  | @red o x v xs ys cs hv hr ht ih =>
    constructor
    · simp only [List.length_cons]; omega
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith [ih.2]
  | @green o y v xs ys cs hv hr ht ih =>
    constructor
    · simp only [List.length_cons]; omega
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith [ih.2]

lemma expand_weight (cs : List Cluster) : (expand cs).sum = (cs.map Prod.snd).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [expand_cons, List.sum_append, ih]
    rcases c with ⟨_|_, x⟩ <;> simp [block, low, high] <;> omega

lemma packed_inv {o xs ys cs} (h : Packed o xs ys cs) {xs' ys'} (h' : Packed o xs' ys' cs) :
    xs = xs' ∧ ys = ys' := by
  induction h generalizing xs' ys' with
  | nil => cases h'; simp
  | red hv hr ht ih =>
    cases h' with
    | red hv' hr' ht' =>
      obtain ⟨hh, rfl⟩ := ih ht'
      exact ⟨List.cons.injEq .. |>.mpr ⟨by omega, hh⟩, rfl⟩
  | green hv hr ht ih =>
    cases h' with
    | green hv' hr' ht' =>
      obtain ⟨rfl, hh⟩ := ih ht'
      exact ⟨rfl, List.cons.injEq .. |>.mpr ⟨by omega, hh⟩⟩

lemma block_bounds {c : Cluster} {z : ℕ} (hz : z ∈ block c) : low c ≤ z ∧ z ≤ high c := by
  rcases c with ⟨_|_, w⟩ <;> simp [block, low, high] at hz ⊢
  · omega
  · rcases hz with rfl | rfl <;> omega

lemma expand_good {cs : List Cluster} (hp : cs.Pairwise (fun a b => apart b a))
    (hz : ∀ c ∈ cs, 0 < low c) : GoodRows (expand cs) := by
  induction cs with
  | nil => simp [expand, GoodRows]
  | cons c cs ih =>
    have ht := ih (List.pairwise_cons.mp hp).2 (fun d hd => hz d (by simp [hd]))
    have hab := (List.pairwise_cons.mp hp).1
    have hcb : (block c).Pairwise (· ≥ ·) := by
      rcases c with ⟨_|_, w⟩ <;> simp [block, high, low] <;> omega
    rw [expand_cons]
    constructor
    · refine List.pairwise_append.mpr ⟨hcb, ht.1, ?_⟩
      intro x hx y hy
      obtain ⟨d,hd,hy⟩ := List.mem_flatMap.mp hy
      have h1 := (block_bounds hx).1
      have h2 := (block_bounds hy).2
      have h3 := hab d hd
      unfold apart at h3
      omega
    · intro z hz'
      rcases List.mem_append.mp hz' with hh | hh
      · have h1 := (block_bounds hh).1
        have h2 := hz c (by simp)
        omega
      · exact ht.2 z hh

lemma expand_count {cs : List Cluster} (hp : cs.Pairwise (fun a b => apart b a)) (z : ℕ) :
    List.count z (expand cs) < 3 := by
  induction cs with
  | nil => simp [expand]
  | cons c cs ih =>
    have hi := ih (List.pairwise_cons.mp hp).2
    rw [expand_cons, List.count_append]
    by_cases hz : z ∈ block c
    · have hz' : z ∉ expand cs := by
        intro hh
        obtain ⟨d,hd,hh⟩ := List.mem_flatMap.mp hh
        have h1 := (block_bounds hz).1
        have h2 := (block_bounds hh).2
        have h3 := (List.pairwise_cons.mp hp).1 d hd
        unfold apart at h3
        split at h3 <;> omega
      have hl : (block c).length < 3 := by unfold block; split <;> simp
      have hc := List.count_le_length (a := z) (l := block c)
      simp [List.count_eq_zero_of_not_mem hz']; omega
    · simpa [List.count_eq_zero_of_not_mem hz] using hi

def unpack : List ℕ → List Cluster
  | [] => []
  | [x] => [(false,x)]
  | x :: y :: ys => if x ≤ y+1 then (true,x+y) :: unpack ys else (false,x) :: unpack (y::ys)

lemma unpack_expand {cs : List Cluster} (hp : cs.Pairwise (fun a b => apart b a)) :
    unpack (expand cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hi := ih (List.pairwise_cons.mp hp).2
    rw [expand_cons]
    rcases c with ⟨_|_, w⟩
    · have he : block (false,w) = [w] := rfl
      rw [he, List.singleton_append]
      cases hs : expand cs with
      | nil =>
        rw [hs] at hi
        simp [unpack] at hi
        simp [unpack, ← hi]
      | cons y l =>
        have hym : y ∈ expand cs := by simp [hs]
        obtain ⟨d,hd,hy⟩ := List.mem_flatMap.mp hym
        have hb := (block_bounds hy).2
        have ha := (List.pairwise_cons.mp hp).1 d hd
        simp [apart, low] at ha
        have hn : ¬ w ≤ y+1 := by omega
        simp only [unpack, hn, if_false]
        rw [hs] at hi
        rw [hi]
    · change unpack ((high (true,w) :: low (true,w) :: []) ++ expand cs) = (true,w) :: cs
      have ha : high (true,w) ≤ low (true,w) + 1 := by simp [high,low]; omega
      have hb : high (true,w) + low (true,w) = w := by simp [high,low]; omega
      simp [unpack, ha, hb, hi]

lemma forbidden_pair {xs ys : List ℕ} (h : Packed 1 xs ys [(true,2),(false,3)]) : False := by
  cases h with
  | green hv hr ht =>
    cases ht with
    | @red _ x _ _ _ _ hv' hr' ht' =>
      have := hr x (by simp)
      omega

lemma forbidden_doubles {xs ys : List ℕ} (h : Packed 1 xs ys [(true,2),(true,4)])
    (hy : ys.Pairwise (· < ·)) : False := by
  cases h with
  | green hv hr ht =>
    cases ht with
    | @green _ y _ _ _ _ hv' hr' ht' =>
      have := (List.pairwise_cons.mp hy).1 y (by simp)
      omega

lemma forbidden_overlap {k : ℕ} {ts : List Cluster}
    (h : ((false,k) :: (true,2*k+1) :: ts).Pairwise apart) : False := by
  have ha := (List.pairwise_cons.mp h).1 (true,2*k+1) (by simp)
  simp [apart, high, low] at ha
  omega

lemma missing_rows (n : ℕ) (hn : 3 < n) : ∃ l : List ℕ, GoodRows l ∧ l.sum = n ∧
    (∀ z, List.count z l < 3) ∧ ∀ xs ys cs, Packed 1 xs ys cs → xs.Pairwise (· ≤ ·) →
      ys.Pairwise (· < ·) → expand cs.reverse ≠ l := by
  have decode (l : List ℕ) (cs : List Cluster) (hs : cs.Pairwise apart) (he : expand cs.reverse = l) :
      cs = (unpack l).reverse := by
    have hu := unpack_expand (List.pairwise_reverse.mpr hs : cs.reverse.Pairwise (fun a b => apart b a))
    rw [he] at hu
    simpa using congrArg List.reverse hu.symm
  by_cases hh : n < 8
  · interval_cases n
    · refine ⟨[2,1,1], by simp [GoodRows], rfl, ?_, ?_⟩
      · intro z; simp [List.count_cons]; split_ifs <;> simp_all <;> omega
      · intro xs ys cs hp hx hy he
        have hs := packed_apart hp hx hy
        rw [decode _ _ hs he] at hs
        exact forbidden_overlap (k := 1) (ts := []) hs
    · refine ⟨[3,1,1], by simp [GoodRows], rfl, ?_, ?_⟩
      · intro z; simp [List.count_cons]; split_ifs <;> simp_all <;> omega
      · intro xs ys cs hp hx hy he
        rw [decode _ _ (packed_apart hp hx hy) he] at hp
        exact forbidden_pair hp
    · refine ⟨[2,2,1,1], by simp [GoodRows], rfl, ?_, ?_⟩
      · intro z; simp [List.count_cons]; split_ifs <;> simp_all <;> omega
      · intro xs ys cs hp hx hy he
        rw [decode _ _ (packed_apart hp hx hy) he] at hp
        exact forbidden_doubles hp hy
    · refine ⟨[3,2,2], by simp [GoodRows], rfl, ?_, ?_⟩
      · intro z; simp [List.count_cons]; split_ifs <;> simp_all <;> omega
      · intro xs ys cs hp hx hy he
        have hs := packed_apart hp hx hy
        rw [decode _ _ hs he] at hs
        exact forbidden_overlap (k := 2) (ts := []) hs
  · refine ⟨[n-4,2,1,1], ?_, by simp; omega, ?_, ?_⟩
    · simp [GoodRows]; omega
    · intro z
      simp [List.count_cons]
      split_ifs <;> simp_all <;> omega
    · intro xs ys cs hp hx hy he
      have hs := packed_apart hp hx hy
      rw [decode _ _ hs he] at hs
      have hg : ¬ n-4 ≤ 2+1 := by omega
      simp [unpack, hg] at hs
      have hb := hs.1.1
      simp [apart, high, low] at hb

lemma partOf_count {n : ℕ} {l : List ℕ} (hl : GoodRows l) (hw : l.sum = n)
    (hc : ∀ z, List.count z l < 3) : partOf l hl hw ∈ Nat.Partition.countRestricted n 3 := by
  simp only [Nat.Partition.countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
  intro z hz
  change Multiset.count z (l : Multiset ℕ) < 3
  simpa using hc z

lemma have_packed {n : ℕ} (p : {p : Nat.Partition n // IsBasis p}) :
    ∃ ds cs, build ds = toRows p.val ∧ ds.map axis = ds ∧
      Packed 1 (choices ds false) (choices ds true) cs := by
  obtain ⟨ds,hd,ha⟩ := basis_build p.property
  obtain ⟨cs,hc⟩ := packed_exists 1 _ _ (choices_order ds).1 (choices_order ds).2.1
  exact ⟨ds,cs,hd,ha,hc⟩

lemma packed_to_weight {ds cs} (h : Packed 1 (choices ds false) (choices ds true) cs) :
    (expand cs.reverse).sum = (build ds).sum := by
  have hl := (packed_data h).1.trans (choices_size ds).1
  have hw := (packed_data h).2
  simp only [Nat.mul_one] at hw
  rw [expand_weight, List.map_reverse, List.sum_reverse, (build_weight ds).2, ← hl, ← (choices_size ds).2]
  omega

lemma packed_to_partition {n : ℕ} {ds cs} (h : Packed 1 (choices ds false) (choices ds true) cs)
    (hw : (build ds).sum = n) : ∃ p ∈ Nat.Partition.countRestricted n 3, toRows p = expand cs.reverse := by
  have ho := choices_order ds
  have hs : cs.reverse.Pairwise (fun a b => apart b a) := List.pairwise_reverse.mpr (packed_apart h ho.1 ho.2.1)
  have hg := expand_good hs (fun c hc => packed_pos h (by decide) ho.2.2 c (List.mem_reverse.mp hc))
  have hm := (packed_to_weight h).trans hw
  exact ⟨partOf _ hg hm, partOf_count hg hm (expand_count hs), toRows_partOf hg hm⟩

end OMA.S_oeis_a350636

open OMA.S_oeis_a350636

theorem OMA.solution : type_of% @OMA.S_oeis_a350636.main := by
  classical
  intro n hn
  change basisCount n < (Nat.Partition.restricted n (fun d => ¬ 3 ∣ d)).card
  rw [Nat.Partition.card_restricted_eq_card_countRestricted n (by decide), ← Fintype.card_coe]
  rw [basisCount, ← Fintype.card_subtype]
  choose ds cs hd ha hc using (have_packed (n := n))
  have he p := packed_to_partition (hc p) ((congrArg List.sum (hd p)).trans (toRows_sum p.val))
  choose f hf hp using he
  let F : {p : Nat.Partition n // IsBasis p} → ↥(Nat.Partition.countRestricted n 3) := fun p => ⟨f p, hf p⟩
  refine Fintype.card_lt_of_injective_not_surjective F ?_ ?_
  · intro p q h
    have hh : expand (cs p).reverse = expand (cs q).reverse := by
      rw [← hp p, ← hp q]
      exact congrArg (fun r : ↥(Nat.Partition.countRestricted n 3) => toRows r.val) h
    have hs p : (cs p).reverse.Pairwise (fun a b => apart b a) :=
      List.pairwise_reverse.mpr (packed_apart (hc p) (choices_order (ds p)).1 (choices_order (ds p)).2.1)
    have hr : cs p = cs q := List.reverse_inj.mp ((unpack_expand (hs p)).symm.trans ((congrArg unpack hh).trans (unpack_expand (hs q))))
    have hq : Packed 1 (choices (ds q) false) (choices (ds q) true) (cs p) := by rw [hr]; exact hc q
    have hi := packed_inv (hc p) hq
    have hds := choices_inv (ha p) (ha q) hi.1 hi.2
    apply Subtype.ext
    apply Nat.Partition.ext
    rw [← toRows_parts p.val, ← toRows_parts q.val, ← hd p, ← hd q, hds]
  · intro hsur
    obtain ⟨l,hl,hw,hcount,hmiss⟩ := missing_rows n hn
    obtain ⟨p,hp'⟩ := hsur ⟨partOf l hl hw, partOf_count hl hw hcount⟩
    refine hmiss _ _ _ (hc p) (choices_order (ds p)).1 (choices_order (ds p)).2.1 ?_
    rw [← hp p]
    exact (congrArg (fun r : ↥(Nat.Partition.countRestricted n 3) => toRows r.val) hp').trans (toRows_partOf hl hw)
