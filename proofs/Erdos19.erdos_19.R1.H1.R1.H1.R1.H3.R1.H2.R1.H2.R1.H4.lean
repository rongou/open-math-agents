import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Step proof for Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4 (n = 13, |⋃ L₃| = 10, ∃ b, 5 ≤ |b|).
-/

open Finset
open scoped Classical

namespace E19Cert13_w10_H4

def encode13 (A : Finset (Fin 13)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode13 (mask : Nat) : Finset (Fin 13) :=
  univ.filter (fun i => mask.testBit i.val)

def count13 (mask : Nat) : Nat := mask.bitIndices.length

theorem testBit_encode13_nat (A : Finset (Fin 13)) (j : Nat) :
    (encode13 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode13]
  | @insert a A ha ih =>
    rw [show encode13 (insert a A) = 2 ^ a.val ||| encode13 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode13 (A : Finset (Fin 13)) (i : Fin 13) :
    (encode13 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode13_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem encode13_lt_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 10) :
    encode13 A < 1024 := by
  change encode13 A < 2 ^ 10
  induction A using Finset.induction_on with
  | empty => simp [encode13]
  | @insert a A ha ih =>
    rw [show encode13 (insert a A) = 2 ^ a.val ||| encode13 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

theorem decode13_dom {mask : Nat} (hlt : mask < 1024) :
    ∀ x ∈ decode13 mask, x.val < 10 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ x.val)))
  rw [this] at ht; contradiction

theorem decode13_encode13 (A : Finset (Fin 13)) : decode13 (encode13 A) = A := by
  ext i; simp [decode13, testBit_encode13]

theorem encode13_injective : Function.Injective encode13 := by
  intro A B eq; simpa only [decode13_encode13] using congrArg decode13 eq

theorem encode13_decode13 {mask : Nat} (lt : mask < 8192) : encode13 (decode13 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode13_nat]
  by_cases hj : j < 13
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

theorem encode13_inter (A B : Finset (Fin 13)) : encode13 (A ∩ B) = encode13 A &&& encode13 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode13_nat, testBit_encode13_nat, testBit_encode13_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

theorem count13_encode13 (A : Finset (Fin 13)) : count13 (encode13 A) = A.card := by
  have eq : (encode13 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode13_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count13, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode13_eq_zero (A : Finset (Fin 13)) : encode13 A = 0 ↔ A = ∅ := by
  have zero : encode13 (∅ : Finset (Fin 13)) = 0 := rfl
  rw [← zero, encode13_injective.eq_iff]

theorem inter13_nonzero_iff (A B : Finset (Fin 13)) :
    (encode13 A &&& encode13 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode13_inter, ne_eq, encode13_eq_zero, nonempty_iff_ne_empty]

theorem encode13_pair (i j : Fin 13) (hne : i ≠ j) : encode13 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode13, fold_insert, hne]

theorem pair13_mask_iff (A : Finset (Fin 13)) :
    A.card = 2 ↔ ∃ i j : Fin 13, i < j ∧ encode13 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode13_pair i j hn⟩
    · exact ⟨j, i, hi, (encode13_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode13_injective (e.trans (encode13_pair i j lo.ne).symm)
    rw [eq, card_pair lo.ne]

def clearBit (x : Nat) : Nat := x &&& (x - 1)

theorem count13_clear (x : Nat) : count13 (clearBit x) = count13 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count13, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count13, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count13, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count13, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

theorem count13_zero_iff (x : Nat) : count13 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count13]

theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count13 x ≤ 1 := by
  rw [beq_iff_eq, ← count13_zero_iff, count13_clear]; omega

def eligible13 (F : Finset (Finset (Fin 13))) (A : Finset (Fin 13)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def stateOf13 (blocks : List Nat) : Finset (Finset (Fin 13)) :=
  blocks.toFinset.image decode13

def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (b &&& u) == 0)

def allPairs13 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,4097,6,10,18,34,66,130,258,514,1026,2050,4098,12,20,36,68,132,260,516,1028,2052,4100,24,40,72,136,264,520,1032,2056,4104,48,80,144,272,528,1040,2064,4112,96,160,288,544,1056,2080,4128,192,320,576,1088,2112,4160,384,640,1152,2176,4224,768,1280,2304,4352,1536,2560,4608,3072,5120,6144]

theorem mem_allPairs13 (i j : Fin 13) (hij : i < j) :
    (2 ^ i.val ||| 2 ^ j.val) ∈ allPairs13 := by
  revert i j hij; decide

def popM (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1) + ((x >>> 8) &&& 1) + ((x >>> 9) &&& 1)

set_option maxHeartbeats 16000000 in
theorem popM_eq_count13 (x : Nat) (hx : x < 1024) : popM x = count13 x := by
  have hall : (List.range 1024).all (fun t => popM t == count13 t) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall x (List.mem_range.mpr hx))

def candOfSize : Nat → List Nat
  | 3 => [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448,515,517,518,521,522,524,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,656,672,704,769,770,772,776,784,800,832,896]
  | 4 => [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480,519,523,525,526,531,533,534,537,538,540,547,549,550,553,554,556,561,562,564,568,579,581,582,585,586,588,593,594,596,600,609,610,612,616,624,643,645,646,649,650,652,657,658,660,664,673,674,676,680,688,705,706,708,712,720,736,771,773,774,777,778,780,785,786,788,792,801,802,804,808,816,833,834,836,840,848,864,897,898,900,904,912,928,960]
  | 5 => [31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,369,370,372,376,391,395,397,398,403,405,406,409,410,412,419,421,422,425,426,428,433,434,436,440,451,453,454,457,458,460,465,466,468,472,481,482,484,488,496,527,535,539,541,542,551,555,557,558,563,565,566,569,570,572,583,587,589,590,595,597,598,601,602,604,611,613,614,617,618,620,625,626,628,632,647,651,653,654,659,661,662,665,666,668,675,677,678,681,682,684,689,690,692,696,707,709,710,713,714,716,721,722,724,728,737,738,740,744,752,775,779,781,782,787,789,790,793,794,796,803,805,806,809,810,812,817,818,820,824,835,837,838,841,842,844,849,850,852,856,865,866,868,872,880,899,901,902,905,906,908,913,914,916,920,929,930,932,936,944,961,962,964,968,976,992]
  | _ => []

def candsLe (ms : Nat) : List Nat :=
  (if 5 ≤ ms then candOfSize 5 else []) ++
  (if 4 ≤ ms then candOfSize 4 else []) ++
  (if 3 ≤ ms then candOfSize 3 else [])

def checkSizeList (k : Nat) : Nat → Nat → List Nat → Bool
  | _, 0, _ => true
  | cur, rem + 1, xs =>
      if popM cur == k then
        match xs with
        | y :: ys => (y == cur) && checkSizeList k (cur + 1) rem ys
        | [] => false
      else
        checkSizeList k (cur + 1) rem xs

theorem checkSizeList_mem (k start len : Nat) (xs : List Nat)
    (h : checkSizeList k start len xs = true) (x : Nat)
    (hlo : start ≤ x) (hhi : x < start + len) (hk : popM x = k) : x ∈ xs := by
  induction len generalizing start xs with
  | zero => omega
  | succ n ih =>
    unfold checkSizeList at h
    by_cases hcur : popM start = k
    · rw [if_pos (beq_iff_eq.mpr hcur)] at h
      cases xs with
      | nil => simp at h
      | cons y ys =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        by_cases hxs : x = start
        · subst hxs; rw [h.1]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih (start + 1) ys h.2 (by omega) (by omega))
    · rw [if_neg (mt beq_iff_eq.mp hcur)] at h
      by_cases hxs : x = start
      · subst hxs; exact absurd hk hcur
      · exact ih (start + 1) xs h (by omega) (by omega)

set_option maxHeartbeats 8000000 in
private theorem check_cand_3 : checkSizeList 3 0 1024 (candOfSize 3) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem check_cand_4 : checkSizeList 4 0 1024 (candOfSize 4) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem check_cand_5 : checkSizeList 5 0 1024 (candOfSize 5) = true := by decide +kernel

theorem mem_candOfSize (x : Nat) (hlt : x < 1024) (h3 : 3 ≤ popM x) (hmax : popM x ≤ 5) :
    x ∈ candOfSize (popM x) := by
  generalize hk : popM x = k at h3 hmax ⊢
  interval_cases k
  · exact checkSizeList_mem 3 0 1024 (candOfSize 3) check_cand_3 x (Nat.zero_le _) hlt hk
  · exact checkSizeList_mem 4 0 1024 (candOfSize 4) check_cand_4 x (Nat.zero_le _) hlt hk
  · exact checkSizeList_mem 5 0 1024 (candOfSize 5) check_cand_5 x (Nat.zero_le _) hlt hk

theorem mem_candsLe (x ms : Nat) (hlt : x < 1024)
    (h3 : 3 ≤ popM x) (hle : popM x ≤ ms) (hmax : popM x ≤ 5) :
    x ∈ candsLe ms := by
  have hm := mem_candOfSize x hlt h3 hmax
  generalize hk : popM x = k at h3 hle hmax hm
  interval_cases k <;> simp [candsLe, hle, hm]

/- Relabeling Helpers on Fin 13 -/

theorem card_prefix_eq (k : Nat) (hk : k ≤ 13) :
    (Finset.univ.filter (fun i : Fin 13 => i.val < k)).card = k := by
  interval_cases k <;> decide

theorem card_le_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 10) :
    A.card ≤ 10 := by
  have hsub : A ⊆ Finset.univ.filter (fun i : Fin 13 => i.val < 10) :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom x hx⟩
  calc A.card ≤ (Finset.univ.filter (fun i : Fin 13 => i.val < 10)).card := Finset.card_le_card hsub
    _ = 10 := card_prefix_eq 10 (by decide)

theorem card_sdiff_sub {s t : Finset (Fin 13)} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

theorem relabel_support_lt (W : Finset (Fin 13)) (hW : W.card ≤ 10) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ x ∈ W, (e x).val < 10 := by
  let S : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < 10)
  have hS : S.card = 10 := card_prefix_eq 10 (by decide)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hW.trans_eq hS.symm)
  have hcomp_card : (Finset.univ \ W).card = (Finset.univ \ T).card := by
    rw [card_sdiff_sub (Finset.subset_univ W), card_sdiff_sub (Finset.subset_univ T), hTcard]
  have e1 : {x : Fin 13 // x ∈ W} ≃ {x : Fin 13 // x ∈ T} :=
    Fintype.equivOfCardEq (by simp [hTcard])
  have e2 : {x : Fin 13 // x ∉ W} ≃ {x : Fin 13 // x ∉ T} := by
    refine Fintype.equivOfCardEq ?_
    have hcW : Fintype.card {x : Fin 13 // x ∉ W} = (Finset.univ \ W).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have hcT : Fintype.card {x : Fin 13 // x ∉ T} = (Finset.univ \ T).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [hcW, hcT, hcomp_card]
  let e : Fin 13 ≃ Fin 13 :=
    (Equiv.sumCompl (· ∈ W)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e, ?_⟩
  intro x hx
  have hmem : e x ∈ T := by
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e1 ⟨x, hx⟩).property
  exact (Finset.mem_filter.mp (hTS hmem)).2

theorem relabel_support_and_block (W b : Finset (Fin 13)) (hbW : b ⊆ W) (hW : W.card ≤ 10) :
    ∃ e : Fin 13 ≃ Fin 13, (∀ x ∈ W, (e x).val < 10) ∧ (∀ x ∈ b, (e x).val < b.card) := by
  have hb_le : b.card ≤ 13 := le_trans (Finset.card_le_card (Finset.subset_univ b)) (by decide)
  have hb_le_W : b.card ≤ W.card := Finset.card_le_card hbW
  let P1 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < b.card)
  let P2 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => b.card ≤ i.val ∧ i.val < W.card)
  let P3 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => W.card ≤ i.val)
  have hP1 : P1.card = b.card := card_prefix_eq b.card hb_le
  have hP12_union : P1 ∪ P2 = Finset.univ.filter (fun i : Fin 13 => i.val < W.card) := by
    ext i; simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  have hP2 : P2.card = (W \ b).card := by
    have hu := Finset.card_union_of_disjoint hP12_disj
    rw [hP12_union, card_prefix_eq W.card (by omega), hP1] at hu
    rw [card_sdiff_sub hbW]; omega
  have hP3 : P3.card = (Finset.univ \ W).card := by
    have hP3eq : P3 = Finset.univ \ (P1 ∪ P2) := by
      ext i; rw [hP12_union]; simp only [P3, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hP3eq, card_sdiff_sub (Finset.subset_univ _), hP12_union,
      card_prefix_eq W.card (by omega), card_sdiff_sub (Finset.subset_univ W)]
  have e1 : ↥b ≃ ↥P1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP1])
  have e2 : ↥(W \ b) ≃ ↥P2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP2])
  have e3 : ↥(Finset.univ \ W) ≃ ↥P3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP3])
  let f : Fin 13 → Fin 13 := fun x =>
    if h1 : x ∈ b then (e1 ⟨x, h1⟩).val
    else if h2 : x ∈ W then (e2 ⟨x, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val
    else (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).val
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx1 : x ∈ b <;> by_cases hy1 : y ∈ b
    · simp only [f, dif_pos hx1, dif_pos hy1] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · by_cases hy2 : y ∈ W
      · simp only [f, dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        have h1 := (Finset.mem_filter.mp (e1 ⟨x, hx1⟩).property).2
        have h2 := (Finset.mem_filter.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩⟩).property).2
        rw [hxy] at h1; omega
      · simp only [f, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        have h1 := (Finset.mem_filter.mp (e1 ⟨x, hx1⟩).property).2
        have h3 := (Finset.mem_filter.mp (e3 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy2⟩⟩).property).2
        rw [hxy] at h1; omega
    · by_cases hx2 : x ∈ W
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        have h2 := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩⟩).property).2
        have h1 := (Finset.mem_filter.mp (e1 ⟨y, hy1⟩).property).2
        rw [hxy] at h2; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        have h3 := (Finset.mem_filter.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩⟩).property).2
        have h1 := (Finset.mem_filter.mp (e1 ⟨y, hy1⟩).property).2
        rw [hxy] at h3; omega
    · by_cases hx2 : x ∈ W <;> by_cases hy2 : y ∈ W
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        have h2 := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩⟩).property).2
        have h3 := (Finset.mem_filter.mp (e3 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy2⟩⟩).property).2
        rw [hxy] at h2; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        have h3 := (Finset.mem_filter.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩⟩).property).2
        have h2 := (Finset.mem_filter.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩⟩).property).2
        rw [hxy] at h3; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
  let e : Fin 13 ≃ Fin 13 := Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  have he_eq : ∀ x, e x = f x := fun _ => rfl
  refine ⟨e, ?_, ?_⟩
  · intro x hx
    rw [he_eq]
    by_cases h1 : x ∈ b
    · simp only [f, dif_pos h1]
      have := (Finset.mem_filter.mp (e1 ⟨x, h1⟩).property).2; omega
    · simp only [f, dif_neg h1, dif_pos hx]
      have := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, h1⟩⟩).property).2; omega
  · intro x hx
    rw [he_eq]; simp only [f, dif_pos hx]
    exact (Finset.mem_filter.mp (e1 ⟨x, hx⟩).property).2

/- Balanced Binary Tree for O(log N) State Lookup -/

inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node l r, idx =>
      if (idx &&& 1) == 0 then l.get? (idx >>> 1) else r.get? (idx >>> 1)

/- Permutations on Fin 10 extended to Fin 13 -/

def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode13 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0) |||
  (if (x &&& 512) != 0 then b9 else 0)

private theorem and_two_pow_ne_zero (x i : Nat) :
    ((x &&& (1 <<< i)) != 0) = x.testBit i := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : i = k
    · subst hik; simp [Bool.eq_false_iff.mpr hf]
    · simp [hik]
  · intro ht h0; have := congrArg (fun t => t.testBit i) h0
    simp [Nat.testBit_and, ht] at this

private theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 1024) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 10, x.testBit i = true ∧ pos i = j := by
  have bits (A : Finset (Fin 13)) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 13 => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
      simp
  rw [permuteM, bits]
  constructor
  · rintro ⟨i, hi, h2⟩
    have ht : x.testBit i.val = true := (mem_filter.mp hi).2
    have hlt : i.val < 10 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

theorem permuteMBits_eq (w x : Nat) (hx : x < 1024) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) x = permuteM (posM w) x := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testBit_permuteM _ _ _ hx]
  simp only [permuteMBits, Nat.testBit_or, Bool.or_eq_true,
    ite_mask_testBit x 0 1 _ j rfl,
    ite_mask_testBit x 1 2 _ j rfl,
    ite_mask_testBit x 2 4 _ j rfl,
    ite_mask_testBit x 3 8 _ j rfl,
    ite_mask_testBit x 4 16 _ j rfl,
    ite_mask_testBit x 5 32 _ j rfl,
    ite_mask_testBit x 6 64 _ j rfl,
    ite_mask_testBit x 7 128 _ j rfl,
    ite_mask_testBit x 8 256 _ j rfl,
    ite_mask_testBit x 9 512 _ j rfl]
  constructor
  · intro h; rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

theorem witness_equiv13 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)) = 1023) :
    ∃ e : Fin 13 ≃ Fin 13,
      (∀ i : Fin 13, i.val < 10 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 13, i.val < 10 → (e i).val < 10) := by
  have hlt_m : ∀ k < 10, posM w k < 10 := by
    intro k hk
    by_contra hge
    have hbit : (1023 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 10 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 10 → Fin 10 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (1023 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with (((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨9, by decide⟩, Fin.ext hk⟩
  let em : Fin 10 ≃ Fin 10 := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hem_eq : ∀ i : Fin 10, em i = f i := fun _ => rfl
  let g13 : Fin 13 → Fin 13 := fun i =>
    if hi : i.val < 10 then ⟨(em ⟨i.val, hi⟩).val, by have := (em ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hg_inj : Function.Injective g13 := by
    intro a b hab
    by_cases ha : a.val < 10 <;> by_cases hb : b.val < 10
    · simp only [g13, dif_pos ha, dif_pos hb] at hab
      have hval : (em ⟨a.val, ha⟩).val = (em ⟨b.val, hb⟩).val := congrArg (fun x : Fin 13 => x.val) hab
      have hfin : (⟨a.val, ha⟩ : Fin 10) = ⟨b.val, hb⟩ := em.injective (Fin.ext hval)
      exact Fin.ext (congrArg (fun x : Fin 10 => x.val) hfin)
    · simp only [g13, dif_pos ha, dif_neg hb] at hab
      have hlt := (em ⟨a.val, ha⟩).isLt; have hv := congrArg (fun x : Fin 13 => x.val) hab; simp at hv; omega
    · simp only [g13, dif_neg ha, dif_pos hb] at hab
      have hlt := (em ⟨b.val, hb⟩).isLt; have hv := congrArg (fun x : Fin 13 => x.val) hab; simp at hv; omega
    · simp only [g13, dif_neg ha, dif_neg hb] at hab; exact hab
  let e13 : Fin 13 ≃ Fin 13 := Equiv.ofBijective g13 ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  have he13_eq : ∀ i, e13 i = g13 i := fun _ => rfl
  refine ⟨e13, ?_, ?_⟩
  · intro i hi; rw [he13_eq]; simp only [g13, dif_pos hi, hem_eq, f]
  · intro i hi; rw [he13_eq]; simp only [g13, dif_pos hi]; exact (em ⟨i.val, hi⟩).isLt

theorem encode13_map_dom (A : Finset (Fin 13)) (e : Fin 13 ≃ Fin 13) (pos : Nat → Nat)
    (hdom : ∀ i ∈ A, i.val < 10)
    (hp : ∀ i : Fin 13, i.val < 10 → (e i).val = pos i.val) :
    encode13 (A.map e.toEmbedding) = permuteM pos (encode13 A) := by
  rw [encode13, fold_map, permuteM, decode13_encode13]
  apply fold_congr; intro i hi; simp [hp i (hdom i hi)]

/- 13-Color Linear Bitmask Verifier (4-bit Hex Packed) -/

def checkColorGo13 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | x :: xs, code, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12 =>
      let d := code &&& 15
      let next := code >>> 4
      match d with
      | 0  => (c0  &&& x) == 0 && checkColorGo13 xs next (c0  ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 1  => (c1  &&& x) == 0 && checkColorGo13 xs next c0 (c1  ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 2  => (c2  &&& x) == 0 && checkColorGo13 xs next c0 c1 (c2  ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 3  => (c3  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 (c3  ||| x) c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 4  => (c4  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 (c4  ||| x) c5 c6 c7 c8 c9 c10 c11 c12
      | 5  => (c5  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 (c5  ||| x) c6 c7 c8 c9 c10 c11 c12
      | 6  => (c6  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 (c6  ||| x) c7 c8 c9 c10 c11 c12
      | 7  => (c7  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 (c7  ||| x) c8 c9 c10 c11 c12
      | 8  => (c8  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 (c8  ||| x) c9 c10 c11 c12
      | 9  => (c9  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9  ||| x) c10 c11 c12
      | 10 => (c10 &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 c12
      | 11 => (c11 &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) c12
      | _  => (c12 &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (c12 ||| x)

def checkColor13 (blocks : List Nat) (col : Nat) : Bool :=
  checkColorGo13 (blocks ++ allPairs13.filter (quickFits blocks)) col 0 0 0 0 0 0 0 0 0 0 0 0 0

def getAcc13 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Nat) (k : Fin 13) : Nat :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else if k.val = 3 then c3 else if k.val = 4 then c4 else if k.val = 5 then c5 else if k.val = 6 then c6 else if k.val = 7 then c7 else if k.val = 8 then c8 else if k.val = 9 then c9 else if k.val = 10 then c10 else if k.val = 11 then c11 else c12

private theorem getAcc13_upd0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 (c0 ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨0, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨0, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 (c1 ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨1, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨1, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 (c2 ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨2, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨2, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 (c3 ||| x) c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨3, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨3, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 (c4 ||| x) c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨4, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨4, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 (c5 ||| x) c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨5, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨5, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 (c6 ||| x) c7 c8 c9 c10 c11 c12 k =
      if k = ⟨6, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨6, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 (c7 ||| x) c8 c9 c10 c11 c12 k =
      if k = ⟨7, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨7, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| x) c9 c10 c11 c12 k =
      if k = ⟨8, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨8, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| x) c10 c11 c12 k =
      if k = ⟨9, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨9, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 c12 k =
      if k = ⟨10, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨10, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) c12 k =
      if k = ⟨11, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨11, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (c12 ||| x) k =
      if k = ⟨12, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨12, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]

def colorOf13 (code i : Nat) : Fin 13 :=
  ⟨min 12 ((code >>> (4 * i)) &&& 15), by omega⟩

private theorem colorOf13_succ (code i : Nat) :
    colorOf13 code (i + 1) = colorOf13 (code >>> 4) i := by
  apply Fin.ext
  simp only [colorOf13]
  rw [show 4 * (i + 1) = 4 + 4 * i by omega, Nat.shiftRight_add]

private theorem land_or_zero_left {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (a &&& x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun t => t.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hx : x.testBit k <;> simp_all

private theorem land_or_zero_right {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (b &&& x) = 0 := by
  rw [Nat.or_comm] at h; exact land_or_zero_left h

private theorem checkColorGo13_step {xs : List Nat} {x next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Nat}
    {d : Fin 13}
    (hhead : (getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 d &&& x) = 0)
    (h1 : ∀ (i : Nat) (hi : i < xs.length),
      ((if colorOf13 next i = d then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 d ||| x
        else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 (colorOf13 next i)) &&& xs[i]) = 0)
    (h2 : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf13 next i = colorOf13 next j → (xs[i] &&& xs[j]) = 0) :
    (∀ (i : Nat) (hi : i < (x :: xs).length),
      (getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
        (if i = 0 then d else colorOf13 next (i - 1)) &&& (x :: xs)[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < (x :: xs).length) (hj : j < (x :: xs).length),
      i < j → (if i = 0 then d else colorOf13 next (i - 1)) = (if j = 0 then d else colorOf13 next (j - 1)) →
      ((x :: xs)[i] &&& (x :: xs)[j]) = 0) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa using hhead
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hspec := h1 i' hi'
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      split_ifs at hspec with heq
      · rw [heq]; exact land_or_zero_left hspec
      · exact hspec
  · intro i j hi hj hij hcol
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hcol
        have hspec := h1 j' hj'
        rw [if_pos hcol.symm] at hspec
        simpa [List.getElem_cons_zero, List.getElem_cons_succ] using land_or_zero_right hspec
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcol
        simpa [List.getElem_cons_succ] using h2 i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hcol

theorem checkColorGo13_spec (xs : List Nat) (code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Nat)
    (h : checkColorGo13 xs code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 = true) :
    (∀ (i : Nat) (hi : i < xs.length),
      (getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 (colorOf13 code i) &&& xs[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf13 code i = colorOf13 code j → (xs[i] &&& xs[j]) = 0) := by
  induction xs generalizing code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hcol_eq : ∀ i, colorOf13 code i =
        if i = 0 then ⟨min 12 (code &&& 15), by omega⟩ else colorOf13 (code >>> 4) (i - 1) := by
      intro i; cases i with
      | zero => simp [colorOf13]
      | succ k => simp [colorOf13_succ]
    simp only [hcol_eq]
    simp only [checkColorGo13] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨0, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd0]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨1, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd1]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨2, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd2]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨3, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd3]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨4, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd4]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨5, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd5]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨6, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd6]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨7, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd7]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨8, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd8]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨9, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd9]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨10, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd10]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨11, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd11]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd12 : 12 ≤ code &&& 15 := by
        have haux : ∀ n : Nat, (n = 0 → False) → (n = 1 → False) → (n = 2 → False) → (n = 3 → False) →
            (n = 4 → False) → (n = 5 → False) → (n = 6 → False) → (n = 7 → False) → (n = 8 → False) →
            (n = 9 → False) → (n = 10 → False) → (n = 11 → False) → 12 ≤ n := by
          intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
          by_contra hlt; have : n < 12 := by omega
          interval_cases n <;> simp_all
        exact haux (code &&& 15) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨12, by decide⟩ := by
        apply Fin.ext; exact Nat.min_eq_left hd12
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd12]; exact h1 i hi

theorem coloring_of_checkColor13 (blocks : List Nat) (col : Nat)
    (hlt : ∀ x ∈ blocks, x < 8192)
    (hchk : checkColor13 blocks col = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      eligible13 (stateOf13 blocks) A → eligible13 (stateOf13 blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let ms := blocks ++ allPairs13.filter (quickFits blocks)
  have hspec := (checkColorGo13_spec ms col 0 0 0 0 0 0 0 0 0 0 0 0 0 hchk).2
  have hmem : ∀ A, eligible13 (stateOf13 blocks) A → encode13 A ∈ ms := by
    intro A hA
    rcases hA with hF | ⟨hA2, hfit⟩
    · simp only [stateOf13, Finset.mem_image, List.mem_toFinset] at hF
      obtain ⟨x, hx, rfl⟩ := hF
      rw [encode13_decode13 (hlt x hx)]
      exact List.mem_append_left _ hx
    · obtain ⟨i, j, hij, heq⟩ := (pair13_mask_iff A).mp hA2
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨heq ▸ mem_allPairs13 i j hij, ?_⟩)
      rw [quickFits, List.all_eq_true]
      intro u hu
      rw [clearBit_zero_iff, ← encode13_decode13 (hlt u hu), ← encode13_inter, count13_encode13]
      exact hfit (decode13 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  let c : Finset (Fin 13) → Fin 13 := fun A => colorOf13 col (ms.idxOf (encode13 A))
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet heq
  have hmA : encode13 A ∈ ms := hmem A hA
  have hmB : encode13 B ∈ ms := hmem B hB
  let i := ms.idxOf (encode13 A)
  let j := ms.idxOf (encode13 B)
  have hi : i < ms.length := List.idxOf_lt_length_iff.mpr hmA
  have hj : j < ms.length := List.idxOf_lt_length_iff.mpr hmB
  have hgi : ms[i] = encode13 A := List.getElem_idxOf hi
  have hgj : ms[j] = encode13 B := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h
    apply hne
    apply encode13_injective
    have hms : ms[i] = ms[j] := by congr
    exact hgi.symm.trans (hms.trans hgj)
  have hdisj : (encode13 A &&& encode13 B) = 0 := by
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · rw [← hgi, ← hgj]; exact hspec i j hi hj hltij heq
    · rw [Nat.and_comm, ← hgi, ← hgj]; exact hspec j i hj hi hgtij heq.symm
  exact (inter13_nonzero_iff A B).mpr hmeet hdisj

/- Row & Transition Verification (polymorphic in tree for zero unfolding!) -/

structure Row where
  blocks : List Nat
  col : Nat
  exts : Nat

def minBlockSize (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => min acc (popM b)) 5

theorem le_minBlockSize (blocks : List Nat) (k : Nat) (hk : k ≤ 5)
    (hall : ∀ x ∈ blocks, k ≤ popM x) : k ≤ minBlockSize blocks := by
  have hgen : ∀ (l : List Nat) (init : Nat), k ≤ init →
      (∀ y ∈ l, k ≤ popM y) → k ≤ l.foldl (fun acc b => min acc (popM b)) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
      intro init hi ha
      exact ih (min init (popM a)) (le_min hi (ha a (List.mem_cons_self ..)))
        (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  exact hgen blocks 5 hk hall

def rowCands (blocks : List Nat) : List Nat :=
  (candsLe (minBlockSize blocks)).filter (quickFits blocks)

def rowsCount : Nat := 329

def checkOneExt (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 40
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)) == 1023 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false

def checkExts (tree : BTree Row) (blocks : List Nat) : List Nat → Nat → Bool
  | [], _ => true
  | b :: bs, packed => checkOneExt tree blocks b (packed &&& 0xfffffffffffff) && checkExts tree blocks bs (packed >>> 52)

theorem checkExts_mem (tree : BTree Row) (blocks : List Nat) (bs : List Nat) (packed : Nat)
    (h : checkExts tree blocks bs packed = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt tree blocks b code = true := by
  induction bs generalizing packed with
  | nil => simp at hb
  | cons x xs ih =>
    simp only [checkExts, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact ⟨packed &&& 0xfffffffffffff, h.1⟩
    · exact ih (packed >>> 52) h.2 hmem

def checkRow (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 1024) &&
  checkColor13 r.blocks r.col &&
  checkExts tree r.blocks (rowCands r.blocks) r.exts

def checkIdx (tree : BTree Row) (idx : Nat) : Bool :=
  match tree.get? idx with
  | none => false
  | some r => checkRow tree r

def checkRange (tree : BTree Row) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx tree start && checkRange tree (start + 1) n

theorem checkRange_mem {tree : BTree Row} {start len idx : Nat}
    (h : checkRange tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

/- Generic Soundness & Descending Induction (abstract over `tree`, fast elaboration!) -/

private theorem get?_some_of_lt {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) : ∃ row, tree.get? idx = some row := by
  have h := hall idx hidx
  unfold checkIdx at h
  cases hget : tree.get? idx with
  | none => simp [hget] at h
  | some r => exact ⟨r, rfl⟩

private theorem row_colored {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      eligible13 (stateOf13 row.blocks) A → eligible13 (stateOf13 row.blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have h := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact coloring_of_checkColor13 row.blocks row.col
    (fun x hx => lt_trans (h.1.1 x hx) (by decide : 1024 < 8192)) h.1.2

private theorem step_of_checked {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 13)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 5)
    (hBdom : ∀ x ∈ B, x.val < 10)
    (hBmin : ∀ U ∈ stateOf13 row.blocks, B.card ≤ U.card)
    (hBfit : ∀ U ∈ stateOf13 row.blocks, (B ∩ U).card ≤ 1) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 13 ≃ Fin 13),
      (∀ x : Fin 13, x.val < 10 → (e x).val < 10) ∧
      stateOf13 dst.blocks = (insert B (stateOf13 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 1024 := hrow.1.1
  have hbm_lt : encode13 B < 1024 := encode13_lt_of_dom hBdom
  have hb_pop : popM (encode13 B) = B.card := (popM_eq_count13 _ hbm_lt).trans (count13_encode13 B)
  have hb_le_min : popM (encode13 B) ≤ minBlockSize row.blocks := by
    rw [hb_pop]
    apply le_minBlockSize row.blocks B.card hBmax
    intro u hu
    have hu_lt_m := hblks_lt u hu
    have hu_lt := lt_trans hu_lt_m (by decide : 1024 < 8192)
    have hmemU : decode13 u ∈ stateOf13 row.blocks :=
      Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩
    have hc := hBmin (decode13 u) hmemU
    rw [← count13_encode13 (decode13 u), encode13_decode13 hu_lt, ← popM_eq_count13 u hu_lt_m] at hc
    exact hc
  have hb_in_cand : encode13 B ∈ candsLe (minBlockSize row.blocks) :=
    mem_candsLe (encode13 B) (minBlockSize row.blocks) hbm_lt (hb_pop ▸ hB3) hb_le_min (hb_pop ▸ hBmax)
  have hb_qfits : quickFits row.blocks (encode13 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := lt_trans (hblks_lt u hu) (by decide : 1024 < 8192)
    rw [clearBit_zero_iff, ← encode13_decode13 hu_lt, ← encode13_inter, count13_encode13]
    exact hBfit (decode13 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hb_rc : encode13 B ∈ rowCands row.blocks :=
    List.mem_filter.mpr ⟨hb_in_cand, hb_qfits⟩
  obtain ⟨code, hcode⟩ := checkExts_mem tree row.blocks (rowCands row.blocks) row.exts hrow.2 (encode13 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 40) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv13 code hmask_eq
        have hdst_row := hall (code >>> 40) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 1024 := hdst_row.1.1
        refine ⟨code >>> 40, hdest_lt, dst, hgd, e, he_dom, ?_⟩
        ext X
        simp only [stateOf13, Finset.mem_image, List.mem_toFinset, Finset.mem_insert]
        constructor
        · rintro ⟨y, hy_dst, rfl⟩
          have hy_img := hcode.2 y hy_dst
          obtain ⟨u, hu_cons, huy⟩ := List.mem_map.mp hy_img
          rcases List.mem_cons.mp hu_cons with rfl | hu_row
          · refine ⟨B, Or.inl rfl, ?_⟩
            apply encode13_injective
            rw [encode13_map_dom B e (posM code) hBdom he_pos,
              ← permuteMBits_eq code (encode13 B) hbm_lt, huy,
              encode13_decode13 (lt_trans (hdst_lt y hy_dst) (by decide : 1024 < 8192))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode13 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode13_injective
            rw [encode13_map_dom (decode13 u) e (posM code) (decode13_dom hu_lt) he_pos,
              encode13_decode13 (lt_trans hu_lt (by decide : 1024 < 8192)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode13_decode13 (lt_trans (hdst_lt y hy_dst) (by decide : 1024 < 8192))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · subst A
            have hm : permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (encode13 B) ∈ dst.blocks :=
              hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (encode13 B), hm, ?_⟩
            apply encode13_injective
            rw [encode13_decode13 (lt_trans (hdst_lt _ hm) (by decide : 1024 < 8192)),
              permuteMBits_eq code (encode13 B) hbm_lt,
              encode13_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm : permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) u ∈ dst.blocks :=
              hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) u, hm, ?_⟩
            apply encode13_injective
            rw [encode13_decode13 (lt_trans (hdst_lt _ hm) (by decide : 1024 < 8192)),
              permuteMBits_eq code u hu_lt,
              encode13_map_dom (decode13 u) e (posM code) (decode13_dom hu_lt) he_pos,
              encode13_decode13 (lt_trans hu_lt (by decide : 1024 < 8192))]
      · contradiction
  · contradiction

private theorem reaches_descending_from_seed {tree : BTree Row}
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    (J : Finset (Finset (Fin 13))) (J0 : Finset (Finset (Fin 13)))
    (hJ0_sub : J0 ⊆ J)
    (hseed_eq : stateOf13 seedBlocks = J0)
    (hJ0_ge : ∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card)
    (hlarge : ∀ B ∈ J, 3 ≤ B.card)
    (hmax : ∀ B ∈ J \ J0, B.card ≤ 5)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 10)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 13 ≃ Fin 13),
      (∀ x : Fin 13, x.val < 10 → (g x).val < 10) ∧
      stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 13))),
      (J \ J0).card = k → J0 ⊆ J →
      (∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card) →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J \ J0, B.card ≤ 5) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 10) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 13 ≃ Fin 13),
        (∀ x : Fin 13, x.val < 10 → (g x).val < 10) ∧
        stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) from
    h (J \ J0).card J rfl hJ0_sub hJ0_ge hlarge hmax hdom hlin
  intro k
  induction k with
  | zero =>
    intro J hk hsub _ _ _ _ _
    have hJe : J = J0 := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx; by_contra hx0
      have : 0 < (J \ J0).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx0⟩⟩
      omega
    obtain ⟨r0, hr0⟩ := get?_some_of_lt hall hinit_lt
    have hr0b : r0.blocks = seedBlocks := by
      simp only [hr0, Option.map_some, Option.some.injEq] at hinit_get; exact hinit_get
    refine ⟨initIdx, hinit_lt, r0, hr0, Equiv.refl _, fun _ hx => hx, ?_⟩
    rw [hr0b, hseed_eq, hJe]
    ext X; simp
  | succ k ih =>
    intro J hk hsub hge hlarge hmax hdom hlin
    have hne : (J \ J0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hB_sd, hB_min_sd⟩ := Finset.exists_min_image (J \ J0) Finset.card hne
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hB_sd).1
    have hBJ0 : B ∉ J0 := (Finset.mem_sdiff.mp hB_sd).2
    let J' := J.erase B
    have hJ0_sub' : J0 ⊆ J' := fun x hx => Finset.mem_erase.mpr ⟨fun heq => hBJ0 (heq ▸ hx), hsub hx⟩
    have hsd_eq : J' \ J0 = (J \ J0).erase B := by
      ext x; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hk' : (J' \ J0).card = k := by
      rw [hsd_eq, Finset.card_erase_of_mem hB_sd, hk]; rfl
    have hJ'_sub : J' ⊆ J := Finset.erase_subset B J
    obtain ⟨idx, hidx, row, hget, g, hg_dom, hstate⟩ :=
      ih J' hk' hJ0_sub'
        (fun X hX U hU => hge X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX) U hU)
        (fun X hX => hlarge X (hJ'_sub hX))
        (fun X hX => hmax X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX))
        (fun X hX => hdom X (hJ'_sub hX))
        (fun A hA C hC => hlin A (hJ'_sub hA) C (hJ'_sub hC))
    let Bg := B.map g.toEmbedding
    have hBg3 : 3 ≤ Bg.card := by simp only [Bg, Finset.card_map]; exact hlarge B hBJ
    have hBg_max : Bg.card ≤ 5 := by simp only [Bg, Finset.card_map]; exact hmax B hB_sd
    have hBg_dom : ∀ x ∈ Bg, x.val < 10 := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; exact hg_dom y (hdom B hBJ y hy)
    have hBg_min : ∀ U ∈ stateOf13 row.blocks, Bg.card ≤ U.card := by
      intro U hU; rw [hstate] at hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      simp only [Bg, Finset.card_map]
      by_cases hV0 : V ∈ J0
      · exact hge B hB_sd V hV0
      · exact hB_min_sd V (Finset.mem_sdiff.mpr ⟨hJ'_sub hV, hV0⟩)
    have hBg_fit : ∀ U ∈ stateOf13 row.blocks, (Bg ∩ U).card ≤ 1 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hBV : B ≠ V := (Finset.ne_of_mem_erase hV).symm
      rw [show Bg ∩ V.map g.toEmbedding = (B ∩ V).map g.toEmbedding from (Finset.map_inter B V).symm,
        Finset.card_map]
      exact hlin B hBJ V (hJ'_sub hV) hBV
    obtain ⟨dest, hdest, dst, hgdst, e, he_dom, hdest_state⟩ :=
      step_of_checked hall hidx hget Bg hBg3 hBg_max hBg_dom hBg_min hBg_fit
    refine ⟨dest, hdest, dst, hgdst, g.trans e, fun x hx => he_dom (g x) (hg_dom x hx), ?_⟩
    rw [hdest_state, hstate, ← Finset.image_insert, Finset.image_image]
    have hJeq : insert B J' = J := Finset.insert_erase hBJ
    rw [← hJeq, Finset.image_insert, Finset.image_insert]
    have htrans : g.toEmbedding.trans e.toEmbedding = (g.trans e).toEmbedding := rfl
    simp only [Function.comp_def, Finset.map_map, htrans]

/- Certified Data Tree -/

private def subTree_0 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31],0x8453b22c3490c7bc9b012ba98765621a83741765a843730651a256790a31a4819560b,0x9210987654300921908765430092198076543008219870654300821987605430082198765043008219876540300821987654300092910876543009291807654300829187065430082918760543008291876504300829187654030082918765430009298107654300829817065430082981760543008298176504300829817654030082981765430008298710654300829871605430082987165043008298716540300829871654300099210876543009921807654300892187065430089218760543008921876504300892187654030089218765430009928107654300892817065430089281760543008928176504300892817654030089281765430008928710654300892871605430089287165043008928716540300892871654300099821076543008982170654300898217605430089821765043008982176540300898217654300089827106543008982716054300898271650430089827165403008982716543000898721065430089872160543008987216504300898721654030089872165430007321098765400732190876540063219807654006321987065400632198760540063219876504006321987654000732910876540063291807654006329187065400632918760540063291876504006329187654000632981076540063298170654006329817605400632981765040063298176540007392108765400639218076540063921870654006392187605400639218765040063921876540006392810765400639281706540063928176054006392817650400639281765400063982107654006398217065400639821760540063982176504006398217654000793210876540069321807654006932187065400693218760540069321876504006932187654000693281076540069328170654006932817605400693281765040069328176540006938210765400693821706540069382176054006938217650400693821765400069832107654006983217065400698321760540069832176504006983217654000598765432100048765904321004876594032100487659430210048765943201004876594321000487695043210048769540321004876954302100487695432010048769543210004879650432100487965403210048796543021004879654320100487965432100048976504321004897654032100489765430210048976543201004897654321000498765043210049876540321004987654302100498765432010049876543210⟩) (.leaf ⟨[13,22,81,138,289,546,964],0xbaa39c189b77c63456912483c727346b89892a651785607895cbaabc,0x1215978601423121958761043212b894710652312b98741605321319867210543⟩)) (.leaf ⟨[19,37,73,270,496,642],0x7ba8295c83c074b6093513146683450c152b6c809158240568a279ab,0xc432987654100c349836751200c349863715200c249867325100c24987635210⟩)) (.node (.node (.leaf ⟨[19,37,73,910],0xbac395984b7326a796152480874b2513763ca1425c2514ba801320b76,0x756982174350075698271453007569872154300759682174350075968271453007596872154300759862174350075986271453007598672154300789873216540074987326541007498736251400749876321540⟩) (.leaf ⟨[28,37,50,70,73,138,145,259,992],0x9ba019ab8127c363c526435b74356985267a581767084c9ba9abc,0x0⟩)) (.leaf ⟨[22,25,37,106,131,321,908],0xbac291584b724685735b4c364579a8ac3982b571ab69076c89abc,0x110987361542010f987621543010c958721643010c98437165201089847316520⟩))) (.node (.node (.node (.leaf ⟨[11,53,966],0x9ba1890b8367276705b2148c4370151304986a452cc4132a30218ca9b,0x3c498726053103c498762053103c948726053103c948762053103c984726053103c984762053103c987426053103c9874620531⟩) (.leaf ⟨[11,22,49,76,133,321,546,920],0xbaab9c281c734658235947954c793b87245c5617a9680768b9aabc,0x13f968724513014398543671201389853764201⟩)) (.leaf ⟨[11,21,134,248,289,577],0xba1899782c5743536b76533b4656437c892a14cb4210a7bc210bc40675,0xf754198763200ea43976182500ea43976815200f332976581400f332976854100e939862571400e939862754100df49867253100df49867521300e993826571400e993826754100df94876253100df9487652130⟩)) (.node (.leaf ⟨[14,21,35,73,914],0x8ba1794283972c6b0874503c106492503c768bab2314566513c30291aab79,0xab79842635100aa69847530210a5698735142009669873540210ab97842635100aa96847530210a5968735142009696873540210ab98742635100aa98647530210a5986735142009698673540210a998763254100a898753641200a39876431520⟩) (.leaf ⟨[11,28,37,70,145,488,770],0x9ba3797088b7551601356c24ab90483cac2b942510786401574233819,0x12469487530211286985734012120598476321012169785240311139786524301⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,505],0x251ba967b836074b86094590a4a8631c32457680c521043867837019,0x25429876503102542987653010254928765031025492876530102549827650310254982765301025498726503102549872653010254987625031025498762530102549876520310254987652301⟩) (.leaf ⟨[22,35,81,108,133,265,522,944],0x1bac292384b7346b5c8c59547835ba725b56179869076ac89abc,0x13596827534101329853764210⟩)) (.leaf ⟨[21,41,70,138,496,771],0x9ba7b9c78a8724c63305c21456234b5753284679051481405869caab,0xc359368740120c359637804120c359873640210c359786304210d249867510320d09486751032⟩)) (.node (.leaf ⟨[14,21,41,195,818],0x5ba269418047121c675935ca72498c03a98b538246a0b6b1a905b031c7,0x89694857032108969487530210896984570321089698475302108996485703210899648753021089968457032108996847530210829857264031082985762043108298752640310829875620431⟩) (.leaf ⟨[19,37,73,134,266,496,540],0x5baa89168503724c63695190427380c12303410b27204bcba95186,0x1106497852310110694875321011067849523011106879453201⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,248],0x157240ba98c6a377c3a643b75a56b46b453098c25b780c9145798210b4c063a,0x5d876954321005d879654321005c769805421305c769850423105c769854032105b769843502105b769845320105b769854321005a795843602105a795846320105a795864321005a798543602105a798546320105a798564321005969871543200596987514302059698754103205a975843602105a975846320105a975864321005a978543602105a978546320105a9785643210059968715432005996875143020599687541032⟩) (.leaf ⟨[7,42,49,73,84,146,268,992],0xcba1099b8a172566357243584356c37268948176a56087bca9b9abc,0x1417895610432⟩)) (.leaf ⟨[14,19,37,73,385,752],0xba239198bab74562c6545c43723654ba372465b9841576a968078c9abc,0xf394857613200f394875631200f394876532100e494726831500e494728635100e494762813500e494782653100e494768215300e49478625130⟩)) (.node (.leaf ⟨[11,21,162,324,632],0x9bac09a182027532b693c547845c673b813276895418679a45067a89acbbc,0xb894387652100b752986743010a252978461300b759268470310a259287643100a139876541020af92468071530af94286705130b6921876543009e92871654300a7928761540309e98217563400a79826751043⟩) (.leaf ⟨[7,25,42,52,193,322,908],0x1ba0c934848792617352cb42543ac7893cab286715985607986ba9abc,0x12c978326540112c98736254101187986254310118789652430111594871653201159847615302⟩))))

private def subTree_1 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[63],0xc0420c51241253cba98769876345ab3567445ba98376ab8928967ba16789ab0c,0xe210987654300e219087654300d219807654300d219870654300d219876054300d219876504300d219876540300d219876543000e291087654300d291807654300d291870654300d291876054300d291876504300d291876540300d291876543000d298107654300d298170654300d298176054300d298176504300d298176540300d298176543000e921087654300d921807654300d921870654300d921876054300d921876504300d921876540300d921876543000d928107654300d928170654300d928176054300d928176504300d928176540300d928176543000d982107654300d982170654300d982176054300d982176504300d982176540300d982176543000c321098765400b321908765400b321980765400b321987065400b321987605400b321987650400b321987654000b329108765400b329180765400b329187065400b329187605400b329187650400b329187654000b392108765400b392180765400b392187065400b392187605400b392187650400b392187654000b932108765400b932180765400b932187065400b932187605400b932187650400b932187654000a432109876500a432190876500a432198076500a432198706500a432198760500a4321987650⟩) (.leaf ⟨[19,28,41,69,134,290,968],0xcba019a481974b6325467234658a987378256c65178956087bcba9abc,0x13178963154201297986254031130986730542112e9875416320⟩)) (.leaf ⟨[21,26,38,41,195,844],0x4ba8c90181574a5b6325b46c234569a8a63c982b7916c670ab789abc,0xbe79680534210be79685043210c769871054320be97680534210be97685043210c796871054320c698671054320c59876105432⟩)) (.node (.node (.leaf ⟨[7,41,82,924],0xcba529958207016a74195b48376406432482563b160527a70326851cc9,0x797983265410075498276531007549872563010799783265410075948276531007594872563010799873265410075984276531007598472563010779874265031⟩) (.leaf ⟨[28,37,50,70,73,131,273,522,992],0x4ba109a189b7c263c523456b76358985276a581767084b9ca9abc,0x0⟩)) (.leaf ⟨[14,21,67,137,289,562,964],0x1bac39248ac73b67654992436c453678ba892a5719b680758c9abc,0x10d957862143010d98743615201099874631520⟩))) (.node (.node (.node (.leaf ⟨[11,21,486],0x31ba95908cb279c4663751684235c2453687ba87c2978b1945a07689abc,0x4164987152300416498751320040639875421004169487152300416948751320040693875421004169847152300416984751320040698375421004169874152300416987451320040698735421003f598762143003e598762430103e598764203103d958762143003d985762143003d987562143003d9876521430⟩) (.leaf ⟨[21,26,35,100,134,265,584,944],0xba349ab8c27136549c5894a2735848257a6518c75607b86c99babc,0x143968357240113c9873564120⟩)) (.leaf ⟨[11,21,38,248,321,642],0xba21912838c7435687b5c6a345c673ab942675c8461978590768ba9abc,0xf645792863010f654978263100f554987623100f443986570210ee49836570210df39872654100e049785632010ee94385670120df93786254010e09487653210⟩)) (.node (.leaf ⟨[13,22,49,74,899],0x1ba489658c278c6a1026503199041237093645b83b27045a5418a304b2c61,0xac79865432100a6698470531209769857430120a66987450321097698753402109559867104320ac97865432100a6968470531209796857430120a69687450321097968753402109595867104320ac98765432100a6986470531209798657430120a69867450321097986753402109598567104320a99876543021⟩) (.leaf ⟨[11,21,50,76,97,134,920],0x3baa19cb84c7046325125438954c793b87254c68175b56087a699aabc,0x11b897365420111b897634502111b987365420111b9876345021⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,1016],0xcba8092189275b6a65694783172654ab8943176598ba34057689abcc,0x0⟩) (.leaf ⟨[19,28,37,42,70,73,385,752],0x7ba0193084127cb658c56984a243ac845279c561b7a69083b789abc,0x136978465132013697864531201369786543210⟩)) (.leaf ⟨[35,69,138,276,537,992],0xbac191b82c7926a9553487b8635c737256894517689a680794acbbc,0xd139876541020c298736154020c29786351042⟩)) (.node (.leaf ⟨[7,42,84,153,865],0x5ba129408ac7039168685b7943c0c73b9a832564a02b16593a34072b4c,0x8a794683502108a79486532010895987614302089598674103208a974683502108a97486532010899587614302089958674103208898417653020889847156032⟩) (.leaf ⟨[11,60,69,134,273,546,968],0x1ba3c97b8a67c36295a8b804b9a983042a6451c825207c4063397a,0x10f984726531010f8974625301⟩))) (.node (.node (.node (.leaf ⟨[14,19,37,457],0x754ba93b6863a780769125a0b1934285cc803464c125ba0a681c23725c013b9,0x647598264130064759862431006364985730210636498753201064795826413006479586243100636948573021063694875320106479852641300647985624310063698457302106369847532010626987435210061698735124006069873542010616987531420060698753402105f96874352100599587364201059958763402105f98674352100599857364201059985763402105f98764352100599875364201059987563402105e9876531420⟩) (.leaf ⟨[7,41,50,81,138,268,532,992],0xcba0191982b7a266457345885367c37268948176b56087acba99abc,0x0⟩)) (.leaf ⟨[13,19,38,74,385,752],0xcba019298b9b7a46362548345783465ba352876b94716c8560789ca9abc,0x102847695132010284796531200f38497653201101958367402110195863704210fd95768324100fd9578634210⟩)) (.node (.leaf ⟨[7,25,42,52,961],0xba3c91b8817986265bc3467423c5523796ca4256b78451679b87908a9abc,0xa869875143020a869875410320a896875143020a896875410320a898675143020a898675410320a898765143020a89876541032⟩) (.leaf ⟨[25,37,70,104,131,274,908],0x4bac19ac898732645b13524c27435897b3892a6517895608796baacbc,0x12d9782615403124798156432012b8976214530127798516430211e9381675420125984371650211d9847215630⟩))))

private def subTree_2 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[127],0x8a77cbcb89ba9871523066104252061340215434630523452615346107,0x11210987654301021908765430102198076543010219870654301021987605430102198765043010219876540301021987654300102910876543010291807654301029187065430102918760543010291876504301029187654030102918765430010921087654301092180765430109218706543010921876054301092187650430109218765403010921876543000f321098765400f321908765400f321980765400f321987065400f321987605400f321987650400f3219876540⟩) (.leaf ⟨[11,37,70,145,274,524,992],0xcba019a982b785612563457874356ba937269c461789580679c8baabc,0x13176958413021317968541320⟩)) (.leaf ⟨[22,25,37,67,170,844],0xba159c189274a4b65635b4c284356a9ac3892b761ab57086c789abc,0xca89675043210c089675432100c979862154300ca98675043210c098675432100c997862154300c898736154200c59874316520⟩)) (.node (.node (.leaf ⟨[11,21,38,1016],0x2ba519038947796c658c4ab3182765c9371856b9450678a92abc,0x0⟩) (.leaf ⟨[35,56,69,74,134,145,265,276,992],0xba7b9c98587ac69658145b623ab142680351c6023080a569877a,0x14798675243101479675832140⟩)) (.leaf ⟨[11,28,69,161,274,550,968],0xba129cb8a374c624569354768c893a7629c6719b58067958ababc,0x10f598761432010e9875416230⟩))) (.node (.node (.node (.leaf ⟨[7,25,993],0x2ba4599181b7c76865304ba6910c3145ba782cba1059591034abc2a30276,0x3e398762514003e398762541003e398765214003e398765241003e938762514003e938762541003e938765214003e938765241003e983762514003e983762541003e983765214003e983765241003e987362514003e987362541003e987365214003e987365241003e987632514003e987632541003e987635214003e9876352410⟩) (.leaf ⟨[37,50,70,73,138,145,259,796],0xcba519ab8047231263452354689354c963a892b7816670879acbabc,0x13f983275461013f982734651013f98732654101379432865710137942835761013794832765101409834267510⟩)) (.leaf ⟨[19,37,73,134,496,776],0xcba819528067a2960145363427532a8472c93503015a48ca80b354cb167,0xea29187654300f249826731500f249827635100ec49782653100ec49786251300e098763514020e09876531042⟩)) (.node (.leaf ⟨[11,21,38,88,929],0xba239cb89c75164323958754123c823754b672845c9461578b9a8096aabc,0xad79846250310ad7984652301096598761430209659876410320ad97846250310ad9784652301096958761430209695876410320ad98746250310ad987465230109698576143020969857641032⟩) (.leaf ⟨[7,41,50,81,138,196,796],0x7ba3090c8a17c4526838652739254b9b3a642bc3149b180a29102ca47,0x11d893715460211e892765431011d897314562011e897264530111d983715460211e982765431011d987314562011e9872645301⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,1017],0x5bac497984178762353646c390213546780213465789180ab,0x0⟩) (.leaf ⟨[19,28,37,42,70,137,321,752],0x2ba7896085c47ba968c5456494b3a18312ba6051c29130407546978,0x13997865413201389786453021138978654320113798674531201379867543210⟩)) (.leaf ⟨[30,35,69,137,273,992],0xba1299b8257436345a94b65876354ba87265b958176a96c08c79abc,0x0⟩)) (.node (.leaf ⟨[11,21,38,120,961],0x1ba789098c27ab69456b3364ca9453bc66024789a271a6b45830a50cb9,0x83698751430208369875410320839687514302083968754103208398675143020839867541032⟩) (.leaf ⟨[19,37,73,134,266,540,992],0xba129a382b735684567495bac93677c269461789580679c8baabc,0x0⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,472],0x984ba95c08c8b73ba6a0153241634c61537476213c80271645823c0457899ab,0x6a769825410306974986350210697498653201068659874321006a796825410306979486350210697948653201068695874321006a798625410306979846350210697984653201068698574321006769873051420676987350412066698735421006059876143020605987641032065968735421006598673542100659876354210⟩) (.leaf ⟨[37,42,70,73,131,156,273,530,992],0x4ba219128cb75c63859348aa538c892b77619670a4cb689abc,0x0⟩)) (.leaf ⟨[13,22,35,81,138,992],0x6ba389958127206745894a132a731089c41203a9c0c1423530c49b5786b,0x103897653142010398765314200fb9876413520⟩)) (.node (.leaf ⟨[11,21,38,88,992],0x1baa49cb82374866758043ab2053246a592038ab361b0529720c543b17418,0xb259876134020b259876310420b295876134020b295876310420b298576134020b29857631042⟩) (.leaf ⟨[13,22,67,161,290,536,964],0xbac299b8ac77363456918463c727346b8892a6517895608795acbabc,0x1209387615420120983765140212897842165031289874261530⟩))))

private def subTree_3 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[255],0xc1001cba982653772456673455376445673ab89298ba189ab0c,0x1221098765430122190876543012219807654301221987065430122198760543012219876504301221987654030122198765430⟩) (.leaf ⟨[19,28,37,73,134,266,992],0x7ba069298437c86a05854c69235c32863124ab941302620b3c1b6470a,0x0⟩)) (.leaf ⟨[14,21,41,67,178,964],0xba1c93989b7426645bc723456c873456b97829a517b56087ca89abc,0xcb79865214300cb97865214300c69874631520⟩)) (.node (.node (.leaf ⟨[19,37,73,398,752],0xcba569308c9b774628154624547320c152bc7091857280475369ab,0x7a8597624310⟩) (.leaf ⟨[35,56,70,73,133,146,273,524,992],0xbaa19cb82c78269353946c453287625a8571869680b4c7a9abbc,0x1469687532410⟩)) (.leaf ⟨[26,41,67,133,276,550,968],0xbac291c8a374b624569c354768a8937629a6719b58067958bcabc,0x110598761432010e986721534010a9875316420⟩))) (.node (.node (.node (.leaf ⟨[7,25,994],0xba129c189c7a36695564823c72437658c3b245678a97819a4506789abbc,0x3f498762503103f498765203103f948762503103f948765203103f984762503103f984765203103f987462503103f987465203103f987642503103f9876452031⟩) (.leaf ⟨[21,26,41,70,131,321,546,908],0xbaab9c184c71264523548736475a89953c892b581767086cb9aabc,0x13d698372540113d968732451013e9843275610138984372650113889473256101419874326510⟩)) (.leaf ⟨[21,26,38,41,67,908],0x1ba239678c07596ac482503910c4b2687763234209518b248065317b6a9,0xf979850634210f979856043210d669871054320f997850634210f997856043210d696871054320f998750634210f998756043210d698671054320f89876215430⟩)) (.node (.leaf ⟨[13,35,81,134,794],0xba5c9378647312364b9195b028724bc81350648275ca6cb15a5069ca013b,0xae79438652100a77948265310098593876421009e798426531009c698375412009959783641200ae97438652100a79748265310098953876421009e978426531009c968375412009995783641200ad98542763100a698547613200a698573264100a4985736241009798753614200aa98743651200959876435120⟩) (.leaf ⟨[21,26,41,70,131,352,908],0x4baa09918cb7036451253425473a897c39892b671c5856087b6c9aabc,0x121897360541212489726543101218976304521124897625340111698437165021169847315620⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,117,902],0x9ba479318837c56b2414560a5b42a0a8317902c062b701ab62c056bc34,0x26498376052102649873605210264987630521026948376052102694873605210269487630521026984376052102698473605210269847630521⟩) (.leaf ⟨[19,28,37,42,73,262,496,641],0x6baa79c38130791687b538940423cb515248c0415ca2805626789ab,0x139769845032113878964521301387896542310⟩)) (.leaf ⟨[21,26,38,41,67,460],0x976ba93c08c537504681c5ab21324b0a707b3ab5228a17964805a1b905c,0xd987960534210d987965043210d887964532010d887965432100d989760534210d989765043210d889764532010d889765432100d779852634100d779856243100d679863254100d597863254100d598763254100d49876215430⟩)) (.node (.leaf ⟨[11,21,38,216,865],0xba1c92b8327bc936695456423c85364b742856c9471568b9a8097aabc,0x8c794863502108c79486532010855987614302085598764103208c974863502108c974865320108595876143020859587641032⟩) (.leaf ⟨[25,42,67,133,262,564,968],0x1bac492b89c739673564c82436ba83472896517895608795acbabc,0x10d948726531010d9847625301⟩))) (.node (.node (.node (.leaf ⟨[19,37,73,398],0xc04ba931b8abc79016451325647723456898653cb4872ca6781ba5960789abc,0x6c859176243006c859716423006c859761432006b849765321006c895176243006c895716423006c895761432006b894765321006879821643500687982614530063798256314006379826534100687986215430063798526134006379862543100637985621430063798652413005a968217435005a968271453005a968721543005a986217435005a986271453005a98672154300659873216540059987326541005998736251400599876321540⟩) (.leaf ⟨[37,50,70,73,138,145,259,284,992],0x4bacb9ac80173267352543c9635a8926b58176708479acbabc,0x0⟩)) (.leaf ⟨[13,22,42,81,161,962],0xcba109ab8947396615347824536c273658b945276a89781560879cbaabc,0xef6987105432101697825403110169875204310ef9687105432101967825403110196875204310fc98376105420fc9873165042⟩)) (.node (.leaf ⟨[19,37,73,142,1008],0x3ba019cb8ac742694529487365cb78256ca65187ba56079839abc,0x0⟩) (.leaf ⟨[14,35,69,137,273,530,992],0xba319928ab7c368c529435774356ba84827569b56178967084ac9abc,0x1299746825130129976482153011c976843251011c9786435210⟩))))

private def subTree_4 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,481],0x6c0ba957384857758689652c140ab31ba3c04201b2a3c4a421bc30324015,0x133198706542013319876054201331987650420133198765402013391870654201339187605420133918765042013391876540201339817065420133981760542013398176504201339817654020133987106542013398716054201339871650420133987165402⟩) (.leaf ⟨[19,28,37,42,70,73,1008],0x7ba109018927cb68c5a84243ac849267c6517ba56089b3789abc,0x0⟩)) (.leaf ⟨[11,21,50,76,225,902],0x5bac090b8ac72364571534124735c463578b9982c891b6708a69aabc,0xbf79826053410bf79862504310cc79856104320bf97826053410bf97862504310cc97856104320c89856710432⟩)) (.node (.node (.leaf ⟨[11,21,102,184,961],0xba1c92b8827486345bc734a6c6734ab95267c856179b8a90859abc,0x7b598761340207b598763104207b958761340207b9587631042⟩) (.leaf ⟨[35,52,69,74,134,152,265,529,992],0xbac291b8a372c6895354697435a4627c858167a670b489c9babc,0x14769857320411479687523401⟩)) (.leaf ⟨[13,54,67,145,289,522,964],0xba1292c83b7946465ca883476c75346b9aa925719c680b5879abc,0x1109478621530110974826153010f978436152010f9874631520⟩))) (.node (.node (.node (.leaf ⟨[13,50,963],0x2ba1697086870b6c45b9a88347b1a5c381072945206913ca71689107620a,0x412987160543041298716504304129876105430412987615043041928716054304192871650430419287610543041928761504304198271605430419827165043041982761054304198276150430419872160543041987216504304198726105430419872615043⟩) (.leaf ⟨[14,41,50,81,131,261,580,920],0xbac599c8a871265423547c93b4893a7425895617b867086ba9cabc,0x143968217534013f948375621013c98531764201399847365120⟩)) (.leaf ⟨[11,21,44,50,193,838],0x5bac19a289476b286105a639034bc1a463298178b2a69123708140c8c6a,0xfa89671543200f089675142300f089675413200d869871543200d969875214300fa98671543200f098675142300f098675413200d896871543200d996875214300f998576214300d79875610432⟩)) (.node (.leaf ⟨[7,26,73,164,817],0xba3c9a38127ac5162b398546945c253846c742658a94715689a8b097babc,0xaf89547623100ae693875042109e69487532010a7598367402109a698475320109949876510320af98547623100ae963875042109e96487532010a7958367402109a968475320109994876510320ac98637125400ab984376520109798732654010a49874625031⟩) (.leaf ⟨[13,22,42,67,145,289,964],0x2ba109c989b73c6835467714238c453768b9a62958167c67085ba9abc,0x129987632541011c987653142011b957862143011b98743265101149874632510⟩)))) (.node (.node (.node (.node (.leaf ⟨[27,101,902],0x1bac792583479264c583564c5943b6a748356b7a6c2897b189a60879abc,0x27298170654302729817605430272987106543027298716054302792817065430279281760543027928710654302792871605430279821706543027982176054302798271065430279827160543⟩) (.leaf ⟨[19,28,37,42,70,137,321,944],0xba1b9c28a37546398c57984a253a7c76249c4715ab69076b889abc,0x13a9874651320⟩)) (.leaf ⟨[13,22,35,81,138,484],0x538ba9c608a1c740b672159324150694325c707622b715c1450763889ab,0xe098765143020e098675413200df97685342010df97865432100de89476153020dd89376542100de89746513200dd89736452010dc89764253010dc89674523100db89765324100da98765314200d59876512430⟩)) (.node (.leaf ⟨[14,19,37,201,880],0xba1b9a98c27ab5462354364587364ba782456b9451768a96c087c9abc,0x8b694857302108b694875320108b964857302108b964875320108398472653010839847625031⟩) (.leaf ⟨[19,28,37,42,70,73,496],0x730ba9012812479cb68bc5a85424a3c849627c6571ba56809b3789abc,0x11187945603211118795463021111879564320111187965432101118974560321111897546302111189756432011118976543210⟩))) (.node (.node (.node (.leaf ⟨[7,41,82,412],0xa4ba99c182bc751264912356478354c6873c76b289378156a9456078a9abbc,0x708692745301070869725431006c749683520106c74986532100708962745301070896725431006c794683520106c794865321006f798326541006e79826504310646983745012069698275431006e7986205413064698735402106969872453010635987614320063598674130206d978326541005a948276531005a948725630106d987326541005a984276531005a984725630105f9874265031⟩) (.leaf ⟨[37,50,70,73,138,145,259,540,992],0x4bacb9ac80173262357645c9536a5927b87166807489acbabc,0x0⟩)) (.leaf ⟨[22,35,69,137,280,992],0x2ba8695981b7076705a34b2196831ab4520ba173c14a05991054730c826,0xf359876143200f469758420310f469785423010e598736514020e59876351042⟩)) (.node (.leaf ⟨[14,21,41,67,946],0xbac399183971265344c58874c783245b9642758a9ab156087c69abc,0xba79835614200ba79836541200ba97835614200ba97836541200ba98735614200ba98736541200b998743651200b99874631520⟩) (.leaf ⟨[25,35,69,134,266,532,992],0x7bac89048957136305a247c898134a064b29ac261a90690213b1587cb,0x11c987461530211c8976451032⟩))))

private def subTree_5 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,992],0xbac695b8857416a75734091a8943b608c182746c0291ac406620179b425,0x0⟩) (.leaf ⟨[21,26,38,41,67,140,1008],0x3ba219cb81279468c5a84753a6c69257b47169c5607ab3889abc,0x0⟩)) (.leaf ⟨[14,21,35,73,402,740],0xba1c9328b4b7a56c945663457c273456ba792a8617b58067c899abc,0xce85967403210c185976432100cd79856214300cc96873514200c79876431520⟩)) (.node (.node (.leaf ⟨[11,21,166,353,728],0xba1c9318b9b7c4262354a645c673ab54276c985167b9780a689abc,0x7c639874512007c639875421007b948762531007b9487652130⟩) (.leaf ⟨[35,52,69,74,140,146,265,529,992],0xbacb9ac82177269353945c4635a785276581679670b489acbabc,0x14659876340121469586743102⟩)) (.leaf ⟨[21,26,38,41,67,204,880],0x1ba429248c5703306785693418735659261a613026b0154ab824c7,0x1088976453201108897654321010898764532011089876543210⟩))) (.node (.node (.node (.leaf ⟨[11,21,998],0x1ba369538927c964856748235c2534687ba7c298b19a4057689abc,0x4259876214300429587621430042985762143004298756214300429876521430⟩) (.leaf ⟨[21,26,41,70,164,200,259,880],0xbacb9ac812734236945694a8634548256975186c57068b79cbaabc,0x1459845762103145893765214013f89756410321379486751032⟩)) (.leaf ⟨[13,22,49,74,131,868],0xcba419ab8027bc34659354154236c263548b9892a78165c57086b79aabc,0xfd89476153020fd89467513200db59867104320fd98476153020fd98467513200db95867104320fc98547163020fc98574613200fb9857612430⟩)) (.node (.leaf ⟨[14,19,37,73,496],0xc01ba99ba8a9b7243662457354856324ba387265b9478156a956c078c9abc,0xb187946503210b187964530210b187965432010b087965432100b189746503210b189764530210b189765432010b089765432100aa79825631400aa79826534100aa79852613400aa79862543100aa79856214300aa7986524130⟩) (.leaf ⟨[11,28,49,69,134,290,968],0x3ba219c989c74b6845367124638ca73978246c65178956087b5ba9abc,0x129897635402111c68795243011149875624301⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,53,454],0x910ba94c380b473156a2659c4837465c248356b7a78c2967b18956a0789abc,0x2e639817542002e639871542002d539876042102c529876431002e693817542002e693871542002d593876042102c592876431002e698317542002e698371542002d598376042102c598276431002b598726043102a598726430102b598762043102a59876243010294987651032028948726053102894876205310289847260531028984762053102898742605310289874620531⟩) (.leaf ⟨[13,19,38,74,97,148,385,824],0xbac293b81473236a459c56854ca63b68245b57186c79067a989abc,0x13c984376521013b983764521013889735641201379782564130⟩)) (.leaf ⟨[21,26,35,73,134,812],0x9bac090b81374a2163454c568624538a9853ca62b78165c57086b799abc,0xe389657432100dc79586043120dd79586432100dc79856034210dd79856423010e398657432100dc97586043120dd97586432100dc97856034210dd97856423010e298762543100e198657043210d798673154020d79876314520⟩)) (.node (.leaf ⟨[7,41,82,156,992],0xba139a289b7296745c142388c35675627b89371856a9450678a9cabbc,0x8b598761432008b598674130208b958761432008b9586741302⟩) (.leaf ⟨[21,26,38,41,67,140,496],0x670ba9a9c88b3758163cb5c18447235003427c2561bc14506a26789ab,0x11397684503211139768543021113978645210311397865421301128967452103112896754213011289764503211128976543021⟩))) (.node (.node (.node (.leaf ⟨[11,21,97,902],0x7bac39498ac78261032b58a45042b9c3913a254673527c804157816057869ab,0x69598261734006959826714300695986217340069598627143005b5987621430069958261734006995826714300699586217340069958627143005b9587621430069985261734006998526714300699856217340069985627143005b9857621430066987362154006098736254100609873652140066987632154006098763254100609876352140⟩) (.leaf ⟨[37,50,70,73,131,156,273,522,992],0xba2b9c18ac73268359546c7639a4927b581767084ca89babc,0x0⟩)) (.leaf ⟨[21,41,70,138,259,752],0x2ba4593087967ca765c456594b7c3b146832ca4b00b167c180abc025997,0x102936857241010293867542100ed498675103210194368752011019463782501101948736521010194786325101039487653210⟩)) (.node (.leaf ⟨[11,21,70,161,888],0xba129cb8237494c65695854ca63b382546c9741658b95708697aabc,0xbb89376451200bb89376542100bb98376451200bb98376542100ba98476253100ba9847652130⟩) (.leaf ⟨[7,52,73,138,273,546,964],0x3ba1b9c489c749601534c274368823467ca829651b7956078958aabbc,0x12d589763142012d857936140211f984726531011f8974625301⟩))))

private def subTree_6 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,241],0xc412aba98498b735b766b3458710428653017c510326c899356120cb762c0a4,0x1832098765410183290876541018329807654101832987065410173298760541017329876504101732987654010162198765430015391876054201539187650420153918765402015398176054201539817650420153981765402015398716054201539871650420153987165402015398761054201539876150420153987615402015931876054201593187650420159318765402015938176054201593817650420159381765402015938716054201593871650420159387165402015938761054201593876150420159387615402014652987043101465298740310146529874301014659287043101465928740310146592874301014659827043101465982740310146598274301014659872043101465987240310146598724301⟩) (.leaf ⟨[19,28,37,73,134,266,1008],0x3ba019c281c72b6945a9447368c78256c65178b56087b3a99abc,0x0⟩)) (.leaf ⟨[13,22,49,74,387,740],0x5ba0193b8cac743659654124365c243576b9792a8716c6807b89aabc,0xc275986043120c275968403210cd59867104320bf96847053120bf96874503210cb95867104320c99856710432⟩)) (.node (.node (.leaf ⟨[19,44,197,330,944],0xcbaa795984579365845c784b023895162ca9201ba736104b9a048bc,0x7c498765132007c4897653102⟩) (.leaf ⟨[35,44,70,73,133,146,266,273,532,992],0xba319cb89278c6a8523479453ac876295918670b4ca7b89abc,0x0⟩)) (.leaf ⟨[21,26,38,41,67,204,944],0xba2c9128a37346b78b5c954a483ac7928b67159c5607ab6589abc,0x0⟩))) (.node (.node (.node (.leaf ⟨[7,25,234,820],0x3ba259c28587191b6474957140c9c3b0872c04601c45a607b25c6a89,0x436938752410043698375241004396387524100439683752410⟩) (.leaf ⟨[11,44,49,82,133,321,518,920],0xba519cb8ac723645125834c954893a76248c471589680b6a79babc,0x145789326541013b968725431014398741562301388957264310⟩)) (.leaf ⟨[11,44,50,81,133,838],0x5bac19628947bc286a7052a1b034ab546389017ab2189123706140896ca,0xff89571643200f189476153200e779485613200dd69871543200de69875204310ff98571643200f198476153200e797485613200dd96871543200de96875204310fe98731654200e298547613200fc9857620431⟩)) (.node (.leaf ⟨[14,19,37,73,944],0x2ba039198ab7c1624364577548863524ba382765b9471856a95c0678c9abc,0xb279835621400b279836524100b297835621400b297836524100b298735621400b298736524100a898742653100a89874625130⟩) (.leaf ⟨[11,21,50,76,161,321,902],0x5ba049cb8ac713654215348724835c463758b9972c891b680a679aabc,0x12a98721564301269782615340126987625143011f978562143011e9486271530115958672134011e98426173501159857612430⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,57,961],0x7ba0c92b8907516a356c4962483c7463758c15246b87a9341576b89a890abc,0x29398726514002939872654100293987625140029398762541002939876521400293987652410029938726514002993872654100299387625140029938762541002993876521400299387652410029983726514002998372654100299837625140029983762541002998376521400299837652410029987326514002998732654100299873625140029987362541002998736521400299873652410⟩) (.leaf ⟨[21,26,38,41,67,196,392,880],0x3ba5899c81276a46cb5a8649403b9012467651ab4790c4305c869c5,0x13c894657320113c89467532101398976541032⟩)) (.leaf ⟨[14,21,35,73,146,868],0xba3b9c281374bac659456654238c263548ba892a78165b57086c799abc,0xe589576413020e489576342100db79856214300e598576413020e498576342100db97856214300e198673524010d69876431520⟩)) (.node (.leaf ⟨[11,21,38,449,632],0xba2c9128b93755963b5c47643ca436b872456c9451678b9680798aabc,0x8e639854702108e639857420108e693854702108e69385742010859487625301085948765203108598476253010859847652031⟩) (.leaf ⟨[21,26,38,41,67,140,880],0xba219cb812734a5698c56984a643a5c39246b76159c5706ab7889abc,0x1148967452103114896754213011498674521031149867542130⟩))) (.node (.node (.node (.leaf ⟨[11,49,70,901],0x9bac195b83c7a36824025346c164739524356b7a86728c94516789a7809abbc,0x6e598327641006e598372641005c5983762410064498736152006339862754010644987631520063398672540106e958327641006e958372641005c9583762410064948736152006393862754010649487631520063938672540106e985327641006e985372641005c985376241006498473615200639836275401064984763152006398367254010679874361520067987463152006198764521300619876542130⟩) (.leaf ⟨[19,28,37,42,70,73,385,642,880],0x3ba5894b8127c46aac599648203a9b612ba5051c790c0465864ca,0x0⟩)) (.leaf ⟨[7,41,81,138,276,992],0xcbaa89508027246915634ca0153b9024925b7a83b17a56886012531497c,0xf47986521430102698572431010268975421300fd97836510420fd9876315402⟩)) (.node (.leaf ⟨[13,22,42,49,963],0x1ba429248c57a06785304183401259731502b6925314b5613c0b6a78,0xb969871540320b969875104320b996871540320b996875104320b998671540320b998675104320b998761540320b99876510432⟩) (.leaf ⟨[13,52,67,145,266,546,964],0xba349cb89c789672534a13476c2536b789a824716895608795caabbc,0x12b5789620431126938716542012c975826043112887943605211219874620531⟩))))

private def subTree_7 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,496],0x302ba991b819c72c868645571440732a5167862054bca43170bc26b504812a39,0x1921987605430192198765043019219876540301921987654300192918760543019291876504301929187654030192918765430019298176054301929817650430192981765403019298176543001929871605430192987165043019298716540301929871654300192987610543019298761504301929876154030192987615430⟩) (.leaf ⟨[19,37,73,134,266,524,1008],0x7ba019908127c468c5ab42936784826796517895608793cbaabc,0x0⟩)) (.leaf ⟨[7,26,73,164,305,962],0xba219c38ac79b63654758473c723846c452678a9891a670b859babc,0xc379862504310c269785240310ce69875410320ca94876510320be9874625031⟩)) (.node (.node (.leaf ⟨[19,37,73,142,496],0x507ba9c26838a789461635a0c49c135284b5213624b13c8732041b0ac5,0x8097846513200809786453120080978654321007f978654321007e891765432007d897256314007d897265341007d897526134007d897625431007d897562143007d8976524130⟩) (.leaf ⟨[35,52,69,74,137,146,268,273,518,992],0xbac19ab82c73268359546c4637a879265719680b487ca9babc,0x1489867532410⟩)) (.leaf ⟨[21,26,38,41,67,396,752],0xba74921855878c6aa95c96476b3a5432c73518ba12063c09476c5,0x10986974532011098697543210⟩))) (.node (.node (.node (.leaf ⟨[7,89,170,820],0x1ba429248c57063061547852934287361592380a6130786c0531ac9b4,0x465932876410045492876531004549826753010469532876410045942876531004594826753010449842765031⟩) (.leaf ⟨[14,41,50,84,131,261,577,920],0xba319c58ab74269523584c79c4893a7425895617b867086ca9babc,0x13d5897264031145958427613013d948376520114498542763101399857364021⟩)) (.leaf ⟨[7,26,41,148,321,738],0xba1c925849b7ca363659674235c423675c842567b9791a5807698baabc,0x10095786143200f285976413200f573968541200df59876143200e059786420310f194387506210ff96872145300e794873650210fd94786520310dc9874651032⟩)) (.node (.leaf ⟨[7,26,52,73,929],0xbaa19c981c73265496357864235c273856c542768b945167a897809baabc,0xb379856034210ad69837450210ab69857432010aa59876410320b397856034210ad96837450210ab96857432010aa95876410320b398756034210ad98637450210ab98657432010aa98576410320a99874265301⟩) (.leaf ⟨[7,25,42,100,146,321,908],0x1ba2095c8a970567c735ab48b4c9a148323627c4187b6204bc130895a,0x12b978361452012679825643011288976324501120789625431012596872145031159837265410⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,51,962],0x7ba359138687496c450912a24109c81367c5ab0628437b55014c2c0b541a39,0x2b398716054202b398716504202b398761054202b398761504202b938716054202b938716504202b938761054202b938761504202b983716054202b983716504202b983761054202b983761504202b987316054202b987316504202b987361054202b9873615042⟩) (.leaf ⟨[21,26,38,41,131,321,578,908],0xba459c289473865135b7c429435a785c3a8b297619670a6cb89abc,0x1396987324501139968732541013b984327561013b9843726510136984732651013a9874326510⟩)) (.leaf ⟨[13,19,42,97,148,838],0xba4b9c183271bac65165234234568c743856b9982b891c5706a87a9abc,0xe889671543200e789674502310e689675342100de79862154300dc69875214300e898671543200e798674502310e698675342100de97862154300dc96875214300e298735612400d79874621530⟩)) (.node (.leaf ⟨[19,37,74,396,752],0xba249a1839b7c2648c56734b6935785627893718569a4506789aacbbc,0x8f739685240108f739865421008e498765132008e498675310208c938176542008c9387164502⟩) (.leaf ⟨[13,22,35,74,81,164,824],0x9ba019c28137242463b5465cac468b3a68245a75186c57069b7989abc,0x11689736542101158976435201115897645321011279836540211169873654210115987643520111598764532101129783654021⟩))) (.node (.node (.node (.leaf ⟨[7,25,98,908],0x6ba359a088c797601241523b5b4123c67234c142578091c5478230475896aab,0x6f6983714520068498276531006f6987314520068498726531005b498762530106f9683714520068948276531006f9687314520068948726531005b948762530106f9863714520068984276531006f9867314520068984726531005b984762530106298746250310629876425031⟩) (.leaf ⟨[19,28,37,42,73,134,322,385,752],0x2ba549308b6c7896c85a76494b3a28a1287b051c1306054976458,0x14694876523101469478653201⟩)) (.leaf ⟨[19,37,138,268,496,577],0xbaa199b83c2741c6835c374b253697864278594815679a56079a8acbbc,0xf632789645010f6372869405110047962813500ec398726540110049768215300ec389762504110238796541020eb9873654102⟩)) (.node (.leaf ⟨[11,21,38,88,993],0x1ba0895786b7796a058346ba94235687c42a09b1351790829601065a,0xba59876134020ba59876310420ba95876134020ba95876310420ba98576134020ba9857631042⟩) (.leaf ⟨[14,50,69,137,273,545,962],0xbacb91489c7396235a4c8243675634b8794526789aa81670958cabbc,0x12737895126401273798516240127738915264012773981562401278937265140127983762514012789732615401279873621540⟩))))

private def subTree_8 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,121],0x9c17201524ba98734ba860ca3b5a68b04586ca3673192c45020793156c44356c018,0x1e543987621001d549187632001d549817632001d549871632001d549876132001c439876502101c439876520101b439876521001d594187632001d594817632001d594871632001d594876132001c493876502101c493876520101b493876521001a498276503101a498276530101a498726503101a498726530101a498762503101a498762530101a498765203101a498765230101d954187632001d954817632001d954871632001d954876132001c943876502101c943876520101b943876521001a948276503101a948276530101a948726503101a948726530101a948762503101a948762530101a948765203101a948765230101a984276503101a984276530101a984726503101a984726530101a984762503101a984762530101a984765203101a9847652301⟩) (.leaf ⟨[21,26,38,41,67,204,385,880],0x1ba3295482374cb64c58984aa638c892b675169c670a7b589abc,0x1329847653210⟩)) (.leaf ⟨[13,19,74,116,161,902],0x5ba189728c17246b1a305ab9b4ca2063298458c2a7126307c5097c81,0xc079816543200cf89762514300ca79856214300c097816543200cf98762514300ca97856214300c89847621530⟩)) (.node (.node (.leaf ⟨[14,21,67,169,818],0xbaa192b8c374a1263453c589546c48365ba7425689a891b6708c79abc,0x87795286431007d694875302108669837514200856983754021087975286431007d9648753021086968375142008596837540210849863725410083985376402108298743650210819874631520⟩) (.leaf ⟨[35,56,69,74,134,145,265,276,524,530,992],0xbac19a281b72c63955349453c672a861b7806478c9a9abbc,0x0⟩)) (.leaf ⟨[13,22,35,81,138,228,824],0x4ba319cb812743236a49c5854ca63b6925a78165c57086b7899abc,0x10c893765421010c897364520110c983765421010c9873645201⟩))) (.node (.node (.node (.leaf ⟨[11,21,102,440],0x802ba9c7b83c8710463543757ba4854c3ba9125482631ab591604a280c37,0x4e869375421004d749863502104d749865320104c759864321004e896375421004d794863502104d794865320104c795864321004b798360524104b798365042104a798365421004969871543200486987514302048698754103204796837542100479863754210⟩) (.leaf ⟨[22,25,35,104,133,268,578,944],0x1bac294b8ac723694975894a7834534287b6517895607c86ba9cabc,0x14397826514301389847651302⟩)) (.leaf ⟨[13,22,42,49,67,964],0xba8c92b8387946635bc47124356c473569b8792856179ca5067ba89abc,0xfb79865324100fb97865324100fb98765324100f89875631420⟩)) (.node (.leaf ⟨[11,21,97,134,824],0x7ba0391586175bc268349653a849b5b3c0402b7ac92c14a5b0890ac228137,0xb489437652100b0693875421009d798254613009d79825643100b498437652100b0963875421009d978254613009d97825643100ad98536172400ad985367142009698736254100969873652140⟩) (.leaf ⟨[22,25,37,104,131,322,908],0x4bac89918ac73264513524b254378a97938b2967158a5607c86b9cabc,0x12b798360541212a89726543101217986215430127897625430111d968720543111d98437065121169857216430⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,114,899],0xbaa19c988c75b623416534a234659423765ab834257698b7819a67089abcc,0x2d298176054302d298176504302d298716054302d298716504302d298761054302d298761504302d928176054302d928176504302d928716054302d928716504302d928761054302d928761504302d982176054302d982176504302d982716054302d982716504302d982761054302d9827615043⟩) (.leaf ⟨[11,22,44,49,133,321,578,920],0x9ba089c181273465235b4c77c488b3947259c651798a6076ab89abc,0x138968725430113c98642571301369857364210⟩)) (.leaf ⟨[14,21,41,131,321,626],0xbacb99183137a429653c56b764ac823456b9452678a9a71b68078c9abc,0xea95287643100e984975613200e984976531200df89375614200df89376541200e696382745100e696387254100e495386714200e495387641200dd95872641300dd95876214300dd98436715200dd98437651200d898473651200d89847631520⟩)) (.node (.leaf ⟨[19,37,73,142,880],0x9ba8195780b7a323611854654c703b2a146251a3341265ba2034508c79,0x9289476532100929847653210⟩) (.leaf ⟨[21,26,38,41,67,385,716],0xcba10901828474963235b46c754369a8a83c9b2756179c670a5b89abc,0x118968715342011896875143201179687543210113897621543011597842635101159784625310114968721543011298672154301119874326510⟩))) (.node (.node (.node (.leaf ⟨[19,37,200,782],0x9bacb9048a174b236593657c241248637a5738b6c25897816b9450678a9acbc,0x704928076351070492870653106c29187654300704982076351070498270653106c298176543005d59872164300709428076351070942870653106c92187654300709482076351070948270653106c928176543005d958721643006a98271065430649827165403064982761504306a98721065430649872165403064987261504305c9876210543⟩) (.leaf ⟨[19,28,38,41,69,194,266,641,880],0xba1b9c2823759468c567849a5368c46279c5918670b3a7b89abc,0x1469847563012⟩)) (.leaf ⟨[35,69,138,276,536,992],0xbac299b88c7196a8563457b2635c737256985417689a45067a894acbbc,0xf529876541030f592786514300f597268153400f579628135040f57698231054⟩)) (.node (.leaf ⟨[14,19,37,73,1008],0x7ba8195b8a97426645054963012c7302764c8231c45781c0576389ab,0x0⟩) (.leaf ⟨[19,28,37,42,70,73,944],0x7ba0c9a18327136b598b5c984a243ac849257c6517ba56089b6789abc,0x0⟩))))

private def subTree_9 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,248],0x8c02c1ba98a9b37512b6024a56539476843176524ab8943761598ba34570689abcc,0x1e210987654301e219087654301e219807654301e219870654301e219876054301f439876502101f439876520101f439876521001c291876504301c291876540301c291876543001c298176504301c298176540301c298176543001c298716504301c298716540301c298716543001c298761504301c298761540301c298761543001c298765104301c298765140301c298765143001c921876504301c921876540301c921876543001c928176504301c928176540301c928176543001c928716504301c928716540301c928716543001c928761504301c928761540301c928761543001c928765104301c928765140301c9287651430⟩) (.leaf ⟨[21,26,38,41,131,321,588,944],0x1ba2b9c28a3734698c57984a753ac4927b56179c670a68b89abc,0x0⟩)) (.leaf ⟨[13,35,81,138,278,740],0x9ba169628a81795760c05b0542b8743c51964c23814a230745370c68,0xd195786413200c485976432100d089765314200c095287643100cf96837514200ca95783614200c99876431520⟩)) (.node (.leaf ⟨[21,41,67,142,818],0xbaab9c382471a126345495c8364b968345ca75286ba8c157069879abc,0x8a895276431007e79486532100897983561420089798365412008a985276431007e9748653210089978356142008997836541200889863174520088986371542008298742651300829874621530⟩) (.leaf ⟨[21,26,35,73,134,300,752],0xba1392b8c627335649c5794aa435c462ab87165c58076b8799abc,0x10f867954230110f869754321010c975864321010c9785642301⟩))) (.node (.node (.node (.leaf ⟨[14,19,101,905],0xbaab9c483975264bc8357241542387c7839ba67285b946157a899c06abc,0x5169847253100495983764201051698742531004959873642010505987634021051968472531004995837642010519687425310049958736420105095876340210519864725310049985376420105198674253100499857364201050985763402104f987563042104f9876530421⟩) (.leaf ⟨[22,42,49,67,133,265,524,976],0x1bac293989c7a46235746c8b446387975268958167a67085acb9abc,0x141967825314013a9875364120⟩)) (.leaf ⟨[11,21,50,76,97,902],0x3baa09cb82c7026543715324174235c643758b9982c891b56087a69aabc,0xfc79825163400fc79852614300e179856214300fc97825163400fc97852614300e197856214300fc98725163400fc98752614300e19875621430⟩)) (.node (.leaf ⟨[11,38,69,145,824],0xcba0499b81073c2165496254c83477836b372658c945176a89560879ababc,0xb689427651300b5793865412009d59286743010b169835742100b698427651300b5973865412009d95286743010b196835742100b398531762400ab98537614200b298427653100a598476521300aa9873625401⟩) (.leaf ⟨[14,35,73,145,274,484,517],0xba129cb84837a2c6b465c38465774356b89a72b951768690789acabc,0x12754978613201245947861320123493875621012a6984725310117498376521012659783264101185987362410129598673142011a9876432510⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,57,962],0x2baa19c488b77063958b4a0543ac8483059b1725034c9a9610bc53049ac218,0x2f498726503102f498762503102f498765203102f948726503102f948762503102f948765203102f984726503102f984762503102f984765203102f987426503102f987462503102f9874652031⟩) (.leaf ⟨[21,26,38,41,131,324,584,944],0x1ba389928cb723658c57a9487435a4725986517c9560b7a6cb89abc,0x1369847651032⟩)) (.leaf ⟨[13,19,42,134,321,628],0xba1c99183237a43965645cb7546c823456b9a72b48167c5607898a9abc,0xec95487632100eb84976513200e974986532010e079485603210df69478532100e896583742010e796587243100e595486703210dc95876314200de98546703210d898573642100d99857632410⟩)) (.node (.leaf ⟨[14,21,41,67,434],0x301ba99c2829371256344bc5875a4c876345b9647258a9a8b156807c69abc,0x9a879265431009986974503210998697543021098869754321009a8972654310099896745032109989675430210988967543210097798426351009779846253100967984561320096798465312009579862541300957986521430094978356142009497836541200949873561420094987365412009398743651200939874631520⟩) (.leaf ⟨[11,21,44,50,70,385,728],0xcba30901829472b63735b46ca84c893b47269c651a7b5607985a89abc,0x119968735410211886975340211188697543201113697835421011697862451031119876354210⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,961],0x1ba039cb89c759660513248645237c2437658ba372856c9451678b97809aabc,0x67598742613006759874623100625987621430060498762530106049876520310679587426130067958746231006295876214300609487625301060948765203106798574261300679857462310062985762143006098476253010609847652031067987542613006798754623100629875621430060987462530106098746520310719876542310⟩) (.leaf ⟨[21,26,38,41,76,193,259,642,880],0xba1b99282375c467c56a9485736ca4527b98619680a3c7b89abc,0x14697485613201469748653120⟩)) (.leaf ⟨[21,26,38,41,67,972],0x1ba829c482873967354b6c654379a8ac39b247169c5607ab589abc,0x1057986325410105978632541010598763254101049876215430⟩)) (.node (.leaf ⟨[19,37,74,140,1008],0x8ba469138c075263759c474319c2012c578651bc923ab0861c5ab097,0xbb49876513200bb49867531020bb94876513200bb9486753102⟩) (.leaf ⟨[11,21,38,76,82,161,920],0x9ba5397683472b6a10a751030546623c1027958c1026410c35b274ba9,0x12e8974265103114798365421012e98742651031149783654210⟩))))

private def subTree_10 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,993],0x8ba719028137c463c56543a98726359a78472856a95b16789aa90bc,0x0⟩) (.leaf ⟨[37,42,70,73,145,274,540,992],0xbacb92183278c66859347aa537c792b6471695607a848cb9abc,0x1327986543210⟩)) (.leaf ⟨[7,58,73,145,292,962],0xba2199c88b7486125c49734a6c65387c37246b89a915607b85a9abc,0xc469871543200d179685241300d179865421300ca98376520410ca9873625041⟩)) (.node (.leaf ⟨[19,37,78,137,880],0xba3b9c98417239c65a458234a86354cb68245c975186b95706a879abc,0x8b792856314008b792865341008b972856314008b972865341008398372654100839837625140⟩) (.leaf ⟨[13,19,42,116,134,321,920],0x1ba429248657c0653385012934a731592137613088b0614b74a92c,0x110897365420110f78963542101089857364210⟩))) (.node (.node (.node (.leaf ⟨[19,37,78,905],0xba4c92b8937356bc412534876742358a793cb84275c956187b9a8096abc,0x4b598417623004b598471632005359872164300484987265301048498762503104b958417623004b958471632005395872164300489487265301048948762503104b985417623004b9854716320053985721643004898472653010489847625031052987521643004f9876321540⟩) (.leaf ⟨[42,49,73,84,131,261,518,920],0xba249c18ac735674b12583497948b35628a947158a680c6b79cabc,0x144798215643013c978125634013d948276531013c987216543013d9847256130⟩)) (.leaf ⟨[13,26,35,81,134,868],0x5ba719928697a427608351164308a4c3012a9a027081c3434025cb597b6,0x10189576143020fd79586403210e4794865321010198576143020fd97586403210e497486532100fc98647503210fc98673254010f99867352410⟩)) (.node (.leaf ⟨[7,25,42,196,880],0xcbaa190389273a1966b54784526385c7372568a95417b689450678a9cbabc,0xb479386504210b669485732010b669487532100b149876510320b497386504210b696485732010b696487532100b194876510320ab98271654300ab9827615403⟩) (.leaf ⟨[7,26,73,145,289,548,962],0xbacb99281c7796365482346ac7543768c45276b89a81967085ab9abc,0x120947852613012094875621301249837251640118984765213012498732156401189874625130⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,230],0x135baba98a1697492368c42596014273275038a1c34c726728c1a68740c1ab59,0x3876398542100387693854210038769835421003765987142300376598741320036549873602103654987632010356598743210034694871523003469487513200336938754210034698471523003469847513200336983754210034698741523003469874513200336987354210032598762143003159876243010315987642031034964871523003496487513200339638754210034968471523003496847513200339683754210034968741523003496874513200339687354210032958762143003195876243010319587642031030985762143003098756214300309876521430⟩) (.leaf ⟨[19,28,38,69,137,266,496,545],0x7ba839598b307618629450c476134074b250125104ba2041ac8c396,0x13d769854302113f795864312013e795864231013d798564123013b7985643210⟩)) (.leaf ⟨[7,26,41,81,388,738],0xba159218c9c7a3643b59674253c423765c842657a9791a580b768b9abc,0xec85967034210ec85976304210ea85976432100e069857241300e069875421300e396827415300e396872145300d998746520310d99876425031⟩)) (.node (.leaf ⟨[11,21,70,161,376],0x91bba9c6a80c274a386b68453564a54c38875236ab703159c82170b5034c6,0xa298376542100a197856341200a197856432100a0968754321009f894176532009e893751624009e893756142009d893764512009d8937654210098798165432009c897624513009c89762543100997985624310099798564213009b983764512009b983765421009498476253100949847652130⟩) (.leaf ⟨[19,28,37,73,134,266,496],0x6c3ba95468ab8795a60815820410532b4cb2012741063920163a94765,0x11a956874102311a958674231011a965784012311a985764321011a987564103211a967584230111a978654013211a9768543201⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,968],0x5bac69798387816a25b0146045123c94367172345c80c17345823045678a9ab,0x726987435021066598726431006659876243010729687435021066958726431006695876243010729867435021066985726431006698576243010729876435021066987526431006698756243010719876430521⟩) (.leaf ⟨[28,37,42,70,73,131,273,530,992],0xbaa19128937cb68c536487975369b47286a581769074bac89abc,0x0⟩)) (.leaf ⟨[13,22,35,81,138,996],0x4ba629908ac7c86165254861a7130c98b5728317ba3b0c183279ca,0x106897653142010698765314201059876512430⟩)) (.node (.leaf ⟨[7,73,145,289,570,964],0xba129cb8347836ac5647543c4736c9627ba5917ba6807589abc,0x0⟩) (.leaf ⟨[21,26,38,41,193,322,908],0x9bac1904848732681352bc425439a787c3a8b29671595607a86cb9abc,0x12c798306452112c7983605421119798610543211779865432101169687104523116986710543212e9872106543⟩))))

private def subTree_11 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,497],0x948ba90b3831b72376602585a41653724a0c76250a315c01a48b2a210c9,0x20319876054202031987650420203198765402020391876054202039187650420203918765402020398176054202039817650420203981765402020398716054202039871650420203987165402020398761054202039876150420203987615402⟩) (.leaf ⟨[37,50,70,73,138,145,284,992],0xbacb9ac81279363956543c7435a8726b4817656087949acbabc,0x13489765432101339876543210⟩)) (.leaf ⟨[13,35,81,134,282,992],0x4ba319238157586925a0453679304216724510886120cb0612ab973a,0xd289765341200cb9876435120⟩)) (.node (.leaf ⟨[7,50,92,137,865],0x2ba83969896753086b4b50ac40b1103b4971240c6c716524a340618589,0x8d7938605421087693875402108c692874530107d598764130208d9738605421087963875402108c962874530107d958764130208898327564010849847265031⟩) (.leaf ⟨[21,26,35,73,134,300,976],0xba2199c81273464b5c6873498635ca526b68175c57086ba799abc,0x0⟩))) (.node (.node (.node (.leaf ⟨[11,37,86,920],0x4ba1590986b7c368baa05478158439135c372a1c47c1b3968607c12b209a,0x55698417523004a59827643100545987264301055968417523004a95827643100549587264301055986417523004a985276431005498572643010529874260531⟩) (.leaf ⟨[19,37,84,104,137,262,522,944],0x1bac29ac898723654b3958b4743594527c867158a5608796b9acabc,0x143598176423013c95826741301458962753401⟩)) (.leaf ⟨[7,25,42,97,148,962],0x9ba109c283c7a46615234834567c273856c452678b978195607a8ba9abc,0x10179862145300e579862541300fd698754213010197862145300e597862541300fd96875421300f99874652031⟩)) (.node (.leaf ⟨[35,69,137,273,542],0x7ba349c980837a1406125a1523489b42365634c71526c90c15692806879ab,0xa072198436500a072918463500a072981465300a079218643500a079281645300a079821654300b093218654700b09328165740098932785416009893287546100b0938216754009893728514600989382756410098937825164009893872561400b09832176540098973281546009898327654100989738215640098983726514009897832165400989873261540⟩) (.leaf ⟨[11,37,70,145,274,488,524],0x6ba019128ac3743c6b745c284356ab3747265c95176859067889baabc,0x1265489763210126584796320112b6795834201118598476321012b69785342101185897463201⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,481],0x78cba9ab18350723b64825c95421036043527c51a234c678023146578916709ab,0x36629871354003662987315400366298754130036629875431003669287135400366928731540036692875413003669287543100366982713540036698273154003669827541300366982754310036698721354003669872315400366987254130036698725431003959876241300395987624310039598764213003959876423100319387625140031938762541003193876521400319387652410031983762514003198376254100319837652140031983765241003198736251400319873625410031987365214003198736524100319876325140031987632541003198763521400319876352410⟩) (.leaf ⟨[19,28,38,74,97,133,265,944],0x3ba219cb8ac7126345945594a75348c86275c48157b67086a9b9abc,0x14198736541201409783654120⟩)) (.leaf ⟨[19,37,73,134,266,496],0x981ba957b82ba70246147565047c538293062a9844321b8a63024c051b7,0xee93587641020e992867534100ee95378614020e998276543100ee98735641200e996728534010ee97853614200e997682543010eb96857324100eb98675342100ed98765432100da9876543210⟩)) (.node (.leaf ⟨[11,21,38,193,824],0x6bac5990883701a86b23c524714c3293454b2135c802134678170458699ab,0x9d693854702109d693857420109d698354702109d698357420109d963854702109d963857420109d968354702109d96835742010969847625301096984765203109698746253010969874652031⟩) (.leaf ⟨[21,26,35,73,134,268,752],0x3baab95287987a8c6b645c764909365a102c9745183a21046c04679c5,0x11c856974120311c859674213011b965874312011b9685741302⟩))) (.node (.node (.node (.leaf ⟨[19,37,74,908],0xcba049ab891752634a185234c23456b7a69378762893718569a4506789acbbc,0x6f498107653206a5983714602069398176542006a5987316420069398716450206f948107653206a9583714602069938176542006a9587316420069938716450206f984107653206a9853714602069983176542006a98573164200699837164502072987420653106798726150430679876210534⟩) (.leaf ⟨[19,28,37,70,162,193,265,522,880],0xba219cb832754ac6935594a84365c46285c7816670b7a98b9abc,0x14689356741021469836574120⟩)) (.leaf ⟨[19,37,73,134,266,1008],0x7ba019908127c468c5ab429346784825679c6517895608793baabc,0x10798765432101069876543210⟩)) (.node (.leaf ⟨[13,22,35,209,330,932],0xba1293c8a574b6c745823475c56348ba982a8915c6708b679abc,0xbd69875324100bc9876512430⟩) (.leaf ⟨[21,26,38,41,67,140,976],0xba8c91b8217426345bc67934867345c79256b56179ca5067ba889abc,0x0⟩))))

private def subTree_12 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,1008],0xcbaa899b810701632523476354ba9867245ab895417698ba4506789abcc,0x0⟩) (.leaf ⟨[21,26,38,67,161,204,265,880],0x1ba2b9c3842739ac6345854a9634c5926b78156c67087a8b9abc,0x13598376542101339738654210⟩)) (.leaf ⟨[11,38,69,145,312,962],0xba219cb89c739662534c7346887346b452768c9a8195608795ababc,0xc169871543200d389765241300ce79864521300cc9847652130⟩)) (.node (.leaf ⟨[11,21,161,326,632],0x1bac593981537268c61a657204ca673540b28c497214098940ab2ba81c,0x8f841957632007f639875421008e792854613008e792856431008c952861734008c952867143008598376254100859837652140⟩) (.leaf ⟨[13,22,49,74,131,356,920],0xbaa29cb84c71463523548954c793b8725a68175c56087b699aabc,0x10d897365421010d8976345201⟩))) (.node (.node (.node (.leaf ⟨[19,37,201,782],0xba1c9ab8257bc31654835264772435689963cb4928ca5819ba670897abc,0x4d592817634004d592871643004d598217634004d5982716430056598721643004d952817634004d952871643004d958217634004d958271643005695872164300549837216540048983726541004898376251400549873216540048987326541004898736251400509876321540⟩) (.leaf ⟨[19,37,84,98,137,266,524,944],0x9ba019c28387136b5cac58b424378945279671a585607986cba9abc,0x13c698157423013c968175432013b9847653102⟩)) (.leaf ⟨[13,22,49,74,224,899],0x8ba2796c8957496ab76540a04128351364a97c3201b5a04181207312c68,0xf179814065230e879816540230f179841605320e879861450320e379856104320f197814065230e897816540230f197841605320e897861450320e397856104320e29826710543⟩)) (.node (.leaf ⟨[7,73,145,290,572],0x5ba8c9368a01764246b05685319342779352cb2793401789baa701b90cc86,0xb783297564100b783927654100a042987653100a279218546300a159287463100a159827643100b494218657300ae94287516300a794387561200ae94827156300a7948376512009f983216574009a98437651200b1983276540109998376524010999873625401⟩) (.leaf ⟨[13,22,67,138,289,560,964],0xba319a48cb77c66254913476825386b7a892a4716c85607895cb9abc,0x1289578610423118983761542012198743615201199874631502⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,482],0x17ba974286b07324689b556c419a32163a80445823ab70993a12bac50b291c76,0x3b639871452003b63987415200374398765021035429876531003b693871452003b69387415200374938765021035492876531003b698371452003b69837415200374983765021035498276531003b698731452003b69873415200374987365021035498726531003a5987624130039498762530103a5987642130039498765230103294876250310329487652031032984762503103298476520310329874625031032987465203103298764250310329876452031⟩) (.leaf ⟨[19,28,38,69,137,289,522,976],0x9ba019c282b73c6745368a34945397c87246c56179b680758ba9abc,0x1419875461230⟩)) (.leaf ⟨[19,41,74,133,262,628],0xcba25901868374aa26c56459b964bc403c712592b371a02780b340469a5,0xf294387652100ee84967523010e963987542100ee89476523100e969378542010f195638742010f196583742100f095487263100ef95487623100dd94827653100de95867324010dd98472653010de9857632410⟩)) (.node (.leaf ⟨[7,26,44,193,817],0x8ba5297681b743976122359b0c463a53bc04c9234a0534175c804102a519b,0x9f794865032109e593867402109e593876420109f798465032109e598367402109e598376420109f974865032109e953867402109e953876420109f978465032109e958367402109e95837642010979847165302097984761503209798741653020979874615032⟩) (.leaf ⟨[13,19,42,70,161,276,728],0x1ba5893284267c0b699c5ba7a348c735402c51851a7b64071516330c8,0x1219687354210120869753420111f867953421011a798635402111e975863420111d97863542011159685734120⟩))) (.node (.node (.node (.leaf ⟨[11,21,102,952],0x9ba219cb83471264397c5834ca53b58274c967185b946057a896abc,0x73698375421007396837542100739863754210⟩) (.leaf ⟨[37,42,67,84,134,137,273,536,992],0xba5897c8867cb6695a14c8923ba142c60351ba023060795958c7,0x1469768542031⟩)) (.leaf ⟨[21,26,38,41,195,332,944],0xba2c9128437346b7b5c854aa835c9628b5917c670ab6789abc,0x0⟩)) (.node (.leaf ⟨[19,37,74,393,646,880],0x1ba329cb8537ac64945c854b26358949265ac6719a7806978abbc,0xbd9876543120⟩) (.leaf ⟨[11,37,50,76,81,134,920],0x1ba429248657c065313850124934a7365921607613028c0653b478ab9,0x130897326514011b7982654301130987326514011b978265430112f9874165230⟩))))

private def subTree_13 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,249],0x6ab921ba98c4037735060c37535764416c3108a2546c7892b16c40557c4023,0x245419876320024549187632002454981763200245498716320024549876132002343987650210234398765201022439876521002149287650310214928765301021498276503102149827653010214987265031021498726530102149876250310214987625301021498765203102149876523010219428765031021942876530102194827650310219482765301021948726503102194872653010219487625031021948762530102194876520310219487652301⟩) (.leaf ⟨[21,26,38,97,131,265,588,944],0x1ba429cb8ac723654345954a7935c5729b86157c680768a9babc,0x1349783654210⟩)) (.leaf ⟨[22,42,69,137,305,962],0x1bacb92c892739673546c8643b754376894526789aa81670895acbbc,0xc369871540320c369785104320d369875410320cf94876510320bf98371650420bf9873610542⟩)) (.node (.leaf ⟨[11,38,145,325,632],0x2ba57969809378c086a4b5a1a14b14325802b67a35167428c60a8c129b,0x9184297653100806398574201090793865412008e592867430108d9538176420087943876152008b932867540107d938762540108998326754010869847652130⟩) (.leaf ⟨[21,26,35,73,134,496,780],0x6ba879c08047252631354a84525386412873916a49b0a16b95780c,0x10d695874321010d6985742301⟩))) (.node (.node (.node (.leaf ⟨[7,41,210,796],0x9ba319168507890c653cb567148542a43b7472c93721cb08680ac2b70a95,0x57693817452004c4928765310057698317452004c49827653100564987265301057963817452004c9428765310057968317452004c9482765310056948726530105398472650310539874265031⟩) (.leaf ⟨[21,42,88,100,131,265,518,944],0xbac199c8a2723645c3b589474358472b5965179a56078968ababcc,0x1446982754130144968257140313e8947651032⟩)) (.leaf ⟨[7,42,52,73,145,962],0xba149cb89c7396615324c724638873246c452768b9a8195608795baabc,0xe469871543200ef89765214300e569874520310e496871543200ef98765214300e596874520310e19847652031⟩)) (.node (.leaf ⟨[19,37,74,140,496],0x5c8ba9726840a78b46a3252734140357831520ac067138b96910b3721bc45,0xb796548702130b796584720310b796857423010b796875432100ae89157624030ae89175642300ae89516720430ae89716543200ae89561702340ae89761534020ae89657103240ae89675130420b589765413200b5897564310209b948765132009b9486753102⟩) (.leaf ⟨[19,37,73,134,266,496,524],0x9ba5694b81c872716b6057854aa235461326470413582c045683799ab,0x1295496871320129594867312012956849713021295869473102⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,50,451],0x90bba9c1a84c3785c616253a42364597724365ab834527698b58719a67809abcc,0x3852980476130385298407613038529876043103852987640310385928047613038592840761303859287604310385928764031038598204761303859824076130385982760431038598276403103b498716053203b4987165032036398716542003b498761053203b4987615032036398761542003639875416020363987546102034928716054303492871650430349287610543034928761504303498271605430349827165043034982761054303498276150430349872160543034987216504303498726105430349872615043⟩) (.leaf ⟨[22,25,35,69,164,200,266,880],0xbac193b812735a469c5894a2634848256a75186b5706c879cb9abc,0x1449847563201143894576312013d89756410321429748562310⟩)) (.leaf ⟨[19,37,73,134,266,752],0x6ba5093981cb74ac6b725c954a8132546132b647c0418562804563799ab,0xf494687532010f373968524100ed89764531200e493287654100ef95836741200e594687352010db9876543120⟩)) (.node (.leaf ⟨[11,21,38,448,632],0xbaab921849273596c65b47c43a673ab842c6579381756b9450678a98cabc,0xa263985470210a263985742010a263987542100a269385470210a269385742010a2693875421009a928716543009a928761540309a928765104309a982716543009a982761540309a9827651043⟩) (.leaf ⟨[21,26,38,67,161,265,716],0x7ba869508a2479416cc8514aa5431029923b03263c102b690b573876c,0x12496872543101209587614320123958764321011a897631542011e9658714320122973865421011e9783265410115968371542011b96873154201129874326510⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,504],0x821ba91238cba753866c4575c4a6b3376254c8947165b8495076a89abc,0x75759843602107575984632010757598643210075795843602107579584632010757958643210075798543602107579854632010757985643210074698715432007469875143020746987541032⟩) (.leaf ⟨[22,25,37,76,162,193,259,522,880],0xbac293c813754ab6945894a28356c4526b8761867087a9cb9abc,0x147894756302114795487623101469638574021⟩)) (.leaf ⟨[21,26,35,76,393,646,880],0x1baa29cb82c743653456654a8635c9725b5916c7806b789aabc,0x0⟩)) (.node (.leaf ⟨[13,35,81,154,262,740],0x4ba57925811c73806b3b5cc64a9809326a1a1209213c680b4947b1ac,0xc384976253100c284976513200c173986542100c094387652100bf95847613200bf95873264100be9587362410⟩) (.leaf ⟨[11,21,44,70,161,274,968],0xbac19398a474c6235647124368c873978256c65178b56087aba99abc,0x131986742513011c78963542011309876425031⟩))))

private def subTree_14 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,504],0x8c0ba99148ab2725b602a569347683176254ab8943716598ba34507689abcc,0x23219876504302321987654030232198765430023291876504302329187654030232918765430023298176504302329817654030232981765430023298716504302329871654030232987165430023298761504302329876154030232987615430023298765104302329876514030232987651430⟩) (.leaf ⟨[37,50,70,73,145,266,540,992],0xbac19ab82c78269353946c7539a6729b4617858067948cababc,0x1357986543210⟩)) (.leaf ⟨[19,37,73,134,496,778],0x4ba319238157658609254a042793015672501c486120cb0712cb9a83,0xc149287653100d359836741200ce49786351200cd9876543120⟩)) (.node (.leaf ⟨[19,37,142,328,752],0xba1b99283c37b296ac54674a54367b362c57985176b9480576a98cabc,0x916298574031091629875430108f5198764320080498765132008a921876543008792871654030879287615043⟩) (.leaf ⟨[13,26,67,134,289,564,968],0xba1b9c483c74962354882436ca7397826b65187c5607895ab9abc,0x1099857634210⟩))) (.node (.node (.node (.leaf ⟨[37,74,147,796],0x9bac090b8a175c23645912563477c4898536b6728b48176a956087a9abcc,0x4e592087461304e5928076431057498107653204d398176542004d398716450204e952087461304e9528076431057948107653204d938176542004d9387164502055982107654304b982176504304b98271605340519872106543⟩) (.leaf ⟨[7,41,50,74,81,140,276,992],0xcba019928237ab63457943687356c48267965187b5607a9cba89abc,0x13a7986510432⟩)) (.leaf ⟨[22,37,73,152,259,738],0xbac1913843c79a56b695c264357a4235678426759a7b195807698abcbc,0x10073986154200f683967514200ec73986451200e959876143200ee69875420310e894387560210ff94837156200e394837651200fa94873165200e894872615301019487651032⟩)) (.node (.leaf ⟨[26,44,67,133,817],0xbacb99c8a17233265496354c864b7273856a54276894516789a7809acbbc,0xaf692187543009f69385702410ae592876340109f69837504210ae598267304109c49876531020af962187543009f96385702410ae952876340109f96837504210ae958267304109c94876531020ac98241763500ac98427165300b398327605410a698371645020a69873614052⟩) (.leaf ⟨[25,35,69,134,276,488,522],0xba129c483a3742c6b685c354867a7b3962578471689590678a9bcabc,0x12a549876321012d6957824130124593876421012b689472513012c6987425310127597836401211a9874615302⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,56,961],0x1baa896280378562450ba35b4c312463b08137261c098a901356c8a279016547b,0x37298716504303729871654030372987615043037298761540303729876510430372987651403037928716504303792871654030379287615043037928761540303792876510430379287651403037982716504303798271654030379827615043037982761540303798276510430379827651403037987216504303798721654030379872615043037987261540303798726510430379872651403⟩) (.leaf ⟨[11,22,81,98,140,161,261,824],0x1bac89ac83275b506a344359b4a843c062b78671458790304c9983a,0x143983267541013e982756431013d987364512014298427653101379538674210⟩)) (.leaf ⟨[7,41,81,148,266,738],0xbaa191382c5749c6b695c264357423765c842567a97b195806798ababc,0xf695867143200f595768341200ea74986532100ee79865214300eb69875421300e694287653100e795738461200f196872154300f095873641200dc9873652041⟩)) (.node (.leaf ⟨[13,22,42,49,451],0x126ba94308c487301608357146974ba572c390a887b2a3c9ac419ba02cb01,0xa476980345210a476983054210a476984503210a476985430210a479680345210a479683054210a479684503210a479685430210a479860345210a479863054210a479864503210a479865430210a369871540320a36987510432093968715403209396875104320939867154032093986751043209398761540320939876510432⟩) (.leaf ⟨[11,44,49,69,134,274,728],0x1ba42924856573c0673851049934a73659231076102a8b0691bc8a2c4,0x12896871542301279687543021126869754321011a6978254301125976835412011e964875321011d97852641301129875264301⟩))) (.node (.node (.node (.leaf ⟨[14,19,37,969],0x6baa297388975163b5621a95416230183c7402713c8041396782c049ab,0x776987435210074598736420107459876340210779687435210074958736420107495876340210779867435210074985736420107498576340210779876435210074987536420107498756340210769876531420⟩) (.leaf ⟨[19,28,37,74,162,193,265,518,880],0x5ba809c78a97b04b6645314c72354c13246c0615280c2765899ab,0x14789367524011479837654210⟩)) (.leaf ⟨[11,21,44,50,193,326,920],0xba1c93b82478365725bc34a54c973b4928c681ab56079867a9abc,0x10a897416532010979861543201089687154320⟩)) (.node (.leaf ⟨[30,37,73,145,259,738],0x3ba1c9708ba875816c6b5a524637946372910425169951c90a061578,0xc493687154200c493867514200c493876541200c094278516300c094287561300c094728156300c094827651300c094782165300c09487261530⟩) (.leaf ⟨[37,50,70,73,138,145,796],0xbacb9ac8347292164351253489654c963a892b781655708697acbabc,0x1258910764532125891704652312589710564321228976543210125981076453212598170465231259871056432122987654321012f9812067543⟩))))

private def subTree_15 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,1009],0x6ba879018527936c857c4243659a783524687a94b157689aa90bc,0x0⟩) (.leaf ⟨[21,26,35,108,137,321,518,944],0xba1b9328c47236458c5984a753ac472ab56179c690768b89abc,0x1359854762310⟩)) (.leaf ⟨[35,69,137,274,540,992],0xba31923815754682598421347312669243176124308cb045605b97a,0xce98376542010ce9873652401⟩)) (.node (.leaf ⟨[14,21,41,114,899],0xcba0892081273162587354cb5743ac643795b8462579a8ab1890c69abc,0x88798546032108879856430210826987154032082698751043208897854603210889785643021082968715403208296875104320889875460321088987564302108298671540320829867510432⟩) (.leaf ⟨[19,41,74,116,133,262,920],0x9bac19658807546b3936520b0841c37b208a316c42708caa91c09b,0x1107982654310110789625430110c948276531010c9847265301⟩))) (.node (.node (.node (.leaf ⟨[11,21,102,920],0xba1c99b8257416bc93256487345c8637b68275c957186b9a4057689aabc,0x58698375421005869873542100589683754210058968735421005898637542100589867354210⟩) (.leaf ⟨[7,41,52,74,81,140,146,992],0xcba109ab80172363456542372354c87265b48176956087acb99aabc,0x14089765104321409876510432⟩)) (.leaf ⟨[11,21,70,168,304,961],0x7bacb9908a173c663549264387123678a54286c794517b689890a5cbabc,0xf668971350420f669871534020f268795104320ec68975043120ec69875401320e792876501430e798276054130f09872610543⟩)) (.node (.leaf ⟨[19,37,74,140,880],0x5ba869398ab701c0696c5292437135246042b658271c4589130456897caab,0xb469258714030b4692857413009d498765132009d49867531020b496258714030b4962857413009d948765132009d94867531020ad98217654300ad9827164503⟩) (.leaf ⟨[25,42,52,67,133,262,968],0xbac492b89c7396725364c814236ba834726896517895608795cbaabc,0x1296987154320129689751430211b948716532011b9847615302⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,992],0x7ba489a588373061c56b401293563c0124912345c678021a34578924057689bab,0x3a398761504203a398761540203a398765104203a398765140203a938761504203a938761540203a938765104203a938765140203a983761504203a983761540203a983765104203a983765140203a987361504203a987361540203a987365104203a987365140203a987631504203a987631540203a987635104203a9876351402⟩) (.leaf ⟨[11,21,50,76,161,321,518,920],0xba129cb8ac724653365748834c953b79254c47195b680a6879aabc,0x144798436521013e968734512013e9863754210⟩)) (.leaf ⟨[14,37,73,145,274,738],0x6bacb90182937a1c64395c25437642356b798427569aa715806798bcabc,0xf674968503210f674986530210f795876432100ee59768104320ee59786140320f195278604310f195287640310e895827640310e895872604310de98736150420de9876310542⟩)) (.node (.leaf ⟨[11,21,38,88,481],0x921ba90cb8abc752366345165423c847365b378256c9456178b978a09aabc,0xa786957032410a786957304210a786975240310a786975423010a789657032410a789657304210a789675240310a789675423010a679826350410a679826534010a679862043510a679862405310a579865134020a579865310420949587613402094958763104209498576134020949857631042⟩) (.leaf ⟨[13,22,35,81,266,484,641],0xba149258c3c7ab639256734865c473568ba892a56178c6807b499abc,0x127649872531012669847513201236982745310120698732541011f698735241011c598672143011a98567214301139876432510⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,984],0xba239cb89c75961256347864c783b672845c9451768b9a4057689aabc,0x786987354210078968735421007898673542100789876354210⟩) (.leaf ⟨[21,26,41,70,162,193,259,524,880],0xbacb9ac812734536645964a29356c45269b87157806789bcaabc,0x14695386724011469536874210⟩)) (.leaf ⟨[11,44,50,81,133,326,920],0xbaa19cb84c723645125348c954793a8725c6817b56087969ababc,0x10e897316542010d798615432010c968715432010b9873165420⟩)) (.node (.leaf ⟨[19,37,73,270,496,641],0x7baa89638c8b7546031579541463210c102b43809145c82c056279ab,0xc139726841500c139728645100c139762814500c139782654100c139768215400c13978625140⟩) (.leaf ⟨[21,26,41,70,193,290,908],0x7ba4190683871b607a45693854396c029345327c01859c0716cba98ab,0x12d789106453212879826054131287896204531123798654321011d958170642311d98571046321309782105643⟩))))

def rowsTree : BTree Row :=
  .node (.node (.node (.node (subTree_0) (subTree_8)) (.node (subTree_4) (subTree_12))) (.node (.node (subTree_2) (subTree_10)) (.node (subTree_6) (subTree_14)))) (.node (.node (.node (subTree_1) (subTree_9)) (.node (subTree_5) (subTree_13))) (.node (.node (subTree_3) (subTree_11)) (.node (subTree_7) (subTree_15))))




private theorem checkRange_add {tree : BTree Row} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange tree s a = true) (hb : checkRange tree s2 b = true) :
    checkRange tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩

set_option maxHeartbeats 128000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx rowsTree idx = true) := PLift.up (by
  have checked_part_0_a : checkRange rowsTree 0 12 = true := by decide +kernel
  have checked_part_0_b : checkRange rowsTree 12 12 = true := by decide +kernel
  have checked_part_0 : checkRange rowsTree 0 24 = true := checkRange_add rfl rfl checked_part_0_a checked_part_0_b
  have checked_part_1_a : checkRange rowsTree 24 12 = true := by decide +kernel
  have checked_part_1_b : checkRange rowsTree 36 12 = true := by decide +kernel
  have checked_part_1 : checkRange rowsTree 24 24 = true := checkRange_add rfl rfl checked_part_1_a checked_part_1_b
  have checked_part_2_a : checkRange rowsTree 48 12 = true := by decide +kernel
  have checked_part_2_b : checkRange rowsTree 60 12 = true := by decide +kernel
  have checked_part_2 : checkRange rowsTree 48 24 = true := checkRange_add rfl rfl checked_part_2_a checked_part_2_b
  have checked_part_3_a : checkRange rowsTree 72 12 = true := by decide +kernel
  have checked_part_3_b : checkRange rowsTree 84 12 = true := by decide +kernel
  have checked_part_3 : checkRange rowsTree 72 24 = true := checkRange_add rfl rfl checked_part_3_a checked_part_3_b
  have checked_part_4 : checkRange rowsTree 96 24 = true := by decide +kernel
  have checked_part_5 : checkRange rowsTree 120 24 = true := by decide +kernel
  have checked_part_6 : checkRange rowsTree 144 24 = true := by decide +kernel
  have checked_part_7 : checkRange rowsTree 168 24 = true := by decide +kernel
  have checked_part_8 : checkRange rowsTree 192 24 = true := by decide +kernel
  have checked_part_9 : checkRange rowsTree 216 24 = true := by decide +kernel
  have checked_part_10 : checkRange rowsTree 240 24 = true := by decide +kernel
  have checked_part_11 : checkRange rowsTree 264 24 = true := by decide +kernel
  have checked_part_12 : checkRange rowsTree 288 24 = true := by decide +kernel
  have checked_part_13 : checkRange rowsTree 312 17 = true := by decide +kernel
  intro idx hidx
  change idx < 329 at hidx
  by_cases h_0_7 : idx < 168
  ·
    by_cases h_0_3 : idx < 72
    ·
      by_cases h_0_1 : idx < 24
      ·
        exact checkRange_mem checked_part_0 (by omega) (by omega)
      ·
        by_cases h_1_2 : idx < 48
        ·
          exact checkRange_mem checked_part_1 (by omega) (by omega)
        ·
          exact checkRange_mem checked_part_2 (by omega) (by omega)
    ·
      by_cases h_3_5 : idx < 120
      ·
        by_cases h_3_4 : idx < 96
        ·
          exact checkRange_mem checked_part_3 (by omega) (by omega)
        ·
          exact checkRange_mem checked_part_4 (by omega) (by omega)
      ·
        by_cases h_5_6 : idx < 144
        ·
          exact checkRange_mem checked_part_5 (by omega) (by omega)
        ·
          exact checkRange_mem checked_part_6 (by omega) (by omega)
  ·
    by_cases h_7_10 : idx < 240
    ·
      by_cases h_7_8 : idx < 192
      ·
        exact checkRange_mem checked_part_7 (by omega) (by omega)
      ·
        by_cases h_8_9 : idx < 216
        ·
          exact checkRange_mem checked_part_8 (by omega) (by omega)
        ·
          exact checkRange_mem checked_part_9 (by omega) (by omega)
    ·
      by_cases h_10_12 : idx < 288
      ·
        by_cases h_10_11 : idx < 264
        ·
          exact checkRange_mem checked_part_10 (by omega) (by omega)
        ·
          exact checkRange_mem checked_part_11 (by omega) (by omega)
      ·
        by_cases h_12_13 : idx < 312
        ·
          exact checkRange_mem checked_part_12 (by omega) (by omega)
        ·
          exact checkRange_mem checked_part_13 (by omega) (by omega)
)
private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx rowsTree idx = true := all_rows_checked_wrap.down


private theorem init_row_5 : (rowsTree.get? 0).map Row.blocks = some [31] := by decide
private theorem init_row_6 : (rowsTree.get? 1).map Row.blocks = some [63] := by decide
private theorem init_row_7 : (rowsTree.get? 2).map Row.blocks = some [127] := by decide
private theorem init_row_8 : (rowsTree.get? 3).map Row.blocks = some [255] := by decide

private theorem no_nine_block_w10 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3 : 3 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (b0 : Finset (Fin 13)) (hb0 : b0 ∈ L) (hb0_card : b0.card = 9) : False := by
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let W := L3.biUnion id
  have hL3_card : 3 ≤ L3.card := hL3
  have hW_card : W.card = 10 := hw10
  have hb0_L3 : b0 ∈ L3 := Finset.mem_filter.mpr ⟨hb0, by omega⟩
  have hb0_sub : b0 ⊆ W := Finset.subset_biUnion_of_mem id hb0_L3
  have hrest_card : (W \ b0).card = 1 := by
    rw [card_sdiff_sub hb0_sub, hW_card, hb0_card]
  have hne : (L3.erase b0).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb0_L3]; omega)
  obtain ⟨a, ha⟩ := hne
  have haL3 : a ∈ L3 := Finset.mem_of_mem_erase ha
  have ha_ne : a ≠ b0 := Finset.ne_of_mem_erase ha
  have ha_sub : a \ b0 ⊆ W \ b0 := Finset.sdiff_subset_sdiff (Finset.subset_biUnion_of_mem id haL3) Finset.Subset.rfl
  have h1 : (a \ b0).card ≤ 1 := hrest_card ▸ Finset.card_le_card ha_sub
  have h2 := Finset.card_sdiff_add_card_inter a b0
  have h3 := hlin a (Finset.mem_filter.mp haL3).1 b0 hb0 ha_ne
  have h4 := (Finset.mem_filter.mp haL3).2
  omega

private theorem other_block_le_five (W b0 a : Finset (Fin 13))
    (hW : W.card = 10) (hb0W : b0 ⊆ W) (haW : a ⊆ W)
    (hb05 : 5 ≤ b0.card) (hale : a.card ≤ b0.card) (hinter : (a ∩ b0).card ≤ 1) : a.card ≤ 5 := by
  by_cases h5 : b0.card = 5
  · omega
  · have h6 : 6 ≤ b0.card := by omega
    have hsub : a \ b0 ⊆ W \ b0 := Finset.sdiff_subset_sdiff haW Finset.Subset.rfl
    have h1 : (a \ b0).card ≤ (W \ b0).card := Finset.card_le_card hsub
    have h2 : (W \ b0).card = 10 - b0.card := by rw [card_sdiff_sub hb0W, hW]
    have h3 := Finset.card_sdiff_add_card_inter a b0
    omega

theorem solve_w10_H4 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro L hsize hlin _hcov _hcore _h14 hL3 hle9 h5 _h3meet hw10
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let W := L3.biUnion id
  have hL3_card : 3 ≤ L3.card := hL3
  have hW_card : W.card = 10 := hw10
  have hL3_ne : L3.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨bmax, hbmax_L3, hbmax_ge⟩ := Finset.exists_max_image L3 Finset.card hL3_ne
  have hbmax_L : bmax ∈ L := (Finset.mem_filter.mp hbmax_L3).1
  obtain ⟨b5, hb5_L, hb5_card⟩ := h5
  have hb5_L3 : b5 ∈ L3 := Finset.mem_filter.mpr ⟨hb5_L, by omega⟩
  have h5_le : 5 ≤ bmax.card := le_trans hb5_card (hbmax_ge b5 hb5_L3)
  have hle_9 : bmax.card ≤ 9 := hle9 bmax hbmax_L
  have hne_9 : bmax.card ≠ 9 := fun h9 => no_nine_block_w10 L hlin hL3 hw10 bmax hbmax_L h9
  have hmax_all : ∀ b ∈ L3, b.card ≤ bmax.card := fun b hb => hbmax_ge b hb
  have hbmax_sub : bmax ⊆ W := Finset.subset_biUnion_of_mem id hbmax_L3
  obtain ⟨e, heW, heb⟩ := relabel_support_and_block W bmax hbmax_sub (by omega : W.card ≤ 10)
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1.pullback_coloring L e ?_
  let L' := L.image (Finset.map e.toEmbedding)
  let J := L'.filter (fun b => 3 ≤ b.card)
  let b0 := bmax.map e.toEmbedding
  have hb0_J : b0 ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨bmax, hbmax_L, rfl⟩, by simp only [b0, Finset.card_map]; omega⟩
  have hb0_card : b0.card = bmax.card := Finset.card_map _
  have hL'_lin : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hne₀ : a₀ ≠ b₀ := fun h => hne (by subst h; rfl)
    rw [← Finset.map_inter, Finset.card_map]
    exact hlin a₀ ha₀ b₀ hb₀ hne₀
  have hL'_size : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    simpa using hsize a₀ ha₀
  have hJ_large : ∀ b ∈ J, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hJ_lin : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL'_lin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 10 := by
    intro b hb x hx
    obtain ⟨hbL', hb3⟩ := Finset.mem_filter.mp hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hbL'
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    have hb₀3 : 3 ≤ b₀.card := by simpa using hb3
    have hx₀W : x₀ ∈ W := Finset.mem_biUnion.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hb₀3⟩, hx₀⟩
    exact heW x₀ hx₀W
  have hJ_ge : ∀ B ∈ J \ {b0}, ∀ U ∈ ({b0} : Finset (Finset (Fin 13))), B.card ≤ U.card := by
    intro B hB U hU
    rw [Finset.mem_singleton.mp hU, hb0_card]
    obtain ⟨hBL', hB3⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hBL'
    rw [Finset.card_map]
    exact hmax_all B₀ (Finset.mem_filter.mpr ⟨hB₀, by simpa using hB3⟩)
  have hJ_max5 : ∀ B ∈ J \ {b0}, B.card ≤ 5 := by
    intro B hB
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hB).1
    have hBne : B ≠ b0 := by simpa using (Finset.mem_sdiff.mp hB).2
    obtain ⟨hBL', hB3⟩ := Finset.mem_filter.mp hBJ
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hBL'
    have hB₀_L3 : B₀ ∈ L3 := Finset.mem_filter.mpr ⟨hB₀, by simpa using hB3⟩
    have hB₀_ne : B₀ ≠ bmax := fun h => hBne (by subst h; rfl)
    rw [Finset.card_map]
    exact other_block_le_five W bmax B₀ hw10 hbmax_sub (Finset.subset_biUnion_of_mem id hB₀_L3)
      h5_le (hmax_all B₀ hB₀_L3) (hlin B₀ hB₀ bmax hbmax_L hB₀_ne)
  have hb0_eq_prefix : b0 = Finset.univ.filter (fun x : Fin 13 => x.val < bmax.card) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heb x₀ hx₀⟩
    · rw [hb0_card, card_prefix_eq bmax.card (by omega)]
  have hreach : ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : rowsTree.get? idx = some row)
      (g : Fin 13 ≃ Fin 13), stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) := by
    have hcase : bmax.card = 5 ∨ bmax.card = 6 ∨ bmax.card = 7 ∨ bmax.card = 8 := by omega
    rcases hcase with h5c | h6c | h7c | h8c
    · have hst : stateOf13 [31] = {b0} := by
        have hd : decode13 31 = b0 := by
          rw [hb0_eq_prefix, h5c]; ext x
          simp only [decode13, Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> decide
        simp [stateOf13, hd]
      obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
        reaches_descending_from_seed (by decide : 0 < rowsCount) init_row_5 all_rows_checked
          J {b0} (Finset.singleton_subset_iff.mpr hb0_J) hst hJ_ge hJ_large hJ_max5 hJ_dom hJ_lin
      exact ⟨idx, hidx, row, hget, g, hsg⟩
    · have hst : stateOf13 [63] = {b0} := by
        have hd : decode13 63 = b0 := by
          rw [hb0_eq_prefix, h6c]; ext x
          simp only [decode13, Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> decide
        simp [stateOf13, hd]
      obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
        reaches_descending_from_seed (by decide : 1 < rowsCount) init_row_6 all_rows_checked
          J {b0} (Finset.singleton_subset_iff.mpr hb0_J) hst hJ_ge hJ_large hJ_max5 hJ_dom hJ_lin
      exact ⟨idx, hidx, row, hget, g, hsg⟩
    · have hst : stateOf13 [127] = {b0} := by
        have hd : decode13 127 = b0 := by
          rw [hb0_eq_prefix, h7c]; ext x
          simp only [decode13, Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> decide
        simp [stateOf13, hd]
      obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
        reaches_descending_from_seed (by decide : 2 < rowsCount) init_row_7 all_rows_checked
          J {b0} (Finset.singleton_subset_iff.mpr hb0_J) hst hJ_ge hJ_large hJ_max5 hJ_dom hJ_lin
      exact ⟨idx, hidx, row, hget, g, hsg⟩
    · have hst : stateOf13 [255] = {b0} := by
        have hd : decode13 255 = b0 := by
          rw [hb0_eq_prefix, h8c]; ext x
          simp only [decode13, Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> decide
        simp [stateOf13, hd]
      obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
        reaches_descending_from_seed (by decide : 3 < rowsCount) init_row_8 all_rows_checked
          J {b0} (Finset.singleton_subset_iff.mpr hb0_J) hst hJ_ge hJ_large hJ_max5 hJ_dom hJ_lin
      exact ⟨idx, hidx, row, hget, g, hsg⟩
  obtain ⟨idx, hidx, row, hget, g, hstate⟩ := hreach
  obtain ⟨c, hc⟩ := row_colored all_rows_checked hidx hget
  refine ⟨fun A => c (A.val.map g.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hA_elig : eligible13 (stateOf13 row.blocks) (A.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hA3 : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨A.val, Finset.mem_filter.mpr ⟨A.property, hA3⟩, rfl⟩)
    · have hA2 : A.val.card = 2 := by have := hL'_size A.val A.property; omega
      refine Or.inr ⟨by simpa using hA2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hAV : A.val ≠ V := fun h => by rw [h] at hA2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin A.val A.property V hVL' hAV
  have hB_elig : eligible13 (stateOf13 row.blocks) (B.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hB3 : 3 ≤ B.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨B.val, Finset.mem_filter.mpr ⟨B.property, hB3⟩, rfl⟩)
    · have hB2 : B.val.card = 2 := by have := hL'_size B.val B.property; omega
      refine Or.inr ⟨by simpa using hB2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hBV : B.val ≠ V := fun h => by rw [h] at hB2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin B.val B.property V hVL' hBV
  have hne_map : A.val.map g.toEmbedding ≠ B.val.map g.toEmbedding := fun h =>
    hne (Subtype.ext (Finset.map_injective g.toEmbedding h))
  have hmeet_map : (A.val.map g.toEmbedding ∩ B.val.map g.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]; exact hmeet.map
  exact hc _ _ hA_elig hB_elig hne_map hmeet_map


end E19Cert13_w10_H4

open E19Cert13_w10_H4 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := solve_w10_H4
