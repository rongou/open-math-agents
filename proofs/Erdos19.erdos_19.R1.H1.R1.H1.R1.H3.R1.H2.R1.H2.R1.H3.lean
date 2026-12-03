import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Step proof for Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3 (n = 13, |⋃ L₃| = 10, max |b| = 4, ≥ 2 4-blocks).
-/

open Finset
open scoped Classical

namespace E19Cert13_w10_H3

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
  | _ => []

def candsLe (ms : Nat) : List Nat :=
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

theorem mem_candOfSize (x : Nat) (hlt : x < 1024) (h3 : 3 ≤ popM x) (hmax : popM x ≤ 4) :
    x ∈ candOfSize (popM x) := by
  generalize hk : popM x = k at h3 hmax ⊢
  interval_cases k
  · exact checkSizeList_mem 3 0 1024 (candOfSize 3) check_cand_3 x (Nat.zero_le _) hlt hk
  · exact checkSizeList_mem 4 0 1024 (candOfSize 4) check_cand_4 x (Nat.zero_le _) hlt hk

theorem mem_candsLe (x ms : Nat) (hlt : x < 1024)
    (h3 : 3 ≤ popM x) (hle : popM x ≤ ms) (hmax : popM x ≤ 4) :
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
  blocks.foldl (fun acc b => min acc (popM b)) 4

theorem le_minBlockSize (blocks : List Nat) (k : Nat) (hk : k ≤ 4)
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
  exact hgen blocks 4 hk hall

def rowCands (blocks : List Nat) : List Nat :=
  (candsLe (minBlockSize blocks)).filter (quickFits blocks)

def rowsCount : Nat := 1138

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
    (B : Finset (Fin 13)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 4)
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
    (hmax : ∀ B ∈ J \ J0, B.card ≤ 4)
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
      (∀ B ∈ J \ J0, B.card ≤ 4) →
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
    have hBg_max : Bg.card ≤ 4 := by simp only [Bg, Finset.card_map]; exact hmax B hB_sd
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
  .node (.node (.node (.node (.node (.node (.leaf ⟨[15,113],0x71809c2563ba9878ba4169c0685a0b594514203ca6c371b20483627415bc645bc029,0x832198765400073290548761007329504876100732954087610073298760541007329876504100732987654010062198765430007392054876100739250487610073925408761007392876054100739287650410073928765401006291876543000539817605420053981765042005398176540200539871605420053987165042005398716540200539876105420053987615042005398761540200793205487610079325048761007932540876100793287605410079328765041007932876540100692187654300059381760542005938176504200593817654020059387160542005938716504200593871654020059387610542005938761504200593876154020059831760542005983176504200598317654020059837160542005983716504200598371654020059837610542005983761504200598376154020049871326540004987312654000498732165400049876541320004987654312000498765432100039876543210002879265143000287926541300028792654310002879625143000287962541300028796254310002879652143000287965241300028796524310002897265143000289726541300028972654310002897625143000289762541300028976254310002897652143000289765241300028976524310002987265143000298726541300029872654310002987625143000298762541300029876254310002987652143000298765241300029876524310⟩) (.leaf ⟨[11,81,98,146,164,261,312,524,960],0x4ba3192381575869250a0457930167201861209cb06214a653ba74,0x45b4986175320⟩)) (.leaf ⟨[21,26,35,70,360,385,652],0x4ba8c9678ac97906283154b13479650a23562ba25160a780ba601c398c,0x35b7489605321331839765420134f79846053213437983654210357789632541034e98547063213569758316420⟩)) (.node (.leaf ⟨[11,21,97,134,306,588],0x9ba419a286057c1586ba6b5a873482c273c4911627cc41298c0b9600b15a,0x22c9837654210226869754321022b894735621022a8947625130229693785412022b984376512022a98467523102299638745210228895472613022898574623102279857623410⟩) (.leaf ⟨[7,88,97,146,265,308,554,644],0x5ba219628b18757b68a09c5a834aa03b36295471c5c40596460721c8,0x3d85391842760398298761534041493108457623cd9381765402⟩))) (.node (.node (.leaf ⟨[11,21,97,178,204,774],0x5ba6b9ac8907cb74612415232345608234967392c061c1708567589ab,0x13d69187543201307982516340130798526143012c798562143013d96187543201309782516340130978526143012c9785621430⟩) (.leaf ⟨[11,21,70,152,224,306,556,769],0xcba2094580b7693268a985814bc763c0672b3a41c853027c1401559b,0x3ad49287536013ad49827063513ad94287350613ad9482760531⟩)) (.node (.leaf ⟨[22,37,67,152,298,452,521],0x2ba739978c497b8560185a3b31426a9c63450289041566b0325112074b,0x2fd65897043212fc69581732402fa59378642012cc69831754202f669837154202f569873152402a1958761432026d9875306421⟩) (.leaf ⟨[11,37,70,120,140,273,418,530,705],0xba32913842c74b6ca45c7543673ab56279c9818905b6a89abc,0x43165987423104344398765021⟩)))) (.node (.node (.node (.node (.leaf ⟨[14,21,41,195,786],0x9ba0b9218ac72b536c4125364736458c843756b9452678a9781b6708ca9abc,0xcd79583624100c559487603210a369587430210cd79853624100c559847603210a369857430210cc69874530210cd97583624100c595487603210a396587430210cd97853624100c595847603210a396857430210cc96874530210cb98674153200ca98674530210bf98576104320cb98764153200ca98764530210bf9875610432⟩) (.leaf ⟨[7,41,74,112,145,274,388,524,674,833],0x1bac49ac82b73568725463454736c9562ba79818907689bacabc,0x0⟩)) (.leaf ⟨[11,21,168,208,262,353,562,588],0xcba2194b8c12745836a4536479536a5928c6719b7806a789acbbc,0x3829308721654381691873254037b9286710543⟩)) (.node (.leaf ⟨[11,21,70,152,225,306,556],0x4ba0192b8c1273473645ac53645c9536b5729c8916b6807a879aabc,0x2638957621430263987564321026298765432102618957632401261897560423126198576230412619875640321⟩) (.leaf ⟨[25,38,69,112,131,266,680,788],0x9bac19ac8047312645c3b54234b65398629a57168978056978baabcc,0x41b798146530242698327654103e59387145620⟩))) (.node (.node (.leaf ⟨[13,19,74,161,294,596],0x4ba259c18b637a9706523257bab4609073425c8582c9c16b860ca4101a29,0x1ec97486532101a776948503211a665987432101eb89467513201ea89476532011a269853704211e998527643101e897586243101e79846751320163958276431016595867314201e489567214301619876420531⟩) (.leaf ⟨[7,26,41,81,162,324,564,904],0x5ba029ac8947106a3385792340b873c492a5c6175461089c16b05293,0x3f47982645301⟩)) (.node (.leaf ⟨[19,37,70,156,360,386,521],0xba729a18b6c7415639875029b4a0215634325739164228063415c8097,0x342647892530130e539678401230f6843975201345694837521033a6984725301344698742531034358972643012ba9832765410⟩) (.leaf ⟨[7,28,41,74,100,145,274,674,833],0xbac493281375ac64695426435c45386c57269a7818b07ba989abc,0x43d987654032143c9867543021⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[19,44,197,778],0xcba149a98207c48365c01532a4724635ab653978382769471698a560879abbcc,0x6249280731650624928706531062498207316506249827065310652798104635061298716543006129876130540629428073165062942870653106294820731650629482706531065729810463506192871654300619287613054065982710645306187291645030618729610345065987210645306187921645030618792610345⟩) (.leaf ⟨[11,49,76,82,164,261,408,642,864],0x4ba3192381575860925a0457932167201861703cb06214a65b2a34,0x45049856170324569821765430⟩)) (.leaf ⟨[21,26,35,73,134,356,904],0x9ba0b9218a37146253c546624358a975388726a48176c56087bcb99abc,0x364798560342133c798365240136b897632541036298657043213609867315402⟩)) (.node (.leaf ⟨[26,35,69,148,393,616,774],0x9ba5691b8c1782467a735a065423190834c26a82135370ac0c2b8b7,0x24f498761532024c9571806324249957820631423d9821765403⟩) (.leaf ⟨[13,35,82,134,184,273,584,804],0x4bac090181b74c326458c5a2348a5366928b7615985706897ba9acbc,0x3b4592876431042096418375023c7938764150241e9831765420⟩))) (.node (.node (.leaf ⟨[13,22,177,202,259,608],0xba16963849c7ab2b61a95cc7405941382ba382574a0821c4740bc7a01b9,0x19853298674101945398617402194539687142018e439876502118b493876502117e5986710432167943876502117b9483716502174948176502317b9487361520174948715603215e9587612430⟩) (.leaf ⟨[14,21,41,67,228,344,386,560],0xba129c384a4752c6a3b599546863b96927a48167a57086ccb789abc,0x3d486975430213d386975423103d489674503213d38967453210⟩)) (.node (.leaf ⟨[19,37,73,134,184,266,340],0x9c0ba9ab683c1708726b71354c63a452431482c0851462570c657899ab,0x30795487632013129587463210311948675231031298547623103119847653210307987546321031196748523013119768453201305986754103227193287654102719873265401⟩) (.leaf ⟨[13,22,42,81,131,228,289,408,578],0x8ba7592781a472406bc95b3640a1b3c90c284531c6104a531920ba,0x44897865432104468976325401⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,97,166,792],0xcba6099683b7c0a861b24152329453082345c57234c603145761405c6789ab,0x10a897126543010169387542101097982436150109798246351010a98712654301019638754210109978243615010997824635101089872415360108987245163010598736254101059873652140⟩) (.leaf ⟨[14,35,73,82,148,168,273,356,517,898],0xcba109918327236bc845c5746a4537b8a626817906a87c9b9abc,0x46d698731542046e6985720341⟩)) (.leaf ⟨[21,26,38,41,195,332,624,896],0xba129238347a567b546864a9c836a4928b5c179670abc3789abc,0x0⟩)) (.node (.leaf ⟨[13,19,38,74,212,312,385],0x26ba95b4841371256cc3859438a4a4b3c7c12367019289703ba0b8ac5,0x2a395847623102a294786530212a194876523012a398574632102a297468503212a198467532012a0987546320129f976485231029f967845321026a9873564210⟩) (.leaf ⟨[13,22,35,74,81,164,408,864],0xbaa1912823744b653459c4378736b78256a65187c56079bca989abc,0x42489764351024248976453120⟩))) (.node (.node (.leaf ⟨[11,21,70,216,289,674],0xba21912838c747b6c53854a345c6463ab7942675c867198590768ba9abc,0x21c849276531021b749861532021a849756231021983967451201705981764320172698574213020194368570212099386725401217948675213016a9876452031⟩) (.leaf ⟨[14,21,98,131,184,265,592,804],0xcba0191283b74c23645845a746483ba7926865179856089cac79abbc,0x40996328745013be93876154024049843765012⟩)) (.node (.leaf ⟨[52,74,137,290,325,529,646],0x5bac090983a17c4267513548936459b24356a78b29781a6c07968abbcc,0x28721986705432ff189206753434229781605342ff812960754334292876105432f198120675342f18921607543⟩) (.leaf ⟨[19,37,84,104,134,265,432,522,705],0x1bac292483ac7356b93548b45473595627c868157a7908b6a9cabc,0x45075984630214579681754302⟩)))))

private def subTree_1 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[15,240],0xca89bcba983210723016103250123476543ba9867452ab895476198ba4567089abcc,0xa210543987600a215043987600a215403987600a215430987600a219876054300a219876504300a219876540300a2198765430009291876054300929187650430092918765403009291876543000929817605430092981765043009298176540300929817654300092987160543009298716504300929871654030092987165430009298761054300929876150430092987615403009298761543000992187605430099218765043009921876540300992187654300099281760543009928176504300992817654030099281765430009928716054300992871650430099287165403009928716543000992876105430099287615043009928761540300992876154300043219870654004321987605400432198765040043219876540004329187065400432918760540043291876504004329187654000432981706540043298176054004329817650400432981765400043298710654004329871605400432987165040043298716540⟩) (.leaf ⟨[26,41,70,81,131,180,261,524,802],0xcba5192383b7ca126345465c9546b843569792a8167087ac89abbc,0x46079538642104539653874210446954876132046495847612304639854761320⟩)) (.leaf ⟨[25,35,69,134,232,274,780],0x1bac792986078a7462cac5b753401a28b338209061352950a321b9cb4c,0x35e97486153202da892765431035187936154202dd897265430135b96873254102c2932876541034c9876415032⟩)) (.node (.leaf ⟨[19,37,73,142,385,624],0xba3191c8bab7c45623925342349576354cb67245ca58167ba8907869abc,0x22d924387165022d924837615022d9248736510229936258417022993628547102299365281470229936825741022993658217402299368527140⟩) (.leaf ⟨[11,38,76,81,133,184,274,801],0xba1c9258427bc316245635c96437936b84256c571869a807a89babc,0x40489527641303b189476532013f9789365420140189765240313fc97528641303ed9852764301⟩))) (.node (.node (.leaf ⟨[7,41,81,154,354,900],0x4bac19a280c7196343854a23465c75386c672598a8b1a560798b79abc,0x1387982451630138798421563013398735621401339875326140⟩) (.leaf ⟨[22,42,49,67,133,265,588,898],0x3bac094b89c724653015324c124735b7538986279a8167086acb9abc,0x39495832746103a895837246103a395873642103a8985327641039498537264103a39857632410⟩)) (.node (.leaf ⟨[19,37,84,168,329,390,522],0xba519cb8a14722c64582534738465b9a637952c87918a6708ab69cabc,0x30065890732412ff65987043122fe89156730422fc69387054122e859186743202f769830742512f469870153422a3968701534226c9872165403⟩) (.leaf ⟨[21,41,67,134,216,266,356,560,897],0xcba219128a374b6c345c674b78359528a5617988906a7c9babc,0x4326987542130⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,35,81,150,778],0x8ba169a58c37a4976b20495278c21406a7235168502418304136c0732c95ba,0xd279628354100c779682543100a459387642100d179832465100d069837541200c569873154200c069873541200d297628354100c797682543100a495387642100d197832465100d096837541200c596873154200c096873541200cf98732465100ce98637514200c398673514200cc87943615200ca98743651200bf9876421530⟩) (.leaf ⟨[19,38,74,140,161,280,321,517,624,898],0x7bac19a285371c6b245c35494835996275a8916b076789bacabc,0x0⟩)) (.leaf ⟨[21,26,38,41,67,204,368,897],0xba1292584373c64645c88946a783ac9b28656179ca70b7589abc,0x0⟩)) (.node (.leaf ⟨[19,37,70,170,284,385,585],0x9baac93081417bc86a3635247824395c7b31425c0516c27045689ab,0x265937826514026493786542102659738625410264973856412026279864352102619583276140261985372641025f9875236410⟩) (.leaf ⟨[35,52,69,74,137,273,658,780],0x4ba879398157c2b6073015c42a6849723b0c6209016bac021ab9c837,0x42878921564303e695318642703e6935814672042495812673404249852176430⟩))) (.node (.node (.leaf ⟨[11,28,49,194,325,550],0x2bac196b85037a94c6b87521098403251538c426502c3910674026418c7a,0x1de98576432101aa76985043211a865987403211ee79586043211ed695874031219579468532101a5798260543118969837504211d498671543021e997586043211e89657840321166968735041216495876143021e589573604121629874260531⟩) (.leaf ⟨[11,22,44,81,98,133,408,801],0xcba109a282b7c31624563589743c4935b84275c56187a780b699aabc,0x3f889637452103e189675432013f789736514203f689736450213f59783645021⟩)) (.node (.leaf ⟨[7,25,42,52,193,332,898],0xba189c98a17326c2357b647c45a89563a9842b59718b45067801b0c2a,0x346897516432033b8975612340332698715432031395871643202bb9874615302⟩) (.leaf ⟨[7,52,76,146,161,265,354,522,593],0x1ba4292485c5730a068785683469731026920145613c01a3b2b5a7,0x440654978321043a549876302145259387640124529538674021⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[39,89,394,660,864],0x6ba7c9958817a46332590346c4036b1927ca2715bacb043a0bc16,0x0⟩) (.leaf ⟨[11,22,76,98,133,184,273,545,960],0x9ba029768407cb6a154534b8283a93c28ab841705150a362c9206b,0x4589487256031⟩)) (.leaf ⟨[13,19,38,74,385,660,864],0x4ba819708987536b195a3746a20532bc816b2a1c21a96ac0b96c014387,0x369957683142036598574603213619876532410⟩)) (.node (.leaf ⟨[26,35,69,148,393,556,834],0x9ba3c9cb86074a86b8253c45142736243045260618917068579acab,0x2504987615320249967810532423c98421763502468972106435⟩) (.leaf ⟨[13,35,81,134,184,274,584,804],0x1ba429248c57109063878548345573139210a610246c03546a72bb98,0x3d3592876431041396418375203c89328765410⟩))) (.node (.node (.leaf ⟨[13,19,97,138,212,294],0xc28ba940583147c5206b7465b8ba43269c37a10163203b14971026a923c4,0x1aa98276543101a998726543101a898765243101a798576413201a697865432101a589372654101a489267543101a38963751420188897265430118989763254101a289763514201a1895673142014e96287543101a09873651420160965873142015f9876421530⟩) (.leaf ⟨[14,35,73,116,133,274,424,529],0x1ba4292487c576906853785383415731639251a610246c03a0bbc298,0x3d686937425103d575896341203d389547632103d079386542103ce79836524103929853764201⟩)) (.node (.leaf ⟨[13,19,38,120,193,266,660],0xcba1b901823274246356354bca74c853ab7926b48169c56079887a9abc,0x31796847523103169687453201315658794231031179836542012796987453210314975846320130196847530213139687453210⟩) (.leaf ⟨[11,28,49,70,133,232,321,402,546],0xba1294c83ab7c256434597345c9637a58267c8916708b6b89aabc,0x4499684752310448968475312044789736254104429786354120⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,50,73,401,556],0x9bac896587407b8b619a765423a3420143285512364c32160c572703801cb9,0x10d8692754310102649853720110d8962754310102694853720110c7983615420108498265730110b978316542010795837641201099482657301100948765230110b98731654201079853764120109984265730110098476523011069874625031⟩) (.leaf ⟨[22,25,37,98,140,193,266,432,515,836],0xbac193c8a27b54623549845a45368c8b279156709786ac9babc,0x46e5987462310⟩)) (.leaf ⟨[7,26,44,145,226,289,340,585],0xbacb9418214736ac623548645c5739c9526b6817a79087b9aabc,0x38e965834721038d859736421038d895763412038c987621543038b9758641320⟩)) (.node (.leaf ⟨[14,21,35,73,146,312,612],0xba4192b8c12734346a59c56a345c653ab7629a87165b58076c8799abc,0x2a9986753420129f769854320127987965342102a889675403122a789675342102a698756423102a598675340122a4986753421029a9784652301⟩) (.leaf ⟨[11,21,44,50,70,385,664,864],0x1ba35976853720646958c843a073598c204a941ba6a20483c2b30b1c,0x0⟩))) (.node (.node (.leaf ⟨[7,25,44,178,322,705],0x5ba349798a4375976825b0a10423521374a0a8201647061c56b0271b9c83,0x1dc85972643011d5859762431021c749865032121a5498673021173598763402117149876513021f994387605211e8943867501218f948716532020d948763502116b9874615032⟩) (.leaf ⟨[11,44,50,70,81,133,408,801],0xbaab92c8327c1362459458c65434635a78265c57186b89079ab9abc,0x40c89637542103a8896754320140b89736514203a3897652403140a9873165420⟩)) (.node (.leaf ⟨[13,22,35,74,81,184,804],0xcba1090183274a236b459b5ca945c843ab6829a75186c57069b7689abc,0x34b89706345213138976534201313897654321034b98706345213139876534201313987654321034a9873654021⟩) (.leaf ⟨[11,21,44,70,146,161,321,600,802],0xbaa19c38127342c6534575946c7639b45267c8716807b8a9a9abc,0x45f893674512045e983765241045d9836745120⟩)))))

private def subTree_2 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[27,101,390],0xc10ba9012824379246c583654c3954b6a745836b7a76c28957b18968a079abc,0xe517069824300e517609824300e517980642300e517986042300d419876532000e571069824300e571609824300e571980642300e571986042300d491876532000e598170643200e598176043200d487196530200e598710643200e598716043200d487916530200d487651903200d487659103200c928170654300c928176054300c928710654300c928716054300c982170654300c982176054300c982710654300c982716054300b958472631000b958476231000b958742631000b958746231000b985472631000b985476231000b985742631000b9857462310⟩) (.leaf ⟨[21,26,38,73,131,240,289,524,834],0xba219128ac7b454636549346a49375c75296b8716807c8b89aabc,0x45596587413204519758643120⟩)) (.leaf ⟨[25,35,69,134,274,300,712],0xbaa49398c4375c76b925bc8684091a5b38c2357516481607a8202a93c,0x32e729865431035a968732541035069758240312bd9328765410358974832651034d9784326510⟩)) (.node (.leaf ⟨[7,41,81,228,386,538],0xba879ab84597a956314251923461a783c42c12605a3614b14023b028769,0x22f938275641022f938726541022e938765421022d4298765310226492876531022b948265173022b948621573022a948573612022a9487563120⟩) (.leaf ⟨[25,37,67,134,176,266,340,616],0xbac19a283137452c6b345c654b79368725a46179858067989bacabc,0x41397186453023b696875423103fb89274563103d589765143023f09318657420⟩))) (.node (.node (.leaf ⟨[7,41,81,154,452,802],0x1ba429248c576a06378501834106973015692537a56143b0751ab2c48,0x13e492876531013a79825416301327984625130135798645213012f9876325140⟩) (.leaf ⟨[7,41,81,100,138,274,540,897],0x7ba0595981b73064ba845630a1482c2317982c3231c9b4602b04159a,0x3b168927453013b169872543013a596827415303a59867214530⟩)) (.node (.leaf ⟨[7,97,148,170,274,332,521],0xba1c9418282735a964c3456c2347589b3c682a9761b857069a879abbc,0x2f96439875210300649837521030069438751202fd67948152302b359837642012fd69784153202b3589736402126e9428765310⟩) (.leaf ⟨[50,84,104,131,261,408,521,676,834],0xbacb9128a57436c345b76455c398278916a67059a7689cbabc,0x4319876542103⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,49,70,387,538],0x1ba4292481c570a063517856349834067973624b6925730b56123c072cb81a,0xc874938652100b774983652100a554978630210c879438652100b779483652100a559478630210d479843652100c259837642100ce59873640210d395843762100c695847163200c1859476032109b95874613200d0958736402109895867240310d398543762100c698547163200c1895476032109b98574613200d0985736402109898567240310cb7985460321⟩) (.leaf ⟨[21,41,50,70,138,193,259,344,420,524],0xcba019ab8c427324657354c3546b96389258176708a679acbabc,0x46998467352104699864372510⟩)) (.leaf ⟨[11,21,44,50,193,326,600,928],0xba2b9128437956345bc74a5793b68c269681ab560798c87a9abc,0x0⟩)) (.node (.leaf ⟨[7,42,76,210,308,385,537],0x7ba15901823874896ac265c015344b3529423cc017aac02b697b098,0x2669584762013265648975320126698574621032656847953021263798436021525f9872465310⟩) (.leaf ⟨[7,84,98,145,172,265,522,816],0x1ba429248c57019065327858345731039215a610326c03416c94bb78,0x4135942867301428489276531041096428573013ec9438765201⟩))) (.node (.node (.leaf ⟨[14,21,41,114,193,771],0x1ba429248c5760a0631785061834572973158206927345a56133c0abc41b,0x195694718352019569478153201ea69485713201ea69487531201886982571430188698275413016469872541301646987521430195964718352019596478153201ea96485713201ea964875312018896825714301889682754130164968725413016496875214301e298572641301e29857621430⟩) (.leaf ⟨[13,22,74,97,131,273,420,568],0xcba87920819170426b3aa655b43c643a5382c70314571905247689ab,0x3fb96817534203e795876342103fa98327645103f998726541303f59843716520⟩)) (.node (.leaf ⟨[19,38,56,69,137,330,900],0x3bac799b8a9742613805324c61423585c341527b0815c260a5767899ab,0x2f57984065231336897361542033e698715432031d95871643202e998421753602bc9843715620⟩) (.leaf ⟨[21,38,76,131,176,265,338,522,609],0xcba209018a127453b6c645ca34b4536785627989817908c7b9aabc,0x43e862975431043f769854302145379385640124539738654021⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,154,228,297,593],0x7ba159018746789c963a456804619234158234b72c1054363012b0a9,0x685419876320067437659802106743798652010664978265301066497658203106694728563010669475628031⟩) (.leaf ⟨[11,22,49,76,98,133,424,720,769],0x9ba0b9ac84173264135425437635984265c57186a680b7cb99aabc,0x4595987246031⟩)) (.leaf ⟨[11,21,97,146,268,550,960],0x3ba5b9658c67706295749248ca11736a4c00829c8c105a40c281abbb39,0x35456798214303369478306251336974836052136b978562143036a9786521430⟩)) (.node (.leaf ⟨[21,35,152,300,322,585,646],0xbac19428b1475a5693657c423456795c3892b781a96709a68cabbc,0x24d527980643124a597820643123f921876543024098420765132479872106543⟩) (.leaf ⟨[14,19,37,73,212,385,546,792],0xcba019348a27b4b6c5235947954c8736b7926b56179a6807a8c89abc,0x40596841753203c695837624014029857261430⟩))) (.node (.node (.leaf ⟨[7,41,81,154,354,388],0xc01ba924a812c7392648345a6b345c75836c4762598aa8b1567098b79abc,0x1ad92857164301ad92875614301ac91854763201ad98216574301ad98261754301ac981765432018b98725614301ab968254713018b98752164301ab96852741301ab98647251301ab986745213016098735620411609875326041⟩) (.leaf ⟨[11,38,69,120,146,268,417,529],0x4ba5791982987b35640c0156a64b803a4cb20196c187a720ca507849,0x3d485947631203d174896532013d789547632103c179486513203d579386540213cf79846532013939584763201⟩)) (.node (.leaf ⟨[19,37,73,134,240,266,540],0xba8197285157a3246094653aa84667391532019c1230390412c4b8875,0x31c963875420131b968375241031a9687354210319859674231027c693875421031169728543012a1697835420131896287543103039684753021⟩) (.leaf ⟨[13,22,42,81,161,259,356,408,704],0xbaa19c28b23754636547543c9835b8926a4c17586708c679baabc,0x43f9854217630⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,224,294,600],0x7ba8692580a174b3869125b9346ca4b3c9860235ba091a2cb540c13a917086,0x10e9718653420103639875421010d492863705110d492867350110a2917843650102298716543010d942680537110d942685073110a9218765430102928174365010798276145031079827641053⟩) (.leaf ⟨[11,21,50,97,194,268,385,518,680,848],0x9ba0194281c7a46835b35482b38956297c6719780ac486ab9abc,0x0⟩)) (.leaf ⟨[11,21,70,152,225,306,556,769],0xba419cb85273424675ac53645c9536b6729c8916b780a879aabc,0x38d694873251038d698471523038d964872315038d9684751320⟩)) (.node (.leaf ⟨[11,21,70,97,152,306,556],0x4ba1090b8c21743726345ac563845c9536b6729c8916b5607a887a9abc,0x2ad98765432102a0879165432027a87965432102ac89716542302ab89765324012aa897654213029b79826053412ac98716453202ab98765230412aa987652431029b9782650431⟩) (.leaf ⟨[11,21,50,76,97,134,424,848],0x8ba0799482974c560765a5248403261c235063180731062cb1b48975,0x42589765432103f67985146032⟩))) (.node (.node (.leaf ⟨[13,22,42,177,321,706],0x7ba8199c803874256095273ab4650623510b8402ab5165612c3078ca1439,0x1dc75980634121dc759860431221b649758032121b6497853021174698725403117469875204311f395386704211f395387640212189587164032218958761043216d987216504316d9872610543⟩) (.leaf ⟨[11,21,38,97,146,268,600,897],0x9ba349cb82c7126430152347345c8735b65278c56187ba806a999abc,0x3a8958476320140b96874152303a8985473602140b9867451320⟩)) (.node (.leaf ⟨[21,26,38,67,161,204,777],0xba1c9318a4759456bc235467824356a9973c6927b56187c780a8b9abc,0x30189476153202cd89375642012ce89732654102a5798462531034c897631542030198476153202cd98375642012ce98732654102a5978462531034c987631542034a9874326510⟩) (.leaf ⟨[7,25,44,84,161,194,266,562,833],0x9ba1c9018327452364b5c76547c84356c5627b8a71780a89b99abc,0x4608947650321456894756302144b975862431045e9638574021⟩)))))

private def subTree_3 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[15,113,897],0x4ba5899086c7036ba82156ba164a5bc23760198892c754303710c95427501ca,0xf398276154000f398276514000f398276541000f398726154000f398726514000f398726541000f398762154000f398762514000f398762541000f938276154000f938276514000f938276541000f938726154000f938726514000f938726541000f938762154000f938762514000f938762541000f983276154000f983276514000f983276541000f983726154000f983726514000f983726541000f983762154000f983762514000f9837625410⟩) (.leaf ⟨[21,26,38,76,131,240,265,545,834],0x7ba859698137a20169251a041324360a5c2b04361480243b8c9756,0x4616958741320451796854302145f9758643120⟩)) (.leaf ⟨[25,35,69,134,274,456,556],0x9bac697c814073ab688153b45742a36023382a0251476140568759c9ab,0x331729865431035d97486153202da793865421035287936154202dd7983654201359974832651034e9784326510⟩)) (.node (.leaf ⟨[19,37,73,142,368,896],0xcba019208ab732645135247543686354cb68275ca47186ba590678c99abc,0x22c398247516022c398274561022c398427156022c398724651022c398472165022c3987426150⟩) (.leaf ⟨[26,38,76,81,131,261,432,553],0xcba3b99487487501645a875ca548693cb50269c2310ab720a0bc9847,0x40895827461303b5958764320140f98517463203d598476530213f3897364520140178965140323f59482756301⟩))) (.node (.node (.leaf ⟨[7,41,81,394,660,864],0x3ba179718ab75961625495468c0368a082b475861b3a02c04a8032719,0x13989726531401399876235410⟩) (.leaf ⟨[22,37,73,112,131,266,652,785],0x7bac096184c72936ac01854095241063ac85241341287a903b96b2c0,0x3b569827354013b3698724530139795328647103ab95382674103a59482756031⟩)) (.node (.leaf ⟨[22,35,69,202,300,400,521],0xbaa19c4822c75486359354ac3546786b3a892b67618a570689cb79abc,0x2ff64918752302fb53987642012ff69481753202fb59378640212ad68921754302f869837052412f8689730542126f9873416520⟩) (.leaf ⟨[13,22,42,67,145,228,289,344,898],0x7ba839518cb72861425a904cb093ba1625b351a40747901b8ac,0x4339876325410⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,42,84,153,801],0x6baa09c28197cb046ba5985a23b479c4135785328067c87125436750c12109,0xd589637451200c749387560210a669485732010d379836504210d148935762010a349876153020c049876510320d598637451200c794387560210a696485732010d397836504210d184935762010a394876153020c094876510320d498630754210cf98436752010c39847156032⟩) (.leaf ⟨[21,41,50,70,138,193,259,268,600,676],0xcbaa190b8c527314652354c3547b9637928715680768a9acbabc,0x46a965783421046a9675382410⟩)) (.leaf ⟨[13,22,35,74,145,228,312,833],0xba1294c8237453469b5ca546c863ab6927a57186c780b7899abc,0x37c895764132038489576342013839857634201⟩)) (.node (.leaf ⟨[19,37,70,201,298,540,896],0xba159428a372463536548c97465bacb37c2968916b6807ac879abc,0x2635892176043263859271640326389572164302609871346520⟩) (.leaf ⟨[14,37,50,67,137,404,600,769],0x9ba319ab8c27414635235648c7c4853694827a56187b6708cb9a9abc,0x40769481753203e75938762401428968327541040395782614304278963275410⟩))) (.node (.node (.leaf ⟨[13,19,74,116,161,774],0x3ba27950806781486ab2ab56c8c4b2a14307925652c791b8910c35440c68,0x1ee89527643101ed89576143201eb794586032116369817543201a3798536042116569857214301ee98527643101ed98576143201eb974586032116396817543201a3978536042116596857214301e39856721430⟩) (.leaf ⟨[13,22,42,67,145,289,708,792],0xba1c99284b75a46c2354673945c6539b562a987156c780678ba9abc,0x3e496387254103f69874316520⟩)) (.node (.leaf ⟨[19,38,56,69,137,450,780],0x8ba3694b8ac71736bc152348604a23c523415268071c624056775899ab,0x347894716253033589476135202f67984065231337897361542033c698715432031895871643202c19837615042⟩) (.leaf ⟨[19,37,84,98,138,265,432,524,705],0xba1299384c472b6cac57384b45378967259561a787908c6ab9abc,0x44175986423014519487653102⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,89,170,308,960],0x1ba8696382570464c5a9a0439573b93b24851981023b790243b1768c,0x67298716543006729786154030672798651043⟩) (.leaf ⟨[11,22,76,98,133,273,424,545,720],0xba1b99c843174265a4523477635985276c58167a670bc8ba99abc,0x45a65978341204626598743201⟩)) (.leaf ⟨[21,26,35,73,134,480,780],0x2bac59618497a3b677652a041325808361572839410a2830621b0ccb79,0x369795860431233e7938654210369798560342133e798365240136b6987504321⟩)) (.node (.leaf ⟨[13,19,97,138,294,596,897],0xba5b9c283c7456b914538734a5c263457b9a72b6817c890689aabc,0x24f5986271430250958267143024e956872143023d98473165202449876421530⟩) (.leaf ⟨[7,41,76,81,154,385,546,788],0x1ba4292486570c065133850249341a73155921b761328b036a9b7864,0x418695187423041c96821734503c7958276431041e98621734503e39857264130⟩))) (.node (.node (.leaf ⟨[13,19,97,138,294,596],0xba5294c80317891965474560a64251683c1ab0832c95140cb0136ba2284,0x1b398476532101ab869754132015786975432101b289572643101b169487532101a279852614301b098526743101af98576243101ae96487532101a396825714301a1958762143018798673254101619876321540⟩) (.leaf ⟨[13,22,67,138,228,289,344,560],0xbaa191283cb7452c65945354a863ba6927a4816c7570869c7b89abc,0x3d897586432103d786975430213d684976352013d289475632103939837615420⟩)) (.node (.leaf ⟨[19,37,70,120,137,266,660],0x7ba689098514723b6ca88c5b3a564ca534412b8c0179423017436c0568,0x3219683754201320968735421031f856974231027c79826543102a1798625430131e9754862301302975846231031d968275431029a9837265401⟩) (.leaf ⟨[26,44,49,70,73,131,261,660,802],0xbac19ab84c731263456359c5649b24356a972891780678cb9aabc,0x43d9653874210443954876132044a968472513044a9864275310⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,225,792],0xcba3099b8017bc146532356482437c67358b782456c9451768b9a6087a9abc,0x109695843702110969584732011096985437021109698547320110996584370211099658473201109968543702110996854732011059847625301105984765203110598746253011059874652031⟩) (.leaf ⟨[28,37,50,70,81,131,232,265,522,900],0xcba409148817256cb3258c73459b963a72581769076ba4c89abc,0x0⟩)) (.leaf ⟨[11,21,38,152,225,338,588,800],0xbaa2914823745cb67653c4589536b5729c8916b6807ac879aabc,0x38e693857240138e9638527041⟩)) (.node (.leaf ⟨[22,25,37,67,170,385,588],0xbac291583a9742b645345b6c834576a99c3a5829b761ab67087c89abc,0x2b096871542302af95876143202ae95867432102a1894761532029c89763152402aa97842653102a796837154202a4968731524029a985371642028a9874316520⟩) (.leaf ⟨[19,28,37,73,134,266,624,897],0xba139c282c7ab635395465749a64378c46257c85167b780b8a99abc,0x3f696857420313f69867540231⟩))) (.node (.node (.leaf ⟨[11,21,44,50,198,833],0x8ba1c9568c376a246795ab01a04521b6132045707241321049b052396c8a,0x21d79680452131c179684052311c17968450321205698751043221d97680452131c197684052311c197684503212059687510432216986715432021598675104321e19875610432⟩) (.leaf ⟨[14,21,41,67,146,352,676,792],0x9bacb9a18427b136452453c4896539b5629a87165b78056c78ca9abc,0x3a9975863421040c9853670412⟩)) (.node (.leaf ⟨[13,19,38,74,161,212,792],0xba1c9238ab745346bc625347954c8736b7926b48176c56087aa899abc,0x31d894765320134d89751643022a4798465231031d984765320134d98751643022a49784652310⟩) (.leaf ⟨[11,21,38,120,146,193,289,524,834],0x7ba21909858702a46635a43c4bac536b86271b901120734bc60c5a,0x4607948265310456974865231045f9738546021⟩)))))

private def subTree_4 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[15,113,898],0x9ba7890182375b61a9a65c401c4a5b473295016c52b38490801cb96405bc62a,0x10298176054301029817650430102987160543010298716504301029876105430102987615043010928176054301092817650430109287160543010928716504301092876105430109287615043010982176054301098217650430109827160543010982716504301098276105430109827615043⟩) (.leaf ⟨[22,25,35,69,138,240,292,584,897],0xba3199284b7a764c3547945a2435768275a56187b8c06cb899abc,0x4539682574301⟩)) (.leaf ⟨[13,19,42,193,340,676,770],0x2ba0596384c753462195c7984c0a87342a5b502cb1984a10894a31b02c,0x352498367052135c4798632510351943867052132f937826541034f9847632510⟩)) (.node (.leaf ⟨[19,28,37,42,201,774],0x1baac925843769c267a76510248043159b59304082c33418067023b1a96c,0x227796805234122779685024312277986052341227798650243123067981053242279768052341227976850243122797860523412279786502431230769810532423098671035422309876103542⟩) (.leaf ⟨[13,35,70,88,145,308,680,770],0x3ba0192b8c973126345a45c6c45753a8627b471689580679c89ababc,0x3fa398176542041097618453023f49381765420⟩))) (.node (.node (.leaf ⟨[19,37,70,201,298,540],0x6bac399c80507b1426a338524c81423797b3172b60514c290655689ab,0x143987654321014287906542131418796543210142897605423114189756432011407984365021142987650432114198754630211409784635201140987643521013f9871346520⟩) (.leaf ⟨[37,73,112,131,156,262,522,785],0x5ba479c98a37107063bc8152342c462357342a50b14651806c7899ab,0x39959328746103ad59382764103a759827641303ad953287461039995382764103a79587261430⟩)) (.node (.leaf ⟨[11,21,38,88,97,402,652],0x8ba3699581627516c73045a6cc94b21734b4c2ba7015bab08240a9881c,0x2f278916325402f2879615432027e87965432102e179826534012e179862043512e197826350412e19786240531⟩) (.leaf ⟨[13,22,42,67,145,228,289,600,898],0xba1b9428347ac6523549546c8639b5926a7816708c7b8a9abc,0x0⟩)))) (.node (.node (.node (.node (.leaf ⟨[14,67,176,277,553],0x5ba2690985a37b48163b5925ca6c417c836129472c90b34102c6b7b0643095,0xbe86297543100c965928743100a753987642010d549316857200b769387450210d239286745010c859826074310c469837450210a539876154020d594318675200b796384705210d293287654010c895820647310c496834705210a593871645020cd89325706410cd98327560410c198731650420c18973610542⟩) (.leaf ⟨[19,44,88,98,148,161,262,265,581,650],0xcbaab9018c42755369c2457636457985367298179068abbaabcc,0x46c958706213446c9587603421469896710543246b984176523046a9678104532⟩)) (.leaf ⟨[13,22,35,81,138,312,612,897],0x3bac695c8487246b9915b874b2623511024609187a750170cc258,0x3849784625301⟩)) (.node (.leaf ⟨[37,73,134,184,266,340,531],0x1ba429248365709c0653385604934a73159270761298b051a1c2b9c,0x2667219864305267918746305226798147603522667982164350264597864103226192187654302619872165403⟩) (.leaf ⟨[7,25,84,97,138,300,688,770],0xcba609498827aa163247b557432834c342800317481507c65c6989ab,0x3dd598274063141497628543103eb9548763210⟩))) (.node (.node (.leaf ⟨[14,37,73,226,400,531],0xba21912858b7ac36b4645ca364579537648b4926758aa71b7c0968c9abc,0x1de75916834201de75961843201ec64958703211ec64985730211a969257804311a96927584031167698257403116769852704311e694716850321e6947618053216698726150431669876210543⟩) (.leaf ⟨[13,19,42,97,134,276,600,897],0xba1b9c284c7346ba2357487945c5739b65247b86157ca8068a99abc,0x3f968792540313e595847362013f79867415320⟩)) (.node (.leaf ⟨[19,38,56,69,202,385,780],0x1ba4b90282c7880619a35cb9495437abc43692083810656028ba15307c,0x330894706532134298376154202f8798416523033a798361542034369871543202ea95820763412d494837165202ce9837615042⟩) (.leaf ⟨[13,22,49,74,131,228,290,321,664],0xbacb94182ac75246336549347c8539b7925a581767086bc89aabc,0x4549386754210⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,166,216,353],0x8c6ba97c084037b3b7621a552143c9523a663425c7048165719506489ab,0x6e961875432006d958671324006d958673142006d958762413006d958764231006c891765432006b897263514006b897265341006b897621435006b897624153006a895762341006a895763214006995876234100699587632140⟩) (.leaf ⟨[11,21,38,76,97,146,385,680,848],0xcba3196384279b6a095a164c58347702a91241cb5a5060bc31c6b9,0x0⟩)) (.leaf ⟨[13,19,38,74,385,708,816],0xba3499b8297ac631253483467473658ba7826965187c560789cba9abc,0x366985647032136497568314203329873265410⟩)) (.node (.leaf ⟨[21,26,35,76,393,646,864],0x3ba8692086c70b6a425b9147a250153a6582b374132a9023104cc86,0x25189657021432519867504321⟩) (.leaf ⟨[35,74,81,137,150,261,548,792],0x6ba409ab8c97b138612581503453477236142c50c1792506ca7689ab,0x3d269218735403c894218735603eb943817652041d948217653041a9842175630⟩))) (.node (.node (.leaf ⟨[21,41,78,131,321,562],0x1ba4292486c5703a06397850618347129735120692154356193b07cc8b4a,0x1b593248765101b483954716201b483957461201ac89317654201a689374615201a689376451201b194361758201b194367185201ae94365817201ae943685712016e948726513016e94876215301a498421756301a4984271653016398472651301639847621530⟩) (.leaf ⟨[13,22,35,74,145,312,321,676],0xba2b9518c347a126359c54a346c453ab7629a87156c68078b799abc,0x3ce95876432103d998736154203c49638725410⟩)) (.node (.leaf ⟨[22,25,35,108,193,261,650],0xcba1b90183427a23645745cb6354769a8a63c582ab6719b890687c9abc,0x324958276413032395871643203229587614230311897361542029f89763154202d39648175320318964871523031d96847152302cd9583764210313968731542029a9847216530⟩) (.leaf ⟨[26,44,67,84,133,162,265,561,774],0x1ba429248c5701a0615378509834629735646925613c03ab487210,0x44c89436752104477948560123447798465021344b96437852104449658714203444968517402344a9854760213⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,449,568],0x3bac09018b927519632b5c347643c5a436b7872456c9451678b9680798aabc,0x108659843702110865984732011086958437021108695847320110869854370211086985473201105759861430210575986410321057958614302105795864103210579856143021057985641032⟩) (.leaf ⟨[28,37,50,74,81,131,265,452,518,680],0xcba0192b8c427346a7354c86457b953a9257196807685ac9babc,0x46e8795604321⟩)) (.leaf ⟨[35,60,69,137,210,262,522,785],0x9ba109c18427b53465b23564a9ac45836c7628c6718b07a989abc,0x38a584927361038c594876321038d489327651038d843927561038a859427631038c9584762310⟩)) (.node (.leaf ⟨[21,26,35,70,172,385,585],0xcba1090182947a236453b546c784356a9a53c672ba56187c8907b89abc,0x2b386972543102b285976143202b185976431202ae85976432012a2794861532027b893765420129d79863254102ab97832654102a896847153202a5968731542029b985471632028b9875326410⟩) (.leaf ⟨[13,19,42,70,161,276,624,904],0x8ba5c9c78347126492b590345453b9a928c090173b6104a30ab85c27,0x4249685734210⟩))) (.node (.node (.leaf ⟨[7,25,42,84,225,898],0x9baa49c183c70b65313524824365c283756c452678b9761896708ab9aabc,0x1c2798364052120e6987204531190698734501220a59876410321c2978364052120e9687204531190968734501220a95876410321e39847651032⟩) (.leaf ⟨[37,50,70,73,138,145,284,771],0xcbaa195b80472312634523546893645c7536a6728b98189079acbabc,0x3e889327546103e889273465103a489376450213e889732654103a489637045213a489763504213c997328546103c997283465103c9978326541040a9834267510⟩)) (.node (.leaf ⟨[13,19,38,74,161,340,664],0xba239ac8b34724b6c5125438954c7634b8926b68175c57086aa799abc,0x34f98671543023228796543201315876954321034e89751643022a77984652310318984765320134c9786350421⟩) (.leaf ⟨[13,22,49,74,162,193,259,612,792],0xbacb9ac812743346563549548c4639b5926a87157806789bcaabc,0x45d9437865210⟩)))))

private def subTree_5 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[11,53,198],0x1567bba98a38172b7067c4250339ac458410539a6796c32858691a2842a06541c,0x1965179843020196571984302019659817432001965987143200185498760321017439876502101654769832010165498763210015693827541001569387254100145936870412013592876431001569832754100156983725410014596387041201359827643100145987360421013597628430101459876304210135976824301012498765103201596382754100159638725410014953687041201395287643100159683275410015968372541001495638704120139582764310014958736042101395762843010149587630421013957682430101294876510320119847260531011984762053101198742605310119874620531⟩) (.leaf ⟨[11,44,49,82,133,321,408,518,736],0xba3191c82ab7236845395475938a76248c471589680bca679babc,0x4519687254310⟩)) (.leaf ⟨[13,22,42,49,67,408,708],0xba1699187ac7436bc75b021724396932884239381a2b2b04a9055846c,0x361879603452133287965342013328796543210360978523461035f9687354021⟩)) (.node (.leaf ⟨[14,21,35,73,210,804],0xbaac91484b72a256bc9153436459c823456ba6829a7916b57086c789abc,0x23389746503212298976543210232798563124023398746503212299876543210232978563124023198753614202309876431520⟩) (.leaf ⟨[28,37,73,114,134,266,401,515],0xcba209018312783465cb6354aca54b473698562798781890c6ba9abc,0x3c2759486231040d7598463210401647985301240d79548623103c2795846321040167489503124016984753021401689745032139f958476302139f9857460321⟩))) (.node (.node (.leaf ⟨[11,97,146,204,277,550],0x2ba7c94b80517a9306b587526a3482c9532c01092c613a6805247801b,0x1467829654301146879256431014585976423101415928764310144897361542014269587324101449837165402141958267430114296853724011409876240531⟩) (.leaf ⟨[7,42,84,97,137,273,658,780],0xba1c9918427b2364c536574c59487438ca528987159680b6a79abbc,0x3a993518274603a9953817264039494827563103949847265130⟩)) (.node (.leaf ⟨[38,41,67,140,208,277,538],0xcba8491980267ab316ba02517347b46a735c65279501694805c2350798,0x2f998067521432f9986075432128098760534212c889170623452e589167532402c889710645232e589617540322c898170632542e598167523042c898710654322e59861750423⟩) (.leaf ⟨[7,42,52,73,145,338,396,736,769],0xba1b9ac8427246365473469534c8925b5718a68097c69baabc,0x4345987621430⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,225,344],0x17cba904a8630759536c6453a214c75823a04782cb092b61948089b01b2a3c,0xdd97685432100dc86970543210db85974360210db85974632010da86975432100d989576142300d989576413200d889574360210d889574632010d079825460310d079825643010d779862153400d779862514300d679865243010d679865420310a896584370210a8965847320109498476253010949847652031⟩) (.leaf ⟨[19,37,56,74,140,193,340,418,518,769],0x1bacb9ac8427324659354c3546b7638557289168097a69acbabc,0x46c594872631046c5984276130⟩)) (.leaf ⟨[7,42,52,73,145,338,396,736],0xcba709a68b937346615352434b32c0724828150150647c57899ab,0x385987654321037e89763105423839687154320⟩)) (.node (.leaf ⟨[7,57,193,292,330,530,652],0x4ba6c9768a81721267a0539493405acb35728c0816c350490b5bc1a,0x26224987653102673985176420267935871624026297264853012627962845031⟩) (.leaf ⟨[13,88,97,131,180,262,530,808],0x4ba1392c83275a506a78cb50841963b712c9651ba4a9076b0236c1c5,0x41369328457103e0589276403142096328754103de9387615420⟩))) (.node (.node (.leaf ⟨[13,49,74,131,278,612],0xcba409a18b3972c036451253425436c7435689a872b6817c560879a9abbc,0x1f797386542101ab75948603211ac75986432101f689476253101f569458713201a259867204311f498427653101f397482653101f296458713201a495817643201a395872604311f198537264101f098573614201ef9857631420⟩) (.leaf ⟨[7,26,41,81,162,324,652,816],0x9ba2490c8c57a3260ba159574110345632c08b179a460c29b87087c5,0x3fa79826453013e69658374210⟩)) (.node (.leaf ⟨[26,35,69,148,300,450,521],0xcba0193b8c8273a5644856c723456897435b9627671a859076a89abcbc,0x330658970243133969581734202d86984175230347698271345034669873145202d0498765310231195876143202759873206541⟩) (.leaf ⟨[11,28,49,70,133,232,290,321,658],0x2ba0497c81367a916860531340a853a4ab2c68c81490522bc10796,0x456938567241045593847651204469876354120⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[19,44,197,330,432],0x506ba994784cb71036c7458a984761238538125c82c15962350ca40a9bb,0x7091873620540709187635420070981736024507098176345020709871043265070987140653206f968712350406f986712534006f968721043506f986721405306f987654132006f9786543102⟩) (.leaf ⟨[11,21,50,76,97,134,385,680,848],0xbaa199b84c71465325423487635985276c58167b6708cba99aabc,0x45d9685247130⟩)) (.leaf ⟨[11,21,97,146,268,708,802],0x6ba8c9548257a01627851a247359173a042c40263918593021403bbc86,0x357567982143033892178564303379473806251337974836052136b986470235136b9687420531⟩)) (.node (.leaf ⟨[21,26,41,70,387,676,840],0xcba2191088b70361425ca3548ba26563c642aba71cb780ab702810c,0x253968750243125398657042132529876305241⟩) (.leaf ⟨[42,49,76,131,261,408,534,577],0xcba10941858b7c246a53256748a34c763a9526a571b96908789cabbc,0x41842981763503d2493817652041f83921764503ea938276541041b89321765403cb9837265140⟩))) (.node (.node (.leaf ⟨[11,49,108,133,322,534],0xcba0599081317242963582546ca3456c48367b97b2c671a95607a88b9abc,0x1b784397652101b6749826531018274986523101b453987642101ad89427653101a979481563201a8794856132015259827643101b095481763201b295486173201af954867132017895876324101a5985361742016498472653011669857632410⟩) (.leaf ⟨[13,19,38,74,148,312,321,673],0xba2493b8c6174126359c54a345c463ab87265b58176c7908a799abc,0x3b195876430213cf85976342013db97846153203da79836540213c59548736201⟩)) (.node (.leaf ⟨[42,49,67,133,216,268,534],0xcba14901862875a3b6c57253468a34c473a9527a6917b5607988b9cabc,0x300972865413032797826543103269687053421325968754321031289271654302a3798316452027b698754132031e97280645312e59738654201314978306452129b9873165042⟩) (.leaf ⟨[21,41,70,88,131,164,266,562,833],0xcba1090b8317c54268a356c5649b243567526a897189078c9aabbc,0x44d8937560421446798564103244b9837625410⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,41,82,156,864],0xbac295384976a38608451ab412017304261230572517cb3696051c73b89a4,0x10a694583720110a69485732101093987615420109398675140210a964583720110a96485732101099387615420109938675140210898315764201089835167402⟩) (.leaf ⟨[13,22,49,74,193,290,388,515,680,848],0xbac191284379c62b54854c583b934258976196709768acbaabc,0x46e9874365021⟩)) (.leaf ⟨[7,81,106,137,180,274,524,801],0x4ba109cb82176432645c9c5534a8536c762a96718ba807b989abc,0x38e792386145038a583976421038e973281654038a8593746120⟩)) (.node (.leaf ⟨[13,19,42,70,180,385,600],0x6bacb93087a1729c62382534b734c483a0042a527146c15064759689ab,0x2b496874523012b295867430212af859674230127c894765320129c69784523102ac978546320128a9875364210⟩) (.leaf ⟨[11,28,49,70,133,290,616,912],0xba149a282b79c645395663477539a87256c46178958067bc8b9aabc,0x3f19684573210⟩))) (.node (.node (.leaf ⟨[7,25,42,84,417,706],0x8ba7499780ac7326a2b534c042138513b24c632a457806157150c78699ab,0x21e76958034211c676985304211ca769583402120f6987204531193698734501220759876410321c39783640521209958761430221795876410321e49847651032⟩) (.leaf ⟨[14,81,98,137,148,259,312,549],0x8ba1c9c78b437a072603160529642053495124834186aa90312c8c57,0x3ad94187635203d793827465103ff98217456303ea982765340140d98726415303a698765243013fc94218567303c99483756120⟩)) (.node (.leaf ⟨[7,41,76,81,162,282,660],0x1ba42924806573c065723856149342a731059260761398c0751acbb894,0x31687916532403449876152430323879654321034e79821634502a8798265430131498517632402d3984765321034d97821634502ce9786254031⟩) (.leaf ⟨[11,44,49,70,146,193,261,600,802],0xba1c9a482173c456b3254c73455739a96258c891680b6879baabc,0x461893467512045e9645872310⟩)))))

private def subTree_6 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[7,57,449],0x301ba967285cb715a69085ba3a8c490b4b53a808642137c59726109843cc93041a,0x1752981764300175298716430017529876143001a426598713001a426598731001759281764300175928716430017592876143001a462598713001a462598731001759821764300175982716430017598276143001a465298713001a465298731001a498726513001a498726531001a498762513001a498762531001a498765213001a4987652310012938726514001293872654100129387625140012938762541001293876521400129387652410012983726514001298372654100129837625140012983762541001298376521400129837652410012987326514001298732654100129873625140012987362541001298736521400129873652410⟩) (.leaf ⟨[21,41,70,131,216,304,321,522,676],0xba8296785cb7a536a41583546763414235a819709c010bbc12ca7,0x4539387652140⟩)) (.leaf ⟨[7,42,49,73,84,402,652],0x9ba0b9a08c4c7216435125348c35467435c872696817a56087ba9b9abc,0x33378916423503338796124530338879654321036279812435602c1798265430136297821346502c197862450313559872134650⟩)) (.node (.leaf ⟨[11,21,50,76,390,609],0xba419ac8b3b7c2364596534124356c743568b98726c5817b6907a89aabc,0x22a769850423122a769584032122a796850423122a79658403212315986710432228879460523122887964503212329586710432228897460523122889764503212329856710432⟩) (.leaf ⟨[22,41,67,133,216,266,548,785],0x1ba42924865701c0653385041934ba7315927807613828c06ab2b49c,0x3b349387652013ff96482751303c396842753103cb94837650214029847265301⟩))) (.node (.node (.leaf ⟨[13,54,81,161,202,771],0x7bac09ab891740286b143512c56423c823a46734285670911c06589ab,0x141692451873014169285741301416942158730141698275413014169572814301416975821430141962451873014196285741301419642158730141968275413014196572814301419675821430⟩) (.leaf ⟨[11,21,82,168,196,289,550,792],0x5ba319438807617265b6c510942b1734cb2a096125a8024cc499aa1b,0x3b679186523403b279816354203979428573601⟩)) (.node (.leaf ⟨[21,26,41,70,224,387,780],0x4baa09cb8157b016453256423456a898c3695928b761c86708b79caabc,0x27f89576043212cb79816042352e779815632402cb79861024532e779851623042ac96817053242ac9687103542⟩) (.leaf ⟨[14,35,73,116,133,273,450,530,680],0xba1292384c473b6c4c5a76438539ba725b98169076a5c89abc,0x4346489735210⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,120,449],0x156ba90c482017c53664a53c39b4564bc36a870215a99281734aa8209b0bc5,0xe286970543210e186975142300e186975413200e085974360210e085974632010e289670543210e189675142300e189675413200e089574360210e089574632010ce79825460310ce79825643010df79861543200de79865243010de79865420310949587614302094958764103209498576143020949857641032⟩) (.leaf ⟨[21,41,50,70,131,216,268,321,522,676],0xcba01912845b7ca3652459c3547b9637928716680a6c7a89babc,0x46d8597634210⟩)) (.leaf ⟨[7,42,52,73,145,338,736,780],0x3ba2c9748097bc86805c164ba132c9b25147186620519640877bc,0x3849687154320⟩)) (.node (.leaf ⟨[19,37,201,298,388,540,578],0xbac291b8a2375346548576c9546b7a5c376296718a89067b8c9abc,0x26521896754302664729086153266749280651326397480263512637984206531⟩) (.leaf ⟨[13,22,74,81,161,290,568,900],0xcba0199284871b6c4534572346c793b66728956179a50678a8cb9abc,0x41669875432103ef9872165043⟩))) (.node (.node (.leaf ⟨[28,50,73,131,293,582],0x1ba749958b0876aa3624c2581b6742c3046301ca80253b1085c018c3299b,0x1df98376542101ad67985043121ad769584032119779481563201f879586043121f979568403211a56987150432188598761432019797418653021f997586043121f897568403211a59681705423188958674130218598512764301f189517064231f19857160432⟩) (.leaf ⟨[14,21,41,82,131,352,676,792],0xcba1b9918a27b23645345654c98936b462a978165b570c6878c9aabc,0x3fb79816354203f89843670512⟩)) (.node (.leaf ⟨[11,22,37,193,280,610,900],0x9ba0191b8357ac6443569724563c243785b862796719a580679c8ababc,0x32249876153202ec98573062412d798473615202d19873651042⟩) (.leaf ⟨[14,21,41,67,146,290,344,612,641],0xba4b9c5831274ac6534569345c5936b672a986177806c87ba9abc,0x4559738645201⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,67,177,278,554],0x3bac690987457ab2860c19c54a5741b74320596028937821cab045ba27c,0x706549873210076659287431006c5398764210075695278341006b594876302107469837254100735893764120075965287431006b9548670321074968327451007385936714200728953671420072985376412007198743651200718974631520⟩) (.leaf ⟨[11,21,97,146,196,268,290,680,848],0xbac291c83b75946495234c653b98624757168978056978bacaabc,0x465965874310245e9217856430⟩)) (.leaf ⟨[11,21,114,161,321,396,518],0x8baa095b8629750c62416543734126923c87a4123c3417c670380189b5,0x36e549837621036d548792613036e594387621036d584972613036d579486231036d597846231036c5987642310⟩)) (.node (.leaf ⟨[19,28,37,194,329,554,900],0x6ba8793585b7716ba95b301345a02848329023021ca240381694cb7,0x2556983705421254968730542125389471065322519874206531⟩) (.leaf ⟨[13,35,88,134,274,424,564,577],0x1ba4292485c5739063478528341573639215a610726b07251a0cbb34,0x3b139876514023ff95827640313ca8937615420⟩))) (.node (.node (.leaf ⟨[7,41,81,154,388,610],0xba1495c86967a716abc7508384b71ab382c69205ac745192305bc310948,0x1b794857163201b794875613201b5439658721015749187653201a759847261301a7598746213018a958276143018a958721643016598736520411659876325041⟩) (.leaf ⟨[14,25,37,67,146,340,416,616],0xbaa19928b1374cb652453c459763a98926b68175b570c688c7a9abc,0x3d295876432013b296875432103dd89375640123dc8927634510⟩)) (.node (.leaf ⟨[13,19,97,166,266,340,641],0x5ba8c9a38b49707061b2b534c24736913254c8642a0615c170c65789ab,0x325639827541031f59826714302d959827643102db698732541031959862714303155967821430311984267153029f984762153029c9876421530⟩) (.leaf ⟨[25,70,97,140,146,259,308,517,554],0xcba419028c14763236745a65c584b99536a8927b167088a79abbcc,0x445543986721043b549387621044d5943876120447598472613044d95438672104479584762310⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,225,338,396,550],0xcba1092b8a317c426b635476458c54378ba952ca71b89067869abc,0x112639875421011169478152301116974851320110567892143010f9867521430⟩) (.leaf ⟨[13,22,42,49,228,321,386,578,641,792],0xcba8191282473564b5c7a345c783b99625a59167086a7cb89abc,0x0⟩)) (.leaf ⟨[11,21,134,225,296,338,560,588],0x8ba759348141736036625904c1739bab294c61892904cca20b01a,0x38f647938052138e219873465038a8927610543⟩)) (.node (.leaf ⟨[7,44,49,73,212,386,538],0xcba8297583347a2b61016502b793410134c572b6401c86807b16985ca3,0x2b597846521302b486971532402b396875430212b086975432102a3895706324127d894765312029e79841623502a6978416325028b9874265301⟩) (.leaf ⟨[11,28,49,69,134,290,616,912],0xba2b9948127ac63439567345673a945276c86157958067bc8ba9abc,0x3ee9874615302⟩))) (.node (.node (.leaf ⟨[13,22,104,177,259,706],0x4baa09538636701562785b19241736932a85012c45732b1ac8705a49c06b,0x1da7398265410194749862530121e549768032120c64987530211bc69872540311be59876204311f495376804211e69538764021191948370651220b9482765031218948726503121d9587620431⟩) (.leaf ⟨[19,28,37,74,162,321,649,774],0x8ba2b9a18437c026c5705a2335489016563b49c2abc91640017b8872,0x40d68932754103cc68937245013cc69873254103aa96478235103e295873264103a495873624013e298537246013a4985376421040b9784326510⟩)) (.node (.leaf ⟨[19,38,41,69,202,400,780],0xcba019908a273146a5235469c3546787b398725a6917a580b76cb89abc,0x317894706532132489276543102a97984165230344798361542034f69872154302a6958207634134b9874206531⟩) (.leaf ⟨[7,25,42,97,146,324,385,564,712],0x6bac599784137496705a4a243754320c259281a0581020bc193c64,0x4629248756310⟩)))))

private def subTree_7 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[13,51,450],0x648ba970b83ba72706832594b52c4193c91325467a132465780561891450689cab,0x194298076531019429870653101c529876043101c529876403101631987654200194928076531019492870653101c592876043101c592876403101639187654200194982076531019498270653101c598276043101c5982764031016398176542001b598726043101b598726403101b598762043101b598762403101a398765140201a3987654102014928716054301492871650430149287610543014928761504301498271605430149827165043014982761054301498276150430149872160543014987216504301498726105430149872615043⟩) (.leaf ⟨[11,44,49,82,134,261,480,577,664],0xba2c9a18b127536345795437935a86247c481579670b68c9ababc,0x46254968732104515987264301⟩)) (.leaf ⟨[13,22,35,74,145,424,836],0xba1b9c98a4723c6523547724358c8536a6728948176c56087bab99abc,0x33c8947653201364896742530136369857304213629876325401⟩)) (.node (.leaf ⟨[7,25,42,196,353,658],0xba2c9a183127c346a765b493465c873456c452678a9591b76807a89babc,0x22c769854032122e756498302122b798356042122a5976384012233497865102322b973865041222a956783402123394875610322279876245031⟩) (.leaf ⟨[21,41,67,134,216,266,356,560],0x7ba849c98a307614261ac5b2146583c152700612979b035803b94a1c,0x4159768543210406869745231040689675432103c279865410323a29328765410⟩))) (.node (.node (.leaf ⟨[41,81,154,354,388,519],0xcba049168a6371916cba95b87245964032b58b2ac09581350c2650c81,0x14652749068311465279460831146572064983114657260948311436982451730143698421573014298725610431429875216043⟩) (.leaf ⟨[7,82,140,224,273,298,521,564],0x1ba4292485c57069061378583415734239215a61346b03716c0a2bb8,0x3b035198724603b0539182764039949287653013999482756031⟩)) (.node (.leaf ⟨[7,49,76,98,137,282,660],0x3bac090b82497c216435125346a54c7435c672a98617b58067989aabbc,0x2f89870654231304987615432028898765432102c2798165423030389762504312ea985176234030298371645202bd97816542303019786254031⟩) (.leaf ⟨[22,35,69,120,137,273,450,522,676],0xcba019128b2374b6c345ca645b75366729b98189068a57c9abc,0x4339586743120⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,35,70,154,785],0xcba0b9298a073b31645c12563475348c85376ba4825769b7618c67089a9abc,0xe669538742010b469582743100a959478630210e569842753010d7598476032109a59873614200d658973640210e696538742010b496582743100a995478630210e596842753010d7958476032109a95873614200d685973640210e498642753010df98537642100de98573640210cb98753264010e398753624100bf9876435021⟩) (.leaf ⟨[26,35,52,69,145,232,268,322,521,646],0xbacb91284ac7543652457c35486b76397289168076aab89cabc,0x46c769825341046d75986024314697983615240⟩)) (.leaf ⟨[7,26,41,193,276,354,588,688],0x7ba8590c8a1673286625504941328c924834120930142b0715c6b,0x385749865321037d9438750621⟩)) (.node (.leaf ⟨[21,26,38,41,195,332,688],0xba2c91283437a346b7b54c8549aa835c9628b5917c670ab6789abc,0x26876983421052687698432150⟩) (.leaf ⟨[21,42,70,73,161,274,664,804],0xbac191c8297542639ca4583b479653b562a98714678056978ababcc,0x417698754321042696508734213f79782106543⟩))) (.node (.node (.leaf ⟨[7,25,106,196,289,658],0x1ba8c9638a487b026b570541cb498a26370a3521c67497145406c3029c18,0x1fc94815763201fb84976513201fa53984761201a649817653201ab49752860311a749768520311f895287614301f995827164301f594786250311f294876520311a19876325041⟩) (.leaf ⟨[7,42,73,82,145,164,284,801],0x5ba239c081274909614b415cac48b7635c672a88416ba98071062a9c,0x3fd89317456203a589376514203e589275643013e289736541203fc98317456203c59728465301⟩)) (.node (.leaf ⟨[14,19,37,73,385,674,848],0xbac294589b71c63295347345c57346ab8842576b9a61976807a8c9abc,0x33e937628154033c97326851402c397468215302be97486251303329876421530⟩) (.leaf ⟨[11,28,38,69,145,289,338,616,642],0x1ba4292483c571a062785383450973566921045613c060b79b5ac2,0x448759836402145696387514204549738564120⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,90,137,305,612],0x1ba6590c8a937c5376b2c95b8047a26319458274ba7213468a40b5018c9,0x7b651987243006f539876142006d439786520107a6928713540078592786430107996218735400789428675130077952876431006a948765203107298372654010739837625041⟩) (.leaf ⟨[11,21,50,76,97,134,424,720,769],0xba1b99c8a472164325473458536948276c56187b6708acb99aabc,0x45f698524713045f9682574310⟩)) (.leaf ⟨[11,21,44,50,193,326,664],0xbaa595b8419723c6b8150347634122736a7421696123c207a6805a9b4,0x371987615432036c9786532410370897615432036f6978132540370986713254036f9687154320⟩)) (.node (.leaf ⟨[19,28,37,194,329,680,774],0x9bac09248427a3b6a765b0a84b0312653512040713a8302661c5a79,0x2566983705421255954780631225495874063212539873206541⟩) (.leaf ⟨[7,82,97,152,265,308,554,644],0x1ba4292485c57390637178508340573839250a61046c01256c19b42b,0x41973918654203ac298761534042093108467523ad93187654023cc9872651043⟩))) (.node (.node (.leaf ⟨[21,41,78,178,259,704],0xba329a98641757563cb5a419c471a683029b13280c9571c8604a2bb0475,0x1b343891657201b343896175201b343985716201b34398756120183498725613018349875216301aa94285716301aa94287561301aa94821657301aa948261753016794872561301679487521630⟩) (.leaf ⟨[13,22,35,74,145,321,420,568],0xba1b9428c347a236489c57a645c573ab7925a85167c680786b99abc,0x3d095876432103dc98627534103c689576342103da9783654120⟩)) (.node (.leaf ⟨[11,21,38,184,193,332,770],0x9ba709c3854789286a0c54693145ac863b6b23c4710b9a501b72032a8c,0x3065938764021326698437520130869748352103225978264310279938726541029c9783625401⟩) (.leaf ⟨[21,38,56,131,196,265,338,522,609],0xba1b9c28323745ac66459c8546b473655627a89817908c7b9aabc,0x4408729654310445769854302144c793862541044c9738265401⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,225,298,594,900],0xba219c284c794657354374a5c65378c562789aab1689067b89abc,0x11098746520311108976425031⟩) (.leaf ⟨[13,22,49,74,228,321,386,546,641,792],0x1bac29248ab735644c569345c5938b8625a6717809768cb9aabc,0x0⟩)) (.leaf ⟨[21,42,140,195,289,344,530,612],0x2ba4395182067c91b674518c4a965389823a01b7c70baa6762bc1,0x390846921735038d298763154038d928736510438d9827104365⟩)) (.node (.leaf ⟨[22,25,35,69,202,300,896],0xba149928a372b654365b4c874365a9c536582ab6917b7c0856c789abc,0x2ad79843652102a969837052412a9689730542129e958370624129e985730642128c9873416520⟩) (.leaf ⟨[19,28,37,42,70,73,240,897],0xba329138247ac645785c69748a653ac846279c5b167a890b3789abc,0x0⟩))) (.node (.node (.leaf ⟨[7,28,41,82,449,674],0x4baac939809277b63285b4674213c803124c53246c87051a7160786599ab,0x1d867958043121d876985403211d665987430211d2798265043118d698374501218c59876143201d2978620541318d968735402118c95867413021849874265031⟩) (.leaf ⟨[22,41,69,88,131,290,652,785],0x1bac29ac8357494635c235467684b94b367629a57168989078baabcc,0x3e079821645303cb69827453013ab96418573203fd98421756303e89847315620⟩)) (.node (.leaf ⟨[11,37,70,145,274,396,616],0x4ba8095187097a256311b5639c4b726831372157215c4a60324c40889b,0x3196289754310319682795430135079865340212a493827654102a49837265401⟩) (.leaf ⟨[14,21,41,146,193,259,356,546,600],0xcba419128c25764ab634589345c7936b562a9871568078b79caabc,0x4628329746501461793864520145f9438672501⟩)))))

private def subTree_8 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[14,113,897],0x3baa89c081c7796b1a2750699246b04631a82b5512796843851c7b43a6b07a92c0,0x18298176054301829817650430182981765403018298716054301829871650430182987165403018298761054301829876150430182987615403018928176054301892817650430189281765403018928716054301892871650430189287165403018928761054301892876150430189287615403018982176054301898217650430189821765403018982716054301898271650430189827165403018982761054301898276150430189827615403⟩) (.leaf ⟨[21,35,70,88,138,265,432,548,705],0xcba0193b8c4272364a45c764a683475726b9951678890589acbabc,0x45c76954832014535987614302⟩)) (.leaf ⟨[7,25,42,97,148,450,780],0xcba0b9918247c356a125346834567c4839c6928b761895706a87ba9abc,0x33489571634202d5794865321033f897561234036569872135402d169785243013599687203541⟩)) (.node (.leaf ⟨[11,21,97,134,216,802],0x2ba3099c868751c76a57450564b314b310601274389831091504b322b9a7,0x2295917864320234896274513023369578421302299517864320234986274513023396578421302319876452130⟩) (.leaf ⟨[13,35,88,145,262,424,564,578],0x5ba289438c607417602a95ccb42723b362949c1b80810ab9501a5a2c,0x3b2439876521040593817645203c39852764031⟩))) (.node (.node (.leaf ⟨[15,50,196,337,673,776],0xbac193c8427923647654c6745ca43679885276a958167a99b0b8abbc,0x145289176540314528769150431458219675403145826719504314576289105431456782190543⟩) (.leaf ⟨[7,49,76,98,137,282,660,769],0x3bac095b8497c016435125346a54c2435c762a98716b6809789aabbc,0x3b559872614303ae96318724503b696281745303b18497265130⟩)) (.node (.leaf ⟨[26,35,70,145,172,261,585],0xba689a4833c7b04961a1b5ac857409267132862c3231476c205b41098,0x2fb96387542102ee859726431030695786243102d9859764320127b79286543012a2896732541030589675341202e597428653102cd952876430129496832754103039683725410301967832541029b9874326510⟩) (.leaf ⟨[11,21,50,76,161,321,390,720,808],0xba1292c8ab743634588645573899527c7918b680abc679aabc,0x0⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,70,417,568],0x3ba81956870b7a206ba974516541239c32141924b86748130c2ba7058035c6,0xe976938542100b354987360210b354987632010e979638542100b359487360210b359487632010e869837542100e796847152300e79684751320099958762430109995876420310e798647152300e7986475132009998576243010999857642031⟩) (.leaf ⟨[13,22,42,81,161,259,356,408,578,644],0xcba4b9a380907576a715a6243c2437c38206141506c8547899ab,0x46d5987426301⟩)) (.leaf ⟨[13,19,38,74,212,312,385,609],0xba129438524767b6c3c59a54c683ab9627b57186c8904a789abc,0x3809487653120386849765230138098467513203868946753201⟩)) (.node (.leaf ⟨[11,21,50,76,353,390,664],0xbaa194b8c1c724635325647345c5637b9724c8915b6807a869aabc,0x26978946325012697896423051⟩) (.leaf ⟨[21,42,67,112,137,262,676,792],0x5ba409638a87491682c32592c43073a742b6891a6bc60b1a510903c8,0x42997628543103a893871465203a8983741560240b9782651043⟩))) (.node (.node (.leaf ⟨[14,37,152,226,321,531],0x3ba109a287087a5416226534854071943c10b6724b19c79165c096b3c285,0x1e0631798542019864971853201fc54798603211fb64985730211a959186740321ad596187043218b69825740311aa59681704321f3941768503219794872065311f494681705321f694786150321899872615043⟩) (.leaf ⟨[14,25,37,176,194,259,340,616],0x4ba589238c917b0cb6305b094a7534a8620ca716c812038a179264cb,0x40093287564013ff89375640123fe98276543103ea89765134023fc9438760512⟩)) (.node (.leaf ⟨[11,28,37,193,274,582,928],0x2ba8397186471563c95b07463a89837ca405c2a9361caab059c20581b2,0x328498761532033d94738605212f598742163502c09875360421⟩) (.leaf ⟨[13,22,49,74,131,228,321,664,800],0x1baa29348cb7523644659547c7839b5927a8c15676708c6b89aabc,0x0⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[22,120,137,291,581],0xcba019298312745a36c9645c835476a86357472b69a5816b797b098acbc,0x7d431987265006e5398706421070329874065107c5928174630079392780645107a392875640106b398764150207c9521874360079932870654107a932785604106b938674105207498317564020748937156042⟩) (.leaf ⟨[11,21,50,76,134,289,464,577,680],0x5ba879968a397716035a1240283076b23474012b3a4061b52899c5,0x46267958341204627698543210⟩)) (.leaf ⟨[7,42,52,73,145,338,652],0xba1294c8a957b376b281530497b40693125326a26170c806728514ca9,0x375987605432136d987654321037489751643203736978154230374985714623037396871453203729873146520⟩)) (.node (.leaf ⟨[21,26,35,300,448,585,646],0x4ba1799c8ac97016ab5c2956402183853b382c701ba6305452308ca,0x2586398705421257698730542125497281065342549782105643⟩) (.leaf ⟨[19,37,42,73,156,385,518,848],0xcba4190289372146528534c735497b36ca926c5619b86708b7a89abc,0x42169581743203f498651743203ce9842763510⟩))) (.node (.node (.leaf ⟨[11,21,97,134,306,456],0x180ba964782bc7c546321505c643206238b43b298ca78310a750241a6b1c,0x1c093587460211b492876543101bf98362754101be98376154201bd98276543101bc98735164201bb987364512019a985267430119c98753624101ba98763451201b998765324101b898576431201689876452130⟩) (.leaf ⟨[11,28,38,82,133,321,424,561],0xba1b9428c347a236489c57654ac7935a86275c58167ba7086b99abc,0x3b395876430213d185976432013dd98537642103c789576432013db79846503213d98973654021⟩)) (.node (.leaf ⟨[7,25,97,146,204,298,772],0x1ba8b9c98037ab2863074521a54c2106c3440237521049706421a56c8b,0x3277948365210323593786412032069748153202ee589376420131a698741532027a9428765310312958371642029d9876425031⟩) (.leaf ⟨[11,44,49,70,133,146,321,600,802],0xcba1b9a082174c32656458c93455639a47256c891780678bb9aabc,0x44e9845762310443978653412044a9853276410⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,50,198,337,673,778],0xcba019328937c496c645b725436563a89b87256a9a817b0978abcc,0x1112987615043111927816504311187296105431117892160543⟩) (.leaf ⟨[19,44,69,74,148,162,280,289,624,649,774],0xbacb91c832752369c645754473562981890768abbaabcc,0x46f9485627310⟩)) (.leaf ⟨[11,21,44,50,193,326,664,801],0x4ba019cb8127523643c548754ac5739b9625c681ab890687a9abc,0x0⟩)) (.node (.leaf ⟨[13,22,35,81,138,312,452],0xc3ba947286c472b7691a58c796421253a3682b5801c9a510b950b82ac,0x2ba95786342012ba95876432102b998672534012b898567043122b798576432102b998762354102b898657403212b798756342012b69876543021⟩) (.leaf ⟨[13,22,35,74,81,164,312,960],0xba129ab82373568456bc94a6483ba67285a7c156856079bc7989abc,0x0⟩))) (.node (.node (.leaf ⟨[14,19,37,73,240,897],0x5ba2096b83170c671945c382460a6387c09c8215093491ac2381304a267b,0x18c798256314018c798265341018c798526134018c798625431018c798562143018c798652413018c978256314018c978265341018c978526134018c978625431018c978562143018c9786524130⟩) (.leaf ⟨[35,52,73,82,133,392,526,785],0xbac19ab8347212643528534695c48763a99526c6719b89078caabbc,0x3d779218534603d479281563403cd79821546303e99582164730396947285316040c9832176540⟩)) (.node (.leaf ⟨[7,25,97,164,202,274,780],0x9ba1694580b7815c6423752ba24b90821346428180176c80a620cac97b,0x32687496153202db793865421031c879461532035178962154302de69872543012aa93287654102a59783625041⟩) (.leaf ⟨[21,26,41,70,162,193,268,624,771],0xbacb9ac812743436526543546a74356c57268b981890789bcaabc,0x4578937560412457893576402144b9658704321⟩)))))

private def subTree_9 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[7,57,450],0x437ba90c6852171826c04538a89c4ba59503ab461b273c90826a1b3ca3805cb914,0x2053982764100205398726410020539876241001f436598701201e429876531002059382764100205938726410020593876241001f463598701201e492876531002059832764100205983726410020598376241001f465398701201e498276531001f498736502101e476529830101f498763502101e476592830101f498765302101e476598230101d948736502101d948763502101d948765302101d984736502101d984763502101d984765302101d987436502101d987463502101d9874653021⟩) (.leaf ⟨[11,49,76,82,162,261,408,644,864],0xba129938ab73465c858c432938a452697615b85706897c6a9abbc,0x4529821765430⟩)) (.leaf ⟨[13,22,35,81,138,356,897],0x3ba8596480b72c6ba195a2a1439864730a1c25824c9012c47201365879,0x30b89746513202cf79836452012d179863254102c48976452310363897653142034c95867214302c1985732641035f9876432510⟩)) (.node (.leaf ⟨[11,21,97,134,306,712],0x1ba80964852b7ac560325a05c41320632784326178a78123a70b364bc195,0x236975863412022d869754321023589763451202299428765310234968354712023395687431202329876452130⟩) (.leaf ⟨[19,28,37,73,134,266,610,897],0x9ba409c18ac72465303524174235a965378c56287c7818b06ba99abc,0x3c096857234103a3958476302140b968752431040b98657234103c098675243103a39857460321⟩))) (.node (.node (.leaf ⟨[14,19,37,201,354,660],0xba3b9158a4c7ba26c2354696435c74356ba5729b8916a6807c879abc,0x14a76985421031496598437210148698735204114896785324011479876341520⟩) (.leaf ⟨[49,74,100,137,150,259,517,792],0xcbaa09018327c41463582354698b49583a452c9761b8670a789abbcc,0x3ae49218735603b239281754603b3389726541039a94318756203b49328175640⟩)) (.node (.leaf ⟨[7,49,73,162,212,268,538],0xcba2197085497a3346016253c793465b309182b006129850496845bc17,0x2ff97486532102f0978465213030896871543202db869754321027d793865421030789731654202a269872540312d3963875412030297821654302949684753201⟩) (.leaf ⟨[7,26,81,137,226,289,332,548,912],0xcba159408027316767578412b349a629c53162840ab05341207,0x0⟩)))) (.node (.node (.node (.node (.leaf ⟨[35,73,134,277,538],0x6baac9748b397505162948056a13284bc7153c640b2789a4312ac204801c7b,0xb956298743010b965928734100b865982743100ea69238745010d9693827540109c39287654100e159832746100b2598376412009e49783652100ea96328754100e195382764010b295387614020d9968327451009c938276450109e94873625010e798432756100c698437265100c189473265010d789473625010c198743256100d798743652100979876451320⟩) (.leaf ⟨[7,26,44,81,161,265,354,404,580,642],0xba129ab8c2c7456934567345c56378c9828916708ab679baabc,0x46c69874352104699854761320⟩)) (.leaf ⟨[22,37,67,137,240,280,554,836],0xbacb92184275a8c6a35c354a64359628a7916b57069878b9cabc,0x386598761432037d9527846301⟩)) (.node (.leaf ⟨[11,21,97,134,306,588,897],0x5baa49cb82c7316451253473458c47359ba9627c6817b890689aabc,0x269895472613026998574623102689857623410⟩) (.leaf ⟨[69,74,152,161,276,290,531,556],0xcba8292b86987301065943652734b9a734512a051b664059ba7cc1c3,0x41981093246754198190674325419891067345242992107845633aa92875416303aa98275461033aa9872106543⟩))) (.node (.node (.leaf ⟨[7,26,100,169,337,896],0xcbaa090189b7126546352426435c84376c372856a9451678a9780bc9abbc,0x1df39816705421f737918564021df38961075421f739781654021f737956180421f739765810421a892871654031a892865710431a898217564031a89825617043⟩) (.leaf ⟨[13,19,38,88,161,321,650,788],0x4ba1c9018ab7c326542357487543c9635b8925b5719c680a6879aabc,0x3fe79821654303e596872413503e59862753140⟩)) (.node (.leaf ⟨[26,35,69,137,276,646,864],0x5ba7b9c781374826ba459364c09741385c69c2b00819a6902b806aa1cb,0x31949876153202f5973280645134698472165302bf9876351042⟩) (.leaf ⟨[21,26,41,70,140,240,290,321,643],0xbacb93182ac75246373546745a45376c56287b9818906bc89aabc,0x44c95876043214579487650321457948675301244798736504124479876354021⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,105,178,280,708],0x9ba0192385cb74ac69345c6724356734546279ba8516b795807a698cabc,0x7d219804376507b217985630407b219786534006d298761543006d2978651403075921876543007592817564030769287165043⟩) (.leaf ⟨[7,41,81,138,196,274,292,688,840],0x1baab99282475c3668543948c364625897516895708697cabbaabc,0x44e921687543044e968217540344e9867521043⟩)) (.leaf ⟨[14,21,35,73,210,385,804],0xcba039148a57b2b6c39153436459c823456ba5829a7916b67087c89abc,0x377984576132037698756312403739576821340373984637152036f9876431520⟩)) (.node (.leaf ⟨[21,26,193,290,396,553,582],0xcba109418b247ca265735643546789a963c892b58196709a78acbbc,0x25852987046132585927806431255927180653425597281056432569782105643⟩) (.leaf ⟨[13,35,70,88,146,308,680,769],0xbacb9ac81973216345325c634584357826b47186956089a7a9cbabc,0x40997518463023cf93876514024228931765420⟩))) (.node (.node (.leaf ⟨[11,49,92,133,262,610],0x1ba2897b8aa27458c619c45069041234630cb1032785710b650c34341578,0x1c684397651201c5749862531017d74986523101bd53986742101bc79486251301b979486513201c495438761201c395483761201c295487361201c195487623101a49483765210177958736142016d985746132016c9847625301⟩) (.leaf ⟨[14,21,35,73,146,312,676,832],0x9ba019428347a2365cb54ac458653ab7629a87165b58076cc8799abc,0x3c89548726310⟩)) (.node (.leaf ⟨[25,35,69,146,172,330,772],0xcba2493b86078a876cb035b7a9540c1618367928a617b41056910c3387,0x300794186523032459187642302f0798216543031b6982715340317697821543027d92187654302a3947821653029e9873216540⟩) (.leaf ⟨[13,22,42,81,161,259,448,612,664],0xcba109a18b32723674568543c9735b4927a561c87680768c9baabc,0x43d9365218740⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,225,338,396],0xc83ba979b8a04797a62b05362143c51234793452c0861c167046589ab,0x1169487265103115938765421011698476251301159837564201116987465231011598735460211149876435021114986745320111496875432101139876125430⟩) (.leaf ⟨[13,50,70,81,138,161,259,360,404,536,548],0xcba219ab8c12744365c34575496389258176708ab679baabcc,0x4708964753210⟩)) (.leaf ⟨[7,42,52,73,145,338,652,801],0x5ba0c9ab8217c126453459c63454635c9726b7816a890789baabc,0x3919873146520⟩)) (.node (.leaf ⟨[14,21,35,73,184,274,708],0xba1c921839b743265645bc77345ca536b8726948176b56087ca989abc,0x2c086972453012bf85967403122be85976342102bd96587342102bc97862534102bb9687534012⟩) (.leaf ⟨[13,19,42,70,161,276,664,864],0xba1b9318a27b23646459c4577639b47256b85176c58067ac8a99abc,0x3f19758634201⟩))) (.node (.node (.leaf ⟨[14,19,37,200,432,833],0x5ba019a08937ac96365b428435123568a7426b589471856a96c0897cbabc,0x1d769285740311d769287543011d8596718034218e69872543011d8596781043218e698752403118d987216540318d9872615043⟩) (.leaf ⟨[13,22,49,74,162,193,356,792],0x6baa79c089b703526141527345c253a834256081341c0457678c99ab,0x40e89367540213e489765432103c49786543210⟩)) (.node (.leaf ⟨[22,25,67,161,292,394,588],0x3ba8b95983c47a0c61210524a5402387623848292714391064370ab5c6,0x3087498605321325829765431031a7948605321352697820543130e69871543022ac94837065212a6984370652134e9873106542⟩) (.leaf ⟨[11,21,38,76,194,304,385,609,664],0xbac19928b2473c644659534aa735b85276c68157979068acb9abc,0x45b938754602145c9367584201⟩)))))

private def subTree_10 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[7,57,960],0x7baa099b815701662543a9c8412352c3648743256b87a9341756b89a560879acbc,0x1f298716504301f298716540301f298761504301f298761540301f298765104301f298765140301f928716504301f928716540301f928761504301f928761540301f928765104301f928765140301f982716504301f982716540301f982761504301f982761540301f982765104301f982765140301f987216504301f987216540301f987261504301f987261540301f987265104301f9872651403⟩) (.leaf ⟨[28,37,50,70,73,138,145,480,771],0x9ba109ab831724563635426453b74365957286ac818c07c9ba9abc,0x44a893764502144a896370452144a8976350421⟩)) (.leaf ⟨[13,22,35,74,145,452,808],0xbaa199c81b75236c34567624358c7538a8726948176c56087bba99abc,0x33e894765320136589657143022c379846523103629875416302⟩)) (.node (.leaf ⟨[7,41,81,156,386,864],0x3ba419758987bc76a0654a045b82b3018892760b5418bc766203c120c97a,0x22d39187654202365974826310236597846231023398736524012339876325401⟩) (.leaf ⟨[21,41,67,112,134,266,664,804],0xcba13991842732b6c45845c354b6837a62897915685708697acb9abc,0x41196504387213a993287654103c09872651043⟩))) (.node (.node (.leaf ⟨[7,49,74,356,393,658],0x3ba81902866472c673cb5a8984ba17340c702315656179450c90a481b,0x149498265731014b798635142014a59847631021489876542031⟩) (.leaf ⟨[21,26,38,41,67,204,385,624],0x4ba01912852374cb6a3c5489846aa638c892b775169c670a7b589abc,0x3b897863415203b897864351203b797865432103928967453201⟩)) (.node (.leaf ⟨[25,38,69,131,304,330,652],0x7baa19c9804871836b09057346243c5253c3c259061c814056867a9abb,0x28992876543102ef897316524030889726153402da6978154230306796852430129598431765202ac9832716540⟩) (.leaf ⟨[7,25,42,52,204,322,417,577,658],0x1ba4292485c57a06785318341297360692135613b00769ba254,0x43676985423104354896735210⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,81,138,297,564],0x6baac94781c97b09068213b52c5146372354c082c456231457691506879aab,0xed75298643100bb75918364200ae43897652010ec79328564100da49287653100b569827415300e049827653010eb97328564100ea94387165200e1943876502109f94837561200d8948276530109d93786254010d398421657300e589437560210c0987326540109a9873652041⟩) (.leaf ⟨[26,44,49,67,84,133,162,265,712,774],0x9bacb90c85173146532564c23456b753862a8167087a99c9babc,0x46a983761425046a9873164520⟩)) (.leaf ⟨[14,19,37,184,193,354,596,776],0xcba019428287453466b5ca34c753a9726b8916a560798b87c9abc,0x38159387642013819538674021⟩)) (.node (.leaf ⟨[7,25,42,196,353,658,780],0xba1c9a18527c436a245b637465c8539c9628a691b77806a789babc,0x2689876245031⟩) (.leaf ⟨[19,28,37,42,70,137,240,833],0xcba309238017259468b54ca2486653a7c47269c5617ab790b3889abc,0x3ed89674520313ed89675423013ed98674520313ed9867542301⟩))) (.node (.node (.leaf ⟨[13,26,35,81,198,804],0x4baa590181c72a3b6c423547824365c783456a9972a6917c56087bb89abc,0x1fe89756043211f289765403211ae89765432101ef79826514301fe98756043211f298765403211ae98765432101ef97826514301fd98763154201e398673514201e19874261530⟩) (.leaf ⟨[7,26,41,84,162,321,657,780],0x1ba7294c80671546829b5c7027468c53b98329a68142739005a311ac,0x3ff78931645203ca69827453013e896872145303a59853740621⟩)) (.node (.leaf ⟨[7,26,41,193,276,676,834],0x5ba0c9418947ca96325b4134658c273456c6b259861a978056978ababc,0x3154987615320340943876052134798753164202c49684751032⟩) (.leaf ⟨[11,28,49,69,162,338,385,518,616],0x4ba0191b8c3274ac6523549546c5639a67258c891780b8a67b9abc,0x45779486153204469687245130⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,22,195,305,554],0x4ba0c979826178597653c8520a2439b1b3c0255026ac132316360b41a89,0x7c763985421007c76938542100806598743021074584970631207f6958743012074589470631207f6985743012074854976032107f9658734021074859476032107f968573402107e9867354021071785961043207e98763540210717895610432⟩) (.leaf ⟨[21,26,38,41,194,321,432,588,641],0xcba01912842373568b5c79845aa43c54927b561796708a86bc9abc,0x4667896435210⟩)) (.leaf ⟨[7,26,41,193,276,418,588],0x3ba2194785a87c906c1c5b70247b8a763b1652485418b8b03a6a0154c7,0x36d74896532103789758614320375768951342037659876143203749876312540⟩)) (.node (.leaf ⟨[14,19,37,73,226,340,568],0x8ba6397284ab7051c6b065b904c2430135219571ac4102367a25cb6,0x2579876543210248879654320125987965421302488976453021259897645231024898746503212599874653210⟩) (.leaf ⟨[35,69,88,146,172,265,518,816],0xcba209a18947c31263453b59854683b762c94916a757068a789abcbc,0x41059418673203d2392876541040096518743204238391756402⟩))) (.node (.node (.leaf ⟨[11,21,97,178,262,712],0x4baa09538b3671726019536c142a927348b0824bca1851639c0824590b3a,0x1c984962753101c884976153201c763987542101ba79852461301ae93287654101c2958261743019095863714201c195876314201699876352140⟩) (.leaf ⟨[13,19,74,97,148,294,385,568],0x4ba079a683957858621a8b5271420203b163214321cb190ba40c3957,0x3d396817534203df98217645303de98276354103ca98726531403c59682714530⟩)) (.node (.leaf ⟨[22,25,35,172,193,330,772],0xcba2090181273585643456cb73456a98a83c472a6918b560798b7c9abc,0x32169487053212fb69287543012ff798326541031c6984705321316697830542130795387064212a0958730642129e9874206531⟩) (.leaf ⟨[7,44,84,138,193,274,289,537,610],0xbaac921841275c346546585346c6739c85267998179078abbaabc,0x44f94356872104498397456021449893476502144e943568702144495837624104449857326410⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,114,172,262,705],0xba4c91b8352747365245bc37459ca5376b8862ac9816b690a7879abc,0x11b749836510211a649872503111a648975230111459786214301199548726031119958476230111894873652101179587623410⟩) (.leaf ⟨[13,50,67,84,104,134,161,266,273,664,804],0x9bac190c8427613645c2453545638b2781667087b9aa99abcc,0x4719852764310⟩)) (.leaf ⟨[21,26,38,41,67,204,368,385],0x576ba9013862479b1684053c324127b341c827a0c16b39a0ca04198b,0x393968734152039396874351203929687325410393986715342039398675143203929867543210⟩)) (.node (.leaf ⟨[14,21,35,73,228,274,664],0xba1c93182237ba465c925346547c8736b7926a48176b56087ca989abc,0x2c686957432102c586972453012c465987340122c385976342102b779846523012c296587342102c19687450312⟩) (.leaf ⟨[11,21,38,97,146,268,568,960],0x9baab9418127346235b4c64a7673ba7c256885176b58067ac8999abc,0x0⟩))) (.node (.node (.leaf ⟨[26,37,76,209,259,674],0xbacb9318a9c741563c4659723465b723465a84257695719a680798babcc,0x1db839276541019f7396824501214639785041221c63975840211bf598761403219a49875613201ee94378605121e994376850211919482176530186948731652020f948716052320e9487615032⟩) (.leaf ⟨[14,25,37,146,193,290,340,616],0xcba019148c23745ab639567243c473a96527b8615758067989bcaabc,0x41097086354123ae968735421040f89375640123e789765423103fc9518740623⟩)) (.node (.leaf ⟨[14,35,82,137,273,420,581],0x7ba8c9c687037a90624a450351432615324bc03b2928140b42051b8c97,0x30683697514202d9729865430130e96387154202ae79286543012de86973254102b27968352410350976853241030394738615202a8987436251034c9768432510⟩) (.leaf ⟨[14,25,52,162,193,259,360,517,594],0xcba109018b42756a36245c354c88736a56279b9816907789acbabc,0x45b5439876210460694875132045795387164204619438765021⟩)))))

private def subTree_11 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[71,153,298,564],0xba26975803b7a193614217540814256835bc42b60421b065c04363c97,0x2321095438760232190587436022219876453002329108574630222918674503022298165074302392108756430229218647053022928160547302298210654370219865743210⟩) (.leaf ⟨[7,28,41,82,100,145,266,674,833],0x9ba0c9a18127c3465635426435c45368c57286a7818b07b999aabc,0x44e976854302144a978620541344a9872650431⟩)) (.leaf ⟨[21,26,35,73,164,450,780],0xba1c9918a973246b325467834675a94836c7528671895607b8acb9abc,0x3357958604231341894756321033f79831645202c57985613240364698721543035696872154303609874216530⟩)) (.node (.leaf ⟨[21,41,70,138,449,562],0xcba0191b8c9274396523546c8643b774365894527689a581767089aacbbc,0x22f765948032122f769584302122b691587402322b6951780423234498765102322b968715403222b9678510432234946587103222889271650432288972610543⟩) (.leaf ⟨[11,44,49,69,134,274,600,897],0x1ba0396288972b631905b7a4ac4b583127426b9c61258470570381c9,0x3da68792543013fd97852641303f898752641303ee9875264301⟩))) (.node (.node (.leaf ⟨[19,37,73,142,368,897],0x4ba019cb8ac732645135247543827354cb68275ca56187ba890699abc,0x149798236415014979826345101497983261450149798623541014979836215401497986325140⟩) (.leaf ⟨[11,21,44,50,70,216,385,609],0xba21912856374cb643c568a843c9438b47269c561a7b8907a589abc,0x3b987965142303b987965413203b887965340213b8879654320139389675340213938967543201⟩)) (.node (.leaf ⟨[25,35,69,202,300,400,518],0x6ba579ac818174cb6201453c8234ba77530092b832176980a26c5691bc,0x2f174918652302dc51987642302f179481653202dc59178643202967982365410304698271534030468972154302a09783216540⟩) (.leaf ⟨[13,22,49,74,162,193,356,408,771],0xbacb9ac83172526443562543c7435b6728a981890769bcaabc,0x437983576421043798534276104379876352410⟩)))) (.node (.node (.node (.node (.leaf ⟨[30,35,69,137,785],0x4bac090983571c136428615234cab465826354ba78265b957186a98c079abc,0xda59218743600da592817463009c492786315009c49287635100da598217643009c497286135009c498276531009c497826153009c49872651300da95218743600da952817463009c942786315009c94287635100da958217643009c947286135009c948276531009c947826153009c94872651300e898321765400c298327154600df98327654100c298372156400df98372651400c298732165400df9873261540⟩) (.leaf ⟨[11,21,88,97,146,164,268,290,582,897],0x9bacb90182474c67532548346c76537b8562a71780a8b9c99abc,0x46d986710534246d9687150432⟩)) (.leaf ⟨[19,38,74,133,184,265,340,609],0xba1c9328a237464b6c645ca54b87359826c56179879087b9aabc,0x38195487632103878496752301387894765320137f98765421303839328765401⟩)) (.node (.leaf ⟨[21,41,70,138,420,600,771],0xbacb92c89174326454956c8345b778365728965189a60897aacbbc,0x26989217643502698976214305⟩) (.leaf ⟨[11,21,44,50,70,216,385,864],0x6baa5939883702c6745250472073251b26c9c218ab9103acb4109a86,0x41a896753402141a8967543201⟩))) (.node (.node (.leaf ⟨[11,44,49,82,197,774],0x7ba419928367b1536c0ac584078945ac6032c9171520041a9cb0a534b1b8,0x1f479680453211c489764053211af79684503211f1798205643118779835604211ff69875104321f497680453211c498764053211af97684503211f1978205643118797835604211ff96875104321e298671543021fd9867510432⟩) (.leaf ⟨[14,25,37,112,131,322,660,808],0xbac191283c7a23645945b65498936a4b26976158a5706c878b9cabc,0x3df79814365203fd9843760512⟩)) (.node (.leaf ⟨[11,28,37,193,274,610,900],0x6ba8795182b7426a1850a73460129435210b05283014aa901483cb56c7,0x32b498761532033f947386052133395873604212f698472163502c59857360421⟩) (.leaf ⟨[14,25,52,69,162,259,360,594,641],0xbaa2943851476cb652c54354c99836a5627b87916708c87ab9abc,0x448649875302145796487253104559438765021⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,26,169,337,612],0x7ba8b96c85247a90263a65030461251324b4923650981320c41304178ab,0x7d765984321007a5498730621082649783520107a594780362108269487532010769438765021081964875320107f9387265401073948765103207f98327564010739846715032⟩) (.leaf ⟨[37,50,70,73,138,145,284,736,769],0xbacb9ac84173946539541243c5634a7526b871566809789acbabc,0x0⟩)) (.leaf ⟨[22,37,67,137,280,452,554],0xcba409a18c137a246b62534c374568a95378627a7916b58067989bcabc,0x36e849675321037998376125403787983615420377598761432037498472153603709874316520⟩)) (.node (.leaf ⟨[14,21,35,73,210,312,676],0xba1292c84437a346b59b5ca54c863ab7829a6917b57086c6789abc,0x254879265143024e879645320125b879654321025a98675432102439784652031⟩) (.leaf ⟨[19,37,42,73,212,385,518,792],0x9ba209ac80b7c31645125734c834945386729c56179b780ab86a9abc,0x423695817432042269851743203fa96851743203d09482763510⟩))) (.node (.node (.leaf ⟨[11,21,97,216,262,674],0xcba359798c5b7610683615b824b07283159072a9b8c9317ca4072824ac1b,0x1cc84926753101cb84967153201ca84976523101c752987643101bb79825461301b859867421301b193287654101c39586217430193958637142016a9876352140⟩) (.leaf ⟨[7,26,81,98,140,308,385,553],0x4ba0b9258c3174126345ac568345c6739c9826b5617a87908b7a9abc,0x3d496827354103ac95876432013e098317465203a798376154203de89276543013cc89736451203c99682741530⟩)) (.node (.leaf ⟨[11,21,108,161,322,408,518],0x5ba729098a367894615435b7674c01c130182c02c1a98ab034842bca97,0x32c649738520132b527986431032a684379520132967948352103285982764310304697843521029f9786325401⟩) (.leaf ⟨[11,21,44,82,162,324,385,609,664],0xbac19128b2c7456934569345c8739b5627868157979068acbaabc,0x4509267854301448897654310244b9476208351⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,49,172,210,262,581],0xcba1090183587bc246532546ca346745379b8962c671a8790a68b9abc,0x12274398652011217498265310120749862531011f54896713021155987264301116698753142011e942876531011d958427631011c95847623101199578630421⟩) (.leaf ⟨[73,84,98,138,145,164,268,274,289,519,568],0xbaac921831274643657934585468356297179078bcacababc,0x4709108437562470918047365247098107435624719210654783⟩)) (.leaf ⟨[21,26,38,41,193,332,432,515],0x5baa89c082917487637b5c462459293bc3c26804165c1604735a89ab,0x3947968341520394796843512039479861534203947986514320⟩)) (.node (.leaf ⟨[13,19,38,97,202,280,660],0xcba8b97380a97b916a44051232543c62347382570417c17056469589ab,0x2cc87956423102cb86971543202ca86975243012c986975432102b869872503412c897681543202aa96587314202c79784652031⟩) (.leaf ⟨[11,21,38,97,146,268,600,928],0x9ba019a281b7236456457c4588536b37268c48176b56087aca999abc,0x42596854732014259865437021⟩))) (.node (.node (.leaf ⟨[19,37,74,140,449,816],0xbacb91c895732964a256c384b5563248a43265897415689a670897acbbc,0x1c959178634021c95971683042210498765132021949876531021e7938765410219098271645031909872614053⟩) (.leaf ⟨[7,41,52,82,138,321,657,780],0xbaac95b8347c23645125346c67499538c862b948156979078aababc,0x40f78932654103c769872453013ab97581634203e1948725630140e98732654103e29843756021⟩)) (.node (.leaf ⟨[11,37,70,145,274,360,652],0xcba05931846275136cb745ac284356ab379726c46179859067889baabc,0x31f628975431035296748253012af698375421035197684253102af78962543012a79837265401⟩) (.leaf ⟨[7,26,49,73,172,324,385,546,720],0x9ba20901844b71263c5945347a536c672a986159a780bc76b89abc,0x45b8394761520⟩)))))

private def subTree_12 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[7,89,170,308],0x8c7ba962580927a25b60310459a304156134413268b7c6134b34801c2c875,0x298439576102029849375612002873986504210277389465102027739864512002989437652100287938605241027783945601202779386542100287983065214027789354602102779835642010266987154320026697851430202667985410320259532876410024942876531002494826753010249842657031⟩) (.leaf ⟨[14,19,41,69,148,162,328,624,897],0xba129a98cb734652354754347358968275b56187a8c06cb9a9abc,0x43d9685273041⟩)) (.leaf ⟨[11,22,37,81,392,674,836],0x9baa792585071c69c157b064c3a96435702382cb7b19a42016b0218a5c,0x35c59867204312c6958730624133398743615203619876420531⟩)) (.node (.leaf ⟨[21,41,70,138,240,771],0x5baa89208cb769026c7645031c43691325474625137c3712573015480bb9,0x22b592687401322b596278041322b598726403122b5978620431235498675103222b952687401322b956278041322b958726403122b95786204312359486751032⟩) (.leaf ⟨[26,41,52,67,133,262,712,785],0xbac192c8ab753469125364c5649b673a45267978156989078bcaabc,0x3d968972543013f2974826513040e96842753103f69847265301⟩))) (.node (.node (.leaf ⟨[11,21,224,326,664,801],0xcba0b9318927b1365295654c834835b6742c58957186b9a60897aacbc,0x14a987621450314a9876241053⟩) (.leaf ⟨[21,26,38,41,67,204,368,896],0xba219128437ab64345b89546ac83a46928b7c15695607abc7589abc,0x0⟩)) (.node (.leaf ⟨[13,26,35,81,134,356,897],0x3bac09498ac70465312534714235c273458a96827a56187c8b06b99abc,0x2f3798465132028189736542012f389763254102e2897635241030989765341202e198547613202e198573264102929857362410⟩) (.leaf ⟨[25,42,52,131,204,261,338,518,609],0x1ba2b9c28443756ac66459c3546b5637a8729817908c7b9aabc,0x4365439678210437549876103243759487163024379548176320⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,60,73,146,801],0x9bacb9a7831780546012825b360413c76342503274682c135748150c8699ab,0xec69318745200ea59287604310d949387650210b6698271453009f59837640210db498275630109d49786513020ec96318745200ea95287604310d994387650210b6968271453009f95837640210db948275630109d94786513020d498421756300e498437650210c39873256401⟩) (.leaf ⟨[11,21,82,100,140,162,280,449,545,774],0xbacb9ac81273736434566548c74736b85629818907a59bacabc,0x46c894760523146c8974650321⟩)) (.leaf ⟨[26,35,69,137,240,276,556,834],0x1ba429248c570690678508341573143921a61476c057a3652b890,0x387598761432037c9837654102⟩)) (.node (.leaf ⟨[11,21,44,50,193,326,408],0x620ba99268acb70b563175b28193425743983126c8a147580490736ab2,0x26f968704532126e958764321026d986713254026c985762304126c985763240126d987615432026c987560423126c987564032126b987615432026a9687154320⟩) (.leaf ⟨[19,28,38,69,137,240,266,801],0x8ba539628407aba16237c5264b01930729427a607165c350148cb359,0x40289576420313f9875964320140398756402313da87956432013f59658742031⟩))) (.node (.node (.leaf ⟨[13,26,35,81,390,612],0x2ba5893580a0710c69841523c74a6b91936b2a08320961246b0c49bc2a87,0x20087956043211f587965403211b1879654321020089756043211f589765403211b189765432101f087926514301ff97863154201e496873514201f089726514301ff98763154201e49867351420⟩) (.leaf ⟨[13,19,74,97,148,416,550,792],0xbac593b8237b126345a45984c68936b4629b7c1695706a878ca9abc,0x40089203765413d379186352403e99482573061⟩)) (.node (.leaf ⟨[26,35,69,137,276,676,834],0x6ba519108047b9362485318b42950a93b20c3c24271c9720c9346a18a6,0x31f498761532033494782605312f697328064512ec97832165402c69873261540⟩) (.leaf ⟨[7,25,52,76,162,266,353,594,641],0xba4b9128c2374ac6534566549c78356c5627b8971890a87ab9abc,0x4497598643021447698725043144c96587243104569538674012⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,26,116,169,833],0x1baa59248c372b97606b57a8240315c3b0a0823651301658b2760514c79,0x7959487036210754938756021082593876420107f4987165302072498765103207995487036210759438756021082953876420107f948716530207294876510320809842765301⟩) (.leaf ⟨[14,21,41,82,162,356,385,577,664],0xbac19a28b1473c6523549543c7935b8627a48157670968c9baabc,0x4678796534210⟩)) (.leaf ⟨[14,19,37,193,354,660,776],0xbac19ac81275346a6354b97435c453678a7926b8617a580679b89cabc,0x375895736024137598756304213719876341520⟩)) (.node (.leaf ⟨[11,21,97,134,306,332,664],0xba1c9328b4b7c9463523546754ca63b6925c8716b580769879aabc,0x25c659874321024f796385420124f79683450212599438765210⟩) (.leaf ⟨[35,69,88,145,172,262,522,816],0x1ba4b90c8a578938602b275c564893b932cb60134c74061c35702a58,0x400794186532040996418573203d193876514204219831765402⟩))) (.node (.node (.leaf ⟨[13,58,81,161,262,706],0x8baa59c78b63744b63705861524c01063215931248cb62911403260598a7,0x1cf94581763201cf94857163201ce94876513201cd53987642101c059682740311c0598672403119695276184301c4952867143019695721684301c4958276143016f983762504116f9873265041⟩) (.leaf ⟨[14,25,37,67,176,340,386,616],0xbac29148a2374ac659b5639456739a852b948167a5607c88b7c9abc,0x3b496875432103e089375640123df89275634103cb8976513402⟩)) (.node (.leaf ⟨[13,54,81,161,266,452,515],0xba1c94182327b2463a354c785467c56374b89982a7916c670b85a9abc,0x32d537928641032d53978264102dc593872641032b59386714202dc598327641032b5983761420328596837142032859867314202a198376215402a19873261540⟩) (.leaf ⟨[7,25,116,146,193,268,290,545,586],0xba1b93284237c54c6794567546c863ac5728ba81690a57b989abc,0x4507329568410445739862541044959387462104479847351620⟩)))) (.node (.node (.node (.node (.leaf ⟨[21,41,78,178,259,705],0x8ba6299c834b713160c9547b5741a910372cb03286a1751c2605b04ac,0x12373891546201237389516420123739846152012373986451201156987245130115698742153011e943857162011e943875612011e948316572011e948361752011894872561301189487521630⟩) (.leaf ⟨[7,42,52,88,137,196,273,322,545,658,780],0xbacb92c8127543653459c77545639828916709768abbacabc,0x4709758164320⟩)) (.leaf ⟨[7,26,73,84,162,300,401,545],0x8ba2093784057b9c68a3715b5241aab3691625c631790c90360271ca,0x3998792654310398769853420139789627543103968957641320395894763512039479826543013939782654301⟩)) (.node (.leaf ⟨[21,26,35,70,172,265,705],0xcba1490182397a23644b56c7824356a9a537c672ab56187c780b989abc,0x2d286972534102d185976143202d085976431202cf85976423012b679863254102ce96587143202cd96487523012c797852643102c196857143202bb968731542028d9875326410⟩) (.leaf ⟨[7,25,42,52,210,321,641,780],0x7ba86991860735263285bc90cb4521c38ba42590317b350a017a149c,0x42a789613542042a8769135420⟩))) (.node (.node (.leaf ⟨[19,37,74,140,432,833],0x7ba839068697a2560a45735c4b71236a094820b13901234c53102541c86a,0x1cc5917863402214596718034219d598726340121c597681043219d697851304221149876531021eb93876541021939872614053⟩) (.leaf ⟨[14,21,41,82,162,321,664,804],0xbac19ab82c744263594583945c6539b562a98714678056978cbaabc,0x3c669875432103fd9851746023⟩)) (.node (.leaf ⟨[13,35,81,198,266,656,804],0xba6197383b7a826a14951318456ac34057b9423561b0270346022c981,0x31b37928605412b092187654302b497482605312a9978326154034f8796310542⟩) (.leaf ⟨[7,25,50,74,172,324,385,545,720],0x6ba719908ba370463c57b2841c23a55b2c7851042470152ca07ab3,0x45c63987415204624298567301⟩)))))

private def subTree_13 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[19,101,393,526],0x7ba139068531722b6a14405bca984025c76c351ac52b01591ac02a20c498b,0x284291876530028429817653002c43798156200284921876530028492817653002c473981562002c498371652002c498731652002b9483716520026739286540102b9487316520026739826540102a948762513002b9843716520026793286540102b9847316520026793826540102a984762513002a976482153002a9768421530⟩) (.leaf ⟨[21,42,76,131,176,265,338,518,609],0x1ba4292485c5731a0627853834097360169204a5613c01c7a6b825,0x44f76298543104606938570412447598761042346096387540214479587164032⟩)) (.leaf ⟨[7,25,42,97,148,332,898],0xba1492c8357ab6c4735246824365c9836c4928b671895607a8b7a9abc,0x33d897561234036679862135402bf698725403135896872035412bb9873625401⟩)) (.node (.leaf ⟨[11,21,162,324,408,609],0x6ba7c9a081c8709b64395451463c423a560423578231457891507689caab,0x22f527968430122f572694803122c597862430122c5796842031236398765410222a987261540322a9786251043⟩) (.leaf ⟨[21,41,70,112,131,266,664,804],0xcba019a284b73236c45945c354b69378629a57168978056978caabbc,0x3dc798154632041295318764023f19381567420⟩))) (.node (.node (.leaf ⟨[11,21,97,178,204,262],0x6cbba94c0893a7b7186220153523460a8239673942c0561c1470567589ab,0x1569438765210155948376512015594873562101549487625130154948675231015393876542101528937654210151987362514015098736542011519876352410150987634502114f987652341014e943876521014d958472613014d958746231014c9587623410⟩) (.leaf ⟨[11,21,44,50,70,216,321,673],0xcba16920833471976578561894bc613750b289aa31476420ca0c2418,0x3bc87965042313bc87965403213bb87946350213bb87946532013ba98746350213ba9874653201⟩)) (.node (.leaf ⟨[7,26,49,73,164,450,780],0x3ba2497981b7aac616853b7074518950392452b3c6189910bc660c8ab7,0x2f48957603421285894765321030a89731652402e379846125302f369872543012929874625031⟩) (.leaf ⟨[7,28,41,82,228,290,401,577,650],0xcba829718c4b7096b635aa041b563ac9825025114007241887a,0x438489657321043779863154204379783651402⟩)))) (.node (.node (.node (.node (.leaf ⟨[60,69,137,274,547],0xba139918a4b782376409a2560189425a683c4b5620b32516c947405cb3187,0xed42198736500ed42918763500b932897504610b932987540610dd59218743600ba49287136500a049287631500ba49827163500a049827613500e993218754600c893281756400e693287540610c893821765400e693827504610c498321765400e298327054610dc983276540109e983765410209e9873651402⟩) (.leaf ⟨[14,35,56,82,148,193,265,356,517,898],0xcba0192b81274568345c97345c56378b892a8167086a79cb9abc,0x46d6984750321⟩)) (.leaf ⟨[19,37,184,193,266,340,524,610],0xba1294386cb745ac6245c384b673595287916a5607a88c7b9abc,0x382653987421038521987654303809837654102⟩)) (.node (.leaf ⟨[7,42,52,73,145,338,396],0xa1ba92cb843c734265123548c75649743c8952b6871a56807969baabc,0x27896870543212779587634210276986573421027598671452302749857643201275987615432027498756340212739876154320272987651043227196871543202709875164320⟩) (.leaf ⟨[11,28,49,69,134,232,290,848],0x6ba1093c8c376a426845aa840753420123b929153697021570b4a3c8,0x41e89675432103d979861450323f09648573210⟩))) (.node (.node (.leaf ⟨[13,22,81,168,291,706],0x1ba4292483c570a061785638340512973562b6921734056103b072b94ca8,0x1b376958043211ce86795403211f765987430211b279862054311f6698725403120059867104321b096278054311f396287540311c496827504311e696827540311fe95867104321e59872165043⟩) (.leaf ⟨[37,42,70,81,131,156,265,786],0x4ba209018ac7b31263458354769364a9536c5927b7816708ca89babc,0x3cf98327654103e39837265410402987326541040198736524103c594328756103ba96382754103f596832754103ed9843276510⟩)) (.node (.leaf ⟨[14,21,41,210,321,641,802],0x3ba549618027a8b6a475109641027930564ca526431c201180b3c25a78,0x2dd27836915402dd387296514034339786215402dd72386915402dd8327965140343938762154034378392651403438793265140⟩) (.leaf ⟨[11,21,44,98,134,216,321,673,784],0xbaa19128cb7523643c5475499735b48276c56187a890c6a89babc,0x43f5982746031⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,102,184,960],0xba1b92188273867453bc34a676735ab9c2456856179b845067a98c9abc,0x81298716543007739876145020773987641052081928716543007793876145020779387641052⟩) (.leaf ⟨[21,26,38,41,131,204,321,578,816],0xcba0192583276a9364b5c85849aa438c892b67619670a7cb589abc,0x0⟩)) (.leaf ⟨[11,21,114,161,321,518,904],0x9ba5090c8a17146c83256483475c263589472659ca7b196680ab879abc,0x3779376258140377973265814037696847521303769867452130⟩)) (.node (.leaf ⟨[11,21,97,134,216,306,556],0x8ba4799283367a0c3604745129416031152b70b168510b788cb9962,0x24a9837654210258987365421025c879654321025a793865412024b897365420125a973864521024b9873645021⟩) (.leaf ⟨[35,44,74,81,133,278,664,769],0x1ba4292486570c065313850142934aa73559214761328c016bc3796b,0x42348921765303d549827651303d695218763403ec954817632042184921765304229842176530⟩))) (.node (.node (.leaf ⟨[11,21,166,216,289,577],0x8ba769c9804073ba7622351451423c9235a634285070c146571506c789ab,0x1cd32154987601c723956174801c723956718401c732965481701c732965847101bd39852164701bd3985261740170398671452017039867412501bd93825471601bd938257461017093876254101709387652140⟩) (.leaf ⟨[11,21,70,97,152,306,556,896],0xbaa19258347126345cb569845c6739b7c2698916b5607a8c87a9abc,0x3cd49827063513cd9482760531⟩)) (.node (.leaf ⟨[25,35,172,193,276,330,518],0x5ba0692c84107293b61a25307834ca2b4738982479150c407baba18c69,0x31073298654102f9739826541032d519876432032a68297053412f1798326541032c678290543132967892154302a297386154022a39873206541⟩) (.leaf ⟨[11,21,44,98,216,321,388,530,673],0xcba0191285ab7236c64593546c8736b462785817697908aca9babc,0x44f8496751320445598274603144c9486207351⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,225,330,404,546],0x4ba519758a2b73086c605cac4b39c9308417269ba921488304970ba1c,0x12332987654101204938751620121498371562011f489357601211a47986530211149876452031⟩) (.leaf ⟨[13,52,74,81,134,161,274,296,515,664,836],0xbacb91284c7524683654c7348539825917670b768ac9aabbc,0x0⟩)) (.leaf ⟨[21,26,38,41,193,332,432,578],0xba129cb83a3753467c5489548a283ac492b8671595607a8c67b9abc,0x39a8796543210397897634052139789764350213929786543210⟩)) (.node (.leaf ⟨[7,41,50,81,202,268,660],0x8ba57994803672206b3cb58a91794b6132a0c2a7a51471206ca15c5048,0x2d887926453102d786971425302d686975342012d586975431202b979851426302d497681425302d397586432102bc978514263028d9874256031⟩) (.leaf ⟨[7,42,52,73,145,338,652,769],0x5bac09ab8047c31645125346c23459635c7926b8716a6809789baabc,0x42c789516342042c875913624042b9873146520⟩))) (.node (.node (.leaf ⟨[11,22,164,305,456,577],0xcba019128c947a296635b487435c563789382567a451678a97b0698bacbc,0x1fc32786590411ec32987654011da391760845221b391876540219f39871605422123978165402194498761053221e396875104219c9872165403⟩) (.leaf ⟨[11,21,97,146,168,324,550,792],0xcba019ab8147c33264523549548c86395926a6719b78056978cbaabc,0x41089203657413c879186435203e69218754630⟩)) (.node (.leaf ⟨[7,25,97,148,202,290,780],0xcba109018427bc836452458639456c7a53c682b9761a85706987b9aabc,0x34598471653202b07938654210321897461523035279862153402b269785243012aa941876532031e9582716340⟩) (.leaf ⟨[19,28,37,42,70,137,240,321,898],0xcba3190382471264485bc95486a6357c57269c7b16907ab3889abc,0x4639873651420⟩)))))

private def subTree_14 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[35,77,150,792],0x2ba8c95b8c970674631813520b93542c9031a612547481b205a701c297ab6,0x29291087654302e4928067513027291876543002e4982076531027298175640302b2987165043029921087654302e9428067513027921876543002e9482076531027928175640302b928716504302d984207653102c982716054302c9872106534⟩) (.leaf ⟨[19,37,74,84,140,162,265,705,816],0xbacb91c832742369945c654b5634898726548156979078aacabbc,0x454897654310245d9487653102⟩)) (.leaf ⟨[19,28,42,69,161,390,840],0xcba3297189b7140686450275348c2a9063a182aba71c28506a4b0c987b,0x3367958604321365796820453130c698715304234d96782045312bc98547063213629874206531⟩)) (.node (.leaf ⟨[13,49,212,322,642,808],0x9bac89018827b10672b5c9634094736b1ac2b705617b08750231aca32589,0x22e289175643022e821975643022e765429810322e5476921803⟩) (.leaf ⟨[41,52,67,133,216,262,522,785],0x5ba1c974869780036ab3750124ab44136802b97981bc0c6025ac1768,0x3e069482751303c369851743203ea49837650213dd964827513040f96842753104039847265301⟩))) (.node (.node (.leaf ⟨[13,54,81,161,202,259],0x15ba942a8a9b75543618b05c7c3647878236ab61423c82c7197c0b01a95,0x15793164857201579361845720157934816752015793846175201579365871420157938765412015298245176301529827564130152984215763015298726541301529856271430152986572143014e942561873014e942867513014e945216873014e948276513014e946728153014e9476821530⟩) (.leaf ⟨[21,26,38,41,131,204,321,624],0x1bac492386397049c64b5ca5649b623b7082a187150475081b5296ac,0x3bf98276543103be97863415203be97864351203bd97865432103ba98471635203ba9847615320⟩)) (.node (.leaf ⟨[14,25,35,69,400,706,804],0xcba419928a9714636354c354678263845a98b26a78159570c687bc9abc,0x2e395837602412e398573604212f297832165402939873461520⟩) (.leaf ⟨[7,49,73,140,146,298,340,608,897],0x1baa29cb83c74369745825435637c9825a6718b8906c79ababc,0x4365963421870⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,41,82,156,480],0x5c1ba972a823874c266845a6043714630530524790971ca388730b5911cb26,0xed96837054120ed96873504210f195876430210f095847362010f095874632100d289157463020d289175643200ea89715406320e689716450230ef89714653200ea89751046230e689761540320ef89741563020ee89765143200ee89756413020a893876154200a89386751402⟩) (.leaf ⟨[7,25,42,82,140,193,276,289,612,898],0x9baa19c285c71465235435478c46357c7828b167086b9aa99abc,0x46a958476132046a9857416320⟩)) (.leaf ⟨[13,19,38,74,184,385,609,788],0xba4c9128347b236459b5ca54c673ab7829b56187c89067a89abc,0x387793865420137c9854673021⟩)) (.node (.leaf ⟨[22,25,35,69,202,300,385],0xc14ba9316895277b56423b54c823456a9a6c348a2b5971b6780c789abc,0x27d948276513027c948761523027b938765421027d984726531027c984671532027b983675412027a9874365210279987361524027997863154202719583716240271985731642026a9873416520⟩) (.leaf ⟨[11,28,49,69,134,290,464,616],0xba1c994822374ab639567243673a945276c86157958067b8cba9abc,0x41b9587643021405869745321041c89675432104037986514302⟩))) (.node (.node (.leaf ⟨[19,41,74,116,133,774],0xcba019a7818752256b9a465cb9594ac670361426b25831029208544c0cab,0x1f989427653101f389571643201e88947615320201894756132016e698175432016f79865214301f998427653101f398571643201e89847615320201984756132016e968175432016f97865214301e298472653011fd9857621430⟩) (.leaf ⟨[11,22,81,98,133,184,268,801],0x4ba029a189b743c06b95175394126c3a2762319581702830c48a37c9,0x40498637452103e389576432013db897365142040389736450213fc97638452103ba9658743201⟩)) (.node (.leaf ⟨[11,28,102,161,321,530,900],0x8bac79498647a16292c5a6304ba51153478b99625b12c72089156cb0ca,0x344479386052134449783605212fd83972065412df94873605212fd89327065412df9843760521⟩) (.leaf ⟨[13,22,67,120,138,161,273,546,836],0xba2b9c381273a3c648456a546c463ab7829a571969085c7b89abc,0x4587938625401⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,102,424,720],0x1baa7903852b745698650924c15931a0c02619b7412b066804231b8435c,0x7b349782605107b439876250108364987523100822987165430078398765104208292817563400789386715402⟩) (.leaf ⟨[37,50,70,73,138,145,259,284,736],0xcba019ab8c5274136574562543c9634a4925b87166807879acbabc,0x0⟩)) (.leaf ⟨[7,81,161,266,452,524,562],0x8ba759a18290714b680257a6c408173a0495321a36129c40a9bb6c5618,0x36c439876521037998576413203799875461320⟩)) (.node (.leaf ⟨[13,19,97,134,216,298,788],0xba1c93284b73c7465b23546854ca83b9728b6918c560798679aabc,0x249894736521025b693784512025079638452012599628754310⟩) (.leaf ⟨[38,49,67,92,133,265,522,912],0x6ba7b9a28807c3614b41529373c4593400724c2416a715085c7689ab,0x421698327541041e948327561041a98532764103d99748261530⟩))) (.node (.node (.leaf ⟨[7,25,170,212,289,578],0x5baab9c9851874382612c51037402874320a93276a80614a4106293759bc,0x1cf43296875101cc43987156201c943987516201ca43985671201a639287654101c5498731562017d498736512017a49876531201bf948375162017193876254011739487653120⟩) (.leaf ⟨[22,25,67,133,289,394,546,588],0xbac29948a13754b65c2654735467a98ac39572ba89168078b6c9abc,0x3d553987264103cb59487263103c794837265103de98432765103b898537264103d998573264103da9784326510⟩)) (.node (.leaf ⟨[13,26,35,81,198,385,804],0x4ba519a380c7a156c43654b824365c283456a99b2a7916c67087b89abc,0x32e98367154203199738651420328987265143031d93728615402bd98472165302a497482615303139874261530⟩) (.leaf ⟨[13,22,49,74,228,290,385,577,664],0xbac291483ac74b6523543947c8539b7825a56178670968bc9aabc,0x450629875413044d9382517640⟩)))) (.node (.node (.node (.node (.leaf ⟨[21,41,142,306,449,578],0xcba019128b2478486a354c73745ba5637c9895267b86b1790a8c59abc,0x122429758063112242978560311224927065831122492760853111b498715603211b498751063211698721560431169872510643⟩) (.leaf ⟨[25,35,52,69,74,146,268,385,518,680,848],0xbaa29c381c7246b3659c5b469345268716780678cab9a9abc,0x0⟩)) (.leaf ⟨[11,21,76,82,166,312,385,545],0x1ba4292487c5789061527853834605730139251a61306b08c3abc472,0x39a86917325403987598624130398759864231039a896175432039879586132403987958631420⟩)) (.node (.leaf ⟨[22,37,67,145,170,265,588],0xcba7b9398153702476ab92534c6142537843a0826c2014c150657689ab,0x2dc96187543202db95871642302da95687143202d994867532102ba89673152402d397328654102cd96287541302aa96831754202c296738154202bd967831524028e9874316520⟩) (.leaf ⟨[38,56,67,133,273,394,521,596],0xcba109518a4b7c32645235476a9648a53c892b67816a6709789cabbc,0x42a439815276042c382917546042c839215764042a8934176520⟩))) (.node (.node (.leaf ⟨[13,49,70,154,259,736],0x2ba569ab83497635629154074a19843107618205a7c70123630b18ccb429,0x2128397526410222839765241022163958741201ba59867240311fe943687512020e948362751021d94837625102189487361520220948736512021f9487635120⟩) (.leaf ⟨[7,41,82,138,292,401,540,577],0x1ba42924856573c06723856149340a73055920376103a8b01cab9b24,0x3ac43978652013ad69581734203e3498726530140d859376142040f89631745203cc8943765021⟩)) (.node (.leaf ⟨[22,25,67,161,204,292,778],0x3bac79908ab734716bc42513894236575c3b0625251081804576a8c9ab,0x320894760532134589721654302b4798360542135169782054312ae698754312030295287064312ac958270643134d9873106542⟩) (.leaf ⟨[19,28,37,42,70,137,321,624,898],0xba1c92583279365845cb58469a6347c47259c6b17906a7b889abc,0x0⟩)))))

private def subTree_15 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[14,51,197,777],0xba3b9c981472381645625a4c7234865c4836b9a7625b895716a899c07abc,0x306958274310030695872431002f59387642010306985274310030698572431002f598376420102f597638402102f59768340210309658274310030965872431002f95387642010309685274310030968572431002f958376420102f957638402102f957683402102f765938042102f765983042102f769538042102f7695830421⟩) (.leaf ⟨[19,37,74,84,140,265,432,546,705],0xcba019328cab72365465c674b943678852765817697908a9acabbc,0x4508697452031460598671043245f9487653102⟩)) (.leaf ⟨[19,28,42,69,161,456,774],0x9bac89658267a8267a750915042a1961b340128c741bc3c0619304b278,0x337795860432134089731654202d7798460532136669782045312cf698754132034e96782045313629873105642⟩)) (.node (.leaf ⟨[11,21,38,225,338,396,568],0xba1c9428b2374346a7b5c564ca53b9725c8916b6807a8679abc,0x237759864321023779584632012377985436021⟩) (.leaf ⟨[13,88,98,131,180,273,518,808],0xcba019a283475c2364589b5854c6839762b949167a5706a8789abcbc,0x4145932876401407398176452041095328467013c38491765032⟩))) (.node (.node (.leaf ⟨[7,41,81,154,228,769],0x9ba3595486170bab67920517724c6b0736c8482a10bc61ba088c032c9147,0x153398245176015339827564101533984215760153398726541015339856271401533986572140153938245176015393827564101539384215760153938726541015393856271401539386572140⟩) (.leaf ⟨[21,26,38,41,67,332,432,641],0xbaa191c82327946357354c8945a283ca4b28956179c670ab6789abc,0x3bd76984532013bb79841635203bb7984615320⟩)) (.node (.leaf ⟨[13,19,42,97,148,326,897],0x6ba159a98317c86ab805b799b4027a243760514c2367218a570c051c68,0x28289746153202d2798456123030b79862154302d079862541302c4798652143030195872164302a595786214302c798536712402bb9875621430⟩) (.leaf ⟨[7,25,164,208,290,328,609,650,788],0xbacb92c81275436345a546873c9625a581b97906a7689acbbc,0x4359218764530⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,22,69,177,808],0x9bac09a18047ac13654b365782463c27358a782456c94517689a6b087b9abc,0xf579628541300ee59487360210aa69587432010f469837152400f369837542010f597628541300ee95487360210aa96587432010f496837152400f396837542010e498537614200f298637542010de98476510320ca98732654010e39874620531⟩) (.leaf ⟨[7,41,81,138,196,274,292,536,610,897],0xcbaab9218127456c345c734596835756278997189068cabbaabc,0x46c928175064346c9827105643⟩)) (.leaf ⟨[19,38,69,137,240,266,540,801],0xba1c9218327a5546bc485a34b6537c7629c97156889078a9babc,0x3876829754301386689375420137e9538764120⟩)) (.node (.leaf ⟨[11,21,97,166,216,274,524],0x9ba7b9c28a53710a5623085462c4374631c812476718c140c560b89ba2,0x280765982341027f679582143027f769854321027e659872341027a69587321402746983752401274698730425127a965872341027496837250412749687340521⟩) (.leaf ⟨[11,28,37,70,145,424,624,770],0xba129ac8347a236489b575438935a48275c67158a56087bbc699abc,0x3dc695874302141d9584763210⟩))) (.node (.node (.leaf ⟨[7,25,97,140,178,834],0x5bac29768037a54c612857a87430261302941024c8963418a90148bcb357,0x1ae591876432020279862514301e769852741301f259687241301ae951876432020297862514301e796852741301f295687241301e39873625041⟩) (.leaf ⟨[21,26,38,67,137,289,588,898],0x1ba429248c57a0634785312834152b097364692135613c050c9b8ba7,0x40368973254103e195837264103e598532746103bb98637254103f698673254103ee9784326510⟩)) (.node (.leaf ⟨[28,35,73,198,385,530,804],0xcbaa19428047c3965c835b41543689263458a9b2781695706a87b9abcc,0x345382796054133083729065412de93876514022ef78392065412e098372615402f87983216540⟩) (.leaf ⟨[11,22,69,120,145,162,289,524,834],0x1ba429248c5701a068785183450973646925305613c063a92bc178,0x45297386524104599638745120⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[21,41,195,270,562],0x1ba4292486c5703a0631785012834765973528069218735613c075cb46a,0x87872965431008787926543100867598634210085794836152008579486351200857984361520085798463512008597481536200859748516320085978415362008597845163200849867245130084986742153008498762451300849876421530⟩) (.leaf ⟨[13,22,49,74,131,228,321,546,792],0xcba109218a27bc436534598645c9536b5926a781667087cb89aabc,0x0⟩)) (.leaf ⟨[19,37,193,266,404,524,610],0x6ba4b95381c870a06c825b495482301324671725391502405787c6a9ab,0x36d2189765430378794628135037897648215303757689321540⟩)) (.node (.leaf ⟨[14,19,41,69,180,450,792],0xba1c99283b742365645bc7a94c8539b462ab7816957086c7a89abc,0x25d895764321025379843621502446987452301⟩) (.leaf ⟨[13,38,49,67,344,385,522,660],0x8ba5296081cb7a9641715623c23445328342950713461c078c5789ab,0x41f6598174320422689327541041d98632754103da9857261430⟩))) (.node (.node (.leaf ⟨[21,41,142,240,259,578],0x6baa799b815374c7962405232143a82365473c286570516c14056cb789ab,0x1ce43298765101cb43982756101cb43987265101c843985726101c843987562101ac3928765410180498726513018049876215301be94835726101be948375621017494873652101749487632510⟩) (.leaf ⟨[14,19,73,133,289,340,546,664],0xbac2919843b7a546bc235489c46763b9a526b87156968078a7c9abc,0x3c694287653013df98652743103b79843765210⟩)) (.node (.leaf ⟨[7,25,50,193,292,330,652],0xcba309738a597c1b68015247864b12aa83c452c0671cb9205ba1063378,0x32974986153202887398654210330978416532031b897461532032f698715432031e94387065212a59874615032⟩) (.leaf ⟨[11,21,97,178,204,262,385,552,592],0xba129cb834c7a3465235485475639a9726c6817b7908cb6a89abc,0x43b9386721540⟩)))) (.node (.node (.node (.node (.leaf ⟨[21,42,201,326,432,515],0x7ba849628a0973c861a05293c45a4130971b26c8a261a8530c7bb02c9,0x1274398572601127493875621012648932756011264983726510125489736510212549876315201244987653120⟩) (.leaf ⟨[7,41,81,148,162,200,268,304,322,538,612,897],0xcbaab9018427536245354763682971890678bcacababc,0x0⟩)) (.leaf ⟨[21,26,38,41,204,368,386,577],0x3ba7b99682a873c764150b50489623c40c24125164140567ac3589ab,0x3998697430512399869734501239989670543123998967503412⟩)) (.node (.leaf ⟨[13,35,74,116,134,273,664],0xcba809018512742b63c5a3546c38469378752ab47169c560798ba89abc,0x2e096847523012df96872543102de95687430212dd95876432012ba79846523102c897548632012d497582643012ce968745032128e9853764210⟩) (.leaf ⟨[21,26,38,41,67,204,385,816],0xba1c93182374926344b58c5849aa638c892b675169c670a7b589abc,0x42d9867543210⟩))) (.node (.node (.leaf ⟨[13,49,70,232,259,658],0x1ba869c9840376476a57c512a5401523018902b3a4638109240c832bbc97,0x21e839276541021b8397256410225839765241022463958741201bd49816753201bb5986274031200943687512020f9483627510220948627503120b94876315202239487635120⟩) (.leaf ⟨[13,22,97,145,266,420,568,578],0x7ba319cb878c7210695a2526457643ac982ba051b7430ca648029bc5,0x3ae54987623103ff94817065233e09841760532⟩)) (.node (.leaf ⟨[19,37,42,73,134,284,720],0x6ba0894983cb705067a457123234975329172a99c1b2a32065a1c340b7,0x354987605432132887695423013288796543210353975806431231d9738654210353978506342131d9783652401⟩) (.leaf ⟨[7,41,52,76,81,138,274,610,897],0xba1c92183274b6c56459c7345987345c56287b981a9067ba89abc,0x4637986510432⟩)))))

private def subTree_16 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[7,57,202,788],0xcba049208397b47162512539c48345c6738c4826b795617b89a506789aabc,0x33594817632003249287653100335984176320032498276531003149872653010339548176320032942876531003395841763200329482765310031948726530103187492560310318794256031⟩) (.leaf ⟨[11,44,50,84,194,261,408,641,864],0xbacb91c8a27396435c26435436a8524678156967059b789abcabc,0x4623987564102⟩)) (.leaf ⟨[19,37,73,134,266,624,897],0xba7c92181279b6c4a754c534ab45329673624759c68157989068baabc,0x350498657213030c94836751202bf947863521030c98463715202bf97468325103639876543210⟩)) (.node (.leaf ⟨[11,21,38,210,332,568,897],0xba1c9928437246b3b546c754ca63b8926c5817b67089a879abc,0x2389876354210⟩) (.leaf ⟨[88,97,140,146,259,308,517,554],0xbac19128689734236475a45c354b763a4c286b1975706898a9cabbc,0x3b032098675413d83290867541409391085467240993108457623c19872654103⟩))) (.node (.node (.leaf ⟨[7,41,81,154,228,770],0xba1c9a28347ac2b6539352476435c85376c49267ba6817a570896b89abc,0x1573928765410155498265173015549862157301544985736120154498756312015793287654101559482651730155948621573015494857361201549487563120⟩) (.leaf ⟨[11,21,44,50,70,353,408,641],0x3baa69c4816b7156389750a8942a2135c0c2ba9701865480c024c819,0x3be76985340213be76985432013bc79864152303bc7986451320⟩)) (.node (.leaf ⟨[7,42,52,73,145,396,834],0xcbaa192b8347c4965035248c1243587635c8526b681a957086979baabc,0x2f589571643202c3698715432030c79865204312a495871643202e99863172540⟩) (.leaf ⟨[11,21,164,200,290,336,609,658,780],0xba3192381574546825984147306692176130cb01352a0b8c79,0x438921874563043894726831054389746210835⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,22,69,417,568],0x9ba1b9ac82017c326549235786435c78356b542768c945167a8967089ababc,0xf875928641300ef54987360210ab65987432010f879528641300ef59487360210ab69587432010f769837542010f696837152400e595837614200f395827643010d684976510320f698637152400e598537614200f398527643010d689476510320cc9873265401⟩) (.leaf ⟨[19,42,70,140,161,280,321,517,624,898],0xbac291582b79c65435c38497435856279b8916709678baacabc,0x46d9376285041⟩)) (.leaf ⟨[19,38,69,120,137,266,660,801],0x1ba429248c57030615278519341873559260a610386b03ac9b742,0x386789265430137d96548723103849832765401⟩)) (.node (.leaf ⟨[19,38,74,156,225,261,521],0x5ba6891487267403b61a80523a74359b9c36a032c8c91ab3720b9c1068,0x2846549873210283569487231028365984732102826598724310281549876320127b594786230126c69847235102725984763120274698742351027b9548763201274968472531026c96874253102729587461320⟩) (.leaf ⟨[22,35,69,137,240,266,524,785],0xcba10905821784326cb435acab46435787629589715688907ba9cabc,0x3f358497632013d958947632013f385479630213d98597463021⟩))) (.node (.node (.leaf ⟨[19,41,74,133,294,596],0xcba409ab821973c0164532564c23456a7435689872c6817b560879b9aabc,0x1fb97386542101c087964513201b476985432101f6795816432020389475613201ea79386542011f898427653101ed9748625310202984756132016e958276431016f96875314201f198631754201e598673254101ff8957621430⟩) (.leaf ⟨[19,28,41,69,134,290,586,897],0xba2c9a48937456cb125347364758a95739c68257c7918b068ba9abc,0x3db689732541040159873640213e296847253103a598643752103bc98547263013f798673254103ef9875426310⟩)) (.node (.leaf ⟨[21,41,70,138,344,420,515],0x9ba3c9a78b8b74c861370524514a03423603257241597160c57869caab,0x30a69548732013486958743210348698547231030a6987543210309498675103227398327654102739876325401⟩) (.leaf ⟨[13,22,67,138,161,273,356,546,600],0xba2b9c38a127344c65945a54c6763ba5926a871668078c79b9abc,0x45a78294635104597938654201⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[26,100,135,297,593],0x6bac49a283507b4916c30856923451c4c37a0192a70887106437b081cbb,0x889837654210087649538702108764987532010876945082371087694825073108539871654020853986571042087964052837108796428057310859381756402085938561704208598314507620858934105762⟩) (.leaf ⟨[19,37,73,134,184,266,340,524,610,897],0xcba2191284375b6c345ca54b76368297189068c7b9aabc,0x0⟩)) (.leaf ⟨[21,26,38,41,67,204,816],0xba1c9218a2746936b43b58c8549a483ac6928b76159c5706ab7589abc,0x36f897645320136f897654321036f987645320136f9876543210⟩)) (.node (.leaf ⟨[11,37,81,134,306,332,664],0x1ba42924866570c0651385024934a73159210761388b0713cba4269,0x25e8497653210256897326514024f697285430125a94287653102459854276130⟩) (.leaf ⟨[13,70,97,138,180,273,530,808],0x9ba019c08127b428645c3c5a3476b3984628a751685706897cb9aabc,0x40959408763123ae392876451042095408763123db9872610543⟩))) (.node (.node (.leaf ⟨[7,41,81,284,480,642],0x7ba469c5819c7a06369525b4823023c5b31206c823195768140568a479ab,0x1b5219876543019d49826517301c6498275613019d49862157301c6498726513017298736524011729876325401⟩) (.leaf ⟨[7,44,49,137,282,321,578,660],0xba1b9498c2175326473546c89c45a536c572a9861b968078ab79abc,0x3d664981752303c896381724503dc98321745603b89847265310⟩)) (.node (.leaf ⟨[25,50,69,131,292,330,652],0xcba019a085427b146ac23546735476987b3a692a861c758067989cabbc,0x32a839760542128981976543202fd978216534031a8972615340331697815432031494287065312ea98321765402a69832716540⟩) (.leaf ⟨[13,22,42,81,161,356,408,704,770],0x1baa29cb823754636549543c8935b7826a4c1586708597c69baabc,0x4402987106534⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,112,166,330,401,515],0xba1b9c582a17c24635725468345463789b582679a9c17670ba89abcc,0x12943981576201284398765120129493185672012849378615201264981675032126489617053212748967105321274987615032⟩) (.leaf ⟨[13,22,49,74,162,193,296,336,388,515,612,664],0xbaac9218512734646573485398259176709678acbbcaabc,0x0⟩)) (.leaf ⟨[13,22,49,74,162,193,356,408],0xca0ba91bc84217342623459534c7953b8762a6871556807969bcaabc,0x39e987563420139e987654321039d981675403239d986140753239d987516043239c987654321039b9876543210⟩)) (.node (.leaf ⟨[14,21,35,73,338,420,641],0x5ba019cb8aa472c6b53254893456c473658ba8627a6918b7806c979abc,0x2dd54968713202d569831754202cf59827641302c969874352102c359863714202be59867312402b7985673124028f9876431520⟩) (.leaf ⟨[21,26,38,41,193,322,432,588],0xcba0191284237a3468b5c79845aa537c792b5471695607a886cb9abc,0x42a978654321042a987645320142d7986543210⟩))) (.node (.node (.leaf ⟨[7,25,194,332,432,545],0x1ba8c9328a4b76c563745053407a8320b09258369014bc862704381912ca,0x204327659840121c392865174021e4928576130214398261574020c4987625130224397862540122139876524011b89876352401⟩) (.leaf ⟨[11,21,97,134,306,328,556,656],0x9baa39cb8050737164a4c5b28436234c3524c061c8140568685799ab,0x3af42987615303d749827536013eb9218756430⟩)) (.node (.leaf ⟨[19,37,42,73,134,340,664],0xbaac99b82317c23645125348c654974358726c48176b56087aba99abc,0x357987605432132b786954230132b879654321035679850634213187983652401356975806431231897386542103559865074321⟩) (.leaf ⟨[11,22,81,98,140,161,261,312,960],0x7ba4891585c781690576243ac63520b214a3412aba90b0bc19c587,0x4589847265130⟩)))))

private def subTree_17 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[11,21,102,184],0x5c8a61ba9839a07103c6403b457c094a97453b41672bc84231cb6b72058c193a,0x3d875962143003d879564321003c769805432103b768950324103b768953042103b769852403103b769854230103a7698543210039896574321003879486250310387948652301037795862143003879846032510387984630521037798564321003669871543200356987513402035698753104203998657432100389748625031038974865230103797586214300389784603251038978463052103797856432100369687154320035968751340203596875310420349864752310⟩) (.leaf ⟨[7,25,97,138,164,274,324,720,808],0x1ba329ab82374946c9585477c384825a95617b86708596c79baabc,0x43c9218675430⟩)) (.leaf ⟨[19,37,70,137,266,660,864],0xba1b9a189c73246532547346ba46357896729c851769580679c8baabc,0x2be983726540136597648325013669768432510⟩)) (.node (.leaf ⟨[7,41,82,332,401,564,650],0xba4295b8c1c73467523564ca54783c962b8917a670a8689abbc,0x237498276531023794872563012399871365420⟩) (.leaf ⟨[22,35,69,120,137,266,420,529],0xcba0192b84127a436bc5345ca547b78368925b561798670986ac9abc,0x418869374521040689547632104177928634510416798364521040169875421303a09832765401⟩))) (.node (.node (.leaf ⟨[13,54,81,161,202,770],0xcba019908657421b65372534c83475c273b6a948267a9a915608b7c89abc,0x156492561873015649286751301564952168730156498276513015649672815301564976821530156942561873015694286751301569452168730156948276513015694672815301569476821530⟩) (.leaf ⟨[7,41,50,74,81,284,480,644],0x4ba7096281c172968985c17428853b0ac20b5b1472360ac56a9bc018,0x3bf87956432013bf8796543210⟩)) (.node (.leaf ⟨[22,25,35,100,200,389,778],0xcba409ab8017a326541356c4294356a885397628a581b9670c879cbabc,0x2f78946075321286895760324130d79816032452fa79815624302c6798610542330296817032542a696871054322bc9827106543⟩) (.leaf ⟨[37,50,70,73,138,145,284,736,771],0xbacb9ac81274436534566543c7635a5726b981890789acbabc,0x0⟩)))) (.node (.node (.node (.node (.leaf ⟨[14,52,67,153,801],0x1ba289c58037a132674b6459a9b46754635ac7a720968701c248a8c01b29cb,0xd579528643100ac79586430210d259487632010d369827053410cd69847503210fa59837640210d049876153020d597528643100ac97586430210d295487632010d396827053410cd96847503210fa95837640210d094876153020d498520673410f998537640210ce98471653020cb9873160452⟩) (.leaf ⟨[19,28,37,70,162,193,265,368,522,900],0xba1293b8457ac6493565948a24365c8627816670bca798b9abc,0x0⟩)) (.leaf ⟨[11,21,38,97,152,338,588,928],0x4ba169328257016bab58347978391c027997124690c5105c626ba,0x0⟩)) (.node (.leaf ⟨[7,49,73,170,212,274,524],0xcba10901822b7ac3264576534c93468536c4927a6817b570896ba89abc,0x287765984321028667928541302867698245310285659873421027d6957843120276798236145026c698375420127d9658734210276978321654026c9687345021⟩) (.leaf ⟨[25,35,69,134,266,432,532,616],0x2ba1399c8acb74306b9745a84506355127c965102787025a8b0484bc,0x3df54987632103fb49387562103da9874615302⟩))) (.node (.node (.leaf ⟨[7,25,97,140,306,706],0xba1c9a1856b7c786b425a8834b5956382abc4279530971c350649061c78,0x20498576413201fa98576431201b5869754321020379862514301eb69852741301f559687241301b1951786432020197826514301eb95726840311e49873625041⟩) (.leaf ⟨[11,22,49,69,140,290,600,897],0x6baa397c85873261c405b97c549b1932804273c2716349b040a6518c,0x40269873450213fd98763452103bb9865743201⟩)) (.node (.leaf ⟨[21,42,100,152,329,390,515],0x8ba1090586637a516389b54ac7c489b6c73b39276a219326091cb4108a,0x3276598072314327658970324134989157630423396938072415339698370425134869781032542e64978651032312967810325427498271643502749872613405⟩) (.leaf ⟨[11,28,69,145,162,289,338,518,616],0x4ba0191c8a327547b6c235864ca9536a57296ca91680b4857b9abc,0x45b872965431045296387514204589638754120⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,102,417,600],0x6ba8b9a98190723c6b447532143505234ac73245c60415786180c5769ab,0x8a549872603108a549876230108a594872603108a59487623010899587624301089958764203108998576243010899857642031⟩) (.leaf ⟨[7,49,82,100,137,266,404,524,674,833],0x4ba32920815773649853a145893210672561cb01a4b760c29,0x0⟩)) (.leaf ⟨[13,22,35,81,138,228,792],0xcba519958387aba96b2865201742302371432016014732b07346c559a8,0x3738947653210373897463520137398476532103739874635201⟩)) (.node (.leaf ⟨[11,37,81,134,306,456,540],0xba329418c26747560a95b841b4c6c31872b35418c980653590aacb,0x25e7598643210247894726513025d693875421025579841562302506972854301⟩) (.leaf ⟨[38,49,67,133,216,265,522,788],0x3ba789c18a47b6206ab86519249c4193045298571396620502a5187a,0x41b694817532042369832754103dc95481763203e7932876541041c9483275610⟩))) (.node (.node (.leaf ⟨[21,41,70,138,306,449],0x705ba96428a2b78c4690158713c46259837a0413259cb26a1c87053bc02a,0x1b693675804211b6937685402119e98170645321d198176054321c598357640121d1987106453219e98716054321c598536704121c598763540211c598675304211d0987564103219998765432101a0948675103214d982716504314d9872610543⟩) (.leaf ⟨[19,28,69,134,290,393,545,586],0xba419328c147b2369c7653467435a895c3a85267ca819b0786b9abc,0x3c154987263103a643987650213cc59487263013cc95847263103a789543762103b998547263103db97584263013db7985426310⟩)) (.node (.leaf ⟨[13,26,35,81,356,385,646],0x5baab990828172460b3258a684ca9016375094c921071b873013c75928,0x331938671542031f937865142032b978265143032f9876315420315987635142031897328615402c298472165302a79748261530⟩) (.leaf ⟨[11,22,69,120,140,162,273,545,834],0x1ba429248c5710a068785683452973656920135613b063a74b14a2,0x44d79486253104469587346021⟩)))) (.node (.node (.node (.node (.leaf ⟨[21,26,35,201,326,556],0xba2c991831274a456b3b546c734568a9573ca62b8916c6807b879abc,0x128876954321012e659870431211e769854321012e695870342111e796854230112d698570432111c976805432112c965870432112b869730541212b896730452112a9876305421⟩) (.leaf ⟨[7,25,42,76,148,161,194,274,292,321,624,904],0x9baab9018c274362453547c38625581767086cab9b9a9abc,0x0⟩)) (.leaf ⟨[13,22,42,67,145,228,289,344],0x483ba921b81c07a50a602659bc4ac653b6872535216479407c92b80a,0x3a297685432103a195874631203a096874523103a198576413203a0986754321039f987621543039b9758643210⟩)) (.node (.leaf ⟨[13,19,38,74,353,404,641],0x5ba6397c8b4b7206c9a7523c2453891342567382a504175c19086489ab,0x2de54978613202d943987652012d669847253102d059836740212ca69874253102bf59874613202c459678314202b898574613202909876532410⟩) (.leaf ⟨[21,26,38,41,193,332,688,770],0x5ba749298917acb6a0c5b8a04696238c3826b87103160534c3029abc,0x0⟩))) (.node (.node (.leaf ⟨[7,74,148,281,480,545],0x7ba869538b3b75026764515409a9134204921a837201348c7a804321c65b,0x1f742698570311f742968753011db391786054222549267853011db39718064522254962758031222498672530122249687520311b998762154031b99867251043⟩) (.leaf ⟨[7,97,140,146,265,308,554,592],0xba219c5841275643678a45c3b49c3577826a671b9560798c89aabbc,0x3b075098632413ec291876543041093108754623d49382765401⟩)) (.node (.leaf ⟨[35,44,74,81,133,278,664],0xba149718535799b60c127563086c4aa8325923ac21a6460ca9b08241b,0x329987065342133a987605432132d98765432103597982164530303798165403231e98317654202d4984706532135897821645302cd97865413203559842076531⟩) (.leaf ⟨[11,22,81,98,140,161,261,568,960],0x8ba2493180b75c6c057a2469673c819263a73154c950cabb15978a,0x0⟩)))))

private def subTree_18 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[14,19,101,393],0x5a4ba9931816372b860c6805c971546ba247c39b8c0b2a890971b25a826051c6,0x4475948632100447598463210043647982351004254987630210416479852301044795486321004479584632100436749823510042594876302104167498523010436984725310042587496032104169847532010436987425310042587946032104169874532010405769830421040598763402103f9685724310036958376420103f9687524310036958736420103e958763402103f9865724310036985376420103f9867524310036985736420103e985763402103e976583042103e9768530421⟩) (.leaf ⟨[13,19,42,97,148,324,386,712,816],0x1bac29938297a464c5b364c5b369672488516797805a678cba9abc,0x45a9658734012⟩)) (.leaf ⟨[11,37,81,146,268,582,928],0x5baa89698917cb61430597346b8843cb7600c2894217b260bc323aca19,0x35a579682043133b97438605212c097843615203649786320541⟩)) (.node (.leaf ⟨[19,37,73,198,298,540,897],0x5ba1c90184273467523548c76495ba9b3c672ca81b8906879abc,0x2376892174350237869271453023789672154302387893216540⟩) (.leaf ⟨[21,42,67,137,228,262,344,560],0x4ba029c7836c78b1b64205a5149a83b96257831a02390c5670431798,0x41996587432104188497635210418894736250140d78965410323a193871564203a19837514602⟩))) (.node (.node (.leaf ⟨[21,26,38,41,195,332],0xc10ba901284537a2b4632b546c735469a8a863c9682b5971c67a0b789abc,0x15e976854321015d869705213415d869750214315c869745210315c869754213015d896705342115d896750432115c896745032115c896754302115b798506342115b798560432115a798610543214c976805342114c9768504321159968710325415998671054321589876105432⟩) (.leaf ⟨[11,21,44,50,70,193,408,801],0x4ba019cb82374126356c584384ac9538b76259c5716ab89076a89abc,0x394896753402139489675432013c089746152303c08974651320⟩)) (.node (.leaf ⟨[11,22,44,81,161,450,773],0x5ba0b93c8a17c4265135647284365c743856b99628c671a889079baabc,0x28389376154202d679385614202fa89721654302eb798365142030c89762154302d069782543012bf798652143030395872163402a895876214302c19847621530⟩) (.leaf ⟨[21,26,38,41,131,204,321,432,578],0x5ba2191285cb734363c5489847aa438c892b77619670ac6b589abc,0x43997863425104399786435210⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,58,73,145,804],0x7ba8694b8a5701c0632b2c53491423752346c3924568031c5681405c6789ab,0xfb79218436500ee69287315400d869287453100ee69827135400d869827543100fb97218436500ee96287315400d896287453100ee96827135400d896827543100f998321547600f798327651400f298327654100de98376521400de9873625140⟩) (.leaf ⟨[7,41,50,74,140,193,273,356,532,898],0xba1293c8457a46c9354c2843576385c5928b1670a6b798a9abc,0x0⟩)) (.leaf ⟨[7,42,49,73,84,402,652,864],0x9ba019ab82c71265435835467435c872696817a56087bca9b9abc,0x0⟩)) (.node (.leaf ⟨[19,37,106,156,193,265,518],0x4baa699780307217364281534c62453075c3b152bc08156290c76589ab,0x28965298741302896592784310288659817423028865897143202776938275140277698372541026e698723541027d963718524027b952786431027d967381542027b957268413027a9678215430⟩) (.leaf ⟨[25,35,69,134,266,368,532,680],0x1ba4292485c5739061478583405732392014a610326c03126ca9b74b,0x3df639875421041f49837652013dc9438765210⟩))) (.node (.node (.leaf ⟨[13,49,90,196,259,674],0x8baa796085297145609965313248757c314600123b4653171406bcc28ba9,0x1fc83917654201ec83975164201f7849765132020453987641201b449817653201c069875241301e994286175301f495287614301ee94821675301e6958726143020094782650311fe9487625031⟩) (.leaf ⟨[7,42,49,73,146,324,540,897],0x6baab9c581374067a8950a419841554360072862c13093102c3687b4,0x40479831546203cf69827543013f898731546203bc9857346021⟩)) (.node (.leaf ⟨[26,44,49,67,133,456,774],0xbacb93c891744965135246c82435b7783665289a61895708697acbabc,0x2f47938164250348892761543034889721653402f4798361452028169875413202e198371645022e19873614052⟩) (.leaf ⟨[13,26,70,131,180,273,352,545,712],0x1baa292583c3743b69457c4698639a4927b581c6767085bca89abc,0x45b629875413045a4298735601⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,225,294,600],0x3ba159218a4278bc967ac5487463b583492062b5a17012685640350319a,0x8c765984321008b639875421008a693872514008a693875241008a963781425008a963784152008998376245100899837642150⟩) (.leaf ⟨[19,37,70,112,137,266,404,524,674,833],0xcba2191285373b6c645ca54b46357878297189078c6ba9abc,0x0⟩)) (.leaf ⟨[13,22,35,81,138,312,708],0xba1299c8b317274634b5c682345ca536b8624968175c57086ba799abc,0x3768769534201376879654321037397586423103739785624301⟩)) (.node (.leaf ⟨[11,21,97,134,300,712,786],0x7baa09658037a8b673c58b924c31c93814279261c9510c29b108a67,0x25b94287653102469857426130⟩) (.leaf ⟨[13,22,42,49,67,385,664,836],0x8ba0c91084179265345bc672346c6937b7529857169ca607a8b89abc,0x42498741356203ee9867254130⟩))) (.node (.node (.leaf ⟨[25,42,116,133,262,579],0x8ba719208c13745456aba95642c24b9606387c95b2a43710a6401c2690b5,0x1d5643987502118164982751031d165987241301bf74985603121d1695827410318169487251301bf794865032115049876510321d495438762101d394582760131d395487260311d295487603211a5958467031217694871653201a598547603211769847615302⟩) (.leaf ⟨[11,22,69,140,290,401,545,600],0x4bac797c85937239615085c712498130a50269ba518bc6b0b1a24879,0x3b543987650213ca58497632013e089653742103b89854763201⟩)) (.node (.leaf ⟨[25,50,67,133,292,456,526],0xcba419a28b047a356c17538423475686b3a9627a7916c58067989cbabc,0x32c749860532128973896541202fd793816524032079286153403307983165420317798361542032e69871543202a89873615042⟩) (.leaf ⟨[14,25,37,131,212,274,352,577,680],0xbaa191284c3759b6245364c95839a7925b67185b8c0667ca89abc,0x4416398475120⟩)))) (.node (.node (.node (.leaf ⟨[13,19,42,225,326,660],0xcba0b93182537ba46c1253476458c453768b9982b8916c6708aa79abc,0x12776981543021326598470321123659874321013169845703211309648570321119968731540212f958763042112b9874620531⟩) (.leaf ⟨[28,41,50,69,134,330,401,515],0x3ba7b9c98a907152643815234ca74386435c152647061280c57899ab,0x3a776982543103a6659873402139679438562103a579582463013a469487523103a579852643103a469847253013a3698735402139f968735402139d9864375210⟩)) (.node (.leaf ⟨[13,19,42,70,308,456,641],0xcba019908449712632b5c3483456c68379a52b876185c570689ab79abc,0x2da54987632012cb69854732012d769857243012d1598764032128f9875364210⟩) (.leaf ⟨[37,50,70,73,138,145,284,736],0xcba209ab8c4173946539541243c7634a6725b8517658067989acbabc,0x42b987563420142b987654321042e893426751042e9876543210⟩))) (.node (.node (.leaf ⟨[14,19,37,73,226,912],0xcba23939846794617825ab614ac0734629b582c19b07b184a50b2850c39a,0x21f798256413021f798526143021f978256413021f978526143021598746251302159876421530⟩) (.leaf ⟨[14,21,41,67,112,386,676,792],0xbac392c8a471264359b5439465639b6729a85167a78056c78bc9abc,0x40c968274503140c9862470531⟩)) (.node (.leaf ⟨[11,21,38,82,204,385,808],0x3ba1090482c75ab6c371534824356c973a6927c48167b560879ba89abc,0x35a87469153203197938654201328687395421035898574163203139873265410⟩) (.leaf ⟨[19,37,70,104,138,148,265,705,816],0x1bac292b86c753469865aa34b953465726c848156979078a9bcabc,0x4588965471032⟩)))))

private def subTree_19 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[19,37,201,270],0x4acba92b1830b7c934650125347123465898763cb78526ca56718ba698079abc,0x4d841976532004d849176532004c749816523004c749861532004b739865421004a793816524004a79386154200497928564130049792865431004a798316524004a798361542004979825641300497982654310048698721543004269872513400476798254310042698752143004767985241300389538176240038953871642003895831762400389583716420046958721643004598572164300359847265310035984762513004598752164300359874265310035987462513003e9876321540⟩) (.leaf ⟨[11,52,76,82,161,261,408,642,864],0xbac191c8a27246c395634b8634a48256751b69570698789ababcc,0x45c4978615320⟩)) (.leaf ⟨[7,41,81,138,276,708,802],0xcba419a280b7c53693954c154368243657c672a9861b978056978baabc,0x35d59876104322c9932876541034095827614303409857216340⟩)) (.node (.leaf ⟨[21,26,38,41,195,332,432],0x21cba9012845373b4674b5c8354aa863c9682b5971c67a0b6789abc,0x23a968734210523a968743215023a986734052123a986743502123a987605342123a9876504321⟩) (.leaf ⟨[13,22,35,74,81,184,385,804],0x1ba429248c5769063517852834515731039204a610326b07a9ba847c,0x41a986173452041698576432103ed9862754130⟩))) (.node (.node (.leaf ⟨[22,25,35,69,202,300],0x104ba93c189527a7b56423b54c823456a9a6c348a2b6971b57806c789abc,0x167987654321016687916542301658796504231164879654320116387965431201668976154320165897560432116489756430211638975643210162798436521016179846152301617896415320160987650432114e987654321015f978361524015f98763154201589873416520⟩) (.leaf ⟨[21,26,38,41,67,448,652,816],0x9baa190281472365cb564384a96c35a4629b751c695706ab78c89abc,0x0⟩)) (.node (.leaf ⟨[7,42,52,73,145,450,780],0xba1b94c8a57c3465815234c2346579836c6928b761a857086979baabc,0x2f689571643202ec798516342030d89736152402be698715432030b69785243012a79587164320⟩) (.leaf ⟨[11,22,44,49,133,216,321,418,578],0x1ba4292487c578a067856483405973516923015613b01b3924ab78,0x43b968752431043a96875423104399687543120⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,108,162,848],0x1ba839098207a532644c57a6548078324154203c7961b27caa704b65113b98,0xeb59287406310f549385760120fc49287653100aa39871654200d839875614020eb95287406310f594385760120fc94287653100aa93871654200d893875614020cf98217654300e49827615043⟩) (.leaf ⟨[14,35,69,104,137,146,273,420,532,834],0xcba01925832754b6ca45c63458563ab787298179067b6ca89abc,0x0⟩)) (.leaf ⟨[13,19,38,97,152,330,708,816],0xba1292b84379ac6845637489536b782696918c5607a8cb7a9abc,0x3889867532410⟩)) (.node (.leaf ⟨[14,19,37,193,354,404,521],0xcba019ab8c127b236a3456875438c463597ba9725b5817a6907869cabc,0x285694827513028159387642102856984725310281598367412027e69874352102739857361240273987563142026b9876341520⟩) (.leaf ⟨[13,19,42,70,161,216,276,864],0xba219128a37b53b66459c4377936b87256b48176c56087aca899abc,0x42198576430213f489675342013f09758634201⟩))) (.node (.node (.leaf ⟨[22,56,69,137,291,706],0xcbaa19428c397b536906534c174635a2534678425769a7b19680798acbbc,0x1fc76985043211cf87596304211b776958340211b269871450321ea598761432020159768410321f9961870543218a96278450311ee9681705432196967284053120295768410321879827156043⟩) (.leaf ⟨[7,73,82,140,161,273,298,564],0x7bac194b833c75205681a1054864069325a3257581469207b7a812bc,0x40693187562403eb958174263040598217635403d198276543103f094218637503ba9582764130⟩)) (.node (.leaf ⟨[19,41,52,70,200,389,778],0x3ba5497c8c9789163a02569b4a841205163b802ac451a32b0c7012b7a9,0x2fc8947062351339894760532134079810632543347981605324283798165342031e968107325431496817053242c79827165403⟩) (.leaf ⟨[14,25,37,131,212,304,321,578,680],0x1baa292384c47a3c67b5996458539a4927b57168a680c6b7c89abc,0x45c8295476130⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,50,195,340,680],0x4ba7592b809c7a106ca357b5743889357b012b38681a3c4c6084921950a,0x8c429831760508c429876315008a298761543008a298754610308a927816453008a9278451603⟩) (.leaf ⟨[22,42,49,67,133,216,265,356,524,898],0xcba0194281475b6c2354c3547b963892a8167086a7c8b9abc,0x0⟩)) (.leaf ⟨[13,19,42,70,180,385,840],0x5ba4792c89b7a836c725ca9c94b726835aa42590618323106ab040745c,0x3778947653201376687945231036f9875364210⟩)) (.node (.leaf ⟨[14,19,37,73,212,312,898],0x9ba6494582b73068b1853ac8c45c13b80327a76194570219c014b35,0x25179843621502419873564201⟩) (.leaf ⟨[7,26,41,81,100,386,652,816],0x3ba759c18687846201905b27455c3a94627102167ca9085c304ab183,0x42279826453013f89682540731⟩))) (.node (.node (.leaf ⟨[11,49,70,232,261,658],0xba819348623717562b4c5ba5b49c6735281927680cc61709804caa5931b,0x1d884927653101d784972653101d6849765231015359827643101d0798635412017c59847631201d2958372641018c938627540118d94876315201759876542130⟩) (.leaf ⟨[7,41,50,138,324,401,540,577],0xbac2993854b73146528564c73c49753ac672a9561b78890a86b9abc,0x3d7659817342039843987652013cd69581734203dd89631745203b99857364120⟩)) (.node (.leaf ⟨[13,26,35,193,326,676,784],0xcbaa09018197a4265345bc634587273456a97b2a8617c580679c89babc,0x31c3972860541321932786054131694872605312f898742065312a99874260531⟩) (.leaf ⟨[14,25,69,148,162,259,360,545,594],0xcba109218a327565b6c945734ca8936a4527b8a6167088c79b9abc,0x4418439675210448539876412044d6948751320⟩)))) (.node (.node (.node (.leaf ⟨[13,19,42,180,326,705],0xba1c93684427b8362b53c47546ac943756b8a82b5918c67098a79abc,0x126769815430211f7698524310135659847032112f697852043113496485703211189687254310133968753042112b9875610432⟩) (.leaf ⟨[13,22,42,81,161,356,408,515],0x6ba51915869470286b5ac573948b07329732cb8019c74b07aa01c465,0x3a989765432103a879485631203a879846513203a3698721543039c9875643210⟩)) (.node (.leaf ⟨[7,26,41,81,332,418,644],0xba1592c8aa17346c57354b824356c9836c4928a6718a5607b8b979abc,0x2e065978134202db54987631202d879853612402d269837542012c669874125302909876425031⟩) (.leaf ⟨[13,26,38,67,161,212,273,808],0xcba7699b8347a0406c5a1576240c0738b532868913c228012719a05c,0x42f985746321042e9738645210⟩))) (.node (.node (.leaf ⟨[14,19,37,73,418,720],0x9ba109018bab725643c56773458823465ba482576b96718a5607c8c99abc,0x224879465032122187964530211c787965432102237985261430220968357402120a968573142021796875341202059876421530⟩) (.leaf ⟨[11,38,49,69,146,268,600,897],0x4bac39298ac712643015234c37457835965278c56187a8b06ba99abc,0x40c9784265130394958476320140c98751463203c09867351420⟩)) (.node (.leaf ⟨[19,41,69,148,202,290,780],0x9ba01972864729c36548c531a1547029583b4620271a8ab0835cb0a92c,0x32c98371654202dc892765431031c78921653402df897361542035b69872154302d392187654302d495837064213539873206541⟩) (.leaf ⟨[26,44,49,69,131,265,354,518,720],0xcba059218c127a3b69354c564b74365a47256989168078a79bcabc,0x45895486731204639687524130⟩)))))

private def subTree_20 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[7,41,90,404],0x273ba904c8c8a7a1b670604529c9c2471653b447829b05901ab38560923b18ac,0x5785947632100567598162430055739865042104a6498753201054749865321005789547632100567958162430055793865042104a69487532010547948653210053798516243004c698375402105279846532100516987103542050687925403104f69872543010415987614320047598764103204e96841725300379482765310045948726530104e9864172530037984276531004598472653010469874265031⟩) (.leaf ⟨[11,44,49,82,196,261,408,642,864],0xba129cb82373566c58984c4938aa42577615985706b87a69cbabc,0x4414986517032⟩)) (.leaf ⟨[14,35,73,145,276,676,834],0xbac19ac815739b644359c82435724365b8976286819a5708697abcabc,0x352587691034230d94278605312cb948736052133498732165403659867310542⟩)) (.node (.leaf ⟨[11,21,38,210,332,417,536],0x3ba6495c808b7ca163175ac294b0063a8482509017a7508b1275bac,0x23d659874230123d695872403123c798654310223b6895721430⟩) (.leaf ⟨[14,21,67,137,176,290,344,612],0xbac19a284147569c6b395234a853ba6729a4617895806c787bc9abc,0x4149718643520418958763421041b89275634013b389765143023fc9628754031⟩))) (.node (.node (.leaf ⟨[14,21,35,73,210,420],0x1cba9a1283ba745b6c2435793546c874356ba7862a6971b56807c989abc,0x1749781654320173978652413017297846503211719786453201170978654321016f894576032116e893765421016d897326541016c897365402116b897643521016a8975461320169897564123016897856312401599876431520⟩) (.leaf ⟨[7,26,76,81,162,308,385,553],0xba789a48b257a57631949529142682350132c43610246b01308ca75,0x399968173542039895786432013c398327564103c298376154203c198376541203be89726453013ba9482756301⟩)) (.node (.leaf ⟨[13,19,42,148,352,582,897],0x1ba429c58a07376b295b16c45b087b3028190421656134830a76843a25,0x30459781064232a959786104322c592786105432ed98426701532c09872610543⟩) (.leaf ⟨[11,22,44,49,133,194,321,600,802],0xbacb9418127452363c564564ac9436b75269c891670a78ba89abc,0x43d984762531043c9846752310⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,73,145,298,564],0xcbaa499b811072c2163493254c8345778356c47268a96517b89560879baabc,0xf067198253400f076918524300ad42987653100fc79128345600ef69287315400e069287453100db69827543100fc97218436500db96287451300ef96827134500e096827541300fa98321547600f389237561400f398327654100d689376521400d69873625410⟩) (.leaf ⟨[21,38,73,82,138,161,259,452,524,816],0xbacb9ac812732364945c564b453689892781667087a59acabbc,0x0⟩)) (.leaf ⟨[7,26,49,73,226,388,556,848],0xba129238947a3b64c596745a536c862a97916a580b76c7b89abc,0x3898957643210⟩)) (.node (.leaf ⟨[7,26,41,193,332,418,532],0x3ba1095c8b817a4962075ca9847031a235bc425b7518b6b0712620c8ca,0x288549876312028369387504212867985361240282698475320127995876143202759875312640⟩) (.leaf ⟨[11,21,38,82,140,312,736,769],0x1ba429248c57690637858345057304392651a613026b03291acb74a8,0x41e954876320141e9584736021⟩))) (.node (.node (.leaf ⟨[22,37,73,152,226,771],0xcba019a98327c41563b2354c56423897436584725689a8b196809a7abcbc,0x1b079186450321f8697180543218a79816450321e96978105432196798614053220359876410321b097186450321f8967180543218a97816450321e9967810543219697861405322039587641032⟩) (.leaf ⟨[7,26,41,164,194,273,332,624],0xba219ac8b12745346635475469835c8926a47186956078bc79ababc,0x40997286543013ec9587643201408893745061240789275643103ba9387165402⟩)) (.node (.leaf ⟨[21,38,56,193,322,396,523],0x7ba5b901878c729061435cba7a5439bcc43b1820a2610869028a534097,0x2ff8397065124327839760514232789370651242ff89376051423457891065324345798160534228479816540322ab92871654302ab9827615403⟩) (.leaf ⟨[13,19,42,134,216,304,321,580,673],0xbac191284ac752463b5973459537b47268a56187c8906bac89abc,0x440849765123045c5298746301⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,41,81,154,228],0xc201baba98a4bc7051269134572534c86453c39762ba48671ba57890689abc,0x91981765432009098714263500909874162350090987261453009098762415300909874365120090987654321008f987654321008e891765432008d897234165008d897264531008d897321465008d897625431008d897452613008d897546213008e981765432008d987234165008d987264531008d987321465008d987625431008d987452613008d9875462130⟩) (.leaf ⟨[25,38,74,84,131,261,480,545,652,786],0x1baab9c282c7356c4355648b7435a87298169077689baabcc,0x0⟩)) (.leaf ⟨[19,41,74,116,133,262,904],0x5ba3196088271c64790b5c4a764a30483cc92079316c72708caba3809b,0x3777982653410377789625340137393827654103739837265401⟩)) (.node (.leaf ⟨[11,37,81,134,184,332,786],0x9ba6b9018a47857061b835abcc745c373820a25194460c23340c578,0x24c894276531025d7928654310255897326514025a95187643202439873265401⟩) (.leaf ⟨[14,21,73,112,131,290,676,792],0xbac19a281c73236b453456948853b94826976158a5706c87ab9cabc,0x41f798156340241297428635103fd9682754031⟩))) (.node (.node (.leaf ⟨[7,25,100,178,266,705],0xcba40901829b7ca9631356475436c263745c8425769a581b7670a989abbc,0x1da85972643011d975986234101ca53976840121c5698725043115459876340211b849867510321af94376850121d3958370462118f93872654101c194876350211a19847651032⟩) (.leaf ⟨[14,21,35,137,312,322,592,676],0x9ba019328acb7523644c59854aa43b56729a7815695607c88cb79abc,0x3b653987462103b89837615402⟩)) (.node (.leaf ⟨[19,41,102,193,266,404,517],0x7bac895381307a4b62081534ca94537623b458152c04165260c76789ab,0x325537198642032d6398175420324693718542033159276814302ae49278653102b0597382641032e5972681430323698732541032f59786214302ba9874621530⟩) (.leaf ⟨[14,25,37,131,212,304,322,577,680],0xbaa1912842c7a3567b5993458935a472b956178a68076cbc89abc,0x45053974861204484986723510⟩)))) (.node (.node (.node (.leaf ⟨[11,49,76,226,389,534],0x1ba4292486c570a0631785138345279735012a692056173b072cab468,0x129859167432012286971543201376594870321136694587032111e5981674320134598627043111d97826054311309586270431131958672043112d9846720531⟩) (.leaf ⟨[7,50,73,84,138,300,401,545],0xcba209a58b317c1263457458c93454736c6827b561879890a69aabbc,0x3ad87926543103ac76984352013ab89627543103aa89475361203a879824563013a479865204313a1978254630139d9873165420⟩)) (.node (.leaf ⟨[19,28,41,69,294,456,642],0xbaa19948329712643c564b7345a6894738852ca681a95607b8bc79abc,0x2df65987043212dc64987532102cc79842631502c569847053212c069874035212b998673045212919875416320⟩) (.leaf ⟨[13,22,49,74,193,290,408,612],0xcba109a18b327c236594566543c8735b7926a4617858067989cbaabc,0x42c879653421042c897564320142f7986543210⟩))) (.node (.node (.leaf ⟨[13,22,49,74,387,736],0x9bac69a780217306248537241c3564325ac8832495760c15715078b699ab,0x1c876985043121c87695840321222659874302122359867104321c2968270541321896837540121c29687250431218968734502121f95867104321ef9846710532⟩) (.leaf ⟨[13,22,67,112,138,289,676,792],0xbacb99182c731268453958346a53b6482697615c85706897ab9cabc,0x411968257431040c94817560323949837615420⟩)) (.node (.leaf ⟨[19,38,41,193,276,330,652],0x6ba3795380497a9b6a8051234c146537a238182505186240567c7989ab,0x304749806532132d729865431031b7984065321342879360542135c6798215430302943807652135697481065323539784106532⟩) (.leaf ⟨[11,22,49,98,133,216,321,524,928],0x3ba819698087756aa659b43a1c309402381521043240cb6125c87a,0x0⟩)))))

private def subTree_21 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[35,76,149,282],0xca0ba949b83127c043659126534723c48987436b78526a65718b956807a9abcc,0x5995387642100577390861245057739806451204d739685204104d73986541200577930862154057793806542104d793685021404d79386514020587981065432044698170325405568917524030556981754230044698710543205568971503240556987153042049598764123004958976421030399420873165039942807653104e92810746350389281765340038928716405304e98210764530389821763504038982716043503f9872106543⟩) (.leaf ⟨[21,41,70,138,259,344,420,560,704],0xcba0192b8c127a36345c754b67348925a4617985806978a69acbbc,0x43e2986751043⟩)) (.leaf ⟨[13,22,42,49,67,216,900],0x2ba7b9a7890785603465123b6143c5c384382970415bc130a5462789ab,0x368798523461036897852346103679876354021⟩)) (.node (.leaf ⟨[19,37,70,170,284,449,521],0xba1c94183a27b73642457c836458ba5b3c9826c6718b890a579abc,0x23f659817423023e549876321023f695871432023e594867312023d698427513023d689472531023b689721543023a9875236410⟩) (.leaf ⟨[13,19,38,97,344,385,522,660],0x4ba0191b8cac725643325748934c6934b8729b56179c780a586a9abc,0x41b659827431041798537642103f99857361420⟩))) (.node (.node (.leaf ⟨[11,21,50,76,225,390],0x480ba99b7823a75826a6135017642537213cb800c52735410a6b016c4b89,0x17b978365412017b978634521017a968750423117a96857403211799786543210178894760513217889467503121778974605231176897365420117789764503211768976345021175897561043214d978460523114d9786450321168958671043215f9856710432⟩) (.leaf ⟨[21,26,38,41,193,332,386,624],0x9ba10921843275c467c5b4a3496853ca682b9471695607a88c7b9abc,0x39a96875432103c389374506213c389375460213bd8976325410⟩)) (.node (.leaf ⟨[11,44,82,145,289,390,581],0x8ba679c685247a036159c5b325041371930284a452932148a108046c65,0x28493786154202b373985614202fb87291654302ee793865142030e87692154302b176982543102de79685214302ab94836715202ce94786215302e598321765402949843761520⟩) (.leaf ⟨[7,44,84,138,161,274,321,537,610],0xba1c942833475c236b685a7546c9736c562798891ab0487b9aabc,0x43e943658721043a839475602143a893746502143c9436587021⟩)))) (.node (.node (.node (.node (.leaf ⟨[22,67,137,293,568],0xcba0499b8c107a33165497254c83456a283675627b894516789a67089bacbc,0xbd64198735200f174928653100af53987462010f869318745200b549287560310ef39287564010dc59837461200f595318746200b694287065310ee93287564010e295837164200e694827615300a993876514020cd98421765300f698427156300f498427651300c598372564010d79873651042⟩) (.leaf ⟨[22,25,37,98,140,193,259,432,522,836],0xbac291c8a37b45698543945a24358c8b2761867087a69c9babc,0x0⟩)) (.leaf ⟨[7,49,73,146,228,268,554,848],0x5ba3891484675a2b6675209492308c02aba310c810c3b7b5124a6,0x38979386452103889427865130⟩)) (.node (.leaf ⟨[22,37,67,137,298,452,536],0xcba019a28c247a9b6373546c354687a47388926a6817b560879b59cabc,0x28954987623102866948172350283592786430127f798326541027c9587614320275984721635026d9874316520⟩) (.leaf ⟨[11,21,50,76,97,134,424,720],0x6ba8b9c98a9475061435231427235817234c0c1457250671c68899ab,0x4228975634021422987654320142798765432103f589751460323f59871564302⟩))) (.node (.node (.leaf ⟨[7,26,113,164,328,897],0xcbaa09918037256b9375c478423c1237586428579a46157a898b096cbabc,0x1b759716840321fb58917643021cf58971604321ec59871643021b3597861403220448697510321e892871654031af92786150431ed9821765403⟩) (.leaf ⟨[7,41,52,74,145,321,652,786],0x7ba6092489571c2654035bac1814a5930c162c048102ab0c7a93b945,0x40778921634503e697481325603f198421635703bb9857264310⟩)) (.node (.leaf ⟨[11,21,88,162,292,582,897],0x8baa19508c57426903b56c634c7a97638cb00c269941b0290b743a851a,0x326578910624332658791604232ca92876154032ca98276510432829872165430⟩) (.leaf ⟨[22,44,69,137,162,259,368,529,586],0xbaab9c283137452c68465c374b5436a8526799816907789bacabc,0x45c7429865310439549873602145859387460214599438756021⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[13,22,67,177,298],0xca0ba9021824b7a1326453bc5876345c98536ba4572689a8961c6780b79abc,0xa0965874321009f869275430109e859760431209d759864301209c859764321009f896274531009e895764032109d795863402109c895763420109b798325641009a798462530109a7894652310099798365402109869873540210977986532410096976285431008d9658743021095968372540109496837540120959863752410094986374502109398743650210929875612430⟩) (.leaf ⟨[7,41,81,140,162,276,322,538,612,897],0x1ba529c484c7356b235a7645c6739c982ab18906487b9aabc,0x0⟩)) (.leaf ⟨[19,37,73,134,266,480,540],0x5ba8196085037a2b607852a94123047381142383614c99203b1642b5c8,0x3776397852410377693875421037767839524013776879354201⟩)) (.node (.leaf ⟨[11,21,97,134,300,664,834],0x3ba859698507b98610b5327142362c35a42bcc214516024c0a13a87,0x25b95187643202449867325401⟩) (.leaf ⟨[7,25,74,100,161,274,660,808],0xba1492b89c73726345395a34c78536672a94617b8580679c89ababc,0x41d798265431041296827534014249381765420⟩))) (.node (.node (.leaf ⟨[21,41,70,240,266,643],0xba3791c86a674296a54b502c845b62345b995283061531a281097b014ca,0x1da64918753021dc64981735201db65987143201c973958640121c55981670432155598726403118059876204311ba49867510321b2943687501219293817654201c394871650321a29846751032⟩) (.leaf ⟨[11,21,70,97,306,392,556,656],0xba149218a327cb6345ac5463489537a792c6861b958076ac8b79abc,0x3d876908543213af65987432103b98972610543⟩)) (.node (.leaf ⟨[7,25,114,161,321,524,898],0x1ba429248c57a065378531834152973641269231407561b3c060c7bca8,0x2da93872615402af937628514032293867251402da98327615402af97326851403229837625140⟩) (.leaf ⟨[25,38,69,140,146,259,368,545,586],0xcba0192b8c32745436ca456764a5836b9526788916709789ababcc,0x450843965721043953984761204464987526031⟩)))) (.node (.node (.node (.leaf ⟨[7,25,100,202,417,786],0x4ba569758a071316701c50234b976732ab0924bc689218c80abc25a17,0x137493658702112349817653201206987250431135498567203112c948657203112e9836527041⟩) (.leaf ⟨[13,22,42,81,161,356,408,578],0xbaa19c28b3c74236574569543c8935b4827a67158560879c69baabc,0x3ae87956432103ab89765430213a579851064233a09786543210⟩)) (.node (.leaf ⟨[13,22,49,74,228,259,664],0x4ba0c9318bab7c23645125349546c6937b7625a87165c58076b899aabc,0x2e386957432012e386975342102e26598743021273798564321027379865342012e196847053122e19687450321⟩) (.leaf ⟨[14,21,41,82,162,356,664,769],0xcba019ab825743465c62549345c7936b8627a48167570689c89baabc,0x42b9874356210⟩))) (.node (.node (.leaf ⟨[7,25,42,196,353,912],0x4ba6790b8c37856c1650a294a8a8325417123cb69301469b75c086120cba,0x1c9698275043121259826743011c8597628403122449876510321f2938765104220d98726154031c19876215043⟩) (.leaf ⟨[13,22,74,97,145,290,568,900],0xbac19ab84c712634524593945c7539b8729a5617868057968cababc,0x3ce69875432103f29481706523⟩)) (.node (.leaf ⟨[11,21,38,82,360,385,652],0xbacb921849c7346a513524824356c793a6729c48167b5607898ab9abc,0x35b847691532031f739865420132b687395421035c798641532032268793542103599857416320⟩) (.leaf ⟨[21,26,38,76,97,137,259,432,706],0x1ba4292483c57a06578568340797356069210a5613c07b1982432b,0x459958674132045f96875430214649875261430⟩)))))

private def subTree_22 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[11,49,197,774],0x8baa394c89b7c230645015234c1247639243675ba85628c9751689a67089babc,0x554928167530055492861753003b49387615200554982167530055498261753003b4983761520050498726153005049876215300559428167530055942861753003b94387615200559482167530055948261753003b94837615200509487261530050948762153004f9847261530047983726540104f9847621530047983762540104f9874261530047987326540104f9874621530047987362540104098763521400409876532140⟩) (.leaf ⟨[13,22,67,120,138,145,289,546,836],0xcba019148a27353b6c2354854ac463ba5829a671979087cb689abc,0x4639847365210⟩)) (.leaf ⟨[21,26,38,41,67,204,897],0xcba61905884749623125346c234569a8783ac9b28756179ca70b589abc,0x2bb79842635102bb798462531035f79862154302bb97842635102bb978462531035f978621543034a98672154303679874326510⟩)) (.node (.leaf ⟨[7,41,74,209,306,396,532],0x9ba4c95481827373620c85a0b1b42730c61294051b43607b8a2581c,0x240769485230123f6498753120240796845231023f694785310223c798436251023a9872465031⟩) (.leaf ⟨[14,21,35,73,184,386,592,804],0x9ba8196083c7a23619c45b5b4aa73c5762b0051683180295374047c9,0x40659387462104048962754031⟩))) (.node (.node (.leaf ⟨[7,25,42,196,353,402],0xc01ba9a34832c754a61b35498547c267358c456278a979b186780a69babc,0x183938765042118293657840211819837164502180983765041217f98276543101819873614520180987356042117f987256430117e987632451017d986537401217d985673402117c9876541032160948765103214c9876245031⟩) (.leaf ⟨[11,21,97,140,146,294,568,832],0x1ba429248c571390687850834015736239264a61036c03145ac2bb78,0x3bf29187436503bf9218765430⟩)) (.node (.leaf ⟨[38,56,69,131,273,330,652],0x7bac89a38154703962c91572346243b54030c259261581b048567c9aab,0x2fd84970653212ef798406523130f97826153402dd697815423030e78695243012ea943807652129598530764212c89832716540⟩) (.leaf ⟨[13,22,100,131,152,290,321,561,586],0xcba01962852b7c443653456a547c863ab57269898179078bc9aabc,0x440932568741043f839675402143b893765402143d9437865021⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,162,332,624],0x5ba7194682c273b90641350094a8ab389768250a78c1a9230340c7a89bc61b,0xfd87294653010f043985762010b064987532100ec59287406310f849386750120fc39187564200db39875614020ec94186057320fb94287653100ab93871564200e093875164020d198217654300e59827615043⟩) (.leaf ⟨[7,41,50,74,148,193,273,356,524,898],0xba129ac8437246c9854c3547876358c5928b167086a79ab9abc,0x46d8964715320⟩)) (.leaf ⟨[7,49,73,146,268,480,554,596],0x1ba4c95086837b296725ab426830c942a60719b3502a10acb649c,0x38964978531203896948735210⟩)) (.node (.leaf ⟨[22,35,69,202,300,385,536],0x7ba189358b0276436029c52ba2649178ab3892a3c017a6104a5cc08b35,0x287739286514028463987542012877938265410284693785402128079843652102789583706241278985730642126f9873506421⟩) (.leaf ⟨[13,19,42,70,161,276,456,624],0x7ba35904825c70126c057634286340ab2681281c6991075b8a930bac,0x41d8697534201428968753421042398576430213fa8967534201⟩))) (.node (.node (.leaf ⟨[14,19,41,133,354,596],0x9ba0c9ab84317bc43651253425436c743658b98726b6817a56087ca99abc,0x20c78396541201b876984503211bd769854321020b795826413020a794856023120969487532012089748625310207974856023116a96875304211ff895467023120698674253102058957631420⟩) (.leaf ⟨[7,41,50,84,138,321,657,780],0x4ba1c90182b7c93624825346c3549a635c682a95716b879078a9babc,0x40878931654203d169827453013e997681534203f298731645203bc9847365120⟩)) (.node (.leaf ⟨[7,25,97,138,276,708,802],0x2bac79518657308627b51a3418b99038b4a39207841501c04796acc32b,0x27e9428765310348958376142034898573162402e298647253012e29687452031⟩) (.leaf ⟨[13,38,82,131,184,273,328,545,708],0xbac2913842c764b6a45c73846753b8927a561798670958ab9acbc,0x45a32975486104393987562401⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[21,41,67,142,306],0xca0ba921b80427a1236453945c86354b978635ca47826ba8bc156709879abc,0xa797685432100a687924365100a586973514200a586975341200a486973254100a689726543100a589671435200a589674153200a489675432100a378931546200a378935164200a379834615200a37983645120098798624513009879864215300a2987265431008e97586342100a197834615200a197836451200a198731546200a1987351642009398742561300939874521630⟩) (.leaf ⟨[11,21,38,56,196,322,385,609,658,780],0xbacb94181275463c564a34c7653ba862981790768abc9abc,0x0⟩)) (.leaf ⟨[11,21,38,204,321,642,816],0xba149398a274cb65275348346748365ba7c286651789560789cba9abc,0x37698372654103768973625401⟩)) (.node (.leaf ⟨[7,41,81,204,308,386,538],0xba249cb8a1973356879851ba8c4aa139732646103570c36720c148,0x24d938275641025e629874531024d983726541025e692785431025878921546302489783265401⟩) (.leaf ⟨[7,25,84,98,161,266,556,912],0xbaa192b83471263459c5683477539c6729b461789580679c8aababc,0x41e7982645310425948276531040e9852740631⟩))) (.node (.node (.leaf ⟨[21,41,70,178,266,705],0xbacb935829c74a16923546c7643b542365798425769a5817670a98cabbc,0x1dd74980635211db74986053211cc7395864012155698715403218069875104321bb49867510321b094378650121d3948107562319195817064231c294871650321a398476510321779872610543⟩) (.leaf ⟨[11,21,38,82,140,312,449,545],0x6ba0795c84a27110654b5ca354a8843cbc926a89812b67108305c3ba,0x3e376894350213e376984532013e279685142303e179584632013e279865413203e17985436021⟩)) (.node (.leaf ⟨[35,69,148,202,274,300,521],0x2ba419538c167b90967acb58a26740198c3ba8257016b950b4820253c3,0x3106439875210327649187523032769481753202b56892175430330697281534033067982154302b1498765310227792178654302789783216540⟩) (.leaf ⟨[21,41,70,131,216,266,304,577,676],0xbac1912844c7ba365245c354b78358927a561798670968ac9abbc,0x4394985726310⟩)))) (.node (.node (.node (.leaf ⟨[7,25,100,170,338,897],0xbaa19cb89c7356241253423475c64385c462578a9871b780a969abbc,0x121698275043112168972054311324895627031132498657203112e948657103212e9845617032⟩) (.leaf ⟨[7,49,73,140,146,298,340,608],0xcba209a18b1274c4365345895437635c8926a6817b570869c79ababc,0x3b098176453203af87921346503a9891764532039679834106523a29817645320⟩)) (.node (.leaf ⟨[19,28,38,97,202,265,645],0x1ba8b9c68a097b5867424503837421c964531aac27b601c5720392c908,0x2e887936524102e785971634202ca75986134202e6759864231027479836154202b8798621543027279862514302e596581742302ab96587143202c796847135202e497836541202e1968721453029b9867215430⟩) (.leaf ⟨[13,22,35,81,184,385,522,836],0x4ba5290183971c06a83572b9640a27351a52017813296c0a46bc24b9,0x42f9863725410⟩))) (.node (.node (.leaf ⟨[13,22,49,74,449,674],0x8baa796b85237c560945a25041293123b0a680126c4877c1349026814ba5,0x1cb67985043121cb769584032122565987430211c3698270541320b698375401222059876014231c3968725043120b968734502122095867104321f098467105322068972156043⟩) (.leaf ⟨[13,22,74,97,145,290,676,792],0xbac192b84c79126345a45394c6653b9562a98714678056978cababc,0x3d0698754321041295603847123f89581764023⟩)) (.node (.leaf ⟨[19,41,69,162,276,456,526],0x3ba26909858b7a41639451676840153c0397523aa213c170ca442c098b,0x32a74981653202dc73986542103427849605321324793865421032179821653402df789461532035a68972154303569783206541⟩) (.leaf ⟨[21,26,38,76,97,131,265,688,834],0x1ba429248c570a0627851834619730126921535613c053aab4b0c7,0x45d9758643120⟩)))))

private def subTree_23 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[25,38,195,773],0xcba0b9908317c48563c13562a4624735ab24356978472698b561879a7809abcc,0x3c59381764200443928716540044392876154003c598317642004439827165400443982761540051379821645005137982614500423987526401042398756240103c95381764200449328716540044932876154003c958317642004493827165400449382761540051739821645005173982614500429387526401042938756240105198372165400519837261540042873952604104287395620410519873216540051987326154004287935260410428793562041⟩) (.leaf ⟨[21,42,67,134,137,289,344,530,612],0xcba1b9018c2475b326c9358a546b463a8926b57196807487a9abcc,0x46587296534104649847326510⟩)) (.leaf ⟨[13,22,35,74,145,356,904],0xba3192c8437a46c59b546124538c7638a8926a68175c57086bb799abc,0x36689756143022be7984652310369896742530135f9876520431⟩)) (.node (.leaf ⟨[11,21,44,50,198,344,897],0x9ba5096c8237c463075239aa648b4836c7521a3217b810b6408cb3a,0x24279860342152419876154320⟩) (.leaf ⟨[13,35,70,138,180,273,592,808],0xba1b9318c27a42365b6c54954a638b7925b4816c75708697ca89abc,0x3b25928763410414964187530241a9831765420⟩))) (.node (.node (.leaf ⟨[21,26,67,140,297,550],0x8bac79a9806074153612a2c534714235c642358342570b16c150688799ab,0x17e675984103217e769584321014f6598702341186796584210316b6958702134176695874213016b69857043121766985740312186976584123016b9658701243176965874120316b968570342117696857430211859876452310184986570432116289675021431629876504321⟩) (.leaf ⟨[19,28,37,42,194,321,649,774],0xba2891b86574326b745ca305341907646325ac214c918700ac8b982,0x3c268932754103c168937245103b96987325410396965827431039596487235103bc96873254013bc98673245103c09784326510⟩)) (.node (.leaf ⟨[21,38,104,146,321,396,523],0x6ba309a385217a7b6409c521487410564239052b1541b9180b3c62387a,0x3008396075124287849670523131098206754312f1893607512430f79816053422fb78915640322e079861052342d492871063452949827165430⟩) (.leaf ⟨[11,21,44,50,194,324,385,609,664],0xbac2993841472763b56c8c45a483b965279561a7879068acb9abc,0x44192578643014398976543102⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,90,137,304,612],0xcba8090b84197232169c6254a3456743c583726b895617a89450678b9acabc,0xfd42098736510bd31986407520bb31987564020f021986753400ed39186047520dd49287653010ae29876154300d592107548630f892185760430f592187654030c792817654300b492876510430d998271564030e19827615043⟩) (.leaf ⟨[37,42,67,84,140,146,265,480,529,774],0xcba149ab80172326576535346a4536c7982891670b7849cababc,0x46d7982651430⟩)) (.leaf ⟨[14,19,37,73,226,340,568,896],0xba129368537a46b4b59c549873ba9825b6917a7c0856c6789abc,0x0⟩)) (.node (.leaf ⟨[13,19,102,161,321,404,522],0xba3191c85a274436cb2456395478c763459ba892b5719c680a8679abc,0x289638719542028968317954202886793825410288697832541027c937628154027c973268154027996847215302799867421530⟩) (.leaf ⟨[11,21,38,82,140,360,688,769],0x5baa89c9863724063a3b571439235004275c2610a51704586c7889ab,0x41c598473602141c95487632014279865743210⟩))) (.node (.node (.leaf ⟨[11,28,49,134,325,610],0x7ba36962818c72925604b503934a5b15038719a042b9a8130c9045ca62cb,0x1d986497531021be76985041321b9659874032120f7958604132208695874031219269487532101d3976835421020e975860413220d965874031216d968745032116c95876143021f198647051321e598647503212069867350421⟩) (.leaf ⟨[7,26,41,100,145,322,652,816],0xba3b9148ac7392645235485474937c6729a7815695607b8c8a9babc,0x40579825643103bb9837165402⟩)) (.node (.leaf ⟨[25,35,69,138,276,676,834],0x8baa090984b73c16532548134569a24365b976286c1895708697cbaabc,0x28592187654302f494782615302f497428163502e397823164502e39873261540⟩) (.leaf ⟨[11,21,98,134,216,304,321,524,673],0x2ba5c9158bab76476a81539409430703248ac0183a780319259bb2,0x45b529678430143b5987624301⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,102,161,344],0x931ba964a8a387907264164502504678c530b40b2316c271b535860cb129a4,0xb097182654300af96871543200ae96875241300ae96875423100ad96875432100ac89213765400ab89274153600ab89274516300aa89274361500aa89274635100a479816543200a989762153400a9897625143009d897652431009d89765421300a897284361500a8972846351009498376254100949837652140⟩) (.leaf ⟨[21,41,50,70,138,193,344,420,524,771],0x1bacb9ac8427334652354c6548b7635729818907a69acbabc,0x46879586124304687985164230⟩)) (.leaf ⟨[11,21,70,161,216,306,556,833],0xba1292c8537467464b5c354ca63b6729c9816b8905879aabc,0x37a893765421037a9837645120⟩)) (.node (.leaf ⟨[7,25,97,204,386,554,788],0x3ba5b9a78897a0264b26501104687613248299517274061c3c453ba,0x25c492876531024c984731562024e9873625401⟩) (.leaf ⟨[7,25,84,98,161,266,652,816],0x5ba84939890751265aba85214c6b38c0c26bc612a5730bc9714203a8,0x41c7982645310426967248530142593817564203e19837516402⟩))) (.node (.node (.leaf ⟨[37,73,152,226,262,531],0x1ba4292486c5730a0657785038341c697315a6927410856103c091ac2b4b,0x1e085179634201df65917834201de64870953211cf63859704211b66928574031183698257403115669852704311c04986571032195931786452019795728146301d495872164301c494761805321789872615043⟩) (.leaf ⟨[13,22,42,67,145,344,420,545],0x3ba269978a82750461c7958c84321034a5c27945102b610cb0b93ca8,0x3e776984523013e689627543103e579486513203e479586432103e17984563120⟩)) (.node (.leaf ⟨[13,35,193,280,326,530,676],0xcbaa090185197c236b345ac62435746375897b2a8716a5806798c9babc,0x288219876543032639728605412b298376514022ef89742165302b49873261540⟩) (.leaf ⟨[21,26,38,41,67,332,385,624,642],0x3ba469a0852c7c5696b5c4894ba173b0782c10219510a8034b9a56,0x0⟩)))) (.node (.node (.node (.leaf ⟨[11,21,38,225,338,904],0xba159c28ac7346a2354689435c76358a482756c99b1686708ab79abc,0x1386983547021124698732541013398746510321179876240531⟩) (.leaf ⟨[7,76,82,145,170,265,308,545],0x1ba0c942813472c236458ab5c95437635c8926a5817b670987a9babc,0x3af82197346503ae85917642303ac74986532103ae89517463203ac79486351203a6689752143039e9751846320⟩)) (.node (.leaf ⟨[7,42,52,73,210,273,652],0x7ba1395186497082603a8549279b422034cc52a4061a264053c87510b9,0x2ed86927543102ec86970452312eb869754320127579850634212b769871543202ea97680453212e997851643202c7968374502129a9867154320⟩) (.leaf ⟨[14,35,73,116,133,273,530,904],0xcba109018427236c45a4586c3746953787b26a5617986907bac89abc,0x42f948275361042d9843765210⟩))) (.node (.node (.leaf ⟨[14,19,37,73,240,898],0x5ba619798c87036b1345c01048a2630c1854c27b0569718b820a6b2971ca,0x22079825641302207985261430207698573142020769875341202209782564130220978526143020796857314202079687534120⟩) (.leaf ⟨[7,73,112,140,162,273,538,804],0xcba0191b8237c6826345a453549493c66829b7619a57068978abacbc,0x41389205736413d2791865432041293206547813e99381765402⟩)) (.node (.leaf ⟨[11,21,97,166,274,648,836],0x8baa196382c7a0961345b07240386473129c502a961231503244658c9b,0x31a3798206541323921876543033a9487360521320983270654135797846205313549786420531⟩) (.leaf ⟨[7,41,52,76,82,145,266,674,833],0x3bac49a682b74406a985cb1c4ab723b1551209c85169016089834a,0x464789651043245e9876543021⟩)))))

private def subTree_24 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[7,49,202,780],0x9ba389ab8c27b041609705213c67412535634c1c245680415689230456787aab,0x585948176320058594871632003a49287653100585984176320058598471632003a4982765310048498726530104849876253010589548176320058954871632003a94287653100589584176320058958471632003a9482765310048948726530104894876253010488749265031048874962503104887942650310488794625031⟩) (.leaf ⟨[13,22,98,131,184,273,328,545,708],0xcba019a2851b7c3462354854ca473a7926a56179868098bb79acbc,0x465429853761044839875624014609387265140⟩)) (.leaf ⟨[21,26,35,73,164,326,904],0xba159918a27346b523546c784356a947388926a6c1895607b8c7b9abc,0x33d79831645202c07985613240369698721543035396872154302bc98637042513689874216530⟩)) (.node (.leaf ⟨[22,25,35,69,202,300,897],0x3ba5492186b7196ca805213c8405ab97c3b0528ca61799203607c13,0x23b798436521024479836152402447896315420243968371524024398673154202419873416520⟩) (.leaf ⟨[14,35,69,82,137,273,420,568],0xcba219a38b4b7c126345945c35487635b8927b58167a6708a6c99abc,0x41d9581746320417948762531041c98517643203d089476523013f59582761430⟩))) (.node (.node (.leaf ⟨[19,37,73,134,298,540],0x8ba7299085567a24561392950383c418766130172600316bc408b1bc42a5,0x183874965321018b8794653210152769854321018a8954763120178795816423016e79486531201897985164230188798465320118a9854673210178975861432016e9748563210189978561432018897845630211879865174230187896571432015b98672354101628976215430⟩) (.leaf ⟨[7,26,41,52,194,321,657,780],0x9bac79ab852748062415b203734c5283bc362c40514671c0567989ab,0x3c378931645203b8698725430139797681534203bb9487265301⟩)) (.node (.leaf ⟨[11,44,82,145,325,646,800],0xcba109018247b7563c32594834567483756a9a62c5917a670b8c89abbc,0x2f038916705242df29786105342f083196705422df92876105432f998210765432969842670531⟩) (.leaf ⟨[7,25,116,162,193,268,274,545,586],0x1ba4292481c5730a06578538340697340692515613c068a7a2bcb4,0x441732956841043f793862541043a5938476210⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,50,131,340,616],0x7ba519ab86167302c64c254b894b2903c56482a9635172b4c64029a3c818ab,0xfe87296543100bc53984276010bc53987642100e959284076130e959287640310b339876154200b339875461020e995280467130e995286704310b393871645200b393874516020e798271650430e78927610543⟩) (.leaf ⟨[21,41,50,74,140,193,259,356,518,912],0x1bac493c84b7a2652357c854b7638599725918680a6b479acabc,0x0⟩)) (.leaf ⟨[19,37,73,134,184,354,596,776],0xba159328237b54b6cc45aa74b6839c2678916b560798c879aabc,0x38929187653403899218675430⟩)) (.node (.leaf ⟨[21,26,38,41,67,204,368],0x6a1ba997483507b80c64cb56c2749592300382c28615c14506a34789ab,0x28c987654321028b879634052128b879643502128a879632450128a879632541028b897605342128b897650432128a897645320128a897654321026a987645320126a9876543210⟩) (.leaf ⟨[11,28,50,69,134,232,289,848],0x4ba359978c87260268b5c5c49613b2762831a914c513075b1a4bc0a8,0x42189475632103f379861450323ed9847615320⟩))) (.node (.node (.leaf ⟨[11,21,70,178,289,712],0x9baa796b8415702067345b95641930135678c263a0443102780564c185b9,0x2127498615320211839674512021063958742011ba6985347021202943685702120e958371642020d958763142020794867521301699876452031⟩) (.leaf ⟨[11,21,82,97,168,388,550,792],0xcbaa1902843761b6c45245a3548c96385927a671b978056a78cb9abc,0x409892035674140679186523403bc9872651043⟩)) (.node (.leaf ⟨[14,25,35,193,276,676,834],0x4bac391c8a57939601534824635c283456a976286b1895708697bacabc,0x30a95387604212f295873604212f397386154022f498732065412e39874260531⟩) (.leaf ⟨[13,22,42,193,259,356,408,592,672],0x6ba019cb8a927a463c52349753b98925a4716c858076a8c679babc,0x43a9867215430⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,42,116,145,329],0x47bba960385c27192c6bc945ba2654a07836ba56294c83a1704c381065902b,0xbb96287453100ba95871643200b994876153200b893876451200ae85974632010b789217546300b689371564200b589376514200b489375461200b389275643010a5798256430109c79861543200b289765214300a9798642530109e79864521300b1973815642009695387461200a8942867530108d94876253010a198326754010959847652031⟩) (.leaf ⟨[7,41,81,140,194,276,290,538,612,897],0x1baab9c285c7436524583549c7639c682971890678abbaabc,0x46893728651404689738256140⟩)) (.leaf ⟨[14,19,37,73,226,340,568,897],0x1ba329238547456bcb59ac49873ba9628b6917a780c6789abc,0x0⟩)) (.node (.leaf ⟨[19,37,73,134,298,540,960],0xba1b9a48237456625348394b67ac73b7c2698617b580679c89aabc,0x24298572364102518975216430⟩) (.leaf ⟨[7,42,49,73,84,385,658,780],0x8baac95280372068ba675031471469536a4b259341051603124378ca,0x427798213465042597812435603e1968275431042598721346503e19867245130⟩))) (.node (.node (.leaf ⟨[7,100,169,210,273,522],0x7ba1693280957ba8b6c4c05396142b0c3b59542863c7281c7a3059a701ab,0x1df54298763101db45928673011db54982763101d643965780211a8493568701217949826753101d159873164201b949856370121a894365780211d1958376140217994862573011b9948657302114f9876542031⟩) (.leaf ⟨[11,28,50,69,134,360,401,545],0x4ba539708a3170256841652a84138b3290c261a691b27c204bc5907a,0x3ea76985430213de76895432013e989547632103e279586403213e879856143203e57986453201⟩)) (.node (.leaf ⟨[13,19,38,193,340,424,522],0x8ba1799b8c5470a964035a82c4ba6613c946289701432c20369520bc8a,0x32f5478962310335695782341030b5948673021334698547320133369875243013325978463210⟩) (.leaf ⟨[11,22,44,49,69,354,385,600,642],0xba21912843579c64485c6634c87b36957269c891a607a5b789abc,0x4397698534021⟩)))) (.node (.node (.node (.leaf ⟨[11,22,37,209,424,834],0x1ba839258497c7069251a0b4a6c583247a72546c1361a46407ab01b9c,0x13a6938547021125697821543011a5987631402139697845302112f9874651032⟩) (.leaf ⟨[14,21,41,146,228,290,344,577],0xcba10931822473cab663549845c8936b7528a46178570689c7b9aabc,0x3b097685432013ad86975430123ad89674503123a7798610543239e9768534210⟩)) (.node (.leaf ⟨[7,44,73,162,212,273,538],0x1ba429248665703c0657385102934aa735259231761938c0716cb8b94a,0x2f196487532102f086937512402ef96871542302ee9687543021277794865321027889751632402ba69871542302e596487503212ea97841632502ab9684753201⟩) (.leaf ⟨[13,22,81,138,228,289,546,792],0xcba109018327b52365ca45984c6693b84628a751685706897cb9aabc,0x42c583976241042c8593726401⟩))) (.node (.node (.leaf ⟨[7,25,74,164,464,801],0x7bac09648417a3b678650a2437293470a5326a10c0812b639950241cb5b7,0x1cc692785043121b59268743011cb59726840311c6597862403120c598672430122149867510321f593867510422089876215403⟩) (.leaf ⟨[14,21,73,98,146,312,676,769],0x3ba8590c8c27b286c41195a64b75037667290741654b08c2a4203918,0x408598170643241397508436214048591764032⟩)) (.node (.leaf ⟨[25,38,67,161,276,394,588],0xcba019a08c147b2965c3254677345689853b47286817a560879a9babcc,0x30f8479065321325719865432032a972861543035d796821543030668975143022c8948307652131498327165403599873106542⟩) (.leaf ⟨[22,25,35,69,138,164,328,624,897],0x2ba359708c17a9688b54634599438a072491561734180a0c305978,0x4598965741032⟩)))))

private def subTree_25 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[21,98,139,780],0x3bac796982078a0b6a717450139241065b58326a1625c94512c30810624c4987,0x572910786534057291708653403d4928706351056289170635404a2981765430056289710635404a298716543003b29876154030579210786534057921708653403d9428706351056829170635404a9281765430056829710635404a928716543003b9287615403053982170645304c9821765043053982710645304c982716504304398726105430439876210543⟩) (.leaf ⟨[21,41,70,138,259,344,420,608,656],0x9ba749c785527036b1b56048a630812b5351a7b480319c20128cc7,0x44f298675104344998217654304499876215403⟩)) (.leaf ⟨[19,37,70,137,266,624,900],0x9ba549028107456b8c854a6b49c863c9ba372802c1b367108ac6072a95,0x2c393827654102c398372654013639876541032⟩)) (.node (.leaf ⟨[7,41,52,74,209,396,786],0x3ba24950849789c6a28651a03a24c13061725005164780613b57c29,0x2477968052341246798406235123d798365401224597840623512439857164302⟩) (.leaf ⟨[19,38,69,137,284,289,522,720],0xba689c38ba9767160845c0b154a2c3475b2ac47153a36042019586c,0x3ce832976450141694827653103f39874361520⟩))) (.node (.node (.leaf ⟨[14,19,37,137,354,596],0xcba159018b4372cab652453897436c623457ba7926b8617a58067c899abc,0x18e874965321017c7698540321153769854321018d795826413018c6948753201175698735124018d975862431018c96485730211759687531420184986743521015a9876341520⟩) (.leaf ⟨[21,26,38,41,193,322,652,816],0xbac19938247512638b5c4394a84c36a652b9761595706a878cb9abc,0x3b76987543210⟩)) (.node (.leaf ⟨[21,41,70,138,306,449,515],0xcba1090b8c2173326a83546c6845b754376894526789a791a7089acbbc,0x2b143786925102b1438796521029749372856102e649378265102d049368752012e6497328561029749738265102d049637825012d049873652102d049786325103094987653210305948765321027298473652102729874632510⟩) (.leaf ⟨[11,21,44,50,216,321,388,578,673],0xcba18921834273467b54ca34c69735b652795617a88906bca89abc,0x440639581724043e8496751320⟩)))) (.node (.node (.node (.node (.leaf ⟨[77,114,131,276,552],0x9bac09718202734a364581c5963845c2b36976528b74716c895607b89aaabc,0xfe21098675430c921906453870f121984376050f121987643500c929106857430f129184075360f129187540630b829876153400b829875361040c992108675430f192180457360f192185704630b892871635400b892873516040b898271430650b88927410365⟩) (.leaf ⟨[22,25,37,74,140,193,259,432,546,836],0xbac291c8a3755462958354a948365c8b2761867087b69c9aabc,0x0⟩)) (.leaf ⟨[14,25,35,69,210,308,385,616],0x5baa19328b6478906a4b53734c873590925a2c16016072c6589ab,0x38694875632103869845763120⟩)) (.node (.leaf ⟨[21,26,38,41,67,204,432],0x1acba9c35825b75b36a8475132147702349702106819a486079082a35b,0x29197826543102909786340521290978643502128f978645320128f978654321028e896745320128e896754321028d897605342128d8976504321⟩) (.leaf ⟨[11,28,50,69,134,289,464,616],0xcba109018a237b946395662437539a87256c48167b5607898cb9aabc,0x41f9587643021407968745320142389475632104027896514320⟩))) (.node (.node (.leaf ⟨[7,25,76,225,290,658],0xcba4295087317a896547451a641036830b4a072365bc9317c1b063b2c124,0x1dd85926743102147496850321213649587302119b53987642101bf698725043119c59863740211f894378605211ed94367850211d39682714530208948673502116b9876325041⟩) (.leaf ⟨[25,38,67,133,289,394,530,588],0xcba1594b8c017b3465c23564a7243598a73b9627b89168078a69abcc,0x3ea59482763103d1948372651040194786351203be98532764103ca98437265103f398573264103f99784326510⟩)) (.node (.leaf ⟨[13,19,42,164,336,582,897],0xcba3190b8947a265165c34734568253768b94927a5719c68079a8cbabc,0x329597810642331658976104322d8984267015333397286105432d29872165430⟩) (.leaf ⟨[22,44,49,69,131,265,354,522,720],0xbacb912843579ac69356c564b74365947256a89168078a7cb9abc,0x45876985430214549648753120⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,166,216,352],0x8c6ba93718a5370910672a55cb4234923a61b52c47048165723405678b89ab,0xbe91043876520bd92857043610bd92857406310bd92875360410bd92875634010bc91876543200a789176543200b989714360520b989714635020af89716325400b989741053620b989741506320af89761543200a089765134020a089765310420a2921876543009692876145030969287641053⟩) (.leaf ⟨[13,22,42,49,193,259,356,408,578,644],0xba429c3851472567b56c3c47a573b98926819a608ac647b9abc,0x0⟩)) (.leaf ⟨[21,41,70,138,306,449,600,676],0xcba0192b8c427a36845c364b75369827a5917670a8689acbbc,0x37a498765321037a9486751032⟩)) (.node (.leaf ⟨[14,19,37,73,418,664,836],0x9ba019c281b72c653456773458c8536b472896817a56087cba99abc,0x2529876423510⟩) (.leaf ⟨[7,73,98,140,176,273,538,804],0x7ba469218ac7b9036a75805984b1b34a5421732108c5014bc5a10486,0x4208920573641418791865423042694206738513ab93187564023e29872615043⟩))) (.node (.node (.leaf ⟨[13,100,177,202,259,530],0x6ba3497186457ab93612a05c9c740a18374b90c2859b82176590b75c014a,0x1de43289675011dd43928765011dc43982675101d953968714201d843976850211ad493768502117f398167542018159862704311aa943768502119e948371650217b948627053117e94876315201be9487615032⟩) (.leaf ⟨[7,26,49,73,162,300,464,580],0x9ba7c9c3820473516a85b21640253ab3b25c6014594705b18a0cc38a,0x3ec87965432013eb87965432103e989746305123e68976435210⟩)) (.node (.leaf ⟨[7,25,97,146,298,452,524],0xba51992871c73436a745693b4c6282836c692cac5129860bca05a0153,0x33a657981243032364987532103397958463210338693875421033769857124302eb598376420133669875124302b69876425031⟩) (.leaf ⟨[7,25,42,52,76,353,386,594,641],0x1ba0c96582487306acb5a9964aba931b557284083124065c1c3089,0x43b769854032143a7698543021⟩)))) (.node (.node (.node (.leaf ⟨[13,49,70,154,449,802],0x6ba409598317a28650c5411743a9943c1ba85213b6cc31a20847c0ab7,0x13b69258740311205981607432127598276043113a5986714032130938671504213498361750421199872160543⟩) (.leaf ⟨[13,22,35,81,184,356,385,522],0xba12934852c73a36454b5c754ac963ab8926a58169c67087b789abc,0x3b375986143203b289657243103b179586431203a09853726410⟩)) (.node (.leaf ⟨[11,21,50,76,353,390,641],0x3bac09a18b0c74265316534874235c243678b99527c5918b780a69aabc,0x2ee64987152302ee64978513202eb69847152302e669837542102eb69874513202e669873451202e2596782143029d9586721430274985471623027498574613202b69856721430⟩) (.leaf ⟨[13,50,97,145,262,424,522,596],0xcba109018c327b236ac645795468735b7926a461875806798a9babcc,0x42a358976421042a9853427601⟩))) (.node (.node (.leaf ⟨[14,21,41,114,193,898],0xba289a385c7c16b9645cb88b4ac196372045172304594513205796a0168,0x202697258043120269728540311fe69872541301fe6987521430202967258043120296728540311fe96872541301fe96875214301fd98372650411fd9837620541⟩) (.leaf ⟨[7,88,97,140,146,298,564,769],0x1ba429248c571390631878508340573639265a61046b04185c92b2a7,0x40039108465723d7398176540240093108647523d79381756042⟩)) (.node (.leaf ⟨[25,38,67,161,204,276,778],0x2ba489c48037a9706ba3652b1614529c19348527971585c061903c82a7,0x32c89276153402e08973065421326789261543035e79682154302d969875431202c8958207643130198376154023589873106542⟩) (.leaf ⟨[19,28,42,69,137,289,450,518,624],0x6ba409538a147c8560158924c3ab389c782b9a2713c05730624408,0x46176985403214649867354120⟩)))))

private def subTree_26 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[11,22,101,897],0x6ba7b9c08a97326ab5035ca618465b0954387012c41256c9251098c49c07183a,0x5159847263100435983761420041398276540105159874263100435987361420041398726540105b5987632410040498765203105195847263100439583761420041938276540105195874263100439587361420041938726540105b9587632410040948765203105198547263100439853761420041983276540105198574263100439857361420041983726540105b9857632410040984765203105a987563241005a9876532410⟩) (.leaf ⟨[11,22,44,49,133,216,321,578,928],0xba1292383479864b577c48a893b657269c651798a607cab589abc,0x0⟩)) (.leaf ⟨[7,49,73,138,276,708,802],0x7baa199b830752361195a85c4860063b7c2682b4c517b8205cb0ca8a79,0x35e59867104322c994178653202c498637254012c49687352041⟩)) (.node (.leaf ⟨[7,25,42,84,396,673,834],0xba219c48ac7536439567124375c4536c8627b78169670a9b89aabc,0x24696873014522449857614302⟩) (.leaf ⟨[13,35,82,145,262,424,564,584],0x9baa596b80187c07613865472435430402682c130631042c219559b7,0x3b44398765210418392874650141c938176542040f9841765032⟩))) (.node (.node (.leaf ⟨[13,19,42,148,326,609],0xbacb931822374bac6579546124367c463578b98526b5817c670a989aabc,0x194865973412017d659870432115476985402311937948650231192795863420116a59876104321919768354201190974865023118f96587341201779687305412169958761043218798547601321619875610432⟩) (.leaf ⟨[13,22,42,67,145,228,289,600],0xba2b953809674b8169385a624a9ac310142574716c8c50872c1ab09,0x3c898576432103c797864531203c697864523013a089576342013c598576413203c49857643210⟩)) (.node (.leaf ⟨[19,41,70,138,308,449,517],0xcba83930814b70986c7156346742c3523b4781526c0415682607599aab,0x30e54897623102ae43879652012fa69483752102eb59478263102e76984375210298597482631030c59847623102cf498726530130b59786324102b89874632510⟩) (.leaf ⟨[21,26,38,41,204,322,385,577,688],0x9ba1093185c274368c54ba8479243ca752b95617967086abc89abc,0x44152974618304415297648130⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,26,44,113,897],0x2ba4191686b7a06734c953a29846505c3b2897528b3ca03124a58840acb079,0xf979865403210cf69854730210cf69857432010ca59871643020ca59876140320f997865403210cf96854730210cf96857432010ca95871643020ca95876140320f998765403210cf98654730210cf98657432010ca98571643020ca9857614032⟩) (.leaf ⟨[14,21,41,98,146,321,388,515,712,816],0x1bac29a388b7246365c5c48683b94526a8971679067589cababc,0x0⟩)) (.leaf ⟨[14,21,35,137,210,312,321,612],0xcba0194285347b62369b5ca54c863ab7829a5917b67084c789abc,0x389952876143038793875642103839538762140⟩)) (.node (.leaf ⟨[21,26,38,41,131,332,624],0xba1c9328b23745a4697b5c69546a683ac8925b47169c5607ab8789abc,0x293876954321026b769845320126b76985432102927968340521292796843502129297680534212929768504321⟩) (.leaf ⟨[11,37,70,120,145,274,524,928],0x1ba289758027536bc44959b4aa6395872016c0158a64071a643c193b,0x41a59847632103f49584763210⟩))) (.node (.node (.leaf ⟨[11,21,38,216,321,673],0xba1c9218b9b7c35646954756423c72365b842765c9481576b9a7089aabc,0x19b739581624019b73958614202108396745120210839675421019a698274513019a6982754310171598762431017159876421301ea93276581401ea93276854101929486217350192948627153020994867253102099486752130⟩) (.leaf ⟨[14,49,67,137,212,261,546,792],0x4ba3c99181678b7b62c2957a462405318a7241c810978301a6602acb,0x3df94381765203bd943876521040595832764104029874361520⟩)) (.node (.leaf ⟨[11,49,82,140,292,581,898],0x5bac190483974c6b513574982453c283457a9a6277b1896709a68cbabc,0x31b58791604323175987610432286938176054233592786105432fc982106745333b9872160543⟩) (.leaf ⟨[19,28,38,69,137,289,450,522,624],0x4baa79c98b68712160c5b364a21b3047502374721850c8651a9acb,0x45576985430214597968543021⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,193,294,568],0x8ba3c9c28b60741a96809b5c35349ac453a8b072531c2610b78140a68142b9,0xbc76198543200bc769185432008f64987523100b369287351400b369287534100b369827351400b369827534100b396287143500b396287415300b396827143500b396827415300999837624510099983764215009998736245100999873642150⟩) (.leaf ⟨[7,26,44,49,193,265,354,404,580,642],0x9ba649218ba278c6365ab7b41a503c49482051c305870471812a,0x0⟩)) (.leaf ⟨[11,21,44,50,198,344,417,577],0xba1c9428323745b6745bc3845c6538b9726ca617b890a6789abc,0x37b869752314037b869753241037b896751423037b8967541320⟩)) (.node (.leaf ⟨[21,35,73,134,282,680,836],0x4ba8797b83274c96526591054a127683102c75312791062c30cbb48,0x25d941876532024698537162402539875216430⟩) (.leaf ⟨[7,25,84,98,138,300,688,769],0x4ba719ac81673076b58285694b9b3ac35289801697530a1b2c053a8c,0x40f598274063142097528643013e393876154024279842765310⟩))) (.node (.node (.leaf ⟨[13,22,177,202,321,546],0x9ba67943810574a2863ab5c7c048b5813a2491c206ba93615740ca29c375,0x1e054298673101da45986073121da54968703211d743978650211a9493875601218149816075231bc498176502317b59876014231a9943786502118194861705321bc948715603217b95867104321518972156043⟩) (.leaf ⟨[13,22,67,120,145,266,420,545],0xcba109018332747365bc845a546c283ab4927856189c6709ba789abc,0x3ec86927534103ea75896143203eb89627354103de79586413203e779486253103e37984653120⟩)) (.node (.leaf ⟨[19,37,73,134,284,480,522],0x4ba1c9238b5674cb6332500742859913078527060178a780a5251a346b,0x32e549786231033d694872530133c592876431033b698472351030c59736840213366987425310⟩) (.leaf ⟨[11,21,38,76,97,184,274,385,706],0xba2c9128645734659b54ca345c873ab56287c7816907ba9689abc,0x453948627531045294876523104519387645120⟩)))) (.node (.node (.node (.leaf ⟨[13,49,70,282,480,643],0x8bac795382a97916a1c5326401304358277021a36535124201b60c489,0x13b53968740211215891607432126589276043111b698725143013a498627503113859867240311319836715042⟩) (.leaf ⟨[11,21,70,97,178,300,385,536],0xba4192c85347b126345ab5c7549c8639b9826c5917b6708aa789abc,0x3b486917542303ac85976324103b489617453203ac89576231403a196827153403a19862751430⟩)) (.node (.leaf ⟨[7,26,41,148,332,418,577],0xbaa59248c3b724c6593547124358c8736c6827b7918a560789b69aabc,0x2ef65798034212e759387604212ec69784125302ca598736402129c95876143202759876402531⟩) (.leaf ⟨[19,37,73,134,184,266,340,610,897],0xba1c93282374b6c745ca54b56376825c971890687b9aabc,0x4309876543210⟩))) (.node (.node (.leaf ⟨[14,21,41,193,338,674],0xcbaa190b8c147939646254783456c273658b945276a89781560879bacabc,0x204678945032120476985430211cd97865432102016972580431203697285403120069875214302039627580431201962785403120096782541301ff98376205411ff8973265041⟩) (.leaf ⟨[41,50,69,88,131,262,652,785],0xcbaa090184b79246c351253469384c653b762a957168989078caabbc,0x3dd79821645303d5698273540139795418673203e996382547103f296821745303f89842175630⟩)) (.node (.leaf ⟨[7,25,42,193,340,676,770],0x9baa89678037a846b30512154c2756312474c28721856210348063cc9b,0x35d498376251035e943876251031593782654103158739625401⟩) (.leaf ⟨[11,22,49,98,133,321,424,524,720],0x9ba589cb81a67426735b31422039864235c0c14951506c747889ab,0x4628796543201⟩)))))

private def subTree_27 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[19,37,78,904],0x8bac59518237076ab99450ab3ab410582193c6462b30730182c67203c6484519,0x5349830762510534983706521052298176543005d598721643004f398716540204f398761504205394830762510539483706521052928176543005d958721643004f938716540204f938761504205398430762510539843706521052982176543005d985721643004f983716540204f983761504205c987521643005a9876210543⟩) (.leaf ⟨[14,25,82,100,131,261,432,545,712],0xba2c91284ab7936739575438439a4627895816b7670c58ca9babc,0x46563987542104615987624031⟩)) (.leaf ⟨[11,37,81,146,268,708,802],0x4ba629538957630642c51a1748cb813a47900925781bacb019a0cb3235,0x35b57968204312d592187654302d797583604212c597843615203699786320541⟩)) (.node (.leaf ⟨[19,37,70,152,329,554,900],0x6ba349018c07786139c52b0824b65a1735b20c25176a9025a8b991c,0x2475973806412247957830642123c89510762432429872406531⟩) (.leaf ⟨[13,35,70,145,274,424,564,584],0xcba019128a357c23648745c6b45a6379726b491768580679b89caabc,0x3b642987653103d6392875640141d9381765420⟩))) (.node (.node (.leaf ⟨[11,50,81,140,293,582],0x3ba5499b8ac0712a76cb825634214735693245c8462c0c169150c687a9ab,0x198985764321015687956043211826598740321197896704532119689467053121958957643210178698735042116f5986710423197986074531219698476053211959856743201178968375041216f9587610432185987325641015b9874260531⟩) (.leaf ⟨[11,28,50,70,133,232,289,593],0x9ba38910850c764cb6a645c714652534ba62198821ac9530271b0bc6,0x3cd98476532103cc97865403213cb97865430213ca87965432013a1896754320139f89762540313c998576143203c59867543201⟩)) (.node (.leaf ⟨[7,41,81,138,276,610,897],0x7bac09a58017936cb3459c124357283745c462587a96b17989068baabc,0x30649876215302b2487965213028394827516302ca97438561202e7984721653029897483651202d19874652130⟩) (.leaf ⟨[13,22,49,74,162,193,259,356,408],0xca0ba92bc80217432636457534c9453b8962a58716780679bcaabc,0x442983576421044298534276104429876352410⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,26,44,209,801],0xcbaa090189b72c326596354786435c273865c542678b94517a6897809baabc,0xfa79685403210d158694730210d169587432010fa79865403210d158964730210d169857432010cc59876140320fa97685403210d185694730210d196587432010fa97865403210d185964730210d196857432010cc95876140320cc87591643020cc8795164302⟩) (.leaf ⟨[19,37,56,70,193,266,388,521,674,848],0xbac29138a875b64c598954b2435c762589891670a768cb9aabc,0x0⟩)) (.leaf ⟨[14,21,35,73,184,385,594,804],0x6ba519a78097a4b63178599041123798425735106230c62bc54ab,0x3849853762140⟩)) (.node (.leaf ⟨[11,21,76,82,161,294,568],0xba3c9218512743736b459b5ca54c6473b98926c681ab56079887a9abc,0x296986754321026f879165432026e879654321029589716325402948976524031294897654230128e798163254029598716543202949876503241294987653042128e9781654320⟩) (.leaf ⟨[11,37,70,145,274,424,524,624],0x9ba849508a43713c625215a24653171723050815c3760c1b0b9b84a2,0x405548976321040759487632013fa9584763210⟩))) (.node (.node (.leaf ⟨[11,21,70,232,289,658],0xcba0b91082a97c4163523543649c772356a842675c9671b95807698ababc,0x21484927653102138497652310211739584602117049827653101bb69853470211725986743120203943685702120f9583716420208958763142020a9486752130⟩) (.leaf ⟨[7,49,76,137,282,321,546,660],0x1ba42924856573c06343850129345a731659264761288c060a1c9bb3,0x40696281745303cf94872651303fb98321745603be9842765310⟩)) (.node (.leaf ⟨[11,52,98,145,268,581,898],0xcba5b9a283974569c015234134857243758a97628871a9680796abbbcc,0x320589716042331a578961043233992816073542eb928716543027f984276053133797281605343369782610543⟩) (.leaf ⟨[7,41,52,76,145,226,266,530,833],0x1ba429248c5710a0678503834619736806923145613c057a2bba18,0x44d796854032145279685340214569768534021⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,26,193,297,564],0xbacb9348229745126397c534a346c587356c562ba79451678a9680798abbc,0xbd75298643100bd759286431009064987532010b559387406210ab49287653010b559837406210ab49827653010b695387046210b494387650210aa94287653010b695837046210b494837650210aa94827653010a3983726540109a98476510320a3987326540109a9874651032⟩) (.leaf ⟨[14,19,37,56,193,265,354,404,580,642],0xba219cb855477263c578a34c84536ba8729816908ab647c9abc,0x0⟩)) (.leaf ⟨[11,21,70,97,152,306,556,897],0x1ba429248c579061547850834575731839201a61026b036cb2ba4,0x37c798261534037c9782651430⟩)) (.node (.leaf ⟨[19,41,69,156,386,550,840],0x8baa39c78067b25616b5a4351460821033421791c5420168403c79b,0x25e3918765420247948731562024998421765302549874316520⟩) (.leaf ⟨[7,25,74,84,161,290,556,912],0x6ba049218827a36140c0527b46193053c27b581230950b38a8915724,0x41a79826543104249482765310⟩))) (.node (.node (.leaf ⟨[11,21,162,353,408,580],0x2ba469718c3075846163510c48a7183b94cb2a497971365b8a902802ba1c,0x1b7327869540119b29187654301d5498620735119f49762805311c639687154021a79378654102154987261540317a9876251043⟩) (.leaf ⟨[13,19,38,74,97,148,312,897],0xba4192c83471263459b5c68645ca536b68275b57186c790a7989abc,0x3ef89746153203ee79835640213ed9783564021⟩)) (.node (.leaf ⟨[19,37,73,134,340,424,522],0x7ba1894c8b30762b6a90453cc94286853aa624b631a89910765020c48b,0x3315497862310340694587230133f694872530133e592876431030d698457231033769874253102b79873265401⟩) (.leaf ⟨[11,21,38,76,97,146,385,568,834],0xba1c9248327447659b5c68345ca536b56287c6817906b7a989abc,0x4518937546021⟩)))) (.node (.node (.node (.leaf ⟨[7,25,98,417,652,848],0xba1b92589c7a16432567345847395c562b79a8415769a68079c8abbc,0x1329386571402135983651740211a9876215043⟩) (.leaf ⟨[38,49,67,92,133,265,402,522],0xcba019138242737b645c3456798a54c8635a572ab9816907b6c89abc,0x39883927645103b573982645103a673986542103ac89327654103b379482653103b179832654103a19483275610393985327641039f9857362410⟩)) (.node (.leaf ⟨[21,26,35,100,329,390,648],0xcba0b9548aa17236451253c4354678a976389825a8917c6708bc69babc,0x2f165980743122f065897034122ed69857023412e879825634012e3698710543229e968710543227698637052412b99827106534⟩) (.leaf ⟨[7,25,42,52,204,322,385,609,658],0xba2c912845473564b56c7345c6735ca62b798189067ab89abc,0x43293786524104319378654210⟩))) (.node (.node (.leaf ⟨[11,21,97,134,312,960],0x9ba8591b8437326a657c574a2b743218012375b6c014a7362801360984c5,0x211698524713021169852743102215968724310221596874213021798736254012179873652041⟩) (.leaf ⟨[41,50,69,131,156,262,584,785],0xcba1090184b7c3326452354968a84c653b7628a5716988907ac9abbc,0x3d459381746203c2598726413039995418763203cd953827461040896821754304048942175630⟩)) (.node (.leaf ⟨[13,35,81,198,274,648,804],0xbac19248ac751264b3954c8345674536789782b6718a560798abc9abc,0x2db921876543032993827605412e09847206531316897326154035c8796310542⟩) (.leaf ⟨[14,25,52,97,131,261,464,578,680],0xbaa79218593712669537846c63a7842ba03b147045030cb76ac95,0x4599485276310⟩)))))

private def subTree_28 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[19,37,202,780],0xcbaab9918307120365a185234c2643b57a69378742689571869a4506789acbbc,0x5638490762510564938706521054291876543005638940762510564983706521054298176543005d4798026351050398716540205683490762510569438706521054921876543005683940762510569483706521054928176543005d7498026351050938716540205d9847206531050873961504205d9874206531050879361504205b9876210543⟩) (.leaf ⟨[11,28,49,70,133,321,424,546,720],0xba1399c84ab724639587243853a948275c5617896708cb6b9aabc,0x465859476312045f9587624301⟩)) (.leaf ⟨[14,35,73,145,276,612,898],0xbacb91982173c649635c472435a45376b98a72686179580679a8bcabc,0x35158769103422cb95872604312c6984726053130b98736154023669876310542⟩)) (.node (.leaf ⟨[7,42,52,193,338,396,537],0xcba10901849275436a2456c873b4ca53c792b85817a670a9869babc,0x24a7698054213249793806512423f7938654102249798305621423f79836450122489487165320⟩) (.leaf ⟨[13,35,81,134,274,424,564,584],0x1ba4292485c5769063478528341573239265a610786c03121a0cbb94,0x40642987653103d349387652104089482765031⟩))) (.node (.node (.leaf ⟨[13,22,106,131,289,593],0x9bac090182127355b69c36548734a6c45367b984256a796817ca708b9abc,0x19b842967531017f649857132019a7398564120199739856421017f79382654101796938752410171693875412015069873541201959532867410192953872641018f953867142018c9438675120188948376512017695876214301649843765120176984732651016c984736512015c9847632510⟩) (.leaf ⟨[13,22,35,81,184,266,356,641],0x9ba3190286c37a8062b475b6b4a5563c418206a418592c014c70763b,0x3cb75986143203ca79856413203c678946253103a09864725301⟩)) (.node (.leaf ⟨[7,41,81,146,330,420,524],0x5bac89798a31758b60460532174b292630aa3210041274201c64b5c389,0x30f65978143202b054987632102fc79538642102d559387642102ed798536142030d69872145302985987364201⟩) (.leaf ⟨[13,22,49,74,162,193,356,408,515],0xcba109ab8c0172326443567543c8435b5827a97156907869bcaabc,0x443893576421044389534276104438976352410⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,120,960],0xbaab92188273867352b4c6435a6735ab9c246578541796b8450679a8c9abc,0xf249871653200f249876153020f249876510320f294871653200f294876153020f294876510320f298471653200f298476153020f29847651032⟩) (.leaf ⟨[19,37,74,148,193,262,296,521,674,848],0x6bac190281c7b236395a8b46543694526c8a71780678ac99abbc,0x0⟩)) (.leaf ⟨[11,21,97,178,300,385,518,600],0xba529138b2c74346954b5c674ca53b9628c7815b89078a679abc,0x38794826753103879842657130⟩)) (.node (.leaf ⟨[19,28,37,42,198,321,649],0x7ba1690b8c31742864a3501c7904528366c35a4523a59183c20b90281a,0x298769815423029876985143202977698453120297769854321026c798516423026c7985614320290698721543029497581632402949758613420292968721543028b986721543028d9876215430⟩) (.leaf ⟨[11,28,37,70,146,424,624,769],0x9baa090c821751264b64573458536a38276c46187b570689bc9a9abc,0x3fb69587430214229854763210⟩))) (.node (.node (.leaf ⟨[13,22,42,240,321,643],0x8baac99781207b4968365b2514236237450873246958041c7150796ac9ab,0x1dd65981734021dd6598714302212649758032121264978530211bc59836704211bc5983764021174598736402117459876304211f695376804211f6953786402120b958716403220b9587610432⟩) (.leaf ⟨[35,44,81,137,150,261,578,792],0x4baa599783270a1364561530b28b4709375021b281ba760b2c39ca84,0x3ec69381745203d393218754603bf95481763203fa94821765303f49842175630⟩)) (.node (.leaf ⟨[11,28,82,161,292,581,898],0x7bacb9a389078c6b36152458412c3023478591624341702501657ca9ab,0x32c589710624331c58791604322d893817605422d692876154302cc984176053233d9872160543⟩) (.leaf ⟨[14,25,50,97,131,261,464,580,680],0xba319c284ac74969b56234c7639a8526795716b868078b5a9cabc,0x45a7498653210⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[22,42,193,269,561],0x5baa192c8610789086236450b9c94125463ba70372461a731045a820b35428,0xbe43198765200be439187652009175986342010b759286704310b759287640310ac39285476010b759826704310b759827640310ac39825476010b795280467310b795284076310ac93287654010b795820467310b795824076310ac938276540109b983716504209b983761054209b987316504209b9873610542⟩) (.leaf ⟨[7,25,42,82,140,161,276,321,612,898],0x5baa69078347286b8b5c1348ca413bac9c2701c2052096655978,0x0⟩)) (.leaf ⟨[13,22,35,152,224,337,586,804],0xcba019a28137454b6245364c89536b5928a671c97806b789caabc,0x37d791836254037d9718326504⟩)) (.node (.leaf ⟨[19,37,73,198,298,540,896],0xba1496b82573265483564c97456bac93b7c2aa81b560798c879abc,0x24a389217546024a839271564024a89372165402577893216540⟩) (.leaf ⟨[14,37,50,67,137,273,600,900],0xbac49ab89c731645125734c534876359852a948157b67086bca9abc,0x42496832574103f695782614304259863275410⟩))) (.node (.node (.leaf ⟨[21,41,194,332,432,515],0x9ba4b9a7803071586a7c53282473643c250125482315497c160c57869bab,0x1d839285716401d839287561401d839821657401d8398261754018e398725614018e398752164017c987634520117c9876432501⟩) (.leaf ⟨[7,26,49,73,162,196,300,848],0x8ba059c28617343967452c1042a63cb5724c2c17a0930a1cb0a8269b,0x3f289357406123f189274653103f09827465310⟩)) (.node (.leaf ⟨[19,41,69,148,294,456,522],0x1bac49638a4570306176532497421580236592b12816c8b06c15b0c793,0x342659871432032464987532102f7795816243034169287534102ed7984163250335698371542033b69873145202b99874316520⟩) (.leaf ⟨[7,26,41,52,76,194,385,593,802],0x1ba429248c571a06578501834029730646925135613c0379b8abc4,0x45389476503124528945763012⟩)))) (.node (.node (.node (.leaf ⟨[21,38,200,353,402,523],0x1ba4292486c573a0657850483412697312a6927314056133b02c09bb5,0x13c6398547021122591607842313b4918657023122596170843213b49815670321285967108432136928765104311c9867210543⟩) (.leaf ⟨[14,35,73,116,133,273,424,530],0xcba21912833b74436b5c845c78459538ba726b5617986907a6c89abc,0x3b685947326103b574896351203b489547632103a094827635103929843765210⟩)) (.node (.leaf ⟨[13,22,42,193,356,408,515],0xcba019a284147c256a3b56883457c973b84827a56179c69057a869babc,0x2f469584723102f359478630212f469857432102f359746803212f2698754320126b9876354210⟩) (.leaf ⟨[11,28,49,69,134,232,290,594,897],0xba1c9428247a56c73543849c9735a56287c6918b067b8a9abc,0x4338976354021⟩))) (.node (.node (.leaf ⟨[11,21,97,134,424,848],0x2bac593b88673706b1354694ab41369c042b7ac8581a4c609c07a120983b,0x1c7491876532021969852471302115976284301224596874213020a98736520412079876325401⟩) (.leaf ⟨[7,73,98,148,168,273,538,804],0xcba7294382578b986a011b5a14b90431372c98615969034c6c2a025a,0x41489205736413d6791865423041294105738623979318756402⟩)) (.node (.leaf ⟨[13,49,102,193,266,530,900],0xcba109918a27456bc34587c2345876735489a8b2979155607a86cb9abc,0x3083782960541304379826054130f8392706541317983726054135b873961054235a8793610542⟩) (.leaf ⟨[22,25,35,69,164,200,266,368,897],0xba129cb8357486a935c2943a7435867285a56178b8c0679cb9abc,0x460987256430144d98762504314619865741032⟩)))))

private def subTree_29 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,106,404],0x816ba907386b872376154925603504ab5143a974a201b90b14a2ac50b298cc76,0x62769584231006276985423100616398720541061639875420106065798241300627965842310062796854231006169387205410616938754201060675982413006168739024510616873945021060698574231006168793024510616879345021060698754231005f598761430205f576984103205e968375241005e968735241005e986375241005e9867352410⟩) (.leaf ⟨[11,22,49,76,133,321,424,546,720],0x7baa690283857236415a1045c93283c28ab5417286b01bc6c9026a,0x45a8695743021⟩)) (.leaf ⟨[19,28,37,42,193,326,904],0x9baa0914801785643256b4c7345a698273a4c289681ba560798c7b9abc,0x33b798506423133b7985604321361698721543034b968721543036098571064323689875106432⟩)) (.node (.leaf ⟨[42,52,67,133,332,402,537],0xcba0191b8c2476486353254689a34c753b9627571a86907a89acbbc,0x24d7698054213240892176543024c793805612424c798306521423e698754310224b94871653202459821076435⟩) (.leaf ⟨[14,35,69,82,137,180,273,808],0xcba1b9018257c632645b945ca3457638b4927b58167a6708ac899abc,0x41e98517643203ce89476523013f096518473203c49428753610⟩))) (.node (.node (.leaf ⟨[13,19,106,161,262,596],0x8baa596487267010b628495137349561036b4251298921b3370254c0b78a,0x19d8439765210180749836521017a7498652130170639874512019c794865123019a59387462011969543876210193954872631019095487621301639483765210177958742631015d958763241016b9857621430⟩) (.leaf ⟨[11,21,38,82,140,225,312,769],0x6bac89ac89b72130612835b2943c7234a542637051746170564889ab,0x3cc79586142303c779486532013cc79856413203c779846350213a195487632013a19584736021⟩)) (.node (.leaf ⟨[22,37,67,137,280,674,836],0x8ba3b9c082173a3647259c59410236532b4462980c14717046856ac9ab,0x2af49876153202ec984270653129998743165202cb9873261540⟩) (.leaf ⟨[21,41,70,88,138,164,306,449,515],0xcba109ab8c017294636354c3746b45376562879781890a59acabbc,0x445985746032144598756430214448926715430444897126540344389756410324429875641032⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,38,216,864],0x5baa897986b7108064c53c7452616324731205c48021764582304c578b99ab,0xfc69584370210fc69584732010fb69587432100f349876153020f349876510320fc96584370210fc96584732010fb96587432100f394876153020f394876510320f79847165320⟩) (.leaf ⟨[19,28,37,70,137,162,266,321,624,900],0x2ba789108347516b0b5c9346145318aac28613c90b52a79201b5,0x0⟩)) (.leaf ⟨[14,19,73,116,133,289,674,792],0xcba0b92181276436c5b345854c5839ba625b6719879067ac89abc,0x38896328741503849482763510⟩)) (.node (.leaf ⟨[11,21,44,50,198,321,664],0xba8c912832b759364345b6c7a547c4839b7925c671ab5607986a89abc,0x29986971543202988697523041298869753240126d798604532128f6987132540295976804532128a9867154320⟩) (.leaf ⟨[28,35,69,134,265,432,530,616],0xcba0b9198c21743265ca45634a853978256946179b57068978baabcc,0x3fe549876302141b493876521041b9483756201⟩))) (.node (.node (.leaf ⟨[11,21,38,353,408,704],0xcba109218b9b7a467352482435c58367b3627c589451876b9670a8ca9abc,0x1fb32976580411fb32976854011d949861073521d9498617053220c397861540220c397865104217398726154031739872651043⟩) (.leaf ⟨[14,50,67,137,212,261,545,792],0x1ba42924865703c0657385142934a7310592167613028c016ab894bc,0x3e749287635013fe96582743103bd953876420140785932764104038974361520⟩)) (.node (.leaf ⟨[11,28,98,145,292,581,898],0x5ba369718a47286900c519194c0b84b38ac529028621ac8704bba32779,0x32a598710624332158971604232f792817063542ed93817605422cc983276054133f9827160534⟩) (.leaf ⟨[19,37,74,84,134,265,432,552,705],0x1baa299384cb72c653459854b673594627c858167a7908c6a9abbc,0x441869745302145b7695842301⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[11,21,102,416,600],0x6ba2c9348b8570036247b58c04a634136ca18265a9521a7b99701c2a671cb8,0xbb42986370510bb42986735010b021987436500bb49286370510bb49286735010b0291874365009029871654300a6928176543009f928761540309f92876510430a6982176543009f982761540309f9827651043⟩) (.leaf ⟨[14,25,35,69,104,146,276,385,676,834],0xbac29148537ac64395626435c45369a7828b167087bca989abc,0x0⟩)) (.leaf ⟨[7,26,84,97,137,300,674,785],0x1ba429248c573906314785834205730839210a61076b05b612bc4,0x37e798265143037d983176425037c9682745301⟩)) (.node (.leaf ⟨[21,41,67,166,282,385,588],0xba1295c8a437b2469578534c35468ba963ca72b6b1c89078679abc,0x25e926817354025e962871534025c978621435025a937218564025a97328165402599783216540⟩) (.leaf ⟨[7,25,84,97,138,290,556,912],0x7ba839368a87c16b4390545b4342357142a00c1458250716c67989ab,0x42178924653013f29582640731⟩))) (.node (.node (.leaf ⟨[11,82,164,305,456,517],0x1ba58904874370a062725488b4c2963a016c29457c5162ab0270c1356134,0x1b332978654011dc39176084521cb39168754021dd39710684521d939782605411c8398716540219439876205411ab938765410217d9867521043⟩) (.leaf ⟨[13,22,74,97,131,184,273,804],0x1ba429248c57619063587858345a5731039204a610396b07ac241b78,0x3f498327645103f397826154303f097328546103ed9853764120⟩)) (.node (.leaf ⟨[14,19,41,193,354,404,517],0xcba0193b8c237ba4658253475468c483756b99627b571a869078a9cabc,0x3435489671230341594827613033e59486712302cf49378652102d5597482631033c5984671230338698742531033259786314202b79874621530⟩) (.leaf ⟨[21,26,38,41,193,259,332,624,642],0xba53992861573c463b5c4794a62c37a472b98619680ac857b9abc,0x45194382756104519438726510⟩)))) (.node (.node (.node (.leaf ⟨[7,26,224,297,593,900],0x2bac697186475b6c305ba54b9c083ab9472a81c8c17a509190c08416b,0x1372987165403137928175640311f987265104311f8976215043⟩) (.leaf ⟨[7,74,97,137,178,273,300,532],0x8bac495b81a973041623c705b23459235c362580c1791506a47689ab,0x3af96487523103b6839175642039884976352103b289417635203a295318726403939842765130⟩)) (.node (.leaf ⟨[7,26,97,148,300,450,521],0xcba10924839b7ca16432574834567c4836c672b87918a560789a59abbc,0x2f865798134202f769584731202f669758034212d659837640212f569785034212d2598746320129f9587614320⟩) (.leaf ⟨[25,37,70,112,131,266,404,680,833],0xbac19a281c7236b345c654b46397825a571698890789baacbc,0x4348974625301⟩))) (.node (.node (.leaf ⟨[11,21,98,388,680,848],0x3ba1494180b75961805ba54212630489720861621b980ac806a9277acc35,0x1fa2987654103213928716543021a98217564301ca98267154031ca9762851043⟩) (.leaf ⟨[13,82,97,138,180,273,518,808],0x1ba429248c570190653478583415738039257a61036b03286c7ab124,0x400694083751239a593876421041495408367123dd8491765032⟩)) (.node (.leaf ⟨[13,38,49,67,138,212,792],0xcba389408a27b17b6a2615234c834953480726929145c14056c75689ab,0x35889570643122bd8947652310353897426530135898570643122bd9847652310353987426530134a9875260431⟩) (.leaf ⟨[22,25,35,69,164,200,266,624,897],0xbac293b8137476a945c7945a2534768257a56178b8c0689cb9abc,0x4558965741032⟩)))))

private def subTree_30 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[11,21,225,774],0x9ba849678a8750406ba025311c463b27c6302174831248b9751238023014c95b,0x6159487162300615948761320061598471623006159847613200615987416230061598746132006459876214300619548716230061954876132006195847162300619584761320061958741623006195874613200649587621430063985762143005f984762531005f9847652130063987562143005f987462531005f9874652130063987652143005f987642531005f9876452130⟩) (.leaf ⟨[11,28,49,70,133,232,321,546,912],0xba129438ab79c65245936477936a85276c5817696708cbb89aabc,0x4549587246130⟩)) (.leaf ⟨[11,22,49,193,268,676,834],0x3ba109cb84579a9601534824356c243685b97628681a95708697cababc,0x34f579862043130d9538706421364974861053233597843605213699784610532⟩)) (.node (.leaf ⟨[21,26,35,172,193,326,777],0xcba359128037ab4068245b077941c536583a67208b1769604921308,0x250893761542023e892765431023f897326541024f897361542024e697831542024b963871542024896873154202439874216530⟩) (.leaf ⟨[25,38,67,133,176,266,340,616],0xcba0191b8c32745236ca456654a79368725b46179858067989ababcc,0x42097186453203d6958763241041f89274653013b589764153023c59387154620⟩))) (.node (.node (.leaf ⟨[11,28,114,134,289,581],0x8ba3092587017231c649a456cc94b65623894ab472095614b9308a51a01c,0x19f654987320119e759863410219c649875032117f5498673201181795836420117b6958724013173694875031215158974603211979653874120191965872410318d95487603121899584760321166985476032116d985736041215c9857624310⟩) (.leaf ⟨[14,21,41,67,146,228,344,800],0x1baa294b823749c56b3458c4399635b7926a68175b57086cc78a9abc,0x3cd89674503123c889675342103a29758634210⟩)) (.node (.leaf ⟨[21,26,100,168,329,390,515],0x7ba1b963805278a96c334521c5479086013a902482610c8c0ba3a29bb1,0x31065980721342b565987043212fe69138754022d869587032142d8698570234130a6987103254297497865103230796871032542769821703465⟩) (.leaf ⟨[13,22,49,74,162,193,356,408,769],0x1bacb9ac82371546236549243c7935b8526a471856809769bcaabc,0x445982576413044598524176304459876251430⟩)))) (.node (.node (.node (.node (.leaf ⟨[19,37,73,142,368],0x78bba9567821a7902564a96509514c60431281832490430128c3420c8357b6,0x1039876543210102879265143010287962541301028796524310101879321654010289714326501028974136250102897431652010189765432101007982364150100798263451010079832614501007986235410100798362154010079863251400ff9857624310⟩) (.leaf ⟨[7,42,49,73,84,146,268,385,676,834],0xba1b9c284c7536a3459c2543687356c692a61780678ba9b9abc,0x46e9785621430⟩)) (.leaf ⟨[11,69,114,156,161,273,518,808],0x8ba3091c802784916c5a43527466b34c92a65613b7401249c10ba,0x385594278613038994317682503869328765410⟩)) (.node (.leaf ⟨[21,26,38,41,323,396,704],0xba429ab83147356265bc3473465a98c735a8927b5c189680abc679abc,0x29665980734212966598704321293698710543228c968710543229198271043652919872106543⟩) (.leaf ⟨[28,35,69,134,265,368,530,680],0x1ba4292485c5739063478583405732392064a610746b01276c19b53a,0x3fe63987540213f998476153203f98974651302⟩))) (.node (.node (.leaf ⟨[14,19,41,116,133,834],0xcba8b91080172438652354cb72436c493576b8a526b6719856079ca89abc,0x218795826413020d794862531021779485602311696987530421218975826413020d9748625310217974856023116996875304211fd985467023121698573642012159857631420⟩) (.leaf ⟨[11,50,69,134,268,401,545,600],0x4ba6799c80a673506b47152b323482304352460081547190c8579aab,0x3de54897632013ff86953742103be958476320140889643752103db8759360421⟩)) (.node (.leaf ⟨[11,28,81,162,389,582,800],0x7ba4599c8087b516ba6453134629c2638ac41802a39105c20ab7c128b7,0x30029187065432f049287605132b594827605312b382976154032ad98427605313448972160534⟩) (.leaf ⟨[11,28,49,162,193,261,338,518,616],0xba4291b8c35764ac674562347c5739a96284c891680b8a579babc,0x45c853967421045779385264104569548761320⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[14,21,41,195,306],0x426ba9317812a740c46293c50a583467c0b3581975026b9867818950ab32ca,0xc487496532100c487946532100c375984603210c375986430210c276985432100c179681534200c179685143200c079584603210c079586430210c179861534200c179865143200c079854603210c079856430210bf67982540310bf67985204310a196584703210a196587430210a196854703210a196857430210939867254031093986752043109398762540310939876520431⟩) (.leaf ⟨[7,41,81,138,164,274,324,536,610,897],0xcba1092183274b6c645c5348776359a52b6897189068c7b9aabc,0x0⟩)) (.leaf ⟨[41,50,67,92,133,262,650,785],0xcba019528147a3b6c452354698654ca63b7826a97189078cb9abc,0x380798326541037f698735421037b954286731037e954827631037c948326750137c9843276510⟩)) (.node (.leaf ⟨[11,21,102,161,321,658,780],0x2ba859cb8017a306a2635417642109435b2c172859144801035bc96,0x25d937621845025d973268154025b968372145025b9867312540⟩) (.leaf ⟨[14,37,50,67,137,273,660,840],0x9bac19a280c741465235469c3b47763895729a85167b6807b8ca9abc,0x3f196581473203e494287536104259854176320⟩))) (.node (.node (.leaf ⟨[26,105,164,324,401,515],0x8ba659c78090735b6c4465b3794238023758312456231457901c07869cab,0x19831760984521de319786054219837106984521de39187605421de37819065421de38791065421ce36587190421ce387659104218292871654031829821765403⟩) (.leaf ⟨[13,22,42,67,145,289,600,900],0xba1c9a289474b6c52354873945c7539b572a986157c680768ba9abc,0x3f198732546103ee9785364120⟩)) (.node (.leaf ⟨[19,28,37,193,326,424,522],0x7bac291c8a4370a8619054b6948b127013c8b26c261a8340528b6091ac,0x344659870432132d649875321033f69587043212fa69287530412fc798426513033d698570432133369874053212b99875406321⟩) (.leaf ⟨[11,22,44,49,193,261,354,600,642],0xba1292c8334755366b5c8754ac973b646259c891a806a847b9abc,0x45397485163204529548671320⟩)))) (.node (.node (.node (.leaf ⟨[19,37,73,198,298,540],0x4ba1c90183257ab3265483564c79456ba9b3c672ca81b560798879abc,0x13c9876543210136879165243013d8796541320136897615423013d897564312012d7892164350136987651432013d987546321012d879261453012d897621543012a7893216540⟩) (.leaf ⟨[11,21,38,88,97,385,658,780],0x4baa09cb83c71263450152349546c5936b8629c6719b780678a9aabc,0x3a896827534103a896872143503a898627351403a89867241530⟩)) (.node (.leaf ⟨[21,26,35,224,329,390,524],0xba129cb85a374546b26574354678a94c3589827b791c86708ba69cabc,0x2f965980734212ad65897021432cc69587031242e869387541202cc69857013422e869837514022f269871054322a09687105432⟩) (.leaf ⟨[25,42,52,69,134,259,456,594,673],0xcba0192b8c127a463854c5346b753a462578971890689acbabc,0x43495874360214336987541032⟩))) (.node (.node (.leaf ⟨[7,25,98,388,680,848],0x7ba629a184c780621352394a09834a5427bc80261059bccb013894cb672a,0x1d692871654301d692865714031d698217564301d698256174031d696528710431d69568217043⟩) (.leaf ⟨[69,74,148,161,280,290,531,556],0xbacb9218a127653465794c58934a6a5388926761ca670b9789cabbc,0x41581093264753d881904537263d8891045736241192107864533959872106543⟩)) (.node (.leaf ⟨[21,26,35,70,172,385,840],0xba35974861728265235a615846bc099b34728ac91704ac0b92c30b8a1,0x35a784960532132e89376542013547986325410353957831642034d985470632134b9875326410⟩) (.leaf ⟨[26,49,73,100,134,259,424,517,720],0xcba109218ca27346b93548943783b4527a956178a670c5869bcabc,0x46149872563104619486527130⟩)))))

private def subTree_31 : BTree Row :=
  .node (.node (.node (.node (.node (.node (.leaf ⟨[7,25,106,900],0x6bac593c8817a2680b4051239b40123c57324c1925678041765823045678a9ab,0x6569847125300604982765310065698741253006049872653100634987625301065968471253006094827653100659687412530060948726531006394876253010659864712530060984276531006598674125300609847265310063984762530106487649250310648769425031⟩) (.leaf ⟨[14,25,84,98,131,261,432,545,712],0xba1c9a18b427236494535477936a8624b7581679670c58c9ababc,0x45a53986742014555987624301⟩)) (.leaf ⟨[21,26,35,73,134,300,960],0x9ba019ab8247326835b64764538a9c536a482ab6c175857086bc799abc,0x36a897632541036898673154023689876314520⟩)) (.node (.leaf ⟨[7,25,50,196,330,556,897],0xcba5796280472368195b27804a19b9b3c7625c451caa804c3401329,0x24c698270543124e948761503223b9874265310⟩) (.leaf ⟨[19,38,69,137,289,344,522,660],0xcba1590184a27c346b523564c5b4a96387926c87156968078a79babc,0x41f68942753103d083297645013fb98542763103c68932765410⟩))) (.node (.node (.leaf ⟨[7,26,41,209,324,674],0x3bac897480a27c49612b51396423c503724c61235478051971c0566a89ab,0x19f859671340219d739856041219b6498573210155798365042117a5986734012172498756102318a94387605211869687214530165984765103215d9876425031⟩) (.leaf ⟨[13,22,35,120,193,266,420,529],0x4ba129298303789765a3c5b8b45960345a52c0581024c107a1cb2938,0x3d286957423103d179586413203d078596342013cf79856431203ce7895634201⟩)) (.node (.leaf ⟨[11,21,112,140,290,582,897],0x5ba649cb8ac710692795b60247a841327b85372519815b2304a1a00c6c,0x30858791604232b4597861034228694826705132d792786104532989827615403⟩) (.leaf ⟨[26,44,49,73,131,212,261,354,518],0xcba019428334759ab6c2354c7546b58376a9628916708a7c8b9abc,0x43f954876321044786975142304468697450231447896715432044689675403214429548761320⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,22,35,209,778],0x4ba0c9a182b7ac356b4125634783456c96358ba782456a95918c6708b79abc,0x10779682543101006958743021107798625431010069857430211066987325401105679835401210797682543101009658743021107978625431010096857430211069687325401105769835401210687693524101059867345021106879635241010598763450211049876531420⟩) (.leaf ⟨[19,28,37,70,137,162,266,368,577,900],0xba1292b8347ac6593545946a45378c86267187806cb7ab99abc,0x46e8967352410⟩)) (.leaf ⟨[11,21,44,50,198,344,385,609],0x2ba13951823475cb67c536a846c4538b9627c671ab8904a789abc,0x38a869752314038a869753241038a896751423038a8967541320⟩)) (.node (.leaf ⟨[13,22,35,81,138,228,312],0x401ba9c0b812473253649bc5a354c86a3b7962a68715c57806b7899abc,0x29e985764320129e987563421029d987654302129c976853420129c978654321029b895760431229a895764321029b897564032129a897563420127198576432102719875634201⟩) (.leaf ⟨[19,28,37,42,73,134,368,897],0x2ba1c9768307416099b5a858436673814052ba883179ac902cc5219b,0x3ee89764520313ee8976542301⟩))) (.node (.node (.leaf ⟨[14,21,41,114,131,833],0x1ba32923860784cb6aa45b9c5c46198630754b0724b196451a67805b01ac,0x18f794826351018f79486253102097938561420209793865412016c698725413016c698752143018f974826351018f97486253102099738561420209973865412016c968725413016c96875214301e298436715201e2984376512021698473651202169847631520⟩) (.leaf ⟨[7,25,97,146,172,266,580,816],0x6ba0193089b735846c2c351849a23c57c2a545160b27081c2b70aab3,0x3eb693874521040097528643103bf9648753210⟩)) (.node (.leaf ⟨[11,52,98,145,325,646,776],0xbac191c8a9753465c82536423467945367a87b295719a68079b8abbcc,0x32729816075432ee289716543032792180675342ee8279615403280982476053133a892716053433a9872610543⟩) (.leaf ⟨[26,49,73,100,131,261,424,518,720],0xba129c38aac7956b795427495b373425a986157a680c8b679cabc,0x4559482765310⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[7,26,100,169,337],0x48bba9607801a792536496253a71430584310135246b77c0152b43960cb86a,0xc998765432100c886950742310c886974503210c785934670210c785967342010c889605472310c889647053210c789543760210c789576432010c679815604320c578916453020c678951064320c579861543020c578945160320c579854610320a296453870210a296487532010a194871653020a194865710320a198417563020a19845617032⟩) (.leaf ⟨[19,37,74,140,193,265,340,418,518,560],0xcba1090b8c21743265a45c534b45367a96289168078a679acbbc,0x0⟩)) (.leaf ⟨[7,81,98,137,180,268,538,801],0x1ba429248c570630651278593458734059217a61036c03cba99b4,0x3818931765420380698275413037d962187543037b9538674210⟩)) (.node (.leaf ⟨[21,26,38,41,195,332,624],0x4ba109318223745cb67c5468549aa836c9628b5917c670ab3789abc,0x260987654321025f879634210525f879643215025f897634052125f897643502125f987605342125f9876504321⟩) (.leaf ⟨[7,25,84,97,138,290,688,780],0xcba8094982b7a716b249356243583c2352040413581704566c7989ab,0x423789246530141297814563203e69438765210⟩))) (.node (.node (.leaf ⟨[22,25,35,69,172,778],0x4ba829218a5763976502765bc408439cb1cb3a592c6601bc3c0ab440892a,0x1e689746531201a179685043211a479685432101e579851643201e4798560423116169873054211e698746531201a197685043211a497685432101e597851643201e4978560423116196873054211e398756042311e298756432011e19876315420⟩) (.leaf ⟨[11,28,50,69,134,289,657,840],0xba1c9a283b7c94652354686549c563a987265c48156b79078b9aabc,0x3f369872540313f298653742103ef9867450321⟩)) (.node (.leaf ⟨[26,35,69,145,360,390,524],0xcba529718a9b7140638345822340ba6063a182a9a71c2850694b0cc7b8,0x345657980342132554978631202f77932865140339793826541034069728045312e7698275340133469783045212b89876315042⟩) (.leaf ⟨[7,41,50,74,81,156,385,736,772],0x7ba2499c860732678b5153460c635b0825345136ba10bac218a27c,0x0⟩)))) (.node (.node (.node (.leaf ⟨[13,19,97,202,294,660],0x1ba4292483c570a0651785628347c19731605692356103b0751acb428,0x13b8791465320137879564123013e8697534210131798526134013d9538764210134978251643012e978562143012b9876321540⟩) (.leaf ⟨[11,21,82,140,224,289,550,792],0xbacb9218127454365b3458c4699538b692c77619b57068978acaabc,0x3b479186532403b479816354203ab94286735013ab9482637051⟩)) (.node (.leaf ⟨[11,49,82,140,294,449,517],0x4ba27930819b75896bc6534a034c56653a7209ac20b521407106c9878b,0x2fb54987163202b354789613202e859482761302fa594871632029759378642102e869841573202d659748613202d259783614202f359786214302a2957862143026c9874361520⟩) (.leaf ⟨[25,42,76,131,180,261,338,518,609],0xcba019328a237564b6c645ca54b5637988729817908c7b9aabc,0x4326549873210433549687013243359486703124339548760321⟩))) (.node (.node (.leaf ⟨[7,58,73,145,289,452],0xc01ba990a813472536a9c56472543c84635c46728a957816a968b0b79abc,0x226923841675022692834617502269287465310226932814675022698236417502269827645310226938216475022698326147502269872654310226946528713022696458271302269654872130⟩) (.leaf ⟨[7,82,97,140,265,308,554,656],0x9ba8592781307b5b60a9a65c7140c37a1423842168680cab2b0951c7,0x41573918654203d4498175603241393108764523999318765402⟩)) (.node (.leaf ⟨[13,38,49,67,138,404,600],0x9baa09cb82037c21635125348c654743598726a48176c56087bb9a9abc,0x35c9876054312343987654320132f879654321035989570643122c28947652310356987426530134c96782504313558963275401⟩) (.leaf ⟨[19,37,84,104,138,265,432,518,705],0xcba109018ca27246b3856734b653784726c956179a890589abcabc,0x44d59867104324579582763401⟩)))))

def rowsTree : BTree Row :=
  .node (.node (.node (.node (.node (subTree_0) (subTree_16)) (.node (subTree_8) (subTree_24))) (.node (.node (subTree_4) (subTree_20)) (.node (subTree_12) (subTree_28)))) (.node (.node (.node (subTree_2) (subTree_18)) (.node (subTree_10) (subTree_26))) (.node (.node (subTree_6) (subTree_22)) (.node (subTree_14) (subTree_30))))) (.node (.node (.node (.node (subTree_1) (subTree_17)) (.node (subTree_9) (subTree_25))) (.node (.node (subTree_5) (subTree_21)) (.node (subTree_13) (subTree_29)))) (.node (.node (.node (subTree_3) (subTree_19)) (.node (subTree_11) (subTree_27))) (.node (.node (subTree_7) (subTree_23)) (.node (subTree_15) (subTree_31)))))



set_option maxHeartbeats 128000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx rowsTree idx = true) := PLift.up (by
  have checked_part_0 : checkRange rowsTree 0 32 = true := by decide +kernel
  have checked_part_1 : checkRange rowsTree 32 32 = true := by decide +kernel
  have checked_part_2 : checkRange rowsTree 64 32 = true := by decide +kernel
  have checked_part_3 : checkRange rowsTree 96 32 = true := by decide +kernel
  have checked_part_4 : checkRange rowsTree 128 32 = true := by decide +kernel
  have checked_part_5 : checkRange rowsTree 160 32 = true := by decide +kernel
  have checked_part_6 : checkRange rowsTree 192 32 = true := by decide +kernel
  have checked_part_7 : checkRange rowsTree 224 32 = true := by decide +kernel
  have checked_part_8 : checkRange rowsTree 256 32 = true := by decide +kernel
  have checked_part_9 : checkRange rowsTree 288 32 = true := by decide +kernel
  have checked_part_10 : checkRange rowsTree 320 32 = true := by decide +kernel
  have checked_part_11 : checkRange rowsTree 352 32 = true := by decide +kernel
  have checked_part_12 : checkRange rowsTree 384 32 = true := by decide +kernel
  have checked_part_13 : checkRange rowsTree 416 32 = true := by decide +kernel
  have checked_part_14 : checkRange rowsTree 448 32 = true := by decide +kernel
  have checked_part_15 : checkRange rowsTree 480 32 = true := by decide +kernel
  have checked_part_16 : checkRange rowsTree 512 32 = true := by decide +kernel
  have checked_part_17 : checkRange rowsTree 544 32 = true := by decide +kernel
  have checked_part_18 : checkRange rowsTree 576 32 = true := by decide +kernel
  have checked_part_19 : checkRange rowsTree 608 32 = true := by decide +kernel
  have checked_part_20 : checkRange rowsTree 640 32 = true := by decide +kernel
  have checked_part_21 : checkRange rowsTree 672 32 = true := by decide +kernel
  have checked_part_22 : checkRange rowsTree 704 32 = true := by decide +kernel
  have checked_part_23 : checkRange rowsTree 736 32 = true := by decide +kernel
  have checked_part_24 : checkRange rowsTree 768 32 = true := by decide +kernel
  have checked_part_25 : checkRange rowsTree 800 32 = true := by decide +kernel
  have checked_part_26 : checkRange rowsTree 832 32 = true := by decide +kernel
  have checked_part_27 : checkRange rowsTree 864 32 = true := by decide +kernel
  have checked_part_28 : checkRange rowsTree 896 32 = true := by decide +kernel
  have checked_part_29 : checkRange rowsTree 928 32 = true := by decide +kernel
  have checked_part_30 : checkRange rowsTree 960 32 = true := by decide +kernel
  have checked_part_31 : checkRange rowsTree 992 32 = true := by decide +kernel
  have checked_part_32 : checkRange rowsTree 1024 32 = true := by decide +kernel
  have checked_part_33 : checkRange rowsTree 1056 32 = true := by decide +kernel
  have checked_part_34 : checkRange rowsTree 1088 32 = true := by decide +kernel
  have checked_part_35 : checkRange rowsTree 1120 18 = true := by decide +kernel
  intro idx hidx
  change idx < 1138 at hidx
  by_cases h_0_18 : idx < 576
  ·
    by_cases h_0_9 : idx < 288
    ·
      by_cases h_0_4 : idx < 128
      ·
        by_cases h_0_2 : idx < 64
        ·
          by_cases h_0_1 : idx < 32
          ·
            exact checkRange_mem checked_part_0 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_1 (by omega) (by omega)
        ·
          by_cases h_2_3 : idx < 96
          ·
            exact checkRange_mem checked_part_2 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_3 (by omega) (by omega)
      ·
        by_cases h_4_6 : idx < 192
        ·
          by_cases h_4_5 : idx < 160
          ·
            exact checkRange_mem checked_part_4 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_5 (by omega) (by omega)
        ·
          by_cases h_6_7 : idx < 224
          ·
            exact checkRange_mem checked_part_6 (by omega) (by omega)
          ·
            by_cases h_7_8 : idx < 256
            ·
              exact checkRange_mem checked_part_7 (by omega) (by omega)
            ·
              exact checkRange_mem checked_part_8 (by omega) (by omega)
    ·
      by_cases h_9_13 : idx < 416
      ·
        by_cases h_9_11 : idx < 352
        ·
          by_cases h_9_10 : idx < 320
          ·
            exact checkRange_mem checked_part_9 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_10 (by omega) (by omega)
        ·
          by_cases h_11_12 : idx < 384
          ·
            exact checkRange_mem checked_part_11 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_12 (by omega) (by omega)
      ·
        by_cases h_13_15 : idx < 480
        ·
          by_cases h_13_14 : idx < 448
          ·
            exact checkRange_mem checked_part_13 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_14 (by omega) (by omega)
        ·
          by_cases h_15_16 : idx < 512
          ·
            exact checkRange_mem checked_part_15 (by omega) (by omega)
          ·
            by_cases h_16_17 : idx < 544
            ·
              exact checkRange_mem checked_part_16 (by omega) (by omega)
            ·
              exact checkRange_mem checked_part_17 (by omega) (by omega)
  ·
    by_cases h_18_27 : idx < 864
    ·
      by_cases h_18_22 : idx < 704
      ·
        by_cases h_18_20 : idx < 640
        ·
          by_cases h_18_19 : idx < 608
          ·
            exact checkRange_mem checked_part_18 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_19 (by omega) (by omega)
        ·
          by_cases h_20_21 : idx < 672
          ·
            exact checkRange_mem checked_part_20 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_21 (by omega) (by omega)
      ·
        by_cases h_22_24 : idx < 768
        ·
          by_cases h_22_23 : idx < 736
          ·
            exact checkRange_mem checked_part_22 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_23 (by omega) (by omega)
        ·
          by_cases h_24_25 : idx < 800
          ·
            exact checkRange_mem checked_part_24 (by omega) (by omega)
          ·
            by_cases h_25_26 : idx < 832
            ·
              exact checkRange_mem checked_part_25 (by omega) (by omega)
            ·
              exact checkRange_mem checked_part_26 (by omega) (by omega)
    ·
      by_cases h_27_31 : idx < 992
      ·
        by_cases h_27_29 : idx < 928
        ·
          by_cases h_27_28 : idx < 896
          ·
            exact checkRange_mem checked_part_27 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_28 (by omega) (by omega)
        ·
          by_cases h_29_30 : idx < 960
          ·
            exact checkRange_mem checked_part_29 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_30 (by omega) (by omega)
      ·
        by_cases h_31_33 : idx < 1056
        ·
          by_cases h_31_32 : idx < 1024
          ·
            exact checkRange_mem checked_part_31 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_32 (by omega) (by omega)
        ·
          by_cases h_33_34 : idx < 1088
          ·
            exact checkRange_mem checked_part_33 (by omega) (by omega)
          ·
            by_cases h_34_35 : idx < 1120
            ·
              exact checkRange_mem checked_part_34 (by omega) (by omega)
            ·
              exact checkRange_mem checked_part_35 (by omega) (by omega)
)
private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx rowsTree idx = true := all_rows_checked_wrap.down


private theorem init_row_int : (rowsTree.get? 0).map Row.blocks = some [15, 113] := by decide
private theorem init_row_disj : (rowsTree.get? 1).map Row.blocks = some [15, 240] := by decide

private theorem card_interval_eq (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ 13) :
    (Finset.univ.filter (fun i : Fin 13 => lo ≤ i.val ∧ i.val < hi)).card = hi - lo := by
  have heq : Finset.univ.filter (fun i : Fin 13 => lo ≤ i.val ∧ i.val < hi) =
      (Finset.univ.filter (fun i : Fin 13 => i.val < hi)) \
      (Finset.univ.filter (fun i : Fin 13 => i.val < lo)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; omega
  have hsub : Finset.univ.filter (fun i : Fin 13 => i.val < lo) ⊆
      Finset.univ.filter (fun i : Fin 13 => i.val < hi) := by
    intro i hi'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢; omega
  rw [heq, card_sdiff_sub hsub, card_prefix_eq hi hhi, card_prefix_eq lo (by omega)]

private theorem relabel_two_blocks_w10 (W b1 b2 : Finset (Fin 13))
    (hW : W.card = 10) (hb1W : b1 ⊆ W) (hb2W : b2 ⊆ W)
    (hb1c : b1.card = 4) (hb2c : b2.card = 4) (hint : (b1 ∩ b2).card ≤ 1) :
    ∃ e : Fin 13 ≃ Fin 13,
      (∀ x ∈ W, (e x).val < 10) ∧
      b1.map e.toEmbedding = decode13 15 ∧
      (b2.map e.toEmbedding = decode13 113 ∨ b2.map e.toEmbedding = decode13 240) := by
  let k := (b1 ∩ b2).card
  have hk_le : k ≤ 1 := hint
  let A0 := b1 ∩ b2
  let A1 := b1 \ b2
  let A2 := b2 \ b1
  let A3 := W \ (b1 ∪ b2)
  let A4 := Finset.univ \ W
  have hA0 : A0.card = k := rfl
  have hA1 : A1.card = 4 - k := by
    have h := Finset.card_sdiff_add_card_inter b1 b2
    change A1.card + k = b1.card at h; omega
  have hA2 : A2.card = 4 - k := by
    have h := Finset.card_sdiff_add_card_inter b2 b1
    rw [Finset.inter_comm] at h
    change A2.card + k = b2.card at h; omega
  have hunion_sub : b1 ∪ b2 ⊆ W := Finset.union_subset hb1W hb2W
  have hunion_card : (b1 ∪ b2).card = 8 - k := by
    have h := Finset.card_union_add_card_inter b1 b2
    change (b1 ∪ b2).card + k = b1.card + b2.card at h; omega
  have hA3 : A3.card = 2 + k := by
    change (W \ (b1 ∪ b2)).card = 2 + k
    rw [card_sdiff_sub hunion_sub, hW, hunion_card]; omega
  have hA4 : A4.card = 3 := by
    change (Finset.univ \ W).card = 3
    rw [card_sdiff_sub (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin, hW]
  let P0 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < k)
  let P1 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => k ≤ i.val ∧ i.val < 4)
  let P2 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => 4 ≤ i.val ∧ i.val < 8 - k)
  let P3 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => 8 - k ≤ i.val ∧ i.val < 10)
  let P4 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => 10 ≤ i.val ∧ i.val < 13)
  have hP0 : P0.card = k := card_prefix_eq k (by omega)
  have hP1 : P1.card = 4 - k := card_interval_eq k 4 (by omega) (by decide)
  have hP2 : P2.card = 4 - k := by
    change (Finset.univ.filter (fun i : Fin 13 => 4 ≤ i.val ∧ i.val < 8 - k)).card = 4 - k
    rw [card_interval_eq 4 (8 - k) (by omega) (by omega)]; omega
  have hP3 : P3.card = 2 + k := by
    change (Finset.univ.filter (fun i : Fin 13 => 8 - k ≤ i.val ∧ i.val < 10)).card = 2 + k
    rw [card_interval_eq (8 - k) 10 (by omega) (by decide)]; omega
  have hP4 : P4.card = 3 := card_interval_eq 10 13 (by decide) (by decide)
  have e0 : ↥A0 ≃ ↥P0 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hA0, hP0])
  have e1 : ↥A1 ≃ ↥P1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hA1, hP1])
  have e2 : ↥A2 ≃ ↥P2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hA2, hP2])
  have e3 : ↥A3 ≃ ↥P3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hA3, hP3])
  have e4 : ↥A4 ≃ ↥P4 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hA4, hP4])
  let bucket : Fin 13 → Nat := fun i =>
    if i.val < k then 0 else if i.val < 4 then 1 else if i.val < 8 - k then 2 else if i.val < 10 then 3 else 4
  have hb0 : ∀ u : ↥P0, bucket u.val = 0 := fun u => by
    have := (Finset.mem_filter.mp u.property).2; simp only [bucket]; split_ifs; omega
  have hb1 : ∀ u : ↥P1, bucket u.val = 1 := fun u => by
    have := (Finset.mem_filter.mp u.property).2; simp only [bucket]; split_ifs <;> omega
  have hb2 : ∀ u : ↥P2, bucket u.val = 2 := fun u => by
    have := (Finset.mem_filter.mp u.property).2; simp only [bucket]; split_ifs <;> omega
  have hb3 : ∀ u : ↥P3, bucket u.val = 3 := fun u => by
    have := (Finset.mem_filter.mp u.property).2; simp only [bucket]; split_ifs <;> omega
  have hb4 : ∀ u : ↥P4, bucket u.val = 4 := fun u => by
    have := (Finset.mem_filter.mp u.property).2; simp only [bucket]; split_ifs <;> omega
  have hA4_of : ∀ x, x ∉ A0 → x ∉ A1 → x ∉ A2 → x ∉ A3 → x ∈ A4 := by
    intro x h0 h1 h2 h3
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxW => ?_⟩
    by_cases h1m : x ∈ b1
    · by_cases h2m : x ∈ b2
      · exact h0 (Finset.mem_inter.mpr ⟨h1m, h2m⟩)
      · exact h1 (Finset.mem_sdiff.mpr ⟨h1m, h2m⟩)
    · by_cases h2m : x ∈ b2
      · exact h2 (Finset.mem_sdiff.mpr ⟨h2m, h1m⟩)
      · exact h3 (Finset.mem_sdiff.mpr ⟨hxW, fun hu => (Finset.mem_union.mp hu).elim h1m h2m⟩)
  let f : Fin 13 → Fin 13 := fun x =>
    if h0 : x ∈ A0 then (e0 ⟨x, h0⟩).val
    else if h1 : x ∈ A1 then (e1 ⟨x, h1⟩).val
    else if h2 : x ∈ A2 then (e2 ⟨x, h2⟩).val
    else if h3 : x ∈ A3 then (e3 ⟨x, h3⟩).val
    else (e4 ⟨x, hA4_of x h0 h1 h2 h3⟩).val
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hbk := congrArg bucket hxy
    simp only [f] at hxy hbk
    split_ifs at hxy hbk
    all_goals first
      | exact congrArg Subtype.val (e0.injective (Subtype.ext hxy))
      | exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
      | exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      | exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
      | exact congrArg Subtype.val (e4.injective (Subtype.ext hxy))
      | (simp only [hb0, hb1, hb2, hb3, hb4] at hbk; omega)
  let e : Fin 13 ≃ Fin 13 := Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  have he_eq : ∀ x, e x = f x := fun _ => rfl
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x hxW
    rw [he_eq]; simp only [f]
    split_ifs with h0 h1 h2 h3
    · have := (Finset.mem_filter.mp (e0 ⟨x, h0⟩).property).2; omega
    · have := (Finset.mem_filter.mp (e1 ⟨x, h1⟩).property).2; omega
    · have := (Finset.mem_filter.mp (e2 ⟨x, h2⟩).property).2; omega
    · have := (Finset.mem_filter.mp (e3 ⟨x, h3⟩).property).2; omega
    · exact absurd hxW (Finset.mem_sdiff.mp (hA4_of x h0 h1 h2 h3)).2
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have hlt4 : (e x).val < 4 := by
        rw [he_eq]; simp only [f]
        by_cases h2m : x ∈ b2
        · have h0 : x ∈ A0 := Finset.mem_inter.mpr ⟨hx, h2m⟩
          rw [dif_pos h0]; have := (Finset.mem_filter.mp (e0 ⟨x, h0⟩).property).2; omega
        · have h0 : x ∉ A0 := fun hm => h2m (Finset.mem_inter.mp hm).2
          have h1 : x ∈ A1 := Finset.mem_sdiff.mpr ⟨hx, h2m⟩
          rw [dif_neg h0, dif_pos h1]; have := (Finset.mem_filter.mp (e1 ⟨x, h1⟩).property).2; omega
      have h15 : ∀ z : Fin 13, z.val < 4 → (15 : Nat).testBit z.val = true := by decide
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h15 (e x) hlt4⟩
    · have hc15 : (decode13 15).card = 4 := by
        rw [← count13_encode13, encode13_decode13 (by decide : 15 < 8192)]; decide
      rw [Finset.card_map, hb1c, hc15]
  · have hk01 : k = 1 ∨ k = 0 := by omega
    rcases hk01 with hk1 | hk0
    · left
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        have hmem : (e x).val = 0 ∨ (4 ≤ (e x).val ∧ (e x).val < 7) := by
          rw [he_eq]; simp only [f]
          by_cases h1m : x ∈ b1
          · have h0 : x ∈ A0 := Finset.mem_inter.mpr ⟨h1m, hx⟩
            rw [dif_pos h0]; have := (Finset.mem_filter.mp (e0 ⟨x, h0⟩).property).2; omega
          · have h0 : x ∉ A0 := fun hm => h1m (Finset.mem_inter.mp hm).1
            have h1 : x ∉ A1 := fun hm => h1m (Finset.mem_sdiff.mp hm).1
            have h2 : x ∈ A2 := Finset.mem_sdiff.mpr ⟨hx, h1m⟩
            rw [dif_neg h0, dif_neg h1, dif_pos h2]
            have := (Finset.mem_filter.mp (e2 ⟨x, h2⟩).property).2; omega
        have h113 : ∀ z : Fin 13, (z.val = 0 ∨ (4 ≤ z.val ∧ z.val < 7)) → (113 : Nat).testBit z.val = true := by decide
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h113 (e x) hmem⟩
      · have hc113 : (decode13 113).card = 4 := by
          rw [← count13_encode13, encode13_decode13 (by decide : 113 < 8192)]; decide
        rw [Finset.card_map, hb2c, hc113]
    · right
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        have hmem : 4 ≤ (e x).val ∧ (e x).val < 8 := by
          rw [he_eq]; simp only [f]
          have h1m : x ∉ b1 := by
            intro hm
            have : 0 < k := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hm, hx⟩⟩
            omega
          have h0 : x ∉ A0 := fun hm => h1m (Finset.mem_inter.mp hm).1
          have h1 : x ∉ A1 := fun hm => h1m (Finset.mem_sdiff.mp hm).1
          have h2 : x ∈ A2 := Finset.mem_sdiff.mpr ⟨hx, h1m⟩
          rw [dif_neg h0, dif_neg h1, dif_pos h2]
          have := (Finset.mem_filter.mp (e2 ⟨x, h2⟩).property).2; omega
        have h240 : ∀ z : Fin 13, (4 ≤ z.val ∧ z.val < 8) → (240 : Nat).testBit z.val = true := by decide
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h240 (e x) hmem⟩
      · have hc240 : (decode13 240).card = 4 := by
          rw [← count13_encode13, encode13_decode13 (by decide : 240 < 8192)]; decide
        rw [Finset.card_map, hb2c, hc240]

theorem solve_w10_H3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro L hsize hlin _hcov _hcore _h14 _hL3 hle4 h4ge2 _h3meet hw10
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let W := L3.biUnion id
  have hW_card : W.card = 10 := hw10
  obtain ⟨b1, hb1m, b2, hb2m, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.filter fun b => b.card = 4).card)
  have hb1_L : b1 ∈ L := (Finset.mem_filter.mp hb1m).1
  have hb1_c : b1.card = 4 := (Finset.mem_filter.mp hb1m).2
  have hb2_L : b2 ∈ L := (Finset.mem_filter.mp hb2m).1
  have hb2_c : b2.card = 4 := (Finset.mem_filter.mp hb2m).2
  have hb1_sub : b1 ⊆ W := Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨hb1_L, by omega⟩)
  have hb2_sub : b2 ⊆ W := Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨hb2_L, by omega⟩)
  obtain ⟨e, heW, hb1_eq, hb2_cases⟩ :=
    relabel_two_blocks_w10 W b1 b2 hw10 hb1_sub hb2_sub hb1_c hb2_c (hlin b1 hb1_L b2 hb2_L hb12)
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1.pullback_coloring L e ?_
  let L' := L.image (Finset.map e.toEmbedding)
  let J := L'.filter (fun b => 3 ≤ b.card)
  let b1' := b1.map e.toEmbedding
  let b2' := b2.map e.toEmbedding
  let J0 : Finset (Finset (Fin 13)) := {b1', b2'}
  have hb1'_J : b1' ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨b1, hb1_L, rfl⟩, by simp only [b1', Finset.card_map]; omega⟩
  have hb2'_J : b2' ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨b2, hb2_L, rfl⟩, by simp only [b2', Finset.card_map]; omega⟩
  have hJ0_sub : J0 ⊆ J := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hb1'_J
    · rw [Finset.mem_singleton.mp hx2]; exact hb2'_J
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
    obtain ⟨hbL', hb3'⟩ := Finset.mem_filter.mp hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hbL'
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    have hb₀3 : 3 ≤ b₀.card := by simpa using hb3'
    have hx₀W : x₀ ∈ W := Finset.mem_biUnion.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hb₀3⟩, hx₀⟩
    exact heW x₀ hx₀W
  have hJ_max4 : ∀ B ∈ J \ J0, B.card ≤ 4 := by
    intro B hB
    obtain ⟨hBL', _⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hBL'
    rw [Finset.card_map]; exact hle4 B₀ hB₀
  have hJ_ge : ∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card := by
    intro B hB U hU
    have hle := hJ_max4 B hB
    have hUc : U.card = 4 := by
      rcases Finset.mem_insert.mp hU with rfl | hU2
      · simp only [b1', Finset.card_map, hb1_c]
      · rw [Finset.mem_singleton.mp hU2]; simp only [b2', Finset.card_map, hb2_c]
    omega
  have hreach : ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : rowsTree.get? idx = some row)
      (g : Fin 13 ≃ Fin 13), stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) := by
    rcases hb2_cases with h113 | h240
    · have hst : stateOf13 [15, 113] = J0 := by
        simp [stateOf13, J0, b1', b2', hb1_eq, h113]
      obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
        reaches_descending_from_seed (by decide : 0 < rowsCount) init_row_int all_rows_checked
          J J0 hJ0_sub hst hJ_ge hJ_large hJ_max4 hJ_dom hJ_lin
      exact ⟨idx, hidx, row, hget, g, hsg⟩
    · have hst : stateOf13 [15, 240] = J0 := by
        simp [stateOf13, J0, b1', b2', hb1_eq, h240]
      obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
        reaches_descending_from_seed (by decide : 1 < rowsCount) init_row_disj all_rows_checked
          J J0 hJ0_sub hst hJ_ge hJ_large hJ_max4 hJ_dom hJ_lin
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


end E19Cert13_w10_H3

open E19Cert13_w10_H3 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := solve_w10_H3
