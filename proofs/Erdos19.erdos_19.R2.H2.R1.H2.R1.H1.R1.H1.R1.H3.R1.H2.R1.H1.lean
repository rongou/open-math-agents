import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
Step proof for Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1 (n = 13, |⋃ L₃| ≤ 9).
-/

open Finset
open scoped Classical

namespace E19Cert13_H1_w9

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

theorem encode13_lt_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 9) :
    encode13 A < 512 := by
  change encode13 A < 2 ^ 9
  induction A using Finset.induction_on with
  | empty => simp [encode13]
  | @insert a A ha ih =>
    rw [show encode13 (insert a A) = 2 ^ a.val ||| encode13 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

theorem decode13_dom {mask : Nat} (hlt : mask < 512) :
    ∀ x ∈ decode13 mask, x.val < 9 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ x.val)))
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

def candList : List Nat := [511,255,383,447,479,495,503,507,509,510,127,191,319,223,351,415,239,367,431,463,247,375,439,471,487,251,379,443,475,491,499,253,381,445,477,493,501,505,254,382,446,478,494,502,506,508,63,95,159,287,111,175,303,207,335,399,119,183,311,215,343,407,231,359,423,455,123,187,315,219,347,411,235,363,427,459,243,371,435,467,483,125,189,317,221,349,413,237,365,429,461,245,373,437,469,485,249,377,441,473,489,497,126,190,318,222,350,414,238,366,430,462,246,374,438,470,486,250,378,442,474,490,498,252,380,444,476,492,500,504,31,47,79,143,271,55,87,151,279,103,167,295,199,327,391,59,91,155,283,107,171,299,203,331,395,115,179,307,211,339,403,227,355,419,451,61,93,157,285,109,173,301,205,333,397,117,181,309,213,341,405,229,357,421,453,121,185,313,217,345,409,233,361,425,457,241,369,433,465,481,62,94,158,286,110,174,302,206,334,398,118,182,310,214,342,406,230,358,422,454,122,186,314,218,346,410,234,362,426,458,242,370,434,466,482,124,188,316,220,348,412,236,364,428,460,244,372,436,468,484,248,376,440,472,488,496,15,23,39,71,135,263,27,43,75,139,267,51,83,147,275,99,163,291,195,323,387,29,45,77,141,269,53,85,149,277,101,165,293,197,325,389,57,89,153,281,105,169,297,201,329,393,113,177,305,209,337,401,225,353,417,449,30,46,78,142,270,54,86,150,278,102,166,294,198,326,390,58,90,154,282,106,170,298,202,330,394,114,178,306,210,338,402,226,354,418,450,60,92,156,284,108,172,300,204,332,396,116,180,308,212,340,404,228,356,420,452,120,184,312,216,344,408,232,360,424,456,240,368,432,464,480,7,11,19,35,67,131,259,13,21,37,69,133,261,25,41,73,137,265,49,81,145,273,97,161,289,193,321,385,14,22,38,70,134,262,26,42,74,138,266,50,82,146,274,98,162,290,194,322,386,28,44,76,140,268,52,84,148,276,100,164,292,196,324,388,56,88,152,280,104,168,296,200,328,392,112,176,304,208,336,400,224,352,416,448]

set_option maxHeartbeats 16000000 in
theorem mem_candList (x : Nat) (hlt : x < 512) (h3 : 3 ≤ count13 x) (hmax : count13 x ≤ 9) :
    x ∈ candList := by
  have hall : (List.range 512).all
      (fun t => !(3 ≤ count13 t && count13 t ≤ 9) || candList.contains t) = true := by
    decide +kernel
  have hx := List.all_eq_true.mp hall x (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.contains_iff_mem] at hx
  rcases hx with (h | h) | h
  · exact absurd h3 h
  · exact absurd hmax h
  · exact h

/- Relabeling Helpers on Fin 13 -/

theorem card_prefix_eq (k : Nat) (hk : k ≤ 13) :
    (Finset.univ.filter (fun i : Fin 13 => i.val < k)).card = k := by
  interval_cases k <;> decide

theorem card_le_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 9) :
    A.card ≤ 9 := by
  have hsub : A ⊆ Finset.univ.filter (fun i : Fin 13 => i.val < 9) :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom x hx⟩
  calc A.card ≤ (Finset.univ.filter (fun i : Fin 13 => i.val < 9)).card := Finset.card_le_card hsub
    _ = 9 := card_prefix_eq 9 (by decide)

theorem card_sdiff_sub {s t : Finset (Fin 13)} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

theorem relabel_support_lt (W : Finset (Fin 13)) (hW : W.card ≤ 9) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ x ∈ W, (e x).val < 9 := by
  let S : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < 9)
  have hS : S.card = 9 := card_prefix_eq 9 (by decide)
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

theorem relabel_support_and_block (W b : Finset (Fin 13)) (hbW : b ⊆ W) (hW : W.card ≤ 9) :
    ∃ e : Fin 13 ≃ Fin 13, (∀ x ∈ W, (e x).val < 9) ∧ (∀ x ∈ b, (e x).val < b.card) := by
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

/- Permutations on Fin 9 extended to Fin 13 -/

def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode13 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0)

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

theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 512) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 9, x.testBit i = true ∧ pos i = j := by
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
    have hlt : i.val < 9 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

theorem permuteMBits_eq (w x : Nat) (hx : x < 512) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) x = permuteM (posM w) x := by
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
    ite_mask_testBit x 8 256 _ j rfl]
  constructor
  · intro h; rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

theorem witness_equiv13 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8)) = 511) :
    ∃ e : Fin 13 ≃ Fin 13,
      (∀ i : Fin 13, i.val < 9 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 13, i.val < 9 → (e i).val < 9) := by
  have hlt_m : ∀ k < 9, posM w k < 9 := by
    intro k hk
    by_contra hge
    have hbit : (511 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 9 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 9 → Fin 9 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (511 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with ((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
  let em : Fin 9 ≃ Fin 9 := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hem_eq : ∀ i : Fin 9, em i = f i := fun _ => rfl
  let g13 : Fin 13 → Fin 13 := fun i =>
    if hi : i.val < 9 then ⟨(em ⟨i.val, hi⟩).val, by have := (em ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hg_inj : Function.Injective g13 := by
    intro a b hab
    by_cases ha : a.val < 9 <;> by_cases hb : b.val < 9
    · simp only [g13, dif_pos ha, dif_pos hb] at hab
      have hval : (em ⟨a.val, ha⟩).val = (em ⟨b.val, hb⟩).val := congrArg (fun x : Fin 13 => x.val) hab
      have hfin : (⟨a.val, ha⟩ : Fin 9) = ⟨b.val, hb⟩ := em.injective (Fin.ext hval)
      exact Fin.ext (congrArg (fun x : Fin 9 => x.val) hfin)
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
    (hdom : ∀ i ∈ A, i.val < 9)
    (hp : ∀ i : Fin 13, i.val < 9 → (e i).val = pos i.val) :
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
  exts : List Nat

def minBlockSize (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => min acc (count13 b)) 9

theorem le_minBlockSize (blocks : List Nat) (k : Nat) (hk : k ≤ 9)
    (hall : ∀ x ∈ blocks, k ≤ count13 x) : k ≤ minBlockSize blocks := by
  have hgen : ∀ (l : List Nat) (init : Nat), k ≤ init →
      (∀ y ∈ l, k ≤ count13 y) → k ≤ l.foldl (fun acc b => min acc (count13 b)) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
      intro init hi ha
      exact ih (min init (count13 a)) (le_min hi (ha a (List.mem_cons_self ..)))
        (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  exact hgen blocks 9 hk hall

def rowCands (blocks : List Nat) : List Nat :=
  let ms := minBlockSize blocks
  candList.filter (fun b => count13 b ≤ ms && quickFits blocks b)

def rowsCount : Nat := 384

def checkOneExt (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 36
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8)) == 511 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false

def checkExts (tree : BTree Row) (blocks : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | b :: bs, code :: cs => checkOneExt tree blocks b code && checkExts tree blocks bs cs
  | _, _ => false

theorem checkExts_mem (tree : BTree Row) (blocks : List Nat) (bs cs : List Nat)
    (h : checkExts tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt tree blocks b code = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkExts] at h
    | cons c cs' =>
      simp only [checkExts, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨c, h.1⟩
      · exact ih cs' h.2 hmem

def checkRow (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 512) &&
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
    (fun x hx => lt_trans (h.1.1 x hx) (by decide : 512 < 8192)) h.1.2

private theorem step_of_checked {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 13)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 9)
    (hBdom : ∀ x ∈ B, x.val < 9)
    (hBmin : ∀ U ∈ stateOf13 row.blocks, B.card ≤ U.card)
    (hBfit : ∀ U ∈ stateOf13 row.blocks, (B ∩ U).card ≤ 1) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 13 ≃ Fin 13),
      (∀ x : Fin 13, x.val < 9 → (e x).val < 9) ∧
      stateOf13 dst.blocks = (insert B (stateOf13 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 512 := hrow.1.1
  have hbm_lt : encode13 B < 512 := encode13_lt_of_dom hBdom
  have hb_in_cand : encode13 B ∈ candList :=
    mem_candList (encode13 B) hbm_lt (by rw [count13_encode13]; exact hB3) (by rw [count13_encode13]; exact hBmax)
  have hb_le_min : count13 (encode13 B) ≤ minBlockSize row.blocks := by
    rw [count13_encode13]
    apply le_minBlockSize row.blocks B.card hBmax
    intro u hu
    have hu_lt := lt_trans (hblks_lt u hu) (by decide : 512 < 8192)
    have hmemU : decode13 u ∈ stateOf13 row.blocks :=
      Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩
    have hc := hBmin (decode13 u) hmemU
    rw [← count13_encode13 (decode13 u), encode13_decode13 hu_lt] at hc
    exact hc
  have hb_qfits : quickFits row.blocks (encode13 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := lt_trans (hblks_lt u hu) (by decide : 512 < 8192)
    rw [clearBit_zero_iff, ← encode13_decode13 hu_lt, ← encode13_inter, count13_encode13]
    exact hBfit (decode13 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hb_rc : encode13 B ∈ rowCands row.blocks :=
    List.mem_filter.mpr ⟨hb_in_cand, Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hb_le_min, hb_qfits⟩⟩
  obtain ⟨code, hcode⟩ := checkExts_mem tree row.blocks (rowCands row.blocks) row.exts hrow.2 (encode13 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 36) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv13 code hmask_eq
        have hdst_row := hall (code >>> 36) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 512 := hdst_row.1.1
        refine ⟨code >>> 36, hdest_lt, dst, hgd, e, he_dom, ?_⟩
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
              encode13_decode13 (lt_trans (hdst_lt y hy_dst) (by decide : 512 < 8192))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode13 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode13_injective
            rw [encode13_map_dom (decode13 u) e (posM code) (decode13_dom hu_lt) he_pos,
              encode13_decode13 (lt_trans hu_lt (by decide : 512 < 8192)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode13_decode13 (lt_trans (hdst_lt y hy_dst) (by decide : 512 < 8192))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · subst A
            have hm : permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (encode13 B) ∈ dst.blocks :=
              hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (encode13 B), hm, ?_⟩
            apply encode13_injective
            rw [encode13_decode13 (lt_trans (hdst_lt _ hm) (by decide : 512 < 8192)),
              permuteMBits_eq code (encode13 B) hbm_lt,
              encode13_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm : permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) u ∈ dst.blocks :=
              hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) u, hm, ?_⟩
            apply encode13_injective
            rw [encode13_decode13 (lt_trans (hdst_lt _ hm) (by decide : 512 < 8192)),
              permuteMBits_eq code u hu_lt,
              encode13_map_dom (decode13 u) e (posM code) (decode13_dom hu_lt) he_pos,
              encode13_decode13 (lt_trans hu_lt (by decide : 512 < 8192))]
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
    (hmax : ∀ B ∈ J \ J0, B.card ≤ 9)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 9)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 13 ≃ Fin 13),
      (∀ x : Fin 13, x.val < 9 → (g x).val < 9) ∧
      stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 13))),
      (J \ J0).card = k → J0 ⊆ J →
      (∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card) →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J \ J0, B.card ≤ 9) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 9) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 13 ≃ Fin 13),
        (∀ x : Fin 13, x.val < 9 → (g x).val < 9) ∧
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
    have hBg_max : Bg.card ≤ 9 := by simp only [Bg, Finset.card_map]; exact hmax B hB_sd
    have hBg_dom : ∀ x ∈ Bg, x.val < 9 := by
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
  .node (.node (.node (.node (.node (.leaf ⟨[],0x65ca0b95641b87223198cc1053a60271c4b8374605ab9743cb902a889a213476c5ba9876543210,[0x1876543210,0x2876543210,0x2786543210,0x2768543210,0x2765843210,0x2765483210,0x2765438210,0x2765432810,0x2765432180,0x2765432108,0x3876543210,0x3867543210,0x3687543210,0x3865743210,0x3685743210,0x3658743210,0x3865473210,0x3685473210,0x3658473210,0x3654873210,0x3865437210,0x3685437210,0x3658437210,0x3654837210,0x3654387210,0x3865432710,0x3685432710,0x3658432710,0x3654832710,0x3654382710,0x3654328710,0x3865432170,0x3685432170,0x3658432170,0x3654832170,0x3654382170,0x3654328170,0x3654321870,0x3865432107,0x3685432107,0x3658432107,0x3654832107,0x3654382107,0x3654328107,0x3654321807,0x3654321087,0x4876543210,0x4875643210,0x4857643210,0x4587643210,0x4875463210,0x4857463210,0x4587463210,0x4854763210,0x4584763210,0x4548763210,0x4875436210,0x4857436210,0x4587436210,0x4854736210,0x4584736210,0x4548736210,0x4854376210,0x4584376210,0x4548376210,0x4543876210,0x4875432610,0x4857432610,0x4587432610,0x4854732610,0x4584732610,0x4548732610,0x4854372610,0x4584372610,0x4548372610,0x4543872610,0x4854327610,0x4584327610,0x4548327610,0x4543827610,0x4543287610,0x4875432160,0x4857432160,0x4587432160,0x4854732160,0x4584732160,0x4548732160,0x4854372160,0x4584372160,0x4548372160,0x4543872160,0x4854327160,0x4584327160,0x4548327160,0x4543827160,0x4543287160,0x4854321760,0x4584321760,0x4548321760,0x4543821760,0x4543281760,0x4543218760,0x4875432106,0x4857432106,0x4587432106,0x4854732106,0x4584732106,0x4548732106,0x4854372106,0x4584372106,0x4548372106,0x4543872106,0x4854327106,0x4584327106,0x4548327106,0x4543827106,0x4543287106,0x4854321706,0x4584321706,0x4548321706,0x4543821706,0x4543281706,0x4543218706,0x4854321076,0x4584321076,0x4548321076,0x4543821076,0x4543281076,0x4543218076,0x4543210876,0x5876543210,0x5876453210,0x5874653210,0x5847653210,0x5487653210,0x5876435210,0x5874635210,0x5847635210,0x5487635210,0x5874365210,0x5847365210,0x5487365210,0x5843765210,0x5483765210,0x5438765210,0x5876432510,0x5874632510,0x5847632510,0x5487632510,0x5874362510,0x5847362510,0x5487362510,0x5843762510,0x5483762510,0x5438762510,0x5874326510,0x5847326510,0x5487326510,0x5843726510,0x5483726510,0x5438726510,0x5843276510,0x5483276510,0x5438276510,0x5432876510,0x5876432150,0x5874632150,0x5847632150,0x5487632150,0x5874362150,0x5847362150,0x5487362150,0x5843762150,0x5483762150,0x5438762150,0x5874326150,0x5847326150,0x5487326150,0x5843726150,0x5483726150,0x5438726150,0x5843276150,0x5483276150,0x5438276150,0x5432876150,0x5874321650,0x5847321650,0x5487321650,0x5843721650,0x5483721650,0x5438721650,0x5843271650,0x5483271650,0x5438271650,0x5432871650,0x5843217650,0x5483217650,0x5438217650,0x5432817650,0x5432187650,0x5876432105,0x5874632105,0x5847632105,0x5487632105,0x5874362105,0x5847362105,0x5487362105,0x5843762105,0x5483762105,0x5438762105,0x5874326105,0x5847326105,0x5487326105,0x5843726105,0x5483726105,0x5438726105,0x5843276105,0x5483276105,0x5438276105,0x5432876105,0x5874321605,0x5847321605,0x5487321605,0x5843721605,0x5483721605,0x5438721605,0x5843271605,0x5483271605,0x5438271605,0x5432871605,0x5843217605,0x5483217605,0x5438217605,0x5432817605,0x5432187605,0x5874321065,0x5847321065,0x5487321065,0x5843721065,0x5483721065,0x5438721065,0x5843271065,0x5483271065,0x5438271065,0x5432871065,0x5843217065,0x5483217065,0x5438217065,0x5432817065,0x5432187065,0x5843210765,0x5483210765,0x5438210765,0x5432810765,0x5432180765,0x5432108765,0x6876543210,0x6876534210,0x6876354210,0x6873654210,0x6837654210,0x6387654210,0x6876532410,0x6876352410,0x6873652410,0x6837652410,0x6387652410,0x6876325410,0x6873625410,0x6837625410,0x6387625410,0x6873265410,0x6837265410,0x6387265410,0x6832765410,0x6382765410,0x6328765410,0x6876532140,0x6876352140,0x6873652140,0x6837652140,0x6387652140,0x6876325140,0x6873625140,0x6837625140,0x6387625140,0x6873265140,0x6837265140,0x6387265140,0x6832765140,0x6382765140,0x6328765140,0x6876321540,0x6873621540,0x6837621540,0x6387621540,0x6873261540,0x6837261540,0x6387261540,0x6832761540,0x6382761540,0x6328761540,0x6873216540,0x6837216540,0x6387216540,0x6832716540,0x6382716540,0x6328716540,0x6832176540,0x6382176540,0x6328176540,0x6321876540,0x6876532104,0x6876352104,0x6873652104,0x6837652104,0x6387652104,0x6876325104,0x6873625104,0x6837625104,0x6387625104,0x6873265104,0x6837265104,0x6387265104,0x6832765104,0x6382765104,0x6328765104,0x6876321504,0x6873621504,0x6837621504,0x6387621504,0x6873261504,0x6837261504,0x6387261504,0x6832761504,0x6382761504,0x6328761504,0x6873216504,0x6837216504,0x6387216504,0x6832716504,0x6382716504,0x6328716504,0x6832176504,0x6382176504,0x6328176504,0x6321876504,0x6876321054,0x6873621054,0x6837621054,0x6387621054,0x6873261054,0x6837261054,0x6387261054,0x6832761054,0x6382761054,0x6328761054,0x6873216054,0x6837216054,0x6387216054,0x6832716054,0x6382716054,0x6328716054,0x6832176054,0x6382176054,0x6328176054,0x6321876054,0x6873210654,0x6837210654,0x6387210654,0x6832710654,0x6382710654,0x6328710654,0x6832170654,0x6382170654,0x6328170654,0x6321870654,0x6832107654,0x6382107654,0x6328107654,0x6321807654,0x6321087654,0x7876543210,0x7876542310,0x7876524310,0x7876254310,0x7872654310,0x7827654310,0x7287654310,0x7876542130,0x7876524130,0x7876254130,0x7872654130,0x7827654130,0x7287654130,0x7876521430,0x7876251430,0x7872651430,0x7827651430,0x7287651430,0x7876215430,0x7872615430,0x7827615430,0x7287615430,0x7872165430,0x7827165430,0x7287165430,0x7821765430,0x7281765430,0x7218765430,0x7876542103,0x7876524103,0x7876254103,0x7872654103,0x7827654103,0x7287654103,0x7876521403,0x7876251403,0x7872651403,0x7827651403,0x7287651403,0x7876215403,0x7872615403,0x7827615403,0x7287615403,0x7872165403,0x7827165403,0x7287165403,0x7821765403,0x7281765403,0x7218765403,0x7876521043,0x7876251043,0x7872651043,0x7827651043,0x7287651043,0x7876215043,0x7872615043,0x7827615043,0x7287615043,0x7872165043,0x7827165043,0x7287165043,0x7821765043,0x7281765043,0x7218765043,0x7876210543,0x7872610543,0x7827610543,0x7287610543,0x7872160543,0x7827160543,0x7287160543,0x7821760543,0x7281760543,0x7218760543,0x7872106543,0x7827106543,0x7287106543,0x7821706543,0x7281706543,0x7218706543,0x7821076543,0x7281076543,0x7218076543,0x7210876543]⟩) (.leaf ⟨[15,49,82,148,162,296,321],0xc1bba9012832c74843652345c7654c9563b7848a26b75971b6780a9a89abc,[0x13f876453021,0x146874562301]⟩)) (.leaf ⟨[15,49,194,336,416],0x81bba9097836072c3674259a25495063a27bc45826b01363c1b07c7a021bc1469,[0xc3857643021,0xc3875463021,0xc3857640321,0xc3875460321]⟩)) (.node (.node (.leaf ⟨[15,49,82,164],0xc4b90cba981302701236482345c37654c24ab3957878562b965871b9567a089aabc,[0x6b876543210,0x6c786543210,0x6c768453120,0x6a687453201,0x70857643201,0x6a678543021,0x70875463021,0x74867541320,0x75786542310,0x74876451230,0x75768452130,0x7a876543210,0x7b876543210,0x7b867453120,0x7c867543210,0x7c876453120,0x7d876543210]⟩) (.leaf ⟨[15,49,82,100,152,162,193,276],0x4bba95218c12731c3642465c35c487536ba68a2b9671b7980a75899abc,[0x16b876543210,0x16b875643201]⟩)) (.leaf ⟨[15,49,82,148,296,448],0x861ba954a8a287104626059a05349cb2309639720589c5136b43b0c52b1187a,[0x10c857463201,0x10c875463021]⟩))) (.node (.node (.node (.leaf ⟨[15,113,386],0x327ba9716858371bc60aa6b540c9a4518543269104c023b59602814cb6450bc92a,[0x39876524130,0x39786524130,0x39876254130,0x39786254130,0x39872654130,0x39782654130,0x39876521430,0x39786521430,0x39876251430,0x39786251430,0x39872651430,0x39782651430]⟩) (.leaf ⟨[19,28,37,42,70,137,448],0x437ba9092850879b168165b4ca5c46923c2435716b27c68a1c27c5038a609a8b,[0x15c876215304,0x15c867213540,0x15d687325410]⟩)) (.leaf ⟨[43,85,140,146,262,416],0xca0ba99218452714365c234583764ca7b5369886c2958b1a6970a8b79abc,[0xf0786542310,0xf2784653120]⟩)) (.node (.node (.leaf ⟨[51,77,134,266,400],0xca0ba90128324729c6359b3546a835475863c7a4572c8976b186780a9b9abc,[0xa0786354210,0xa0876352410,0xa2875463210,0xa2785462310]⟩) (.leaf ⟨[13,19,38,74,97,148,280,416],0x678ba9c518ac0740b62321459264c359234637a24503c165145096b78789ab,[0x172683571042]⟩)) (.leaf ⟨[13,22,42,81,161,194],0x7c926ba9881a47c943643175028354695421307b160b295835b01675c042b167a,[0x115876543210,0x128862175043,0x130857164032,0x130851746023,0x135817564032,0x128826710543,0x130875610432,0x135871650432,0x130815470623,0x135854107632,0x130814507632,0x130841056732]⟩)))) (.node (.node (.node (.node (.leaf ⟨[31,224],0x685597ba9813a670b43648ba527014589926034a1a13c205730241876741209c32b,[0x1c687543210,0x1c685743210,0x1c658743210,0x1c687543201,0x1c685743201,0x1c658743201,0x1c687543021,0x1c685743021,0x1c658743021,0x1c687540321,0x1c685740321,0x1c658740321,0x1c687504321,0x1c685704321,0x1c658704321]⟩) (.leaf ⟨[15,49,82,164,193,352,400],0xc0bba9942831574236134575c429a3b457886725b958617b96780a6c9aabc,[]⟩)) (.leaf ⟨[7,25,42,84,224],0x916072ba9858c172b45632a65c58a49b70543a943bc267884091ba2ac7b028901c65,[0xd7786153420,0xd7781635240,0xdf857643210,0xd2826715403,0xd4785614302,0xdd781365204,0xe3857361402,0xd2827651043,0xd4786541032,0xdd783156024,0xe3853716042,0xdd781320654,0xe3857340612,0xdd783102564,0xe3853704162]⟩)) (.node (.node (.leaf ⟨[19,37,74,140],0x18457aba9803b977514629273560a630418b2b0631c48612c9302c184b6952043859a7,[0x88486751320,0x8b821765430,0x8e682754310,0x8e628574130,0x88487653102,0x8b827164503,0x8e687253401,0x8e625871403,0x8b872614053,0x8e678523041,0x8e652781043,0x8b876210435,0x8e675820314,0x8e657280134,0x90874306521,0x90847036251,0x92687215430,0x90840732615,0x92682714503,0x93857624310,0x90804372165,0x93875264130,0x92628174053,0x92621870435]⟩) (.leaf ⟨[7,26,44,73,84,145,162,289],0x140ba9245852370c9b63167158387462ab831685a2797621ca9360a4c02c9b,[0x16f784653210,0x170847635120,0x171867541320,0x172865734210]⟩)) (.leaf ⟨[19,28,37,70,137,266],0x301ba97ca8a05721286b9274508356741c0b4523a69bc26168b13c89603c9b4a82,[0x116685743210,0x116867543201,0x116658741032,0x116876540132,0x121876504132,0x121867503241,0x125687504321,0x125756803421,0x121685703214,0x121658701432,0x12f876543120,0x12f785643102,0x12f658741320,0x12f567841302]⟩))) (.node (.node (.node (.leaf ⟨[31,97,162,292],0x31ba97c281247323564c46c59ba46587a9b356788562ba5871b96780a99abc,[0x54768543210,0x54786543201,0x54876543021,0x56876543210,0x56786543120,0x56768543102,0x56876534210,0x56786534120,0x56768534102,0x57876543210]⟩) (.leaf ⟨[21,26,38,73,168,196,259],0xca0ba91bc8951722946363254772345a898453638627947816c56708b9bcaabc,[0x14d486751032,0x165872103456,0x161678413205,0x161674812350,0x163658704321,0x168785264013]⟩)) (.leaf ⟨[15,50,84,97,145,416],0x80bba9a21891271c3645234535c46748356ba949627b856719a867a0bc89abc,[0xf8865743210,0x105785463210,0x10a867543210,0x10b874653120,0x10c874563120]⟩)) (.node (.node (.leaf ⟨[15,82,100,145,289],0x98cba95418a6073c2b6a80825923647a1073649b565a29bc3751bc67b305c1108,[0xa9857463201,0xaa647853210,0xa9587643021,0xaa467583120,0xb1876541320,0xb4587641320,0xb4857461230,0xbb864752310,0xbb684572130,0xb8548761320,0xbc874653210]⟩) (.leaf ⟨[7,25,44,84,98,138,161,274,321],0x842ba92068c4073a1b699c85a13746b07531835127856c16930591a0c62b,[0x17a637485210]⟩)) (.leaf ⟨[39,89,138,148,268,274,416],0xa1ba9c428153723465c476583c54a86c395b82a78b196970a8b679abc,[]⟩))))

private def subTree_1 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[511],0x83ba9c1783cb725464b2596c46953176252017410a,[]⟩) (.leaf ⟨[15,49,84,104,146,193,290],0x128ba95c3804c7285b6963a5897140cb63a9546021b93241ca9504b360ac8,[0x140867453120,0x145856743210,0x144876541320,0x146857462310]⟩)) (.leaf ⟨[14,19,37,73,385],0xc10ba99ba8a9b753c64201253477654238c824365ba387256b9456178a96780c9abc,[0xc4875364210,0xc5857364210,0xc5587364210,0xc5853762410,0xc5583762410,0xc4875634120,0xc5857634120,0xc5587634120,0xc5853672140,0xc5583672140,0xc4876531420,0xc5856731420,0xc5586731420,0xc5856371240,0xc5586371240,0xc6876425310,0xc7867425310,0xc7687425310,0xc7864723510,0xc7684723510,0xc7864273150,0xc7684273150]⟩)) (.node (.node (.leaf ⟨[15,49,82,388],0x9acba9c0181307014635382546c72345c2463a9b7865728a947b168956807a9babc,[0x6c854763210,0x6c584763210,0x6c857463201,0x6c587463201,0x6f875463021,0x75857640321,0x75587640321,0x78876542310,0x7b867451320,0x7b687451320,0x7b864751302,0x7b684751302,0x7e876543210,0x7e786543210]⟩) (.leaf ⟨[15,52,81,98,146,161,324,392],0xca0ba9012894372546c83c543654c47638a95982a6b71a78b09b7689abc,[]⟩)) (.leaf ⟨[15,81,98,148,168,304],0x52ba993a82c8768146257605a83465130a234b217a497153617c04b2b90c98,[0x10f847652130,0x10f847561203,0x10f874653021,0x10f874560312,0x111874653210]⟩))) (.node (.node (.node (.leaf ⟨[29,226,259],0xc8bba9a9c831072201630325412345ba975436ab86452798b476189a567089abcc,[0x3a876354120,0x3a873654120,0x3a837654120,0x3a876351420,0x3a873651420,0x3a837651420,0x3a876315420,0x3a873615420,0x3a837615420]⟩) (.leaf ⟨[13,19,38,74,97,148,280],0x53cba9c3284107b7b869a2745099064cba873c616a24369b1a88250761510c39,[0x152876542130,0x153876524301,0x150784651032,0x150876450132,0x160876543210,0x160785642310]⟩)) (.leaf ⟨[27,101,140,162,276,322],0x761ba91428a807b23c69c975a05a4c1846830a18c4290b1a5230c15325b7,[0xee876543210,0xf1786251430,0xf1872615430]⟩)) (.node (.node (.leaf ⟨[29,99,134,266,400],0xca0ba9021813279436c528456c3954a75b6387a45b278976c186780a9b9abc,[0xa0786453120,0xa0784653120,0xa0876451320,0xa0874651320]⟩) (.leaf ⟨[11,21,38,82,97,152,296,388],0x321ba9156882475406cb7c356a9c42b475310b829c96710cc8a049a902841b,[0x16e872651043]⟩)) (.leaf ⟨[13,22,42,81,161,322],0xca0ba909b813c7234269213547826435c784356b947526a8965718568079cbaabc,[0x129872165043,0x12d587164023,0x12d851746032,0x13a658743021,0x12b857610432,0x12b586701423,0x131841670532,0x134658370421,0x131486107523,0x134563807412]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,113],0x71809c2563ba9878ba4169c0685a0b594514203ca6c371b20483627415bc645bc029,[0x1d876524310,0x1d876254310,0x1d872654310,0x1d876524130,0x1d876254130,0x1d872654130,0x1d876521430,0x1d876251430,0x1d872651430,0x1e876543210,0x1f876524310,0x1f786524310,0x1f876254310,0x1f786254310,0x1f872654310,0x1f782654310,0x20876543210,0x1f876524130,0x1f786524130,0x1f876254130,0x1f786254130,0x1f872654130,0x1f782654130,0x20876543120,0x1f876521430,0x1f786521430,0x1f876251430,0x1f786251430,0x1f872651430,0x1f782651430,0x20876541320,0x20873216540,0x20873126540,0x20871326540]⟩) (.leaf ⟨[15,49,82,164,200,352,400],0x451ba97ba86cb70976c68525641023549a302451384125b82306140189ca7,[]⟩)) (.leaf ⟨[11,21,38,88,416],0xca0ba99b1821b70256396345716c4238782345b378256c9547168b945607a89caabc,[0xd5872165430,0xd9865721430,0xd9685721430,0xd3827615403,0xd3287615403,0xe2864572301,0xe2684572301,0xd3827651043,0xd3287651043,0xe2864527031,0xe2684527031]⟩)) (.node (.node (.leaf ⟨[11,21,98,388],0x538ba973689c57ab46c06275038704b21906b3245ca40c291824a196cbc910482ba837,[0x8c827165430,0x8c287165430,0x8c821765430,0x8c281765430,0x8d827615403,0x8d287615403,0x8d768251043,0x8d762851043,0x91876420531,0x91874620531,0x91648702351,0x91468702351,0x92846270513,0x92486270513,0x92842670513,0x92482670513,0x92628407153,0x92268407153,0x92624807153,0x92264807153]⟩) (.leaf ⟨[7,26,41,52,81,140,322,385],0x40bba9c678235798a6ca16598b5214a075c3108c420167819c1930b26732ba,[0x16e867453201,0x172876132450]⟩)) (.leaf ⟨[11,28,49,69,134,290],0xc04ba990a83917c23b645123547812436c476358a978526c65718956807bba9abc,[0x118548673210,0x113875624301,0x123875461320,0x129867450321,0x122864750321,0x126684751320,0x12c648750312,0x12b865724031,0x12d785624130,0x130758634120,0x131875364210,0x132854763210]⟩))) (.node (.node (.node (.leaf ⟨[31,97,162,196],0x635a91ba98420575bac6c0875012b487917c43b8673402b8c621098760c9a15,[0x54857643210,0x54875643201,0x54876543021,0x56876542310,0x56875642130,0x56857642103,0x56876524310,0x56875624130,0x56857624103]⟩) (.leaf ⟨[19,37,73,84,134,168,266],0x984ba9675843a70352618720539583491a0c13216c2472061c4a1b02cb650487,[0x158518674320,0x150872165403,0x163786325140,0x167637815204,0x167781264350,0x168824765103]⟩)) (.leaf ⟨[15,50,84,104,145,289],0x958ba9671813a742436057b05232c458043269a5b29060621b98416093b17ac,[0x101876543201,0x101786452301,0xf9768543201,0x103867453021,0x108768543120,0x103687540321,0x108678451320,0x10d876543210]⟩)) (.node (.node (.leaf ⟨[15,49,146,224,321],0x387ba9596804a712036a615795b43a78532910c1c02b354742c108b612054c68a,[0xab678453210,0xb5875643120,0xb6687543120,0xb9687453120,0xbc648753210,0xb5875641320,0xb6687541320,0xb9687451320,0xbc648752310]⟩) (.leaf ⟨[13,22,42,81,100,131,152,289,322],0xc38ba9a9b890c724b06321a5452143c84235773426506711560c768899ab,[0x17b638754210]⟩)) (.leaf ⟨[43,85,134,176,200,268,274],0xa1ba91328c23752456c3645ba8c644b73a57c2868b197980a67989abc,[0x13c876543210,0x13d875362410]⟩))))

private def subTree_2 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[255],0xc1001cba982653772456673455376445673ab89298ba189ab0c,[]⟩) (.leaf ⟨[15,52,82,97,145,296,386],0x7c6ba9a9185b074c263a9045321340628345c38526970571614a05c7689ab,[0x141865743120,0x145784653012,0x145854761320]⟩)) (.leaf ⟨[13,22,42,49,67],0xca80b18203ba98791245613bc4572536a4c794563b8645792a84769c1567ab089abc,[0xc4876543210,0xc4876534201,0xc8874365210,0xc9867254130,0xc9687254130,0xca875643210,0xca785643210,0xcb876543021,0xc8874632510,0xc9867521430,0xc9687521430,0xca875462310,0xca785462310,0xcb876450321,0xca875326410,0xca785326410,0xcb876305421,0xca875234610,0xca785234610,0xcb876034521,0xcc872654310]⟩)) (.node (.node (.leaf ⟨[15,49,82,400],0x286ba950381c573946ab610523ca5b44b13c207908a2497bc74c1b09c3207416285,[0x6d865743210,0x6d685743210,0x6d867543201,0x6d687543201,0x79876543210,0x7c867543210,0x7c687543210,0x7c865743201,0x7c685743201,0x79876542310,0x7c867542310,0x7c687542310,0x7c865742301,0x7c685742301,0x7f876543210,0x7f786543210]⟩) (.leaf ⟨[15,49,82,148,162,193,280,352],0x2bba95108ac3741246376583c465a3b8948526ba9671b7980ac7589abc,[]⟩)) (.leaf ⟨[15,49,82,164,328,400],0x861ba954a8a287104632605180534cb2307139b20569c7135b4350c6bb94298,[0x10e854762310,0x10e587463201]⟩))) (.node (.node (.node (.leaf ⟨[15,49,193],0x4cb567ba9803ab72534689235106019428715234abc170c28b433280157cba8410976,[0x3b875643210,0x3b857643210,0x3c876543210,0x3b875463210,0x3b857463210,0x3c876453210,0x3c854763210,0x3c845763210,0x3b875643120,0x3b857643120,0x3c876543120,0x3b875463120,0x3b857463120,0x3c876453120,0x3c854763120,0x3c845763120,0x3b875641320,0x3b857641320,0x3c876541320,0x3b875461320,0x3b857461320,0x3c876451320,0x3c854761320,0x3c845761320,0x3d875643210,0x3d857643210,0x3d875463210,0x3d857463210]⟩) (.leaf ⟨[7,26,41,76,81,162,388],0x1a5ba99b78c6b77946300c8562306425a2413084302796821458230a4131a9bc,[0x151684753102,0x14c876425031,0x160876430521,0x161875361240]⟩)) (.leaf ⟨[45,83,134,176,266,448],0x6abba91c78038745167065a3812435243a7634025879731228504120c6a9,[0xf2876435120]⟩)) (.node (.node (.leaf ⟨[15,113,146,164,200],0x8a0921ba98c42371c45623c45376c44b563a965b72a8567b198798a0689abc,[0x9a876543210,0x9e876245310,0x9e872643510,0x9e876425130,0x9e872463150,0x9e874621530,0x9e874261350]⟩) (.leaf ⟨[11,21,38,88,97,140,274,416],0x258ba9abc8843770a61c1c0503149867b342497258c641ab31207562045368,[0x176864572301,0x176684527031]⟩)) (.leaf ⟨[7,41,81,138,148,352],0x4c6ba93ba85cb708706372154a02413685324c09324a6723416587158076c899ab,[0x119218765430,0x12a876215403,0x132465827301,0x12a872651043,0x132468572031,0x136584321760]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,240],0xca89bcba983210723016103250123476543ba9867452ab895476198ba4567089abcc,[0x21876514320,0x21876154320,0x21871654320,0x21817654320,0x21876514302,0x21876154302,0x21871654302,0x21817654302,0x21876514032,0x21876154032,0x21871654032,0x21817654032,0x21876510432,0x21876150432,0x21871650432,0x21817650432]⟩) (.leaf ⟨[19,28,37,42,70,73,385],0x80cba9a01813279246357b3546c375469a824a3c845729c56b17a6980b789abc,[0x14b875426310,0x14c876435210,0x14c786435210,0x14c874632510,0x14c784632510,0x14c874362150,0x14c784362150]⟩)) (.leaf ⟨[11,21,70,168,304],0x5c7ba960389807b7cb6a18b254196423461325731425c6803a1457824507689ca9ab,[0xd8872143650,0xd9842763510,0xd9482736150,0xe2218743650,0xd6827605413,0xe3428671503,0xd6287650143,0xe3248617053,0xdb872610543,0xe3381570624,0xe3831507264,0xe4875642310]⟩)) (.node (.node (.leaf ⟨[31,225,290,324,392],0x21ba91238c4573c4646c5a364b8577583a95b72a867b19889a0769abc,[]⟩) (.leaf ⟨[7,25,42,76,97,146,276,385],0x754ba90b68621715a67338251b8c04bac9b3a841c2a6a671289380439c041b,[0x170685743210,0x170867543120]⟩)) (.leaf ⟨[7,25,42,82,161,196],0x980521ba98c6a4774ca6436b5867b9481014635915372acba8701b3b5c01022ca4,[0x118872645310,0x118827465301,0x126876543210,0x11e876435021,0x12c875634201,0x12c857364210,0x12d873541602,0x12d837451620,0x12f876324510,0x131837614520,0x131873164502]⟩))) (.node (.node (.node (.leaf ⟨[31,97,162,324],0x763ba9c6584ba73352612075101b492a312037984a8c20959410794102548c6,[0x55876543210,0x56786541320,0x56875641230,0x58876543210,0x56786514320,0x56875614230,0x58876534210]⟩) (.leaf ⟨[11,21,38,76,193,304,386],0xca0ba9941819472bc63012534823467476358ba78526c657189568079bca9abc,[0x151872615403,0x161856721430,0x166756280413]⟩)) (.leaf ⟨[15,49,82,168,193,276],0x687ba9c5b803a7150267a235043914271034c548c251924513c81c402686b7a,[0x100786543210,0x107746853210,0xff875463120,0x108864751320,0x10e876543210]⟩)) (.node (.node (.leaf ⟨[15,49,193,336,416],0x8c0ba957b82ba74956a475b731406123a50c805321478a3c4106a251260c3289b,[0xba857643210,0xba875463210,0xba857643120,0xba875463120,0xba857641320,0xba875461320]⟩) (.leaf ⟨[7,26,44,49,73,148,194,352,385],0x64ba951282c17937638a597bc461c2b3a58932c5a6817c17503b0a8209b,[]⟩)) (.leaf ⟨[51,77,134,152,266,292,448],0x3c0ba9913865275b167285a01764c20653484b252ca1848705146780a3,[]⟩))))

private def subTree_3 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[127],0x8a77cbcb89ba9871523066104252061340215434630523452615346107,[0x8876543210,0x8876543201,0x8876543021,0x8876540321,0x8876504321,0x8876054321,0x8870654321]⟩) (.leaf ⟨[15,52,81,98,152,161,274],0xc0bba9a1283257414365c2345c86c475836ba47629a858a1b6970b7899abc,[0x140875643120,0x13f785643021,0x144768543021,0x147786542310,0x144875642310,0x148875643210]⟩)) (.leaf ⟨[13,22,35,74,145],0xc0ba91ba9810ab7234c656132547752348c825436ba376528a948761c56870b99abc,[0xc5875643210,0xc5857634201,0xca876354102,0xca867345120,0xcd687354210,0xce865743021,0xcf785643012,0xcf758634021,0xc9876432510,0xd0876531420,0xce857362410,0xcf876452310,0xd1857641320,0xce875326401,0xcf867425301,0xd1875614302,0xd2876254310,0xd3876254301,0xd3867245310,0xd4865743210]⟩)) (.node (.node (.leaf ⟨[15,49,82,224],0x81b095ba98364b72c84674025c26345507a39bc8a5c72036193a6128672108517b4,[0x6d784653210,0x71867543210,0x6d786453201,0x71865743201,0x76876543210,0x77786543210,0x7c786453120,0x7c784653102,0x7e876543210,0x76876542310,0x77786542310,0x7c786451320,0x7c784651302,0x7e876542310,0x7f876543210]⟩) (.leaf ⟨[15,81,98,146,161,276,296,448],0x10bba939c842175046a38576a4c8573cb997623cb2451b6c207a059073a,[]⟩)) (.leaf ⟨[15,49,82,164,352,400],0xc12ba963a841873756a8635a804094326b17507218624b10379560b215499ca,[0x110876543210,0x111876543210]⟩))) (.node (.node (.node (.leaf ⟨[15,49,82],0x30c69aa085ba9875712364b2395a2130c4c45123806156b420c8827cb1698b410c97a,[0x3b875643210,0x3b785643210,0x3c768543210,0x3b876543201,0x3b786543201,0x3c765843201,0x3e876543210,0x3e786543210,0x3f876543210,0x40876543210,0x40786543210,0x40875643201,0x40785643201,0x41876543210,0x3e876542310,0x3e786542310,0x3f876542310,0x40876542310,0x40786542310,0x40875642301,0x40785642301,0x41876542310,0x42876543210,0x43876543210,0x43786543210,0x44876543210,0x44875643201]⟩) (.leaf ⟨[7,41,50,74,81,140,276],0x721ba905683487c8bc640a345729c8b491953205c32109271b546a09ba62a6c8,[0x154876543210,0x154875643201,0x14e874365021,0x15e874352610,0x15e783425610,0x161876254310,0x161782645310]⟩)) (.leaf ⟨[15,240,273,290,324,392],0xc01ba945c89ba7143682452354a9b357878624ba67815b956708a969abcc,[]⟩)) (.node (.node (.leaf ⟨[39,89,138,148,352],0x936ba94b18ac273c876070a545104231253c66342517048165725c076989ab,[0x9b876543210,0x9f786524310,0x9f786542130]⟩) (.leaf ⟨[11,21,70,97,140,176,274,296],0x5c0ba976b8a267537462104856134a2b73954c123689213713a0481090b576,[0x176218734560,0x16f782610543,0x177765842310]⟩)) (.leaf ⟨[11,21,70,168,208,289],0x81bba9076836a742c76174c50c284539043257a9023c186351b28045201899b46a,[0x12c876215403,0x12e486705312,0x138426783501,0x12e387650241,0x134415738062,0x132378610542,0x134362580741]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49],0xcab90c021423015ba98761832c4571236c4645ba93783765b82a945768b19a56879a0bc,[0x22876543210,0x22786543210,0x22768543210,0x23876543210,0x23867543210,0x23687543210,0x23876453210,0x23867453210,0x23687453210,0x24876543210,0x24786543210,0x24768543210,0x23876543120,0x23867543120,0x23687543120,0x23876453120,0x23867453120,0x23687453120,0x24876543120,0x24786543120,0x24768543120,0x23876541320,0x23867541320,0x23687541320,0x23876451320,0x23867451320,0x23687451320,0x24876541320,0x24786541320,0x24768541320,0x25876543210,0x25786543210,0x25768543210,0x25876453210,0x25786453210,0x25768453210,0x26876543210]⟩) (.leaf ⟨[19,28,37,42,70,137,321],0x80cba92018a12749346534b5c67123469a845a37c76529c5761ab6970b889abc,[0x14d876543210,0x14d876453120,0x14e785426310,0x14c867215430,0x14f687325410,0x150875614320,0x151867514320,0x150875164230,0x151867154230]⟩)) (.leaf ⟨[7,56,73,146,292],0x806ba9a9383b47041562827c510c2847b6cb31515a2c93050216c349370c6814aa9b,[0xdc278614530,0xdc728164350,0xdf438765210,0xdc287641503,0xdc782146305,0xdf483756201,0xdc827461053,0xdc872416035,0xdf843576021,0xdf438210765,0xdf483201756,0xdf843021576,0xe5864753210]⟩)) (.node (.node (.leaf ⟨[31,97,162,322,385],0x978ba956086457a51698765932b4c10a4ba31c2001c23ab4c021134024bc5,[0x94687543210,0x94865743210,0x94687542310,0x94865742310,0x94687524310,0x94865724310]⟩) (.leaf ⟨[7,26,41,81,98,140,276,385],0x914ba930a801b7c8065aa6c5982354c06273194c82b15b61c9853027521b8a,[0x171583721640,0x171857312640]⟩)) (.leaf ⟨[7,26,41,81,162,324],0x6c2ba99cb805a767b1641465382934180480352937421abc83514a51702309cb76,[0x119867453210,0x122867453201,0x11f876425031,0x12a856734201,0x12b863540721,0x12e867340512,0x12f685214730,0x132875613402]⟩))) (.node (.node (.node (.leaf ⟨[31,97,162,448],0xc20ba901381247435636c549ba46587a4b3967885627ba95871b96780a9cabc,[0x57876543210,0x57876542310,0x57876524310]⟩) (.leaf ⟨[7,25,42,82,164,324,385],0x20cba954a838579716a1025347b649caa6b30286132058971b04380b76cb2c1a,[0x152872165430,0x168854763210,0x168587436210]⟩)) (.leaf ⟨[15,49,82,148,168,321],0x735ba94ba883c721026aa16597091432cb3196948203b56017936840b545b2a,[0xf9786543210,0x108756843201,0xff876453021,0x100678452130,0xfe678541230]⟩)) (.node (.node (.leaf ⟨[15,49,82,148,280],0x617ba9956883a7428567040251630934540319731b204ca2413b97bc0291b5c86,[0xac865743210,0xac685742310,0xac658742130,0xac867543201,0xac687542301,0xac657842103,0xac876543021,0xac678542031,0xac675842013,0xac786540321,0xac768540231,0xac765840213,0xbd876543210,0xbd786542310,0xbd768542130,0xbd765842103]⟩) (.leaf ⟨[25,42,52,67,76,133,146,262,289],0x176ba907488b3763056c242b5c85c249bc5a32098c263012410aba547098,[0x17c648752130,0x17c684725310,0x17c854376210,0x17b543876210]⟩)) (.leaf ⟨[15,49,82,100,148,162,193],0x401502ba98cba971c43623c45356c4875634ba9a6b72987b1798a05689abc,[0x13e876543210,0x13e867453210,0x13e854763210,0x13e845673210]⟩))))

private def subTree_4 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[63],0xc0420c51241253cba98769876345ab3567445ba98376ab8928967ba16789ab0c,[0x9876543210,0x9876543201,0x9876543021,0x9876540321,0x9876504321,0x9876054321,0xa876543210,0xa786543210,0xa768543210,0xa876543201,0xa786543201,0xa768543201,0xa876543021,0xa786543021,0xa768543021,0xa876540321,0xa786540321,0xa768540321,0xa876504321,0xa786504321,0xa768504321,0xa876054321,0xa786054321,0xa768054321,0xb876543210]⟩) (.leaf ⟨[15,52,81,98,146,289,392],0xca0ba90528143731c6458245c7354c26837a947629a85b71a68b09b789abc,[0x141874653102,0x141784563120]⟩)) (.leaf ⟨[13,19,38,74,385],0x45bba919a8a58721063b8c750293214508a7063294b934261ac082173c6307145b98,[0xc4875463210,0xcb875634210,0xcf758634120,0xcf578634120,0xd1854673021,0xd1584673021,0xcb876532410,0xcf756831420,0xcf576831420,0xd1856470321,0xd1586470321,0xd5876524301,0xd6867524310,0xd6687524310,0xd6865723410,0xd6685723410,0xd7865473201,0xd7685473201]⟩)) (.node (.node (.leaf ⟨[15,49,82,416],0x4c2ba9a9580b872746c131a5086143910637598275024386b53b106468301452a7c,[0x6e875643210,0x6e785643210,0x77867543120,0x77687543120,0x79876453120,0x7d875643201,0x7d785643201,0x77867541320,0x77687541320,0x79876451320,0x7d875642301,0x7d785642301]⟩) (.leaf ⟨[15,49,88,98,148,193,274,292],0xc1bba90128423752346c3465c85c47953b685872ba681b67a09a7899abc,[0x16b876541320,0x16c786541320]⟩)) (.leaf ⟨[13,22,42,49,67,385],0x487ba956a82b5702b673a31520491043657923481c186204c930419c65301876ba,[0x112874365210,0x113867254130,0x113687254130,0x114874653210,0x114784653210,0x112874632510,0x113867521430,0x113687521430,0x114874562310,0x114784562310,0x114874326510,0x114784326510,0x114874235610,0x114784235610]⟩))) (.node (.node (.node (.leaf ⟨[15,49,194],0x8552cba98c3b97193a63ba452c9c67412247036b15a1032847b482619a76410a508c,[0x3c584763210,0x3c548763210,0x3c576843201,0x3c576483201,0x40875643021,0x40857643021,0x41687543120,0x40875463021,0x40857463021,0x41687453120,0x41654873102,0x41645873102,0x40875640321,0x40857640321,0x41687541320,0x40875460321,0x40857460321,0x41687451320,0x41654871302,0x41645871302,0x45875643210,0x45857643210,0x45875463210,0x45857463210]⟩) (.leaf ⟨[21,26,38,41,67,196,392],0xc37ba97b0889a748162a0b534c612453975243b1362a705c16b245016c5789ab,[0x15c874326510,0x15e867105243,0x15f687124530,0x160784625310,0x160784265301]⟩)) (.leaf ⟨[15,52,81,98,146,161],0xc01506ba986234798b76a4382586ab425793841c19ca2b07b231a74c090c176,[0xf3865743210,0xf4876543210,0xf4867453210,0xf5876543210,0xf5867453210,0xf6874653210,0xf7874653210,0xf7847563210,0xf8876543210]⟩)) (.node (.node (.leaf ⟨[39,89,138,148,416],0xca8ba99018042715364c3245823c45a4763c97b526a856b17986970a8b9abc,[0xa0876524310,0xa2873652410,0xa0876542130,0xa2873625140]⟩) (.leaf ⟨[7,25,42,76,112,146,164,193],0xc0ba9cba983410720316134256523472543c87652a48761b568709ab9c9abc,[0x174857164320,0x174841765302,0x174856714032,0x174814730652]⟩)) (.leaf ⟨[7,25,42,196,336,416],0x31bba9097865c72486460578264b9502368a974251cb78a129b0ac50b298a10c76,[0x133872064531,0x133827604513,0x133287651043,0x137876215043]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,112],0x7a01c33920ba9872b59c6c842a596c78482741306b0165427b3458b61a32631ab087519,[0x25857643210,0x25587643210,0x25857463210,0x25587463210,0x25854763210,0x25584763210,0x26548763210,0x25857643201,0x25587643201,0x25857463201,0x25587463201,0x25854763201,0x25584763201,0x26548763201,0x25857643021,0x25587643021,0x25857463021,0x25587463021,0x25854763021,0x25584763021,0x26548763021,0x25857640321,0x25587640321,0x25857460321,0x25587460321,0x25854760321,0x25584760321,0x26548760321,0x27876543210,0x27876453210,0x27874653210]⟩) (.leaf ⟨[13,19,38,74,97,148,385],0x478ba9c3b8ab0721a6093215a4502413c9c43256767324505617c195068789ab,[0x14d682574130,0x14c876532410,0x152876542130,0x150856372140,0x151785362140,0x153876425310,0x154874625310]⟩)) (.leaf ⟨[31,100,161,194,290,321],0x965ba9710838a795786867520c4b1a3ac13420b4b32c0024113b02abc15,[0xe6768543210,0xe7857643210,0xe7857634210]⟩)) (.node (.node (.leaf ⟨[31,98,164,193,289],0x174ba96938a687598a67876552b4103c4c032b5105c2b43b21c423104c306,[0x94768543210,0x94786543120,0x95875643210,0x95857643120,0x95875634210,0x95857634120]⟩) (.leaf ⟨[7,41,50,74,81,140,276,385],0x674ba9021818a7872640a385bc19b3425c0398405239296154c1b036b5a028,[0x16e874365120,0x172874251630,0x172782415630]⟩)) (.leaf ⟨[13,22,42,81,131,352],0xcabba990180427b193652345672543c8657348b938625a7947c16856807bc9aabc,[0x124847365102,0x124843756120,0x127638754210,0x120847632510,0x12f586710432,0x12b843761520,0x12e748562310,0x12b847316502,0x12e745826301]⟩))) (.node (.node (.node (.leaf ⟨[56,75,149,294],0x8c7ba94ba8a30719016586125c42c340772436536b2c80951681560c879ab,[0x59758643210,0x59785634120,0x59875364102,0x5a864753210]⟩) (.leaf ⟨[13,19,42,97,148,324,386],0x42cba90b1869a71746b360521513468aa05398c28572c92810ac8b0a2c309b76,[0x160873620451,0x166368701452,0x167741680253,0x167368207514]⟩)) (.leaf ⟨[15,50,97,148,200,273],0x460ba972b8a8c790956381a5433c84ac6735b013426705b31c0495204115c28,[0xfa685743210,0x102658743201,0x104678543120,0x107675842130,0x102687451320,0x10f867543210]⟩)) (.node (.node (.leaf ⟨[15,49,82,104,148],0xc0ba01ba988142724c36512345c635c475ab36837862ba49671b856790a899abc,[0xad864753210,0xae785642310,0xb3867543120,0xad867453201,0xae786542301,0xb3865743102,0xb1876543021,0xb1875643012,0xac786540321,0xbb876540321,0xbe876543210,0xbe875643201]⟩) (.leaf ⟨[13,22,42,81,100,152,161,194,259],0xc12ba93b688507aa136597c5163b40a08a32746729b24817950c92c08b51,[0x17c827564130,0x17c872651430,0x17c854217630]⟩)) (.leaf ⟨[15,52,81,98,146,161,324],0xca0ba951284b3791546c23c543654c847365ba99862a67b1a7980b7689abc,[0x13f876543120,0x13f876453102,0x140874653210,0x141876543210]⟩))))

private def subTree_5 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31],0x8453b22c3490c7bc9b012ba98765621a83741765a843730651a256790a31a4819560b,[0xc876543210,0xc876543201,0xc876543021,0xc876540321,0xc876504321,0xd876543210,0xd786543210,0xd768543210,0xd765843210,0xd876543201,0xd786543201,0xd768543201,0xd765843201,0xd876543021,0xd786543021,0xd768543021,0xd765843021,0xd876540321,0xd786540321,0xd768540321,0xd765840321,0xd876504321,0xd786504321,0xd768504321,0xd765804321,0xe876543210,0xf876543210,0xf867543210,0xf687543210,0xf865743210,0xf685743210,0xf658743210,0xf876543201,0xf867543201,0xf687543201,0xf865743201,0xf685743201,0xf658743201,0xf876543021,0xf867543021,0xf687543021,0xf865743021,0xf685743021,0xf658743021,0xf876540321,0xf867540321,0xf687540321,0xf865740321,0xf685740321,0xf658740321,0xf876504321,0xf867504321,0xf687504321,0xf865704321,0xf685704321,0xf658704321,0x10876543210,0x10786543210,0x10768543210,0x10765843210]⟩) (.leaf ⟨[15,49,82,100,162,321,400],0xabba9120841278c36534c562354784356ba95762ab89671b6980ac789abc,[0x148786453210,0x148874653201]⟩)) (.leaf ⟨[7,25,42,84,97],0x4267936bc1ba987014c56327085150294a8c56032578ba24990a5217cc8ba3093b76,[0xc6876543210,0xce875624310,0xce785624310,0xce872456310,0xce782456310,0xd5876453210,0xce876542130,0xce786542130,0xce874265130,0xce784265130,0xd5874635120,0xce872431560,0xce782431560,0xd5876421530,0xce874213650,0xce784213650,0xd5874612350,0xd5872164530,0xd5871246350]⟩)) (.node (.node (.leaf ⟨[15,81,162,304],0x8c2ba9a4580b8712746c343a50316459603721b865120498b503168719b036729ac,[0x71548763210,0x71584673201,0x7c857643021,0x7c875463012,0x7d854763021,0x7e684753120,0x7e648573102,0x7c857640321,0x7c875460312,0x7d854760321,0x7e684751320,0x7e648571302,0x80875643210]⟩) (.leaf ⟨[15,50,84,97,145,200,292,386],0xc01ba99038125734c658645c2364c75836a948b295971867a0ba7b89abc,[0x16c756842130]⟩)) (.leaf ⟨[13,22,42,67,145,289],0x90cba9a01813b793426c5213547765438c824356b9457268a958617c6780ba9abc,[0x115768543210,0x113784365210,0x116867354120,0x114863754120,0x117583674210,0x118658743120,0x113874632510,0x116687531420,0x117853762410,0x114683571420,0x118568471320,0x116874326510,0x118783625410,0x118873264510,0x119872654310]⟩))) (.node (.node (.node (.leaf ⟨[15,49,208],0xc82940ba9816327a5436407a5815bc7461bc3029a38652abc027561c0b879a10bc924,[0x3d785643210,0x3d758643210,0x42687543210,0x43876453210,0x43867453210,0x44687453210,0x45785643210,0x45758643210,0x42687543120,0x43876453120,0x43867453120,0x44687453120,0x45785643120,0x45758643120,0x42687541320,0x43876451320,0x43867451320,0x44687451320,0x45785641320,0x45758641320,0x46876543210,0x46867543210]⟩) (.leaf ⟨[7,25,42,84,97,140,274],0x94cba9ab0830b7c23164501253412346c87635c78526b65718b56807a999aabc,[0x159768543210,0x157874653201,0x157786435021,0x157784620531,0x157876402351,0x162876542310,0x162785624130]⟩)) (.leaf ⟨[15,49,82,162,193,276],0xc1bba901c8a42753246786354c2364c45a36b97878526ba5781b6970a989abc,[0xf4875463210,0xf5857642310,0xf7876542310,0xf9876543210,0xf9875643201,0xfa857643210,0xfb876543210]⟩)) (.node (.node (.leaf ⟨[39,89,138,276,416],0x152ba9057884a7c9061b60153ab346c46b3ca78c25a02c81a4093406c2992b,[0xa2782653410,0xa2872635140]⟩) (.leaf ⟨[7,41,50,76,81,138,148,352],0xca0ba909b831c7214365234586524372534c87625948716b56807acb99aabc,[0x176876543210,0x171784310652]⟩)) (.leaf ⟨[7,25,98,168,336,388],0x817ba904c86b07c24683925696b45a20635a4582b10953a1792bac50b198a1c076,[0x139265178430,0x139621587430,0x139267851403,0x139628715403,0x139782651043,0x139876215043]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25],0x914576c8012b59346a2b0ba98765352a9c1481b057c373c461820a603ca47189ac7b289065,[0x28876543210,0x28867543210,0x28687543210,0x28865743210,0x28685743210,0x28658743210,0x29876542310,0x29875642310,0x29857642310,0x29587642310,0x29876524310,0x29875624310,0x29857624310,0x29587624310,0x2a876543210,0x2a867543210,0x2a687543210,0x2a865743210,0x2a685743210,0x2a658743210,0x29876542130,0x29875642130,0x29857642130,0x29587642130,0x29876524130,0x29875624130,0x29857624130,0x29587624130,0x2a876543120,0x2a867543120,0x2a687543120,0x2a865743120,0x2a685743120,0x2a658743120,0x2a876521430,0x2a867521430,0x2a687521430,0x2a865721430,0x2a685721430,0x2a658721430,0x2a876512430,0x2a867512430,0x2a687512430,0x2a865712430,0x2a685712430,0x2a658712430,0x2b876543210,0x2b786543210,0x2b768543210,0x2b765843210]⟩) (.leaf ⟨[13,22,42,81,161,194,259],0xca0ba91bc89317229463362547823456c745368b945627a89587167809cbaabc,[0x155874365210,0x14d478365210,0x14d462857310,0x156438765210,0x155847632510,0x14d487632510,0x156483672510,0x14d426583710,0x156475328610,0x14d435728610,0x14d453276810]⟩)) (.leaf ⟨[31,98,161,196,296,321],0x21ba912685347c4c5634c5ab3456877583ba67a2b89671a889b0799abc,[0xe7867543210,0xe8867543210]⟩)) (.node (.node (.leaf ⟨[31,97,162,324,385],0x5c0ba9012812474356c3465c9b346587a9b356788672b96781b978a09aabc,[0x95578641320,0x95865741320,0x95578614320,0x95865714320]⟩) (.leaf ⟨[28,37,42,70,81,137,146,259],0x9a8ba963783527412c6a046b51878c049320135857420c046171302b653c9a,[0x173638754210,0x173673842510,0x173687325410,0x174874365210,0x171784365210,0x171738452610,0x171743826510]⟩)) (.leaf ⟨[7,26,41,81,100,386],0x6c0ba94b38a4678c46297125ac137462057b3c8a95827ba038517b29a01303b49c,[0x12a867453120,0x12a687453120,0x12a864735120,0x12a684735120,0x12b872541630,0x12b782541630,0x12b875214630,0x12b785214630]⟩))) (.node (.node (.node (.leaf ⟨[27,101,134,385],0xc01ba9a028134794c63582354c39b456a725836b7a4762c895671b8978a09abc,[0x5b876354210,0x5b873654210,0x5b875463120,0x5b875436120,0x5c876452310,0x5d876452310,0x5c874652310,0x5d874652310,0x5c876425310,0x5d876425310,0x5c874625310,0x5d874625310]⟩) (.leaf ⟨[21,38,56,73,138,196,259],0xca0ba90bc82917331469132546c82345b778536658279476189567089aacbabc,[0x157827164350,0x157872614305,0x156486751032,0x163672814350,0x169846723150,0x169872461350,0x163627184305]⟩)) (.leaf ⟨[15,50,81,148,224,289],0xc0bba9a018342751236423457654c49a3b657885726ba58617a96780b9c9abc,[0xfb785643210,0x109768543201,0x109785643120,0x10a786542310,0x10e785643210,0x10f768543210]⟩)) (.node (.node (.leaf ⟨[15,49,82,148,296],0x65bba971c81c476a4762b23059cc214509238569732014386145a45a0328ba97c,[0xaf876543210,0xb2786543210,0xb2768543120,0xae867453201,0xb4658743102,0xae876453021,0xb4685743012,0xbb865740213,0xbf876543210,0xc0876543210]⟩) (.leaf ⟨[7,25,44,84,98,138,193,274,289],0x45cba90ba83647927865a815061342989231c73624c9071c5b02c1540ba8,[0x17d758643210,0x17c783652410,0x17c876325410]⟩)) (.leaf ⟨[15,52,81,98,146,161,280],0xca0ba902183b27424365c8345c56c448735ba95627a867b1a7980b9689abc,[0x13e865743210,0x13f876543120,0x13f867543102,0x140865742310,0x142865743210]⟩))))

private def subTree_6 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15],0x7c092b39a02b5341c3680a687192ba9876548521c74b301746ca3248652abc1631ab87509,[0x11876543210,0x11867543210,0x11687543210,0x11865743210,0x11685743210,0x11658743210,0x11865473210,0x11685473210,0x11658473210,0x11654873210,0x11876543201,0x11867543201,0x11687543201,0x11865743201,0x11685743201,0x11658743201,0x11865473201,0x11685473201,0x11658473201,0x11654873201,0x11876543021,0x11867543021,0x11687543021,0x11865743021,0x11685743021,0x11658743021,0x11865473021,0x11685473021,0x11658473021,0x11654873021,0x11876540321,0x11867540321,0x11687540321,0x11865740321,0x11685740321,0x11658740321,0x11865470321,0x11685470321,0x11658470321,0x11654870321,0x12876543210,0x12786543210,0x12768543210,0x12765843210,0x12765483210,0x13876543210,0x13875643210,0x13857643210,0x13587643210,0x13875463210,0x13857463210,0x13587463210,0x13854763210,0x13584763210,0x13548763210,0x13876543201,0x13875643201,0x13857643201,0x13587643201,0x13875463201,0x13857463201,0x13587463201,0x13854763201,0x13584763201,0x13548763201,0x13876543021,0x13875643021,0x13857643021,0x13587643021,0x13875463021,0x13857463021,0x13587463021,0x13854763021,0x13584763021,0x13548763021,0x13876540321,0x13875640321,0x13857640321,0x13587640321,0x13875460321,0x13857460321,0x13587460321,0x13854760321,0x13584760321,0x13548760321,0x14876543210,0x14867543210,0x14687543210,0x14865743210,0x14685743210,0x14658743210,0x14865473210,0x14685473210,0x14658473210,0x14654873210]⟩) (.leaf ⟨[15,81,98,146,164,276,289],0x4c3ba972a818574a5061386255174b0743b621a39b242061c6b10230c9785,[0x147876543210,0x146876453201,0x146786543210,0x146678543021,0x149876543210]⟩)) (.leaf ⟨[11,21,38,97,152],0xa14b7ba98192a732896576325083654a9270634854b1230998501472654308c1a7b,[0xc7867542310,0xca874625310,0xcf687524310,0xd2864372510,0xd3785362410,0xd6867452301,0xca874652130,0xcf687542130,0xd2864327150,0xd3785326140,0xd6867425031,0xd1786251430,0xd8874631520,0xd1786215340,0xd8874613250,0xd7867154320,0xd9876543210]⟩)) (.node (.node (.leaf ⟨[15,49,208,352],0xc76ba9132832470840640a5b5bc479813b627a61b2a538027516ab98a5809c7c914,[0x72768543210,0x7f687543210,0x7f867453210,0x80768543210,0x7f687543120,0x7f867453120,0x80768543120,0x7f687541320,0x7f867451320,0x80768541320]⟩) (.leaf ⟨[15,81,98,148,161,200,274,292],0xc10ba9012842c762436c73453654ca9b3567856295871b6780ab989aabc,[0x16b876540321]⟩)) (.leaf ⟨[7,25,42,84,97,385],0x31cba97b0881b74756c96245ac296450705736a250321694a421950398a02188c7,[0x117875624310,0x117785624310,0x117872456310,0x117782456310,0x117876542130,0x117786542130,0x117874265130,0x117784265130,0x117872431560,0x117782431560,0x117874213650,0x117784213650]⟩))) (.node (.node (.node (.leaf ⟨[15,49,448],0x617ba99538c3872cb608c56173954c208203b61977ba21034640612953851207b94ac,[0x44875643201,0x44857643201,0x44587643201,0x44875463201,0x44857463201,0x44587463201,0x44875643021,0x44857643021,0x44587643021,0x44875463021,0x44857463021,0x44587463021,0x44875640321,0x44857640321,0x44587640321,0x44875460321,0x44857460321,0x44587460321]⟩) (.leaf ⟨[7,25,42,82,161,196,268],0x90cba9a02814a7c3146523b547823465c78536c47628a6571b856807a9b99abc,[0x15a684753210,0x15a648573201,0x14f876435021,0x162687430521,0x163758642310,0x163785462301]⟩)) (.leaf ⟨[15,81,98,146,161,304],0x71bba94528895712c769a0365a1046843b012cc6820431550a1c92c0a7b2487,[0xf8854763210,0xfb874653210,0xfb847563210,0xf8854762310,0xfb874652310,0xfb847562310,0xfc865743210]⟩)) (.node (.node (.leaf ⟨[71,184,265,274,292],0xc0bba921c8a217439a65b13254853476453878625ba47816b956708a99abcc,[0xa3873654210]⟩) (.leaf ⟨[11,22,37,81,104,162,280,388],0xc0bba9901821a712c6356325485346c7453837628948716a56807bca9b9abc,[0x172584732601]⟩)) (.leaf ⟨[31,97,162,196,292,322,385],0x715ba90128c2373c4664c52364b57856734ba9ab8298b189a06579abc,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,56],0x5a86170b532034aba9876746091537c92541cb2473460a1c23b993258b1a60824b690c1a87,[0x2a872651430,0x2a827651430,0x2a287651430,0x2a872615430,0x2a827615430,0x2a287615430,0x2a872165430,0x2a827165430,0x2a287165430,0x2b843765210,0x2b483765210,0x2b438765210,0x2a872651403,0x2a827651403,0x2a287651403,0x2a872615403,0x2a827615403,0x2a287615403,0x2a872165403,0x2a827165403,0x2a287165403,0x2b843765201,0x2b483765201,0x2b438765201,0x2a872651043,0x2a827651043,0x2a287651043,0x2a872615043,0x2a827615043,0x2a287615043,0x2a872165043,0x2a827165043,0x2a287165043,0x2b843765021,0x2b483765021,0x2b438765021,0x2b843210765,0x2b483210765,0x2b438210765,0x2b843201765,0x2b483201765,0x2b438201765,0x2b843021765,0x2b483021765,0x2b438021765,0x2c876543210]⟩) (.leaf ⟨[19,28,38,74,97,133,265],0x306ba994a88b2767586316935141054239b42c3085812b0ac410921b05cab768,[0x156758643210,0x155784653120,0x155876451320,0x150867425310,0x157786324510,0x157873625410,0x150684723510,0x153658714320,0x158876354210,0x158783652410]⟩)) (.leaf ⟨[31,97,162,196,296,336],0x103ba9a058c9b722bc6876592148365730a7c82903621c8584036741a9b,[0xe8876543210]⟩)) (.node (.node (.leaf ⟨[31,97,162,200,292],0x40bba9a568923705186c80a5c324189b2713463c721078412a19c0b69bc25,[0x95758643210,0x95785643201,0x96876542310,0x96867542301]⟩) (.leaf ⟨[19,28,37,70,137,162,266,321],0xc5ba967a8218797836414b50239241056a613b88b423653014260c4c5a978,[0x173548763210,0x173875462310,0x16f875426310,0x175687425310,0x175746823510,0x16f548723610]⟩)) (.leaf ⟨[7,25,42,100,146,321],0x957ba926b81c479842607b354ac5041b8a0837b10312c5a468a10741c086329c9b,[0x114837265410,0x122847563102,0x12a487563021,0x12c486735120,0x133867543210,0x131863540721,0x132768430521,0x130587214603,0x134867253401]⟩))) (.node (.node (.node (.leaf ⟨[51,77,134,266],0x806ba967584ca792946a110b542c7324158a513086318209b9431052c038267a,[0x5b876543210,0x5e786534210,0x5e786354210,0x5e876532410,0x5e876352410,0x5f875643210,0x5f785642310,0x60876543210,0x5f875463210,0x5f785462310,0x60876453210,0x61874653210]⟩) (.leaf ⟨[11,21,38,56,193,322,388],0x80cba921683627924643759b075840abc4a358759128b67b10cab507843c1a39,[0x153287165430,0x153827615403,0x153872651043]⟩)) (.leaf ⟨[15,49,82,193,276,416],0x1a5ba9c2b82b470326a843513c04a701345cb8978204c567108948607619b2a,[0x105786453120,0x10a857641320,0x10c876542310,0x10d685743210]⟩)) (.node (.node (.leaf ⟨[15,49,82,148,224],0xc1ba02ba98350170143662345735c429ab3657887652ba48761b956870a9c9abc,[0xb5875643210,0xb5857643120,0xb5876543201,0xb5856743102,0xb5867543021,0xb5865743012,0xbd876543210,0xbf876543210,0xbf875643201,0xbf857643021]⟩) (.leaf ⟨[7,41,50,76,81,138,148,352,385],0xca0ba909b831c743265243581254376435c85726958617b6780acb99aabc,[0x17b584321760]⟩)) (.leaf ⟨[15,49,82,100,152,162,193],0x62071aba9893127573b649b050bc94c24531a1c642a584731a58c04c88a1b,[0x140876543210,0x140845673210,0x140867452310,0x140854762310]⟩))))

private def subTree_7 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7],0x542206c10403c7b9c3a816b1ca92a67198b5ba987654319a3647802875b32604138b95a4720c,[0x15876543210,0x15876453210,0x15874653210,0x15847653210,0x15487653210,0x15876435210,0x15874635210,0x15847635210,0x15487635210,0x15874365210,0x15847365210,0x15487365210,0x15843765210,0x15483765210,0x15438765210,0x15876543201,0x15876453201,0x15874653201,0x15847653201,0x15487653201,0x15876435201,0x15874635201,0x15847635201,0x15487635201,0x15874365201,0x15847365201,0x15487365201,0x15843765201,0x15483765201,0x15438765201,0x15876543021,0x15876453021,0x15874653021,0x15847653021,0x15487653021,0x15876435021,0x15874635021,0x15847635021,0x15487635021,0x15874365021,0x15847365021,0x15487365021,0x15843765021,0x15483765021,0x15438765021,0x16876543210,0x16875643210,0x16857643210,0x16587643210,0x16875463210,0x16857463210,0x16587463210,0x16854763210,0x16584763210,0x16548763210,0x16875436210,0x16857436210,0x16587436210,0x16854736210,0x16584736210,0x16548736210,0x16854376210,0x16584376210,0x16548376210,0x16543876210]⟩) (.leaf ⟨[15,81,98,146,164,280,289],0x185ba9790820a73073621964553641a87349034b21c06b2144210cbc89a85,[0x145684573210,0x145864752301,0x14a876543210]⟩)) (.leaf ⟨[7,26,41,81,388],0x8a0ba957b8236771569494753821b24056694320b46820ac502316acb3510491ac87,[0xcc876453210,0xd3867453201,0xd3687453201,0xd3864735201,0xd3684735201,0xcb874652031,0xcb876425031,0xd5874365120,0xd4853721640,0xd4583721640,0xd4857312640,0xd4587312640,0xd9874321650,0xd9784321650]⟩)) (.node (.node (.leaf ⟨[7,25,97,385],0x41cba970b881575346ca62351ca564902bc7036b89398256147a0671a9b83298a0271c,[0x81876352410,0x81873652410,0x81638752410,0x81368752410,0x81876325410,0x81873625410,0x81638725410,0x81368725410,0x81635287410,0x81365287410,0x81632587410,0x81362587410,0x81876352140,0x81873652140,0x81638752140,0x81368752140,0x81876325140,0x81873625140,0x81638725140,0x81368725140,0x81635287140,0x81365287140,0x81632587140,0x81362587140,0x81635241870,0x81365241870,0x81632541870,0x81362541870,0x81635214870,0x81365214870,0x81632514870,0x81362514870]⟩) (.leaf ⟨[15,56,81,98,146,164,276,289],0xc81ba9675828a70a076147435120409432154362c35b1456203cb9c2867,[0x16b876450312,0x16b786540321,0x16b678540132,0x16d876543210]⟩)) (.leaf ⟨[7,25,42,84,161,321],0x387ba959682ba7042b687805a9a61425b14237600132496b6051347995c013cc8a,[0x114857623410,0x114586714320,0x118842576310,0x119648375210,0x114857641230,0x114586732140,0x118485267130,0x119463857120,0x118842531760,0x119648321750,0x118485213670,0x119463812570]⟩))) (.node (.node (.node (.leaf ⟨[15,112,400],0x913ba90458c8b721769a6c0579a0644623b50ac7ba2c4315354160c2b52c0a6b37188,[0x46857463210,0x46587463210,0x46854763210,0x46584763210,0x46857463201,0x46587463201,0x46854763201,0x46584763201,0x46857463021,0x46587463021,0x46854763021,0x46584763021,0x46857460321,0x46587460321,0x46854760321,0x46584760321]⟩) (.leaf ⟨[11,21,38,76,146,289,448],0xca0ba94b2803b73456213547126438c874365ba78c25665817b56708ac999abc,[0x15d876542310,0x162578621430,0x162758261403,0x162785216043]⟩)) (.leaf ⟨[15,50,81,148,161,322],0x904ba951b823c7aa856172350b3b6491c736098246127ca87a166520c2457cb,[0xf4876543120,0xfd768453201,0xfe785642310,0xff876542310,0x100876543201,0x101865743210,0x102857643210]⟩)) (.node (.node (.leaf ⟨[15,49,82,162,193],0xc0b91cba98a41271243686345c73654c25a63b978485726ba9578b1697a089abc,[0xa4857643210,0xa5876543210,0xa4875463210,0xa5867453210,0xa5854763210,0xa5845673210,0xa4857642310,0xa5876542310,0xa4875462310,0xa5867452310,0xa5854762310,0xa5845672310,0xa6857643210,0xa6875463210]⟩) (.leaf ⟨[13,19,74,97,134,176,276,296],0x68cba9a7b81237640569b01459b2485413a0c8a27925714b7960c521c03cab,[0x172128746350,0x178657824310]⟩)) (.leaf ⟨[31,97,162,196,296,322,385],0x230ba99ba8a6b7142603455c147938c973056152c7458178c01068c9a,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[63,193,322],0xc60ba904181247c35c691752342934687ab537685682ba987b1978a09abc,[0x2d876543210,0x2d876542310,0x2d876524310,0x2d876254310]⟩) (.leaf ⟨[11,21,44,82,97,134,385],0x4abba99c1823c7302645013524125436c764358b985726c58617b6780a99aabc,[0x156867354210,0x156863745120,0x14f857642310,0x159857642310,0x157854762310,0x15a874652310,0x157857426130,0x15a876425130]⟩)) (.leaf ⟨[75,112,149,168,280,294],0x21bba991284537c3456a8c3455c64a68387c29b78a1b96970b8679abc,[0xe9764853210]⟩)) (.node (.node (.leaf ⟨[31,97,162,292,448],0xc01ba972382347345646c59ba46587a9b356788562ba5871b96780a9c9abc,[]⟩) (.leaf ⟨[7,42,52,73,82,140,145,289],0x9cbba9a1084017c03264524358c1254376435c85726b58617a67809b99aabc,[0x175847536210,0x175874563120,0x173876521430,0x174876154320,0x176865743210]⟩)) (.leaf ⟨[14,21,41,112,131,322],0xca0ba9912803c7a3946512b53478345625836b79645278a947618a5670c8b9cabc,[0x124857264130,0x12d687254031,0x12d843765012,0x12e638754102,0x124857621430,0x12d687520431,0x12d843670512,0x12e638571402,0x134748625310,0x134748263510]⟩))) (.node (.node (.node (.leaf ⟨[39,89,138,148],0xca8901ba980123723456c12345b835c64a745c3946b72a8576b198697a089abc,[0x5c876543210,0x5e876524310,0x5f873652410,0x5e876542130,0x5f873625140,0x5f876341520,0x5f876314250,0x62876354210,0x63876543210,0x64876543210,0x64875621430]⟩) (.leaf ⟨[7,25,42,52,193,322,388],0x4c2ba939b88607a0866c4503291742c35b1342c03a2472851461560c757989ab,[0x152487365210,0x152847635201,0x152874653021]⟩)) (.leaf ⟨[15,81,98,148,161,304],0xc0bba990183427512364c2345765449a3b6578857269b58617b96780ac9aabc,[0x109847563210,0x109874653120,0x10b845671320,0x10e874652310,0x10e847562130,0x110856473210]⟩)) (.node (.node (.leaf ⟨[15,49,82,148,352],0xc0bba9a41831572123646345875c4329a3b657887625ba48716b956807a9c9abc,[0xb0865743210,0xb6768543120,0xb0867543201,0xb6765843102,0xbd786542310,0xbe867543120,0xbe865743102,0xc0857643021]⟩) (.leaf ⟨[7,25,42,76,146,224,289,336,388],0x160ba9c7189b575236382503c49a4b30875a20826715889403c6ba1a9c1b,[0x17a678215043]⟩)) (.leaf ⟨[15,49,82,100,162,193,280],0x153ba9602802874ab461471537ca41c5b362086025a329c1a9860793bc024,[0x13e876543210,0x141864573210]⟩))))

private def subTree_8 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[127,385],0x450ba90c1812c7312645273564937456a563786b82a978b19a89a0bc,[]⟩) (.leaf ⟨[15,52,81,161,194,274,296],0x237ba96b4845871c156970b541904b562397803627a8a8c199410ca206acb,[0x145685743021,0x146758643021,0x144758640321]⟩)) (.leaf ⟨[19,37,70,137,266],0x918ba9cba853b742156307645028a704289c4523cb13072516802c1938430176a49b,[0xc5382765410,0xc5837265401,0xd0876543210,0xd1847635210,0xd1486735201,0xda548763210,0xd1768432510,0xd1674832501,0xda875462310,0xdb875426310,0xd8867524310,0xdc687524310,0xdc756823410,0xd8685724301,0xdb548723610,0xdd856473210,0xdd584673201,0xdd648572310,0xdd465872301]⟩)) (.node (.node (.leaf ⟨[14,19,37,73],0x15c65a9b81ba9872739564602a58091324aca02463b783bc0246326041b7c47b301985,[0x81876543210,0x82875364210,0x83867354210,0x83687354210,0x83863752410,0x83683752410,0x84876543201,0x82875634120,0x83867534120,0x83687534120,0x83863572140,0x83683572140,0x84876453021,0x82876531420,0x83865731420,0x83685731420,0x83865371240,0x83685371240,0x84874650321,0x85876425310,0x86876435210,0x86786435210,0x86874632510,0x86784632510,0x87876524310,0x86874362150,0x86784362150,0x87876254130,0x87872651430]⟩) (.leaf ⟨[15,49,84,98,152,193,274,416],0x1bba94328a2372c465346586c475836ba9752b6858a1b6970ac7899abc,[0x16d785642310]⟩)) (.leaf ⟨[19,28,37,42,70,73],0x8c2a010132ba9879b435673b465c375694a824ac834967c2657ba15689b0789abc,[0x112876543210,0x112875643201,0x112875463021,0x112874560321,0x11a875426310,0x11b876543210,0x11b786543210,0x11b875642310,0x11b785642310,0x11c876504321,0x11b875462130,0x11b785462130,0x11c876054231,0x11c870652431]⟩))) (.node (.node (.node (.leaf ⟨[7,25,97],0x7c5a612139ba98748b35669240510a784939405b32a3c406218b70b7241ac68826ba07c9,[0x47876543210,0x48876352410,0x48873652410,0x49876542310,0x49786542310,0x48876325410,0x48873625410,0x49876524310,0x49786524310,0x49874265310,0x49784265310,0x49872465310,0x49782465310,0x4a876543210,0x48876352140,0x48873652140,0x49876542130,0x49786542130,0x48876325140,0x48873625140,0x49876524130,0x49786524130,0x49874265130,0x49784265130,0x49872465130,0x49782465130,0x4a876543120,0x49874231650,0x49784231650,0x49872431650,0x49782431650,0x4a876521430,0x49874213650,0x49784213650,0x49872413650,0x49782413650,0x4a876512430,0x4a872165430,0x4a871265430]⟩) (.leaf ⟨[7,41,50,74,84,140,145],0x65b051ba98940b721376813245cb8ca94c8723b79c32a32461a478c0a210579b,[0x157875643210,0x157857634201,0x157867543021,0x155867510432,0x164865473210,0x165876534201,0x165867543210,0x165856743021]⟩)) (.leaf ⟨[15,52,81,98,146,289],0xc0bba9a2189127323c6458435c3564c784356ba946729a857a1b6980b789abc,[0xf4874653102,0xf4784563120,0xfd876543021,0x103786543210,0x103876453201,0xff874653201,0xff784563210,0x104876543210,0x105874653210]⟩)) (.node (.node (.leaf ⟨[15,49,82,162,321],0xcabba910c8021753126486354c73546c2943ab578456278ba95871b6780a99abc,[0xa7876543201,0xa7785643210,0xa8875463210,0xa9786453210,0xa9874653201,0xaa876543210,0xa7876542301,0xa7785642310,0xa8875462310,0xa9786452310,0xa9874652301,0xaa876542310,0xab876543210]⟩) (.leaf ⟨[7,56,73,82,138,164,276,289],0x320ba9a2781647509c6ba78b51cb6485c13661524784a106953021493928ab,[0x170827615430,0x177623741805]⟩)) (.leaf ⟨[31,97,162,196,296,336,385],0x710ba92138c2473c5643c55b64876483b7a5b2789671b889a06a99abc,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[31,225,290],0x8acba9675829b7302364132535041687461320585042a196946187718090cb,[0x2e876543210,0x2e867543210,0x2e876542310,0x2e867542310,0x2e876524310,0x2e867524310]⟩) (.leaf ⟨[11,22,49,98,140,193,261],0x9c1ba963b8a23741426a4085cb5c047987b53209a05423a28615087a095171b4,[0x14d537864210,0x150874631520,0x151578642310,0x15a687352410,0x154564871320,0x158684517320,0x158548726130,0x15b726485310]⟩)) (.leaf ⟨[43,85,140,146,262,385],0xc01ba9a028148723465c72354b83764ca4573b9856c2968b1a89a0679abc,[0xea786542310,0xeb784653120,0xeb786435210,0xec876543210,0xed786543210]⟩)) (.node (.node (.leaf ⟨[31,97,162,324,392],0x517ba901b823a74c3696045978046123c9237a34820792613086502c4581b,[0x96687504231,0x96865704321]⟩) (.leaf ⟨[14,35,52,73,82,133,273,392],0xc1ba954a8138732561c9865c0767b4a862341ab02797541322c30b948a3bc,[0x171472863150,0x176863275410,0x172583246710]⟩)) (.leaf ⟨[7,41,81,100,138,274],0x541ba9a6b83c87029367590251487a493146390263524a080271a878c026cbcba9,[0x119438765210,0x121876532041,0x12c586473021,0x12c854637021,0x133874365021,0x131782451630,0x131874215630,0x134875164320,0x134781546320]⟩))) (.node (.node (.node (.leaf ⟨[39,89,138,276],0x351ba9c2a808b792c76347065139a9342c6b430214c2507460175b9720416c8a,[0x5d876543210,0x5f782653410,0x5f872635140,0x5f786241530,0x5f876214350,0x63874263510,0x63784236150,0x65876543210,0x65875621430]⟩) (.leaf ⟨[11,21,97,140,146,290,324],0xc36ba9690850b7348162a38549124b3c824350671752b04a156257016c7899ab,[0x154218765430,0x160867410532,0x160864701352,0x161368710542]⟩)) (.leaf ⟨[15,50,81,161,324,392],0xc40ba909c821571326482354c36745c9b6357875826a957a168968b07ab9abc,[0xf9854763201,0x100856743021,0x100865470321]⟩)) (.node (.node (.leaf ⟨[15,49,82,100,392],0x9acba932088017c126450365c417346c24837a97b52a6865b179856709a8b9abc,[0xaf854763210,0xaf584763210,0xaf857463201,0xaf587463201,0xaf857643021,0xaf587643021]⟩) (.leaf ⟨[7,25,42,76,146,224,292,336,385],0x961ba9273810c75b4638050384ba4b308c5726a72516a8ca0394c1299c1b,[]⟩)) (.leaf ⟨[15,52,81,98,146,161,448],0xa1ba913289b4724568c35435c46486375ba956729a867b1a7980bc689abc,[0x142865743210,0x142856473210]⟩))))

private def subTree_9 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[63,449],0xc73ba9942865a72156360512a8264503081364740b231957410981980bc,[]⟩) (.leaf ⟨[15,49,84,162,193,274,352],0x8c7ba959680ba71241616256534271032684a43520ca30419a28043c5879b,[0x149758643210,0x148867542310,0x14a758642310]⟩)) (.leaf ⟨[7,25,42,52,193],0x431c75ba98058278320692615ab78c943aac0b3941b462c5720a4167b69ba0c10823,[0xc4687154320,0xca875614302,0xca857614302,0xcb687524310,0xdb876543210,0xdb867543210,0xca875641032,0xca857641032,0xcb687542130,0xdb876534120,0xdb867534120,0xdb876521430,0xdb867521430,0xdb876512340,0xdb867512340,0xde876154320,0xde867154320]⟩)) (.node (.node (.leaf ⟨[11,21,97,134],0x9851baba9843b27324769a614505730418274093518c016c2a3bc02315762875068b9a,[0x81638754210,0x83867425310,0x83864725310,0x84658734210,0x88867354210,0x88863754210,0x83867452130,0x83864752130,0x84658743120,0x88867345120,0x88863745120,0x86876521430,0x86875621430,0x89857642310,0x8a876542310,0x8b857462310,0x8c876452310,0x8b854762310,0x8c874652310,0x8d847652310,0x8b857426130,0x8c876425130,0x8b854726130,0x8c874625130,0x8d847625130,0x8e847365210,0x8e843765210]⟩) (.leaf ⟨[15,81,98,146,164,276,289,448],0x281ba979a8104797364365682405b0326471a672105b1434502b138c2a9,[0x16d876543210]⟩)) (.leaf ⟨[19,28,37,42,70,137],0x8c2b1ba98a143793246534bc567123549a875a63c69572c476a1b56790b889abc,[0x113876543210,0x113867542301,0x113867452031,0x113876450213,0x11b876215304,0x11b867213540,0x11d687325410,0x11e876504321,0x11f876504213,0x11f867502431,0x11e876054231,0x11f876053214,0x11f867052341,0x120876543210]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38],0xc13a6758242740aba987609816353b05194a61590b37c95abc12870bc351284629c0b47a,[0x48876354210,0x48867354210,0x48687354210,0x49865743210,0x49685743210,0x49658743210,0x48876534201,0x48867534201,0x48687534201,0x49865473201,0x49685473201,0x49658473201,0x48876543021,0x48867543021,0x48687543021,0x49865437021,0x49685437021,0x49658437021,0x4b876542310,0x4c876542310,0x4c867542310,0x4c687542310,0x4c876452301,0x4c867452301,0x4c687452301,0x4d876542310,0x4d786542310,0x4d768542310,0x4c876425031,0x4c867425031,0x4c687425031,0x4d876524130,0x4d786524130,0x4d768524130,0x4d876254103,0x4d786254103,0x4d768254103,0x4e876543210]⟩) (.leaf ⟨[7,41,50,76,81,138,276],0x5a2ba920486917a1476cb78c5b03c3b420b53984732898601323c80751c9aa1b,[0x15a876543210,0x150683745201,0x150867354021,0x165874261530,0x165782416350,0x166876245310,0x166782654130]⟩)) (.leaf ⟨[15,49,98,148,193,274],0x863ba979b851a73250649c45023b14a0623148b514725ba40816a250629837c,[0xfd678543210,0x106785643210,0x103875642310,0x101867452310,0x100786452310,0x107785642310,0x108857643210,0x109867543210]⟩)) (.node (.node (.leaf ⟨[15,50,84,97,145],0x10c962ba9838a47241365c347568730445613209c697520150bc197725b018b2a,[0xa4865743210,0xa8784653210,0xa7867543210,0xa4867543120,0xa8786453120,0xa7865743120,0xac876543210,0xad876453210,0xae876453210,0xad874653120,0xae874653120,0xaf857643210,0xb0876543210,0xb0875643120]⟩) (.leaf ⟨[7,56,73,82,140,162,276,289],0xcabba910c80917534269c234578234678536476289658179567089abbaabcc,[0x175827516430,0x175287561403,0x175782165043,0x179458367210]⟩)) (.leaf ⟨[27,101,168,208,304,328,390],0xc45ba912b821c730768b356314560378a2cba781bc9460ab0c78a12,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[31,97,385],0x6abba95768958778569089754612c40a3b2013b4ac0142abc34301c2bac420315,[0x2f867543210,0x2f687543210,0x2f865743210,0x2f685743210,0x2f867543120,0x2f687543120,0x2f865743120,0x2f685743120,0x2f867541320,0x2f687541320,0x2f865741320,0x2f685741320,0x2f867514320,0x2f687514320,0x2f865714320,0x2f685714320]⟩) (.leaf ⟨[7,25,42,82,161,321,388],0x93bba90c685187201696475a8a82410c720354a4352c091c6419a15a0b423b68,[0x151684753120,0x151867435120,0x153654387120,0x158732651840,0x158376215840]⟩)) (.leaf ⟨[45,83,134,176,266,385],0x87bba96318c6a7402691ac05472134092534863462c5705c1619805789ab,[0xeb876435120,0xed873654210,0xec873652410,0xee874236510]⟩)) (.node (.node (.leaf ⟨[53,88,168,198,267],0x1bba9a128c23752456c7345683674989c6347a2b858c1ba6980ba79abc,[0x97658743210,0x97685473210]⟩) (.leaf ⟨[7,25,42,76,146,193,276,289],0x3c5ba971285417912b650c45279b348aa8034b67a2812671a4498030acc91b,[0x175685743210,0x175867543120,0x175658721430,0x175876512430]⟩)) (.leaf ⟨[11,21,38,97,152,448],0x518ba942786ba7374604356c86043122053187c1b203a67321b0c5ac609159b874,[0x122872615403,0x12e578624310,0x122872651043,0x12e578642130,0x132584271630,0x132584217360]⟩))) (.node (.node (.node (.leaf ⟨[27,101,134,392],0x587ba963a849b734569aa135022b6453070243c81c02785702148c98102516ba,[0x60876354210,0x60873654210,0x61876534120,0x64876425310,0x65876425310,0x64874625310,0x65874625310]⟩) (.leaf ⟨[7,25,42,84,164,322,385],0xabba99c1821c734569132547823465c784356c658279476189567089abbaabc,[0x159764385210,0x159746835201,0x159478653021,0x169634785210,0x169587436210]⟩)) (.leaf ⟨[15,49,82,193,292,400],0xc1bba9950834270136482456c73542963ba57846728b957816b968a07ca9abc,[0xfb867453210,0x10c876451320,0x10e867451230,0x10f684752310]⟩)) (.node (.node (.leaf ⟨[15,49,82,100,400],0x613ba9c028028795a634a4057978b45b73612c941c253027519b88940bc1abc2a,[0xb0874653210,0xb0784653210,0xb0876453201,0xb0786453201,0xbe876452130,0xbe786452130,0xbe874652103,0xbe784652103]⟩) (.leaf ⟨[7,25,42,84,164,200,304,322,385],0xcabba9910804173926234578234678536658279476189567089abccbaabc,[0x17d672185430,0x17d627815403,0x17d268751043]⟩)) (.leaf ⟨[15,49,82,162,193,276,296],0x9c8ba9ab0843a718016371254523402543c7834526c9067151c60967589ab,[0x13f875463120,0x13f857641320]⟩))))

private def subTree_10 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[63,193],0xc02314ba9814c57253c69762534a3564875ba936886b72a9687b19a798a0bc,[0x17876543210,0x17867543210,0x17876543120,0x17867543120,0x17876541320,0x17867541320,0x17876514320,0x17867514320,0x17876154320,0x17867154320]⟩) (.leaf ⟨[15,50,81,148,161,280,352],0xc0bba9a2183127414365234585c446a3b8978625ba57816a96970bc789abc,[0x142875643210,0x148768543201,0x148865741230]⟩)) (.leaf ⟨[7,25,97,138,276],0x407ba92c4896a713bc652183570a5248068163b425982bac0705198abc2b0a33c976,[0xc6658743210,0xcd678524310,0xcd675824310,0xdc678453210,0xdc674853210,0xcd768542130,0xcd765842130,0xdc768435120,0xdc764835120,0xdc678421530,0xdc674821530,0xdc768412350,0xdc764812350,0xdf768543210,0xdf765843210]⟩)) (.node (.node (.leaf ⟨[7,25,97,386],0x732ba9c5b896c7a8760380452b690412c35b13742c01a235467823615789145068a9ab,[0x84876352401,0x84873652401,0x84876325401,0x84873625401,0x87876453120,0x87874653120,0x8d847653120,0x8d487653120,0x87876435120,0x87874635120,0x8d847635120,0x8d487635120,0x8d845376120,0x8d485376120,0x8d843576120,0x8d483576120,0x8e846251730,0x8e486251730,0x8e842651730,0x8e482651730,0x8e846215730,0x8e486215730,0x8e842615730,0x8e482615730]⟩) (.leaf ⟨[15,81,98,146,164,280,289,448],0x87bba995a86287593643250c541a4130781042ba32701331c041729bc85,[]⟩)) (.leaf ⟨[13,22,35,74,81,164],0xca00b1ba98234a734bc65823457192346c476538ba78562a65871c56790b989abc,[0x114876453210,0x114876435201,0x113783654021,0x11b876432510,0x11e865732041,0x11f785643021,0x121876453210,0x122876542130,0x121876435201,0x122876524103,0x123874265310,0x124873654210]⟩))) (.node (.node (.node (.leaf ⟨[7,25,98],0x928471865aba9875ba31613c605350294c8c145b3076439c27b1a70bc31a8ac7b2089265,[0x49847265310,0x49487265310,0x49842765310,0x49482765310,0x4a658743210,0x49846572301,0x49486572301,0x49846527301,0x49486527301,0x4a654387201,0x4c876453021,0x4c874653021,0x4d857643120,0x4d587643120,0x4c876435021,0x4c874635021,0x4d857634120,0x4d587634120,0x4d854376102,0x4d584376102,0x4d853476102,0x4d583476102,0x4f876543210,0x50876352410,0x50786352410,0x50873652410,0x50783652410,0x51876542310,0x50876325410,0x50786325410,0x50873625410,0x50783625410,0x51876524310,0x51874265301,0x51872465301]⟩) (.leaf ⟨[7,25,44,74,146,161,324],0x9abba91c080317224c65603547715438c82435c37628948716b56807ab9a9abc,[0x153685473102,0x158847650321,0x165876320541,0x166867431250]⟩)) (.leaf ⟨[15,49,82,162,321,388],0xca0ba901c814273246583654c75346c2953a6b7846728a958b176780ab99abc,[0xfd875463021,0x102857642301,0x102586742310,0x104875462310,0x108587462310,0x108854762301]⟩)) (.node (.node (.leaf ⟨[15,50,81,161,276],0xcabba910c83217501263484356c7354c2943ab57846728ba58617a96780b99abc,[0xa5875643210,0xa7785643201,0xa9768543201,0xa8786543120,0xa9865743120,0xac867542310,0xae876542310,0xb1687543210,0xb2875643210,0xb3785643210,0xb4768543210,0xb5786543210,0xb6875643210]⟩) (.leaf ⟨[15,113,146,164,200,276,296,322,385],0x470ba926589cb73bc60815a38467a395962a8241a1520a9c00367b,[]⟩)) (.leaf ⟨[39,89,138,148,268,274,385],0x5c6ba964281b470976b38035ca431b462c0374782592a1c7310501c6ab,[0x13b876543210,0x13b786534210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[31,97,162],0x9a2451ba98365075cb768608b503ca4217170c3b9a743621ac8b4210c8690a925,[0x2f867543210,0x2f876543201,0x30876543210,0x31876543210,0x32876543210,0x32867543201,0x30876542310,0x31876542310,0x32876542310,0x32867542301,0x30876524310,0x31876524310,0x32876524310,0x32867524301,0x33876543210]⟩) (.leaf ⟨[7,25,42,52,76,82,97],0x471a7430a6ba98703295662c385863514250c431c60925982b1c8b1207c8ba94,[0x14b876543210,0x14b876453201,0x14b874653021,0x14b876420531,0x14b874602531,0x14b872064531,0x14b870246531]⟩)) (.leaf ⟨[15,113,146,164,200,385],0x408ba9a128c2371c46323c543754c7b635a965b27a85671b9889a0689abc,[0xec876245310,0xec872643510,0xec876425130,0xec872463150,0xec874621530,0xec874261350]⟩)) (.node (.node (.leaf ⟨[27,101,168,336,390],0xc57ba9a0284517783608b45c31a4c662835413025704c157296078699ab,[]⟩) (.leaf ⟨[7,41,50,76,81,138,276,385],0x9abba91c0832c7231645012534c7534684536c46728958617b6780ab99aabc,[0x16f583746210,0x16f857364120,0x176874261530,0x176782416350]⟩)) (.leaf ⟨[25,42,52,67,133,262],0xca4ba919b830c72031649712534c823456b28536a7476289657189568079cbaabc,[0x116487165320,0x116847615302,0x116874651032,0x131864752310,0x131684572301,0x135548763210,0x131846725130,0x135584736120,0x131648527031,0x135854376102,0x131486275103,0x131468257013,0x136543876210]⟩))) (.node (.node (.node (.leaf ⟨[51,204,261,266],0xc0bba910c8a91743126523a59b4823475968537b75628a47816b956708a9abcc,[0x66875624310,0x66857624310,0x66875264310,0x66857264310]⟩) (.leaf ⟨[11,21,97,140,162,274,324],0x56cba9967803a7120465a815079342161b234870c452342019731b024bcb9c86,[0x15a218765430,0x162768420531,0x162674802351,0x163467280513,0x163642708153]⟩)) (.leaf ⟨[15,50,81,161,352,400],0xabba992183c5713264843575c42943ab578467258ba958617a96780b6c9abc,[0xfc875643210,0x110875643210,0x110875642310]⟩)) (.node (.node (.leaf ⟨[15,49,82,164,200],0x40175aba98805471973626305c532641c78b3a93cb12a8684213ba26c0b829075,[0xb4874652310,0xb4847562130,0xb4876453201,0xb4845761203,0xb4867543021,0xb4854671023,0xb4865740312,0xb4856470132,0xc1857643120,0xc1875463210]⟩) (.leaf ⟨[7,25,42,52,76,146,193,289,322,388],0xc46ba9970828378b1670c5b351243c6253bc39a20471158045696789ab,[]⟩)) (.leaf ⟨[15,81,98,146,161,276,296],0x98cba9c0180127614365c32452354c7563a984672b8958b1767a09ba89abc,[0x141854763210,0x141845672310,0x143876543210]⟩))))

private def subTree_11 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[63,448],0x1cba93428524723569875634ab3456745b3a9876a2b8989617ba67809abcc,[]⟩) (.leaf ⟨[15,50,81,100,152,161,448],0x85cba993b8a127c4a6703520964c25134ba17026ba62715384b80a06891bc,[0x148875643120,0x148857461320]⟩)) (.leaf ⟨[7,42,52,73,145],0x67897aba98c9b0731cb6a8201534a023455b1234c0c64257823451687145607899ab,[0xc5687154320,0xce874526301,0xd1678425301,0xd2853674210,0xd6784563210,0xdc738654210,0xce847562031,0xd1687452031,0xd2835647120,0xdc783645120,0xd6748536120,0xda876521430,0xdd837651420,0xdd873615240,0xe0876154320,0xe1876154320,0xe1867145230,0xe2865743210]⟩)) (.node (.node (.leaf ⟨[7,25,42,52],0x13475a23868b04cba9876c062b350853a14561042367bc1528427b0916ac2157089ab3,[0x82876154320,0x82867154320,0x82687154320,0x89876543210,0x89786543210,0x89768543210,0x82876514302,0x82867514302,0x82687514302,0x89876453201,0x89786453201,0x89768453201,0x82876541032,0x82867541032,0x82687541032,0x89876435021,0x89786435021,0x89768435021,0x89876420531,0x89786420531,0x89768420531,0x89876402351,0x89786402351,0x89768402351,0x89876042315,0x89786042315,0x89768042315,0x8f876543210]⟩) (.leaf ⟨[7,25,42,52,76,82,97,385],0x352ba97ca80967403651a145982614b56b031a14b26c95810bc8702bc8029a,[]⟩)) (.leaf ⟨[11,21,44,50,70,385],0x132ba9c968548720c65a78b50916c14a030753169886023c95a17ba34086242a5c,[0x112876354210,0x11c875642310,0x11f867521430,0x11f687521430,0x122875461302,0x122785461302,0x122875416032,0x122785416032,0x124876245103,0x124786245103]⟩))) (.node (.node (.node (.leaf ⟨[7,25,224],0x943271ba98625071503681c65a02b48c70c7934b256ac2b9018c865192b3a34ba0c89a57,[0x4a287165430,0x4a281765430,0x4a218765430,0x4d876251403,0x4d872651403,0x4d827651403,0x4e587642310,0x4d876215403,0x4d872615403,0x4d827615403,0x4e587624310,0x51487265301,0x51482765301,0x51428765301,0x4d876251043,0x4d872651043,0x4d827651043,0x4e587642130,0x4d876215043,0x4d872615043,0x4d827615043,0x4e587624130,0x51487265031,0x51482765031,0x51428765031,0x51487230651,0x51482730651,0x51428730651,0x51487203651,0x51482703651,0x51428703651]⟩) (.leaf ⟨[21,26,35,73,100,134,392],0xc0bba9a91812a731462523c546652438a97453887625a48716c56807bc9b9abc,[0x158782563401,0x15e857316402,0x162786325410,0x165864705231,0x166785612340]⟩)) (.leaf ⟨[15,49,82,162,321,400],0xcabba9310802171326484356c76542943ab578456278ba95871b6780ac99abc,[0x105876543210,0x109687453210,0x109864753201,0x105876542310,0x109687452310,0x109864752301]⟩)) (.node (.node (.leaf ⟨[15,49,82,164,193],0x45b294ba98150b7a31068236573125487061328bc078a25bc6a713098730c99a4,[0xa9876453210,0xa9845763210,0xa9867543120,0xa9854673120,0xad846751320,0xb2876542310,0xad875461320,0xb2867452130,0xb2854762310,0xb2845672130,0xb7846753210,0xb7875463210]⟩) (.leaf ⟨[15,49,82,100,152,162,193,276,296],0x5bba94218c32761436c2c4535c48763ba682b6971b78a09a75899abc,[]⟩)) (.leaf ⟨[51,77,134,152,266,292,385],0x31bba94028928778465a0c751b8164bc69034c752056c102430c67541a,[0x13c786532410,0x13c876354210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[31,97,386],0x914ba941b82587a856030235643024517b7c0326bac362a04886a1275bc07ac19,[0x32867543021,0x32687543021,0x32865743021,0x32685743021,0x32867540321,0x32687540321,0x32865740321,0x32685740321,0x32867504321,0x32687504321,0x32865704321,0x32685704321]⟩) (.leaf ⟨[19,28,37,42,70,73,176],0x508a46ba983c42729c16867395b732540407c36861b20cba01992b705aa32c96,[0x14c876435210,0x14c876432501,0x14c876342051,0x14c876340215,0x14e876504321,0x14e876054231,0x15c876543210]⟩)) (.leaf ⟨[39,89,138,148,352,385],0xc01ba9902812473856c2385b65c4374763c9a4b25785671b9889a06a9abc,[0xed786524310,0xed786542130]⟩)) (.node (.node (.leaf ⟨[51,77,134,266,385],0xc01ba9a028143792c6452345b9a38645b74583c7a5672c8967b1889a069abc,[0x98786534210,0x98786354210,0x98876532410,0x98876352410,0x99875643210,0x99785642310,0x99875463210,0x99785462310]⟩) (.leaf ⟨[35,44,69,82,137,148,266,273],0x816ba90b58302712c469a7305c91c784265b301a1c2359a1409270a25c3b48,[0x172841375260,0x172483157620,0x172318462750,0x172134826570]⟩)) (.leaf ⟨[7,25,42,52,193,322],0x91bba967a8846730376462509a38041297053218a5c2b0195231b621409b457ca8,[0x114487165320,0x114847615302,0x121874651032,0x122857643021,0x122587463012,0x137876543210,0x136876542310,0x138865724310,0x138685274301]⟩))) (.node (.node (.node (.leaf ⟨[15,50,81,161],0xcab90cba983152702136483245c76354c294a3b578457628ba958671a9678b09abc,[0x67875643210,0x68785643210,0x68758463210,0x69867543210,0x6a876543210,0x69876453210,0x6a867453210,0x6b875643210,0x6c875643210,0x6c857463210,0x69867542310,0x6a876542310,0x69876452310,0x6a867452310,0x6b875642310,0x6c875642310,0x6c857462310,0x6d867543210,0x6d876453210,0x6e876543210]⟩) (.leaf ⟨[39,89,138,148,224,268,274,385],0x340ba927686b8775c6ac6a5ba1749945380932882b195c1090c05ab7,[]⟩)) (.leaf ⟨[15,50,84,97,152,385],0x2c4ba909a890274b062183156b6184c1653b707c6218a35b17c8a870b3ac329,[0x101854763201,0x102784653201,0x101857463021,0x102786453021,0x108678450321,0x108674850231]⟩)) (.node (.node (.leaf ⟨[15,49,82,164,328],0xc46ba959b823071a01646b352c71243c8253a4637c245804a16581570c68799ab,[0xb2854762310,0xb8758463120,0xb2587463201,0xb8574861302,0xb3587643021,0xb3856740312,0xc2876543210]⟩) (.leaf ⟨[11,21,38,56,76,146,193,289,322,388],0xc01ba94028234712368bc56435a46c7453ab576296716980cb7a889abc,[]⟩)) (.leaf ⟨[15,49,82,162,193,276,352],0x953ba9acb8c2479801618256784a75032196b4b726ca04a1621607403b2c8,[0x142876542310,0x143857643210]⟩))))

private def subTree_12 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,481],0x6c0ba957384857758689652c140ab31ba3c04201b2a3c4a421bc30324015,[]⟩) (.leaf ⟨[15,49,82,100,193,280,416],0x9cbba950a81387280697435a52490c132484762103325146081403c75acb9,[0x142867543120]⟩)) (.leaf ⟨[7,41,81,138,276],0x150ba973a835b7148369a642509726140392634570b72c18aa7c120b989406258b13,[0xc7438765210,0xcf876325401,0xd3874365210,0xd6578364210,0xdb583746210,0xcf783652041,0xd3783456120,0xdb857364120,0xd6753846120,0xdd682741530,0xdd867214350,0xe2874261530,0xe2782416350,0xe3768452310,0xe3674825130]⟩)) (.node (.node (.leaf ⟨[7,25,42,84],0x7459266123ba9878b0156183c054307b94a04a7c39a9b5426856c0a128c384b0a9cb17,[0x85876543210,0x86867542310,0x86687542310,0x86865724130,0x86685724130,0x8a658743210,0x83856714302,0x83586714302,0x8b874653201,0x8b784653201,0x8d768543201,0x83857641032,0x83587641032,0x8b876435021,0x8b786435021,0x8d765834021,0x8b874620531,0x8b784620531,0x8d768520431,0x8b876402351,0x8b786402351,0x8d765802341,0x90876543210,0x90786543210,0x91876542310,0x91875624130]⟩) (.leaf ⟨[11,21,44,50,70,97,152,385],0x9a8ba90c788b27271654306541c3546a61b32c4502165641bc12c0a0b32a97,[0x16e876451320,0x16e876415230]⟩)) (.leaf ⟨[7,25,42,82,97,388],0x657ba97368cba74126903205169034518051328b198237ba84b1052840b94a796c,[0x11c874653021,0x11c876435021,0x120862541730,0x120682541730,0x120865214730,0x120685214730]⟩))) (.node (.node (.node (.leaf ⟨[7,56,448],0x528ba91748a6b7301673c569bcb0495a9c53a4841325098676471082a3b89a0b25476c1c,[0x4f872651430,0x4f827651430,0x4f287651430,0x4f872615430,0x4f827615430,0x4f287615430,0x4f872165430,0x4f827165430,0x4f287165430,0x4f872651403,0x4f827651403,0x4f287651403,0x4f872615403,0x4f827615403,0x4f287615403,0x4f872165403,0x4f827165403,0x4f287165403,0x4f872651043,0x4f827651043,0x4f287651043,0x4f872615043,0x4f827615043,0x4f287615043,0x4f872165043,0x4f827165043,0x4f287165043]⟩) (.leaf ⟨[7,26,41,81,164,194,268],0x504ba92c789b6711036549153b6754ba2a1b38286c2a372819ac8a0624c0970b,[0x154648573120,0x151578364201,0x166687350421,0x167856732401,0x167785461230]⟩)) (.leaf ⟨[15,50,84,97,145,280],0xc0bba9a058412732346c512354c36c474836ba95726b859617a867a0b989abc,[0xf5865743210,0x103785643201,0xfe758642310,0xf5867543120,0x103786543021,0xfe756842130,0x103867541320,0x103865741230,0x10a867543210,0x10a865743120]⟩)) (.node (.node (.leaf ⟨[15,49,82,193,292],0xc0bba990c8145733126483456c72345c2963ba57846728b957816b968a07a9abc,[0xa5867453210,0xaa754863210,0xa7857643120,0xaf876542310,0xb3786542310,0xae875461320,0xb2867451230,0xb4784652310,0xb8875643210,0xb9876543210]⟩) (.leaf ⟨[15,49,82,100,148,168,280,321,386],0x15ba961a8c8b7324694785b9bc42c035736298971c5430a0c7610a2b,[]⟩)) (.leaf ⟨[43,85,140,146,224,262,385],0x3a2ba9701881579bc6a68453c9042a1783b460c62b5631224b0690ba1c,[0x13b876532410,0x13c873652140,0x13c876325410]⟩)))) (.node (.node (.node (.node (.leaf ⟨[31,97,416],0x25bba974086087c126954ca5a3742c0606435a7918c269a78561a3409710c413b,[0x33875643210,0x33785643210,0x33875643120,0x33785643120,0x33875641320,0x33785641320,0x33875614320,0x33785614320]⟩) (.leaf ⟨[7,25,42,52,76,82,385],0x80cba9301891271b364572b564ca354c829637c47a2b665819b567098a789abc,[0x14b876543210,0x15c875421306,0x15c785421306]⟩)) (.leaf ⟨[39,89,138,148,268,274],0xa1ba9c2084527313465c27654b83c54a86c395b82a78b196970a8679abc,[0xea876543210,0xef876543210,0xef786534210,0xf0876543210,0xf0875621430]⟩)) (.node (.node (.leaf ⟨[39,89,138,148,385],0x201ba947a885c7c9360a76253189b64c0acb3941082b4664712ba38406301c,[0x98876524310,0x99873652410,0x98876542130,0x99873625140,0x99876341520,0x99876314250,0x9a876354210,0x9b876543210]⟩) (.leaf ⟨[19,28,37,42,70,73,176,448],0x95bba9a2483807c1a67015348734596c231413c2050561ca24806cb65789ab,[]⟩)) (.leaf ⟨[7,41,82,100,138,273],0x23cba9c618802755306799b45a1a9b46704539a847a2bc067581306870312b8cc9,[0x117842576310,0x117485267301,0x125876543021,0x126586473120,0x126854637102,0x139756483210,0x135783561402,0x135875316420,0x13a687254310,0x13a862745301]⟩))) (.node (.node (.node (.leaf ⟨[15,49,193,274],0x8a0ba95b7801b792c564342506172345095631278b16423c8b943c18b76710263ca,[0x68786453210,0x68768453210,0x6a875643120,0x6a857643120,0x6c876453120,0x6c867453120,0x6f687543210,0x70685743210,0x70658743210,0x6a875641320,0x6a857641320,0x6c876451320,0x6c867451320,0x6f687542310,0x70685742310,0x70658742310,0x71786543210,0x71768543210]⟩) (.leaf ⟨[43,85,134,176,200,268,274,385],0x302ba97458918720c6918753a6ca485132cb4295931446b02b0b061c,[0x16a875362410]⟩)) (.leaf ⟨[15,50,84,161,321,400],0x631ba904289b072856ac7459b1cb479a36401283c2a1052817c9a57095c27ab,[0x109854763201,0x109587463021,0x10d875461320,0x10f587461320,0x10f854761230]⟩)) (.node (.node (.leaf ⟨[15,49,100,146,336],0x91bba9a728385702c3697465ba06c44073965285342c17850164362803c71289a,[0xb7864753210,0xb9768543210,0xb5687453201,0xbc867543021,0xbe867451230,0xbf786452130,0xc1875643120,0xc2867543210,0xc3867543210]⟩) (.leaf ⟨[19,37,56,74,84,140,162,193,262,265],0x4c1ba9073859b71102649c75b86b0428264378a2a581826059a0c3ba17,[0x17e748625310,0x17e784265130]⟩)) (.leaf ⟨[15,49,82,162,193,352,400],0x1bba99128ac373456834575c426a35b978486275ba95781b6970a6c89abc,[]⟩))))

private def subTree_13 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,225],0x98560bba9802a1718726716355327490a46153ba9ab342590340a16b227490c8,[0x18876543210,0x18875643210,0x18857643210,0x18876543120,0x18875643120,0x18857643120,0x18876541320,0x18875641320,0x18857641320,0x18876514320,0x18875614320,0x18857614320]⟩) (.leaf ⟨[15,50,84,104,145,289,448],0x516ba920783b474156a80597ca4607b312969c24819381c0bc4209ab1c02a,[0x148857463021,0x148587640321]⟩)) (.leaf ⟨[7,26,41,193,276],0x578ba9c7b839a709b26a6205314801423c416325c0c32457823415678145067989ab,[0xd3875364201,0xd3857364201,0xd5687453201,0xd8684753201,0xd8648753201,0xcf784651032,0xcf748651032,0xd6874365021,0xd6847365021,0xdd583740621,0xdd538740621,0xe1875312640,0xe1857312640,0xe3785361420,0xe3758361420]⟩)) (.node (.node (.leaf ⟨[7,25,42,196],0x742901ba98653278b5c618c6504317b480a04a73c9a96523c8560a1429c3840ba91b27,[0x86874265310,0x86847265310,0x87687453210,0x8c684753210,0x8c648753210,0x86874625301,0x86847625301,0x87687543201,0x8c684573201,0x8c648573201,0x84487651032,0x89876435021,0x8d576834021,0x8d576384012,0x8e783650421,0x8e738650421,0x90876420531,0x90867420531,0x91687430521,0x92875642310,0x92857642310,0x92875462301,0x92857462301]⟩) (.leaf ⟨[19,28,37,42,70,137,321,386],0xc5ba967a821877836514b5930392410b6a613048b4236530142604c9a2758,[0x16e785426301,0x16e758423610,0x16f687325410,0x170846723510,0x171865274310]⟩)) (.leaf ⟨[11,21,38,76,146,289],0x9cbba9a01803a7b3426c5213547126438c874356ba78526c65817b56708a999abc,[0x117865743210,0x117685473201,0x117658437021,0x11d876542310,0x125687542310,0x125867452301,0x126768542310,0x125876425031,0x126786524130,0x126876254103,0x127876543210]⟩))) (.node (.node (.node (.leaf ⟨[63,193,322,388],0x460ba9c3481c5735c6012563428345677683ba9ab72897b1889a079abc,[]⟩) (.leaf ⟨[22,25,35,69,164,200,266],0xca0ba90b181927a2146563c547823465a97453838627a47816b5670c89cb9abc,[0x15b627584310,0x15e872416350,0x160687315402,0x166684703251,0x167658703412,0x167874265130]⟩)) (.leaf ⟨[15,50,81,100,152,161],0x85493bba98a1257c014697c325096c426a73b117062ba657013a4b8a06882bc,[0xf6875643210,0xff876543210,0xff867452310,0x103876543120,0x101857463120,0x103867451320,0x101875641320,0x10b876543210]⟩)) (.node (.node (.leaf ⟨[15,50,97,145,336],0xcabba99108301751326482354c76542943ab578457268b9a58617a96780bc9abc,[0xa6865743210,0xab758643210,0xb0867453210,0xb5786453210,0xb7874653210,0xb9857643210,0xb0867452310,0xb5786452310,0xb7874652310,0xb9857642310,0xba867543210]⟩) (.leaf ⟨[15,56,81,98,146,164,276,289,448],0x8a1ba995686327423637055bc479b3041105280481226408a13b9c78a,[]⟩)) (.leaf ⟨[43,85,134,224,268,274,385],0x48bba9a97890a75316b210560264b376238451c5283541868c01c0c679,[0x13b876542310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[27,101,390],0xc10ba9012824379246c583654c3954b6a745836b7a76c28957b18968a079abc,[0x34857463210,0x34587463210,0x34854763210,0x34584763210,0x34857436210,0x34587436210,0x34854736210,0x34584736210]⟩) (.leaf ⟨[7,25,42,52,76,146,289],0x12cba95648a867b97563009a5218b042a72130560321945719234801bcc4769a,[0x14f876543210,0x14f786453201,0x14f768435021,0x14f768420531,0x14f786402351,0x14f876042315,0x15d876543210]⟩)) (.leaf ⟨[51,77,134,152,266,292],0x87ba962b821a79785640a3456156143c1903c35629942134c3015058ca7,[0xeb876543210,0xf1786532410,0xf1876354210,0xf2876543210]⟩)) (.node (.node (.leaf ⟨[39,89,138,276,385],0x785ba923189247a4c6b038a5019cb04860cb3941062538562178349306aa1c,[0x99782653410,0x99872635140,0x99786241530,0x99876214350,0x9b874263510,0x9b784236150]⟩) (.leaf ⟨[7,25,42,52,76,146,289,448],0xc18ba960b843a739767165249234502753400542385401288b20ca19bbca16,[]⟩)) (.leaf ⟨[21,41,70,112,131,266],0x128ba976188b6709346b5640521c0543902b341a57a243863971b64530985a70c1,[0x118381657420,0x12f846753120,0x12b846257031,0x131586247031,0x132634857201,0x12d847521630,0x130843571602,0x13a738625410,0x138738264510,0x134531876402]⟩))) (.node (.node (.node (.leaf ⟨[15,81,161,304],0x683ba957a80cb722516949025aa25467463018bc310248c6b48c13507919406137a,[0x6d857643210,0x6d875463210,0x6e854763210,0x71784653210,0x71748563210,0x6d857643120,0x6d875463120,0x6e854763120,0x71784653120,0x71748563120,0x6d857641320,0x6d875461320,0x6e854761320,0x71784651320,0x71748561320,0x72875643210]⟩) (.leaf ⟨[15,113,146,164,200,276,296,322],0x328ba90578491725c06c4656b5417c308132b90b1aa640cb4baa0c15,[0x16a876543210]⟩)) (.leaf ⟨[15,49,82,148,224,280],0x21ba99ca843571143627245336c4a9b365885624ba68715b957806a97c9abc,[0x10a785642310,0x10a758642130,0x10a786542301,0x10a756842103,0x10a768542031,0x10a765842013]⟩)) (.node (.node (.leaf ⟨[15,49,82,164,448],0x45cba973a83287873616254a61042a08135627bc5b26172061b53a9701b509984,[0xb6587463201,0xb6578643021,0xbe857640321,0xc0786542310,0xbe875460231,0xc0768452130]⟩) (.leaf ⟨[7,25,42,76,146,164,193,276,289,322],0x9abba9c0180127634c62345772348c46537c856258716780b9aab99abc,[0x17e548763210,0x17e875436210]⟩)) (.leaf ⟨[15,49,82,100,148,290,385],0x7c4ba950b89ba7a186908c3511604249231850b086233271623104c45bc7a,[0x144678543210,0x144768453120,0x145876543021,0x145786453201]⟩))))

private def subTree_14 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,480],0x913ba9462862470b7670652c549a8381a30bc4c782509aa8c1792b34b0c5a816,[]⟩) (.leaf ⟨[15,49,82,168,193,276,352],0x8c0ba9546803a79215617b565142724308a46321093b81260a92013c4c785,[0x14a746853210]⟩)) (.leaf ⟨[22,35,69,137,280],0x964ba972a820b714136058c1536715748a00b53c2a702634153214c8638c052949ab,[0xd1873651402,0xd4842756310,0xd7583746201,0xdd428756301,0xd1876351042,0xd4847256130,0xd7587346021,0xdd427856031,0xd7873261540,0xde875316420,0xe1847216530,0xe1842716350,0xd9852176430,0xdf784265310,0xe3628174530,0xe3621874350]⟩)) (.node (.node (.leaf ⟨[11,21,38,448],0x4bba9c578ac373426831592769041bca7183649051652a8bc97c1b6525860291b047a,[0x87872165430,0x87827165430,0x87287165430,0x87872615403,0x87827615403,0x87287615403,0x87872651043,0x87827651043,0x87287651043,0x8f876542310,0x91875621430,0x91857621430,0x91587621430,0x91875261403,0x91857261403,0x91587261403,0x91875216043,0x91857216043,0x91587216043]⟩) (.leaf ⟨[7,25,42,52,76,82,161,321],0x7cbba9517883a70a41699025b70634251203943852462941ac456031bca687,[0x16e876543201,0x16e785643021,0x16e876520431,0x16e785602431]⟩)) (.leaf ⟨[11,21,44,82,97,134],0x87396cba98c9ba74b036231a054652143ca012357807642c2c45171457068899ab,[0x117876543210,0x116876354201,0x116873645021,0x11e857642310,0x125785632410,0x128864752310,0x129874652310,0x12a867542310,0x128867425130,0x129876425130,0x12a865724130,0x12b876354120,0x12b873645210]⟩))) (.node (.node (.node (.leaf ⟨[31,225,290,324],0x167ba9795885a7658369685a3041cb20b13a42c40b23a32c1b42c40bc015,[0x52876543210,0x52876534210]⟩) (.leaf ⟨[13,19,38,74,148,321,416],0x8c7ba9543826a70b26970451a314986190324ab4582133c610891b038bcc5926,[0x15f867423105,0x160576821430,0x166874216503]⟩)) (.leaf ⟨[15,50,81,100,161,280],0x246ba9512835176abc609c87536904817b3c8973a2b0c80317249c804aa12b6,[0xf7875643210,0xff785643201,0x100867453201,0xf5876543120,0x102876453120,0x101874651230,0x10c875643210]⟩)) (.node (.node (.leaf ⟨[15,50,81,161,448],0xc85ba952b843079046192547a614c87b630258901c27983527a196c68701ac204,[0xb0857643120,0xb6875643210,0xb0875463120,0xb6857463210,0xb0857641320,0xb6875642310,0xb0875461320,0xb6857462310]⟩) (.leaf ⟨[7,26,41,52,76,81,162,322,385],0xa6ba913486417c126392c5ab25b40a5783b94952cb38717c302509014ca,[]⟩)) (.leaf ⟨[27,101,140,162,276,322,385],0x63ba92478c95732a617b85a51b4a894603cb1a71298c1b8520b5008c7,[0x13c786251430,0x13c872615430]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,113,385],0x325ba99b08a0b70216c4c1a5498964a556437c82114725638c47316850268c0179,[0x35876524310,0x35786524310,0x35876254310,0x35786254310,0x35872654310,0x35782654310,0x35876524130,0x35786524130,0x35876254130,0x35786254130,0x35872654130,0x35782654130,0x35876521430,0x35786521430,0x35876251430,0x35786251430,0x35872651430,0x35782651430]⟩) (.leaf ⟨[7,25,42,52,76,146,193],0x947716ba983ba9703256621c548253049185230c40b2850831786b40a16a7bc9,[0x14f876543210,0x150875643201,0x150857634021,0x150857620431,0x150875602341,0x15e876541032,0x15e867514302]⟩)) (.leaf ⟨[43,85,140,146,224,262],0x375ba91b0884173c9b6a91257a0642c278354906a2b5c3126240c990bc1a,[0xec876543210,0xef876532410,0xf1873652140,0xf1876325410]⟩)) (.node (.node (.leaf ⟨[43,85,140,146,262],0x651ba94b2839c7124a608873590c0c846a180359ba062b9371bc240abc2416,[0x98876543210,0x9c786542310,0x9d784653120,0x9d786435210,0x9e876543210,0x9f786543210,0xa0876543210,0xa0875634120]⟩) (.leaf ⟨[13,22,42,49,67,152,196,352],0xc08ba92b1831274123674b56a3c45795436b69527847619c5670abca889abc,[0x172876542130,0x172876524103]⟩)) (.leaf ⟨[13,22,42,49,193,322],0xca8ba993788917b72063bc5a2406b45c3602314574132059725416145067ca89ab,[0x123872165043,0x124867154032,0x124687145023,0x138658743021,0x123872610543,0x124867510432,0x124687410523,0x138658470321,0x138658307421,0x138658034721]⟩))) (.node (.node (.node (.leaf ⟨[15,49,82,148],0x3c460aba9885b27075b611634502ab074792134a86516c249287516a421309839cb,[0x69865743210,0x6a785643210,0x6a758643120,0x69867543201,0x6a786543201,0x6a756843102,0x69876543021,0x6a768543021,0x6a765843012,0x73876543210,0x74876543210,0x74867543120,0x75876543210,0x74865743102,0x75875643201,0x75857643021,0x76876543210,0x77876543210,0x77867543120,0x77865743102]⟩) (.leaf ⟨[15,49,82,100,148,162,193,280],0x213ba96c5884072a7864c8a5050b4752361431627067134bc0a959abc18,[]⟩)) (.leaf ⟨[15,49,82,104,148,416],0x386ba97b08a9b7c0162342355124365c3a4707a24562c416571450967c889ab,[0x10b864753210,0x10c786542310,0x10d875643012,0x10a687540321]⟩)) (.node (.node (.leaf ⟨[15,49,82,224,388],0x813ba970a846873246c2165469043ac753129a80c7283154b1209a520b915b7c6,[0xb9584763210,0xb9587463201,0xbf857640321,0xc0587640321,0xc2687451320,0xc2684751302]⟩) (.leaf ⟨[7,56,73,82,100,138,148,161,268,273,290],0xcabba901c84017634267c234512347653856258716780b9aab99abcc,[0x17f654873210]⟩)) (.leaf ⟨[15,49,82,148,162,280,321],0xc0bba9a1281437c3246523654c85c446a3b8978526ba5971b6780a9789abc,[0x13f876543201,0x144687543120,0x13f785642310,0x144865741302]⟩))))

private def subTree_15 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,97],0x982407254cba987c10386a83b153b15a429745963b013a6024c06b231945c61b078,[0x19876543210,0x1a876543210,0x1a786543210,0x1a875643210,0x1a785643210,0x1b876543210,0x1a876543120,0x1a786543120,0x1a875643120,0x1a785643120,0x1b876543120,0x1a876541320,0x1a786541320,0x1a875641320,0x1a785641320,0x1b876541320,0x1a876514320,0x1a786514320,0x1a875614320,0x1a785614320,0x1b876514320,0x1c876543210,0x1c875643210]⟩) (.leaf ⟨[15,50,84,161,200,273,352],0x407ba959182b874c32686b592340754301618a23603061258615047ba95ac,[0x143658743210,0x14a657842130]⟩)) (.leaf ⟨[7,25,42,52,448],0xca3ba95b688107701694c57b82584acb675304c48729a5b09b146a73620154a2029c,[0xcc872165430,0xcc827165430,0xcc287165430,0xcc872615403,0xcc827615403,0xcc287615403,0xcc872651043,0xcc827651043,0xcc287651043]⟩)) (.node (.node (.leaf ⟨[7,25,98,388],0x7a6ba995c8c83732160b8025146b0421c351b36247194256780371458924507689aaab,[0x8a847365210,0x8a487365210,0x8a843765210,0x8a483765210,0x8a846573201,0x8a486573201,0x8a846537201,0x8a486537201,0x8a658473021,0x8a654873021,0x8a658437021,0x8a654837021,0x93857463210,0x93587463210,0x93854763210,0x93584763210,0x93857436210,0x93587436210,0x93854736210,0x93584736210]⟩) (.leaf ⟨[7,25,42,52,76,146,193,289],0x971ba9206835874c836aa4c50b13b4596c23b98b02ca524190475012c168a3,[0x16f876543210,0x16f867534120,0x16f867521430,0x16f876512340]⟩)) (.leaf ⟨[13,19,42,70,161,276],0x376ba9014850b722986ca9c05ab6524c3747135608a8c2168b3169c250719342ab,[0x114685734120,0x118768534201,0x11f785632410,0x121867531420,0x12a875460231,0x12a784651032,0x12c768451230,0x129876325401,0x12c875624301,0x12d786354201,0x12e785643210]⟩))) (.node (.node (.node (.leaf ⟨[31,98,161,321],0x683ba97c6834a7241560c74505804312a0523168bab12459620b1591270b83c,[0x53867543210,0x54786543210,0x54875643210,0x55867543210,0x54786542310,0x54875642310,0x55867542310,0x54786524310,0x54875624310,0x55867524310]⟩) (.leaf ⟨[21,26,35,70,137,224,268],0xc0bba9902841a7b3246513654873465a924c37878526b6571c856807bac99abc,[0x158683754120,0x158638751402,0x162687504321,0x160685703124,0x160658701342]⟩)) (.leaf ⟨[15,49,82,148,193,296],0x8a7ba9c35825874321677045195134064b30591b0268a09c1b639c2012bca87,[0xf7867453210,0x104746853210,0xf7876453120,0x104764853120]⟩)) (.node (.node (.leaf ⟨[15,49,82,100,385],0x721ba96ba893b7185620047516a2045850437192639c205145613288630c4b79a,[0xa7867453201,0xa7687453201,0xa7867543021,0xa7687543021,0xb3867541320,0xb3687541320,0xb3867451230,0xb3687451230,0xbb874653210,0xbb784653210]⟩) (.leaf ⟨[7,25,42,52,76,146,193,289,322],0xc01ba940282347512368bc56435a46c74539c5762ab96716980b7a889abc,[0x17a876543210,0x17b876542310]⟩)) (.leaf ⟨[39,89,138,148,224,268,274],0xa1ba99328c23752456c6745b3c74a46c398b62a58b197980a66789abc,[0x13b876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[27,101,134],0x4a2215ba98631079c736878bc521b6a4c0380c73459068927b374b1a6c53409512,[0x35876543210,0x36876354210,0x36873654210,0x36875463120,0x36875436120,0x37876452310,0x38876452310,0x37874652310,0x38874652310,0x39876543210,0x37876425310,0x38876425310,0x37874625310,0x38874625310,0x39876534210,0x39874365120,0x39873465120]⟩) (.leaf ⟨[11,21,44,50,70,152,321],0x687ba97ca849b72ab06821c5b34c2143550234c38425c03516a14605796789ab,[0x14c867521430,0x151876532401,0x151876523041,0x15e876234105,0x15f867412305]⟩)) (.leaf ⟨[43,85,134,224,268,274],0x786ba9907841a7218563ab45c651402240357803b273921052304bb198c6,[0xed876543210,0xef876542310]⟩)) (.node (.node (.leaf ⟨[45,83,134,176,266],0x768ba95ba8a2b7140163c3c0547213409423586834265705c161970c6789ab,[0x99876543210,0x9d876435120,0x9f873654210,0x9e873652410,0xa1874236510,0xa2876543210]⟩) (.leaf ⟨[19,28,37,42,70,137,336,416],0xc18ba93b2801379246523b57795468a4635c47c26965a17b56709bca889abc,[]⟩)) (.leaf ⟨[7,25,74,148,224,289],0x8cba9397824a71c75646125921458a580369416b2097a73412590453081b03b7c,[0x126867215403,0x127567824310,0x13a426875301,0x126876251043,0x127576842130,0x13a462857031,0x13a426830751,0x13a462803571]⟩))) (.node (.node (.node (.leaf ⟨[15,49,82,100],0x76809b1435ba98785c2a62b7405a15364560c234a7904182c42a6c193c1a907308b,[0x69874653210,0x69784653210,0x6f876543210,0x69876453201,0x69786453201,0x6f875643201,0x69876543021,0x69786543021,0x6f875463021,0x74876542310,0x74786542310,0x74876452130,0x74786452130,0x74874652103,0x74784652103,0x78876543210,0x79876543210,0x79876453120,0x79874653102]⟩) (.leaf ⟨[15,50,81,100,148,161,280,322],0xca0ba951280b3741456c2345c35c486735ba67b2a9861a7980b79689abc,[0x16b874653120]⟩)) (.leaf ⟨[15,49,82,148,224,296],0xc30ba99b18042738256413457564c29b367867a25b848716b956807a9ac9abc,[0x10e786543210,0x10e768543120,0x10f758643102,0x10f785643012]⟩)) (.node (.node (.leaf ⟨[15,49,82,224,400],0x10bba9ac182357842633765465c492a3b4587794256ba848716b956807a99cabc,[0xba785643210,0xba786543201,0xc3786543210,0xc3785643201,0xc3786542310,0xc3785642301]⟩) (.leaf ⟨[7,25,42,76,112,146,164,193,276,289,322,392],0x146ba93ca89b27075679c558342403a5b2608183105429a0cbca67,[]⟩)) (.leaf ⟨[15,50,81,100,152,161,322],0xca8ba997b82b07a7016443c525124362534c739426570461c1570c56889ab,[0x13f785643201,0x145875463120,0x144786452301]⟩))))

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
  have checked_part_0_a : checkRange rowsTree 0 8 = true := by decide +kernel
  have checked_part_0_b : checkRange rowsTree 8 8 = true := by decide +kernel
  have checked_part_0 : checkRange rowsTree 0 16 = true := checkRange_add rfl rfl checked_part_0_a checked_part_0_b
  have checked_part_1_a : checkRange rowsTree 16 8 = true := by decide +kernel
  have checked_part_1_b : checkRange rowsTree 24 8 = true := by decide +kernel
  have checked_part_1 : checkRange rowsTree 16 16 = true := checkRange_add rfl rfl checked_part_1_a checked_part_1_b
  have checked_part_2_a : checkRange rowsTree 32 8 = true := by decide +kernel
  have checked_part_2_b : checkRange rowsTree 40 8 = true := by decide +kernel
  have checked_part_2 : checkRange rowsTree 32 16 = true := checkRange_add rfl rfl checked_part_2_a checked_part_2_b
  have checked_part_3_a : checkRange rowsTree 48 8 = true := by decide +kernel
  have checked_part_3_b : checkRange rowsTree 56 8 = true := by decide +kernel
  have checked_part_3 : checkRange rowsTree 48 16 = true := checkRange_add rfl rfl checked_part_3_a checked_part_3_b
  have checked_part_4 : checkRange rowsTree 64 16 = true := by decide +kernel
  have checked_part_5 : checkRange rowsTree 80 16 = true := by decide +kernel
  have checked_part_6 : checkRange rowsTree 96 16 = true := by decide +kernel
  have checked_part_7 : checkRange rowsTree 112 16 = true := by decide +kernel
  have checked_part_8 : checkRange rowsTree 128 16 = true := by decide +kernel
  have checked_part_9 : checkRange rowsTree 144 16 = true := by decide +kernel
  have checked_part_10 : checkRange rowsTree 160 16 = true := by decide +kernel
  have checked_part_11 : checkRange rowsTree 176 16 = true := by decide +kernel
  have checked_part_12 : checkRange rowsTree 192 16 = true := by decide +kernel
  have checked_part_13 : checkRange rowsTree 208 16 = true := by decide +kernel
  have checked_part_14 : checkRange rowsTree 224 16 = true := by decide +kernel
  have checked_part_15 : checkRange rowsTree 240 16 = true := by decide +kernel
  have checked_part_16 : checkRange rowsTree 256 16 = true := by decide +kernel
  have checked_part_17 : checkRange rowsTree 272 16 = true := by decide +kernel
  have checked_part_18 : checkRange rowsTree 288 16 = true := by decide +kernel
  have checked_part_19 : checkRange rowsTree 304 16 = true := by decide +kernel
  have checked_part_20 : checkRange rowsTree 320 16 = true := by decide +kernel
  have checked_part_21 : checkRange rowsTree 336 16 = true := by decide +kernel
  have checked_part_22 : checkRange rowsTree 352 16 = true := by decide +kernel
  have checked_part_23 : checkRange rowsTree 368 16 = true := by decide +kernel
  intro idx hidx
  by_cases h0 : idx < 16
  · exact checkRange_mem checked_part_0 (by omega) h0
  by_cases h1 : idx < 32
  · exact checkRange_mem checked_part_1 (by omega) h1
  by_cases h2 : idx < 48
  · exact checkRange_mem checked_part_2 (by omega) h2
  by_cases h3 : idx < 64
  · exact checkRange_mem checked_part_3 (by omega) h3
  by_cases h4 : idx < 80
  · exact checkRange_mem checked_part_4 (by omega) h4
  by_cases h5 : idx < 96
  · exact checkRange_mem checked_part_5 (by omega) h5
  by_cases h6 : idx < 112
  · exact checkRange_mem checked_part_6 (by omega) h6
  by_cases h7 : idx < 128
  · exact checkRange_mem checked_part_7 (by omega) h7
  by_cases h8 : idx < 144
  · exact checkRange_mem checked_part_8 (by omega) h8
  by_cases h9 : idx < 160
  · exact checkRange_mem checked_part_9 (by omega) h9
  by_cases h10 : idx < 176
  · exact checkRange_mem checked_part_10 (by omega) h10
  by_cases h11 : idx < 192
  · exact checkRange_mem checked_part_11 (by omega) h11
  by_cases h12 : idx < 208
  · exact checkRange_mem checked_part_12 (by omega) h12
  by_cases h13 : idx < 224
  · exact checkRange_mem checked_part_13 (by omega) h13
  by_cases h14 : idx < 240
  · exact checkRange_mem checked_part_14 (by omega) h14
  by_cases h15 : idx < 256
  · exact checkRange_mem checked_part_15 (by omega) h15
  by_cases h16 : idx < 272
  · exact checkRange_mem checked_part_16 (by omega) h16
  by_cases h17 : idx < 288
  · exact checkRange_mem checked_part_17 (by omega) h17
  by_cases h18 : idx < 304
  · exact checkRange_mem checked_part_18 (by omega) h18
  by_cases h19 : idx < 320
  · exact checkRange_mem checked_part_19 (by omega) h19
  by_cases h20 : idx < 336
  · exact checkRange_mem checked_part_20 (by omega) h20
  by_cases h21 : idx < 352
  · exact checkRange_mem checked_part_21 (by omega) h21
  by_cases h22 : idx < 368
  · exact checkRange_mem checked_part_22 (by omega) h22
  exact checkRange_mem checked_part_23 (by omega) hidx
)
private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx rowsTree idx = true := all_rows_checked_wrap.down


private theorem init_row_empty : (rowsTree.get? 0).map Row.blocks = some [] := by decide

theorem solve_H1 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro L hsize hlin _hcov _hcore _h14 _hL3 _hle9 _h3meet hw9
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let W := L3.biUnion id
  obtain ⟨e, he⟩ := relabel_support_lt W hw9
  refine OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1.pullback_coloring L e ?_
  let L' := L.image (Finset.map e.toEmbedding)
  let J := L'.filter (fun b => 3 ≤ b.card)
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
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 9 := by
    intro b hb x hx
    obtain ⟨hbL', hb3⟩ := Finset.mem_filter.mp hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hbL'
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    have hb₀3 : 3 ≤ b₀.card := by simpa using hb3
    have hx₀W : x₀ ∈ W := Finset.mem_biUnion.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hb₀3⟩, hx₀⟩
    exact he x₀ hx₀W
  have hJ_max : ∀ b ∈ J \ ∅, b.card ≤ 9 := fun b hb =>
    card_le_of_dom (hJ_dom b (Finset.mem_sdiff.mp hb).1)
  obtain ⟨idx, hidx, row, hget, g, _, hstate⟩ :=
    reaches_descending_from_seed (by decide : 0 < rowsCount) init_row_empty all_rows_checked
      J ∅ (Finset.empty_subset _) (by simp [stateOf13])
      (fun _ _ _ h => by simp at h) hJ_large hJ_max hJ_dom hJ_lin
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


end E19Cert13_H1_w9

open E19Cert13_H1_w9 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := solve_H1
