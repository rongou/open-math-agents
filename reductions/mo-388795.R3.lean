import OMAStatements.S_mo_388795

-- Credit: @ordinarybob
-- uses note #589088
-- uses note #589089
-- uses note #589090
-- uses note #590147
-- uses note #606657
-- uses note #607876
-- uses note #611444

namespace OMA.R_mo_388795_R3

open OMA.S_mo_388795

def H1 : Prop := ∀ base width : ℕ, 50 ≤ base → width ≤ base + 3 →
  width ∈ ({50, 66, 74, 78, 89} : Finset ℕ) →
  (width = 50 → (base + 1) % 1020 = 366 ∨ (base + 1) % 1020 = 606) →
  C (base + 1) (base + width) ≤ C 1 width

def H2 : Prop := ∀ left right : ℕ, 97 ≤ left → left ≤ right →
  C 1 (left + right) ≤ C 1 left + C 1 right

theorem splitPrefix (left right : ℕ) :
    C 1 (left + right) = C 1 left + C (left + 1) (left + right) := by
  have cover : Finset.Icc 1 left ∪ Finset.Icc (left + 1) (left + right) = Finset.Icc 1 (left + right) := by
    ext index
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  unfold C
  rw [← cover, Finset.filter_union, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro index inLeft inRight
  have leftBound := (Finset.mem_Icc.mp (Finset.mem_filter.mp inLeft).1).2
  have rightBound := (Finset.mem_Icc.mp (Finset.mem_filter.mp inRight).1).1
  omega

private theorem halfPlane : (type_of% @OMA.S_mo_388795.main) ↔
    ∀ left right : ℕ, left ≤ right → C 1 (left + right) ≤ C 1 left + C 1 right := by
  constructor
  · intro h left right order
    by_cases width : 2 ≤ right
    · have bound := h (left + 1) (left + right) (by omega) (by omega)
      rw [show left + right - (left + 1) + 1 = right by omega] at bound
      rw [splitPrefix]
      omega
    by_cases zero : left = 0
    · subst left; simp
    have oneLeft : left = 1 := by omega
    have oneRight : right = 1 := by omega
    subst left; subst right; decide +kernel
  · intro h start finish positive increasing
    let left := start - 1
    let right := finish - start + 1
    have first : left + 1 = start := by dsimp [left]; omega
    have total : left + right = finish := by dsimp [left, right]; omega
    have prefixBound : C 1 (left + right) ≤ C 1 left + C 1 right := by
      by_cases order : left ≤ right
      · exact h _ _ order
      · simpa only [Nat.add_comm right left, Nat.add_comm (C 1 right) (C 1 left)] using h right left (by omega)
    have sum := splitPrefix left right
    rw [first, total] at sum
    rw [total] at prefixBound
    change C start finish ≤ C 1 right
    omega

private lemma countMono (start : ℕ) {left right : ℕ} (bound : left ≤ right) : C start left ≤ C start right := by
  apply Finset.card_le_card
  intro index member
  obtain ⟨inside, prime⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp inside).1, (Finset.mem_Icc.mp inside).2.trans bound⟩, prime⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem finiteWindows :
    (∀ start width : ℕ, 1 ≤ start → 1 ≤ width → (width ≤ 49 ∨ (51 ≤ width ∧ width ≤ 64) ∨ (67 ≤ width ∧ width ≤ 72) ∨ (75 ≤ width ∧ width ≤ 76) ∨ (79 ≤ width ∧ width ≤ 85) ∨ (90 ≤ width ∧ width ≤ 96)) → C start (start + width - 1) ≤ C 1 width) ∧
    (∀ start : ℕ, 1 ≤ start → C 1 50 < C start (start + 50 - 1) → start % 1020 = 366 ∨ start % 1020 = 606) := by
  let value (index : ℕ) := (index * index + index + 4) / 2

  have value_eq (index : ℕ) : ((index + 1) ^ 2 - (index + 1) + 4) / 2 = value index := by
    dsimp only [value]
    rw [show (index + 1) ^ 2 = (index * index + index) + (index + 1) by ring, Nat.add_sub_cancel]

  have countOffsets (start width : ℕ) : C (start + 1) (start + 1 + width - 1) =
      ((Finset.range width).filter fun offset => (value (start + offset)).Prime).card := by
    let shift : ℕ ↪ ℕ := ⟨fun offset => start + offset + 1, by intro left right; dsimp; omega⟩
    have interval : (Finset.range width).map shift = Finset.Icc (start + 1) (start + 1 + width - 1) := by
      ext index
      simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc]
      change (∃ offset, offset < width ∧ start + offset + 1 = index) ↔ _
      constructor
      · rintro ⟨offset, inside, rfl⟩; omega
      · intro inside; exact ⟨index - (start + 1), by omega, by omega⟩
    unfold C
    rw [← interval, Finset.filter_map, Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro offset _
    change Nat.Prime (((start + offset + 1) ^ 2 - (start + offset + 1) + 4) / 2) ↔ _
    rw [value_eq]

  let survives (modulus index : ℕ) := (value index % modulus).Coprime modulus

  have periodEven (modulus offset : ℕ) :
      Function.Periodic (fun start => survives modulus (start + offset)) (2 * modulus) := by
    intro start
    change survives modulus (start + 2 * modulus + offset) = survives modulus (start + offset)
    rw [show start + 2 * modulus + offset = start + offset + 2 * modulus by omega]
    generalize start + offset = index
    have eqn : value (index + 2 * modulus) = value index + (2 * index + 2 * modulus + 1) * modulus := by
      dsimp only [value]
      rw [show (index + 2 * modulus) * (index + 2 * modulus) + (index + 2 * modulus) + 4 =
        (index * index + index + 4) + ((2 * index + 2 * modulus + 1) * modulus) * 2 by ring]
      exact Nat.add_mul_div_right _ _ (by decide)
    simp only [survives, eqn, Nat.add_mul_mod_self_right]

  have periodOdd (half offset : ℕ) :
      Function.Periodic (fun start => survives (2 * half + 1) (start + offset)) (2 * half + 1) := by
    intro start
    change survives (2 * half + 1) (start + (2 * half + 1) + offset) = survives (2 * half + 1) (start + offset)
    rw [show start + (2 * half + 1) + offset = start + offset + (2 * half + 1) by omega]
    generalize start + offset = index
    have eqn : value (index + (2 * half + 1)) = value index + (index + half + 1) * (2 * half + 1) := by
      dsimp only [value]
      rw [show (index + (2 * half + 1)) * (index + (2 * half + 1)) + (index + (2 * half + 1)) + 4 =
        (index * index + index + 4) + ((index + half + 1) * (2 * half + 1)) * 2 by ring]
      exact Nat.add_mul_div_right _ _ (by decide)
    simp only [survives, eqn, Nat.add_mul_mod_self_right]

  have primeSurvives {index modulus : ℕ} (large : 7 ≤ index) (prime : (value index).Prime)
      (nonzero : modulus ≠ 0) (small : ∀ factor ∈ modulus.primeFactors, factor ≤ 23) : survives modulus index := by
    dsimp only [survives]
    rw [ZMod.coprime_mod_iff_coprime, prime.coprime_iff_not_dvd]
    intro divides
    have upper := small _ (Nat.mem_primeFactors.mpr ⟨prime, divides, nonzero⟩)
    have square : 49 ≤ index * index := Nat.mul_le_mul large large
    dsimp only [value] at upper
    omega

  let baseTable : ℕ := 0x224244260064024264244240024224264240260064224244244220064220264044260064204224244260060224064244240064224264240260064224264244220064224260244060064204264204260060224064244260044224264244260064024264244260024224260244060064224244204260064220264044260044224224244260064024264244240
  let table19 : ℕ := 0x7fd7fffaffff5fffebfffd7fffaff
  let table23 : ℕ := 0x7feffbffdff7ffbfefff7fdffeffbf

  have baseCorrect : ∀ index : Fin 1116, baseTable.testBit index.val = decide (survives 510 index.val) := by decide +kernel
  have correct19 : ∀ index : Fin 115, table19.testBit index.val = decide (survives 19 index.val) := by decide +kernel
  have correct23 : ∀ index : Fin 119, table23.testBit index.val = decide (survives 23 index.val) := by decide +kernel

  let bitAt (bits index : ℕ) := decide (bits / 2 ^ index % 2 = 1)

  have primeBit {modulus period table start offset : ℕ} (positive : 0 < period)
      (wellFormed : ∀ index : Fin (period + 96), table.testBit index.val = decide (survives modulus index.val))
      (periodic : Function.Periodic (fun base => survives modulus (base + offset)) period)
      (inside : offset < 96) (eligible : survives modulus (start + offset)) :
      bitAt (table / 2 ^ (start % period)) offset = true := by
    have bound := Nat.mod_lt start positive
    dsimp only [bitAt]
    rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_div_two_pow, Nat.add_comm offset,
      wellFormed ⟨start % period + offset, by omega⟩, decide_eq_true_eq]
    exact (Iff.of_eq (periodic.map_mod_nat start)).mpr eligible

  let ones (width : ℕ) (keep : ℕ → Bool) : ℕ := Nat.rec 0 (fun index previous => previous + (keep index).toNat) width

  have countBits (width : ℕ) (keep : ℕ → Bool) :
      ((Finset.range width).filter fun offset => keep offset).card = ones width keep := by
    induction width with
    | zero => simp [ones]
    | succ width ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      cases h : keep width <;> simp [h, ones, ih]

  have capCount {width start cap : ℕ} {keep : ℕ → Bool} (capBits : ones width keep ≤ cap)
      (contains : ∀ offset < width, (value (start + offset)).Prime → keep offset = true) :
      C (start + 1) (start + 1 + width - 1) ≤ cap := by
    rw [countOffsets]
    rw [← countBits] at capBits
    apply le_trans _ capBits
    apply Finset.card_le_card
    intro offset member
    obtain ⟨inRange, prime⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨inRange, contains _ (Finset.mem_range.mp inRange) prime⟩

  let actualMark := bitAt 0x20220244240064024244244267

  have actualCorrect (index : Fin 104) : (value index.val).Prime ↔ actualMark index.val = true := by
    obtain ⟨index, limit⟩ := index
    change (value index).Prime ↔ actualMark index = true
    interval_cases index <;> norm_num [value, actualMark, bitAt]

  have earlyCount {index width : ℕ} (bound : index + width ≤ 104) :
      C (index + 1) (index + 1 + width - 1) = ones width (fun offset => actualMark (index + offset)) := by
    rw [countOffsets, ← countBits]
    congr 1
    apply Finset.filter_congr
    intro offset inside
    have offsetBound := Finset.mem_range.mp inside
    exact actualCorrect ⟨index + offset, by omega⟩

  have prefixCount {width : ℕ} (bound : width ≤ 104) : C 1 width = ones width actualMark := by
    simpa only [Nat.zero_add, Nat.add_sub_cancel_left] using earlyCount (index := 0) (width := width) (by omega)

  let earlyCertificate (low high cap : ℕ) : Prop :=
    cap ≤ ones low actualMark ∧ ∀ index : Fin 7, ones high (fun offset => actualMark (index.val + offset)) ≤ cap

  have earlyData {low high cap : ℕ} (lo : low ≤ 96) (hi : high ≤ 96) (cert : earlyCertificate low high cap) :
      cap ≤ C 1 low ∧ ∀ start : Fin 8, 1 ≤ start.val → C start.val (start.val + high - 1) ≤ cap := by
    refine ⟨(prefixCount (by omega : low ≤ 104)).symm ▸ cert.1, ?_⟩
    intro start valid
    let index := start.val - 1
    have eqn : index + 1 = start.val := by dsimp [index]; omega
    have bound : index < 7 := by have := start.isLt; dsimp [index]; omega
    have count := earlyCount (index := index) (width := high) (by omega)
    rw [eqn] at count
    exact count.trans_le (cert.2 ⟨index, bound⟩)

  let lanes (width cap residue : ℕ) : Prop :=
    let mask := bitAt (baseTable / 2 ^ residue)
    ones width mask ≤ cap ∨ ∀ second : Fin 19,
      let pair := fun offset => mask offset && bitAt (table19 / 2 ^ second.val) offset
      ones width pair ≤ cap ∨ ∀ third : Fin 23,
        ones width (fun offset => pair offset && bitAt (table23 / 2 ^ third.val) offset) ≤ cap

  have chunkCover (predicate : ℕ → Prop)
      (parts : ∀ group : Fin 16, ∀ offset : Fin 64,
        64 * group.val + offset.val < 1020 → predicate (64 * group.val + offset.val)) :
      ∀ residue : Fin 1020, predicate residue.val := by
    intro residue
    have inside := residue.isLt
    have block : residue.val / 64 < 16 := by omega
    have part := parts ⟨residue.val / 64, block⟩ ⟨residue.val % 64, Nat.mod_lt _ (by decide)⟩
    change 64 * (residue.val / 64) + residue.val % 64 < 1020 → predicate (64 * (residue.val / 64) + residue.val % 64) at part
    rw [Nat.div_add_mod] at part
    exact part inside

  have fromLanes {start width cap : ℕ} (large : 7 ≤ start) (widthBound : width ≤ 96)
      (certificate : lanes width cap (start % 1020)) : C (start + 1) (start + 1 + width - 1) ≤ cap := by
    have base : ∀ i < width, (value (start + i)).Prime → bitAt (baseTable / 2 ^ (start % 1020)) i = true := by
      intro i hi prime
      exact primeBit (by decide) baseCorrect (periodEven 510 i) (by omega)
        (primeSurvives (by omega) prime (by decide) (by decide +kernel))
    have sec : ∀ i < width, (value (start + i)).Prime → bitAt (table19 / 2 ^ (start % 19)) i = true := by
      intro i hi prime
      exact primeBit (by decide) correct19 (periodOdd 9 i) (by omega)
        (primeSurvives (by omega) prime (by decide) (by decide +kernel))
    have third : ∀ i < width, (value (start + i)).Prime → bitAt (table23 / 2 ^ (start % 23)) i = true := by
      intro i hi prime
      exact primeBit (by decide) correct23 (periodOdd 11 i) (by omega)
        (primeSurvives (by omega) prime (by decide) (by decide +kernel))
    rcases certificate with first | more
    · exact capCount first base
    rcases more ⟨start % 19, Nat.mod_lt _ (by decide)⟩ with pair | both
    · exact capCount pair (fun i hi prime => by simp [base i hi prime, sec i hi prime])
    exact capCount (both ⟨start % 23, Nat.mod_lt _ (by decide)⟩)
      (fun i hi prime => by simp [base i hi prime, sec i hi prime, third i hi prime])

  have plateau {low high cap : ℕ} (widthBound : high ≤ 96) (initial : cap ≤ C 1 low)
      (small : ∀ start : Fin 8, 1 ≤ start.val → C start.val (start.val + high - 1) ≤ cap)
      (checked : ∀ residue : Fin 1020, lanes high cap residue.val) {start width : ℕ}
      (positive : 1 ≤ start) (lower : low ≤ width) (upper : width ≤ high) : C start (start + width - 1) ≤ C 1 width := by
    apply (countMono start (by omega : start + width - 1 ≤ start + high - 1)).trans
    apply le_trans _ (initial.trans (countMono 1 lower))
    by_cases early : start ≤ 7
    · exact small ⟨start, by omega⟩ positive
    obtain ⟨index, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : start ≠ 0)
    exact fromLanes (by omega) widthBound (checked ⟨index % 1020, Nat.mod_lt _ (by decide)⟩)

  have checkedRange {low high cap : ℕ} (loBound : low ≤ 96) (hiBound : high ≤ 96)
      (early : earlyCertificate low high cap) (checked : ∀ residue : Fin 1020, lanes high cap residue.val)
      {start width : ℕ} (ha : 1 ≤ start) (lo : low ≤ width) (hi : width ≤ high) : C start (start + width - 1) ≤ C 1 width := by
    obtain ⟨initial, small⟩ := earlyData loBound hiBound early
    exact plateau hiBound initial small checked ha lo hi

  have width50Residues {start : ℕ} (positive : 1 ≤ start) (viol : C 1 50 < C start (start + 50 - 1)) :
      start % 1020 = 366 ∨ start % 1020 = 606 := by
    have initial : C 1 50 = 14 := by rw [prefixCount (by decide)]; decide +kernel
    rw [initial] at viol
    by_cases small : start ≤ 7
    · have early := (earlyData (low := 50) (high := 50) (cap := 14) (by decide) (by decide) (by decide +kernel)).2
      exact False.elim (Nat.not_lt_of_ge (early ⟨start, by omega⟩ positive) viol)
    obtain ⟨index, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : start ≠ 0)
    have checked : ∀ residue : Fin 1020, (residue.val = 365 ∨ residue.val = 605) ∨ lanes 50 14 residue.val := by
      refine chunkCover (fun residue => (residue = 365 ∨ residue = 605) ∨ lanes 50 14 residue) ?_
      intro group
      fin_cases group <;> decide +kernel
    rcases checked ⟨index % 1020, Nat.mod_lt _ (by decide)⟩ with cases | rest
    · change index % 1020 = 365 ∨ index % 1020 = 605 at cases
      rcases cases with left | right <;> omega
    · exact False.elim (Nat.not_lt_of_ge (fromLanes (by omega) (by decide) rest) viol)

  have band1 {start width : ℕ} (positive : 1 ≤ start) (lower : 1 ≤ width) (upper : width ≤ 1) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 1 1 residue.val := by
      refine chunkCover (lanes 1 1) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 1) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band2 {start width : ℕ} (positive : 1 ≤ start) (lower : 2 ≤ width) (upper : width ≤ 2) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 2 2 residue.val := by
      refine chunkCover (lanes 2 2) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 2) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band3 {start width : ℕ} (positive : 1 ≤ start) (lower : 3 ≤ width) (upper : width ≤ 5) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 5 3 residue.val := by
      refine chunkCover (lanes 5 3) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 3) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band6 {start width : ℕ} (positive : 1 ≤ start) (lower : 6 ≤ width) (upper : width ≤ 6) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 6 4 residue.val := by
      refine chunkCover (lanes 6 4) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 4) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band7 {start width : ℕ} (positive : 1 ≤ start) (lower : 7 ≤ width) (upper : width ≤ 9) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 9 5 residue.val := by
      refine chunkCover (lanes 9 5) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 5) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band10 {start width : ℕ} (positive : 1 ≤ start) (lower : 10 ≤ width) (upper : width ≤ 14) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 14 6 residue.val := by
      refine chunkCover (lanes 14 6) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 6) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band15 {start width : ℕ} (positive : 1 ≤ start) (lower : 15 ≤ width) (upper : width ≤ 18) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 18 7 residue.val := by
      refine chunkCover (lanes 18 7) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 7) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band19 {start width : ℕ} (positive : 1 ≤ start) (lower : 19 ≤ width) (upper : width ≤ 21) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 21 8 residue.val := by
      refine chunkCover (lanes 21 8) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 8) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band22 {start width : ℕ} (positive : 1 ≤ start) (lower : 22 ≤ width) (upper : width ≤ 26) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 26 9 residue.val := by
      refine chunkCover (lanes 26 9) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 9) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band27 {start width : ℕ} (positive : 1 ≤ start) (lower : 27 ≤ width) (upper : width ≤ 30) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 30 10 residue.val := by
      refine chunkCover (lanes 30 10) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 10) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band31 {start width : ℕ} (positive : 1 ≤ start) (lower : 31 ≤ width) (upper : width ≤ 33) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 33 11 residue.val := by
      refine chunkCover (lanes 33 11) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 11) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band34 {start width : ℕ} (positive : 1 ≤ start) (lower : 34 ≤ width) (upper : width ≤ 38) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 38 12 residue.val := by
      refine chunkCover (lanes 38 12) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 12) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band39 {start width : ℕ} (positive : 1 ≤ start) (lower : 39 ≤ width) (upper : width ≤ 41) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 41 13 residue.val := by
      refine chunkCover (lanes 41 13) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 13) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band42 {start width : ℕ} (positive : 1 ≤ start) (lower : 42 ≤ width) (upper : width ≤ 49) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 49 14 residue.val := by
      refine chunkCover (lanes 49 14) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 14) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band51 {start width : ℕ} (positive : 1 ≤ start) (lower : 51 ≤ width) (upper : width ≤ 53) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 53 15 residue.val := by
      refine chunkCover (lanes 53 15) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 15) (by decide) (by decide) (by decide +kernel) certified positive lower upper
  have band54 {start width : ℕ} (positive : 1 ≤ start) (lower : 54 ≤ width) (upper : width ≤ 54) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 54 16 residue.val := by
      refine chunkCover (lanes 54 16) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 16) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band55 {start width : ℕ} (positive : 1 ≤ start) (lower : 55 ≤ width) (upper : width ≤ 64) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 64 17 residue.val := by
      refine chunkCover (lanes 64 17) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 17) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band67 {start width : ℕ} (positive : 1 ≤ start) (lower : 67 ≤ width) (upper : width ≤ 69) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 69 18 residue.val := by
      refine chunkCover (lanes 69 18) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 18) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band70 {start width : ℕ} (positive : 1 ≤ start) (lower : 70 ≤ width) (upper : width ≤ 72) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 72 19 residue.val := by
      refine chunkCover (lanes 72 19) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 19) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band75 {start width : ℕ} (positive : 1 ≤ start) (lower : 75 ≤ width) (upper : width ≤ 76) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 76 20 residue.val := by
      refine chunkCover (lanes 76 20) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 20) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band79 {start width : ℕ} (positive : 1 ≤ start) (lower : 79 ≤ width) (upper : width ≤ 81) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 81 21 residue.val := by
      refine chunkCover (lanes 81 21) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 21) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band82 {start width : ℕ} (positive : 1 ≤ start) (lower : 82 ≤ width) (upper : width ≤ 85) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 85 22 residue.val := by
      refine chunkCover (lanes 85 22) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 22) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band90 {start width : ℕ} (positive : 1 ≤ start) (lower : 90 ≤ width) (upper : width ≤ 93) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 93 23 residue.val := by
      refine chunkCover (lanes 93 23) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 23) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  have band94 {start width : ℕ} (positive : 1 ≤ start) (lower : 94 ≤ width) (upper : width ≤ 96) :
      C start (start + width - 1) ≤ C 1 width := by
    have certified : ∀ residue : Fin 1020, lanes 96 24 residue.val := by
      refine chunkCover (lanes 96 24) ?_
      intro group
      fin_cases group <;> decide +kernel
    exact checkedRange (cap := 24) (by decide) (by decide) (by decide +kernel) certified positive lower upper

  refine ⟨?_, fun start positive violation => width50Residues positive violation⟩
  intro start width positive nonzero safe
  by_cases upto1 : width ≤ 1
  · exact band1 positive (by omega) upto1
  by_cases upto2 : width ≤ 2
  · exact band2 positive (by omega) upto2
  by_cases upto5 : width ≤ 5
  · exact band3 positive (by omega) upto5
  by_cases upto6 : width ≤ 6
  · exact band6 positive (by omega) upto6
  by_cases upto9 : width ≤ 9
  · exact band7 positive (by omega) upto9
  by_cases upto14 : width ≤ 14
  · exact band10 positive (by omega) upto14
  by_cases upto18 : width ≤ 18
  · exact band15 positive (by omega) upto18
  by_cases upto21 : width ≤ 21
  · exact band19 positive (by omega) upto21
  by_cases upto26 : width ≤ 26
  · exact band22 positive (by omega) upto26
  by_cases upto30 : width ≤ 30
  · exact band27 positive (by omega) upto30
  by_cases upto33 : width ≤ 33
  · exact band31 positive (by omega) upto33
  by_cases upto38 : width ≤ 38
  · exact band34 positive (by omega) upto38
  by_cases upto41 : width ≤ 41
  · exact band39 positive (by omega) upto41
  by_cases upto49 : width ≤ 49
  · exact band42 positive (by omega) upto49
  by_cases upto53 : width ≤ 53
  · exact band51 positive (by omega) upto53
  by_cases upto54 : width ≤ 54
  · exact band54 positive (by omega) upto54
  by_cases upto64 : width ≤ 64
  · exact band55 positive (by omega) upto64
  by_cases upto69 : width ≤ 69
  · exact band67 positive (by omega) upto69
  by_cases upto72 : width ≤ 72
  · exact band70 positive (by omega) upto72
  by_cases upto76 : width ≤ 76
  · exact band75 positive (by omega) upto76
  by_cases upto81 : width ≤ 81
  · exact band79 positive (by omega) upto81
  by_cases upto85 : width ≤ 85
  · exact band82 positive (by omega) upto85
  by_cases upto93 : width ≤ 93
  · exact band90 positive (by omega) upto93
  exact band94 positive (by omega) (by omega)

private lemma endpoint {base width low high : ℕ} (given : H1) (big : 50 ≤ base) (order : width ≤ base)
    (lo : low ≤ width) (hi : width ≤ high) (span : high ≤ low + 3)
    (allowed : high ∈ ({50, 66, 74, 78, 89} : Finset ℕ)) (different : high ≠ 50)
    (tail : C (low + 1) high = 0) : C (base + 1) (base + width) ≤ C 1 width := by
  have bound := given base high big (by omega) allowed (fun eqn => (different eqn).elim)
  have flat := splitPrefix low (high - low)
  rw [show low + (high - low) = high by omega, tail, Nat.add_zero] at flat
  exact (countMono (base + 1) (by omega : base + width ≤ base + high)).trans (bound.trans (flat.le.trans (countMono 1 lo)))

private lemma flatTails : C 66 66 = 0 ∧ C 74 74 = 0 ∧ C 78 78 = 0 ∧ C 87 89 = 0 := by
  have emptyTail (low high : ℕ) (composite : ∀ index : ℕ, low ≤ index → index ≤ high →
      ¬ ((index ^ 2 - index + 4) / 2).Prime) : C low high = 0 := by
    unfold C
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro index member
    obtain ⟨interval, prime⟩ := Finset.mem_filter.mp member
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp interval
    exact composite index lo hi prime
  refine ⟨emptyTail _ _ ?_, emptyTail _ _ ?_, emptyTail _ _ ?_, emptyTail _ _ ?_⟩ <;>
    intro index lo hi <;> interval_cases index <;> norm_num

private lemma shortSide (given : H1) {width base : ℕ} (positive : 1 ≤ width) (small : width ≤ 96) (order : width ≤ base) :
    C (base + 1) (base + width) ≤ C 1 width := by
  by_cases safe : width ≤ 49 ∨ (51 ≤ width ∧ width ≤ 64) ∨ (67 ≤ width ∧ width ≤ 72) ∨ (75 ≤ width ∧ width ≤ 76) ∨ (79 ≤ width ∧ width ≤ 85) ∨ (90 ≤ width ∧ width ≤ 96)
  · have h := finiteWindows.1 (base + 1) width (by omega) positive safe
    rwa [show base + 1 + width - 1 = base + width by omega] at h
  have choices : width = 50 ∨ (65 ≤ width ∧ width ≤ 66) ∨ (73 ≤ width ∧ width ≤ 74) ∨
      (77 ≤ width ∧ width ≤ 78) ∨ (86 ≤ width ∧ width ≤ 89) := by omega
  rcases choices with fifty | near66 | near74 | near78 | near89
  · subst width
    by_contra! bad
    have residues := finiteWindows.2 (base + 1) (by omega) (by simpa only [show base + 1 + 50 - 1 = base + 50 by omega] using bad)
    exact (Nat.not_lt_of_ge (given base 50 (by omega) (by omega) (by decide) (fun _ => residues))) bad
  · exact endpoint (low := 65) (high := 66) given (by omega) order near66.1 near66.2 (by decide) (by decide) (by decide) flatTails.1
  · exact endpoint (low := 73) (high := 74) given (by omega) order near74.1 near74.2 (by decide) (by decide) (by decide) flatTails.2.1
  · exact endpoint (low := 77) (high := 78) given (by omega) order near78.1 near78.2 (by decide) (by decide) (by decide) flatTails.2.2.1
  · exact endpoint (low := 86) (high := 89) given (by omega) order near89.1 near89.2 (by decide) (by decide) (by decide) flatTails.2.2.2

theorem main : H1 → H2 → type_of% @OMA.S_mo_388795.main := by
  intro short large
  apply halfPlane.mpr
  intro left right order
  by_cases zero : left = 0
  · subst left; simp
  by_cases small : left ≤ 96
  · have h := shortSide short (by omega : 1 ≤ left) small order
    have split := splitPrefix right left
    rw [Nat.add_comm right left] at split h
    omega
  exact large left right (by omega) order
end OMA.R_mo_388795_R3
