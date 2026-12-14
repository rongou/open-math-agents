import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

-- Credit: @avivorly

namespace WeightSixteenCubicGeometry

open Finset

theorem normalize_first_neighbors (neighbors : Finset (Fin 8)) (size : neighbors.card = 3)
    (zero_outside : 0 ∉ neighbors) :
    ∃ e : Equiv.Perm (Fin 8), e 0 = 0 ∧
      ∀ j, e j ∈ neighbors ↔ j = 1 ∨ j = 2 ∨ j = 3 := by
  let wanted : Finset (Fin 8) := {1, 2, 3}
  have wanted_size : wanted.card = 3 := by decide
  have zero_missing : 0 ∉ wanted := by decide
  let ew : ↥wanted ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using wanted_size)
  let en : ↥neighbors ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using size)
  let adjust : ↥wanted ≃ ↥neighbors := ew.trans en.symm
  let initial : Equiv.Perm (Fin 8) := adjust.extendSubtype
  have image_eq (j : Fin 8) : initial j ∈ neighbors ↔ j ∈ wanted := by
    by_cases inside : j ∈ wanted
    · exact iff_of_true (Equiv.extendSubtype_mem adjust _ inside) inside
    · exact iff_of_false (Equiv.extendSubtype_not_mem adjust _ inside) inside
  have initialZero : initial 0 ∉ neighbors := fun inside => zero_missing ((image_eq 0).mp inside)
  let restore := Equiv.swap (initial 0) 0
  have restore_mem (j : Fin 8) : restore j ∈ neighbors ↔ j ∈ neighbors := by
    by_cases first : j = initial 0
    · subst j
      simpa only [restore, Equiv.swap_apply_left] using iff_of_false zero_outside initialZero
    by_cases second : j = 0
    · subst j
      simpa only [restore, Equiv.swap_apply_right] using iff_of_false initialZero zero_outside
    rw [show restore j = j from Equiv.swap_apply_of_ne_of_ne first second]
  refine ⟨initial.trans restore, Equiv.swap_apply_left _ _, ?_⟩
  intro j
  change restore (initial j) ∈ neighbors ↔ _
  rw [restore_mem, image_eq]
  simp [wanted]

end WeightSixteenCubicGeometry

namespace FiniteSearchMasks

variable {α : Type}

def bitMask (xs : List α) (chosen : α → Bool) : Nat :=
  (xs.zipIdx.map fun (x, i) => if chosen x then 2^i else 0).foldr Nat.lor 0

lemma foldr_or_testBit (words : List Nat) (i : Nat) :
    (words.foldr Nat.lor 0).testBit i = true ↔ ∃ n ∈ words, n.testBit i = true := by
  induction words with
  | nil => simp
  | cons word words ih =>
      change (word ||| words.foldr Nat.lor 0).testBit i = true ↔ _
      simp only [Nat.testBit_lor, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with bit | ⟨n, hn, bit⟩
        · exact ⟨word, Or.inl rfl, bit⟩
        · exact ⟨n, Or.inr hn, bit⟩
      · rintro ⟨n, h, bit⟩
        rcases h with rfl | mem
        · exact Or.inl bit
        · exact Or.inr ⟨n, mem, bit⟩

theorem bitMask_testBit (xs : List α) (chosen : α → Bool) (i : Nat) :
    (bitMask xs chosen).testBit i = true ↔ ∃ x, xs[i]? = some x ∧ chosen x = true := by
  rw [bitMask, foldr_or_testBit]
  constructor
  · rintro ⟨n, member, set⟩
    obtain ⟨⟨x,j⟩, hxj, rfl⟩ := List.mem_map.mp member
    cases hx : chosen x with
    | false => simp [hx] at set
    | true =>
      have ji : j = i := by simpa [hx, Nat.testBit_two_pow] using set
      subst j
      exact ⟨x, List.mk_mem_zipIdx_iff_getElem?.mp hxj, hx⟩
  · rintro ⟨x, hx, chosen_x⟩
    refine ⟨2^i, ?_, Nat.testBit_two_pow_self⟩
    apply List.mem_map.mpr
    exact ⟨(x,i), List.mk_mem_zipIdx_iff_getElem?.mpr hx, by simp [chosen_x]⟩

lemma bitMask_getElem_testBit (xs : List α) (chosen : α → Bool) (i : ℕ) (in_list : i < xs.length) :
    (bitMask xs chosen).testBit i = chosen xs[i] := by
  apply Bool.eq_iff_iff.mpr
  rw [bitMask_testBit]
  simp [List.getElem?_eq_getElem in_list]

end FiniteSearchMasks

namespace WeightSixteenCubicGraphs

open Finset FiniteSearchMasks

def rowMasks : List Nat := [0x7f, 0x1f81, 0x3e082, 0x3c2104, 0x1c44208, 0x6488410, 0xa910820, 0xd221040]

def rowMask (v : Nat) : Nat := rowMasks[v]?.getD 0

def offset (v : Fin 7) : Nat := ([0,7,13,18,22,25,27] : List Nat)[v.val]?.getD 0

def width (v : Fin 7) : Nat := 7-v.val

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | steps+1, word => if word = 0 then 0 else
    1 + countBits steps (word ^^^ 2^word.log2)

def degree (code v : Nat) : Nat := countBits 7 (code &&& rowMask v)

def edgeIndex (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  a * (15-a)/2 + (b-a-1)

lemma countBits_correct (steps w : Nat) (S : Finset Nat) (size : S.card ≤ steps)
    (agreement : ∀ i, w.testBit i = true ↔ i ∈ S) : countBits steps w = S.card := by
  induction steps generalizing w S with
  | zero =>
    have empty : S.card = 0 := by omega
    exact empty.symm
  | succ n ih =>
    by_cases zero : w = 0
    · have none : S = ∅ := by
        ext i
        rw [← agreement i, zero]
        simp
      simp [countBits, zero, none]
    · let i := w.log2
      have chosen : i ∈ S := (agreement i).mp (Nat.testBit_log2 zero)
      have bit : w.testBit i = true := Nat.testBit_log2 zero
      have size' : (S.erase i).card ≤ n := by
        rw [Finset.card_erase_of_mem chosen]
        omega
      have reduced (j : Nat) :
          (w ^^^ 2^i).testBit j = true ↔ j ∈ S.erase i := by
        by_cases same : j = i
        · subst j
          simp [Nat.testBit_xor, Nat.testBit_two_pow_self, bit]
        · simp only [Nat.testBit_xor, Nat.testBit_two_pow, Ne.symm same, decide_false,
            Bool.xor_false, Finset.mem_erase]
          exact (agreement j).trans ⟨fun hit => ⟨same,hit⟩, fun hit => hit.2⟩
      simp only [countBits, if_neg zero]
      change 1 + countBits n (w ^^^ 2^i) = _
      rw [ih _ _ size' reduced, Finset.card_erase_of_mem chosen]
      have positive := Finset.card_pos.mpr ⟨i, chosen⟩
      omega

def pairs : List (Fin 8 × Fin 8) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)]

lemma pairs_size : pairs.length = 28 := rfl

def pairOf (i : Fin 28) : Fin 8 × Fin 8 := pairs[i.val]'(by simpa only [pairs_size] using i.isLt)

def neighbor (v : Fin 8) (i : Fin 28) : Fin 8 :=
  if (pairOf i).1 = v then (pairOf i).2 else (pairOf i).1

def encode (g : Fin 8 → Fin 8 → Bool) : Nat :=
  bitMask pairs (fun (v,w) => g v w)

lemma encode_bit (g : Fin 8 → Fin 8 → Bool) (i : Fin 28) :
    (encode g).testBit i.val = g (pairOf i).1 (pairOf i).2 := by
  unfold encode pairOf
  exact bitMask_getElem_testBit _ _ _ (by simpa only [pairs_size] using i.isLt)

lemma encode_off (g : Fin 8 → Fin 8 → Bool) (i : Nat) (outside : 28 ≤ i) :
    (encode g).testBit i = false := by
  by_contra on
  have yes : (encode g).testBit i = true := Bool.eq_true_of_not_eq_false on
  obtain ⟨edge, found, _⟩ := (bitMask_testBit _ _ _).mp yes
  rw [List.getElem?_eq_none (by simpa only [pairs_size] using outside)] at found
  contradiction

lemma encode_bound (g : Fin 8 → Fin 8 → Bool) : encode g < 2^28 := by
  by_cases empty : encode g = 0
  · simp [empty]
  · apply (Nat.log2_lt empty).mp
    by_contra outside
    exact Bool.false_ne_true ((encode_off g _ (Nat.le_of_not_gt outside)).symm.trans (Nat.testBit_log2 empty))

lemma row_bit : ∀ (v : Fin 8) (i : Fin 28),
    (rowMask v.val).testBit i.val = decide ((pairOf i).1 = v ∨ (pairOf i).2 = v) := by decide +kernel

lemma index_of_pair (v : Fin 8) (i : Fin 28)
    (joined : (pairOf i).1 = v ∨ (pairOf i).2 = v) :
    edgeIndex v.val (neighbor v i).val = i.val := by
  have Numeric : ∀ v : Fin 8, ∀ i : Fin 28, (pairOf i).1 = v ∨ (pairOf i).2 = v →
      edgeIndex v.val (neighbor v i).val = i.val := by decide +kernel
  exact Numeric v i joined

lemma ordered_pair_exists (v w : Fin 8) (different : v ≠ w) :
    ∃ i : Fin 28, pairOf i = (v,w) ∨ pairOf i = (w,v) := by
  have Numeric : ∀ v w : Fin 8, v ≠ w →
      ∃ i : Fin 28, pairOf i = (v,w) ∨ pairOf i = (w,v) := by decide +kernel
  exact Numeric v w different

lemma relevant_bit (g : Fin 8 → Fin 8 → Bool) (symm : ∀ x y, g x y = g y x)
    (v : Fin 8) (i : Fin 28) :
    (encode g &&& rowMask v.val).testBit i.val = true ↔
      ((pairOf i).1 = v ∨ (pairOf i).2 = v) ∧ g v (neighbor v i) = true := by
  rw [Nat.testBit_land, encode_bit, row_bit, Bool.and_eq_true, decide_eq_true_eq, and_comm]
  by_cases first : (pairOf i).1 = v
  · simp [first, neighbor]
  by_cases second : (pairOf i).2 = v
  · simp [first, second, neighbor, symm (pairOf i).1 v]
  · simp [first, second]

theorem degree_encode (g : Fin 8 → Fin 8 → Bool) (symm : ∀ x y, g x y = g y x)
    (loopfree : ∀ x, g x x = false) (v : Fin 8) :
    degree (encode g) v.val = (Finset.univ.filter fun w => g v w = true).card := by
  classical
  let bs : Finset (Fin 28) := Finset.univ.filter fun i => (encode g &&& rowMask v.val).testBit i.val = true
  let ns : Finset (Fin 8) := Finset.univ.filter fun w => g v w = true
  have chosen (i : Fin 28) : i ∈ bs ↔
      ((pairOf i).1 = v ∨ (pairOf i).2 = v) ∧ g v (neighbor v i) = true := by
    simpa only [bs, Finset.mem_filter, Finset.mem_univ, true_and] using relevant_bit g symm v i
  have card_eq : bs.card = ns.card := by
    apply Finset.card_bij (fun i _ => neighbor v i)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((chosen i).mp hi).2⟩
    · intro i hi j hj eq
      apply Fin.ext
      have left := index_of_pair v i ((chosen i).mp hi).1
      have right := index_of_pair v j ((chosen j).mp hj).1
      rw [eq] at left
      exact left.symm.trans right
    · intro w hw
      have active := (Finset.mem_filter.mp hw).2
      have different : v ≠ w := by intro same; subst w; simp [loopfree] at active
      obtain ⟨i, orientation⟩ := ordered_pair_exists v w different
      obtain first | second := orientation
      · have pick : neighbor v i = w := by simp [neighbor, first]
        exact ⟨i,(chosen i).mpr ⟨Or.inl (by rw [first]), by rwa [pick]⟩,pick⟩
      · have pick : neighbor v i = w := by simp [neighbor, second, different.symm]
        exact ⟨i,(chosen i).mpr ⟨Or.inr (by rw [second]), by rwa [pick]⟩,pick⟩
  let selected := bs.image Fin.val
  have count_selected : selected.card = bs.card := Finset.card_image_of_injective bs Fin.val_injective
  have bounded : ns.card ≤ 7 := by
    have inside : ns ⊆ Finset.univ.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro same
      subst w
      have active := (Finset.mem_filter.mp hw).2
      simp [loopfree] at active
    have count := Finset.card_le_card inside
    rwa [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at count
  have agreement (i : Nat) :
      (encode g &&& rowMask v.val).testBit i = true ↔ i ∈ selected := by
    by_cases within : i < 28
    · constructor
      · intro hit
        exact Finset.mem_image.mpr ⟨⟨i,within⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩, rfl⟩
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hj).2
    · have bit := encode_off g i (Nat.le_of_not_gt within)
      have absent : i ∉ selected := by
        intro hi
        obtain ⟨j,_,same⟩ := Finset.mem_image.mp hi
        exact within (same ▸ j.isLt)
      simp [bit, absent]
  have values := countBits_correct 7 (encode g &&& rowMask v.val) selected
    (count_selected.trans card_eq ▸ bounded) agreement
  change countBits 7 (encode g &&& rowMask v.val) = ns.card
  exact values.trans (count_selected.trans card_eq)

end WeightSixteenCubicGraphs

namespace WeightSixteenCubicGraphs

open Finset WeightSixteenCubicGeometry

lemma first_pairs : ∀ i : Fin 7,
    (pairOf ⟨i.val, by omega⟩).1 = 0 ∧
    ((7 : Nat).testBit i.val = true ↔
      (pairOf ⟨i.val, by omega⟩).2 = 1 ∨
      (pairOf ⟨i.val, by omega⟩).2 = 2 ∨
      (pairOf ⟨i.val, by omega⟩).2 = 3) := by decide +kernel

lemma first_row_encoding (g : Fin 8 → Fin 8 → Bool)
    (row : ∀ j, g 0 j = true ↔ j = 1 ∨ j = 2 ∨ j = 3) :
    encode g &&& (2^7-1) = 7 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases within : j < 7
  · let i : Fin 7 := ⟨j,within⟩
    let k : Fin 28 := ⟨j,by omega⟩
    rw [Nat.testBit_land, Nat.testBit_two_pow_sub_one, decide_eq_true within, Bool.and_true]
    change (encode g).testBit k.val = (7:Nat).testBit i.val
    rw [encode_bit, (first_pairs i).1]
    exact Bool.eq_iff_iff.mpr ((row (pairOf k).2).trans (first_pairs i).2.symm)
  · have zero := Nat.testBit_lt_two_pow ((show 7 < 2^7 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt within)))
    simp only [Nat.testBit_land, Nat.testBit_two_pow_sub_one, decide_eq_false within,
      Bool.and_false, zero]

end WeightSixteenCubicGraphs

namespace WeightSixteenCubicGraphs

def low (word bits : Nat) : Nat := word &&& (2^bits-1)

def stage (v : Fin 7) (previous : List Nat) : List Nat :=
  previous.flatMap fun old => (List.range (2^width v)).filterMap fun piece =>
    let child := old ||| (piece <<< offset v)
    if degree child v.val = 3 then some child else none

def enumerate : List Nat :=
  (stage 6 (stage 5 (stage 4 (stage 3 (stage 2 (stage 1 [7])))))).filter fun w => degree w 7 = 3

lemma mask_length (v : Fin 7) : rowMask v.val < 2^(offset v + width v) := by
  fin_cases v <;> decide

lemma low_full (w n : Nat) (range : w < 2^n) : low w n = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i<n
  · simp only [low, Nat.testBit_land, Nat.testBit_two_pow_sub_one, decide_eq_true inside, Bool.and_true]
  · have blank := Nat.testBit_lt_two_pow (range.trans_le
       (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)))
    simp only [low, Nat.testBit_land, blank, Bool.false_and]

lemma low_preserves_degree (w : Nat) (v : Fin 7) :
    degree (low w (offset v + width v)) v.val = degree w v.val := by
  have agree : low w (offset v + width v) &&& rowMask v.val = w &&& rowMask v.val := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i < offset v + width v
    · simp only [low, Nat.testBit_land, Nat.testBit_two_pow_sub_one, decide_eq_true inside, Bool.and_true]
    · have blank := Nat.testBit_lt_two_pow ((mask_length v).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)))
      simp only [Nat.testBit_land, blank, Bool.and_false]
  unfold degree
  rw [agree]

lemma low_extend (w offset width : Nat) :
    low w offset ||| (low (w >>> offset) width <<< offset) = low w (offset+width) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [low, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases lower : i<offset
  · have past : ¬ offset ≤ i := by omega
    have inside : i<offset+width := by omega
    simp [lower,past,inside]
  · have reached : offset ≤ i := by omega
    have same : i-offset+offset = i := Nat.sub_add_cancel reached
    have next : i - offset < width ↔ i < offset + width := by omega
    simp [lower,reached,next]

lemma stage_complete (w : Nat) (v : Fin 7) (nodes : List Nat)
    (previous : low w (offset v) ∈ nodes) (good : degree w v.val = 3) :
    low w (offset v + width v) ∈ stage v nodes := by
  unfold stage
  apply List.mem_flatMap.mpr
  refine ⟨low w (offset v), previous, List.mem_filterMap.mpr ⟨low (w >>> offset v) (width v), ?_, ?_⟩⟩
  · apply List.mem_range.mpr
    exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  · rw [low_extend]
    dsimp only
    rw [low_preserves_degree, good, if_pos rfl]

lemma enumerate_complete (w : Nat) (small : w < 2^28)
    (normal : low w 7 = 7) (cubic : ∀ v < 8, degree w v = 3) : w ∈ enumerate := by
  have initial : low w (offset 1) ∈ [7] := by
    change low w 7 ∈ [7]
    simp [normal]
  have one := stage_complete w 1 _ initial (cubic 1 (by decide))
  have two := stage_complete w 2 _ one (cubic 2 (by decide))
  have three := stage_complete w 3 _ two (cubic 3 (by decide))
  have four := stage_complete w 4 _ three (cubic 4 (by decide))
  have five := stage_complete w 5 _ four (cubic 5 (by decide))
  have six := stage_complete w 6 _ five (cubic 6 (by decide))
  unfold enumerate
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true (cubic 7 (by decide))⟩
  change low w 28 ∈ _ at six
  simpa only [low_full w 28 small] using six

def edges : List (Nat × Nat) :=
  (List.range 8).flatMap fun a => ((List.range 8).filter fun b => a < b).map fun b => (a,b)

def imageOf (packed i : Nat) : Nat := ((packed >>> (3*i)) &&& 7)

def moveWord (word move : Nat) : Nat :=
  (edges.zipIdx.map fun (e,j) =>
    if word.testBit j then 2^edgeIndex (imageOf move e.1) (imageOf move e.2) else 0).foldr Nat.lor 0

def representatives : List Nat := [0x1da9807, 0x2e69807, 0x3569807, 0x35a5807, 0x3da1087, 0xfc02187]

inductive EntryTable where
  | leaf (p : Nat)
  | node (pivot : Nat) (left right : EntryTable)

def EntryTable.row (p : Nat) : Nat × (Nat × Nat) :=
  (p >>> 27, ((p >>> 24) &&& 7, p &&& 0xffffff))

def EntryTable.find (key : Nat) : EntryTable → Nat × (Nat × Nat)
  | .leaf p => EntryTable.row p
  | .node pivot left right => if key<pivot then left.find key else right.find key

def EntryTable.all (test : Nat × (Nat × Nat) → Bool) : EntryTable → Bool
  | .leaf p => test (EntryTable.row p)
  | .node _ left right => left.all test && right.all test

lemma EntryTable.find_correct (table : EntryTable) (test : Nat × (Nat × Nat) → Bool)
    (accepted : table.all test = true) (key : Nat) : test (table.find key) = true := by
  induction table with
  | leaf row => exact accepted
  | node pivot left right ihLeft ihRight =>
    change (left.all test && right.all test) = true at accepted
    simp only [Bool.and_eq_true] at accepted
    obtain ⟨goodLeft, goodRight⟩ := accepted
    by_cases low : key < pivot
    · simpa only [EntryTable.find, if_pos low] using ihLeft goodLeft
    · simpa only [EntryTable.find, if_neg low] using ihRight goodRight

def records : EntryTable := (.node 0xa668a07 (.node 0x6e24907 (.node 0x4f24c07 (.node 0x3a8d807 (.node 0x3659807 (.node 0x2ea5807 (.node 0x1f19407 (.node 0x1e99807 (.node 0x1db1407 (.leaf 0xed4c038fac688) (.leaf 0xed8a038f74688)) (.node 0x1eb0c07 (.leaf 0xf4cc038dec688) (.leaf 0xf586038bf4688))) (.node 0x2e69807 (.node 0x1f28c07 (.leaf 0xf8ca038d7c688) (.leaf 0xf946038bbc688)) (.node 0x2e71407 (.leaf 0x1734c039fac688) (.leaf 0x1738a039f74688)))) (.node 0x34f1807 (.node 0x2f25407 (.node 0x2eb1207 (.leaf 0x1752c039fa5688) (.leaf 0x17589039f66688)) (.node 0x2f29207 (.leaf 0x1792a039f35688) (.leaf 0x17949039f2e688))) (.node 0x3571407 (.node 0x3569807 (.leaf 0x1a78c0396acdc1) (.leaf 0x1ab4c03afac688)) (.node 0x35a5807 (.leaf 0x1ab8a03afac650) (.node 0x35b1207 (.leaf 0x1ad2c03bfac688) (.leaf 0x1ad8903bfac650)))))) (.node 0x3728a07 (.node 0x370d807 (.node 0x3695807 (.node 0x3670c07 (.leaf 0x1b2cc03bde5688) (.leaf 0x1b38603bde5650)) (.node 0x36b0a07 (.leaf 0x1b4ac03ade5688) (.leaf 0x1b58503ade5650))) (.node 0x3719207 (.node 0x3715407 (.leaf 0x1b86c0396acf81) (.leaf 0x1b8aa03afac2d0)) (.node 0x3724c07 (.leaf 0x1b8c903bfac2d0) (.leaf 0x1b92603bde52d0)))) (.node 0x3969407 (.node 0x38e9807 (.node 0x3730607 (.leaf 0x1b94503ade52d0) (.leaf 0x1b9830396ace31)) (.node 0x38f1407 (.leaf 0x1c74c03af74650) (.leaf 0x1c78a03af74688))) (.node 0x39a9207 (.node 0x39a5407 (.leaf 0x1cb4a039754dc1) (.leaf 0x1cd2a03bf74688)) (.node 0x3a59407 (.leaf 0x1cd4903bf74650) (.node 0x3a68c07 (.leaf 0x1d2ca03bd3d688) (.leaf 0x1d34603bd3d650))))))) (.node 0x3e28907 (.node 0x3ca3807 (.node 0x3aa8a07 (.node 0x3a99207 (.node 0x3a95407 (.leaf 0x1d46c03af742d0) (.leaf 0x1d4aa039754f81)) (.node 0x3aa4c07 (.leaf 0x1d4c903bf742d0) (.leaf 0x1d52603bd3d2d0))) (.node 0x3b0d407 (.node 0x3ab0607 (.leaf 0x1d545039754e31) (.leaf 0x1d58303ad3d2d0)) (.node 0x3b28607 (.leaf 0x1d86a03ad3d688) (.leaf 0x1d94303ad3d650)))) (.node 0x3da1087 (.node 0x3d23407 (.node 0x3cb1107 (.leaf 0x1e51c03b2ee9c2) (.leaf 0x1e58883b2ee83a)) (.node 0x3d29107 (.leaf 0x1e91a03b35e9c2) (.leaf 0x1e94883b35e83a))) (.node 0x3e13407 (.node 0x3e0b807 (.leaf 0x1ed0843cfac688) (.leaf 0x1f05c03b2eef02)) (.node 0x3e19107 (.leaf 0x1f09a03b35ef02) (.node 0x3e22c07 (.leaf 0x1f0c883cfac4c8) (.leaf 0x1f11603cfac458)))))) (.node 0x4da5807 (.node 0x3f09087 (.node 0x3e91087 (.node 0x3e30507 (.leaf 0x1f14483b35ee22) (.leaf 0x1f18283b2eee22)) (.node 0x3ea0887 (.leaf 0x1f48843b35e13a) (.leaf 0x1f50443b35e1e2))) (.node 0x4cf1807 (.node 0x3f20487 (.leaf 0x1f84843b2ee13a) (.leaf 0x1f90243b2ee1e2)) (.node 0x4d69807 (.leaf 0x2678c0396a5dc1) (.node 0x4d71407 (.leaf 0x26b4c03bfa5688) (.leaf 0x26b8a03bfa5650))))) (.node 0x4e95807 (.node 0x4e59807 (.node 0x4db1207 (.leaf 0x26d2c03afa5688) (.leaf 0x26d8903afa5650)) (.node 0x4e70c07 (.leaf 0x272cc03adec688) (.leaf 0x2738603adec650))) (.node 0x4f0d807 (.node 0x4eb0a07 (.leaf 0x274ac03bdec688) (.leaf 0x2758503bdec650)) (.node 0x4f15407 (.leaf 0x2786c0396a5f81) (.node 0x4f19207 (.leaf 0x278aa03bfa52d0) (.leaf 0x278c903afa52d0)))))))) (.node 0x5e12c07 (.node 0x59a8a07 (.node 0x5718a07 (.node 0x5570c07 (.node 0x4f30607 (.node 0x4f28a07 (.leaf 0x2792603adec2d0) (.leaf 0x2794503bdec2d0)) (.node 0x5559807 (.leaf 0x279830396a5e31) (.leaf 0x2aacc039dec688))) (.node 0x55b0a07 (.node 0x5595807 (.leaf 0x2ab86039bf4688) (.leaf 0x2acac039de5688)) (.node 0x5714c07 (.leaf 0x2ad85039be6688) (.leaf 0x2b8a60399f5688)))) (.node 0x5968c07 (.node 0x58f0c07 (.node 0x58d9807 (.leaf 0x2b8c50399ee688) (.leaf 0x2c6cc03abf4650)) (.node 0x5959407 (.leaf 0x2c78603abf4688) (.leaf 0x2caca03b9bd650))) (.node 0x5995407 (.node 0x598d807 (.leaf 0x2cb4603b9bd688) (.leaf 0x2cc6c03abf42d0)) (.node 0x5999207 (.leaf 0x2ccaa03b9bd2d0) (.node 0x59a4c07 (.leaf 0x2ccc9039ad4e31) (.leaf 0x2cd26039ad4f81)))))) (.node 0x5cb0907 (.node 0x5a98a07 (.node 0x5a58c07 (.node 0x59b0607 (.leaf 0x2cd4503bbf42d0) (.leaf 0x2cd8303a9bd2d0)) (.node 0x5a94c07 (.leaf 0x2d2c6039ad4dc1) (.leaf 0x2d4a603bbf4688))) (.node 0x5b18607 (.node 0x5b0cc07 (.leaf 0x2d4c503bbf4650) (.leaf 0x2d86603a9bd688)) (.node 0x5c93807 (.leaf 0x2d8c303a9bd650) (.leaf 0x2e49c03b66e9c2)))) (.node 0x5d22c07 (.node 0x5d13407 (.node 0x5d0b807 (.leaf 0x2e58483b66e83a) (.leaf 0x2e85c03b66ef02)) (.node 0x5d19107 (.leaf 0x2e89a03cdec458) (.leaf 0x2e8c883ba5ee22))) (.node 0x5d30507 (.node 0x5d28907 (.leaf 0x2e91603ba5ef02) (.leaf 0x2e94483cdec4c8)) (.node 0x5d91087 (.leaf 0x2e98283b66ee22) (.node 0x5da0887 (.leaf 0x2ec8843ba5e1e2) (.leaf 0x2ed0443ba5e13a))))))) (.node 0x6a55407 (.node 0x6670a07 (.node 0x5f10487 (.node 0x5e90887 (.node 0x5e18907 (.leaf 0x2f09603ba5e9c2) (.leaf 0x2f0c483ba5e83a)) (.node 0x5f08887 (.leaf 0x2f48443cdec688) (.leaf 0x2f84443b66e13a))) (.node 0x6571207 (.node 0x6565807 (.leaf 0x2f88243b66e1e2) (.leaf 0x32b2c038fa5688)) (.node 0x6655807 (.leaf 0x32b89038f66688) (.leaf 0x332ac038de5688)))) (.node 0x68f1207 (.node 0x6724a07 (.node 0x6715207 (.leaf 0x33385038be6688) (.leaf 0x338a9038d67688)) (.node 0x68e5807 (.leaf 0x33925038ba7688) (.leaf 0x3472c03af66650))) (.node 0x6969207 (.node 0x6965407 (.leaf 0x3478903af66688) (.leaf 0x34b2a03bf66650)) (.node 0x69a5207 (.leaf 0x34b4903bf66688) (.node 0x6a4d807 (.leaf 0x34d29039762dc1) (.leaf 0x3526c03af662d0)))))) (.node 0x6c63807 (.node 0x6a70607 (.node 0x6a64c07 (.node 0x6a59207 (.leaf 0x352aa03bf662d0) (.leaf 0x352c9039762f81)) (.node 0x6a68a07 (.leaf 0x35326039762e31) (.leaf 0x3534503bd2f2d0))) (.node 0x6aa4a07 (.node 0x6a95207 (.leaf 0x3538303ad2f2d0) (.leaf 0x354a903bd2f688)) (.node 0x6b0d207 (.leaf 0x3552503bd2f650) (.node 0x6b24607 (.leaf 0x3586903ad2f688) (.leaf 0x3592303ad2f650))))) (.node 0x6d61087 (.node 0x6d23207 (.node 0x6c71107 (.leaf 0x3631c03b2f59c2) (.leaf 0x3638883b2f583a)) (.node 0x6d25107 (.leaf 0x3691903b3739c2) (.leaf 0x3692883b37383a))) (.node 0x6e13207 (.node 0x6e07807 (.leaf 0x36b0843cfa5688) (.leaf 0x3703c03b2f5f02)) (.node 0x6e15107 (.leaf 0x3709903b373f02) (.node 0x6e22a07 (.leaf 0x370a883cfa54c8) (.leaf 0x3711503cfa5458))))))))) (.node 0x7a90287 (.node 0x7704887 (.node 0x7258a07 (.node 0x714d807 (.node 0x6f05087 (.node 0x6e51087 (.node 0x6e30307 (.leaf 0x3712483b373e22) (.leaf 0x3718183b2f5e22)) (.node 0x6e60887 (.leaf 0x3728843b37313a) (.leaf 0x3730443b3731e2))) (.node 0x70d5807 (.node 0x6f20287 (.leaf 0x3782843b2f513a) (.leaf 0x3790143b2f51e2)) (.node 0x70f0a07 (.leaf 0x386ac03abe6650) (.leaf 0x3878503abe6688)))) (.node 0x7168a07 (.node 0x7159207 (.node 0x7155407 (.leaf 0x38a6c03abe62d0) (.leaf 0x38aaa039ae2e31)) (.node 0x7164c07 (.leaf 0x38ac903b9af2d0) (.leaf 0x38b2603bbe62d0))) (.node 0x7195207 (.node 0x7170607 (.leaf 0x38b45039ae2f81) (.leaf 0x38b8303a9af2d0)) (.node 0x71a4a07 (.leaf 0x38ca903b9af650) (.node 0x7254c07 (.leaf 0x38d2503b9af688) (.leaf 0x392a603bbe6650)))))) (.node 0x7515107 (.node 0x7453807 (.node 0x730ca07 (.node 0x7294a07 (.leaf 0x392c503bbe6688) (.leaf 0x394a5039ae2dc1)) (.node 0x7314607 (.leaf 0x3986503a9af688) (.leaf 0x398a303a9af650))) (.node 0x7507807 (.node 0x7470907 (.leaf 0x3a29c03b6759c2) (.leaf 0x3a38483b67583a)) (.node 0x7513207 (.leaf 0x3a83c03b675f02) (.leaf 0x3a89903cde5458)))) (.node 0x7551087 (.node 0x7524907 (.node 0x7522a07 (.leaf 0x3a8a883ba73e22) (.leaf 0x3a91503ba73f02)) (.node 0x7530307 (.leaf 0x3a92483cde54c8) (.leaf 0x3a98183b675e22))) (.node 0x7612a07 (.node 0x7560887 (.leaf 0x3aa8843ba731e2) (.leaf 0x3ab0443ba7313a)) (.node 0x7614907 (.leaf 0x3b09503ba739c2) (.node 0x7650887 (.leaf 0x3b0a483ba7383a) (.leaf 0x3b28443cde5688))))))) (.node 0x790b207 (.node 0x7887807 (.node 0x7859107 (.node 0x784b807 (.node 0x7710287 (.leaf 0x3b82443b67513a) (.leaf 0x3b88143b6751e2)) (.node 0x7853407 (.leaf 0x3c25c039e1ab0e) (.leaf 0x3c29a03b6705ec))) (.node 0x7868907 (.node 0x7862c07 (.leaf 0x3c2c883b2f057c) (.leaf 0x3c31603b2f05ec)) (.node 0x7870507 (.leaf 0x3c34483b67057c) (.leaf 0x3c382839e1aa66)))) (.node 0x78a4907 (.node 0x7895107 (.node 0x7893207 (.leaf 0x3c43c039e1a94e) (.leaf 0x3c49903b6465ec)) (.node 0x78a2a07 (.leaf 0x3c4a883b2c657c) (.leaf 0x3c51503b2c65ec))) (.node 0x78d1087 (.node 0x78b0307 (.leaf 0x3c52483b64657c) (.leaf 0x3c581839e1a86e)) (.node 0x78e0887 (.leaf 0x3c6884396b8366) (.node 0x7907407 (.leaf 0x3c7044396b832e) (.leaf 0x3c83a03b670eac)))))) (.node 0x7a06c07 (.node 0x7928307 (.node 0x7922607 (.node 0x790d107 (.leaf 0x3c85903b646eac) (.leaf 0x3c8688396b8a66)) (.node 0x7924507 (.leaf 0x3c9130396b8b0e) (.leaf 0x3c92283b646f54))) (.node 0x7960487 (.node 0x7949087 (.leaf 0x3c94183b670f54) (.leaf 0x3ca4843b2c6abc)) (.node 0x7985087 (.leaf 0x3cb0243b2c6bd4) (.node 0x79a0287 (.leaf 0x3cc2843b2f0abc) (.leaf 0x3cd0143b2f0bd4))))) (.node 0x7a14507 (.node 0x7a0c907 (.node 0x7a0aa07 (.leaf 0x3d03603b2f0eac) (.leaf 0x3d05503b2c6eac)) (.node 0x7a12607 (.leaf 0x3d0648396b886e) (.leaf 0x3d0930396b894e))) (.node 0x7a48887 (.node 0x7a18307 (.leaf 0x3d0a283b2c6f54) (.leaf 0x3d0c183b2f0f54)) (.node 0x7a50487 (.leaf 0x3d24443b646abc) (.node 0x7a84887 (.leaf 0x3d28243b646bd4) (.leaf 0x3d42443b670abc)))))))) (.node 0x9658c07 (.node 0x8e95407 (.node 0x7e10187 (.node 0x7c22907 (.node 0x7b08287 (.node 0x7b04487 (.leaf 0x3d48143b670bd4) (.leaf 0x3d822439e1a366)) (.node 0x7c13107 (.leaf 0x3d841439e1a32e) (.leaf 0x3e09883c7355c1))) (.node 0x7d20187 (.node 0x7d03087 (.leaf 0x3e11483c8f55c1) (.leaf 0x3e81843c735e81)) (.node 0x7e02887 (.leaf 0x3e900c3c735e11) (.leaf 0x3f01443c8f5e81)))) (.node 0x8da5407 (.node 0x8cf1407 (.node 0x8ce9807 (.leaf 0x3f080c3c8f5e11) (.leaf 0x4674c03bf35650)) (.node 0x8d69407 (.leaf 0x4678a03bf35688) (.leaf 0x46b4a039715dc1))) (.node 0x8e59407 (.node 0x8da9207 (.leaf 0x46d2a03af35688) (.leaf 0x46d4903af35650)) (.node 0x8e68c07 (.leaf 0x472ca03ad7c688) (.node 0x8e8d807 (.leaf 0x4734603ad7c650) (.leaf 0x4746c03bf352d0)))))) (.node 0x94f0c07 (.node 0x8eb0607 (.node 0x8ea4c07 (.node 0x8e99207 (.leaf 0x474aa039715f81) (.leaf 0x474c903af352d0)) (.node 0x8ea8a07 (.leaf 0x4752603ad7c2d0) (.leaf 0x47545039715e31))) (.node 0x8f28607 (.node 0x8f0d407 (.leaf 0x4758303bd7c2d0) (.leaf 0x4786a03bd7c688)) (.node 0x94d9807 (.leaf 0x4794303bd7c650) (.leaf 0x4a6cc03b9f5650)))) (.node 0x9595407 (.node 0x9568c07 (.node 0x9559407 (.leaf 0x4a78603b9f5688) (.leaf 0x4aaca03abbc650)) (.node 0x958d807 (.leaf 0x4ab4603abbc688) (.leaf 0x4ac6c03b9f52d0))) (.node 0x95a4c07 (.node 0x9599207 (.leaf 0x4acaa03abbc2d0) (.leaf 0x4acc90398d5e31)) (.node 0x95a8a07 (.leaf 0x4ad260398d5f81) (.node 0x95b0607 (.leaf 0x4ad4503a9f52d0) (.leaf 0x4ad8303bbbc2d0))))))) (.node 0x9d0b407 (.node 0x99a8607 (.node 0x9718607 (.node 0x9698a07 (.node 0x9694c07 (.leaf 0x4b2c60398d5dc1) (.leaf 0x4b4a603a9f5688)) (.node 0x970cc07 (.leaf 0x4b4c503a9f5650) (.leaf 0x4b86603bbbc688))) (.node 0x98e8c07 (.node 0x98d9407 (.leaf 0x4b8c303bbbc650) (.leaf 0x4c6ca039d7c688)) (.node 0x998d407 (.leaf 0x4c746039bbc688) (.leaf 0x4cc6a039d3d688)))) (.node 0x9c93407 (.node 0x9a98607 (.node 0x9a8cc07 (.leaf 0x4cd43039b3e688) (.leaf 0x4d4660399bd688)) (.node 0x9c8b807 (.leaf 0x4d4c303997e688) (.leaf 0x4e45c03cd7c458))) (.node 0x9ca2c07 (.node 0x9c99107 (.leaf 0x4e49a03b74ef02) (.leaf 0x4e4c883bacee22)) (.node 0x9ca8907 (.leaf 0x4e51603bacef02) (.node 0x9cb0507 (.leaf 0x4e54483b74ee22) (.leaf 0x4e58283cd7c4c8)))))) (.node 0xa4e5807 (.node 0x9e0ac07 (.node 0x9d89087 (.node 0x9d28507 (.leaf 0x4e85a03b74e9c2) (.leaf 0x4e94283b74e83a)) (.node 0x9da0487 (.leaf 0x4ec4843bace1e2) (.leaf 0x4ed0243bace13a))) (.node 0x9e88887 (.node 0x9e18507 (.leaf 0x4f05603bace9c2) (.leaf 0x4f0c283bace83a)) (.node 0x9e90487 (.leaf 0x4f44443b74e1e2) (.node 0x9f08487 (.leaf 0x4f48243b74e13a) (.leaf 0x4f84243cd7c688))))) (.node 0xa5a5207 (.node 0xa565407 (.node 0xa4f1207 (.leaf 0x5272c03bf2e650) (.leaf 0x5278903bf2e688)) (.node 0xa569207 (.leaf 0x52b2a03af2e650) (.leaf 0x52b4903af2e688))) (.node 0xa655407 (.node 0xa64d807 (.leaf 0x52d2903972adc1) (.leaf 0x5326c03bf2e2d0)) (.node 0xa659207 (.leaf 0x532aa03af2e2d0) (.node 0xa664c07 (.leaf 0x532c903972af81) (.leaf 0x5332603972ae31)))))))))) (.node 0xcca2a07 (.node 0xb612607 (.node 0xb168607 (.node 0xae07407 (.node 0xaa4d407 (.node 0xa70d207 (.node 0xa695207 (.node 0xa670607 (.leaf 0x5334503ad672d0) (.leaf 0x5338303bd672d0)) (.node 0xa6a4a07 (.leaf 0x534a903ad67688) (.leaf 0x5352503ad67650))) (.node 0xa8e5407 (.node 0xa724607 (.leaf 0x5386903bd67688) (.leaf 0x5392303bd67650)) (.node 0xa8e9207 (.leaf 0x5472a038f35688) (.leaf 0x54749038f2e688)))) (.node 0xac63407 (.node 0xaa8d207 (.node 0xaa68607 (.leaf 0x5526a038d3d688) (.leaf 0x55343038b3e688)) (.node 0xaaa4607 (.leaf 0x55469038d2f688) (.leaf 0x55523038b37688))) (.node 0xaca3207 (.node 0xac69107 (.leaf 0x5631a03b39d9c2) (.leaf 0x5634883b39d83a)) (.node 0xaca5107 (.leaf 0x5651903b3ab9c2) (.node 0xace1087 (.leaf 0x5652883b3ab83a) (.leaf 0x5670843cf35688)))))) (.node 0xae85087 (.node 0xae24507 (.node 0xae0d107 (.node 0xae0b207 (.leaf 0x5703a03b39df02) (.leaf 0x5705903b3abf02)) (.node 0xae22607 (.leaf 0x5706883cf354c8) (.leaf 0x5711303cf35458))) (.node 0xae49087 (.node 0xae28307 (.leaf 0x5712283b3abe22) (.leaf 0x5714183b39de22)) (.node 0xae60487 (.leaf 0x5724843b3ab13a) (.leaf 0x5730243b3ab1e2)))) (.node 0xb0d9207 (.node 0xb0cd807 (.node 0xaea0287 (.leaf 0x5742843b39d13a) (.leaf 0x5750143b39d1e2)) (.node 0xb0d5407 (.leaf 0x5866c039b1ae31) (.leaf 0x586aa03ab3e2d0))) (.node 0xb0e8a07 (.node 0xb0e4c07 (.leaf 0x586c903b9772d0) (.leaf 0x5872603bb3e2d0)) (.node 0xb0f0607 (.leaf 0x5874503a9772d0) (.node 0xb14d407 (.leaf 0x58783039b1af81) (.leaf 0x58a6a03ab3e650))))))) (.node 0xb4a2a07 (.node 0xb44b807 (.node 0xb258607 (.node 0xb1a4607 (.node 0xb18d207 (.leaf 0x58b4303ab3e688) (.leaf 0x58c6903b977650)) (.node 0xb24cc07 (.leaf 0x58d2303b977688) (.leaf 0x5926603bb3e650))) (.node 0xb294607 (.node 0xb28ca07 (.leaf 0x592c303bb3e688) (.leaf 0x5946503a977650)) (.node 0xb30c607 (.leaf 0x594a303a977688) (.leaf 0x59863039b1adc1)))) (.node 0xb468907 (.node 0xb459107 (.node 0xb453407 (.leaf 0x5a25c03b7885ec) (.leaf 0x5a29a039ec2b0e)) (.node 0xb462c07 (.leaf 0x5a2c883b39857c) (.leaf 0x5a31603b3985ec))) (.node 0xb487807 (.node 0xb470507 (.leaf 0x5a344839ec2a66) (.leaf 0x5a38283b78857c)) (.node 0xb493207 (.leaf 0x5a43c03b788eac) (.node 0xb495107 (.leaf 0x5a49903bc435ec) (.leaf 0x5a4a88397d0a66)))))) (.node 0xb524507 (.node 0xb4e0887 (.node 0xb4b0307 (.node 0xb4a4907 (.leaf 0x5a5150397d0b0e) (.leaf 0x5a52483bc4357c)) (.node 0xb4d1087 (.leaf 0x5a58183b788f54) (.leaf 0x5a68843b21eabc))) (.node 0xb50b207 (.node 0xb507407 (.leaf 0x5a70443b21ebd4) (.leaf 0x5a83a039ec294e)) (.node 0xb50d107 (.leaf 0x5a85903bc43eac) (.node 0xb522607 (.leaf 0x5a86883b21e57c) (.leaf 0x5a91303b21e5ec))))) (.node 0xb585087 (.node 0xb549087 (.node 0xb528307 (.leaf 0x5a92283bc43f54) (.leaf 0x5a941839ec286e)) (.node 0xb560487 (.leaf 0x5aa484397d0366) (.leaf 0x5ab024397d032e))) (.node 0xb606c07 (.node 0xb5a0287 (.leaf 0x5ac2843b398abc) (.leaf 0x5ad0143b398bd4)) (.node 0xb60aa07 (.leaf 0x5b03603b398eac) (.node 0xb60c907 (.leaf 0x5b0550397d094e) (.leaf 0x5b06483b21ef54)))))))) (.node 0xc559207 (.node 0xb8c9087 (.node 0xb708287 (.node 0xb650487 (.node 0xb618307 (.node 0xb614507 (.leaf 0x5b09303b21eeac) (.leaf 0x5b0a28397d086e)) (.node 0xb648887 (.leaf 0x5b0c183b398f54) (.leaf 0x5b24443bc43abc))) (.node 0xb690287 (.node 0xb684887 (.leaf 0x5b28243bc43bd4) (.leaf 0x5b424439ec2366)) (.node 0xb704487 (.leaf 0x5b481439ec232e) (.leaf 0x5b82243b788abc)))) (.node 0xb88b207 (.node 0xb868507 (.node 0xb84b407 (.leaf 0x5b84143b788bd4) (.leaf 0x5c25a03b78d9c2)) (.node 0xb887407 (.leaf 0x5c34283b78d83a) (.leaf 0x5c43a03b78df02))) (.node 0xb8a2607 (.node 0xb88d107 (.leaf 0x5c45903cd3d458) (.leaf 0x5c46883bb8be22)) (.node 0xb8a4507 (.leaf 0x5c51303bb8bf02) (.node 0xb8a8307 (.leaf 0x5c52283cd3d4c8) (.leaf 0x5c54183b78de22)))))) (.node 0xbc22507 (.node 0xba48487 (.node 0xba0a607 (.node 0xb8e0487 (.leaf 0x5c64843bb8b1e2) (.leaf 0x5c70243bb8b13a)) (.node 0xba0c507 (.leaf 0x5d05303bb8b9c2) (.leaf 0x5d06283bb8b83a))) (.node 0xba88287 (.node 0xba84487 (.leaf 0x5d24243cd3d688) (.leaf 0x5d42243b78d13a)) (.node 0xbc0b107 (.leaf 0x5d44143b78d1e2) (.leaf 0x5e05883c7a55c1)))) (.node 0xbe08187 (.node 0xbca0187 (.node 0xbc83087 (.leaf 0x5e11283c99d5c1) (.leaf 0x5e41843c7a5e81)) (.node 0xbe02487 (.leaf 0x5e500c3c7a5e11) (.leaf 0x5f01243c99de81))) (.node 0xc4f0a07 (.node 0xc4d5807 (.leaf 0x5f040c3c99de11) (.leaf 0x626ac03b9ee650)) (.node 0xc54d807 (.leaf 0x6278503b9ee688) (.node 0xc555407 (.leaf 0x62a6c03b9ee2d0) (.leaf 0x62aaa0398eae31))))))) (.node 0xc94d407 (.node 0xc694a07 (.node 0xc595207 (.node 0xc568a07 (.node 0xc564c07 (.leaf 0x62ac903aba72d0) (.leaf 0x62b2603a9ee2d0)) (.node 0xc570607 (.leaf 0x62b450398eaf81) (.leaf 0x62b8303bba72d0))) (.node 0xc654c07 (.node 0xc5a4a07 (.leaf 0x62ca903aba7650) (.leaf 0x62d2503aba7688)) (.node 0xc658a07 (.leaf 0x632a603a9ee650) (.leaf 0x632c503a9ee688)))) (.node 0xc8d5407 (.node 0xc714607 (.node 0xc70ca07 (.leaf 0x634a50398eadc1) (.leaf 0x6386503bba7688)) (.node 0xc8cd807 (.leaf 0x638a303bba7650) (.leaf 0x6466c03995ae31))) (.node 0xc8e4c07 (.node 0xc8d9207 (.leaf 0x646aa03b97e2d0) (.leaf 0x646c903ab372d0)) (.node 0xc8e8a07 (.leaf 0x6472603a97e2d0) (.node 0xc8f0607 (.leaf 0x6474503bb372d0) (.leaf 0x6478303995af81)))))) (.node 0xcc4b807 (.node 0xca4cc07 (.node 0xc98d207 (.node 0xc968607 (.leaf 0x64a6a03b97e650) (.leaf 0x64b4303b97e688)) (.node 0xc9a4607 (.leaf 0x64c6903ab37650) (.leaf 0x64d2303ab37688))) (.node 0xca8ca07 (.node 0xca58607 (.leaf 0x6526603a97e650) (.leaf 0x652c303a97e688)) (.node 0xca94607 (.leaf 0x6546503bb37650) (.node 0xcb0c607 (.leaf 0x654a303bb37688) (.leaf 0x6586303995adc1))))) (.node 0xcc68907 (.node 0xcc59107 (.node 0xcc53407 (.leaf 0x6625c03bcc85ec) (.leaf 0x6629a03bc585ec)) (.node 0xcc62c07 (.leaf 0x662c88397c2a66) (.leaf 0x663160397c2b0e))) (.node 0xcc87807 (.node 0xcc70507 (.leaf 0x6634483bc5857c) (.leaf 0x6638283bcc857c)) (.node 0xcc93207 (.leaf 0x6643c03bcc8eac) (.node 0xcc95107 (.leaf 0x66499039ed0b0e) (.leaf 0x664a883b38357c))))))))) (.node 0xe0d5207 (.node 0xd458907 (.node 0xce0c907 (.node 0xcd22607 (.node 0xcce0887 (.node 0xccb0307 (.node 0xcca4907 (.leaf 0x6651503b3835ec) (.leaf 0x66524839ed0a66)) (.node 0xccd1087 (.leaf 0x6658183bcc8f54) (.leaf 0x6668843b233abc))) (.node 0xcd0b207 (.node 0xcd07407 (.leaf 0x6670443b233bd4) (.leaf 0x6683a03bc58eac)) (.node 0xcd0d107 (.leaf 0x66859039ed094e) (.leaf 0x6686883b23357c)))) (.node 0xcd60487 (.node 0xcd28307 (.node 0xcd24507 (.leaf 0x6691303b2335ec) (.leaf 0x66922839ed086e)) (.node 0xcd49087 (.leaf 0x6694183bc58f54) (.leaf 0x66a4843b383abc))) (.node 0xcda0287 (.node 0xcd85087 (.leaf 0x66b0243b383bd4) (.leaf 0x66c284397c2366)) (.node 0xce06c07 (.leaf 0x66d014397c232e) (.node 0xce0aa07 (.leaf 0x670360397c294e) (.leaf 0x6705503b383eac)))))) (.node 0xcf04487 (.node 0xce48887 (.node 0xce14507 (.node 0xce12607 (.leaf 0x6706483b233f54) (.leaf 0x6709303b233eac)) (.node 0xce18307 (.leaf 0x670a283b383f54) (.leaf 0x670c18397c286e))) (.node 0xce84887 (.node 0xce50487 (.leaf 0x67244439ed0366) (.leaf 0x67282439ed032e)) (.node 0xce90287 (.leaf 0x6742443bc58abc) (.leaf 0x6748143bc58bd4)))) (.node 0xd14cc07 (.node 0xd0d4c07 (.node 0xcf08287 (.leaf 0x6782243bcc8abc) (.leaf 0x6784143bcc8bd4)) (.node 0xd0d8a07 (.leaf 0x686a60389f5688) (.leaf 0x686c50389ee688))) (.node 0xd18ca07 (.node 0xd158607 (.leaf 0x68a660389bd688) (.leaf 0x68ac303897e688)) (.node 0xd194607 (.leaf 0x68c650389af688) (.node 0xd452c07 (.leaf 0x68ca3038977688) (.leaf 0x6a29603bc5d9c2))))))) (.node 0xd88aa07 (.node 0xd514507 (.node 0xd506c07 (.node 0xd494907 (.node 0xd492a07 (.leaf 0x6a2c483bc5d83a) (.leaf 0x6a49503bc6b9c2)) (.node 0xd4d0887 (.leaf 0x6a4a483bc6b83a) (.leaf 0x6a68443c9f5688))) (.node 0xd50c907 (.node 0xd50aa07 (.leaf 0x6a83603bc5df02) (.leaf 0x6a85503bc6bf02)) (.node 0xd512607 (.leaf 0x6a86483c9f54c8) (.leaf 0x6a89303c9f5458)))) (.node 0xd584887 (.node 0xd548887 (.node 0xd518307 (.leaf 0x6a8a283bc6be22) (.leaf 0x6a8c183bc5de22)) (.node 0xd550487 (.leaf 0x6aa4443bc6b13a) (.leaf 0x6aa8243bc6b1e2))) (.node 0xd84ac07 (.node 0xd590287 (.leaf 0x6ac2443bc5d13a) (.leaf 0x6ac8143bc5d1e2)) (.node 0xd858507 (.leaf 0x6c25603bccd9c2) (.node 0xd886c07 (.leaf 0x6c2c283bccd83a) (.leaf 0x6c43603bccdf02)))))) (.node 0xd948487 (.node 0xd898307 (.node 0xd892607 (.node 0xd88c907 (.leaf 0x6c45503c9bd458) (.leaf 0x6c46483bd4be22)) (.node 0xd894507 (.leaf 0x6c49303bd4bf02) (.leaf 0x6c4a283c9bd4c8))) (.node 0xd8d0487 (.node 0xd8c8887 (.leaf 0x6c4c183bccde22) (.leaf 0x6c64443bd4b1e2)) (.node 0xd90a607 (.leaf 0x6c68243bd4b13a) (.node 0xd90c507 (.leaf 0x6c85303bd4b9c2) (.leaf 0x6c86283bd4b83a))))) (.node 0xdc12507 (.node 0xd988287 (.node 0xd984487 (.leaf 0x6ca4243c9bd688) (.leaf 0x6cc2243bccd13a)) (.node 0xdc0a907 (.leaf 0x6cc4143bccd1e2) (.leaf 0x6e05483cce55c1))) (.node 0xdc90187 (.node 0xdc82887 (.leaf 0x6e09283cd1d5c1) (.leaf 0x6e41443cce5e81)) (.node 0xdd02487 (.leaf 0x6e480c3cce5e11) (.node 0xdd08187 (.leaf 0x6e81243cd1de81) (.leaf 0x6e840c3cd1de11)))))))) (.node 0xea84287 (.node 0xe614307 (.node 0xe455107 (.node 0xe24ca07 (.node 0xe14d207 (.node 0xe0e4a07 (.leaf 0x706a9039d67688) (.leaf 0x70725039ba7688)) (.node 0xe164607 (.leaf 0x70a69039d2f688) (.leaf 0x70b23039b37688))) (.node 0xe447807 (.node 0xe254607 (.leaf 0x712650399af688) (.leaf 0x712a3039977688)) (.node 0xe453207 (.leaf 0x7223c03cd67458) (.leaf 0x7229903b771f02)))) (.node 0xe507207 (.node 0xe464907 (.node 0xe462a07 (.leaf 0x722a883baf1e22) (.leaf 0x7231503baf1f02)) (.node 0xe470307 (.leaf 0x7232483b771e22) (.leaf 0x7238183cd674c8))) (.node 0xe545087 (.node 0xe524307 (.leaf 0x7283903b7719c2) (.leaf 0x7292183b77183a)) (.node 0xe560287 (.leaf 0x72a2843baf11e2) (.node 0xe606a07 (.leaf 0x72b0143baf113a) (.leaf 0x7303503baf19c2)))))) (.node 0xe868307 (.node 0xe847407 (.node 0xe650287 (.node 0xe644887 (.leaf 0x730a183baf183a) (.leaf 0x7322443b7711e2)) (.node 0xe704287 (.leaf 0x7328143b77113a) (.leaf 0x7382143cd67688))) (.node 0xe84d107 (.node 0xe84b207 (.leaf 0x7423a03cd2f458) (.leaf 0x7425903b7a9f02)) (.node 0xe862607 (.leaf 0x7426883bb99e22) (.node 0xe864507 (.leaf 0x7431303bb99f02) (.leaf 0x7432283b7a9e22))))) (.node 0xe8e0287 (.node 0xe8a4307 (.node 0xe887207 (.leaf 0x7434183cd2f4c8) (.leaf 0x7443903b7a99c2)) (.node 0xe8c5087 (.leaf 0x7452183b7a983a) (.leaf 0x7462843bb991e2))) (.node 0xea0c307 (.node 0xea06607 (.leaf 0x7470143bb9913a) (.leaf 0x7503303bb999c2)) (.node 0xea44487 (.leaf 0x7506183bb9983a) (.node 0xea48287 (.leaf 0x7522243b7a91e2) (.leaf 0x7524143b7a913a))))))) (.node 0xf106607 (.node 0xf04aa07 (.node 0xec60187 (.node 0xec22307 (.node 0xec07107 (.leaf 0x7542143cd2f688) (.leaf 0x7603883c7ac5c1)) (.node 0xec43087 (.leaf 0x7611183c9ab5c1) (.leaf 0x7621843c7ace81))) (.node 0xee04187 (.node 0xee02287 (.leaf 0x76300c3c7ace11) (.leaf 0x7701143c9abe81)) (.node 0xf046c07 (.leaf 0x77020c3c9abe11) (.leaf 0x7823603c9af458)))) (.node 0xf058307 (.node 0xf052607 (.node 0xf04c907 (.leaf 0x7825503bce9f02) (.leaf 0x7826483bd59e22)) (.node 0xf054507 (.leaf 0x7829303bd59f02) (.leaf 0x782a283bce9e22))) (.node 0xf094307 (.node 0xf086a07 (.leaf 0x782c183c9af4c8) (.leaf 0x7843503bce99c2)) (.node 0xf0c4887 (.leaf 0x784a183bce983a) (.node 0xf0d0287 (.leaf 0x7862443bd591e2) (.leaf 0x7868143bd5913a)))))) (.node 0xf502287 (.node 0xf184287 (.node 0xf144487 (.node 0xf10c307 (.leaf 0x7883303bd599c2) (.leaf 0x7886183bd5983a)) (.node 0xf148287 (.leaf 0x78a2243bce91e2) (.leaf 0x78a4143bce913a))) (.node 0xf412307 (.node 0xf406907 (.leaf 0x78c2143c9af688) (.leaf 0x7a03483ccec5c1)) (.node 0xf442887 (.leaf 0x7a09183cd2b5c1) (.node 0xf450187 (.leaf 0x7a21443ccece81) (.leaf 0x7a280c3ccece11))))) (.node 0xf842487 (.node 0xf806507 (.node 0xf504187 (.leaf 0x7a81143cd2be81) (.leaf 0x7a820c3cd2be11)) (.node 0xf80a307 (.leaf 0x7c03283cd5c5c1) (.leaf 0x7c05183cd635c1))) (.node 0xf882287 (.node 0xf848187 (.leaf 0x7c21243cd5ce81) (.leaf 0x7c240c3cd5ce11)) (.node 0xf884187 (.leaf 0x7c41143cd63e81) (.node 0xfc02187 (.leaf 0x7c420c3cd63e11) (.leaf 0x7e010c3dfac688)))))))))))

def valid (record : Nat × (Nat × Nat)) : Bool :=
  decide (((List.range 8).map (imageOf record.2.2)).Nodup) &&
    representatives[record.2.1]? == some (moveWord record.1 record.2.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000000 in
lemma checked : records.all valid = true := by rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 600000000 in
lemma covered_all : enumerate.all (fun w => (records.find w).1 == w) = true := by rfl

theorem normalized_classification (w : Nat) (small : w < 2^28) (normal : low w 7 = 7)
    (cubic : ∀ v < 8, degree w v = 3) :
    ∃ rep ∈ representatives, ∃ move, ((List.range 8).map (imageOf move)).Nodup ∧ moveWord w move = rep := by
  have member := enumerate_complete w small normal cubic
  let row := records.find w
  have same : row.1 = w := beq_iff_eq.mp (List.all_eq_true.mp covered_all w member)
  have data : valid row = true := EntryTable.find_correct records valid checked w
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at data
  have actual : moveWord row.1 row.2.2 ∈ representatives := List.mem_of_getElem? data.2
  rw [same] at actual
  exact ⟨_, actual, row.2.2, data.1, rfl⟩

end WeightSixteenCubicGraphs

namespace WeightSixteenCubicGraphs

open FiniteSearchMasks Finset

lemma edge_slots : edges = pairs.map (fun (a,b) => (a.val,b.val)) := by rfl

lemma edge_count : edges.length = 28 := by rw [edge_slots, List.length_map, pairs_size]

lemma edges_at (i : Fin 28) :
    edges[i.val]? = some ((pairOf i).1.val,(pairOf i).2.val) := by
  rw [edge_slots, List.getElem?_map, List.getElem?_eq_getElem (by simpa only [pairs_size] using i.isLt)]
  rfl

lemma edgeIndex_comm (a b : Nat) : edgeIndex a b = edgeIndex b a := by
  simp [edgeIndex, min_comm a b, max_comm a b]

lemma pairOf_distinct : ∀ i : Fin 28, (pairOf i).1 ≠ (pairOf i).2 := by decide +kernel

lemma index_pairOf : ∀ i : Fin 28, edgeIndex (pairOf i).1.val (pairOf i).2.val = i.val := by
  decide +kernel

lemma valid_address : ∀ a b : Fin 8, a ≠ b → edgeIndex a.val b.val < 28 := by decide +kernel

lemma endpoints_at_address (a b : Fin 8) (different : a ≠ b) :
    pairOf ⟨edgeIndex a.val b.val, valid_address a b different⟩ = (a,b) ∨
    pairOf ⟨edgeIndex a.val b.val, valid_address a b different⟩ = (b,a) := by
  have bound := valid_address a b different
  have Numeric : ∀ a b : Fin 8, ∀ i : Fin 28, a ≠ b → i.val = edgeIndex a.val b.val →
      pairOf i = (a,b) ∨ pairOf i = (b,a) := by decide +kernel
  exact Numeric a b ⟨_,bound⟩ different rfl

def movePoint (packed : Nat) (a : Fin 8) : Fin 8 :=
  ⟨imageOf packed a.val, Nat.and_lt_two_pow _ (by decide : 7 < 2^3)⟩

noncomputable def movePerm (packed : Nat) (checked : ((List.range 8).map (imageOf packed)).Nodup) :
    Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (movePoint packed) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b same
      apply Fin.ext
      have small_a : a.val < ((List.range 8).map (imageOf packed)).length := by simpa using a.isLt
      have small_b : b.val < ((List.range 8).map (imageOf packed)).length := by simpa using b.isLt
      apply (checked.getElem_inj_iff (hi := small_a) (hj := small_b)).mp
      simpa only [movePoint, List.getElem_map, List.getElem_range] using congrArg Fin.val same, rfl⟩

def movedEdge (e : Equiv.Perm (Fin 8)) (i : Fin 28) : Fin 28 :=
  ⟨edgeIndex (e (pairOf i).1).val (e (pairOf i).2).val,
    valid_address _ _ (fun eq => pairOf_distinct i (e.injective eq))⟩

lemma movedEdge_endpoints (e : Equiv.Perm (Fin 8)) (i : Fin 28) :
    pairOf (movedEdge e i) = (e (pairOf i).1,e (pairOf i).2) ∨
    pairOf (movedEdge e i) = (e (pairOf i).2,e (pairOf i).1) :=
  endpoints_at_address _ _ (fun eq => pairOf_distinct i (e.injective eq))

lemma movedEdge_inverse (e : Equiv.Perm (Fin 8)) (i : Fin 28) :
    movedEdge e.symm (movedEdge e i) = i := by
  apply Fin.ext
  change edgeIndex (e.symm (pairOf (movedEdge e i)).1).val
    (e.symm (pairOf (movedEdge e i)).2).val = i.val
  rcases movedEdge_endpoints e i with one | two
  · simpa only [one, Equiv.symm_apply_apply] using index_pairOf i
  · simpa only [two, Equiv.symm_apply_apply, edgeIndex_comm (pairOf i).2.val (pairOf i).1.val] using index_pairOf i

lemma movedEdge_injective (e : Equiv.Perm (Fin 8)) : Function.Injective (movedEdge e) :=
  Function.LeftInverse.injective (movedEdge_inverse e)

lemma movedEdge_surjective (e : Equiv.Perm (Fin 8)) : Function.Surjective (movedEdge e) := by
  intro i
  exact ⟨movedEdge e.symm i, by simpa only [Equiv.symm_symm] using movedEdge_inverse e.symm i⟩

lemma moveWord_bit (w packed bit : Nat) (checked : ((List.range 8).map (imageOf packed)).Nodup) :
    (moveWord w packed).testBit bit = true ↔
      ∃ j : Fin 28, w.testBit j.val = true ∧ (movedEdge (movePerm packed checked) j).val = bit := by
  rw [moveWord, foldr_or_testBit]
  constructor
  · rintro ⟨z, present, bit_z⟩
    obtain ⟨⟨e,j⟩, selected, rfl⟩ := List.mem_map.mp present
    have written := List.mk_mem_zipIdx_iff_getElem?.mp selected
    have small : j < 28 := by simpa only [edge_count] using (List.getElem?_eq_some_iff.mp written).1
    let addr : Fin 28 := ⟨j,small⟩
    have edgeEq : e = ((pairOf addr).1.val,(pairOf addr).2.val) :=
      Option.some.inj (written.symm.trans (edges_at addr))
    subst e
    cases active : w.testBit j with
    | false => simp [active] at bit_z
    | true =>
      have target : edgeIndex (imageOf packed (pairOf addr).1.val) (imageOf packed (pairOf addr).2.val) = bit := by
        simpa [active, Nat.testBit_two_pow] using bit_z
      exact ⟨addr,active,target⟩
  · rintro ⟨j, active, target⟩
    refine ⟨2^bit, ?_, Nat.testBit_two_pow_self⟩
    apply List.mem_map.mpr
    refine ⟨(((pairOf j).1.val,(pairOf j).2.val),j.val), List.mk_mem_zipIdx_iff_getElem?.mpr (edges_at j),?_⟩
    change (if w.testBit j.val then
      2^edgeIndex (imageOf packed (pairOf j).1.val) (imageOf packed (pairOf j).2.val) else 0) = 2^bit
    exact if_pos active ▸ congrArg (fun n => 2^n) target

theorem encode_after_move (g : Fin 8 → Fin 8 → Bool) (symm : ∀ a b, g a b = g b a)
    (packed : Nat) (checked : ((List.range 8).map (imageOf packed)).Nodup) :
    let e := movePerm packed checked
    moveWord (encode g) packed = encode (fun a b => g (e.symm a) (e.symm b)) := by
  let e := movePerm packed checked
  let changed := fun a b => g (e.symm a) (e.symm b)
  change moveWord (encode g) packed = encode changed
  have agreement (i : Fin 28) :
      (encode changed).testBit (movedEdge e i).val = (encode g).testBit i.val := by
    rw [encode_bit, encode_bit]
    rcases movedEdge_endpoints e i with one | two
    · simp only [changed, one, Equiv.symm_apply_apply]
    · simpa only [changed, two, Equiv.symm_apply_apply] using symm (pairOf i).2 (pairOf i).1
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  rw [moveWord_bit _ packed bit checked]
  by_cases small : bit < 28
  · let address : Fin 28 := ⟨bit,small⟩
    obtain ⟨j, placed⟩ := movedEdge_surjective e address
    have reaches : (movedEdge e j).val = bit := congrArg Fin.val placed
    rw [← reaches, agreement]
    constructor
    · rintro ⟨i, active, target⟩
      have same := movedEdge_injective e (Fin.ext target)
      exact same ▸ active
    · intro active
      exact ⟨j,active,rfl⟩
  · simp only [encode_off changed bit (Nat.le_of_not_gt small), Bool.false_eq_true, iff_false]
    rintro ⟨j,_,same⟩
    exact small (same ▸ (movedEdge e j).isLt)

theorem cubic_representative (g : Fin 8 → Fin 8 → Bool)
    (symmetric : ∀ x y, g x y = g y x) (loopfree : ∀ x, g x x = false)
    (degreeThree : ∀ x, (Finset.univ.filter fun y => g x y = true).card = 3) :
    ∃ relabel : Equiv.Perm (Fin 8),
      encode (fun x y => g (relabel x) (relabel y)) ∈ representatives := by
  let neighbors : Finset (Fin 8) := Finset.univ.filter fun x => g 0 x = true
  have three : neighbors.card = 3 := degreeThree 0
  have missing : 0 ∉ neighbors := by simp [neighbors,loopfree]
  obtain ⟨base,fixed,normal⟩ := WeightSixteenCubicGeometry.normalize_first_neighbors neighbors three missing
  let h : Fin 8 → Fin 8 → Bool := fun a b => g (base a) (base b)
  have hSymm (a b : Fin 8) : h a b = h b a := symmetric _ _
  have hLoop (a : Fin 8) : h a a = false := loopfree _
  have hRow (j : Fin 8) : h 0 j = true ↔ j = 1 ∨ j = 2 ∨ j = 3 := by
    simpa only [neighbors, h, fixed, Finset.mem_filter, Finset.mem_univ, true_and] using normal j
  have hDegree (a : Fin 8) : (Finset.univ.filter fun b => h a b = true).card = 3 := by
    refine (show (Finset.univ.filter fun b => h a b = true).card =
        (Finset.univ.filter fun b => g (base a) b = true).card from ?_).trans (degreeThree (base a))
    apply Finset.card_bij (fun b _ => base b)
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro b _ c _ eq
      exact base.injective eq
    · intro b hb
      refine ⟨base.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,base.apply_symm_apply b⟩
      simpa only [h, Equiv.apply_symm_apply] using (Finset.mem_filter.mp hb).2
  have degrees (j : Nat) (below : j < 8) : degree (encode h) j = 3 := by
    let i : Fin 8 := ⟨j,below⟩
    change degree (encode h) i.val = 3
    rw [degree_encode h hSymm hLoop, hDegree]
  obtain ⟨rep, member, packed, picked, target⟩ :=
    normalized_classification (encode h) (encode_bound h) (first_row_encoding h hRow) degrees
  let undo := (movePerm packed picked).symm
  have agree : moveWord (encode h) packed = encode (fun a b => h (undo a) (undo b)) :=
    encode_after_move h hSymm packed picked
  refine ⟨undo.trans base,?_⟩
  change encode (fun a b => h (undo a) (undo b)) ∈ representatives
  rwa [← agree, target]

end WeightSixteenCubicGraphs

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro G symm loop degree
  exact WeightSixteenCubicGraphs.cubic_representative G symm loop degree
