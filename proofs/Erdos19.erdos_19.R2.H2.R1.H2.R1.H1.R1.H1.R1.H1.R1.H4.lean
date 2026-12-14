import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1


/-!
Step H4 of reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1: a complete linear space on 10 points
with maximum line size at most 6 and either at least two 4-point lines or a line of size 5 or 6
has a proper colouring of its intersecting lines with 10 colours.

Proof by exhaustive Braun-tree certificates verified by the Lean kernel (`decide +kernel`), reusing
the catalog/colouring machinery (`E19Catalog`, `E19Mask`, `E19Cert`, `E19B`) from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, PR #1617) and accepted steps
of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.
-/

-- Credit: @zarnab222-dev (catalog/colouring machinery, from PR #1617)


open Finset

namespace E19Catalog

/-- A state admits its large supports and all pairs compatible with them. -/
def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

/-- Following one transition per large support reaches a relabeling of the entire family. -/
theorem reaches_large_family {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n)))
    (large : ∀ B ∈ J, 3 ≤ B.card)
    (linear : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = J.image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨i, hi⟩ := initial
    exact ⟨i, Equiv.refl _, by simpa using hi⟩
  | @insert B J hBJ ih =>
    have sub : J ⊆ insert B J := Finset.subset_insert _ _
    obtain ⟨i,e,hi⟩ := ih (fun U hU => large U (sub hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      exact linear B (Finset.mem_insert_self ..) V (sub hV) (fun h => hBJ (h ▸ hV))
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- Certified coverage and proper colorings of the catalog states imply a proper coloring
of all intersecting supports in every linear family of supports of size at least two. -/
theorem color_of_catalog {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (initial : ∃ i, states i = ∅)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let J := H.filter (fun A => 3 ≤ A.card)
  obtain ⟨i,e,hi⟩ := reaches_large_family states initial step J
    (fun B hB => (Finset.mem_filter.mp hB).2)
    (fun A hA B hB => linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog

open Finset
namespace E19Mask

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j,hj,e⟩ => (Fin.ext e : j = i) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem encode_lt {n : ℕ} (A : Finset (Fin n)) : encode A < 2^n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode,testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_decode {n mask : ℕ} (lt : mask < 2^n) : encode (decode n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  by_cases hj : j < n
  · constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hb
      exact ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))
    rw [h]
    simp only [Bool.false_eq_true,iff_false,not_exists]
    rintro i ⟨hi,he⟩
    have := i.isLt
    omega

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,testBit_encode_nat,testBit_encode_nat,testBit_encode_nat]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,(mem_inter.mp hi).1,e⟩,⟨i,(mem_inter.mp hi).2,e⟩⟩
  · rintro ⟨⟨i,hi,e⟩,⟨k,hk,f⟩⟩
    have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i,mem_inter.mpr ⟨hi,eq ▸ hk⟩,e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_encode_nat,mem_image]
  have h := congrArg Finset.card eq
  simpa only [count,List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero,encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq,encode_eq_zero,nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter,encode_nonzero_iff]

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i,j} = 2^i.val ||| 2^j.val := by
  simp [encode,fold_insert,hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2^i.val ||| 2^j.val := by
  constructor
  · intro h
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo|hi
    · exact ⟨i,j,lo,encode_pair i j hn⟩
    · exact ⟨j,i,hi,(encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i,j,lo,e⟩
    have eq : A = {i,j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq,card_pair lo.ne]

theorem power_of_two_iff {n : ℕ} (A : Finset (Fin n)) :
    (encode A).isPowerOfTwo ↔ A.card = 1 := by
  constructor
  · rintro ⟨k,hk⟩
    rw [← count_encode,hk,count,Nat.bitIndices_two_pow]
    rfl
  · intro h
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    exact ⟨i.val,by simp [encode]⟩

theorem two_le_iff {n : ℕ} (A : Finset (Fin n)) :
    2 ≤ A.card ↔ (encode A &&& (encode A - 1)) ≠ 0 := by
  by_cases hz : encode A = 0
  · have he := (encode_eq_zero A).mp hz
    simp [he,encode]
  · rw [ne_eq,Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz,power_of_two_iff]
    have ha : A.card ≠ 0 := fun h => hz ((encode_eq_zero A).mpr (card_eq_zero.mp h))
    omega

theorem two_le_inter_iff {n : ℕ} (A B : Finset (Fin n)) :
    2 ≤ (A ∩ B).card ↔
      ((encode A &&& encode B) &&& ((encode A &&& encode B) - 1)) ≠ 0 := by
  rw [two_le_iff,encode_inter]

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode,fold_map,permute,decode_encode]
  apply fold_congr
  intro i hi
  simp [hp]

theorem equiv_of_range_image {n : ℕ} (pos : ℕ → ℕ)
    (h : (range n).image pos = range n) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos i.val = (e i).val := by
  have bound (i : Fin n) : pos i.val < n := mem_range.mp
    (h ▸ mem_image_of_mem pos (mem_range.mpr i.isLt) : pos i.val ∈ range n)
  let f (i : Fin n) : Fin n := ⟨pos i.val,bound i⟩
  have surj : Function.Surjective f := by
    intro j
    have hj : j.val ∈ (range n).image pos := h.symm ▸ mem_range.mpr j.isLt
    obtain ⟨i,hi,eq⟩ := mem_image.mp hj
    exact ⟨⟨i,mem_range.mp hi⟩,Fin.ext eq⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩,fun _ => rfl⟩

end E19Mask

open Finset
namespace E19Mask

def permuteFast (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k+1 =>
    let lower := permuteFast k pos m
    if m.testBit k then lower ||| (1 <<< pos k) else lower

private theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
    (permuteFast n pos m).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ pos i = j := by
  induction n with
  | zero => simp [permuteFast]
  | succ k ih =>
    rw [permuteFast]
    by_cases h : m.testBit k = true
    · simp only [if_pos h,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
        Nat.testBit_two_pow,decide_eq_true_eq,ih]
      constructor
      · rintro (⟨i,hi,h1,h2⟩|hk)
        · exact ⟨i,by omega,h1,h2⟩
        · exact ⟨k,by omega,h,hk⟩
      · rintro ⟨i,hi,h1,h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact Or.inl ⟨i,hi,h1,h2⟩
        · exact Or.inr h2
    · rw [if_neg h,ih]
      constructor
      · rintro ⟨i,hi,h1,h2⟩
        exact ⟨i,by omega,h1,h2⟩
      · rintro ⟨i,hi,h1,h2⟩
        have ne : i ≠ k := fun eq => h (eq ▸ h1)
        exact ⟨i,by omega,h1,h2⟩

theorem permuteFast_eq (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) :
    permuteFast n pos m = permute n pos m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have bits (A : Finset (Fin n)) :
      (A.fold (fun a b : ℕ => a ||| b) 0 (fun i : Fin n => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
      simp
  rw [testFast,permute,bits]
  constructor
  · rintro ⟨i,hi,h1,h2⟩
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩
  · rintro ⟨i,hi,h2⟩
    exact ⟨i.val,i.isLt,(mem_filter.mp hi).2,h2⟩

def clear (m : ℕ) : ℕ := m &&& (m-1)

theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count,clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count,clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m-1) := by
        change 2*m-1 = 2*(m-1)+1
        omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by
        simp only [clear,pred,Nat.land_bit,Bool.false_and]
      simpa only [eq,count,Nat.bitIndices_bit_false,List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by
        change 2*m+1-1 = 2*m
        omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by
        simp only [clear,pred,Nat.land_bit,Bool.true_and,Nat.and_self]
      rw [eq]
      simp only [count,Nat.bitIndices_bit_true,Nat.bitIndices_bit_false,List.length_cons,
        List.length_map,Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty,List.map_nil,List.sum_nil] using s.symm
  · rintro rfl
    simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← count_zero_iff,count_clear]
  omega

theorem clear_twice_test (m : ℕ) : (clear (clear m) != 0) = decide (3 ≤ count m) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,decide_eq_true_eq,ne_eq,← count_zero_iff,count_clear,count_clear]
  omega

end E19Mask

namespace E19Cert

structure Row where
  blocks : List Nat
  groups : List (List Nat)
  extensions : List (Nat × Nat × Nat)
deriving Inhabited

def state (n : ℕ) (row : Row) : Finset (Finset (Fin n)) :=
  row.blocks.toFinset.image (E19Mask.decode n)

def bounded (n : ℕ) (row : Row) : Bool := row.blocks.all (· < 2^n)

def pos (w i : ℕ) : ℕ := (w >>> (4*i)) % 16

def permOK (n w : ℕ) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => E19Mask.count (b &&& u) ≤ 1)

def candidates (n : ℕ) (row : Row) : List Nat :=
  (List.range (2^n)).filter (fun b => 3 ≤ E19Mask.count b && fits row.blocks b)

def entryOK (n : ℕ) (rows : Array Row) (row : Row) (t : Nat × Nat × Nat) : Bool :=
  let (b,j,w) := t
  match rows[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permute n (pos w))
    permOK n w && mapped.all dst.blocks.contains && dst.blocks.all mapped.contains

def transitionsOK (n : ℕ) (rows : Array Row) (row : Row) : Bool :=
  row.extensions.map Prod.fst == candidates n row && row.extensions.all (entryOK n rows row)

end E19Cert

open Finset

namespace E19Cert

def colorOK (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := 2^i ||| 2^j
      !(fits row.blocks pair) || assigned pair)

theorem row_colored {n : ℕ} (hn : 0 < n) (row : Row) (hb : bounded n row = true)
    (hc : colorOK n row = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, E19Catalog.eligible (state n row) A →
      E19Catalog.eligible (state n row) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨size,clean⟩,blocks⟩,pairs⟩ := hc
  have bound : ∀ u ∈ row.blocks, u < 2^n := by
    simpa only [bounded,List.all_eq_true,decide_eq_true_eq] using hb
  have covered (A : Finset (Fin n)) (hA : E19Catalog.eligible (state n row) A) :
      ∃ g ∈ row.groups, E19Mask.encode A ∈ g := by
    have casted : (row.groups.any fun g => g.contains (E19Mask.encode A)) = true := by
      rcases hA with big | ⟨hpair,linear⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp big
        have inList := List.mem_toFinset.mp hu
        rw [E19Mask.encode_decode (bound u inList)]
        exact blocks u inList
      · obtain ⟨i,j,lt,eq⟩ := (E19Mask.pair_mask_iff A).mp hpair
        have fit : fits row.blocks (E19Mask.encode A) = true := by
          simp only [fits,List.all_eq_true,decide_eq_true_eq]
          intro u hu
          have member : E19Mask.decode n u ∈ state n row :=
            mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have cap := linear _ member
          rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cap
          exact cap
        have checked := pairs j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr lt)
        rw [← eq,fit] at checked
        simpa using checked
    simpa only [List.any_eq_true,List.contains_iff_mem] using casted
  let atColor (A : Finset (Fin n)) (i : Fin n) :=
    ∃ h : i.val < row.groups.length, E19Mask.encode A ∈ row.groups[i.val]'h
  have colorExists (A) (hA : E19Catalog.eligible (state n row) A) : ∃ i, atColor A i := by
    obtain ⟨g,hg,ha⟩ := covered A hA
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨j,hj.trans_le size⟩,hj,eq ▸ ha⟩
  let c (A : Finset (Fin n)) : Fin n :=
    if h : E19Catalog.eligible (state n row) A then (colorExists A h).choose else ⟨0,hn⟩
  have assigned (A) (h : E19Catalog.eligible (state n row) A) : atColor A (c A) := by
    simpa only [c,dif_pos h] using (colorExists A h).choose_spec
  refine ⟨c,?_⟩
  intro A B a b ne meet eq
  obtain ⟨ha,haMem⟩ := assigned A a
  have bh : atColor B (c A) := eq ▸ assigned B b
  obtain ⟨_,hbMem⟩ := bh
  have pair := clean _ (List.getElem_mem ha) _ haMem _ hbMem
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at pair
  exact pair.elim (fun h => ne (E19Mask.encode_injective h)) ((E19Mask.inter_nonzero_iff A B).mpr meet)

end E19Cert

open Finset
namespace E19Cert

private theorem witness_equiv {n w : ℕ} (ok : permOK n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  simp only [permOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
  let f (i : Fin n) : Fin n := ⟨pos w i.val,(ok _ i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq : pos w i.val = pos w j.val := congrArg Fin.val he
    exact Fin.ext (((ok _ i.isLt).2 _ j.isLt).resolve_right (fun h => h eq))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), fun _ => rfl⟩

private theorem row_step {n : ℕ} (rows : Array Row) (i : Fin rows.size)
    (hb : bounded n rows[i] = true) (ok : transitionsOK n rows rows[i] = true)
    (B : Finset (Fin n)) (large : 3 ≤ B.card)
    (linear : ∀ U ∈ state n rows[i], (B ∩ U).card ≤ 1) :
    ∃ (j : Fin rows.size) (e : Fin n ≃ Fin n),
      state n rows[j] = (insert B (state n rows[i])).image (Finset.map e.toEmbedding) := by
  classical
  let row := rows[i]
  have boundedB (u) (hu : u ∈ row.blocks) : u < 2^n := by
    exact of_decide_eq_true (List.all_eq_true.mp hb u hu)
  have fitsB : fits row.blocks (E19Mask.encode B) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    have member : E19Mask.decode n u ∈ state n row :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have cards := linear _ member
    rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (boundedB u hu)] at cards
    exact decide_eq_true cards
  have cand : E19Mask.encode B ∈ candidates n row := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (E19Mask.encode_lt B),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa only [E19Mask.count_encode] using large),fitsB⟩⟩
  obtain ⟨entries,valid⟩ := Bool.and_eq_true_iff.mp ok
  change (row.extensions.map Prod.fst == candidates n row) = true at entries
  rw [← beq_iff_eq.mp entries] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  change entryOK n rows row (E19Mask.encode B,j,w) = true at check
  dsimp only [entryOK] at check
  split at check
  · contradiction
  · rename_i dst hd
    obtain ⟨hj,hdst⟩ := Array.getElem?_eq_some_iff.mp hd
    let idx : Fin rows.size := ⟨j,hj⟩
    have di : rows[idx] = dst := hdst
    obtain ⟨a,backward⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨pw,forward⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨e,hpos⟩ := witness_equiv pw
    refine ⟨idx,e,?_⟩
    rw [di]
    have decoder (u : ℕ) (hu : u ∈ E19Mask.encode B :: row.blocks) :
        E19Mask.decode n (E19Mask.permute n (pos w) u) = (E19Mask.decode n u).map e.toEmbedding := by
      have hlt : u < 2^n := (List.mem_cons.mp hu).elim
        (fun h => h ▸ E19Mask.encode_lt B) (boundedB u)
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode hlt] at eq
      rw [← eq,E19Mask.decode_encode]
    have seteq : insert B (state n row) =
        (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) := by
      simp [state,E19Mask.decode_encode]
    change state n dst = (insert B (state n row)).image (Finset.map e.toEmbedding)
    rw [seteq]
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      have hm' := List.contains_iff_mem.mp (List.all_eq_true.mp backward m (List.mem_toFinset.mp hm))
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm'
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := List.contains_iff_mem.mp
        (List.all_eq_true.mp forward _ (List.mem_map_of_mem hu'))
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

end E19Cert

namespace E19Cert

def quickFits (blocks : List ℕ) (b : ℕ) : Bool :=
  blocks.all (fun u => E19Mask.clear (b &&& u) == 0)

def quickCandidates (n : ℕ) (row : Row) : List ℕ :=
  (List.range (1 <<< n)).filter (fun b =>
    E19Mask.clear (E19Mask.clear b) != 0 && quickFits row.blocks b)

def quickEntry (n : ℕ) (blocks : Array (List ℕ)) (row : Row) (t : ℕ × ℕ × ℕ) : Bool :=
  let (b,j,w) := t
  match blocks[j]? with
  | none => false
  | some dst =>
    let mapped := (b :: row.blocks).map (E19Mask.permuteFast n (pos w))
    permOK n w && mapped.all dst.contains && dst.all mapped.contains

def quickColor (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := (1 <<< i) ||| (1 <<< j)
      !(quickFits row.blocks pair) || assigned pair)

def quick (n : ℕ) (blocks : Array (List ℕ)) (row : Row) : Bool :=
  let bound := row.blocks.all (· < (1 <<< n))
  let transitions := row.extensions.map Prod.fst == quickCandidates n row &&
    row.extensions.all (quickEntry n blocks row)
  (bound && transitions) && quickColor n row

private theorem quickFits_eq (blocks : List ℕ) (b : ℕ) : quickFits blocks b = fits blocks b := by
  simp only [quickFits,fits,E19Mask.clear_zero_test]

private theorem quickCandidates_eq (n : ℕ) (row : Row) : quickCandidates n row = candidates n row := by
  simp only [quickCandidates,candidates,Nat.shiftLeft_eq,one_mul,E19Mask.clear_twice_test,quickFits_eq]

private theorem quickEntry_eq (n : ℕ) (rows : Array Row) (row : Row) (t : ℕ × ℕ × ℕ) :
    quickEntry n (rows.map Row.blocks) row t = entryOK n rows row t := by
  rcases t with ⟨b,j,w⟩
  have perm : E19Mask.permuteFast n (pos w) = E19Mask.permute n (pos w) :=
    funext (E19Mask.permuteFast_eq n (pos w))
  simp only [quickEntry,entryOK,Array.getElem?_map]
  cases h : rows[j]? <;> simp only [Option.map_none,Option.map_some,perm]

private theorem quickColor_eq (n : ℕ) (row : Row) : quickColor n row = colorOK n row := by
  simp only [quickColor,colorOK,quickFits_eq,Nat.shiftLeft_eq,one_mul]

theorem quick_eq (n : ℕ) (rows : Array Row) (blocks : Array (List ℕ)) (row : Row)
    (h : blocks = rows.map Row.blocks) :
    quick n blocks row = ((bounded n row && transitionsOK n rows row) && colorOK n row) := by
  subst blocks
  have agree : quickEntry n (rows.map Row.blocks) row = entryOK n rows row :=
    funext (quickEntry_eq n rows row)
  simp only [quick,bounded,transitionsOK,quickCandidates_eq,agree,quickColor_eq,Nat.shiftLeft_eq,one_mul]

end E19Cert

namespace E19Catalog

/-- Adding lines of size `3..M` one at a time to a reached family of at least two lines. -/
theorem reaches_from {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 2 ≤ (states i).card → 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (F0 : Finset (Finset (Fin n))) (h2 : 2 ≤ F0.card)
    (base : ∃ (i : ι) (e : Fin n ≃ Fin n), states i = F0.image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n))) (disj : ∀ B ∈ J, B ∉ F0)
    (large : ∀ B ∈ J, 3 ≤ B.card) (small : ∀ B ∈ J, B.card ≤ M)
    (linear : ∀ A ∈ F0 ∪ J, ∀ B ∈ F0 ∪ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = (F0 ∪ J).image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using base
  | @insert B J hBJ ih =>
    have sub : F0 ∪ J ⊆ F0 ∪ insert B J :=
      Finset.union_subset_union (subset_refl _) (Finset.subset_insert _ _)
    obtain ⟨i,e,hi⟩ := ih (fun U hU => disj U (Finset.mem_insert_of_mem hU))
      (fun U hU => large U (Finset.mem_insert_of_mem hU))
      (fun U hU => small U (Finset.mem_insert_of_mem hU))
      (fun U hU V hV => linear U (sub hU) V (sub hV))
    have memB : B ∈ F0 ∪ insert B J := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have card2 : 2 ≤ (states i).card := by
      rw [hi, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      exact h2.trans (Finset.card_le_card Finset.subset_union_left)
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have smallB : (B.map e.toEmbedding).card ≤ M := by
      simpa using small B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      refine linear B memB V (sub hV) ?_
      intro hBV
      rw [← hBV] at hV
      rcases Finset.mem_union.mp hV with h|h
      · exact disj B (Finset.mem_insert_self _ _) h
      · exact hBJ h
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) card2 sizeB smallB fits
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.union_insert]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/-- From the start transition of a line `b0` and one transition from a one-line state. -/
theorem reaches_two {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (K L1 H1 : ℕ)
    (start : ∀ B : Finset (Fin n), B.card = K → ∃ (j : ι) (e : Fin n ≃ Fin n),
      states j = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding))
    (step1 : ∀ (i : ι) (B : Finset (Fin n)), (states i).card ≤ 1 → L1 ≤ B.card → B.card ≤ H1 →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (b0 b1 : Finset (Fin n)) (h0 : b0.card = K) (l1 : L1 ≤ b1.card) (u1 : b1.card ≤ H1)
    (lin : (b1 ∩ b0).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = ({b0, b1} : Finset _).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨i,e,hi⟩ := start b0 h0
  have card1 : (states i).card ≤ 1 := by
    rw [hi, Finset.image_singleton, Finset.card_singleton]
  have fits : ∀ U ∈ states i, (b1.map e.toEmbedding ∩ U).card ≤ 1 := by
    intro U hU
    rw [hi, Finset.image_singleton, Finset.mem_singleton] at hU
    rw [hU, ← Finset.map_inter, Finset.card_map]
    exact lin
  obtain ⟨j,g,hj⟩ := step1 i (b1.map e.toEmbedding) card1 (by simpa using l1) (by simpa using u1) fits
  refine ⟨j, e.trans g, ?_⟩
  rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.pair_comm]
  simp only [Function.comp_def, Finset.map_map]
  rfl

/-- A reached relabeling of all large lines, with coloured states, colours the family. -/
theorem color_of_reached {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (reached : ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = (H.filter (fun A => 3 ≤ A.card)).image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨i,e,hi⟩ := reached
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)

end E19Catalog


namespace E19Mask

theorem count_mono {a b : ℕ} (h : ∀ j, a.testBit j = true → b.testBit j = true) :
    count a ≤ count b := by
  have ha := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := a))
  have hb := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := b))
  rw [count, count, ← ha, ← hb]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, Nat.mem_bitIndices] at hj ⊢
  exact h j hj

end E19Mask

namespace E19B

open E19Cert

/-- Certificate rows stored in a Braun tree, so that row `k` is found in logarithmic time. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Row → Tree → Tree

def Tree.get : Tree → ℕ → Option Row
  | .leaf, _ => none
  | .node l v r, k =>
    if k == 0 then some v else if k % 2 == 1 then l.get (k / 2) else r.get (k / 2 - 1)

def Tree.all (p : Row → Bool) : Tree → Bool
  | .leaf => true
  | .node l v r => l.all p && p v && r.all p

theorem Tree.all_get {p : Row → Bool} :
    ∀ {T : Tree} {k : ℕ} {r : Row}, T.all p = true → T.get k = some r → p r = true
  | .leaf, _, _, _, h => by simp [Tree.get] at h
  | .node l v r', k, r, ha, h => by
    simp only [Tree.all, Bool.and_eq_true] at ha
    simp only [Tree.get] at h
    split at h
    · cases h; exact ha.1.2
    · split at h
      · exact Tree.all_get ha.1.1 h
      · exact Tree.all_get ha.2 h

theorem Tree.all_node_of {p : Row → Bool} {l r : Tree} {v : Row} (hl : l.all p = true)
    (hv : p v = true) (hr : r.all p = true) : (Tree.node l v r).all p = true := by
  simp [Tree.all, hl, hv, hr]

/-- All masks below `2^i` (with `cur` on top) whose lines fit the blocks, by pruned search. -/
def gen (blocks : List ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | i+1, cur =>
    gen blocks i cur ++
      (if quickFits blocks (cur ||| (1 <<< i)) then gen blocks i (cur ||| (1 <<< i)) else [])

def clearN : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => clearN k (E19Mask.clear m)

/-- `lo ≤ |b| ≤ hi` for `1 ≤ lo`, by clearing low bits. -/
def isIn (lo hi b : ℕ) : Bool := clearN (lo-1) b != 0 && clearN hi b == 0

/-- Candidate lines of a row: sizes `L1..H1` from a one-line row, sizes `3..M` otherwise. -/
def cands (n L1 H1 M : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => if blocks.length ≤ 1 then isIn L1 H1 b else isIn 3 M b)

def bits (L : List ℕ) : ℕ := L.foldr (fun m acc => acc ||| (1 <<< m)) 0

def permFull (n w : ℕ) : Bool :=
  E19Mask.permuteFast n (pos w) ((1 <<< n) - 1) == (1 <<< n) - 1

def entryQ (n : ℕ) (T : Tree) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match T.get t.2.1 with
  | none => false
  | some dst =>
    permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

def rowQ (n L1 H1 M : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == cands n L1 H1 M row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

def startQ (n K : ℕ) (T : Tree) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (entryQ n T [])

theorem count_clearN (k m : ℕ) : E19Mask.count (clearN k m) = E19Mask.count m - k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [clearN, ih, E19Mask.count_clear]
    omega

theorem clearN_zero (k m : ℕ) : (clearN k m == 0) = decide (E19Mask.count m ≤ k) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem isIn_iff {lo hi b : ℕ} (hlo : 1 ≤ lo) :
    isIn lo hi b = true ↔ lo ≤ E19Mask.count b ∧ E19Mask.count b ≤ hi := by
  rw [isIn, clearN_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    ← E19Mask.count_zero_iff, count_clearN]
  omega

theorem testBit_bits (L : List ℕ) (m : ℕ) : (bits L).testBit m = true ↔ m ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons a L ih =>
    simp only [bits, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

theorem witness_full {n w : ℕ} (ok : permFull n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  have eq : E19Mask.permuteFast n (pos w) (2^n - 1) = 2^n - 1 := by
    simpa [permFull, Nat.shiftLeft_eq] using ok
  have key (j : ℕ) : (∃ i < n, pos w i = j) ↔ j < n := by
    have h := E19Mask.testFast n (pos w) (2^n-1) j
    rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    rw [h]
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨i,hi,by rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hi,he⟩
    · rintro ⟨i,hi,_,he⟩
      exact ⟨i,hi,he⟩
  have bound (i : Fin n) : pos w i.val < n := (key _).mp ⟨i, i.isLt, rfl⟩
  let f (i : Fin n) : Fin n := ⟨pos w i.val, bound i⟩
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,he⟩ := (key j.val).mpr j.isLt
    exact ⟨⟨i,hi⟩, Fin.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj, surj⟩, fun _ => rfl⟩

theorem quickFits_mono {blocks : List ℕ} {a b : ℕ} (hb : quickFits blocks b = true)
    (h : ∀ j, a.testBit j = true → b.testBit j = true) : quickFits blocks a = true := by
  rw [quickFits_eq] at hb ⊢
  simp only [fits, List.all_eq_true, decide_eq_true_eq] at hb ⊢
  intro u hu
  refine le_trans (E19Mask.count_mono ?_) (hb u hu)
  intro j hj
  rw [Nat.testBit_and, Bool.and_eq_true] at hj ⊢
  exact ⟨h j hj.1, hj.2⟩

theorem mem_gen (blocks : List ℕ) (i : ℕ) : ∀ (cur m : ℕ), (∀ j < i, cur.testBit j = false) →
    m < 2^i → quickFits blocks (cur ||| m) = true → cur ||| m ∈ gen blocks i cur := by
  induction i with
  | zero =>
    intro cur m _ hm _
    have : m = 0 := by simpa using hm
    subst this
    simp [gen]
  | succ i ih =>
    intro cur m hc hm hf
    have hr : m % 2^i < 2^i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have high (j : ℕ) (hj : i < j) : m.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hj))
    simp only [gen, List.mem_append]
    by_cases hbit : m.testBit i = true
    · right
      have eq : cur ||| m = (cur ||| 1 <<< i) ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h, h.ne']
        · simp [hbit]
        · simp [Nat.lt_asymm h, h.ne, high j h]
      have hf' : quickFits blocks (cur ||| 1 <<< i) = true := by
        refine quickFits_mono hf ?_
        intro j hj
        rw [eq, Nat.testBit_or, hj, Bool.true_or]
      rw [if_pos hf', eq]
      refine ih _ _ ?_ hr (eq ▸ hf)
      intro j hj
      simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, hc j (by omega)]
      simp [hj.ne']
    · left
      have eq : cur ||| m = cur ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow]
        rcases lt_trichotomy j i with h|rfl|h
        · simp [h]
        · simp [hbit]
        · simp [Nat.lt_asymm h, high j h]
      rw [eq]
      exact ih _ _ (fun j hj => hc j (by omega)) hr (eq ▸ hf)

theorem mem_gen_zero {blocks : List ℕ} {n m : ℕ} (hm : m < 2^n) (hf : quickFits blocks m = true) :
    m ∈ gen blocks n 0 := by
  have h := mem_gen blocks n 0 m (fun j _ => Nat.zero_testBit j) hm (by rwa [Nat.zero_or])
  rwa [Nat.zero_or] at h

/-- The rows stored in the tree. -/
def InTree (T : Tree) := {r : Row // ∃ k, T.get k = some r}

theorem entry_sound {n : ℕ} {T : Tree} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryQ n T blocks (b,j,w) = true) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n), state n d.val =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryQ at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw,heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,hpos⟩ := witness_full pw
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      rw [← testBit_bits, ← testBit_bits, beq_iff_eq.mp heq]
    refine ⟨⟨dst,j,hd⟩,e,?_⟩
    have decoder (u : ℕ) (hu : u ∈ b :: blocks) :
        E19Mask.decode n (E19Mask.permuteFast n (pos w) u) =
          (E19Mask.decode n u).map e.toEmbedding := by
      have eq := E19Mask.encode_map (E19Mask.decode n u) e (pos w) hpos
      rw [E19Mask.encode_decode (hb u hu)] at eq
      rw [E19Mask.permuteFast_eq, ← eq, E19Mask.decode_encode]
    change dst.blocks.toFinset.image (E19Mask.decode n) = _
    ext A
    constructor
    · rintro hA
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((same m).mp (List.mem_toFinset.mp hm))
      exact mem_image.mpr ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr hu),(decoder u hu).symm⟩
    · intro hA
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := (same _).mpr (List.mem_map_of_mem hu')
      exact mem_image.mpr ⟨_,List.mem_toFinset.mpr member,decoder u hu'⟩

theorem fits_of_linear {n : ℕ} {blocks : List ℕ} (bound : ∀ u ∈ blocks, u < 2^n)
    (B : Finset (Fin n))
    (linear : ∀ U ∈ (blocks.toFinset.image (E19Mask.decode n)), (B ∩ U).card ≤ 1) :
    quickFits blocks (E19Mask.encode B) = true := by
  rw [quickFits_eq]
  apply List.all_eq_true.mpr
  intro u hu
  have cards := linear _ (mem_image_of_mem _ (List.mem_toFinset.mpr hu))
  rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cards
  exact decide_eq_true cards


theorem state_card {n : ℕ} {row : Row} (nd : row.blocks.Nodup)
    (bound : ∀ u ∈ row.blocks, u < 2^n) : (state n row).card = row.blocks.length := by
  rw [state, Finset.card_image_of_injOn, List.toFinset_card_of_nodup nd]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
  rw [← E19Mask.encode_decode (bound a ha), ← E19Mask.encode_decode (bound b hb)]
  exact congrArg E19Mask.encode h

theorem tree_step {n L1 H1 M : ℕ} {T : Tree} (hL1 : 1 ≤ L1)
    (hall : T.all (rowQ n L1 H1 M T) = true) (i : InTree T) (B : Finset (Fin n))
    (sel : if (state n i.val).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys,valid⟩,_⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have card := state_card (of_decide_eq_true nd) bound
  have fitsB := fits_of_linear bound B linear
  have cand : E19Mask.encode B ∈ cands n L1 H1 M row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) fitsB, ?_⟩
    show (if row.blocks.length ≤ 1 then isIn L1 H1 (E19Mask.encode B)
      else isIn 3 M (E19Mask.encode B)) = true
    change (if (state n row).card ≤ 1 then L1 ≤ B.card ∧ B.card ≤ H1
      else 3 ≤ B.card ∧ B.card ≤ M) at sel
    rw [card] at sel
    split_ifs at sel ⊢
    · rw [isIn_iff hL1, E19Mask.count_encode]; exact sel
    · rw [isIn_iff (by norm_num), E19Mask.count_encode]; exact sel
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [state, E19Mask.decode_encode]

theorem tree_start {n K : ℕ} {T : Tree} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startQ n K T ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨keys,valid⟩ := Bool.and_eq_true_iff.mp h
  have cand : E19Mask.encode B ∈ (gen [] n 0).filter (isIn K K) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) (by simp [quickFits]), ?_⟩
    rw [isIn_iff hK, E19Mask.count_encode, hB]
    exact ⟨le_refl K, le_refl K⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  have hb' : ∀ u ∈ [E19Mask.encode B], u < 2^n := fun u hu =>
    (List.mem_singleton.mp hu) ▸ E19Mask.encode_lt B
  obtain ⟨d,e,hd⟩ := entry_sound hb' check
  refine ⟨d,e,?_⟩
  rw [hd]
  congr 1
  simp [E19Mask.decode_encode]

/-- Colouring from a checked bounded catalog. The family has a line `A0` of size `K`; its other
large lines have size at most `M`; either it has no other large line, or it has one, `A1`, of
size `L1..H1` (the first line added after `A0`). -/
theorem solve2 {n K L1 H1 M : ℕ} (hn : 0 < n) (hK : 3 ≤ K) (hL1 : 3 ≤ L1) (T : Tree)
    (ext : List (ℕ × ℕ × ℕ))
    (hall : T.all (rowQ n L1 H1 M T) = true) (hstart : startQ n K T ext = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin n)) (hA0 : A0 ∈ H) (cA0 : A0.card = K)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ M)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ L1 ≤ A1.card ∧ A1.card ≤ H1) ∨
      (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have start := fun B hB => tree_start (T := T) (by omega) hstart B hB
  have colored : ∀ i : InTree T, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
    intro ⟨row,k,hk⟩
    have q := Tree.all_get hall hk
    simp only [rowQ, Bool.and_eq_true] at q
    obtain ⟨⟨⟨_,hb⟩,_⟩,hc⟩ := q
    refine row_colored hn row ?_ (quickColor_eq n row ▸ hc)
    simpa [bounded, Nat.shiftLeft_eq] using hb
  apply E19Catalog.color_of_reached (fun i : InTree T => state n i.val) colored H size linear
  have mem0 : A0 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA0, by omega⟩
  rcases first with ⟨A1, hA1, ne, l1, u1⟩ | none
  · have mem1 : A1 ∈ H.filter (fun A => 3 ≤ A.card) := Finset.mem_filter.mpr ⟨hA1, by omega⟩
    have two := E19Catalog.reaches_two (fun i : InTree T => state n i.val) K L1 H1 start
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_pos c]; exact ⟨l,u⟩) f)
      A0 A1 cA0 l1 u1 (linear A1 hA1 A0 hA0 ne)
    let R := ((H.filter (fun A => 3 ≤ A.card)).erase A0).erase A1
    have eq : ({A0, A1} : Finset (Finset (Fin n))) ∪ R = H.filter (fun A => 3 ≤ A.card) := by
      ext A
      simp only [R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ((rfl|rfl)|⟨_,_,h⟩)
        · exact mem0
        · exact mem1
        · exact h
      · intro h
        by_cases h0 : A = A0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : A = A1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨h1, h0, h⟩
    rw [← eq]
    refine E19Catalog.reaches_from (fun i : InTree T => state n i.val) M
      (fun i B c l u f => tree_step (by omega) hall i B (by rw [if_neg (by omega)]; exact ⟨l,u⟩) f)
      {A0, A1} (Finset.card_pair ne.symm).ge two R ?_ ?_ ?_ ?_
    · intro B hB
      simp only [R, Finset.mem_erase] at hB
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h|h)
      · exact hB.2.1 h
      · exact hB.1 h
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact hB.2.2.2
    · intro B hB
      simp only [R, Finset.mem_erase, Finset.mem_filter] at hB
      exact rest B hB.2.2.1 hB.2.1 hB.2.2.2
    · rw [eq]
      intro A hA B hB
      exact linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
  · have eq : H.filter (fun A => 3 ≤ A.card) = {A0} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hA, h3⟩
        by_contra h
        have := none A hA h
        omega
      · rintro rfl
        exact ⟨hA0, by omega⟩
    rw [eq]
    exact start A0 cA0

/- Packed certificate rows: a row is one natural number (see the generator notes). -/

def takeN (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, y => y % (1 <<< w) :: takeN w k (y >>> w)

def pairsOf (n : ℕ) (blocks : List ℕ) : List ℕ :=
  (List.range n).flatMap fun j => ((List.range j).filter fun i =>
    quickFits blocks ((1 <<< i) ||| (1 <<< j))).map fun i => (1 <<< i) ||| (1 <<< j)

def addAt (a : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, g :: gs => (a :: g) :: gs
  | k+1, g :: gs => g :: addAt a k gs

def assign : List ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | [], _, gs => gs
  | a :: as, x, gs => assign as (x >>> 4) (addAt a (x % 16) gs)

def digitSum : ℕ → ℕ → ℕ
  | _, 0 => 0
  | w, k+1 => w % 16 + digitSum (w >>> 4) k

def fullW (n w : ℕ) : ℕ := w ||| ((n * (n-1) / 2 - digitSum w (n-1)) <<< (4*(n-1)))

def exts (n jb : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k+1, y => (y % (1 <<< n), (y >>> n) % (1 <<< jb),
      fullW n ((y >>> (n+jb)) % (1 <<< (4*(n-1))))) :: exts n jb k (y >>> (5*n + jb - 4))

def unpackAux (n jb nb ne y : ℕ) : Row :=
  ⟨takeN n nb y,
    assign (takeN n nb y ++ pairsOf n (takeN n nb y)) ((y >>> (n*nb)) >>> (ne*(5*n+jb-4)))
      (List.replicate n []),
    exts n jb ne (y >>> (n*nb))⟩

def unpack (n jb x : ℕ) : Row := unpackAux n jb (x % 32) ((x >>> 5) % 256) (x >>> 13)

end E19B

private abbrev e10k6N := E19B.Tree.node

private abbrev e10k6Z := E19B.Tree.leaf

private abbrev e10k6U := E19B.unpack 10 5

set_option maxRecDepth 100000 in
private def e10k6TL : E19B.Tree :=
 (e10k6N (e10k6N (e10k6N (e10k6N e10k6Z
 (e10k6U 0x1c1599c551589004d10c84261cd50842f10b439aa1085d21867354210b943ec0cc0a816064) e10k6Z)
 (e10k6U 0x4b43a3ab3a32828a282091991084c3b21890320a987643102641330ec82640c81a61d904c09902ac3b21890310a5876431026212b0ec82640c41961d904c09882c2bb21890308a85764310261130aec82640c21a15d904c09842c3ab21890304a87564310260930eac82640c11a1d5904c09822c3b2a1890302a87654310260530eca82640c09a1d9504c09812fe00e026283) (e10k6N e10k6Z
 (e10k6U 0x82b3b11aa88329219087e04709212826005) e10k6Z))
 (e10k6U 0x31abac23239299421239990c308084c3b10821aa0b9876532104c1530eca6402982661d88050d503cc3b2918826069876523014c0b30eca6420880d61d88410d485a43b29908250a4876532014a12b0ec40286a41d21d948c41283243b29180a50548765321042070aec42086a22e11d94c841245423b29900a489857620143510f08eca4620921a11d948c05242c23b29908208387562104350970e8ca6420912a1d194c805224c3ab100a1a847874652310488d0e8ca460291161d194c841021c3b290821a82b87645321048550ec8a640290a61d948050d413c3b2291882426876452301484b0ec8a6420808e1d950c840e09c3b2a1908180b876542310300ff80384c2) (e10k6N (e10k6N e10k6Z
 (e10k6U 0x8cac0a8ac82ac82666442130ac862059826619504c833033c2b218816509786541320ca0d0eac8620592261d9504c832437e02504a0e0260c5) e10k6Z)
 (e10k6U 0xe2acc86aac488ac28e646042130eca6421182521d94c842284c23b2990844898746532108893f80580d00e084) (e10k6N e10k6Z
 (e10k6U 0x102a22898190b2a19087e02488c1504a0e026007) e10k6Z)))
 (e10k6U 0x33ac2b23a29b123ac1923c30190884c3b298811a09987651302340b30eca2064680d21d94c408c84a43b289811905487651032320708eca6204622611d944c08c42c23b28819188387465310230930e8ca260461161d19440c8c21c3b2298811829876451302304b0ec8a2064608e1d950c408c0cc3b2a098118158765410323027f801c242) (e10k6N (e10k6N (e10k6N e10k6Z
 (e10k6U 0x30aa2b21a10b3122a9819087e0260540c80e005) e10k6Z)
 (e10k6U 0x674556744513345138372206210987653210841330e86042af81e61d94c841d034c3b2990836059875631206c0690eca64210425a1d0c0855e83a43b2990839064876532106a0a90eac6240d40e11d94c842044c33a1810abc87847653210710d08eca6420d21611d58c481a41c3a3299084049876430215788f0e8ca6420e11a1d194c841a22c3a2b1890344387645312060470eca86420c0561d950c841603fe0160342e3) (e10k6N e10k6Z
 (e10k6U 0x1580c14d985945510c884261d90c483b01ac3b218907503847653210e107f8118230520d02a066) e10k6Z))
 (e10k6U 0x4e8ce6ca6a4884a6a86421f803e002) (e10k6N (e10k6N e10k6Z
 (e10k6U 0x1b22b29a2b21ab2191100884bab218816a09976541320d40d0eac86205a4261d9504c834837e04609412826085) e10k6Z)
 (e10k6U 0x32ba2a09a1a89bb29a11310804c3a29900da09987542310b40d30eca6421580da1d14c806c84b43aa11885906487653210aa070ce8a6403622619d508c42c43423b2990854838746532109887f80981502a144) (e10k6N e10k6Z
 (e10k6U 0x2b0b2ab02b0a1199087e08510c2484a0e026007) e10k6Z))))

set_option maxRecDepth 100000 in
private def e10k6TR : E19B.Tree :=
 (e10k6N (e10k6N (e10k6N (e10k6N e10k6Z
 (e10k6U 0xc8aea082820cc904c4ea6642130ca80643781e61d90c842d034c3a31900da05984763021b406f0ca80643741d61d90c842c832c3a31900d905584763021b2070eca80643721e15d90c842c4342ba31900d885854763021b1070e8ca6043410e1d914c806812c3b2a19085016876543210880ff809815032204) e10k6Z)
 (e10k6U 0x232b92a33a19319231990ab88804c3aa1890360a9875431026c1330ea82640d81a61d504c09b02b43aa1890350a6875431026a12d0ea82640d419a1d504c09a82c33aa1890348a86754310269130cea82640d21a19d504c09a42c3b2a1890344a87654310268930eca82640d11a1d9504c09a22fe016026203) (e10k6N e10k6Z
 (e10k6U 0xc60e426c0ce4c28a8642130ea84261c80da1d5084c3881c33aa10987083874653210d887f80981484c0d02a086) e10k6Z))
 (e10k6U 0x158a094ddd218c9159d4090c44261d9450c1504cc3b2a0982a05987654310540650eca2860a424a1d9504c1482943b2a1882903827651430511304eca8260a21609d950c41441c39328a182849872654130508b0e4ca8620a10e1d89450c1414c3b12a09828258762543105047f803c1e2) (e10k6N (e10k6N e10k6Z
 (e10k6U 0x2b3b129ab98090ab2219084c3b211886605986742130cc06b0ec846219415619d084c3281c2bb211886485856742130c9070e8ca6241810e1d914c843012fe0260540c82c105) e10k6Z)
 (e10k6U 0x4567745606455104713323210987643201a41330ec84621481a61d90c482701ac3b21900d109587642310a20cb0ec86241340e15d90c806844c2bb21188508685764312099070eac8640341261d5908c4282343ab218904c438764532109047f80580d02a1a4) (e10k6N e10k6Z
 (e10k6U 0x1031819330b0aa219087e0430921504a0e026007) e10k6Z)))
 (e10k6U 0xe4acce6a2ac848266284864201f801e002) (e10k6N (e10k6N (e10k6N e10k6Z
 (e10k6U 0x382b338a92b18190a2219084c3aa18816209987541320c40cd0ea862058425a1d504c83083433aa18816089867541320c10d0eca8620581261d9504c830237e01504a0e026105) e10k6Z)
 (e10k6U 0x329ba83b0232bb20a21991084c3b129883e119876523107c1290ec4a620f44521d948c41e84c23b129883c9184765231079130e8c4a620f1461d1948c41e24fc81d00e103) (e10k6N e10k6Z
 (e10k6U 0x322933b2aa2a2119900884c3b299087a03487653210ea07f82184508c1482a046) e10k6Z))
 (e10k6U 0xb08e8e2c6cea4ac8c8a2466402130eca4620b81a61d948c05702a43b291882d064876523015a0b08eca4620b21a11d948c05642c3a3291882c46874652301588b0ec8a4620b09a1d9148c05612fe00e016143) (e10k6N (e10k6N e10k6Z
 (e10k6U 0xca4ea2c8e2848cc86a6420130eca6421a8165e194c483501a43b299086905478653120d20708eca6241920e1d194c843222fe046094130320c5) e10k6Z)
 (e10k6U 0xad0e2a4ce48808e82ac6642130eca6421682661d588c42d02cc2bb10985a03487653210b21290eac46216415215d884c2c81c23b299085889847562310b10b08aec4261620e1d19484c2821c3b2291885025876543210a033f80981502c184) (e10k6N e10k6Z
 (e10k6U 0x2332b22b22aa18091087e1062144309212826007) e10k6Z))))

set_option maxRecDepth 100000 in
private def e10k6T : E19B.Tree :=
  e10k6N e10k6TL (e10k6U 0x56782567815678356784432101342009876532102c1f30eca6420483a61d94c804906cc3b299080e0c987653021241730eca6240382a61d94c408704cc3b2819092079876513201c0d30eca2604381661d9440c8701a43b29908150f487653210221c90eca6402443521d94c840686243b29810910b4876531201a1490eca6204342521d940c84883a43b289900d064876513021a0a90eca2064340e11d94c840a47c23b29908108e847653201211b08eca6420323211d94c084845c23b298900c8a847653102191308eca0642421e11d944c80643423b289810c8584765103219070e8ca6420513e1d194c84082743a329900904d87465321018990e8ca6042412e1d194c48062543a3298810c49874650321208f0e8ca2640311a1d1944c08622c3a3288190c43876453210285f0ec8a642040ba1d914c804816c3b2299080c2c87645302120570ec8a624030aa1d914c408614c3b2281909027876451320184d0ec8a260430961d91440c8611c3b2a1908141f876543210203d0eca8640240761d950c84060e43b2a1810901b87654312018350eca8620430661d9500c8480bc3b2a09900c16876541302182b0eca82064304e1d950c840407c3b2a1908040e876543201081b0eca86042102e1d9500c84203fe08e1) e10k6TR

set_option maxRecDepth 100000 in
private def e10k6start : List (ℕ × ℕ × ℕ) := [(63,0,215026792020),(95,0,215168349780),(111,0,215176214100),(119,0,215176644180),(123,0,215176667220),(125,0,215176668420),(126,0,215176668480),(159,0,217181615700),(175,0,217189480020),(183,0,217189910100),(187,0,217189933140),(189,0,217189934340),(190,0,217189934400),(207,0,217299580500),(215,0,217300010580),(219,0,217300033620),(221,0,217300034820),(222,0,217300034880),(231,0,217305908820),(235,0,217305931860),(237,0,217305933060),(238,0,217305933120),(243,0,217306239060),(245,0,217306240260),(246,0,217306240320),(249,0,217306255620),(250,0,217306255680),(252,0,217306256400),(287,0,245367338580),(303,0,245375202900),(311,0,245375632980),(315,0,245375656020),(317,0,245375657220),(318,0,245375657280),(335,0,245485303380),(343,0,245485733460),(347,0,245485756500),(349,0,245485757700),(350,0,245485757760),(359,0,245491631700),(363,0,245491654740),(365,0,245491655940),(366,0,245491656000),(371,0,245491961940),(373,0,245491963140),(374,0,245491963200),(377,0,245491978500),(378,0,245491978560),(380,0,245491979280),(399,0,246995252820),(407,0,246995682900),(411,0,246995705940),(413,0,246995707140),(414,0,246995707200),(423,0,247001581140),(427,0,247001604180),(429,0,247001605380),(430,0,247001605440),(435,0,247001911380),(437,0,247001912580),(438,0,247001912640),(441,0,247001927940),(442,0,247001928000),(444,0,247001928720),(455,0,247080224340),(459,0,247080247380),(461,0,247080248580),(462,0,247080248640),(467,0,247080554580),(469,0,247080555780),(470,0,247080555840),(473,0,247080571140),(474,0,247080571200),(476,0,247080571920),(483,0,247084486740),(485,0,247084487940),(486,0,247084488000),(489,0,247084503300),(490,0,247084503360),(492,0,247084504080),(497,0,247084687620),(498,0,247084687680),(500,0,247084688400),(504,0,247084696080),(543,0,631914395220),(559,0,631922259540),(567,0,631922689620),(571,0,631922712660),(573,0,631922713860),(574,0,631922713920),(591,0,632032360020),(599,0,632032790100),(603,0,632032813140),(605,0,632032814340),(606,0,632032814400),(615,0,632038688340),(619,0,632038711380),(621,0,632038712580),(622,0,632038712640),(627,0,632039018580),(629,0,632039019780),(630,0,632039019840),(633,0,632039035140),(634,0,632039035200),(636,0,632039035920),(655,0,633542309460),(663,0,633542739540),(667,0,633542762580),(669,0,633542763780),(670,0,633542763840),(679,0,633548637780),(683,0,633548660820),(685,0,633548662020),(686,0,633548662080),(691,0,633548968020),(693,0,633548969220),(694,0,633548969280),(697,0,633548984580),(698,0,633548984640),(700,0,633548985360),(711,0,633627280980),(715,0,633627304020),(717,0,633627305220),(718,0,633627305280),(723,0,633627611220),(725,0,633627612420),(726,0,633627612480),(729,0,633627627780),(730,0,633627627840),(732,0,633627628560),(739,0,633631543380),(741,0,633631544580),(742,0,633631544640),(745,0,633631559940),(746,0,633631560000),(748,0,633631560720),(753,0,633631744260),(754,0,633631744320),(756,0,633631745040),(760,0,633631752720),(783,0,653674968660),(791,0,653675398740),(795,0,653675421780),(797,0,653675422980),(798,0,653675423040),(807,0,653681296980),(811,0,653681320020),(813,0,653681321220),(814,0,653681321280),(819,0,653681627220),(821,0,653681628420),(822,0,653681628480),(825,0,653681643780),(826,0,653681643840),(828,0,653681644560),(839,0,653759940180),(843,0,653759963220),(845,0,653759964420),(846,0,653759964480),(851,0,653760270420),(853,0,653760271620),(854,0,653760271680),(857,0,653760286980),(858,0,653760287040),(860,0,653760287760),(867,0,653764202580),(869,0,653764203780),(870,0,653764203840),(873,0,653764219140),(874,0,653764219200),(876,0,653764219920),(881,0,653764403460),(882,0,653764403520),(884,0,653764404240),(888,0,653764411920),(903,0,654766573140),(907,0,654766596180),(909,0,654766597380),(910,0,654766597440),(915,0,654766903380),(917,0,654766904580),(918,0,654766904640),(921,0,654766919940),(922,0,654766920000),(924,0,654766920720),(931,0,654770835540),(933,0,654770836740),(934,0,654770836800),(937,0,654770852100),(938,0,654770852160),(940,0,654770852880),(945,0,654771036420),(946,0,654771036480),(948,0,654771037200),(952,0,654771044880),(963,0,654818021460),(965,0,654818022660),(966,0,654818022720),(969,0,654818038020),(970,0,654818038080),(972,0,654818038800),(977,0,654818222340),(978,0,654818222400),(980,0,654818223120),(984,0,654818230800),(993,0,654820188420),(994,0,654820188480),(996,0,654820189200),(1000,0,654820196880),(1008,0,654820258320)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e10k6T : e10k6T.all (E19B.rowQ 10 3 6 6 e10k6T) = true := by
  have he10k6TL : e10k6TL.all (E19B.rowQ 10 3 6 6 e10k6T) = true := by decide +kernel
  have he10k6TR : e10k6TR.all (E19B.rowQ 10 3 6 6 e10k6T) = true := by decide +kernel
  have he10k6T : e10k6T.all (E19B.rowQ 10 3 6 6 e10k6T) = true := by
    unfold e10k6T
    exact E19B.Tree.all_node_of he10k6TL (by decide +kernel) he10k6TR
  exact he10k6T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e10k6start : E19B.startQ 10 6 e10k6T e10k6start = true := by
  decide +kernel


private abbrev e10k5N := E19B.Tree.node

private abbrev e10k5Z := E19B.Tree.leaf

private abbrev e10k5U := E19B.unpack 10 9

set_option maxRecDepth 100000 in
private def e10k5TLLLLL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x14589940584d1090c0c944261d9040ca2301ac33a1900c4d098576423108990df0418891222a0941c04a068) e10k5Z)
 (e10k5U 0x994c55945c40d94910c084261cd508418d10cc3a9a10832a119875432106a406d0ea86420d340e15d890c416a48c3a1b29082d4618756342105f8a3e42685108c0d01a0e6) e10k5Z)
 (e10k5U 0xca284a084ec88ac8266a6402130e4a86207c88661d490c04f308cc3aa11881fe0a9875432103f406d0e4a86207c485a1d490c04f288b43aa11881fd0a6875432103f2070cea864207d20e1cd895040e228f885c0c40b01a145) (e10k5N e10k5Z
 (e10k5U 0x6034136214132554032109846532108148330ca864210880de1950c8420e81f60a61841484c0d02a067) e10k5Z))
 (e10k5U 0x15067704560762553464123321098375421025485304ec86204990661cd5084095114c3932188126219876532102440ad06ea84204a509609d90c4092a0b439aa1081292258726431024a4290eca64204841618dd5084094614293b2188124c1867354210251450ae4c86204928611d94c8409042c39b12a081085187632541021063cc0d80b016224) (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x53610524403521321098763421090c07f04308a214489182488c1904a02a) e10k5Z)
 (e10k5U 0x1508d9c9558499114c0d04841e61504c81c70344b2a09813920568754132070a0cb0ec84602e2415e15908c05c222fc08c12829062160160a7) e10k5Z)
 (e10k5U 0x151885d9591d149498cd0c80442615d0c8414708c4bb21188292068976423105140ab0ec84620a141961d908c413a82c3ab2190827c517865423104f04bf02304a098190160e6) (e10k5N e10k5Z
 (e10k5U 0xa2c0a04a6a2888466421290c6a4030a245e1194c84214257c1092124308a1e046047) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLLLLR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x652530615544021332109865324108fc0b30ea842612080d61d90c4823e81fc10c22849118288941484c069) e10k5Z)
 (e10k5U 0x191159509008550cd4c8044261d90c841bf01b4239a900b285186745321065055f0438891122304a066) e10k5Z)
 (e10k5U 0xca690ec286e8a0a6c46c48a40220eac8620509484e19d5084c127094c3b21908232117654132084a41b0eca48620938325e18d04811904bcb418a102320576981324046406aed0428607441559e048d00e881bac3120981d0896587132403a106f0ac8462074145a15cc5080e822c3b2a19081d0318675341203a0530cea842606b04e1d9490c40d606fc08c1282504c245) (e10k5N e10k5Z
 (e10k5U 0x64ee0c6caa26ac28a806442130ea82640fa81a25d504c09f502b43aa18813b5096975413028220b0cea86240ed22a59d504c8208437c10c224488981a0460c7) e10k5Z))
 (e10k5U 0x28b9223a89b239bb1a8b299010a04c339a10817e0a9867342012fc132d0e648205f81a5a1cc9004bf02ac339a10817d0a5867342012fa12ad0e648205f4195a1cc9004be82c2bb19208174868576324012e90b0eac684205d12a1d58d0804ba24fc04c0a816026185) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x507266515246233453410210876542013784232eca68240ef829e55904c81dd034bb291a00bb20578564132074a0cd0ea48602eb41619d490c05d242fc08c1242a092160460e7) e10k5Z)
 (e10k5U 0x615377531602137246454302109856431025b42330ca68240b682a5cd0409957503cc32992082e6069856234015cc0b30ca86420ae80de1590c4096c88bc329a0902d90a8734102655d20ef0ca64820b9419e1588d0057282bc32a19082b9038734102655c10f0cea84620b721a195c90c056e42c2bb219082b4838765432104e00ff0130290981a052226) (e10k5N e10k5Z
 (e10k5U 0x261526503524454031231098563241087c0d30ce846031580de194d08061e84ac3b219084550385764321088907f04308a118288941904a0a8) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLLLL : E19B.Tree :=
  e10k5N e10k5TLLLLL (e10k5U 0xeb04cc8ae64c6a8ce86a62448220130e4ca6202388a61c994c044710cc3b1298808e1298762530111c2330eca46202382a61d948c044704a4393298808d2248726530111a4290ec4a6202344921d894c044688a43b2918808d0a48765230111a1308e4ca6202328a11c994c044650c23b1298808c928476253011192308eca46202322a11d948c044644f883c00e243) e10k5TLLLLR

set_option maxRecDepth 100000 in
private def e10k5TLLLRL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x40135231132605432109746532108f483d8284661061484c0d02a028) e10k5Z)
 (e10k5U 0x831a3088012192a19084c3a98a10376188764325106c871d2294688460b01a046) e10k5Z)
 (e10k5U 0x91b2832918080aa2219084c3b0a18121e1297864103243c18b0ec28604874495e19040c90e867825a0d40c80e085) (e10k5N e10k5Z
 (e10k5U 0x42e4c6a60a64a88ca860422130e82064b0981e61d508c41f9034bc2a11883e60589764312082406cf0a86420f742561d90c481da81c2bb2190840c898576432107790af0ac86240f010e1d950c841c603fc10c2284909818854147) e10k5Z))
 (e10k5U 0x5041841027670842621375435632109876432102cc230ca40862e5883e5d9450c80ad074b2a099039560d98754321028c192c8a2604e5582e615d0c480a3054c3b2190813a099465103272ac0f2b0e826405181a5e1908c409d02cbb42109813a035876432102ca232ca40862e5843e1d9450c80ac87432a099039550d68754321028a190c8a2604e5542da15d0c480a2852c3b21908139098465103272aa0ecb0e82640514195e1908c409c82abb421098139038465103272510f0aec826404521a15d904c808042c2b3a091810083864513027250970eac862404512a1d590c4808024c32ba1098100438654132072505b0eca86420450b21d950c8408014c33aa1188100258654032171d01f0eca864203703a1d950c8406006c3ab218900c00b8576413201800ff01302a064524) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x2b211aa3132210a02809990843b2a109838e1287953214074406cf0a84260e640e15d9084c1ce41fc08c128250621301a087) e10k5Z)
 (e10k5U 0x5d5910854d50551d41880cc84259d040c955503cb3a90a18286069875324105440b2f0a46280a880e19d040c955483c33a90a18285066875324105420acf0a46280a840e15d8c85014a41c3ab11a08294458765432104d00ff01182906815032166) (e10k5N e10k5Z
 (e10k5U 0x645135621451400324321087654321086c31f0228460a2250641480e028) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLLLRR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x24a0a8aaa6668428042130ca802472080dda15040ca4081fc10c2284890c290921504a049) e10k5Z)
 (e10k5U 0x2ba908b2a9b30a921a019081bc321288351093876452106a20ae70c48a20d42460dd950841a842bc1b12a08350518736524106a093f043889114230460c6) e10k5Z)
 (e10k5U 0x328098aab2881b211219084c39a289025a249873542104b4450ec84a620870ca1d91484c10e16730a31c20a816085) (e10k5N e10k5Z
 (e10k5U 0x193430800b8a1329aa2190844b2a190841a119865341208341330ac628410681625584c9020d01ac3b210983ed115867321407da070aec48620fb226159c8d041f642fc0861242a0941c04c107) e10k5Z))
 (e10k5U 0xa2850842aece2a8cc6408a60642130ec864206084661d90c840d304cbc3211881a60597684213034c06b0ec864206044561d90c840d284abc3211881a50557684213034a070aec8264064216159d048c0c841c3ab2189019049865742130320870eca86420640a619d508c40c812fc04c0a81901c1c5) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x2b3931298ba91a0b22990084bab21180be2119576243017c4132eca42860fb81a59d50c481d701c3ab21180be1118576243017c2130eca42860fb41a19d50c481d681fc0491182a0941c04a107) e10k5Z)
 (e10k5U 0x5260776013606334455143221087654102367c232eca86240c982a6194d08058304bcb2a09903260689653240160c0ad0ea82640be41961d908c415c82c33aa18902f88a85764321057113f02304a08619058126) (e10k5N e10k5Z
 (e10k5U 0x1c5558d4c0c95910c4808422558410ca3703cc32a190844e069875432018d40b12ae680431a80d619d0c0861e81c2bb1a100c3c858765432108600ff0430861242a092188540e8) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLLLR : E19B.Tree :=
  e10k5N e10k5TLLLRL (e10k5U 0x8237654761432576432653504201109856421301b42530ca48620368326194410c86b03cc3290a180ba069875314021a40b30ae260843480de159084c06c893c32921880d90c7865104321aa0ef0ca428602e419a1d4c50086882b42b898210d1038756421301b1250eca48620362321d94410c86a43c3b290a180b8868675314021a10b0cae260843420e1d584c1086221c3b298a010c4258765432101580ff00a8150322a4) e10k5TLLLRR

set_option maxRecDepth 100000 in
private def e10k5TLLL : E19B.Tree :=
  e10k5N e10k5TLLLL (e10k5U 0x2a343a43ab43a32b028a1a82091991084c3b120980520a9876241030a41330ec428601481a61d88500c2902ac3b120980510a5876241030a212b0ec428601441961d88500c2882c2bb120980508a8576241030a1130aec428601421a15d88500c2842c3ab120980504a8756241030a0930eac428601411a1d588500c2822c3b2920980502a8765241030a0530eca428601409a1d948500c2812fc00e026283) e10k5TLLLR

set_option maxRecDepth 100000 in
private def e10k5TLLRLL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x1c04d1899118c955004c8426194410ca3d03cc32a1908472069856432018e40b30ec860431d80d619cd00862881c2bb21810c50838765432108680ff04308a11828894190520e8) e10k5Z)
 (e10k5U 0x2e48ce42c8460a026a864212aec86420d3a0a55d90c8419940cc3a9a10836a1185764321069b050aec86420cc605a1d4d0841b488c2a3b19082e0c18756342106b0a3b4168230460d01a106) e10k5Z)
 (e10k5U 0x8ce48ca300aca80ec66a28644212ac86204e8584e59d5084c109094c3aa19081d61196541320742c1b2eca48620848325e14d0480eb04cc3a90a181d6059785123403ac070ac86204e8544e19d5084c10889343aa19081d51186541320742a1b0eca48620844319e14d0480ea84b43a90a181d5056785123403aa070aec482606e22615d84c900dc41c3ab211881b8518756314203708b0cea842606704e1d9490c40ce06fc04a0941c04c2c5) (e10k5N e10k5Z
 (e10k5U 0x188551901551990d4cc08484261d508c41eb034bc292180bb2056875340217ca150cea48602ee2165d9508c4202237c10c22849092160460a7) e10k5Z))
 (e10k5U 0x6ca8e2e86ca2eac8824a6644021306ea84205590a609d90c40a120cc39aa108156229872643102844330eca642054815a0dd50840aaa12c13b2188141416873542102aa44b0e4c86205048521d94c840a882c39b12a081105187632541022063cc1c80b016184) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x398a932329abab1a10118a084c33a1188392069687423017240b2aec84602e32165d5908c41c6237c10c228490a216016087) e10k5Z)
 (e10k5U 0xec08a8ace4eac028a8666244212eca486209e8326194d04094f04cb4298a1029e068765243104f218f0ca68204a7425da14c50814e83433a98a102948687653410252893f01302a05412826106) (e10k5N e10k5Z
 (e10k5U 0x1ab312ab22a0a18209910833c2a19084310985764321086913f04308a124260621500e048) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLLRLR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0xaecc6a024868246a042130ae842611f80da1d490c423e82fc1062244c10c2a09218854049) e10k5Z)
 (e10k5U 0x468651547560426343523201108675103296f40f30ec86420db81a61d90c8419b02bb4c218903360357683412063a12acf068240c540dd6190c4818e48b2c3a18903148368573421063892f0ac68420c511619d50c8418e18c3b2a1908314258765432105200ff04308a118290541a6) e10k5Z)
 (e10k5U 0xac084a80a082a24666428130eca26409682625d94c4092d03760a518a16026045) (e10k5N e10k5Z
 (e10k5U 0x1188c485840c951410c842618d508421310cc329a10842a115876243107ea2308e6ca420fd28615d8d08420e48f909110c3a0860d01a0a7) e10k5Z))
 (e10k5U 0xc48eaea4c828ca6a84e0c620642130c6240a86582e61d4d0480bb054c3a9a0811920998753241033c0d30ea840626280de18c48150ca85b43a9a0901750a68753410232212d0ea6482067419a1d5080c4c481c3b18902a1948b8675341202e9150cea682046422619d4c9040ce43433aa1018988838756423103308d0eac862406110e1d950c840b405fc02c0641602a245) (e10k5N (e10k5N e10k5Z
 (e10k5U 0xeac82cae0a8c4a6266840420f0ca86204fa845e158904c1f3053c2b18a103ba069765234017ac0ab0ec84026f844619d490c05e242fc0861242a0921c0460c7) e10k5Z)
 (e10k5U 0xea80cce2c8ac8a4a84666024210eca84260c3849e1950480d8708c3b29218830a0c76851402360c12cf0a20864c18195e18410c966833ac30a011acc898756243105e899f02304a0861504a106) (e10k5N e10k5Z
 (e10k5U 0x392b1a9082a21a809084bb2a1908466038765432108c207f0238489142488c1904a048) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLLRL : E19B.Tree :=
  e10k5N e10k5TLLRLL (e10k5U 0x4c2bb2030a9b0289a2191a11084c3b28a018a60a98765143014c1330eca82062981a61d9504c05302943b28a018a50a28765143014a1250eca820629418a1d9504c05282c13b28a018a48a8276514301491304eca82062921a09d9504c05242fc02e066183) e10k5TLLRLR

set_option maxRecDepth 100000 in
private def e10k5TLLRRL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x1aa30992a228229099087c08c124460a8248621500e009) e10k5Z)
 (e10k5U 0x576537543704143646222301107698104326440cb2d028046c842656190480d9048bc2b210983205287652431064059f04308a114228460a6) e10k5Z)
 (e10k5U 0xad0e28ac60e86a6a8c4e84640220cb0e420868f84e5d950c4811d093cab2098123a1187652431046c192eac682048c825e594c508119034c3b2190822e035876214303aa0cb0ce628047340e159c9040cea44c2bb1a0901cc837856413023c0a30eca86240780ca1d950c840d009fc08c1282504a1c5) (e10k5N e10k5Z
 (e10k5U 0x19c5955c54c49950d0c880421e5040c961503cc3b2190841a068976432107fc0b2f0c86240fa80d61d90c805ee84ac3b21900be505957642031781070eac86420fc11a1d950c841c803fc10c224460a21a054127) e10k5Z))
 (e10k5U 0xaf08d0c8eac82a4a288a6660442130ac842605b84a619490c40b7063c2b2109816d127865243102da190eac842605b24a1d9490c40b6467c02a0540c80e0c5) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x8c428ca688a68a60a06442212f0c82460e880d61d9084c1d081fc10c2284508c1881a047) e10k5Z)
 (e10k5U 0x345626575413654360430122108675103245640f0cea42860a481a61d8c90415702bb4c190a02ae0356782314053a06cb0e64280a720de1588d0414e22c3b29920829c258765432104d80ff0228460a415032126) (e10k5N e10k5Z
 (e10k5U 0x14c9848149599050cd40842195d0084e2b08c2b382109c56098765214308a40df020a491182a0941c046068) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLLRRR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x31a18a012812189087c1052224e1062488c1904a009) e10k5Z)
 (e10k5U 0x2a38b32a232aa130981199087c08a118290540c80e007) e10k5Z)
 (e10k5U 0x1a11d505949d1945114cc0c884261d908c4137032c3b2118826d068576423104d10df0130260640a816066) (e10k5N e10k5Z
 (e10k5U 0x32c3b102b28b982a0a11990843cb120983f2097896132407e406b2ec84260fc4456618c4901f881cac3121883f0899576134207e10af0ac84620fc1461d58c5081f822fc10a218490941c04c107) e10k5Z))
 (e10k5U 0x84ceacea840a842ccae6826640213068420ca7184e6195084c0e1094c2b209019c21198652431037c1930ac482066e8266194850c0dd034c2b010a19b60378342106538a26f0ca8426070449e1590480ce088bc32921881bd0c78562410337212f0ca428606e419e1580850cda81c39a108329c493876542130381250eac82406702461d9490c40de4643ab120819b8898765214303710d0eac042866d20e1d950c840c209fc02a0941c04a2c5) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x290b1b288832b229220191884c32a19083be0c9765431027cc12f2ac82640f981a1d95040c9ff01bc2b20190ba9067856401237c2070eca86024ea2261d95040c9f041fc08c128288941904a107) e10k5Z)
 (e10k5U 0x159d04d5d4d0118c88d9490044261d50c841a508cb42a18903160a98754321061c12d30a82640c581a25d508c418702b43aa09902d10668754231057a0b0cea86240b422a19d50c8415e44c3b2a19082c0497865423105808bf02304a0a416046166) (e10k5N e10k5Z
 (e10k5U 0x53627156056234403521109675342108a4132eca648211a81659d4c85023501b43aa11884490567854213089207f0230491182a0941884c0a8) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLLRR : E19B.Tree :=
  e10k5N e10k5TLLRRL (e10k5U 0x322b9ab8b30822a8a0219991084c1baa1080ea419873542101d442d06ea84203a505a1cd508407490c31baa1080e8c18673542101d143cc0cc0a8160c4) e10k5TLLRRR

set_option maxRecDepth 100000 in
private def e10k5TLLR : E19B.Tree :=
  e10k5N e10k5TLLRL (e10k5U 0x2b3c3029baba13190229221990884c393298806e219876253100dc2330eca46201b82521c994c403690a43b1298806d114876523100da1308e4ca6201b28611d894c403648c23b2918806c898742653100d8c30e8c4a6201b1461d1948c403624f881d00e183) e10k5TLLRR

set_option maxRecDepth 100000 in
private def e10k5TLL : E19B.Tree :=
  e10k5N e10k5TLLL (e10k5U 0x6248a24a684a826862a4a864201f003e002) e10k5TLLR

set_option maxRecDepth 100000 in
private def e10k5TLRLLL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0xc9898581588d110144c8426194850c239033c2b1a090455098765342108a913f04308a1242508a16046068) e10k5Z)
 (e10k5U 0x213680672161274634055432109865432106042330ac68420c0826595040c9db103cc329920835e069865432105f40b30ac86240be80de1950c8418088bc2b1a108301098654103276c20ef0ca64820d7419e1950c8417c82bc2b218902f9038654103276b10f0aec86420d521a15d90c8416e42c2b3a18902dc838765432105000ff0130290981a054226) e10k5Z)
 (e10k5U 0xe0ad2ce2b04ac6eac8086428642130a86204c8284e6195084c103094c32a19081ca119854132064141b30ca48620818326194d0480e504cc2b18a101ca0598561324039406f0a86204c8244de195084c102893c32a19081c9117854132064121af0ca4862081431e194d0480e484bc2b18a101c905785613240392070ea86204c8224e1d95084c1024943b2a19081c8918754132064111b0eca48620812321d94d0480e444c3ab18a101c885875613240391070eca842606604e1d9490c40cc06fc02a0941c04c345) (e10k5N e10k5Z
 (e10k5U 0x30aab0a9b3081122a219018844ba98a103b2069876243018040ab0ec840270444655d850c09ea42fc10c218490861a052087) e10k5Z))
 (e10k5U 0x14dd211cc414dd5ccd19899085484025518840dca509cc2b2189014612987543201274232ac82460e528366194d0840a3064c2b9a01093a099465103272840f30ec864204f81a61d90c8409702cc339a09012e0385462103729226f0ac8624051449a1d50c8049c88c2b2091839490d78653421028a18d0ae680424e426119440c9ca083ac3b2190813d0658764321025a0ab0ce682404b40e119440c9c9243c2bb2190810c868576432101e10b0ace682403c20e1d58d00848024c3ab1a0900f443876543201200630eca864203d0961d590c4806c09c3b29a1080d80d8765432101700ff01302a0543e4) (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x30a81228319190887c1094188a2124890c2508a1c04600b) e10k5Z)
 (e10k5U 0xb229a93b20a8a32902199084bc2a190839211987534120724130aec86240e12461d58d0841c224fc08c118290681500e087) e10k5Z)
 (e10k5U 0x436756754315432650420312109865243104e41930ac48206a58266194850c14b033c32921882710c78562410352a12f0ca42860a541a1d9490c41384643ab12081a94898765214305290df00a82507012826126) (e10k5N e10k5Z
 (e10k5U 0x29a131a8b21a2a820991084c329a100c320986754321085913f02304a0a4260621500e048) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLRLLR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0xe8c8a2a04666a08424212cea628411f81a1d94d040a3e84fc10c228489142908a16046049) e10k5Z)
 (e10k5U 0x57152546065652143324010987643210704068f0ca4620c6425d21894c418c48bc23129883285187465231065093f0438891142304a0a6) e10k5Z)
 (e10k5U 0xa2850cae8c082cca266ae486420130ec8642092845915c480e12b05cc3b2190824e0a98764321046c128cae204709581e25d908c41270344bb2118823605986743210474068cae204708841d61d908c4108832c3b211881d9055867423103c206c8ae240708822e15d90c841084542bb219081d8898567432103c1070eac86420801461d590c840f621c3b2a19081e8297865423103d04b0eca864205f02de19508c40be03fc08c128260642c5) (e10k5N e10k5Z
 (e10k5U 0xa8a8cca802a668640242090e4ca602fe48611d894c41fc497911a20c4288615032047) e10k5Z))
 (e10k5U 0x11589c515d9850d45919408c0c8426195084c0c9094c32a10819721198753410231c1330ca6280462815e195084c0c8893c32a10819711168753410231a12f0ca62804624161d95084c0c84943b2a108197091867534102319130eca62804622161d94c5008c222fc02c0681181c1a5) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x6527474510557346332102109765432107a4312eac20864f381e5d58850c1e3034b3a909823c60595672104378c070eca86420f44621d58410c9e683c3ab10a183c50686752130478a0b0ace42086f140e1d950c841ca03fc0491182a09218854167) e10k5Z)
 (e10k5U 0x201d5858815841050d0c884260d9508056b20cc31a29082d6229865432105d406f06ca8402b5505e18d148416a913c32a19082e9038765432105c107cc1c8250620b01a0e6) (e10k5N e10k5Z
 (e10k5U 0xea4c8a2aaa686648024210eac842071784659d4d040a2f04c3ab10a1845a067856214308920df0230491182508a1a046088) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLRLL : E19B.Tree :=
  e10k5N e10k5TLRLLL (e10k5U 0x1519c01518d80c61590c8c9c55084261d50840c5311cc39b2108096229872653101144330e8a42062984e61d8d08404b094c3b1298808a119876542101440b30eca84202380da1d50840c5291ac39b21080952248726531011242d0e8a42062944d61d8d08404a89243b12988089113876542101420a70eca84202340e19d50840c5251c2b9b2108094a2847265310111430ce8a42062924e15d8d08404a49423b12988088918376542101410b06eca84202320e1cd9508403e21c3b1a9208078298762543100c8470eca648201e0661d9490c403209f903a01c3a3) e10k5TLRLLR

set_option maxRecDepth 100000 in
private def e10k5TLRLRL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x10a011a11aa282099084c393218846e216873542108f243e841483112360861902a048) e10k5Z)
 (e10k5U 0x264515060655013433422107985243106fc232f0a84620df82661950c841c1031bc3212883310973862451066123f02244508a1e0460a6) e10k5Z)
 (e10k5U 0xe08ca2c0a40c86aca4866422128eca642089a0a519d48c051340cc2ba1180a22099875432104440d08eca64208960a119d48c0512c0b42ba1180a21096875432104420d084ec6a027d30611c994c40fa516e04e09412826145) (e10k5N e10k5Z
 (e10k5U 0x195d8d5419458811050c88c4261d4c50820d034c3b219083b2036875423017d222b0ec86420f540e55d890c05da44fc10c2184908a1a0540a7) e10k5Z))
 (e10k5U 0x1d8148158515811104c8cc84261d8c9040a70c4c3b1298815e119786523012bc14b0ec648205346121d894c40ae88a3c32918095d0a87654302123839e21643480e0e4) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x3109a881a9008122a1908760660861484c0d02a007) e10k5Z)
 (e10k5U 0x1144dd94d094d4949011808c4425d950c4094708cc2ba1900aae0595874302155c06b0ce86402a84155a1d0c0855081c2bb21810a9c838756432015388bf02304a0a41481c0e6) (e10k5N e10k5Z
 (e10k5U 0xc6a4ac2ccc86284604a212eac826051184619d490c062104c3b290a1843e0678563412087213f0228491182508a1c046088) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLRLRR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x29312882a19a809087c10e206489142488c1904a009) e10k5Z)
 (e10k5U 0x39a8b1309aa29319202a19087c0290981a0540c80e007) e10k5Z)
 (e10k5U 0x2b09ba83038a818993a1322a190843b102a18a620f8765143204bc1d0eac286049783661950c841250642bb0a01925e0b968543120494152cb0862049282561d8410c92f03b4c2a099024a066958413024940acb30820649280d61d8410c91483ac3b20190a01065867403124020aad0e802648040e15d8500c91445c2bb21810a008a85674301240112cb0e820648020e1d5850c091426c3ab21900a004c86574310240092d0ae82604801161d9450c81141743b2a19082002c86754312040054d0ea826408009a1d9410c84d807c3b2a19081800e8756432013001b0aec860426002d61d900c84c003fc08c12829062405) (e10k5N e10k5Z
 (e10k5U 0xaa1180808132a1908760a31921504a0e026007) e10k5Z))
 (e10k5U 0xc42a8a846e8cc868a42a0642130ce486206a84661d908c40d504ac33921881a911587642310352130e6ca4820651261d8c95040ca18fc04e0a41500e0c5) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x651752656136424543320109865432107fc232eca68420fa8261d94850c1f90344b29a0903b2037865432107c222d0ea86240e940e15d890c05d444fc0861242a0941c04a0e7) e10k5Z)
 (e10k5U 0x61350605665325244312109673542106344530ca48602ca84661d50c8419d01b43aa1908331038746352015f8a3e42685088c0d01a0a6) (e10k5N e10k5Z
 (e10k5U 0x64cac44a02a88a8026462130ca846031a816259d08c422101ac33a189045d038675423018e10bf0430861242a0921884c088) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLRLR : E19B.Tree :=
  e10k5N e10k5TLRLRL (e10k5U 0x3a42b343a2ab09233a1899181084c3a299080e6229873642101ac4330eca462038825a1d14c84072912c39b21080d5214876523101c2130ce8a64203928a15cd908406a50c23b291880e08987642531019063e80d80d00e144) e10k5TLRLRR

set_option maxRecDepth 100000 in
private def e10k5TLRL : E19B.Tree :=
  e10k5N e10k5TLRLL (e10k5U 0x238b2933aa1a920b2289a194190338084c3b2188106a119874132050cc1b30ec684201883261d04c0943305cc3b1a0900620a9876341020ac1330ec846021781661d9080c42f01ac3b21881069116874132050ca1ab0ec6842018431a1d04c0943285ac3b1a0900610a5876341020aa12b0ec846021741561d9080c42e81c2bb21881068918674132050c91b0aec684201823219d04c0943245c2bb1a0900608a8576341020a9130aec846021721615d9080c42e41c3ab21881068518764132050c89b0eac68420181321d904c0943225c3ab1a0900604a8756341020a8930eac84602171161d59080c42e21c3b2a1180858258765420310b0470eca86420140361d950c4802805fc01c02c483) e10k5TLRLR

set_option maxRecDepth 100000 in
private def e10k5TLRRLL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x804dcd44c514998150c8425d950c8423b04cbab21188476059576421308ec07f0222491182a0941c04c068) e10k5Z)
 (e10k5U 0x40a62ca2ea0ca62a88644212eca84260dda0e55d90c84195414ab3a1180b2a819876432106e406b0ec86420da40e195d0c8056a60c33aa11882d4a285764321055107b8318230520d02a106) e10k5Z)
 (e10k5U 0xc4a70ac6022ec2ae608ac848642130ea8640280846594c4811d0d05cc3a9a1082120a9875342013b4132ac62048e8681e5e14c904109034bc2992009da059875432103bc06d0ea8640280446194c4811d0c85b43a9a1082110a6875342013b2130ac62048e8641d9e14c9041088333c2992009d9056875432103ba070ac62048e8321e15d908c41024342bb211881bc85857642310381070ca62408e8312e1d590c841022543ab219081bc49875643210380870eca864205d02e19d508c40ba03fc04c0a819058345) (e10k5N e10k5Z
 (e10k5U 0x5474625065416433530122109875314207e40d30ec86420ee80da1d4d0841da84ac3b219083c903867543210781230aec864210120de194d0841de24fc10c228460a41504a0e7) e10k5Z))
 (e10k5U 0x382b402b13a3289a202118a99084c321908295e439846532102b485304ec86204d90661d588c40a504cc3b2990814a059876532102ac06f0c86420a5750de1194c840aca12c13b2188135414875623102921290eca64205241521d94c840aa81c23b29908128838732645101f8c30e6c4a8203f1461c9950c407221c3b1aa1081182587653241023033d81981502c244) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x15d90d148c55918c1404c88425d95084c1c3094c3299020b9a0387654213070a24f0ca64082e640e19d5084c1ca41fc04c0a8250621301a0a7) e10k5Z)
 (e10k5U 0x1815095881158094cc50c84261cd508415510b439aa1082a921875364210548c3e4168230540981a066) (e10k5N e10k5Z
 (e10k5U 0x329922a3b0aa20019099084bb2a190842e1887654321085a31f0124460a8248621500e048) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLRRLR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x108c9041095540d04c84255d8850c241037c10c218489142908a1a046029) e10k5Z)
 (e10k5U 0xacc24a68a48aa8486062420870eca420d160520dd948059ca0a439b2908351228746523106e093865e04508c12826086) e10k5Z)
 (e10k5U 0x10a2b208aa1bb221291a981084a3b2990825e829287543104850330ce846209582661d90c8412b02c193b22881f8c18372654103f1430e6ca8420861161d8d490410c14ee0c609413026105) (e10k5N e10k5Z
 (e10k5U 0x13aa00190a4393289b2a19084bb2a19084161196753421082c132cae6482105816559cc85020b01c3b2a19084151186753421082a130cae6482105416159cc85020a81fc0491182a0941c04c107) e10k5Z))
 (e10k5U 0x229b11a0ab21b2a32129810884c2b921809aa1198754231035414d0ae486026a445a1d508c40d4857c04e0a41480e085) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x289b28329928221909084c22b19083da419865432107f406f0ca86420fd40e1d158c841e660f60a61143104a0c82c087) e10k5Z)
 (e10k5U 0x141d8991d1950558d4d04c880421d95084c197093b4209902b2a0d87652431064c18ed2a86204c88265a1504c098502b3caa08193120367853401259a12b0ec84062b240e15d904c096042c3ab121882e44c8765432105401bf0228450a21c04c166) (e10k5N e10k5Z
 (e10k5U 0x12b2b23020a9199a0a81084c3a90a1846a0658761430288213f04308910a2a09416046048) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLRRL : E19B.Tree :=
  e10k5N e10k5TLRRLL (e10k5U 0x2653775164648123453215327601409875431201842530ea862043084661d4d08405f064c33a11880ba069867423011740ad0ea8624030449a1d50c4086088b43a9a1080bd0c5867423101720cb0ce846022e41619d50c4806049433aa18810c091867534210179190ace846202e21a159d08c045c42c3ab211880b4468756423011688bf00b01a016224) e10k5TLRRLR

set_option maxRecDepth 100000 in
private def e10k5TLRRRL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x209a291a2a98289219087c10c228460a2250641480e009) e10k5Z)
 (e10k5U 0x19c559d4111d9148cd094c80441da604090dbf03cc3b211883260689672430164c0b30ec86420c880d61d8d048196852c339a100b0d03856743102659230aec86420c320de55890c058a22cbb2a1188314268765432105100ff04308a11829052166) e10k5Z)
 (e10k5U 0x43675665154343125242130096872431047c2330ce846208f82661d50c84123034c3b219082420358764321044a0706ce84a207922618dc91440f228fc08e1242504a0e5) (e10k5N e10k5Z
 (e10k5U 0x2ec626ac426ca8848640a212f0a6842104825e254d0481dd01b43aa190841111698543120772072aec48620f92261d5908c41f228fc10a218490941c04a0c7) e10k5Z))
 (e10k5U 0x4322bba8a30a312ab8a3199181084c32a1098176129875431022e42330ca486205d83261d4d0048b904bc32a1098175126875431022e222f0ca486205d431a1d4d0048b884c3b2a1098174928675431022e1230eca486205d23219d4d0048b844fc02c0681500e185) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x303a2ab930b2aa18999201084abb21009baa11975624031754152eac62840e981a55d84d009d302c2bb21009ba911875624031752150eac62840e941a15d84d009d282fc0491182a0921c046107) e10k5Z)
 (e10k5U 0x1c9915901c515958914ccc048425d59084c161094bab20901abe11976524310584192eca28046af8265d58410c95d0343ab210982c11287564120357a230eca48620b04321d945008d5e84c3ab082192b9068567104325690df01302508a1a046166) (e10k5N e10k5Z
 (e10k5U 0xc464caa420aca88066422130ca648211681a61d50c4822101bc329a100c51096875431208aa07f04308a114288981904a088) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLRRRR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x289a108a1ab3102a19087c108a12491182a0941c04c009) e10k5Z)
 (e10k5U 0x361456535645423620431210976543201724232eca68240e382a19d50c805c448fc08c118290681480e067) e10k5Z)
 (e10k5U 0xa8e262ac8eac24ea8c6406842130ea864029f8465e14c904143034bc299200a76056875432014fa22cf0a64820a14199e14c90053a82c2bb21188280868576423104e10bf01302a06416016106) (e10k5N e10k5Z
 (e10k5U 0x808811a21aa191086e1433122504a0e026007) e10k5Z))
 (e10k5U 0x54607435713466543627523201109763210543e42730ca862407b84a5a1504c08f708cbb2921881ea0c9865341023a4132d0a628407481a61d50c840e701c3b19082a1f1137865431203da24ed0a826047b4461d9490c40f4863c329a0811d1097685314203a20cd0ea864207340e19d4c5080dc4342bb211809b483876534102370930eac864206d10e1d950c840c609fc04c0a81504a265) (e10k5N (e10k5N e10k5Z
 (e10k5U 0xce4a6acac2ac882684064210eca8620504845e194d048209054c32992084060689652340180c0ad0ea68240f842a19d50c409f048fc08a118290921c0460c7) e10k5Z)
 (e10k5U 0x19c4d54098c958851100c842618950c41a110cc3292180b321198654231069c14f0c4a8620d0485e19490c059888bc32a118834d0a8376254105c123e21443c0860b01a0e6) (e10k5N e10k5Z
 (e10k5U 0x118a001a1a8292189084ba2b190846e417845632108c283d8214661063104a0c82c048) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TLRRR : E19B.Tree :=
  e10k5N e10k5TLRRRL (e10k5U 0x6174245617075644518753620332109853210462342730ea862404584a61d50c4088108cc298920311a0d98753421022c1930ea68024408266148410d88903cc3aa118810e069875423011e40b30ea480623c80de14c841188c89b43aa18901151268754310220222f0a62480c46435a1d4d08408a86343a9a009101097852104362220ed0ea8462043419a1d508c047882b43a920188f103875321046231270cea862404524a19d50c4088048c3a9892031188d867534210229190cea68024402261d48410d88843c33aa118810c868675423011e10b0cea480623c20e1d48410d88423c3ab21908104468756432101d88b0eac682403b10e1d950c4806609c3b29a1080cc0d8765432101680ff00b01a0544a4) e10k5TLRRRR

set_option maxRecDepth 100000 in
private def e10k5TLRR : E19B.Tree :=
  e10k5N e10k5TLRRL (e10k5U 0x4ac33842bb3b00a982289221991084c393298807e229872653010fc4330ec4a6201f84a61d894c043f08cc3b2918807e0a9876523010fc1290e4ca6201f48921c994c043e90a43b1298807d124876253010fa2290eca46201f42921d948c043e84c2393298807ca28472653010f94308ec4a6201f24a11d894c043e48c23b2918807c8a8476523010f9130e84ca6201f18a1d0994c043e30c3a31298807c528746253010f8a30e8ca46201f12a1d1948c043e24f881e00e303) e10k5TLRRR

set_option maxRecDepth 100000 in
private def e10k5TLR : E19B.Tree :=
  e10k5N e10k5TLRL (e10k5U 0xb06ecc690a4aec884ca664308e4202130ec864201384e61d89504023094c3b12a008461198763421009c1730eca48201182a61d9490042304cc3b1920804e0798765421008c0d30eca84021181661d950c401f01ac3b2190804d1338762541008a2470ec4a8021144561d8d084026859c3b292080450a38765240108a12b0ec648201341ce1d95084022831c3b2a1008450528765431007a070aec864201324e0dd895040224941bb12a00844918576342100991706eca48201122a0dd9490042244c2bb1920804c878376542100890d06eca84021121609d950c401e41c3ab2190804c53873625410088a50e6c4a802111461d58d08402625c39b292080444a873652401088930eac648201311e1cd9508402223439b2a10084445872654310078870ec4a86200d08e1d9490c401409c3b2a11880280b8765432100500ff0078582) e10k5TLRR

set_option maxRecDepth 100000 in
private def e10k5TL : E19B.Tree :=
  e10k5N e10k5TLL (e10k5U 0x58746346756258425463413521837210009876210430542730ec842600984a61d90840c1308cc3b0902182a0b98762413004c1530ec482060982661d84090c1503cc3b10a180260698762140304c0b30ec420860880d61d88410c1489ac3b210980251258764210304a22b0ec240860a42d61d8904c012852c3b12081825095876102430520eb0ec428600941961d88500c1282ac3b1082182103857621043051270aec842600924a15d90840c1248c2bb090218288b857624130049150aec482060922615d84090c1443c2bb10a18024868576214030490b0aec420860820e1d588410c1429c3ab2109802452875642103048a30eac240860a12e1d58904c0122543ab12081824498756102430508f0eac428600911a1d588500c1222c3ab1082182043876521043050670eca84260090ca1d950840c1218c3b2890218282b876524130048550eca48206090a61d944090c1413c3b290a18024268765214030484b0eca420860808e1d950c8400e09c3b29a10801c0b8765324100380ff00386a2) e10k5TLR

set_option maxRecDepth 100000 in
private def e10k5TRLLLL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x62001663064254543132109876214308ec0df043082906290981a054028) e10k5Z)
 (e10k5U 0x148c5c5c04d958d5911490c8041da0c48151a905cbc2a189031e0a98654310265c12cf06204a8d481de61504c818f0344b2a098132e0587954103267c06cf06204a8d341da1d504c816c832c3b21180b01055876413205da06ed06240a8d322e19d50c4816c4542bb21900b00898576431205d9070eac86402b6125e15908c056c22c3b2a190827c0b7865423104f80ff02304a0a418858266) e10k5Z)
 (e10k5U 0x2a0bb20903c22ab0b9b1aa1190084c32a1881202119673125403fc1d30ea864207a83261950c480ed054b39082a19fa079785413203c40d2f0a84602748166195080c4eb01bc32a1881201118673125403fa1cd0ea864207a431e1950c480ec854339082a19f9076785413203c20ccf0a8460274415e195080c4ea81c339082a19f4878675413203810d0cea846026e21615d90c084e441c3b2a18901bc4a875643021370870eca864206403a1d950c840b803fc04c0a819052305) (e10k5N e10k5Z
 (e10k5U 0x26014627137123456540321098654310281c12f0a82064d0881e5d9504c820d034c32a1180c120598564203182406f0a82064d0741d61d90c8420a83343aa1180be1056857420317c2070aec86420fb21a1d950c841c403fc08c122290981a054167) e10k5Z))
 (e10k5U 0x573623074553742343276651141200976542130274252eca842064e8465d9450c809b074bb28a1811360d9875432102641930ca682404b82a6194d04089704cb4298a1012e0696853140225c0b0eca842604e44a1d950840c9c88c3b28a1901350e87651430226a1ad0ea864204c431e194d048096853c329a08112d0976853142025a0ced0a628044b41615d8810c4784342bb102098f0858756240311e0950eac480263c1261d950c8407c1643b2a19080d00e8765432011a01bf01302a046324) (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0xa4264048860aa62421f04248c20c489182a0921504a00a) e10k5Z)
 (e10k5U 0xb23ab2298893b21902a19084c32a190838a1198563421071412f0ca86420e2445e158d0841c484fc04c0a4260681500e087) e10k5Z)
 (e10k5U 0x5613864545754625613203214097684310251c12f2d082604a3815da61040c94701ac33a018927d055687401324fa070ace860249f225961d040c93e41c32ba188127c496857413024f88bf02304a0a41881c126) (e10k5N e10k5Z
 (e10k5U 0x18082b132b009a229190844bb291884260949762531084a2328ec4a6210a24611d948c421444fc1092144308a1e046087) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRLLLR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x18155854c91108cc408425e14d040a4104fc109218489142c08a1a046029) e10k5Z)
 (e10k5U 0x1a9aa2a19aa209b11100b081bc3212883390973862451067123f04388911422846046) e10k5Z)
 (e10k5U 0x6ca28ca2ea8c8686264440a2128eca642090a0a519d48c052140cc2ba1180a56099875432104ac0d084ec6a027e30611c994c40fc516e0c6094128260c5) (e10k5N e10k5Z
 (e10k5U 0xab1932a91a2120099083cb12a180c262197652431084c2490e4ca602fd48611d894c41fa497908310a3a08615032087) e10k5Z))
 (e10k5U 0x28b122310aba0a392a399ab190804c3aa1900982119857431202fc152b0e826405f81a5da1084c0bd01b43aa1900981116857431202fa14cb0e826405f4195da1084c0bc81c2bb20990174868567412302e1070eac862405d12a195d084c0b821fc04c0a81901a185) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x750647264516433453021210976543102784232eca68240ed82a2594c9041e50344b291a00bba0578653241078a0cf0ca46802e941619d4d0481d4457c08c12829092160460e7) e10k5Z)
 (e10k5U 0xac8240a48eeac84662ca68402130ca86204bb8466194d048169054c329a100abe099765413205cc0d30ca64802b3815e1950c4097688bc329a0902d10a78653420157a130eca82640b9419e194c90056682c3b2a09902dc868675423105690bf0130290981a046186) (e10k5N e10k5Z
 (e10k5U 0x156562465053343042121098654132087c0d12ea824611780da1d50c8062884b43aa18904450386754320187913f04308a124288981504a0a8) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRLLL : E19B.Tree :=
  e10k5N e10k5TRLLLL (e10k5U 0x23ab09b3ac32883a3998a429201b11084c21908328a21398764321013c2530ec86402278461d080c5944d07cc2a099300960e98541320612c1b30ec8642024832610c481944705cc3b219080860a98764320110c133068204ca2381e619d08c4043034c33a11808860598764321010406f086420ca2844d61d90c8404e892c3b2190089d119742031651321ef0a8264c025439e1504c8184a86ac3b219080910c78431206511a16b0ec864202142961d90c8044284bc1a0813288d0758674231010a0cb0ce846022141561d90c8404081c3a1908328a093857643210139250aec8640227245e5080c5944c47c3aa099300948e8754132061291b0aec86420242321d0c481944645c2bb219080848a857643201109130e68204ca2321e159d08c40424342b3a118088485857643210101070e68204ca1f11e1d5908c403a2343ab21180874458756423100e0870e86240ca1f0ae1d950c8403a1543b2a1900874298765432100e0470eca864201a04e1d0c085943607c3b2a19080600e8765432010c01b0eca864201502e1d5908c402a03fc02c068703) e10k5TRLLLR

set_option maxRecDepth 100000 in
private def e10k5TRLLRL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x6446260224aa8086421d8498a11061484c0d02a008) e10k5Z)
 (e10k5U 0x1c814c0491948154d10c484121d94c841c1811cbb2a10837f019875432106f412870eca420d060520dd9480598a0a439b290834d228746523106d093782384508c128260e6) e10k5Z)
 (e10k5U 0x130aa88310923032a19a190849c32a1082228293856420144503306ca84208890a60d5908051120b9c32a1082218273856420144302f06ca842088509e0d59080510a0c239b2900a0ca1847635210419250e86ca402831861d18d484106296706604c0a816185) (e10k5N e10k5Z
 (e10k5U 0x2b0aba23b0321198a9a0110844ba9a0903fe0a6795431027fa232cea48602f22161d9508c41e4237c10a218490921c046087) e10k5Z))
 (e10k5U 0x1054751406510674746522332109765430212bc87306ea84205290a60dd14804a520cbab2181095e239873542102944530e68a4025288661d950840a901c3b2a181095d4368375421029284d06e8a402525061d590c084ae91b439aa108149226873452012924270eca84205440e0dd9508409041c3a31a90091851874653210230950e6ca84203810e1d90d48048c18c3b2299081182a8763542101c047cc1c80b01a2a4) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x51463652425452604033121087654213072424cf2a82064e880d61d9080c5cc81fc08a114288701301a067) e10k5Z)
 (e10k5U 0x12645564453542452063032110876524310514192eac68204ab825e594c508157032c3b10a182a10685672410354113f02304a094128260a6) (e10k5N e10k5Z
 (e10k5U 0xa8c8caa848a26002466421f042886114288641480e008) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRLLRR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x10b2199aa19009087c08e206489142488c1904a009) e10k5Z)
 (e10k5U 0xc204062406264a86421e2474909222480e006) e10k5Z)
 (e10k5U 0x148144c41501548490c84215d90c84130c0ec94d0a21480e025) (e10k5N e10k5Z
 (e10k5U 0xc46026ce06a402a8864212cea8642108a0a59d14c8061140ee0c60861484c0d02a047) e10k5Z))
 (e10k5U 0xe2a864a82cc42ca88a4606421308ca64206a90a61158c804d520bc23299081a942784563201352830ea6c8402651861d58d0840ca297606604c0a8160c5) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x9b2319209ab02a191084b9b2a100bf6419763452107ec450e6ca8402fd5061d8d14841fa9173072106250620b01a087) e10k5Z)
 (e10k5U 0x2bb20ab1303a2b218a9a1811084c32a190833e1197653412062c152d0a68402c3825e59504c819b034bc2a1188322056875314205ca0ccf0a84620b341619d4d08056044c33aa11882f4858765431205d8a3f0230490981a046146) (e10k5N e10k5Z
 (e10k5U 0x824cc822684caa68640210eac862051a82659d504c8239034abb208194560358674320189213f0224489182a0941c04a088) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRLLR : E19B.Tree :=
  e10k5N e10k5TRLLRL (e10k5U 0x18496158d090d8555c508cc1d1808426150840d87109cc3b219080de129876432011842330ec6840236826619cc90046d02cc3b219080d2037854210361c226b0ec864203744961d90c8046088ac3b1a1008d9095867324011b20ab0ec864203440e1d50840d87049c2bb219080dc92857643201181230aec6840236226159cc90046c42c2bb219080d0838756324011988b0eac846203110e1d94d08046614c3b2a19080c42387654321016027f00b01a01c2e4) e10k5TRLLRR

set_option maxRecDepth 100000 in
private def e10k5TRLL : E19B.Tree :=
  e10k5N e10k5TRLLL (e10k5U 0x23ab11b22bb29219241b33a38a9908804c3aa1188056149875421300ac2530ea842061584661d490c402b064c3a920980560a9875241030ac12d0ea8462015451a1d5084c02a89343aa1081855116875243100aa18d0ea4826015429a1d49040c2a84c33aa1188054948675421300a9250cea842061524619d490c402a46433a920980548a8675241030a9130eca84620151521d95084c02a2943b2a1081854518765243100a8990eca482601512a1d949040c2a24fc01c00e303) e10k5TRLLR

set_option maxRecDepth 100000 in
private def e10k5TRLRLL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x1890d885109545500cc84261d50c8063b04cc32a1018c56035876342018d213f042889114288981c04a068) e10k5Z)
 (e10k5U 0x14c6195d8c454c9510190c88425e150c8419708cc3a9a09032e095674103286e40f30ea84620db81a61d50c8419302cbc29a090326035674103286d20eb0ec86420d741961d90c8417282abc31a0902e5038576431205b1230aec86240b420e1d58d08416c24c3ab1a1082d0458765432105080ff0230460a41a0541e6) e10k5Z)
 (e10k5U 0x338aa28320b38a01a2a9991084c2b219081fa429856342013f48330ea486028684661d508c410d053c2b219081f9427856342013f282d0ea4860286445a1d508c410c857486c0460b01a105) (e10k5N e10k5Z
 (e10k5U 0x15195d19051408d8d4c048841e618480d1d901ac4b10821bb1037586214037710b30ac24860ee11a1d950c841d003fc10a218450a2190520a7) e10k5Z))
 (e10k5U 0x1855e1d880521909d04940d58d0c842550c841d8a909cc3b219081461298764320128c232a68240ec5482e619cd0840a3054c339a100946099354102762a40f2d0e648205181a5a1cc9004a302cc3b21908132038543210762a226b0ec864205144961d90c804a288c29a0903b1510b58673421028a14b0ce68402514260d50409d8a883ab43992081450656873240128a0ab0ec864204c40e0d50409d89043c2bb19208114868576324012290b0aec648203e20e14d0481d89025c3ab1a1081144a875634201228930eac684203e10e150c841d89019c3b2a190811432876543201228630eca864203e08e1d950c8405e09c3ab1a1080bc0b8576324101780ff01302a058464) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x22bb21318a29a9b2281891082bb41a09038d0975864312071922d0ae68420e312619d50c841c618fc10c228460a41500e087) e10k5Z)
 (e10k5U 0x546174275626553240340312109865431024fc232f0a84602a78166195080c55101bc32a188127d1167854230153a0af0ca84062a840e19d508c054a42c2bb21810a988387564302152887f01302a0641481c126) (e10k5N e10k5Z
 (e10k5U 0x653615564542620433121058764320186213f043089118288681500e028) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRLRLR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0xc64a42c04a8806a624212eca864032081659d50c0864101fc10c222491182a0941484c049) e10k5Z)
 (e10k5U 0x323a00ab22a9aa2191900884c3b2990837a0354678230163302ac90e6402c65055e1188c418c912c3b219083191248765321056207865e04508c1482a0c6) e10k5Z)
 (e10k5U 0x23a8b2ba90b18ab192221810849c32a108256829385642014ad03306ca84209590a60d5908052b20c239b2900a18a1847635210431250e86ca402861861d18d48410c29670e204c0a816105) (e10k5N e10k5Z
 (e10k5U 0x5656116550134342032105876243107f22308e6ca420fe28615d8d08421048f911a244430860d01a067) e10k5Z))
 (e10k5U 0x8c64ea28ecc8aa6868ac064042212eca842606984a5d950840cbd08cc329a0811a2099685314023440b0eca842606944a1d950840cbc88bc329a0811a1097685314023420b0aec40826622161d589004cc424fc04c0a81181c145) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x1022b290ab12ab99a1a0810844b2a1180bc2119865342017cc12f2ca64820fc81a61950c481eb01bc32992083ed0658764321074a070eca68420ea22615d90c841e241fc08c128290981504a107) e10k5Z)
 (e10k5U 0xa28ceae4e2082c86ca686044210eca84260c784a1d904c8158d06c3b2921883160c96753401261c12f2ca82604c18161e54c85018901b43aa09812b905678542130592070cea68024af22615d9084c17841bc2b209812bc458765432105381bf02304a0941884c186) (e10k5N e10k5Z
 (e10k5U 0x25370216337654435102108756104328cc0f2eca864211681a59d4d08062d02cb2ba1810c5a038756104328c20ef0ca8642112419da14d08062482bb2c21810c49038765432108580ff0230491182a09218854128) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRLRL : E19B.Tree :=
  e10k5N e10k5TRLRLL (e10k5U 0x5486775346462856175447133202109876431021642330ec682402c82a61d9080c45701ac3b218810b11158763412016214b0ec840622b40e15d90c4085848c2bb1a0900b08a857642031159070eac862042c1461d58d0480582543ab210188ac4387654203115047f00700b01a1a4) e10k5TRLRLR

set_option maxRecDepth 100000 in
private def e10k5TRLRRL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x192ab22a0a28211899087c10c218490a8248621500e009) e10k5Z)
 (e10k5U 0xe820c8a8e8ac84a6c6a46422012cf060824c18165e19048c18901abb41a00930509587642130622072ad082604c3215d9610c4098624c3b2921883342c8765432105581bf04308a11423062106) e10k5Z)
 (e10k5U 0x3a9331bb292b9a1930a28a091804c32a190823a12986543201474232d0a684208e82a5a14d08051d04b4c29920823a066985324014740ab0ec648207741961d8c9004ee82c2bb1a1081dc8a8576342013b9130eac864207714a1d590c804ee28fc08c12826046185) (e10k5N e10k5Z
 (e10k5U 0x62134426203405514321078635421084c452eca486030a84611d8d48060e48f909090c3a0860d01a067) e10k5Z))
 (e10k5U 0x22b1baba13023b2aba32011899084c3b1a10096e099867324012dc0ab0ec684025b425619cc9004b682c2bb1a10096c898567324012d90b0eac648025a1161d94d0804b414fc02c0680981c105) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x2a122a298aa2a181891087c10e2144309212826007) e10k5Z)
 (e10k5U 0xc486aa242a862a486086421f02224488a1183c006) (e10k5N e10k5Z
 (e10k5U 0x30aa932831a922219881084c2ba0109c42115876143028aa13f04188910a2a0941c046048) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRLRRR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0xe6c0c4286a8a4280642130ce682412080d61d90c4824081fc10a2184c10c2889419052049) e10k5Z)
 (e10k5U 0x2b0a19aa3131aa2b102099084c2b218813861198653412070c14f0ac86204e1445e194d0481c2857c04c0a4260681480e087) e10k5Z)
 (e10k5U 0x215d91518495d99150c8cc048425d950840d3f08cc3aa190827a0c9865431204ec150eca842069f445a1d50c8413c863c32a18902750a8765431204e095f01302a0641480e0e6) (e10k5N e10k5Z
 (e10k5U 0xacc2068a02a0a24866420cb0e86402fe605a15d08c41fca16197810c248460d02a047) e10k5Z))
 (e10k5U 0xaec848ca0e10208cec6682a644212ce6402a87984e5d95084c0f1094c32a09811de119765243103b4192eca68204758265d94850c0e9034b42898211ce038673201543ca270eca8426078449e19504c08ee88c3b2921881d90c8765341023aa130eca4286074419da144c108e681c33a9a0811c889867524031369070eac82604701461d950c840c409fc04a0941c04a245) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x11abb2b0b02b3a192200990843b2a190840e188765104328140f0eca428610181a1d588500e0302c3b290821c020358671204375a070aec42086eb20e1d950c841ce03fc08a1182889419052107) e10k5Z)
 (e10k5U 0xab2232292a119a29900884b412a180b1a219865243106342530ea86420d180da1d50c841a081c23932980ad4a18746253105a8a5e42684308a150320c6) (e10k5N e10k5Z
 (e10k5U 0x657516520362544033211089754231089c0b30ea842611680da1d4d08421e84ac3b211884710595764213087907f0430891182a0941884c0a8) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRLRR : E19B.Tree :=
  e10k5N e10k5TRLRRL (e10k5U 0x215d91d1944d81e14d8c9485d0c80426195084c081094c32a1081902119862154301fc1d30c42a8063f83661d4d08407d064c3a9a0900f60a9875341021ec1330ca628403c81a6194c50087902bc32a10981011278654210320222f0c42a8603f439e1885500c7e86b43a9a1080f90c6875341201ea14d0ea682043d425e194c508078833c3298a010f105876542130201250eca84206402461d88550c07e4743b10aa018fc8d8675342101f1190cea682403d22a19d4d04087a44c3b298a100f0868765314021e10b0eca628403b11a1d94c50087622c3b2a19080c40e8765432011881bf00b01a0463e4) e10k5TRLRRR

set_option maxRecDepth 100000 in
private def e10k5TRLR : E19B.Tree :=
  e10k5N e10k5TRLRL (e10k5U 0x3b22c31aa3aa09b04bb29992438109084c392098287a159875423100ec2930e48206a1e84e61d5084c03b094c3aa1081872119872143050f41b30ea486201d83261c8500d43d05cc3a920980760a9875241030e41330ea208461c81661d44090c3901b43920982879156875423100ea28d0e48206a1e44da1d5084c03a89343aa1081871116872143050f21ad0ea486201d431a1c8500d43c85b43a920980750a6875241030e212d0ea208461c415a1d44090c3881c33920982878958675423100e9290ce48206a1e24e19d5084c03a49433aa1081870918672143050f11b0cea486201d23219c8500d43c45c33a920980748a8675241030e1130cea208461c21619d44090c3841c3b120982878558765423100e8a90ec48206a1e14e1d95084c03a2943b2a1081870518762143050f09b0eca486201d1321d88500d43c25c3b2920980744a8765241030e0930eca208461c1161d944090c3821c3b2a1188058158765421300b0270eca48620160361d94904c02c05fc01c04c683) e10k5TRLRR

set_option maxRecDepth 100000 in
private def e10k5TRL : E19B.Tree :=
  e10k5N e10k5TRLL (e10k5U 0x72864467532564834075432586317210108762105430942f30e642a801185a61cc85410230acc3b219080421498732105408c2730ec862401084a61d90c4082108c3b100aa184a0f98731254008c1d30e624a081183661d8d084021064c398902a0460b9876341200841530ec682041082661c84150c1f03cc3b2190803a069876432010740b30ec860420e80e5d884150c248bb43990aa00451668732150408a2ab0ec8642010451a1cc841502289ac3b2189004112587643102082232ec402a861243da1cc4950022873439892820450d58763421008218d0e6240a81142d61d8d048020852c3b1a0810410968721054307a0eb0ec864200e41961d90c8041c82ac3b21810839037962105430912f0ce642a801125a19cc85410224ac2bb2190804094867321054089270aec862401024a15d90c4082048bcb100aa18488f8673125400891d0ce624a081123615d8d0840204643398902a0448b857634120081150aec682041022619c84150c1e43c2bb21908038868576432010710b0aec860420e20dda484150c242bc3b190aa004456876321504088ab0eac86420101521d8c841502229c3ab2189004052875643102080a2ed2402a861213e1d8c49500222743b1892820444d875634210080990ec6240a81112e1d58d0480202543ab1a081040498762105430788f0eac864200e11a1d590c8041c22c3ab21810838438762105430684f0eca864200c09a1d950c8041812c3b2a1810830238762105430582f0eca864200905a1d950c804120ac3b2a1810824138762015430581f0eca684200903a1d94d08041206c3b29a0108240b8765432100400ff0070aa2) e10k5TRLR

set_option maxRecDepth 100000 in
private def e10k5TRRLLL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x2214034025543132109865432108f407f0438891222488c1504a028) e10k5Z)
 (e10k5U 0x3009b99383310128a2a19084c32a1098366439865432105fc8530c8a6402bf90661d50c841b101bc32a1098365437865432105fa84f0c8a6402bf505a1d50c841b081c33aa19083588387654321054887d81981484c0d02a146) e10k5Z)
 (e10k5U 0x3c0ab3139aa8131900a2219084c2b219081f6429856342013ec8330ea486028384661d508c4107053c2b219081f5427856342013ea82d0ea4860283445a1d508c41068543ab219081f4c28756342013e9830cea486028324619d508c4106457483c0460b01a185) (e10k5N e10k5Z
 (e10k5U 0x33aab0a83322921a199009084c3a98a103d6068975134027ac0ab0ec48062fa42a15d90804df448fc10c2284608619052087) e10k5Z))
 (e10k5U 0xcea680c68ee668a48262a4c420130ca862405390e61194c8409b214c22b1180936419874623012941330ec864205281a61d94c840a101bc32a189014d4378465321026a84f08ac46024d50561d188c04a484ac3b21908149064876532102820708eca64204920e1d098d4047e30c3a3129880fc528726543101a887d81981502a204) (e10k5N (e10k5N e10k5Z
 (e10k5U 0xc8aac4a288acc8a666024420b0ec68240e442a159d0c409c848fc10c228460a41480e047) e10k5Z)
 (e10k5U 0x14591d1944d58851541080cc8425d9490c413b064bb29a0812a20997652143053c0d0eca486209d4321d94d04095084c3b290a1829d0686753410253113f012825070128260e6) (e10k5N e10k5Z
 (e10k5U 0x361544264535320514321098654310286c13f0230488a4260681500e028) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRRLLR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x4a6c0ca2a868a2640420cf0a64803208159d608c1064101fc0892184c10c2a09218854049) e10k5Z)
 (e10k5U 0x19c841d4998d49595104d0c8041da604090dc103cbc32118832e0697684230165c0b2d0e84620cf80d5a604810dc085abc32190832d0a57684320165a12ad0e86420cf40e15d90c841a441c32ba1900b1c499657423016388b0cea86420c70aa59d508c418e1342bb2190828c0b9576423105180ff04308a118290621e6) e10k5Z)
 (e10k5U 0x1546676513441425235320109754621034b50728eca642091a0a4e19508411f40cc3b21908252099876532104ac0690eca64208840e10dd94840f860c239b29009e4a18476352103f92506eca84206a20e1d9148c410a14ee0c60941302a165) (e10k5N e10k5Z
 (e10k5U 0x30a2328299a299319128208844baa0118bc2068795402137840ad2ea84062f04299e550804de084bb42a18813c0899685413027810af0ca86240f012a619504c81e0237c10c228490a216046107) e10k5Z))
 (e10k5U 0x130aec2c46ac42a6248880642130e4a86026588661d490c40cb0934392a1809952168752431032a250ce4a86026528619d490c40ca497883c04c0a8160c5) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x2b10a2282a3239b29989010843b2a19083de187856104327b40ef0ac42860f281a1d948500deb02bc2b09021bd60358672104374a070aec24806e92161d950c841cc03fc0861242a09218854107) e10k5Z)
 (e10k5U 0x13298a830c28b33a2192a019084bb2a1098302129754132065fc1b2eca48620be83261950c4097b04cc2b209812f6059865410325e4070eca84260c044a1d504c8197e86c3b2921882f90c7865431025ea12f0ac82604bd415e195040c97881c2bb121882dc8c8765432105301bf01222a0941c04c1c6) (e10k5N e10k5Z
 (e10k5U 0x194551d914098ccd00848422558850c227033c2b218904451187653421088913f0430861242508a1a046068) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRRLL : E19B.Tree :=
  e10k5N e10k5TRRLLL (e10k5U 0x15940dcc115819505510cc884121cd948404c90a43b1a908099114876532101321308e6ca4202628611d8d48404c48c23b2990809889874365210130c30e8c6a420261461d194c8404c24f891d00e123) e10k5TRRLLR

set_option maxRecDepth 100000 in
private def e10k5TRRLRL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x21320112345504432106873542108da43e844483112360860d02a028) e10k5Z)
 (e10k5U 0x64013237061306254543210798524310704232f0a84620e082661d50c841c1029bc32128834d0938764521069a0ae70c48a20d32460dd950841a642bc1b12a0834c5187365241069893f02244508c1e046126) e10k5Z)
 (e10k5U 0xb2b8ba9b31228081a1219084a3b2990822a8292875431044d0330ce846208882661d90c8411102c23b299082298262875431044b02b0ce846208842561d90c8411082c193b22881f4c18372654103e9430e6ca8420831161d8d490410614ee04e09413026185) (e10k5N e10k5Z
 (e10k5U 0xc2a2ca062a648a860442130ea864210a80e19cd50841ec50fa116244430920d02a047) e10k5Z))
 (e10k5U 0x3391aab389928bb39b29222019084c3aa109816a129875243102d418d0ea842605a449a1d490c40b486433aa1098168928675243102d1190eca842605a14a1d9490c40b4267c01a0540c80e105) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x302a0828aa00a992199087a09610c248460d02a007) e10k5Z)
 (e10k5U 0x1229b2a2a1209b1228189084c3a9a1082b211874625310550a3f02384908c12816046) (e10k5N e10k5Z
 (e10k5U 0x523015765554424031231097653410287c132cea648211381a55d9040ca2101c33a992084490667854312087207f0230489182a0941904a0a8) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRRLRR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x19589584d0904d4c80425da1080c64101fc1062224a1142c08c19052029) e10k5Z)
 (e10k5U 0x2b0b912b09b1a993202219087c0460a41a0540c80e007) e10k5Z)
 (e10k5U 0xc6e4aaec2442ac66ac8808642130ea648209a819a1d4c90413483433a99208268868756423104c88df00b0190580a816086) (e10k5N e10k5Z
 (e10k5U 0x181230132892082a199082c3b2190842b0257864230185602cb0e86402fd605a15d08c41faa15e09610c248460d02a087) e10k5Z))
 (e10k5U 0x420ca2ac460ca8a20ac48642128eca64206ca0611d94c840d8c0ee04709212826045) (e10k5N (e10k5N e10k5Z
 (e10k5U 0xcea02ca204082886644212e6ca8402fe9065d8d14841fd11730b2106250620b01a047) e10k5Z)
 (e10k5U 0x114805d1519d5d98cd508c8044261950c8058f08cb429a10831e0a68731025468c0ef30a64820c5819e2548d0058b02cc3aa190830a036873102546820ed0ea64820b44199e148d0056882ac3b219082f5038675342105b1150aec68402b020e1d950c8056c28c3ab219082c0438765432104f00ff02304a098190521e6) (e10k5N e10k5Z
 (e10k5U 0x1458059584c91150c8c08426158d040a3504cc32a1018c42035876423108b20df042888914290981c04a068) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRRLR : E19B.Tree :=
  e10k5N e10k5TRRLRL (e10k5U 0x1509cd05d58dd88545cd08194d00842619450c8073074c328a1810e60d98764321017c1930ea862403682a61d50c4086d04cc2ba09900da069857413021b40af0ca2864039439e19450c087286ac3b219080bd0c6875431201b214d0ea8620436425a15d04c806c83342ba09810d9058765143201c91d0eca286043923615d90c8405e46433aa18900d88a8675431021b1130cae826403621a195d04c086c42c3ab209900cc468756413021988b0eca86240330aa1d950c4086614c3b2a19080b00e8765432011601bf00b01a026364) e10k5TRRLRR

set_option maxRecDepth 100000 in
private def e10k5TRRL : E19B.Tree :=
  e10k5N e10k5TRRLL (e10k5U 0x12c33aba0b3213abb1a89221990084c3b1a908066129876352010cc2330eca64201982a61d94c8043304a43b1a908065124876352010ca2290eca64201942921d94c8043284c23b1a908064928476352010c92308eca64201922a11d94c8043244c3a31a908064528746352010c8a30e8ca64201912a1d194c8043224fc01e00e203) e10k5TRRLR

set_option maxRecDepth 100000 in
private def e10k5TRRRLL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x58984d85d148d5100c84261d90c8423504cc33a118846a055876421308a207f0424861222a0941c04c068) e10k5Z)
 (e10k5U 0x635015610543055144232109576432106a5052aec86420cea0661d4d0841b908c2a3b19082e8c18756342106c0a3b4328230460d01a0a6) e10k5Z)
 (e10k5U 0xea30ccea62ae240a06488642130ca642088790e61590c840ff214c2b219081e64198763421042c2330ec864208680de194c84110ea1bc2b219081fd427856432103ca82b0ec684208544561d90c8410c81c2bb2190820c83875463210388c30e8ca64206510e1d94d08410418f506a04c0d01a1c5) (e10k5N e10k5Z
 (e10k5U 0x56612053253524430211098754321084c06b0e4c8620f648619cd508420450fa116214430921902a067) e10k5Z))
 (e10k5U 0xcc802a20ca40a8a26886420d08ea642058505a1d14c840b090c323a9908160c18674532102c143ca4d40c80e084) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x1b92b30992a2b118200a19084bb2a109838a1298654103273c070eca84260e2449e195040c9ce81fc0488a8250701301a087) e10k5Z)
 (e10k5U 0x3456772156176351304204321098541032654c0f30ca42860a081a6194c90414d02cc2b190a029a0378541032654a0ef0ca42860a0419e194c90414c82bc2b190a0299038754103265490f0eca42860a021a1d94c90414c42c3ab190a0298838765432104c80ff00a426068150321a6) (e10k5N e10k5Z
 (e10k5U 0x563244514654400231321087654321086431f0218490a8248621500e028) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRRRLR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0xc404ac624a8866a2042130ca46821208166158c85024101fc10c20c491182a09218854049) e10k5Z)
 (e10k5U 0x50505153325244321108765432106e839b850cc489412826026) e10k5Z)
 (e10k5U 0x562315851306212760544321096872431048c2330ce846209182661d90c8412302cc3b2190825e035876432104520706ce84a207f2260dd914840fe42c31b922881fc518736542103f88b0ce64a8207f0c61d8d49040fe14fc08e1242504c165) (e10k5N e10k5Z
 (e10k5U 0x381a9210828118b2a19084b3aa190841e8296745320183d030cea864210760a19d14c8060ec0ee0660861484c0d02a087) e10k5Z))
 (e10k5U 0x54327432566713646520543021109657120433541730ac682405f82a61d4d0804d304cc3b211881ae06986743120344070cae240866a42de158d0480be85343a9a1009a50958764231035a0cb0ce862406840e15d908c40ce4342b3a189018883875643120318870eca68402640a61d950c840b605fc04c0981902a1e5) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x291882b129b992232a1810884c329a100bde097845103267f40f12ca82640fc81a259508c05db02cc2b21018bea037845103267ea0ed0ea84620fb419a1d508c05d482ac33a18903e1038675432107a1130ace86240ea20e1d950c841c203fc08c1282909818854187) e10k5Z)
 (e10k5U 0x12b98a8b83a8b112201b2192884bb2a1900b2e1197653412063c14cf06024a8ce81e61d508c419b0344b291a00b260598754321060c06cf06024a8cc41da1d508c4172832c3b12180af90558764321059a070cea86402c024615d90c8415e41bc2b12180ad0458765432104e80ff0230460a41a0521c6) (e10k5N e10k5Z
 (e10k5U 0x5013053524435212109865432108dc07f0438851222488c1904a028) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRRRL : E19B.Tree :=
  e10k5N e10k5TRRRLL (e10k5U 0x86725356746453212453743016021098754213019c2530ea486203383261c84150c6503cc3a90a180b60698752140318c0b30ea240863180da1d5084c06689343a921880cd0c6872105431920ed0ea428602d419a1d48500c6282b43a890218c503867542130199250cea486203323219c84150c6443c33a90a180b4868675214031890b0cea240863120e1d95084c0662943b2921880cc4c8762105431908f0eca428602d11a1d948500c6222c3b2890218c4438765432101500ff006815032324) e10k5TRRRLR

set_option maxRecDepth 100000 in
private def e10k5TRRRRL : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0xa4062aaaa88846620420af0c482071f826159c84d023f037c089218489142c08a1a046049) e10k5Z)
 (e10k5U 0x1d8595c191518d5088cd490044261d8c508193034bc3211883060558763412064a14af0c86420c142615d90c8418444cabb2118830885795641032678a3f04308a124260460e6) e10k5Z)
 (e10k5U 0x537140757314573142652362140096574310249422d0ea248609183a61950c8411b064b42a18902360a5876104324840ef30a826408e81a615d0c8051902cac3a1810a320358761043244a0eb0ec8264077419619d0c804ea82ab43a18109d5038576340213b1150aec860427420e1d58d0804ec2643ab219009d0456875413203d84d0eca864206903a1d950c840bc03fc08c12829052265) (e10k5N e10k5Z
 (e10k5U 0x14cd41814144d11084c84211d8d48061048f911a242430860d01a027) e10k5Z))
 (e10k5U 0xeca86ca862eac8ce6ca4864402212eac842605f84a61d50c804bd08cbb29218817e0c9857340212f4130eac842605f449a1d50c804bc88c3b29218817d0c6857340212f2130eac680425c1261d950c804b818fc04c0a81500e145) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x4aec2c2aa20c688a686404210eac84026ed8461d94900c5db0543b2a09903b2068756143027640af0ca82640eb419e15850c09d682fc08c106290981a0520c7) e10k5Z)
 (e10k5U 0x15d90914481161c8cd158c084425d95084c16d094ba2899032d60d9765243105a41930ca68024b08265d5904c096702cc3299020aca038765421305b2250e8a2640cb54361d9490c4168863c329a0092c10987564130259a0af0ca64082b240e1d5904c095a42c33aa10982c4838765432105281bf01302a0941884c1e6) (e10k5N e10k5Z
 (e10k5U 0x19454594480d0d1080c94426158d04822104bcab2091845d119675243018a913f0428861242508a1c046068) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRRRRR : E19B.Tree :=
 (e10k5N (e10k5N (e10k5N (e10k5N e10k5Z
 (e10k5U 0x209021a1300aa19087c1092224e1062488c1504a009) e10k5Z)
 (e10k5U 0x3ab0a2a3229232a1998091084c32a1900b8e1196853421071c150cea68420e122a1d950c805c228fc08c128260641480e087) e10k5Z)
 (e10k5U 0x5647371556445646523220131087654210351c2330ca86420a28325a150c481450542bb1a010a748a8756342014e899f02304a0a41480e0a6) (e10k5N e10k5Z
 (e10k5U 0x138831aa0282aa218910823c4b1180c270174986320184d03128ec46210990a61d18c8421311438f82144309212826087) e10k5Z))
 (e10k5U 0xb2a1b01c0b1b98b192a93a120084c3aa19081ee129875432013dc2330ca684207882a6194d0804f104cb42992081e2069685324013c40ad0ea864207b449a1d50c804f688bc329a1081e10a7865342013c212ed0a6482078419da14c9004f082c33a992081c0868675324013810b0eca684207012a1d94d0804e024fc04c0a816046205) (e10k5N (e10k5N e10k5Z
 (e10k5U 0x2ce66c2462e8ac84a8064212eca84603048465d5890c060904c3b29920841a0698654321080406f0ca648210541961d90c841d681fc08c10a290981a0540c7) e10k5Z)
 (e10k5U 0xa0c82acc2a2a8868664042130c4a8620d1886619490c059d08cc32a11883520a8376254105d123e2270510860b01a086) (e10k5N e10k5Z
 (e10k5U 0x50015205545432312107845632108ca83d8498851063104a0c82c028) e10k5Z)))

set_option maxRecDepth 100000 in
private def e10k5TRRRR : E19B.Tree :=
  e10k5N e10k5TRRRRL (e10k5U 0xc82eaae8c220ca88e806c64642130ea840624788e61d50c8407f114c3a9a1008fe219876243012342330ec846204682a61d90c8408901b43aa101891d236875432101fa44d0ea684023f48561d890c048c88ac3b211881190a587643210222070cea840624728e19d50c8407e51433a9a1008fca1857624301231230aec846204622a15d90c8408841c3ab219081084387635421019047e20f00b01a284) e10k5TRRRRR

set_option maxRecDepth 100000 in
private def e10k5TRRR : E19B.Tree :=
  e10k5N e10k5TRRRL (e10k5U 0x2a31412c1bb3a281bb219389930aa0804c2a1890308a1598654231010c2930a86204c2284e6195084c043094c3aa1881082119854132061141b30ca486202183261504c0984505cc32920980860a9875341021041330ae2086420816615c40d084101bc2a189030891578654231010a28f0a86204c2244de195084c04289343aa1881081117854132061121af0ca4862021431e1504c0984485bc32920980850a68753410210212d0ae2086420415a15c40d084081c3aa1890308895876542310109290ea86204c2224e1d95084c04249433aa1881080918754132061111b0eca48620212321d504c0984445c3b2920980848a867534102101130cae2086420216195c40d084041c3ab08219070458756103420e0870eca862041c0c61d94d04083814c3b2a118805c158765421300b8270eca48620170361d94904c02e05fc02c04c583) e10k5TRRRR

set_option maxRecDepth 100000 in
private def e10k5TRR : E19B.Tree :=
  e10k5N e10k5TRRL (e10k5U 0x106c8ae4eac884c6aa8640c6422050ec2a86012444a1d9450c02484943b2a098049052876543100920704ec2a8601224609d9450c02444c13b2a09804885827654310091070e4c2a860121461c99450c02424c3932a09804845872654310090870ec42a860120c61d89450c02414c3b12a0980482587625431009047f043c202) e10k5TRRR

set_option maxRecDepth 100000 in
private def e10k5TR : E19B.Tree :=
  e10k5N e10k5TRL (e10k5U 0x6acf104a6eae84c4c68ac8ea086422130ec2a8600b84661d9450c01704cc3b2a09802e0598765431005c0650ec2a8600b444a1d9450c01684943b2a09802d0528765431005a0704ec2a8600b24609d9450c01644c13b2a09802c85827654310059070e4c2a8600b1461c99450c01624c3932a09802c45872654310058870ec42a8600b0c61d89450c01614c3b12a09802c2587625431005847f003c282) e10k5TRR

set_option maxRecDepth 100000 in
private def e10k5T : E19B.Tree :=
  e10k5N e10k5TL (e10k5U 0x2559e20959c611589c51550c859cd004e08021d950c8400d0f43b2a190081a1d98764321002c390eca860420686e61d90c4800b0d4c3b2188101619987643210024310eca806420685e61d904c800b0b4c3b20981016159876423100242930ec820640584e61d9084c009094c3b21081812118765043210341f30ec286400583a61d850c080b06cc3b121880120c98761403202c1730ec482600482a61d89040c0904cc3b08219016079876214300240d30ec428060481661d88410c0901cbb2a19080191e9765432010323ab0ec86420054725d950c0840c8dac3b218900151a58764310202a32b0ec86420044625d9500c840c8bac3b209900151658764130202a2ab0ec846200445161d9040c80a89ac3b2109801112587642103022232eca086420643d61d850c800a872c3b0a1810150d58762431002218b0ec280640542d61d8904c008852c3b120818110958761043202a0eb0ec428600441961d88500c0882ac3b10821811037965432100313cf2ca864020627615d90c8400a4e3cb2a18108189b857643120029350aec862040526615d90c840084c3cb2a0190818978576413200292d0aec826040525615d908c40084a42bb2081901493857642130021250aec8420604245e59410c840c47c2bb0a1900148e8576143020291b0aec486200423215d8500c80a45c2bb120980108a857624103021130aec208640521e15d8850c0084342bb10a018108585762104302106ed2a8642006179da550c8040c2ec3ab219080145c769543021030b70eac862400516a1d590c4080a2cc3ab2190801058769540321030af0eac826400515a1d5904c080a2ac3ab2118801054875641032028a70eac842600414a1d590840c0828bb4a821908184f8756143200289d0eac28604051361d5890c40082643ab0a0190144b875624130020950eac48206041261d58410c80a23c3ab10a18010468756214030208b0eac420860410dd9650c8400c1f3b2ca19008183d87654321002878ecb286042060ee1d950c4800a1d43b2a18810143987654321002070ecb280642060de1d9504c800a1b43b2a098101435876542310020690eca82064050ce1d95084c0081943b2a1081810317659043210305f0eca28640050ba1d9450c080a16c3b2921880102c876514032028570eca48260040aa1d949040c0814c3b288219014278765214300204d0eca42806040961d948410c0811c3b2a190800c1f8765432100103d0eca86402020761d950c840020e43b2a18108081b876543120008350eca86204010661d9500c84040bc3b2a0990004168765413020082b0eca820640104e1d9410c840407c3b28a1900040e8765143020081b0eca280640102e1d94410c80203fc11a1) e10k5TR

set_option maxRecDepth 100000 in
private def e10k5start : List (ℕ × ℕ × ℕ) := [(31,0,288317081445),(47,0,288325928805),(55,0,288326420325),(59,0,288326447205),(61,0,288326448645),(62,0,288326448720),(79,0,288451757925),(87,0,288452249445),(91,0,288452276325),(93,0,288452277765),(94,0,288452277840),(103,0,288459130725),(107,0,288459157605),(109,0,288459159045),(110,0,288459159120),(115,0,288459526245),(117,0,288459527685),(118,0,288459527760),(121,0,288459546885),(122,0,288459546960),(124,0,288459547920),(143,0,290213365605),(151,0,290213857125),(155,0,290213884005),(157,0,290213885445),(158,0,290213885520),(167,0,290220738405),(171,0,290220765285),(173,0,290220766725),(174,0,290220766800),(179,0,290221133925),(181,0,290221135365),(182,0,290221135440),(185,0,290221154565),(186,0,290221154640),(188,0,290221155600),(199,0,290315110245),(203,0,290315137125),(205,0,290315138565),(206,0,290315138640),(211,0,290315505765),(213,0,290315507205),(214,0,290315507280),(217,0,290315526405),(218,0,290315526480),(220,0,290315527440),(227,0,290320420965),(229,0,290320422405),(230,0,290320422480),(233,0,290320441605),(234,0,290320441680),(236,0,290320442640),(241,0,290320687365),(242,0,290320687440),(244,0,290320688400),(248,0,290320699920),(271,0,314372556645),(279,0,314373048165),(283,0,314373075045),(285,0,314373076485),(286,0,314373076560),(295,0,314379929445),(299,0,314379956325),(301,0,314379957765),(302,0,314379957840),(307,0,314380324965),(309,0,314380326405),(310,0,314380326480),(313,0,314380345605),(314,0,314380345680),(316,0,314380346640),(327,0,314474301285),(331,0,314474328165),(333,0,314474329605),(334,0,314474329680),(339,0,314474696805),(341,0,314474698245),(342,0,314474698320),(345,0,314474717445),(346,0,314474717520),(348,0,314474718480),(355,0,314479612005),(357,0,314479613445),(358,0,314479613520),(361,0,314479632645),(362,0,314479632720),(364,0,314479633680),(369,0,314479878405),(370,0,314479878480),(372,0,314479879440),(376,0,314479890960),(391,0,315732592485),(395,0,315732619365),(397,0,315732620805),(398,0,315732620880),(403,0,315732988005),(405,0,315732989445),(406,0,315732989520),(409,0,315733008645),(410,0,315733008720),(412,0,315733009680),(419,0,315737903205),(421,0,315737904645),(422,0,315737904720),(425,0,315737923845),(426,0,315737923920),(428,0,315737924880),(433,0,315738169605),(434,0,315738169680),(436,0,315738170640),(440,0,315738182160),(451,0,315800817765),(453,0,315800819205),(454,0,315800819280),(457,0,315800838405),(458,0,315800838480),(460,0,315800839440),(465,0,315801084165),(466,0,315801084240),(468,0,315801085200),(472,0,315801096720),(481,0,315804033285),(482,0,315804033360),(484,0,315804034320),(488,0,315804045840),(496,0,315804168720),(527,0,636495103845),(535,0,636495595365),(539,0,636495622245),(541,0,636495623685),(542,0,636495623760),(551,0,636502476645),(555,0,636502503525),(557,0,636502504965),(558,0,636502505040),(563,0,636502872165),(565,0,636502873605),(566,0,636502873680),(569,0,636502892805),(570,0,636502892880),(572,0,636502893840),(583,0,636596848485),(587,0,636596875365),(589,0,636596876805),(590,0,636596876880),(595,0,636597244005),(597,0,636597245445),(598,0,636597245520),(601,0,636597264645),(602,0,636597264720),(604,0,636597265680),(611,0,636602159205),(613,0,636602160645),(614,0,636602160720),(617,0,636602179845),(618,0,636602179920),(620,0,636602180880),(625,0,636602425605),(626,0,636602425680),(628,0,636602426640),(632,0,636602438160),(647,0,637855139685),(651,0,637855166565),(653,0,637855168005),(654,0,637855168080),(659,0,637855535205),(661,0,637855536645),(662,0,637855536720),(665,0,637855555845),(666,0,637855555920),(668,0,637855556880),(675,0,637860450405),(677,0,637860451845),(678,0,637860451920),(681,0,637860471045),(682,0,637860471120),(684,0,637860472080),(689,0,637860716805),(690,0,637860716880),(692,0,637860717840),(696,0,637860729360),(707,0,637923364965),(709,0,637923366405),(710,0,637923366480),(713,0,637923385605),(714,0,637923385680),(716,0,637923386640),(721,0,637923631365),(722,0,637923631440),(724,0,637923632400),(728,0,637923643920),(737,0,637926580485),(738,0,637926580560),(740,0,637926581520),(744,0,637926593040),(752,0,637926715920),(775,0,653961267045),(779,0,653961293925),(781,0,653961295365),(782,0,653961295440),(787,0,653961662565),(789,0,653961664005),(790,0,653961664080),(793,0,653961683205),(794,0,653961683280),(796,0,653961684240),(803,0,653966577765),(805,0,653966579205),(806,0,653966579280),(809,0,653966598405),(810,0,653966598480),(812,0,653966599440),(817,0,653966844165),(818,0,653966844240),(820,0,653966845200),(824,0,653966856720),(835,0,654029492325),(837,0,654029493765),(838,0,654029493840),(841,0,654029512965),(842,0,654029513040),(844,0,654029514000),(849,0,654029758725),(850,0,654029758800),(852,0,654029759760),(856,0,654029771280),(865,0,654032707845),(866,0,654032707920),(868,0,654032708880),(872,0,654032720400),(880,0,654032843280),(899,0,654784467045),(901,0,654784468485),(902,0,654784468560),(905,0,654784487685),(906,0,654784487760),(908,0,654784488720),(913,0,654784733445),(914,0,654784733520),(916,0,654784734480),(920,0,654784746000),(929,0,654787682565),(930,0,654787682640),(932,0,654787683600),(936,0,654787695120),(944,0,654787818000),(961,0,654819139845),(962,0,654819139920),(964,0,654819140880),(968,0,654819152400),(976,0,654819275280),(992,0,654820258320)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k5TLLL : e10k5TLLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
  have he10k5TLLLLL : e10k5TLLLLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLLLLR : e10k5TLLLLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLLLL : e10k5TLLLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLLLL
    exact E19B.Tree.all_node_of he10k5TLLLLL (by decide +kernel) he10k5TLLLLR
  have he10k5TLLLRL : e10k5TLLLRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLLLRR : e10k5TLLLRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLLLR : e10k5TLLLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLLLR
    exact E19B.Tree.all_node_of he10k5TLLLRL (by decide +kernel) he10k5TLLLRR
  unfold e10k5TLLL
  exact E19B.Tree.all_node_of he10k5TLLLL (by decide +kernel) he10k5TLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k5TLLR : e10k5TLLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
  have he10k5TLLRLL : e10k5TLLRLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLLRLR : e10k5TLLRLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLLRL : e10k5TLLRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLLRL
    exact E19B.Tree.all_node_of he10k5TLLRLL (by decide +kernel) he10k5TLLRLR
  have he10k5TLLRRL : e10k5TLLRRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLLRRR : e10k5TLLRRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLLRR : e10k5TLLRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLLRR
    exact E19B.Tree.all_node_of he10k5TLLRRL (by decide +kernel) he10k5TLLRRR
  unfold e10k5TLLR
  exact E19B.Tree.all_node_of he10k5TLLRL (by decide +kernel) he10k5TLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k5TLRL : e10k5TLRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
  have he10k5TLRLLL : e10k5TLRLLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLRLLR : e10k5TLRLLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLRLL : e10k5TLRLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLRLL
    exact E19B.Tree.all_node_of he10k5TLRLLL (by decide +kernel) he10k5TLRLLR
  have he10k5TLRLRL : e10k5TLRLRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLRLRR : e10k5TLRLRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLRLR : e10k5TLRLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLRLR
    exact E19B.Tree.all_node_of he10k5TLRLRL (by decide +kernel) he10k5TLRLRR
  unfold e10k5TLRL
  exact E19B.Tree.all_node_of he10k5TLRLL (by decide +kernel) he10k5TLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k5TLRR : e10k5TLRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
  have he10k5TLRRLL : e10k5TLRRLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLRRLR : e10k5TLRRLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLRRL : e10k5TLRRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLRRL
    exact E19B.Tree.all_node_of he10k5TLRRLL (by decide +kernel) he10k5TLRRLR
  have he10k5TLRRRL : e10k5TLRRRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLRRRR : e10k5TLRRRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TLRRR : e10k5TLRRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLRRR
    exact E19B.Tree.all_node_of he10k5TLRRRL (by decide +kernel) he10k5TLRRRR
  unfold e10k5TLRR
  exact E19B.Tree.all_node_of he10k5TLRRL (by decide +kernel) he10k5TLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k5TRLL : e10k5TRLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
  have he10k5TRLLLL : e10k5TRLLLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRLLLR : e10k5TRLLLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRLLL : e10k5TRLLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRLLL
    exact E19B.Tree.all_node_of he10k5TRLLLL (by decide +kernel) he10k5TRLLLR
  have he10k5TRLLRL : e10k5TRLLRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRLLRR : e10k5TRLLRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRLLR : e10k5TRLLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRLLR
    exact E19B.Tree.all_node_of he10k5TRLLRL (by decide +kernel) he10k5TRLLRR
  unfold e10k5TRLL
  exact E19B.Tree.all_node_of he10k5TRLLL (by decide +kernel) he10k5TRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k5TRLR : e10k5TRLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
  have he10k5TRLRLL : e10k5TRLRLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRLRLR : e10k5TRLRLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRLRL : e10k5TRLRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRLRL
    exact E19B.Tree.all_node_of he10k5TRLRLL (by decide +kernel) he10k5TRLRLR
  have he10k5TRLRRL : e10k5TRLRRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRLRRR : e10k5TRLRRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRLRR : e10k5TRLRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRLRR
    exact E19B.Tree.all_node_of he10k5TRLRRL (by decide +kernel) he10k5TRLRRR
  unfold e10k5TRLR
  exact E19B.Tree.all_node_of he10k5TRLRL (by decide +kernel) he10k5TRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k5TRRL : e10k5TRRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
  have he10k5TRRLLL : e10k5TRRLLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRRLLR : e10k5TRRLLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRRLL : e10k5TRRLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRRLL
    exact E19B.Tree.all_node_of he10k5TRRLLL (by decide +kernel) he10k5TRRLLR
  have he10k5TRRLRL : e10k5TRRLRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRRLRR : e10k5TRRLRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRRLR : e10k5TRRLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRRLR
    exact E19B.Tree.all_node_of he10k5TRRLRL (by decide +kernel) he10k5TRRLRR
  unfold e10k5TRRL
  exact E19B.Tree.all_node_of he10k5TRRLL (by decide +kernel) he10k5TRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k5TRRR : e10k5TRRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
  have he10k5TRRRLL : e10k5TRRRLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRRRLR : e10k5TRRRLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRRRL : e10k5TRRRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRRRL
    exact E19B.Tree.all_node_of he10k5TRRRLL (by decide +kernel) he10k5TRRRLR
  have he10k5TRRRRL : e10k5TRRRRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRRRRR : e10k5TRRRRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by decide +kernel
  have he10k5TRRRR : e10k5TRRRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRRRR
    exact E19B.Tree.all_node_of he10k5TRRRRL (by decide +kernel) he10k5TRRRRR
  unfold e10k5TRRR
  exact E19B.Tree.all_node_of he10k5TRRRL (by decide +kernel) he10k5TRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e10k5T : e10k5T.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
  have he10k5TLL : e10k5TLL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLL
    exact E19B.Tree.all_node_of he10k5TLLL (by decide +kernel) he10k5TLLR
  have he10k5TLR : e10k5TLR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TLR
    exact E19B.Tree.all_node_of he10k5TLRL (by decide +kernel) he10k5TLRR
  have he10k5TL : e10k5TL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TL
    exact E19B.Tree.all_node_of he10k5TLL (by decide +kernel) he10k5TLR
  have he10k5TRL : e10k5TRL.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRL
    exact E19B.Tree.all_node_of he10k5TRLL (by decide +kernel) he10k5TRLR
  have he10k5TRR : e10k5TRR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TRR
    exact E19B.Tree.all_node_of he10k5TRRL (by decide +kernel) he10k5TRRR
  have he10k5TR : e10k5TR.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5TR
    exact E19B.Tree.all_node_of he10k5TRL (by decide +kernel) he10k5TRR
  have he10k5T : e10k5T.all (E19B.rowQ 10 3 5 5 e10k5T) = true := by
    unfold e10k5T
    exact E19B.Tree.all_node_of he10k5TL (by decide +kernel) he10k5TR
  exact he10k5T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e10k5start : E19B.startQ 10 5 e10k5T e10k5start = true := by
  decide +kernel


private abbrev e10k44N := E19B.Tree.node

private abbrev e10k44Z := E19B.Tree.leaf

private abbrev e10k44U := E19B.unpack 10 11

set_option maxRecDepth 100000 in
private def e10k44TLLLLLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x3403523114566542032105486731208a2c16616440c8490a310a816034029) e10k44Z)
 (e10k44U 0x301298b8132aa232192180908423a9081b30b90e5d590c481a9c8530ac86402d5e4175483210669712cbb2a190835689261d14c805a944330ea86420d3e1298764321065902cc3b2190832980de190c4095a69870cae86240ce8c286574320168c60c33a29900b3928611d94c8416f1070e8ca6420b1c4387645321059812f10b820c4a09815032207) e10k44Z)
 (e10k44U 0x1ba302ba292919a90b3209098203c1b2900a220a0e51d94c48113d0528b0e60248568173865210444122cba3299082279125521cc4090ac8330c6a84208d224968354120469114c2bb19081e2816561d8c480f140708ec6a24081c9283756412035041c3a31a9082071521cd590840d408b8c3c083118250621c6) (e10k44N e10k44Z
 (e10k44U 0x765521624653042043132108756432107eb0343b2a18903f480d91ce14805ee243e0470851444a0c82881a068) e10k44Z))
 (e10k44U 0x2a3c231baa13329a28a118189083243a99081326094de19084098b02d0e8a62404bd2257836421025490b43aa19081304515e18d080495a2308eca642049c8987436521025a3143a1b2908128186191cd4840948a3a4560620580d00e146) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6724515265451040423321098365412073f214bb1aa1083a08921d18d4481ca0a5c82d083144228620e016068) e10k44Z)
 (e10k44U 0x2b1b82301ab1aaa108109a10843b2a1810abe80d521d8c8415d308b06e8c204a7d4185736412053e51651682244488c12838087) (e10k44N e10k44Z
 (e10k44U 0x929028aaa1a19a011086054c2c860944250620b01a009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLLLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x118c14c51040c908c841e1194c806352838c5c102b04460a8250521302602a) e10k44Z)
 (e10k44U 0x6020642a60a2a884642190d18a91821a0540c80e008) e10k44Z)
 (e10k44U 0x15d8d9159508114d4d0480c84121cd9448134a4508ec6a4209a4948746531024c024f811c2184508c12826067) (e10k44N e10k44Z
 (e10k44U 0x339a289900aa2a181108341ab9200c1550a18d49c1060a9898652530b402c04c0a816048) e10k44Z))
 (e10k44U 0x9914c55901d898d508d140c8441a5d50c840e2e090ea8c204660703697543120387812cc3a19081c1c06191d4408ce044730a8c62406fe2298746321037b10cc3b2989017580e59d14408cde286d08ae62406e142584763210362a0ac3b219081ae45161d90c840d4a2290eca6240551039736542102c421c3b2a19081970c61d8d50840a884768350430c80d01a226) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xae08c06a8a66a4824068420c90ea6420f1582658743201784c0c29ba3100bba305e1194c805dc093a855102a184a08c11834088) e10k44Z)
 (e10k44U 0x24a08c24a6a6ec684a60482212ad086240c428294875321061b40cb24298902fe90a611d4c8417d482ecb064208c4a25987543210615124c3a2990830088661d90c8414240b0eac68420b785187645321052a12e30f020c4a09819016147) (e10k44N e10k44Z
 (e10k44U 0x848caa824a60604268420e70ac82051058168735410288890e3170406a210c288681501a049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLLLL : E19B.Tree :=
  e10k44N e10k44TLLLLLLL (e10k44U 0xa3b20aa33a099283211a819084c39aa1080b688561d908c40622130c6ea84202e4c185762431015a48bb429a1008c31a61d9508c40608d10ec8a64202f46487436521014830cba32899009c1261d94d084058868f0c64a8202703187645231011e14ea1463440d00e185) e10k44TLLLLLLR

set_option maxRecDepth 100000 in
private def e10k44TLLLLLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xc240c268a862864aa0420d08ea642118d418654732018b490f11384068a1845209815032049) e10k44Z)
 (e10k44U 0x4940c841059950c84260dd50841a5482d06ae8402d294286354702169462619493423c04c0a816067) e10k44Z)
 (e10k44U 0x85941891459140148cd04c8422499d504123c82652cea82091d8187653421047c1963141284720520a81c067) (e10k44N e10k44Z
 (e10k44U 0x9940c545595184d0c9008424d91d4409fa5032e86ac20500a21975643120803054c2b1a1083c481610d5d8409e4183a83508190c310981a0320a8) e10k44Z))
 (e10k44U 0x57467543250723543321601241096754312030501c3b1a900a18160e0dd950480c0304e70ca84205fd818736542102fca23c1ab210097c505da14d0480bb22490eca64204f9038473652012d650c1bb2a10813920e1d0d94804b20c3945a0460941302a166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5266475521543033024121087654320177702ba3429900bae605a1cd50481daa458c5c0a210c2906216016068) e10k44Z)
 (e10k44U 0x2648ac4a0c6a62e284086a4210ec64820aa73057965432105e7823cb2a18902f1c09a6150c8417760330e6a8420b762198754321054902bc32298902ed509e1158c84174282d0ea68420b19116875432104f282da0d410c320640e016147) (e10k44N e10k44Z
 (e10k44U 0x553425064154143023210873654210874617412c40ca2118308640a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLLLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x3b2ab0921a1a809010833c22990846e485d920d484237183a4561033048a118320a41503204a) e10k44Z)
 (e10k44U 0x5422653531664530142321078465320171ea0c323a9900b8d30619cd50841c7143c84d092118230640a816068) e10k44Z)
 (e10k44U 0x6ca6a8c6a08ca28a6602444210eca86042a5a03678543120526911c33a2900a5d40dd960d04094998306eca842097483876543210514326a154308250620b01a0c7) (e10k44N e10k44Z
 (e10k44U 0xa0ec4c280c6aa86860244210ce8a64210a582684735201852c0ac3a3190841f42a151cd88060f9239859101a88520a414838088) e10k44Z))
 (e10k44U 0xd2159cd4dd991508cc04809044211d94804cddc872a70e82407ba429837642013c520cc3a9a1081ef85261d4d0804f1c2330eca64027060997856421030f01c23b1a9009cd24611d94c804d411306ace84205e08387436520139830c29bb210815710e1d914c804d4853d02b0829881901c1a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x139ab1b0a92a1820219090843ab218903e030a19cd50805e7143b0531033082886416016048) e10k44Z)
 (e10k44U 0x48d884d595104d500c84825d8950c4198442f0c84a260bdc348765324105ec0d60d68350889063101a067) (e10k44N e10k44Z
 (e10k44U 0x56143164240104253231084376510289660ec14c40ac21442909818816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLLLR : E19B.Tree :=
  e10k44N e10k44TLLLLLRL (e10k44U 0x22c2312a00932b191b8aa190804c190b2a00f984661950c8407cc06f0624c8a03e5217864531201f282c389923280f93061d1944c807c9133048c62a02f44578264351017a21c4a1309a80bd0a61d8914c405e846f28c42a602f41997642513017a0ae91523243801c185) e10k44TLLLLLRR

set_option maxRecDepth 100000 in
private def e10k44TLLLLL : E19B.Tree :=
  e10k44N e10k44TLLLLLL (e10k44U 0x32a3c38a1028b2a42a0333989919083c3219082852a16561d0c84032d08d0a84206e12a839387652100c34149c3b2900860a05da10c84142948b30ae864201964465842103709521cc1bb290806190a60dd9480430482d0e64802a1720b9876532100b1054c3b29900857825e619148402740af30c8a42011a039864321050a4c2b2c3a19080656126150840dc25306870eca420185824387652010c0c0cb4219082852515a15d0c84032a892b084206e129434837652100c2a1241bb290086050661cc900542e21690eca64201610a4876532010ae849cc32290804e414e6191484023206f2c68402a170937496352100b0493a4b1a9008572460dd9508402710b06eca8420118837693420150b829bca31a908058149e518d48042b8a30e6ca84201384587365421008c21b4c29a10804004e1d950c84020017981d013038544) e10k44TLLLLLR

set_option maxRecDepth 100000 in
private def e10k44TLLLLRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x280b30229a1a1a9110883b42a1890461609e158d040a2ba82b0ec86241125038674532108b0526616440c86122310a814834089) e10k44Z)
 (e10k44U 0xacce2680aa4406864a22090eca6420db70198754132069904ac3a3190834948961c5908c186242af0c86240d251457861432061888d2532390428861c01c0c7) e10k44Z)
 (e10k44U 0x1002ce064c62a4e682a480a86421086e420b27b52345638721045e9122b1c3900a2e48608c51c164f6a1690cea64208bd0a48675320145c849b242b9081c640d21cc84164f6986a86d0e4208bcc254368720145c609409a382c9ed22e11d94c8411791508eca64028b88963845721038c41a138c182c9ed14d9d20d4841178a4ce906a4028b85148367521038c21920bc182c9ed0cdda10d484117864ed086a4028b83184637521038c11b2c39a1081c604e1d950c840e3017c84d10328852038306) (e10k44N e10k44Z
 (e10k44U 0x8c2a882ac04a6a606244280b08ce6420f69415786342107d088c32ba19083f8312191d4c841fa183d04b102a18490c41a016088) e10k44Z))
 (e10k44U 0xa2cca8e24c268a8a640864210eac86420558c186735421029850c3b2a11881501621d9508c40a1871b0518c904c0a816086) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4565643421540451023321087654320175b02c33aa18903a960a1d94d0805d3b03945a0a2118310620b016068) e10k44Z)
 (e10k44U 0x2b88abb12232a3182181909084bb2a19082d281a5d590c80568c0b0ec8a6240b418287465310259ec0bc329a1082ce451e1950c8414fa0cf0ac86402aa105867354120582516c14c1882906216016107) (e10k44N e10k44Z
 (e10k44U 0x564641552551023433210783654210870a17412c218621243084c0a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLLRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x19954910ccc14490484120dd9484235a838c5c103304921182a0941482602a) e10k44Z)
 (e10k44U 0xa4c2ac44c2a8a2880666420f08ac6240e194258736402170890c3a32990838631215d8d0805c2123c44e08a144248580d00e088) e10k44Z)
 (e10k44U 0x3aa22b1228b01aa31a098110843b2a190828281a195d0c8413a9850cae864029e8c18675432014f650ec14c308260640a816087) (e10k44N e10k44Z
 (e10k44U 0xe0c6aca80a2846c8602442130a86402d09583658743120818c132c3a189041d605a1d50c84208242acf068240f350386573421082060b2c3a18903cd20d5260c841a128cb0eca864210306487654321083a30bc2b1a1083cd1161d950c841e684ba456103228460a415032188) e10k44Z))
 (e10k44U 0x1945518814dd0984d08d50c844021d518c804f1c0aed08a604278a0346738501234a909bc2b209017340dd4da10408e5182eb0c68240744927385641202a441c3a1b288119a185e0d590840b308ba8550c209413032126) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1159158914c114d00c4884421d950c841ecc0d0ec8a6240f62037863541207a8911c3b2a1083ae40e10dd94805e3983a8550c2124320941881a0a8) e10k44Z)
 (e10k44U 0x1c99804dc84950dd505500c8425d950c8419140d2eac86240c8603836754120610c143a29b1083164461d518c8418b2130eca86420aed0678436521056e81ec14c10a290981a0540e7) (e10k44N e10k44Z
 (e10k44U 0x6a46cc68a20808a246420f08ca642112d4158764312087c81f113840c92184260520d02a049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLLRL : E19B.Tree :=
  e10k44N e10k44TLLLLRLL (e10k44U 0x14985414d90115084d0c8421d194c84061892f0c8a640230c2a9865430211860e711322a45880e065) e10k44TLLLLRLR

set_option maxRecDepth 100000 in
private def e10k44TLLLLRRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x584205cd88d10d54088411a1d4c8422f212c8a70e421178a18746352108bc28e616440ac12884a0c416034069) e10k44Z)
 (e10k44U 0x2049d88c54d5d004d0950c084215d0840e57c286d08e6a420de9424738562106c0a0a3c329908356424de191484185206b08e24072be0a38674532106f4513a41b2908360285d1a0d4841ab122e6d0a8420c288354872103964631c3b2a1908374189e10d94841a08c30e6c8a420bcc437863542105e611e616440cc20a8160341e7) e10k44Z)
 (e10k44U 0xcaea62c2a86c826a4880464208e70ac2409414147865321049a84ba41b2890250285d1a0d4841269230ec8a62409586278436512049230e61643042a0580d00e0c7) (e10k44N e10k44Z
 (e10k44U 0x620c8028c6aa48248066420d06e8a420f8142478365201808909c3b229083c040e1d194c841e7895c44e1032285108a16032088) e10k44Z))
 (e10k44U 0xa2e28eca4ea8c8ca026680644212eca864206b20697654321035702c32ba18901aa509e1590c804d2a832cae426086852568754321033892343aa190099348561d90c840b7a0cb0ec864205a10586745320131e50c3ab1a10818b1461d914c840a104bc84d0620640e016186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x28b2a2a00a3298901219908342ba19083c0511e18d50481d28c598591033042884a0e016048) e10k44Z)
 (e10k44U 0xc242ac68a6c0a868a806424210eca86420c060687645320160102bc23298812ff5061915cc4096a182ed0a68240b4c928745632014f622f412c228460c4188160c7) (e10k44N e10k44Z
 (e10k44U 0x8a62c604ca68026884420cb0e864211098187436521087a30ea15440c92184260640a816049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLLRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x340543211221007548632108e4e06434a4948921851112320a21c00e02b) e10k44Z)
 (e10k44U 0x3a09b291228881202a199084bb2a19083959125d94d0481cac85d02b083182190580a816048) e10k44Z)
 (e10k44U 0xa8ee8acc82a802a64804664210eca86420ac205584763210550a0c2ba3190828c28615d8d08414c1230ea8c6420a20618746532104c622e61643082904c0e0160c7) (e10k44N e10k44Z
 (e10k44U 0x811b01a93121a2aa0099081c3aa31083f641a0d5d90841fb10d9859102b02310a816034048) e10k44Z))
 (e10k44U 0x3b028b9329308a9a29a121908021c390832a2981e1d950c8411440d0eca8640289e0565874321044d01c3aa10831a2060d961d0c480f8b04cb0e8640286581483756201408a09b43a290819a40e11cd9480502142c6f0a84206688387364520136022bc31aa1009b00961d950c8409700f945a08a118310321c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4125626055615330324421047865321075882c3b229900bee305d2194c841cf10ba855103304320620e016068) e10k44Z)
 (e10k44U 0x1891d9189595d0c840c0d048411e18d48057e22290eca6402c650937865421056881ac3b1900a31330e10dd9484199185086eca402c94c185736420163a50b9c32a10828520e1d18d4805710a2f06ca8420ac0438764352015c818ec14c40ac20981502c167) (e10k44N e10k44Z
 (e10k44U 0x2b12a1b2a0810219a89087811c40c889444a0c82501a009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLLRR : E19B.Tree :=
  e10k44N e10k44TLLLLRRL (e10k44U 0x4208aea028c8c448aa2866604210ca86420e48f037865432102458124c3b1908120c066119cc8408f48330e8c46204722197865231022901aa43b118811e6055e190c8408e22290eac64204510395736241023650c3ab1a10811b1461d950c8408c8634c2c8610540b01a186) e10k44TLLLLRRR

set_option maxRecDepth 100000 in
private def e10k44TLLLLR : E19B.Tree :=
  e10k44N e10k44TLLLLRL (e10k44U 0x15d9d4918458c9191d04d48d4c084219d50c84041308870cea42020582438675201102c0a429bb10807f489214dd88043fa4290eca64201fd0a4876532010fe84c21ab390807f30a10d59c8043f98308ce6a4201fc928467352010fe48c3a32990807c12a1d194c8043e092f0c86a4201f0327864352010f818ea1540c80e00e1e5) e10k44TLLLLRR

set_option maxRecDepth 100000 in
private def e10k44TLLLL : E19B.Tree :=
  e10k44N e10k44TLLLLL (e10k44U 0xa1b40b03aa3aa1aa18231b8a911083c321908282ca0e56190c84015d05250eac8200a68176843210505921cc2b2190802b90a609d5904014c8330e84ca2009e1198765421004f02bcc231a8802580e6190c841416306eb0c864200ad82328756410052c0cb421908282c50de1590c84015a84704eac8200a54138742651004e889c3b2a108027414a6118d44012a06e7248ac2009ca173956241004e44c13b2298802520de4c915840138c2f26ac482009c4987264531004a21c3b1aa108026095a614c904013033941a81901c344) e10k44TLLLLR

set_option maxRecDepth 100000 in
private def e10k44TLLLRLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1d900c954550c408842059d500ca2cb090c280ea65165508751604328b2946074c4c860944250620b01a069) e10k44Z)
 (e10k44U 0x2e6c84e6c0ca06c48aa864220f0a62408cbd2839675431206c9414b3a1a900b65a0661194c841b0489308ca6240d72429874352016a308cc3a1a90832581661d50c8418d40708eca6420d1c8a8376542105d041e50e820c5209219038147) e10k44Z)
 (e10k44U 0x8ecc40eaa86a486a2264280070eca84208df0198715432046510a43b12988211448a1d458d00dda228f0ca42608450c278561430376849c3b2a10822041a1d8d508410784d454a8f010a21870106) (e10k44N e10k44Z
 (e10k44U 0xc8a08c4c8a4c6a6642208210eac86420fde068574632017ef02b2b9c2100bd44859d60d0841ea225e0470861444a0c828816088) e10k44Z))
 (e10k44U 0x2a3302a19233998a322a98901083c1b2a10813f509e0d5908049f282d0ea682404f11268754321027a86423b1a89013924a1d0d944089b0c3d04b06204c0a8160c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1590dd81154984cc4108c8425d950c805d240b0cea86240e8d82876453102744c0bc2329900ba1505e1950c805c720b8c5c0460a825052130260a8) e10k44Z)
 (e10k44U 0x557464635351304524013221048736520157290c21bb2900ab630591e0d4409529230e8ca6420ac04c78643510255e18ea15440ac20c40b0160a7) (e10k44N e10k44Z
 (e10k44U 0x8c4c28642a2aa04686420cb0e862410d18287654310286ec0e9158228460c2290540c80e049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLRLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x181514c90514c08c8421d194c80635a83c44e102a2862124250581183202a) e10k44Z)
 (e10k44U 0x212a8a00a92221989910801cc3b2100b7ec064d509d841bf1852a414d420c488c21901a048) e10k44Z)
 (e10k44U 0x54641265375615154303422109765432104f3033c2329908275509e18d508053ba42f0ca864209a5068645732104e66172134148228640e0160a7) (e10k44N e10k44Z
 (e10k44U 0x200a9180188ba32b2a119084a3b29908421a1251d58c48210d052ec8a624106e2197654321083708cc32a19083ff81661914c481ffc07a436083112310a8160340c8) e10k44Z))
 (e10k44U 0x6570415266072453632043241109756432013af02cbab1a0109d680e1cd914408d9282f0c8a642072d248764531203a2913b2c1a0811d5445a15d0c804be20ab0ce862405fd0385374601231e60c339aa0901ce28a0d9d14480b5907c44e04a08c14834166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2165436621501540423321086753120479722cbb2a19083d091261590c805e74832ce8a6240f362298754321077302c3ab21900bc83061d590c841ca08bc42e083148250520e0260e8) e10k44Z)
 (e10k44U 0x653625512442136403251097635421062510c39ab210830b5061d94d08417b2230eca86420b603887632541053818e1568348418c40b01a0a7) (e10k44N e10k44Z
 (e10k44U 0x29b01b2882020a111990843b2a1900c4a81619d50c08624c070aec862051198158764312087881e9158228611182885213034089) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLRLL : E19B.Tree :=
  e10k44N e10k44TLLLRLLL (e10k44U 0x15a04958d1944d1dd50118c480c84261950c8406d40b30ac8624036a0387543201615aa1bc1b2a0900d950960dd90480662830e8a6420c2b5257863542101b2922c39b21080cc48561d8d08405a22290eca64202810548675312014081bc2a1900b0ad30e1cd9504806c9850a6ec8240330c178453210615a52c3b1aa1080d929215cd90840661430aec684202d09184765321014042c233a98900a020e1cd950480450870ec6a8420228258765432101540cf11380981502c2e5) e10k44TLLLRLLR

set_option maxRecDepth 100000 in
private def e10k44TLLLRLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4765504231233254104104387651028c6c0e516840ca22245211430832029) e10k44Z)
 (e10k44U 0x19805cdc0d59808c91550c84426194c8051bab06cb0e86420dc182658743201678c0a41bab108364508e1d9148417720708e6ca420d90a28367542105dc41e516840c8a118308340e7) e10k44Z)
 (e10k44U 0x2bb0c3b1ab289a10a2a01190843ab2189024d509e1590c80527a830eca864209392478645320149a90b43aa190824c44a195d0c481241850cae8640292cc186745320149050f1138128260540c80e107) (e10k44N e10k44Z
 (e10k44U 0xe602ce682ca6a48a8644020b06e8c240fc542487365210806909c3b229083bd40e11d8d4841fe923c44e1032285108a16034088) e10k44Z))
 (e10k44U 0x194c990d90551410c8840c841da150c840c4b030ce46a280610a486725341030251433aa10981772321d8c95040b6865945a0a30c20a8160a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x41326356160541302344210684753210776a0c2ba319083af28a15d8d0841dc92398591033082904a0e016068) e10k44Z)
 (e10k44U 0xab30a2822a919182189084c1b2a0902d9905e18d508416ca430ea86c420b9c708743652104dc30e3152384488981500e087) (e10k44N e10k44Z
 (e10k44U 0x3645245501350134232108765432108810366164304a2128308540981a029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2008caca08246421a154904b3082906380981502c00a) e10k44Z)
 (e10k44U 0x54667544150524313203210758643210724c132c3a1908391606195d0c841c7983b053086148230640a816068) e10k44Z)
 (e10k44U 0x322892b3280ab2209981a110843b2a19082a6819a15d0c48151a84d0ae86402a794185763420153448e61643082a0460d01a087) (e10k44N e10k44Z
 (e10k44U 0x38299328832aa1a218091084c192a00b42360e1d950c48215b04cb0e8642109d813867451207c081c1bb2a0903e020e1d0d948420e8c39859103288520a4150320c8) e10k44Z))
 (e10k44U 0x32baa382a0181b231192a19088821bc10832a1481e1d950c84109c0cf0ac6840284e0587654321042501ac1ba3100a0a50521d94c840fe21470ec8a4026d5038573642104145142339a9009fc2460d9d50840da9070ec8a64207c86487364520132822bc31aa10819409a1d950c8409500f98590c20a4148381c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x31290b2a099a021910a84c30aa1183e3885e19450c81f1a23a4528d1112320a41c00e048) e10k44Z)
 (e10k44U 0xeca82a20c6c4ac826a08642408f0c6a420bf912487653210658849bc32a1082b340d66190804d98187086eca420c9cc284376521065e60ba41b290831d285ce1950841421070e8c6a420bc45278365421054e21ec14c40cc20981502a147) (e10k44N e10k44Z
 (e10k44U 0x14540cd51850500c888542159d0c48227b04d06ea84211254148765321087681e317040c92112290981502a069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLRLR : E19B.Tree :=
  e10k44N e10k44TLLLRLRL (e10k44U 0xe04a8c6e04caca04ae8662864212eca864204528297654321022740cc3a291881128861d950c8408a3050eca8642044d8168745231022490c323a99081113061d4d90840880c3a4168230540981a106) e10k44TLLLRLRR

set_option maxRecDepth 100000 in
private def e10k44TLLLRL : E19B.Tree :=
  e10k44N e10k44TLLLRLL (e10k44U 0x61435853674015331356442220108763250140eb81b4baa1908074c0966190c84039e02f0c64a0281d6839675432100e9414ac321908073a0661cd908403944330eca84201a2035837642100e2a0ac3b1a10086e44561d90c84037a1470eca84201a5038537642100e260c2bb1a10086e24615d90c8403791506eca84201a4838763254100da18cb0d20c40b01a225) e10k44TLLLRLR

set_option maxRecDepth 100000 in
private def e10k44TLLLRRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x12930ab212a1a1a8009084322b9900c61505a1d50c8422f22490eca6421139038563742018b050f113840a921844a09815032089) e10k44Z)
 (e10k44U 0x10a842e8ca80ea4a6c66480221290a4602cdb9436857341206b8a1342ba1900b63504de191484180a070ce8a6402d98a18567342106a64941b3aa10830620e1d914c8059e8c30e6c8a420b80437863542105c812e616440cc20a815032147) e10k44Z)
 (e10k44U 0x84cac286a482ca86a802464212904ea6028e8a168472531047429661412826604c0a816047) (e10k44N e10k44Z
 (e10k44U 0x28380b2a8b21189a192010843b2a19084018161d950c48200406cb0e86240f71816837542107f6a0a43b298903b540e15cd90841e3943985908610c320a4150320c8) e10k44Z))
 (e10k44U 0x7562174656504156441330322109865432102d50343b2a099016961a1d950c840b43090eca8624059d828765431022ccc0bc2b21908165511e1590c408b2282d0ea864204d9068673541202bc5143b29a08116324619d50c8409c10d985902904a0e016166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xee6acc68a62408a02648420d0ea86420eb52186574321076261432ba19083ac3061d950c841d28c3a855103308260640a816088) e10k44Z)
 (e10k44U 0x3290a192280a29b31a81921083cb2a19082e4c121d8d4410950606f2ca86240b83027965431025c380cc31aa0902de88a61d50c481554072ec6a4082b69437864531205a4a13c32a18812d6505a1d4d084166228d0ea862409fd0397365421051621da0d410c320620d01a187) (e10k44N e10k44Z
 (e10k44U 0x526265453164043213210876543210875037811c2184a1143109212826029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLRRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1083232a2aa198110884239b288146d6061d18d448236a859859101a1852124308a81503204a) e10k44Z)
 (e10k44U 0x144d8d455085d591008cc8421d914c841c630486cb0e420e298148756321070c84c22b9b1083862461d0d94841c18c398590a2148290540e00e0a8) e10k44Z)
 (e10k44U 0xe62a8cac68a602ac8408644212c8ea6420a164496485320150720cc3b21900a81846159cd08053e9230ea8c64029e0618765432014de18f40ac20a610580b0160c7) (e10k44N e10k44Z
 (e10k44U 0x3028b0ab1aa209aa18111083c23298904165099e114c40a07a4290eca6420f990387465321082e6242bb1a100c102461d194c841e988dc44e102a2851092160340c8) e10k44Z))
 (e10k44U 0x842a6e2c4a6c04a688a8c064220e90ca602477e439538741203cb214c1bb21081e890661d4d0840f3c2930ec6842078e11975863120387054bc2b210818680e11d8d4840ef12308aec62406b08a8356742102ea41c3a1b29081d718614dd90840aa087d02b0831881901a186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2134561365244020431321078642105375541cbab219083e0a0a5d914c805f0d0330ac68420f7a1298654321077501c2b9b2100bd12860d9d50841cc107b033083188288681501a0e8) e10k44Z)
 (e10k44U 0x2920319029b322009a89a11084bab2190831d9125d194c409924832ec68a240c1a22968534120653094c3b219082be80e18dd504098f9830ce68a240b44a283764521055441f10b820c4a09412832107) (e10k44N e10k44Z
 (e10k44U 0x11d51944914ccc145088421d950c84228b050eac8640313981687354210890916317040ca21182506814826069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLLRRL : E19B.Tree :=
  e10k44N e10k44TLLLRRLL (e10k44U 0x3a10b22b3880ab2213a119a9900843b1a90a00e6c19a6150c840826090ec4820a62e7036984531202078134c2a1881100c05e18d485007350d2d0a864204128478624105317341cb4229890103a0a5a150c4088050330ec864023ee099876532101b5034c3b299080ca80e5d95040c87d246d0e8a62403cd226874531021d290b43aa19080f445165d8d08047522290eca6420379064876532101a481bcb2a08190fa28e19d14c480799450ce8a62043a4a18675432101e84a4abb1a1008ea24611d94c8406f10d08eca64203488398635421016411ce0e408a16034385) e10k44TLLLRRLR

set_option maxRecDepth 100000 in
private def e10k44TLLLRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x628622a4aa048686421a4560c2224450c8288520e00e00a) e10k44Z)
 (e10k44U 0x23a1b13299288209928a00439b2a10836d11a5d8d49041b6854f2ca64280db41c8765432106ea0762552412e420a418e0087) e10k44Z)
 (e10k44U 0x75675631215023235404432108765432104c6c243b29a09026360a1d950c841313030eac8620496cc18763542104c250ec14c08c190580a8160a7) (e10k44N e10k44Z
 (e10k44U 0x148448dd590990d50c004841d490c41a208c0f0eca864210620687654321082f02c3ab2190841680da11d4c84207282d0ea86421025124876532107a881c239b29084052861d950c841c300fc44e0921844a09815032128) e10k44Z))
 (e10k44U 0x323ba18ab2129a92130219018884bab219009bd81655d90c084dec070e8c6402a6e583758643120360c132bc218091b260611d8c8414dca8af0ac864206c144675843102364a0bc32299081a6491da114c480d3244b0ce86402549055687430212a481c1bb2a01095d20e1cd950804ae88b8c5c04a0a41481c1c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xd84c984195914d15008c8421d950c841e1c0db053082906290981a054028) e10k44Z)
 (e10k44U 0xb229931aa3ab021a90118a084c232990830f90a61590c80586c832ec8a6420c262498645320160d10cbc3219082b481a151d8c841761850cae86402ba0c18674532015a250f20b420a460a819016107) (e10k44N e10k44Z
 (e10k44U 0x9cd51894c84010c4d0841da150c48222b04eb0c862051118186475310287e60e915840692118230520d02a069) e10k44Z)))
 (e10k44U 0x12b82a332991a9221a908a180834b942a0812088659e09504090422724f0a8204814136872541024088c9943aa081203058e09d504090143c4484911243a01a0c6) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa8cce6aa2c884a6068424210eca86402e7605785643201732a0c32ba1900b9730615d90c841c710bd04b0861142306814826088) e10k44Z)
 (e10k44U 0x150d9150c515008c40c8841e0d950841572830ea8c2460a80688765214305201c649683145088c0981a067) (e10k44N e10k44Z
 (e10k44U 0xa205210aec2ac8686a04420eca86421101e078765432108610343b2a190842f81619d14c48217c068d0ea64210250964538721081250c3a31a9084091461d950c841c600f98590c12884a0c416034108) e10k44Z))
 (e10k44U 0x40915c19440c50950c84261cd5084118442b0ec8642087d0686735421041c5143b1a289020e19261cd50408d104d464a4e0a700a8160a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x12b12831aa218a1811084c328a1903f38461d8d48501e5859a2514d8212428b01182c048) e10k44Z)
 (e10k44U 0x263043126050254543121097635421069b10cbb2a190834c825a1cd50841a5a4890e4ca620c2d218743652016948cb43aa190834946121d498c418922290eac4620bd9098765324105920cf052a1d0428861901c127) (e10k44N e10k44Z
 (e10k44U 0x808c48caa46664a220820ca6f084031394167853421089e897412c40c861844a0c818816049) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TLLLRR : E19B.Tree :=
  e10k44N e10k44TLLLRRL (e10k44U 0xa6c648caece84a6a0c8826460242130ea8640227605876542103138c2bb42a190809b611da150c4804d304ed0a8640226581867542103138a2bc32a190809b511e1950c4804d284f0ca864022654148765321010882c33a2989009828a19d14c8044b9430aec864022589184765321010a42c3b22989009818a1d914c8044b8c30eac864022585187465321010a22e61640580b016245) e10k44TLLLRRR

set_option maxRecDepth 100000 in
private def e10k44TLLLR : E19B.Tree :=
  e10k44N e10k44TLLLRL (e10k44U 0x191dd0d194c9585144c8158d0084261d94c8402441290ec6a2401211184376521009460c239b290804a28619cd50840278b30eac864201145887463521007e294ba3128980391465d194c4801f8990e8ca46200e44986375421009e1cc3b2a19080450e21d90d48401f8652ec84a2600e43197645312007e1643b2291880390a61d950c8401a033b0528c500e224) e10k44TLLLRR

set_option maxRecDepth 100000 in
private def e10k44TLLL : E19B.Tree :=
  e10k44N e10k44TLLLL (e10k44U 0x38736571427416365342154823026501098765320103102cc3b2981081880e195d0840c0ba4ab0e8c64200592486574201302e91ac3a3189001648961d18c4080aa430ca8e420605d1558764321002c8a432a3900981744d61d90c4800b224b0ec8620405511487653102028849b2c3a108013414d961d048009a06d0ae8420605ca585746321002c52342ba100981728e15d18c4800b1450ae8c6204054a168547210302e4ac2bb21908016251a151c804c0b9270aec862400589285764310202a48c23b298810142258d61d08400990ac6b0e824004c8365874210302e32c3aa31908016191961d0804c0b8c70ea8c62400586287546310202a30b2c2390818171561d590c8400b0a8cb08e402605c5387564312002c2943ab218810151461d194c4080a092ca70e842004c4565387412002621c3b1aa1080120961d8d50480090470eca684200481587653412002409f811c01c5a3) e10k44TLLLR

set_option maxRecDepth 100000 in
private def e10k44TLLRLLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x40a8c4a22ac868a460420b06ec842115541856734120890496616440c8510a310a816032049) e10k44Z)
 (e10k44U 0x24c02e0a80646a8a8624212e4ca6820d864198654312069302c3b12a188361485e15904c81a4a130ea8c6420d14629721654305ce30e2554388418b01a01c0c7) e10k44Z)
 (e10k44U 0xab3923229a0bb181b9229908084a32b9890235a0a4de19084119d032ca8e62408ae2297836421042510c32a38901a1185661d50c84116c292f0c68402856119876532103dd034c3b299081e681611d94c840fe9130ca6e82408906287436521040c30c3239a90820b14619d4d0840d682ba436081988160341c6) (e10k44N e10k44Z
 (e10k44U 0x515263656453401043322106587431207ecc13ac3218813f46061519cc481f0985b053101a28520921901c068) e10k44Z))
 (e10k44U 0x329093aa33b120ab2ba19821908343a29900934485a1d50c8409a2250ce8a64024d0a18675432102684943aa319009331861d590c840998a5e04702604c0a8160c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x212b1b11aa8b1a0019209082c39b2090395489e14d90481cf0c5e047103218490a212816048) e10k44Z)
 (e10k44U 0x2b182a12988231a2a8091a10843b2a1810ac080d8e1d508415d308d08e6a204a6c5186745312053615691582244488c12838087) (e10k44N e10k44Z
 (e10k44U 0x2890b299232a20118990843b2a190843560a1d950c8421a302d0ea864210cd2186573421086660e9158228460c8290540c80e089) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRLLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x22a4868a008a6426421c44e10320a62144250520e02600a) e10k44Z)
 (e10k44U 0x1025251004654434331221089563421070320bac9b12083816061d94d0841bf98381530b2144290520a81c068) e10k44Z)
 (e10k44U 0x4c662a62ca8c2480a864210eca864209b8c18671543204d650ec1463241a0540c80e047) (e10k44N e10k44Z
 (e10k44U 0x30083b10ab201aa2a0919083c2a0831941e81e1d950c8420ec0d0eca864030720587654302183701c3b290821c1a60d961d0c482043050eca862050658158673402179481c2bb21810bca20e1d950c841c380fa45608a118308a415032148) e10k44Z))
 (e10k44U 0x28989229a1aa0a902190843ab211881a212a5d95084c0d1059c44a8991c20c80e046) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x46ca4c6c6a8208a082464210eca86420f3e0678654312079d01bc23298813ca50561d90c481d1207c44e092184260520d02a088) e10k44Z)
 (e10k44U 0x1c98d5914894541990c0c904415d920c841832430a8ce6420c04c184756321052e42b42ba18902f1149a15d0c841778a30cea86420b803185746321050412f213440ca21440e0160e7) (e10k44N e10k44Z
 (e10k44U 0x1210a811a2b1b2a0099086c14c40c82906290981a054009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRLLL : E19B.Tree :=
  e10k44N e10k44TLLRLLLL (e10k44U 0x11c55058c99d4cc1d158d5890084425d950c8406bc0d2c8ea624035a038376520411aaa1b29c3a0900d0509e0d5188046a282d0ea684203451468743520119e88a3ac318900bb42921d94c8405120c6f0ac84202850384753620119848c22bb18900af22a0d59d08404c9070e86ac40231c6185376421011821f412c1881901a1e5) e10k44TLLRLLLR

set_option maxRecDepth 100000 in
private def e10k44TLLRLLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1006343525403122108765432108ce2668552412cc20a418e01502c029) e10k44Z)
 (e10k44U 0x507053656458012435431221076432105867703c3b2a190837a81a1d950c841bcc0b0eca86420de2037643210585b4c1c3b2299083776090d961c841af30290eac6420cdd093857462105d681c22b9b1083372460dd590841759070e86ca420cd0618765432104ae03e6164288520a4150381a7) e10k44Z)
 (e10k44U 0x5945418144111490cc8842551c984c1221a10ae8c4620910a885764231047e4c70326264430c20a816067) (e10k44N e10k44Z
 (e10k44U 0x2a38988921932a190804bc12a1883fa889e614904c1fd429c42a4829c8418921881c048) e10k44Z))
 (e10k44U 0x54775363651065524433221401087654320131102a439b290818048921cd94804bda43086eca420600c28437652012f660b3a41a900967145da10d4804b3863c84d0a21480b0160e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2a0b2820a2932999809210843b2a19083bd81961d8d0841d9223945a0a110a320640e016048) e10k44Z)
 (e10k44U 0x32460423525100315432109576432105f140b2c3921882f464195e10c4817b308cb0e86420af1818576314205924c6911a1c4228520981c0a7) (e10k44N e10k44Z
 (e10k44U 0x19510c158c50c4088d084219d50c4821fc06e90ca64210f18148765321087081e317028849118250521302a069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRLLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x408062a8aa802646421a456101b0889114320a21483800a) e10k44Z)
 (e10k44U 0x28b28b13092929a021a190843ab2190838d30619cd50841c8143b0530c208c190580a816048) e10k44Z)
 (e10k44U 0x546135462405615313023421096754302153b01c3b290821a9c60e159d0c4814db050aec86204a6981875643210532a243ab2189029850961d90c481302070ce8a6204a1ca18476532104c241e51681182484c0d02a127) (e10k44N e10k44Z
 (e10k44U 0xca42cce8a80a6a686402420c90ea62410a582786534102826889c2a339083ee40e0dd950841f110d945a102a88448c41a034088) e10k44Z))
 (e10k44U 0x57116530707564502264343121087362015440103cbb2a19081ff81a5d950c804ff40b2eca864207f60393752106438ea1c3ab218901f9509e1590c804fe2830c8e6240a7ed258765432103f4923c32299009f9485a1d50c840fc2250e6c402a848d0758764321039283343aa19009da41561d90c840eaa070ec8420a67dcc38657431203e061432ba19009f630619d14c804f814308eca64206488387465321031621c3b22990098c0961d950c8409380fc44e04a098150322e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x272566512345064043312106873541027d090c3b2a18903e130a1d914c409ed183a855101b08320640c81c068) e10k44Z)
 (e10k44U 0xca8c4a0e62488a466a6482020af0c68240be51238765421056481ba9c32081324305d60d904818d94506eca8420a0c838764351205de196c14c40cc20941482a0c7) (e10k44N e10k44Z
 (e10k44U 0x1255134344031221509762543108a910e1568348889063408c1901a029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRLLR : E19B.Tree :=
  e10k44N e10k44TLLRLLRL (e10k44U 0x568018706255142763152430432106543210871f903c3b2a190810f81a1d950c80487c0b0eca8642043a036435210871b891a2b1c39080f1489158e1c80478a42c4628a10e3710b4867532101e2852433a99008f1424d9215c840602068ca64210e370c35436872101e2612a1b439008f1304984d1421c6e11708eca64203c48a8476532011e244b1c22b9080c020d09458c21c6e0a6ce906a4203c4526748352011e228a41b3a9080c010c90558c21c6e066ed086a4203c4327684352011e218c231ba9080c008d961cd0840600270eca864203000b87654321010403f2134288520383a5) e10k44TLLRLLRR

set_option maxRecDepth 100000 in
private def e10k44TLLRLL : E19B.Tree :=
  e10k44N e10k44TLLRLLL (e10k44U 0xb92a3293209ba310b2a22a9819084b42a1908069a0a5a114c80434d0330ca864201a6429864532010d320bb42a1908069609da114c80434b02f0ca864201a5427864532010d2a0c2b9b210086728615d8d0840339250ea6c840219c618756342100ce296606604c0a816185) e10k44TLLRLLR

set_option maxRecDepth 100000 in
private def e10k44TLLRLRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xcec4a2a6088686a204420c90ea6025169814687531208a681e915840c8a184460c215032049) e10k44Z)
 (e10k44U 0x3823b232832a10299919208882c1ba3100b6950521d94c841ac21470eca8420c35038573642106d45142339a900b572460dd950841871070ec8a6420d04648736452105c422e616440cc20a414838107) e10k44Z)
 (e10k44U 0xd809d55d91940090cc490c841921d4c8411dd0530c6a48028ea2187436520147030e90c0968230540981a067) (e10k44N e10k44Z
 (e10k44U 0x255423235410405312109756423107ca2c3cb218a903f20e21d90d4481fd069865c108b249090a23016068) e10k44Z))
 (e10k44U 0x100958dc98d51994c855104c804261cd50840ad44530e6a840256e219876341202a9094c3b21908158831a1cd50840ad244d0e6a840256d215876341202a8892c3b219081584321d18d4480a40a5e0170430c80a816126) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8acce8a0a8a2686624404210eca86402ec20585674320175cc0bc31aa0903a348a11d94c841c790ba855086184320620b016088) e10k44Z)
 (e10k44U 0x52774565461264034303212108765432105c10343b229900adf8161d518c4096a182ed0a68240b0c9287456320151022ea154308310620e0160a7) (e10k44N e10k44Z
 (e10k44U 0x622035036451542432108765432108730371138228490942285811832029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRLRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x88082a46660aa2484218c5c103302a2118250641482a00a) e10k44Z)
 (e10k44U 0x37523165646232440513210876543120714c132c3a19083896061d0d94841c38c398590a2148290540c80e068) e10k44Z)
 (e10k44U 0x23912a323b28229aa1898110843b2a19082848195e0d904813aa450ae8c64209c0a28567342014fc48f811c228460a412816087) (e10k44N e10k44Z
 (e10k44U 0xcca622ace0a426886a044212b068402d08943785643120842a1342ba189041350521d94c481ef2070cae86421050c186745321083850c23b299083e9215e1194c481e7887c44e1032484909815032108) e10k44Z))
 (e10k44U 0x1425676540262546311530321407965432103cf82439b20812984c0de5590c480f2e04d30a8642078b0198573412037f094c3b219081e1826619d0c480bec072cea84026781436847531203b2a13423a99081dd505a1d14c840ea248d0e6a8420731214876532102b481c3a31a89019f14a5cd950840b508770330430981502a1e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5945408918d495100cc48421d950c841ef40d0eac86240f76038467531027b8c0b41baa0813ca50561d90c481cba078c5c092114290981482a0a8) e10k44Z)
 (e10k44U 0x1309baa8298ab109a221910804ba31a89032690a6158d0805924832ec6a8240c3e2297854320163104cc3aa19082bd81a151d8c481909850cae86402c7cc18573641205d851720b4206460a812834107) (e10k44N e10k44Z
 (e10k44U 0x1894d949900d410844c841e1194c80624a8290eca64210fd0386745320189450f113840a92184260540c82c069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRLRL : E19B.Tree :=
  e10k44N e10k44TLLRLRLL (e10k44U 0xce424ae0c0a26ce8a0884a26864210eca408623f2079865432101f7034c32299008fb81661194c0847dc070eca620843e1437846530211c6a13c22b18090e35061d58c50087c24af0c8a640238d247854631021c690c3a9b0a100f8459e1950c84071a28f0ac8624038d128765204310f483ac3b219080ce41961d18c8046720ab08ec6042339037865310421f061c3a3298108e330a1d158c04871982f0ac628043e0a58764532011c65243aa318810e3285e14d850807c12d0eca8642038c948756431201c6493c329021887a21e15d90c8406710d0ae8c64023388585476302119c41c3a3298108aa10e1d914c8045504b0eca864202a8168765432100fa03f113809815032445) e10k44TLLRLRLR

set_option maxRecDepth 100000 in
private def e10k44TLLRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2b1130aa220189991083b42a1900c69605e1914c84234a859859086148490c22a0540c80e04a) e10k44Z)
 (e10k44U 0x15459d019d95150c8c8c900441521d8c481b1b048af06c204d8d815784631206b4913aa41b08135a3061d0d94841af8c8d06e8a402bec458673542105f613691584068a118290520e7) e10k44Z)
 (e10k44U 0xdd8c9185590548c490150c841e1590c4092ca830eac86204964c18763542104b030f412c08c190580a816067) (e10k44N e10k44Z
 (e10k44U 0x4ecea4c60a28a68864204210e6820ca501e0797654321080d034b3a9a100c06816595d0c0860340706ec8a2050158187365412080aa143b1a29084054921cd041949c020f0eca86420fed068675342017f682c32ba1810bfb40e1d950c841c100f8c5c0491182a09218854188) e10k44Z))
 (e10k44U 0x73516231245656217053404321096854321035d423c321081a96da0e5a150c480d65052b0e864206a28187653102434711cc3aa189019f88a61d50c840cb44330ec862405aa0376854321035cc24c321081a96d60dda150c480d6304cb0e864206a18197653102434691b43aa189019f489a1d50c840cb242b0ec862405a90385763421031c48c2bb2189014820e1d8d50840a2047a81d0230680d01a266) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xc6ca4c2aa0868a620684420a90ec6420ef582548763210780c0abc1b20903b148a151d8c841df183a456103228460a412816088) e10k44Z)
 (e10k44U 0x191d589011598548cd4c8050421d950c8418540d0eca86420c2605785643210610a13423a99083075061519cc841759850a8ce6420b98c175863421059c48f412c228460c8190160e7) (e10k44N e10k44Z
 (e10k44U 0xca482c022a6a08a664420eb0c8642110d8286574321087c616915840c92112228540e026049) e10k44Z)))
 (e10k44U 0x70416534635465404533222011039584620124980c9c2b2108124a096520d8804904232b08c64204820a98765421022f01ac239318091c14615d188c408e05532330a11420b01a0e6) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x45220456356545313420210976543210735034339aa1083994861d950c841c920de047051118320a40a816068) e10k44Z)
 (e10k44U 0x265025665103464503134221068754302156501aa43b188129e6055e0d904094724270eca8240991038547632105526269158228450a21301a0a7) (e10k44N e10k44Z
 (e10k44U 0x30992118b380922aa1819082c1a3390842050561d90c8421021270ea8c420fe10385437621084050c2b39a1084202460d5d90841fc1079859102b08310a8160340c8) e10k44Z))
 (e10k44U 0x1d49841850940104c9d14d0d88421d94c904101e0d0eca4260869f0579654321045b823cb2a189022ac09e5950c80513603308c6a2408924298573420140d20cc3b219009fd82661d8d0840f5c0d30ec6842074e0578645312044891343aa1900a06485619cd0804fea22b0ce864207ad065867432103a682c3b22989021c18a5d0d94840f98c358390418a816034226) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xe6eacec2a6842680864a420b0e6c8420f59218764532107e26142a3399083ec305d618d0841e8123a855103308320640e016088) e10k44Z)
 (e10k44U 0x5263127465046145343202108754216305cf834b90aa301ae7c15e5950c841a0608f2ca86240cf70289436510267b80cc1a2b08133990661950c4819cc1530ca68420c7e0698435620163f02bc21b2881339485e158d04819ca24f0ac86420c7d0678346520163e82d60e4106310a8160321a7) (e10k44N e10k44Z
 (e10k44U 0x22305424551043231078653142089a1c64564422ca212418a41281c029) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TLLRLR : E19B.Tree :=
  e10k44N e10k44TLLRLRL (e10k44U 0x22bc3ab1a3022919b3aa0b19090084c32a1900893815e18d5048049244d0e6a84022452158763410211888ac3b2190808e43161d90c80443a0b0ec6a8240248a286735420112250c2bb1a08108c24615d90c840471190aec8640221c8587463510211228f811c0c80b016185) e10k44TLLRLRR

set_option maxRecDepth 100000 in
private def e10k44TLLRL : E19B.Tree :=
  e10k44N e10k44TLLRLL (e10k44U 0x9d88d195dc951858d155c108cc8044261d90c0841dc06d0ae864200e944867543021072a1b42ba18900385095da0d04081c282d0ea864200e92486574302107291b43aa18900384895e18d04081c242b0ec862400dd0a36874520106281c32ba190803a311a1d50c0841c9870cae862400e0c275683410207060c33aa190803a291a15d0c0841c9470cea862400e0a275863410207050c2bb218900372298e1d1480418906ecb0682040dc5187365421006221bb429a0810370c61d8d5084018847c84d00b01a324) e10k44TLLRLR

set_option maxRecDepth 100000 in
private def e10k44TLLRRLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1d59590490d0d44808421d0c841962a3070eca86421179828765432018b6c0bc3229900c58485619cd084223a070e8c6a403160c185764321088e41e915840a8a118320a4150320e9) e10k44Z)
 (e10k44U 0x57630162462653325443201109675341206b5414ab9b2081369a065d58d0481b4c852ec6a8204d6a419875432106ab064c3aa190831c81a5e114c8058e40b0aec68240ce09287536410267030e60e4206520a815032127) e10k44Z)
 (e10k44U 0x2ba930a2bab00a2b20999190a0022b1c389022a489158e1c8411324290cea642085509543687120454612a1b4390822630611d94c8410a912ce906a4208545176843521042a18b2c39a1081c40561d950c840e201bc84d101a8852034146) (e10k44N e10k44Z
 (e10k44U 0x623652351424403121508763542107f510c3b29a1083e31c21cc995041db0c389590d22124188c1502a068) e10k44Z))
 (e10k44U 0x7655814766104251445330322109865432102a30343b29920815061a1d950c840a7b090eac6824053d8287654310229cc0ac3b2190813a41a195cd0480a29850eac86024524c186754321028a5243b29a08114928615d90c8409a10db0530260640a816166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xd1d949d8915040c04cd0841e5950c841d2e0912ac68240e970279654310274d80cc31aa1083a4891e0d914481d228568350430c2260640a8160a8) e10k44Z)
 (e10k44U 0xc2ae24ac64a8c02a4808664212eca86420b1e0697654320158d02c33a18a812c55161d950c841622890eac86204b0d4186745312058491343aa1908298419e1950c8054da0b0eac86204b04c18756432014d422f1138148250520e026147) (e10k44N e10k44Z
 (e10k44U 0x191550d14d4d0c084488410de19440a1b302f086ca2410d86287654321086c0e6915824889188450a21480e069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRRLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa06480820286aa46421c44e10322462122248541283800a) e10k44Z)
 (e10k44U 0x8ecce42682a442aa068642108eca6420e2184847563120710c143b2298093874861d950c409c3a23a4560448c42a0580d00e088) e10k44Z)
 (e10k44U 0xac20a482e2a8cca68468064212eca86420a02057846532104f4a0b439aa10827e485a1d50c8413320b0a8ce64209c8c18756342104d428f2134148230640e0160c7) (e10k44N e10k44Z
 (e10k44U 0x6036031620545431221087653421084508c3b2a1908425825d6190c40a120e30eca68421068708743652107c830bc231a8903cb1461d90d4841e5863a1548cc20a418981502c0e8) e10k44Z))
 (e10k44U 0x2513680165375464225314321008765420133a121cc1b2a0901d990a60d950840eb48330c6a84207522498735421039b10cc2b1a0901b884a61d94c840bec072eca84026741437836541203b2a13c1b2a1081d6505e18d50840ea248d0e6a84207352178563412037089243b2990817d40e1cd950840a4087c41e0430981502a1e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x339922aa9320903021899084bab218903d390a5d950c409e74832ec8a6204f322198754320176f02c3ab218903d130a1d950c409e4183c42e081948260540c82c0c8) e10k44Z)
 (e10k44U 0x2b23293a82120b191a99208083c3229900b1d8161d950c8418e406d06ae8402b3d4158763421062e891c3b2a1082a840e18dd50805729830ae6c8402c50a183765421053e41f11382484a08c15032107) (e10k44N e10k44Z
 (e10k44U 0x2402450515423321087635421089b10e854a35082906320640c81c029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRRLL : E19B.Tree :=
  e10k44N e10k44TLLRRLLL (e10k44U 0x115cd1588559210d5994c108c084425d590c8406fc0b2ae8c624037e0383564201717291b2c1ba0900dd4891a0dd448067a430a68c420e2e5156857342101ba8a24339a9080cf44521d94c8405d2126eb0c84202890535768412014481c23b1a9080c524611d58c4805711306cae82402688387436512018a30c3a3299080ae12618dd508404d08b0ae6c82402342387563421011a0af811c1482901c265) e10k44TLLRRLLR

set_option maxRecDepth 100000 in
private def e10k44TLLRRLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x7525106564434350122108743652108b830e616440cc2284510a816032029) e10k44Z)
 (e10k44U 0x65046031534457322532014108765210346dac1b243a98903726090de1948419e302906eac420d69413687452105e081c239b290835a2858de150841781070e8ca6420d48497864352106a418e516840a8a11831034127) e10k44Z)
 (e10k44U 0x51474624536153654330122106857341204a0a1342ba1900a5250619d14c805299430ace684209349287645320149230e61643082a0540c80e0a7) (e10k44N e10k44Z
 (e10k44U 0x18094d45188011950c848c41921d4c48202304caf086205009816874531208009142a3b18813dd3059d60d0409e60a3a456101a284608c148340a8) e10k44Z))
 (e10k44U 0x195195d0c95084090dcd580c484261950c804cbc0b30ca8604265a039762413052c2c2c3b2a19081956125d4d08058b4b070eca8624065182876543102326c0bc31aa081192485a1d50c804b220ad0ea860425ad0378634201532261c3b2a189019030a1d914c408c79830cea684206309486754320128c42c33aa181094a20de0d950480ae087a8550320640c81c226) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x28b10aa28229929019892083c2a31900bc081520d9d4409d12839859083122310a816016048) e10k44Z)
 (e10k44U 0x58950d5145d194058c0d0884261590c8417ec8530ac86402bea419875432105e5124c3aa1900ae088661d90c8415840d0ce8a6402b48a187563420158c28f20b420a620640e0160e7) (e10k44N e10k44Z
 (e10k44U 0xa8ca6a428a082084664210cea8624110582685734102882c0e5168406a2148250620b01a049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8aa82122819899087113840c9222450928260861503200b) e10k44Z)
 (e10k44U 0x8644824286ca0ca86421c14b0b2086188540b01a008) e10k44Z)
 (e10k44U 0xaecec824a48a8a406860264212eca86042aaa03867453210552c242ba318902a8609e0d95040947a82f0ca68204a69116875430214d081e5168142230680d01a0c7) (e10k44N e10k44Z
 (e10k44U 0xca640488684686422200ea90c64210b9c028716453082290b94320829c112321c9058c16088a58552332228510921c00e088) e10k44Z))
 (e10k44U 0x1ab093a3290201921a19088339422980a18701da0950c410c340ed08a642085184482675310400a0bc318aa1020d4c1611cd840904a290e6ca2804834c88462573014005142ba318902092321d950c084fa83985523320a41480e146) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa8eac688ca4a2c6064284210eca86420fc6068765432107e102ac3b1a1083d444611cd94841e3143b0530c21842a06416016088) e10k44Z)
 (e10k44U 0x6024375024653354101423210974635120665214c1ba290832e90661cd5084181c432f0c86420cae0997863421057b02c2a3b189033130a10dd948418f98308e6ca420b58a187643521059618f20b4206460a813034127) (e10k44N e10k44Z
 (e10k44U 0xcac288a40a6606a424820ce70a84211494137856412088081f213440c92188450a41881a049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRRLR : E19B.Tree :=
  e10k44N e10k44TLLRRLRL (e10k44U 0x1591c4d4c849950d19d89410c8416609d8c408c4432b0e4c62046211985762310231049b4293a08114444e195c90408a212c704ae820450a183675241022844b4193aa0811418618dc950408a0a3e0244490941e00e126) e10k44TLLRRLRR

set_option maxRecDepth 100000 in
private def e10k44TLLRRL : E19B.Tree :=
  e10k44N e10k44TLLRRLL (e10k44U 0x246158051474650465120423332108654321070f581b43aa1908079c08a6195d0403be032904cea201d2219846275100e908cc3b2a1080748165521cd84035c0664c90ae201d1813628457100e8a09b2c39208074424a1d518c4035a07068a4ec201bc918375642100de42c2192bb0806f1861cd9508403788b2ac6e48201bc299657324100de0cd909a1442901c225) e10k44TLLRRLR

set_option maxRecDepth 100000 in
private def e10k44TLLRRRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x80a406228caca8646420cb0e8642116d846587431208c8c16915840c88912310a816034049) e10k44Z)
 (e10k44U 0x5202e0302ca486ca86421302a684c0d164198654321068b01bc289a310345485e1590c481a2a0b0ea62c840d149187546132068a44e3152384340a81901c0c7) e10k44Z)
 (e10k44U 0x30812a128a002322a1998910843b219082a44c0e1d950c84121e050eca8642090b0198653421048320cbc2a118823980dda0d4904120b02d0e8a64208e50387653421048060d30b2144290520a81c107) (e10k44N e10k44Z
 (e10k44U 0x260530136244435430221104873652017fc90c39b2a1083ec3120dd590841dd10bc44e1032285108616032068) e10k44Z))
 (e10k44U 0x2b213021aaa32293a8a118981084bb2a1900979815921d4c840bb304c90ea64025d1816874532102de91343a2990096848561d90c804b022290eca64204f5058754632102d83143aa319009651861d590c804af0a3a4560620580b016146) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5316254213601520434321086754320177302bc2b218903b550a19cd50805d0943c44e09210c248540e026068) e10k44Z)
 (e10k44U 0x1590495c94054594cc80d108421d950c84178c0d0eca86240bc2035873642105a690a3c32989029440e1d158c841729830aec68420b0c917486531204ea41ea154308310680d01a0e7) (e10k44N e10k44Z
 (e10k44U 0x663540564135143220210683754210876a17412c40c86182320640a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRRRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa4cc0288686ca240421a4561033048a118320a21483400a) e10k44Z)
 (e10k44U 0x3b2bab1a08819188122190843b2a1810b8d60a1d94d0049c6b03b0530520a2250460b01a048) e10k44Z)
 (e10k44U 0xe48a6c84ca60a68a8226404212ec6a8204a0e2198653421050b0a4c32a1900a8682611cd944093c1430e86ca2049fc618746352105002a7809c20a46094130260c7) (e10k44N e10k44Z
 (e10k44U 0xca24c8c0c4a646864a028210c8e6a20509981685734102824889c3ab21083da40e19d50c84210119a456102a48610a814834088) e10k44Z))
 (e10k44U 0x2cac4a826a048a64c2086421290ca64207b6816578413203bec432c3a19081bb6090a1d944c0c4b02b0ce842607010c8576214303a04c42bb121881a424a1d94c8500d1839a8454720921880e106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2b232028a2b2998981110a043b2a19083e781a1d590c481f34070ace86240f518278365410278ea0a43b2990839940e15d90c841d190d8c5c092112290981502a0c8) e10k44Z)
 (e10k44U 0x451153676054544763230121087654321065b033c3229900b2d81561d8d04818f2250ae6c8204c78a187465321058826711382484a086150320a7) (e10k44N e10k44Z
 (e10k44U 0xca4c88aa206606a248420f0c6a82411452247865321088081ea15440cc2184320620d01a049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLLRRRL : E19B.Tree :=
  e10k44N e10k44TLLRRRLL (e10k44U 0x1948055080c8159504d0c84261d948c407bc128f0c4a6203dd117496523011ee4544a3129808f714a1d94c904083070b30e4280630c1a8657214301860ce454a2987080e0e5) e10k44TLLRRRLR

set_option maxRecDepth 100000 in
private def e10k44TLLRRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa628a68a608644a4221e047103212511182a0941282600a) e10k44Z)
 (e10k44U 0xb12812b3200aa0982191084943b228837da054e1d90841bdb03a442483168450a21181a048) e10k44Z)
 (e10k44U 0x11591948941d4518c9004cc8415e0d90805322430a8ce64209a0c18754632014c430ea1543042604c0a816067) (e10k44N e10k44Z
 (e10k44U 0x1d90c480d514150c48842195cd08420ab8106eca842104582873645120822a243b290a1840d4621d4590c82039c190d1929122248681500e0a8) e10k44Z))
 (e10k44U 0x18e0519d8d45054c19489008d0421d950c840e1c0d0ae8c642070a0557648321036490c2a3399081af30611d58c840b010ad0ae8624066c5268574321033428c33aa19081930c615d18c840a784bc84d0a21440e016126) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x3273016125432515440321087564312078b01a42b1b9083b44452195cc841da213b05308310a290981a054068) e10k44Z)
 (e10k44U 0x22b22b1918290aa0190a084c312a188313885e1194c4816c8990ec864a20c30388765431205e80e6a145348849223100e087) (e10k44N e10k44Z
 (e10k44U 0x46ac224a626080648a420e8d0a64211098268735420188a90e317040ca210a2886416016049) e10k44Z)))
 (e10k44U 0x33abaa0b10aa1b309aa2198110843b2a190812b611e158d048095b050eca862044a981785634120252a13c231a809128505a1d50c84093a190eca864204a4a487645310225050c32b9a09012724a1d914c408930c3985902a0540c80e146) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x3299aa08a9328aa0211990843b2a1900b9f8161cd950805cb983d04b0a2118310620b016048) e10k44Z)
 (e10k44U 0x233b2a09802329919190a28843b2a19082b8819921d4c8415bb04cb0e86402ad581843756120546616a1542184a08a11834087) (e10k44N e10k44Z
 (e10k44U 0x100ab1180981218aa190866121282661061484c0d02a009) e10k44Z))
 (e10k44U 0x12b3888129b3aa228a1921810843b1a88121f790e61194c480ff485308ac60247f6418736512043ef12cc32299081fe89261518c408fec4330ca864207fe149856431203ff094c3b299081e1816619d4c480f0c072ec6a20487dd437846531203fca13c22b18091fd5065cd944810fba4af0c8a64207f9247854631023fa90bc32a19081ff451e1590c480ffa2490eca6420785054867531203c281c3a32989018e10e1d914c840c704bc41e043098150322c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xaa8648eca2c80a606824420d0ae86240f89426847531027dca0c2a3b18813ea3060dd950841d590bc84d101a48510a80c81c088) e10k44Z)
 (e10k44U 0x217201041650354543221097625341069310cbb2a190834b8161d9490c41a4a230ec8a4620d2d0986754210369438c3b29a1083451c21cc9914416c0c32e6c4a820b605197632541058a18e854c348418981502c127) (e10k44N e10k44Z
 (e10k44U 0x85d4498151510cc84084219d50c8062ac0b0cae680431560363874510288cc0e317020c491182a09218854069) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TLLRRR : E19B.Tree :=
  e10k44N e10k44TLLRRRL (e10k44U 0x1b9232b9ab0a202912a31b19809084ac3a19080a5a121a5cd048052d052b0e862042a68198574321014b2244b39a0900a590a615d0c40854c8330ec864202760c65874321014ac22b4b9a0900a5609961d0c40854b02d0ae864202954459673412014aa1342ba18810a950561d90c8404ea18eb2c682402749279563412013a296607404c0a816205) e10k44TLLRRRR

set_option maxRecDepth 100000 in
private def e10k44TLLRR : E19B.Tree :=
  e10k44N e10k44TLLRRL (e10k44U 0x192150dd81908dd5d0c9945084d484021d5084c183140f30ca86420186069865432100c102cc21b289006080e1d94c90402fb0d308642a0c115858675432100bcc24c10a182b04560e190dd44802f304870eca420175818715240360b491ac21bb090055489214dd84802a2430e482a60c1690d5876432100aa86243b299080544261d4d048181520e70ae8c42012d06386745210086829c22b389004340de145080d82d1870a68ce240154c28435671200a860bc212898305a256159cd08402a92908ce6a4201509178351420605443c1bab210804b21a0dd9508402190b06a8ec24010c838746532100a024bc1a2b09003d10de190d4840280630e86ca2400f42378563421007a0ac3b2a190803d0361d950c8401700fa8550320344a4) e10k44TLLRRR

set_option maxRecDepth 100000 in
private def e10k44TLLR : E19B.Tree :=
  e10k44N e10k44TLLRL (e10k44U 0x1d9505814c510c05d894d8950c8840a1c59410c1024850e2ca8060812228716543004090943b0a821820450a1d85500c1022450ec2a8600811128765104304086143b28a01820428a1d9450c01021304e2ca086080a4827165403040514138b2a1802028609d85410c1012904ec2a8060809282761543004048c13b2882182023209d94500c1011504eca286008089872165043040324390b2a0182018a1c85950c0100c30e4c2a086080548726154030402943930aa180201461c994410c100990e4ca28060804a87265143004024f811c40e363) e10k44TLLRR

set_option maxRecDepth 100000 in
private def e10k44TLL : E19B.Tree :=
  e10k44N e10k44TLLL (e10k44U 0x284133bc228b31023a83b4289221991884c39b290800c88a61cd948040644330ec6a4200321298763520101908cc3b2990800c82a61d94c8040641290e6ca4200312248736520101890a43b1a90800c44921d8d48040622290eca64200310a48765320101884c239b290800c28a11cd948040614308ec6a4200309284763520101848c23b2990800c22a11d94c804061130e86ca4200306287436520101830c3a31a90800c14a1d18d4804060a30e8ca64200304a87465320101824f801e00e303) e10k44TLLR

set_option maxRecDepth 100000 in
private def e10k44TLRLLLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xb2a8b2119a189201083a4329900c52605e0d9508062aa8290eca64211150385736420189450e616440a8610c320a415032089) e10k44Z)
 (e10k44U 0xaea8420eca644c6a86402820d040a682ed76078765432106b9033c322990835b8161d94d0481ad40708ca6e042d6581687543210688861c32ba1082e5416118dd44819b14306ec8a240b40838765432104a003e61642844a0c815032147) e10k44Z)
 (e10k44U 0x2c0a46ca4a2646a28886402084ce610a286188426785301430c1231381ac0a18541189d600c50c288b0ec486208a5125786421304528643b10aa01a090ca19c94410d0485990d29251c00c80e106) (e10k44N e10k44Z
 (e10k44U 0xc82642ca60a8688062a4420f08ca6402fd1418645732017be60bb429a0903de24a1d158c841cf88bd04b103228460c418816088) e10k44Z))
 (e10k44U 0xc6e6ac2e8a664cc8aa8644082208ac70e4204bd2247836521025c90a433a990812b42550da1c84097984e870ca4204b8c184765321025644b3a41a90812b145da10d484095863c84d0a21480d00e106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x29b22a980b218aa021911083b2c1a09039b309da150c841cd949b053103302260640a816048) e10k44Z)
 (e10k44U 0x8a64a8ac6a864402064820f06ca8420af1418756324105402c619703244288c18816047) (e10k44N e10k44Z
 (e10k44U 0x10256545414334031221078564321086580d3121304b2142288540b01a029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLLLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8a68c420820a4866421945a102b04a2118310620b01600a) e10k44Z)
 (e10k44U 0x6201455246454433301221079653420170380cbab21908381a0a61950c841bec073233091182250620b01a068) e10k44Z)
 (e10k44U 0x15d9d848d499444091010cc8425d950c08537c070cea640829b9438765431204daa143b29a08126d505a1d50c085312070aec8642096c838756432104b221f412c188188540b01a0e7) (e10k44N e10k44Z
 (e10k44U 0x38ab110a3229918a1a801082c1a33900c1750561d90c8420c21470ec8a420fdd0385437620182e50c2b39a10841824a0d9d50841fb9079859103308310a8160320c8) e10k44Z))
 (e10k44U 0x2a422bbab298b099210192084c312a1881ba885e1950c480e3a0b0e4ac86206d0c187652431034248c3b29920819d0e1e188550c0b4863a8518d10c80b0160c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2b08b992b2a2821821099084bb2a19083c981a5d950c481e44070c8ea6204f1d4187645312078c9143b2a19083b541a1d950c481d9207c44e061148260520d02a0c8) e10k44Z)
 (e10k44U 0xca8c6ca844a648068a0642220aec906240c392236785421052c81baa34189030d309961d0c40970922c70ea8420a04838765432105c41a6a15440cc20c20d01a0c7) (e10k44N e10k44Z
 (e10k44U 0x119015491584cc084d084151a1cc84220b02b0ec684211151185736421087e50e516840aa110c320640e016069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLLLL : E19B.Tree :=
  e10k44N e10k44TLRLLLLL (e10k44U 0x115d854dd20d1d841558c488c0850261950c84065c0d30ac8624032a03876531042192a1bc1b2a0900c8509e1158c40863a82f0c6a84203192478635420118a90bc2b1a0900b544961d90c8404fa0c90eca64202790378653104219261c39b2a0900c830a1d158c408639830ec6a8420318a487635420118a50c3ab1a0900b524a15d90c8404f90d08eca64202788387365421011221f11380981502a265) e10k44TLRLLLLR

set_option maxRecDepth 100000 in
private def e10k44TLRLLLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1d8815885890d0d8540841a11d4c84232282d0e8a642116d214876532108a281f113840c8a1845209815032069) e10k44Z)
 (e10k44U 0x438092b011a109832a190843b2a19082cde055261cc841baf00930ec6420d330249876213064780ca433989034ca125219c8c4191d02a8d0e2640d3188546873210646c0c70aa1c42484a0981c107) e10k44Z)
 (e10k44U 0x215051452405052433121087643502147e1a619492c2620540c80e027) (e10k44N e10k44Z
 (e10k44U 0xe0264cc06a84a68a802642126eca8420fe2849745362107fd08cbaa319083fe8265d950c841e2c0db033082906290981a054088) e10k44Z))
 (e10k44U 0x19d5944dcd1995010914c8840c421d950c840c340c90e6ca2045fd2184376510230660b23c1a89016824a1d194c840b4099a8550c20c40a8160a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4eca26ac8aa6808806244212ce8a6420eee84967453120775414b9b2a0903b090a6194d0409dbc23943a083142228640e016088) e10k44Z)
 (e10k44U 0x18949598151500cc50c88425d8d508417bc42f0ca82640bd90987653412058a1a6894c344428d00981c067) (e10k44N e10k44Z
 (e10k44U 0xca4406c02a802688464210eca864210f606876543102878c0ea154218490942286811832049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLLLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x32a8221a1a908910821bc32900c6d605e10d94842370c5a45610324889188450a21483804a) e10k44Z)
 (e10k44U 0x29190b1aa180a90822a1908433aa190839061219d14c481c8305a45604488c1504a0e026048) e10k44Z)
 (e10k44U 0x150d159508c5014c04c8841e19490c41482430eac84260a40c187643251051230ea15430c260640a816067) (e10k44N e10k44Z
 (e10k44U 0x271064563425430121087365421085920cc32a09904238261cd9508420d08d91528e420a418e016034068) e10k44Z))
 (e10k44U 0xa6c82e4a2e664ca024ca80864210c8e420a6626239683742103cf114b41ba1009ef8861189c414cc4c2730ce6842079e129867342013df08cc3b299081c582a5961d0840c44070ea8c40627b4938476352103a849423b1a9009ec24611d58c840d711506cae84205e4838576420313da31c3a1b29081d418a1d0d94804f60c30e8ca64206b84a8637542102f221c2b9b210815808e1d58d0840ac027e0270831482a01a286) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa84aca840c84a6606822420d0e6a8204f99218754631027b060bb429a0903d3249e0d950841d308ba855101b08310680c81c088) e10k44Z)
 (e10k44U 0x58901595905490d48cc0490421d95040c98950728eca6240ca28294576310265740cba329908319912591d4c4098c4832ec8a6420cb224967453120653114c3b2990828680e15d90c4816e92508eca6420a74838675431205bc19630f020c460941482a167) (e10k44N e10k44Z
 (e10k44U 0x1134536520540432132105863742018a490ea15440ac1188310680c81c029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLLLR : E19B.Tree :=
  e10k44N e10k44TLRLLLRL (e10k44U 0x519d5451a01c8591d50d88cc84021950c841c64e0ad2ea864204370486325401719381b4a1ba89010dc08e61d9484084e030a4c6802e3ea2398437612020b114c29bb09010088614d09841c7d41b30ec864204160c98765321020104cc33a29080d781661159c4806bc072ac48602e3e94358346712020aa1241ab3890100506550d8841c7d22ab0ce6842041514486735210200889c3b2a1080d7414e151d84806ba070e8ca64203a84997345612017e21cbb21a9080ea0c61d0d944805f8472eac684202fc1587654321017e06da0d410c32034365) e10k44TLRLLLRR

set_option maxRecDepth 100000 in
private def e10k44TLRLLL : E19B.Tree :=
  e10k44N e10k44TLRLLLL (e10k44U 0x50656246312462405135432109876543100b701943ab209805b416095d850c02d912ea50c820616c465782614030b6154bc31082185b0721d950c8403301ea930e420613c0e98547213009e06b42ba118804f02e19d50c8402780fa4548c90e2164) e10k44TLRLLLR

set_option maxRecDepth 100000 in
private def e10k44TLRLLRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x18d04c150150c88844211cd9484231308f0c62a841165308736514028b2646835143885122320a41480e069) e10k44Z)
 (e10k44U 0x6550436523145243201109726543106dd20cbb29218836d8461cd949041a48950eca64820d84388762154305b218e45463a0849063202c0a7) e10k44Z)
 (e10k44U 0x10b9b2831928ab1000a2199084a3b29900a39a065d18d48411cc8508eca64028e581874635210472a163072114288460b01a087) (e10k44N e10k44Z
 (e10k44U 0x92909aa22982180910844a31a8903f290661914c841f944386524f0222448a81500e048) e10k44Z))
 (e10k44U 0x7145712463125436265330245109765432102b5033b41aa090153489e194d0840a9a290eca862045650968754321027e834239b289014728a1d18d4840a38a9e047046094128260e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xaf0c68a80484a2a028664212aec86240ea28296753410275740cbb29a1083ad9125d950c481d64859839083128308540981a088) e10k44Z)
 (e10k44U 0x12525153146504340322109864532105b510c2bb219082d9605a1d450c8164a230cea82640b60a886735421054050e19682c4248680d00e0a7) (e10k44N e10k44Z
 (e10k44U 0x329102a1aaa08a18119087811c20c52124308980a816009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLLRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xac8248c6660ca2844218c5c103304a2118250681482600a) e10k44Z)
 (e10k44U 0xa4c2ac64a8a22a8804664210ce8a6420e2982684735201714c0ac3a3190838842a151cd8805c412398590a2148290520e00e088) e10k44Z)
 (e10k44U 0x94d0585814c8d1455010c8841e5950c84141608f2ac68240a0b0279654321050380b42b9a090276509a15d0c4813ea82d0ea864209d9246875342104fa90dc0cc10c260640a8160e7) (e10k44N e10k44Z
 (e10k44U 0x455d958c410950d0d480841e1158c40a09282d0e8a620506d214876532107d081c3a3299084203121915cc8060a183c44e102a2851094160320a8) e10k44Z))
 (e10k44U 0x8ae2a8c820aae48a6c8620642410eca8642079e068765432103cd01a3c31a9081aa44921d58c804ed2126f0ca84205d1034876210533be61c21bb29081d230a1519cc804ee1830ae6c840272ca17386542102a641c3a31a90819b149e0d950840b4087b0530c20981502a186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5194c955919140c0d0884425d914c481ecd052eac86402f6a819865342107ad0a4c2b219083bb81618dd50805e4183b03308314829098188160a8) e10k44Z)
 (e10k44U 0x1588415d458c9950d050c880421d950c80592c0b0eca86420c92035837462015d4a0a439b2900b16484e1d91484151207086aec402b40c183756421055242f11382285108c160320e7) (e10k44N e10k44Z
 (e10k44U 0x4c95184d014c10944c8425d194c80625c832ec8a64031322197654321088901f10b820a61148260540c82c069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLLRL : E19B.Tree :=
  e10k44N e10k44TLRLLRLL (e10k44U 0x32c3091b828812033991b228a190843a19082b0f681e61950c8407ac0d30ca864203d2059865432101e701c3aa190b00f261a615084c1858b0b0eca864203c58498432105611ec1c3b2a19080f0609961d0c80477b032ca64208e311436857342101dca1342b9a1008e450561d90c80471a130e6a4208c1c1075876342101b2832c3b1a1080c641561d8d084064206d26a2408e310a38675432101dc51433aa19008e4286159cd080471922f0a62408c1c0878567432101b24342b3a19080c6216159d0c84064106eca8420703b4638765432101d8313c21b29080e21861cd91484056086f0c6a84202b0238765432100f803e61640a816034405) e10k44TLRLLRLR

set_option maxRecDepth 100000 in
private def e10k44TLRLLRRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x26040246884062864218c50321304a09c8188540b01a00a) e10k44Z)
 (e10k44U 0x1210563346254243201107926451306ed20cbb12a1883768861c9584d017a892f0a42c860bd4318765214306220ce25463c0829062a0540a7) e10k44Z)
 (e10k44U 0x75657626145436445303122105487631204a4c122bc1b0812526055e0d9084128244ea708c402940c18743652104a23269158228460a41480e0a7) (e10k44N e10k44Z
 (e10k44U 0x81a93b01329920a282190849bb2a1083f6a066114d88420242330a8c64210120998436521078b01c21bab1083d130611cd94841e8943b03308290c290981a0540c8) e10k44Z))
 (e10k44U 0x49d5909450c558148c10c84261cd50480c8c42d0ea684206451187465321034e60c33aa099018d225da550840cd10e30eca86420674708753641202d230cbab1a1081691461d90d4840a1863a4528d10580d00e126) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x15d0d9500d194c480904c841a15d0c481e0a84d08ea6420efd4175846321075650c2bb1a1083b72461d518c841d30c39859101b082a04c0d01a0a8) e10k44Z)
 (e10k44U 0x72156321465344043503122108765420315eb41cabb21890300a0a519d4c40981d032ec8a6420c1224967453120603114bc3218902b280e151d8c4096b18306eca82409f4838754632105ae326a0d420c4a0941881a127) (e10k44N e10k44Z
 (e10k44U 0xac628a0664c8026a48420cb0e684211018186735421087c50e616440ca2124310580a816049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLLRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x28686aa04042421c44e10328292224611424a0981503200c) e10k44Z)
 (e10k44U 0x4215636642561240543321098654321072d214c32a19083959061d8d50841ca0c3d02b083188190580a816068) e10k44Z)
 (e10k44U 0x8aee86ca8068ca624804264210eca86420ac60386753201455ca1b42ba19082ac509a11d4c84154a826f0ca842097d0375846321051a50c2bb1a1082992460dd950841339070ea8c6420a28618736542104c621e61643082a04c0d01a147) (e10k44N e10k44Z
 (e10k44U 0x2486c824c642ca8064218652530b801a0540c80e008) e10k44Z))
 (e10k44U 0xad024ea4a28cae602c864860420ca86420f08020787654321045f0343b2a190822e8161d950c84116c06e8c6420b06f143684735210446a12b9c231082025051e194c840fd2126f0c8a4206cd0347361205837851c33a29908223289d60d9084101142e8d06a4207e89173685421036641a1bb1082c1e018e1d950c8410d0c4f086ca4207c86187364521033821bc31aa10819c08e1d950c8409800f98590c20a816034286) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x18d51d8c1490c50810c5484161cd90841ef2428f0ca6240ec5038546732107d660c2bb1a1083cf245d2194c481ce107a855103308310680d01a0a8) e10k44Z)
 (e10k44U 0x172653751041654635432021078214350667f03c3b2a190833e81a1d950c8419ec0b0eca86240cf20368354720166ca09c3aa30902ff40e194dd08059b14306aec8240bfc8387654321049203e6164308320a415032127) (e10k44N e10k44Z
 (e10k44U 0xe6c8aac6462808642a420b0ec6842113d1184736521089050ec14c40cc21842a06416016049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLLRR : E19B.Tree :=
  e10k44N e10k44TLRLLRRL (e10k44U 0x51046301436345543453222011087654321024b81c3b2a1908124c0a151d8c8049260324ad0680247a8196825341023d114c33a918811580dd4a190c048f282f0ca486204791246857321022a81c993b2a0091b3065d8c950408d8652c3484508c1482a166) e10k44TLRLLRRR

set_option maxRecDepth 100000 in
private def e10k44TLRLLR : E19B.Tree :=
  e10k44N e10k44TLRLLRL (e10k44U 0x1914d5d059d05588415190ccc08841e1950c84043a88f0ca6824021d4278635410210ca0b43a9a090085449a1d50c84042a190eca8642021cc487653412010e6143b1aa08108630619d4d0480429250cea864202148c87635410210830f412c04c0a816165) e10k44TLRLLRR

set_option maxRecDepth 100000 in
private def e10k44TLRLL : E19B.Tree :=
  e10k44N e10k44TLRLLL (e10k44U 0xac88ca62e2e8ca664eaa8428c644020d0ae864200bd4448376521005ca1241bb290082e505a1d50c84017a4890e6ca4200b92248736520105c90a43b2990802d42921d94c80416a130cae864200bcc484376521005c61421bb290082e30619d50c8401794908e6ca4200b8a284736520105c50c23b2990802d22a11d94c80416912ec906a4200b45276483520105a28bb421a90802d0c9da10d480416863c84d00e00e284) e10k44TLRLLR

set_option maxRecDepth 100000 in
private def e10k44TLRLRLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x14059c514918d0d4480841d59040ca22cc0f0eca8642117e068765432108bd02b2c3a189045e80d9e114c8422b242ec906a421158c187654321086a03e91583048a118320a4150320e9) e10k44Z)
 (e10k44U 0xe4c62806408aa84a8624210ae8c4602d75a06387542106a8c0c3ab2118835d541a0d5d0805aa284d0e860a42cfd308764350216901a619494c2620540c80e0c7) e10k44Z)
 (e10k44U 0x3b3a99a3b2b21a2a892091098002329c38812124851a1d4c48109a1468f0ac2407050364357810242460b23c1a8902132490e1d94480e09070e8ca642084c4c78345621038222bc321a9082130d21d0d94840e084ba85510330831032146) (e10k44N e10k44Z
 (e10k44U 0x11589011598548ccc9405041e1590c841fc284f0ca86402fdd418546732107e06143b229900bec305da14d0805eb123d04b102a28460c8190160a8) e10k44Z))
 (e10k44U 0x15d859cd511498c41504d00c884261950c840a440cf0ac8642051d4478564310228ca0bc31aa090145489a1d50c8409ca0d0eac8642051cc487564310228c60c3b1aa09014528a19d50c8409c90dc84d02904a0e016126) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x28aa28a8240604686421a4528d10c8288520d00e008) e10k44Z)
 (e10k44U 0x12a32aa18a0111a80a19083c11a30a82bc1921cc9914415e0c50e6ca4280ab84c78632541055c196a15430c909820a816087) (e10k44N e10k44Z
 (e10k44U 0x46564353413230125421043876510286ec0e516828889148450c20c80e029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLRLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x14d00145051488cc841e1194c48235a85c44e10322262124248541283802a) e10k44Z)
 (e10k44U 0x3ab13b2b289219220189908341aa3900b85506194dd0805c294398590c20c8290540c80e048) e10k44Z)
 (e10k44U 0x159c18c95185550010c50c884259d50c0853ec070eca640829f1838675341204f6c1433aa188127a6059e150c085322070cae862049c8c18376541204b241ec14c148290520a81c0e7) (e10k44N e10k44Z
 (e10k44U 0x2c028604a68a86244210ec6a842108e2197654231084504c3b22990841a1921cc995041f18c3a1528d420a418b01901c088) e10k44Z))
 (e10k44U 0x32a0ab33aa093289918190a04c328a1901d0845e1854d080e82430ce6a82406d0a493716452030250cb3a98a101b42620dd855080c0923c14d0aa0861901a0c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x634634125301054232109765432107a510b43a921883cb4c1a1d14c841db243c14b072122218540b01a068) e10k44Z)
 (e10k44U 0x19dc94d418194851090c484c21d950c8058cc0b0eca86420c6203876431025616c1b2c3a1890317609961d0c8058b302d08ea6402c51414876532104ee81c33a29900adb28611d94c8414c1070ea8c6402b706187465321053222e51682284609413032167) (e10k44N e10k44Z
 (e10k44U 0x54c91855140c11484c8425d194c84224c832ec8a62411222297654312088701f10b820c61148260520d02a069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLRLL : E19B.Tree :=
  e10k44N e10k44TLRLRLLL (e10k44U 0x18949504e1d950454d0c9811c0c84261950c8406f40b30ac8624037a03975431206138c2c3b2a19080dd6125d14c40984e3070eac86240375825487632101a8c0ac3b1a1080b744521d94c8406721290eca642027d0548675312013e81bc2a1900b0c430e191d4c4806c9850a6ec824031cc178453210618852c33a299080d929215cd908406394308eca64202488584675312012441c3a31a8900ab145e0d9504804c0870ec86a4202ac3178635421013012ec14c0981502c2e5) e10k44TLRLRLLR

set_option maxRecDepth 100000 in
private def e10k44TLRLRLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5621506364344310522108743652108b430e6164406c2284510a816032029) e10k44Z)
 (e10k44U 0x239b339aaa008092a191082bc10b021b3f4c1d6098500d9f950f0ac42860cfc588765423106e21c619494c2e004c0a816087) e10k44Z)
 (e10k44U 0x11959d14494d114d90cc04884219d50c84128304ed08a6402951817865432104a8a143b229900a50505a1d50c841272190aec684209209287536420149030e61641482a0540c80e0e7) (e10k44N e10k44Z
 (e10k44U 0x1415198c8191154cc4090841961d0c481feb04cb0e86402ff981684753201804a0c3b2299083d61921d194c841dc08b945a10322846094118320a8) e10k44Z))
 (e10k44U 0x263541364053456534236012210697543210315823cb2a1890187c0a2558d0408c3e0330c6a82406162298634510230510cc3b21890178829e0d950480c1284f06c8a204615415867341022f088c3a32989017212a5d90d4408b906368350418c80b01a166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa8c48caa824a604602684210eca86420efe03638574201752c0ac39b2100bb4484e19d50841c8a078c5c0a210c288681501a088) e10k44Z)
 (e10k44U 0x58672464765401153303422107586410325b321cbab218902fa90a5d590c4097dc8330ea86420b92249875431205df114c3b218902af80e19d14c4817494508eca6420a44838746532104fa21f20b420c620620d01a127) (e10k44N e10k44Z
 (e10k44U 0x52453264104510423321086754312088301e5168304a2148250620b01a029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x561154403223132108674532108e0c0e91582448a184460c8288520d00e02b) e10k44Z)
 (e10k44U 0x2a33b0a8a92228981a191083422b990839250a15cd90805c7143c84d09210c228640e016048) e10k44Z)
 (e10k44U 0x8ac2c88a260a2a60468420f08ca6240a814187651432053848e61613182a0520d00e047) (e10k44N e10k44Z
 (e10k44U 0x15d58514d19508c8c90004421195cc80616b02b0ce68241059123876542107b081c33aa19084172321d0d94806078c3a456102a48610a8150320a8) e10k44Z))
 (e10k44U 0x2823b13b00a022b3139a99920884ba2891831a0c15e5950c8410b6092e8a2604c687037965431204278144ab1a081215c0619d48c05107c8730ac8624081e4298563410241720cc3aa19081fe83261d90c840e640b30ec6824077603687453210418923c3229890208489a15cd0408fea22b0ec86420735055867431203ac81c3b2298901f418a1cd914480cb08758390430a814834246) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x10a29b0a8212a298190a1083c2329081be3a165d950c841f6d092eac86402faa819865341207d3094c32299083c081611d94c841cc10bb0330831842a062160160c8) e10k44Z)
 (e10k44U 0x316301528021732405454321097654321066302cbab2189033180e0dd95084181302f08a6c420ca91178546321065484bc21b29082bb415e10d584815da07086eac420b20c184736521059050ec14c10c290981a054127) (e10k44N e10k44Z
 (e10k44U 0x6650441552333051242109856320148a8c1c33aa189045160a1d950c84229b0290eca64210e90384765321087c41e317040ca2118250641482a0a9) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLRLR : E19B.Tree :=
  e10k44N e10k44TLRLRLRL (e10k44U 0x7614522164545375456230312107865432102318134baa1908117c0660dd508408b482a6d0e84204558158736420122690ac3b1a10811444a1cc995040890c3582986104c0a8160e6) e10k44TLRLRLRR

set_option maxRecDepth 100000 in
private def e10k44TLRLRL : E19B.Tree :=
  e10k44N e10k44TLRLRLL (e10k44U 0x206547053642464322543521113008423176050f181b43aa1908077c09261d8c8403b6032904cea201ce219846275100e708cc3b2990807481a5961cd0403540664c90ae201cd813628457100e6a0a32c39188074428a1d950c4035207068a4ec201b8918432576100dc30d909a1442901a1a5) e10k44TLRLRLR

set_option maxRecDepth 100000 in
private def e10k44TLRLRRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2130605465405413232104635210878cb03c3b2a1908464819961d0c8063240b0eca8642118e0387654321086e03e915830889114320a2148380a9) e10k44Z)
 (e10k44U 0x9c5cd8859590c9145500c8421d0c85419b8c0f0eca86420dc2068765432106df02c3b22989036f80ce1d5188418120d06aec8420c08868765432104aa03e6164302310a8160340e7) e10k44Z)
 (e10k44U 0x540d88814d85948c51100c8421d908c4151fe06f0ca864208fb0269854321047b80cc31aa10823c9065e14c90411c406ed0a648208f18168735421047081d30b2184188540b01a0e7) (e10k44N e10k44Z
 (e10k44U 0xe0ec42eaa8446c886a242010eca82064fe9836587432107fec132c3a1900c00605a11d4c841fea8490eca6420e75038674532107ce51423b299083b320e1d518c841f48c5945a1032284609212834108) e10k44Z))
 (e10k44U 0x8ca42c0a88aca8c486a466024212eca864205d6068467532102e8c24233a9881173605a1d14c480b3a450ec8a62045b9216785341202c0892c3b2190813b41a1d518c408b58c3a4560610580a816106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2767354625321030413421087654321076f01c3b2988213b660dda150c841dab04ed0a86402ed18148765321071c81c3a329900ba330611d94c841c8107a456092118230520d02a0e8) e10k44Z)
 (e10k44U 0xac2c248a6a0eac8a6406284212eca86420bb6069765431205d901cba10982b2a060e1d950c48175b050eca86420ba9817856342105b688bc32299082ac419e1914c48151a070ae6c8420b04a18376542104e641ec14c188290681501a147) (e10k44N e10k44Z
 (e10k44U 0xac8a2c8a68a60644842210eca864210ee06687543210870837811c212511182a09412826049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLRRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x31a0a82a1910108832c3918a046f641a149c4d0237ac18658319206521142c08c1482a04a) e10k44Z)
 (e10k44U 0x80c804ac64c8a042a686421e0470520a2250460b01a008) e10k44Z)
 (e10k44U 0x8eae86c42a6a46c8a40648220d0ea86042a1a035684731024fc90ac33a189027e44921d94c84130206eb08c62049dca17856431204ee297811c218450921302a0c7) (e10k44N e10k44Z
 (e10k44U 0x282291a9a318932992082083c2190b2842881e1d950c84213c0ccb0e8640309a0565438702184d01a1c3b28814196061d950c841c480f945a0a222452114308320c8) e10k44Z))
 (e10k44U 0xace60a84c0c8ab06482062864212eca864207b2059765432103d701cab21881396d50de158d0840f5284d06e8a4207714168735421036090abc3219081da4255e18d0840bf20aaf0c684206010386543201734661c323a99081e930a10dd94840e718308e6ca420640a18376542102d841c39b2290814b10e1d90d4840c6063c84d0460a813034206) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xb2a8a823191a01891084ba3299083e59061d5184c81f18d186560e1242448a80d00e048) e10k44Z)
 (e10k44U 0x84d5d898c11540c910c944425d18d448193c85306c8a420c6a41986354210615124bc2a190832882661d50c8415c40b0a8ec6240c88c284376521062a60f20b420c460a8118340e7) (e10k44N e10k44Z
 (e10k44U 0x15194959010cc0d0488441e18d5048227a4470eca84211090384376521089460ea15440cc2124320941881a069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRLRRL : E19B.Tree :=
  e10k44N e10k44TLRLRRLL (e10k44U 0x98414c19450d14414d0890c841d9610c84080b80ed0a86420405a06487532101f8c0b42390a980eb521a11d4c84075a84d0e842a603ad286874532101d6914323891a80eb342191cd4480759890ce8246a03acb08674351201d65243ab121880f6149e159084c07b0990eca486203d8327865421301ec16629454c20c80e1e5) e10k44TLRLRRLR

set_option maxRecDepth 100000 in
private def e10k44TLRLRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4406a06a82a08486421c44e10322849094228581183200a) e10k44Z)
 (e10k44U 0x10b1a8028b1a811a12099084b39aa10837da05d214d8841be303942246a1442184a0c81c048) e10k44Z)
 (e10k44U 0x22b3b12a0882ab2209819190842bb2190826961215d90c805343030ec6a824099d228547632014b860ea1541242304a0e016087) (e10k44N e10k44Z
 (e10k44U 0x1c8540d4595d90d10c4808421cc944191f1d072cea8624105a8297645310282940cc3229900c108865d950c84205c2930ca864210060698654321080501c3a329900c0630611d94c841e4107a436082918320a415032128) e10k44Z))
 (e10k44U 0x64245330514426254303211093765421037740b43a921881c044619cd50840d394906e4ca8205dca18576324103684c423b1298815624651d94c480d0119944a8e10921900e0e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x50564635243453131422010637854120784c1241bab0903bc50a15cd90841df149945a1032284488a11834068) e10k44Z)
 (e10k44U 0x31189309a2a809a20191084bb229908311885e1158c4817aa82f0ca86420bd11187632541052018e1968344448c80d00e087) (e10k44N e10k44Z
 (e10k44U 0x84a6220ac4a2064886420eb0c864031158187635421087a316915840c92114228520e026049) e10k44Z)))
 (e10k44U 0xa500c8a68ae4ca46086228642092a4f0c2048a2194572861024508cc2bb2108122814e495e18409128268ea50c204891138756421024482c993ac3081223050dc9618409114306eca84204888576398241024424ab49c12081220a59660c904091033c4484911243a01c186) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x16745353216561404352210984653210739214c31aa10839d8861915cc841cd185c82d083148228640e016068) e10k44Z)
 (e10k44U 0x13982b11b2ab118a2a081a1084a43a99082b3a0a521d4c8055a50330e8a6420a9e2298745320156110cc3b2190829784a1d518c841520c50ea8c6402ab46187564321052a29690d820c620580a816107) (e10k44N e10k44Z
 (e10k44U 0xaceeaca80248686a244210e86420acf958387645321085ec121b2c390842a60521d58c8420ba1270ae8c420fc10384573621082e48c1bab21083f020e1d0d94842058c39859102a88520a415038108) e10k44Z))
 (e10k44U 0x2ec260a4086aa6c488642212ec48a6208c62197654321044102c39321a882315061d5908c41102130e4ac82606804597526143034014cbab10a181b90661d94904c0dc82b89590d21063801c106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x253166032543554043221106485732017b4c0c323a99083ec31211d58c841ca90bb053103228510a216016068) e10k44Z)
 (e10k44U 0x10516570531462564343022108762403156a903c3b2a190835381a19d50c841a940af0ca86240d4603867241035692a1bc2b21890344509e1158c0859b28290eca6240b4d0387564321066c60c33a29900b4328611d94c8416e10af08ca6240b0c4387654321049a03f113824849098150321a7) (e10k44N e10k44Z
 (e10k44U 0xe648c6a4826408624ca20ace708421145215768342108a288f811c40c861444a0c829016049) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TLRLRR : E19B.Tree :=
  e10k44N e10k44TLRLRRL (e10k44U 0x150cd18d1595049c1508cc04841a1d50c84053a430cae6824029cc17856241301483243b2a11880a418a1d9508c40530c30eac842602704c786524310138196a15430c0a8160e5) e10k44TLRLRRR

set_option maxRecDepth 100000 in
private def e10k44TLRLR : E19B.Tree :=
  e10k44N e10k44TLRLRL (e10k44U 0xa30a2804c0ce82e8ca0c44a668e64210ca84062e166079875432100b1034c3aa190805781661d14c4802bc072eca628401598698532140607ec2bb42a19080556126148c41181fb06ed08a6240155827685431020a8c0cb3a98a1005651a560c850181fa8af0ca864201554495823104607ea1bc3229890055509e1950c4082a28290eca642014d0996543021705083a43b2990804741921d94c84020a0a90eac6240105037854310260a451c33a29890051289d60d9008428142f0a68240c148958675432100a24a3ac31a100850245e15080c581610f08eca64201248684765321008442c23ab189004220dd610c4098290c70ec8a6240144627853640210a030bac1a09030521561d950c840288a8f0ac684021405175842031605823c3a32990804911a1d194c8402108b0e8ac62401084368735412007811b43a9a10803c0561d950c8401680f9859016034584) e10k44TLRLRR

set_option maxRecDepth 100000 in
private def e10k44TLRL : E19B.Tree :=
  e10k44N e10k44TLRLL (e10k44U 0xad0ec2864a026eca820648486ca42130eca826006a0598765431003501943b09aa001a444a1d8c55000d2130426eca80068c182317654003450c3b1a92080211561cd8945000e8a90ec6a42800845387362541003a294c1209b280171461d8c950401089b0e6ca42800744c87632514004225c39b2920801d12a6090c59400b892f048ca26005c4578246531002e21c39b292080210d61d8c945000e8690e6ca42800843387632541003a194c2109b280170c61cd8950401085b0ec6a42800742c87362514004215c3b1a920801d0aa6108c59400b852f084ca26005c2578426531002e11c3b2920980170561d9490c400b8270eca8426005c0d87654231002e05ec14c30c443) e10k44TLRLR

set_option maxRecDepth 100000 in
private def e10k44TLRRLLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x280881b2321aa1901108842a19083b45981e1d950c8422c40d0ce8a6403162058765432108af01bb42a1900c56605e1914c8422b284d0ea864211190387654321086603e616421852124308a815032109) e10k44Z)
 (e10k44U 0x194414c85941d9500d10c488421d0c85419aec0f0eca86420d9e068765432106cd02c3b2a189036580e1c85500d9b0b070eca86240d79826587432106b2c09c33a28902d440e0dd9504816a1070e86ca420d0c618765432104a603e6164288520a415032167) e10k44Z)
 (e10k44U 0x4eca70ea2c4ecaa082468864020ce86a20506928394875321046d4149bc32108234a0590dd440a0e844730e8a62408b22297836421042710b2a1b90841f785661d50c84117c292f0c6842085a119876532103cf02cc3b299081e580e11d94c840ff91306eca84206e08353764201844431c3a1b290822518a1d0d94841040c30c8e6a4208305186375421037e21c339aa1081ac08e19d4d0840d702ba43608318816034286) (e10k44N e10k44Z
 (e10k44U 0x454266415434503035122106587431207dec13242b9900bea606195d0c481fa985b053103218520a219016068) e10k44Z))
 (e10k44U 0xc8a6ae82c2a0c8ca482660464210eca864204f584876543210278c143b22990093b605a1d50c8409d2250e8ca64204e4c287456320127060c33a299009352861d590c8409b8a5b05302604c0a816106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8846c4ca60a68a226408420b0e8c6402e6d2185746320172a50c2bb1a100b9d2461d518c805cf8c3e047102a28460a413016088) e10k44Z)
 (e10k44U 0x9cc15114c50d99488c415084252194c4815ed0528eac6204ada8198465321057f224c1b2a100ac09065d8d50409594430e8c6a420ab45487645310253a14e30f020a46094130260e7) (e10k44N e10k44Z
 (e10k44U 0x365635265414401323210867453021868917113828850924250580c80e029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRLLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x98c94d04010d084c841a0dd5080635283c44e102a0c62144250520e02602a) e10k44Z)
 (e10k44U 0x30aa201282aa2a19809910841cbb1200b81a0564dc99041c0a858c444909c8450a20b01a048) e10k44Z)
 (e10k44U 0xcea80ae6caec82486826404212eca864209da068765341204eaa13c32a1900a74505a1d50c84133a0d0eac864209ccc28765432014e460f412c118320640a8160c7) (e10k44N e10k44Z
 (e10k44U 0x42e02a02068cca8464212ec468a2106a2197654321083502c3b192a0841a4461d9148c420d213a1530d2106340a81901c088) e10k44Z))
 (e10k44U 0x1584159049449cd10c8d94c9040259d50c804e6c0b2eca6804273203867423015368a1c3ab1a0901cb50a1d18d4048e52830ec6a82046d521768543210392862bc32190817c41561d8d0480bd2070a8ec6204720c185736410233050c1bb2a1081642161cd914480a3087c84d0450a8130321a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x931188a292a02a199084bb129a083cb8861d9490c41e5a23a1530d2106380540b01a048) e10k44Z)
 (e10k44U 0x2abb1122ba809231a181920884aa430811b1348d61d18c84188244b0e8c6420c112137685421052e81acc230811b1330e151d8c841881850a8ec6420c10c173865421052e41b42ba19082e4145a0dd50841410870cea86420b903186735421050411f213440ca21480d01a187) (e10k44N e10k44Z
 (e10k44U 0x4602c04a864aa8082642090ac6e4211111148657321088884ec14c40a83106290981a054049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRLLL : E19B.Tree :=
  e10k44N e10k44TLRRLLLL (e10k44U 0x31bb213a9992b2093289a810a04c3aa09900cd825a1d4508c066a230e6ca8420354c186715432019250c3a3129880c114a609458d00520a32e8ca42603044c78256143014824ec14a3141c00e105) e10k44TLRRLLLR

set_option maxRecDepth 100000 in
private def e10k44TLRRLLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6660132545403122105498732108d038c3b2a19084671c2615184c82268c2f0ac862411345187654321089a18e8552412cc20a418981502c0a9) e10k44Z)
 (e10k44U 0x736410805660173254543221067534201859341cb3aa189037aa0a4e1914481b2502cae864210b26459764532106f5224c1a3290836490661d50c841ac41330ea86420c9e0597845312064f01c239b289033a2860dd950481769070e8c6a420ce8518735642105da22e60e420c4a0c4160341a7) e10k44Z)
 (e10k44U 0x20a02a6a8a468466840221242ec86a0910c1976214305488196072c3484508c1482a047) (e10k44N e10k44Z
 (e10k44U 0xce0c26c82c4aa68a8644020d068ae420fbd424873652107fe911c3b229083bc40e10d5d8841ed985c44e1032285088a16034088) e10k44Z))
 (e10k44U 0x1228b92a31b32a31a92198900834baa1908188c11661d0c840c3604b30e8640261f019873542102fb114c39aa10098588661d90c840bcc18f06c8a2405f542683754201304a0ac339a09017544a5d90d4480b506568350430c80a816146) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x29ab11a80b28a29811a2108342ba19083bc511da0d50481d414598591033022904a0e016048) e10k44Z)
 (e10k44U 0xc42286cc4a80a8ac8606424210eca86420bea068674532015f302b42ba18902d050a191d4c8417318908eac6402a30858746532104da2372134248510a20e0160c7) (e10k44N e10k44Z
 (e10k44U 0x64512476550301433221087365421087c616a15440cc20c2260640a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRLLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4002a0a862cc4421c0cc90d2848a144460a21480e00a) e10k44Z)
 (e10k44U 0x1d95589194840814d050c8421d18d4481c80a5c84d09110c228620e016028) e10k44Z)
 (e10k44U 0xac82ce08a4aca8226660844212eca86420a9206867543210546c1433aa1900aa2605e1194c8414a284f0ca68402a61117865432104cc8365168148228640e0160c7) (e10k44N e10k44Z
 (e10k44U 0x72306361352625454310210876543210854c221b2c3900c266061d0d948060d8c39859102a84510a816032068) e10k44Z))
 (e10k44U 0xaceae8c028e6a68c4684a6402210c82064ea83607976543210419034b3a29900a0c8165d950c84105c072e84260ca6e983867543210402c13b4229900a0a60651c48c158dd286f0ca8642082942876453201402a0b43aa19081fa43219040c9d492a0ed0ea8642072d0667845320139682b43aa19081db40e15d8d0840f812506eac840263c838753642013e030c39b2a10818f10e1d950c8409480f98590520a815032286) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2c82ca6a0ca4a64068242810aec86420fae068764531207d501bc31a28813dc484d5e190481d3a07a8550c2122320941901a088) e10k44Z)
 (e10k44U 0x284aeca8426a4c8ac6064282090eca6420ca50975386412064e61421bb290831b305d20d94841969430ec86a420bcc3478635421054c12ec14c40cc2098150260c7) (e10k44N e10k44Z
 (e10k44U 0x5214635304310522108756214308a82c61949482f0222448681500e029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRLLR : E19B.Tree :=
  e10k44N e10k44TLRRLLRL (e10k44U 0x18054c9451c2081891d9550c50c8421950c841c7c60ad2ea8642043f04864321057129819cc33a90810dc08e619d480486602ea6c2409036e2398537621020b114c29bb100904885d448d81206dc1730eca64204160a98765320120904cc2ba31080e1816615d188406c4072ac64209036d4348356721020aa1241ab390090450654858c1206da2690ce6a42041512486735201208889c3ab21080e1414e1d5908406c20728c64a02e4204b8746532101ea2543a3299008f41265cd15884061087086ca402e420339764352101ea194bb21a9008f40c61d0d94840610472eac684203081387654321018405da0d410c320383e5) e10k44TLRRLLRR

set_option maxRecDepth 100000 in
private def e10k44TLRRLL : E19B.Tree :=
  e10k44N e10k44TLRRLLL (e10k44U 0x10a32bab391a3b20a89a292b019084abb2190806ba0a4e1d948403550330ae4c6201a6119875623100d304c2bb2190806b6090e1d948403530290ae4c6201a5114875623100d284c2132b9880683061189d4c40341430e6ca482019c498763254100ce18ec04e0a41500e185) e10k44TLRRLLR

set_option maxRecDepth 100000 in
private def e10k44TLRRLRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x3421345505430212105634218708ba8c7032a454b0124460921880e029) e10k44Z)
 (e10k44U 0xe4ac2a48cc0a466ca88640220ce906a240d6d426847351026c4a0c33a29881365285d5a0d0481a89250ec8a6204cf0617863542015c612e6164406c20a8150320c7) e10k44Z)
 (e10k44U 0xb92b2012b200aaa2018919083493a9a00a3b90659c94d0411dc44704eca8028e541837265410472517108310a3a09414826087) (e10k44N e10k44Z
 (e10k44U 0xae204c4c48a868686a2042126eca8420fde849743562017f910cbab218903fd82a5d950c841e140ba835083106310981a032088) e10k44Z))
 (e10k44U 0x4291bb21339aa30a980a20191084c31aa09015b88a618d14408adc4330ec6820455e119876431202af053c31aa09015b489e18d14408ada42b0ec6820455d115876431202ae8543a31a88114d1461d194c480a6895e0170418c80b01a146) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x19cc1158d49450d040d0884259d4d0481d8d052d0a86420ec28198654321075f214c32a19083a89061d8d50841d20c3943a083148260640a8160a8) e10k44Z)
 (e10k44U 0x54747565410462534303212108765432015c902c3b2a19082e380da1cd508056e2426f0ca8420a3d035873420165b261c3b2a19082d530a1d950c80568182e70ca84209ec8378365421051021ea154308320640c81c127) (e10k44N e10k44Z
 (e10k44U 0x1932a20ab20a82a1919087412c40ca2182190580a816009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRLRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4549941110d4c088441a0dd1448235a858c5c10320a4a114288981905202a) e10k44Z)
 (e10k44U 0x26c468cc8a4a648a028642198590c08c42a0580d00e008) e10k44Z)
 (e10k44U 0xc8442a6ca6ea86c82a06844210eca86420a16055874632104e890c2ba3190826d28615d8d08413b9230ea8c64209ec618746532104be22f811c228460a4130160c7) (e10k44N e10k44Z
 (e10k44U 0x2a930b11a8232a1a19009083c32a190841f509e1518c8060b282d0ea864210291287564321082c6143b229900c1f30619d14c80605143c44e101a484a098150320c8) e10k44Z))
 (e10k44U 0xa2ee288ac48acc864606422130ca2864077e117861542303be90c3b1a92081a10aa5d94c8500d0839a4548c91123800e086) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2ae286a8ca40a68064284210eca86420f8a058765431207c301a439b29083dc484da1d50481d4a07a8550c2184320640c81c088) e10k44Z)
 (e10k44U 0x1d48151899419114c0cc4908421d950c84194c0d0eca86402ca205658743120628c13243a9881316605a11d4c4098f2830ea8c6402b386487465320153422e516822846094118320e7) (e10k44N e10k44Z
 (e10k44U 0xc28c42c8686a60a2844210eca86421146068765432108a102e3170304a21182506814826049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRLRL : E19B.Tree :=
  e10k44N e10k44TLRRLRLL (e10k44U 0x1a1c559c9114d1460c0c49158c804214c98411c75c0f2eca864204160697654321020902cbb2a190810380e58c90415c5b306c90ea6420409825378642101fac0c9932082b8cd48da1d14c48078244af06c842039d218543612071cc8ab43aa19080f14515e18d0804742230a84c206e1d5074876532101ba83243b299080d141521d94c8406820708eca642038c8983765421016a41b932988240fa18e1d0d94840770c50e86ca420390618647352101ca28c31baa1080b810e19cd50840578470cea684202c0158765432100fe03e915818816034365) e10k44TLRRLRLR

set_option maxRecDepth 100000 in
private def e10k44TLRRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2893b1229a02918990833c229908469485d920d484234983a4560c1228460c8290540c80e04a) e10k44Z)
 (e10k44U 0xaa8ecc8ea40c286a6464802210eca42068db9834387651206f0c121c3b290836560521cd94841b4a4270ce8a420bf5038437562106d260c1bb2a1082fd20e1d0d94841bc8c90e86ca420d986187654321069c0ce915840a8a11829054147) e10k44Z)
 (e10k44U 0x54373245656120445501332108756432104bea23c2b1a10825e505e1914c8052ea430cae86420970c18674531204b650f21341182904c0a8160a7) (e10k44N e10k44Z
 (e10k44U 0x328883282b21821a19110883c328821941181e1d950c8420840d0eca8640303e0578563402181f01bb42a188140e605e158d048202a84b0ce86042f1d0387654321080a5242bb1a100bc72161d950c841c200f9859086124308a815032148) e10k44Z))
 (e10k44U 0x151cdd1945d4d19418c88c0850425d950c840dc40d2eca864206de0586475312036ca13c23299081b5506595c84c10da24b0ec8a64206cd2478645320136490abc3219081764195e190c840ba20b0a8ec6240664c285476321033060c2ba3190818f2861d914c840a284bc84d0460a8190161a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x3ab130ab28191222198810843a1b2900bc2815214d9c409d9243a855083106310981a032048) e10k44Z)
 (e10k44U 0x190cd59118d418c8c94084450219d50c8418740d0ec8a6402c360568547310259ea0b3c29a0902db44a195d0c8418398908eca6420a4c868745632014e822f412c218488c41a0160e7) (e10k44N e10k44Z
 (e10k44U 0x4a2264c68a060884264210eca8624111603683754210878a0f113820c61148260520d02a049) e10k44Z)))
 (e10k44U 0xac880a06c28a68a0866442210e6c2a804494d08462753012465142ba1b0901212521d95080c48e839894c8c48941880e086) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x29333a910b1aaa181a2090843b2a190839c81a18dd50841cb983d04b0a2124310580a816048) e10k44Z)
 (e10k44U 0xc6ea84ca86c80a286a206442128cea6420ace8494785321056540cc3a298902a688a61d14c84157c432f0a68240a5e1287546321055430e90d820c610580a8160c7) (e10k44N e10k44Z
 (e10k44U 0x8c8ac46460ca8642218954904b90829063801c008) e10k44Z))
 (e10k44U 0x101a309882c3b0990312a2a1908432a1908398dc15e5950c84117e090ca84206e53303796543210459812cc3a1908227c05d590840e0d1c8730ae684208964298374521040f20cc3b219081fe82661d8d0840ea40b30ec684207660395461203834691b43aa1908225489a1cd5084103a42b0ce684207f9115867432103a882ac33a19081d940e1194c805d108c70eca86420874629743652103e830c39b2290819f10e5d8d50840cf84758390430a8160342c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x10a90ab1821a021891084bb1a29083f2885e109944c1d50c3a8514d2212488981900e048) e10k44Z)
 (e10k44U 0x181cc50540c9140550c8841e158904c19fb810eca84620cfda0658734210684c0bc2329900b3b509e19008d459da610e8c40a62cecc887643502167652619494c22a0540c80e0e7) (e10k44N e10k44Z
 (e10k44U 0x6351452534030452132105637842108a6a0f412c40c851844a0c81881a029) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TLRRLR : E19B.Tree :=
  e10k44N e10k44TLRRLRL (e10k44U 0x4278265347653424153015760321098654321012b01c3ab2101889448da1cd5084049244d0e68a4022492158763420111a88ac3b2190808d428e1d95084043206f0ac84062250a3867354210124514339a290089228615d8d0804469230aec864202348a83765421010c41c3a31a90088a1461d194c840450950e6ca84202104387635421010611f811c0c80b01a225) e10k44TLRRLRR

set_option maxRecDepth 100000 in
private def e10k44TLRRL : E19B.Tree :=
  e10k44N e10k44TLRRLL (e10k44U 0x39b1c2b1231a2b910229a8b390980a04c3aa190804681a61d50c8042340b0cea846201154686754230108aa2bc2b21908044511e1950c48021a84f0ca8620410d4168753412008489343a9a08104244521d94c8401f21890eca64200e10648765320107082b43aa1188045319a1d508c042298b0eac86420110c48765431200866143b2a188104330619d4d0480211250cea682041089184765321007c46423b2990803821a11d94c8041c10b0ec6a82401046287635410208230c3a32990803311a1d194c8041988bd04b01a016344) e10k44TLRRLR

set_option maxRecDepth 100000 in
private def e10k44TLRRRLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x3a1b29900aa18091082a1b3c10845d701921d4c8422cb10d08e6a241165508643751028b270643494988310a2186815032089) e10k44Z)
 (e10k44U 0x1d944c91480d08d10c804418861d0c15aeb80eb0c26480dad907851623406d6b034390a1a835d4c1219d440c9a8219042ec86a0cecc187621430567619607524b04508c1482a0e7) e10k44Z)
 (e10k44U 0x102acea84c260c86a8624a642800e650a80328c9234563872104589123c1b2908228485219d4c8410ba126c90ae42070d0337825401946461aa1b4390822c309d0e1948411418308eca642085c8963845721038641b3a41a90821714520d9d4840e1886ed086a42085c3184637521038611b2c39a1081c50561d950c840e281bc84d10328852034206) (e10k44N e10k44Z
 (e10k44U 0xca648c8a608a6a404622280d0ae86240f65425783642017cc90c3a3299083f731211d58c841d810bc84d103218510a21a016088) e10k44Z))
 (e10k44U 0x4521245675641604435630322109765431202af01c2bb1900a15650e191d4c480aaa84d08ea64205494158764321029c88a43b2989013b40e15d8d0840a492308cea62404d48387546321028c30c39b2a10813410e1d950c840a0863d04b0620540b01a166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x231a1ab290a28220811990843b2a19083ab80e1d950c085d53070eca86420ea582785634201752c09c33aa10838d40e0dd914805c6907945a0a2148250620b01a0c8) e10k44Z)
 (e10k44U 0x18d0c54550c98048150c842619148c4164c42f0ca86420b251187465320159a58c33aa19082c52c215d188c414e1432aec86420a70918765432104d618f052c2c8218540b01a0e7) (e10k44N e10k44Z
 (e10k44U 0x28a309a8a92a0121a19086c14c308508a42604c0a816009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRRLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2620a84a08266421a154904b3082906260621502c00a) e10k44Z)
 (e10k44U 0x42cc4a62ac48a8880266420f0ac86240e214278456302170aa0c3ab2190838530619d14c805c3943c44e092124260540c80e088) e10k44Z)
 (e10k44U 0x4d411818d05554805090cc84261590c8414048930ac864029fe419864531024fb10bc2b21908280511e1590c8053fa82f0c8a62049f5218765342014d818f207410a2904c0e0160e7) (e10k44N e10k44Z
 (e10k44U 0x380b1a3311a92a01890832a4399084248c661d50c84211c6112e4c6820fce219876243107e708cc3aa19084258321d8c95041e9063c12c8849b0428861502c0c8) e10k44Z))
 (e10k44U 0x32900b28b11a9928a21a10804c32921881e084611d94c840efb02d0e4a8620741218576341203744a41bb0a29018424611d948c40e3915835c0ac0861901a0c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2842464260ca86421c0c70aa1c42484a0981c008) e10k44Z)
 (e10k44U 0x54612657342613534325410087653402161941cabb2189031aa0a55d8d04098e5032ec6a8240c3a22986543210633064c3b219082b680e151d8c4818a98506ec8a4209e0838753641205d2316a0d420c4a09212834127) (e10k44N e10k44Z
 (e10k44U 0xcc0a602aa8482804664212ec86204b13583768543120890c13b42a190844c60561d90c8421ea070eca86421128c185764321087241e915840c8a11829054128320c9) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRRLL : E19B.Tree :=
  e10k44N e10k44TLRRRLLL (e10k44U 0xaa1b11a092b3b22aa91983a010883c32a10818b6a1656190c840705092d0a8624037e829586431021ad40cc3a9a0900de84a61d4d04086942330eca62042fa0989756421015302cc32a10818b6615d6190c84070308ed0a8624037d827586431021acc0b43a9a0900de449a1d4d04086922290eca62042f90939756421015282c339aa0900da28a19cd504086514306eca84202548587645310216414ec06c0861a01c285) e10k44TLRRRLLR

set_option maxRecDepth 100000 in
private def e10k44TLRRRLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1559114d148c8c904004410de19440a30302f086ca241184628765432108c20e6915840c922246211428852069) e10k44Z)
 (e10k44U 0x2891b289402bb12a21a18810834239a9083785095ce118841afa828f0ca6420d55098674532106f0513ac1b210835f285d1a0d4841aa9230eca86420dc86278436521068030e6164406c20a816034107) e10k44Z)
 (e10k44U 0x195c61d49991545048d00cc84219d50c4812bb04e70c8a240949818764532104aea23c1a32908252505a1d50c84127a1308e6ca240920a187463521049028e6164128310580d00e0e7) (e10k44N e10k44Z
 (e10k44U 0x605316053544435430212105876341208068942b9b2100c022861d194c841e8099c44e1032484a08615032068) e10k44Z))
 (e10k44U 0x1d949599d44900904cc10c84261194c840d2482d0ea4862068d1187645321034468c32b9a1081a1342195d08c40d01910a8ec6420610c19576143202da48c3ab1218814c1461d590c480c6899c2470b104a0b016126) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x850159144d49054c090c84259d50c841e0d052cea86402f028198465320175920cc329a100bb98461d4d90805d20c3943a082948230640e0160a8) e10k44Z)
 (e10k44U 0x2bc2132a132a01289981a09084bab218902fd90a61590c8057dc8330ea86240bc2229875432015c310cc3b219082b181a19d14c481761450cea86402b58a187563420159628f20b4206620680d01a107) (e10k44N e10k44Z
 (e10k44U 0xcac68824a80820a4664210eca6842110182876543201882c0e516840ca2118308640a816049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x206443435511202107685432018e2c0e915840a9122861118320a21483402b) e10k44Z)
 (e10k44U 0x31910ab31a88aa20219190843b2a1900b9581615d90c805c690bd04b0a2184188580b016048) e10k44Z)
 (e10k44U 0xd0d95590400d08490c84219d50c841573030ce86a420a40b08675312405384c651622a4248460a81c067) (e10k44N e10k44Z
 (e10k44U 0x28022929189a2181288843ab1a108423149e194d0482118699158908b30829063401c048) e10k44Z))
 (e10k44U 0x59c9d141805cc0855150c840e619508411160330ea8642088609987543102344e0b2a439908220701521d8c840fbb04870eca240741815846731203eea2241b3a9081d0505a1d0d48410f9930a8ec642083cc88437652103c060ba43289181a3225e11584c80d18934a4c49c04a0981c1a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x7325465503374120431521078532401676d41cbb2a18903f1a0a51d94c841f7d0330ac68420f9e1198645312077b01c2b9b21083c92860dd950841cd107b033083188290681501a0e8) e10k44Z)
 (e10k44U 0xe84ca6486a480220a86420f12a42860cc218978524310627093cc2a1098313831e18c85501918710ec64a820be0327863521405f016740aa212651223080e0c7) (e10k44N e10k44Z
 (e10k44U 0x6564154253630352142106875342108a2896c14c40cc21842a06216016029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRRLR : E19B.Tree :=
  e10k44N e10k44TLRRRLRL (e10k44U 0x81059405159949055100ccc88421d588410c8ee06f2ca864204730279563420123980bc2b1082191da0e5d950c8408e5052eac684024728198764321022301bcab2190091b505e594d08408da44b0ec864204490397564320123660cbb29a10811b28a15d90c8408910732330250620b01a1a6) e10k44TLRRRLRR

set_option maxRecDepth 100000 in
private def e10k44TLRRRL : E19B.Tree :=
  e10k44N e10k44TLRRRLL (e10k44U 0x215dc9059558c84558d11908cc0841da150c8403fb08ed08a62401fd827685431020fcc0bc32a190807f511e1914c4803fa84f0ca862041f9414876532100fa84c33a2989007c289d60d900843d9430cea864201f0947586342010f648c3b22989007c189e14d900843d8c30eca864201f0547856342010f628e61640580d00e1e5) e10k44TLRRRLR

set_option maxRecDepth 100000 in
private def e10k44TLRRRRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6604203165455401232109854320168cec1c3b2a189045c60a1d950c40a31b02b0ce682411310385764312089841e915840c8a118308a4150320a9) e10k44Z)
 (e10k44U 0x40235723016084135265432108654321074d782bcb2a1908374c12194d0805d35e06f2c8a6240dd3027965432106e180cc1a2b10834790661950c841a3c1330c86a420c8a0598543612064501bc21b2908347485e158d0841a3a22f08ca6420c890578456312064481d60e410c310a8160341a7) e10k44Z)
 (e10k44U 0xc02c0a280a4a82a86644212e8c0a462910d09764503214885463130b0c260640a816047) (e10k44N e10k44Z
 (e10k44U 0x328b13392a01992192820883c1b2a1083eb50961d8d0841fea2470eac8420eed038637542107b26142b9b2100c012860dd950841df107c44e1032484a08a150320c8) e10k44Z))
 (e10k44U 0x6ea8c4eca48840aca2668026420d30a864205e7046985432102eb8134c2a1900978c065a150c840bcd092d0a864205d6829685432012f140b43a2990816a489a1d14c804b9242b0ec86420589128674532102d451433a2990097228615d90c840b112538390230580a816186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x184d0950d450154408d0c84255d90c841d9d092aec86204ede81975643210773224bab218903b890a1d914c481d20c5943a0831142484a0e0260a8) e10k44Z)
 (e10k44U 0x31390a8ab1a109a021a9084c30aa1182d8885e19450c816c2230e6a8c420b9cc187654132058a44e914a344380580d00e087) (e10k44N e10k44Z
 (e10k44U 0xac2866c8aa48086a42420f0ac864210ed42865743210874617412c40c861122286815026049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRRRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa0c2c4ca842064218652530b02a11881c04c0a81600a) e10k44Z)
 (e10k44U 0x32a320a8aa10228811999083c329a09038f50a1d950c841c7989d04b0861243084c0a816048) e10k44Z)
 (e10k44U 0x322bab21192a2100a300999084b3aa1810a9180e1d95080c5483070cea68240a3d8286754310251cc0c3b29a10828d5121d590c40946282cf0a86042979038376541204b641e6164148290520a81c107) (e10k44N e10k44Z
 (e10k44U 0x21340355445254301210647380521850e010c39a328415605e0984150e0f0b18652530a605408c0a816068) e10k44Z))
 (e10k44U 0x3241233a12b298b21a02901890843b2a19081ef8161d950c840f74068f0c6a42069911487653210392849bc32a10817640d1d94c8060e0187086eca4207a8c28437652103a260ba41b29081cb285ce1950840aa9070e8c6a420650517836542102de21c3b21a9081950c5e18d50840b884bb0530c20981502c1c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x38a831a8931a2a0a01a91084abb218903e7a0a59d50c805f45032eac86420f5a449756431207bd214c39aa100bcc88661d50c841cec0b8c3c08311824868150260c8) e10k44Z)
 (e10k44U 0x101498d818d54514d004d088425d18d484197c89308c6a240cb642986345120601114ac32188132b82661d4d04815b4070c6ea8420c80c487643512058c19720b420c450a2128380e7) (e10k44N e10k44Z
 (e10k44U 0x44a022a6a28660a8844210cea8620514d8168735410289890e317040aa11182486815026049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TLRRRRL : E19B.Tree :=
  e10k44N e10k44TLRRRRLL (e10k44U 0x6738746546737432551453122100086752143021503c3b2a190810981a1d0d9480484c0a870eca042426034653871021ce90a343a98900e7428d1a15c0845d206c86af020439cc16478351201ce4921c33a8108ba20e1d194c84073898d068ae4022e8457864352101ce1a4321ba9008ba095a15cd08405d02d0cea864202e80e87654321010003ea15430831032225) e10k44TLRRRRLR

set_option maxRecDepth 100000 in
private def e10k44TLRRRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1180d404904c1108c8421d950c84235303a85510321849094228681183202a) e10k44Z)
 (e10k44U 0xc2a4402a06a46086882642181530b2182188540b01a008) e10k44Z)
 (e10k44U 0x47545366514542043612032105786432104ce8942a3b190826930a1519cc805331830ae8c640297ca18756432104c6296c14c3082604c0a8160a7) (e10k44N e10k44Z
 (e10k44U 0xe2a6ea208c468ca86240420f06a8c403051413875462107e881c3a9b2100c142860d5d90841fa1079859102b08320a415032088) e10k44Z))
 (e10k44U 0x14551754163252306403241098463512037308bc32299081b94265cd914480d01830ec6a8420680a19746521302c224c3b2129881610c61d950c840a8033b0518c90a81500e0e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1409598d548cd051048c8401521d8c481e2b04870eca420f118148736512078291429ba3100bbf305e1194c805db893a855101a184a08c128340a8) e10k44Z)
 (e10k44U 0x724156553445323602304211087653204162341cac321890305a0a55a10c40981d03308ca6420bf2449748531025f720cc32a19083048925e150c481834452f0c86240a0e0383765412052241e30f020c4a0941881a127) (e10k44N e10k44Z
 (e10k44U 0x56503354261440312521058763421088688e516840ca110a320640e016029) e10k44Z)))
 (e10k44U 0xecae642accea42684a886806420f08ca604249d4278456301224ea0bc3229900927491e1518c40893a42f0ca8642049d1478564312024e8943a32981092730a1d158c048939830ec8a640249ca487546310224e50c3b2a19081272521d590c48093925c44e0260540c80e186) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x635425650415041432321097653421073f224bb2a189039e90a1d590c481cc185d02b083128308540981a068) e10k44Z)
 (e10k44U 0xe460acaa26ca84a864204862126eac8240ae28293856412057340cc23299082b891260d9508415b4832d06a8240ace228746352105482a630f020c46094128260c7) (e10k44N e10k44Z
 (e10k44U 0x131a82932881a00a191086311128272106250620b01a009) e10k44Z))
 (e10k44U 0x50764510755467643232432011043782106543103c3b2a1908234819e158d08051a40b0eca864208ce03874321065462c1aa43b189020460915e0d840902302af06c84208052238674520134a81ba9c23100a013060dd950840d29070e86ca4208086478364520134c22c3b1aa1081a609a1d950c8409880fa45608a118290521e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xca86c8a64028a6a06842420b08ec6420f61418647532107e06242a3b19083df3061d90d4841e6063c84d102a48510a40e016088) e10k44Z)
 (e10k44U 0x2c13833011ab082229a1909084b2ba189035290a5d194c409abc830cae62804d26259765432106ab124bb229881351886595d0c481a742530ec86420c620698754320165702c32ba189033930a191d4c409a31830ce8a6204ce0a187645320159612f10b82064a09815032187) (e10k44N e10k44Z
 (e10k44U 0x8059495118cd0d4840841921d4c48227b04d08ea64211554148765321088681e616440c8610a320a415032069) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TLRRRR : E19B.Tree :=
  e10k44N e10k44TLRRRRL (e10k44U 0x8cea68ce28e60c6a4c8aa8460422130ca864202fe0698654312017d01c3a9b10a00bd61a19d50c8405e3092e86c20a429183867543120176c13ac3219008ba6065cd9441085ca46f0a8c62402e12268745320116e90a43b2990809a41921d94c4804ca06f0c6a20842d8c386457312016a614323a99008b430615d90c840581290aec864022b89184765321011a43423b2989008c20de0d9508404b0870eca864022ac3187635421011611ea1540c80d01a2c5) e10k44TLRRRRR

set_option maxRecDepth 100000 in
private def e10k44TLRRR : E19B.Tree :=
  e10k44N e10k44TLRRRL (e10k44U 0x75464874610542453026513732109876143200b508cc3b2990805280d61c5908c02d24290eac6240149058517624300b460c22bb09900522255261c840c278e30eca8642017c709786410230b631c3aa3190805618a608590d40228c2af08c240616c559756431200ac2a3c130a29804514660958c5001f88af04ca68200fc437548621030b61cbcb2a09900560e21d88550c02286312a4c26800fc2987625431007e11bcab10a1803f0665d94904c01f82ba4548c901c2e4) e10k44TLRRRR

set_option maxRecDepth 100000 in
private def e10k44TLRR : E19B.Tree :=
  e10k44N e10k44TLRRL (e10k44U 0x20d501d040dd4d5841159850d0c88841e1948410c145072b0e8642009e8295873420104f40bb429082182890e615d0c84013c8530ae6840209e4176582104305111cc3aa190802788a61d4d080413c4330eca842008a03986521043050c1b2c3a1908027609961cd080413b032d0a420860a14368574321004ea1342b9a10082750659608410c14246d0ea8642009d2268753420104e909c3b2a10802240e15d8d0804131230aec864200988a83765421004641c3ab1a1008261461d590c840130950e6ca842008c4387653420104c18c3b2a19080260aa1d8d50840118478c1c80b01a3a4) e10k44TLRRR

set_option maxRecDepth 100000 in
private def e10k44TLR : E19B.Tree :=
  e10k44N e10k44TLRL (e10k44U 0xaceec8a06e4cca0864286628ca224104e2ca086040a4827165403020514138b2a1801028609d85410c0812904ec2a8060409282761543002048c13b2882181023209d94500c0811504eca286004089872165043020324390b2a0181018a1c85950c0080c30e4c2a086040548726154030202943930aa180101461c994410c080990e4ca28060404a87265143002024f811c20e243) e10k44TLRR

set_option maxRecDepth 100000 in
private def e10k44TL : E19B.Tree :=
  e10k44N e10k44TLL (e10k44U 0x846d0ac64ae82ce8a6a826c4702e8c42000a870420ec01623987265410009114c3932a0080488550ca041d802c2730ec4a8200121298762540100908aa190c03b00582e61d9490400241530eca48020120954321087600b03cc3b2a10800481a61d9508040240aa8730ec2000e0394382107600a919c3932a08004488e1c995004022432865020ec01513387625410008891c3b12a0080444650c8601d802a1670eca48200110a38765240100884ca190843b00541ce1d9508400220c70eca84020110524398761000681a49c1083b00528e0dc9950400214506e4ca802010a149328107600a49c1bb12a0800424a0dd895004021229264300ec0148b8376524100084541bb2920080422524c8421d80290f06eca84200108683765420100842a11cc3b0800320d0e60841d8028c70e64ca8200106287326540100830a1c94083b00514e1cd895040020a50e6c4a8020105143921807600a25c39b2920800412a1cd949004020928724210ec0144787365421000823439b2a1008041150ca61d840018870ec4a862000c2387652431000609c3b2a118800302e1d950c8400180fe0078702) e10k44TLR

set_option maxRecDepth 100000 in
private def e10k44TRLLLLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x40518d8548d150c940841521d8c80629b02b08ce64031554185637420189250e616440a8510c310a816032069) e10k44Z)
 (e10k44U 0x3b009a00a1a8a812a19108439b128a03545421cd950841a82850ec6a4820d51288763451206a09243b299208342462151c984c19d9a10ae8c4620ceca88576423106904c70326464430c20a816107) e10k44Z)
 (e10k44U 0x15760474534561361325232401078346201542341ca33a9890234a0a5195cc40919d02ea70c42088c62598745321042d124c3a2988122688661d50c8410bc292cae862408a2129876532103c702cbb4298901e880e0d9d50480d89070ca6e82048186186573412041029431baa0901bd10e19cd50840d484ba436083188150321e6) (e10k44N e10k44Z
 (e10k44U 0x665314523054435034212107846531207eaa14323a98903e0309d60d90805ee943c84d103248460a219016068) e10k44Z))
 (e10k44U 0x31b9ab231a1229b12a2991008882329c388112a4851a1d4c48095214c86af02044a8c16478351202544943a32990812a131e190d484095069a8550c20c40c80e0c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xea82cac48aa26868406421308ca6402e7a4198635420174110c3a2b1900b983061d58d0805ca0a3c82d082948230640e016088) e10k44Z)
 (e10k44U 0x57754663005336245123421087654321057f02aa43b18902bb6090e1d948415ab03086eac420a78c178465321053424ea1542184a08c118340a7) (e10k44N e10k44Z
 (e10k44U 0x9100a222198811086074c2c860944250620b01a009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLLLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8a48aa02602a68464219859103304a2128308540981a00a) e10k44Z)
 (e10k44U 0x180495081505110ccd4088421d950c841c06070eca86420dff028756342016ff80c9b3a128837c80e1d0d94841be2074c2c860944250620b01a0a8) e10k44Z)
 (e10k44U 0xc6e628ac44862ac0280a8642130ca860429b2038764310524d6a1bc32a189026a509e1914c40935282d0ea86042985037864310524d661c3b2a189026a30a1d914c409351830cea86042984838746532104b021f11380981484c0d02a147) (e10k44N e10k44Z
 (e10k44U 0xa2ac442ac8a648686200420d068ae4030594168754321082c854321ba900c16286195cd08420b1259859101b08310a816032088) e10k44Z))
 (e10k44U 0x29baa3889ab3a2b099231011a0843b2a19081c681a1d950c804e340ab0c8e64206cd2258647320136690c2a3399081b330a1519cc804d9982d0ae864206705268574320133828c33aa190819c0ca19d50c804ce063c84d0a21480e016146) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x50524513043345512034210638754102788c0bc231a8903b914a1d914c841dc859a4561032284508a11832068) e10k44Z)
 (e10k44U 0x253651042535234403121048765321062780b43a291882d94a121c994c4157242af0c82640bd5185876341206168a519383844888a130160a7) (e10k44N e10k44Z
 (e10k44U 0x12504154255330213421084736512087c516516840ca110a320620e016029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLLLL : E19B.Tree :=
  e10k44N e10k44TRLLLLLL (e10k44U 0x2092b4132a38bb0aa02ba191819083c32a09018c4a16561d0c840615092b0e862402fe8295874320117d40bb42a09018c4916615d0c8406148930ae862402fe4298574320117d20cc3b2990809d81661950480c6230acb0e864203098465874312017ec132c3a19008be6065a150480c6228ad0ae864203094468574312017ea1342ba19008be50521d94c8404ea0b0aec862402cc9285764320116448c23b299080902161d590c480598a50eac864022c85187465321012022e607404c0e016305) e10k44TRLLLLLR

set_option maxRecDepth 100000 in
private def e10k44TRLLLLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x19c8588c110c90d4144842191d4c806322830cae86403171114875632108a081f113840a921844a09814834069) e10k44Z)
 (e10k44U 0xb03322a9191822a19088439b2a1083769061d950c841bac130ea4c2680bd0297856214305e80ce2552390829063801c087) e10k44Z)
 (e10k44U 0x11458550cc14110cd080885441cda24904121502ac73084209094185476321047a60e05343284508c1881a067) (e10k44N e10k44Z
 (e10k44U 0x951c4854999450d14c08424dd590841fad052e8a6c40300211975463210807054c29b21083c280e11cd94841e4945b03308310a290981a0520a8) e10k44Z))
 (e10k44U 0x53632640545753125463210241096754312030b01c3b1a900a18460dd2194c480c0304e70ca842060d817846532102fca23c1ab210097a505e18d50804b9a4290eca64204fd038476351202d84941bb2a10813820e1d914c804b18538c5c0460941302a166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8545494c94c100c50841e18550c81db2438a5c0c5122248641600e028) e10k44Z)
 (e10k44U 0x31290b0ab20209982191084bb1aa1082f58861d94d08417a2232e8c2a640a40518764253104f818e914a344448c80d00e087) (e10k44N e10k44Z
 (e10k44U 0x442ca2ac80a8682046420f08ca62410e942876354210872317412c40c861142286814826049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLLLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x282a01aa1a18108910832c3a188146d6061d950c482368c5a456101a4889188450a21483804a) e10k44Z)
 (e10k44U 0x2288b29a1832b20902299083423a988138e50619d14c481c7145c84d0851122304a0e026048) e10k44Z)
 (e10k44U 0x546546276540154353310221087654321052f03343aa1900a8f486195d0c8414a1850cae86402a38c187654320151030ea154308260640a8160a7) (e10k44N e10k44Z
 (e10k44U 0x715625061533441435022108931520467e4c1c33aa190842b609a10dd480615302b0ec864210850a3876542107d881c229bb100c202860dd950841f690798591032884a0c4160320e8) e10k44Z))
 (e10k44U 0x28eac48c28e846ca04a860624212d06e84207ba229683742013cd10cc339a1081ee84a619cd0804f342330eca64027120996587421031502c23b1a9081eb24a11d8d4804e992308eac64026b4898743652103d63143a1b29009d31861d194c804d6893e0270819482a01c186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x654636451234035034212108754632017be60bb429a0903cf24a1d158c841d288ba855103308310620e016068) e10k44Z)
 (e10k44U 0x10a8ab1a2b21190a1810a82c3b21908330c0661cd5084191c42b0ec48620c4912578642130624865152a3c04288613032087) (e10k44N e10k44Z
 (e10k44U 0x25143156250404123231084376521089860ec14c40cc11482a0941881a029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLLLR : E19B.Tree :=
  e10k44N e10k44TRLLLLRL (e10k44U 0x214d91d908c195d0c9945085484c021cc9945007ce0cd2ea86420433048721540631ab81b4a1ba89010bc09661d0c80484e030c4e8a06241e23984376120207114c39aa1008ff88661d90c8408241930ec86402402099867452101bf034c2ba31080d680e59c9500c483a86b068ce24040d426837452011fea0ac339a108104451619cd08048022270eca842037d063875642101ac81c3a3299008e91265cd1588405f0872ec86a4023a43187436521017c11da0d410a320342e5) e10k44TRLLLLRR

set_option maxRecDepth 100000 in
private def e10k44TRLLLL : E19B.Tree :=
  e10k44N e10k44TRLLLLL (e10k44U 0x30ace4e8c42a60a80a2648866420b08e6c420189505847632100c4a4241bb290805950561d0d884031260b0e8c6420189284873652100b290a4329b9008594492195cc8042ca150a8e6c420188d08547632100c464421bb290805930615d0d8840311610ae8c6420188a88473652100b250c2329b90085924a1195cc8042c914ca906e042164546548730210b22632c21b8108590d19611cc0842c859c24c50c80e284) e10k44TRLLLLR

set_option maxRecDepth 100000 in
private def e10k44TRLLLRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5605305143464302221107685431028c0c0bc2b1a090458509619d0c482252070eca86421160a485763421089442e616440c86124308a8150320a9) e10k44Z)
 (e10k44U 0x2918a2b2812a192190088243b2990836ec0661d504c81a6c130a8ec6420db1316875432106c2982bc0b21182f748561d850c817ba2290eca6420d2d068762154305b418d452a3904288616034107) e10k44Z)
 (e10k44U 0x3b109ab381a889810122a19084bb2a1908238a0a5d914c8051c5030eca864208e182876453201470c0e60660861484c0d02a087) (e10k44N e10k44Z
 (e10k44U 0x424375062435215032511409864320157f4c1b2c3a18903f9609521d8c841fab0270eca8420ec5038546732107b660c1bab210839c20de158d0841f48a3b053103228520941901a0e8) e10k44Z))
 (e10k44U 0x7315462634151053256420432109685432102b1424b42a1908154a0a5a150c804abd0330ec86420546127685432102b0c23b42a1908154609da150c804abb02b0ec864205451286745321029051433a2990094d2861d950c840a2065b01b0230580a816166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8d18d4900850050cc8421d94c9041d528398588c51422c04c0981a028) e10k44Z)
 (e10k44U 0xace4e862c8a046a68406284212ec8a6402b5e059765432105ad01cba8a181329060e1d950c4816ab050ea8c6402b51817853642015a690bc3229900aa9415e1950c8414f2070aec68420b20928376542104e441ea154188310680c81c147) (e10k44N e10k44Z
 (e10k44U 0x211892292188829aa190871138288430921504a0e026009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLLRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2c4286aa880662a44218c5c102b04a2118250681482600a) e10k44Z)
 (e10k44U 0x15664521345354330124210846537021712c0b43aa1908388432118dd4481c294398590a1128320540c80e068) e10k44Z)
 (e10k44U 0xa2cca82a468a82608644212eac482609f0c18765423104f850ec1463242a0540c80e047) (e10k44N e10k44Z
 (e10k44U 0x1b3a318a28102a1891082ba411b0841e541611d8c84206a88d0ea4862104530865723410822683ac21318841e2c215d188c4206951c0cc50e21443092128260c8) e10k44Z))
 (e10k44U 0xa82a8c4806e2ac8ca66486420210eca86420796068765432103c902a43b299081d5425d4e190480e9185086eca420728c17483652103b650c3b21a90819c0d1e18d50840b384bb0530c209815026106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x48ca4c88aa206a6062484210eca86420f6e068764531207b501bc31aa0903d54891e194c841d3a07a8550c2184320620d01a088) e10k44Z)
 (e10k44U 0xa993209aa9210982190a84bb12a188323885a1d144c81862508f02ac460af12167852431061689709251e04188a13032087) (e10k44N e10k44Z
 (e10k44U 0xcac86ca42a2808a466420f0c8a64211212287465320188e60f113840ca2148250520e026049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLLRL : E19B.Tree :=
  e10k44N e10k44TRLLLRLL (e10k44U 0xf0cce8a04a80620864e46c8a642210e8620ca43ae079865432101d5034c32a19008e98162558d008474c07308642ca02f586985321604182c2c3b2a19080e861224d44819060b06f0ac682403a1828765431021cec0cbb2090298e650de158d048072a84f08c6a024391416875432101c6864b9a0832907541d61d8d048062a0cd0ea8640231d0568573402119881bca310a818e62961d950c840729490ec8a6204390a18657341201c6493ca180ab107521e159d0c8406290d0cea864023308586573402118e41c3b2298810e21861cd91408455886f0c6a84022ac258765432100f603e61640a8150323c5) e10k44TRLLLRLR

set_option maxRecDepth 100000 in
private def e10k44TRLLLRRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x218cdcd80495150c4088411a1d4c8422fa12c8a70e42117ca18746352108be28e616440cc12884a0c416034069) e10k44Z)
 (e10k44U 0x8100a8811a332a19084c32a190834a819e15908c41a52150ea8c4260d288c87654321059a077031c2a87109212826087) e10k44Z)
 (e10k44U 0x29babb19aa33122892a00990834239a9082575095ce11884128a828f0ca6420939098674532104ae513ac1b2108251285d1a0d4841271230eca864209586278436521049430e61643082a0580d00e107) (e10k44N e10k44Z
 (e10k44U 0x99b22892a10aa1810984bb192a083f30c9e58d48501f98598552910bc08290623032048) e10k44Z))
 (e10k44U 0x159d5e109909d500944cd00c48425d950c840d740d2eca864206b6039573210642eea1b42ba19081aa509a15d0c804d32832a8e420c66112368754321033691343aa190099448561d90c840b8a0cb0ec8642059d0387462105334851c33a2990819928a19d50c804c814306cea84205788387563420131828c39b2a10814510e1d8d50840a1047c84d0620680d01a226) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xaea8cc82aa0286404866420d08ea6402ef94185746320175050c2bb1a100bb32461d518c805d28c39859102b082904c0e016088) e10k44Z)
 (e10k44U 0x293a8a30b1aa19a00a821910843b2a1900b048161d950c84181c070ec86402abd183758643210604c13ac321900aff604e1d950841472070a8ce6420b54c28375642104f441ec14c228520921901c107) (e10k44N e10k44Z
 (e10k44U 0xcc6a860862a80264484210ace864211098268735420187e90ea15440c86182320640a816049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLLRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xca480a262646421c44e0a0a488918450928260540c80e00c) e10k44Z)
 (e10k44U 0x33aa8931329a9220218990843b2a190839681a1d0d94841c98c3d04b0a2184190580a816048) e10k44Z)
 (e10k44U 0x6450545400425131233210876524310512386894c3442484a0981c027) (e10k44N e10k44Z
 (e10k44U 0x2086a8602e086acca8464219859103302310a816034008) e10k44Z))
 (e10k44U 0xeca2a10a28008c64e8a62864420eca820650826078765432104590332c3a190822b8161d950c481154068e70ac240805414786532103f2849b43a29081b6415d20d9448100942e8d06a4207e49163785421036c42aa3b1081c20f18e1d914c4810d0c4f086ca2407c46187364512033621bc31aa09019b08e1d950c8409780f98590c10a816034206) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x512562501513543032442106873542107ba90c3aa319083ea305d618d0841e7123a855102b04320640e016068) e10k44Z)
 (e10k44U 0x32bba89830b299238a219010843a91820b33b81e5d950c8419d40d2eca86420ce60597654312067101cb99288232d860e15d90c4819bb050ce8a6204cd98178645320166a90c3b2a19083344521d48c10592220ef0ca86420c5d0678654321062882bc32a189031e40e18dd508419998308eca6240b048387654321049003e9158118320a415032207) (e10k44N e10k44Z
 (e10k44U 0xcae8ca8a462606a428420b0ec684211391184736521088e50ec14c40ac21842a06416016049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLLRR : E19B.Tree :=
  e10k44N e10k44TRLLLRRL (e10k44U 0x19440945895150800590cc8421d8950c40909c10cae8604248cc486732540123a584bb1a920811d1a21d90c94408d07192514a88460b01a0a6) e10k44TRLLLRRR

set_option maxRecDepth 100000 in
private def e10k44TRLLLR : E19B.Tree :=
  e10k44N e10k44TRLLLRL (e10k44U 0x7525813761276357625134440321068735410210690b43a9a090083449a1d50c84041a190ce6a820420ca186753412010649433aa19080832321d8d50408418c30eca6824020c52876543210106267811c04c0a816125) e10k44TRLLLRR

set_option maxRecDepth 100000 in
private def e10k44TRLLL : E19B.Tree :=
  e10k44N e10k44TRLLLL (e10k44U 0xcea80c2e60ac0ca4a428846846210a6e4c8200a8d0853762410054644213b298802830615cc99040151610ae6c48200a8a884726531005050ca329398082824a5195c8c04141150a8e6c0420b0548547630210582642ba1b01082c0d215d18c08416059c24c48c80e184) e10k44TRLLLR

set_option maxRecDepth 100000 in
private def e10k44TRLLRLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5716016323644351202104378210658bb03b2c3a190845c81a1d950c8062dc0acb0e8642116a0387654321086803e91583028a118320a4150320a9) e10k44Z)
 (e10k44U 0x91b3932a2a319a28a1811083c28990232f5a0e59d50c481b3d052cea86402d8a8175824310669322cbb2a190836091260d194805ad4832f0a86240d4e0a98754321065f02cc3aa190831b80e11cd94805a314306eca8420ba4838735642105ae22e60e420c4a0c416032187) e10k44Z)
 (e10k44U 0x420ce8ec0a6480a624a864210eca864208c38154987321046fc024c3b1908232c0865e190d40f6e03290ce62408ca849176845303db40cc3b2990822281951a1c4c811931042cf0a8607b581486752310444854232b90982222321d950c8411081d1c2a87109212826186) (e10k44N e10k44Z
 (e10k44U 0xc842ca62eaca8620644a8210eca86420fe6068765432107f102ab39c21083d54855da0d0841eaa23e0470861444a0c829016088) e10k44Z))
 (e10k44U 0x1d598861d559cc48408d1010c84261d50c840a240d0cea6482050d46786543210284a23c329a090142509e1950c408a0a82d0ea864204dd066875324102866343b2a19081423121d94d0480a11850eca86204504c186754321026e4343b1aa0811401861d950c8409988dd04b0190580a8161a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2a1a290a3ab281a0099910843b2a1900ba58161cd950805d1183a8550c20c4260620b016048) e10k44Z)
 (e10k44U 0xceac4482a0a6a68486624802090e6ca420ae12248736520157e90c21bb29082b830a10dd948055f982ce906a420a985276843521054c197213440ca21480a8160c7) (e10k44N e10k44Z
 (e10k44U 0xa2c2c6a64868804a26420d08ea64210dd4168745320186890f113822861148260540c80e049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLRLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1981154c90514c08c841e1590c84235a83c44e10322862124250581183202a) e10k44Z)
 (e10k44U 0x159e19c94d45095100c4c84215d90c481c33050ce8a6204e158178645320170890c3b2a190838345218dd50841c1183a4560460c8290540c80e0a8) e10k44Z)
 (e10k44U 0x2ce8a66a4c82c0a628086442130ac864209e6449856432104f120cc31aa090276889e1590c8413ca88f0ac864209e1417863541204ec917207410c2904a0e0160c7) (e10k44N e10k44Z
 (e10k44U 0x6a408220c062ca846420ed0a246810799076854321083cc13c3290a1841e521e194d04820f28990d19291821a0540c80e088) e10k44Z))
 (e10k44U 0x33a08213282139b2991a8190a084bb2a19081d981a5d950c840ec40b0e8c6a24074942785634201394a0bc31aa1081b34919e150c804eaa12d0ea86420601066875432102f682c2a3b18901cf30a14dd90840e4183c84d0460a811834146) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x30b8a9923121029822899084bb2a19083d18165d590c481e8c070e8ca6240f294187645321079490c3b2a19083b44161d590c481da207c44e061148260540c82c0c8) e10k44Z)
 (e10k44U 0x1c99944dc9480cd15150c408425d914c8418ac0d2e8c6a402c560583765421060ec243a29b0813144461d518c4818a2150ec8a6420ad50687463520156a82ec14c106290981a0520e7) (e10k44N e10k44Z
 (e10k44U 0x58d49155941010c84c842591d4c40a254832ec8a642111e2497654321088b03710b820a62144250520e026069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLRLL : E19B.Tree :=
  e10k44N e10k44TRLLRLLL (e10k44U 0x1948591c8d591448c05510c084261d18c8406e442a90ec642036d815847632101b6a0c2ba309900cd2a215d18c8405b14508e4ca26029ca18476521301884643aa309900cd1a21d518c8405b0c50e84ca26029c6187465213018826615682680c80e165) e10k44TRLLRLLR

set_option maxRecDepth 100000 in
private def e10k44TRLLRLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2343104224320551102187645308cac0e29454c2a4244681480c80e029) e10k44Z)
 (e10k44U 0x76051025256532464343021108765210346ecc1b2c3a189033e609961d0c805b7b02906eac402d8d413687452105de81c239b2900b632858de150841779070e6c8a420c104578635421060812e516840c8a11831032127) e10k44Z)
 (e10k44U 0xeac4ec26aac8a8464880624210cea8624094d828673541024a4c0c3b229908251511e10d9440928282cf0a862409350a84736520149650e6164128310580c80e0c7) (e10k44N e10k44Z
 (e10k44U 0xea08cc408c6a08662a48420c90ea6240ffd826587432017f8c0b423a989040350a1d518c841eb8c9945a1032284609211834088) e10k44Z))
 (e10k44U 0x45664274371502435236401321087654321031501c32ba181098948d21cd94840bf2446f08ac4025f9214867532102e2851bb42290093d40da1d50c084c4987086eca4205f8c27348562012fc60c23b29908171229ce19148049e906ce906a4025c45168375421027a21bb421a9009710c619cd508409e847c84d0a21480b01a1e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5121456425354043023211087564320177d02ba2c318813a7605a0dd50805d92838c5c09210c2909818816068) e10k44Z)
 (e10k44U 0x3a9b10b0a9aa31882a021910843b2a08192f4a0e55d90c481775052b0e86204b8e819765432105f9124bb2298902f988a5a1d0c48152c070a8ec6240ba0c28376542104de41ea0d420c4a0c20d01a107) (e10k44N e10k44Z
 (e10k44U 0x463525046154013432210865743120880c16a15440c92182260640a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x200ca08264421c0cc5062a885170430921282600a) e10k44Z)
 (e10k44U 0x119589515d91040c0c4c8841a0d5d0409c8a83c84d09110a230620e016028) e10k44Z)
 (e10k44U 0x322892b3ab0a82209981a110843b2a19082a7819a11d4c8054fa830ae8c6420a48a285673420153648e61643082904a0e016087) (e10k44N e10k44Z
 (e10k44U 0xc8a8c68c6864a8464200220f06482ca10ba0787654321085b0332c3a1900c2d815590e1c08616c0686f0ca2050398178436512081c3143b2a190840e0721d950c841c580fa4560922246211428852108) e10k44Z))
 (e10k44U 0x87454217465407525346332011058360217443103c3b2a190821781a1d950c8050b40b0eca8642085603837512064422a1b42b9a090201509a15d0c805022826f0c8a4206bd0386745320140a50c2b39a1081f924a0d9d50840d91070ec8a64027c46187364521032621bc31aa1009950961d950c8409580f98590c20a8150321e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4e682ca60a86484086242a12aec86420fb2849576431207d7414c29b2100be888661158c841de40ba835083122310981a016088) e10k44Z)
 (e10k44U 0x671642465452632503034211046387510265ca0ac3b1a0902df448de195084157a070ea6c8420cbc646874351205c0197412c40c861841482a0a7) (e10k44N e10k44Z
 (e10k44U 0xcc60aa2864a880624a4210cea86421141848657431028a4c0e317040aa11142606814826049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLRLR : E19B.Tree :=
  e10k44N e10k44TRLLRLRL (e10k44U 0x89715641263552652344401321092865431022b40cbc12a1809138865e1490c408a424e50ca86204558167825430122690b3c29218811444a1cc995040888c3a21845c04c0a8160e6) e10k44TRLLRLRR

set_option maxRecDepth 100000 in
private def e10k44TRLLRL : E19B.Tree :=
  e10k44N e10k44TRLLRLL (e10k44U 0x3aa0288a2b1829b3081a219108431b8a12807534218dd054803a9910ce6284a01d4b08673415200ea5443a31298807014a1d19484c0380990ec84a6201c0328764521300e016631432c20a816105) e10k44TRLLRLR

set_option maxRecDepth 100000 in
private def e10k44TRLLRRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x3a91b128a21921a8009083423a9908461505a1d50c8422fa2490eca642113d038473652108b050f113840c921844a09815032089) e10k44Z)
 (e10k44U 0x26534154350532243210102178564306a8c0a314038a9b5d5419209c144dae9510c8e046a2cfc5868742053167e1c619494c2911880a8160a7) e10k44Z)
 (e10k44U 0x10a9bb210ab322aa1182099084394b2a0823b904c9e5950411db032704ca8208e8a178326541047430e61412846604c0a816087) (e10k44N e10k44Z
 (e10k44U 0x2811abab2b210a1a190908032c3a1890401609921d4c409ff302d08ea6204ff1418574631027cc50c3aa318813e81861d194c841db88b945a101a2846094130320c8) e10k44Z))
 (e10k44U 0x2b3b2ba18aa0818a31a128119084c32a189017280e1d950c840b8b08f0c86402a5c1838765431202dec13b42a190816e6061d94c8050b6a86f0ac862405b1427856432102d6a0ac3b2189013640e19d14c804ae9430cea6842058c9185764312027241c3aa3190815c1861cd9508409b887985902a04c0d01a1c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa2cc48aa022c6a8086644210eca86402ece05758643201764c0c32ba1900ba230615d90c841c810ba456092114230520e026088) e10k44Z)
 (e10k44U 0x64171256440556352303142109765432105d3034ba329900ae88161cd90940573b0b0eca86420b99848746531025cac0bc329a0902dc449e1914c8415120d0e8ac6402aad058457632014e442ec14c1842a06216016127) (e10k44N e10k44Z
 (e10k44U 0x603452554541143023210976345120875117809c20c52124308980a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLRRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x11506544343520221107685432018dac0bc322990846e509a1d50c84235a07985910321852124308a81503206a) e10k44Z)
 (e10k44U 0x6a248ac26628a4c0ca86421c44e02488c1504a0e026008) e10k44Z)
 (e10k44U 0x81518dd8d49c58d14850c0842611d4c84142485308ea6402a16419876432105050942b3a190827624a1d518c8413c8c50ea8c6402a00618765432104e219740ac20c620580a8160e7) (e10k44N e10k44Z
 (e10k44U 0x3a81b02b1a0a88221a911083c22b189041850961cd9048207a4290eac6240f9d038746532108306242bb1a10840f24611d94c841f390bc44e10322851092160340c8) e10k44Z))
 (e10k44U 0xa293b3ab08b2a1aa199190a004b41ba1081e588a5a0dd0804f244330ce68420796129867342013c908cc3b299081c683261d94c840c440b08ec6a420764928476352013b048c3a1b29081d918a1d0d94804ec0c3e0270831482a016146) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x125251514643403252109762543107c910c3a2b19083e3505e19450c81e5a23855a0d2106310700b01a068) e10k44Z)
 (e10k44U 0x4109950109cd94c8d4c8050426158d08419348530ac68402c6e41986354210613124bc2a1900b2982661d50c8415fc0d0c8ea6420c84c286574320162a60f20b420a460a8118340e7) (e10k44N e10k44Z
 (e10k44U 0xc8a648a6860a068244220f0ca684211391484376510289260ec14c40ac11482909818816049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLLRRL : E19B.Tree :=
  e10k44N e10k44TRLLRRLL (e10k44U 0x1c0984c0958585161cc8d94110c8421950c481c56e0ad30a864204170486534102715b81b4c229890105c09261d8c8407fe02d0a86240e2b68596854321020b423429a08138ada0e5a114c48082d05290ec64203fe819876532101f704cc3b299080cb81661d58c48065c072e8a6402c3b5236874531201ea912cb9b20900e94865d0d4841876a2ad0ea864203d5145976342101d288a43b299080d341521d58c48069a06f28a6402c3b4a38674531201ea514ab9b20900e9285e50d484187692b0cea864203d4949576342101d248c23b299080d321611d58c4806990730c6a82402cc239865342101660ace0e408c160343e5) e10k44TRLLRRLR

set_option maxRecDepth 100000 in
private def e10k44TRLLRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6a82a84a80468a26421e0470912184a1142488c1282600a) e10k44Z)
 (e10k44U 0x19c0d44c8544c8090150c84259d50c841bdd0398304660861484c0d02a028) e10k44Z)
 (e10k44U 0x22b0b1a92182a28a89812190842bb21908266612159d0c80532b030e8ca6204991418756342014c228e61641242304a0e016087) (e10k44N e10k44Z
 (e10k44U 0x314621361653545432021095764321082f424a32b9881413a065d4d9040a07c432eca8624102a12986543210801034c32a19083fc80e14d9d080603183a436082914310a8160320e8) e10k44Z))
 (e10k44U 0x19c4418d5d519195148c908c04425d950c840dfc0d2eca864206fa0575684312036cc132c3a19009b5605d9214c480d5284d08ea64206954186572130437492b43aa19081b3491a1d50c804d7a42b0ec86420555065876432102a682c3ab1a1081921461d914c840af04b8c5c04a098190161a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x57036642215543443251010648753210786c121c3b29083c260610dd58481de985a8551032184a08a11834068) e10k44Z)
 (e10k44U 0x40ac70f0eac82844a686420212c8ea6240c424298475321061d20bb2c1908230b8965d914c8418544930e8a6420c162197864321056702c2a3b18902ed30a151d8c841749830ae8c6420b48a18764532104ec12f20b420c460a819016147) (e10k44N e10k44Z
 (e10k44U 0x24ac820a84aa064286420ed0a8624110d82768543201888c0e915840c92118218520d02a049) e10k44Z)))
 (e10k44U 0x283082b2930a2a10999a100843b10aa019210ca59c94410c9085990d28a51c00c80e046) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x67245355364310404312210973654120737214bb1aa10839d89218d5d0481cc185c82d083142228640e016068) e10k44Z)
 (e10k44U 0x9d94d08d050c19950840d4842519d4c8415a50928d0a6402aca81987453120563114c3a29900aa588661d90c8054b4230ea8c6402a846186573420152228e90d820a610580b0160e7) (e10k44N e10k44Z
 (e10k44U 0x1414ddd58114490d0c04884219d50c48217b0486cb0e4210a58148765321082c84c2339a9084162461d0d94842050c39859101a88520a4150380a8) e10k44Z))
 (e10k44U 0x1380b0931a0299228aa19084c3192a081f784661950c840fbc0af0c468a207dd217864523103ee84cba319280a3029619cd50840fd94926e48ac2071ca18743652014604ccb3a992081fb2620dd099440e392326eac482071c8983765421038e42c3b1aa10818d0965d94c9040c6833c14d0aa0861901c1c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x64235202513150432109875243107e5184bc2298903f38921d94c5081e9071c42a8909c4428920981c068) e10k44Z)
 (e10k44U 0x65105371650564203443122108675103246a103c3b2a190834f81a1d950c841a740acb0e86240d3a03876521034696c1b2c3a1890334609961d0c481a1b02d0ea86420cd52156783412058481c32b9a108335305961d0c48161106cb0e42608d2c658765432106683243b2a1908343185e158d08416108b0eca86420b082587654321049803e9158228460a415032227) (e10k44N e10k44Z
 (e10k44U 0x828ac28a6a4606244a820ace708421141215768342108a088f811c40a861444a0c829016049) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TRLLRR : E19B.Tree :=
  e10k44N e10k44TRLLRRL (e10k44U 0xc6ed08ae66084ac826a8ac644202130ca8640229605785624103148c2c33aa19080a36121d950c48051304cb0e8640228581786354120140913439aa10089e48561d90c8404da1890cea64202190587365412013e61439b2288109e306159cd04084c92308eca642021c8578643510212e18ea1540c80b0161c5) e10k44TRLLRRR

set_option maxRecDepth 100000 in
private def e10k44TRLLR : E19B.Tree :=
  e10k44N e10k44TRLLRL (e10k44U 0xa628ce82e6ac6ec48ace2a086640421308ec642013a4476854203109121cc23b189004690a611d8c40826c8330e8c642013a2476584203109111cc3a3189004688a61d18c40826c4330eca62401020a76985421007701ac23b190804e5125a15080c424286b08ec62401194258476310209aa0ac3a3190804e4925961080c424246b0e8c62401192258746310209a90a43b29890040428da61508401da070a8ec6420138c469854203109061c2a3b189004630a151d8c408269830ae8c6420138a469584203109051c2ba3189004628a15d18c4082694308eca62401008a63985421007641c39b2a10803610e1d8d508401b047c80f00b01a404) e10k44TRLLRR

set_option maxRecDepth 100000 in
private def e10k44TRLL : E19B.Tree :=
  e10k44N e10k44TRLLL (e10k44U 0x119c151a0d518dc11ce0e01944944908421d948410c1040f30ec8642007e0698764320103f02cc3b2190801e80e19d4c85000ea8d0cea6420807545685743210038a24a419083281750d20dd948400da84906eca40206d4186573214003a93432b9908201d495a1d50c8400e2492870420ca05d23487365210036912439b290081b4860dd8481500d21690eca64200650a48765320103284c3b29082181041cda1d148400b20c6d0e8a4020590536874521002a81b43a990a001d319a1d4c84100e98b0cae86420070c449832106502e61c21bb290801b30a10dd948040d982d0ae64280074a668573210403a52c33aa190801c29124e0841940b94708e6ca42006ca2847365201036509c3b0902a01a22e11d94c8400c91508eca64020648978652104302043b1c3a29080162198e1d148040b10ac70e8a4200548376832105403429bb241a908019149d920d48040c8a2cb0e240860404787365421002c23439b2a1008161161cd9508400a886ec70420a806833768435210032193b421a9008190c595e04810c0804f0ec6a84200582687635420102c12c3b1aa10801508d961cd08400a0270eca864200500b87654321002203f2134038763) e10k44TRLLR

set_option maxRecDepth 100000 in
private def e10k44TRLRLLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4042c26a8a62a80846420b0c6e840312d2158673420189888e915840a83112310a816034049) e10k44Z)
 (e10k44U 0x267127356416053541430221068302541767f03c3b2a190836481a1d950c841b1c0b0ec86a240d8a036487531206bcc12c3a1b009336444e1519c4817520706eca8420b54868765432104a403e5168288448c41a034127) e10k44Z)
 (e10k44U 0xbb2a03a1bb20aa9989131920083c19288321bba0e521d4c8411ad05290ea64028d2818327510643bf11cc3a2990822a88a61d14c80509c4330ea864208ba1497863420142f08cc3b299081ef81a61d94c840f240708eca64027f88983765421036e41b9c32882123218e1d0d94841120c50ea8c640281c6187563420141828c31baa1081be10e19cd50840d5847a43608298816034246) (e10k44N e10k44Z
 (e10k44U 0x30ab131aaa19a820209910843b219028bf260dda150c841fab04eb0c86402fd98138765421075881c2a339900be23060dd590841cf107b053103228520941881a0c8) e10k44Z))
 (e10k44U 0x8c646ea8cac8064288a4a206420f08ca64204d94278456320126ca0bc31aa081135485e194d04809aa250e8ca64204d8c287456320126c60c3b1aa0811352861d94d04809a925c44e02604c0a816106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x223640346654355143022105783641207389142ba3190839628a15d8d0841d0123e047103228460a412816068) e10k44Z)
 (e10k44U 0x4a6428a60a48a8608642210e4ca8620af1418765421305380e649643244288c18816047) (e10k44N e10k44Z
 (e10k44U 0x1459c5955090500ccc8841da150c40a1b302f0ac682410cd428765432108665266164218490c22a0540c80e069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRLLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x22a48684008a6a26421c44e102a0661148260540c82c00a) e10k44Z)
 (e10k44U 0x4141451481510cc488421d4590c81c01c190d18a9122248681500e028) e10k44Z)
 (e10k44U 0x11c6159890c54408c90150c8425a150c84138d092d0a682409c6829685432104df40bb42a1908271611da14d048138b04ed0a864209bd818673542104d850ec06c08c190580a8160e7) (e10k44N e10k44Z
 (e10k44U 0xac2c40e468a86c4862a04210846c20af07a078765432108430343b2299084208161d950c8420fc06d08ea64210654168745320181090a43b299083d540e1d950c841c400fc44e08a1845209815032108) e10k44Z))
 (e10k44U 0xca624a8a64ca402268806421308ca64206f241748653210380c0ac3b1a1081a3446195d08c40dc9910cae8624071cc485476321030260c3ab211881911621d1894c40b68a386560b104a0b016106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa46c6a2248ca2c8084664210eca86420f42067856432017a102bc32299083c648a1d194c805e3183c44e0a2148250520e026088) e10k44Z)
 (e10k44U 0xa84acac824c8c0a8660642420aec906240c3d2258746320160690baa34189030f30a151d8c80581982d0ae86402b8c518675432015c618f2134406a21480d01a0c7) (e10k44N e10k44Z
 (e10k44U 0xa2cca2244668a86042090a6ce2051152184763512088a496a1544068310a310981a032049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRLLL : E19B.Tree :=
  e10k44N e10k44TRLRLLLL (e10k44U 0x746265173541763215432265013409765432101b1034bb2a19008d88155a0dd084068244ad06e8402341215867342101a0892c339a1008d044521d94c8406021890eca642028d0648765320114682c23b1a9080c824a11d8d4804641230e86ca4203206287436520119030f811c1482a0161a5) e10k44TRLRLLLR

set_option maxRecDepth 100000 in
private def e10k44TRLRLLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1400056541322108765432108d106703312a8851704309212826029) e10k44Z)
 (e10k44U 0x54d9dd459590c49150c088421d88c41156cd072cea86240de2829586342106c540cbb22990837991260d194841b1c8330ea86420d5e09987543210665034c3aa190832680e11cd948419c14306eca8420bb08387463521067228e60e420a4a0c416034167) e10k44Z)
 (e10k44U 0xaa198ab31a8221a990112088394b42288245a04e4a19504122a83264eca802908c1976325410486196052c3484508c1482a087) (e10k44N e10k44Z
 (e10k44U 0xa20aea2c64ca86886244020b06e8c204fb9415873641027fc90c29a3b0813da3060dd590841df90bc44e101a285108c16032088) e10k44Z))
 (e10k44U 0x76554665345260424301231078625431030290c3932a1881843061d194c480b4899a8548c50c40c80e066) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x42c0a6a62c6a828806a44212cea86420ef68296754321077940cc23299083b190a6194d0841d9c23943a083148228640e016088) e10k44Z)
 (e10k44U 0x25664512350523404312109862543105f110b43a1a9082f74c161c590c8157242d0ea64820bd5188765421305920e709291d04888a130160a7) (e10k44N e10k44Z
 (e10k44U 0x1d8c1514c491040d08c8425d914c4821f5052eca864030fe8198465321087b21630f020c460a82485412826069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRLLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x60c0a2a80a8c2646421a45610330889114320a21483800a) e10k44Z)
 (e10k44U 0x1148550c941055440c90c841d6190c481c8b05b05308a142230540981a028) e10k44Z)
 (e10k44U 0x312b2a100a9a311a9b180a1084bb2a1810aa180e1d91480c5503070ce8a6240a7d8286754310253cc0c39b2a081293505e194d08414ca28d0ea86240995038376542104b841e5168148230620d01a107) (e10k44N e10k44Z
 (e10k44U 0x72346651610224554303210648753120856c1243b1a908412444e195d0481f7a07945a103288448c41a034068) e10k44Z))
 (e10k44U 0x57210236505717633404143221084723106541303cbb2a190820881a5d8d5080503c0b2eca8642081a03975231064372c1c33aa189020560a19cd50409023030ae28640c80d45876453210404a23c21b28812015059e150c480fca1508e4620ca485076875432103a2833c31aa1009dc415a1d50c840e520708e6ca4027d8a183765421033041c39a329009901161d950c8409400f985904a0c416032266) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x747655401426533034212106873542107d2911bc32a1083ad40da5cd48105f29870eca86420f6cc28765432017c460b9c32a10839f20de0d950841d2887a855103308320620d01a0e8) e10k44Z)
 (e10k44U 0x554624037176465332324101048765320165084c21bb290832630a151d8c8058d1830ae6c8402cb4a18764352105e41a6c14c40ac2098150260a7) (e10k44N e10k44Z
 (e10k44U 0x2caa2648686024a4210eac864211524198615432089b10e25463c0829062306815032049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRLLR : E19B.Tree :=
  e10k44N e10k44TRLRLLRL (e10k44U 0x501647063144476463213552320108765431201fd8343b2a18810fec15a5d50c84087608730cea42042f0239867520121780cc29bb10810388a614dd880481c4330eca642040e0a98765320120704cc2ba31080e081a615d188047040a906ace42040d42483567201206a0a4339a908103449219cd480481a2270eac8420381063875642011c082c3a3299080f312a1d194c804798932ec86a4203cc329764352011e618da0d4106320382a5) e10k44TRLRLLRR

set_option maxRecDepth 100000 in
private def e10k44TRLRLL : E19B.Tree :=
  e10k44N e10k44TRLRLLL (e10k44U 0x2ea8c6c682a46e8aca8864c6042212ce8a64201aa829647352010d540cc239318086984661d188c4034c150ce8a64201a9828647352010d4c0ac239318086944561d188c4034a150a4c8e6021a0c18562743100d0516c04e0a41480e145) e10k44TRLRLLR

set_option maxRecDepth 100000 in
private def e10k44TRLRLRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xca4c2ca60c8686a0442210ec8a624116d224785631208a481e915840cc2114308a416032049) e10k44Z)
 (e10k44U 0x653654304043224321110438765210684c0ac23b190836b52215d0d8481b5960d06a8e402d085286537402168416629454c2911880c80e0a7) e10k44Z)
 (e10k44U 0x370546672565202433104321094875321047740cc3a2918823a8855e098d0411ca43086eca4208e4c187536421047030e90c1168230540981a0a7) (e10k44N e10k44Z
 (e10k44U 0x5c95d8484158d4d0c9008421d950c841fec0d0eca86240ff2036487531207a8c13c2329900bfb50521d94c841d9207985908610a320a4150320a8) e10k44Z))
 (e10k44U 0xc2aac8eca28668ac440864210cea48620558929675421302ac4643b192a0814c0ca5d8d48500a6059d04a8a50c20c80e086) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x645615350452643034212108765432107630332c39a1083a760619cd50841d114398590a2124310580a816068) e10k44Z)
 (e10k44U 0x233a12b2a10231299a018890843b2a1900ae28161d950c84170c06b0e6c8402b6d2138765421052681c3a2b1900acf30615d8d08416512506eca84209d08378365421051422ea154308310680c81c107) (e10k44N e10k44Z
 (e10k44U 0x61452364251105434321098465321087321710b820c620921504a0e026029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRLRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xaaa62486c02442a18951910bc0829062a0941303200a) e10k44Z)
 (e10k44U 0x8acca688a486a8606224420c90ea6420e2d8168573412070c89433aa19083862321d0d94841c20c3a4560921842a0540c80e088) e10k44Z)
 (e10k44U 0x2314562635460554320431210964753210509224ba42990828390661d4d0481414250ea8c64209fc618765341204e219740ac20c610580a8160a7) (e10k44N e10k44Z
 (e10k44U 0xc68c086a240a8624420f046c28a10556057386421083ca143990b2a0415381d60d184820f149c0ca915218490921880e088) e10k44Z))
 (e10k44U 0x60e68c2062c8a6a2ca4864208410a8ec64027a2055847630213d101a31c3a80919350521d8d4480ee22470ace82405b90364387510232660c23b1a9081dc2520d59d0840b710bd04b08611423062106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x527614312424016045323108765432107c10343b2a18903df80e10dd94805e5183b0530c11482a0941881a068) e10k44Z)
 (e10k44U 0x9a3b39b0a32929892a190803a429081b2bc90e6158d084193c8530ac68420c9641987354210621114bc2a19083198265e18d08415c406f0ca64028c8cc386475321064461429bb210832030615cd908417694506eca8420a90838736452104f221f20b420c460a812834187) (e10k44N e10k44Z
 (e10k44U 0x1509589510d8cc049048421d950c84227c0d0eca8642113a0548376521088ca0e3170304921182a09414826069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRLRL : E19B.Tree :=
  e10k44N e10k44TRLRLRLL (e10k44U 0x303b80a13232a33929ba918a1900843aa1031890181e5d950c8408040d2ec8a6402402059547630211ff01c393208298fe60e119d4c4807eb0508cae62043f5818647315021f292b43a299008e84921951cc40877a430c86e2a403e5166875432101d08a432ba18900ef44a1d50818c43c20eb0ec8642033d0658746320119e82b2a4398108d440e0d5d900845a1070ca6e8204390618657341201c829429bb20108b710e19cd508045704b0cea684202b8168765432100fc03e915818815032305) e10k44TRLRLRLR

set_option maxRecDepth 100000 in
private def e10k44TRLRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xca66cc24880a4626421a4560c0a28460c8290540c80e00a) e10k44Z)
 (e10k44U 0x74751706564364522332401108946230156ecc1aa43b1890364608d1e158805b1302af06c8420d71223876542105f281c21bab100b5b3060dd9508417d1070ea6c8420d80647836452105f822e915840c8a11829052127) e10k44Z)
 (e10k44U 0x1949d4905989145950c10cc841a1d50c8412d2430ce8a6240964a18764352104b230f811c1182904c0a816067) (e10k44N e10k44Z
 (e10k44U 0xa0e0a6cac82486a86240420ec86420b1036078765432108190343b2a190840b8161d950c842054070e86420acf9183876543210812c143b2a1908408605a1d50c84202a42b0ce68420f190386573421080a60c2bb219083c620e1d950c841c180fa45608a118320a415032188) e10k44Z))
 (e10k44U 0xab09a312a9ba2813191a0120884bab219009b181655d90c084d8c070e8c6402a68183847653120360c14233a98091af60611d8c8414d028b0e8ca64206c14486475310235ea0ac33a19009734155a1d0c084b9a070ae8c6240640a283765402129241c3aa319081901921cd950804a488b985904a0a41481c1c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1589154c50198d50408d0841521d8c841e0b04a90ec6402ef18158746320176090c2a3b1900bbb3061d518c805d68c3a456102a28460a4130160a8) e10k44Z)
 (e10k44U 0x322a2b329209a9181908a04bb12a18830c885e19504c8185a130eca48620b9c7087216543054030e894c3444289416026087) (e10k44N e10k44Z
 (e10k44U 0x51613542405304251321087564312088901f113820a61148260540c82c029) e10k44Z)))
 (e10k44U 0xd8115c5594c584cd514c8890040e5e19084092603270ec84204928198763421023f08cc3b2190812282a61d9508408c4066ec50a8204792173268541023c60b41b92a0811c14619cc950408e06332330a11440b01a126) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6545046654314351322021087654320173702b41baa100b99506159d0c805c790bd04b086184320620b016068) e10k44Z)
 (e10k44U 0x5424267615043455431302210876543210567032a43b19082a360995e10c80555b02af06c8240a512286475320155060e9158228460a4128160a7) (e10k44N e10k44Z
 (e10k44U 0x3892c118a3009a932a01908241ab390842150521d94c84210a1270ea8c420fe50384537621084250c2339a9084212460d5d90841fc9079859103308310a8160340c8) e10k44Z))
 (e10k44U 0x3128990a33b820ab2a1921810843aa190b01fbc19e5950c841176090e86420ca55b03598743210457812cc3a1900a28c061d8c84150e048730ae684208924298573420141120cc3b219009ff82661d8d0840f640d30ec684207620397361205438091b43aa1908224489a1d50c80504242b0ce684027fd115867432103d8832c33a19081d840e1d948410d110c70eca86420870628765432013e830c39b2290819e10e5d8d50840cf04758390428a8160342c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xc90450d5404c150c88421d950c841f9443a8518d1212488c80d00e028) e10k44Z)
 (e10k44U 0x715062264151763234435021097325410658b82bcb2a1908341c125c850c1593e606f2ca86240cfb0289436520167980cc1a2b100b3890661950c4819d41530c86a420c820598653421062b01bc21b2900b38485e158d04819d224f08ca6420c810578564321062a81d60e410c310a8160321a7) (e10k44N e10k44Z
 (e10k44U 0x5521425653040423132107563841028a490f811c40a86148490c428816029) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TRLRLR : E19B.Tree :=
  e10k44N e10k44TRLRLRL (e10k44U 0xa2cca6e284c26ae6ca488064210cae86420250c186754321012850c3ab1218808f14a5d59084c0478990eca4862023c3297654213011e166c14a3140c80e0c5) e10k44TRLRLRR

set_option maxRecDepth 100000 in
private def e10k44TRLRL : E19B.Tree :=
  e10k44N e10k44TRLRLL (e10k44U 0x33a0b2293aa1930a39b180aa92181084c3b2190804081a61d90c8042040b2cea826400fd4696754130207ea2b42ba190803e511a15d0c4801ea84d0ae862040f54196574132007e934b2ba098103f495a1d50c8401f248d0ea862400f52268754310207a90a43b2990803741921d94c8041ba0ad2ea826400fcc669754130207e62c32ba190803e312195d0c4801e9850cae862040f4c169574132007e5334aba098103f29619d50c8401f1490cea862400f4a286754310207a50c23b2990803721a11d94c8041b90b0eac862400f05287564310207828c3a32990803211a1d194c8041908b0eca862400f03287654310207818c3b22990803209a1d914c8041904bc84d00e016444) e10k44TRLRLR

set_option maxRecDepth 100000 in
private def e10k44TRLRRLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1d5c19905490d0d44808426150c805a26b070eca8642117d826587432108b8c0b43aa1908458485619cd0842242070cae68421160c185764321089041e915840c8a118320a4150320e9) e10k44Z)
 (e10k44U 0x604521743557345326324011078521403661941cb3aa190835ca0a5a114c805b4d02eb026804cbde439865432106d5214c32a1900b5b90661d50c841ab41930ea86420c760598754321065b01c2bb1a10833a24a0dd950841689070ea6c8402ce4618736542105a421e60e420c520a8150321a7) e10k44Z)
 (e10k44U 0x1b2a3aa31a101b928930a90a1804194b2820a3748d1e0d9484115a448f06ca40289d2148675320142c849bb4229081c240ce249941051b986e870ca4208acc274386520144e60c23b29900a16225ce1914840e1106ce906a4028585168375421038421bb421a900a160c619cd50840e1047c84d102a88520341c6) (e10k44N e10k44Z
 (e10k44U 0x29029902899219288a04c328a1903fa845e189504c1f18c9a450cd820a448a411838048) e10k44Z))
 (e10k44U 0x7657614524756604543230312109765432102a9034323a9908153512191d4c408a9282d0ea6824053d125876432102788343aa3188114a1861d94d0480a1065d04b0610580a8160e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5262365064514534103221087654320175102c32ba18813a7606119d4c841c690ba855092184260620b016068) e10k44Z)
 (e10k44U 0x657532746236410523041321097654320159902cbb2a19082cb80e55d0c40994e286f0ca86420b2942786543201586a0b43a29900ac2485a1d50c8054ca0ad0ea86420a690387643102559261c3b2a19082c830a1d950c8056098308eca6420a1c838746532104d421f1138148260540c82c1a7) (e10k44N e10k44Z
 (e10k44U 0x14859c595148d0144cc8411a1d4c8421aa12c8a70e4210d4a187463521086a28e6164304a2128310580d00e069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRRLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x60a84602828a6a46421c44e10322460928260541283200a) e10k44Z)
 (e10k44U 0x3b2a8bb30a28921a011990832c3a1890383609961d0c481c3b02d0ea86420e112186573421070860c3b2a19083831921d950c841c38c3a45608a118290540c80e0c8) e10k44Z)
 (e10k44U 0xc4006c40c86a6a42a864210ce86a4209f0b08765314204d61c7112a2c42484a0981c047) (e10k44N e10k44Z
 (e10k44U 0x24c86000a846a8c6242130e8a642108a249872634107f510c4baa118842286225d890c41fd423c12a8849d0428861901c088) e10k44Z))
 (e10k44U 0xcae2084ca06c8a6a446086482212eac8640277a059657430213bb01c3a31180a9a160e15d90c480ee3050ace6820476d8176385410235ea0bc32a19081da431a15d0c804bd20ab0ce8624060d0385746312039c5141b3a289014a20e191cd4408c58a3985904a08c14834186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x3a9321b11b2009a82109908433a10829bb690e61950c841e7c8530ca86402f4e4198745321079b114c3aa19083b880e1d90c4149e91870eca86420f24c28765432017a260c23b299083a420e1d194c841ca087c42e083148260520d02a148) e10k44Z)
 (e10k44U 0x2b093a28b91a21993192a0804c232990831d9125d194c4818dc852ec6a8240c362296853410263108cc3b219082b980e18dd504818a9850ce6a8240ba0a283764521054241f10b820c4a09212834107) (e10k44N e10k44Z
 (e10k44U 0x1951940c490514c8c841e1950c40a24a830eca8642111cc487654310289660f113840a8a1242505811832069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRRLL : E19B.Tree :=
  e10k44N e10k44TRLRRLLL (e10k44U 0x11d459d50905a108d9409d0c40c8425d950c80470c0b2eca864203820395361204714e91ab41ba1080dd4895a0dd080468a4326a2c408e29d135867342101ba892c339a1008d144521d94c8045e2126cb0e84202a10536587421014681c321a88138db24e11d8d48406c92508ec6a4023189184756320116044c1b2ba10809b20e1194c409c6d8c70e86ca4203646287436520118c30c3a3299008b012618dd508404d8870ae6c84202382387563421011c09f811c1482a01c2e5) e10k44TRLRRLLR

set_option maxRecDepth 100000 in
private def e10k44TRLRRLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2103545435403212108765432108cc0768552412cc20a418d02a064029) e10k44Z)
 (e10k44U 0x18091c8c20d45010d4950c48411ce158481ae2828f0ca6420d4d0936874521062082ba41b289035c285d1a0d4841a9922c6f0a8420c408554873201969831c3b229890374189e10d944819f0c30e6c8a240bc4437863541205e211e616440cc10a816034167) e10k44Z)
 (e10k44U 0x18ddc4d0999054d4491410c8421d950c8412b3090ec8a6240959828765432104aac0bc1a2b10824b505e1950c84125a130e86ca42092ca187563421049648e61640c42a0580d00e0e7) (e10k44N e10k44Z
 (e10k44U 0x60a2c6c8084a48a820646210eca62084fcd83658743210806c132bc21900c04605a11d4c80600a8290eca6420e81038674532107bc51423b299083b920de194d0841e6865945a1032284609412832108) e10k44Z))
 (e10k44U 0x67161254325017756543203421098654321033f034c32a190819e8161d90c9440ceb0d30c42680a5a585876543210338c243b2a189019b60a1d950c804cd302d0e6a8402649216875432102d883343aa19081654161d914c480cc9850ec8a6402660c186753420131648c33aa190814b21a19d50c840a390ba8550320640e0161e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1144941c5188d508c04d08421d950c481e0c06a8f0c6420ea58158763421076a889c3ab210839240e158dd0841d1943945a0a210c310680d01a0a8) e10k44Z)
 (e10k44U 0x36251721346561053404322109657431205fd214c23a99082f9905d960c84117b44b30ea86420bce249874532105bf10cc3b219082a781615d18c841689430eac68420b1c518764532104e212f20b420c620640e016127) (e10k44N e10k44Z
 (e10k44U 0x437655025213013443210658743201882c0e616440ca2124308580a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x651436435020212104365217808e503c3b2a1908471819e1914c80638c0b0e8ca60431c6038765432108e003f113828292224611424a098150320ab) e10k44Z)
 (e10k44U 0xe846cac28a462020a88642130ca86420e5244986453120729213c32a1908394511e1914c481ca285c41e0430921504a0e026088) e10k44Z)
 (e10k44U 0x151885019545d4904c8c10c8425d950c84156c0b0cea86240ab182748653210556c0bc232990828e505a1d4d08414da22d0ea864209a50587536421050e30e5168148230640e0160e7) (e10k44N e10k44Z
 (e10k44U 0x192a08212a1900884c3b28990424825219d4c40a1220d514a8e0a704609412826048) e10k44Z))
 (e10k44U 0x62870231401562173640554321087432150643d03cc32a190821d81a61950c8410e40b30c8a624087203875432610436c34c2190a831436161d950c8410d3093084620ac50d83876453120434c143b2a1908219605e0d158840fb282f0ca864207d90987254130623483bc321a9081e9419e190d4840e7a0af0a86c24073d038743652103ec50c3ab1a1081f6245e14850c188d10f0e8ca64207a48687465321039e42c3a2b18901cf20e1d950c8409600f98590310a8160342e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x184950d541d5914c0c8508425d950c841f85092eca86420fba819865342107cd08cc32299083c181a15cd90841e4143b0330829842a064160160a8) e10k44Z)
 (e10k44U 0x302546606255732413140321085743102655d21cc2b1a10833290a6158d080597c8330e6a8402c122197854320165904cbc31a1082bf80e1d90c80557c1870c8ea6420cc4c286475320164060c2b9b2100ad72860dd950841569070e6c8a420a004387643520159818f20b420a460a8130341a7) (e10k44N e10k44Z
 (e10k44U 0x3741654543220253314106538742018a0a0f213440c92184460a818816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRRLR : E19B.Tree :=
  e10k44N e10k44TRLRRLRL (e10k44U 0x4c2e6aea06c402ac46028886420f0c6420a846a83968543210233414b429a100919a05da0c841508d48730ca864204664298653420123320bcc29920811080e618c841508d306ed0a8642046582768534201232c0cb419082a11a50de1950c8408ca84f0ca684024654169853241022081c339aa10811020e1d8d50840880878c1c8188540b01a206) e10k44TRLRRLRR

set_option maxRecDepth 100000 in
private def e10k44TRLRRL : E19B.Tree :=
  e10k44N e10k44TRLRRLL (e10k44U 0x2bb0829b029030a2a10999a10843b2a1908078382191d4c8403d1830ae840c621d4a88574632010ea514baa011b08751c25d50d80843a8c90eca286041c0329675410320e0166434a2940c80e105) e10k44TRLRRLR

set_option maxRecDepth 100000 in
private def e10k44TRLRRRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6162005340545413232109854320168ccc1c3b2a189046460a1d950c40a2d302b0ce6824112d0385764312089641e915840c8a118310a2148340a9) e10k44Z)
 (e10k44U 0x62318215632174645540321087534216068b833cb2a1908373c121d08c415937606f2c8a6240dcb027965432106df80cc1a2b10834690661950c841a341330c86a420cc60698643521064301bc21b2908346485e158d0841a3222f08ca6420cc50678465321064281d60e410a310a8160341a7) e10k44Z)
 (e10k44U 0x210456654452105143303221059764321048b80c4ab21900a429062594d084121c4530ec864208ea0385476231048260d30c12c8250620b01a0a7) (e10k44N e10k44Z
 (e10k44U 0xcca6240a6a8c86a86442020d068ea204f614158763412080089431ba28813ea30615cd90409fe143c44e101a484a08c15032088) e10k44Z))
 (e10k44U 0x15189151495d8104c8c04c841e1590c840bba830ce6a84205b4a18764521302d2343c31a2908170185e194c9040b08b198588c504c0981a0a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x14d0d9550044c090d48421d5908c41db28391588cc106250620b01a028) e10k44Z)
 (e10k44U 0xa2e28acca82a64a8c606484210eca86420bce068765432105e502b439aa100ace4861d914c841759850ec8a6402b98c175863421058848ea154308320640e0160c7) (e10k44N e10k44Z
 (e10k44U 0x63164364525304352121086375421087460f412c40ca2124310580a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRRRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2c42ac0c8a860246421a45610330889114308a81603200a) e10k44Z)
 (e10k44U 0x122b21a8912a2830099a10841bb2a08138f6061d8d50841c7249a8550430c2260640a816048) e10k44Z)
 (e10k44U 0x564645237754231035013421098654302151701c3b2a190828a6121d90c814544b070eca86240a2182785634102510c0bc31aa090287489e158d00492e2070e6c8a204a1cc18765430214b841ea1540c8250620b01a127) (e10k44N e10k44Z
 (e10k44U 0x1d51840d94d48c90c9405041921cd448213302d0ea864210850c3876542107d682c239b28904142860dd914481ed90798591032844a0c8150320a8) e10k44Z))
 (e10k44U 0x42aea6c8cea8624042860420b30e864207b7019587432103db40ac3390a181e046161d890c40de224b0ce842606f10c8567214303c04c42bb121881bc24a159d084c0de1192a454f00921880e106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x465540661452353301242108765432107d30343b2a18903e880e1d18c4149f1b070cea86240f55828746532017b8c0a43b2990839740e11d94c841d11078c5c0a2118250641482a0e8) e10k44Z)
 (e10k44U 0x2ce2a0c6a00a84668a48642210ce86a402cbe0587654321065d01b1c22b900ad460521d94c8419521470eac8420aad0384753620158648ea15424843092190380c7) (e10k44N e10k44Z
 (e10k44U 0xc420c288a8a686a2442010ea8c640314e058674530218a501e51683048a1183089413032049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRLRRRL : E19B.Tree :=
  e10k44N e10k44TRLRRRLL (e10k44U 0x128635775643201510424321039875421021180c9c3aa108108a0615d90c8407bac2b086ec42041d604837652101f4a1138c329a00db50521cd584807d2484f02ac86036d213876542101da832c3b219080f7386150dd8840839c1086eca4203e8c27218653401b660c239ab0900fa291ca05590c06d94306eca84203b4868721564301b830c99193300a816225) e10k44TRLRRRLR

set_option maxRecDepth 100000 in
private def e10k44TRLRRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x11940c05004c9108c8421d950c08635407a8550c221448892230641283802a) e10k44Z)
 (e10k44U 0x61352615230024443132107963452016fd80cbb21a90837ea0a61950c841bdc0726360a11821484c0d02a068) e10k44Z)
 (e10k44U 0x1159914d8c11509054c084c842151d8c84132982eb06c8402978a18756341204c6296c14c3042604c0a816067) (e10k44N e10k44Z
 (e10k44U 0x30b0231a8b109a2aa1901082c1a33900c12506150dd8806091439859102b04310a816032048) e10k44Z))
 (e10k44U 0x3b22a10a1abb3a983292181188843b2a19081c581a1d950c840e2407086ec20a46ed2358746321036c912c3a319009b0484dda150840b020690e6c20a46ecc385476321036c6142a3b19009b0305ce1950840b0106d0ae864026545168375421029e21c33aa19009950c619cd50840a7847c84d0a21480d01a1c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xc900d094944c550c80421d90c5481db071a4528d120a448c20981c028) e10k44Z)
 (e10k44U 0x125635245145320430121059764321062780cc39aa1082f8885a1d508c4188a30d0ea68240c49148765423105b41c519293c04888a130160a7) (e10k44N e10k44Z
 (e10k44U 0x535061652434403125210536874210880c16516840ca090a320640e016029) e10k44Z)))
 (e10k44U 0x527273156154636413524403210876543210260c243b2a190812f609961d0c80497302d0ae684204b542685734201250a0ac3b2190092742619d50c840969450cea864024a0a185673420124e48c3b2a190812c189e10d94840930c3985902a0580d00e166) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x628264286aa80a864421b0518c91422c04c0a816008) e10k44Z)
 (e10k44U 0x562063554624345134132201078653402157301aa3c318812b5605a1cd144815424470ce8a4209a10384376510254460e91582284508c128320a7) (e10k44N e10k44Z
 (e10k44U 0x190b28a9181a219009085c08e206489142488c1904a009) e10k44Z))
 (e10k44U 0xe680c404ce68a20a24a86420f04682ca080148782645310400a13c190a3282004c1e18950c4100244f08a4c26080114785462130400864391a0b282003221c9914c41001850e6428ca0800b08762543104005143a2930982002521d51884c100119c0cc90d0a21480e186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xba930b19a2982a021891084bb2a08193f260dd6118c841f7b04cb0e86402f858138765421075081c322b99083eb30a0dd950841ca907a8551032484a0c20d01a0c8) e10k44Z)
 (e10k44U 0x2b8a9b00b2ab02218a19110843b21018ab4281e1d950c841ac40d0eca86420d5e057864531206af01bc22b189033750961cd900859aa4290eac6240b6d0387465321066e6242bb1a100b3524611d94c8416d90b0e8ca6420b284687654321049e03f11382285109216034187) (e10k44N e10k44Z
 (e10k44U 0x226c86c02468a864a0420c90ea6421139846835741028aaa0e616440a85106310a816032049) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TRLRRR : E19B.Tree :=
  e10k44N e10k44TRLRRRL (e10k44U 0xceac28a4eae48c28204ac6680642130ea864202ce0698754312016501c33a190a80b1519e1950c840582892d06420a82714378654312015ea13c32a18810ae5065d948410c56a46d0ea862402b12268754310215690ac3b2190809841961d90c4804ba06d0e8642a02c4c68765432101606234c19082a09c30e1d950c480579850eca862042b8c179652104315a51c33aa18900ac28a19d50c408559430aec864202608685764312012e41c3ab1a1008aa1461d590c8404508d0eac862402244387635421011011f21340680d01a345) e10k44TRLRRRR

set_option maxRecDepth 100000 in
private def e10k44TRLRR : E19B.Tree :=
  e10k44N e10k44TRLRRL (e10k44U 0x1d21014a04054dd0991d5484d900c8421d0c841942cc0f30ca86420196069865432010cb02cc32a190806480e1d50c85802b30d0ea86420c159858675432100c6c24c219083283460d0e19d48402f304870cea4021798195341207609091a429bb108055489214dd88042aa432a24680ec1210b4876532100aa85243b299008554261d08c41941420e70ae8c42013106385746201098829c2ba310804440d650c841d824187086ace420154c28435672010aa60ac90a183b04824e119cd48402a92508ce6a4021549178241306505043c1bab210804c21a0dd5908042610b06eac8420110835642130870b825c3a32990805112a1d194c80428892f068ac4200f8436524310870b819bc321a9080510c9e190d4804288630e86ca4200f82378563421007c09c3b2a190803e02e1d950c8401780fa855032038524) e10k44TRLRRR

set_option maxRecDepth 100000 in
private def e10k44TRLR : E19B.Tree :=
  e10k44N e10k44TRLRL (e10k44U 0x59521dce15199d04954d1144c8c0842611d4c84012c85306ec84200924198745321004b114c39b210802488661d948c4011c12d08ea642009542583764210048a0b43a2990802548961cd908401224290eca462008d0986475321004a61429bb210802430619d14c840129450ae6c8420090a184765231004644bb2492988022145da5094c4011063c80d80d00e224) e10k44TRLRR

set_option maxRecDepth 100000 in
private def e10k44TRL : E19B.Tree :=
  e10k44N e10k44TRLL (e10k44U 0x180d5d0d5d181080d6149d0d8914c844419610c409c08487308ec642003e4298276541001d20b2a41881381088e61d18c84007c4530e4ca82003a2165438102702109cc3b2190800f84a61d8950400742330eca84200360565987341001901cac21881381050d611d8c84007a84704eca8200394195483102702091ac3a3190800f488e1c995040072432a870204e0411358764321001e891c3b12a0800e444e1d95084006a0a4b30e68200310359843102702061c2a3b190800f30a0c9d9504007182b2906204e040a385746321001e5141b932a0800e285650e0409c081270aec8642003c9283762541001c48c1bb2a10800d2154a61cd04006106ca73048200344987265431001821b2c9c120800d0a61d8950c4006046cb30648200341987652431001809f103a01c4e3) e10k44TRLR

set_option maxRecDepth 100000 in
private def e10k44TRRLLLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2ac42aa8c8682460420f08ac62051554185673421088e4a6616440a86106320a415032049) e10k44Z)
 (e10k44U 0x2b90133b0a031aaa182189108329a10843b5481e1d914c841b040cf08c6a402d82058765432106bf01c3a190832b1160e19d14c841af304d08e6a402d7981587463210688851c2ba3100ae640e151cd8805a212306eac8420b98838765432104a203e6164288520a414838187) e10k44Z)
 (e10k44U 0x22c229329ba1018a1932a1900883b2a1908420d81e1d950c8411b40d0eca864208d60565874312046b01bb2a1081c21060d0e1d9448111b04870eca24081581487365210414909b3c228901aa40e10dd5884105182c70ea82406a88354762130842032c3a1b29082231921d0d94841028c2f06c8a4206a84587635421035412c3b2a19081f80661d950c8409900fa45608a11829054246) (e10k44N e10k44Z
 (e10k44U 0x931922b11a3829828a190843b2a19083f681619d50c481fb407e0470849444a0c82901c048) e10k44Z))
 (e10k44U 0x8e2842c28c6c486ae846aa064208ac70e4204c12245638720126090a433a9908130429219d4c80498212a86d0e4204c0c254368720126060c23b2990813022a11d94c80498112ce906a4204c05267483520126028bb421a9081300c9da10d480498063c84d0a21480e00e186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6536436120455431430221086574321073861432ba190839e30619d50c841cf943b053103308260640a816068) e10k44Z)
 (e10k44U 0x9d0d5918d54108cd4404908424dd9504815ed0528eac6204ae68197365421057f224c1b2a100abe9066194d08415a42908e6ca204a84a187436510255430e50e820a46094130260e7) (e10k44N e10k44Z
 (e10k44U 0x1d9559cc8511100c84c8420dd91440a19b030e6ca82410cd428763452108669263170124460a8248621500e069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLLLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1590cc4c1004d49088410e1d9484235303a85510324486188490c20a81602a) e10k44Z)
 (e10k44U 0x50949450115500c0cc488421d590c805bf98380d30b2144290520a81c028) e10k44Z)
 (e10k44U 0x65372351651621254404332109765432104e3033c32a1908270509e1950c80536a82d0ea8642098d068763542014d430f412c188190580a8160a7) (e10k44N e10k44Z
 (e10k44U 0xc68c806a202a8644420d08e6a42104542687412530822984323909a841132219d14c48208949c0ca915218490c20c80e088) e10k44Z))
 (e10k44U 0x9229b9382b22b0b0aa1181920843b2a10819c7c15a5d50c840e3608b30c8642070f0249876320138580cc3a319081bf88a61d18c804df44330eca64205e605584673210370a12c23399009b750561d90c840d6224b0ec864026ad114876532102b082c3b2a190819f0ca1d950c804cf06368350430c80e0161c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xac40ca642c08a08284664210eca86420f360676854312079901c3b210829bcb60dda150c481e3304ed0a86402f298158764321074281c3b2a1900bc730615d90c841c9907a45608a1182905412832108) e10k44Z)
 (e10k44U 0x651461654635352032021341057864320160a88b2a4399082f030a151d8c805771830ae8c6402c00a18756432015be28ec14c40ac2098190160a7) (e10k44N e10k44Z
 (e10k44U 0x616525201231435340210486753120886856a15440c82906310981a032029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLLLL : E19B.Tree :=
  e10k44N e10k44TRRLLLLL (e10k44U 0x33a82a130bb18a22b0ab99a1190804c32a19080d381a61590c480694070e8c642a0305868765432101a2c24c12988320a460e1d590c480683050ec8a620433d8168573412017089343a299008ce42561d90c8405020cb0ce862402790378652104319a61c323a98900c830a1d158c408661830ce8a6420318a486745310218a50c2bb2190809221a11d94c840489070e8c6a2402b05278365421012e21ec14c0981502a285) e10k44TRRLLLLR

set_option maxRecDepth 100000 in
private def e10k44TRRLLLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2c80468a8c6244210eca86421198688743652108a830e8552412cc20a418a81901c049) e10k44Z)
 (e10k44U 0x38309a012898aa12a01908432a3990834ac45661cd0841b6e20b30e86420ddb0839876521066180cc3b0a9182f884661d90c841a6c1490ce2a640be11158674312069a86548e11123c08a1182c107) e10k44Z)
 (e10k44U 0x415d5098048915450cd00c842611d8c841234830f26c482090e2154876321048cc0acb9b12082434865618d084121922f0ac6842090c5187654321047c18e3141284720540b01a0e7) (e10k44N e10k44Z
 (e10k44U 0x40862e228c864caca80642126cea8240fe6829745362107ff08cbaa319083ff826610d94841e1c07b03308310a290981a054088) e10k44Z))
 (e10k44U 0xaecc68e6c0ac82a6884a6024420cb0e8624061e034873652102f490a343a989016f428d9e1508409da07086eca4205f0c18467352012dc48b1c3aa10813c20de190d4804b3063a8550c20c40b01a106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5415406164255333012421087654320177902a9b43a100ba760521d58c841c8a0b945a0a110c320620e016068) e10k44Z)
 (e10k44U 0x234125241153054321087654302159a267091c2a47084c0a816027) (e10k44N e10k44Z
 (e10k44U 0x43565245103502341321087654321087d0365168308450c42484a0e026029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLLLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1a1a002a190891082c23b190846f52215d0d884237961c0cc90d2448a184460a21480e04a) e10k44Z)
 (e10k44U 0xa46ac62620a42a808486421b0530c088c190580a816008) e10k44Z)
 (e10k44U 0x11b22bb18229209ab200991083cb2a1908297c122558d04814be04f2ca86420a5b0198654321052b124c3a9a108291885e158d04814aa84d0ae86240a454187654321051630da0d410c260640a816107) (e10k44N e10k44Z
 (e10k44U 0x20236756055144343012210648375210854c22c33a18814144260dd194841f090d9859102a84508a816034068) e10k44Z))
 (e10k44U 0x5767150622165475324314302108742310653eb03cc32a19081f481a250d94804fa40b30ca864207ce0398542136033ac34490aa18319d6161d950c840f93093084620ca541838765431203e2c13c21b28811f1605e0d158408f8282f0ca862407c10a97234106523a83bc329a1081ce419e10d58804e720af0c86a420721038743651023e050c3ab1a0901f0249e4c8501948e90f0eac864207388687346520139c42c3a3299081c820e1d950c8409300f98590310a8160322e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x19498d8d48d0815010c4484161cd90841f3a4470eca8420ec1038745632107b26142bb1a100bd32460dd950841cd907a855103308308680d01a0a8) e10k44Z)
 (e10k44U 0x4513635264606354320254110473865120634a123b41a8902ee448de195084152a06e8d06a240be89287536421064a327412c40c861821502a0a7) (e10k44N e10k44Z
 (e10k44U 0x82ca88ca406606a428420d0e6a840314d2137865421088281ea15440ac2184320640c81c049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLLLR : E19B.Tree :=
  e10k44N e10k44TRRLLLRL (e10k44U 0x70125664513532412544332100864753210214e021c1083b29016210e1d9484080b02906402eac40550483756201202a1143b0a2980eb4449e190540c75a15086042aec404e0843576021202624138b21a80eb285ca118414c759190e428c60a3ac627824160351d62a649494921c00e1a5) e10k44TRRLLLRR

set_option maxRecDepth 100000 in
private def e10k44TRRLLL : E19B.Tree :=
  e10k44N e10k44TRRLLLL (e10k44U 0x243b290ab9b390b2ab109a221810834c2a1908068c09a6114c804346032d0a864201a2829684532010d140cc32a190806890a61914c80434482d304a860219d216985243100ce894b412a1808672865a1490c403392530c4a860219c619865243100ce29470e204c0a816185) e10k44TRRLLLR

set_option maxRecDepth 100000 in
private def e10k44TRRLLRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1153653502644352012106875431208b8897113840c909844a09815032029) e10k44Z)
 (e10k44U 0x19d141500c0d9188c94c9044419d20d4409b4a82af0c86240d5d0a7684531206d2513ab41a0813572461d914c841a00c90e6c8a402b84457863542105c21366164406c20a4148380e7) e10k44Z)
 (e10k44U 0x1b80b2bb2808aa02a1921990843b2a190823ac0a19d4d08051d602eb0c846028e581785624310472a15889c114288460b01a087) (e10k44N e10k44Z
 (e10k44U 0x125513245432430125109746532107f520cbb1aa1083f38861d9508c41f207189518f0212418941302a068) e10k44Z))
 (e10k44U 0x11858855cd50dc84d915480c904259d50c480adc06f0c6a8402549217685341202aa89343aa19081594255e190c4809f20708e6ca402528a18476351202964941bb2a10813620e1d0d94804a30c3e0470460941302a126) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4566142405634530351221087654321075f0332c3a19083ae6061d0d94841d08c3a855092184260640a816068) e10k44Z)
 (e10k44U 0x195c59c115588550c4cc1088425d950c8416f40d2eca86402b76058675431205b8c142bb218812db60619d0c54096c28b0eca86420b39448756431025a6a0bb41aa0902c2489a1d50c8413ba0cf0ca864029f90587564320150e22e31701182506814826167) (e10k44N e10k44Z
 (e10k44U 0x45220465354513342021067835421087090f811c20c51118320a40a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLLRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xca06c4a2880a64242618c5c10328890924460921502a00a) e10k44Z)
 (e10k44U 0x2931bb2b22aa099a00919083243a989038a60961d0d8049c2a23945a0a2112310680d00e048) e10k44Z)
 (e10k44U 0x23aaa18a0a9b09a9030191208343aa1810a8380d5e0d904093d24270eca8240979037583641024da50f811c228450a21301a087) (e10k44N e10k44Z
 (e10k44U 0x1652065563643443102210976341052846c1bac32189041f609da114c806093028f0ac6420f750387645320182660c23b299083ce20e1d914c8060e8c3a456102a48460a4150320e8) e10k44Z))
 (e10k44U 0x20519d4410d91951148cc8c840421d950c840dd60cf2ca86420793047956431203cd813cb2a18811e3c0661d4d0840df42930ca862047860998764321030b033423a98901d3509e1194c408e6a82d0e8a6420761247864531023bc90ac3b2190815b41a1d90d4840cf0697033042898150261a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1a1d491514518c0c0d0848425d914c481edd052eac86402f62819865342107af0a4c32a19083be81619cd50481e4945b03308318829062160160a8) e10k44Z)
 (e10k44U 0xec4206ea26c48a86a286440210eca86420c9e0678645312064d01ac1ba30902eb50921cd948418f24270ec8a420a8d0384763521062848f11382285108a160340c7) (e10k44N e10k44Z
 (e10k44U 0x17635421005142321098732541089b18704ac24272122218540b01a029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLLRL : E19B.Tree :=
  e10k44N e10k44TRRLLRLL (e10k44U 0xcae026842ac2a600c6a4886421304ea86203ea419876432101db02b143a9a080fa6055e1908c4076a12b30e8420630ce18654732101f27042a3b19080f830a0c9d950406498312ac648023dca58574632101cc5249b9322880cd2860d9d504805690aeb2c684023dc699754623101cc34439932a080cd18658dd45080568932ce6a28403102987635412018812e454c2a80981c245) e10k44TRRLLRLR

set_option maxRecDepth 100000 in
private def e10k44TRRLLRRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4c8a288668a02644218c50311304a09c8250620b01a00a) e10k44Z)
 (e10k44U 0xae20c62aa88426486a402130e6a8420dba2498716452062710c4ba9920836e86225d85508189c230f2ca4260dda0c87654321069807704aa2127410a218640c7) e10k44Z)
 (e10k44U 0x115d59090d9584d10d4c0488410e1d944812bb04870eca24094d814873652104a890c21bab1082543061d0d948412b8c90e86ca42094c618765432104980ce9158228460a41500e0e7) (e10k44N e10k44Z
 (e10k44U 0x882302b22b909a92019908241bab1083e150521cd948420024270ec8a420f05038435762107c460c23b1a9084012461d194c841e9893c44e102a285108c160340c8) e10k44Z))
 (e10k44U 0xca48624286ec802a8c86a064420f0ca8264064686968543210357424b42a18901ada0a5a150c408d4d0330ea8642067a2498754310232f10cc3b2190817281a619504c80c8b0ced0a864206ad8476854312035ac13b42a18811a9605a1d50c840cf248d0ea8620465d215876432102e483433a9a08118e24615d90c840a690da81d0228640e016206) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5651420364345650123421054876310277ec0ac23b18903ba509e14d90481d60c59859103218490a212816068) e10k44Z)
 (e10k44U 0xc8ea8c4ca86288a06a06244210eca86420c1a0686754320160b02b42a398902e55096119cc409752830cae86204bfcc174865320151e42f412c218490c8188160c7) (e10k44N e10k44Z
 (e10k44U 0x651156234504043213210876543210887037113820a62144250520e026029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLLRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0xa86042204421c0cc90d2909122861160460a21480e00c) e10k44Z)
 (e10k44U 0x4262056346514531342021096574320173102c31ba2881397506195d0c805c8a0bd04b061118320620b016068) e10k44Z)
 (e10k44U 0x18ba2b3200aa2b218901199083cb2a19082b0c11e5950c48158e04f2ca86402abf0198564321055b224c2b21900aaa905e1914c40948a42f0ca68402a751187546320151630d60e410a2904c0e016107) (e10k44N e10k44Z
 (e10k44U 0x6264e42ac08648aa8206420906ace42107d4148765321083e84c229bb10841f286119cd48420f9239859101b08310a816034088) e10k44Z))
 (e10k44U 0x12601820754032135454321098165324040720cc32a19081fb80de1854d08101a42f0ac862407ed0587651432040648c3aa309901fb2261d50c84190f8e30eca6842086c7097216354033a30bc930a9a019d1462588550c0ce8638c548e10981502c166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8a82c2ac8ca426606a48420d0e6a8402f5d218764532107e06143b229900bed30619d4d0805e8123a855102b08320640e016088) e10k44Z)
 (e10k44U 0x15d85588855d14c90c50c0084194c90421da140f0eca86420d060678436520168302c3b2a190834080d60d19c8059ba82b0ec86420cdd0a38754621060e81c2a1bb100b37286159cd08419b92506aec8420c1c8387654321049403e6164308310a816032167) (e10k44N e10k44Z
 (e10k44U 0x108a1aa81828a191086a146442d1212488c80d00e009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLLRR : E19B.Tree :=
  e10k44N e10k44TRRLLRRL (e10k44U 0x1820b28b832a2321a99a111008849abc120091ea0654e1d08048f4832f06a482047a2298753421023d094c3b2990811680d8d5e090048f302ca70e84024794167835241023c91343a9a10811e44921d94c8408b207861e04508c1482a146) e10k44TRRLLRRR

set_option maxRecDepth 100000 in
private def e10k44TRRLLR : E19B.Tree :=
  e10k44N e10k44TRRLLRL (e10k44U 0x6471745262614755064431230321098754320112102c33a9908208f515e1950c84047288f0ca8624023542786543201118a0ac3b2190088b44561d90c80442a0ad0ea6420823cc587654321011c6243b2a189008d30a1d950c804461830aec8640222c9185764320110a42c3b22989008a18a1d914c804448c30e8ca642020c4587654320111018f412c0580b016225) e10k44TRRLLRR

set_option maxRecDepth 100000 in
private def e10k44TRRLL : E19B.Tree :=
  e10k44N e10k44TRRLLL (e10k44U 0x547459876847365361254601332021098764302106d01b43aa1908035492195d080c41a246d0ea862400cd2268753410206690ac3b1a08103244561d90c48019214b0ec860420c50386754321006a52342ba101883428e19d50c480199450cea682040cca185763410206448c2bb2189003222a15d90c084189070eca864200d46465874203106831c3b2a189003318a1d94d0408198c30eac682040c8518756431200642543ab2181083110e1d8d5084018047e04700b01a2e4) e10k44TRRLLR

set_option maxRecDepth 100000 in
private def e10k44TRRLRLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x89239830aaa2a199010832c3a189045e609961d0c8422d302d0ea8642115d218657342108ae60e91584068a118320a415032089) e10k44Z)
 (e10k44U 0x151951c91851cd88d14c80044218c94501db5c0f0eca86420daa068765432106d302bc2b1a09036980d921d4c841b4302d0ae68240cdd1238764512059e81c33aa19083372320d9d508416790b0e86ca420cd4618765432104a803e9158248610a815032167) e10k44Z)
 (e10k44U 0x932a2892899aa12219908001438b2a18214484a195c500d0a215042eac860850c182561740342849329438821a141315a085c10d0a069c24c50caa05400e0c6) (e10k44N e10k44Z
 (e10k44U 0x1dd8c4814d1894910c944041e1590c841fca84b08ec6420fdd418546732107e26142a3399083ed305d618d0841eb923d04b103228460c8190160a8) e10k44Z))
 (e10k44U 0x195c0d451858d01588050c90c84261950c480a6c070ec86402a53143785643120296a13c2b2190814a505a1d14c804a4a42b0ec862404e10378643201529861c3ab2189014b30a1d590c840a51830ce8a6402524a185764312027041c39b2a10813310e1d94d0840a0063c84d02a04c0d01a1a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x10d90d95194c4110048c88421d950c841d3406d0e6a8420e8d2238674520171e81c31ba2900ba33060dd950841c7907a8550c20c8250620b01a0a8) e10k44Z)
 (e10k44U 0x23210a1ab2811a292300999082439b29082bd488de11588055ea4290cea6420ac50a84376521057a6139a42b100abd30611d94c84158914ce906a402ac45176843520156218f2134406a21480b01a107) (e10k44N e10k44Z
 (e10k44U 0x51653621455440123321065438721086830e6164308a11442a0580c80e029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLRLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2b0298aa20a0111990842bb2189046b60961d90c84235207a45610322860918290541283204a) e10k44Z)
 (e10k44U 0xa6c4ec66a848a4a80226420b068ce402e194158764321070c8542a1bb100b86286159cd0841c312598590c20c42a0580c80e088) e10k44Z)
 (e10k44U 0x16715267465420206534132109765430214ff01bc1b2a08127b50619cd504813f244f0ca86042995038746351024d428f2134142230680d01a0a7) (e10k44N e10k44Z
 (e10k44U 0x100908022b2a191084bb2a190842482a1d914c48212219c0ca8b11704309212826048) e10k44Z))
 (e10k44U 0x2eac68e68ac28ac0a6244046821306ca824074e4298465310239920cc31aa1081d889261914c408ebc4330ca684206de14987643210305033c1b2a0901d3509e1194c408e6282f0c6a8420761247864531023ae90bc329a1081b745161d90c840c120dc41e04289815026186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x12ba9a3193290218208990843b2a19083d3815e1590c481e9c06d08ea6240f1d4148675312074681c33a299083c728611d94c841d190bc44e092184260540c82c0c8) e10k44Z)
 (e10k44U 0x56270560165244430343221108765432106370343b1aa100b1a81561cd904098b2430a68ec402b98c483746520153c42f113822851086160320a7) (e10k44N e10k44Z
 (e10k44U 0x6c0a84602a8286a464210eca864031320587654302189701f1138222611282605213034049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLRLL : E19B.Tree :=
  e10k44N e10k44TRRLRLLL (e10k44U 0x2a30a2bb228902b220991819084c39aa1080db885a0dd504806da830eca8642030ce18654732101aa7042a3b19080b930a4c5d94900539832ae8c62402e4a483716542014e50c3aa309900c91a21d0d948404a0c30e8ca46202b44a97645213015a167112a2640c80e185) e10k44TRRLRLLR

set_option maxRecDepth 100000 in
private def e10k44TRRLRLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x623106463455430122106543872018b630e616440ac2284510a816032029) e10k44Z)
 (e10k44U 0x30a8328a0023992a29a1891082c1ba310835b50521d94c841a8a1270ec8a420c3d038573642106b650c2339a9083512460d9d50841879070ec8a6420dcc6478436521067a30e616440ac20a415038107) e10k44Z)
 (e10k44U 0x64554161563631454330222105837462014a8a0a43b2990824f42a15cd908412a14508ce6a40293c918764532104943266164308290520e00e0a7) (e10k44N e10k44Z
 (e10k44U 0x64c642020a8e6a2a88464210eca864210120587645312080901ac31ba0903ca485619cd0841e5223a456083112310a816034088) e10k44Z))
 (e10k44U 0x46e4b0ce6c6ae842a208c08642130ca8640263a0598564302131d01c3b21881298d50de1590c480c6284f0ac8602462d4187463120531a92bc32a190818c491e1950c408c5a42b0ec8640258d055867430212c681bc321881298d30e1d590c480c61850eac8602462cc178463120531a52c3b2a190818c2921d950c408c59430aec8640258c858567430212c641c3a32989014010e1d914c840a004bc44e0260540c82c286) (e10k44N (e10k44N e10k44Z
 (e10k44U 0xc480a2a4a8ca886604264212ce8a6420efa8496745310277f40cc1b2a0903ad90a6194d0481dc425943a083144228620e016088) e10k44Z)
 (e10k44U 0x45754624066514533403122108765432105fd033b42a18902fd80e1d8c841157bb06c90ea6240bad825487632105a8c09c3b2a10829240e151d8c8416798306eca84209c08387643521058418ea1542484a0c40d01a127) (e10k44N e10k44Z
 (e10k44U 0x11a1920820821199086516830ca0942260640a816009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x20180a098122119086a15440cc0a1849094228681183200b) e10k44Z)
 (e10k44U 0x4362136546412150534321097654320172902bc2329900b93505e1950c805c820bc44e0620941484c0e026068) e10k44Z)
 (e10k44U 0x1d8d095940518d4514c08d0841e5950c84153e08f2ca86240a9b0279654321054b80cc2b219082a491261590c84150c82d0e6a8240a552268753421053a88d60e410c2904a0e0160e7) (e10k44N e10k44Z
 (e10k44U 0x3b292228a13191a992000883243a990842d605a15cd04820c22470ec8a240f65038675432108304641b3aa1083d92161d0d94842080c3a456103248610a8150320c8) e10k44Z))
 (e10k44U 0xce8a04a8062e0c64846ca6482210ea86240c6d30579654321042f824ba2898131b4c0e2558d04810be04f2ca8620484b0186742301542121cc2b1a09020c90a6118d40490348330ea864207fe0c9876432103af02cc339a0901de80e591cc84150824af0ca864208312478645310240c90b42b9a0901ff44961d90c840ef20ab0ce6824075d038764531023e630c39b2289019710e5d8d50840cb84b58390430a815032286) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x461126550563532034142108476532107df0343b2a18903ee80d15da0c841d4a0db0530c0988290681501a068) e10k44Z)
 (e10k44U 0x53054815473602451243321087654321066502bc322989033280d20dd584816aa8290e6ca240c5d2138764512055881c21abb1082d530611d8d48418b92306e8ca420ab08587465321059424f11382285108c16034127) (e10k44N e10k44Z
 (e10k44U 0x1165350425530324121407856341028a688ec14c40ac1142290981a016029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLRLR : E19B.Tree :=
  e10k44N e10k44TRRLRLRL (e10k44U 0x518d5cd45991494d9508c104841649e18c408bc832ae50c62045e21987642310231051b2943a081134858c961d04089983c8284510d80c80e0a6) e10k44TRRLRLRR

set_option maxRecDepth 100000 in
private def e10k44TRRLRL : E19B.Tree :=
  e10k44N e10k44TRRLRLL (e10k44U 0xcae8ca02ac468a4ca2688462010860a42ec1e0e08435076210f0684138a31a807528609d05418c3a9292e4286c0a1d4629724105360ea2c6614528a160260c5) e10k44TRRLRLR

set_option maxRecDepth 100000 in
private def e10k44TRRLRRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x28020c6aca82464210eca6842119e118765432108cd04e855233082906340a81901c049) e10k44Z)
 (e10k44U 0xd8449208c5d418d509500c841d908c4161a440f0eca86420dd2068765432106e702c3b2a190837280d20d59c841a228290eca6420d110938754621061081c229bb108344286119cd4841a212306aec8420c20838765432104ac03e6164308310a816034167) e10k44Z)
 (e10k44U 0x64240cc260a04a2a8864210ec0a84628fce087650432147e68661432921504a0e026047) (e10k44N e10k44Z
 (e10k44U 0x98b2100a3b3112aa1918082c3b218903ff42a14dd90841f6989c84d1032484488619038048) e10k44Z))
 (e10k44U 0x8af0ea6c8a8c680aa26462044212eca862405e2038756420132eec1c233a9890176609921d4c840b9b02d0e8a64205c5246874532102cc90ac3b2190815f44521d94c4809e20706eca84204d4838754632102c830c3ab1a10815d1461cd9508409d087a4560620540b01a186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6142546150425520314321087654320177102bac3218903b4609da150c409d9303a456092118218540c82c068) e10k44Z)
 (e10k44U 0x61412562605561532303442108765432105df033b42a1900aee8151e194c8054720b0ec8a6204ba8c17486532014f442ea154304320620e0160a7) (e10k44N e10k44Z
 (e10k44U 0x60354253654314352021096735421087710f809c20c51118320a40a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLRRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6c42a80a8a820646421a456101b0889114308a81603200a) e10k44Z)
 (e10k44U 0xca4c48a2ca8a48208666421e0470861243084c0a816008) e10k44Z)
 (e10k44U 0x156375275662534424320110968354120509114c329a10828485261d50c8414341308e6ca2409e4a28746352104f22a7809c20c46094128260a7) (e10k44N e10k44Z
 (e10k44U 0xa4c20c8acaa6868640242108cae640309d8168753412083e891c322b9083ea40e150dd880609943945a102a88450c41a032088) e10k44Z))
 (e10k44U 0x2ca64e842a6cca08a84680624210eca64028692439836541203d7214c1b2a1009dd906618d50840f644930e6a840277a2198753420136308cc3b2990818580e5d94c8050d2286f06ca82407ad427836542013baa0bc31aa1081ec491a1cd50804ef242d0ea684026c51148765321030a81c39b2a10814d10e1d950c804c7033c41e0428981502c206) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x251631542530430522106875432107cb80cc38aa1903d2885a1d4850c1f2231464a4f0122248681500e068) e10k44Z)
 (e10k44U 0xace04a6c2aa40088c486246210eac86402cb20587654321065701c3a318812af660d961d0c84195304caf086402c798168745321062e91243b2990827e40e191d4c8056998308eca6420a6c8378563420158428e91582284608c14834147) (e10k44N e10k44Z
 (e10k44U 0x2625435515040431232107865342108a08a6c14c40ac11882906216016029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRLRRL : E19B.Tree :=
  e10k44N e10k44TRRLRRLL (e10k44U 0xac0c4c8a2e648a8a846264201304ca862041e419876413201f504b943229881076055e1850c807d2230ec864a20418c58657431201fc624193b2a080f930a085d518c06a98306eca48203988a82764153017244c93b228980b62165cd895040730a52e4c28a602e45187265413016c22e0d582d0118381c5) e10k44TRRLRRLR

set_option maxRecDepth 100000 in
private def e10k44TRRLRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6428aa8a808a6426421e0471032184a114310921282600a) e10k44Z)
 (e10k44U 0x21d95d944410050c090cc841521d88c41beb03815889c114288460b01a028) e10k44Z)
 (e10k44U 0x64557106441614254320332107586341204cec13ac321890264605e1590c84133a88f0ac68420991416875432104ba90e31701182904c0a8160a7) (e10k44N e10k44Z
 (e10k44U 0x1484c1c85195104d0d480841e10d48059e5d072aec862410628295764312082540cc322990840f8865d950c8420642930ca86420ff60598654312080701c31baa10840630611d94c481e4907a436083118320a415032128) e10k44Z))
 (e10k44U 0x2319a2ba1ab2982329912010888433aa19009c1815a15d0c084e0c06aec9062046d5213768541202be81baa3418091b5305ce1950840af90ad0ae862406505268375412029c21c33aa19081940d219cd50840a704bc84d0a21440c81c146) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x610516651422353443021087654321078901a429b3900bb548611d8d4841da925a85508310a310981a032068) e10k44Z)
 (e10k44U 0x22b3b2a0a9192299810a084c32a0990312825e0d95084186282f0c4a8620bdd218764251305b01a60d703304289815026087) (e10k44N e10k44Z
 (e10k44U 0x17365134244040312321058736420188890e317040ca2106288681501a029) e10k44Z)))
 (e10k44U 0xb2812bb28092082212199084391a0b281233221c9914c40919850e6428ca048cb0876254310246514ba2930981232525d51884c091919c0cc88d0a21480e0c6) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x158895198d08410c5014c8421d950c805cf40bd04b0a2122310580b016028) e10k44Z)
 (e10k44U 0x562041663525345344312201078653402156d01b1bc2a0812b56055ce19040955a8270ec8a4209950378643512053019651682284508c128320a7) (e10k44N e10k44Z
 (e10k44U 0x10068e6ac0a62480a86244210ea864032f4983876453210860c121b2c390842b60521d58c8420c21270ae8c420fc50384573621083048c1bab21083f120e1d0d94842060c39859103288520a415038108) e10k44Z))
 (e10k44U 0x16706534675131452243201039765421046580cc3a921882228461d50d884107312cb0e8462084588648753210462c21943ab2081df604e1d945080d221270eca84207dd068576342104204a41bb0aa101c02460dd945080de11361458b808a11834166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x645616254054533034212106857431207b6a14323a99083ed31211d58c841d410bc84d103248510a20e016068) e10k44Z)
 (e10k44U 0x2b0893aa91b03a2a19218090832a190843b5081e1d950c841ab40cf0c8a6402d5a058765432106ab01c23990832b1250de1950c841a2284f0c8a6402cdd4168754321066889243ab1900ace40d21c8c4159891870eca86420cdcc287645320168860c33a29900b3428611d94c841671070e8ca6420b104387654321049c03f11382484a09815032207) (e10k44N e10k44Z
 (e10k44U 0x2016232455463121009764523108a83464568412c62224188c12834029) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TRRLRR : E19B.Tree :=
  e10k44N e10k44TRRLRRL (e10k44U 0x158c8d915d18dd54c5018c8900484261950c84054c070cea864202a18487654203114cc1b2c3a19080a260959e0d0804513030eac6802429d23687354210140913439a290089f48561d90c8404d21470ce8a40221d0378654302114e61c31baa10809f30a18dd14804501830ace684022689183765421010e41c3a329908098129e0d91480442886f0c86a4022603187635421010a11ea1540c80b01a265) e10k44TRRLRRR

set_option maxRecDepth 100000 in
private def e10k44TRRLR : E19B.Tree :=
  e10k44N e10k44TRRLRL (e10k44U 0xa0ece40ea28860acc4648a82642130e4ca620172219876253100b908a1343a98805c60518a1d4c402e2830e8c6a42016ca98473625100b45441b932a0805228a09855d0c0251430e86ca42016c998476325100b44c41bb12a0805224a09945d0c02512324aec2860120898476352100b634c3a1b128805a1a21cc995040290c50c42ae860128618473652100b62cc3a31928805a1621cd895040290a50c4a2e8601285195276143009024c3b128a180480a61d94850c024033855889a00e304) e10k44TRRLRR

set_option maxRecDepth 100000 in
private def e10k44TRRL : E19B.Tree :=
  e10k44N e10k44TRRLL (e10k44U 0x36475805364780713646537452032121076854210303522cc1bb290801f911da150804c0d487306eca24007e4298376510203d20bb2c2108181a89661cd948400fc48ecb08402606a2398736512003f114c39b288101e885d9520840c0d42b30ec6a42007e1476548201303509cc3b1a89001f84a61d8d44080f422cb30e84200620565987412003101cb42a108181a51520dd948400fa892d0a840260694348376512003ea1241bb288101e50659610840c0d24a90e6ca42007d2496584201303491a439b289001f48921cd944080f2432ca9042060691548763521003e8a4b2a4100981a44d21d8d44800fa2490ec6a20407911359874210030829acc3a09001840da6150840c0d18b086eca42007cc469854201303461c21bb289001f30a10dd944080f182d2b084206068a584736521003e5234ac2100981a28e11cd944800f94508e6ca204078a16954821030344ac23b1a90801f251a5520804c0d12708ec6a24007c9284763510203c48a9cc3a1080182154e61d04800c1070e6ca84200604587365412003021c3b1aa1080180961d8d504800c0470eca684200601587653412003009f103c01c723) e10k44TRRLR

set_option maxRecDepth 100000 in
private def e10k44TRRRLLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x753160542434352102109376451028af40cb9b2a09045890a5d8d148422c4492eca68421156059756431208ab01e30f020c491182a092188540a9) e10k44Z)
 (e10k44U 0x20eac4c0a828ac680686244212cea86240d9a829673541026c740bb4121a80b619165d914c841afc892ea6c8204d6e419685431206a5054c3aa190832481a618d508059740b0ae6c8204d18a18734652015ac22e60e42064a0c416032147) e10k44Z)
 (e10k44U 0xa402a8aa6a482686420130eca624083a0547865132041c84ba4b2988120e21a251944c090709591530aa1c216026086) (e10k44N e10k44Z
 (e10k44U 0x4a86cca8628c80a06c24420f0c8a6240fad425846732017dca0c32ba1900bf4305d2194c841d690bd04b103218490c818816088) e10k44Z))
 (e10k44U 0x2a3128231ba1920ab2129898108439b2289013e50a1cd1944089f282d0e6a82044ed21687534120276894239b288113828611d8d44809c125c44e06204c0a8160c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x84c6a84c60a68c82640a420b0e8c6240e752285764321073a4a3c2a318903a018a1d590c841d00a9e0471032184509212826088) e10k44Z)
 (e10k44U 0x2b28991ab32a28112180921882439b29082be48610dd9484160182c8f06a240a9c9287465321054e266a15440cc20c40a816087) (e10k44N e10k44Z
 (e10k44U 0x14d98d49950d100448c841a11d4c8421b282d0ea864210d51284736521086650f113824861128260540c80e069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRLLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2808a8232120198990843b2a190846b819e1914c80635c0bc44e09222450928260861503204a) e10k44Z)
 (e10k44U 0xc02a28668c0866448402a20b1264ec20dfb01829754610703409c92bb208381506151d8c841bf18334424ca2444508c1881a088) e10k44Z)
 (e10k44U 0xecaca48e6a86c8206806244212eca860429e2038736541024e8a0c3b1aa090277489e1950c481342070e6ca82049c8c18475631204b841f2134148230620d01a0c7) (e10k44N e10k44Z
 (e10k44U 0xe0264cc0ca8a682a8046420f0a6842c106a86957643210841424a3ab189041fa0a5d914c40a0e4432eca8620507611976543210809034c32a19083fe80e11d94c841e890da436082912310a816034108) e10k44Z))
 (e10k44U 0x6172163750531682434524321009765432103a9034bb2a19081d380e4dd084194c0a86f0ac68420749427856342013a2a0b439aa1081b64899e150c804e4a12d0ea864205f9065786342102f681c3b19082a1d030e191d4c840e79850cae86402738c18573642103325141bb2a10816520e1cd914840a3887c84d0460a8128341e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8558d0549180548114cc84261590c841e84892eac86240f3e4298645320179910cc3aa19083b38161d590c481e4985c42e083148248540e0260a8) e10k44Z)
 (e10k44U 0x29233bb29120a8b1a18192a082c323990830a4896191cc80584a430a8ce6420c28c285467320161260b42ba19082f3149a15d0c805790a30cea86420bcc328675432015e418f213440ca21480e016107) (e10k44N e10k44Z
 (e10k44U 0x141981154c99050c08c8421d950c8422440d0eca8642111e0578564321088ca0f1138228621242505811832069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRLLL : E19B.Tree :=
  e10k44N e10k44TRRRLLLL (e10k44U 0x1059d59d148450dd15194cc8c8401e1950c40866d0b2b0c86420362849685431201af414a43a99008d6a0661d4d048069c2530ec6840234a11987653210185064c3b299080a581661950c40866b0aeb0c86420361847685431201aec13243a99008d6605a1d4d048069a24b0ec684023491148765321018486243b299080a541619cd50480659450ae6c8402328a184765321012642ec06c08c1a016265) e10k44TRRRLLLR

set_option maxRecDepth 100000 in
private def e10k44TRRRLLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5231607334044365122108743651208c8316616440cc1288520a214834029) e10k44Z)
 (e10k44U 0x246ca2840a84668ca8620420ae708c204d894136874520160682bac1b20813622858de1508058190b0eca86240cf4628764531026de30e6164406c10a8160320c7) e10k44Z)
 (e10k44U 0x15d98a1d4cd4509148d004c8421d950c841253090eca8624092582784365102492c0bc1a2b081248505e1950c481242150e86ca204920a187563412049049661640c42a0580c80e0e7) (e10k44N e10k44Z
 (e10k44U 0x505366153544526430221104873652107f890c29a3b1083f031211d8d484201123c44e102a285108616034068) e10k44Z))
 (e10k44U 0x1b29aa2a1b18a8211a0091084b92b18a01701321d8c95040b8065a8548c50c20c80e046) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6634565043514530231421068574312077aa13423a99083ba50615d8d0841dc12398591033082a0460d01a068) e10k44Z)
 (e10k44U 0x46242565174634035403122108765432015f902c33aa19082fb80e1d8d040957ab06cb0e86240b55826487532015d4c09c3b2a10828c40e151d8c8057298306eca84209b48387365421051a22ea1542484a0c40c81c127) (e10k44N e10k44Z
 (e10k44U 0xa8c6a8ca6206028464420f0c6a82410fd2287364510287e60ea154406c20c8250620b01a049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRLLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x4080aca28646421a154904b3082906340a81901c00a) e10k44Z)
 (e10k44U 0x28b39328288aa1a1a0191083a42b1900b9160615d8d0805c8123a85509210c228640e016048) e10k44Z)
 (e10k44U 0x456726565045644133031221087654302154b01b42ba18902a250921d94c8412f206ed06a8204a30a18476532104c841e61643082884c0d01a0a7) (e10k44N e10k44Z
 (e10k44U 0x303292a08231a01a1a891084c192a030c2c60e1d950c48214b050eca86403099813867452107be81c1bb2a1083df20e1d0d948060e0c39859102a88520a4150320c8) e10k44Z))
 (e10k44U 0x5705646135552204343211093765421042340cc3aa18901f7815e18950c4108242f0ca8462083d098573642103f6514a38b29901b4285e54d90409071330cea8642080c9884751632037448ca3ab09901a12265d94850c0c8833894d0e20861a01c166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x526654154253563032142108765432107db0342a3b1900bec815a1d4d0841eaa25b0530c21842a06216016068) e10k44Z)
 (e10k44U 0x82a8ce20a8c4ca6a8606242408cf06a240bf51248756320165684ba9c3209032630a1519cc805971830ae6c8402c70a18746351205e0296c14c406c20981502a0c7) (e10k44N e10k44Z
 (e10k44U 0x1594105514d8cc0489084215d90c84227308f0c6a82051292185764321087e436317040aa11122606815026069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRLLR : E19B.Tree :=
  e10k44N e10k44TRRRLLRL (e10k44U 0x900980a11921a21908691523243881e005) e10k44TRRRLLRR

set_option maxRecDepth 100000 in
private def e10k44TRRRLL : E19B.Tree :=
  e10k44N e10k44TRRRLLL (e10k44U 0x165247720456046551044123332107864310250e141cb42a190806fa0a5a150c84037502ed086204a1c2439865432100df214c32a190806e90661d188c4036c42f30ca462019e039864310250e0c1bb42a190806f609da150c840373032d086204a1c1437865432100dea13c32a190806e50561d188c4036a42930ca462019d037596432100da48c23ab190806720de5590c840368a30e8ac642019c438765432100d818e30720540b01a2a5) e10k44TRRRLLR

set_option maxRecDepth 100000 in
private def e10k44TRRRLRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x1544d8550950d0c4008841a1d14c842302430cea86241179128437652108ae60f1138406a21444a09416032069) e10k44Z)
 (e10k44U 0x5412485706462635332401109486230156daa1b42ba1908364509a15d0c805ad2826f0ca8420c01038674532106ce5142bb1a100b522460dd950841829070ec8a6420cf8628736542105be21e616440cc20a814834127) e10k44Z)
 (e10k44U 0x10b3aa322a298aa12198091081b44a9200a3bc058e61508051dd03126ca48208ee4298635421047711438f02144309212826087) (e10k44N e10k44Z
 (e10k44U 0xec0ce020242c88aa84664210eca86420ffe068764531207fd01aa43398903d560921d94c841da20d985908490a310a816034088) e10k44Z))
 (e10k44U 0xca450e8ca6a08cc28a66602442130ca8642058a068765432102c2c343b2a1908160611e158d0480b03050eca8620457d817865432102bc923c329a08115d485619cd04809aa0d0eac68240578c28756430122ba60c2bb2190813521a1d950c408ae0c3a8550260640a816186) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x56345635451403401322210678543210760923b2c1a0903b030a1d950c409d30c3a855103302260640a816068) e10k44Z)
 (e10k44U 0xf06ac46c24ac48a0680862420f2ca86420b8b0487632105452181bcb2298902dfc09e5950c40971e0330c6a8240b762298754312054301bc32299082d7511e1518c48168a84d0ea68204b2d116875431204f081da0d410c308680d01a147) (e10k44N e10k44Z
 (e10k44U 0x66124245342505431321087436521087230f412c40ca2184190580a816029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRLRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x29001a9b221a8890108339a10a8446f81e1d950c8423740d0eca864211b6057843651208db01c33a2990846c6061d950c8423480fa45609122861118320a2148340ca) e10k44Z)
 (e10k44U 0x84e4c6868aca246a0286420906ace420e214148765321071084c229bb108388286119cd4841c412398590c20c42a0580d00e088) e10k44Z)
 (e10k44U 0xc2aac82ac6826a408644210eac846209b8589765214304f81c6c1463245088c0a816047) (e10k44N e10k44Z
 (e10k44U 0x752616235046432435012109573210467f4a1bc32a1908421509e1914c8060ba82d0ea86421031124876532107ac81acb92081b3f330e1d950c8420c1850eca86403080c186745320181650c23b299083d720e1d194c841e8087c44e1032484a09815032168) e10k44Z))
 (e10k44U 0x410959104955908d14cd8c84042560dd0480f34452ae6c820478a219857342103c90a4bab1a0811e8846615d0c840e141930cea642061e068476351023ac48c3a1b28811dd1861d194c840d5899e02708294829016126) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x9d0c5951408d4d00c8508425d950c481f15052ea8c6204f7e819863541027bb10cc3229900bbf81619d4d0481e8925a835081988310680c81c0a8) e10k44Z)
 (e10k44U 0x1d08d4190c15194c584d088425d18d484192c89308c6a204c724196735412060b114b42a189032882a5e150c4815cc070a8ec6420c80c48573641205a451720b420c448a4128380e7) (e10k44N e10k44Z
 (e10k44U 0x19d91544910ccc149048421d950c84227b050eac864031418168375420188ea0e317040c921182a09414826069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRLRL : E19B.Tree :=
  e10k44N e10k44TRRRLRLL (e10k44U 0x32b82c02b2a18831128a1a19084c132a1880fe90661d50c8407c406d0e62a840399116875431201cc82c3389a2900e628619d144c8073112cf084260a3dc658763542101e4323c98a2b100c1185da090c4147b8b2f0ca648203c85897341652018228bc9ab0a100c11265cd9504806088b30c4a82602c4258965214301620ce514a3841901c205) e10k44TRRRLRLR

set_option maxRecDepth 100000 in
private def e10k44TRRRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2b08aa28a201911990821bc32900c69605e10d94842348c5a45609222462114288520e00e04a) e10k44Z)
 (e10k44U 0x865322576304126354432011087543201969ac1a1c3b289037a6090e1d94481b3b0290e6ca420da9213678451205fc81c21bab10836a3058e1d504817f106a90e64212d34658743652106f43243a1b2908367185e0d9148417f08b0ec6a8420bf82587654321069e0ce915840c8a118290541a7) e10k44Z)
 (e10k44U 0x231bb1a8a2883209aa902190843a32988125e505e18d504812fa44f0ca68420981118637541024b860f11381242304a0e016087) (e10k44N e10k44Z
 (e10k44U 0x2075231534654654302121087642053182b03c33aa190841481a191d4c80609c0b0ea8c602504a03867453021810912c32398093dc40e1d950c841c280fc44e0a214249094160320e8) e10k44Z))
 (e10k44U 0x56247665123423504430211098752431037908ba43299081bb605a1c950c40d22430cea648206e8988476153202ee48c23b298901b92321d914c480c8859855c0aa0921900e0e6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x54063615253454313422010547863120784c1421bb28903c030a1d914c841d9859a4561032284488a11834068) e10k44Z)
 (e10k44U 0x4575462306564351230231140876543210621033b42a189030f80e1d8c8411586306cb0e86240c21826487532105fec09c3b2a10829440e1519cc8416818306eac84209d4837856342105b828ec14c228520941901a127) (e10k44N e10k44Z
 (e10k44U 0x18a10b21802a09910868554328909062884c0d01a009) e10k44Z)))
 (e10k44U 0x208cc82a0a8a86686c2a44604208a52f0c0247e4132597860123ec0c3b1aa10811f099a614c90408f83594504a11a81881a086) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x40ac8646ca82c6a286404212eca68240e724298654321073720c3ab2190839a30a195d0c841cc183d02b083118320640a816088) e10k44Z)
 (e10k44U 0x1949491d0c540cd915040c88421d950c8415a40aa90ec6240ab182548763210544c0ac3a31908293486151d8c8414f9830ea8c6420a3c617846532104ce22e9158228460a4130160e7) (e10k44N e10k44Z
 (e10k44U 0x8031191a2aa2a01908843930a9a03f2145e188550c1f90639158904b30829063402c048) e10k44Z))
 (e10k44U 0x26734756325401012543210876543210452e03b412a081a09681961d0c84100302f0ca4826082550685473201400a1343a128189f54c21d9508c41049910ca86e042800c48674523013ea5443b2a11881f51621d9508c410f071865253084c0a816166) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x11b1182a328128a1918843b2299083f3885e19504c81e587189590d2212418c40a81c048) e10k44Z)
 (e10k44U 0x1d81804c9c41514d185508c8421d4c81059a440f2eca86420d1e0697654321068d02cbb22989034680e1d90c5481a2b0d08eca6420d1184847563120688c143b2298093434861d950c409a1a230ea64082c8fd07876543210654833c32a1908316415e1914c4818b20708eca6420b208687654321049603e9158112310a8160341e7) (e10k44N e10k44Z
 (e10k44U 0x30b290a9b011828a219087811c40a849444a0c82901c009) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TRRRLR : E19B.Tree :=
  e10k44N e10k44TRRRLRL (e10k44U 0x1d660da1c8d9508594c0491100c842615d0c84049c8930ae6824024e4298574310212b20cc3b1a09009084a61d90c84048418d0ae8642024d44685734120126a1342ba188109550561d8d048048224b0ec864202410c86574321012662432b9a09009330a195d0c4084a9830aec6824024092857643210120467403c04c0a8161e5) e10k44TRRRLRR

set_option maxRecDepth 100000 in
private def e10k44TRRRL : E19B.Tree :=
  e10k44N e10k44TRRRLL (e10k44U 0x8e22ae69068ac2eeac884660c4a042130ea8640213a0598754321009b01c33a1908283f515e1590c840262892ce84206a0e543684753210096a12c23b19008435061d8d0805425226b0ec684201251258763420108488a43b2990083d424de15908401d20a6f0ac84200e10368743210507e62c3ab2190804c311a5d0840d41c9870c8ea642012cc285476320108660bc31a100a84a24e15d8d0840249250aec684021089184765320107a44b9c2b210803a215ce15908401c106ed086204a1206387536421008e3143a9b21008411861cd9508401a88b0e6ca84200cc4387645320107814bb41aa10803708e1d94d084019027d04b01a01c404) e10k44TRRRLR

set_option maxRecDepth 100000 in
private def e10k44TRRRRLLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x15800d5940d910c844884114d88421e3140f0eca86421186066587432018c302c3b2a190846080d0de1948062b302f086ca4211586287654321086c03e915824889188450a2148380e9) e10k44Z)
 (e10k44U 0x409505000d4950c844261d908c41a5412b0ce86402d29068765432106d8465452a3829c09412826067) e10k44Z)
 (e10k44U 0xa02ec0c4ea284ca62a4868604208ac70e4208b52245638720145a90a433a990822d429219d4c80516a12a86d0e4208b4c254368720145a60c23b2990822d22a11d94c80516912ce906a4208b45267483520145a28bb421a90822d0c9da10d480516863c84d101a8852038186) (e10k44N e10k44Z
 (e10k44U 0xa08c48acc4aa86664822200c90ae6402f61816875341207ce89432ba19083f731211d58c841cd90bb053103218510a21a016088) e10k44Z))
 (e10k44U 0x109d8114c89519145d950c4c08425d950c804ac40ad08ea6420555426847532012a6a0ac3b2190094f44561d90c8049ea0b0ace86402514918754632102963143aa319009471861d950c804a1063d04b0620580b016126) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2a31b12b02a909980a2190843b2a1900bac815d6190c481d4b0598590a2122310580b016048) e10k44Z)
 (e10k44U 0x263754752643501136042321087652104359321cc2b218902c690a61590c40965c8330ca86420b322498654312058f114c3b2189029d80e5d948410d64a86f0ac86240b1942785643102596a0bc32a19082cc491e1950c48163a44b0ec86240a75038746532104d821f107810c260520d02a1a7) (e10k44N e10k44Z
 (e10k44U 0x542236565414014323210857643201870c0ec14c218430a82485412826029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRRLLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x115148d14cc1449048415ce19080635a838c5c102b04921182a0941482602a) e10k44Z)
 (e10k44U 0x2b3ab9b3289a122a00919083c32a1908388509e1914c805c3282d0ea86420e0d1287654321070c6143b229900b8830619d14c805c1943c44e092128260540c80e0c8) e10k44Z)
 (e10k44U 0x456543114054531364032221087654302150301ab43a1810a5d40dd960d04093a182ed0a862409d0a28376542104b441ec14c308250620b01a0a7) (e10k44N e10k44Z
 (e10k44U 0x1d59d914c4090d0d4488421d948410e11306cb0e8624102982658743201836c0b43aa1900c0f485619cd0841e62070cae6840303cc185764321079841c3b2a190840b1921d950c8060e0c3a456102a28460a415032128) e10k44Z))
 (e10k44U 0xace204c6aca848ca228648642012ea8c6402786059574630213c301c3a1b08129c760e11d94c480ed30508cae60247558184736120538ea2c3a3299081da5121915cc408eaa830eca864207251486754312039289243ab19081594151e158c480aca070ac8e6024648a18475631202c641c32a398811921861d158c840b188b945a04609413032206) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x14599d1454950d8cc05088421d950c841ebc0d0eac86402f5a058765432107aac143ab21900bd4605a1cd50841e32458c5c0a211825068148260a8) e10k44Z)
 (e10k44U 0x32bb128188a92a109b21a01084ba9b2100b208165d950c8418fc0706c8ea402bfd8187435620163c90c3ab21890317429e158d08415d20af0ac68420ad50384357620158260ea15410c310981a032107) (e10k44N e10k44Z
 (e10k44U 0x27365526410404321321087465310289860f113840aa2144250520e026029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRRLL : E19B.Tree :=
  e10k44N e10k44TRRRRLLL (e10k44U 0x162547645381240544765213032109586432101c3423c32108298a7a0e521d8c8406bd05290ec640237e818764520311b709cc3b1a1080d384a61d8d08046f42330eca64202fe0a89756421014b01bac3219080e161261908414c53b06a90ec642035d825487632011bec0cbb2290188db44d61d8d084069a24b0ec684023791148765321017e851cbab21080a540de595080c46e1470ae6c842032ca28573642011b450c1bb2a10809320e1d914c84059854f2c6a84202742387653421012009ec06c08c1a01a325) e10k44TRRRRLLR

set_option maxRecDepth 100000 in
private def e10k44TRRRRLRL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8d0d10c890c8044040861d914c2313028e4c3060b188527462810358c416629454c2a4244621600c80e069) e10k44Z)
 (e10k44U 0x1c558dd45995c8048d10d4084251cc8419589a86d08e6a420de5426857342016c0a0ac3b21900b56424de191484184a06926e240cac4ca38674532106f251433aa1900b60286159cd0805ab122e6d0a8420c248343872106566031c3b2a190837318a1d950c805a08c30e6c8a420bc8437863542105e411e616440ac20a8160341e7) e10k44Z)
 (e10k44U 0xbb0b12b2a2a1129a1a01908832c3a1890249609961d0c8052ab02906eac402949418473652014a450e5168228460c40c80e087) (e10k44N e10k44Z
 (e10k44U 0x105643560642335240321106384571027bec0ac3b21890404429d214d8409e7123a855101a484309219038068) e10k44Z))
 (e10k44U 0x2a3ac233923ab2080a9a18191084bb2a19009a9816595d0c084d440708ea6402c69d4386574312034ca143ab218811a5506595cc4810d024ad0ea864206552468754310233490ac3b219009664155da10c084b72070ce8a6204660a18467531202ba41c323a989014910e1d8d50840a084bc84d0620640c81c1c6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x29a2b29a08190920190843b192a083aa1c21d5884d01db0b194588c9282448460a81c048) e10k44Z)
 (e10k44U 0xa248c626ca464e0ac80862420ed084206aaba439857432105fd214c2ba19082fc906195cc40915e44730ea86420bc6229875432105c510cc3b219082a680de158c40917c1470ce8a6420bb4a28674532105ae50c1b3aa10829520e1d58d0841660a30e6ca84209d8438763542104e211f20b420c620680d01a1c7) (e10k44N e10k44Z
 (e10k44U 0x68aa86a2806a0264844210eca8642110a06438765102878c0ea15424486188490c20a816049) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRRLRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x6543435211202108674532108e2c0e915840c9122861118320a21483402b) e10k44Z)
 (e10k44U 0x42664a2a82680a846421b0518c91821a0540c80e008) e10k44Z)
 (e10k44U 0x29b0a32b22aa0818921019908343aa1810aaf80d91e14c48155b04cf06a8204a21213876542104c481e91582286084c0d01a087) (e10k44N e10k44Z
 (e10k44U 0x51026356434243025110876534210858384390b2a183e51861d94d08421102da154908b308290626054068) e10k44Z))
 (e10k44U 0xaf02ca06ea8c2ea064c828644210ca64082e7d60797654321044b034bb2a190822481659d14c481124072ca46208e64583867543120446c139c322890204606558c8501cc8a8b0ec8a642088d44783465210408a0b43aa19081fc4261950c085c8ea0ed0ea864207a9066875432103a482b3c2298901d240e11cd94480f814306eca8240664838746352103e028c39ab21081991161d950c8409680f985904a0c416034286) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x188dd0c9198044c810d54841e1158c481f7a85c84d103248608640e016028) e10k44Z)
 (e10k44U 0x31233a12b298b21a02819090823439a9082fb44521d94c8418c212ea70c8240cc8c284376521064860ba41b290831c2861d18d4841708a30ec86a420b8c3178635421056212ec14c406c20981502c107) (e10k44N e10k44Z
 (e10k44U 0x465735025315032414210456783210882836c14c40ac09842a06416016029) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRRLR : E19B.Tree :=
  e10k44N e10k44TRRRRLRL (e10k44U 0x10a2b120b2ab22a0021199890843b2a0819121c0e151d8c84090604f0ca8640247f0195467321023d214c39a920091c8865e1948c4089c0708aec46204798267853420123888a43ab190811340e1d94d08048c8634c2c8608540b01a146) e10k44TRRRRLRR

set_option maxRecDepth 100000 in
private def e10k44TRRRRL : E19B.Tree :=
  e10k44N e10k44TRRRRLL (e10k44U 0x64776543164253475324563220110867543210102c24321ba8900816090e1d9484040302b086ec2401fd224853761200fc90ac3b2190807f43121d94c8403f2130a68ce2401fcc28435671200fc60c2b39a10807f252119cd48403f1230e8ca64201ec497864352100f618ea1540c80d00e1a5) e10k44TRRRRLR

set_option maxRecDepth 100000 in
private def e10k44TRRRRRLL : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x60a2804c0ca8426420ed0a84621175884867352108cac262550c98a09841a0540c80e049) e10k44Z)
 (e10k44U 0x1d4490d810480c85950c8421d950c841b8b80ed008462ad21a0768543210690c0bc32011a8b48541e1914c805a42850ec840a62d20c887643502169062619494c21a0540c80e0e7) e10k44Z)
 (e10k44U 0x2c08a668c08aa8c8644406220b12e8642091f0194785321048b40cb3aa190824688a61d90c8411dc06704ec8a209054185376421047860ca8d4224430941881a0c7) (e10k44N e10k44Z
 (e10k44U 0xae4a20c42ca8a82684604210eca8642100e0687654312080501ac1b3a100bfb506159cd0481e3125985908510a310a816032088) e10k44Z))
 (e10k44U 0xc8a806ac4c26a8c8ca6842406212eca864205f6068375641202f6c1423ab180917c605e1194c840bda890e8ca62045e9417683541202e891343aa190813e41a1d18d4840b28a98c5c04609412826106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x28b32280a191a9a1809210843b229900bba815a1d4d0481da225945a0a2106310680c81c048) e10k44Z)
 (e10k44U 0xe24a864a02ccca2a8606484210eca84260b63067965432105e5823cb2a19082f0c09e5950c80577e0330e6a8402b7a2198754321055b033c32299082ec509e1914c80574a82d0ea68402b1d11687543210500835a0d410a320640e016147) (e10k44N e10k44Z
 (e10k44U 0x29aa129b20828a18119087412c40ca2124308580a816009) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRRRLR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x338b191a21aa89010833c22990846d485d920d484236983a456102b048a118320a41503204a) e10k44Z)
 (e10k44U 0x19151d599501484c408cc841a0dd14409c6a83c44e08a142230540981a028) e10k44Z)
 (e10k44U 0x158898114d91545190c4c088425d950c8414ac0d0cea68240a5182768543201526c0bc32a1908292509e1950c80546282d0ea8642097d0687635420150e30e5168148260640a8160e7) (e10k44N e10k44Z
 (e10k44U 0x283a9288231b21aa1809108109a3283c41581e1d950c84215c0d0eca864210aa0587654321085301b2a1c39084081861d950c841c500f98590c2284510a8160320c8) e10k44Z))
 (e10k44U 0xe28a462c8a4c86e46ac08062420f2ca864207bf048746310252ef81bcab218901eec09a6150c804f460330ea684026f6119875432013c304cc3b2990818280e5d94c8050de286d08ea62407ad426847532013aca0b43a299081ec491a1cd50804eba4290eca642056d0387463520132c28cb9b2a10817210e1d90d4804cb86370330428981502c206) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x2ce08acac42a866602844212cea86240fa6829675432017cd40bb42990823e49165d950c841ebc892eca86402f764196835412079b114c3aa19083a08161d590c841d208b8c3c0831182506814826108) e10k44Z)
 (e10k44U 0x40536260156534534413022108765240315ef41cabb1a09032da0a559d0c409975032d06a8240c0622986543210659064c3b219082c080e151d8c4098f98306ec8a4209fc8386743512058e196a0d420c4a09412832127) (e10k44N e10k44Z
 (e10k44U 0x185408914d491014cc484215d90c84229302d06ea842112d4158764312087481e317040c92114290981482a069) e10k44Z)))

set_option maxRecDepth 100000 in
private def e10k44TRRRRRL : E19B.Tree :=
  e10k44N e10k44TRRRRRLL (e10k44U 0x4584567534642037551641232130042317605820303c3b2a190810d81a1d950c8408640b0eca8642042e0362174305820e91a2b1c39080f04891e0d9484077a4290cea64203a109364857210176819338a182c10730d50da1c84078184e870ca4203bcc18476532101d044b1c22b9080bb20d9d20d4840740a2906cea4202ec437684352101d018c231ba9080bb08d961cd08405e02b0eca864202f00d87654321010203f2134288520342a5) e10k44TRRRRRLR

set_option maxRecDepth 100000 in
private def e10k44TRRRRRR : E19B.Tree :=
 (e10k44N (e10k44N (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x8c84aa20604a6826421945a103308450c42484a0e02600a) e10k44Z)
 (e10k44U 0x2831109b00a918a218219084c32a190837e905da150c841bf3038c504a11c8188540b01a048) e10k44Z)
 (e10k44U 0x1159084dd188d5490d0054c84120dd9404934283086eca204994c18476352104cc4a7412c2184508c12826067) (e10k44N e10k44Z
 (e10k44U 0xea40c4ac82a684686a20420906eac42104d413876451207ea81c239b29084132860d9d50481fa9079859103308320a415032088) e10k44Z))
 (e10k44U 0x1e1158455890490c81d18c0c94421d9504c80dce0cf2a8c642070b04697543120389813cb2a18811c1c0661518c840df44930a8c62046f6219876532102f1033422b99081b7511e1158c408d8a82b0ec862406b51278654310235088a43b2990815741a1d950c408cb06368350428c40e0161a6) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x56054053653542121034210548763102788c0ac1ba30903bb50a15cd90841dd949945a1032284508a11832068) e10k44Z)
 (e10k44U 0x282338aba3212b291991a00884ac3a190830fa0a56190c80587503308ea6420bf6429856432015f320cc3aa190830989261d50c80580c4330ec86420a16068756342015ba28e30f020a4a09819016107) (e10k44N e10k44Z
 (e10k44U 0xac8a2a84a860608462420e90ac624110182687354210886916317040ca210a2906216016049) e10k44Z)))
 (e10k44U 0xa28e2c8a68c48a6cca48606242108cea62404c582846573102262c0b43a2990092b4921951cc40897242d0ea864204ad1486574312025c894329ba081128186195cd0480940a5a4560620540c80e106) (e10k44N (e10k44N (e10k44N e10k44Z
 (e10k44U 0x5271546605145413403221086754320174102ba432988139760619cd50805c9943b05308610c2486815026068) e10k44Z)
 (e10k44U 0x537025664552336142413210087654321057b01bc231180aabc60d921d4c8415db04870eca420ae981487365210558911c3b2a10826640e14dd188055498306ec8a4209a48378465320153224ea1542184a08c12834127) (e10k44N e10k44Z
 (e10k44U 0x61350120223440341321078654321086380d3121304b2182188540b01a029) e10k44Z))
 (e10k44U 0xae0aca8cac68422648640213082ca6408462198654132042304bc0a2b190211505e15850c8108a230e6ca428080c4c87265143034e24cbb1928a02030d25d88550c0d3863835a0d410a31034106) (e10k44N (e10k44N e10k44Z
 (e10k44U 0x736525063416534043122109864320157e6c1b243a98903f1609521d8c841f030270eca8420ebd038547632107b260c1bb2a10839620e1d90d4841e6863a8551032484a0c40d01a0e8) e10k44Z)
 (e10k44U 0xea40c6ea0642084ac886a242108ea4206cbda439856432106b1214c2b21900b5190661914c841ab44930c8a6420d4e2298754320169d08cc3b2190831981661d90c84194406f0ca62048d30c386574321068e61432ba1900b3830619d14c8419d14508eca6420b748387465321058c21f10b820c4a098148341c7) (e10k44N e10k44Z
 (e10k44U 0x4e0c8460a08aa86426420a90ec642114184487653210888836616440a84906310a816034049) e10k44Z))))

set_option maxRecDepth 100000 in
private def e10k44TRRRRR : E19B.Tree :=
  e10k44N e10k44TRRRRRL (e10k44U 0xdd05914ddd418cc54d4508980904261950c8406140d30ca8640230a05976541230182c34bb2a09018c161619d50c84060308eb0c864202ed82758643201176c0ac3a319080b848961d18c8045c24290eca642026d0648765320113682c2a3399080b530a1519cc8045a9830aec864202bc9285764320115e48c23b2990808e21a11d94c8044710b0eca864202b03287654320115818ea1540c80e016265) e10k44TRRRRRR

set_option maxRecDepth 100000 in
private def e10k44TRRRR : E19B.Tree :=
  e10k44N e10k44TRRRRL (e10k44U 0xa06ec80eac26684e846c6ea84a24200f0ca8642016a867865432010b542cac3a1908064a12561d0c480305052b0e86204182817685432100b5233b42a190085a916615d0c8403248930ae86240182429857431020c120cc3b2189005782a61d90c4082bc12f30c8a4201360679864520109b02cc32a190805a61a61950c8042d30acb0e86420191846587431200c0c132c3a18810606065a150c8402d28d2d0a86402169456857432100c8a2342ba1890060509a15d0c40830282b0ec8624015d0a5876431020ae849cc32290804d418e6191480426a0aeb2c6824015c927596341020ae48c1bb2a10804d21a0dd9508042690af2ac6824015c527956341020ae28c39b2a10804d11a1cd9508042688b981d011838484) e10k44TRRRRR

set_option maxRecDepth 100000 in
private def e10k44TRRR : E19B.Tree :=
  e10k44N e10k44TRRRL (e10k44U 0x406a8c0a486ea6e884c6648aa422200f0c6420a80aa83958643210053414ac193200829a05da0c841501548730ac864200a64298532640105320cc399328082784661d94c84013c0cf308c6a2009203986321054054c1bac321908029609d60c9900414b032d06420a80a943785643210052a13c299320082950521cc9940413a2290eca642009d0629846351004881ba491ab00827285d25588c401391504ec8a6200908379423560104e30bca2b118802712a1c9914c4012087941a81901a304) e10k44TRRRR

set_option maxRecDepth 100000 in
private def e10k44TRR : E19B.Tree :=
  e10k44N e10k44TRRL (e10k44U 0x219121895cd95d089d14d85d504cc8440121cd9484008a4890e6ca2400452248736510202290a43b1a90801145121d8d448008a2490ec6a2040451148765321002286243b2989001142921d94c40808a1308e6ca420044a4847365120022514239b288101128611d8d48400892908ec6a2400449284763510202248c23b2990801123211d94c4800891508eca6204044898743652100223243a1b289001118a1d0d94408088c30e8c6a420044548746351200222943a31a8810111461d194c840088990e8ca62400444a87465310202224f811c00e363) e10k44TRRR

set_option maxRecDepth 100000 in
private def e10k44TR : E19B.Tree :=
  e10k44N e10k44TRL (e10k44U 0x8353567489652834326505724273140161087654321001703cc3b2a10800a81a61d9508040540b30eca804202a0386574321001293432ba190080949521cd94840042490cae8604202523487365120010912439b28810084861951cc84004a2d0ca8e6402025154876352100108a432a3981080944d21d8d44800422490ec6a2040211186543721001287432a1b90080943521d94c840042190ca86e0420250b48765312001085243b298810084261d950c84002a0e6a90ec42001d0635487620100e829aa43b01080740da15d0c8400494cd0ae86402024a584736521001052342ba181080928e11cd944800414508e6ca204020a16854732100124b342a3990080925611d8d484004128d0a8e60420249384763512001049423b1a881008245a150dc8400491cd0a86e4020248d84765321001046342a1b81080922e11d94c4800411508eca62040208978654321000a43a9a43b1080072194d21d88040390aa690ec04201c836587432100123332c3a19008091961d0d94840040c8cb0e86042024638743651200103143a1b28810081859611cc840048accb08e6402024558746352100102a32c23981080914e1d18d4480040a50e8c6a204020516584372100122732c21b9008091361d194c84004098cb086e0420244b8746531200102543a329881008125da150c8400288ea870ec42001c4654387620100e22aa1c3b01080710d50e1d88400284f0ec6a842001c2687635420100e12c3b1aa01080708d50de188400282f0eca6842001c1687653420100e0ac3b29a01080704d50dda08400281f0eca8642001c0e87654320100e06c3b2a181080702e1d950c8400300fe0470a62) e10k44TRR

set_option maxRecDepth 100000 in
private def e10k44T : E19B.Tree :=
  e10k44N e10k44TL (e10k44U 0x8591e0ca059c649d59950c861c11418d144e08021d950c840014710eca8462000a348765421300051943b2a10818028c61d9490c40014590eca4826000a2a87652410300514c3b290a1800289a1d948500c0144b0eca4208600a238762543100050e43b12a09800286a1d895040c014330ec4a286000a168762514030050ac3b12882180284e1d88550c00141d0ec42a80600a0d87621504300505c3b1082a180281e5d950c840012712eca8462000934976542130004994bb2a10818024c65d9490c40012592eca482600092a97652410300494cbb290a1800249a5d948500c0124b2eca42086009239762543100048e4bb12a09800246a5d895040c012332ec4a2860009169762514030048acbb12882180244e5d88550c00121d2ec42a8060090d97621504300485cbb1082a180241de5950c84001170f2ca84620008b4796542130004593cb2a10818022c5e59490c4001158f2ca48260008aa79652410300454bcb290a18002299e5948500c0114af2ca42086008a37962543100044e3cb12a098002269e5895040c01132f2c4a2860008967962514030044abcb12882180224de588550c00111cf2c42a8060088d79621504300445bcb1082a180221dda550c840010f0ed2a8462000874769542130004393b4aa10818021c5da5490c40010d8ed2a482600086a76952410300434bb4a90a18002199da548500c010caed2a42086008637692543100042e3b492a098002169da495040c010b2ed24a2860008567692514030042abb492882180214dda48550c00109ced242a8060084d76921504300425bb49082a180211e1d950c840008790eca862400043a8765431020021cc3b2a09900010da1d9504c080086b0eca82064004338765143200021743b28a1810010b61d94500c8008570eca20864004278761543200020f43b0aa1810010761d85500c8008370ec2a08640041787610543200207f80be1) e10k44TR

set_option maxRecDepth 100000 in
private def e10k44start : List (ℕ × ℕ × ℕ) := [(15,0,361617201270),(23,0,361617754230),(27,0,361617784950),(29,0,361617786630),(30,0,361617786720),(39,0,361625618550),(43,0,361625649270),(45,0,361625650950),(46,0,361625651040),(51,0,361626079350),(53,0,361626081030),(54,0,361626081120),(57,0,361626104070),(58,0,361626104160),(60,0,361626105360),(71,0,361735719030),(75,0,361735749750),(77,0,361735751430),(78,0,361735751520),(83,0,361736179830),(85,0,361736181510),(86,0,361736181600),(89,0,361736204550),(90,0,361736204640),(92,0,361736205840),(99,0,361742078070),(101,0,361742079750),(102,0,361742079840),(105,0,361742102790),(106,0,361742102880),(108,0,361742104080),(113,0,361742409990),(114,0,361742410080),(116,0,361742411280),(120,0,361742426640),(135,0,363245668470),(139,0,363245699190),(141,0,363245700870),(142,0,363245700960),(147,0,363246129270),(149,0,363246130950),(150,0,363246131040),(153,0,363246153990),(154,0,363246154080),(156,0,363246155280),(163,0,363252027510),(165,0,363252029190),(166,0,363252029280),(169,0,363252052230),(170,0,363252052320),(172,0,363252053520),(177,0,363252359430),(178,0,363252359520),(180,0,363252360720),(184,0,363252376080),(195,0,363330670710),(197,0,363330672390),(198,0,363330672480),(201,0,363330695430),(202,0,363330695520),(204,0,363330696720),(209,0,363331002630),(210,0,363331002720),(212,0,363331003920),(216,0,363331019280),(225,0,363334934790),(226,0,363334934880),(228,0,363334936080),(232,0,363334951440),(240,0,363335135760),(263,0,383378327670),(267,0,383378358390),(269,0,383378360070),(270,0,383378360160),(275,0,383378788470),(277,0,383378790150),(278,0,383378790240),(281,0,383378813190),(282,0,383378813280),(284,0,383378814480),(291,0,383384686710),(293,0,383384688390),(294,0,383384688480),(297,0,383384711430),(298,0,383384711520),(300,0,383384712720),(305,0,383385018630),(306,0,383385018720),(308,0,383385019920),(312,0,383385035280),(323,0,383463329910),(325,0,383463331590),(326,0,383463331680),(329,0,383463354630),(330,0,383463354720),(332,0,383463355920),(337,0,383463661830),(338,0,383463661920),(340,0,383463663120),(344,0,383463678480),(353,0,383467593990),(354,0,383467594080),(356,0,383467595280),(360,0,383467610640),(368,0,383467794960),(387,0,384469962870),(389,0,384469964550),(390,0,384469964640),(393,0,384469987590),(394,0,384469987680),(396,0,384469988880),(401,0,384470294790),(402,0,384470294880),(404,0,384470296080),(408,0,384470311440),(417,0,384474226950),(418,0,384474227040),(420,0,384474228240),(424,0,384474243600),(432,0,384474427920),(449,0,384521412870),(450,0,384521412960),(452,0,384521414160),(456,0,384521429520),(464,0,384521613840),(480,0,384523579920),(519,0,641076365430),(523,0,641076396150),(525,0,641076397830),(526,0,641076397920),(531,0,641076826230),(533,0,641076827910),(534,0,641076828000),(537,0,641076850950),(538,0,641076851040),(540,0,641076852240),(547,0,641082724470),(549,0,641082726150),(550,0,641082726240),(553,0,641082749190),(554,0,641082749280),(556,0,641082750480),(561,0,641083056390),(562,0,641083056480),(564,0,641083057680),(568,0,641083073040),(579,0,641161367670),(581,0,641161369350),(582,0,641161369440),(585,0,641161392390),(586,0,641161392480),(588,0,641161393680),(593,0,641161699590),(594,0,641161699680),(596,0,641161700880),(600,0,641161716240),(609,0,641165631750),(610,0,641165631840),(612,0,641165633040),(616,0,641165648400),(624,0,641165832720),(643,0,642168000630),(645,0,642168002310),(646,0,642168002400),(649,0,642168025350),(650,0,642168025440),(652,0,642168026640),(657,0,642168332550),(658,0,642168332640),(660,0,642168333840),(664,0,642168349200),(673,0,642172264710),(674,0,642172264800),(676,0,642172266000),(680,0,642172281360),(688,0,642172465680),(705,0,642219450630),(706,0,642219450720),(708,0,642219451920),(712,0,642219467280),(720,0,642219651600),(736,0,642221617680),(771,0,654247596150),(773,0,654247597830),(774,0,654247597920),(777,0,654247620870),(778,0,654247620960),(780,0,654247622160),(785,0,654247928070),(786,0,654247928160),(788,0,654247929360),(792,0,654247944720),(801,0,654251860230),(802,0,654251860320),(804,0,654251861520),(808,0,654251876880),(816,0,654252061200),(833,0,654299046150),(834,0,654299046240),(836,0,654299047440),(840,0,654299062800),(848,0,654299247120),(864,0,654301213200),(897,0,654802362630),(898,0,654802362720),(900,0,654802363920),(904,0,654802379280),(912,0,654802563600),(928,0,654804529680),(960,0,654820258320)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TLLLL : e10k44TLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TLLLLLLL : e10k44TLLLLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLLLLR : e10k44TLLLLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLLLL : e10k44TLLLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLLLL
    exact E19B.Tree.all_node_of he10k44TLLLLLLL (by decide +kernel) he10k44TLLLLLLR
  have he10k44TLLLLLRL : e10k44TLLLLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLLLRR : e10k44TLLLLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLLLR : e10k44TLLLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLLLR
    exact E19B.Tree.all_node_of he10k44TLLLLLRL (by decide +kernel) he10k44TLLLLLRR
  have he10k44TLLLLL : e10k44TLLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLLL
    exact E19B.Tree.all_node_of he10k44TLLLLLL (by decide +kernel) he10k44TLLLLLR
  have he10k44TLLLLRLL : e10k44TLLLLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLLRLR : e10k44TLLLLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLLRL : e10k44TLLLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLLRL
    exact E19B.Tree.all_node_of he10k44TLLLLRLL (by decide +kernel) he10k44TLLLLRLR
  have he10k44TLLLLRRL : e10k44TLLLLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLLRRR : e10k44TLLLLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLLRR : e10k44TLLLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLLRR
    exact E19B.Tree.all_node_of he10k44TLLLLRRL (by decide +kernel) he10k44TLLLLRRR
  have he10k44TLLLLR : e10k44TLLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLLR
    exact E19B.Tree.all_node_of he10k44TLLLLRL (by decide +kernel) he10k44TLLLLRR
  unfold e10k44TLLLL
  exact E19B.Tree.all_node_of he10k44TLLLLL (by decide +kernel) he10k44TLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TLLLR : e10k44TLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TLLLRLLL : e10k44TLLLRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLRLLR : e10k44TLLLRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLRLL : e10k44TLLLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLRLL
    exact E19B.Tree.all_node_of he10k44TLLLRLLL (by decide +kernel) he10k44TLLLRLLR
  have he10k44TLLLRLRL : e10k44TLLLRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLRLRR : e10k44TLLLRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLRLR : e10k44TLLLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLRLR
    exact E19B.Tree.all_node_of he10k44TLLLRLRL (by decide +kernel) he10k44TLLLRLRR
  have he10k44TLLLRL : e10k44TLLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLRL
    exact E19B.Tree.all_node_of he10k44TLLLRLL (by decide +kernel) he10k44TLLLRLR
  have he10k44TLLLRRLL : e10k44TLLLRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLRRLR : e10k44TLLLRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLRRL : e10k44TLLLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLRRL
    exact E19B.Tree.all_node_of he10k44TLLLRRLL (by decide +kernel) he10k44TLLLRRLR
  have he10k44TLLLRRR : e10k44TLLLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLLRR : e10k44TLLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLLRR
    exact E19B.Tree.all_node_of he10k44TLLLRRL (by decide +kernel) he10k44TLLLRRR
  unfold e10k44TLLLR
  exact E19B.Tree.all_node_of he10k44TLLLRL (by decide +kernel) he10k44TLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TLLRL : e10k44TLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TLLRLLLL : e10k44TLLRLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRLLLR : e10k44TLLRLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRLLL : e10k44TLLRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRLLL
    exact E19B.Tree.all_node_of he10k44TLLRLLLL (by decide +kernel) he10k44TLLRLLLR
  have he10k44TLLRLLRL : e10k44TLLRLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRLLRR : e10k44TLLRLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRLLR : e10k44TLLRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRLLR
    exact E19B.Tree.all_node_of he10k44TLLRLLRL (by decide +kernel) he10k44TLLRLLRR
  have he10k44TLLRLL : e10k44TLLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRLL
    exact E19B.Tree.all_node_of he10k44TLLRLLL (by decide +kernel) he10k44TLLRLLR
  have he10k44TLLRLRLL : e10k44TLLRLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRLRLR : e10k44TLLRLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRLRL : e10k44TLLRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRLRL
    exact E19B.Tree.all_node_of he10k44TLLRLRLL (by decide +kernel) he10k44TLLRLRLR
  have he10k44TLLRLRR : e10k44TLLRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRLR : e10k44TLLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRLR
    exact E19B.Tree.all_node_of he10k44TLLRLRL (by decide +kernel) he10k44TLLRLRR
  unfold e10k44TLLRL
  exact E19B.Tree.all_node_of he10k44TLLRLL (by decide +kernel) he10k44TLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TLLRR : e10k44TLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TLLRRLLL : e10k44TLLRRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRRLLR : e10k44TLLRRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRRLL : e10k44TLLRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRRLL
    exact E19B.Tree.all_node_of he10k44TLLRRLLL (by decide +kernel) he10k44TLLRRLLR
  have he10k44TLLRRLRL : e10k44TLLRRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRRLRR : e10k44TLLRRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRRLR : e10k44TLLRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRRLR
    exact E19B.Tree.all_node_of he10k44TLLRRLRL (by decide +kernel) he10k44TLLRRLRR
  have he10k44TLLRRL : e10k44TLLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRRL
    exact E19B.Tree.all_node_of he10k44TLLRRLL (by decide +kernel) he10k44TLLRRLR
  have he10k44TLLRRRLL : e10k44TLLRRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRRRLR : e10k44TLLRRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRRRL : e10k44TLLRRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRRRL
    exact E19B.Tree.all_node_of he10k44TLLRRRLL (by decide +kernel) he10k44TLLRRRLR
  have he10k44TLLRRRR : e10k44TLLRRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLLRRR : e10k44TLLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLRRR
    exact E19B.Tree.all_node_of he10k44TLLRRRL (by decide +kernel) he10k44TLLRRRR
  unfold e10k44TLLRR
  exact E19B.Tree.all_node_of he10k44TLLRRL (by decide +kernel) he10k44TLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TLRLL : e10k44TLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TLRLLLLL : e10k44TLRLLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLLLLR : e10k44TLRLLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLLLL : e10k44TLRLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLLLL
    exact E19B.Tree.all_node_of he10k44TLRLLLLL (by decide +kernel) he10k44TLRLLLLR
  have he10k44TLRLLLRL : e10k44TLRLLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLLLRR : e10k44TLRLLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLLLR : e10k44TLRLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLLLR
    exact E19B.Tree.all_node_of he10k44TLRLLLRL (by decide +kernel) he10k44TLRLLLRR
  have he10k44TLRLLL : e10k44TLRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLLL
    exact E19B.Tree.all_node_of he10k44TLRLLLL (by decide +kernel) he10k44TLRLLLR
  have he10k44TLRLLRLL : e10k44TLRLLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLLRLR : e10k44TLRLLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLLRL : e10k44TLRLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLLRL
    exact E19B.Tree.all_node_of he10k44TLRLLRLL (by decide +kernel) he10k44TLRLLRLR
  have he10k44TLRLLRRL : e10k44TLRLLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLLRRR : e10k44TLRLLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLLRR : e10k44TLRLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLLRR
    exact E19B.Tree.all_node_of he10k44TLRLLRRL (by decide +kernel) he10k44TLRLLRRR
  have he10k44TLRLLR : e10k44TLRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLLR
    exact E19B.Tree.all_node_of he10k44TLRLLRL (by decide +kernel) he10k44TLRLLRR
  unfold e10k44TLRLL
  exact E19B.Tree.all_node_of he10k44TLRLLL (by decide +kernel) he10k44TLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TLRLR : e10k44TLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TLRLRLLL : e10k44TLRLRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLRLLR : e10k44TLRLRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLRLL : e10k44TLRLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLRLL
    exact E19B.Tree.all_node_of he10k44TLRLRLLL (by decide +kernel) he10k44TLRLRLLR
  have he10k44TLRLRLRL : e10k44TLRLRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLRLRR : e10k44TLRLRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLRLR : e10k44TLRLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLRLR
    exact E19B.Tree.all_node_of he10k44TLRLRLRL (by decide +kernel) he10k44TLRLRLRR
  have he10k44TLRLRL : e10k44TLRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLRL
    exact E19B.Tree.all_node_of he10k44TLRLRLL (by decide +kernel) he10k44TLRLRLR
  have he10k44TLRLRRLL : e10k44TLRLRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLRRLR : e10k44TLRLRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLRRL : e10k44TLRLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLRRL
    exact E19B.Tree.all_node_of he10k44TLRLRRLL (by decide +kernel) he10k44TLRLRRLR
  have he10k44TLRLRRR : e10k44TLRLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRLRR : e10k44TLRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRLRR
    exact E19B.Tree.all_node_of he10k44TLRLRRL (by decide +kernel) he10k44TLRLRRR
  unfold e10k44TLRLR
  exact E19B.Tree.all_node_of he10k44TLRLRL (by decide +kernel) he10k44TLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TLRRL : e10k44TLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TLRRLLLL : e10k44TLRRLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRLLLR : e10k44TLRRLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRLLL : e10k44TLRRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRLLL
    exact E19B.Tree.all_node_of he10k44TLRRLLLL (by decide +kernel) he10k44TLRRLLLR
  have he10k44TLRRLLRL : e10k44TLRRLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRLLRR : e10k44TLRRLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRLLR : e10k44TLRRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRLLR
    exact E19B.Tree.all_node_of he10k44TLRRLLRL (by decide +kernel) he10k44TLRRLLRR
  have he10k44TLRRLL : e10k44TLRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRLL
    exact E19B.Tree.all_node_of he10k44TLRRLLL (by decide +kernel) he10k44TLRRLLR
  have he10k44TLRRLRLL : e10k44TLRRLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRLRLR : e10k44TLRRLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRLRL : e10k44TLRRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRLRL
    exact E19B.Tree.all_node_of he10k44TLRRLRLL (by decide +kernel) he10k44TLRRLRLR
  have he10k44TLRRLRR : e10k44TLRRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRLR : e10k44TLRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRLR
    exact E19B.Tree.all_node_of he10k44TLRRLRL (by decide +kernel) he10k44TLRRLRR
  unfold e10k44TLRRL
  exact E19B.Tree.all_node_of he10k44TLRRLL (by decide +kernel) he10k44TLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TLRRR : e10k44TLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TLRRRLLL : e10k44TLRRRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRRLLR : e10k44TLRRRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRRLL : e10k44TLRRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRRLL
    exact E19B.Tree.all_node_of he10k44TLRRRLLL (by decide +kernel) he10k44TLRRRLLR
  have he10k44TLRRRLRL : e10k44TLRRRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRRLRR : e10k44TLRRRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRRLR : e10k44TLRRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRRLR
    exact E19B.Tree.all_node_of he10k44TLRRRLRL (by decide +kernel) he10k44TLRRRLRR
  have he10k44TLRRRL : e10k44TLRRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRRL
    exact E19B.Tree.all_node_of he10k44TLRRRLL (by decide +kernel) he10k44TLRRRLR
  have he10k44TLRRRRLL : e10k44TLRRRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRRRLR : e10k44TLRRRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRRRL : e10k44TLRRRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRRRL
    exact E19B.Tree.all_node_of he10k44TLRRRRLL (by decide +kernel) he10k44TLRRRRLR
  have he10k44TLRRRRR : e10k44TLRRRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TLRRRR : e10k44TLRRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRRRR
    exact E19B.Tree.all_node_of he10k44TLRRRRL (by decide +kernel) he10k44TLRRRRR
  unfold e10k44TLRRR
  exact E19B.Tree.all_node_of he10k44TLRRRL (by decide +kernel) he10k44TLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TRLLL : e10k44TRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TRLLLLLL : e10k44TRLLLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLLLLR : e10k44TRLLLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLLLL : e10k44TRLLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLLLL
    exact E19B.Tree.all_node_of he10k44TRLLLLLL (by decide +kernel) he10k44TRLLLLLR
  have he10k44TRLLLLRL : e10k44TRLLLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLLLRR : e10k44TRLLLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLLLR : e10k44TRLLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLLLR
    exact E19B.Tree.all_node_of he10k44TRLLLLRL (by decide +kernel) he10k44TRLLLLRR
  have he10k44TRLLLL : e10k44TRLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLLL
    exact E19B.Tree.all_node_of he10k44TRLLLLL (by decide +kernel) he10k44TRLLLLR
  have he10k44TRLLLRLL : e10k44TRLLLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLLRLR : e10k44TRLLLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLLRL : e10k44TRLLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLLRL
    exact E19B.Tree.all_node_of he10k44TRLLLRLL (by decide +kernel) he10k44TRLLLRLR
  have he10k44TRLLLRRL : e10k44TRLLLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLLRRR : e10k44TRLLLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLLRR : e10k44TRLLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLLRR
    exact E19B.Tree.all_node_of he10k44TRLLLRRL (by decide +kernel) he10k44TRLLLRRR
  have he10k44TRLLLR : e10k44TRLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLLR
    exact E19B.Tree.all_node_of he10k44TRLLLRL (by decide +kernel) he10k44TRLLLRR
  unfold e10k44TRLLL
  exact E19B.Tree.all_node_of he10k44TRLLLL (by decide +kernel) he10k44TRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TRLLR : e10k44TRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TRLLRLLL : e10k44TRLLRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLRLLR : e10k44TRLLRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLRLL : e10k44TRLLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLRLL
    exact E19B.Tree.all_node_of he10k44TRLLRLLL (by decide +kernel) he10k44TRLLRLLR
  have he10k44TRLLRLRL : e10k44TRLLRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLRLRR : e10k44TRLLRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLRLR : e10k44TRLLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLRLR
    exact E19B.Tree.all_node_of he10k44TRLLRLRL (by decide +kernel) he10k44TRLLRLRR
  have he10k44TRLLRL : e10k44TRLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLRL
    exact E19B.Tree.all_node_of he10k44TRLLRLL (by decide +kernel) he10k44TRLLRLR
  have he10k44TRLLRRLL : e10k44TRLLRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLRRLR : e10k44TRLLRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLRRL : e10k44TRLLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLRRL
    exact E19B.Tree.all_node_of he10k44TRLLRRLL (by decide +kernel) he10k44TRLLRRLR
  have he10k44TRLLRRR : e10k44TRLLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLLRR : e10k44TRLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLLRR
    exact E19B.Tree.all_node_of he10k44TRLLRRL (by decide +kernel) he10k44TRLLRRR
  unfold e10k44TRLLR
  exact E19B.Tree.all_node_of he10k44TRLLRL (by decide +kernel) he10k44TRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TRLRL : e10k44TRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TRLRLLLL : e10k44TRLRLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRLLLR : e10k44TRLRLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRLLL : e10k44TRLRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRLLL
    exact E19B.Tree.all_node_of he10k44TRLRLLLL (by decide +kernel) he10k44TRLRLLLR
  have he10k44TRLRLLRL : e10k44TRLRLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRLLRR : e10k44TRLRLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRLLR : e10k44TRLRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRLLR
    exact E19B.Tree.all_node_of he10k44TRLRLLRL (by decide +kernel) he10k44TRLRLLRR
  have he10k44TRLRLL : e10k44TRLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRLL
    exact E19B.Tree.all_node_of he10k44TRLRLLL (by decide +kernel) he10k44TRLRLLR
  have he10k44TRLRLRLL : e10k44TRLRLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRLRLR : e10k44TRLRLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRLRL : e10k44TRLRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRLRL
    exact E19B.Tree.all_node_of he10k44TRLRLRLL (by decide +kernel) he10k44TRLRLRLR
  have he10k44TRLRLRR : e10k44TRLRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRLR : e10k44TRLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRLR
    exact E19B.Tree.all_node_of he10k44TRLRLRL (by decide +kernel) he10k44TRLRLRR
  unfold e10k44TRLRL
  exact E19B.Tree.all_node_of he10k44TRLRLL (by decide +kernel) he10k44TRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TRLRR : e10k44TRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TRLRRLLL : e10k44TRLRRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRRLLR : e10k44TRLRRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRRLL : e10k44TRLRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRRLL
    exact E19B.Tree.all_node_of he10k44TRLRRLLL (by decide +kernel) he10k44TRLRRLLR
  have he10k44TRLRRLRL : e10k44TRLRRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRRLRR : e10k44TRLRRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRRLR : e10k44TRLRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRRLR
    exact E19B.Tree.all_node_of he10k44TRLRRLRL (by decide +kernel) he10k44TRLRRLRR
  have he10k44TRLRRL : e10k44TRLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRRL
    exact E19B.Tree.all_node_of he10k44TRLRRLL (by decide +kernel) he10k44TRLRRLR
  have he10k44TRLRRRLL : e10k44TRLRRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRRRLR : e10k44TRLRRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRRRL : e10k44TRLRRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRRRL
    exact E19B.Tree.all_node_of he10k44TRLRRRLL (by decide +kernel) he10k44TRLRRRLR
  have he10k44TRLRRRR : e10k44TRLRRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRLRRR : e10k44TRLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLRRR
    exact E19B.Tree.all_node_of he10k44TRLRRRL (by decide +kernel) he10k44TRLRRRR
  unfold e10k44TRLRR
  exact E19B.Tree.all_node_of he10k44TRLRRL (by decide +kernel) he10k44TRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TRRLL : e10k44TRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TRRLLLLL : e10k44TRRLLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLLLLR : e10k44TRRLLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLLLL : e10k44TRRLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLLLL
    exact E19B.Tree.all_node_of he10k44TRRLLLLL (by decide +kernel) he10k44TRRLLLLR
  have he10k44TRRLLLRL : e10k44TRRLLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLLLRR : e10k44TRRLLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLLLR : e10k44TRRLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLLLR
    exact E19B.Tree.all_node_of he10k44TRRLLLRL (by decide +kernel) he10k44TRRLLLRR
  have he10k44TRRLLL : e10k44TRRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLLL
    exact E19B.Tree.all_node_of he10k44TRRLLLL (by decide +kernel) he10k44TRRLLLR
  have he10k44TRRLLRLL : e10k44TRRLLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLLRLR : e10k44TRRLLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLLRL : e10k44TRRLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLLRL
    exact E19B.Tree.all_node_of he10k44TRRLLRLL (by decide +kernel) he10k44TRRLLRLR
  have he10k44TRRLLRRL : e10k44TRRLLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLLRRR : e10k44TRRLLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLLRR : e10k44TRRLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLLRR
    exact E19B.Tree.all_node_of he10k44TRRLLRRL (by decide +kernel) he10k44TRRLLRRR
  have he10k44TRRLLR : e10k44TRRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLLR
    exact E19B.Tree.all_node_of he10k44TRRLLRL (by decide +kernel) he10k44TRRLLRR
  unfold e10k44TRRLL
  exact E19B.Tree.all_node_of he10k44TRRLLL (by decide +kernel) he10k44TRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TRRLR : e10k44TRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TRRLRLLL : e10k44TRRLRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLRLLR : e10k44TRRLRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLRLL : e10k44TRRLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLRLL
    exact E19B.Tree.all_node_of he10k44TRRLRLLL (by decide +kernel) he10k44TRRLRLLR
  have he10k44TRRLRLRL : e10k44TRRLRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLRLRR : e10k44TRRLRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLRLR : e10k44TRRLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLRLR
    exact E19B.Tree.all_node_of he10k44TRRLRLRL (by decide +kernel) he10k44TRRLRLRR
  have he10k44TRRLRL : e10k44TRRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLRL
    exact E19B.Tree.all_node_of he10k44TRRLRLL (by decide +kernel) he10k44TRRLRLR
  have he10k44TRRLRRLL : e10k44TRRLRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLRRLR : e10k44TRRLRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLRRL : e10k44TRRLRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLRRL
    exact E19B.Tree.all_node_of he10k44TRRLRRLL (by decide +kernel) he10k44TRRLRRLR
  have he10k44TRRLRRR : e10k44TRRLRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRLRR : e10k44TRRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRLRR
    exact E19B.Tree.all_node_of he10k44TRRLRRL (by decide +kernel) he10k44TRRLRRR
  unfold e10k44TRRLR
  exact E19B.Tree.all_node_of he10k44TRRLRL (by decide +kernel) he10k44TRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TRRRL : e10k44TRRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TRRRLLLL : e10k44TRRRLLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRLLLR : e10k44TRRRLLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRLLL : e10k44TRRRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRLLL
    exact E19B.Tree.all_node_of he10k44TRRRLLLL (by decide +kernel) he10k44TRRRLLLR
  have he10k44TRRRLLRL : e10k44TRRRLLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRLLRR : e10k44TRRRLLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRLLR : e10k44TRRRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRLLR
    exact E19B.Tree.all_node_of he10k44TRRRLLRL (by decide +kernel) he10k44TRRRLLRR
  have he10k44TRRRLL : e10k44TRRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRLL
    exact E19B.Tree.all_node_of he10k44TRRRLLL (by decide +kernel) he10k44TRRRLLR
  have he10k44TRRRLRLL : e10k44TRRRLRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRLRLR : e10k44TRRRLRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRLRL : e10k44TRRRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRLRL
    exact E19B.Tree.all_node_of he10k44TRRRLRLL (by decide +kernel) he10k44TRRRLRLR
  have he10k44TRRRLRR : e10k44TRRRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRLR : e10k44TRRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRLR
    exact E19B.Tree.all_node_of he10k44TRRRLRL (by decide +kernel) he10k44TRRRLRR
  unfold e10k44TRRRL
  exact E19B.Tree.all_node_of he10k44TRRRLL (by decide +kernel) he10k44TRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10k44TRRRR : e10k44TRRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TRRRRLLL : e10k44TRRRRLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRRLLR : e10k44TRRRRLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRRLL : e10k44TRRRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRRLL
    exact E19B.Tree.all_node_of he10k44TRRRRLLL (by decide +kernel) he10k44TRRRRLLR
  have he10k44TRRRRLRL : e10k44TRRRRLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRRLRR : e10k44TRRRRLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRRLR : e10k44TRRRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRRLR
    exact E19B.Tree.all_node_of he10k44TRRRRLRL (by decide +kernel) he10k44TRRRRLRR
  have he10k44TRRRRL : e10k44TRRRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRRL
    exact E19B.Tree.all_node_of he10k44TRRRRLL (by decide +kernel) he10k44TRRRRLR
  have he10k44TRRRRRLL : e10k44TRRRRRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRRRLR : e10k44TRRRRRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRRRL : e10k44TRRRRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRRRL
    exact E19B.Tree.all_node_of he10k44TRRRRRLL (by decide +kernel) he10k44TRRRRRLR
  have he10k44TRRRRRR : e10k44TRRRRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by decide +kernel
  have he10k44TRRRRR : e10k44TRRRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRRRR
    exact E19B.Tree.all_node_of he10k44TRRRRRL (by decide +kernel) he10k44TRRRRRR
  unfold e10k44TRRRR
  exact E19B.Tree.all_node_of he10k44TRRRRL (by decide +kernel) he10k44TRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e10k44T : e10k44T.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
  have he10k44TLLL : e10k44TLLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLL
    exact E19B.Tree.all_node_of he10k44TLLLL (by decide +kernel) he10k44TLLLR
  have he10k44TLLR : e10k44TLLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLLR
    exact E19B.Tree.all_node_of he10k44TLLRL (by decide +kernel) he10k44TLLRR
  have he10k44TLL : e10k44TLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLL
    exact E19B.Tree.all_node_of he10k44TLLL (by decide +kernel) he10k44TLLR
  have he10k44TLRL : e10k44TLRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRL
    exact E19B.Tree.all_node_of he10k44TLRLL (by decide +kernel) he10k44TLRLR
  have he10k44TLRR : e10k44TLRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLRR
    exact E19B.Tree.all_node_of he10k44TLRRL (by decide +kernel) he10k44TLRRR
  have he10k44TLR : e10k44TLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TLR
    exact E19B.Tree.all_node_of he10k44TLRL (by decide +kernel) he10k44TLRR
  have he10k44TL : e10k44TL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TL
    exact E19B.Tree.all_node_of he10k44TLL (by decide +kernel) he10k44TLR
  have he10k44TRLL : e10k44TRLL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLL
    exact E19B.Tree.all_node_of he10k44TRLLL (by decide +kernel) he10k44TRLLR
  have he10k44TRLR : e10k44TRLR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRLR
    exact E19B.Tree.all_node_of he10k44TRLRL (by decide +kernel) he10k44TRLRR
  have he10k44TRL : e10k44TRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRL
    exact E19B.Tree.all_node_of he10k44TRLL (by decide +kernel) he10k44TRLR
  have he10k44TRRL : e10k44TRRL.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRL
    exact E19B.Tree.all_node_of he10k44TRRLL (by decide +kernel) he10k44TRRLR
  have he10k44TRRR : e10k44TRRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRRR
    exact E19B.Tree.all_node_of he10k44TRRRL (by decide +kernel) he10k44TRRRR
  have he10k44TRR : e10k44TRR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TRR
    exact E19B.Tree.all_node_of he10k44TRRL (by decide +kernel) he10k44TRRR
  have he10k44TR : e10k44TR.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44TR
    exact E19B.Tree.all_node_of he10k44TRL (by decide +kernel) he10k44TRR
  have he10k44T : e10k44T.all (E19B.rowQ 10 4 4 4 e10k44T) = true := by
    unfold e10k44T
    exact E19B.Tree.all_node_of he10k44TL (by decide +kernel) he10k44TR
  exact he10k44T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e10k44start : E19B.startQ 10 4 e10k44T e10k44start = true := by
  decide +kernel


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro L hsize hlin _ _ _ _ hle6 hcase
  by_cases h6 : ∃ A0 ∈ L, A0.card = 6
  · obtain ⟨A0, hA0, hc⟩ := h6
    refine E19B.solve2 (n := 10) (K := 6) (L1 := 3) (H1 := 6) (M := 6)
      (by decide) (by decide) (by decide) e10k6T e10k6start chk_e10k6T chk_e10k6start
      L hsize hlin A0 hA0 hc (fun A hA _ _ => hle6 A hA) ?_
    by_cases h1 : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
    · obtain ⟨A1, hA1, hne1, h3⟩ := h1
      exact Or.inl ⟨A1, hA1, hne1, h3, hle6 A1 hA1⟩
    · push_neg at h1; exact Or.inr h1
  · push_neg at h6
    have hle5 : ∀ A ∈ L, A.card ≤ 5 := fun A hA => by have := hle6 A hA; have := h6 A hA; omega
    by_cases h5 : ∃ A0 ∈ L, A0.card = 5
    · obtain ⟨A0, hA0, hc⟩ := h5
      refine E19B.solve2 (n := 10) (K := 5) (L1 := 3) (H1 := 5) (M := 5)
        (by decide) (by decide) (by decide) e10k5T e10k5start chk_e10k5T chk_e10k5start
        L hsize hlin A0 hA0 hc (fun A hA _ _ => hle5 A hA) ?_
      by_cases h1 : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
      · obtain ⟨A1, hA1, hne1, h3⟩ := h1
        exact Or.inl ⟨A1, hA1, hne1, h3, hle5 A1 hA1⟩
      · push_neg at h1; exact Or.inr h1
    · push_neg at h5
      rcases hcase with ⟨hle4, h2⟩ | ⟨b, hb, hb5⟩
      · obtain ⟨A0, hA0f, A1, hA1f, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.filter fun b => b.card = 4).card)
        obtain ⟨hA0, hc0⟩ := Finset.mem_filter.mp hA0f
        obtain ⟨hA1, hc1⟩ := Finset.mem_filter.mp hA1f
        refine E19B.solve2 (n := 10) (K := 4) (L1 := 4) (H1 := 4) (M := 4)
          (by decide) (by decide) (by decide) e10k44T e10k44start chk_e10k44T chk_e10k44start
          L hsize hlin A0 hA0 hc0 (fun A hA _ _ => hle4 A hA) ?_
        exact Or.inl ⟨A1, hA1, hne.symm, by omega, by omega⟩
      · exfalso; have := hle5 b hb; have := h5 b hb; omega
