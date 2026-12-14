import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1


/-!
Step H2 of reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1: a complete linear space on 10 points
with all lines of size at most 3 has a proper colouring of its intersecting lines with 10 colours.

Proof by an exhaustive Braun-tree certificate verified by the Lean kernel (`decide +kernel`),
reusing the catalog/colouring machinery (`E19Catalog`, `E19Mask`, `E19Cert`, `E19B`) from the merged
proof proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, PR #1617) and accepted
steps of Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.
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

private abbrev e10N := E19B.Tree.node

private abbrev e10Z := E19B.Tree.leaf

private abbrev e10U := E19B.unpack 10 11

set_option maxRecDepth 100000 in
private def e10TLLLLLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x10cc6e84ca4e6ca62a860244802112ac8460370ca1786352140b8441ba4993288553131da10d4806928932b0862c0532845863275410b660e421a8b39059c03a5c8d91406b001b0cea862413e40b857641320a5403e81424510931092222680c4149) e10Z)
 (e10U 0x1959d51988c590950c0c844d14804259d08540e03a0b0ec8620a500d0379632510470a44bc3120829be520dd60d90482068b10a6ec8240f18385738614207c01a4323a9009b230c5d5a09040d9b052ad0e42806c68257568310426fa11c329ba0093a7065a1cd45009d602b8454120c24c82c06201c1a8) (e10N e10Z
 (e10U 0x60674512564445323210130948265031ce82c6414848506310a0a247010a1a01602b) e10Z))
 (e10U 0x31428bba9a821b11b0b3a1229a090083caa1b09027f229e550d84093f912eb0c86420a18705798234104d43242bb1a09025218a15d8d0409290c2b0e8c64209205258746320149028cc23b19082480ca611d8c805240630c86ea4209e01a8643752014f00ce2150490e02504a00e187) (e10N (e10N e10Z
 (e10U 0x7463654364535225401321100768534210c662333ac1a09062509994d26040b1a833905810a414c42a082960418d006a) e10Z)
 (e10U 0xa0a8ea4a6c82a6c864c842642012ace486213b50c9745360129d884bcb290a184e8219d650984c2720948d2a6e205380495768143209ba076056045102b40a8130320260c9) e10Z))
 (e10U 0x10cee70a86ce8a462e8248cc40a2a462010eca846024b60587654203125b01cbab2118092d4165d59080c496a06d2a9064205589869548210329e48bcb2a188110422615d90c840aa0d0cb308462050c646598421302863142bb218810d418619d14c840958990ce8a62404ac4a86745310219c24c3b2a11881031161d95084c0818872c8ea64204ac2c964753120256154b23a98810ce0a65d5908c408184b2eac8426040c239654732102aa0e4b2a3989015506a5951cc408a08330ea8c46204cc1587546213026609c3b2a19080fe0361d950c4807f01784541283809810c386) (e10N (e10N (e10N e10Z
 (e10U 0x514735662053246534642123010976453201ba082bca329900dd0215925d4c806e808a8cf2a640374025465398201bec0ce416042901b10a81603401c0a9) e10Z)
 (e10U 0x1c5d14d991415d85188cc950840c41da10d4842430930e8ca642121c385487623108d01a2a34390983f10c9da150c80577862ea904c6211582c8756342108aa14aba143188456071e14d908422a8338854122414c42c06800e128) (e10N e10Z
 (e10U 0xec8aa8826ac46684240218252121450c12c08c190520a81881600c) e10Z))
 (e10U 0x19559d4910d948c090d948c41044151c0e08598641328a6e40c2ce11297618320564c88bca1930a835222a125c4d481ac8c92a6f04820d54343649701255e618ca9c0310a32e0a5158a04dc17a02da0521113408610a2c086128) (e10N (e10N e10Z
 (e10U 0xc8a8ec8aa84c4a20462642060f248c26a199092786403251c6241ba429b100e631a1d60858d032e0958154128418c4282981881303208a) e10Z)
 (e10U 0x2abb1ab92b21bb19109a08120084b1923a80d3b432518c9c14693a15264c80ea343106694372150ae44932c118b8257011594e51c40ab88524ce830a613bc0e5421687039ee06e814243101b408899031068109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLLLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xe8ecac4ca28caa40682064648210a8e642c176503685732140b9a41b2c3918a05d110d90e1c9442f3068caf04682142425867532410b3003e095049109320b0188150320c9) e10Z)
 (e10U 0x1481e1d515c8d9590d9050c48c481d90e0854229c24a8ed042070aa1165872104385301cc3b20811c5260655d8c500a16a0ab2ce682050b4896389740126bc0c9b4c3820935e0559625c410a2882790581062a085160430c2128) (e10N e10Z
 (e10U 0x3b22bb2b2a109182009909842a1b8b1067905a1d914c483400270c6852a21a0c0e876435120cf805e114248518320a2244609502c04a08b) e10Z))
 (e10U 0x750484735742165360542316320112097642153042c834bb209a8127b4165d95080c553206d0ae64280b50a27483651205902c3ac2311882c015215d18c0495e8a2ed064a802a044c758326140406253b4298a101d2119a1cc514094008b0cea680427bc438537264014001642a39b0902af0aa195d04c813404d0eac286047742586574302155a11c291bb2082a30721d518c8055102b0ea42c86093c0e87643521049c03e11424c109380981122a7) (e10N (e10N e10Z
 (e10U 0xcecc80c62846a8aa862640240cb086e42195449876543210ca821cba32990865308e1d158c843128278854122414c42c0831a04287008a) e10Z)
 (e10U 0x1dd59584c950951850c104884c02595d0c842a32430ae4682c151503687532140a5441b249b928853f151da14c90429488a8c4702ea151016687542310a7a03e096046105320a4148310320e9) e10Z))
 (e10U 0x1086850a8ea8640c8c6250ecaa4262010ec862a406a20686741250336b02bc32a101899780e5d50d84810921530c8a2064835037963254014004644ba0928197021596610c8410b8e0ad306428082c629647523103c81a33a4298091c90c65d5904c80d084d0aec286046b0256857430212d411c3a9b21081f807259d148c04b502b0ec86a4207d80e9765432102c603e2160450d028849092247) (e10N (e10N (e10N e10Z
 (e10U 0x6432405251465633024621130892543061bfe41c2bb2109860210dd48e18503040358452122444d0222831903801a06a) e10Z)
 (e10U 0x857647272435267643051453201109657123409529143b2a19083ce40da1149cc0652112cb0824e6102446564871230936193a19432883d0072150dd8481b703506a8ce4031081958346172087e0b41a2b9300b090561d950c841ad826ca682f040f100e8345276018dc06c2bb1a1083a402da15cc90418c00f8250528450c8290520c21e8) e10Z)
 (e10U 0x5474736554342261374622315010075432816078905324293881b5882515a0409cddcc0730ea46028f0d8194571062378482a2c9b93083c1151d24e08581de0a50ec8a4620f001594576213065c09ab4392180b2e0360e585c1097d017a0521122448c190430c2168) (e10N (e10N e10Z
 (e10U 0x19918d5d90d540c8c0510848419e54850c33608d0f24a28079b045789215043cd821b29cba10866e0e21d950c8432100fc04c10a414a824884990511220aa) e10Z)
 (e10U 0x1d4d91d4d8958d094500d08840421d90c94428e20af0ac642814c483758632140a5e219b2c392085aa0d15da0c90425904ac6e502a8166416786541320b3003e05484c106340a8188150320e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLLLL : E19B.Tree :=
  e10N e10TLLLLLLL (e10U 0x19605951d1588540d91e14d8884cc50801d961084c065c44ecb08420632e219453762101808c4b22c10980ba44a59160840c5d22328c64ea202b50c85743261013a8342ba1930089d415a610c944065188d30a84260314c269854210318a60a4192bb080a723164d1c58804a90cb268e2c042548564957312019229324ab98810c9145d610c98404f08ceb0864c022784542683751017c1633a4291880b60999d2148c045b04bc04910a2c0580162a6) e10TLLLLLLR

set_option maxRecDepth 100000 in
private def e10TLLLLLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x423292329ba9b21908192a0108843b2a19085c921a1d950c842c090b2e86ca24160483659843120b943142bb219085c418655cd90482de0870a6e8c2416f023754398210b940e4aa1bb0905c40661591cc842de02b2a8c6e4216f00d837654210b0603f0124449092889821468150189) e10Z)
 (e10U 0xce2aee8a4ca08aec2866486424200f2c684a21040868765432107f041c349a2900c1012659d508c05fc0870e8ca642103c3894765230181e1a43b2a189038d0ca59d504c09c68630cae486210742c9756342017b414c2bb192083da09a1d950c841c38470ca4e8620d281c9763542016920cc339a920834905a1d914c841a40278854122414c42c0829a0208) (e10N e10Z
 (e10U 0x3ab00b2b1231a029990a1086114848911302a8248701140c80e00b) e10Z))
 (e10U 0x1d6159d0d59d0490d9499014808cc441950e085c15d4250ea8c6420aba118732154604ef01cc32a10982b96065cc8559013920af2462ca809c88964983521056a342344992882b5191da60c85415b8c50eca864208fc618764352102ec24bc32192881bf1165d90c8540ba0870e8c6a4206fc297846325102ec12bca31892817408e1d0d94840f9832f068c4a207cc1598436215052409e4160418a82145810c267) (e10N (e10N e10Z
 (e10U 0x32b292a191a23190a029900884ac21b090627129d5218c483138658151128448c8288941c00c80e04a) e10Z)
 (e10U 0x765743547527054661431220310784312650a22433caa09301cd8215da0d50842898b0e906c4a2142054764825130a34154399328a04e806a1d0d9440a698330c64e2a81350168536714029dc0ae21444851238086206580c2129) e10Z))
 (e10U 0x651567756346452331452632420101085463720136904cab2399009b4445e50d89440dd128f0a8c64026e491893426510374464c229b1009b9225d258c9440dc0c8c930642a06dc6285764320136c30ca41932881b01325610d8804d7092e870c4a206c03475486320135c18e09504a0e02500d00e1a7) (e10N (e10N (e10N e10Z
 (e10U 0x2ba29bab1b1081a8a30992120084b4299200d691159e14c8502da086ec92a462153434965843102a6c18c3ab11a085ee0961d8d50842990390eca862417181a976543102b1c0ccc32a11885df055e195048c2d20270eca4862135c0d875624130b7005e094849111302a82507010c189) e10Z)
 (e10U 0x5677654565236752410344133201078543126079701cb42192884995125d14860c239a0ab2e870204c78895632874106d00e42994b8a03c706951ce6040a17032d286e4a20bd4157943821505fa09ba2994300c310360d14641ca130178850924304941a03084c168) e10Z)
 (e10U 0xc108ecaea6c86ec28aa86624424010a864e2c0e320a64851720363304b22b900c1b6d80e61d4c4091c5b0328ea24c06e29055493627107022a2a498943038611a10e594481c48710ce6a8420de0197863524106fc0ac1cb8a82132d02d8de4415097a00f885811229091124460c2188) (e10N (e10N e10Z
 (e10U 0x6065306524633525041321140768453210ca8233b242990866b0999d160c8432c82d8850930414d0290829a04187006a) e10Z)
 (e10U 0x1d95c8d95d1548d84d10c0808442258d0540ac010b30c8642a144883769345102b0024bb421892851210e195c90c42cb0590ca4e86216501c876543210b2406e215048905310b020c680620e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLLLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xaecaa6ea4c26c480a86482042612ce864a216d90696732540198082b4a429900d8e28596520c8065f0a2ead24860378425675394210bc20ae21424c101b8094130260640c9) e10Z)
 (e10U 0x18a159d9c09594dd0c8c54d00845021d94c5009b9c0b0ace6208516e039643752108e28c4a3ac0091c554465d949040e1821312ea602850f4834685731028b20cab4a409813040555261c40ca17027a051118308911a03081c128) (e10N e10Z
 (e10U 0x74757036226535411023410653489210cf20d3aa1cc100e7906661914408f3a826f08c2a0659d40b857632410cf403e094849111310a0a60611422a0580ab) e10Z))
 (e10U 0x8e6a2c046b0c8eaa068ec2468244212e86ca420b84988753612405964943aa311882c12465cd458901659152e8a4c620b0489974231650456434ba9a13082222161d950c8410b10728ec64a20b84648576321405963142bb219082c118651cc98541158952ae86c42088849937152640596234a3929b082c111619d148c410b087086ec42a08ac3285476321044418c18b92b202cb09a109cd58416084b2c8e4a620858238132765405960d4121bb2882c10665189cd4410b027084c6ea208580b82436571042c03e05604510a340a8218347) (e10N (e10N e10Z
 (e10U 0x21a3232b2a1190a09811281882ca418b1065929164a05810f1d1438250530412e02604c0a81500e04a) e10Z)
 (e10U 0xace482ea2c8c864aa26480026412e648c02b58909937240615ac282bcaa10b1850221965d08580eaf10aad26e840353858678425130a2025605484830638098150320260c9) e10Z))
 (e10U 0x8a4ac0282ae8c08ac6c8a46660244210a84ec2068b91895248036145a89492a04318a2d431611c984c117150b2508062c8b4a129504861345a462a43b118822e1c14a60104d9168c24b21082c68b4522108765434581c64148490e004c0a816147) (e10N (e10N (e10N e10Z
 (e10U 0x2b23a1ab18a8219182312890832493a809e21144d861c14930e863905810a412c8290520c40d00e04a) e10Z)
 (e10U 0x6ed04eccae64886aa4820a80264210eca8642129d0687654321081e82c33a9a09040f40de1590c8425390cf0ac8642103c8568573412081e41b2c3a19084a7119961d0c8420788aeb0c6824103c4356784321094e132b3c2190840f0955da0d048207846ca870e4212b81976548312091409bab21c10848a0361d950c8424380f905810a414c42a0580d0208) e10Z)
 (e10U 0x151e0141c95950d98c8914c4084c4215d90c841f5e052ea8c6402fab015867432106e101cc3b2118837040da4c921c05f4918b2e870240ce88a6947318206744342c9a1380be811594e51c805f405306ec4a820f9c0e8432765017cc06cbb2a19082fb02e1d5908c417d80f604490c340a4228488c41a8) (e10N (e10N e10Z
 (e10U 0x5012755467356324312231400978143052cac21bcaa30990603059e5950c8430f80f80d1128448c82c0851885103206a) e10Z)
 (e10U 0x45032675413661234143220510793641520aa2433cab19200d37215ce5905482d908ceb2c648034e445754836120af8153b2c1a100d6f0a5d9520c842da8330eca486216700e876543210b3606e09444c109340a420668068129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLLLR : E19B.Tree :=
  e10N e10TLLLLLRL (e10U 0x7366403516735426154430237610252109435286012368649a12c03091b42a4c9505d808320d284c26e0a2890592416307514481a49ac130811b250e50a140588d922924c62ea02888639251470620c4294a09b02b8a220d0e61485808d8c469304a20c46c614293615701442312498b2838a2114ca45501d883086a8730e42046838532984106232189a94a40b01190a8c861501d87804664a930c204641c3125847061e00a8992a43b00f003884150e1d86f80f1242504b40a81902e6) e10TLLLLLRR

set_option maxRecDepth 100000 in
private def e10TLLLLL : E19B.Tree :=
  e10N e10TLLLLLL (e10U 0x457684861773584534663225471203210106543872100d30c2a3b40109868846194c9d04033c18d06a4e28019e0a8754361020ad049932a0c380668199610c5c081ec0aac90620e40f6039458326100ca924b2c2100986448655920480c31a2324e6830c0181069674325010b682cb239902883b40d2614c858032984d30a84206190c15946810230c648949ba0b40060219a5d0c94041d90ad28e640a216c835498362100c4342a4c30109861186124c9c540300950d286a204170494397602510a421a41c93a880600b1a124d40482e05268f2c0a42148257654932100be0caa43b099005e03a1d94d08401b01af0ac682400d80b54876132009e03e81503102a064425) e10TLLLLLR

set_option maxRecDepth 100000 in
private def e10TLLLLRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x383381b2a1b229a9122a00990883c22b190853f21a1d950c8427f906eb0c864216a8467586341209fe21bab42190855309a195d0c842a90470a692c40372019865473210b3e09e416042905310a820a580d0109) e10Z)
 (e10U 0xca7080ea68ae84c04c86a062442212ce842a61025069647315027a482c2bb2081938f40da55d084c20b944f0ca82064e2c8365937421082c2c3242b9081c0d145d6105880dfd092e8d04a2610282a8653741207020d431aba08133b06619cd49041c482d0a6ec2804c741584675102371c09c3b29a10832102dda14c90419e00f8452121442e0260460c8208) (e10N e10Z
 (e10U 0x185d9158c14d150c8c08844258d5c90433c82ccf08a62419dc13876435210cf005e054249118340a8218609303104a06b) e10Z))
 (e10U 0x54654743654711256022635412330107543286105470633922c081aa28265cd21440950a22d250862a0a80a26587321404a2312bcc1890216c185960dc8500ec8a4af230460896c5175932814030c2533c89418224b125da484114d1e0872a6e24c80a7c267628540312fc11ba9940b201f40599c96100c4b30272a6430c80a4c0e7625480312ca05e0560460a22504c10a227) (e10N (e10N e10Z
 (e10U 0x3ab239a30a9932a218081189042c9a1300e3f1161d90d48431f0872c906e4038ec29875642310c2c11cba1c3100e34065e15188c4316027885412440cc0ac0861a0450680ca) e10Z)
 (e10U 0xe6ca80eea0a86886ca422644210e8c4a26141702947265103a0b80bcc219288504311e50d8600a6690aa92c6304133446543987210a061c52124448c42c08a144288160c9) e10Z))
 (e10U 0x10e2070b0ee48c280a46a0c8624ca864210eca8642055a068765432012ad02c3b2a181095680e59d50c840ab20d2cea86402559059675430212ac81b4c2a1908156219a6150c804ab10ad30a86042558837895432102ac233c4aa1900956115e2550c084ab0870eca86420580388765432102b41a43b2a189015a0ca1d950c408ad062f0ca684205682c7865341202b4153c329a08115a0a61d950c840aa04d0eca86402550258765430212a811cc31aa10815a072618d50480ad03530c6a8204568199764532102a80b4bb2299009540565d914c084aa026f2c86a4205500e7964352012a806bcb21a81095402e1d950c840a900f8452130340a8190406) (e10N (e10N (e10N e10Z
 (e10U 0x141154d959cc90d950590088c4425d8c950069f20b2e6c4a0833a5037963254019d242bc9b12820d3e20d9660d040aa38c2ed0a6804377443675834201bba12e416041303320a41502a0640e9) e10Z)
 (e10U 0xa2c8ca0cc6ce0a82a864406826420c8730a421190384638925018c81a39b449028c640c8dda60085632062ceb248207240295439028719161322984c10bc8b065d94a450c24802d88541062c0851a042886108) (e10N e10Z
 (e10U 0x2a1b0180a1a8922910870122461052a09121864148490c20c80e00d) e10Z))
 (e10U 0x11d99d5d5cd5904c0d14980c85084165ca0c185b81248f2470c02dc04c5439762105dc1c41b4b9028afe0c8d1e600859b10628c724ea02bf82c5749081266c4149b3c8842933909990c26085595033905110a2a0851c042886128) (e10N (e10N e10Z
 (e10U 0xc02ac46cc8a426a86244628010aec6820593861795261340cd00b44928b218668039e558d08430000f80d1128448c8284941885103208a) e10Z)
 (e10U 0x753763455465722336402120110874362510a3a4a3ca9b0821580249e14c499027e90d08ec6a4215dc68957316240af4254a12bb09850506a1d4d9040abe833248ae2c6139816847361502a320ae054448918340a821860846129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLLRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x155851d90d88d4189150c088c4421cc90541acf20af0684a2c16788a328547610bd826218a943b05cf038d0495e01ae781ac4862e10b2dc0b26413075896e03e0540c490c38094128310a20e9) e10Z)
 (e10U 0x6567467254756313432053241021097536210486c88c3a91b00a458425610c9d84231918c90e246a1178627438612508c2192433a9081c370c5219cd4409cc8530c8e206a5150235873614025d00aab40b982143804e19cc514822d01ba052112414d020c608b0168) (e10N e10Z
 (e10U 0x64345636420505322314110765398102cfc0ce4148491033808a2145410a3808602b) e10Z))
 (e10U 0x4d0a2708ec0c2a8e6c4a468e08624212cea82640b6d069675413025b682bcb2a18902be229e5950c4095f112ed28a6240af84a76945310257c24c2a3b190821e0e121d948c4143868ca90e426085c3265487210342e18c3b2a19081da0b2195d0c481408550cae86204a042958764132054e132c3b209812a709619d14c840ed0390ac8e6240a041a8564731025020cabc2309902a70595e1184c095382b0eca864209d40e8765432014ea06e11484c101b40a81882c7) (e10N (e10N e10Z
 (e10U 0x15d495984cd14188c108850c421a4c495032d88d0ce86a24189843854736210c2014c3ab1a09065808e1d4d90483088278250530430d02a085190428680aa) e10Z)
 (e10U 0x15d4515d4990c410d9505888c042558c9c50294a15246cae2092fd09395627014aaa44b2c11838a5281159d20854c2ab04c8ce24b06139c0e51248670396e06e814243101b408a184340620e9) e10Z))
 (e10U 0x4213ab999302b2a08b9c2a0919230804bab2190820a41a5d590c8050520af2a8c624087c9279546310243e48bac31a10821e1a215d90c840ed0c8eb0c840628686275864201343430bb41a2890219129da0d144090c8930eca86420744468765432013a222c31ba28901790aa18dd14408bc8530eac864205e0268756432012f012c29a3b09020106a14d1d8409008330ea8c64207b4168754632013da0ae11504a101b8098118287) (e10N (e10N (e10N e10Z
 (e10U 0x7545664556243234120231010693541720c2243324ab9180e171459520dc4830a0559051122424c8290819c01a01a06a) e10Z)
 (e10U 0x3233a9a213b3289829a1299090803ca9b10a041024a25518840e4f9230ec82a460f58837486352109543442bb210984a8189d60498d024f8950e8c6a24125c2a8746351027f414c3a311a8840909a1d94c90060504b2eca86420eac238543761206ee0d43a9b2100bf60661d0d89441e902d0ce6a48032901596745321088c09c3b192a0835c02e1d8c91441f780f8154128418c428298188248) e10Z)
 (e10U 0x564516527434665335421321201008534217607b303323a98c0135b815195c4c209adc072ca80e264dfd096945703126fe48aa49b89303cf14914e45d881e785886ed0a204f001994386105261009a4c18b28130803660d085d818100fc0491182448a188450c2168) (e10N (e10N e10Z
 (e10U 0x155194d18d410588590c0c8841a10dd440b1d1238254128412e0260460c40d00e02a) e10Z)
 (e10U 0x64141223473652605351402310958432610b64a24a41ab0095345065c98d1406aaa0ad2a9064035c891796325041b564193cb1a280cee115d5a10c482b88466e8432ac15e00e8574631209ec03e056042904b1098148340a4129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLLRL : E19B.Tree :=
  e10N e10TLLLLRLL (e10U 0x30b9a1ba30a2bb2a01993b1aa290110883b42190a80e5909da4850c1472c82e46a902c03820a2734518601c1032a14388318df80e6190c85407230530e42860a391819643827101c68a4a18c29030e244651d4861807120d206c4a30e385036948372101c654249c092830e228525c960580711141264c2b0e384837298154061c03093c8c22830e0145524421cd86f88790520a41881901a246) e10TLLLLRLR

set_option maxRecDepth 100000 in
private def e10TLLLLRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x507661576245132544142323010947521630bb2832cbb10a185cd21952589c4c2a6094cb284e20742449564817320b9e076116044502b20b01502a0260a9) e10Z)
 (e10U 0x8a480c6ca22c86ac8480a206644212ae10462d0b51159432806185a4529a3c3010c270e11ce60188616068708f2024d0ac31745608912858161ac8343894270720d4425d8a1581d8454109288911a042892108) (e10N e10Z
 (e10U 0x26643652453334050122110645973210d0218e81424510932092214701062c08a02b) e10Z))
 (e10U 0x2ba283b9aa192bb322a310819811088432a139882c483195cd200495fc12f0c642a08a8a059673210543f281acb1b9020abd249a5509c4c166914ed3046802b30648549723104c61a322c390982a40c995260c408e40630cae428606f8268957124034b612ab3c108219bf08e1591c84c0e782d12a6e28045f41556817204346809cb2a1b9081c703a6150dc8054981acb068e0429b80b78654321030803e2150484c2250608b0287) (e10N (e10N e10Z
 (e10U 0xaa4aea4cac86c828046204621128c640a390083648517230c662542bb210985fb10e108dd854326835a05211440cc4244889c02a01a08a) e10Z)
 (e10U 0x30abab8a3a9ab232012009991084abb2109852b40da50dd48067d922b2ce480632c083459327610a60263b4219280d2f1150da5d404a97062ce9064a0333025876543210a4c03e416042904b08a815031034109) e10Z))
 (e10U 0x68763545654603724276325143121006853172043e104cc23891829ef486614dc4810f7222d2a6e42807b4928943261503ba4523cc193009d0191965cc8500dd0c4b12e62408600618592361403b2253448939821bf1261a48c5500e008ccf02406a85b843963712540320133c2b0812197f08e1909c54c0e382d0ea8c40627101397520643132805e05504a0e021842870227) (e10N (e10N (e10N e10Z
 (e10U 0x32b2a099b2132a0a181a91083ca1832945fb6049225841cefd8c5a05410926086188450a21480e04a) e10Z)
 (e10U 0x39c23b1aa1929a1338812902328884baa11b0840441a5d508d8064ca0b0eac862410d10378654321078641b241ba9084a31619611c48c23e0a4ad082e6412644a8634751209180d43a1b2900bc1065e10d89441e202cf0a6c4802ef01586574321084a09c3b29a10835802d9e14c90422d80fa052111418c4260620c21c8) e10Z)
 (e10U 0x433a9a38328b3ab19218a8a1900903b29c10a03ae849d9520c805c74232c9064a20eb52495742360175882b4c2a1180bab305a5509cc05d51132ca50e260e841a74936520161c0cbca140b1839c0595e0d890417302b8450930304a816026046148) (e10N (e10N e10Z
 (e10U 0x1084aea8c6c8804aa064642220d0a864e2193085648572310c2e28b22c1b9086160a5950e1c843340338454122424c82c0819901a01c08a) e10Z)
 (e10U 0xe048ecaac46c86426aa482628012ea462c815fd06596427130b36453caa1b08156b2255a4dc9042cd0a8ea490c6035741c678425310b14076114848502b8098148340260c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLLRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x158dd4a109940d0595050c808c424dd948106d1206d2870a20544891487652130bba41bb4219280d4b115d920c94067a84aec4708a0375815876543210b9e03e09504a104b8098118310340e9) e10Z)
 (e10U 0x1951589504dd9450d4098c4c810841a150c9c061dc0b30a846e030ed0569854320190060b21cc290847f0e1950a60c42338390a86ec2411d01a85437620176e0cbc29b1200c27056614c990061381b9051128320a414823046128) (e10N e10Z
 (e10U 0x4b3c22a982189aa1010990843b2a190868d03a1d950c8434601b2eac86241a300b857641320d1803e214149112308a1250701302a06408b) e10Z))
 (e10U 0x99415e0d95d09cd950c4850c98402159c8500d9440ad0ea42086c060396754210364688cc2b900a1b1c40de5949040d88912f2d042806c1c8575396421064e1c33c2a18812fe065966104c097582b8454128380921243081c128) (e10N (e10N e10Z
 (e10U 0x591904d4895d89100d48044c25a1508c432808ced0a468038f045874951320ca01333ac91a00e2f096190dc94071f02b9050928412e022486160418d00aa) e10Z)
 (e10U 0x2a8303aaa2321b12892190118884aa41b100d064a25908dc056b3a12b30864c21418c4692430751ace43214b1838ad2811491a4dc14694054c4e290a613880e2617458039c406e09444c101b20a11422c068109) e10Z))
 (e10U 0xc615d90d9d0d4095d88d09850944041d8d4a104134414ec6a508029a2096497325104d43232cc2190824118996610c805208c30b286e4209104a85943720148824bac1a1308251119d60d098052888aca90e462078c326548723013c618b2941a38825c09994a0d1c052e04b2a64ec8209881a9532764014c40ce4160428a8218541061e7) (e10N (e10N (e10N e10Z
 (e10U 0x5465547536423162304130210934685021c5688ac2493009e2d2854a50dc583160958150930412e02504c0a81900e06a) e10Z)
 (e10U 0x19d5891d4c55898d108550cc804259d50c48262214ceb0864212e02c6574832109700e609484c104b40a81901900e069) e10Z)
 (e10U 0x1d8dd95150dd0985498c150c4880421d4c49811c7a0b2ce4602a8fdd037943652107b44c2cb0b811a3b4245e14c58811b9112ad0e46820fec647638524107781a423b29009b130c5e1184d409b984ad0ea62084ef8238472651036000ca3c0b0291b990561d8c94501e58178854120c18e0250430a41a8) (e10N (e10N e10Z
 (e10U 0xca248ca0c8c86a686a40624218250530430d02a06404c0a81600a) e10Z)
 (e10U 0x132675437436142653450202110795312640a824344b1892825b8215d60d90842df0b0eb26c028563852759316240a8c2543213a89853e06a1d0d9440ab38330c84e2a613c416857361402ad00ae054448918320a0a1870046129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLLRR : E19B.Tree :=
  e10N e10TLLLLRRL (e10U 0x2c3a1a3b02b1bac12ba32990a13180908429b90b0214681655cc98500a3214d286ea0424d0988934705122684a3cb292188113231e58c945007711512c64a2082a08979362154015043449b10a820ee215e4c90419452906a930e642051470659832140260313ac498902130186124dc5408978a8ed2a428602c44696852140323622bb491882a10f10d90e5d448097870ecb04826046c2a86592410316214c314980a290f08e1951cc8408e0390eca286402880e97561340214406c2b8b20190eb02e545d8108c7580f504910938092222346) e10TLLLLRRR

set_option maxRecDepth 100000 in
private def e10TLLLLR : E19B.Tree :=
  e10N e10TLLLLRL (e10U 0x465874374627165402430537582116210308547263100f09442a391b08078492151c8418c3c2450a8e4206c1e12185410736210e8542a08399308742615040dd8843a0d0a8206e4c21d055874263100f0642c3a11b0807831161d08418c3c184b0e84206c1e0c158140736210e452c0a0399308722560500dd884390cb02806e4c21c858765432100b4382a43931880491a1521c8d840248c8a90e420c61246254872103609230c2b9b210807216215cd89040390a90ae6c20841c8528573610240e428aa40839b107a12952041cc983d092a90206ec41e8465481037260f422ac1bb21080720e160dd8904039068b06ec20841c8325837610240e418a28c039b107a0a914601cc983d0528a3006ec41e8264518037260f412bb19428a0086069d8ca1441043032ec6502a802181676328150410c0ae815041901b20525) e10TLLLLRR

set_option maxRecDepth 100000 in
private def e10TLLLL : E19B.Tree :=
  e10N e10TLLLLL (e10U 0xac6712aeeca86410c8a2862ea46ce250824010c6420e8a0be0586321047505f01c2ba3190802d54215d0d884016a910cea642080914185476321005a9842a39b10802d4a2195cc8410122430c64ea2080911186325710404884ac3a3190802934161d0d884014990d0e842a6008cc468742135004661343a99082019305611d8c84014960b08e6c4200a4a8684721530046523423909a8023289a15cc84100c942d042e8a6008c946821743500464934193a882019245a0851d4c011918d0428e6a008c8a68325710403244c3990832a01d2161cc8415900e906a508e6c200b0545284731600582931c2ba0810251454a10dd84016098a5086e2c00b04a63854710204a24c2ba0831902111615d040d8810886a490e6c200b0345248731600581931ac3a0810250c54920dd84016058a4906e2c00b02a63584710204a14c2a388319021096151c40d88108470a20e8c640841585107436204209c28823b1902103614411cd8810817c04c10c20c604) e10TLLLLR

set_option maxRecDepth 100000 in
private def e10TLLLRLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x652676254376120537354240110796321540a22433ac9930a051e129d6509840edc09308cea46216d4348542763109da0e42a13b09853b06a1d0d9440ab70330ac4e286152c16865217430b18076054848914310a820a70046129) e10Z)
 (e10U 0x151d9149d58d0945904cc88418c0421d0d94842099310e86c4a20d18949743621057bc48cb9a13280b462321cd098541ef11508ec64a20d206484763215080e314a3391882c0718651cc994059109906e48c2a0fbc4a8437625106441a4993b2082bef0c6090dd9441cc0398258114424d02a08480e1a8) (e10N e10Z
 (e10U 0x4655763125435462011320864721530cec13641414910a320a22147010a2187002b) e10Z))
 (e10U 0xaec80aa6c8ec86064aeac2846044220b308642e0a44c26874321054a060aca1c1388290251a0d1c805529923306408e2a94c8579042316551841aa4c1b9082901a18e1d00855298c327004e82a94c4970924136551821c29b9308228f0a60d1c85814c784b0864ec20a63c1983527160451e0ae03504a0c42881901c1c7) (e10N (e10N e10Z
 (e10U 0x1d144d8d1995450c0548c840819e48d50431c8992f0a628058d845694752130c68193ca8b1218624059e5950c8430980f8252130414c42a090984520320aa) e10Z)
 (e10U 0x3164073521326464555412231009756214309c0833caa131884f0231a5095c04e79912c8b06e205384297586243109be076416043102b20a4144320260a9) e10Z))
 (e10U 0x8a86c8a0e4ec8a68e0ca22e446c4602210ec64a8205650c86432715029685423190ba814b419e1194c084a8160f0ac46820570a478635241025a4a3c21b10a80d624a1d0d8841498922f0c624a805348678631250429842c39b1082a14820dd21940c84a80e0eb0c486205706876835421025a2c3a41b09280d614a11cd84814988a2ed062a4805344a76831520429824c1bb100aa14810e10dd9408499071068ec0a424c8348657243102a21643b12a1880c80721cc994500638350e64ca2082ec1983726154018e0b41b930a820bb0560c9d841507b8270ec42a8604f00e8762154031aa06c3138a02992202e099c4114c9100f8851122444e0242406) (e10N (e10N (e10N e10Z
 (e10U 0x475162316743554632652143100654387210bee0ce416042905310a81603400e029) e10Z)
 (e10U 0xd00ece0a6c6c88a624a84a80264212ea8c64211110697546320188882bca2b1908444219e5158c8062210aa92ec64211104654976320188822a2bcb190844409915e58c8062204acea9262412281a6754931029140cc3b2a190847f03a1d950c8063f81b905810a406c42a0580d0188) (e10N e10Z
 (e10U 0x4886a6c2806a8a26044218250524460c0aa0941c04c08c1282600c) e10Z))
 (e10U 0x196015c594d49509d11884d0484c0219cc495019fc0cf0c846a02c02059745610236c288cc3211a88366416258c5c901b6114f2a84c602dac8967945321069c28c339a289036a069e18d50841b10338458118340a112826046128) (e10N (e10N e10Z
 (e10U 0xe684628ac6cac8406a44820212d0842a6199c46796452130c4e21bb24128986670aa2519448c3138478150924460c42a0921c04901a08a) e10Z)
 (e10U 0x39a130a2aa1830911aa083290983cb210a9857a21a1a509440ebd092ea70c82413fc389358614029fe1a421b9328857b0b21d8950c42780392ea6c82054bc19857361420a5e0b6215048905310b020a68046109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLRLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x15895d181591518854c4108c8c425e18940c6f4284d2a684e0337085459631720bbc2370130428922306414428816069) e10Z)
 (e10U 0xb380a02a31a139a8b319290190a04c38a0192c454465e04108d622a1312e8206a5114a279801425388a4543ca00a99445191e2410548e228a99052124308a11821c00e0c8) (e10N e10Z
 (e10U 0x55661453235463202340110976831204d0c30e214448512302a2250681440a81602b) e10Z))
 (e10U 0x2a1aa40b32a13839a9ba312898901082c1a3b1082d3261a151c8c414a924d0a8e4602a549167352841052a45339a94200a95225a0d491c40f290cd06a48e02794855387426105a63232c3a1908295189961d0c8054a8c2c704ae8207944a6382574013ca24b1b92a4082951198dc9520054a88aca90e6420794326548732013ca18b2141ab8829509990a0d5c054a84ac4870ea20a541a62438750152a0cd811442901b40a8218287) (e10N (e10N e10Z
 (e10U 0xac8e6ca8a6428a826642040ed08a462194c46869452301c4a22bb24a918862509a592148c072984b8254128414e026084928418d008a) e10Z)
 (e10U 0x1d5d811d9951c94d04914c480c41e11948c42a390ae92ac46034d445754936120a7e1542b49a0814ff0a5d58e50482a9834eca92640354819876543210a9806e21444c103340a4206680680e9) e10Z))
 (e10U 0x1209d5d18d189d5d198d4c944c84040214dc90581052450864ea2c073512587432601432623439920a817a309a1d4c4810c0982d046e82a07549268457130239648bc118ab2021c219e0481914cd9906a9046ec208384c8572163043d824b0c1a13a819711a15d90c840c7086a8506ec2086c2c7548261033dc14b11c20ba81dc09a159d0c840d18470a62ec8047c01983647251032409e815042905310828e0267) (e10N (e10N (e10N e10Z
 (e10U 0x5647536654061541432032210862175403c1a88a9c923b0860b13091661804f020638254128412e02504a0c40d00e06a) e10Z)
 (e10U 0x41ba3b1a93b2292b218902a18908042a3b11884ad4161d950c841ee206b08ec462128c8578654321068e41aa43391884a3115da114c841a3886ecb28642129c2a76594320181e14baa43190844408dd5924c84253834eac92640303c1974568321088809c3b2a19084770361d950c84234017845213040cd02a0640681c8) e10Z)
 (e10U 0xaf0ecaacc8860ac24ae86842642010a8c426e0e120398573401279cc0ca4290389bcb415d24c60981e68948a7302e40f303445328761076c0e3a91c48b03c7069cd526040979832a8e722c04bc41583549106265c09aba194300af4035d4e0641898a01784521222a091150430c2188) (e10N (e10N e10Z
 (e10U 0xea8a8acec6684028a64620420ead06284196c26587642301cc612c33aa189063b08dd95208c433082cb2e8c460396815876453120c6809c3b21a90863f0361d950c8430280f8850921450d0288851824c0e010a) e10Z)
 (e10U 0xa4eca2c68c846a468c60248a020caf08426133a03947628130b5e854a2b409184c840da560d08068d94312e8a426162883659483210adc28e8148450c2260640c40b01a0c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLRLL : E19B.Tree :=
  e10N e10TLLLRLLL (e10U 0x3399abc339929922192ba0308b2920880422b990b00d688a09cd441906ac072a86e4c20359149725316041aa82bcb21a9080d3321a60d0085466182f086ca4203409889436125017a494c21930a80ba229e494d84105791330a8420c62cc839486351201a0343a4b18a900bd191d208d94405d0990526ac0282bc4975824160316622c31b92a080b80b24d1c98540540552c6e42a802c4268432765101500e49b13a8a00b806a0d89c51405882d2ec42a8602740e87143650213606c8b9a302909b02e1d9500c845800f8450928340a1062346) e10TLLLRLLR

set_option maxRecDepth 100000 in
private def e10TLLLRLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1519d510c9d9498104c84c0d484255e1084c2e8a44ad26508217404c469731802b9e22e09444c0e0230520a418816069) e10Z)
 (e10U 0x80d24ae86ce668b0c8a04604242210c6ae42810851286754321070688c32b8992040140da14c9d04210918d0ae68240e0c8968753142080242b2c39a1084171859e14c490204886ecb026841024255382674108440e1a943b0a042206a1d950c841c4032cf0a84620e30155867421307da09c2bb121883ed035d960904c1c6017c04911840ca225068144208) (e10N e10Z
 (e10U 0x57641525633234060243110975284310cfe0e605424a114310a2260701242480e02b) e10Z))
 (e10U 0x55744255036747016531346203211209754261305828543ab21018ab640de0d1894415f128f0a642c80820868576324104343232c3990a02181895a1c9040d3e0c30ae6c4820b005467845310257828c33a10a981d21199e0c550094008ad0ea680429d843764825301400163b241a8902a30aa191d44c812304d0eac268045c02568574302153c11c31a3a9082bf0721d1588c055682b0ea84c620a6c0e8765432102e403e095049109380981122a7) (e10N (e10N e10Z
 (e10U 0xca8caca6ca868648642402020f28a4c2619208a893450261c6041c2cb2109864410d90e1c944323069a05410c40cc2244889a03401a08a) e10Z)
 (e10U 0x15c9959d00d8950914d0c844c0421d4d1880672a0b28ec6a0433a103697435102a3a60bc2b1a010d1620dda10d48065f88aca92e6205418316748352019c012e41424a104b20a41503102c0e9) e10Z))
 (e10U 0x15d115995115884c9145d8cc8840c4021914c9c40eac0d0c8a64e02756059642573103a4854b212b9809d2425e5194c840ed160eb08c64206845275846320134228bac21b1081ad129d610d8804d68932b0864c20764469584326013b222caa3b11881c10ca551d88c04e08630a8e6c4206242a85473620131214e21444c0e0248418381e7) (e10N (e10N (e10N e10Z
 (e10U 0x287265374635402415543132010875463210a7e42c3b29a0905aa20e19d50c842d508b0ae86c2414fc43865743210aa612c2b39a09055308e150dd8842e40330ca8e624179813856437210bcc06e416042905310a820c580d0129) e10Z)
 (e10U 0x159d505d5898d048d90d410c84840255d8850c24ba0d2cae82064c2d036957314209324334aba081934620d5259c84c1a38a4cb28e4206c5c5165874203186c21b3ac9a08149d0a5e1194c481f08350ec6a840323c195648713208de0b33a429018c4004e1d94d084217817885811140ac42c0580981a8) e10Z)
 (e10U 0x2142a1c2b3aa31399b229190080884ba29b09039142a5d14d8805c92132eca84620c4103795463120722493caa31900b92245e55890c4188106cf284a620e544c56843710270624bb24a91883950d19521cc409c18630ec8a4620e041686754321062209bc2312988381039a15cd084188817905810c40ac22a0540c41c8) (e10N (e10N e10Z
 (e10U 0x201b3b2b298312228190918881c2a390b066c249160c9d84336099905810a414c22a0540c40c80e04a) e10Z)
 (e10U 0xcecaae846a86ca26846480042210e6482ca164906945631702b1882ac3213881d9e2255e08c5902d008d0e864ca215b00e835726401a1406e21414911238094128308260c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLRLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xc9d9515890d8105d4c114c84841a514e0806f2112e92a704037904965498320198818e11484c0d02a0620580d00e069) e10Z)
 (e10U 0x86ae8eaace82c64ac2406264048210ca48e2071c9095842736108f24a2c21b90b0478249d0e1458821f86890aec6024d803154381672076416242b9b0094300a5d920414ca2584aa8e106c250e0158542713606ea09a3409ba81429035a148dc501e40178851122444d020c608b0188) (e10N e10Z
 (e10U 0x10c84882ea2ca20866042460f0a6c8241a301a876354210cfe0ce094448518304a8250701282604604b) e10Z))
 (e10U 0xce206ca4c86cea44a68a248628020a8e07042cc1a0994537106260e894a3192838b06429d260414c9828c8b26f04820c103463587102460618c2a481893afa0a5158a04dc18102da052111340829182c086108) (e10N (e10N e10Z
 (e10U 0x15514d588d9508c588c01084422490c59432510cf268a20c588c83659183204c6e28ca3a900b1e2d10e5521c480f2486380d4124424e02448a1303201a0aa) e10Z)
 (e10U 0x1521591914d9d18d4c4048c8804109d9460c2b340c90cea426156203926384501ac488cc3aa10984cd40da5160c8428b922a9306e42155068659842310a3230e4160430c4288510a41a01a0e9) e10Z))
 (e10U 0x3ab31bb2c3a33aa08212919921810884a31ab88124e42624d1c94412a928f2a8c620458c917943265104a8463c2a1b081253225d2594c841290e0c930462a0944628576432014a030c249b928824c151964dd00491a8a2ea92c64028ec3175483620148014e2150490e02480d00e187) (e10N (e10N (e10N e10Z
 (e10U 0x5546315640345533642120210874536102c46c0a2cb93009e281858c25c5492ff863a05211241294228641442900e06a) e10Z)
 (e10U 0x185cc15d9894dc5590cd04881041e190540ca5f114e906c402b2f45185961240397822c324a99084ba0e255218480e5a86306e4ac0832e41a857604231960076414849101b808a212520c40e9) e10Z)
 (e10U 0xeecaaec860ca84ac64268864242012ca642e80fa9069654237016e482ba41b29083f216214dd90841f8870ea70c4820e503485476321073418ba9c130a03ec0aa191c94c0588852ca9024e60fb4267648235015d212c3a132988301065e1098d4417802b8454122424c82c046086188) (e10N (e10N e10Z
 (e10U 0x29aa3301ab08b2909a10120983cb29892061d20dda54c49030e0878152130418d02a0829901303204a) e10Z)
 (e10U 0xa8ee6a842ca8c68ca22060426410eca842616eb02954327601b2180a433a909856380e5a15c84c2b1a06f2a9064215a091659843210ad030d1128448d02908a1841901a0c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLRLR : E19B.Tree :=
  e10N e10TLLLRLRL (e10U 0xc8e84b12a68f0ea6c884cc60a42642020a86ec50024f20587654321018d01c2a1bb10812b4625916048c0902250c8ae46024351185643720122284c21b2938091b4161d950c8404ca06b08e6c4204aca8694851230240513423a918090d285618d1c80488912906ac4e0246c8578645321013241b2c3a189011e189961d0c8045d0c2ad08e62404785256847320117428b2c2193808ec115da10d484074886a690ce4023d4296548723101c0119aa3439008f5065591e08c407002790521243801a01c306) e10TLLLRLRR

set_option maxRecDepth 100000 in
private def e10TLLLRL : E19B.Tree :=
  e10N e10TLLLRLL (e10U 0xc8eb0ac28e82aecec4a46c8a86064260420eca9064201f6187654823100fb0a3b2a4109807d849d9520840c3e4230eca86204152098765413020a902c3b2a081905480e59610c8403ea512cb0846201f5249658421300fa914b2c2108187c4865d914c4082a2132ec8a2604151059764510320a881b4c2a190807d321a61508c403e988d30a842601f4c26985421030f860bca329881054225e51944c082a10af28ca2064150836497531020a824b24ba8981054115925d440c82a0868cf2a6204150294679513020a812a33ca881905408e19d64c4082a0330ceb22604150158675910320a809e81503203801c3c5) e10TLLLRLR

set_option maxRecDepth 100000 in
private def e10TLLLRRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x874736357562026435432120110679425130b8e254bc21a881577125a5d4c8106da086ec92a462171c34794853012aee18cb2b91a00db40961d8d50842ba038f06c8a2415d01a986543102af60cc3b2a1188543055e559084c28c0272eca486214600d785624130a8605e21444c103302a2250681441a9) e10Z)
 (e10U 0x398b134321a8a132a1ab9218081084b3aa099038d41a1d950c805cfa0b2e8ca6042c5d0369745132071a433c3229900b9f215e5158c0858b906cf2a862410584a76854302182a21bb2ca19084080b195e108c058b84acea9264210201c56748230162e0ac3b2a1908406039da150c8417780f8854122412c42c0680641c8) (e10N e10Z
 (e10U 0x84c82806c4c6264aa6804212cb0628059f025974385102cf00ce114148918302b0228681502181c04b) e10Z))
 (e10U 0x10cac90c4ecea8a682860a6c460442210ae8462c0ab24287654321053d20c38992a3029e80e6149850c0f6223306284ca07b1058956241303d850c49a0b1281ec225d64c99041558992ea84c2609b0497952416304d822cc32118a829910dd4590ca41558650e8ca6420a403178264351039e12cb9b0a12826c08e1c9194c40e7832f262c48a09b01387132654052006f0114428b02146810c247) (e10N (e10N e10Z
 (e10U 0x15d14d94d9d590c908c44800422490c59430d10cf22a460c990083867432051c2a21b21cc29086340e1d5260480f1906380d2124444c4248891c02a01a0aa) e10Z)
 (e10U 0x3b9ba3289b112a22b1a019100883cab20981513215e4d188146891070d28a62053f8498675412309e821c324a988150b0a6195d048c26a846ec8b0642143c1c876543210a1206e41444a10338088a14580c8109) e10Z))
 (e10U 0xcec8a0e8ac4ceaa6c88626462440210c8e4206a64e2171502384632502acba1b108187321a5d0c8540b798512e84026a58cc178213605431044ac8921bb017621a25148184cb310aa702e84c06445264827103531a28b0c01b92a173125509e0c580c80650a92e042663c319327160542f814e8148414d0206320381c7) (e10N (e10N (e10N e10Z
 (e10U 0x854174266355760324431221300784326510a7e464ba1ab0095df225e158c90427a10b0cea6248150843846735201a8c14c23b0a99054403a11d894c06f401b0ea8c62417640b865741320a7c03e09604450c340a4222490c8129) e10Z)
 (e10U 0x1011d5848d8d490541948cc18485025d508580df2a0b2ae6240c91d90378531206492a41c31baa10846a0e190e1c49419d864ea90c2406c1c317638254109281642338a811c430a5d920c14498004ac8f0240a71502387426510369e0cbb20c01a945a04e1d4c990423581b8854120c0cc42c04a0941a8) e10Z)
 (e10U 0xe2acec8a862c406c448a64a8260212ea840c26dd9059751320645f081bc2193288377231521d88c418b8e0c90e6a420d0c686438721506dc193c2329081aea0c61d18d4409908528ed0206a4d80237853614026180abb28c182130604e19cc95041ba81ba052112414d02306088c188) (e10N (e10N e10Z
 (e10U 0x1556424641322352354103010694132750cd6433ca291830e4720dc920c59433404d8258114424c4284909602a01a06a) e10Z)
 (e10U 0x2ba12b9a302a19a30919300a9084abc2109858c489261d8c40ac5982e92a6500362845763298510b120e609444c0c8290520a418816089) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLRRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x3b1b2b28a8a28311218091918a043aa193085e321655cd09842f188b0a6e4c2817982a935276140bcc0d43290ba185b903a1d90d4842d081b0ec64a2816480b876541320b2203e05444a112340a422861062109) e10Z)
 (e10U 0xacec0a8e60ca686c42a48804462210eca86420bb6039578413208c6914b3a2990844d40d661d0c40a31982d28ea4603134837495328018b822a3ac9c10845c0a9d8ca61442360390e864ca20f8c0e7834256017c606c3b2a190839702de15908c05cb80f8251130320a414829062188) (e10N e10Z
 (e10U 0x32bb339aa01082298a11908432a1b9086760396250dc8074401ac8712e043a200b876543210cfa03e114848911308b0224609502c06208b) e10Z))
 (e10U 0xd008f0e0648e2a86a4cca6422864020b0ec64820b260658763240159302c3b2a19081da80e5e18c904164a0d2f0c64802b25059675432103b481bcab1a1082c9229e558d080564912d30a84620768838596342105922542cb1a100ac9125e25508c40ed086ecb2864208a43276594320145218bb2ca19081bc08e1d950c8416b0350eca86402b58196985423105ac0b34c2a1180ad60561d950c840f48270cae684209a80b5987324104d403e11484c0d02a0620582c7) (e10N (e10N e10Z
 (e10U 0xe4c088ac0aa86c40642286420f2b028605934a1984163052c1841b1c28b92065012a4e118414afd887a050914424c4244889a03201a08a) e10Z)
 (e10U 0xcceaac8ca46ca286646248400210e846c2a14e90a94652710396484bcaa18b01533215961085cc2ab88d0e684ca2156c0e83672540199006e81414510a32092190308260c9) e10Z))
 (e10U 0x234b242a1b1aba39291b281211880883b42118a822490a1d950c840f9482f0264a8c07ca03964832510448924bab1a0901f248660c549900f920ad2870a420890987953614203e448c49a8b1201f22255a4c9d041118992ec86a2407c4497963415203e222cc32118a81e010e18e5c8501118650e8ca64207c4317846325103c012c49b0a1281f108e1d0d94840f00333062c48a07c4137813265403e206f0114428a82147010c287) (e10N (e10N (e10N e10Z
 (e10U 0x1595158990d1484cd080804c421d94c81070c086ec724a82183c2c965831402c2e12c3aa3099061a05a1d948d0430600f8450928444c0a88981c0450320aa) e10Z)
 (e10U 0x88e0cae8a2cc6a8a46c28206464210e86ca421268989743612507ba494b213818ac9a2461cd059481ee9190c480e26b268898510327647ba43423b19280c9a192519c8c1464d0c528ec6420af74618371456027ba2640a9839233dd126098105d4e4d08d262ea80c4f74329135704267ba18c9030a2b9c9a09a4085950de4d033504a10540ae02508a206208) e10Z)
 (e10U 0x3092c3b1aaa091b22b1920219088042bb209903bf81a15d9080c592c072ace82640efd0695674203164a81a4bb410983dc249e5950c48176106ed268a204f144986394510278a14c232c98903ba06a15d90c841db8178454128380981183102a148) (e10N (e10N e10Z
 (e10U 0x884c2ac80846ac8ac64640220d30a842619c0c2689215403ce060bc81a10b2e7120dc2484d15b38887424a111412c42c08920a5809808a) e10Z)
 (e10U 0x1590dd80994d9d150c90c8480441da4d50842bb8b10f26a04296d0519736542019fc1c3c2b209185080ca25194840ed60632eac486214182c895614032a9c153c3290a185a309a61588500eb984af064ca0832f01a8762154309b007641444850a320a221270106169) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLRRL : E19B.Tree :=
  e10N e10TLLLRRLL (e10U 0xce88ac30a86c2804f0e6c6a448a6420212c8e64a203fd249658421301f2914b2c210818f9486494d1d84077a190c86e2a4039d068643715021ce82b4ba192880ff311a615084c07c984d30a842063e4c12935476101de46341a38a900e7219a0d1c54087390acb28e42603d8526594721031ec28aa43993080e5119521cc98047288aac92e42603d8325649721031ec18a2bc193080e509915e0c98047284ba05410a32034016286) e10TLLLRRLR

set_option maxRecDepth 100000 in
private def e10TLLLRRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x23210233a231b180a901908992841b1203a8d8b419a5d50840eef982e4c90a6037841c657824310bbc07641414a102b20a415032026089) e10Z)
 (e10U 0xc4e28aa68ce4a68c20ac6628044210ae864c031160597542613087e854baa1b100ba84262550c9c061290acb30864211107067945320185e28cbb1a92084320561d8c950421381b88541243809213023046108) (e10N e10Z
 (e10U 0xe8cca6cc8a4a68020422460f0b2c40279d031965801423cea12e21444c103302a2250681442183804b) e10Z))
 (e10U 0x1d511d4d9d9d4d8495190408cc488401d94e0850160424cae904206b1a1186742305152d01cb2c192082c049255e10804d632432ce486a02a59057693215403ca232a3413980a940b211a4d4084ef854f0ac826409102665874320152012cac3a181099008dd18e54804ef83928c50e062a501a9854612304880b32c2399009900565611cc085480270ec86a420a2c0e87654321031003e11424c0c12a058092267) (e10N (e10N e10Z
 (e10U 0x194dd05854958d04c8c84101da54c90432808d2d0a468038f445854973102c8c18cb29b9200e0b0561950dc8432501d8258114424c82c084948418b00aa) e10Z)
 (e10U 0xae4cc8aa66e4a84c868642200212ace628414a906697542103a7060aa1cbb1084ff0e19520dc40a93852ca650e8034ec1c875624310a5807641444a102b20a4148310260c9) e10Z))
 (e10U 0x56876543052843647456317231220107865421304114143ab218901c680e54d209805002292ea702408775116498352103c8343acc190a01a11895e2484c10d80c2c9246ea207e04c67934510238624bb4a18a901f111a5e114c480b4886ca93042606943256498120335e18b39c8aa0116c0a619244148cb0846ec8704a207d01687546321032a09e8112430d02146810a227) (e10N (e10N (e10N e10Z
 (e10U 0x219228a329318a891a03190834a1c2809602244da1c05097020c3a050512412d0230640a81900e04a) e10Z)
 (e10U 0x5191c9194e0d0151885cd4c840841e11948c419d40b08eca4260ef20397465231077882ca432909833a40da6150c84208982d28ea42610f08384975231087822b21cc29084a70e195260c84242862ecb2864212482976549321091e0cc3b2a190836803659d50c481b40179051128320a41483102c1a8) e10Z)
 (e10U 0x24233ab220119238ab1291a818883ac190b203b281a1590c9c05d3c0b30a64c280ec90a96543720174e84c4b2192883ac215da50d4841d6092b2c508260ed81a8753642106f20cbb4940a183b605a55cd89041bc82b9051128320a218416046148) (e10N (e10N e10Z
 (e10U 0x2a1b2a0bac3b1218a018191084baa3190862a246590c95c432490b0aec864218a861846235710c9222c99323a886490a608d19d4432483380d1128448d02908a1841901c0ca) e10Z)
 (e10U 0x1d8995d90d419914c8c54c104841e195084c2cc40d2d0a8426166106476982130b5019611484c0d02a0610580a816069) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLRRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2151d1c8d948d900d44d508084421d950c842d4206f0ca8642153083768453210a9821ab249b9085e60a9d9214c842e8046a8c72e4217981a746583210ba009e11484c103340a81901a01a0e9) e10Z)
 (e10U 0x194990cdd588c6191d0148c91404421d8850c16423030ae8c42072011158764120390050aa490bb1848513190e09d44221058c8f04a206bc02945782160377212b2c3988213fe08d18ca15c4221038a8e50c206ee4194672815035e00aab41b80a13fe04d950421c8e1481b8251120c60b02146810c1a8) (e10N e10Z
 (e10U 0x4208ae8acc8a6604246218450522460c0ac08a1a0540941282600c) e10Z))
 (e10U 0x6185104675643256145324233201086432715068b0532ba1c0812f0825d15840e09a24072a90c6420d0d3095647310267888b4c210a98342311a51441cc9a090aad08e4602d00157935621405e409c3b211a882f2036250c985417d0178254128304a41303084c168) (e10N (e10N e10Z
 (e10U 0x6544573206634522314031210956734120c72153cac218816600a5e1518c8431c038cea7082419681a865471320c200b4bb292188626039e5950c8072081b8150924460c42a0921c0488860ea) e10Z)
 (e10U 0xecaecc8a86a6c40248a4626420112ac864035a4a18764512309b041ba41b290854d16219d0d48068c09308ce64a033e825852376410a1e0e42ba0b19056603a1d9094c065d81b0a8ec62415880b8576413209e203e094848514310b022262064149) e10Z))
 (e10U 0x1109d0d5e05d89cc5898d5100c94440254dc905813da452a6e4280c9ed218321076544f281bc321a90827c321e190c94053e188d0e8642a08e0c268743120547060c3990b28227e2261cc8559013f10d0e420ca866f4838372165044da24c1b90ab2026d11a09c41950cb2087064e2ca089dc298327156404ee13432b82190a5908e0c85d9411390330642eac809c81686547321040a09e815041502b20860e0267) (e10N (e10N (e10N e10Z
 (e10U 0x5746637514543533042122010912756304c609094ab9b00a60c2851619c804f188a3a052112412c4228610d01900e06a) e10Z)
 (e10U 0x161d8d9dd950d54c408c49090042558c9c502662152a64ce209341096943712509b04932c118b824d31151ce4958426b058ac8250e613380e65214780396206e814243101b408a190310620e9) e10Z)
 (e10U 0x339bb2b1b923182a0a1312128188843aa19300b198165950a04c1f72152c8a70204c910969854320180e60bb1cc12083e10d15d0a58c4201038ac870e240f1c1a6843752016c80ccba9b1200b63055e14c99005cb81b9052124308a815023046148) (e10N (e10N e10Z
 (e10U 0x888e24aec4c626a64c22a46018250524460c0aa0941c04c00e00a) e10Z)
 (e10U 0x152746527334516203432501610896312540b84433a49b290859f161d24d80856a18a2eb260c4296b849863275401a000e4b9a3289058906a188dd44126d83306c4e0a8350016857316420b52076116046102b20a2206540c4129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLLRRR : E19B.Tree :=
  e10N e10TLLLRRRL (e10U 0x1d155011e15c8d051898dc40d584c804821d94c5080a740cf0ca6480249e0587635204127f01cc229318812e4325d8d14048612132eca84620459057954630122a048c4b22909813120d5e18d0840a18d10b2c842604b06257864310219a30b43a12988139131da09504c09c8950eca8642034449968451230242233c32a11880c311659d1484c07d086ec90a64205283886475312028a18c3ab1a0901210a9e158d08047d0532eac84260448237854632102920e43aa318901350661d5188c409802af0ca864204800e7865432101f206c3b2298900a602e5d9504c808680f9051128380891483a6) e10TLLLRRRR

set_option maxRecDepth 100000 in
private def e10TLLLRR : E19B.Tree :=
  e10N e10TLLLRRL (e10U 0xec7206af0ae86c708a8286cc4a244200ed06842a02764267821340513b20a2b1c138809c851cd06148184dc226e8a430c026e0643062518712d01cc32190a809d60a258850c144eb032cb064e202712494381520613690ca3928c3009b41a40c99461c4b206d2870e4202709849718250613648a49a940b009b22825188561c4b106a9306e4202706837981250613630b9c92c0b009b128d2498561c4b08784540a81881901a286) e10TLLLRRR

set_option maxRecDepth 100000 in
private def e10TLLLR : E19B.Tree :=
  e10N e10TLLLRL (e10U 0x548376157476458514343273622516210008653742100890c4329b9208044851a0d5c410822424d06ae20481121186742513008705433a1288184382619d0854c021c0d0ce842a0610e05964835210084944b24192880424925d8c945001ea152ec64a2080f50997632154007a834bb190a8203d415a610c414821184d3086204a108c179362405107a453c9b1200a83d225e4d8811441e90cf26c4082a0f4855498632100823842c9b882103914a164dc40901c8a2b072e84200e4385839724100721a4c2a3189003606a61518c4081b03330a8c26400d81698546130206c0ae8150320260463a5) e10TLLLRR

set_option maxRecDepth 100000 in
private def e10TLLL : E19B.Tree :=
  e10N e10TLLLL (e10U 0xa86a6e30c8086ae3248c70c40ae90a6ec4204210eca864200560687654320102b02c3b2a181081580e15d18c8400a2a10ae86c42005148867532410024a2433a990a001250a19d4c8410092830a8ec64200513085473621002894432b99208012492195cc8500092450cae64208049218632754100248a43193a8a001244a18c9d4410092230c64ae8200490c8632571400248543192b8820124261d950c84007a0d0eca8640203d0587654302101e81ac3a3190801434161d0d88400a190d0ea64820048c468753214002461343a99082012305611d8c8400a160b08e6c420050a868573241002452342b990a0012289a15cc841009142d064ea820048946832751400244934193a882012245a0c95d04009118d064ae2800488a68325710402444bc32a190800f219e1950c8040790af0ca8604203c833286754100242a19433a8a0012148ca19d4410090a2650cae8200484c3286571400242519432b882012125961d0c8400788ccb0e8640203c4565874302101e2199343aa080120d0c9a1d45000906464d0ea208048313268574100241619342b8a00120a8c9a15c41009052caf08642003c2665784320101e12b2bc2181080f08d950e1c8400782cca870e40203c1565438702101e09b2a1bc10800f039950de08040781aca86f004203c0b87654321001c03f0130430843) e10TLLLR

set_option maxRecDepth 100000 in
private def e10TLLRLLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x653725066537461352304242110975321640aea4342b9930a057512a50c9d94428f8390a64ec2814e81a864275103a280cc9a938b2053a05a5189c540e8a02b064a2ec816480e854317602b2606e054848914310a824860846129) e10Z)
 (e10U 0x3bab282133ba9a319c229018910884baa18b103ea41a5d90c9405e8a0b2ace62084ec103785462130724493caa31081b42245a15c4c10973906ed084a260ff04a768431520802233a1c329084120e21d0d94841f68350ec6a8402ef41985764321073409c3ab1a10831202de158c90418080f8458111428d02a0460c21c8) (e10N e10Z
 (e10U 0x46044375642313505231210485910623cea12e05604510a302b02305810c2608602b) e10Z))
 (e10U 0x80747370554367422654321653120106875410324cd01cc3aa081926d40da55208c4142928b2e904206a049179643150247042b2cc21180a851915e61084c1408c4ed2682a408e0469657342104c6164bab2099025509a559d04c08dd04ab30e860428fc239563742014c60e4b2a389901ba05a55d184c092a82ab128e60248fc1387654321045c03e09504a0e026045092227) (e10N (e10N e10Z
 (e10U 0x1d50dd9941cd8c48d5090048415a610c4831c8c4ed12682058e461654398210c700e4b22c1900e12055d950e08430901dc048914424a824884990581060aa) e10Z)
 (e10U 0x5271654526546347143100231206745821309e3094a3c29081cf1485a610c944278188d286a50033bc857495328109de23609444c0c8290510a21a0160a9) e10Z))
 (e10U 0xb024ba9c19302b2a089432a39919208043b29a10812e81a1d94d08049740b0eca8642033e0397563421025c834bab1a10092e4165d590c84067a06f2a8c624056c927954631022b648bcb2a190810420dd618d0840ad0d10aec8642055c648576431202863142bb218811431861d90d4840960950ec86a4024b0498765432102562343b2a190092b1161d950c840670872e8c6a4204b02a97463520125814cbab2190812b09a5d590c8049584b2eac86420338238743652102b00d43a1b29009580661d518c840aa82d0ea8c64025541587546321028209c3aa1b10810002e1d94d08407f80f8454128380981183c6) (e10N (e10N (e10N e10Z
 (e10U 0xa84ce8a0e6aa6c2428c86464020f0c860a2550c85786430152a5c41bb4a9a0905f0129da54d040ad1892ed08602a578c43756830412b5c12bab4208194bc08e1591c0c86fa82b0eac864216780d874653120bca05e035048909310b020c68070149) e10Z)
 (e10U 0x3a29a830b22192ba328090099109843aa10b1845741a5158c9c0631a0b0aec82064ecd0368547210390648bb4212898478129da10854c23188cea904c2612042a8643751207da0d41bab2100c05066190dc5481d282d06cea48031081584765321075209c3b29a1083a702e1d94c90421f00f8450528448e0260460c21c8) (e10N e10Z
 (e10U 0x194d510dd10c480c8840426190d48434780fc04a111418a2250891c04a1142486202c) e10Z))
 (e10U 0x343b32a0a2b1ba12a991199208800431a13828b54429a10dc8055aa1230cea64820bb064658732140670312b3c11882338185a1cc950057b098ad064e082d5c4a8637524105ec1a329c3900a3570c61cc995041998399058109412c22a05400e148) (e10N (e10N e10Z
 (e10U 0x6ca708eca86a8c4a8244622010ec8642a199cc2876435210c5260ca1bb12886670d250dd94483148638452122444c22c0891502c00e08a) e10Z)
 (e10U 0xce6ca490c86a80ae64684242021128ea62055dca1786452130ae641bac993208554132520d9440a818932ce6a4803328459457623109f412bb1942a08576071cd1618482ba0352e6ac84214040d856743120ad405e81444610330894222680c4149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRLLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x75664157365430521321401320956427310bc8864ba1ab0095a0425e590854c25c90c6c8b0e4217841c678425310ba8076054849102b8098150320260a9) e10Z)
 (e10U 0x1dd1558c595cd51880858c41088c41a10dc944229128d086e42a1140925687342108aa343ac31920842a191961cc8501d40c4ad0e642090bc6157823641088a2632941ba084250b1948e1d0421d8398254128414e02604480e128) (e10N e10Z
 (e10U 0x64636156324330412051420875364210d080ce41444850a308a8214609603400e02b) e10Z))
 (e10U 0x38ab142bb233aa1b118892821a108183c32a11882b8819e19508c050d40b0cae86240a0603968542310570834b42a1180a1a416559d0c48140a06f2ca68402b208979564312054e41c34a9a100ac812616590c481538868ed304620b1c3475496310242e18bb2ca19082580965d914c8416b0390eca86420b40198765432105760b43b2a1908282056195d0c480eb8270eca684209a40d8765432104a403e11484c0d02a062054287) (e10N (e10N e10Z
 (e10U 0x19500d08dcd991490944c844019e50854c30288d0f2482a0789845679142053cac21bc21b0a9060805a1d9508c431080f8850930414c0a90921a0510320aa) e10Z)
 (e10U 0x774652743614553632304220110795624130aa2453cb2298814be225e4d140986a8106ed28a46035204575863214099421b2a43918854d0d2195cc5082a504b0eca8642132c0d8567431209c005e81424450c34088a0c680d0129) e10Z))
 (e10U 0xce6caeae26a8e4ca468862c40824200f0c86a24086e0a6874510323df01cac231081a0e44661d5080c4f620712c64a8028048c79641250334442b2cc11a00a1a1915e60c85010c8c4cf2682a40658468647523103941a2b44a18811ce0c61d5904c80c384d2ace268046b4255987430212d011c339aa1081c8071da1148c04c882b2ec86a4207140e87654321031403e09504a0e025049092247) (e10N (e10N (e10N e10Z
 (e10U 0x20bb3b2b2bb01a228191910882429b90b0609249160c9d84304899905810a414c42a0520c40c80e04a) e10Z)
 (e10U 0x1d1d8e1159c850dd548d80c4908401e5490d8425490d12a468c032a48579654302190841c339aa1084aa1621cd950842518710e8ca4260d0c329746521037ea18c3a3128983f50aa5d189440da18530e8c64a20ffc269746235017fe12c3b2a190843908e1d0994c423c0352e84ac6031e01987645321066809cbb21a900b3402e1d890d4424980f9051121428c8282861c0228) e10Z)
 (e10U 0x713367425433603242615265141006485271036f904c2bb180a13ca80e61d50840de4b0328ae40c26cc50545937261078a2a3ac9c10a03bd149948e51c41d0838e70b28204bec193457806126ba0ac22b3881935004d5a1c8d0057181ba05211226085190430c2168) (e10N (e10N e10Z
 (e10U 0xace88ec6aca42688064620420caf0486218d42c856724130c1e1542b390a1864609a5d4990c431f8392ce42a8619500e698514302c7c06c33aa1810e4902e19d500c871900f8251121460d029089188488c210a) e10Z)
 (e10U 0x145042763657431632032421510784312650af44344b1892825ad215d64d908069a8b10926c02a5668527493062519f8254391b28a04e006a1d0d9440a958330a64e2c813e416857361402b560ae216044506310a2206580c2129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRLLL : E19B.Tree :=
  e10N e10TLLRLLLL (e10U 0xdd9194c9d4d85900cc1504995d0084482190c85d406940c8502c6e0a34a052418360751a501c2a3b18900d14c1cca118054522430c68e42a02911286352714018885438b1202989440d61d0d8840689906f04c820a290c16853724101884a342193a880a4231e1850940c4a10a650eca208310612476380511482509423b01a89410d099e0d404520684290ce60a250256472815301280b23138c1a809403a1d950c8404980fc04a114288510322a6) e10TLLRLLLR

set_option maxRecDepth 100000 in
private def e10TLLRLLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2a20b21b92ca439b090109990803caa193085ca21a1d50c9842c410b0eca8642161883859436210b94254aba1b10858812659d508c42c3086ea92c642172832854763210b1018c32b9218858608e10c9d9442c30272846cea216180b824365710b0c03e05444a112320a225070038189) e10Z)
 (e10U 0x8526e8e6b06a8844c28caa60042210ca8642e107f028765432107fb80a343a90983e880e6195c84c1f4206b30864e2107cc46985431207fa60c4a3a91883e82159255c8c41f408ac8730e42107c387549813207fa18b3aca19083e80a615d24c841f40330eca864210780e87654321072006b4c2a189039002dd52604c81c800f4849112310b0228510a4208) (e10N e10Z
 (e10U 0xa82c86e0c8aac8466240420ce7082a419f834853714620ce8166214448911308b0214681420c80e04b) e10Z))
 (e10U 0x3133ba98b32392aa39b2192821188084231b8902ab6445e14d88500f6924d0a6e2408ab4918735261404e245341a8b9022b2225e10c85940fd10cf0c8402a664c8364873251057a323ac3190a0275189961cc8410ff8c308e64c2a0a804a6584271034e424ba4118b282ad119da0c80550b9086e870c42a0730326438721054c818ba1409b2829709a191c4814cc184708c4e02a6908138326071544c005e05504a102b8094038287) (e10N (e10N e10Z
 (e10U 0x3ba9912a131a29a1328a188083aca1b10864312a15258c807218638258114424d02a0849303200e04a) e10Z)
 (e10U 0x614512474365325362751432010974635120a3e854ba1ab0814ed425d610d8842820988b0e6c2413c04a654872310a3a1a609604450c320b01502880e0a9) e10Z))
 (e10U 0x541465437431525675341672302201078654120339b40c3b0829219c680e5d608c500e62452e65082a072d124593762103942c2b4a410981bb14996520480cc48a2e9264ca027244c8593162042d424b3ca09a9019f11a1a50540c8b4886a8506ec027202c75492610333a14ab9ca0b101c7099e1590c840ce046ea252c8065d0197854632102ca09e1130428e020a58114227) (e10N (e10N (e10N e10Z
 (e10U 0x766543854315762402435021310794652310b544344a2b1180daa2161d950c842e7106e92ca462154c46849562301aa622c33aa19085db10e195d0c8429a8472ca8e64034d413874653210bda03e8148449053408a212640e0129) e10Z)
 (e10U 0xa43a9b29321b38289aa11a1010884b2a3909834b44a5195c480e2f2230eac86420be10378542360193842abc213098499129961085cc20088cea902c64126c2a6843751208c20d41b23a900b0a066190dc9441ed82d06cea48031b81567854321089409c3b29a10835702e159cc90418000fa050518418c4248680c21c8) e10Z)
 (e10U 0x8a8c868ae4cec6aca4468640202210a84e62c0e2d12582437610716462a4399300b3619115e08c1859b0c4cb0e64208d64615483276106fa26324183892b7f1251600c5d899088c8a70e42c0df4324638702156fe18aa0409b39321099508e1c419c2033a05410a4149420a68106188) (e10N (e10N e10Z
 (e10U 0x15481d94dd8d950450c8c904019e10c54831308ced2864a0393445764831520c5e13432c99200dfc09619149cc42ff01d8154124428c22c0849a0418700aa) e10Z)
 (e10U 0x8dd9118995084dd8d514c484001e14c85902ce90d12c842a074b885869451032af6294b4210a9858f11a191d4c842cd0710ea6c824165c1a976354102a660ce05484c106340a0a28640460e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRLLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x463571566565240312013221340675843120bdc50c3a1ab100d8d22619cd094065e08b286ec4a0378025823576140be00d423a8b1905b603a1d518c842c581b0aec482616800b876541320b1803e094149118380942224a0c4129) e10Z)
 (e10U 0xace80470880cae6c4a826604a2420ed0a86420f0a0395864321068281acbc21890478289a6150c84216906cb264e8211dc4c6497381028de24ab4a18c014421161164c9c421e04d2e864ca20ed80e9734265018ca06c3b2a190835e02de19508c421380f82511303809412829062188) (e10N e10Z
 (e10U 0xccce8c4a466284a6a428200c8af06403a2819876543210d0209e1140c8918304b0228681502504a04b) e10Z))
 (e10U 0x647734542405216546332532601108763251405e10534c192a00ae9231965d0c841778e0b12e64280ba8628647523105dc1a4ba431009aeb0c655c990c41728398854122380941242480e0e8) (e10N (e10N e10Z
 (e10U 0x2b2938b229a21ab218081910842a493009e5248562509840f291838250530412c8290540a81900e04a) e10Z)
 (e10U 0x329a8a122bab2b1a1910218090843a99230850d81a18d451c0a75c0ab2f08426152ca275983140299022e11484c0e0248460a418816089) e10Z))
 (e10U 0x21d595d1499d5158c500cc918c088441da15084c123484cf08a240691a4187021436547b01cba940982238445e5608c5011c144eb264c8209144c67943510247c24bb49a0a9023e11a61d50c8411d086ca90e62409103256478130248818ba940a31823409a591cd448116846ae430c8068d01969437150245a09f0114428b02146810a1e7) (e10N (e10N (e10N e10Z
 (e10U 0x5047236761654252034531210965721403c4690a2c9c1308625151520e5804afe8a38258118412c8290520c40d00e06a) e10Z)
 (e10U 0x27646505476541750303413221062318407596701caa1c13084b24524d9c4a01658a0ae7124a2c12c06264781250395e03e4148488c1290520a2148340a9) e10Z)
 (e10U 0x30b83b32a1b2ab229a099219108804329893a03ed81a15908dc05b9c0b2ca708420fc51896548012375288cb2a13980b1c42625d08d4419e10a92c4ea260f8c1a4783652015fc0ccab9c0a103e6059964dc90417282ba051118304921a026046148) (e10N (e10N e10Z
 (e10U 0xc88c064aacc2864a4866422012ec642a8181446872361540cd60b4b928b21867003a1d58850c31d00f8150928450c8290921825103208a) e10Z)
 (e10U 0xace2ac086c8ac6286482446a020cb0e8426130603952648130b6c854ac3209184dd40da50e14806d0122f30c842612d883654983210a2c18e4160430c22a0540c40b01a0c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRLLR : E19B.Tree :=
  e10N e10TLLRLLRL (e10U 0x32bbab3229b29a109221943a8b01098083a29c13009328521188c5c1491c0b308a642c04c582795326410170463c1a130a80ee229e4c91841451912f2c642a8046c8689623150422042bc93208298ec20d921cd4480980d0cb30602484bc617493852012482c3249b8928128149d20c985408889509246c20a3c84974932016516621b9a4132880b10b1cca11805484053247082a0c470259342865011e20e399243028910069d4da049008e02d06e42ca802600e9371265041c006c10a1b83289402e19d0c14845700f845811128888960346) e10TLLRLLRR

set_option maxRecDepth 100000 in
private def e10TLLRLL : E19B.Tree :=
  e10N e10TLLRLLL (e10U 0x2343c2031a3b2b2a0ab19099212983900883b2c1908207888615d8d0408394132ea8c64201b9189643715200d88a4b21b892806c44a5d518840c2122328ec4a6201a50c9476251300d2854abb1a0810584265d50c18482020b2ea8602c4101036984315200ee6234c218928077309a614c84103b182f2ac486201d48c7956241300ea453cab1a08106a225e150c18843090af0a8604c2184836583714200ca2a32c1b8920065149da514840c1e0a2ed0a64820174457685321400ba21b3a4a91880740d19d25484c03a064ecb2862041c0317658324100de12bb2c190a006f08e1d914c840300390ec8a62401801a8765431020720cc3b2289900530561d91448c0298270aec486201700d8576241300b805e814840cd00d0485) e10TLLRLLR

set_option maxRecDepth 100000 in
private def e10TLLRLRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x19985450d4d184914c88d4100481d65098c428e899290c4a2076f849854962301a3a1a3a34290985be0ca1d0d94842918390ec6a82413b41a9736451029da0ce094848514310a82427000e0e9) e10Z)
 (e10U 0x393a2b1339a18993202a8a8a1188043b289a1039641a19d4d0481c2a06d2ae48261068a278654312080e41b2ca13988419131d650d840a06892a8f0c4260f7c325842763107a00e4339aa09039406a1cd158805c1032ed08a4620d141676845312064809c3aa131883b203a1d94d0841d88178850921450c42c06804a1c8) (e10N e10Z
 (e10U 0xa828c660ca84ec4862a0420ed264a8219ec4c863752140cf8196214448512308b0214681420c80e04b) e10Z))
 (e10U 0x2bb291a1ab1a093b432ba029211808843b2a181097180e58d51c40950212d2a6e8240a809265983241053a3232cc2189018b1895a24d0408c58c2ad2470802a904c6583471203ee252b41a388128e125da114c0851e086ca5306820a903465387412051c192b1c3a0811f70c59d20d40491e0470ca8e6240968136845371024b405e4160430a820c5410a207) (e10N (e10N e10Z
 (e10U 0x199551cd9514cc501048c840819e1144c831e88ced2a8460385845764951320c2813432ca1180e2c095d4d2184831f8358154128418e026084928418d00aa) e10Z)
 (e10U 0xeec2a0e8c6caa8248a8624462012c8a6e2414010a956347102a0a84b43aa1081d073058d61c90067f068e6a50c8033901c75862431099c07641444a102b20a2144340260c9) e10Z))
 (e10U 0x1591158dd8150dd149895d0c88c04442151d8c480bda610a526802c59d219453821602ce894a9a140b017342961d0d8840bd990b1248620c59cc15943826102e64a249a94308167230ca6150418b98c24708b20c259c4a3248956012ce1a70128450a21440c80e167) (e10N (e10N (e10N e10Z
 (e10U 0x31b22ab212b92031a8a109810984239b29085be1621cc995042f68390a48ec26179c1a952467103bce0cc2a138b184e005a5509c580e9102b0a842ec614880e9542176039c006e094448518320a0a5062046109) e10Z)
 (e10U 0x516365486743056325714423121008456203716e301cc2ba1009c9560651d8a004e2ea12e87302c41250344532876108ca0e23994c0a836a0690dd66040a24832e8a720c42bf4159453802715f409a3a994300b0203515a0641ca1a81782521242a091150430c2168) e10Z)
 (e10U 0x30a2bb28831a3931aa1191a289008342193a88372231d6190c805778e0cb0e46280ca0625786321045fe30ba41b29083231615a0dc8501b08a4ed064a208cf0496538724016221a329439820b070c9948e1d041b98398854122414e02504880e148) (e10N (e10N e10Z
 (e10U 0xa8eca090ce48a62c86462042112a2e640997091975213064c1a41b2cb8990265c18615c48c1930688780d1128444d0290891881a01a08a) e10Z)
 (e10U 0xec8a9066eaaca8c8266042402412a8e62c4160906976531402ac482acb3980a1585289e188d4502bf914cb06e842160058658472310b0a2a6114248518320b0182160260c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRLRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x267305776751462354043121320973245601ac082c9b92a030d6040da6150c40af4982f0ca6428175883768523410bac22e41444a103320a4148310320a9) e10Z)
 (e10U 0x517645374760563241632304125109653281408d2852b9c320904660e2152588c4232068ea92c4026bf831647925301866162ba493018c590aa1509d8c42238398851130340a21242480e0e8) (e10N e10Z
 (e10U 0x76542633155450233024110954387210d0e0ce41444a1033808a2145810a3408602b) e10Z))
 (e10U 0xc4aa9070eec8ca82046a2c462864020d0e864a02a22058765432104eb01cbc219280a8841659d50c8413aa06f2c86a402a20896985423104ea41c34a1a900a88125e25508c413a8870a8ec6420b74384987623105ba1a43b2a19082280ca1d950c804f40630eca684029a4296985324014d212c3b2a19081b808e5d8d5080534832d126a48029a41597645321037009e11484c0d02a06201c247) (e10N (e10N e10Z
 (e10U 0xea86c24e86aca466a808024210cea862418cc43865734120c4a11ab1a4b900e350661951cc8432c827c04c10a414a4260831a05410a08a) e10Z)
 (e10U 0x14dd995951d10d94c4908c4084026194c85027db0512ac624093ed81458621703a2e22aa34138985170a950ca1d8426b0388ca630e414b00e643517802a5806e094448510a90981a0520260e9) e10Z))
 (e10U 0xd0eeacac68e4a80c246642a88264200cf084a26084e0a6875320413ff01cc3a2909821344a5e148c104ffa0712c84a62084c8c7965324013fe42bb4a291882131521a548d004ff88aecb084620758345978421303ac194ab4121881d60b19e60904c0eb054f0ca428606a82686573240134012acc3990209a008de19144c80db82d2d082a6406dc0e87654321036c03e09484c0d029061032247) (e10N (e10N (e10N e10Z
 (e10U 0x154dc58c08d55119d8c5008842251449cc30d10cf068420cb84c83659382140c242939ca810b260e10dd1649840f0c853a054108c14c824482990320380aa) e10Z)
 (e10U 0x1945d1c118950dc1989504084cc84255d0c9841f920d2ae864c02fc9057954632107e4493caa31900bf22455e5098c41f9094af284c602fc8498742653108360e43b1aa10845f06a1d8d508062f832ed0684a2117c167683425018be0ab43992a0845f039a1cc950062f81b8450928406e0260540c81a8) e10Z)
 (e10U 0x4726457543247116356325321100087532461066882b429b90a03d8249e5518c80585922eb0c68420f70685687324107a8324323928983d90aa1d18d48059c052f08c46a20d60258542761307880d43a1b2900b370661d0d89441dc82b845412840ce026046086168) (e10N (e10N e10Z
 (e10U 0xcaec2048cc8a26a820a4664218458118340a11282484a0981c00a) e10Z)
 (e10U 0xc6e0a2cee8a48c6462286440a20f0a84c2615448a796354102a1044bc21b0128d8d20dda0d49006d608aed08a40633e843865742310b6212bb2942188574071cd5218482980350ce8a64215ac0d85764312097e05e11424a11138088a0c580d0149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRLRL : E19B.Tree :=
  e10N e10TLLRLRLL (e10U 0x215c49e14559cdd9514d8d190084c840819c920c4147ec230ce8420a63f2038537246011f2924b2b990a00fb48a5948dc5007aa152ea482c603950686231570413c82cbb1a88210e040d65d0d88047d190d2e684a203e4c46984320151f060b499238a80ed229e509458c04f10cd04a28e06390857946510321cc41a2bc11b008f81918a0c55c107308a8c50e6a023d0345638217401c4132b8a41b010eb055a11c94c047080fa054106320290522a6) e10TLLRLRLR

set_option maxRecDepth 100000 in
private def e10TLLRLRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xc8e2a80ac6c48ae6646a40c82210eca864213aa06659843102bb830f0128450a2260641440a816049) e10Z)
 (e10U 0x76440547563615254341631021320785326140877053ac11b08243b826551d8c8421d260d30864a210e4c44658723108641a242cb90984270c9161e4840e138638252130304a09502c00e0e8) (e10N e10Z
 (e10U 0x75343463545235104022110654387210d040ce8150425063109820c6810a3408602b) e10Z))
 (e10U 0x8e24cac8ee6c62a8e486a0c46a40220d0ea82064aba0398745103255c81b4c2a11882ca311e59504c093890b0d2a826409c4466549832105a01c42a3b11882840d15d26084c0eb864a8f12420675c3176593421056016432ba099018c09a559d04c08c604ab0f2820648fc238653942105600e4b2a3899018c05a1591c4c08c602ad0e9220648fc138765432104d603e09484c0d02a045092247) (e10N (e10N e10Z
 (e10U 0xca8c48a64c6a8628a40624020f26842ca17f886985213064c6041b2cb8990264d18655c84c1930008780d1122444d0290891a01a01a08a) e10Z)
 (e10U 0x14c5d19559d10d94c8504c88004255a0c490297244b30c642094b8c1549621703a6622a2b4938985330a9d4ca1904261038ca8630e414980e563417802a4c06e094448510b20a4148380260e9) e10Z))
 (e10U 0xec2ca0ca468ea86502ea864c48062210c846e20a7ea097624318053fb02cb23989281ff48a584d0a140f720cb308e64207f8d065827314038a294ac1398821f61455a4c49d00f988d0d2624e087d0458673210542da21ab14389a01990c9d4e604810ce862ac722e48071c2a9548271033bc14b49b8812a1ae08e1cc984150ba8272e624c08a66c0b7913206542d603e21414c0c0a9052038247) (e10N (e10N (e10N e10Z
 (e10U 0x6651742433624634025321010967215403c00a094a29b8b05fc2280e6058916ff8c38254121412c8250620b01900e06a) e10Z)
 (e10U 0x320bb01b422b8b2201992982891081b1420ba84a681a1d1948c4184c0a8d0ea4260c2a0394658321093888cc3aa109831d40d255a048c252122f2ca86240f34895698412307f430c3caa0990351115d5a50c841e60532ec86a4212940e8765432106d406bac2318903a102da56104c822700f905810c308a4144290681c8) e10Z)
 (e10U 0x232c18b1a90b9232aa3191900a0804ba1318a83a3449e5188d441da148d08e6402aecca146817052371c2a23c0b0129b61149da0c95041d3098cf064a280ebc4a76832510475424b29c39200b990d158e1c8105b00658250530422e02504c00e148) (e10N (e10N e10Z
 (e10U 0x38a1b2b292a0a3199008210984b41a1280e3f1161d950c8431b0870c926a40391829875643210c2e11c321ca900e100661d1588c43258278450528448c0ac08a1905801c0ca) e10Z)
 (e10U 0x2a2132b21b0a32a9891809090183ca9930a0512229e1509840ec69132ae64c2814b84a953762410b461a4a12bb018d0106a10d5d804ab68332ca4e28615ac16957261403b3c0ae054848314340a821862046109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRLRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x151d519c9d58d498050810cc484211c8c59428a20c70a4802ed44083638427015b44249b290c3a04c8039d48c618125881ae46c3008b73c0b135240876ba803e03444891138094128290620e9) e10Z)
 (e10U 0x18d9d5d10c5940959148c5048c8402558c5c091d9a130ac6240e91d9036854120738fc41ba43289904831c114e19c482378710c8ea0426c70317638254108b8163a2c0b011c3b0a61d18c5409d504ace830a406ba01975438106279009c3389aa0144803615cc499022780f8851120c44d02884a0941a8) (e10N e10Z
 (e10U 0xc2a68c68460a480a462218850921450c0a90921a0510c20e02600c) e10Z))
 (e10U 0xae0aca4c86c46a4ca86848262020ec8704a02cae1474638012560f08cb241a90832b4a251a0c414983a446af02c048be8294579213606541342b94988332a06655c6019097d02da0541053208291838086108) (e10N (e10N e10Z
 (e10U 0x6375474365460234321215010768231540c282343ca18a816121161a504814f05886ec704a82197c2c673821540c821334a2b9018e1904de4d84150b0200f8258118414c12c0849424a0b00ea) e10Z)
 (e10U 0xc0ecca6ae46a8c6a4868424220106a84ec032e10c9742360519e6854993283a0d60419a550c5c0aa010a4ae830c613ac0e4387265019ba06e81414510a32090990320260c9) e10Z))
 (e10U 0x45756563427512446350461313202108765431024f380aca1c3908278261a50e0944137928f087242a09bc926954831024d648b4aa1c0812332255260dc8413c0d0c93064a209bc647489321504de3132cc2188126b185964d2040919892c872b02048cc296345981024660cd4128418e02608500e1a7) (e10N (e10N (e10N e10Z
 (e10U 0x2b1ab281ab1312219208108984bb29a09061d20e19cd4500b0e087885113040cd0288849a01502a04a) e10Z)
 (e10U 0x5745625626053644513024131206475831209a3094ba429081cd0485e4c9214066791892ae630413388665934270199a22e0950490e0230488c41a0160a9) e10Z)
 (e10U 0xaecce64a868c0ac264e488624a200eb08642c0ffe426547103827fd01cc3a9a0093f9606516041c8dff20aa8730e420f803846328951076c0e3b194c0a83680698dd224049af032ca8704e02cb81594538206165809aba194300b2d03611cc641897901784521122a091190430c2188) (e10N (e10N e10Z
 (e10U 0x842cca0c4a2c6a8a246640280f2a42c0879c483859216034ce221b90ca831a67108e08564190f38827484c104c0cd02a08520a6406808a) e10Z)
 (e10U 0xea84ac4a6808c068a406426c220ec84630a169e06427631805b4f029218bb042da780e5610dc842dfa90b290e64216fcb0867510943a4203f01304309222462114288520c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRLRR : E19B.Tree :=
  e10N e10TLLRLRRL (e10U 0xae48602f0a0ea2ca46e4ca8c682860420d2a906420504986954823102824a3c2a48819141249e1524408ca0922f2ca8624042c8a79654310221644bcb2a099010b219e59504c088590acb308642050468659842310282323ac4a0819141189d6250408ca08c2ed28a624042c4a76945310221624bb4a2899010b119da5144c088588aea92c624042c2a75496310221614baa4b099010b099d52584c088584ae8ad2624042c1a7456931022160cba2b4899010b059d15a44c088582b504a10638098206306) e10TLLRLRRR

set_option maxRecDepth 100000 in
private def e10TLLRLR : E19B.Tree :=
  e10N e10TLLRLRL (e10U 0x43b290a241bb31a128a92a0bb1cc01908043b2a190804e81a1d950c8042740b0eca8604213a038645732101148a4322b989008a44a1915cc4084522308ca6e4202290c8465371201148542329b88108a4261d950c8403720d0eca864021b9058765430210dc81b423a990808a291a11d4c48045144d08ea6204228a1486357210114462431ab89008a229218d5c40845112f0c8a64201b8867864532010dc42bc322981086e20d921cd4840450c8c90e6a2402286264873510211430a341ba90808a1511a0dd4480450a48d06ea204228517684352100dc233b421a90086e115da10d408437086a870ec4201b8265438762010dc12aa1c3b01086e08d14de188403702c8a6f0c4021b8154537860210dc09a1abb410806e0390d5da08043701a86aed00421b80b87654321008c03e4148490e0070505) e10TLLRLRR

set_option maxRecDepth 100000 in
private def e10TLLRL : E19B.Tree :=
  e10N e10TLLRLL (e10U 0x930ce80f0a900f24ca2a62cca642864806420eca9064200d61876548231006b0a3b2a41098035849d9520840c1ac230eca864200ae0c8765431200570543b2a188102b8261d9504c8015c0d0eca826040ae0587654103205701cb2c219080354a2596108c401aa492cb0842600d52296584210306a90cbb22990802b4325d914c48015a152ec8a62040ad09976451320056834bb22898102b4165d91440c815a06d30a864200d4c869854231006a6234c2a1098035309a6150840c1a982f28ca64200ac8c794653120056453ca32988102b225e51944c801590cf28ca26040ac8579465103205641b24ba990802b131925d4c48015894c92ea62040ac4964975132005623324ba898102b115925d440c8158868cf2a64200ac2c46795312005615233ca988102b0a519e544c801584c8cf2a26040ac2546795103205611c33ac990802b07219d64c480158350ceb262040ac198675913200560b433ac898102b05619d6440c8158270eca8642009c0e87654320104e06c3b2a181082702e1d9500c841380fa0540c80e0684) e10TLLRLR

set_option maxRecDepth 100000 in
private def e10TLLRRLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1989610d9850d544dc84c0809041e590c540aba90b12ac840635cc83769435120b8c253b421a88151e125d659004cae1086ea924c6215d02c764835102a7214bab418a0154a095d59208c06d882b0ec86a4036800d874653120a2c05e03504890c310b020c68064169) e10Z)
 (e10U 0x2a2b93a0a41ab232b1198898101084b2b920983f242a5d90d4805e9a130eac20864e7903795642130722493cb229900b43245e158410c9cc106ed2a42860ff04665874213062021bb2ca11884120d191e54c409fd8630eca82641014167586432105d409b42b9218840003959e0d08417f817885811140ac22c0540b01c8) (e10N e10Z
 (e10U 0xc8e8ca6a8ca406822460420aed1240279dc31894372601cea0ae216045103302b0218521242c08604b) e10Z))
 (e10U 0x3c2c121838b2ab91932a320a1198083b2a4109829c8499d160480d4e4230eca084629660364983521053434234499280a9a1919661084c12a8c4ad12824069546167843520152224bac10a31828b119da150c480b9886ae502c806a2c297648325105221333ac2098117308d9cd21480549032ec8704a20a481687546321051e09e4160418a82145810a207) (e10N (e10N e10Z
 (e10U 0xae826e6acca88c66840042420ed2a846218f446869524301c7822b2a49b89063b0aa59160c8071602bc04c109418a8248849905810608a) e10Z)
 (e10U 0x19989455150d884d49104c0c8401e590854c27d90d2d084a2073f0498637542109fe1c42a3b11884fe0d21d8d50482678352e86ca2053d4198573614209d20b6215048506310b020a680460e9) e10Z))
 (e10U 0x121c941218c5961099588d51cc40c804421d9504c80afa0d0eca8462052d0586745213029681c3a9b209015b261e15188c40ae9290ea8c60425409178462531025c4643b1228980dd22a1d950c84061112f0ac826405388687564231024e42c3b2290980d620e15d8d0840ad8d0eb0c84260574628576432012a030c33a129880dd131d209944c0970950ce8a62403084975846123029c23433aa11880d611615d1884c093887086eca420574388547632102b818c31b928a014e0aa195d0c8409f8530cae842605342383627541029c0e42b23989013f0661591c8c40a682b0eca864204ec0e87654321019606c33a298900cb02e1d9504c809d00f8458112424d02a0426) (e10N (e10N (e10N e10Z
 (e10U 0x3aa31b92b23238b0118192918883b2190c285f18190e1c85816f7c0a86430e0cb7be03876543210bf003f0128450a22245211430832089) e10Z)
 (e10U 0x3b431812b32a1ab9092b99218a00842a1938b048c82a1590dc40a34c1308ac204e716e039543726109188a4ab239809469446515805c8e2da0acb08e460322c159765421305f409c3b2921882fa03656109c0c6458179050928304a41303084c148) (e10N e10Z
 (e10U 0x10ea8a082ca864406264218252121450c12c08c190520a81881a00c) e10Z))
 (e10U 0x15918dd94d8950d4851d8808d040421d50984c1b74150e8a6c204ca20997546213068a894baa31900b24445e550c98058910af1286a402bd8497539624106d21a3c31a92083630565d8c95041ae81b82541283809413023046128) (e10N (e10N e10Z
 (e10U 0x323a9b1812b2328992a0108984c28b118266a24615c9184c32b0958250528450d02828c1881901a04a) e10Z)
 (e10U 0x4c8ea6a8aee4ac46c8802640220f2c62a0495cc89795420613ae442ba41b1288537151d64d8410a898a4e90604ca346046764825130afc154399328a056a06a11cd9440ab80330e46c2a814a4168536714029a40ae21414911238086206580c2149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRRLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x476430202456563125013253410597421603bd642ab43990a05df1891a0c9c146f38950c6e2a8412d80e8357164029b806e114148318380921502a0260a9) e10Z)
 (e10U 0x42b9ab022c1b3aba30811812091883a2b08411b9981591d404a0e25c072a906c421179289654371028ba84bca3081c144d20e124d894422e0a8f268c4a20be4158764521305c609bc1a932082e4035d218940c6188178854124308a11303084c148) (e10N e10Z
 (e10U 0x8c88a4cc6a646a0204862212c9064a03a1425965384102d000ce09414a114302a4260701282181c04b) e10Z))
 (e10U 0x74851766875370353544262134102108743652105b44c43a9b12082be2525d518840d6c1232e6a4c802af88c8745261305b04543b2a099020821a5d5850c090410b0eca860428848385763241043e3242bb210982d418a559c9040d6a0c328e64ca028444c85743612059e25433a2899027b11a59d450c08e688b0ce8a6042ad8438437625104221a4aa3b18812cf0c6195d04c80e684d2c8e2a6049ec2596473501256c11c121bb2882aa0725591cc8055302b0a8c6e420a980e87654321040e03e096045109340a8212327) (e10N (e10N e10Z
 (e10U 0x7546335662430416542032110984362051c1a41bac9930a063c129d258c09470f887845412840ce0244889303201a06a) e10Z)
 (e10U 0x3b382b1a12b29b39891a10902083c32192884fd215e190c8542a81070ce8642a13ec43946725310aa6164aa3930985540aa1509d8c42a78392ce84a6214e80d8763541209cc05e414448909320a420c70062109) e10Z))
 (e10U 0x86ec4aec2ce84aa6848ce2a64620021084c62ea08590686745213040e81bc21b2908204261e10d89441099290ea8c62047fc91783426150350453c1a90b201e621a1d59084c0d2106c90e6a4208686875864213043a313ab409a011d8185ce0958500bd094e704a2c80754468574621302e421ba1c329082180e2151d8c80506062ea704c2806d42a86574213036811e116044909340a801a247) (e10N (e10N (e10N e10Z
 (e10U 0xca8a24cace8a8648604462020d08a4e2618448a893450261c1a41bac3190a060e10d90e1c944307869a050911430d0222831a03401a08a) e10Z)
 (e10U 0x1e059514c9d51958c4c1090c8484025d90c94420810b0ec8642a12a48386743521082024cb3a189284a910e1d194c8425387128eca462129c348547621308421943b2a190839f0c650dc59482560590eca68420f60299675324107b012c3b2899203eb08e1949d0c42508390ec6a8420d2c199673524106960ac3b1a90a040404e1d8c550822b81b8854122414c42c0831a0228) e10Z)
 (e10U 0x199d0d9dd99508514c94c4d0808402550dd8841ea2312ca8e0246cd1119561074236b884b4c12a081bd6305961d0408de18c2c8b04e260e182a58473620161814c2a390b183cc09a1d18c9405bf84aa8c50e260c241a48537620160c0cc238b12983cf059e18d49041a902b9051128406c2284580981a8) (e10N (e10N e10Z
 (e10U 0x3ca21b1ac329298180a0a11084bb211a8866111661890c543308870e8c4a62198429782641350cc211c4a132898661065e491854c33082bc04a112414a4260831c0491180ca) e10Z)
 (e10U 0x2a3b338a32a9902b1a021198908421a9083b51940d651cc9842d694872e480c2b68885468327150adc253b190c22852c039c94c618126701a684c300eb3740b135240876b1403e094448311380941242a062109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRRLL : E19B.Tree :=
  e10N e10TLLRRLLL (e10U 0x2b4b2bc02a311a18319243399229008883b2a419008d584551d8e08046ac132a9064c20369249658321401b2914b2c219008b248649905cd406c21528ca704022c50996435270116682c3b2a118809b40d6610c98406d188d30a64280364c26985432011646094a30b9a80d82292558e080458912d268a4e022cc8578564231013641b249389a80d814996520c804588a2872c4ae022cc4565872431013621a314b89a80d80c959260c8045886268d24ae022cc2556782431013611bb21c12880b504d0dd8a14405a817a05410332034038346) e10TLLRRLLR

set_option maxRecDepth 100000 in
private def e10TLLRRLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2b01322931b0228a299a10099083941a88325cf80e54d885c128520ad2e28610b75083876532410ba603e2160448d0284460a214834089) e10Z)
 (e10U 0x3a2bb231892a49b2a1c10989010803cb1928a042422a1d90d4842071132ec8426a1038837693524108482a433a2989040e14659d0494c20708b2e6ca48210843484675213083e1943b2a19083920c6191c94c420f85926ec4a2810842a86753412072414cbb290a1839209659d448d01c90470ec2a6840fa81586715324072c09c3b09aa1039603619c4d4901f50179050921430c8290831c0248) (e10N e10Z
 (e10U 0x486ace2a8cc8268a40604208d062e4a1a004a643871520d001a605424c10c28894222681444480e04b) e10Z))
 (e10U 0x14a20591954d099058dc941cd0c48041e18c914056340b0eca864207460398632450155e82cbb2a190817840da551cc4815c124f2a8c64028109179643521047041b2cb9a1082c71a1da550c805538c2cf268a4029f04997463521056a154ba31a900a9a0a5e594c90415804b0eca864206302387436521056e0d43a1b2900a090661d8d490413182b0ce8a64209541378643521046e05e11504a0e02604608c267) (e10N (e10N e10Z
 (e10U 0x1559d59414d0d0d8d08404884224d085d432610cf068420cb90083749183205c8a28ca4308129e0e10e4ca18501719063a052111412d022482990320380aa) e10Z)
 (e10U 0x624707652132446355524331100975621430a448334ba12988523231e14d1840a79912c8b06e205488297586243109b4076414849102b808c144320260a9) e10Z))
 (e10U 0x6757443046727546653352132120107658421303cf1133ac209019e6885e1405890cc9406d2a8e6240794925493762103c82c32ca390981e31495a51c480cf10a28d264ea027844c57931620432224bb42192881e01199e14d0480c68868c704ea0277c2c58492610332014bb24192881de09a1d590c840c7846ae430c8065d8198654732102cc09e8144428982147010a227) (e10N (e10N (e10N e10Z
 (e10U 0x1558dd5d09590cd840810c890441e15908c42a790cf2ac846034c885876534210b3441bac3211885b2119da5508c069808b0ce86a42153843654937120b8e15432ba19085a308e1951cc842da8270ac68e4217c00e876543210bc803e05444c10a38092212580b0169) e10Z)
 (e10U 0x2b4232b3992aa31210a819a090188432a190b84a1c0a1d950c8424c60290cea426125a0396857213092c81acbb410983f6245a51d44c81e790a8f30c4260fd86184957132079e22b3aca18903cf0a615d24c481e78330eca864210800e8765432107ce06b4c2a189039c02d952604c81ce00f444a112340a4228610641c8) e10Z)
 (e10U 0x8ec8c6a84682c4aac62a84200264108c2e064ae6a1175832610473304cb23881a939a48a6148d8501cca14d30864a20e60c46549823105cc1a242cb90983970c9961e4840dcb8638250530320a09502c00e108) (e10N (e10N e10Z
 (e10U 0x155518dd508d18550c8040c841a610c854327984f3042860b9b0c1790432165c5041b84a190b2e2010d8d65c841331063a054109412c824482918340a80aa) e10Z)
 (e10U 0x3a2b11b12318a30aa99809081203c2a30819580249e1518408ec712308ec6a42169468957326140b48254a12bb018cbb06a10d5d804abf8332ca6e284140816857361402a200ae054448318340a821862046109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRRLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1541958d0d009944951008c8c4424950c41daf2a0652a6802cf79483758326410be6263289943a04df0395848de0126f81a62904c0eb7540b134280657baa03e09444430938094128310a20e9) e10Z)
 (e10U 0x637574765466451307523142032106984325108f66232a4c19084660e2151d88c423d068ca9304260edc3264589210376e18bb2c921884320b2194a50c42190398252130340a81142480e0e8) (e10N e10Z
 (e10U 0x2b3231192a01021892a188862150489053809420c4c10a3808600b) e10Z))
 (e10U 0x115959114cd9d09148c558c0880441d9040e1498e40d2e870042ac6d115947361206345431a493a883040b14da4a0051788532a6e210c4c202643529760161c0e1a314b80aaf906564c5c21898a02d9052124308851063808a128) (e10N (e10N e10Z
 (e10U 0x6c80cae886c4a644a2862a200f2a8462c18c483649137250c78253a4a901b0e5d10dd4a0d8503228558454122424e0242831303801a08a) e10Z)
 (e10U 0xed08a0ea4c684824caa486622010ae64c2813990a974625103a5284a43a93098564229e108c19468090ced0a6280559c45745821630a541364148485063808a142340260c9) e10Z))
 (e10U 0x8aeca86eca06acac828428462464200e0c24708a982055984321604be613cc20811a9843056490dc5812f114d248b0026650895924318604ba434491a038aa4a21552618c8412e0e0e7120248a900615291743604b629314842a09a301459465c810d2d062c6522e0a85ac2983291074546012d2124444d0288818381c7) (e10N (e10N (e10N e10Z
 (e10U 0x1c11944914d950cd5184c80841961c904c30f8c38850921450d02906804c0a81602a) e10Z)
 (e10U 0x298aa323282a3a2b1183b1909084bb2410984bf44924dd4580a5890ae72c82a052dc4567593142098213609484c0d0290610620e016089) e10Z)
 (e10U 0x456521657437231475632321401007643218507b303323a98c013b9815195c4c209dcc072b084c260fd54895461703278484aca4311883f52c16591c4c09e11230ec8a6420fcc1985376214065809ac399320832c036610c85d819500fc04a1142448a188450c2168) (e10N (e10N e10Z
 (e10U 0x3747206741654634021352130695172304cac48c3818a132e1c20e0dd90414b0108780d4124424c42448a1883801a06a) e10Z)
 (e10U 0x732564155346602241510342130976431520a8242c33a1a89054112650dc99442d30590a6e4c2814fc2a935721640a7e1343b10aa185ba03a1d9490c42d081b0ec84a2613980b9674215309cc03e05504890c310b022861062129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRRLR : E19B.Tree :=
  e10N e10TLLRRLRL (e10U 0x6856535146750348471232526714312008756314202750343ab18a0113a815e14d90840a0930f2a8c46204f4949846253101fe463c321a8900ac229e190d44085611312ac628404348689563140221a42bac31a1081401a1965d084c0930c4cb2e8420649861967425310194263b421a8900f9129da10d44087c8930d2a628403d8468695314021ec22ba1c3290813d0e2191c944c0868550c8e4a206434298462753101de0e4bab121880e703a5d5890c047381b8454128380920262e6) e10TLLRRLRR

set_option maxRecDepth 100000 in
private def e10TLLRRL : E19B.Tree :=
  e10N e10TLLRRLL (e10U 0x8ec8500e8a6c0e24acb026cb02884664020eca9042602121276548210310908c3b2a190805a80e59610c84041a512cb08462020d249658421300fe914b2c2108187f4861d950c840312150eca86402189098765423100c48343b2a11808624161d950c84020a06d30a8642020cc86985423101066234c2a109807f309a6150840c3f982f0ac864201888a7856432010c444bc2b21188062219e15908c043110af0ac86420104836587432100c42532c3a1900862125961d08c403108ccb0e846021884565874321008221ab3c219080620a959e10c80431052acf084620188265678423010c412ab3c2190804108dd9520c84041034eca906402208197654823101040b3b2a41180882055d9520c840398270eca864201500b8765423100a803e8150418c80e04c5) e10TLLRRLR

set_option maxRecDepth 100000 in
private def e10TLLRRRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xca4e8e00c8c66a84a806422642128a6d04216190a945368201b0c84b4c2a1908586309a6150c806c31828c712a42161832463895201b0c18e41444a101b20a2148340380c9) e10Z)
 (e10U 0x767146335425726536142401320108657312408209143b2a190838b40da5d0d4805fd112f08c64a02fd88564837251083a2a2bc231098414149961049cc1bb88cae904c260f482a7843651207180d41bab2100b86065a0d1c54819f82d06aec4802c281558764321071c09bb429a10837402e1d94c9041b680f8850524448e0218580c21e8) (e10N e10Z
 (e10U 0x3a2b122b0821b2a189901087012245108aa091212701284500e00b) e10Z))
 (e10U 0x586457435627476053615243321201087543206138d01caa4193082af49259610840d56a42c92506a20ac05485937214051c2932ca418811c51465608dc500e0894cb26902046f8498693125404d82343ca1882922d10e14e518480fa854ca708e402a7c297649215304dc134b2c21018a3108e144a518c14f82d2ca8e62405f81396315724049405e8118418c12307010a227) (e10N (e10N e10Z
 (e10U 0xca86aca846ca684024846202130ac8406384c83859463102c2e28cb3a92018e0c10dd520984c3208558151122460c8290909c00b01a08a) e10Z)
 (e10U 0x15d4d015d4948c5911908c1884425cd48590284a0d26c482e0b40905586237014a28449bc290320d161198960dc05263052904e2ac613dc0e6271485039e406e414249101b808c144288680e9) e10Z))
 (e10U 0x11a1d154918cdd198d509d4c880440421885cc114d242304c802e6a68e05954736210344942cba1b1081a1321a5d0c8540d018512e84026a628c17912360452da44ac8a11bb019f21a25148184ccd90ac924e62a0678529483702152fe28b0c98392297512550a1cc580ce8650a92e04266703162380715433614e8150414c8206320381e7) (e10N (e10N (e10N e10Z
 (e10U 0xe8a8c4caa6e8c68204a60446220f26842ca153c867964325019ae42bc9a29030de020dda10c85426c086ecb0684216c429843276510b8c0e42290bb185af03a19cc950427601b0ec8a62415780b856741320bd403e054849112310a222270064149) e10Z)
 (e10U 0x10a4ec8e862ac80e6446ac8a4260210ca8062e52550368432751092e46321c3a90836c0e190e1c4941f7064ce90a2407104317438265109181623ac0b011c370a59d20c5409b304a8ed0260a50c02378436510260c0cb429b892048e04e1508dd8422d01b845213040cd022860894188) e10Z)
 (e10U 0x3ab29ba3b1aa3132a19a1081100883b21418a837d8491d4e04819be4232e906042aded215941076326f44621ac13380b790b0d1a420855a8052ca7024e80de0266342975106aa0e3238c4812b2e06654c601d89a802d8254124320851063808a148) (e10N (e10N e10Z
 (e10U 0x1651446340632232654315010693541720cb043324a9938866c1199524dc843320558251130424d0290819a01a01a06a) e10Z)
 (e10U 0x933293a2b1b1aa0a918201188843b1928a0592c0a151d8c40ac8e02b26c8300557c85739461802abe22d1128448d02908a18418816089) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRRRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x760374656236421354452121300854327610bda864a9b138a05e842a18c941d06ec20c4b082ce617bc0e4783265019b406e81444450a32090988340260a9) e10Z)
 (e10U 0x28ba9b322aba39b23281181a091083a3288411b608159214409ce2a4072ca86e204eb1096984102738da41c349a8b9046f1511e4c5a0823709912a6c4820bc41596735204161009bc2993200c35035d618900c6130178858114308a11303084c148) (e10N e10Z
 (e10U 0x21d954d91140d04c8c8408421d914c84344032f08ac24619e413976325410cf206e054448918340a42286810c3085406b) e10Z))
 (e10U 0x401bba8a3a92b200ab19b0a1219010843b2a19082cb41a1d950c8410fa0b0eca86240af903786453210596433c322990821f215e1914c4815f106ed086a420b80497685431205b621c3a3299082df0e1521d88c41638690e8ca62408a43287654320142e18c3ab1a1082c90b21d94d0841640530cea86420ae02686754321043412c3b2a189020408de14d9084164838f0c6a8420b20196874532105700b343a2990821a055e1914c481020270ec86a420a200d8765432104fe03e215048905310b01a0307) (e10N (e10N e10Z
 (e10U 0x3309b1a22a92a192290900188433a9a1086005059d60850c3001438450528448c2260640c40c80e04a) e10Z)
 (e10U 0xcc48c8a0a68a8ce426a640264210cae624814d122586437102aaa44ab4210b9850c119d0ca194429d838ea482d0615700e83452760199006e09414a114320a4148308260c9) e10Z))
 (e10U 0x6f2906ae6a88ca248ca6c26424042010ec8642a08af0287654320144580b43aa19081e580e61cc95040f2a06b28704e208a89479546320140448c4a992300a022155260dc841150d0eb2c846028086185923640140424b4a4138982250aa5d18d4804ef8530aec6482088c2686753241034c12b4baa19081a508e1d4d90841118350ec6a84206981964928173044a0b4a39b12809df0559e5148c40d282712e64a8206940b87923451034a03d1122460d02a0861842c7) (e10N (e10N (e10N e10Z
 (e10U 0x7574165463545264320031210983460152c3e41bac2109b061e10e191d480c70d8479051122424e0222831603401a06a) e10Z)
 (e10U 0x221945d141505d94c9d09810c484c1e590c54825490cf2ca84062fe083769341520952233b4a29018bf810e1d950c842450710a8ec4621058348547621307b81943b2a18814150c61d94d0481ef8550eca68403274298657314208f01343b2a19083b408e19cd50481ef8350ce6a8403274198563714208f00b433a299083b404e1d90d4842400178152130418d02a082990228) e10Z)
 (e10U 0x29b8b9221a8a33b1912ab218801084ba918b203d241a594d09c05e720af2a82c046e2c897953426017c442bb4a298903dd145d0e194841f0870ce90a4260f80328647510236f418bb241289835a0aa151cd8409ac852aed042860f30267658324106fe12b3a14289831d06a190dd48058d833845410a406c82c0610981c8) (e10N (e10N e10Z
 (e10U 0x13231a99332a009982a2109083b4aa118866b11a1a5148c073588bc04a112414b0228849905810604a) e10Z)
 (e10U 0x1d019d558d0948d5904c900844c26158d0842c7b030eac46281345037865324109a242b2c39a10855a184d1ca05942d782c864e30ac16bc0e867534210ab603e214448512288941a0510320e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRRRL : E19B.Tree :=
  e10N e10TLLRRRLL (e10U 0x2b382a3c39c031229b3a12193289018884aa391b0810d49258a0d0054862432a864ec204290c95342716021685422990bb00e741a55c50980c74a0b2c2a640e825d0359743216021a6134c12188290c305650dc984085928b268e42c0428924835126701ce4334a891b82097215645c9018c74906cb306420842461349527160210253ac21883110710d0d65c984084068ae9026c0441c2553728164020c0b1a938c23010603a1d94850c04980fc0489112a0540322c6) e10TLLRRRLR

set_option maxRecDepth 100000 in
private def e10TLLRRRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x776450446655367215031423120865732140bc6912c2193b085e4231490e1d842e8038a2e850c616600e738426501b9e06e09414a114320a4142320260a9) e10Z)
 (e10U 0x433a312a3032a3099aa11a891810843b1a908244b845a60c94502251148f2c40a631006458936241086e2a3ca4129884490b255a0904c22385590509213808c1602480e0c8) (e10N e10Z
 (e10U 0x19559948cd1050d480c484025519c8c434182caf28c40639dc13867534210d0005e214248514304b0218609602c04a06b) e10Z))
 (e10U 0x23ac2c33938a1ab2a1a1838b181089042a3193882a6416114d885c153206d086ea240ae0986843715205a44a43aa3189027d2461d14d8840cb9130e8a46c20a6c858745321603b841b2439a9082b81a1921cc4941690c50aec864209f46184735612032e24c239a93081dc11611c94c5814d886c870ea420b143885476321043818c2938b21824f0a6145c90d813384704a2ec68093c198152746304ce0ae116044909340a801c287) (e10N (e10N e10Z
 (e10U 0x6540335446265233524201110694532710c904332ca39900e4b145d524d84831e8558454122424c82c0819901a01a06a) e10Z)
 (e10U 0x389ba933283a99231a2990a10084baa18b1054441a5d50c98067320b26ea4c0832e503786453120a5041b24b9a809543185da0d094069488aca90e6403508318764532109be03e216044904b40a412829054109) e10Z))
 (e10U 0x19bb22b1909c2bab2123a19090a80084b1b920a820a48a54dc850190424308420c6ea81d03786432501416623439920a8178309a1d084c14d1182f046ca280750928732615043ca48bc118ab2020c219e04818d50da10708e46ca207f84c7583162043e424b8c1a13281ec119d2081854cc7087086e4ca208082c7538162043fa14b9a410b281f0099d960104c8c90470642eca087e41983547260138c09e815041502b108a0e0287) (e10N (e10N (e10N e10Z
 (e10U 0x7454647657433255231321100892564130c0e494bb20a9905ff20e11d8c9407030c98450920c60d02a0831901502a06a) e10Z)
 (e10U 0x4d0cae48cc68c86a260a486a04220cf08a4620f1a058657421308df01cc3a291883c6416559d084c237a06f2ca86420f18896984712308de41c34aa19083c61256251c48c237886ca9306421054315879423108d412c32a4990846a0661d950c8423a01b8452130340a81881502c188) e10Z)
 (e10U 0x30ba2b1b2b2329229a099181108803429893a03a58195d908e0058c40b2ce864a20ccd0569854230176660bcaa1b1083aa2250da614841dd07108a52c260ed81a6483752016f20cbc2148b183a10595a0dc90418702b8452130304a814826046148) (e10N (e10N e10Z
 (e10U 0xa80d2b00ce8ca860642264420b30864e219b4c4876543210ca260cb929a30865121609cd518432888ac8730e4219b438954762310ca218c29b932086510a64d49d90432883380d2124448c42c08a1442901c10a) e10Z)
 (e10U 0x654046365564651203203134210784321650b3103123289c03cea81484d1e015acc4066b30482c16a4622564139789b203e2160450c128852092188340a9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRRRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xeae6ca48a86c4e60244a08862210cae864217d038854762310bb61a422b931885db0b21509d8c42f90390ec6a82416a01a967354102b500ce41444a103320a420a700460c9) e10Z)
 (e10U 0x39b393b0aa01a32a190b2a19089004baa31810c84246159c90c42220d10aec642812206295764102374630c2b91b0a047c12a5d90d4805738930ce642a81204468764235017ee22c21bb29083ad0e2151d840ca230630a4e2c6811782a87361540286c14c3a1b28904340661d0d894423f02b8458112424d02a0819181c8) (e10N e10Z
 (e10U 0x150c40950dc5900d9488421d950c8434701d8151122460c22c08c1a0510921282602c) e10Z))
 (e10U 0x63764565207475644233220531110985327401656862cc13980a32b246165cc8501958c4ec90a6420d343874856201360818c3a3128983040a921c958c05820399051128380891482480e0e8) (e10N (e10N e10Z
 (e10U 0xea26ca4ace88c6486424268010b286c20598c49967543201c9a22baa4b18906630ca195cd08432684d8252121450c42a0909c04183808a) e10Z)
 (e10U 0x2ab02139201a98ab21a031190884a9b10ba056a41a498d05c16b5a0a72c840e2b46485649835210ade342bc193020d6e12994a4dc05295852904e2ca615600e6271485039ec06e414448901b808c14428868109) e10Z))
 (e10U 0x1d595c5154c9910995058c80c8404c21d8840d50d94072c8ae4206a01119654271034e884b4a3a9098280289a5491c4c13a114cb2e4682099464759634120498312b439a0811b01855a49cd005328a8cb06e82406c05257936410249828c3b1082a1a2c10e1d590c8411e046f0a8c64028f0138754362104b405e4148490e020c428701e7) (e10N (e10N (e10N e10Z
 (e10U 0x15915ccd1954c4911808c4084259d0c8147190870e6ca48218d034974261530c660b43190baa061103a5d94850c31800f8850522450c2290911a0508320aa) e10Z)
 (e10U 0x4715751470443564360253212109476251309cd8143a132881ce5c05a4c9214067211892ae6304138c866593427019c422d4124428e02488c122310160a9) e10Z)
 (e10U 0x76546355432742618306224350110875426130808854a3293980c014261d5904c81c0206f0a846c03028856394725018102a2b4239098349149961049cc1ff88cca902e640f482a6843751207640d41b23a900b8606614d1c5881f702d068ce4a030141587564231064c09b3c29a10837302e159cc9041be00fa050518418c8248640c21e8) (e10N (e10N e10Z
 (e10U 0x67416765206205434133210853276410ce40e701224610529092222701244480e02b) e10Z)
 (e10U 0xa8e4cc682868aa624e02c4642010e8c62a0541c85986451032b5841bacb1a108530131da114c04a8309326e8a0c2554045654872103aee18cab3a0118dc208e118dc144ac682b0eac864033b00d876453120adc05e03604490c320b020c540a4149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLLRRRR : E19B.Tree :=
  e10N e10TLLRRRRL (e10U 0x2213a8231842b10b8b2a1b29a1399008842a39930812e491d1608c580972450cae862044592182543761029c8642329b81093242614c9c59009da0d0ea8c64203f50587653412018e81ac3a1930812e3111e148c58097184d0ea86204458c128453761029c46242b1b810932225608dc59009d90cf08ac64203f48578563412018e41aa41398b014e1499611cc804990a2650a2e8c04ec4665874321018e22aa439b0900fd10d14a1cc580a7064ac90e64024c831235817460276132b3c219080c709515e0d84807e846ca870e4205441976548312027809aa3b1c10813c0361d950c8406900fa05410a414c80d03c6) e10TLLRRRRR

set_option maxRecDepth 100000 in
private def e10TLLRRR : E19B.Tree :=
  e10N e10TLLRRRL (e10U 0x36735461765423476675513202321401078325410617740ca2b993080ba49258a10c0545ca4328a470c022a10c942538061156854a3190ba809f41a4d8549c104ca0b2628c40ea26d036942835011704a2c92418308b7249218c85d405b10cb2e264c082888559172406316a41aa4c319080b41c15a608c410598c2c926e42a02c852349527160162253ac2188310b010d4d21c98405786886d042e0a2b8255243817601320b11a28c3380a20398a10c1d444b00f8848911380540322e6) e10TLLRRRR

set_option maxRecDepth 100000 in
private def e10TLLRR : E19B.Tree :=
  e10N e10TLLRRL (e10U 0x29c9ab3c1b212b2a0a3ab118b8c2119080043aa3190804e8621d518840c24c22a90e4c2061260996583241009a924b2c190a004d48a5960c84102424328ec4a6201310c947625130098854abb1a08103c4261d50c18842020b0ea8604c21010369853241009a6234c2990a004d309a614c84102418292ce4a6201308c496725130098452cb39a08103c225e114c18842010af08a604c2100837694523100982a3b4a2909804c149da550c4081e0a2a90e06c421004554870326108021b3a4a918804c0d19d25484c026064ceb2862040f03145780362108012a2bc0193084008e1d950c840258390eca8624012c1a8765431020740cc3b2a099003e0561d95048c01f026cb0e286400f80d65871423007c05e815040cc80d0485) e10TLLRRR

set_option maxRecDepth 100000 in
private def e10TLLR : E19B.Tree :=
  e10N e10TLLRL (e10U 0xea9128ead104e6c862eaa8640c6302c484200ca8704e2009a1465438217004d094329b9082025845950ca1c4013418ca86502e009a0a86532710404b04b41a88392025815a0d4409d012c0730a86420c09181954821630046924aa4109b002348a595cc8410112432ca620e480850596531027404281acc2319080233416610d884011990d2ea20648088c169357210404248b49a93882021225925d4c840100e0c92e6a4200806846792153004032233c909a8020189961cc84100b8c30924e6a2007c5484927315003e294ac13208181c1461248dd4400f89909246e2a007c4a95824610303824abc2083118161155e104098c0b0869052a2e6007c3448295137003e193aa4310818160c520a455cc00f85890522a6e007c2a75482610302c14ac940832181c09564a04118c0e0470e86c4a200781587436215003c09c3a19328801e0361d0c985400f017a05408c10c584) e10TLLRR

set_option maxRecDepth 100000 in
private def e10TLL : E19B.Tree :=
  e10N e10TLLL (e10U 0x6c82eb00b08c6ee06a28c48cae648cae0642420cb086e420026486584327100132232c2190b80099099610c841c04482ca906e420026286548327100131232a4190b80098899520c841c04442ca870e420026186543827100130a32a1c10b8009849950e0841c04422ca421086e0220965210483701102b290821c380880e5610dc84004a912b0864e2002544958432170012a14ac2190838085065520dc84004a512a9064e2002524954832170012914aa419083808486550e1c84004a312a8704e2002514954382170012894aa1c10838084465484210dc042132a420906e0210595210438701081acc21b9080093216610c9c4004988b308642e0024c259843210701060aca41b9080092a16520c9c4004948b290642e0024a259483210701050aca1c3908009261650e09c4004928b287042e00249259438210701048ac908421b8082256484120dc0410ab2420870e0208310965843701024884b2a41b808114425950e1c0408620d2b086e02029106954837010128834aa1c380808c4196610dc0403220cb2906e0201510659438701009f003801c6c3) e10TLLR

set_option maxRecDepth 100000 in
private def e10TLRLLLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1026aea48acecc8662a642008420f2ac860436d0a1974362501b4842b9c213288554131da4d14086650932708c2a052d445764285130b8c0d421b0ba905b603a588dd1406c581b0eca8624155c0b8576413209a803e81414510a31092222680c4149) e10Z)
 (e10U 0xa9ba3b2a1b913209b012929a00884bb291a083ff41a1d590c841fa206d2ae86205040a17865432107ee41aa49bb10840f1615a11cc409a10a2cb086e204fd4496523874017a00e421ab38903a206a14d1d8409b6032f0c8a4620ce81687564321066e09c3b2129883bc03a195cd084186817a05111840ac8250620c41c8) (e10N e10Z
 (e10U 0xd518c58c94d91508408421d950c84339026ad2e684219d40b896732401cea03e41424850c302a4228681443085806b) e10Z))
 (e10U 0x75742746171653624553063223410108765421304f281b421ba908285261a10dc944144128d0a8e42609fc928754631024ea48bc29930a024622a1d95084c121906c90e6a420a14686487325105103232c3a109827f18a15d90c4093a8c2eb046c2809184a86745213048621b9942b0a02460aa151d884c121846e46b0c2809181a84567213048609e11504a1033809801a227) (e10N (e10N e10Z
 (e10U 0x7340534556562144321201630685742103c4c50c3b0a9a0160420e56118c4831b8a58450920c60c82c0831901502a06a) e10Z)
 (e10U 0xe2c62ac6aca860e82a064c844210ca64e2813950a9546271039c284a3c1932884ed131952085cc27404cd0486ae213a80e78342650196206e41424850c3808a150308260c9) e10Z))
 (e10U 0xd00f0ccae4848a70c8a8a66402e4620210ca86e402546098765431201ab01cb2ba190094c4865591cc804a6222d2a6e4820554946954821302924934aa39881130245e50c99440a4918f2a86c4024bc89795321640240433c32a11808a92161d950c48057906cb2e64820554646598421302923132cba1881130185d248d9440a4898eb268c4024bc49759231640240233b42291808a911619d14c480578870c8e42a604742676584230115012c32ba18900f108e1189c54c08e82ceac9046022a0158564731201e209c32a1b9080ec0361d950c8405080f825412838085070386) (e10N (e10N (e10N e10Z
 (e10U 0x2acae4ca6c8ca60284864042620f2864c2a17988a794356201a5c44bcaa189304bc20e19cd09442e108b0c6ea48217d425724386150be00d42310ba9859903a1d498d042a281b0aec862417580b876451320b2e03e05604510a308a4222580c4149) e10Z)
 (e10U 0xeeac0cea904caca488662086442212eac648211e10695674103276881b4aa39098444249e5518c409cf922f0ca862410d8837684351028f224bb241a88147c0a6119d4c481d10350e86ca40314c198765423108de0b42bb2189044004e1d94d084214017845412840ae0260460c4188) (e10N e10Z
 (e10U 0xcca6a86a82406684204218450322460c12c08a1a0540941282600c) e10Z))
 (e10U 0x26ce8c0e848a4cca60a62064842212ea82c046d51099571406326b882bcb118aa0332219a5490dc057c10aeb2c42086cd4616584071235f024c3ab2109835a0c9e1950c481ac862c8f024a60c28267865234105d012c338aa118351069e18950c41a78339058106406c8284540a8188) (e10N (e10N e10Z
 (e10U 0x2ca0339b2b19c291a108a010832cc218906671895e24c9007330c32ce6a842189043863745210c4811c2994ba08665072550dd884330033c049112424a2260851a05410a0ca) e10Z)
 (e10U 0x635854265034264273431512010956431720acc834baa19300d054164dd49810681206d08e6a2055d4a17863541209a641b2c993a08574131da0d09406b508ac8b0e64035cc3187645321098203e216044904b10b012829054129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLLLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x338931a932139ba2a928a218804a3b10a985dc41961cc85902f410ced286a20579449756824310baa076215048502b809413032026089) e10Z)
 (e10U 0xc08c84a2e6ac8a04a86c26420264108ca2e065116096874325108a902cbaa308193a944661908d4421820b12a64c28114c8a89642730189444c339aa09044e069a24d508421603381541283809412826046108) (e10N e10Z
 (e10U 0x115118d4558c8d408090c442611cd48073d8532ca7082059dc19895362401cf00ae09444c109302a4260681482181c06b) e10Z))
 (e10U 0xb19432b8a180b23b392992a2a1188043b2a190829c81a1d950c8054e40b2ec8a6420a710697645320153882ba9c321082d50e2151d8c840f48690a8ec6240a083285476310250418c3239a89029a0aa191cd44094d0530cae86420954268657432014aa12cb21ba89029a06a590dd44094d0332ca8e6420954169654732014aa0ae11484c0d02a046086207) (e10N (e10N e10Z
 (e10U 0x1aa2921b2aa0b93200910198843b299020e5110d9d2148c432a868ea70c428181832874621530c861343a130a9865305a1d94850c31180f8250528450c82c085188508320ca) e10Z)
 (e10U 0x155c101495958d90851080cc84425cd099442a621928c64e02b52d0993524071697282b24c19028d4a189ce0901946a008c8e4c30a6131c0e2745186039b406e414249101b8089150288680e9) e10Z))
 (e10U 0x4567576638414215732624533210100963547120422854b1aa3881211425a54dd048108924d2a6e8204844918675324103783232c3a18901a7189961d0c408d38c2b0e86c4208544c568437120400252b421b8812001261d9148c40cb08d0ec8a46026584585476321042a1a32a4398902000c99521cc40900062f08c4a6206582678462530132c12c3aa319081cc05a1d518c804e602af08a6c4207300e78453620139806e416043101b08a81502a7) (e10N (e10N (e10N e10Z
 (e10U 0x5641437643705633024251210682175304bfa489ac923b08608130c5a5c149302063905810a412c42a0520c40d00e06a) e10Z)
 (e10U 0x1d914550d9409010dc58940c8484c25d4c98502071152ea482c612a48685736214081c2942b90a3184a911a50dd948420c8710a8ec2460f603287564210390a18ca2b8b1183d80aa55d89040e428532a8e64c20fa82686573240181812c3b2a190839e08e1509d8c422b8350ec6a84032601987645321065209cb3a1a90832902e1d90c94420180f8154124428c82c086182228) e10Z)
 (e10U 0x2b20abab192b3b1a11a909908208032c1893a03c481a15908dc05abc0b30c62e480efd0a9654273016fa84c4b211a8831e21596520c805bd0a292a4ec260f1c1a8753642106ac0ccaa1c0b103a105a550dc9805d002ba0511183209218426046148) (e10N (e10N e10Z
 (e10U 0x747356405516434312032210865743210cc21334baa19086630961e54d0483318470ea6c84219b819867453120c8c09cbb21a9086460361d950c8432180f9051121428c22a085182580d00ea) e10Z)
 (e10U 0x29baa9332ba9a12301a190810884ba298b105af41a5d14c98069020b26ea4c08365d03786543120a5641b2c9ba0095ae145da10c94069688aca90e64036b4318765432109b403e216044904b40a412831034109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLLLL : E19B.Tree :=
  e10N e10TLRLLLLL (e10U 0x8ca8f28c0a6b02f0c626aec8448642200eca90206433e1276548102319f08cb2c219080cf4a2596108c4067a48d30a86420338c869854231019c623cc2288190ce309e6114408c67182f28ca62403108a79465310218844bca3289900c4219e51944c086210ae92ca62402484a74965310212424ba4b28990092119d25944c084908aead2862402e02a75694310217014bab4a09900b8099d5a504c085c04b0ac9240622e01a8564920131700cc2b2481188b805a15924084c5c02ba054106320818e0306) e10TLRLLLLR

set_option maxRecDepth 100000 in
private def e10TLRLLLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2619d54dd1594d0d0090c488404224c859502e610d2eca684215e485876354120af241cb42a19085cb11a59d50c842aa08b0ce8a624155043954736210b8e14caa3b189057c08e150dd8482e38330a8ce64215f015873654210b7203e81504250632092214640e0169) e10Z)
 (e10U 0x150da1519c984d1504dd58c4088041e50d948420b930f086c240afe0919834160257f044c2bb1920840b192559c8c502058c50aec64208e1c61857326410814264aba13009b8512619c90144dfb88b2ce6240a8e2c439537621408141942a3b1081b850c618dc85411c584b2c4e082a6fdc238543761027ca0ccb20b8129be204e18501d48df101b80d8114428d02a08510c228) (e10N e10Z
 (e10U 0x2ab0b230191a819211a2888621444c103302a2250681440a81600b) e10Z))
 (e10U 0x23c0b3bb23a11a93322a998819081083b4118aa02ba81a15890dc0551c0af0ca864205c203976281340570894b29b9200a0e44661950c840c0a06f2a86c402af48989634251057842bb4aa19081fe185da50d48415889292cea4260ad0328765432103a018cbab11a082b309a5d948d0413804af0ca6842061c236873541205660d43b1aa108294065a61148c41208270ec86a4207040b9783425104b803e8148450d0218610a8287) (e10N (e10N e10Z
 (e10U 0x32288231aa0818a9019aa11084c2a0831be426055260419cf210c5905810c28889148450a21480e04a) e10Z)
 (e10U 0x1d19d50949908d950d4804cc440255d0858c28620d2a8c42e0734505685732140a30513249ba9085131618e149c0528d8930ce64a8213340e8537164029de06e214448510b8094128320260e9) e10Z))
 (e10U 0x654467256417456312643532231010086543720137b04cb2b9a1009b3486558dd0804d9a22d086e4a206e8947943621503764934aa398811b9246250c99440d691912a86c40261089648732510374323a4b190a81bb189965d0c408dc8c309246ca206b44c85934620130824e09504a0e02141c00e1a7) (e10N (e10N (e10N e10Z
 (e10U 0x10eca4ac8c6aa66c4206048482210eca6482172c86876543210b2842c3a1b289059420e55d0d8842e08930ce6a82416c843854763210b8218cb1ba28905b208e1951cc842d902b2c8a6e4216c80d837654210b7403f0122451092a09221470130149) e10Z)
 (e10U 0x2a8b21b2ba1abbb12900a210990084ab91b0823de426558048dd1f1206b0c6e42092689174963251093a32324b990a849c18950e05d8822e058c90e6a204d4c298547206135ee12bb24180a937108d50c61d8818e838a904ec027174198462715036620ab23940829bcb04d51c06188e2681b8248318414d02a06410c1c8) e10Z)
 (e10U 0x29b29c329992aa1a3923102090880433990aa038c819e190c9405be40b28ca2e046e390998643251064282b4b9928a0388229a550dc80593112cb3086420e34708794523106f428c3b1aa090367069e18d508418a8338858114340a112826046148) (e10N (e10N e10Z
 (e10U 0x13329a8212bb1a28209899108429bb09206540ca4d5c589032a0558154124428c82c0861841283204a) e10Z)
 (e10U 0xac4a8ec8aa66c48a6206824402084ace3061666064857621309ef01c9b241280d6d4466195084c259a06d128a64214ccc1649852310a2030e4148490c4288510a41a01a0c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLLLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xa4ceca80668cc8a62486402a42108ea642c158503698543210bbe60b43a990a05ea20dda14c90425f88aca6502e816d8168657314209d603e09444a111320b0148250320c9) e10Z)
 (e10U 0x257576435465271456023413032105874301628e701cc320993844f40de550c9841ff10aa92650c211d44c7532864108e80e2c194b8a03b6069950e6040975832ec8704a02bc41548739105285609ca9a14300c2b035e50ca0186130178251128320941843084c168) (e10N e10Z
 (e10U 0x1c95151588d0514804c084c21d914c84345032f06ca4281a0c13986325410d0606f01244450a2889821468150430c206b) e10Z))
 (e10U 0xac8ae8a84868c6ec244aa40660220ec830046abaa119758310625d2914a411b8a82e8429a610c940573988c6b2e4820b98346847901255ca18a2bc893182e409a15825049d71833a05410632082906340a4108) (e10N (e10N e10Z
 (e10U 0x6560753463535613204421120895164302cac48cc3291820dff20e15cc985031b8958151130428d02828c1881901a06a) e10Z)
 (e10U 0x2674035362576413453451201209675240139d884cbb228189545415e58c9450280914f2c4806a358086768521430ac223605504910a320b0182160260a9) e10Z))
 (e10U 0xceab0e8ce4ca8c2a4086a6646840220ca86430e08f60684576231046a9842948209b23c485c9461900d1da3128a5006c28c91248752613046a642c492018b23c3049c55a010d1d930924a10c628c88c10985432647430f0128450a21440a816147) (e10N (e10N (e10N e10Z
 (e10U 0x5660456354635414302132210793561240c44494ba3101a8e2120e51d8c094710087a05111840cc2244889c02c01a06a) e10Z)
 (e10U 0x545163586725420047613021332108765324108484343b2992084182161d950c8420d1072cea684210904a96753421083024cb3aa118841a10e195d0c842120650cae864210603186572431083411c3b2a19084230721d950c842560350eca86421064199675423109580b4b3aa11884190565d950c8420e0270cae486212b00e86572431083206c3ab1a10841c02e55d8c90420e00f8151128448c8288941c0268) e10Z)
 (e10U 0xe90900c84a4886c6e4c6a4a26220108ce62a40fba068734516027db02bc32a081936b80e51d8d4481f72152e86ac204fb5099856401326d681b4ba1a89033b22a251cc54819d90d0d2682a04f90457639451027c814c3b2a19082fe02e5d5908c417f00f88541243809212231038188) (e10N (e10N e10Z
 (e10U 0x23b28339b093229a98109a10834aa1c100e6a225964d0a0430188da05210540ac2250819c02c06804a) e10Z)
 (e10U 0x161d8d5d1958c950d00d0848044259d4c9042d7a0d2cea648034ed05697342510a884334ba99200ccf2155a50e0806da892ca930640344c31567492301b120ae215048901b10b01a0160340e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLLLR : E19B.Tree :=
  e10N e10TLRLLLRL (e10U 0xdd8d9d9500d50c6059895c48d51080482190dc854093c250e4a620c848a0396473251024e924b91a8b02122415e590d484093190f2ca84206494c178432651018a464c211b0a80c5229e4951840c7d912f28642ca0324867925416031ea42c492288318f520e11d8d4840920d128e6ca2404905885732610423224ba941b20090a0b254dc985005b8550cae4286043c2685327641016e0e4a91c302090a06a5949c4d008782d0ce42a8603900e87154630212206cb8a2b01909102e1d9500c848700f8454122320a1062326) e10TLRLLLRR

set_option maxRecDepth 100000 in
private def e10TLRLLL : E19B.Tree :=
  e10N e10TLRLLLL (e10U 0xaf040ceae6a88e6c4ca02a8c64802e62420a8c650e201ca0c9854310620e2c14c2a18813071606550dc9840352290a86e20c4191128543710260c888ca2980bb106341a514c05c9831a0ab28e6c4201a8a85847301620c8512c23980930642852540dc5883191492a06e24c18c895497632100e0382a438903186f189521c480d8378c28b02e04c61bc524581702360de28b21c3a9080390e118de094401c868a870e20c4158325438710260ac18c1ab932080510b1cd20581482e054e6902c04a1702945381076207613229c0839303b094e149d184028838a8630e0c40ec1a5431870260760c9ba0c032905c058dd06018942e02aa9042ec6017c0e5482176030be06e4148406a4188445) e10TLRLLLR

set_option maxRecDepth 100000 in
private def e10TLRLLRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xa8c62a4e6caac2e468082446200f0ca8460350485986542031af441bb42a1180d7a1165a15080c6a0886ca930642172038754962103b4a18c2b39a0815be0a6194dd040aa38330cea684034700d976534021a3805e03444a112320a42447002c149) e10Z)
 (e10U 0x190d919155885cdc5c094cc4908401e590d44820d11512a68c403038898765423107ae41bb49a920841815259d14c8060b8a32e6ca480302034876543120722194ba329900bfc0c6151c98c41ca8590cea68240eb42a97463520170614c3b290a1834209a1d950c841910470ea4c6820f441687635421070a09c3b11aa0837703a19cd14841b90179050921430c8290829c0228) (e10N e10Z
 (e10U 0xaccac8ca28660284a640420e87242ca19e426954376210cf00ce05424a114310b0228581062508a04b) e10Z))
 (e10U 0x30292c322a9a3b39a9318b92092180843a118b2829b81a1d508418cb94072c8a6e204a890959476321054e5842c9b10a018c1499651c840cb50a2eb284c2607dc4a65943710251a24c34990aa025e11a5a108414d1a8872a8ec4260a38326548731024bc18cb2410a9829f09a595c8410cc28472ea6c20848c81387543612046005e2160450c12c042838207) (e10N (e10N e10Z
 (e10U 0x3aa292132ba289320099019883ac1b10a063914a1d94c8107150870c8e4a6218fc2c874621530c5213439930aa063d05a1d94850c30980f8250524460c82c085188508320ca) e10Z)
 (e10U 0xaacee0aa486ac8c8668624422012c8a6e2413910a9563471029ca84bcaa1318850423164d91c40a80912ca70e482141834758624310982076416043102b20a2144340260c9) e10Z))
 (e10U 0xad0c8a068ae50caa86e28c6462440210c46e208a5ca118251037462e302caa39b1081704a161cc90580b798512c24608a5b8c17832160542da44ac8a11bb016c21a24914184cb590aa70e284c05a8626487120352d230a9c8ba13016814a520dc0854b38a2c46e102a8598299230681542ca0ce8150414c8206260681c7) (e10N (e10N (e10N e10Z
 (e10U 0xe0a6c286c4a42884ac8a26426012ea642c816e906975342610bd082cab9920b05e840de1948c50291106ed0a6482148845876543210be203e416042905320a4148310320c9) e10Z)
 (e10U 0x283a818a92b21b108a322a191081842a1938b049182a11d49840e34c1308ae204c71a6039543726109228a4a3ab1009c69446515c0588e34a0b0ec8a46212401595764213065409c2bb1218832a0365d90944c248017c04a11229091130430c2148) e10Z)
 (e10U 0xb80aba8a23121b9911ab1329a008433a18a8137481611d84814db9c072e86ca420db11895846120365688ca2b0b811ae942625944810db8106cf264a820ce84c3785641026c40cbb42a09182fd04de19490c417c81b90511283808312830854148) (e10N (e10N e10Z
 (e10U 0x32329ab1139a0b28901819208421b8932865909a4d05c99432c82d8250528450d02848c1881881a04a) e10Z)
 (e10U 0x747643465286513253302420110796435210b0c463c321a908585225e15908c428410acb08e426161052649583201aee28baa41b0905810a9d1a14c842818530ae6c84215980e8475632109c806e41414890c320a420670068129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLLRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x159d0598c820d9cdd50d054808415e60c9042f68c8b12864c0375445784932610baa1360950490e02504a0a418816069) e10Z)
 (e10U 0x18501d949d084dd189154c8d44c041d60c8590230c0cb0c864e030fa059754362018a884cc3a1930844b4159e50d48422e892eca528260f8c1a6853742105fc0cbb4940a18465059a5cd490417582b9051128320a118816046128) (e10N e10Z
 (e10U 0x2a0b00b33a2989922990108321cc39086760e21d950840f42062d0ae48207a1c29958274103d0e0ce034849112310b0228609442901c08b) e10Z))
 (e10U 0x14d5d50dca109d5959d90840d084c4021909cc5416c2250c486e2a0b610a6873425105b062341b922882d8291960c9d04162098ace470280b104a65843710255224bb4290a181dc11a19d4c50093988acf0a620847c0436538724105881a2b13c18a02c40c99521cc40954862ecb024860770268657134024e612b3ac098211f008d9c8614d00ee02cec630a8047c0156831750424e609b3892c1a01dc039d84d61008f801ad026ae0849cc0b87654321037a03e09414a114302b01302e7) (e10N (e10N e10Z
 (e10U 0x1914d5d905c9158c108cc844025610858c32d88d2ce86a2418f043854736210c1e14c32ba190865808e5951cc843088278158112430d02908a114428e00aa) e10Z)
 (e10U 0x565756257634332405032142110946385021ab488cb9b12280d17414e5521840a6c122f2c6480a34ac83269438510a602623cb192884d211595e0c8502ac8466842b0ec13e00e85746312096603e056042904b10b014829070129) e10Z))
 (e10U 0x17624750473565434017165203213208765413203a503343a0a9019d2815da05500c8e94072ea84c6028650c97651430230282acb932009a19245a5c51408cc0906eb2c8426086462769451230302233b24299082200e1d6118c048e80630eac682407402a86754302130011ac39a31009d00719e0d50408c002af0c86a4206000e8765432102f603e41444a0e022452092227) (e10N (e10N (e10N e10Z
 (e10U 0x2a0c4c86aa82c4664a02846210eca8426185483849652103c3030b921c30a8617069cc92059430b02d8251121460a4244889a05201a08a) e10Z)
 (e10U 0x32093b21c0322ba9a28810190990843b29920842281a1d94c9005f4c0b0eca86420e760395463820182484cab3a190836940d65920c80609122b2ec68420da4836598432109583132cc21900c191859e4d508422f886ec728a42117c2374569321093c0aa3b29c90849e0361d950c8420100fc0491182a092188540341c8) e10Z)
 (e10U 0xec2e8caa68c4824a6ca06862440212ec648a02f0d055963721407b4493caa31881387245965cd0841ee0d0cb0e82046c2c6156901732474624c3239289832f0aa1d18d440983852f0ca64820cc4258452761307780d43a1b288130d065da0d49041e102b8454128406e02604608c188) (e10N (e10N e10Z
 (e10U 0x32a3281a3292118a1a91018883c2190b2867021a24d1481871d1078454121428e0244889303201a04a) e10Z)
 (e10U 0xee8caa6c86a4c64a08862440220f0a64c28153c8a974536201a0e44bc31a8120cbc20e15d90c842da0c30ce684a036b045843276510ae80e42a38b19059903a1d1894c068081b0ae8c62415840b8765413209a003e09484911138094222520a4149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLLRL : E19B.Tree :=
  e10N e10TLRLLRLL (e10U 0x32a2b20b993b29aa033891b2a018091084b2141a880ef4525952080c4772252ca9040263b9119546381201da854aa31c0810ed426594c91c407120d2ca648e02389056948235101de5234ac210188ee289a5610804c77142b286d02403b48a5943681021da44b4a91a3880e2219a548d1c047110a872cb02403b04a4396581021d824bb4a192880b5119da50c94045a88ac4728ea203ac266239475011d612931a4ba880eb05898d25d4047582bc041901ac0680702c6) e10TLRLLRLR

set_option maxRecDepth 100000 in
private def e10TLRLLRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x30a30292b2399a12b111aa1808839c10a032d8a80e60c905816c520ab30e86421768e08647532109b203e41424a0c4284488921a054089) e10Z)
 (e10U 0x864ca8eae620a864c88c4ca0642210ec86420b0d3015439872108661c41a4b90a83a00c8dd260481619062c8724ea20e802c64791802586414ab9c90420bbb09990c26085618833504910a320b021442886108) (e10N e10Z
 (e10U 0xa48ca8a8ce6a80626024241290c2a6419dc68478056213d022c6215048306310a2244611221a01604b) e10Z))
 (e10U 0xac8ee6c248ea8ec4ca66a40262084212e64a2c808290697321460539a82cb90b182a2a640de4c95850167914f2a4c2086ad8837583641205842c3439a92082a7151d60d88050ff0a2ed064a802a944c867435120562253439a8a10196119a1d04940cc088b0ce8a60427b04378465231059c1a4323a98812cc0c5e15904c80ed84d0eac28604a542586573401256411c39932a082bc071e1058940d3b02b0e84ac6209cc0e87536421047203e814242504b20941c02c7) (e10N (e10N e10Z
 (e10U 0xca4caca8a8668428046604221128c640a388c83749526130c9e2539ca28130e0010dd48e18502fe035845213040ce0244889502a01a08a) e10Z)
 (e10U 0x15d95149590c8d41905008cc8442558c9c50298a152a6c4e2094bd09649832510a6a3231c12038ad3311594a4c1d065804cb0842ec614b00e5724186039c606e414249101b808a150290620e9) e10Z))
 (e10U 0x8c2a90860c82a04cea4ca4e80466220ea9046c207ee246758421033f510cba2c18811f9445a4c91c540ed9148f2704c027e0546593721403ee292bca410819f6145d64c98500db894af247020867c49859213640332233b4a1902897f10dd4e098500fa854ae72902047d02995381264038e133b2c2101899c08dd4860d900f982ccea90406266c1376413825032805e0560430b02185810a247) (e10N (e10N (e10N e10Z
 (e10U 0x2b21a1a809bb212831a12890834ba90a01dfd30551a1c840eff8639052122412c42a0520c40d00e04a) e10Z)
 (e10U 0x69467235646345785130341202109654137207fe834aa309381c9941655d9040c97c206b2c82e4612648a6945173027fe44acb3a0091af820d5e104d80a5208aea902c6412902a8673541208ea0d439ab2100bcc065e14d89041e602cd06ea28051d41587654321069c09c33a9218843002da15c8d0061800fc048510c18a4260681481e8) e10Z)
 (e10U 0x8ec60ec606a8ec4a284ca42082460ed0842a60eba0686753240175302cc32128983ae42a5d94d0805d4a12f2ca82064d849179850143273442c34aa0099361145a254104c9cd0938851130340a218411838108) (e10N (e10N e10Z
 (e10U 0x7474125665036422354031210679421530c222333ca98a0161a115da44d014b34886ecb08206586423654287310cbe0e3b1a40a9064c05a1d950c8430100f8250524460b0222851a0521120ea) e10Z)
 (e10U 0xe04ca68ae4ce86426aac84260210eca6284160906695742130b2a5132ca3918859515151e0984c2cd854ae850c62166c1c687435210a92076114248518320b0190128260c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLLRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x5547073364256654123421201308675423109e682c3b21a810de840de5914c8067990af0c6a804376083768543120bce21e215048905310b01a0130320a9) e10Z)
 (e10U 0x145d949d0dc59018d48d510c8408425d4c918063f20af2a468c031f88567943520190424c31baa10847f0e19521c8c41dd068ca90e42611a8328746531025d818baa41309847d0aa1d18d44098d052ecb0648030b4255742861308fa0d3c21b288131a0659d4e090061682b8854106406c42c06808c1a8) (e10N e10Z
 (e10U 0x322b9302b8a1a9a13098108605424c10c29092222681444480e00b) e10Z))
 (e10U 0x6527436473575246120633254011085243716063e852c2139b0831f251521cc9841890c88af0462c0c486265873210460a30aa411bb08319131160c9c581808948d064e02abdc495438726106021a2294398b03190c990e1c84157b863905810c40ca820a54106168) (e10N (e10N e10Z
 (e10U 0x2233ab13222a9a1118819008834c2190a8648309e60850c1724182f208462cb8ac83809241365c5621b22cc1081e5e0c5d148660c32f01d424c109412c82909120a540a80ca) e10Z)
 (e10U 0x29ab032a1a9329b8090219120884aa1b90b054244a4d50805da8b2069046a2e0d59c85649237510aac26328993c204e30390c49a1c166d01a2a84700cf3bc0b31482067596c03e11414430a38092130310a2109) e10Z))
 (e10U 0x65156737756344725352031642012106731582044e704cba2c1881272445a560c8501389448f2704c029c0546594721304de292bca41081a5e146164c9c500dd894cf22506088d0498593126404ac233b429882116210dd4e49850131054ae72902049b8297539216404c2133b2c190209c208dd44a4d9013702cce8b040625ac1387514623045e05e0560460b02184c10a227) (e10N (e10N (e10N e10Z
 (e10U 0xcaa488464a68ec286a0064220f068c42a188892974623051c5a41c2b4a188162a185cc9218543160358450921460e0244889502a01a08a) e10Z)
 (e10U 0x57646565453643510330412221082346107599101cab990b024c7415649d0c21a5b9068a7304c213183492478105398a03e2150488e0244460a2148340a9) e10Z)
 (e10U 0xce86ea8ceac6aa80602c404248260ec87042a0fb21254768210376308c3aa01930bca80e5610c9841fe2892a8e40c26ef9055948362107f8542cba13009bbe22558ca5d041c8038c72b08204b98193659814025cc0ac3b2c88192fc04e1d9490c41a001bc049112260851a0430c2188) (e10N (e10N e10Z
 (e10U 0x82e4c6e4ac0a688c064a64221905810a414c8290520c40c80e00a) e10Z)
 (e10U 0x872664354746235135451213200865732410b72834b23a91884b8415a14dc9042dc90cd28ae46212e08554876231098822e215048506310b01a01a0160a9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLLRR : E19B.Tree :=
  e10N e10TLRLLRRL (e10U 0xeb00ca8eaa842c6c2aec2680486640240f0a64c8204b60c87342601527f04c3b190a82132816614d8900496a292e68c40a24fd12976312540264833c9a1083294820dda5504c80a28e10d2a28604514686983542102062c33c1a892011214a1e4d448105a0a2cf262a4802d04a97831520422424c33a9082191a10e18dd500849b870f0ac846204bc3498562430125e163cb12a1880fb071e0c994500520353064ac208290197862514302180b44b128a018af0561c994410c76826f2c42a8602bc0e98621540321806cb930a81a0ed02e1d94410c88c80fa05211131090988386) e10TLRLLRRR

set_option maxRecDepth 100000 in
private def e10TLRLLR : E19B.Tree :=
  e10N e10TLRLLRL (e10U 0x22c2a1a9ba323b10833a99322939809008842a1938b008b82a1d50d840843c130ae8206c421e039543726101168a4baa3180908744655d0058c843a0af2ca86420234e087654321011860bc231928808529261188c540429450eac862041c4a18763215401104343b2192880792165d908c5403c906e90ca26402147094861523010a3442bb0821907118619cd50840440b10ce8a26401e4519674152300f224c39b2a1080620e210dd8944034869286ec42a01303287654321008018c21b9328804c0b250dc98540348552eca68240100298376215400c413433a90a1804009659d448d00200470e64ca8201d41c9732561400ea0d43b1aa1080610660dc9059403a82d0ec6a48201a01597635214008e09c9b90a2b007503a1d8c950402381b2ec64a2801a00b8673215400c203e4148488c4284505) e10TLRLLRR

set_option maxRecDepth 100000 in
private def e10TLRLL : E19B.Tree :=
  e10N e10TLRLLL (e10U 0x2b81c1a40b9b212b2a093c341ba0a9b10108043aa319080338621d5188c40174290ea8c42600ba1287546210305d08aa439318802e831521c984c017414a90e4c2060ba098765432100370343b2a190081b8161d950c0840dc072cb0648200c924965832140064914b2c1908203248655d8d0840182192aec682400c10a95763410206084cbb2a190802341a5d950c80411a0b2eca8604208d036985324100646234c2990a0032309a614c841019182b2ce684200c08c596734120060452cb39a081030225e5590c8401190cf2ac8640208c8579564302104641bb4aa1908030151da550c480180a4ed2a862040c0516597342100462332cb9a100823115965cd008411886ceb2864200c0346759431200601933aca18810300c559e4d08401184cacf26840208c2556793402104611c3b2a190802a0721d950c480150350eca862040a8198765432100400b43b2a19008200561d950c08410026cb0e684200800e65873420104006b2c39a01082002e1d950c8400c00fa0540c80d0644) e10TLRLLR

set_option maxRecDepth 100000 in
private def e10TLRLRLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x115d194618d194dc8544c8010841e50c85942be10cf286a4c03690857954321609f441b241ba9085c716219d0d4482b98930cae8462146825752386140b8c0d42310ba9856603a1d498d042bf81b0eac862414300b86745132097203e05604510a310a2222580c4169) e10Z)
 (e10U 0x3575616754232654614234012310078564231067f0343b2a189030d80e5d5908c41e220d2cea86240cdd0369845310282860bcab218903a620d90e614842078710c728a402f80298453961207c20d4bb29a10836803a1d950c841b28179051128320a41483102a168) (e10N e10Z
 (e10U 0x76045631564345233022110854921630cec13641414890c3808a2145810a3408602b) e10Z))
 (e10U 0x467465654576232864174250213310076483120553110c309a1382a978165a10c85414c2852c628e4a0a5d0a5682731404ac293ac9418821901455a4c49d014988d2d0642e08a484569731205448021b294c09a01900ca58a1c4c112b062ac704e280a482a86391720452614c49b88122a4008e1cc984150b9826f0624c0a85980b9813206452cc03e2141490c0a4870038227) (e10N (e10N e10Z
 (e10U 0x6547360456223454152213010983462051c7441bac2190b062e10e195d048c305047905112840ce0222851603201a06a) e10Z)
 (e10U 0x3123bb19ba2ab21a80aa190090841a3ab0814fb4865d89140c669a0692ae6c02535ca17842365019a042ab49ba0814fa145d20c994067c88aeac6328413e00e8765432109ee03e814844904b108a18434064109) e10Z))
 (e10U 0x29821a9b40811bc1a33b832a0a920910843b2a190815fc0a1d950c804afe030eca8642051e0397563421028e81b4a1c390815e2621d5188c409b1250ea8c46024d89197452631026c454ba2931809362265d4d098406d90d2ea684c0236c8587654321017c41b24c1938815e19215d90c8409b0c50aec864024d8619574362101b6254aba1b1008db12651c94d8409b08d28e4a6c024d84586745231017c21c2a3b19080db0ca151d8c8046d863084e6ac204d82684273560126c12cb23929880be08e090dd94409b0350486eca024d81994627351017c09c2131ba880be02e090d95c405f00f604510a340a82183c6) (e10N (e10N (e10N e10Z
 (e10U 0x744723062616345235654132010876543210ba441c33a299085d210e151d8c842e904708ace642174813865437210be805e11484c103340a820a640700a9) e10Z)
 (e10U 0x71074755365435412603240163210965731420902834bab218903f740da55c4d0824090cf2ac68240fdc8376854321090421b29cba10848a0e1d5258c40a41862ae926c20520c298743652108d80e43a1b28903ba06a1d0d9440a350330c8ea46210f01687564321074c09b4239298843c039e158d0841d3017845211140ad02a0640c81e8) (e10N e10Z
 (e10U 0x8888acca82406064264208a642f121a3c0e342519708d1e06a9218c03ce8f02c8d504261f4780f8250324444c12828c1504a0c82906208c) e10Z))
 (e10U 0x23b2b21b2a1bb2993a128981108802c31893a036e81a19508dc05b6c0b2d0a86402d7141694835210698543caa13180b1e2255a520c805af8a2ea870c240d9c1a85437620162a0cbca140b1836a05a5d0d894057982b84521303089818426046148) (e10N (e10N e10Z
 (e10U 0x5253765236516444023130210694523710cd243324994280e561259524e080734053905810540ac42a0819603203806a) e10Z)
 (e10U 0xa8caa6e84cc46e6a8248600242126c90a4035f911873625041afa81b4ac1920857c2916520d804a88942f0c648a0359c85369428150ae8252bcb190a057010dcda0914069404aea48306c15e00e87654321099a03e09414c104b80941302a064149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLRLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1d8c11d5d95d0cd9049504c8084195e10c482f5444b12864e032d845542398601bc20e60948490e0250520a418816069) e10Z)
 (e10U 0x8cae68ece64ca808c682464042a210ce42680b163016984321508b0612a1c3b010c490e24d1e0188624868c8730204ab90313596078128921624a834389449070d9c4225497201d4849111308b02244488a108) (e10N e10Z
 (e10U 0x1511851cd914c4c814c8084121a45408f3f0532cae42807a1425947165203d000ce034249118310b0228609442901c06b) e10Z))
 (e10U 0x70157642843613452305764235201108653427105b3034329a1380abf815e1950c840eec072d0a68402b61419765432103b681bcaa1b100a0f225e590c94415490aed28a6420b30517439652105ac1c2c24b10982b50ca191d4c804e48628eb24c260ad02a8547362013a014ac3490a182b309a195cc9040e404af0ca864206b4238643752105660d42a1bb100a70065e1914c840ec826d0e86a4206ec0b8764325104c403e11484c0d0228610982a7) (e10N (e10N e10Z
 (e10U 0x239aaa3031321a1b0a900990842a1b90b0658449610c9d8432c1198250530430d02906804c0a81604a) e10Z)
 (e10U 0x776453567545436203324102110896432501a7042bca329018d4a20dd619084c2a1086e8b04c62154c2c964835102a1614c2b3a11884b50961509d8c42990392ce84a6033cc0d875643120a5e05e414849103310a222270064129) e10Z))
 (e10U 0x23b2a3a9a0b2121b0b38aa9190801903b21c10a821d849d9520840d0e4230ea8642c06ca03964732510430924b2c21081a0c485a5d0d48410c190d30a82406830c19672351403c4253b4190aa01a511a5d91484c0b6886ce704a2806942a6927315403c4133ca32891816d08e5cca14500c4834f24702a806241698546213031009e11424c0c12a05801a207) (e10N (e10N (e10N e10Z
 (e10U 0x7651645364535432013042210873426159c1cc092409cbb2e0e130c49e1525b07065905810a2848c148450a21480e06a) e10Z)
 (e10U 0xead02eca848a66ac426808642420128e6c2a412b10686754231083a82c3b2a19083d440da1d508c425090cd0ea84620d288578564321069841bb4a9a108421129da54d080604092eb08c4620eb44354687231095418bb2c219083df08dd9520c842558330eac864212980e8756432107a006c3ab219083f002dd61188c422b00f8458112424c82c0540a8208) e10Z)
 (e10U 0xec0aecca84d086e62a86484a620210c8e62a40dba0683745160274b02b43aa081931280e5916084c1e9a252eca82064de90369734510277a44b4c1a0a813092159e50d4481c0894cf3062840cbc4673694510279a14c3b2a190837902e1d5908c417580f84521303809214428838188) (e10N (e10N e10Z
 (e10U 0x12286d08e8ec60a66a42804420cb12642819bc62876543210cda30cc28a193066d10de4590c94336846ea65128219bc1c974365120cda0cbc21a8b1066d056250c594833681bc049112424a2260851a05410c10a) e10Z)
 (e10U 0x845702476330645463032121510895462130b46493c21b0902d75245d64c99006b7898eb264c2096b0498632754019c80e49b23a89055d06a14c9d8412ab83306c4e0a8344016874316520960076116046102b08a8206540c4129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLRLL : E19B.Tree :=
  e10N e10TLRLRLLL (e10U 0x8cae707048af0a28ca28e424ec64260010a86ec42033d18864371052184894321b88128c244619d0d4840552190ae64c08232d0a85732601419684c39b28a100bb41a1cd9450085da0ab08e6c42033ca8684731052184513423988128c2285a1cd1484055118b0e46c08232c8a58723601419644bc1ab0a100bb219e0d5850085d90acb0e64082358626587320141ac30ab41b90208d61495a0dc80506b0a2ed0a82640354467685413021aa22b22c138188c70a991609c04c638528ca50e06231c1a46528701318e0cc3b2a19080c603a1d950c8046301b9052124406e0068386) e10TLRLRLLR

set_option maxRecDepth 100000 in
private def e10TLRLRLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x443665424384267501103225310549836210b9c3421c12b80b5d1124d0a15c186e88550ca42e86157c0e682517403abe06e416043101b10a2148290620a9) e10Z)
 (e10U 0x12ae24ca830c4668ea46c8860204210aec846210850685764231081082c3aa3190838d40d619d08c421090cb0ce846210208578456321071a41bb42a1908421129da150c84204092a90ec4620e34436758432108421533ac219084080a515e188c41c6846eca9064210581954768231082c0ac3aa319083f102d521d88c41f880f9058109418c42a0580c8208) (e10N e10Z
 (e10U 0xec682c66caa8a06440228412a84ec6219fc1c876354210cfa0ce414448909308a8214609603400e04b) e10Z))
 (e10U 0xe90a8ee8cac60c6482ac642a64224010e86c42a0b16128754632104fd08c3990aa3026680e5d18c944162a492eac862409f9219731256404cc82bcb21a9082c5321e59504c813f182f2264ca809988987643521051624c3b2192881771165d8d08540bb886f08c6a4205dc2978463251051612bc9b2092817708e610d94480bb8331268c2a405dc1598436215051609e11424c0c12a05801c247) (e10N (e10N e10Z
 (e10U 0xee80c6c4a2c84a8864246a200f2b08620592ca1984250361c0841c23b29018e4410dc916184c325035a05211440cc2244889903801a08a) e10Z)
 (e10U 0x3b0339ab2a33a10a922990901883c29930a0507229e150858c28910d2ae624c813ec46843765210a3c1c4a293b09852006a55c99040e8a033284ae2c6139416965371402a320ae054849112340a821860846109) e10Z))
 (e10U 0x32832b9ababa0b1320a11a918a1900843a90a3181dc81a1d885410cd24072ca8e2406775118936251403a2513ca9320981cc249925cd4840eb8d0eb2c4628062c6256974120335a30ab491ba081c91315e48d8410b7892ed2248a606f8468672150432dc21b423928819680a61d58d0480b1046b084ec20670c1987536421038409e41444a0e021442868207) (e10N (e10N (e10N e10Z
 (e10U 0x4321b3ab13b09aa02981921208843b2192885c31165cd950842e38710e64ca8216a81c976254130bcc0d4c32a19085120661cc985502a882d0eca8462167415976542130a6809c3990b2a05b2039e19490c42a801b2eca482613ec0b875621430bc603e114848512308a824464142189) e10Z)
 (e10U 0x870c8a0ae4eca08684c26064a42212cae48261281228765432107c481b4baa1081ca0305e158d0805f1106a90c4e207270494568721309381943193aa0846c071950e1c48197834ac68f0204cbc198573614208b80b431a38a8135105619d50c841cc826d0862ea40d440e5837164028b806b42b9a100b9902e1d94c90419980f8452121442c22a0540c8208) e10Z)
 (e10U 0xc2ae2c04ca86c844e6a68680a42210ce6a4280e4e1278635210471d08cbb192a083934325a0c94051c721312e8204a6e38a26980142537264533ca00a91b8e191e2410548dc98a99050924320a11821c00e108) (e10N (e10N e10Z
 (e10U 0xaaace6ca806882a8640246420d30a462819acc2798251304cd660bc82190b2e2120e01d0c85970d887a054108c14c824482918340a808a) e10Z)
 (e10U 0x426074565052634635301214210843271650b42834b3a10a81da0415e189504c2b0114f0c4a286162c86768425130a8a256115048909320b0182118380a9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLRLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x370552726447324135245136010875326410be4864322938985dc42a1188c1d46f420c90e64ca217c40e4873265019be06e214249111380909502a0260a9) e10Z)
 (e10U 0x1c3bb2a812399231b289212298088343a9920843f81a195d0c482144072f0a648210fd0695674312085081bcab2189042f20e16590c482178868ed2506211dc2c75493610280c14c3b29a10847403a1d94d0481db8178851130340a41881902a148) (e10N e10Z
 (e10U 0xcc8c2aac84a604682486020ea9270403a1829764289301cea0ce214149112302b0214581182a08604b) e10Z))
 (e10U 0x1595d14090c95d185c95890cc04411da0c814589c450c8e2460ac4a219453762106228c4a41938a830c429a610c940588188c6b2e4820c3c3469478012561c18c2b4813a0af2098d5c2584917a033a05210634082906340a4128) (e10N (e10N e10Z
 (e10U 0x7545405513766434312032210875643210cae1c43ab1209863b0aa55c990c431d8390ec42a86181c0e697514302cb806c3c8aa01965c02e1d9500c871500f8452121448c22c089190508a20ea) e10Z)
 (e10U 0x199041915d099491440084cc84c259cd09442b320d2cea6480339105698354120a9e6134c2a1900d1e30595260c80684062eca924603574157546392109ac06e41424a101b20a4150320340e9) e10Z))
 (e10U 0x65186527465053477532634243210108435217064b302ac239b1082552a22518840d51a942d2846e2a09588a6952471034a644bca918b0224a215521d8c8412a8e1092c2406a8d4616492731504ac2932c93a081a53145d6484d8112508aca70e20488e83163581702447414e4148490e0206130381a7) (e10N (e10N (e10N e10Z
 (e10U 0x7457464345135265320132010974623051c5041b2428b918625129d218c81470d887a050914424c4244889c02a01a06a) e10Z)
 (e10U 0x735656365104716453013221420965327401970864a9b238814bb425a55d0840e5e9426ea50c8033001c578624310962076814446102b2091188340260a9) e10Z)
 (e10U 0x268d042ce4a6a8286ec4aa4c62800d0ea64820fc2066875324017e102cbc2992083f041a5e14c9005f820af2ca68420fc08a7965342017e044c34a9a1083f012a1a54d0805f80938452130340a818816026108) (e10N (e10N e10Z
 (e10U 0x312b328a2b11a2a191098083b492298865411a1a4950c072a08b8251128444c8290909c04183804a) e10Z)
 (e10U 0x3924231b3a822a31a90190899084aa3193885bc41a15d90c84272206b2c86e4216f08a5867423109c841b2cc21908587189966090c06d30c2ed0a864213004367584231098011f012245109290981a05201a109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLRLR : E19B.Tree :=
  e10N e10TLRLRLRL (e10U 0x76845067214537136420574605332112083215476027703432a391808c781619149c0c463c072cea862044c54196573401226290ac21bb10812c261a54dc850090924d0a8e6204448916935274102424634229b809112225e54d850808b90cf0ca864202688578563412013441b2429b9081381319214dc0489a092ed08a46204744676845230121422c33a9a0900a810d9161cc4809c064c8b0e62044d03176482513023a13432ba19080a8095d920940c4850470a86ec420494198543761201ea09c29a339080f5036150dd88407280fc04a114228851c0366) e10TLRLRLRR

set_option maxRecDepth 100000 in
private def e10TLRLRL : E19B.Tree :=
  e10N e10TLRLRLL (e10U 0x11a5d09619e05144d1d0c958806194c4c8021d94c90043d40b0eca640821ea038763542100fa8c4baa3118806c4525d51884c0362250ec8a6204115119574263100d8864aba1309806c42a19d0d440822a132eca64802155059765320410aa81b4a39a90807f2a1a55d0840c3b142d0e84a6201f88c6874251300fc45343a1a88106b225e194c90043210af0ca64082190836497532100fe3832cb920818761859e1148c403f0a8cf08a42601f8526784531020d628bb4291a00864115da148c10432086a870ec4201b8387648521030b018ba34128818580a5a1cd5084033838d0e6a824019c1a6873541020880cc3b2a11880560561d95084c02b0270cea486201580d8675241300ac05e4148490e004c465) e10TLRLRLR

set_option maxRecDepth 100000 in
private def e10TLRLRRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xc8ea24ea64ec8ac2460628462010eca6482161c86796532401aec42c3b2a190859520e5610d8482c20952cea8642147843754863120b0819432b9a10851e08e1591c8c42a882d2a8c4e6215440e876543210a3e03e05444a112320a225070032149) e10Z)
 (e10U 0x158dd85550c918d855c8910c4084025d90d4481ea2152ea86c204f610995671043274681bcab10a183f5219e1950c8419a906ed28a4621074546784531027b428bb2429900bf50c5d920d4805990530eac84620f041678654321066c09c3b292188330039a1d4d084195817885412440ae02484c0c41a8) (e10N e10Z
 (e10U 0x322aa331a00aa9a101190883a2c13009e780a651608580f3d04b2c850e2079f019476381052cf409e2140c9111340a0a184a1143808c08b) e10Z))
 (e10U 0x647562673852764503243651302411086437210555d08c31a09382aad816590dc4941572252c682e4a0ab50a658713240380314ac3891821c01855a08dc501468950b264e20870c49659321740386234b4118b8228d115a60c8415117086ac70e42809b8329638712044dc18c31b810aa18808de5498410d2d026f0642c0a85f80b9832106452fc03e8141450c0a4868038227) (e10N (e10N e10Z
 (e10U 0x150d5d518dd518c4d080084841e4c918543209152e68a20c590083659184203c7c28c13a8983261310e5519c840f1906380d4124424e02448c1283201a0aa) e10Z)
 (e10U 0x1a19d5c8c190d94510d4c81084421908c5d4282a0d2a8c62e053c505685732140a22512a41bb108513161960c9d04276898d0486ea214380e87342650199c06e21444851238094128308260e9) e10Z))
 (e10U 0xcaeceaa28c6ce64a480a68c46480221064c82e0a64a059543762102f08c2c239b10818c2a1a4e104940c0144d28ea24065eca179512603430a44bc9a28b0117e21592608c540c88c4eb2c64028628616493721503322932c239081998145d6480d850ca08ac6b04e028584296543871022d60ce4148490e02061a01c1c7) (e10N (e10N (e10N e10Z
 (e10U 0x516573565622361403342120410785632140b5a41cb3a19280cfc115d8e095042a9858ead06842135429764832501bb412c3b18aa105af03a1d8c95006ec01b0aec862413a40b865741320b9a03e41444850a308a422270064129) e10Z)
 (e10U 0x33a83c329aa21ab3a1b0921910880423288391b668161158049cdb340728cae4206d99119456270136cc84ba49930a8496129d0e5894424b0690ce6a48212341585674213060409c2bb1218830203618dc9450246817c04a11428891130430c2148) e10Z)
 (e10U 0x687536764544357624035123021107584361026db04a3ac081b137580e6118c8541b8a06d30864a20d24c469453071263642a39cc309035a0e214ca59041b4038eb0728204c101973648150262a0ab3aa41018b5004e5d908d4417201b8254128320a41143084c168) (e10N (e10N e10Z
 (e10U 0xac8ae8c6aca26088642064420d08ae642193491658734210c6c30b2141ab885fe0958d521c842fe0338450928444e0260819502602c08a) e10Z)
 (e10U 0x848eae8ecca6ac4a240642260810cae6428163522587632104b1e609c132380ad61225cd4a19042c4838ed064a8212cc0e538716402b1406e11414a110b20a2148340260c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLRRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1d8945c1199150cd94d144c08841e1508d84275c0d0c8a46e037be05869432501bbc22e2150490e0248460a418816069) e10Z)
 (e10U 0x2892180abb3391a9232a211898082a43b1081c411c1521c9804e208d08af020c4710464457801263882312a40b99304691495204dd882348988a30c46e11a4324518267308d2162a084193b46b04d5040e1c9a3581b905810a414a0a305090c148) (e10N e10Z
 (e10U 0x33b20b1b191a9a28021108868142461053209420c701062c08a00b) e10Z))
 (e10U 0x74671055463130725723254634012108743652105c04c43aa311882ca2521d51884c16d9252ca8e4206b6c918743265105864643b2a099020a21a5d5904c090510b0eca86042ae4838476352105c03442bb211882ca19215d9084c16d8c52ace84206b6c6184723651058626433a2899020a11a55d184c090508b0ce8a6042ae4438327465105861642a3b099020a09a591d44c090504b0a8ec6042ae4238234765105860e422b3899020a05a5195c4c090502b08ace6042ae4138765432104f203e09504a10538098212327) (e10N (e10N e10Z
 (e10U 0x212b2b0a9a1892189029900a0349289c2064c219e4858c1530a906c522b060993049729610345c2a21b98c942826190a5c4ca561030c82d504a10540ae024488a184c0c80ca) e10Z)
 (e10U 0x159518d4959590c8d08d004840425d88c514296a0d264ce20a934503792634105a5a449cb1380a2cd120dd2189440e690928ed042a6134826765483210ab20e6815041502b2094188290620e9) e10Z))
 (e10U 0x219c96192548d1990c15d0d48c8404421d14c9840fd40af086a42c07ea039754362103f484cc1a289301fa40de54d18480fd113126a82c407e885758643210450382cc3990a022618a1d950c840d00c32b06e48208985478645312034028cbb2192881f6115e58d08540fb086ca70e84208983898465132034018c3a31a9081f60a624d904940fb046f086ca2407d8199834615203ec0ae2150490e02484901c267) (e10N (e10N (e10N e10Z
 (e10U 0x191559194d14c4944c00d088415e520c8430d9a1c04891829089148450c20c80e02a) e10Z)
 (e10U 0x1082ec08a46cac808c246a062446210cae46821281218675321407a481b3c2a10984a0305e15890c41e9112cb0e26840f48455768412307a418ba19432884a607109cd60582530350cea86240e941937246185094c0b3c2b192083a50559e15084c1ed826468e2ad012980e8657234107b606b2c38a1183a502d5da084d01d280f8250528450c8290520c4208) e10Z)
 (e10U 0x1b2b2892baa21ab91892312081880432a10b983db819a150c9c05adc0b2ea86c402c850998543270173282b4c2a1900bde30518e5d4841f0870e8c52a260f1c1a6843752016ac0cc2b148a1836a059a14dc90417982b9051128320a114826046148) (e10N (e10N e10Z
 (e10U 0x31ab1b382ba2920aa190108983c121b0a865422a1d91448c3171078154124428c8282941881901a04a) e10Z)
 (e10U 0x195c895119cc958d04d0d480440215d88c50293a0670c8e42a16c8925867231409ea41a34193a885b2131da14c90427a88aceb06482149c25876543210b4e03e416042905308a8150310320e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLRRL : E19B.Tree :=
  e10N e10TLRLRRLL (e10U 0x2b42182339b09abbaa2b99032090811084193a883210580e5d4c9904082a18d29064a20408a478394102520450b4a1c1280902251e0d24414881124f2c642a803c4867962315041e242cc12188328ec20d9260d4840810d0e7128024a408616493852012042c39c2480a9102149da4c9450078894ed246a2083c4499284301651d821ba1c132880ec0b20ca590054788530472c082a3c4257432865011d80e41934a0288f106a08da411447882d0eca286402d40e87615430216a06ca8bb10218b502e455d8090c5a80f444891838091222346) e10TLRLRRLR

set_option maxRecDepth 100000 in
private def e10TLRLRRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x22e4c08ca462c8e68a8a6464020f2c842a6178c86896412503bc642bb49aa1085e216218dd50842ed8710e86ca2417441a974356102ba20ce41444850a320a0a18700460c9) e10Z)
 (e10U 0x11c4c148e005c9195908d80c851441a10dc854223124cb0e862410e870468702531880322b438811a3a91859205c14ca228a8cf064a82110c4c76832501487a24ab1439a00c370d194e1c8106180659050921422e02305400e128) (e10N e10Z
 (e10U 0x1d9510991854880c500c8c41e4d5904833f834f0ca846219ec13786425310cf2076094149118310a8244701282285206b) e10Z))
 (e10U 0x5a09d550118dd4d985115c480c84c821d50d8841694150ea86c402b020987654231050101cbb1a1280a034165d9148c40cb206d2a8e6420b149279546320143048bcb29920824d20d9e550c805058c30f268a402a94498647523105a21a4ba2b19082b40ca5d158c8053d062f0ca64820a742578654321031611c3b1a920826505619d14c84126026f2c64a820a900d98643521051c05e41424a0e02305408c267) (e10N (e10N e10Z
 (e10U 0x1955c910d54cd188d0848044019e10c54832808d0f2a4680385045854973102c1e18cb29b9200e450561914dc8432601da050914424c8248849c0418b00aa) e10Z)
 (e10U 0x26c2ea44ca6c8a4c8a84602620ca86430e14f606436521807a7b029920c283b4c380e6150c841a9e302a930642c14f062876543210a4203e4160430a222452114288520c9) e10Z))
 (e10U 0x47873446536255414536371621001208643271503cf053b2a1c0811dc825e0c481194da4072a86e4c2080d149625831043de88acbb2190820b38255d88c500f18c4cb0e684026f86185736214034a2932c2399009771461d884150cd58870a6e42c807c4269726530412d211bb11c0aa01fc059e4118494cb08272a842ec607d00e9735461202cc05e4148488c129042870227) (e10N (e10N (e10N e10Z
 (e10U 0x6056456220651533042241130684732150c0a513c980a2b160420dc920c59430184d8258114424c4284909283801a06a) e10Z)
 (e10U 0xcecaee8a60c8a2e68a6c486244020f286ca4212a09887546210394448bca18310ac8422611d8d4842088d10aec648212746495673214093a3142bb21081c5218615c8d84119a0930ce462a08cf44596723105478621ca939b00a3340a6189cc5411e184b2c4e620a8cf4238534761029260cc31a38a813f9056590dc4149fc82780d4128418e02608510c208) e10Z)
 (e10U 0xc2eac86c4ca486ac28a46680240210ae64c280e920a9852364107728632c9b92083af1515ce185081db8690a92e4260ed4326549821036f218b3a49298835d0b211e4980c5d00558850930340a11302480e108) (e10N (e10N e10Z
 (e10U 0x3b322ab180c229880919909204ab9b210860514614dd90483028638458111428d0288891303400e04a) e10Z)
 (e10U 0x862cacec88ec28a664a26440020d0ea84261674c2648521730b2e231aa43b10859a0e1d4ca19042d40390e864ca2169c0e874326501a4c06e09444a111320a4148308260c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLRRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x32a32b1b93a3229900a189109804ba1b1280d50215e195084c2a5106ed284a6216584c968354102b9c24c23b18290ddf1165960d040aa70532ea8c64217600d876543120a9605e11504a103380922224c0c4109) e10Z)
 (e10U 0x88802ce8cae6642cac6486a2440210e86ca421218988743625108f64a43a1b10a848024a590dc8416401230e864ca210e48c84763521090c34423b1928847b19211d8c8542400c528ce6420b20061847236510872264193a32884390b208d1d94421c8398254128414e02608480e188) (e10N e10Z
 (e10U 0x1d9591541050c880c4c8421d894d0434700f8151130428d02a086188490921885402c) e10Z))
 (e10U 0x55d994cd9d490985cd508c90004425d58850c1a1a0d2cea68240cd503795436120698453caa1b08134b225e55908c4173906cf28a4620d285475846310269228aba431900b420c59520dc40999052f08ca4620cec1687654321067009c3b29218832f03a19d4d084183817905810c40ac8290520c41a8) (e10N (e10N e10Z
 (e10U 0x9594a115d58910d0c408c4401da50c94433088d2eca6842194043564872301cc618c3ab1a10863d08e550dd88431d833a051112424d0228851a0428d00aa) e10Z)
 (e10U 0x617765356645521323403104210764812530a1b0341b229380d6c8165d52084c2b5a24d30682a053dc85679831420a4c23611484c0e0248510a20e0160a9) e10Z))
 (e10U 0x10ec0c82aec840aa684c86a6240262410e8a42c609a20678654203149d01cbaa3188127d4466158c85011ca06eb0c68420a0868659742130490314ab409a011b1185da09144c1260950d2862a409704678645213046a21ba9c3210827a0e1d9214c8052f8632c904a2609042a98564213047611e11504a0e02484901a1c7) (e10N (e10N (e10N e10Z
 (e10U 0x86a4c08aa480ca60264482620d2862e4a18cc8a985431062c1c41c2cba18816321860d49d85030b835c048514428a4244889a05201a08a) e10Z)
 (e10U 0x1764657643655750132340322102438510769bb01ca92398434dc40de4ca114426d928d2e427009368859620487319b203e2150488e0218450c2190320a9) e10Z)
 (e10U 0x55764384336576720251432412010954372160812894ab1b90824074465584109cdfca06b0e26c048f748964973251081632324b918a840a18a10dc594820005908ce4a206e28298547206136fe12bb2c0982138408d50c5e1881c4838a904ec026eb0196472815036a40aab40b9021b7104e11841d48da081b8248318414d02906810c1e8) (e10N (e10N e10Z
 (e10U 0x48a408a0682c62a2066a84421c04c10c28889148450a21480e00a) e10Z)
 (e10U 0xcaacec686cae6e0a84682404220d0e8642a170cc2738412650b84233a1c329085b50e214c9d9042a60390864ec2a14701a935276014b440cc291b8b204cb05a5509c580e9402b0a462ec8149c0e954217603a5606e09444a111320a4206520c2149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRLRRR : E19B.Tree :=
  e10N e10TLRLRRRL (e10U 0x19d515d50ca0d959c9c18504d490c844021d0c85940a6c0cf06824c0a536058764210532a301cb239a9009504a260d058814a6212d2e8a6420540d0894361250298493b41aa09013416259cd45080810a8ed08a20464bc5176832541017a26343a92081928125a6140904c8a88ace708a2044d03867385240117a1a432ba10981280c9a4dc5500881058ce902a0644bc2a96582043122a13439932a080c40721d89504c05c834f04c8a2062e4199762514301ea0b3c9320a818bc0561d95040c8598272ec428a602f00e7926154031ea06bc2b0a0118b302e6194410c88480f8851130308a11423a6) e10TLRLRRRR

set_option maxRecDepth 100000 in
private def e10TLRLRR : E19B.Tree :=
  e10N e10TLRLRRL (e10U 0x232b2a0baa3399ba311b2aa19109080083b2c192080aa8925951c80c454a252ca8e40262a511946527031150854a32938098a84265d9508c404da0d2eca8460226d0569853241014e6234c2990208a6309a614c805053182b28c702402948a59463810214a44bca2b1188091219e51588c044890acb28e40622905265947201314828bacb1a108094119d658d08044a08aac930406228c3256498201314618bab49a1080a2099d5a4d08045104ba052101b40340382c6) e10TLRLRRR

set_option maxRecDepth 100000 in
private def e10TLRLR : E19B.Tree :=
  e10N e10TLRLRL (e10U 0x57486457658435432147367362211512000865371042093094329b8812049846591cd484022a512c8e64a2011524965731042084914b2b9881204248659449cd00202152ca24e60810109965123740080834b2891b82040415a5d0d484024190d2e864a20120c479532614008e453ca993082047225e54c859002390cf2a642c0811c85658743210082382a43931880421a1521c8d840210c8e904ca6200f0587482635100782a341baa10803f0e1a0dd490401f868f08ca20640e43278465102307218ab240b91803d0a959205c80c1e852ac9024e600f42656481270307a12c3213a89803b06a1909d440c1d8330c84e2a600ec168642715030760ae8150418c8086425) e10TLRLRR

set_option maxRecDepth 100000 in
private def e10TLRL : E19B.Tree :=
  e10N e10TLRLL (e10U 0xcea932c8f0ca8650864ae4268426ca2ec20010c42e8a6006e148621743500370943193a08281984618851d4c00dc190c428e6a006e0a86324710503304b419083a2819815a0c8411d40cc072ce842a6006d44967421350036a14b3a19082819506591c854c00da492c8e426a006d2296473210503290cc08193a28194166040c91d40ca06d2e8a642006cd06974352100366434ba08192819305a51d4c8400d960d28e6a42006ca869471032503250c4883a19281924624411cc940c912eb06c4820068547583621400342942ba31881016145d60c990400d098eb064c2800684a85743610202c24ac3a0831901611561d040d880b086ea70c4820068347538621400341942a3b18810160c5d4e0990400d058ea704c2800682a85473610202c14ac2388319016095611c40d880b0473020e8c640581598107436202c09cc0823b1901603660411cd880b017c04c08c10c584) e10TLRLR

set_option maxRecDepth 100000 in
private def e10TLRRLLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x322c29b1282311993a120a898084ab398a105b641a14d09d806c8a0b2cea640835ad03695374012a9448bc1a13280d8c215ca0d518068108ac8b0e6205708318675432109ba03e216044904b10b014429038109) e10Z)
 (e10U 0xa8a286a62ecec484ac6a8602440212a86e40c2fdd129543702167ee88b2439a90831a1a1921cc94058d0c88b0e620c4e986245873012674c30aa400b99333c12552004dd899e08ca8102e64cf0829540813762784132a00b4193bfe06550058e1c9ff02d904a10540ae021858106188) (e10N e10Z
 (e10U 0x11939b238aab3218a9209806214248514340a2214609303800e00b) e10Z))
 (e10U 0x543315745381642676752530042121087654321051481b421ba908289261a10dc940544928d0a8e42609c4926854712034e248bc190b202a72225e0c8519413910cf0ca820648148364873521051234324399280a89191961d084c1388c4cb0e824069c4617381264054e424b9c092328272119da11440c902886e4306c80a9c8297218346504e4133aa43081920508dc48e1901539032e24708ca09c81674568103240a09d412841502b80982182a7) (e10N (e10N e10Z
 (e10U 0xe8a248caa068eacc8646240212e84c26a189c92976314250c2641c23b192886391924d49d85030a0358450921460d02a0831901482a08a) e10Z)
 (e10U 0xae8ac06a4c4686a2c8c804462212ec642a813c5069726315049c282bcb11a8a04e1229e4d894412789128f0c42a073b8457468251309dc156416041901b20a4148290620c9) e10Z))
 (e10U 0x2422b2a1bb21891b22b138812b9908803c2a10b1814e81a1d94c90046b40af0ca842604ca039754632012b888cbb2a109814c40da560d0840ad950d2b082406540a179653420126244bac2319081581619e4d49040a50a8cf08a620451451968325410256263b429a0900da12a19d4d08045f892f12842a604844696753240118622bc32a10980b410e595c90c40a2058ecb0682405242a86573420126a14b4ac2099013609a1d5908c406804af0ac84260490238754632102700e43aa31908134065e15188c408102b0eca864204780e87654321018a06c3b2a18900ba02de59504c807b00f8458118308b01243c6) (e10N (e10N (e10N e10Z
 (e10U 0x74726537450622631454313201097463051297a42cb9aa00b159d20e4dd14184ace88b28e6c02a52f443654872103b4a18c32398128de308e118dc1486f182b0eca864214500d867453120a2805e036044909320b020c540b0129) e10Z)
 (e10U 0x827656345754367023214542113008765431208a481bc329a09045220dda150c4823d886ea70c842122438754863120888192ba41b0904440a9da0d508423b838ed06a82411a01a7683541027700cc3b2a190842a04de194d084215017845213040cd02a06404a168) (e10N e10Z
 (e10U 0x15055594cc4d080c890041d950a4c434781d8454121428c22a0911824c0d01282602c) e10Z))
 (e10U 0xce8ea4e8ccac8a2648a6424660020f0a46c280d6e0a9573821046cc88b4c2192883463119525c8c41b2868b092c4260d90324579821036c618bb2c921883150b1e124944c1b10558254128304b01302480e108) (e10N (e10N e10Z
 (e10U 0xec88cac24846ca6064a428020cb268e2419984a859436102cb424cb9c29020e660ca195cd08432e04d8152122450c42a0909c04183808a) e10Z)
 (e10U 0x765365644360422135542123100785462130a3c4944aa31081d75245d618c9042bb8c90c6e4a8035bc2c864275310a080e4239b289050006a550dd840ab50330a86e2c4158816875216430998076114248518340a820a64046129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRLLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x10a32b12a0321b0aa98218990904a93a0b185a141a5d94c500aeca0ad0a6e84217a498786425130bb2456114248518340a818216026089) e10Z)
 (e10U 0xae8ce6ca8accaa8842046046462210eca8642115f028547623018af80a433a990844880e5a15cc84224206b26c830050f08573946180287822ab249c09043c0a9d18e604821e0350ca64e820f980e8326547017cc06c3b2a190839b02e151d88c05cd80f444a112340a422861062188) (e10N e10Z
 (e10U 0xcc48864a68a2a6048460220aed304027a0431984273501d0c0ae416043103302a8218521243408604b) e10Z))
 (e10U 0x70465754364327764203125625301108675412303f703432ba09812af815a1d5040c951c072cea86240abd0a9657421033f684cc2ba0091aa340d65920c08564130f28d00624b20947965432105624642cba09812cc11595e50c4816605508cae6420a741c6584731204ca0d3a2b418811d0066519604c80e802d2a90e26049941569548103239c09c33aa18901c003a595d04c08e001ad0ea8604297c0b9857403124be03f0124460a8248611422a7) (e10N (e10N e10Z
 (e10U 0x3441553646252140215321030691427350ca84544b218128e0420dd60c589032b0958154128418c8282941881303206a) e10Z)
 (e10U 0x2158919d5198908d44c14904c042118c9d442a8a190ec864a214550578562314099841b1c2390a854f149961c8c502a5886acf06482132c25768542310a9203e05504910a320b0188150320e9) e10Z))
 (e10U 0x15d81954d10495d900958d0c48044c81e14c85900e940cf0ca8426060a0397546320143888cbb2990a01b340de518d48410d15112ae24806760a17593642104122c4349a92081ca151da114c804e00a30d284a2606844a87932154030e234bb2a109816e10e191cd4480ec8552c9062a406182687564213030a11e1160460c22c04901a1e7) (e10N (e10N (e10N e10Z
 (e10U 0x19155918d8d5085440cc1088425cd45812305303a05410a2448c188450a21480e02a) e10Z)
 (e10U 0x42933920b3a31b281a128a190898043b2128984ac42a19d4d0842442130cae426811e5037864523109584a343aa1890488245a15c490c23c90aed0a42860d084567851234068421bab4219083430c55da0d0481a18530aec846212301586754213068a09b43a9218834503561d8904c2460178250530430d02a06404c1c8) e10Z)
 (e10U 0x678536467754353644025132021107584361026fb04abc3180a13c880e61d08c145e5a06f2a862c04dec8564937251078c2a2bc9c10a03c114a58ca15041e3838eb0728204d54197364815027400ab42a39018b0804e59cc950057c81b8258118320a41143084c168) (e10N (e10N e10Z
 (e10U 0xac8a460c8ca486280466a4220f2c8620a58e883769341052c7421c1a4b00a963a08e10da4054b1d02780d2130414d02a0831901a01a08a) e10Z)
 (e10U 0x1559d895518d508d04d0c80084421d50d88069020b2ec86a0434c5037835462019cc42bcb21a810d2f20d964dd004a9a8a2ed086a4032c845563874102b4618e216044904b40a41303102c0e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRLLL : E19B.Tree :=
  e10N e10TLRRLLLL (e10U 0x64556767514158364652324217313020086473152019703432398a810cb81659d0d448065a152ce86a20432d0979536421019c4c449ab12080ce251e59490c4065118f0c86a2402988a78643510214c44cc2318a900a621a6118c54085310ae92ca6420350707586421301a6313ac3210818d3186520d89440600a92cea628402e84696753140217422ba1c329080c00e2195cd04805d0550cae682042e8298654732101400e43b29218809f03a1d9490c044f81b8854124380920262e6) e10TLRRLLLR

set_option maxRecDepth 100000 in
private def e10TLRRLLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x20a3283b11b1230aa98189118a049b928b2059141a519cc540ae6a0ac690ea42173838745826130b9a15641414a106320a414232026089) e10Z)
 (e10U 0x46345950836457674035101232210325641870845034233a918838681521d9484c1c340728ad046210291198574213071281a4b2c109840a24625d508c41c490aa9306c4210846865984132081830b3ca299083e4125d9254c481f2052ed3042a810800e8756432106ce06bc32a189036702d966104c81f300fa05410c310921842a0641e8) (e10N e10Z
 (e10U 0x65646326175335040422110654387210cfc0ce8150429053109820c6810a3408602b) e10Z))
 (e10U 0x19d19155d98dd05d504d5808cc8448021d8c855010e40cf0c462a088720576821305443901cb29b90822bc446558c9c0515e212d2ae64280af0a25962370415784532cb91a082bc1915a49cd0055e0a90cae86420a64266857423012d812b2c39201896c08e1951c8c40b602cd0a8e6402a64155682740132d809c2b21389816c03961891c40cb601acb086e042a640b87654321048e03e4148490c228460870267) (e10N (e10N e10Z
 (e10U 0x9914d994c98d094c105040841e251884c3230a52d082a06591443584926310c8c163b24289816450961d950c8432200fc048918412a4244889c04a1140aa) e10Z)
 (e10U 0x767264553442553432026131010967435102a3884bcb298a10520219da4d054827308c8cb0e64213fc38657284310a000e609484c105340a8190128260a9) e10Z))
 (e10U 0x6856743875642756543311242320107654821303ab0933a2c09019d58461c841950cb8c072cb082406751216985421303a8612a4193b081c91315e105880ccf892eb0426c806f84686754321033621a29c133809c90b15ca058c10df052ea9024c6067c2668574230133611aa194bb081ce07160925840cbe8330a8522c605f4168754632102f809e09444c0a82145810a227) (e10N (e10N (e10N e10Z
 (e10U 0x5436585165314724501204332106257384109f1048ba1a93484f880e14518e4827c20b26ca8e3013e1035978213409f050a4193cab04f8225da06508c27c0a2492c2b0e13e0453129867509f018e21424c0e02504909413038129) e10Z)
 (e10U 0xb382a12339b311a22980981290884b3a98a1040141a559d0c481bb206b28ce4260d309269547310268648ac3b1a10845820d96610c40a4f8c2ed0a864211c84386735421093c0e422bb189045f06a19cd50805ad032eac9026411b81685674321086e09b43a1298849403a1d94d08417b017c04a11140aa4260621501c8) e10Z)
 (e10U 0x67465516714365285214342213007643825107290a33a2c0811b9384619508dc059040b2d08642a0e494296854320171ea0b4a41a9083912a1a5d094c41c5112eac708240e401a95836421061e0cb4a940b9836705a5e0d894057d82b8450530308981a026046168) (e10N (e10N e10Z
 (e10U 0x3b9a03a8a9a9330891a2118804ab39a0906060a9d960d040b31852cea70824198c1a596374102c0c0ccc32a190863603a25914c8071b01b8150324460c42a0921c04a0860ca) e10Z)
 (e10U 0x1d14d185949994d05080c84840c2595cd0482c6a430ea486c215b505687543210a5c60bc23118a850220d0d8a055c2ce02c8a4630ec16640e867543120ad803e054848914310a8148310320e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRLLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x5614270586354163343421520107586421309b501cac3210984df40de50e14806f3922b30c8426175483754983210bca18e41444a0e0230520c40b01a0a9) e10Z)
 (e10U 0x74256147653364605312132042108764325107650343a319280c61815d215840ca12c0728eca2064d7d035978412308f25134ba2989044c20d9e50d440a02892eb30628051b8457569342108ea1543b2a190836302e1d9508c421700f84521303809211829062168) (e10N e10Z
 (e10U 0x4c3b231aa029a19089901084bb192a0868c03a1d950c8434581b0eca864219fc0b698542310cfe03e094848514304b0230641482a06208b) e10Z))
 (e10U 0x118d95d9191d450d14818d480c48421d8c850157c602f2a5060c2bdc926498371205ec34239c92b00aeb0b160e45c8117a8526e90212a4bd0264532876015e60e39a14c00aaf20650e4601d897882d4448918340a821442886128) (e10N (e10N e10Z
 (e10U 0x1052447662342532654315010796543021ca441bb4aa1810e2810e10dd948432a8718251128444c8290909c00b01a06a) e10Z)
 (e10U 0x309aa33b2a132a1299120188188432ba190853d81a595d0c842ae20cd30a86205594c1543987210aa41c641444a0c8290520c40a816089) e10Z))
 (e10U 0x312ab3a8823301929a2308a981a10904b22b98812394465194dc0491ca12d0ea86420920e087654321048e60c49ba10a8241289a4dd504091d942f2846c2a09108a68345710248044c1cb922882411918e5d140491d8c2e924c6a209105463847501248028e4148490c22841c00e187) (e10N (e10N (e10N e10Z
 (e10U 0x7646554250346534312132010795623140c4e514bb0992285fd20e10c9d8543120358450921460c82c0831901482a06a) e10Z)
 (e10U 0x2a3a388329ab21990a3081a91084aba418904b9449a610c94425c188f28a62c412d88664935270196e22e8150428c4248488c42c016089) e10Z)
 (e10U 0x2a0bba3218b1aa994312a190081084b21b92883f24525951c408df7a232ca208e46cf5056947352107e45434aba0091bef285a5405d08d9e9130a8e2c460f902a8457263016e014bb2410a983e809a191cc9441b784ace850a260fa01a6843752106de0cac20b93183e40592149cd805b802b8450918406c12c0680981c8) (e10N (e10N e10Z
 (e10U 0x5461320662415341432235010784260153c4241ca39280b1e1d10e10dd809473884780d8112424c42a0831603401a06a) e10Z)
 (e10U 0x442573167423662351310502140985316204b7044bac1b09205b814a10c9d9442780390a48ec2616801a925467103b400cc3a130a984db05a5149c580e9482b0a842ec614a40e9472165039b606e094149118320a0a5062046129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRLLR : E19B.Tree :=
  e10N e10TLRRLLRL (e10U 0x67848615267463565213527443023101084653701226504c3b29a0900bb80e591cc9440972492cb06802449d2197546230122882b4b9a128812b311e6108c5409c984d30a8620430cc1792356410270464c2a1b810937225e48d855008f10cf08ac46023e08597653412014841ca41398a81211499611cc8045a0a32aec6824045c4686745230113422cabb1a0900e310e1525884c09b064ca90e64024903186574321023a13432ba190810a096559cd04807a0472a86ec4204bc1996547312021809c2329b90811b0361d518c8404a80fa05410a320850d0366) e10TLRRLLRR

set_option maxRecDepth 100000 in
private def e10TLRRLL : E19B.Tree :=
  e10N e10TLRRLLL (e10U 0x786867547264362335417487103225051107643218500f5033b2190c0287a81615d18c8403b2a10a86ec4201ad189643712500c8894b21b8902864446194c9c50030a150ca64e208185095876432100ec702c239b10806b2a1a51cc494032144d28e6240a190a16852371400c24534291b882061225521d8c840368e0c90e46a201a8644682735100d42a2a1c3b1080440e21cd9490402a068ca70e42800f83265387210407c18ba1c1328803f0b14d9ca010429854a6ce5002814c298537216400b813429b90b0205c0951cca194401f8386ac4f008214c1a3562780140a60cac1938b2005c05960c9c58102e02aca8430e601480e6542187030a406e4148490c2086425) e10TLRRLLR

set_option maxRecDepth 100000 in
private def e10TLRRLRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x662574734625363154041232100984561302ade42c3b21882951220e521944c0ab788b0ce6820a544843765843102ade14c9a3b00a951208dd5920c40ab7833286ce02a544813876543210b8a06e03484c105340a820c64068129) e10Z)
 (e10U 0x115c54990dd94dd098514cc84008425518dc841c8a152a8c6e402e4509596473210722492cb239900b9124596610c8420d0c4cb3086403068618576432108360e43b2a190839d06a1d950c805ce8330aec84620da4168576423016d20aac3392188369039619c90c05b481bc049118406a8248621501a8) (e10N e10Z
 (e10U 0x90591948550c4d5080c08419e608c4133d0c2c86330a059f01c461389052cf80d605424911828894222681444480e06b) e10Z))
 (e10U 0x23c3b0a29aa3b22a9a131809190908043b219082aaac05da0c8415150c0730c462a08a8505796382041550493caa140982a92295a60c9005540c8cb2490620aa44c6549832104ae1a3a2c498902570c995260c408cd062ecb0486205f42659671240349612c34b9082197408e558a104c0be82cb2c4e28065d01586917204349609c32a1b9081de039a150dc804fa01b2b068e0427d00b69854310235603d0928450d02848c182287) (e10N (e10N e10Z
 (e10U 0x7542654163524630524132010985642031bfa41bac11b0a062612a59d5080c70f8878152122450c42a0909c00b01a06a) e10Z)
 (e10U 0x465546457654353613302122010758421630a1d03291bb0c0250d81659520c48286225126c82e053bc85549837210a163468150430c4248610a8188160a9) e10Z))
 (e10U 0x647463154366342527456132521010084365701230504caa1b930817a45258d610048b9222d28e64a20630a48927431503165134a42988118a285e508d9440c4919306a8e0426208993872415030e3132cba190096e186124d88540c30a4cb08e64026145195843621030824e4148488e02141c00e1a7) (e10N (e10N (e10N e10Z
 (e10U 0x454702523450236516031623410874361025b7048ba418b02954212a0c91d9442f08390846ec0a33841a8432760159d20cc9a138328d5505a498dc1452f282b2e460ca837740e9432076159dc06e114148318308a8206540c8129) e10Z)
 (e10U 0x1586119d0c1d588558d49108c408425d50580c99ea132ea684c21255057954610327de48b4aa11b80c9521514e1d88422f8710c8ea42612483286475103269c18b4239289848f0a9a11c540c982852ce9042a60f90266758324106e012c3213a89849606a190dd484224033905110a406c12a0700981a8) e10Z)
 (e10U 0xd599155dcd61d0d8500985080c841e1908c145bb5052d0864a02dd9446439852105dc1c41a4b90a83150c8e125c0859ae862c8724ea20c542c5489071266ba14bb2490a9834009990c26085581033904910a320851c042886128) (e10N (e10N e10Z
 (e10U 0xc88ac4a8626c40aa6844620212b086c2419984a754863120ccc1943aa3118865805a5d1498c432c01d8151128448c8288941c04183208a) e10Z)
 (e10U 0x21149cdd5910d99408cd08484041e19508c42c090d30ac4860360485876543210a0641b2cc21908584189d624d0806c20c30ce68a40341843963754210a0c11b2a1cb9085880725519c8c06ba02b0ac84e6215d00e857643210a0803f0122451092a09221264160169) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRLRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x11949d1408d58d0d458d84810841d218d4842f6898eb286c2412e04a673485210bc80e6116044909320b01502880e069) e10Z)
 (e10U 0xc6e4900caac4866eac428a4862200d0e846a031a6059864235018b682b4a9ba108468261e5160804e20122f2a86c403104899463751208ca0d4a39b2900c6406619cd490422882b84541283809810c26046108) (e10N e10Z
 (e10U 0xc4a664c2c84a60a880246210eca86421a1c13876534210cfc05e094149118302a8250701302304a04b) e10Z))
 (e10U 0x30aab3a9421b2a1891a83b121a1008843b219280ac48161d950c840f6c072ec684a02b11059764532103da81b4c2a1900adb305e5950c841389070d286a402a24497538642105ba1c32a4c11882d60d2151d8c4815d8650e8ca640275c3186473512056a1543a31a9009d60a61d58c90053184b0eca864206e82396437512056a0d4ba1b29009d60665d4d890053182b2ec8a64206e8138764352104de05e11484c0d02a04608c287) (e10N (e10N e10Z
 (e10U 0xaa8c28648ccaa648642460020f26a4c28192c8a782541063c5041c23b19028e2b10dd5258840f2486380d2124444c2250891c02a01a08a) e10Z)
 (e10U 0x456655645434523432320201110876532140a758142a3b1081d20c05a4de0540a9610ae72a84c033d845784931520ab01354124428c82c086184188160a9) e10Z))
 (e10U 0x646885276243577655433201231401086472130544290c23138982a21445610dc980507928d086e42a07b4926853712043f448bc21930a81db229a0c85d014fc912f08624ca07fc8678621035434841aa4399300a0f191921cc8540f68c4cb0e624087e8617482361503b62531c093a029f9125d204c9940ff88ced02406a8690438427136503dc133b24100a99a308e0905cd940f702ce8c5002a668c1383210765440a05e05504a102b80860702a7) (e10N (e10N (e10N e10Z
 (e10U 0x2e8a8e8e66c06a46ca4082420d30a8240785845974851032c2c11bb2a4099061605a1d950c8430500fc048518418b0222851a05211208a) e10Z)
 (e10U 0x308e2c46e8a4ae68426ca4ac862010eca864211a2068765432018d102cb3aa190846841a59d50c8063420ad30a864211a0866985432018d042bc4aa1908468119e2550c8063408b8452130340a81901a016108) e10Z)
 (e10U 0xee6cae886c2a6a6c4428a824042012c8426ea0f61069653247016a882bc2a319083de245921cd4841ef8d0ae702c480efc2a8746253106fa14ab9c0932036e09a1d188d441b684aca650e280e301a8543762106f80cb2a0c13983a505a150dc9841d202b8450522460d02a046086188) (e10N (e10N e10Z
 (e10U 0x190549995118d4d50c8c048418e5214087388a39050921412c8290700680d00e02a) e10Z)
 (e10U 0x854274655345613624301212030795462301a0e42bc3229018d1820e16590c04a9b0c32ce8a460335c45963745102a1014c321ba908576071d94e10482d98350ec8a64215900d876453120a3605e094448518340a42226804c129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRLRL : E19B.Tree :=
  e10N e10TLRRLRLL (e10U 0xed0ceaa8ec2ce4a828664a8c0644620210ea64c8204060c8625370141fb04c1329838a0fd8164c99041d47ba0712ac6482040ca46847321501f4513ca9b1208102251e18c855007b10d30c842a063c8857825410631da41c2cb1a1081031a1921cc49407d0c4eb26c8420408587683251401ec254b42128818f2125ca150058c768872cae486203a82c8537261401c61541ab90b200e309a5949d0c40760392ec42a8602840e9765143021d206c38b2a0190e202e05d9410c87100f9058109310a2062306) e10TLRRLRLR

set_option maxRecDepth 100000 in
private def e10TLRRLRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x203aba3a322a9b1209b2988110809932382c5d580e48d5d021aef206e87304c03774345907416389b203e4142490c8288508a415032089) e10Z)
 (e10U 0x33a0a942b8319231a2b19192a008843b1928a043e82965e08c41220942ad26e2841100548546723108661a4a3c29081c2e0c65d4990c42160398850930380941242480e0c8) (e10N e10Z
 (e10U 0xe08884acec4664a22480621308ca62059f813786534210d0405e094149118302b0230681502304a04b) e10Z))
 (e10U 0x904e8a8e8628eac6c4ac462a2462010eca6284079a068675134024d102bc32a1810a9b80e5d50d8481632152eca86042a5d0389651340252a42ab9c320902d00e2152588c414d068ec90a6024784317459263014f41633a41a89029d0aa595cc5080c384d2ace268049042567584302132211c3a1b290829407259d14c8054682b0ec86a4209580e8765432104a603e21444c0d028849092247) (e10N (e10N e10Z
 (e10U 0xec8ca86e4a4c4828a62406200ed08a462193c46869352401c6622b3a4a899063309a1ce54500b1284b9050928414e022884960418d008a) e10Z)
 (e10U 0x3239b39a132b29aa111a081008844b212898539229e10c984169c112ed28a46214dc547493620159fa28caa431081d250c651a05408e650530eac826414ac16957614230a50076414849102b808c206520c4109) e10Z))
 (e10U 0x119dd91d5841914d4d85114c8c488401c418ca11502c0ab2906c42078ca878391024535c50aca11b8b01f6229a5412048ce1112b248630c07f08689324170532842aa4c319081e31c1ce2404914d70c2a924e62c07d85265908412338428a94a09c301fc11a0e4851c14ca08ac4130268a5ac316029183452d614d2124444e0248818381e7) (e10N (e10N (e10N e10Z
 (e10U 0xae806cac26eca686284804420d3024a08780c43791852034c0611c2993b2086010721d950c842fd80fc048918414a4248889c04911208a) e10Z)
 (e10U 0x15a0559cd551cd411904c904c08841e15908c41e0c0aed0a84260cc20398465231067682cb3aa109832f40de550d848253114f2ca86420f148959684123088441b2ca4189049d145625908c423e88aec930642120c317659432107c014c3b2a19083b603619d50c4823281790521243808c1483102c1a8) e10Z)
 (e10U 0x4652317576437626553213210014097543621076684cba9a13083ab415e10d84941cf924f0a8c4620e609165873241075a32429bb10a03ae0ca151d8c841c7062ce7024a80ec82678462351074e12ba99430a03a506a190dd48418c0338158114428d02a046086168) (e10N (e10N e10Z
 (e10U 0x323b2312b29a9a089821811083b41a8a10611119da5148c072508aec90a462192026765942301c9812b2a1cb89063f069d914a0c433481d8150924460b0228849a0541060ca) e10Z)
 (e10U 0x239ba3212a921a131aa881900882bc310a1854981a5d9508c42d3a0cd2a90624166c92659438210b3626641444a0e0230520c40a816089) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRLRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x3c33b382b19b211a8a210a990804a9930ba059c41a5cd9094065fa0b28e46a0c373503697234051a2041b2ca41810dc21459e54c90066308aead2682417b023875463210ba803e814242504b20941c025068109) e10Z)
 (e10U 0x6573367246764105321421435201096743150290082bcb21a881450225da4d1440a280930a8ec6420ee0384876523108fe1a32a4390984060ca151d8840d778630cae682050a02958763140285e12c2b1ba0814280655e0d8500a1782b8452130406d02a06201c168) (e10N e10Z
 (e10U 0x4c868e4ca260c08a422618150324460d02888c1844a0c21602600c) e10Z))
 (e10U 0x159dd954910d509988d0d48c004441d18e081459c4248ec70042acde1196483250166c924bb418092b0d485a610d48419a9908af24c206cb02945692173065c134ab8c3011af206615ca44d819682da0541063208510a38086128) (e10N (e10N e10Z
 (e10U 0x3b23aa1938a2b11a81a1809083b4190aa0627119a250c540b1b08b0f22860a597043874652130cc0194b9930aa065005a1d94850c2fe80f8850524448c22c0851a0508320ca) e10Z)
 (e10U 0x155855d99144951810d048c0c8425890c05d663206b06e8c241528a8584237610a124630a193c2850d039894c5e0125b01a2e64ca10957c0b2517306849e403f01224450c29092182490620e9) e10Z))
 (e10U 0x23ab23ba291b20ab2a0b19101908818432190ba827d819e10480d94d9c072c490260a9d9119654271034e684acbb2190827c38215d88c5012e0c4cb0e6820496c6175826314035e2932c1ba08124b1465d884150d198872a7042c809b0268726530412c211cb11c0aa023e059e0558c1091d0272a842ec609b80e8735461202d605e4148490c128842870207) (e10N (e10N (e10N e10Z
 (e10U 0x6546535226434134352201010984362051c6041b2c1938a062f12a5a15084c30d887a05410c40cc4244889a03201a06a) e10Z)
 (e10U 0x56747637664154205401353221087326140599d02cc131882a4ce40de58c855026710ca930e64213547013780629498a03e4148484e022850898150320a9) e10Z)
 (e10U 0x467564623646754143523302021108764321508098143b2a1900c03c05e550ca005c510acb2870402e28496432987108040e24314b89836806a150dd8805aa832ad0522e60da0169453726016aa0ab2a18cc1039c03a150c9d805cd81b4848914310a824861046168) (e10N (e10N e10Z
 (e10U 0x3a39b2a0992130291a02989083b4909aa0670119da5504c0aff08acf28a20657f843763812540bfc133398c12285fe05a1d90d48433880f8150924460a8242861c0489140ca) e10Z)
 (e10U 0x154057234623613647432521010795624130b644544b22988159a22624d140986ce906ed0a846216fc45859642130a4a21b2a4b91885c10d2595cc1086d704b0eca8642149c0d856743120a4405e81504310330891222680d0129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRLRR : E19B.Tree :=
  e10N e10TLRRLRRL (e10U 0x8b08ce608eace26a46ca8468c20042240ec70482a053a2276584310229b10c3a9a309012280e5a150c408a62832c8ae6402521116943725102884a34aa41098138249a551cc40881122f2864ca205088c78543620119844cc118a32811e219e19508c045210b0ea86c2402f083638247510292263241ab88112f125da10854c06c08ced0a846022ac4586754312016221ba141b2881360b1d4e1188048a8532a7024c804742686574230114612cb2ba189010808e0c85d95008f82d0ca8e64202941585437612021e09c321ab9080ed0361d50d88404f00f825810c340850e0386) e10TLRRLRRR

set_option maxRecDepth 100000 in
private def e10TLRRLR : E19B.Tree :=
  e10N e10TLRRLRL (e10U 0x10f32ae8ec4a86f0ca2c4ca62420068864210eca864202120687654320110902c3b2a181088480e5d590c8404220d2eac864022110597564302110881c3aa3190808f2621d518c840471290ea8c62402389287546310211c48c3b2a19080832321d950c480419150eca8620420c898765432100fe4343b2a190087f2161d950c0843f9070aec8642023c6885764321011c3242bb2189008e18a15d90c408470c30ce8a642020c4c86745312010625433a2988108312619d14c8403f88d0ce8a64021fc458674530210fe21cb23a99080830b2591d4c480418552c8ea620420c299647532100fe134b23a990087f096591d4c0843f84728cae642020c1c9465731201060d4a32b98810830665195cc8403f82d28cae64021fc159465730210fe09c3b2a190807d03a1d950c8043e81b0eca860421f40b8765432100f803e11504a0e0260545) e10TLRRLRR

set_option maxRecDepth 100000 in
private def e10TLRRL : E19B.Tree :=
  e10N e10TLRRLL (e10U 0x8312ec4b2d04ea080a700a28e6ec8c64264210ae8c64200d150857436210068a442ba10b1803451215d084d801a2850cea642080bd418547632100689842a39b1080344a2151c858c01a2490a8e426c00d12286573210405e90c290ba3180344521485d0d801a2250c64ea2080bd11852147630068864290a39b003442a18c95c41017a130c6420ea80bd0586321057405e81ac3a3190803434161d0d88401a190b0e842c600d0c458742136006861343a9908202f305611d8c8401a160b08e6c4200d0a8584721630068522c23909b0034289a15cc841017942b042e8c600d0945821743600684934193a88202f24560851d8c01a118b0428e6c00d08a68325710405e44b419083aa02f215a0c8415d017906430ae8c600d0542185743600682919433a88202f14486151d8c01a098430a8e6c00d04a32865710405e249943083aa02f114ca18415d01788642b0e8c600d0342158743600681919343a88202f0c485611d8c01a05842b08e6c00d02a32685710405e149934083aa02f094c9a0415d01784664210cea80bc1532108657405e099908343aa02f034c841a15d017817c04c10c40c704) e10TLRRLR

set_option maxRecDepth 100000 in
private def e10TLRRRLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xa8ac428e64aa8e4c26026864200f0ca846035d485985642031a2241c34a1a8905b3129da10d440a8e8932d0a8206569043854962013aee18c2b3a1180db8096190dd440a9b8330eca6840346c0d975634021a2a05e034848914310a82447002c149) e10Z)
 (e10U 0x15cd559d4d08519941cd090c48804215c84d81194a0b2ec4602a8f250378532610470a44ac38983123b3215d6190c4820a8e0e906ca420fec5875386241065e1a43a329009b110c611d84d4098c04af0ca62084dec238743651026f80ca3c0b0291b600561d8c94501ff0178854120c18e02504908c1a8) (e10N e10Z
 (e10U 0x54662343634521403510210892763401cee1a6214248514310a2244681420c80e02b) e10Z))
 (e10U 0x19cd485d1991c554c1cd88951084c041e0d0985414e4150ea8602c464e0369547120353048b2cb9920829a1925e18c8501290c4cb30842065bc6179832514051c253b4920a9828e11a5d95084c0bd8872c90a4260818326548713024be18b39c10aa025c09a255cc81051a8473086ca2409881a9754612304a609e4160428c12a05401a1e7) (e10N (e10N e10Z
 (e10U 0x1a02aa138b2a219bb289901081c228b93063c229961c904c3060c38850921450d02906804c0981a04a) e10Z)
 (e10U 0xc2acca64864aa8c8268024462012ace628413e5066875421039fa60b21cc28904ff0e19160dc40a66052c6a50e80333c1c7586243109c607641444a102b20a4144320260c9) e10Z))
 (e10U 0x8cee90e6aca48ca2064a2048ec6026420ed0a42860576068675324102a102b43a918a015080e6194904c0aea152eca68420541099785213402a081c4b2a118815d251e5950c480a8122f30a24860540857695432102ba2c434aa0990150145a254508c0a8092ecb0864204b0389568423102581a33aca10980dc0ca1d950c84066862ecb2486203702c596824130258153c329a0900cd0a5da60850c09604d2d0a628403342569851324019a11c3b2a1908142071e194d0480a10350eca86420498199685314202840b4b3aa1188126055e195084c069826d30a264805080e8765243101a606b4ba9209812602e1e54850c09300f8851130340a2184406) (e10N (e10N (e10N e10Z
 (e10U 0x2bb38abb029b221aa12181189084390a1832d6380e5c904d816b1a0af28426ca158c86729651430bf003e8150418c8214448c829062089) e10Z)
 (e10U 0x2b429b92b32a1b092901a1218208842ba1b08133e825d1a04094e2d40728ac42e06c010595673104291c81ba1cc290848f0e1d8ca550423803928e70a205164197364815026c40acab2388192fd04e19d490c421a81b9050928320a41143084c148) (e10N e10Z
 (e10U 0x130cea0284ca86264064218850524448c2284941c04c0a81901c00c) e10Z))
 (e10U 0x15d41959d0dd94909894484cd0041d1a0c940588c48ec902406adae219463852106228c4b20c0129b6b449e50c99441b79186c92e40a2bec328647902155f618cab400ba132d098d5821c49196833a05210534082906340a8128) (e10N (e10N e10Z
 (e10U 0x1d0d94855d1944d804c884c1019e149040f270c2cf0284a078dc45974261530bf80b4b9a8b21066903a5d5908c432e80f8250328450c829091184520320aa) e10Z)
 (e10U 0x2bb1422b8aa2b11b21a181010883cb22899057c219e51588c42b790aed086a42160049748652310a2622bb2c1a0905790a9d9214c8427f052eca9062415501a764583210a160ce215048506310b020668068109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRRLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xac0ed06e84e866c2ac80644a220730c8402b780c1392460715bd642a1ac93b085890b158ca5c502f6034e8a430c613740e52714680396c06e09444c101b20a41442a0620c9) e10Z)
 (e10U 0x56241764374352615620321401309673215408c6834baa09b01462415a54dc409173922eb2c82046e60617594236018b022c32ba190845f0e2115d8048e250630cae284611702a87461530288614c339aa09044c0661d8d490421c02b8858112406d0290460a4168) (e10N e10Z
 (e10U 0xa8ac8aca66286480024624108b2c6205a0431874623510ce412e094849111302a82507010c2183804b) e10Z))
 (e10U 0xad04a8650ec8842cca6a602e84622010e846c2a0b050a97643105256c81bc2b192082db291e10d894416a1290ae8c4620a20546584721304262932c2398812a8145d60c9904109098ed064a280a0c4a7683215403a623433a99200a0d1159e14c81053b086ea508c620b102c75284613057e15432ba09901e709a195d08c04fd04aceb0840627f4238645713203aa0b4322b9180aa2055a151cc0853b8270ea24c86099c0e87654321036803e09414c10c380981122c7) (e10N (e10N e10Z
 (e10U 0x7656563274453024231321100865743210cb6133c2b219086060959e14d04832d046f2a70840395c19967453120c2009c3b21a90860f0361d950c8431100f8150928450c42c08a182580940ea) e10Z)
 (e10U 0x595d1950dcc99094c890d40044259160c48291a24d2a87042148c8c439856102a4630f0124460a2250681440c80e069) e10Z))
 (e10U 0x3423b12bb0a2a9a321109a8b9810818433a90a1821881a159cc500901c0aceb06208483a03976524130430854b2b9a08120342655e0c05090720712ca84620840948967304123fc42bb4aa19082101615a5cd0048ff092ecb24862069c2c5869241302f2153b4490a1817909a195d0c840f0838f0ac862407241a9586413203920b34c2899201b103a195d0c804d001ad0ae860425bc0b9587403212de03e21444c0d028861062287) (e10N (e10N (e10N e10Z
 (e10U 0xa8ac8aea826a6c6240864042126c90a40385511485931620c28522c940b01a6132849650dc583090958250530412e02504c0a81900e08a) e10Z)
 (e10U 0xaace4680a4aa68cce42800862462130ca842612a582895624103952c0c2bb1a10849540d619d0c8064a906cb086e2050284956487312081419329943a0849e071950e1c481de034ac68f0204ef0195783614208780b341a38a813cf055a1d50c841b00270c862ea40f3c0e75381640287806c32b9a100b6002de194c9041a980f8851121442a225068148208) e10Z)
 (e10U 0x747633264545617541632320112009856130427ae50bc29320983d624611cd94841a60b10ae6c4280f545285746103276628c3398a92031712a19cc14509880930ce426a80f4c4687632451071622c29b930a03830aa1d18d4481c00530c6e42a80f482687463251079c12c2893b1a033206a1cc9950417c0338450530428e0260819181e8) (e10N (e10N e10Z
 (e10U 0x32ab1b9a3228120a2918990083429938a0659229e158c850305107c048512430a4244889c04a01a04a) e10Z)
 (e10U 0x556747545632347304326112010943721560b38834a3992b00cd44165cd09418668206d2870a0256c491697325401a3242b2cc1a0815731859e0c9410695886ace4308613e00e87654321096e03e814144904b408c1902a064129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRRLL : E19B.Tree :=
  e10N e10TLRRRLLL (e10U 0x1d64921a1d1948c4d955085d0d84c804021c99450c06ec0d0eac6480230a0578536204118501cbb12a0980dd42a5d94d080461213306ac0482309037965243101ba463cb1aa0108c222624d9410846110aeb0c86420378706975421301b83142bb219008cd18659d148c406e0a8b0e8c6042334519865413201b4234bb2a11880bf115e591484c05f8870c8ea64203703898476032119a18bc2b218900da0aa1d590c8405f853128ca24602fc238754632101b40e3c2a318900bf066611584c805f82b0eca864203640e87654321015806bc32298900ac02e611944c805600f8854124380921243a6) e10TLRRRLLR

set_option maxRecDepth 100000 in
private def e10TLRRRLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xac6ea8c4c686840aa286c4420212e864ca217410c932647015bac84ca193038add14159164c5c82eb84c8ce24b0614280e257418603baa06e814442901b4089188340620c9) e10Z)
 (e10U 0x6757616515234625460333210241064713802585304cb21b9280c284525d860c09612a2306ad24280e6c3237496120584e18c29c8310a4260a5158a05cc21302da0521123408510a2c0860e8) (e10N e10Z
 (e10U 0xac8ca8ca6a4420464086220cf26a2481a0052763915420d0016611484c103302a2260641440a81604b) e10Z))
 (e10U 0x487654384257316527416032523110087654203157281bc29b12082ca251a151c84c15f124f0a642c809ec866587342105903442bb21188285191961d084c1020c4ad0e84206a9c6176823541058c26433a289901d311a19d144c08e888ad0ea860429984376283541055e164323a899017a09a191d44c08bc04ad0ae860429b4238634752105880e4322b899029c05a1915c4c08f682ad0a8e6042ab81387654321048603e09504a105380981122a7) (e10N (e10N e10Z
 (e10U 0xaaac8ae68c84a648462602020f290a420785ca1974260351c8e41c24ab081960e10dc952184c326035a05111840cc2244889a03401a08a) e10Z)
 (e10U 0xce6a04684a8cce628a8a42604206c4b0820f4aa1143821506798301c9922c30852943260d485c1a71a0af270a42c14a0a2964573210a4803e4142490c828460868148340c9) e10Z))
 (e10U 0x21d501dd5959080c919518cc8804c4421914c9c40f340d0c8a64e0279a059654372103cc854b2a1b9009e6425d2594c840f48e10aec864206c46285764320136230bac231908187149d6118c804c38a32b0864c20788469584326013c422caa4311881870ca552188c04c3862ea906c4207882a7548362013c414e2150490e0248418381e7) (e10N (e10N (e10N e10Z
 (e10U 0x773656244565322410543121300796542310a7e4344b229180d3f2161d90d4842f4906ed28a46214fc46869542301a7e22c339a29085e910e195d0c842a38470ac8e642151c13876543210be403e09484c105340a821264068129) e10Z)
 (e10U 0x181595a0998c91c4c1d50880d504425d4d0580a01a0b2ce8240a71f90378532601479244ba1c329083c60e194e1c49023e8650a8ec2406ca03174382651077a163a3412809c280a5d920c5409ab84acaf0240871b4238452761036ae0cc3a9b0120c7304e158c9d0062d01b8454120c28c82c0430941a8) e10Z)
 (e10U 0x159dd8d15989504904d49004c84c0219d0494c1d2c0cf0c864a02e920594751603271c84cb3a19288399415a614d0805d19830b28c6420d7c514739652107441c43b1aa0903a1069e18d50841d00338851130340a112826046128) (e10N (e10N e10Z
 (e10U 0x33232993a8b1920291a1890083b4190aa063311a1e50c540b0b08b0d22480a79a043863921054c6411c312b8a1864c05a1cd84150b0e00f8258118414c12c088948448b00ca) e10Z)
 (e10U 0x2883b33a11c29aa3b12190918083cb21a8905a6229e190d4842bd912cb28e642169451768542310b4622ba341a8905940a9d9214c8425d0530ea6c84216640e874563210a0006e41424850c320a420670068109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRRLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xece280aac8eac4a68e6204486212ae642c8152d06963241705abc82b9ca9300a59312550e49d842ae8588f042ac613200e562148703bbc06e414448901b808c128310620c9) e10Z)
 (e10U 0xd0eca86ca44c8ea86402a480662212c86e4a211f1148574621038f688c2b989302434415a51cd48423e150b0ec824071eca158713620486844c23392881c690a51a1cc5409dc84b0aec62084f08236483751027720ca43138a81c6905561cd80509e1027c048318418b02146810c188) (e10N e10Z
 (e10U 0x4b41a02a239aa29089910803a9944a0868c0721d950c8433b032f0ac846219d815986524310cec06f0124449092889821468150430c208b) e10Z))
 (e10U 0x19d5d90959195909094cc840cc0442190dc494192424cae704208c6611954736210646944abc19082321485a610c9441911888ad04e602c542c4859260315e6153aa14b18830f071e50a184c1818358251130304a81602480e128) (e10N (e10N e10Z
 (e10U 0x8cea2a82ac6c4a6046264208112ac84207934a1896154032c6241bac1b092063e149d60858d03268958152130418c4282981881303208a) e10Z)
 (e10U 0x19591194dd50d95088cc40884042195cc85029c244b2e842c0759c85539476201a6e2c23c29309851c129196085cc28104cec8430a614380e837526401ab006e1141489183808a150308260e9) e10Z))
 (e10U 0x1b3b3a02a1a3aaa131892b0800910984321938a8268829d94860c1133c12f06420ac890e039637125044cc90cb2938a01a64445521cc9805328c8eb0c642809106265874310246830cab891b2025f11a5d880550cc20870c6e42a808fc2679261054347811c29938b201fc059e10d85480ca0272a642ec809740e98420653149405e09504a0c129042870207) (e10N (e10N (e10N e10Z
 (e10U 0x3541665464235326524231010659473120c4e2932ca41900e221459520dc483148558154122430c82c0849901a00e06a) e10Z)
 (e10U 0x1581559019510d88549008c8c4424da1009465e244730c8402b2f0c1438621705960229a34138a84b00a994ca5d04261038ca8430e613040e56241780398206e09444c101b20a4148290620e9) e10Z)
 (e10U 0x195a14ddd1951cc0c95188d08404425d8d09405fca0ad0ea84026fe0c17583461027ee24ba9c321083b80e19521c8c41f0868c8af04260f183285476201364a18baa4130983c10aa191cd44099b052ecb064802f08257452861306760d4321ba881338065d58e09005a082b8452130406d02a04608c1a8) (e10N (e10N e10Z
 (e10U 0xeac28ac486ca866ca846420218854122414e0248849303800e00a) e10Z)
 (e10U 0x1dd594118c8e19d0d480c8484502118c85d42dca0d2ea684c2140505936245071b1681b43aa1908543305e1188c5425c90686e502ca16d8168657423109d403e414848905310a8148310320e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRRLR : E19B.Tree :=
  e10N e10TLRRRLRL (e10U 0x8e0e8b08e6c6a48eca8e4a204c66420210eca826404f20687654130227902b4a9ba108141261a551c84c09a924d2a8e42064d49178643521015a463ca9930208f9229e54c980507c912f2ca826404308679654130221842b2cb9a1081411a1965d084c09a8c4cb2e842064d46176834521015a263ac91b0208f9129d648d80507c892ed28a26404304676945130221822c3239281890a0aa191c9404c8505308c4ea0624281a8462750132140cc3b21a9080e903a1d90d48047481b845412838081868306) e10TLRRRLRR

set_option maxRecDepth 100000 in
private def e10TLRRRL : E19B.Tree :=
  e10N e10TLRRRLL (e10U 0x1d2150c152199d4911cc5449818c85c8c0421d90c940443c0b0ec8640a221e039753642101088c4baa3108187844655d09840c3c212f0ca684201fca88956324100ee5244ab190a0077289e1950c40824142f2c46a8202148c79623514010a453c31a28810762266190c94403890b30c8642a01c4837685432100fe3842cb11a0807719216588c5003b8c4ed0a682041206176925341010a2a3b49298a0085149da0d504083b0a32d0846a201c4459684231500e221c3b2a190806e0e21d1948c40328690e8ca42601943287654310208418c23b129880650b211d8944c0328550cea68204108299765324100aa12cbb2990a005508e1d8950c40408390ec4a82602041a8763541020da0cc3b1a92080640561d8d48500320270ce64a8201900d8673251400c805e4148490e020c4e5) e10TLRRRLR

set_option maxRecDepth 100000 in
private def e10TLRRRRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2ae4ec6cac8a8642862442600f0ca846215e486985624301af242c3a1b290857b20dd650d8842e08950cea864214dc43854963201b8218cb2b9a100d3708e5951cc8069902b0c8a6e4214c80e876543210a4603e096045109340a82124c0c8149) e10Z)
 (e10U 0x2b2bab0a9a30a918a121b210819002c39930a041c229e190d484209912af06c48210705476845312082628ac23b11883f00d15921c84c1ca064f0ac86420c8c31546827310728162a43930983f00a9d618d0481918539050921430c82907000e148) (e10N e10Z
 (e10U 0x29a9a30b22a1a18932910806115048508b20b020c6410a1a01600b) e10Z))
 (e10U 0x18e194cdcd51c49d59194c09108408421d14984c0f7412f06824ac07c20398562413056cc0cba920b182a1415e55188c41591228b0e64c20ad4647689231505683143b2a19081681851e44d6081598992ec86a240640497863415204ba22cbb2190a817d10e10a5cc581598650e8ca642070c317846235102d812c49b0a12823e08e1d0d94840e38330e84c26a0a4c137924165304dc06e4160428a82145410c267) (e10N (e10N e10Z
 (e10U 0x68842aac46a486ca0c84026210cea6482189c46698542301c5222bb1942a086380725d1588c431102d8150924460c42a0921c04881608a) e10Z)
 (e10U 0x545656763562384741234001210934685021a3488c3b192280d194156520d804a8c142f06c4a08345c83639528140a1e253a4311828cd310d59e08d0066904ae82a526c13e00e8765432109de03e05424c104b80941302a064129) e10Z))
 (e10U 0xac4ace0c6a8eca648a862e4c628420108a6e42c06a21276358410234908caa193b081a84324d9520048d2212f2ca864206a8e087654321035260cc1ba10a81a1289a4e150408b714312846c2a06948a6835472012da44b1c3922881a1191ce6114048b70c2e924c6a20694549385740212da28e4142490c82841c00e1c7) (e10N (e10N (e10N e10Z
 (e10U 0xaac6aac8a2ee662c04286440820f0c864a034d085795642031b5a41bb4219280cfb1161659080c6a1086ea924c62143c2c765834102a6a14bb2c209815e0095d58e1040ada8330ce86a40379c0d876543120b4405e03444c10a340a420c68064149) e10Z)
 (e10U 0x603165547624274336512215340108754326107dd0343a319280c8c81611d5840ca254072ec86a4212310a9745362017dc84ca2bb0091c4a40de5950c841829070d2a64803250457659342109281543b2a190845902e5d5908c062c80f88541243809211829062168) e10Z)
 (e10U 0x6ca6b0ce6a8ca8e4c648602442200b0ec84206e168186751024370901caa41b1083834a256109c04dbda12d2b040e26d48856493825107042a33c9c10a0381149508e59c41b38386d2b08204c3c1963489051261c0acc2a3891837804d8e1c950057901b884911238083160450c2188) (e10N (e10N e10Z
 (e10U 0x4cc8ca4cea28486a826460021304ec680398c34965172430cd60b43990b2a066c03a1d950c8431800f8252121450c42a0911885083208a) e10Z)
 (e10U 0x884e86c0a88ae6a4c0064226421286cb040361509496385201b0a48a1c4b289059618996610c806ca8c2e8cb2642157415475639210aba06f012446101aa092188540340c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRRRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xa0ac82aa82c46a84c62468640212a8c42e6158506952631704bce82a2c310b81deb11591609c4c28b054d0a62e8413680e48361750296206e114248510b40a81901a0260c9) e10Z)
 (e10U 0x20b2a3a12139aa831b0aa1810909822b410b81b44815d6188410dbac0730ea642091c98194758210385e88b24993a8846e13118ca5d44227038870cea204d74193498715028920aa2cb388192f104e115c98c421301ba051118248851a0430c2148) (e10N e10Z
 (e10U 0x54776423436510242053110687920314d0c30e114848512302a2260641440a81602b) e10Z))
 (e10U 0x47066754531524835743260131202108765432104568343b2a190821141619d4d048108a06f2c86a240b848a7864352105b444bc32a18902d420dda514c841708a8ed08a6240b68517685342105a822b423a91882c90d2119d4c481150650eca8642084031864735210454163243928982c90aa19d4d048108052d0ea86420b142678654321043012bb429a09021808e1d914c8416902d0ec8a6420b001586745312042609c33a1a8902d203a1d90d48410981b0ce86a240b000b87654321043a03e41424850c320a41c0327) (e10N (e10N e10Z
 (e10U 0x5667156436424554013320210694538201cb844ba4c1a89063c189d66108c072c0c3905810540ac8290819482a07006a) e10Z)
 (e10U 0xbaa9a02b329a1aa31321081908432a11b88549819a1144dc0a86c0b2c90a624157922742398501aba0e62160450c4288520a418816089) e10Z))
 (e10U 0x1189dd8c518e49161518dd484c8404025d14d884115a152e8a6c4028450987634251041081bcaa3190822b249e5518c80508922f06c48a20820838675324104523243b2a190822418a1d950c804d38c2b0e64c8208a84c68734521044e253c31a2900a001261d8d094410188b0ec6a48206a0438537624104541a431baa1082270ca1cd95080500062f06c48a2080c2578362541035011c3a1b12882120561d4d89040f3826f0684ca208480d7835264103ce05e416043103308a81502e7) (e10N (e10N (e10N e10Z
 (e10U 0x2923218baa031a99b212810882a394b081e1c144d81e454930f0638858112412d0290490c40e00e04a) e10Z)
 (e10U 0xc30b0284c6eaac086e6484a8602210eca864031de0587654321077101cb3aa1900c7741659d50c841dc206d30a864031dc8569854321077041bc4aa1900c77115e2550c841dc086ac9270403228297659432108fe11bb21cc100c8a06619524c8423f8278452130340a81901a01c188) e10Z)
 (e10U 0x1119d1415994810d0985d4084cc84255905c08dc7a132ec864a20f89056785130247ae60bac2308193c314518e1d4841d1070ea90c4260f143276485102362418ba2c130983270a9d1605808d93052ead024860f342667583241077c12c2293389830a069610dd8805740338851130406d02844a0981a8) (e10N (e10N e10Z
 (e10U 0x5747663062435144321035210973041265c3e41c249300a9e1b10e085d40d9338847a05410940ac8212831903805806a) e10Z)
 (e10U 0x119d1d05d15518c58944c80c8402258c85142bf10d126c240a96c483769324105afc24b9cb08122db110dd8e550086da87106d2a08256d434743906521a34164b293a1885560725949d040eac8330ac4e286156416853761042ae209d212244305310a8244829c0169) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRRRL : E19B.Tree :=
  e10N e10TLRRRRLL (e10U 0xdd501518c6149da099dd94d10088404c1d920c48148b4430a4860e2c4520596843215022ca14aa11b830914429a50dd4084891311268e0a24448947964253101d4463ca9930a00e8229e54c984104d113126a42c80268868935216041d042bc992083289220e164d890048a8a8ed0a428604204696852140322022bb412082990f10dd4e5908408a870ecb0482604402a96582410321014cb142009a90f08e10c9d9440848390eca286402500e97561340212806c310b982a0e602e5849c0d147300fc049109248889c0326) e10TLRRRRLR

set_option maxRecDepth 100000 in
private def e10TLRRRRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x8e04a4c6cacaca86286024826412e684ca217910c947326015bce84cb192038add9415961085cc2a008cb0682ec413c80e387416502bbc06e05444830a38098148340260c9) e10Z)
 (e10U 0x1158495ce184990c0d9154c049084214dc5018a1b244b0e682c050d8c454823761087c262b398c01244d12551c4c218a2588c8a50e62c10f83265378120489a18a28b81b4144b09994421cc9224033c04c10a414a820a54106128) (e10N e10Z
 (e10U 0xeaa8a6ca68688042640422128d042a61a0c26954376210d000ce414848905380892185410a3808604b) e10Z))
 (e10U 0x7968451843248571635314653221008765324103cf0343b2992009e7816594d1c481602152ca68e204b01096594732105a62a4b242918826a0d19521cc480f2064ca90e6204790316548372104281632a41b89027a0a99520dc4093d0532cae864209302696574320149812c3aa3190828e05a1d518c8054702af0a68c4209500e7853462014a806e2150490c22c04c086227) (e10N (e10N e10Z
 (e10U 0x32b1b92b0a21321a2811081882c21bb108653261961d0c843290c3c04911840ca8250621440a81604a) e10Z)
 (e10U 0x734653547265022436431520110784312650a82433cb189282542215da0d50842a38b0e926c02a52f852748306251a8c254391b28a052206a1d0d9440a940330c64e2a814a816857361402a780ae21444891138086206580c2129) e10Z))
 (e10U 0x2ba2b3abb21a0b19ba11282889910083b29c10a021384995d20840d094230ce8460a27c203968432510422a24b3aa11809f9415a520d484108150b2f08420683ca16892315403a8232a34139809f80b21164980c4e4054f0ac82640694266587432013e212cabc2181099d08dd94e10840d30392e850c2606681a89546123035e0b2b423918099d05659d2080c4c8026f0c86a4205dc0e7865432102da03e11424c0c126068092287) (e10N (e10N (e10N e10Z
 (e10U 0x4ac4a0e2c82c468286a4862010f246a8038184c867521430c0a23439230a9860905a1d590c842fe80f8251128444c82c0851825203208a) e10Z)
 (e10U 0x57585763755426146332043212010976431520936834ba310a81c814161d95040c994a06f2a84c260f448a7945261038f044bc32a081935420dda10d440a4e092ca90e426102c328653741207820d431aba0813bd065a1cd450823e82cf06ac2804f34158764510326c209c3ab1a100c5402de194c90422e80f8452121442d02a0620581e8) e10Z)
 (e10U 0x213a1aa20b9239b309932992888004321398a83a344a1890dc541d1a14d0e684a20e8cc46837245107465232c193a083b913159c8e0501dc894cb064e208ccc496538724107721a2b13c18a03b90c994e1c8411998638250528450c0ac04c00e148) (e10N (e10N e10Z
 (e10U 0x1c22b9a0b1a922913289b20084aba1b108622126151d8c843110638151128448c8288941c00d00e04a) e10Z)
 (e10U 0x3bab231a339aa8a1821a89011084aa318b9059941a5d14c980672a0b26ea4c08357903694753201aea50bc31a28904b020d9651cc40ad60a2ed0648a0355c4587465321096203e216044904b10b012825064109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRRRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2c0ba3b232a99192822190918084ba990b2059941a5d18c94065920b28e64a0c374503697324051a6641b24ac1810df51455e58c90068a08acaf0460832c023876543210baa03e414248504b20a41c01a034109) e10Z)
 (e10U 0x416067405331627456235302124109674215038c482cbb21882947640dd20d94842440b0e870ca2411c43864387152075c1a43ab21081c3a0c5d5a09040d75052cb0e428071042575683104263811c3a9b2009454065e14d8500a2582b8454122424c82c06081c168) (e10N e10Z
 (e10U 0xa8ecac426c68426a480218452122444c22c089182540b01880e00c) e10Z))
 (e10U 0x547564435434627635512312201005876213046a940b23a8984135380e5590c6009a920ad3082e064bdc8985936217065e2923c98934030911950e59c481a887128e6ac204d40199853621705e809b9cb0aa0132e034e1a441d497180f8849112380851444a0c2168) (e10N (e10N e10Z
 (e10U 0x2a0342ba2b3291a11a089810834c2190a8629309a60854c13321832e2a460c988c83817253064c4621ba1cc29086600e2551d8840f3106380d2124444c42c0891482a01a0ca) e10Z)
 (e10U 0x19915590dd491948cc8c410840425890dc5429d21528ac4e2074b509697421503adc42a3c29309851b129952085cc2b504cd0682ea415b00e8376254019ee06e41414890c3808a150308260e9) e10Z))
 (e10U 0x8b0e2e6b0e246aac4c868c4064028210c86e42a09ed12584732601502523423990a8246289e1590480d26942b0846ec20a0c8c7853461024c844b42918ba027d21a1d884150cd9906c90e462a06d46275862140347030b2c1b90a0268149d60d850093a0a2eb062c8049cc4976821054347221b1a4093a824f09a191d4c8411e846c86502ea099c1686457321048409e41484890538082870247) (e10N (e10N (e10N e10Z
 (e10U 0x18098519494c58d504c8c84101e594c810719087306ec48038d434783625410c20163c20b1298614059e5950c8431180f8252130414c42a090988510320aa) e10Z)
 (e10U 0x5614575635366043453420221108532617049cf02cb3990aa04e3418e54a1058274924d250260e92c4832690738419b203e2150484e0242460a8150320a9) e10Z)
 (e10U 0x32b921ba9ab124193a032992080884bb21180abf860615c90580dfca0ab0e6c240901c91468327510818262a1c3b1083820e194e1c8501f2064a90ec4206ea03147382651080a162a3c13009b370a519e08540d8c84aacf024086dec236482751036da0cbac1b08213cb04d21885d40de401b9051120c28a82147010c1c8) (e10N (e10N e10Z
 (e10U 0x54454365126360243051210782935401ce8166094448518320b0214621420c80e02b) e10Z)
 (e10U 0x3a1aca41aa239b113299080108834c2192885c43121d950c40ae01832e6a82c0550485837451602a8222ba1cc29085c40e2551d84c0ae00630a8e6c20550429945376102a820cc3b2a19085bb03a50d49d806c101b0eca862415f40b954761320afa03e034849112310b0228510a4189) e10Z)))

set_option maxRecDepth 100000 in
private def e10TLRRRRR : E19B.Tree :=
  e10N e10TLRRRRRL (e10U 0xaf10acac82e2ae6084ca6c424682684010eca864024060587654302120301cbab219009014165d590c08480a06f286ca420550988754632102a64a43aa3189015324a1d518c408a01230ea86c204400898765432011fc42c3b2a18108fe20dd258d4840aa0d10aec8642054c648576431202a63142bb2188114018615cd18408800930ce8a64023f8458674530211fc21ca9ba30811000a6591d4c8047f04b2c8ea60423f8239354761022000cca32b99008fe0565195cc0847f02784541283809801c306) e10TLRRRRRR

set_option maxRecDepth 100000 in
private def e10TLRRRR : E19B.Tree :=
  e10N e10TLRRRRL (e10U 0x33c32ba1b992b328a213a19932890088039aa140b00c7828c5a1481d0634070a8e64c202992492385401614890ca993a3008c54524d91c8540622252ca624e802550697213560414282c8ba9903209440d61d18c840619a0d2e46820a2bcc169274310517850b41ab90a00bc249e190940c457106a906e4c202a4545483276101702632c09938209b11514a0dd804518586830c4e0a25c252346817501300b33a10c2980a203a19d508c404b00fa050918310310322c6) e10TLRRRRR

set_option maxRecDepth 100000 in
private def e10TLRRR : E19B.Tree :=
  e10N e10TLRRRL (e10U 0x675476083175642732654031672534201108647532100b5184ba1329880584625d098d4402c2292e84c20a6161129742610350b088caa0839b105542a55041cc982aa132a8206ec4155069541037260aa82bca3129880582a1e5188d4402c148f28c420a6160a27946210350b050aca00b9b105522965005cc982a912b28026ec4154865940137260aa42bb49928a0059129da4c944102c892ed2642a80164467693215040b222c3b2a19080510e21d9508c40288690eca82064144328765410230a218c21b831288520aa10dc1885429053086e04ca2148268437026150a412a4183b12885206920c1d8854290329060e4ca2148164830726150a40af0106406b01a0425) e10TLRRRR

set_option maxRecDepth 100000 in
private def e10TLRR : E19B.Tree :=
  e10N e10TLRRL (e10U 0x564086284763754543214370762381156120086537421005d0c4329b920802e8521d51884c014c250ea8c42060a61186742513004d05433a1288182682619d0854c01340d0ce842a0609a0587654103203301cb2b9a10802e4a2595cc9040172492eac842600a52297564210305290cb392289802642a59c91440c132132ce482a600990696724150304c82cbb22881901940da610c854016984d3086420a0b4c1796435120058453cb21a88102c225e590c54801610cf2c862a040b08579654103204441b24ba990802b1c1965cc8500118c4cb2e6420808c618593721400462942c9b9082023145da550c8400e886f28ca64200a8387946523100541a3ca3290980200c9e5194840c100630eca6842007c2a87653420103e14c3b29920801f09a1d94c90040f84b0eca8642005c2397635421003e0d4bb1aa10081f0665d8d490400f82d2ec6a480207c1597645321002e09c33a1a90801c02e19d0c94400e00fa0540c80985e4) e10TLRRR

set_option maxRecDepth 100000 in
private def e10TLR : E19B.Tree :=
  e10N e10TLRL (e10U 0x8ec504f0c8ec64a80ca9064826aea262c04e2010c64e8a2004a148632741500250943193a08281284618c91d440094190c648e2a004a0a86324710502504c3b290a1800f81a1d948500c07c0b0eca4208603e03967432510024a24b3a190a801250a59d0c8414092832c8e64a2004924964732150024914b23990828124865c85950c007a0d2e42ca80603d0597216504301e81b4ba29908011341a5d0d484008990d0ea64820034c468753214001a61343a9908200d305a51d4c84008960d28e6a420044a868573241001a52342b990a000d289a15cc8410069433064ea8200349498327514001a494c193a88200d24660c95d040069193064ae2800348a98325710401a44c3b2a190800921a1d950c8040490b0eca86042024838574632100202a42ba3189001014a15d18c408080a30ae86c4200404c8574361200202542ba1b08101012619d50c8400588d0cea8640202c4586754302101621c2a3b19080100d2151d8c480080650a8ec6204040318547362100201642a39b0900100aa151cd8408080530cae8642002c2686574320101612c32ba181080b08e590dd48400582d2c86ea40202c1596437502101609cb21ab90800b03a590d5c8040581b2c86ae04202c0b87654321001003f01302307c3) e10TLRR

set_option maxRecDepth 100000 in
private def e10TL : E19B.Tree :=
  e10N e10TLL (e10U 0x64eb2d046d08aeeca6284d02a2b0886424e00c600cb086e4200164865843271000b2232c2190b80059099610c841c02c82ca906e4200162865483271000b1232a4190b80058899520c841c02c42ca870e4200161865438271000b0a32a1c10b8005849950e0841c02c230e864ca200120c8743261500090543a1930828048261d0c859400240d0e8642c0a0120587432106500901cac21b9080055225610c9c4002a892b08642e00154295843210700aa0caa41b9080054a25520c9c4002a492a90642e00152295483210700a90caa1c3908005462550e09c4002a292a87042e00151295438210700a88cba1932880044325d0c98540022152e864c20a01109974321650008834ba190b028044165d0c8419402206b3086e420014c859843271000a622cc2190b80053096610c841c02982b2906e420014a859483271000a522ca4190b80052896520c841c02942b2870e4200149859438271000a4a2ca1c10b8005249650e0841c02922f2864ca200108c794326150008453ca193082804225e50c859400210cf28642c0a0108579432106500841994c3b288004130ca61d8540020946530ec20a0104932987165000823194c38b02804114ca61c4194020866512eca200102c328976150008151944bb0828040a4ca25c59400204c6512e2c0a01025328971065008119943cb288004070ca1e5854002034650f2c20a010193287916500080b1943c8b02804054ca1e44194020270eca8642000c0e87654320100606c3b2a181080302e1d9500c840180fc00e0982) e10TLR

set_option maxRecDepth 100000 in
private def e10TRLLLLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x551757647565234604432123010975321640acc834a3b19280ccb4165d0c94186c6206b2c64e8217188c596732401adc42b24ab9900db1145da0c94106c9886ceb26428134c2387654321096c03e414148904b20a41c01a034129) e10Z)
 (e10U 0x43b01bb123b2b02a2a199181090884b2a398903ad44a5951cc409c92230eac68420dd90369573410281c50bc32a19083c920d960c9d00604098cb086e204ff0495832674017d20e21ac3b09039d069a0d15c805c4032f0c8a4620c58166785432105d209c3a2931883bd03a195cd084189817a05111840ac2250680c41c8) (e10N e10Z
 (e10U 0x54652443523564322100110986732104ce630e214448512302a2250681440c80e02b) e10Z))
 (e10U 0x41bb0c3122a190231b0a3aa912898083c3299208246819e194c90052340b30c6a48209190698635240148c82bcaa1b090288229e550d840944112c930a6420a1c708746532104d41a42a3b18902690ca151d8c40934862f0ac864208dc2678564320146e12cc2a3190823705a61518c8051b82b0ea86c4209bc0e8754362014de06e8148450d023062086207) (e10N (e10N e10Z
 (e10U 0x6516763465345424320031210794356120c4c45324ab9900e361458d255c483178559050924424e0230819603201a06a) e10Z)
 (e10U 0x62c880e6c8ac8e6aa4ac42462012a6c4e2813990a9654271039b684b411a8ba04ec219921485cc27488ca2704ce813ac0e8463275019ce06e81444450a32092182340260c9) e10Z))
 (e10U 0x16111d99508591d60c9145d8cc80804c420c9951c40a740d064ca8e0253a0587654321015501c9b12ba0814e42a4d895d004a72132eac846202a9038754632101b44943aa319008da2461d50d8840a49150ea86c40252489974532610292434ba2993009492161d950c84056906e92ca642055c708576432102843142bb2190094218615cd90840908a50ae6c840248451957432610270234aba1930093811619d50c840538872a6ec48204843295376240124218c2a39b1081380aa151cd88049c0532cae8462029c2386547321014009c2312b9880ef02e50994dc407780f8854124380920383a6) (e10N (e10N (e10N e10Z
 (e10U 0x32b291b221b39180aa1a29010883ca990b205e3219d64c49902f188d0cae864217d8388542763109880e42a13b0985a806a1d8d5040ae28330ca4e286174416856217430ba207605444a112320a420a70046109) e10Z)
 (e10U 0x4427064463153664512500321132085613702476084acb9318a0479249e5518480dd8122af2c28046e78617693425018e422c323a990839d0e1d215884c2370650e8ac26050dc3148751603289414ba40ab019425065e18c950423681b9051128406e022852094168) (e10N e10Z
 (e10U 0x15005d08d984d0d4894041cd18a14434781d8450522460d02848a1824c0d01282602c) e10Z))
 (e10U 0x3ab322ab232921a99101b90218888423b10a81b578151e184814dadc072b084c026cd9099685120435d081c4b290a01b4f2155e4d88501980a4c872ea420d68386783450126ac0cc3b2290982f104dda1490c057881b90521243808a1143084c148) (e10N (e10N e10Z
 (e10U 0xcce84e2a8a8c46a0864426020ed048a62199046769534201c7c22c323a9018e630ca591c940c72d0558151128448c8290909c04183808a) e10Z)
 (e10U 0x752735454327346526241003110983516204ae444b9c289320572119cd2594086858710872c0a2542c34843706521a4a1642193b28856407249cd94412b58330e46c2a815ac16845671032ae009e41424a105320a420a510c2129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLLLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x14dd995018d585049504d08084c259d504c82f3a0cf2ca6802576089769345012bd024e11484c101b40a81881502a069) e10Z)
 (e10U 0x762067653055346461523103422109543762108aa8c4ab1c100a454446165cc9042218c8d2904a6211442c6548271305ca152c214b180c49071158a1c0c6160359051128308a11602480e0e8) (e10N e10Z
 (e10U 0xa884c6c86a4c408260a2420ce70a4821a0834873914520d0216609444a111320b0214621420c80e04b) e10Z))
 (e10U 0x70ee8ac42ae6082a46a2c4c828c6400d0ea846209fe066875423014ff02cbc2a118827f41a5e1508c053fa0b0a8ec6420b543849876231050c1a42a3b18901e80ca151d8c408f40630cae684209a82c6985423104a41334c2a1180a52096594dd084135038d128a4620948166894523014a40ae11484c0d02a0620161c7) (e10N (e10N e10Z
 (e10U 0x480ec66ac8aa848642206420f30a64281814c2689215304ca860cc0a9183261f20e420c509970e88780d0924444c42c0891602a01a08a) e10Z)
 (e10U 0xec8aceca6908e2a0ca064644220ec86430a130e06438721605a93029a10c3832d4980e5610dc842a4290b290e6421520b08765432109bc03f01284509222462114308320c9) e10Z))
 (e10U 0x8425737154327466181632532541008765324103510343b2992009a8816594d1c48109a152ca68e20484d096958341204305134ac1a0812182861a4dc9040ed0a8af284c6208544c8746532104281a32a4398901ca0c99521cc408e50630eac864206c02687564320136012c4a9b210818b05a254d90804c582af0a68c4207dc0e7853462013ee06e2160450c22c04c086227) (e10N (e10N (e10N e10Z
 (e10U 0x2b2832b9aa2109a1a1308118834aa193886092199650dc843038958258114424c42a0819603201a04a) e10Z)
 (e10U 0x215c941105d4dd04d904980d484c821d944d081f520d0eca68240dc903795436120838453ca29b100c88225e1950c48231106ac90e4260fc8328643752107d20e4339aa09045606a1cd15880593832f0a8c46212301678645312065009c3aa1318846103a1d94d0842300178850921450d02906804a1a8) e10Z)
 (e10U 0x2b0a1382b29a318b102a18121889033c298a01357816159cc4109ac4072eca68024df10997853041260082c4b2988213aa20d5a4e10841e30b0eb2702480f14527645830126ac0cab4a409813550565161c40c9b1827a051118320911883081c148) (e10N (e10N e10Z
 (e10U 0xa4eaa8c42a6c068862406c420ea930604395c38876542310cdc1a342b921886550b25609d0c432a8390ec42a8619900e698215403cc806c3b2a1810e5102e1d9500c873100f8252124444c42c089188508a210a) e10Z)
 (e10U 0xeac82aa4a846c8a268624400620ca86430e157206436521807ab90291a0c283b5a780e6150c841ad5b02a930642c16ac625463219879bc03e81504309222462114288520c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLLLL : E19B.Tree :=
  e10N e10TRLLLLLL (e10U 0xe111e10d5d994495048d991c8548400c2150c9c58065c150e4a8c2063220982364017518f01caa1b93080c245248d901c545da0af2ca86420334e079645210319860b41ba12808bf29224dd08144619450ec642a803248678245160317242c492288318bc20e51d8d44805a0d10ae6c84202f45896743501216624c21b9328809c0b250e0985404d05506ce42a80248267623854011560e4b11ba8208a306a0d89c55005282d2ce4268a02780e87165430213606cb8b2a01909702e05d8c15084880f9052122310a1062326) e10TRLLLLLR

set_option maxRecDepth 100000 in
private def e10TRLLLLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2b28a6ce8acb0c84268060644210ca6482e172f02876543210b6f8089b92b2485b780e1cd499242dba06b2ed042615e091592617840af042a3cc31098578184ca459e102bc08a8e5032ca15e029327189650af00cd1128448d02908a1841901c149) e10Z)
 (e10U 0x594d5d1c81d11951880c40c8844c21d950c841c440cc708ae402e220536487502171101cb22c189041d44a58dd14085ad206d2a8704210748c6973542016b442a1cc2b08141d184d651d8049ad086a692ce204d68254756931206b40b3a329c90835a03a1d950c841a680fc049118288941a0510321a8) (e10N e10Z
 (e10U 0x65476565401201534323210653974210cfa1c701304290529092222681444480e02b) e10Z))
 (e10U 0xac0cb0c6e4ec820a6c84a68448602210e8a46c20ab60578534216054501cbaa318901ff44661148c58139a06f2a86c2408348989452361052e42bac31a1082bb1a1625cc49015a8c50eca864205bc6187643521030024cbb2192881c5115e58d085412f086ea70c8420ad03878465321038018cba3129882360a62518c85412d846f086ca240958198743625104c20ae11504a0e02484901c247) (e10N (e10N e10Z
 (e10U 0x6565253454634234302021110976432150c8041c9ab930a06330aa10c5d8943178358454121428c82c0831901881a06a) e10Z)
 (e10U 0x1d1cd4d914d94d89148104884402595cc85027ea452ace6420941d21497521603a2e42a9ca3b100d08160da149c1068e094b06e2c8413340e6378254019c406e1141483183808a150320260e9) e10Z))
 (e10U 0xc5cde150dc8d9588c98551149004041d8c952040dac0cec64a90026d60596352841036a854b1a942009b5425a5214c840de160cb086e4206ec4a65843720137624cac1a13881bb11a560d09c04dd88b0a8ec64206dc3285476320136e18ca9c123881af09a54e091c04d784aca650e8206bc1a65328740135e0cf0128450b0228461061e7) (e10N (e10N (e10N e10Z
 (e10U 0x164607352576654103034223110867523410bf430cc321a8815b412625194c04ada0630e64ac8214c01c782365140a600d4c2b1a10858f065e189450c2f802d0eca846214b815796542130b1a09c3930a9a05f003a5d5890c42c681af0ac482614b80b786521430ab403e214448512302a2250681441a9) e10Z)
 (e10U 0x15c59a1d0d9d5008d4d504d04808425d50c98058fa0ad2a46e28126c8a79534610280e44bb4a29900c9a14560dd89041f0868ae90c4261000327846531025fe18ab1c13a083690b191609c4c24a0550a8e6c204bd82968473150289812bc21b1280c6d0561908dd4062681b905090c406c82907008c1a8) e10Z)
 (e10U 0x131a2c1baab232991bb210209088042b390a01b24815a1d48410dbec072aec48206c91099857201436fa81acc312081b38225e5a08500d9c10b0b26c4820e08547539642107041c3b42a1881379066596104c09bc82b8854124380921243081c148) (e10N (e10N e10Z
 (e10U 0x6327446351144521302025130786531240c0841bacb1a08166a1865a08c15070f0878152122450d02a0829901303206a) e10Z)
 (e10U 0x29b322b3a29931ab0910209900832b9a0c1056c81948dd86012cc40b2b08c620565d41893641702b1442e2150490c4248610a818816089) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLLLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x3ba92b1bb281a1a8b118212090843b298a1059041991609c4c260054ca850e6213001c687435210bde076114248518340a819012826089) e10Z)
 (e10U 0x576143306747526245531413220109514702368e488ba4311a80c2f191161cc418a218c48b0e6204cd7c617482536017582a22c13881b43d14592040dd4a2e88ca8506e2c0c6c2a54281730668214aa0418b3946d0995005a0c9e39833904910940ae021858106168) (e10N e10Z
 (e10U 0x32213a1bb2a9282088199083aa1cc09067f06990de2480744032d308a40639d013789425031ce805e41444850a304a8218609603404a08b) e10Z))
 (e10U 0x2101024810c6a4e628864ecaca864210eca86420b7a068765432015bd02c3b2a1810ade80e59d50c8416f20d2cea86402b79059675430215bc81b4c2a19082de219a6150c8056f10ad30a86042b78837895432105bc233c4aa1900ade115e2550c0856f086ca9306420b78266549832015bc12b2a4c1810ade08dd5224c8416f02cea9126402b78157548930215bc09aba41c9082de0395d20e48056f01aae9072042b780b8765432105b803e11484c0d02a0640702c7) (e10N (e10N e10Z
 (e10U 0x3a1b2aba322b2909a01010898340aa391865422a1d9504c830f1078252121450d02828c1881901a04a) e10Z)
 (e10U 0x8ae6ae88cec86ca42a0642240612cea8426144942957632104aa0a09c312b80a5622258d4a1d042ae838ed064a8213d80e537816402abe06e11414a110b2092188340260c9) e10Z))
 (e10U 0x527675154367645135446032301212076210843547304caa39930823849161d0c98411b988d308462a08d8c279853201446a60b49a38928234249a115c480cd7122f22408c6a8cc8594831702545a24b0c9a839223211615249804d18852c690a2e048c02574518630245e0ce8150428c42063801c1a7) (e10N (e10N (e10N e10Z
 (e10U 0x7545626446550320312214130684572130c444944a2901b0e1c20dd259480c710087a050911430d0222831903801a06a) e10Z)
 (e10U 0x77165536653075461342004123210786543210820434c329a100c10215e5950c08654106ed0a684210404696854320182022bb4a9a010ca810e195d0c842570710a8ec46212a8348457263109541643b1aa1084ad0721d8d504820b0352ce6a8205058198764532108280b4b3a29900c140561d950c086088270ce86a4210500e97643520182806c33a9a010c1102e1d950c8424300f8251128444c8290909c0268) e10Z)
 (e10U 0xb00ce8acce68ac868a46624422010a68e42c0fb2128465721036e908c22b00939b7480e550c9d841f621928ac4e026dd1099465107236e882c249930a83e8129d0e589441f4068e926c2a04bf01593687105267209a1c30ba8133903610e4581497e017c0489142a091130430c2188) (e10N (e10N e10Z
 (e10U 0xe0c8c2a4c68ca8480644a22612ce246a099a045981723504c0612c32a38990669059e15098c430f00f9050921430e022286144448e008a) e10Z)
 (e10U 0x28aba9b2a0a32993212188118084b3a1a900d2d416591cd408693a06d2e86a4034a48569473502199841aa4b140985b3129da14d0086cf086ac72e80256d431765834201a2812f012244504aa0941c04c02c109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLLLR : E19B.Tree :=
  e10N e10TRLLLLRL (e10U 0x118055d2150985180d49cdd8c9148c4041d9520c80491c22a8ec7040248a09853721460240914b2c219008af486498520d408ea1528c6b04023c50986453271016682c3b22918809740d6610c984090988d2e6824a0480c26984532011e4609c8a93a3011f22924d96080487912b06c48e20464857856423101224191bc8a2b011e1895260d88045e0c2870c4ae2042445768453210128219a8cb923011d0c959260c80484062ac7048e20388236543827102380abb2a419080a204cd19ca144075817a0541033202c058326) e10TRLLLLRR

set_option maxRecDepth 100000 in
private def e10TRLLLL : E19B.Tree :=
  e10N e10TRLLLLL (e10U 0x322c3ac3a3231a82b10a0b41910aa1990803b21c290806e861d9520840c36c22a90e4c62019e0c5487261300cf0532c39a0810578261d9504c081f40b0eca820640fa039658324100d8924b2c190a006c48a59610840c35a432ce86a4201990c9674351200cc854b3a9a08103f4265d9144c0829a0b2ec8a206414d036985324100d86234c2990a006c309a6150840c35982d28e6a4201988c6947351200cc4534ab9a08103f225e51944c082990af28ca206414c837594821030d428bb4aa118085c115da55080c42e086ae93042061a8316759423010b812b3aca101885c08e1d524c408288330eca864201400d8765431200a005e81503203402c405) e10TRLLLLR

set_option maxRecDepth 100000 in
private def e10TRLLLRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xbb1a30aa13aa301a921019908843b2992085c011619d4c8502e18870eac8642172038863751420a9a1a43a3129885c10b25d8950c429f8390ec4a82615f01a796534102b000cc3b2a11885380561d95084c2a082730ca486213f40d876524130af405e11424a111320b020c64142189) e10Z)
 (e10U 0x102ceae68eaca86a4680c2684240210eca86420e49069746532017f882ca3b29810b8340de590d44820c914f268ac205048897856430217f641b2ca39908418151da150c8060588aec906a420e542c7468351206941533ac219083430999d520c841e982d0ce86a240eb80e87356420170406c1bab2010b2702de1590c8419180f9050921430c829070062208) (e10N e10Z
 (e10U 0x19519958d50c500c8c088442551a04c833c82d2ae8c62419d013967534120cf005e094849111340a1230609183804a06b) e10Z))
 (e10U 0x567685435174662043722553214130087654310254d80bc2a08131a6080d6520dc84152950a926e4c02a90547594821304a82932ca41881199146164c9c500c4894cb28702045dc497693125404ba233c4a100a9a3210e14a51c4c131054ca728e204a7c297649215303e8134b2c2101899508dd44a518c14982d2c8ae62405941387415632049205d8118418c12c08c10a227) (e10N (e10N e10Z
 (e10U 0xcaeaca8e868ac428640026421126a4c2818d88a983521064c1841b2cb8990263e1860dc410996ff88780d0924444e0250891602a01a08a) e10Z)
 (e10U 0x323b2b2992398b129a1821100883cb228918508249e50d88416839230d284a6034184c8596214039f422c324a99085030e20d65808526506306e4ac0834081a9756143209a607641444a101b808a212520c4109) e10Z))
 (e10U 0x195dcc594951d8194d95090c90c80441950c861c0b240d0a8ec462058d307458261302c6944aa40819316248601065498cb0a24b0e8c462058cd04785261302c6642cc20819316230420525498cb09248300b2c465844c1408596232c21668150430c20c40a816167) (e10N (e10N (e10N e10Z
 (e10U 0x820b1301a122b1a2b29901908842a118bb05f18190a14c5c1af8c0a84630a0ed7c603876543210bf203f0130430a22245211428852089) e10Z)
 (e10U 0x3239b2232aba2aa01810b019108983b21c10a849184951da0840e304230ea8064c323a039645307126e082b4aa1b809370225d4ca59041f3838e7290a02511c1937498051288e0acc2a3909848d04e1d9490c424581bc0491122a085160430c2148) e10Z)
 (e10U 0x467465733546554762412013231005876412036e540bb428982137180e559085c0db7a0ad3086e024d3c8946938251064e2a3b49c10a033b149508e5d841b5038c7290a024bec193649805125ca0acc2a390982fc04d921c94c057d01b884911238085160430c2168) (e10N (e10N e10Z
 (e10U 0x3aab1bb2181aa0b1829209108421b90b2860709a50c9d8543038358152122450d02908a1841881a04a) e10Z)
 (e10U 0x142a21b12b291ba31a8a11888043b2a1098583c0a50d49d806c16028d0ea426138a039865721309c481acc219388581311a6150c842be982c8730e42160438754982310afa18d2124448c42c08a1442901a109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLLRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x15018d9d21c59490d88104c8c541e150498c2f190d0a6ec842167c389642753109700e42b9320985d006a5d0d9440a848330a86e2c4176416865317420b9a076114848512340a820a640460e9) e10Z)
 (e10U 0x3a2b3a323a29022899299183109884c31928a046042a258d49042301292ad084621190346759421305dc193b2c921882ee0b165a0904c2320558851130340a21840c80e0c8) (e10N e10Z
 (e10U 0xae68ca6a6c8c684004242212c904e603a0429546297031cee0ce815042506320922146410a3808604b) e10Z))
 (e10U 0x423abb22a1812a39bb0ab18101909084b3a90a182d441a1d9504c0960a0b2eca82064b6103796524310422463c32a18812c3225e19504c095510aed28a6420b68587685341025b024c2a3b18812c80e1d52188c0508068d0ae84260b08328567243104321643ab1209820b0aa195d0c40901852af0c428609f02675684130241c12b42ba08191fe08e1951cc805418390ec8a6240af41a6874513205500b3b4289a101d803a1d950c8053e81b0eca860427fc0b68754032153003e115048908b20b0184307) (e10N (e10N e10Z
 (e10U 0x108eac88e6a82ca40c64642201304ec680396834795162430cb20b34190baa0658039e1950c8430680f8252121450c42a0909885103208a) e10Z)
 (e10U 0x6eca6e6a86c8ac80a6842042420ca7042e8156206972584610aae8a4b4109b8252c414e5610841a97942b242e60d13dc8385467302195e03e4148482e0214460c8190320c9) e10Z))
 (e10U 0x5d5c10d5dd14d1890199484cc088441e150984c10dc14d0ea860427ba0395846210343688cbc29a0091ee40da614c90410f98912ca2680476c857695314203b623339caa1082200e1d52188c4104868c912a420674031945826301412163c24928981d00aa195cc5080d084d2ace268046842558794302133c11c3b1aa10819a07219d14c804cc82b2ec86a4206640e87654321033003e09504a0c42c049092267) (e10N (e10N (e10N e10Z
 (e10U 0xca8caec8a66846280a4604220f06824ca184486894532061c2641b2bc21900e18185d08e18543090358452121448e0244889502a01a08a) e10Z)
 (e10U 0xf0680eaec8c44c8a6642a48a620210eca86420db2068674532016d902c21bb2810c5380e59d50c841b620d2ec8a6402db1059347650218a681bc9b2a010c8f20e0e595008647886ca93064212b4347659432018d412c32a4990846a05a1d950c8423300f8452130340a818815032188) e10Z)
 (e10U 0x8e2a8ece884a648626a4c64a20020cf0682a40f12068345726017b702a433a881932680e5d52048c1ed2252eca86240d650369374510278244bc9a40a8130a215ce5914805e6092ceb262840d44266753941207980d43ab2190835602e1d9148c418200fa052114340861842a062188) (e10N (e10N e10Z
 (e10U 0x1d5519c111c494cd0944d8804190e55c84338055885113040ce0248819602c01a02a) e10Z)
 (e10U 0x3aba2019ab231329189a92100884a2b1938854f41a1d950c8429da0692ac64e216c88678654321099e41a2cb39180db3145da150c842cd886a8d26e4215f02a756842310a0011e115048909320b01901a01a109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLLRL : E19B.Tree :=
  e10N e10TRLLLRLL (e10U 0x22b03ba2c3233a8b13aa9b2119919008832a1c39080ea861d90e0841474c2286ec502a03a60a87652104312101caa4193880e84925960c850073a450ad24620839d219374281601cc854c21380a98e140d6610c9c4074188d30a6428039cc25896231041ce609ca3940b00e622a2491c054c70906e9270420c398514298071351c221a39cc10830e60c492241c4d470847a0540c80d00b01a246) e10TRLLLRLR

set_option maxRecDepth 100000 in
private def e10TRLLLRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x465207636442604315031213250832647051ac085491b2380add8424e1895c052ec912ed064a8213c80e538716402ba806e81414430c32092188340260a9) e10Z)
 (e10U 0xeaca086eaec48a0ac2866408264208ea2070c50c20659437612085e4c41a49328835e0b194e49c0518a052d27020ea50ac2683429651085c0e29b14c00a42b06591c60254a1302d8454128308981062508a108) (e10N e10Z
 (e10U 0x54654334652334205011210982763401d021a6094848514310a8244621420c80e02b) e10Z))
 (e10U 0x1a1d5d99cdd5518c6190c8094d0804421d90944c15fc150cea62084ab603985236410588864bb298a011fa41625d4c410959106ad26e4820b38545748623104d21a42a4b90981d60c995260840ce4862ce924a620a902c8659241304e015432b90a1818b0999d60c5008c004b2af0620848d8238754613203820b342a39180a5e05655d2080c52e826f0c86a4209840e87654321037203e21424c0d02844c092267) (e10N (e10N e10Z
 (e10U 0x3aaa3a92330a98119202090984ac21b100e101261d94c9043228870c9264e038d025785634210bf811c3aa3190864c04e1cc9194432701b905810a414c0a888c150430e00ca) e10Z)
 (e10U 0x3ab0993a3b1a8232119a12810884b21ba900d344460d9c9410699a06b2ec842614a083649327510a642633c219280d3111515a5cc40a5e062ec9064a0349c2587654321098e03e09504a104b809412831034109) e10Z))
 (e10U 0x1c31bab01a4029a323a3b1a90091088322c193881f2892550e1c840f9230b306842e0780c279643210536c60b4a1c13881f1251e10d88414cc123308426c0a6608579042316538841aa4c1b9081f11a25218c4814cc0c2e9024c60a6604980924136538821c29b930821ea0a64d2085c14e204ac8650e20a710199352716043d40ae03444a0d02881901c207) (e10N (e10N (e10N e10Z
 (e10U 0x6aec2a86e64c8a0c8a20644211262a4e817f886783421065bfa41ba49c0902dfc1465214408dafd887a052110c14d0224829903203808a) e10Z)
 (e10U 0xecab0e8a4ac8646a0c82686404220eca870420efe0a67453820177f04c3b2a118842980e5d950c84198a06f2ac86402cc483549832610946323aca19300c7d1155d24c98423e84d30864ca20da00e8934265016d006cc32a190845102e1d9508c421900f905810a308a415029062188) e10Z)
 (e10U 0x109d91515a0d50dd914c48c400884215d0c9805c9c0b2ac84e260ec90a97543620176284b4c292180bb0305d6518c805d78a30c72e4820e883457492631073a164c29b1200b5d0561d8c95041cb81b8854124308b013023046128) (e10N (e10N e10Z
 (e10U 0x2130476456651325413032210769321540c2e2343c909a02e17115a244c81530b8870e6c240a986423793261405c320acc18932a061903a1d848114f1700f80d0930424c1290921a0448700ea) e10Z)
 (e10U 0x1919c8d904d9d14094cd14808442614c5810ac2914ed08a246165452869452103b4828c21bb29085850e2119c94c42a70590a86ec24162c1a867315420abc07605504910a320b0212620460e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLLRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x56365704624531643241223501065874213096301cb2c1a100d154865a11484c2ea206d2a9064033b091598742130bbc41e1160460c22a0540c40b01a0a9) e10Z)
 (e10U 0xe2cac88624ce8e608aa646a442020ace6830410fe0673456280174b02c3b2a19082e880e559208c4240a252eac86420c6d036935471028fa44b1caa38814751261924c5c822e04d2ea64c820e840e83265740189c06c2a3b1900ba002e1d9508c421600fa05410c308941842a062188) (e10N e10Z
 (e10U 0x31a30a81912a011a29218886114148918320b020c5410a2c08600b) e10Z))
 (e10U 0xee40a0ea68e8c4c428aac840662212ea82c046ca50996714053263e82bca9b0920317249e54d8049188122eb0c42086c88617584160325f024c233a90983270ca119d440c9930630cae24860c742678562341063612c23932898309069e18d50841830338858114406d0284460a8188) (e10N (e10N e10Z
 (e10U 0x2a283b231a9ab219a1089010834c2118a863d309e60904c171e982f206842cb8b483807342165c8821b9ac1308265e0a64d4a059032f02da054108c14c824482918320b00ca) e10Z)
 (e10U 0x160585d95890ccd4094d084900424c9519c066021928c64e0a34890a973240651a7c8334a99380a568225964c81c529e08a4d082ea6158c0e5124867039b806e814243101b4088984340680e9) e10Z))
 (e10U 0xc8e8ca8a6ce68c4aaec6402864204212a90e64209b5305943872104d84c3c293098226b246250c5881529913128462c0a6e48579431206538441aa4c1938826c191d6188c411358c309264c20a6e4498491326054a622ba48981329c210d90e1c40952d063285006c2a8c4259240863154620ce03504a0e02181502c1c7) (e10N (e10N (e10N e10Z
 (e10U 0x11a9238b3b2a19a2082810990349aa389062222a0e55d040b110a39050924424c8288849c01c00e04a) e10Z)
 (e10U 0x8c2f0ea8e0c8a8c446a06446220b0ce642812f4a235847621097c2c3ac1932084c4131916085cc25c84d0e684ca2130c0e87342650198206e09444851838094128308260c9) e10Z)
 (e10U 0x2ab3a1bb2b29821a90a31192090084c30a1902bd7606158c481d1fca06b0ce24068f78a15492763107f62c22c9b90b03fa14950e19c48198070c90ea0426c80317438265106a21622bc0b011b440a5921c8144dd504aac810e426c301958417306279409b3c09aa0136f03561cc49901c200f8452120c44b0228621141c8) (e10N (e10N e10Z
 (e10U 0x3a932009b3228a90a1919208032c21938864e1161d90c94432b086ca7048e2180425875643210cd011bc2a3118866904e1d5098c42ff0178154124428c0ac0861a0430700ca) e10Z)
 (e10U 0x867173626452743342245153100943761520b7a83432ba1188523415e18d49042dd10cf0ca846213c085658473210b7c28e115048909320b01901a0160a9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLLRR : E19B.Tree :=
  e10N e10TRLLLRRL (e10U 0x161d0d1d85601c99d5918c894d04c408425d58d0840a3a18d2a7084204f49879538024126a493ca9c010a135245e558d084077918f2ac682404288a79563410221444bcb1a8a100ab219e58d450085590acb30648204f46475983204126a313acc1900a135185d64d8904077898ed2a682402ac4a76953410215624bac9b0a1010a119d64d850088508aca93042604dc3265498210326e18bb2ca0990108099d96504c088404aeac9262404201a7564931022100cc3b2a190810603a1d950c8048301b604510a340a8206326) e10TRLLLRRR

set_option maxRecDepth 100000 in
private def e10TRLLLR : E19B.Tree :=
  e10N e10TRLLLRL (e10U 0x12151cc20d51c49d4d950a0dd85081880441da15084c045c84ed0a8420622e418765432100e501cb21c290808a4625952048c042a252ca90240621511943627510100864b2b9a09006542a595cd040832a130ec8a46201310687645230109882c3b2a190803c40da520c944045148d2b084260214a269584210310a50a49932b88080231e1950c84026114f0ca86402130896953714200ca4334a9b8a01065215e19148c401e106ed0a864202244c7685432100e8253b42a19008741259e1148c403a08ccf08a46021d0457685432100e021b2a4399080880c99521cc80444062ecb0846201d4267658423010ea12bb2c2190806a08d9d520c8403a834cea9064021d4196754823100d409c3a32990806603a1d194c8043301b0eac864200fc0b78546231007e03f0114428b01a04e5) e10TRLLLRR

set_option maxRecDepth 100000 in
private def e10TRLLL : E19B.Tree :=
  e10N e10TRLLLL (e10U 0x4e926a8e6486506f084c2aea60c480ca20220ed08462a00c64276842310506320aa319438803083215909c4c0164150ac84e2060b209586241730059032c3120b8182c8161d950c84010c0730c8642a00c582986432105062c0cb21c13880304525951c84c0162252ca8e42060b111968214730058834b410a38182c41659d4d084010a06d2906e4200c0a86957412300585134aba090182c285a6049d0c016114d3024e8060b08969735241004241aa4c399080301c2165c508c0160c50b2e284060b061589172430058292c48b920182c1461e4c9504010886c872ea4200a8384637925100541a32a43909801f0c99521c840c0f86306ce52a200a82c94582713003e154a2c1388181f0a5e194c90400d04cf0ca648020682587654321002c119c313ac8802a0721d8d508400d0350ec6a84020681949528173003e0b24a940b8181f055e19148c400b026cb2430e6007c0e65921870303e06cb421298801602da6090d4400b00f90520a4188604) e10TRLLLR

set_option maxRecDepth 100000 in
private def e10TRLLRLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xaeca8a70a8e68cc064862442020f2ac648215e486986524301b2c42c3b2a19084fe20dd65908c42aa08d2d0a4860365045867543210a1621ba2c9b1085c70aa595d0c842b78472a8ce460343c1597564321097003e81504250632092212640e0149) e10Z)
 (e10U 0x8476457631342724516533201102078436215081c493ca9b2100bd724615d8d0841c68d10aec64820fc86495673104276030c2b9930a03fc12a5d8d14805880930ce462a810244687624350179222c21bb29083910e2151d840c9d58630c6e0a284b9c2987362451063e12c2993b0a040106a1d0994c05bb0338458111428d02a0819181e8) (e10N e10Z
 (e10U 0xcc0886ec6a2aa6048464220d2af040279d031745081632cea0ae416043103302a8218541243208604b) e10Z))
 (e10U 0x46527435610456727632145123301067583120452f10b3a142881a96845a4c9205414a9148f2704c02a50548593721404a82933ca41081a56145d64c9850128894af24306085d84975921364051a233b4a1902896710e54a0dc50131054ce7290204a4c297649215303bc134b2c2101898f08dd486118c14902d2ca8e62405f01376402835149405e0560418b02305810a227) (e10N (e10N e10Z
 (e10U 0x1954d85d115184d44c8c84081da1144c831208d0d28a460384845654872130c72193aa4c18816100c6194d1c8430d01d8158114428c82c084948418b00aa) e10Z)
 (e10U 0x4766544562546540232310123106538217409ef034c10a182bcf640ce5214805a7a942b2e246c11320852756810349b203e4148482e0218450c8190320a9) e10Z))
 (e10U 0x6474784733076635154322146500122107643821502bb093b2a4108195c8461d95084c0a44072c9064a20575249658420132b890cbb229188148415a610d4840ae990d30a80426570c179465321029044bb4192a081381325a08d45009c0950eca864204dc496985413201b6233c32a11880bd1166191484c05e886ce7048a204e02c9658431201b61543ab219080bd0a5a4a0c55009c04cf0ac846204dc2589465123017a11bb2a419080db0725cca105409c0352ea8c62402f4197923814502700b3ca2b09900bd0566151884c09b8270eca864204a40e87654321019206cbb2298900c902de51944c806480f8450930304a81603e6) (e10N (e10N (e10N e10Z
 (e10U 0x41b8a31ba3ab29200b2190a89004c3229180cbd215e591480c6a1906ed084a6216984c867354102bc424bb4229180ddf116591cd440a5f0530ec8a64217700d876453120a2a05e09504850c310b02226804c109) e10Z)
 (e10U 0x19d4d1c94dd0d9404855910c4848021d94c50822ba0d0eca86241141037865134208ae433c329a09045020dda150c48240086ea70c8421228385482763108ee0e43b1aa0903f106a1d8d50806030330ec8a46210fc1687645312075009bc321298843f039e190d4481d40178452122444d02a06404a1a8) (e10N e10Z
 (e10U 0xec8eca80a8426264064218151122460c8290921c0430a21483400c) e10Z))
 (e10U 0xe8cea88c6caa8c4826a64046240210c86e24a0ca21265738210467d08cb2398a9032849255e0c80519f2428ad04e602d882c8459260315f6153a294b180afb072558a1c0c5b10358450930304a81602480e108) (e10N (e10N e10Z
 (e10U 0x10ec870a8a44ce860462642200ea9264c2199426469732801cca12bc32a190863808e150e58843328348f06d240399419986452310c7009bb4192a0863802e5a08d14431c00f8150928450c42c08a1825809810a) e10Z)
 (e10U 0x20d9499101c195114c80c84844c25915c84c2bca250cae4628155d03695427310af246343a992085572159660d040abd8c2af0c6428143043756823410a1812f012446103288941a0510320e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLRLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xaceaa0cc86a86a4c248640462210e4a60c2979505785236041bca4512c31838a5dd11549a0dc106ee854c4e290a613700e2617458039b806e11424c101b20a11422c0680c9) e10Z)
 (e10U 0xab82083b2a199223131a990290884c329209845642a591cd440a2aa1312ca84621158946947530128aa48c2cb2190843a1456258d04821d0938851130340a21841c00e0c8) (e10N e10Z
 (e10U 0xca8ac6ca884684606420221268e42ca1a0c26954376210d0a0ce41414910a320a22145410a3808604b) e10Z))
 (e10U 0x19590dd989d4589cd5091404cc500842591cc85416a2452c6e4820ab3d2187321605457281b4ba192882d4311a5cc9005567982f0462ca08ae485857326401550262bc193020a0212a19cc85500e588d0ce84a602a58456874250313e021ba9c13200a020b160dc9810554054d06e428a072c268647253013e012b42392818a9608e14c9d900566038b046ec082b301a8754613203ca0b432a399009f9055a115cc084fc8270e642ca809980e87543621036403e09414c104b10a81602e7) (e10N (e10N e10Z
 (e10U 0x199180d8d1504dd4d409084841da54850c30488d0d24a280796045689215043cb021b29cba1086570e21d950c8431000fc04c10a414a4248889a0511120aa) e10Z)
 (e10U 0x3332911a2a1b13982a1228980883cb210a9854121a1a509440ea08930c8ea642154838946752301aa41a432b921884ba0b21949d0c42918392ea6c82054c419857361420a620b6414848905310a820a70046109) e10Z))
 (e10U 0x11d5191cd490d6105d58c9d88c840042190dc85410422508c64e2a08210a68473251040652342b990a01a8289a15d0840ccb142d0846ea208488c6852371403ce453429a38811cc2261d884150cd9106c90e46a2080c646587231403503132c3920819961859209cd441090a8cb04e628079c5265837410239828c33900aa19b210e195d0c840b20470c8ae64205c4138465372102e205e41484910338082870267) (e10N (e10N (e10N e10Z
 (e10U 0x2b21b28a1b22a9189b201100849a3ab08160d4851a560408f060a3a05410a412c8218610d01900e04a) e10Z)
 (e10U 0x578345756426473536012432121008765432107b0834bab21900bda4165d194c0863ca06f0ca86420d2c8679654320169242bca329810c7c20dda150c0864e886ecb06842128c2c764835120810153b2c2190845e0999d0e1484255838f0c86a4211c40e87653420178c06c39b2a010bc502e1d590c8422a80f8454122424c82c0640621e8) e10Z)
 (e10U 0x18155d1cd509d0cd58118848c08441d15a08c41e9424f0ca86420efa039748513027a290cc32a190837f40e24c91d405e8118b2e870240cc08a59473182062c4332c9a1380b8911558e520805e785306c84ea20da80e96324750174206c3b2a19082f302e1d5908c418700f82541243808c122310681a8) (e10N (e10N e10Z
 (e10U 0x3b2b2b039aa118a2989218108343aa19086550959e150c4831a846d0e8a64218d415678453120caa09acb9a3100e350355e50d80871a8178450921460c82c083182540b00ca) e10Z)
 (e10U 0x1d591509cd18dc54c18d14848042150dd8842d723106a84e2c152d0a384251760ad64318b122c38598039d48c618127b01a4e2c700a96280b5231608749b803f01244450a28890950488a40e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLRLL : E19B.Tree :=
  e10N e10TRLLRLLL (e10U 0x6478745435842347311762256153201008746215301ad0343a310a818d68165d90944c06b2152ec84a2063590979536421019e4c449ab12080cf251e59490c4060918eb0c864203507065981324019a3132cc099020cd18659d508c40600a8ed08a426030c5276845210318628cb4290a180b411a5a148500c5a08b0cae8642030038964851230186194b24289018c30c5d960904c05a054ecb0482062d02987654321015a0e43b1aa0900a906a1d8d50408548332e6ca28402a4169736514021520ac3b28a1900b203a1d9450c085901b885412438092106366) e10TRLLRLLR

set_option maxRecDepth 100000 in
private def e10TRLLRLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x33ab122bb21a93018910299a0884bab18a105d141965909c4c2e8114f2a86c20564889876524310b9e076215049102b809412831026089) e10Z)
 (e10U 0x4c08b2a8cc6a6b04c8e6426840220d0ea8462101a0565487213080d01cbc2a1188406416551e084c203206f2ca864210188949687123080c41c34aa19084061251a5e048c203086ea92c62410182948796132080c12c2a3498904060651e1a44c820302b8452130340a81881901c188) (e10N e10Z
 (e10U 0x53065456324364022143110983765102cfc1c621444c103302a4248681440a81602b) e10Z))
 (e10U 0x23c29021c133982ab23a98b119020883b2a1c0902c48299d4d20409624130ec6420a89de03986432510586c24bb190a82272415e588c55013910ca930e6420b08706548732105601a3aa4c18902630c95d224c409318630ace428605dc266857423013d612cbac1a01097408e1951c8c40f582cb0c4e28065dc157953840122e809cb2a1b8901f3039a54d1c408f981b30a68e042a480b76854321046603e2150488a125060930287) (e10N (e10N e10Z
 (e10U 0x154dd9d418d5118cd08440884224d485d032510cf068420cb88c83649183205c1028ba42900b1e4410e4ca18501724863a054109412c824482990320380aa) e10Z)
 (e10U 0x206557476323534162360514210867425310a3e864ba9a3009515425e58c855027290cca904e2613902a6874352109d607605504890c320b0190128260a9) e10Z))
 (e10U 0x57656743547627254623354132010108621537403b90343b2128189a380e59610480ceda42d28ae6240750925483762103ac2c32ca390981c11495a51c480cec8a2cb264e8207404c57942610330024baca10b181cf1199e14500c8bf8868c724ea027202c57482610338a14bb24192881c7099a15d0c840e2046ae490c2065b0198654732102d609e81444608a2147010a227) (e10N (e10N (e10N e10Z
 (e10U 0x33a32b932a2b0b981a29a1100884b4291a00dc3115a614c8106e1886ec72a842172038984752103a6c18c4a392809d360a61d8d5084287838f0c68a24143c1a986543102bd20ccbb2a1188546055e195084c27e0270eca486213f00d796524130a8c05e11484c103302a824864144189) e10Z)
 (e10U 0x763747553425351642610412321009674251306ee854ba293081c6342619d5040c99a206b2ce6428127ca26875410327bc41bb429a081498125da54c500a4e08aa8f0c4261274325683741206600d339ac20813090661d8d450820002d0e6ac2804f901576845103273409c2bb1a10844b02e1d94c9041d600f8851121442c22c0680581e8) e10Z)
 (e10U 0xcce4c8ea860e6ac4846a2a48262012ca642e80e590697542360170a82b42b98920392289e55890c0591142e906ca420e34586583724107222a421bb29083940e2151d8c841c9862ea902c460e302a86472530162614bc2132988312065e1098d4418c82b8458112424c82c046086188) (e10N (e10N e10Z
 (e10U 0x32a1b9babb1201a9aa10108883aa49b09066b0a9d14e5848335835845213040cd02a0819901a01a04a) e10Z)
 (e10U 0x656345256437460253401212310876541230b42833c31289a059121990e1d4842cf870a8f04c2615302a687435120b3007611504850a320b0190128260a9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLRLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2195c98d5094c5098d095850c402151d88c42f920ad0ae846217b485658472310bda22e11484c103340a81901a016069) e10Z)
 (e10U 0x7504516344652307541623021213096543721088c84c3a9a130847641594e1d08422b0710a6ec24811c4328547623106c218baa4130984530a9d920d484225052ea7042c80fb4267648325106e612b298c3920461069e10994c421f0338154124428c82c046086168) (e10N e10Z
 (e10U 0x73645314625353424200110874632510d0c12e05604510a302b02185810c2c08602b) e10Z))
 (e10U 0x20ba32ab1a3212b11a90a190080982a3413809b0d82595e04810d8640730ce26048c2d819576214035ee82a4c2b0901af62455a4c9d041850990a72e4280c24327398541025e60cba4b29018afd04d5da490c418401b905810a2a085150430c2148) (e10N (e10N e10Z
 (e10U 0x14c151cc91d598c84c80950441a610c854321984d3042860b81cc1872541063ca441c93a280b1e5210dd5258840f2886380d2124444c22c0891502a01a0aa) e10Z)
 (e10U 0xac28a4c6e6a8acc6486840240210aec842614b2039586421309c681bcc29a100d1c305a51d484c2af906a8730e42154c38654983210a2818e41444a0c8290520c40b01a0c9) e10Z))
 (e10U 0x159d5cd50c98c59d49c15189090c044218854dd0127c0d0e8c4a0628f60396251730449e84cba130289a3d40da5214c8412c160e9264ca2095c4c7584361024ac24cac1a0b1025611a19d50c840b10870a8ec6240944329546713024a218caa41930824b09a195cd048119046ea870c40292c1996537140246409f0128450b02284510a1e7) (e10N (e10N (e10N e10Z
 (e10U 0xece086aca846c86862442a200d28ae42618a492784523160bfe41b2c1938a062412a15d9084c310087a05410c40cc4244889883801a08a) e10Z)
 (e10U 0xcaec862c848460caa66a484202108a6e42c12f1124826370159644499432380acbf1251d60858c25a04cf0a42c8612cc0e51276840396e06e815043101b08941842a0620c9) e10Z)
 (e10U 0xc64ae84b0ec6c8ea6c84228a64200d0ea82640fc6068547621305df01cbc2a09903f141a5519c84c177a06f2ca86240fc48a4987612305de41c34aa18903f11292259c48c1778878452130340a81881901a108) (e10N (e10N e10Z
 (e10U 0x1cdc98559490c855450d084c01e190d40870e9078452120c48d02a0831901502a02a) e10Z)
 (e10U 0xa8302eccec886a484a0642460212d08642a16f142958436102a82a0c39b12820d6840da520c9442de148b2906c025504a1786325401ad0429bc312820d3c10dcda0950069e04aeac6308416ec0e8765432109c403e09414c104b20941902a064149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLRLR : E19B.Tree :=
  e10N e10TRLLRLRL (e10U 0x1d9595c11d4cd1595048dd8c4090084482150c85d809d40d0e4a62c084f20582735106427901b43a1a908126321a1d50840c95182d068ea4024d49878536214026e4943a1930a80f6229e094d841086112f0c8620a44248363874502126a343ac31920813719211c8d94407b098e506ac0284304976834150221222c31b92a0810b0b20d1c98540558550c6e42a80420268432765101560e41b13a8a010b06a0d89c51408402d2ec42a8603940e87143650212e06c0b9a302909702e1d9500c848380f8454128308a1062326) e10TRLLRLRR

set_option maxRecDepth 100000 in
private def e10TRLLRL : E19B.Tree :=
  e10N e10TRLLRLL (e10U 0x5a01ca18190d499d505591d15ccc84c80421d8d508403e2312ea6c48201ad149753621400d6894ba9b108206b44655cc9904035a192ae64c2801ad0a9573261040d684bc329a10807c2a1e558c904035948f2ac642801aca27956321040d650acb91b20806b23165c8d850035914b2e46c2081ac897685432100f8383acb11a0806b191d6588c500358c4eb2c462081ac615792634100d62a2bc9318a006b1495e498c410358a30eca86420118388746523100ae1a43a3290980570ca1d194840c2b86308ec4a62015c2c8476251300ae15423b128818570a521c994c402b83890e4ca26015c1a4872651030ae0ce4148490e000e3e5) e10TRLLRLR

set_option maxRecDepth 100000 in
private def e10TRLLRRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x764463285165574312120332010867532410b082334c2a1180dc41161d950c842bb8872cae684216102a795843201b8814cbab2118857708e1d518c842c40390ea8c64215341a974562310a9a0b43b2921885a6039e5950c806bb01b0eca864214740b975642310a3a03e054249118310a8248701221a9) e10Z)
 (e10U 0x1989055d9d550c9cd40984c90404c21d90d44820e2152e8a6c402f550987654213076081bcb290a18392219a1d4d048191106ed08a46210645467845320181a28baa4310983910c915e0984c1a60550ec8a4620fb81687654321064809b3c21298836e0399e14d0841940178254121430c82c06404a1a8) (e10N e10Z
 (e10U 0x1958dc9900d51054cc840841d9644900f3c04aeb12420879f023658274103cf40ce0940c9118304a0a50701282901c06b) e10Z))
 (e10U 0xec290ea86428cac70ca4804a4066220ec87042a0ab2128754632104db08c3990aa3026d80e5920c9441562492eac862409b5219731256404da82b4c21a9082ac321e59504c8136982f2264ca809b48987643521052224bc3211a881eb11661890c540f58870e8c4a6207ac2978463251052212c493209a81eb08e5d09944c0f5832f248c2a607ac1598436215052209f0130418a82145810c247) (e10N (e10N e10Z
 (e10U 0x322a2b212a99a390190918880434a2909863b149a5d4c410b0c0870c724a8218fc2c684731502c8212cb92b0a1861205a5d9508c431680f8250324460c82c085188510320ca) e10Z)
 (e10U 0xea2c80e4a6ca8c28a48624462012ca862e0544105687531240a24613c19230a84ec2290d4a1d84280038a2e850c614340e348625701a1406e05424a114320a4142320260c9) e10Z))
 (e10U 0xcaee4a6a84cc2eaae688c0648260240ea90642c065e2276583210432710caa13b18819646161cd09840c5988d308462a05a8c27985320142c660b49a390a8177249a515c840cb6922d2024ae68610856593270142d224b048a939a16711615249804cca852e6b282c04594256341785023280ce8144428d02063801c1c7) (e10N (e10N (e10N e10Z
 (e10U 0xeca8c6a4a84ec82406a682406212ea8c42075a491875431602a6842c2bb21081d6918655cd0580a9a08b086eac2054d029934576102a680cc3b2a19085b703a550c9d806c801b0eca8624164c0b854761320b2603e03444a112340a422861064149) e10Z)
 (e10U 0xeecaa68ca8c64ae8602c4846224012ec64a208dc90986724105392681b4ba29081c13245a1d08414e3b106ac70e8240c9c387638524109241a3243a8811c550c55da09040d95852d0ae42806bfc2556783104260211b2c1ba00943e06619cd4500a2e82b9051120c24c22a07001c188) e10Z)
 (e10U 0x18dc959d9491945d114cc90800c4419d4ca0501ba4152ae704208dd11169843251069062339caa10834d0e1d52188c41b2868a912c4206d58319458263016ca163c24930983560aa1509d8c41730398254128310b01242480e128) (e10N (e10N e10Z
 (e10U 0x1d9c9c0cd14d1995040d4488414d21d8483358718850930414d02906804c0981a02a) e10Z)
 (e10U 0x50dd158dd08859954cc8100844225905408ec711312c842a0763485769451032b1c293b4a0929858d11a10dd948425d0710e86ca2416301a947356102b180ce41414910a320a0a18700460e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLRRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x19cc99d595115c058ccd50808441a614c8412f7183286e20ac52d426873654210bc20e49bb228905e106a10dd9440a5a0332864e0ac37a816834207651bd4076414448502b08a8206580d00e9) e10Z)
 (e10U 0xa2e4ec2caa64cea66880864204212aec648211790697654321086c81acb39920845e219e5590c8421b106ed2a684031784965974230186c21b3ac9a100c5e0a559e508c061b0470eca864211b01c8765432018d40cb2c3a118846a05a1d950c84176027905810540ac42a0580c8188) (e10N e10Z
 (e10U 0x45545635126301233460210954821630d1013605424c10c38094228581062508a02b) e10Z))
 (e10U 0x306ec84eeaa8648c2c60a484a602210cae86420aea0687564321040302c2bb1a09020180e595cd08415d20d2eac684208050595764312040281b4c2a18812e0305e5950c481449070d2a86420a24456439852105be1c3aa4b18812c20c61524d8409610530a86ec420b581c9453761205ac0d42a1bb0812d00661d950c8415b82d0eca864208241596754312041209cbb29a1082b703a5d94d08410481b0cea682408240b8657432104f003e41444a0c8290520c42c7) (e10N (e10N e10Z
 (e10U 0xac8a86eaca6c88660242440210a4e2c60990121589342610ca06224c29b0096403044da60149318863a052112412c4228510d02900e08a) e10Z)
 (e10U 0xaaeca28ec668ae84c68642400210c64a2e81481069564317029d282aa41bb10853516196109c4c27a894d0846ea215700e784326501a5806e81444450a32094188308260c9) e10Z))
 (e10U 0x3282b3a1822932b1a1249c129908808329a439082278621d4d85080fec22f06a2c4807f609986543210442c0cb928a1b01f940de549058c0fc90ac93064a208986446892315044c3143b2a190819e1861248d5c4112898f2c86a240674498763415203f822bc321892819f10d20a54c5c1128652e8ca64206743187461352033e12bc1b0a1281fc08e610d94840ef032f084c26a07d0138724165303e806e815040c9422868114287) (e10N (e10N (e10N e10Z
 (e10U 0x32bbb2a8b21920189a281910832cb990a06101899e44c81530c0870c6e428a185826865371402c320ab41893aa061a03a5d8c4150aff80f8254124424c12a090988448700ca) e10Z)
 (e10U 0x31ab22a120b3ab1923898289910803c2918b204a9219e54d098065010b12ca62084f5c8376845213082e2942b990b204a011a18dd50842558710c8ea2460f68329647512037f618c3a3128983d30aa19d49040e418530c8e62a40f44269657324017f412c3b2a19083a308e1d0994c42408350ec6a84032701997645231076609c3b21a9083de02e1d90c94423b00f8152130418d02828a190248) e10Z)
 (e10U 0x1080eae06a8824acc2e48a4c0662412ec64a280f550a97641502376684bcb228819329245a5d0054c9ef10aed28a0264d505167940513266824b3ac210983820c9d961040c9b5862b0ce48260f142a68571403262414b2c390a183e009a15d8410c9bd04b8851130406d028861038188) (e10N (e10N e10Z
 (e10U 0x19940d8d58955084d0848104c1e1950c0870e1078454120c28c82c0831901901a02a) e10Z)
 (e10U 0x29a2bab213239a9b092190908004bb2192885382161d90c8542ce9070ce8642a14d043946725310b54164a9b930a05790aa1509d8c42d90390eca684214e80d876543120a4005e115048909320b020c64062109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLRRL : E19B.Tree :=
  e10N e10TRLLRRLL (e10U 0xcf0ce84ae2e82a60aca84c68466422010a8e6c2403f60a8547361021fb04cb41a1288104511a55cc904080148d2b0640823e8a26958320141f450bc29b12080a0231e558d048071914f2ac6820438c897853614201d0433c29b0a010e8215da150c84077898eb2c682403d04a7596341021e824bb41a8a100ee119da0d450087708ac8b0e24604083264587120320418ba2c18b100f5099d160c58087a84aeca9062403c41a7654831021e20cc32ba19080e003a195d0c8047001bc04c10a250819a0306) e10TRLLRRLR

set_option maxRecDepth 100000 in
private def e10TRLLRRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x456767567425465301301242310834572061bc08921c29380b58c12594e49d042f08590ca24e8616280e672158403ba806e416043101b10a2128310620a9) e10Z)
 (e10U 0x6247156543176063232455241310095741062388c82bcaa18b01434215d2594c842220e0cb0e206490e46165927401386c28aba4309184420c9e1194c40a208630cae482610f02a87463510274c14c3b1a9208429055da08d50421681b8858112406d02904c08c168) (e10N e10Z
 (e10U 0xc2e8c2ca68a2840a0642640b0872c4219fc1a748369201cfe0ce09414a114310a0a60701282604604b) e10Z))
 (e10U 0x64847074367752464055231610223105762138405a503432992380a1b815e1950c840e5c072d046a802b3d419765432103a881aca1bb1082c9261e55188c0554122f2a64c802af08975964320159830c2a39b1082250aa151cd8804fc052f29042c60acc2697463250139012bc32a19081e208d914e1c4815983508a6ec402a50196953814205560b43a9b120819a0561d914c840c4826d0e64a8206bc0b69732451048803e11504a0c2260610982a7) (e10N (e10N e10Z
 (e10U 0x9519d109c59498d0d408c40421d94c810724886d08ea46218d434973625410c8c164320b929863d05a1d950c8432000f8251128444c82c085188508320aa) e10Z)
 (e10U 0xc8acc8aac64e86a6446482200212eac4286132d0679543612099e4534212b881d3a2255a0dc90069c8a8ca906e2054b429876524310a4c076416043102b20a4148310260c9) e10Z))
 (e10U 0x58665743463512765547232430120107865421304154143b2a189020580e550e0980500a292e8b024067b5116498352103ac34234c19280a09191d661084c0c60c4af12824066e8616793451022ec24bac891b2017711a5a15080c4ba886ce728a2046fc297629415303d61343a4a881917508d9cd254408f9832ec6904a207cc168754632103d409e4128418e02145810a227) (e10N (e10N (e10N e10Z
 (e10U 0x591c551c9951ccd1588c840421254d8843028959052122412e0224861503800e02a) e10Z)
 (e10U 0x42bb3138a29aa1328a011a190898043ab192083da416159c8c5024ba06f0ca68421050896857312408f041b3c299208349115da14c85024c886c8b0e642129c3867584231062e18bab41a10845e0a5da0d50842530390cea864211c4197865423106d80abc32a10983bf04e19d490c421f81b8850930414d02906804c1c8) e10Z)
 (e10U 0x84eeace8ac68e468ac06426a04220d0ea62804ea20597853140275082bcb29a0813a82261a54d0409d4092ca9306420ee0384769823107701a4bb2298813b7065a25144c09db82b8452130340a81881181c108) (e10N (e10N e10Z
 (e10U 0x2323a31aba9130981a891a0083b4a10a9862211a1a508540f2588ad122460a99a843965831042c5411c39ab0a1064a05a1d58850c30f80f8150924460c0aa0921c0450320ca) e10Z)
 (e10U 0x654742637556063432254130110967543201b5082b4baa1900d4c2159e514c806a608aac926e20567c29546397102b3e0ce11484c101b40a81901a01c0a9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLRRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x860564576255642341043221310785426130bcc454b9a2b100d12225e194c4902f01070ce864a216b845964732501a9412c2338a99059c03a1d518c842b001b0aec4826179c0b876541320ba203e095049109380942224a0c4129) e10Z)
 (e10U 0x6215466075633474521353401221069438521090e4c34aa4188143a245e550e040a1d112cb3086205218618354762108ce0e49a2bb09046706a0d51d840a33033c0491182a0941885100e0e8) (e10N e10Z
 (e10U 0x941945511950c40cc884258d09d4434701d8150930430c829092182540a41182a02c) e10Z))
 (e10U 0xa4af06aa68ec84a8ec406846202212ec648a02cf505695372140692493caa31881348245d258d4841a38d0cb0e82046d18617592461035ce24bb24128983300aa1d18d440995852f0ac64802cc4257452861306740d4321ba881337065d60d89041a082b8458118406d02a04608c188) (e10N (e10N e10Z
 (e10U 0x6465824476572531403032110796543210cc460cc129a0b865e20d8a0d51c432f08aa8730e42198438654981320c5418ba9c8c2106490a58d46609032483380d1130428c8290911482901c0ea) e10Z)
 (e10U 0x145991dc18d5590d4d0d08804841cd5208582b5424ea482610d56203978542016ad4a0cb8921b04558414e52149806b5148b282470c15608664310957299203e4160418c8214448c42a0620e9) e10Z))
 (e10U 0x101d8d11d5d59098d504d41d848c08421d50c588133c0d0ec42a0866d20397348120550088b4a39a9082812a22558c850140144eb2c482608dc6256874120335830bac9320981b01495e4d84811208a2ed2428a6096c4676821504347621b3a41a88125d0a61d590c84119046d086ea2049b01978546230145a09e4148490e0214428681e7) (e10N (e10N (e10N e10Z
 (e10U 0x32a33aa331a02909a9201098844992b0a0632225e150c58830c90acb08e64218c851849523170c3221caa3410986180c60d645d0830c05380d4124428e02448c1243201c0ca) e10Z)
 (e10U 0xc1bb32b92033a899a1812a09084c1a8130a4d821651cc189466b8950a6e4c2813542a934702651994134391b28a04bf06a151d8c40a690330a64e2c813441682765140398c0ae41414a106310a2206580c2109) e10Z)
 (e10U 0x1a1105d94a195cdd1440d8048c9041d590c6081c640cc68ea3004eca0587654321061901cab24190840944a5d590c841bda07126c82e04c74855498362108103431ca2b900bcd125d524d8482000552ea64c820d9c0e83275640173806c3b2a190831502e159d08c417280fa05410c310921842a0621a8) (e10N (e10N e10Z
 (e10U 0xc2aac8ca60a0c4a0862684421c04a11428889148450c20c80e00a) e10Z)
 (e10U 0x2190d1c915d9d94c14d0c84804421e48d4412e18930e8ca64213fc38976542301b3e1a3ca2b109856f0ca61194480e898630eac486214dc2c984625103b5c14c3ab10a185ad09a1d4990c429c8391284ca02752819785261430a840b6215048905310b020a68106169) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLLRRR : E19B.Tree :=
  e10N e10TRLLRRRL (e10U 0x467567340526381467570412352320110967425130296854b3a1288194b425e18d50840679310e6ca482041094785362041184493c29b100a0c2245e19490c409f118f0c64a0824fc8a78632501427e44bc2310a98131219e1188540c9890aeb0c8642053c706587231402a03132c39188215018619d148c409f0a8ed06a408249c5276835201424e28c33a90a1814c11a19d48500ca608b0c8ea64203043886475123022c194323a89019160c5d960904c099054ecb0482064c8298765432101540e43392a0188fd06a19c95004c7e8330c6ea2840450168637514022280ac3b28a19012303a1d9450c089181b8854124406e02483e6) e10TRLLRRRR

set_option maxRecDepth 100000 in
private def e10TRLLRR : E19B.Tree :=
  e10N e10TRLLRRL (e10U 0x2b3a19aa0b9a13aa328bab213191080083b2a418900a1849d9520c40850c22a8ec702402860a54763810214304caa4193880a049259610c4804fa452cb08620427d2193746812013c8549ba3408109e4256610c9c4050188d30a8624027cc269854310213e609ca3b409009e228e51da04084f112e9270c2402785274938610213c28a39cc309009e0c91ce6184084f063a0540c80d00e00e246) e10TRLLRRR

set_option maxRecDepth 100000 in
private def e10TRLLR : E19B.Tree :=
  e10N e10TRLLRL (e10U 0x1ba2b3b09c329438ba192b2233a9909080043aa319080468621d5188c40224290ea8c42601121287546210308908aa4393188044831521c984c022414a90e4c2061120996583241008a924b2c190a004548a5960c841022a43290a4c6200fd0c94852613007e854a429308183f425a614c904022988d30a64280114c269853210408a60a4ac1318803f2312560984c01f91492b04c2060fc8985946231007e2a42ca3109803f14a16518840c1f8a2b092c46200fc3458496213007e192c24b108183f0c61d950c8401c0390eca862400e01a8765431020700ce81503203400e385) e10TRLLRR

set_option maxRecDepth 100000 in
private def e10TRLL : E19B.Tree :=
  e10N e10TRLLL (e10U 0xaf0c90ac8e850ce6a6a42cc83068e46422000ea6508c2006614753284160033093a9942083019845d4c9218400cc18ea64902c00660a75324810603304cac2193080195125610c85800ca852b086420c06541954832610032924aa4190b001948a5520c84180ca42d2e8a6420060d06974352100306434ba19288017311a5d0c85400b984d2e86420a05cc16947532100305834a39a9080182a1a51cc94400b948d28e642a005ca269473210502e50c4993a28801725224c9d05400b9251264e820a05c9189324751002e464499238a801722a24c91c4140b912c52906a200585462948315002c29314a418828161458a50e14400b098c528702a00584a62943810502c24b124c1a880160d189260c5400b064c4930620a0583162493851002c1631249c0a80160a98924e04140b053c04c08c00e504) e10TRLLR

set_option maxRecDepth 100000 in
private def e10TRLRLLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x765634725432601254245303110976432150af441c33a1928857a11614dc99042a985926ae4c28154c2a843721650b28134a1893b285bd03a1d8c950429001b2ce64a2814800b876231540b2203e41444850a308a422470062129) e10Z)
 (e10U 0x195c91858dd50c984c14910944c4021d944d081f5a0d0eca86240e1d03786532410808433c32a189034820dda10d480608892ea70c842103c3854786213068e193aa4130983ad0a9e18d50481f8034f068ca402f141967845231077e0b33c22989032504e1d94d0841d40178854121418c42c06804a1a8) (e10N e10Z
 (e10U 0x25764554163445030132120789521304cea30e114848911340a12226410a1a01602b) e10Z))
 (e10U 0x102c40b9023aa9b0b2a19a1321881084ba99320827b41a5d4c990053da0af26a4c8209ec867935264014f642c33a9a1082871a21d950c840de0c90eca86240960628765431024b030c33a1a89027c12a19d0d44093e0930ec86a4208e04687643520147022b4239a89027c0a9a11cd44093e052f08c6a4208e02678463520147012c3a1b289028906a1d0d94409448330ea8c64209c4168754632014e20ae416041901b10a8160287) (e10N (e10N e10Z
 (e10U 0x7316356615514344502021230698543210c4e613c4a9a100e273060d09d94431c0399050924424c8288849503800e06a) e10Z)
 (e10U 0x293ab223182b1a1ab91821089084bb4190a04f3489a4d1c540a6d10ae72a84c033c8454769315209e41368150428c8218610d018816089) e10Z))
 (e10U 0x10eac8050a8ca60ec24a6c22468e8640210eca84620565058765421302b281c3aa31908156261a151c8c40ad928d0a8e426056c9287546310229e48c3b29a10812e2321d94d0480971150eca8620433c8987654231025a42c3b2a109812d20e15d90c840ab0d0cb0e8462056c646587421302b63142bb2188114f18619cd50840970990ce6a82404b84a86745310219e24c33a2918812d11619d1484c0968870a6ec84204b82c85376412025c1542a3b18810cf0a6151d88c409684b0a8ec42604b42383567421025c0e41ab3a09012e06a1159cc4086783308ace46204b41584567213025a09c3b2a19081010361d950c48080817845412840ce0260406) (e10N (e10N (e10N e10Z
 (e10U 0xc08ce4a62c8408caa68604462210f26a820569458983654102b9c1c43ab209904be0d21d59048c2cd064f0ac286416682c78561423097c154bab10a01dc2095e5584810ee10472e64ca8037801c793256041bc00d611484c103340a222261112149) e10Z)
 (e10U 0x6e2aceea848c846e6c0a484a026210eca860430aa0396754302185481b4c2a1810c2a20de2550c08615086ca9306421224386759341028fe14c3a9ca09047f06a1d950c8423d0178452130340a81901302a108) (e10N e10Z
 (e10U 0xa82c28ca62648a64842018452122444c22c089190508a21c00e00c) e10Z))
 (e10U 0xac88caa8c864ae62ca86406442200f0a64c820d120c75823601463104ca30b8129b6144a55cc98105b02150b2e46802d7c645849723106bc1a232c3909835d0c995260840d870639052121308a09502c00e108) (e10N (e10N e10Z
 (e10U 0x6147358165461734032320120875641320cce1343b2a19086660961d590c4831c846f2a6c84219941c986452310c720ac3b21298865b03a1d950c8431380f8150928450c4288981c0490920ea) e10Z)
 (e10U 0x537556443647536012632124010954730126ae690ca9923083d6e425650dc418ab9924b26842ce15b886328546710ab226218a943b04c7038d0495e01a6381a2a86500ed3340b51423086799a03e0540c490c3808a150310a2129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRLLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xe2f00c4aa824c86a4ca86240620f0c864a217a485769453120bcc253b4a29900d9f125d5a108c42e704aeac90462176c15875643210ba006e21444c103340a2206680700c9) e10Z)
 (e10U 0x11919d19544d55891084c4c88c401d90e094422b428ce8b020471161186542370189702b4c2a1180c46305e55098c421e912e8c72a240f981a9483652015ca0cbc2948b1844e05a5a0dc94062382b8450530308a816026046128) (e10N e10Z
 (e10U 0xaaaa8cac886682040426420f306c4281a1452593826410d0a167012246104a9091222701284500e04b) e10Z))
 (e10U 0x22bba41b8bab29922890b03198110a043b219280a128161d950c840e64072ca68e240b490a97534620142684cbb2a118827440da614d08056a182f2ca86420a808376945320159c28cb9c312082d60d2191d4c841130650e8ca6402790315749263105a21632a41b8902b40aa1d18d4804e50532eac648029942587654321036011cc29b1200aa40561d914c840fb8270ec64a82095c0d8764352104a805e2150490c22c04c08c287) (e10N (e10N e10Z
 (e10U 0xe84acac0c8a664a0264642820d0864ae2192885658734210c9630b21c392886560c5914e1c843160338452122444d02a0819901602c08a) e10Z)
 (e10U 0xeaec6e8ca68a2c64a8608442200d0ea84261540c2582631740a8a431aa43b10854e0e18d0a1d442a6038a4e830c615240e74832650198e06e09444a111320a4142320260c9) e10Z))
 (e10U 0x242a3921ba933ba9b1329a2099088003b2a410981d38499d160480ce9c230e420c8a66f603964732501432924ba4289019d1485a5d0d48410c990f308a4260744c267843520137e24bb4211a881eb11a1d950c840ba886ce904a6027ac2976483251037e133c2b2118097508da0d1d4804ba0330c86e4a205d0169854632102e609e8150418c8214428e0207) (e10N (e10N (e10N e10Z
 (e10U 0x32a139a8ab132198aa11920083aa41b0906050a9d14e18483028358152130418d02a0849901a00e04a) e10Z)
 (e10U 0x156727374432516604325453201108765432107f281b43aa18904a9309e158c90423f106cb0826e41204464538762109561c3a9943208477072150dd8481df8350e86ca4031bc1958346172068a0b3c21b1280b300561d950c841dc8270e864ca20f640e87432650165e06c33a9a10834402da15cc90421d80f8251128444c8290520c21e8) e10Z)
 (e10U 0x2b2a32129b1ba2a903218990108822b0994383ca81a590e08145df224d28650a02ef88c43587621076a1c1b2cb90a03560c91ce600855ab062c6b24e820d582c7439081256ac14b41c883a93c009994ca1c4117e0338452130340829062a094148) (e10N (e10N e10Z
 (e10U 0x130686a848ec64ac48200624210cae864219b426589732401ccc12c3b2a189066008dd50e60843328390ec6a842195c19697452301c0c0ac3ca12980e060361d950c8431480f9051122424c22a085182580d010a) e10Z)
 (e10U 0x10d9c1595c9159140c40c49084c215d8c85027ca06d0ae864213f0a1687423150b2e41aa49b93085aa1519e14c90429688ac64b02e816bc16867542310ab803e81484490530898190310320e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRLLL : E19B.Tree :=
  e10N e10TRLRLLLL (e10U 0x8caad08e2ace8c8a468a462c4626420010e8ca462034a068746523011a502c2a1bb1080ce4625951c84c0532252ca8e42062991195642731014e8643b2a118809541a1d9508c044aa0ab08e6c420338a869574213014c5134aba10818a628565891cc4053918f0c8a46202548678645230112a42b2c3a18900c5189961d0c408628c2ad08e62403145256847310218a28bb42a11880a1119da1508c045088b90521243801a016286) e10TRLRLLLR

set_option maxRecDepth 100000 in
private def e10TRLRLLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x654537259541148632120332010876541320b94234bb2a1188584115e591484c2c20872eac862417282a875643210b0814c4a32891858408de5518c842e5038f0a8c624161019984561320b080ac3b2a19085cc03a1d950c842c381af0c8a624161c0b984651320b0e03e054249118310a8248701241a9) e10Z)
 (e10U 0xc4d2c906e848aa60cae646482022128ae4c26107d0a8756342107f884c2bb109a03fc40d25d5884c20f924f0ca86420ff0915867123407f841abca1318841f1315a1cd0481fe092ed0a42860ff04575496231083e1a32bc218903fc0c59d60490c1fe04b0eca84620fb0156587421307d809bc2b121883ec03559e0904c1f6017905810c40cc22a0540c4208) (e10N e10Z
 (e10U 0xca08a306ea6c6a848044220c6b2e48219fc34654982031ce818e81424510932091218701062c08a04b) e10Z))
 (e10U 0x185d48d9c90d4dc981d1518550c804421d48d85015fc150cea620847f60396853241057ca24b3aa1180ab241565d20840d5e122d12a42860a80465649723104121a3aa4c10981ca0c951e60840d32862ceb2486207e02c8759241305281534ab90a1823709959e0c5008b504b0cf2620845a0237854613203120b2b4239180a6c0565611cc0851f0270ec86a420a7c0e78654321030a03e41424a0c123070092267) (e10N (e10N e10Z
 (e10U 0x4156141336456632035042210462508731c89064ba301a8c644604965c05a0f220c590581092888c148450a21480e06a) e10Z)
 (e10U 0x8ec6ca48acac8686a40624240212ca48e26147d0a975436102a3684bcb190aa0505219960dc90428f0a88af04c26133c2a687435120a1a07609504850c320b0190128260c9) e10Z))
 (e10U 0x233a281aa2b0a11bb311a0829008990431b920a81d38899d2084c14e9442f0420c6a860a0396547120339688c4b9920a81d1309e48d94500e5924c9046ea207404c67842510333c24bb4121a881cf11a5d90d4840bf886ac704e8207382c5938162042d014c32391a8817d09a6118d4840b3846b042ec8066fc198754632102fc09e8144428d0214428e0207) (e10N (e10N (e10N e10Z
 (e10U 0x5195d58d08d9d40c514d0880441e54c99042d9918f0a86c2053f0897853416029ae42b2cba1081dc318619d5084c2d80870a8e62c0536025846375201a340cca398b2904f803a19cc95006ec81b2eac862414400b875461320aaa03e03504910a304a225068064169) e10Z)
 (e10U 0xced06ae84ca886462ac446a08220cea865020d16066745328016dd02c3b22990843880e59610c8424da452ec8a64211b5037964523105ee41b2ca1b900c0012610ca5d4424f03912864ca20f1c0e7934265018e006c3b2a190835d02e619508c422480f8858114310a214829062188) e10Z)
 (e10U 0x4675275075634562436322310411086423715071e853c1a31288387251a10dc8541c2924ad0e68240c8c6864873152064a322b439900a37a185d20d85481920a8ad06e4028e285157832641071c2632941ba00b0d0b158a0dc501be0558254121430e02604480e168) (e10N (e10N e10Z
 (e10U 0x1918dd09951940c4d4908044c25a050940f2e08b0e72a482196834971824503cd412bc2930a1860b059e19504c830600f8850921450c0ac0861a0510320aa) e10Z)
 (e10U 0xaae88e6ecac28c84a62064462012aec6248167542586241730afe4322c31389855e1298c921d442cd838a4702ec816600e8453276019ee06e09444a11132094182320260c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRLLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x4cee8ca240c8c8666aa82640420b0ec428617be06985642310be28364148490e0230520c40a816049) e10Z)
 (e10U 0x119d5961510d8485d49018c48084c2590c9c5423c2152ac46e209141099654102738ec81b429398823f724610dd854823a86908aec4026dcc31763815420878163a2c13009b180a6191c414ca1e84b08e2c4a070b4157461830526ea09bac09b20144d0351d44a018e2d0178851120c44d0288430b01a8) (e10N e10Z
 (e10U 0xea68c824a6c6806a4022841086e24ca1a2026865271430d140b621414c106340a22146810a2187004b) e10Z))
 (e10U 0x333aaa1a10bbb1929203191aa0088429830a392e744a140c591c973a14b0c260e84b9cc45816037425ce522a4193b082f013115c8e058178094cb064e208bb4495438726105e01a2293c18b02f00c994e1c841176863c04a11440cb020a4c106148) (e10N (e10N e10Z
 (e10U 0x7052174523762562435314010796543021c5a41ca42b1081e4b145d160984c3258558251121460c8290909c00b01a06a) e10Z)
 (e10U 0x3293b2a2b29a21aa1918801108843b2a190850e81a5d1a084c29da24f2c8506214ec8c659843102ac830f0124460a2250681440a816089) e10Z))
 (e10U 0x3b232bb1398aa01a3b192b29181208842a1938b0246829d8d52040921c132a86e4c209191496358401248688bcb2a1908248381da484150d23982d24e86a208dca489273415046e51349c2a08122e285d6590c841160c2eb08c64208cc5195843612046624e4148488c42841c00e187) (e10N (e10N (e10N e10Z
 (e10U 0x7676504643546350321132210687452130c4e61344a92180e263059524dc483120559050924424c42a0819603201a06a) e10Z)
 (e10U 0x54636565435647501323104221013274608596d01c91bb202c4b640d661d0c8425a9c0a86530e212d01c95617083295e03e4142490c8288450a2190520a9) e10Z)
 (e10U 0x713647576534641310265504213208765423107d9033ac32189031180e5914dc481ca2152c68ae204eb9099675431205d481b4aa418903f224a25950c4817f906af286c420fa44c65934710264e24bc2b1a1083e303a1d950c84177017905810c308a81503102a168) (e10N (e10N e10Z
 (e10U 0x9189144c15994d0d504084c819524dc483028558151130428e0248849602c00e02a) e10Z)
 (e10U 0x571516456764357402432123010943521670b6c834a3992b00d2a4165cd09418678a06d28e6a0256e0a1697235401ace42b24c1a8815421859e48d410694086ec6a304816dc0e8765432109b803e814144904b20941902a064129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRLLR : E19B.Tree :=
  e10N e10TRLRLLRL (e10U 0x11e0a116118d0d945d4c9c514188c480421890c41d4914072c8e64a204b52495732160424682c4a1b2890135261e54d890409a128f0c64a8203f88c89432615014c453c9a930820a9225e58c855005d10cf2c842a06444858925310641da41bac31a1081331a21658c4900920c50926ca4204c05895832614021a253b42128818b21265a10c41488c8870c8e4a62044c2c9537261401e815432b90a180f109a0d09d94408d8390ce42a8602540e86731540213206cb8a1b0290e202e1d94c10847800f845412238089062326) e10TRLRLLRR

set_option maxRecDepth 100000 in
private def e10TRLRLL : E19B.Tree :=
  e10N e10TRLRLLL (e10U 0x891543027657481560164265377324230108643710520f1094321b8812878846591cd48403c2512c8e64a201e1247964352100ec643cb219288076312258d041483b18512c68204a1d8c17924361500f2453c921b082879225e490c59403c90cf24862c0a1e4858765432100823842bb1a1080581a215d8c90402c0c92aec620840f06295763102407830c2b9b210803c16215cd890401e0a92ae6c2084160529573610240b028c238831a905d12a11c418c942e89308e206ca4174468471036250ba22c39b2a10806a0e21cd949040350692e6ac20841a8329735610240d418c31b928a00630aa18dc94410318530c6e42a8018c268637215040c612cb193a02886306a58c9d0054318332c64e08a218c169632704150c60ae8150418c82064a5) e10TRLRLLR

set_option maxRecDepth 100000 in
private def e10TRLRLRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x7762046165325136253421104307964523019fa42bc3229018d4620e5a1148c069c08aed28a40633f043743865210b901c4ab39a0815130a61149d8c42d98390ec8a64215940d876453120a3805e09444c109340a42226804c129) e10Z)
 (e10U 0x19041c9d58d149d0c98c54c950440211d4c9841ca40d08ea64c02e5205974536210728854ba29b100b94425a6150c8420e184d30a86403070c16542973108360e3ab492188402039d5a490c060101b9052124308a815032026128) (e10N e10Z
 (e10U 0x8408a4662ca66ca480c42212a7024c819e426845376210cf80ce81504250630898214681063408a04b) e10Z))
 (e10U 0x191d8d895d91485451cd44980810c4c24d0855d815320d28c42e0a681d0378463521054e543c23190a8196289a11cc481526942f0864ca20aa08c78532610453044bc1a10b28296219e1885410cc1106e70c4a2805e0626487213052e030bac1320982a0149d60d848114a8a2e7042ac80a884675820614349c21c1ab8b10229e0a6091c1854d1e8470a84ec206a84198635724014c009e416041502b20a4068267) (e10N (e10N e10Z
 (e10U 0xa8ca2a468ca4c6848606024212e6a802c58c083947350162bfa21b2a4c1081e360c6149c4118f1d04780d8112424c82c0831502c01a08a) e10Z)
 (e10U 0x705561654465502463431032210243871065a1501ca9321843cf240da520c944284948d2e2470093748517389206498a03e4148488e0218450c2190320a9) e10Z))
 (e10U 0x8ceea8ca68290cae4a64864c4622000ec902406a60e2172013845630504cab9a13081815116109c4d80c0124d2a2e04685fc916924183502d045449a8b812162225a0c481d50ba90aa5028e6c05d04a8495270132ca24b13818c2a17e115491e04d80be864e8b3062045f0319207138452ca12f012840c94206700381c7) (e10N (e10N (e10N e10Z
 (e10U 0x1b2403239322a3a8818128990984a9930ba054441a5d8d094067020b284e6a0c37a903695483201b7048bc9b12820deb20dd259484c277086caf28462155825876453210bbc03e814242504b10981c02a054109) e10Z)
 (e10U 0xca88eaeacca46c684e06264204820cae863040cfe066347518028c302c3b2a190830680e55a104c824ba452eca84620d3d0389354270192c42b1caa3900be41255924dc4824a0552ea46c820da80e93247650189c06c3b22990836202e15d908c422380fa05410c3108a18432062188) e10Z)
 (e10U 0x1d59591094dd518d45908c048c80411d44ca181b9c0c8ac24610edd60379430821568244a29b43810b630e11ce5820498206926900ce24d782c6839107525e2131a284c310ae50710d86240958a0338454128308909242508a128) (e10N (e10N e10Z
 (e10U 0x10486ce0acc64a626a848204210b286e42198c49867543210c5e21b2a4b99086630c6595cd084317847c048914424a8248851c04c10a08a) e10Z)
 (e10U 0x104ecc6eac88c68a6a2a824264010ea6c482160d06864572310a0882b4aa39890587249a5160c8068e922cb248e6216184c5487623109da22e41424850c310a81c01a0160c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRLRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x675623736446501342342102510957421630bac834aa310b81dea415920c9c056d0092f0a62c8412dc0e683715402baa06e214448510b80941482a0260a9) e10Z)
 (e10U 0x19454da11d950dd58808d10c8804421d50c98057840ad30a86403188c1659438201886249bacc120845f0d25cca1904233838ca870e240f8c1a8743652015dc0ccba9b1200c2e055e54c990062481b8452130308a815023046128) (e10N e10Z
 (e10U 0xb289b311a12a189900aa06215048905310b020c6810a2187000b) e10Z))
 (e10U 0x62c8f050eea8a8642c0c62a4a8426010eca86402a160587654302150b01cb3aa1900a8541659d50c08542a06d30a86402a148569854302150a41bc4aa1900a85115e2550c08542886ca9306420b783876594310250e18b3ac9a0812870a6618d508416e83930c6a8240b741a9863541025aa0cc3b2a19082840561d950c48142026f0ca68420a100d78653412050805e11484c0d02a06404c247) (e10N (e10N e10Z
 (e10U 0x219195cd9594d0c4d080084841d64c518832d88d0ce8a624194043564927301cb414cb2ba190861408e550dd88431a033c04a112414b0224861905810a0aa) e10Z)
 (e10U 0x2bbab1a32a0b1229991a10908004c31928824d722661508580e9710aed0842a6156846843765210a721c43a13289852d06a51c99440e590330e86c2a4155c169453716029a80ae214149112340a0a1868046109) e10Z))
 (e10U 0xe2c4ceca6ae8a86ec422648a0842600d0ea826408120668754130240902cbc2a099020441a5e1504c090220af2ca862408108a79654310240844c34aa189020412a1a550c40902092ca93064208783847698231043c1a3b2ca19081bc0b25d914c840f48392ca8e624075c1a9654731023ae0cac4a389901d70596251c4c08eb82b0eca864206e00e87654320137006e11484c0d02a062046247) (e10N (e10N (e10N e10Z
 (e10U 0xcc8ca0a6c8802e408a6462240d2864e2a18508a793640251c1c41bac4a0981618185cc96059030d02dc048512430a4244889885801a08a) e10Z)
 (e10U 0x118558dd55009dd814c9040c8484c1e590854c20710cf0ca84260f5c83768452130834293b4a29900c9f14619d4850c2420870a8ec4621048348647521307a81943ab21900bfb0c615d890c42558590eca68240fc82a87653420181614c2b390a1847909a1d9508c41d80470ca6e284118c168764532108c409c33992a0849b03a1d90d4842038178154122430c82c082990228) e10Z)
 (e10U 0x2bab3a2a1b193ab1a3920990801084ba909b203d341a594c91c05c5a0af286ca420f7c986954701237bc48b4a883a11b1f225d6590c409ee8c2ce904a260e242a8647352016f614ac23893183cd099e118c9405df04ac8a30e460d441a84527630169e0ca328c13983cf05a150dc9805a902b8450918406d02a0610981c8) (e10N (e10N e10Z
 (e10U 0x14d4549c1955119184c900c840d9e0049170f0c39050921412e0230580a81500e02a) e10Z)
 (e10U 0x3a8ab2a12319ab109a2190908003c31a8a105b2219e19508c429c90aed268a2415e44a7695342019fc24b22c391885360c5d94e10842cd0330eac864216bc0e875643210a7606e116044909320b0206540a8109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRLRL : E19B.Tree :=
  e10N e10TRLRLRLL (e10U 0xce8ace8286c2aea4c48c680ae64602420eca9042604061276548210320308caa41b1081004a25960c90407fa492cb0842603f9229658421031fc90c3aa193080e441a1d50c98047220ab3086c420400c86985324101fe6234c2a10980fe309a6150840c7f182f08a64c20390867845326011c842aa43993080e4119521cc98047208a8af064c20390264578326011c812bb2a411880f3059d95208c047982ba05410632038016286) e10TRLRLRLR

set_option maxRecDepth 100000 in
private def e10TRLRLRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x195d8d8950c5d889410914c0c441d0e194482ed8712690c2a0576c34843706521bb41642193b2885dc0724d89d4412cb8330c64e2a8165c16854671032b5209e414848905310a820a510c20e9) e10Z)
 (e10U 0x33a92b023ba2a1b22881181909908432193a8843f83195d0e004a1f412e8ac210650ee0594651027387a81a4ab08139c2d20e124d894421e0a91268c4a20c501578546213077609c4a193a884350358e5c5014a130178854121308a41303084c148) (e10N e10Z
 (e10U 0x9d55099018d5450c084c841cd96450833c82cb0e8c4063a0413876534210cf805e41414890c320a1218609503804a06b) e10Z))
 (e10U 0x1d9161dd590d8548d9050814c4c88041e18c85500eac0d0ec864a02772056783420514cf01cb3a29018aa140da50dd484164130d2a904206af49165984231059c324323929882b00b1d920d4480fc054f2ac826409702686574230138a12ab3c210189c308dd50e1880552038a8c70e0429c01a78546132030c0b432a3918099905595d20c08536026f0c86a42092c0e78654321048003e11504a0c226061092267) (e10N (e10N e10Z
 (e10U 0x1d9548cd1598c494d04890004259d0c8147248870c6ea48218ec34873261540c9e0b4b990b2a064803a5d94850c30680f8250528450c829091188508320aa) e10Z)
 (e10U 0x3332a1aa2a3139891aa190908003c2a0931853421a61504980e7d90b0aec684214d868863754210a6a1c43a13289852706a5d099440e658330c86e2a413e416954371602a540ae214448512340a0a1868046109) e10Z))
 (e10U 0x145995d91550cdd4808c9d8508d004421d8c94500fdc150cea620847ca03965832410408924abc21009a0348659d0c5408f620ab2e904206808916594723104022a42ca39098200149a24c85500bc08cacf0486207202c9578341203be1534ab90a181b00995a1cc5008c884b0b2e84062678238754613203c40b32c2399009c30565611cc084fe02730c86a2406f80e7965432102dc03e8142460c123070092267) (e10N (e10N (e10N e10Z
 (e10U 0xe868cc24aa80c06068a6244212e20864ad7ec83918032465c0421b88411a2b60208d90ca6144300839c046104c0ca4224829a0540c808a) e10Z)
 (e10U 0x15a055d49900c95519084d04cc80421d5188c41dec0ac90ea4260c5a0394672813094c854bb2a19083274265196048c237206d30a86421034c18947521308b841c2ca3118847511591660c481fd8630e92a4621250257654932106b40cc3ab219083c7035961d0c482380179052124308a81503102c1a8) e10Z)
 (e10U 0x333ab9ab29a12329b8a11a108010843a11b0a839e429a11cc9441da148f084c6a20ec0947483615207502a32c1b90a03b1149960dc8411d60a2ad064e820e4c4c4783261507522532941ba083440b158a0dc501d20558250530430e02604480e148) (e10N (e10N e10Z
 (e10U 0xac8aae46ce2ca682068640240aed0482618402a857924103c6814acbc1882160108e1d4d908432f838cf0a286419340e968514302c6e06c4b0aa01965602d9e1500c870c00f8251121460d029088982490c810a) e10Z)
 (e10U 0x19010d9c85ccdc91954d50880441e590854c2ce90d0d2842a6154046754863120b3e1c421bb12885800d219cd50482cd8350ce6a820568819845371620ac00b605484c106340a820a640460e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRLRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x761347605154546323543102210865742130b9f01cab3a10985cf40da611c48c2e7906b128e246173c43654983210b8a18e11484c0d02a0620540b01a0a9) e10Z)
 (e10U 0xe4d0a4e86290e0c646aaca24862012ac82e046ead0969752310490860bac2309814721455ce190841d1070ca90e4261014328647513025d418bb241298845f0b1d1605808e12852e8d042a611d42686473150275e12bc21b2900c3806619cc950422681b8851130406d02884a094188) (e10N e10Z
 (e10U 0x2aa8a4c84c0a6608246218150924460c42c08a1a05088a1502600c) e10Z))
 (e10U 0x4565415754343162625343122010058762310466940b22b881c133380e5520d8841992512b086e204cc5096957108325da42b249b92883301519e4e08541978a508c6a4e20cb81589537216065a09ba4312980b2c03562585c0c9790178849112380831444c0c2168) (e10N (e10N e10Z
 (e10U 0x8443077246256353541021130659483210cb62942ca39900e391461d90d48431b8872c906e40398029785642310c2411c39ab210860804e1908dd4432f81b905212440cc0a888c1c0450680ea) e10Z)
 (e10U 0x214109d951d14dd8894904cc4402190c9d44291a1908ea4c2615950a864230751976832c33990a05412899610c5c0ab408a4ec830a614f40e5837264019ce06e21444851238090928340260e9) e10Z))
 (e10U 0x2b22b8a18123a9b2bba3298918910083c32a109827ba0a1d590c481304072ea7024089d1114698325014f4323ac4918a02371895e60c4810d68c2c9246ea209c04c6794351023f824bac920b1826c11a5e150c480b0886ca92e62406bc3256498120348818ba948a31824b09a5920940c519046ce870a4029b81978546230146209e8114428d02146810a207) (e10N (e10N (e10N e10Z
 (e10U 0xccac8aac48a40688624426200d2ea824078b045984751032c5811c32a3899062c059e150d84831700f9052121418e022285148448e008a) e10Z)
 (e10U 0xac6ae8c6aa8c8c62a4082460420e702480cb336039264850179a888cc1a89303cce415e4e094186699446b2490e213484c84657321099203e41424a0c428460868148340c9) e10Z)
 (e10U 0xacec70ea86d00a28eac6426448200eb08642c10064275461038279701cc3aa1081be260651d8a004dd6212c87302a41000344532976107c60e23994c0a83670690dd624409cb832ea8722c40d40159354802715e4099b228cb812f4034d1e4601897201782521142a091190430c2188) (e10N (e10N e10Z
 (e10U 0xa88e286ac0c6a646c84a02421c04911840ca8250829c04c10600a) e10Z)
 (e10U 0x774362554313426205256403110697532104b8060ba1cb29085520e1d0e580856a40630a8e4c2076fc29853276401b360e49a93b020d9b06a10c9d8416b28330a8ce26414f016854617320b5607641444a102b20a4206520c4129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRLRR : E19B.Tree :=
  e10N e10TRLRLRRL (e10U 0xaec868ae200ca50a68ee6448c2a6204210eca8620452f0187563412028d01cbb2a190814641564d21c840a513112a6e42805249269547310224848b49a93a081492322514dc04892112f2ca864203608678654230116e42cc2b120188b720d9660c9040a20c8eb1246280510626598431021a030b1c923a881381321650dc0485e892eb26c2840474467684523011e822cb429a0900a310e0ca5d05409c064ca92e62042f43185391624023a133b2c219080a30965920940c47a04706a8ec4204541995647312022009c2a31b9081100361d950c8405b00f604510a340a8214386) e10TRLRLRRR

set_option maxRecDepth 100000 in
private def e10TRLRLR : E19B.Tree :=
  e10N e10TRLRLRL (e10U 0x11519e06119d194c9c0958c501c94c4c84021d8d50840422310ea6c482022d148753621401168943b22988107844615cc9904045a190ae64c28022d0a8674351020f084c3b2192880874161d90c854043a06f0ca68420210a8785632410116523c2b190a008b289e1950c4083c142b0e46c82022c8c587236140116453439a2881078225e18d094404390af0c6842a021c83768543210108383ac311a0808b191d6188c500458c4ed0a682041e0615782634101162a2bc1318a008b1499e0d504083c0a2ed0648a2021c4576832415010e21c3b2a190804e0e21d1948c403d8690e8ca42601ec3287654310209218c23b1298807b0b211d8944c03d8550cea68204124298765324100f412c3b2990a007a08d21c994c403d83890e4ca2601ec1a6873541020920cbc31a920807a055e18d485003d026ed064a8201e80d7683251400f405e414849103380565) e10TRLRLRR

set_option maxRecDepth 100000 in
private def e10TRLRL : E19B.Tree :=
  e10N e10TRLRLL (e10U 0x1e15d90a1d64510d9c98854015060dc0d8c8421d950c8401a40d0eca864020d20587654302106901c3b1aa1080354621d914c840192290ec8a62400c91287645310206488c33a1a90803243219d0d4480192150ce86a2040c90987654321005a8343b2a190082d4161d950c08416a06f0ca684200d4a8786543210064523c32a1890032289e1950c40819142d0e68a4200c88c687345120064453439a2881032225e1914c8401690cf0c8a64020b48578645302105a41bb42a19080351c1da14d0840190c8ed0a682400c86276853410206430b3c1aa1080321519e0d50480190a4cf06a82040c85176843521005a233b421a90082d115da10d4084168870eca864200cc3887654321005c1a43b2a189002e0ca1d950c408170630cea684200b82c86753412005c15433a9a08102e0a61d950c8401484d0eca864020a42587654302105211b439aa10802e071a1cd5048017034d0e6a82040b8197864532100520b3c3229900829055e1914c08414826ed086a4200a40e76843520105206bb421a81082902e1d950c8401400f90521243806a4) e10TRLRLR

set_option maxRecDepth 100000 in
private def e10TRLRRLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1955910a150dc0d91480c4884c4224c919442bb1192e86ac2054e089873451602a7042caba318815c314651d4c580a8888b0a8ec260570c31845736102a2214c1bb12a085b703a090d5d806d081b2eca862414640b875641320a3203e03604490c340a4228490c4169) e10Z)
 (e10U 0x118ddd5950c85919144d48480c08425d8c85411c7a0b2ce4620a8fbd037943652108284c342a38901c13245e58c94411d5912cb0e684210446856973142081a32432b9a0813190a5a15cc5009ba04ab0ec60284e282385637410267c0cbab1c0a0136d055960dc41098f0278450920c60d02a06101c1a8) (e10N e10Z
 (e10U 0x56450257636510343421210783954120cee1c6114848911302a8248701140981a02b) e10Z))
 (e10U 0x32ba383a2992b23229398b0110198884329b90a029c849d9520840d4dc22f0a4026c893a0396531720452c84b24b9928829d1921658c85012a8c4cb2e84206644617592361403c42532c21b900a8b125da48c55012f88d30e2406a88ec43863712540520134bab0812196708e5909c54c14982d2ea8c4062a301387531642049405e4160418c12a042870207) (e10N (e10N e10Z
 (e10U 0xe8ac6ac6caa86486842204020d26a24e818f486891453062c1841c33aa109862b10dd0e1948431d8718254124424c4244889a03201a08a) e10Z)
 (e10U 0x18d1d159d905590d40d4c8408842114dc85827d224b26e40c29348855498362109fc341ac12380b4d012518e09c14665854d0a42e8613340e6218574039ec06e815043101b10921842a0620e9) e10Z))
 (e10U 0xeb0ae86aea86e284c06c4c8a0260244210ec64a2805720a7862351042b904bb41081aa15c80e5d8d49040ae22930c4a6028571119682015342b882bcb29920095c29225948c104ae144d30042a86570867695403212b838434a8211895c1a1a2415084cae0b10eca864204a83887654231024a1a4bb2a10980cc0c9e5914840c660630eca486203302c97652413024a1544b2128098cc0a619d4850c09504ccf0640a283302597830215419811bc312a1808cc0726189140c466034f2c4a8206494197682305411980b343928a0192a055e600c8514660272d04068a23300e69802341519806cc390a82192a02dda484150c9280f9052122310a1182406) (e10N (e10N (e10N e10Z
 (e10U 0xee08ac6a4c482668a448ac260210c8e42a616f506874632510bb882ca3a918b05d840de1948c50270906ed0a6482138045865742310bde03e11604450a320b0148250320c9) e10Z)
 (e10U 0xeaa2c8ca66ac8e4a08c686404220a8c2650e123a064358762108c81c1ab4b90a03620ca10e5c48162c862a6d24e820d882c4839170258b214b23c90a9848b09994ca1c412468338851130340829062a094108) (e10N e10Z
 (e10U 0xec26482ca08ca648042618850524448c2284941c04c0a81901a00c) e10Z))
 (e10U 0x191d4998c58954dd14d908c8104041e1908d4059f40b30c846a02d61056954821306d8493ca2c18813252459660d0841a38d0ed286a402c68499643751206d00d43a1b2900b650661d8d49041af02b84541283809811823046128) (e10N (e10N e10Z
 (e10U 0x7576405645452316243302110891754203cd450cba131828e5d20dcc92059433482d8450921460e0244889303201a06a) e10Z)
 (e10U 0x4283ab09b1232a38a29a09109804ab3a19085184861d48d0582bfa06d0864ea215f08c786532410ad442a341b90a85791499e148c5026a0868e4702ca159816678542310a1c03e096046105320a414432032109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRRLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x547565750624435163640223110976321450b188349b13882a5ea40de4d890416c6112724ce028b7a883765483210bd80e6416041502b20a4148290620a9) e10Z)
 (e10U 0xc8ec4a106a6c86ac2ea84640822410ca84e2611860a8574362018c104cbaa19300b9a41625518c8057512312a86e4030dc897439625108be1a3b41a920845905619cc950422481b88541223809410c2c046108) (e10N e10Z
 (e10U 0x19918d589144948d0c8004421524dc40b3c0530c8724e039f015654328710d0c06e215048905302a42484c10c3808606b) e10Z))
 (e10U 0x1501545cc5951890d0994dc04d8088425d08d85416c2152ec8420a6885036957324105b65234ab9900a2d8285e1484d8115b10b0ae8c4620a245457836214059c2932c239081acc145da0c9504107898af064c082af44a7683215403a2233b4209281a0d1159e104814cf78870c8e4a620aa42c67482513059a15432b90a181cc09a195cc50094b84aceb0620847b8238754613203a80b4322b9900aa1055a151cc08539026f0a24c6809900e87653421036603e09414c104b80981302e7) (e10N (e10N e10Z
 (e10U 0xaa0a9b130212b221a91098083aa49b0906540a9914e5c4832c835885113040cd0290819a01a01a04a) e10Z)
 (e10U 0x3b01a2c2b11b8931a9a10902083c1b28a10551219e15908c429b90ac92ae46034d851764935120aa8153b2c9a100d0b0a5d8d214842a70330ec6a84215100e87654321099e06e414448909320a420670068109) e10Z))
 (e10U 0x230b241aa23438b1298921ab901881042b1b90a02128499d4e084110dc22ed04260a883203965327410424864ab99400a21b4266188c54110620b12ae6428083ca28962370414044532cb91a0820f1915a49cd005010a90cae864207802668573240133e12cac39182099f08e5951c4c80cf82cd2a6e28045b0159682710432ec09c2b20b91819f03961885d00cbb01b0b262e0845b00b87654321035203e4142490c828460870287) (e10N (e10N (e10N e10Z
 (e10U 0xa846cae6c8260c8c8642a4020f26a2c4818448a894530261bfa41c33aa091860e10d90e1c944308069a05211440cc2244889c02c01a08a) e10Z)
 (e10U 0x4a8eeca8068ccea80446206a264212ac824e60f490695471260393682cabb208193c340de1950c481ee906e92a4c2070284954972160393822ba1cb2900cab0e151a5c48c24e864e8b22c4612902a8573641209280d431a3a8813cc065d60d89041a882cea70c4802f3c157586432106be09c2bb1a1083aa02dd5a0c90061e80f8848510c18c42c068148208) e10Z)
 (e10U 0x1c11d58c9994c911418c94c1048442558c9c501e8a152ca86e204e15096975241037ae60b2c2398813c914618dd49041dd068c8b0e4260e043275486310262218baa4131883690b151a09c4c1de854ea906c204c4c298467105236be12c3a131a80af70561d8c950417681b8854124406c22c04c08c1a8) (e10N (e10N e10Z
 (e10U 0x32ca941abaa0211a1891188084bb211a8865b115e5890c5432d8870e8c4a62196c29892641350cb611bc213289865b0666091854c32d82b8150924460c42a0921c04901c0ca) e10Z)
 (e10U 0x556437542507665301041332120932641750b5e834b921ab00cf941649cd1418668a06d2870a2056b4917965240319a441bb4a9a10855911591660c482d80626842d2ea13e00e8746532109e403f011142904ac08c190520a4129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRRLL : E19B.Tree :=
  e10N e10TRLRRLLL (e10U 0x106eeac682b2c8eac648a8446d02420200ed08462a0376427685431021ad20c322938188bb80e5920c94406ea492cb0680243592196547230117682b4a1c29080dc262254dc85006d124d2a8e62042d0916935274101b44644a29b8090b42261d950c8406b90d0eca864202708597563412013841baca1b1080db1325610dc0845e8932ce8a46203604686745321016e22cb3a9a0900ab10e15258c4806d864ca90e64022f4318647251301b013432ba19080ab096591cd44805b8470a86ec4203301995437612017209c29a339080b9036150dd88404e80fc04510a2a0851c0386) e10TRLRRLLR

set_option maxRecDepth 100000 in
private def e10TRLRRLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x150d1c95d80d518c491880d4484259d20c482eb224d26a82e0575485539461702ba822e8150428c4248610b018816069) e10Z)
 (e10U 0x438339232aa19232b18aa190809904c29930a042542a5608d841212a1312a6c48210949459826301484a48c2cb19200c2519162588c106128c58250520b80981502c00e0c8) (e10N e10Z
 (e10U 0xecc86aca46a40628246802090b26c205a0029794382601d000ae216044905302b020c581182c08604b) e10Z))
 (e10U 0x756618637543245361572204341201058762143058b033c32a1908219815da14d04810cc072eca86420ab1069765432102f282cb3a9a09017940de590d448164914f2a86c204b20896975431204f841bb4a299082c9151d6518c049640a2cf2a684209f04576594321058418bab49a0902c20a61d950c8415a82d0eca86420a68158675431203ac09c33a9a0902b503a1d94d0840eb01b0cea68240a680b58764321049003e4148490e0230520c42a7) (e10N (e10N e10Z
 (e10U 0x5542436645315323264100210695721403c8050a9ca41308633150d2165804b180a3a052112412c2260640c40d00e06a) e10Z)
 (e10U 0xac8a8c4a88a684c64a406622020e48b062c149e12436217085a4d01ca129c30852743258c9c60169320ab30e86421494e0593281604a4803e4142490c8284448a21a0540c9) e10Z))
 (e10U 0x19495cdd501519dd9148d8c850c484021d14c5880f3c0cf0c8a406264e039754361203ce854c232811899340dd6190c840f40e0eb0c842606a86265981320436230cac1b12081e4151da114c408b78a32d0862a4078c467864521302c621ba9c321081e40e2592144c08b7862ec906a24078c2a9846512302c611e2150490e02484901a1e7) (e10N (e10N (e10N e10Z
 (e10U 0x130e2c4c886ec68aa048624462010eca6482173086876543210b4c42cba1b289059620e55d0d8842a68932ce6a824153c43854763210a9a18c31ba289054f08e5951cc842a882b0c8a6e4215440d876543210b7a03e05444a112320a225070034149) e10Z)
 (e10U 0xbb4323aa333998a29902a181108843ab10a183f541615d848d01faa06d2e84a2612848a7865342108f844ac33909a047c20d9e5148c42508a8ed0a862411f0515687124308f822b3ac219083f50c595e0d0481fa852f0ac84621244158675421307b209c3b2921883d9035d618904c248817905810c40cc8290520c41c8) e10Z)
 (e10U 0x15c519551dcd50cd885950c800448211945c0c9c9c12ed0864a20d820596457103272688cc3211a88360415a614c8501cf984d30a86402e78c135698721073a1c43b1aa09039c069a60d50841cd8338154128310b012826046128) (e10N (e10N e10Z
 (e10U 0x2221b092b3219029b29100898434a10a98624119da085140f2c08acf28a20657f043864972310cc01a342389a815fc096615188c42ff80f9050928412e022486144488d00ca) e10Z)
 (e10U 0x1419d9d509950d885510c488c042515885cc2b120d2a4c62e0968105596831240b48512a4390b01d9311551e0984c2d1054ad062e84131c0e6735184029ee06e114248510b20b01901a0260e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRRLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x557263445836517640402313210946532810be08343b2a190858940d2558ca042f810cf0ac8642162483659438201be024b2c3a1180d8910d5924e0806f8052acf0846036242376548321098409e416041502b10a816032038129) e10Z)
 (e10U 0x230a8b13ab0a1b029993a1a921080322c10b81ba48161d908c145e44072a906c4211f1289574360128da84a4ab41081baf24594ca1d041ce038690cea2050c81963589140288e0aba32c009930804d611c98c421881bc0491182a083148450c2148) (e10N e10Z
 (e10U 0x67045625305204322413110845921630d1413641414890c3808a2145410a3808602b) e10Z))
 (e10U 0x6544755665443537416320322110064851702364304b22b810c1b2080e61d44c0918fb0328ac40e26c790584936217062c292a498934030a11a10e5948418e8710ce6a8420bf0198467512305e809bac311a00af4035d1a0814c58100f885811229091128450c2168) (e10N (e10N e10Z
 (e10U 0x390ab2921832b193192200a88432b9218865d4859e15084c3239838250528450c8290520c40c80e04a) e10Z)
 (e10U 0xea0ca488c68c44662a4ca8620210ec864a2159505854732160ac081bc2b190a053e20dd618c850274886ca90e46214fc346758324109b612e11484c103340a8188150320c9) e10Z))
 (e10U 0x574745435612456125630743132201087321056440b01cb28c11822644465854a0c1132212a9064ec0298c4c6594381204c42532ca1c081261126560c859012f08d2cea40682650435438726014c61a32a4c18902620c995260c409308632a7024c809782696570234132811c298c932023e05a1945d0c81178270a2652c808f80e86154732045e05e0928450c12c04c10a227) (e10N (e10N (e10N e10Z
 (e10U 0x5525674046356321032324110796541032bfe41b2c9398a062614a1a4c091470f0878154122430c82c0829901881c06a) e10Z)
 (e10U 0x561525616463243534432102100957631420964832cb398a104b2219da54d040a59092ceb2682052c8297654832109840e6416041502b10a8160320260a9) e10Z)
 (e10U 0x1d05d50d49d8900d498558904cc04255cc81851fa20b2ae4260c8e01036947352107ea542cb3881923462856584dc091bb112e9264ac20fd84c76385214079e193a4329081baf0c611d89440db30528cf0024a6e90236873514026fe0ab438a982137004de14c11885e401bc048312414b02306810c1a8) (e10N (e10N e10Z
 (e10U 0x8ce2acec4a620a8a246604280d2642b0819a486892514063c0441b1c8942826691260a45410db01087484c10540ae024488a18540a808a) e10Z)
 (e10U 0x38342bb1b2a291a29a1a10908804ab190ba058341a5d4d098425da0b2ae6482c12ed03685372140b78493c32918a04e820d960c9d042de098ed0a648213a04587654321098603e416042905310a814831032109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRRLR : E19B.Tree :=
  e10N e10TRLRRLRL (e10U 0x2443aa33a8b1a9229080b1bb1191882043ab1920813b81a1d58c900465c0b0ce4a80623f60395643710227e84cb39aa09011440e24d58904095928f0a8c62042fc91795426310288463c2a1b0811352265d58c90409010d2eac648023e48587635412015241ba4b299081431c1d618d0480a10c50aec86402498618593624102722a3ac1b20090fa14659d4c90408f08d2cea64802314458673541201f021c2a3b19009120c6151cd88049a0530cae86240444238654732101d00ac2b21b9080ee0361d950c8407380f885412438092034346) e10TRLRRLRR

set_option maxRecDepth 100000 in
private def e10TRLRRL : E19B.Tree :=
  e10N e10TRLRRLL (e10U 0x6744675074623543235610682374512011076853210410f20bb42990a008680e551cd884042a512cae824061e5219643275100fc864ba9930a008142a5d50d840832213268a42ec01d50687543260108e82cb3a1902886340d651d8c84042960d2ae284061e4a16943725100fc4a3ca9b10a0081249e5518c40832122728a24ec01d48678542360108e42b4ba1182886320dda0d50840410b0c906e4a201d0547684531020de28a34193a880741319e10d440837892ed0a64820164455438762101021c3aa4309810630c55d2058c0831852a8470ec2019c1c8742651300960d43a1b290083e06548d9c61003002d0e68c4a020f41586754213007609929b0bc20060039e0d0994041e81ad0ea482600ec0b6578214300a403e2144448e00c44a5) e10TRLRRLR

set_option maxRecDepth 100000 in
private def e10TRLRRRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x19145d1491954d88d04c804048c26190c5482c390d2eca6482147485768435120b0e25433a9a10851d12650c9d9442c30392cae486216f40e965724310a3e06e054848914310a8248700260e9) e10Z)
 (e10U 0x8c8e8aca86c8462a6c42a642024012ec642a08d71059672310546b881b421ba908414261a10dc4941ea924c90e6a241050686487315207aa32432b9a0813210a5a15cc5009b304aecb062084c80238563740126420cbab1c0a01320055960dc4109b30278450921460d02a06081c188) (e10N e10Z
 (e10U 0x2b2322a89a29a31918910806414448508b20a420c7010a1a01600b) e10Z))
 (e10U 0x8c0ca2e86a8e68caa0ce84626424020ec428700aaca05962418350564852ca4399082b12c15a0c9c50130894eb285020671c4965924183038e234b4118b82261115da4c84150be086ca92e4260984328547912034c218ab148a4181f3099d8608e4114f84ad052062a85942356128934053e0d3b10cc2019f3065e08244d14b2826d204306a88c00b79012384546003d0528450c0ac08a118247) (e10N (e10N e10Z
 (e10U 0xca8626c4c8a6a480a8442602130ca8406388c83968542031c8021ba1c329086350e2115c984c31b0558151128448c8290909c00b01a08a) e10Z)
 (e10U 0x80ceac886a6e4a8c46a624422010c486e0a33cd0a865327104a0284b4ba10a81d16214de14981068a894ce704a8212dc0e6378254019b806e41414830c3808a150320260c9) e10Z))
 (e10U 0x5865754354760245264618223130107685421303512133c2289019a8905e00850d94c74072c9064a0269d2497583120434490b4a1c29081a7261e54e08500d1124cb264e8206984c68943510233a24c349a0a9019d11a61d50c840c6886ca90e62406943256478130234a18bb1c1228819f099a15cd0840b4846ce650a80267c198653724012d209f0114428a82147010a227) (e10N (e10N (e10N e10Z
 (e10U 0x1959d4d521cc8958c04c811084422495058c2f810cf2a862c053ec858965320419b041b2cba1009db418619cd09406ad08b0c8e6a2056b429864375102b620cc32993a084f803a1d8c95006b081b2eca862414cc0b854761320bd603e03504910a310a124868064169) e10Z)
 (e10U 0x6764521430164762533255421310087543261092682ba9c321084680e194e1c9041f8068ca90e42611c43285476310288018b29c0b92048c0aa191cd480595852ce9046a211a4257542861309220d4321ba900b07065d90a0d4422d82b845213040cd02a046086168) e10Z)
 (e10U 0x239b2a3b29b02a11aa2311081908843b219082b80c05e54a0c185bf9248b2470c02dfc4c5439872106c81c41bcb1028b790c8d1e6008598a8628e724ca02de42c57490812662a14bab490a1837e09990c26085596033444c10a340a821442886148) (e10N (e10N e10Z
 (e10U 0xe0c808ca86ca6486204a42620d06a8e42182c89638547210c8a24b21c3a90863e0c5914a0dc433482b845213040cd02a0819881603408a) e10Z)
 (e10U 0xcb00c22ac84ce4a2684866a4020e6c904a035fe116875421309ed01cb1c21280d7f4865e11484c27b206b30864e21650c4698543210b2660e09444c0c8290510a41a01a0c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRRRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2a89ab81aba31a3128b189210804b1923a885f043259cd490068b20ad2906a025634a1783624051bd641ba4b190a84b010d19e548c425a04ae6ad042817b013876543210b1403e05424c104b80981302a054109) e10Z)
 (e10U 0x185c1d14c5915d50c98d58d0884041d94e0850238c24eca906402d861197543621063884cab219380c3041565d08d8062e90b12c4ea2611c01a6793542106080ccb3940a1844e059d64d890422382ba051112304981a026046128) (e10N e10Z
 (e10U 0xc8aa8cc24a8a6244860260c8b2e4261a2032845963102cee18e054849112302a82507010c2183804b) e10Z))
 (e10U 0x7076546354651426437013253120210876541320444834bb2a09812cf41659d1440c967a06f0a8c6420b80986854712305b4493c31928a02cf229d6190c481700d0cb0e82640b686476823541059e26432ba19082c60b2159d0c481090550cae8620483c2976584132043613342ba09812bc095961d040c9010470ca8e64208481c85647312058c0d42b23980920f065d592048c10d82cd0a8e26048081565847103257809c3b2a190821c03a1d950c8050601b0ce8a60428300b6875403214fc03e114248518340a8182327) (e10N (e10N e10Z
 (e10U 0x32b1932a8a212a1a1891001882c21bb10864f261961d0c843140c3c04a11440ca4260621440a81604a) e10Z)
 (e10U 0x2a0b1ab21b2993092a1a10908003ca98932053821a254c498126b90ae90c4a6214d8688573162409f82543a1b289050c06a1d4d9040a8b8330c86e2a4134416857361402aaa0ae054448918340a0a1868046109) e10Z))
 (e10U 0x2b2c4ec688aca844866ead0264002210eca864208920687654321034f02b2c3a18901a780e515cd8481152152e8a6c4028410995874312041681a4bab189022a249e5518c80508122b2f06824082c835794362104542622cb9b010a101261e550c8410588aea92c64208a83454796302142018bc2c9a10820b09619d50c8411302d0eca86420790156587431203c809b42b9a108226039e158d0840f201aacf0682407900b98764321035403e4160430c22a0540c42c7) (e10N (e10N (e10N e10Z
 (e10U 0xb3a2b329aaa21a1189901082c938b01a61f284c65c190970e8c3a050512412c8250640a81900e04a) e10Z)
 (e10U 0x48ece8a26eac2ca864642ac6428018452130340a81901c00e008) e10Z)
 (e10U 0x1951cdd90d8540855950c8508c8042195040dc9f1206b0846ec20f688c5843271607a2452a43b18903d31c190e1c9441df868f08ca6204c703174382651068a163c231a8813200a51d60418c9cc84aec8306a04c301568437215079409aa301c3892e803591c4a0d41e40178252124444d02306088c1a8) (e10N (e10N e10Z
 (e10U 0x1c158c9048d158c891584d4041e5950c087109078252121450c42a0909c00b01a02a) e10Z)
 (e10U 0x1cd58d8919149590c4950c484001e11948c429a90ae90ac46214d445765934120b54153b2ca1900cff0a5d58e50482d5034eac9264033fc19876543210b5006e11484c103340a8206640680e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRRRL : E19B.Tree :=
  e10N e10TRLRRRLL (e10U 0x3b428a3b343823422a129992b1090980833c1a108291490654d1c984089a292c85060a242912943527610222864a1b093a80e741a551c8580c4ca0b2c62480ea245035948362102245434a4118a810d289a560c841088942b2684ec204308c58341276012a4334a290b81898215a484d01d473106872a4ec204404c64972153016c233acb18a011061155e450818c75886a692e42c043c3275481306221c119b1240ba80eb05990a00dd447080fc0449052c0680322c6) e10TRLRRRLR

set_option maxRecDepth 100000 in
private def e10TRLRRRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2a2bab83b2a31a2918b209190804b1b92028d4040da560c9042f3148d2906a04378ca1697352401bca42abcb190a05a910dcda549006ee84aae8d0624175c13876543210abe03e09414c104b80981302a054109) e10Z)
 (e10U 0x6877655234367125230542430411097518032689488ca319400ac38425e50c9854226914e93026a411306456397240185c1a31ac390a03970c8d965c841224863a0521143408310a2c0860e8) (e10N e10Z
 (e10U 0x64747636135404213250210954873210cee18e09504a105380942244c10a3208602b) e10Z))
 (e10U 0x11d158811d518c1098dd58d440c84481610dc984163128d086e42a0a709268547210352e48b421938a81e6229a14c5d0094b112f08624ca09f48687621045347241aa43993082c6191921cc85414e0c4cb0e84206a5c616482371503cc2532c09ba01296125d204c99413e88d0ce2408a68e443631824750536133b24190a819208d84ca11d414d82ce8c7042a0648138432176504b205e05504a10638082870267) (e10N (e10N e10Z
 (e10U 0x54c0590994d914894c104c841a610c854329984d3042860b824c1790432165ca441c13aa0831e4210d8d65c841328863a052111412d022482918340a80aa) e10Z)
 (e10U 0x1581515958990d484d0490cc8042594c9d042622192a6c4e02945509946320715a8a82b2cc190a0543189d524858c2a004c90c62ea413040e3864175029be06e054249110b80981502a0260e9) e10Z))
 (e10U 0x536365534476315743252471021120076438251041d0a3392c188220d846609d04c1506a432ea4902067c1097964321503b06134921b8a81cc229d6188c500dd8c4af30264085f46195726314030c2933c8c118217414659c04914cc20872c4e62a806742678165304231a11cb11c0aa01c305a24118494cb48270a842ec607cc0e87354612033605e0550490c828842870227) (e10N (e10N (e10N e10Z
 (e10U 0x19509918c959410d084cc844025609184c3008952cea428617f046684712503c1012c318ba2815fe055e15098c070200f9050920c30e022486144448e00aa) e10Z)
 (e10U 0x65477565344327637125034122100956472130828894aa339081bd544615d9040c9ae206b2ce642812a0a268754103263e41bb4a1a88140c125d658c500a5208ae8d04a2612902a56837412062c0d3b1ac208130a065da0d490418e82d0c6ea48032581564875103288a09c3b29a10836602e1d94c90418f00f8452121442e0248460e01e8) e10Z)
 (e10U 0x2ce85030a6e4ca86a86c8642042128ea46c20eb50694752360175a82a4ab91b083ad219255c8d805d690aeb284c620eb44a75942630175a24aba4931883ad0a95d2498c05d68530eca86420ee81a8765432017740cb2c3a11883ba059961d08c05dd02b9058106406c42a0580c8188) (e10N (e10N e10Z
 (e10U 0x3a29ab23aa0b1101b2290089832ca390986671499651c8c07030a30eca8642181c43754831620cda1343ab2189062408e1d158c843048279050524428c8288851c0428700ca) e10Z)
 (e10U 0x12a332bb281a9a23119a008910842b3a18905ab40da551cc806bd122b0ec682416a483649832510b54321a44ab00959d1859e0d094067088aec5068a033a425876453210a5803e815042904b089819029054109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRRRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x3a834392231a9992b09902209084c21b1280d9d215e595080c6d7106ed284a6216504c968354102bb624cb42a11885da1165920d440acd0532e6ac84217a00d8765431209ea05e81504310331092222680c4109) e10Z)
 (e10U 0x5d8c5215d211cc998d4410d488402595c850c24420d0cae20684e8d0379564213075a493cb22988145e245a15c410ca1c906ad2e428611f0467586421305ce21bab4a1900c850c5d964d080641852ecb0826411081685764321088209bc2b1218847d03a19d4d08418d017885811140ac42c0520b01a8) (e10N e10Z
 (e10U 0x1d805d8c91189454cc8041cd88655034701d9050522430c42848a182580d01282602c) e10Z))
 (e10U 0x15d8114d5cd5891944c0909004c84255ca00c59a7a22b2f0460c2d3ca265910873269c26321c13a882eb0b1cd206409596853269002ec4bf4264632857015d60e1ca0438932fd064dd06025499682d82511182c0851a042886128) (e10N (e10N e10Z
 (e10U 0xc2a138b2299322a0191008984aba1b10863f1261d950c843320870a6e24c8196c26864753120c7a11c32138a9866105a5d158c4830a0278850530418d0288851a0428700ca) e10Z)
 (e10U 0x1d58d0dcc955918d50900848440248d905d429020d2ac862e0555d05586241730ada432a41bb100d6f16192149c4c297894a4702ec814340e846327501ab006e81444450a32094182320260e9) e10Z))
 (e10U 0x230ba2a319400b3a29a93218019090842a3b19082804c1d0a0d45813b2450a8e0462c8e52172518304649c88b8992402b1b442561d0d8841401908f04a62c09d8c2587420316472608b91c202b1b42449c54e011927112650ea82c0998625487213063643098b92c0232431244c9e141192186282a104e6c980151405287364c006f012845101a8852034207) (e10N (e10N (e10N e10Z
 (e10U 0x58d0d9d909144d4d148804401e614c410b190870e72a48218d434984721503c2e12bc2930a1861605a1d9508c431400f8850930414c0a88941a0510320aa) e10Z)
 (e10U 0xac80eaa80aec886ac4260462420f042860cb38a039784520169d0a0ca8a11b044e7415e5214818674144b28246d0139c868765910439bc03e4160418c8214448c8290620c9) e10Z)
 (e10U 0x647654455423740536126321201307643821507db092a3b41081ba884611d40858de440730ea84206fdd8194572160368282a2c99338840513118ca1d441f3038e72b08204c381934897150272e0aba4b408192f904d95e08d005dd81ba051112260851a0430c2168) (e10N (e10N e10Z
 (e10U 0xecc86acc2646068a842402090d2e62059d031784263510ce60ae416042506302a820c521303408604b) e10Z)
 (e10U 0xea8eace88a66c460c264a802420f28a4c2616f08a894365102b2a44bcb2a09185ac20dd65098c42c08992906ca2052e849867542310a9022b2a4b91885c40d2595cc9042d604b2e6ac84212ec0d8567431209d005e81504310330894222680c4149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRLRRRR : E19B.Tree :=
  e10N e10TRLRRRRL (e10U 0x10eca8e0e26a0ce28a4c68ca46420864210ea8c6420548986954823102804a34aa41098140249a5520840ca01230eca684203fc8c8765341201fe4543b29a0810ff22615d90c840a90d0cb3084620500646598421302803132cc2108194018619cd508407f8990ce6a82403fc4a8673541021fe24cb1baa1080ff0b258dd504807f8552c6ea82043fc299365742101fe0e49b2ba0900ff06a4d95d04087f83384541283809800e286) e10TRLRRRRR

set_option maxRecDepth 100000 in
private def e10TRLRRR : E19B.Tree :=
  e10N e10TRLRRRL (e10U 0x15d120cd92051cd9950948c85d80804541da15084c061484ed0a8420630a419643852101828c4a1b13a880aa431a560c904060148f2b0640822fca279583201417e50bc992a3080a0231e558d04804e114f2ac6820427089794260531134433ca13028989a215da150c8405f0990b2c480622dc4a85962401316e24c349a8a100a311a1a4d450085188ac8b3042602f43264598210317a18baa418b100bc099d520c58085e04aeca9062402c41a7654831021620cc32ba190809803a195d0c8044c01bc04510a2c0819a0326) e10TRLRRRR

set_option maxRecDepth 100000 in
private def e10TRLRR : E19B.Tree :=
  e10N e10TRLRRL (e10U 0x567147564373465452663247105732201106548273100b114432193a88057832158c9c5002b4150ac64e20815a095734208610a7032b9a1040b0538165521c8c402c2612c86e4a2015d149563721400ac894ab1b90820564465cd00a18429a0d2e680502c14d056984321500aa6134c219082855305a50dd48402a130d286e24a014c926943712050a648c4a18b92805322a250c5c81429912af2643080148465793218040a422a1b4c39080510e1d24994c401c038e924ca2601401a7492651030a00cac21b8b1004f059610dc58082782b30862ec4013c0e98431760209e06f0128290520463a5) e10TRLRRR

set_option maxRecDepth 100000 in
private def e10TRLR : E19B.Tree :=
  e10N e10TRLRL (e10U 0x46738346573842686714521564537032120107643852100530c3b21c1288029851d90e0854014c250ea8c42060a21187542610304b04c3aa10b018258161d508418c12c072c906a4200a528964832510052924b24190a802948a5d590840c142432ea48c2060950997524160304a82cba92083182540da610d484014990d30864a200a4c4698432150052613cb2a1081828305e4951840c12912f24a82c060948579254106304a41c3b2a19080271c1961cd0840100d0cb0e64820080646587321400403143b2a1081818186560dd0840100b12b06e482008054958372140040294bb22908181814619d0d44080e0930ce862a040704586743105203821ac9c3a1080200e164e1c904010068b270e42800803279465210303018b4239a88101c0a5a11cc54080e04ad08e620a4070239843751020380ccc21b8a8101c056610dc41480e027a0540c801c564) e10TRLRR

set_option maxRecDepth 100000 in
private def e10TRL : E19B.Tree :=
  e10N e10TRLL (e10U 0x6af0ceb04c0664c8ae0ac830e26c8846e42a200ca87042e003e1265438210701f08b2a1940b800f829950ca041c07c12ca86430e003e0665432180701f02c3b29082180e80e56118c84006aa12b086c4200354895843261001aa2433a990a000c50a19d4c8410062832a90c64200353095483621001a944aa41930800d492195cc8500062450cae6420803121964372150016894b21b908280b446590c9c54005a152c864e20a02d09964321750016834b2190b8280b4161d948410c04206b308c6420034d059843621001a642cc21930800d311a1d4c850006184d0ea64208030c159486321001a582ca41b10800d2a16520c984006948d0ae64280030a268573210401850b4a1b90a800b249a50dc841405922d2864e2a002c8a69432710501644b4a190ba800b219a50c85c140590af0ca42086020834396721500162921cb3908280b1450e589c54005894872c4e20a02c494396217500162321cb10b8280b115961c8410c0408686d2e42a002c3243697210501618a1b4938a800b0a90da49c4140585286d242ea002c2643692170501612b2bc1082180808dd9520c84005026eca8704200280b76543281001403f0130038743) e10TRLR

set_option maxRecDepth 100000 in
private def e10TRRLLLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x310aa312bbb29a21991a28108084aa31c100ced42565920c80676922cb30864216f462659843201a3e30f0124460a8248621500d00e089) e10Z)
 (e10U 0xa90ac4c6ea68482ca8e262640042130ca842610418298563210481cc0c2bb208193ef40d61d9040c99e906ed0a68204ff44965973140281422b21cba900c120e151e1884c208864a8f04c260fd82a5683741206740d3b1ac2081386065d60d85081c482d0c6ea4802fa01564875103272609ac3b1a10832002dd960c9005c500f8452121442a824870118208) (e10N e10Z
 (e10U 0x24475056561353641320210461078532cea0e60941491182c088a14681484480e02b) e10Z))
 (e10U 0x11d55d959d0d8944590d4c108c4884021d4c9850141c150ce8640a2992039654823105108a4aba41009a834465d908d40539a0b12ea840629c8835698423105123234a4129882630b25d20944c1380550eac8264078c266857423013ec12cabc210189fc08da50dd48412b8392ca7082409141a7854613203760b342a39180a5605655d2080c51f0272ec86a4208d00e87654321035c03e41424a0c428458092267) (e10N (e10N e10Z
 (e10U 0xc8ae68484cca6a8602440226112ea284078dcc1980314562c6241b9a4130a86360a9d0a0c59430584d8254124424c4284909283801a08a) e10Z)
 (e10U 0x5767655466454334123012032107382140659df01cc1920b02cef415a54a101c6771246b2490e033b84c1870645399bc03e41424a0c428460868150320a9) e10Z))
 (e10U 0xa90868aec2ae6288ce44a6ec40a6024210eca862045670187654312020b01cbab21908105415a50e14840ac130d2a904620554947854921302aa4934aa41881133245e550d840894112f2ca8264047c8678654230117042cc2b210188b820d9260d4840ac0d0cb3084620554647589421302aa3132cc21881133185d64d1840894092ed28a264047c4676845230117022cac2310188b810dd0e55840894052ea92c264047c2675486230117012cb24290188b808dcd165840894032e8ad2264047c167456823011700aca32c10188b804e1d950c8407980f504a10638098214386) (e10N (e10N (e10N e10Z
 (e10U 0x8ec26ace8aca480268a26464200f26c42a817d486839621450bea233aa4b19085f60e1d5258084efa862e8b20c4277d4298763542109840e4b39aa0904c206a1d8d5040af98330a8ec264175c16845716320bae075112844502b20a4248819c0149) e10Z)
 (e10U 0x40ece8ca406aa6282a68c26804240d0ea846211c60687654321088101cbc2a118847141a59d50c8422020712c8a64031c48979845230188041bb4a29900c71125a25148c06200878452130340a81881502a108) (e10N e10Z
 (e10U 0x6aaa86864208a804624218150928450c0a90981c04c08c1282600c) e10Z))
 (e10U 0x292b2a18b39aa8b232119211888004b239928830b492191cc84159a242d046e820ad709156837241066e2a3ac1b10a02f6149960dc8411ac0a2ad064e802c984c76832514069c252b1c13a00b5b0b1d8e094501a9855a050918412c12307000e148) (e10N (e10N e10Z
 (e10U 0xe8c868ac6e608ca6a242044212e8c64a21998a4847365210ccc2c41ab90b2066409a54c9d8503320358152122450c42c08a1841881a08a) e10Z)
 (e10U 0x3a942a12b8193a2332a0919880843a9a3100d0541651d8d4086b5206d286ea20547891785634021adc41b2ca1c108576131da14d0806b588ac692ea0254e43167483520199612e41424a104b808c1503102c109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLLLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xd50951d0d9880c9c558950c404250d9d440af1a232eac6408367903785324601b2e42a34ab98095e0145d20c99406e888ae650a8c032e425875643210a1403e09484c104b40a4184190380e9) e10Z)
 (e10U 0x22b0bb2b83091a301aa1a818921082a4399300c2819115e08c186140c4cb0e642091306154823761074e2623410b81ac2d1255200c5d8a2a08c8a50e62c0e9c3264287130585a18a28409b3945409950ca1c41a27833905810a414a820a54106148) (e10N e10Z
 (e10U 0x35614660443545210323210653974210d081c70130429052a092212641444880e02b) e10Z))
 (e10U 0x2bb22c2b39aa2310ab09921810818903b4210a982d281a1590c9c0541c0b0eca86420762039864251305a4854b2a1b900a8342659d508c40ec206f2c8a6420af49189642351055042c34a291882bd145da5094c4154092ecb284260898328657432103c218acb4120982b50aa1d58d0840e4852ed3042860ad42695763241039212c3b2a19081b108e1d914c840db826f0c86a4209440b9684325104a203e21444c0d028861038287) (e10N (e10N e10Z
 (e10U 0x323aa1a129318a0011a9893083b41892a062511a1e50c540b1608b0d22480a780c43683921054c9211b41238a9864a059e0d84150b0e80f8258118414c12c084948488b00ca) e10Z)
 (e10U 0x754724753262661340432503110796524130a9e4544ab2188154e2262590c09465e906eb26c284153454967430521a8622cb2398290d48096195d048c2650470eac864213300d8576431209c205e414849103308a122270070129) e10Z))
 (e10U 0x468263731547475627546213320110087654132042c834bab09a012084165d854c108e6a06f0a8c46208449478362154039a4342bb1a100a171a215d9084c10c0c50cea4820682c6186742530134e263ac12301897912a19d1448c0da88d0eca28604688458671540322e021c21bb29082100e21d194c409078630c6e4a2808382a87563402141a11c2a13b1881fb0721d518c804fd02b0e8a6c42065c0e87563421032603e116044909340a81122a7) (e10N (e10N (e10N e10Z
 (e10U 0x884268c4a8826aca264642000d24a870217f886629453810bfc2332a494180dfe0a5914a60c06ff033484c10540ad02a0862066406808a) e10Z)
 (e10U 0xa30a6c484e8ac4ac26e80806264212aec86420d09069674532017ea82cb23a9810b3240da5d50c841fa90cb2e8c6402d088569457301266441bb4a9a0904ab1299e4d5040a55892ed0a86043214435469823109541a3ab421900c830955d920c8424182d0eac68240f800e7853641027c006bc1b2a010c9202dda150c8421d00fc048911422a825070130208) e10Z)
 (e10U 0x1d18d95d95a1d5854108cc0c90484191448de01e440cf284702a0f088a74396521076e1c2b1cb92083790d15ce6040917f06306924c2a0d8c2a36591820474014bb24909a83bb09994ca5c4118403384521303408910a26086128) (e10N (e10N e10Z
 (e10U 0x3b2a2b1ab3129882189011a083b4909aa065911a1a548500f2288b0f2a4208782043683712540c6c134318b92a0669059e4d80514b0f00f8158118418c22c088942450b00ca) e10Z)
 (e10U 0x1551915c8d550d809ccc90408442594c9d042d4219286c4e02b3d509935240716b2e82b24c190a85ae18994e085d02d484c90c42ea614980e2754186039be06e414249101b80891502a0620e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLLLL : E19B.Tree :=
  e10N e10TRRLLLLL (e10U 0x8e10ae684ac2ca4ec8ae68204c64260210e6ca284031e0687365140218f02cb21ba9080cf46255d098c4055218d28e6a420338a86947512301a25134a3a89018d1285e18d1484053918f2c46a0823148a79623501418a44bc9ab0a100a4219e4d5850085210aeb2c6408230c6275963201418630b2c2390980d01499611c840c680a2ed0a826402bc4676854130215e22c2b39a09009a0aa159cd04084d052eca7082402a01a7653841021500cc3b2a190809903a1d950c8044c81b905212438081868306) e10TRRLLLLR

set_option maxRecDepth 100000 in
private def e10TRRLLLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x884e6ec0b2908a0a460642264210a8c46e215d105837654210acc81ac3213988574224e19d49042b3106cb308642173062658743210aec30bb412a1885b610d9ca14d042db046c6a90e42171819364582710b8c0af012245109290981a05201c149) e10Z)
 (e10U 0x3a3ab1aa20c29a29133989890108043a1b12884182521d51884c2081252ea428c61040868476352108303442bb2091841018a55c4990c2080952a8e6c420fac2a97463520181814ca2b9930839609a15d8c9005fe84b0eca86420e3c2395437621072c0d43a9b2100bfd066514dc9841f582d28e6c4a030301586745231071e09cbb192a0838f02e59c8d1441c780f8151122460d02a086182248) (e10N e10Z
 (e10U 0x75545215362343060312410795384201cfa0ce05424a114310b0228609602500e02b) e10Z))
 (e10U 0x39b3a182b2b180ba2a1212b081098904a9b892032b64860d49c50195ca22d0e8642a0760c267823140541860ac21b9300abc251a0d1c85413a124d068e420a9cc9187431265053043439900a3298220d8e1d08540ee8c4c50e6280aa886184723615052a2531c093a02aa1125ce048195121887068e42ca07f42685271036432411c1a938b202ae05a0985c114cb882708642eca0ac80e86210735438c05e05504a102b10a2070287) (e10N (e10N e10Z
 (e10U 0x3430532665246545421231100694572130c864944a2901b0e1d20dd619084c321087a05410c40cc2244889903801a06a) e10Z)
 (e10U 0x33b9ab1a231029aa131a10900883cb21289851e22a25509840e88912ed26a482147454859462103a3028cb1ba9200d0b0d2151c98c42818590ea6c2841340168573164209e207641424850c320a420a70046109) e10Z))
 (e10U 0x119d8dd50581194c959114c84c488401c418a0d14e3412b284e26c07149269548201338848ac920c1b01c322a24d49c050e1112d26420e8a66c85549832610382322a4c189301c0189d624480d0dc8c2a522906c06fc4a8594270132fc24b14818c2297e1154865cd180df064ca930620466c316209138452cc12d412840ce0250818381e7) (e10N (e10N (e10N e10Z
 (e10U 0xce8ca62ca68e0ca684a604482210eca8642174838874652310a8e1a3c23290985350ca61158840e9a8630e8c4a6214d42c784625130a8e1544a293009d350a65d0994c069a838f284ac0634d41a984265103a8e0ce11484c103340a820a64106149) e10Z)
 (e10U 0x1d16101d49848158c8d15808d0c4425588c5c1194a0b2ec2064a92550368547210380e48b2439a90849d1a1d8e095042378590c8e4a206c04297458216036b612c32b99020bcb08dd0ca194418b0390a86ec204d601974628150387c0ac2b1b80a147304d590421c8e1c01b8450920c60d02a04508c1a8) e10Z)
 (e10U 0x18de11d54d08d1d5809949084c044255d0580c9c7a132ec280a64e2d057963251407064534aa1b881380225925d4c841c68e0cb0e24068c886165917023466a28c323a90983820ca1d194408db58630cae42860e24267856324106f612c23932898386069e18d50841860338858114406d02844a0981a8) (e10N (e10N e10Z
 (e10U 0xac8a46cee0c4a8282466a4020f2c4280a783483769214053c6021ba1c930a863e0aa151c8418f0f04780d1130424d0290831a01a01a08a) e10Z)
 (e10U 0xcae8a4e86c4c06a68448a2620212cea8642167106967532401b3682b49aa4100d9a2258e5160806a7092c8730a40360031756493210b120ae11484c101b40a8188160340c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLLLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1919d5591cd944c1490d084804c1e54c859025e90d086ec4a2163834857264310bc80e43a1b28904c006a1d0d9440a8b03328a4e2c6176016865317420bd4076054848914340a820a640460e9) e10Z)
 (e10U 0x3289a3bb23a902b1a0b1901a0a9084b42a1180c76505a550ca0059e10aad28704030f4497432965108ce0e2c214b89846506a150dd8805758328ae5230611c0168453726016080ab2a18cc1044e03a150c9d8061601b82511283209418432046148) (e10N e10Z
 (e10U 0x2a2123b2b929b0208819908321cc390868a0e1d5260084f3e862d0ae482079f829958274103cfc0ce114848312302b0228641442901c08b) e10Z))
 (e10U 0x8acceaaec6c4ac2a0846646082420a8e0630c4ba2069473081265d084bca1932882ed23192614c841760e0ca72e4280bac328537912045d618caa410b182e3099d50a1840d71833a0521143408a1062508a108) (e10N (e10N e10Z
 (e10U 0xaaae8a686cc6ac2640804224112ac28407970a1976253140c6241ba41b290865a16215d0984c31f0958151130428c8282941881901a08a) e10Z)
 (e10U 0x9b13a832329a1b2292290990083ac120b1853d81944dd8a01275c0b2ea9042614f912893452701ac642e8148450c4248610a818816089) e10Z))
 (e10U 0x641647453272763340541635502121086217304548708c12980ba324281561d0d88412099112c6420a88b8c179362105435c50bc909b02a2402262480c59511810aa926e24c08fc5294817023547828a9c20b93023612986541c8d116892a84f062c08f83262498510345e18e8141450c8206320381a7) (e10N (e10N (e10N e10Z
 (e10U 0xa26ea2c8a6886ac84020464212b08624c189142958216304c46a0aca418b1062429164a0580d3119438250530412c8250640a81900e08a) e10Z)
 (e10U 0xa2885010cea8c66ea482006426420ea86c502108e0675436280184702c3b2a190841b80e514da084211a1528a6d040308d0996754231083681b4c2a1908423309a6150c80611982924eca62106c8372945631083621a31c4a9084230c918e25480611862aed24862106c236452973108360992a33c98841b02e1159ce4420d80f9051128320a214834038208) e10Z)
 (e10U 0xba032b11aba192a318b1129a088042b1893a03ee81a1d508d805ba40b2c86ea420fc11896458012373488cbaa13180b66425a6150c805f79828ca70e240da81a5843762016c40ccb29c0a103e7059e14d890418182b9051128308a116026046148) (e10N (e10N e10Z
 (e10U 0x3113b0abb31a20aa1908a9a004bc2a1188605119e61148c070288b8150324460c42a0921c04a01604a) e10Z)
 (e10U 0x888a0ae4cca086842c064a42620cf086204b6d0c1738416025b5a24b9a4308295b10ca18c9d5042c48390864ec0a34bc1a8423760159980cc9b1382a0d1605a4d09c18568b82b28642eca13480e94261750396806e114848510b08a8206540c8149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLLLR : E19B.Tree :=
  e10N e10TRRLLLRL (e10U 0x45946845837627575633726240132110076538214025d093b2a4188112d8461d950c4807bc072cb0648204b92496584301225a90cbb2299080f7415a610d484096190d30a846204acc47984521302566134c2a18811033061d50d8840951130e642ca804a48687654321018842cbb2298900c420e15d0d88408d0930cea864204604686754321012422cb3a2989009210e151cd8840940530cae8642047c2686574321021612cb2ba18900b808e550dd8480940332ca8e624047c168654732101700acb2a3989010b04e1d50d88407200fa054106320850e0366) e10TRRLLLRR

set_option maxRecDepth 100000 in
private def e10TRRLLL : E19B.Tree :=
  e10N e10TRRLLLL (e10U 0x681768454563754320716219562473320109643752100d68c4b21b928806b4525d4d8410836a252ea6c20481b5119753261400d0854ba9930820684265d4c859003420d2ea642c081a1056947352100d65434a39928806b291e558c410836944f2ac620481b4a17952361400d0453ca91b082068225e548c59003410cf2a462c081a0857685432100e6383ac31a1080701a1d618c9040380c8af06c84201c0585783624100e02a329c3a1080570e194e1c90402b8690e8ca20640e83287465102307418c3239289805b0aa191c9440c2d8530c8e42a6016c268647215030b612b4213a89805b069a109d440c2d832d084e2a6016c166842715030b60ae4148418e0086425) e10TRRLLLR

set_option maxRecDepth 100000 in
private def e10TRRLLRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1d1850dd89619550c480c8484c01e19508c42de10cf2ca864035d085876435210b0a41b2ca3989058414996520c806a68a30ce86a42163843654837120b88154323a990850808e18d5d08425f0270ca68e4217180e8765432109da03e05504890c320b021264068169) e10Z)
 (e10U 0x7764576633542605415323421210097543162072c834baa19300b77416159d040c9d5a06d0ea82461038c278564321063e41bac21b090409129d4e1908420b070ca70e4821048348743652107d80d43a9b2100b81066190dc9441c602d0ea6c4802c581585764321072609c3ab1a10831902e1d58c90417800f8452122444d02a0460c21e8) (e10N e10Z
 (e10U 0x10150d95194c94c4848d004151a5c84c33c864ae93064039ec31784326510cf406e216044905302b020c541282c08606b) e10Z))
 (e10U 0xeacaceceaa868ce4a46460284628020f0c642a805ea0687643150232f02b3c21882924f80e5d8c9450151a152cea62084a790369547210355048bacc192082a7192164d89041528a90c8e6a420a902c765834120528154c2b10a1824c09a595d08c04c004acaf0840625a0239754613203b20b432a39180a8d0559611cc0852e826f0c86a42096c0e79654321047603e8150430c226061092247) (e10N (e10N e10Z
 (e10U 0xcca8e6eac862a8408266420412f0286a058f845685172430c780b3ca89321862f039e5950c8431d00f8251128444c8290909845203208a) e10Z)
 (e10U 0xc0ce2e660ca86ca82a2046844210e8462ca1395069746315029a082bc29930a0505229e5189440e66112cb06e8421420585748216309a813621504850638094128308260c9) e10Z))
 (e10U 0x3c0ba32a18933b2a1932a28910198083b2a4109817a8499d160480cbd4230e420c8a6592039648325012f2924ba428901978485a610d4840bc990f308a42605e0c26784352012ec24bac10a31817711a59d14c480ba886ae502c8065dc297648325102ec1334a3a898117508da0d254408ba0330c8722a405d0169854710322e609f0130418a82145810a207) (e10N (e10N (e10N e10Z
 (e10U 0x1585cd89500590d491508c4c840259d0d48069120b2c8e6a043385036974352019c242b4a39a810d2220d5a60d040adf0c2cf0a6804379443765834201bca12f012244504a90981a05402c0e9) e10Z)
 (e10U 0x5487365245435127604561320213085763410292780b2a3881c146b80e516041c8e35a0aa8730e421248384632985108ca0e3b19448a84650694dd22440a288328ea704c02ca8158574910625f4099aba0cb012fa0365d4ca018595017444a112320a4244430c2168) e10Z)
 (e10U 0x8526430623565478471264235101085417326067a892a439b100b2b1a1521c8d841b58c88af0402c6ba86245813726067c25324193882b4f125920c05c95b808aa850e6c20dd034453871062638192a040b1b93660a914820dc59b882ba05410c40c90a1868106168) (e10N (e10N e10Z
 (e10U 0x32932321a3012b9218a89180843b2190a863a20e59d0c49431d0878854122414c42c0831a01881a04a) e10Z)
 (e10U 0x744733262754663152304520110796325140b0e453ca9a3081585225e190c494283906eb26c482161054967431520aea22c323929885810b20d9c94502aa0550ec6a84214140d8673541209ca05e41424850c320a420c70062129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLLRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xe6ca8a84a8648e602ca0244c2610a8ec642174838843762510bd21a42a3931885ce0b21589d0c42f68390ce6a82415301a976354102a980ce11484c103340a820a640460c9) e10Z)
 (e10U 0x238ab3b12a9a011a3ab1901b210883cab1a100c552261658d08062a8928ed3046211a0346549831025de18cbb2299084670721d950c842330338452130340a81881500e0c8) (e10N e10Z
 (e10U 0x57065456326514232043110873954210d0e1c611484c103302a8248641440a81602b) e10Z))
 (e10U 0x4eacae306e8c0ca28a8646428c642010eca86420b703887654321050c1a43b2a18902860ca1d950c40943062f0ca68420a182c78653412050c153c329a0812860a6618d508414303930c6a8240a181a98635410250c0ce11484c0d02a06400e147) (e10N (e10N e10Z
 (e10U 0x7643742367156353502041210769543210ca6233b2ca190864f099950e6040b2a833c04c10a414a4260829a05410606a) e10Z)
 (e10U 0x2aa0a9b39b0a1932aa00a11180849c32010acfa5056520c98429c94872a4c0e2945c85348627015a5624a134983a8cd30995cca58502ac8348ca430e615600e62174850399a06e09444c101b20941842a062109) e10Z))
 (e10U 0x22185cc95904d59c5095158c90c8400214dd09840e9a48e6b0482c074d2286574310230690c129a3b081d24321194dc084c1212b0e684c2074cc43785241603a661343aa1881183304a0d51d840e911890ac6e042608895382741603a42932c239900982144d4a1d0580e9064ac90e64026083165438721037a0ce8150429053203400e1e7) (e10N (e10N (e10N e10Z
 (e10U 0x9958d44191188c00d44c90841a49460c130b1132e06842cb83883728614053c2a21c9940a3a861909a484dd90170c033c04a110c1494224829c04a0980aa) e10Z)
 (e10U 0x424546845753143665012031213208756234107a282c33a918a037740da5509c4c256114f0ca68420f54896857312408c641b2c39a09049f1859e14c90424d88aceb086420f4c318643752108440e2a413b0984a606a1d950c841d7032f0ca84620fb8157865421306dc09c3ab121883b203615d8904c2308178850921450d02906804c1e8) e10Z)
 (e10U 0x642750453664130416552032113208743162507b08543aa13188354425e15188c41d1922f0a684c20d70857486325107a8323b24290983880ca1d1588c4193062ce7024a80f10268746235106ae12ac193b0a03db06a1d0994c41ad8339050528418e022854086168) (e10N (e10N e10Z
 (e10U 0x68c06aa2c6c88a4ca84642201845213040cd02a0829904187000a) e10Z)
 (e10U 0x19159dd1d515d94d04840c8c8041a6114c40ada182f068c24a15c883847352610ae422c32ba190857e0a5d0ca19442d9838e6850c2a143c1a732481650a640b42290bb1854403a1d4990c42b681b0ce8a62414080b8657413209a203e05444a112308a4222580c4169) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLLRL : E19B.Tree :=
  e10N e10TRRLLRLL (e10U 0x22b9b3aa1ab933a2aa10a0b101b1098803c192a0830f7a065214c85807b2852d048620a3d5419458326101ec924b142180a8f54860d5085d8050a0d2462c8e0a381059213640751c081aca141b008f425164920c1847a12470ec42a803cc866951237041d642b48a9183a0eb20d0e15c8580790a4692a4e2c03c44a3597210641e021a1ac393080f20d0d1649d840788586af242c083c0255243817601d20b29218c3b00b50390a1cc19444800f8848911310700322c6) e10TRRLLRLR

set_option maxRecDepth 100000 in
private def e10TRRLLRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x119d5091cdd910c145814c4c884219504dc82cc40cd08a26e0566205549837210bb63464160430c4288520a418816069) e10Z)
 (e10U 0x65775637665547162304324301210548031762871034bb0c0192c37445a610d44821b190e692c42a0e5c3238479120585818c2a4811b0c35099158a1c40e18833a0521143408510a2a0860e8) (e10N e10Z
 (e10U 0x151985d94114d908c408c841a15c9040f410530c8e42a079e025947165203cf80ce114248318302b0228641442901c06b) e10Z))
 (e10U 0x88ecc8aa284e6ac46e8ca02664202412c8e64a20af92486573210458690c3909a302aa6415a115c840d67922cb06e48208045475846213054a2932c239081aaf1459608dd004fd898ed064a280ac44a6875214304702333c290a01997115da148410cf6086ac704e802afc2c86473512059a15342b98a102740999d60c50094d84b0cae840627b8238754613203960b3b1a42900a67056190dd4085320270e62ac840a580e87654321030403e814246104b048c1c02c7) (e10N (e10N e10Z
 (e10U 0x2b292bb2198aa31192000918843ca19300e3b1161d90d4843268872a906c40391829875632410c1611c3aa3190864a04e1d08d94430081b8254128414c0ac08c190430680ca) e10Z)
 (e10U 0x154057231643661247432523010794852103a6c50cba1b0128d2e20e19d148c069288b092ac20653284394576132097812bb2942188532071c996104c2980350eca864214b40d856743120a5205e81444610330891222680d0129) e10Z))
 (e10U 0x36265786767413235034452604521106845271033fb04cc2a390819fd445e50d88540f692512684c2a07b48a5798324103c2323ac3190a01b81895e60c8410d00c32b064c2807dc4a6894271033f824bb4990aa01c5119da108414cc5086ea70c42807dc325849721033f818c31c892a01c509a59204814cc50470ea8c20647081397451603238405e05504a0e025042838227) (e10N (e10N (e10N e10Z
 (e10U 0x6546152362545344203321010974360251c0041bb42990a05fb10dd50a184c2ff035a051111428d0222831a03401a06a) e10Z)
 (e10U 0x2abb21aa32132bb181a8a193890084ab918b023ce41655c84c191fca06d0e84a0272688964927315094829421bb29083e00e194e1c49023a864e8d0a4206bd83164382751079a16324392809c2f0a595e0c5009a784acaf026084bdc2384725601363c0cc328b982144f04d91c86140e3981b904830a414c82907010c1c8) e10Z)
 (e10U 0x238a9b3b2ba18aa1232b1990801084b1a390a83b044a190dc8415d5a22d26e84a20ec0a468473201575650ba4308291b9a191d2184094dc98c48f02c0a46e4c54478160253734293b4192a00b5f1319e08d4105af8958250520c60e02504c00e148) (e10N (e10N e10Z
 (e10U 0x159495d5ccc4d188d0489004021650858c33088d0ec86a2418bc43854736210c8c14c3ab2190866c08e1d518c84324027a050512430d022885190428e00aa) e10Z)
 (e10U 0x109d855d18d45d10d484c800c84211d4c8582b120690c6e42a165892687523140b1841b2c3a18905a4185da10c9442b588aa46f02c8167016875632410a1a03e09444a11138098148250320e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLLRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2a2b82a131a11b1b08019210a883c2190328da421a124d88542a70a4eb26c240952851876254301aba0e4b92b2018de106a5d0d9440a630330864e0ca373416937206541bd6076216044502b10a2206580d0109) e10Z)
 (e10U 0x2a33a1b12bb1a9abb20091a1090084aa1398b048144a5591c840e402232ac2064e91f90358764210390450b2490ba9848313210d85d4823e85908ce4a206cf02984672150378412b23c10829bfe08d50c5e18821e038c906ea204ccc196483715025da0aab41b882146b04e15041d8ca1681b8248318414c42c06810c1c8) (e10N e10Z
 (e10U 0xea2a8c6646c8a842642019050921430c0a908a1a0510c21602600c) e10Z))
 (e10U 0x333aab23b29a28b121199218090084321938a8329429e0d18944185928eb0c64820c9464658732140648312bc31188231a185d20d85481940a8cf06a4208c7851653827401626162b1c138a03000a9948e1d0418c0398254124424e02604480e148) (e10N (e10N e10Z
 (e10U 0x7441547252366430321235010659832401c8c323b4c11820e3b1899e04c95032588d0c2e46a818b026874562031cbc09b42993a00e5e036618c0514b1880f8154124428c22a090982450700ea) e10Z)
 (e10U 0x323b2ab121b012109aa9a0918803c29b120851d25261518840ea1923086e4ca034182c8372654019700e43a1b28904e406a514dd840a7403308a6e2c41584168752164309c2076114148918340a820a64046109) e10Z))
 (e10U 0x2b3a932a323392b1ba099928210188833a29c081277826614dc84113b222d2ae642809d4a28942361504e8453ac1b10a01ba149624dc48111b0a32b084c2609bc4a6894271034ba24bb4990aa01f6119da108414cb1886ea70c42809503258497210347c18cb240929826109a595c4810cdc846f0a4c02868b41397542603146005e05484c0e025042838207) (e10N (e10N (e10N e10Z
 (e10U 0x21a32293021b2a101909289881c840b212e1c2858a604150f170c3c048512412a8250621301900e04a) e10Z)
 (e10U 0x2ac8ca2a88e6eac826460064420ea48702c13320a42368107598f01caa141b084cb4524d885e01660a0ab30e86421328e010875642999203e4148488c1290460a2190520c9) e10Z)
 (e10U 0x3b3aaa19ab121bba31009122980884b23992883fc49215d8c8411a42430ae480c26fd1056943752107f84c2c39b090234824561d09804dfa112ad264e820ff44c6538721407d0192a43b1081bb10c521d88540dba04ab0ce24086ef8238472651036e80cc2b0b8121bbe04de18c95005e501bc048314428a82147010c1c8) (e10N (e10N e10Z
 (e10U 0x8cae684246ce8464ca286a0218252130414d02a0849901a00e00a) e10Z)
 (e10U 0x466275464184536152130202310796531420b78433cab19208506215da1094c42c3098ed086a4216384975863241097c22baa41b0905bc0a9d920d4806830530eac486216d80e87465321098006e09504850c310b020668068129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLLRR : E19B.Tree :=
  e10N e10TRRLLRRL (e10U 0x10d181cd51c49d959509d50c5880804c4214d1d88409f2310ca6e04824c51286537021426288c2129bb080aa432151c980c48a2150a8e4c02645109864250731176834321283898bb41560dd098409f148d0ae640824c4a268573201426250a411ab3880aa231a1149c0c45d914d08a4e0262ec89584270631228432c2138309914215da150c840a3898eb0c682405184a75863410228c24abc1b0a101461195e0d85008a308aca90e42605203265487210329018ba9c20b10122099d4e1058089104aae690c2404881a5734861022440cc3932a1880fc03a1c9950c047e01bc04510a406b01a03a6) e10TRRLLRRR

set_option maxRecDepth 100000 in
private def e10TRRLLR : E19B.Tree :=
  e10N e10TRRLLRL (e10U 0x749724734054537815864260612513320108756324101170343ab1920088b8161d950c8403c4072eca6842022d0a97653420111684cbab2118807840de18d5084041931306ca482020c9487654321009a4943b2a190084d245e59490c4045118f0ca684201dc8a7865342010ee44cc2b1920807721a6158c90043b90b0eca864201208375864321011c3842bb2190808d18a15d90c804468c32ce8a4620228548674531200ee29433a2988107714659d4c90404288d2cea64802214458675432100ec21c323a990808a0e2591d44c803b8652c8ea26041dc3186573421010a15432b9a1008850a6595d08c403b0470eca864202001c8765432100d80d43b2a190086c0665d5908c403602d2eac846021b01587654321008a09c3b29218807e03a1d9490c043f01b0eca684201ac0b9756324100d603e2150490e0248525) e10TRRLLRR

set_option maxRecDepth 100000 in
private def e10TRRLL : E19B.Tree :=
  e10N e10TRRLLL (e10U 0x36767435346787165405320427865113221008754621300690943aa310818348461d950c84017c072c8e6a4200c928964732510064924bab2109802d48a5d590840c16a430ea86c4200c50a87543620106284c3aa1930803141a1d50c980418a0b0eca86420091036974352100646434ba19288032311e595084c016984f2ca842060b4c1784536210062453c229b100831225e114c98401890cf08a64c020c48578564321004841c3b2a190802b1c1521c98c40170d0a90e46c200b8648765421300363143b2a108181b18615cd90840180b10ae6c48200c0548764521300462943b22908182314619d094c40130950ce84a6020984986742351004c23433a11a808261161d950c8400c886b06ec84200c0385837624100601a3c23290980230c9e1194840c11862d08e4a6200982a68472530104c14b42391a88026099a11c8d4041304af0ac86420064238743652100580d43a1b290082c0661d0d894401602d0e86c4a020b01587546321004409c3aa1318802502e1d508d8401280fa054106320664) e10TRRLLR

set_option maxRecDepth 100000 in
private def e10TRRLRLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xaa9c1aa33a31b120a9a010108844aa130985c6229e550d840abd11312ca602855c883659832410b8e3232cc218095c3185da0d0540adc08b0c6e82a0550825864375201afc0cc3a99320857803a1d8c95006b101b2aec862415000b875461320a2e03e03504910a308a125068064189) e10Z)
 (e10U 0x47367260563545263417324110207843621508204944a2b18813f824615d8d0841a38d10aec64820f7c64857632140828314ab3a0811bb418615c498d01a18950ec86a402cd44987632451067a22c28b931a03f50aa58dd144099a8530e6c48a20f0c258523761407fe0d43a1b2900bf40661d0d89441fc82b845412840ce0260819181e8) (e10N e10Z
 (e10U 0x12aabb01a320b229899010870121461062c088a14681484480e00b) e10Z))
 (e10U 0x2b8a94219bb228293b29218b2118808341a8b90229b825e19500c48c9406d2a8e4260a54924587326015343232cc118a024c1895a610480cc38c28d246ae02a504c67943510252024bac120b1828d119da114c480b3886ca92e4260970325648713023c418bb24192882990999d60d04811d046ce870a402a4c1986547230151809e4160428a82145410a207) (e10N (e10N e10Z
 (e10U 0x2b20a3b3b1992a198212809084928bb18263a44495261804f0f0638252130412e0250510a40e00e04a) e10Z)
 (e10U 0x1233a829b210ab2a098982191084c229b0814fd60619cd1448269206f0684ca03344854597360129f830b9c123280cd411594e1d08066c062c86e50a213e00e8765432109ce03e814844904a508a190510a4109) e10Z))
 (e10U 0x7084865736543142153626275043211008765432101bb0343b2a19008dd8161d950c84060c072e8a6c4205750a9745362012ba84cbb2a190813e40de5518c840ae924f2a8c64025749179563421027c41cbc3192081571921d950c8406e0c50eca86402370615874362102bc263439a290814a129a1cd14804a50932eca864204e44697654320127222c3b2299080c010e151d8c840af0690c6ea84205283286375420129418bcab1a108139099e558d08049c84af08c6a420300238754632102880b43aa319009440561d518c8409e826f08a6c4205100e78453620128806bc229b10813d02e1d950c8406500f905810c308a81503e6) (e10N (e10N (e10N e10Z
 (e10U 0x756800631753413652054232410786543210bcc433c32a189059f20dda114c842f308ced08a624167c43754863210bcc133aa43189059f08dd15a0c842f302ce8ad0624167c13865437210bec05e05484c106340a820a64070129) e10Z)
 (e10U 0x8840ca8ca4206acac2688206464210e86ca421208988743625019044a4b21b9028c8224a590dc0856411230a420e86d2088985210476390443423b1a9084821a211d8c9406410c928ce640a32086294673021590430c1280ba1b482126094051d8e4108d240a2c86f20829920514673904134810ab21bc820664085519ce4102d504a10540ae026086206208) (e10N e10Z
 (e10U 0xc68acc6a4a82648264021c049112424a2260851c04c10c2885200c) e10Z))
 (e10U 0xc68c84a8c8caeac684a6424060220f0c64a280db60a9583721046d688c4a993200b37231965c8d005928c8b12e64280cd8626748523106c81a23c4b1009b550c615c990c41870398254128380941242480e108) (e10N (e10N e10Z
 (e10U 0x323ab299931a20b1a010902884a9923b0866843161249804f2e9438150930412e02604c0a81500e04a) e10Z)
 (e10U 0x2a83a3aab22b1b0c122190918084b2193a884ed43254dc980528e21326c840e2b5fd05698532140aea612cc31908257a305d524858c2be84caec6308415600e3468175029c606e054249110b20b01502a026109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLRLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x3ab22032ba028bb11a809a10990439923028dd842a4c9d41906c5a0cf0ac628057ac85475826130bd41568141461063209099032026089) e10Z)
 (e10U 0xc8eaec80e68c24a6ce8a66a440220e8a4270c116e065462130878b501aa1c33810c590e124da01c4a1706906922ea411442c6539180245f2149a284bc09447070d9c60254a1a82d8454128308911222508a108) (e10N e10Z
 (e10U 0x190d5d1d9508c108454c08421924c9c074004b0a872c403a1419564329710cea06e09484c105302a42605410c2a08606b) e10Z))
 (e10U 0xc820d048cc6ea88ea66ea20460442210eca8642089e0686754321040102b42b9a09020080e5d16084c164a252ac8e62048411197563412054a81bcaa141882c92316518dc04908112f2ca86420a94856598341025b430abcb218902ce10dd5a4d08416704aa906ce420b441c4538761205a20d43b2a1908220065619d0c4815a02ced0a86420728155867431204f409c2bb1a1082b403a15d8d08413d01aceb0682407280b87654321040c03f0124460a2250681442c7) (e10N (e10N e10Z
 (e10U 0x19944d099590d480d1488044c19e10854c31e08d2d0482a0796445679513042c0621cc2398a8160b096255188c070e00f9050928414e022884944488d00aa) e10Z)
 (e10U 0xeae4cae6c6aa868c40684240220f0ca6482155086985623401aa842c3b2a19084ba20d964d1c482a68950cea864214e443853974102a9a18cb2b9a100d3908e5591cc8069802b0a8c6e4214c00e8576432109e003f0122451092a09221270130149) e10Z))
 (e10U 0x654568685145735427342236321100097453621043a854ba29b100a1d425e5518c8410e924f2a8c6402874919786324103d2324c3b219081aa18a61d90c804d50c2f3064c8208504c68734521040c253439a2900a061265ce1890410a0690c6ea84208183286375420140c18e4160430c22a05400e1a7) (e10N (e10N (e10N e10Z
 (e10U 0x19d158cd91950c54d0080488415e50984c308094f308a206582c43754962310c1e1a4b240a9816080961d950c8430700fc04a111418a2250889c0491120aa) e10Z)
 (e10U 0x7853127401456236564325431210087654321094441c33a299084a210e1d950c842448710a8ec46212b4348765431207b8194b3aa18813dc0c6151c98c42518590eca68240d1c2a96753410268e14c3b2a190845208e1149d8c42518390ce6a8240d1c1a97635410268e0cc33a2990845204e1d90d48423d817845213040cd02a0829901e8) e10Z)
 (e10U 0x17606554753463634025130421120867542310719033ac32189031380e59214c409eaa432cea86240ebd034975821307a8492cbb218902f620d9e50a0c41e8098cb268e204e08494365971206d20d3c329a1083c7039a1d50c841b20178458118308a81503102a168) (e10N (e10N e10Z
 (e10U 0xf30cca68c44a68246800624212eca648219bc26786532410cca12c3b2a190866708de58d50843378350ec6a842199419786452310cce09cb421298866702da6090d4433380f8251121460c12a0941c04a09810a) e10Z)
 (e10U 0x318a40323aa8baa101a89231188429ba1300dac4920d4905d8298a0cb068ec4036b098385427160a62451a310c3a854903958c861c127101ac24a6e1092cc0b16235078496603f01214510a2908898850864109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLRLL : E19B.Tree :=
  e10N e10TRRLRLLL (e10U 0x4a8d248cb06c8eca684e684c2a4600220870ac42e035e4276845321016120a2b1c13880d7851d15a0c480584228ea62d0402c20543175628016101cc1b290b80d760a61950c840583032cb064e2035d2495486312016090cab89b4100b041644d5d8a0058206d2870e42035c9859768132016048aca18c3100b0224651d49a0058106a9306e42035c6847986132016030ba489c3100b0124d255c9a0058086a632904c02c02917594286016012b89a4c1300b0064d5d24a1805802b84540a81881901c306) e10TRRLRLLR

set_option maxRecDepth 100000 in
private def e10TRRLRLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1d90d159d9558d0c049450808c4190e1d4842e9070ce906a2417402a647385210ba00e611484c103340a819012826069) e10Z)
 (e10U 0x1105c9a4d591518d4e1c48c84008421d9508c420fa0d0eac84620e550585647321072281bc2b2190841f229e1950c841ca912b08ce4620e44836598432108483132cc21900c18185d6118c841f9086ae90c4620fc8237463952108460e3ab2419084120655d1a08c420902b0eca864210880e8765432107d206c2ba3190839402d611d88c41ca00fc048914424a426068148228) (e10N e10Z
 (e10U 0x151981511484d8d054c808421d590840f3e8630cae42807a0025956274103d000ce034848914310b0228609442901c06b) e10Z))
 (e10U 0x100501520e19d85c60cd59c90c944802194c9c50163414d0a46e208b1a098763210544fd01cb29b92082c64526149cc051632232ec624a089f90569573240158c5244ab91820ac6289e584c95013f10d0cae86420a44266857432012ec12cc2b9a01097608e1951cc840bb02cd0a8e6402a44158953740122ec09cb2a1b890176039a54d1c408bb01b30a86e042a440b76921054348e03e4148488c428460870267) (e10N (e10N e10Z
 (e10U 0xcaceaa86c86ca848024462200d2862e4a18948a784632051c8841c2bca188164918608d1d854325835c048514428a4244889885801a08a) e10Z)
 (e10U 0x645542642546433516302103210723584160a450921c10a83b4df80e4c9521842912193064a2e0d37d05694271503a4203e4142490c828460868150320a9) e10Z))
 (e10U 0x1d01d159c519480c958558cc88050c425590dc840e6a152ac86e40273509785463210344493c2a319009a2245e150d8840ee914f0a86c402774898745326103b64343a2993009db215921d4c840ed0e10aec86420760628576432013b030bac1b2108170149d60d90804b80a30ae864c20750468574326013a822ba9c312081810c9d4e189004c0862ea906c42072c2a75483620139614e215049101b8092038267) (e10N (e10N (e10N e10Z
 (e10U 0x785065571652234460024332110768542310b8e234b4229180dc7115e5950c842d2886ceb0682415342a965843201b8214c3ab2190853608dd9520c842e08352ea70820553419975463201a6c09c3b2a19085b303a5d914c806d981af2ca864217880b874652310b7c03e11414a112302b0228641601a9) e10Z)
 (e10U 0x1d19d58d45d5895ccd0980c490840261909440e4f9132ec864a032808576845213093e29433a11a884a011a10dd94841a50710e8ca24611783294765210366418c3a3128983320aa51d85480e2f0530e8c64a210042694762350180212c3b2a190839808e1d0994c423183528e4ac60318c198764532106a809cb3a1a900b5402e1d890d441f280f9050524428c8282861c0228) e10Z)
 (e10U 0xec4caeb064c868ce6a84228a46200cf0a48260e520a84673520164704cc3aa109839444a591d4c80591a2312ca48620e508c69873502164644bb4aa1188394151225d4c085918a38252130340a41841c00e108) (e10N (e10N e10Z
 (e10U 0xe84a6c6c4a8286aa8406422012eca8642193c43875634210c6611b2a1c39086350661d518c84335827905810a414c829083150428e008a) e10Z)
 (e10U 0x19189459148d4d8514c1048c48025588c5d02b6a0d24c682e0b3b105587421603a6642b1ca3a900da31615a509c4c2d1094b0682ec412cc0e5384176029ec06e11414830a38098150320260e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLRLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1594499c5d98950d4110084c84c259d4c90066da0b2e64ca083759036957324019b642bc91b2820dd620dda514c482ee886ce92a624177423765483210be60ae416041303310a8160320340e9) e10Z)
 (e10U 0x6c28ec092a3086e6c4aa44a86220090ea64c2115a064875326018ad02cc2b9930845641a615cc98062b20af2a86c420fc48a7954362017e244b2cc12188467039966090c063381b88541243809412832026108) (e10N e10Z
 (e10U 0x3755264561453212640130685701432cea12e054448918302a82507010c2183802b) e10Z))
 (e10U 0x31842babb321218b111aa12298088433a18a813198151e184814d8c40728ca4e026c4d0995781204360c81b4a4299083172c1a5d14480d7f922ed264a820c584c73856410262a0cc33aa09182f504e1d9490c418a01b90511283808a10c30854148) (e10N (e10N e10Z
 (e10U 0xd9c14dc8914c91918548c4401e5214c40b209430e84a60c38c483639417250ca02549bb29020e0e10e0c95d850320835a05211440cc4244889883801a0aa) e10Z)
 (e10U 0xa4eac26aca9046426a0284680208c4ea3061512064687521309cf01c931c2a00d6144661d5084c277a06d28b0462155491659843210ace30e4160430c2290510a41a01a0c9) e10Z))
 (e10U 0x19d615d50d8c849d5958d009090c04421d950c084b24072ca5062089351196253810449a84b4c1a90a024d309a4e09450126944cb064e82095c4c6584371204a8252b39a408125412619d50c4811e086ca70e482095c346548731204a8192b1bc20812540c6195cd04811e046d086ea2048f01368345710247805f0128450b020c4c10a1e7) (e10N (e10N (e10N e10Z
 (e10U 0x1c4d41599510d18d0d48088441961d0c843108c3c04a11440ca2260641440a81602a) e10Z)
 (e10U 0x7026647562463323555214311008753216409768334ba128984c0229e514d840a5f912ad26e48212f85456782431096c076414848502b808c148340260a9) e10Z)
 (e10U 0x2bb212bb2ba8b1230219289a019083c3219028bf4a0a5a10c9405fa288c8730a420ed4384639825016ca1a39b4c1028b650c8dda600855da862ceb248206ce4296439028716801333a94a081bc0065d94a450c1f982d884c106340851a042886148) (e10N (e10N e10Z
 (e10U 0x33b2023b129ba289a920811883c2b190a060220e090dd8543350358251121460a4244889c04a01a04a) e10Z)
 (e10U 0x875047265376642235034123110874326510b0e4643aa1b0904bd2265d4d058825e90b086e42ca16f026943276150b780d4a390b2985b903a1d950c842c801b0ec84a2613940b9762415309ca03e054848914340a422861062129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLRLR : E19B.Tree :=
  e10N e10TRRLRLRL (e10U 0x15a159cdd9510dc490dd50805894c84401d961084c09fc44ecb0842064fe2196843251027ca234a1ba90813d261a552048c09a124d2a9024064d09179432651014e4644a2930188f822a25149804c7c112f2a862c402e48679543160217242bac1932080ef131da50d44805b894ed286a2042dc49769541320236233b4aa098111b115d92494c405f0590c924a0623d02a8649250131e814bb2ca0990110099d96504c088804ae8a70c24043c1a74538610221e0cc3aa1b1080e603a1d50d88047301b845810a340818e0326) e10TRRLRLRR

set_option maxRecDepth 100000 in
private def e10TRRLRL : E19B.Tree :=
  e10N e10TRRLRLL (e10U 0x1b38a1aa33aa311a1c331243a99288100883b2a41890081849d9520c40840c22a8ec702402060a54763810210304c3b2a190804b81a1d950c80425c0b0eca864200ea03965832410100924b2c2189007e48a59610c4083f24328ea702401d50a9475381020ea84cbb22990806041a5d914c8043020b2eca864200e5036985324101006234c2a189007e309a6150c4083f18292ae702401d48a4957381020ea44bca329908060219e5194c8043010af2ac864200e4837594831200ea293aca41881075145925cd48403008cc92e6a4021804565973421007221aba4c18900750c95d260c4083a8628cf26a420180264679352010c012ab3c9a10803908e1d524c84028826a90e724201440b87654321007003e815032034038485) e10TRRLRLR

set_option maxRecDepth 100000 in
private def e10TRRLRRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1d9158990c40d5891444d088c0421a50944c2c20952cea684215dc49764952130b0819432ba19085770c61d950c842c30392e86ca2416581a876543210b2a0cc3b1a8a1054f05a1d9508c428f02b2e6c2a84153c0e975624310a3c06e05444a112320a225070106169) e10Z)
 (e10U 0xee4cac8ae2a86c426248a864026012eca64820f610686754312061681b4ba9a100c14225e1950c481da106cf2a64820d2c4676854312068c21b22c3990840f0e15921c84c1c6864ed06a8420f401c76845320178c0cb43a2918836c059e1950c841928278850930414d02906804a188) (e10N e10Z
 (e10U 0x1d591d985148cd140480c84195208dc433d04ac6850e2a19e41a645398201cf00ce05444c10a302a82505810c2608606b) e10Z))
 (e10U 0x119d1c150d18c8195c98944d080d4442194c9c50157c14d0a46e208abe098763210544db01cb29b92082af4526149cc05157a232ec624a089b50569573240155e5244ab91820aaf289e584c95013690d0ace42860a2c2668574320137e12cc2b9a0109bf08e1951cc840df82cb0c4e2806a2c1589537401237e09cb2a1b8901bf039a54d1c408df81b30c42e086a2c0b76954321045803f0122460a125060930267) (e10N (e10N e10Z
 (e10U 0x6476407267154532354031210568327140c7e253b4a19028e1910d94e1c90431f868ce9246a0386425764281530c340b33920c1a861a03a1d950c8431580f8150930430a2250889a0511120ea) e10Z)
 (e10U 0xaae84aca268ca6864c08426420128ce42a61455065967214309ea433aca13098500129d650d840a6d892ce926a20545029765814320a14076116044502b40a8130320260c9) e10Z))
 (e10U 0x2b3ab3aa1b9a33b2911a229090188083410a9ba0197819e118940c4c74072a86ec4205e5189653821402e0893cc1a8902196305e52084c14c0942cb064e8206684c75842610333224b3c9a0a9019011a19d504c08bf886ac90e62406243265478120330c18b39c8a29017d09a195c500c8b3846ec850a6025b0196853724012c209f0128450b020a4a114207) (e10N (e10N (e10N e10Z
 (e10U 0x8c828ed08acea80642a24664200f2ca4286146886849526130b6a253aca13081db1125d16588c42da8690a92c40276c4318753642109ac0e4b9aa30904d606a1d0d9440aab0332ae6c28417b016853716240bd8075112844502b20a2250819c0149) e10Z)
 (e10U 0x30c213832a9099221bb29a9218880342b98a1048c81a1d950c48195c0730ac846212450697654312060e81bcaa1b0903f022a250d5840a38912f2ac862411048386394520192414c3b29a10846503a1d950c8423201790521243808c1483102a148) e10Z)
 (e10U 0x150d1d50ddd5590c5889018088c441591e04c81bbc250eac86420d4a039468713026ee90caba31900b5240d6610c9c41a5188d286a5002c748574953281063a2329b4a4100b510a5d8d260841a88350c684ea20d9c0e9362475016ce06c3b2a190830302e151d88c417300f8251130320a4144288681a8) (e10N (e10N e10Z
 (e10U 0xaaa8ce48ccae8622864406200ed0a486219b046769543201c8a22bb24c1018e630ca194dd08433402d8152130418e024888950418b008a) e10Z)
 (e10U 0x554707535656341634342120120954731620b20834bb298a01561415e58c945025d914d2e4806a362c86658374210b1c2c611504850a320b0182160260a9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLRRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x8eac80cca646ec28a660a4824212c84620eb775035843276109b646309a143a84eb03984d4a1c12ea81a4ec26a1097780b162380574ba803f01214510a29092182490620c9) e10Z)
 (e10U 0xaceac684a6ea82cc6a084864042212c847020b1b5096942831508da49329cb92083630d18d66085022c8646ad304028d74315639274016c61629b494020b5d0a8d964a04122c85388511303408310a2c086108) (e10N e10Z
 (e10U 0xe0ca88c44ca2a48664202612c6f0a205a2019876543210cee09e114148918302b0228681502504a04b) e10Z))
 (e10U 0x30e6f0e2ca488ca4a6c62840a8642010eca86420b1e0687654320158f02c3b2a190821e80e59d50c84163a0d2cea86402b1d0596754321043c81b4c2a19082c7219a6150c8056390ad30a864208788378954321058e233c4aa1900ac7115e2550c8410f086ecb286420b7c2a7659432015be14bb2ca190828708e19524c8416f8350ca926402b7c1986549321050e09c3b2a19082dd03a1d950c8056e81b0eca86420b540b87654321050c03e11484c0d02a0640682c7) (e10N (e10N e10Z
 (e10U 0x322aa1c23b31928aa1190088033cc1a08164e185a6108414f0c0872c9024a0786025783261450c980b43918b2a064c039e194850c30000f8150924460c0a88941a0510320ca) e10Z)
 (e10U 0x130a3b022ba9a3020900a9991084bb192a00d574164c9d9410686206d26a902414c88a79465312098c41b24c1a881537185d2158c4825a086ecb06840331825765483210aac0ae815041303320941882c064109) e10Z))
 (e10U 0x708375746543263756021524234011086723154044f0342b121b809fb815e1950c840d14072ce64a28089d0a9564273013f684cc32291881a240de590d48410791312c684a2083c85649853210452383acb1a1009fe186164d89004ff0a2f28ca4260898328746532013c218cbb29920822509a5d94c9040fc04af0ca864206842387635421044a0d43b1aa1081f8066619148c40d0826cf086a42078c0b9783425103c603e8148450d0228610982a7) (e10N (e10N (e10N e10Z
 (e10U 0x2aa3a9b2b0a029a02190991082a414b009e1d144d861c14930e0638858112412d02904a0c40d00e04a) e10Z)
 (e10U 0x8526717556443065701420132321078654321081c434c2b1a100c0e215e5950c0860b906ed086a4210604c96853410295424cb3aa1900c9f11659214c8060c068ecb0862412a83286573421093e1343a1b290841d0721d8d50482090352e6c8a205048198764532109100b4ba329900bd50561d950c086068270ec86a420f540e97463520191006cbab1a00940d02e1d950c8420980f8252121450c42a0909c0268) e10Z)
 (e10U 0x4d06a6e8ea2a86a4cc490286040212cea64820f7d069675324017be82bcab1a1083d4229e558d0805ea112ed2a68420d304a76953420169824baa4b190838d0c9d5258c805c68630eca86420e881a8765432017440cb43aa11883e1059a1d508c05f082b8452130406d02a062058188) (e10N (e10N e10Z
 (e10U 0x6546153764532033452041210968514032cd021bb2c209816680961d950c8430d80fc048914422a8244849c04a11406a) e10Z)
 (e10U 0x6516736424564512034312231009746325019fa42bc32290985ae20dd21498c42d50992d086a2053f849847360521b1e22c2b3a10985ad08e1891d4c42980390eac684213cc0d876543120a6205e11484c10338092222540a4129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLRRL : E19B.Tree :=
  e10N e10TRRLRRLL (e10U 0x8810ea8e0ac4c2ea6c2ca4668846420210cae864204112886574231020892432ba081910448a195d0408c822430eca862403dd0a8765431021ee84c3b2a09900f741a1d9504c087ba0ad0ea86420410c868754231020862343aa0819104309a1d50408c82182f0ac862403dc8a7856431021ee44bc2b209900f7219e15904c087b90acb0e862403dc4a6587431021ee24b2c3a09900f7119961d04c087b88aacf0862403dc2a5678431021ee14ab3c209900f709959e104c087b84aeca9062404141a76548310220a0cbb2a40990105059d95204c088282ba054106406c80e0386) e10TRRLRRLR

set_option maxRecDepth 100000 in
private def e10TRRLRRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x101c885518c1914c558c08504c825d94d0482f22152ce6a820579109654872310bc41a6096044508b20b01502c00e069) e10Z)
 (e10U 0x7513055234352764626512431401086417032588308cb2389829441489e50c99442241186e92c40a311c3287469021588e189ab40923843509a55861081e1a833a05410532082906340a80e8) (e10N e10Z
 (e10U 0x2a0ba18329921a30b1281086114848512308a8244641420c80e00b) e10Z))
 (e10U 0xccaecae48a84c28c066e426a8642200d086ea420b00988753612404fe49342a38981298245e0d4985014e114f06842ca079c8687563214032641b243992882c019215d8c85013f8c4cb0e86204a60617382461503ce2539c128b2029c11a15cd84900c9887086ec42a0874326548732014fc18ba1418b2826809a191cc854127046e4870c2a09a01a84637125049c09e05604510a340a801a247) (e10N (e10N e10Z
 (e10U 0x6556450326365323024241110876423150c6041cb39209a860d10e151d884c3280658854122414c42c0831a01482a06a) e10Z)
 (e10U 0x23382932b2099ba192a990a10084b2a39900d414460d9c94106a0206b0ce862414f083659832410a7e3232449a8094bd185da0d094069108ace5068a034f8258764532109c603e096046104b40a412829054109) e10Z))
 (e10U 0x33ab2baa329a30b189101a9209218083c1920b281e681a1d50c8184d24072c8ae6204831116947352104085434ac210819ff285960dd0841048b0cf26a42808185256947120338028cb41928a018c129e24c85500e088d2cea64082628439647251303ee1534a418a901f509a1d59084c0cc046d064ea2806bc1a78546213035c09e1160460c12c04a01a207) (e10N (e10N (e10N e10Z
 (e10U 0xa280ae6e2ace6c66284804420ad26902418184a763984102c0c18cb29c2100dfc055d8d520842fe01dc048914424a8248849c04c10608a) e10Z)
 (e10U 0x661064765843503236154301242108675324107fe82c32b918a03ff40d650dd884253930d0ea86420cc89168573412066444b2c3a19084a81859e14c490240886ceb0268412042562538741094c0e311abc0a04a606a15d90c84229832ed0a84620cfc1586574213078809c33a921883c4035d960904c19f817c04911840ca8250621441e8) e10Z)
 (e10U 0x119c9cdd58d150d9d088554c8400421d90c9405dcc0b2ce864a02d110569854320176860c2ca1b100ba612594e5d0841dc070ca9304620e883496437512076c0d4ba1b2900bb50665d4d89005af02b8452130340a811823046128) (e10N (e10N e10Z
 (e10U 0x39aa10b2a31a328a0818109904ba1b290864324611d8d4843218c38450928444d0288891901c00e04a) e10Z)
 (e10U 0x145959c851d4990d1410084c84c259cc91442cca0d2cea4680340105693724510b324334ab91a00d002159650e0806d1892ac927040368c296754932109840ae416041901b10a8160320340e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLRRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x17675462543754233456301210543987210be81c611484c0d02a06404c0a816029) e10Z)
 (e10U 0xab9bb28231b293923298819108a043b2a11883ed81a15d90c48174c072c8a6e2411590a97345620175c84cbb2a189043740da6114c40a4418312ac8624110c835463971208be0d3c2b1a10847003a195d0c842198179052124308a81503102a148) (e10N e10Z
 (e10U 0x332a928a2901a2018990831a92448868e039d4c9260074701b8850921450c0a90921444c0c22a02604c) e10Z))
 (e10U 0x3867475543674232562145201310097532460166882b429b90a034b249e5518c805a3122c90e6a420d1c68658732410698322b1c0b9203450aa1d18d48059b052f08c46a20cf82575428613067e0d4321ba900b0d066190dc9441a202b845811840cd02a046086168) (e10N (e10N e10Z
 (e10U 0x33a1a29a333a811a28918090843b299020e6210d5d2588c071a8690e72a428198c32863712540c44134ba130a9862505a1d94850c32000f8850522450c22c0851a0508320ca) e10Z)
 (e10U 0x14411c4d949148d14d990488c04258dc940528da1326e840c2b5b505796421530aae4324bb10a81cf9215da50944c2b50948d2e4a2074bc49657821430a32136056044306320b01502a0260e9) e10Z))
 (e10U 0x840627157346476226505341321013086743152048d0343b289a011b5815e195080c527c072ce86a240a0d0a9764510324ec81c4a9b120828125225d0c54812690cad30462089f0619467523104f41a33a4298812650c655d904c80d684d0eac286049042568573401246c11c2b9b21082700725d9148c051b02b0ce86a4209780e96754321046a03e2160450d0288448a4227) (e10N (e10N (e10N e10Z
 (e10U 0x32221aa931ab2011a891080983ac11b200e0f13259d0854c30908d2c506e8218d02c685731402c2412c3aa31810e1904e5d5098c071880f9050920c30e022885144448e00ca) e10Z)
 (e10U 0x5466456543546652133200132107523841609c309211c0a83b4da80e54c9218427021926e4c300b37d055920847319bc03e4144488c12a04a0c2150320a9) e10Z)
 (e10U 0x31ac2933211ba2a9bb0211018a08842b990b024034165d904814de7206f0a482c06f38857483652108162c429bb21084060e194e1c8502000650a8ec4206c9031743826510702163aa413009b380a5d1a08540dd384aead024086c6c238642751036fa0cc3a9b1020bfe04e1948dd005ba81b8454120c28c82c04508c1c8) (e10N (e10N e10Z
 (e10U 0x3b3c2233a9ab0812a09819108433aa190864e0719d60904c3270352af08420793819586731420c9c0b4c2b1098264e055a1e5040cb27026eb0c246819380e968713402c9c06abc48a011e4e02da614408d32700f8250524460c828294188508c414a) e10Z)
 (e10U 0x1914914dd18490414d9448cc84022548d9042991190e86ac0253f4899865304129f442cac231081dc314619d4c410ab9886ea90c20476d031845736102a3014cbb2a19084f803a51d8d4806a281b0e86ca0435b40b875641230ace03e03604450c340a4228490c8169) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRLRRR : E19B.Tree :=
  e10N e10TRRLRRRL (e10U 0xa8acf08aec2264acca70428e0644682010a86ec2404fd1884537162027e8a43b192a08101432190c9c54065a150c6a4e208451098463217501968341b290b821144160c99441d07ba06b08e64c204b4a458473216024e512429b930814d25161cc859009d10cd0e842a0648c8568245107324441aa439b10812d1a1521cc4980938c48b06ec420534585783261402742533c2128819231258a11405cc91086a8704ec203202c5438271601fa1529a410bb00fd098d50a1d8409e03890e42ca603480e68731540218c06a18b428390fc02d04da015c87e00f9051122424e0062386) e10TRRLRRRR

set_option maxRecDepth 100000 in
private def e10TRRLRR : E19B.Tree :=
  e10N e10TRRLRRL (e10U 0x2b202b3a023ab21329aa41399099900884b2c192080ad4925960c8104562452cb0640282b121946527031156854a32938098ab4265d9508c404ba0d2eca8460225d0569853241015a6234c2990208ac309a614c80505618292ac4e0622ac8a49562701315644bcab21188097219e55908c044b90acb28e40622ac5265947201315628b2cb92188097119965c90c044b88aac92e40622ac3256497201315618ab3c9218809709959e490c044b84ba054101b20340382c6) e10TRRLRRR

set_option maxRecDepth 100000 in
private def e10TRRLR : E19B.Tree :=
  e10N e10TRRLRL (e10U 0x8cf0ad0ae8a4864a6e68c8642d250202200870ac42e01324276845210308f20a2b1c138804c851d15a0804c23c22508c62ea012e0658743160207702aa1c3883103b80e60d9485c02630530ca8420611d81965832710098924aa431009847486520d85d4025a0d2f0682c040ed0593478106207681b4a1c390804c26165da0084c23922924c6e2a012c8a795436102076449cac380b103b20d5260dc840260d08f30c042611c618293671500962542c9a308103b125165e005881d8868c724ea2012c2c743956012076149c3ca830903b0960d8a5d44025839068b2c0240ec194785906120760ac3b2a190804a03a1d950c8401b81b0a8ec62400dc0b49876132006e03e11502a062064445) e10TRRLRR

set_option maxRecDepth 100000 in
private def e10TRRL : E19B.Tree :=
  e10N e10TRRLL (e10U 0x6c8ea4a8e6cea28268d0e0eaca08246640420c64210ae80760a63210854703b04b19082c3a01d8198c841611c0ec0b30ae86420075a098547321003ac84ac3a190801d5825611cc8400eaa0b2906e420070a8594832710038522ca41883901c2896520c409c0e142b2870e420070985943827100384a2ca1c083901c249650e0409c0e122ce42129060708a67210943803844b390824c181c2199c84124e00e10aa9306e42007068549832710038322a4c1883901c1895260c409c0e0c2a9270e420070585493827100382a2a49c083901c149524e0409c0e0a2c4e2129060704a62710943803824b138824c181c11989c4124e00e08ac20e529060702a61072943803814b083924c181c099841c924e00e04ac204f29060701a6102794380380cb0813a4c181c0598409d24e00e02b6046086206504) e10TRRLR

set_option maxRecDepth 100000 in
private def e10TRRRLLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x18d609190dd94098d090c54480421d950c806c920b2e8ca604342503786453201b2442bca2b1810d0920dda150c086e2886caf08460342425567482301a120ae215048904b10b01a01901c0e9) e10Z)
 (e10U 0xac8ea2c84a8ec6826c64a624400212e8d04260fc11296548310264688bcb2141883f0231a514e004991912cb306820504c615483672108040e229c3b09040206a1d950c841a6833c049118288941a05100e108) (e10N e10Z
 (e10U 0xd00a82eaa8c2284660424612ce9064039d819786543210ce809e094149118310a8242701282285404b) e10Z))
 (e10U 0xaceec2ae8cec24aca684a0640264820b2870c420a389868439125051a493ca9c010a253245a5149c04d46112d2a682e045988554983261051c323244990a828d189d660c8051298c2cb286e2045984964925071351822b21cc10a828b0c995260840cc4062c8124b026928256042985134940cd8114428d02a08181c1c7) (e10N (e10N e10Z
 (e10U 0x1d19099894d14980d5048044c25e108d4431208ccf24a680389045753962410c701a432391a80e370965949cd0430402da050914422c8244861c0418b00aa) e10Z)
 (e10U 0xce28ea264ccac86a06a624048212cae624813d1223957206149dc429ac21380b4f1124d9209c14670054d0a24e8613bc0e6215874039e406e815043101b108a184320620c9) e10Z))
 (e10U 0x23c31b22811932a0a2ab99200b398108843b192a0810543214d09c580a32150a648e20c5190983542176028c8341a920b831464160c9d8415082a0690ae64c20530a447385102629850a429b930094c2511cd604188a612470a842ec048c86385241706246429c12a083b0d520d161cd8840a60d086f0a024c530614583762012982c21bac00b114c148d6109c580918946b048e20c48c493285401761aa219aa413b080d50b0d0a15805c918526490a0c2e48c253542876011aa0e1a12c3038923068c916019c49182c4a8630ec03180e25413870618c06918aa30438c602c84d501a1c6300f4448911422e02603c6) (e10N (e10N (e10N e10Z
 (e10U 0x882e50caea8046ce266c24a42010cae864217dc38754962310bc41a3a2c931885e20b21d8d50842f90390ec6a82413101a9673541029880ce09444a111320a42427000e0c9) e10Z)
 (e10U 0xc52a9082e6a2ac48e646c2a864020ecb28642121c2a76594320190e14c32a4990848706a19524c806438338452130340a81901a00e088) (e10N e10Z
 (e10U 0xccaa88664268a840042218152122450c0aa092190510c20e02600c) e10Z))
 (e10U 0x33a1b3aa33aa1ab11a0a90191088043aa1b1083208261590c9c05b040b2d08642a0d2d42968543201652a0c4ba19288353215cda614841b487092a50c260da01a8793542106aa0cabb148a1836705a164dc90417d82b8850530310921a026046148) (e10N (e10N e10Z
 (e10U 0xcaca6e850c486a804266420210b286c42199c4a958436210c7024baa4b19086670c9d5218c8431c0638151128448c8288941c04183808a) e10Z)
 (e10U 0x675143867465343154310202210854736102af490c3b1aa09057040d6610c9842bc988930a6c0254e0c17824365019e242b941a3280d2a114d5a1d040ab9062e86c50a215e00e876543210ab003e814844904b108a144340a4129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRLLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1c91c8dd99018c550550c4854c021d0d94842f1130f0a8c20657a492795316240bbe454922bb018de806a0d15d804aa28332ac6e28412e416875361402a800ae0540c9118340a8218620460e9) e10Z)
 (e10U 0x3aa32b0a1383299b20a99018910a04ba990b2045741a5d508d8062820af0a8c64210e49164872531088834421bb29084560e2151d8c84222862ac702e4810fc2a78462530185014c321ba908425066190dc94421d82b8458112424d02a046086148) (e10N e10Z
 (e10U 0x159d1094d84d104c8c148041d8d6090434182ccf28a6241a0413976534210d0a05e214249111340a1218609303804a06b) e10Z))
 (e10U 0x54353670045677256214753243012108765432105ae81b421ba9082ce261a14dc8500ed924cea502608a8091783426510598463c2293081ab2225e149058c0fc90cf0ca280647188364873250159c3232bc118a02a0189961cc4810ed8c2e7048ac02b304c7584261033f224ba4128b182b2119da054108ce3086c650e82a0750326237814053a818b90c1ab202a1099d520580c930046e2470ca08a84197451806234c009d412841502b80942282a7) (e10N (e10N e10Z
 (e10U 0x1910959c858cd1480d148c4401a614c410b24886ce72a482195434685731402c9612cba930a1862c05a5d9508c432900f8250328450c82c085188510320aa) e10Z)
 (e10U 0x1d1d4d5195098c48c58d08081441e590854c29a10d0d284a20751849853764210aa41c42a3b118850b0d21d8d504829d8352e86ca20552c19857361420a7c0b6414848506310a820a700460e9) e10Z))
 (e10U 0x64258153417453766207635232140108543762103a28c429a390b020d44a14d1c4098c9a2308a42e06c5c90983254071638c82ac239b1081d12a160dd0858106944b06e8204c64ca14851270362e4449c122838b1c62154e1c90580f78c4a90e6402c690613582741603de2922c1b900b1a4144ca0415d190288a204e906ac6cc290124783563660ce414849101b801a01c227) (e10N (e10N (e10N e10Z
 (e10U 0xaeceaa0ec46c828864026a4212e60824cb83083659283104c1628c1b9082b260a10e049cc159301047a05410940ac8212831903207008a) e10Z)
 (e10U 0x3a3b2b09aa3193028a2919a0910804baa18b103eb41a59d0c94064ba0b0aec820651190378654321067a41bac1b21084ad1619611c48c2440a4eb082c46125c4a8743652109220d43a9b2100b3b0661d0d894419f82d0ea6c4802ce81585764321088a09c3b29a10833e02dda14c90423480f8452122444e0260460c21c8) e10Z)
 (e10U 0xa6ae860ec8aaec4a8c264864240212a86e40c2f251295147320678688b2439a9082ff1a1d2188d441bd0c88b0e4026cebc617482635107142a22c13009bbaa145520058c9d8f092a8506e2c0dec2a54082731666214aa1400b39bbe0995005ce189e582d904850c40ae021858106188) (e10N (e10N e10Z
 (e10U 0x8543676745125630312243010578342610cbe22c3b2a190865c10d9525c84c32d864ca930640383c31875634210cd411c3aa3190860304e1d50d88430d0178152124448c0aa0941c0430380ea) e10Z)
 (e10U 0x1995dd0d4c095994c48c090904421d950c8069d20b2e8c6a04352d03697452301a7442bca31a810cf520dda14d0086d1086ca92e62055bc317568342019b612e215048904b10b01a01502c0e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRLLL : E19B.Tree :=
  e10N e10TRRRLLLL (e10U 0x2bb430ab9aba13ab09a3291a19090a0004322b99080ca4521915cc480652250c8ae6204329118465372101948642329b8900ca42a1194dc40865212d08ea6420328a4684753120194513423a98810ca285218d5c8406511890c6ae2403288a48635710219444b2439a9080ca191921cd4480650c4c90e6a204328614683752101942a2341ba8900ca1491a0dd4408650a390521243801c00e246) e10TRRRLLLR

set_option maxRecDepth 100000 in
private def e10TRRRLLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x30aa832a3b39a9ab2121911808839c092032d5f80e49921405ee6a23306c24a0f73d0584567321098a03e41424a0c4284508921a034089) e10Z)
 (e10U 0x294ab43202b9192a1a3b1a1890880433a29188381815a11d484c1c0c072a8e6c2410890a96754321070484cc2ba091840540d65d0d884211118d2ae86240e088989754132080a42b2ca4190840b145e259084c200086ac930624102c3187694231080012c33aa19083e3035a15d0c481f1817905810c320a21443402c1c8) (e10N e10Z
 (e10U 0x56755601334534021243210964753210ce818e054848914310a82487010a2183402b) e10Z))
 (e10U 0x758675354651526131443026214032076852143043b03433a99200a7d815a1d48c1053ec0730c84a260b010a98653204153081c4b2291882c025225948d0054c10b2ad084620a68346759421303c8193b2c921881e40b165a0904c14d0550f2a42860920269567324012de12acb39182096f08e59d144c812882cd2e82a4609440e8765432104a003e21444c0d028861032227) (e10N (e10N e10Z
 (e10U 0x5641635436514353142200210682175403c60489ac923b0864513109a5d404f23863905810a412c22a0540c40d00e06a) e10Z)
 (e10U 0xcec48ce6e64aa8864a8642200210e4682ca1481069467315029a882bc321a8815172255e10858c26888cc692ea4033f8387548261309f215641414a106320a4148308260c9) e10Z))
 (e10U 0x18ca15dd58551cc8d918d508504084021d50c5880eac0cf0c6a40825ca039832561403a6854bb22909818340da5604c810ec142ed06a842075c588593624103ac2a3b42298811a01459e09144c0c58952d0862a407044678645213031421ba9c321081ca0e2551d84c08e00630c8e6a2406ec2a87564213037211e21444c0e02484901a1e7) (e10N (e10N (e10N e10Z
 (e10U 0x745021806134654253103232410845632710a6482c3b2a19085af40d2194c9c429810af0c6a842151083548672310b6628bb429218859c10d51a09cc4287852e6d0a482166423564387210be00ce115048909320b01901a01c129) e10Z)
 (e10U 0x7457637164372665045233241102087463521093e544239b128834915211cd885424d8a52ae8c420718851847216530684264ab99308235c12659cc414921b08b0ec4028a71c843842736510932164a9ba30814760a6591c8144dbb04b0e8c206a4f88239623715045f00ac388321a949504e5c805950e2c01b8258118414c0ac08c10c1e8) e10Z)
 (e10U 0x3b2bab23299a218311289209908043b2a1908396c0a551d8c805cb6028d0ea6420dbe039865723106de81b4a419388395291e4d186009c490aa9270e420e545853964810271224aa3498c10389099d90e60481c48350ae64c820e400e93257640172006c3ab2190830f02e55d188c418780f4848914310b0228610621c8) (e10N (e10N e10Z
 (e10U 0xca2ce46ae90a8c686244628012d086a42181849976543210c4c21bb24299086060c61d58d0843130478151128448c8288941c04283408a) e10Z)
 (e10U 0xaa6c2caa468486ca240428826012ae462c8151506697421530b2e4332c9c209059f1619e50d440acf092ca490e6036241c687425310abe076114848502b8098150320260c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRLLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x273514562437046653045321210654983210be41a611484c0d02a0620540c80e029) e10Z)
 (e10U 0xc4ae4ec8eaace2c82a068864226012c86e4a211e5148573621048a488c3a881b12446415a51cd48423c950b0ec62409148a178501632488c44c23b12881c5b0a51e18c5409a204b0cea62084d04237483651026880ca43930a81c5b055a1cd40509a08279052120c18e0214430e0188) (e10N e10Z
 (e10U 0xec808ac44c2a4a860624620f2a6c8421a2c1c876524310d1007605424a114310a2260701242484a04b) e10Z))
 (e10U 0x15958d014cd5899d145090c880441d90a0c54180c248ea50260cc02115947361205fe5421ac13b00afe0b14da4608117e8528c70212a4bf0264352876015f60e39b14c00aafa06564c5c21897c82d9050924320851063808a128) (e10N (e10N e10Z
 (e10U 0x1141215d580d99480c8450c841a1d0c85432d984d0e86a421904c1654873210cb818b1a412b8861a095950e1c843090338450928444c82c0819502602c0aa) e10Z)
 (e10U 0x2cace6ac484648ca84a628620128ca4e2615950a945627103ac884ac33990a0546289d2548580eaa88aed064a8213bc0e863725401ac606e214448510b8092128340260c9) e10Z))
 (e10U 0x567765036546451415736423321102075428136049f093b1241882a4e846551c8d84126a48b0e86c420930c879812034547660b48a1b92824b229a4551c80d20112f28420c6a6ac856497102352c230ca413809aa3214586481d4d11e092c6902ae04928256531847024920ae8150418c8206230701a7) (e10N (e10N (e10N e10Z
 (e10U 0x7556254640653244132321010976324150c4641c21b389286260ca4d45d8903128358452121448d02a0831901482a06a) e10Z)
 (e10U 0x426463756354234154503022110478625031977214c3932809cbb605258dc600a5990aad2e630412cc465439872109741c61148448b022864144288160a9) e10Z)
 (e10U 0x10c84ace8602ac84a66c42a24862010e8642ca0fad068754326107ca82bc2a319083ef245d0e194841f8070ea90c4260eb83284576321075218ab9c0b12036c0aa191c94c41b5852ae7024c80fb8267648235106e812b298c392033f06a1509d8c41800338450530428d02a046086188) (e10N (e10N e10Z
 (e10U 0xeca6a04cac64862a4826402810cea8624195043865743120cd611c3aa3189065904e1d50d8843380178850530418d0290831a04287008a) e10Z)
 (e10U 0xa900e8a2a860ac8c6a0466424210eca842616e702824357601b4380a433a90984dc80e61d9448c26e206eb092642150051654892310a8018d8112430d02908a1243101a0c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRLLR : E19B.Tree :=
  e10N e10TRRRLLRL (e10U 0xa928ca508a42cac606e486ce28a642200eca9042604ee1276548320127508c3b2921880fc80e151cd88409ca512c90a2460479228647523011ec90c2b1a390090c4261590c9c045ca0b0ce8a6420261035874326102726234c22909811e309a1d14c8047b182b08c6e4022e48958364270121842b423a918809820d961d0c840948c4cb0e86402324616485327011da22bac1a31080e610d1960dc80476852ae7084c20398235463872012200ca29b41380910055d9520c84083027c0491122a05801c306) e10TRRRLLRR

set_option maxRecDepth 100000 in
private def e10TRRRLL : E19B.Tree :=
  e10N e10TRRRLLL (e10U 0x2bc18bc34318a232bc12aba121031891880432190ba807b81a15d0c58083d40ab08e260c41ea038547631200ee98432b8a011871486114dd8840362312c86e24a0195128574613020aa88c31a938a006242a15909c40c202130e8c260a4175035874362100ee64343aa090187130520d59c48036130d0a6e48201889458467201308048b49a0ba90065231611c580c82a912f0c862a04174856587431020f2309a43138a8075129d610d880434092cf0a6248018c434368725100ea1a2ba4318108680c5d9604d0803184ac704ea8201981c3628571400cc0d43b2a1908043065d609850c03002ceb06c480214c1568574213007a09ab940b1a006003a19d490c401e81aae704c08214c0b8765214300b603f0128450a2144485) e10TRRRLLR

set_option maxRecDepth 100000 in
private def e10TRRRLRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x154da091915d4c89d0410c484c01e19508c42be10cf2ca8640343c85876435210b0041bb422918857c119da514c8068788b0ce68a42160043754836120b8e15432ba190851308dd14e18482e38350ac8e642144c1387654321098803e05484c106340a821264068169) e10Z)
 (e10U 0xa29ba38ab1a93b0922b1990208104ba1b290841a26211d8c94420e0c90aec64280e7c6285764321073c30ca39930a839212a55d0d8841c789328e264ca0d2c4695724361065222c21bb10a83920ca151d8c841c7863082e46ca0d2c2685273461065212c210bb1a840406a14c9d9042018338158114428d02a0861061c8) (e10N e10Z
 (e10U 0x2aa868e46ac6c6a4840022108b26c2059f029974382601cf80ae216044905302b02185810c2c08604b) e10Z))
 (e10U 0x55785344671512573624203632411009745261305548543b128821aa640de5518840d55122f04c2a068a98838675324104b03232c3990a017918959e08c410bc8c2d0e84a602a944c56842703154625433a2899024d11a1d944d008c088aed08a604293c4386475231054a1a32a439009aa30c5e158c5080c084cd08e2a6049342567483501249e11c3a1b29082a90721d5188c054b82af08a4c620a5c0e87654321030603e416042504b08a81502a7) (e10N (e10N e10Z
 (e10U 0xaa8a2e0aeca64686482c84020f242c60a97f483749236150c6e254a41280b1e1c10dd521880c70104780d8114424c42a0831603201a08a) e10Z)
 (e10U 0x2ab1a3b1b3baa0298a2019091084b2a39900d114460d9c9410688206d2906a20541ca15876431209dc41b24993a8850f131da0d094067408aec7048a034302587645321099c03e096046104b10b012829054109) e10Z))
 (e10U 0x323ba29b3022993aa322931910980882b1a10c3818e819d520984c0c52510a528062c5fd218251764032dc8c4a92401b09754495e1188c40c51a0b1240826c5fcc12815670432dc4c2ca104318975230426150c98c68c203092a4c65a4521048596232d21670124460a21440a816187) (e10N (e10N (e10N e10Z
 (e10U 0x2ab3b83229a21b1290a190118884aa41b0095464861cd894106aaa06b3086c205518c1786325401aaa429b4392820cee10d8de0950067704a64ea32c816dc0e876543210ac603e09414c104b20a41502a064109) e10Z)
 (e10U 0x19d915d98d90d494d4105cd0808442550dc85824ba252ac4e26091891186531207492681b42b8901a3ef28590e15c4819d070c90ea042712c318437165209281642a38b01945b0a611d88540e1e84aac810e426c181958417306291c09c3a013289b700361d484d901b880f8452120c44c22c0450a81a8) e10Z)
 (e10U 0x88cea808c4ec6864ceaa6064242212ca642e80ddd069754316026e482b4ab89920342289a55cc500991142cb28e2406c40516584317026ec22c323a99083690e19161c48c18b0650a8ec2604ba4318476150326be14c3b1aa108305065e18c950417b81b8858112406c42c04a094188) (e10N (e10N e10Z
 (e10U 0xece8c4a86684aa086244260212b086e42196849976543210c7821b2a43990865a0c61d58d08431e0478258114424d02a085130428c808a) e10Z)
 (e10U 0xecac8ca668860c44a2a482642012e8c64a21610a4976341520a2242c239b290858416219d0d44828889306ae42c815f026953276140af80d42b90b21858303a1d950c842c101b0ec84a2614140b967241530a0a03e054848914310b022861062149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRLRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x3b29322a8218b30a918099189204ba1b12885b941a1cd5890065c20acb28e642178851578642310bc822e41424850c320a41c01a016089) e10Z)
 (e10U 0x22b9bb38ab22a130a2819091811883a4290b01c3e815611c8c1862d407308c462a11ad0389453170289042a31cc289046a0e214ca5904232838ec870a024bf8197394815028580ab42a39018af904e5d9094c061a81b8454128320a21143084c148) (e10N e10Z
 (e10U 0x63251773645114325241300974652310cea18e054848914302a8248641442183802b) e10Z))
 (e10U 0x108e026ee4a02ac846acc8642a8604210eca86420b290587654312059481bc329a1082ca215e194d048165106ed06a8420b284576835412059421c3b2a19082de0e21d950c841638690eca86240b1c3287654310243c18bc329a1082c70b1e194d048163854f0ca682048782987654321050a12c3b2a189028508dda0d5084163838ed06a8240b1c1a76835410243c0cc33a2990828505619d14c48142826d0e86a420a140d68743512050a05e11484c103340a81902c7) (e10N (e10N e10Z
 (e10U 0x109599155918d448480cc80501e4859410f15906cb26902419284a719320654c0421ba9cc208164a0c604e40991701047504a104c0ce02508920a4c0c80aa) e10Z)
 (e10U 0x764726542065433435502311120762841530ab9034229b1380d5b8165d16084c298a24f28702a0539c857594326109662364148490e0218510a21a0160a9) e10Z))
 (e10U 0xe8eca86aec2664c8ce4a402a64282012ea86c2408890a87645203144281bc231928821f291a15cc850108944f064c2a80828866583741204202c42b9b12082041519e114840cff0a2ed084a6028044c7684351203f625433a289901a811a19d44d008d108ad0ea860427c8438537624104261a33a4298812020c6195d04c80f304d0cae26804774256857430213fa11c3193aa0821b0721d4d89004f782b0e86ac4207700e87546321034803e096045109320b01122c7) (e10N (e10N (e10N e10Z
 (e10U 0x88c2c8a8ac64a82a246642000d2a86502186886659348201c3424baa4c19086110c9d16248c0708863484c10540ae02488c206540a808a) e10Z)
 (e10U 0x30c233a90a1b1381a9a9212298808343a992084a6819a1d4c9005e840b0eca86420e8a0397853241094c834bc299200bd041659d50c841d1206d28a704032ac897965432107c241ba4a9c100cab1261a550c841f0886ca93064030583176594321077411c32a4990846c0561d950c8423380f8452130340a8188160341c8) e10Z)
 (e10U 0x6575615765432653312243012410058673142068b03433aa189033680e5d9508c41eca0d2cea86240ce1036954831207be493cb2a189031a20dd650d8841e8098eb268c204f18498539461027c014c3b29a1083b603a1d950c841da81790511283808c1483102a168) (e10N (e10N e10Z
 (e10U 0x3823b328b232a1920189298903c89822b161e20e15d9084c3388878254124424c4244889883801a04a) e10Z)
 (e10U 0x19515904990d15948c448c0c8041da51408c69b0e0d12a086254d868879045123a6c2c3c1b2a0904f40e260d5884127d0630e6c4a0833e82a976521043ae411bc992b2084fa072258548c12b902af0c42a8615c80e876120453b6003e114848512340a0a2462112169) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRLRL : E19B.Tree :=
  e10N e10TRRRLRLL (e10U 0x21d49459c91d5994d05d510d80c8c480410c594821c7e4072c86e4a023f9149635721401f0894a2993b080ee43255d0858c073a0d0ce482a0627d059716420531c481b4a3992880fe291a4dd484107c14292a46ec023b88c68742153013e432cb920b018e7215e451880d471106a90ec642040c706597321041e430ab49b90a00f2149da15040c878086a870e4c203ec346458217031c012a32940b980e005a1d9508c406f80f9052122380150322a6) e10TRRRLRLR

set_option maxRecDepth 100000 in
private def e10TRRRLRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0xe06ec82eea64ac8ca880644622112ac2486178086748306125bbe24c32492809dda0a65d950c842c48390e64ca02975819847651320bba0b641444a101b808520a580c80c9) e10Z)
 (e10U 0x11984915d58c94d8050d4c481084219d0c5409d3c0a8f0c240a70ee0394852601385084cac389021c3840d25d45808e21912cb26e4281108527385641027400ccbb22891842b04dd61890c061581b90521243808a10c30854128) (e10N e10Z
 (e10U 0xc48cca6a848a26040864220d2b068205a0429976384102ce80ce11414a112302b0228641602181c04b) e10Z))
 (e10U 0x47867165753654203544632132121008765321405978143b2a1900ac1c05a1d50c8414ac072f0a68420a550389643521040444bcb2192882cd215da514c841010a30d2846a20b34456439872105a21c24bc310982b70ca1d590c840e7062af304c260adc2a95763421039c14ac3c90a1822509a195cc9040ef84ad30a864206b0238763542105560d43b1aa108245065a5d14c840c30270f286a4206180b8764325103ea03d4124428c82c0861842a7) (e10N (e10N e10Z
 (e10U 0x3ba98a3132b2a19092199008033ac2099063b09a596104c0b1a04acea9062419181a975483102c1e0cc3b2a190861703a5d9148c072581b8450522460c0ac08a1a0540860ca) e10Z)
 (e10U 0xcca2a8cca64ca626446208480212eac4286149d06795436120a76453ca9a308153a2255a0dc90069b8a8ca906e2054a42978652431098e076414849102b808c148310260c9) e10Z))
 (e10U 0x86cce6c8eaea4c8c2868426420a40210eca8620481f0159348721040c4c3ca1c10a81d9249a5520c408c2922d26850a207648c79453801230a44b24c192881f7191d2248c540fb8c4cb3086204660616392485103c4263aca1c00916d125cca610540f1064ca93062045b4316354981023560cd8114428d02a08500e1c7) (e10N (e10N (e10N e10Z
 (e10U 0x320aa3b11a1aa1bb2918090824a993b086032319255cc807010a39050522412c8290700680d00e04a) e10Z)
 (e10U 0x8a28cea4c2c06a6aec684062448210ea6c4208fe0919743260157ae44c23b1a90840d1a2559c84d02418c50aec64208c2c61857236410938264ab923009c5012619d08144de488b2ce2640a8c7c439537621409481942a3b1081b720c6149cd8411aa0532c4e026a91c82386437150279c0acb20b982947e04e18105d48e4a81b80d8112430d02a08510c208) e10Z)
 (e10U 0xce4ca6ac88ace82ca466480640220cf064a280ec60a9873521407628944b192a083b1231da4d49041d88a8ecb084620ed43459784213076a194ab4121883b50b19e60904c1da8558252130340a41840c80e108) (e10N (e10N e10Z
 (e10U 0xeaa8ce6ac4268c060a4284620d0a48e62182089648275310c6e28b2a43918866a0c58d609d043018538458111428c82c0819482603408a) e10Z)
 (e10U 0xa4e8caeaca648a2668608244020ed0a8426131e03967542130a4c81b4a92409859c229a561048c285106cb290642168851754983210b3c18e4148490e0230520c40b01a0c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRLRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x2a28b33a1ab12031a89a090109842b9930a054312a18c9d5042f20390a64ec2813cc1a9542760139d80cc2a138b184bf05a11c98540ef282b0a862ec417580e854317602bd606e05444a112320a0a5062046109) e10Z)
 (e10U 0x8c10a4ea8c842c6c2a8a0604224610ae64c2091410987513062475682ac3b099023b428561cc5881231112ad04e2861214546538724108dc1a423b29009ae90c51e184d40a1d84b0cea62084c6c237483651027480cbc20b0291c30055da0c94502398179052120c18e0224430d0188) (e10N e10Z
 (e10U 0xea8a62c6cc8a448264021c049112424a2260851a05410c3083200c) e10Z))
 (e10U 0x4084075254643621156543122103085432716067f05324293881b3e8259160409cd7840730ea46028cf58194571062367882aa49b930833b152124dc85819d0a50ec8a4620ce41594765213065a09bac312180b2d0365218940c595017885811229091130430c2168) (e10N (e10N e10Z
 (e10U 0x432a13b1aa2b19219008091883cc211a80e391161d950c843208872e904a6038e429785642310c8211cc21b2900e0f06624d1894070782b8251130424c0a90981a05201c0ca) e10Z)
 (e10U 0x3c1b3baa923b2182b19810a090834ba99082569305d4e18900685868ea90c4207520318632754019800e49bab209055d06a14c9d84128603326a4e0c83578168547163209dc076414849102b08a8206540c4109) e10Z))
 (e10U 0x159d94558d9500909d8c904d4c850041d960c85013fc44ecb0842069f62187534206147301b4aa3988127e2455a4dd08413d0b12d08a42609e0526594712034be28b4c1928a02551299e4c85500f188d12ea6408258c438947251304a8154ba410a9826209a615cc8105298470c64ea2809101a97546213048009e8144428c12607001a1e7) (e10N (e10N (e10N e10Z
 (e10U 0x6156420416724134325325010985431260c5ec144a90b18260d6058e5c04917188c38254121412a8250621301900e06a) e10Z)
 (e10U 0xa8c2ce86acca86a4626284400212eac428613510659462713099e4534aa1b8814cb22596610840e6b8c2e8c70a4213581c756418320990077012444502aa094188580260c9) e10Z)
 (e10U 0x4574366157567351460321320241074852160374f02b43a19028b7580e61908c145ff206f30842c06c6c8565938421080c2c2b49c092040514a54ca19041f1838ce870a024de4196395814027360ab42a39018b1404e59cc950058a01b8458118320a21143084c168) (e10N (e10N e10Z
 (e10U 0xa8ac602e4a8c648468c0a2420ed0a864219c046765834210ce0133b21c2908670059d8d1608433801d8150924460a8250829c04c10608a) e10Z)
 (e10U 0x19109c59509c58d54d004c8c8401e5950840ee01832e8ca40635c883847562301ae422b21cc29085c10e195260084eb48632a8e6c20551829845376012a8c0cc3b2a190857803a1d18d4806bf81b28e6ca0435fc0b854761320ad003e03444c10a320a4244520a4169) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRLRR : E19B.Tree :=
  e10N e10TRRRLRRL (e10U 0x94847254375426271401636315752310087652143029b0343b290a0194d8165d50984c093a152ea84c20649d0969574321029e5844a9b120813e251da0d50840670b12d0a846204005476945213017e293b4a290818bf145da5094c4060098cf284a2603e84a6794251031f424c34a90a1811211a1a548500c8908b0cae864204f438965741230260194b2ba09019300c5d960904c092054ecb0482064902987654321014e0e43b1aa0900f806a1d8d504087c0332eca82640444169765413022220ac3b28a1900f203a1d9450c087901b885113038092106366) e10TRRRLRRR

set_option maxRecDepth 100000 in
private def e10TRRRLR : E19B.Tree :=
  e10N e10TRRRLRL (e10U 0x7265343567574366374532645210121006543872101350c339a410a80998490dc4a14184bc1264e82b0c02620668372105412d01caa41938089a4925ce1048144ca4324e290a0c2610993721586012e834c19380a289640da6108c5404a984f3048260a254c149316850712844949b0ac38094219a49d0414c49906a930e64202487054982130612230ba49418b0091148c248619d448087a0540c80981502a266) e10TRRRLRR

set_option maxRecDepth 100000 in
private def e10TRRRL : E19B.Tree :=
  e10N e10TRRRLL (e10U 0xc8a708e6cacb0ea2e88640ca6e2c8224400ed08462a01024276842310508120b2299438803f8320d189c1441f415068c4e02a0fa0947352086107b03239a9040b03d8166190c85402030530c86420a1018195438271007e8a4a1b3902883e44a50d9c80541f22326ea050c20f50693750281607a82b4a41b90803c2a1e58c609001d914f2c6304080ec89549873210078382b49c092003b1495a4e048101d8a2c872ea4200e8384539826100721a39ac943080390b0e189d64401c0390a86ec2400dc1a85437610206e0c9ca940ba0036058e54a05c101b02acb2430e800d80e65921870406c06e4148290620463c5) e10TRRRLR

set_option maxRecDepth 100000 in
private def e10TRRRRLLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x3b221c2b98311ab122a100990883b4192a08584131a1d4d040ad28930eca648215a445874652310b881a432ba10985c70ca1d0994c42bc8390ec4a82616f01a795634102b0a0ccc32a11885070561d95084c2ba8270eac486212f40d876524130a2205e214248514310b020c68142189) e10Z)
 (e10U 0x420b9b2b29b22a819238b1a09100843a2b091834b44a5159c480d992230cea26084c41036975241037f644bc2b18a013fa2155e11884c1ea8a4ed0824a60f44466748251307061533a418a903ff099e0d194841d283506eca8402c24195867432106c209c33a9a10836b02e1d94c9041be80f9050524428e0218580c21c8) (e10N e10Z
 (e10U 0x8c808c0a4c2a0a264866420ad062e4819e04a743962510cf01a701284450628894222701244480e04b) e10Z))
 (e10U 0x8acc8aae68c8c6e64aae02846044220ca8704e20a7a1495483721053c942cc2190b8299309e590c841528182f0842c60a6148998412360530a42bc9218832a5a20dd218c8414c28c32906c240a614517291043654b421b21c13882a8c0a650dc85814ca84b0864ec20a654199432817055180ae0350490c82881901c1c7) (e10N (e10N e10Z
 (e10U 0x7765456534435433102022110853471260c7a892c218bb1063d231961d0c843168c3c04911840ca2250681440a81606a) e10Z)
 (e10U 0x546461471634653354201302210657483120a05094bc132809d01505e4c92140680118b28e6304131c864793618029ec22e1160448d0228488c42c0160a9) e10Z))
 (e10U 0xd026f0eaca48082caca644268e0086420d0ea8462056e066875423012b702c3b2a190814f80e5e1508c40ada0d2f0a8460256d0596754321029e81bcb2a190815b229e5950c804ad912d30a8462053c838695432102b625434aa190095b125e25508c40a78870a8ec6420568384987623102b41a43b2a19080de0ca1d950c8046f0630eca8642055c2c8765432102861543b2a19009430a5a61508c40a184cd30a8460250c258765432101a811cbb2299081570725d914c840a18352ec8a640250c196894523102860b344a291809430565d914c8406a0270eca8642054c0e8765432012a606c3b2a190814002da61508c40a000f8452130340a8188406) (e10N (e10N (e10N e10Z
 (e10U 0xc6ecc488caaeca8206a4280462106a842ec14f906385247160a7c4521b10c3a85ef03994c861c12b181aa2506c0e97780b152380674bbc03f01214510a29090988488640c9) e10Z)
 (e10U 0x1895cc591d418d95d114c90c4088421d508d80580c0b2ac8502612310a96543820165084b2ca41900aff145a509d4c4201038ac86f02411c01a6843752018660ccc29b1200c59055e58c950421701ba0521143089819023046128) (e10N e10Z
 (e10U 0x3a8109a3280b12199086054448918308b0230681442484a0981c00d) e10Z))
 (e10U 0x5456543567274266342352301011085742306166aa1428831a39310449611cc98059a948b0026ce84c408c5483276106da262b398c01235212515c4c21899008c8a70e42c0db4326537812046a418aa0b81b4132009958421c8d1b7833c04c10a4149420a68106168) (e10N (e10N e10Z
 (e10U 0xe86a4c8c2a2ca640264426080ed04a862181c46769543201c6e22baa4b1018e060ca195d0c8433504d8150928450c8290909c04183808a) e10Z)
 (e10U 0x80eae6aa864cacc6842406842212ec8a60255b509967450312afe82b42a3918857b251e190854c2b110ccb2e8026560062768235140ada256054448918340a8182160260c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRRLLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x407476364642653421321025310762384501bb308ac3b209184b780e51a0c9406a2a4330e8a42613c903759483210bd628e0950490e0230490c41a01a0a9) e10Z)
 (e10U 0x154581518114950c98d04c0858c841a109cc54231124e90c6a24115468578631402880322b43990a039a189d608d904230098eb046c029174496538724015d21a329c390a045b0c994a0dd042250599050928414e02305080e128) (e10N e10Z
 (e10U 0x194d9594d1084d41008448c1961d0c8434302730ae68403a180b876532410ce603e094448518302a8250621443083806b) e10Z))
 (e10U 0x1141990c919d45520d895cc04c8044821cd18494165a250e8ac4620aa91187632541039a81bc2a131882d8225e0d5098416790ae90c46a20b24645876321405703143b2a190820e18561cd88501690a50ec8a642086c517582146305a42343b1922882831161d94d0840e9086ec904a26089c2a8746352103f614bb1420a982ba09a1cd9094415184af0ac864206d4238742563105b20d43a12b1882bf065e11588c41340270ea64c8207980b8753246103aa03e41414910a380861602e7) (e10N (e10N e10Z
 (e10U 0xee62ea40a62c68c286448a200ed02a684196046769453201c1622bb24c1018e5a0ca191c8d4432b04d8152130418e02428a150418b008a) e10Z)
 (e10U 0xac2ecea8ecac8664a88462042012ec842a614a9069647215039d282b4ba128984e9229e5189440e951128f0c42a0755445746825130aaa157012144306290981a0520260c9) e10Z))
 (e10U 0x3a323932c2a1930b8a9a3190a99080043b2a19081d381a1d950c804e9c0b2eca864205e9069765432012f482b4aa3989021a249a551cc4090d122cb2e68420878686598423103b4324b239a8901d60aa591cd4408eb0532eac864206302697564320131812cb21ba89020906a590dd4409048330ea8c64206e8168754632013740ae11504a0e026046086207) (e10N (e10N (e10N e10Z
 (e10U 0x5741237654066542043531210965721403c2690b421ba881613245524c9d8430b0998258118412c42a0520c40d00e06a) e10Z)
 (e10U 0x46707625714665342450110233210975631420812834b2ba18903c940d65189c4c1ef914d2a86e204f4c897956431208e441bb42a190849a10d5925c8c4255868ea92c620502c3185437621093c0e421bb289036906a150dd8409ad032f0a8c46211d41687564321075e09b3a41298845c039d960d084221817845211140ad02a0620d01e8) e10Z)
 (e10U 0xa4ec828cc48ecaa6e4a62682420010eac84260f63028574612037b180a43b2881934e80e61d9440c982a06f3068a204e188969738140277842b3cc1a0903bc129e250c5481c308cc6f2a2804f3c2567359412079e0d43ab2190835502e15d188c05aa80f604510a320b0218510a2188) (e10N (e10N e10Z
 (e10U 0x3b0312b3892b21921a81098a033caa118865911a1e5148c072c88ba052112414d022884990418e004a) e10Z)
 (e10U 0xea8c44c870a46e8a0c8a2406220f08a2c4076c089748321650ae623429bb09205b10ca10c9d9442678390864ec2a146c1a926357014b3c0cc31938aa050905a5509c184e6982b0a462ec814b40e82451760398c06e09414a114320a4206520c2149) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRRLL : E19B.Tree :=
  e10N e10TRRRRLLL (e10U 0x223142a298cb1a142b88abba1319908004322b99080dd4521915cc4806ea250c8ae6204305118465372101ba8642329b8900dd42a1194dc40860a130eca864203210587654312019081b423a99080dd291a11d4c4806e944d08ea6204304a14863572101ba462431ab8900dd229218d5c40860912f0c8a64203208578645312019041b2439a9080dd191921cd44806e8c4c90e6a204304614683752101ba2a2341ba8900dd1491a0dd4408608a2ed086a4203204576843512019021aa1c3b1080c809550e1d8480640468a6f0c4203201545378612019009a1abb41080c80350d5da048064017905212440ce00703c6) e10TRRRRLLR

set_option maxRecDepth 100000 in
private def e10TRRRRLRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x145d9d1cd918d58c108d0148484121e5884c2ec144ed2862a0537445745932610ba813609484c0e0250460a418816069) e10Z)
 (e10U 0x3392b20b2b122289821b18829910834a9b920842a25165ce0841214122cb2e648030a864579832140850314b2c121884270b2558a10c06138398254128380981142480e0c8) (e10N e10Z
 (e10U 0x12ba02b28b21b28981a10906114848512340a0a24621121c00e00b) e10Z))
 (e10U 0x1090eeaca46e0ce68a824c6a464822010e86a4c20b0d0587653421041481bcaa1b0902cb229e550d88055f112f0a6c48209ec8375864321058e382b4391a082c9191d618904c15c0c50eca68402a046158726143058a293c3229900a19145e18d094416308b0eca6842074c438746532105581943a3299009790c5e0d9094415784b0eac684205e8238643752105740d43a1b2900a01065e14d89041230270e864ca20b100d87543621053805e215049103380941282c7) (e10N (e10N e10Z
 (e10U 0x1951810c988d914508d4c844025618c8413270c32d0284a0793445784261530c8a0b439a8b2105fe03a1d9508c432380f8850921450c0a90921a0510320aa) e10Z)
 (e10U 0xac8c8a68ec88a6a6c464024022064cb0820f3e611483215067a4d01c921ac30852d4324d5c8601a9620ae712a42c14ac6279321806499203e4144488c12a0508921a0340c9) e10Z))
 (e10U 0x119d9d1158dd5c8d8c548915804c840194a05cd00f64512b0486e207b14469438217039e493420b99029b9245650ca1c40f591912846e02a6148969241073530a42cc0a011ba9b920dd258c8414f50c2c70482e0a7084594821307533821b2143818a99c0c64ca01c514e1052c0432870a63c1360214983532a06e0360428d02142c04c1e7) (e10N (e10N (e10N e10Z
 (e10U 0x375647365756431120025443210768543210b90234b429a100dc8115a60d50086e4086ecb06842172026965843201b9012b49c22810dc808dd90e14842e402d2c690a40372015695483021b9009bb1a2c1085c803a590d60806e401ad28a700437200b876543210bee03e094149118302a8250701301a9) e10Z)
 (e10U 0x1d5c90d4996191c90d8054090cc4421d90c8416513030ae642c091f9055872361048fc44b21c3a9083c50e118de09441e2868ca70e428123c3254876210385418b23c12881b3e0a519e08540dac04acaf062084cc4236472851036b00ca33940a81b3e05559ce00509988278854120c18b02146810c1a8) e10Z)
 (e10U 0xca46aca28e8ac8682ca462600442108c64e2a0ea60a9643715207508a4ab9c100a3a7445965cc9041d30c8d2904a620d782c956827031740152ca143180b9707251ca180c5cd8359050928310a11602480e108) (e10N (e10N e10Z
 (e10U 0x1d51590dc994d00d1884c484019e09054c33588d0d2842a078bc45679513024cd021b42398a90645099e55188c430e80f9050928414e022884942490d00aa) e10Z)
 (e10U 0xee286ac8c64a8ca8246402042610ec86a4034050586743502197681b4aa138985a6229e1950c482d0106cb2e68025638617683542109d822e214248514340a41a0130320c9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRRLRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x54dd1614c108d9d8510c94408424d215840aa82430eca8426131903785234601abc42a34ab98095a4145d20c99406e688ae4708ca037a82587654321099003e815042904b2086184340640e9) e10Z)
 (e10U 0x457562566217526440351132041306875431028fd40b22c08139c7380e515ca004dd5212e87302a411f4344532976108e00e23994c0a83a10690dd62440a138330a8722c40c20159534802715c6099a3a8cb012e3034d1e42058a1a817824a11432091190430c2168) (e10N e10Z
 (e10U 0x2b0b0b12a2180a01aa11908432a1b90868a0396610dc8074501ac8730e043a280b876543210d0803e114848911308b0224641422887008b) e10Z))
 (e10U 0x6c8a8c2c4c4e8ac682a642a064020ed06a4208c821198523614064c853ca318a9032529165e0c8051891430b26c4820c3454589362140626294abc121882f30b165e0904c17d8558250530380981302480e108) (e10N (e10N e10Z
 (e10U 0x1591955d9950c90c48c0108441e50d8414b09906e926ac2419304a938540162c1a21b2a4b9081e410c6515c8058f2e84780d8114424d02a0831303201a0aa) e10Z)
 (e10U 0x1d4510d99454c90d94804908c042514c9d842a8a190ec864a2146d057856321409a041ab43a19084d7185da10c8542af086c6a502e8159816786541320a1a03e054849112340a8188150320e9) e10Z))
 (e10U 0x23c2a321a2b1b91b0b013a1299280884310aa39826781a1d90940c5214072ec64a082981037493652104d22c3ac2318901b71499651c480d288a309264ca209944c75942610346c24c2ca19308234119da14900c51688708526ca2098c2c7548361023ec14ca9ba130826109a195d0c480e1046ea690c40296c1986457321046009e1160460b02284510a207) (e10N (e10N (e10N e10Z
 (e10U 0xac6ceeaac680a620684248420d24a702818b08a782541063c4041b9430a029e2b10d94e5c841315063c04a11141294224829c04a09808a) e10Z)
 (e10U 0x5d5cdd91158d954d10c88048421d9508c4261c0c92cb06241300925694382109802664160430c22a0540c40a816069) e10Z)
 (e10U 0x2ab09ba8239a930983212811892084c32990823f860615cc08591f1206b0c640e28f38854683721507f429329c3a10835a0e118e1c4941e0864a8f0c2406c34317438265107981623438a811ba60a591e08144dbe04a8cf0240a6c84237583641026a40caba0c0131b7504e11cc99405b881b9052120c0ca4228701141c8) (e10N (e10N e10Z
 (e10U 0x3b2b322a29031891229988108344aa0811e0108e1d914c843008390eca286419a80e967513402cd406b448a901a66a02de6054090f3500f8850921450c0a90921c0490a20ca) e10Z)
 (e10U 0x21c1558491d9094d18890d4c4042595085cc2dea0d0ec864a2159105854732160b1681bc2b190a04f120d961d0c842dc0c2a6e502c81510167865423109d603e114848512340a8188150320e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRRLR : E19B.Tree :=
  e10N e10TRRRRLRL (e10U 0x3c3290a41bb192a212aa0bb1b019080843b2a19008c88161d950c084644072c8ae62044f91194653710227c84b4a3a9908139291a51d4c4809c944d0ae86204300a1685347210288463429a3890144229a14d1c4089e9130eca864203ec858765431201f641b24b9a908139191925cd44809c8c4cb0e68204300616583742102882a32c1ba090144149960dd04089e8a30cea684203ec458675341201f621c32ba19080ea096195d0c480750470c8ae642044c1586457312022609c2329b9081130361194dc48089817905212438083070346) e10TRRRRLRR

set_option maxRecDepth 100000 in
private def e10TRRRRL : E19B.Tree :=
  e10N e10TRRRRLL (e10U 0x90a8ce626a48ecea488310ac2e4c60426010e8ca46201ee068746523010f702c3b2a190804980e590dd484041a312c8ae24601dd129645712030ee88c33a1a90808043219d0d4480362150ce86a2041b1098746523100ca8343a3291808654161d950c84021206d28e6a42020ca86947512300ee5134a3a8901877285a1cd1484040118d0e68a2401b08a6873451020d844bc22b1188065219e11588c043290af0c8a64201088365874312010a3132c3a18810851855a11cc480428a4ad08e620421451768542310102233b42a1180881115da150c84036886ecb0864201a42a7658432010d214bb242918805808d9d520c84034834cea9064021a4196745823100b009c3b2a190806703a1d950c8043381b0eca864201100b8746523100ae03e4148490e00684c5) e10TRRRRLR

set_option maxRecDepth 100000 in
private def e10TRRRRRLL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x1aca09b423a9b30229a10a81108432a190b85c9c0a1d950c842dde022cea685016ee03976354280b7681acc2193885c9311a6150c482dd982f22a690416ec85619354820b7622b21cc39085c90e1d52604c82dd862ca72308416ec29735198420b760cd2124448c42c08a1442901c189) e10Z)
 (e10U 0x26e8e2ca4e8ca4a6c6284a86042012cea86420f71069675432017b882b4baa1908347219a5d50c805a390acf28a6420d1c4667945320168e22b3ac9a09040f0a99d64d040a07852cae72824103c1a65739410281e0cc3b2a19083b803a1d950c805dc01b8452130406d02a064068188) (e10N e10Z
 (e10U 0x23a328990b29b18281910a06114848911340a0a246410a1a01600b) e10Z))
 (e10U 0xc50ceaacee4a80e864a6862c86042210ea648c207be0578315426052d01cbaa3190820c44661448d18132206f28c6a420ae0a879564231053050c4a093298276225d64d908415b8b0d126e2840ad0547864532104be28cbb21298816a12661908d440c888b12c8624a06f84397463521051a14cba319288199095e118c85414f846f086ca42092c197943625104680ae1160460c22c04901c247) (e10N (e10N e10Z
 (e10U 0x1d9989158d0d50094c488c40421a50854c31388d0d2a6480390445754962130c721943a1b0a9063c05a5d1498c430881d8150928450c8290921c0418320aa) e10Z)
 (e10U 0x1595d5d11c918d50498084cc840251949c4c28e21528ac4e20746d095968321409f8513aca10b01d19115d164858c28804c8d062ea413380e7635184029ce06e094448510b8098128340260e9) e10Z))
 (e10U 0x657756436256532543431164210012085437216036b093b1ac20811b484659214c408d9a432ac68e4026c909796432510362623c32a19009a9305a490dd440d8118f2864c2a06bc8a69354710235c44b1c3922881ad191921cd4408c20c32904c6a206b05495836412035628e0950490c82841c00e1a7) (e10N (e10N (e10N e10Z
 (e10U 0x515767058634424561410332210964532810b8c8343ab2190855d40da550e0806e3112f0ca8460357483659843210aa2312b44a1180d511859e114c842f0886ec90a4603784237645832109ac09e815041502b20941882c068129) e10Z)
 (e10U 0xac2e90ca6e0ac6e6ac482602448210ae6c4208d19118572306146ec82ac3b1890234628561cc98051bb112eb264c8212604c65387214092c192a43b1081c600c51a1cc5409ad84b0ace260851b4236483751026b60cac30b81a146d04e1d8c950064701bc048314428b02146810c188) e10Z)
 (e10U 0x408854765265436233257321101406534872107110c2a4338901b3784515a05c08d9bc1330ec64208e1d819567120436fe81acbb10a01b7f216164c9d041c3098b072e4280e18327698541026060cabcb2109835004dd5a490c41a801ba0541032508a1a0450c2168) (e10N (e10N e10Z
 (e10U 0xaa6ca40e8a4c662c824468020f08c402a791c83847520163c0821c2a4930986690a9d4a040d931d04780d8112424c42c0831602c01a08a) e10Z)
 (e10U 0x1911c990d58450d49944c0808c422590540cac291530a642c8154086769451032b0a293ac18932055011a50dd94842ca8710a86ec2416441a876354102b260ce05504910a320b0218608460e9) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRRRLR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x38ba813b31a2a32128a189118083c1a28310d8f215e50d8054aef906ed0a648212d445867452031bb421c32ba09185e008dd9520c842f80390eac8642136c0d87654312096405e81444490934088a0c680d0109) e10Z)
 (e10U 0x31a2bb233b211b8a0291a82911888423298b813188159e14c410a2d40730c8460a31cd0359748210363448c2c99320846f13254ca1904238038c8e70a204d8c196385914028580ab24ab881942b04e614c990421581b8458118308a81143084c148) (e10N e10Z
 (e10U 0x54575346135464200321210543987210d061c32a4c0109e850c5d1a42084f40052ac8130247a0019685321790d1203e11504830a302a824449118320940ab) e10Z))
 (e10U 0x1a019c49210dd59518cc50148c8408421d94c90411540d0eca648028aa0587654321042b01cbab1a10822a42a5d58d0805152132eac8462085503796543210454493cb2a1900a2a245e59490c410a906cb3086420b84626598432015c230b3caa19082d310dd964d0841698470aec86420b881c8765432105a20d43b2a1900ad10665d5908c416882d2eac84602b441585674321042809bcb2921882d1039e59490c056881ab0ec684208500b98673241042803f0124460a8248621502e7) (e10N (e10N e10Z
 (e10U 0x7467462154653563042102310794132650cb0433cb192028e0c20e10dc985432e0558254124424c4284909a01a01a06a) e10Z)
 (e10U 0x2a3a0b31a209a29ab118829010824bc31890560289964ca1042a6098cb286300542845845932710abe13609444c0e02504a0a418816089) e10Z))
 (e10U 0x4f08d262ee8a2eca64c48a26086420090eca26408a60668754231042f02b2a43909821780e5e1944c8114a0d2f0a8462085d0595478213042e81bca329890229229e5950c8410b91292d0e246085c8384965312045225434aa19082171251a5e048c10b886ecb2864208a42c75496312042e14a43cb099021709619524c841148390a8d2624085c1947869132042e0ac3b2a190822803a1d950c840f401b0a8ec62407a00b4987613203d003e11484c0d02a0620642c7) (e10N (e10N (e10N e10Z
 (e10U 0x3b2b2a23180829202189a91084ac21b9086205216521cc84310161c04a11424889188450c20c80e04a) e10Z)
 (e10U 0x102aeec4a604ecc8664a82ca8064210eca864212250587654312091281bc329a108489215e194d048244906ed06a84212244576835412091221ba9c32108489095d4e19048244846e6ad0842122415735684120912099bab24108489034dd592048244817845213040cd02a064070188) e10Z)
 (e10U 0xf0ae8acec680ca828a46264642010aec86204f97016547012836e301caba08411b71415d24c60981f2094a87302c40f90344632985107c60e3b11c48a83e30698d5260409818328b0722c04be41586549107265a099b228cb8132d035d4e0641897c8174848914310a8244430c2188) (e10N (e10N e10Z
 (e10U 0x1d88c1955059118c04c914c84165a08500f0f943a050911412c4260680c80d00e02a) e10Z)
 (e10U 0x555465432416546321120332010795312640a68433cb190a8255a215da4c945028c094eb2642c8163446853764210b6a1c43213a89853106a5949d040eb70330c84e2a6134016956271403ace0ae05444a112320a0a1870046129) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRRRL : E19B.Tree :=
  e10N e10TRRRRRLL (e10U 0x20ab41b228b2a0281b99223ab1901108830ba9a148117909da150c84083c82e4ac902602ba0927546183015d02aa0bb19400f080e60d5085c08c30530ca864204398196438271022e8a429b490a00f044615c85a5007820b226e8c5004390369483721022e542c1cb09200f028561c4a5900781123268e4d004388373894512015c309bc248a900ae145524c9da0078086e272904c041c2923196587015c12990b4c2b80ae0645cd24a1808382b90520a41881901c2c6) e10TRRRRRLR

set_option maxRecDepth 100000 in
private def e10TRRRRRRL : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x736456360543421576543220110486527103bca44abc118b205e7119592085cc2eb04d0a842ce613a80e8365274019ba06e09414911838094128308260a9) e10Z)
 (e10U 0x2ba03a31bb2b1aa0118ab01910a0842bb21081c50c059e144090e27c072ad040e271350549758120374c48a3c992b08442131148e1d84227038e70b28204b941934897150284e0aba4b4081931404d258c55c821301b444a11238098214430c2148) (e10N e10Z
 (e10U 0xa2c826cc8a42860404a286112cea40279dc31986725013d0214e11484c103302a8248641442183804b) e10Z))
 (e10U 0x4607685563412416534253703102210976342510410834bb1a1280a08415e5518c4816a124f2a8c6204b50915786324103b43232c3a189020b189961d0c409058c30ec68a420b4c4c85734612059c2542b9a30812ce1261d9508c414008d0eca84602a004586475231042a1a42a3b18902a50ca151d8c40952862f0ac468209342678562340149a12c3aa3118827405a1d5188c053a02b0e8a6c420a800e87453620154006e41424a101b808c1502a7) (e10N (e10N e10Z
 (e10U 0x6556464346535214320032110974623051ca441b9ca930a065312a0e514058b0f8878450930424e0244889502a01a06a) e10Z)
 (e10U 0x8c26a8cc8a684eca64a604402210c8462ea139906956431702a7c82aa41bb10854716192149c4c28a894d0846ea214f40e8743265019c606e21444891138094128308260c9) e10Z))
 (e10U 0x2433c2a1a33a882939320aa1118898043b2a1908216c0a1d950c8050b602d2870e420854986498325104283232cc219081ac18996610c804d60c30b286e4206944a85943720134a24c2c921b8818611a16490dc04c308aca92e64206943265497320134a18b2949a38818609994a4d1c04c304b0a64ec8207d41a8532764013ea0cd8114428d02a086106207) (e10N (e10N (e10N e10Z
 (e10U 0xe82c488c6a68c2404266420a0ed0a4862182446769543201c1022caa439018e060ca194dd08430182d8152130418e025088948418b008a) e10Z)
 (e10U 0xac8b0e6c4ca08ac6e86e286424200f0c684a212a4867864531207f041cb3a1a900ca812618dd50842078710a8ec462102034867542130888194ba3298813170c61d58d0481ea0552e8c6a4031e42986572341092e1343b2a190830b08e1d8d50481a60352e86ca4031f0198763524109320b43b22990834604e1d90d4842280178854121418c42c0829a0208) e10Z)
 (e10U 0x6505634284563147375624321201087436215077f0932c239881301845d19404e09d24072ac86e204e290969541073277c42aa4993b083bd131224c9c541de0952d06a4802d40158973610425fa09c3b192a083bb035e54c98501718178258114304a81303084c168) (e10N (e10N e10Z
 (e10U 0xe864e2a464cae680ac8462020cf06a284188846968452301c8622bb242918864309a5ce14500b1104b8250524460c0aa0941c04a01608a) e10Z)
 (e10U 0x2a9bab1312a19b93289218020884b9923280d9b43251cc9814698a15268c40ea33a106694830215b5850b1ca9038a57d1158d609c052d5852490a2ce6139c0e67214850396606e414249101b808893031068109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRRRRR : E19B.Tree :=
 (e10N (e10N (e10N (e10N e10Z
 (e10U 0x656275343160376452054232110748326510b462641a3b10a85f50ca188d5d042e80390864ec2a14541a835276014a660cc29938b204f505a5509c184e5802b0a462ec812c80e842517603bba06e094848514310a8206520c2129) e10Z)
 (e10U 0x8a8ee862ceca60e64842c64a224012c86e4a212211485746210390c88cbb190a82446415a51cd484244150b0ec82407218a179623510488c44c2bb1a0814690a5961cc50097804b0aec62084cf0235683741025e00cac39b0a0146905561cd805099e0278450920c60c12c06801c188) (e10N e10Z
 (e10U 0xc2aac6c84068a864024218250528450c0a90981c04c08c1282600c) e10Z))
 (e10U 0x11d961114cdc1099d4d158c0884441d14e08581ac4248ea50260cd5e11794823150662512a1c13b083560b194dca4411a805286d2030a4c20264732856016aa0e34193c80aafd064d9c6025497182d90511223208510a38086128) (e10N (e10N e10Z
 (e10U 0xc8ac8e4ec04a8a64628062420ad306820597c61768243051cbc21b3941a280e5e095950a60c071f838ac49120638fc1a763281540c940b33918c22864a03a1d950c8430a80f8150924460a2250889a05111210a) e10Z)
 (e10U 0x19d94d158d4d5d0d9104884804194d0861c28740c64c2a900f43a05231645087a1d01cc2a190835706054e4a10582b80a46a5290c215c02c931860752a4803e81504309122862114248620e9) e10Z))
 (e10U 0x4ecacec86e4ca8c682e80a642a604210eca8406290e0397564203148681bca1b2908285261a5520840d3a922eb0c68420a10686598324104d23232cc2109825218a15d90c408dc0c2ed068a2408dc4a87654213045c21cb1c228902370aa5d59084c1170472c86ea2409bc1a8754621304d609e11504a0e02604301a1c7) (e10N (e10N (e10N e10Z
 (e10U 0xeaeac4a8c8ca4688620426200cf0a8462185046978524301c5e22baa49b0906340aa5915cc8070b02ba054109418c824884990418e008a) e10Z)
 (e10U 0x30b9b2b2a023320991a190812883a3410a984eb81a1891c540e7540b12ae6284137c868693415029b822e2150490e0248488c40e016089) e10Z)
 (e10U 0x748624753846337564521320102109674215307fe834b2390a81c0141655d88410d91206b2e8c2460d249269457120370648ac3b10821b3520d965c9040e05892cf0a628050304564795213081a192bb490a183fa09a19cd50841e68350c6ea8402f901975864013275209bb2c1a100b7a02d61d8c90418e00fc048510c28a8250701181e8) (e10N (e10N e10Z
 (e10U 0xca88a26c4a688a606404220ca906e4219cc29654387210ce40ce05484c106302a4260521142a08604b) e10Z)
 (e10U 0x2a391a3313a9a32809982128908492a1883b51440ca54d005dacf106a92e60c4370864758326410b8a263a990c320526039d48c618126081a648a300cf4280b135240786abe03e0944483113809412829062109) e10Z)))

set_option maxRecDepth 100000 in
private def e10TRRRRRR : E19B.Tree :=
  e10N e10TRRRRRRL (e10U 0x63927875143345674756653220142101085463720129b04c3b2a189012380e5591cc804a6a232eac6824048d037853624102aa4a3c2a3190093024660d499040aa919308a6c4024c0898765324101b24343b2992008ac2161d950c48059106eb0c6482054c646598321402843142bb219008d3186520c99440a20992b086c4024084976843152024023433a992008a611619d50c48079086e870c4a205103475486320120418cb2409a9012009a595c8d0045304b2cae682403c8238564723011dc0acaa3139808ee0361d950c8404f80f825412838094034366) e10TRRRRRRR

set_option maxRecDepth 100000 in
private def e10TRRRRR : E19B.Tree :=
  e10N e10TRRRRRL (e10U 0x30aab3c22283c2930a389991a931920803b21c10a80c8849521c8418c634072a8e6c4202fd28964732510158924b1c2100a8a9486594c9c5005ca152ea842c602750696213470513c82cbb29882109840d65d0d88405f990d2e864a202b0c469834201515260b49a938a00b9229e514858c04e90cd22468e0a2788579563104213041b241b92880b71518e0495c104888a8c70e4a202dc3436182570412212bb21c0a900b505a1d9490c404800fa054106320310322c6) e10TRRRRRR

set_option maxRecDepth 100000 in
private def e10TRRRR : E19B.Tree :=
  e10N e10TRRRRL (e10U 0x86af10a6c8ce864a68e506acc820e4042208d0a260e4176426458317020bb1232a190c3805b8194d908601c2e40a6a8c2410e172039865103270bac0caa41b89005d4a258d0a05c02e21528a65020e16d099456102780b881acc23990805d341a50e09c402e128926b0402e16c914965017280b842aa49c390085c1618e56009c42d8a46d2a0e3041704a4539780210b81c31acb840905c0d0d96421c842d858c8652ea201401c4623791500a00d2a194c083036065cd0a461801b02d04c6e320a1401525476109806c099b920cb4003603949d05a4201b01a506c2e12a1400b4386107590a003e2144288510c23c5) e10TRRRRR

set_option maxRecDepth 100000 in
private def e10TRRR : E19B.Tree :=
  e10N e10TRRRL (e10U 0xcae0caf126e10c82a6a48ce8a642c864242010ae8c64200a150857436210050a442ba1930802251215d0c8580112850ae86420c089418547632100509842a39b1080284a2151cc9840112490a8e642c00892285473210604490c2993a30802245214c9d0580112250a64e820c08911853247610044864299238b002242a14c91c41811212b0e8c64200a0d0587436210050642c3a1930802231161d0c858011184b0e86420c088c1584763210050582c239b1080282a1611cc984011148b08e642c0088a258473210604450ac193a30802225160c9d058011124b064e820c08891583247610044462c19238b002222960c91c41811112650ae8c2008854328574160044291942ba083022144ca151d84011098650a8e2c00884a32854710604424992c3a3080220d0c961d05801106464b0e820c0883132584761004416192c238b00220a8c9611c41811053c04c10c00e584) e10TRRRR

set_option maxRecDepth 100000 in
private def e10TRR : E19B.Tree :=
  e10N e10TRRL (e10U 0x4795854697354267165403208487651033212108754632100290c43aa311880148521d51884c00a4250ea8c4206052118765432100250643b2a189001282a1d950c408094130eca8264004a0687654130202502c3b2a081901280e5d590c8400a2512eac8462005124975642130028914bab210818144865d914c840092192ec8a62400490a97645310202484cbb22899001241a5d9144c080920b2ec8a206404903796543210028643cb2a1188014311e595084c00a184f2ca84206050c1794653210024463ca329890012229e5194c40809112f28ca26400488679465130202442bca32881901220e1d950c840098e10eca86420044688765423100223243b2a109801118a1d950840c088c32ec8a6420044589764523100222a4bb22909801114a5d914840c088a30eca864200344c87654312001a2543b2a188100d1261d9504c800688d0eca826040344587654103201a21bca3299080110e1e51948c4008868f28ca42600443279465210302218bc2b2190800d0b1e1590c48006854f0ac862040342978564132001a133c2b2098100d095e159040c80684730a8c64200341c98546312001a0d4c2a3188100d066615184c800682d30a8c26040341598546103201a09c3b2a190800c03a1d950c8040601b0eca860420300b87654032101803e8150320823) e10TRRR

set_option maxRecDepth 100000 in
private def e10TR : E19B.Tree :=
  e10N e10TRL (e10U 0x864f10e4126864eca80c48aea862c3006f0ac24210eca8642001e1887654231000f0a43b2a109800784a1d950840c03c230eca4862001e0c87652413000f0543b2920818078261d94850c003c0d0eca4280601e0587652104300f01c33aa190800654219d4d0840032910cea648200194486753214000ca1433a99082006506195d0c840032610cae684200192886573241000c92432b990a000648a195cc8410032430eca864200151887654231000a8a43b2a109800544a1d950840c02a230eca486200150c87652413000a8543b2920818054261d94850c002a0d0eca428060150587652104300a81b43aa1908006341a1d4d084003190d0ea64820018c468753214000c61343a99082006305a15d0c84003160d0ae68420018a868573241000c52342b990a0006289a15cc841003142f0ca864200149878654231000a4a3c32a1098005249e1950840c02922f0ca486200148c78652413000a453c3292081805225e194850c00290cf0ca428060148578652104300a41b2c3a1908005161961d08c40028a8cb0e842600145265874210300a28b2c392188005131961c904c002894cb0e482060144965872143000a2332c390a01805115961c8410c02886caf0864200143865784231000a1a32bc210980050c995e10840c02862caf0486200142c65782413000a1532bc120818050a595e0850c00284ccaf0428060142565782104300a11c3b2a19080040721d950c480020350eca86204010198765413200080b43b2a09810040561d95040c8020270eca286400100e87651430200806c3b28a01900402e1d94410c80200fc04c0a02) e10TRR

set_option maxRecDepth 100000 in
private def e10T : E19B.Tree :=
  e10N e10TL (e10U 0x86252f062508ceeca86425122ad2e08a0c68a2704010eca8642000a608764532100052843b21a9080029221d90c9440014890ec8642a000a4287643210500520c3a3299080028c21d18d4840014510e8c64a2000a248746321500051143a3190828028861d0d94840014310e86c4a2000a148743621500050943a1b10828028461d0c99440014190e864c2a000a0a87432610500504c3a190b2800281a1d0c858140140b0e86420ca00a03976543210004b04bb2299080025425d90d4840012912ec864a2000944976432150004a14bb2190828025065d194c840012612e8c6a42000928974632510004924ba3190a800248a5d18c8414012432e86ca420009189743625100048a4ba1b10a800244a5d0d88414012232e864ca200090c974326150004854ba1930828024265d0c859400120d2e8642c0a0090597432106500481bcb2a1908002381e5914c840011a0f2c86a420008c8796432510004623cb2190a8002309e590c841401182f28ca6420008b0794635210004543ca319288002291e518c854001144f28c6420a008a17943652100044c3ca1b1288002251e50d8854001124f286c420a00891794326510004463ca1930a8002229e50c9841401112f28642ca00088679432160500442bca19083280220e1d950c840008e10eca68420004688765324100023243b2990a000118a1d94c8410008c30ec6a8420004588763524100022a43b1a90a000114a1d8d48410008a30ec64a8200044c8763251400022543b1928820011261d8c855000088d0ec642a080044587632105400221c39b2a1080010e21cd949040008690e6ca42800043287365210400218c39b12a080010b21cd894500008550e6c4a2080042987362154000213439b10a820010961cd884150008470e64ca8200041c8732651400020d4399328820010661cc9855000082d0e64c2a080041587326105400209c3990b2a000103a1cc8594100081b0e642c0a80040b87321065400203f00c41) e10TR

set_option maxRecDepth 100000 in
private def e10start : List (ℕ × ℕ × ℕ) := [(7,0,434917935495),(11,0,434917970055),(13,0,434917971975),(14,0,434917972080),(19,0,434918461575),(21,0,434918463495),(22,0,434918463600),(25,0,434918490375),(26,0,434918490480),(28,0,434918491920),(35,0,434925342855),(37,0,434925344775),(38,0,434925344880),(41,0,434925371655),(42,0,434925371760),(44,0,434925373200),(49,0,434925740295),(50,0,434925740400),(52,0,434925741840),(56,0,434925761040),(67,0,435019714695),(69,0,435019716615),(70,0,435019716720),(73,0,435019743495),(74,0,435019743600),(76,0,435019745040),(81,0,435020112135),(82,0,435020112240),(84,0,435020113680),(88,0,435020132880),(97,0,435025027335),(98,0,435025027440),(100,0,435025028880),(104,0,435025048080),(112,0,435025293840),(131,0,436278005895),(133,0,436278007815),(134,0,436278007920),(137,0,436278034695),(138,0,436278034800),(140,0,436278036240),(145,0,436278403335),(146,0,436278403440),(148,0,436278404880),(152,0,436278424080),(161,0,436283318535),(162,0,436283318640),(164,0,436283320080),(168,0,436283339280),(176,0,436283585040),(193,0,436346233095),(194,0,436346233200),(196,0,436346234640),(200,0,436346253840),(208,0,436346499600),(224,0,436349448720),(259,0,452384133255),(261,0,452384135175),(262,0,452384135280),(265,0,452384162055),(266,0,452384162160),(268,0,452384163600),(273,0,452384530695),(274,0,452384530800),(276,0,452384532240),(280,0,452384551440),(289,0,452389445895),(290,0,452389446000),(292,0,452389447440),(296,0,452389466640),(304,0,452389712400),(321,0,452452360455),(322,0,452452360560),(324,0,452452362000),(328,0,452452381200),(336,0,452452626960),(352,0,452455576080),(385,0,453207335175),(386,0,453207335280),(388,0,453207336720),(392,0,453207355920),(400,0,453207601680),(416,0,453210550800),(448,0,453242008080),(515,0,645657661575),(517,0,645657663495),(518,0,645657663600),(521,0,645657690375),(522,0,645657690480),(524,0,645657691920),(529,0,645658059015),(530,0,645658059120),(532,0,645658060560),(536,0,645658079760),(545,0,645662974215),(546,0,645662974320),(548,0,645662975760),(552,0,645662994960),(560,0,645663240720),(577,0,645725888775),(578,0,645725888880),(580,0,645725890320),(584,0,645725909520),(592,0,645726155280),(608,0,645729104400),(641,0,646480863495),(642,0,646480863600),(644,0,646480865040),(648,0,646480884240),(656,0,646481130000),(672,0,646484079120),(704,0,646515536400),(769,0,654533927175),(770,0,654533927280),(772,0,654533928720),(776,0,654533947920),(784,0,654534193680),(800,0,654537142800),(832,0,654568600080),(896,0,654820258320)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLLLLL : e10TLLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLLLLLLL : e10TLLLLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLLLLR : e10TLLLLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLLLL : e10TLLLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLLLL
    exact E19B.Tree.all_node_of he10TLLLLLLL (by decide +kernel) he10TLLLLLLR
  have he10TLLLLLRL : e10TLLLLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLLLRR : e10TLLLLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLLLR : e10TLLLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLLLR
    exact E19B.Tree.all_node_of he10TLLLLLRL (by decide +kernel) he10TLLLLLRR
  unfold e10TLLLLL
  exact E19B.Tree.all_node_of he10TLLLLLL (by decide +kernel) he10TLLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLLLLR : e10TLLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLLLLRLL : e10TLLLLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLLRLR : e10TLLLLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLLRL : e10TLLLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLLRL
    exact E19B.Tree.all_node_of he10TLLLLRLL (by decide +kernel) he10TLLLLRLR
  have he10TLLLLRRL : e10TLLLLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLLRRR : e10TLLLLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLLRR : e10TLLLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLLRR
    exact E19B.Tree.all_node_of he10TLLLLRRL (by decide +kernel) he10TLLLLRRR
  unfold e10TLLLLR
  exact E19B.Tree.all_node_of he10TLLLLRL (by decide +kernel) he10TLLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLLLRL : e10TLLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLLLRLLL : e10TLLLRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLRLLR : e10TLLLRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLRLL : e10TLLLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLRLL
    exact E19B.Tree.all_node_of he10TLLLRLLL (by decide +kernel) he10TLLLRLLR
  have he10TLLLRLRL : e10TLLLRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLRLRR : e10TLLLRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLRLR : e10TLLLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLRLR
    exact E19B.Tree.all_node_of he10TLLLRLRL (by decide +kernel) he10TLLLRLRR
  unfold e10TLLLRL
  exact E19B.Tree.all_node_of he10TLLLRLL (by decide +kernel) he10TLLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLLLRR : e10TLLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLLLRRLL : e10TLLLRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLRRLR : e10TLLLRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLRRL : e10TLLLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLRRL
    exact E19B.Tree.all_node_of he10TLLLRRLL (by decide +kernel) he10TLLLRRLR
  have he10TLLLRRRL : e10TLLLRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLRRRR : e10TLLLRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLLRRR : e10TLLLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLRRR
    exact E19B.Tree.all_node_of he10TLLLRRRL (by decide +kernel) he10TLLLRRRR
  unfold e10TLLLRR
  exact E19B.Tree.all_node_of he10TLLLRRL (by decide +kernel) he10TLLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLLRLL : e10TLLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLLRLLLL : e10TLLRLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRLLLR : e10TLLRLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRLLL : e10TLLRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRLLL
    exact E19B.Tree.all_node_of he10TLLRLLLL (by decide +kernel) he10TLLRLLLR
  have he10TLLRLLRL : e10TLLRLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRLLRR : e10TLLRLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRLLR : e10TLLRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRLLR
    exact E19B.Tree.all_node_of he10TLLRLLRL (by decide +kernel) he10TLLRLLRR
  unfold e10TLLRLL
  exact E19B.Tree.all_node_of he10TLLRLLL (by decide +kernel) he10TLLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLLRLR : e10TLLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLLRLRLL : e10TLLRLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRLRLR : e10TLLRLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRLRL : e10TLLRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRLRL
    exact E19B.Tree.all_node_of he10TLLRLRLL (by decide +kernel) he10TLLRLRLR
  have he10TLLRLRRL : e10TLLRLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRLRRR : e10TLLRLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRLRR : e10TLLRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRLRR
    exact E19B.Tree.all_node_of he10TLLRLRRL (by decide +kernel) he10TLLRLRRR
  unfold e10TLLRLR
  exact E19B.Tree.all_node_of he10TLLRLRL (by decide +kernel) he10TLLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLLRRL : e10TLLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLLRRLLL : e10TLLRRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRRLLR : e10TLLRRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRRLL : e10TLLRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRRLL
    exact E19B.Tree.all_node_of he10TLLRRLLL (by decide +kernel) he10TLLRRLLR
  have he10TLLRRLRL : e10TLLRRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRRLRR : e10TLLRRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRRLR : e10TLLRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRRLR
    exact E19B.Tree.all_node_of he10TLLRRLRL (by decide +kernel) he10TLLRRLRR
  unfold e10TLLRRL
  exact E19B.Tree.all_node_of he10TLLRRLL (by decide +kernel) he10TLLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLLRRR : e10TLLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLLRRRLL : e10TLLRRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRRRLR : e10TLLRRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRRRL : e10TLLRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRRRL
    exact E19B.Tree.all_node_of he10TLLRRRLL (by decide +kernel) he10TLLRRRLR
  have he10TLLRRRRL : e10TLLRRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRRRRR : e10TLLRRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLLRRRR : e10TLLRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRRRR
    exact E19B.Tree.all_node_of he10TLLRRRRL (by decide +kernel) he10TLLRRRRR
  unfold e10TLLRRR
  exact E19B.Tree.all_node_of he10TLLRRRL (by decide +kernel) he10TLLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLRLLL : e10TLRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLRLLLLL : e10TLRLLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLLLLR : e10TLRLLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLLLL : e10TLRLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLLLL
    exact E19B.Tree.all_node_of he10TLRLLLLL (by decide +kernel) he10TLRLLLLR
  have he10TLRLLLRL : e10TLRLLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLLLRR : e10TLRLLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLLLR : e10TLRLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLLLR
    exact E19B.Tree.all_node_of he10TLRLLLRL (by decide +kernel) he10TLRLLLRR
  unfold e10TLRLLL
  exact E19B.Tree.all_node_of he10TLRLLLL (by decide +kernel) he10TLRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLRLLR : e10TLRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLRLLRLL : e10TLRLLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLLRLR : e10TLRLLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLLRL : e10TLRLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLLRL
    exact E19B.Tree.all_node_of he10TLRLLRLL (by decide +kernel) he10TLRLLRLR
  have he10TLRLLRRL : e10TLRLLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLLRRR : e10TLRLLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLLRR : e10TLRLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLLRR
    exact E19B.Tree.all_node_of he10TLRLLRRL (by decide +kernel) he10TLRLLRRR
  unfold e10TLRLLR
  exact E19B.Tree.all_node_of he10TLRLLRL (by decide +kernel) he10TLRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLRLRL : e10TLRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLRLRLLL : e10TLRLRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLRLLR : e10TLRLRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLRLL : e10TLRLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLRLL
    exact E19B.Tree.all_node_of he10TLRLRLLL (by decide +kernel) he10TLRLRLLR
  have he10TLRLRLRL : e10TLRLRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLRLRR : e10TLRLRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLRLR : e10TLRLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLRLR
    exact E19B.Tree.all_node_of he10TLRLRLRL (by decide +kernel) he10TLRLRLRR
  unfold e10TLRLRL
  exact E19B.Tree.all_node_of he10TLRLRLL (by decide +kernel) he10TLRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLRLRR : e10TLRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLRLRRLL : e10TLRLRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLRRLR : e10TLRLRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLRRL : e10TLRLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLRRL
    exact E19B.Tree.all_node_of he10TLRLRRLL (by decide +kernel) he10TLRLRRLR
  have he10TLRLRRRL : e10TLRLRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLRRRR : e10TLRLRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRLRRR : e10TLRLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLRRR
    exact E19B.Tree.all_node_of he10TLRLRRRL (by decide +kernel) he10TLRLRRRR
  unfold e10TLRLRR
  exact E19B.Tree.all_node_of he10TLRLRRL (by decide +kernel) he10TLRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLRRLL : e10TLRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLRRLLLL : e10TLRRLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRLLLR : e10TLRRLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRLLL : e10TLRRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRLLL
    exact E19B.Tree.all_node_of he10TLRRLLLL (by decide +kernel) he10TLRRLLLR
  have he10TLRRLLRL : e10TLRRLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRLLRR : e10TLRRLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRLLR : e10TLRRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRLLR
    exact E19B.Tree.all_node_of he10TLRRLLRL (by decide +kernel) he10TLRRLLRR
  unfold e10TLRRLL
  exact E19B.Tree.all_node_of he10TLRRLLL (by decide +kernel) he10TLRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLRRLR : e10TLRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLRRLRLL : e10TLRRLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRLRLR : e10TLRRLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRLRL : e10TLRRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRLRL
    exact E19B.Tree.all_node_of he10TLRRLRLL (by decide +kernel) he10TLRRLRLR
  have he10TLRRLRRL : e10TLRRLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRLRRR : e10TLRRLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRLRR : e10TLRRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRLRR
    exact E19B.Tree.all_node_of he10TLRRLRRL (by decide +kernel) he10TLRRLRRR
  unfold e10TLRRLR
  exact E19B.Tree.all_node_of he10TLRRLRL (by decide +kernel) he10TLRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLRRRL : e10TLRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLRRRLLL : e10TLRRRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRRLLR : e10TLRRRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRRLL : e10TLRRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRRLL
    exact E19B.Tree.all_node_of he10TLRRRLLL (by decide +kernel) he10TLRRRLLR
  have he10TLRRRLRL : e10TLRRRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRRLRR : e10TLRRRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRRLR : e10TLRRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRRLR
    exact E19B.Tree.all_node_of he10TLRRRLRL (by decide +kernel) he10TLRRRLRR
  unfold e10TLRRRL
  exact E19B.Tree.all_node_of he10TLRRRLL (by decide +kernel) he10TLRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TLRRRR : e10TLRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLRRRRLL : e10TLRRRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRRRLR : e10TLRRRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRRRL : e10TLRRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRRRL
    exact E19B.Tree.all_node_of he10TLRRRRLL (by decide +kernel) he10TLRRRRLR
  have he10TLRRRRRL : e10TLRRRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRRRRR : e10TLRRRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TLRRRRR : e10TLRRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRRRR
    exact E19B.Tree.all_node_of he10TLRRRRRL (by decide +kernel) he10TLRRRRRR
  unfold e10TLRRRR
  exact E19B.Tree.all_node_of he10TLRRRRL (by decide +kernel) he10TLRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRLLLL : e10TRLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRLLLLLL : e10TRLLLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLLLLR : e10TRLLLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLLLL : e10TRLLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLLLL
    exact E19B.Tree.all_node_of he10TRLLLLLL (by decide +kernel) he10TRLLLLLR
  have he10TRLLLLRL : e10TRLLLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLLLRR : e10TRLLLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLLLR : e10TRLLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLLLR
    exact E19B.Tree.all_node_of he10TRLLLLRL (by decide +kernel) he10TRLLLLRR
  unfold e10TRLLLL
  exact E19B.Tree.all_node_of he10TRLLLLL (by decide +kernel) he10TRLLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRLLLR : e10TRLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRLLLRLL : e10TRLLLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLLRLR : e10TRLLLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLLRL : e10TRLLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLLRL
    exact E19B.Tree.all_node_of he10TRLLLRLL (by decide +kernel) he10TRLLLRLR
  have he10TRLLLRRL : e10TRLLLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLLRRR : e10TRLLLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLLRR : e10TRLLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLLRR
    exact E19B.Tree.all_node_of he10TRLLLRRL (by decide +kernel) he10TRLLLRRR
  unfold e10TRLLLR
  exact E19B.Tree.all_node_of he10TRLLLRL (by decide +kernel) he10TRLLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRLLRL : e10TRLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRLLRLLL : e10TRLLRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLRLLR : e10TRLLRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLRLL : e10TRLLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLRLL
    exact E19B.Tree.all_node_of he10TRLLRLLL (by decide +kernel) he10TRLLRLLR
  have he10TRLLRLRL : e10TRLLRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLRLRR : e10TRLLRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLRLR : e10TRLLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLRLR
    exact E19B.Tree.all_node_of he10TRLLRLRL (by decide +kernel) he10TRLLRLRR
  unfold e10TRLLRL
  exact E19B.Tree.all_node_of he10TRLLRLL (by decide +kernel) he10TRLLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRLLRR : e10TRLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRLLRRLL : e10TRLLRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLRRLR : e10TRLLRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLRRL : e10TRLLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLRRL
    exact E19B.Tree.all_node_of he10TRLLRRLL (by decide +kernel) he10TRLLRRLR
  have he10TRLLRRRL : e10TRLLRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLRRRR : e10TRLLRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLLRRR : e10TRLLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLRRR
    exact E19B.Tree.all_node_of he10TRLLRRRL (by decide +kernel) he10TRLLRRRR
  unfold e10TRLLRR
  exact E19B.Tree.all_node_of he10TRLLRRL (by decide +kernel) he10TRLLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRLRLL : e10TRLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRLRLLLL : e10TRLRLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRLLLR : e10TRLRLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRLLL : e10TRLRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRLLL
    exact E19B.Tree.all_node_of he10TRLRLLLL (by decide +kernel) he10TRLRLLLR
  have he10TRLRLLRL : e10TRLRLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRLLRR : e10TRLRLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRLLR : e10TRLRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRLLR
    exact E19B.Tree.all_node_of he10TRLRLLRL (by decide +kernel) he10TRLRLLRR
  unfold e10TRLRLL
  exact E19B.Tree.all_node_of he10TRLRLLL (by decide +kernel) he10TRLRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRLRLR : e10TRLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRLRLRLL : e10TRLRLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRLRLR : e10TRLRLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRLRL : e10TRLRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRLRL
    exact E19B.Tree.all_node_of he10TRLRLRLL (by decide +kernel) he10TRLRLRLR
  have he10TRLRLRRL : e10TRLRLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRLRRR : e10TRLRLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRLRR : e10TRLRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRLRR
    exact E19B.Tree.all_node_of he10TRLRLRRL (by decide +kernel) he10TRLRLRRR
  unfold e10TRLRLR
  exact E19B.Tree.all_node_of he10TRLRLRL (by decide +kernel) he10TRLRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRLRRL : e10TRLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRLRRLLL : e10TRLRRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRRLLR : e10TRLRRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRRLL : e10TRLRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRRLL
    exact E19B.Tree.all_node_of he10TRLRRLLL (by decide +kernel) he10TRLRRLLR
  have he10TRLRRLRL : e10TRLRRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRRLRR : e10TRLRRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRRLR : e10TRLRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRRLR
    exact E19B.Tree.all_node_of he10TRLRRLRL (by decide +kernel) he10TRLRRLRR
  unfold e10TRLRRL
  exact E19B.Tree.all_node_of he10TRLRRLL (by decide +kernel) he10TRLRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRLRRR : e10TRLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRLRRRLL : e10TRLRRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRRRLR : e10TRLRRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRRRL : e10TRLRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRRRL
    exact E19B.Tree.all_node_of he10TRLRRRLL (by decide +kernel) he10TRLRRRLR
  have he10TRLRRRRL : e10TRLRRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRRRRR : e10TRLRRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRLRRRR : e10TRLRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRRRR
    exact E19B.Tree.all_node_of he10TRLRRRRL (by decide +kernel) he10TRLRRRRR
  unfold e10TRLRRR
  exact E19B.Tree.all_node_of he10TRLRRRL (by decide +kernel) he10TRLRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRRLLL : e10TRRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRRLLLLL : e10TRRLLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLLLLR : e10TRRLLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLLLL : e10TRRLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLLLL
    exact E19B.Tree.all_node_of he10TRRLLLLL (by decide +kernel) he10TRRLLLLR
  have he10TRRLLLRL : e10TRRLLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLLLRR : e10TRRLLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLLLR : e10TRRLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLLLR
    exact E19B.Tree.all_node_of he10TRRLLLRL (by decide +kernel) he10TRRLLLRR
  unfold e10TRRLLL
  exact E19B.Tree.all_node_of he10TRRLLLL (by decide +kernel) he10TRRLLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRRLLR : e10TRRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRRLLRLL : e10TRRLLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLLRLR : e10TRRLLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLLRL : e10TRRLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLLRL
    exact E19B.Tree.all_node_of he10TRRLLRLL (by decide +kernel) he10TRRLLRLR
  have he10TRRLLRRL : e10TRRLLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLLRRR : e10TRRLLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLLRR : e10TRRLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLLRR
    exact E19B.Tree.all_node_of he10TRRLLRRL (by decide +kernel) he10TRRLLRRR
  unfold e10TRRLLR
  exact E19B.Tree.all_node_of he10TRRLLRL (by decide +kernel) he10TRRLLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRRLRL : e10TRRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRRLRLLL : e10TRRLRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLRLLR : e10TRRLRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLRLL : e10TRRLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLRLL
    exact E19B.Tree.all_node_of he10TRRLRLLL (by decide +kernel) he10TRRLRLLR
  have he10TRRLRLRL : e10TRRLRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLRLRR : e10TRRLRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLRLR : e10TRRLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLRLR
    exact E19B.Tree.all_node_of he10TRRLRLRL (by decide +kernel) he10TRRLRLRR
  unfold e10TRRLRL
  exact E19B.Tree.all_node_of he10TRRLRLL (by decide +kernel) he10TRRLRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRRLRR : e10TRRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRRLRRLL : e10TRRLRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLRRLR : e10TRRLRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLRRL : e10TRRLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLRRL
    exact E19B.Tree.all_node_of he10TRRLRRLL (by decide +kernel) he10TRRLRRLR
  have he10TRRLRRRL : e10TRRLRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLRRRR : e10TRRLRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRLRRR : e10TRRLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLRRR
    exact E19B.Tree.all_node_of he10TRRLRRRL (by decide +kernel) he10TRRLRRRR
  unfold e10TRRLRR
  exact E19B.Tree.all_node_of he10TRRLRRL (by decide +kernel) he10TRRLRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRRRLL : e10TRRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRRRLLLL : e10TRRRLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRLLLR : e10TRRRLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRLLL : e10TRRRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRLLL
    exact E19B.Tree.all_node_of he10TRRRLLLL (by decide +kernel) he10TRRRLLLR
  have he10TRRRLLRL : e10TRRRLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRLLRR : e10TRRRLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRLLR : e10TRRRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRLLR
    exact E19B.Tree.all_node_of he10TRRRLLRL (by decide +kernel) he10TRRRLLRR
  unfold e10TRRRLL
  exact E19B.Tree.all_node_of he10TRRRLLL (by decide +kernel) he10TRRRLLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRRRLR : e10TRRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRRRLRLL : e10TRRRLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRLRLR : e10TRRRLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRLRL : e10TRRRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRLRL
    exact E19B.Tree.all_node_of he10TRRRLRLL (by decide +kernel) he10TRRRLRLR
  have he10TRRRLRRL : e10TRRRLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRLRRR : e10TRRRLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRLRR : e10TRRRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRLRR
    exact E19B.Tree.all_node_of he10TRRRLRRL (by decide +kernel) he10TRRRLRRR
  unfold e10TRRRLR
  exact E19B.Tree.all_node_of he10TRRRLRL (by decide +kernel) he10TRRRLRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRRRRL : e10TRRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRRRRLLL : e10TRRRRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRRLLR : e10TRRRRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRRLL : e10TRRRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRRLL
    exact E19B.Tree.all_node_of he10TRRRRLLL (by decide +kernel) he10TRRRRLLR
  have he10TRRRRLRL : e10TRRRRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRRLRR : e10TRRRRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRRLR : e10TRRRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRRLR
    exact E19B.Tree.all_node_of he10TRRRRLRL (by decide +kernel) he10TRRRRLRR
  unfold e10TRRRRL
  exact E19B.Tree.all_node_of he10TRRRRLL (by decide +kernel) he10TRRRRLR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem he10TRRRRR : e10TRRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TRRRRRLL : e10TRRRRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRRRLR : e10TRRRRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRRRL : e10TRRRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRRRL
    exact E19B.Tree.all_node_of he10TRRRRRLL (by decide +kernel) he10TRRRRRLR
  have he10TRRRRRRL : e10TRRRRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRRRRR : e10TRRRRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by decide +kernel
  have he10TRRRRRR : e10TRRRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRRRR
    exact E19B.Tree.all_node_of he10TRRRRRRL (by decide +kernel) he10TRRRRRRR
  unfold e10TRRRRR
  exact E19B.Tree.all_node_of he10TRRRRRL (by decide +kernel) he10TRRRRRR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e10T : e10T.all (E19B.rowQ 10 3 3 3 e10T) = true := by
  have he10TLLLL : e10TLLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLL
    exact E19B.Tree.all_node_of he10TLLLLL (by decide +kernel) he10TLLLLR
  have he10TLLLR : e10TLLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLLR
    exact E19B.Tree.all_node_of he10TLLLRL (by decide +kernel) he10TLLLRR
  have he10TLLL : e10TLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLL
    exact E19B.Tree.all_node_of he10TLLLL (by decide +kernel) he10TLLLR
  have he10TLLRL : e10TLLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRL
    exact E19B.Tree.all_node_of he10TLLRLL (by decide +kernel) he10TLLRLR
  have he10TLLRR : e10TLLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLRR
    exact E19B.Tree.all_node_of he10TLLRRL (by decide +kernel) he10TLLRRR
  have he10TLLR : e10TLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLLR
    exact E19B.Tree.all_node_of he10TLLRL (by decide +kernel) he10TLLRR
  have he10TLL : e10TLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLL
    exact E19B.Tree.all_node_of he10TLLL (by decide +kernel) he10TLLR
  have he10TLRLL : e10TLRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLL
    exact E19B.Tree.all_node_of he10TLRLLL (by decide +kernel) he10TLRLLR
  have he10TLRLR : e10TLRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRLR
    exact E19B.Tree.all_node_of he10TLRLRL (by decide +kernel) he10TLRLRR
  have he10TLRL : e10TLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRL
    exact E19B.Tree.all_node_of he10TLRLL (by decide +kernel) he10TLRLR
  have he10TLRRL : e10TLRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRL
    exact E19B.Tree.all_node_of he10TLRRLL (by decide +kernel) he10TLRRLR
  have he10TLRRR : e10TLRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRRR
    exact E19B.Tree.all_node_of he10TLRRRL (by decide +kernel) he10TLRRRR
  have he10TLRR : e10TLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLRR
    exact E19B.Tree.all_node_of he10TLRRL (by decide +kernel) he10TLRRR
  have he10TLR : e10TLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TLR
    exact E19B.Tree.all_node_of he10TLRL (by decide +kernel) he10TLRR
  have he10TL : e10TL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TL
    exact E19B.Tree.all_node_of he10TLL (by decide +kernel) he10TLR
  have he10TRLLL : e10TRLLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLL
    exact E19B.Tree.all_node_of he10TRLLLL (by decide +kernel) he10TRLLLR
  have he10TRLLR : e10TRLLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLLR
    exact E19B.Tree.all_node_of he10TRLLRL (by decide +kernel) he10TRLLRR
  have he10TRLL : e10TRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLL
    exact E19B.Tree.all_node_of he10TRLLL (by decide +kernel) he10TRLLR
  have he10TRLRL : e10TRLRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRL
    exact E19B.Tree.all_node_of he10TRLRLL (by decide +kernel) he10TRLRLR
  have he10TRLRR : e10TRLRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLRR
    exact E19B.Tree.all_node_of he10TRLRRL (by decide +kernel) he10TRLRRR
  have he10TRLR : e10TRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRLR
    exact E19B.Tree.all_node_of he10TRLRL (by decide +kernel) he10TRLRR
  have he10TRL : e10TRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRL
    exact E19B.Tree.all_node_of he10TRLL (by decide +kernel) he10TRLR
  have he10TRRLL : e10TRRLL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLL
    exact E19B.Tree.all_node_of he10TRRLLL (by decide +kernel) he10TRRLLR
  have he10TRRLR : e10TRRLR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRLR
    exact E19B.Tree.all_node_of he10TRRLRL (by decide +kernel) he10TRRLRR
  have he10TRRL : e10TRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRL
    exact E19B.Tree.all_node_of he10TRRLL (by decide +kernel) he10TRRLR
  have he10TRRRL : e10TRRRL.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRL
    exact E19B.Tree.all_node_of he10TRRRLL (by decide +kernel) he10TRRRLR
  have he10TRRRR : e10TRRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRRR
    exact E19B.Tree.all_node_of he10TRRRRL (by decide +kernel) he10TRRRRR
  have he10TRRR : e10TRRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRRR
    exact E19B.Tree.all_node_of he10TRRRL (by decide +kernel) he10TRRRR
  have he10TRR : e10TRR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TRR
    exact E19B.Tree.all_node_of he10TRRL (by decide +kernel) he10TRRR
  have he10TR : e10TR.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10TR
    exact E19B.Tree.all_node_of he10TRL (by decide +kernel) he10TRR
  have he10T : e10T.all (E19B.rowQ 10 3 3 3 e10T) = true := by
    unfold e10T
    exact E19B.Tree.all_node_of he10TL (by decide +kernel) he10TR
  exact he10T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e10start : E19B.startQ 10 3 e10T e10start = true := by
  decide +kernel


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro L hsize hlin _ _ _ hL3 hle3
  have hne : (L.filter fun b => 3 ≤ b.card).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A0, hA0f⟩ := hne
  obtain ⟨hA0, hA0_3⟩ := Finset.mem_filter.mp hA0f
  have hA0_eq : A0.card = 3 := le_antisymm (hle3 A0 hA0) hA0_3
  refine E19B.solve2 (n := 10) (K := 3) (L1 := 3) (H1 := 3) (M := 3)
    (by decide) (by decide) (by decide) e10T e10start chk_e10T chk_e10start
    L hsize hlin A0 hA0 hA0_eq (fun A hA _ _ => hle3 A hA) ?_
  by_cases h1 : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
  · obtain ⟨A1, hA1, hne1, h3⟩ := h1
    exact Or.inl ⟨A1, hA1, hne1, h3, hle3 A1 hA1⟩
  · push_neg at h1
    exact Or.inr h1
