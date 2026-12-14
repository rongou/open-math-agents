import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1


/-!
Step H1 of reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1: a complete linear space on n in {8, 9}
points with all lines of size at most n - 4 has a proper colouring of its intersecting lines with n
colours.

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

private abbrev e8k3N := E19B.Tree.node

private abbrev e8k3Z := E19B.Tree.leaf

private abbrev e8k3U := E19B.unpack 8 5

set_option maxRecDepth 100000 in
private def e8k3TL : E19B.Tree :=
 (e8k3N (e8k3N (e8k3N (e8k3N e8k3Z
 (e8k3U 0x8ac66a428a84242600e842a615466452130a21a39289854a919448c2847914924e01a085) e8k3Z)
 (e8k3U 0x5464624353265113120064315207c33218a813e15d0d4481e94e86a204f49427531070e2b9218834395c90c05a1ba150c8260e4) (e8k3N e8k3Z
 (e8k3U 0x2513542343211007564102d0c9b290a0704d8c9504381b91610cc2a854066) e8k3Z))
 (e8k3U 0x8c66a48cc8a642a8642200e6c482075473621403a939b10821d45cc99040e98e64c28074a73261043a49bb12081cd0dd88500e646ec420873137264103961b930a01ca8dc98410e53c1300e183) (e8k3N (e8k3N e8k3Z
 (e8k3U 0xec84a8a62462086420ca648219266532410c12b2a1908548d8d50843234c6a84218196452310a89ba12988542dc90d442a0f855128e098105) e8k3Z)
 (e8k3U 0x80c8ca8a042266486420a864c2138654326019c2b2a19083a0dd0d8842694e86c4033497542310721a3b19084cc91d8c806662ae48620e234275310709922b988382d914dc41c0fa150c838184) (e8k3N e8k3Z
 (e8k3U 0x28a4246a864201854930d0a8641a007) e8k3Z)))
 (e8k3U 0x4ca68a48c6826a42c8a4200086c42a04924362105248a1930a812290c984149128642ca04864321605242b2908218e0dcd885408a4e6c420a451732615022539930829125cc8594088ce642c0a44575210431a19bb10a810c8dd884148626e4c2a042a37261052149b90b281098dc8581484aae4208632310765431898833aa18c2c4195d0c60fc038302) (e8k3N (e8k3N (e8k3N e8k3Z
 (e8k3U 0x5205445313421320105641320a933b0a18154955d0c086e46a6c842181c7452301b8ab2129885c39950c84280f895124e0920e5) e8k3Z)
 (e8k3U 0x1a821a99320a9892108032992084a1994c9005f0a64ca082f8374361028a4b9aa090410d1d8c40a2626e8a241023547321080aa29b9084035950c841a0fa150c834144) (e8k3N e8k3Z
 (e8k3U 0x2ca4a28406a86420ca86421d0e6543210d86ab218906c2dd904c8360f854930d0a864086) e8k3Z))
 (e8k3U 0x653364326514040235121065324106433299200b215950c841506ea68420c4a7534201624baa1188290d5d0c841864ae86402c315724310511b2a19082c71950c841234ca86402919754231048b3aa1180a455950c840e26ae4862090e5724301486ab1a1081c2dd8c9040e0fa150c8263) (e8k3N (e8k3N e8k3Z
 (e8k3U 0x2a1a91a08919208029b20906c698d50843433855128e09846046) e8k3Z)
 (e8k3U 0x218a29992aa19100883a1b08151251d8c40a863a150c8340e045) (e8k3N e8k3Z
 (e8k3U 0xa8c264ca86421854930d0a8641c007) e8k3Z))))

set_option maxRecDepth 100000 in
private def e8k3TR : E19B.Tree :=
 (e8k3N (e8k3N (e8k3N (e8k3N e8k3Z
 (e8k3U 0xcd40c5115088c80441d0858c2e8ce4280a74434726103b94938821ad08d518c842c27c1150ab0680a5) e8k3Z)
 (e8k3U 0x6ac8a646a4682084022064820cb0837421605822a3930a840a8c9d9442038842ea60d0e2415703686b0a2839b42c59014dda0f9148a462104) (e8k3N e8k3Z
 (e8k3U 0xa6240a2648086420c64a821b0e2765401d86b2a1908682dd508c4340f854930d0a862086) e8k3Z))
 (e8k3U 0x8ac8a4a8640c62426a8200c820a46a856410253541ba29081a945d09440d4928ea4620934475213049923298811cc51c94c412588e4a26092a4635102394bb082991c95d840d48e46c6a48208156352140409b192a0820358c94501017c1308c203) (e8k3N (e8k3N e8k3Z
 (e8k3U 0xd0551508c8804c4149d0c43439895124e0920e026) e8k3Z)
 (e8k3U 0x155085594d108004cc8419504c8268cca8462114564521308a1ab218904ca9590c8422528ca2461123546321098e2a3189044651584c8222aca8642120e6543210786b2298903c2d1944c81e0f914924e01a4) (e8k3N e8k3Z
 (e8k3U 0x48d50cc8408418d50843c0fc12518a8926254027) e8k3Z)))
 (e8k3U 0x4caea84c64a80ca462802620ca864206866543201342b2a18109a0d914c840aa8c8a624055264531022a8b21a908153190d4480a94c86a204549654321022332a19009115950c0848868ca64205344653120299232988114c518d4840a588c6a24052a4635102294ab219081099590c80484aac86042423436521020b21b290090550d9408482686ac42040e4356201206a1ab010902d950c84060fc130382) (e8k3N (e8k3N (e8k3N e8k3Z
 (e8k3U 0x2290a291b209990803211a885d15890c542e868c4a6217292641350b91a1328985c6491854c2e2b914924e01c0c5) e8k3Z)
 (e8k3U 0x5415356514030224213074251308a53a12881c5251d484c22648ea4207131654321070e1932820bc68c994051e32c6a2841016635140280a9b0aa104038d85500a01ba15106c8164) (e8k3N e8k3Z
 (e8k3U 0x48682462864021854930d0a86216007) e8k3Z))
 (e8k3U 0x6a826c068ca648ca042420c6a4820c546352140629322988129458c95041898c64a280c4a6435102524b20829929159040d494866ca4820c343652140619232988128c4d8950418586c4a280c2a4635102514a30829928951840d4944620c8a64a151064352509882329928344118d49417c1310c283) (e8k3N (e8k3N e8k3Z
 (e8k3U 0x1aa0a920198091082390b28709909d841783361150ad0a886046) e8k3Z)
 (e8k3U 0x884c8a6c22a6464020e86c42154a7436201aa4a3b190854c91d8c806a63a15106c838085) (e8k3N e8k3Z
 (e8k3U 0x240606426421914528c8a252340e008) e8k3Z))))

set_option maxRecDepth 100000 in
private def e8k3T : E19B.Tree :=
  e8k3N e8k3TL (e8k3U 0x248ac4e28aa8642c068a26c400ca86420298654231014a32a10980a49950840c522ca4862028c652413014532920818a2594850c050cca428062856521043141baa19080961d508c404a8ea842602527542103128ba921880931d4904c0494ea4820624975214301233a90a018915d48410c486ae86420238574231011a2ba109808c95d0840c462ae4862022c57241301152b9208188a55c850c044cae428062255721043111b2a19080471950c480234ca86204119654132008b32a0981045595040c8226ca2864010e6514302086b28a019042d94410c820fc0501) e8k3TR

set_option maxRecDepth 100000 in
private def e8k3start : List (ℕ × ℕ × ℕ) := [(7,0,1126238053),(11,0,1126264933),(13,0,1126266373),(14,0,1126266448),(19,0,1126633573),(21,0,1126635013),(22,0,1126635088),(25,0,1126654213),(26,0,1126654288),(28,0,1126655248),(35,0,1131548773),(37,0,1131550213),(38,0,1131550288),(41,0,1131569413),(42,0,1131569488),(44,0,1131570448),(49,0,1131815173),(50,0,1131815248),(52,0,1131816208),(56,0,1131827728),(67,0,1194463333),(69,0,1194464773),(70,0,1194464848),(73,0,1194483973),(74,0,1194484048),(76,0,1194485008),(81,0,1194729733),(82,0,1194729808),(84,0,1194730768),(88,0,1194742288),(97,0,1197678853),(98,0,1197678928),(100,0,1197679888),(104,0,1197691408),(112,0,1197814288),(131,0,1949438053),(133,0,1949439493),(134,0,1949439568),(137,0,1949458693),(138,0,1949458768),(140,0,1949459728),(145,0,1949704453),(146,0,1949704528),(148,0,1949705488),(152,0,1949717008),(161,0,1952653573),(162,0,1952653648),(164,0,1952654608),(168,0,1952666128),(176,0,1952789008),(193,0,1984110853),(194,0,1984110928),(196,0,1984111888),(200,0,1984123408),(208,0,1984246288),(224,0,1985229328)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e8k3T : e8k3T.all (E19B.rowQ 8 3 3 3 e8k3T) = true := by
  have he8k3TL : e8k3TL.all (E19B.rowQ 8 3 3 3 e8k3T) = true := by decide +kernel
  have he8k3TR : e8k3TR.all (E19B.rowQ 8 3 3 3 e8k3T) = true := by decide +kernel
  have he8k3T : e8k3T.all (E19B.rowQ 8 3 3 3 e8k3T) = true := by
    unfold e8k3T
    exact E19B.Tree.all_node_of he8k3TL (by decide +kernel) he8k3TR
  exact he8k3T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e8k3start : E19B.startQ 8 3 e8k3T e8k3start = true := by
  decide +kernel


private abbrev e8k4N := E19B.Tree.node

private abbrev e8k4Z := E19B.Tree.leaf

private abbrev e8k4U := E19B.unpack 8 5

set_option maxRecDepth 100000 in
private def e8k4TL : E19B.Tree :=
 (e8k4N (e8k4N (e8k4N (e8k4N e8k4Z
 (e8k4U 0x820a8204c4a866420ca408636877643210ac33a31900d6151d8c086b068ca60433436453201992b2a19084c59950c84200fe0985432104) e8k4Z)
 (e8k4U 0xc86aa648866424a2200ea86240c8a7543102644baa09903219d504c0990aca86240c4a6543102624b2a099031199504c0988be05826103) (e8k4N e8k4Z
 (e8k4U 0x9900a2a19083aa10986a0d194c843287e098524c342a046) e8k4Z))
 (e8k4U 0x864a64a84ac6642c82020ca4208698b76532104453b29900a225948050d30eeca46208867652301442bb299081e0dd48410d2968ca642084a4653201424ba900a1a51d1948c4108c8ca460284546532103a1ab90821a4ad914c841054c8a64028295720143493b22918820999148c0504ac8a64207236543210309b2a1908142d9508c40a0fe038302) (e8k4N (e8k4N e8k4Z
 (e8k4U 0xca602a264886420ec846218856742130c41a3298905d0d914c842e4be09854322c085) e8k4Z)
 (e8k4U 0x645510451332321076432019c4bb211884e19d90c482506ac8640334956423109a32b21890490d914c842247e058342a0e4) e8k4Z))
 (e8k4U 0x8a6c48cac648ac8064220eca620458976513022c2bb28819160d194c408a928ca260454546510322a1b22988114a59144c08a4ac8a2064523654310228cb2a0981145595040c8a27e01c182) (e8k4N (e8k4N (e8k4N e8k4Z
 (e8k4U 0x402606428886420ea862057897541320bc332a18815d259504c82e8de0544a3826085) e8k4Z)
 (e8k4U 0xaa06808a286644208c6a420e514653210724b21a90838c5914c841c53c9340e083) (e8k4N e8k4Z
 (e8k4U 0x642ca86421e0928c544a3826007) e8k4Z))
 (e8k4U 0x1322b28a1a2891990083b291882a19d948c0550a8ca4620a464652301522b22918828999148c0544be038160c3) (e8k4N (e8k4N e8k4Z
 (e8k4U 0x28a122891a190803b29890620d194c84308be118944c32045) e8k4Z)
 (e8k4U 0x29223202128999083b299085625d588c42b0aaec426158346521309a1b2291884c95950c842633e098542c0c4) e8k4Z)))

set_option maxRecDepth 100000 in
private def e8k4TR : E19B.Tree :=
 (e8k4N (e8k4N (e8k4N (e8k4N e8k4Z
 (e8k4U 0x842684288606421e09854320e005) e8k4Z)
 (e8k4U 0x1144cd144d8d48810841d94c841f12c84062ae8776532106c33b299083215d58c4819068ca6420f497420315723a3299083519194c84188a8ac6240c436453120591b2a19082c55950c84140fe058341a3) (e8k4N e8k4Z
 (e8k4U 0x40c4d10c8841d94c843507e1188c52342a026) e8k4Z))
 (e8k4U 0x19914c94d10c814844099450c12924ca826094526543104a1b128a1824a589504c124ac4a8620923652143048cb29209824559490c41227e11c122) (e8k4N (e8k4N e8k4Z
 (e8k4U 0x688668864440221e118944a26005) e8k4Z)
 (e8k4U 0x86a2c88a624464200e8a64035897542310ac33b29908520d194c842487e098542a084) e8k4Z))
 (e8k4U 0x246848266284864201e01e002) (e8k4N (e8k4N (e8k4N e8k4Z
 (e8k4U 0x2a0822099991082b2188162259504c8310de0944a3826045) e8k4Z)
 (e8k4U 0x28b222909a99181083b299084225194c842093e058340e044) (e8k4N e8k4Z
 (e8k4U 0x202a886421e10c92544a3826007) e8k4Z))
 (e8k4U 0xe8ca0a28a0824664420ec86240b8a76431025c4bb209902e19d904c0970aac86240b4a56431025a4ab209902d195904c0968aca86240b2a6543102594b2a09902c999504c0964be03826183) (e8k4N (e8k4N e8k4Z
 (e8k4U 0xa02042486421c934a2520e005) e8k4Z)
 (e8k4U 0x11004804d10c841914c842cc3a954320e024) e8k4Z)))

set_option maxRecDepth 100000 in
private def e8k4T : E19B.Tree :=
  e8k4N e8k4TL (e8k4U 0x1c5599cd495910c8404d0801950c84091cca8640248d76532101c632a1810922dd94c480714eca62043896540321243bb289900e19d944c0870aeca206438375432102273aa19009135194c840698ea8604244b46531201a523298810d25d500c8488e8ca264034646513021a2a3288190d0d5d0c84085cae8640242d64532101962ba181090ad914c480654c8a62043295740321213b2289900c999144c0864ac8a2064323547321020f2a399009075950c840638a8e604241b654312018d32a18810c6551c0c8482eca82640316654130218ab2a08190c4d950c84041eca8642010e6543201086b2a1810842d9500c8420fe05a1) e8k4TR

set_option maxRecDepth 100000 in
private def e8k4start : List (ℕ × ℕ × ℕ) := [(15,0,839939668),(23,0,840369748),(27,0,840392788),(29,0,840393988),(30,0,840394048),(39,0,846267988),(43,0,846291028),(45,0,846292228),(46,0,846292288),(51,0,846598228),(53,0,846599428),(54,0,846599488),(57,0,846614788),(58,0,846614848),(60,0,846615568),(71,0,924911188),(75,0,924934228),(77,0,924935428),(78,0,924935488),(83,0,925241428),(85,0,925242628),(86,0,925242688),(89,0,925257988),(90,0,925258048),(92,0,925258768),(99,0,929173588),(101,0,929174788),(102,0,929174848),(105,0,929190148),(106,0,929190208),(108,0,929190928),(113,0,929374468),(114,0,929374528),(116,0,929375248),(120,0,929382928),(135,0,1931544148),(139,0,1931567188),(141,0,1931568388),(142,0,1931568448),(147,0,1931874388),(149,0,1931875588),(150,0,1931875648),(153,0,1931890948),(154,0,1931891008),(156,0,1931891728),(163,0,1935806548),(165,0,1935807748),(166,0,1935807808),(169,0,1935823108),(170,0,1935823168),(172,0,1935823888),(177,0,1936007428),(178,0,1936007488),(180,0,1936008208),(184,0,1936015888),(195,0,1982992468),(197,0,1982993668),(198,0,1982993728),(201,0,1983009028),(202,0,1983009088),(204,0,1983009808),(209,0,1983193348),(210,0,1983193408),(212,0,1983194128),(216,0,1983201808),(225,0,1985159428),(226,0,1985159488),(228,0,1985160208),(232,0,1985167888),(240,0,1985229328)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e8k4T : e8k4T.all (E19B.rowQ 8 3 4 4 e8k4T) = true := by
  have he8k4TL : e8k4TL.all (E19B.rowQ 8 3 4 4 e8k4T) = true := by decide +kernel
  have he8k4TR : e8k4TR.all (E19B.rowQ 8 3 4 4 e8k4T) = true := by decide +kernel
  have he8k4T : e8k4T.all (E19B.rowQ 8 3 4 4 e8k4T) = true := by
    unfold e8k4T
    exact E19B.Tree.all_node_of he8k4TL (by decide +kernel) he8k4TR
  exact he8k4T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e8k4start : E19B.startQ 8 4 e8k4T e8k4start = true := by
  decide +kernel


private abbrev e9k3N := E19B.Tree.node

private abbrev e9k3Z := E19B.Tree.leaf

private abbrev e9k3U := E19B.unpack 9 8

set_option maxRecDepth 100000 in
private def e9k3TLLLL : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0xd9940d0c10491484c8414ca1d042683990a24a190a4290c416028) e9k3Z)
 (e9k3U 0xec8c4e80a6e2aac264864020ec86a420d04c574361206c252ba1b08136125d9508c41688ceca84602b44574653210681a2a3b1890360c951d8c409b062eac48620b426756243015a12ba1329882d059d0994c05682ae48ac620b40e724563015a06e12a12881b81301c6) e9k3Z)
 (e9k3U 0x239a309b120a292b12881909803b1aa0901bc0e14c99040f9190a68c0246c89756324103b433ab1920099215d8d50480b906b06c48207c54583640123628abb11a081d9195d88d004c88ace68a2405c43547632014018a2b9b100a00a595d0c480f046ca8e64206215564372103106bb2a19081801f21489238034225) (e9k3N (e9k3N e9k3Z
 (e9k3U 0x2921aa218911880860685248c3115092381240e00a) e9k3Z)
 (e9k3U 0x8e60ac6824ac8a64208240cae620851103875314028842b2a418813a065215c4c09f82acb0e2064fc13c451260d0511841c0a7) e9k3Z))
 (e9k3U 0x4774133276615405324632152100764351022484c29b12081125214d8850089250c8a62043c91764325102142bb2190a810a0d618c904088c8b0c642804462685431021e30b39a1288109159cd085408486eca864203838437615201f1a21bb09280f8c9d950c4085062e8c4a620402c7462513020153b29a0810b8a5d58c5080604aeac62480302347265310200e23932898100699cd504085c32ae6c28403015573612401809bb192a080e835d8c945007417a0a841990364) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0xa88a8e08c64206426420c864a2e12b03834257109542ac3a19084a984d49e1042543390a24a190a2290d01c088) e9k3Z)
 (e9k3U 0x28b28b32289921182190801bb2a010bbc0e19d50085dd06d06a8402ee45738542017712b2a419083b859d50e0841dc1ceca86420ec07c252260d054188320e7) e9k3Z)
 (e9k3U 0xc68ac4a86c0826a2a8042640ca86e204bd09743625105d4a429ba00929a451d8c854174c4b0e68204a661547632105718f024912541600e0c6) (e9k3N e9k3Z
 (e9k3U 0x329a1a32aa31810980910843192a0847131d909404e18930c480a270c45863120547921c1b290a0470c9d194840e186306c42a08f225826041538611b99328823c865c818514e1826e042ca870c0dc0d82290a682a10c167) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TLLLR : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x322921832aa0819099083b2a10984a40d521cc8426c63c0924615092311501a048) e9k3Z)
 (e9k3U 0x4e0ceaa4a2c8460862a86420eca86420d103856432106841ac3a19083410d9e10c841a046eca86420e01c765432106b0d3b2a1900b58659d508c41ac2ccea84602d615765432106609c3a921883583a1d490c05ac1b0ca68420cc0b685324106603e129130682a0c81c6) e9k3Z)
 (e9k3U 0x329a2b299221812299100888421b90a825a4a151c840d292302a60c489285487321504b312c3a1081a518460d41891248aa702c048922935186024490ce82a103640d01c106) (e9k3N e9k3Z
 (e9k3U 0x6ccac860a8284640a46220c84ea621161c54387120890d3a1b2900c1065d4d89005f82b0a64c802fc0dc252260d054118460a7) e9k3Z))
 (e9k3U 0x828ae064aca82c4a624c8406210c86a420668c8532604132454299300a192260d945080c50d06ca280462855873204136312c39900a1b185a1144c80d48cd08a26046a45547260312e152a393009970a558e10480d034ac7082046819765342102c073b29a10096037414881b40681e5) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x32a1980991812120883b2a10984f10f81228a4255092429c098029) e9k3Z)
 (e9k3U 0x3a2a3a2b1b190ab19089003b19288241c2618d485020d24d0a648210664c250a60c1541600e067) e9k3Z)
 (e9k3U 0x321021ab28921a91b21900883a1b10a82d2498d1c48156922e2864ca0c886742160535e41a3b190a82d188d9d0481568c22e684ca0c846471260535e21a1b8b102b20a485d018d57846682ec40ac819124706355e09e82a10a82b2068186) (e9k3N e9k3Z
 (e9k3U 0x6c4a82a66a4886020420e8ca62412683475631209321b2ba190849895591cc8424c2b90b04260cc45416064088) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TLLL : E19B.Tree :=
  e9k3N e9k3TLLLL (e9k3U 0x2183218b9830ba3932aa1910ab01083b2a19080940dd18d48404550e8c64a2022a4756421300f513ab2108187a85d0d948404530e86c4a202294754621300f493aa3108187a45d48590c03d14ea42c8061e89752146300f433a90a30187a15d950c84031068ec6a42022684763251011322bb21098079895d90840c3cc28e6ca420225847362510112a2ba31098079495d18840c3ca2ae42c8601e4a572164030f24ab90a318079195c85180c3c8acea864201843217564300f1510bab201878a485d518c03c4c42ea8c061e25547632100c1190abb21807868855d900c3c3242ae8c601e16215746030f0aaa3399080604d50c9d8403016a864ce201807e04c2184e3) e9k3TLLLR

set_option maxRecDepth 100000 in
private def e9k3TLLRL : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x293928a3329a219089803b298a014da159d4d04826c9582a0cc218d05419026048) e9k3Z)
 (e9k3U 0x642653635742132450321100765432104e81c31a128836a15a10d4841b4930cea4260d232765432104d18a3b19288370995d88d0418c4b0ca86420ba23743652106e0d3a93218831865a1148c417426ec86a420c20b673425106103e42c10c612a0a81a6) e9k3Z)
 (e9k3U 0xe8a42e28c6864aa4826c064200eca8642055037534621043453a9a3100a1a25cd5098410d0ce6a84c028685765432103341ab9b2108219495cd908050ca26ea48c208646375246014322b3a9a1081990d4dd890410c64a6ec480286313572641043151ab93200a18a595cc9040cc46864eca20661334267510330599232b881981f21489238038265) (e9k3N e9k3Z
 (e9k3U 0x3232aa1b2a0199098110883b2a19083ac0e18d1c40a1512d0862e410a464372561087071a13b280c38351d58c805f416e8ca4620fa07e049230a24a1a0a20e7) e9k3Z))
 (e9k3U 0x32a19ab921312a219930a80880193a288314484d149c580a2142e6a40c84f03872541062860c2a390b01424a0dc941909d06b064ec20504c381526042722a1c39308140d1c60958109c4a6a502c804e167251864027073b2a19081301f095054188321a5) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x45245343431221010782105439f21c2ba19084f08f415084c1990924299070049) e9k3Z)
 (e9k3U 0xb29b2a3291a291a181088341a92084015192094c41fc58af04c062fa2ac258230c2581240e067) e9k3Z)
 (e9k3U 0x3ab2a3191aa0b209a9908102c1b21082e94960d9080574a2ae846c20c246574236016122a9c312082e8c94e1890057462a8e4c620c22a547263016114e4291247020c38106) (e9k3N e9k3Z
 (e9k3U 0x45544535401301232210214530769481a1c39288498d1961c410e480fa0a84318892308a832068) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TLLRR : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x6ca24a86c86448a6022184a44c1a0a8320680e008) e9k3Z)
 (e9k3U 0x14d18c90d4c881509040441d584810dd6070ac42806ea8553874210771c341aa0813a066195084c1cc26eca48620e60dd052228d0451844c0c7) e9k3Z)
 (e9k3U 0x320a92a332a02112991809882832118c284861c90c41945830a64e2c0a08a58372610502a64290a4310640e086) (e9k3N e9k3Z
 (e9k3U 0xba02b3222919892a190803b2a19084240e1590c8421106b0e864210843678432108411b2a4190846855d50e0842341aeca864211607c252260d054190340e7) e9k3Z))
 (e9k3U 0x8a6c68aea648c804ca64240220ca86e4027909436527013c82bb2a190813c0e151c84c0ed250a8e64027291836427013542c329a1081620d61d084c0ecc4b0e864027261384627013522b41aa1081610d920dc804d452a70c4820582346387201350c9ab412081604f4150640d01c1e5) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x38a921b22a189118803b2a10984f90f03449444990a24a1c01a029) e9k3Z)
 (e9k3U 0x1d8591550080d50c8484c1d950840e1b02a650ec210e1c386751027f0ca3438a813f8551da040c9cc26eca48620f40da849214c858218c20c7) e9k3Z)
 (e9k3U 0xd91d95095080c904d4804c41c8550d81920704a28c60c885764352104b24bb2192883111618d085418886c70a8420d238746532105f18ba3129882b0a6118c85417047084ca260ac19743625105c0ae22a124702481c166) (e9k3N e9k3Z
 (e9k3U 0x2b22a3118a9a18110882c318a014b9155a0d04825c5590b043206c85214862048) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TLLR : E19B.Tree :=
  e9k3N e9k3TLLRL (e9k3U 0x5467624351364321350624511200754263101f863aa130980fc29d90d44086a12eac628043105756310421881c2a311880fa52151884c07d250c8a62043491856134021842c2b098210c20d61cc841078c2d0a648023a45685320411d21a9c321080e0e15218840c5c62e904c2062e29683542101b0e341aa0900d869a0d504085832eca846202a15765421301509c32921880a836194904c05417a0a83204c2e4) e9k3TLLRR

set_option maxRecDepth 100000 in
private def e9k3TLL : E19B.Tree :=
  e9k3N e9k3TLLL (e9k3U 0x19323ab8a92332a09928a3b19908002a3993080449151cc85802244a8e6420c112154372610088a2a1b90b00444950dc84182222a864ec20110c5432716008852a1938830442611cc9840214908e642c010a2847321060850c21b93080425210dc85802125086e420c1091843276100846421938b00422a10c9c418211290e64c201064487321600831243990830418520dc984020a8906e42c01052483721060828a4193b080413120c9c58020949064e20c1049e00e00e363) e9k3TLLR

set_option maxRecDepth 100000 in
private def e9k3TLRLL : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x56243545033130124210483265109a2628a13b184c83944919c0e641bc09246206a84a188a2068) e9k3Z)
 (e9k3U 0x546547536345423610012210653271046d84c29b90a036a4961cc9041b4c8cae42860b826857124035c12ac3a1810a608d589c4d01702d0a8e64029815581720435c09b2a1b9082603a1885cc11701ad024e068b80b765432105703e12853060aa0b01a6) e9k3Z)
 (e9k3U 0xca8686a4e64a8c2e4c06840220e8642c0a8905843261504445342a1908229c19cd4850100a50e6a24088051765210434121b1baa010a00e20dd410490068eac48620822c762543102d0e399328a01886a0c994410a032e64c2a80501683261504310ab93288219684dd88550c0d41d0c428a066a0d726130543505c13081a29a81f21489131142265) (e9k3N (e9k3N e9k3Z
 (e9k3U 0x4262640642188a0c9224c250a50e04c150640e00c) e9k3Z)
 (e9k3U 0x8a086ceca64a22660442810a846c03108586275130890d3a9b21083a06518e054821c2ca86e4c02fa15c454248c258130460a7) e9k3Z))
 (e9k3U 0x1d9c9190d50dc948401054d8c841d950c8409206eca486204a8c7653421022453b29a10091225d58c9040890ceac648024485765432101e41b3aa1188129519d50c84088a4cea8640244515762341022232bb11a00911159d4d08407886cae864204a3865742310221932ba1180910c559c90c408854ace486024429657324101e11bb2a190811871d950c8407c34eca864023e19756423101f0b3ab211808f855d950c8406826aec486203e0e576243011f06b3a9a1080d02d95cc9040680f90a4491c03a4) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0xa88a6a864642004220eca864213843548732019d18b21943884e83b8124894254498429a0a8069) e9k3Z)
 (e9k3U 0x32b1a1b0902a29191a0088329938823dc2614dc8501ed24b0e64820f664e04c20ca84296086067) e9k3Z)
 (e9k3U 0x464546515633240530321120721043655e81a39932882c9316109840d5892b0482c60ac46684250315021a9ba13082e09995cd04814846a68ec402b819653714025209f02511445214e0126) (e9k3N e9k3Z
 (e9k3U 0x6a8a68684a6482004220ea86420d238148732160913129943b0848871d950c842400f489244988b04514452088) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TLRLR : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x3b2a209912a192a188082bb210984cc0e19d084c2650784a44c1a0a8310581a048) e9k3Z)
 (e9k3U 0xca8a608a4a866846422020a846ec20eb0c5387214074191abc09023a0c5ce049181cc4c6e30840ce619d05420694451a08a0a7) e9k3Z)
 (e9k3U 0x5c99d914c84d509450c80401d85500c93a070ca286049c85685413204e23323a9908278e16190c40934630ac682409a2a875430214b11ba9b2108268719d14c8052c2aec86a420960e765432104a03e22a1247024892166) (e9k3N e9k3Z
 (e9k3U 0x2c23b0210a193298a1900823b2909842c0e19d484c21506d08a46210a45748523108512b2a419083b865d950c842241ab0e86241120bc252260d0541882c0e7) e9k3Z))
 (e9k3U 0x2a3198ab311aa8a32119090a0032a1b9081c431950dc480e214ca86e204710985473210384a42a398901c24a151cc408e122b0e8642070645874312038312c3a18811c1874150640e00e125) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x1149804d1440c8c904309509142590b0320680e009) e9k3Z)
 (e9k3U 0x1551595090c58c8d0480411d9440ca0e070ca86420f683685324018522b2c1a108428a9d950c841f816eac84602fc07c852248e046148620c7) e9k3Z)
 (e9k3U 0x54266453436230542132101067425130672543920a9833919d95084c12886c8ea4260ca32548721035f18c1b90aa03089995cc81055446c64ea280c21a853702415509e0aa128702501a126) (e9k3N e9k3Z
 (e9k3U 0x2a2332289a919890108034290a01cb115960904c258550c4a8261261a73564102910cba9b0a104885a0994500e4c2b90a148618c85220ce00c8) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TLRL : E19B.Tree :=
  e9k3N e9k3TLRLL (e9k3U 0x46ecac486ceae4c28064a68a0220a864e2c0310a543271061884aa190bb00c41950c85c18620b086e20a42e92843710251748a439a9080b9a121cc94405cc8a70c84202c3853862410161a1ab408210b0c8d5a040905862e702c4802a2a738162041514b9c093200a899ce049810544a6e3080c42a1a37184026150c9b8c02310a858dc601098542ba0a823086284) e9k3TLRLR

set_option maxRecDepth 100000 in
private def e9k3TLRRL : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0xa08aa88c62468642420106c4a0833683576431209721b2c2118849895d914c842640f84b044a12c85815054088) e9k3Z)
 (e9k3U 0xace8e8c88a0246ac64026420cae82064db03875413026d42bc2a1890369299610c841b458ca8e6420b21c84573120590d2b2418812686595204c81342c90ae2604b215658710325909bb2a19082f8399d508c057c1b0ae84062be0b587402135f03e22893068288c21c6) e9k3Z)
 (e9k3U 0x839a032a1838a9298932219083b2a19081fc0e1914c840fd06ec86a4208e4c7643521046253b21a900a3125d950c840f88ceca864027c45765432103a21ba329908238d1d194c8411864e8ca64028c31756342103e133ab1a1009f095d58d0840e8470a6c84207c16853642013e0ac29b21081d04e0d518840f81d06a8c4027c0d835462103a05bb2a19081c01f095094381302a5) (e9k3N e9k3Z
 (e9k3U 0x29233211b298a1289a10083a1b290845870e1d944822c34eca86420ec19c252260d0541880e067) e9k3Z))
 (e9k3U 0x8d950d59590c9914d00480484150c9d840c618ea842c60610657241603308290aa183b17c0e0d1c8540b92502c460ea5883387421052e308c13182b9610d0e1c9440b468e7042c085825372816402c0b21bb28109581f4150620a832185) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0xa88a8c462042664200d08642a13a43748325109d12b21c29084e86703449444990a24a1c01c069) e9k3Z)
 (e9k3U 0x3229b2b09aa29191182088323a9188410d11e18804df862c84ea620fa1cc254250e0491240e067) e9k3Z)
 (e9k3U 0xec8a68a0ecaa688442042260ca4e2608c9115832614061252c21b8812e125a0c855017c8d0e2406a8a64352713640621332b988212488d8c5c95016c2d084e02a6a413721065435405e0ac10c6821470146) (e9k3N e9k3Z
 (e9k3U 0xa8a86aa8066460424220ea48c20726895742163093232138ab184a038905d940e501bc09246206a24a1a0a2088) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TLRRR : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0xc8a02c848a46a8026420eca864213483674532109a21aa3b19084d08d159cc842682790b042a0ac45416068088) e9k3Z)
 (e9k3U 0x3213299aa11922899000883b2a19083940e0d189405e10a70c8a402f049468325107813321c29083c069d590c841d016ae8c4620e807c858218c254150620e7) e9k3Z)
 (e9k3U 0x454646035267313524321100654271035a84c2a390982d24961cc904164c8b0e86240b062687341025830bb1082a1ab90dd590c8414446ea8c6420a813854362015405e82a1066421470126) (e9k3N e9k3Z
 (e9k3U 0x195515d0958c50c0c480841d950c841e506d0a648031c45658342108e152b9b209042869cd590805e032ea6c4820f01653761402850aabb219084184dd94d08422016eac648031007c850a430c64290e0147) e9k3Z))
 (e9k3U 0x15d15d899510c8d841508c8044210d8944101290a642c807286864215033c42c11a08329aa0d20d9484100b0b064c280724a684251033c24941a00b29a90d95c90c40f458a6e4c280682a3572164034132193b2881e0710c49d940c01cec62a8044e0d412560732c058a1283399601f11448938062205) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0xa88a4646200624210ca84261401368524310a006e0a89218c3055094381284c04a) e9k3Z)
 (e9k3U 0x7162045634615530321420764325108882ac21b10841925d4d904821c350c68a420fa19c850a50e04615046087) e9k3Z)
 (e9k3U 0x8c6e8caa682c084a64602420b064e820d44c58437120672533a1c08133925a150c0855086a70e4820d434548731206719323c1881338c5960d00855046c870a042a813634580215405d425106702610a146) (e9k3N e9k3Z
 (e9k3U 0x9855510d914904cc80420d585c0a650b90a449184a82a0c416028) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TLRR : E19B.Tree :=
  e9k3N e9k3TLRRL (e9k3U 0xac86aec88706ce0a2c86440a4220cae6240843214352176020833a298b010ec151d44c18876070ea6420842c185327160204542a1b0810ea2615c40d887506b06e4c204054584630121d28ac380b190e9150e1d88408070e90c06243a31478061321d14a99432080d870d49a05006c34a86ec2042a19725618401b0b41a38b010a8559d5084c04c264ea2c900360e7652431013069c20b8310a82d52041d88540f90a4290c4304) e9k3TLRRR

set_option maxRecDepth 100000 in
private def e9k3TLR : E19B.Tree :=
  e9k3N e9k3TLRL (e9k3U 0x2b412139b2992009abb218920ab0803a90b1a007c29d4858c103e12ea426c801f06752136040f82bb2a08190640e158c85003d450ac642081ea1853621400f49429b108207a46184150c83106b0c684201c68586324100e322bb21098059895d90840c2cc2b06c84201c58583624100e2a2ba31098059495d18840c2ca30e42c860164a872164030b24c390a3180591a1c85180c2c8aeca864201043746352100d153a31a900868a5d18c9440344ce8c64a021a25756432100911ba1b290806869d0d948043432e86c4a201a16743625010d0abaa319080484e14c9904024170a648c201207e04c118463) e9k3TLRR

set_option maxRecDepth 100000 in
private def e9k3TL : E19B.Tree :=
  e9k3N e9k3TLL (e9k3U 0xe4d08a62a8ecca8264428d06642ae000a8e64c200b245473216005912a39908302c8550dc98401628a86e42c00b12543721060588aa193b0802c3150c9c5801614a864e20c0b097632154004833b190a8202415d8c84150120708e64c200aa48473216005514239908302a8610dc98401529086e42c00a92843721060548c2193b0802a3210c9c58015150864e20c0a8986321540044343190a820221618c84150110690e64c200a64487321600531243990830298520dc984014a8906e42c00a52483721060528a4193b080293120c9c58014949064e20c0a4968321540042334190a8202115a0c841501086430eca80082621876504041290c3b02a0208c85e19500102c42f0ca08081521786054040990bb42a00203885da1410101a42ed00a8080b765432100303f00705c2) e9k3TLR

set_option maxRecDepth 100000 in
private def e9k3TRLLL : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x13312a1a90aa2190898029a3b1084d07195c90c42641d88a14c20ad0521a026048) e9k3Z)
 (e9k3U 0x3b12a1a0abb11a981221088033a188293240d611c8c41b0a8c8e6a420d42c56824130631542b90a182c09995d08c052c4acf062084ac2385461320610b32a39180b1055611cc0856c26ec86a420b80e765432105303e12c118612c092186) e9k3Z)
 (e9k3U 0x47453637543655426321020110657431024490c2993a0821a32150dc0490113064a2c807686854623012e42bb29a0901420d60dc85010ca4b08e62048051382154603b2333aa190814115610980c4b886cae864208426657432103412ab39a0901a08d50dd88410432ca8e62406a13564372103506bb1aa1081781f8114852c0d0245) (e9k3N (e9k3N e9k3Z
 (e9k3U 0xa8662040426420eca864214207c45064912612852870260a83202b) e9k3Z)
 (e9k3U 0xcaea4c8682ca426842060cea8624101038574312080419b2c38904206a194d0842241ceca86421040bc252260d0541882a0a7) e9k3Z))
 (e9k3U 0x82e080508c064a262aa648ec6420ca86e4204b0c65437120258532a1b88112c25d950c840720ceca864023905765430211c81c2a3990812a52151cc48095250a8e62044a91865342101c434329a1008e216194d00847106b0e864204a645874312025312c3a188112985a0d50840708cd06a84023845683540211c21a9c321080e0994e190804704aa70c80423823356842101c0b1ab421008e054d5a100847026eac90420380e756482011c06bab240108e02dd950c840640fa0a832070384) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x286628826046804420ea86420d3981487321609c3129943b084e072912489311608a288a40e069) e9k3Z)
 (e9k3U 0x2b28929b221a81a18901083a318902bdc85920854c1e84cc80a6430f419e045214b0429a086067) e9k3Z)
 (e9k3U 0x82a84c4c6a08a6a864604220e864ca20b08c853470125544a39b12882c15160dd004954a2a8ec6402a631457362015314e429124700680e0c6) (e9k3N e9k3Z
 (e9k3U 0xa3b829928a19332a19083b2a19084640e1590c8423106b0e864211843678432108c11aa1c39084604d90de084230168c6e50211807c252260d054190380e7) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TRLLR : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x52055445631403121320584316029b22ba9932084a0390dc5940a641b88a148628d0521a026068) e9k3Z)
 (e9k3U 0x6a8a86a48a644684020220cae62408e5218537214072492c193a0839131160858c1c44cea50c206e219e045214a8429c0860a7) e9k3Z)
 (e9k3U 0x8ac66ac86aca868442420200cae624089d21853721404e492c193a0826931e109840d2c92b0482c609646765432104821b24192882609a158d04812446e870a4029819753614024909f02290a54214e0146) (e9k3N e9k3Z
 (e9k3U 0x33aa928b211821aa189083b2a190846071d950c8421034eca86403081967542310840b33aa1180c205595c90c42101ccae48603080dc25226103682a0c80e7) e9k3Z))
 (e9k3U 0x6c86ca8c6a4a6ac84204840220ea6420c86f0374365201364c39a132881923214c98050b912ea482c065a854763251036321b922b00991315d0984c0b494b0460c825c46237516043512992bb0a01a86949c590c0bc1c4a2e8c065e0d647150322c05a30b82919601f81288a288a21e5) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x15141454c84810cc84311429838128491284c1c009) e9k3Z)
 (e9k3U 0x5637454362156324312010584362018024aa431188420d218d49041f82aec64a820fe0dc254250e04c11846087) e9k3Z)
 (e9k3U 0x4c682ac6c8a262448a286400d064a820cc4c7643521065253b21a900b29258e1490419868e8ca6420ca32746532016518e12a128702600e0c6) (e9k3N e9k3Z
 (e9k3U 0x1511518d50c84c8400841d950c4824506ce8a64212245548732109618b1a942084a839d950c842500fc09145212a44c1a0a40a8) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TRLL : E19B.Tree :=
  e9k3N e9k3TRLLL (e9k3U 0xeac46c8ea8648c4242a62a682000ea20c684290a751063241484ba881b210a419d440d890520b0ac6208428a2856310241450c29b08210a24a14d840905122b0c6842028685863241014322c1b21080a16160d8904050a8c8e4a260262a647251031314b2390a980989991c8540c4c4ac84ea260261a64275103130cb2138a9809859909c540c4c2bc09823086284) e9k3TRLLR

set_option maxRecDepth 100000 in
private def e9k3TRLRL : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x301b290a12a1aa18908032a419084d055914e0842681b84a44c206d05419034048) e9k3Z)
 (e9k3U 0x94d518d9515089840cc80441d950c085bd06ec84a602d84c674351206d25339a8a102d119d944d009388ace8a6042c843746523106c1a323a9881368c5d58c5081384cc6e2a804b425647350126411b9932a0836871d498500d902ae4a2c860c80e765432105e03e12c11284b41501e6) e9k3Z)
 (e9k3U 0x57267653536464120413532100765243103f463b21289822229d909440d1112e8c42a608886746215034442b3aa11881f9519d1484c110a4ce8a4206885147612530442323b09281a211595d0c840fc70c8ea24608832647512034418a338a918220a919c5480d1052eca86420541c76354120370d3b1aa0811b865cd945080dc2ce6ca28046e153761542037071bb0aa011b83721489240dc02c5) (e9k3N e9k3Z
 (e9k3U 0x6463235654145303201120762350148644b1ba8920428c91d94840e00628ec4a2071029647103528811b29b8a013a855945cc10a0426ec628a41140dc8506490a70218b0107) e9k3Z))
 (e9k3U 0x8c62c8684ca82ca44266a42000ec86a420550c85472130294942a3908194a460d945080a10d06ca280450855874213029312c3a108194984e1585080a08c70ac2804504565834120281532c1a081140a558e10480a034ac70820450197654321027073b2a190093837415081b20681e5) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x292182a2a0190899082a4399084f8c781228a4254898341480e029) e9k3Z)
 (e9k3U 0x5646340152536240243110543271068184a9c392083f0d0d5e08501f864cb0e4208fe31c85820ca84296086087) e9k3Z)
 (e9k3U 0x8a6eac808aca8664426204209046ec20c64c784261036224ac120b1831119a150c8412486a90e4260c232647812036118a9409b202e099920940c54846e430c608b819742805135209d82290a682a10a146) (e9k3N e9k3Z
 (e9k3U 0x2b31aa22991921890880421b1280ca215218c9442508d90b043190a2288d016048) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TRLRR : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x28cea64a8264ca80642184a44c206d05419038008) e9k3Z)
 (e9k3U 0x2b2229a0a2ab19099010803b2990823ce0520c9c581e094870e4c20f03458371602730aba3290983884dd9094c41c41aa702e0c4e60ba248a30d054218c20e7) e9k3Z)
 (e9k3U 0x11591c50d59580d094884c041d09840d5552302a06e48a4854873215056312c31180a2a984a01058d5508a24d0068aa63124086135520ce82a103640b02c0e6) (e9k3N e9k3Z
 (e9k3U 0xca8e8c4a082a6628640420eca864210c83675342108621bb1aa108468710dd944821034ec6a8402ee1976452310850b3ab219084004d9d094c42141caec68421000bc45424505622c0d0127) e9k3Z))
 (e9k3U 0x23a132a2983390a9993209900832a1b8811fc26151cc840f9290a8e62407c92854731023a48bb2a190816a15d950c480b506b0e864207c64587431203e312c3a18811d1859d14c840b48ace8a62405a43547632102d12aa3b18901688d159cc840b42a8ace62405a13654372103d06b2a1b8901e82f41508332070225) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0xa86a866042204420a8f04207403164217830a007702491284a893085341508604a) e9k3Z)
 (e9k3U 0x5914d0d9515008cc088441194409ce22069064ca210a4c74362510730ab41b88293e04d4d09d805f01ab084e062f40bc254250c24c1844c0c7) e9k3Z)
 (e9k3U 0xacc8c8aea6c8842640624020b084c260ce4a584371026224b4190aa031119a108414d5486a90c4260ce32548731026218b1c092a0310999204814d5446ea6c2084a413735160425205e0aa1287021438146) (e9k3N e9k3Z
 (e9k3U 0x133221a28a0198289108128b98324cc0e194c9042600f90b043184a4288a434048) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TRLR : E19B.Tree :=
  e9k3N e9k3TRLRL (e9k3U 0x8a64ecca8064a24868c22ca62040e8c6a4203ca8746325101e523a1b29080f261d0d8944079288ec6a4203468476325101a322bb188210b9895d8c40905cc28e6ca4203458473625101a2a2b9b08210b9495cd840905ca2ae20c6842e4a571063241724ab881b210b9195c40d8905c8a82e6c4a03a2a417362051d14a0b993280e89905cc9814744a826ec4a03a1a413762051d0ca09b93280e85904dc9814742bc09843106304) e9k3TRLRR

set_option maxRecDepth 100000 in
private def e9k3TRL : E19B.Tree :=
  e9k3N e9k3TRLL (e9k3U 0x3293a990a3138a1ab9b223281908082a1938830642550c85c18320aa86420ec1903847352100b544239928805a9211cc85402d44eac8420614a1843752100b4c421b928805a5210dc85402d24ea8c42061491853261040944c2990b0204a1614c84190250690e6a4201668487325100b32243990a8059895d90840c28c2906ea4201658483725100b2a241b90a8059495d18840c28a2b064c2081249583216040922ac1908320490cca1584102452650a2c081225328510640911992c308204864c9605810242a64b020c81213e04c01c3e3) e9k3TRLR

set_option maxRecDepth 100000 in
private def e9k3TRRLL : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x6ca8a486c86408a6422184a44c1a0a83105416008) e9k3Z)
 (e9k3U 0x201822b02a3b1a9a109891083b2a190837e0560c9d841b898ec86a240b649863415205b22c32118a82610d4e1c8581b864e8ca6420b631846325104c12c1b0a1282d88dd0d948413032e62c48a0b613713265405b06d82290a682a10c186) e9k3Z)
 (e9k3U 0x185958d50d51c55908048cc8041d91484c112070ca846208885675243103e264392a0981f129d950c840a492d0a826408646675423103622c3a290981b10d91d4c8411870e8ca64208a318563412043153ab1a1009b0a6159084c10046ea6c8420861c85364021360cbaa3118820055d950c840ec1ceca86420640d864531203205bb2a09901c81f11509238124285) (e9k3N e9k3Z
 (e9k3U 0x195194cd450c8108d080441d508c5822a06c650a821121c473851027e0c9b240a813e8551d6040c9f026ea64c820f80dc252260d0451844c0c7) e9k3Z))
 (e9k3U 0xe90acec0a2908caa08246646420e8c6a42048a87463251024523a31882912289d18c40949142e86ca420489874362510244a3a1b082912249d0d840949122e820c6a4488a741063252444ba081b2912219d040d894910a8ec6a420486847632510243223b18829121891d8c409490c28e6ca420485847362510242a239b0829121491cd8409490a28e20c6a4484a471063252424a3881b29121191c40d894908a20e8c6a4482a107463252414883a1b291209841d0d894904a208ec6a4481a10476325240c88239b2912058411cd894902bc09843206404) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x2a1aa28918818211083aa109834f606892889341488a308640e029) e9k3Z)
 (e9k3U 0x5656604515230434213210347621507e1932bc09023e8c4da0091c5f04ce630c40af819c858214a84295086087) e9k3Z)
 (e9k3U 0x21b3212b1a92908b19188203b2290982f40de09144c16094d0862a40c246864521305521b1c2a108300e191d48c057c62e904a260ba2a856421305311e22a124702481a106) (e9k3N e9k3Z
 (e9k3U 0x48a66a84648a64020221068c2a052285386451029124a3418a904889990e14482443590b043206c25415062088) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TRRLR : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x8a8aaa06882406244620c642ea81320e3162470599069309a83a4c82c48d8115e640f82a0ca228c85214862088) e9k3Z)
 (e9k3U 0x625445054342532031211064753210761c243b1081ba0c611c984c1d054a84ec620e81cc454248e0491240e087) e9k3Z)
 (e9k3U 0x290b0ab1a192a9209a1908003a9a310827229d4d188053912e6a84c209c86735426014e42ab9b2108271495cd9080538a26ea48c209c46375246014e22a9bb1208270c94dd8900538626ae4c8209c2a357264014e14e42912481b8038186) (e9k3N e9k3Z
 (e9k3U 0x32aa13221a9081192180883aa3190840c0e15188c420506a650e8211a1c74326510890741a13280c4835d950c841fc170ca84620fe07c851250c852148620e7) e9k3Z))
 (e9k3U 0x466532541341253205461123007652431038464321a8901922a190d4408c91308c62a406486846315023242ac1b12081d1515d8c5080e48caec628047245538642103a1c2b39a0901c8a959cd0408e452864eca20661c5762431030072bb1218098037214892380261c5) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x148550d50950c4c804321608541588a84196068009) e9k3Z)
 (e9k3U 0x131ab1182a18a29192088034219280c311591d4c84210708aec24610a32647513028018a3b0a819418a5d8d50841ec32ea64c821020dc4542490370250940e7) e9k3Z)
 (e9k3U 0x2cc686c08a268c42a4846200b086e420d04c74653210661a2a439890300c9521cc4098062eac68420b026756342015812c29b21082c05a14d90805602b0a86c420ce0e854362016706e12a1287026086146) (e9k3N e9k3Z
 (e9k3U 0x232a01920a921a8901883aa190834be05d950c842480f4494449a0a44518432048) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TRRL : E19B.Tree :=
  e9k3N e9k3TRRLL (e9k3U 0x6457651336420516442353212100653274101a86329938a00d42994c9c4106a130a6e48203494853721401a49429b90820d24561cc904068c8b0e642803462587321041a30bb2a19080c8e151d88c405868a8ec42602c32547621031618c23931880b0b211c984c0585508e4c2062c2948276310160e2413b0980b069209d840c5833a0a83200e264) e9k3TRRLR

set_option maxRecDepth 100000 in
private def e9k3TRRRL : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x11914815144cd0c848401d8d50842683906ca8241341a74365102930cc19302a0cd859d5058c825c1d88a848a0ac45820cd00a8) e9k3Z)
 (e9k3U 0xb0c66eca028ca64482086420aec86240d903867431206c41b42a190836115d610c841b04ae86ca420d61c387651206b0d3b2a190827865d950c841a42ceca86420c015587431206009c329a1083483a194d0841801aaf068240c00b765432106503e129130682a0c41c6) e9k3Z)
 (e9k3U 0x8ac66a8484a4ac866420022064e8a20c91213452716048854392a08324306151c85812124b064ec20904c43872610481a612a0a8310640e0c6) (e9k3N e9k3Z
 (e9k3U 0x1b32a1aa21b108922909802a1c3908460721d490c422c1d0ea48603160dc252260d05419026067) e9k3Z))
 (e9k3U 0xaec8cae4a86c84268a42664200ca64e820670c43761520308321bb0a8118416151c84c0c9250a8e42066491856324102f4342b1920097a1561d084c0c8c4b0e842066461583624102f232c1b1200979174150640d016165) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x151155048c480cc8041d950c08674470c8a64033a15684352109d073b2a19084f81f03429246188a8491c092089) e9k3Z)
 (e9k3U 0x8c2a6cc86a4a8066420420cae2408703038651702380449c2b20813e866191448c1f026aec48602f80dd052228d043184540a7) e9k3Z)
 (e9k3U 0x5c11155890518d944cc80481d95080c592070e682a40b48646752310601a3a4298812c8c55d8c5081744ccae28604ba25857340125611b29ba10831871d9148c05582ace86a420c40e675432105503e42892870224a4166) (e9k3N e9k3Z
 (e9k3U 0xc6844aa88a642846022184a44c1a0a8310640e008) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TRRRR : E19B.Tree :=
 (e9k3N (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x54654650243102133210765421309621c2b211884b095d518c8425832eca864212a0e765432109b06c2b218904d82dd5184c826c0f81a24a224c851250e00e8) e9k3Z)
 (e9k3U 0x2653635442132453210100863425107942b421a9083c925d59084c1dc64eca86420e4314762153078132bb11a083a895d09944c1e034ea4c8620ea19c85821903612a0a8107) e9k3Z)
 (e9k3U 0x566314256535422460231010853621405a492c3118a02c189a1cc481174c2d0248a60b846681250435321c1b8b1022b0a611948c054046e870a204b619754632105209e82a10a6421468126) (e9k3N e9k3Z
 (e9k3U 0x5448273655433103210210765421307881c32291883c215a150c841e092a90e64211c31746532108f073b2a1908438361914c4821c16d0a826410e07e049230a849188a8107) e9k3Z))
 (e9k3U 0x76436524724304356511223010864253103f4633aa11881d151e11484c0d8a4f08a42066c5168512430402334289201a011595d0c840e870e90a24606c32748512033618b2c0a118200a99605080d0052eca86420661c763541202e0d3b1aa08117065cd945080b82ce6ca28045c15765143203c073b28a1811e03721489238106245) (e9k3N (e9k3N (e9k3N e9k3Z
 (e9k3U 0x219811980a0a1108702511282a913083381248c00a) e9k3Z)
 (e9k3U 0xcaa48662ac0a8866042240ae64c803004c57326041882529bb1208400d14dd880522062a64ec821061cc25822509682a00e0a7) e9k3Z)
 (e9k3U 0xb931a99282a08b1219920803b2a11882d40e19148c416906d086a402d849647523106b1a3a329908348c9d194c8058062eca64820b225765432105811c31a92082c8561914c8416026ec64a820d40d764352106705e12a128702608c186) (e9k3N e9k3Z
 (e9k3U 0x1894cd50cc05105408841a10c9406648b90a4491c08c290c416028) e9k3Z)))

set_option maxRecDepth 100000 in
private def e9k3TRRR : E19B.Tree :=
  e9k3N e9k3TRRRL (e9k3U 0x323998b21b932a0a2910b9a810803b21a90811c31d90d44807e14ec86a2043f09437615201f8321bb0a810fc15d950c84052070a8e42604492854721032248c23291881021a11948c04810b0ca864202e835874213022312c3a10819118521588c40808c90ac46024045684532101721b2c21908100a99610c8048052a90c46202e2356483210200d2b2419009006515a08c405c26eca86420360e765432011b06bb2a19080b02d51d88c40580fa0a832068344) e9k3TRRRR

set_option maxRecDepth 100000 in
private def e9k3TRR : E19B.Tree :=
  e9k3N e9k3TRRL (e9k3U 0x11c2145ccd0958550080d0d59884841d90d48404618ec86a240230a764351021184bb2a190807c19d950c8043e0aeca860421f0386453210114a4322989008a4a1914c40845230ca684201e86865342010f42c329a01087a0da150c84044c8d0a862402262685431021130b41aa10807919a0d508043c8ad06a80421e4376543210101c3b2a1908070d1d950c4803864eca862041c31865342100e164329a090070aa194d04083852eca864201626765432010b12bb2a18108588da0d508403838d06a82401c1a683541020e0cb3a29908058599d14c8042c2ace8a60421613874352100b0743a1a900858361d0d40842c16eca864201407d0541904c3) e9k3TRRR

set_option maxRecDepth 100000 in
private def e9k3TR : E19B.Tree :=
  e9k3N e9k3TRL (e9k3U 0xecb04c08e664ca80a2c8862a4620e420eca864200f0c7654312007853b2a188103c25d9504c801e0ceca826040f05765410320781bab21908032a1d5908c401948eac842600ca2756421030650baa3190803261d5188c401928ea8c42600c92754621030648bb2a190802a31d950c4801514eca862040a897654132005433b2a098102a15d95040c81506aec864200c685764231006322bb21098031895d90840c18c2ae8c64200c5857462310062a2ba31098031495d18840c18a2cea864200a4c67543120052533aa1881029259d504c80148ccea826040a45675410320521aa3b1908028b151d8c4801454a8ec62040a295476132005132a3b09810289551d840c81446a8ce64200a1c54673120050d2a33988102865519c4c80142ca8ce26040a15546710320509bb2a190802039d950c804101aeca86042080b765403210403f0260642) e9k3TRR

set_option maxRecDepth 100000 in
private def e9k3T : E19B.Tree :=
  e9k3N e9k3TL (e9k3U 0x1c123393c0ab32a1908b822831a289b9003b2a1908014c1d94d08400a50eca6482005247653214002913b29908201485d8d508400a30ec6a482005147635214002893b1a908201445d8c950400a18ec64a280050a763251040284bb190aa001419d8c854100a0aec6420a805038654321002584329a108012a2194c904009490ca6428004a2865321040250c31aa1080126218d4904009290c6a42800492863521040248c3192a080123218c9450009150c64a208048986321540024343190a820121618c841500906d0a8642004706853421002343429920801191a14c850008c4d0a64208046168354210022c341a920801151a0d4850008a4d06a42080451683254100226341928a001129a0c944100892d0642a800446683215040222b419082a0110dd950c8400470eca8462002347654213001193b2a1081808c5d9490c400458eca48260022a765241030114bb290a1800899d948500c044aeca42086022376254310010e3b12a09800869d895040c0432ec4a2860021676251403010abb1288218084dd88550c0041cec42a806020d762150430105bb1082a18081f80821) e9k3TR

set_option maxRecDepth 100000 in
private def e9k3start : List (ℕ × ℕ × ℕ) := [(7,0,22601074806),(11,0,22601105526),(13,0,22601107206),(14,0,22601107296),(19,0,22601535606),(21,0,22601537286),(22,0,22601537376),(25,0,22601560326),(26,0,22601560416),(28,0,22601561616),(35,0,22607433846),(37,0,22607435526),(38,0,22607435616),(41,0,22607458566),(42,0,22607458656),(44,0,22607459856),(49,0,22607765766),(50,0,22607765856),(52,0,22607767056),(56,0,22607782416),(67,0,22686077046),(69,0,22686078726),(70,0,22686078816),(73,0,22686101766),(74,0,22686101856),(76,0,22686103056),(81,0,22686408966),(82,0,22686409056),(84,0,22686410256),(88,0,22686425616),(97,0,22690341126),(98,0,22690341216),(100,0,22690342416),(104,0,22690357776),(112,0,22690542096),(131,0,23692710006),(133,0,23692711686),(134,0,23692711776),(137,0,23692734726),(138,0,23692734816),(140,0,23692736016),(145,0,23693041926),(146,0,23693042016),(148,0,23693043216),(152,0,23693058576),(161,0,23696974086),(162,0,23696974176),(164,0,23696975376),(168,0,23696990736),(176,0,23697175056),(193,0,23744160006),(194,0,23744160096),(196,0,23744161296),(200,0,23744176656),(208,0,23744360976),(224,0,23746327056),(259,0,35772305526),(261,0,35772307206),(262,0,35772307296),(265,0,35772330246),(266,0,35772330336),(268,0,35772331536),(273,0,35772637446),(274,0,35772637536),(276,0,35772638736),(280,0,35772654096),(289,0,35776569606),(290,0,35776569696),(292,0,35776570896),(296,0,35776586256),(304,0,35776770576),(321,0,35823755526),(322,0,35823755616),(324,0,35823756816),(328,0,35823772176),(336,0,35823956496),(352,0,35825922576),(385,0,36327072006),(386,0,36327072096),(388,0,36327073296),(392,0,36327088656),(400,0,36327272976),(416,0,36329239056),(448,0,36344967696)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e9k3T : e9k3T.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
  have he9k3TLLLL : e9k3TLLLL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TLLLR : e9k3TLLLR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TLLL : e9k3TLLL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TLLL
    exact E19B.Tree.all_node_of he9k3TLLLL (by decide +kernel) he9k3TLLLR
  have he9k3TLLRL : e9k3TLLRL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TLLRR : e9k3TLLRR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TLLR : e9k3TLLR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TLLR
    exact E19B.Tree.all_node_of he9k3TLLRL (by decide +kernel) he9k3TLLRR
  have he9k3TLL : e9k3TLL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TLL
    exact E19B.Tree.all_node_of he9k3TLLL (by decide +kernel) he9k3TLLR
  have he9k3TLRLL : e9k3TLRLL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TLRLR : e9k3TLRLR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TLRL : e9k3TLRL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TLRL
    exact E19B.Tree.all_node_of he9k3TLRLL (by decide +kernel) he9k3TLRLR
  have he9k3TLRRL : e9k3TLRRL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TLRRR : e9k3TLRRR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TLRR : e9k3TLRR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TLRR
    exact E19B.Tree.all_node_of he9k3TLRRL (by decide +kernel) he9k3TLRRR
  have he9k3TLR : e9k3TLR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TLR
    exact E19B.Tree.all_node_of he9k3TLRL (by decide +kernel) he9k3TLRR
  have he9k3TL : e9k3TL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TL
    exact E19B.Tree.all_node_of he9k3TLL (by decide +kernel) he9k3TLR
  have he9k3TRLLL : e9k3TRLLL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TRLLR : e9k3TRLLR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TRLL : e9k3TRLL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TRLL
    exact E19B.Tree.all_node_of he9k3TRLLL (by decide +kernel) he9k3TRLLR
  have he9k3TRLRL : e9k3TRLRL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TRLRR : e9k3TRLRR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TRLR : e9k3TRLR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TRLR
    exact E19B.Tree.all_node_of he9k3TRLRL (by decide +kernel) he9k3TRLRR
  have he9k3TRL : e9k3TRL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TRL
    exact E19B.Tree.all_node_of he9k3TRLL (by decide +kernel) he9k3TRLR
  have he9k3TRRLL : e9k3TRRLL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TRRLR : e9k3TRRLR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TRRL : e9k3TRRL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TRRL
    exact E19B.Tree.all_node_of he9k3TRRLL (by decide +kernel) he9k3TRRLR
  have he9k3TRRRL : e9k3TRRRL.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TRRRR : e9k3TRRRR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by decide +kernel
  have he9k3TRRR : e9k3TRRR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TRRR
    exact E19B.Tree.all_node_of he9k3TRRRL (by decide +kernel) he9k3TRRRR
  have he9k3TRR : e9k3TRR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TRR
    exact E19B.Tree.all_node_of he9k3TRRL (by decide +kernel) he9k3TRRR
  have he9k3TR : e9k3TR.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3TR
    exact E19B.Tree.all_node_of he9k3TRL (by decide +kernel) he9k3TRR
  have he9k3T : e9k3T.all (E19B.rowQ 9 3 3 3 e9k3T) = true := by
    unfold e9k3T
    exact E19B.Tree.all_node_of he9k3TL (by decide +kernel) he9k3TR
  exact he9k3T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e9k3start : E19B.startQ 9 3 e9k3T e9k3start = true := by
  decide +kernel


private abbrev e9k4N := E19B.Tree.node

private abbrev e9k4Z := E19B.Tree.leaf

private abbrev e9k4U := E19B.unpack 9 8

set_option maxRecDepth 100000 in
private def e9k4TLLLL : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x19054d0995048150c8421950c8428a230ac684214509f0260a44c1a0a80e047) e9k4Z)
 (e9k4U 0x1501510534224321076524310751933aa10983a8b3294a708640e045) e9k4Z)
 (e9k4U 0x1949c105d09918814c54d0c84150c841d8ae270ec864208f12876432014788a9a0903b15c2e19cd08411e150ce684028f09354102762b83b439920823c19a1cc90051e0b0ec864208703543102763b43abb192081ea195d8c9004f50aaec648206e83453120763b25bab1a1081e929d58d0804f492eac684206e43435210763b19bb2a19081e8c9d950c804f462eca864206e23765432102809bab1a1081402d5d8c9040a00fe04c15058324) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x236013740521544321087642130ad88c33990a056c0d5d890c42b512ace468215a85f04312454250e04c087) e9k4Z)
 (e9k4U 0x45120456543623430211076542130908939a0a90347c35d9490c423a190ca680251509756413028d82c3299020c640dd5904c0a1d0acea842611683765432108106f813054250c44c126) e9k4Z))
 (e9k4U 0x6534430513504124322107625140322153b128a18110a5d895040c884cec4a8260442576521403220d3b290a1811065d949040c882ceca482604415d853186103) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x140094500d0c48841d950c842ba06eca6842154c1cc5914452148541c047) e9k4Z)
 (e9k4U 0xc28a868acc8a464402620aec68042f88a756342017c267823094290a40e046) e9k4Z)
 (e9k4U 0x43526651365532044302110547120635b85c2b1a0902842a1d4d08056a130ec84620b906867431205981abb211882c21959d0c4814d06eac86240a843765342015514bb2a19082602fc098260c82a145) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x6a2628a4cc0a86421e088a491854250e04c008) e9k4Z)
 (e9k4U 0x3011a90909a221900841bb21084dd061d8d08066a230ec86421390a763254109218e91b083310581a086) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TLLLR : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x502415554313324021057642013a788bab12018d3c29d58c50829a0caec268054d05f02491854248e046087) e9k4Z)
 (e9k4U 0x61746045654233125432100436102586f83c3b211883a41a1d908c419e0b0ce84620d303736120586f45abb219083a2295d90c8419d12ace86420d283756432107028bab219083610dd950c841ac530ca84620d625765432105005c32a11882801fc1184a130641c5) e9k4Z)
 (e9k4U 0x6543164545335624322011075642130508943aa1900a7c45d9490c4142190ae680429f09756340214d24bb2a1900a68c7c0982a0a80e0c5) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x1a88292212018918833a9920859c19e150c482ca07e08c2451854250c84a048) e9k4Z)
 (e9k4U 0x30101b082b22298a1910823980932cd41e1d508c424e0d0ec486032f05876432108d81b3aa1900cca455d90c84225070ac486031c45765432107c03f82308c290d052106) e9k4Z))
 (e9k4U 0xa82c6208aa2808666442108ea64206741874532103390b23a990819b059d14c840cd4394350640e084) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0xd84985914d09500c842194c9042be0d0ec864215103f04610a52260d054047) e9k4Z)
 (e9k4U 0x341561263513042043210754103268583c3290a183fc1a194c90420a0b0ac642810503854103268543bb290a183fa19d94c9042090aeac642810483765432107803f80a44c1a0a832126) e9k4Z)
 (e9k4U 0x50463617346321523524010875432106c8943aa1900b6446194d0841a6150ca68402d30968532410698334299200b4c159d4c9041850ccea64802c2857653421061253b29a100b0927c0982a0b046145) (e9k4N e9k4Z
 (e9k4U 0x62c0686a4024a8642068a4ec213891375642109c42a192bb084e185cd950842708aac6e48213829657324109c0cf226903511481c0c6) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TLLL : E19B.Tree :=
  e9k4N e9k4TLLLL (e9k4U 0x261543564154213432732056010876431021688bb2099028ac361d8d08405218ec82604a2b0b87634120148543b1a08108c261d908c044e0b0ec840622703576431021648c32099028aa355d8d084051190c82604a2a8b5763412014452bb1a08108a255d908c044d0aaec840622683756431021628b42099028a935d58d08405098d082604a2a4b7563412014253ab1a08108925d5908c044c8aeac840622643765423011212bb2a10188908dd950c840401aeca86240200bf00e02c383) e9k4TLLLR

set_option maxRecDepth 100000 in
private def e9k4TLLRL : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x114d89508501004cc841e15084c29206aec842614a83f0461284a188981a047) e9k4Z)
 (e9k4U 0x5366525234326145141230087632410688343b19200b44155d8d0841a114aec68402d0897564321068293ab21900b4147c1184a130460c5) e9k4Z)
 (e9k4U 0x56273251366351244403210875421304b8943a9218825c319d5084c12d24cea48620968c765421304b293b29218825933c034150640e0c5) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x150c8511000c84c841d950c842c631e049230a849188a80e028) e9k4Z)
 (e9k4U 0x100abab1ab22190a019083b2a10984cc49d0c5481a621aeca486212f0c865431029684c2b209814b416195040ca5606aec48621228c765432108206f812254250e04c106) e9k4Z))
 (e9k4U 0x5436143256243265350420110856421302f894329218817c31d94410c8ba0f0ca428604f06875314022d82c2b8982116c0dd59084c0bd24eca486205e8c865104322e43bb290a1813a199d4c5008b50acae260845a83756130422a21bb298a0115095d950c840900fe02a0a8321e4) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x132b09b210aa199008432a1908564461d50c4829a06aec486034e89f04312454250e04a067) e9k4Z)
 (e9k4U 0x232890a30a2a8210199083b2921883e431d94d040a1212eca428610706675341028244f81284a1c09426086) e9k4Z)
 (e9k4U 0x10289882a02a909219082bb219082ee06c89a288a40e025) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x144d0d144c80843c112862610c54248c454009) e9k4Z)
 (e9k4U 0x732643105012543210685432109cc1342a19084d6061d188c424a42aec864212491765432109e18d61c843150581a0a6) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TLLRR : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x150841158d14cc840841d950c842ae30e6820ca5550775621430a98333a9098254c1559c8410ea606eca864214607f02491854248c4540c7) e9k4Z)
 (e9k4U 0x14d8488558cc951010c8421d4c9041e60ccea64820f286756423107823780b0321605416066) e9k4Z)
 (e9k4U 0x148548d94984d1100c8419c950c055942cea48620ac92762543015630bb2921882b14b89381305416085) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x1840d48d510c840841cd04194ad20f0ca86421670668534201b382b2c21810d9c0dd950c842c40fe08c2491854248c4540a8) e9k4Z)
 (e9k4U 0x601456462433254320110643102759b83c3a9920847419e148d0063a0b0ec864212d036753421090452bb1a100c520dd950c80640a2eac864211443765432107d03f823094260c852126) e9k4Z))
 (e9k4U 0xe28ac0c24a268a8046642108ec642083428276541040a0c3a3190820c8a1c99504102430eca84207705547632104161193b2a08203055d18c84105446e4ca82080a1376542103b42b1c292081d925a0d49040ec53983a04c1c184) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x84c108d090c80440c9d95006b982ec64a8215c32d2562068a230a42a047) e9k4Z)
 (e9k4U 0x542454521343031210732654108630ec298c21305416026) e9k4Z)
 (e9k4U 0x1894589148410cd0c84161d0c841bf04b0e68402df81857432106fa142b9a100b7d055d8d0805cd22aec86420e68a756342017328bab219083992a70e4118581a105) (e9k4N e9k4Z
 (e9k4U 0xd590854d0d48104c8421590c40a86230ca68241430af0260a44c1a0a40e047) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TLLR : E19B.Tree :=
  e9k4N e9k4TLLRL (e9k4U 0x215d9d8054c1144910cc88421c9950406e450e4ca8023721876254101b8943b12a008dc461d9490406e150eca48023709372654101b511b932a008da84dd8950406d246ec4a8023691376524101b451bb292008da25cc9950406cc4e64ca8023661736254101b2939b12a008d945cd9490406c94e6ca48023649e20f00e243) e9k4TLLRR

set_option maxRecDepth 100000 in
private def e9k4TLL : E19B.Tree :=
  e9k4N e9k4TLLL (e9k4U 0x62753256473406543257431621010763215400e8b3b190a82074561d90c8403628ec6420a81d13876431200d8943b2188106c45d8c495003a1cec624a081d0d876342100d863b18902a0742e1d8d048036150ec682041b09432107650883c3b219080641a1d90c804320b0ec860421903863215400e4b43190a82072555d90c84035290c6420a81c93576431200d492bb2188106a4618c49500391d0c624a081c8d576342100d464318902a0722d5d8d04803514aec682041a89832107650843abb21908062195d90c804310aaec860421883683215400e2b34190a8207155d590c84034a8d06420a81c53756431200d293ab2188106945a0c49500389cd0624a081c4d756342100d263418902a0712dd58d04803494eac682041a49382107650823bab2190806119d590c804308aeac860421843762105430b13bb2a190805099d950c804284aeca86042142376210543090bbb2a190803859d950c8041c2aeca860420e13762015430907bb29a10803839d94d08041c1aeca680420e0b765432100603f80707a2) e9k4TLLR

set_option maxRecDepth 100000 in
private def e9k4TLRLL : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x22918a29a98200991083b2a109850c4a194c81069206cea842614683f0260a84a188981a067) e9k4Z)
 (e9k4U 0x814d985148090c50c8416190c841df0450eac820ed81874265106f88c3b2a10837c14dc915841bd426eac4820de89763542107312c329920839866d0d4218c81c105) e9k4Z)
 (e9k4U 0x8204ea2cec4a426c8068a64210ec8642095117631542049872190b283994361d50c8411e188462c0ae650b85743120478543b2190822c2490c4195cca0eb0e826408f06786423104582bb42109822c0d94c4109d050eaec826407a86576413203942ab3a09181ca0d58c5009d0496eac862407a4a756431203924b2ba10981c90d4d85081d045aeca864207a2c765432103914b3aa11881c89594810c5ccc1eeca86420600e765432102906bab218901482d5d904c80a40fe04c15064384) (e9k4N (e9k4N e9k4Z
 (e9k4U 0xd4549150c104c88419d50c842c513e08c250a44c188a80e028) e9k4Z)
 (e9k4U 0x1485994908cc514d080421950c40a52230ca682411d0a865342018984bb2a099049c1a194c9006360aeca826412286675423108742f813052260d0460e6) e9k4Z))
 (e9k4U 0xca248a8e2668c6a2644ca02810ea862405312875431022988c3a9a1081443219d08c409e0d0ce846024f0567543120294933aa188114a459d4d0840a118ace846204e86567423012742bab2118813119d5908c04988be02c0d016184) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x25362123514453201075642301ac88abb12180d6425d94850c2b60ccea862415103f02491854250e04a087) e9k4Z)
 (e9k4U 0xc8a8ae48ca262640642810ce80624fd05687401327e81ab3a18093f22561d040c9f906cae86204fc49857413027e22f823094290c41c0c6) e9k4Z)
 (e9k4U 0x1598904c5509510c0c841d950c8416d84ec8a6402b6c1753642015630bab1a1082b14b614c1305416085) (e9k4N (e9k4N e9k4Z
 (e9k4U 0xc8511010c84c843c11849230a849188a80e009) e9k4Z)
 (e9k4U 0x18c9184dd88501550c8421950c84266230ac684213309632105478583c32992084fc1a1950c8425e0b0ac862412f03643105279e43abb219084ea195d90c842450aace862412283765432107f03f813052260d054166) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TLRLR : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x310812a119aa1a0810842b209905341a1d490c06a20acea486034c85f04612454248b046067) e9k4Z)
 (e9k4U 0xaea2c0caa84024686420eca86420ef03345276106e489bab2108372150c95d841b8c2e6ca8420dc45563724106e14b2b99208370679134511481c0e5) e9k4Z)
 (e9k4U 0x114985855158550cd08c84021d50c80546230ae86240a10a5874132050833b42109827c0d5d904c81390cace824609a83756431204e2532ba10982690fc0982a0c81a105) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x1145414d0cc9004842158850c2ce0de08c249184a228d046028) e9k4Z)
 (e9k4U 0x5424064156351343022108753142093833c2a118846c159d4d08062912cea846212c85765431209428f823092260d0460a6) e9k4Z))
 (e9k4U 0x5461201546451764352033210743210563e89c3aa18901ec4a1d50c408e622e8624a0c7d0d875342103d8643a9a0091cc258c84151cc60f0ea846207906875423013582c3a920189ac0e10c84158f926cea862407a92675431023948c21892831f2359d4d0840f518cea680247289832105473143b3aa11881e2199d508c04d50acea480626a83652104383b23bab219081d119d590c840d08aeac682406843765431202c09bb29a10816035d950c840980fe02c0d054364) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x1884c990d145500c841d0c4149ac20f0ec864215f0687542301ac82c2ba1018d640d5d90c842b50ceca864214407f04612252260d0540c7) e9k4Z)
 (e9k4U 0xa8c8caa868a40460642210ec428610906567241038444f8230942509426046) e9k4Z)
 (e9k4U 0x104995c111598d4d048c80421950c409c2228e624ca0dd0e875432106b86432a189033c28d8841d516e0ef0a82640d306785423016582c32a1018b340dd484190dbd0ecea82640c286675423015f42abb21810b1a0dd950c4818094eac86042be437654321055073b2a19082681fc0982a0c852205) (e9k4N e9k4Z
 (e9k4U 0x2561353231540443210f0230a434150640e007) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TLRL : E19B.Tree :=
  e9k4N e9k4TLRLL (e9k4U 0xc0a4e0a86c6408a4886642210e6ca4202f21876352101788c3b299080bc251cd948405d428ec6a4202e91476532101744ba1b29080b985d18d48405ca2e8ca64202e49e20e80e123) e9k4TLRLR

set_option maxRecDepth 100000 in
private def e9k4TLRRL : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x130152024543210d85308629130682a007) e9k4Z)
 (e9k4U 0xcaa6c6a862a4c846242800ec620a84ed07876413206883433a1900b3415a1d0c0859a06aec68042ce8a576430216541bab1a100b3931d590c805948b0ea82640d826765432105a073b2a19082781fc1184a14852165) e9k4Z)
 (e9k4U 0x75426046355646402313210876342014c84c3399200a64155d8d08053112ace648029885756324014b22bb29a100a58a7c0581a04c1c0c5) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x82428628006486421e08a230a24a190a40e008) e9k4Z)
 (e9k4U 0xa242ac820c68a686044210ea826051105785421308c81b3a9a00944a255d9084c255070ac826051245765432108306f823094250c44c0c6) e9k4Z))
 (e9k4U 0x56687455612443132302106745321032512b9b2108172851d948c40c512ec8a64206462753642102e30ba32918818925d9094c40ac63d0960680e0e4) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x1a8902ab2192200990843389021d440d5d88410ea106eca864214a07f04511851250c852067) e9k4Z)
 (e9k4U 0x84a2c4ca86480680624210ca86204fd11785423018382c32a1018c240d9d508c06050aaec860430483756430218121f813054190a41c0c6) e9k4Z)
 (e9k4U 0x8ca0208c08acae6826644208e6402cad513765421306989432a098134445d9490c419e18eca68204cd09765214306583342898213240d9d4d04098d12cea48062bc83756413026128bb2a19082984fc094250e04a165) (e9k4N e9k4Z
 (e9k4U 0x2011054254321076542310a01c632a4e11305416026) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TLRRR : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x1944159090c4cd0808421d90804eb222cea486035285f04312454248e046047) e9k4Z)
 (e9k4U 0x2a3092a32b221919809083b2a1081bf4461d50c841f6190ca86240f90a765431207b257813054190a40e086) e9k4Z)
 (e9k4U 0x31526435564543403202110765421305a893b2a1081a7c46194d04096612d0a62804b305576204135342bab12009a9927c0982a08c1c0c5) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x9302991a201a908843aa118859c15e15084c2ce07e08c2491854250c44c048) e9k4Z)
 (e9k4U 0x1950480d08d10c80441d950c8426e0664eca8031ec1763254108f19692b08a230a42a066) e9k4Z))
 (e9k4U 0x114c5d0c1184c59498c95084010d88415ce2270ac862408f12875432014588a31892839c436194d08411e190ae680428b09243106572e83c3b219082341a1d90c8410a0b0ce682408503653104274043abb219081e2195d90c840d50aace682406a83756340213924bab1a0901b10dd950c804e462eca864206c25756431202f09bb29a10817835d950c8409c0fe04c150542a4) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x32147052613654321076543210af88b3a9a10857c2595cc9042be0aace642815f03f02491854250e04c087) e9k4Z)
 (e9k4U 0x1018211821218a19087124291248e80e006) e9k4Z)
 (e9k4U 0x5361127136354254043210875432017088aa109833ab42e1d4d0841d2150ea68402cf09452103675683bc2992083a419e14c90059e0b0ea86420d103643102577343abb2118838a195d908c41810aaec84620c283463120577325bab2190838929d590c8418092eac86420c243765432104e05b3aa11882701fc0982a0c858245) (e9k4N e9k4Z
 (e9k4U 0x15911490550ccc0488419d4d08428514eca864034251f0461284c190a40e047) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TLRR : E19B.Tree :=
  e9k4N e9k4TLRRL (e9k4U 0x364514510756331475240362210743210651a89c3b2190810c4a1d90c8048622ea6284c0410e753142062086c3b219080fc314c8501d856170ec864203b0a876432011d84a918823b0ac1e19d08c40760d0ce846023b05876432101c81c21908328d24d5d90c8408524aec8640242918531426020474298a103102355d90c8407d19064280ec2a8b576432101d452bb219008ea2608c411d8550eace846203a86567423011d42abb219080e20dd0c409946c8eeac846203246756423011922bab211880c10dcd0481946c56eca86420322a765432011914bb2a19080c08dd950c8405826e84062ca2e0f7654321014073b2a19008a035d950c8404416eac846202207f016068503) e9k4TLRRR

set_option maxRecDepth 100000 in
private def e9k4TLR : E19B.Tree :=
  e9k4N e9k4TLRL (e9k4U 0x48756874656051435041233221087624130108543b12081884261d8850c0420d0ec4280621055762413010452bb12081882255d8850c0410caec4280620857562413010253ab1208188125d58850c0408ceac4280620457652413010153b292081880a5d94850c0404ceca428062025f007026203) e9k4TLRR

set_option maxRecDepth 100000 in
private def e9k4TL : E19B.Tree :=
  e9k4N e9k4TLL (e9k4U 0xdd915895d09518d04d485cd884001d948410c22270ec842600f12876421030788bb2890218442e1d8904c01e150ec482060f09765102430883c3b10a1803c1a1d88500c1e0b0ec420860d03865210430849abb2109803a495d90840c1d230ca24086108b5762413007452bb1208183a261944090c210eaec428600e86576214030742abb108218320da148410c20a6eac842600e52756421030728b42890218412dd58904c01c94eac482060e49685102430823bab10a1803919d588500c1c8aeac420860c43658210430819bb2a1098038c9d950840c1c62cb024086102b7652413007153b292081838a59604090c204eeca428600e26765214030712bb2908218308dd950c8401426eca684200a0b765324100503f8038562) e9k4TLR

set_option maxRecDepth 100000 in
private def e9k4TRLLL : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x1499915450c4810cc8415d90c4828522eac684214249f046118521a0a80e047) e9k4Z)
 (e9k4U 0x61521543451423321005864321076c12c193200bb6061cc99405be230eca6420df06472356016f50a3ab118837a2ad0d4218c81a0c5) e9k4Z)
 (e9k4U 0x8ee0a4ca268808642a64210ea864208303764321053f61bab2190824b08c9d5904111826e84ca20709137654210384293a31a881920dcc915840e0c2e6ac48207049726453103221bb1aa1081f0959d4c9040f833a8aa0c81c184) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x201016543210c6549c234150640e007) e9k4Z)
 (e9k4U 0x94d8409d9d4550d0c08421590c40a42230ca68241210a534102768683c329920849c1a1588d0064e0b0ca864211103734102659243b3aa118848a1995c90c06450aaec864210e83765432107b03f813052260d052166) e9k4Z))
 (e9k4U 0x2a1bb23932b0baa2a0999010843b2188112c461d8d048096150ec840624903576431022548abb1a09012a295d9080c49106eac862044a517563412025253ab210189210dd95080c48c47e01c0581a144) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x28b13281a211a18108839a082935741e1d508c42b60d0ea846034f0586743120ac81b3aa190855a2559d0c4829d06eca864214207f04612852260c4540e7) e9k4Z)
 (e9k4U 0x328aa3232a2919219008843b211884041a1d908c41f20aeac86420fc51865423107d12f823094260c816086) e9k4Z)
 (e9k4U 0x42157521146432054303210876432105188c3b219082d425e1908c416a0aed084260b503576413205542ab3a09182aa0dd590c4815492cae84260aa43765432105514b3aa11882a897c0982a0c81c145) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x264462ca80642198b240d8431150581a008) e9k4Z)
 (e9k4U 0x28b09810ab2a21921900823988132ce41e1d504c82420d0ec846033305876413209481c3989032ce22d9d50c4824114aec864033289576431209441bab21900c812615908c06408aeca86420fc0b865423107e03f823094290c458186) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TRLLR : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x19c5440d510d50c8084219504c82a20d0ac286055105f04610652260d052047) e9k4Z)
 (e9k4U 0x101010484c8cc85034952648e00e005) e9k4Z)
 (e9k4U 0x1194c9914d90c59448c0850219cd084142150ce68402a10968732410508334399200a84155d8c9041390caec648029c85756342104e253ab1a100a7127c0982a0b026105) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x40a424a82866a0421e082a491854250e046008) e9k4Z)
 (e9k4U 0x39008302b2a2128a1918843aa09904bc1a1d908c42220acea862412e8a576432108844f823094218c858086) e9k4Z))
 (e9k4U 0x3a3289a833a9a19290b219008432a10981cc4a1950840ce622ea42c860710e752164033886c3a9a1081bc321d4d0480da150ea682046d0986531420358343298a011ac15d95084c0e524eca8420672918521643038474290b2019c2359d4d0840dd18cea682406c8a675341023644bb298a101aa19d94c5008d50aeca628406846765314023422bb2a190815039d950c804a81be02c0d0462c4) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x6226442a8a806420eca864216103cc5918431150581a027) e9k4Z)
 (e9k4U 0x108559505194c1080cc8419c8410d61a0ecea428610106875324108482bc2918a04240d5d8c85020506eac468210245765432107903f8118521a0a8320e6) e9k4Z)
 (e9k4U 0x51104264541233432010865432106f81a9bb210836b055d8d0805a922aec86420dc8a376542105b41bb192a08310c74958310581a0c5) (e9k4N e9k4Z
 (e9k4U 0x2314545213240543210f01489834150640e007) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TRLL : E19B.Tree :=
  e9k4N e9k4TRLLL (e9k4U 0x54453262461556241633201047635210154923b1a9008aa451d94c84055148eca64022a897463521015293a31a9008a945d194c8405494e8ca64022a497643521015193b21a9008a8c5d914c8405454ec8a64022a29f04700e183) e9k4TRLLR

set_option maxRecDepth 100000 in
private def e9k4TRLRL : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x2a484a8a460806624210ec840634903f045114511c0981a027) e9k4Z)
 (e9k4U 0xac8a2a86846a24842600eca86420ed03345276106a48a192bb08351879134511481a065) e9k4Z)
 (e9k4U 0x219d159054945114ccc08842159084c132250ca48620990c756421304c493b29218826233c054150640e085) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x8a2ca846004626421e086248a849188a80e008) e9k4Z)
 (e9k4U 0x15050159509508ccc04841e18410ca360cb0c280471a897562431096267823094218a84a066) e9k4Z))
 (e9k4U 0x144d1d0d45918548cc10940841d50840d8c6270ec864206112876432012988c3b1a10097c2619cc9004be0b0ec864205b03854210363149abb21908182495d90c804a522aec684025e89567324012f42abb2190816a0dd58c9004b08aeac846205443765342012c14bb2a19081508dd950c8409427e02c0d01c224) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x153205554124403231085640321a78342b20091d640dd950c04a9d12eca820655883f04612851250c84a087) e9k4Z)
 (e9k4U 0x450626450145433312210765243107d864329a08141c25a14c50820e0ccea628410286765341028124f81305415094260a6) e9k4Z)
 (e9k4U 0xcea840a842aea6682c64020e68420cac51386542130618942b20901b0c4619490c4182190ac48206bf09865214305f8342b010a1af40e0d0841958926eca84260c292756412036148bb29218830231d589040d7d12eca42860be86756021435e41bb2a19082904fc054250e04a1e5) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x80550c408843316481b05444a188581a009) e9k4Z)
 (e9k4U 0x57536165204431432210562104389283c3b219084fc1a1d90c8424e0af0c682412703576431209048abb218904720dd58d08424092eac684211c45765432108003f82308c290d054126) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TRLRR : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x2282b2091a29989010843390821d340d5d84900e990aeca864214807f04312454248c454067) e9k4Z)
 (e9k4U 0x82ca4a8ca28a8660644210ec84620f506576423107943781304c1905416046) e9k4Z)
 (e9k4U 0x3a93209229aa128318819083b18902a2b42e1d4d04813a150ea68204ab0987532410588343aa1018a9c0e18c481515916cea682409c8a675341025544b3a992082c2199d5080c54d06eac84620ae46756431205221bb2a19082582fc058190b02a1a5) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x19048d08554d0c804219d0c806ce13e0892451854250e04a028) e9k4Z)
 (e9k4U 0xc62a8c06a6446a84802210ea826411d06875423108982b3aa1890472299d50c8422512eca864211449865423108a22f823094290b0460c6) e9k4Z))
 (e9k4U 0xc0e48a8c8c48646aca2262400eca842608b12765421034588bb18aa1022439d8c55009121b0ea86420870c8653412042854329a08121425a14c50810a0cd0a6280485055762043135432bb102099aa15d58900c4d494eac480266a497654321037163b2a190816839d950c804b41be04c15046204) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x19218a8092a181082b9b120857285d58d0842b8a2eca864216031cc59206c2150581a067) e9k4Z)
 (e9k4U 0x356541435352043012210678231408381ac3990a041a0e1588d0420c8aeca648210625765432107a03f82288c290a8320a6) e9k4Z)
 (e9k4U 0x40517546540263341532210562410376289b3aa10983a44a1d50c8419a22ca42860ec50d7652431074863c29a090334261d4850c19a0af0a24680cd03576241305f44abb099202fa0dd5908c417ca2eac62840be45675421305809bb2921882c037c094250e04c1c5) (e9k4N e9k4Z
 (e9k4U 0x26aac8a848640862420cea864034491f046118521a0a40e027) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TRLR : E19B.Tree :=
  e9k4N e9k4TRLRL (e9k4U 0x254376437072643215326154100753412061e8ac32a11880ec51d4d040987a270ca842603b12875431021c88ba98a1030f43619490c407618ea62804c3d0b865241301d8543a9a0810e42615c410c8720b0ae206843903853412061e4abb2a11880ea5214d040987926eca842603a92675431021c48c298a1030f235d9490c4075190a62804c3c8b765241301d4533a9a0810e22595c410c8710acae206843883756104321822bab081a10c10dd950c4086062eca68204302976542310130abb2a10980984dd9490c404c1aeca48260260bf01604c403) e9k4TRLRR

set_option maxRecDepth 100000 in
private def e9k4TRL : E19B.Tree :=
  e9k4N e9k4TRLL (e9k4U 0xcea86e44a806864a06c422a8210eca86201703754632100f499bb12a0807248dd8950043922ea86c4201e8b376524100e451bb2920087225d50c98403d0e6eca84201c86376542010e42921bb2880420d5d18c8403ca6e6c4a8201c52736254010e28aba1b1080792dcd9490403894e6ca48021c49574326100f23b9b2a10807119cd950804388a846eca201043547632100f19bb192a08070c9d8c950043862a8e6c4201e2b763524100e153b1a9200870a551cc98403c4eec6a84201c26763542010e12a193b2880408dd9490c402026eca84620100b765432100803f8238442) e9k4TRLR

set_option maxRecDepth 100000 in
private def e9k4TRRLL : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x184c950948c10050c841d95084c28a250ca820654b03f0244a84a1c0981a047) e9k4Z)
 (e9k4U 0x8c2c0a8ac6a8a46846402210ec42860cd06867314026481ab392081b32255d8d048191070ac82604d2517654312069193b2a19082c84fc1184a1284a0e5) e9k4Z)
 (e9k4U 0xa88a08a824026466420eca864209038764352103f18c32299009f8a9a150c084fc39a4a93240e084) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x2688a4a640a286421e08c244a44c1a0a80e008) e9k4Z)
 (e9k4U 0x2b0128820a1a19108432a19084940dd590c8063d82eca684211ea2576432108641e62c84a188581a086) e9k4Z))
 (e9k4U 0x3562464532124535430160210875421302c8943a9218816431d884150cae0f0ea428604d06875214032a82c3a890219540d9d5084c0b124cea48620588c862105432b43b3a90a18132199d48500ca90acea240865483765421302c293b29218816131a084150cac8eeca428604c46765214032a22bb2890219510dd950c8408c0fe01a0a832264) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0xc904d44150c88421590c806ba830ca684215d22cc391064a188581a047) e9k4Z)
 (e9k4U 0xcea862a864aa0840624210ca48620f70c856241038184c3290a1840c19d9490c41ed18eac482070289765214308143780a84a1c094260c6) e9k4Z)
 (e9k4U 0x115504d959108c480c84115c98c416d228eac4620b689736524105624bb192a082b0c7c11c290a80e085) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x40c91108cc40843c112862451458228d046009) e9k4Z)
 (e9k4U 0xcc046202a48a864210ea864213d0376432150a061bb2a19084c309d94d08066182cea648210a83763542108521e62c831150581a0c6) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TRRLR : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x2922288229a198109084329920854c1a1948d0069a0acea682414e8af04612852248b046067) e9k4Z)
 (e9k4U 0x32931a90189928220b219083b1882a13bc1e1d900c85c20d0ce80624e105687401327081c318a8213ba2d5d90c085c114ace86024e089587410327041b418aa013b935d590c805c098cae86204e049857413027022b1c0aa103b8b9d950c841c058cea86240e02a8754132070133b102a18ae83dd950c841441ceac86402a20d576430215105c3b20190a881fc1184a148622a5) e9k4Z)
 (e9k4U 0xa29b30a128aa2a01181908432a10982ac4a1950840d36230ea68204a909865314025382bb2a10982aa49d950840d3522cea68204a889765314025342bb298a0129117c0581a08c1c125) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x144804d0d408841d950c842d20798b2305444a188581a028) e9k4Z)
 (e9k4U 0xa22a6a200a68864420eca864213503765342019818e62c8c1150581a046) e9k4Z))
 (e9k4U 0x30a8a01009b2b21a12990843b219081dc0e195080c4fd86cae8642070c2657342013860c2b210189fa8d9d50c840e144cea6840270a1376542102b41bab1a1009f145d590c840f894e6ca84206243765342013e18bb2a19081f0a9d8d50840c44798b20581a1c4) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x4806a6a4a862420eca684036031cc59206c1150581a027) e9k4Z)
 (e9k4U 0xa32129a9212821811888433a1900c2415a1d0c0861206aec860430683756432018322f823094290a41c086) e9k4Z)
 (e9k4U 0x26158605375640432143210743510267289c32a109838c4a1950c8418e22e862a40ce50d8652431071864329a09031c26158c50818e0b0ac26480c703843510267249bb2a109838a49d950c8418d230862a40ce48d7652431071463b29a09031a25d58c50818d0aeac26480c683765421305709bb2921882b837c054250e04c245) (e9k4N e9k4Z
 (e9k4U 0x6544154525130233210f04511852150640e007) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TRRL : E19B.Tree :=
  e9k4N e9k4TRRLL (e9k4U 0x635475413607465332465021210652413071a8ac3aa11880cc51949040dc6a270ea842603312875421031888b290a1838d4361d490c406618ca42806e350b87524130198543a920818c4261d44108c620b0ea204863103852413071a4ab3aa11880ca52149040dc6926cea842603292675421031848c290a1838d2359d490c4065190a42806e348b67524130194533a920818c2259d44108c610acea204863083582413071a2abb2a11880c951609040dc68a6eca842603252765421031828ac10a1838d135d9490c406498b042806e344b7652413019253b2920818c125d944108c608aeca20486304376542310120abb2a10980904dd9490c40481aeca48260240bf00e04c503) e9k4TRRLR

set_option maxRecDepth 100000 in
private def e9k4TRRRL : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x110401432433210e24e11451118581a007) e9k4Z)
 (e9k4U 0x65143734043625523420110768214306582b3c091a032c0d618904c19512b0e26480ca83856423106528c2b98a1032915d950c8419462cea68240ca29675421305c09bb2921882e037c1184a1284c145) e9k4Z)
 (e9k4U 0x1d45185189518514cc8c0842195084c13a250ea862049b11865243104e8643a9a00926c25d95084c13924cea862049a91765243104e4633a9a00926a27c0581a0a80e105) (e9k4N (e9k4N e9k4Z
 (e9k4U 0x158480d0c508c09442158d0482ca13e08a249184a228e046028) e9k4Z)
 (e9k4U 0x46465415235341322010785340128d84c3b21018c640d5d904c0a290aeac48621264c765432108406f82288a288e04c0a6) e9k4Z))
 (e9k4U 0x824ce6c842c266840a86a0420eca28640650e765143023286c3b21908144321d50c480be150ea862045f09857413202f8342ba098117c1619450c80c91d0ca28604648d57643210284633aa189017a299d50c408bd12cae826405e86657413022f42bab2099016119d5904c08b08aeca86240582a765431022c14bb2a190812839d950c804941be02c0d026284) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0xd9548559104d080c8421d4d0482b214cea862055891f04511852248e046047) e9k4Z)
 (e9k4U 0xa4ac40804a66286420ce8a46210ca1753642108530f2268461504c1a046) e9k4Z)
 (e9k4U 0x115d84d14c18d49908c8044190c841d5b6270ca86240d912685413026c88bb29218835c32194d04099612d0a62840cb06875432106481b3a98a102fa195d908c057906eca68204be49756432105e21bb2a19082a04fc0982a0a84a185) (e9k4N e9k4Z
 (e9k4U 0xa2428aa6284664280068a4ec213491432576109a30f226903511481a046) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TRRRR : E19B.Tree :=
 (e9k4N (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x521056552334341021086532410ad8343b219085340dd94d08429d12aec864215283f04612852260a84a087) e9k4Z)
 (e9k4U 0x156435162514532034210875432017e88bc29920840419e14c9005f20aaec84620fe86576423107b42f813054190b0160a6) e9k4Z)
 (e9k4U 0x45341525435324302110547263015b48aba311882da2bc11c290a40e045) (e9k4N (e9k4N e9k4Z
 (e9k4U 0xc9040150c48841d94d0842d18398b240d4452148541c028) e9k4Z)
 (e9k4U 0x2889328a0291a181083b2a19084e40d5cd890423d42eac684211e51765432109818e62c8c2150581a086) e9k4Z))
 (e9k4U 0x33831a29a29209a091908043aa19082040dd95084c12186eac8642088c2753264014460a39932809c2451d94c840e10c4e8c6a205c83742356013830ba2b11881c129c9914c40b887a8aa0c81a144) (e9k4N (e9k4N (e9k4N e9k4Z
 (e9k4U 0x100d488c05950c841a150c842c304d0a684036181ac3908631150581a047) e9k4Z)
 (e9k4U 0xc40a2c8aaa48866602420eac842611512756412038988bb29218845431d945008e2612eac208651106567104328743781304a228d0460c6) e9k4Z)
 (e9k4U 0x2b33a991082809a2190843aa190839c0dd90c8415d586eca86420dcc2765432106a60aba31188312851d948c415906eac86420c451745632105621bb2a1908390c73164150581a125) (e9k4N e9k4Z
 (e9k4U 0x322a9892a29181a090843aa099050c1a1d908c068a0b0ac846034245f04612852188b016067) e9k4Z)))

set_option maxRecDepth 100000 in
private def e9k4TRRR : E19B.Tree :=
  e9k4N e9k4TRRRL (e9k4U 0xae0a8c6a862c8646402a84210eca64203703756421032251aba3190810288dc9950407942ea8c420644935764321020491bb12a080f244dd950840690a4aec68202a83576421032231baa3190810189cc99504078c2ae8c4206445375643210202939b12a080f145cd950840688aa4ec68202a43653724101a14bb12a1880a88d95cc90406832eca486202a13e44d01c2a3) e9k4TRRRR

set_option maxRecDepth 100000 in
private def e9k4TRR : E19B.Tree :=
  e9k4N e9k4TRRL (e9k4U 0x1d9148d491891cd558d850c844021d508c4046290ea842602312875421031188c3a9218808c321d4904c046150ea48206230967542310114a33aa109808a499d50840c4522cea48620228c67524130114533a9208188a25d9508c4044a8eca842602252765421031128bb29218808931d94904c04494eca482062249f00e00e243) e9k4TRRR

set_option maxRecDepth 100000 in
private def e9k4TR : E19B.Tree :=
  e9k4N e9k4TRL (e9k4U 0x3129b9aa3b131a2aa31021908843b0aa1804c461d9450c026130eca8260130587654310098193b0aa1804a449d9450c025124eca82601285276543100941b930aa1804945c99450c02492e4ca82601245726543100921bb10aa18048c5d89450c02452ec4a82601225762543100911f803c202) e9k4TRR

set_option maxRecDepth 100000 in
private def e9k4T : E19B.Tree :=
  e9k4N e9k4TL (e9k4U 0x24ace4e8acec28aa86430c68026e400eca86420091c76543120048d3b2a1881024661d90c8400e30eca82640091676541302048ac3b2118801c51d95040c812270ec842600712876421030388bb28a19002439d9450c08121b0ec48620070c765140320485c3b1209801c2a1d89040c0e12eca20864090787621430038343b10a0181c161d88410c0e070ca86420089c86543120044d432a1881022655d90c8400d310ca82640089686541302044aabb2118801a52195040c81126aec842600692576421030348c328a1900223a19450c08111aaec48620068c865140320445abb1209801a295d89040c0d130ca2086408875762143003432bb10a0181a155d88410c0d06d0a86420085c68543120042d342a188102165d590c8400cb0d0a82640085668541302042abab2118801951a15040c810a6eac842600652756421030328b428a19002139a1450c08109aeac48620064c685140320425bab1209801929d589040c0c92d0a2086408477562143003233ab10a0181915d588410c0c86cb086420083c65843120041d32c21881020e5d950c8400c70cb082640083665841302041abb2a1188018d1961040c81066eca842600632765421030318b2c0a190020b996050c08105aeca48620062c658140320415bb292098018a9d949040c0c52cb02086408277652143003133b290a0181895d948410c0c46eca86420041e76543201020ebb2a190800871d950c0840836eca86240021a76543102010cbb2a01908105dd9504c80042ceca826040215765410320109bb2821908103dd9450c80041ceca28604020d765140320105bb2882190081fc0be1) e9k4TR

set_option maxRecDepth 100000 in
private def e9k4start : List (ℕ × ℕ × ℕ) := [(15,0,18019813221),(23,0,18020304741),(27,0,18020331621),(29,0,18020333061),(30,0,18020333136),(39,0,18027186021),(43,0,18027212901),(45,0,18027214341),(46,0,18027214416),(51,0,18027581541),(53,0,18027582981),(54,0,18027583056),(57,0,18027602181),(58,0,18027602256),(60,0,18027603216),(71,0,18121557861),(75,0,18121584741),(77,0,18121586181),(78,0,18121586256),(83,0,18121953381),(85,0,18121954821),(86,0,18121954896),(89,0,18121974021),(90,0,18121974096),(92,0,18121975056),(99,0,18126868581),(101,0,18126870021),(102,0,18126870096),(105,0,18126889221),(106,0,18126889296),(108,0,18126890256),(113,0,18127134981),(114,0,18127135056),(116,0,18127136016),(120,0,18127147536),(135,0,19379849061),(139,0,19379875941),(141,0,19379877381),(142,0,19379877456),(147,0,19380244581),(149,0,19380246021),(150,0,19380246096),(153,0,19380265221),(154,0,19380265296),(156,0,19380266256),(163,0,19385159781),(165,0,19385161221),(166,0,19385161296),(169,0,19385180421),(170,0,19385180496),(172,0,19385181456),(177,0,19385426181),(178,0,19385426256),(180,0,19385427216),(184,0,19385438736),(195,0,19448074341),(197,0,19448075781),(198,0,19448075856),(201,0,19448094981),(202,0,19448095056),(204,0,19448096016),(209,0,19448340741),(210,0,19448340816),(212,0,19448341776),(216,0,19448353296),(225,0,19451289861),(226,0,19451289936),(228,0,19451290896),(232,0,19451302416),(240,0,19451425296),(263,0,35485976421),(267,0,35486003301),(269,0,35486004741),(270,0,35486004816),(275,0,35486371941),(277,0,35486373381),(278,0,35486373456),(281,0,35486392581),(282,0,35486392656),(284,0,35486393616),(291,0,35491287141),(293,0,35491288581),(294,0,35491288656),(297,0,35491307781),(298,0,35491307856),(300,0,35491308816),(305,0,35491553541),(306,0,35491553616),(308,0,35491554576),(312,0,35491566096),(323,0,35554201701),(325,0,35554203141),(326,0,35554203216),(329,0,35554222341),(330,0,35554222416),(332,0,35554223376),(337,0,35554468101),(338,0,35554468176),(340,0,35554469136),(344,0,35554480656),(353,0,35557417221),(354,0,35557417296),(356,0,35557418256),(360,0,35557429776),(368,0,35557552656),(387,0,36309176421),(389,0,36309177861),(390,0,36309177936),(393,0,36309197061),(394,0,36309197136),(396,0,36309198096),(401,0,36309442821),(402,0,36309442896),(404,0,36309443856),(408,0,36309455376),(417,0,36312391941),(418,0,36312392016),(420,0,36312392976),(424,0,36312404496),(432,0,36312527376),(449,0,36343849221),(450,0,36343849296),(452,0,36343850256),(456,0,36343861776),(464,0,36343984656),(480,0,36344967696)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e9k4T : e9k4T.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
  have he9k4TLLLL : e9k4TLLLL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TLLLR : e9k4TLLLR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TLLL : e9k4TLLL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TLLL
    exact E19B.Tree.all_node_of he9k4TLLLL (by decide +kernel) he9k4TLLLR
  have he9k4TLLRL : e9k4TLLRL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TLLRR : e9k4TLLRR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TLLR : e9k4TLLR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TLLR
    exact E19B.Tree.all_node_of he9k4TLLRL (by decide +kernel) he9k4TLLRR
  have he9k4TLL : e9k4TLL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TLL
    exact E19B.Tree.all_node_of he9k4TLLL (by decide +kernel) he9k4TLLR
  have he9k4TLRLL : e9k4TLRLL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TLRLR : e9k4TLRLR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TLRL : e9k4TLRL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TLRL
    exact E19B.Tree.all_node_of he9k4TLRLL (by decide +kernel) he9k4TLRLR
  have he9k4TLRRL : e9k4TLRRL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TLRRR : e9k4TLRRR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TLRR : e9k4TLRR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TLRR
    exact E19B.Tree.all_node_of he9k4TLRRL (by decide +kernel) he9k4TLRRR
  have he9k4TLR : e9k4TLR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TLR
    exact E19B.Tree.all_node_of he9k4TLRL (by decide +kernel) he9k4TLRR
  have he9k4TL : e9k4TL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TL
    exact E19B.Tree.all_node_of he9k4TLL (by decide +kernel) he9k4TLR
  have he9k4TRLLL : e9k4TRLLL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TRLLR : e9k4TRLLR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TRLL : e9k4TRLL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TRLL
    exact E19B.Tree.all_node_of he9k4TRLLL (by decide +kernel) he9k4TRLLR
  have he9k4TRLRL : e9k4TRLRL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TRLRR : e9k4TRLRR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TRLR : e9k4TRLR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TRLR
    exact E19B.Tree.all_node_of he9k4TRLRL (by decide +kernel) he9k4TRLRR
  have he9k4TRL : e9k4TRL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TRL
    exact E19B.Tree.all_node_of he9k4TRLL (by decide +kernel) he9k4TRLR
  have he9k4TRRLL : e9k4TRRLL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TRRLR : e9k4TRRLR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TRRL : e9k4TRRL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TRRL
    exact E19B.Tree.all_node_of he9k4TRRLL (by decide +kernel) he9k4TRRLR
  have he9k4TRRRL : e9k4TRRRL.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TRRRR : e9k4TRRRR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by decide +kernel
  have he9k4TRRR : e9k4TRRR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TRRR
    exact E19B.Tree.all_node_of he9k4TRRRL (by decide +kernel) he9k4TRRRR
  have he9k4TRR : e9k4TRR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TRR
    exact E19B.Tree.all_node_of he9k4TRRL (by decide +kernel) he9k4TRRR
  have he9k4TR : e9k4TR.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4TR
    exact E19B.Tree.all_node_of he9k4TRL (by decide +kernel) he9k4TRR
  have he9k4T : e9k4T.all (E19B.rowQ 9 3 4 4 e9k4T) = true := by
    unfold e9k4T
    exact E19B.Tree.all_node_of he9k4TL (by decide +kernel) he9k4TR
  exact he9k4T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e9k4start : E19B.startQ 9 4 e9k4T e9k4start = true := by
  decide +kernel


private abbrev e9k5N := E19B.Tree.node

private abbrev e9k5Z := E19B.Tree.leaf

private abbrev e9k5U := E19B.unpack 9 5

set_option maxRecDepth 100000 in
private def e9k5TL : E19B.Tree :=
 (e9k5N (e9k5N (e9k5N (e9k5N e9k5Z
 (e9k5U 0x8c2ac0a480268864210e6a8421790b39aa1085d43d83305416044) e9k5Z)
 (e9k5U 0x4756746505145041233221087643120642a1d90c40990987641320641a1d904c099055764312062295d90c4098895764132062195d904c09885756431206129d590c409849756413206119d5904c098457654312060a9d950c409829765413206099d9504c09825f807026203) (e9k5N e9k5Z
 (e9k5U 0x1584d41408490c843e08e2489426005) e9k5Z))
 (e9k5U 0xa68c8c4a64e848c6642ea20210ec42086a85c3b2990826150eca6402984c3b100a1aa0f0eca462098343b29180a60b0eca6420881abb10821a9168eca642094523b29900a512aec40286a43a3b29188250c8eca4602942a3b299082106eac42086a25ba3299082494e8ca6402924bab100a1a88ee8ca46209233a329180a48ae8ca6420821bb290821a856ec8a64209153b229900a452eca40286a13bb229188244cec8a4602912bb2299082046eca86420709bb2a19081816eca84620603fc0383e2) (e9k5N (e9k5N e9k5Z
 (e9k5U 0x1815015051504ccc88421590c40b30986541320cc19d590c40b28976541320ca1be04a1287026085) e9k5Z)
 (e9k5U 0x3212a8b22298a3191810843b2990846128eca6421144ba3299084493f0160680e064) (e9k5N e9k5Z
 (e9k5U 0x201303216543210f81248c2a1287026007) e9k5Z)))
 (e9k5U 0xac8e8a6c48cae648cea0642210eca6204684c3b289811a0b0eca2064681a3b2988119128eca2604642a3b288191906e8ca6204624ba328981188ae8ca2064621bb2298811852ec8a2604612bb2288191846eca8620460cbb2a0981182aeca82064609fc01c1e2) (e9k5N (e9k5N (e9k5N e9k5Z
 (e9k5U 0x1450d085549510c0c843e04c150640e005) e9k5Z)
 (e9k5U 0x567445133451373522062108765321084261d0c0855f0787653210741a1d94c841b05875631206c0d1d94c842089674302157a1d1d94c841c86476532106a151d58c481a83746532108125d90c0855e47746532107119d194c841a4574563120690dd914c481823765432106055d950c841607f80b034243) (e9k5N e9k5Z
 (e9k5U 0x29882a98aa21910843b2189076068eca6421c41fc11846148682a046) e9k5Z))
 (e9k5U 0x11a29a922129aa19087c21e002) (e9k5N (e9k5N e9k5Z
 (e9k5U 0x194d1150cd50c8880441d590c40b50976541320d41be08c2509426045) e9k5Z)
 (e9k5U 0x2a31a1a89aab18912108043a29900da130ea8462168343b299085606ce8a6403644b3aa1188590c8eca6421541ba3299084c87f0260a82a0e4) (e9k5N e9k5Z
 (e9k5U 0x510505514233210f84290c491287026007) e9k5Z))))

set_option maxRecDepth 100000 in
private def e9k5TR : E19B.Tree :=
 (e9k5N (e9k5N (e9k5N (e9k5N e9k5Z
 (e9k5U 0xa08c820aa2e4a4c8664210ca80643783c3b219085a0d0e8c6403682c23b1810da06eca80643743abb21908590cae8c6403642aa3b1810d906e8ca6043421bb229900d04aeca8642140b3b2a1908440ff0260a832184) e9k5Z)
 (e9k5U 0x25465432632553321461100875431206c2a1d50c409b09875413206c1a1d504c09b05675431206a299d50c409a89675413206a199d504c09a85765431206929d950c409a49765413206919d9504c09a45f80b026183) (e9k5N e9k5Z
 (e9k5U 0x460c0264c28a864210ea84261c81b3aa10987106e8ca6421b21fc09829130682a066) e9k5Z))
 (e9k5U 0x129bba2b1922ab1012188843b28a182a130eca8260a82c3b2a1882a064eca2860a4493b2a098290a4eca8620a41b9328a182892e4ca8260a22b932a1882886ec4a2860a14bb12a098284aec4a8620a11fc03c182) (e9k5N (e9k5N e9k5Z
 (e9k5U 0x95958c0484d510c8421d908c4330586742130cc0d5d908c4328556742130ca0dd194c48304376453210c097e04c150642c0c5) e9k5Z)
 (e9k5U 0xe8ac0c8aa208c266464210ec86403484c3b21188520d0ec86241381abb21900d112aec846214432bb218904d06eac86403424bab21188508ceac86241321bb2299084847f0160682a144) (e9k5N e9k5Z
 (e9k5U 0x32123015443210f8218922a1287026007) e9k5Z)))
 (e9k5U 0xb1ab12a120998a12190807c01e002) (e9k5N (e9k5N (e9k5N e9k5Z
 (e9k5U 0x9855814c0c85110c8421d50c40b10987541320c4199d50c40b08967541320c219d950c40b04976541320c11be02a12870260c5) e9k5Z)
 (e9k5U 0x50460465653144332210876253107c461d948c41f09476253107a451d948c41e89746253107945d1948c41e49f20e80e0c3) (e9k5N e9k5Z
 (e9k5U 0xa88aa4a88466402210eca6421d81fc2188a230a42a026) e9k5Z))
 (e9k5U 0x47163645256464512332010876523105c1a1d948c05705476523105a191d948c05685746523105919d1948c05645764523105899d9148c05625f807016103) (e9k5N (e9k5N e9k5Z
 (e9k5U 0x1451991090548d4c84021d94c84350578653120d40d1d94c48328374653210c917e08c2509832085) e9k5Z)
 (e9k5U 0x30aa2b10a3a123029990843b299085a130eac4621682c2bb10985a068eca6421644a3ab1188590a8aec4261641ba3290985086ec8a4621412bb2a19085033f0260a82c124) e9k5Z)))

set_option maxRecDepth 100000 in
private def e9k5T : E19B.Tree :=
  e9k5N e9k5TL (e9k5U 0x959dc5599cd559d10c8404d0801d950c840b0f87653210243a1d94c80490d876532101c321d94c08490b876531201c2a1d94c40870987650321241e1d944c80706876513021c161d9440c8703865432102a3d1d94c84088e4765320122351d94c84068c47653021222d1d94c48068a476531021a251d940c84887476513201a191d944c08685476510321a0da150c840a4f746532102139d194c80484d746532101931d194c08484b746531201929d194c40864974650321211dd1944c80646746513021915d19440c86436584321028bdd914c84082e7645320120b5d914c84062c7645302120add914c48062a7645310218a5d9140c84827764513201899d9144c0862576451032188d9520c840a1f765432102079d950c80481d765432101871d950c08481b765431201869d950c40861976540321205dd9504c80616765413021855d95040c861376543210103dd950c84020e765432010835d950c08420b76540321081fe0781) e9k5TR

set_option maxRecDepth 100000 in
private def e9k5start : List (ℕ × ℕ × ℕ) := [(31,0,13439104596),(47,0,13446968916),(55,0,13447398996),(59,0,13447422036),(61,0,13447423236),(62,0,13447423296),(79,0,13557069396),(87,0,13557499476),(91,0,13557522516),(93,0,13557523716),(94,0,13557523776),(103,0,13563397716),(107,0,13563420756),(109,0,13563421956),(110,0,13563422016),(115,0,13563727956),(117,0,13563729156),(118,0,13563729216),(121,0,13563744516),(122,0,13563744576),(124,0,13563745296),(143,0,15067018836),(151,0,15067448916),(155,0,15067471956),(157,0,15067473156),(158,0,15067473216),(167,0,15073347156),(171,0,15073370196),(173,0,15073371396),(174,0,15073371456),(179,0,15073677396),(181,0,15073678596),(182,0,15073678656),(185,0,15073693956),(186,0,15073694016),(188,0,15073694736),(199,0,15151990356),(203,0,15152013396),(205,0,15152014596),(206,0,15152014656),(211,0,15152320596),(213,0,15152321796),(214,0,15152321856),(217,0,15152337156),(218,0,15152337216),(220,0,15152337936),(227,0,15156252756),(229,0,15156253956),(230,0,15156254016),(233,0,15156269316),(234,0,15156269376),(236,0,15156270096),(241,0,15156453636),(242,0,15156453696),(244,0,15156454416),(248,0,15156462096),(271,0,35199678036),(279,0,35200108116),(283,0,35200131156),(285,0,35200132356),(286,0,35200132416),(295,0,35206006356),(299,0,35206029396),(301,0,35206030596),(302,0,35206030656),(307,0,35206336596),(309,0,35206337796),(310,0,35206337856),(313,0,35206353156),(314,0,35206353216),(316,0,35206353936),(327,0,35284649556),(331,0,35284672596),(333,0,35284673796),(334,0,35284673856),(339,0,35284979796),(341,0,35284980996),(342,0,35284981056),(345,0,35284996356),(346,0,35284996416),(348,0,35284997136),(355,0,35288911956),(357,0,35288913156),(358,0,35288913216),(361,0,35288928516),(362,0,35288928576),(364,0,35288929296),(369,0,35289112836),(370,0,35289112896),(372,0,35289113616),(376,0,35289121296),(391,0,36291282516),(395,0,36291305556),(397,0,36291306756),(398,0,36291306816),(403,0,36291612756),(405,0,36291613956),(406,0,36291614016),(409,0,36291629316),(410,0,36291629376),(412,0,36291630096),(419,0,36295544916),(421,0,36295546116),(422,0,36295546176),(425,0,36295561476),(426,0,36295561536),(428,0,36295562256),(433,0,36295745796),(434,0,36295745856),(436,0,36295746576),(440,0,36295754256),(451,0,36342730836),(453,0,36342732036),(454,0,36342732096),(457,0,36342747396),(458,0,36342747456),(460,0,36342748176),(465,0,36342931716),(466,0,36342931776),(468,0,36342932496),(472,0,36342940176),(481,0,36344897796),(482,0,36344897856),(484,0,36344898576),(488,0,36344906256),(496,0,36344967696)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e9k5T : e9k5T.all (E19B.rowQ 9 3 5 5 e9k5T) = true := by
  have he9k5TL : e9k5TL.all (E19B.rowQ 9 3 5 5 e9k5T) = true := by decide +kernel
  have he9k5TR : e9k5TR.all (E19B.rowQ 9 3 5 5 e9k5T) = true := by decide +kernel
  have he9k5T : e9k5T.all (E19B.rowQ 9 3 5 5 e9k5T) = true := by
    unfold e9k5T
    exact E19B.Tree.all_node_of he9k5TL (by decide +kernel) he9k5TR
  exact he9k5T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_e9k5start : E19B.startQ 9 5 e9k5T e9k5start = true := by
  decide +kernel


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n L hn hsize hlin _ _ _ hL3 hgap
  have hne : (L.filter fun b => 3 ≤ b.card).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A0, hA0f, hmax⟩ := Finset.exists_max_image (L.filter fun b => 3 ≤ b.card) Finset.card hne
  obtain ⟨hA0, hA0_3⟩ := Finset.mem_filter.mp hA0f
  have hleA0 : ∀ A ∈ L, 3 ≤ A.card → A.card ≤ A0.card := fun A hA h3 =>
    hmax A (Finset.mem_filter.mpr ⟨hA, h3⟩)
  have hA0_ub : A0.card + 4 ≤ n := hgap A0 hA0
  rcases hn with rfl | rfl
  · have hcases : A0.card = 3 ∨ A0.card = 4 := by omega
    rcases hcases with hc | hc
    · refine E19B.solve2 (n := 8) (K := 3) (L1 := 3) (H1 := 3) (M := 3)
        (by decide) (by decide) (by decide) e8k3T e8k3start chk_e8k3T chk_e8k3start
        L hsize hlin A0 hA0 hc (fun A hA _ h3 => hc ▸ hleA0 A hA h3) ?_
      by_cases h1 : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
      · obtain ⟨A1, hA1, hne1, h3⟩ := h1
        exact Or.inl ⟨A1, hA1, hne1, h3, hc ▸ hleA0 A1 hA1 h3⟩
      · push_neg at h1; exact Or.inr h1
    · refine E19B.solve2 (n := 8) (K := 4) (L1 := 3) (H1 := 4) (M := 4)
        (by decide) (by decide) (by decide) e8k4T e8k4start chk_e8k4T chk_e8k4start
        L hsize hlin A0 hA0 hc (fun A hA _ h3 => hc ▸ hleA0 A hA h3) ?_
      by_cases h1 : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
      · obtain ⟨A1, hA1, hne1, h3⟩ := h1
        exact Or.inl ⟨A1, hA1, hne1, h3, hc ▸ hleA0 A1 hA1 h3⟩
      · push_neg at h1; exact Or.inr h1
  · have hcases : A0.card = 3 ∨ A0.card = 4 ∨ A0.card = 5 := by omega
    rcases hcases with hc | hc | hc
    · refine E19B.solve2 (n := 9) (K := 3) (L1 := 3) (H1 := 3) (M := 3)
        (by decide) (by decide) (by decide) e9k3T e9k3start chk_e9k3T chk_e9k3start
        L hsize hlin A0 hA0 hc (fun A hA _ h3 => hc ▸ hleA0 A hA h3) ?_
      by_cases h1 : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
      · obtain ⟨A1, hA1, hne1, h3⟩ := h1
        exact Or.inl ⟨A1, hA1, hne1, h3, hc ▸ hleA0 A1 hA1 h3⟩
      · push_neg at h1; exact Or.inr h1
    · refine E19B.solve2 (n := 9) (K := 4) (L1 := 3) (H1 := 4) (M := 4)
        (by decide) (by decide) (by decide) e9k4T e9k4start chk_e9k4T chk_e9k4start
        L hsize hlin A0 hA0 hc (fun A hA _ h3 => hc ▸ hleA0 A hA h3) ?_
      by_cases h1 : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
      · obtain ⟨A1, hA1, hne1, h3⟩ := h1
        exact Or.inl ⟨A1, hA1, hne1, h3, hc ▸ hleA0 A1 hA1 h3⟩
      · push_neg at h1; exact Or.inr h1
    · refine E19B.solve2 (n := 9) (K := 5) (L1 := 3) (H1 := 5) (M := 5)
        (by decide) (by decide) (by decide) e9k5T e9k5start chk_e9k5T chk_e9k5start
        L hsize hlin A0 hA0 hc (fun A hA _ h3 => hc ▸ hleA0 A hA h3) ?_
      by_cases h1 : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
      · obtain ⟨A1, hA1, hne1, h3⟩ := h1
        exact Or.inl ⟨A1, hA1, hne1, h3, hc ▸ hleA0 A1 hA1 h3⟩
      · push_neg at h1; exact Or.inr h1
