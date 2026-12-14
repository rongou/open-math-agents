import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# Coloring the blocks in a critical ten-point linear space with one four-point block

This specializes the certified 2,100-class enumeration of @orangekj
(open-math-agents PR #170339, Git blob 4375f1b0824c7b158dead4d251961011402adf44).
The enumeration colors every linear family with block sizes from two to four and
exactly one four-point block. The hypotheses of the registered critical case
give these size and intersection conditions directly.

Catalog and coloring machinery by @zarnab222-dev (open-math-agents PR #1617).
The bounded catalog and its verified transitions are due to @orangekj. The
underlying finite result is due to Neil Hindman, Canadian Journal of Mathematics
33 (1981), 563–570, doi:10.4153/CJM-1981-046-9. The adapted source is distributed
under Apache-2.0. Integration of this implication by @tharunekam.
-/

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

private abbrev h2k4N := E19B.Tree.node

private abbrev h2k4Z := E19B.Tree.leaf

private abbrev h2k4U := E19B.unpack 10 12

set_option maxRecDepth 100000 in
private def h2k4TLLLLL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3002328a9a29918910a06052444908b02a2250611303801e00b) h2k4Z)
 (h2k4U 0xc6a0a86a8c4e66c6c484242200e90ca4602d27c04c32a0981348d04b0cf22046d16c843b2a11882d1b030ec8a6402c788c4bb228901acf222f0ac84602c7a523c32a18812d09430eca86420d00493c3229081ae112320c510a288911903801e148) h2k4Z)
 (h2k4U 0xc048e6a6ea4ecc8a2e4862826400e930c46028e1a03ca2b0990234e10912ce0642933603c2a31890158490f0a8c264057f2243aa310981574830e8ac42608d710c3b2a19081a4a910eca8642081ea143ab2190823ea310eca8642082e61424c0a48541283801e167) (h2k4N h2k4Z
 (h2k4U 0x8ca6ac84268ec66a448220090af24026f474843ab211883ca42330ca86420f084c60522450c0a908a1443801e069) h2k4Z))
 (h2k4U 0x32a13a2b32b8911b283a9a218819082b43a090193dc24ad0e824604f708c33aa190814ea850cea8640253aa0a3acb019094f160f0ac846204aa5243b2a19081019450eca8640240650bc32a1890145124f0ca8620451448c2bb2118812f8c90cea8642040231433aa19009008c30cae862404d819432ba188113606390580c42282c01e1e6) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30081a92b0a2b2209911a084b2ba1018b81a450ea8c2046e0428e094444309302a41841a01e049) h2k4Z)
 (h2k4U 0x338b23a809021a909b29911a084c22b98902c94c0c90ea2640b24c843b2289182bb184d30a82460ace60cbaa41908284122caf084620a1030caa4319082c886380d0909290911502a01e0e8) (h2k4N h2k4Z
 (h2k4U 0x10b1a2ab98b2b2182290990843b2a19083ef9250eca86420fe448e2160442d0282310a81c01e049) h2k4Z)))
 (h2k4U 0x329a0bb29a21bab39a923209108802a34c09810d9e40f08ca40623658222cc301908d8d80f08ac4260361443c22b10188d7d090ec8a24602df223c2a309180d2c82f08ca42602c7143c2328918092c48f08ac246028710c3ab211880d7248f0ac8642035a8a3c32a11880d61890eca846203564c43b2a19080d512909302a41443801e1e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2460e0a86c8cae8c686a422410eca80642d5710bc32a0118ad5c232eca86042d5690cc32a1018ad5a22f2ca86402dae60bcb2a1900a9c9238150924310a21443801e0c8) h2k4Z)
 (h2k4U 0x2298b2203b2b2a38a993181099082c33a0811a62428ecb0842607b908c32ba189026a1450cae860248f650c3ab218902741230ace864209b43242b3a189023c0c50ace8602489030c2bb2190826c8a90aec8624092428e4160308a42241c01e147) (h2k4N h2k4Z
 (h2k4U 0x101ab0832a2b2b0a19219084322b8190bea9c108aec6420faa6843b229009bbf1830aec84206faa584322b80993bf1250ec8a2064faa3842bb21900bbf0d108aec2640efc1a509214430c310a22448881e109) h2k4Z))
 (h2k4U 0x3a0a8321181b2a31bb22a12989083c2a318901ed6050ec8a46206eea23c32291881cc2850e8ca642067c9443a329188184a48f08ac462059e913c22b19081b2230f0a8c46207ae623c22b19081dc950f08ac462075a5249110c28c09243801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3282a0aa3032a18a111990833c2299083ae49112ca84620eb8c242a348118ba2064d30a84206e6e18e0540c48a0a50611302a01e089) h2k4Z)
 (h2k4U 0x33a3a302a132829b1a1099890843caa1810b214610eac86420c170a4bc2a1900b1ba832eb086402c7690bb2ca1900b189a0f30a86420b106144b2a19082df12530c8a6240ac22944b2298812bd8a32eac86420af6194b23a9900b1006381503243088c1503201e168) (h2k4N h2k4Z
 (h2k4U 0xc0e0ac046ac868a8426420f2c8a6420ffd40cbc2a19083ff2838149112308941844c0a81881e04a) h2k4Z))))
 (h2k4U 0x3392a3a2b082a3b2b21901b13a19890843b2a19008784250eca864201e108c33aa11880772890cea842601d4a1433aa10818752830cae846201dc92432ba10980752450cae842061d490b43aa1908077190d0ea824601d461343aa0901875182d0ae864201dc54342ba0918075144d0ae824061d450bb42a19080778a4ed0a864021de28bb2c21908077864ecb0864021de18f01302304a01e245) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc86c6a04a8a870ec2a8644220d2ae84260d60a8433aa0901b572830eca86402a4a88cb3aa1180b54960f0ac86042b2048bc32a0118b558e0ed0a82640b122a43b2a19082ea0a2f0ac86240be41c3c2b210982f98658150924442c42486101e148) h2k4Z)
 (h2k4U 0xea202c8a668ec48a4c62a6844200a90ec462098bc03ca2b09902476032e8ca624091d40c32cb8811a62340d0af20246988c843b2a19009b43050eca864206d2c0c3b2a190825ea510eca846208249143b2a1180a08a430ec8a64209848943b2299009ffa22f0ca84620984513c32a11809ff942f0c8a462097a4a3c3229908209124f0c8a640282248c8512430a21903801e227) (h2k4N h2k4Z
 (h2k4U 0xa8c2a640c68a6c804284a2610eca84620f2ca12c33a19083d0a830cea86240ef2297013042294228621444c01e069) h2k4Z))
 (h2k4U 0xc8a8ecc0a82804ac66e46244620b30e864206578843b2a19081956030cea8462056508c2b3a1188194a430eca8642065088c32a399081939c12cae8602464c6833c2a118815d182d0ae8642059c50ac233918818d928f0ca8462059248b2c3a11881928c2ed0a864205de28d0524448c42881901e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa8e0ce2ac684a2c264684200ad2e82460e57c03c32a11883943032eca84026e5490c9112422a1230621443801e069) h2k4Z)
 (h2k4U 0x313a82201ab1130b2a1a290898242b48811afdd20f0ca86420bf5423cab219082eb948f0ca86042b9250bc2a31900a9092380c85143048a1903801e0a8) (h2k4N h2k4Z
 (h2k4U 0xace0886a8aa46822464200caf086421005c04c2b21009c00123214430a28292230641443801e04a) h2k4Z)))
 (h2k4U 0x8064ceaa6ceca8684a6c8e48242200a912c4062489904ba2b0901921e08f0ac8460232d8122cc30118922580f2a8c42064874443b2a19008cb504f0a8c26404752243b2290980ae4850e8ac6240475143c23289180ae4450eac84260340913c2b21098121228f0ac84620334893c32a09180d01850eca824604844c43b2a19080cd12508b02a41483801e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6a0c80caec86a28aac42844260ed3086240de5c03ca32899030fe0330a8c6420c3f40bc22b1188375428f08ac6240d0108bc2b2189030fb03308ca4260dd4914c2329908340242f2ca86420dd4643cb2a099034018321450a2230521243801e148) h2k4Z)
 (h2k4U 0xac28acc048a486cea642846212ec8a6420a654143aa31908298c230eca86420a609243b2a190828a184f0ac86420a3a523c2b2190829414522450c0a90891303801e0c8) (h2k4N h2k4Z
 (h2k4U 0x30923021ab132a29a1189082c33a00993e94310eac84260fc2517013028894224641281881e049) h2k4Z))
 (h2k4U 0x2a3a28ab11b92321b118a9808108433a29809216c832eac84620858c24bab21908214b0330ac86240826514c23a98091e3942cb29064207502a3aca418901a58a52ae9060425c028c2a349098204064ca90e60427da18e0548448b02306401e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa8c0c86ca48a486264426200cb0e86402f19c04c32a18903c5d030eca86402f00c143b2299083c4224f2ac86240f0e5148514428a4242621303801e0a9) h2k4Z)
 (h2k4U 0xa6c6a8ca8ae6e8c24428246010eac86402ce510c3b229890337a850ea8c6420c228a43aa3189030d224f2ac86402c24523caa31900b27129414890c302941903801e0c8) (h2k4N h2k4Z
 (h2k4U 0x862c0aeaca8a4268446208ed1204270494843ab218904104250eca8642101d08c3b2a190840f92924448c0a8891230611503801e08a) h2k4Z)))))
 (h2k4U 0x3aa31a30abb9322830a9a2993b219090804c3b20190830c3130ec860420c30a4c3b21900830c2530ec864200c308ac3a30190830a50b0e8c60420c2922c3a31900830a44b0e8c64200c290c2a3b01908309910a8ec60420c26242a3b19008309850a8ec64200c260b43aa19080318e10ea8c06420c43443aa318108310c90ea8c64020c43143aa319080310c32eac806420c42c4bab218108310a92eac864020c4294bab219080310a2f2ca806420c41c3cb2a1810831068f2ca864020c4193cb2a1908031063a0540c801e324) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x280a33aaa118a119a10043ab21890418c250eca8642105d08c9112302a22448c184541283801e04b) h2k4Z)
 (h2k4U 0x28a2a1b2321a88122981b0910832c3a1908351302a90ec6420d4c3843ab211882a68d0f0ca86420a9a3243b2a190832d8c3a054108a448a1844c01e0a8) h2k4Z)
 (h2k4U 0xae44802ceaa86c8ec6a4a6082240af0c846207e6c42c3b2190820fb050eca8642082cc0caa3b1180a58260b0ec846205d49433c2a19081eca490eca8642077690c3b2a19082562250eca8642092260e81504224a0c42c01e127) (h2k4N h2k4Z
 (h2k4U 0x200b2ab2a0a0ba319091990043aa310983de4250ea8c6420edb08c3ab219083d8a50f0ca84620f626249112302a1228511303801e089) h2k4Z))
 (h2k4U 0xca80e68820ca4acc8ae8662442610ca8e642058f0c4abb209811622832ace82640588914b23a91881601a0b30c8620457460cb3a29180960160b2d0862405745134ba29890154124d28ea620455048bb42291809550a2ec90a46205541950921442c42283401e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x302a1a9229318b2090a1990043a32989038dd090eca86420e1c6249110b0291228541243801e049) h2k4Z)
 (h2k4U 0x281b22332a19a21293109098802a3b49900ae5e210eac86402b958143ab218812e4d090eac86420b910a3c32a18902e214924442c0a88941243801e0a8) (h2k4N h2k4Z
 (h2k4U 0xa0caa6c028a86284844620ead286204ff26833caa18903f98a58150920c30c4288510d01881e04a) h2k4Z)))
 (h2k4U 0x2ac4f08a06e6ce48eacb04664822112ec806244371843b2a19080ec442d0ea8462033b08aa44b10818ff3212eca862403e8c14bb2a19080e9b02cf2a846023da984abb210980f52450ace8642039890c3b2a18900a4a252eca8460227488c22cb081190b1a0cf0a8640242660b43a289900a9924d2ea8462023a48cbb2a10981078e0cf0a846023cc30b3caa11881020a8cf0a8460228828abb4219080a6870ceb0826402841933ac2118088d86382511212905201e2c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca8e68a4c68ae4c62628424010eac86420db09243b229908336a28f0ca86204c4a60bc2b21188343148f0ac86204c7250bc2a319083391310ec8a6420cbc4a43b229900aa992380c8914424c12903801e108) h2k4Z)
 (h2k4U 0x2b8b112b321832193a9a3a00990843b2a0990278c910eca8624086f2243b2a190821bc850eca864209a320bc2b201892768c8f0ac802649da3143aa301892768a90ea8c02649da29641483808c1501881e107) (h2k4N h2k4Z
 (h2k4U 0x32930a22b1b021281a11889032c3a1908399250cb0e86420f469268150422c0a244a0c42c01e049) h2k4Z))
 (h2k4U 0x4ecca6860ac0ca4e8a84682642210cae860427f711432a398109fdc252ace864027f6924ab2399009fda28eca9226407e8703b2ca09901fa1a12eca860247c660c4ab218901ac14530ac860245f250c4aa318901ac12530a8c60245f248bacb219081ac0c8eb0c862045f230baca319081ac0a8eb08c62045f228e0342490c42841c01e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8c206a086c462ac6a442c2810eca86420ed1413c32291883859850eac86420e8c5448312430c0a90911283801e069) h2k4Z)
 (h2k4U 0xac408eca086286aa46682244c10ec8a4620c988a43b2298902eda24f0ca82640c0c613c22b09182ed925224450c302a41483801e088) (h2k4N h2k4Z
 (h2k4U 0x302b232b099209229198804bb2a1908402a238150324448a2250611303801e02a) h2k4Z))))
 (h2k4U 0x31aa0b1a2bba11a831a21b1410a9008842b3a0099086430cf0a820642190a43b2a1900889c250eca8642022708cc2b2190808b3210eac864201f4c143ab2190087d3030ace846201b88a42b3a18900542250ace8620415088ac3b2190806e130b0ec82640150492c3b20981054122cb128642022c3832bc2190807d0c4caf0864021f430b3c2a190806e0b0cf0a826401502933c2a09810540a2ecb0846201b81a3b2c21890054064ecb08620415018e81502506201e2c5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0e0acc0686a6c8ec2684244210f2c86024d87183c2b2190830ac42f0ac86240af908abb4a1881361aa130ca86240c2aa0cc32a19082be22312ca86240c7660bcab2190831d9430eca86240c14293cc2a18902930a32eac86420c141a34ac219082930638450522308911303401e188) h2k4Z)
 (h2k4U 0xc2a488ceac8ac620c2a8406464210eca864029950943b2a19082654230eca864209c8c143b2a1900a72302a90ec64209c03843b2a19082368c50eca864028da30c3b2a118823a0a50eca846028e828bc2b2190823a064f0ac864028e818e81502488c1904a01e167) (h2k4N h2k4Z
 (h2k4U 0x231201b12b3ab1a081a90a103c2b209183ce310d0ea86240f9cc0e4160422a2148490c22c01e049) h2k4Z))
 (h2k4U 0xc0806a808a6cc8624eec44a62420af1286402717884b2ba0918194a452ce8a2640650894a2bb1881169a2308ace6402714704ab3a11881c49a0af2c8420667060a433a98811c3922ad2e8246064a3133ca289901778a4a92ec620459228d0522442c22901c01e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x192b0a3282b328921a1908422b39900b999c108aec6420e6668433a288193939850cea82046e4e60c33aa08193999610eca80264e663842a3b190839387108aec4620e4e1a5112244309308a42448881e109) h2k4Z)
 (h2k4U 0xc08a08086c2a88aeca264464210c8ea6420c29144b3a2918830a2892e8ac4260c404944a2b10982c9922f2ca86420c3e38423b29900abf8c32b08e6042ad428b2a438190ab506380c850a2448c1905201e108) (h2k4N h2k4Z
 (h2k4U 0xc4a068cc8a8a2648622410eca8462101c5243b22990840a1312245108b02a42448a1843801e04a) h2k4Z)))
 (h2k4U 0x1228b023b21a92ba18b921b29809082bb42081911f4290eca826043070943b2a09900c1c230eca864204fe8943b2a190093fa22ceb0864204ee5133ac2190093b942f0ac862404d0493c2b218811341230aec846204a63232bc2189010c0c4caf08620443030c33aa118812a8a8eb0c86240406293ac3218811018a390580c22901c01e1e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28a2c4804aeca6c2a806486420d0ea82640d10c433c2a091837ab088f0ca0246dfa68343aa09902f3990b0ec86240bd6623c32a19083719830eca84620cdc4c3c32a190837e0b1a054108a42890c41a01e108) h2k4Z)
 (h2k4U 0x2b0399200aa0b12a2b09a109184c22b0190aac6048d2ae4062aad604c22b0189290510f0c8a6240a752443b229098287484f08ca4260a891143ab219082aa19108b02a2250521243801e0e8) (h2k4N h2k4Z
 (h2k4U 0x12b28321823092a89a112098433aa18903edb110cea86240f82c23b42a18903ef288f0ac84620fd4a0e416042289142310b01a01e089) h2k4Z))
 (h2k4U 0x2ce4e0c8a2a6c8c8aa68660424212eac840628bac83c32a118816db10f0ca84620706c132c3a09901e13030eca8642082a9233c2a1890213a430cae842607a48c3b2c209181eca28d0ae842608b64c68150422620d01901e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc08a4a6628c486a26842a400f08ca6042f354243a2b11883914290eca86420e746249110b0292224511303801e069) h2k4Z)
 (h2k4U 0x3aa281300ba9b21233a09919084ab2389903369c10cae86240cda6843b2a19082d81830ce8a6240cfa584bab209182c79432ea8c2640c3a4a43aa318902929232eca82640cfa3842bb2189030e8d12aec82640a4a30c2ba310982c78a30eca84260cee1943b2a19082e786380d0522430c42849201e1a8) (h2k4N h2k4Z
 (h2k4U 0x6cac2448aa6c82406684218858110b40a0924310a81c01e00a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLLLLR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x302aa2b1211890a1988043b2a1900c17d050ea8c642105c4948910c30c0a8494228641483801e04b) h2k4Z)
 (h2k4U 0x28311ba3b2a2189aab0992090044a32899032be108f30a2406d2f6043b229098283c910ec8a2640a3b223c2a31098287482f08ac4260d0310c3ab2118834e23109302a1248541283801e0e8) h2k4Z)
 (h2k4U 0x10ab32a1a3293a299bb11a108802432c891824c5212eca864208ff4443b2a1908225502f0ac862408d11443b2a1810a1cc42f0c8a62406810c3c32a10189854232eca826408a890cc32a0918200a22f2ca8640294c60bcb2299081b3130f2ca8640258a48e0522308a41443801e187) (h2k4N h2k4Z
 (h2k4U 0x280812b1a2b22991920a190843b2a1900bdbe050eca86402f6d4143b2a19083bba250eca86420ec0513c32299083d5928f0c8a6420f004948312430c0a88941903801e0c9) h2k4Z))
 (h2k4U 0xf02e2a6ca84660ca4e28a4c880642130ca84206546c832c3a0990139b10cb0e862404e6c232c3a1908139b04acf0826404d48c2b3c21890135228acf0864204d48932c3a0990135130cb0e862404d44a32c3a1908135124cb30842065463843b2a09901398d10eca862404e63243b2a19081398c4f0ac826404d42c3c2b218901350a8f0ac864204d42943b2a09901350710eca862404d41a43b2a1908135065a054108a426081e286) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x38132a331a018b2a8919a108434a28118b88160f0ac86024e1e546114244309302921842c01e049) h2k4Z)
 (h2k4U 0xc08a686aea886c4c4a4242620108cf26204b53883c2b21900ac6604f0ac86402b5f423c23299082cfc290eca86420b349143b2a19082b9a3124442c0a88541243801e0c8) (h2k4N h2k4Z
 (h2k4U 0xa68a802ca4c8ca626442180d1122424c2290911821c01e00a) h2k4Z)))
 (h2k4U 0xeca44aec8668aca8ce4268a262400a8d2e64203bb903c2a318900ee6048cb2e64203b75043b2a19080b8c450eca864202ff10c3b2291880e6a88f0c8a462039ea13c2a319080b7a50f0a8c46202ac923c2a31188094a44f0a8c64203b28c3c2a311880ed188f0a8c64202da543c2a311880b594924428c09243801e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe0a84c6c6e8282a64a22486400e8d306240dc39044aa310983596088ed306240dc1503c3228990357c890ea8c2460d7520bc22b1890306c510e8ac2460a591243a2b09182e3c430eca84620d08923c32a190836e94509302a1230641283801e148) h2k4Z)
 (h2k4U 0x22b39a32a2a192a188bb189001083b4228819252c24cf08a024694b08cc3aa1890252a5130ca8406294a9144baa098125294912ca8042694a50bb4a299082528b0cf28a460294a2a434aa18901f6870d12a826047da1a433aa10189f6864d0ea804267da18e09444c0c82826101e187) (h2k4N h2k4Z
 (h2k4U 0xac2ecaa6c62c846408268240cf0a84260ef8a433ac209903e22830aec82640fb650f013042292224611302a01e069) h2k4Z))
 (h2k4U 0x3292293a9a2b21a12b1b0809881042a3b19081f16030eca8642079e6443b2a19081e3982ecb0842607505144a3a99009c21432ac9046207502a324ab98109c20a32a8f046206961a322c390981a58650a8ec642062a18d2121450c22c08c01e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b20281aa132ba32190918884b3aa1810bb19612eca82640e9c4a43ab209813b50e10eca84260ecc3143b2298903ad0b12e8ca0426ea618e034148914310922246081e0c9) h2k4Z)
 (h2k4U 0xae208c646c8aa82c6e6842420108eca6420ca5c044b2a0990328e032eca86420a6140c3ab21900b25b050eca86420c98c0c3a2b1900b28222f0c8a6420c8a613c32a19082b6982f08ca6240b80513c2b219082bb9432444909288941303801e148) (h2k4N h2k4Z
 (h2k4U 0x10e062a0284ca2a86864420f2ca84260ffa49434aa11883fe8a980d1121448c2290911821c01e04a) h2k4Z))))
 (h2k4U 0x322823128ba2993b102bb1bb2a19890844b2a1900885320ad0e82604152c42b43a1881054b090cea864021a4c12b43a190086eb030d2a86402214a82c33a0981054a90b0ce86204152a243b2a1900869284b0ce864021baa0c32ba18810782310cae826041e08a3b42a098107b950ed0a862041ee52433aa1900880144d0ae8420620c4c342ba0901883128f0ca826041ee343c32a188107b8c90eca864022003132c3a10818830b0cb0e8240620c2a641604241881e2c5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b1a13a2b328831aa1881a10902bb420118b38430aed084260cb908c3b2a1018b551450eac84206d6250c2b3a180935f86390580c4282891283401e0a8) h2k4Z)
 (h2k4U 0x3101b32820ba9a1b3a0aa18909043ab20990269c450eca826407b7094bb2a1890269a852eac862407b6893c32a1098225184f0ca862048fe60cc2b2091822514530ac826048fe50bcb2a19081fc124f2a8c420699648e0342490c42483801e147) (h2k4N h2k4Z
 (h2k4U 0xc68c6462c08a4a82048a46210cae84260f968c342ba10983e7130cb0e84260f982c68150422c0a48620c21901e069) h2k4Z))
 (h2k4U 0xca04ea02808c686cecaa82646240f0a8c60426cf823c2a318109b3604f0a8c60426cb423c22b19081b24290eca864205f4a243b2a190819d284f0ca862405f0923c32a19081962450eca864206c06243b2a19081ac950f0ca862406a45249110b028c1243801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8ac2c8642ac66a802644802090ace2604e5648b3ca290983958a48b0ce4206e5828e214448910b04a41c01a01e069) h2k4Z)
 (h2k4U 0xc080c6682c0a28a4c62a6844212cae84260b6a5143ab21018b001430ea8c6420ac448c2bb218902b10c32ac8e4620b6a2a42ba31180b000a380d0921248891901c01e0c8) (h2k4N h2k4Z
 (h2k4U 0x6ac0860a8c8a8422a44260d0e926403017904aa3b18814059a1444830a302a4224520c41c01e04a) h2k4Z)))
 (h2k4U 0x60ca8a0808ae4c6c8ca282e64226408ed3006244db5023b2c98109365210eac862404d74243ab2190090a4490eac862404a51143a2b19008b94290e8ac624047b094bb2a19009312892e8ac64024488a3cb2a1908100188f2ca860244b660c4ab219008e814912ac862043da50cbaa318109349310eca8642035e4a43b2a18810d812380c90c12503801e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc6442ce480a66828ca8026a240acf084260c9e8a2b3c21188327a24cb0e84260c9e4a32c3a1188327924f0ac84260c9e2a3c2b211883278a50eca84260c9e1a43b2a1188327865a054108b02941903081e108) h2k4Z)
 (h2k4U 0x3232922821b12898b0990992043ab21908297a510eac84620a329243b2299082a4230f0ca84620a8e623c23299082a3131244430a302a11443801e0a8) (h2k4N h2k4Z
 (h2k4U 0x2b0a1a3193023298118928a02c3b20901bef424cf0a84602fd030e815030891230641222a01e049) h2k4Z))
 (h2k4U 0x28321392321b2c212aa0b98899002a33c909821e6208aed224608794843b2a10981dec250eca8642073108c3b2a19082202910eac8642074a8c43ab211881b8a28f0ac84620880523c32a19081b8930f0ca8462074a4a48914302911843801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xece0624c06aa6a86a848242128ace0462f287042a3b1018bca1a10eca84206e8260cb2a381893c09290ace86024f0234603414890c310a12481881e0a9) h2k4Z)
 (h2k4U 0x6aca8a84c8284c662a042204610eca86420cf580acbb21890329144b2ce86024c8650c3ca319083290a90d28e6204c8628b4ac399082e08688b2f06240b821943b2a18902bc0634848514308b02306401e108) (h2k4N h2k4Z
 (h2k4U 0xe886ca82cca4068442602130ca86421002294c3aa18814060a2d0ae86241018193c2b21900c008638850324448c1288941c04c01e08a) h2k4Z)))))
 (h2k4U 0x10086ecac4ae688ea64acca68c4242200eb2c8642016dc03244a990085a640c90b26420163883cb229900856e04f2c8a642014d80a2c3499080545212e8ac4026135424ba2b1890049502f0ac826401391243b2a0990049c42f0ca826401170a3c32a0918043424f0ca824600f908bac3491880543210e8ac0426134c443a2b099004930330ac86240138944bb2a1890049a4330ca862401168c4c32a109804322530ca842600f888bcb2a190805c18312c8a64200ea4c3cb22918803a928f2c8a64020d048c90a21443801e325) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xaaa8686246482240140c8911430c128294228641483801e00c) h2k4Z)
 (h2k4U 0xe086ca4a8464aa88e62264ec010ea8c4260a5b20bc22b1098296c4309302a2250641483801e048) h2k4Z)
 (h2k4U 0x328ba382a31a018b312a1990a9082c33a00991e2c30ad0e8206478b0a432ba01892519490cae802648b25143ab209902541290ace860249463442b3a081922c8c50aec862409502c64160310a22241881e107) (h2k4N h2k4Z
 (h2k4U 0xc068aa8c66e82ac2428644008eb120246f834843b2290983da4250eca84620ebf08c3b2a19083df9510eca84620f624a49112302a22448c1843801e0a9) h2k4Z))
 (h2k4U 0x30ab1a82b12302a0929a1a190908433aa190816d948ed0a862405ba50b3ac209181751290eca846205b6343c32a099016e8c2caf0842605d42c64160422c42881901e0c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2821b320992a312990920a8043ab219083911490eca86420e3c4c48314428c0a90911843801e049) h2k4Z)
 (h2k4U 0xca86a6c48a6ecce2824286400a90d22604bd7883c2b21810af5608f0ac84062bd3423c232990828cc290eca86420b34a23c32a18902f02310eca86420a3e8a43b2a19082f418924442c0a44541243801e108) (h2k4N h2k4Z
 (h2k4U 0xc0aa86ca86a464248262010ec8a6420fec4c43b2291883fc9292245108b02a4248891843801e04a) h2k4Z)))
 (h2k4U 0x6e8804eacca0864e2ac8428c42a260f08ac42602e2a23c23291880b8a84f0a8c24602e2943c32299080b8a44f0ac826402e28c3c32a18900b8a290e8ac42602e26243a3291880b89850ea8c24602e25443b2299080b89450eac826402e24c43b2a18900b892924449093023801e186) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa46c8c248a8ac0c64802a664210eca80642dcd0c43b2a1018b70b04eb0c86420d90323ac32180935f8c3a054094222641282901e088) h2k4Z)
 (h2k4U 0x3289a3301812a2a3b1921a890843ab21018a87c232eac80462a1e88bb24a9081a8b1a0f2ca84260a266134c2a0901a828a38151122308a41421901e0a8) (h2k4N h2k4Z
 (h2k4U 0x30229a9322a0b99108a19900323c490983f0e208d0f22460fc34843b2a10983d94250eca86420f2708c3ab211883dfa28f0ca86420f7e4c49112302a1250621443801e0c9) h2k4Z))
 (h2k4U 0x8a6cec86ac8c8a42c86424462008b12c02648435043ab219009d0c48f0ac86420683113c2a31908206c2530c8a4620832a244b2a1900999982f2ac8640266250e0324304941283801e0e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2a33229a91a993189120880243ac91883bcd210eca86420ed540bc32a18813b818330ca86240e9a4c60921450c1290889483801e089) h2k4Z)
 (h2k4U 0xace08c806ae4ec6628482264a10ec8a6420cc908cbb2299082f51890eca86240c345443aa311883039294149112302a12303801e088) (h2k4N h2k4Z
 (h2k4U 0x80ccaac4868a622644212d0a86421042583c2b211884039430ea8c462100848c33a291884090a30aec8264100c194b3aa11883f986380d1121428c12488c1883401e0ca) h2k4Z))))
 (h2k4U 0xc8ae8e2a0ac6a08648c6e2c4246210eca862042ed80cc33a18108baca10ae8c604228d093b42298090b3422ad08e64022ead04bab219008a324930ca862042cc90bb42a19008b796112ec860422985144ba318108af92530c8a60422de382bcb219008af8c8af28c64022982a3c4a29180890868b2ec862402421943b2a188109a06342450a12306081e206) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe460a0a86c8cac28626a48240f0c8a2460d31094c322909834c224f2ca86420d9c60bcb22990829c92380d0924310a21443801e088) h2k4Z)
 (h2k4U 0xaec84a2eca60a48c64c86028642130c8a462084b144c3229908212c4930ca864209e3113c2b21009a770d0f0ac804269dc323c22b1081a768b0f08ac24069da2a62160340a11241881e0e7) (h2k4N h2k4Z
 (h2k4U 0x3222a9b13930a290989920043b2299083dd4232eca86240f6c913cb2a18903cf944f2c8a6240f664950921450c0a888c1903801e089) h2k4Z))
 (h2k4U 0x2820b1031bb29ac23ab29918a1083a43481891e1620f0ca86420783413c2a318901cfc24f0a8c642067d08c3ab211881c4a490eca846206a68a3c2b211881a4148f0ac8642074a5148914302a11303801e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca808ac0ca8c6e442664282130c8a6420e8ec0acb2398813861232ec8a6402e8c383c4b218903a28c4b0e926204e8818d0520c30a2250891905201e0a9) h2k4Z)
 (h2k4U 0x21b22030a982b0a3990a990904b2ba189030da450ac8e6420c56704ab3a18093161a12ce8a6204ac060b3a4a98812b094312a8e6420c124a42b4a18902930c50ad286402b6630cab2419083100a54149112310a22221c01e128) (h2k4N h2k4Z
 (h2k4U 0xa2404a2a686880662a44210eca864210308a3c2b2190840c8a99058108b04a41484c0c21901e04a) h2k4Z)))
 (h2k4U 0xa84e6a8ec468c246ac0ce8a82064210eca8642051b08bc32a1188145308f0ca8604250ac0bb42a1908145290ed0a8064250aa0ac3b21188132948b0ec824604d8512c3b20901910142af0c864204ca342bc3210981360c4af0c8420644030c3b2a190814606390580891302a01e186) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc8c08a08c626a442a64224680f0c8a6420da72243aa31900b69c29308ca6240da6914ba2b1810b69a24f2ca86024da660c4ab2188136994380d0514308a41303801e0c8) h2k4Z)
 (h2k4U 0x8a8caac6806a286ae6c4244212af084620ad3483c22b18092b2d02d0a8e6420ad0b044aba08192b39432b0e80426a8630c232b89902b30a98448512308889901901e0c8) (h2k4N h2k4Z
 (h2k4U 0x8cc84aae6e86c4462622400cb3086420fe1c03cab218903dfe032eca86420f7f40b2c3c8190bf7b210eca86420f64c0c3ab218903f62250eca86240f1088bc32a19083f6128f0ac86420f1048c8911430a4248611503801e129) h2k4Z))
 (h2k4U 0x302281a029a33093118ab09910a043b2a190823d6050e8ca62408f3114bb2a19081dd2850eca864028eaa0cbaa31908174a252ea8c64027aa88c3b2a1908239190f0c8a6240814613c23298901b2944f0a8c62407ea4950322430c22503801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa6c08c8e4ac86a6842624201290ac4620f4bc043b2299083afb030eac86420f0c544bb2289903c41292ea8c0426e7e48c8910c30a4248891843801e0a9) h2k4Z)
 (h2k4U 0x40ad0e6ac6a24c264822868400a8f2c4026d119022cbb0109b445810ea8c2640c5d223c2a309182ccc82f08ac6240c5d1443a2b10982ccc430eac86420d08913c32a118834218509302a4228521303801e108) (h2k4N h2k4Z
 (h2k4U 0x26ecaac60a2808424646210cea8246104829342ba1098412065c04c108a8292230641424a01e04a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLLLL : E19B.Tree :=
  h2k4N h2k4TLLLLL (h2k4U 0x2029c13b4993ab432a1b90a30a38a18900424b3881902868108d2e20640a1902a3b49908027e210eca826040798443b2a188101e6090eca8640207b81244ab881902758090b2e206409d5043b2a18810205110eca826040814243ab21188013c910eac8642004f2243ab2190801a4850eac8642006f20c3b2a1188013c510eca8642004f1243b2a190801a4450eca8642006f10c3b2a11880224310eca864200890a43b2a1908024c230ec8a6240086a443b228990021a890ec8a4260090a143a329890021a510e8ca26400869243a3290980242450ea8c624009a8c43aa30990026a28f0c8a6240098643c3228990026188f08ca6240098543c2328990026148c09243801e424) h2k4TLLLLR

set_option maxRecDepth 100000 in
private def h2k4TLLLRL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b2282b19a1089219084c32a11884160a50e8ca420705818e0940c450c304a0a50641283201e04b) h2k4Z)
 (h2k4U 0x4ca0484a6a2ce68c866022a840f0ca86420c8e8a43ab219083239290eac86420a9c2a43ab211882ec8a4f0ca86420a9c1a3c32a11882ec865a054108b04941903081e0c8) h2k4Z)
 (h2k4U 0xae2c8cb04e08c4a8a68c642642108eb2064292b883ca3298091dd608f08ca60248eb813c2b21810a51508f08ac64205d10a3c22b18901d9c250eca864206f0a243b2a1908230a850eca8642093a9443b2a1908204a490eca864205f08a43b2a19081962250eca864209406249110b02511303801e1a7) (h2k4N h2k4Z
 (h2k4U 0x292a2a30a1b1319a089910043b2a11883d3483128ac4620f084a50512430c0a88911903801e049) h2k4Z))
 (h2k4U 0xe46ac8408cacae866b0e28c4026420aed0802465050c2b3c20811941428aed08642046708a3b4a81189501610eca826404c65243b2a109813d1450eca8426043c50c3b2a099014e9290eca8462052a48a33ca90189500e10cea862404c634433aa091813d0c50cea8246043c30c33aa189014e8b10cea8642052a28c33aa190813f8710eca846204fe1a43b2a190811786390580c42888901e246) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x182b233a3132289890aa190043aa31908385c230eac84620e149248914302a4224511283801e049) h2k4Z)
 (h2k4U 0x1a81332ba0229baa318a1098904233c98812d3620f0ac86024b4b813c2b218092d2508f08ca6420b470a43b2a19082caa84f0ca86240b048c43b2a19082d118924442c0a48541243801e0e8) (h2k4N h2k4Z
 (h2k4U 0x338219900b1a98aa2a11084bb229081bfa0638450322444c12828a1502c01e02a) h2k4Z)))
 (h2k4U 0xa64cc40ea0a68c8a28e6ec482642130a8e6420387304c2ba19080e1ca0ed0a86420385213b42a19080e0c82cf0a8642025110b3c229908094422cb08e6420386d032c3a19080e1b2130ca86420384c14c32a19080e0b0330ea8642025090cc3a2990809422312ca8642025050c4b229908094122ed2a8642025030bb4a299080940a382510a41881901e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2a301b3a94099a29321188a100423b2990836df012e8ca6420ab740c3a2b1900aadb050eca86402ca06443b229180b281892e8ca4620b3c5143a329900acf1432e8ac6420b3c4943a2b1180acf123214490c282942283801e128) h2k4Z)
 (h2k4U 0x2b121b1bb8aa3281a9321882110832bc20091a4dc30ceb0820649370a343aa1810a51950d0ea840628f65133c2a01892518c8cf0a804268f630bb42a1810a4d070f0ca806249341a64160308a41222901e107) (h2k4N h2k4Z
 (h2k4U 0x6a2ac4c66a208ca048268240caf086240fb2c0c3b2a11883bc8d10eac86240f8230e815042292224611302a01e069) h2k4Z))
 (h2k4U 0x2818201aa310ab233abb18a1118842bb219081ef4452ae8c46027bc88cb2a381909dc9c10cae8602477268433aa19081ec16112ca864026b8543cb2291881ae1290eca8642076a3842cb211881588c4eb2c8640261c30c2ca311881870a4eb28c640256228ca2b3909818206508aec240660818d0322430c12909201e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b2281332182a1a8a19190882c4b218813af260d0ea86204e3260bcab21900bad942f0a8c6402eca28ac23b10983a2864d08ea6402e2e18e03414490c310a11283401e0c9) h2k4Z)
 (h2k4U 0xc8c0680a6ac46c2a8a26844212f08a2640c8918322bc09903223812f08a6420ba460c3aa319082b39230aec86240ace30b22bc19082e906380d0921248891502c01e0c8) (h2k4N h2k4Z
 (h2k4U 0x2a30229b22a1918989090032bc2190840f70112ac8624101b80cba32990840e129224450c29092224609503801e06a) h2k4Z))))
 (h2k4U 0x413b0329b932a21b283a89c3a0a19084c2a3990807ecc130ae864201fb283b42a190807e484ed0a864021f920c4baa1908076460cf0a8642012d1133c2a190084b442cf08a642012d0933c22990084b422cb08e64201fad032c3a190807eb2130ca864201f8c14c32a190087e302cf2a864201d8984c3aa190804b24530ea8640212c90cc3a2990804b22530e8a640212c88bb42a190807616112ca8642012c5144b2a190084b14312c8a642012c4944b22990084b12330ca864201d8383b4aa190804b0c4ed2a8640212c30bb4a2990804b0a4ed28a640212c28c4b2a190806107130ca846201841a43b2a19080438650eca8640210e18e09442906201e405) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x293020309a93213b21a18909a83a2b4918835be210eac80264ce3094bb2a0811b38a230eca80426d6660cbab21018b599450eac80462bca494bb2a1009af29234249110b10a12483801e0e8) h2k4Z)
 (h2k4U 0xe04ac8ac6c6ea48462c8a6842200e92ca642099dc03ca329900a64604f28ca64207df80a3ac48811a64d212ec8a64206e540c3b2290982614250ec8a46206f908b3acc0091a64b410eca846206e4c0cbb2a09182612452eca864206f890c3b2a118825d1490eca8640266e50cbb22990825d1312ec8a460266e48c89142908a1843801e1e7) (h2k4N h2k4Z
 (h2k4U 0x32a3229a9b010a198110a8a03c2b211883ce0a50eca84620f361964160422c1290541283081e049) h2k4Z))
 (h2k4U 0xc4a0860c4c86a4e82a6e68a422130ae8460269d283b42291881a6c84cb08e462068ed0433aa099019f96112ca86240676513c32a108195f142f0c8a420666c48cbb2a09901998e0ed2a86420652313ac3210819910c2ed08a620456e28caba3190818b8710cea8460259218e0344448a42246201e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30b3a81a2b12a19a10a190843b229908397a290eac86420e26543c32a11883911490eca86420e5a4a48910c30c0a90911843801e089) h2k4Z)
 (h2k4U 0x302ab9a41bb12130a29a1108803243a91882ff700f28ca2604bfb81343ac8109af73210eca86420a46c0c3b2a11882ed2250ec8a2406b9888c3ab21900af8942f0c8a4602b764a43b2a1900a9f12320c490c288941843801e128) (h2k4N h2k4Z
 (h2k4U 0x23180aa3bb0a919a110843b229900c028e0eb28c406300829423ab180940186380c8911430c12908a1825401e06a) h2k4Z)))
 (h2k4U 0x3239282a1892c39b2a2439b1189080423b2990812cf00f2ca864024b1813cb2a190812c60290ed220644af484bb2299008b65052ec8a64202d940c3b22990812b4250ec8a64024ad08ac3cb009912bb410eca846022d8c143b2a11880b63032eca846204ac914bb2a118092b2430eca8642048e6143b2a19009239830eac8462046e524bb2a11880a29452eca8460228a50cbaa3190811b9310ec8a642028a4943b2299008a292322450a42283801e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4cec4868c8a6c8aa6460220420d0ea86240ddd11343aa1908321c432f08a6420ddc8a4bc229890321a22f2ca86420ddc523cb2a18903219430d28a6240ddc29434a299083218a38452122304b01901c01e108) h2k4Z)
 (h2k4U 0x6ce8046ca8a2ccee886a424210ace86402a6e90c2b23990829ba252ca8e6420a60704b2ba1900a981a0d0e8a6420a0661343aa1900a81982ceb086402a1250b3aa41908284924cb0e86402a5230b2c2399082948a54448911422c22901c01e148) (h2k4N h2k4Z
 (h2k4U 0x328219aa39b138b0909231a83a3448190bf46208ed120462fd14843ab21188389c28f0ac84260e27093c32a19083b72310eca86240edc4c49110b02a2244611483801e0c9) h2k4Z))
 (h2k4U 0x3c20183aa129b091b31229a090842b3a19009c9c430ac8e640272708cb2ba19009c9a432ca8e640272688c32a4898121a1c10cb282604868684bb2a190821818512ca864027c660bcab2189019c944f2ac8640255a50bcaa3189019c924f2a8c640255a48c2cb2189019c8c50b2c8640255a30c2ca3189019c8a50b28c640255a28e0544488c22901c01e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x302a198a2a329119092a18803cb229018bc86090ec8a6420f270a3c32a18903aa2490eca86420f165449110b02a1230621243801e089) h2k4Z)
 (h2k4U 0x8cac6ce88a642a8a6c046402210ce8a6204ced80acbb21018b241450f28c4602c902a2bcb219082a0068f308a4062a8019433a298812b70634848514308b02306081e0c8) (h2k4N h2k4Z
 (h2k4U 0x31aa299b1321090a21880323c48189412e2112ca8604302b823c32a19083fcc28f0ca8426101f0943b2a1908406a2924442c0a8494188511303801e0aa) h2k4Z)))))
 (h2k4U 0xa8ec64aec4680c6824ed0a88b022461092ce0264155a03a4349881054e20f08ca264011b843ca2b099004ae04912ae0264151603c2328190853d110eca864200cd2443ab211880374850eac846200e320c3ab21188047c310eac8462013b08c3b22989003ca90f0a8c42600fea243b2290980442850ec8a62401249443b22989004ba450ea8c624014c8c43aa31098052a28f0c8a6240148643c32290980519890ec8a624014454448c09243801e2a5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32882a43b219109990803acc21890419700f2ac8624106380cbb2a1908418d030eac84621062c0c8911430a12508a190521243801e08b) h2k4Z)
 (h2k4U 0xa2808a4a6e88ecae2c60424260b12c86420d40683c32a19082a7190f0ca86420bc86243b2a190834d130f0ca84620bce2c43b2a190832c8a5a054108b04940c21a01e0c8) h2k4Z)
 (h2k4U 0x26ca4eacc8e046aa846c880246210eca8240686b093c2b211881fb4230cae864209549243ab21900a2aa42f0ca8624095c60bb42a189024c0a4ed0a862048a228bb2c2189023a064ecb08620488c18e81503048c1283401e127) (h2k4N h2k4Z
 (h2k4U 0x21b2aa33930a9312188918043b2a11883db2490eca86402f4c90c3b229180bbd222f0c8a6420f6e4c503214510a304a41883801e089) h2k4Z))
 (h2k4U 0xa0c068cac6880c64caea246842210eac824605c7812cbb209901712610ace8240656e90cb23a8918169a2508cae26045c288cab3a180916f1a0f0c8a64025a048c3b2a180916c8e0a92ec46205722a2bc3209901550a4e8d0a640259018c8312430c22905101e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe82a4c682cac68a468640030eca86204e4180d0522450c22848c1901881e029) h2k4Z)
 (h2k4U 0xa08c8e284ea62e8c6a6244620108eca6420bbbc044b2a19082ee6032eac86420a3140c3b2a19082edb032e8ac4620bb488c3b2a11882e01890eca84620a7c60c3ab219082b4143214510a290921243801e108) (h2k4N h2k4Z
 (h2k4U 0xc864ac0a6c2a6844826210cea86402ff45843b2a19083fd0e10aec84062fea1943ab21009bfa86340c8514428c1282922306401e08a) h2k4Z)))
 (h2k4U 0x4c8aea0880c6ead04a8242ae6224608ed3020464555023b2c98109105212eac864203e34243ab211881094450eca846022e50a43a2b11880c04252e8ca64024488c3c32a1180900188f0ca842063c460cc2b2190091315112ac826043d850bc2a319080d9131128ac460235e4a3cb2a19008cb12380c90c12483801e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe4aa8ca20ce48a6c48062268410eac84620d28a42c33a1098351a82c92ea4260dc43843b2a19082d30d10eca86420bf03143b2a190834b8c2ed0a86420cfc293c2b2099036e0659058108b048a1484c01e108) h2k4Z)
 (h2k4U 0xc402a8ac6c0a8ae868266442130ca820649fec0cb422809927fa832c8ea64209fc544a32b918827f0a981509242488c1841881e088) (h2k4N h2k4Z
 (h2k4U 0x2aa8c8a4a6e6c468446220108cb24620fc38843b2a19083f06030eca86024f4d08cbb2a18813d12230eca86042f8c4c50522450c2290911823801e0a9) h2k4Z))
 (h2k4U 0xaf0c80c6e48ca68c8aa626442200cb0e86420827c03ca2b0918207e0330ca8260472d414bab209901715030eca846208252143b2a1188208c830caf20426816c843a3291881a9b032ea8c64027d488bcab219009f5942f0a8c46206324a44b2a09181c3125128ac640259a48c490c288911903801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x282023ab19a93129099098a043b2a18903bed050e8ac6420eee8a3c32299083ab188f08ca6420ee65149112422c0a84941303801e089) h2k4Z)
 (h2k4U 0x3b02a1902a28b2bb2a0992091844a2b10983316088b2d00624cb3603c2a30990283c88f0a8c2460ad720bc23289902a2c48f08ac2460b3510c3b2a190832898509302a4244541283801e0e8) (h2k4N h2k4Z
 (h2k4U 0xa62060a488a482a86426180d11092908a182510c81c01e00a) h2k4Z))))
 (h2k4U 0xecc6a8082ca4a86c0ea6ce86244210eca864202652223cb28099098a610cae8420626090c32a390980982252ca8e6420258704b2ba19008961a0f0ca8426023a613c322908188e982e90ca026425a583c2329809095142f08ac60422544943a3288190970e0eb0c84620246323ac3210818938c2eb08c46022462a3ac2310980938a50e8ca642023c1c43a32918808f8694444508b08a401e246) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc4a2c8402cac68a6868a24420f0ca84206cb1092bb4219082d4c230ace82460d968942b3a1188365222aed086420d9250b3c2a1900b5b0a390580c22904c0c41a01e0c8) h2k4Z)
 (h2k4U 0xa626a024cea4c8c6c6a8680424212eca806429dcc8433aa18901bab110cea86240980c2433aa18901d13050aec8246083ca43c2b21908274a82f0ca846207768c43ab2190824aa250eac846209364c43ab2190826e1250eca846209ce1c64160422508c42a01e167) (h2k4N h2k4Z
 (h2k4U 0xa42ac668a4802a8806244260f0ac82640f86c443b2a19083ea0b10eca86420fa41c64160422a0a24509283101e069) h2k4Z))
 (h2k4U 0x33a29b282181321babb0992108843ab209181d5602f0ca8642075340acbb208191d32610cae864206a890c3ab209181822232cb08062472c68343aa0918162182b08ec62407224c3c32a1908169922f0ac8406273c3832c3a19081800c2ed0a864205dc28a2bcb099018c068ecb08642055818c8914424c22905101e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0cc0a8ac8ac48282646642130ce86420e7f282b423989039fb4112ca82406e7818e0342444a1228609303401e069) h2k4Z)
 (h2k4U 0x1810232a823230989b0a2909904bb2a1900b112432ea8c6240c348c43aa31809302a22f0ac86420bea523caa311882f092940c5109304a21903801e0a8) (h2k4N h2k4Z
 (h2k4U 0xcc48ac06ae686a428246212eca8602502c384c32a18814098a2f0ca86402ffa1a3cb2a1810c0206580d0921430c1288941905081e08a) h2k4Z)))
 (h2k4U 0x6ac8a8c4e8ca68a2e4ce46242260108d2a624050d904232c98901436212eca8462050980c3b2a19081274450eca842063b910c3b2299081274250ec8a42063b908cbb2a118092a2492eca826043a290cbb22918092a2292ec8a26043a288bcb2a19009419832eca846204b65243b2a19008f11432ec8a46204b64a43b2299008f112344488c12903801e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe2a6a04e2cac84c4a880626240f08ca6240dfec8433aa0990344b110cea82640c64c2433aa099032e304ed0a84260d46a243b2a118837f2830eca86420dbe8943b2a190837e1259058108942310b01a01e108) h2k4Z)
 (h2k4U 0x29ba1923c30aa38ab108a19002433c9900aaed212eac86420ab94143b2a19082adc230eca84620ab46143ab219082ad1450eac86420a604c43b2a118829812924448c0a88942243801e0e8) (h2k4N h2k4Z
 (h2k4U 0x3832a23a81318a19aa0991082cc3a19083f66210eca86420f6180abc2319083d742330e8c4620f5c88c32a399083f61c0d308a6420f6060c4ab219083d7142eb2c84620f5c30cbab218903f58650eca86420f0a18d0921450c1290921302a01e149) h2k4Z))
 (h2k4U 0xa28c6ca8c086e4cee46a644228108eb240268d5883c2b21810a34e08f0ac860428d18122bb49809233d20f0ac860428a14243b2a1908184c28f0ac8426073d093c2b21890229248f0ac8624061e8a3c2b219081cb2250eac862408cc6243b2a19081e49310eac862405a44a48314302a41443801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x82a804aca68c4c860424a620f0ca84620f40a464160422c1148308a81c01e029) h2k4Z)
 (h2k4U 0xca8ce6082aac80266c2648442130ea82640d0118322bc09903403812f08a6420b2660c3aa311882dc1290e8ac4602b2248c2bb210982dc0c52ace84062b2230b2a4399082c986380d0522248891502c01e108) (h2k4N h2k4Z
 (h2k4U 0xc62ac0a66a8480a64248210cea8246104a29342ba1098412865a054108b0292230641283081e04a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLLLRR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x229a28a218291899010843b2a1098416864f092c042705418e214148314302a1248701302a01e04b) h2k4Z)
 (h2k4U 0xe86ac4ac68c26ca4822448600c92ae4206d43a03ca2b091832ee10f0c8a4260a31243c2a309902984890ea8c2460a2b20c3a2b09183304430eca86420bb8a43c2b2190834e2310930292184541283801e108) h2k4Z)
 (h2k4U 0x48c2a8aca620e4ea466c86042820ead0804267810c3ab4210819d1424ad0e842605b708c33aa18902432450cea862408b090bc32a1900a27922ed0a8640294628ab3c210982350650cae8620488418e81503108a1843401e127) (h2k4N h2k4Z
 (h2k4U 0x30b1a8122bb29a21909218843b2a18903dd5050ec8a6420f708a3c2b219083b0148f0ac86420e265143b2a19083a31290eca86420ee64948910c30c0a84941903801e0c9) h2k4Z))
 (h2k4U 0x10e4c88c26e4a2c28a6ac8864a64020a8f2c420654d242a3cb0901953488a8f2c204654d212a3cb10819524830e92c420654cc443a4b09019533090e92c204654cc143a4b108195230388540b01a01881e106) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28182020b2aa32932099091843a329180b8ac290ea8c4620e224a50321450c1248889903801e049) h2k4Z)
 (h2k4U 0x3b1ab2183102a22b1a8a1190884bc229900addc60c8af06420b74e04bb2299082c3b050f2a86204a3860c32a498902b31252ca906204b7248bac321900adc0c2ca8f26420b301932a3c9900a9306380d11212508a1482c01e128) (h2k4N h2k4Z
 (h2k4U 0x30ab02ab01a1a1909921084ba3290983f9a2580d0921450a4248511302881e02a) h2k4Z)))
 (h2k4U 0x291a33b2c1031a38a98bb12889920424b38189101e80e912a60244059043a2b01908e8610912ce06244036043a2b09901005110ea8c42602532443aa309900b74890ea8c42602c320c3a3290980e7c510e8ac42603d110bc2b219080ca290f0ac86420356a13c32a19080ffa50f0ca864203fc913c32a19080c3190f0ca864203fa6143b2a19080fe131093028a1483801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6ca42a4aca680ac6c480642820aed082046dc70a3c2b210982fc4230eac84260d9a513c2b21900b55142ed0a86402dc228c2b3a118836406390580c2290891303201e0c8) h2k4Z)
 (h2k4U 0x232891a2ab2029b9322a1818910843b2a0918212c90f0c8a426084b2243b2a19081fd4850eca8642099b20c3ab20109a7a0c90eac82064960313c2a31009a7a0b0f0a8c02649602962150380941281881e107) (h2k4N h2k4Z
 (h2k4U 0xa62ac68c84604c880442a6210eac84620faea443ab211883e88a4f0ca86420fbc1964160422c1228521303081e069) h2k4Z))
 (h2k4U 0xea88a6e406aea84c68cc40422260f2c8a42067f4c8343aa1188185b04ad0e846206eac0bb2c209181fb228b0ce842607f24c3c32a11881f88c2ad0e842607e62c68150422941881901e0e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc086a6cac086ce2a86424420b0d284026edca83b4aa0109bb9160ed2a80642e322a3c32a1810b86070d0ea84260e24196054249108b10921843081e0a9) h2k4Z)
 (h2k4U 0xea86682cca88a4c46424a6200c8af26402cb3883cb2a08192fbe08f0c8a4620be90a43b2a19082a2250f0ca86240b329243b2a19082e3a30f0ca86420a2c8a43b2a190832b15124442c0a84621243801e108) (h2k4N h2k4Z
 (h2k4U 0xe064ac88c8aa2842626400f0c8a264101b2243a329890406c5108b02a12488c190511283801e04a) h2k4Z))))
 (h2k4U 0xa5082ce02e86ce6ca8a84e2b04664200cb3086420221c0423ac8190887e20f2ca8206419d823cb2a0981067604f2ca8264019d80a43ca8190887d412ec8a206419d424bb2289810675052ec8a264019d40bc232990806ac48f08ca62401ab113c232988106ac430e8ac64201ab0a43a2b189006ac250e8ac62041ab08b44ba8190887b810e8ca206419cc243a3289810673050e8ca264019cc0cc322990806aa8930c8a62401aaa14c322988106aa832ea8c64201aa8a4baa3189006aa252ea8c62041aa88c4b2a190806a98912ca862401aa6144b2a188106a982f2ac864201aa523cab2189006a944f2ac862041aa50c90941303801e3e5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x38a181b3b129b322a29210988342ba09903364230eca84206d7e90bc32a1900b56149c04c0a4228609301901e068) h2k4Z)
 (h2k4U 0x3b1ab209c3a0b99202a3290099083ac321188264b10eb0c86420992c24b3aa0811a702a10aec82640664a442bb218901992890eca86420976a0bc32a11881db230f0ca8642076c8a43ab2118826e0b10eac864209b82a3c32a118826f870f0ca864209be1a64160422509243101e187) (h2k4N h2k4Z
 (h2k4U 0x2a32a311b2a0b18919a108022c3498093e8d2112ca84602ee460cc32a190838d130f0a8c4620e2248e0321450c12908a1483801e089) h2k4Z))
 (h2k4U 0x3221aba821823192b3b2918908843ab210981bce04b2ec862406e29842b3a090197e2432c8ea24605a08942ba31180990a232cb0860426f0682ca3b11881b7928f0c8a460260848c3b2a01891bb8e0ad12864206ec3433caa18901af8a4e8d0a46025e018c8312430c42885101e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa84ca8c4206c68a2066484210eca86420e642968150422c1230640c21a01e029) h2k4Z)
 (h2k4U 0xa0c2804a8e6c6ca48a462864212ea8c6402c25814bb229900b08d050ea8c6420c210943aa31908307c230eca86420c1c913c32a1908306984f0ac86420c10523c2b219082db14522450c0a908a1303801e108) (h2k4N h2k4Z
 (h2k4U 0xa06080ac6aa68246422480f0ca84603021224c2b2190840825140c450c304a0a28641483801e04a) h2k4Z)))
 (h2k4U 0x30122aa0c39ba1b113c21bab18908032cc2190813c700a90d264204ef8844a2b099010ee028ad1262404ef484c2a3091810ed030eca864204e30c43b2a19080dec22cb0f264204dcc83c32a08190f43090eac826043d0c143b2a09900e7b030eca846204baa243b2a1908106a832eac846202ca8a4bb2a109811da250eca862402b488bc2b2109812e944f0ac8624041a50bcab2118811d928f2ca842602ca493c2b219080ad12321448941903801e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2930b0aaa3031a292219189083ab42091833e4230cea82640d9691433aa1180b54242f0ca84620df248bb42a118835b0c3a0540c4228620a41c01e0a8) h2k4Z)
 (h2k4U 0x2338a829b12a321b209189188033cc211882a7f0112ca82604a898133ac481892a7320f0a8c6240a3ec0cc32a091829f2252ec8a6204a8288c4b22898129f92320c30a4248621443801e0e8) (h2k4N h2k4Z
 (h2k4U 0x3011a0320b2b8a2a1890a9184bb2a1018bf02452ec8a4062ef6893cb2a0118bf0144f2c8a0462ef6496094448510b02a41883801e089) h2k4Z))
 (h2k4U 0xae806c20c842c4acea8a24624860e92d0024688da044a32980921ce08f28ac420687781244bb1009a2ad80f28ac40268a9443c32299081a94910ec8a46205f12243b22909815a4850e8ca42608a51143b2a190816fa890eca86420702a143ab20990225a290eca8462085064422c0a50521243801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x31381a821310b2a1a290a0984233c9009bce6210eca86420e2b08d0522450c0a90911283801e049) h2k4Z)
 (h2k4U 0x293020323a99b21130a09891a843b2a189033dd050eac86420cd28a43b2a19083109890eac86420be85143b2a19082d39310eca86420a984a43b2a19082a41252444908b02a12503801e0e8) (h2k4N h2k4Z
 (h2k4U 0x8c2860aca686604a4248210eac84621030293c32a190840c065a054108b0492230641283081e04a) h2k4Z)))))
 (h2k4U 0xa8e64ca86c2e0c862c6eeb0a8c24240c930a20461a7a03a434990086ee20f08ca026412b843c232881904ae08f08ca204618b81244ab881186e580f08ca02641b7443c232881906dd090eca864200e32443b2a1188038c890eac864201772143ab2190806c4310eac846201b10a43b22989005fa910ec8a264017ea243b229098061a850ec8a46201349443b22990804d2490ec8a64201929143aa31890056a310ea8c264015a8a3c3229890059990f0c8a26401666243b22918806d1510ec8a64201b452442c09243801e325) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc6e284aecca84686c4a8206420f2ac80624d40324baa301893500a990521213808c1501881e048) h2k4Z)
 (h2k4U 0xce82a0a86c68a46c48ac24624201290ca642097dc044a2b0901a49e05128ac246092780a433c809925dd212e8ca64026af414ba3299081abd030eac864209710943ab21900a5c4230eac86402762c143ab219081d8b032eca8642097aa14bb2a1900a5ea830eac864209745143ab21900a5d1430e8ca462096a4a4bab2190818c9252eac8640263248c89142488c1903801e227) (h2k4N h2k4Z
 (h2k4U 0x2812aa23a81b231a190988902b3ca19083dfb20f0ca86042ecec0c3b2a1900b9ca22f2c8a6402f0248c4b2a1900be30e0cf08a6420f602a3c32a18903d7064f0ca86240eb218e05424830c290921845401e109) h2k4Z))
 (h2k4U 0xa0804c80ca84a8e46ece66242620af308642060d88433aa189017ec24ead28420660a90c22b3898118222308cae6420606704b2c200991811a0aed28260460250a42bb190097a13090ace26045de48b2c4a18901800c4af08c24605fe2950920c50c12901a01e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa08a04c82eae4c6c684642210e8ac6420e4e88cb22b9900b919c10eac86420e48382b43a18903830c4af0c86204e0a30abb24180938f8a2ae8d06204e1818d032245109304a42484c01e0e9) h2k4Z)
 (h2k4U 0xcea6808a26a8ca628c24644200af3086420be1c044b2a0901acce0512ac82460bc780a3ac49009af25210ec8a4620ad10943b229180ae14232eca84602be290bcb2a19082dd13122450a4228609443801e108) (h2k4N h2k4Z
 (h2k4U 0xa6a060cac8c2844864260ed08a6240ff9214c32299083fe30980d110a29089182510c81c01e04a) h2k4Z)))
 (h2k4U 0xcc0ea8a2064ec8e6470a84ea6824208cb120642460e022c34898110e3410ea8c6240412c1242b4881910e2c10ae8c6420412a2422bb19080c5a490a8ec6240316913b2a409901171c10cae826404646843b2299081161910ec8a620436860c33aa19009121610c8ea624036e5143a3298810ce942cea906240410493b22c18090c51230eca86042448384233a99080db8c908eca602433a30b2ba419081040a8e8cb0620431428b2a3c11880c5068c8af042603141932a3c188109906380d09214508c01e306) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa86c8ea6084ec8246244c62a0f2ca86024c69823c32a18093766048ad120642dd7483cab21809346d08f0ca86420c590a3c32a1890333424f0ac86240c70a23c2b21908361a850eac86420c849243ab2189030b12920c50c0a30641443801e148) h2k4Z)
 (h2k4U 0x31b282b29b1021b8a2091a1084bab21188292e032ec8a6240a3488c32ba1018a919a10eac80264a42384bc2a118827f0a90ec8a0246a0228bb2ca190828e0714249109310a12485081e0e8) (h2k4N h2k4Z
 (h2k4U 0x1321a8a32a02b298091a190842bb21900bd0c24b0ce84620f4308bc32a19083f28a50eac84602fca18f013028292230641444a01e089) h2k4Z))
 (h2k4U 0xc8a68a2e60a24eacec646822408b12c260484cc83c32a09901a6b0490b2c0462850a842ba3099019e2250cea8640283258342ba18901a6144d0ae862045c650ac3238990172124f0a8c620464648c3b2a118820a0e0cb0e8620475230bac2319009c98b0af08c260465428baa43189017e864ea90c620456418e03444850a2506201e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x33b2830822ab1920a119a1083ca3299083c09430ea8c6240f08383b2c21900b810c2f0a8c6042e6c28aba43190839a068ce90a6024e1a18e03424450c288941904901e0c9) h2k4Z)
 (h2k4U 0x33a83a81a112b208b21890a11823c348811b375210ec8a6420cdb0943b2a1900b199830eca84602cd05243b2a1900aff9432ea8c6420c244c43b229900a9212380c8914304a42283801e0e8) (h2k4N h2k4Z
 (h2k4U 0x2b1aa1a2b10928a0a190043b2a1900c0a942f0c8a46210424a43b2a1900c0d92380c8512430c1288941903801e06a) h2k4Z))))
 (h2k4U 0x6e8a8ca480ac640acaec864422620b128e6420323902c4ba19080c8e210cea8620432180c33aa181089f4450ce8a604227d094bb2a190089f2492ec8a640227c8a42b2399080c89c10ace8642032268344aa18810c8182f30a8640227c523cc22990089f128d12a8604227c31344a2981089f0a544488c12901881e1c6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xec6aca8e46284624ca86a224010ec8a2640da88a3c32a11883689890eca86204d9c60c3b2a1881355942f0ca84620d304a3c3229081ad592380d1121448c12903801e0c8) h2k4Z)
 (h2k4U 0x46ac2ace68c0a6c6288ea8042240ead0820469810a2b3c209019cdc24ad0e8264070708c2bb2190826b2490cea8640294890bc32a1810a57122ed0a862409a8293b42a1810a3d8a2ad0e846208ce1a42b3a1890236864d0ea8642087818e81503048c1883401e167) (h2k4N h2k4Z
 (h2k4U 0x8a6cc84aa6c484262642128cae6240fa6704323a99083e99a10eca86420e9660cba3299083ad1430e8ac6240f5e494b22b990838c92328eca6420f5e324233a989038c8c308eac6240eb428e03444850a308a42441c01e129) h2k4Z))
 (h2k4U 0x3818322aa3189ab8233a921089902cb3a19009d62a10b2c860426b4a142a3398901c822508aec60246de88cabb219081d6160b0d2860246b450a43ab18109b7924b0c8e620472048c3b2a18109de8e0cb0e864207183232c3a190818b0a88f0ac6240572292b3c2190098b068e8b0c620457218c8311430c22506401e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc0a6ae4ac868446862284200ad0e86402ea3c04c2a319083a65030ec8a6402e8cc14bb2a19083a8244f0a8c6204ea048c8914424a0a30641483801e0a9) h2k4Z)
 (h2k4U 0xac8068ca0866ccaca446242280f0ac86240c738143ab219082c5a490ea8c4620b908a43aa319082a3224f08ac6420c584c3c22b11882cf9292245108b02a41443801e0c8) (h2k4N h2k4Z
 (h2k4U 0x31281a2b23298a12188904bb2a1900c0d5050eac864210285143aa3118840792920c490c302a2250891903801e06a) h2k4Z)))
 (h2k4U 0xc622ea4c8660a4ecc2a86a8608442112ac8264052cc833c2a10980cbb10cf0a86240488c233c2a18900d8b050eca86420366c0bc32a1890119a50f0ca8642050490bc2b2118810fa310eca864204f68934ba2881194b9a10eca842603be6443b2a18901081890eac864204ce60c3b2a11881151310eca864204f8493c32a118814a0b1a0541088c41a01e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x288c4a0622e4ce48a64c2a8610eca86402d9d10c3b229900b6742330ca80642d9c90cc3228190b6722312ca86042d9c50c4b229810b671238251121304a41883801e0c8) h2k4Z)
 (h2k4U 0x3103222b112b03aa189a190883ab2419082c04312cb084620b009243b2a09182b8984d30a82460ac460bb22c18902bc92328d0a2640af230baa4319082bf86380d0911290891502a01e0e8) (h2k4N h2k4Z
 (h2k4U 0x2828321b0929b892118891a043b2a19083f01832eac86240fc050c3b2a19083ee1310eca86420f2a48e034148914308a42443801e089) h2k4Z))
 (h2k4U 0x1aa3a8321081b2bb193a0a1190843b2a1908245e030ce8a26405d908cbb2a09901762430ac8e0642904704b2ba0190a411a10eca864208fc6443b2a19082071830ce8a62408ea584bb2a091817e1430ec8a26405f848c3b22990823a8e12cea826405f830c33a2891817e0a30ce8a26407221a43b2289181c88650eca864205c218d0522450c22848c01e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xcaa8a8c646ec244866422010eca84260f4d1143b2a189038d9450ec8a6240f204950920c30c0a84921903801e069) h2k4Z)
 (h2k4U 0x28322991ab2121b1329218888043b2c9081b47b210ec8a6420d1cc14bb2a1890319a852eca86024b48a0cbaa318902c2222f2ca86240d14513c2a319083469318250324424941883801e0e8) (h2k4N h2k4Z
 (h2k4U 0x2b23091aa1912a0988048910c30c0a8494228641443801e00b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLLLR : E19B.Tree :=
  h2k4N h2k4TLLLRL (h2k4U 0x303a9a0941aba2409bb28a9a19231390804a432990802df0108eb264200b5883cb2a1810824608f2ca86402091813cb2a190802460290b2e06420b35022bc4990802c521308ac2064069424c22b098101a505308ac264006940c3ab21908025c490eac862400971143ab21881025c430ea8c64200730a43aa3189001cc250ea8c620407308b44ab819082cb80cb0f264200b0c83c2a3081901a308f0a8c2604068c13c2a3099001a3032eca86420096a24bb2a1890025a852eca86204096a0cba2b190801ca292e8ac6240072894ba2b188101ca22f2ca86420076623cb2a189001d984f2ca8620407660c4ab2190801d94912ac862400765144ab2188101d942f2a8c64200ae4c43b2a190802b1290eca862400ac4943b2a188102b123242503801e4a4) h2k4TLLLRR

set_option maxRecDepth 100000 in
private def h2k4TLLL : E19B.Tree :=
  h2k4N h2k4TLLLL (h2k4U 0x1a328093c23942b1b3a891298a3c3b21900834c22990800f640d30a8642003d88232c3899000ce108cb0e624003382232c3990800ce048cb0e642002d80cb422990800f5412d0a8642003d48322c3899000cd10c8b0e624003342322c3990800cd04c8b0e642002d40cc322990800f4c130ca8642003d2832a43899000cc90ca90e62400332232a43990800cc84ca90e642002d20b2a4b9881006450ca92e26040191232a4b8819006444ca8f262040190c32a3c8981006428ca8f2206401909232bc0990007a508caf0624001e92232bc1908007a448cb0e264001e8c232c39890007a288cb0e642001e89322bc0990007950c8af0624001e52322bc1908007944c8b0e264001e4c322c39890007928c8b0e642001e4932a3c09900078d0ca8f0624001e3232a3c19080078c4ca90e264001e2c32a4398900078a8ca90e642001e293801881e543) h2k4TLLLR

set_option maxRecDepth 100000 in
private def h2k4TLLRLL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa28a6aa468824642130c8a24610566160940c9111310a0a244a0c81c01e02b) h2k4Z)
 (h2k4U 0x39aa1322b1a931b930908a180324bc0189347e80f28ac0264c73843ca2b08192d56090ec8a4620b152243b22909830b4850e8ca6420d231443ab211882e6a88f0ac86240c808c3c2b209902d8a2908b0291190521243801e128) h2k4Z)
 (h2k4U 0x2921b232b289ba902b22188191082b43a0901a4ac24eb0c846207a508c33aa189024ba850eca86240932a0bc32a18092491230aec846208da322bb421810a1e0c30eac8640293418e41603108a1442c01e107) (h2k4N h2k4Z
 (h2k4U 0x281818a010aa331920aa19083cb2a19083d48e0cb3086240e1230baca419083848a2b0d286402f4e18e0321450a2230641444a01e089) h2k4Z))
 (h2k4U 0xeca62a2d04860ca42e8a84c6806420cb0e802644e70c32c3a18109264290eca864023930943b2a19080e4c230eac862404c68943ab21881131a22f0ca862404c6493c32a1881131922a90ec604253e383c32a190814d0c8cf0a862405243133c2a18811490c30eca864204a62a33c2a189010b8a4cf0a8620442e28bc2b21908129868ecb08624042e193b2c2188110b863a0540c22506401e246) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b9822130b2a3209191a884baa31881383a22f08ac6024e0648bc2b218903830c4d0a8e6240e0a28e114244309304a21901c01e089) h2k4Z)
 (h2k4U 0x2821a3b32b9221a921899108804232b99082d070130c8a6204b154143b2299082cfb032eac86204b3c90bc32a11882c91850e8ac6402aee4c3c22b09812b412320c510a290891483801e0e8) (h2k4N h2k4Z
 (h2k4U 0x330131b00a2a2a119890a84a33a98903f986580d1121448c12888c1223401e02a) h2k4Z)))
 (h2k4U 0x4ce8a0ca8e668ea28ea486c4622400e90ca624037fc044a3289180d6e028cb30042637d504bb2289900d75030eca8620437b10b42bc90818d8b210ea8c4062280c23c32289810b0b04f0c8a2640252c0c3b2290980de2850ec8a6240370a0cbb2299080d3a292ea8c60242ea88bcab219080a5148f2ac842602d2513cab21881095942f2c8a64203484a3c2a318900c992322424941903801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1aabb2821a92193b2123099083a32c990836ce210eac86402ab908cbb2a19082ae2250eca86402c9a4c43ab21180b269294148914302a42483801e0a8) h2k4Z)
 (h2k4U 0xc6ac08a6a084ce6282cea42826410eca846209c71243b229188271c28cf12a60249ecd033c2c980927b32130ca862409eac14bb2a0918226a4530ca8426094c90cbb228918226a2530c8a426094c88bcb2a099025494912ca82460886513cb22899025492912c8a24608864961140c84a21903801e1a7) (h2k4N h2k4Z
 (h2k4U 0x8e6aa8c86ac8c460246420212cb086240f4a914ab4218813bb24290cea6402f124c3cab21180bb6122ad0e84620fac296214148314308a41c01a01e0a9) h2k4Z))
 (h2k4U 0xa2ecae0a4c8a0c824c6868642420ecb0826407b88a433aa19081c1948ed0a8462073650ac33a09901ec9290eca846206843443b2a19081858c8f0ca8264066430ab3c218901eb0b0acf0826407a42a64160422c42841901e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3122a81a2b229b21891889043b2a19083b1e050ec8a4620ebe8943ab211883b01490eca86420eac4c49110c28c0a88941843801e089) h2k4Z)
 (h2k4U 0x312321a02b12b21aa1818890903b2c2099031fa290cea86420b9654433aa09902f2142aed086240b524c2c33a09903169299058108b04a40c81901e0a8) (h2k4N h2k4Z
 (h2k4U 0xa0cc6a8a24a68622486401214490c302a2250641243801e00a) h2k4Z))))
 (h2k4U 0x28439b120b21bb2a1a119aa138b108802a34c081907be4108ed262041ed8844ab2190806de0912ac8462014f8122cb4009907bd8090cf226041ed484c32a118806dd1130ca8642014f4143a2b1098066c890e8ac64201252143a2b109804d482f0a8c246019b143c2a31188049444f0a8c246013510bc2b2099003fc310eca862400ff0a43b2a190803cc250eca8642017f08c3ab2189007aa450ec8a46201c48a43aa3109805aa24f0ca826401ea613c2329908071130f08ac246016a49302a41483801e305) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32a2b3aa3118b09398a110980323ac909835a6210ec8a4620c4f0a43b2a1881359a432ec8a6240cde8c43b2298812fba22f0ca84620d64523c32a11882f492940c8514304a21903801e0e8) h2k4Z)
 (h2k4U 0xa08840ae0ac684cc8a8c46422260f0ca8460280320c3ab21900a00c430ecb26402998c843aa31098265b050eca864207f0c0cc2b20918260a4530ac806426f690cbaa301189c022312ca842609826144b2a18109bd982f28ac406270048e0944424a41483801e167) (h2k4N h2k4Z
 (h2k4U 0xc8caa62ca86a4860864420212ace86420f90922c3b21810bc4924d0e8a6024f1848bacb219083df0a8ed0a86024e8628e214249110b10a11c01c01e0a9) h2k4Z))
 (h2k4U 0x2280b1bb28321ab8b919291908a02a3b491809a1620f0ac86042683823c2b218109a0604f0ac8604267f4243a32990819f4290eca8642063ea243b2a1908193284f0ca862405688a43b2a1908169188f0ca8624067a5249110b02941243801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0602ca06aa2ec828468442130e8c2640e248a3c32281893968e10d2a86204e2e3448312430c4284909884901e069) h2k4Z)
 (h2k4U 0x3a82b321832232a89218919084c3aa1810afb460f0ac84620ac908cc3aa1900afe28330ac82064bd83843caa19082d98b12f08a4026ba428bc2ca09902da8698251121250891885081e0e8) (h2k4N h2k4Z
 (h2k4U 0x4a6a8a6ca4866028204420f092a640300250b242c99084008a58452120c48c12c08a1901c01e04a) h2k4Z)))
 (h2k4U 0xe04ac86c82aae6cc284870a4246200e912c06424979044ab218090d860912ac862043618123cc30190925d8130ca86024361424c32a18810d85050ec8a26402c32243b2289180b0c84f08ca26402c3123c23289180b0c450eac864203909243ab218900e4244f0ac842603728a3c2b211880dca24f0ca86420390623c32a18900e41850eca842603724a43b2a11880dc92508b02a41503801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc846868ca868c4a4c2a06042210ce8a4620de981433a29180b49e0312ec84620ddc5244bb21908341942af28c6420ddc2c2bca311883418a312ac82640de4192bc4b1900b15063444c10a320a22506101e108) h2k4Z)
 (h2k4U 0xa402a8aa8c406cec68626424112ae86042a632843b2a190828f42530a8c6240a6e8944ab21900a9b14330ca86240a64383ac321900a888c30eca86420a082a343a298812800a3308ea6420a38194c23a988129306380d0914290921844c01e148) (h2k4N h2k4Z
 (h2k4U 0xc06a8a6a8c6e4c842428620108af20246fcf884c2b21810bd9e0912ac86042f854243ab2190838f4290eac86240f57093c32a19083aaa290eca86420f8e6249110b02a1250511303801e0e9) h2k4Z))
 (h2k4U 0x1bab20310a1b291b3a93990aa0803a4b29908219f00c90b26402865883cb2a1900a18e04f2ca8642085f80cbb2a190816c5030eac864205b908c3ab2190816c3032eca864205b888cbb2a19081729830eac864205ca50c8914290921243801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4328b018210abb1909a219084b3aa00993c0a252d0a80642f20583c2b21009bc7942d0ae86042e6a1c6034249111310921842881e089) h2k4Z)
 (h2k4U 0x32a19232b8a9aa1b09a09090043ab21188336a48f0c8a4620c4e623c32a188129a982f0ac84620cba523c2b218812d51430ec8a6420ce64c3c2a31900afc92380c8514428c12903801e0e8) (h2k4N h2k4Z
 (h2k4U 0xa6caca4608a84022866420ed0a86421048293b2c219084128659058108b04a0a30509283201e04a) h2k4Z)))))
 (h2k4U 0x13023b82c2029a339a12a1b1338989084ac3a19080435210ec8a602410b40cc2ba19080434a10ce8a602410b20bb2a41809042422cb08e6240106d04c32a19080413092eac86402102c0b42a39890041ac12d0a86420104a24abb21900840a832cb08640210090ba4b2898103f96130ae862400fc5144aba1809037942d2a9064200da4a3caa4189003512530a8e60420ca48bca32898103f8e12b0e862400fc3142cba18090378c2cb29064200da2a3aca418900350a52b08e60420ca28c2a3c909803e864ca92e60240f018e05122306401e345) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b2a29921819089a01082a44b1188418064f092c640306018e214248514302a4248701302a01e04b) h2k4Z)
 (h2k4U 0x2b0b2923a3100ab1a21810990832c3a190832d250f0ac84620d3e8c32c3a190833a990cb0e86420d326243b2a19083508b1a054108b02490c41a01e0a8) h2k4Z)
 (h2k4U 0xabab3921309a91a02a319810a0832c3a190820e3050eca86420962c0ac33a091824aa90ceb084620776a142bb2109824a948ed0a864207765143ab211882568a4f0ca8642095a19641604228a1303081e107) (h2k4N h2k4Z
 (h2k4U 0xca8aa068cc8ac68642644210eca84260f688943b2a11883d9148f0c8a6420f784c49111428c0a88941843801e069) h2k4Z))
 (h2k4U 0xa08046ce70aa0c682eeac4628240b2ec846025a89842b4a099015f2450cb28260456290cb2ba1908169a252ad0860425a4682cbb20981168982d2ea862405a04943b2a08191678e0cb128640259c30a343a91809598a8ead2846205581948512422c22905401e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc42aa068c6cc8682a4682410eca86420e3b8143b2a190838b224f0c8a4620e304a48312430c0a88941843801e069) h2k4Z)
 (h2k4U 0xe8ca06acca4608a864648224210eca80624ba0c0c23b281892e7a2308cb20264b9a70433aa0190ae19832eca80264b94383ac3219082e30d10ae8c6042afa28c2a3b11882df0698450921442a22444c01e108) (h2k4N h2k4Z
 (h2k4U 0x2811ab22a90b20989a110043b229900bfd5050eac86420fec5143aa319083fc92520c490c302a12508a1903801e06a) h2k4Z)))
 (h2k4U 0x12342baa3aa31c0b10a19930899004bab21098112608912ec62044476023c4b01891115412e8ca42603df444ba3290188b9d090ec8a62402d92443b228918096488f0a8c24602fb20c3a3289180b6c48f08ac246040f10bc32a190810e2290eca864203886443b2a19080ca9890eac864203585243ab219081109450eca846203fa4c43b2a19080c692909302a12503801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b2192a3b31a8132a180a1910833ac20118b3a430ceb084260cbf08c3b2a1018b609450eac84026db250c3b2a1809364063c04c0a0a50891904a01e0a8) h2k4Z)
 (h2k4U 0xb91b212b30298920ab21aa181083ac32190827e0e0f2a8c20649e2323caa309812788c4f2a8c26409e230bc2b208192788a8f0ac826049e2293c2b209902788a330ca820649e21a4c32a098127886530ca826409e218e2160450d02904c01e147) (h2k4N h2k4Z
 (h2k4U 0xc8288a26c04ac486044a22608f0ca4620fbe683c32a11883cd990f0ca84620ede6243b2a11883ef130f0ac84620f482c68150422c12508a0c21901e0a9) h2k4Z))
 (h2k4U 0xc064e8ca82e0a64e690c4a4862210eca8260465510c3b228981195422eca92260480c703b2ca09812031a0d0ea8246080a613c2b2099015a94512ca8240657450bc2a3099015a92512c8a240657448bac32109819c0c4eb08c42606702960544488c22821c01e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x281022a31aa32b1a1891889043b2a11883bd5050ec8a4620eee8a3c32a19083b0150f0c8a6420eda4948312430c0a90911883801e089) h2k4Z)
 (h2k4U 0x3012a39a2a28b28a1b0899190022cbb0811b2e581128ca2460bc3443c2a318903014910ea8c4260ac720c3a328990324c490e8ac4260ba710c3ab219082ee19109302a2250511283801e0e8) (h2k4N h2k4Z
 (h2k4U 0x4a2ac60caa8c0684282641a054108b048c188308a41a01e00a) h2k4Z))))
 (h2k4U 0x32a39a309bbab1399230b2a219090a804b43a019088bc312d0e8604222f0a4b43a190088bc252d0e8642022f08aa43b019088bb10a90ec604222ec22a43b190088bb04a90ec642022ec0c3aa3019088b8d10ea8c604222e3243aa3190088b8c50ea8c642022e30e41602a05801e185) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x9a2b1a293021b43aaa11188833c4a0109b63e210eca80642a7108cb3aa190829b2312cea86204d8a5834baa10982cb9232eca86024d8a3833caa11882cb8a30cea84620a221a43b2a10982888654248514304a22426401e128) h2k4Z)
 (h2k4U 0x21bab2329283219930b9280990a02b3c20109a74c30acf084206835092b43a109820ac230eca862049cc48b243a8190a768e10ace846209ac3242b3a18902430c50ace862048b030c33aa109824b8a50cea8620489e28c32ba109826d0650cae8620494618e4160304a42285401e187) (h2k4N h2k4Z
 (h2k4U 0x6a4c2a26a480a6c8026448210eca86420f96c164160422a0a28509303101e029) h2k4Z))
 (h2k4U 0x3a83129b230218ab91bab18891203a2c490189d16210eca864207438143b2a19081d05050ec8a642073f0943b2299081cf4230eac8462071c9243b2a19081c4a450eca86420580893c32a11881ce984f0ac846207385148914302a41283801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x80a4ccaa8a486686264224010e8ac6240e774243a2b109839c4250eca86240e745249110b0291228611303801e069) h2k4Z)
 (h2k4U 0x2aa060886acac6ec88642442130ae84620c4728343aa01892e1c830ec8a6402ac908c4aa3109830d92512ac80264c44382bc3219083098d10eca84026ac428bcac2118831006982511112848c1885081e108) (h2k4N h2k4Z
 (h2k4U 0xaa68ca4cc4884624622010eac8462102a5243b2a19084081318149110c28c0a88941843801e04a) h2k4Z)))
 (h2k4U 0xea8a486c6e82ae848c466ac2240020ecb086420503113b2c21900940c42eb0c862404f0a13ac32188113c2830ca8e64204e88c4a33a98900dfa2528cea620437e88b3c2a118812c988af2c86240432612bcb2188110c982d0a8e462049a4a342a39908124924d0a8e640249248bb2429188120068ca90e624031e1932a4398810c786382511283403401e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xec80a408a6ec26624c628424a0ecb300246df8d03b42c9180b7cb210eca86420da2c14bb2a10983582450eca86042d7890cbb229098319a250eca86042d2488bcb2a1890359144f2c8a6240dca4c3cb2298902f49258250321450a41883801e148) h2k4Z)
 (h2k4U 0x299b3a122b0321b8a1a9108834aba19082ad2a12cea80624a4aa0c22b381892aca230cea82460ab0583c3229900aa51230eac82064aa638433a29180a9e0a2ecb086420a121c432ba11882948698448910c24c22446401e128) (h2k4N h2k4Z
 (h2k4U 0x328a81a309a932a1018a1188342ba09903e0310b0ce82460fcec23c2b211883ea2310eca86420fd42c64160422a0942490c41a01e089) h2k4Z))
 (h2k4U 0x62cae490a8d04864ea6c4862200eb30860428b9c03243c9810a2c621128ca642089780a2c3c9810a2cd2130ca862048a54143b2a10189a3c250eca8602482308b2c3c98902243210eac86042870c24bb2a19009be2292eca8620478c88c4b2a118822f148f0ca8624070a4c3cb2a118816b92912ca840627164948914290911823801e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x806cacaa668c82c2426448008ceb22046f414843a32909838f4250eca86240e744c49110b0291228611483801e069) h2k4Z)
 (h2k4U 0x4e88c6e040ac6ca486a62248210eca86204b8d10c3b2298812e34232cea86240b8c914b3a298902e3224d30a86240b8c5134c2298902e3124f12a86204b8c30bc4a298812e30a38251121302a41881c01e108) (h2k4N h2k4Z
 (h2k4U 0xaa2aaab3991219908a00423ac9018c13620f0ca8462102b0a4c2b21900c0aa314148314302a2244641483801e06a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLLRLR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3302a09a2a118a1190843b2a19084148650eca8640305618e034248514304a4248609302a01e04b) h2k4Z)
 (h2k4U 0x3a31aa922299b10ab118081208433a2918834f6050ce8a4602d3b80c4b3a1180b41942ad28e4602d0628c2a3b11882e086892ed06420c8c192bc4b1180aa1063424c10c320a22506101e0e8) h2k4Z)
 (h2k4U 0x32a1b2a8200b1a12bbc19099120844baa0981254c60f0ac826408991143b2a18901ff424d30a8402694c984bb2a118824f228e8d2a624091e6834baa1881240182f2ca826046d648cbb2a11882398e0d30a8264087a313cc2a09812248c2f308a24606222933ca289019a28a2f2ac864206b01c3cb2a118815d064f0ac8260463c18e0344488c12905201e207) (h2k4N h2k4Z
 (h2k4U 0x12a328182a23b1a098991082c3ca19083d96210eca86420f1f80ab43a188139b42330ce86024e6c88c4b2a10983d7124ed2a84620f5c2a51121448c2290911821c01e0c9) h2k4Z))
 (h2k4U 0x6aee68cac864a0c86864ce4a4022210e8ac420654ac843ab219080d0b04caf086420490c0ab3c21098122228acf08642032e8932c3a0918122130cb0e8462032e492a3c310819528e0caf0864203423143ab219081240c2f0ac824604882c3c2b211880cb8a50eca842604881a43b2a19080cb865a054108a506201e1c6) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa62c860ce864eaca64482210ce8a6042e1e88b43a29900b87922ed0a86024e1028e094149110b10a11881c01e069) h2k4Z)
 (h2k4U 0x3b02b2a021912a1b9b21a8908834baa0118ad22612eac86402b2090ba34a9180ad89a0d0ea80246b6060bc32a1018ad58e0f0ca82640b2e30b43a289182c48a50e8ca6240ad81c43a3291882ba8698151122422c22905101e128) (h2k4N h2k4Z
 (h2k4U 0x80a4c6a288ca46226a84010eac86420fec8a3c2b219083fb92920c490c302a1250641443801e04a) h2k4Z)))
 (h2k4U 0xa028c8e064ce4ca65068f0c86422a0cb30864203c1c02a43498108ede2112a8c60423af8222b4481890edd21308ac06243af443c2b219008db4310eca8462036d0a32c3c99080e9320f0ac82406396c143b2a10980e5b030eac820643c6914bb2a11880baa292eac8046224c894bb2a00918aea22f0ca802463c660bcab219008ba930f2ac820642ba493cb2a100989312321442a41483801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa06c4e8eca628ca48622468401128ca0462cd18422cbb1881371d81128ac2460c25443c2a310982944910ec8a2640c11223c2a310982dec82f08ca4260c5d143c22b1098361c430eac84620dba8c43ab2190834299109302a1248511283801e148) h2k4Z)
 (h2k4U 0x3a33213399aa2091aba9098088103c32a109826f444f0ca860428b910cb422918826f2292d08a64028b888b4baa118826f148d2ea864028b850c3ca2909826f0a50f28a60428b828c3b2a1908263870cf08a64208101a44b2298902040650eca864207cc18e1148488c12c06401e187) (h2k4N h2k4Z
 (h2k4U 0x29aa19a321933292010900883cb2a1180be41490eac86240eec51434a29900be40b12ae8c2640eec29422b391883c70650ace84206fac18e054848914310b02286081e0c9) h2k4Z))
 (h2k4U 0xce86a0a686ca488a86c644224200eb0c860427dbc02a3b480991f662130ac862407d340c3a3298091f5422f0ac82064604c23c32a1180996b052ec8a46206068a4ba32909819aa2530ca860427d6613c2b2118098314930ac8420666e50c8911282941303801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29a2822831bb32a091891084c3a310983b2a2512ec84620eca523c32289903b68e0f0ca82406e8818c8311428c0a88941844c01e089) h2k4Z)
 (h2k4U 0x21abb181b8aa33b1292190884233a9908329a2508ad22640ca270433aa1900af91830cae86402be650c3b2a19083270e0cb0e86240b8c313ac321900a898c30ae8c6240a242942ba31900aba8a30a8ec6240a121942a3b18812b606380d0522450a42484c01e168) (h2k4N h2k4Z
 (h2k4U 0xc06628c86ac44a24a862010eac8462101c8a3c32a19084071312444908b02a1250621443801e04a) h2k4Z))))
 (h2k4U 0x3a1b09ba211b2a8b991b22ba10b108003b2a41098085c24eca90420621708c33aa11880822890cea826401f6a1433aa098107da830cae8462020892432ba099007da450cae826041f690b43aa1908082190d0ea862401f661343aa188107d982d0ae8642020854342ba189007d944d0ae862041f650bc32299080718b10ec8a46201c62a43b22990805b0a50ec8a640216c28bc23299080718710e8ca46201c61a43a32990805b0650e8ca640216c18e11424c0c801e2c5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x290b22b01a2aa2bb1a1899108423ac9180b606208b0f24620d7f484bb2a190835cd050eca86240c470943b2a1908310c230eca84620cca8a43b2a19083579450eca86420c624c43b2a19082a292524448c0a84941883801e128) h2k4Z)
 (h2k4U 0x8ac4e42cea8c860a646ca0268420caf0802649770c432ba10819a14250cae8426068508c33aa118826d2250cea846029b488b43aa118824b924d0ea8460292e48bb42a118826b0c4ed0a846029ac30b3c2a1188235064cf0a846028d418e8150308941902a01e167) (h2k4N h2k4Z
 (h2k4U 0x19232a30a3b2a291899084ab2399083e69c10cae86420f9a68433aa18903c51850eca86420e1e60cb23a989039c9432c8ae6420e8e48c233a99083a38c308cae6240e7228e034448909308a42441c01e109) h2k4Z))
 (h2k4U 0xa020cae8a40ea848c70ac864262130ea864026d118433aa109817f4430ec8a24605fd08cbb2299081b5b032cea846206d6a0cb42a09901b3160f0ac864206b65443b2a09901a19430ec8a264061c48cc32298901b30e10cea8624061c30bac2311881ad8a90ce8a624068628c3b2a09181a80650eca8642054e18e0542490922306101e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc28ac6c28c86e8a62462410eac86420e3a9243aa31908398a28f08ca4620e604a605224430c302a41443801e069) h2k4Z)
 (h2k4U 0x202b133b229a1b928a098a990043aa31188303d050ea8c4260c0d0943aa319082fb4230eca86420b6c543c2b2190830114524448c0a848c1283801e0a8) (h2k4N h2k4Z
 (h2k4U 0x2b18302a299b18a12109084bab21180c039490ae8c406300e294bb229081c040638450322444c12828a1303401e06a) h2k4Z)))
 (h2k4U 0x321a922930a823b339ab92218099082b43a0901911424ad0e8246044508c33aa190812aa88eb0c86420422a13ac321900908a830cae864204d889432ba1900936222aed0864204d0512bb421900934142d0ea862404ca49343aa1881132922ad0e8642044e312b43a19009138c390580c40b01a01e1a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3829b28213aa3089232189091843ab2099037ba492ec8a4620cfa8a43b2a188136b982f0ac84620d76523c2b21081b55942f0ca84620d1c4a43b2a188131f12380d1122444c12903801e0e8) h2k4Z)
 (h2k4U 0xc0a0e6ca8a4ce0c2a8642486210e8ac0246a3540ca3b288192a4160f0ac80642a7650c3a2b1018aa60e128eca2604a8630caa33899028d8692245109308912226401e0c8) (h2k4N h2k4Z
 (h2k4U 0x332a2a3129a130998a11098043b2a1900bf4a830ea8c6204f7688bcb2a19083dd944f0c8a6420fb84960540c890c308941903801e089) h2k4Z))
 (h2k4U 0xac602a8ac60ac4ce90e86842642112ea8260489b1843b2a10982264450eca8426069b0934c2a0990221a612eac8420687e90cbb2a18811bea2308d2a60248966844b2289181b59250eca84260894383c4aa0901a248c2f308a46207982a34baa09811a28a330ac864205f21c4c2b2099019c064f0ac8640256a18e0940c90c42845201e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3010aaa22a09b1a9a190908022b3c9180bcdd2130ac84260f354243a3299083ccc290eca86240e1c4a49110b0292224611503801e089) h2k4Z)
 (h2k4U 0x28321b9a40b23291929091a0804233c9180b3e620f2ac86042cc9823cab2188133de04f0c8a4620cd30a43b2a190832b2850eca86420b449243b2a19082f42450eca86420c2c8c43b2a190828aa2924442c0988541243801e128) (h2k4N h2k4Z
 (h2k4U 0x2a2b19aa321211890988043b229900c08182f08ac64210424a43aa31900bfc12380c9112424c12888c1503801e06a) h2k4Z)))))
 (h2k4U 0xc4e8e68c802caa0c648e46d0ae62420b30e864201978843b2a19080656050eca8640219580bc4ab0099064c610eac864201911143ab219008644430eac864200e70943ab21900839c2290b2c2064192a84bb2a11880642852eca84602190a0cbb2a1188039a252eca846020e688c32a399080639c0e8d0a206418c683cb2a190804f984f2ca8640213e60ca432809906316112ac8462013e5144ab2118084f942f2ca86420180493cb2a19008601230eca8642018a3843b2a190804a0c50eca8640212830cb422918805c8a930ca846200d4294c32a11808350a2ec90a64201721c3c2b21908035064f0ac864020d418d09243109201e3e5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x18a110a2199086054448312302a223051128340a41881e00d) h2k4Z)
 (h2k4U 0x64c86a4c8a82ca68c42a004620cf08a6402aab08cc3aa1900aaaa4312ca86402aaa50bb4a29900aaa8a38251130320a41881901e088) h2k4Z)
 (h2k4U 0x2919180bb2b28a29233a1a0098904c2b20990258320ed0a8642082ac23b42a1188201304ad0e8624083cc0cac3218902582a0f0ca8462082aa43c32a1908201284b0ce8264083ca0c2b3a10981ee2310cae824607b88a342ba0918253928cb0e8426094e2c64160422540c81901e187) (h2k4N h2k4Z
 (h2k4U 0x32a0201abb0a8a31890a111823ac49810be25210ec8a4620ec708cbb2a11883e11492ec8a6420f664c60522450c0a908a1843801e089) h2k4Z))
 (h2k4U 0x1aa2a2a18b211b28b1b299080108342ca0990170148f290a40265c050b42a48981170128f28b040625c04932c4a18901700d0e930a04265c030b2c2498811700b0e92b004625c02951122460e02448881e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30b2a81a293229a1909a10843b2a19083935050ec8a4620e468a3c2b211883911450eca86420e164948312430c0a84941883801e089) h2k4Z)
 (h2k4U 0x282039903192a38992118a28b022b4c0091af75410ec8a6420bd2a23cab219082f1148f2ac86042a5c50bc2a318812f292380c850a304941903801e0a8) (h2k4N h2k4Z
 (h2k4U 0x6a8ca4c84c48a62648210ec8a6420ff46443b2a11883fd18940c8512430c1282942283801e04a) h2k4Z)))
 (h2k4U 0xe0a48c6c8c86ea24e8ca6a842462012eca8640246581244ba811891158090f2a4062445504bb2289018c0d112e8ca4206303424bb2a1900897504f0a8c264040d223c32290980bf484f08ac624040d143c23289180bf444f0ca864204608943b2a11880e41890eca864203406143ab219080e41510eac846203405143ab209900c49310eca862403124a43b2a190809892508b02a42483801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x26aace826c8408caa640862240ceb082640d1ec443b2a1908352302f0ac86240cfc9243b2a19083372430cae84620cf86443b2a1908372183a054108a244a0c41c01e0c8) h2k4Z)
 (h2k4U 0xc0ae080c4a8a6a4c28486262412ec8a6420a24c14b3aa189028f2850b28c6420a3a584c2b21900a869430c8b26240a00494b22c188127f122e90ca6204a3830b2a3c188128d86380d11112508a1882c01e108) (h2k4N h2k4Z
 (h2k4U 0x2ca8c8a68aec64486642200e8cb22406fcb8843b2a18903bd4252eca86024f748c43b2a18903f19450eca86240ee04950920c50c0a84921903801e0a9) h2k4Z))
 (h2k4U 0xce2ec48aca64802a8a6866042420cb0e8642083c943c2b2118820b2310eca864208368934ba29810a129a0cb0e864207846432c3a19082059890eca846208424c43b2a1908211924f0ca846208382c68150422c08c41a01e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3b18292ab381a2a2108919884bb2298093c0e0330ca86042f00383aca31900b9a8a2eb08c6420efe1a50921430a2250891905081e089) h2k4Z)
 (h2k4U 0xae408804c6ac4e2c6e268264a10eca86402cdb8143b2a1900b35d050ec8a6420cd28943b2a11882c19850eac86420c1e5443ab219082919450eac84620ccc4a43ab211882e4125224430c302a42483801e108) (h2k4N h2k4Z
 (h2k4U 0xc068a6c2ae64a2684284012eac8642102a90c4b2299084109298150324448a2230611503801e04a) h2k4Z))))
 (h2k4U 0x3b1b2a0238a92b2182b39a098910843b2291880c5e030eca8642031520a3cab08190c4a610cae824603109143ab211880c2a430ca8e640230e88cb2a399008b61c12ad0806242fa6834ba298900a9984d0ea8640223a60ba43288190b8160f2ac86240292513c2b2118809d142d08ae46202b248c3ab209900c08e10cea864202ce31433aa190089c8c2ed08a64202f02c433a299008a30a30e8ac462029a1a43a32990088d0634245109310a201e2a6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29a32a820b132b8a1092190983c32a1908369c3130ac86420d76914c322990834722512ca86402da260c4b2a1900b1312380d0522308a41503801e0a8) h2k4Z)
 (h2k4U 0x4290829333a1a9b23391ba00990843aa31900a78b20cf0a8426098cc433c2a0918263308cf0a8426099ec13c32a11881e0230f0ca864207808a3c32a190825da250eac846207804c43ab219081e01290eac864209764943ab211882748b10eac864209d22a3c32a1188274870f0ca864209d21a68150422909823101e1c7) (h2k4N h2k4Z
 (h2k4U 0x8cea68c42caa484862264010e8ac6420fa68a3c32a19083db188f0ca86204e4a60bc22b1908392128f08ac6204efa48e03214490c304a41503801e0a9) h2k4Z))
 (h2k4U 0xca86cec0ae86aea86ec464824210e8ca640278910c3b2298901dd2850e8ac460276a8a43aa319081d7a250eca8642077e6443a3299081b5148f0a8c46207424a50522430c0a503801e0e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1832a2b2a1a31119090a18804ba2b1810ba6e0512ac86204e9b423c22b19083a3428f0ca86240e989149110b02a2230541243801e089) h2k4Z)
 (h2k4U 0x301a2aa231aa98b8b2090919002a4348118b1ae210eca86240c694143b2a1890315c250eca86420b4f08c3ab219083072290eca86420c626243ab2190831714524448c0a84941303801e0e8) (h2k4N h2k4Z
 (h2k4U 0xa4ac06aac8c28646282410ea8c642101c8a3c32a190840a149224430c302a1250641243801e04a) h2k4Z)))
 (h2k4U 0x3b131ab0229a821141a08c3aa099084c3aa1900941c610cea840624b911433a2901892e424cf0a86042506984bb2a118092e2492ec8a46024b88a3b2a499081489c0ecb286420522684bb2a18091481832cea84620508584bb2a18901099450eca860243a650cbb2298901099250ec8a60243a648c3b2a10981420e10cea86420426324b3aa18810e98c30ce8a64204262a4b3a298810e98a30eca8642033e1c43b2a11808d18692cea840623461943b2a18810c806380d0924310a101e2e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x931903b288ab92b22a01a19082c33a1188347b10b0ec86420d0ec243b2a1908350b02b0ec84620cfc943c32a190836fa42ad0e82640db86243ab2118837e183a054108924310b01a01e0e8) h2k4Z)
 (h2k4U 0xecaca2a048806ca286826642410e8ac6204aeb40c32a398812ba4232a8d06420ae8893aa349810ab99c0f0c8a6420ae46133a4a98812b894328d0a6420ae0324a32c18902b78a58249111310a09281c01e108) (h2k4N h2k4Z
 (h2k4U 0x30aa28bb1ab82a21811108983c2b209183d0b10d0ea82460fdec0bc2b218903e0a310eca86420fb21c64160422a1148490c22a01e089) h2k4Z))
 (h2k4U 0x24133982a11bb01bab0a109a92083cc2a1009a374610eca846208210934c2a0109a372612eca86420820894234a990823e9a0f30a864028f860c4b2299009631230eca864208de38344aa1081a318c2d30a8426081c294b3a299009a20a312ac8642055a1c3cab211881568692eca8640255e18e0342490c42885101e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3ab3883021b21228a1a991084b3a29900ba3a230cea86420f3e58342ba18093c9142f0ca86204e0e48b42ba18903a28650aec86420e1a18e054448312308941842c01e0c9) h2k4Z)
 (h2k4U 0x28b022a1a29bb031099920928832c3a1908344302a90ec6420d183843b2a19082d48d10eca86420c6030c3ab218903438659058108a848a1484c01e0a8) (h2k4N h2k4Z
 (h2k4U 0x2318132a8a19a12908603214510a304a2230641481881e00b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLLRL : E19B.Tree :=
  h2k4N h2k4TLLRLL (h2k4U 0x3b29a092a1bb489ac3229a3990b1390803a4b29908029f00c912a64200a5903242c9908029620f2ca8640209b813cb2a1908026e028b12c642009d5022c349908027521308ca2064093424c2328901822505308ca246008940c3b2a1188025c490eca8426008d1143b2a10818234430ec8a46200970a43b2290980234250ec8a420608d08bac4b1188027340eb0d2462009cc83c2328099024b10f08ca4206088c13c23290980223032eca86420096944bb2a09180232452eca8240608c90cbb229908025a312ec8a246008c894bb228901823222f2ca842600aa613cb2a108182a9832eca864200765443b2a118801d9490eca8642005e5143b2a19008179432ec8a64200764c43b22918801d9290ec8a642005e4943b229900817923242883801e4a4) h2k4TLLRLR

set_option maxRecDepth 100000 in
private def h2k4TLLRRL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6ac088a664282a464200ed128640305bc048312430a12508a190511223801e02b) h2k4Z)
 (h2k4U 0xca2c28ca6a64804a8608446220f0ca86420d2e8c43ab21908341190f0ac84620aae2c3c2b2190832c0a50eca84620d341c43b2a190834c865a054108b04921283081e0c8) h2k4Z)
 (h2k4U 0xa48cec64a808a4a2ce2a2626480a8d120246935883c2b20109a23e08f0ac802468ed812432c9009a52520f0ca846205d10a3c32a10981dcc250eca864208caa143b2a19082332510eca862408d69243b2a19081f4a310eca862406048a43b2a1890196a250eca864209404c49110b02621443801e1a7) (h2k4N h2k4Z
 (h2k4U 0xa8ce0c80c64a86a4268624212eca84602f5ea0cba329900bd8242ed2a86402f54583ca3299083ae944f0a8c4620f1449432a391883ac0a4d0a8e6402f5c28c2a3b118839a064ae8d04602e9018e0540c510a3088c1903201e129) h2k4Z))
 (h2k4U 0x84d08282a6c68ca42cea4ea66420010cea826405029243b2a0918140a450eca8264046290c33a28990140a290ec8a24605028943b228990118a22d0ea86240502543c32a1098140944f0ca8624046250b43a29890140930f0c8a4260502493c3229890118922cf0a86420502343b42a11881408c8ed0a8642046230b3c2299081408b0ed08a46205022a3b42299081188a38450921460e001e246) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x60a8ca48ac66ac224c2846010eca86240e1c5449110b0292224611283801e029) h2k4Z)
 (h2k4U 0x4ea0a6a46c886ac4ac80224260ead082640b588a433aa19082ce142d0ae82460b524a2b3c218902d30b19058108b10a10c81901e088) (h2k4N h2k4Z
 (h2k4U 0x2928822a9b20a1923189043aa311883fb22920c490c302a1250621243801e02a) h2k4Z)))
 (h2k4U 0x3922aa1bb1231c0bb329a921889002bc2319080e5701128ca264035580a33ca98108e4d412ec8a6042391424bb2298900e2d030eac8640236d10b43ac80918e3320f0a8c6204286c13c3229890092b032eca86402370a0c3b2298900a52250ec8a604225688bc32a18900a2944f0ac8640224c50bcaa311880d2128f0a8c4260386493caa318090c892321430921903801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3b8091b21ab831aab21a89210842b23899036c1c12cae82640db06843b2a190836b1910eca86420d3660c33a2989036a1610eac82640b2050cbaa309182c81230ec8a6420da83842bb209182c80c32ae8c2640b2028c33a289903298690ec8a2460ca61943b2a19082ac86380d0522450c22848c01e1a8) h2k4Z)
 (h2k4U 0x3392183b1a8b9222c311a8821908343aa1900a44424d0ea8642091108c33aa190827c2250cea864029f088b43aa118823c144d0ea846028f050b3c2a190823c0c4cf0a864028f030c3b2a19082420650eca8640290818e4160308a41302a01e147) (h2k4N h2k4Z
 (h2k4U 0xec2c06a2ae4a8c6408824620f0ac82640eeac42c3b218903e2b02f0ac82640fb68a64160422a1148490c22c01e069) h2k4Z))
 (h2k4U 0xeca602c8a68ca408ae4e686424208f2ca06247c098432a390981efa252ca8e64207a8704b2ba19081db9a0f0ca824606d6613c32298811631830ce8a2640786583c2b209019be942f0a8c246069a493c2a309019899230ea8c62407b63842bb211881e50c90aec8420669830c2ba310981d50a50ae8c420662028c2a3399009af0710e8ac460257018e03444450a308a401e227) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x310aa81a21b32a28991a09043b2a19083b4e050eca84620e5e893c322990839c130f0c8a4620e8c4a49112422c0a88941843801e089) h2k4Z)
 (h2k4U 0x8ac4e062c86c886c4a62a44200cf3084602c91c03cab209902e9e02f0ac84206bbd10ac3b48190b23b20f0a8c6204bbec14bb22989029f22530ca82604ad088bcb22899032212521430a2250609483801e108) (h2k4N h2k4Z
 (h2k4U 0x2b1a28a93299091a2188044b229810c0de08f0c8a642101d0a3c32a1890406a4924442c0a848c188541243801e06a) h2k4Z))))
 (h2k4U 0xc0a828e704a4a30e6ca82c6c8e464200eb0c86420209c0323ac9908081e20f2ca864021fd813cb2a190807f6028b0d26420205484c22b0901866505308ac246019940c3b2298900704250ec8a62041c108b3acc0099080340eb0d264201dcc83c2328819063308f08ca2604140c13c23289900503030eac846201fa924bab2189007a2452eac862041e890cbb229188063a292ec8a6240142894bb229881050a22f0ca862401ca613c32a1881072982f0ac84620196523c2b2189004e144f0ac8620413850bc322990806a930f0c8a46201884a3c3229890045924f0c8a620411648c89142903801e3a5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc62e8a4a8ec8a6ce646284200e8d306024d699044aa31908354e088ed306024d7b5044aa3190835e504f0c8a2640d752243a3298902c14510e8ca2640a3f123c23289182efc450eca84620c80923c32a19082fe94508b02a1230641283801e148) h2k4Z)
 (h2k4U 0xa484ac26a2cc46e08ac680628420ead2842069a29832c3a11881cda50cb0e86420736923c2b2118821aa30f0ac8642086a8a32c3a1188215990cb0e86420856623c2b2118820d8b0f0ac864208362a43b2a11882118710eca864208461a68150422c09243101e167) (h2k4N h2k4Z
 (h2k4U 0xa0cc8c8a64aace28262644010eac86402f9b8143ab21900b925050ea8c6420e46893c32299083a3184f08ca6420e705148914422c0a90921303801e0a9) h2k4Z))
 (h2k4U 0x30822a81902b3a3a9bb3211a090842a3b09181a86050a8ec246069f80acba3189017bd02af2c826405ef20c234b989017ba430c8f226405ee88bcb4219081a8150f2d08642069e50b422c918817b922c912a64205ee30bb4a411881a80a8ed290462069e28c490c308a41841901e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28182028a89293b2109189a043a2b1188398422f28ac4620e344a50522450c0a48891903801e049) h2k4Z)
 (h2k4U 0xa644ac8c2866c4aca880260420ed0a84620bfd20cb42391882f8222d2ae86420bba5134aba1900ae7142d2b084620b821a22bc49900aa00638252114310b01882901e0c8) (h2k4N h2k4Z
 (h2k4U 0x6a80608acac68a242644210ec8a4261008494b3aa11884020c980d1121428c2290911821c01e04a) h2k4Z)))
 (h2k4U 0xc02a8ae9064468ceec86ec4a642200cb30864204b3c02a4349908129e2112a8c42063fd8144aa310980ff6028ad1246204a7484c22b09018ff505308ac24603fd40c3b2a19081234250eca8640248d08b2c3c99081283210eca864023d6c143b2a19080f5b032eac864204ba914bab2190092ea430eac8462046e8a43ab211880a52250eac8460229488bcb2a118812e984f2ca846024ba60bc32a190811b930f0ca86420294493c32a19008a512322450a41483801e2c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x40a0aea08c646acc46862422810eac80642c7d10bc2a30118b1f4232eca86042c7ca0cc22b1018b1f222f2c8a6402c7c60c4a329180b1f1438150924310921243801e0c8) h2k4Z)
 (h2k4U 0x2a1bb0321b091a22b210891a803a4b299082a07012ea8c2640a7540c3a2b1081a9fc230eac86204a74c14ba32891829fa4521450a0a28521303801e0a8) (h2k4N h2k4Z
 (h2k4U 0xca84a0a6ac24c8264868420d0ae86240ef308c3ab211883f29430cea84620fc828f013028492230641281901e069) h2k4Z))
 (h2k4U 0xc02a8a8e6c6a8e88cc4ae4642200c90b24206879883c2b2091821de048caf24026875483c2b2091821cd090eca846205b30a3c2b2109819f4250eca864208709443b2a190816f230f0ca862406608943b2a19081bc130f0ca8624072a4a49110b02a21443801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x312321ab2031321818908a90432ba09903cb228ad0e82640f222a64160422c4284520d01901e049) h2k4Z)
 (h2k4U 0xaab9a123b023329a189118834aba1908332aa10cea86204c3aa0c2a339881329a232aec86204cf2583c2b2189030e144f0a8c6240c36493c3229900b0f122f0ca86204ce43842bb2190831b8c4ed08a6240ae829433aa1900adb8a2ecb084602c161a3b2c219082890658148910c30c22506401e1a8) (h2k4N h2k4Z
 (h2k4U 0x2464a4a8086aa0886246219058108b04a0a28509303101e00a) h2k4Z)))))
 (h2k4U 0x342298391aa1a2b390b22a9b399108803243a990805b700f2ca8642016b80a2bb4990085a5212eca86402167414bb2a19080525030ea8c640216508b44ba8109854b80d0f2a4026152d03c2b20189038b10f0ca860240e2c23c32a19080333032ec8a2640142a243b2a09900482832e8ca62401429443ab218900482430ec8a26401166243b2290980419850ec8a20640f860c3a3298900459510e8ca24601065143a32809903e1430ea8c62400ea4c43a2b099003a928f0a8c20460d048c91122243801e305) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc0c0a8a264426864218150920c50c0a90921844c0a81901e00c) h2k4Z)
 (h2k4U 0xc2808aca4e886aea2c406262410eca84620d468c23cb289903529a0f0ca86420b38643c32a19082ec9890eca84620cea4c43b2a190834c928f0ac84620aac2c3c2b219082f58a9a054108b04920c21901e108) h2k4Z)
 (h2k4U 0x231a90a2ab202a3192b9a00991084bb2a18901fd4512eca8624084b124c32a109821bc44f0ac840268ba343c232809924e0c4f08ac40269602c62160340a21241881e0c7) (h2k4N h2k4Z
 (h2k4U 0xa0cc88ac6a6282a2462464010ea8c6420f68893c32299083de1850eac86420f585249111428c0a88941303801e069) h2k4Z))
 (h2k4U 0x1822b2a3b3138a32a1b29909098032bca18901707008f0b246205b7484ba2b108195dd05308ca246055d40c3b2a181096b424f0ac860425a4c23c2b2190097294930ac842065ae50cc22b11809651290ec8a624059a4948914244889903801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa24cac88206ce6880646a402ed0a80264e40296114248311304a21901881e029) h2k4Z)
 (h2k4U 0x3b2a08212a29a2b1b11909908032cc219082eef00e8b124206bb38844b2289902966032eca86420a8b40c3b2a11882e0428f0ca84260a7f08bc32a10982eab0330ca84620ad288c4b2a09902ef14321450a4248621243801e128) (h2k4N h2k4Z
 (h2k4U 0x322b2210a1a998290811883c2b21180bfd9438152122450c22c0889901901e02a) h2k4Z)))
 (h2k4U 0x4ae6cea20ec688aec048624a826420ed0a8642045920bb2c21908116442ce92a2604442a8433aa18901022850cea862402f2a0b3ca28981110a610cae8624040891432ba18900bca432ea8c624038e894b2a398090cfa22ec92a206444268343aa1908102188d0ea864202f260bb4a28819110960d0ae8642040852342ba19080bc942f2a8c642038e4a34aa398810cf922ad08e642029a2a32c2398900a68a4cb08e620423c28ab24399080a6868ca90e624029a1932a43988108f063825050c3103401e306) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29bb212b2190b2a29889219003a4b41081b73681128ca2460ce7843ca2b1098339608f0c8a4260c1d243c32289182984890ea8c2460c2d20bc2328918332c490e8ac2460cf110c3b2a1908328a910eca86420d0aa23c2b2190836ea310930291184541283801e168) h2k4Z)
 (h2k4U 0xce486ca086c02ee4caa86244210ea8c4206a1940c2a348091a859c10eca84620a0c60cabc218902850d18448512304a21301881e088) (h2k4N h2k4Z
 (h2k4U 0xa608ac8a8e42c86a4422612eca80264ec8893c32a00993f0184f2ca82064e38496094448311302a41483801e069) h2k4Z))
 (h2k4U 0x30118ba2a1bb22a192330a9089802a34c188120de40f28ac04627418422cbb1810a0d58112a8c0642833443c2a310981d2c90f0a8c426074d20bc22b109816ac50f08ac264071d123c22b10981934430eca864207469443b2a118820c2310eac8642082e64424c0a88511283801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3329aa312192311a1a89088043b2288193bda84f0ca82460ec8516094448309302941883801e049) h2k4Z)
 (h2k4U 0xca8082ac6e48882eac46264200e90ca4620cc3c02c33c9009b2fb210eca82604a8ec143b2a099028cb030ec8a2640bb48943b2289812cf222f0ca84620ca8523c32a0901aef142f0c8a2460b244943b2289812b492320c450a288941903801e148) (h2k4N h2k4Z
 (h2k4U 0xaca6c8ea8264282846400f0c8a64030438143b2a1180c10d050ea8c642101e893c2b2118840794520c510a302a4248621303801e08a) h2k4Z))))
 (h2k4U 0x30293a820ba2903b21231c2b0999084bb2a19080a9e052eca864022a580bcb2a11880a8d02ed28a64202a320a43b299008a82612cae84620284914b2ba118809b2432ac8e6420284894ab23990809b22308eca062429e582cb3a19080a6950d2ae8640229850b4aa399008a71230e8ac602429e3832cba11808a70c2ad28e462029a2a32ca391808a60a32a8ec64202961924b43918808c06312430c22906101e266) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x31aa2a31299a290bb090992002a3c48819365620f0ac84260d8b82242bc8811b66520f0ac84620a330a3c2b21098298c250eca86420d8ea23c32a1908340a310eca86420bc68a43b2a189033013124442c0a44611483801e128) h2k4Z)
 (h2k4U 0x328233281a228b21390a990891843b2a1900a6c4890ea8c64028f50a4bab21810a6c2452e8ac60428f48944b2a1809239982f2ac862048e650c3b2a19082779310eca8620484448e0341450c22903801e107) (h2k4N h2k4Z
 (h2k4U 0xc08c0a86e2acc464a62264810e8ac6420faa88c3ab219083db1510ec8a4620f6a4a503224450c304a42483801e069) h2k4Z))
 (h2k4U 0xa0c8608ec68a4c46aee2a242648090ed202467614843b2a19081d7d050ec8a624075d0943b2299081d6c230eca8642073a6243b2a19081d61510eca8642074a5143b2a19081a99290eca8642057a4949112302a12303801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca0680a0cc6684c4282642a12eac84062e77423c22b1908396c28f0ca86240e849449110b02a2224511303801e069) h2k4Z)
 (h2k4U 0x30382321b293a8abb2118990833c2a1908313a612eca84206b1e90cbb228901ac8222ed08a0642c4a583c322990830e9310eca86240c4c383b42a099030e0c8cf0a86042bf830b3c2288192d70a30eca84260b00193c322881927f8638150314428c22906101e168) (h2k4N h2k4Z
 (h2k4U 0x30aa0219a30a1909190a84a3b2990840bf010ea8c20650164943aa30811c0012320c450a28490a30641483801e06a) h2k4Z)))
 (h2k4U 0xe06c2a08048ac64aec684eac4826208cf2a260451550233ac89811455212eca864205134443b2a19081425050eca864204a51443b2a18901094450ec8a64204a50c43b2298901094252eca842604f2914bb22909813ca2530ca82640506614bb2a09811441830eca864203da5443b2a19080f61450eca8640241e50c3b2299080f69310ec8a64203d84943b22990090792380c88c22903801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x328933ab9300aa2991a0a190843ab21018b7ca44f0ca86402db462343aa188137c982aed084602d6a323b2c21018b5f0c5a0540c4228490b01881e0a8) h2k4Z)
 (h2k4U 0x6c8a04ac86ec8ef0668a424210eac84620abc9243aa319082af2310eca86240a6a6443b22899029a988f0ac84620aa6523c2a319082a99314148314428c0a843801e0c8) (h2k4N h2k4Z
 (h2k4U 0xe2aac6ca602a8688042446210cae86240f868c33ac218903e2930d0ae82640fde4a32bc218903e00b0cb0e82640fce2a68150422c0a48610c21901e0a9) h2k4Z))
 (h2k4U 0x293a29b230218ab1b8ab18891202a3449180a35620f0ac846208c98122c349900a355210eca864208c94143b2a19081b74250eca864208c108c3ab21908229a450eca846207628a43b2a190816a224f0ca846208a6613c2b219081d8930f0ac846205a84948914302a41483801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc28ca4e808aa6a2046262480f0ca86420ee89443b2a19083d1a310eca86420f484c68150422c1188308a41a01e069) h2k4Z)
 (h2k4U 0x231ba82b3a1aa21a93091890802b4c21188341f00f2ac82640b2b80a43b48118b41520f0ca84620b770a43b2298812c9422f0ac86204d02c14bab218902f8a4530ac82604b4290bcb2a099034012521450a2230609483801e128) (h2k4N h2k4Z
 (h2k4U 0xca20aa108ec88644266420b30e8642104f8842b239890411602eca90642104508cab2411884112230ca8e642104e7034c3a1890411182b2f08642104450b3cc211884110c34248514304a42484c0a81901e10a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLLRRR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32a310a9aa1910a188060520c490c302a2250641243801e00b) h2k4Z)
 (h2k4U 0xa62ac4604aca2c86c808426420acf086420d46942c3a309903529a0acf086420caa642b3c2190832c1890eca84620d484c3c2b211883508b1a054108b02890c41a01e0c8) h2k4Z)
 (h2k4U 0x301a8a812232b9b3b3a2912099083a2c49009a4be20f0ac86042887823c2b21810a38e048cb126024955483c2b21810a54d08f0ac864205830a3c23298901b44250eca86420870a243b2a1908236284f0ca8624060e8a3c32a1908197a250eca864208cc6243b2a190824e930f0ca8642067a4a49110b02941443801e1c7) (h2k4N h2k4Z
 (h2k4U 0xa084ce08eaae66c8624624212c8ae6240f68703cb2a1810b9c982f08ca6402f0250c3b229900bdc8e0aed086204e6c30ac3a310983d70a4ae90c6420f5c1a5092444508b04a22504c01e0e9) h2k4Z))
 (h2k4U 0xc46ca802a6c8ca08a6e48264240ed2a8420657ca0cb23a989015e9a0d12a8462056a612bcb2098115e1832ae8c0462576582cb3a190815d14490cea620454e48a3cb298811558a28ad0e64205721c50924442c42243201e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8ca806a4028cca4a62648212f0c86204e0490bacb218813868c30b28c6402e2e28d0322450c22848c1901901e069) h2k4Z)
 (h2k4U 0xca0a2ace908a44ee68644622128eb06420b81503c23299082895030cae86240a5310b3a4299082e02a1290ac6420a24a0cab239890294a22ceb286240b6850b3aa418902b31232af086240acc30c2ba498902da0a3814910a310921841c01e148) (h2k4N h2k4Z
 (h2k4U 0xac4aa26c8c66422688401414830c302a2244641483801e00a) h2k4Z)))
 (h2k4U 0x104a0806cea46ec2aec8248e628420f12ac062441d1843ab21098104c2490b2c40263f8a84bb2a19080fd2892eca864203168a4322c989010a9c10cae86402428683cb2a1810909984f0ca860243e660cb3aa099010916112ac840263a650c3a2b10980dd12530a8c402633648c3b2a10980f88e10cea846203cc32432ba18810e60c30ce8a46202882a4b3a290188d30a52ce8a402627428c323a99008bc8710eac864022d01a432ba108189506380d09243109101e2c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1ab2b011a3a0ab23a988219108432ba0990345b110cae82640cbec142b3a109832d2490eac86420ce890c3b2a1908372225a0541089824a0c41c01e0a8) h2k4Z)
 (h2k4U 0x93309aa39aa20b993932a18010833c229908245424cf08a640291508cc3aa190824524530ea8640291490c4b2a190824514512ca8640291450bb4a299082450a4ed28a640291428bcb2a19082680712eca846209a01a43b2a19082198650eca8640286618e09444c0c82906201e187) (h2k4N h2k4Z
 (h2k4U 0xa04668cce286ae6ca4842210ce8a6240fba5843b2299083ee8e10ce8a2640e1e1a43b2289183878650eca84206e1018e034148914308a12306081e0a9) h2k4Z))
 (h2k4U 0x28213b31a8839932b9c129908a2043b2c99081f7cc10eca8620462720bc2b20981189c42912ca0624800984c23291881ff24508d2a60248006844b2299081ff1850eca864207f03843b2a19081f40c530ca8640263a30c3aa311881bb0a912c8a460260228bc22b19081bb071308ca640260218e0944424c0a905201e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc0aa88ac6a4484c6284262010e8ac4620ebe8a3c32299083b69890eac86420ee65448312430c0a90911243801e069) h2k4Z)
 (h2k4U 0xea8c628a0cea46a48c06442820f0ca84620b38943c32a19082eca490eca84620caa8c43b2a190832c2290eca84620cb44c3c2b2118832c8b1a054108b04620c21901e0c8) (h2k4N h2k4Z
 (h2k4U 0x8a2a46a0a4c806482428619058108b04a21484c0c21901e00a) h2k4Z))))
 (h2k4U 0x2b9a0b9324323aa09b0a2919b290108043b2299080826090ec8a62402098143b229881082602acf0864201c7122b3c21890071c44acf0862041c710cbb241908071a292ec9062401c6894bb241881071a22d308a64202086234c229890082184d308a620420860bcac21908071948f2b0862401c6513cac21881071942cb29064201c62a32ca418900718a4cb29062041c628b43aa19080880710eca8642021c1a43b2a18900870650eca8620421c18d2124310b001e2c5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28b392b2982290ab22019099083c32a118831fa90aed084260ceaa0c3b2a19082fd984ead084620d3460bb42a190833e0a5c04c108a448a1484c01e0a8) h2k4Z)
 (h2k4U 0x329398212a82310a333a88a189183a34c0091a6e64108eb264209af8843b2a1908239e02f0ac8620488b10bc32a1900a5e430f0ca8620466708cbb2a190823424530ac8620487c90cbb229908260a2530ca862046e888c4b2a1900a7198312ca864027c248d0522308a41503801e187) (h2k4N h2k4Z
 (h2k4U 0xc2aca86aa6804a80866442210eca86420f98c0e815042291228611303081e029) h2k4Z))
 (h2k4U 0x32b21ab983082b222b91a1910882cbc219081c2e210ce8a64206bb0a4ab3a18901bd2452ce8a62406de89433a29881186a230c8ae6420704704b2ba19081b99a0af2c862045f260abb4219009bf948b0ec8640262e4a3c322988118d122cb2e862406ec3132c3a18109b60a4cf0a860245e428d0524442c42881c01e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa084a8ec6ac28a22462864010e8ac6402e674143b2a11883979850eac86420e5e5143a2b19083919310ea8c4620e464a49112422c0a88942243801e0a9) h2k4Z)
 (h2k4U 0xc0a0c4ec08a2a68e468646242112ae86402c1f2843b2a18902c44830eca86240ae908c4ab2190830eb0330a8c6420b5a88c4ab2189030e14330ca86420c32383ac3219082c30c32eca86240c022934ba2990827f0a2ec90a6420c141a4c23a98902d98638250514290911884c01e188) (h2k4N h2k4Z
 (h2k4U 0x3022b02a29b1a1891188903ab4a19084069a12b08c602500828c23ab189040886580d1121428c12888c1423401e06a) h2k4Z)))
 (h2k4U 0x203b2a82029bb0993399130a9890a023b4c009913e5408ecb226044cb4843b2a1188127d110eca864203e34143ab2189013ac450eca8642047b0c43b2a18900c04252eca862404f2a14ba2b1098119224f0ca864024b6643cb2a09900f1184f0ca826043f260c4ab210980eb14512ac8620441e50c4a2b19080d8130f08ac426032c494c2a3090192192380c88c22503801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xac208a2906e44c8aa68646420108eca6420df7c03cb2a190837d6032ea8c4620cd540c3ab219083353030eca82460dda6143b2a11882e61830e8ca6240dda5443a3289182e61430ea8c4620dda4a43aa318902e6123224450c290922243801e148) h2k4Z)
 (h2k4U 0x28a31aa0328a92119a01910b0843b2a19082a91510cea82640a9c50abb4210982a69319058108b08a40c81901e068) (h2k4N h2k4Z
 (h2k4U 0x2b2a18a939a132181208990043ab21900be79310eca84602f9e4a3ac3219083bb0a52b0c84602eec28bab4211883bb0652ad086402eec18e214148914302a42487001e0c9) h2k4Z))
 (h2k4U 0x29b2138ab2a3b28229a1180991082c3b201891e1430caf0860426eb0a3b2c2098116ec250cea820648b289343aa188122a930eb0c846028b0323c2b2099021d0690eac824608781968150308941842881e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe0cac68caca24868a22464010eca84620f066248514428c0a90921243801e029) h2k4Z)
 (h2k4U 0xaeca8cae246a864e86862442010ec8a2640cfaa23c32291882fd1890eca86204b5660bc23291883131490eac86204a7250bc2a31081b1f12380d1121428c12503801e0c8) (h2k4N h2k4Z
 (h2k4U 0x42aace42a86a80624684210eca86421030c1432ba1098412b039058108a908a1484c0c21901e04a) h2k4Z)))))
 (h2k4U 0x3831229b28c1a3a192b41239abb090803acb21908071f00e8b3002641c3903242c990806fe2112c8a260414b8144b228990052e028b0d264201b9484ba2b0901866d052e8ac246019b40bc32a189006bc44f0ca862041af10bc32a190806ac30f0ca86420107093c32a1900841c22eb0d264201a0c843a2b0819064b090e8ac420612ec143a2b109804bb032eca84620196924bb2a190804e2452eca8640213890cc32a190806222930ca86420182894c32a1900860a22f2ca864201ca613cb2a1900872982f2c8a64201784a3cb2a190803a924f2ca864020ea48c88a41503801e385) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x22a89b28210b2132b9b1120983a32c9809356e210eca86420d57823c2b209902a9c292eca82604c0a8a4bb2a00992c2a24f0ca80264d52613cb2a08192ac1254448311302a41483801e0e8) h2k4Z)
 (h2k4U 0x31ab881aa233a9219b392921088032c3a1188261f00f28ac42607e180cc32a1881230d052eac862406e340c3b2a11882614850eca846207ff20ac33c8091a603210e8ca64206c2c0cbaa3118825c2292eac846207d488bcab2190825d1512eac864207d650c3a32989025f925128ac46026da48c490c290911883801e1c7) (h2k4N h2k4Z
 (h2k4U 0x2a83022b21b23a92118988902c34a18093e3aa10eca86402eb488c33aa19083e1160f2ac86042ecc50bcb2a18093ad922cf0a84620f5e2a3c32a10983ac064f0ca86240e3e18e05424830c310921843401e109) h2k4Z))
 (h2k4U 0x28b9a39b3019392aa232a1090984abc2181098af0112a8c24066258123ac48918185d212ec8a64205f540c3b2a1810981c24f0ac8604261ec24bab2118818a2490eca8602460c60c3b22990097a931308ca64025e24a48914290889443801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29a881302a3a9b2092119883c32281893940e0d128a6240e1a2c48314428c4284909884901e049) h2k4Z)
 (h2k4U 0xa04080aca6e88c30ec826642410ec8a6204b1d08cb2ba18092fa1a0d2ea82640be66243ab209182f10e0b30e84026b8a30b44a281892808a30cb286240b301c4b242918829d8634448512302a42285101e108) (h2k4N h2k4Z
 (h2k4U 0x2830201aa9a8a1199089203c32291883ffc89414430c302a1248641283801e02a) h2k4Z)))
 (h2k4U 0xec02806ca48a08662c4ceea64a248108cf2640247d883c32280990f7e10f0c8a20643df823c322809911ed10f0c8a206447b4243b2a1908102c310eca8462040b0a3c2b209180d2a90f0ac8426034aa23c2b2109811b284f0ca82460474943c32a109811d248f0ac8246029e8c3c2b210980a7a290eac8246040e6443ab210981039890eca8246040c5443b2a109810314920c44c09243801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xec6ca64e4ec2a0a886204862410aec84620dd6c442bb21908375b08f0ac84620cce8c3c2b21908333a28f0ac84620de02c3c2b219083780a90eca84620dc61c43b2a19083718699058108a82509243101e108) h2k4Z)
 (h2k4U 0xc0a864a62cac8a8c6c248624012e8ac0624a5d4143b2a19082859850eca86240a3e543c32a190829694524442c0a48891283801e088) (h2k4N h2k4Z
 (h2k4U 0x2e0a84ccace648624462812eac86024fc090c3b2a19083b5222f0ac86420f764c60940c8514304a41483801e069) h2k4Z))
 (h2k4U 0x2821bb240a93a30ba1b9a99090802b3c2118821670112a8c624084d80cc22b091820bd030ceb20246846c843b2a19009cf3050eca8642073ec0c3ab219009d22430ec8a462071e8a43b229890193a250eac846025ac88bc32a1098209184f0ca8460278c60bc22b0918193924f0ac8460260648c8911430a41483801e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2821a3b3129a1ab09190a08033ca29900bc4f0130ac86240ebd40c3b2a1900b8c3052ec8a6240f0c893c32a18903c3944f0ca86204e7c50c8512430a0a50641283801e0c9) h2k4Z)
 (h2k4U 0xc4aa026c684ccaa68880642240af0c84620c60c42c3b2190832db050eca86420cd88943ab21908338183a054108a424a0c42c01e088) (h2k4N h2k4Z
 (h2k4U 0xc4cac66a28a6462428112ca8624102c60c3aa3189040512380d0924444c12888c1503801e04a) h2k4Z))))
 (h2k4U 0xe0804e8aa608c8c46cae864a642220ed0a8642033b223b2c219080cec48ce92a0264340a8433a290098cc282cf28a0264340984323a90098cc2430ca8e620433e8c3b24a89018ca9a0d0ea86042274613c32298090ac982ed28a240632a58342ba181089d144f08ca60242b250b42a390188c8124ad08e460229c2a32c23909809b0a4ac90e460229c1a32a43909809b0658151108b083401e246) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa68c42e8ccea0c6a6802684420ead082046cb50a33ac20918345c230eca84260daa513c32a18813609430eca86402d8c1a43b2a1881365063c04c0a0a50891884c01e0c8) h2k4Z)
 (h2k4U 0xc622c48a60a4eca2c86e808464210cae826407e6c442b3a09182653090eca86420836c0c32ba0990253a510eca864209be90acba3099027a1a10cae826407a464432ba09901eb1890eca8642092a60c3b2a1188259930f0ac846209e62c68150422890c41a01e167) (h2k4N h2k4Z
 (h2k4U 0x28203229b13a30912098992843b229810beaa250eca86240ef06143b2a19083be9310eac86240e2a495092444508b02a22503801e089) h2k4Z))
 (h2k4U 0xac8eac08ca608c50e8ea2462264130ae8642079d28433a298901e5424cb08e624079cd04bb2a19081e52490ce8a640277c583c32a18109ae144f0ca8602458650cc2a318901c912530c8a60246f448cbb2a18109df0e0eb0c86420724323b42a18811bd0c32d08a64026b82a4b42298811618a328cae642062e1a4323a989018b8650a8ec62045e818e0342450a12306401e227) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b181b232a018a2a0912990833c2a19083ad482d0ae86204eb310cb2a391883ac228ed28a6402eac582cb4210983a4144cf3086024ea418e0542430c0a50640c82901e0c9) h2k4Z)
 (h2k4U 0xe0c8ca6a088cc424a864a4226108ad26024c7f8843b2a190831f6090eca84620bca9243ab208192e4a452ec8a2460b18893c2b21018ad79454448510b02a41283801e0c8) (h2k4N h2k4Z
 (h2k4U 0x332a3221191aa1a89188803cb22989040b13180d0522450c2290891823801e02a) h2k4Z)))
 (h2k4U 0x106cc6aa4c684c8668a2ee8a24022010ae8c46205030a42b239009918c232eac86420502944b2ba0109918a430ec8a4260526614bb228190947982f0a8c64204f04c3caa3091810c924f2a8c42063c048cac32118813c0c90b2c842604323142cb209018f00c32a8ce642037e1c422bb11880df8690eca842604921943b2a19008d10638154124308a801e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x842c864ac62aac8864a6c240218854124310b01a01a01e008) h2k4Z)
 (h2k4U 0xc4a804aa84c086ec6862624212eac82640b1f80cbaa319082c72230cae84602b06683cb2290982ba1252eca80264b18383c4b219082c30d10ec8a4026af228cba4291882bd869424850c310a22445081e108) (h2k4N h2k4Z
 (h2k4U 0x2a293320a2989b900991908043b2a09183f81250eca84620f3048c2bb218903f80b10aec82460f3028c32ba11883f80690cae86240f3018e214248514310a22447001e0c9) h2k4Z))
 (h2k4U 0x3812b32a19a3a9212b3989a1088032cc21908245700a90f2642090d883ca329900a40e04f28ca64208fb80a2c3c990823c5212eca8642088340c3b2a09902094250eca8642062908b2c3c918823c3210eca84620882c0cbb2a18902092252eca8462062888bcb2a11882461430eca864207284c4bb2a11881ca1290eca864025ca48c9112288941843801e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x329b21180ba29b201089aa1043ab211883cb290b0ce86240f38a0f013042291228611484c01e049) h2k4Z)
 (h2k4U 0xeac660c880caa4c864842642210eac86402d20c0c233a9900b3ba2308ad22406d0a7043b2a19082c4184f0ac86240b1251342ba188130a9430eca86402d1a3842b3a19082e30c50ae8c4620c162a3ac2319082c38a50a8ec6240af819422bb188130a0638150920c50a42484c01e188) (h2k4N h2k4Z
 (h2k4U 0x333128a2182a1899010862140c8914310a1248701242881e00b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLLRR : E19B.Tree :=
  h2k4N h2k4TLLRRL (h2k4U 0x40ba2883a9b222bb11bb1a89321a12900843a32899002f4910e8ca62400bd2243a32990802f4850e8ca64200b320c3b2a1908031380ce90a42060bec433a42890182fb08ce90a20460bec133a42908182d3032ce8a64200c2a842a3b188102ea910a8ec26040baa242a3b081902ea850a8ec42060b0a0baa341881029230ea8d026040a48a3aa340819029224d2ea864200c2702c233988102e990b08ce26040ba622c233881902e984b08ce42060b060aba431881029150ae90c26040a4522ba430819029144ca90e420609c3432a4389018270c8ca90e204609c312b23c10818270b0ac8f0240609c2a2b23c08118270a5905201881e3e4) h2k4TLLRRR

set_option maxRecDepth 100000 in
private def h2k4TLLR : E19B.Tree :=
  h2k4N h2k4TLLRL (h2k4U 0x303c19a9023b03b28a11a3a31a9c2889084c2ba190801dca0ed0a86420075213b42a190081d48330ea86420077183b2c2190801d444ecb08640207510bb2a41890016c24eca90620405b08b2a43990801cb80cb08e6420072d032c3a019081c32130ca86240052c14c32a1881014b0290b2c026406ea84abb2189001b2852aec8620406ca0a44ab009901ba612ace8624006c914ab3a188101b2432ca8e642006a8c4a3b29890011a2528eca620404688c22cb081901a1a0cf0a84620066622cc321890013184b30c8620404c60c24ab081901a160ceb084620066522cb421890013144b2d08620404c50b4aa39188019128d2a8e62400624934aa39881018922ed08a46200602a324ab98900108a4c92ae620404228bb2429188018068c8b2e624004219322cb9881010863825103401e4e4) h2k4TLLRR

set_option maxRecDepth 100000 in
private def h2k4TLL : E19B.Tree :=
  h2k4N h2k4TLLL (h2k4U 0x10c6806b0922a846ece290c402c46a68e42130a8e6420027304c2ba1908009ca0ed0a84260025213b42a108180948330ea86420027183b2c21098009444ecb08420602510bb2a41098009424eca90420602508b2a439908008b80cb08e6420022d032c3a1908008b2130ca84260020c14c32a108180830290cb2206401eb02434a8819007aa12cea8462001ca24b3aa0918006a852cea8240601aa0a44b28819007a612cae8462001c924b2ba0918006a452cae8240601a90cb2a391880072292ca8e246001a894b2a38901806a2308cb2026401e704234a80990079a0d2ea8642001c6434baa1098006984d2ea8420601a60c24b28099007960d2ae8642001c5434aba1098006944d2ae8420601a50b4aa39908007130d2a8e426001a4934aa390818069230eca86420018383c32a19080058d10eca846200163243b2a19080050c50eca8640201430bc32299080058b10ec8a46200162a43b2299080050a50ec8a640201428bc23299080058710e8ca46200161a43a3299080050650e8ca640201418e114201e663) h2k4TLLR

set_option maxRecDepth 100000 in
private def h2k4TLRLLL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x884a8a4a6604220486212f08c620505418e054848914302b0230641482901e02b) h2k4Z)
 (h2k4U 0x48ca8a6caeea4ec4648222610ceb24260d0ec843b2a1900ad5b04f0c8a4620c7cc0c3b228811b492830ea8c0264b1a893cb2a10982d7944f0ca82406c7450bcb2280992e51258251121422941883801e108) h2k4Z)
 (h2k4U 0xc28a68ceac8ac420c6a684062240b0ce82406837093c2b211881f9c22f0ca86024920c0aa43b190824e0e0eb0c846208ce322b3c2180921e0c2d0ea84260930293b42a18812380a30eac8640288c18e41602908a1444c01e127) (h2k4N h2k4Z
 (h2k4U 0x3aa83288133a21921a099083cb2a19083aed02eb08c6420e9308cbc2299083aea8330a8c4620e9288c4bb211883a4942af2c86420e9230cb24298903d40650eca86420efe18e0524448c2250611302a01e109) h2k4Z))
 (h2k4U 0x4c06ea2c8eaa086468eace4c826420e92b0240653ba03a2cc090194ee4130a8c2604511824c2a30901941e048f2b0420653b6023acc108194ed4112a8c62045114444aa31081941d050ec8a6240437243c322899010dc890ec8a42604352143a32989010dc50f08ca26404371243a32909810d444f0ac842604bca23c2b21188107284f0ca842604bc923c32a11881072450eac824604bc6443ab219081071850eca824604bc5443b2a190810714508b028c1283801e2c6) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x38229980b221329b29a109084bb229908383e110e92c4206e0818d0520c48c0a88891303401e049) h2k4Z)
 (h2k4U 0x3039b2aa3021ab2398a19091083b42a0190acb482b12c82064b34984bab21018abea22ecb284206b32683cb2a10982ba924cf28a4026a1028cb24291882cc069815090c310a21423101e0e8) (h2k4N h2k4Z
 (h2k4U 0xc040c6c0a8a6a6248864210f28a4620fe6a0bc4aa19083f9983845092130492130340a81881e04a) h2k4Z)))
 (h2k4U 0xc0a0ea688c4a40ae66ca8e4246822130a8e640237130432ba11880dbc48cb0e8640236cc8244b298810daa610e8ca426028e9143a2b18900a222508d2a264035468343aa10098d4182d28ae64202d04a34a2b98090a4122f28ca640235e382b3c218900a30c4acf08620424e30bac2310980a08a4eb08c420624828aba4311880af868ac90e6240250192ba43188109f06380d050c2885401e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x604aec82c8ae64e6c424a82600e8d304602da59044aa31900b586048ed306402da5504c2a31180b58504f0c8a4260d8f2143a3299082f0450f08ca4620bc1123c2329098296c450eca84620b62913c32a19082d894508b02a2230641283801e148) h2k4Z)
 (h2k4U 0x8a84486ea86a2cca6e4c262400210ec8a462098a8a423b298811f1222ecb0862409bc5133ac218092529430e8ac64209e44c3c22b1098216124f08ac620485248b2bc2118826f0c8caf0862409143132bc2188122e0c308eca64208582a3a42b10982670a508eca604280828e0542491183809401e1a7) (h2k4N h2k4Z
 (h2k4U 0xc8a2a668c2846c46482a20108af20246faf883c2b21810bb9508f08ca6420e170a43ab2109838c4250eca86420edc6249110b02a1248511303801e0a9) h2k4Z))
 (h2k4U 0x2a1a32a32b892b1a13b1989108043b2a19081ede030e8ca46027b510c3b2a11881eaa890eca864207a2a0c3a2b10189ec2230ec8a46206806243b2a18811851830e8ca46206cc5243ab21081962942f0a8c420670048d1121428c12503801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x293232a192b12a0990a09803cab21900b98604f0a8c6240ebf0943b2a19083aa2850eca86240ebc9449110b028a188511303801e089) h2k4Z)
 (h2k4U 0xc04e68a0aa82cec8ae26842461308ca0462c758222cbb0901b19581308ca0462b09443c32299082b1c910ec8a4620af52243a3290983214450eac82460c808a43b2a19082e699108b02a1250521243801e108) (h2k4N h2k4Z
 (h2k4U 0x3b22b1838a92a1198a10843b2a189040d8e10aec86402ffa32423b298093ff0638248311430c0a84941904a01e06a) h2k4Z))))
 (h2k4U 0x301aa033a99a32a82190a43c0b2891084c2a389180794c130ae824601e5284c3aa1810874460cf0a80624133123b42a090184cc42cf08a06241330a3b422890184cc22cb08e42601e4d032c3a1098079320cf0a806421d0984c3aa180904ca5130ca8420613290cc3a2980904ca3130c8a420613288bb42a108187416112ca806421325244baa091804c94512c8a06421324a44ba2891804c92530ca824061d0383b4aa181084c8d0cf2a84260132313b4a2981084c8b0cf28a4260132294b42a181083c070f0ca806420f01a34c2a109803c0650eca842060f018e05442886081e385) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa4e8a8c086aa6e26cc226448108eb24620d638843b2a19083586048b0f26420d5b4843b2a11883034250eca84620b1708c3b2a19082ad224f0ca86420c944c3c32a118832492922450c0a90921843801e108) h2k4Z)
 (h2k4U 0x8eac406ecc48a66aa8c4e2642201290ca624098fc0423ac8118a63620f2ca826407e980cc2b2188125bd052eca862406e740c3a32989025c4250ec8a624070508bc32a180925bb090eac864206e6c0cbb22990825c2292e8ca642070488cc32a189025d184f0ca8624070a60bc2b2190825d14930ac8642070a50c8914290911303801e1e7) (h2k4N h2k4Z
 (h2k4U 0xe8c686ac4a86c2a64080422130ac86402f90543b42291883cc0a50b28c4602f4a28c3ab211883df0690ce8a4620e8019609414c10c320a42426201e0a9) h2k4Z))
 (h2k4U 0xa0808c606ac884aecae6c2644220af308642066f8843b22909817ec24ead28420666c90c22b3898116822308cae642066a704b2c201189969a0d28ae642062e4c32c4a11881808c4ad0e8420666830aa4bb11881778a48b0ec420663828d0322450c12901a01e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32a010ab1a329b28919a10803a432899039670112c8a4260e2180c9112424a2250611223801e049) h2k4Z)
 (h2k4U 0x3012821b22bb18a31a8a2909904bb2299082f32830eca86024a5c90bc32a19082ec14940c85143048a1903801e068) (h2k4N h2k4Z
 (h2k4U 0xe6c2a06c8a66a848244212ec8a4260ffa49433aa11883fe8c98450321428c2282911901c01e04a) h2k4Z)))
 (h2k4U 0xe6ca80a8c6484eac8664e6ea422200af08c6240493c044a328811921609128ca426032980a3acc01189245412ec8a246032b40c3ab21908123448f0ca8642033910b42bc89019223210ea8c6204474c13c32298900ab3030ec8a426048ea14bb2a18090cf2832ec8a64204768a4baa318900aea22f0ac84260476513cab218810ad142f0a8c62404824c3caa318810c992324424941883801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8ac60caa08c6a4ec6464242280e8b120426de7883c32a19083476030ec8a6402c7308c3ab218903762512eac86042bca90cbaa31881311222f2c8a6024d2460bcab2189031d1434249111304a21303801e108) h2k4Z)
 (h2k4U 0xc268aca048a8ceca4846246210eca86240a6b4143b2a1188299a490ec8a6420a628c3c32a1188291948f0ca86420a5e513c322990828c92520c510a302a11903801e0c8) (h2k4N h2k4Z
 (h2k4U 0xa26c488ca604c86082a446210eca84026f8b0a2c33a0901bce4250cae86420fcc197013028492230621504881e069) h2k4Z))
 (h2k4U 0x131aa38309289b2239ba90229900bb2a499082179c0ecb28642085e6834c2a1908202984d0ea8420685c60c3b2a190095e1430ec8a640257848cb3aa190095e0c32ce8a640257828e0342490c42881901e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29320b2931a922982198108842a3b19083c6e050a8ec6420f1980a42cb19083c4942eb0d26420f1228d2122450c22c08c1901901e089) h2k4Z)
 (h2k4U 0x3132a1a32a993b18a98a0910023c34818933ad20f0c8a6420bf308c3ab211882ffa48f0ac84620bae523c2a3190830392981489143028c1843801e0a8) (h2k4N h2k4Z
 (h2k4U 0x320a2b32822981911908a043ab218904123039058108a848a1484c0c21901e02a) h2k4Z)))))
 (h2k4U 0x2b211ab39022bb303a18c1239a8989042a3b190803b603308ea64200eb2842ba3189003a48308cae62400e70942b239890039422c90ae62400ead04bab2190803a3032c8ea64200e6924b2ba1908039242ec8b006240e2704a34280990389a10eca864200e06443b2a1908037982ed0a826040dc584bac21890035944d290a62040c850cb2a41098036924d28ae62040d848cc32288190370e0ead0846200da32424ba98090360c2cae9064200d62a3a4ac18090320a2ca90e46200d41a4a2bc10980350650a8ec64200d218d09142848c01e345) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xacaa64c8628446282010ea8c462105e88d03214490c304a2250641283801e02b) h2k4Z)
 (h2k4U 0x3b13209ab29a9922bb0219089032c3a19082f72490eca86420d488932c3a190834d191a054108b024a0c41c01e068) h2k4Z)
 (h2k4U 0x2820b9b1b32a13a9a930a10921804bb22909825960890f2c6204963504bb2290982395112ec8a406277f4243b2289181dc488f0a8c246093b20c3a3290981abc510e8ca246057f123c22b09181acc42f0ac864209568a43b2a190821a150f0ac846207e85243ab211882499310eac8642079a4a424c0a90911843801e1c7) (h2k4N h2k4Z
 (h2k4U 0xc0aaea6c882682c2842644010eca86420ef14143b2a11883dc2290eca86420f26513c32299083ab130f0c8a4620e5a4949112422c0a84941883801e0a9) h2k4Z))
 (h2k4U 0x1b3a30229a821b23ba0910891a84c2a39908165cc0cb0e86420594c842bcb1180964a430ead2260459088ac4bb1908164984f0cb26240590493ac4b09181558c4af30c420655630e0540a90520a81c01e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30282029329a930a119908a043b2a189038e6092e8ac6402e2a8a50510c30c0a84941883801e049) h2k4Z)
 (h2k4U 0xa6ca40a2860ac8e68c84624210eca86420b9f80cb2a38118ae41c10ace84062b9068433aa11882b51830c8ae4620b664a4a33a99082d98d1414890c310a12481881e0c8) (h2k4N h2k4Z
 (h2k4U 0x29b23132132908a191a0043b2299083fcc2324448c0a8894224611303801e02a) h2k4Z)))
 (h2k4U 0x302a1a2b93b1c128a29c3b121098804a3ab189010cf00f2ca8642042b80a43b4809190152130a8c62042fb414bb2298900965030ec8a62403ed0943b2298900ef422d0b2e2046420d03c2b218091033090eca864202d6c0cbab219081062432ec8a6420378624bb2298900cf1830eac864202f4544bb2a18900b29452eac8620424c50c3aa311880d39292ea8c4260294494bb22981089d92324448a12303801e266) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x302a38a29b2a319192990a1080343ca8109b6f3410eca86420cfac24bb2a190836c2490eca86420d2460cbb2a19082fa9490eca86402b1a50cbb22990833c9312ea8c4620cc44a43aa31810aac12380d0522450a42243801e128) h2k4Z)
 (h2k4U 0x2b99331ba8b92b222b121a0819084c32a1900a7d42530ca864209f308bca328190a7d290f28ca26409f2a0cbb229810a7d1492ec8a62409f250e4160320310a81c01e0c7) (h2k4N h2k4Z
 (h2k4U 0x28a2821b39b2a131018918a032c3a19083e8a50cb0e86420fbc6268150422c0924310b01a01e049) h2k4Z))
 (h2k4U 0x6cae8ac4e6a48c0ac88644026220ad0e862408048a32bc20990201130a90ec64027f4383c32a09181f28c50eca864207d830b42ba10981c18a8d0ae8462061629433aa09181c18710cea864206161964160422c12905201e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3129a30219b1322188910a832cba19083bb70112ca82460edd80bb2c49081bbab210eac80246ed688bcab2190839f130f2ac84620ea04a48914424a4248611423801e0c9) h2k4Z)
 (h2k4U 0xca8aca6c8ecea2846284462010ec8a6402cbd08cbb2a1180b27248f2c8a4620bd4613c32a19082f11458148914302a41283801e088) (h2k4N h2k4Z
 (h2k4U 0x322bab20091a0190a9930843b2a190840c8a59058108b04a2230540c21a01e02a) h2k4Z))))
 (h2k4U 0xe48acace260c248ea62c8ace86406420e8d0a620422d243a342898108b488e8d0a206422d213a34a90818894832c90a620422cc44b242898108b3092c90a206422cc14324a9081889302d2e8a642022e68432ba099008a9910cae8624022a62432ba190808a9850cae8642022260cab3a09900851312ace862402144a4ab3a19080851250cae826402142c432ba18900850a90cae8642021429621502c01881e265) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3010aaa39aa13132b19a109880422bc8091b62620f2ca84062c49823c2b21018b45508f08ca6420a8d0a3c23290983334250eca86420d869443b2a1908340a490eca86420af48a43b2a190834898924442c0a84511303801e128) h2k4Z)
 (h2k4U 0xa06c48e906ea82c8a24c6224640108d2e26049d59044aa301189df61112a8c24609798222cbb1881274d8112a8c0462965443c2a310981d6490f0a8c24607632243b2290981e4c82f08ac42606e7143c23289181c74490e8ca426096f10c3b2a19081e6a510eca864209269243ab21188272a310eac8642095664424c0a84511283801e1e7) (h2k4N h2k4Z
 (h2k4U 0x22212aa11bab30a0819181083cab218903ce94512ac84206eec50cb42299083e78b12b08c2406f3a28c2ba309183b60652a8ec4206e8018e034848514310b02286201e0c9) h2k4Z))
 (h2k4U 0xeac4880acc086a8c2a68a2646240a8d124602737883c32290189cd608f0c8a4062733423c32291881cc4290eca8642064c943c32a19081812490eca864206748c3c32a19081572290eca8642072e6243b2a19081cb150f0ca8642072a5249110b02a11243801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa060c60ac868ac4482286420ed08a6240e7320c32a3980938fc230d28a6402e70582cbb2109839a144af3086042e6e18e0542450c0a30640c82901e0a9) h2k4Z)
 (h2k4U 0xc0a848a86caaccea28622464010ea8c4620c494143aa31098311c250ea8c6420b4708c3ab211883072490eca86420c1a643c2b2190830f94522450c0a848c1283801e0c8) (h2k4N h2k4Z
 (h2k4U 0x3012a02a9a1b1a09188a103cb2a1900c0b604f0ca8624102b114c32a1810c08225424830c302a4248611503801e06a) h2k4Z)))
 (h2k4U 0x4ea248ac6eeca80e8aa8664c0624212ea8c64024dec8433aa18901243110cea82640490c23b42a10981263052ae8c64204faa8433aa09900df2910cea8624037ca23c32a1908139a830eca846202e88c43b2a19080ba2290eca8642047c8943b2a11881011310eca864204044a43b2a190812b9250eca846204ce2c43b2a19081338a90eca846205041c43b2a190814106990581089423101e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x282812420bb1b2b243a09919083b2a4990837d1c10ace82640dee6843b2a18903571830cea86420dee58432ba09183571430eca82460d204943b2a11882e81230eac84260dee3842bb211883570c30aec86240d202c42bb209182e80a30cae84620d201a432ba18902e806380d0921450c42889101e1a8) h2k4Z)
 (h2k4U 0x28302022b1930ab29a1218990843b2a19082ace030ac8e0642aa0704b2ba0190aa81a10eca86420a4e6443b2a19082829834148914308a12301881e0a8) (h2k4N h2k4Z
 (h2k4U 0x84eca2aa480c86a028466420caf082064fd50a3b42a19083f08c4cf0a86402fcc30e815031092224621222c01e069) h2k4Z))
 (h2k4U 0xa4c08eac840a4c26f0e862686240b30e864208bd8842bb209181ef4252eac842067bc88c32a3990822d1c10ace8462088e6842bb21900a2b1610eac82640892514bb2a11881bd1292eac86420652494bab2118822b0e12aec8620489230c33aa19009bd0b10aec8460265228c2b4a190819b064ecb28460266c18d0322450c42849201e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0408ec2aa8a2624866c240f0ca84620f3c624bb2a11883cd18312c8a6420e7648e0341491122848a1503801e069) h2k4Z)
 (h2k4U 0xa208c06ec6ec46c48648242a10cb2e0246cd8d03b2c48901b3e3210eca86420c4cc14bab218902ffa452eac86402b5e90c3aa3188131d222f2ca86240cc4513caa3189033c9318250314424a41883801e108) (h2k4N h2k4Z
 (h2k4U 0x130a31aab1229921a0908433aa0811c12429c04c0a22448c190521242881e02a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLRLLR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x282839b231a0912299083b2ca19084171a10ec8a640305660e03424850c304a4228540c81881e04b) h2k4Z)
 (h2k4U 0x2a301a330ba93aa322899109803a4329900b4ef0130ca86204cad41432bc980934d3210eca86420becc0cbb2a1081af7a22f0ca82604be250c3b2a1900adf930f0c8a6420c88493c3228901aa092320c510a290911883801e128) h2k4Z)
 (h2k4U 0x28a1332a319139a8328a1980920842bb209019db424ed0a846205d508c33aa190822aa82f0ca8602495048c3ab218902350c4ceb08602487430bc2b21890242064ecb0862048ae18e41603048c1502a01e107) (h2k4N h2k4Z
 (h2k4U 0x6cecca8a48ac284822646010eca86402f6b08cbab219083db244f28ca6420f5a4a50524448c0a888c1503801e069) h2k4Z))
 (h2k4U 0xea428ce2a62d0a48e6ca48ec06842130a8c26404fb144c2a3189013ec4930a8c64204fb113c22b099013ea90f08ac62404faa23c22b190813ea850eca8642053c2c43b2a118814f0a90eca8426053c294bab2190814f0712eac8462053c1a4bab2109814f06588580d01223081e186) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x48c2a0c0828ae62a6864420b0f286024e27882c33a1908382c232f0c86420e0c8a34c2a1810b86122f12a86240e2428d0524448c4284909881c01e0a9) h2k4Z)
 (h2k4U 0x2818232a1b2a3929b912099088433aa11882d86030eca84260b5d10cb3a289182d72232cea86240b4a5844b2a11882c41490ec8a2640b4a383b4a299082c40b10eca84260ae41943b2a19082b5063444850a304a22506081e128) (h2k4N h2k4Z
 (h2k4U 0xa4a6ac2c846268842640140c450a304a0a30641483801e00a) h2k4Z)))
 (h2k4U 0x108c6a8a048c80c62ea68eca624240b12e862043c78843b2291880c5428d30a864203c498432ba10818f0a430ce8a624031889433a290098c2a230ca8e64203bc704ab3a19008ed1a0d12a862403a661433aa09900e8960f0ac8402639850b43aa10188bb124f2c8a42062b048c3b2a10188ee0e0ed2a846203aa323b4a299080a38a8ed08a604235029433aa19008ad8710cea846022be1a43b2a18810920634448311308a401e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3a9aa18b13a32031aa812188903ab421188344310ecb086420d44c14b2c21180b712610ace82460aac943b2c2109832ca490eac86420ce090c3b2a190836f225a0541089824a0c42c01e0e8) h2k4Z)
 (h2k4U 0x4022993b0a9baba918a1310a18804233c9810a7b62112ac864209ab81243b49900a7b52130ca862409ab423c2329908247c84f08ca642089720c3b229890247c490ec8a624089710c3b2a09901fa4310eca8624080d0a3c2b219082034250eca864207c908c3ab2109826ea24f0ca846209ba4a302a2250641443801e1c7) (h2k4N h2k4Z
 (h2k4U 0xc6a88ac66ac4c8424286200e8b120246fb7883cb2a1018bbd608f0c8a4620e5f0a3c32290983dc4250eca86420f8e9443b2a19083b72490eca86420ea88a49110b02a1188511303801e0e9) h2k4Z))
 (h2k4U 0x8a6ec04caec864a486ca82462201290ca62407cdc0423ac98901f2e20f2ca864207c980cbb2a190098fd050eca860426410943ab2181098fb092eac864026408a43b2a18109921852eac864026485248914290911223801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29b31a8282232ab20910990844aa399083b5cc0ad0e84620ed6c83b42a10983a7864b28f00426e7818e0540c30a0a50611482a01e089) h2k4Z)
 (h2k4U 0x28302023b2b2b8a9b11218990843b2a1908329e030ace86420a6f10cb2a3990829ba232ca8e6402c967042b3a1900b259a10eca84260b7861433aa18902869832eb086420ac250c32a499082b7922ead286420ade30b2ba419082b08a34448909308a42441c01e168) (h2k4N h2k4Z
 (h2k4U 0x4ca4ca2602a80622868441a054108b0492230641283101e00a) h2k4Z))))
 (h2k4U 0x282139b4a40a8a3c1b0a1232929990802a43b1908085f00f2ca8642020b80cbb2a1908082d02cb30e06421e0e032c4b9810878340cb0f264021e0c843a3281908573110ec8a604215cc243b2a19008573050eca8642015ec0c3b2289900702890eca824601c0a143b2a09900592830e8ca62401c09443ab210980702450eac8624016490c3a2b19080702310ea8c46201c08a43aa31908059222f0c8a26401c0623c32a0918070184f0ca8264016460bc2329890070150f0ac842601c0513c2b21890059142f08ac64201c04c3c2a31188070128f0a8c642016448c91124243801e385) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa48c2a6cca8ec024a806844620d0ea82640d3f08bc2b21900b56948f0ac86042d5051433aa188135f063c04c094228609302901e088) h2k4Z)
 (h2k4U 0x29b22bb211820b1a928b90899202a4349009a6be20f2ca860248ad823c32a180926960490cb240269ad483c32a1810a6ad08f0ac8642075b0a3c2b210981d9c24f0ac86240870a23c2b219082362850eac864208a49243b2a190825ba30f0ac8624063e8a3c2b219081932250eac862407a64a48314302641443801e1c7) (h2k4N h2k4Z
 (h2k4U 0xea4c688c8c266a224a6840112ca84260f9b823c32289183854890ea8c4260e8520bc232891838a4490e8ac4260e9910c24c0a9091184541283801e0a9) h2k4Z))
 (h2k4U 0xa03293a3281a21b3b1a9a909084bc2298091b24610eca846026bd124c32291881b5b052d08a46026d45844ab2190819d94530ac862045f850c4aa3118816892530a8c62045f648cbb2289901b28e12d0a826046c430bac2319009ae0b12d08a24066a828ca32b891817b8652e8ac460255018e0344484942286201e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8cc6a8c42c84a66a44822010eca86420e6308e0524448c0a88941243801e029) h2k4Z)
 (h2k4U 0xc04a0c08682caa6cc4268464210ea8c4260c06493caa310982e9122f2ca86420c04383a43291883000c2eb28c0642a0c28c2a4b1810a8306380c850a2448c1885401e0c8) (h2k4N h2k4Z
 (h2k4U 0xacac468a46a486020422812cb08620501850bab2418904060a58251130422c8290911881c01e04a) h2k4Z)))
 (h2k4U 0xe08a206acca086e68c84c4ea462420e8cb264204dd8843b2a1908135e030eca864024a92243b2a18091054830ea8c64023df0a43aa318090b9c232eac860424a8914bab218811052432e8ac60423de894ba2b18810b9a2312ca8602444c60bcab21881113142f2ca864204d24c43b2a18810d912341450c22903801e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4ea2e8a46a6c488cc26820a241128ca0624d4a3244a3280993528c5308ac0624d4a2a4c22b00993528a59052120b808c1501881e088) h2k4Z)
 (h2k4U 0xa4c08ac2c0688a2e6a826642410ea8c2604a9508cb2ba01892a39a112c8a6420a3c4c43ab210982a58e0b12c84620a22322cc321009a950c2cf0a82064a0428cb24299082a18634248514302a42285101e108) (h2k4N h2k4Z
 (h2k4U 0x66acc8a848ace4284a2246010eca86042fc090c3b2a1810bbda22f0c8a6240fd24c60940c8514304a41883801e069) h2k4Z))
 (h2k4U 0xa886aeac8e68462a42ec2644200e8cb240628918843b2299081e24310eca8206488e90cbb2289901dd2290ec8a04267a288c3b2a1188221988f0ac8642088a543c32299081999310eca8462081a4a50321448c12903801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0880c64aceac6a642422680cb3086420f31c032c3c99083cb3210eca86420f26c0cbab209903c4228f2ca86240f104c49112422a1250621443801e0a9) h2k4Z)
 (h2k4U 0x28201009b2aba93329118a09a043ab20901b324430eca84602bee6243b2a01892f61492eac82046a5c50c3aa30109b11123444850a304a0a503801e0a8) (h2k4N h2k4Z
 (h2k4U 0x28b3b2102a21901a89a0903c32a190840c249a054108b048c1904a0c21901e02a) h2k4Z)))))
 (h2k4U 0x2182b982b202923b3b192a313a1908884ba2c1908060cc12e90a6420183283a432981083dc8308cea4260181114233a989003d44308cae4260181094232b989003d422c8eb06240182d0323c29890060b21308ca64020f6c0cb23a91880602492c8ea64200f490cb22b91880602292c8ae64200f488bb2a4819085f9c0ecb28064217e684c32a189005f190d30a864200f060c3a4a909805d144d290a64020d850c3a2c909805d124d28b064020d848b23ca918805d0c8e930a60420d830b23ac918805d0a8e92b060420d828e11422841c01e345) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc06ca8a42248686401214510a302a22448c190521243801e00c) h2k4Z)
 (h2k4U 0x84ace66cca2846a4824a8620112ca86402aa3814c2b21900aa8d04f0c8a4260a2d2143a32909828b444f0ca86420aa88943ab219082aa12508b02a2250641483801e0c8) h2k4Z)
 (h2k4U 0x229b213ab132a3b29ba09909800843a2b18811f123108eac26047c48a3b2c20981252948ecb0802648b85143a328189214928f08ac40628084943a2b1009a16922ead08620494a343ab42081922e0c508eca60248522c3a42b0118a020a508eac042685a28e0544489183809081e187) (h2k4N h2k4Z
 (h2k4U 0x2821b322a28a0a9890919900423b48109be1e20f2ca86420f854143b2a19083de424f0c8a6420ead08c3b2a19083d5228f0ca86420f7e5149112302a1250621303801e0c9) h2k4Z))
 (h2k4U 0xa02ce868c84ca6ac68aac464220130a8c20645db8123cc301891755808f12c60245d5504baa30099162d112e8ac206458b4243b22918816f488f0c8a42605a52143a32990816f450f08ca24605a51143ab2190816f9890eca846205be54422c0a90921243801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc2aca048ac486c8642486210eca86240e4b4143b2a1908391a290eca86420e265143b2a190838c128f0c8a6420e3c4948312430c0a84941903801e0a9) h2k4Z)
 (h2k4U 0xc040a8680c2aa6cc28286426410ec8a4620bd4a243b229900af32832ea8c6402bd888bcb2a19082f094940c850a304941903801e088) (h2k4N h2k4Z
 (h2k4U 0x8ac662c88a8a264c62418149112422c0a88941243801e00a) h2k4Z)))
 (h2k4U 0xca268e4a8ace660ca24ac864042820aed0802462e90c2b3c208118ba4290eca8642025f08c3b2a1900917a22ceb08264042e5243ab211808ed942f0ac826404224a43b2a11808ee922caf08624042e3442bb219008ed8c2eb0c862404222c433aa19008ee8a390580c42881901e186) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2ca6acc62ac4804a6480642820aed082460dc6a42bb421188338284eb0c84260dc6523ac321908338144ed0a84620dcc2933ac219083730659058108b028a1303081e0c8) h2k4Z)
 (h2k4U 0x13a81821a38aa339b21a9090844baa018928cc610e8ca4602a2108cc22b098128d22330ca82064a2e3832bc211882888c912ea80246a1028cba4299082800718251121290911424a01e0e8) (h2k4N h2k4Z
 (h2k4U 0xbb2ab311a9a1a211b1288843ab200993e5c310eca82064f990a6815030894222641243201e049) h2k4Z))
 (h2k4U 0xcae0c2a8a46cc084aa668684422112ca8620484ac8343aa190816db10d0ea86420684c12b43a19081d13030cae842608408c342ba10982121310eca8642082a343c32a190820d0c2cb0e8426083e2c68150422921881901e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa086ec4486a8acc264282a0090f2c4602ef9504c2a31180bb4d04f0c8a4260edd213c23299083a6450f08ca4620e8512422c0a9091228621303801e0a9) h2k4Z)
 (h2k4U 0x2a312a2339a98a0928989190043b2a19083346048f0b20264ccf4843b2a1908308d050ec8a6420c570943aa319083334230eac86420cca913c32a19083189850eca86420c104a43b2a190828e92524448c0a888c1503801e128) (h2k4N h2k4Z
 (h2k4U 0x382a3232a98a108a11990043b2290984104250ec8a642102908bc2b2190840f94922450c0a9091228611303801e06a) h2k4Z))))
 (h2k4U 0x23012829b8b2821b1a323c2b0990902a3b499008c1e20f08ca4062305823c23290188c0e04f08ca40623014243b2a19080bfc290eca864202b8a243b2a19080b0a850eca86420286943c32a189009c248f0ca862402809143b2a19080a7a310eca864202408a43b2a19080bf1890eca864202fa543c32a18900be14924442c09243801e1e6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x84ca68a4ce846ce626a224800c8eb22640da5883c32a1908368e030eca86402a6b08cbb2a1809362a430ec8a6240da08c4bb2298092f3222f0ca86042d5250bc32a1810ad21234248514304a21903801e108) h2k4Z)
 (h2k4U 0xa08708ec2ec48a6ca6a244264200cb0e864209e5c044a2b0990255e0330a8c246095740b2c3c8190a783210eac86042778c23c32a19009de3050eca8642077ac0c3b2a190825ea890eca8620479ca0c3a2b19081c7a290ea8c62409708943ab218811c1222f0ac8624097a513c2b218091e7142f08ac64209704a3c2a318901c7924f0ca8602470448c8512430941903801e227) (h2k4N h2k4Z
 (h2k4U 0x282302a1baabb0910b18992043b2a1180beaa290eca86240f746443ab211883bd1490eac86420ed04a505224430c302a12503801e089) h2k4Z))
 (h2k4U 0x1b11202b3a821bb210b328aa09183c2a309181cfa88f0c8a246077aa143a3298901cfa510e8ca26406dc923c22b18901b4a30f0a8c2460768623c23298901da150f08ac264075c5249111428c09243801e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca0c8aca40e886246648220cea904260e93094abc211883a4a48b2c906420e9448bb4c218903a50c2ad3086402e8818e0342450a1230641442a01e0a9) h2k4Z)
 (h2k4U 0xac6e808a086cea62ac422644808f0b20246c614843aa31098315c250ea8c6420b3708c3ab21908317a48f0ca86420c5c643c2b2190830f92922450c0a848c1443801e0c8) (h2k4N h2k4Z
 (h2k4U 0x2931a2b2b1a8a190a1080322c49900c0ce20f0ca846210290a3c32a1890406a3124442c0a8492188541243801e06a) h2k4Z)))
 (h2k4U 0x3281b8a0121bab1932292bb10a1883b4c28099146b80ed12a206451ad03b42c88191463210eac846204fcc443b2a190813f3090eca846204c4a243b2a118093ca830eac864204c49443ab2190093ca430eac864204488c43b2a11881122290eca8640246488bc32a1180931188f0ca846204f2613c2b21900931150f0ac864204f2513c2b21900912130f0ca846024484a3c32a190811912581503244483801e266) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2464eaca80468ca68c80a2642112ac84206e003444ab20901b800c930a8c4206e002c4c2a30901b800a99052121380891441881e088) h2k4Z)
 (h2k4U 0x4a8ec08cac86a68ac426264200cb0e86402addc04bab209902b5d030ec8a4620adb2243a2b18812b1b05308ac2640ad28944ab20901ab414311430a0a48641283801e0c8) (h2k4N h2k4Z
 (h2k4U 0xa884c8a6a2c4c62204660420f0ac86240fe0513cab21900be41432b08c6240fe02942ca31900be40a30ace84620fda1a42a3b19083c68650a8ec6402f1818e054848914308b02306401e0e9) h2k4Z))
 (h2k4U 0x2928201a329b0b2a389b18a109043b2a1900a3d4312eca846208eea14baa311881eda24f0ca864028e6643c32a098123798312ac8620489450cc22b190821113130a8c24067f048e0341488c22503801e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b381b221a9a30aa1909108032cba09183d2f0112ca82460ee380b3ac48118bd0b212eac82460f0e8943ab21009b9fa22f2ac82640f0c4a48911430a4248611423801e0c9) h2k4Z)
 (h2k4U 0xe2aa0c4e84c2a86ac48062642112ac82064d18c843b2a19082ce304f0ca84620c6ac0bc2b21098345a290eca82460d124c43b2a09183440a99058108a90520c21901e0c8) (h2k4N h2k4Z
 (h2k4U 0xc464acc84ea80a262286418858114340a2124310b01a01e00a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLRLL : E19B.Tree :=
  h2k4N h2k4TLRLLL (h2k4U 0xa0c868ec3306504ae6c282a8ae64e84200cb0e864200a7c02a3b49908029620f2ca86402099813cb2a19080266028aed264200a5484bb2a19008265052eca8642009940c3aa31098028c250ea8c42060a308bb4ac0819027b80ecb30026409ed032c3c990801fb210eac80642070c443b2a181081c3090eca86402054c143b2a19080153030eca84620096a243b2a11880232850eca8460208ca0c3ab21908025a510eac8642008c9143ab219008232430eac864200728c43b2a118801ca290eca864200568943b2a1900815a22f0ca84620096623c32a1188023184f0ca8460208c60bc2b21908025950f0ac8642008c513c2b21900823142f0ac864200724c3c32a118801c928f0ca86420056493c32a1900815923244483801e484) h2k4TLRLLR

set_option maxRecDepth 100000 in
private def h2k4TLRLRL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1b2302aa190892190834a429180c16142c92b06421058295092444508b04a0a508a1303201e04b) h2k4Z)
 (h2k4U 0xc64e4a6cae68e882c2a82640108cf20264d2f883c232980934b604f0ac86042d2b423c2329908299c28f08ca6240a470943b2a1908340a850eca86420bbe8943b2a190833018924442c0a48511303801e108) h2k4Z)
 (h2k4U 0x332a3982a021a90b92b9b18a110823cab09812472610c8ea62409169143aa311881efa250c8ae2640942704b2ba18902511a10ec8a64026d660c33aa099024f960f0ac8640293c543c2b20901a08142f0a8c24067fc48c3ab21900a3d0e10aec842607fa3142bb210819bc8c30ae8c46027962a42ba310981d48a50ae8c42065c628c323a891819e0650a8ce42065fc18e03414490c308a401e247) (h2k4N h2k4Z
 (h2k4U 0xc0a0aca0842a86c8622446810f2a86420f591833ac21900b9a442eca904602e6908cb2a411883d7224d2b086420f5c512a4c39908380865128ec6402efe18e1142484c0a484c0d02a01e0e9) h2k4Z))
 (h2k4U 0x6a84cc6e2ac4ae6aeae68684028421308ca6402541214c2329908150482f2c8a064253c943cb22918094b244f2c8a462052c90cbb2a181094f1292eca8640252c494bb2a190814b122f2ca84260542193cb2a108195086388540e00c82c01e146) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8c20a26ec8a4cea86264420ed2a86420e14583c2329908383942d08ae6402e1048c32a398903860a30a8ce6240e1218e0344449093048c1883401e0a9) h2k4Z)
 (h2k4U 0x2b381b22821932b312990908a03c2b218902d56050eac86420b069243b2299082cda24f0ca84620b46623c23299082d393120c510a302a41443801e0a8) (h2k4N h2k4Z
 (h2k4U 0x8aec840eac6ca6864242180d0921450c4248608b01901e00a) h2k4Z)))
 (h2k4U 0xc0a0ac904c06aae86846e4e2486220ce92a624038aa843b2298090a4282cf28a624038a9843a3298090a42432ca8e46203468a432a390818e0a22ec92a620438a683c32298108a4184ed28a620438a583c23298108a4144d2a8e46023464a342a390980e0924cb08e4260236292b423908188d8a2ca90e4260236192b243908188d863815030c3103201e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1ba2b410a31b3ab919218a880243b49900b6e52130ca86420db14143a32918834e4850e8ca4620b6320c3b22990834e4450ec8a6420b6310bc32a0990328c30f0ac86240ca30a3c2b219082aa422c0a9092224621503801e128) h2k4Z)
 (h2k4U 0x38b828329a33a1929b211928a0843b2a099023bc450ec8a26408ef094bb2a189023ba452ec8a62408ee893cb2a190827a984f2ca864029ee60c3b2a19082379450eca864028fe50c3b2299082379250ec8a64028fe48e0342490c42883801e147) (h2k4N h2k4Z
 (h2k4U 0x309982a320a93219020a918843b2a09183b7b10aed086240f86c0c3b2a09183eda290eca86420fb22a64160422a1148490c21c01e089) h2k4Z))
 (h2k4U 0xa86c2ea8e84c46aea2864624201308ac20647c38223cc280919eb58090f2a460276d504ba2b08191b3511308ac4062585423c3228990198488f0a8c24607932143a3299081d3450f08ca46206111243b2a09181f02290eac864207026243b2a11881a51510eca8642062452422c0a90911243801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x381a29b2282a1b12a18908904c32a18903b3b02f2c8a6042e3248c4b2a18813b10e0ed08a6204eb828bc32a11883a2868f0ca86240e68196054249110a888c1845401e0c9) h2k4Z)
 (h2k4U 0x22b0b23b1aa2aa211991098803a2c49809323e210eca86420baf4143b2a18902edc250eac86420a9908bc32a11882ea98522450c0a90911283801e0a8) (h2k4N h2k4Z
 (h2k4U 0x2a2b1a1aa91a0a10019088432a498904009252ca90620503c48bac321900c0e8c380d1121460e02508a1482c01e06a) h2k4Z))))
 (h2k4U 0x4082cae6f0a8ca8e64c2e64ac8262400c92b020461ffa0322cc081187fe40f2a8c20461cf843caa30091873e08f2a8c20641d981244ab881188158090b2e2046205503c2a30099075d10f0a8c20641d74243b2a190804ec910eca8462013b2243b2a19080634850eac8642013b1443ab2118804ec490eac8642018d113c2b2099004d290f0ac86240134a23c2b21908064a84f0ca82640134943c32a189004d248f0ca864201929143b2a1890080a310eca826402028a43ab2099006d1910eac862401b46243b2a099006d1510eca862401b452422c09243801e365) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc8a4a0208a6c90e4262486240af1286024d7588433aa099030e4292cea84062b5c88cb3aa1180b5996112ea86420c764c43b2a190835c8e10d2e86240d7030c3caa09182cb0a32cea84260b0c1943b2a190829506340c8514304a42486201e148) h2k4Z)
 (h2k4U 0x1a3b1a92a31a1ab29913210088084322b9098267424ea8d0602480908ca33a918826724928b0c620480890c3b229908263990d30a862407da60bb22c1908261928f28b0602470848ca34298902618c4c930a620470830e1150488c12a01c01e147) (h2k4N h2k4Z
 (h2k4U 0xa64ca88ce84c2a82264460090ed20264f97483cb2a19083cf5050ec8a6420f530943b22990839c422f0ca86420e424949112302a1230621503801e0a9) h2k4Z))
 (h2k4U 0x28822ab39b8131b2943a19209083cc320099197c610cea8642057110c3b229098191c232eca8462069ac0cbab210981a624308b2c2406694684bb2289901a29830ec8a624056248cc32289901a00e12cea8462060230c33a2909819c8a52ce8a462056a28cbb22990818c0712ec8a246055618e0544488a42285101e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc8c8a086c442ae6a44262810eca86420e614143b2a190838c1910eac86420e5a5148312430c0a84941283801e069) h2k4Z)
 (h2k4U 0x301239aa931a28b1218a18a90022cb38109af3d810ec8a2640a512243aa31098285c830e8ac4260bc710c3b2a19082ee18509302a4248541283801e0a8) (h2k4N h2k4Z
 (h2k4U 0xa0c04a68ac668248262410eac8460300ec0c2ba31188401a228f0ca624100c292bb4a19084048638450520c28a2244521303401e08a) h2k4Z)))
 (h2k4U 0x8ea46c28ca6cae8c4a64ce8246200e92b020464aba03a44a990092be410e8ac02643db8443a2b08190f6e08912ae20464bf6043a2b081912dd110e8ac02644b7423c32298900a0490f0c8a2640281223c322909811b484f08ca64203d1143c23291880f4448f0ac84620484a43c2b21908121288f0ca8462042c943c32a190810b248f0ca86420312643c32a11880c49890eca846204bc4c43b2a190812f12908b02891443801e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca6864eaa6ec0a882c04822640f2ac82046decc843b2a09902f2310f0ca86420dd6c0bc2b2099031b230f0ac86240de68a43b2a0918319130f0ac86240d102c3c32a099037a8a99058108a84520c21901e108) h2k4Z)
 (h2k4U 0x33b02323aa810b9a99a1091884abc2091829fd20f0a8c2064a1940b42a3990829f2c130ac84602a7a50ca3c28901a9d8c38148914308889901901e0a8) (h2k4N h2k4Z
 (h2k4U 0x8a2c688e840a82c4026a6420aed086204edf092b3c209183ba422d0ea84206fca28bb2c209903f2864ceb082406fd018e4160302a1228521303401e0a9) h2k4Z))
 (h2k4U 0x12bb8a32992a1b00b2a1902091882b3c2118820aa24cb0e8462082a492a43b1810a1b8e0f0ca864208643233c2a18901f28c50eca8624080e30c32ba10981a10a90cae846205b629343aa10981a1068d0ea846205b61968150422c22506401e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x33a81a82130a32a1a110a8983a2b489183cb6210eca86420f2b80d0522450c2290911223801e049) h2k4Z)
 (h2k4U 0xe08ac8c6aa848ce24a6442260108cf20642ccf883c2b21810a99608f0ac86042c33813c2b21810b3cd08f08ca6420b4f0a3c22b1890325c24f0ac86240c84923c2b218902b9a28f0ac86420b7a8943ab2189033c18920c50c0a90511303801e148) (h2k4N h2k4Z
 (h2k4U 0x86ac268c46a8a6400824212cae8624100450cab2399084010a380d0522460e0248891303401e04a) h2k4Z)))))
 (h2k4U 0x32821023ab182ba213a931b9c309890843a4a8190856ca0ed0a8642015920c3ca28190856c60ecb08642015910c3b2a1908055c310eca8642010908b424a8981052aa130ea8426013ea14bb2a1890047282d128a260414a984c2ba109804fa452eac8624011c90cc32a10980452252eca862400f688c324a88190529a112ea8462013e623cb2a19080471830d28a206414a5844aba118804f948f2ac8642011c50c4b2a1188045128f2ca864200f648c34a299080358a8d128a62400d62943b2a19080320a30c92a64200d61a3424a98900358650eac864200c818e09413103401e385) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc0a0c8a8644862642180d0921450c1290921824c0a81901e00c) h2k4Z)
 (h2k4U 0x23a329a131a22b1b0a9081809043a329081aff242d0e8a4062d3a613ac2310982a78a4eb08c4206be028aba431900b24068ae90c6042b9c192b24398092aa8638150330430c82885401e0e8) h2k4Z)
 (h2k4U 0x9c3a9ab3212a1302a193100a18832c3a009920e4310eca8206486d0a433aa1018a4ca84d0ae8402693250bc32a0190a380a90eac806248e01a64160308889243401e0c7) (h2k4N h2k4Z
 (h2k4U 0x28223b19b2a1aa31891089002b42399083df70112ac86240eab80c3b229900bab3052eca86420f0e914bb2a18813c4242f2a8c6402f7a4a49112424a2230609503801e0c9) h2k4Z))
 (h2k4U 0xac82e408ca068e8c8aea64626420a8d1262045bb8843b229908167c230eca864205aa9443b2a190815ea310eca846205608a3c32a1188173188f0ac864205c45449112302a11243801e0e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa2ec46c88a4ec8a6464220cf2a86420e42984323a9810b81a430c8ae6402e4088b42a39810b8f8a2ce8b06204e1218e0940c5109304a41303201e0a9) h2k4Z)
 (h2k4U 0xe8c8a08806c4c28a664a42620b30e86240bbd8843b2a1900a8d4232ca8e6420bb47043ab209902eb8e10ace86204a5430c34a28118ab38a30e92a6240acc1c432ca1180a9e8634448911302a42484901e108) (h2k4N h2k4Z
 (h2k4U 0xa4c8a62c62a286642480140c850a304a0a50521303801e00a) h2k4Z)))
 (h2k4U 0x32a1a28bc322b101b2b11ba110188842b3a18900cbb110ace86240362c143b2a19080e33032ad086042456983ab421890097a50caf084260306923c32a19080ba2430eac8462044a8c43b2a19081112250ace862403be6443ab219081011830eca8642043e2c43b2a1908115071a0541089283101e1a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca20c8a086ae4ce468486264208ceb24062dc3483c32a1908368d08f0ca86420c4f0a43b2a1908372a30f0ca86420d72523c32a1810b53942f0ca86420bd44a3c32a1810ad292380c8514304a21903801e108) h2k4Z)
 (h2k4U 0x3182b22bb3298210a2108999042b239881281c232cae86240a06913c32a1180a82188d08b26402a0048ba44a99082800c4e8b1264209fc1932a4c1900a7f06384505122828a1502c01e0e8) (h2k4N h2k4Z
 (h2k4U 0x2a6ca68c868c4e8644a22008ceb22406fc54843b2a19083f05050eca84062e3b093c32a1810bb113112ca84062f344960322450c2290911823801e0a9) h2k4Z))
 (h2k4U 0xae0cac6e848ac08e6ea286442212b08e6420825503c32a10982085030eca842605c710b42ba19082092a12d08a4260820a0cb3a29098171a232d0a82640818584bb2a18901aa9432ec8a624060a48bc32289902060e10cea8624060a30c33a298901aa8a30eca864206361c42ba310981c40650eca8642059818e0524428c42486101e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x212a3b3102a21a9018898a902b3c209183ba3030eac84260ef21964160422a1228521303401e049) h2k4Z)
 (h2k4U 0xc0ac68a08a4a830ce86424620d2b080624caca842a3b1890329a312cea86240cc458342ba09812fe142f0a8c2406b1c48c3ab2109832f0e0cb0e84206b2c30bb4228109ab20a2ecb084620b7c1a3b242988128786380c8914424c22446401e148) (h2k4N h2k4Z
 (h2k4U 0xa48a08c48c686224c64a1244450a302a1250621303801e00a) h2k4Z))))
 (h2k4U 0x3029a01a2b12a2a0b02389b389109843b2a188109e60312ce86204277283b422909809d484ed08a402627308ab4a3980909db4130ca84620274c24c32a108189ca430aec806422705844baa189009b14512c8e642026e4a4baa3011889c0e0ad2e8624026e3133ca2990809b0a8af308620426a1c42a3b188109a06344448a42246081e1e6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc64a0860ca68ece82a2a842640e8cb24260d958843b2a118832ec292eac86420d8a90c3b2a19082992310eac86420a2e88bc2b2190832b92940c9111304a21503801e0c8) h2k4Z)
 (h2k4U 0x282302989822b3992b231109a10843b2a1809259482f0ac8620496510c3b2c8190a783210e8ca62049dec0cbb229900a5e2892ec8a602477ca0cc2a31900a3922930a8c602477e88bca329810a5e144f28ca620477c50c4a2b1810a39125128ac620477e48e0542430941903801e187) (h2k4N h2k4Z
 (h2k4U 0xc84a90e6a68ca22642846010e8ca6402fab4143b2a19083af9850eac84620f705243aa319083bb9310ea8c6420e2c4948914422c0a90912283801e0a9) h2k4Z))
 (h2k4U 0x80ca2ac6e68ec4488ce6a6424200eb2c84620751c044a2b10981d1e0290cf20426745484c22b18811965052e8ca624056140c3a329098193c250ea8c642060708c3ab219081ce3032eca84620756a0bcab219081ca1512eac8642071650c3a3298901c3125128ca46025e248c91122448c1883801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x23282b1229a23311908990802b4ba11883a07010ec8a6420e5ac0c3b2a009939fa42f0a8c6240e7c4c48914422a4224611483801e089) h2k4Z)
 (h2k4U 0x4c80a8ca086cc46c24a26264810eca86420c209443b2a09183032450ec8a2460c46893c32a1098311944f0c8a4620c204a3c3229098303125214490c302a21903801e0c8) (h2k4N h2k4Z
 (h2k4U 0xaa68c8c6c848a424622010eca86420ffe4c43b2a11884029298149112422c0a88941843801e04a) h2k4Z)))
 (h2k4U 0x480caa0c860ea28eca2c44a8264260f0c8a04263e3223c2a30109935c82f08ca04263e3123c22b0109935c42f0a8c04265090a4c32290098f8a9130a8c40264d6a0cc23290098f8a51308ac40264d690cc2a31009942230f2a8c20464fc613ca2b081193f14581510c21223801e186) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3aa128b9a2b3831a1b009219083cab20990380320ed0a84260c6ac43b42a1890375b08ed0a86240c9ec13c2b2118833a2310eca86420de08943b2a11883381310eca86420dc64943b2a118837f0b19058108a82508c41a01e128) h2k4Z)
 (h2k4U 0x32b2322b9210a989a1890990043b2a18902af4432ec8a6240ab8894bb2a18902991510eca86240a685143aa310982a5925424850c302a42483801e0a8) (h2k4N h2k4Z
 (h2k4U 0x2132308aa929a218189901082bc3219083f6c84af0c86402fdb20cc3b211883f6b0530ec84602fdac0baa4c19083f6864ea9306402fda18e2142450a4248701302a01e0c9) h2k4Z))
 (h2k4U 0x30ab2982a131a2821c3b121909083c4b20099235c610ace82460755092c34a0819235aa12aec84260754893ab4218902349a12f0a846028c660cac320990234960ceb0864028c650bcb2a19081f41250eca8640266848c2bb211881618a90cea8620456228cab3a19081618712cae8260456218e0342490c42483101e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x22a9ab22a131309188a190022b448091bd2520f0ca84602ee050cc32291883cf928f0c8a4602e3648e0321448c12888c1903801e089) h2k4Z)
 (h2k4U 0x318ab2a1a2a099293121098803cab218092f2e08f2ac86204b3b8123ac48189341520f0ac84620a930a3c2b210982cfc250eca86420b28a13c32a1890340a4924442c0a30621443801e0e8) (h2k4N h2k4Z
 (h2k4U 0xcaa8c4648c6262a44826012eca8620502c50c3b22980940b12380d0522430c2284941903801e04a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLRLRR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x122b02a318189098aa1064160422c12888c150308a41a01e00b) h2k4Z)
 (h2k4U 0xa0c6a88ac68a6c442c42682400af0d22064d48c84bb2a1180af4a830ea8c4602bc288bcab21908331144f0a8c6420c9c4c3caa311882ec1258150324428941883801e0c8) h2k4Z)
 (h2k4U 0x8eca868a264c8c6a4e24a06242010cae8624094b10cbb2a19082452892eca864208b8a0bcb2a1890216124f2ca8642080848b3ca291881a58a92f08a4260826294bc22980918a8a2ecb08624079e1c342ba19081d406930ac862405c018e2142490c42447001e167) (h2k4N h2k4Z
 (h2k4U 0xa060808c2a82ca4284642a610eca86420f7780c3b229900bbec232eac86042f7490cbb2a1810bb098312ac86240e9a48d0924444c12888c1503801e0a9) h2k4Z))
 (h2k4U 0x2b0831a1a830a2b13a39aa119088432a39890159424eb2c84206562a0cb23a98901581a0af0c8260455e60cb4228099157160d2b08642055a542432b9881154122ed28a62405582922c3399009558a2ea92c42605541950924442c12303201e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc24aa068cc868c64a2864210ec8a4620e2c8a3c32a1908389950f0c8a4620e164a48312430c0a90911843801e069) h2k4Z)
 (h2k4U 0x3829323293299aa092218990803a34299082e0f01128ca6204b7b8144a3298902946032eca86420a3b40c3ab219082e0444f08ca6402b7f10bc2a319082db303308ac6402b7688bcb2299082dd18322430a4248541243801e128) (h2k4N h2k4Z
 (h2k4U 0x23302a9231a8991a090843b229810bfc0e12a8ec4620fe61a423ab18093fa06380c8911430c2290891825401e06a) h2k4Z)))
 (h2k4U 0x32a29b301aa281a13b08a439098902cc3a1900906e210ec8a64024110a34c2a19009002610eac840623f091433aa18810f0a430ec8a624030e89433a298810982230ca8e6420418704b2c201891059a10cea826043e0582c3b218900f3144d0ea862402f64c34ba290980b51250eca86042414383acb211808f30c8ad0e842063d230bb42a19008b50a8ed28a402633228c33aa11880c90690eca862402821943b2a188109b86340c8514308a401e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xaa31382a2b111a3ab019098a03ac321018b4bc28aed084260bcf08bc32a1081b679230aec84260d9831432ba1081b6506390580c4282891482c01e0a8) h2k4Z)
 (h2k4U 0x103b28c219b22921abb090aa19004233c9900a7c62112ca8642090b81243b49900a7c52130ac8642090b413c232990823ec84f08ca642090320c3b22990823ec450ec8a642090310c3b2a099021a430f0ca862408690a43b2a1908217c250eca8642086308c3ab21908244a24f0ca8642091249302a2250641483801e1c7) (h2k4N h2k4Z
 (h2k4U 0xa82a2886a0c4a486044c22610eca86420fbc8c3c32a19083ba990f0ac84620e642c68150422c12484a0c21901e069) h2k4Z))
 (h2k4U 0x33aab981a32821a19332921090884c2ba19009ffca10ce8a42067fb08b2c2391809ffb412eca824067fa90bb42a09811f91610eac8264061c5144b2299009bd1310ea8c264060a494c32298811f90e0ed2a846026f4324abb218901828c52ae8c624061c2942a3b118818e0650eac842067ce18e0542450a42286081e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2a313b022aa1ab099209890232c49810bba520f0ca84260ee7093c32a18903b8a510eca86420ea84c49110b02a1228621443801e089) h2k4Z)
 (h2k4U 0xc8ac88a4c84a26628264642008ad300624cb55043aa3118832ba28f2ac86420a96523cab21900a8b942f2c8a4620bae4a3c2a318812ce92380c8909304941903801e0c8) (h2k4N h2k4Z
 (h2k4U 0xe0c0aa8628a4a6862442c120c490c302a2244641243801e00a) h2k4Z))))
 (h2k4U 0x8e2240eca8e8ca46b048ea8662c6042130ca86420222c832c3a0990086310cb0e86240218c232c3a1908086304cf0a8642021ec0ba3429081889260d0ea826401c294343aa1890070a48d0ea864201c2912bc320990069230af0c862401a48a2bc3219080692248f0ca420622468432ba09900709910cae862401c262432ba1908070984ead0826401a44c3ab421890069128ead0864201a44943ab209900800b10eac862402002a43ab219080800a4f0ca826402001c3c32a1890080068f0ca8642020019681504223081e325) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3290a2a29aa300b2a1018919082bc320901b3ac24ceb084260c6d08c3ab218093609430cea86240d7a2943b2a1809354063c04c0a0a448c1904a01e0a8) h2k4Z)
 (h2k4U 0x213aa18aa1a39129b23b2818908043ab2190826f4450eac864029bd10cbb2a118826f2852eca846029bca0bcb2a1908267124f2ca8640299c48cb42a118825f0a930ca84620696294c32a11809a58a2ecb08642097c1c3c2b219081a5864f0ac8640269618e2142490c42487001e187) (h2k4N h2k4Z
 (h2k4U 0xac60a66a84cc28e80224a460f0ca86420e5c643c32a19083ba1890eca86420fa04c68150422c1250308a41a01e069) h2k4Z))
 (h2k4U 0xcaa08608acca84e26a6e64824210ce8a24066fb20c2ba319009bcc22cf28a46026e4984abb21908191a452ae8c64205fc893aa3480991c09c10cea84026700584bb2a19009ac150f2a8c46206fe4a3acb2190817d8c52b0c864026c630c23ab118817706528ace64025ec18e1141448c0a882c01e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x120b22b1ab31a2919890842b238190b989c12cae80642e626843b2a18813901910eca84206e1060e034148914308a12301881e089) h2k4Z)
 (h2k4U 0x2a1333aa01a1a8ab38991a0903ca32980930d608f28ca6024c33813ca2b1810b0c508f08ac6420c2f0a43b2a19082b9a890eca86420b7aa13c32a18902c1248f0ca86240bc09143b2a190830b18924442c0a30541243801e128) (h2k4N h2k4Z
 (h2k4U 0x2b029a020a32a09911a90832bca1890407320f2ca86025008c0bb42a18904088a58150920c30a2250641441881e06a) h2k4Z)))
 (h2k4U 0xc60a80a86ec9024a8c8a4ec224426108eca64204f1c03cb2a190813b60290d2e04264cf504c2b21809103d092eca864202db40c3ab2190812b4490eca8640241910ac33c8091933b20f0a8c620440ec143b2298900b6b032ea8c62404ac894bb2298109062230eca864204e46443b2a19080e01832eac864202d25243ab2189011d9450eca864022ba50cbaa3190811d9290ea8c62402d2494bb2298108ae92321430a22503801e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa48c2cc2a8a460ca4806826420cf0a82460cfd08c3b2a10983691850eca86402d6860c2bb210983658c50aec86402d9430c3ab21180b7c863a0540c4248891282c01e0c8) h2k4Z)
 (h2k4U 0x3b1020aa821b0ab29b2189189043b2a19082a9e050eac86420a469243aa319082a82290ea8c6420a90893c23291882a4929224430c302a41443801e0a8) (h2k4N h2k4Z
 (h2k4U 0x1329bb32129a21a0ab1190843ab20091be74310eca82046f9d0a7013028894224641484881e049) h2k4Z))
 (h2k4U 0x318ab22ba81231ba3b2921091883a42c988122ae208f0b2602489f483c32a1908226d050ec8a62406d30943b2299081b24230eca846208a69243b2a19081dc2310eca8462073a8a3c32a1908220948f0ca86420880513c32a11881b9128f0ca864205cc4948914302a11903801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6a8c4a0a8a2cc860426826410eca86420f388c43b2a19083cd930f0ac84620e5c2c64160422c1288520c21901e069) h2k4Z)
 (h2k4U 0x2a0a9b1a30832a2993901a09082b3c2109832cb030eac84620b526443ab219082a69850ace86420bda60b43aa189033e0a5a054108a448c1283201e0a8) (h2k4N h2k4Z
 (h2k4U 0x42aa084c62ac6082844620f0ac82461032c42b43a18904123039058108a8452124308a81c01e04a) h2k4Z)))))
 (h2k4U 0xac68e0c8e465086ae286a62cca424200c90ea64201c7c03cb2a1900871604f2ca864201c580a433c8099070d212eac82604147414bab20990051d030ea8c64201c10943aa31900870422d12ea20641bae033acc0099069340f0ca82064176c23c32a0981037304f0ca826400dcc0c3b22989006ca850ec8a62041b2a0c3ab21188063a490eac864201429143ab21900850a430ec8a64201aa6443b2298900431850ec8a620410c60c3a3299080621490e8ca62401825143a329881060942f0a8c64201784a3c22b189003a924f08ac62040ea48c89142303801e365) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xaa2b2b21939a93a19a11088023ab481893565210eca86420d57443c2b218902fcc312eca80264c74893c32a0099353984f2ac86240bd84c3cb2a1018a909258248311302a41483801e0e8) h2k4Z)
 (h2k4U 0x43823029a2338821ab129a98910843ab2091825b6050eac824607cf80c4b3a190825fca0c92ae62406bf20b2ba489901afc22ad28e462097ed044a3a89901afb030eb2862406be90bc2cb19081af942b2e90462096c4a2cba411881f3922cf308642096c3433cc219081f38c28d2b064206be28d11122888c1841901e1c7) (h2k4N h2k4Z
 (h2k4U 0x1a32ab231aa2919a109088043b2a19083dca310ea8c4260ed0893c32a18903b4984f0ca84260f28495092444508b02a21503801e089) h2k4Z))
 (h2k4U 0xc88c6ea086084c6cb0ae64242210eac82460621812cc3208191842610ace842065f690cb2ba10981822252cb08064261e6833caa0901987182b08ec642061a4c43b2a18091848e0cb0e8420660230abcb2118817b0a48af2c46205e61a48914422c22905101e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x11a03230b2b2a21908a91843b2a109838e244f0ca82460e38516094444309302a41883801e049) h2k4Z)
 (h2k4U 0x8c0e4602ac8ce664a6a4824210f28c6042bc1183c2b219082e34430e8ca6240a0708cc32a18902f9a8330c8a6420ad888c4b2a18902f918312c8a6240aea48b3ac219082888c2ec90a4620b781a33ac219082850638450522308911502c01e148) (h2k4N h2k4Z
 (h2k4U 0x2a302229b0a1892919084bb229810bff8e12b08c4602ffa2a42ba318813fe06380d0921430a4248891825401e06a) h2k4Z)))
 (h2k4U 0x29ba2329820b9032ac2339889109843b2a190811c6050eca8640247180c2ca3990811bd40f0ca86420409413c32a19009025030eca864202f11143b2a19008bc442d2ae8642046ea84b42299081022852d08a6402408a0cb3a299080bc2252ce8a64022f088cabb2181091b160b2ec8642029a512cbb219008a6942b2c8e642046a492cb23990091a9230ea8c604246c38434ba190811a8c50d2e8640246a30c3ca319080a68a50f28c640229a28c2a3b118811a0690eca8642027a1943b2a190089e86322430c22506401e326) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b1022b3812321aba9a18989082cc3a1908377e210eca86420d2180c3b2a190830dc232eac86240c3688c32a399083769c0f2ca86240c6e60c4ab2190831b9430eac86240dd83842bb219083098c32eca86240dce294c3a299082dc8a30eac86420dce1a3423a98902dc8634249111304a22504c01e1a8) h2k4Z)
 (h2k4U 0x31082aa31021b32a9a09990904aa431890294a44ea8d26240a50703c32a1900a85182ce92a62049fc50cab42190828d8c508d2a6204a4e30ca32c1900a930a380c9112310a21241c01e0e8) (h2k4N h2k4Z
 (h2k4U 0x1b10302a289b89a0a290a190423ac90983f36210eca84620f6d0a4bb2a19083bc22312ca86420f844c50321450c1290921883801e089) h2k4Z))
 (h2k4U 0xc8a26e8c4aa864cc62a8462420108f2a60428379044a2b01909e0e10f28ac06248198122cb41810a15d8112a8c062483b443c32298901cac910ec8a426072d2143a329890181450f08ca426064d1143b2a190816fa510eca864206949143ab210982152310eac8642085064422c0a88521243801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca4c8a0a08c68a668224624130c8e6240f113033caa18903adc82ad0e86420f0ec84ac2318903aca22eb28c6420f0a1a60542430a2250641422901e0a9) h2k4Z)
 (h2k4U 0x2c182382a1b3292b098b1091a043b2a1908338d050ea8c4620cd28a43b2a190830b9910eac86420b465243ab2190828c9450eac86420b3e4a43ab219082cd925224430c302a12503801e0e8) (h2k4N h2k4Z
 (h2k4U 0xa0808a6c864c68424262a0f0ca86240ffe613c22b189040d9254249111422c0a888c1503801e04a) h2k4Z))))
 (h2k4U 0xeca086480a404a84c84acc8a262260a912c604232f903caa310980cb6088b30c064232f604ba2b09180cb5110ec8a26402ad223c2a3091809c482f08ca62402ad1443a2b109809c4430eac8642032a913c2b219080ca228f0ca8462032a6143b2a11880ca13109302a41483801e186) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32821982a3339933109289892043ab219082ae2490eac86204cf690c3b229908335a290ec8a6402abc88c3b2a1908343148f0a8c6420ce64c43b22990832e92940c8914424c12903801e0e8) h2k4Z)
 (h2k4U 0x3a3029381b289a9ba20ab19208902bb4c0189279b410ceb202649d6c843b2a0918269b110eca842608eec24bb2a118826aa492ec8a64209448c4bb2289901ea228f0ca862409c66443b2a0819246982f0ca8264089c523c2b20811a2a142f0c8a624083a4c3c32289901fb928f0c8a024680248e0341489142843801e1c7) (h2k4N h2k4Z
 (h2k4U 0x2a2b1aa0a930b109191a080243b48109be95210eca86420f774243b2299083e6c28f2ca86240f8c60cba2b19083c21292e8ac6024e9a48e0324444c12888c1503801e0c9) h2k4Z))
 (h2k4U 0x3180aa39a9032ac3a21b209118843ab218091e5c42d2ea86024770984b2ba19081af2492ea8c64027268a3a2cb09811e69a0f0ca86042798614baa319009ae1292ea8c60426b4493c32a19081df8e12d0a860426ec314ac3218811c68c32d08a604255a294b42298091ac0a32e8ca640262c1a4ab23981097986508ace620456618e0522430c0a905401e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x322981aa28321a89921090843b2a18903a9e10f2ac82460e945142ca309903a50a912ca82046ea418d0321448c2282891303401e089) h2k4Z)
 (h2k4U 0xa88e6c64ca0ca8c668424220d2ae84620c5ea84b3aa00992c82830a8ec0462b9e88c2bb2099031d160f0c8a4260c36493c3229900ac7122f0ca84062c72383ac32118831b8c90cea84062ac828bb242990830a0718448510c28c22446401e148) (h2k4N h2k4Z
 (h2k4U 0x12a2b1b1282a018890a1182b43a189040cb03a054108a50891844a0c82c01e02a) h2k4Z)))
 (h2k4U 0x32290b9abab12ba1830aa1a10190883ab421009901428caf0842064cf092b3c209900efc230eac842604c69143ab2190090f242f0ca8046252a48b23c2918094b0e10eca862404ee3443b2a118810b8c8cf0a802463b630c33aa11881430a8f0ca8046250e28c3ab211881018690eac842604d0193c32a09180ee863a0540c22306101e1e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe2ca4ae26c6a8a886c80422641308ca2460dc5243cb22989037fc82f0c8a4260dc49244a32899037fa4388540e0122310a81c01e088) h2k4Z)
 (h2k4U 0x3ab22ba99a302a1b11a08910833c2a1900ac4c82f0c8a6402af908abca31810ac12612e8ca6240b008934baa18902c418512c8a6240b0e494bac218812c30c32c90a4620ae01a4bac21900ab00638450911302a21502c01e128) (h2k4N h2k4Z
 (h2k4U 0xc4a82a82aa86ce4604286420f0ca84260fc85143ab20901bf11430aec82604fc830e4160308a42224c0a41a01e069) h2k4Z))
 (h2k4U 0x383291aa328231b3aba189a108904234a9900a44640e90b264209098843b2a190823fe050eca864208df80c3b2a0190a1dc430ec8a2460819093c32a01189864232eca8604287690cbb22909820622530ca8406261888bcb2a1908246982f2c8a64025da48d0924310a21443801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca0860c8ec4c28a6a84422610eac84620f4c9243aa3118838aa28f0c8a6420f284a505224430c302a11503801e069) h2k4Z)
 (h2k4U 0xe2a8ca084a8c606c2664824a20f0ac84620b589433c2a091831b242ecb086240d1660c3ab21890347865c04c108a848a1484c01e088) (h2k4N h2k4Z
 (h2k4U 0x2821b2aaa1908a19120049110c28c0a8891230611503801e00b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLRLR : E19B.Tree :=
  h2k4N h2k4TLRLRL (h2k4U 0xac0846e860ce4a0e6482d06a2ec8b02241092ac20460bba0422cb081182ee4112ca846020798444b2a190081e608912ac20460bb60242cb081182ed4130ca84602079444c32a190081e5090ec8a62400552443b2289900154890ea8c426007120c3a3298900154510e8ca26400551243a2b109801c442f08ca264004ea43c2329890013a88f08ca6420068a13c3228990013a50f0c8a624004e923c322990801a244f0ca826400888c3c32a18900222290e8ca264004e6443a3298900139890e8ca64200686143b2289900139510ec8a624004e5243b22990801a1450eca826400884c43b2a1890022129093023801e3c4) h2k4TLRLRR

set_option maxRecDepth 100000 in
private def h2k4TLRL : E19B.Tree :=
  h2k4N h2k4TLRLL (h2k4U 0x1a3092b8923a9b39232b2b89a98b921908004a3b4019080ed1128ed0604203b424a3b4190080ed0528ed0642003b40cba34019080ec912e8d0604203b224ba34190080ec852e8d0642003b20cbb24019080ec512ec90604203b124bb24190080ec452ec90642003b10aa3b4019080eb10a8ed0604203ac22a3b4190080eb04a8ed0642003ac0aba34019080ea90ae8d0604203aa22ba34190080ea84ae8d0642003aa0abb24019080ea50aec90604203a922bb24190080ea44aec90642003a90c23b2819080e93108eca604203a4a423b2990080e92508eca642003a48c3a32819080e8b10e8ca604203a2a43a32990080e8a50e8ca642003a28c3b22819080e8710ec8a604203a1a43b22990080e8650ec8a642003a18e207001e483) h2k4TLRLR

set_option maxRecDepth 100000 in
private def h2k4TLRRLL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32a3209a8a991a110806052245108b02a4248611303801e00b) h2k4Z)
 (h2k4U 0xe90c2a4a82468a6e6c4ca68002cf0a86402a5710b3c229900a95c2330ea86402a5690cc3a29900a95a238150924310a21821901e088) h2k4Z)
 (h2k4U 0x1b2832293a821b2090ab392089183c22b1018a3ce08f08ac406293f423c2a310981cf290f0a8c42605b2a243b2290981de2850e8ca62408c0943c22b10981bba490ea8c42606c88a3c2a310981d9990f0a8c42605d0623c22b1890241150f08ca42607ae5248311430c09243801e187) (h2k4N h2k4Z
 (h2k4U 0x28193282092a30a8b21a09183c32a18093cd1830eca84026e5248d0921430c1288909503801e049) h2k4Z))
 (h2k4U 0x230ac11b931ac3a899228b20a1900244bb0190946d8090f2c604251b50243b49900946d212e8ca264045d444bb2298901175092eca8642045d413c232909810e488f08ac4620439213c2328990118482f0c8a2460439143c2a3190810e444f0c8a624046110bc32a099010e430f0ac862404390a3c32a19081184230ec8a26405006243b2a09181401850e8ca62405005443ab210981401450e8ac64205004c43aa31188140128c0a90922243801e2a6) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc080a8ac4c2ca864a62846210eca84206e1180d0522450c22848c1821881e029) h2k4Z)
 (h2k4U 0xcaa6c086ca88aeea48622442112a8e4620b3d30343aa09812cbc82cb0e86420b42c84c32a1180aa522312ca84062b3a384b3a280992c88a32eb086420acc1c34ac211882bb0698251109290911885081e108) (h2k4N h2k4Z
 (h2k4U 0x28081a32a3923299190882b3c219083fa8698150924422a2250509303101e02a) h2k4Z)))
 (h2k4U 0x3a0230ab2a1993ab028a1a39909084c2a399080e04c0cb0e8642037ac843b2a18810dd30290d2a204635aa84b3aa11808a3a890ce8a42062d4a0cbaa319080d3229092ca240635a5834aba10188a3944d08ea40262d450bca2b18900d312530ca862043643832bc219080918c8ad0e862402463132c3a18810b10c2ad08e64022be2a2b42398108c90a4ca90e64023241a32a4398108af8658150908a506401e266) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x39a931a3ab19231209288a18022bb4990836d5210eca86420db10943b2a1180b581830eac86402d6050cbb2a19083271312eac84620c9c4a43b2a1900aa892380c9112304a22503801e0e8) h2k4Z)
 (h2k4U 0x28b12323b22a129838a9201899082b3c21180a764250eca846209509243b2a1009a74242d0ea862049ec643b42a18812288d0cf0a8260488c3233c2a09182578c4f0ac824609d619681503048c1282881e107) (h2k4N h2k4Z
 (h2k4U 0x182313ab2b11ba18a091890044b2289183e9e10f0c8a4260f632443aa310983aac82f08ca2640f551243a2b10983af4430eac86420fb08c424c0a8891184541283801e0c9) h2k4Z))
 (h2k4U 0xa0806024ca6ca88eacea664282410cae846027bb10cb2a399009da1c10ace8064275a683c32290981a29850ce8a624075e583cab211881a194512ca8640257c50c4b2299009b19230eca862407a23842bb211881aa0c4ed28a64026b42c4b3aa11809b78692cea8460265018d1122424c22829401e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa06080ac8aacc488426242610eca86420ec9814bb229810b982252eca86042ec46450920c30c0a88941443801e069) h2k4Z)
 (h2k4U 0xac8e60c864a8a8e6ca24426200ad3086240c87c044b2a18093216088caf20462c6b484c2a319082c15030ec8a6420b770a3c32a18092dfc22f0ac86402c70c14bab21810b1ea44f2c8a6240c52493cb2298812b692321450a0a30641483801e148) (h2k4N h2k4Z
 (h2k4U 0xca60a0ceace88244866420b30e864210398843b229908408e030ca8e64210387034c2a19084089834248514304a42484c0a81881e08a) h2k4Z))))
 (h2k4U 0x3c22312bb28218193aa0c11a8b39908843cb2990807c4610eca842061c910c3b229081872422cea9240621eab033aca101887aaa10cea806421e6a234baa10098732612eac806241369243ab2009906b2452ea8c06241368a43aa3009906b224eca9204621ea703b2ca011887a9a0d0ea860421e6644b3aa0109873160f2ac86024136543c2b2081906b144f2a8c60241364c3c2a3081906b125308ca64021d2383c32a18810470d10eca8260411c323b42a10818560c2f0c8a620411c2c43b2289810470a8ed08a420615828bc232988103d8710e8ca26040f61a43a3288190400650e8ca420610818e1142484c081e3c5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32a28201aa0ab110bb091918a023ab49018b5b520f0ac86420ce50c43ab219083592490eac86420cc48a3cb2a1890359982f2ca86420c484a3c32a190831112380c8911304a41503801e0e8) h2k4Z)
 (h2k4U 0x313b9aa82203192b91a3b218908843cb28190a644610e8ca46206fb10bc22b10981bec228ed2a6042990a84bb2299081bea8330a8c24606fa88ba32c9900a641c0f2ca862406fa60c4ab209901be9430eca864209963843b2a109822f8c50eca8642066830bc322918822f8a8f0c8a624066828cc232990822f871308ca264066818e0542490c42484901e207) (h2k4N h2k4Z
 (h2k4U 0x2812338ab1aa31220999108033caa18903e5700f2c8a6420e1580cbb2a18903855030eca86420f52c0cbaa319083a8222f2ac86240ea050c9111428a1250621303801e0c9) h2k4Z))
 (h2k4U 0x1ab13228b942a1321b1aa0990803a43299081a5f00f2a8c4206695813caa319081a4e032eca8462069140c3ab219081a3c42d0af20426664c843b22918815b3032ea8c642064e894baa319081902232eca8462066e60cbb22918818c928f28ac640259448c890c290921443801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe0ac66ac824ac48484826200a8cf26204e5d883c3229188396c230eca84620e288a49112302a1250621243801e069) h2k4Z)
 (h2k4U 0xea80ca806a4ce2ca848662420f0c8a0246bf908b4ba291882f52612cea84062b8690cc3a28189291222f0c8a6402bee383b4aa11882f90c8f0ca84260ac01943b2a19082830638248514304a41824a01e108) (h2k4N h2k4Z
 (h2k4U 0x302b2a200b21a0a91199083c32a1180c0230328eca4602fe888bb4a29900c018a38450522442a1248641281c01e06a) h2k4Z)))
 (h2k4U 0x2029381b2b2820a29b1a238b1890903a32c99081286210eca8640249f8143b2a1908127e030eac8264049d1143ab209811274430eca826403030943b2a09810c0c232eca8624049ca14bb2a18811272832eac86240302894bab218810c0a22f0ca8426041e613c32a108190798330ac8246041e514c2b20901907942f2ca86420486493cb2a190092192342490c42483801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2826a4cc862a8a6ac4684004210cae84620de252432ba190834f1450cae86420d3a50c32a3918837a1250ca8e4620d2648c2b3a190837a0c50ace86420d2630c2b2399083788b10ac8e4620d3c2942b23918834e8a38151122460e02508a01e148) h2k4Z)
 (h2k4U 0x2a09b2b0131ab9932990a10a03c32a190829ce112eca86204a5c9443b2a1098290a452ec8a6240a2e8c3c32a09182901454244309302a21903801e0a8) (h2k4N h2k4Z
 (h2k4U 0x1a29b22b29b90b1288a1180423ac8811bf46210eca86240e4b0c4bb2a1180b93228f0ca84602ee44a50520c48c0a84941903801e089) h2k4Z))
 (h2k4U 0x3ab0219132031ba89332a08a2918243cb018921b5412eca862406834243aa310981974830e8ca264057b1243a2b109815dc430eac8462085e523c2b219082031450eac864206924a424c0a88941903801e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30229821a9b33b12898a11082c3ca19083c9e210eca84206f2580c4b2a09903ac928ed2a86240eb22c50522450c4284921821881e089) h2k4Z)
 (h2k4U 0x3a882b219a9300b21a12188a902bc32109831b310af0c86240cbec143b2a1908337224cf0a82460cea6443ab2190833a183a054108a424a0c41c01e0a8) (h2k4N h2k4Z
 (h2k4U 0x20b29a92032a0190a1b10843ab21890412865c04c108a8490a28609484c01e02a) h2k4Z)))))
 (h2k4U 0x8e4aca680ec8a46ea80ac7084262420b30e86420127883c4ab09180494610cae8240612310c3ab2098103a4290eac824060e508a42cb10818492a12cea84260122a14bb2a189003a2312eca842600e489432a399080481c0e8d0a604211e6834baa1188047189290ca062411e5844aba190084715112ac864201024c3cb2a11808409290eca8642011a382cbc201188460c4d30e8402611830c34a291808378a8d308a20640ca2933c2288118360a2ceb0862400de1c4ba428099036064f290a02460ca18d05243029201e325) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3093a281082189a1a89070130422a0a4889184509302a01e00b) h2k4Z)
 (h2k4U 0x9ab212b382a31929a021099084c2329081b500d12eac82406d4a3244aa31009b530b18854121380911281881e068) h2k4Z)
 (h2k4U 0x18a1a3a8aa3b0329b2191812908843b2a19082103050eca8642086cc0bc2b211881e9290f0ac86420760a0c3b2a19081e91490eca8462076050e41604228a1303101e0c7) (h2k4N h2k4Z
 (h2k4U 0xc60a80cac2ca2a48246246810eca84260ef09143b2299083dd2310ec8a4260f44893c32a10983b4944f0c8a4260ec6495092145108b02a21903801e0a9) h2k4Z))
 (h2k4U 0xa084c602cec68a2e8aca66248240a8cf246025b78843b2a190816d6050ec8a64205b308c3ab2190816c2490eac864205aa9143b2a118815b228f0ac846205a85248914302a41243801e0e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2c40a06a8ac88eca846624212cea80462e3a584bb2a1018b8e0e12ce8a4620e322a4ba3298903818710eac82046e0e18e034249111310922246081e0a9) h2k4Z)
 (h2k4U 0xaab22b123181a2b91a1091883c2ca09182eaca0ed0a86402ba920bc3229188286422b12c80624ba698344a28118ae90a32e90a6240b681c3c24a8901a9d8638251111302a41243201e0e8) (h2k4N h2k4Z
 (h2k4U 0xacc6a228c844a622648010ec8a6042ff4893c32298903fc1254248311430c0a88941903801e04a) h2k4Z)))
 (h2k4U 0x298238b0321302a3229b91a2909908423cb101891464112c8a42603db8444b2290980e86088f12c206444f5044b229098113508f0c8a24603b32243aa3091810dc830e8ac62402a11443a2b091808e4490e8ac246029f10c3b2a19080e22510eca8462032a923c2b211880ff230f0ac864203a88a3c32a19080d7148f0ca864204425143ab2190810e92909302a11903801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x33b1b1a21a9a933928810a090043ab21018b6da450cea86204d8490bc32a190833d130d2e8a4260cc2493b42a1900b308a8ed0a86024d2628c3b2a1900b418690eca86240be01943b2a18812d00638850321450c22907001e128) h2k4Z)
 (h2k4U 0x4aea8c6ca0ca68a4c686408242212b0c846209fa383caa31900a668c4f2a8c64207f430cbab21810a668a92eac862407f428c3b2a0190a668710eca826407f418e2150490e02484901e0e7) (h2k4N h2k4Z
 (h2k4U 0xc8a4c2a68c0848c6240a46212eca84260fbe1962150482e02424a0c82c01e029) h2k4Z))
 (h2k4U 0xac84e0e8ca086c68ca2ac2646240f0ac8604281b823c2b21810a066048ed120624817483c2b21810a055090e8ac64205b30a43a2b18901cf4250eca864205bca243b2a19081d3284f0ca862408129243b2a19081f4988f0ca864206a44a49110b028c1443801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3028232290a1b191a11188a843b2a19083bde030ec8a4026ef508cbb2a18813bc2430ec8a6042ec24c50522450c2290891823801e089) h2k4Z)
 (h2k4U 0x281a1322a399221a8b30899100242bc818932ad210ea8c4260c990943aa319082eb4230eca86420baa623c2b2190830112924448c0a848c1443801e0a8) (h2k4N h2k4Z
 (h2k4U 0x32a28a21abb1201918090833caa190840f0b12eca8204700428bcac2099040e8698252121450c42c0891885081e06a) h2k4Z))))
 (h2k4U 0x2280b82b1b020a9aa123b39b19108834c3a1890095e212cea8402625580bc4a28981094c610eac860422511143ab218090924430ea8c4062235094b3a29900893a292ac8e620424c704b3aa1810892960b30c84602236522cc32108188c942b308e46022484a3c4aa18900918c4d308e46202441a22cb4101889086544488c12502881e1e6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x82caa4c6caa288ae664284600a90f22064d8d883cb2a0819359e088f0b22046d93483c32a11882a3c28f0ca84260c2f0943b2a190835d250f0ca86420d8e9243b2a19082ca2310eca86420b328a43b2a190834893124442c0a84621443801e148) h2k4Z)
 (h2k4U 0x29bb0aa10a2bb021abb1a0131908342ba09902564230cae864029d090b3c2a1908242188d0ea842609ae6143b2a190822b9830eac864209305243ab219082289430cea864029d628f01302908a1301901e107) (h2k4N h2k4Z
 (h2k4U 0xa04eca8c6e262ca6828464008eb120264fa5484bb2a19083db5050eca86420f690943b2a19083dc4230eac86420f7e5143b2a11883d51290eca86420e284948914302a12488c1903801e0e9) h2k4Z))
 (h2k4U 0xce26a86ce08648ac8ec24a24260c90ea6420751c03caa318901d3e032eca8620474d414bb2a18901d2d030eac8642074910b42bc80919cdb210ec8a6420580c0cbaa311881c7a292eac8462071488cc32a0918195984f2ca8462060c60bcaa311881c3125308ac64205e248c890c290911483801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc0c6a8c6a80862c864a244210b2c82064e745843aa31081b8f8a2ae8d04602e2e1a60944443093028c1883101e069) h2k4Z)
 (h2k4U 0xc060eaa084ca28e8ac84264260f0ca86420c4d424bb22990830c230f2ca84620a96523cab21900ac6142f2c8a4620bc44a3c2a318812c292380c5109304a21903801e0c8) (h2k4N h2k4Z
 (h2k4U 0x281aa3283222a0991099084a32b9890408a24ead286241028683a4ab1009c018a380d0524428c4288508c41c01e06a) h2k4Z)))
 (h2k4U 0x23ab10312b99a28b2212b9b09889003b4aa1908140f00c90b262404f58844a2b09901306028d0b264204c7484c22b081192f509308ac42603f940c3b22990811fc290ec8a640231d08b3acc0091941340ed0b264204fec83c2b2188110db050eca862403b2c0cbb2a109812ea452eca8620441a90c3b2299081392312ec8a4260378894bb2298810dc222f0ca864204ba523cb2a18900fd944f0ca860423c650bc32a19080de128f2c8a426048e493c32a18108cf12321450a21903801e2e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa08624ec8a8ae4c28ac2466400c930a6204dfda044aa30918372e108d12a2604dfd504c22b1098372d090ea8c4260c93243c2a30918318c890ea8c2460c8520c3a2b1098318c50f08ac2460c93123c22b10983214430eca86420dbaa43c2b2118836e9490930291228611303801e188) h2k4Z)
 (h2k4U 0xc86aa4c28e6eacca624864200cb3086402aabc0322c49900aa9620f2c8a4206a2d8144aa31098296e030eca86402a8308cbb2a1180aa0a2324448a2250609243801e0c8) (h2k4N h2k4Z
 (h2k4U 0xca20a068ac4648c4682864208eb120426fd54843b2298903f4d090ec8a6420f6f0a4c32a19083e1148f0ca86204f8c50cc32299083cf128f0c8a6204ec248e0321450c12888c1903801e0e9) h2k4Z))
 (h2k4U 0xd08acea086048c6cace864242210eac826407fb80bc32a18901fed02d30a820648c298432ba10981b12430ae8c46207908a43ab209901682232cb0802648c268343aa09181b1182b08ec64207904c3c32a18901681230eca864028c03832cc2109822f8c4cb0e864207d030b3c2a118817b0a2ecb0864205ec18c8914424c12905201e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa6c08a0c6ca6ca4842624280a8ed20624f43884bb2a1018bb42250eac84260ee05150921442c0a88941303801e069) h2k4Z)
 (h2k4U 0xac6e8aca6a480a486408242260ad0e86420b968932bc218902e59290eac86240b962a3c32a19082e5865a054108b10921843401e088) (h2k4N h2k4Z
 (h2k4U 0xa6c84aa4ca2820846684210ace8462103308b43aa0990413063c04c0a42448a182521302901e04a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLRRLR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa8aaac4668424286200f0ac8640305e4a60520c490c302a2250641443801e02b) h2k4Z)
 (h2k4U 0x4a62ac840ac6ca8a68082642412e8ca4062d40c8343aa19082a9310d0ea84620b96c12b43a0990323b030cae84260bf08c342ba10982fd931a054108a48620d01901e0c8) h2k4Z)
 (h2k4U 0x6c4308eaa8acaec684c64622800c8eb202469238844b2298901ea6048f12a402694f5044b229890250d08f08ac6240831223c22b1890200482f0a8c246079b143c2a319081d3c44f0a8c42605bf10c3ab21098207c290eac8462068d0943ab209901894230ec8a624091289302a4248611303801e1a7) (h2k4N h2k4Z
 (h2k4U 0xec0aa0ca68c6c644682822410eca86402ecc90c33aa19083d9960b0ec86240f2450bc32a18813a9922cf08a6420f5e2a342ba18903a4064eb0c86240e2e18e0544483123088c1843401e0e9) h2k4Z))
 (h2k4U 0xc48ea4ac86c2a0eaca64886c26042130a8c2604457144c2a31881115c4930a8c64024df10bc22b0981115a90f08ac6204456a23c22b1900937a830eca8624052c2c43b2a099014b0a92eac8624052c1c4bab2099014b06988580d01223101e146) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc6eaa4c82ca68a486282400f2ca86402e2b8143b2a19083882850eca86420e1c9149110b028a188541243801e069) h2k4Z)
 (h2k4U 0x2a131b12b1891a2a28881810a0433a298812d960312ce86240b40512b4a399082d00a8f2d086204af01c422b398812b7063444c109320a42486081e0a8) (h2k4N h2k4Z
 (h2k4U 0xc0a60ac2c8c484264862a14148914422c0a90911283801e00a) h2k4Z)))
 (h2k4U 0xc048ea06806ca8c24c4a62ae264280e8cb226043e58843b2a19008f8e050eac862403e11143b2a19080f7c310eca86240305094bb2a19080ee2852eca846023dca0cba2b10980972252ea8c460230288bc32a19080f6990f0ca824603d8614c2b218900eb145308ca64203604c43a3298900cb12540c88c22503801e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa422ac6806aca284c8086446210cae82640c60c442b3a09183623090cae82640d2e943c32a1908371a430eca84620dc84c43ab2118836f8b1a054108a24608c41a01e0c8) h2k4Z)
 (h2k4U 0xca468a8ca6ac2404aec682068420acf0802469cf0c33ac20819248c290eca860249cc5443ab209182481448cf2a04629f23843b2a01892278c90eca820648aa3143b2a0109a570c30eca806249ec2a43ab218902740710eac826409241a64160308a42244881e167) (h2k4N h2k4Z
 (h2k4U 0x84e8ac66c4a26c6a22844008f0d20642fbd4843b2298903eed090ec8a6402e3b0a43b2a19083b91490ec8a6420f344a60321450c12888c1823801e0a9) h2k4Z))
 (h2k4U 0x383121aa2a9322bb1a1bb09908804bb2289181fbe0890f2a02467ed504c32a09181fad110ec8a62406e5243c2a30918183c830e8ca24606c3123c22b091817c442f0ac864207dc8a43ab219081fa1450eac846207e04c424c0a84941883801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa04c6088eacac8a286424260a8cf26402edf884c2b210983b95090eac86420edb0a3c32a19083af2310eca86420ee26249110b02a1248541243801e0a9) h2k4Z)
 (h2k4U 0xa46c8cc068caa282c2824a4608ad126402cab484bab20099302d090e8ca4620bad0a43b2a19082e99510eca86420a744c43b2a190828592924442c0a48891843801e0c8) (h2k4N h2k4Z
 (h2k4U 0xcac8a84a6864862446220180d0522450c2290911223801e00a) h2k4Z))))
 (h2k4U 0xec4b082082a6c68ea4902ca4ce664200ed2a86420217c03244a9908083e40c90b2642020f883ca329900880e04f28ca64201f180a344a9890083d408d0b2624020f484ba329810880d092e8ca62401f140bc32a0990072c490eca824601cb1143b2a019085c442f0c8a26401cb0a43b228918072c250ec8a064217108bb44a8990083b40ed0b2264020ec843a328190880b110e8ca26401f0c0cc32a1890072a512eca842601ca914bb2a181085c24330c8a62401ca8c4bb229098072a252ec8a604217088c4b2a1908072950f2ca846201ca523cb2a190085c14312c8a64201ca4c3cb229188072928f2c8a640217048c90a21843801e3e5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa86c4a8cac420c4a6820684260aed086204c650932bc209182ab422f0ca86240d80513b42a1081b5e8a30ace86042d5a1942b3a180935606390580c0a848c1283401e0c8) h2k4Z)
 (h2k4U 0x1a2b882320ab2a193a9b210189082bb4219009eb424aed0864207ad08c3ab2118826ca250eac846029b288bc2b21908255144f0ac8640295450c3b2a19082338c50eca864028ce30bc32a118826b8a4f0ca846029ae28e4160308a41301a01e147) (h2k4N h2k4Z
 (h2k4U 0x42cca2c6e08a6a860a842420f0ca84620f369468150422c1228640c21901e029) h2k4Z))
 (h2k4U 0xacc68a08c6a28c068eca6242440d2ea820646e0983ab4a10819b1a4308cae46026de8a4b2ba00991b81a0af2c824066c660a42b399009b79310eca864026dc3832cc2190818e8c4cb308640266830ab4ba19081770a4caf2846205dc1948914422c12905201e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32b222990aa1b2980a1118083c32a0990396124ed0a86240e58296214448911308a41c01881e049) h2k4Z)
 (h2k4U 0xa2a9b820329ab2399319209084c2ba11883034a0d0ea82604ba920c3b2a1900a9e42330ca82460c0a384b3a280993000a30eb286420b681c3c24a91883018698251111290891885081e0e8) (h2k4N h2k4Z
 (h2k4U 0x2a1b322a31a891891208044a329810c08608f08ac624101f093c32a1908406a8924442c0a448c184541283801e06a) h2k4Z)))
 (h2k4U 0x2ba1303139a28b21ab9b92328989002bc23190813a701128ca24064c38144a328918130e0290b2e02644e7504bb228981110d052ec8a264044340c3b2a1890138c450eca862044e310b42bc80991353210ea8c604246cc23c32299008b7304f0c8a64202dcc0c3b2a18901392850eca862044e4a0c3b22990811ba290ec8a64202f48943b2299008bd222f2ac8642046e523cab218900bd144f2ac862042f450bcb229908125128f2a8c6240482493caa3188112092322430941903801e2e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b2002139b28b2a8ba1908a11822bb4989037cd210eca86240def4243ab21188336c290eca84620d646243b2a18903549832eac86420d7850cbab218903469310eca86420bb04a43b2a19082e512380c8514304a42483801e128) h2k4Z)
 (h2k4U 0xc06e808ca86e2c64aca4462280a8cf26204a9d8843b2a19082a44230eac86420a308a43b2a19082a298924448c0a84941243801e088) (h2k4N h2k4Z
 (h2k4U 0x2131a8a3b20233100992918842b3a1081bbac24b0ce82460eeb08b42ba11883f40650cae86402fd018f013028292230611504a01e089) h2k4Z))
 (h2k4U 0xa80e8ac4886ae02d0824264462112ae846028a7283b42a19082264850cea864207530932cc20190a293212eca864027968c42bb2189022816130ae8460289250c4ab209181b1124f0ca824066c648cbab218902228e0eb0c8460287a30bacb211881aa0a4ed2a824065f628cab4211881bf8690ace8460259c18e0342450a22446401e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca26a86aa62c488446228008eb120426f37483c32a09183c1c24f0ca84620e5108c9112302a1230621443801e069) h2k4Z)
 (h2k4U 0x3aaa32a38a911b1319a09188043b22989033ee030eac86204ce310cbb229810b3da230ec8a6240b4a60cbb2a189030c9510eac86204a4250c3b2298092c6123424850c304a42483801e0e8) (h2k4N h2k4Z
 (h2k4U 0x8a6ec4c2ca84a622684010ec8a4603034624ba32990840d15140c9111428c1282922303801e04a) h2k4Z)))))
 (h2k4U 0x80f040ca68284aec60eca4aec86264212e8b064201ab304ba42990806aca0e90ca6240157213a4329881055c8308aec62401a911422bb188106a44308ace62401a909422b3988106a422c8eb064201aad0323c2990806ab21308ca6240156c14c2329881055b032a8ec62401a8914aa3b188106a2432a8ce62401a8894aa33988106a222eca92206419c703b2ca08190671a112ca864201846244b2a189005f18512ca8620417c60cba42990805c9490e92a62400e05143a4a98810381432e8b064201724a43a2c98900381250e8b262040e048b23c2990805c8c8c8f2a62400e031323ca98810380c2c8eb064201722a323ac98900380a4c8eb262040e028e09442901c01e425) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x292230909822b29319980a920832c3a19082ab250cb0e86420bd69232c3a190832c9910eca86420d3e2c43b2a1908352071a054108b02891283101e0a8) h2k4Z)
 (h2k4U 0xac8806c0c68aa84ee6ea42644220af308642097588432ba19009fde030cea864206bb08c2b3a190825ca450cae864206f490c33a299081e42250eca864206de88c232b990825c1c12ad08602496e682bc3219081ac182d2b0864026fe50a433a918825a128f2a8c640262e48ab43a189022f8c4ad0e864206ec30a343a989025b0a4ad28e64026d828d0524448c42881c01e227) (h2k4N h2k4Z
 (h2k4U 0x26a6ecc680a488a804a42620ead082460f868a2c33a10983e2930ad0e84260f802c68150422c0a50620c21901e069) h2k4Z))
 (h2k4U 0x8a2cca2806eac0a484c846642210a8ec62045e980cc33a189017aca0ad2e860245e720baa341890179c24ad08e64205ead044b239881179b0328b0c64205e692243ca9810979944d2e9062405e8492bcc2190817a0c8cf0b264025e62a509142848c1901881e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa6c84ac2c6882c8a24246010eca84260e4c9143b229908392a30f0ca84260e3a5150920c5109302a21903801e069) h2k4Z)
 (h2k4U 0x28221bb32b992a329a190890804232b99082f870130c8a6402b034143aa319082a4b032e8ca6204bde90c3b2a19082b4984f0ca82604b8460c3aa31900add9312245108a90891483801e0e8) (h2k4N h2k4Z
 (h2k4U 0xcc6a08a0288a2a4684642112ca86240ffac133c2a1900bff0a980d0921450a4248609301901e04a) h2k4Z)))
 (h2k4U 0x4012b21b8aa21b2bb2b921219188802a3b49900919e2130ca8642046581234ba810990fd808cf2a402643f504c32289180c0511308ca4260301423c22b10980d5488f08ac462035b213c22b09180cd482f0a8c2460355143c2a319080d6c44f0a8c426033510c3b2a09900c6c310eac8624031b0a43b2a1908098c22f0c8a264042a623c232989010a950c0a90921243801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b38a02312a19b2892918990802b4c21908374f01128ca6402c118144a3299083046032eca86402c11414bb2a1908304502f08ca6420dd1113c2329900b74442f0a8c6402c10c13c2a319083043032ea8c6420dd0894baa31900b7422312ca86420dd06144b2a1900b7418322430a4248541283801e1a8) h2k4Z)
 (h2k4U 0x280aa331281a30a39a9a1091883c32a1081a91482f0ca80462a1908ac4a3081928fa612eac860429fe88c3a4a918828d8698150914310a21422901e0a8) (h2k4N h2k4Z
 (h2k4U 0x2930a22b2b21932980910a183ab421180bf2242af0c86420fc8617013029089148488a81c01e049) h2k4Z))
 (h2k4U 0x33a82191022823930b232898a9183a44b018920b640f28ac624081b8222cb40189213d80f0a8c26405c52243aa31098198482f08ca26405ab1243a2b1098196c430eca864206929243b2a19081d3a450eac8642084c61424c0a90541283801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30200aa3011bab218aa119082cb42190839b142ed2906420e6c28abc4b10983bf864f2d086204f0418e0341430a1250641283201e089) h2k4Z)
 (h2k4U 0xe0c8cca086eac68c4648a264210eca86420cd7114bb229180b35a232eca86420c225443b229180b0892940c890c304a42483801e088) (h2k4N h2k4Z
 (h2k4U 0xa08c0ae62cc424684268a10eac8640303490c3aa3118841092940c9112424c12888c1503801e04a) h2k4Z))))
 (h2k4U 0x4ce8a08cea6a86e268e4d0a4622400e90ac642031fc03ca3289180c6e032e8ac2064313424ba2b10980c35030ec8a642031d20b3acc00918ba340ed0b22604306c83c23298810a7b04f08ca6240238c0c3ab210980b2a452eca864022b490cbb2299080bd2310ea8c60422ea88bcb2a11880a5148f0ac8426028a513cab2188109d942f2c8a64202d24a3c2a318810ae92314424a21903801e246) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2810202a3b28b218b28a19189043b2a190836a6030eac86024abd10cbaa318812af2230eca86420da06443b2a190834b1830eca86042b0a50cbb229900ac2923414890c308a12503801e0e8) h2k4Z)
 (h2k4U 0x3932823022992a0933ab098a0918233ac80992745210eca864209a74443b22990824fc310eac846209aa924bb229188250a28f0ca8620494c60c3b2a19082229510eca846208a0523c2b21081a1d942f0c8a64207344c43b2a11881fa9290eca8620470048e0322444c12903801e187) (h2k4N h2k4Z
 (h2k4U 0x312b22b298228b11821089183c32a11883ce190f0ac84620f462c68150422c12504a0c21901e049) h2k4Z))
 (h2k4U 0xc806208e6e4ca6c8a82ec4a24260e8d0a620478fc04bab209019cad0530ca8426066140c3ab210189e34450ceb20426784c843aa318091a93092e8ca64027148a3c32a18811c59832eca846205944a43ab218901789250ec8a620459648c890c284909503801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8c4ac2a6c04868a864624210cea86402e8ea0c2cb21900ba6160d0a8e6024e9648c3aa31900b860a2ce8b06240e8a19605424430c3108a1843401e0a9) h2k4Z)
 (h2k4U 0x2caa026cc6ca8a6c8680444220caf084620c6ac0c3b2a09183182290eca86420c6c2a43b2a19083190719058108a90521243081e088) (h2k4N h2k4Z
 (h2k4U 0x3091b1082a1a81a289210843b2a190840c1319058108b04a4228520c21901e02a) h2k4Z)))
 (h2k4U 0x28411bb20a3329a122b9b093918880423b4990094ae2130ca864204f381232cc018914a5408f0d2062450b484c32a091813ad1130ca84260425423c22b0918130490f08ac246041d20bc2a310980ea448f0a8c462043b113c2a309180ebc430eca826403590c43b2a18900cac290eca8462035d0943b2a11880d04230eca842605008943ab211881489490ec8a62404ec4c43b2a118810a928c0a88941843801e266) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xcea0c4a06c2e8662a86422a8410eca86420daf10c3b22990836bc232eca82460da2914bb228918368a24f2ca84260da2513cb2290983689258251121302a41883801e0c8) h2k4Z)
 (h2k4U 0x22b8b032931a298a211189908032bca18902bc701128ca6240ae780cbb2a1900ab9d050e8ca6204aef10bc2a318092b9b0930a8c6420aee8a3cb2a1810abb98522430a4244541223801e0e8) (h2k4N h2k4Z
 (h2k4U 0x48c8ac640c4aea806222864130ca86402fe2c843b2a19083d0304cb0e86420fcec0bc32a11883e22250eac86420f88496815042294188308b01a01e0a9) h2k4Z))
 (h2k4U 0x2b193820211bab11b3b0a2089928422b49900a436210eca8640290b8122b3c9900a425210eca846209074143b2a19081d74250eca8642090508c3b2a1908173a250eca846208826143ab219082209450eac8642071c4c43b2a11881c71290eca864205b04949112302a22503801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xcaac8a62aa82c4246486200f2ca84620f2060cba3299083c2130f08ac4620e5248e0324424c1288941483801e069) h2k4Z)
 (h2k4U 0xce6c06a0868c84aac484242260f0ca86420d1d423c2a319083434292eca86240d1a943cb2298092d2982f2ca84620c48523cab218902c294380c9111304a21303801e0c8) (h2k4N h2k4Z
 (h2k4U 0x182032b112a1a91a0885112244508b04a0a508a1482c01e00b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLRRL : E19B.Tree :=
  h2k4N h2k4TLRRLL (h2k4U 0xd0e4822a86ec806a3040eca86eca46420b128e64200af902c4ba190802be210cea8642006b82433aa189001ae050cea8620406b80c2ca3990802bd410b2e864200af48343aa190801ad08d0ea8624006b41343aa188101ad02a8f0c642006b122a3c3189001ac44a8f0c620406b10aa3b4190801ac28a8ed0624006b092a3b4188101ac22b0c8e64200aeb02c33a190802baa10d2a8642006aa2434aa189001aa850d2a8620406aa0cba43190801aa492e90c624006a914ba43188101aa432e8d0642006a8a4ba34189001aa252e8d0620406a88c2b23990802b9c10ace864200ae68344aa190801a988d12a8624006a61344aa188101a982f290c642006a523ca43189001a944f290c620406a50bca34190801a928f28d0624006a493ca34188101a922a930c642006a322a4c3189001a8c4a930c620406a30aa4b4190801a8a8a92d0624006a292a4b4188101a8a3243101c01e584) h2k4TLRRLR

set_option maxRecDepth 100000 in
private def h2k4TLRRRL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc08a6a8a6428264642010ec8a624105d0949110b02a12508a188511303801e02b) h2k4Z)
 (h2k4U 0x32a2b1ab2211ba90a099109803a434809934d620f0a8c6420cbd0a4bb2a18902f2a430ec8a6420bd888bc32a118833114940c8514304a21303801e0a8) h2k4Z)
 (h2k4U 0x301aa281a2138b3398a3390891a832cc21900a52f00a90f264029498822c3c9900a3dd2130ac864208cd40c3b2a18811e74310eca8620475708b2c3c9908251b20f0ca820648cac23c2b20981235b052eca846207488a4bb2a18901ffa252eca862408bc5143ab21081a46142f0ca846207d64a4c32a189018312530ca8620466e48c8512282941903801e207) (h2k4N h2k4Z
 (h2k4U 0xc0a848ae6aca628622468400f2c8a6420f67413c32299083d9424f0a8c6420ec108c3b2a11883d5248f0ca86420f625148914302a1230641283801e0a9) h2k4Z))
 (h2k4U 0xaec8ea26c4aeca864028a86406242130ca86204544c843b2a19080e4b090eca86240392c132c3a1908126302acf0842603628a2b3c211880d8a24cb0e842603624a32c3a11880d8924cb30862045443832c3a19080e48c8cb0e862403923143b2a19081260c2f0ac842603622a3c2b211880d88a50eca842603621a43b2a11880d8865a054108a506401e206) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc0208ac2c8ee64a8a66244210cea86240e1f80ac33a1809382c432d08e6024e0a88d0524428c4284921821c01e069) h2k4Z)
 (h2k4U 0x2820203239a12b1aab1098990842b3a18902d6c452ca8e6204b5a88cab239810ad39c10cae86024b4e6843b2a11882b81890eb286204af650c32a498812cc122ead286240b303132ba498902bd8a5444830a304a42481c01e128) (h2k4N h2k4Z
 (h2k4U 0xe0caa2c8046a284a6864218150322450a4248511302881e00a) h2k4Z)))
 (h2k4U 0x12329aa3ba32c132329b9909890803a32c99080e96210eac846023a310c3b2a11880b9c290e8ac460230508cbb2a19080e8a852eac864022e68c4baa319080c1224f0ca846023a0624c2b219080e8150f0c8a640235e4c4c23291880d792941490c0a483801e166) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc048c26a8c4c8a2e646482a200cf12a6402db8d03b42c990836d3210eca86402daec143b2a19083673032eca84026d5290cbb22881934aa252ec8a4026b4888bcb2a0109b54942f2c8a0264d2a493cb228109ad21238251120c44a41883801e148) h2k4Z)
 (h2k4U 0x3393a2b131a891b283aa1882190832bc21098279b08caf0842609d8c0b3ac20918279a90ceb0824609d8a0bb42a18902561490aec864209665142bb20918256942f0ca826409583443ab211882598c50eac8426095a30e4160422891302a01e147) (h2k4N h2k4Z
 (h2k4U 0xc0a6c8a68a4c6848426422010eca86240fb8c14bb2298903e9a2512ca86420ec260bc2b218903d994530ac86042ec450e034248514290921303801e0a9) h2k4Z))
 (h2k4U 0x8026e4ccaca6848ac4886a4622012ea8c24607c382234ba90819ddd8090f2a02467b3504c2a309181b2d110ec8a42606912443b22891816a488f0a8c246061f20c3a3289181ce448f08ac24606f110c3ab219081d39910eca8642079a51424c0a84941283801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32b2a1a9bab11a109908a043b2a18903b53092eac84620ed29243a329810ba6931308ca6420e764a60540c8914290889443801e089) h2k4Z)
 (h2k4U 0xae402aea606c6c4ca862884420f0b286402c95283b42a19082f9c84f0ca86420a1309344aa19083252612cb086402be690cc2b21900a84a22d30a86420b682934c2a1900ab78a2f2b086420ade193cac21900ada0638450312304a21303401e148) (h2k4N h2k4Z
 (h2k4U 0xa28acac8a4c686040462212eb08624100250b2ba418904008a38151130428c8290921841c01e04a) h2k4Z))))
 (h2k4U 0x2843a0b11a13b32a1a2c0a9318b89900423cb098108464108ed226042118844b2a1908075e0912ca846201cd81243cb188108454090ed26204211484c32a1188075d1130ca864201cd4143a32990807c4850e8ca642020320c3b228990052c50f0c8a624014b1243b2299080534450ec8a642015b10c3b2a0990052c30f0ca8624014b0a43b2a19080534250eca8642015b08c3b2a118807f2490eca842601ea9143b22918807f2290ec8a42601ea893c32a190807f150f0ca824601ea513c322990807f130f0c8a24601ea49302a41883801e345) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x22b0312831ab0a0a391890a118233ac9018b5ed20f0ca86240c4b08c3b2a19083582490eca86420c668a3cb2a118835c948f0ca86240cde4c3cb2291882f51298148914302a41843801e0e8) h2k4Z)
 (h2k4U 0x62aeacac84646c2c68a844082020ea8d04620859093aa341180a1642328b0c4620858914a2c31180a162430ec8a46209a06243b2a19082041850eca8640281060c32a399081d41250ca8e640275048cab3a19081d40c52ace8640275030e0950490c42a01a01e167) (h2k4N h2k4Z
 (h2k4U 0xc0eeaa086cc8a8242a286640e8ad20264f9d8843ab219083924252eca86402e4888d0322450c1290921303801e069) h2k4Z))
 (h2k4U 0x3ab1ba03aa32298289b118a109042b3a19009af6030e8ac64026bb08bb4aa19009ae282ecb2864206b6913b2ca19009ad2432a90c60246b26834baa19009ac1832ce8a64026ae5834aba190819c944d0ae864205f250a43b298901a8124b2c8e640255248baca319081ab0a8cb28e640262c28a3b4a989018c0648ed2a64025e618d1121448c22303401e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa828cac2a86048860442a620acf084260e5cc0e4160422a1230511283201e029) h2k4Z)
 (h2k4U 0xa0caaec40c868ce8a286244620d2ea86240bd2984bab20901a92a430ea8c2406ba088ba34a89812fe9a10ec8a6240bf4383c32a0190acb0c2ed08a4260be6293b4229081a910a2f08ca4620b0e1a43ab20811a860638150322430c22905101e148) (h2k4N h2k4Z
 (h2k4U 0xa0a88ac486a446822624012ec8a6043014c0cbb229881402a83825052442291230621503801e04a) h2k4Z)))
 (h2k4U 0xea8046ca8c60c682ce4a2e8a224461092ce02644d1a03244a9881133e412e8ac046244d84244b381189335812e8ac0462401444ba2b011892dd090ea8c42602ad2443aa309900b1c88f0c8a426047520bc23290980e6c510e8ac26403d7123c23290980f3c42f0ac8642035aa43c2b21908130a84f0ca8642043a943c2b219080c6990f0ac864203fa6243b2a1188130131093028a1443801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca46caa8c0a6c28a860684224130ac80624dec324c23280993460c512a8c6024dec2c44a2b08193460a58854120b80941281881e088) h2k4Z)
 (h2k4U 0x12b3982b20b22129928a0999004a3b29900aa17012e8ac2640a1d40c3aa31881287304f2a8c4260a824944a2b0901aa09232143090a28641483801e0a8) (h2k4N h2k4Z
 (h2k4U 0x1b290ab031b1a2920190920843b2a1900bf3c250eca86420f2308c3b2a18903f30a2f0ac82640fcc18e815030492230641283101e089) h2k4Z))
 (h2k4U 0x3293a01a2b0219bb2ba8b09891204233c9810a216210eca8642087d8122b44989021d520f0ac8426073f0943b2a19081bbc230eac846208829243b2a19081a42290eca864205c4893c2b219081d6130f0ac846207384a48914302a41443801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2ba19322b11aa989892090044aa31810bca6090ec8a4620ea92243a3289183c5c450eac82640f2e8a422c0a8494190521243801e089) h2k4Z)
 (h2k4U 0x280b9b239aa311a2ab1120988044a32909833ce088b2ec4206ce16044a2b091830c510f0a8c4260b6d243c2a3091828ec88f0a8c2460ae720c3a328918325448f08ac2460c7110c3ab2190832899109302a1250511283801e128) (h2k4N h2k4Z
 (h2k4U 0xa8ca6c42ac82a464682010eca86402ffe60c3ab21900c0294380c9112424c1288941303801e04a) h2k4Z)))))
 (h2k4U 0x12e8c2a084ea086e4ec90708c46a62420ecb08642016f10bb2a4190805bc22ca90e064215ce032ba48190859b40caf280642166c843a329908055b110e8ca6204100c0abb248981051ac0aed282604146a83a432909804528508eca62040f6a0ba2c3189004c244ea90c60240e890ba2b4189004c224ea8d060240e888bab2488190519c0ead2820641466823c32918804518890eca60240f660a3ac3190804c148ae90c62040e850a3ab4190804c128ae8d062040e848aa3c311880398c88af0c42600e6312a3c318810338c2a8ed046200e62a22bb410980398a4a8ed062040ce28e09414901c01e3a5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6286280248684042618851120c48c0a90911c04a0a41c01e00c) h2k4Z)
 (h2k4U 0x8a2cca84c86862a6ac640204212cea84602bfca2433a29081b30a82d2ae84062bfc513423a9009b30942ad08e4602c902a2bc2310983418a4ea90c4620d061a32a439018b240658150930422c82506401e108) h2k4Z)
 (h2k4U 0x302a1a12bb21aa38ab38989099003a42c8109a57620f0ca8264094d8123c2c8091a575210eca8246094d423c32a11881b24290eca842606c9093c32a1890229250f0ca864208ca913c32a18901fe230f0ca8642072e8943b2a19082291510eca862408ca5243b2a19081fe1310eca8624072e4a49110b02a21843801e1c7) (h2k4N h2k4Z
 (h2k4U 0x9b3289aaa182b202111908843b2a19083c8b04cb0e86420f40c0e815042292230641283101e049) h2k4Z))
 (h2k4U 0xe82a0c84606ec6c8c84a84a62420f0a8c64205d78143b22918816ca890ec8a642059ea143a32990816ca510e8ca462059e913c2a31908160a30f08ac46205828a3c3229188174188f08ca64205d05449112422c09243801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x301a291aa3b1ab2090a2990049110b0291228521243801e009) h2k4Z)
 (h2k4U 0xa68cca6808a6cea4c42422680f0ca82640bcb8122bb488192f2520f0ac84260a8d093c32a18902cd2510eca86420bc69143b2a18902c513124442c0a28611483801e0c8) (h2k4N h2k4Z
 (h2k4U 0x292b022a9b220990a18903c32a19083fb951224430c302a4244611283801e02a) h2k4Z)))
 (h2k4U 0xa0ed04828ce8ca6c8ea4646a24620108f2a240644f9044b229900907e0912c8a46023ad81243ca9081913d4130c8a460241f444c32299008eb5050ec8a426045b2143a3298900a7c50f08ca264029f1243a3290980904450eca846203909243b2a18900d0244f0ac8426042c8a3c2b211880eba24f0ca86420390543c32a09900d01450eac8246042c4c43ab219080eb92508b02a41883801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28b2bb1a190b032a219018a09032c3a1908350b04ecb086420dccc0b43aa189036fa490ace82640dc8643b2c21188336185a054108a304a0c21901e0a8) h2k4Z)
 (h2k4U 0x8204a602c8aa86c6e6a4824210f28a6240a2918342ba1900a89c430eac86402a0708cc3229890284a2512c8a6240a24493b2ca18812888c2ce90a6240a1a193b24a98812850638450921302921502c01e108) (h2k4N h2k4Z
 (h2k4U 0x122b2031a8932a09b11a108343aa09813994250cea86420fc4297013028891230641281881e049) h2k4Z))
 (h2k4U 0xc06a8e28e6aa8c48ce6ac442260108b2e062483f9044aa309181cce1112a8c42606678223cc3098120f580f0a8c6240739243c2a3099016a4890ea8c24605a520bc22b09901c4c490e8ac24607d310c3b2a1908207a48f0ac864208308c424c0a84541283801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa08ace06e88a4ca8264642210ca8e6204efc88cb22b9900bbb9c0d2ae86024eb450c3ab21900bbe8e0aed086240e92312bb2411883ac0a8ae8d06204eca18d0920c5109304a42484c01e0e9) h2k4Z)
 (h2k4U 0xac608086e4a6cc24c8842246a10eca86420cc94143b2a19083021890eac86420bec5243ab219082979450eac86420c584c43ab219082eb125244430a302a12503801e0c8) (h2k4N h2k4Z
 (h2k4U 0xa0caa6c6a8244286264801308ca460304290c4b2299084109858150324448a2230541283801e04a) h2k4Z))))
 (h2k4U 0x2838a02b21b43a29b03c0a191189083cb2291880b550330ae846202d3283b42a19008b4482b0e8c26402cf092c3a319080b3422cb08e64202cad04c32291808b2302cf0a864022c6984c3b209180a124530ea8462023290cc3a3091809fa2530e8c462026e88bcb2a19008b114312c8a20642c23832cba11880b00c8cb2e846022be30baca3118088f8a2c930a42602bc192344b990089a06382450a41844a01e266) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8c642c8a68a8608cc40a4642210eca86402d890943b2a1908316c230eca86420d9ac143b2a1908366302eb0c86420d8c28abb421188363063a054092230641283101e0c8) h2k4Z)
 (h2k4U 0xc2aac0286e846ca6eca884062240cb0e82460842c432c3a1890211b08b0ce826409e0c0b3c2a09901e2a50cf0a864209889143b2a1890256a310ace824609366442b3a189026e1890eca864209d82c68150422490c21a01e127) (h2k4N h2k4Z
 (h2k4U 0xa0e068c44a2cac28264264810eca84602ec660c3ab219083db9510eac86402e3a50c3b2291883e99290ea8c4602f2848e03224450c304a42483801e0a9) h2k4Z))
 (h2k4U 0x2902382029a3b2c33928b098992023b4480991ddd210eca862407754143aa318901da4250ec8a642077308c3ab211881d92490eca864207706443b2a19081ce1490eca864206e25143b2a19081b09290eca864205604948914302a12303801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4ca06caa6884c64682284200e90ac6402e87c04c2a319083a15030ec8a6402e70c14bb2a190839f244f2a8c6204e7a48c9112424a0a30621503801e0a9) h2k4Z)
 (h2k4U 0x1a8320322b219b9b1a908909204a3b29180b157012e8ac2640af540bc2329188314c490ea8c6204af4c14c3229900b14a90f2a8c4260b844944a2b0901ae11232143090a28621503801e0e8) (h2k4N h2k4Z
 (h2k4U 0xa68a08aacca82462442610ea8c64210288c3c2b2118840a14920c510a302a2244641243801e04a) h2k4Z)))
 (h2k4U 0xc208a08ac4a06e682aed06c2642840f0c8a062449f223caa300990f8c84f08ca062449f123ca2b00990f8c44f0a8c06245130a3caa3009914242530c8a602449ea444aa308190f8a85308ca602449e9444a2b08190f8a4530a8c60245128c44aa30819142224f2c8a20644fc613ca32881913f14580d10c21223801e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8c64aa8cec280a6c6a2046824130c8a6420d4b124bb2a190835044530ca84620e0110c4b22909837f86588580d0282488d02a01e088) h2k4Z)
 (h2k4U 0xa2c68c4aa8e4c8ae86244260ceb306402abad033ac499082aeb210eca86402a72c143b22990829cb030eca84206ab090c3b2290982ac224f0ca82406ab050bc32289182ac1258251111422a41883801e108) (h2k4N h2k4Z
 (h2k4U 0x2b102123a9ba31aa18989080423b299083f8700f28ca2640fb180cbb2298903da5030eca86420f68c0cbb2a18903f61452eac86420f0e50c3b2299083f61290ea8c6240f0e48c8914424a12488c1903801e109) h2k4Z))
 (h2k4U 0xa60e40e8086c2aac8c2a6284624090eb264028e94843b2a1908239d04f0ac862408c5113c32a1908239430f0ca86240663094c32a190822724530ca864207ee8944b2a1890226984f2ca864028e260c4b2a1890161124f2ca864026cc48e0322308a41503801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4a28caac60ac6a66084282410eca86420f462968150422c1230620c21a01e029) h2k4Z)
 (h2k4U 0x68c86a86cc684a6c4a40220420d0e8a4260d07094bc2a1188341a48f2c8a4602be04a34ba29081ad01230d2a84062be03143caa1009ad00c380d4122304a81901c01e0c8) (h2k4N h2k4Z
 (h2k4U 0xe8a4c86a84a62640064221128ca64210505144a329900c11943092ac462105029424ab1180c118a38150924460e02508a1303201e08a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLRRRR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x320a1b1229a82010990824bc31098418064ad2e8640305418e03414a114340a1230641283201e04b) h2k4Z)
 (h2k4U 0x302292029b3b12a8b18a109183ab448099350b210ec8a6420d30c14bb2a1810b4aa832ea8c6240a48894bb229908290222f2ca84260cae513cb2290982ec1258250321430941883801e0e8) h2k4Z)
 (h2k4U 0x6a40ce8c08a0826ea2ca62246480e92d0206495fa03ca2b0918231611128ca426088b82244bb1018a57580f0a8c62406c3243c2a309901604890ea8c24606c120bc2328990229c490e8ac24608cd10c3b2a19081d3a910eca864207e0a243ab21908247a310eca8642095661424c0a44541283801e1a7) (h2k4N h2k4Z
 (h2k4U 0xaac486ca0ed02e2648846210cea86420f6e583c2b218813b39432e8ac6240e9c48cbab219083dd8e12ace86420ecc30cbb2291883d78a90cea86204f0228c3ab218903ae8652cae86240e0618e03414490c308a12506401e129) h2k4Z))
 (h2k4U 0x282281031a31aba0b9ab91908a10433aa0990163484d0ea86024582984ab3a188115c242ed0a8046258a583c32a090196214330a8c64025864c43b2a18811610e12b0c8462057c313ac32190095b8c32d08a4620562294322b91809548692cae842605501960914422c12906201e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe0ac2a6caa84c464842862012e8ac6420e35813c22b190838c4230eac86420e289149112302a2230541243801e069) h2k4Z)
 (h2k4U 0xc040cec08a2662b04e26848240f12c80264b89183b2c209902e1c42b0d282064b88a84b42a18902e1a832f08a4620b662a33a4299082d98718150924310921223101e0c8) (h2k4N h2k4Z
 (h2k4U 0x21ab2122b10aa1191888043b2a11883fc1298148312430c0a88941843801e02a) h2k4Z)))
 (h2k4U 0x2b13a01b923282191b30baab098920322cc0811901e40f0a8c40623a3823c2a310188f760490b2e2046431503c2a310189095090eac8462025b1243ab219080b84450ec8a6420396a243b2299080f42850ec8a642034a9443b22990809c2490ec8a62402809143b22990810da310ec8a64204348a43b2299081059890ec8a642040e543c32299080be14924422c09243801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2a0b3b2902122b1ab990a19083a42c8190b71e20f28ca6024cdf823c2329809368604f0ac86042dcb423c2329908298c28f08ca6240c1f0943b2a190831c2890eca86420d86a143b2a19082c12290eca86240bc08943b2a190833c18924442c0a50511303801e168) h2k4Z)
 (h2k4U 0x32a11bbb2a28bb031a91a08219082c33a0901a6fc24f0ac8462094f08c3ab21188272148f0ca8604292050a33ca8190a7d0e10cea846209543243b2a189024b8c50cea8620493230c33aa189027c0a50cea862049ec28c3ab2109826c8650eac8642095018e4160304a42284c01e187) (h2k4N h2k4Z
 (h2k4U 0xeaa8c4a8286cca82064406210eac86240f4a514aba318903d28a50ce8a6402f181c422b391883960650ace84206f9218e054849112310b02286081e0a9) h2k4Z))
 (h2k4U 0xa08c440c68c6a6eacea468422208b12c0246806c83c32a09811ff30290b2c24067dca83b42a0990189a84ed0a826046faa0c33a2918817f2250cea8642080258342ba18811fe942f0a8c64207f64c43b2a19009fb8e0cb0e862406203132c3a18811bc8c2ed08a6420646293a2c311809ae868ca90e42605fa196094149108a506201e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa6c08c0aa66cc4a842624280a8ed20462eeb884bb2a1018b9822530ca86240ee46150920c44c0a88941303801e069) h2k4Z)
 (h2k4U 0x1b292a32ba2992389a089910023ac48118b2e5212ec8a6420bd54143b2298903034250ec8a6420c0908c3b2a19083249510eca86420baa5143b2a190829612524448c0a848c1883801e0e8) (h2k4N h2k4Z
 (h2k4U 0x29a1a8929b2a0192120808434aa00994010a30e92a62410021c4bab219083fd8638851122444c0a90921c04901e06a) h2k4Z))))
 (h2k4U 0xe8ac20ac488c4eaac860e62c86464220b0ce820641a50a3ab421081854c24ead08426015308c33aa189007ca850cea862041f2a0c32ba11880682490cae8426015091432ba1081854242ae92c206422a582c3b2190806f950b0ce82460162512c33a0901858942d0ea826401d449343aa0981075122cf0a826401ec2933c2a098107b0a2b0ec846201a61a42b3a10980550650ace8420615418f01302306201e265) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8ac2482a486a6ac86860c42420f0ca84602d412143b22990835048390520e0224508c82c01e048) h2k4Z)
 (h2k4U 0xc86ea08a2a50c686eea2c4264200eb30846209bdc03243c918826b621128ca624091f80a2c3c918826a5212eca864208a740c3b2a118825ec290eca8462069d08b2c3c990826d3210eac862048d8c143b2a18902203032eca82640984894bb2a19081bf2232eac862409c4513c32a1900a2f14330ca864209744c43b2a19081959250eca8640264848c8514290921883801e227) (h2k4N h2k4Z
 (h2k4U 0xca08606aecc4ca28a64422810eac86402e4c90c3b2291883922290ec8a6402e2a88d03224450c304a41483801e069) h2k4Z))
 (h2k4U 0x8eca40a6c486ca8ae86c46224200e92ca6204709c03caa309019c0e0530ac860426f14243ab211881be448b0ed204626eac83c2a3189017c3032e8ac604266a894bb2290099902232eca8624070a643c32a19009b692912ca840265e248c830c288941443801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x322902b21b328209890aa1182b43a0990399302b0ce86240e64a0e4160422891484c0d02a01e049) h2k4Z)
 (h2k4U 0x2a1ba902301ba31b298a10908432ba190830da450ace86402b5a90c2b23989030f2252ca8e6420c1c704ab421810b0b1a0d0ea86402b0060b3ac219082be144ceb086402ad850b3a2c190830a124caf086402b7c30b2ba41900b058a94448512422c22901c01e168) (h2k4N h2k4Z
 (h2k4U 0x3302b2282999099221908844b2a1900c09982f2c8a640300e48c34aa1180c038c32a8ec642100c1943b2299083ff06380d0921430c1290921502a01e0aa) h2k4Z)))
 (h2k4U 0xe48e48c26ac2a8a46e0a8c6c0624210ace84620488c442b3a19081223090eca86420496c0cab42190093ea60ead086420306943ab4211880c1a48f0ca8642047c90bc2b21188111230f0ac864204448a42b3a11881081910ace864204206243ab2190812b982f0ac846204f62c3c2b2190813d8a90eca846204f81c43b2a190813e069a0541089243101e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8ca50e620a2a8cac8684242608aed20264df9484c32a1908336d050e8ca6420d092143a3299083204830ec8a2640dbb1443b2289902fec42f0ca84260d0b0a3c2b211882ee424f0ca82640b9b08c3aa3109837d124c0a8891230641483801e148) h2k4Z)
 (h2k4U 0x29b9032a338aa3229a081191883c32a19082a72510eca86420aae8c43b2a19082ab0a5a054108b04640c21a01e068) (h2k4N h2k4Z
 (h2k4U 0x231b890292ab2328a11990822bcb09813f554130a8c4260f6f4243aa309183dfc88f0a8c2460f8f20c3a2b10983d54510e8ac2460e43123c22b09183c5c430eac84620fb052424c0a9091228611303801e109) h2k4Z))
 (h2k4U 0x28b21329a3aa820b311a181891082b43a00991ddc30aed0820467610a342ba1809227950d0ae8062488432433aa109821e0c4d0ea806428ae2a64160308a41241881e0c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x222b2a0a12a99b101891180842b3a11883cea42b08ec4620f1a4a3c32a1188395922ed0a86420e8028e214149112310a21c01901e089) h2k4Z)
 (h2k4U 0xa6260ae04ca8acce68642482128ace4620cd47042b3a09813321a10eca86420bf860c33aa00993321610cae82640bf850c3ab2189030d9310eac86024cc83842bb210982fe0c30cea82460c362942b3a118830d8694148914422c22909101e148) (h2k4N h2k4Z
 (h2k4U 0xc806aac482a6ac448226180d0522430c2284941823801e00a) h2k4Z)))))
 (h2k4U 0x682aceeca8684ca24ca62ae49042600912ae20461dd60242cb88118775410eca862401db4443b2a0990076d08f2a8c620412b243caa3098104ac88f0c8a206418b213ca2b188104ac50f28ac260412b123c2328819062c44f0a8c40261cf0c3c2a30109873c28f0a8c20641d90944aa3188106da9112a8c26041b6a244a2b188106da51128ac26041b69244aa31881075a3112a8c26041d68a3cb22988106f190f2c8a26041bc623ca32988106f150f28ca26041bc52602c11223801e2e5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2ac80a4c088a70e6486464220b0f286420d5f8843b2a19083576030cea86240bf908cbb2a09902fe2230cea86240d4e583cb2a118831b9292eca82640d4e38434aa190831b8b10eca84260c261943b2a19082e28634148914310a12486081e148) h2k4Z)
 (h2k4U 0x28328202339930a328a12990891823b4c00992625410eca864028f54143a32989024fc450ec8a6240944a14ba2b1890250a250eca86420978643c3229890206984f0c8a620481860bc23298901b3944f08ca62046cc50bc2a318901f9124f0a8c620498248e0322430c22503801e187) (h2k4N h2k4Z
 (h2k4U 0x23282b11aa2b3121189889002b4c21900be470112ac86240f8f80ab43c8118be2b210eac86402ec0c143b2a19083c3a250eac86402f0c88bc32a19083de928f0ca86420e7a4948911430a4248609503801e109) h2k4Z))
 (h2k4U 0x3382a2820b212a39b39a9119908842a3b190818de050a8ec642063580cb423990818cd40b2c8e6420631412cb23990815cd02ec92a642056710ac33a190818caa10d2e86420630a1434ba190815ca8308cb2642056688a42cb990818b14290ad2642062e48bac4b190818b8c2cb0f2642062c28c890c308941901901e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x33833a32a009298a91a118844aa39180b954c0cb0e82046e54c861140c24a1248621502881e049) h2k4Z)
 (h2k4U 0x301a8aa1ab22309393121188802433c88192fc5210e8ca6420bef424ba329900af35050e8ca4260bed0943b2a18902e99890eca86420b886143b2a190828f92524442c0a448a1503801e0e8) (h2k4N h2k4Z
 (h2k4U 0x2b201229a2a91908a190803a4329890400f012eac86240ff340c3b229810c00123224450c28294224641483801e06a) h2k4Z)))
 (h2k4U 0xeaa086e0c848cea2a62c8466244212f08a642047f1842a3b1180904c4308ace640241308b22bc190811fb812eca84602412c0cb3a29900904a8308cae640247a704323a918091e9a10ce8a64202a661433a299080a91832ae8c640247a584323a918811c1490c8ea6420352514323a99080d41430ea8c46204784943aa311880cc9232eac8460247a3842bb2190811e0c50aec8642033230c232b990811c0b108cae4620352294232b91880d40a328ace64202a6194a2b399080a906381511222508a01e306) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2ba0320a2931a9b209109990803a4329908378f00f28ca2640dbb80cbb2a1908332d02ceb120246de0c843b2a1900b07b050eca86420c20c0c3b229890376a250eca86420c7888bc32a18903779450eac86420c7a50bc32299083741290eca86420b80493c32299082df923214490c288941903801e1a8) h2k4Z)
 (h2k4U 0x302a1a909b2a2a311b10a1890043aa31908297c230eca86420a586243b2a190829415124448c0a848c1243801e068) (h2k4N h2k4Z
 (h2k4U 0xac264caca8024a6082686420caf084620f8908c3b2a18813f30c2f0ac82604fc418e815030292230641282901e069) h2k4Z))
 (h2k4U 0xea80682cae486cae286ca4624200cb0e8642085bc032c3c8990212320f0ca8206459ec243ab20981167b050eca82640730c0c3b2a19081a72890eca86204756a0c3b2a19081c52290eac862407d4893c2b218901a7144f0ac8602475650bc32a19081f5128f0ac862407144948512422941903801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc68aa28aec48ca4246862012e8ac6042f098244ab21810b8d508f08ac6420ee70a3c32a19083af2490eca86420f166249110b02a1230541243801e0a9) h2k4Z)
 (h2k4U 0xe08c4a886ca2e2a8ec642264010eca86420c20a243a2b19083262290e8ac6240c56893c2b21890308144f0a8c6420c564a3c2a31890326125214490c302941903801e0c8) (h2k4N h2k4Z
 (h2k4U 0x3b28229a2b099920991080423b29908411f012eac8462101f40c3b2a1900c07b04f28ca6421038494c2a31900c0e123224450c28294228641483801e0aa) h2k4Z))))
 (h2k4U 0xe80ac0a6c2c48a0c64e46ae846822130a8e4620349304c2ba11880d24a0ed0a8460234720bb42a189009fc44cf0a8642024910bb422989009fc24cf08a642024908b2c2391880d2340cb0e84620348c84c32a11808d1b0330ca8624027e914c3aa190809224330c8a624027e894c3a2990809222312ea846202be50c4ba291880af922cf2a846202be30b3ca291880af8a382510a41841a01e246) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x80ca4e6c46a6ee284822a68400e8d304620d9f9023b4c1908367d410ea8c4260d8f20c3a2b189028a450f08ac2640a291243a2b109828b4430eca84620d38913c32a190834e14509302a2230641283801e108) h2k4Z)
 (h2k4U 0x2131ab8aaa30299332ba1809a1084bb2a1890266c512eca8264099b124c32a1098268c450eac840269383443ab20109a4e0c8f0ac820649c0313c22b188127a0b0f08ac26049e82a62160340a09241881e107) (h2k4N h2k4Z
 (h2k4U 0x32a32b892ba1a1921891188043b2a19083bd9830eca86204ed450cbb2299083dd9310ea8c6042e3848e034148914308a42243801e089) h2k4Z))
 (h2k4U 0x2b1a3b1a0a8229b3929390918a04233c98811eb620f28ca604275f823c23298109eae04f0ac860247a9423c22b19081dcc290eca8642061ea243b2a19081cb2850eca8642060e9243b2a1908197a450eca864206b28c43b2a190815a2290eca864207a66249110b02541243801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x283201b31a229ab9a10891084b2ba0118bada450d2a80462ea8583c2a318093a5930cea900426eb228e1142443093028a1843401e089) h2k4Z)
 (h2k4U 0x60a0aca8e64ec8ce686424220d2ea82460c66984bab218812c7a430ec8a6402ba088ba34a9180b201a0f0c8a0624b1e48c3b229810b1f0e0f0ca82640c76323c322891830a8a50e8ca6240af81c43a329810ab28638151120c28c22905101e148) (h2k4N h2k4Z
 (h2k4U 0xa080ca6c4aa484264262812e8ac6043034893c32298904081854249111422c0a88941303801e04a) h2k4Z)))
 (h2k4U 0x4c2a6ac83092aec6e842e46864200e92ca6420537c03242c990814d620f2ca86402533813cb2a190814ce028aed26420517484bb2a19008fad052eca864203eb40c3ab219080fb4250eac864023ed08c2b3c9908145b210eac864023eac143ab219080fab032eca864203ec894bb2a19008fb2232eca864203f6614bb2a19008fd9830eac864203f65143ab219008fd9432eca864204944c43b2a11881251290eca864203864943b2a19008e192322450a42483801e2c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa8ccea4684c28c6a6440628a219052124308a81c01901e008) h2k4Z)
 (h2k4U 0x8c6a60a8ca0ecc486286442210cae86204a9490c2b2389812c72232ca906024b14704ab420190ac09a0d0ae82640b0e5232bc218902be8c2cae906240aea2c32ba409182b28a340c8514428c42881901e108) (h2k4N h2k4Z
 (h2k4U 0x2b91a8ab9b232a180a12190843b2a19083f89250eca86420fb448e2160450d0288310b01a01e049) h2k4Z))
 (h2k4U 0xa0824ecc8a86c2c6ca4a862464012ea8c264092d8422cc3188124ad808f12c6024929504baa301189b55110ec8a42605c52443b2289901d8c88f0a8c426072d20c3a3290981b8c50f08ac42608c310c3b2a11882472310eac864207e06443b2a19082079510eca8642092651424c0a84921283801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2839b1232a120aa8a0919900232cb9180bd254130a8c4062e3b423c32291883b8c88f08ca6420ebd143c23289903874490eac84620f2e52422c0a9091228611303801e0c9) h2k4Z)
 (h2k4U 0x3329a821823a9a33b12190908834ac20189348aa10a8ec6240cee8c4abb21908345160d0ae84206b5c50bc2a3091830f124f0a8c2406a9448bc32a18903430e0cb0e84620c763232c3a1009acb8c30ce8a0246afc28bb2c218812be86380c8514428c22446401e168) (h2k4N h2k4Z
 (h2k4U 0xeca0286aa864284462112ca8624105229609414830c302a4244621501a01e02b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TLRRR : E19B.Tree :=
  h2k4N h2k4TLRRRL (h2k4U 0xe2c48a6c8a642e6a2844ce6aeac864002090b2c42060c144242cb090183050890b2c20460c141242cb108182dd028b12c42060c12422c4b09018304888b12c20460c12122c4b108182dc828caf262040a70c232bc8981029c288caf220640a7093c2cb1081830310f0b2c24060c0c23c2cb0811830304f0b2c42060b6c0bac4b1081830290eb12c24060c0a23ac4b0811830284eb12c42060b6a0c32bc9881029a310caf226040a68a432bc8819029a24b092e62040a6542c24b8981029948b092e20640a6512a44b98810298d0a912e26040a6322a44b88190298c5901a01881e384) h2k4TLRRRR

set_option maxRecDepth 100000 in
private def h2k4TLRR : E19B.Tree :=
  h2k4N h2k4TLRRL (h2k4U 0xce708e68ac840ca60ae64d0a824e30422130a8e264008d304c2ba09900234a0ed0a8204608b20bcc3290098224610eac8462007512432ba10098174430ea8c46200750a432a39009817422cb08e624008cd032c3a189002332130ca8024608ac0a44b281098222612aec86420074944ab3a01098172432ae8c64200748c4ab238109817222eca926402086703b2ca19008219a130ca824600846134baa0811820983092ca02460785843ab2118801b148f0ac8426004c5144ab209018129430ea8c462006c4a3c2a3109801312512a8c240604a48bca32881181e0e12aec8642006c344ac3209180130c4eb2c8420604a30caba3190801b0b12b08c246004c293aca310818128a328aec64200461c42a3b11880118690eca842600621943b2a190081106381510a201e4c4) h2k4TLRRR

set_option maxRecDepth 100000 in
private def h2k4TLR : E19B.Tree :=
  h2k4N h2k4TLRL (h2k4U 0x341ab9399023432921824128b9aa31438884ac23990800d5412b0e86420035483c32a1908006d04f0ca8640201b40cc2a3990800d4c130ae86420035283b42a1908006c84ed0a8640201b20cc3b2881900cc610cae84620017123b2c21098005444ecb08420601510c32a39188005c28eca904260015093b2a41081805422cb08e6420034d032c3a190800d32130ca8642001ac14c32a1900806b02d0a8e6420034b0342ba190800d2a12d0a8642001aa14b42a1900806a8290eca2064032984b2ba1188005a492cb084260014914b2c210818052432ca8e46200168a4b2a410980052252ca90420601488ba4b2809900c960b30e86420016542cbc20918005144b2f08240601450acc239908005930b2e902460014492cba40901805122f28ca0264032382c4ba19080058d0af3082460014312bcc209018050c2b128e64200162c2bca409180050a4af290240601428baa4b190800a07090f2c46200281a32a4c109800c064ca930420603018e106201e603) h2k4TLRR

set_option maxRecDepth 100000 in
private def h2k4TL : E19B.Tree :=
  h2k4N h2k4TLL (h2k4U 0x8c20eb064070c42ea8ea6430410acec8a86420ed2a8642000fc03cb2a1908003e80d308a642000d9034c2a19080036210a8ec620400b8442a3b0981002e090a8ec206400b813aa4b10818026032eca8642000f604b42299080035412d0a8642000d482c23b1881002d10b08ec260400b422c23b0819002d04ae92c420600940cc32299080034c130ca8642000d282a43b1881002c90a90ec260400b222a43b0819002c84a8f2c420600920b2a4b9881001c50ca92e26040071232a4b8819001c44ca8f262040070c32a3c8981001c28ca8f220640070943b2a1908003b80ed08a642000cd03b42a1908003321308ec620400ac44c23b0981002b09308ec206400ac143a4b1081802302f0c8a642000cb03c32a19080032a1290ec620400aa44a43b0981002a89290ec206400aa1423cb10818022830a92e62040069442a4b8981001a490a92e20640069142a3c9881001a310a8f226040068a42a3c8819001a250ec8a642000c7043b2a19080031a0930ec620400a6424c3b0981002988930ec206400a61243cb1081802182b092e6204006542c24b8981001948b092e2064006512c23c9881001930b08f226040064a2c23c8819001924a912e6204006342a44b89810018c8a912e2064006312a43c98810018b0a90f226040062a2a43c88190018a41881e802) h2k4TLR

set_option maxRecDepth 100000 in
private def h2k4TRLLLL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6ac048c668242a864200ad3086205055c048314428a12488c190511223801e02b) h2k4Z)
 (h2k4U 0x18093b2ab2a11b31b921208980422cb9081b4a64130a8c6420d2581234c2818934458130a8c6420b49423c32289902e24890ec8a2460d03213c232989031c450f08ca2640b35123c32a11882d898908b02a4228511303801e128) h2k4Z)
 (h2k4U 0x1ba328293a821bab2398b108a1903a34c009924de4108eb260249358843b2a1900a31442f0ca8642077d0c3c32a19009ccc232eca846028c8924bb2a1908234a452ec8a46027408a4bb2299081f9224f2c8a642092c4a50522302a41503801e147) (h2k4N h2k4Z
 (h2k4U 0x1188202aa239b2aa091990843caa10983d3864b08d20246f0418e0540c50a0a30611482a01e049) h2k4Z))
 (h2k4U 0x13b13b09ac1832ba29b22a210099084c2b2109814f320ad0e8264038cc42b43a18900e3308ad0e86420496c13b42a19081353032cea8420653ea8342ba0990101290d0ae86240404a2342ba190812ba84f0ca826404da8c3c32a1890136a290cea8264050454433aa18901411490eac826404c84c43ab218901321290eca842605382c43b2a091814e0a990581088c21901e226) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa832a9a903221a1909a10842b3a1900b814432ca8e4620e0c8a2b4c21900b828c2b2c906402e0818e0522430c0a50641482901e089) h2k4Z)
 (h2k4U 0xcea2ce6cc6a086ea462884420ed0a86402b2f20c3ab21081acb442b12c80624b2a983b2ca08192ca1a112ca82640b0e4a33ca28118ac98a32c90a6240ade1c3b24a89812a18638251109302a41443201e108) (h2k4N h2k4Z
 (h2k4U 0xa8cca46c280866a24608a420f2ca84260fe41964148482e0222508c82c01e029) h2k4Z)))
 (h2k4U 0xc0a0ca844a06c6e8af04682c684220ed0a86420369223b2c219080da448ce92a2460358a8433aa18090d3282cf28a246035898432ba18090d32430ca8e602434688bb24a89018d61a0d0ea8604234c613b4a289018d6160d0ae8604234c51342a398108d1924cb08e462023e2a32c23909808d0a4ad08e420623428b2a43918808f868ca90e4260234192b243908188d063815030c3083401e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4009a2b3819932b93221909288343aa0918368a610eca80264d5c90c3b2280992d82230cea84260da2583c32a0819357142f0c8a2064b6048bc32a1900b6b8e0ed0a82460dac293c32a18902e30710eca82640b8c1a43b2a19082958638450920c44c12886401e168) h2k4Z)
 (h2k4U 0x8c62a50ec0a6e6ea88ca48262408cb2e20469e750232bc8091a7652130c8a624093f424c32299081e1d050e8ca624091d2243a3298901f0482f0a8c2460957143c2a31908213444f0a8c426085110bc2b2109820bc28f0ac846207dd093c2b20990201c230eca862409ba5143aa3118826e9290ea8c624091249302a12488c1903801e1e7) (h2k4N h2k4Z
 (h2k4U 0x2b1820b1aa20aa98a119108033caa10983eb7010eca86420edac0c3b2299083c32310ea8c4062ed688bc32a11883c3148f0ac80462ed650c8314428a2244641243801e0c9) h2k4Z))
 (h2k4U 0x38228201ab0a11b2b11b898910a0242cb00919ee5410eca864207b74443b2289901ea2890eca864206666443b22918819f9890eca8620461860c3a3291881b2948f0ac8620458a50c3a2b19081cc930f0a8c42066f648e0321428c12503801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3302a9b0229992b18a12090843a3299083a9a432c8ae6420eb888b4a2b99083ae9290cae86240e9231342ba189039b0c2d0a8e6240e9428e1140c4909304a21901c01e0c9) h2k4Z)
 (h2k4U 0xceca8c68a86a4246e648422010eca86420c7d443c2a3190831cc310eac84062b94914bb2290982c6a24f0ca86042c44543c2b21018ac61458248510b02a41283801e0c8) (h2k4N h2k4Z
 (h2k4U 0x2b2a31aa990a119188a003c322990840dd0520c510a302a4244621303801e02a) h2k4Z))))
 (h2k4U 0xe6c08300846caa08ec48a46e8ea42620c92b064021dfa0322cc1900877e40e8cb264201e18843b2a1908074e050eca864201db80bc322810986dc88f0c8a026414f213c3228091867c82f08ca04261b7123c2328099053c44f08ca024619f10bc2a30109875c28f0a8c02641cd094c322900986da9130c8a206414ea14c3228811867a83308ca40261b6944c2328819053a45308ca204619e90cc2a31009875a3130a8c20641cc893cb228819078984f28ca20641e251510c21223801e2e5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa82ca4c068aa90ce464286420e90b24260d558822c3c98903565210eca84260c210943b2a19082fa4230eca84620c5e8a3c32a11883579490eca86420c5c4c3c32a11882ea92922450c0a90911843801e108) h2k4Z)
 (h2k4U 0x298a19abb1218ab30ab12210010843b2a1908262e050eca8640298b80c32ba118825f1490e8ca46208265143a329180a099430e8ac64209864943a2b1900a6192308eca462098631423b29180a618c30ac8e642097c2c423ab19082098a508eac640282628d1122460e02508a01e187) (h2k4N h2k4Z
 (h2k4U 0x229339b29a1a2b0990a090022bcb0109be254130a8c4602ec7413c32298903e3c90f08ca2640eab123c232909839d4450eca84620f2e51422c0a8494228621303801e0c9) h2k4Z))
 (h2k4U 0x32821982282133123218b09091a843a329180999e048b0d220646654843a329180998d050e8ac426059f093c32a1908198284f0ca8624065e9443b2a19081972450eca8642065a6143b2a1890196130f0ca864205764949110b028a1483801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x31a2b2229a9318a9080091a042bcb1180b95a42b12ec6420e566160540cc0c8290520a81c01e049) h2k4Z)
 (h2k4U 0xa0c08c60a84aca28c468442260f0ca86420bf580c3aa318812fcc230ec8a6402beea0c3b2a180928ba42f0ca86024b9450bc2a31900a9012342485143048a1903801e0c8) (h2k4N h2k4Z
 (h2k4U 0xa88a2a28a668206460442130ac8206500450c232b89904008a98452121448c22c0889901901e04a) h2k4Z)))
 (h2k4U 0x2822301383a991ba3239ab291908884c2a39908123cc0d0ea8460233b20c32ba19008cec42cb0e8642048cc843aa31098122b050eca86420336c0a44b280919212610e8ca4260478914b2ba19008ac2432ca8e46022b288c234a88119211a0f0c8a24604786134baa11808ac182d28ae64022b248c3b2a19081218e0cb0e864203ca3132c3a19008aa8c2cb08e462046a2a32c2399008a08a2ac90e642046a1c2b24391808a086382511092905201e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30ab00aba9b1229b21a011908843b2a0990341310caf086420dd6c0bc2b218903182310eac82640d888a43b2a19083458b10eca86420de62a43b2a19083448719058108a84521243081e0e8) h2k4Z)
 (h2k4U 0x3a80912b01a12a29aa1b0a190843b22990829a5050ea8c6420a6708c3ab21188298248f0ca84620a586143b2a190828394522450c0a90891283801e0a8) (h2k4N h2k4Z
 (h2k4U 0x229b2b328aa11a109b0a11843ab21018be1c28ad0e82640e5d08b3c2a0901bf30a2ceb082406fc218e815030292224621303401e089) h2k4Z))
 (h2k4U 0x3020aa2b9b1ba921a930a19108803a4b29908216f00f28ca264085580a43ca8118a0f54130ac860248134243b2a19009a3c490eca8620474910b43ac8190a0f320f0a8c6204812c14bb2298109a3a252ec8a602474888c3b2a19081c59492eca862407d65143b2299081f59292ec8a6240716494850c288941823801e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x280a3392b1a9b2a2119890802b42399083c6f00f2c8a6240e4380cbb2a190838a5030eca86420f06c0cbaa3189039f222f0ac86420e7a50c8512430a2250641243801e0c9) h2k4Z)
 (h2k4U 0xc8eeca464aa2608a68204862410aec86240c6ac442bb21890327b050eca84620cc68c43b2a1908333a250eca86420ce82c43b2a19083380719058108a82509283101e0c8) (h2k4N h2k4Z
 (h2k4U 0x309baa920232281209909843ab218904120659058108b02a1228521303081e02a) h2k4Z)))))
 (h2k4U 0x21ab4039aa8a1bb3142182a3bb1909084c3aa19080344610a8ec20460cf10c2a338819033c24ca90e20640d0e04bb2a1188033b092cea864200cea43b2a419080331c0ecb0864020cc68343aa1098032184d0e8a42060c860ca4328819033160ceb2826400ca5244a3a9009832942cea9226040ca4a44a2b9018832925308ca02640cc3832bca18900328d1092ea04260ca30b2ba498810328b1092ae04620ca294aa43981083207128b0e06420c81a511222448881e2c5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc048cc82aa26286464010ea8c42610624948514428c0a8891230641483801e02b) h2k4Z)
 (h2k4U 0xa28ac286cc84604ca660448220f0ac84620bf0a42bb42099032e2830eca86420bf0523ac32189032e1439058108b048a1303101e088) h2k4Z)
 (h2k4U 0x298b23a121b0a81ab2b2201099082bb420109a56c310cae82640924923c32a0118a2b984d0ea8042693460c32ba1881257950d0ae804628e05170130290891281881e0c7) (h2k4N h2k4Z
 (h2k4U 0x281831a0139baab1208a190832c2398903d74252b0e86420f5c9244b2299083de0e0eb3086240e6a30b2ca4190839a8a30a8ec6420e6e18e0322450a1230641444a01e0c9) h2k4Z))
 (h2k4U 0x2b1a122b30ba29a1b2a289189003c22b0990162e050e8ac246058b423c32a1908157284f0ca862405689443b2a189015da450eca8624055c6243b2a190815a150f0ca864205765249110b028a1243801e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xcaca4c88ac6a288466422010eca86240e39413c2b2189038d944f0ca84062e224960910c30c0a84941883801e069) h2k4Z)
 (h2k4U 0xae60c844ac688a4ca62846220108eca6402b9dc044ab218812e6e050eca86420b90c0c3a2b09812e6222f0c8a4602b7e6243ab21900ae114320c510a290921243801e0c8) (h2k4N h2k4Z
 (h2k4U 0x22864acec48a8c46a640038250321450c12828c1901a01e00a) h2k4Z)))
 (h2k4U 0xc48a4d06a8a086e2cae26ce622480c8b302064423903c2a3109810560890b2e206442f503c2a3109810a5090eac846202e31243ab21908102c430ec8a62403d6a43c2a310980e6a88f0a8c42602c6943c2a31098092a48f0a8c42602dc9143aa310980eca28f0a8c62403ea643c32290980ed188f0a8c62402d8543c2a3109809614921430c09243801e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc8aee8a6c4a6a262c2428640108eb20462dc9883cab21810b38e08f2ca86402abd813c32299082adc28f0a8c6240cd30943b2a1908348a850eca86420cf09443b2a19083302490eca86420b028a43b2a19082c522524442c0988511303801e148) h2k4Z)
 (h2k4U 0x29b8b1b22912b039a312a02099084c22b118827a491308ac6402961214c22b1908276c82f0a8c64209e8923c2a31180a58244f0a8c46209da90c3b2a190827c8c50eca864209f430e2150380488a81c01e107) (h2k4N h2k4Z
 (h2k4U 0x2312930a9b29a32182a0910862150482e0244488d02a01e009) h2k4Z))
 (h2k4U 0xc04a8e6ae86aca84c6c4824622012ec8a20468038123c4b18091fb5412ec8a0246615444c32a08191c0508f0c8a26407f92243a32990817d450f08ca24606c1113c2b21188201a250eac864207c85443ab209901891310eac862407024a422c0a90921843801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2322aa12129a3118189098083ab421081bbb242b08ec6420ea24c242b389813a0122af08c2640ed8296214248314304a41c01a01e089) h2k4Z)
 (h2k4U 0x2b9201b2820b312b2a1a0891183a2c49018b2fe210ec8a6402cbb08c3ab21180b26a490eca86420bae9143b22990829a2254148914302a41283801e0a8) (h2k4N h2k4Z
 (h2k4U 0xc286ac0a86ca064244a281a054108b0494188308b01a01e00a) h2k4Z))))
 (h2k4U 0x1329ba1b2b29219a290b992293b0088043b22990807de050ec8a64021f780ab43a1188071c48acf08426016d112b3c2108185b44330c8e64201c68c4bb24091805b2252ec90240616c88b4c22918807d984d308a46021f660c4aba1908071950f2b08246016c513cac2090185b142cb28e46201c62a32ca4109805b0a4cb290420616c28a2bcb1908087070f092c462021c1a343aa190808a064d0ea8640222818d2124308b001e285) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xcea6c8a0862cc6c2a62424480f0ac84602d0d8143b2a1900b435050eac86420c429143aa311883332290ea8c6420a92893c32a1188310984f08ac6420ccc4c3c22b11882a49252245108b02a41483801e108) h2k4Z)
 (h2k4U 0x8a406ecc6ae08a26e2cb02244680e92d024609d1a03244a8901a73e41128ac426095382244b39018a73580f28ac42609c7443c2a310981cec90f0a8c24606e52243aa310981fe482f08ac42608a7143c22b0990220c490e8ac42608a510c3b2a118820c2890eac846209caa13c2b21188247a48f0ac8642091c64424c0a30511283801e1e7) (h2k4N h2k4Z
 (h2k4U 0x322921b2b12b0a89891a100422bc8091be8e20f2ac86402e4d813c2b21188391c28f08ca6240e2d0943b2a19083b72850eca86420e748949110b0292188511303801e0c9) h2k4Z))
 (h2k4U 0x2bb201b8312a29b0b9b229a109082cc3a19081ca6210ace8642072780c3b229900963c230cae8640272490c3b2299081c8a250ec8a640272088c32a399081c79c12cae8640271c682c3b2189019c984b0ec8642055a60b42ba19009c694290cea6240710492ca339900979122caf28640271830bb422989018d8a4ed28a64025e828d1122444c22901c01e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28332032a9b212a0a19891082c3239900b9b422b30e86024e6a50acc23980938b922b12e86240e683150524448c4282891881c01e089) h2k4Z)
 (h2k4U 0x32a189b2a2b232911909218803caa31890311608f2c8a6420b51813c2a31188310c290eca86420b8ea13c32a18902bd248f0ca86420ad69143b2a190830b15124442c0a30621243801e0e8) (h2k4N h2k4Z
 (h2k4U 0x28101aa2ab21a1890a189043b2a190840ae050eac86421028893c2b2190840792920c490c302a2250641443801e06a) h2k4Z)))
 (h2k4U 0x2821bb4213aa410b22a119a89890802a43b1908140f00f2ca8642050180cc22b099010e502d0b2e20464f8d0342bc8091936b20f08ca206440ac23c22b09810b8304f08ca26402e2c0c3b2a189012b2450eac8602441890c3aa3118812b2290ea8c62403ec8943aa318810ef222f0ca8642047e623c32a18810c7182f0ca864204e25443b2a18900dd944f0ac8620436c50bc2a311880dd928f0a8c426048c493c2a318810ce123214490c2903801e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xce8a6a5082e6a08cc8240664210eca86402ded2143b2a190837b483308ca6420dfa194c2329900b7e86390520e0230520d02a01e088) h2k4Z)
 (h2k4U 0x22b2a1a8a21930ab1a081101883c2b218902aac44f0ac86024a9f10cac239180aa7a290f28c6402a841a2a4b41018aa00658452122304b01502881e0a8) (h2k4N h2k4Z
 (h2k4U 0x28b11b2922832898209a190832bc21081becc250cea86240fc2313b42a1900bf28c30eca84620fc8196815030492230641222a01e089) h2k4Z))
 (h2k4U 0x31a3a2bb2231a92a19ab08091080432ba0901a2e4432cea842608b8a144ab21900a14930f2ca846208524a4b42a11809e38a8d2e8a20645c02933c2290099c20a2ecb08642078e1c4ba4281189c2065128ea02465c018e2141490c0a487001e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x80ce6ca64a8ec26242648a01308ca6402f3f8144a329900bcf504f08ca6240e27093c32a19083a12850eca86420e986149110b0294228521303801e0a9) h2k4Z)
 (h2k4U 0x3020ab9aa1339b32bb9189208023cc3098133f58090f2a0642cdd504ba2b180929ad092e8ac6204c4b413c322989033c490f0c8a2640bd1223c23291882d1448f08ca4260cc11143b2a19083201890eac86420b625243ab219082fe94508b02a12508a1303801e168) (h2k4N h2k4Z
 (h2k4U 0x3a32a29a3091a9a11188803c32a1810c0b13180d0522450c2290911823801e02a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRLLLR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa008c6a6a86246244280f0ca8460305e52605244430a302a2250611303801e02b) h2k4Z)
 (h2k4U 0xe0a0a8426e8a6cce626a44820d2ea80264d2a983a34a918834e1a0d0e8a0264d3660bc3228189292922f0c8a4260d30383b42a18812cb8c2ed08a6204ba828c3a3298902848710e8ca2640a241a43ab21009a8786380d1122424c22905101e148) h2k4Z)
 (h2k4U 0xe6a2e04ac6ac48ca48a68802624130ac80462938c83c32a1908185b10f0ca86420684c232c3a1890205b030eca864208049433c2a1908215a430ace862405d48c432ba09181eb228ceb0862408b64c2c33a0990244128caf08624094e2c68150422610c81901e167) (h2k4N h2k4Z
 (h2k4U 0x32b1281a3323a91920a190843b2298903da224f0ca86240f64513c32299083d61290eca86420f064948512430c0a88941903801e089) h2k4Z))
 (h2k4U 0xca248906ecc4a2682aec6a84064020ed08a64204e9223b422989013a484ed08a62044e920ab243990813a448ac90e62404e9112b243988113a44330c8a64204e8c24c322989013a30530c8a62044e8c0ca343990813a24928d0e62404e8914a343988113a242b08d264204e84a2c234989013a124b08d262044e848ba434990813a0a8e90d262404e8293a434988113a0a388510a41c01c01e246) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xcc02a6a0624ecc8486286421308ca0264e22383b2c211883828c8cea906402e0a2c6114244508a828a1845401e069) h2k4Z)
 (h2k4U 0x332282a1982a12b39b192090882cb421810ad12a12cea80462b1ea0cabb211882d7960f0ac84602b5c50bc2a310982d6924f0ca84062b543842b3a09182cb0c30cea82640ae82a3b2c219082be0718448512422c22446401e128) (h2k4N h2k4Z
 (h2k4U 0xa06c88caa48c4246286a0124442c0a848a188541243801e00a) h2k4Z)))
 (h2k4U 0x3021aa3a9c193ab09a423329891080423b299080f070090af240623bf484c32288118bf5092ea8c46202f940c3aa309018ef422d0b2e04263bed03c32a00990bf3110eac864022f8c14bab210980ef2452ec8a64023706443b2a11880dc1892eca806242ea5243ab210188959450eac840262b450c3b2298108ba9312ea8c04622b4494baa3010989592321450a0a283801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xce2a4ae2a6c808ac4806846420caf084026d110a2c3b20981351c24a8f0c2406dc43843ab219083550c90eac84026d9230c3b2a19083678a90eca86240dc0293c2b2118835a069a0540c22448c1904881e108) h2k4Z)
 (h2k4U 0x33983239aa8220c194092aa089903c4aa190827ac60f0ca8640290110bc3229900a40422d30a864029ea984b42a19082402452d08a6420900894b3aa1900a7a960d2ea864209005134ba299082401250eca864209ea3843caa1900a400c30f28a640290028c3b2a19081f1870f0ca846207c61a3b42a190820286530ca8640280a18e0944484c0a906201e207) (h2k4N h2k4Z
 (h2k4U 0xec08aa84c0c66a4846262420e8cb22640fb07044b2a1900bb3982f2ac86042ece50c3ab218903ee0e10aec86420f1e30cbb2a18903d80a50ce8a6240eb628c3ab219083d80692c8ea6420eb618e034249111304a22504c01e129) h2k4Z))
 (h2k4U 0x6eac8ec0a84406aa8e46c42862210ace8260464710c2b238981191c232cae82640646914b2a38990191a24eca9260427c8703b2ca18109f21a130ca846027c6624c2b2090198f14330a8c240663c48bac32091818f0c4eb08c246063c2960941490c42821a01e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3b012201aa9b231a190a90884b3aa1900bb49612eac84260ece514bab21018bb20e10ce8a6240e722c4b3a291883a38a90c8ea0246eb818e034248514310922246081e0c9) h2k4Z)
 (h2k4U 0xc6c8206ca804ce68a8a2462412ac8e6420c9870432ba1900b261a12eca86240a1461433a298812851830c92a6402c0650c32a499082da124ead286402b6830ba32c99083018a54448908b08a42441c01e108) (h2k4N h2k4Z
 (h2k4U 0x28b231a8b991219908a003c32a118840dc294148314302a2224641483801e02a) h2k4Z))))
 (h2k4U 0xc6ae4c6ea8a86e8a4ec21064c86204210eca8640220d0943b2a19080834230eca86420210c143b2a19008843030cea864201fea4433aa091807b2850cea824061eca0b42ba118807f948d0ae842601ec51342ba108187b142a90ec6420212382b3c219080698d0cb0e846201a63243b2a19080550c50eca8640215430c33aa10980778a50cea842061de28b42ba0918077864d0ae824061de18e41602284c01e265) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32282a28218a1298b9091918b023ab49810b5fd20f0ac86420d774243b2a118832f4290eca86420cf28c3cb2a1809353982f2ca84620c0e4a3c2b219082c612380c9111304a21503801e0e8) h2k4Z)
 (h2k4U 0x2b213a0aab1b39a01ab21009190843b2a1900a664250eca8642099908c3ab2190826a2450eac864029a890bc32a118826a184f0ca846029a860bc32a118824c0a4f0ca8460293028c3ab2190824c0650eac8640293018f01302908a1484c01e147) (h2k4N h2k4Z
 (h2k4U 0xae20886ca48e2ca64846220108eac6420f9fc04bb229900b91d050eca86420e46c0c3b2a18903a81450eca86204e7a50cbb22989039e9252ec8a6204ea048c8312430a12508a1903801e0e9) h2k4Z))
 (h2k4U 0x302a12a393b21a3192b8a09899003c22b19081b56050ea8c46206d54143aa319081b4c250ea8c64206d108c3b2a19081aba910eca846206a6a143ab211881b0a44f0ca864206c2613c2b211881ab948f0ac864206a651489143028a1303801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0cc886caa24a844864622010eca86420e638149112422c0a88941243801e029) h2k4Z)
 (h2k4U 0xea0e26ac8c0a6a46c6288442108aec6240b0110c2a3399082c04232ec8a6240b00c0cb3aa19082c0282f2ac84260c02513c2ca18902da942d2a906420ae248b2cc218902b88c2eb28c4620c022a3ac2499082da8a38450921248891901c01e148) (h2k4N h2k4Z
 (h2k4U 0x2a3012b1a2920919a090803acb218904067010eac86240fecc0cbb229810c0592320c450c28894224641483801e06a) h2k4Z)))
 (h2k4U 0x3a2893ab2a1b08323b11a1929810882c3b20099135430b0ec84206363092c3b210980d8c230cae864204c691432ba1900931a428f0ca20644de6833c2a19081299890eca8642042e6143b2a190090b9830eac862404504943ab218811141230aec862404dc2942bb218811370a30cae862404cc19432ba1881133063a0540c42283401e1e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x42ca848c66a2e6ac4860820420f0ca86420ca5113c32a1900b294432d08a6420ca4894b4229900b29222d2ea86420ca45134baa1900b291430f28a6420ca42943ca29900b290a38452122308b01901c01e108) h2k4Z)
 (h2k4U 0x32ab282181bb3211291890a0843a2b0109aa550328eca2604a8c583c2b20190aa19432ea8c2460a384943a2b1018aa48e10aec84620a4c324ac321180a840c3214510a308912226401e0e8) (h2k4N h2k4Z
 (h2k4U 0x688aca6c8a46c22a44628010eca86420fd380c3b2a1810b92c432ec8a6402e4a88cbb2a18813b11430ec8a6024ec448d0522430c2284941903801e0a9) h2k4Z))
 (h2k4U 0xc06a8a080a682ac6442ce244628090eb2604288d4843b2a1908222c44f0ca8640277f0c3c32a19081cd4252eca84602888924c32a190820ca28f2ca8640288660bcb2291881b5128f2ca864026ce48e0322304a41503801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xec80aa0c648ca68864242620e8cb26420f2e7043ab209183ca8e10aec84206f2430cbb2289903ad8a90e8ca6240eb61c6034448512308a42444881e0a9) h2k4Z)
 (h2k4U 0xac408a086cc2a68a2c286462410ec8a6402bcc644bb2a11882f31890eca80624c0a524bb229810b0293140c850a304a0a503801e088) (h2k4N h2k4Z
 (h2k4U 0x2b1a993228aa8120a199083c32a190840c989a054108b0494130308a41a01e02a) h2k4Z)))))
 (h2k4U 0x301baa821a383191b428aa0b3920910843b2a190805ee050eca8640217b80cbc22990805e46108aec462013111422bb118084c4430a8ce64201310942a33990084c422c8af06420178e04bb22918804c3052ec8a4602130c0cb3aa190804c2852cea86402130a0bab24081905d9c0ecb080264176684b3a299080359852ce8a64020d660ca42b081905d9610c8ea4620172524323a918803f1450c8ea46020fc50c3aa3190805d1250ea8c640217448cc232809905d8e10aec846201743142bb2118085d0c308cae64201722c4232b990803f0a508cae64020fc28c22b3990803586508ace64020d618d11222508a01e3c5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc48aa80a64286064218850921450c1290921c04c0a81881e00c) h2k4Z)
 (h2k4U 0x4e6028c64acceae68ca648220f0ca86420a2710bc3229908289c232d0a86420a2690cb4229908289a22d2ea86420a2650b4ba299082899230f2a86420a2630c3ca299082898a38150924310a21841c01e108) h2k4Z)
 (h2k4U 0xa0486ec2c906ecaea464a2482601092ea0462967a0423ca9018a59e40f28ac06247b5843caa318091ed608f2a8c64025d78143b2291882504890ec8a42607a72143a3299082504510e8ca24607a71143ab219082142890eac84620806a143b2a11882142510eca86420806913c2b218901f0230f0ca826407c08a422c0990521243801e1e7) (h2k4N h2k4Z
 (h2k4U 0x18b32b9a292032a20109909843b2a19083e03030eca86420f821964160422a1228521303081e049) h2k4Z))
 (h2k4U 0x2820203212a0b2ab99339899190842bb209901764452ea8c62045d888cab2381909741c10cae860245d068433aa19009749612eca846205a2513cb2291881619292ea8c4620588494bb2291881748e10d2a864025863442bb219009620c30ce8a64025a228ca2b390981680650a8ec24065a018d0322430c42849201e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x403929b2a09298a308a119004bb2a19083925050ea8c6420e4708c3b2a19083851850eac86420e425148914302a4248891303801e089) h2k4Z)
 (h2k4U 0xac08604c20ac68c68c248642a0a90d22064bdb883cb2a11882f6604f0a8c4260a91093c32a18902b5a310eca86420a168943b2a18902f415124442c0a48611283801e0c8) (h2k4N h2k4Z
 (h2k4U 0x1ab2a1911aa18a11208803c32299083fc1914148312430c0a84941283801e02a) h2k4Z)))
 (h2k4U 0x32a12bb19b3a2ba92a3990a1098802a3b49908117e210eca8640245d08c3b2a11881052890eca826403b8a143ab219081052510eac862403b89143a3299080b9a310ec8a46202e68a43b2a1908097224f0ca84620428623c2b2190810a150f08ca64202e44c3c32291880b912941491123023801e1a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa462cc2aa8c80c866a8046224130c8a6402d19124c3229180b5044530ca84602d4d10bc232990837106588580d0284488d02a01e088) h2k4Z)
 (h2k4U 0x8ac6caeac6ac86428422864010ea8c6420a3308c3ab2118828c248f0ca86420a28643c2b2118828394922450c0a848c1243801e088) (h2k4N h2k4Z
 (h2k4U 0x312a9b21a3138a1a88a110022c3499083f15210eca84620ed308cbb2a19083cf9312eca84620f3c4a60522450c0a90921843801e089) h2k4Z))
 (h2k4U 0x28230a820231b0a12b392991089822c4b0099211d410eac864028454143ab2189016d444f0ac8640268110c3aa318901e0c24f0a8c640281908cc322990820a2852ea8c642083a8944b2a18901cc984f2ac862407345160924302941283801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x33102022aba1b99229899088433a298903bd96130c8a0624ece4a4bb2a09903bd8e0ed0a86024ece3443b2a10983a58650eca84206e8218e03414890c310a12486081e0c9) h2k4Z)
 (h2k4U 0xa931a28a98312aa1a021910883ac32099032e3050aec84260caaa243b2a1188331a839058108a30509283101e068) (h2k4N h2k4Z
 (h2k4U 0xc0c8e0aa6c868642264420eca92642103e7043b2a1908409982f2ac86420ffa50c2cb211883fe8c30ac8e62410441943b22990840886380d0921450c1290921302a01e0ca) h2k4Z))))
 (h2k4U 0xeac860c6aa8ce408c70e8ea24224610eca864202f780c4aba19080bd4a0ed08a64022f320bac2318900bc4250ce8a60422ef08b2ca398900bd34130ca860422f2c0cc2b219080bc2492eca864022ee90bb42a19008b716112ea8624029a5144bb2181088f14312e8c62402c04944b2398108ad92330c8a60422dc382bcb219080b00c8ad2e864022b630b3ca299080a68a8af28c640223c28aca3c190809e868c930e624027a1943b2a190809a86342450a12306401e2c6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28b1a29323aab031a1811a08902b3c20918350c230aec86042d949133c2a1900b67989a0540c4228490c22c01e068) h2k4Z)
 (h2k4U 0xce8eb00c828e6a0a844c624664210eb2c20649cb2843b22990824f488f0a8c640293d0a23cab0981272a612e8ca624093c914c22b1810a4f224e8cb226409ca7044b2a180924f182f2ac8620493c50c3b2a19082778e0f0ac864206fe324c32a18901bf8c4f2ca8620471830c3aa319081c60a92ec8a60426fe293caa318091bf8a30e8ca64026fe1a4ba2b18901c6065128ac62046fe18e0341450c22904c01e267) (h2k4N h2k4Z
 (h2k4U 0x84c60c8aa4a2ca8206482640aed084620f80c42c33a19083e63050eca86420fa48964160422a09424a0c41c01e069) h2k4Z))
 (h2k4U 0xacea864c6ec88a468ca22462400f0a8c4062789823c2a310189e1d090ec8a624073ca43c2a31098184a88f08ac426067c923c22b10981de244f0a8c62406d08c43aa31098160a28f0c8a6240766643c32290981d6988f08ca42607725248514422c09243801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30a8833982a2922919a10882c33a11883a4c452d08e4602e9288acc3a1900ba4142b308e6402e8a48b44ba19083a28c4d128e6420e902950920c30c1288941901a01e0c9) h2k4Z)
 (h2k4U 0x6caea8c8ae6c2464a4846220090af22046c5b4843b2a1018b115090e8ca4260c590943b2a19082e21510eca86420bc65243b2a19082b193124442c0a448a1843801e0c8) (h2k4N h2k4Z
 (h2k4U 0xac8aaa8446c4266428200a8cf22065033884c3229900c02a314148314302a2244641283801e04a) h2k4Z)))
 (h2k4U 0xa4ce6a2c046eaac64808cae8826420aed0842604f8a22bb421908115284aed0842604daa0abc32109813e248af0c86420454912bc321098136a42ead0824604f8643ab421188115184ead0824604da60bac32091813e150eb0c84620454513ac320918136942ed0a8642051a293b2c21908146865c04c108a304a01e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4ac062ceaac8608648826a4420b0ce82460de0a433ac2118833a2850aec84260de0523b42a190833a1450cea84260dcc29342ba0918373065c04c108a428a1824c01e0c8) h2k4Z)
 (h2k4U 0xc0aa06086c8a26a8ca86424420f0a8c6024ac940cb3a291882b6289128ca6420a8650c4aa301892b58e12b0c86024ad430b22bc18902b00718448512244889904a01e0c8) (h2k4N h2k4Z
 (h2k4U 0x312a0b029b3122180a291188432ba09903e2b110ace82460fdec243b2a11883e9130f0ac84620fd42c64160422a0a24508c41a01e089) h2k4Z))
 (h2k4U 0x2b901bb3281a2a309a30a89a10903a32c9018a3de210ec8a64208f30c4bab2099022b2490eac820648ec90cbb2a0990174a290ec8a20647b088c3b2a19082311510eca846208d2523c32299081cc9310eca846207e44a50322444c12903801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x222b21b1321ab298099108083ab421081bd2a42d28ae6420f124c2a4bb11883a00a48b0ce4206f1c28e2140c8914304a41c01a01e089) h2k4Z)
 (h2k4U 0xe084a6ca4ae6c48a8628262401128ca2460d158422cbb1009b44d810ec8a6240c3f243c2a310982bd482f08ca2640c63123c22b10982cac430eac84620d088c43b2a190834298509302a2244541283801e108) (h2k4N h2k4Z
 (h2k4U 0xc8448a86eca608626240212eca86241050294c3a2990840f0a30eac864210501a3423a989040f0638850924444c1288941c04c01e08a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRLLL : E19B.Tree :=
  h2k4N h2k4TRLLLL (h2k4U 0xec8a2b048cca08602506862e84ad0e64210ea92640209b3043aca1900826ca10eca842600952143b2a1900822c830f2a8640209b1843ab210980254450eac8640208b10c3aa310980254250ea8c640208b08b3aa49810826ac0ceb28604209aa84bb2a11880252892eca8604208aa0b3caa1810826a612eac84620094924bab21810822a432ea8c46200948a4baa31810822a22eca92064209a703b2ca01908269a0f2ca86420094643cb2a0190822982ed2a8064209a583cab21908025150f2ac8064208a50bcaa31908025130f2a8c064208a48c3b2a190801f0e0f2ca86420052344bb2a11880148c90eca842600523143b2a19080140c2f2c8a64200522c4bb2291880148a90ec8a42600522943b2299080140a2f28ca64200521c4ba3291880148690e8ca42600521943a32990801406384508c101e504) h2k4TRLLLR

set_option maxRecDepth 100000 in
private def h2k4TRLLRL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2aa0282a2209910999084c2a30990416124eb0c8260505830e0940c9111310a1222520a81c01e04b) h2k4Z)
 (h2k4U 0xce28ac48aa64c46a6840860220f0c8a6240bbb09343a299082a7c232d0a86240bba914bc2a19082a7a42d2e8a6420c9048c3caa19083240c38254124310a81841a01e0c8) h2k4Z)
 (h2k4U 0xca0868e2ac0c6a6c490ea6428420d0ea8642092c98432ba09901762450aec862047bc90c3aa309901ef2250ac8e62045d888cb2a40190a501c12ad08602494068433aa099023c960f0ca86402794543c32a19009d5142f0c8a64027fa48c3b22988123c8e0ed0a846207fa313b42291881e50a8ed08a462075429433a2990817e8650eca846025fa18d0520c490c308a401e227) (h2k4N h2k4Z
 (h2k4U 0x3029929322a0b318a09a19004c2a31900bd6e04f28ca6420f5b4143aa319083d64250ea8c6420f5708c3ab211883d5244f0ca86420f546149112302a2230541283801e0c9) h2k4Z))
 (h2k4U 0x321a9232baa1a93b082a132188190832c3a190094e424cb0e8642052908c3b2a190814ea910eca8024652aa0bc2b2118814e948f0ac8204652a50b2c3a19081508e0f0ca8642044e3443ab211881138c90eca842604503143b2a08119148c2f0ca84260514293c32a19081428a30eac824605141943ab2118814286390580c12284c01e1e6) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa08c48ccae0a46826468242112ec82460e18513c32298903858e0f0ca82046e0818c8314424c0a84921884c01e069) h2k4Z)
 (h2k4U 0x804aca6eca84848a8c26426200e90b22046b53883c32a1018ad4608f0a8c4260b4f093c32a19082cca88f0ca86420af48c43b2a18902d115124442c0a44611283801e0c8) (h2k4N h2k4Z
 (h2k4U 0x862ac84ca88a26c644218450321448c12828a1901c01e00a) h2k4Z)))
 (h2k4U 0x806ce4aaec44cae8ac26ea64262800e912c062438d9044ab218900d7e088f30c062438d604c32a18900d7d090ec8a2640253223c2a310980a0482f08ca26402531243a2b10980a04430eac8642038a9243ab219080e2244f0ac8642036a8a3c32a19080e2988f0ca864203886143b2a19080da92909302a41503801e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x86cc4a8aea6c0ea26804286240f0ca86420b58912bc32091834ca430eca84620b58513ac32109834c942ed0a86420db8293b2c219082ae865c04c108a888c1904a01e0c8) h2k4Z)
 (h2k4U 0x3b1831b8aa131409a138a90aa18043b2a1900a46c430ec8a640291b08bb44a990827c340ed0b264209f0c843b2a190827bb050eca864209eac0cc32a0918238a4530ca804628dc90cc3228918238a2530c8a04628dc88c4b2a109823894512ca840628dc50c4b22909823892512c8a40628dc48e0944484a41883801e1c7) (h2k4N h2k4Z
 (h2k4U 0x18b182bb2b10a299020a19083c2328901bed320f0ac82460ee8c432c3a19083e03030eca86420fb24964160422a1148308a81c01e089) h2k4Z))
 (h2k4U 0x2b1023a312828b13a9b9889a190843b2a19081efe030eca862407bd10cb3a289901ef2232ac8e064276670432ba18109d99a10cea8462062260c33aa19081ea9610eca862405f650bcb2289901ad9292ec8a426056e48cbb2291881ea8e10d2a862406b634433aa091815b8c32ce8a26405f628c3b2a10981e40650eca8642064218d0522430c42849201e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc04cca8ac0a6e68862462420f2ca86024ecec0c33a298813ad222d0ae86024ecc50c4b2a1900bb08e0cf08a6420eba2a43ab210983a40650eca86402e6a18e054248314290921844c01e0e9) h2k4Z)
 (h2k4U 0xa0c0a2c6ea064c26a8628844212f08a6420c8b183a2c31890284c42ea8d06420a1308b22bc1908322b8130c8a6240a12c0cb42a1908284a82f128a6420c0660b4a2c19082bb122c930a6240aec30b22c499083018638450921248891502c01e148) (h2k4N h2k4Z
 (h2k4U 0x29b0238a119aa09190ab003a34a989040f7012eca8624101d40bc32a189040e125214490c29091222621503801e06a) h2k4Z))))
 (h2k4U 0x200b1c12bb92b32a1b928a1bb0a099002a34b819088064108ed262041ff8844ab21890067e0912ac8642019f8122cb3819088058090cf262041ff484c32a1890067d0930ca8642019f4143a2b109804bc890e8ac462012f2143a2b0990064c82f0a8c426012f123c2a3118804bc44f0a8c264019310c3b2a09900674310eca862401110a43b2a19080444250eca8642018708c3ab2190807f2490eac862401fc9143aa319080712290ea8c62401c4893c32a190807f188f0ca862401fc613c22b1908071128f08ac62401c449302a41503801e345) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x328992b3aa8a211ab9a01891083ab421018af7428af0c86240d3508c3ab2109835b9450cea86204d6828c3b2a190835b069c04c0a4242891884c01e0a8) h2k4Z)
 (h2k4U 0xcae684ca0a4ce6aa864c208622410ea8c642099ac843b2a19081f6304f0ca8462098cc0bc2b21098260228f0ac846206ea8943b2a09182601310eca864206ea493c2b210982648a8f0ac846207e22943b2a09182648710eca864207e21964160422a41483081e167) (h2k4N h2k4Z
 (h2k4U 0x221aa9b18a12b210129890084b2ba10983cea44b0ce84602f9248b3ca298903a00a4a92ec2604e5628e214149110b10a21c01a01e089) h2k4Z))
 (h2k4U 0xc86ec80a4ce6e8082ca6ea246420af28c402665c984b2ba1900995242ea8d26402692704c32a09901a2184ed0a86204682583c2b2189015e14512ca8260467050c4aa3091819a1252aec8264057c31433aa118095c8692cae824605561960542450c42882881e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3238202b18b3392a919188a043a2b190838b228f0c8a4620e5a6249112422c0a84941243801e049) h2k4Z)
 (h2k4U 0x302a0a9aa1b33a1b931912088043b2a19082ffe0490af24026bdb4843aa311882edc250ea8c4620b9108bc2b219082db13122450c0a908a1443801e0a8) (h2k4N h2k4Z
 (h2k4U 0xc0accaa80c86826442642130ac84621008c0ca3b29180c04222af2c8642100e60a2b4b89904030658450522442a1248541282c01e08a) h2k4Z)))
 (h2k4U 0x282023183b20a1b2a91b43891909082c4ba118812ee210eca864024b980c3b2a19008c5422d12a864204b698432ba109812d2450aec846023c290c3b2298900c42252eca8640230a88c32a3990812b1c12cb0806244a26834c2a11881099830cea864024a8582c33a10980f5144b2ec8640239850bcb22909811e124d0ea864202b048c3b2a09901270e0cf0a864023aa30bb422990811c0b0cf0a8460228e28c33aa118811a8690cea8462027e19433aa118089f0634248514310a201e2e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa084ec66ea864c8caa24282600c8f2a4026deb9044a2b1180b19e048d2ea0426deb604c2a31900b19d050ec8a2640d87223c32289182f1c84f08ca6240d871443a3290982f1c450eac86420c80913c32a118832018508b02a4228521303801e148) h2k4Z)
 (h2k4U 0x300a830219b3a293399aa0910843aa30901a9e503128ca4620a7650c4b22980929d0e10b2c84620a14323acc218092830c38248514244889904a01e0a8) (h2k4N h2k4Z
 (h2k4U 0x3092101b28b22a29a09909033ac200993ea4310cae84260fcc517013028894224641221a01e049) h2k4Z))
 (h2k4U 0x1b13aa32aba312309a91891a0804bb22988120a60490f2a046286b504bb2a18811a050930ca864025b5413c32289181cbc850e8ca2640675123c2328918157444f0ac846208508943ab21188218948f0ac862407c85143ab210981a51290eac846205be49422c0a88941903801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x321aa8219318bb19290b0a043a2b19083ca604f0c8a4620f006248314428c0a90921243801e049) h2k4Z)
 (h2k4U 0xa0c0808c6aca42a6e4486264210eca86420cef80c2b3a189030f4432ca8e6420c3c88cb2a39810b331c10ace86402ccc68433aa18902b91832e90a6420af650b4aa398903051250ca926420a3848c2cba19083050c8ead286240a3830b23ac18902bd8a3444850a308a42441c01e188) (h2k4N h2k4Z
 (h2k4U 0xca8a6884ac6404266420210eca864210462a34ba298814008a330ae8624103a1944ab21900c0f0638850921450c0a90921c04c01e08a) h2k4Z)))))
 (h2k4U 0x3a32b102a20329ab991c320bc11908843a4a99008534a0ed0a8206413d2143ca29900853460ecb08206413d1143b2a0819044c250eca8204610108b3a4a98108532a12d0a8260413ca233ca298108532612cb08260413c924bb2a0981044a292eca8240610088bb24a81908531a0d30a8620413c643b4a28190853160d2b08620413c543cb2a1881044930f2ca8420610048bcb2299080320b12ec8a46200c82a43b2290980320a4f28ca64200c81c4ba3291880320690e8ca42600c819611423043081e305) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3229298a181aa0990108433aa18904190650eca8642106018e214248514304a4248701302a01e04b) h2k4Z)
 (h2k4U 0x311baa0aa329b2a1b09920900424ba9018b52680f28ac0642bf38444a329180aa9e050ec8a6420b032443b22891828ac850e8ca4260cad1143b2a19082aa2910eca84620b9aa13c2b218902fea3108b0292188541243801e128) h2k4Z)
 (h2k4U 0x322892b0a3991b2012b1a981208843b2a0190a58c310eca8264084108c3b2a118824ba890eca8642089ea0bc2b2109824b944f0ac8624089e50bb42a18902578a2ceb08642095e18e4160310891283401e107) (h2k4N h2k4Z
 (h2k4U 0x3b282a83322992199089a1082cc3a1900bdee20aec904602eb108cb3a419083ac2250ca8e6420f7a7034ac211883ac144eb3086402eb030aa44b11883c2864f092c6402f0a18d0921450c0a90921302a01e109) h2k4Z))
 (h2k4U 0xc0a0a680a8e264ca8eec66844220b30e864205cb8843b2a19081726050eca824065c288c32a3990816e1c12ace864205b06834c2a1908157984d12a8640257860bc3228981166122ed08a620459828d1122442c22901901e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x202b1ab0aa29213109189a0043aa3190838f422f0ca86420e426249112302a1230541243801e049) h2k4Z)
 (h2k4U 0xcec84a0c808c2866a6a4264210ca8e6420bb6704ab3a18092eb1a12d08a2406a0c60cb2ba018929d9432c8ae2640b684a4a3429018ae90c34149112310a22221901e0c8) (h2k4N h2k4Z
 (h2k4U 0xa02c6a8ac2a484642862012245108b02a4244611283801e00a) h2k4Z)))
 (h2k4U 0x398a2b2a2291b02b1a3a93109009883c2b201098e3430acf082406367092c3b218900cbc230cae8260443c90a3c3288119159a10eca846204306233c2a08190ed982f0ac8246044e4943ab210189149230cea864203e42c433aa18900e90a30cae864204021c42b3a10188f2063a0540c42283101e1a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28b12132293a980ab2018a19082c3b209813374250eca84602d7a6242bb211883540c90aec84260d9031432ba1810b6d065a0540c12508a1302881e0a8) h2k4Z)
 (h2k4U 0xb033b29a2290219b2190a90843a2b0811a7fd0328d0a6240a0694433aa00992811832c90a6024a0250c2b2391882800a98149112308889303101e0a8) (h2k4N h2k4Z
 (h2k4U 0x28b12122982b32a01a099090343aa0901bd1c24eb0c82460fc4297013028891230641221a01e049) h2k4Z))
 (h2k4U 0xeb08ac0c8a40ac2c8ee6826446212b08e64028235043b2a10819d4c42d0ae86402822a84b3a290819d4a232d0a8260481a584bab218901a19452ea8c624066c493c32289812068e10aec8624066c3142ba318901a18a50eca864026341c42a3b11881660650ae8c420670e18e0524428c42486081e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa060804acac6c6a8246422810ea8c6204efb0c4bab211883bc2490e8ac4620eae4a50322444c1290889503801e069) h2k4Z)
 (h2k4U 0x20b2a1baa9a2338b19101809083cb229188330d0330e8c2460bba894c3a311882d0222cb2e84620ca43232cba1900b240c312a8e6240c8c1923cc31900ab7063824a114340a41844a01e0e8) (h2k4N h2k4Z
 (h2k4U 0xa0e0acc0a24626848864208cb2e264100d10b22bc98904034232f08c264100ca0c23ac9908403222f30c8624100c60acb421908403143845092130492130340a81901e0ca) h2k4Z))))
 (h2k4U 0x1ab3a032b8a211bb1a8a9b1a1090802a43b0819099f00f28ca2064263824ba328099098d10ed12a640225ed03b42c9908097b210e8ac4206240c143a3290980903032eca846202569243b2a09018932432ec8a46022568a43b228918093224f2ca86420256543c32a1081893142f2c8a64022564c3c322909809312511422a41883801e1e6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca208a6a08ec4aec2464842260e8cb22640d97883c2b2190835de030eca86402b5508c3ab21900b59a430eca86420c328c43ab21908297222f2ca86024d7860bc2b219082d79234249111304a21503801e108) h2k4Z)
 (h2k4U 0xac248a8cc8a86c40ca2866024420ed0a824069290942bb211881ecc230cea8620495ca0bc32a1809274122acf0864208ce322b43a18902350c4b0ce8604287430b3ac2189026b864ceb08620493418e41603048a1502c01e127) (h2k4N h2k4Z
 (h2k4U 0xcaac8a6e6282a44262864008f0b20264fa94843b2a1900be9c232eca86420f84614c2a31900bd69292e8ac6420e344960524448c0a888c1503801e0a9) h2k4Z))
 (h2k4U 0xae28ce06aecc680a2e84668424210ae8c260475308b44a288119cba612cea84602726923aa3498811d39c0d0ea8642068a61433aa19081d0960f2ac8624055e5144b2a090198f142f0a8c62406024944b228901967122eb0c824606763142a33891817806528cae240655418e0542450c42822a01e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3228228a9b20a298991910803a43299083a070112a8c2460e7580cbaa31018b9fa22f0ca84620e7a5249111428a2250609243801e089) h2k4Z)
 (h2k4U 0xe0aa90cca86268ec4684226400f0c8a6402c4f8143b2a1180b13d050eca86420c1e9443b2a11882fb2450ec8a4620b46893c32a19082d1944f0c8a4620c1e4a3c32299082fb12520c490c302a21903801e108) (h2k4N h2k4Z
 (h2k4U 0x22ab21229ab18a11188803c23299084029514148312430c0a90911283801e02a) h2k4Z)))
 (h2k4U 0xa0c2686ceca086a664ecea48482420c912a642050f903242c9908143e210eca864024151443b2a19080f84450ec8a64024150c43b2299080f84252eca84620414924bb2a11808f82432ec8a46204148a4bb2291808f82230eca86402400544bb2a11881001490ec8a64024004c4bb22918810012940c88c12903801e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa824c8ca8846a0ca2806246420cf0a82604dbd0943b2a11883701890aec84620d5a3242bb2109835f8c50aec86204d6c30c32ba1018b7c865a0540c12508a1222c01e0c8) h2k4Z)
 (h2k4U 0x2b382281b92310ab0a8990992043b2a19082af5050ea8c6420ab68a43b2a19082a39850eac86420a625443ab219082999490eac86420a924a43ab219082a3125224430c302a42443801e0e8) (h2k4N h2k4Z
 (h2k4U 0xa0ece848a686c4a246624200cf2a86420fdbc03cb2291883d56032eca86420f5540c3b2a1900bd5b050eca86420f58c0c3aa319083f62250ea8c6420f7a88bcb2a19083f6144f2ca86402f7a50c8514428a4248621303801e129) h2k4Z))
 (h2k4U 0xa4c8ca48c0864aea62ec262648108af220468db8843b2a1018a22e088eb1220468cf4843b2a1018a315090eca8642059f0a3c2b210981de4250eca864208d8943c32a1908235a490eca8642074c8c3c32a19081842290eca864208ca6243b2a1908230930f0ca864206e04a49110b02a11443801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc468c6a2a688ac2a8446200a90d22604f47883cab21810bd1608f0ac84620e2d0a43b2a18903a12310eca86420e1c8a49110b0291188541243801e0a9) h2k4Z)
 (h2k4U 0xc0aac8ea60866ec2e868424420f0ca82406b2f20c3ab21081acbc42b12c80264d029842b4a08193409a0d308a4620a382a344aa0118a840a32c90a6420a381c432ca1018a840638251109302a41483101e108) (h2k4N h2k4Z
 (h2k4U 0x1b0aa13202a28129a1889043ab2109840c423a0540c22448c190490c22a01e02a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRLLRR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x290b12a1b201a909a09064160422c12908a1484c0c21901e00b) h2k4Z)
 (h2k4U 0x180a3b2ab2a11b139a11208980423ca8981351e408d2ea0624d45604c2a310982f4d08f0a8c2460bab223c2a309182ca4830e8ac6240c95143c22b09182a2c48f08ac2460a8910bc32a118834e18909302a4228511303801e128) h2k4Z)
 (h2k4U 0x30a9222b3b2aa182b112081899082b3c21009999428f0ac84206817092b43a0918185c230aec8624094890b43aa1098255124d0ea8604293248bb42a190823c0a8ed0a8640289028bc32a1908233868cf0a8624087418e81503088c1903101e147) (h2k4N h2k4Z
 (h2k4U 0x20a686c486ac8ca8a46242010eac86240f76c23c2b219083cf94912ac86420ec450bc232990838d128f08ca6042e9a48e0341489142448c1903801e0a9) h2k4Z))
 (h2k4U 0x231ab92a01ab2b180a2b1089920433a29188154e08ac92e460255110c233c9188154224d128a642055264242bc9908154124cb12e640255030a2bc49908153864ceb30640254e18c850c302941482a01e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30298a9a3118ab22110a188043aa3190838b4230eac84620e285248914302a42448a1243801e049) h2k4Z)
 (h2k4U 0xecc0ac8a40a68a28682664240f08ac6420b0f40bb22c18902dbc232a8ec6240b7c90caa34189028f222ea8d26204b7a703c32a19082b0182ce90a6240a0050ca34298902de0c508f2a6420a3630ca32c19082cc0a38149112310a21241c01e148) (h2k4N h2k4Z
 (h2k4U 0xcaaca84426c8644286200f0c8a6420ff1413c2b219083fb94520c490c302a1250641283801e04a) h2k4Z)))
 (h2k4U 0xce8a0868ea6c0d04a8c630e42464210ec8a642041380c3b2299081044828f2ca24063fa9843ab211880c42450eac8460226090c322b98900fba250ea8c460231888cab2418091039c12ad08062440c683cb2291808a8982e90ca026440a583c23291880cc142f0a8c64204084c3c2a319080d31230ea8c64023de3842bb211880bc0c8eb0c842602ce31433aa11808938c2eb08c24603ca29433a299008ab8a30e8ac46202841943a2b118089b063414510a308a401e2c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b09a3292a32283b09811a1908433aa1098343c230cea84602dc0a0bc2b21908365944f0ac86402d5850b2bc21900b5a863c04c094228621302901e0a8) h2k4Z)
 (h2k4U 0x13880a2312819c0bb1422b2a19084bc2a190827bc610cea864208f910c33a2990823e422d0ea864209ee984bb2a190823e2432ec8a64208f888c34aa190827b960f30a864208f850bcc22990823e122f2ca864209ee38344aa190823e0c2d128a64208f828c3b2a19082180712eca846208601a3cb2a10982180650eca8642085c18e0542490c42886101e207) (h2k4N h2k4Z
 (h2k4U 0x2a01a9b0b1b2298aa10a1043b229810beea832eca86240e3890e0940c85143048c1883801e049) h2k4Z))
 (h2k4U 0x339ba9a81a18232329193210908843b2290819ff5030ea8c46027fb08b4c2298091fe2612eca846207f6923a2b490819f81c0d0e8a4620622613cab2109817e144f2ca846026c450c3b2a09811fa8e10cea8642063c314b3a299081bf8b0eb08c2460600294322b909817b0652c8ae26046be18e0522450c42824a01e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca8a0c04aa86c8482246620acf086402eb310acb239900bb29232ec8a6204ee6382b4c210983a28c4e8b0c6240e0818d0522430a0a50891905201e0a9) h2k4Z)
 (h2k4U 0xc8ca48a0866e4cc2ea24264810eca86420be8a443a2b19082eb2310e8ac4620b368a3c2b211882fa148f0a8c6420b364c3c2a311882eb1292245108b02911843801e0c8) (h2k4N h2k4Z
 (h2k4U 0xac8a266a44ec0648482020cf08a462103c2a4ba42990840f0718851121448c2290911c04881e04a) h2k4Z))))
 (h2k4U 0x1238ca3932a823c3a98a1893329980903ab42081906ec28ead0826041bb093ab42099006ec230cea86420204a2433aa18900812850cea86204204a0c32ba190806e2490cae862401b891432ba188106e242ae92c0642222582c33a190806f948b0ce862401be512c33a188106f942d0ea864201dc4a343aa1890077124d0ea862041dc48b3c2a190807f8a8cf0a862401fe2933c2a188107f8a2cf0a864201a61a33c2a1890069864cf0a862041a618f01302306401e2c5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4ace68ac2e8a0a6c6802642480aed080426c6b0c3b2c21810b23c28b0ec86240a9d08bc32a1081b60922ed0a84206d5428c32ba1188360069c04c0a4242891885401e0c8) h2k4Z)
 (h2k4U 0x18292438b32aa30b1a29192098802a434881926fe2112c8a462076f8122c4b009926fd4130ca8642076f4143a3299081f7c850e8ca642099120bc2a31098249c48f0a8c4620693113c2a309181a54430eac824609270c43ab219081a4c250eac8426069508c3b22990826ea24f0ca846209ba51302a2250641283801e1c7) (h2k4N h2k4Z
 (h2k4U 0x4c8ca8a2c0ca6a8206648420f0ca84620ede9443b2a11883e8930f0ac84620fa02c68150422c1228620c21901e069) h2k4Z))
 (h2k4U 0xcaa0860c8cae68ea4e46642422130ae846206fd283b42291809bec82cb08e46026f8d04bb2a0990188244ed0a806246f6584c2b209019b114330a8c64026f44c4bb2a18811ba0e0ed0a84620644314ac32118099b0c2ed08a64205f62943a2b11881b60690cea846205de1960941450a42226201e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29b22932213b0a1a910898343ac81893993210eca86420e38c0cba329809398a2330c8a4206e5248e05424430c288941843801e089) h2k4Z)
 (h2k4U 0xa0ccae6ca08a4c6e6862442820f128a6420c1b183b2c21900ae34430eac86402b0108cb42a190830aa8530ca86420c288944b229180b05928ecb086420c26313b2ca1900ac30c2ce90a6240ae4193b24a98812b00638450522302921502c01e148) (h2k4N h2k4Z
 (h2k4U 0x2832a83232299a090911884ab3a1180c0924308cae640302288bab4a1900c079a0f0a8c460301048a34ba99084030a58151120c28c2290510c81c01e0aa) h2k4Z)))
 (h2k4U 0x6c8ae0cea48a086c8242aec8422460c8b3020464d1903c2a310188f8608f0a8c406249d81242cb900993bd40f0a8c40624eb4243ab211880bfc490eca8642040b1143b2299080f3a90f0a8c6240396a23c2a319080f42850ec8a6420474943c2a318900ae248f0a8c64202c29143aa31908116a290ec8a64204a26443aa318901059890ec8a642040c5443aa318900bf14920c30c09243801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca8c6cae8a2e46642e648224010eca86402dee90c3b2a1900b3ea230eca86240da26143b2a189035d944f0c8a6402da64c43b2a18902fd1258150322450c22903801e0c8) h2k4Z)
 (h2k4U 0x2821303a329a89ab29989320902a33c9900aa96210eca86420aa38143b2a19082a842324448c0a88941243801e068) (h2k4N h2k4Z
 (h2k4U 0xa486eac62ca2c86a24284010eca86402ed260c3ab21180bb49430eca86420f9a4c43ab211883e69290eca86402e6248e032444909304a22503801e0a9) h2k4Z))
 (h2k4U 0x401b28a132abb18320a9a218910832c3a1908222320f0ca8246087ec143ab21081a1fb02d0ea8460289c9842b3a18902262450cea8624057089432ba098117f2230cae8642089c682c3b20981226182d0ea862405fc49342ba098115c1230eca864208a8382bc3211881af0a8cf0a8460267828bab4219009af070ecb086420678196094448510a905201e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x22aaa31930a9b109912188044b2a1180bcd182f2ac84620e3650e0321450c1290921283801e049) h2k4Z)
 (h2k4U 0xa0608042aca6ceaac6824642810eac80462cf7114baa31009b3da232eac80264a2e514bb2a0091ad41430ec8a2064b504943aa30811a8b923424830c310a12483801e0c8) (h2k4N h2k4Z
 (h2k4U 0xe08a4c66c84a28426264010ec8a264103f2243aa30918406c82f08ca624103f143c22b1098406c4309302a12488c190511283801e08a) h2k4Z)))))
 (h2k4U 0x421ab1aa139b92a329240a3389890802a3b4908186fe20f0ca860241bd823c32a188106f6048aed242061bf4843b2a180906f5090eca862041bd4143aa311880574290ea8c426015d093c232989006c288f08ca64201b0a13c3228990063250f0c8a624013a923c322990804ea44f0ac826401768c3c32a1890038a28f0ca864200e28943a32989006c1890e8ca64201b06143b2289900631510ec8a624013a5243b22990804e9450eac826401764c43b2a18900389290eca864200e24949110b023801e305) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2a3132b01a22aa89b8991a0904233c9081b556210eac86204d538122bc498093545210eac86204d4f4243ab21188291c290eac86240bed093c32a19082f42250eca86420c704c3c32a18902e992924442c0a88941443801e128) h2k4Z)
 (h2k4U 0x8a0e8a84cca860e622c424664212b08e642097b503c32a190824f5030eca8642079710b42ba190825eaa12d08a642093ca0cb3a299081e5a232ce8a6402978584c32a19081ad94530ca864206b450bc2a3189025c924f2a8c64026f448c3b2a1900a5e0e12b0c862409723142cb219009bd0c2ed08a64206b6293b42299081ad0a30ae8c46209681a42a3b190818d8650a8ec640263418e0522430c22506401e267) (h2k4N h2k4Z
 (h2k4U 0x309aaa1ab29311921098a004233c80993e0620f0ac86420ec58143ab219083e3508f08ca6420e310a43ab218903c0424f0ca86240e848949110b02a2250511303801e0c9) h2k4Z))
 (h2k4U 0x2b239031a2821b1a2a32b899089043a3289901866048aed260426174843a328990185508f08ca4260613093c32a1908184284f0ca8624060e9443b2a18901811890eca864205f04c49110b028a1443801e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe8026a088c4a6c8264a62410cea82046e4e88c33aa00993931610eca82064e4c382b43a1881382870b0ce82604e0a1a5112244309308a42446081e0a9) h2k4Z)
 (h2k4U 0xea2cac8ea6808c6a482664420f0ca82046ba920bc32290982b2c22b128c0624bbe98432ca1009a950c32eb086240a361c4c2ba18092830638151112302a41442a01e0c8) (h2k4N h2k4Z
 (h2k4U 0xacca08c846882442662a0f0c8a6420fff413c32a19083fc945244430a302a1250621303801e04a) h2k4Z)))
 (h2k4U 0x1bb2a0213b292a40a329b89a1089803b4aa1900918f00c90b2260443d8844a2b18091076088d0b2620443d484c22b0189107510f0ca8642031d0c43b2a11880c7428ecb306402466d03b42c9900917b210eca8420645ac143ab2109810d3030eca8064241a924bb2a10098f1a430eca806423708a43b2290188e02252ec8a402633c88bc32a1810906950f2ca804263c650bc32a18108dc130f0c8a0462380493cb2281098cf12320c44a41883801e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2ba0231a1b29139b22990890804232b990837770112c8a2460d0b80cbb2299083075030ea8c6402cccc143b229908315b030eac86420dda914bab21900b1e242f0ca86420dd46143b2a19083149830ea8c6420dd04a3c22b19082dd92324449092888c1503801e168) h2k4Z)
 (h2k4U 0xcc0aa68ec048a8ce42826446210aec84206a4aa0cb2ba11882921a0cf0a82064a4460cabb20190a901610e8ac2460a064943aa30190a7f92308eac4062a2028ba2c3189028f0718150924442c42283101e108) (h2k4N h2k4Z
 (h2k4U 0x128289aa2b40b8a119a10834c2a1900bf1a610eac80246ecc88c32ca0091bf19a0b0ce84620ecc4a3b42a1900bb30b0caf082064ecc1961140c8512304a21503081e0c9) h2k4Z))
 (h2k4U 0xc8ae6086a4ea2c8c6b0c84224600e92ca6420853c0232bc8099213d212ea8c642067b40c3b2298091a7422d0b2e402682ad03c32a08191cbb090eac8460265cc14bb2a1098208a4530ca862405ae5144b2a108199b942f0c8a46207164a4c322989019212512c8a62045ca48c85122828c1903801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x323ab203021a13298a9099084c2ba18903c34a0cb08e6240f0cd02cb4219083b2942ed2906420eca28a4bc310983c2864b0f286402e7818e0341450a1230641283201e0c9) h2k4Z)
 (h2k4U 0x320abaa81932313299189920823ac480993385210eca86240cdf4143b2298903084250ec8a6420c2f08c3b2a1908332a490eca86420c94523c32a19083171450eca86420c1a4a3c32a190828a12522450c0a848c1903801e128) (h2k4N h2k4Z
 (h2k4U 0xa0c8ac6aa68262428464010eca864210354143ab219084071450ec8a642101e4a43b2299083fb9252245108b02a12488c1903801e08a) h2k4Z))))
 (h2k4U 0xca86ca068068e68ca4e8e4c42242130a8e6024327304c2ba18090c9ca0ed0a86042325113b42298108c9424cb08e6204326d032c3a18810c9b2130ca86402324924c32299008c922912ca840622825144baa100989b94312c8a40622824944ba2900989b922ed2a846022823233caa108189b8c2ed28a46022822a33ca2908189b8a380d08a11901c01e206) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc4a682a8c0ca8ec6a402846420af0c84206d33093c32a11882d64230eac84602daa50c33aa11883690a50cea84620d9e28c3b2a1188356863c04c0a42448a1884c01e0c8) h2k4Z)
 (h2k4U 0x321a9b21a91aa18a3bab08091080433aa190826f4890eca8640294b20cb2ba189026f2452eac8604294a90bcb2a1908279130f2ca8642085a48c34a291881d40a8cf08a4260986293cb2a18901c20a32e90a46209861a3b24a90981d406512ac8642070818e2141450c22907001e187) (h2k4N h2k4Z
 (h2k4U 0x280b13021abbab221908a190423b48118bea620f2ac86024f75823cab21881392e04f08ca6420e470a3c23298903bbc250eca86420f8ea143b2a18903af2290eca86240e988949110b0294188511303801e109) h2k4Z))
 (h2k4U 0xc8ce8480a6082aac246c64226410eca8640279780bc2b219081e5502b2ce86402762a842cb218901ada850b2c86420586a0c2a3398901c8a250a8ce640261a88cb42a18091e4960b0d2864206b850ac32398901e4124b2c8e64026de48bc32a18109de0e0caf2864206fe30a3c2b189018c0a48f0ac64205e628abb4219081ab068ec92a640256618c8911430c22506401e227) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc2a288a4a464a680866042210a8ec6024ea380a4bc29900ba8948cf2b06042ea22952122450c12c08c1901881e069) h2k4Z)
 (h2k4U 0x280b23021ba32a9293119089a04233c8099318620f2ac86204b0b813cab2188131d508f08ca6420a930a3c23290982e44250eca86420c709443b2a19082b5a2524442c0a88511303801e0e8) (h2k4N h2k4Z
 (h2k4U 0xa0806ac4ac4a84624622810eca846210348a3c32299084081314149112422c0a84941883801e04a) h2k4Z)))
 (h2k4U 0x4c06a2e8caea086ce46e8a4a826420e92b0426052ba03a2cc109814ae412ea8c26405078223cac091814ad808eb30246052b503caa31890141d10f0a8c62403b32443aa309900ecc890ea8c426045b20bc22b18900ecc510e8ac26403b31243a2b1098116c42f0ac864203f8a23c2b21188130284f0ca864203f8923c32a11881302450eac846203f86443ab219081301850eca846203f85443b2a1908130145093028c1283801e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x846ca4682ca60ea48c20a864210cea86420db908bc32a1188369144f0ca84602d9e50bb42a19083690c4ed0a86402d9e30c3b2a1900b6d06390580c4288891282c01e0c8) h2k4Z)
 (h2k4U 0xac486a8c08eac4c4a26422680f08ca6240b0b813c23298902c2508f08ac4260b070943b2a19082bd2850eca86420b049443b2a19082c098924442c0a28511303801e0c8) (h2k4N h2k4Z
 (h2k4U 0x2291b0a329022a980a19190843b2a1900bf7c250eca86420f2d08c3b2a18903f08a2f0ac82640fc218f013028492230641444a01e089) h2k4Z))
 (h2k4U 0x10a8cca08602a4c864a6e4822640b30e864209198842b3a19009764232aec864205d889432a399082439c10ace846028ec6842bb21900a3b1610eac864027244c43b2a11809c91290eca864209063842b3a10982318c52aec842068c630bacb219081828a50b2c8460260a28bab4a11881828650ad28640260a18d0522450c0a909201e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x9a9328a9b2029b20118920843ab211883c8a90aed086240f36a0e4160422c1228521303101e049) h2k4Z)
 (h2k4U 0xa08a0406a2c626ceca64228840f0ca84620b5720c3ab219082d5c432eac82460d1c913cb2a10983471858251109302a41483801e088) (h2k4N h2k4Z
 (h2k4U 0x12a29a22a8919a0908060520c510a302a4248611303801e00b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRLLR : E19B.Tree :=
  h2k4N h2k4TRLLRL (h2k4U 0x6ea084cc046e8a0eb088d062ec68a424212b08e64200b9504ac3a190802e520f0ca84260063413c32a190801150330a8e64200b9304c2ba190802e4a0ed0a84260063213b42a1908011482ea90c4620063123aa431890011442ea8d046200630a3aa341890011422cb08e64200b8d032c3a190802e32130ca84260062c14c32a1908011302d0a8e64200b8b0342ba190802e2a12d0a84260062a14b42a19080112832a90c4620062924aa4318900112432a8d046200628a4aa34189001122292f0c64200625424bc3099001114292ed064200624c24bb409900111228f30c64200623423cc309900110c28f2d064200622c23cb409900110a3841881901e404) h2k4TRLLRR

set_option maxRecDepth 100000 in
private def h2k4TRLL : E19B.Tree :=
  h2k4N h2k4TRLLL (h2k4U 0x43219193ac322b10a3a2bb098193b21908804c3b2019080e43130ec860420390a4c3b2190080e42530ec8642003908cc22b190800fb20a8f0c0642036c42a3c3181080db08a8f0c6402036c12a3c3190800db03290ac642003ea82ba43019080da90ae90c6042036a22ba43190080da84ae90c6420036a0a4c3a819080f230930ea604203c8a24c3a990080f224930ea642003c88ac24b190800f96108eac064203654423ab181080d94908eac640203651423ab190800d94328f0a064203c4c4a3c2981080f12928f0a640203c494a3c2990800f122a912c642003e3843a2b019080d8d10e8ac60420363243a2b190080d8c50e8ac642003630cba42819080f0b12e90a604203c2a4ba42990080f0a52e90a642003c28bcc22819080f070f308a604203c1a3cc22990080f064f308a642003c18e416001e503) h2k4TRLLR

set_option maxRecDepth 100000 in
private def h2k4TRLRLL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca08a8c6a8242644620f2ca86241056296034249111304a2230609501a01e02b) h2k4Z)
 (h2k4U 0x3b213a9993211a2a32990080884323a9081b49a42d0e8a4620b64623c32a1081b20982cb08e4602b9c2a32c239810b418a4ac90e6024c861c2ba4311882d00698251130422c82905101e0e8) h2k4Z)
 (h2k4U 0x3180aa29b28139a393b2209118843b2a1900a4f5030eac8640279510acc32180924ea612eac864206bc90cbaa319081fda22e8b2c240692668343a2989023f184d0ea8640279860cbaa318901ad9252ea8c640258648bc32a1900a390e10b2c862408be3142cb219009bb0c32d08a642067229434a2990097c8a32c8ea64206ac1a4ab23990818c0652ac8e640257218e0522430c22905401e247) (h2k4N h2k4Z
 (h2k4U 0x30a2a81a2a3a9321189b10843b2a19083d15050eca86420e445143b2a190839c130f0c8a4620e504949110c28c0a84941883801e089) h2k4Z))
 (h2k4U 0x338ba29aa130b2a22931b89918108042b239890140c250ac8e620450308cb2ba1890140a452cae8620450290cbb22990814d98912c8a62405266144b229881149982f2a8c46204b24a3c322990810c924f0c8a640243248c2cb2118812c8c92d0a86420432314b42a190090c8c30eca864204e81c43b2a19081268690eca862403941943b2a18810e50638254124310a801e226) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3182b32a981220920a1899033aa411883834252ae906420e0c892cb421180b83142ed3086402e0c30a43b49908380864ea92c6402e0218e0342450a4248611302a01e0c9) h2k4Z)
 (h2k4U 0x30a1a82181ab1320b11a10a8843a2b0109ac750328eca2604b365843a3298092841432ea8c4260ade4943a329018acf8e128eca6402b2630c2ba311882cc0a9214490c308912226401e0e8) (h2k4N h2k4Z
 (h2k4U 0x30282a9a8231092218909843a4b19083fa249244450a310a0a24621421c01e02a) h2k4Z)))
 (h2k4U 0xe88602ea082cce46ac8464ea62420ce92a260435ca84b3aa18108a22852ce8a42062c8a0b3ca289810d72612cae86042288914b23a90818b22432ea8c6240346893b24a88190d71a0d2ea864022886234ba290098b2182ed28a206435c5834aba19008a2148d28ea40262c850bcaa319080d1928cb08e64022982a2b42398108a60a4ca90e64022981a2b24398108a60658250508b103401e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe24cac44e20868ca86a826420aed086420abb08c33aa190836d222d0ea86402d5a50b3c2a1180b568c390580c22904c0a81901e088) h2k4Z)
 (h2k4U 0x10a40eaca0686ae28c86c262842410eca864029b11443b229900a6c4312eca846209a6914bb229188269a252eca826049ea60c3b2a19082399510eca8640289450c3b2299082399310ec8a640289448e0341488c22903801e127) (h2k4N h2k4Z
 (h2k4U 0x40192bb298a8b1a08921a10022bcb0109becd410ec8a6240f7f243c2a309183b8c830e8ac2640f63123c22b09183aa4430eca84620fb051424c0a8494228621303801e0c9) h2k4Z))
 (h2k4U 0x28182009329a2b2b3a3b1a091908432a399081d71c12ace8640275c68344aa19081a2184f308a640268860c33a288119e816112ca864026aa50bcb2291881aa9250ec8a02467a038434aa11809aa8c2ed28a64206aa2943b2299009c80710ce8a46027201a51122444c22908881e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x31321ab12aa212a1890988043b2a19083b25090eac84620ec7123c32a18903b0990f0ac86402eae4a60520c30c0a88941443801e089) h2k4Z)
 (h2k4U 0x48ac84a8ca684c66ca62002420af08c6042c870c4b4229890320a8512ac84620b9c5244ab218812f81428ecb04602adc1a3aca31810b150658250530320941902881e0c8) (h2k4N h2k4Z
 (h2k4U 0x3012ab299a8a09a12189003caa3190840d92380d052442891230621503801e02a) h2k4Z))))
 (h2k4U 0x1b023a92102bb281a093b328ba288918324ac019087b680c8b3006421ed903c2a30118874610f0a8c04621cf81244ab809187cd8090b2e02461f3503c2a301908735110eca8642011f2443b2a11880504850eca846201b120c3ab21908047c510eac846201411143ab2118806c442f0ac84260124a43c2b21890066a88f0ac8624012ea13c32a1098049250f0ca8624019a923c32a189004ba450eca862401f08c43ab210980511910eac862401986243b2a10980511510eca8624019852428c09243801e305) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x283229a9a31b2a33908921908043b2c990835ab212eac84602d6490c3ab21180b092292eca86402bea88bcb2a1908359184f0ca86420c244c3cab211882fa9258150322450a41483801e0e8) h2k4Z)
 (h2k4U 0x3923229b82292291b329b01888903cb228901a66b20d0ea86420706c42b43a19082603030ace862407ec8c33ac218901fc930ceb0826409984a43b2a11882010d0f0ca8642099230b2bc218901f98b0cb0e826409942a68150422921841901e147) (h2k4N h2k4Z
 (h2k4U 0x301a2b8ab1a1a1328a19108033caa09183e4f010eca86420f32c0c3aa3091839fa22f0ac84260e7e50c8312430a2244641243801e089) h2k4Z))
 (h2k4U 0xa831ab242033ab993a1a19090844bb2181099ec610eca8642067911422cb09181a31a0f30a8624068a6133caa09811a2182f0c8a240668648cc32a18901988e0ed2a8462064a313acb2090198e8c2ed28a240656a28caa33918818b0690cae8620459018e0342490a22245401e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2811b00ba332b228a1a11098322c49900b97620f2ca84062e37823c3229188394428f0ca86240e208a49110b02a1250621243801e089) h2k4Z)
 (h2k4U 0x48c0a06ca882e6eca2a684420f128a0264bcd183c32a18902ea442d128a2064bcc984c32a09902ea242d30a86240a141c3cc2a09902850698150924310a21442881e0c8) (h2k4N h2k4Z
 (h2k4U 0x4ca0a08a6c8a86262842410e92c6403006923c2349881401923244430a310a0a24621441c01e04a) h2k4Z)))
 (h2k4U 0x8ea2c0cae64c468aa88468c2462200af08c462049bc044a3290818d5e05128ca426035780a42cb81909265412ec8a2604389414bb2289900e2502f0ca84620377113c32a11808ddc42d0eb22064496c83c32291808b1b04f0c8a46202c6c0cbb2a19080de2852eca86402378a0c3b2299080b4a250ec8a64022d288bc32a11880b2944f0ca846022ca50bc3229908125130f0c8a6420348493c32299008d212324428941883801e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30a982a3212ba8bb21902089902bc321188345b10af0c86420de6c23c2b2118836f230cf0a82460d346433c2a189034c988f0ca86420de060bc32a190836f8b1a054108a42490c41a01e0e8) h2k4Z)
 (h2k4U 0xa08080a886eaca28e44626c4210eca82604a7120cba32909829ba250cea86042a665843ab2189029a0e0f0d280462a5430bb42298092840a30eb282640a001a4324a9900a81063424450c302a22506101e108) (h2k4N h2k4Z
 (h2k4U 0xaba0b32aa1822a01911908843b2a19083ebb050eca86420fcec0c3ab211883ed8a4f0ca86420fb6196815042292230641283081e089) h2k4Z))
 (h2k4U 0xa0c4e686cac48ae26ca8422486012ec8a42608338223c4b018921ad4130ca860427434243b228918173488f0a8c246065f20c3a328918158448f08ac246065910bc2b219082132290eca8642080c523c32a190821a1450eac8642074e4a424c0a84941903801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6ca2a8ac624e4648462820090af22046f234843ab218903c85090e8ca4260f010949110b0291228611503801e069) h2k4Z)
 (h2k4U 0xac68e68ac8c4c264a468224010eac84620cd69243ab21900b322430ea8c6402ce288c3b2a1908313988f0ac84620cbc5243b22990833913140c8514428c12903801e0c8) (h2k4N h2k4Z
 (h2k4U 0x9b2809b21baa011108a182bc321098412b039058108a9052124308a81c01e02a) h2k4Z)))))
 (h2k4U 0xa804c0c8eac4a6e807082ea70c4624212e8b06420117304ba429908045ca0e90ca6420115223a4329900844c82e8b0c642010310ba2b41908040c22c8eb06420116d0323c29908045b21308ca6420114c24c2329900844b032a90c642010290caa341908040a22eca926204110703b2ca18810441a0d30a864200fa6234baa109804398512ca860240ee60cbab2189003514512ac860240ca50cbaa3189003512512a8c60240ca48c2bb218900350c4eb2c860240ca30c2ba318900350a4eb28c60240ca28e05442901a01e325) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3092aa01282191a1889068150422c0a48891844c0c22a01e00b) h2k4Z)
 (h2k4U 0xa8ca82e6a06c884aca02664420f0ac84620bf6a433ac2099032fa830eca86420bf6523b42a189032f943c04c108a448a1844c01e088) h2k4Z)
 (h2k4U 0x3029a182392a8b0a3ab190a18902bcc30819259b80af12c062495ad043b22990823d3092ec8a6402944a0cba3299009dba492e8ca62047a890c3b2299082591910ec8a624083a6143a32990820c9490e8ca62407ee513c2a31900a4b1290e8ac62407c24960540c89142303801e187) (h2k4N h2k4Z
 (h2k4U 0xa48aac828c66ea6822644010eca86420ef520cbaa319083daa30f2ac84620f665250514428c0a88911903801e069) h2k4Z))
 (h2k4U 0x28201b082a39b10ab9b2b89912082bc4a118816be210ec8a426056509422b38981169a2308ace46205ac704ab3a189016a9a0af2c8620456a60a42b38981164922ad2e8624059c3133ca290981648a4a90ce420659828d1122442c12901a01e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b29a32b292310a1190988043ab2190838ec432e8ca4620e344a60522430c0a90921443801e049) h2k4Z)
 (h2k4U 0x3291b8190b21b193b2a0aa108032cc21900ae7700c8b126204b978844b2289812e3e04f0c8a4602b7f0a3c2b218902e23032eca86204b8488c4b2a09812e894320c50a4248621243801e0e8) (h2k4N h2k4Z
 (h2k4U 0x282301a18b310921909a2843aa319083fd22340c9112424c1288941303801e02a) h2k4Z)))
 (h2k4U 0xe0ca468caa86ce428426ce8a226400912ec062444b60243cb1809112d412ec8a2460305444ba3290980c15090ec8a26402d72243aa309180be4830e8ca62402d71443a2b10980be4430eca8462038a6243b2a19080d71850eac8642038a5443ab211880d71450eac8462030c4c43b2a19080c312909302a42483801e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28a4c80a8ec686a4c66042a240ecb084026d050a2c3b21081af2424b0ce82640b3908c3b2a189036a9250eac86204d6e48bb42a18903648a50ace84602d921a432ba1881366063c04c0a0a448c1885401e108) h2k4Z)
 (h2k4U 0x18b932a1b2ba3a31098a922909803c32a190827e0710eca864209f61a43b2a189027d8650eca862049f618e2150490c42c06801e087) (h2k4N h2k4Z
 (h2k4U 0x32928b32a2a11a301a11889032c3a19083d2248cb0e86420fa06468150422c0a244a0c41c01e049) h2k4Z))
 (h2k4U 0x32a3882993931a2b22b9191a08803ac32118820470108af2062480f883cb2a09902036032eca8260464d414bb2a099016ad030eca8264064f0943aa3190816b4230eca84620712c0cbaa319009c52230eca82640656613cb2a190816b982f2ac8640271650c9112288911303801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1229a329a131b29a892088023c2c8901bbe5210eca86420ef74144b2a1018bb9144f2c8a6240ec44c60322450c2290891823801e089) h2k4Z)
 (h2k4U 0xa0c6ce8e8ca486c62a68442200cb2e84620cc3c04c2b21900b30504d0eb20264cb4c843b2a1908299b030ec8a4620ca08a4bb229081aed222f0ac84620bbc513c2b20901ad09430eca86420b24493c3228901ab412320c490c284941883801e148) (h2k4N h2k4Z
 (h2k4U 0xa932a11ab2a01a0a111883c32a190840ca51a054108b0462130308a41a01e02a) h2k4Z))))
 (h2k4U 0x329a38211b38b1a2a03b1ba289290843cab0109890460cb0e8620423f10b2c23988108f4310d2a8624023aa1244b2988108e2612d0e86042236914b43a180908d2432d08e604223289344aa190808e989092ca60242385834c3a190088d948d30e8620423450b4c23990088c928aec9246022301a3ab24901888c06582504c40d02881e1e6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc68a0860e826c502ac4a224680e8cb26420d918843b2a1900b434232eac86420d729143b2a1188308a290eac84620a96893c2b219083341314148914302a41483801e0c8) h2k4Z)
 (h2k4U 0x30929009b399232ba9b2220188902b3c2091820b310cb0e86240836c2343aa09902753032a8ec24609da98343aa09181d8250cf0a8624076c922c3b2190824a244f0ac8426095a8c432ba09182739910eca846209d81c68150422490c22a01e147) (h2k4N h2k4Z
 (h2k4U 0xa08086ea4cc2c844862264a10eca86420f446243ab219083d31490ec8a6240f724c505244430a302a12503801e069) h2k4Z))
 (h2k4U 0xca8ec8084aa82c06e2e64264642112e8a642073b1842bb210819954430ac8e260467908c22b490819d19c0f2c8a462068a613c2b210981aa94512ca862046a850cc32289811cd0e10aec86240574314aba319009c60b0eb08c246064a2942a3b18901770652a8ce26046a218e0544488a0a504a01e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30232a08229bb3289a1191083c2b20109b9c94312ac82064e76383b2a4189039b0b0ae90c4602e6a1a6094444508a82941884901e089) h2k4Z)
 (h2k4U 0xac208c6a048a8eca6c864246210ec8a6240c4b4143b2a190830ba510eca84620c089243b229188310a28f0ca84620b06523c32a19082a3944f0c8a4620b164a3c32299082fa125224430c302a11903801e108) (h2k4N h2k4Z
 (h2k4U 0x1231a31b222909890a84bb2a1810c0b1918150920c30c0a88941443801e02a) h2k4Z)))
 (h2k4U 0x1b4130212a139a8ab3ac39a1890833aa498811402c0d0ae824064f2a843b2a189012e284d0ea864204c498432ba18108fd2450cae842064b890c3aa310188c5a250e8ac402641288bb2a498091401c10cae820464f2683c32a190812e1890cea862404c458342ba19008fd148d0ae840264b850bc2a311808c5928f08ac420641248c3b2a108193f0e0ead0846023b0322bb4210188ec0c4ed08a64204582c3b42291880db8a8cf08a426036e2933a4291880ce868ec90a426033a193b24290818da0638250520c50c401e326) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32a0932a2bb183289201a1190832c3a1900b7ac250eca86420d2908b2cc2190837e8e10eca86420d9a3143b2a1900b660c30eca86240da42943b2a1900b5e8a2f0ac82640da4193c2b21180b5e863a0540c12488c1904a01e128) h2k4Z)
 (h2k4U 0x382331810a9ba3a3129a09290843b2a0901aaca230ac926402aa8704ab3a19082a89a0d0ea84260a2661343aa1900a959830ea8c4062a1e48c2ba30118a878a38151122442c22901901e0e8) (h2k4N h2k4Z
 (h2k4U 0x6ca8c4aec2086862086a4420ead084260fb6c442b3a10983e8a490eac86420fa890e8150422891824a0c41c01e069) h2k4Z))
 (h2k4U 0xc24a88acac8ac620c4a680624420cf0a8024682d0c3b2c2081920b428a90ec20648ba382b3c2091821d0c4cb0e8420687430c33aa01892288a8d0ae860428a21c68150248889904901e0e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa2ca68ca60c6a280842442610eca86420f428c3c32a19083d00b10eca86420ee82964160422c1288540c21a01e069) h2k4Z)
 (h2k4U 0xe0a4c866ace48c64a82428620112ac86420b95814c32a18902e5508f0c8a2460b8f2143a3289902e3c48f0ac86420b9a8943b2a18902e692908b02a2250641443801e0c8) (h2k4N h2k4Z
 (h2k4U 0x2b1a09231aaa0129a0990843b2a18814130c3a0540c12508a188488b01901e02a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRLRLR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa068aca6a48268242400f0a8c642105c4a48910c30c0a9092224611503801e02b) h2k4Z)
 (h2k4U 0x381a32a28b289b2b1191a08900343ac8091b4fb20f0c8a6420bf4c14baa310982faa24f2ca84260bfe513c2b218812ac142f2c8a6240aa2493caa31810ae512380d0921430921903801e0e8) h2k4Z)
 (h2k4U 0x1ab28228339233b0989ba10a0990233ac98902545210eca8640293f08c3ab21900a42a490eca8640276e8a43b2a1908226984f0ac846208c85243b2a190821f144f0c8a642077e4c43b2a19081d09290eca864205b44960522450c0a903801e147) (h2k4N h2k4Z
 (h2k4U 0xe0c608aac668ce4862a244212c8ae6420f608a3b4a299083d8960f0ac86240e8250b42a39900bae122ceb084260f5c31432ba18903b28c30a8ce6240e6a18e034444909304941882c01e0e9) h2k4Z))
 (h2k4U 0x84e6c48eca6ca8c4e2ca6a84026020ed08a4260493213b42299080d1482ac90e4620493122b24398900d144330c8a2460492c14c32291880d130328d0e6420492944a34389900d1242b08d226404924a2c23490980d1122e90d262404922c3a43489180d10a388510a21c01901e186) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x608cac84a66a82c422a486010ea8c6420e2708c3b2a1908385248f0ca86420e285248914302a4224611303801e069) h2k4Z)
 (h2k4U 0xe0486acc4e6a8648ac68242200e90ca4620b65c03ca329180ad8e04caf126420b58c843b2a19082c5b030eca84620b3c8943ab21900ad0942f0ca86402ada4c3c32a1180abb9292444908a88941843801e108) (h2k4N h2k4Z
 (h2k4U 0x30298ab33211a1128a188043b2299083fbc2322450c0a8492230641243801e02a) h2k4Z)))
 (h2k4U 0x30a2a9bb02a13b42021c3a91909082cc3a19008f5e210eca864203d58143b2a19080f4e030f2c802643d11833ac219080eac430cae864202cf09432ba190809cc22aed2820643d0a84bc2a11880eaa832cea846202ce894b3aa118809ca230cae860243ce683cc2a11880f31832cea806243ce5834ac219080f3142b30e864203ca492cc3a19080aa9230f2a846202f02a43cb211880918a2ceb2864202f01c2bb4a190809186342490c42483101e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc48c8a2e2608ac46a660244820ead084620d12c442b3a09182aba510ace86240cb09243ab21908333a430eca86420dbc2c43b2a1908372071a054108a24609283101e0c8) h2k4Z)
 (h2k4U 0x48a8cae624e06c4a8ea88026642130ca864209f2c82b43a11881fb310caf0864207ecc232c3a19082103050eca86420838c0ab3c21188253a90f0ac864209cea0bc32a1188279a24cb0e8642094e5243b2a11882739430eac864209e64964160422310a81c01e167) (h2k4N h2k4Z
 (h2k4U 0x4acca2ac460ca48062286840cb3086420fb43843b2a19083c88c50eca86420fae30b43aa18903be0a50cae82640ef81968150422c12488c1904a01e0a9) h2k4Z))
 (h2k4U 0x3a131aab212a1b121b2a09889003a2cc01099f9e40f28ac26407e58422cbb10189f8d80f0a8c62406e32443aa31098184482f08ca26406e71243a2b10981814430eca864207e09143b2a11881f7a310eac864207dc61424c0a88541283801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa86ca86c864c4a424622800f2ca84062ee18223ac48109bb7d20f0ca84620e5b0a3c32a10983a3424f0ca86240edc9249110b02a1230621443801e0a9) h2k4Z)
 (h2k4U 0x32ba101a8a31b1a93218a1108032cc2190832970108af20426c9f883caa31900af0604f2c8a6240a2980cc32a1908325502f0c8a6420c8b093c32a1900ab6c22f0ca86420c92c0cc32298902e022530ca86402aee88c4b2a1900b2a14324448a2250611303801e168) (h2k4N h2k4Z
 (h2k4U 0x332a1b9a8b11a9212088043a2b118840d9298148914422c0a488c1843801e02a) h2k4Z))))
 (h2k4U 0x1b8b292310ba82b8b2129c3b1a190832a3c9908082b80cae92640220ad032c3a1908078b210eac842601c8c143b2a1081872302cea92604220ab0342ba1890078aa10aec846201c8a2433aa1009872282d0ea862041e29842b3a11808722490cae840621c89142bb2019085ba290eac8046216e8943b2a010985ba22eca92064220a70432ba09900789a0b0ec864201c864343aa01098721830cea826041e2582c33a1900872150d0ae804621c8512c3b2181085b930f0ac8406216e493c32a100985b9230eca820641e2382b43a18108720d0cb0e806421c8322bc32190085b8b0eb0c8460216e2a3b42a108185b8a2aed08642016e1c3ab42118805b868ecb08426016e19611424851081e445) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x38309aa9321b22b2a1a189108032c3c990835ab210eca86402d56c13c2b21188355b030eac82064d78914bab20118a902252eca80246b0888bc32a0091b5e182f2ac82064b08493cb2a1009a901238251121442a41483801e128) h2k4Z)
 (h2k4U 0xa88ca6ac8e6c2e4a642e4622400e8cb246029b58843b2a190826c6050eca86240789094bb2a190822b2450eca864029a490cbb2298901d7a250ec8a62047aa88bc32a1890254984f0ac862408a0513c322990825e130f0ca8624067e4950322450c22903801e167) (h2k4N h2k4Z
 (h2k4U 0x2b181b092b89b22a109218802b4c219083e7f00ad0f20264f9cc83c2b21881389b050eca86240e26c0c3b2a19083a82250eac86402e7c88bc32a190839f124f0ac86402ea048c8311430a2250641483801e109) h2k4Z))
 (h2k4U 0x201bb03299a3aab2021b29089108433aa11881b66090b2e846206db482ba34908197b422b0c8e64206dab0423cb109817b244d128a64206d864242b4891817b124eb12c24065ec30aa3c4990818e064ce930640263818c85143028c1482a01e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe6c4a88c2468c626a48240112ac86402e638143b2289183884850e8ca4260e2111422c0a9092188541243801e069) h2k4Z)
 (h2k4U 0xa8cae08082c6caea4642268410eca82604bf920c33aa1810b0216112ac84620b6e4a43b2a09183038e0d2f086402a5430c3ca298902b08b10cea80642a7628c324a8118ab10634444909302a22506101e108) (h2k4N h2k4Z
 (h2k4U 0xac08602cca2a4268424860f0a8c426101d0943b2a1908406a5124442c0a848a188511303801e04a) h2k4Z)))
 (h2k4U 0x3201b22a3b1aa39301b88a90919084c2a399081394c10cea8620445920b42ba1809116442cb0e864204e2c843a32988113830290d2a20464c2a8433aa190811c2892cea862042f6a0cbaa319081022292ea8c60242f288c24b28901930960d0ae862404705134aba18090bd942f28ac6240408493ca2b18810bc9230eca864204d2382b3c219080bc0c8cb0e862402f03132c3a18810bb8c2ad08e64202c02a2bc23189011a8a4af08c62042b628baa43190811a868ca90e62402c0193aa4318090ad863815090c2506401e326) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2289322b1b228320a90189190833ac20901b79c24f0ac84620c7f08c3b2a118837c1450eca84602d6e50c33aa11883700a30eca84620d961943b2a1188356063c04c0a12508a1884c01e0e8) h2k4Z)
 (h2k4U 0x1b20aa22bb131a211a9118880243b49081aa6d210eac84620a974143aa319082a4c22f0ca84620a8a613c2b2190828e93122450c0a90891483801e0a8) (h2k4N h2k4Z
 (h2k4U 0x1bb3a29a0a290b2a0a91188043b2a19083f49910eca86420fba60c3b2a1810bb21432ec8a6402ec848e03414890c308a12503801e089) h2k4Z))
 (h2k4U 0x21ab38a31ab390ba92219109a80324bc0118a28e81128ca42608a182244bb1018a27d80f28ca426089d443c2a310981a9c90f0a8c246056d223c2a3091817d482f08ca2460883123c22b091821c4430eca86420746a243b2a19081e6a850eca8642084c64424c0a50511283801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe06cca6a80264c8a26884420ed2a80426f34583c2b21810b84870b0ce84260e1a196054249110b10921842881e069) h2k4Z)
 (h2k4U 0xa8ae28c6a4c6c86c46244820090eb24206cfd4843b2a190833ed050eca84260bd26143b2a19082d21830eca86240cae5143b2a18812d79432ea8c6240c304c43aa3180929012380c8914308a42243801e108) (h2k4N h2k4Z
 (h2k4U 0x2b0b2299380990209a8a1033c2a0990412b119058108a82891424a0c42c01e02a) h2k4Z)))))
 (h2k4U 0x3ab21c11202b183218a2c12bb0a889182a4bb0819069e80a8ed264021a5883c22b0819068e10f08ac02641a382244ab8819068580f08ca046219f443c2329018867d090eca864200dd2443b2a11880374890eca8642017720c3ab219080504310eac846201410a43ab219080634230ec8a64200fea443b22918803fa890ec8a642019ca143b229188066a510ec8a642019a923c2a31908052a30f0a8c462014a8a3c2a31908051990f0a8c46201466243b2291880661510ec8a642019852444c09243801e305) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe0846ac84ace62ac6422a6480130ca84260c9d8244ab21098327508f0c8a2460a29223c2a310982f04830e8ca2460a291243a2b10982f0442f0ac86420ca28a43b2a190832892909302a4244611503801e108) h2k4Z)
 (h2k4U 0x22b0b28a0312a0299b21119908842ba3118825a6050ae8c460296980cb423990825ad40d28ea64206ad4134a3a99009ab502aed0864206ad112bb4219009ab442b0ce8642096aa8424ab99081ab285092ae64026aca0cb3a419081ab2252ce9064026ac88a42cb19081ab14490b2c64026ac50b4ba4190825a124d2e90640296848abcc2190825a0c4af308640296830bac3499081ab0a4eb0d264026ac28c890c308941901a01e287) (h2k4N h2k4Z
 (h2k4U 0x322b2821b0938998a8919203a2b48109be2e210eca86420efb08cba3298903daa24f2ca86240f846150924444c0a88941303801e089) h2k4Z))
 (h2k4U 0xc86a8ca40aeca08686c424264210eca846205e5824c2ba1900978ca0c8eb224065e108b2c239908178b410e92a24605e091343ca8981177142d0eb224065de48a3c4a89181778c48f0b226405dc29505142828c1881a01e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29a2a9bb90a30aa090b190043ab219083934432ea8c4620e488a50522430c0a90911483801e049) h2k4Z)
 (h2k4U 0xc2aca60ac68a086ec886424420f12c80246bc7183c2b20118ab2c22b0d282046bc6a84c32a1018ab2a232f08a2640a4c2a33a4298902930718150924310921243081e0c8) (h2k4N h2k4Z
 (h2k4U 0x332282280a298aa11199083cb2a1900bfeb030a8ce4602fe688bb42a1180bfe0a38150924442a2250611301a01e06a) h2k4Z)))
 (h2k4U 0xa4eeb02c86a4a68c0eac8864602420aed0864204668923acb0819115960f0ca84620392523c2b209180d0944eb0c8426037c50b2bc21098108128caf0864203be4922bcb00991158e0ed0a86420392343ac3210980d08c4f0ac8246037c30b3ac209181080b0ceb0846203be29433aa09900c18710eca862403061a43b2a19080978659058108b10a201e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xaceac8086c84a0c4a62466422130ea86420dd1183a2c31180b05c42ea8d06402c1708b2a43990837438130c8a4602c16c0cb42a1900b05a82d0ea86420c1461343aa1908304983128ac4620dce4944a2b1180b14123092ca6420dce31424b29900b140c32a90e6420c14194aa43990830486381511222508a1482c01e1c8) h2k4Z)
 (h2k4U 0x2bb092b2022b0b9ab191889203c22b1908290e04f08ac6420a414243b2a19082872850eca86420a3e9143b2a190828a98924442c0a28541243801e0a8) (h2k4N h2k4Z
 (h2k4U 0xce42aa2c8ea4688608244620ecb084206f4909433aa18813f28c2f0ac82460fc8196815031092222611282c01e069) h2k4Z))
 (h2k4U 0xe0a8e462ca8e6c0a4cca668242408b12c246082ec83c32a098120830290b2c240682ea83b42a09902082850ca8e42605708942b23908195c2230cea8642083a58342ba18811d5142b0c8e240665448c3b2a1900a0e8e0cb0e86240754312b42389181950a4ea90c462058e1a32a439098159064c8b0e420656418e09414830c2506201e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x31b22a213029b090a2919884bb2298903c18e0cb3086402e1a30b2ca398813848a2b0e926402f0418d0321430a2250891905201e089) h2k4Z)
 (h2k4U 0x2b18201a3a9313209b2090992843ab219083352250eca84620c466143ab219083081510eca84620c564a43ab211882ed925224450c302a42483801e0a8) (h2k4N h2k4Z
 (h2k4U 0xcaa086cc6a868428464210eca862410405143aa311884101292245109302a12488c1903801e04a) h2k4Z))))
 (h2k4U 0x3ab9c202b3a211b281b10ab98a108433a299080c54888f2ac246031a98432ba10818c62430ea8c426030e89432a398090c2a232ca9006242fc704b2ba19008b69a0d2ea842602a2613a43280990bf960f0ac860422f2543422b90188b41250eac860422e6383b42a11880b10c8eb0c862042ae30c33a291808918a8eb08c426028c293ac23108189c8a30e8ac460229c1a43a2b188108c86340c450c308a401e266) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b11a310a2a2b03291809a1908433aa1098347c230eca82640da4c143b2a118835eb02eb0c84602d8c30b2c3a118835f063a054094228621302901e0a8) h2k4Z)
 (h2k4U 0xc4a8ceca62848a2a6c48620640210a8ce62409e50942a33988127942328aec62409e4914a2bb188127924312c8a64209a06244b22989026398512c8a620498e60b3aa4190825f128cea90624079e4933aa418811e79232af08642097c324abc218901e78c52af08620479e30e0950490c42a01c01e1a7) (h2k4N h2k4Z
 (h2k4U 0x8acc028664cac68406a82240af0c84620f8ac42c3b219083e73050eca86420fa88964160422a09424a0c42c01e069) h2k4Z))
 (h2k4U 0x3a882b1ba92300b23299a21908903ac3210981bab10eb0c86240744c13b42a09181e1290f0ac86420780a0c3b2a11881d8130f0ca8642076c493c32a19081dd8b0f0ca8642078a1c641604228a1423101e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x330a82282121b32a2899909043b2a18813a7302f2ac86024e8e50bc2b219083a68e10eac86402e9430bc2a311883a48a8ce90a6240e90196054245108a90921844c01e0c9) h2k4Z)
 (h2k4U 0x28382a2039ab0b2b0a1890911823acc0190b1b540f0ca86240b5510c3b229188319a88f0ac86420c48523c322989031a131814910a302941843801e0a8) (h2k4N h2k4Z
 (h2k4U 0x29221a82a231018908929843b2a190840ca319058108b04a2150308a41a01e02a) h2k4Z)))
 (h2k4U 0x342a101a2b1239a89baa093b0990804a4329890149f0108eb26240525883cb2a1908148e028af12624050d484c2b21881128d052eca862403b540c3ab2109812b4250eac860423bd08b2c3c9908143320f0ca860244a2c243ab219080ed3032eca846204ac8a4bb2a19008ef2230eca862404ba6143b2a19080f19832eac864204ba524bab218900f19430eca864204824c43b2a11880d21292eac842603484943b2a19080c892322450a42443801e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29b0a322a93b021b22900999084c32a118837b4512eca86420d19114bb2a1908352c430eac84260dc41944b22898137e86388580d02824a0c82c01e0a8) h2k4Z)
 (h2k4U 0xc40e64a8ea6c86ce4862422812eb086402aef283a42b1900abac82cae906420aeed04c23299082bab050eb286402ade50c3a2c98902bb124c8f2a6204aec30b2ba499082b78a58251111290889881c01e108) (h2k4N h2k4Z
 (h2k4U 0x322a1a1a9b10b291812100883c32a09903f81490eca86240f4a50cb42298903f80b12ce8a2640f4a28c2b3a10983f70650eca86420f1c18e054848914310b02286101e0c9) h2k4Z))
 (h2k4U 0x930183b1b13923a9ac221a90883cc2a1098238c60f0ca8624087f10c3b2a1188189c22d30a824608e2984c32a099021fa432eca8642062688c234a9900a409a112ca8642090060c4b2a19081631230eca864208fe383cc2a10982318c2d30a842608fc2943b2a19081a20a312ac862406721c3cab2099019c8690eca8642057818e0542490c42885101e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3829b2b1a211a289890aa10043b2a19083afa28f0ca84620f26523c32299083b99310eca86420e504a48914422c0a90911843801e089) h2k4Z)
 (h2k4U 0x40ce86aac6aa64cc842826420130ca82460d1b8244ab21098346d110ec8a2460c1b223c2a309182c1482f08ca4260c1b1443a2b10982c1442f0ac86420d0a8a43b2a118834293109302a4244611483801e108) (h2k4N h2k4Z
 (h2k4U 0x29229aa89a209190860940c9111310a12224a0c81c01e00b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRLRL : E19B.Tree :=
  h2k4N h2k4TRLRLL (h2k4U 0xa06e82c80d04664aec8a0ce2c8e8644220b128e64200ad902c4ba190802b6210cea8642006582433aa19080126050cea8640204980c2ca3990802b5410b2e864200ad48343aa1908019508d0ea8642004941343aa1900812502ec92a6420047113b24a9900811c42ec8b26420047093b22c9900811c22b0c8e64200acb02c33a190802b2a10d2a86420064a2434aa19080122850d2a86402048a0c234a9908011a4508d2a640204690c232c9908011a2508cb2640204688c2b23990802b1c10ace864200ac68344aa1908019188d12a8642004861344aa190081218290d2a6420046512434a990081194290cb26420046492432c9900811922ed12a6420046313b44a99008118c2ed0b26420046293b42c99008118a3243101a01e484) h2k4TRLRLR

set_option maxRecDepth 100000 in
private def h2k4TRLRRL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6aa8a866428040486220af2c8640305a18e03414a114340a2230641283101e02b) h2k4Z)
 (h2k4U 0x311a3b28231a30b9a9a2908903a4348091b4ce20f0ca86420d3180bc2a318812a9c232eca86042b3a90c3b229908302a22f0ca86024d2a60bcb2a18902ac1434248514304a21303801e0e8) h2k4Z)
 (h2k4U 0x32282a1ac1b1389b22b121188900423b29908252f0130ac8604294142342bc8091a4db210eca86204772c143ab218901743030ec8a406290e8943ab2188122d2230eca8642079c6443b2a18901d21850eac846027565243ab210819ff9430ec8a46027d44a43a32989019a9250e8ca620460648c8311430a22503801e1c7) (h2k4N h2k4Z
 (h2k4U 0xcae808802a6c4ac46a8624210ca8e4602f5e88b42ba19083d79450e8ca6420f5a38432ba19083830c4ceb086402e9230bb2a411883a48a4d0a8e4602e0c28baa3411883a2864ae90c6402e8a18e0540c510a290921884c01e129) h2k4Z))
 (h2k4U 0x2cace6a8ca486086a8a4ec244062210c8ea2046544982b43a11880df250ad0e8642037c923c2b211880e3230f0ac8642038c8a3c2b21908125a24d0e8a20465446832bc211880df190caf08642037c6243b2a11880e31310eca8642038c4a43b2a1908125924f0ac846203662c3c2b219080d98a90eca846203661c43b2a19080d9869a054108b023101e206) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b3b22a33810a9a1a90990842ca31810b87160ae90c0642e1a1a6094444309302911882c01e049) h2k4Z)
 (h2k4U 0x28128221bb31b29a2b1a0908902434a81892d65410eca86420b574443b2288192d2284f0ca82460b0a513c32299082ce9318248309302941883801e0a8) (h2k4N h2k4Z
 (h2k4U 0xa082ac8028a4c286466420ead286240fec683a4ab1009bfa0a380d0924424c4288508c41c01e04a) h2k4Z)))
 (h2k4U 0xe0ca880a6a8c60a4c68c30e4644220b0f28264039f88432ba18810e76030d2e8602439b482cb3a19008e65090eac8460224f0a3c32a10818a3422b2ce8620439aa8434ba18108e62852aec8406224e894b42a10098a32232aec80642396582cb3a11880b3128b2ce842602ae4943ab201188e58e10d2e846202ae2a434ba10980b30a4b0f2862042ee1c2c3ca18810b106324444c42486081e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca08602a468c6c4ce8428624a0cb3086420db7c02a43c9900b6ae208b0f24602dab4843b2a1900b2a430f0ca84602ca90a32c3c990836cb210eac84206d8ec13c32a1098363b0330ca86420b42894c2b21180ad0a2312ca84620b424944ab21900ad092321442a2250641483801e188) h2k4Z)
 (h2k4U 0x2bb2283890213231a93298a19083c32a1188275b090eac820469d6c0bb42a1908275a910aec802469d6a0ac33a1180a75948ceb0820649d6512b43a1900a758d0caf0802649d631641602244c0a81881e107) (h2k4N h2k4Z
 (h2k4U 0xc286aca426a86c840a826420f2c8a2604fb418e2150482e02444a0c82c01e029) h2k4Z))
 (h2k4U 0x2818203b2a18b2a3292b98a1190842b3a09901ef4452ca8e26047bc88cb2a398109eb9c10ace860247ae68433aa11881e61890ce8a4602774584bb2a190819d9452ea8c46206c4494bb2a11881dd0e10aec846026c430c33a2990099d8a30cea8642061a1c4a2b389181698650a8ec24065a618d0324428c42849201e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc2a06a08c4aca4c6844282610eca86420ed58243b229900bb4428f2a8c6024e9a4c50321450c1290889483801e069) h2k4Z)
 (h2k4U 0xce40420a26e88a50cea6286420ceb286402c92a84bc2a19082f928530ca86420a52893b4aa1908324960f2b086402be450c4ab21900a949230ce8a6420c06294bb2a1900ab08a2f2ac86420ac2193423a9900b0186380d050c308941903201e148) (h2k4N h2k4Z
 (h2k4U 0xa88a4a864a6826040462210eb28620503c50b2ba4988140f0a380d1130428c8290921841c01e04a) h2k4Z))))
 (h2k4U 0x2389c3292a34129b892b1a238b09900423b49900883e212eca864201e381244bb018908358090f2c602420d50243b49900877d212eac846201bd444bb2a190806f5092eca86402161413c22b1098066488f08ac6420145213c22b109806d482f0a8c2460199143c2a31188051444f0a8c24601b510c3b2a0990051c310eac862401470a43b2a19080524250eca8642016708c3aa31098082a250eca846201fc6243b2a118807a9850eac864201fc5443ab2190807a9450eac864201c44c43b2a11880711290eca8642016a49302a42483801e345) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x328b22812a1a28b43a189118834baa18903592610eac84602d5c90c3ab21180ac7a230cae82604d78683cb2a189030e9310eca86240d763843b2a109835c0c2ed0a84260c2a293c32a09902e18a30cae84620b101a43ab219082910638150322450c22905101e168) h2k4Z)
 (h2k4U 0x329281321309a8bb1a3a19808a1043aa31908268b210eca8624080ec243b2a1908203b050eca8642099ec0bc32a10981d1228f0ca846207448943ab210981d11290eac846207444943ab2109820d0a90eac84620834293c32a109820d068f0ca846208341968150422941903081e187) (h2k4N h2k4Z
 (h2k4U 0x3012a3239a9931a2288919003c32299083d4984f08ca6240f065149112424c0a88941303801e049) h2k4Z))
 (h2k4U 0x486cae80c6a0c2a286e82a642410d2a826406aaa142cb209811a1a832ace824606a8914b23a91881a99a0d12a8460267060caba318091a916090cea620469e48b3ca289181770a4e92ac640259028b3a42918818b068ec90a64206a21950522442c22303401e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x300a2ab1a30aa2921191888043ab2190838ad050eac86420e505149112422c0a84941283801e049) h2k4Z)
 (h2k4U 0x332a0229901a1ab3b09aa110882cb4218092f42a10a8ce0426b9e88cabb209902ff960f0ac82406bf850bc322988128d122f0ca82064bf2383b42291882db8a8ecb086420ad81c3b2429900a860638448312424c22446401e128) (h2k4N h2k4Z
 (h2k4U 0xc86a68a864a424a228601128ca640300b813c22b18903fb42524442c0a508a184521303801e04a) h2k4Z)))
 (h2k4U 0x22901bb2b811b020b39a89328899202a4bc0118932e80e912c64024c9903ca2b0118905610f28ac24604a982244b38099131d80f28ac24604c5443c2a310980b5c90f0a8c24602d92243b229098103482f08ac42603b5143c23289900fac490e8ca42604a310c3b2a19080d52910eca86420356a243b2a1908130a850eca864203a89443b2a19080ff2490eca864204c08c43ab2190810e19109302511283801e266) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x64eca86caae4c0a64808226240f0ca84620c7e9133c2a0918379a430eac86420c7e613b2c21098379982d0ea82460d0e29432ba1098343865c04c108a908a1484c01e0c8) h2k4Z)
 (h2k4U 0xca8a8c04eac02686ac246648212b08e4260a83503c2b20091a87d02d0ae84260a82a84ac230091a87a83814910a310921841881e088) (h2k4N h2k4Z
 (h2k4U 0x23190a9aa18233102a11908843b2a1900bebc24cb0e86420f4108c3b2a18813f40a2f0ac82604fd018e815030292230641283101e089) h2k4Z))
 (h2k4U 0x28a82322981a2931c38b1921088433ca018921c5210eac826046f308b4baa09812202612ad08642087e914b2ba11881a62252ace80462872684bab219009ad130f0ac826406764943b2a189021f0e12af08240687a30cb3aa11809bb0a92aec8640264a28bab4211881a18650cb28460256e18e0921450c0a905201e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x302a99943b20b2b992120880423b299083cc700f28ca6420f2f80c3b2a11883c39492ec8a6420f0e4c49111428a2250891823801e089) h2k4Z)
 (h2k4U 0x233a28180a939b322891918a043b2a190830e4452ce8a6402c3888cb3aa1908337960d2ea86204c2a50b4ba298812f99230ec8a6402cde3843caa18902f98c50f28a6240c2a2943b2a19082b80690ce8a6420a36194bb2a1900a8d863424830c304a22506401e168) (h2k4N h2k4Z
 (h2k4U 0xa2c6aa4808680468a46221a054108b0291228611303081e00a) h2k4Z)))))
 (h2k4U 0xe8026c8ea84a6cec0ea4ae886442620ca90e642015ee032ba49900852340caf286402148c843a328819044b050e8ca4206108c0b3aa498108522c0ceb286042148a8423b28981044a8908eca4026108a0ba2c30189039248ea90c02640e4913a2b40189039228ea8d002640e4893b2a481908521c0ecb28064214868243b2988104499090eca042610860a3ac31809039150ae90c20640e45123ab41809039130ae8d020640e44922bc318810390d0a8f0c26040e43222bb418810390b0a8ed026040e42a611424841881e325) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b002a12188a1991083ca328901c198638151120c48c0a888c1444a0d02901e02c) h2k4Z)
 (h2k4U 0x8c6a8c46eaca846c82260404212eac86402cc290b43a2891834f184f0ca84602cec60b2c2390982ee8a4cb08e6402b4028aba431908329070ae90c2640bba192b2439180aa78638151130428c82905201e108) h2k4Z)
 (h2k4U 0x608acc0a28c6aa4e624e48262408b12c2604956c83c32a1810a4f30490b2c2064956a83b42a1900a4f2890ec8a64026bc8a433a298109af2250cea8640296458342ba18109e5144d0ae8620479650bc32298109c9924f0c8a62047f648c3b2a1810a590e0cb0e864027943232c3a18091e58c2ed08a64027262a3b42298091fd8a2ca90e64026ba1a322c398109ae864ca90e620458e18e03424850c2506401e267) (h2k4N h2k4Z
 (h2k4U 0x2b3822029b11b218a11188a843a3298903dcd050eca86420f006243b2a190838f1850eac86420e705248314428c0a90911303801e089) h2k4Z))
 (h2k4U 0xa806c080a6e4ca4e262ca242648090eb242065d54843b229890174d050ec8a64205d108c3ab21908173a490eca864205cc6143b2a190816a1490eca864205c45143b2a190815f9310eca864205804a48914302a42243801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3831aa2a8a31190909099a0043b229908391422f0ca86420e425449112302a1230621243801e049) h2k4Z)
 (h2k4U 0x329a1bb2a8933a321892099003ca2b1018af1608f28ca4062bc3423c22b19082a3c290eca86420ad6a243b2a18902f02510eca86420bbe9243b2a19082c518924442c0a24511303801e0e8) (h2k4N h2k4Z
 (h2k4U 0xc84caa26ac8620466048218152124448c42c08a1841881e00a) h2k4Z)))
 (h2k4U 0x2822032980ac1ab2123b1c239188904c3aa0109916c610eca864204590c22c4b098110eb20f2ca84062426c1242cb081910eaa0ed2a84602426a243b2291880a8a290ce8a42602a2893b42a1900913160b2ce860423cc5134aba18090ea942d2e8a42602d0493cb2290818cc122f0ca8604244c382b4ba19008f30c8cb2e862043aa30b3ca291880b40a8ed28a402633028bb2c219008a7068ead08604229c193b2c2188108f86380d09212506401e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x24a48ca2c8ea860ac406862240cf0a82640d0ec443b2a190834fb02d0ea86240aba943c32a189033e2490eca86420cd890c3b2a190836f183a054108a244a0c42c01e0c8) h2k4Z)
 (h2k4U 0x2b280b1a201893aaa118b190843b2a18812885030ce8a6204a1f20c4b2a01892870e1290ca0462a0430b2c2399082868b18444909284889885401e0a8) (h2k4N h2k4Z
 (h2k4U 0xb1a1031a9b32a290a1a1082c33a0901be0c24f0ac82640fc2517013028492230641281881e049) h2k4Z))
 (h2k4U 0x2833921b3a931a1230b9a8a190804bb22891820ee088cb306204839504c32a0918205510f0a8c246081320c3a32989015b4510e8ca2460581123c22b091815a442f0ac8642082e8a43ab219082031510eac8462081e4c424c0a90911883801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1ab3292022aa3998108a18902c3b210983baa42ed0a86420ef82970130422a4228621444c01e049) h2k4Z)
 (h2k4U 0x291b2a321baba1b0aa0891900243b48099331d210eca86240c354143b2298903264250ea8c6420c5908c3b2a19083249890eca86420b6c4a43b2a190829412524448c0a848c1503801e0e8) (h2k4N h2k4Z
 (h2k4U 0xacc608ac8a646828464210ec8a4621040893c32a1908410145214510a302a4248621303801e04a) h2k4Z))))
 (h2k4U 0xca08606ac8c86a08a468e6ec42242130a8e64022bb304c3aa01188ae460af0c8620429d10abc2318810adc30cb0e862402b4c84c32a10098acb032d0a864202b0a24c3a299008aba28ed28a62042ac5844ab2101889f14512ac8602428250c4aa3101889b124ed2a846202aa3242cb2189009c8c4e8cb246022a81a2bb24109809a06581508941902881e206) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa082c04ac68c8ae6a44626842108af22046d9b8843ab21018b596088af126042d974843ab21810b5cd090eac86420a5f0a43ab21098307c24f0ca86240b448a43b2a190835d1890eca86420d864c3c32a19082e212924442c0a84941443801e148) h2k4Z)
 (h2k4U 0x29a392909a3ab0312bb1a00a18902bb420918259c230cae846209b292432ba1810a542430cea862409ae61433aa189024d1830cae862408e851432ba1890223142eb0c860249d628f0130290891281c01e107) (h2k4N h2k4Z
 (h2k4U 0xab3a91a2b32831812098a102bc3211883e0b110eac86420fa460e815042290a244a0c42c01e049) h2k4Z))
 (h2k4U 0xa806c0806aec4a4c2a2c624264810eca8460276f8123c3480991db5210ec8a460276b4143b2291881da4250ec8a462076708c3b2a11881d92450eca864206e46143b2a19081d89510eca846206905143b2a11881ab9290eca8642056c4949112302a22303801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8c68ac6ca06ac2a648244212cea86024e72a0c2cb21810ba1160d0a8e6204e8248c32a398903890a2ce8b04620e681a60944443093048c1883401e0a9) h2k4Z)
 (h2k4U 0x3b32a182a232b099a992090904ba429900b14ca0e8cb06204af908b23ac1908314b412c90a6240af8914c3229180b14188d092a6402af650ba42c99082bd8a4e8b126420b721932a4c1900adc86384505122828a1303401e128) (h2k4N h2k4Z
 (h2k4U 0x2229221a129909828118884b3aa1098406184f12a8426100460baa4b118840b86380d1130424c8288911482c01e06a) h2k4Z)))
 (h2k4U 0xa6c2c4ea0ea68a50846d08e482620e912a6420517903a42c9908145e210eca864025138143b2a1908144e030eca826403dd1143b2a09810f74430ec8a26403dd0943b2289810f74232eca862403dc914bb2a18810f72432ec8a62403dc894bb2298810f7222f2ca86420510613cb2a19009441830eca864203f25143b2a19008fc9430ec8a64203f24943b2299008fc92342490c42883801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2ac8c0e2a6a46cc88640822640cb0e82460d48c42b3c2109834fb08b0ec86420dccc0b3c2a0990337250b0ec84620dbc91432ba109837e189a054108924308b01a01e0c8) h2k4Z)
 (h2k4U 0x2823b14282a1a1ab38a091990843b229900aafa232ac8e6402ab670432ba19082ae1a10eca84260a6c6143b2a190829c1830aec80264abc5843b2a19082a51230eac82064abc38433aa11882a50a30ace86420a6e1c432ba118829b8694448910c24c22909101e168) (h2k4N h2k4Z
 (h2k4U 0x22b02a82311bb119891188a03a2b48118bf7e210eca86420fb980c3a329810bdcc232ec8a6402f7288c3b2a1810be31832eac86402f8c50d0522450c2290911303801e0c9) h2k4Z))
 (h2k4U 0xa06c4ec8c086eaa6c2ea828462408ceb226048e1484bb2a1908237d10f0ac862408d3143c32298901a0c310ec8a4260815094c32a091820ea24f2ca864208dc60c4b229890161130f2c8a642058a48e0322308a41443801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30282031319a238a119890a843ab21180bd14490eac86402e764a50321430c1288909503801e049) h2k4Z)
 (h2k4U 0x48a0a8a86c688ace4660242240f0ac86420d048a43b2a1188341130f0ac86420bc82a3c2b211882ce0a50eca84620bc81c43b2a19082ce0659058108b04a41483081e0c8) (h2k4N h2k4Z
 (h2k4U 0xc04a88c6ac6268a264420108eca6421051c03cb2a190840fe032eca8642104140c3ab211884103032ec8a624104e4943b2a190840e123224450c28494228641483801e0ca) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRLRRR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32982a3b2a0912199080423b29908418700f2ca8642105d80c8911430a12508a190521223801e04b) h2k4Z)
 (h2k4U 0xe2cc04a6ac648a8c6a80424620acf084620d2ea43c32a1188350a24cb0e86420d2e5243ab219083509259058108b02310a81c01e088) h2k4Z)
 (h2k4U 0x1031aa3aa31c38918b2a108a1180424ba9081a56e80e912c0624959903caa3091823ce10f2a8c4260789823c32290981d9490f0c8a26405cf2243aa309181e9c82f08ac26407651243a2b09182504430eac8642084ca443ab219081f72890eca8642082e9243b2a1908255a44f0ca8642091c8c424c0984541283801e1c7) (h2k4N h2k4Z
 (h2k4U 0x2a3028309a923889a1190a043b2a1810bbf2230cea86240f6c5834baa18093b3142f0ca86024e8e48c3b2a1900bdd0e0cf2a86240f5e292c33a11883a4868af0c86240e0418d0920c450c304a22506401e109) h2k4Z))
 (h2k4U 0xc0a28a048c8ae86eca50c46264210ea8c6420585813c2a31908160c230eca8642056ca243b2a190815ea850eac86420560913c32a1188160188f0ac8642057e54491123028c1243801e0e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0c086a80aae4c2468264c2130c8a6420e32c0acb2398813891232ec8a6042e3038432cb9908380868b0e926024e0818d0920c30a2250891905101e0a9) h2k4Z)
 (h2k4U 0x6ca06c8ac6a0c8ec868242442130ae82460b85283a42b0091abec82cb08e4260b84d04c2328811abeb032c8ae6420b724c4233a91882dc8c981509142908a1841881e0c8) (h2k4N h2k4Z
 (h2k4U 0xa4caa6c42a8466422818150910c30c0a88941843801e00a) h2k4Z)))
 (h2k4U 0xae28c0c86e4a6c4886aee4ca462200ad1286240433c02a344989010c62112a8c26403a980a2c34990810bd21308ac204642d424c22b10980ffd030eca846203770a43b2a19008ce422acf1262403e4c83c2b218810f3b04f0ac8624039ac0cbab21900906a430eac862402f48c43ab210980b4a250eac8624025688bc32a18900fd984f2ca860243c660bcb2a11880d3928f2ac8426028a493c2b2189009d92324444a21503801e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b398ab12a32182a1aa10188903c3229180b52c84f0c8a4620d1920bc322898137106388540e0250490c82c01e068) h2k4Z)
 (h2k4U 0x106e68a4c2ee0a8c4caa46028642130ca864209f4c832bc2091821ab10ad0e8426086ac232c3a190821b304cb0e86420962c0b3ac2091826fa90b0ce84620922a13c32a1188276224ed0a842609be5242bb219082489450eac864209d84964160422308a81c01e167) (h2k4N h2k4Z
 (h2k4U 0xe06a4c886cac264228464a0090f2a4206fbd503c2a309183b74830e8ac6240e291443a2b0990385448f08ac2460e2110c24c0a9091228621303801e0a9) h2k4Z))
 (h2k4U 0x2bb0391b231a291a9222b11888802b3c21881202701308ac20648074232c3c90819fcb20f0ac862046eec13c2b21890184b030eac862407fe9143a2b19081c12310e8ac420660688bc32a18901be184f0ca8620462860bc2a311881f5128f08ac420664048c9110c24a21503801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4ca0a686aa68ac48024224610eca86420eea8a43b2a19083b7930f0ac86420ee82a64160422c1290520c21901e069) h2k4Z)
 (h2k4U 0xa4c8c8c086aea6c2a6224648090eb20264cb74843ab211882f15050ec8a4260bb70943aa319082cfc230eca86420c94643c2b2118828392522450c0a848c1483801e0c8) (h2k4N h2k4Z
 (h2k4U 0xac86a48082c8064c422a619058108b04a2230520c21901e00a) h2k4Z))))
 (h2k4U 0x2b89342013398a1b290ab132a399a08032cc2190808a70108eb24602227883cb2a190085fe04f2ca864200f380a43ca9018889d412ec8a604217f424bb22989003cd02f08ca2460183113c232811883e4430e8ac26401830a43a2b019083e422d12ea0462226e043a32819085fb110e8ca26400f2c0cc3229098060a8530c8a40620f8a0cbaa31890060a312ea8c60420f888c4b2a118806098912ca846020f860bcab21908060950f2ac864020f850c90921243801e2c5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe6ac48aca6a2c8e826062424010cae84206d8490b43a2909833b124f2ca84206c8248bb4a299082ff0a8ed0a86042d3a29433aa18813218710cea86402c901a43b2a18812a78638851120c44c22907001e108) h2k4Z)
 (h2k4U 0x1a8228b321a929bb438a190908343aa1908271a610cae842069c290c3b2298811efa22eca9264029ba704b2ba098126a9a0f0ca8264090061433aa190826c1610eac8642087e513c2b21081a261430ec8a46206fa4943b2291809ff1230eca826049a638433aa19082260c50ce8a640293c2c433a299081a68a50ace846207f61a432ba10981918650cea8460265418e054248314310a201e247) (h2k4N h2k4Z
 (h2k4U 0x921021b32a9932281898a1043b2a09183cdb10d0ae86240f96c0e4160422a2148490c21c01e049) h2k4Z))
 (h2k4U 0xca086ea68c086aeac4c484242260a8cf264027078843b2a09901c06050eca826406f74243b2291881bbc290eca8642063e943c32a1890196a450eca864205f48c43b2a1908187950f0ca862406e05249110b02a21243801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa8ac86e4c86c424826264010e8ac6420e6688c3b2a19083921310eac84620e484a5032444909304a22503801e069) h2k4Z)
 (h2k4U 0x322810209bb232ba90992190844aba1810b0bca10eca86402c190a4c2a3189030f22512ae86204c3850cc32a1900b088e0cb2e86240b0c3132cba1900a888c2f2ca86420a00293c32a18812b88a3308ea6240ade194c23a98812cc06380d0514290921884c01e168) (h2k4N h2k4Z
 (h2k4U 0x3182a329b1198aa2109084c32a1180c099890ec8a4261006194bb2a1081bfe0638450321428c1282921502c01e06a) h2k4Z)))
 (h2k4U 0x28ad08eca864e0c84c46aea6602420f0ac820644970a2c3b20901922424b0ec8246048908c32ba189013d2450cae862044f490a3c32809913e9a10eca862404ee6143b2a188113b9830eca8624044e4943b2a18811139230cea846204a02a3ac3218900f90a4eb0c862043e428c2b3a190812f868ead086240402193ab421881100863a0540c22303401e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xac2a8024ec48e8a6ac604264210cae86240c6cc4432ba1890379b090ace82640bdc943c32a1908378242f0ac84620cd88c43ab2118837e0b1a054108982490c41a01e0c8) h2k4Z)
 (h2k4U 0x30192ba2a3b1b0931a22918880423b29900aaaf0112ac86402aa98143b2a19082a83030eca86402a8260c3ab21180aa09432444908a88941243801e0a8) (h2k4N h2k4Z
 (h2k4U 0x2a3189331a839aa100a8a190433aa19083be1450aec82460fbc50c3b2a11883be0c50eac84260fbc30e4160422c2290891302a01e089) h2k4Z))
 (h2k4U 0xec8c0a8a048c6c26a2ea66242480e8cb226048b38843b2a19081ed4230eca824608ac9143b2a19081dd2310eca8426075e893c32a1890226990f0ac8426087c513c32a18901e0930f0c8a42606e84950921450c0a883801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xea4c868a28ca6c224668400f0c8a2640e432243aa309183874830e8ac2460e7510c24c0a9092184541283801e069) h2k4Z)
 (h2k4U 0x2ae6ae8480c8ae8c2a046226410eac86420c7ea42bb42109832d2830eac86420b589443b2a19082fda44af0c86420bdc90c32ba189033f065c04c108a28611484c01e0c8) (h2k4N h2k4Z
 (h2k4U 0xecca8242664a2684468200f0ca8604302c60cc2b21900c0b14380d0522450c2290911303801e04a) h2k4Z)))))
 (h2k4U 0x3b2011aa831a01b28ba1a8bb22989090244ab810987558090b2e04261d55043b2a1908074d10f0c8a602411b243c322890184ac88f0a8c04261a320bc2329809046c50f08ca240612b123c22b0109868c42f0a8c42061d10c3caa30189073c2912a8c402614ea444aa31009867a83128ac402614e9444a2b1009867a4312a8c40261cc8c3cb229881058190f2a8c20461bc613ca329881058150f28ac20461bc51604c21223801e285) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xec2ac86ac406ca886482a6420cb0e84026c610a33ac2098132ac24d0ea84260d584932c3a19083550c990580c2284540b01881e088) h2k4Z)
 (h2k4U 0x28303a31ba8231a990b3919210884c2ba19082614a0ed08a42607fd20c33a290981bcc22cb08e4620984d04c32a09181ff3032eca824606f290bb42a09902609610eca826406c650cc322989025c9310ec8a264066c48cc32298902608e0ed0a82640972324b3aa189019b0c32ce8a62406c628c3ab2109825b0650eca8642063818e0542450a42286101e207) (h2k4N h2k4Z
 (h2k4U 0xa8c08c4e2686a8a426642a0128eac6402f91c04bb2a19083dc5030eca86402eeec143ab218903c41450eca86402f0c50cbb229900bde9292ea8c6240e7c4948512430a2250889903801e0e9) h2k4Z))
 (h2k4U 0x292821031b21a9aba3b11a090884c2ba118818a4a0ed08a460262720b2c23918098a34130ca84620626c1433a2810998616130ca864025f850bc32291881829252eca80462618384b42a11809828c2ed08a64205f82943b2a190817a0710a8ec46205e41a60944444a42226201e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa4c862ca0c84a26488642130ca82064e523832a439890384870ac8f02604e121a6094444309290889885101e069) h2k4Z)
 (h2k4U 0x3baa032920b283192a0a1911884ab3a11882fa9a0d0ea84260be461343aa1081aea1830ea8c2604ac848c3b2a18902f08e0caf084206b8630bac231009a7f8a308aec2640b6e1a42a3b081929e06380d0924444a22245401e128) (h2k4N h2k4Z
 (h2k4U 0x2ac0802ac488684c6a4260cf2906241001903b2c21810c001a14249109310a0a28508c41c01e04a) h2k4Z)))
 (h2k4U 0x302989c3a8a32293a19a90b2a110802a43b1188120700f28ac24063fb813ca2b09180fee032e8ca42063fb414ba3290980fed030eca8642047f2143b2a190091fc82ecb30206447cd033ac4809911f3210e8ca64022a0c143a3299080a83032eca8642046e9443b2a19080d3a450eca8640234e90c3b22918811da250ec8a460247688bc32a190811d944f0ca8640247650bcb22918811b928f0c8a462034e493c32291808d392312430a21903801e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1b0a8202329b12a311922899082434b80993785410eca86402da7413c32a18903394450ec8a6240dcaa143aa3189033ca24f2ca86420c34513cb2a1900b0c942f2c8a6420c68493c3229900b7612380c890c308941903801e128) h2k4Z)
 (h2k4U 0x2938a3031b0a2a1ba9821a9100baa4b1081a969a112ca86420a5660b4c2a10982938a58150924310a21441881e068) (h2k4N h2k4Z
 (h2k4U 0x3a8301b221320b12118918a8433ac88193f23210eca86420fc0c24bb2a1900bb1a2912ca84620fc65244b2a18903b093112ca84620e364a6034148914290911823801e0c9) h2k4Z))
 (h2k4U 0xe86aa8c46d0828eaca462462400e92ca6420859c03ca32989020c6028caf22046857484bb2299081ced030ec8a460275708b3acc0109a0d340f0ac8620465ec143b2a18901733032eca82460824914bb2a19081e3242f2ca842606565143b2a190098314330c8a64207284c4c32289901959250ec8a64025ae48c85142908a1883801e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe0cc2c84e06a8eaa466842210cea84620f1580abc32118838344330e8c4620e0c88c4b2a190839a142f2c8a4620e8a48c34aa11883a28c2ed28a6420e6828d0921430c1288941901a01e0e9) h2k4Z)
 (h2k4U 0x3822a1322b18a8a3919188990043b2a1900b39e050eca86402ce54143ab2190830ba450ec8a6420ccc8a43b229908316224f0ca86420c1e623c32a1908298984f08ca6420c964a3c22b19082d392520c490c302a41503801e128) (h2k4N h2k4Z
 (h2k4U 0xca60808ccec884224664a10ea8c64210408a3c2b218904101452444909302a1250621303801e04a) h2k4Z))))
 (h2k4U 0x339a28391a2aa11b29a311b29088802bc2309018d1701128ca60243358222bcb01098d0d412ec8a02643414443ab211808ce448d0af2462032ec843aa3108189c304f0c8a24602b8c0c3b2288118cf2830ec8a06422b48a43aa3009909da24f2ca82460276513c32a09018ae942f0c8a60423264c3c2a300990c892521422941883801e1e6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28091021bb323ac211a190b28833c2a1900b672610eca82406d3688c33aa0190b67160f0ca80426d3648c3b2a1810b670e0ed0a84026d3628bb42a1908289870f0ca84620a261a343aa10982898658151122442c22906101e128) h2k4Z)
 (h2k4U 0x322b38290a2128a8bb1aa1811908342ba09901fcb10d0ae82640998c243b2a1908211b02d0ae826407b89443b2a1908262242f0ac846209588c342ba099022d990aed0826409106243b2a190826e1830eca864209e62c68150422490c41a01e147) (h2k4N h2k4Z
 (h2k4U 0xc2ac8ae24ac608c608426420ed0a82640ef2c42b43a18903d1b02ceb084620fa0a0e4160422891444a0c82c01e069) h2k4Z))
 (h2k4U 0x302a192b2a3909aa33993091a0802433c88191e95210e8ca46027a34243a3291809e85050e8ac426075b0943b2a18901ca9890eca864206e06143b2a190819e9510eca8642065c5243b2a19081a91310eca862405764949110b02912283801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2832a2b31a0299a2190891084bb2a1810bad2830eac86024eb690c2cb218093aa960f2ac86204ea650c3aa318903ac0a50c8ea4620e901a6094444508b048c1883401e0c9) h2k4Z)
 (h2k4U 0x33a81a2a1329a31ab09921088032c3a1180b20f00f28ca4602c81812c33c9018b1b3210eca86420b06c0c3b2a11882f7a250eca86402b9888c3b2a1180b1e9490ec8a6402c524c43b2a1900ab4123244430a288941843801e128) (h2k4N h2k4Z
 (h2k4U 0xa90a312ab1181a2a188903ac32109840c1439058108b10a22244a0c42c01e02a) h2k4Z)))
 (h2k4U 0xc4806062cea84c4d0e2e70aa864212f0a8642051118433aa19008fd4430ce8a64023f508b43aa19081442612eca864023f490cbb2299008fd222eca926402532703b2ca190094c9a0d0ea84260530613cb2a19009481832cea864025125843b2a19080fa1450eca864023e650c3b2299080fa1250ec8a64023e648c3b2a19009448e12cea864203e8314b3aa19008f98c32ce8a64203e8294b3a299008f98a32eca8642038e1c43b2a11880e38690eca864203841943b2a19008e08638150924310a201e306) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe4862a28cac24a6c64ca6480219052124310a81c01c01e008) h2k4Z)
 (h2k4U 0xce2a0aca46c086ce6428684212eac84620b2180cbb2299082a52230cae84602b16683cb2a10982c49850eca80462b0a383b4a288192bf8a2ecb286420ade1c4bac211882b08694249109310a22445081e108) (h2k4N h2k4Z
 (h2k4U 0x12892818bb31a12a018a1890433aa09903ecb110cea82640f88c242bb218903d22890eca86420fd4a0e416042250924310b01a01e089) h2k4Z))
 (h2k4U 0x2b980b20311a333a92a1a90a11883a4b41188249680e912c6024923903ca2b0990221e108f2d04620921603c2a31890173490f0a8c26407712243aa310981cbc82f08ac62408811443a2b1098232c430eca864207dea43c2b2118820c284f0ac864208fa9443ab21188247a44f0ca8462091c61424c0a28521303801e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa840806e8cae2ca864642210cea80264f44583c3229810bc09310eca86024f4c383b4aa1018b9c8a4b0ce82604e6c1a5052245108b08a42446081e0a9) h2k4Z)
 (h2k4U 0x229b1a32b2a292311909098803a2c48118b44e20f2c8a6042b4b813cb229810b49508f0c8a6420c430a3c32298902c5c24f0ca86240c84943c32a19082ca244f0ca86420b8e8943b2a189034894924442c0a88611303801e128) (h2k4N h2k4Z
 (h2k4U 0xc4a020ca8a4688266420f0ca824610526160940c9111310a0a24520a81c01e02b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRLRR : E19B.Tree :=
  h2k4N h2k4TRLRRL (h2k4U 0x62eac90ac28e48ae46c0ce266ac86440210cea864200c3882bc4a019082f610af12860420bd822bc4a190082f604af12864200b380b43aa1908030d20eb12806420bd443ac4a181082f508eb12864020bd413ac4a190802cd02ed128064209f0c3b44a1810827c28ed128640209f09434aa1908030aa0aed2806420bca42bb4a181082f288aed2864020bca12bb4a190802ca82b0d28064209e8c2c34a1810827a28b0d28640209e89344aa19080309a0ead2806420bc643ab4a181082f188ead2864020bc613ab4a190802c9830ad28064209e4c42b4a18108279290ad28640209e493b2ca01908278b0ecb28604209e2a3b2ca19008278a5303401881e404) h2k4TRLRRR

set_option maxRecDepth 100000 in
private def h2k4TRLR : E19B.Tree :=
  h2k4N h2k4TRLRL (h2k4U 0x1ab2400ba41aaa11bb23b10b11a98b90804c2329900820485308ca642008120cc322990082044530c8a642008110cc32a190082042530ca8642008108c3cb2990801fb810ed2a642007ed043b2c990801fb2130ca8426007cc14c32a108181f302f28ca206407aa23ca32908181e284f28ca4260078a0bcb22881901ea48f2c8a4206078913cb22909801e242f2ca8206407a8a3cb2a108181e224f2ca8426007888cba32809901e9912e8ca2406078614ba32891801e1832ec8a026407a544bb22890181e1452ec8a246007850cbb2a009901e9312eca82406078494bb2a091801e123845083801e3a4) h2k4TRLRR

set_option maxRecDepth 100000 in
private def h2k4TRL : E19B.Tree :=
  h2k4N h2k4TRLL (h2k4U 0x18c3a4baa1b101324298b2a0243b1a939082c4a3990800be40b12e8642002f88433aa19080076090cea8624001d81433aa18810076030b28e642002f5042cba190800bd20d0ea8642001d42343aa1890007504d0ea8620401d40c3cb2819080b460caf0864200171232bc21890005c44caf08620401710b2ba41908005c28cae9062400170932ba41881005c22b0c8e642002eb02c33a190800baa10d2a8642001ca2434aa18900072850d2a8620401ca0a4bb2819080b2612eb086420016924bac21890005a452eb08620401690cbaa41908005a292ea906240016894baa41881005a230ac8e642002e7042b3a190800b9a0d12a8642001c62344aa1890007184d12a8620401c60ca3b2819080b160f2b086420016523cac21890005944f2b08620401650bcaa41908005928f2a906240016493caa418810059230e8ca064202c3832cc219080058c8cb30862400163132cc218810058c2cb29064200162a32ca418900058a4cb290620401628c3b2a190800a8710eca864200281a43b2a189000a0650eca8620402818c90c401e683) h2k4TRLR

set_option maxRecDepth 100000 in
private def h2k4TRRLLL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6a8882ac4820a046642130ea8240705418e03414c10a320a2244609502c01e02b) h2k4Z)
 (h2k4U 0x32a2293182b1312b2181888a104ba328190b46320f0ca84620b96c22b43a18903413030cae82460b4c8a342ba109831f930b0ce82460b584a32c3a189034a0b1a054108a50610c81901e0e8) h2k4Z)
 (h2k4U 0x312b190aa3a98132a9a2302190883ac3210981f8b10eb0c86240834c14b3a28109a4e2a10aec824605baa442bb218901cda890eca86420780a0c3b2a19081d82310eac864209288943ab2190824d8b10eac864209221c64160422509283101e147) (h2k4N h2k4Z
 (h2k4U 0x102b1b2aa19128a0a0a1990043aa310983d4c250ea8c6420f3308c8914302a1228511303801e049) h2k4Z))
 (h2k4U 0x3a29b2a102a31a38a43919328098903ab42081912bc28acf082406421092b3c209181084230eac864204f49143ab2190093d242f0ca8624053a493c32a188114e922c8f0a064253c3833c2a11881298c90eca864204303143b2a190090c0c2f0ca864205162a3b42a18901430a4ed0a8620450c28bc32a190812a8690eac862404221943ab21881108863a0540c22306401e226) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30832ab12821a1992a118884abb20811b82a42b308c0264e0a4961140c44a1228621502881e049) h2k4Z)
 (h2k4U 0xa48ccae6084a4e6ac26426280f0ac82460b3b8222b3c9900ace520f0ac84620b370a43b2a18902cca88f0ca86420b2a9443b2a18902c093124442c0a24611483801e0c8) (h2k4N h2k4Z
 (h2k4U 0x1808122ab3b10a1aa1908432ba11883f9a2980d0522430c4244520d02881e02a) h2k4Z)))
 (h2k4U 0x3020128b3b2998128a33ab99190a0844a2b91880de4c0f0ca8460236f20c32ba19008da442cb0e86420376c83cb2299008dd302912ca240635698432ba10980d4a452cae864022ec90c3a2b10980a4a252ea8c460225488c234a90098dc9a0f2ca846022d460bc22b11880b21232ec8a6402360382b3c209900b38c4acf0864022cc30bac2311880b00a8eb08c624027e2932c2399008920a2ac90e246027e192b243918089b863825050c2905201e2a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0ec84a8ec6c82662a284264010eca86402db18143b2a1900aae5050eca86420ab68943b2a19082c59850eac84620b165143ab219083259310eca84620c964a43b2a19082a81252444908b02a22503801e108) h2k4Z)
 (h2k4U 0xc86c8624ea84ea06ac8ac024642130ac824609dac8433aa18901f8b110cea86240992c2433aa189020d3052b0c826049e8a83b42a0918213a90ed0a86240856a243b2a1908274a82f0ca8462078a8c3c32a19082622250eac846209224c3c32a190826f9250eca864209ce2c64160422508c41a01e1a7) (h2k4N h2k4Z
 (h2k4U 0x321211a02331a29818a8891043ab219083eba30f0ac84620f422c3c2b219083ba8a50eca84620ede1964160422c1288541283081e089) h2k4Z))
 (h2k4U 0x80406ceca06882a68cc2826a42412eca8462075ea243b2a19081e82832ea8c40627a288c3b2a19081989910ec8a46206826243a3291881b39490e8ac64207344c50321428c12503801e0e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc4a86aa8c484ca264822600f28ca6402ec58143a3299083b0d08f08ca6240ec1093c32a19083aaa850eca86240ebc6249110b0294228511303801e0a9) h2k4Z)
 (h2k4U 0x33a821aab211b09b2a21190880423ab1890321f0130c8a6042c2d4243b2298813163050ea8c6240b4ec0c3ab21810b1e244f0ca86402b746243b2298092df982f0a8c6042c524943a2b18092b6923214430c2908a1503801e128) (h2k4N h2k4Z
 (h2k4U 0xc4c20a08c8ca6286a42412444309310a1228609481c01e00a) h2k4Z))))
 (h2k4U 0x2b12321aa902304219a4388ba9188902c4a3990807a640b12e864201e988433aa1908079e02f12a864201cf1843b2a10980644450eca8604212310c3b2290980644250ec8a604212308b4c2a1890073a612cea84620190924b3aa1900848a432ce8a46201908a4b3a29900848a230ac8e64201e87042b3a190807a1a0d12a864201e660cb3aa1890073960d30a846201905234c2a1900848942d308a46201904a34c2299008489230eca864201ce383c4aa10980640c4f12a8604212230bc4a290980640a4f128a604212228c3b2a190805f070cf0a864200fa1a44b2a189003e8650eca864200ee18d1122304a401e3c5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x9b283b2a32a291a1a119308843b2a0190b31c310eac82640cb708c3ab21881358b0390580a4224541283081e068) h2k4Z)
 (h2k4U 0x8064acecae6a848c68ac4242260108b2e20469959044aa301189ba610f28ac02649838222cbb1900a64d8112a8c02647ef443c32299081b84910ec8a46208c32243a329890196c510e8ac426096f1143b2a19081c0a510eca842608008c43b2a09182642290eac8462080664422c0a84521243801e1a7) (h2k4N h2k4Z
 (h2k4U 0xa64cce08aa8ca8824622640f2ca86204f8d8123c2c81893e1d212eca86024ec3423c32a190839c428f0ca86240ead093c32a19083e3a450eca86240f164a49110b02a2230611503801e0e9) h2k4Z))
 (h2k4U 0xc0aa0860e8ac6c8a62ec462842410cea8426067980c322b918817ec230cea86420676a0c32ba1908168a432c8ea60246746834c2a118819c988d0ea8642067060cac230189196160d0ae8642063c50bc2b21188154122ed0a864205e028a2b43989018c070ecb08642059018d0524448c42283101e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x20aa291aa928a218190981082a3cc1188396064ce9306402e5818e2121448c0a50701302a01e049) h2k4Z)
 (h2k4U 0x29bb22a80b1a93321a020918903b2c218902fda310eca84620b9654433aa19082ec942d0ae86240a9a4c2b3c218902fc0b19058108b08a10c81901e0a8) (h2k4N h2k4Z
 (h2k4U 0x8ac664a8a8642a8226401128ca6402fff813c22b18903fbc2524442c0a488c184541283801e04a) h2k4Z)))
 (h2k4U 0xc0e2480a604a8ea6c2e6cc48682420b308e6420495902cc3a19081256210eca8642038f8143b2a19008e3e030eca864202c11143b2a19008b04430ec8a64202c10943b2299008b04232cea864202c0914b3aa19008b02432ce8a64202c0894b3a299008b02230ca8e642049470432ba19081251a0d30a8642038e6134c2a19008e3982d30a864202c05134c2a19008b0142d308a64202c04934c2299008b0122f12a864202c0313c4aa19008b00c2f128a64202c0293c4a299008b00a344488c22901c01e306) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b22b9b9b4121ab10992108803a432918837a700f28ca2640d0980cbb2a0990317d02b0cf22046de6c843b2a0918311b030eca86240dda8c4bb2289182f7a230eca82640dde5243b2a09902f89430eca84260dd44943b2a09182e1123214510a288911903801e168) h2k4Z)
 (h2k4U 0xac4acc8a62886ac2682426400f0ca86240a6b20c3ab21188292248f0ac84620a68523caa31908299131814510a302a41843801e088) (h2k4N h2k4Z
 (h2k4U 0x1212a2290a9b39a809a189004bb2a11883e41292eac86420f3a49433aa1900be40b10aec84602f3a28cab4219083d2864ecb084602f4a18e2140c8914310a12487001e0c9) h2k4Z))
 (h2k4U 0x31ba2b31020811aab9bb212a1888433aa19081724430ce8a64205c908cbb2a19081722432ec8a64205c888bb2a49900a189c0ecb286402862683cb2a10982181850eca8642080a60cbb2a19081579432ec8a642055e48c33aa19081578c30ce8a642055e28e0542490c42881901e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x23282b1aa1b32319890910803a43289903c770112c8a4260ea980c3aa309183c3a24f0ac84620f105249111428a2250611223801e089) h2k4Z)
 (h2k4U 0xeacc6aa680c42ac886804422610eac86420c8e643c2b211882f68b0f0ac86420caa2943b2a190833a865a054108b04941283081e088) (h2k4N h2k4Z
 (h2k4U 0x282b22a9a1b1219098890043b2c8109c12b212ec8a642102088c4b2a11884109298150322430a4248611503801e06a) h2k4Z)))))
 (h2k4U 0x203a90132a3b291a1812b3a2a19188884ba2c101883e4c12e90a40620f928423b2811883dc84e8b0c26400f5123a2b4099003d428c8eb004620f8d0323c2811883e3212e8ca40620f6c14aa43189003d2512a8d062400f48c3b2a4990803c9c0ecb2864200f26843b2a109803c18530ca824060ee60c3ab211808361492cb0804260d250c3aa311808361292ca9004260d248cabb219008360d0ead0840260d230caba319008360b0eac9040260d228e03442881901e2c5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2820b28310921a1a99083cb2a19084188e128eca426105230c23ab09184148a328aec642105218e03224450c29092224611504a01e08b) h2k4Z)
 (h2k4U 0xcaa0280aa2c6c886a862462410eca86420bf52143a2b190834c4252eac86402bf490cbaa31900b4c2238250314304a41283801e088) h2k4Z)
 (h2k4U 0x4e8cea28426a08aca6c4c6024820f0ac826407ecc443b2a190821ab02f0ac826405d4943c32a09181eb2490eca8642076c90bc2b209901ec9910eca8642092860c3b2a19082560b10eca864209661c68150422891283101e127) (h2k4N h2k4Z
 (h2k4U 0xa060804acac6c6a8426422810ea8c6204f730c43ab21180bc81490e8ac4602e764a50322444c1250889903801e069) h2k4Z))
 (h2k4U 0x21b2ba831202b3390aa2289099182c4ba1188166e20ea8d2420655908c22b489181562250ac8e462059a70243cb0918156144af12c420655830a2bcc1188166064ceb30640259818c8512302941302a01e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xaa4c20a086cace82864684210d2a82406e3658343aa1908381930b0ce82460e2e1960540c9112308941842881e069) h2k4Z)
 (h2k4U 0x2b20328221b3932a3a990909882cc3a19082e8e210eca86420ba180c32a399082e61c10eac82460b923842bb219082e28c2cf08a4620b722a4ba4299082dc8714448512308a42444881e0e8) (h2k4N h2k4Z
 (h2k4U 0x30122a8a1b191a898912003c32a19083fc931244430a302a1250621443801e02a) h2k4Z)))
 (h2k4U 0x1a9023b2b01238238b189aa90891a02a4bc0918110680e912c602443f903ca2b09180e8e10f28ac42603e182244b3908190f580f0a8c6240259243c2a309900b6c890ea8c42602fd20bc23298900ed4510e8ac426041710c3b2a11880ca2910eca8462036aa243b2a11880d6a850eca846203fe9443b2a118810ea450eca864203f88a43b2a118810e18509302521303801e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b383183a1289328a9a10899202433c818936fd210ec8a6240da94243aa31908336c290eca86420dca6443b2a190834a9830eca84620d14524bb2a1810b1d1432ec8a4620bc24a43b229900ac212380c8514304a22303801e128) h2k4Z)
 (h2k4U 0x1289b2aa3032922a09a1901b108842bb2190827d8e0f2a8c60429a2323caa3188121b8c4f2a8c624086e30c3ab20901a128a50eac8246084a28cbb2a0901a128652eca8246084a18e2160450d02904a01e107) (h2k4N h2k4Z
 (h2k4U 0x232a2b09029b1aa01198a1084c32a1900befb210eac82460e5cc43c32a1098397308cb0e86420f98c0e815042291184308a81c01e089) h2k4Z))
 (h2k4U 0x322b2a1ab1222b0992a1918108084322b818920242928cea60248089443b2a10981f69850ec8a42067cc60cbaa318811c2130ec8b0204662a48c2bb209811c20c928d0a024662a30e0350490c22a01901e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca84c6a8aecc48264268200e90d26204ef3883cab21900bbc604f0ac84620eef0a43b2a19083b8a850eca86240eaa8c49110b0292188541243801e0a9) h2k4Z)
 (h2k4U 0x30aa00b2a9b21a921a1811308843b2a0990323b10caf086420c9ec0c3ab2109832da310eca86420cbe2c43b2a190832e0719058108a88521243081e0a8) (h2k4N h2k4Z
 (h2k4U 0x30201bb29328a2991188a03c32299083ff9314149110c28c0a84941883801e02a) h2k4Z))))
 (h2k4U 0x3438ab3aa1ba93202921b9b2a19100884c232819088ac91308ca604222b224c232990088ac85308ca642022320bcb2a0190885230f2ca860422148a3cb2a19008852252ec8a0642214544bb2298108851492ec8a6402214513cab210818848d0f2ac82406212323cab208118848c52ea8c42062122c4baa309018848a92ea8c204621229641483801881e205) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28101a3033ab8aba8a09a109903a32c9098363620f0ac86420ce70c43ab2118835ca490eac86402d8a90cbb2a118829a2290eca86420b5088bc2b2190834512940c8911304a41503801e0e8) h2k4Z)
 (h2k4U 0xe0c86ae8ac46aca2442c64286200aed3006429d8d03ac349908275b210eca864209b0c24bb2a1900a42a492eac864029aa90cbb2291809dba290eca8640294288c3b2a1890271984f0ac846028885243ab21890227144f0c8a64029644c3c3229180a0c928f0c8a62408284960540c89142903801e1a7) (h2k4N h2k4Z
 (h2k4U 0x22b32a1a93a90b09912188023c3488193e85210e8ac6420f9b0c3cab219083b8142f0a8c4602e7648e0321448c12508a1903801e089) h2k4Z))
 (h2k4U 0x232830a812a21ab2b0c2391899082cb3a11809ce2a12aec82460676a14aa3b09181942252ce8a620460888cabb211881ce160b2ce8240667650b4a3a9890182124b2e8c240665048c3b2a08191cc0e0cb308462071a323b4aa19081550a4ceb28640255418c8311428c22506401e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xacec2a08088aca4826466420b308c4260e6c493c4b2118839b0c88d0f20426e6e18e0342444a1228609502c01e069) h2k4Z)
 (h2k4U 0x3aa33aa31c2018b391209928843b2a0901ad74832e8ca2460c3c89433aa0190b10960d2ae86240c2a5443b2a10983120e0f2d080642b8a30c3caa09902bd8a90cea86042a8628b4ac21810abc863424450c302a42486101e128) (h2k4N h2k4Z
 (h2k4U 0x288aa6a64c86a442682010eca8642102d823c32a19083fc4294148314302a1230641483801e04a) h2k4Z)))
 (h2k4U 0x23b1c10aaa2b9b11b228b121098802a33c809914162130ca864024498122cc3081913dd808cf2a02644c9504c322990811ed0930c8a64022e5413c22b0918130c90f08ac642036b213c22b10980dcc82f0a8c4260357123c2a311880ca444f0a8c246048510c3b2a10980fec290eca8462030d0943b2a09900c4c230ea8c64205008943b22989013b1850eac846204b05243ab2190810a944c0a88941303801e266) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2820b23392b1aa1b90990990803acc2118837df00c90f22640df18844b2a0990357e028b0f26420df1484bb2a1908357d02f0ca82640ddf0a3c32a10982e8c22ad0f24260df0c83c32a1098357b032eca84260dde894bb2a19082e8a2312ca86420dde4c44b2a09902e892321450a4248621443801e1a8) h2k4Z)
 (h2k4U 0x2a339023029a9ab0928989192022c3498812abd210ea8c6420a8d08c3ab211882ad248f0ac86420a504c43b2a190828392922450c0a90891443801e0a8) (h2k4N h2k4Z
 (h2k4U 0x2933a209329a13b1882a18903cb2289183ed4892eca84620fbf20e215038090924310b01a01e049) h2k4Z))
 (h2k4U 0x3429200a9a8231b3ab9a318920903a2cb1081a2de4108cb260248af884bb2a1188225604f0ac8426087310bc32289181e0c250ec8a62406f708cc2b2099022824930c8a264067e8a4bb228918206a24f2c8a46207c24a51122302a41443801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2818201b30ab312a10918aa043a2b11883b4422f2ac84620f3e5250522450c0a448a1903801e049) h2k4Z)
 (h2k4U 0x120933aa29b29b23191a0081084b3aa19082ff1890ec8a6240bfc61433a298812d91832eac86240cc2514b23a98813209430ae8c6420cc22a4232b98093208a30a8ec6420cf41c422b3988133b06380d1130424c82909201e128) (h2k4N h2k4Z
 (h2k4U 0xac6246c6a8ac08a4826421a0540c22448c190490a81881e00a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRRLLR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0c0a6ac86842284642130ac8642105e383b42a1081c160a2ec92a264105819603414891428492230641424a01e06b) h2k4Z)
 (h2k4U 0xce2086a6ac848ac2c668442200e90ca6420d3dc03ca32989034e6032eca84260ab540c32bc9009b4cb210eca84260c0cc0cbb2a10982cf2230eca86240b4250bc32299082e0130f0c8a4260c8a4943b2a10982a0923214510a290911883801e148) h2k4Z)
 (h2k4U 0xeca8cac6e8462268a24c68424008ceb202649254843b2a190823bd110ec8a64207870c43b2a11882512290eca84620952623c32a1881237182f0ac864208c45443b2a188121c942f0c8a64206624c43b2a1188205128f0c8a420661448e0321448c12903801e167) (h2k4N h2k4Z
 (h2k4U 0x28323229aa1ab10909a099004bb2a19083dba850eac86402f6650c3ab21900bd6928f08ca6402f0848e0341489142488c1903801e089) h2k4Z))
 (h2k4U 0x2ce6eae8a42a0490286c6ca48640210eca864205464c43b2a19081511290eca862405444943b2a18811511230aec86420548383caa3181094f8c8f2a8c640253e313caa3190814f8c2f28ca20644de2a3ca3289811378a4f28ca26404de28c4b22881913786912c8a26044de1944b2289901378638858114340a401e1c6) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa4c8e28e60caac8a6462420ed2a86420e28583cab21900b81942d0a8e6204e1e48c3aa31810b890a30c8ea6042e1a18e03414490c310891883401e0a9) h2k4Z)
 (h2k4U 0x1239ab2a2b11b229189890a0044a3280992d7e088f30a0246b4d6044a328118ac6d110ec8a4620ad72243b2290982b9c850e8ca6420b291443ab209182d8a2908b02a4244521243801e0e8) (h2k4N h2k4Z
 (h2k4U 0xa0aca8c028c682c4466420ecb286204fee68242bb1810bf99258150924422c4288508c41c01e04a) h2k4Z)))
 (h2k4U 0x38192b22b243241b920a29ba8918803a4ac10188eee80a912c60423bf9043a2b10980eb608912ae24603c96043a2b18900f15110ea8c624024b2443aa309900b7c890ea8c42602b920c3a2b18900e6c510e8ac426039710bc2b211880daa88f0ac84620354a13c32a11880ea244f0ac8462030c643c32a11880c6985093028c1483801e1e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29bb208299a3a8393210a299082b43a0901b6fc250eca84620d9e6243b2a18903709850aec84620d583242bb218093630c3a0540c42448a1222c01e0a8) h2k4Z)
 (h2k4U 0x289b9132a13029baa4318a01889043b2a0190a63430cf0a8602480f0a3b2c21881203c250eca864207cb08c33aa109826b2250cea860428b088b42ba118826b128d0ae864028b048bac32118826b0a8eb0c864028b028abb42109826b064aed0860428b018e8150310921843401e187) (h2k4N h2k4Z
 (h2k4U 0x3302a029b32921299209089833acc01893ecb410eca86420ef6c24bb2a1900bb4a4912ca84620f205244b2298903e313112c8a4620ee04a6034148914290891823801e0c9) h2k4Z))
 (h2k4U 0x28201a30321aa2b1abbb110989082bcc219009f5e210cb28264060a9142b4a098119b2432a8ec6420608894a2bb190096822308cae64027d4704ab4218091f49a0aed2824067d050a433a98811f3922acf282460600312343a918818b8a8eb2c846205fe2950520c48c22901c01e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8ca0ac4a6884c86264624200cb08e6240ed9c043b2a1908385b030ec8a2640ea08a4bb22918839fa22f2ac86240ed650c8312430a1250621243801e0a9) h2k4Z)
 (h2k4U 0x3ab2282183120b41a9a110a882cbc2190832a6210eac86420a6f094bb2a1900a9ba230c8ae6420ca07043ab219083268e12aec86240a223142b3a18812888c330ca86420acc2944b2298812bb0a2d0ae86420aec193c2b21900ab306340c9112304a22504c01e168) (h2k4N h2k4Z
 (h2k4U 0xac8606a6ce46a28284420f0ca84261008494b42a11884020a98450321448c2282911901c01e04a) h2k4Z))))
 (h2k4U 0x1323a82a2b98b329a1243908c31981082bb420099070c30acf0820641c30a43b2a190085a4250eca8642016908c3b2a1908083a250eca8640220e88a3acb0099085160f0ca84620206523c2b2091807d144f0ac824061f450bc32a1188081128f0ca842601f2493c32a108187c9228af2c2064214383b42a19080818d0eb0c842601f4313ac32108187d0c2ed0a864202042c3b42a091807c8a4ed0a824061f228c33aa190806f8710eca846201be1a43b2a19080588650eca8640216218e4160310a201e305) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa8c2a6c80884eae42464262c0a90f26024d6d883cb2a1810b53e048f0d24206d81483cb2a1810b5e508f0ca86420c090a3c32a18902c1c24f0ca86420d749143b2a1908321230f0ca86420a888943b2a189032b12924442c0a88611503801e148) h2k4Z)
 (h2k4U 0x31aa82282391b0b1a2b8b1208990233ac9180a6cd210eca864029b14143b2a18901e1c250eca862409aa9143b2a19081ea224f0ca86240886613c32a1881238982f0ac862408d2513c2b21881234142f0c8a64208e44c3c32a18901a0924f0ca8620468048e0322450c22903801e187) (h2k4N h2k4Z
 (h2k4U 0xc86e4a86c2a6c8a0684240210cae86402f9e90ac33a19083e512490ace6402e8648b3c2298903c68a4cf08a6402ea228e214448911308a41c01c01e0a9) h2k4Z))
 (h2k4U 0xe2aac4048ca0868c46eac864262130ea864206d31843ab2090199e4430ae8c420667908cb42a09811b3960f0ac864206b45443ab209901aa9450ea8c26406c6494c32298811b38e10aec862406c6313ac2311881ad0a90ae8c62406aa294aa3b19081538650eca8240669e18e0542490922306081e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x312b1a2b1009b21820891a9064160422c2290540c81901e009) h2k4Z)
 (h2k4U 0xe0c6aa882ac46c6c8a286424010e8ca6042bd94243a329810b02d050e8ac4260c090943b2a189029d1890eca86420ac66143b2a18902ef94924442c0a448a1303801e0c8) (h2k4N h2k4Z
 (h2k4U 0x2888202a2a09a1129909823acb190840444930c8a6241010c13a43498094040a380d11092908a188508c41c01e06a) h2k4Z)))
 (h2k4U 0xb2931abb028a382923391a1a1908844b2a1900937b20acf0826402e8c42b3c218900ba308acf08642047cc12c33a1188136a30b0ce864204da8a3b42a09900d9950ed0a86240366523c32a1908135142d0ae842604464c342ba0918111928f0ac826404ce343c2b218901338c8b0ce846204c82c2c33a19081320a99058108a821901e1e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xac208a08c68c4a6ea446824620e8ad22460df18843b2a190837be030eac86024cc908cbb2a18813322230eca86420d4e60cbab218903539430eca86420dd84c43b2a19082e49234148914308a42443801e108) h2k4Z)
 (h2k4U 0xa082ce4c8a8a286c6a64624200e90b22604a9b883c2b21900a97608f0ac86402a2f813c2a311882a64290eca86420a88a13c32a189028722924442c0a50621243801e0c8) (h2k4N h2k4Z
 (h2k4U 0xac486288ca0ac4c02a686420d0ea86420ef908c3b2a19083f40c30eca86420fc418e815030891230641242a01e069) h2k4Z))
 (h2k4U 0x313a9b0a833ab21029a21a0991083ac320091a10c30aed0820648430a43ab20109a24242f0ca8406289061343aa01892230a90cae8604288c1c70130290891484881e0c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x38302b201a28a3129a18910843b2a09903cc8e0f0ca84206f0418c8311428c0a84941884c01e049) h2k4Z)
 (h2k4U 0xe2a84ac2ea0ca8a868064642210eca86420bf0c132c3a19082f3b030eac84620c5aa42c33a109832aa839058108a28521303101e088) (h2k4N h2k4Z
 (h2k4U 0x29b3092281a2812299889033ac209904123119058108a82891424a0c41c01e02a) h2k4Z)))))
 (h2k4U 0xe802c0ed08ca48e20864ac64ea6462212e8b04620189304ba4291880624a108eca642011521423b2990084548308cea6420105114233a990084144308cae6420105094232b9900841422c8eb04620188d0323c291880623212e8ca6420114c14ba3299008453032c8ea6420104914b23a99008412432c8ae6420104894b22b9900841222eca926042186703b2ca18108619a130ca846201846243b2a190803e9850eca864020fa60cb2ba19080369452cae864020da50cb2a399080369252ca8e64020da48c2b3a19080368c50ace864020da30c2b2399080368a50ac8e64020da28e09442901a01e3a5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xeac26804a8264064218850921450c4288911c0490b01a01e00c) h2k4Z)
 (h2k4U 0x4acea8c86a6c02486460242a80acf086420aa48932c3a19082a9124f0ac86420aa42943b2a19082a90659058108b08a41503201e088) h2k4Z)
 (h2k4U 0x80a4c20ae6d0cac6e6e86482240d12ea0426958e0343ca9009a563410ec8a24607b6c443a3290981edb090eca84620942a243ab21908250a510ec8a26408286243b2288192009830e8ca62408285443a328099200942f0a8c62407c24c3c22b09901f09290ea8c20645da48e0341491122243801e1a7) (h2k4N h2k4Z
 (h2k4U 0x2aca026c86a68a8804442260d0ae84260f86c0c3b2a09183e0a290eca86420f882a64160422a4148490c21c01e069) h2k4Z))
 (h2k4U 0xca68026ca84ac0ae6ec88642420cf0a864205da9843b2a19009762430ec8a64205d8894ab2399081739c12ace864025ce68343aa1908163184d0e8a640258c60c33aa0099175960f0ca864025c650bc32299081719250eca820645d6383b42a11809718c2ed08a46205c62943b2a19081638710cea8462058e1a5112244508b08a401e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0c080c4846c8262646248a10ec8a6420e490a4bab21890392a4312ac86420e344a50324444c12888c1503801e069) h2k4Z)
 (h2k4U 0x322b22b929a00a2113180892983c32a19082f22510eca86420bda8c43b2a19082f71310eac86420bce2c43b2a19082f58a5a054108b04620c21a01e0a8) (h2k4N h2k4Z
 (h2k4U 0x2c4a6804aac60862464821a054108b048c190308a41a01e00a) h2k4Z)))
 (h2k4U 0x3a3021329c1b390a9a3292a39098802a43b1908118f01308ca642046140b42cb8118915340d0af24062454c83c22b01908bfb10f08ca60422fec23c2329900896b050eca826044189243b2a00990ef2450ec8a62044188c43b2288190ef2250ec8a620431c6443b2a09810c71890eca8062436c5243b2a00990ce144f0ca8402637a50c3b2298090db1310ec8a2064338493c32281098de923214510a2823801e266) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28329a1a2b2992330910a18900433ac81893733210eca86420da6c24bb2a1900b72a830ec8a6402c248a43b229900b0c222f2ca86402cd0523cb2a190833c944f0c8a6420c9c4a3c32298903469258150322430941903801e128) h2k4Z)
 (h2k4U 0x13b290329a830b22a0a192188432ba1900a8d2432ca8e4620a30704ab420190a8a9a0cf08a26409fe60b3a429188286142c8f0a6240a1e30b2ba419082890b14248514422c42881901e0e8) (h2k4N h2k4Z
 (h2k4U 0x8aac6a8c8ace242644862008b0d26420fc94843b2a19083dbc30f0ca84602fc650cc32a11883d9928f0ca84602f2048e0321448c1288941903801e0a9) h2k4Z))
 (h2k4U 0x2823b301a28212320ab2919108983a32c88192126210eca864208458243b2a19009d0488f0ca8642067f213c22b19082054252eac86420740924c2b2190099fa4330a8c640281488d0314304a41283801e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x12231b2912b19a298209008844b2a11883bb144ed28a4602eec28c33a299083a887108ace4620e861a6094849110b10b02246201e089) h2k4Z)
 (h2k4U 0x8c4e4c70ea2a84ae8622864008f0d22064cd9484bb2a1188335d050ea8c6420cd50943b2a1908334c230eca84620c5e6143ab211883329490eca86420c1c4c43b2a190828c12522450c0a90912283801e108) (h2k4N h2k4Z
 (h2k4U 0xc0aa68ac82c662428446010eca84261040893c2b21188410129224450c302a4248611503801e04a) h2k4Z))))
 (h2k4U 0xc6ae86a20e6086e468ce4ca8424208f2ca426030c984ba3298810c2a432c8ae426030a894322b98090c22232ac8e06422f8704b2ba19008b59a0d2ea860422a4613a43288190b8960f28ca64022c8523caa311880a2128d08ae40622904943aa309900c10e0ed0a864202ee343ac3218810b30c30ce8a42602cc293ac2310818aa8a30e8ac46022981a43a2b188108d86340c450c310a201e246) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6ca86cac824c482a6284426010eca86420da7813c32a1890339c452eca86420cdea143b2a1900b682830ea8c6240a648943aa3188130ca22f2ac86240c30513caa3190834692540c890c308941903801e108) h2k4Z)
 (h2k4U 0x239b28329a28b1229321889109803a4b29908279700f28ca26409cb80a3acc0109a74d4130ac8602493b424bb2a19081dc5030eca8642097b1243b2a19009e7442ceb1202469d2c83c2a3188124eb050ec8a6240770c0cbb22989025ea252ec8a604279c88c4b2a19081ca148f2ca86240974514bb2a18811c294312c8a64209744a3cb2298901ca1250ec8a602470a48c850c288941903801e247) (h2k4N h2k4Z
 (h2k4U 0x86caca8a84c4c24628246010eac86204f7490c3a2b19083daa290e8ac6204f7288bc32a19083db988f08ac6420f9a4a503214490c304a41503801e0a9) h2k4Z))
 (h2k4U 0xecaa0880ca64ce4a284ae62824608ed30026478b5043a3299009e1c430ea8c460276e8a43b2a19081df1910ec8a6420782613c2b211881b51490e8ca6420584513c2a311881d01290e8ac64206e84960522430c0a503801e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0cc880a6acca862846244210cea86240e9780ac33a18093a54432d08e6204e9488c4ab218903a4144eb28c6420e902a50924424c4284921821c01e0a9) h2k4Z)
 (h2k4U 0x3b1a102a81a33b1b0aa889912043b2a1188319e048eb120642c654843b229908311c250ec8a6420b0708c3b2a1908317a44f0ca86420c62543c32a118830692924448c0a888c1843801e0e8) (h2k4N h2k4Z
 (h2k4U 0x68aa6286c242a4468820090ed206430314843b229180bfc42980c8514304a2230609483801e04a) h2k4Z)))
 (h2k4U 0xc60a80a870824ace8aaece84244260e92ca406251fc03242c90189476208aed2460250f484c2b20901905d0530ca8426041740c3ab208191064250eca8024641908c2bb48091943b20f0ac80624416c43c32a1810905b092eac864204188c4bb2a11809062292eca8062441a6243b2a09019069832eac8604241a5443ab210981069452eac860243264c4bb2a01908c99290eac824603264943b2a10818c992324448a12423801e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x86cac868a4ca8622c4240604210ce8a6420de2a2433a2988133d282d08ea6240de2513423a980933d142ad08e6420ca42a2bc2318903770a4af08c6402c8628baa431908377068ca90e6240ca4193aa431810b218638150930430c82506401e148) h2k4Z)
 (h2k4U 0xca80aa06c6ac8c46862824421308ea6402adb283ab2418812b6422c90ae6420adad04b2c218902b6244d092a6402ac250b422c9900ab3122e912a6420acc313a42c99082b08a584505122828a1901c01e108) (h2k4N h2k4Z
 (h2k4U 0x1b29b3ab2a2992180a1081082bc3218903f7490af0c86240fad20cc3b209903f730930ec82640facc0baa4c10983f7064ea9304260fac18e2141448a1250701302a01e0c9) h2k4Z))
 (h2k4U 0x30ba9b3901b2b2083a29a21188902bb420901a11c24f0ac846207f308c3ab2189023da42f0ca846208f0623c32a190822c982d0ea842608e829433aa1900a380a30eac864028a218f01302908a1444c01e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x12b8a028218b32a209a99108433a2988139ca230cea86420f3c58342ba18093c7942f2c8a6024e0648b42ba109839a0650eca86402e1218e054248314310921842c01e0c9) h2k4Z)
 (h2k4U 0xc6aa086c066a6c44ac84242280e8b120426d178843b2291883434292eac86240c68944bab218902cea432ec8a6402b5088bc2b2118834514940c9111304a21303801e0c8) (h2k4N h2k4Z
 (h2k4U 0xc646a28caa8802a48664218858110b40a0922310a81c01e00a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRRLL : E19B.Tree :=
  h2k4N h2k4TRRLLL (h2k4U 0x28202c0b9323b0a981933931a0c23a99084c3aa190802ac60ecb0842060a910bb2a4108182a422ca90e64200a2e032ba49900826340caf286402098c843b2a10980253050eca8642008ac0b3aa498108262c0ceb286042098a8433aa11880252890cea8624008aa0a4c3281908202610cea826400749243b2a091801d2450eca8264005c90c33a2899001d2290ec8a24600748943b228990017222eca920642098703b2ca01908261a0d0ea8642009464343aa0990022983290ca604208058343aa189001d150f0ca84260074513c32a1890017142d0e8a62400744c3c322909801d124f0c8a624005c48cc23299008200e0cf0a86420074343b42a118801d0c8ed0a8642005c30b3c22990801d0b0ed08a46200742a3b42299080170a2d0ea8642005a1c433aa11880168690eca8426005a1943b2a1908016063845092101e524) h2k4TRRLLR

set_option maxRecDepth 100000 in
private def h2k4TRRLRL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32aa9132191a0a188900603414510a308a4244609303801e00b) h2k4Z)
 (h2k4U 0x302b1aa821b11a8932a19108a03c32a190834c508f0a8c6420cbb0a3c3229810b4b182f2ac86420a68523cb2a190829094380c8514304a21303801e0a8) h2k4Z)
 (h2k4U 0xeac08acca086a6c84c46e4862420e8cb260249478843b2a1900a3cc230eac846209069243ab2189022b2450ec8a640276a8a43b229890174a250eca864208c8523c32299081df1310eca864207404a50522450c0a903801e127) (h2k4N h2k4Z
 (h2k4U 0xaea0c0ca88a2c48462664210f2a86402f5718433aa19083a4442d0e8a4620e9108cb42299083d7a8330a8c6420eb088b4c2a11883d798312ac84620eb050cbab218903d40650eca86420e0218e1142484c12484c0d02a01e129) h2k4Z))
 (h2k4U 0x4eac6842aeac80a64ecc8a860264212eca8620452f144bb2a098114bc4930ca8420653f10c3b2a1180915a910eca86402456a243b2a190093ea850eca864024dea0cbab2109814b0d12eac8246052c324bab2109814f0c32eca842605402c4bb2a09181500a988580d01221901e186) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x31322830218a29a299908902cc321810b84942d12e86240e1a30d0524448c4284889881c01e049) h2k4Z)
 (h2k4U 0x129a32b2a2921ab119a09088043b2a19082d5e090eac84620b551243b2288192d2a850ea8c0642b508a3c32a09182c21454448309302941883801e0a8) (h2k4N h2k4Z
 (h2k4U 0x302922290ab1898a92190043b2299083fb42322450c0a9092224611303801e02a) h2k4Z)))
 (h2k4U 0xea680d040c8eae8c4ca66e2468220ed0a8462036f20bb2c211880dbc42ce92a6204388a84b3aa10980a4a850ce8a4620254a0b3ca298810e22612cae84260292914323a91880952430ca8e4260384894b2a399008c8222ec92a6042390683c32299080b4182ed28a6042390583c23299080b4142f0a8c462038e4a3c2a311880d1922ad08e24602842932c23918088c8a2ac90e24602841932a43918088c863825050c3103201e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x864a4acc868ca4ae62064282010cae84620db690bc32a099034f124f0ca84602b6448bb42a189034f0a4ed0a86402b6428c3b2a19083290710cea84620ca41a43b2a19082aa8638851122444c22907001e108) h2k4Z)
 (h2k4U 0xaec84ac2ca68e6a064ec80286420acf0824609e708c3b2a189026ca450eca8640292490bc32a190827c188f0ca864209ec60bb42a118824c0c8cf0a842608e83143b2a19082380c30eca864209d618e81503108a1242c01e127) (h2k4N h2k4Z
 (h2k4U 0x6ac8ac6ac6ac8482446220090ed26042fb74843a2b19083e9c3130ca84620f846243b2a11883b9182f0a8c4620eae48e0321448c12908a1503801e0a9) h2k4Z))
 (h2k4U 0x2b21820b291b2839b22b9a09108343aa19081f0a610cae842607bc91433aa19009eea430ec8a64027bc88cb2a391809d91c12ad0806247a668343aa18901b59850cea86240788583c32a11881a6144f0ca8460262050bc32291809bc9230ec8a04627b4383b42a19081d48c4ed08a64027962c43b2a11809ae8690eca8640256418d0920c5109310a201e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b21b2a1a9b12a10908a1803cb2a1810bb4608f0a8c6420e5f0a43b2a18903a62510eca86420e749249110b0289188511303801e089) h2k4Z)
 (h2k4U 0x3021aa3b239292389a9a910880422b39180b247010e8ca2604a90c143a2b09902eb3030ec8a2406bb4a0c3ab2099029f944f08ca2406ad250bc2a309903221252144908a508a1903801e0e8) (h2k4N h2k4Z
 (h2k4U 0x8ac0a0c8a68424a6864220f2ca8460300850cc3229180bfe922ed0a84602ffa30c34a29180c020a380d0524428c4284921881c01e08a) h2k4Z))))
 (h2k4U 0x4283ab1328121a2b8940a33389a190843cb28190880c610eac864201c910c3aa31908072422cea9264021fcb033aca190087f2a10cea842601f8a14b3aa1809079a82d2ea846021d6984bab210980652450eca8604213690cbaa310980652250ec8a604213688bb2a4981087f1c0ecb2860421fc68343aa118807e188d2ea862041e660cb3aa1018875960f2ac84620194523c32a190084d942f2a8c46201944a3c322990084d923308ca06421da38433aa190804f8c8d0ea8624013e313b42a188104f0c30ce8a642013e2a343a2989004f8a4ed08a620413c28c3a3299080558710e8ca64201141a3c23298900450650e8ca620411218e0941490c401e405) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1b380aa029b3122391a10990a843b2a189035dc510ec8a6240bf50c4c2b20918355a432ec8a2640c7c88c4b2299083131318150322308a41443801e0a8) h2k4Z)
 (h2k4U 0x2810b23b1b1b92a128a9a1a090803a4329908268700c8eb2064299f8844b2a098121a60512ca8264086980cbb2a19009c75052eca8642071d40c3b2a19081c7c250eca8640271f08c3ab219009c73050eac8642071cc0cbab219081c7a252eac8640271e88c3b2a19081ca1850eca8640272860cbab219081ca1452eac8640272850c9112288941303801e207) (h2k4N h2k4Z
 (h2k4U 0xa046cc6a8aa8c2682248640090eb20264f99483cb2a19083cfd050ec8a6240f070943b2299083a3422f0ca86420e144948914302a1230641483801e0a9) h2k4Z))
 (h2k4U 0x2a0310321ab398abbb1c2989092032cba19081a5f01128ac246068d80a3c2c90819a15212e8ca2604675414ba32899015ed030eac8462066b08c3ab2118816a3032eca8640269ca0bcab21908195944f2ac8642064850bcb2a118818c929308ac462059648c8914248891903801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc60a846ca0c6a86284482212ca8e6402e5e703c32a0118b8c9850eca82064e60382b23c1881386070ac8f00624e3e1a5112244309308a42444881e0a9) h2k4Z)
 (h2k4U 0x86a4eca2ca82ac46826482401128ca0462bff84234ab9810af5d81308ca0642a49443c3229890285c910ec8a4260b7b2143a3299082ccc510eac84260bfa8c43ab211882e699108b02a2244521243801e108) (h2k4N h2k4Z
 (h2k4U 0x2aa3021a822b09a111908844b2a1810c03b04e92ac402701028abb421900c0486980d0924424a2250509303101e06a) h2k4Z)))
 (h2k4U 0xceaaceca02808e4668e504a2862420f12ac02464bd1843ab2190812e4430e8ca460231708a42cb081192f2a12eca846204b8a0cbb2299008c5a22eca9264024b070432ba19009291a0f0ca862403e8613c32a19008e99832cea846024a4584c2b209900fa14530ac846023a650bcaa31098122924f2ca8640233648c3b2a19009278e10eca864203d43143b2a19008f48c32ce8a46204082a433a299080a48a52eca8462029028c323a99081020712c8ea46202921943ab219080a406381509243109201e306) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32bba931b2992011aa0208989043b2a190834a304cb0e86420deac0aa43b190837b0e10eca86420c5a3143b2a19083620c30cea82460d1e29342ba1098347865a054108a488c1904a01e0e8) h2k4Z)
 (h2k4U 0x31aba022930aa9a9bb1089920032c3a19082a07010eac84206a16c13c32a0918285b03308ca6420a7c9144b229180a9f18321442a4228521303801e0a8) (h2k4N h2k4Z
 (h2k4U 0x2b1a0923b021b298129a09083ab4209813e8c250cae84206fd050f013028894222611301a01e049) h2k4Z))
 (h2k4U 0x8ece6a46ac8c862486ca440a2020ea8d0640285308ca2c31900a14a42d30a86420810624bb22989021998512c8a60247cc60c3aa318901a592512a8c60245c048cabb218901a58c4eb2c860245c030e0550490c42a01a01e127) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8ca6ca8a46864c6244822010eca86240f2b4243a2b1900bca428f0ca86402f206260321450c1290921223801e069) h2k4Z)
 (h2k4U 0x3abaa1b22901298b09a111882cb421810b3c2a10a8ce6240cee894abb21900b34160d0ae86420c3851342ba1900a9b142f0c8a6240a6e493c32298812d69230eac86240ce63842b3a1900b1d8c2ed08a6420c182a3b422988128f0a30cae86240b0e193b2c218812ba86380c8512430c22506401e1a8) (h2k4N h2k4Z
 (h2k4U 0xca6a2a68a4c66840082420f0b28624101850bac2499084060a38450522460e0248891303401e04a) h2k4Z)))))
 (h2k4U 0x28231933a41a1abb13ab2a3b189090802a3b49900858e20f0ca864201618122bb49900858d210eca864201614143aa31098057c250eca8642015d08bc2329890050288f08ca462011ea13c3228990050250f0c8a642011e913c2b20990037230f0ca862400dc8a3c32a19080332250e8ca62401406243a3291880479850ec8a26401405443b2299080479450eac826400dc4c43b2a18900371290eca864200cc49491123023801e285) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x24288806a486a042618850924442c4282911c0490a81c01e00c) h2k4Z)
 (h2k4U 0xa0426ec8ca8ace86c686422400a92d04602d47a044aa3091834ae108ad306402d47504c22b109834ad090ec8a6420ba7243c32291882cac890e8ca6420b2b143c23291882e9c490eca86420bfaa43c2b211882fe94908b0291228611303801e148) h2k4Z)
 (h2k4U 0x2a39c38aa32a3101b21aa90188902bb4211881fcb10b0ce86420848c143b2a1908210b02b0ce864207b89243b2a19081e2a430eca864209668933ac2118822d9910eca8642093660e81504224a0c41c01e107) (h2k4N h2k4Z
 (h2k4U 0x1b2abb229a289218120981083cb2a1180bdf5090d2a86420f7ca42a3cc11883c7064ce9306402f1c18e2121450c0a48701302a01e089) h2k4Z))
 (h2k4U 0x38b0221b28329938aa9a192108843aa31881171c22d2e8a62045cc984abb209901722452ae8c2460570893a2b4811896f9c0f0ac842605a25143b2a099016d0e12cea8640255a344ac32090195d0c32b08c420659c28c22b390981640652a8ce620455818e1121448c0a884c01e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc26aa0404c8a8e8a6284620af1286024e45882c3b21188381428f30a86240e3e4c50321450c1290921881881e069) h2k4Z)
 (h2k4U 0xac0ac08a284eaa66ce862446210ca926420bb8704ab3a18902ec1a0ed0a86204a5660c3ab21180a91142f08ac2640a524a43aa300992861230aec84602ba830c23ab18092b28a380d0524448c42881901e108) (h2k4N h2k4Z
 (h2k4U 0x300aa21b3132aa18991080423b29180bfdf01214510a28890a30609443801e02a) h2k4Z)))
 (h2k4U 0xa2e4c248eaa6c88ea60c846260c4210eca864024470943b2a1908112c230eca84260450c143b2a0819114b030cea86420406a43ac3200990eea82d0ae84620406522bb4208190ee942af0c8406244028bab420118910063905808a1303101e146) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b1923b0aa2b0329218821918833ac20901af5c24eb0c86420b4d08bc32a0918369124f0ca84620d6848bac321900b648c30cae86240d9619432ba190835406390580c22848c1502a01e0e8) h2k4Z)
 (h2k4U 0xca8acc6a02c8a86e4268464210cae84620a131244a2b1890284122f2ca86420a0e383ab4a11882808c328eb00462a0c28b22c3980928286380c91092448a1885401e0c8) (h2k4N h2k4Z
 (h2k4U 0x8a26eaceaa4868c486462210eca84026f810a2bb420901bcdc250cae86420fc21964160308a1230541223201e069) h2k4Z))
 (h2k4U 0x3b29a09a2b22929932329108980322cb8901a0b641128ac426067f8222cc30190a0ad8112a8c4260829443c2a309901a4488f0a8c24605bd20bc23290981c4c50f08ca26405b1123c22b091818fc430eca8642068c92424c0a90511283801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc86a8ac6aa4c466482422010eac86240ef49143b2299083bea30f0ca86240ec6615092444309302a21503801e069) h2k4Z)
 (h2k4U 0xc8c6a08606ec4c8ae2a4684220b2d086042cc0a84abb2118832b960d0ae82604a7050bc2a3109829b924f0a8c4206a3448bc32a189032e8e10ace80462b2e30c33aa099028f0a90ce8a2046a2028bb2c20901ab286380c8512430c22446401e148) (h2k4N h2k4Z
 (h2k4U 0x8a6cecaa82624246864012eca846210434143aa319084104250ec8a462101f08bc32a190840f94524448c0a8494228621303801e08a) h2k4Z))))
 (h2k4U 0xc8a2a80c4c68a086a26f0ec6424212b0e864202954834ba291880a4d04f0ca8640229140bb42a11880a3c82d0e8a642028d08b42a399080a2ac12d0a86420288a0ac3b218090a1a612f0a82640284914bc2a118808da432d08e462028288baca310188a0160d2ae8642027e5134aba190809f142f2c8a462023448bacb219008918c2d290a462027a1a22bc4990089086382450c41882901e246) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30a9030b1229b22a1a1a90908432ba0811b33c28ead084260a9b08bb2c21908360242b0ce84602d9048bb42a1180b5f8a3a0540c2230640c81901e0a8) h2k4Z)
 (h2k4U 0x3922b21b9309b81329aaa08192083cb2a1900a78b20ad0e82640780c42b43a18901e0308ad0e86420976c1432ba1098258a310cae824609628a342ba1098278130d0ae824609e04a3c32a09902748d0f0ca862409d2322b43a10982750b0ad0e824609d42a68150422909821901e187) (h2k4N h2k4Z
 (h2k4U 0xae4870ecac2aa86422864010ec8a6240f686443ab209183da1450e8ac4620f684a48512430c0a88942243801e069) h2k4Z))
 (h2k4U 0x31a82322918230c3a39a89299084ac3a11881d2520d0a8e4620756b04b3aa09901d52452d08a4602740583cab2189019494530ac8420660a50bcb22909816892530a8c420656248c3b2289901cc8e12b0c8260458830cb42299081c90b12b08c240665228ca32b891817f8652a8ec42065de18e0321450c42286201e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc6ca0a6602ae688a42844210cea82406e8380c4b2a1180b9a948ed28a6402e6a2c51121428c1288941821881e069) h2k4Z)
 (h2k4U 0x299ab22a30a3b139b1208918043b2a1900b13c832eac84602c229243b2a1188303a450ec8a4620c48893cb229900b09131414510a302a41883801e0a8) (h2k4N h2k4Z
 (h2k4U 0x30202b132211a1891188a84bab218094051318250321450c1290889483801e02a) h2k4Z)))
 (h2k4U 0xce68286c6aec8ca84062ea86042420acf0804264db0c2b3c209901154230eac842604fe91432ba1081917a42ed0a8264050c623c32a10099439830eca8260450a48c2bb218901370d0eb0c826403e4323ac3210098e90c30cea862404d81c433aa1890110063a0540c42282901e186) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x10b31aa99ab2102b0a2018910832c3a190837f304a8f0c6420e00383c2b209183338d10eca84260cce3243b2a19083318c4f0ca82640dcc2943ab218903730659058108a828a1424c01e0e8) h2k4Z)
 (h2k4U 0xa2c0ac484aa8c0c62868422640acf084260aacc0c3ab219082a6a44b0ec84620aae90c3ab209902ae865a054108a30611283201e088) (h2k4N h2k4Z
 (h2k4U 0x38321b2b29a18b91aa09108033caa19083f7700f2c8a6420f6380cbb2a18903d8d030eca86420f78c0cbaa319083f62292ea8c6240f0c88bcab218903f6144f2ac86420f0c50c9112424a1250621303801e109) h2k4Z))
 (h2k4U 0x38a82032b92319a2c0931a1090843cb200992364610cae8642089910c2b3a0918188422aed2820648d8a84b3aa11882262832aec8426062088bab4218902341a10f2a8246089260cac320990234160ceb28426089250c3b2a109822f9250eca8642063a48c2bb209901ad8a90aec8624057c28cab3a18901ad8712ace8264057c18e0542490c42483101e207) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b103280aa30aa1a099209904bb2a19083d124312c8a6420f3c4c50321450c12908a1883801e049) h2k4Z)
 (h2k4U 0xae80c68a8c468c8a6a2644220108eac4620d07c043b2289812a33050ea8c2640b36c0c3a3289182f7a450e8ca2406b3c90c3b229180add1890ec8a2604b2460bc22b09903401252144908a908a1503801e108) (h2k4N h2k4Z
 (h2k4U 0xca2a084c286a6082468420b0ce84621048c42c3b21908412b099058108a8250924310b01a01e04a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRRLRR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa8cac6a4648248262010ec8a640305e4a5052245108b02a12488c1903801e02b) h2k4Z)
 (h2k4U 0x2b1a989301b2312b228092118844ab20819352b210eca82640a9cc443b2a19082ecb04f0ca86420c9ec0bc2b2091832fa310eca82460cb84c3c32a10983510b19058108a88520c21901e0e8) h2k4Z)
 (h2k4U 0x32821b9228339311b1b8a0909a28322c49009a4ce20f0ac826408dd81232c49081a4cd210eac824608dd423c2329188160c290e8ca4260583093c32a1908235a84f0ca862408128c43b2a18901972250eca862408d66243b2a1908204930f0ca8642065c4a49110b02921443801e187) (h2k4N h2k4Z
 (h2k4U 0xac608c0ae48c2684822646a10eca86420f7308bcb2a18903cf18512ac86240f084950924444c0a888c1503801e069) h2k4Z))
 (h2k4U 0x2bb031b929bb2b2021b20a19090843b2a190815c6050ea8c6420565094b3aa188115ba832c8ea642056c68343aa108195a9832b08c0642568582cba31098154124d28ae620454e48bac2319009560a2c8b2e64205661c50924442c42283101e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x302a9b023b28b31209191a084b2a39180b8b1c10eac82604e2a382b3c210983810c4ac8f06024e241c5112244309304a42484881e089) h2k4Z)
 (h2k4U 0xeac8b00c8a40ace886264462212b08e6402b7f503b2c218902df444d0ae86402b7ea84ab2418902df224ceb286204b6650b3aa498812dc9230af286204b7230c2ba498812d98a380c910a310921841c01e108) (h2k4N h2k4Z
 (h2k4U 0x3028ab1192b21920a109804bb2299083fc283815032442892230611503801e02a) h2k4Z)))
 (h2k4U 0xea20c48a68c0c684c6eaece4642281092ce0246423a02a44b19009086410e8ac06243d98443a2b0189107e048f2b00426403604ba2b01098f15112e8ac06243f3423c322989009c4910ec8a4620287223c32290980d2c84f08ca62403971443a2b11880f3c48f0ac84260334a43c2b218900dca84f0ca842603ae943c32a1890098990f0ac842603126243b2a118810713108b028a1443801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe2caa2ca8e06ac84886462420acf082640dc908c33aa1018b652450cea84206d9090bb42a1180b630c9a0540c4228608a41c01e088) h2k4Z)
 (h2k4U 0x1218b0b1328a93821c39a28219083b42a0190a67c30f0ca8604299f0a43b2a1900a194250eca8642086508c2b3a19082432250ace8640290c88ac3b21908243124b0ec8640290c48b3c2a19082430a4cf0a8640290c28bb2c21908243064ecb08640290c18e4160308a41503201e187) (h2k4N h2k4Z
 (h2k4U 0x2b1312b1a00a9a2a018991083c32a19083d09890eca86420fa02968150422c12504c0c21a01e049) h2k4Z))
 (h2k4U 0xe48ca2ac866aca864ce4642280108d2e20647e7903ca2b10099bde0912a8c62046198122cc30190a0158112a8c60248034443b2291881bc4890ec8a426061f2143a3299081f4c50f08ca246063f1143b2a1908189244f0ac826408008a422c0a90521243801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3021a9aaa1a2b129090a18802a3b489813ba6210eac86240ee14243ab21188385c28f0ca86240e988c49110b02a2244541243801e089) h2k4Z)
 (h2k4U 0x2028329a820b1b110a891909a04bb2298902fba832ec8a6420c0e8a4baa31810b02a22f0ca84620bea523c2a311882ec12940c8909304941903801e0a8) (h2k4N h2k4Z
 (h2k4U 0x8ca8a6c246c6a2284460180c850c304a2250609483801e00a) h2k4Z))))
 (h2k4U 0x120c3a428b391c203b109ba9b2a1810843b2a0190887c310eca8604221b0a43b2a1900886c250eca8642021b08cc32a19080893210eca86420206c243b2a1890081b050eca86204206c0c2b3a19080682290ace862401a08942b3a1881068222b0ec864201a04a2c3b21890068124b0ec862041a048b2cc219080890e0cb0e864202063232c3a18900818c4cb0e8620420630b3c2a19080680a8cf0a862401a02933c2a18810680a2ecb0864201a01a3b2c21890068064ecb0862041a018e81502506401e305) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29302328c3a1a1131a89a18900423b299083617012ea8c6402cd34143a2b1188334b030ec8a4602c786243b2299082ed1852e8ca6420c78544ba329180aed1430ea8c4620bde494ba2b1900af792320c490c290912283801e128) h2k4Z)
 (h2k4U 0xac208e0a4cc28a8a706e48646420b12e846209c58843b2a1908270e030cea864207bb08cb2ba11881eea230ca8e64209b67042b3a09902691a10eca8624087a60c33aa19082691610cae8246087a50c3b2a091825c9250eca8462064448c3ab210982690e10aec8462087a30c2bb2189025c8b10aec8246064428c32ba118825c8690cae8624064418d0921450c42889101e227) (h2k4N h2k4Z
 (h2k4U 0xca4c046a2a8cae8206864420f0ca84620f38943c32a19083baa490eca86420fa28c68150422c11904a0c21901e069) h2k4Z))
 (h2k4U 0xa6ce80c8684aec86ca86a4242200cb0e86420709c023c2c89901c1d21308ca62406c140c3ab218091c1430f0ac82064610c243b2a09811b83052eca842606fca13c2b2118099214912ac8620466e50c3a2b11881789290ec8a42606da4948911250889903801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x302ba2a1b2a1b09188a1190022b4489813995210eca86420e5f08c3b2a19083851310eca84620e424a48914302a4248891843801e089) h2k4Z)
 (h2k4U 0xca0a6c6a6c8048e248464228112ae86420c2128433aa18812f9482f0c8a6402b6f08cc322990830da2530ca86402c343832c3a18903098c4f0ca864209fc2934baa18812da8a2ec90a6420c121a4c23a98902da0658250514290909884c01e148) (h2k4N h2k4Z
 (h2k4U 0xaa08a0868cca82646424212ce8a6403020584c32a10984039450ae8c46210242a43aa3180940406380d0921430c4248891823401e08a) h2k4Z)))
 (h2k4U 0xa6e48ce8ca26082a8c6caea242640a92f002464d9a0423ca990093de40f28ac02643b9843ca2b00918f7608f28ac042649d81244b3810993d580f28ac04624f3443c32298900be4910ec8a46202fb2243b229098103c850e8ca62404171443a2b1188128c490eca86240334a443b2a18901212890eca86240372a143b2a18900eba510eca8624042c9243b2a19081072310eca864204bc8943b2a189011819108b02511283801e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x64ca82a868ca0c64ac02684420b0ce82046de10a3c2b210982fdc230eac84260df0513c2b21900b609430cea86420dc228c3b2a118835f863c04c0a4248891884c01e0c8) h2k4Z)
 (h2k4U 0xc2ca886caa624a468648422010ec8a6420aa708c3ab219082a8a490ec8a6420a488a3c32a19082a59498148914302a41243801e088) (h2k4N h2k4Z
 (h2k4U 0x29b20b21331aba99028a19083c32a1180bf1142ed0a86402fc430e4160310a22224a0b01901e049) h2k4Z))
 (h2k4U 0xa046c08ce6a48e6c4ec2882246a108ad264028b18822c3c9810a2bd210eca862408ad4143b2a10981da4250eca864207af08c3ab219081d92290eca864208a66243ab219082201450eca864206e64c43ab219081c49290eca864205aa4949112302a12503801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc0aa848ec686aa248662420128eca6420f3bc043b2a118838b3030eca80462e7e50c3b22989039f1310ec8a4602e5448c8314428a4248891843801e0a9) h2k4Z)
 (h2k4U 0x21b2bb0291b41ba309a09092843b2a091833da450ec8a6240ce28c43b2290983322250eca86420c4a6443b2a091831c9450ec8a6240bf24c43b2289182d51254248514422c0a883801e0e8) (h2k4N h2k4Z
 (h2k4U 0x26824a8acce804a68226418858114340a2122310b01a01e00a) h2k4Z)))))
 (h2k4U 0xa080e84c8e4ac60c6a26c850e2a6242130ea864201cb183b2c218090724430ca8e620416f08b2a4399080703808b12c02461b4c843ab2188106b30290b2c2046198a8433aa11880652892aec86204136a0c3b22918805ea2928cea62040ec88bb2a499008711c0ecb0846021bc683b42a109804f984d0ea8620411c60cabb2118086d960ecb0862401905133ac2180904c9430e8ac64201a84c43a329890041124f08ac602410248cbab218810678e0caf0846201903232bc2189004b0c4caf08620412230ba42b11880410a8e90ac4260180293a42b188103d0a2ea90c46201301a3a2c31890039864ea90c62040e418e05424909401e3e5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc2a6ce4ac806ae886846a2420cf0a86024aaf0a3b2c21081af6c250cea84260d5a89342ba1188354129a0540c4248610b01881e088) h2k4Z)
 (h2k4U 0x31a29ab22821b9339a9309108a03c2b218109f9608f0ac860429838123c2c8190a60520f0ac860427eb4243a2b19081bbc290e8ac62408c1093c2b218901bc288f0ac864208c2a13c2b218901fe2490eca8642096e6443ab218901f49890eac862406c04a483143028c1443801e187) (h2k4N h2k4Z
 (h2k4U 0xa0a864ca8a6cc86684224200b0ed20426f82c843b2a19083b23032e8ca4026f2888cc32a1810be319112ca84206e7648e05424830c288941443801e0a9) h2k4Z))
 (h2k4U 0x302a32a82191b3a9b3b8a1a1108843b2a0901989d030eac8640262110acc321809183a612cae862405fc913a2cb00991891a0f0ca86240622614c3229900987122f0ca8602461438433aa11881800c50ce8a64205f22c43b2291881798692cae862045e018e1122424c22825401e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28320b22310a99a19189288043a329018b94d08f0a8c6420e510a49110b0292224611303801e049) h2k4Z)
 (h2k4U 0x3a9b32a9b20a292319091a08043b229810afae092ea8c4062a974243aa319082fa428f0ca86240b029243b2a19082e39890eca86420b7a543c32a190829d14924442c0a848c1243801e0e8) (h2k4N h2k4Z
 (h2k4U 0x2b0218231b0a09099121a83c22b11883fcc2924442c0a4889188511303801e02a) h2k4Z)))
 (h2k4U 0xc6a886ea0a6ca0868ec4e42424c210eca846204798143b2a11808cce0330ae86420477283b42a11808cc4830ae8c62403cb0942ba311880abc22cb08e4620476d04c32299008cc3032eac826403ca914bab219080aba430aec860244745844baa11880a714312e8c462046a4a44b2391808c91232ea8c0624474382bcb2190811a8d0ad2e8640232430b3ca299080a70a30a8ec46204721923c4b11808aa06344448a22306101e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa84e86cace688c6a462422400af3086420dddc03cab21881361e04f2ca86240c5d80a42bc8091b75d2130c8a6420c1b40bc32a19083754250eca86402c5308bc32a1908318b032eca86420dde914bb2a1900b1ea42f2ca86420dd04a44b229900add12324448a2230611503801e188) h2k4Z)
 (h2k4U 0xac88aec0204c26a8e6264468210e92a6240a5928433aa0981295c82f0c8a26409ff08bca329890294930cf0a86204a5430c34a29081a830a38250514302a41881901e0c8) (h2k4N h2k4Z
 (h2k4U 0xc026aae8a6a64ec484822600e8d124062fcd883cb2a1018bf1e088cf124062fcb4843b2a19083914290eac84260ec1093c32a18903b8a290eca86420f8e4c49110b02a1250621443801e0e9) h2k4Z))
 (h2k4U 0xecaca80c88046a2ea66e424864210ecb220648553023acb098120c2a130c8a624069aa14baa30990208224e92ac26408305844a3298811a6942f28ac260482048cc32a19082110e130ca8462071a3244ab218901670c530ca8620459c30bcaa309901928a52ea8c260460028bca2b09901800652e8ac260464a18e0341428c22506401e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x32381aa312a23b109a90988022c3399083c4f010eca86204ee6c13c322989038f3032ec8a6420e7a894baa31900bc4222f0ac86204f0c50c8311430a2250641283801e0c9) h2k4Z)
 (h2k4U 0x28302012b1a90b2b39a098992043b229890338c232eac86240cd69143b2a19083379910eac84260bc45143aa310983121254248514302a22303801e0a8) (h2k4N h2k4Z
 (h2k4U 0x2332993a89310a189920043b22989040d224f0ac8624102a513c32298904029254248510c30c0a88941903801e06a) h2k4Z))))
 (h2k4U 0xe0808c6acb08a064864ec8e4462221128ae620433d3043ab211808cec48cb0e86420338c84ba2b10980cdb04912ca42603289843a3290188ac2450e8ca402627890cba2b188109d22308d2a0642334683c32290188cc984f28ac64023304a44b2289900cb0e0acf0842602ae312b3c2188109c8c2cb08e64202b62c3ac23108189b8a2ae90c46023241a2b243908189f06384503092885401e246) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xeca86c8eaa2464a2c6628442010eca86402da8a0cba2b188133ea230eca86420da66443b22989034c1850e8ca6240c4c5143aa318903471258150322430c22503801e0c8) h2k4Z)
 (h2k4U 0x8a26ca0a8cae866a84ec20462420acf0820469930a2c33a0901a15c24ad0e8246080508c3ab218902721250eac8642092048b243a9180a7a0e10cae864209ac3242b3a18812520c30eca864209542a433aa188122a8a30cae846208f01a432ba109826a0650cae860248b218e4160308a12305401e1a7) (h2k4N h2k4Z
 (h2k4U 0xaac86a8c864a4c2406220640f0ac86240f9e513c32a18093e41432b08c6420f9e2a4b42298813e40a308cea6420f121a4b22b98903c48650a8ec6204ea218e034848514308b02306401e0e9) h2k4Z))
 (h2k4U 0xa0c826e8ce8ca4c6a826a4624201290ca642079fc044a2b09181e6e0290cf20246781484c22b18811acd052e8ca624057f40c3a3298901c7c250ea8c604270508bc32a18091e4b090eac86420758c0cbb2a19081e7282f0ac864207285244ab219009c2942f0c8a64206324a44a2b189018c924f0c8a64025ea48c89142448c1903801e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x201ab2b2a1a1b2289190890043a2b1810babd08f08ac4260ead093c32a19083aaa510eca86420ea86249110b02a1228511303801e089) h2k4Z)
 (h2k4U 0x2032b2b2031a212b99109990882cbc21900b1ee210eca86402b5b08cbab2190830f2252c8ae6402c787034aba189031d9450eac86420c68384ab3a1900ac30c30eca86420c502a34ba298812b30a330ae86240b701944ab21900adc8634248514302a42484c01e168) (h2k4N h2k4Z
 (h2k4U 0xa8a8ca8cc4668424622012ec8a64030348c3c32a118840a9494148314428c0a88911903801e04a) h2k4Z)))
 (h2k4U 0x32128c1b02a213b2ab193a098190882bb4200918df430eb0c8204637d0a32c3a19009244250eca8642034308c3b2a099013d2290eca8204643c88bc2b2189013d130f0ac8024643c48aa43b190094b8e0f0ca824605243143b2a18109470c2ed0a826404ee2a3b42a109810c0a4f0ca826403b628b3ac2189013b870ceb0824604301943ab218900ed86390580c12905201e226) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8ea2ca684ec6aacc8604286420f2c8a4206dfb244bab21900b71485128ca2406dfa9243b2a1180b7124588540e0122308a81c01e088) h2k4Z)
 (h2k4U 0xa84ccac0866aa28ac264862412ec8a6420b1b814bb2298902c65090ea8c4620b170a3c32a19082c52450eca86420ae6543c32a18902b194924442c0a888c1243801e0c8) (h2k4N h2k4Z
 (h2k4U 0x28389b24112a3ab20991908043a3291883ec4850e8ca4620f2f20c3aa309183ec4510ea8c2460f2f10c3b2a18903ec4290eca86240f2f08b02a22448c190521243801e0c9) h2k4Z))
 (h2k4U 0xe6c4048c2ca8608eb02648642a20cf0a8642091a9843b2a0918245a24eca926420912704ab3a19082429a0d0ea864209006143b2a1900a3e1830cea826408ee583c32a098121f9430ec8a64208204943b2299009899230eca862408ee383b42a188121f8c30ce8a462082029433a291809898a30ace864207261c432ba11881c98690eca864025c818e034448911308a401e227) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b02a82131a8b192189118a043b2a1810bcaa430ea8c6204e3888e0940c8514304a41283801e049) h2k4Z)
 (h2k4U 0xeca26c2a8ca864a86c862044212eac80426d18323caa31009b460b18854121380941281881e048) (h2k4N h2k4Z
 (h2k4U 0x2a31990a9aa11209880503214510a304a0a488c1903801e00b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRRLR : E19B.Tree :=
  h2k4N h2k4TRRLRL (h2k4U 0x100ca84684ce6a6a2c50eac84f106842201290ca46200c1c0423ac918802fe20f2ca86402087813cb2a1908021e0290b2e02640bd5022bc4918802ed21308ac206406f424c22b0901813d05308ac246004f40c3ab218900234450eac8620408d10c3b22918801cc290ea8c42600570943aa31081815c22d12ae20640bce032c3c990802eb20f0a8c026406ec43c2a31081813b04f0a8c426004ec0cbb2a09900232852eca8260408ca0cba32990801ca312e8ac2460056894ba2b0901815a22f0ca84620076623cb2a1098017984f2ca8420605e60cc2b2190801d95112ac8246005e5144ab20901817942f2a8c64200ac4c44a2b118802b128f2a8c42600b8493caa3108182e123242483801e444) h2k4TRRLRR

set_option maxRecDepth 100000 in
private def h2k4TRRL : E19B.Tree :=
  h2k4N h2k4TRRLL (h2k4U 0x33a981bb422b1229baa3901aa419090884c2ba1908017ca0ed0a8640205d20cc3aa1908017c60ecb08640205d10c3aa31098016c24eca90420605908b2a439908015b80cb08e6420056d032c3a19008153210eca84260052c14c32a108181430290b2c204604ea84b3aa1188013288ed0a8264004aa0a44ab0811813a612cae8462004c923b2c20990012a432ca8e26400488a42bb20918011a252ca8e042604488c22cb00918139a0d2ea8642004c6433c2a1890012983092ac024604e5834aba1908013150ceb08624004a50b4aa39890012130b0ec842600464934aa39009811122af0c864200422c3ac3211880108a8ed08a640204028abb421908010870ead0846200421a3b2429900810063845083101e464) h2k4TRRLR

set_option maxRecDepth 100000 in
private def h2k4TRRRLL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xac0a0ca6826848464220eca92246105848c2b4a10984160c2ea92c642105618e03424450c29092224611502a01e06b) h2k4Z)
 (h2k4U 0x2843392339218991a28992288044ab218902ec608f0c8a2640a59223c2a3091828fc82f08ac2460bbf10bc32a19082ee22909302a1250641483801e0a8) h2k4Z)
 (h2k4U 0xeac8ca8e64a86e2482c6422640108af20642929883cab21809174e08f2ac860247ab813ca329810a50d08f08ca64207af0a3c23298902414250eca86420792a43c2b2189016f288f0ac8642074ca143ab219081fe248f0ac862405f48a3c2b2190819d2250eac862409406248314302511303801e1a7) (h2k4N h2k4Z
 (h2k4U 0x322a281a3318b12898991203c32299083d4930f0c8a2640f064a49112424c0a88941843801e049) h2k4Z))
 (h2k4U 0x2a121bab11baa293b08329ba08190832c3a190814a304cb0e86420538c0ac33a091813da90ceb08462043ea133ac209181322830aec842604f6523b42a190810f944ed0a842604c850b2cc219081500e0f0ca824604443443ab210981110c90eca8642044a3143b2a19081118c30cea8426051a29342ba09181468659058108a284c01e1e6) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc408cc8a0284a6a86246420ed2a84602e123260921450c1290609281881e029) h2k4Z)
 (h2k4U 0xca08608a46c88c684c246242a0af3086420b41c044b2a09812ca6048cb122064b39483c32a10982c9424f0ac86240b34c0cbb2a1081ad0a42f2c8a6420aee4c3cb228901ab492320c50a4228621443801e108) (h2k4N h2k4Z
 (h2k4U 0x32302b90a9899212a1884a3ab1900bf9a22f0a8c4602fe848bab4a19083fa8638151120c28c2250510c82c01e06a) h2k4Z)))
 (h2k4U 0xae86c0e48c2ca864a842ac86426200cb2e8642037fc044a3290098dce09128ca624036b80a43cb00918df5412ec8a246035940c3ab219080ddc48f0ca8642036d10c32bc80918d9b210ea8c620434ac13c32298900b7b030eca86024380a0cbaa319080b2a292ea8c624028a894bb229908093222f0ac8624034e513c32a18900ba942f0a8c6240348493cb2299008c992321430941883801e246) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8e64a84c2084a6cce602642a80aed080426c9f0c2bc321009b27c28b0ec86420aa508c3b2a118836c9230cea84602d6228c32ba1900b58863c04c0a4248891885401e0c8) h2k4Z)
 (h2k4U 0x82cae8c4c68c8a0ea62e60462240aed0824069b9093c2b2118822dc230eca862409b49143b2a1890224242f0ca846209a8523c32a1900a2c942ed0a864029ec28b43aa109826b8650eca864028ae18f01302908a1844c01e127) (h2k4N h2k4Z
 (h2k4U 0x32821831b123212a2909089843ab21900bbc2430eca84620f6a8a43aa31900b98222f0ac86420fa64c5032245109304a41483801e089) h2k4Z))
 (h2k4U 0x20192b3bab2a18a28b231889190023cc281099e95808f12a6024761504ba2b09901b3d110ec8a26407592243aa310981cac830e8ca624074b1443a2b10981b84430eac864207466143b2a19081a49510eca8642068c51424c0a90921283801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x311aa81821a43a8a9a091082c3ca1900bb0620b0ce86042e9508cc33a18903a4a24f2d086420ecc50b4c2a18813b2922d12a86420eb02a50924444c4282921841c01e0c9) h2k4Z)
 (h2k4U 0x2aec80e4cc8624826a64864200ca9122640c8dc03ca2b099030160330ac84620a0f40bc23290982c9442f0a8c4260a0ec0cc22b11882c9222f2c8a6420c8a643cb22899032218321430a2250521243801e108) (h2k4N h2k4Z
 (h2k4U 0xc8e086ca8c8264a2644200eb2c8624103bc043ab2190840a303128ac64210384a3cab2188140012320c490c28894224641443801e08a) h2k4Z))))
 (h2k4U 0xe86ac084c6aaed024668a64a8e242200eb0c862401f7c02a3b4989007d620f2ca864201eb80a2c34891807cd21308ac24061b5414c22b11880515030eca842601c10943b229081859422d0b2e04261eed03ac348918075320f08ca06241b0c43c232980904eb08f08ca642011ec0c3ab2118807a2490eac864021e490c3b22989006ca310eca846201428a4bb2290098482230eca862401ca643c32a081185c1830eca82640138523c32a109806b944f0ac8204612650bc3229890043130f0c8a26401824a3c3228918041924f0c8a02460f848c89142843801e365) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa4c86e62acca8064a802844620b0ec82640d4908c3b2a1018b5a304eb0c84620d6c3242bb2188135a863a054094228609302901e088) h2k4Z)
 (h2k4U 0x282231c39313a9929baa3190888032c3a190826770112a8c42607dd80cc22b09181f7502cb0f26402998c843b2a1900a303050eca864206dcc0c3ab209902612450eac864026fc90c3b2a118825c2290eca8640266a88bc32a1890261184f0ca846026fc60bc2b2190825c130f0ac8460266a48c8914424a41483801e1c7) (h2k4N h2k4Z
 (h2k4U 0x23b20a98a928a218299901082a43b11883b6483308ec6420ed8c0baa4c09183e5064ea9302460f9218e2141448a1250701282c01e089) h2k4Z))
 (h2k4U 0xca6c8aa08608c4aece6268442210eac82460699812cc3210189982612ac8e64206508942b238901990a232ace846206906833caa09019a1982f0c8a64025a648c3b2a180919f0e0cf28a26405e0293a42b09811558a2ceb28462062c1a48910c30c22905101e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc0808ca8642c6aca464622810e8ac4620e5e8a3c322990838f1910eca86420e166248312430c0a84941243801e069) h2k4Z)
 (h2k4U 0xe6a82ca8ca4ea4862442628008f30a0426bf1604c23289902fad110ec8a2640b6d2243aa3109829d4830e8ca6240bab1443a2b10982e244309302a4248511283801e0c8) (h2k4N h2k4Z
 (h2k4U 0x60aaca8a64688244286200f0c8a642100b413c32a19083fb145224430c302a1250641283801e04a) h2k4Z)))
 (h2k4U 0x3922a9a133a2b19930a33a88989002a34b881912ae40f0a8c02644a9843c2a3081912a6088cb2e20644a7503c2a30099129510f0a8c20644a54243b2a19080b84510eca846202e1123c2a309180f3a90f0a8c42603cea23c32289180a1a50f0c8a42602869243b22909811b244f0c8a24604368c3c322909810da290ea8c24604a26443aa310981289890ec8a24602fa5443b2290980be94921422c09243801e266) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x64e4cae840a6a8cc6880262240acf084260dd68a2b3c2190831aa24cb0e82460dd64c32c3a118831a924f0ac82460dd62c3c2b2118831a8a50eca84260dd61a43b2a190831a865a054108b02941883081e108) h2k4Z)
 (h2k4U 0x3932b389b20321aba21908a9033c2a0118a9aa612eca80642a4a90bb42a1018a9a960f2ca86042a4a50bc32a1900a9c8e0ed0a86402a7030bb422909829b0a50ec8a6420a061c3c32291882818698450911422c12886401e128) (h2k4N h2k4Z
 (h2k4U 0xe86240ceac8ac8a42866420b0ce84602fb709342ba18903f3144d0ae86204fd050f013028494222621301a01e069) h2k4Z))
 (h2k4U 0x30aab21922b29b101230981a09083ab4a1009a1ba60cb0e864205ba9432c3a19081992490eac8462086c8c43b2a190821aa24cb0e8642084e6443b2a190820b0b10eca864208421c68150422c09283101e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa04c8cac06a6e6886242a4210eca86402f1e90c3b229900ba5a22f0ca86402f2450bc3229900ba0922ed08a6420f142a6054448312308a41841c01e0a9) h2k4Z)
 (h2k4U 0x38a1b2b1429a29ab09921088032c3a118833b70130ac86204bd141432bc881933ab210eca86420c08c0cbb2a18812ed2230eca86420bbc5143b229900ab69310ec8a6420a7e493c3228901a9f123244430a284941883801e128) (h2k4N h2k4Z
 (h2k4U 0xa48aaac646c628462820108eb20463049883c32a190840b604f0c8a6241037094c3229810bffa254248314302a4248611303801e08a) h2k4Z)))))
 (h2k4U 0x3a8a33212ba8218193231b9243a9908844a2b9890050cc12ed0a26041412833c2a189004fc84d0ea8604213d20bcc32809904ec60ceb08604211d10bc2b21098041424f0ac860420f508ab3c2189004e32130ca86420136c0a3cab010984d26130ae8624013290cc232909804c225308ca60420e488ba2cb100984b9a112ca8642012c6244b2a190804898312c8a46200e64a44b22990083392330ca8406212a383acb2118804a0c8f30a8602411830c34a291880350a8f308a42600fc293c4a298090348a32cb0864200e01c4b2ba190803686912ac862400ca18e09442905101e385) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b0a191a2812a18a1908681503029422461128320b01881e00b) h2k4Z)
 (h2k4U 0xe4ac8668ae2cac86c22486400e930c0624d3fa044a32989032f608f0a8c2640a312243aa309182c5482f08ca2460ab51243a2b09182f44430eac86420bb8a243ab21908328a850930294190511283801e108) h2k4Z)
 (h2k4U 0x32a029b22329ab11a3a0909190803c32a1908259430d0eb2640295ec843b2a1908239b0930ac864028c8924bb2a19082282452ec8a46027428a4bb2299081faa24f2ca8640295260c4b2a19081b5128f2ca864026ca48e0341488a41503801e147) (h2k4N h2k4Z
 (h2k4U 0xc0a0a8aca42c468462642812eac86402ed490c3aa318813b2222f2a8c6240f764c60940c5109304a41883801e069) h2k4Z))
 (h2k4U 0x2a01b0320b139aab28ba990918a04a3429810970700f28ac40265bf824bab2188116f504d0eb202645bac83c22b190815a3032ec8a46025ac8a4ba32988116e2230eac862405ae513c2b2181096692512c8a420659648c430c284941883801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x282022b30120a93109990a182c3b2190838fc4330ca86204e3c3832cc2190838b8c2b30c86240e021950522430a1250889905201e089) h2k4Z)
 (h2k4U 0x3020aaa2a31b0a9193119188802a33c9180aece210eac86042bb1824bb2a1810aebd090eac86420bad0a3c32a189028aa290eca86420a88623c32a19082e994924442c0a84941243801e0e8) (h2k4N h2k4Z
 (h2k4U 0x2a29b21330a229911888043b2a1180bfd2294148312430c0a84941883801e02a) h2k4Z)))
 (h2k4U 0xc864eaa4c88ea6aee24cc8622640108f2c42604539044b2299080f660890f2c2460453504c32291880f65110ea8c426043520c3a32989008e450f08ca26402391243a2b10980904430eca8462038a9243b2a19080d6244f0ac864203fe8a3c32a19080e2950f0ca846203585143ab211880ff93109302a41883801e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2a3011b3821a0a8b9a9890a130323ac8189370620f0ca86420daf8443b229908312c312eca86024d66944bb2a0118b53a452eca86024bee8c4bb228118ad2a24f2ca84062d78513cb229018b491254248510b02a21903801e128) h2k4Z)
 (h2k4U 0x29333a399229ba9b0a10a9a089002a3cb190827d8710e92c46209f61a3c32a190827e864f0ca864029fa18e2150490c22c06801e087) (h2k4N h2k4Z
 (h2k4U 0xc2a4c286c806aa8846062421308ca6402fbe18e4148482e0224510c82c01e029) h2k4Z))
 (h2k4U 0xc0ae0806e84a6c8ca6e2c68442210eca8240682140c3ab219009d5442b30c86024812983a2cb0901a079a0d0e8a624081c613caa3091815b924f2c8a640258848c3b2298812050e0eb0c824607d031433a2918819c0a52eac846025661a4323a90981560650a8ec620455418e0522430c22825401e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8a6ac6a6c840a8c402286420aed086240edea0bb42a19083bc8a4f0ac82460ef81964160422c1228521303401e069) h2k4Z)
 (h2k4U 0xa082cc88ac6c28a4ec464622010eac84062cc582242bc818932c5212eca86042a694243b2299082a44290ec8a4260c97093c32a18903302490eca86420b28623c32a19082b192924442c0a848c1443801e108) (h2k4N h2k4Z
 (h2k4U 0x2a1a33328932a119188803c322990840d9314148314428c0a90911883801e02a) h2k4Z))))
 (h2k4U 0x29b23a103b1832298b1ba0a19089282a3b49900897e20f0ca8642025d8143b2a1908096c230eca8462024aa243b2a1908094a850eac8642024a9443ab21188094a450eca864202388c43ab2118808e228f0ca84620258623c2b2190809615124448c09243801e166) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa24cc68a08eaaac8e68422640a8f126024d91883c2b21908359e08f2ac86402d8b812433c9881364d20f0ac84620a670a3c2b210982d1c250eca86420d74a13c32a18902caa28f0ca86420b348943b2a190833c13124442c0a50621443801e148) h2k4Z)
 (h2k4U 0xc48a28ca6cca6840428866024a210eca806429d50c43ab2099020fc230eca864209ccc0aa3c309902770e0b0ce846208d43242bb210982350c50eca8642088430bc32a1810a578a30eac8640295e18e4160290891504a01e127) (h2k4N h2k4Z
 (h2k4U 0x283322a3189298aa0989910043a329900be9e050e8ca6402f6b4143a2b19083dc2250eca86420f56623c322990838c1850eac86420eac5148314428c0a90921303801e0c9) h2k4Z))
 (h2k4U 0xe4c68a086ca2c8068ce462a2440b2ec8624074a983ab4a09019aaa4308cae240665088cb2ba08191ca9a0b08ec46207204a242bb1881194122f0ac8640273e3832c4a09901928c4cf2a862406a2293b24a89181640648af2c460255618c8312430c12885401e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xac8ca8040a8c4a66422486212d0e86420e7d483ab241810b8fc22d0a8e6240e7ab02b4c21900b890c2f2c906204e7818e0522450c0a30641482901e0a9) h2k4Z)
 (h2k4U 0x3010229a80a31b23b2a09909903c32a19083136030eca86402c4b20cbab218812d42432ea8c6240c328c43aa318092f6222f2ac86204b1a50bc2a318812c21234245109304a21903801e0e8) (h2k4N h2k4Z
 (h2k4U 0xe0c0aa86ac4848626822412aec8640302a583cab21018c039250aec864210242a4ab3a188140386380d1121448c22448c1823401e08a) h2k4Z)))
 (h2k4U 0xac68ea08e08c46a86e82a2ce4226408cf2a240650b50233ac8901942d212eca864205094243b2a118090a4490eca846204eb1143b22918090a4290ec8a46204eb094bb2a19009312512ec8a64024c48c4bb2a10819419832eca8642044c5443b2a11880e81490eca864023ac50cbb2299081131310ec8a46203a04a43b2299008eb12380c90c12883801e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca864aa6a4c20c8a6820684420cb0e80642dfd0c32bc20990351422cb1280642dfe3843ab211883600c8f0ca84260d803143ab218813588c2f0ca84206dc228c3ab21009b7086390580c0a90891504a01e108) h2k4Z)
 (h2k4U 0xac82e06a048ac84ca6462846208ad122604aad4843b2299082a3c230eca86420ab4923c32a11882a29490eca86420a284c3c32a118829612922450c0a90891843801e0c8) (h2k4N h2k4Z
 (h2k4U 0x64cc2a8aa840c68028466420caf084260fd4c23c32a09903ea0d10eac84620fa4316815042290a24609302a01e069) h2k4Z))
 (h2k4U 0xc2aca608eaa68c0870ec48642420f30c860428cd18432ba18901fec24cb12802648cac84bab219081e5230ecb0864028c8684c32a109822498512ca864028c660c4b2a0918162124f0ca8240661c48cc2b218902310e0ead28640289230bb4aa11881800a4ed2a8240660228cb2ba11881ae068ecb0862045a218e0342490a22445401e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa86cc0a4ae462c4628a4280f0c8a4602f344a50520c48c0a848c1903801e029) h2k4Z)
 (h2k4U 0xca8c848caa86a4686460220420d0ea86240b9d114bc2299082e7228f2ca86420b9c52434a298902e70a58452122304b01901881e088) (h2k4N h2k4Z
 (h2k4U 0x1ab0932a009a820aa19108433aa0811c12c29a0540c22448c190490c82881e02a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRRRLR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3329a9920a1a9109a0806094148314302a1230641483801e00b) h2k4Z)
 (h2k4U 0x8c4a0c28c2aaec648660248240e8b0c6420d409832c3a19082aba50cb0e86420bda9243b2a190834fa25a054108b024a0c42c01e088) h2k4Z)
 (h2k4U 0x2a39b132b9820ab9ab3209209903a4b40091a3a681128ca046287d843ca2b0099234608912ce02469556044a2b0099227510f0c8a62405772443b2291881964890ec8a42606b32143a329908232c510eca86420624a443b2a19081a5288f0ac842608968c43ab20990240a290eca8642080664422c0a44521243801e1c7) (h2k4N h2k4Z
 (h2k4U 0x329a3289a9b1131092218803ca3298093dce08f2ac86204efb813c2a319083dc4290eca86420f16a143b2a18903aaa490eca86240e849149110b028c188541243801e0c9) h2k4Z))
 (h2k4U 0x2b223931a0aa29930329b9209908083cb229908151131128ca46205444a3caa31098152924f2a8c420654a48cabb211881530e0f2a8c640252e313caa3190814b8c3128ca20644fa2a44a3289019158a5128ca246045628bcb22809913e870f2c8a4206456193cb22909811586388541243809201e1a6) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2831a2312a1b28a9098932003c32a19083882510eca86240e205449110b02a2224611283801e049) h2k4Z)
 (h2k4U 0x4acea028a68cae8ce268644212ce8a6240b6ea13b4aa19082db160f0ac86402b6a50c4aa3188128d9232b08c6240b68294ac2318812d98a2c8b2e6420ac019322cb9900a8506380d050c2508a1903201e108) (h2k4N h2k4Z
 (h2k4U 0x302a2b1932b0992120988043aa311883fb92920c490c302a2250891843801e02a) h2k4Z)))
 (h2k4U 0xa0804c60ca4eec6a68a50e82642820b30e864203f78843b2a19080fd6030ec8a640226508b44aa19080fca610cae846203f090c3b2a09180fba252ce8a640230888c32a399080fb1c12ace864023ea68344aa19080fa184d12a864203e660c33aa09900f7160d0ae8460239c50bc32289900d4924f2c8a460227848c3b2a18900f70e0cb0e8640239c30bb42298900d48a4ed28a640227828c3b2a19080b00710cea846202c01a43b2a19008940634448911308a401e2c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa06ac8a8c686e4cec224864200ead302046dc8d02bb4480993723212eac86420cd0944bab21180b2ba432ea8c6402d1488bcab21188345144f2a8c4602cd04a3caa3190832b9258150312430a21903801e108) h2k4Z)
 (h2k4U 0x2b3991a9233a8b2b192228a018904bb2a1900a4e45130ca864028bb114c32a1900a774430eca84620960a143b2a1188276a832eca842609f21962160340488c82c01e0c7) (h2k4N h2k4Z
 (h2k4U 0x6c8aca688a4c268a44622010eca86420fbb80c3b2a18093934432ec8a6204e4c88d0522430c2284941823801e069) h2k4Z))
 (h2k4U 0x3103aa82183a9ba9b1130a1908a04234a88119fce412e8ac24607f18243b2291881f9488f08ca64207eb144ba328918185243308ac46206e88a4c22b099018622312a8c62407ee4c50309304a41483801e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc8ac04a0a86ac6e684224620b0d284062ee2a84b42a01893b8160f0ca82064eb6493b4aa01893a38a8f0ca86024eca1c6054249108b10921823101e0a9) h2k4Z)
 (h2k4U 0x80aceace2c8a86884e62644200a8d124602cb1883cb2a1018b03e08f0ac86042caf423c23299082cdc290eca86420b2a9243b2a19082dea310eca86420a1c8a43b2a190832b18924442c0a84541243801e108) (h2k4N h2k4Z
 (h2k4U 0x48ca6ac808480624262a41c04c108a8492230641444a01e00a) h2k4Z))))
 (h2k4U 0x8a6f04c0a6ce2ec86448682aca824201290ca642021dc0423ac9810886e20f2ca86042187823cb2a1881044604f2ca8624011180a33ca809908654130a8c26040ff414c2a3099003fd02f08ca4620189123c2329908045c44f08ca640211710c3a2b19080434250e8ac640210d08c34ba8099086380f08ac26040fec13c22b099003fb0330c8a4620188a24c3229908045a8530c8a6402116a0cbaa319080432252ea8c640210c88c4b2a189004198512ca8620410660bcab21890041944f2ac8620410650c90941283801e325) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa6c0808c6ac4c6e248482264a0e8ad24620d838843b2a190833dc232eac84260cd6894bb2a189035c9850eca86420c684c43ab218902eb9254249111302a22503801e0c8) h2k4Z)
 (h2k4U 0xa088ce6ce7042aa26ca84642420108eca64209bdc03cb2a190826ee032eca8462076540b43ac8091a6e3210eca86402766c143b2a19081da3030ea8c42609b68943a329180a2d2230eca842609846143b2a11809be1830eac8642097a5443ab219009a39430ec8a46209704a43ab211881939250eac8460264048c8911430a42483801e1e7) (h2k4N h2k4Z
 (h2k4U 0x31aa2a30ab12931091a1880322bc9900be8620f2ca86042f4d823c32291883afc290eca86420ee29243b2a19083c5a310eca86420e208a49110b02a1188541243801e0c9) h2k4Z))
 (h2k4U 0x3020a982a22b9ab3b232999091083a2c481909bae20f0c8a64206e94143b2290981b7424f0a8c642061308c3b2a19081b9a510eca846206c28a3c32a19081b9188f0ac864206e25149112302a11303801e107) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x1a298293298ab120812121883c32a19083972510eca86420e648c68150422c1190308a41a01e049) h2k4Z)
 (h2k4U 0x3b303a9a30a28293189a1910843a3299083065030cae84620c1710cc32a1900b063032cea86420c16a0bb2a49908305124eca926402c1248bcb2a1900b040e128eca6420c0231423b29900a820c32b08e6420b78294ac239900ab80a2ca90e4620b781932a439180ab8063814890c2508a1905201e1a8) (h2k4N h2k4Z
 (h2k4U 0x32a02823131291891889a043b2a19084086050ec8a642101c893c32a1188407949244430a302a2250611303801e06a) h2k4Z)))
 (h2k4U 0x3a2a82239b2829930b1a43b11891083c2cb08191304a10cea864024b92243b229908104c28912ac26044c0984b2ba181092e2452e8ca6240412893b2a4990813b1c12cae824604ea684c32a10099099830cea826404ea583c2b210819099430eca864204e04c3cb2a18810dd1230eca864204d6384abb211880ea8c90ace842603aa3143b2a18810e70c32cea864022c82a433aa18108cc0a50eca840262b228cb2ba19008cc0690cae860422c8194bab210818ac86380d0514308a401e2e6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xca468a6c20acac6e8402642480aed082046dd70a2c3b20901aecc24b0ce82640b9708c3b2a189037c1250eac86420d8248c33aa18903668a50aec86420d5428bab421900b60063c04c0a22448c1905201e108) h2k4Z)
 (h2k4U 0xa086ec24cea8a62a864628420108ace4620a9fc04c2329180a8ad050e8ac4620a98c0bc232990829f944f0ac86204a8250bc2a3188129f12320c510a248891903801e0c8) (h2k4N h2k4Z
 (h2k4U 0x8e20e0a86a8cec46a24842610ce8a6240fd2584bb2a19083b39430ec8a6240ece48c3b2299083f48e12cea86240ece30c33a299083b38a30ec8a4620f141a433a290983c50650eca86204e4018e034148914308a12306401e129) h2k4Z))
 (h2k4U 0x382b228201aa29993339099108a02432c8099228d212eca864208954243b2a118821f448f0ac8246087710c3b22918816d4290ec8a264070108cbab2189022725130ca862408288c44b2299081b2930f2c8a46206ce4a60524302a21443801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x302aa22b1a90b1a1a11098803c32299083cc988f08ca4620e505248314428c0a90911243801e049) h2k4Z)
 (h2k4U 0xa8ea8c6e28eca408ac406264210eca86420b4cc12b43a09182f5b030eca86420b52a12c33a109832c2830eca84260cf82943ab2109833f0659058108a28521303401e0c8) (h2k4N h2k4Z
 (h2k4U 0x86ac884c466a42600824210eac8426103a514c2329018c0b9430ae8c462103a2a4a42b1180c0b8a380d0921460e0248891303401e08a) h2k4Z)))))
 (h2k4U 0xa60900ea68c8a60486c2e8a6d0e2442130a8e64201b3303cb42818906c4a10cea8620415920cbc32809906c460d0ae8602415910c3b2a190806a4310eca8642010b08b2c3a190806bb2130ca864201acc0a3acb0811866aa130ea86420190a24c32a190084ca8330ca864201308a4c322990083a222e92ac240619a5844aba189006414512ac8604213250c4ab2189004c125128ca60420e848cc32a19080688e0b2f084620128324ac3a109804a0c530ec8642011830bc4a291880368a92d0a842601742943b2a19080360a2d2b0846201741a43a4a9098036864f0ac862400d818e05422506401e3a5) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe2aa8cca604c6a648408c46220acf084620bcea432c3a19082f39499058108b028a1303101e048) h2k4Z)
 (h2k4U 0xa06c88e6cc8a446a822ac24246010e8ca60249798243a32988125e6048f0b206429774843a3298092395090e8ca62048e5413c23299081de428f08ca6240779093c2b218901e4a88f0ac86420792a13c32a189024ea48f0ca8642093a9143ab2189025b9890eac8642096e6143b2a18901ac9290eca864206b24949110b028c1503801e1e7) (h2k4N h2k4Z
 (h2k4U 0xb2b009aa9a29b220111089833c2a09183e2b030eca86420f881c64160422a4148490c22a01e049) h2k4Z))
 (h2k4U 0xace0c64ca7044ea086ea286428210ace824605fd8143aa3190817ec252cea862045f8a0cb2ba098117da432c8ea60245f468344aa118817c9892b08c06425f0582ca33899017b924eb08c62045ec28a2b439900979870ca90e24065dc18d0324448c42283101e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2a0e4a088c64aca426864210ce8a6204e4e88c33aa1810b92960f0ca86042e3248c3b2a1900b928e0ed0a86402e3228abc321188383068b0ec84260e0c19509214430c304a22506401e0e9) h2k4Z)
 (h2k4U 0xc04a6c08ae86ce702886a24421128ae4620bdf30343aa09812cb482cb0e82460be2c84c32a1180ac722312ac84062bca3843caa19082dc8b10ec8a4026ace28b4ac209902dc0698251109284941885081e108) (h2k4N h2k4Z
 (h2k4U 0x80c0ca6c8482a8646422128cae6240ffc893a4ab1009bfe0a380d0524428a2250509303101e04a) h2k4Z)))
 (h2k4U 0xeac6ca82c8a6484aac682e46420020ecb08640246310bb42a118810ca88ed0a826403c0a0c32a389900e52290aec8246037e89432a381890d1222cf0a864204326433c2a18900f0182d0a8e62403944c2c3b210980df924d0a8e602434448ab3c218900c7870caf08264031e1a3b242990089986384509283403101e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe0c0a86ce20c486aa66a82442130ea86420dd5183aa43189030a442e8ad06420c2908b22bc190837538130ca86420c28c0cb422989030a282f128a6420c4060cc22b1188373928f0a926420b7048ca43290983738c4eb1286240b7030b2a4c19083100638450522248891502c01e188) h2k4Z)
 (h2k4U 0xea04c2cc08686c6ac8284a62410ec8a4620a498143aa31188291c230eca84620a309143b2a190828e95124448c0a888c1243801e088) (h2k4N h2k4Z
 (h2k4U 0xc4268082a4c6a8a82466420af0c86240fa108bc2b210983f2944eb0c82604fc828f013029090a24621301a01e069) h2k4Z))
 (h2k4U 0x3aa02131ab1b8a1bb2aa3118890032c3a1908214f01308ac402685142342bc8099210b20f0ac862045b2c13c2b2189019f3030eac842608229143a32989016b2250e8ac420666a88bc32a18811a3982f0c8a46207144a3c2329890190124f08ac62045b848c8510c30a21503801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xac82a8c6a64ca846426820112ac86420f09413c22b19083c1c250ea8c6420f0108c9112302a1230541283801e069) h2k4Z)
 (h2k4U 0x290ab191b200ab2922201890982bc321098319310b0ec82640bda6443ab219083339830eca86420cd82c43b2a1908337071a054108a42891283101e0a8) (h2k4N h2k4Z
 (h2k4U 0xcaa8ccc2a4648622486012eca8642103488c3b2a190841092940c8512430c1288941903801e04a) h2k4Z))))
 (h2k4U 0x2032820211bb0b39a9b2bbaa1891084ba4299080c74a108eac426031721323ac18900c73412e8ca4620316c2422b399008b91c12a8ec60422e46843b2a19080a39892ce8a624028e6143b2a188109e1830ce8a24603005843ab218900a89452cae8620423a50cbaa319080b51292ca8e60242b048cbb2a09900c00e10aec862402d43142b3a18810ac0c32ae8c64202a22a42b23980908e8a30a8ec64202f61c42a3b18810bb06380d11122908901e2a6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x29b0203b1aab1b3a90a09118a03a2b4918836ae210eac80264abd094bab20811aaf2230eca80264d8a614bb2a0811b629830eca80462b3a494bb2a1009ace9234249110b10a22443801e0e8) h2k4Z)
 (h2k4U 0x38318c22922aa1ab9331a18910802a34b8189273e4112ca862409458222b3c8099273d2130c8a64209454143a328990272c910e8ca264085520c3aa310981d1c490ea8c46207e11143aa309181c0c42f0ac842607e10a3c2b211881d1c24f0ac8264070308c3ab2190826ea48f0a8c62409ba49302a1230621503801e1c7) (h2k4N h2k4Z
 (h2k4U 0x28ca66ca4a86ca264080422130ca82640f3a513b42289813ce8a30ce8a4620e861a4a2b390983958650a8ec4206e5618e0940cc10c320a12506201e0a9) h2k4Z))
 (h2k4U 0xc2c08e0a668ca4a2ce6a648422130ae8462078d28433a289811a6422cb08e460278cd04bb2a09901a62450cea86240782584c2b209811aa14330c8a260465248cbb2298811e08e0ed0a82640652313ac2309901aa0a50eca846205e41a42a33909816486528aec420659218e0941450a0a306201e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa6cac60c08a86c428448622130ae86420ea12832c2398903a8340b2d086420e1850bb4a418903860a2b0d286024e9e18e0342450a1230641243201e0a9) h2k4Z)
 (h2k4U 0x4aae86ae0c886cac6682422410f2a86240c5d18342ba18812c4c42f0ac86402ad908abb4a1810b1c2a130c8a6240c288934aba189031b9450eca86420c122a3cc2a1900acc0a2d2b086420a381934ac21900ad98638450921302921303401e148) (h2k4N h2k4Z
 (h2k4U 0x2922b1a3291b20091809083c32a009940b8a2ceb0864210021c3cac209904060698252124444c42c0891885081e06a) h2k4Z)))
 (h2k4U 0x310a2baa32a1921ab02b90a198090832bc20109932430caf08264043f08c33aa188114aa828eb2c064252c5843b2a09901089490eca824604d0513c2b210818ee942f0ca8240650a48c33aa18901330d0eb0c826404023242bb210098f20c30cae864204ca1c432ba188111006390580c42282901e1a6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa2c86a6c4c6a0e82a840826240acf082640df908bc32a1810b5a144f0ca86204dc250bb42a1900b700c8ed0a86240d7a31433aa188137c86390580c4282891282c01e0c8) h2k4Z)
 (h2k4U 0x3022820219aa3232b19908910843b2a18812bf5030cea86024afb20cb2ba10982be2450ca8e2640af64a44b2a00992bd0e10ad284062af230b2c2398902b90b18444909288889845401e0e8) (h2k4N h2k4Z
 (h2k4U 0x12bb192b2281322a188089904c23299083ed064f2ca82604fe218e4148482e0230520d02a01e049) h2k4Z))
 (h2k4U 0x2821339ab1c3a0931aa29190a080423b29908245700f2ca8642091380cbab21908173d02cb0f26402910c843b2a1900a413050eca8642075cc0c3aa31188243a230eca826408246143b2a190098a1830eac862408245143ab2118098a1430eca8642071e4c43ab211881c79290eca864025b848c9112424a22503801e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc0aa8c8a6ca6c428464622010eca86420f4d4143b2a19083c0130f0c8a6420f324948314428c0a90911883801e069) h2k4Z)
 (h2k4U 0x320a1b3a081b232992101a89082bc321890344a430eac84620b4c643ab420990319182ed0a86420d1e293b2c21908343865a054108b048c1283201e0a8) (h2k4N h2k4Z
 (h2k4U 0x22ab311a18912a0898048910c30c0a9091228611503801e00b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRRRL : E19B.Tree :=
  h2k4N h2k4TRRRLL (h2k4U 0xe0a30864906ac64cae8c2e8eca68624201092ac42060b1a0422cb108182c64112ca8264007b8444b2a189001ee0912ca8642007b81244ab108182c58090b2c42060b1504c32a099001ed1130ca8624007b424c32a190801ed050ec8a64200712443b22918801c4890ec8a42600712143a32990801c4510e8ca46200711243a32909801c444f08ca264006ea43c232989001ba88f08ca642006ea13c322899001ba50f0c8a624006e923c322990801ba44f0ca826400928c3c32a1890024a28f0ca864200928943a32899001b9910e8ca624006e6243a32990801b9850ec8a264006e5443b22989001b9490ec8a642006e5143b2a09900249310eca862400924a43b2a190802492508b023801e444) h2k4TRRRLR

set_option maxRecDepth 100000 in
private def h2k4TRRRRL : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8a0a8c84462428662a10eca8642105c4a49112422c0a8891230611503801e02b) h2k4Z)
 (h2k4U 0xc68e048a0662ece8aa84642210eca86420d3780c33a2899029c4232eca82640a7090c33a2989034b1610ec8a6420d2c3843b2291882868690ce8a4260a1a1943b2a19082828634148914308a12306081e108) h2k4Z)
 (h2k4U 0xea20c466ac808a8ce6eca8422640e92d02406951a04234b8981253e40f28ac60248dd823ca2b1881253604912ae04269216044a2b1809246d10f0c8a624067b2443b229188183c890ec8a42608132143a329890233450f08ca26408711243b2a11882002890eac84620854a13c2b21188225a48f0ac864207c064422c0a30511283801e1e7) (h2k4N h2k4Z
 (h2k4U 0x8ac4cae6a68c282628464012ec8a6420f6b4143a2b18903da4250ea8c6420eef08c3b2a19083d89850eac86420f545248914302a42448a1303801e0a9) h2k4Z))
 (h2k4U 0x6a8c2c4a886e4aac26e8c8640420210ec8a642049b8243b2299080e56050ec8a640239580bb24a99080dfc44ec92a640237f10c232c99080dfa2508cb2640237e88b4c229908126988d308a64203946134c2299008e518290f2a642037e51243ca99008df942cf0b2642037e2933c2c99008df8a348490c42c01a01e1c6) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x283209329b0aa1a91a18890043a2b1018b88d090eca86420e206249110b02a1228541243801e049) h2k4Z)
 (h2k4U 0x4aa060886acac6ec88624242130ea86042b471843ab211882bf42330ea82604b5ca0c4a3290982d692512ac80264b50382b3c218902c30d130ea84026b2628b4ac211882b886982511212448c1885081e108) (h2k4N h2k4Z
 (h2k4U 0x8ac6c4a62c824a864620124442c0a448a188541243801e00a) h2k4Z)))
 (h2k4U 0xa080e68a80ae2ca646c9028e2644210f2a860243b318342ba11880ec448cf0a8642036f0a2c24b01908ebaa0d2ea826403ac9842bb218810eaa432cea864202f28c433a290098b22230a92c26043a868343aa10980e99852cea864023a05834baa10980e6144f0ac8420639c50b4ba29890095124f2c8a62042b248b3c2a19080a88a8ed08a60422a4292b3c211808a6068acf08624026c192b3c2188108d0638151120b083401e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2819233aa1b30a3ab18891a100234c28901b6fd808f12c0624dbd504baa31098313d090ea8c6240ccb2443aa309902ad488f0a8c2460cad20c3a2b0918317c48f08ac2460d2310c3b2a19083421890eac86420d385243ab2190836e94509302a12508a1303801e168) h2k4Z)
 (h2k4U 0x12ba0c1a032a2b2a18b398189108342ba01909f6430cb0e860247d90a43b2a18811f64250cea826407d908c32ba08192522250ace8024694888ac3b21890252130d0ea84062948492bc3209812520a8cf0a8042694828bb2c21908252070ead0846029481a64160308a41423101e187) (h2k4N h2k4Z
 (h2k4U 0xea08c062ce2aca46248428612ec8a6024ef6a0cbab218903b2242f0ac86240fb85460940c91113048c1883801e069) h2k4Z))
 (h2k4U 0xae40c6e4882c6a8a6eac46282400ad08e64207c5c04ba3298091f0508caf3042067b8d0342bc80919e2b210eca862046c8c143b229890160b030eca8642079c9443b2a10819e32430ec8a42607488943b2290819bf222f0ca84620756523c32a10819be142f0c8a460269c4a3c32290981a3924f0c8a420662848c8311430a21903801e1e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8a0a846ca08cca6824426212ca8e6402ebe703c32a00993a39850eac82064ed0382c3a309813ac8a8ac8f06204eca1c51120c4909308a42444881e0a9) h2k4Z)
 (h2k4U 0xa0648c8a8c6c4a682a2c264400a8d120462c9f884bab21900b276050eca86402c9b4143ab219083264250eca86420c9708c3b2a1908298224f0ca86420c94613c2b2190832494522450c0a90921303801e108) (h2k4N h2k4Z
 (h2k4U 0xca8a4a48c486806a6042210c8ea462103c524a32b990840f0b18152122450c42c08a1841881e04a) h2k4Z))))
 (h2k4U 0x3b212a3b0329a12a3b083b299a1189082b43a0099080430acf0824061ef092b3c2091807bc230cae8426020e91432ba1081883a428f0ca02642146843b2a11880811890eca846201f26143b2a118087c9830eac824602104943ab20901884122cb12846202123843b2a19080680d10eca846201b83243b2a19080540c50eca8640215030c3b2a19080770b10eca864201d42943b2a19008750a30eac864201fe1c43ab2190807b0650eac864021ec18e81503108a01e2c5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0a28c86eac6cace4864824200d0af24602d7cc843ab2190835db052eca86240d60a14bb2a1809354a832eac84260a488943ab218902c6a22f0ac86240c304c3c32a18902f09258250324444941883801e108) h2k4Z)
 (h2k4U 0x322a31b22b92289b391898909003a32c909826a6210eca864209a780c3b2290819ed4230eac826409a49243ab21018a23a432eca826407aa8a4bb2a08191e8a230eca8420694c60c3b2a1188234148f0ac8420687250c3b2a11882609290eca862046f648d1122444c12903801e187) (h2k4N h2k4Z
 (h2k4U 0xe0866ca8248aca62486a42012eca86420f9a8943b2a1900bcf1830eac86402f3e50e034148914290921303801e069) h2k4Z))
 (h2k4U 0x2ba01a322b399328239aa0991088432a399081aec310d2a826406c6a142cb209811872832ace826406c4914b23a91881b09a0d12a8640263c60cb42298109b0160d2b0846206b0523cb22918097b922ed28a26405ec293a4ab11809780a2ec90a64206be1950522442c42283401e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc6ac420a8ac4c680246846210eca86420e5c2964160422c1290540c21a01e029) h2k4Z)
 (h2k4U 0x28218132138a931b9a190a0b283acb21180aff700acf122460bf6c843b2a0981297b050eca82640be8c0c3b2289902f7a24f0ca82460ba25143ab209812ef142f0c8a4602b744a3c32a091829f9252144908a88941903801e128) (h2k4N h2k4Z
 (h2k4U 0xea040ac6ca8c46828622410eca864210143844ab21900c038c8f0c8a624100e294ba2b180940386380d0514428c2290911824c01e08a) h2k4Z)))
 (h2k4U 0xa4c86eeca48e6cc2a2a8486226400a912c64024d5904ba328819134e112e8ca02644d38222cc31900935580f2c8a20644d3443cb228099134d090ec8a42602dd2443b2289180b7488f0a8c426046d20bc23290980b7450f08ca24602dd1243a2b109811b4430eac864204429443ab21188110a48f0ac846204c28c3c2b21908130a28f0ca86420442643c32a11881109890eca846204c24c43b2a190813092909302a11443801e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x848e8a66a4c8c6aac4640202210c8ea4260de8914b23a9900b20a42d0e8a2460de86134ba29180b20982cb08e4620ddc2a32c239900af80a2ac90e6420ddc1c2b2439180af80638251130424c82905201e108) h2k4Z)
 (h2k4U 0x2a23ab289ba8313408919920843aca19082a2ca0ed0a84602a4520bc3228990287c22cf2a86024a88984c2b21188289228cf2a80624a7628c3aca0109aa18638150914302a41243201e0e8) (h2k4N h2k4Z
 (h2k4U 0x2a93a3191b138a199208b28043b2288193eea24f0c8a0264fba496094448311302a41883801e049) h2k4Z))
 (h2k4U 0xa81aa2831ab992343b2211890843aca1180a20ca10aec8624087f2142bb21188171c24cf2a84620882984ab3a188121fa432ace846025c688cab42018921d9a0eb0c80642876583cb2a19081c61310eca8462071a4a4ac3211881aa8a4eb2c846025f828c2b4a118817e064ead0846026aa18e0940c50c12903201e1c7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc8a448aa46a6c680284620210ace82640f30912c23b1180bc6128ed0a82640f1c296214149112310a21c01881e069) h2k4Z)
 (h2k4U 0xa8c048cea6c2a8ae6864226400e90ca6420cf5c04c2b21810b3c508b0cf20246ce8c843b2a188130bb050eca86240a62c0c3b2a18903282252ec8a6204c7888c3b2a190832a148f0ca86024c7a50c3b2a19082dd1290eca86042b764943b2298092bb92320c450c288941903801e188) (h2k4N h2k4Z
 (h2k4U 0x8acacac604880268644a21c04c108a8291228611424c01e00a) h2k4Z)))))
 (h2k4U 0x3aa21b3a83142b93b2282a1a18c118884c3aa190085c4610ec8a420616f08b2a4399080593808b12c4062144c843b2a118084db0890b2c0462144a8433aa190084da910ea8c64020ec8c42ba3118083b228eca92640216a703b2c219080581a10eca8206413c6143b2a10818561832aec8420614e583b2c2098104c948ecb0802641225143a3289810409290e8ca02640f44943a2b10098429232eac8240614e383ab42188104c8d0ead08206412231423b298810408b108eca20640f429423ab01098428a2e8b0c62040e81c3aa43098103a068ea90c20640ce19605444889081e385) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc046aaa824268826012444908b02a22448c184541283801e00c) h2k4Z)
 (h2k4U 0x2e84ca8a6624eca86464a08c038150924310a21841881e008) h2k4Z)
 (h2k4U 0xe60ac4808c6aca2ac628e48262410eca846208f2a243b2a09811ed2830eac864208f29443ab218811ed2430ea8c64207888c43a2b11881e22290ea8c64025d688bc32a118824f988f0ac8642093e543c2a319081e1930f08ac46207864a50324449093043801e167) (h2k4N h2k4Z
 (h2k4U 0xc08a66aa8c682ca422846400e90b20246f818843b2a18903d6424f0c8a6420ee708c3b2a19083d8a28f0ac86420f7e5248914302a4244611303801e0a9) h2k4Z))
 (h2k4U 0xe8a0ca8840ca62c6e82c664224a10ea8c64205d708c3b228990174a890e8ca62405d2943c32a118816d188f0ac864205b4543c2a31908161130f08ac46205844a50524448c0a243801e0e7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xac608c042ca84a8842642a612eac84026e3650d0921450c1248889903801e029) h2k4Z)
 (h2k4U 0xca0866a084cc48c62c242846a08d0b22064bcf4843ab211882f35050e8ca4260a5f0943b2a19082f19850eca86240bbe4c43b2a190829692524442c0a448a1483801e0c8) (h2k4N h2k4Z
 (h2k4U 0x68aa62046a4802484a86219058108b04a4150308a41a01e00a) h2k4Z)))
 (h2k4U 0x120ea4d0e848ea6cc28ca6286624200f0ca8640245d8143b2a1900917504f08ac624040aa23c23291880bfa84f0a8c264040a943c32299080bfa44f0ca826402e08c3c2b218900b8228f0ca8642025a8943a2b18901029890e8ca46202fe6143aa309901029510ec8a64202fe5143b2a09900b81310eac862402e04a43b2a19080969252444908b023801e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x21bb0a1bb312032a1a902989082b43a0811b2cc28aed082460d1308c3b2a1810b649450eac86024d8050bb42a1180b700a90ace84602d8c1a42b3a1009b5b06390580c2282891303401e0e8) h2k4Z)
 (h2k4U 0x329ba930aa321a30b109a09003caa3109828be090eca86420a2ca23c32a19082872510eca86420a169243b2a189028a95124442c0a24611283801e0a8) (h2k4N h2k4Z
 (h2k4U 0x83128231aa2c33aa1919088433aa18903f016112ca80642ece4a4bb2a09903f00e0ed2a86042ece2c43b2a10983c78650eca84206f2418e034148914310a12486081e0c9) h2k4Z))
 (h2k4U 0x24139b12328ba0a1a9b209a8900243cb18092105412ec8a2460663444bb2290981cd5090ec8a264073b2243aa3091819ec830e8ca62406a71443a2b10981a9442f0ca8642080c5443ab211881a31310eac864207464a424c0a90921843801e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x28222b81a92b3a3121899088433a28091bbf2230cea82604ef05834aba08193b31450eca80246ef43833caa01893ad0a8b0ce86024e941c5092444309310a12486081e0c9) h2k4Z)
 (h2k4U 0xa0c08ec864a24682c6824264a10eca86420c0c6143ab211883031450eca86420c984c43ab211883261292444909302a22503801e088) (h2k4N h2k4Z
 (h2k4U 0x28bb02829a31a18911a1082b3ca1908410320f0ca86420ffac0ca3ab1900bff222b0e8c6420ff848b243a89904110a58150920c30a2250641441a01e0aa) h2k4Z))))
 (h2k4U 0x6c0a404ac8ea0864c8acee2c28246108cf226042e9883c32290980b9e08f0c8a42602e54243b2a19080b8c290eac864202e108c3b2a10980b7a890eca842602dca143ab218900b1a510eac842602ac923c2b218900a8230f0ac842602388a3c32a10980b6988f0ac842602d8543c2b210980b594924444c09243801e1c6) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2a11b3ab991a31320918a2880323ac8189367e20f0ca86420d9d8443b22990829ac310eca86240d8a9443b2a18902f32310ec8a0264d2c893c32a1018b4a9254248311302a21903801e0e8) h2k4Z)
 (h2k4U 0x339a1020a3b2b1a0132a1a89910843b2a0190a784310eca8264084908c3b2a118826d2890eca86420946a0bc2b2109826d144f0ac8624094650c33aa18812578a2d0ae8602495e18f0130250891904a01e107) (h2k4N h2k4Z
 (h2k4U 0xc62ca868a402acc408262840af0c84260f88c42c3b209903d19910eac86420fa860e815042290a244a0c41c01e069) h2k4Z))
 (h2k4U 0x21ab2a313b298a1a10b290899003a2c480991e0620f0c8a642077f813c32299081df504f0c8a624077b093c2a319081de4230eca8642071c9243ab219081b9a450eca864206ae8a43b2a190815fa24f0ca86420770613c2b219081d8948f0ac864207585148914302a41303801e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x86ccaca8a86a4682040264210ce8a4620e8782343ca89183a01448f0b22406e8028d0330430c8284941881a01e069) h2k4Z)
 (h2k4U 0xc86ac8a0862ccac26624244810eac86240c469143b229188315a28f0ca82640c46613c23299083159312245109302a41483801e088) (h2k4N h2k4Z
 (h2k4U 0x32299aa19329090a1a8803a2c48091c0c620f0ca84620fed0a3c32a10983fbc2524442c0a8492188511303801e06a) h2k4Z)))
 (h2k4U 0xae86cea2ace488ce4046ca86026420acf0824064f9092b3c2091813e4230cae862404fe91432ba188113fa42d0ea8642051662433aa19081431850cea8640250c60c3b2a19081451250eca8640251448bac3211881280c90cea864203e431433aa19008f90c30cea864204ca19433aa1900932863a0540c42282c01e1c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2b98b2b130a21818a2a101a90843b2a1900b804850eca86420d4d20cc2329900b7f86390520e0224510c82c01e068) h2k4Z)
 (h2k4U 0xc2a0c8a6c0866cac2648244210eca80426acb40c33a28109ab24830b2c82064ac65844aba00992b114308cae6240ac22c422cb09902b00698245109310889883101e0c8) (h2k4N h2k4Z
 (h2k4U 0x229b1a2a13a1b2900991080842b3a19083f82450cae86420f9090ac33a19083f6928f2a8c6402f1248ab43a19083f70a4af08c6420f7c28e214149112310a21c01c01e0c9) h2k4Z))
 (h2k4U 0xa2ac68084caaee6c8f066842420e8cb242608f18843b2a190823be030ec8a24065d708c3b2a1018a3b2430ec8a26408ea8a43b2281099e82230eca846208e26243b2a1081a371830eca8620487650c3b2a1188206128f0c8a420661848d1121448c12903801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xbb1822b232a3129018990a03c32a19083d0a510eca86420f482968150422c11884c0c21a01e049) h2k4Z)
 (h2k4U 0xe8a4c646ac6acc48a28226400e92d00246d0fa03ca2b0918343610f0a8c2640c1d2243aa309182c0c82f08ca6240c5f1443a2b09182d14430eac86420d0aa13c2b219083422310930292190511283801e108) (h2k4N h2k4Z
 (h2k4U 0xc88c2a646a866a80042421308ca4261050513c2ca189040e943290ac46210502a3ac24990840e8a38450921460e0248891303401e08a) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRRRRR : E19B.Tree :=
 (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x4ac886aa668020246240eb28c64210601a605424c10c320a2250641422901e02b) h2k4Z)
 (h2k4U 0x228aa0b1a32183121a819128884b2ba1180b532610eac86420c8e9443ab219083412490eac84620d2e8c3c2b219083518a50eca84620bdc1c43b2a190832d065a054108b04641283081e0e8) h2k4Z)
 (h2k4U 0x28ace80a8cae84846ae4c0642620acf0820467e30a2c33a1180a13c24ed0a8462083d08bc32a0118a48124c90ea642096038432ba18092520d10cae826048b03243b2a098124c8a90cea8204695c28c32ba09812240690cae820648f61964160308a12305081e167) (h2k4N h2k4Z
 (h2k4U 0x2822b2023b129b290a19908843aa319083bf2232ca8e6402f707034baa10983d79850e8ca6240f6a382bc3218093a50c2af08c6204eb228ab23c19083ac068ae8d06024e2418d032245109308a42444c01e109) h2k4Z))
 (h2k4U 0x2aa6ec0ae48c460ec86a68424210ea8c642058f0a3b4aa1881161a82ecb286240586914b23a990815f9a0d2ea8620455a60cb3a2990095f960d2ae8624055a51342ba1810954924d0ea8602455248b3c2a19009598a88f2ca620457228b3ac219081598688ed2a62405721951121442c22303401e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x30323b20292b18a2a09990903cab2180938c942f0ac86240e343843ab21900b828c2cea904620e0c2a342a398093810a2ec8b06204e2e18e034245109290921844c01e0c9) h2k4Z)
 (h2k4U 0x3a832b0229a2319a9218891083c32a0811ae1c82f0c8a2640afb08b3ca298092e3a612cae84620b8c923cb2299082df1312cb086024b8a30cba429009ab50638150914302a41442a01e0e8) (h2k4N h2k4Z
 (h2k4U 0x28231321aa1a9189a0a9003c2b219083fc94920c510a302a4244611303801e02a) h2k4Z)))
 (h2k4U 0xa8231c3193b83111aa243a9218884c3b2019090d4610eca846203690a22c4b10980ffb20f2ca862043e6c0a42cb10818ffaa0ed2a862403e6a14b3a2901888ea252ec8a402623a88bb4aa10980f6160b2ec842063d250bcb2a11880d3128d2e8a402629048bcb2a10818f60e0af2c842603d2313b4aa11808d30a8cf28a4062290293b2c2190808f070ecb084260232193ab42108188c8638450520a486401e266) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xe0e2e0a8ca6ac6448284266420d2ea86204dca9843ab2190830ea450ea8c6240d20893a34a899036e9a0d0e8a6204dac60bcb22988130e922f0ca86420da63833c2a189031b8c4ed0a86204c7630b3c2298902c40a4ed08a6204be428c3a329900b05868f08ca6240a521943a3298812df06380d0522430c22905401e1c8) h2k4Z)
 (h2k4U 0x6e2caeca688506a0ac88e402642130ca842069c1144c3229081a4e44930c8a40269391143b2a180927a2890eca862049e8a14bb2a118827d0692eca842609f41962160340488c22c01e0e7) (h2k4N h2k4Z
 (h2k4U 0xce8a6c846ca284a8064402210eca86240eec50cb3a298903bb0a30ce8a6420f1a1c42b3a10983e50650eca86420e5818e054849112310b02286101e0a9) h2k4Z))
 (h2k4U 0xc8ea40a8664c2e84c86ac6242a00e92ca6420809c03ca32990820060290af22406805484c32298811fe5050ec8a40267ff08b3acc00991f8b40f0ac8602460ec24bb2a190098a2492eca862046fc90bcb2a118819214912ca840627d6513cb2298109c2930f2c8a462060c4a48914290891823801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa6c08c8ea4a86a6842624201290ca4620eedc043b2a1908397b030eca82064ed650c3aa318903a81312ea8c2640e7a4a48914422a4248891843801e0a9) h2k4Z)
 (h2k4U 0x382a1ab329a1a28b1389a0910043b2a1900b2f6050eca86402cbb4143ab21908299a450ea8c4620c968a43aa319082a6224f0ca84620c08613c23291882cf925224430c302a41483801e0e8) (h2k4N h2k4Z
 (h2k4U 0x330282330a91a10a9198a04bb2a19083ffa238150322450a4248611303801e02a) h2k4Z))))
 (h2k4U 0xeca30cae68a8c4e6086ce48a6a44022130ca8640222ac833c2a1081889b10cf0a82406226c243b2a1900886304cf0a8420621ac0ba2c3081908b260ead086204168943ab42098105a248f0ca864021c2913c2b21180854a30f0ac864021528a3c2b2190086ea228f0ac206422c682bc32188105a190af0c826041686243ab219008709850eca846021524c43b2a19008549290eca864021ba48bc2b2118087b8b0f0ac864021ee2a43b2a118087b8710eca864021ee1a681504243081e2e5) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc82ea04a8ac68ac86e46622400cb3086420d85c02a43c990835be208b0f24602d83484c32a098135d504f0ac84602c7b0a3c2b218902ef424caf126420d82c83c2b2189035d30330ca86420c7a8c4c32a09812ef22312ac82460be2493cb2a1081af892320c50a2244641483801e188) h2k4Z)
 (h2k4U 0x2a31399ab0820abb1a3a89209903a4b4009926ce8108f2a64029bf9044a2b0118a26e10f28ac02648e382244ab8091a72581128ac02649c7443c32298901974910ec8a462065f2243b22909824ec850e8ca64208d7143c2329188236448f0ac82460800a443b2a09902642890eac82460896943c2b20990240a48f0ca824607c064422c0a24511283801e207) (h2k4N h2k4Z
 (h2k4U 0xc8aa68cc4a8c2a2864462010ec8a4620f9a8a3c32a1180bd1182f08ca4602ed048e03224450c304a41483801e069) h2k4Z))
 (h2k4U 0x338228298a8099a2b3a3109a110842ba309181c46050ae8c246070f80bac2489181c3540b08ec624055540abb420990155442d0b28246070ca84a43398901552832ce90264055488a4b4299081a8942d0a9246205fe48b24c2990817f8c2ed2b064206a228c890c308941841901e187) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x282281b1310ab0aa0990992043ab21900b99a290eac86240e4a5443ab219083931490eac86420e604a505224430c302a42443801e089) h2k4Z)
 (h2k4U 0xee6a086cc08aa486c28a4624212eca86402c3ac0c33aa1900b091610eac86420b1251342ba18812f99430e8ac6420ae84943a2b1900a8f1230eca86204c303842b3a190830a8c508eac6420c182a3ac2318902db8a4e8b0c6240a06193a2c318812c00638150920c50922306401e188) (h2k4N h2k4Z
 (h2k4U 0x2b11b2a2a990a19090a0044a329810bfc608f08ac64210290a43b2a1890406a8924442c0a5089184521303801e06a) h2k4Z)))
 (h2k4U 0xe868ca4eca8e6ea84c2642a426200a8ed246024ff8843b2a190813f6050ea8c426045d0943b2a10980f82850eca8420649ca0c3ab2190812a2510eac842603a29143ab210818f72430e8ca64203de8c43a3290980c12250e8ca420630288bc32a109813a984f0ac864204a4543c2b21098109144f08ca642047a4c3c23290980c012540c91123083801e206) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x231aa0b2a19aa1393081909080432ba109837da450aec84602d8490bc32a189037a124d0e8a6420c8248bb42a19083788b0cf0a84602bfc28c33aa11883770690cea84620bba19433aa11882e70638850921450c42887001e128) h2k4Z)
 (h2k4U 0x80c2aaca6c88284a48464622012eac86024ab181242bc8109aabd212eac86042a434243b2299082a84290ec8a6240a99093c32a189029d12924442c0a888c1443801e0c8) (h2k4N h2k4Z
 (h2k4U 0x132aa09b232031281a1108983ab4211883ecb110ace82460e64943b2c210983e82490eac86420fa490e8150422891824a0c42c01e089) h2k4Z))
 (h2k4U 0x8ce06ac4eb08268aa62c8624240108eca64208b9c04c2b218091e9d08ad0f242068b6c843b2a18811ebb050eca8624075ac0c3aa31081a2d2230eca8624078c6143b2a18811bf1830eac8460269c5243ab218902089450e8ca64027044c43aa311881c51290e8ac42065ac48c9110c24a22503801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x322811aab8a2b219908a118032cc218903cef00ecb122046f38c843b2a19083913032eca80624e7e88bcab2189039e930f0ca82406e5448c9110c28a1250621443801e0c9) h2k4Z)
 (h2k4U 0x2820a934022b9a32bb21909908432a39081b3fa2328cae0462cd270432ba19083359a10cea82640b5c60c2bb218093389610eac82460b5a4943b2a099028d1230eca80462cf63842bb2189030e0d10aec82460b1c28c2b3a099030f0694248510c30c42889101e168) (h2k4N h2k4Z
 (h2k4U 0x28b229b01322181128a0983c32a190840c191a054108b04922304a0c21901e02a) h2k4Z)))))
 (h2k4U 0x38a2a03ab3282193a88a312b12190984c2329900876c85308ca64201d320cc3229900876c4530c8a64201d310cc32a1900876c2530ca864201d308bc2329810876a88f08ca62401d2a0bc3229810876a48f0c8a62401d290bc32a1810876a28f0ca862401d288c3a3281908769910e8ca26401d260c3b2281908769510ec8a26401d250c3b2a01908769310eca826401d248e11423043801e245) (h2k4N (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0xc4a088ac6caece428628244608ead24260d51483c2b2189031cc230eac84620d609243b2a19082ffa28f0ac86240c344c3c32a19082f11298148914302a41443801e0c8) h2k4Z)
 (h2k4U 0x2c8ca84e84a6c6280c8a66042240eb0c84620980c43ac321908260308ed0a82640816a43b42a1890205a88f0ac86420976a0c3ab2118824a1310eac864209284a43ab2118824a8b10eac8642092a2a3c32a1188262070f0ca864209881a64160422891423101e167) (h2k4N h2k4Z
 (h2k4U 0xc60ca08c6c4a46a8642422810eac82064f2a914bb2289183b5224f0ac84062ed4516094448510b02a41283801e069) h2k4Z))
 (h2k4U 0x2a2a3b2b021813221b1b89910882cc3a19081926210ace824606478142b3a09811912430ce8a260464288c32a399081901c12cae8602463e682bcb2099018f184b08ce46206344a2b43a090198e8c2ed28a240663828d0324448c42881901e147) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x8c20c4a8a68ec866a4264200e90ca6420e57c044aa310983876030ec8a6420e5488c8512430a2250609243801e069) h2k4Z)
 (h2k4U 0x321aa32821b93b3189a9108a03c2b219082fce050ec8a6420b908a43b2299082eb224f0ca84620bec623c23291882a612920c490c302a41443801e0a8) (h2k4N h2k4Z
 (h2k4U 0x32b829b2209311a1a0890032bca1908400f010eac86240feec0cc2a31900c0012320c450c29092224621503801e06a) h2k4Z)))
 (h2k4U 0x48ae6b08a804c0c86ceae64622420b128e6420483902c4ba1908120e210cea8642033f80c33aa189011ac450cea862402b710c33a2989011ac250ce8a62402b708cbb2a190811aa492eca864202b690cbb22990811aa292ec8a64202b688c2b2399081209c10ace8642048268344aa19080cf982f30a8642046a523cc2a19080ad942f308a642046a4a3cc2299080ad922d12a8624046a31344aa18900ad8c2d128a624046a29344a298900ad8a344488c12901c01e2c6) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x21b31b0ab121aa0a290091009843b2a1908378e050eca86402de380acb3a1908377144b2ce86402ddc50c34a399083770a50d28e6402ddc28bcab219083748690eca86420b821943b2a1900ae08634848914308b02306401e128) h2k4Z)
 (h2k4U 0x4ca0608c8ea628aec86a2442112ae80624a5f28433aa189029148330ac82460a5c3832cba11882950c30f28a64209fc2c3c2ca09902930698251111284941884881e0c8) (h2k4N h2k4Z
 (h2k4U 0x310aa232a9a8b21180910a1832c3a18903f10c4acf082604fc430e815025089188488b01a01e049) h2k4Z))
 (h2k4U 0xec6e6ca4a688a2402a4ec8022460e90ac604284aa843b2a19081f6290f0ca8462080ea23c32a11881e1230f0ca864208168a43ab2118820f1310eac846205ba2c43ab219081990a90eac86420736293c32a1188213870f0ca864208561964160422c11483081e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0x3032a32aa18291a209918908433a299083c0a830cae86042eb690c34aa18093c5960d0a8e4620f144a342a39810bac8a2ce8b06204e6a18e0940c51093048c1903201e0c9) h2k4Z)
 (h2k4U 0x339a8201929baa330a10a89a1023acc009933a5410eac86402ce710c3aa31908334228f2ca86402c22523cb2a1908299144f0c8a6402c9a4a3c2a3189031a125814890c302941903801e0e8) (h2k4N h2k4Z
 (h2k4U 0x322329aa9a0999020090904c32a1180c11988e8b30642103c1932a449900c0f0638450530428c8282921502c01e06a) h2k4Z))))
 (h2k4U 0x2390b1a3831aa82112318ba1a908843b2a11880d4e050eca8460235180cac2399080d3d40f0ca8640234d40bc32a09180b3c450eac8642024f10b42ba19080d3aa12d08a640234ca0cb42289180b3a252ae8c642024e88cabb218090d2960d2ea8642029850acba319080c91230ea8c602434a3843cb219080c90c30f28a642029828c2a3b118809e8690a8ec46202bc1923c34918089106322430c22506101e266) (h2k4N (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x6ce620408aac684cea24842610eca86420dad80c33a2990829b4232eca86420a6c90c33a2989036816112ca86240b1250bcb2299082c49230ec8a6420da038434aa19082c48c2ed28a6240b1228c33a299082de0690ec8a6240b781943b2a19082938634148914308a12306401e188) h2k4Z)
 (h2k4U 0x3ab123b1aba3919289b0a190a08043b2a1081a69a830eac864209b09443ab21081a3ba430e8ca64208f48c43a3290819eda22f0ca842609a6613c2b21900a6c150f0ac842608ee513c2329900a3d130f08ca42607b64960540c91123083801e147) (h2k4N h2k4Z
 (h2k4U 0x3a9aa1b10b283298120a18903c32a18903be310acf086240f48c0c3b2a19083bca50b0ec84620fa290e8150422891844a0c82c01e089) h2k4Z))
 (h2k4U 0xac48c286ea08e8a8ceb02646240e90d226047b3883cb2a00919e8e08f0c8a02467b1813c2a311881ebc290eca8642072ea143b2a19081692510eca862406109243b2a18901982450eca864206c08c43b2a18901572290eca864207a65449110b02621243801e167) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa0608ac688eca68642244210cae80246eb490b42a388193ad125308ca0264eae383b2c21180ba50c8cea906420e942c6114244508a848a1825401e0a9) h2k4Z)
 (h2k4U 0x28218323aa312a9939990908a03a4b29188320f0130ac86402b45412b3c4990831fb210eca86420c42c0cbb2a118831e2290eca86420ba2513c2b20901af8942f0ca86402c524c3c32a11882b49252444908a84941883801e128) (h2k4N h2k4Z
 (h2k4U 0x183012a2b329209a190884b3aa1900c0d160f2ac862410245143b229810c0d0e0ed28a46030242a4ab3a1081c0486340c8512430c2282942246401e0aa) h2k4Z)))
 (h2k4U 0xa0c270e484cca686b0a48c2e28640108ed2620453b884c32a19009316048cb3006245395023c34990094552130ca864204a5424c32a190090a504f08ac46203f9213c22b091812f482f0a8c42603fd123c2a311880ffc44f0a8c246042d10c3b2a0990110c310eca862403890a43b2a19080e2c250eca8642039108c3b2298901402250eac84620532523c2b21890148944f0c8a46204b04a3c322989010a924c0a88941903801e286) (h2k4N (h2k4N (h2k4N h2k4Z
 (h2k4U 0x2a0c4aca6086c8864268240cf28a6240e0720bb2a4190838142328eb06420e021a60542450a2230641422901e069) h2k4Z)
 (h2k4U 0x3a83b23921ab029132a190988843b2a0091ac7b030cea80246b20a0cabb209812c2160f0a8c4260ae8493c2a319082b21230eac82064b1a383ac3211882c40c90ae8c6240afc28c2a3b19082c00718450921442912286401e128) (h2k4N h2k4Z
 (h2k4U 0x3a89ab21010b2b20218a990844b2a19083f9320cb0e84620f86c42b3c219083e1b08cb0e86420f96c13c2b219083f52250eca84620fd44964160422a0942310a81c01e0c9) h2k4Z))
 (h2k4U 0xa6e2c88ac604aec46a8c4248620c92f00462931a03ca2b0118a32610912ec064292f603ca2b0918222510f0a8c426057b243c2a309901abc88f0a8c426067520bc2329098220450f08ac42608d910c3b2a19081a32910eca86420926a13c2b21188247a310eca864207dc64424c0a48511283801e1a7) (h2k4N (h2k4N h2k4Z
 (h2k4U 0xa864aa8c8c62ac4680404220f2c8a4206f4a48bb4aa19083ce8c4eb0c84206f3030caba319083c48710cea84602e5618e03444a112340a42246201e0a9) h2k4Z)
 (h2k4U 0x329b28200b1941bb3a89921208343a281893492610ec8a4260d20893a34a91883421a0f0ca80642b6060bc32281892c8122f0c8a4260d1c38343aa099031b8c8ed0a86024b2c30bb42298812e18a30eac86240c281c43a329009abe86380d1121428c22905101e168) (h2k4N h2k4Z
 (h2k4U 0xcc8060ca84a682a6442112c8a640305260e034248514304a42284c0c81881e02b) h2k4Z))))))

set_option maxRecDepth 100000 in
private def h2k4TRRRR : E19B.Tree :=
  h2k4N h2k4TRRRRL (h2k4U 0x6c842ea8a624ce0ca30ea86c864eca0420d2ea864200c5502bca4108182ed10af29024060bb422bca4081182ed04af29042060b140ab4a39081828450ad28e24060a1122b4a38811828444ad290620409d0c2b4a40981027428ad290206409d0944baa1908031340cf29042060bac433ca4090182eb08cf29020460bac133ca4108182c3030d28e42060a094434a389018282490d28e20460a0913b4a41881027230ed290260409c8a3b4a40819027224b128e620407e542c4a3898101f948b128e206407e51344a289900278d0d128a624009e32344a299080278c5a01a01881e384) h2k4TRRRRR

set_option maxRecDepth 100000 in
private def h2k4TRRR : E19B.Tree :=
  h2k4N h2k4TRRRL (h2k4U 0x420b013241a0bb2bab12030a9c11b99084c2a39908025cc130ae86420097283b42a1890025484ed0a8620409520bcc328099024c610cae8624007511432ba188101d4430ca8e624007509432a3988101d422cb08e6420096d032c3a1908025b2130ca86240094c14c32a1881025302912ca0264092984ab3a189001d2452ace8620407490cab23989001d2252ac8e620407488bb2a498108241c0ecb2860420906834baa118802398912ca862400846144b2a1881021183092ca026407a5844ab211880199490eca8642004c5143b2a190081314312a8c46200664a43b2299080131250ec8a640204c48bca32809901e8e0eb2c84620066324b3aa19080130c52cea8640204c30baca311880198a92ce8a642004c294b3a299008130a30eca8642006a1c43b2a19080190690eca862400481943b2a188101206382510a401e524) h2k4TRRRR

set_option maxRecDepth 100000 in
private def h2k4TRR : E19B.Tree :=
  h2k4N h2k4TRRL (h2k4U 0x190ac3a34b28243893a8a1b193a219129808433aa190800f7010eca8642003da043b2a190800ee40f2c8a6420039883b2ca019080ce10ecb286042033823b2ca190080ce04ecb28642002d80b4baa190800dd40ec90a6204035443b242898100d508ec90a2064035413b242908180bd02cf2a86420037303a342988100d490e8d0a2604035223a342881900d484e8d0a420602f20cb2ba0190807c512cae8604201f124b2ba1900807c44ea90c62040270c3aa430981009c28ea90c20640270944baa190800db412c90a6204034c44b242898100d3092c90a2064034c14b242908180bb030f2a86420036b04a342988100d29128d0a2604034a24a342881900d28528d0a420602ea0c32ba0190807a510cae8604201e92432ba1900807a452a90c62040268c4aa430981009a292a90c2064026893b24a9881008950ec92a2604022523b24a8819008944e8d2a6204022343a34a89810088c8e8d2a2064022311a01881e5c3) h2k4TRRR

set_option maxRecDepth 100000 in
private def h2k4TR : E19B.Tree :=
  h2k4N h2k4TRL (h2k4U 0x8a642d30e0ca502e70ec8642248a682cea6800cb3086420013c0324c29908004680c912a6420011903242c9908004620930ec064200f8424c3b1810803e08930ec640200f8124c3b1908003e028d30a6420011602344a99080045408d0b26420011484a43b0190803d11290ec604200f424a43b1900803d05290ec642000f40cc23b0190803491308ec604200d224c23b1900803485308ec642000d20cc3a3019080345130e8c604200d124c3a3190080344530e8c642000d10cc3b2019080343130ec8604200d0a4c3b2190080342530ec8642000d08bb4c29908004380ed12a6420010d03b42c9908004320a90ec064200ec42a43b1810803b08a90ec640200ec12a43b1908003b02b08ec064200ca42c23b1810803288b08ec640200ca12c23b1908003282b0e8c064200c942c3a31810803248b0e8c640200c912c3a31908003242b0ec8064200c8c2c3b21810803228b0ec8640200c892c3b219080032230a8ec064200c6442a3b18108031890a8ec640200c6142a3b19080031830ae8c064200c5442ba318108031490ae8c640200c5142ba319080031430aec8064200c4c42bb218108031290aec8640200c4942bb219080031223801e742) h2k4TRR

set_option maxRecDepth 100000 in
private def h2k4T : E19B.Tree :=
  h2k4N h2k4TL (h2k4U 0xb9c1232a313ac09843491ba298c100abb219082a4c39908001700b290e6420005a02cc239908001640b30e864200058824c3b0190800e10930ec60420038224c3b1900800e04930ec642000380caa4399080015812b08e6420005504ac3a1908001521290ec0642003444a43b1810800d09290ec6402003414a43b1908000d0330a8e6420005304c2ba19080014a1308ec0642003244c23b1810800c89308ec6402003214c23b1908000c8330ea86420005184c3a30190800c5130e8c6042003124c3a31900800c4530e8c642000310cc3b20190800c3130ec860420030a4c3b21900800c2530ec8642000308b2a439908001380cb08e6420004d032c3a1908001320a90ec0642002c42a43b1810800b08a90ec6402002c12a43b1908000b02d0a8e6420004b0342ba19080012a0b08ec0642002a42c23b1810800a88b08ec6402002a12c23b1908000a82d0ea86420004982c3a30190800a50b0e8c6042002922c3a31900800a44b0e8c642000290ac3b20190800a30b0ec860420028a2c3b21900800a24b0ec8642000288c32a399080011c10cae864200046842a3b01908009910a8ec60420026242a3b19008009850a8ec642000260c33aa19080011610ae8c06420025442ba318108009490ae8c64020025142ba319080009430aec806420024c42bb218108009290aec864020024942bb219080009230eca864200043843aa301908008d10ea8c60420023243aa319008008c50ea8c642000230c3ab201908008b10eac860420022a43ab219008008a50eac8642000228c3b2a01908008710eca860420021a43b2a19008008650eca864200021881ea01) h2k4TR

set_option maxRecDepth 100000 in
private def h2k4start : List (ℕ × ℕ × ℕ) := [(15,0,654820258320),(23,0,654820196880),(27,0,654820189200),(29,0,654820188480),(30,0,654820188420),(39,0,654818230800),(43,0,654818223120),(45,0,654818222400),(46,0,654818222340),(51,0,654818038800),(53,0,654818038080),(54,0,654818038020),(57,0,654818022720),(58,0,654818022660),(60,0,654818021460),(71,0,654771044880),(75,0,654771037200),(77,0,654771036480),(78,0,654771036420),(83,0,654770852880),(85,0,654770852160),(86,0,654770852100),(89,0,654770836800),(90,0,654770836740),(92,0,654770835540),(99,0,654766920720),(101,0,654766920000),(102,0,654766919940),(105,0,654766904640),(106,0,654766904580),(108,0,654766903380),(113,0,654766597440),(114,0,654766597380),(116,0,654766596180),(120,0,654766573140),(135,0,653764411920),(139,0,653764404240),(141,0,653764403520),(142,0,653764403460),(147,0,653764219920),(149,0,653764219200),(150,0,653764219140),(153,0,653764203840),(154,0,653764203780),(156,0,653764202580),(163,0,653760287760),(165,0,653760287040),(166,0,653760286980),(169,0,653760271680),(170,0,653760271620),(172,0,653760270420),(177,0,653759964480),(178,0,653759964420),(180,0,653759963220),(184,0,653759940180),(195,0,653681644560),(197,0,653681643840),(198,0,653681643780),(201,0,653681628480),(202,0,653681628420),(204,0,653681627220),(209,0,653681321280),(210,0,653681321220),(212,0,653681320020),(216,0,653681296980),(225,0,653675423040),(226,0,653675422980),(228,0,653675421780),(232,0,653675398740),(240,0,653674968660),(263,0,633631752720),(267,0,633631745040),(269,0,633631744320),(270,0,633631744260),(275,0,633631560720),(277,0,633631560000),(278,0,633631559940),(281,0,633631544640),(282,0,633631544580),(284,0,633631543380),(291,0,633627628560),(293,0,633627627840),(294,0,633627627780),(297,0,633627612480),(298,0,633627612420),(300,0,633627611220),(305,0,633627305280),(306,0,633627305220),(308,0,633627304020),(312,0,633627280980),(323,0,633548985360),(325,0,633548984640),(326,0,633548984580),(329,0,633548969280),(330,0,633548969220),(332,0,633548968020),(337,0,633548662080),(338,0,633548662020),(340,0,633548660820),(344,0,633548637780),(353,0,633542763840),(354,0,633542763780),(356,0,633542762580),(360,0,633542739540),(368,0,633542309460),(387,0,632039035920),(389,0,632039035200),(390,0,632039035140),(393,0,632039019840),(394,0,632039019780),(396,0,632039018580),(401,0,632038712640),(402,0,632038712580),(404,0,632038711380),(408,0,632038688340),(417,0,632032814400),(418,0,632032814340),(420,0,632032813140),(424,0,632032790100),(432,0,632032360020),(449,0,631922713920),(450,0,631922713860),(452,0,631922712660),(456,0,631922689620),(464,0,631922259540),(480,0,631914395220),(519,0,247084696080),(523,0,247084688400),(525,0,247084687680),(526,0,247084687620),(531,0,247084504080),(533,0,247084503360),(534,0,247084503300),(537,0,247084488000),(538,0,247084487940),(540,0,247084486740),(547,0,247080571920),(549,0,247080571200),(550,0,247080571140),(553,0,247080555840),(554,0,247080555780),(556,0,247080554580),(561,0,247080248640),(562,0,247080248580),(564,0,247080247380),(568,0,247080224340),(579,0,247001928720),(581,0,247001928000),(582,0,247001927940),(585,0,247001912640),(586,0,247001912580),(588,0,247001911380),(593,0,247001605440),(594,0,247001605380),(596,0,247001604180),(600,0,247001581140),(609,0,246995707200),(610,0,246995707140),(612,0,246995705940),(616,0,246995682900),(624,0,246995252820),(643,0,245491979280),(645,0,245491978560),(646,0,245491978500),(649,0,245491963200),(650,0,245491963140),(652,0,245491961940),(657,0,245491656000),(658,0,245491655940),(660,0,245491654740),(664,0,245491631700),(673,0,245485757760),(674,0,245485757700),(676,0,245485756500),(680,0,245485733460),(688,0,245485303380),(705,0,245375657280),(706,0,245375657220),(708,0,245375656020),(712,0,245375632980),(720,0,245375202900),(736,0,245367338580),(771,0,217306256400),(773,0,217306255680),(774,0,217306255620),(777,0,217306240320),(778,0,217306240260),(780,0,217306239060),(785,0,217305933120),(786,0,217305933060),(788,0,217305931860),(792,0,217305908820),(801,0,217300034880),(802,0,217300034820),(804,0,217300033620),(808,0,217300010580),(816,0,217299580500),(833,0,217189934400),(834,0,217189934340),(836,0,217189933140),(840,0,217189910100),(848,0,217189480020),(864,0,217181615700),(897,0,215176668480),(898,0,215176668420),(900,0,215176667220),(904,0,215176644180),(912,0,215176214100),(928,0,215168349780),(960,0,215026792020)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h2k4T : h2k4T.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
  have hh2k4TLLLLL : h2k4TLLLLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLLLLR : h2k4TLLLLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLLLL : h2k4TLLLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLLLL
    exact E19B.Tree.all_node_of hh2k4TLLLLL (by decide +kernel) hh2k4TLLLLR
  have hh2k4TLLLRL : h2k4TLLLRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLLLRR : h2k4TLLLRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLLLR : h2k4TLLLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLLLR
    exact E19B.Tree.all_node_of hh2k4TLLLRL (by decide +kernel) hh2k4TLLLRR
  have hh2k4TLLL : h2k4TLLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLLL
    exact E19B.Tree.all_node_of hh2k4TLLLL (by decide +kernel) hh2k4TLLLR
  have hh2k4TLLRLL : h2k4TLLRLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLLRLR : h2k4TLLRLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLLRL : h2k4TLLRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLLRL
    exact E19B.Tree.all_node_of hh2k4TLLRLL (by decide +kernel) hh2k4TLLRLR
  have hh2k4TLLRRL : h2k4TLLRRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLLRRR : h2k4TLLRRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLLRR : h2k4TLLRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLLRR
    exact E19B.Tree.all_node_of hh2k4TLLRRL (by decide +kernel) hh2k4TLLRRR
  have hh2k4TLLR : h2k4TLLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLLR
    exact E19B.Tree.all_node_of hh2k4TLLRL (by decide +kernel) hh2k4TLLRR
  have hh2k4TLL : h2k4TLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLL
    exact E19B.Tree.all_node_of hh2k4TLLL (by decide +kernel) hh2k4TLLR
  have hh2k4TLRLLL : h2k4TLRLLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLRLLR : h2k4TLRLLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLRLL : h2k4TLRLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLRLL
    exact E19B.Tree.all_node_of hh2k4TLRLLL (by decide +kernel) hh2k4TLRLLR
  have hh2k4TLRLRL : h2k4TLRLRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLRLRR : h2k4TLRLRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLRLR : h2k4TLRLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLRLR
    exact E19B.Tree.all_node_of hh2k4TLRLRL (by decide +kernel) hh2k4TLRLRR
  have hh2k4TLRL : h2k4TLRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLRL
    exact E19B.Tree.all_node_of hh2k4TLRLL (by decide +kernel) hh2k4TLRLR
  have hh2k4TLRRLL : h2k4TLRRLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLRRLR : h2k4TLRRLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLRRL : h2k4TLRRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLRRL
    exact E19B.Tree.all_node_of hh2k4TLRRLL (by decide +kernel) hh2k4TLRRLR
  have hh2k4TLRRRL : h2k4TLRRRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLRRRR : h2k4TLRRRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TLRRR : h2k4TLRRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLRRR
    exact E19B.Tree.all_node_of hh2k4TLRRRL (by decide +kernel) hh2k4TLRRRR
  have hh2k4TLRR : h2k4TLRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLRR
    exact E19B.Tree.all_node_of hh2k4TLRRL (by decide +kernel) hh2k4TLRRR
  have hh2k4TLR : h2k4TLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TLR
    exact E19B.Tree.all_node_of hh2k4TLRL (by decide +kernel) hh2k4TLRR
  have hh2k4TL : h2k4TL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TL
    exact E19B.Tree.all_node_of hh2k4TLL (by decide +kernel) hh2k4TLR
  have hh2k4TRLLLL : h2k4TRLLLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRLLLR : h2k4TRLLLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRLLL : h2k4TRLLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRLLL
    exact E19B.Tree.all_node_of hh2k4TRLLLL (by decide +kernel) hh2k4TRLLLR
  have hh2k4TRLLRL : h2k4TRLLRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRLLRR : h2k4TRLLRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRLLR : h2k4TRLLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRLLR
    exact E19B.Tree.all_node_of hh2k4TRLLRL (by decide +kernel) hh2k4TRLLRR
  have hh2k4TRLL : h2k4TRLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRLL
    exact E19B.Tree.all_node_of hh2k4TRLLL (by decide +kernel) hh2k4TRLLR
  have hh2k4TRLRLL : h2k4TRLRLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRLRLR : h2k4TRLRLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRLRL : h2k4TRLRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRLRL
    exact E19B.Tree.all_node_of hh2k4TRLRLL (by decide +kernel) hh2k4TRLRLR
  have hh2k4TRLRRL : h2k4TRLRRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRLRRR : h2k4TRLRRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRLRR : h2k4TRLRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRLRR
    exact E19B.Tree.all_node_of hh2k4TRLRRL (by decide +kernel) hh2k4TRLRRR
  have hh2k4TRLR : h2k4TRLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRLR
    exact E19B.Tree.all_node_of hh2k4TRLRL (by decide +kernel) hh2k4TRLRR
  have hh2k4TRL : h2k4TRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRL
    exact E19B.Tree.all_node_of hh2k4TRLL (by decide +kernel) hh2k4TRLR
  have hh2k4TRRLLL : h2k4TRRLLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRRLLR : h2k4TRRLLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRRLL : h2k4TRRLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRRLL
    exact E19B.Tree.all_node_of hh2k4TRRLLL (by decide +kernel) hh2k4TRRLLR
  have hh2k4TRRLRL : h2k4TRRLRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRRLRR : h2k4TRRLRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRRLR : h2k4TRRLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRRLR
    exact E19B.Tree.all_node_of hh2k4TRRLRL (by decide +kernel) hh2k4TRRLRR
  have hh2k4TRRL : h2k4TRRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRRL
    exact E19B.Tree.all_node_of hh2k4TRRLL (by decide +kernel) hh2k4TRRLR
  have hh2k4TRRRLL : h2k4TRRRLL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRRRLR : h2k4TRRRLR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRRRL : h2k4TRRRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRRRL
    exact E19B.Tree.all_node_of hh2k4TRRRLL (by decide +kernel) hh2k4TRRRLR
  have hh2k4TRRRRL : h2k4TRRRRL.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRRRRR : h2k4TRRRRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by decide +kernel
  have hh2k4TRRRR : h2k4TRRRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRRRR
    exact E19B.Tree.all_node_of hh2k4TRRRRL (by decide +kernel) hh2k4TRRRRR
  have hh2k4TRRR : h2k4TRRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRRR
    exact E19B.Tree.all_node_of hh2k4TRRRL (by decide +kernel) hh2k4TRRRR
  have hh2k4TRR : h2k4TRR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TRR
    exact E19B.Tree.all_node_of hh2k4TRRL (by decide +kernel) hh2k4TRRR
  have hh2k4TR : h2k4TR.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4TR
    exact E19B.Tree.all_node_of hh2k4TRL (by decide +kernel) hh2k4TRR
  have hh2k4T : h2k4T.all (E19B.rowQ 10 3 3 3 h2k4T) = true := by
    unfold h2k4T
    exact E19B.Tree.all_node_of hh2k4TL (by decide +kernel) hh2k4TR
  exact hh2k4T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h2k4start : E19B.startQ 10 4 h2k4T h2k4start = true := by
  decide +kernel

private theorem solve_h2k4 (H : Finset (Finset (Fin 10))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin 10)) (hA0 : A0 ∈ H) (cA0 : A0.card = 4)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ 3)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ 3 ≤ A1.card ∧ A1.card ≤ 3) ∨ (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin 10, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19B.solve2 (by decide) (by decide) (by decide) h2k4T h2k4start chk_h2k4T chk_h2k4start
    H size linear A0 hA0 cA0 rest first

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro L hsize hlin _hcov _hcore _hcount _hlarge hle h4
  obtain ⟨A0, hA0⟩ := Finset.card_eq_one.mp h4
  have mem : A0 ∈ L.filter (fun b => b.card = 4) := hA0 ▸ Finset.mem_singleton_self A0
  obtain ⟨hA0L, cA0⟩ := Finset.mem_filter.mp mem
  have rest : ∀ A ∈ L, A ≠ A0 → 3 ≤ A.card → A.card ≤ 3 := by
    intro A hA ne _
    have h1 := hle A hA
    have h2 : A.card ≠ 4 := by
      intro h
      have m : A ∈ L.filter (fun b => b.card = 4) := Finset.mem_filter.mpr ⟨hA, h⟩
      rw [hA0, Finset.mem_singleton] at m
      exact ne m
    omega
  refine solve_h2k4 L hsize hlin A0 hA0L cA0 rest ?_
  by_cases h : ∃ A1 ∈ L, A1 ≠ A0 ∧ 3 ≤ A1.card
  · obtain ⟨A1, h1, ne, big⟩ := h
    exact Or.inl ⟨A1, h1, ne, big, rest A1 h1 ne big⟩
  · refine Or.inr fun A hA ne => ?_
    by_contra hc
    exact h ⟨A, hA, ne, by omega⟩
