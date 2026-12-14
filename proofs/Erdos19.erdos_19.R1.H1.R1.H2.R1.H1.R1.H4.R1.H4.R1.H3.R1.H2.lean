import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-!
Step H2 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, s = 2, no 3-point line missing `b`, t ≥ 2 and u ≤ 4, has a proper colouring of its intersecting lines with 12
colours.

Here s is the largest number of 3-point lines through one point of `b`, t the number of points of
`b` on at least two 3-point lines, u the number on at least one.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. New here (`E19C`, as in the accepted steps of reduction
Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1, with the point-count bound generalised to a threshold r): class-restricted catalogs. A class is cut out by a part closed under subfamilies,
checked on every candidate (`E19C.okD`), and a part closed under adding lines, reached by witness
lines added first (`E19C.pre_chain`, or `E19C.ph_chain` with witness states kept up to relabeling).
Here: bounds s ≤ 2, f = 0 and at most four points of `b` on a 3-point line; witness lines (phase rows): the 4-point line, two 3-point lines through each of two points of `b`. Each catalog row is checked by the
kernel (`decide +kernel`); the covering hypothesis is not used.
-/

-- Credit: @zarnab222-dev (catalog/colouring machinery, from PR #1617)

open Finset

namespace E19Catalog

/-- A state admits its large supports and all pairs compatible with them. -/
def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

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

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode,fold_map,permute,decode_encode]
  apply fold_congr
  intro i hi
  simp [hp]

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

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => E19Mask.count (b &&& u) ≤ 1)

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

end E19Cert

namespace E19Cert

def quickFits (blocks : List ℕ) (b : ℕ) : Bool :=
  blocks.all (fun u => E19Mask.clear (b &&& u) == 0)

def quickColor (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := (1 <<< i) ||| (1 <<< j)
      !(quickFits row.blocks pair) || assigned pair)

private theorem quickFits_eq (blocks : List ℕ) (b : ℕ) : quickFits blocks b = fits blocks b := by
  simp only [quickFits,fits,E19Mask.clear_zero_test]

private theorem quickColor_eq (n : ℕ) (row : Row) : quickColor n row = colorOK n row := by
  simp only [quickColor,colorOK,quickFits_eq,Nat.shiftLeft_eq,one_mul]

end E19Cert

namespace E19Catalog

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

def bits (L : List ℕ) : ℕ := L.foldr (fun m acc => acc ||| (1 <<< m)) 0

def permFull (n w : ℕ) : Bool :=
  E19Mask.permuteFast n (pos w) ((1 <<< n) - 1) == (1 <<< n) - 1

def entryQ (n : ℕ) (T : Tree) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match T.get t.2.1 with
  | none => false
  | some dst =>
    permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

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

namespace E19C

open E19Cert E19B

/- Class-restricted catalogs. A leaf class is `D ∧ Up`: `D` (bounds on the number of 3-lines
through a point of a `K`-line, and on the number of 3-lines missing a `K`-line) is closed under
taking subfamilies and relabelings; `Up` is reached by a short chain of witness lines added first
(prefix rows, kept in role order). Main rows need transitions only for candidates whose addition
keeps `D`. -/

def badS (n K s : ℕ) (L : List ℕ) : Bool :=
  (List.range n).any fun x =>
    (L.any fun a => isIn K K a && a.testBit x) &&
      decide (s < (L.filter fun a => isIn 3 3 a && a.testBit x).length)

def badF (K f : ℕ) (L : List ℕ) : Bool :=
  L.any fun A => isIn K K A &&
    decide (f < (L.filter fun a => isIn 3 3 a && (a &&& A) == 0).length)

def badT (n K t r : ℕ) (L : List ℕ) : Bool :=
  L.any fun A => isIn K K A &&
    decide (t < ((List.range n).filter fun x => A.testBit x &&
      decide (r ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length)).length)

def okD (n K s f t r : ℕ) (L : List ℕ) : Bool := !badS n K s L && !badF K f L && !badT n K t r L

def candsD (n K M s f t r : ℕ) (blocks : List ℕ) : List ℕ :=
  (gen blocks n 0).filter (fun b => isIn 3 M b && okD n K s f t r (b :: blocks))

def rowD (n K M s f t r : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == candsD n K M s f t r row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColor n row

/-- The downward closed part of a leaf class. -/
def Dset {n : ℕ} (K s f t r : ℕ) (S : Finset (Finset (Fin n))) : Prop :=
  (∀ x : Fin n, (∃ A ∈ S, A.card = K ∧ x ∈ A) →
    (S.filter fun a => a.card = 3 ∧ x ∈ a).card ≤ s) ∧
  (∀ A ∈ S, A.card = K → (S.filter fun a => a.card = 3 ∧ Disjoint a A).card ≤ f) ∧
  (∀ A ∈ S, A.card = K →
    (A.filter fun x => r ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).card ≤ t)

theorem Dset_mono {n K s f t r : ℕ} {S T : Finset (Finset (Fin n))} (h : S ⊆ T)
    (hT : Dset K s f t r T) : Dset K s f t r S :=
  ⟨fun x ⟨A, hA, hc, hx⟩ => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.1 x ⟨A, h hA, hc, hx⟩),
    fun A hA hc => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ h))
      (hT.2.1 A (h hA) hc),
    fun A hA hc => le_trans (Finset.card_le_card (fun _x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, le_trans (Finset.mem_filter.mp hx).2
        (Finset.card_le_card (Finset.filter_subset_filter _ h))⟩))
      (hT.2.2 A (h hA) hc)⟩

theorem filt_map_le {n : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n) (x : Fin n) :
    ((S.image (Finset.map e.toEmbedding)).filter fun a => a.card = 3 ∧ x ∈ a).card ≤
      (S.filter fun a => a.card = 3 ∧ e.symm x ∈ a).card := by
  classical
  refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ e.symm x ∈ a).image
    (Finset.map e.toEmbedding)) ?_) Finset.card_image_le
  intro B hB
  obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
  rw [Finset.card_map, Finset.mem_map_equiv] at hB2
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)

theorem Dset_map {n K s f t r : ℕ} {S : Finset (Finset (Fin n))} (e : Fin n ≃ Fin n)
    (hS : Dset K s f t r S) : Dset K s f t r (S.image (Finset.map e.toEmbedding)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨A', hA', hc, hx⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.mem_map_equiv] at hx
    rw [Finset.card_map] at hc
    exact (filt_map_le e x).trans (hS.1 _ ⟨A, hA, hc, hx⟩)
  · intro A' hA' hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (S.filter fun a => a.card = 3 ∧ Disjoint a A).image
      (Finset.map e.toEmbedding)) ?_) (Finset.card_image_le.trans (hS.2.1 A hA hc))
    intro B hB
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB1
    rw [Finset.card_map, Finset.disjoint_map] at hB2
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, hB2⟩)
  · intro A' hA' hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
    rw [Finset.card_map] at hc
    refine le_trans (Finset.card_le_card (t := (A.filter fun x =>
      r ≤ (S.filter fun a => a.card = 3 ∧ x ∈ a).card).map e.toEmbedding) ?_)
      ((Finset.card_map _).trans_le (hS.2.2 A hA hc))
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    rw [Finset.mem_map_equiv] at hy1 ⊢
    exact Finset.mem_filter.mpr ⟨hy1, le_trans hy2 (filt_map_le e y)⟩

theorem length_filter {n : ℕ} {L : List ℕ} (nd : L.Nodup) (bound : ∀ u ∈ L, u < 2^n)
    (p : ℕ → Bool) (P : Finset (Fin n) → Prop) [DecidablePred P]
    (hp : ∀ a ∈ L, p a = true ↔ P (E19Mask.decode n a)) :
    (L.filter p).length = ((L.toFinset.image (E19Mask.decode n)).filter P).card := by
  classical
  have eq : (L.toFinset.image (E19Mask.decode n)).filter P =
      (L.filter p).toFinset.image (E19Mask.decode n) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hP⟩
      exact ⟨a, ⟨ha, (hp a ha).mpr hP⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (hp a ha).mp hpa⟩
  rw [eq, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (nd.filter p)]
  intro a ha b hb h
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
  rw [← E19Mask.encode_decode (bound a ha.1), ← E19Mask.encode_decode (bound b hb.1), h]

theorem disj_enc {n : ℕ} (U V : Finset (Fin n)) :
    ((E19Mask.encode U &&& E19Mask.encode V) == 0) = true ↔ Disjoint U V := by
  rw [beq_iff_eq, ← E19Mask.encode_inter, E19Mask.encode_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]

theorem length_range_filter {n : ℕ} (A : Finset (Fin n)) (pb : ℕ → Bool) (q : Fin n → Prop)
    [DecidablePred q] (hq : ∀ x : Fin n, pb x.val = true ↔ q x) :
    ((List.range n).filter fun x => (E19Mask.encode A).testBit x && pb x).length =
      (A.filter q).card := by
  classical
  have nd : ((List.range n).filter fun x => (E19Mask.encode A).testBit x && pb x).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup nd, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hy, hA, hp⟩
    refine ⟨⟨y, hy⟩, ⟨?_, ?_⟩, rfl⟩
    · exact (E19Mask.testBit_encode A ⟨y, hy⟩).mp hA
    · exact (hq ⟨y, hy⟩).mp hp
  · rintro ⟨x, ⟨hxA, hqx⟩, rfl⟩
    exact ⟨x.isLt, (E19Mask.testBit_encode A x).mpr hxA, (hq x).mpr hqx⟩

theorem okD_of_Dset {n K s f t r : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n)
    (hD : Dset K s f t r (L.toFinset.image (E19Mask.decode n))) : okD n K s f t r L = true := by
  classical
  have dec (a) (ha : a ∈ L) : E19Mask.encode (E19Mask.decode n a) = a :=
    E19Mask.encode_decode (bound a ha)
  have cd (k) (hk : 1 ≤ k) (u) (hu : u ∈ L) : isIn k k u = true ↔ (E19Mask.decode n u).card = k := by
    rw [isIn_iff hk, ← E19Mask.count_encode, dec u hu]
    omega
  have h1 : badS n K s L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badS, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h
    obtain ⟨x, hxn, ⟨a, ha, hka, hxa⟩, hlt⟩ := h
    let xf : Fin n := ⟨x, hxn⟩
    have tb (u) : u.testBit x = true ↔ xf ∈ E19Mask.decode n u := by
      simp [E19Mask.decode, xf]
    have len := length_filter nd bound (fun a => isIn 3 3 a && a.testBit x)
      (fun A => A.card = 3 ∧ xf ∈ A)
      (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u])
    have := hD.1 xf ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha),
      (cd K hK a ha).mp hka, (tb a).mp hxa⟩
    omega
  have h2 : badF K f L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badF, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨A, hA, hkA, hlt⟩ := h
    have dj (u) (hu : u ∈ L) : ((u &&& A) == 0) = true ↔
        Disjoint (E19Mask.decode n u) (E19Mask.decode n A) := by
      have := disj_enc (E19Mask.decode n u) (E19Mask.decode n A)
      rwa [dec u hu, dec A hA] at this
    have len := length_filter nd bound (fun a => isIn 3 3 a && (a &&& A) == 0)
      (fun B => B.card = 3 ∧ Disjoint B (E19Mask.decode n A))
      (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, dj u hu])
    have := hD.2.1 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  have h3 : badT n K t r L = false := by
    rw [Bool.eq_false_iff]
    intro h
    simp only [badT, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨A, hA, hkA, hlt⟩ := h
    have tb (u) (x : Fin n) : u.testBit x.val = true ↔ x ∈ E19Mask.decode n u := by
      simp [E19Mask.decode]
    have cnt (x : Fin n) : (L.filter fun a => isIn 3 3 a && a.testBit x.val).length =
        ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ x ∈ a).card :=
      length_filter nd bound _ _ (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u x])
    have len := length_range_filter (E19Mask.decode n A)
      (fun x => decide (r ≤ (L.filter fun a => isIn 3 3 a && a.testBit x).length))
      (fun x => r ≤ ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ x ∈ a).card)
      (fun x => by rw [decide_eq_true_eq, cnt x])
    rw [dec A hA] at len
    have := hD.2.2 _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hA)) ((cd K hK A hA).mp hkA)
    omega
  simp [okD, h1, h2, h3]

theorem tree_stepD {n K M s f t r : ℕ} {T : Tree} (hK : 1 ≤ K)
    (hall : T.all (rowD n K M s f t r T) = true) (i : InTree T) (B : Finset (Fin n))
    (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1)
    (hD : Dset K s f t r (insert B (state n i.val))) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowD, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys,valid⟩,_⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have fitsB := fits_of_linear bound B linear
  have notin : E19Mask.encode B ∉ row.blocks := by
    intro h
    have hm : B ∈ state n row := by
      have := Finset.mem_image_of_mem (E19Mask.decode n) (List.mem_toFinset.mpr h)
      rwa [E19Mask.decode_encode] at this
    have := linear B hm
    rw [Finset.inter_self] at this
    omega
  have nd' : (E19Mask.encode B :: row.blocks).Nodup :=
    List.nodup_cons.mpr ⟨notin, of_decide_eq_true nd⟩
  have bound' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  have hst : (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) =
      insert B (state n row) := by
    simp [state, E19Mask.decode_encode, Finset.image_insert]
  have okB : okD n K s f t r (E19Mask.encode B :: row.blocks) = true :=
    okD_of_Dset hK nd' bound' (by rw [hst]; exact hD)
  have cand : E19Mask.encode B ∈ candsD n K M s f t r row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt B) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode]
    exact ⟨⟨s3, sM⟩, okB⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  obtain ⟨d,e,hd⟩ := entry_sound bound' check
  refine ⟨d,e,?_⟩
  rw [hd, hst]

/-- Adding lines of size `3..M` that keep `D`, from a reached family. -/
theorem reaches_fromD {n : ℕ} {ι : Type*} (states : ι → Finset (Finset (Fin n))) (M K s f t r : ℕ)
    (step : ∀ (i : ι) (B : Finset (Fin n)), 3 ≤ B.card → B.card ≤ M →
      (∀ U ∈ states i, (B ∩ U).card ≤ 1) → Dset K s f t r (insert B (states i)) →
      ∃ (j : ι) (e : Fin n ≃ Fin n),
        states j = (insert B (states i)).image (Finset.map e.toEmbedding))
    (Fall : Finset (Finset (Fin n))) (hD : Dset K s f t r Fall)
    (F0 : Finset (Finset (Fin n)))
    (base : ∃ (i : ι) (e : Fin n ≃ Fin n), states i = F0.image (Finset.map e.toEmbedding))
    (J : Finset (Finset (Fin n))) (disj : ∀ B ∈ J, B ∉ F0) (sub : F0 ∪ J ⊆ Fall)
    (large : ∀ B ∈ J, 3 ≤ B.card) (small : ∀ B ∈ J, B.card ≤ M)
    (linear : ∀ A ∈ F0 ∪ J, ∀ B ∈ F0 ∪ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (i : ι) (e : Fin n ≃ Fin n), states i = (F0 ∪ J).image (Finset.map e.toEmbedding) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using base
  | @insert B J hBJ ih =>
    have sub' : F0 ∪ J ⊆ F0 ∪ insert B J :=
      Finset.union_subset_union (subset_refl _) (Finset.subset_insert _ _)
    obtain ⟨i,e,hi⟩ := ih (fun U hU => disj U (Finset.mem_insert_of_mem hU))
      (sub'.trans sub)
      (fun U hU => large U (Finset.mem_insert_of_mem hU))
      (fun U hU => small U (Finset.mem_insert_of_mem hU))
      (fun U hU V hV => linear U (sub' hU) V (sub' hV))
    have memB : B ∈ F0 ∪ insert B J := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have sizeB : 3 ≤ (B.map e.toEmbedding).card := by
      simpa using large B (Finset.mem_insert_self ..)
    have smallB : (B.map e.toEmbedding).card ≤ M := by
      simpa using small B (Finset.mem_insert_self ..)
    have fits : ∀ U ∈ states i, (B.map e.toEmbedding ∩ U).card ≤ 1 := by
      intro U hU
      rw [hi] at hU
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
      rw [← Finset.map_inter, Finset.card_map]
      refine linear B memB V (sub' hV) ?_
      intro hBV
      rw [← hBV] at hV
      rcases Finset.mem_union.mp hV with h|h
      · exact disj B (Finset.mem_insert_self _ _) h
      · exact hBJ h
    have dB : Dset K s f t r (insert (B.map e.toEmbedding) (states i)) := by
      rw [hi, ← Finset.image_insert]
      apply Dset_map
      apply Dset_mono _ hD
      intro A hA
      apply sub
      rcases Finset.mem_insert.mp hA with rfl|h
      · exact memB
      · exact sub' h
    obtain ⟨j,g,hj⟩ := step i (B.map e.toEmbedding) sizeB smallB fits dB
    refine ⟨j, e.trans g, ?_⟩
    rw [hj, hi, ← Finset.image_insert, Finset.image_image, Finset.union_insert]
    simp only [Function.comp_def, Finset.map_map]
    rfl

/- Prefix rows: witness lines added first, in role order. Role 0 is the `K`-line. -/

/-- Witness kinds (role 0 is the `K`-line `k`): `4` a 4-point line; otherwise a 3-point line which
`0` meets `k` in one point, `2` misses `k`, `3` meets `k` in one point lying on no earlier 3-point
witness line, and `10 + r` meets `k` where the line of role `r` does. -/
def pred (code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  match bl with
  | [] => false
  | k :: rest =>
    if code = 4 then isIn 4 4 c
    else isIn 3 3 c &&
      (if code = 0 then isIn 1 1 (c &&& k)
       else if code = 2 then (c &&& k) == 0
       else if code = 3 then isIn 1 1 (c &&& k) &&
         rest.all (fun w => !isIn 3 3 w || ((c &&& k) &&& w) == 0)
       else match (k :: rest)[code - 10]? with
         | some w => (c &&& k) == (w &&& k)
         | none => false)

theorem not_mem_take {α : Type*} {ws : List α} (nd : ws.Nodup) (k : ℕ) (hk : k < ws.length) :
    ws[k] ∉ ws.take k := by
  intro h
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at he
  have hi' : i < k := by simp at hi; omega
  have := (nd.getElem_inj_iff (i := i) (j := k) (hi := by omega) (hj := hk)).mp he
  omega

theorem take_succ_eq {α : Type*} (ws : List α) (k : ℕ) (hk : k < ws.length) :
    ws.take k ++ [ws[k]] = ws.take (k+1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl

theorem colored_of {n K M s f t r : ℕ} (hn : 0 < n) {T : Tree}
    (hall : T.all (rowD n K M s f t r T) = true) (i : InTree T) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowD, Bool.and_eq_true] at q
  obtain ⟨⟨⟨_,hb⟩,_⟩,hc⟩ := q
  refine row_colored hn row ?_ (quickColor_eq n row ▸ hc)
  simpa [bounded, Nat.shiftLeft_eq] using hb

/-- Final assembly, from a reached state `F0` (the start line and the witness lines). -/
theorem finish {n K M s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {T : Tree}
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n))
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (F0 : Finset (Finset (Fin n))) (hbF : b ∈ F0) (F0H : F0 ⊆ H.filter fun A => 3 ≤ A.card)
    (base : ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = F0.image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let F := H.filter fun A => 3 ≤ A.card
  have reached := reaches_fromD (fun d : InTree T => state n d.val) M K s f t r
    (fun i B s3 sM lin hDi => tree_stepD hK hall i B s3 sM lin hDi) F hD F0 base (F \ F0)
    (fun B hB => (Finset.mem_sdiff.mp hB).2)
    (Finset.union_subset F0H Finset.sdiff_subset)
    (fun B hB => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1).2)
    (fun B hB => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hB
      obtain ⟨h1, h3⟩ := Finset.mem_filter.mp h1
      exact rest B h1 (fun h => h2 (h ▸ hbF)) h3)
    (fun A hA B hB => by
      rw [Finset.union_sdiff_of_subset F0H] at hA hB
      exact linear A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
  rw [Finset.union_sdiff_of_subset F0H] at reached
  exact E19Catalog.color_of_reached (fun d : InTree T => state n d.val)
    (colored_of hn hall) H size linear reached

/-- The downward part of a leaf class, from bounds on the counts in a family with one `K`-line. -/
theorem Dset_of {n K s f t r : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (only : ∀ A ∈ L, 3 ≤ A.card → A.card = K → A = b)
    (hs : ∀ x ∈ b, ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) →
      S.card ≤ s)
    (hf : ∀ S : Finset (Finset (Fin n)), (∀ a ∈ S, a ∈ L ∧ Disjoint a b ∧ a.card = 3) →
      S.card ≤ f)
    (ht : ∀ T : Finset (Fin n), (∀ x ∈ T, x ∈ b ∧ ∃ S : Finset (Finset (Fin n)), r ≤ S.card ∧
      ∀ a ∈ S, a ∈ L ∧ x ∈ a ∧ a.card = 3) → T.card ≤ t) :
    Dset K s f t r (L.filter fun A => 3 ≤ A.card) := by
  classical
  refine ⟨fun x ⟨A, hA, hc, hx⟩ => ?_, fun A hA hc => ?_, fun A hA hc => ?_⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine hs x hx _ fun a ha => ?_
    obtain ⟨haF, hc3, hxa⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hxa, hc3⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine hf _ fun a ha => ?_
    obtain ⟨haF, hc3, hda⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hda, hc3⟩
  · obtain ⟨hAL, h3⟩ := Finset.mem_filter.mp hA
    have := only A hAL h3 hc
    subst this
    refine ht _ fun x hx => ?_
    obtain ⟨hxb, h2⟩ := Finset.mem_filter.mp hx
    refine ⟨hxb, _, h2, fun a ha => ?_⟩
    obtain ⟨haF, hc3, hxa⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_filter.mp haF).1, hxa, hc3⟩

/- Phase rows: witness states kept up to relabeling (compared as sets), with witness kinds that
do not depend on the labels. -/

def cnt3 (L : List ℕ) (x : ℕ) : ℕ := (L.filter fun a => isIn 3 3 a && a.testBit x).length

/-- Witness kinds on masks: `4` a 4-point line; `2` a 3-point line missing a `K`-line; `20 + c`
a 3-point line through a point of a `K`-line that is on exactly `c` 3-point lines. -/
def wantB (n K code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  if code = 4 then isIn 4 4 c
  else isIn 3 3 c &&
    (if code = 2 then bl.any fun A => isIn K K A && (c &&& A) == 0
     else bl.any fun A => isIn K K A && (List.range n).any fun x =>
       A.testBit x && c.testBit x && cnt3 bl x == code - 20)

def wantS {n : ℕ} (K code : ℕ) (S : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  if code = 4 then B.card = 4
  else B.card = 3 ∧
    (if code = 2 then ∃ A ∈ S, A.card = K ∧ Disjoint B A
     else ∃ A ∈ S, A.card = K ∧ ∃ x ∈ A, x ∈ B ∧
       (S.filter fun a => a.card = 3 ∧ x ∈ a).card = code - 20)

theorem filt_map_eq {n : ℕ} (S : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n) (x : Fin n) :
    ((S.image (Finset.map e.toEmbedding)).filter fun a => a.card = 3 ∧ e x ∈ a).card =
      (S.filter fun a => a.card = 3 ∧ x ∈ a).card := by
  classical
  have eq : (S.image (Finset.map e.toEmbedding)).filter (fun a => a.card = 3 ∧ e x ∈ a) =
      (S.filter fun a => a.card = 3 ∧ x ∈ a).image (Finset.map e.toEmbedding) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hc, hx⟩
      rw [Finset.card_map] at hc
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hx
      exact ⟨a, ⟨ha, hc, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hc, hx⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, by rw [Finset.card_map]; exact hc, ?_⟩
      rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
      exact hx
  rw [eq, Finset.card_image_of_injective _ (Finset.map_injective _)]

theorem wantS_map {n K code : ℕ} {S : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (e : Fin n ≃ Fin n) (h : wantS K code S B) :
    wantS K code (S.image (Finset.map e.toEmbedding)) (B.map e.toEmbedding) := by
  unfold wantS at h ⊢
  by_cases h4 : code = 4
  · rw [if_pos h4] at h ⊢
    rw [Finset.card_map]; exact h
  rw [if_neg h4] at h ⊢
  obtain ⟨hc, h⟩ := h
  refine ⟨by rw [Finset.card_map]; exact hc, ?_⟩
  by_cases h2 : code = 2
  · rw [if_pos h2] at h ⊢
    obtain ⟨A, hA, cA, dA⟩ := h
    exact ⟨A.map e.toEmbedding, Finset.mem_image_of_mem _ hA, by rw [Finset.card_map]; exact cA,
      by rw [Finset.disjoint_map]; exact dA⟩
  rw [if_neg h2] at h ⊢
  obtain ⟨A, hA, cA, x, hxA, hxB, hcnt⟩ := h
  refine ⟨A.map e.toEmbedding, Finset.mem_image_of_mem _ hA, by rw [Finset.card_map]; exact cA,
    e x, Finset.mem_map_of_mem _ hxA, Finset.mem_map_of_mem _ hxB, ?_⟩
  rw [filt_map_eq]; exact hcnt

theorem wantB_of_wantS {n K code : ℕ} (hK : 1 ≤ K) {L : List ℕ} (nd : L.Nodup)
    (bound : ∀ u ∈ L, u < 2^n) (B : Finset (Fin n))
    (h : wantS K code (L.toFinset.image (E19Mask.decode n)) B) :
    wantB n K code L (E19Mask.encode B) = true := by
  classical
  have dec (a) (ha : a ∈ L) : E19Mask.encode (E19Mask.decode n a) = a :=
    E19Mask.encode_decode (bound a ha)
  have cd (k) (hk : 1 ≤ k) (u) (hu : u ∈ L) : isIn k k u = true ↔ (E19Mask.decode n u).card = k := by
    rw [isIn_iff hk, ← E19Mask.count_encode, dec u hu]
    omega
  have cB (k) (hk : 1 ≤ k) : isIn k k (E19Mask.encode B) = true ↔ B.card = k := by
    rw [isIn_iff hk, E19Mask.count_encode]; omega
  unfold wantS at h
  unfold wantB
  by_cases h4 : code = 4
  · rw [if_pos h4] at h ⊢
    exact (cB 4 (by norm_num)).mpr h
  rw [if_neg h4] at h ⊢
  obtain ⟨hc, h⟩ := h
  rw [Bool.and_eq_true]
  refine ⟨(cB 3 (by norm_num)).mpr hc, ?_⟩
  by_cases h2 : code = 2
  · rw [if_pos h2] at h ⊢
    obtain ⟨A', hA', cA, dA⟩ := h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA'
    have ha' := List.mem_toFinset.mp ha
    rw [List.any_eq_true]
    refine ⟨a, ha', ?_⟩
    rw [Bool.and_eq_true, cd K hK a ha']
    refine ⟨cA, ?_⟩
    have := disj_enc B (E19Mask.decode n a)
    rw [dec a ha'] at this
    exact this.mpr dA
  rw [if_neg h2] at h ⊢
  obtain ⟨A', hA', cA, x, hxA, hxB, hcnt⟩ := h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA'
  have ha' := List.mem_toFinset.mp ha
  rw [List.any_eq_true]
  refine ⟨a, ha', ?_⟩
  rw [Bool.and_eq_true, cd K hK a ha', List.any_eq_true]
  refine ⟨cA, x.val, List.mem_range.mpr x.isLt, ?_⟩
  have tb (u) : u.testBit x.val = true ↔ x ∈ E19Mask.decode n u := by
    simp [E19Mask.decode]
  have len := length_filter nd bound (fun a => isIn 3 3 a && a.testBit x.val)
    (fun A => A.card = 3 ∧ x ∈ A)
    (fun u hu => by rw [Bool.and_eq_true, cd 3 (by norm_num) u hu, tb u])
  simp only [Bool.and_eq_true, beq_iff_eq, cnt3]
  refine ⟨⟨(tb a).mpr hxA, (E19Mask.testBit_encode B x).mpr hxB⟩, ?_⟩
  rw [len, hcnt]

def entryL (n : ℕ) (pre : List Row) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match pre[t.2.1]? with
  | none => false
  | some dst => permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

def phQ (n K M P : ℕ) (codes : List ℕ) (pre : List Row) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    row.extensions.map Prod.fst == (gen row.blocks n 0).filter (fun c => isIn 3 M c &&
      wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks c)) &&
    row.extensions.all (fun t => if row.blocks.length < P then entryL n pre row.blocks t
      else entryQ n T row.blocks t)

def startPh (n K : ℕ) (pre : List Row) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (entryL n pre [])

theorem entryL_sound {n : ℕ} {pre : List Row} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryL n pre blocks (b,j,w) = true) :
    ∃ dst ∈ pre, ∃ e : Fin n ≃ Fin n, state n dst =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryL at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw,heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e,hpos⟩ := witness_full pw
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      rw [← testBit_bits, ← testBit_bits, beq_iff_eq.mp heq]
    refine ⟨dst, List.mem_of_getElem? hd, e, ?_⟩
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

theorem ph_start {n K : ℕ} {pre : List Row} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startPh n K pre ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      state n row = ({B} : Finset (Finset (Fin n))).image (Finset.map e.toEmbedding) := by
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
  obtain ⟨d,hd,e,hde⟩ := entryL_sound hb' check
  refine ⟨d,hd,e,?_⟩
  rw [hde]
  congr 1
  simp [E19Mask.decode_encode]

theorem ph_step {n K M P : ℕ} (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row} {T : Tree}
    (hall : pre.all (phQ n K M P codes pre T) = true) (row : Row) (hrow : row ∈ pre)
    (W : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hst : state n row = W.image (Finset.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M) (hBW : B ∉ W)
    (linear : ∀ U ∈ W, (B ∩ U).card ≤ 1)
    (hp : wantS K (codes.getD (W.card - 1) 0) W B) :
    (W.card < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      state n row' = (insert B W).image (Finset.map e'.toEmbedding)) ∧
    (P ≤ W.card → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      state n d.val = (insert B W).image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  simp only [phQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd,hb⟩,keys⟩,valid⟩ := q
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have hlen : row.blocks.length = W.card := by
    rw [← state_card (of_decide_eq_true nd) bound, hst,
      Finset.card_image_of_injective _ (Finset.map_injective _)]
  let B' := B.map e.toEmbedding
  have lin' : ∀ U ∈ state n row, (B' ∩ U).card ≤ 1 := by
    intro U hU
    rw [hst] at hU
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
    rw [← Finset.map_inter, Finset.card_map]
    exact linear V hV
  have fitsB := fits_of_linear bound B' lin'
  have want : wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks (E19Mask.encode B') =
      true := by
    apply wantB_of_wantS hK (of_decide_eq_true nd) bound
    change wantS K _ (state n row) B'
    rw [hst, hlen]
    exact wantS_map e hp
  have cand : E19Mask.encode B' ∈ (gen row.blocks n 0).filter (fun c => isIn 3 M c &&
      wantB n K (codes.getD (row.blocks.length - 1) 0) row.blocks c) := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt _) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map]
    exact ⟨⟨s3, sM⟩, want⟩
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨c,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change c = E19Mask.encode B' at eq
  subst c
  have check := List.all_eq_true.mp valid _ he
  have bound' : ∀ u ∈ E19Mask.encode B' :: row.blocks, u < 2^n :=
    fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt _) (bound u)
  have hset : (E19Mask.encode B' :: row.blocks).toFinset.image (E19Mask.decode n) =
      (insert B W).image (Finset.map e.toEmbedding) := by
    rw [Finset.image_insert, ← hst]
    simp [state, E19Mask.decode_encode, Finset.image_insert, B']
  constructor
  · intro hP
    rw [if_pos (hlen ▸ hP)] at check
    obtain ⟨dst, hdst, e2, hd⟩ := entryL_sound bound' check
    refine ⟨dst, hdst, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl
  · intro hP
    rw [if_neg (by omega)] at check
    obtain ⟨d, e2, hd⟩ := entry_sound bound' check
    refine ⟨d, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

theorem filter_toFinset_card {n : ℕ} {L : List (Finset (Fin n))} (nd : L.Nodup)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (L.toFinset.filter P).card = (L.filter fun a => decide (P a)).length := by
  classical
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext a
  simp

/-- Following a witness chain of phase rows from the start line `b`. -/
theorem ph_chain {n K M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    {ext : List (ℕ × ℕ × ℕ)}
    (hK : 1 ≤ K) (hall : pre.all (phQ n K M P codes pre T) = true)
    (hstart : startPh n K pre ext = true)
    (b : Finset (Fin n)) (hb : b.card = K) (ws : List (Finset (Fin n)))
    (hlen : ws.length = P) (hP : 1 ≤ P) (nd : (b :: ws).Nodup)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1)
    (hp : ∀ k (hk : k < ws.length), wantS K (codes.getD k 0) (b :: ws.take k).toFinset ws[k]) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  classical
  have ndk (k : ℕ) : (b :: ws.take k).Nodup :=
    List.Nodup.sublist (List.Sublist.cons₂ _ (List.take_sublist _ _)) nd
  have cardk (k : ℕ) (hk : k ≤ ws.length) : (b :: ws.take k).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup (ndk k)]; simp; omega
  have notin (k : ℕ) (hk : k < ws.length) : ws[k] ∉ (b :: ws.take k).toFinset := by
    intro h
    have hnd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp (List.mem_toFinset.mp h) with h | h
    · exact hnd.1 (h ▸ List.getElem_mem hk)
    · exact not_mem_take hnd.2 k hk h
  have ins (k : ℕ) (hk : k < ws.length) :
      insert ws[k] (b :: ws.take k).toFinset = (b :: ws.take (k+1)).toFinset := by
    rw [← take_succ_eq ws k hk]
    ext A
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, List.mem_append,
      List.mem_singleton]
    tauto
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      state n row = (b :: ws.take k).toFinset.image (Finset.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using ph_start hK hstart b hb
    | succ k ih =>
      intro hk
      obtain ⟨row, hrow, e, hst⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have c1 : (b :: ws.take k).toFinset.card - 1 = k := by rw [cardk k (by omega)]; omega
      have := (ph_step hK hall row hrow _ e hst ws[k]
        (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (notin k hk')
        (fun U hU => linear k hk' U (List.mem_toFinset.mp hU))
        (by rw [c1]; exact hp k hk')).1 (by rw [cardk k (by omega)]; omega)
      obtain ⟨row', hrow', e', hb'⟩ := this
      exact ⟨row', hrow', e', by rw [hb', ins k hk']⟩
  obtain ⟨row, hrow, e, hst⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have c1 : (b :: ws.take (P-1)).toFinset.card - 1 = P - 1 := by
    rw [cardk _ (by omega)]; omega
  have := (ph_step hK hall row hrow _ e hst ws[P-1]
    (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (notin _ hk')
    (fun U hU => linear _ hk' U (List.mem_toFinset.mp hU))
    (by rw [c1]; exact hp _ hk')).2 (by rw [cardk _ (by omega)]; omega)
  obtain ⟨d, e', hd⟩ := this
  refine ⟨d, e', ?_⟩
  rw [hd, ins _ hk', show P - 1 + 1 = ws.length by omega, List.take_length]

/-- A leaf with a witness chain of phase rows after the start line `b`. -/
theorem solvePh {n K M P s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (phQ n K M P codes pre T) = true) (hstart : startPh n K pre ext = true)
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (ws : List (Finset (Fin n))) (hlen : ws.length = P) (hP : 1 ≤ P)
    (wsH : ∀ B ∈ ws, B ∈ H) (wsnd : (b :: ws).Nodup) (ws3 : ∀ B ∈ ws, 3 ≤ B.card)
    (hp : ∀ k (hk : k < ws.length), wantS K (codes.getD k 0) (b :: ws.take k).toFinset ws[k]) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have base := ph_chain hK hpre hstart b hb ws hlen hP wsnd
    (fun B hB => ⟨ws3 B hB, rest B (wsH B hB) (fun h => bnot (h ▸ hB)) (ws3 B hB)⟩)
    (fun k hk U hU => by
      have mk := List.getElem_mem hk
      rcases List.mem_cons.mp hU with rfl | hU
      · exact linear _ (wsH _ mk) _ hbH (fun h => bnot (h ▸ mk))
      · exact linear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
          (fun h => not_mem_take wnd k hk (h ▸ hU)))
    hp
  refine finish hn hK hall H size linear b rest hD (b :: ws).toFinset
    (List.mem_toFinset.mpr (List.mem_cons_self ..)) ?_ base
  intro A hA
  rcases List.mem_cons.mp (List.mem_toFinset.mp hA) with rfl | hA
  · exact Finset.mem_filter.mpr ⟨hbH, by omega⟩
  · exact Finset.mem_filter.mpr ⟨wsH A hA, ws3 A hA⟩

/-- A star witness from a count on the list of earlier witness lines. -/
theorem wantS_star {n K c : ℕ} {Ws : List (Finset (Fin n))} (nd : Ws.Nodup) {A B : Finset (Fin n)}
    {x : Fin n} (hA : A ∈ Ws) (cA : A.card = K) (hxA : x ∈ A) (hxB : x ∈ B) (cB : B.card = 3)
    (hcnt : (Ws.filter fun a => decide (a.card = 3 ∧ x ∈ a)).length = c) :
    wantS K (20 + c) Ws.toFinset B := by
  classical
  unfold wantS
  rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨cB, A, List.mem_toFinset.mpr hA, cA, x, hxA, hxB, ?_⟩
  rw [filter_toFinset_card nd]
  simpa using hcnt

theorem wantS_four {n K : ℕ} {S : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (cB : B.card = 4) : wantS K 4 S B := by
  unfold wantS
  rw [if_pos rfl]
  exact cB

end E19C

private abbrev c3lN := E19B.Tree.node

private abbrev c3lZ := E19B.Tree.leaf

private abbrev c3lU := E19B.unpack 12 11

set_option maxRecDepth 100000 in
private def c3lTLLLLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1d0998109e0d45d890d9d4c495504c2ea5d9508c065b98245bcb2a11884b6284ba78643250189a489809411285140c20a4098232007e069) c3lZ)
 (c3lU 0xe6cb0e480cea0c702ec8a70ea488246a241530eca86420f2a1226e1d950c8420f1a24dc3b2a190841d3428b976532410838609370ec6a4820c809122add90c9442078c245d33aa19083c9148a89675423106a0289809441220c20a4098251007e108) c3lZ)
 (c3lU 0x7614307626527478357856654353241120b897645231069a909811421140c40a2059028807e028) (c3lN c3lZ
 (c3lU 0x313821b030aab4123ba31a2baa18891905d33c1a920847f444ab9762345108b4289821441211182a409105084a007e049) c3lZ))
 (c3lU 0x302c3894009baab1b2a38a343292192091855c33a29180a64c82ab8674523014c79032cf70684a2098a2129dae10d4841312443c35d21a9082610c8968ba3425104c21894110c0a088a068254032007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe48e2ccb0c840c86eac686a26a4241441221109090c10a4092070248807e00a) c3lZ)
 (c3lU 0xe0a6c08c4eed0c8aca286cae284a62641811421240c40a2068251018807e009) c3lZ)
 (c3lU 0xcb04ee08ca6aca108e2ce84ec6828664421712eca86402c0650ae25d950c84180ca0cbd4321a90834b18897a68534210626291811421140a088a064058807e088) (c3lN c3lZ
 (c3lU 0x13b1c2b1280b23ab231a8aa21198854bc32a1188497884b79863542019083118112210c0c20a8294060858407e049) c3lZ)))
 (c3lU 0xec260ac40cea8284e6cca92304a84a626130cf48a06424f2112619e91440c89dc214c33d22881193b841b687a4530212788916d0f48a02644ed10ada1e914048c9da20d4c3b2a19009bf342a987654321037e683530eca842604bcc0aa61d950840c97980d4bb5a281908bc244a967854213017648552cf0a842062ec9061e5ad14c0845e0a45b4bc2a09180bb142b6978541203176283821511240c40b081a007e207) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe60cac62eeca2ace686ea8c4a82862418094112210c0c40a1092078007e009) c3lZ)
 (c3lU 0x8ad0c024e0cae68c6a6e8f064a6248a421530ec8a6420f32122e61d950c841e622455c3b2a118841c304ab867542310504489809421240c40a2051038207e088) c3lZ)
 (c3lU 0xca0c4a70ec4a0ae28eca8a6e2846862156d0ea84602e39812ade1914c481c6b0154c33aa1900b8b588a9867453201710b09730ec86a402e05422a259d50c84193a825c4b3a2988132c501b87965342105aa91172f0c8a46209dd212e1a5d50c4813c2414bd4321a9082af188a897654321051c3098214112851408c062058207e188) (c3lN c3lZ
 (c3lU 0x1d181854dc99591d91d661c9148c50c84299e24c950424e22254c3b2a1908466244a89764532108cc289441221109090c20a4091070207e069) c3lZ))
 (c3lU 0xb20139b288312abb210b9b2918a2183d4c321a810ab08887a98654302151f104f530ca86024a3e206ea1d91480c581b015d43b229009b03601a7b694520315ee2854f6d28a4026bdc506e29a54d08417886434dc52290982890c269b8a452103512183841489220b088a061054007e148) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa6cae64cca246a82ca6828c48642014212111090c0c40a2091088878007e00a) c3lZ)
 (c3lU 0xc2e4ec28c46e0c48aa2e6a486628a1570ec864a211f4a12a2d9d50c8423d0a45bd34219288473144b8967452310888189809483241110c40b028a062007e089) c3lZ)
 (c3lU 0xc846caeea4c86c2a4aec26a842814ed12a80642e2e1129da251408c5c44215b3c4aa1810b8b448b6789452031710885821511240c40b086821a007e088) (c3lN c3lZ
 (c3lU 0xc2ae2d0c0a2e4e4ae68ec8668a4864214092211110c0c10a4092038807e009) c3lZ))))
 (c3lU 0x14185c421d901915d8d51a50a15d4c88d0c842a619d14c840aee0254c33a2989015dc02a98674531022b9803530eca8642056e412a61d950c480adc8154c3b2a190815a4c8a98765431202b2989530eca8642056530aa1a5d14c8408c2445c3cb2291880f1484b87964521301e290570f2c8a620439d206a19e514c840a922454b3c2a190811e444a967854312023c88534d0ea86420498a1269a1d50c4809314153cc32a19080cb188a8976542310102309512eca8426020460aa59e150c8404d86454b3c2a11880900c4a96785421301201854111210c0c40a2068207e2e7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcac830e0cea84d0e86f0a6462844a621809441211120c10a4062038807e009) c3lZ)
 (c3lU 0xca0ae2c0ad0e84ca8c86f084e682646421530ec8a64210a9222a61d950c841b22244d3c321a908428288a986745321079e491809421211140c40a2038807e088) c3lZ)
 (c3lU 0x81550146747650653793182654224633210a9876543210666991530eca86420cd130a9e25914c841b0a44543cb229188362484a89674532106cc891350ec8a4620d78a12629d950c841860c44c53b2a1188330184a89764532104e4191411241121088c40a2068207e128) (c3lN c3lZ
 (c3lU 0x189c1951950194c619cdd508514cc8842a5e18d148064baa14bd4311a28845c18498a672435108b2289809221141090c2091064058207e069) c3lZ))
 (c3lU 0x7641623705726150715352645321443087a6954321056b0890f4d2a86240ad610ae9e5914c841582445d3cb2291882a8484ba796452130550905156cea86420afcc122ad9d50c4815f98143d4daa190825f0c487a9b5431204be185821441302c82a4052029007e128) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe2c0ca80ace6c8a8cec868a642644214412111090a0c10a2094060838207e00a) c3lZ)
 (c3lU 0x328342080b3932a2c39b4391918a29a104d43b1a2900c4e4c29a87634521089c983811421289140c08a4049032007e049) c3lZ)
 (c3lU 0x5762046577683156546852874314332210a896743251063f089512ce8a6402dfda0ae61d90c9441e124254bc329a108322288a97685342106aa491811441120a408a060838207e0a8) (c3lN c3lZ
 (c3lU 0x13312ab1b80a33931baa0aa1a18904d3c32192884a728497a864352109323114112091210c0c40a2098468207e049) c3lZ)))
 (c3lU 0x9d8410e585dcd6151996460e611d550c8482a61d950c0850346254c3b2a1900a068c2a987654321040d18350f2ca846208ea212a1e595084c11d441543cb2a1081a3a88198a76452310373089314ec8a42606e610a629d914840cdcc20d44bb2a1188232504a8976542130464a05512eca842068c9406a61d950c84111a6254c3b2a18902234c2a987654310244698372f0ca846207a1212e5e195084c0f42415cbc32a10819e8481b986754231013a889730cea8426027510ae619d50840c4ea20cd43b2a19081d82849a8765431203b0505350eca86204760a061e699148c404c86243cd32290980990c2879a6452103132183811421240c4069032007e367) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x33b2831aaa3022b2b1909a20991045d3b21a9084c3304b679854230198c189809505241090c20a829104c032007e04a) c3lZ)
 (c3lU 0x28b012983a91a0b0a9322190b229853cdc2291884444847ab98543210888611811409302c82a405202a01c007e049) c3lZ)
 (c3lU 0x19e0504121d55d181219dce1194c8d4c8482de618d50841d5284543db1aa1083a948898a6754321074a291411209120c408a058834007e068) (c3lN c3lZ
 (c3lU 0x3103b20b2a432a39a9b4212a8a19910854bc321a900c9a542a9786435210934a838092111210c0c2091064058807e049) c3lZ))
 (c3lU 0xecca810ec24a8cb06eaec50a8682646421512ce8a4620cb4e22a259d148c05941c1544b3a29188328381a9876542301666685530eca84620cccd06269d8d50841929844d43b22990831e28898a765432105b2311409241121090c40a2098807e108) (c3lN (c3lN c3lZ
 (c3lU 0x3828b0212b2ac3a2341bab9b2191b08905cbc31aa10848bc04b97685432108f88894212110c0c40a2091068250807e049) c3lZ)
 (c3lU 0xc4ae8c402c6c8eae4a8a8e6826a6241530eca86402fcf012a61d950c085f9e0154c3b2a1188284844a987654213050908534f0c8a4620f8ca1269e191484c1f19414bd432a11883e318497a865421307c6305441221110c20a4098269007e108) (c3lN c3lZ
 (c3lU 0xc44cace2ce8aca704e68a62886241811409221140c20a4098871007e009) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLLLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x181c55d16010d9d899520994c90c4c94426e9d8d148065ce2154c3b11aa084968449b87625431093c489411221140c20a1090864038207e069) c3lZ)
 (c3lU 0x7362406570563678136544583214523120a78963452106c109152f0ca8460304950ade6190d4841e22245c53b22918840f304a89765324104f6289809421240c4092058231007e0a8) c3lZ)
 (c3lU 0x7526076156584736545842463841332210a89675324106bf089530cea84602c71a0aa619d508c418e340d5c3b1a12882a0284ab768352410696489811421140a088a064039007e0a8) (c3lN c3lZ
 (c3lU 0x1c18541951595a60dd9d0d51d0c8c48842a25d8d094424ac824dc5312a188471184a89765243108b02894211110c0c08a4092061058207e069) c3lZ))
 (c3lU 0x1c185406194e14d994dd5d25d4d090d08482a25d950c84148621544bb2a190828fc41a987653421052909130f6c864a20a4d2129da24d49041492224533ca2990828c24867a8935241050a289409221140c40a107021a007e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc42cca404cac8a8aea8268642618212091110c0c40a1098868252007e00a) c3lZ)
 (c3lU 0x184105dd9081891498519494d0d44c25e2990c944231a42353c49a920845624479b683452018bc291883421209140c10a407021a007e069) c3lZ)
 (c3lU 0x4267678140345786546482867551332210a89673524105b5089730eca84620c9da0ae61d8d50841a92445d3c31a920835d284ba867352410698489821411140a088c062038207e0a8) (c3lN c3lZ
 (c3lU 0x56036565256737614574142342130a987653241090ec098214112090c0a4099068252007e029) c3lZ)))
 (c3lU 0x650576832547168308746684786532432112098a7654321040cc91314eca86042815912629d950c80502b215cc3b29a108200608b98765432103fac09730eca862407f580ae61d950c408fe300dc4bb21a9081fb488a89765432103e2909512eca862407c520aa61d94d0840842245cc3b2291880f7444b98764521301ee885512eca86042828d12a25d950c805051a144d3b2a118820930489a76542130412605134eca84206820c062a59cd50840b79244dc33aa11880d02449b8675421301a04852f70ca8462081c6125ee195084c1038c14c5b3aa11880fb14498b675421301f6285821441211182a4052007e327) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4f0cae4c60a8e62acca82a68846241809421211140c10a208c068218807e00a) c3lZ)
 (c3lU 0x70654064372617536635176732532151240a879645231087b109441221090c20a0894078007e028) c3lZ)
 (c3lU 0xe306c0c2a6eacd06a4c8ef4b09284a48621530eca86420e5f10aa61d950c841cb620d4bc321a908366848b79863425106cc88952f0ca84620b2c912de61914c841658a4543db2299082b30c8978b6542310566189441209120c10a2094070207e108) (c3lN c3lZ
 (c3lU 0x2b3830a8329b2ba143aa133992189a0905d4bb2192884a2504b9a6742351092228982144121118294089062050807e049) c3lZ))
 (c3lU 0x2ba303b12ab1b0438a229bb229091a19085bcb41aa1082c244898a674352106262918411110a0c20a0864058807e048) (c3lN (c3lN c3lZ
 (c3lU 0x206377656150476264356154431230a987653421090b8112211090c0c20a4098268851007e029) c3lZ)
 (c3lU 0x158159009d55d19950dd21c8c50c8c842a1e590d4841ee24453c4b2a11883974849a86743502176c491370ec8a4602bac91226d9d148c05600a2544bb2299082b10c8a8976453210552189885421211140c40a2070207e0e8) (c3lN c3lZ
 (c3lU 0xcaad02ea0cf108cce68e8a68264644218094412110a0c20a4051038807e009) c3lZ))))
 (c3lU 0x5086417038674468735654758674353212210b986745321034d811730ce8a4620697012e619d1484c0d2e015cc33a290819a4c01a98674532012c3489530ce8a604258690a6a1d9148c40d1d024d43b2290981a3a029a87645210334540352ed0a68420686122a5da114c84084c2254bb4229890109842b8a6754231024ca09714cea8426049940ae25d950c840b22445bcc32a19080b0484b7986543120160904f712ca84620494a11ee2595084c09294145cb3aa19080c42448b967543120188485241120c208c061038207e2a7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x63620536675147353574514243120a978654231097a509811421209140c40a2098469007e029) c3lZ)
 (c3lU 0x322ba8843b202438b3b19434129899291a054c3b2a190843a3c0a9876543201736705530eca86420e68e06a5e19148c42111a154c3b2a11884222c2b98765423107e439152f0ca86420fc8712a61d950c842018e153c4b21a908409188b79864325108123092f70ca86420a445229ee19148c41488a24bc5b2299082910c8a78b6542310522189883411221140c08a4092007e1c8) c3lZ)
 (c3lU 0x31bb932c3a89339b2a20acb21298a18453b4aa18812af8487986a4530214d308512ed48a42069a2106de9a550c04957a245c4b5229900a69444b796a4520134d088316ed2a86042bd8909ee1a514c4097a920d3db4aa1900af6144a8b694530125ea283821509240c40b046101a007e148) (c3lN c3lZ
 (c3lU 0x23ab01ab23b12bb28b21891aa19084d3c31a1288490284a897635241090a3098094411110a0c20a4098269007e049) c3lZ))
 (c3lU 0x40657708612045668435654743221335120a89765432105c381152ed0a86420ad2122e25d94c9041702825c3cb1a92082df48497a684523105b8289409241120c408a058231007e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4684e668cca4c2aca282a64818114093030a0c20a4098869054007e00a) c3lZ)
 (c3lU 0x1b030ab142ba392bb1b2a10a29a18854c3b2a19084796049b8764351028f0c03152ec8a6421134c122a5d8d5048227181453cb2299084762848a7965431208ea505885411221140a409104a038207e0c9) c3lZ)
 (c3lU 0x32b8328b82a4132c21b29a32392091990854bc31a29083d1488a96783542106c88918094111210c0c20a4038807e048) (c3lN c3lZ
 (c3lU 0xb32b38c2a231b82c38c321a2991891054bc3229900c8f2c2a978645321091e5838412111090a0c20a8891064007e049) c3lZ)))
 (c3lU 0x2076106537043867248676358872454531210a9876452310405109530ec8a426080a20aa61d914840d01440d4c33a29188202844a9867452130405085530ce8a420680a106e61d9508c41012425cc3b2a1098202482b9876542103404903730cea84620809112e619d5084c1012215cc33aa1081a02441ab876542310488609570eca84260910c0aae1d950840d22180dcc3b2a118823e284b987654213047c505730eca842068f8a06e619d508c411f1225cc33aa109823e242b986754210347c483811441220c20a4039007e2a7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe60cea8f02cacd08e8a62a84466421811441209120a4090862049038207e00a) c3lZ)
 (c3lU 0x602735176250246564563514432130a98763542018a58112091210c0c20a4098468251007e029) c3lZ)
 (c3lU 0x3b3830ac03229b24293ab922b1ba11899085d43b1aa1083b8604ba876354120770c05750ec6a8204edd806e299d4d0841dc2825c533a9a0903b8502b8a6753410276ea03530ec6a8420d3ca12a61d8d50481a794154c339aa108344244a9867354120688485512eca68420d10612a25d94d0481a20c1544b3a9a10834f144a896753412069e2858114212411829208c061007e1c8) (c3lN c3lZ
 (c3lU 0x9d809941915059d9511d5054cc48c2a25d94d084235284544bb29920848e5048a79653241094e509821411241088c4098468232007e069) c3lZ))
 (c3lU 0xea8ca04d0c902aeae470ceca862646842152ed0a64820cf2112e61d8d508419ea445cc339a29082c54489a786435210546511841211120c08a204c038207e088) (c3lN (c3lN c3lZ
 (c3lU 0xce6220e4caf0c8ca4a8ece6a846864218092410909108a062054038807e009) c3lZ)
 (c3lU 0x20d45a0d49ca1d026059d0d9499510c42a1e5914c80601a42543cb2a18813f24817a8964523017ee508f730c8a6240f98a09e2a59508c05fb8c23cdc32a18903e6182a8796543210500189885441221110c20a4068207e0e8) (c3lN c3lZ
 (c3lU 0x1899481a14dd9d50594dd0d054508c2ea5d914c8425a18445bcb2299084b3288ba78643521089c491811409283120c40a2098834007e069) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLLL : E19B.Tree :=
  c3lN c3lTLLLLL (c3lU 0xa02f0c40c6a0c8e30ca8f2ac53086a8642641750ec8a6042282912ea1d914c804505215d43b22990809fa418b96745321015b411350eca846202b28126a1d95084c0565014d43b2a10818aba0189b67453210155209136ce8a62402aa40a2a59d50c84054c22454b3aa18900a98428a967543102151083714d28a642029d112e29a514c48053a2154c3b2298108a62c4a987645320114c58516f2ca86420294a222de5950c8405214245bcb2a18900a42829b867453210146489370ce8a624028c90a6e19d14c40851120b3cd5aa11880860c4679ab54213010c185821140c40b0262029007e307) c3lTLLLLR

set_option maxRecDepth 100000 in
private def c3lTLLLRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x5811ca0158dd951915ca0d950c84c842a61d8d490425c28254c3b2a11884514449a786524310918489811421241108c4092061038207e069) c3lZ)
 (c3lU 0x219d515814c99e19501905e151c884d04c82a61d950c84207461545bb22918840a304a79864523107e25914f30c8a6421004b12a1e59148c42011614c3d31a290840b288897b645231081e50936f0ca86420d04922ade194c9041459224c3db21a9083140c8b87a6432510688189809441210c20a8294032007e168) c3lZ)
 (c3lU 0x15e05990580dca021d90951d158c90d4c482a619d508c41699c45c4b3a29180ad4382ab8763452106a061134f0ca684209fca22ae1d8d490417a1424dc339a29082d6248b798635421056e311811421140c40a2098228807e0e8) (c3lN c3lZ
 (c3lU 0x17641606436257465437325542130b97865423108ec5098094110c0c20a4098468232007e029) c3lZ))
 (c3lU 0x1e1155e185149980dca1d15950c4c8c9042a61d9508c053eaa254c3b2a190827c542a8b763542104f6a114f70c6a48209e9412e25d9508c4136a2243dd32a190826618897b864523104c4289221109090c2094064058207e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6ccac4cae8ae286ca2a488642618114092210c0c20a4098868251007e00a) c3lZ)
 (c3lU 0x38312833994328a31229bb128a1aa190854c339a1288459a04a89763425108ab2098211110c0a1088862054038207e049) c3lZ)
 (c3lU 0xa08ce0ea8d0c40d0e24c8a668ea26464821530eca86420b9250aa259d4c9041a2c225d43b2a19083c060897a68435210758291841421110a088a064058207e088) (c3lN c3lZ
 (c3lU 0x9d199d1595cc14dd1d149450cc4882a619d4d040a32120dc4bb29a009464181a98765431028921838115092410a0c40a8492061007e069) c3lZ)))
 (c3lU 0x3a9a2b3a93c02b1bba9a341a130a1190854bc32a19081cf888a978654231039f109730ec8a642073d422e61d9148c40e7a824dc3b2a19009b82489b876542301370489370eca864022805226e1d9508c04500a255bc32299008a00c8ab786452301140189885421240c4092070207e147) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa2ec02e4ca0e2908e4ca664c88a6241841421109090c089206105822c007e00a) c3lZ)
 (c3lU 0x329b83b2a283b0a1c31a3ab2a18a1191085d343a299083cf488ab86754321079e611821441090c08a4052038807e048) c3lZ)
 (c3lU 0x286506a84ceaec2ca8330ecca428660f14d2a86042a06109e29a550840d40420dd434aa1900a81444ba86954201350088356ed2a86402a04912adda550804d40120c3db4aa1810a8114287b69542103500283821441308d04a4062019007e108) (c3lN c3lZ
 (c3lU 0x3a301b0ba81b4243b2a1a33aa899211085cbc32a118848c4849a867235410940609811441221088c20a4051038207e049) c3lZ))
 (c3lU 0xaec6ae902c0ca4d06e4c6b0e86824642816f30c6a4820c55412de258d508418a2443dd432992082ae30498a674523105e0289421211108c408a058234007e088) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe6caac2cc4a6ca24a86488261841411221088c20a8491064058230807e00b) c3lZ)
 (c3lU 0x18049c5e1195c9911cd9a24d50d4d48482a61d950c8063a62154c3b2a1908473c41a9876543210905809441211120c20a4091070248807e069) c3lZ)
 (c3lU 0xc8c0f086b0e4702e4cca8e8ca626a44821350ec8a4602e4d50a6a1d9148c41c9aa0c3d4b29920831e18497a6834251069a2898094412110a094062059007e088) (c3lN c3lZ
 (c3lU 0xc202ceca4ce8aa31246ce68a864648218094212110c0c40a2091068807e009) c3lZ))))
 (c3lU 0x1bb32a203293839b2b3a992ba1892189054c3b2a1098179c02a98765421032f3803530ce8a42604e0c0aa619d14840c9c180d4b43aa1098168282a96875421032d05034f0d28a42605a050a9e1a514840cb40a0d3b44aa10981380c2a7689542103270183491241120c40b088a007e147) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x11b240bb282c1ba229bc1932a0b191084d3c329a100cbd544a9876345210978a85512ec8a46212e1412a61d9508c4245a22544bb12a1884ba18498a76435210898289811409221140c4092061058207e0c9) c3lZ)
 (c3lU 0x5763761505745466452843741223310987a65432108711090f52ca862410da20a1ea5950c40a1b440cc53b2a1810b7484298a765430126e908352f0c8a406303520aa5e1914804e06a40c5cbb2a1018bec3028b9765420137d8603811441220c88a4052039007e128) c3lZ)
 (c3lU 0x2838b328843b23ab234a99411ab91a18a1054c3b2a1908379a82a89675432016f1503530ec684a20dda212a25d9508c41b916454c3b2a190836d2c2b978635421068851172ed06a8420a4c9229e6194d0841488c453b4c21a9082a40c8a97865423106ce1898112410a0c20a8294060807e148) (c3lN c3lZ
 (c3lU 0x33831b902b2312b29b92a29218a1885bcb42a1900c864489a7684352108f24918215052110c0c0894062038207e049) c3lZ))
 (c3lU 0xcaea8cca102e80e306a8c30ca68248664412f16c864a20b61212a61d950c8055b1c154c3b2a19082b5381978a645230159c6850f56c8a6420b5c621e2e994c90416b0c23b5cc22990828514867b98452310548289883409221140c10a401a007e108) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x765662506541655641243432130879a652340198e3098092111410a0c20a4098268451007e02a) c3lZ)
 (c3lU 0x21a8bb10433a3a993232a10b2a198854c3b29a10847260879a864352018e0611885441221110a4092048838207e049) c3lZ)
 (c3lU 0x60715057406572384655734764242313210a98763542107a5809530ec6a8240f4b00aa61d8d50409e8e00d4bc32a190833e884a978654312067d10572ed0a68420cf9112e5da14d04819f22154c3b1aa1083c9304a9876354120792605530ec68a420b80a12a61d8d14481701415cc339aa1082e0244b98673541205c04854212110c0c10a2094038207e1a8) (c3lN c3lZ
 (c3lU 0xc2830c2b9133829332891a218a184bd432a18904a490297a8654310294920374f0c8a624129180ae9e1914c40a52300bcb5d1a28904a40c2796ba345102948183889411120a109407084c02a007e0c9) c3lZ)))
 (c3lU 0x3193a3b28ba1289b41928bab2190aa1900544bb2a190822e888a897654231045d109512eca842608ba20ae61d950c841172445cc3b2a118822e484b987654213045c905883421240c40a2078007e0c7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4c02e0cea8ca8e6c4ae6a268648421809411221140c4092089060838207e00a) c3lZ)
 (c3lU 0x391b32b02ba23a8c3b129a320a91899044d3b2a118844c9049a876425310897089811441120c20a4098250829007e049) c3lZ)
 (c3lU 0xc393402b9030aa3a933b28a118a19854c3b2299083b5c08a98764521306f1805530ec8a4206de3006ae5a114c085b512155cb422980936a24179b865430216d4304f370ca86024da86065ee18d50841d3864355cc2290982dd0c26ab984521035ba183421289140d08a408a061007e148) (c3lN c3lZ
 (c3lU 0x61274645817608715625764543231320b879634520194b60570f2c68a403292c062699d0d48424e982453b4a9218845d24487a962543108ba3098091410a0c20a4098251029007e0a9) c3lZ))
 (c3lU 0x1d855d5919014a1d5ca14d9914cd084c842a619cd508419cc245cbc3229908313288b9867453210540491409221140c40a108a038807e068) (c3lN (c3lN c3lZ
 (c3lU 0x2735560561527745574614624331098a67543210921211841409120d02a2089064038807e029) c3lZ)
 (c3lU 0x58637081650367287366546274514242310a9876543201801885530ec684a20f1a112e61d950c841b122454bc31a92083fb284b9786542310698489411221140c40a0892038207e0a8) (c3lN c3lZ
 (c3lU 0x62a4e0d024b0c8a2c6a8ec8a462861821411241188c08a9094032007e009) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLLRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x10caea08cf06e4cc2a6aec628442861172eca648032e4c12ade58d490425c9424dc3b2a19084a6248a9876542310906489809421241182c40a8492031007e089) c3lZ)
 (c3lU 0x6578615573606257146754324343210a897654320185d809512eca860430bb00aa25d950840e16e00d44bb229908333844a8976453120667085152ec8a4620f90a122a5d91484c1f21413cd432a118841118479a86542130822305421211140c40a2099068207e128) c3lZ)
 (c3lU 0x3b2a38b2b02b9943aa3229b124091a190854c3b29a108362888b98673524106c488956f0ca864209eca226de19148c418594255bb42a190830b2489b7684523104f64894412090a0c20a1094038207e0c8) (c3lN c3lZ
 (c3lU 0x207647656510263536547513314420789b64352018ea3112091210c0c10a8494062058807e029) c3lZ))
 (c3lU 0xcb0a4c20d0e4ac10ae6a82eea68284668414f12c8a6420ac92129e25914c4815924154c3b2a1810ab1384a9876543201562705530eca86420ac0e06a1e594d0085579a2543cb29a100aaf34289a7645321055c609134ec8a6240ab8c0a269d914c40956980c53cb2a19082a12848a79654312054250514f2ca86204a7ca066a1d914c8412e9224d43b22989025d24287a964532105583090f52c8a6240ab060a1ea5914c409558c0cc53b2a190828614498a7654312050c285883411241120c40a2019007e288) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x366562506541463561254432130978a62534019883098092111210c0c20a4098268451007e02a) c3lZ)
 (c3lU 0x15981c4c15d0e10dd9511cd9048d48842a5e190c944233b02543cb2192884684849a6783452108b2489811421209140a408a051038207e069) c3lZ)
 (c3lU 0xe2acaec8ae0c49108e6d04ca866482642152ed06a4820f1a112e61d950c841b1a445cbc32291883ac284b98675423105f8489411241120c40a088a038207e088) (c3lN c3lZ
 (c3lU 0x6ccac6ea6cae0c850e8a4284a4862152f0ca846211ec912de61914c8423d8a45c3d322990847e0c8978a65423108fc189885441209120c10a2094070207e089) c3lZ)))
 (c3lU 0x473615706232587349654774362514310a978654321043b11152f0ca84620876212e25d914c8410b2845c4bb229188216504b8976452103424a03174eca86402814c222e9d9508c050298245d3b2a1098206302ab7864530123d431156f0c8a06247a8612e25d91484c0ee8c15d43b22990809c148ba876452310138289885421240c4092058207e1a7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x7656065205626454652143413320ab687425310986509841485211120c20b0288864019007e02a) c3lZ)
 (c3lU 0x6eca8eacca862c4eca690ca4e248226401530eca864030eb10aa61d950c8421d620d3c4b2a118843c844b7986543210878891411221140c08a4092078007e088) c3lZ)
 (c3lU 0xb3aa0c211b3a902132ba89a12a1b188543cb22990839a484a8796453120734905152ec6a8204e149222a5d9148c054e922454bb229018a9d24289a7653410270a291134eca84602a74512269d95080c54e8a154c3b2a19082750c4a98765431204ea185883441221110c20a4070207e148) (c3lN c3lZ
 (c3lU 0x7021665064564837453767524533211208a976452310937109841221090c20a1098260854007e029) c3lZ))
 (c3lU 0xe8b0a0e2c810c6eca84eaca6c44266842152f0ca84620c1a212a5da1148c415d42254bc329a108323288a976853421061a4918114412209408a060838207e088) (c3lN (c3lN c3lZ
 (c3lU 0x145d85a09d9116021d911c9508d4c4c82a25d9148c4244c8254c3b1aa100c5b4c2b97864253108d88898114210c0c40a2068250831007e069) c3lZ)
 (c3lU 0x42ecc88c0f0a2cf02b06f0ea86a684624152f0ca84620f9e522a25d950c805f34a1544bb2a19083e694198a765432107cb2114f30c8a6420cde122a25d950c805f19a1544bb2a19083e3341b7a864532106f6291821409140c10a4098832007e108) (c3lN c3lZ
 (c3lU 0x33a82b1a2b030aa923b29909a2091854c3b29a1084ac60887a965423109323098094412110a0a4098468252007e049) c3lZ))))
 (c3lU 0x7061575839745508614349136863574321220a9876543120371309530eca864206e260aa61d950c840dbcc0c54bb2299081ba9048a976453120375205152ec8a62046e6406a1e5950c840dd442543cb2a18901ba882a879654310237310350f2ca684205a5222a5a1d14c84061a4254b43a298900c34828a9763542102d2611350cea8642030cc126a19d50c4806198154c3b2a19009b21c4a98765430213643850f52ca864206846221ea59508c40c30c243d4b2a109818618287a965421032f43030f4d2a846202605121e9a55084c04c0a13c354a291880980c4786a9452130130185821441090c82a4052007e327) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6305460651642564643514522331079a8643251097a609821441211108c90a4052038407e029) c3lZ)
 (c3lU 0x14d9501a15ca1e54c4dd1960c910588c842a25d950c841ef9c4544bb2a11883e0382a89765423017c0703512eca864210b4d22a25d9508c42171a1544bb2a1180c2e34189a7645321083e611350eca68420f94a22a619d14c841de9244c53b1aa108415188a89675432106b0291811421209140c40a2098807e168) c3lZ)
 (c3lU 0xb192b8312028b33a990ba2a920a19854c3b229908385c08a9876452130709805530ec8a4206e13006ae1a51480c5b512155c34a29009b6a24178b964520316d4304f172c8a4026da86065ee190d48417886434dd42a10982630c269ba85421034c6183421289140d08a208c061007e148) (c3lN c3lZ
 (c3lU 0x10b222bc0b4329818babb212a319891054bc3229900c532c2a97864532108a6583841221109090c20a8891064007e049) c3lZ))
 (c3lU 0x5102ecac028ae0ca8690e528cae862a6441530cea86402c11a0aa619d50c84181b40dc4bb2a11883022c8b8976543210602589530eca86402c00b0a69e18d148417f94455c3b1a12882fe2849a76834521052649156ed06a4820b2c9125ea190d4841590c453b449a29082860c8b8697342510518189811421283140a088a064007e188) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xec0ce86c62cc4a8ea64a822a4861821441211184c10a0868252034007e00a) c3lZ)
 (c3lU 0x62703460615785668452547354132132087b964532108ee309821441283110a1094062048807e029) c3lZ)
 (c3lU 0x308123ab93030ba3420aba292a11899854b43a9a0813b5488a97864532105d490952f0c8a6240ba920a6a19cd50409da9844d43b2a19082ea3049a8765431205d46050f4d2a84620ad45121e9a55084c15a8a13c354a291882b50c4786a945213056a185821441303090c82a4052007e148) (c3lN c3lZ
 (c3lU 0xc208ce4acac906ece870e4aa84662421809421141090c40a2061058807e009) c3lZ)))
 (c3lU 0x476576854364177523653624473513122100a98674532104a7809530ce8a624094f00aa619d14c40929e00d44b3a29188252904a89674521304a5205512ce8a420694a406a1e58d1484128a4454bc322990824f484a978645312049e90552f0c8a620493d206a5da1148c412822254bb4229098250442a97684521034a0883421141090c40a2078007e1a7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc48ee068c08ec4c2acea62a684a6241883409211140c10a4092062018807e00a) c3lZ)
 (c3lU 0x311bbab12813238aa2b18aa21909854c3b219280c52884b798635241089a3098412110a0c08a2098468254007e049) c3lZ)
 (c3lU 0x99955c2190991e0c650a0c95d9054cc842a619d50c841d01c254c33aa19083a1382a9867543210776689530cea86420ef0d0a6a1d8d49041dc1824d3c31a12883832849a7683425107684894f30c86a420dd86229e6190c9441d80c253cb421a90835e148a79684325106762898094111210c0c20a4098207e168) (c3lN c3lZ
 (c3lU 0x2bc2b2032b83c28b3239ab1a20991909054c3b2a19084aa344a9876543201950685152ce48a621280c126a19c94d0423412244d3b2a190845c18489a675432108de2898094412110a0c20a4098251007e0c9) c3lZ))
 (c3lU 0x2839cb2823b0c1bc2a32a439c2b2091909054c3b1a1288348a04a9786542310619109512ec8a4602a64d0a2a59cd14841a31845d433aa118834424498a76453210682311841221090c20a0898254007e0c8) (c3lN (c3lN c3lZ
 (c3lU 0x260ac28ea4064ee4cc2ea4ca86826170f2c86a4211e922269e18d490064912244db3a9a10845614876b98352410888289883411241108c40a207021a007e089) c3lZ)
 (c3lU 0x60187025760594648748538436542331120b879645320182318570f2c8a6421046306de6194d08420aa845bcc322990831e448987b6435210754191809411240c2094068832007e0a8) (c3lN c3lZ
 (c3lU 0x264a4c10ea28cea2e68cac8a462861821409241182c10a8494032007e009) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLLR : E19B.Tree :=
  c3lN c3lTLLLRL (c3lU 0x38ab239ab402b4391b2a1c313c29a219090854c3b22918811bc04a9876452130237805530ec8a620446b006a619d50c8408cc8254c33aa1890119902a968735421023091152f0c8a6420459212a5e1914c4808b24154bb4229188117444a976845213022e885370eca68420360c226a19d14c840459824d433a2989008b3029b78653421020251134f0c8a64203d8a1269e1914c4807b1414533ca2990810b2448a679453120216485421141090c40a2038207e247) c3lTLLLRR

set_option maxRecDepth 100000 in
private def c3lTLLL : E19B.Tree :=
  c3lN c3lTLLLL (c3lU 0x119cd6195021d50999685e0d0e5e6108c48c842a61d950c8402f60454c3b2a118805ec04a98765421300bd80552f0ca842061ba522a5e1950480c374a254bc32a081186e942a98765432100db211530eca846201b6412a61d95084c036c8154c3b2a108186c901a9876543210027091530eca8462004e112a61d95084c009c2154c3b2a0190843388a9876543021086709530eca8640210ce0aa61d9504c80299a454c3b2a1890053344a98765432100a6685174ec8a64201acc222e9d9148c403598245d3b22909806b3028ba764521030d460316f2ca86420170a222de59508c402e14245bcb2a109805c2829b876543210070491370eca846200e09126e1d95084c01c1214d43b2a190804d1889a87654231009a309350eca8426013460a6a1d950c8400a8a44d43b2a11880151449a87654213002a285421140c40a2098207e466) c3lTLLLR

set_option maxRecDepth 100000 in
private def c3lTLLRLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8eacac1048e4e6e4868ca46ca28621883411221140c08a4092038407e009) c3lZ)
 (c3lU 0x423381ac302418bab92329a9b138a99120854c33a299083d2448a9876354210840611350ec6a4821070c126a1d94c90420394254c33a299083cc248a986745231068e489809421241110c40a2038207e0c8) c3lZ)
 (c3lU 0x389b023393293b9c229a343429aa1188905c4b3a9a1083054488ab764352106ac611809441110c20a405882a007e048) (c3lN c3lZ
 (c3lU 0x1327487275610715623655624143309b7863452108c651156f0c6a48211e8a125e9a10d48423d0a453b4c1a29084560c8a79685324018bc1898114213030c0c82a0892064007e0a9) c3lZ))
 (c3lU 0x1c18541058a1d95189cd15a6054c90cd4482a61d950c84135e2154c3b2a190826ac41a98674352104e50914cf126a48209b5111a9e24d490413292244db3a1a90825d14876a893524104c2289441221108c10a407021a007e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe64e40aececac2aa6ca284628861811421241182c40a8492049030807e00a) c3lZ)
 (c3lU 0x13312809b2a33bb11a3aa8a1a18904d3c322990845228897a865432108a4311441221109090c20a4098468207e049) c3lZ)
 (c3lU 0x1d851d195501a1c9d1a48e1914cc944c842a5da0d50841dfc245cbc32299083aa288b98675432105f2491409241120c40a108a038807e068) (c3lN c3lZ
 (c3lU 0x9902195959d0d65cc6189d0514cc8482a61d950c84256261544bb2a1908461184a978642351088e189809441221090c20a4068251007e069) c3lZ)))
 (c3lU 0x19d50a18940d59605d1519a08d04d0c482a61d950c804e960454c3b2a11809d2c04a98765421033a380352f0ca84260742522a5e195048c0e84a254c3b2a19081ca908a9876542310395209530eca8426072e40aa619d14c8406cc2454c33a291880d9844a98674521031b5083370eca864026c49226e1d9508c04d89224d43b2299008a61489a87645230114c289421140c40a2098470207e1e7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x993b8ab132384322b29ab221909904dc339a2900cc1c829b8673452019819034212090c0c10a408a068250831007e04a) c3lZ)
 (c3lU 0xcb0e4042ce80cb0f04ea6908ce68266a42134f0c6a84210a6222a61d94d0841e842455c3b2a11884203049b87635241064c489809441220c10a4052038207e088) c3lZ)
 (c3lU 0x1595d901cd9195c818d1dd894904c4c82a5e1914c84182242454bb1a2810b873088a9764532106646090f4d286a420ac45221e9a5508c41480a23cb541aa1082b10c8786a94523104d61898114413050a0c82a4052007e0e8) (c3lN c3lZ
 (c3lU 0x1d4c915da0145d915590dd885908cc8426a1d914c8424f4825cc3b2a1908462642ba8764523108d6889821441090a4091062050838207e069) c3lZ))
 (c3lU 0xe0c2ab0e8ac030ca8a6c8f2708c86426441530cea86420bae50aa619d50c841754a0d44b3a9920830c8449a7685432105b0491750cea84620aa8912a61d950c805880e14bd3421a90830f148b986754231050c189841421110d02a088a064007e108) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x84c6caac06eca48a26c42886418095052110a0c20a829106084c034007e00b) c3lZ)
 (c3lU 0x1b8b2b3932c31903ab233a1a291a08905cbc3229908480c04b98675342108fe889421241090c40a1092068250807e049) c3lZ)
 (c3lU 0xcacae6a10e48eca8906c32ec4a82462461350ec6a8420e0d8226a1d914c841ea9644d43b2299083d72c28a796534210788510f50d268a420b349221ea594c90418e8c2433d4a1a9082c40c8876a94325104e41898214092110c0a8294062007e108) (c3lN c3lZ
 (c3lU 0xc2042e8a8f026e6ae8d0caea846c64218092111210c0c2091064038807e009) c3lZ))))
 (c3lU 0x621785615752380654714565363443210b76895430122e78116ed12a806245cf012a61d95084c0b960154c3b229900971a08a98764523012e3409530ec8a42065c2806a25d914c804acc84544bb229180959904a89764521032b520370d2ea860244d0a22e1a5d500c489a1425b44baa1809161188b68975403122c23091410a0c40a2098268407e1a7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x610675367657374255437452321410ab976534210968311809421283140c10a2064058807e029) c3lZ)
 (c3lU 0xce4604ececa8ac2ac84e86aa2862461152eca862410de20a2a5d950c40a1bc40d44bb229018b75842a89764520136eb083316eca840630cd40a62dd950804e19a80cd3c32a1018be92829a7865420137d2503811421240c4098869032007e108) c3lZ)
 (c3lU 0x46658410586744078567318647313252320a87b63542105229114f16c6a4820b61212a25d9148c05b59c1544bb22918836a381a78965423016d2684f516c864a20da0a11ee618d49041b39223c55b1a290834118868b97534210518291883411209120c20a401c007e128) (c3lN c3lZ
 (c3lU 0x131ba03b2838b3229abbb2a0aa1199084d43b229908494904a987654231088d089821441110a4089062050838207e049) c3lZ))
 (c3lU 0x10195c1a1c480d1995161cd1909c8c54c482a1e5950c84162e0454bb42a19082c4848b8976532410586a09421241108c408a068231007e068) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2ecaa0cf0846e4c8aae66c48286421441211121088c20a4090889038207e00a) c3lZ)
 (c3lU 0x507130674057425627454736642132310a97683524108d7089421211140c08a408a051038207e029) c3lZ)
 (c3lU 0x54768705466078145474653683513232210a98674325107a140952ed08a4620f3a1126a1d94d0841a31844dbc321a9082e02889b876452310758509811221140c40a084a038207e0a8) (c3lN c3lZ
 (c3lU 0x842c0a46c4ea88cee86aac62864218114091210c0c20a4098871007e009) c3lZ)))
 (c3lU 0x1808dc1d51909d9cd954aa0c660d908550c842a259d50c80513462544b3aa1810a268c2a89765423103dd109512eca842607ba20aa25d950c408f0440d44b3aa1188156844a89675421302ad085730cea86402899312e619d50c085132615cc3b2a11881ee484b98765421303dc905730eca86204781206e619d508c40ab2225cc33aa1098156442a987654321045a511530eca846208b0a12a61d95084c1161415c4bb2a190822d188b8976542310458309712eca842608b060aa61d950c840a306454c3b2a11881450c4a987654213028a185811421240c40a2068207e2e7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1724717652025641656234513430ba87632450198a289821483241110c40b0289062050807e02a) c3lZ)
 (c3lU 0x18ba130329328830a131a1289a9a04bc5d2a19084480c8796ba4523108901894093050a0c84a109405202c007e049) c3lZ)
 (c3lU 0xae2cca4210ec80d06aeac84a6e4686824152f0c86a420ec3022a61d950c805711a14d433a2918834224489b7653421074c2912091210c0c40a2098251007e088) (c3lN c3lZ
 (c3lU 0x1c58195141a0dc99d190dd149094c4c842a61d9490c4251a2254bc32a190849f284a98765342108ca4894412091110a0c10a4092038207e069) c3lZ))
 (c3lU 0xc24eec820f08a08f06cca6cae4a866424152f0c68a420cdf022a61d950c805381a154c3b2a190827034179a863542105de2912091210c0c20a4098851007e088) (c3lN (c3lN c3lZ
 (c3lU 0x23b2ab032a312b0abaa30919a1098544bb1a128848e904a897645230191b1098414110a0c08a2098468234007e049) c3lZ)
 (c3lU 0x18ca191a015cd15205cd960c91d4508c482e1e5950c841f34a254bc32a1180bf794298a765423107ed2094f30c8a4620cee112a25d950c841fa1a14bdc3229908296148b7a864523106f8289821411140c08a4098232007e0e8) (c3lN c3lZ
 (c3lU 0x3909b3b2903928a2ab21aa32190984d43b2a1900cb2a08a98765432108a7091821209140c40a1098868252007e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLRLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x64377105466256547354512243310a7986534210935091809441120c82a2094061038807e029) c3lZ)
 (c3lU 0x145d9d961419e0d1c9995260d0890c4c842a61d950c0861662254c3b2a1900c2cc42a9876543210857809530eca862410af00aa61d950c40a15600d4c3b29a108361844a98765341206c308572f0c6a8420d85112e5e18d50481b0a2154c3b1a2908406304a987634512080c60572f0c86a421018a12e5e190d44820314154c3b2a1908349244a9876543120692485441211120c20a4091038207e1e8) c3lZ)
 (c3lU 0x302c200ba82b122b413c329a39b189219084d43b2a1908356308a79864532106b8311441221090c20a0894058807e048) (c3lN c3lZ
 (c3lU 0xc0e6a0a2e0ae4cac8ca4ec862848466214211110c0c08a2094061038807e009) c3lZ))
 (c3lU 0xc5d99595d06010da06551d19cd148c4882a61d950c8414f541544b3aa1180a9da819a876452310539409530eca86420a68b0a6a1d950c8414b1445d433a2918829324498a76453210522311821241090c40a8290862007e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x312302b229a0312b22a8ba10999054c33a9a1084c3304a7689543210986189809485221110c10b028a05402c007e04a) c3lZ)
 (c3lU 0x6ce308c0c2ab08ece8b30e68a82446641730eca8642119190ae61d950c84231b20dd43b229188466444ab8672345108ba289821441303090a4091062050807e089) c3lZ)
 (c3lU 0x6546571860584277537265873414323210a97863452106c291152f0c684a20f19212a5da0d14841b1a24454b3a192883b83049a876452310784509411241121088c40a2038207e0a8) (c3lN c3lZ
 (c3lU 0x76504364650632651456412435213087a965342109303118214112090c0a4098868252007e029) c3lZ)))
 (c3lU 0x8a2d0ec2ae6b00a4ec2a8cec864686421530eca8642086b022a61d9508c410d60254c3b2a1098219c02a9876543201431211530eca84602862412a61d950840d0bc80d4c3b2299008de848a98764523011bd08916f2ca86420828a222de59508c41051425d3c32a18091f6188ba7865403123ec309421140c40a2098268407e187) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x642cca40a48ac86caac28864261821209141090c40a1098868252007e00a) c3lZ)
 (c3lU 0x6570654581754673685415743624313120a876943521087e8918094411110a0c20a4078007e028) c3lZ)
 (c3lU 0x8a2e2eca0ca8ea64ac8f504c726c448621530eca86420e6f10aa61d950c841cd620d3c4b2a118833f844b798654321067e8912f70ca86420a4c5229ee19148c41498a24bc5b2299082930c8a78b6542310526189411221140c08a4092070207e108) (c3lN c3lZ
 (c3lU 0x2ca0ec408caec490e86ce6a86a4264218114092210c0c20a4051038807e009) c3lZ))
 (c3lU 0x1c1459960190955d0da1c991160d0c8c84426a19d508c41925024d3c31aa1082df2889b7865423105fc50934ed06a8420a589226dda1148c415c1224c53b21a90832118898a6753421061e2918111410a0c20a0898264007e0e8) (c3lN (c3lN c3lZ
 (c3lU 0x4c6ee408acc2aace86aca286824618094210c0c40a2098268831007e009) c3lZ)
 (c3lU 0x14441520dd421c991960dd1d909908c8c42629d9508c41eb3244c53b229180bd564298a764523107aac83350ec6a8420f2d822a5da10d484161224453cb29a10835f2889a86735421069a4918214092110c094062038807e0e8) (c3lN c3lZ
 (c3lU 0x3882989b2932b0aa9b311a210a054b43a9a010cb1608ba768543102956c03821441303090a4098468852007e049) c3lZ))))
 (c3lU 0x8064507315635067287546642746531324210a9867543210361809530cea862406c300aa619d50c408d7e00d4c3b2299081ab904a987645312035720572f0c8a6420461222a5a1d14c84078a4254b43a298900f1482a976853421034e89152cf08a642065d112a59e114c480cba214d43b2a19080d53049a8765431201aa60534d0e8a642068ca1269a1d14c480d19414d3b42a190819d2449a76854312033a4854111410a0c20a4038207e227) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x19540c9c94145989d1158c508d90c42e9e190d48065ea445d43b29a1084aa448ba876345210966311841411289120c08a2064058207e069) c3lZ)
 (c3lU 0x30267657486506437985146843214532120ab876452310847191570ec8a640309230aa5e190d48420b44454c3b29a1083b48489b876543201864985174ec6a8420fe86226e9d8d49042050c24dc3b2299082ae0c89a78635241054c189809441220c10a4068252007e128) c3lZ)
 (c3lU 0xec6aae902c08cad084e4acb068428642616f30c684a20d754129e2d8d50841a7a44543db1a920837c48498a675423105da289409211120c208c058234007e088) (c3lN c3lZ
 (c3lU 0x3230a8311b3aa3a29aa3a909a19084d3c321928849828497a8643251090a309411241121088c40a2099068207e049) c3lZ))
 (c3lU 0xb039ac28413b040a3ab1b292a31221990844d5b29a0812f2e0489ab65340125e5c04f16d46a8204bc7806a5a1cd148417860254b439a28902f0c02a96873451025df803350cea86420bc28126a19d50c481785014d433aa18812efa018967a5342105dd08912cf4a68240bba10aade194d084176b0255bc329a0902ed602ab7865341025d8c0370f4ca86420a31212e1e9950c4814624145d3b1a290828c3048ba76345120518605241110a208c052049038207e248) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe0c84e4c62c4ca8ca662aa824861809411220c40a1098268852034007e00a) c3lZ)
 (c3lU 0xc4e308c0c2ad0aee8ac528b0a82646641730eca864211f990ae61d950c8423eb20dd43b22918847c444b98674235108a8289821441303090a1094062050807e089) c3lZ)
 (c3lU 0x61872015646707254764545845332130a98765432107a7303512eca84062dd240aa25d950804db7c80c53cb229180b748848a7964521036df10374ed08a6420f51822a61d914c409bd300c3d4b2a19083ad18887a9654210361c303821441090a4098468852007e128) (c3lN c3lZ
 (c3lU 0xb303a0b2c32a228c9bb2b9aa191909054c3b2a1900caa4c2a98765432109549838094412110a0c20a4068851007e049) c3lZ)))
 (c3lU 0x5076106584503867263477436472583421210a978654231043f10952f0ca8426087e20aa5e1950840d0fc40d4bc322918811a844a978645213023508552f0c8a420646a106e61d9148c410fa825cc3b22909821f502b987645210343ea03730eca84620469112e61d95084c08d2215cc3b2a108191a4419a876542310478609350eca842608f0c0a6a1d950840d1e180dd3c322918823c284ba78645213047850574f0c8a42068f0a066e1d9508c41239224dc3b2a10982472429b87654210348e483811421240c4092039007e2a7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe22ec4e4ca084cca284a8686a261883441211120c20a4091070248807e00a) c3lZ)
 (c3lU 0x19d581c49c114e0d199511c95048d4c842a5e190c944228b0254c3b291a0844c304a9678425310894489811441221108a408a051038207e069) c3lZ)
 (c3lU 0xace0ac4ca80aec62c48a4ec6246868216cf308a6402ee9212dda6114804dde240dbb44aa1900ba4444b67895420137428836d12ea86024e04622da25d14c049bf8c0d3cb42a19083ae148b68795430126da2838116091410a0c20a4058407e108) (c3lN c3lZ
 (c3lU 0x381233132a3142b28baa3a89a0999054c33a29900cab982a97865432109551118094410a0c20a8294061058807e049) c3lZ))
 (c3lU 0x30ba83a1c0321439b2a43993b1aa9a1090854bc31a128833e484a976834521067c891152cea68420c80c222a5d94c9041901824d43b22918833c2849a867453210678491421241111088c40a2038207e0c8) (c3lN (c3lN c3lZ
 (c3lU 0x7586265607350541865476324132314209a8763542108eb289350ec68a4211da50a269d948d0424a4824d433a2990844b8448ab67245310922289821441110c08a4098249032007e0a9) c3lZ)
 (c3lU 0x322b40b88131bc043b2232a43a99298a19054c3b2a1900c0e542b79863542106ec8916f12c8a6421034d12e25d9148c42061a1545bb22918840b304987a634521081451130f6c8a4621024a12ae1d8d508414692455bc32192882d7244b7a863524105fc289809441211182c2094032007e148) (c3lN c3lZ
 (c3lU 0x32a331b8832a3a292b219209a989054bc32291884b2284a7986542310964309809441221110c20a4098469007e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLRL : E19B.Tree :=
  c3lN c3lTLLRLL (c3lU 0x70ecca8ce0a8501128e2ac64aa86c2846421530ec8a4620387012a61d91484c070e01544bb2291880e0904a89764521301c1205512ec8a620437e406a619d14c8406d1c454c33a298108d9384a98674532011b2705530ec8a6042378d12a61d914c8046f1a145cb3a1a9080d83089a8674532101a2609350ce8a6240344c0a6a19d14c40867980cdbc329a1080ad2889a78645321012450934f0c8a6240248a0a299e514c840591224533ca298900b224298a76345210196311512eca84620304612a25d95084c0608c1544b3aa11880dc144a89675421301b8285421141090c40a2098207e307) c3lTLLRLR

set_option maxRecDepth 100000 in
private def c3lTLLRRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe08ac6c30e60864eca850aec4268a4c21356eca864032ef10ae25d948d0424fa224c5bb29a1084ba184a8b763254108b8289409211140c10a4092062058207e089) c3lZ)
 (c3lU 0x1941945c5421d89d94e1d91610c88d050c82a5e19148c41f7aa454bc32a1900bff542b8a7654321084ea116f30c8a6420d79122e1e5914c842089a25cc3b229188410342a9b7654231080c60912f4ca84621028a12e61d9508c4133122545bb2a1908321148a7b864325105be289809411241182c2094032007e168) c3lZ)
 (c3lU 0x338a4180bb2a3b03c09ba32b2a1a9912090544b39a128835b904a79685423106b5089712ec6a8420d29222e259cd148414ba244bdc32a1908295188b7a8654231061a309841411120c08a205822c007e0c8) (c3lN c3lZ
 (c3lU 0x29bc2830b83a3322a2b3239a0919190854bc322990848a844ba87635241092aa098214412109108c062050838207e049) c3lZ))
 (c3lU 0x60475073565087127567634645212342310a986753241050540972ed06a84209cd122ea1d9508c413d9424d3b422990826e248ba7685423104f44898411110a0c20a0864038207e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc602ccac70e8aae68acea824684421809411221140c4092089060858207e00a) c3lZ)
 (c3lU 0x1409d99412195a105d9521d4904c8c4c82269d9508c422e48254c3b29a10845b34289b672435108b42898114410a0c20a4098250831007e069) c3lZ)
 (c3lU 0x76148601725826084614735745353243120a7968352410783089811421140c40a085902a007e028) (c3lN c3lZ
 (c3lU 0x13021b31938a9231ab8a9a12a084dbc32291884ae6049b67854310295ec038214113030c0a9094062058407e049) c3lZ)))
 (c3lU 0x726518673585645647305834438764312210a98765432013d5289530eca860427aa50a5ee1950c840f4c824bdc32a18901e990297b865431023d120334f0c8a64027aa31269e1914c084f54613cc5b2299081e9884798b64531203d3104f316c8a62047a22061ea5950c840d0c2443d4b2a190818684487a9654312030d0855136c8a6420799212a26d914c480f3241455cb2a19081e63048ab965431203cc604f370c8a4620254511e6e191484c04a8a14bc5b2a11880950c4978b654213012a185821440c82a4052031007e2a7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc4ea0ec6ca10e28c46ac828a6486241821441109090c089106205822c007e00a) c3lZ)
 (c3lU 0xea8cc0e2a0ace66f0ae86cca866248442152d0e8a6420d6e212a5a1d14c481adc414d33c21a90835b8449a6784351206b7085730cea86420d6d412e619d50c481ada815d3b41a290835b444ba7683451206b6885370eca68420d6cc126e1d94d0481ad98155bc31aa10835b284ab7863541206b6505811421240c4092049038207e188) c3lZ)
 (c3lU 0x206377426074557646451573514312308a976542031727205152eca84026e4e406a1e59148c41cac42543cb229018b94882a879645201372910372f0ca84062c6920ae5e1950804d8d240cd433aa1018a783029a8675420134f06038114210c0c40a8859032007e128) (c3lN c3lZ
 (c3lU 0x2bc31038b3832a312a9bb2a189a1a11084dbc32a1900c78c429b7865432108f1883441221110c08a4092049038807e049) c3lZ))
 (c3lU 0xa0ec48102ecca80aec70c6aec8428664421530ec68a420c7f012a61d8d144818fe0154c3b1a288131ec019a78654321063b40934f0ca86240c7680a6a1d8d144098c2a24d43b1a2809318542a897654321062aa09512eca86240c5540aa25d950c40989a80d4c3b1a2908311444a98763451206228850f52c8a6420a346121ea5914c481468c14c53b2a190828714498a7654312050e2852211110c0c2094061058207e208) (c3lN (c3lN c3lZ
 (c3lU 0x16724716657624064339568435352120a98765432108f7885530eca864211eb106a61d9508c423fc225c533922988454144a9687452310886189441221110c08a4092070249007e0a9) c3lZ)
 (c3lU 0x339c312831aab8b323c39218a2a1890544bb2a1900be0c04a89765430217c1805512eca84206f7f006a619d50c8419442254c33aa1890328842a986754310265b083152ec8a4620b9c9122a5d91484c17392144d33aa11882d114489a675421305a2285421211140c40a2099070207e148) (c3lN c3lZ
 (c3lU 0xa2a0c4e0a6e88ca8e6cec848c4626421809441221090c20a4051038807e009) c3lZ))))
 (c3lU 0x1941205c1948e11d581c8e1d4d11d94c9044826a19d148c40c75024d433a2909818ea029a86745210331b403512ec8a64022ee612a25d914c0845dcc14c533a2918818c90498a67452130319205314ce8a420662e405ea6194d0840c544444d3b22990818988489a76453120313105750eca846204f9812ea1d95084c09f3014dc33a299080b62449b86745312016c485316eca8642031c61262dd950c480638c143db4aa118812c14487b695421302582858410a0a2098261054007e267) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1cc81580ca1c55949d1a0d59059150c842e61d8d508425c18254bc329a1084b8284a9876543210942489809441211120c20a4091038207e069) c3lZ)
 (c3lU 0x1838903aa0b2c31a248bab32c11b229909055c3b2a1900c1e8c2ab87654321083d183530ec8a6420e0a1226e1d914c8060f2614dc3b22990841e4c1b9876543210704891809421240c40a2068851007e0c8) c3lZ)
 (c3lU 0x86721105746046562747853843735423120a78964532015ed8854f12c8a6420bdb106e1e58d14841a5a445c4b39aa1082c944878b96345210556311411221108c20a406881c007e0a8) (c3lN c3lZ
 (c3lU 0x233282b1a313ab8ab321891aa19084d3c31a128848e284a897635241090c3098094411110a0c20a4098268407e049) c3lZ))
 (c3lU 0x59c91e18614d995021c955a50d50c8c482a619d508c0569a6154c33aa11882d34c1b8796542310598909811421140c40a2071028807e068) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc66ceac6ac4882c824a42a861809421283140c40b048a061058807e00a) c3lZ)
 (c3lU 0x133b40a80bb1aa38342a3a99228991a104d43b1aa100c754c29a8763542108ea983821441289110c08a4049032007e049) c3lZ)
 (c3lU 0x32a2b40bb03a2943a9b392c1b20a19190854c3b1a2908362488a9786352410680909530ce6a8420cf9122a619cd49041e32224d43b2291883ce2849a8674523107884894112091210c0c40a2038207e0c8) (c3lN c3lZ
 (c3lU 0xace0c2a0ca8ace890e6cca6e862464421821441283110a108c062050807e009) c3lZ)))
 (c3lU 0x192158c055e0160d1d499d19610dc884d084269e19148c4118c424d3c32290982318829a876452310379089350ec8a42606f210a2a5d950c80511322454bb2a1810a22642a9876542310486c09530eca8426090d80aa61d950840d21300dbcc32a11881f5484b79865421303ea905712cea84620411112e259d5084c08222144d3b21a90820030889b765432103ca609136eca86240794c0a6a19cd148406c12445cb3aa11880d12448b9675421301a2485811441220a4052038207e267) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xacae2880e6acaea6cce82486c64421441221109090c20a4091048838207e00a) c3lZ)
 (c3lU 0x158189115d8098d915d94c490cd4481a9e24d490422292244db3a1a900c4514876a89432510892289885441221108c10a407021a007e069) c3lZ)
 (c3lU 0xcae0ca2a10c26eb028cd048c6e44862684152f0c6a8420deca22a5da0d50841d492453cc329a1083a9188a79685342106f62918114212411889208c060807e088) (c3lN c3lZ
 (c3lU 0xae08caace808acca6e68c24686424170f4ca684211f9222de2994c9042322424d343aa118845f24498a7635421094a291885411209140c20a407021a007e089) c3lZ))
 (c3lU 0x10a4eec8a0e82c08c6f0ca6ec4a2866424152f0c68a420cef022a61d950c805379a14d433aa118833a24479a863542105e02912091210c0c20a4098251007e088) (c3lN (c3lN c3lZ
 (c3lU 0x195c819501158d909dd9150c484d4826de1950c8063f1445d43b2a1188474284b98765423018ae189841421305090c82a0892064007e069) c3lZ)
 (c3lU 0x9c59159dd41a0920918de0dd94d504c842a61d950c80601e2154bc32a1188340844b9876543210680891411221140c08a4092038207e068) (c3lN c3lZ
 (c3lU 0x230bb3a9b831232aa342b992918a11884d5bb2a1900cb4c429ab76543210969883409211140c10a4092062038807e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLRRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2cca04acce4a6850eace8486a6822114f6c6a48212eca125ead94d08425d8c45c3d3229900c840c8978a6542301908189883441209120c10a2094068407e089) c3lZ)
 (c3lU 0x18811c59da15591da0a4d21d48d50c4c842a25d9508c4216a6454c3b2a118842f4c2a987654230185e98350f2ca684210a9222e25d8d14841e3a2454bc32a1908415288a879654321069a191809421211140c40a2068807e0e8) c3lZ)
 (c3lU 0x3a3301ab811b38c32a1c22ba2bb0a9921085cbc32a11883654849a876534210504611350ce684a20c98c1269e18d14841a39444d3c31a12883542849a7683452106b6491811441121088c20a4038207e0c8) (c3lN c3lZ
 (c3lU 0x95cd58185589550dd59051890cc429e5a1148c064cc224dbb41a2908462248ab8674325108f2489811421140d04a088a064038207e069) c3lZ))
 (c3lU 0x3831ac0328a32b9322ac123a39b21099098543cb2a19082bac04a879654312057580550f2ca86204ae7006a19e514c8415a4225433ca298902b4842a8976543210570a09512eca86240ae140aa1e5950c84151a42543cb2a18902a3482a879654310254090314f2ca86420a98a1229e5950c481531414c3d32a190825e0c4987a65431204bc185411241120c408a068231007e1c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc4e0e2a0cae6caac88e46286a864421441221111088c10a4092060838207e00a) c3lZ)
 (c3lU 0x1d54119d9501e18518d6150c4d08c8842a5e190d480634aa15c4bb122988467504a79863254108b8309841211121088c2091064058207e069) c3lZ)
 (c3lU 0x40726460765186584377345826451332120a987634251079540952f0ca84620c76212a25d9148c41bf1a4544bb229180b7d3428a97635421079261136ed068a420b0c9226e19d508c418a1224c53b229908368188a89674532105e82918112210c0c20a0898254007e128) (c3lN c3lZ
 (c3lU 0x8aac0ca864ae8ceaa4ed026c4486212f50ca86421190522dea19148c42320a24bc532299084640c8b78a65423108c8189885411221140c08a4092070207e089) c3lZ)))
 (c3lU 0x1941cd00c985e214519d9e5452611cc50c9482a1e5914c84117a42543cb22989022f482a987654321045c781530eca86042560e12a61d950c804ac1c154c3b2a1908157381a98765432103c2691530eca860427bcd12a61d950c804f79a1455bb2a190822d3088ab76543210458609156eca862408b0c0a2add950c40915980cc53b229810a042c498a76453201408584f712c8a462078ca11ee2591484c0f19413dc4b2298811d72818b976354210274491172ec8a462024c9122e5d91484c0499214d43b2a1810a041c49a876543201408384f172ca8462078c611e2e595084c0f18c13c5cb2a18811d718189b76534210274291136eca8462024c51226dd95084c0498a154c3b2a118808a0c4a9876542130114185883441221110c20a4007e3e7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x205677326765615563134542143089a76432510989209821441090c10a4098268450832007e02a) c3lZ)
 (c3lU 0xeb08c0ca8c50b0a2ea6d0d042e626464281530eca860430ef112a61d950c8061de2154c3b2a190843bc41a9876543210883809530eca8624110700aa61d950c40a20e00d44bb2a190843d844a897654312087b085512eca862050f6106e1e5914c8421ea225c3cb22989043d442b879645310287a883421211140c40a2091078007e188) c3lZ)
 (c3lU 0x185c421d5259501d18d949e1d9088d14c842a61d950c841d126454c3b2a190839e4c4a987654321073e9854f12c8a6420d8d222a1e59508c419f242543b4a9a10833f448a79683524106cc889350ec8a4620dd8a12629d950c8418e8c4544bb2299082b40c8a98675423105281894112091210c0c40a2068207e168) (c3lN c3lZ
 (c3lU 0x1d5819c550219d95d950dcd5104c8c8842e5e194c904233a4254c33aa11884a14449a8672534108ce4898114412090a0c20a4051038207e069) c3lZ))
 (c3lU 0x140d9dc1a0519501590a1d149d8c4908cc4269e1914c8058baa254c3b2a190831654297b86432510646a094d2f0a64820c491121ee994d0841798c44c5b3a1a90825e14876a893425104f22892411090a0c1094062058207e0e8) (c3lN (c3lN c3lZ
 (c3lU 0x3928323b2ba1b32409ca3a90a299909054c3b2a19084874c4a987654321091098572f0c684a21201212a5da0d094424122254c3b229188489184a97863245108961898114092210c0c20a4068251007e0c9) c3lZ)
 (c3lU 0x60751458750784267636458653234212310a97865432017e188552f0ca86420fc3106a61d8d14841dfc2454bc31aa1083eb288b9786543210696491409221140c40a1092038807e0a8) (c3lN c3lZ
 (c3lU 0xb30813a3b11b3a940a1a91aa2a18854c3b229908473244a98764531208e64854f30c68a4211cc5129e618d14482398a1543cb29a1084730c4a87965341208e6185883421211140c40a2091070207e0c9) c3lZ))))
 (c3lU 0x1805e00521d9624d0164e1dd499d94890cc842a61d950c0849e4c254c3b2a190093c982a9876543210279303530eca8462071a412a61d95084c0e348154c3b2a10819c69019a78645231038510934f0c8a426070a20a69e1914840ce1440dcc33a29188140604b9867452130280c05730ce8a4206501806a61d950c840e02a254c3b2a18901c0542a9876543102380a83530ce8a6420635412a619d14c480c6a8154c33a2988118d501a967854321017a88952cf0a862402f510aa59e150c4085ea20c3d4b2291880c918487a964521301923050f52c8a4206324605e29a5148c40710a23c534a290980e214278a694521031c42838114410a094062059007e367) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa4caa62424caa28ca4c862c8686401883421211140c40a2091078007e009) c3lZ)
 (c3lU 0x5604368178647353266572857421435210a9876543201868c8550f2c864a21059212a61d94c90415d222454bb1a29084163089a786354210574491811409221140a4052038207e0a8) c3lZ)
 (c3lU 0x63056847262407416657275315243310b9768452301714c0974cf0a86240e2580a69e1950c409c42a254c33a29908300504b8967453102602a0370ed2a84620c1d112e1da514c481852214c533a299082af148a89675432104d02898114413050a094062058207e128) (c3lN c3lZ
 (c3lU 0x1323a2c30bbac1842b1b3922a099891054bc32299084522c29a8675423108cc489841221109090c20a8291064007e049) c3lZ))
 (c3lU 0x2055818c8058d5d8851d589d108d450c226d9d50c085814814c533aa1081b00901a9b67453201610a09536ce8a6024c1d405ee5a114840d7a920cc5b3aa11882fa144a8b675420135fa2838215090c0c4098461032007e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1b23bb0b2bb12b3a29289a0921854c3b192a084c88848a976534201989089821441210c10a0898468252034007e04a) c3lZ)
 (c3lU 0x7025662637416572545633145412309b8763542108ea511809441090c20a4098268832007e029) c3lZ)
 (c3lU 0x650564837375816648657448531432221089a764523016e8c85134ec8a4620dd19066a1d8d50841e7b044c53b1aa1083bd5088a79653421076251182140924109094062038807e0a8) (c3lN c3lZ
 (c3lU 0x37610563574263576374524143210a89674532109522918094111410a0c20a4098270807e029) c3lZ)))
 (c3lU 0x476573865461475473645328752163212100a9876543021469889530eca864028d310aa61d950c8411a620d44bb22990825cc04a89764531204b9805512ec8a6204973006a259d14c84129422544b3a29890252842a89674531024a508350f2c86a42096d2229e259508c412aa4253c4b2a1098255482a78965421034aa903530cea68420945122e61d9508c4127a225cc3b2a109824f442b987654210349e883421211140c40a2078007e227) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x13323282311ba3322b8a1a9a90905c5339229884c31449b786432501982189885441221110c08a4092070249007e04a) c3lZ)
 (c3lU 0x392b3038983a2bb122b32a1a09a9190854b43a2918844a844ba6783524108a0889821441210a409105084a038207e049) c3lZ)
 (c3lU 0x80eca0ec688f0070e2cc8a70a8e264a4421712cea86402b9e50ae259d50c84173ca0dd43b2a19083bd60897a68435210754291841421110a088a064058807e088) (c3lN c3lZ
 (c3lU 0xc4ed02602ac0ae8b0e82c46ea82648641821441289110a4089062050807e009) c3lZ))
 (c3lU 0xe2c8cace10624a2e910c84c8a64a686241530cea86420aece12a619d508c055e1c145d3b2a1908351308ab9675324106a0609570eca6482099ca12ae19d50c8417992455c33a992082a5244b8a7643251069e309809441110c20a409822a007e108) (c3lN (c3lN c3lZ
 (c3lU 0x60e42e2c8c404a62e8a6eca8a842612111090a0c20a4099068854007e009) c3lZ)
 (c3lU 0x3293b2a8231bc3c0a32a32cc11a099189054bc32a1881418944a9786543012831285314ec6a842105a412629d8d504820b4814c53b1aa081415901a79863452106190894f30c68a240c3210aa61d950c4820a1a254c3b2a190841434289b764352107f6609136ec86a240fecc0a26dd90d4409f5980d4bdb1a290840a284a97b6345120814505530ec8a6420a94912a61d914c481529215bcc31aa1082b7144b798635412056e285811421140c40a2098231007e248) (c3lN c3lZ
 (c3lU 0x3ac0b01b283293b2b2a42391a118a11884d5bb2a1900cb7c42b987642531092a889409211140c10a4092062038207e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLLRR : E19B.Tree :=
  c3lN c3lTLLRRL (c3lU 0x65670812505147845726964538631743123209a786453021286c8934f0c8a640250d90a69e1914c840a1320d5bb42a1188141604ab768542130282c0556ed0a862045018066a1d914c8409e2644d43b22981093b4c49a87645320127698572d0e86a4204e9222e5a1d508c406ea425cb43aa10980dd482a967843521021089172ed08a46203b1112e5da11484c0762215cbb42290818e4441a968754302127e68952d0ea864024fcd0a6a19d50c8405b9824d433aa18900b73029a67845321027c48934cf08a62404f890a699e114c4089e920cbd3429a10809714887a695423101002890f4d2a84260200509e1aa4d148404b8643cb5422918808e0c4796a845213011c1858214113030c0a4052007e3a7) c3lTLLRRR

set_option maxRecDepth 100000 in
private def c3lTLLR : E19B.Tree :=
  c3lN c3lTLLRL (c3lU 0x870caf0eca86c864aca862a6e2cae4c8244201530eca864201eb022a61d9508c403d60254c3b2a109807ac02a98765421030f58034cf308a64201e622299e61148c403cc42533cc229098079882a67984521030f31034ed12a864201e61229da25508c403cc2253b44aa1098079842a76895421030f3083730ce8a64201e5822e619d148c403cb025cc33a29098079602b98674521030f2c03712eca864201e5422e25d9508c403ca825c4bb2a1098079502b89765421030f2a034412209408a078007e286) c3lTLLRR

set_option maxRecDepth 100000 in
private def c3lTLL : E19B.Tree :=
  c3lN c3lTLLL (c3lU 0x56731885416706524736576843a81293423210a987654132008f891530eca8624011f112a61d950c84023e2154c3b2a1908046c41a987654321008b811530eca84620117012a61d95084c022e0154c3b2a1081844c01b9876451320087191730ec8a624010e312e61d914c84021c6154bc32a1908042888a978654231008510952f0ca8426010a20aa5a1d14c84016c2454b43a2918802d844a968745213005b08552d0e8a42060aa106a5e19504c8021aa454bc32a1890043544a9786543210086a85730ec8a6420109422e61d9148c40212825cc3b229098042502b986754321005a891730cea846200b5112e619d5084c016a215cc33aa108182a4419b87654321006c491370eca846200d89126e1d95084c01b1215d43b22990800f148ba87645231001e289750ec8a426003c50a69e1950c840078644d3c32a118800f0c49a78654213001e185421240c4092070207e4a6) c3lTLLR

set_option maxRecDepth 100000 in
private def c3lTLRLLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xce8ac208ae4c86acae866244a8621809411120c82a2094064038807e009) c3lZ)
 (c3lU 0x1da0541158195150dda1d8a1d48cc9084c42a61d950c80611621544bb1a290833e848b897643251067c8896f30c68a42103c6229e6190c9442078c253dc322990834314897b86542310686289409221140c10a4092058207e0e8) c3lZ)
 (c3lU 0x70546601270387544376543752631254210a98765432104e7109530eca862409ce20aa5da150c841a542254bb42a189034a842b98764532106a8c09730ec8a6240d5180ae61d914c409a9b00dcbc321a908352484b97864351206a4905530eca86420d44c12a61d950c481a898154c33a9a10827b244a98675341204f6485811441220a408a051038207e1a8) (c3lN c3lZ
 (c3lU 0x62476306416242753756153254310a98764352108f05118114090a0c82a2094064038807e029) c3lZ))
 (c3lU 0x1419c821059d951a0d515ce1d58904cc8482a5e18d1484138e0454c3b2a19082704c4a98765432104de9854f12c684a209b9212e1a5cd1484136a245b4bc29920826c444968a75423104bc1892091210c0c20a4068251007e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x10f0cae6ca0c8ea26cca82468846241809421211140c10a408a068218807e00a) c3lZ)
 (c3lU 0xe22ae60e4ad0486c4ac8a48a6c8621883409241120a2094049038807e009) c3lZ)
 (c3lU 0x1c185415861d4d5c999491c64dd10c890c42a1e59148c41df44255c33aa11883a9244b8976452310592189441221090c20a0894071007e068) (c3lN c3lZ
 (c3lU 0x237665625071476543571544233109a876435210959409350ec86a2052b6806a5e194d08422944254bc329a081453881b89765342018c43098112410a0c40a8292061058407e0a9) c3lZ)))
 (c3lU 0x2c3a3b29182b93023b2ab21b21b98920904bb452288191438429768a4510232870836cf508a026450d20ad9ea114048ca1a40d4c3b2a1098131302a987654210326260350cf28a426030090aa19e514840c60120db44ba289180c0182b6897451203180303821511240c40a881a007e147) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc8e0caea6cc8e4eca90a8e4624a686421809421211140c40a2091078007e009) c3lZ)
 (c3lU 0x22bc1010abb84229343a9b42339b099a1084d3c31aa108428888a987653421079f091809441220c10a4052038807e048) c3lZ)
 (c3lU 0x40765785266550936186724654313243210a987654321071d30534d0e8a6420e25512a5e19508c05c52a15d433a99208359504b9768352410706889750eca68420998622ade194c9041508c25cc33a1a90828d1489b7683524105582898114090a0c2094064058207e128) (c3lN c3lZ
 (c3lU 0xae6c80acecacf02ac8eae68284466241314eca4682127a412a5e188d144244c424d43b229900c6054298b6724531093a289841421090c0891064058232007e089) c3lZ))
 (c3lU 0x5716467108764076538745563443232120a9786345210619811530eca86402a60d0a26dd8d094418598243d4b2192882d718479b863452105b8291221141088c20a4098251007e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8cc64cca06c4ac84a2628a6841821441305088c82a089106105202c007e00b) c3lZ)
 (c3lU 0xc2a8304e0e86c4e8e6cf02a4a86c6241421211141088c40a2070819007e009) c3lZ)
 (c3lU 0x2d0e608c2ac80ec8a8ea4e6ca4846621530eca86420e226066a1d95080c5eac814d43b2a1009bd7901a978645320172710952f0c8a6204e422066da1d14c049c7300bc54b29a10831818887a9654210362c3038414110a0a8892064058407e108) (c3lN c3lZ
 (c3lU 0xc2c0e64acf0866eae4c86aea86428421809221141090c2091064038807e009) c3lZ))))
 (c3lU 0x6507841527038176871654476264853243120b98765423102d7809730eca842605af00ae61d950840cb5e00cd433aa118816aa049a8675421302d5405350cea842065aa806629d9148c40b54824c53b22909816a90298a764521032d5202f712ca846204c8a11ee2595084c0991413dc4b2a10819322817b8695423102be488f70d2a8426057c909ee1a550840caf920bc5cb22918815f18478b964521302be304f172c8a420657c605e2da5148c40990a23c5b4a2909813214278b694521032642831210c0c20a4099061007e2a7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcaa08ec6c0c28ec4868ea284646a21730eca684212d5212e9e190d4086592415d43b29a100c6a444ba976534201972309841411285120c20a1064058207e089) c3lZ)
 (c3lU 0x65026538707166257654573412434310a8976543210864a09512eca862410cd40ade258d508060a2445bc4b229180bf9484b78964531207d2905530ce6a8042eb9122e619d508c41882224d43b2a1900c2c2887a896452301836509841485211120c2064038207e128) c3lZ)
 (c3lU 0x1581d91549d990d5d2604dda148508cc842a619d508c059b2615434b9a12883654849a78634521069051134f0c684a20d64a129e6190d48414d8c453cc3219288360184a86974532104e6191811441121088c20a4068207e0e8) (c3lN c3lZ
 (c3lU 0x15c5918dd9601d18918994dd0c8854c42a25d90c94424dc8245cd32a1188477184a8976254310884289441121090c08a2094061058207e069) c3lZ))
 (c3lU 0x3830ab133ac00a1b43a2b1cac212190a990544bb2a19082c0942a897654321057f283570cea86420ac8922e9da10c94415512254c33a299082bd1c4a896754231057c385714ec864a20acc61262d9d4d08415c0a45c533a192882b7144b98674523104ba189809441110d02a408a062007e148) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeac02ea0ec88cee68ca86826464a421809441211120c20a4091048838207e00a) c3lZ)
 (c3lU 0x32c2bb203392b2a0298b9339918a09a104d43b21a900c4d4c2a97b62435108b0189811421283140c08a4049032007e049) c3lZ)
 (c3lU 0x3830ab040a9ab09bc1bb2a423a9a192110854bc31aa1083cec04a978635412079d80552f0c6a8204f370066a1d94d0841e75024d43b29a0903cea029a87653410279b40350f2c86a420c3d212a1e590d448187a4154bc31aa1082a2444a9786354120544885152ec68a420c3cc122a5d8d14481879814d43b29a1082a22449a876534120544485221141090c10a4052038207e1c8) (c3lN c3lZ
 (c3lU 0x159d95d8d41d099854dd50490d0c84269e18d0944254142544bb229908497188a89765324108a43098094111410a0c20a4098268407e069) c3lZ)))
 (c3lU 0x3b29a3b2893b298b3b218aa993a0a1190054bc32a1908234888a978654231046910952f0ca842608d220ae61d914c8411a2845cc3b229188234504b9876452130468a05883421240c4092078007e0c7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x61713872546808754257652346413209a87645230198e985809421241090c40a2068250831007e02a) c3lZ)
 (c3lU 0x18c5d945e1498091a1d1558c95104cc82a61d8d5084224d41544b39aa100c48a819a78642351088f409841221090c20a8291064018807e069) c3lZ)
 (c3lU 0x51670271860651652754764524343310a987654321075d811730cea86042dcb00ae259d50804db6e00dcd33a29900b71504b9a674530126d8a03714ce86a240eb5122de5a114c80572a225bcb42298812e24419b8674531026d24835092210c0c4092061038407e128) (c3lN c3lZ
 (c3lU 0x32b20b8324391932baa42b98a192990854c3b2a190849b304a9786543210944509441221111088c10a4092038207e049) c3lZ))
 (c3lU 0x86365506742860931748234745341523210a9867542310654711530cea84620cbce12a619d508c41959c154c33aa1188335348a986754231066c685350ce68a420c80c226a1d8d09441921824d3c31a290829c2889a7863425105b650934ed068a420ba49229e6190d4841860c453cc321928831d184a7968435210660291811441121088c20a4098207e1a8) (c3lN (c3lN c3lZ
 (c3lU 0x159c18481a10d51599511cc9048cd4842a5e190c944246302543cb21928848b484a9678435210914489811441209120a408a051038207e069) c3lZ)
 (c3lU 0x308aba39c2012b344a12a3a992a1b1885bc4b2a11883f2484b78965421307e490534f0c8a4620f98a1269e191484c1f31413d44b2298813e728197a865423107cc3092f50ca84260f98609e2a5950c409f38c0d43cb2a11882810c4a8796542130502185883441221110c20a4069007e148) (c3lN c3lZ
 (c3lU 0x366306456526515364514221430a9768542103956483811421241184c40a8892071007e029) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRLLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3931b882b212b312b2a1a8a11a188543cb1aa100cbd888a7896345210931091809421240c82a1092054038807e049) c3lZ)
 (c3lU 0x19419d501961d054d951ca10c9c490cc8426a1d8d148420f98454c3b229908428288a98674532106a6491811409241120c40a2038807e068) c3lZ)
 (c3lU 0x1209c1c58d8e1d5160915da18d544d08842a5e194c9041a6c4254c33a192882b9844ab8765324106b8509811441220a089404a039007e068) (c3lN c3lZ
 (c3lU 0x8314032bb2a33c18a939a2b2299a110854b3c11a28847fa04b69873524108b0309221141090c2091088864058207e049) c3lZ))
 (c3lU 0x50873604718654063578435453641232120a9786345210537811530eca86420a6130a9e2590c94414aa425c3cb21a90829244887a96532410516309221141088c20a4068251007e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xae26ce8408ce84c8aea6c482a664212091110a0c08a109406204c038207e00a) c3lZ)
 (c3lU 0x603184765108547587646473542123320b98765432018c9305730eca8642118e606269d914c84230c825cc3b2a1900c621c289a762354108ba289821441090c82a4091062050807e0a9) c3lZ)
 (c3lU 0x380aa030aac3923ab18c13cab42193219085cc3b1aa1083c8c04b9876354120791805730ec6a8204f1f006a259d4d0841b3422544b3a9a090366842b879635421078c90970f2c6a8240f1920ae1e58d50409dfa40dcc3b1aa1082df284b98763541205be505712ec86a420b0c612e25d90d4481618c15cc3b1aa1082c60c4b987635412058c185421211140c10a408a068207e1c8) (c3lN c3lZ
 (c3lU 0x1238312818baa33b2a22b9a8b20918453cb21a9084522888a79645231090c5098094412110a0c2098468234007e049) c3lZ)))
 (c3lU 0x20eca0f0a6808b230eca6b04d0c684486c421530ec8a604284b112a61d914c8050962154c3b229908212c41a9876542310423809530eca8426084700aa61d950840d08e00d4c33aa1188192844a9867542130325085530cea8420664a106a5e19508c40eda4254bc32a10981db482a97865421033b6903712ec8a462044d112e25d91484c089a215c4bb2290819134418ab76543210410609156eca86240820c0a2add950c40904180c5bcb2a118820c2848b79654213041850516f2ca84206830a066e19d508c407e9224dc33aa10980fd2429b8675421031fa483411241120c40a2039007e307) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc402c0ac6eca8c6ae8c4a268846421809421241110c4092089060838207e00a) c3lZ)
 (c3lU 0x70465065465725716658235613713232140a987654321087f809530eca862410ff00aa61d950c40a1fe00d4c3b29a10843e884a987653412087d105530eca682050fa206e259cd508421f2225c4b39aa09043e442b896735410287c8834112210c0c40a1092078007e128) c3lZ)
 (c3lU 0x3821b030ab1b942b224a9b931baa90a190855c3b2a118837c284a8b764523106f8309441221110c20a4088868207e048) (c3lN c3lZ
 (c3lU 0x1c15198085d5e1119950cdd88c4950c842a61d948d0422644254c33a91a0846f844ba876325410944909811441220a408a060851038207e069) c3lZ))
 (c3lU 0x1591c1cd595d9821c51d50d914848d08c42a61d8d09441905025bcb41aa1082c544898a6743521062a2918411110a0c20a0864058207e068) (c3lN (c3lN c3lZ
 (c3lU 0x60237616487725725435651424331098a7654321090f2118094210c0c82a2091064038807e029) c3lZ)
 (c3lU 0x1c0919898d5d6059115c9e10d44d0c482a5e1950c409f0ca254bc32a18093e1942a98765432017bb209530eca86042f7640aa25d950c409efc80d4c33a2918832a844a986745213065508552ed08a4620dcc912a5da11484c1b992154c33aa11882d3144a98675421305a6285811421140c40a2098271007e168) (c3lN c3lZ
 (c3lU 0x2c0ca0acf08684ece68e8a484a626421809441221090c20a4091038807e009) c3lZ))))
 (c3lU 0xe0c2b00ca68ae6cc4930e6e68acae88464221530cea864206b7012a619d50c480d6e0154c33aa18811acc01a8967542310357209512cea842606ae40aa259d50c408d5480dcbc32a1908191488b87965423101e090970f2ca842603c120ae5da150c840a92245c3b4a2918811e444b876945213023c885350eca8642034cc126a1d950c480699814bd4321a90818a188a89764523101da309512ec8a42603b460a5e9a0d14840d08a4544b3aa1188109144a89675421302122854111410a0c20a4058207e287) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xaece0ac80ce2490ca8706e48286464a21730ec46a8212e1212e619c8d5042502224dc3b192a084b82849b867325410940489841421209110c10a2064038207e089) c3lZ)
 (c3lU 0xea6042ed00d0ea8c70ca8f0a868246a421530eca864030d9922269d950c8061ab2154c3b29a108429608a87964352107ec91150f2ca64821021212a61d94d084162a2454c3b2992082974449a78635421060c491821409211140a4052038207e108) c3lZ)
 (c3lU 0x3aa2313b3a102329abb3a29989289904d433a9a0812b18488a9675431024d7083714eca68024ac5222e69d950c04935a40c5cb3aa18812f8241a9b765430125f0303821509240c40a846101a007e0c8) (c3lN c3lZ
 (c3lU 0x264c8a4eeca20ca64ec2aac4828661750ce6a84031e8922629d8d490063d0c25b3cc21a900c440c8a7689432501888189821409285140d04a108c062007e089) c3lZ))
 (c3lU 0x65017624687157654069538734243123520a98675432015d6d05530cea86420ba9a06ea1d950c84174b045c4b3aa19082e72c4a98765432015c8585750ec8a4620b7ca1269da150c841599245d433aa11882c7244b986754231050a189841421283110a088a064007e128) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2e2ccac2aa6cc4aa468648821811441285120c20b088c061058207e00a) c3lZ)
 (c3lU 0x15815c9589c0d955199cd0508cd04829e25914c8423da424d43b22990844524498a765432108ae289885411241120c40a2070219007e069) c3lZ)
 (c3lU 0x428293a34312830ba2a33b2a0a1199884d3439aa0093d4608a98764532106dcc0974ed08a6240dcd80aa5e1950c409e9aa2544bb21a810bae508a98674532105c8a09712ec8a6204b9d406e1da5148c4171a225cb3c2a18902e6442a896754321059c28982144130509094062058207e148) (c3lN c3lZ
 (c3lU 0x3403b0ab2a23429babb42a1a0991910854bc31a2900ca9542a9786345210952a838092111410a0c2091064058807e049) c3lZ)))
 (c3lU 0x193c32c3810a32a339cb41a1413ab228990854c3b2a1188236884a987654213046d105530cea846208da112a619d5084c11b42154c33aa1908225388b897654310244c709712eca86024898e0aa61d950c841129a45c4b3aa1881226344b896754301244c685134eca86420918c22269d950c8412298244d3b2a189024530289a76543102488603530ec8a6420800a22a61d9508c40ff94254c3b2a10981ff282a9867453210400491530cea846207fc912a619d5084c0ff921544bb2a1908200188a89764523103fe309512ec8a42607fc60aa259d50c841000a4544b3a291881ff144a89674521303fe285811441220c20a4098207e347) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xceace0ca80c64ec2ae8a626a8486241883411221140c40a1092060818807e00a) c3lZ)
 (c3lU 0x26076146545483676738625514332210a97864532108a6a8952f0c8a640314950ae25d894d04228a82533c492a18844f444a896745231088c289841221109090c2091064058207e0a9) c3lZ)
 (c3lU 0x158dd8559cd41d0995d0d8d48510c842a619d50c805de60254c33aa18813bbc01a897654231073f209512eca84260e8a40a29e59148c05be942544bb1aa010bad188a89765423105c43094111210c0c20a4098468207e0e8) (c3lN c3lZ
 (c3lU 0x3123b102b230a923aa2ba899a0918544bb21a9084aa908a89764352109531118094210c0c10a4098268832007e049) c3lZ))
 (c3lU 0xeca6ce2ac60ae50a5108aeca8628486421530ce6a4820d02112e61d914c8419f2445cbc3229188315284b9867452310546489411221140c40a088a038207e088) (c3lN (c3lN c3lZ
 (c3lU 0x389832091b31203290b292a298a184c53b1a289045e90298a763451028bd203750eca8624124980aea1d950c40a49300c4b5d1a289045e0c2896ba3451028bc183889411140a209107084a02c007e0c9) c3lZ)
 (c3lU 0x32b82b1032429bab20c2ba431b92118899054bc32a11883e8548a98765432017f0a85714ec8a6421021422de61914c841982245bc4b2299083e4344b89765423107ea685734ec6a4821018c12e61d9508c41799224c53b22990834f148a7b86452310586289821411241182c4090832007e148) (c3lN c3lZ
 (c3lU 0x37563706516247355746142254310987b6543210968511811409120c82a2094064038807e029) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRLL : E19B.Tree :=
  c3lN c3lTLRLLL (c3lU 0x5061287063540671865479813554624321320a8976453201181509512ec8a6042302a0ae25d914c4085fd40cd433aa11880cea049a86754213019d405350cea842063368066299d508c40664824c533aa10980cc9027a986534210197110f530ca8642032a211ea61950c480654413d4c32a18810c9881b9a8634521012e9117152c8a6420239212e2a5914c480472415c4b3a298810c82c4b896745301219058536f0c8a462031ca126de191484c0639414dbc32298810c62818b76945231018a48916ed28a4260314909ee298d148405986435c4d2a190808d0c46b89a54312011a1858210c0c40a8261032007e327) c3lTLRLLR

set_option maxRecDepth 100000 in
private def c3lTLRLRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc8eaa902e2e70410ec906ca424a6684c1356ec68a4212e4b0a2e9d8914c42309224dd3b1aa1084b91c28ab762543108c2289883421211140c10a2090864007e089) c3lZ)
 (c3lU 0xca0ac910ea2c80ac4eae6cd048648626241570ec8a6421098d12ae1d914c842121a155cbb1a1288420304ab867432510770489356ec6a84210186226e9d8d49041fd8c24d5b3a1a90834614889b764523106ae289809441221182c10a4052007e108) c3lZ)
 (c3lU 0x15786048675708164853654763543232210a97864352106b58114f12c684a20a59212e1a5cd148419d22453cb41a92082c64449a8674523105244892091210c0c40a2051038207e0a8) (c3lN c3lZ
 (c3lU 0x2ec4e2046cc4acea8c8668aa842618094110c0c20a4099068832007e009) c3lZ))
 (c3lU 0xe06ca10ca284acece8b0ac88ae682464261316ec864a209e94122add950c841339843cdc31a920827f30478a963524104f2289421241108c4089058232007e088) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3640567654768715375414522313208a9764253019889858094112410a0c40a2068250831007e02a) c3lZ)
 (c3lU 0x30ba93032900b293a32899289a218454bd9a2900c5624869ab73425018ac309409285140d04a108c06201a007e049) c3lZ)
 (c3lU 0x1c18550158a19d610dc95d59a10d0c84c8429a5e14c9041652223cdc31a128837c3046a7893425105944892211090c0c10a4052038207e068) (c3lN c3lZ
 (c3lU 0x32c1393230123ab29bb0998a28a19054c3b2a19084ae9429b76853421089c291809411140c40b028a062058807e049) c3lZ)))
 (c3lU 0x1d8e461409e21158159052145d61d89084cc82e9e5950c084eeca25d3cb2a19009dd942ba7965432103bb2832f70ca864207724125ee1950c480ee4814bdc32a18811dc901ab9764530213bb189572ec8a640277630aae5d914c840eec60bcc5b2299081dc884798b64531203b9104f316c8a62047722061ea5950c840bd42243d4b2a189017a84287a965431022f50835136c8a6420769212a26d914c480ed241544db2298811da4818ab965432103b46091572ca86240768c0a2ae5950c408ed180bcdc322918809414479b86452130128284f370c8a42062505065e2d9508c404a0624bc5b2a10980940c2978b6542103128183821440c90a4052031007e367) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcaac046c0c84ac8c6a4268826a418115052410a0c40a8292061018807e00a) c3lZ)
 (c3lU 0xac2e0ea9060eac8caee86cca8668424421530eca64820d1e41269e18d49041a3c425d343a299083d0488ab8675432107a0611821441090c08a4052038207e088) c3lZ)
 (c3lU 0xe8ca0c4e0ec4a6ec6ce8ca86264a8241512cea842069da106e619d50840d3b220cdd3b2a1009a762818ab765420134ec303909421240c40a2068419007e088) (c3lN c3lZ
 (c3lU 0x23b2c038b033a2ba321bb2a189919290854c3b2a1908472c42a9876543210943809441211120c20a4091048838207e049) c3lZ))
 (c3lU 0x20ec6090ceaca8eb024cc84d06e8a446621530eca86420c5d50aa61d950c8058baa0bc55b1aa1082ab18898b765342105d82912091210c0c1094062058807e088) (c3lN (c3lN c3lZ
 (c3lU 0x2e4caec207050c8ac6eace8a68846241411241120c40a2088870819007e009) c3lZ)
 (c3lU 0x38c31030abb11ab3933a2d149a42a1a190854c3b2a18903dcc44a98765432107b9885530eca86420f6f106a61d950c841ed60254c3b2a18903dac02a98765431027b3803512eca86420f16112a25d950c481e2c21544bb2a18813be841b879645321078a88970f2c8a6240f1510ae1e5914c409df220d4c3b2299082c7244a987645312058e4854f30c68a420b1c5129e618d14481638a1543cb29a1082c70c4a879653412058e185421211140c40a2091070207e248) (c3lN c3lZ
 (c3lU 0x18049c1d51961cd195d0dc99114c4c8842a61d90d48425860254c3b29a108496884b986735421092c889441221090c20a4091060838207e069) c3lZ))))
 (c3lU 0xe0d024b0b260c8a2a830ed068eaec48642641350ce8a46205fe8126a19d1484c0bfd014d433a2908197fa01ab967543021179309572cea864022f260aae59d50c8405e4c0cc533a2918817e90498a674521302fd205314ce8a42065fa406269d914c840bec4244d3b22989017d88289a764531022fb103750eca846204f5812ea1d95084c09eb015d43b2a108193d6019b86745231016a489370ce8a42602d490a6e19d14840c5a920cc5bb2a11880c618498b7654213018c305316eca842063186061eda5508c40958a243db4aa109812b14287b695421032562838410a0a2099061054007e307) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x130230b833aa1bb32a2c391a8a1991085cbc32291884b8484a97864523108ce889811409221140c20a4051038207e049) c3lZ)
 (c3lU 0x19540a1c5818d21e1959521d14d048cc842a61d950c8061bb244d3c3229180c3764487a96543210868c85350ec68a42101d822a5e190c944203b02543cb21a908427488a98765342104e6891530eca64820b851122a5d8d09442139824d3c31aa1082e12489a7863524104e6489821441211108a4052038207e168) c3lZ)
 (c3lU 0x685065454367873560981347635314212209a8763542105d2c11350ec6a4820a718122a5d9148c41ba162454bb22918836f2c28a7965342106b451114f2ca64820d14a126a19d508c416412243d4b29a108376188867a9432510528189821441209090a8294062007e128) (c3lN c3lZ
 (c3lU 0x266250316567476237455143431209a78654321091a5114212111090c0c40a2098468207e029) c3lZ))
 (c3lU 0xa0c4e0f082cca8ea6cd0a69084a8266424152f0c68a420b6b022a61d950c841682615bc34aa19082ca448b697845231058c8892211090c0c20a4068251007e088) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8cc2c4a0ac8c8a8aea4268642618092111410a0c20a4098268851007e00a) c3lZ)
 (c3lU 0x3282a3a2bb0329b22ab9b09219909053c4b1aa100c7448898a673452108dc291885411241120c40a2070218807e049) c3lZ)
 (c3lU 0x75660574586204653478319527614233210a9876542310774991530cea86402ef130aa1e58d50841e92445c33ca9a1083c84489a7863425107945094f30c86a420ec86229e6190c9441740c25434ba299083060c8a86974523105c21898094111210c0c20a4068207e128) (c3lN c3lZ
 (c3lU 0xcae0c260ca2a4ecd028e8e6448268a641821441289110a108c062050807e009) c3lZ)))
 (c3lU 0x382a32830c390239b42b432a1c3992989210854c3b2a1908229884a9876543120453105350ec8a46204aa1126a1d91484c0954214c53b2a1881223648a9876543102448c89530eca8602489190ae61d94d0841203045cc3b2a190823d604b987654312047ac05730eca862048f1806a25d94d084108244544bb2a19081f0484a89765431203e0905530eca68420405122e61d9148c407b2225cc3b2290980f644289a7654231043c609134eca84260878c0a6a1d8d508406c1244dc33aa118808b2449b867542130116485821441210a4052038207e2c7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x466562506541464561253432130a7896453201988309821211141088c10a4098268452007e02a) c3lZ)
 (c3lU 0x610628137157724756346425353410a78b653421089c9118094832211408c061052038807e029) c3lZ)
 (c3lU 0xca2ecaad02e8ea8c1226908ae686462441530eca86402edaa12a61d950c085db541544b3aa18813b5a819a876345210769409350ec68a240ed280a6a1d8d14409d9d00d4c3b1a29083b0884a9876345120761105530ec68a204ebe206e259d50c409d71625c4b3aa18093ae2c2b9876354210756509730ec6a8240eaca0ae61d8d50409d4940dcc339aa1082b3244b9867354120566485512eca68420b60612a25d94d04816c0c154c3b1a29082a40c4a98763451205481858112410a0c20a8294061007e288) (c3lN c3lZ
 (c3lU 0x2e0c2aea250c50ae48c8a486c86621750ec6a8421211822e9e18d49042313023dcc31a92084603047b89634520194c511885421211108a409204c038207e089) c3lZ))
 (c3lU 0x70615048653683279573562735643212410b78963542105fc91170f2ca64820ce91122add8d508417f9843d5c31a92082b73048b976542310622489221109090c20a4054038207e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x167074166565744987353658543232120a9876543210920989530eca8642123930ae5e194c904245a4254c33aa1188482444a96875243108aa1898114412090a0c20a4068251007e0a9) c3lZ)
 (c3lU 0xcae604caee6acac630ac930e862488624150f2c8a460300950ade618d50841e7224545bb2291883fb304b7a86352410546289809441210c2094058232007e088) (c3lN c3lZ
 (c3lU 0x311b8b012b329322ba1aaa09a1098544bb1a290848f8488a796345210966511821409140c40a1098868232007e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRLRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x30b021bb282b23a9221baaa11909885cc3b229900cbd488ba87634521090e891809421283140c40a2061058807e049) c3lZ)
 (c3lU 0x60174617365052471645645352343210a987654320185f209530eca860430be40aa25d950c40a16c80d4c33a29188335844a986745213066b08572f0c8a4621064a12e5e191484c20c94153c4b2a1188413184a7896542130826305811421140c40a2098269007e128) c3lZ)
 (c3lU 0x15d902185c189d1619515e0d4dd84c90c842a5e18d49041b124254c339aa108363448a98673524106c2889152eca68420c90c226a1d9148c41ad1424d433a299083522489a86745231068a4894212091110c0c40a2038207e0e8) (c3lN c3lZ
 (c3lU 0x19414dd81591894591d5cc4d08904c2e25d94d08064ba4455c3b29a100c4d288ba7863425108b6509809441211184c208c068232007e069) c3lZ))
 (c3lU 0x507134068710562518274854736462321307b98654321055a611421209140c4089058832007e028) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x365662506541647531254432130a798642350198e3098092111410a0c10a4098268452007e02a) c3lZ)
 (c3lU 0x109cdd40919895855cd50558d084c2a25d90d484235484544bb1a2900c69888a98764523108c0509821441088c10a4098468232007e069) c3lZ)
 (c3lU 0xd8191c5499dd194cda24921d155048c842a61d950c8059526154c3b2a190832a4c1b967854321078e8918094411110a0c20a4068807e068) (c3lN c3lZ
 (c3lU 0x1940d9a0c95d90de486191d450c949042e5e1950c842341425bcc3229908468184b897643521089e189809441221090c20a4091068207e069) c3lZ)))
 (c3lU 0xe2ac0ce8c0e470a4e8aca488a6c486262134f0c8a642088622269e19148c4110c425d43b2a1908221508ba876542310442a09370eca86024890c226e1d9500c491218245d3b2a0819223302ab78645301244851156f0c8a0624890a126de991440c9119414dc3b2a18091b22489b876540312364489885421240c4092038207e187) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc40ce26eca8ca8c848e6826a4a6421821441111088a0894062049038207e00a) c3lZ)
 (c3lU 0x106ce0ca86ce2acea90a8c484ce2842a426150f2c6a84210f12229e6194c90421f24254bb41aa10843e448a78695324108788894112091210c0c20a4078007e088) c3lZ)
 (c3lU 0x151d9855d8d41d0998d5115884d0c842a61d914c805d0e0254c3b2298813a0c01a987654321073f209530eca86240e7a40a29e59508c05b61424bd431a2809318188a89765423104de3094111210c0c40a2098468207e0e8) (c3lN c3lZ
 (c3lU 0x158981d915921c4dd50e1949048cd4482a61d950c806441a1454bb22918845c1848a9674523108982898114092210c0c20a4098251007e069) c3lZ))
 (c3lU 0x322bb0a81ab2c3923b1a2a3109a190854c3b2a1900b2bc04a9876543102655803530ec8a4620ca6412a61d91484c194481453cb2a1900ae3284a89764523105a03094411110a0c20a4098468207e0c8) (c3lN (c3lN c3lZ
 (c3lU 0x310233ab2a32c3899a3c3930a299910854bc321a900c85542a978643521090aa83841209121090c2091064058807e049) c3lZ)
 (c3lU 0x32ab4393832a02c320a39b41a13a19089905d43b1a12883e5484b987653241077a889570eca84602fb0d0aae1d9508c41f61a0cd5bb1a12883eb1848b9674325106ac289821409241190c40a1052007e0c8) (c3lN c3lZ
 (c3lU 0x2ec0c2ac6eeca4ce8b493046a48686421809421211140c40a2091070807e009) c3lZ))))
 (c3lU 0x84da1d85d610941d5199cdd95114c84c2a5da150c048e0d0454bb42a01891c1a049a8675410233814034d30e8a62046fe5229a61d144c08dfca253cb42a180914a908a7968540312295209314ce8a204652e4069e1a550c048df42453c34aa01891be844a786945103237b08572ed08a64024fd822e5da1148c049fb025b43caa18090c8148b6879540312190289841120a209827044c007e1e7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc6ca26caca26824c4c6a8284a48601883441209120c10a2094078007e009) c3lZ)
 (c3lU 0xc6ac60ceb08f0c84ca82e86a82a44261530eca86420f84e22a61d950c841f11c0dd43b2a1881421308ba8765430217d8605750eca86204ff0c0669e1914c04a109444d3c3229900bec2849a7864530127f850352ed08a6420f509226e1d914840dbd120d4c3b2a1908418188a987654210382e303811421241184c40a8892007e188) c3lZ)
 (c3lU 0x328bb28bc322ab3984c39192a312198a1054c3b2a1908386a82a8967543201709503530ec864a20d7a212a25d9508c41c016454c3b22990837f2c2b978653421069e51172ed0a68420acc9229e6194d08416c0c453b4c1a29082610c8a86975423105dc1898112410a0c40a8292060807e148) (c3lN c3lZ
 (c3lU 0xc2d0aeea0d024c48e6cea866a8486421409241121090c10a2094038807e009) c3lZ))
 (c3lU 0x1c5195a05d19d142085e1c9914c8d4c8502a19e54d0841624244bc5b2192882ff48497b684352105e0291421209140c108c058232007e068) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x64737616656253475251431234098a7654320198f089811421240c40a2098468250831007e02a) c3lZ)
 (c3lU 0xc480c260b0c6e6acc8ac648a2864e421809421211140a408a051038807e009) c3lZ)
 (c3lU 0x61365760817457467849134635453212209a876354210766c11350eca86402dd4b0a6a1d950c841ba960c53cb29a1083cd28887a9653421075e311821409241090a8894062007e0a8) (c3lN c3lZ
 (c3lU 0xc42c0c4ac4ea8ae86a6ea628864218114091210c0c20a4098869007e009) c3lZ)))
 (c3lU 0x4031a3832a1b42bb2a39420b2a138b092909854c33aa190825ac04a98675431204b5805530cea8620496b006a619d50c8412cc8254c33aa1890259902a98675431024b320352f0c8a6420945222a1e59508c4126242543cb2a109824c482a879654210349890350cf2a68420959122a1da5148c412a222543b4a29098254442a87694521034a88834111410a0c20a4078007e1c7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc62ae0ca4a4c468e8a428a86c621885411221140c08a409104a038207e00a) c3lZ)
 (c3lU 0x705465032782657466514543132461320b7986234510896a09811421240c408a068231018807e029) c3lZ)
 (c3lU 0xc4ca40ae8c08c6ece4a88ae682a66241530cea86420e1cc22a619d50c409c3180d4b43a299083b6288a96874531026f25034f0d2a86420ed85229e1a550c409bc8a0d3b44a299083870c8a768945310270c183811489241120c40b048a007e108) (c3lN c3lZ
 (c3lU 0xace408ca08ac8c46ee6ca826462a4152ed06a8421190922de6194d0806320c453b4c22990846e0c8b897634250194a1898115052410a0c20a8294060807e089) c3lZ))
 (c3lU 0x57648308617863504575764654323142120a789645231054f88550f2c8a6420d2b0229e258d49041a4a425cc3b2192882c644487a9635241054a309409241120c40a2068219007e0a8) (c3lN (c3lN c3lZ
 (c3lU 0xace4eca2a0e6cc4ec8ae6c8286864421441211120c08a408a051038807e009) c3lZ)
 (c3lU 0x106aa6ea08d0e6ec4ca26aec28442861530eca86421063022a61d950c40a0be00cdd43229810c0d3027ba96452013818602f714ca86403034a122e69950840e06140bdd4b2a19083ad2487ba9654310261c483421241184c40a8892031007e108) (c3lN c3lZ
 (c3lU 0x19338b813b312ab2233aaa09a1098544bb1a128848d8448a79634251096c509821411140c40a0898268432007e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRLR : E19B.Tree :=
  c3lN c3lTLRLRL (c3lU 0x671485572616852704659473835843241320a9876453201263509530ec8a60424c6a0aa61d914c40898540d4c33a2990092fa44a986745302125f485350eca846204ba8126a1d95084c0975014d43b2a108192da019a8763542101f5111152ec8a64203aa2122a5d914c48075441454bb2298810e28819a86735421014b091152ce8a642020e1122a59d14c48041c215c53b1aa108097488b9a76453210100909734ec8a624020120a2e5d950c8409614245cbb2a189012c2828b976543102256503172cea864203149122e59d50c4806292154dbb2a19080b4184a9b76543120168305841220c20a826101c007e327) c3lTLRLRR

set_option maxRecDepth 100000 in
private def c3lTLRL : E19B.Tree :=
  c3lN c3lTLRLL (c3lU 0x100e6a8c8a0ec506b2f08ec4ae30d2ca8624624170ed28a06420e6622e1da514c0841ccc25c3b4a29900839982a698754321003b2114d30ea846200764129a61d5084c00ec815344baa1908074888a68975423100e91094d12ea842601d220a9a25d50840c39440d33c4aa1908048848a67895423100910894cf12a8426012210a9e1a5140c841cb4453c34a29810839684a7869453201072d0572d0ea86420075822e5a1d508c400eb025cb43aa109801d602b86975432100e891170d2ea846201d1212e1a5d5084c03a2415c34baa1081872481b76895432100908916ed12a84620121112dda255084c024221543cb2a1908016288a879654231002c50950f2ca84260058a0ade25950c8400b0c45bc4b2a1188016184b789654213002c305821440a406821a007e406) c3lTLRLR

set_option maxRecDepth 100000 in
private def c3lTLRRLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x23b2b29b8122b8aa29a30931a19084d43b2a1180cb528498a7645230196a309809441221110c20a4098468207e049) c3lZ)
 (c3lU 0x18c15a0dd00d19895d058d1d4550884c2a2dd9148c0612282545bb229890423502b89764532018049096f12c8a6204fc5206e61d950c8415e2224d43b29a0094182889a8765432107f0509811421241184c4068232007e0e8) c3lZ)
 (c3lU 0x20eca0c2aeae40af06cea870c4886446821712ec8a6402b4650ae25d914c84168ca0dd43b22990835860898b675342105f2291809441110a408a062058807e088) (c3lN c3lZ
 (c3lU 0xcaa0ce20cf086a4cca8ea64428668421809441211120a408a051038807e009) c3lZ))
 (c3lU 0xce50e0c28ca8e6ac904cb3026aa866424152ed0a648209c6112a25d9148c413c26454c33aa19082774c2b79863542104e89116f0d268a4209cd122de9a10c9441330a2533c4a1a90825e0c8b76895324104c4189841211120c08a207024c007e108) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6ccac4a0ac82c8c6e24a88642618212111090c0c10a4098268852007e00a) c3lZ)
 (c3lU 0x2f0acaea104cf0ca4ec8ca28486826641530eca8642115e90aa61d950c8422b520cd33c291a08455a04ab6874253108a8509841211120c20b0288864019007e089) c3lZ)
 (c3lU 0x6568754752654637098241547314323210a987654230165e985530eca84620cbd30669e18d14841de94453cc321a9082d9188a86974532105841918114411090a0c20a4068807e0a8) (c3lN c3lZ
 (c3lU 0x9a93b122c388391b0a32b2920a1985cc33a9a010c63242b98675340128c6483512eca6804318c60aa25d94d004a318c0d4c3b2a18904480c2a9876543102890183811441289120d08a408a061007e0c9) c3lZ)))
 (c3lU 0xd95dc151989e16190d1d4da8609e4508c842e61d914c084e94625cc3b2299009d28c2a879654321039b10950f2ca8624073620aa5a1d14c840cd42254b43a2989019a842a968745310230b08352f0ca86042749512a5e1950c804e92a15c4bb2299081cd504b897645312039aa05730cea86420669112e619d50c480cd2215cc33aa1881185441a976854321036c491370eca846206d49126e1d95084c0da921544b3aa19080ad148b9876453210158289730ec8a62402b050ae1a5d14c8405686454bc32a19080ac0c4a9786543120158185811421240c4092070207e2e7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6265075306237465464153213420ba786345201982509811485221140c20b0288864019007e02a) c3lZ)
 (c3lU 0x21b8c02993b832132b4291c13a33290a1884d43b2a11884318849a867542310863089750ec6a8421081222ea19cd508421022455c3b29a108420288ab867534210840491821441210c08a4062038207e0c8) c3lZ)
 (c3lU 0x3a2b18313a393329bcc38ab2a18992a09054c3b2a118827f284b89765423104fe309809421240c40a2068219007e048) (c3lN c3lZ
 (c3lU 0xb021b3b2a39c32a1c2b1c3a9a1091085c4bb12298848b5049a78653241093e509841211121088c2091064038207e049) c3lZ))
 (c3lU 0x2c4f0ea28c08ca8e4c72f2ca706a846241530ec8a6420be310aa61d914c8417be20dc3cb1a29082cb488b78693452106248916cf30a64820c45112299e4d490417712244db39aa10828614876b985324104ba289411221108c20a407021c007e108) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2a4e4cc20e26ac4c6482a88a618114093050a0c84a089406105202c007e00b) c3lZ)
 (c3lU 0x675607127045383466548725412353210a8796432510900909811409221140a408a051038207e029) c3lZ)
 (c3lU 0xca0ca8ce4aa8ec50f270290ca66824246114f2ca68420cc0a2229e594c90419d94244d3b2a11883921c489a765423107223850f52ca64820f08611e69a0d49041668a24bb5429a1082940c8976a85324105881898094412110a0c8294062007e108) (c3lN c3lZ
 (c3lU 0xec60c2a6ce4ec8acea72b084a48286421411221141088c20a4091070207e009) c3lZ))))
 (c3lU 0x233c32a0234392cc398ab2b933aa1899190854c33aa1908177c04a98675431202ef805530cea864205da412a619d50c480bb481544bb2a1881174901a98675430212e2709530cea864025c4e0aa61d914c084ac9a254c3b2299009593429a8765432102da609350eca862405b4c0a6a1d950c408b5180cd343a299081662849a6874531202cc50534ed0a864204d891269da150c4809b1214c53b21a90810d188a89764523101d6309512ec8a42603ac60a6299d4d0840b20a4544b3aa1188163144a89675421302c62854111410a0c20a4098207e2c7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2cc0e4ac40a6e4ea8ac868a4662821809421291140c10a2064058807e009) c3lZ)
 (c3lU 0xe468c46a2eae8d04e8c8c6aac286241530eca86403012212a61d950c0860244154c33aa1900b9c844a9867543021739085370eca84621078a126e1d95084c20f1414c5bb22918841e18498b7645213083c305811441220c20a4098269007e108) c3lZ)
 (c3lU 0x115d99e105411955d911ce214d8c848c4829e259508c41b4e21543db1aa108343488a78b63524106aa9096ed30a86420a49122d9e61508c415122244bdb229188368284879b645321051a311411209120c20a406821c007e0e8) (c3lN c3lZ
 (c3lU 0xe2e0c4a08e6cca8ac86aec48a46264218114091410a0c20a4061038807e009) c3lZ))
 (c3lU 0x3830a8340a92b141b2baa348ba42119a09054c3b2a18902b1c44a9876543210563885530eca86420ac3106a61d950c84166e0254c3b2a18902cdc02a9876543102599803512ec8a6420b12112a25d914c48162421544bb2298812c1841a78964532105969094f12c8a6240b2d20aa61d950c8416522254c3b2a18902ca442a9876543102592883350ec8a64209949126a1d914c481329214c53b2a190828514498a7654312050a285411241120c40a2070219007e248) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x322302c302ba232b22a8919099905d3c32a1900cc628497a6853421098c289809485221110c10b028a06401c007e04a) c3lZ)
 (c3lU 0x3398c2b083a3043aa233b229a2919091854bc3229900c7094289a765423108df209811441120c20a4098248831007e049) c3lZ)
 (c3lU 0x5762406577086156548352674313432210a8967342510765089512cea86402db5a0ae61d90c9441e724254bc329a10830b288a9768534210686491811441120a208c060838207e0a8) (c3lN c3lZ
 (c3lU 0xe0c280830d0c8a2af0a8e8caa466464218092110a09108c064052038807e009) c3lZ)))
 (c3lU 0xd05e14c809901d455c590c921d994850c22699d500c84abc2244d33aa011895784289a675402132af083752eca8064255d212ea5d95008c4aba415d4bb2a0109957481ab8765403212ae509570eca8046255ca0aae1d950084cab940cc5b3aa019095714498b675402312ae285316cea8042655c506a61d9508c40a406254c3b2a10981480c2a9876542103290183821441310c90a4062007e1e7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xacec24c0e68ea4e6cac82846a68421441209121090c20a4091048838207e00a) c3lZ)
 (c3lU 0x2c50caad0e260c46e8cb08e8a6426841530eca8642111690aa61d950c84222520cd3b4192a0844ba049b687543210886509811221140c20b0288864019007e089) c3lZ)
 (c3lU 0x5176706156544567685439783143232120a986743251076740952ed08a4620ec6112a259d508c05b8a61544b3aa11883714c1b867935241074a189811221140c40a087104a007e0a8) (c3lN c3lZ
 (c3lU 0xd415814dc861949cd19d59059090c842e619d4d08425018254bc32a1908451284b97683542108ce489809421211140c40a2089038207e069) c3lZ))
 (c3lU 0x18145c51e608188dd19619515cd908d4c482a1e5950c80540e21543cb2a1908281c41a8796543210671811441221108c20a4068819007e068) (c3lN (c3lN c3lZ
 (c3lU 0x502377166520256745745416432130a987653421091f8112091210c0c40a2098868251007e029) c3lZ)
 (c3lU 0x32ab413b82a302c30a1a3b41923a19089905d43b1a12883f6484b9876532410780889570eca84620ff0d0aae1d8d14841921244d5bb1a12883fb1848b9674325106ae289821409241182c40a1052007e0c8) (c3lN c3lZ
 (c3lU 0x2902ba332ab3c0a41bc3a118a1b1910854c3b2a19084b2542a9876543201964a83811421209140c4092061058807e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRRLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x13033a0b2b23c29aba3c2992a099910854c3b2a19084bd542a987654320197aa83809421241110c4092061058807e049) c3lZ)
 (c3lU 0x5606745065871456358428432712433210a9786435210856911730ce86a420d951226a1d8d094421018254c3b229188429284a98674523106a8489809411241120c40a2038207e0a8) c3lZ)
 (c3lU 0x18105c1cd41588d9e109915d1cd4d4904842a25d9148c41b0c424d43b2a1908357308a79864532106ba311441221090c20a0894058207e068) (c3lN c3lZ
 (c3lU 0x73565714048725466528673142623310a987645231092d2094211110c0c08a2094061038207e029) c3lZ))
 (c3lU 0xa0ce8c02e70c8a0af084ac4e86c2644862134f0ca864029f150ade618d5084151a845c4bb2992082a244478ab6543210542311209121090c2094064058207e088) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2cca8e08ce6ca8ad0ae6a864264421441221109090c10a4092060838207e00a) c3lZ)
 (c3lU 0x280bb0313833aa29b32a12b99920a19085cbc31aa108467c04b97685432108ca8894212110c0c40a2091050838207e049) c3lZ)
 (c3lU 0x32c023b2bb1ba4b094312a3b1a8a191188543cb1a12883c8484a9867543210640611530ec8a4620ee0c129e6190d4841a28c453cc32192883c4184a79684352106a4291811441121088c20a4058207e0c8) (c3lN c3lZ
 (c3lU 0xc404e6e2aae6cce48a8ea826824618094112410a0a2099068854007e009) c3lZ)))
 (c3lU 0xe064c08ec24cae6cb28f0ca930e46aa82642152f0ca8462086e212a5e195084c10dc4154bc32a1081a1b881a978645231024108952f0c8a426048210aa5e1914840c90420d4bc32a1810a19544a9786543201432a8552f0ca86420865506e25d9508c410a2825c4bb2a1098214502b8976542103428a03730eca84620651112e61d95084c0ca2215cc3b2a10819944419a8765423103f8609350eca842607f0c0a6a1d950840cfe180d4c3b2a118820e184a987654213041c305530eca84206838606e61d914c8407f8a25cc3b2298900ff142b98764531021fe283811421240c4092059007e307) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x10ca0ae46a8eca290e6c4a2486c86241821441109090c088c062058231007e00a) c3lZ)
 (c3lU 0xe508c0ca8ce4acae4c62f0e6ac262a26481530eca864030e710aa61d950c8421ce20d4bc321a90843e848b798634251087c889441209120c10a2094078007e088) c3lZ)
 (c3lU 0x61017433572765467435954a2854326210a9876542310738985530eca84602e71306a619d50c841cc22454c33aa1908382248a8967453210704291809441221110c20a4070807e0a8) (c3lN c3lZ
 (c3lU 0x18c9dce0581915915d4dc95945090c8426a1d8d508422e4825cc3b2a1908484642ba8764523108ca889821441090a1094062050838207e069) c3lZ))
 (c3lU 0x506170685440673865457267352234132109a87654231064d40934f0c6a8420a54a226de19508c41519424d3b41aa1082e02489b7684523105f84898111410a0c20a0864038207e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x56737506546251647753124342130a8976543210911209512eca8624121e40aa25d94d080643442544bb29a081485881a98763542018b65098114210c0c40a2098468231007e0a9) c3lZ)
 (c3lU 0x8cf0c480ac8e10a868c4eace632a624264134d0e8a4620e3552269e1950c805c72a15d433a9a1082db508b9768354210794891530ce8a6420e34b12a61d9508c05c716155b43a992082db2849b67835241079448936ed06a8420bcc522e9da0d49041a08a255b3c1aa1083410c8b96783524105e61898094113030a0c2094064007e188) (c3lN c3lZ
 (c3lU 0x6505366545672761463512344213087a965423109343098094412110a0a4099068252007e029) c3lZ))))
 (c3lU 0x80ceae068c0c6f02528ca6e84b0a8c246a42150ed28a64025ce912a1da514c084b9d2154bb42a11881b0a04a976854213036140552ed0a862046ba806a19e5148c40d6c225433ca290981ad842b7986542310352a096f30ca842606a540ada25d148c40aea425b44ba2909815d482b9867453210340611730ce8a642067cc12e619d14c480cf9815cb43a299081a6288b968745321034a50972d0e8a6240694a0ae5da114c8406c1245cbb42299080d7244b97684531201ae485811221140c208c038207e287) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x33830ab1282b1a2b2a319a10a109843cd329a1084b518878a9635240196a309811409221140a4098468252007e049) c3lZ)
 (c3lU 0x52655708312081267651487254316434320a9876543210876781530eca86042f70e12a61d950c805ee1c154c3b2a19083db381a879653412085868950f2ca684210b0d0aa61d94d0841fd18254c3b29a0903fa302a98765341027d46034f30c68a2410b0b129e618d1484216161543cb1a29083fa284a87963451207f450550f2c68a204fa8a06a61d914c8415512254c3b2298902aa242a9876453120858389530ec8a64210b070a9e61914c841fd0c253cc32298903fa182a79864531027d43034f30c68a420aa85129e618d14481550a1543cb29a1082aa0c4a8796534120554185883421211140c40a2091007e328) c3lZ)
 (c3lU 0x6147107266530465589734647252343120a987634251070540952f0ca84620d7e212a25d9148c05bf261544bb22918837e4c1a76985324105de1898112210c0c20a0869054007e0a8) (c3lN c3lZ
 (c3lU 0x3230829b33922a2bba1aa918a19084d3b41a2908487248a89673542109342918094411110a0c20a4098270807e049) c3lZ))
 (c3lU 0x2838b030c39329b2bc18ac24213a11a19084d43b2a11882fb5489a7865423105f4a8534f0ca84602be9506de618d148417ca845bb4c1a29082c944898b765432105de2912091110a0c2094064058807e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8a26ca0ca884cac68c42684a621841411221108c20a8491064058207e00a) c3lZ)
 (c3lU 0x184185d89d40919589c5508d510c4c25e2990c94423ea423b5cc22990845614867a985324018da289883409221140c10a407021a007e069) c3lZ)
 (c3lU 0x3281bb1342a3839a133a29a4b8aa1890a904d43b2a1900b6e4c2ba68745321076891152f0c8a6402db8d0aae19d50c841da18455c33a291882d7144ba6875423105ae189821441303090c08a4052007e0c8) (c3lN c3lZ
 (c3lU 0xb31013a80abab3923b20aa118a1985cc33a9a010c7d242b98675340128fa483512ec6a80431f460aa25d8d5004a3e8c0d4c3b2a189046d0c2a98765431028da183811441289120d08a208c061007e0c9) c3lZ)))
 (c3lU 0xea8c80ad02460ecb0a850ca868e6c624e421350ec8a64204aa4126a1d914c4809548154bc32a190812a884a9786543120255105530eca862046c9912a61d950c048d932154bb421a90824b608a9876543210492c09530eca8624092580aa61d950c40923b00d4b43a9a1081a6488a968745321021490952d0e8a624042920ae1da5148c4085a225c3b4a2909810b4429a86735421034c611350cea86420428c126a19d50c4808518145b3caa118810b2448b679542130216485821441090a4052038207e287) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc604e8ce4c2acea8e62a486a8261811441289120c088a061058234007e00a) c3lZ)
 (c3lU 0xb81a88121abb1312ba0b129a32098454bb1aa100c4824889a76534201890291883441221110c20a4070218807e049) c3lZ)
 (c3lU 0x5995201d8859645e0d5cd1891d148cc842a61d950c841d19c454c3b2a1900ba4382a9876543210748703530eca86420ee4d22a61d950c805dd1a154c3b2a19083ba3419a87635421076e61134f0c68a420e08a2269da0d14841d992453cc321a9083af188a796843521066e2918114091210c0c20a4098807e168) (c3lN c3lZ
 (c3lU 0x13013b30a329bb922a9b9a8a2091854c3b1aa1084aa60887a9643521091e311809421241090a2098268854007e049) c3lZ))
 (c3lU 0xa0e2c0870cf0ec86aa6eca906ca8642442152f0c68a420d170229e2590c94416fa425c3cb21a90834244889b76342510688609221141088c20a4051038207e088) (c3lN (c3lN c3lZ
 (c3lU 0x3180ab29433a3933b1b2a10a29a1885cbc32299084796087a8b65432018ec511885409211120a209404c038207e049) c3lZ)
 (c3lU 0x2032b8193402b1b2a3c18b42b21091a28905c4bb229180c0c8c2b798635421076489130f4c68a420feca2261ed8d49042079424c3db21a9083150c8b87a6432510616189809441210c2094068232007e0c8) (c3lN c3lZ
 (c3lU 0x1a339bb128229aba3b22a90a310984d43b2192884b5a04a987634251090d089821241110c40a0898268452007e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRRL : E19B.Tree :=
  c3lN c3lTLRRLL (c3lU 0x10a0e28c2ead072ac410ec8c84ac86e4686241172ce8a64204228226a1d9508c4083d024d43b2a1098107a0289b6745321020d209136ce8a624041a40a26d9d14c40882c80c54b3aa19080dc8448a9675431201b9085530ec8a6240299612a61d914c840532c154db3a29908104504a9b67453120208a05536ce8a620440d406e69d8d508405d2445cd3b229908089484b9a76453120112905714d28a6420409112e29a514c48081221545bb2a19080e9184a8b765431201d2305821140c4062058229007e287) c3lTLRRLR

set_option maxRecDepth 100000 in
private def c3lTLRRRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x239b3082b2312b2a3a9b28912198853cc31aa1084a9848897b6435210968511809421140c82a1092064038807e049) c3lZ)
 (c3lU 0x15c99a095d499c21c4d951cd0984d10c482a5e19148c41f6aa454bc3229180bfd542b7a86453210852a116f30c8a6420f09122e29d9148c4203182545bb2a190835d148a7b8643251052a289809411240c2094058232007e0e8) c3lZ)
 (c3lU 0xa0ec48102ecca80aec70c6aec8428664421530ec68a420d83012a61d8d14481b060154c3b1a288135fc019a7865432106bd40934f0ca86240d7a80aa5e1950c8058c2a254bc32a1810b18542a89765432106baa09512eca86240d7540aa25d950c409ae280d4c3b1a2908342444a98763451206848850f52ca86420d046121ea5950c481a08c14c53b2a190826214498a765431204c4285241121090c2094061058207e208) (c3lN c3lZ
 (c3lU 0x31b9038a322b3b22ab1c3a928a1199084d43b1aa10846f904a98675423108b3089821441110a108c062050838207e049) c3lZ))
 (c3lU 0x38c322a9b84328a2c3b3c1b3229190a19054c3b2a190828aa82a896754230151350312d6e684a20a22211aa2dd4d084143944354bd9a290828624889ab734251050a3092110c0c08a829406201a007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4e2ac4a0c48a8ca8cca268642618212091110c0c40a1098268452007e00a) c3lZ)
 (c3lU 0xa0c2e2f04cae10ec8c68c64a6488a6241512ec684a21172412a1e588d504230c4254bc329a10846054298b675234108b02898414110a0c0891062058234007e089) c3lZ)
 (c3lU 0x1815c415d1994c11e0d5909d5d8890c4c842e25d9508c05814a15c4bb2a1188302941a8967532410787089811421140a088a064059007e068) (c3lN c3lZ
 (c3lU 0x267062356582646714653541314320a976845231095eb11530eca864032b960aea1d8d5084243a845cbc329a1084ad488ab7863452108ea311809411283140c408a062058807e0a9) c3lZ)))
 (c3lU 0x159d06041e0d5958821d919516108c8d0c4826a1d950c840fdd044d43b2a19081faa049a8765431203f540534f0ca862047e651269e1950c048fcca13c5cb2299081f890478b964531203f1204f172c8a62047de406269d8d1484065c24454bb2a19080c18448a97654312018308556f0ca862047d9512ade1950c048fb2a154dc32299081f5504a9b864531203eaa055370c8a62047d14069e2d950c840f9a4253c5b2a18901f3482b7a963452102c88916f52c8a6420309112dea5914c48061221545bb2a11880e9144a8b765421301d2285821140c4062058231007e2e7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8cc0e644ce2ac486ac264aa88261811441285120c088c062058231007e00a) c3lZ)
 (c3lU 0x32b2c3a1a98b23293aa18b39922190908054c3b2a118843c484a9867543210878891441221111088c20a4078007e048) c3lZ)
 (c3lU 0x195412185d81e091949d50d4dd8c5088c42629d9508c41cab2444d3b2a1180b9264289a76542310724c83350ec6a8420d4d822a5da10d48415ca24453cb29a1082d92889a7683542106704918094412110a094062038807e0e8) (c3lN c3lZ
 (c3lU 0xec220ce40cb06e8ace4aac86a84668421809441221110a4092049038807e009) c3lZ))
 (c3lU 0x1267607818536654587424967354323120a796835241063d089730cea84602c6930ae619d508c418d260d5c339a128829f244b68793425105de189811421140c40a087102a007e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x3283b123392c3a1ab24a2898a119a89054bb411aa0844b244a69785234108aa289809411241120c40a2070219007e049) c3lZ)
 (c3lU 0x560674574565763476528a231912433210a98765423017c0989530eca84602f7930aa5e18d49041ed242544b3aa11883c8444a98675432105b6491512ce8a6420ba4522a259d148c41da0a253c4b21a9082c80c8a987645231059a189811409221140c20a4070207e128) (c3lN c3lZ
 (c3lU 0xc2c026eacf0266eae8ce6a8a864844218092111410a0c2091064038807e009) c3lZ))))
 (c3lU 0x1c0d9541205819491d58ce589e19d15048c842a61d9508c40cd60254c3b2a109819ac02a9876543102333803530ec8a4620662412a61d91484c0cc48154c3b2a18900d94c4a98765432101b298552f0ca84620659212a5e195084c0cb24154b43aa1881182481a967843521032289152ed0a86420641112a5da150c480c82214534baa19081882848a697543120310505512ec8a46202a4612a25d91484c0548c154b3c2291880a30c4a96784521301461854411110a0c20a4068207e267) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2cc20ae4ce8a2ea6ca68a64886421811409221140c20a4098869007e009) c3lZ)
 (c3lU 0x1813383aa332ba41b4c20aa2c190a29909055c3b29a010c218c4ab87653420184318552f0ca86420fda212a5e1950c481fb44154bc32a18813e5881a9876453210539089530ec8a6240a7210a6e1d8d5008610a624dc3b1aa100c214c2b97864532107ec90972f0c8a6240fd920ae5e1914c409f2a40dcc3b2a190829c444b9876543120538885374ec86a4210246126e9d90d4482048c154c3b2a190827f0c4a98765431204fe185811421240c40a2068251007e248) c3lZ)
 (c3lU 0x11a05c41c999d481196255cd50e14c90c4829e258d09441a6c4254c339a92082cc844ab87634251055a509811441220c20a086901c007e068) (c3lN c3lZ
 (c3lU 0x4cac40ae6ce2a4ea886e286a862414212111090c0c40a2099068807e009) c3lZ))
 (c3lU 0x80eca0a4ecca80c6ad3026eae8426486241712ec8a6240b56312e25d914c8416ac6153c4b2a19082c5884a789654312058b1054f12ca86204b0a206a619d0d48416442254c33a1a8902c8842b98764532105b6c09730ec8a6240b6d80ae5e190d48416d2425cbc321a8902da482b97864351025b2903712ec8a6420b5c612e25d914c4816b8c1544bb2a19082790c4a89765431204f2185811441220a408a068251007e208) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4c468ece2ae48a6aca268c82461809441221090c20a4098268851007e00a) c3lZ)
 (c3lU 0xcac6f0220e4c0ae4f0a8ca8e4826a8641821411289140c08a4062019007e009) c3lZ)
 (c3lU 0x159c19155d8d926085e15094dd850c88c42a1e58d50841cca4454bb41aa1083c8448a98765423106486094f30c86a420f386229e6190c9441ad0c253cb421a9083c2148a79684325106782898094111210c0c20a4058207e0e8) (c3lN c3lZ
 (c3lU 0x507646716520645546457213432130a9876534021953805530eca6802529f00669e18d5080654d024d3c31aa0814a7a0187a9654310294c303221141090c10a4098868452007e0a9) c3lZ)))
 (c3lU 0x567365478021560684355436438724123210a8976542310471809512eca842608e300aa25d914c84070422544bb2298900e0842a9876543021394709530eca86402728e0aa61d950c0850c1a254c3b2a1900a183428ba76453210486609174ec8a624090cc0a2e9d914c40920980bd44b21a9082102888b7965423103c450916f2ca84260788a0a2a5d90d4840d31244dc33a291881872449b86745213030e4850f72c8a46207e06121ee591484c0fc0c14c5b3a2918810614498b6745213020c285421211140c40a2098207e2a7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2cc40c4e02b0c4aac2a648268861811441285120d04a208c061018807e00a) c3lZ)
 (c3lU 0x3830a83292b421b9abb933aa2190a190854b3c11a288450a049a786254310884509221141090c2091088864038207e049) c3lZ)
 (c3lU 0x1519c1d498d95821c5149d1194c4c90c842a619cd49041dc5024c53b21a90835d18898a675342107582918111410a0c20a0864058207e068) (c3lN c3lZ
 (c3lU 0x13c32b31280b2bab22ba0a1a1198854bc32a11884a7884b79865342018c43118112410a0c20a8294060858407e049) c3lZ))
 (c3lU 0x65817047825608734257654763543213210a97863452106798114f12c684a20b0d212e1a5cd1484188a2453c34a9920826c4449a8675423105444892091210c0c20a4051038207e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x7063506723865145276343651425432109b7684352109224898092110a09108c062054038207e029) c3lZ)
 (c3lU 0x8c151c4991cdd95e1a551208d99504c842a61d9508c420226154c3b2a1180c044c1b8976543210730891809441221110c20a4068807e068) (c3lN c3lZ
 (c3lU 0x673263032765241647351455421309a786543210966511811409120c40a2098868234007e029) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRRRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x32b02ba31820b3922a2b98a1191a885d43b2a1900cac448ba876452301972309841421285110c08a2064058207e049) c3lZ)
 (c3lU 0x31ab8b311b8312bc9a411a3292a0a188543cb29a100c2c488b789654230180090970f2ca86204fc1205ea2590d404a0c14445bcb2a1180bf82847b8965431207d0504f172c8a4602ffc611e2e5950c481f78c153c4b1aa1082af0c8a879654321054e189885421211140c40a2068207e148) c3lZ)
 (c3lU 0x3832a030ab293abb21bc214aa3b190a190854bb42a1188366844b78963452106c691136f0ca86420bfca22ade19148c41a214253b449a29083420c8b7698432510524189421211140c40a088a068207e0c8) (c3lN c3lZ
 (c3lU 0x30bab0843aa0432341b9392991aa18a1054bc321a90849a2c4a978643521093258514f2c8a4621258a1269da10c94423f9224bc53192a08461184987a63425108aa1898092111210c0c20a8291064007e0c9) c3lZ))
 (c3lU 0x8c2ee30c50c6aea808a4ccb2e6a4686241530cea86402aed30aa619d50c8415da60dc3b4a9a1082b9448ab867543210556491809441110c20a407082a007e088) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe02460ca8ce8a8ca4ea86a8c24664212091110a0c08a209406104c038207e00a) c3lZ)
 (c3lU 0x209383a100ab3392a0a3aab118a1984dc33a29180c63244a8b764532018c6311821441285108d04a4089062007e049) c3lZ)
 (c3lU 0x50647507620678134656347745212343210a987634251079940952f0ca84620f122126a1d8d14841e49844dbb41a290826e2489b86754231062a4898112210c0c20a0854038207e0a8) (c3lN c3lZ
 (c3lU 0xaec8a0a268cb0ca846ed04826c6241530cea864212b0922a619d508c4235122544b3a299084ac148a89674523108d4289809441221110c20a4098470207e089) c3lZ)))
 (c3lU 0xca0ca902ae4d2a0e82cd290e6904e6286464150f2c86a4208d52229e259508c411524253c4b2a109822a482a9876543210468781530eca8604273ce12a61d950c804e79c154c3b2a19081ce381a987654302143a689530eca86402874d0a2e9d914c8411998245d3b2298902333028ba76453102464603512eca86420848b22a25d950c0850b162544bb2a1900a162c27b8965342103f651116f2ca84620790a122de595084c0f214145bcb2a10819d82818b9765342102d2491370ce8a462030c9126e19d1484c0619214d43b229810a211c49a8764532014423850f72c8a46207986121ee591484c0f30c143dcb2290819da18198b67452310142289316ce8a426028450aa25d914c8404b864544bb2291880960c4a897645213012c185883421211140c40a2007e407) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xbc328393322bc328a132921a9a09904dc33aa1180cc6c829b86754230198b9034092110c0c10a088a068252034007e04a) c3lZ)
 (c3lU 0x46e0c2a8cea20a8510ce6ea882ca46641530eca8640311560aa61d950c842222c0dc3d3192288443284b69a7342510884309811483221140c2088864019007e089) c3lZ)
 (c3lU 0x5606547056254736463579871214233210a9876542310748991530cea86402e8530ae5a1cd50841cca445c3b4a9a1083654489a7683425106ee4894f2d086a420c7c5229e5a10c9441388a25433ca299082ba0c8a867945231052e1898094111210c0c20a4070207e128) (c3lN c3lZ
 (c3lU 0x74164637067246244653857532152310a9876542310945209441121090c08a2094061038207e029) c3lZ))
 (c3lU 0x8413b2a042bb4b2a1abb0c392321a9891054c3b2a1908332a82a8967542301663503530ec6a4820cc2212a259d148c41961645c4b3aa1180b272c29a786354210642511350ce6a8420b2c922e29d8d49041590c2533cc21a9082650c8b76894325104ba1898212110c0c08a8294062007e148) (c3lN (c3lN c3lZ
 (c3lU 0x28c0393312a8b82b0b29211899a203cc5d22990846d0c8976ba5423108da1898093050a0c849406105202c007e049) c3lZ)
 (c3lU 0x13604756485277242655736254133107b8965423107db408f712ca84260fb6809ee25950840df7500d4c5b2291883ef484a98b64521307de904f752ca84620fc4c11eea595084c1f898145cbb2a1900a7d2448b9765430214fa485891221140c20a4051038207e128) (c3lN c3lZ
 (c3lU 0x62265637675165424873514343120a9867452301954489811421209140c40a2098471007e029) c3lZ))))
 (c3lU 0xe08c206c30e4a50c712c28ca8e8eb0a648241134ec8a642071e412269d914c480e3c8144d3b2298811c7901897a645321038910912f4c8a624071220a25e9914c408e2440d4c3b2a190814b544a9876543120296a85530eca8620452d506a619d50c840c5a8254c33aa189018b502a9867543102316a0352d0ea86420335212a5a1d50c48066a4154b43aa18810cd481a976845321025a88952ed08a62404b510aa5da114c40896a20c54b3a299080e43048a9674531201c8605152ce8a6204390c061e9a5148c405c0a243d34a290980b814287a694521031702838114210c0c4059032007e307) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcacea66c2eca42a68ce8a64864248201411221141088c20a4091078007e009) c3lZ)
 (c3lU 0x70356052170486535465438673241236210a9876435210853111530ec86a420d52122e5e190c944203a425cc3b29920835b444ab86734521064c491821409240c40a1052038207e0a8) c3lZ)
 (c3lU 0x1941d9459d604d4205ca109958d090c50c82e259d508c41849c45c4b3a29900b0a382b8967453210614703370eca68420d58c2269e190d4841bd94453cc329a1082ad18897a68345210556291811441221188a089404a007e0e8) (c3lN c3lZ
 (c3lU 0x765407120673585277346543314265210a798643251089e889811409241120a2094049038207e029) c3lZ))
 (c3lU 0x30ab83b0ab39829322bb14c298921a18905c4b3aa11883098c4b8967542301611185712cea84620c223069e6190c94416644253c34a19288305844b76893524105d8189811441220a089407104a007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeac4ac0ca86c2c8a6624882a641809421241110c40a8492061058807e00a) c3lZ)
 (c3lU 0x7062513645725427434564132653109a7864532108f0511809421090c82a2094064038807e029) c3lZ)
 (c3lU 0x382b132b9828b319293aa2a38a19218844d3b22990839590498a76453021725205314ec8a6024e4a40661e9950c841eb4424c3d3229810bd5882987a64530127ab10352d0e8a4062cb120aa5a1d14804d96240cd43b2a1018b1c3029a8765420136386038214110c0c88a4052039007e148) (c3lN c3lZ
 (c3lU 0x28b2842ba22c38b2b1bbb21a3191909054c3b2a1900c90342a98765432109206838114412090a0c20a4098851007e049) c3lZ)))
 (c3lU 0x10ec64a90ec48cee62a4ec286d064a22a86401512eca84620962212a25d95084c12c441544bb2a1081a58881a89675423104b1089512cea8426096210aa259d50840d2c420dcc3b2a1188258484b98765421304b0905730eca84206961206e619d508c412c2225cc33aa1098258442b98675421034b0883811421240c40a2078007e187) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1662177623026536513254514430a9876324501984289821483211140c40b0289062050807e02a) c3lZ)
 (c3lU 0x2765471763053667257414352341087b9634250189c309221111088c20a9094064058407e029) c3lZ)
 (c3lU 0x59cd945e11c12194919d4918dd5088cc429a5e14c904164a223cdc31a128837b3046a7893425105924892211090c0c10a4052039007e068) (c3lN c3lZ
 (c3lU 0x189cd580991895c51594c550d084c2a25d90d484256484544bb1a2900c99888a987653240194c5098094410a0c10a4098468232007e069) c3lZ))
 (c3lU 0xe0ca80c24e8af06cc8706ea70c4624a8421530ce8a6402af5a0aa619d14c8415eb40dd43b229908353608ab867543210696491809441110a408a062038807e088) (c3lN (c3lN c3lZ
 (c3lU 0xc0e2426ec48046cc2aca8a86a842612091110a0c20a4098468254007e009) c3lZ)
 (c3lU 0x303a9b102a33ba418b41aa3b411a091a8904d43b2a1908416888a98764352106b3091370ec8a4621068d0a6e1d914c841dc1244d5bb1a128840b1848a9675423106a2289821409240c40a1098252007e0c8) (c3lN c3lZ
 (c3lU 0x672463062762541647351355421309a78654321096c511811409120c40a2098268434007e029) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTLRRR : E19B.Tree :=
  c3lN c3lTLRRRL (c3lU 0x1d518c1c9a1559c91e05a5950e18d44c90482629d914c840a74824c53b22989014e90298a7645310229b20330f4c8a642053221261e9914c480a64414d3c32a188114b548a9876453201294a89530ec8a604252950ae25d90d484080a84544b3a299080ef504a89674531201dea05512ce8a6204399406e1e590d484056a445434ba29908085484a869745312010a90550ed286a420519122e1da5508c40912225c3b4aa10981224429a86754321021c609350cea86240438c09e29a4d148404d8a443d34a2918808814487a694521301102858214110c0c4058232007e2e7) c3lTLRRRR

set_option maxRecDepth 100000 in
private def c3lTLRR : E19B.Tree :=
  c3lN c3lTLRRL (c3lU 0x10eca42870ecaa62e84ecec42a70a2c84864201530cea8064219f222a619d50c08433e4254c33aa1900867c82a98675432100cf903530eca8064219f122a61d950c08433e2254c3b2a1900867c42a98765432100cf883530eca864201f7022a61d9508c403ee0254c3b2a109807dc02a98765421030fb803512eca864201e2222a25d9508c403c442544bb2a1098078882a89765421030f1103512cea864201e2122a259d508c403c422544b3aa1098078842a89675421030f1083730eca864201e1222e61d9508c403c2425cc3b2a1098078482b98765421030f0903730cea864201e1122e619d508c403c2225cc33aa1098078442b98675421030f0883421240c40a2078007e386) c3lTLRRR

set_option maxRecDepth 100000 in
private def c3lTLR : E19B.Tree :=
  c3lN c3lTLRL (c3lU 0x693557640761582341876909481583527142320a97865432100bb11152f0ca84620176212a5e195084c02ec415cc3b22990805d508b98764523100baa09730ec8a426017540aa61d950c840309e054c3b2a0190847388a987654302108e709530eca8640211ce0aa61d950c840231c0dcbc3228190857348b97864530210ae68972f0c8a640215cd0a2e9d950c8403018445d3b2a11880603048ba765421300c0605174eca8420617cc06a61d9500c842b96454c3b2a18108572c4a98765432010ae58536f4c8a6420180a226de99148c40301424dbd32290980602829b7a64521030be503370eca864200dc9226e1d9508c401b9224dc3b2a1098037242a98765403210b2391530eca86042164712a61d950c8042c8e14dc3b2a190804b1889b876542310096309370eca8426012c60a6e1d950840c248c0dd43b22990800e148ba87645231001c289750ec8a426003850a69e1950c840070644d3c32a118800e0c49a78654213001c185883421240c4092007e526) c3lTLRR

set_option maxRecDepth 100000 in
private def c3lTL : E19B.Tree :=
  c3lN c3lTLL (c3lU 0x150487607534840879213576246537345326210a978654321006b81152f0ca846200d7012a5e195084c01ae0154bc32a1081834c01b78964503210474916f12c8a604208e912de25914c80411d2154bb42a1908033a08a976854231006740952ed0a842600ce80aa5da150840c19500d433ca29908031848a867945231006308950cf28a42600c610ade61950c8400fa845bcc32a118801f504b798654213003ea056f12ca864200c1222de259508c40182425bc4b2a1098030482a987654321005e611530eca846200bcc12a61d95084c01798154bc32a190802e288a978654231005c50952f0ca842600b8a0aa59e150c8400912454b3c2a1188012244a9678542130024485241120c208c038207e3a6) c3lTLR

set_option maxRecDepth 100000 in
private def c3lTRLLLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x322ba0293c1b93312c1ba10a9b1a084d3db1a92084b7284b98763524018f2489883411221140c40a0892038407e049) c3lZ)
 (c3lU 0xc1d59881519d9e0c51e1521188d048d44826a1d90d4842044424d43b21a890408882a9876453210691089530ec8a6240d2210a6e1d8d50482109a24dc3b1aa1084213428ba76354210840609174ec6a8241080c0a2e9d8d5040a0f980cdc33a9a1083202449b867534120640485174ec86a42103c6122e9d90d4482078c154c3b2a1908350144a98765431206a0285811421240c40a2098251007e1e8) c3lZ)
 (c3lU 0x15d1a0c189d8a1c21c4d95d1950c4c950482e25d9148c41a72425d43b1aa108350308b79863542104f4311811421140c40a2058228807e068) (c3lN c3lZ
 (c3lU 0x63027646240146653757415245331098a765432108f2311811421285140a088a064058207e029) c3lZ))
 (c3lU 0x65067207598141326788546784612433520a98765432014d6705530eca864209a8e0661e9914c841349a24bc53229180a6834279b864325104ce608d4f126a4820974911e2e594d0841330c444db3a1a90826514867b983524104c2289883441221108c10a401a007e128) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc482eca0d0e6aa84ea68a8266c4421809421241110c4092089060858207e00a) c3lZ)
 (c3lU 0x86ae2cc0850e4e6a48ca842ac86621885411241120a2094048838207e009) c3lZ)
 (c3lU 0x5276607455087316544627746314332210a89673542105b3091530ec8a6402cb1a0aa61d914c84196340dd3c31aa10835c288ba867354210696491821409140a108c062038807e0a8) (c3lN c3lZ
 (c3lU 0x26371705646257564375514243310a79864532109311118094410a0c82a4092061038807e029) c3lZ)))
 (c3lU 0x20c5d49916185c09d8e051589d1094c4c25da29140c84a14224bb452281189428429768a4502132850836cf508a0642509212d9ea11408c4a12415b3d4228109942481a9876542310260609530eca842604c0c0aa61d950840c98180dc33ca291880bf244b867945213017e48570cf28a42062fc9069a25d148c405f8c25344ba290980bf182a689745210317e303821511240c40a901a007e1e7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe80caae4c8c2ece8a2eca8462a484261809411221140c20a108c078007e009) c3lZ)
 (c3lU 0xe06ac0a2e408aceae8ca86f06c48246c421350eca6842101e2126a1d94d048203c4154c3b229908347844a987645312068f085750ec6a842101d212ea1d8d5048203a415cc3b2a1908347444b987654312068e885570eca864210c4c12ae1d950c4821898155c3b2a1908282244ab876543120504485811421240c40a2051038207e188) c3lZ)
 (c3lU 0x76841107266506849535872753453243210a986745320171b305530ce8a6420e36606a5e19508c41c62a454c33a29900b89542a9867453210712a83750cea68420d61422e5da0d50841c122455bc329a10829f1889b7683542105562918094110a0c2094064058807e128) (c3lN c3lZ
 (c3lU 0x763041607682344623587534154253210a9678324510938889409241121090c10a2094038207e029) c3lZ))
 (c3lU 0x12b829b32a0322a2bb1ab39209891904d43b229081b04a01ba9864350125629117530ca86024a412061eda514840d7c0a0d5bcb1aa0902f20c868b9a4531025141838413090a0c84a2061054007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2648642c08c24cace482a68a61821441305088c84a089106105202c007e00b) c3lZ)
 (c3lU 0xcac40e680ac8c8ea7084e8264a2641570ec864a211f8a12a2d9d50c8063d8a45bd34219288474144b896745230188a189809485241110c40b028a062007e089) c3lZ)
 (c3lU 0x961d8149d95019d15cd854e0c5050c8269e1914c409c5cc14d3c322989038b9819a87645302171f205350ec8a6024e3e406a5e19148c41eb44254bc3229018bd8882a97864520137b1103730eca84062e3580ae61d950804dc6b00c3d4b22909831718287a9645210362e3038114410a0a8894062059007e168) (c3lN c3lZ
 (c3lU 0x39b283a0b22c1b3bb29b41a22891909054c3b2a1900c8e3429a8672534109164898114412090a0c20a4098251007e049) c3lZ))))
 (c3lU 0x567418562108764065479328564353231420a98764532102d3811530ec8a462049f012a61d91484c093e0154c3b2a1900968a84a98765430212d1505512cea8620459ea066a19d508c40b35024d433aa1098166a029a8675421032cb40334f0ca68420592222a5e1950c840b1c4254bc32a1890163882a97865431022c5103712ce8a6204584b12e259d14c048b09613dcc32291881602847b9864521302c0504f730c8a620457ca05ee1a5148c40921223dc34a29098124242a8b965423102463095172ca8426048c609e5ae114c840af0643545ca291880ae0c46a8b945213015c1852210c0c40a8292061007e327) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2b0338a22c33b11b2bc239198a1129884d43b121a884b82849a876243510940489809441211120c10a4062038207e049) c3lZ)
 (c3lU 0x11a1c1158118a05d952194d4e09c54c8c842a61d9148c4215a4254c3b2a11883654449a87635421086261152f0ca8642101ca2269e190c94421494254c33a2990835b248a98674523107a0489811421209140c40a2038207e0e8) c3lZ)
 (c3lU 0x6307614652735476487952683554123210a986754320166a985530cea86420cd5306a1a5cd14841b22444d3c31a2908358288a79864352106be311809441121090c20a4068807e0a8) (c3lN c3lZ
 (c3lU 0x3282a3b31a34093bb1ac13a0a1191a885cc33aa118848044498a6732541092c2898114411090a0c20a4061058207e049) c3lZ))
 (c3lU 0x735052604756545764247634211332087a6954321056d08974f2c8a6402ac5222e9e59148c0554a42455b3aa19082c030487a9b5432014c0189821441304c82a4052029007e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xaec0aea0e28acc6e88ec62684c64421809441211120c10a208c060838207e00a) c3lZ)
 (c3lU 0x6c4eeca2e10c6904c6aae8c2a8864421421211140c08a408a051038807e009) c3lZ)
 (c3lU 0x1099d805d1411ce19521189d8d544cc88426299d0d4841e54824c533a1a8903ca902a89674352104e3089512ce86a2409c610aa259d50c085c0b42544b3aa1900b81682ba876435210798c09750ec86a240f3180aea1d90d4409e5b00dcc3b21a90833c484b9876435120678905530eca68420c8ca12a61d94d04819194154c33a9a108343244a9867534120686485811441120a408a061038207e1e8) (c3lN c3lZ
 (c3lU 0x71610635574261376754524343210a89764532109303118094111410a0c20a4098268807e029) c3lZ)))
 (c3lU 0x3c1283ac1a31bb2aa334a28c2194c0a1909054c3b2a18902058c4a987654321040b18550f2ca864208ee212a1e5950c4811dc414bc5322988123a88198a76452310375089314ec8a42606ea10aa25d9508c4119a82544bb2a10982335028a976543201448989152eca8604289130ae5e19508c40f4a425cbc32a10981e9482b97865421033b8903730cea84620279112e619d5084c04f2214d3c329a1081fb2889a8765432103c8509350eca86240790a09e2698d508404d86443cd322918809a0c4879a6452130134185811421240c4068232007e2c7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1023b2b933b2b0aa3a8a99a10a184c53b1a1280cc7904a8796532410989109841421090c08a2098468251034007e04a) c3lZ)
 (c3lU 0x22b03210322931b2a29b1908a9a1053cdc2291884454847ab9854321088a611811409304c82a405202a01c007e049) c3lZ)
 (c3lU 0xe0c8a10ca28c8ea8e65048ceac6426642a16f30c6a4820eb14129e2d8d50841a2244543db1a92083ab48498a6754231074c289409211120c408a058234007e088) (c3lN c3lZ
 (c3lU 0x18901d5995019cc6158d5d08550cc8842a5e190d48064caa153cc3192a0849e184a89673245108942898092111210c0c2091064058207e069) c3lZ))
 (c3lU 0xeaca80a90ec50e62acce850ca628646421512ce8a6420cb8e12a259d14c805949c154c3b2a1900b3434289a7635241064c609350ec8a4620c7ca12629d950c8414d8c44c53b2a11882da18498a675432105d0291411241121088c40a2098207e108) (c3lN (c3lN c3lZ
 (c3lU 0x2838b0313833aa29b32a39299920a19085cbc322990848cc04b98675432108d6889421241090c40a2091050838207e049) c3lZ)
 (c3lU 0x6504736632756747894133685214325210a98765423107e6985530eca84602fcd306a5e1914c841f294453cc32a19083e5188a8796543210670191811441221108c20a4068807e0a8) (c3lN c3lZ
 (c3lU 0x31ab1b3933c231abc2a08a922190854c33aa1180c87244a8967452301920289809411221140c20a4099070407e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLLLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x151d8580dd1895591d90cc855084c2629d90c94425e482544bb1a12884978448a796453210976511811441120c08a2098268434007e069) c3lZ)
 (c3lU 0x19c954119c18d5e18519521508c50c8c4829e25914c84213c4253c4b229890427882a78963452105370894f12c68a240a6e10aa5e1950c0860a2a254bc32a1900c14542b8976453210852a09712ec8a62410a540ae25d914c40a14280dbcc321a908345444b798643512068a885536ec68a42102cc12a6dd8d144820598153cc329a10827a144a79865341204f4285811421240c4092058231007e1e8) c3lZ)
 (c3lU 0x2133b832a301a0c32a3a413b298a999108544b3a99208360844a9876543210636d0534f0c68a4209eca22ae1d8d09441519424d3b41a2908343248ab768352410698489811421140a088a064038207e0c8) (c3lN c3lZ
 (c3lU 0x81d585d1d95d19951589d04c94cc429e5a1148c0634c224dbb42a1908484248ba8675423108e4489841421110d04a088a064038207e069) c3lZ))
 (c3lU 0x40657068713043765478435453623152120a879654321052f81152ed0a86420a52122e25d94c90414b2825c3cb1a9208295484976a854231050e189409241120c408a068231007e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6e2caccae4e2a8a8ea48c8642618114412090a0c20a4098868251007e00a) c3lZ)
 (c3lU 0x15819cd58dc158d159cd90508c904825e2990c944232242353c49a920845724478a693542108be291885421209140c10a407021a007e069) c3lZ)
 (c3lU 0x1c19501855895e115959d0e5c90cc850c842a1e59148c41e2c4255c33aa11883ab244b8976452310594189441221090c20a0894070207e068) (c3lN c3lZ
 (c3lU 0x1238391aa300abbb2a21ba89b2091854c3b29920848860487a9653421092e3118214112090c0a4098468252007e049) c3lZ)))
 (c3lU 0xac08e3006f0c40c6af086aca8a90c44682241512eca864207771226de1950c408f56224dbc32a18091eac42b9876453210421811730ec8a642083f012e61d914c48107e015cc3b22988120ec019a8764532013ed289350ec8a60427da50a1ee5914c84106c8243dcb22989020d90287b96453102419203512eca8642062a122a25d950c8407ac22544bb2a18900f5842a79b65432104169094f36ca8624082d20ade25914c84086a245c3cb229908091444b87964531201228853570c8a642081cc126ae1914c4810398144dbb2a118808714489b7654213010e285421140c40a2058231007e307) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xacae24e0c6aa68ac4e8c24868c6421441221109090c10a4092048838207e00a) c3lZ)
 (c3lU 0x38321832a093b1bb2b2993b3a98a89190a054bc322990843e888b976854231087c8894412090a0c20a1094078007e048) c3lZ)
 (c3lU 0x3830a02b0b193a43abcc0a9229b291a190855c3b2a190837b288a8b764532106f6311441221108c20a4089068807e048) (c3lN c3lZ
 (c3lU 0x735676406175678764264534215313208a976542310929109811421240c40a2098251028807e029) c3lZ))
 (c3lU 0x706155805846367845234578624423231109a876542310641409750eca84620bfca1269da114c841619245d3b42a11882b724498a674352106282918411110a0c20a0898264007e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x506731676250456564753214432130a987653420190d8112211090c0c20a4098468251007e029) c3lZ)
 (c3lU 0xd5d8d411599c9944d518508850c2a61d95084c1f160154c3b2a1081be1c019b8765421307a6485421241188c40a9092070207e068) (c3lN c3lZ
 (c3lU 0x33a83aa32830bba33a1ab2298a19191084dc3b12a1884a03049a8672534109184898094412110a0c20a4051038207e049) c3lZ))))
 (c3lU 0x14185c421d90151d9cd51e14ca5909490cc842a61d950c840d4e0254c3b2a18901a9c02a9876543102351803512eca8462056e412a25d95084c0adc8154c3b2a19081704c8a98765431202e2989530eca864205c530aa1e5950c840d3a445c3cb229188197484b879645213032e90570f2c8a620460d206a19e514c840c8a2454b3c2299080f0444a96784531201e088534f0ca8642066ca1269e1950c480cd94153cc32a1908164188a8976542310160309512eca842602c060aa5a1d14c8405d06454b43a291880af0c4a968745213015e1854111210c0c20a4068207e2e7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x18d95d4d8109d854d8d5049510c842a5e190c94065e1424c53b1aa1084bc188a798643250196a309809411221140c20a4098268407e069) c3lZ)
 (c3lU 0x195411a1c41da10dc99952614c8850cc84261e99508c421c32443d4b2a118843664287a9654230186cc8334f0c6a84210a1822a61d94d084182a24454bb1a29083e53089a786354210584491809441221110a4052038807e0e8) c3lZ)
 (c3lU 0x398ab392b0b8391c0b2392321298a184d433a9a010ab08488a9675430214d5085152cea860249aa106e29d94d0085582445cd3b2a1810a6a482b9a765430124d4903172cea86042bdc90a2e59d50c0497b920d4dbb2a1810af7182a9b765430125ee303821509240c40a886101a007e148) (c3lN c3lZ
 (c3lU 0x27655487167564084637623431531220a978643521090a58952f0c86a421218b0a29e59148c424d9424d433a9920847f244986a7542310896189841209121090c20a8291064007e0a9) c3lZ))
 (c3lU 0x141d89811c619501d95e10d54d88c50c8482a5e190d48417460454c3b2a19082e54c4a98765432105c49854f12c684a20b81212e1a5cd14841512245b43ca992082c6444968a74523105101892091210c0c40a2068251007e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x240a8ad06e8cec68a8e4c8a62644218094212110c0c10a2094060838207e00a) c3lZ)
 (c3lU 0xb80b9811b23b1312bb28929a2289853c4b22990847a484a78964531208f4905350ec8a64211109126a1d914c482221214c53b2a190845614498a765431208ac285883411241120c40a2070219007e0c9) c3lZ)
 (c3lU 0x7570346306721845764653724514235210a97863452107a491152cf06a8420d95122a619d508c41931824d3c31a12883cc2849a7683425107a04898094111210c0c20a4038207e0a8) (c3lN c3lZ
 (c3lU 0x433b283b20aab3a31c3a4229a1891891054bc322990848d2c29a8675423108f84898412111090a0c20a8291064007e049) c3lZ)))
 (c3lU 0x7062407356063281765485423625481534210a9876452310407109530ec8a426080e20aa619d148c4101c2254c33a29098203842b9876542310406909730eca8426080d20ae619d508c4101a225cc33aa1098203442ab87654321048c611570eca84620914c12ae1d95084c1229815cc3b2a1908240288b987654231047e509730eca842608fca0ae619d50c841201245cc33aa118823f244b986754213047e485811441220c20a4038207e227) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe6c6a0ce8e4ca2cca8a284428661811421241182c40a8492048831007e00a) c3lZ)
 (c3lU 0x502377166520245745356614432130a98763542108a78112091210c0c20a4098868251007e029) c3lZ)
 (c3lU 0x2578615582306745714653663443210a9876542310775809530eca84260eeb00aa61d950840ddce00d44bb2a118839e904a897654213073d20514f2c8a4620df8a1229e591484c1bf141544bb2a11882e5184a89765421305ca3054111210c0c20a4099068207e128) (c3lN c3lZ
 (c3lU 0x9d41c995180c55d9514d8c591048c2a61d8d508425430443d4b21a90848d18887a964523108d2309809421241090a2098468254007e069) c3lZ))
 (c3lU 0x38329830a9b2bb4292bc124b9a3120a190853cb41a920833f844b789635421067c91172f0c8a4620c50a12a25d950c8417f0c453b449a290833a0c8b6798432510544189411221140c40a088a068207e0c8) (c3lN (c3lN c3lZ
 (c3lU 0x56375076278416652764635142343210ab6785342108b44898092410909108a062054038207e029) c3lZ)
 (c3lU 0xaec4a0c2e0ecac9072ca906e84862462414f12c6a4820ba2112a5e19508c41f4aa454bc32a1900bf9542b8a7654321080ea116f30c8a6420d49122a2dd8d09442031824c53b229908322148a7b864523104dc289821411240c4090858232007e108) (c3lN c3lZ
 (c3lU 0x30bb3b0409192b123bb21921aaa1884d5bb1aa1084b4308ab7865432108f0491883409241120c40a2091038807e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLLL : E19B.Tree :=
  c3lN c3lTRLLLL (c3lU 0x3389a43b412c20b233a83c8c13229a9099905cc33aa18810c0a84b9867543012181505530cea862042fea066a19d508c405f5024d433aa10980bea029a86754210317b403172eca864202f2322e259d14c4085dc625c4b3a298090bb8c27a986435210175110f530ca864202e6211ea61950c4805cc413d4c32a18810b88817a96843521014b090f50d2a8642023e111ea1a550c48047c215d43b2291880b7604ba87645213016ec0536f0c8a46202d8a126de191484c05b1414dbc32298810b5281a7b965423101683094f72ca842602d060a25add14c8405986434d5c22918808d0c469ab845213011a185841220a829206104c007e347) c3lTRLLLR

set_option maxRecDepth 100000 in
private def c3lTRLLRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x720416765867435564873525413322109a786354201964a89530ec68a4212d550ae25d90c94425c28254c3b229188480444a8976254310928289811441221108c2094061058207e0a9) c3lZ)
 (c3lU 0x195521d9c19441a1491a10e15cc890c4c482ae1d9148c42129a255c3b229180c23342ab876452310846683572ec684a2107cc12ae19d0c9441db9224dd3b1a92083eb18489b764523106ac289809441221190c10a4052007e0e8) c3lZ)
 (c3lU 0xca0ea4ca8e2d100c86eac68ca4e86422641730ec8a6420d65812e61d914c481acb015cc3b229881358601b978643521066090972f0c86a240cc120ae25d914c0856a9a25c4bb229900ad5342b98764352106ae609730ec86a240d5cc0ae61d90d4409ab180d4c33a9a1082ff244a98675341205fe485712eca86420a2c612e25d950c481458c15c4b3aa1908267144b89675431204ce285811441221182a408a051007e208) (c3lN c3lZ
 (c3lU 0xce84c40c68a2c48ea86c62aa824618094110c0c20a4098268832007e009) c3lZ))
 (c3lU 0x7546568174654808723725645321332140a87695342104e50912f70c864a209ed411e6a18d490413f1824c5b3a9a10826214876b983425104f2289421241108c108c058232007e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3657654167762575321544312308a9762435019883098114092210c0c20a4098468251007e02a) c3lZ)
 (c3lU 0x3831282b23c328a393322a2b8a19199084d3b4291a08459a04ab6875432108b05098412111209108886404a038207e049) c3lZ)
 (c3lU 0x80635650653874745168534437641223120a89673425107812094f2d0a84620ec2112a619d50c805719c14bdc32a19082df188b7a86542310756309841411120c08a209822c007e0a8) (c3lN c3lZ
 (c3lU 0x460635356615256634123524410ab76854301295cc038414113030a0a8892064058407e029) c3lZ)))
 (c3lU 0x7046505476286546094813452776351323210a986754312027f309530cea864204fe60aa25d950c840ea482544bb2a18901d4902a89765431023a720334f0c8a462053221269e191484c0a64414db43aa11881d56049b6875421303aac0534f0c8a6204701522a61d914c804e0aa254c3b2298109c1542b8976435210340a11712eca8462063d412e25d95084c0c7a815c4bb2a1881180501a976843521015a89172cf08a4620215112e59e11484c042a2143d4b1aa10810d18887a964523101b63090f52c8a426036c609e29a4d148407d0a43cd342291880f414479a684521301e82858214110c094062058207e327) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x28e40e4606c284c2ca6c4a2a8861811441285120d04a408a061018807e00a) c3lZ)
 (c3lU 0x38a30338ab009bab923229a2b9129a190855c33a9a1083533089b7683542107964918114090a0c20a4054038807e048) c3lZ)
 (c3lU 0x26804a68c4eaec302eace84ca428661134cea840629d610a2699d50804d3ac20dd4bb2a1018a75482ba9765420134ea903570eca840629d4a0aae1d950804d3a940cc5b3aa1018a7514298b675420134ea283821441308c88a4062019007e108) (c3lN c3lZ
 (c3lU 0x20d941c518d1d5a2151da14d1448c8482a61d950c806351a145cbb11a2884a03048a97645231093c309811441221088c20a4098251007e069) c3lZ))
 (c3lU 0x74507523866516527532674123443109a86734510255f09152ed08a4206a3a106ea19d14c0858e3015d43b229081b1b601a8b67453201634a09516ce8a6024c65406ea5a14d08418c2245cd34229908317444ba96754310262c8838415092209206104c038407e128) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x682c4ecacaac86ac426842861809411241120c40a2098468250831007e00b) c3lZ)
 (c3lU 0x2454145d195214d81d15c50d98d088c482a61d894d042413025b4c3921a88481444a79685243108d8289841421211108a209107024c007e069) c3lZ)
 (c3lU 0x56506831762738576275644753431224109a8763542106b2c11350ec8a4602e4150a9e5a10d48418322443d4b29920831f18497a6834251069c2898094412110a094062058207e0a8) (c3lN c3lZ
 (c3lU 0xd4159a148d5d166085cdd185188c9042e5e18d50842459425bcc31a2908480184b98764352109021898094212110c0c40a2091068207e069) c3lZ))))
 (c3lU 0x1c145995a4214491d6450e158d11c9908cc842a5a1d14c804bcd8254b43a29810979b02a96874531022f1603530eca846205de812a61d95084c0bbd0154c3b2a1881175a01a89674523102ef209512ce8a42605de40aa259d14c408bac80d44b3aa1908172388b67985431022e67096cf30a860245cce0aa61d914c840b91a45bb44a29881173344b76894530122e6685730eca864205bcc22e61d950c840b71825cc3b2a189016e302b98765431022d660352f0c8a64204e8a22a5e1914c8409c94254bc3229890139282a97685432102d249152ed0a8642049c912a5da150c4809392153cc3229908169188a798645321024e3094f30c8a624049c60a9e5a150c8409d0a453cb42a1908139144a79685431202722858111210c0c20a4098207e3e7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xca0ce840ae2c86eca890e4628466a421811409221140c20a4051038807e009) c3lZ)
 (c3lU 0x919dc18d594d91da56050e1d504d508482ae1d9508c41f646455c3b2a1180bfc8c2a978653421084f111530ec86a420b6e1226e1d914c8420ca624dc3b229180c1a4c2b9786532410810909730eca64820ba51126add8d09442050c25d3c31aa1082f40c89a7864523104ce189821409240c40a1068252007e168) c3lZ)
 (c3lU 0x40576673585650983173674546313242210ba7685432106e7309530eca86420dba60a6a1d94c9041a448254bc31a920829c884a97865432016f4a85750cea86420ddd422a61d94d0841b40c45d43b2a11882a5184ba867542310516289841421090c0892064058207e128) (c3lN c3lZ
 (c3lU 0x6cc2a0c6aae4cce86c8e482a864214212111090c0c40a2099068207e009) c3lZ))
 (c3lU 0x20ce410ae8cca90ec6ca26ee84aa866424152f0c68a420b67022a61d950c80567a6154c3b2a19082cf4c1b78695432105928912211090c0c20a4068851007e088) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x567736506137246465214345123089a764253019883098094412110a0c20a4098468251007e02a) c3lZ)
 (c3lU 0xb80ab393282143290ab211aa2189853c4b1aa10847348889a763452018da291883411241120c40a2070218807e049) c3lZ)
 (c3lU 0x1941d945d519591cd9224ca1491084cc842a61d9508c41dca6454c33aa1900bbb4c2a986754321077698350f2c6a8420f45222e19e54d0841e3a2453cc321a9083b1188a869745321060a1918094111210c0c20a4068807e0e8) (c3lN c3lZ
 (c3lU 0x8dc1c999c9950098d914514d04c825ea1950c40a52c80dd3c32298814a5601796ba34501294a183889411120a109407044c02a007e069) c3lZ)))
 (c3lU 0x19cd51941914de15c6189cd2260d485088c42a61d950c8411b60254c3b2a1890236c02a9867542310119089530cea8426023210aa61d950c084aa1c254c3b2a1900954382a98765432103be691530eca860427b0d12a61d950c804f61a1455bb2a19082403088ab7654321047e609156eca862408fcc0a2add950c4091f180bd44b2299081f22847a8964531203e4505152ec6a84206809222a5d914c8407c122454bb2298900f824278a965432103e4308f152ca862407c860a269d94d0840d00a444d3b2a19080f814489a765431201f0285441221110c20a4098207e2e7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc6028caa70e8ce868acea8246c4421809421211140c4092089060858207e00a) c3lZ)
 (c3lU 0x465208673167576624635123544310a7b8654230189aa098114852411208c062050838207e029) c3lZ)
 (c3lU 0x293a32b2ba2c2303b21b9a909a1891054c3b2299083b6c08a98764521036f3802f72d0a86204dac906a6e1914c049b58c0d3dc329a0903a80c87ab985420135bc1835092210c0c40a8492061007e0c8) (c3lN c3lZ
 (c3lU 0x80c510ce6a8c0ca2ec6aa4e82a6486241512ec864a2127a412a5e188d144230c4254bc321a900ca6542a8b762543108b42898414110a0c0891064058232007e089) c3lZ))
 (c3lU 0x6146185776245736069812754354323210a9876543201508985530eca86420a11306a1e5950c8419ca444d43b2a190833728898a7645321066e311441221109090c20a4068807e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x62607146540584374657362513432210a978645321091ea8952f0c8a640323550ae25d88d504246282533c4922988481444a89764253108b22898412111090a0c2091064058207e0a9) c3lZ)
 (c3lU 0x1d85041d8814d99215d1d61490d48d0c4829e61914c80600aa153cc3229908401541b798635421079a891809441210c2094058832007e068) (c3lN c3lZ
 (c3lU 0x131b302429392bb0abb1aa98a0a1184dbc31aa1084b3288ba7863542108ea491821409283140c40a1098832007e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLLRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6336503687476265176455142214309a876345021968605350ec68a0252dcc06e9e190d48065a1425d3c321a8814b7281a98765431028e0483811421241184c40a8892031007e0a9) c3lZ)
 (c3lU 0x1ba3312818b32a3a29bbb22a8921890544bb2a1900c30c04a987654201385f803512ec8a6420cd211229e590d48420a1444d3c32a19083f528487a96543210820309421211140c40a2098468207e0c8) c3lZ)
 (c3lU 0x60157074504562785627653473634213210b98675342106cb809730cea68240d9700ae619d4d0409b2600d4bb42a1908363844a97685431206c708572f0c68a420d89212e5e18d14481b12415cc33a9a108346304b986753412068c605730eca68420a54a12e61d94d04814a94154c33a1a90826e244a98674351204dc485441211120c10a208c038207e1a8) (c3lN c3lZ
 (c3lU 0x506737616520645654536214432130a9876534021935805530eca6802526700669e18d148064c5024d3c31a2881497a0187a964530128c0303221141090c20a4098868451007e0a9) c3lZ))
 (c3lU 0x1c185406195151d995cdd5250de090cc8482a61d950c8415b62154c3b2a19082b5c41a98674352105690912f16c864a20acd21299e24d49041512223b5cc22990828614876a89352410548289409221140c10a407021a007e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6cc2c4a0ca8ac86aca4288642618092111210c0c20a4098268851007e00a) c3lZ)
 (c3lU 0x300baa8bb12832a0bb2b2121a1909854c3b29a100c69c0887a965423108b6309221141088c20a4098468251007e049) c3lZ)
 (c3lU 0x19591d46009d55d91d2608d5a0d0c48c842a61d950c8419426454c3b2a19083294c2a879654321078c911512cea86420f15122a1da50c9441b32224d43b2299083b0288a98675432105881914212111090c0c40a2068207e0e8) (c3lN c3lZ
 (c3lU 0xc20e6470aae8cd0f26868aea864c4221809441221090c20a4091068807e009) c3lZ)))
 (c3lU 0x40657061875057826465476435843213232109a876453120443889350ec8a642088710aa61d9508c411060254c3b2a1098220c02a987654310243f803530cea84620466112a619d5084c08cc2154c3b229908213488a78965423103fc9094f12ca842607f920ae619d4d08408c2245cc3b2a1188116444b987654213022c885174ec8a6420878c122e9d914c4810f18145bcb29a1082102888b7965423103e050916f2ca842607c0a0a6e19d4d0840d31244dc33a2918810a2449b867452130214485421211140c40a2038207e2a7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x20eac084e8e2a4caceca8846ca664212091210c0c40a1090862049038207e00a) c3lZ)
 (c3lU 0x6504736631756746754386375124315120a9876345210880891809441221110c20a4078007e028) c3lZ)
 (c3lU 0x32839a01b92b239b3aa432138a192908543cb22990839b4849a86735402170e491350ce8a6420a789126299d4d0085c38a44c533aa190829e144a98765432104ec189885441221110c20a4070207e0c8) (c3lN c3lZ
 (c3lU 0x31230340ab2bc1a3a29c213aa099909054c3b2a1900c87342a987654321090e6838114092210c0c20a4098851007e049) c3lZ))
 (c3lU 0x70256501730483676545643537241326210a97865432105c310952f0ca86240b8620aa5da114c8414bc2254bb4229890297842b986745321064cc09730ce8a6240c9980ae619d14c40992b00dc4b3aa1908324504b8967543120648a05530eca68420c88a12a61d94d04819114154c33a9a10830b244a98675341206164858114412209408a061038207e1a8) (c3lN (c3lN c3lZ
 (c3lU 0x713686265068512468755783542143320b98765432018fd305730eca864211f6606269d8d5084244c825cc3b2a1900c841c2a89763245108a8289821441090c82a1094062050807e0a9) c3lZ)
 (c3lU 0x9c59959c146110dd921461d50d0d484c82a5e19508c05f446154bc32a11883e88c1a789635241075f089734ec684a20fa8c12a5e19508c05f496154bc32a11883e92c1b9876542310556489821411240c40a9090832007e0e8) (c3lN c3lZ
 (c3lU 0x26026354767157245376513441230a987635421095ac118094212110c0a2098268854007e029) c3lZ))))
 (c3lU 0x1419d0115cda1950c261c59d215d90c4c88842a61d950c480d8cc254c3b2a19081b1982a8976543210379209512eca862406f240aa25d950c408ddc80cd3c32299081298849a786453120253105530ce86a4206d9822a61d914c8409430254c3b229890128602a9786543102366a8952f0ca860246cd50ae25d90d4840d328454c33a29908187504a986745312030ea05530ce8a62045ed406e19e5148c40592225c33ca290980b244287a963452102c83110f52c8a46203086121ea591484c0610c13c534a2918810214478a6945213020428582144109094062058207e2e7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xca0ce2a4c0a6eca8ac86684284261809411241120a2099068854007e009) c3lZ)
 (c3lU 0x19c995c121896004d19095961c8d054cc842a25d950c805ee9c454c3b2a11883de382a897654320185e691530eca846210c0d0a2a5d914c842101844d43b1aa108416288a98675432106b2491314eca68420fd8622629d94c9042138c2544b3a299083c0148a89674523106ee289811409221140c20a4098207e168) c3lZ)
 (c3lU 0x293a3b02328329ab1ba3b210a19891054c3b229908387c08a987645210370d802f70d28a4206dac906a2e5914804db58c0b4dc52a18902f20c879ba85420134c81835092210c0c20a8494061007e0c8) (c3lN c3lZ
 (c3lU 0xca8d0e40b0e2ce46c8ee6a82684a6421811409241120a2094049038807e009) c3lZ))
 (c3lU 0x3b18bb2c0a2ba3030c1413b229922990985433ca9a1082c184897b684352105de291421209140c108c058832007e048) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x248ec0ca8ecaa86b0e64a68c264421809441211120c10a2094060838207e00a) c3lZ)
 (c3lU 0x1c0d1818558915d9a095d1d4d4850c84c2a619d4c90423e4223dd4b211a88471184b86a7453210884189441211120c08a408a068251007e069) c3lZ)
 (c3lU 0x2b1b4283a3232b983a32b29ba1890910543cb29a010bb6488a97864532105d6909152ec6a8042ed8c226a1d950c8417598243d34aa11882b6144786a945231056c189821441305090c82a4052007e0c8) (c3lN c3lZ
 (c3lU 0x32b831231b2428bc29a313a8a11a99084c53b11a28849f18498a67234510944289809421141090c40a2061058207e049) c3lZ)))
 (c3lU 0xe0ca80508c642ecca70b064f0c6e2a642a281530eca860428bb112a61d950c8051762154c3b2a190822ec41a98765432104b1809530eca8624096300aa61d950c4092c600d4c33aa118824d844a986754213049b085530cea84206936106a1e5914c8412ba42543cb229890257482a87964531024ae903530ec68a420959122a61d914c8412722254c3b22989024e442a987645310249c883441221110c20a4078007e207) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x40e8cc6c2cae4c6a8e2a648a6821841409090c82a1092062054038807e00a) c3lZ)
 (c3lU 0x291bba812a32931a8bb20b21a1098544b39a2908453848b976854321089c491821409140c40a109887022a007e049) c3lZ)
 (c3lU 0x2cc40ce26aec4a80f046ac82a4688261512eca86420e14c22a25d950c481c2181544bb2a1881384301a879645321076a51150f2c8a6240de0a0aa1e5914c409bc140d34bc2a19083b5148a69785431206f02854d2f0a86204de050699e6114c841c2864533cc2298903840c2a6798453102708183811489241120c40b088a007e188) (c3lN c3lZ
 (c3lU 0xc24e0ac40e2aac4e8e82ca8462866172ed0a6840318c9229e618d50806318c453b4c22990846d0c8a8976432510948189811441285120d04a208c060807e089) c3lZ))
 (c3lU 0x765460475507318256674246531233241098a67452310691209512cea86402a69a0aea1d914c841a3b045d43b2a11882e02849a867453210686491821441110a4088862038207e0a8) (c3lN (c3lN c3lZ
 (c3lU 0xc40ac808acce486cae86a26a84624170f2c86a4211ed22269e18d490424992244db3a9a100c5714876b9835240188a289885411241108c40a207021a007e089) c3lZ)
 (c3lU 0x38ab202b3b2c132ba9ba442131921988905cc3b229180c108c2b798653421082ca116f30c8a6420c7d12225e99508c42059424c3db21a9083ac0c8b78a643251061a189809411240c2094068232007e0c8) (c3lN c3lZ
 (c3lU 0x33b1a8338c239330aba29a9a110a184dc3b1a92084b6304ba8763425018ec489821411241184c40a8290832007e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLLR : E19B.Tree :=
  c3lN c3lTRLLRL (c3lU 0x5036760417806527436559824367434123210a9876542310243809530eca8426048700aa61d950c40890600d44bb2a118811f904a897654213023f205530eca86240379312a61d950c8406f2615c3cb21a908118488a978654321022a90952f0ca8624045520aa5e1950c40889a40d4b3c22990811d444a967845312023a88536f0c6a8420420a2269e1950c8407b9424d3c32a18900f7282a798645321021a311512ec8a4620244612a25d91484c0488c154b43a291880820c4a9687452130104185441121090c20a4068207e2a7) c3lTRLLRR

set_option maxRecDepth 100000 in
private def c3lTRLL : E19B.Tree :=
  c3lN c3lTRLLL (c3lU 0x21cc9581485da119ce15951ce58a6150d04c842269d950c84038c8444d3b2a118807190489a765421300e3205134eca864201a2222269d9508c403444244d3b2a109806888289a675432100d1091134cea846201a21122699d5084c03442154c33aa099005a688a98675431200b4d09530cea86420169a0aa61d9504c802d32454c3b2a189005a644a98765432100b4c85570eca864201c1822ae1d9508c403830255c3b2a1098070602ab8765421030dec03750eca86420139222ea1d9508c40272425d43b2a109804e482ba86754321009c891750cea84620139112ea19d5084c02722155c3b22990804e288ab87645231009c509570ec8a4260138a0aae19d14c8402712455c33a2918804e244ab86745213009c485821440a4062038207e3e6) c3lTRLLR

set_option maxRecDepth 100000 in
private def c3lTRLRLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x86c46ae208ac8ceaae68ac2486241811441221108c20a4098469007e009) c3lZ)
 (c3lU 0xca04ce8b0082cc46eca88ea624866a21512eca68421085422a25d950c8420ea82544bb2a189041e502b79864523017e89096f30c8a6240f8d20ae25d8d50805c0a245c4bb229180a9a4448a796452301844509841485221110c2064038207e108) c3lZ)
 (c3lU 0xe26cc0ae48ce46ead0e90b06c88a462241712cea68420c191222add90d4841ab9845d4b3a19288350304b8a76432510644309809441110c20a405822a007e088) (c3lN c3lZ
 (c3lU 0x5765054605465762373622314134209b7863452018c851156f0c6a48031eca125e9a10d48423d8a453b4c1a29084570c8a69785324108be1898114213050c0c82a0892064007e0a9) c3lZ))
 (c3lU 0x833a822b942b91ba2b32a4c309a11b189054c3b2a1188276c42a98765423104eb883530eca864209d3022a619d508c41362224d433aa118826124498a674523104c2289441221108c20a4070219007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1670263652656276355234144310ba876542310988a09821485211140c4089062050838207e02a) c3lZ)
 (c3lU 0x3132902b9b20bab91bb20aa1a18904d3c322990845328897a865432108a6311441221109090c20a4098268807e049) c3lZ)
 (c3lU 0x18515e059c9619cd0214649d90d14c8c842a61d950c84196a6454c3b2a1900b2e4c2a987654321065c98350f2ca86420efd222a259d50c841df2244d43b2299083af288a98675432105821914212111090c0c40a2068807e0e8) (c3lN c3lZ
 (c3lU 0x2cc40e480c2e6ce4aec826a4828a6172ed0a684031f49229e6194d08063e8c453b4c2299084480c8a7986342510924189811441285120d04a408a060807e089) c3lZ)))
 (c3lU 0x1c0c5805d91d4a0da15d6190da69209508c842e61d914c084e8c625cc3b2299009d18c2b98764532103a318352f0ca84620732212a5e195084c0e644154bc32a10819cc881a968745231033308952d0e8a426066610aa5a1d14840cccc20d4bc32a18109d1544a97865432013a2a8552f0ca86420745506e61d9148c40e62825cc3b2290981cc502b9876452103398a03730cea84620665112e619d5084c0cca215cc33aa10819994419b876542310368489370eca842606d090a6e1d950840cda120dcc3b2299080ab144b9876453120156285730ec8a62042ac506a5e1950c8405586254bc32a18900ab0c2a9786543102156183811421240c4092071007e367) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3126061404235626155264314530ba786345201980509811483221140c20b0288864019007e02a) c3lZ)
 (c3lU 0xc906e06e2ce0ca8cab08470cae4a2448621750ec6a842107d222ea19cd508420fa2455c3b29a10841f288ab86753421083e491821441210c08a4062038807e088) c3lZ)
 (c3lU 0xea2820f048c4ee6ad0d26aca86c64a8241809421240c40a2068819007e008) (c3lN c3lZ
 (c3lU 0x3282b8b23b28321bc32a3c29a190990905d4bb21928849f504ba97642351093a2898214412111829108c062050807e049) c3lZ))
 (c3lU 0x380ab04328a12b3b8a3431a22c1a19190a8545bb1aa10830d508a7b86352410616a096f12c6a8420c3d2222add9508c41531824c5b3aa19082dc14896b78452310510289411221108c408a058234007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8c2ec88cc4ac8aa246468a621841421211088c84a2091060854038207e00b) c3lZ)
 (c3lU 0x56658217053665727547834243143120a87965423108fe909421211141088c40a2070219007e029) c3lZ)
 (c3lU 0x1861915895d005c99e2544d58d0d14848c229e594c90419b9424c53b2a11883951c498a76542301728385314eca84620e507061ea594c9041e08c23cd341a92082cc144976a85324105821898094412110a0c9094062007e0e8) (c3lN c3lZ
 (c3lU 0x32b83293b298c329ab22ba10a11a19084d3c32192884962849a7684325108a04898092111210c0c2091064038207e049) c3lZ))))
 (c3lU 0x1945d950219c4951625cc54a5a11cd0c8c842a619d508c40bae0254c33aa1098175c02a98675421032eb803530ce8a46205d2412a619d1484c0ba48154c33a29081974901a98675430212e0709530cea864025c0e0aa619d50c840b81c0d4c3b22981095a344a98764532012b4685530ec8a6420568d066a1d950c840b61824d43b2a189016c3029a8765431022d860334d0e8a6420594a1269a1d14c480b29414d343a298811652819a76854321026a48934ed0a862404d490a69da150c4089a920d44bb2291880e3184a89764521301c6305512ec8a420638c606a259d508c40b10a2544b3aa1098162142a89675421032c42834111410a0c20a4099007e367) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x3a2033ab1828b3932ab218a9191a085d4bb29a100cb6188ab97653240196e309811421285140c08a2064058207e049) c3lZ)
 (c3lU 0x32b9b8b28323bab32a13a9a209119884d3c322909843788287a96543012869103134ec8a4206dc21069e6194d040a0a24453cc32a18813f94818b976542013864603821441210c84a4052038807e0c8) c3lZ)
 (c3lU 0x102cea08ea2c08caaec8a6cd0e7264846241512ec8a4620daf10aa25d9148c41b5620d43db1aa108293488a78b63524105669096ed30a86420d09122d9e61508c419d2224533c9a920836724497a68354210518291411209120c20a407021c007e108) (c3lN c3lZ
 (c3lU 0x26804eccaa68ed0f064aec8a8c462421730ec684a211a1212e619d0c944245a224c53b192a0849518498a673254109362898114091210c0c20a4061058207e089) c3lZ))
 (c3lU 0x300ba82a38c4a32c29b32a0ba1b1219909054c3b2a11882a9c42a98765423105518834f12c68a420b230229e258d4904163a42544b3a291882c644498a67542310548289409241120c40a2070219007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc1383b082b929330aa91a18a2185d3c32a19084c528497a6853421098a289809485221110c10b048a06401c007e04a) c3lZ)
 (c3lU 0x5e1599c16119e19519451d2108c84cc82a61d8d1484237541544b39a2900c6da819a6874235108d94098412110a0c20a8291064018807e069) c3lZ)
 (c3lU 0xa2ce0ec2ac8b0e2ca90a870e6c86464421512ce684a20ec6112a619d508c05b934154c33aa1188372681b987643251079a909811441120a208c060839007e088) (c3lN c3lZ
 (c3lU 0x13b32bb1902b3a3a2b2898a9a219084d3b41a29084aa248a89675342108a62918114091210c0c20a4098870207e049) c3lZ)))
 (c3lU 0x9ba2b993a1333a881a32954c21b290a1844d33aa01909e184489a675410323df085134cea820467be106ea59d50c084f0a245d4b3aa00991ef442ba9675401233de883570cea86042784922ae19d5004c8f792155c33aa00919ef24198b675403213c2289316cea820647bc50a62d9d50408cf78a0d4c3b2a10981470c2a987654210328e183821441310d08a4062007e1c7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6473655746056474365123412320ba87632450198c289821485241110c40b0289062050807e02a) c3lZ)
 (c3lU 0x32a1b28132322819322b189092298434dd2a19084490c8687ba4523108921894093050a0c82a109405202c007e049) c3lZ)
 (c3lU 0xa0ce810e82cca88d0e6ab0ce86a26464421530ec86a420ecb012a61d90d4481d960154c3b21a8813b1c019a7864532106ed40934f0c8a6240dda80a6a1d8d14409d6aa24d43b1a28093ad542a8976543210758a09512eca86240eb140aa25d950c409d5280d4c3b21a90833a444a98764351206748850f52c8a6420da06121ea5914c481b40c14c53b2a19082dc14498a765431205b82852211110c0c4092061058207e208) (c3lN c3lZ
 (c3lU 0x2c0c80c8f0a6a4eea84ec6aa48626421809421211140c40a2089038807e009) c3lZ))
 (c3lU 0x10726657689540684315872754345332120a976853241066f089512ec8a46029e0e0aa25d9148c413c1c0dbd431a12882ad184b7a6843251053e289841211120c08a209904c007e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x650427662306147256374142335510ba87654320191cc11841421285110a088a064058207e029) c3lZ)
 (c3lU 0x42b9332839ac323aa0320aa4133a099099054c3b2a19083f88c2a7896352410761089734ec684a20fe8c12a5e1950c841fc9615cc3b2a11882ac244978a6354210570191821411240c40a8290832007e0c8) (c3lN c3lZ
 (c3lU 0x311bb28338b1293239aa0a2921988544bb1aa100cb2908a798643521090b091841409120c82a2091064038807e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLRLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x68ec2c08cec4aae88ecaa426842614f30c86a4032f2412629d8d5004a5ec80d44bb29a1084698449a786345210976509811421140c40a2098268431007e089) c3lZ)
 (c3lU 0x30a341bb82c1a3329b2b9439922921890854bc321a90842a488b98674352106c8891809411241120c40a2038807e048) c3lZ)
 (c3lU 0x10ec8a0e2ce046cb0a8cc8a6ac8e24686421374ec8a6420d40c222e99d508c41a81824dc3b2a1188323284ab867453210646491421241088c40a2091038207e088) (c3lN c3lZ
 (c3lU 0x1c1854195190991ce1d594d1cd0884d442a25d90c94424b4824d45b12298847718498a675234108b42894211110c0c08a2094061058207e069) c3lZ))
 (c3lU 0xeca228d0e48c6e0d08aa50ae6c684a642134f0ca846209f550a69e19508c053eaa0dbcc31aa1082a050878ab654321053e311209121090c2094064058807e088) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xeac80e260ecac44a8c8a64286ac6421821441209110a4090862049038207e00a) c3lZ)
 (c3lU 0x159d6184814d995c9951d0e090c50c482a1e594c90423324253c349a92084654448796a3452108aa2894092111410a0c40a2070219007e069) c3lZ)
 (c3lU 0x1841a05d5cd99e46091d14a150d50c88c42a1e58d14841e3a4454c3b2299083b7308a7986435210786311809441121090c20a4058807e068) (c3lN c3lZ
 (c3lU 0x2602766156573724546334154123087a964352108a63118094112410a0a2098268854007e029) c3lZ)))
 (c3lU 0x1076506754878628547419356735284323210a987654312043b889530eca8642087710aa25d9508c410e602544bb2a109821cc02a9876543102437803512ec8a642047e112a25d914c4808fc2154c3b2a19082174c8a9876543120430989530eca8642086130aa1e594d084109a445bc4b2a11881e7484b78965421303ce9056f12ca8620476d206a25d94d0840c8a245cc3b2a118811c444b987654213023888514f2c86a4207eca222de59508c40f894245bcb2a10981f128287b964523104163090f72c8a426082c60aa25d914c8407d064544bb2291880f90c4a89764521301f2185421211140c40a2068207e327) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x38b1439830aabbc329a9329a10a219054c3b2a19084c3a82b89765432019855038092110a0c20a829106084c034007e04a) c3lZ)
 (c3lU 0x38321832a31b8bab13391ab9a8b289118a0543cb1aa10843e888b786935241087c8894412090a0c10a4092078007e048) c3lZ)
 (c3lU 0xc4ea4e8026a8ad0ca846eb0826c6241530eca86420e77012a61d950804dce600d4c33aa1908283844a9867543102509083350ce6a8420e049226a19d14c8414d1224c533a9a10838114898a67543210534289441221110c20a4098470207e108) (c3lN c3lZ
 (c3lU 0x3ab0338902a33b1bb2a1c39220919a9085cbc31a1288451484a97683425109428898114092210c0c20a4051038207e049) c3lZ))
 (c3lU 0x14059c159ca01d90d951d0951cd90c84c8426a1d9508c4192d024dbc32a11882a02849b7684523105f24898111410a0c20a0864039007e068) (c3lN (c3lN c3lZ
 (c3lU 0x75056736250456614735614322413098a76532401906309809441221184a408a068251007e029) c3lZ)
 (c3lU 0xec880d0e2604acf08caca870ea8a2464621314eca84620f61922629d9148c05ebb214d43b1aa1083cc60898a76352410794a0952ed086a420b15122a5da10c944139a22453cb29a1083602889a86735421069c4918214092110c094062038207e108) (c3lN c3lZ
 (c3lU 0x39ab3a432ab2023193ab0a0929099854c3b2a19084b12c19b68735402192050536d0e6a8025238a06ad9e14d08064812255b3c29a08148e241a9687453102906183811441285120c20b088c061007e0c9) c3lZ))))
 (c3lU 0xc0a2e60eca0eb12684eca8904cc8e684624216f30c8a60425ca912de61914c804b95215bcc3229908172a41a976854231035f40952ed0a842606be80aa5da150840cd7d00d433ca291881ac844a867945213035908550cf28a42066b2106de619508c40d42825bcc32a10981a8502b7986542103350a036d12e8a4620571212da25d1484c0ae2415b44ba2908195c481b986745321033c609730ce8a6240678c0ae619d14c408cf180dcb43a299081a4284b968745312034850572d0e8a6204690a06e5da114c8406b1225cbb42298900d6242b97684531021ac483811221140c208c039007e307) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1b02ba00a32a3b12aa1b0a92119884bc532a11884bc48479a86453210978611811409221140c82a4052038407e049) c3lZ)
 (c3lU 0x1959d5184a0519dd0c551948c50c8c802a1e590d48421da4453c4b2a1188439484a7896542130872905883421211140c40a2078007e068) c3lZ)
 (c3lU 0x67510218730164652356764524354310b8967543012703811730cea86042e0300ae259d14804dbfe00dcd33aa1900b7e504b9a675430126faa03714ce86a240c61122de5a114c805382225bcb422988126f4419b7684521036d24835092410a0c4092061038407e128) (c3lN c3lZ
 (c3lU 0xd9894d95c1059d59194c54910c48269e190c94424b9424bd4321a90846918897a8643251090c309411241121088c40a2098468207e069) c3lZ))
 (c3lU 0x233293b28438983c0920ba432298929a1905c3cb1a29082b2488a98764532015f0705530ec8a6420bdce069e25914c8417b1a2543cb2a1900af534279b864325105e8608d712e6a4820bb8911e2e58d14841798c444db39aa10828514876b985324104ca289883411221108c20a401c007e148) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xce0ce86c6c4c2a86ea2a844a2861821441211188c10a0868252034007e00a) c3lZ)
 (c3lU 0x15996105d159c14da1cd5d90904cc8482a1e594c904235a4253c349a920847c444879a65342108d83094092111410a0c40a2068219007e069) c3lZ)
 (c3lU 0x328309ba038b2c339bb1aa41ca0a189291055bb42a1900b734c2ab7685432106e698374d0e8a6420ecd222e99e114c805b99a15d33c229908373341ab867543210766611821441309090c08a4052007e0c8) (c3lN c3lZ
 (c3lU 0xdd81d915959d0d26145d60d85148c8482a61d950c84254261544bb2a1908489184a96874235108d81898094412110a0c20a4068251007e069) c3lZ)))
 (c3lU 0x1d519419c4a0c21d91589d950dd0d4c4908426a1d9148c40a74824d43b22909814e902a97865423103a910952f0ca8426075220aa61d914c804df32254c3b2298109be6429b867542310494c09370cea8426092980a6dda150c40924300d4b43a1a9081a0488a968754321031e90952d0ea8624063d20aa59e10d484080a245cbb42291880ef444b97684521301de885350cea86420440c126a19d50c480881814d33c2299081122449a6784531202244858214110c0a4052038207e267) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc4e8cace840c6868ea286a6a4241883441211120c20a4091070448807e00a) c3lZ)
 (c3lU 0x259411d4a0d48151d951458dc508d8c482e259d0c944227a2254bb4212988447244a796824531088e289811441221108c20a4070219007e069) c3lZ)
 (c3lU 0x3c32a02133c0c3ab21b9b2c29b2892190854c33aa1180ba2382a9867542310744703512ec8a6402e78d0aa25d914c841cf1a0cd43b22990835f2889a8674532107624914092111410a0c40a2098807e0c8) (c3lN c3lZ
 (c3lU 0x3b2822b02b92b2328a2a38a1199098544bb2992084905048a796532410952509821411241088c4099068232007e049) c3lZ))
 (c3lU 0x3a432b0428a0232abb23a1c329b918990904c3d322918828ec42a987653421056909130f6c864a20d0d2129da24d49041a122244bdb29a108341288789b63524105ae309409221140c40a106821a007e0c8) (c3lN (c3lN c3lZ
 (c3lU 0x1c095948150de194515199cd104d8c48822a5d90c94424a4824d433a1a908455844a87b64235108ee309811441120c08a409825102a007e069) c3lZ)
 (c3lU 0x70615065270476654568438473242331120b789645320181b1856f12c8a6421036306de618d50841d8a244c3d31a29083eb288987b6435210626191809441210c2094068832007e0a8) (c3lN c3lZ
 (c3lU 0x321b8b31282b2232ba1aa90a1909854bc3229180cb5a04a98765423108a5089821211140c40a0898268452007e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLRL : E19B.Tree :=
  c3lN c3lTRLRLL (c3lU 0xa0ec290eac4c070e490ac70e6aca866482241530eca86240272912a61d950c8404e52145cb3a29908101a089a876542310201409350eca8426040280a6a1d950840c7fd00c4db3a299080fe90489b674531201fd205136ce8a62043f64062a59d50c8407e422454b3aa18900fc842a9b674532101f6a09536ce8a62403ed40a2de5950c8407d14445bcb2a19080f92848b7965431201f2505370ce8a64202089126e19d14c480411214c5bb2a190808718498b7654312010e305821140c4098262029007e287) c3lTRLRLR

set_option maxRecDepth 100000 in
private def c3lTRLRRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc9d05989411e1d91d1955850c84c2a61d8d4904253c224bd431aa1084b918887b9643251096e309811241120c08a2098268454007e069) c3lZ)
 (c3lU 0x2c38883b28293ba429aa34311a11b2189054bc32291883ee548a89764532017fca85512ec8a6420ff9506dea1914c842142845bcc32299083c1448a8b765432106b8291809411240c2094058832007e0c8) c3lZ)
 (c3lU 0x2b8c330412381b22c22bab123ab1a1099085bcc31a29082b8508b9687354210624891712cea64820d09111ee258d094415c14245b4ba9a1083422489b8673524106244892091110a0c2094064038207e0c8) (c3lN c3lZ
 (c3lU 0xd995921c5410dce151d61d91448c4882a5e190d484234961453cb229188495284978a6325410912309841211121088c20a8291064007e069) c3lZ))
 (c3lU 0x32b2a032943a4389ab3aa143218a19190854c33aa1908284384a9867543201506705530eca84620a10d22a61d9508c05419a1454bb2a19082823088a967542310504609350eca846209c4a126a19d50c841389244c53b22918827118498a674532104e2291441221111088c20a4098207e148) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4c02e0cea8ca8a6c50e6a268648421809421211140c4092089060838207e00a) c3lZ)
 (c3lU 0x107656560853758714637564243431220a97685342108bf60570ed286a40317ac062699d4d08422d18245bb522990845424487b964352108ba3098091210c0c10a2098254029007e0a9) c3lZ)
 (c3lU 0x1d59218149d49d8210591d4cd91c4c90c4829e5a0d49041e1422454b39aa10835730897a863452105f8311811421140c40a085822a007e068) (c3lN c3lZ
 (c3lU 0xba91893a93b1c23b322b21aa109854c3b2a1900caf982a987654321095f3038114090a0c20a4098869054007e049) c3lZ)))
 (c3lU 0x237664581776423856095248387655413210a98765431203df889530eca864207bf10aa61d950c840f760254c3b2a18901eec02a98765431023db803530eca846203ca112a61d95084c07942154c3b2a18901ec4c4a98765432103d898550f2c8a64207ad212a1e5914c480f5a41543cb2a18811de481a98764352102a4891530eca86420545112a61d950c480a8a21453cb2299081e32848a7964531203c65050f52ca8642078c6121ea5950c480f18c154c3b2a11880ee0c4a98765421301dc185441221110c20a4068207e2a7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xae0c8ea6e2c4cea4ace8248664a821811441209120a4088862051038207e00a) c3lZ)
 (c3lU 0x38322832a32c0b293a9bb1289bb189118a054bc329a10843c888b79683524108788894412090a0c10a2094078007e048) c3lZ)
 (c3lU 0x1d941951521c99949c2450e1cd94c50848c26a1d8d508416db044d43b2291883932c89a87645231071e589350ec8a4620e40b0a29e594d0841a9144453cb29920833c2847a8693542104e849134ed0a64820b209121ea594c9041af0c24bb5429a1082b40c8976a85324104e41898094412110a0a8294062007e168) (c3lN c3lZ
 (c3lU 0x3028bbc1282b9b232b932b1a21189a10854bc31aa108479c42a98765423108a1089441221110c08a4092049038207e049) c3lZ))
 (c3lU 0x14185d95d950061d9194dca548e08d04d082a619d50c841824a154c33aa1908303941a896753241063b08934ed068a420a44922adda0d490415912254c33aa118831c1c8a98765432016363852f50c86a420b2c6225e9a14d08418a0a453b449a29082850c8a7968542310518189811421140d02a088a064007e168) (c3lN (c3lN c3lZ
 (c3lU 0x2c02ce4ce4aeac6a8f0b268a84668241809411241120c40a2070819007e009) c3lZ)
 (c3lU 0x18419c5255c91d595d90c689ce150c8c842a25d9508c41efa6454c3b2a11883dd4c2a98765423017ba98350f2c86a420f65222a619d50c841e3a2454c33a299083b3248a8976453210598191809421211140c40a2070807e0e8) (c3lN c3lZ
 (c3lU 0x23283b10318ba32bb21a3a90a91a19084d43b11aa084b03049a8672534108a2489809441221090c20a4051038207e049) c3lZ))))
 (c3lU 0x1c18560150d95cd9924c9e1d1498dd50c88442a61d9148c40cae0254c3b229098195c02a9876453102329803512ec8a462064e412a25d91484c0c9c81544b3a29881192901b879635421032291152f0c8a6420471212a5e1914c4808e2415cbb422918811d444b976845213023a885172cea684205bcc226a19d14c840681824d433a298900d0302a8976543210314311512eca846203d4612a25d95084c07a8c1544b3aa11880fc144a89675421301f8285421141090c40a2058207e267) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6316603742823762576452154543108ba7634521096c609174ec68a2052ccc066de990d48425b1424dbd321a8814b3281a98765432018e4489883441211120c20a4091038407e0a9) c3lZ)
 (c3lU 0x193b4302a3b28321acc38a2341b8a29909055c3b2a1900c1d8c2a9876453210707091370ec8a640307530ae61d950c841c1a24455bb219288409184b98765423104fc189809421240c40a2068251007e0c8) c3lZ)
 (c3lU 0x75862508416046567528437367434123120a87965432105eb88570f2c68a420d31222e259cd50841652245b3cc29920826d44478b96345210558311411221108c20a406821c007e0a8) (c3lN c3lZ
 (c3lU 0x139b3280b2312a9bbab20aa12198853cb4229908485848a97685342108f0491841409120d02a108a064038807e049) c3lZ))
 (c3lU 0xe6c408cae0ca6ca8cf0851262a28a46241712ce8a4620b5130ae1e59508c4166a425cbb41aa1082d6248a96875432104f2191811421140c40a2070228807e088) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x65535456177264653213464123098a7645230198e309809441221090c20a4098468251007e02a) c3lZ)
 (c3lU 0x32c2b9303ab1b2a0320abb11a10989a104d43b1a2900c764c29a6b7342510884189821441283110c08a4049032007e049) c3lZ)
 (c3lU 0xc2c122eae6ced2304890a4e68aa864462150f2c6a8420e61222a5da0d50841e3a2453cc321a9083cd188a79684352107822918094111210c0c20a4058807e088) (c3lN c3lZ
 (c3lU 0x507140746057235264657643632132410a987645231093f2094211110c0c08a4092061038207e029) c3lZ)))
 (c3lU 0x18a1d951e019508161059cd95d208c4d0c842a61d9508c411be0254c3b2a1098237c02a987654210346f803512ec8a462037e112a25d91484c06fc21544bb2290818df841a9876543021396709530eca8640272ce0aa61d950c840e59c0d4c3b2a1810a17344a987654320142e685530eca8642085cd062e9d914c8412118245d3b2298902423028ba7645310248460316f2ca84620758a122de595084c0eb14145bcb2a10819d62819b8674523102f6489370ce8a42605ec90a6e19d14840cbd920c3dcb2291881f718487b964521303ee3050f72c8a42067dc60662d9d148c40828a24c5b3a2909810514298b6745210320a283421211140c40a2099007e367) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x10ac08ecad0eca28aceac82864466241841421109090c088a061058234007e00a) c3lZ)
 (c3lU 0x106750527527367458713654423634120b897643521089f809441221090c20a4091068218807e029) c3lZ)
 (c3lU 0x60571506827454785636827435643231210a986735241076f4098111410a0c20a0864059007e028) (c3lN c3lZ
 (c3lU 0x109d5d80951895459d51c58cd084c2a25d90d484254484544bb21a900ca78889a7863524018c05098094210c0c10a4098468232007e069) c3lZ))
 (c3lU 0x50267657084164689356572735441332120a9768532410677089530cea864029dce0a69e190d48417f1445bd431a12882ae184b7a68432510542289841211120c08a209824c007e0a8) (c3lN (c3lN c3lZ
 (c3lU 0xe0a2c0c2e50c8a304ec866ca684a864218092110a09108c062054038807e009) c3lZ)
 (c3lU 0x7643625671304564537863451243120a987654321080b809530eca84027013006a61d9508c4141c224d3c32299083f428497a865432107e8309441221110c20a4098468207e0a8) (c3lN c3lZ
 (c3lU 0x1581d9155995c5d48d590c4c908d042e61d8d14806592445d43b29a108490448ab876345210968311841411283120c20a0864058807e069) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLRRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2a3b81ab01b8a33b2a1c3b210b191228854c33921a884b04449a867423510960489841421211108c10a2064038207e049) c3lZ)
 (c3lU 0x5606745574676534926188573212433210a987654230185c989530eca846030c130a9e2594c904215a425cc3b1a12883c8444a978645321084e5114f30c8a64210206229e619508c420b0c2543cb2a190834a0c8a789654231069c189811409221140c20a4068207e128) c3lZ)
 (c3lU 0x70615034626376745598734374643252110a78963425106c310936f0c8a6420d3ca22ae1d9508c415b94253cc3229908321188b7896542310624189441221090c20a0894068207e0a8) (c3lN c3lZ
 (c3lU 0x131bb083a2b12baa329b28a12198853cc322990849a8889a8763542108f05118094210c0c82a1092064038807e049) c3lZ))
 (c3lU 0x82ea046a0ec6c4b0eea48ca8c4682261316ec8a4602afa41226dd950c4095ec80d4dbb229180abc504a9b76453120576a04f730ca68420abca222e5d9148c41539424c5bb2a190827c18498b765420314fa305821485140c4098262029007e108) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2ccae0ca6904cac84ae646a8286421441221109090c20a4091088838207e00a) c3lZ)
 (c3lU 0x19cc1d51994dd1925e0555a0c5148c8482a61d950c842352615cbc32a1188468484a98764523108c2309811441221088c20a4068251007e069) c3lZ)
 (c3lU 0x181d4541c981611cd195d8d1891d08c4c842a61d8d09441e5d0254bc32a11883c38849b8675423106264898112210c0c20a0854039007e068) (c3lN c3lZ
 (c3lU 0x31129ba0b22ba2b413aa2289b189054c33aa1180cad244a896745230195a289811441221108c20a4098471007e049) c3lZ)))
 (c3lU 0x5046703657280635654798614584231234120a9876543120415189530eca8642082a30aa1e5950c84118c42543cb2a1890231882978a6453102461103314ec8a46204a6112629d91484c094c215c4bb29a10822d508b8976543210450a09712eca862408a140a2a5d950c40913a644c53b2a18812224c498a7654301244498572f0c86a420841222a61d950c840f124254c3b2a18901e2482a98765431023ac903512eca684202b5122e25d9148c40492225c4bb2290980924429b7865423103e650936f0ca842607cca0a1e698d508405d06443cd32291880890c4879a6452130112185821411240c4068232007e327) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x637681206546265475434172533210a9876425310988c858114412090a0a4090862051038207e02a) c3lZ)
 (c3lU 0x32833aa2b23ab9b2b2393c22918921990854bc329a108441488a896735421087e891809411241120c40a2078007e048) c3lZ)
 (c3lU 0xd9c0595909cd9d516190e521c91484c842a61d9508c41d1a6454c33aa1900ba04c2a986754321074098372d0e6a8420e61222e1da54d0841b222453cb421a90831e148a86794532105721918094111210c0c20a4070807e0e8) (c3lN c3lZ
 (c3lU 0xc108e0e6208e4cae48caeca6264a84621441121090c08a2094061038807e009) c3lZ))
 (c3lU 0x145d9908421d901a08dd195cd510c8d4482a5e18d148419860454c3b2a19082cf344a98765432015a0685136ec684a20c88c126a19d508c418892244db39aa10828814887b695324104f22892211090c0c20a4098251007e0e8) (c3lN (c3lN c3lZ
 (c3lU 0x38322823934328a213abb32289929990854c3b129a0848aa04a89763524108d92098211110c0a1088864052038207e049) c3lZ)
 (c3lU 0xe0ac80ace50a6cce8a2c8a90e46246862414f30c8a4602fc550a9e619148c41f8aa0d45bb2291883eb304b7a86352410540289809441210c2094059032007e088) (c3lN c3lZ
 (c3lU 0x1599415cd949d5d1a11cc8490d0c842a61d914c8063a12253cc31a2900c74144a87965342018e8189885421211140c40a2091070207e069) c3lZ))))
 (c3lU 0x28143032c1a3b29a01c0bcb9b2b9230a1910854c3b2a189013b984a9876543210277305530eca84620722412a61d95084c0e448154c3b2a10819c79019a78645231038710934f0c8a426070e20ae619d14c840a0b025cc33a298901416029a786543102382a8934f0ca8602470550aa619d14c840c728254c33a2989018e502a98674531022fea0352cf0a864202f9112a59e150c4805f22143d4b1aa1080cb18887a964523101943090f52c8a4260328609e69a0d508407d0a43c534a291880ea14478a694521301d42858114410a094062058207e2c7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x746065471626375653776521512332140a986754231097c889441221109090c20a4091078007e029) c3lZ)
 (c3lU 0x214594189c19d1559119cdcd1490c84c842a61d90d48421444454c3b21a908353848ab86734521064a491821409240c40a1052038807e068) c3lZ)
 (c3lU 0xc20ad024e48c02e8cca64ea66a488621730eca84620e25812e61d95084c1c4b015cbb422988138c6019a786453120716a8934f0c8a6420e2d50ae259d148c41812825c4b3a29098302502b876954231061088970ed2a84260c2110ae1da550840d84a20d3cb42a1188269144a79685421304d22858114413030a094062059007e188) (c3lN c3lZ
 (c3lU 0x1d941189d8204d195149dd8d44d094c842e25d894d042402825bb4c12a18844f4449a8675423108d6489841221109090c2091064038207e069) c3lZ))
 (c3lU 0x2b4093b098139b930a3ab2a21aa109854c3b22918830ac04a9876452130615805530eca86204c27006269d9148c4180c8244d3b229098301902a79864532015f51094f30c8a6042bea20aa25d914c4097dc40c5d3b2291882f62848ba764521305ec5054110c0c20a4099068232007e148) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4315650654246543662154233108a976534201990309841409221110c10a8492064058207e02a) c3lZ)
 (c3lU 0x2bb23181a3b12ba0b322891aa10985d43b29a100c702889b8763425018ec509811441088c20a4098468232007e049) c3lZ)
 (c3lU 0x3aa83b1a418438b2bb3a32a3298a19110844d3b229180b6f6429a8763542107a0c11314ec6a8420f01422629d8d49041a428254bb42192882e14448a79653421076451182140924109094062038207e0c8) (c3lN c3lZ
 (c3lU 0x19594194d5d09994dc590490d0c84269da0d0944256122544b3a299084a7148a896753241091a2898094111410a0c20a4098270407e069) c3lZ)))
 (c3lU 0xa6d0e0ca8ae4d0ca86c68eb0c846e284642150f2c8a4620972212a1e591484c12e441543cb229081a5c881a96874523104a708952d0e8a426094e10aa5a1d14840d29c20dc4bb2a118825c504b89765421304b8a05712eca84206971406e619d508c4129a225cc33aa1098253442b98675421034a6883811421240c4092078007e187) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4e8e2cca048ce6c90c6a86a26a4241441209121090c20a4091070248807e00a) c3lZ)
 (c3lU 0x5467136267065464365412342531087b9643521089a311221109090c20a8494064058207e029) c3lZ)
 (c3lU 0x7651654605817581768743653443223120a896734251077b2094f2d0a84620ebe112a25d9148c05731c1544bb2291882e6381b7a86542310752309841411120c08a209902c007e0a8) (c3lN c3lZ
 (c3lU 0x4ce0c2a086cce8aaf048c6e88a2664421821441283110a4089062050807e009) c3lZ))
 (c3lU 0x50716064728738564625654854743213210a97863452106a581172ed08a6420c491229e1a50c94416322244dbb1a128834f3049a8675423104da4892211090c0c20a4051038207e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x73566715506277645274653124432310a98675324108cb089441211120c08a408a051038207e029) c3lZ)
 (c3lU 0x24766306715536847763897854531421209a87654321082b111530ec86a420d621226e1d914c8060c9a14dc3b2299084193419b87645321076e491821409240c40a1098852007e0a8) (c3lN c3lZ
 (c3lU 0x195409d08c059c9d1990d4508d8d442e9e18d508065aa445d43b29a100c8e448ab87634520196e311841411285120c20a0864058207e069) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRLRR : E19B.Tree :=
  c3lN c3lTRLRRL (c3lU 0x41d952180e1ca118961da5cc51950cc950482a61d950c804a4e4254c3b2a1810949c829b867543102291903370cea8620451f1126e19d50c048a3e2154c3b2a1908146c08a987654321028b809530eca8624051700aa61d950c408a2600d44bb2a19080ee884a89765431201dd105512eca86204396206a259d50c84042422544b3aa1890084842b98765432101dc909730eca862403b920ae61d950c40872a40dcc33aa1908084444b9867543120108885374eca86420228a126e9d950c48045141455bb2a190808a1848ab76543120114305421240c40a2068219007e2e7) c3lTRLRRR

set_option maxRecDepth 100000 in
private def c3lTRLR : E19B.Tree :=
  c3lN c3lTRLRL (c3lU 0x10eca84870eca28af046ecca4690a8c42624201530eca80642187122a61d950c08430e2254c3b2a1900861c42a98765432100c3883530eca864201f3022a61d9508c403e60254c3b2a109807cc02a98765421030f980352f0ca864201ee222a5e19508c403dc4254bc32a109807b882a97865421030f710352f0ca864201de122a5e19508c403bc2254bc32a1098077842a97865421030ef083730ec8a64201ed422e61d9148c403da825cc3b22909807b502b98764521030f6a03730ec8a64201dd122e61d9148c403ba225cc3b229098077442b98764521030ee883421240c4092078007e306) c3lTRLRR

set_option maxRecDepth 100000 in
private def c3lTRL : E19B.Tree :=
  c3lN c3lTRLL (c3lU 0x2e0a70c0ac8f1250d0826caf28a6c70e4846421530eca8264015f122a61d950c4802be2254c3b2a1908057c42a98765432100ad811530eca8462015b012a61d95084c02b60154c3b2a1081855c01a97865432100a911152f0ca84620152212a5e195084c02a44154bc3229908018848a978645231003108952f0c8a426006210aa5e19500c8429aa454bc32a1810853544a97865432010a6a85712eca86420149422e25d9508c40292825c4bb2a1098052502b89765421030a2a03730ec8a64200b1122e61d9148c40162225cc3b22909802c4429b87654321009e611370eca8462013cc126e1d95084c0279815cc3b229908050188b98764523100a0309730ec8a426014060aea1d914c8400a0a45d43b229188014144ba876452130028285421240c4092058207e406) c3lTRLR

set_option maxRecDepth 100000 in
private def c3lTRRLLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4673736240536146573612554213097b8654321096e311811221108c20a4098268454007e029) c3lZ)
 (c3lU 0x1940dc58158e1d10a118de1d50904c89442a619d14c841e8a2454c3b1aa10841f308a9867453210796491809421241110c40a2038807e068) c3lZ)
 (c3lU 0x342a3a843890322b4293a1c2a1b1189a0904bc532291882cec42a98674352105290912f16c864a20d5521299e24d490419d22243d5b2a190828b188879a64325105ac309409221140c10a406821a007e0c8) (c3lN c3lZ
 (c3lU 0x4ecac20ca884cf0a6ca66284a86218094110a0c82a2094064038807e009) c3lZ))
 (c3lU 0x40657608712036778435654245621353120a89765432104e781152ed0a864209ca122e25d94c904137282454bb29920826730497a685423104c4289421241108c408a058231007e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc4ce8ca90c46ce90f22a286a6a4241809441211120c20a4091070248807e00a) c3lZ)
 (c3lU 0x2bb82a3030b9a3b32a123a98a1911a885cc3b12a1884514849b8765243108a2509841421111088c10a2064038207e049) c3lZ)
 (c3lU 0x56784061785264065725763743531243210b897654321077e911441211120c20a088c058807e028) (c3lN c3lZ
 (c3lU 0x9203a8b2bb21ac8c1b339232299909054c3b2a1900cad4c2a987654321095a983809441221090c20a4068851007e049) c3lZ)))
 (c3lU 0x1c18541a0552549d1d595d8d0689ce10c8c842a61d950c480e7e2254c3b2a19081cfc42a987654321039d883512eca84620737012a25d95084c0e6e0154c3b2a18811ccc01a9867543210331089530cea8624066210aa619d50c408c2420d4c3b2a19081cb4c8a9876543120394989530eca8642072930aa1e590d4840e4a4453c4b2a118814f484a789654213029e905730ce86a420645122e61d9508c40c82225cc3b2a1098190442b9876542103302883350ce86a4205a49226e19d148c40589224dc33a290980b124298b67452310154289316ce8a42602a850aa25d914c84052864544bb2291880a40c4a8976452130148185421211140c40a2070207e367) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xae2cce4806ceca4c6ae848626a84212091410a0c40a1090862049038207e00a) c3lZ)
 (c3lU 0x1a3c302b0bb832a1b1423ab439190a9a10855c3b2a118841f3049b87635241064a489809441220c10a4052039007e048) c3lZ)
 (c3lU 0x185a148109d5d84c05d15c8d8d49050c2a5e1914c84181a4254bc32298903034829a86734510270a611350ce8a4602cc4c126a19d1480c59898143d34a1a9082b014887a6954231051e2890f4d2a84260a3c509e5aa0d50841580643c354a2918826a0c4786a94521304d41858114413030a0c82a4052007e168) (c3lN c3lZ
 (c3lU 0x839b03b2b2a31c20ba9bb3aa921a110854b3c121a8847ca04b698754231093a3092111210c0c2091088864058207e049) c3lZ))
 (c3lU 0x503670874166542647585674573142233109a87645320161ca852f70c864a20c354121ee9950c841528c443dcb2291882d618497b8643521050e291241121088c1094062058207e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x26482c4e0c64c82c48a62aa861809485221110c10b048a06085402c007e00b) c3lZ)
 (c3lU 0xcaa0c4e0d0e28a8cca6ae64264868421811409221140a408a051038807e009) c3lZ)
 (c3lU 0x18418d58a05d15d1921e44da15d148c48c26a1d8d50841c13044d43b2a19083d62c89a8765432017b0585350eca86420f60b0629e594d0841e19443d4349a29082cc248867a94352105821918214092110c0a8894062007e0e8) (c3lN c3lZ
 (c3lU 0x32b829332ba0c329b92bb1a0a191a1084d3c321928849b2849a7683425108ca489809221141090c2091064038207e049) c3lZ))))
 (c3lU 0x8706514467806453648725752457363223110b98765432102df811730eca846205bb012e61d95084c0b76014d433aa118816da049a8675421302db405350cea842065b2806629d9148c40b6c824c53b22909816d90298a764521032d9202f712ca864204cca11ee25950c480999413dc34aa19081602447b8695431202c0484f172c8a6420580611e2e5914c480b00c13c5b4a2990813314478b694531202662851210c0c20a4098261007e227) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2cca0c4a4c90e6eac8ea648a6628210f74ca864212e46225ee99148c425c8c25bd43229900c6214897a865423018c4289883409221140c10a4092058407e089) c3lZ)
 (c3lU 0x339183289323b22b2a12a1ba289198853cc3229188436884879a645201386b103152eca86024dbe106e61d950c40a10b045cc3b2a1081bfc60178a96453012818303841421210a8892064058407e0c8) c3lZ)
 (c3lU 0x3aa3183b2b39c22b38c3acb2a1891a1090543cb21928834a884a78693524105910896f12c86a420d29222e1da4d50841642245d3c31a12882a628497a8634521054c311821411240c40a086821a007e0c8) (c3lN c3lZ
 (c3lU 0x229ba838903a3322bab3ab13092199084d3c3229908459844ba876352410936a0982144121094089062050838207e049) c3lZ))
 (c3lU 0x2bb0b38c29323ac1b8428a39931219a090543cb2a19082c2c08a9768543210583091421241108c408a068831007e048) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2cac8e04ce6caca690eca486264821441211121088c10a2094060838207e00a) c3lZ)
 (c3lU 0x3830a80b232409b9ac3a2b2ba1929190854b3c121a8846ba049a7862543108b05092111410a0c2091088864038207e049) c3lZ)
 (c3lU 0x41d95da0c5820d1de11194cd1e10c948842a619d0c9441e7d0254bb42291883cd8449b876452310754509811221140c40a084a039007e068) (c3lN c3lZ
 (c3lU 0x466150632674554374565213432109a7864325109525094112091210c0c40a2099068207e029) c3lZ)))
 (c3lU 0x9cc5405d1ca198d5ce629049da115950c842e61d950c08512c625cc3b2a1900a258c2b987654321044b183512eca846207b6212a25d95084c0f6c41544bb2a10819ed881a89675423102ab089512cea8426055610aa259d50840caac20d44bb2a1810a254c4a897654320144a985512eca86420895306e61d9508c40f6a425cc3b2a10981ed482b98765421033da903730cea84620555112e619d5084c0aaa215cc33aa1081955441a9876542310456509530eca842608aca0aa61d950840d15940dc4bb2a118822b184b8976542130456305712eca842068ac606a61d9508c40a206254c3b2a10981440c2a9876542103288183811421240c40a2069007e367) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1620674657566255645234134310ba97654231098ea09821485241110c4089062050838207e02a) c3lZ)
 (c3lU 0x413aa8389c20b3ab2329ba932192190854c3b29920844aa04a896753241088f209841121090a1088862054038207e049) c3lZ)
 (c3lU 0xaec2a502108ec0f0c6aa8ec6a44686824152f0c86a420ebf022a61d950c805729a154c3b2a19082e534189b7653421074a2912091210c0c40a2098851007e088) (c3lN c3lZ
 (c3lU 0x1a14056140a0d9dd9158d591c490d0c842a5a1d4d084251a2254bc32a1908495284a97865432108a0489441209121090c10a2094038207e069) c3lZ))
 (c3lU 0x2b0ecc0b04e0c710ca48e2ae6c84868624130f4c8a64029a710a61e9914c84134e20d4c33a1a9082c184878b9653421053e311441221108c10a406881a007e088) (c3lN (c3lN c3lZ
 (c3lU 0x602745176250264645546513432130a987653420191b8112091210c0c40a2098468251007e029) c3lZ)
 (c3lU 0x40716023670635654685735874352341120b89765423017eb1854f12c6a4820d6a112de6194d0841fb2845bcc32299082da448978a63542105f8191821411240c4090868232007e0a8) (c3lN c3lZ
 (c3lU 0x676506456376251546124332410a9768453210962491811421241184c40a8892070207e029) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRLLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1b3a0b03a3312b22a3b2a909a1098544bb2992084998448a796435210972511811421140c40a2098268430807e049) c3lZ)
 (c3lU 0x3083ab01340ba92331ababa191aa218854c3b2291883f0484a98764521307e0905152eca8462108cc122a5d95084c211981454bb2a1081c253019b7865423107fc50936f0ca84260ff8a09ee25950c409f7140cdc3b2a11882bd2449b87654213057a485883411221140c20a4039007e148) c3lZ)
 (c3lU 0x60457741866083452474572576321353210a978653241069d109530ce864a20aea1126a1d8d14841a89844d3c321a908323288ab8765324106ba509811441220a089404a038207e0a8) (c3lN c3lZ
 (c3lU 0x303922c0b83c21b193232b2a0a9a119085cc3b291a08442304ba687245310922509441211120a2094088849038207e049) c3lZ))
 (c3lU 0x29bb202b3b2a031ab4bc09baa18a11909054c3b1a128829ca04a9786542310537109512ec8a4620a6530ade258d508414ba4453cc329a10828d188b8796532410510189841221090c20a0868254007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa118398b2103128ab3129a8a21854c3b2a19084c2304b7698543210984189809485221110c10b048a05402c007e04a) c3lZ)
 (c3lU 0x3830a832a22bc1b29bbab3b221189910854b3c121a88465a04a96875234108b45092111210c0c2091088864038207e049) c3lZ)
 (c3lU 0x185d8e1500d1a09d8d5611a15c9508c4842a5da0d14841dfa24454bb21a9083b73089a8674532107824914092411110a0c40a2038807e068) (c3lN c3lZ
 (c3lU 0x650653567365274165641243421308a79645231090a5098094412110a0c2099068234007e029) c3lZ)))
 (c3lU 0x1809d41d0560096119d94d5d91908e050cc842a61d914c4810b62254c3b229908216c42a987654321042b809530eca8624085700aa61d950c4090a600d4c3b2a1908193844a987654312032708552f0c86a42084d222a5e1950c840f3a4254bc32a18901e7482a9876345210230891712ec8a4620455112e25d91484c08aa21455bb2a19082093048ab7654312041260516f2ca84620834a122de595084c1069414dc33aa11880fe2449b8675421301fc485411241120c40a2038207e267) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x462ac4a048ca8cca6ca28864261821209141090c40a1098268452007e00a) c3lZ)
 (c3lU 0x195961d0d4dc5d9495c8d1cd0590c488402a25d914c8421f24454c33a2990843d448a786934251087c8894112411090a0c40a2078007e068) c3lZ)
 (c3lU 0x3809b030ab193aba33c899431aa292219085c4bb1aa108399c04b8976354120733805712ec6a8204e63006a619cd508419fc2254c339aa09033f842b78963542106809096f12c6a8240d0120ade258d504099ca40dcc3b1aa108296284b987635412052c505712ec68a420a58612e25d8d144814b0c15c4bb1aa10826c0c4b89763541204d8185421211140c10a208c068207e1c8) (c3lN c3lZ
 (c3lU 0x58109a15a10dd9519ca0d5d4d084c842dda2494d04240a224d3c32992084a22849a8675324108a0489841209121090c2091064038207e069) c3lZ))
 (c3lU 0x32b9ac30a38232bc132329422990a19098545bb1aa108323508a7b86352410644a096f12c68a420c852222add9148c417a1824c5b3aa190828714896b785423104bc289411221108c208c058234007e0c8) (c3lN (c3lN c3lZ
 (c3lU 0x30139b292bb38a39229ab0aa2119884d43b229188488a0498b764352019083118112410a0c40a8290862058407e049) c3lZ)
 (c3lU 0x70465657536586246456431812343210a97865431027c5289512eca84620f7a412a25d950804df0480d4c33a2918832b844a986745213065f08574f0c68a042f509226e1d9148c41b712254c33aa1900ad5148b89674523015a8289811421140c40a2098270407e128) (c3lN c3lZ
 (c3lU 0x1941181da084d195590dd148508d4c842a61d90d4842581825cbc32a190848c284a9768453210918489809441221090c20a4091038207e069) c3lZ))))
 (c3lU 0x5076106847338075265684624543574321210a986754231035d809530cea842606bb00aa619d50840cd7600d4c3b2291881aa904a9876452130355205530ec8a42066aa406a5a1d148c4073a4254b43a290980e7482a96874521031ce90352cf08a462060d112a59e11484c0c1a2154b3c2290819834419a8765432101a8609350eca86240350c0a6a1d950c4086a180cd343a299081a22849a68745312034450534d0e8a6204688a0669da150c840ce1224d3b42a189019c2429a7685431023384834111410a0c20a4039007e2a7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcac0ae6ca0e2ce4a88ac6284648621730eca864212f1222ea1d94d0806542245d43b1a2900cb6188ba976352401976309841411285120c08a2064058207e089) c3lZ)
 (c3lU 0x10726067146565877589438543254332120ab87645231084b191570ec8a640309a30aae1d914c84213460d4bc321a908415888a9876534210767091370eca864030cd30a6e1d950c84219a60c5d3b1aa1083ea1889b87645321055a191809441220c10a4068852007e128) c3lZ)
 (c3lU 0x1c18c441a150119561c991c98d1c914c84c2de618d14841ae284543db1aa10837b48898a675432105d8291411209120c208c058834007e068) (c3lN c3lZ
 (c3lU 0x4cac08ca0c8a6c8aee4c8826a62441350ce6a84211ec922e29d8d490063d8c2533cc21a9084450c8b768943250188a1898215052110c0c08a8294062007e089) c3lZ))
 (c3lU 0x2ec4ce83108caca810e652a86ca6846241512ce684a20ba64129e5a1508c4174422544bb2291882e64c8a98675432105c69856f30ca86420b21222e1da4d1484170a245343ca1a9082870c8b67894325105b8189841411120c08a207022c007e108) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcac68c0ea4ca2c6a84286a28641811421209140c40a8492061058807e00a) c3lZ)
 (c3lU 0x1c99dc1854421951a08dcdd5050d4c9082a61d950c8063d9c154c3b2a190847a3819b7865432108f038952f0c6a84031e470a9e2594c90423b8c254dbb11aa084541448a7b6324510886189883441221110c08a4092049007e0e9) c3lZ)
 (c3lU 0x40ec2e2ca090eeca8ca848ac8a646621134ec8a6042dd640a269d914c409b8480cc3d32a1810b75882987a65431026e110372d0ea68240eb9222a5a1d14c04988240cdc339aa0903ae3089a867543012620603821441090c84a4052038807e108) (c3lN c3lZ
 (c3lU 0x18902159950195c6190dd4c84d50c8842a5e18d1480653aa14bd4311a28849e184a89672345109142898092111410a0c2091064058207e069) c3lZ)))
 (c3lU 0xe0ca8a8104ce0f082cca84af06906a2646421350ec8a46205364126a1d91484c0a6c814d43b22908194d901a97865423103a710952f0ca8426074e20aa5e1950840ce9c40d4c3b2a19081bd644a987654312037ac85530eca862046f5906ae19d508c412430255c33aa1098248602ab867542103490c0352d0ea84620601212a5a1d5084c0c024154b43aa1081980481b97684523101cc88972ed08a426039910ae5da114840c73220cd433aa190810f3049a86754312021e605350cea8620443cc06699e114c840889224d33c2298901112429a6784531022224838214110c0a4052039007e307) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x2ac8a04ece4848cca848c626a621885441211120c20a4091048838207e00a) c3lZ)
 (c3lU 0x15995c8620dd81589d4d1d90904d0c482a1e59508c422824244b53a2990844b284869a753421088e309421211141088c40a2068219007e069) c3lZ)
 (c3lU 0x10bb30b291b83a328baa31aa9a2190854c33a291883bba04a9867452130777405530ec8a6204ee6806a25d9508c41d0482544bb2a10983a0902a896754310274720350f2ca84620e00a12a1e595084c1c014153c4b2a1188372184a78965421306e43058111410a0c40a2098269007e148) (c3lN c3lZ
 (c3lU 0x27466106456257564547513243310a79865432109531118094410a0c82a2094061038807e029) c3lZ))
 (c3lU 0x3664851704627635389542657854123210a987654321050698550f2ca86420d01222a619d508c419fa224d43b2a190833b28898a76453210676311441221109090c20a4068207e0a8) (c3lN (c3lN c3lZ
 (c3lU 0xd5c14995c9950158d914508d04c81daa2514c40a2fc80dd344aa188145f601896ba435012926183889411120a109407044a02c007e069) c3lZ)
 (c3lU 0xaec4c0e2a08eaea870ca90c864862462414f12c864a210222129e259148c4138c22543cb2a11883e3548a87965432017e8a856f30ca6842101d422de61914c8419e2244bd43229908323148a7b864523105c0289821411240c0894058232007e108) (c3lN c3lZ
 (c3lU 0xa8c280cf04ae704aca86e42c66a821883411241120c08a2094038807e009) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRLL : E19B.Tree :=
  c3lN c3lTRRLLL (c3lU 0x1142059c15d8a201d0d9951189610dcc84c842e61d914c8406c6045cc3b2291880d7c04b98764521301af805730ec8a420635b0066a19d508c406ad024d433aa10980d5a029a8675421031a9403314ec8a462034e412629d91484c069c815c3cb2299080ba488b879645321015e90970f2c8a62402bd20ade1a550c8404da245bc34aa1908090444b786954312012088516f2ca84620348a122de595084c06914145bb4aa11880c42448b7695421301884851210c0c20a4061038207e267) c3lTRRLLR

set_option maxRecDepth 100000 in
private def c3lTRRLRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x23b2b03a2811b3abc0a43b2189299a1084d5bb2a19084bb2c29ab76543210968389356eca864212dc709e6e9894d0425d0c24d5bb192a08489144a98765432108ee189883409211140c10a4092062007e0c9) c3lZ)
 (c3lU 0x65046278302466256157754313425130a8b76345201842a11516ec8a4603069412a2dd914c4820ca815cc3b21a900c14488b89765423017ea9096f12c8a6204f91206e61d90d48416aa245cc3b2a19082994449b78654230181c509821411241184c4068232007e128) c3lZ)
 (c3lU 0x2833a23b2c03438aba332a1b9aa09919108544b3a9920829b844a9876543210620d05750eca86420d6d822ea1d9148c414a9424d3b42a1908355248ba867542310692489841421110a088a064038207e0c8) (c3lN c3lZ
 (c3lU 0x57427302736527416456163542130b97865432108ea5118114090a0c40a2098868234007e029) c3lZ))
 (c3lU 0x8eec4a20f0ac8a06e50308cca8624c66841530eca846029d8e0aa61d9508c413a9c0d43cb2a1908281344a8796542301500685174eca864209f8c222add9508c413f98245cbb2a118826124489b764523104c2289883441221108c20a4019007e108) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc408e2ceca8ac8ec6c6462a84a6421841421111088a108a060854038207e00a) c3lZ)
 (c3lU 0x231aba022b0322b2a21b092909990354bd9a2900c5724889ab73425108ae3095052110c0c08a829406201a007e049) c3lZ)
 (c3lU 0x3830a82c1233b2a1c22b31ac2391218990854bc31a29083c4c04a978634512078980552f0c68a204f0f0066a1d950c841e15024d43b2a18903c2a029a87654310278340350f2ca86420c85212a1e5950c48190a4154bc31a2908292444a9786345120524885152ec68a420c50c122a5d8d144818a1814d43b2a190826d2449a8765431204da485221141090c20a4051038207e1c8) (c3lN c3lZ
 (c3lU 0x233ab9b23929b40ab2b2091aa10984dc3b22990844d188b978645230189a3098094110a0c20a4098268454007e049) c3lZ)))
 (c3lU 0x1d9460c1861018c91d956461d8e109d0c94842a61d950c084f0e2254c3b2a19009e1c42a98765432103c3883530eca84620783012a61d95084c0f060154c3b2a10819e0c01a98765423101d1089530eca842603a210aa61d950840c74420d4c3b2a18109df4c4a98765432013be985530eca8642077d306de259508c40ef2425bc4b2a10981de482b78965421033bc903530eca84620541112a61d95084c0a822154c3b2a10819504418a7964523103ae50914f2c8a426075ca0a29e5914840ceb940c3d4b2a11881d718487a965421303ae3050f52ca8420675c606a61d9508c407286254c3b2a10980e50c2a98765421031ca183441221110c20a4069007e367) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xac0ac24ec8a8a4e6cca66284e86421841421111088a088a061054038207e00a) c3lZ)
 (c3lU 0xe02ca0c4ae80b0cd068ac4e8ae686426421750cea68420d51422e5da0d50841e622455b43a992083542849b6783524107984898094110a0c2094064038207e088) c3lZ)
 (c3lU 0x1419cdd19419505d1995094dc490c84c26a1d95080c5c94814d43b2a1009b91901a879645230171f10950f2c8a4206e42206a5e18d504096aa44543cb2a18812774819b8764520136326038414110a0c20a8858434007e0e8) (c3lN c3lZ
 (c3lU 0x1d90c1c5a01951cd9519d950d448d08842a5e194c904250b0253cc3299208481444a97865234108de509811441209120a2094049038207e069) c3lZ))
 (c3lU 0xa06f00f082cca908eac4ce4b0c62844662134f0c8a6402c5950a9a61d0c9441892223c55b1aa1082ac18898b765342105da2912091210c0c1094062058207e088) (c3lN (c3lN c3lZ
 (c3lU 0xe0c2a0ca4b0e470aea8d0c8e846682241411241120c40a2088870219007e009) c3lZ)
 (c3lU 0x91d98940c5959d11d61d18d44d0c482a25d950c805ef60254c3b2a1009bddc01a9867543210653089530cea86204cba1062e5d90d4049d71244dc33a29180ae424498a674532105a4289421211140c40a2098470207e0e8) (c3lN c3lZ
 (c3lU 0x132303b0ab2c21b9a3ac3122a099909054c3b2a19084ad344a9876543201958685152ec48a6212c0c126a19c94d0424012244d3b2a190849e18489a67543210928289809441221090c20a4098251007e0c9) c3lZ))))
 (c3lU 0xc02b00b0e2924ca8ac6eca30e4e9068646421530eca84620617012a61d95084c0c2e0154c3b2a1081985c01a9876452310309209530ec8a426061240aa61d914840cc2480d4c3b2a18108da4c4a98765432011b4985530eca86420369306e5e19148c40c12425cbc3229098182482b978645210330490352ed0a86420605112a5da150c480c0a2154bb42a18811814418a6975432102f850914d2ea862405f0a0a29a5d50c408be140d44bb2291880a8184a8976452130150305512ec8a42062a0606a59e1148c405106254b3c2290980a20c2a96784521031441834411110a0c20a4069007e307) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc28ed00aec68ca4c8b0ec46a48626421809441211120c20a4091038807e009) c3lZ)
 (c3lU 0x1b32ab04b8983c09b120bc2c31a0a12921854c3b2a19084393c0a987654320172e705530eca86420e58e06a61d950c8420d9a153cc32299083f02c4a897645231080058572f0c6a4821028a12a5e19508c41591225cbc32a11883f01c8b98765432108003854f30ca68421028622de61914c841590a4543db2299082d80c8978b65423105b0189883441209120c10a2094007e1c8) c3lZ)
 (c3lU 0x7566503847038715647654374561432221098a765432106eac89314eca86402dc190a6a1d8d50841adb044d43b1a920834760498a763542106eea1152ed0864a20a5d11229e594d084174144453cb29920829b2849a76835241069448982144120909094062038207e128) (c3lN c3lZ
 (c3lU 0x8cc206cacea488ae6c8aa426864218094411110a0c20a4098268807e009) c3lZ))
 (c3lU 0x32b0093a8438a4231b4a0b9ba9221892990544bb2a1900ac0682a897654321057ed03750ec8a6420b6d822e25d914c841689625cc3b2a11882d22c2ba876532410586509570cea86420b2c922e9da10c9441639225c53b2192882d8184b98674523104ca189809441283110a408a062007e148) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xae446ca0c26ce84ea8c2868a24618094412110a0c20a4098268851007e00a) c3lZ)
 (c3lU 0xace8e0c2a210ca8d086e6a8e286464a41530eca864211d0e0aa61d950c842399c0d4c3b2a1900c721c2a79865432108e2309883441211120c20a4091048807e089) c3lZ)
 (c3lU 0xc28a702e0e63048e6b0ca50e8ca864c42152f0c6a8420ce5222a619cd50841dfa244d43b2299083cd2889a8674532107864914092111210c0c40a2038807e088) (c3lN c3lZ
 (c3lU 0x10ce90ca20ce26e8c8ca8a6ea648644214211110c0c08a4092061038807e009) c3lZ)))
 (c3lU 0xce50f002ca6070a8c90ea6c9084ea8264421530eca846208c2212a61d95084c11844154c3b2a1081a308819a876452310377089350ec8a42606ee10a6a1d914840cddc20d4c3b2a1908227644a987654312044ec85530eca8620489d906a61d9508c4120b0254c3b2a1098241602a9876542103482c036f30ca846207d1212de6195084c0fa2415bcc32a10819f4481b8967542310206889712cea8426040d10ae259d50840c81a20c4dbb2a19081d930489b765431203b2605136eca86204764c062e59d508c406792245cb3aa10980cf2428b96754210319e483811441220a4052039007e307) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x76456650614624556421534312309a87654320198e309811441221088c20a4098468251007e02a) c3lZ)
 (c3lU 0x1841c4d189c0dc9499c5948d51504c1a9e24d490422212244db3a1a90844414867a98432501890289883441221108c10a407021a007e069) c3lZ)
 (c3lU 0x423282b941bb380b2a32a1321b899219084c53b21a90835c18898a675342107542918111410a0c20a0864058807e048) (c3lN c3lZ
 (c3lU 0x2c02aeace40c4ac48e8c2468a8626170f4ca684211f5222de2994c904231a424d3c32a1180c5e24498a76354201948291883411209140c20a407021a007e089) c3lZ))
 (c3lU 0xe0c90c9043208cae904906aea6c4626a2412f14c8a46209a310aa619d0d484162424533c49a920831144478b96534210542311441221108c10a406821a007e088) (c3lN (c3lN c3lZ
 (c3lU 0x59880994185d91d45d491508c50cc26de1950c8423e9445d43b2a1188473284b98765423108ac189841421303090c82a0892064007e069) c3lZ)
 (c3lU 0x18bb032102b18b2b43a8ab9a2a10992043cdb2a1810c01882987b65420138051035316ca86402ff92129e6d950840dfea40bd5cb2a18813ff301a87b65420134f8183821441288c84a4052031007e0c8) (c3lN c3lZ
 (c3lU 0x4ccac02e60cea2af0285086e2a8686441356eca864032ccb0a6add950c84259960c5d3b229900cb31c28ba76453210966383889411221140c40a1092060807e089) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRLRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x5815d9195915dc90dcd18d09484c42e9e194c90065e2425d43b1a1280c88444ba876435201976311811421285140c40a2060858207e069) c3lZ)
 (c3lU 0x141d9195d8d41d099945194d048d0c842a25d9508c4218482544bb2a1009c2e901a986745231066d08972f0c68a403084a22e5e1914c8060d14254c3b2a1908414188a9876543210824309811421140c40a2098268407e0e8) c3lZ)
 (c3lU 0x1841591cd81e14915d9d08d9cd0d1484842e5e1950c841b22444d4339a29083253089a7863452106a6511809441121090c20a4038807e068) (c3lN c3lZ
 (c3lU 0x39011b383aa30aab3a329a9a08a1185c4bb29a108498488ab87654321089c511809441211182c208c068832007e049) c3lZ))
 (c3lU 0x3829b04328a2b9334213b22a29ba09190984c3db2192882b74847b98654321055c611421209140c4089058232007e048) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6ce2c4a0ca8ac8a6ca4288642618092111410a0c10a4098268852007e00a) c3lZ)
 (c3lU 0x10323b2abb30a393a2b228a9a119884d43b22918846aa0498b764532018c4311821241090c40a8290862058407e049) c3lZ)
 (c3lU 0x5607645875245376569217864314323210a987654230165698572cf0a84620f2111269e18d14841e014453cc321a9082da188a869745321058a1918114411090a0c20a4068207e0a8) (c3lN c3lZ
 (c3lU 0x2ac2c4ae0648aec50e28648c66a8212f50ca8642118c522dea19148c42318a24bc532299084630c8b78a65423108c6189883411221140c08a4092070207e089) c3lZ)))
 (c3lU 0x8c4e70e26c08cac4b046ac6ea8a248621316cea8602489a42262d9d500c491348244d3b2a109822590289a765432013d9111134eca846027b2212269d95084c0efc4144d33aa190095484889a675423012a9089730ec8a6420811222e61d9148c41022424dc3b2a19082042889b876542310408509821440c84a4062038207e187) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe0c2a0ca6ae8cacce68ae4862846421209141090c08a109206204c038207e00a) c3lZ)
 (c3lU 0x43b832a2b8c3aa31c1b22a0abb120998905434ba9a108440488a976845321087e8918094111210c0c20a4078007e048) c3lZ)
 (c3lU 0x6472615062347852536747551343210a9867452310749809530ce8a4260e9300aa619d14840dd1e00d4c3b2a19083a2904a987654312074520514f2ca84620dc4a1229e595084c1b8941544bb2a1188270184a89765421304e03054111210c0c40a2099068207e128) (c3lN c3lZ
 (c3lU 0x1e14118dcc2059195161dd8d44d0948842e25d88d5042342825bb4c12a1884814449a8675423108ca4898412111090a0c2091064038207e069) c3lZ))
 (c3lU 0x4267562657306715724563413543120a987654321065f809530eca86240cbf00aa61d9148c419748254c3b22909832e902a987645210365b20334d0e8a4620b98a1269a1d1484c173141544bb2291882cf184a897645213059e3054411110a0c20a4098269007e128) (c3lN (c3lN c3lZ
 (c3lU 0x1333c0a32a382a1c31aa41328a19910854bc321a900c86542a6798243510902889841209121090c2091064058207e049) c3lZ)
 (c3lU 0x6138650637821653584179874225441320a97864523017df18552f0c8a4620fbe306e29d9508c41f518254bc32291883ee2c4a97864523017da58552f0c8a4620fb4b0625e99508c41f59425cc3b2a118829f244b78a6432510752189809411240c20a9094032007e128) (c3lN c3lZ
 (c3lU 0x215819595cdd9495d9290c864490d0c842a61d914c8424112253cc31a2908482144a8796534210904189809421211140c40a2091070207e069) c3lZ))))
 (c3lU 0x1c18555c9a521c41a1149e58d22114d0c84c8269e1914c480a1cc24d3c32299081439829a786453210285303350ec8a46207164126a1d91484c0e2c814d43b2290819c4901a879654321038710950f2ca8624070e20aa1e5950c408e1440d43cb21a90813a488a87965432101ba90950f2ca8624037520a6a19d50c840661824d433aa18900cc302a987654310237a391530ec8a62046f8712a61d914c048df0e13c4d31aa10818a18887a965423103123090f52ca8426062460a1ea5950840cbe8c0cbd3429a1080a514887a695423101062890f4d2a8426020c509e1aa4d14840528643cb5422918808f0c4796a845213011e1858214110c0c82a4052007e367) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa8caca28426e28ca68ac426c448601883411221140c08a4092078007e009) c3lZ)
 (c3lU 0xc480ed0260b0c6eeacc8ad0648a28644210f52ca846210dd90a1ea59508c061bb20d43cb21a908415488a9876534210572891809411221140a4052038807e088) c3lZ)
 (c3lU 0xc024ec8210ae8ea6cd3086ae84aa8662441530eca86402e1ea12a61d950c085c3d41544b3aa1881385a819a876435210707409350ec86a240e0e80a6a1d90d4409c1500d4c3b21a90833b884a9876435120677105530ec86a204cde206a61d950c481c096254c3b2a19083812c2b98765342106f8509730eca68240df0a0ae61d94d0409bd940dcc33a9a108293244b9867534120526485512eca68420a44612a25d94d0481488c154c3b21a9082610c4a98764351204c21858112410a0c40a8292061007e288) (c3lN c3lZ
 (c3lU 0x30391ac0bb2a043a1b11b31a8aa1a110854b3c121a88466a04b7a864523108b43092111410a0c2091088864058207e049) c3lZ))
 (c3lU 0x3831284328a2b93241bb322c2b9a0999090544bb2a1908306c04a897654312060d805512eca86204c17006a19e514c8414a4225433ca29890294842a89765432105f8a09512eca86240bf140aa25d950c4097ca80d43cb2a19082fe484a87965431205fc905152eca86420bd0c122a5d950c4817a1814c53b2a190828814498a76543120510285411241120c408a058231007e1c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x65037166847276587542214354321089a76352401990c85821441211108a0894062051038207e02a) c3lZ)
 (c3lU 0x2b0338a43239a91b3aa3aa110a1a99084d43b21928846f304a967825341088c489809421211140a408a051038207e049) c3lZ)
 (c3lU 0x2b01abb2ba1c2bb23cc18a41a3209909104d43b1aa1083b46089a8765432106e058514f2ca68420f38a221ea594d0841d80c443d4b29920830c184876a9432510568189821409241090a8294062007e0c8) (c3lN c3lZ
 (c3lU 0x13328131ab932320bb1a8a9a219084d3c31a29084ad288a897653421091e3118114091210c0c20a4098868207e049) c3lZ)))
 (c3lU 0x810ece0ca90ca870a84eaf2c4c8e6a24664214ed308a462096a2129da611484c12d44153b4c229081a5a881a67895423104b50894cf12a8426096a10a99e2550840d2d420dcc3b22918825a604b98764521304b4c05730ec8a4206969806e259d508c412d2825c4b3aa109825a502b89675421034b4a038114412209408a078007e187) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x9b0932c13831938b212b221a8985c53b11aa00cc21449b786432501980189883441221110c08a4092070249007e04a) c3lZ)
 (c3lU 0x745660317074525676264532134532109a876354210899209821441110a1094062048838207e029) c3lZ)
 (c3lU 0x382b0a0340aab40ba39332baba1211919884bc5b2192883a948479b86342510752609221141088c10a4052039007e048) (c3lN c3lZ
 (c3lU 0x702656476582646417654143532130ba768453210957309530ec6a48031aa41269e194c90423544254c3b2299084a6188ba8764523108e0309841421090c08a2098268454007e0a9) c3lZ))
 (c3lU 0xad08ec10e24ae4c08cae870a86e6428624150f2ca68240abf112a1e594d084157e2153c4b22990834ec04a789645312069d8054f12c8a6204d37006a25d914c84139422544bb229890272842a78964532106989094f12c8a6240d3120a9e25914c409a5a40d43cb229908312444a879645312062488514f2ca86420998a1229e5950c4813314143d4b2299082f318487a964531205e6305411241120c40a2068219007e208) (c3lN (c3lN c3lZ
 (c3lU 0x8ec4c62e4c0ca84e6c8a2a6a486212091110a0c20a9094064058407e009) c3lZ)
 (c3lU 0x57816481026378087646544836524353120a978654320182f2854f30c68a420c761229e25950c842099a254c3b2a118841234289a7653241081e60972f4c8a4621024a126e1d8d50841b41244d43b2a11882d6244b89763524105fe289809421140c40a2098231007e128) (c3lN c3lZ
 (c3lU 0x1d19615cd9ca19019055a10dc494d0c8426add950c8425b16145d3b2299084b61c2a98765432108e2189883411221140c40a1092060807e069) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRLR : E19B.Tree :=
  c3lN c3lTRRLRL (c3lU 0x657218645708145065349138675624331220a9876453210275811530ec8a46204e7012a61d91484c09ce0154c3b2a1900938a84a9876543021271505512cea862044dea066a1d9508c409b5024d43b2a1098136a029a87654210326b40334f0c68a420436222a5e1950c84075c4254bc32a18900eb882a97865431021c7103712ce8a62044d0b12e259d14c0489a1613dcc32a11881332847b986542130266504f730ca862044c8a05ee5a150c840921223dcb42a1890124242a9b865432102463095370ca8624048c609aa25cd50840598643545caa118807f0c46a8b95421300fe1852210c0c20a8294061007e327) c3lTRRLRR

set_option maxRecDepth 100000 in
private def c3lTRRL : E19B.Tree :=
  c3lN c3lTRRLL (c3lU 0x10e0862c0cea866084cf08cf0ca870e64aa42421530eca82640167122a61d950c4802ce2254c3b2a1908059c42a98765432100ed811530eca846201db012a61d95084c03b60154c3b2a1081873c01a97865432100b111152f0ca84620162212a5e195084c02c44154bc32a1908017848a978654231002f08952f0ca8426005e10ae61d914c8402c2845cc3b229188058504b98764521300b0a05730ec8a642005d122e61d9148c400ba225cc3b2290980174429b8765432100d2611370eca846201a4c126e1d95084c03498155bc3229908069288ab7864523100d250956f0c8a42601a4a0a6e1d950c8403a9244dc3b2a11880752449b8765421300ea485421240c4092038207e386) c3lTRRLR

set_option maxRecDepth 100000 in
private def c3lTRRRLL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x371664727036465634847525421352108ba76543210967889174eca864032db10ae61d914c8425c60254c3b21a90849b844b9876453210944889411241120c20a1094060838207e0a9) c3lZ)
 (c3lU 0x62026854703741567546547335411230a8b7645231084ca09516ec8a426109940aa2dd914c40a12a80dbc4b229188401484b7896452130802905730eca84620aed112e61d95084c15da214d3c32a11883e82849a7865421307d0505811421241182c4069032007e128) c3lZ)
 (c3lU 0x60574076455260573184653746213223410b98765423015a5285750ec8a6420d65822e29d90c9441aa8c24c5b3a9a1082fc148b8a674325104f4289809441110a408a062058207e0a8) (c3lN c3lZ
 (c3lU 0x2b3828c03421a92b3b22b9910a19a1084d43b219288494304a97685234108b2489809441211120a408a051038207e049) c3lZ))
 (c3lU 0x384328a3b4282b3a8b1c40933aa190a211854c3b2a1908260982a98765432104bf3034f3708a4620995211eae6150c84132984435d4aa190827918868ab94523104f2309811408c82a405202a01c007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc6cac4a0a8c2c8ca624a88642618212111090c0c10a4098268452007e00a) c3lZ)
 (c3lU 0x4e20cae8eace0c850b02cca882a646641530eca8640315d60aa61d950c8422b2c0dd3cb192a08454284b7a962435108b0309841483211120c2088864019007e089) c3lZ)
 (c3lU 0x3830ac02b21bab41a1ab3a2c1a3a19091084bc5b2192883ab48479b86342510756609221141088c10a4052038207e048) (c3lN c3lZ
 (c3lU 0xcaac0a8c0c6aace64ec8442866284152ed0a684211f8922de6194d08063f0c453b4c2299084490c8b79863425019261898115052410a0c40a8292060807e089) c3lZ)))
 (c3lU 0x1c50059408dd5d9091d499861cc94d0c42a5e1950c840e744454bc32a11881ce884a978654213039d105730ec8a6420739422e61d9148c40e72825cc3b2290981ce5029b87654321036e491370eca846206dc9126e1d95084c0db9214dc3b2a190809f1489b87654231013e289370eca8426027c50aade1914c8404f86455bc322918809f0c4ab78645213013e185883421240c4092070207e1e7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x4a0f026eca8ce908cca6c268a46421821441109090a4088862051038207e00a) c3lZ)
 (c3lU 0x62e48ae50e068ccb0ac4650e8cca826421350eca864210722126a1d950c4820e4414d433aa190841c8449a867543120839085730ec6a8421071212e61d8d504820e2415cc339aa10841c444b9867354120838885370eca68421070a126e1d94d04820e1414dc33a9a10841c2449b867534120838485821441210c10a4062038207e188) c3lZ)
 (c3lU 0x3aa3183b123b1329bcb8ac32a18992a09053c4b2a190833d884a789654312067b1054f12ca86204ce2206a259d50c8413a422544b3aa1890274842b879654321067a90970f2ca86240cf520ae1e5950c4099c240dcc33aa1908274444b98675431204e8885730eca864209f8a12e61d950c4813f141544bb2a190827e184a89765431204fc305811421240c40a2068219007e1c8) (c3lN c3lZ
 (c3lU 0xdc59519d019cd961d8dd9515084c8842e619d4d08425060254c339aa108495844b987653421093e909421211140c40a2089060838207e069) c3lZ))
 (c3lU 0x1459d5d20581949a1c858d5e10d0c8c8502de618d5084189a843dd4329a1082ad30898a674532105de291421209110c408a058834007e068) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x8c4ccaca0ec4ca8a42628668418114093050a0c82a089406105202c007e00b) c3lZ)
 (c3lU 0x601750817735667455138654423234120b98764352109038094212110c0c40a2091068218807e029) c3lZ)
 (c3lU 0xcaa08d0e2d0490ae4d0a6ecea668244621350ec6a8420d618226a1d9148c05c7aa14d43b22918838f541a796843521060a8918094412110a094062058807e088) (c3lN c3lZ
 (c3lU 0x65451705748237257645983143263210a96783245109468894092211110c0c10a4092038207e029) c3lZ))))
 (c3lU 0x61a1c80d5c611c9941949dd9448d104c2a61d9508c40bc60254c3b2a1098178c02a98765421032f1803512ec8a46204dcc12a25d91484c09b981544bb229081937301a87965423102ce50950f2ca8426059ca0aa1e5950840cb3940d34bc229188167144a69784521302ce2854d2f08a420659c50699e61508c409b862533cc2a10981370c2a679854210326e183491241120c40b108a007e1e7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x160765262573842765634452331410ba976534210966311811421289140c08a2064058207e029) c3lZ)
 (c3lU 0x15819d0cdd84191558d2115c890c54482e25d950840dcea40dc4b3aa10983f3442b896754210380a883570ce6a8025084922ae19d14804e0e920d45b3a9a009421148a8b6754201383a283811441221188c20a4070407e0e8) c3lZ)
 (c3lU 0x57618651087646085275327645323434120a98674325106ef40952ed08a4620dda112a259d508c41b89c4544b3aa1180b6c3828b96735421068c61136f0c86a420a58a226e1d9148c4187942544bb2a19082a618898a6745321051a291811221140c40a089824a007e128) (c3lN c3lZ
 (c3lU 0xaa8213823ab32a39932bb1b1a1099085cc3b219288467484b98673425109188898114091410a0c20a4061038207e049) c3lZ))
 (c3lU 0xc0ae47008ac4eac2aea6c48e28648261350ce8a6402b568222e59d50c8056a5024d433a298902d3a0289a675423015a5209314ce8a6204b464062a59d14c80568422454b3a298902cf842b896745231059c889841120c20b0464058229007e108) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x103b431933b2b0aba989a2a10a184d43b2992084c7904a978635240198f109821441090c08a4098268452031007e04a) c3lZ)
 (c3lU 0x1c18d560115da19451915d4d90488c4c822a5d90c944237c824d4339aa10846c844b87a65234108e2309811421140c08a409825102a007e069) c3lZ)
 (c3lU 0x15d9101a1582055d95150ddd90c4c8c88426299cd14841bbc824c5339a2890377902a89673452105d1089512ce68a240ba210ae61d950c805d73425cc3b2a1810bae682ba8764352107a0c09750ec86a240f4180aea1d90d4409e7b00dcc3b21a90835a484b98764351206b4905530eca68420c34a12a61d94d04818694154c33a9a108355244a98675341206aa485811441120a208c061038207e1e8) (c3lN c3lZ
 (c3lU 0x706450473686514576437465123523210ab67843521093a4898092110a09108c064052038207e029) c3lZ)))
 (c3lU 0x193bb2282393a9b132429a9c320aa1908544b3aa0819158842a89675410232b1083730cea8206456110ae619d50408cac220cdd3b2a00991582829ba765401232b0503156eca8026456060a2add950048cac0c0d4c3b2a10981490c2a9876542103292183911421240c40a2068807e147) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xce8e2ccb06c80c8eec6a84626a4241441221109090c20a4091070248807e00a) c3lZ)
 (c3lU 0x5061765106726974865374322344315209a87634521089d289350ec86a42113650a2a5d90c9442264824d4339aa10844784489b76253410884289811421140c08a4098249032007e0a9) c3lZ)
 (c3lU 0x1bb1343aa32a4b21843993aa0b0aa1909054c33a192883b4a04a9768452310765089512cea84620db130a9e5a0d14841a08a45433c9aa1082dc0c8b867935241074c189811221140c40a087024a007e0c8) (c3lN c3lZ
 (c3lU 0x1d8818559c8e095d5d924dc9150c50c842a19e54c904251a2254c3b1aa10847f244a79863452108f82894212111090c0c40a2091070207e069) c3lZ))
 (c3lU 0x15e099c19518121c54dd8916158c50cc8842e61d8d508419c2445cc339a29082c24489a786435210540511841211120c08a204c038807e068) (c3lN (c3lN c3lZ
 (c3lU 0xbb10b3290392b23b2a3aa1a1909854c33a1a908490a08a986754321091f091821209140c40a109887024a007e049) c3lZ)
 (c3lU 0x10aec6ca0c6f04aac608a2f0c4e84288264152f0ca86420ffe30ae29d9508c41fd182544bb2299083fe2c4a97864523107fa58512f4ca84620feca12e61d9508c41509224c3db21a90830f0c8b78a6432510756189809411240c20a8294032007e108) (c3lN c3lZ
 (c3lU 0x486b0ac4e048acc286a8cc26a82461821483209140c40a1098852007e009) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRRLR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1959205d94160dd190a099cc904cd484269e18d508065e2a14c53b2192884ba184a89765243108de289809421241110c4092061058207e069) c3lZ)
 (c3lU 0x18c1458099ce15891cd594dd085510c42a5e18d148061624454bc3229900c004848a976543210848609152eca86241098c09ee25950c805fe9423dc4b2a18903ed2828b97645320157c489885411221140c20a4038207e0e8) c3lZ)
 (c3lU 0x7816746562053785748645645343212310a97865324106c3109370ec6a8420d44c226de1914c8419114455c3b2a118827a284ab86754231061a489441221090c20a0894038207e0a8) (c3lN c3lZ
 (c3lU 0x60247715625053626354615332441087b963542108ec3112411090a0c10a8494062058207e029) c3lZ))
 (c3lU 0x20a18d45c214d80dc9a19451d590514c90829e258d490415524254c3b2a1180aa9382a98765423105507034f12c8a4602a9cd09e6e18d50841531843c5cb1a12882a518489b76532410548289883409241120c40a2019007e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xcace26e0ca4e8ca68ea424868a46214412111090a0c10a4092060838207e00a) c3lZ)
 (c3lU 0x1b8b42b232821bb43a2baa1a291908905cbc3229908468c04b98675432108cc889421241090c40a2091068250807e049) c3lZ)
 (c3lU 0x3828b023283292a433941ba1bb2a1918908544bb2299083c6888b896754231078c8894412090a0c20a1094058207e048) (c3lN c3lZ
 (c3lU 0xe22eec480c46ace43086c4a866a82152f0ca846211e8912de61914c8423d0a45c3d322990847d0c8978a65423108fa189883441209120c10a2094070207e089) c3lZ)))
 (c3lU 0xc6ea80cae0a4ccb30e26e6a906e84284642150f2ca86420872212a1e5950c4810e44154bc3229908121844a978645312024308552f0ca86042869512a5e1950c8050d2a15c4bb2a1188215504b897654213042aa05712eca86204845406e61d950c840caa225cc3b2a18901954429a876534210400611350eca846207f4c126a1d95084c0fe98154c3b2a1908210188a987654231041e309530eca8426083c60aa259d50c840808a45cc3b229908100144b9876453120200285811421240c4092058207e287) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x1726016507237526515264314430ab786325401984509841483211120c20b0288864019007e02a) c3lZ)
 (c3lU 0x7653476542763518561376534214232100a9876543210881809530eca8624110300aa61d950c40a20600d44b39aa10843c844a8967354120879085512ce6a82050f2106e61d8d508421e2425cc3b1aa09043c482b9876354102878903411221140c20a108c078007e128) c3lZ)
 (c3lU 0x194118dd8dc9519cdd952a5c86050c94842a61d950c841cea6154c33aa1908399448a9867543210706491530cea84620a70912a259d14c841c18a4544b3a2918829c144a98765423104e8189809441221110c20a4070207e0e8) (c3lN c3lZ
 (c3lU 0xac4ecaae2c0cea8ec8706e4628842641841221090c20a1098860854007e009) c3lZ))
 (c3lU 0x2bb1280c3c033a1b2a2312ba1b2099910854bc32a1188305884a97684523105730898114412209408a060839007e048) (c3lN (c3lN c3lZ
 (c3lU 0x2bc0b08313ba043b22a39322a11a998904d3c32a1900c83942a98762453108ab089821411140c4089062058230807e049) c3lZ)
 (c3lU 0x4725706544567543598717823613623120b78964532017c91856f12c8a6420f92306de6194d0841f2a845bcc32299082d9448978a63542105f2191821411240c4090868832007e0a8) (c3lN c3lZ
 (c3lU 0xc404e6c8aae2cce48a6ea268824618094212110c0a2099068854007e009) c3lZ))))
 (c3lU 0x1958145ce01e1056158dcdd15aa45190c48882a61d950c084dc32254c3b2a19009b8642a987654321036ec8374ed0a864206d9822a61d950c840dab0254c3b2a18901b5602a9876543102368c03350ec8a60426c53126a1d914c804d8a615cb43a1a908169488a968745321016290952d0e8a62402c520ae1da5148c40c42225c3b4a29098188442b87694521032f888352f0ca860426c4d12a5e1950c804d89a14dc339a29081693089a867543210162609350cea862402c4c0a2d9e5508c40c412245b3caa10981882428b6795421032f84830f4d2a8462029c5121e9a55084c0538a13c354a291880a70c4786a945213014e185821441303090a4052007e367) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x65073606515276545463143224310978a6342510964909821409211140c90a4052038407e029) c3lZ)
 (c3lU 0x76587370654806781265438342531422510a9876542301738709530eca86402e74e0aa61d950c805f99a454c3b2a1180c04344a987654320180a685152eca864210c4c222a5d9508c420e1824d43b1a1288408284a9867543210794491530cea84620d20912629d90c9442040c2544b3a299083ca148a8967452310690289809441221110c20a4098207e1a8) c3lZ)
 (c3lU 0x2b23b03929ab0232a4bc09b293891a189054c3b1a1288383a04a97865423106c1109512ec8a4620df530a9e6190d4841b40c45434ba1a9082620c8a76985324105e01898112210c0c20a0868254007e0c8) (c3lN c3lZ
 (c3lU 0xd0ecaea6c0e48aeacc2a824868642134ed068a42122092269da0d0944235122544b39aa108499148a89673524108d22898094411110a0c20a4098270407e089) c3lZ))
 (c3lU 0x2823b0410b3b29bb41aa2c23aa1091a190854c3b2a1180afa5449a8765423015faa856f30c684a20bf1412e259d4d0841492245bb4c1a12882ca44498b765423105e02892111090a0c2094064058207e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xce484cc62cc4a8e6a62aa824861809411220c40a1098468252034007e00a) c3lZ)
 (c3lU 0x15819151d581d4d19558dc490cc84825e2990c94423f2423b5cc229900c5714876a895324108dc289885409221140c10a407021a007e069) c3lZ)
 (c3lU 0x31c2b02a3b2a2cb89c1abb41a38a1191084d33c21a8813d49449a6784350127a9285350ce86a420f024126a19d0d4481e04814d433a1a8813bd901a97684532105d308952ed08a6240ba610ae9a1cd14409ea2c25d3439a28093d4582ba876345210780a09750ec68a240f0140aea1d8d14409dea80dcbc32a19082e9484b97865431205d2905530eca68420b58612a61d94d04816b0c15cc339aa1082d6144b98673541205ac285811421140c408a061058207e248) (c3lN c3lZ
 (c3lU 0x9d9419501159195cdd8c904d4c4882a619cd5040a3f120dc4bb29a00947e181a98765431028dc1838115092410a0c20a8494061007e069) c3lZ)))
 (c3lU 0x7035604765506217837646543783521423210a978654321044110952f0ca8624088220aa5e1914c8408dc2254bc322989011b842b9876453210440a09730ec8a624088140ae61d950c8408da225cc3b2a189011b4429a876534210480611350eca846208f4c126a1d95084c11e9815d3c31aa108240288ba78645231047a50974f0c8a42608f4a0a6dda10d4841259244dc3b2a11882492449b876542130492485811421240c4092038207e227) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc6c0e844ce2ac4ac682a486a8261811421285140c088c061058232007e00a) c3lZ)
 (c3lU 0x3a8229011aa2b3b2a2bb18a11b18904d4339aa10844924898a67534210892291885441221110c20a4070218807e049) c3lZ)
 (c3lU 0x3b32a03b420ab23a9c29c1439290a1990854c33a29900b9f382a897654230173e685350eca84620d80a126a19d508c41d91224c53b2299083b218898a674532106c02914112091210c0c20a4098207e0c8) (c3lN c3lZ
 (c3lU 0x30bb20843aa022b341b9392191a298a9054bc31a29084a92c4a978634521094e58514f2ca8462127ca1269da0d094423312243cd311a288461184987a65324108d81898092111410a0c20a8291064007e0c9) c3lZ))
 (c3lU 0x7156036276873458476543547643215210a987634251068f40952f0ca84620d16212e61d8d5084170a444dc3b2a1908346308ba867542310616489841221090c20a0854038207e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x98bab02c123b41b9322b932a2198855c3b21a9084786087ab865432108ea611883409241110a209404a038807e049) c3lZ)
 (c3lU 0xaec20c8a0e906cea8ca48ca66484226136f0ca86025052821ee61950c08609d014dbc32a1009c12a01a9b8654310281ca033714ca86403044a11ee69950840e08140c5bcb2a19083182488b796543102530483841289120c2098464031007e108) (c3lN c3lZ
 (c3lU 0x139b820b3283241aa1c41baa2a0b191084d3c3229900cb5542a98765423108d0889811421209140c4092061058207e049) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRRL : E19B.Tree :=
  c3lN c3lTRRRLL (c3lU 0x871346460271858167745476264535233210a9876453201191509530ec8a6042322a0a6a19d148c40895024d433a29098112a029a867452103223402f530c68a42026e2222a5d914c84044442454bb2298900888827a9683452101f5090f50d28a64203d2111ea1a514c4807a4215d43b2a1188110604ba876542130220c05750eca8420643d806e29d9508c40872825c53b2a109810e502ba96735421021a891752ce8a642036d112ea59d14c4806da2155c3b2a118810c284ab8765421302185058212409406104a038207e2a7) c3lTRRRLR

set_option maxRecDepth 100000 in
private def c3lTRRRRL : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6363056378462571637545142214309b87645231097660956f2c68a4032eca22ade190c94065c94255bc3229900c60248ab7865423108b6489809441211184c20a8294032007e0a9) c3lZ)
 (c3lU 0xc6e4e0c820ace8d06aca90ae46a82462414f12c68a420d7e1229e61950c80609aa153cc32a1908413541b7986435210786891809421240c4092058831007e088) c3lZ)
 (c3lU 0x7546565203678687148475654321343120a79683524106bd089730cea84620c68e22e619d508c058c9c145cb3a1a9083513089b7865342104fc511570ec684a20a98a1269da14d08416b92455c339a128826624497a86345210570311811421140c40a089822a007e128) (c3lN c3lZ
 (c3lU 0x3028ba8c31283298b2a9b91a1a10a043dd32a190847018887ba6542310906309221141088c10a4098468252007e049) c3lZ))
 (c3lU 0xcacea6ae102c6070e2ca290a8ce2486844130f6c864a20a45212a25d950c805481c1544bb2a190828f381987a645230151c684f516c68a420a34a21ee6190d4841461243c4db1a128828b18467a8935241050c289883409221140c40a101a007e108) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x84e46ca0c28e4ac6e8c26a8a24618114412090a0c20a4098468251007e00a) c3lZ)
 (c3lU 0x1581895d2185549dd9551848d0d0c42a61d8d14842313045c53b1a1280c60504b78963452018b69118214852111408c062050838207e069) c3lZ)
 (c3lU 0xe4ac0a8c4ca68ca63104cf0a84286e6421530eca86420c0250aa259d4c9041e24224bd4321a90834c18897a6853421062a291811421140a088a064058207e088) (c3lN c3lZ
 (c3lU 0x6557386560641773552641423243109a68745321095ca89750cea64803221412e5da0d49042562225cbb41a2908460148ab7685324018ec2898114093050a0c2094064058207e0a9) c3lZ)))
 (c3lU 0xae2ce8c6b0a050ce69308ca726f0c8642421350ec8a62408131126a1d914c8410262154c3b2a1908203c04a9876543120407805530eca8620480b006a619d508c4079c2254c33aa10980f3842a879654231040290950f2ca8426080520aa619cd14840d3a2454c33aa1188114444a9867542130228885174eca86420800c222e9d914c840ff98245d3b2298901ff3028b7965423103e450916f2ca842607c8a0a6e19d4d0840d01244dc33aa11880f82449b8675421301f0485421241110c40a2038207e287) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc804e6ce4e2ace8c6a264aa88261821441289110c088c061058232007e00a) c3lZ)
 (c3lU 0xe0c860ca824ec6ecaac62ecea64a2464281421241110c40a2088878007e008) c3lZ)
 (c3lU 0xeac80b06ce0ce430c64ca8730e826844a21314eca84620e51922269d9508c05c8b214d43b1aa108354608a976843521057489114f2ca68420b68a2229e594c9041389424d3b41aa10833d2489a8673425106944898094412110a094062038207e108) (c3lN c3lZ
 (c3lU 0x2b03293b2c389a2bb9329c20a119a10854c3b291a084943049a786342510898509809441221110a4092049038207e049) c3lZ))
 (c3lU 0x41348232b8329b2a3ac2149b0a8a19189053cb41a920831f844b986754231063298534ed086a420a2c922ae19cd094415092253b449a29082880c8b68793425105e0189811421140c40a087022a007e0c8) (c3lN (c3lN c3lZ
 (c3lU 0x1181589e0d85589dc918d448d510c42a61d8d14842423044bd431a2900c83508b8a763524108b6a098214852411108c062050838207e069) c3lZ)
 (c3lU 0x18405d418c95c999095c5e10c950d0c42a1e590d4841eda4453c4b2a1188396484a789654213072c905152ec86a204ed49226e1d9148c41751224dc3b2290982ea24289b6745231057e289136ce8a4260afc50aa25d914c84158064544bb2299082a80c4a8976453120550185883421211140c40a2070207e168) (c3lN c3lZ
 (c3lU 0x2b283b22b420bb1bbb222b98a19191084d3c32192884952849a7683425108d64898092111410a0c2091064038207e049) c3lZ))))
 (c3lU 0x6508174045728078436654763554263213210b9867453210341811730ce8a462067f012e619d1484c0cfe015cc33a2908199ec01a9867453201269489530ce8a60424d290a6a19d508c40ced024d433aa109819da029a867542103339403350ce68a42062a122a5da150c84076c2254bb42a18900ed842b8a76542310336a09714eca8426066d40ae25d950c84065a445bcc32a1908081484b7986543120102904f730ca86420494a11ee61950c4809294145cb3aa19080d22448b9675431201a4485221140c208c061038207e2a7) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x32ab3ab102ba3298b2a18992219084d43b1a92084bd28498a76532410964309809411221140c20a4099068407e049) c3lZ)
 (c3lU 0x32a39b091ba8a33b289ab9a10a192900543cb22990843a484a8796453120874905883441221110c20a4078007e048) c3lZ)
 (c3lU 0x50647468726472046597813485313253120a789634251069d109530ce6a4820b3611269e18d148413394455c3b1a12882ae28497a864352105e8311811441220c20a086821c007e0a8) (c3lN c3lZ
 (c3lU 0x626520316564776237455143431209a78654321091e5114212111090c0c40a2098268807e029) c3lZ))
 (c3lU 0x83423a82c39b232b2a0240bc1b191209184dc33aa1180adec829b8675423015bb9032cf706a4820b722129dae14d08416e2443c35d21a9082a40c8968ba3425105481894110c0a088a068252034007e0c8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xe6c6cac6ac4828c824a42a861809411285140c40b028a062058807e00a) c3lZ)
 (c3lU 0x65506377682505268416753424131432089a765324108ee309821411283140c08a4062019007e029) c3lZ)
 (c3lU 0x195c18d0c19e08611d9194dd508508d4842a619d50c841929844d3c31a29083cb2889a76834521079e4918114091210c0c20a4038807e068) (c3lN c3lZ
 (c3lU 0x570267406416524567645124353310b8a67345201954a09714ce68a0252a1406de5a0d5080647a225bcb41aa00948d441a98675341029084838115092210c0c4092061038407e0a9) c3lZ)))
 (c3lU 0x18bb2a30843a183a993a329a3b2a1109854c3b2a1098239c02a9876542103473803530eca86402740e0aa61d950c840e81c0cdd3b2a1188227304ab876542130444605570eca84206888c062de9914c841139444dbc32289182222829b786451203444503370eca842606cc90a6e1d950840cd9920d4c3b2a10981f9182a98765421033f2303421241188c40a9092007e1c7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xc8ec0ca40c84a8c8ca42a68266418115052410a0c20a8294061018807e00a) c3lZ)
 (c3lU 0x2838b0313831ba92b32a3aa1a190a19085cbc3229908451c04b98675342108a0889421241090c40a1092050838207e049) c3lZ)
 (c3lU 0xace0c2b00ca86cb0e48e48a8c6e8462642152f0c6a8420df0a22a5da0d50841d592453cc329a1083ab188a79685342106f82918114212411829208c060807e088) (c3lN c3lZ
 (c3lU 0x32ab243ab03b0a23ab9228a11919885d433aa1900ca8508ba8675324108b6289841421305090c0892064058207e049) c3lZ))
 (c3lU 0x15d1a0c2085c15c98d5e1d51950cc8590482a1e59508c4140621543cb2a190833dc08b89765423104d8889441221108c20a4068219007e068) (c3lN (c3lN c3lZ
 (c3lU 0x701234650814647618275537564231320b78964352019276056f12c86a40324ac062a5d90d48424898254bb41a2908454244a79864352108a83098091210c0c20a4098251029007e0a9) c3lZ)
 (c3lU 0x3606745642776354985138537215423210a987654321080a985712eca86420e65122a5e19148c41fb14253cc32a11883f6184a879654231067a189809441221110c20a4068207e0a8) (c3lN c3lZ
 (c3lU 0xe0c24c2046ec4ae8c8ca668aa84261811409120c40a2098869034007e009) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRRRR : E19B.Tree :=
 (c3lN (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x654075223041665723654142363510ba87654321095a891841421289110c08a2064058207e029) c3lZ)
 (c3lU 0x382a332b23c282b8943229c391b1099a0904d43b1a2908427888a98765342106ef091370eca864210ccd126e1d950c842191a145cbb2992084313049b867352410648489174ec68a4210186226e9d8d49042058c245d3b22990834614889a765324106a2289809441220c10a4098252007e148) c3lZ)
 (c3lU 0x3821b030ab1ca9323acbc219c3b128a190853c349a9208366844b78964352106c491172f0c8a4620c3ca12a25d950c8415c0c453b449a29083110c8b67983425104da189411241120c40a088a068207e0c8) (c3lN c3lZ
 (c3lU 0x1303b20b2a32439aab9ac3128a19910854bc31a2900c98542a9786345210930a83809221141090c2091064058807e049) c3lZ))
 (c3lU 0x7645506723765456648729541812343120a986754231057898570ed2a68420ae9122ae19d50c841561245d3b42192882a5244b78693524104bc189809441110c20a407022a007e0a8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x766571807546265474262153433210a897645231098ec85821441209090a4090862051038207e02a) c3lZ)
 (c3lU 0x31ab2ba3231b8329ba339a0a91891055c33a2918846424498b764532018c8311821505241090c40a8290862007e049) c3lZ)
 (c3lU 0xace40ea2cceb086ca9084a86d082664421512ce864a20c7a112a619d508c05c034154c33aa1188380681b9876432510782909811441120a408a060839007e088) (c3lN c3lZ
 (c3lU 0x6761565730642715365425434321097a864352109343114112091210c0c40a2098868207e029) c3lZ)))
 (c3lU 0x753665750624834581699748865324123210a978654310247328952f0ca860248e650aa25d950c8411c482544bb2a1890238902a987654310246f203530ec8a6420386112a61d914c48070c2154c3b2a19081d1388a98765431203a4709530eca86420748e0aa61d950c8410c9a454c3b2a189021a344a9876543210434685570ec68a420800c22ea1d9148c40f29825d43b2290981e5302ba8764521033b260334f0ca684208b4a2269e19508c41141424d3c32a10982282829b86743521036c491370ec8a46204a09126e1d91484c09412154c3b2a19081fb188a98765423103f4309530eca842607e860ae259d14c840840a454c3b2a1908107144a987654312020e285811421140c40a2098207e3a7) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xbb1038b13a83122b09922a8a19845d3b1a29084c2304a769845231098a189809485241110c20b048905402a007e04a) c3lZ)
 (c3lU 0x381ab02ba14328a3392a32298a11b190854bb41a1288446a04ab6874532108845098212111409108886404a038207e049) c3lZ)
 (c3lU 0xb8432282c193c328a392b23ab9993219084c5d329a0813a8e0498ba6534012751c053174ca68204e9f806a5a1cd50841d360254b439aa0903a6c02a968735410274b80336ed0a86420e9a8126dda150c481d35014dbb42a18813a5a018967a5342106cf08912cf4a68240d9e10aade194d0841d330255bc329a0903a6602ab78653410274ac0372d4ea86420d9d212e5a9d50c481b3a4145d3b1aa1083673048ba763541206ce605211140a208c052049038207e248) (c3lN c3lZ
 (c3lU 0xb32ab0ba4032990c33a41b921a98a1054bc31a29084982c4a978634521092e58514f2ca84621288a1269da0d094423e12243cd311a288489184986a753241088e189809221141090c20a8291064007e0c9) c3lZ))
 (c3lU 0x8f04c2a64ce0ea4cc8aeea8a2686421530cea86402cdb012a619d50c4099ae00d44bb2a1188334904a897654213066720514f2c68a402b54a2229e59148c054c942544bb229810b18188a8976452310530309441121090c20a4098468207e108) (c3lN (c3lN c3lZ
 (c3lU 0x3b203a92b1aa30192a2b1890b1218344dd22990846e0c8867ba5423108dc1898093050a0c829406105202c007e049) c3lZ)
 (c3lU 0x5a11c1d9419d214588d5d2150c8d4890c42a61d950c805f962154c3b2a19083f2c41b9786543210672891411241120c08a2094038807e068) (c3lN c3lZ
 (c3lU 0x19cd9558dc1058d5a1c90c85510c482a619d508c0644122544b3a29900ca8148a896745230191c289809411221140c20a4098270407e069) c3lZ))))
 (c3lU 0x1008ac06cae50ae4c728c2ecb0890ae2648241134ec8a6420722412269d914c480e448144d3b2298811c6901897a645321038b10912f4c8a624071620a69e1914c408a52a24d3c322980914a542a9867543210318a09530cea8624063140aa619d50c408bf280d4b43aa19080ce484a968754312019c90552ed08a64204b9112a5da114c4809722145cbb21a9081083088a9674532101d8609152ce8a62403b0c0a1e9a4d148405d0a443d34a291880b914487a694521301722858114210c0c4058232007e287) (c3lN (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x746065471625781763576523532132140a876943251097e8894212111090c0c40a2091078007e029) c3lZ)
 (c3lU 0x302c1810b38239b22c9aa4341baa092990854c3b2299083cb848b9876543210796891809421240c40a2051038807e048) c3lZ)
 (c3lU 0x196019141d4c59161d8a194991cc90c44c82e259d508c41841c45c4b3aa1180b073829b8765342106ae61134f0c86a420df0a22ae1d94c90419094253cc329a1082ae18897a68345210558291811441221182a089404a007e0e8) (c3lN c3lZ
 (c3lU 0x1c58195141a109d1d98d1c94cc9504c842a5e18d508424e22254bc3229908496284a97863542108d64894212091110c0c10a4092038207e069) c3lZ))
 (c3lU 0x1c09580d9d594d59c9a14d211c6450d08482e259d14c841854625c4b3aa11883078c2a798643251059b1094f0d2864a20c1a1125e9a0d14841798a453b449aa1082870c8b76893524105da189811441220a089407024a007e0e8) (c3lN (c3lN (c3lN c3lZ
 (c3lU 0xa2caae6c2a48ae26ca844c86864201441221109090c20a4091088878007e00a) c3lZ)
 (c3lU 0x21338a31281b2b929b2a2899932085bd4321a900c72188a7b863524018f2309811241088c40a8292062058407e049) c3lZ)
 (c3lU 0x181c8dd1841519c95195098d54508cc42269d950c805ca4824c53b2a1809391901987a64532017b110930f4ca86024f5e206a1e58d14049c0a445cb43a29081b274819a8674531026366038414110a0c88a2054038407e0e8) (c3lN c3lZ
 (c3lU 0xc2ce288c4e0c64ea8d302a6a8646a421411221141088c20a4091070807e009) c3lZ)))
 (c3lU 0x32a00b42392c38b2339c399242990a9a1054b43aa1900a60702a96875432104bee03536f06a48209794129e26d148c412ea224d5c3a9a10825e3087a8b95432104ba5118114091829404a03202c007e0c8) (c3lN (c3lN (c3lN (c3lN c3lZ
 (c3lU 0x6237657652045656435143412320a9867423510986289821485211140c40b0289062050807e02a) c3lZ)
 (c3lU 0x3b22a8391a3bb128a3432a1891b2099054bc3212988447844b978624531088e889811441220c20a4068250819007e049) c3lZ)
 (c3lU 0x283933b42a339a84238ac313aa18a191890454b39aa10835630897a863452105f2311811421140c40a085882a007e048) (c3lN c3lZ
 (c3lU 0x311b9382a330aaa391ab28a1a0918544bb21a9084ad908a89763452109351118094410a0c10a4098268832007e049) c3lZ))
 (c3lU 0x4756576480618725366543875213223410a896754230157cd05750ec8a6420d51822ea1d94c90413714255c33aa190834c248ba768432510692489809441110a408a062038207e0a8) (c3lN (c3lN c3lZ
 (c3lU 0x1c0d181855891a1da095dd14d4850c84c2a5da0d49042334223dd43211a88477184b86a75432108b0189421211140c08a408a068251007e069) c3lZ)
 (c3lU 0x21d84c19159d4c19150dca2094d90948c442a61d950c8060de2153c4b1aa108363848b87965324106c688972f0c6a482102ca129e6194d0842058c4543db2299083550c8978b65423106aa189441209120c10a2094068207e0e8) (c3lN c3lZ
 (c3lU 0x82cec202c8e68a4cec6a6a44a8621809421210c82a4092054038807e009) c3lZ)))))

set_option maxRecDepth 100000 in
private def c3lTRRRR : E19B.Tree :=
  c3lN c3lTRRRRL (c3lU 0x706150461386327874556734a917234325210a98765431202b1889530eca8642056310aa61d950c840abe20d4c3b2a1908156c04a98765431202ad805530eca86204557006a619d50c8407942254c33aa18900f2842a98675431021d1083530eca86240551312a61d950c840aa261543cb229908153484a87964531202a6905712ce86a420549122e259d508c40a8a225c4b3aa1098151442b89675431022a0883350ce6a84204e89226a19d14c840499224d433a2989009324298a67534210274291314cea8642024c5126299d50c480498a154c3b2a11880840c4a9876542130108185441221110c20a4070207e327) c3lTRRRRR

set_option maxRecDepth 100000 in
private def c3lTRRR : E19B.Tree :=
  c3lN c3lTRRRL (c3lU 0x10c4aec0a270f0c80ca28b229048e6c8264641136ce8a642028641226d9d14c48050c815d43b2298900a0584ba876453210140b05750ec8a642027d606a6d9d14c8404f28254db3a2989009e502a9b6745310213aa03530eca86042271312a61d950c8044e2615cd3b1aa10809b488b9a864532101349097350c8a624026920ae6a1914c4084ca40dc534a29908098444b8a6945312013088516f2ca8642025ca222de5950c8404b14245bcb2a1890096282a7b8654321012a3094f70ca8624025460a9ee1950c4084a0c0c34d5aa118807e0c4869ab5421300fc185821483140c4062029007e307) c3lTRRRR

set_option maxRecDepth 100000 in
private def c3lTRR : E19B.Tree :=
  c3lN c3lTRRL (c3lU 0x321786746518628459360a98124837655432108ba765432100cf981530eca8620419b222a61d9504c083364254c3b2a0819066c829b8675421030cb903370cea842061931226e19d50480c326224dc33aa0811864c42a98765432100c7811530eca8462018f012a61d95084c031e0154c3b2a1081862c01b9a765403210b5191734eca8604216a312e69d950c8042d461544bb2a190804c888a8976542310099109512eca8426013220aa25d950840c25440d44b3aa190801e848a896754231003d089512cea8426007a10a2a5d9500c842d264454bb2a181085a4c48a9765432010b4985730eca86420131222e61d9508c40262425cc3b2a109804c482b9876542103094903730cea86420079122e619d508c400f2225cc33aa109801e4429ba765432100b6511374eca8462016ca126e9d95084c02d941455bb2a190805b1888ab765423100b6309156eca8426016c60aa61d950c8400e06454c3b2a118801c0c4a9876542130038185421240c40a2068207e526) c3lTRRR

set_option maxRecDepth 100000 in
private def c3lTR : E19B.Tree :=
  c3lN c3lTRL (c3lU 0x670841506520578123934765941685384324120a9876543102083511530eca82604106a12a61d95040c820d4154c3b2a1081840a81a986754310207f491530cea826040fe912a619d5040c81fd214d343aa190803ea089a68754231007d40934d0ea842600fa80a69a1d50840c1ed00cc353a2990803c888986a745231007910930d4e8a42600f220a61a9d14840c1dc40d433caa190803a848a867954231007508950cf2a842600ea10ada25d50c8400da445b44baa118801b484b689754213003690550f2c8a26400e4e22a1e5914c4801c9c2543cb229908039382a9876453210032611530ec8a4620064c12a61d91484c00c9815434ba2990802b288a869745231005650950d2e8a42600aca0aa1a5d14840c14940d4b3c2a1908011248a967854231002248952cf0a8426004490a9e25914c840080c453c4b229188010184a7896452130020305821240c40a821a007e4a6) c3lTRR

set_option maxRecDepth 100000 in
private def c3lT : E19B.Tree :=
  c3lN c3lTL (c3lU 0x64815265450794218601398742836542733210a9876543210051811530eca846200a3012a61d95084c01460154b43a29881027b08a968745130204f60952d0e8a206409ec0aa5a1d14840c13580d4c33aa1908025a08a986754231004b409530cea8426009680aa619d50840c12500d44bb229908025908a897645231004b209512ec8a426009640aa25d914840c12480d44b3aa0990023388a8967543120046709512cea8642008ce0aa61d9144c80119a454c3b229890023344a9876453210046685530eca86420088c22a61d9508c401118254c3b2a1098022302a987654210304260352f0ca86420068a22a5e19508c400d14254bc32a109801a282a976845321004049152ed08a4620080912a5da11484c01012153cc32a1908020188a79865423100403094f30ca8426008060a9e5a114c8400d0a453cb422918801a144a79684521300342851210c0c20a4098207e4a6) c3lTR

set_option maxRecDepth 100000 in
private def c3lpre : List E19Cert.Row :=
  [⟨[63],[],[(449,1,205163983024656),(450,1,205163983024641),(452,1,205163983024161),(456,1,205163983012641),(464,1,205163982766881),(480,1,205163977851681),(705,1,205099558515216),(706,1,205099558515201),(708,1,205099558514721),(712,1,205099558503201),(720,1,205099558257441),(736,1,205099553342241),(833,1,205091505451536),(834,1,205091505451521),(836,1,205091505451041),(840,1,205091505439521),(848,1,205091505193761),(864,1,205091500278561),(897,1,205090750476816),(898,1,205090750476801),(900,1,205090750476321),(904,1,205090750464801),(912,1,205090750219041),(928,1,205090745303841),(960,2,205163983024656),(1217,1,203037974213136),(1218,1,203037974213121),(1220,1,203037974212641),(1224,1,203037974201121),(1232,1,203037973955361),(1248,1,203037969040161),(1345,1,203029921149456),(1346,1,203029921149441),(1348,1,203029921148961),(1352,1,203029921137441),(1360,1,203029920891681),(1376,1,203029915976481),(1409,1,203029166174736),(1410,1,203029166174721),(1412,1,203029166174241),(1416,1,203029166162721),(1424,1,203029165916961),(1440,1,203029161001761),(1472,2,204133190873616),(1601,1,202836647621136),(1602,1,202836647621121),(1604,1,202836647620641),(1608,1,202836647609121),(1616,1,202836647363361),(1632,1,202836642448161),(1665,1,202835892646416),(1666,1,202835892646401),(1668,1,202835892645921),(1672,1,202835892634401),(1680,1,202835892388641),(1696,1,202835887473441),(1728,2,204004341854736),(1793,1,202819786519056),(1794,1,202819786519041),(1796,1,202819786518561),(1800,1,202819786507041),(1808,1,202819786261281),(1824,1,202819781346081),(1856,2,203992262259216),(1920,2,203991255626256),(2241,1,153559950963216),(2242,1,153559950963201),(2244,1,153559950962721),(2248,1,153559950951201),(2256,1,153559950705441),(2272,1,153559945790241),(2369,1,153551897899536),(2370,1,153551897899521),(2372,1,153551897899041),(2376,1,153551897887521),(2384,1,153551897641761),(2400,1,153551892726561),(2433,1,153551142924816),(2434,1,153551142924801),(2436,1,153551142924321),(2440,1,153551142912801),(2448,1,153551142667041),(2464,1,153551137751841),(2496,2,171147842040336),(2625,1,153358624371216),(2626,1,153358624371201),(2628,1,153358624370721),(2632,1,153358624359201),(2640,1,153358624113441),(2656,1,153358619198241),(2689,1,153357869396496),(2690,1,153357869396481),(2692,1,153357869396001),(2696,1,153357869384481),(2704,1,153357869138721),(2720,1,153357864223521),(2752,2,171018993021456),(2817,1,153341763269136),(2818,1,153341763269121),(2820,1,153341763268641),(2824,1,153341763257121),(2832,1,153341763011361),(2848,1,153341758096161),(2880,2,171006913425936),(2944,2,171005906792976),(3137,1,149235455767056),(3138,1,149235455767041),(3140,1,149235455766561),(3144,1,149235455755041),(3152,1,149235455509281),(3168,1,149235450594081),(3201,1,149234700792336),(3202,1,149234700792321),(3204,1,149234700791841),(3208,1,149234700780321),(3216,1,149234700534561),(3232,1,149234695619361),(3264,2,167926616568336),(3329,1,149218594664976),(3330,1,149218594664961),(3332,1,149218594664481),(3336,1,149218594652961),(3344,1,149218594407201),(3360,1,149218589492001),(3392,2,167914536972816),(3456,2,167913530339856),(3585,1,148896472117776),(3586,1,148896472117761),(3588,1,148896472117281),(3592,1,148896472105761),(3600,1,148896471860001),(3616,1,148896466944801),(3648,2,167656838935056),(3712,2,167655832302096),(3840,2,167635699642896)]⟩,
   ⟨[63,449],[],[(578,3,205031107473921),(580,3,205031107473441),(584,3,205031107461921),(592,3,205031107216161),(608,3,205031102300961),(642,3,205030604157441),(644,3,205030604156961),(648,3,205030604145441),(656,3,205030603899681),(672,3,205030598984481),(770,3,205018524561921),(772,3,205018524561441),(776,3,205018524549921),(784,3,205018524304161),(800,3,205018519388961),(1090,3,201938731020801),(1092,3,201938731020321),(1096,3,201938731008801),(1104,3,201938730763041),(1120,3,201938725847841),(1154,3,201938227704321),(1156,3,201938227703841),(1160,3,201938227692321),(1168,3,201938227446561),(1184,3,201938222531361),(1282,3,201926148108801),(1284,3,201926148108321),(1288,3,201926148096801),(1296,3,201926147851041),(1312,3,201926142935841),(1537,4,201668450071056),(1538,5,201668450071041),(1540,5,201668450070561),(1544,5,201668450059041),(1552,5,201668449813281),(1568,5,201668444898081),(2114,3,135968033354241),(2116,3,135968033353761),(2120,3,135968033342241),(2128,3,135968033096481),(2144,3,135968028181281),(2178,3,135967530037761),(2180,3,135967530037281),(2184,3,135967530025761),(2192,3,135967529780001),(2208,3,135967524864801),(2306,3,135955450442241),(2308,3,135955450441761),(2312,3,135955450430241),(2320,3,135955450184481),(2336,3,135955445269281),(2561,4,135697752404496),(2562,5,135697752404481),(2564,5,135697752404001),(2568,5,135697752392481),(2576,5,135697752146721),(2592,5,135697747231521),(3073,4,130543791649296),(3074,5,130543791649281),(3076,5,130543791648801),(3080,5,130543791637281),(3088,5,130543791391521),(3104,5,130543786476321)]⟩,
   ⟨[63,960],[],[(1089,6,201938731020816),(1090,6,201938731020801),(1092,6,201938731020321),(1096,6,201938731008801),(1104,6,201938730763041),(1120,6,201938725847841),(1153,6,201938227704336),(1154,6,201938227704321),(1156,6,201938227703841),(1160,6,201938227692321),(1168,6,201938227446561),(1184,6,201938222531361),(1281,6,201926148108816),(1282,6,201926148108801),(1284,6,201926148108321),(1288,6,201926148096801),(1296,6,201926147851041),(1312,6,201926142935841),(1537,6,201668450071056),(1538,6,201668450071041),(1540,6,201668450070561),(1544,6,201668450059041),(1552,6,201668449813281),(1568,6,201668444898081),(2113,6,135968033354256),(2114,6,135968033354241),(2116,6,135968033353761),(2120,6,135968033342241),(2128,6,135968033096481),(2144,6,135968028181281),(2177,6,135967530037776),(2178,6,135967530037761),(2180,6,135967530037281),(2184,6,135967530025761),(2192,6,135967529780001),(2208,6,135967524864801),(2305,6,135955450442256),(2306,6,135955450442241),(2308,6,135955450441761),(2312,6,135955450430241),(2320,6,135955450184481),(2336,6,135955445269281),(2561,6,135697752404496),(2562,6,135697752404481),(2564,6,135697752404001),(2568,6,135697752392481),(2576,6,135697752146721),(2592,6,135697747231521),(3073,7,130543791649296),(3074,7,130543791649281),(3076,7,130543791648801),(3080,7,130543791637281),(3088,7,130543791391521),(3104,7,130543786476321)]⟩,
   ⟨[63,193,834],[],[(1281,8,135693724754181),(1537,8,135886998282501),(2305,8,201664422420741),(2561,8,201857695949061),(3073,9,186327362642181)]⟩,
   ⟨[63,193,1793],[],[]⟩,
   ⟨[63,193,1794],[],[(2305,9,201660144230661),(2561,9,201788993249541),(3073,9,202819785400581)]⟩,
   ⟨[63,193,1856],[],[(2305,10,201664422420741),(2561,10,201857695949061),(3073,10,203919280251141)]⟩,
   ⟨[63,193,3840],[],[]⟩,
   ⟨[63,833,1312,2592],[],[(194,11,205163982954816),(196,11,205163982955536),(200,11,205163982963216),(208,11,205163983024656),(386,12,151164164448576),(388,12,151164164449296),(392,12,151164164456976),(400,12,151164164518416),(642,12,167914536902976),(644,12,167914536903696),(648,12,167914536911376),(656,12,167914536972816),(1090,13,153353591136576),(1092,13,153353591137296),(1096,13,153353591144976),(1104,13,153353591206416),(1153,14,153354597769476),(1154,15,153354597769536),(1156,15,153354597770256),(1160,15,153354597777936),(1168,15,153354597839376),(1538,16,171147841970496),(1540,16,171147841971216),(1544,16,171147841978896),(1552,16,171147842040336),(2114,13,202960463405376),(2116,13,202960463406096),(2120,13,202960463413776),(2128,13,202960463475216),(2177,14,202961470038276),(2178,15,202961470038336),(2180,15,202961470039056),(2184,15,202961470046736),(2192,15,202961470108176),(2306,16,204004341784896),(2308,16,204004341785616),(2312,16,204004341793296),(2320,16,204004341854736),(3073,17,205163982954756),(3074,18,205163982954816),(3076,18,205163982955536),(3080,18,205163982963216),(3088,18,205163983024656)]⟩,
   ⟨[63,449,1568,2336],[],[(578,19,152520350703936),(580,19,152520350704656),(584,19,152520350712336),(592,19,152520350773776),(642,19,152521105678656),(644,19,152521105679376),(648,19,152521105687056),(656,19,152521105748496),(770,20,151433942081856),(772,20,151433942082576),(776,20,151433942090256),(784,20,151433942151696),(1090,19,153551142854976),(1092,19,153551142855696),(1096,19,153551142863376),(1104,19,153551142924816),(1154,19,153551897829696),(1156,19,153551897830416),(1160,19,153551897838096),(1168,19,153551897899536),(1282,20,153495526383936),(1284,20,153495526384656),(1288,20,153495526392336),(1296,20,153495526453776),(2114,21,202831614386496),(2116,21,202831614387216),(2120,21,202831614394896),(2128,21,202831614456336),(2178,21,202832621019456),(2180,21,202832621020176),(2184,21,202832621027856),(2192,21,202832621089296),(2561,22,186609724236036),(2562,23,186609724236096),(2564,23,186609724236816),(2568,23,186609724244496),(2576,23,186609724305936),(3073,22,188671308538116),(3074,23,188671308538176),(3076,23,188671308538896),(3080,23,188671308546576),(3088,23,188671308608016)]⟩,
   ⟨[63,960,1312,2592],[],[(1089,24,153353591136516),(1090,24,153353591136576),(1092,24,153353591137296),(1096,24,153353591144976),(1104,24,153353591206416),(1153,24,153354597769476),(1154,24,153354597769536),(1156,24,153354597770256),(1160,24,153354597777936),(1168,24,153354597839376),(1537,25,171147841970436),(1538,25,171147841970496),(1540,25,171147841971216),(1544,25,171147841978896),(1552,25,171147842040336),(2113,24,202960463405316),(2114,24,202960463405376),(2116,24,202960463406096),(2120,24,202960463413776),(2128,24,202960463475216),(2177,24,202961470038276),(2178,24,202961470038336),(2180,24,202961470039056),(2184,24,202961470046736),(2192,24,202961470108176),(2305,25,204004341784836),(2306,25,204004341784896),(2308,25,204004341785616),(2312,25,204004341793296),(2320,25,204004341854736),(3073,26,205163982954756),(3074,26,205163982954816),(3076,26,205163982955536),(3080,26,205163982963216),(3088,26,205163983024656)]⟩,
   ⟨[63,208,833,1312,2592],[],[(1552,2,171147842040336),(2320,2,204004341854736),(3088,9,205163983024656)]⟩,
   ⟨[63,416,2241,2592,3088],[],[(336,0,186416199119376),(592,2,186605193474576),(656,5,202961469125136),(784,7,185385658626576)]⟩,
   ⟨[63,416,1665,2592,3088],[],[(208,0,201660145349136),(336,1,201805100495376),(592,2,203029165191696),(784,3,202973548720656)]⟩,
   ⟨[63,416,720,2592,3088],[],[]⟩,
   ⟨[63,416,705,2592,3088],[],[(336,1,186279297036816),(784,4,202973548720656)]⟩,
   ⟨[63,1345,1568,2336,3088],[],[(208,2,205163983024656),(400,5,169855324336656),(592,3,186605193474576),(656,4,186605696791056),(784,6,203037973230096)]⟩,
   ⟨[63,848,1312,2592,3088],[],[]⟩,
   ⟨[63,833,1312,2592,3088],[],[(208,9,205163983024656),(400,7,203935890813456),(656,7,171143815508496)]⟩,
   ⟨[63,416,705,2576,3104],[],[(336,1,186279044395536),(1104,9,188598075077136),(1168,7,203927836766736),(1296,10,204004340871696)]⟩,
   ⟨[63,1217,1312,2592,3088],[],[(336,4,204004090196496),(400,4,204004341854736),(592,7,170116797248016),(656,7,170117048906256),(784,8,167926616568336)]⟩,
   ⟨[63,416,1601,2592,3088],[],[(208,1,202832620106256),(336,1,202836646638096),(656,4,184274335838736),(784,4,184286415434256)]⟩,
   ⟨[63,464,1312,2592,3088],[],[]⟩,
   ⟨[63,449,1312,2592,3088],[],[(592,10,170112519057936),(656,10,170113022374416),(784,8,205163983024656)]⟩,
   ⟨[63,416,1728,2592,3088],[],[(336,11,204004089213456),(784,12,202973548720656)]⟩,
   ⟨[63,1472,1568,2336,3088],[],[(592,12,186605193474576),(656,12,186605696791056),(784,13,203037973230096)]⟩,
   ⟨[63,960,1312,2592,3088],[],[]⟩]

set_option maxRecDepth 100000 in
private def c3lstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c3lT : c3lT.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
  have hc3lTLLLLL : c3lTLLLLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLLLLR : c3lTLLLLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLLLL : c3lTLLLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLLLL
    exact E19B.Tree.all_node_of hc3lTLLLLL (by decide +kernel) hc3lTLLLLR
  have hc3lTLLLRL : c3lTLLLRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLLLRR : c3lTLLLRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLLLR : c3lTLLLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLLLR
    exact E19B.Tree.all_node_of hc3lTLLLRL (by decide +kernel) hc3lTLLLRR
  have hc3lTLLL : c3lTLLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLLL
    exact E19B.Tree.all_node_of hc3lTLLLL (by decide +kernel) hc3lTLLLR
  have hc3lTLLRLL : c3lTLLRLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLLRLR : c3lTLLRLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLLRL : c3lTLLRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLLRL
    exact E19B.Tree.all_node_of hc3lTLLRLL (by decide +kernel) hc3lTLLRLR
  have hc3lTLLRRL : c3lTLLRRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLLRRR : c3lTLLRRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLLRR : c3lTLLRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLLRR
    exact E19B.Tree.all_node_of hc3lTLLRRL (by decide +kernel) hc3lTLLRRR
  have hc3lTLLR : c3lTLLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLLR
    exact E19B.Tree.all_node_of hc3lTLLRL (by decide +kernel) hc3lTLLRR
  have hc3lTLL : c3lTLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLL
    exact E19B.Tree.all_node_of hc3lTLLL (by decide +kernel) hc3lTLLR
  have hc3lTLRLLL : c3lTLRLLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLRLLR : c3lTLRLLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLRLL : c3lTLRLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLRLL
    exact E19B.Tree.all_node_of hc3lTLRLLL (by decide +kernel) hc3lTLRLLR
  have hc3lTLRLRL : c3lTLRLRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLRLRR : c3lTLRLRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLRLR : c3lTLRLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLRLR
    exact E19B.Tree.all_node_of hc3lTLRLRL (by decide +kernel) hc3lTLRLRR
  have hc3lTLRL : c3lTLRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLRL
    exact E19B.Tree.all_node_of hc3lTLRLL (by decide +kernel) hc3lTLRLR
  have hc3lTLRRLL : c3lTLRRLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLRRLR : c3lTLRRLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLRRL : c3lTLRRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLRRL
    exact E19B.Tree.all_node_of hc3lTLRRLL (by decide +kernel) hc3lTLRRLR
  have hc3lTLRRRL : c3lTLRRRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLRRRR : c3lTLRRRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTLRRR : c3lTLRRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLRRR
    exact E19B.Tree.all_node_of hc3lTLRRRL (by decide +kernel) hc3lTLRRRR
  have hc3lTLRR : c3lTLRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLRR
    exact E19B.Tree.all_node_of hc3lTLRRL (by decide +kernel) hc3lTLRRR
  have hc3lTLR : c3lTLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTLR
    exact E19B.Tree.all_node_of hc3lTLRL (by decide +kernel) hc3lTLRR
  have hc3lTL : c3lTL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTL
    exact E19B.Tree.all_node_of hc3lTLL (by decide +kernel) hc3lTLR
  have hc3lTRLLLL : c3lTRLLLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRLLLR : c3lTRLLLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRLLL : c3lTRLLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRLLL
    exact E19B.Tree.all_node_of hc3lTRLLLL (by decide +kernel) hc3lTRLLLR
  have hc3lTRLLRL : c3lTRLLRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRLLRR : c3lTRLLRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRLLR : c3lTRLLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRLLR
    exact E19B.Tree.all_node_of hc3lTRLLRL (by decide +kernel) hc3lTRLLRR
  have hc3lTRLL : c3lTRLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRLL
    exact E19B.Tree.all_node_of hc3lTRLLL (by decide +kernel) hc3lTRLLR
  have hc3lTRLRLL : c3lTRLRLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRLRLR : c3lTRLRLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRLRL : c3lTRLRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRLRL
    exact E19B.Tree.all_node_of hc3lTRLRLL (by decide +kernel) hc3lTRLRLR
  have hc3lTRLRRL : c3lTRLRRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRLRRR : c3lTRLRRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRLRR : c3lTRLRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRLRR
    exact E19B.Tree.all_node_of hc3lTRLRRL (by decide +kernel) hc3lTRLRRR
  have hc3lTRLR : c3lTRLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRLR
    exact E19B.Tree.all_node_of hc3lTRLRL (by decide +kernel) hc3lTRLRR
  have hc3lTRL : c3lTRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRL
    exact E19B.Tree.all_node_of hc3lTRLL (by decide +kernel) hc3lTRLR
  have hc3lTRRLLL : c3lTRRLLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRRLLR : c3lTRRLLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRRLL : c3lTRRLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRRLL
    exact E19B.Tree.all_node_of hc3lTRRLLL (by decide +kernel) hc3lTRRLLR
  have hc3lTRRLRL : c3lTRRLRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRRLRR : c3lTRRLRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRRLR : c3lTRRLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRRLR
    exact E19B.Tree.all_node_of hc3lTRRLRL (by decide +kernel) hc3lTRRLRR
  have hc3lTRRL : c3lTRRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRRL
    exact E19B.Tree.all_node_of hc3lTRRLL (by decide +kernel) hc3lTRRLR
  have hc3lTRRRLL : c3lTRRRLL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRRRLR : c3lTRRRLR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRRRL : c3lTRRRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRRRL
    exact E19B.Tree.all_node_of hc3lTRRRLL (by decide +kernel) hc3lTRRRLR
  have hc3lTRRRRL : c3lTRRRRL.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRRRRR : c3lTRRRRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by decide +kernel
  have hc3lTRRRR : c3lTRRRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRRRR
    exact E19B.Tree.all_node_of hc3lTRRRRL (by decide +kernel) hc3lTRRRRR
  have hc3lTRRR : c3lTRRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRRR
    exact E19B.Tree.all_node_of hc3lTRRRL (by decide +kernel) hc3lTRRRR
  have hc3lTRR : c3lTRR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTRR
    exact E19B.Tree.all_node_of hc3lTRRL (by decide +kernel) hc3lTRRR
  have hc3lTR : c3lTR.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lTR
    exact E19B.Tree.all_node_of hc3lTRL (by decide +kernel) hc3lTRR
  have hc3lT : c3lT.all (E19C.rowD 12 6 4 2 0 4 1 c3lT) = true := by
    unfold c3lT
    exact E19B.Tree.all_node_of hc3lTL (by decide +kernel) hc3lTR
  exact hc3lT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c3lpre : c3lpre.all (E19C.phQ 12 6 4 5 [4,20,21,20,21] c3lpre c3lT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c3lstart : E19C.startPh 12 6 c3lpre c3lstart = true := by
  decide +kernel

private theorem inter_single {n : ℕ} {L : Finset (Finset (Fin n))} {b l : Finset (Fin n)}
    {x : Fin n} (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hl : l ∈ L) (hb : b ∈ L)
    (ne : l ≠ b) (xl : x ∈ l) (xb : x ∈ b) : l ∩ b = {x} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl, xb⟩))
    (by rw [Finset.card_singleton]; exact hlin l hl b hb ne)).symm

private theorem ne_of_point {n : ℕ} {b l l' : Finset (Fin n)} {y y' : Fin n}
    (h : l ∩ b = {y}) (h' : l' ∩ b = {y'}) (hy : y ≠ y') : l ≠ l' := by
  rintro rfl
  exact hy (Finset.singleton_injective (h.symm.trans h'))

private theorem not_on {n : ℕ} {b l : Finset (Fin n)} {y y' : Fin n}
    (h : l ∩ b = {y}) (hy : y' ≠ y) (hb : y' ∈ b) : y' ∉ l := by
  intro hl
  have : y' ∈ l ∩ b := Finset.mem_inter.mpr ⟨hl, hb⟩
  rw [h, Finset.mem_singleton] at this
  exact hy this

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs hB hf ht hu
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 0 4 1 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
        ⟨(hT x hx).1, let ⟨S, h2, hS⟩ := (hT x hx).2
          le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩)
        (hu))
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x1, m1, x2, m2, n12⟩ := Finset.one_lt_card.mp (by omega : 1 < (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card)
  obtain ⟨bx1, s1⟩ := Finset.mem_filter.mp m1
  obtain ⟨bx2, s2⟩ := Finset.mem_filter.mp m2
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨l3, hl3, l4, hl4, ne_l3_l4⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x2 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  obtain ⟨hLl4, xl4, cl4⟩ := Finset.mem_filter.mp hl4
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx2
  have ql3 : q ≠ l3 := fun h => by subst h; omega
  have bl4 : b ≠ l4 := fun h => by subst h; omega
  have il4 := inter_single hlin hLl4 hb (Ne.symm bl4) xl4 bx2
  have ql4 : q ≠ l4 := fun h => by subst h; omega
  have e_l1_l3 := ne_of_point il1 il3 n12
  have e_l1_l4 := ne_of_point il1 il4 n12
  have e_l2_l3 := ne_of_point il2 il3 n12
  have e_l2_l4 := ne_of_point il2 il4 n12
  have wsnd : [b, q, l1, l2, l3, l4].Nodup := by
    simp [List.nodup_cons, e_l1_l3, e_l1_l4, e_l2_l3, e_l2_l4, ne_l1_l2, ne_l3_l4, bl1, bl2, bl3, bl4, qb, ql1, ql2, ql3, ql4, Ne.symm e_l1_l3, Ne.symm e_l1_l4, Ne.symm e_l2_l3, Ne.symm e_l2_l4, Ne.symm ne_l1_l2, Ne.symm ne_l3_l4, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm bl4, Ne.symm qb, Ne.symm ql1, Ne.symm ql2, Ne.symm ql3, Ne.symm ql4]
  refine E19C.solvePh (by norm_num) (by norm_num) chk_c3lpre chk_c3lstart chk_c3lT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, l3, l4] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show E19C.wantS 6 4 [b].toFinset q
      exact E19C.wantS_four cq
    | 1, _ =>
      show E19C.wantS 6 (20 + 0) [b, q].toFinset l1
      refine E19C.wantS_star (Ws := [b, q]) (List.Nodup.sublist (List.take_sublist 2 [b, q, l1, l2, l3, l4]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl1 cl1 ?_
      simp [hcard, cq]
    | 2, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1].toFinset l2
      refine E19C.wantS_star (Ws := [b, q, l1]) (List.Nodup.sublist (List.take_sublist 3 [b, q, l1, l2, l3, l4]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl2 cl2 ?_
      simp [hcard, cq, cl1, xl1]
    | 3, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2].toFinset l3
      refine E19C.wantS_star (Ws := [b, q, l1, l2]) (List.Nodup.sublist (List.take_sublist 4 [b, q, l1, l2, l3, l4]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl3 cl3 ?_
      simp [hcard, cq, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2]
    | 4, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1, l2, l3].toFinset l4
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3]) (List.Nodup.sublist (List.take_sublist 5 [b, q, l1, l2, l3, l4]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl4 cl4 ?_
      simp [hcard, cq, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2, cl3, xl3]
