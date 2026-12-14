import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1

/-!
Step H1 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1: a complete linear space on 12 points with one 6-point line `b` and all other lines of at most 3 points, s = 2, exactly one 3-point line missing `b`, t ≤ 1, has a proper colouring of its intersecting lines with 12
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
Here: bounds s ≤ 2, f ≤ 1, t ≤ 1; witness lines: two 3-point lines through one point of `b`, one missing `b`. Each catalog row is checked by the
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

def spred {n : ℕ} (code : ℕ) (Ws : List (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  match Ws with
  | [] => False
  | K :: rest =>
    if code = 4 then B.card = 4
    else B.card = 3 ∧
      (if code = 0 then (B ∩ K).card = 1
       else if code = 2 then Disjoint B K
       else if code = 3 then (B ∩ K).card = 1 ∧ ∀ W ∈ rest, W.card = 3 → Disjoint (B ∩ K) W
       else match (K :: rest)[code - 10]? with
         | some W => B ∩ K = W ∩ K
         | none => False)

theorem pred_of_spred {n : ℕ} (e : Fin n ≃ Fin n) (code : ℕ) (Ws : List (Finset (Fin n)))
    (B : Finset (Fin n)) (h : spred code Ws B) :
    pred code (Ws.map fun A => E19Mask.encode (A.map e.toEmbedding))
      (E19Mask.encode (B.map e.toEmbedding)) = true := by
  have c3 : ∀ k : ℕ, 1 ≤ k → (isIn k k (E19Mask.encode (B.map e.toEmbedding)) = true ↔ B.card = k) :=
    fun k hk => by rw [isIn_iff hk, E19Mask.count_encode, Finset.card_map]; omega
  have one (K : Finset (Fin n)) : isIn 1 1 (E19Mask.encode (B.map e.toEmbedding) &&&
      E19Mask.encode (K.map e.toEmbedding)) = true ↔ (B ∩ K).card = 1 := by
    rw [← E19Mask.encode_inter, isIn_iff (le_refl 1), E19Mask.count_encode,
      ← Finset.map_inter, Finset.card_map]
    omega
  match Ws, h with
  | [], h => exact h.elim
  | K :: rest, h =>
    simp only [List.map_cons, pred]
    simp only [spred] at h
    by_cases h4 : code = 4
    · rw [if_pos h4] at h ⊢
      exact (c3 4 (by norm_num)).mpr h
    rw [if_neg h4] at h ⊢
    obtain ⟨hc, h⟩ := h
    rw [Bool.and_eq_true]
    refine ⟨(c3 3 (by norm_num)).mpr hc, ?_⟩
    by_cases h0 : code = 0
    · rw [if_pos h0] at h ⊢
      exact (one K).mpr h
    rw [if_neg h0] at h ⊢
    by_cases h2 : code = 2
    · rw [if_pos h2] at h ⊢
      rw [disj_enc, Finset.disjoint_map]
      exact h
    rw [if_neg h2] at h ⊢
    by_cases h3 : code = 3
    · rw [if_pos h3] at h ⊢
      rw [Bool.and_eq_true, one K, List.all_eq_true]
      refine ⟨h.1, ?_⟩
      intro w hw
      obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hw
      rw [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hW3 : W.card = 3
      · right
        rw [← E19Mask.encode_inter, disj_enc, ← Finset.map_inter, Finset.disjoint_map]
        exact h.2 W hW hW3
      · left
        rw [Bool.eq_false_iff]
        intro hi
        rw [isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map] at hi
        omega
    rw [if_neg h3] at h ⊢
    rw [show (E19Mask.encode (K.map e.toEmbedding) ::
        List.map (fun A => E19Mask.encode (A.map e.toEmbedding)) rest) =
        (K :: rest).map (fun A => E19Mask.encode (A.map e.toEmbedding)) from rfl,
      List.getElem?_map]
    revert h
    cases (K :: rest)[code - 10]? with
    | none => intro h; exact h.elim
    | some W =>
      intro h
      simp only [Option.map_some]
      rw [beq_iff_eq, ← E19Mask.encode_inter, ← E19Mask.encode_inter, ← Finset.map_inter,
        ← Finset.map_inter, h]

def precands (n M code : ℕ) (bl : List ℕ) : List ℕ :=
  (gen bl n 0).filter (fun c => isIn 3 M c && pred code bl c)

def preEntry (n : ℕ) (pre : List Row) (bl : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match pre[t.2.1]? with
  | none => false
  | some dst => permFull n t.2.2 &&
      (bl ++ [t.1]).map (E19Mask.permuteFast n (pos t.2.2)) == dst.blocks

def preQ (n M P : ℕ) (codes : List ℕ) (pre : List Row) (T : Tree) (row : Row) : Bool :=
  (row.blocks.all (· < (1 <<< n)) &&
    row.extensions.map Prod.fst ==
      precands n M (codes.getD (row.blocks.length - 1) 0) row.blocks) &&
    row.extensions.all (fun t => if row.blocks.length < P then preEntry n pre row.blocks t
      else entryQ n T row.blocks t)

def startP (n K : ℕ) (pre : List Row) (ext : List (ℕ × ℕ × ℕ)) : Bool :=
  ext.map Prod.fst == (gen [] n 0).filter (isIn K K) && ext.all (preEntry n pre [])

theorem preEntry_sound {n : ℕ} {pre : List Row} {bl : List ℕ} {c j w : ℕ}
    (h : preEntry n pre bl (c,j,w) = true) :
    ∃ dst ∈ pre, ∃ e : Fin n ≃ Fin n,
      dst.blocks = (bl ++ [c]).map (E19Mask.permuteFast n (pos w)) ∧
      ∀ i : Fin n, pos w i.val = (e i).val := by
  unfold preEntry at h
  split at h
  · contradiction
  · rename_i dst hd
    obtain ⟨pw, heq⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e, hpos⟩ := witness_full pw
    exact ⟨dst, List.mem_of_getElem? hd, e, (beq_iff_eq.mp heq).symm, hpos⟩

theorem perm_enc {n w : ℕ} {e : Fin n ≃ Fin n} (hpos : ∀ i : Fin n, pos w i.val = (e i).val)
    (A : Finset (Fin n)) :
    E19Mask.permuteFast n (pos w) (E19Mask.encode A) = E19Mask.encode (A.map e.toEmbedding) := by
  rw [E19Mask.permuteFast_eq, E19Mask.encode_map A e (pos w) hpos]

theorem pre_start {n K : ℕ} {pre : List Row} {ext : List (ℕ × ℕ × ℕ)} (hK : 1 ≤ K)
    (h : startP n K pre ext = true) (B : Finset (Fin n)) (hB : B.card = K) :
    ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = [B].map fun A => E19Mask.encode (A.map e.toEmbedding) := by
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
  obtain ⟨dst, hdst, e, hd, hpos⟩ := preEntry_sound check
  refine ⟨dst, hdst, e, ?_⟩
  rw [hd]
  simp [perm_enc hpos]

theorem pre_step {n M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    (hall : pre.all (preQ n M P codes pre T) = true) (row : Row) (hrow : row ∈ pre)
    (Ws : List (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hbl : row.blocks = Ws.map fun A => E19Mask.encode (A.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ Ws, (B ∩ U).card ≤ 1)
    (hp : spred (codes.getD (Ws.length - 1) 0) Ws B) :
    (Ws.length < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      row'.blocks = (Ws ++ [B]).map fun A => E19Mask.encode (A.map e'.toEmbedding)) ∧
    (P ≤ Ws.length → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      state n d.val = (Ws ++ [B]).toFinset.image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  simp only [preQ, Bool.and_eq_true] at q
  obtain ⟨⟨hb,keys⟩,valid⟩ := q
  have hlen : row.blocks.length = Ws.length := by rw [hbl, List.length_map]
  have bound (u) (hu : u ∈ row.blocks) : u < 2^n := by
    have := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at this
  have lin' : ∀ U ∈ row.blocks.toFinset.image (E19Mask.decode n),
      (B.map e.toEmbedding ∩ U).card ≤ 1 := by
    intro U hU
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
    rw [List.mem_toFinset, hbl, List.mem_map] at hu
    obtain ⟨A, hA, rfl⟩ := hu
    rw [E19Mask.decode_encode, ← Finset.map_inter, Finset.card_map]
    exact linear A hA
  have fitsB := fits_of_linear bound (B.map e.toEmbedding) lin'
  have cand : E19Mask.encode (B.map e.toEmbedding) ∈
      precands n M (codes.getD (row.blocks.length - 1) 0) row.blocks := by
    apply List.mem_filter.mpr
    refine ⟨mem_gen_zero (E19Mask.encode_lt _) fitsB, ?_⟩
    rw [Bool.and_eq_true, isIn_iff (by norm_num), E19Mask.count_encode, Finset.card_map, hlen]
    refine ⟨⟨s3, sM⟩, ?_⟩
    rw [hbl]
    exact pred_of_spred e _ Ws B hp
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨c,j,w⟩,he,eq⟩ := List.mem_map.mp cand
  change c = E19Mask.encode (B.map e.toEmbedding) at eq
  subst c
  have check := List.all_eq_true.mp valid _ he
  constructor
  · intro hP
    rw [if_pos (hlen ▸ hP)] at check
    obtain ⟨dst, hdst, e2, hd, hpos⟩ := preEntry_sound check
    refine ⟨dst, hdst, e.trans e2, ?_⟩
    rw [hd, hbl]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
      perm_enc hpos, Finset.map_map]
    rfl
  · intro hP
    rw [if_neg (by omega)] at check
    have bound' : ∀ u ∈ E19Mask.encode (B.map e.toEmbedding) :: row.blocks, u < 2^n :=
      fun u hu => (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt _) (bound u)
    obtain ⟨d, e2, hd⟩ := entry_sound bound' check
    have hset : (E19Mask.encode (B.map e.toEmbedding) :: row.blocks).toFinset.image
        (E19Mask.decode n) = (Ws ++ [B]).toFinset.image (Finset.map e.toEmbedding) := by
      rw [hbl]
      ext X
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_cons, List.mem_map,
        List.mem_append, List.mem_nil_iff, or_false]
      constructor
      · rintro ⟨a, (rfl | ⟨A, hA, rfl⟩), rfl⟩
        · exact ⟨B, Or.inr rfl, (E19Mask.decode_encode _).symm⟩
        · exact ⟨A, Or.inl hA, (E19Mask.decode_encode _).symm⟩
      · rintro ⟨A, (hA | rfl), rfl⟩
        · exact ⟨_, Or.inr ⟨A, hA, rfl⟩, E19Mask.decode_encode _⟩
        · exact ⟨_, Or.inl rfl, E19Mask.decode_encode _⟩
    refine ⟨d, e.trans e2, ?_⟩
    rw [hd, hset, Finset.image_image]
    simp only [Function.comp_def, Finset.map_map]
    rfl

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

/-- Following the witness chain from the start line `b`. -/
theorem pre_chain {n K M P : ℕ} {codes : List ℕ} {pre : List Row} {T : Tree}
    {ext : List (ℕ × ℕ × ℕ)}
    (hK : 1 ≤ K) (hall : pre.all (preQ n M P codes pre T) = true)
    (hstart : startP n K pre ext = true)
    (b : Finset (Fin n)) (hb : b.card = K) (ws : List (Finset (Fin n)))
    (hlen : ws.length = P) (hP : 1 ≤ P)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1)
    (hp : ∀ k (hk : k < ws.length), spred (codes.getD k 0) (b :: ws.take k) ws[k]) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      state n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = (b :: ws.take k).map fun A => E19Mask.encode (A.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using pre_start hK hstart b hb
    | succ k ih =>
      intro hk
      obtain ⟨row, hrow, e, hbl⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have l1 : (b :: ws.take k).length - 1 = k := by simp; omega
      have := (pre_step hall row hrow (b :: ws.take k) e hbl ws[k]
        (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (linear k hk')
        (by rw [l1]; exact hp k hk')).1 (by simp; omega)
      obtain ⟨row', hrow', e', hb'⟩ := this
      refine ⟨row', hrow', e', ?_⟩
      rw [hb', List.cons_append, take_succ_eq ws k hk']
  obtain ⟨row, hrow, e, hbl⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have l1 : (b :: ws.take (P-1)).length - 1 = P - 1 := by simp; omega
  have := (pre_step hall row hrow (b :: ws.take (P-1)) e hbl ws[P-1]
    (size _ (List.getElem_mem hk')).1 (size _ (List.getElem_mem hk')).2 (linear _ hk')
    (by rw [l1]; exact hp _ hk')).2 (by simp; omega)
  obtain ⟨d, e', hd⟩ := this
  refine ⟨d, e', ?_⟩
  rw [hd, List.cons_append, take_succ_eq ws _ hk', show P - 1 + 1 = ws.length by omega,
    List.take_length]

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

/-- A leaf with a witness chain `ws` after the start line `b`. -/
theorem solveW {n K M P s f t r : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {codes : List ℕ} {pre : List Row}
    {T : Tree} {ext : List (ℕ × ℕ × ℕ)}
    (hpre : pre.all (preQ n M P codes pre T) = true) (hstart : startP n K pre ext = true)
    (hall : T.all (rowD n K M s f t r T) = true)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (b : Finset (Fin n)) (hbH : b ∈ H) (hb : b.card = K) (hb3 : 3 ≤ K)
    (rest : ∀ A ∈ H, A ≠ b → 3 ≤ A.card → A.card ≤ M)
    (hD : Dset K s f t r (H.filter fun A => 3 ≤ A.card))
    (ws : List (Finset (Fin n))) (hlen : ws.length = P) (hP : 1 ≤ P)
    (wsH : ∀ B ∈ ws, B ∈ H) (wsnd : (b :: ws).Nodup) (ws3 : ∀ B ∈ ws, 3 ≤ B.card)
    (hp : ∀ k (hk : k < ws.length), spred (codes.getD k 0) (b :: ws.take k) ws[k]) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have base := pre_chain hK hpre hstart b hb ws hlen hP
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

end E19C

private abbrev a3aN := E19B.Tree.node

private abbrev a3aZ := E19B.Tree.leaf

private abbrev a3aU := E19B.unpack 12 10

set_option maxRecDepth 100000 in
private def a3aTLLLLL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x2ce0c8e6e0ca870c864ecf09246a648422a1805409241120c02a0851038007e009) a3aZ)
 (a3aU 0xaece0ca8e0930c64ac30c50a90a2ec68242461530eca86402f9d0154c3b1a10a83e4905530ce68a240e72214d43b1a10a82f460534f0c6842a0f214154c339a2890358485803211141088c08a2038007e0c8) a3aZ)
 (a3aU 0x108eac0eca866cb4512e2eac8a82f08c644622401370eca86402a06014dc3b2a1908281803730eca8640277d015cc3b2a19081df403530eca4860267b0154c3b29218819ec0352cf0a462809c22154b3c291882270883530eca842606198154c3b2a108198660352f0ca824607414154bc32a09019d0503530cea824606c92154c33aa09019b24832091110c0a2094038007e1c7) (a3aN a3aZ
 (a3aU 0x108eca0eca86d0ea4a8ec8a4ea686244226012111210c0a0888460254038007e009) a3aZ))
 (a3aU 0xe810ca410ca86cf270a506e88e4c46c9026422a152d0e6a80246ee0254b439aa0811bb80552d0e6a80246e50254b439aa0811b940552cf0864a2059c2254b3c2190a8167085350eca462805c2824d43b291a08170a05530eca846206da4254c3b2a10981b6905530eca642806c18254c3b2992081b0605350eca468204f9224d43b2918a013e485241102c028a051038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x6ce40cacaf2708424f0f06c52ad028a226481530eca864210750154bc312289839d085730ec648a20f8a2154c3b1a290841060552f0ca468210394154bc31928a03b2485803209110c08a4092038007e0c8) a3aZ)
 (a3aU 0xd0ae2a1286ee0ca90ac904c2eec48a64842261530eca86420dfe0254c33aa118837b089530eca64802c8a4254bb429a1082ac889350eca84602de1824d43b2a1188374509405221140c02a4049038007e0c8) (a3aN a3aZ
 (a3aU 0xea2a1068e0ca8cb08f024d084cac64842261809405221140c02a4049038007e009) a3aZ)))
 (a3aU 0xa0d04926ee8d02872b0ece50a8eca46d0a48246201730eca8042646e045cc3b2a100991b809730eca8420646e015cc3b2a010987b411730eca840261ed025cc3b2a108187b405350ce42a86026c844d43390a29809b209350ce4286a026c814d343892a1809b11134d0e248a6026c424d3438921a809b105350eca82640462244d43b2a1890118889350eca864204622154c3b2a19080b8611530eca846202e18254c3b2a10980b860552f0c8a64202e14454bc32291880b850952f0c8a42602e14154c3b2a099007c491530eca862401f12254c3b2a190807c485082c02a4092038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xe070ca80ca8ec6b04e2c8c70f28304422648a1530eca8640302e015cc3b291a00c05405530eca82460ba42154c3b2a190837288552f0ca84620fe94154c3b2a099030a485221140c02a1090864038007e0c8) a3aZ)
 (a3aU 0x100eca860ca44cb0e270ecb0a2e4cb02486268152d0ea64802b660154b43a99200ad740552cf08462a0b54214d43b2a19082bca05530eca86420ae18154c3b2899202d2505241102c029108a048838007e0c8) (a3aN a3aZ
 (a3aU 0xe0ca90cb286a8ce4ca8eac5086e6424226012211110c0a0890460254038007e009) a3aZ))
 (a3aU 0x806c30eb30a6ed2ea8c850ca4a8e6c28e442260136cf00468a263e104db3c101a2898f82156ed00468a28b51055bb4101a28a2d42134ed08246a05e4904d3b40a11a817922134d0e8264a0714504d3438a19281c5121530ec8a64207ca5054c3b2a19081f292134f0c846a20892304d3c3121a882248a152f0c6a84208a99054bc329a10822a621084c02a0451048838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xec70a88ac450ace6a70eca8a504262e8201241102c02a1088462048838007e009) a3aZ)
 (a3aU 0xe04cad0b2866930ae4ca90c4eae64c6824220136d0ea42860eee00dcc3b2a0918349403530eca42860b6b00dcc33a9018a314883530eca40862c6940d4c33a909a0302483209141084a4092061038007e0c8) (a3aN a3aZ
 (a3aU 0x10e0c6a8ac0b084ce2a8ae64308e4228466c1241120c02a109088c060438007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLLLLR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x8d0acf0e0ca68e42d0c8b302ec464a228461803405211140c08a4092038007e009) a3aZ)
 (a3aU 0xc084a730eeb24eca84ca7068d0ae6a2628240156cf0468a02d46015d3b4192a00b51405350ce4628a0c148154b439920a830510552f0ca84260dba414d43b22891836e605082c02a108c05084a038007e0c8) a3aZ)
 (a3aU 0xca60b0e8c0ed12a48eca6c8a3123086e4286241530eca84260a0c2154c3b2a1081a83083530eca864029f30154c3b2a190827cc0372f0ca602849b2415cbc329809226c903530eca802647822154c3b2a00919e0883350eca602849e9814d43b29809227a60334f0ca60284939414d3c329809224e503350cea60284899214d433a98092226483811409221140a4038007e1c7) (a3aN a3aZ
 (a3aU 0x8ac30eeca86f0c8e28a4d04ec846462a201241120c02a0889060454038007e009) a3aZ))
 (a3aU 0xe0a8ce0ca80ca90633064acb0e6472ce26244281530eca8604280d0254c3b2a1900a0340552d0e8a46207fc4254b43a290981ff105530ce8a46207e28254c33a290981f8a0552ed0a684207f22254bb429a0901fc885530eca648206e98254c3b2990a01ba60534f0c864a20531424d3c32190a814c50534ed0864a20731224d3b42190a81cc4858032110a0c1094038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe0ca60ca804aed02ca2aed08cae248642861403241104c049108a060838007e009) a3aZ)
 (a3aU 0xe0c4a0ca88ed1246ace3090c45026e628246a152f0ca86420ea60154bc32a19083a7405530cea68420e4a2154c3b2a19082aa60552f0ca68420b214154c3b29a10830e4852111210c0c02a0894038007e0c8) (a3aN a3aZ
 (a3aU 0xeca0ca900ca46eac2f0ea430ae6862424681421211109084c02a4092038007e009) a3aZ)))
 (a3aU 0xa8f306850ecb270cae8c8a5250c2ef2a26c422601730ec8a20644be025cc3b22898112f805730ec8a26404be00d4c3b2182908e7109530ec8604a239c4154c3b21810a8e7103530ce860a4239c2254c33a181288e7085530ce86042a39c20dcc3b1a82108da909730ec6a048236a415cc3b1a810a0da903730ce6a084236a225cc339a81208da885730ce6a042836a20cdc3b2a118812c609370eca842604b1814dc3b2a108192c603530eca846203a94254c3b2a10980ea505530eca842063a940d4c33aa11880ea489530cea842603a92154c33aa10818ea483441220c10a4038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xc730e04a90ee0ca6ad2d062a32ecb082426481530ec64a8210660154c33aa10982b3085530ec26a480fca4154c3b09a92034c885350ec42a681001414d43b10a9a0350485421209110c02a2064038007e0c8) a3aZ)
 (a3aU 0x906d2ea0ae50cca8e6ca8a86e8f0c424624201370cea64280a5600dcc3b29a10832f403530eca62804c0420cd43b1a0a9032cc03730eca48206be220cdbc329009a33e503209120a409106044c038007e0c8) (a3aN a3aZ
 (a3aU 0x10ac0d26ee0ca870ca64acef064a8462422818052111410a0c02a4050838007e009) a3aZ))
 (a3aU 0xe0a8c30e0ca80d0a86e6ca704ac252f066442281530ec8a620498d0254c3b22980926340534f0c4a86208d4424d3c312a098235105530cea846205b42254c33aa109816d08572f0c84a602982425cbc3212818a60905750ec86a420852225d43b21a890214885370eca846209a1824dc3b2a1098268605370eca84620531224dc3b2a109814c485811240c02a2051038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xaec0e6ca68cb0ea8ecca850e4c6842642201803405221140a4088851038007e009) a3aZ)
 (a3aU 0x6cea50caca8f5250a4e64e2ca306e28286401730eca86420f56015cbc3292180ba7405530eca82460e4c2154c3b2a118838460552f0ca86420ef94154c3b2a19082c6485221140c02a089108c038007e0c8) (a3aN a3aZ
 (a3aU 0xce0ca8c0906eb0e28250cad04ae64a822461809405221141090c02a4038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLLLL : E19B.Tree :=
  a3aN a3aTLLLLL (a3aU 0xae682d130ea86c692d0f0a528e84ad062ca44220134d0e8420a6316084d343a090298c581134d0e8204a6316024d33c2019288c342134cf08604a230d044d33c2190288c3409530ce6842a023c8854c339920a808f211530ce6428a023c824d3439a10a806f12134d0e6482a01bc444d343990a2806f10952f0c8a64203024854bc321a9080c091152f0c864a20302424d3c3192a080be8a134f0c6a48202fa244d3c31aa1080be889350ec8a64202f1884d43b21a9080bc611350ec864a202f18254c3b192a080ba4a1530ec6a48202e92454c3b1aa1080ba489084c02a4050438007e306) a3aTLLLLR

set_option maxRecDepth 100000 in
private def a3aTLLLRL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x102ae88eae0ca86ec890c512c46ec464622a1803211120c20a0894060438007e009) a3aZ)
 (a3aU 0xd0ea4872ace890eac86ac70870e4c26422401750ec8642a0f16025d43b211828b37409530ce4628a0aec8254b43989228295109350ec86a420f4a2254bc322990833c489084c02a4092061050438007e0c8) a3aZ)
 (a3aU 0x8e604b30ce0d0a60a8c24cb3102ce6cea224648136cf00468a28e6104db3c101a28a3982136d0e4068a2a15104db43811a28a8542134ed08264a0514904d3b40a192814522134d0e8264a08fc504d3438a192823f121530ec8a64207629054c3b2a19081d8a2152f0ca4682099a3054bc3129a082668a1530ec8a64208a99054c3b2a190822a621084c0290451048838007e1c7) (a3aN a3aZ
 (a3aU 0x10c8a86cae0ca8690c6c46904ec42642e2a12211110c0c02a0894048438007e009) a3aZ))
 (a3aU 0x10e064cac872eb00ca86ea8c4e312b0c2e2824461350eca862407ae024d43b2a19081eb805350eca862407a5024d43b2a19081e940534ed0a648205f4224d3b42990a017d085530eca864207124254c3b2a18901c4905530eca8462050a2254c3b2a1098142885350eca84620789824d43b2a10981e260534f0ca84620621424d3c32a1098188505221140c02a104c038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10e0ca860a6c0ca8c26e8e6d0e284228446a1241120c02a1088850449038007e009) a3aZ)
 (a3aU 0x10e2aa90c4ee0ca90ac8c6f04e6cb264826421530eca86420e060254c33aa118837108952f0ca48620cd2425cbb4299200aa6889370cea64802e39824dbc3291a00b8c509405221110c02a404c038007e0c8) (a3aN a3aZ
 (a3aU 0xcaee0ca8804d0ace3026cf06e486284426a1803405221140a1088864038007e009) a3aZ)))
 (a3aU 0xd0ae69208f2704ae0ca8682cb0f04c32cb0842246134ed08042a63c6084d3b42100a98f181134ed08420a63c6024d3b42010a992342134ed08402a648d044d3b421082992340952f0c8a64202744854bc321a90809d11152f0c864a20274424d3b428a1900d2a2134ed0a8264034a844d3b42a18900d2a0934ed0a2864021a484d3b42a099008691134ed0a8624021a4254bb42a10981148a152ed0a482604522454bb4290a1811488952ed0a286403f18854bb42a09900fc61152ed0a862403f18254bb428a19009a52152ed0a826402694454bb42a189009a5092030c0c0248438007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xeca0c70a8ee906cac48a6e312b02c442682401530eca84620fac224d3c329a00940cc0952f0ca4860300a4254bc329a100aa8889370eca64820ff1824d3c329a1082de489805403241110a2054038007e0c8) a3aZ)
 (a3aU 0xb0e8c0c90e4e0ca86eac70c2b042ae24626481350ec648a02bd60154c3b192a00af5405530eca84260b024154c33a290982d4885350eca82460b01414d433a289182d4485221141082c02a1060838007e0c8) (a3aN a3aZ
 (a3aU 0xe0ca40ca8c4b0ee2c4270f08ce62686428a1403211120c20a088c060438007e009) a3aZ))
 (a3aU 0x1008ec2acf2a870b28e64ca8a46ec690c2644220136d0e6a82048ce014db439aa090233803730eca8640278d015cc3b2a19081e3403530eca8264061c4154c3b2a0981187103530cea6840278b0154c33a9a1081e2c03730cea2864061a215cc33a8a181186883730eca64280769415cc3b2990821da503530cea462807692154c33a918821da4832110c0a2094060838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10e06ca80ca80ca4e8c68e2cec242424668a1221140c02a108885044c038007e009) a3aZ)
 (a3aU 0x108eca0eca86e6b2d048ae906d0ca486424220136d0e248a60f4600dcc3b1a2890345403530eca42860ba300dcc33a8a181338883350eca20864c6940d4c33a891a02fc483209141084a1092064038007e0c8) (a3aN a3aZ
 (a3aU 0xc08712e4aeaae8ca2ec42d0eca8224866401084c02a109408a06084c038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLLLRR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xace2a06cee0c8b0c8a4902cee904c86442261530eca60284dfc8154b3c2980a13dd08572f0ca62084dfa415cbb42988213dc885570cea64280e01814db43a98920380505803409140c10a404a038007e0c8) a3aZ)
 (a3aU 0xac4f00b0c90e0ca686aed12c86326830e6284241530eca6840296c4454c3b299200a5b109530cea6840296c2454c33a99200a5b089730ec86a4029ba445cc3b219280a6e909730ce86a4029ba245cc33a19280a6e889530ec6a8042a298454c3b1a8210a8a609530eca864209414454c3b2a1188250509530cea864209412454c33aa1188250489803405220c20a4038007e1c7) (a3aN a3aZ
 (a3aU 0x10e06ca86eac08c4e306e8a4902e422846ac1241120c02a089106044c038007e009) a3aZ))
 (a3aU 0x810d2e46b0caea50ec86ca90846eea68c2642201730ce6824a0866045cc339a10a8219809730ce8604a2725045cc33a190289c9409530ce6482a05948454c33990a2816520952d0e6482a04f44454b43990a2813d10934f0c864a20842244d3c321a90821088934f0c68a420839444d3c31a128820e50952f0c864a207612454bc321a9081d8489084c02a0494062038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x100ec2caee0ca86ac4f0ac642f0a8464622818051110c0c02a0894062038007e009) a3aZ)
 (a3aU 0xa08730ec2ed0e4ca82a6ecac850ae64642820174ed028640aec6015cbb40a99022b3405350ce6428a0da4814d3439920a8369105530eca86420db98154bc32a118836e505082c02a109088c04a038007e0c8) (a3aN a3aZ
 (a3aU 0xc0a6ecae0c904906e26904e9026862a424c18054092111410a0c02a0838007e009) a3aZ)))
 (a3aU 0xce72a90a0e83100ca86ec4b2ce26b04ce2446281530eca862406060254c3b2a1908181805530eca862405fd0254c3b2a190817f405530cea846205f42254c33aa109817d08552f0ca846205524254bc32a1098154905530eca846204d22254c3b2a1098134885350eca864205e9824d43b2a189017a60534f0ca846205e1424d3c32a1098178505221140c02a4049038007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xac0aec60c904eac8eaae308312c4e86242461530ce864a20ebc225cc3b229180c1c909730ce684a02e8a2254c3b2a1188418609530ec8a4620ff94254c3b2a1188362489805411221140c02a1038007e0c8) a3aZ)
 (a3aU 0xc0a8f06ea90870eaca86ceca4904ce42462201530eca86042d9e0254c3b2a1810a9f40952cf0864a20c5c2254c3b290a18364a09530eca86420c114254c3b2a19082b8489241102c029108a060438007e0c8) (a3aN a3aZ
 (a3aU 0xa0c84730eececa8ea68ac650ca6264282401082c02a109088c06044a038007e009) a3aZ))
 (a3aU 0xe0650ca8ecb100c86ae2c4ec65112842c28462a1530eca862409450254c3b2a1908251405530eca4862090c4254c3b292098243105350ec84a6206e4224d43b2128981b9085750ec6a8402982425d43b1aa010a60905750ec68a42086a225d43b1a289021a885370eca86420979824dc3b2a189025e605370cea846204e1224dc33aa1098138485803220c20a4051038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x106c04f0ae08ca6acf06c2b0c2e6824a264818052111210c0c02a4060838007e009) a3aZ)
 (a3aU 0x10cae0ca69008ce6ac2e65082d064ce486224a1530eca86420f7e0254c3b2a1908398909530cea86420e9a2254c33a9a1082f0609530eca68420d714254c33aa190837a489405221141090c02a4038007e0c8) (a3aN a3aZ
 (a3aU 0xcf00c8a60702cae50aea6c50ec24862a24818054032111090c0a2054038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLLLR : E19B.Tree :=
  a3aN a3aTLLLRL (a3aU 0xf28ac300c72a904eb046c8ca8684eaed304246220156ed02640a83760255bb40992820dd80556ed0264a8037600dd33c10982a0f740974cf0426a083dd015d33c109aa00f7403530eca846202d42254c3b2a10980b5085530eca842062d420cd3c329a0108d4c0934f0ca68402353014d3c329a1080d4c0372f0ca84620402425cbc32a109810090572f0ca8420640240d4bc329a10807488952f0ca682401d22154bc329a081074883370eca468203b1824dc3b2918a00ec605370eca462083b180cd3c329a10808048934f0ca68240201214d3c329a081080483241110a2054038007e306) a3aTLLLRR

set_option maxRecDepth 100000 in
private def a3aTLLL : E19B.Tree :=
  a3aN a3aTLLLL (a3aU 0xd0a832e6e10ca86850eca70a534a6ec92e852c42621530eca6428018d1054c3b1a90a0063421530ec64a28018d0454c3b190aa006340936ed0a642080a4904dbb41a908202922136ed064a2080a4844dbb4190a8202920936cf0a642080a4504db3c1a908202912136cf064a2080a4444db3c190a8202910934ed084206a17c304d3b412081a85f0a134ed042806a17c244d3b410821a85f08956ed0a642081529055bb41a9082054a2156ed064a2081528455bb4190a82054a0956cf0a642081525055b3c1a908205492156cf064a2081524455b3c190a8205490956ed0a642081823055bb41a90820608a156ed064a2081822455bb4190a82060889370cea64208159904dc339a9082056621370ce64a208159844dc33990a8205660936d0ea64208159504db439a908205652136d0e64a208159444db43990a82056509802c0448238007e485) a3aTLLLR

set_option maxRecDepth 100000 in
private def a3aTLLRLL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xa2e10a48e0ca90ea6cb0928e6c4c68426421809405211120c0294064038007e009) a3aZ)
 (a3aU 0xeca0ed084aa70e8cc6a8c9026a2e5062482401530eca86420fa4824d433a9a0092f2c0952f0ca48602e32425cc33aa118834688934f0ca64820f01424dbb4299200b4a4898054031110c0a2064038007e0c8) a3aZ)
 (a3aU 0x10ac6ee0ca8c08f264b0e2a68b0d302ce64822641530eca842609f50454c3b2a091827d409530eca864207b42454c3b2a11881ed089530eca864029b24454c3b2a1180a6c909530eca8640268a2454c3b2a11809a2889530eca864209498454c3b2a1188252609530eca864209194454c3b2a1188246509530eca864206012454c3b2a1188180489805221140c02a4038007e1c7) (a3aN a3aZ
 (a3aU 0xe50ac8eca8c7084ec8c4ae8b0626462a201241120c02a1088860451038007e009) a3aZ))
 (a3aU 0xae0c326e926d100c86aa8ce304cae4b0c4842261530ec602a8474e0854c3b1882a11d3811530ec602a847350854c3b1882a11cd411530cea8264072c2854c33a8a1901cb091350eca482606c2484d43b2a10981b0911350eca482604ea284d43b2a109813a891530eca486207718854c3b2a11881dc611350eca642805b9484d43b2918a016e511241102c02a0848438007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xcf0048ca0ca90e6d02686b28f06ce264a28241530ec6a4208f9a80d4bc32990823e690352ed0a84206eb220cd43b1a900a3e660334f0ca64028f9940cd3b42a1009bac483809405241121090c1038007e0c8) a3aZ)
 (a3aU 0x10cea208e6caeb30486ca86ca4270ec6844220136d0e6824a0e1e00dcc3b2a0918385403530eca42860aab00d4c33aa0099326883350eca04682cf940cd43b281218afe4832051090c0a2094061038007e0c8) (a3aN a3aZ
 (a3aU 0xc0e50926aeaae8ca28c30ce6ca8224866401084c02a089108c06104a038007e009) a3aZ)))
 (a3aU 0x12ea084c706ace9010a86c2cf1247032ee6ac22448172cf00648a244e105cb3c18122891382172cf06408a244e045cb3c1082298f944172cf02408a63e5085cb3c0812298f941152ed08426a020c9054bb41209a808322152ed04286a020c844d343a109a80d514134d0e4826a0354484d34390a1a80d511134f0c6a84202fa904d3c329a1080bea2134f0ca864202fa844d43b1aa10810e941350eca6842043a484d43b2a190810e911350eca86420291904d43b2299080a4621350ec86a4202918454c3b12a18811c4c1530eca486204712854c3b2a118811c491084c0288850438007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x10ac8e02caee0ca684ad08ceaf2850c62448261530eca862410350254c3b29920835f08972f0ca468030524254c3b2a190834a889370eca48603011824d43b2a19082a6489805221140c02a4051038007e0c8) a3aZ)
 (a3aU 0x906ce06d0eae0ca84b0d06c2a2d0e424a24681350eca86420bc6014d43b2a19082ef405530eca86240b8a4154c33a9a0902e8885350eca86240b21414d433a9a0902da4852111210c0c02a0864038007e0c8) (a3aN a3aZ
 (a3aU 0x60cea0ca0cb08e8c6e850d06e488424622a1805221110c0294088864038007e009) a3aZ))
 (a3aU 0xa084ed2700d048ea2ecc7304a306c70a826284e156cf004a8627a61055b3c102a189e982156ed004a6828a51055bb41029a0a2942134ed08264a0634904d3b40a192818d22134cf08264a056c504d33c0a192815b121530ec8a642062a5054c3b2a190818a92152f0c846a208ca3054bc3121a882328a152f0c8a64208c19054bc32a1908230621084c02a1051048838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x8e70ac8ccb270e846eec86ca48244a26201221140c02a089108c048438007e009) a3aZ)
 (a3aU 0x100ca808caee0ca688ce67084d064ce642422a1530eca86240f1d0254bc32a118835f109730eca46802f0a825cbb42a1900bc088936f0ca46802ba9424dbb4299200b344898052410a0c0294061038007e0c8) (a3aN a3aZ
 (a3aU 0xc206c8ee0ca8e6c87048d04c2ea648422a18094052410a0c0294061038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLLRLR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xec2f00ca680904acac6e6c90a70e2c468a224152f0ca84620fbc424d433a9a00937ec09530cea48602e3a8254c33a92180aa888934f0ca84620e21424dbb4291a083244898054032110c092064038007e0c8) a3aZ)
 (a3aU 0xca10aec84c87302aeb0e6b2e6d0f4c286482241530ce8640a2a242154c33a1900aa89083530eca862049bb0154c3b2a189026ec03730ec8a40629fa415cc3b229009a7e903730ce8640a27e2215cc33a1900a9f8883350ec64a2809d9814d43b192882276603350ec46a280981414d43b11a882260503350ce4680a2869214d43391a00aa1a483809411221140a1038007e1c7) (a3aN a3aZ
 (a3aU 0xe90ca0ca8eca6530ca88a6cae84642426201211141084a209088c060238007e009) a3aZ))
 (a3aU 0xe0c4ad074b2848f30a62ca8ae4c6a430c628240136cf0286a04826014db3c0a1a9020980372d0ea26804815015cb43a89a10205403530eca4860251b0154c3b292188146c03530eca642807d24154c3b2990821f4903530cea6248073a2154c33a989021ce883350eca64280741414d43b2990821d0503350cea624806f9214d433a989021be4832091110c0a2064038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe08ca0ca804cae6ae228aeb0e682466428c1405221140c0291088864038007e009) a3aZ)
 (a3aU 0xcaa8c6f106f2ca8a84ee502c30ac626844201530eca86420eb60154bc32990a039690552ed06a4280e5a2154c3b1928a02b060534f0ca64280d61414d3b41a90a03584854032091410a0c08a1038007e0c8) (a3aN a3aZ
 (a3aU 0xeca0ca880eb0c70ec4e82d243064268264a14052211110c0c02a4090838007e009) a3aZ)))
 (a3aU 0xa0648ec331450cf0e6ca8ae302e8cb3062ac286401750eca8420647e045d43b2a090191f809750eca8204647e015d43b2a0190907411750eca8604241d025d43b2a190090740534cf0462a803d4844d33c11a8a00f520934cf046a8203d4814d3b4118aa00f711134ed046a2803dc424d3b411aa080f7105530eca826403442454c3b2a18900d1089530eca864203442154c3b2a190812a891530eca846204aa2254c3b2a109812a88534f0ca684204c1444d3c329920813050934f0ca642804c1414d433a9a108108491350cea64820421224d433a990a0108484c02a2094064038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xe864b2d0c2b00a8cd0eb1282aeeac2468264174ed08642a100e025d3b42190a840b40934ed02648a0fec824d33c091a282d1109530eca84620f42424d43b229908382509084c02a048c06104a038007e0c8) a3aZ)
 (a3aU 0xa104c0e28d0c8b0e6ea30eca86d0b286246241530eca68402d660154c3b29a100b5740552f0ca86240a6a4154c33a2909830c885350eca82640b51814d33c2289183164852411030a0c02a1050838007e0c8) (a3aN a3aZ
 (a3aU 0x102eca0cee06ca8a8cf04caae50c648428261803241104c049108a060838007e009) a3aZ))
 (a3aU 0x10ea8c80a6cea0490ed086e2e70a7282b062424c1530eca682409be0254c3b29a10826f805530ce864a206a42254c33a190a81a908552f0c684a2095a4254bc31a10a8256905530eca6480266a2254c3b29902099a885530ec684a209798254c3b1a10a825e605530ec486a208d14254c3b1218a8234505530ec68a4205a92254c3b1a289016a485421211140c02a2038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x100c2acaee0ca870ac6a4ec304ae8464262818052210c0c02a1090854038007e009) a3aZ)
 (a3aU 0xf046a0caa612508cec510a4e26e2ca82c26481530cea68240f6d0254bb4299200ba9089730eca84602f524254c3b2a19083d8609730eca84620f014254c33a9a100acc489803221140c04a108c038007e0c8) (a3aN a3aZ
 (a3aU 0xce0ca880d062eeb0ca90c4a502e6a4284261805403211141088c08a2038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLLRL : E19B.Tree :=
  a3aN a3aTLLRLL (a3aU 0x10872eac12eca864caf2502a2c850a8e8d04642260156d0e2640a82ee0255b438992820bb80556d0e264a802ee00dcc33a8a0190d1409730cea28604345015cc33a8a1900d140352f0ca846203244254bc32a10980c910552f0ca8420632440cd433a9a01086ec09350cea684021bb014d433a9a10806ec03730eca8462032a825cc3b2a10980caa05730eca8420632a80d4c33a92188074889530cea482601d22154c33a9208187488334f0ca846201c1424d3c32a109807050534f0ca842061c140cdbb4291a080a848936ed0a462802a1214dbb42918820a84832110c092064038007e306) a3aTLLRLR

set_option maxRecDepth 100000 in
private def a3aTLLRRL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xca028ceed068ecaac491290ea46482a4261803405209110c08a2064038007e009) a3aZ)
 (a3aU 0xe8c4b306aec850ac2ce50e2a46ca82266840156d0e086a42d7e104db3c0992a03eb441350cea42680a5c904d343a909a0345141530eca86420ed2904d3c3211a8836c8c1084c0290862051048838007e0c8) a3aZ)
 (a3aU 0xca6cb052e90e0ca872a2ceb269028f0c4826241530eca86402a1e0254c3b2a1810a87805530ec6a48208028254c3b1a90a0200a0552f0ca648208024254bc32990a020090552ed0a8462069a2254bb42a10981a6885350ec6a48207f9824d43b1a90a01fe60534f0ca648207f9424d3c32990a01fe50534ed0a84620691224d3b42a10981a4485403241121090c1038007e1c7) (a3aN a3aZ
 (a3aU 0x10ca8c6eae0ca868c70f04c904e4264282a12411030a0c02a1090848438007e009) a3aZ))
 (a3aU 0xc8eb302090a6ea5306ecec86c6a90ce2a462420136ed028640a7ce014dbb40a19281f3803730ec64a802635015cc3b192a0818d40352f0ca486207d44154bc32921809f5103530cea8460250b0154c33aa1188142c0372cf0a8246075a215cb3c2a09019d6883370eca42860769814dc3b290a019da60334d0ea48620549214d343a921809524832210c0a1090854038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x100eca86ca2b04ec90ae68ec8c4a428642601241120c02a0891088449038007e009) a3aZ)
 (a3aU 0xe90ca0ca810b2e46cca4ea2cee306c26426481530eca68402e760154c3b29a100b97405530ce8a4260e422154c3b2a11882d460552f0ca86420a694154c3b2a19083164852411030a0c02a1090838007e0c8) (a3aN a3aZ
 (a3aU 0xeca0ca804d0a8e30ece6d02e9062684642a1403241105090c04a2090838007e009) a3aZ)))
 (a3aU 0xe0ca920b0864c08e730ae68caca30e902c72426241530eca862044a60454c3b2a0981129809530eca820644a60154bb421a90811709152ed0864a2045c2254bb42190a8117085530ec86a4203c28454c3b2192880f0a09530ec8642a03c28154bc321a9080da91152f0c864a2036a4254bc32190a80da90552d0e86a4202822454b43a192880a088952d0e8642a0282214d43b21a908122611350ec864a20489824d43b2190a812260534f0c86a420411444d3c321928810450934f0c8642a0411414d343a1a90809e49134d0e864a20279224d343a190a809e485403241120c2038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xeb04c0ca900c6a4ece2aa4ce32f0648622468172f0c648a030760154c3b2a190839f085730eca28460e5a215cc3b1a12883f860552f0c86a420fc9415cc3b2891a0310485421211108c02a4092038007e0c8) a3aZ)
 (a3aU 0xa10624d308ea9306ecae68ec464a3048c2620156d0ea28460ca600dcb43a8a19029940352cf0a24680c8300d4c3b28118a326a0334f0ca40862be140d4bb4281218b024832091410849108c062038007e0c8) (a3aN a3aZ
 (a3aU 0x10cae0ca860cea6c68e904c68f048462422a1403241105090c04a2050838007e009) a3aZ))
 (a3aU 0xe930a2ca0d084070ecb308eaec8ac84f06426421350ec68a2408e6024d43b1a290823980552f0c86a2408e50254bc321a908239405530eca846205dc2254c3b2a1098177085530ec8a64209228254c3b229890248a0552f0ca864205822254bc32a189016088534f0ca86420921424d3c32a1890248505350ec8a6420581224d43b229890160485221140c0291061038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe0ca80c6a0cae6e4c88ec68650e4628242a14032050c0c04a0891052038007e009) a3aZ)
 (a3aU 0xe08aca930c6ed065288c6aeca46a8e2644220156ed02a6480f4e00dcbb42a11882e140352ed04286a0ccb00d4b43a80a11b38903530cea28460c0180cd3b4281a10afa483211109084a408a054038007e0c8) (a3aN a3aZ
 (a3aU 0xe0c6a0ca8ed0a6c2e48d070e2642484628a14032110c0c04a2094060838007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLLRRR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xe470ca8ecb008ca6c2e6e8cc326f0822644a1530eca84602ff60154c3b2a19083f7405530eca84260b6c2154c3b2a109834088534f0ca82460fe9414d43b2a109831c485221140c02a4091060838007e0c8) a3aZ)
 (a3aU 0xb0ec20d08e4e0ca86aecca69084b0e84626421350ec648a02ac60154c3b192a00ab1405530eca84260a6a4154c33a2909829a885350eca82460a69414d433a2891829a4852031410a0c02a1060838007e0c8) (a3aN a3aZ
 (a3aU 0x6ceb00cb00ae8c8c6e84ec70e488424262a1805221108c02a109404c038007e009) a3aZ))
 (a3aU 0x10a0e84c0eca866d304e8b0eb30c4f246a624228136d0ea8620484e014db43aa1890213803730cea6840270d015cc33a9a1081c3403530cea286407442154c33a8a1811d1083530eca864025930154c3b2a1908164c03730eca826405d2415cc3b2a0981174903570eca264806d14155c3b2899021b4503570cea264805792155c33a8990215e483221140a4089060838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10e0ca6808ac0c868e2a6a8ee286422644ac1241120c02a108885044c038007e009) a3aZ)
 (a3aU 0x10e0ca86aec40b084d064e86ea4e690246822c152f0ca86204ede015cb43a29081b4d40552d0e8642a0a6c214d43b2a1908368a05530eca86420c118154c3b289a102d2485241102c029108a050838007e0c8) (a3aN a3aZ
 (a3aU 0xe0ca8a6e0b064cae890ec6c906e4628c2241803209140c08a108a060438007e009) a3aZ)))
 (a3aU 0xe10c86a0ca8a6c9304eed04ea2d12ae262426481530eca8604268e0254c3b2a19009a3805730cea68042685025cc33a9a1009a140552ed0a8462067c2254bb42a109819f085530eca864206524254c3b2a1890194905530eca864205918254c3b2a1890164605530eca864205894254c3b2a1890162505530eca864204d12254c3b2a1890134485221140c02a4089038007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xcb0c492ae06eac8ec6f06832902ec628424a1530cea84206ec420cd43b11aa08418c03730ec26840b00240dcc3389a102b50883370ec42860b04140cdc3390a182bb6483841405209110a2064038007e0c8) a3aZ)
 (a3aU 0x10ca2ee04a8c06a90eca910c4b0e8ac68426421350ec684a20dc60154bc3219288371405530ec6a8420a928154b3c21a90833288534f0ca68420a91414d3b41a2908332485221141090c0290860838007e0c8) (a3aN a3aZ
 (a3aU 0xe0ca8d08a0cea6cf0e490690e244622468a1405211120c02a088c064038007e009) a3aZ))
 (a3aU 0xe8a6512c6eca50cb0902ae522ce486ca228640156d0e048a6291e1055b43902298a4782136cf0246a8093d104db3c109aa024f42134ed08246a04cc904d3b40a11a813322134d0ea24680924504d3438a91a0249121530ec8a64206f29054c3b2a19081bca2134f0c846a20972304d3c3121a8825c8a1530ec8a64208599054c3b2a1908216621084c0290851048838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x6a0a8e2e08ca8caf02ac44d0e8c48264261803405109090c08a2064038007e009) a3aZ)
 (a3aU 0x10eca68cea46312caae87082a684d024846201370eca24068e7e024dbc3209812be3409350ce862a40e44224d43b2909a0364a09530eca86420da24254c3b2a19082bc889241102c026045104a038007e0c8) (a3aN a3aZ
 (a3aU 0xed06a0ca806ceace2650d30824e2484628a1405221140c02a4091060838007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLLRR : E19B.Tree :=
  a3aN a3aTLLRRL (a3aU 0xc4870eb2eca90ea85274e28caa30c70864c22640172f0c8264a0446085cbc321892811181172f0c8642a0446025cb43a0192889542172d0e8604a2255045cb43a19028895409530ce6842a01dc8854c339920a8077211530ce6428a01dc8254b439a10a808d12152d0e6482a02344454b43990a2808d10934f0ca48620432284d3c32a118810c89134f0ca864204322254c3b2a19080ae621530eca684202b98454c3b2992080ae60952f0ca864202f14854bc329a1080bc51152f0ca648202f14254bc32921880a44a152f0ca846202912454bc32a19080a4489084c02a0494038007e306) a3aTLLRRR

set_option maxRecDepth 100000 in
private def a3aTLLR : E19B.Tree :=
  a3aN a3aTLLRL (a3aU 0x8e65530ca0aec633130ca864f064882ead0ca8624201370eca20864096044dc3b28a019025809370eca28604096014dc3b28a19002580374ed02a086407d045d3b40aa01901f40974ed02a860407d015d3b40aa19001f40334d0ea8642009c444d343aa118802710934d0ea8426009c414d343aa108182710352cf0a8642008c2454b3c2a118802308952cf0a8426008c2154b3c2a108182308334cf02a086407b044d33c0aa01901ec0934cf02a860407b014d33c0aa19001ec03750cea8642009a845d433aa1188026a09750cea8426009a815d433aa1081826a0372ed0a8642008a245cbb42a118802288972ed0a8426008a215cbb42a1081822883570eca684200818455c3b299208020609570eca642800818155c3b29908202060336f0ca68420081444dbc329920802050936f0ca64280081414dbc32990820205032409404a038007e485) a3aTLLRR

set_option maxRecDepth 100000 in
private def a3aTLL : E19B.Tree :=
  a3aN a3aTLLL (a3aU 0xed2a8650ea6330c810ca867032a886cf2eca902424134d0e0642a80a6104d3439810aa02982134d0e6402a80a6044d34399082a02980934d0e0642a8155104d3439810aa05542134d0e6402a8155044d34399082a055409530eca8642006c9054c3b22990801b221530ec86a42006c8454c3b21928801b20952f0ca8642013c3054bc322990804f0a152f0c86a42013c2454bc321928804f089530cea642801029054c339a90a0040a21530ce64a2801028454c33990aa0040a09530ce4a86200b25054c33a9218802c921530cea846200b24454c33aa190802c90952ed0a642800ea3054bb41a90a003a8a152ed064a2800ea2454bb4190aa003a889350cea642800f9904d4339a90a003e621350ce64a2800f9844d433990aa003e609530ce4a86201495054c33a92188052521530cea846201494454c33aa1908052509102c0248438007e485) a3aTLLR

set_option maxRecDepth 100000 in
private def a3aTLRLLL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xceae0ca8084b0cce2e6c8330e646284426a1803405221140a1090864038007e009) a3aZ)
 (a3aU 0xace0c8a0ead06902ac4ac508902ec6284426152d0e8a4620f9c4254c339a9200ba2a0952ed06a4802e922254c3b2992083b860952f0c864a02bd9424d3b4219280bcc4898054032110a0c1094038007e0c8) a3aZ)
 (a3aU 0x12e602c4b0ce870a0a8ceb0292708cb0ec842264136cf002a46897e104db3c08291a25f82156cf020846a9dd1055b3c00a11aa77421350cea246806dc904d4338a91a01b722152d0ea864209045054b43a29908241121530ec62a84087a9054c3b09aa1021ea2152f0c428a609925054bc3092298264921350ec628a406b9904d43b09a2901ae621082c0289050448838007e1c7) (a3aN a3aZ
 (a3aU 0xb0ec8070e2ceca862caec8aca866428442012111210c0a4088860450238007e009) a3aZ))
 (a3aU 0xce926b06128af00ca866c8f08e2cf02c624244a1350cea86240726024d433aa19081c9805350cea8624071d024d433aa19081c740534ed0a846205a4224d3b42a109816908552f0ca846207124254bc32a10981c4905530eca846205122254c3b2a1098144885350eca84620709824d43b2a10981c260534f0ca84620701424d3c32a10981c0505241120c02a104c038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xc0a70ce84ed2690a6cae308c504e824286a201530eca86420f7b00d4bc329188239a90352ed0a64208f5220cd433a9180a3e860334f0ca46028fa940cd3b429180a3ee483809405221141090a4038007e0c8) a3aZ)
 (a3aU 0xac50ee0ca8c070e8e2b102ac9086ea28646241530eca86240e05024d3b429920837108952f0ca48620cda425cbb4299200aa8889350eca68420dd9824dbc3291a00ae4509805221110c02a404c038007e0c8) (a3aN a3aZ
 (a3aU 0xc2648af2aceb04e6ad0c8a4c6b064288201084c02a109088c06044a038007e009) a3aZ)))
 (a3aU 0x1268d0ae0ed0a864af304c8ca8664cf10864a42220156d0e4260a82b60255b43909a820ad80556d0e426a802b600dcc338a28190af409730ce28a6042bd015cc338a29900af403350eca864202d4424d43b2a18900b5105350eca862042d440cd433a9a010882c09350cea6840220b014d433a9a108082c03730eca468202da825cc3b2918a00b6a05730eca462082da80dcbb429a10808888972ed0a68240222215cbb429a08108888336f0ca64820211424dbc32990a008450536f0ca6420821140cdbb42992080aa48936ed0a642802a9214dbb42990820aa48324109094062038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x102ace08ecae0ca6846d06c8f06f24c684422a1530eca8640304d014d3c312289835708552f0ca2684103a4154bc31928a0366885370ec2a8640fc9814d3c31928a02a0485803209110c08a4052038007e0c8) a3aZ)
 (a3aU 0xec508ac8eb00c8a6eac7122e4ae3026246481530cea84620b9e0154c33aa11882e540552ed0a82460b8c2154c3b2a18902e0905530eca86420ae98154c3b2a11882ce505221140c02a088904c038007e0c8) (a3aN a3aZ
 (a3aU 0x80ace0ca0cb06e64ecec688e5066244822a1805211140c02a088a050438007e009) a3aZ))
 (a3aU 0x1040ea8c0cae2e0c86b0c4a8d0f2304a8e624826152f0ca842608bd0454bc32a091822f40952f0ca684026044454bc329920098110952ed0a684027a42454bb42992009e9089750cea8642089a845d433aa1188226a0972ed0a864028a2245cbb42a1180a28889370cea68420639844dc33a9920818e60956d0ea684206094455b43a99208182509803240c049404a038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x100ac6caee0c8a4c70a6caf04ae6842624281803241084c04a0891052038007e009) a3aZ)
 (a3aU 0x10e0ca680c4b0d2a48e2c86c4e902e4422866a1730cea48602f0e015cc33a9a100b53405530cea64280a742154c3b2a18903be905350eca82460cb9414d43b2a09182d0485241120c02a108c060838007e0c8) (a3aN a3aZ
 (a3aU 0xcae0ca8cb24910aca6f0890ec6468262241803405221140a4088861038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLRLLR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x60ecb493024ecca86c2a48e906c8a2446200c02a4091088462054048838007e009) a3aZ)
 (a3aU 0xc682f30af068aceab04c2c4ae8ac64428620136cf00648a2dee1055b4381a128bef441350ce8624a0a64904d343a18928385141530eca68420cf2904d3c32192883e08c1084c0291060452048838007e0c8) a3aZ)
 (a3aU 0xea90ce0ca8c073084aa70f062ac252cf06242481530eca860429e50254c3b2a1900a79405530ce864a207fc2254c33a190a81ff08552f0c864a209fa4254bc32190a827e905530ec468a207f22254c3b11a0a81fc885350ec864a209a1824d43b2190a826860534f0c864a20911424d3c32190a8244505530eca648207492254c3b2990a01d2485803221110c10a4038007e1c7) (a3aN a3aZ
 (a3aU 0xec8b00ac8e0ca8508c68ce90e646244622a1403211140c04a4092048838007e009) a3aZ))
 (a3aU 0xc8b0652eea8d08f2a62cae624f0cc86a224640172ed0624a8081e085cbb4190aa020781174cf0804a6252d085d33c21029894b411530ce4a26806348854c3390a9a018d21152d0e4a26805844854b4390a9a0161111530ec684a208122854c3b19228820489152f0c86a4207518854bc32299081d4611530ec86a4206f14854c3b2299081bc511084c02a4090848838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xeca8aed0cae626ac2ca464870e6424828018052110c0c02a0892050438007e009) a3aZ)
 (a3aU 0x90eca0caac11264ed0e4b0e82e82ca62428461530eca86420ead0254c33aa1180ba9089730eca86402e6a4254c3b2a1188354609530eca84602d294254bb4299200aae489803221140c04a4089038007e0c8) (a3aN a3aZ
 (a3aU 0xe60ca0a48d0f0c8228f0ce90ca82a464261803405209140c08a2089038007e009) a3aZ)))
 (a3aU 0xac08f020ad084ee0ca72468d0704e92eb06464282136ed002a6483cc844dbb4009a920f320936ed00264a83cc814db3c00a9920f311136cf0026a483cc424db3c00992a0f310536ed002a6484bc244dbb4009a9212f08936ed00264a84bc2155bb40829920f2a1156ed0206a483ca8255bb408192a0f2a0556cf020a6483ca4455b3c081a920f290956cf02064a83ca4155bb408299212e89156ed0206a484ba2255bb408192a12e885370ce64a2084a1844dc33990a82128609370ce6420a84a1814db4399288212851136d0e642a084a1424db4399082a128505803440c2048238007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x2aec6d0eae0ca8c906490cf0f2684864422a134f0c68402affc40cd43b1a900a36108374f0c86420affa40dd43b299082360883370eca8420708180cdc3b2a1081af6483811405220c08a4051038007e0c8) a3aZ)
 (a3aU 0xe70a8d0e8b00ca86ec4acae6b04ce24462281530eca84620d2e0154c3b2a11882dd40552ed0a64280c3c2154bc32a1890348905350eca84620c29814d3c32a0918290485221140c02a4089050838007e0c8) (a3aN a3aZ
 (a3aU 0xec8c06e8e0ca8906c8704e508c6a642422a1805409221140c02a0849038007e009) a3aZ))
 (a3aU 0xd0b286e0f0a68e0c8a4eca702ad306c242424681350eca862409ae024d43b2a190826b805350eca8624094d024d43b2a1908253405530cea6482051c2254c33a990a0147085530eca864208fa4254c3b2a189023e905530eca846205ea2254c3b2a109817a885350eca846208d9424d43b2a1098236505350eca84620591224d43b2a1098164485221140c02a1064038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe0ca80ca86ad0e4e2aae904290e4262648c12111210c0c02a0490864038007e009) a3aZ)
 (a3aU 0x9072eac0d04e0ca86ecb0ac272c2e42426a481530eca86402f660154c33a9a100bd7405530cea64280aac2154c3b2a1890384905350eca82460ef1414d43b2a09182ba485221140c02a108c060838007e0c8) (a3aN a3aZ
 (a3aU 0xc0eca8c6852f0262aeeac90a46c6a8424201803441211109084a4092038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLRLL : E19B.Tree :=
  a3aN a3aTLRLLL (a3aU 0x80ca33050b52ec6a9270ecc68af08650c42e46220156d0e6240a831e0255b439892820c780556d0e624a8031e00dcc338a28190bd409730ce28a6042f5015cc338a29900bd403350eca86420324424d43b2a18900c9105350eca8620432440cd433a9a01088ec09350cea6840223b014d433a9a10808ec03530eca4682033a8254c3b2918a00cea05530eca4620833a80dcc33aa1908070889730cea862401c2215cc33aa1881070883350eca68420259424d43b29a090096505350eca6820425940cdc33aa11880aa489370cea842602a9214dc33aa10818aa4832110c094062038007e306) a3aTLRLLR

set_option maxRecDepth 100000 in
private def a3aTLRLRL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x24e0c6e8e0ca904ca8ae4ea9250a68c42261805403209110c08a4052038007e009) a3aZ)
 (a3aU 0x60af225090caeec8a5068c9246aa2ec428260174ed0a84260f0e025d3b42a109835540934ed06248a0c1c8254b3c190a2832d10952f0ca84620f3a424d43b2a118836c609084c02a408a05104c038007e0c8) a3aZ)
 (a3aU 0x8cb0ee068cb100c86a28ed064cf2e502824642a1350eca68042a14444d43b298210a85109350eca864208b4244d43b2a118822d089530eca826409530454c3b2a1890254c0974f0ca684028ea445d3c3299200a3a909750eca68402722245d43b2992009c8889570eca684209a98455c3b29920826a609570eca684205212455c3b299208148489803405220a4054038007e1c7) (a3aN a3aZ
 (a3aU 0xc8ae0cae86cb0470c6cf10e8466244822a1805209110c02a2094048438007e009) a3aZ))
 (a3aU 0xc0ea4e0ca808a730e5084caa2cf0e430c6282461530eca826407c50454c3b2a18901f140952d0ea684207b44454b43a992081ed109530cea8640279a8454c33aa11809e6a0972cf0a68402782245cb3c2992009e0889530cea864207a18454c33aa11881e860952d0ea864205294454b43aa118814a50952cf0a864207192454b3c2a11881c64898052210c0c0294038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xc0e8a7090ea4ec6a2c70eca9026422648a01241120c02a1088860449038007e009) a3aZ)
 (a3aU 0x10e0ca68ce6a0b0c48a2c9064a290c6422846e1730ce64a802e3e0154c3b1a2908377405530cea84260a942154c3b2a190838a905530eca86420cb1414d43b2a1890292485241120c02a0889061038007e0c8) (a3aN a3aZ
 (a3aU 0xe86ccaa65492d0c82eec286eca4a2264801221141090c02a089048c038007e009) a3aZ)))
 (a3aU 0xeb28650c8cb230e60ca8306cf268eb10ec824264136cf00426a839e104db3c1009aa0e782136cf04206a839e044db3c10822992744136cf02408a649d084db3c081229927411350cea42680264904d4339289a0099221350ce42a6802648454b43aa18900fd14152d0e8a62403f44854b43a1a8900fd111530ec6a82402ca9054c3b29a0900b2a21530eca862402ca8454c3b1aa0900e0941530eca682403824854c3b2a18900e0911530ec6a842040a3054c3b29a1081028a1530eca8642040a2454c3b2990a0118641530ec6a42804618854c3b1928a0118611082c0250448838007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x106eac0ea8ce08c6a30e508c722c490482264a1530eca8624106d0254c33a992082ef089530eca86402ff24254c3b2a1900b54889370eca46803011424dc33a91a00b76489805221140c02a4061038007e0c8) a3aZ)
 (a3aU 0x6e10ca808d0e30ca8682cee8cb0aec24a44261570ce68a240a3e00dd43b2990a0291403530cea02846c0c80cd33c2992082cec0374cf0a42086bfa20cdb43a99082300503141088a409046104a038007e0c8) (a3aN a3aZ
 (a3aU 0xe0c6a0ca8c70eaec30426e490ec2484628a1405221140c02a4089060838007e009) a3aZ))
 (a3aU 0x100a2ec92ec68a870caea6ceae4828d052464220134f0c6028a4916084d3c318822924581134f0c6028a490d084d3c3188229243411530eca8264059c2854c3b28a190167091350eca48260902484d43b2a1098240911350eca482605c2284d43b2a1098170891530eca486208f18854c3b2a118823c611350eca842605b9284d43b29209816e491241102c02a0850438007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10e0ca86ca4e0c4a6e4908ce4e8c2486226a1241102c0291088452048838007e009) a3aZ)
 (a3aU 0x100a8cc8f0ae0ca68d08a4a8f10ca4e64242261530eca86402f35014d3b42290983c9085530ec48a260eca4154c339228982c2885350ec2a6840d39814d43b12289829e505803211108c08a404a038007e0c8) (a3aN a3aZ
 (a3aU 0xa08530e6c046caccf04c9066c8e282e624a1084c02a4090462051048838007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLRLRR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x80d0a52e6b0ce8eac3048eea26cc8a2246640156ed086a240f66025d33c1a28903d940952ed02468a0cc4824d33c109a28331109530ec8a6420e1a824d3c32a1908386509084c029108a06104c038007e0c8) a3aZ)
 (a3aU 0x100eca688ecaead062ac82704cea64c4246280172ed064a802aa6015cbb4192a00aa740552ed06842a0a942154bc3229890296905530eca86420a498154c3b2a190828e505241120c02a1088849038007e0c8) (a3aN a3aZ
 (a3aU 0xe0a8c0ca8ca90e630ea2d0eaec6642246481241121090c02a0490848838007e009) a3aZ))
 (a3aU 0x90642af2f086caecb06c48aa8c5024e8c42260136cf00246a85ae104db3c0811aa16b82156ed002a46886d1055bb408291a21b421350cea428605bc904d433928a1816f22152d0ea862406c45054b43a298901b1121530ec6a84205ca5054c3b29a108172921530eca2648087a3054c3b0a992021e8a152f0c6a48208819054bc3299208220621082c02a1050848438007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10cae08ca40aec6aecb02c70c2e4824626481421205111088c02a2064038007e009) a3aZ)
 (a3aU 0x10ca8e0ec84aa912e64c4e8ca86ea4c64226201570ce4a2860ed600dcc33aa09182c7403530cea42860c3b00d4bc3288211b14903350cea02684bf980cd3b4280a192fc483209141084a208c051038007e0c8) (a3aN a3aZ
 (a3aU 0x10ca4e0ace0ca864d0a4ead064ae826462281803241104c04a089104a038007e009) a3aZ)))
 (a3aU 0xead283040d0a880ed06af0d08caf286ea4626421530ec86a24060e0254c3b21a908183805530ec86a24063d0254c3b21a90818f405350ce864a205dc224d433a190a817708552f0c8a642056a4254bc322989015a905530eca864204ca2254c3b2a1890132885350eca86420649824d43b2a189019260534f0c8a6420631424d3c322989018c505241120c02a1049038007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xb0cf463248ca0ec864ece870708c2682424a1750eca86402e6e015d3c3291a00ba140552d0ea84620db48154c33a91a083bb105350eca84620ca42154c3b2a0990422484c02a4090889062054038007e0c8) a3aZ)
 (a3aU 0x4c2a712ee8caaf0c4e690ca6e6ca48624820156d0e0846a2d0e105d343829920aa3441350cea24860ae49054b43a9218830914152f0ca46280dba3054c3b122988318641082c02a2091050848438007e0c8) (a3aN a3aZ
 (a3aU 0xac308eca0690cee4ced0330e486448622a1221140c02a1090888464038007e009) a3aZ))
 (a3aU 0x1052ce0a8c08ce70b02a4cce4b0b24e82628426152f0ca684029e44454bc3299200a79109530eca6840280c2454c3b299200a03089730eca684029ba845cc3b299200a6ea0972cf086a4026aa245cb3c2192809aa889350ec68a402941844d43b1a1280a5060974f0c86a042989445d3c3218290a6250934cf086a042871244d33c218290a1c489803405220c2094038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xecaac90ec8eb0ca48e65030a62e2684462018094051410a0c02a4061038007e009) a3aZ)
 (a3aU 0xa048d306ee290ae90906e26ceaa6c826c4240174d0e2864a0e36105d343821928ae744134ed08264a0a44904d343a091a83bd14152f0ca64820f823054bc31aa1083d2641084c02a0492051048838007e0c8) (a3aN a3aZ
 (a3aU 0xeb06c0ca80e26d04ee6ca6d3042824462a81411209140c02a1092060438007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLRLR : E19B.Tree :=
  a3aN a3aTLRLRL (a3aU 0x90ae4d20ed2704ae0ca8642cb10c63250ae662248134ed08264a03ee084d3b42189280fb81134ed08642a03ee024d3b420992810742134ed08624a041d044d3b42190a810740952f0c8a64202444854bc321a90809111152f0c864a20244424d3b42190a80d4a2134ed08462a0352844d3b42109a80d4a0934ed08642a01ba484d3b42118a806e91134ed08426a01ba4254bb42190a80e28a152ed08462a038a2454bb42109a80e2889350ce8642a0391884d433a118a80e4611350ce8426a0391824d3b42190a807652134ed08462a01d9444d3b42109a80765092050c0c0248438007e306) a3aTLRLRR

set_option maxRecDepth 100000 in
private def a3aTLRL : E19B.Tree :=
  a3aN a3aTLRLL (a3aU 0x40830ecb2712cb48eae708cec50329264aca8e26240136ed064208a17e104dbb411882285f82136ed042608a17e044dbb41081a285f80934ed00642a8185104d3b41810aa06142134ed06402a8185044d3b419082a061409530eca864200c49054c3b229908031221530ec86a4200c48454c3b21928803120952f0ca864200c45054bc322990803112152f0c86a4200c44454bc321928803110934f0c2a86400b2904d3c328a19002ca2134f0ca826400b2844d3c32a189002ca09350ec2a86400b2504d43b28a19002c921350eca826400b2444d43b2a189002c909530eca642801a23054c3b1a90a00688a1530ec64a2801a22454c3b190aa006888952f0c2a86401499054bc328a19005262152f0ca826401498454bc32a1890052609530ec2a86401495054c3b28a190052521530eca826401494454c3b2a1890052509082c0248438007e485) a3aTLRLR

set_option maxRecDepth 100000 in
private def a3aTLRRLL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x10ce84ec8e0c8a70ecb0c33026a4a26264481803221140c04a1090864038007e009) a3aZ)
 (a3aU 0x60ce530a8ad0e8eac4ea8ca470ce4624286201570ec8a4602c4e015d43b11a280b13405530ce6284a0afc8154b438992282bf105350ec468a20c622154c3b229188318485082c02a4092061050838007e0c8) a3aZ)
 (a3aU 0x10e0ca86eb2c640904ac684b0a2e530e2624286c134f0c68a024936024d3c31a288124d80552f0c6a80249350254bc31aa08124d40552d0e864a204dc2254b43a190a8137085350eca46280902824d43b291a08240a05530eca648206da2254c3b2990a01b6885530eca642809018254c3b299208240605350eca468206d9224d43b2918a01b6485241102c0292051038007e1c7) (a3aN a3aZ
 (a3aU 0xe0a50c6d086eca884c6c4a4f068284a26201221140c02a0491064048838007e009) a3aZ))
 (a3aU 0xe8b26d00ca8ca126f04a4f302c6e2cf062426481730cea68042786025cc33a9a1009e1805530eca862406850254c3b2a19081a1405530cea846206642254c33aa109819908552f0ca8642077a4254bc32a18901de905530eca864207098254c3b2a18901c2605530eca864206214254c3b2a1890188505530eca864205012254c3b2a1890140485241120c02a108c038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xcb0e60c8eae0ca8aed0b28252f048242862461530ec4a820705c40d4c3392a081c17083730ec46802b06240dcc3391a00ac18883370ec48620b06140cdc33921882c18483805409240c40a1062038007e0c8) a3aZ)
 (a3aU 0xa048d126ee50cc26e8e2b06e4cac862862a40174cf024a680e26105d33c01a920aaf441530cea46280a3c9054b43a918a032d14152f0ca46820e1a3054bc31a2908328641084c02a1092051048838007e0c8) (a3aN a3aZ
 (a3aU 0x10e0ca86ca090c4ae308ec426f0c4228646a1241120c02a0890489061038007e009) a3aZ)))
 (a3aU 0x80cb02e0a6f0d0e0ca86ea6c90c84b28e470462421530eca860424860254c3b2a1900921805530eca8642048600d4c3b280a190fb209530eca026843ec8154c3b2809920fb20352ed0a028642542254bb42809a109508552ed0a0264825420dcbc32882190fa90972f0ca206843ea415cbc32881920fa90372cf0a20864252225cb3c2881a109488572cf0a2064825220d5c3b280a19112609570eca026844498155c3b28099211260336f0ca20864449424dbc32881a111250536f0ca2064844940d4c3b2992080c4489530eca642803112154c3b2990820c4483411140c20a4038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xe650ca8caf00ca86e2cce86f22c50822644a1730eca48603056015cc3b29a100bf7405530eca84260a742154c3b2a1098348885350eca82640fe9414d43b2a091831e485241120c02a1094060838007e0c8) a3aZ)
 (a3aU 0xe6acca90eace690c4a90426f086e228446201530eca86240bcd0254c33aa11882ef20972f0ca46802b7a4254bb42992082cc889370eca48602ba9424d3b42a11882e44898051410a0c02a4061038007e0c8) (a3aN a3aZ
 (a3aU 0x10a6ec0cae0ca86d04a6caee50c6824462281805221140c02a4088851038007e009) a3aZ))
 (a3aU 0x100eca86492eacca6330eac2f046b06c48426280136d0e26a804896014db4389aa10225803730cea648025ed015cc33a9920817b403530cea268406442154c33a89a01191083530ec68a40264b0154c3b1a2908192c03730eca862407d2415cc3b2a18811f4903350eca84260579414d43b2a108195e503350cea84260561214d433aa1081958483211120a088c064038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe0c8ad06ae0ca8708cec47064e86424282a14052110c0c02a2094050838007e009) a3aZ)
 (a3aU 0x90cea070caee0ca8686d08e4ce50c8462422a134f0c468a02f260154c3b192a00bc940552f0ca86240b024154c33aa1890316885350ec8a2640b01814d343a28990316485241121082c02a1050838007e0c8) (a3aN a3aZ
 (a3aU 0x10a6ce0cae0ca86ace50a6d06ec4842462281803211120c20a088c060438007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLRRLR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x80f0724caac2f30c84c870862cea682642a40136cf00468a2dc6104db43891a283f1441350ce8264a0b84904d343a09928373141530eca86420f4a904d3c3211a883828c1084c0290462051048838007e0c8) a3aZ)
 (a3aU 0xaec7530428cb00ec872ac6a82f2ed08a4862241750eca86204a0e025d43b2a1809283805750eca860427b5025d43b2a19009ed40552cf0a862408148254b3c2a190820520534ed04682a085c424d3b411a28821710534f0c6842a08c4224d3c31a128823108552f0ca468209c94254bc32918a027250552ed0a64820a012254bb42990a0280484c02a2094089064038007e1c7) (a3aN a3aZ
 (a3aU 0xe0ca8810ca6a30c4a90f0b0e86464242e6c1211121088a4090460254038007e009) a3aZ))
 (a3aU 0x100c6ea8eb2c866a9304c8ecac70e708e44224201370ec2a860483e014dc3b0aa19020f803730eca64802715015cc3b2992081c540352d0ea2684075c2154b43a89a011d7083530ec6a840256b0154c3b1aa10815ac03730eca86420572215cc3b2a190095c883750eca28640769815d43b28a1811da60352f0ca846205794154bc32a118095e503221110a089404c038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x104c8ce8ae0ca682cecb0650e2aa262644812111210c0c02a0894060438007e009) a3aZ)
 (a3aU 0xeaca06cf0e0ca84f22c88c4b108c2a8642246152ed0a84620ebc225cc33a19280ba4a0972d0e684a02e924254c33aa118836060952d0e8a4620d814254bb42a11882b4489805411241120c0289038007e0c8) (a3aN a3aZ
 (a3aU 0x1060ca06c8af0ace30c42f06ea4824a46281803409221140c04a4089038007e009) a3aZ)))
 (a3aU 0x1080ce2ae0c8a40f0ac6906acca490f0c8462642152ed0a8624052e0254bb42a190814b80552ed0a862405250254bb42a190814940534cf0a8462051c224d33c2a1098147085530eca846205028254c3b2a1098140a0552f0ca846204f24254bc32a109813c905350eca86420511824d43b2a189014460534f0ca86420509424d3c32a1890142505241120c028c049038007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xcea700904e6e0ca82ec70ac9122ca64822a641530eca8642106e0254c33a992082f1089530eca84620fda4254c3b2a1188352889350eca86403029424d43b2a1900b78489405221140c02a4061038007e0c8) a3aZ)
 (a3aU 0xc0ae86930eae0ca8906c924cef0c46642422a1530ec84a620d8e0154c339a0a9035b08572f0c6248a0c42415cbb418a12829e885350ec62a840d41814d3c3289a10342505421241110c02a2048838007e0c8) (a3aN a3aZ
 (a3aU 0xec8a0caeca87032c68ec4305282464862a1803241104c04a088a051038007e009) a3aZ))
 (a3aU 0xeb0528c0b0c26e0ca90c4ac90e524e8c26248261730ec8a6204946015cc3b229890251803530ec86a0428d44154c3b21a809235103530ce8a40625ac2154c33a2900996b083730ec4a8062912415cc3b12a009a44903750ec48a0626ea215d43b1228099ba883370eca862409d9814dc3b2a1881276603370cea842606b1214dc33aa10819ac483441220c08a4051038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe08ca0ca80ce8a68ce84ed06e486424622a1405221110c0294088864038007e009) a3aZ)
 (a3aU 0x1008c2e0ca68ca90f08ace4308904ce64a42261530eca86420f760254bb429920837b089530cea64802f5a825cc3b292180aac909370eca48602f11424d433aa19082e6489405221140c028c061038007e0c8) (a3aN a3aZ
 (a3aU 0xa0e8d06aeac650ca8484a704e6c486c22201805403241109090a2054038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLRRL : E19B.Tree :=
  a3aN a3aTLRRLL (a3aU 0x8e1062d2a40ecb120a68cca68f128ea68f0c42642152cf0064a823661054b3c1812a08d982152cf0640a823660454b3c1882a10f944152cf0260a843e50854b3c081aa10f941152ed08426a01cc9054bb41209a807322152ed04286a01cc8454b43a109a80d714152d0e4826a035c4854b4390a1a80d711134f0c6a84202b2904d3c329a1080aca2134f0ca864202b2844d43b1aa1080f6941350eca684203da484d43b2a19080f6911350eca86420289904d43b2299080a2621350ec86a4202898454c3b1aa1080f44c1530eca684203d12854c3b2a19080f4491084c0288850838007e306) a3aTLRRLR

set_option maxRecDepth 100000 in
private def a3aTLRRRL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xeca0906ee0ca8e2c50ac92ca30446822a461809405221140c02a4061038007e009) a3aZ)
 (a3aU 0xcb0f00ca680b048cec4a8b0e450e8c46822261530ec8a2640fb4414d433992280b62c05730eca24860d42815cbb428a1182a288536f0c4268a0d99414dbb42099283b248582140321108894062038007e0c8) a3aZ)
 (a3aU 0xca10eca84a9126e2d2c26eb26d06cae8648224152ed0a84620a242254bb42a1098289085530eca860426ab0254c3b2a19009aac05730ce4a86207f2825cc3392a0981fca0572d0ea486207f2425cb43a920981fc905530ce64a8208518254c339928a021460552d0e46a8208514254b4391a8a021450534ed064a8026b1224d3b41928209ac48580341124112089038007e1c7) (a3aN a3aZ
 (a3aU 0xe0ca8610c4aaed046aea4f08e644628228c1221141090a4090860250438007e009) a3aZ))
 (a3aU 0xf084cb08e6c2b20ca8ea492304ea469226462c1370ec42068a676084dc3b1009a299d811350ec6024a87f5084d43b18812a1fd411350ce8a24607ec284d433a0a9181fb091530eca684207728854c3b2a19081dca11530eca682405c24854c3b2a1890170911530eca682404ea2854c3b2a189013a891530eca642807d94854c3b2918a01f6511241102c0260848438007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe0ca80ca66b04ecad10eace46d06428422812031410a0c02a0891060438007e009) a3aZ)
 (a3aU 0xe0c6a0ca802d0a6e850d0c8e670e84824462a1730ce6a4820e8e00d4bb40aa101b9f08372f0c86240ae5a40d4c3b2a1900b4c603730ec6a2408b5940dcbb422898129e483411209140c04a108a038007e0c8) (a3aN a3aZ
 (a3aU 0xca08ec08d2e2704ceb0caee50286482a2461805403241109090a2094038007e009) a3aZ)))
 (a3aU 0x68cb44f230eca90eca92a4c6e904a30864c426201750eca80642446045d43b2a1810911809750eca86402446015d433aa0190893411750cea8604224d025d433aa190089340534cf0642a8031c844d33c1928a00c720934cf064a82031c814d3b4118aa00ad11134ed046a2802b4424d3b411aa080ad105530ec4a286028c2454c3b12a0980a3089530ec4a862028c2154b3c29a10812a89152cf0a648204aa2254b3c2990a012a885530cea684204918454c33a99208124609530cea642804918154bc32a190810851152f0ca846204214254bc32a1098108504c02a209404c038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xca0ae8c10ce86aaec48c2eb22e50862844261530ce684a20eb42254c3b299200c1c909530ec8a4602e8a2254c3b219280c16609530eca64821049424d433a19280bb8489805403211120c10a4038007e0c8) a3aZ)
 (a3aU 0xe090c6a0ca9092e6ac8e6e4d070e4c424262a1530ec84a620cde0154c3b212988335405530eca84260ccc2154c3b2a1908296885350eca86240cc1814d3c322989032c505241120c02a0891049038007e0c8) (a3aN a3aZ
 (a3aU 0xace0e68d0e0ca906c8e62c8d0266284244a1421211109084c02a2054038007e009) a3aZ))
 (a3aU 0xe0ca80b086c0ed086aace4702cb22f0462644281530eca8624096e0254c3b2a190825b805530ce684a2069c2254c339a10a81a708572f0c4a862095a425cbc312a098256905730ce486a0266a225cc3392182899a885530eca648209318254c3b2990a024c605530eca648209114254c3b2990a0244505350ce864a206e9224d433a190a81ba485403211120c10a4038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x104eace4ae08ca6e2c50c702e848262684a1221141090c02a4090860438007e009) a3aZ)
 (a3aU 0x1028aece90ca40ca86ae8f06ab048e642642c1570ec6824a0cc600dd433a98a102bb403350cea26048bfc20cd43b29a0903bcc03750eca20846cfa40d5c3b2980922fa483211140a088c060452038007e0c8) (a3aN a3aZ
 (a3aU 0x2cacf0e0ca686ec4d068b0e46c64a8284218034052110c0c08a2094038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLRRRR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x10ace40e6ac8e0ca90ac8c2eb30842c62824461530eca864210360254c3b29920835d08972f0ca64802fda4254c3b2a19082dc889350eca84603029824d43b2a1908374489405221140c02a4051038007e0c8) a3aZ)
 (a3aU 0xf00ac2700c48aaec88eac2f0c490ca48622461350cea08642b16084d433a82190ac342134ed0a82460b042854c3b2989202bea21530eca68420ae24854c3b2992082bc521241102c0289060448838007e0c8) (a3aN a3aZ
 (a3aU 0x10a48c6aee0ca8708c6e264902e2c62484a1221141090c02a089044c038007e009) a3aZ))
 (a3aU 0x10a9226ecf086ac8cae4ed070ca4268ca442620136cf00468a25fe104db3c101a2897f82156ed00486a289d1055bb41021a8a2742134ed08246a0624904d3b40a11a818922134cf08246a0554504d33c0a11a8155121530ec6a84206125054c3b29a108184921530eca468208923054c3b129a082248a152f0c8a64208899054bc32a1908222621084c02a1050448838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xc0ea8708f0a4ecaa2c70ecaac28422648601221140c02a088906044c038007e009) a3aZ)
 (a3aU 0xad0e8c08ea0690ce4af102e4aeb02c26446281530eca86402ee50154bc32118a8359105530ce82a460eda8154bb421a89036a885350ec84a260b59414d3b421a890310485803209090c0894062038007e0c8) (a3aN a3aZ
 (a3aU 0x12108ec64acaae8ca2e502e6cca8228466401084c02a409108a06084c038007e009) a3aZ)))
 (a3aU 0xad092108c6e8410eca702cef286c28f0664224a1530eca862406ae0254c3b2a19081ab80552ed0a864206a42254bb42a18901a9085530ce68a4026728254c339a281099ca0552d0e86a4026724254b43a1a81099c905350eca648205b1824d43b2990a016c60534f0c6a48205b1424d3c31a90a016c50552ed0648a204e12254bb41920a8138485411241120c0289038007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xcaf0e0c86a068eacce8c427033048e426824a1530cea84620fa4224d43b29a00941ac09530eca6840300a4254c3b29a100b8e889350eca68421051424d43b29a1083c2489805403211140a2064038007e0c8) a3aZ)
 (a3aU 0xe608ad00ca82cf30ae4d2c86e704e8244628a1530eca84602de6015cc33a92180b77405530cea64280b8c2154c3b2a0990372905530eca86240c714154c3b2a1890294485221140c02a0889064038007e0c8) (a3aN a3aZ
 (a3aU 0xea40ac708e0ca8a8d0e82b0e24c62c8244614052211110c0c02a4050838007e009) a3aZ))
 (a3aU 0xb02f2090ec70e0ca86cae64a90d2c64ae4862421530eca862409f60454c3b2a099027d809530eca864207bc2454c3b2a11881ef089530eca680249624454c3b298209258909730cea68402682245cc33a992009a0889530eca864209a98454c3b2a118826a609530eca864208e94454c3b2a118823a509530eca864205f92454c3b2a118817e489405221140c02a4038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x90eca0b0ce6eca86ca86ce86a8c6422442012091110a0a048c060254038007e009) a3aZ)
 (a3aU 0xe0ca60ca88ed3064b0e2c68d06e304428264a1530ec64a802f960154c3b192a00b95405530eca86420e422154c3b2a19082c060552f0c8a4620b014154c3b2a190830c485221141082c02a0891038007e0c8) (a3aN a3aZ
 (a3aU 0xe4a70cae8c0c8aa2ee8b2f08268226446c1241120c02a1090860454038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTLRRR : E19B.Tree :=
  a3aN a3aTLRRRL (a3aU 0xa0e50c728d0f28286b0ecca4930a2e6d284a246201570ce8a042637e0455c33a290098df809570ce8a420637e015d433aa01098df411750cea8402637d025d433aa10818df405530ce86a4204548454c33a19288115209530ce8642a04548154b43a1a90806d11152d0e864a201b44254b43a190a806d105530eca684202e24454c3b2992080b8909530eca642802e2414d3c3118aa00e089134f0c46a280382224d3c311aa080e0885350ec6a84202e1444d43b1a92080b8509350ec6a42802e14154bc3190aa00e049152f0c64a2803812254bc3192a080e0485082c02a4062038007e306) a3aTLRRRR

set_option maxRecDepth 100000 in
private def a3aTLRR : E19B.Tree :=
  a3aN a3aTLRRL (a3aU 0x10e84ac6b12ec28e0ca865092b502e486a522642c134d0e8042a6286084d343a100a98a181134d0e8420a6286024d343a010a989f42134d0e8402a627d044d343a1082989f409530eca864202742854c3b29a10809d091530eca648202742254c3b292188086a21530eca8462021a8454c3b2a1908086a09350eca642801fa484d43b2918a007e911350eca426801fa4254c3b2a109806c8a1530eca482601b22454c3b290a1806c889530eca486202698854c3b2a118809a611530eca86420269824d43b2990a0098521350eca46280261444d43b2909a0098509241102c0248438007e306) a3aTLRRR

set_option maxRecDepth 100000 in
private def a3aTLR : E19B.Tree :=
  a3aN a3aTLRL (a3aU 0x12c70ea80eb04c864286b530e8a72cc68f2eca5024201370eca8064216e044dc3b2a181085b809370eca8640216e014dc3b2a190805b80372f0c2a08640dd045cbc30aa01903740972f0c2a86040dd015cbc30aa19003740352cf0a684201642454b3c29920805908952cf0a642801642154b3c299082059083350ec2a0864063044d43b0aa019018c09350ec2a8604063014d43b0aa190018c03530cea684201428454c33a99208050a09530cea642801428154c33a99082050a0352f0ca864200d24454bc32a118803490952f0ca842600d24154bc32a1081834903530cea684200898454c33a99208022609530cea642800898154c33a9908202260352d0ea684201094454b43a9920804250952d0ea642801094154b43a9908204250334ed0a68420071244d3b429920801c48934ed0a64280071214d3b429908201c4832211408c038007e485) a3aTLRR

set_option maxRecDepth 100000 in
private def a3aTL : E19B.Tree :=
  a3aN a3aTLL (a3aU 0x100ca6f228526eca948a27530ed0ac624870e930ec44201370eca08642046084dc3b2a0190811811370eca86042046024dc3b2a1900811805370eca8642004600dd33c082a1900542174cf02a0864015045d33c0aa01900540974cf02a8604015015d33c0aa19000540352f0ca864200544854bc329a10801511152f0ca648200544254bc32990a001510552f0ca6420805440d4bb42a190800b0a152ed0a6842002c2454bb429920800b08952ed0a6428002c2154bb429908200b08334ed020a864013084d3b40a8219004c1134ed02a8064013024d3b40aa181004c0534ed02a864001300dcc3b2a1908014a21730eca68420052845cc3b299208014a09730eca64280052815cc3b299082014a0372cf0a8642002a285cb3c29a10800a89172cf0a6482002a225cb3c2990a000a88572cf0a6420802a20cdc3b2a190800c621370eca68420031844dc3b29920800c609370eca64280031814dc3b29908200c60356f0ca864200314855bc329a10800c51156f0ca648200314255bc32990a000c50556f0ca6420803140d4c3b2a19080164a1530eca684200592454c3b299208016489530eca642800592154c3b29908201648324094038007e644) a3aTLR

set_option maxRecDepth 100000 in
private def a3aTRLLLL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xb0c4e0ca0e906caecc2ea2a52c6826264481805211140c02a0892060438007e009) a3aZ)
 (a3aU 0x10cae0ca68a0d0e288ed0a904ca50e264284261530eca86420f9e0154c3b1a10a8394905530ce68a240e5a2154c3b1a90a02f4605530ec4a6280f214154c339a2890356485403211141088c08a2038007e0c8) a3aZ)
 (a3aU 0xd2708ae0e902aeb064c8aecca868c3250426420156d0e268a0499e0155b4389a290267803730eca468028fd015cc3b291a0823f403530eca468206442154c3b291a00991083530ec68a4029230154c3b1a2908248c03730eca8642073a215cc3b2a19009ce883570eca426809d14155c3b290982274503350eca842606d1214d43b2a10819b4483211120a0894064038007e1c7) (a3aN a3aZ
 (a3aU 0x108eca0ec6a8cf04a8cea8e6ac84642422601221111088a409046024c038007e009) a3aZ))
 (a3aU 0x10cea7280e8c4ae9270a484d0ca86b046c246220156ed046280a6f60155bb4118a281bd803730cea64802505015cc33a9920814140352cf0a268406cc2154b3c289a011b3083530eca8460258b0154c3b2a1188162c0372f0ca862406fa415cbc32a18811be903570eca286406d18155c3b28a1811b460372f0ca26480549215cbc3289902152483221140a4088851038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xa10c9442e72ececa86ea8a6e306c4a64822401750eca86402f56015d3c3292180ba940552d0e684a20e1c8154c33a921883cf105350ec4a6820ed42154b3c2918a0422484c02a089108c062054038007e0c8) a3aZ)
 (a3aU 0x10ac8e20caee0ca684b0c8ecb0f04c862448261530eca86240dfd0254c33aa118837d089530eca84602c924254bb429a1082ae889370cea48602dd9824d43b2a11882a6509805221140c02a4049038007e0c8) (a3aN a3aZ
 (a3aU 0xa4ea0e28e0ca8cb08d0e268e6d0c62846241809405221110c02a404c038007e009) a3aZ)))
 (a3aU 0x80a724f0ce72cb10eca86c864e904ad0a4c824220134f0c8a04262c6044d3c32290098b180934f0c8a42062c60154c3b2a01098b1411530eca840262c50254c3b2a10818b1405530ce42a86021c8454c3390a298087209530ce4286a021c814d343892a1808711134d0e248a6021c424d3438921a808710552f0c86a4202e24454bc32192880b890952f0c8642a02e2414d3c3118aa00b289134f0c46a2802ca224d3c311aa080b2885350ec68a4202e1844d43b1a12880b8609350ec6842a02e18154c3b190aa00b2491530ec64a2802c92254c3b192a080b2485082c02a4052038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xac46f0e708cae90c6a8cac243308a2824460136f0c8024a6fce084d3c32809a141142134f0ca82460a6c2854c3b298920408a21530eca86420c122854c3b2a11883684a1241102c0291060450838007e0c8) a3aZ)
 (a3aU 0x100eca680c8ac6eb0872f10ae4d04ca42426281730cea48602b7e015cc33a92180add40552ed0a64280b6c2154bc32a18902c6905350eca82640b41814d3c32a09182ce505241120c02a108c048838007e0c8) (a3aN a3aZ
 (a3aU 0xeb0c688f008ca6cea6e4d0e4c64246a2281221140c02a4090889060438007e009) a3aZ))
 (a3aU 0x8ea7304c4ec8cb302e6c28e48710c86e26a2401730ce8624a08b6045cc33a190a822d809750ec8604a260d045d43b219028983409530ce4682a05ec8454c33918a2817b20952d0e6482a050c4454b43990a2814310934f0c684a208aa244d3c31a290822a88952f0c8a64208394454bc322918820e50952f0c684a206112454bc31a2908184489084c02a4092060438007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10ec828ece0ca68b0cc47106ce442a46a281221141082c02a0891060438007e009) a3aZ)
 (a3aU 0xe850acae8d00ca86ae484e910a4e6264622c1730eca84602f06015cc3b2a1900acb405530cea84260c3c2154bc32a10983be905350eca82640ef1814d3c32a09902b6485221140c02a108c050838007e0c8) (a3aN a3aZ
 (a3aU 0xcb06eace0ca8704ac6d0f0c4ea8462242818034052090c0a2094051038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRLLLR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xc6e0a8ece08caead0c2844312e8248a64261803405211108c08a2064038007e009) a3aZ)
 (a3aU 0xa46912cef04c8aceac870e8ca6ea42622480136cf0024a68d6e1055b3c01920abed441530cea28460af4904d343a92188365141530ec846a20c62904d3c32118a836e8c1082c0290862051048438007e0c8) a3aZ)
 (a3aU 0x10c8e08aed0e0ca68e8ca30c48b2ae24c6422461530eca048269f48254c3b2810a1a7d20552ed0a028647c42254bb42809a11f108572f0ca408269f2425cbc32900a1a7c90572cf0a208647c2225cb3c2881a11f0885570eca048629518255c3b2811a0a5460536f0ca40862951424dbc32901a0a54505530eca648208b92254c3b2990a022e485803411140c20a4038007e1c7) (a3aN a3aZ
 (a3aU 0xb0ce60ce8e0ca86d04846cee68c2844622a1221141090c02a4090848438007e009) a3aZ))
 (a3aU 0x100ca8e0c86a06e90caa30c4ac4f10a62c2644281530eca8624080e0254c3b2a190820380552d0e8a46208044254b43a29098201105730eca8640266a825cc3b2a181099aa0572ed084a602672225cbb421281899c885530eca648206e18254c3b2990a01b860552f0ca648205314254bc32990a014c50534ed0864a20749224d3b42190a81d24854032110a0c1094038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe0c6a0ca808eac68ce4e6d0ce464286422a1403241104c04a088a051038007e009) a3aZ)
 (a3aU 0xead0810470e0ca868e2cb08c6c630e4622a841730cea68024eae0254bb4299208399089730eca48602e9a425cc33a9a100b5260972f0ca46802ab1425cc33a92180adc489405241120c02a108c038007e0c8) (a3aN a3aZ
 (a3aU 0x4ce0cac0af287050ea6e2cce25082a626481805221141090c02a4090838007e009) a3aZ)))
 (a3aU 0xc0ea270e0ca80b052e68a4cf12684d248ca6482621530eca826404bd0454c3b2a189012f409530eca864204bd0154c3b29a108105111530eca648204144254c3b2990a0105105530cea684204142454c33a99208105089530cea64280414215cc3b21a881126911730ec862a0449a425cc3b218829126905730ce86a20449a245cc33a18a81126889730ce8620a449a215d43b1aa08112c611750ec6a28044b1825d43b1a882112c605530eca864203b94454c3b2a11880ee509530eca842603b94154c33aa19080ee491530cea846203b92254c33aa10980ee485803220c20a4038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x10cef00c8a40906ace2cacae92aec4262842461530eca82406fb420cd43b11aa083fec03730ec2a480700280dcbc309a102aa288336f0c82a40703940cdc3b0a1182ad848384140521110892064038007e0c8) a3aZ)
 (a3aU 0x6b08ceeca8912ceb04ec8c6a6ec482446220152f0c68a420d1e0154bc31a29082eb40552ed08642a0ccc2154bc3229908344905530eca86420c19814d43b22989028c485241120c02a1088851038007e0c8) (a3aN a3aZ
 (a3aU 0xc20c6e8e0ca8c86e8704c250e6a648422a18054092410a0c0290861038007e009) a3aZ))
 (a3aU 0xf2802d0a610a48cae8cc250f30e8a8aec462426136cf002a4688d6104db3c08291a23582156cf020846a9851055b3c00a11aa61421350cea248604fc904d4338a921813f22152d0ea864208f45054b43a2990823d121530ec8a64205ca9054c3b2a1908172a2152f0c8246a09923054bc30a11a82648a1530ec8a46208819054c3b2a1188220621082c0291050848438007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x100eca86cace4a3086f1082ac8a4248462601221140c02a049088904c038007e009) a3aZ)
 (a3aU 0xeac0ec8a28ad26f0c6ea50a6d064c86482420152ed0a68402f542254c3b2a18903aac0972f0ca46802e824254c3b2a11883c2609530eca84620b794254bb4291a08388489803405221140a4089038007e0c8) (a3aN a3aZ
 (a3aU 0xc0a8e3124aeea8c68ec50c6a2ae664282401084c02a109048c06084a038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRLLL : E19B.Tree :=
  a3aN a3aTRLLLL (a3aU 0xed08a520c49270a692b0e3082eaec8470eac62240156d0e2460a82fe0255b43891a820bf80556d0e246a802fe00dcc338aa0190c1409730ce2a8604305015cc338aa1900c1403530eca648203344254c3b2990a00cd105530eca6420833440cd4339aa010872c09350ce6a84021cb014d4339aa108072c03530cea6842032a8254c33a9a0900caa05530cea6820432a80dcbb4291a0809688972ed0a4628025a215cbb429188209688336f0ca648201d1424dbc32990a007450536f0ca642081d140cd3b429a1080aa48934ed0a682402a9214d3b429a0810aa48322109094064038007e306) a3aTRLLLR

set_option maxRecDepth 100000 in
private def a3aTRLLRL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xecb040ca068cb04ec2ec524830e2864682a1803209140c08a1092060438007e009) a3aZ)
 (a3aU 0x80ae652d0cf0a72ca8f0464ca8a64c2422680136cf00846a2d761055b4381a128beb441350ce8426a0b1c904d343a1892834114152f0c86a420cf2904d3c32192883d08c1084c0291062050448838007e0c8) a3aZ)
 (a3aU 0xca900cae60af2650ca2c6f082eca6930428624152cf0a68042a0c2454b3c298210a83089530cea806427c30454c33aa18109f0c09730cea6840279a845cc33a992009e6a0972d0ea6840268a445cb43a992009a2909530cea684208a18454c33a9920822860952d0ea684208614454b43a9920821850934ed0a68402819244d3b4299200a064898054032211408c038007e1c7) (a3aN a3aZ
 (a3aU 0xf08ca104ae0ca8c50846ec8ec464626282a1403241104c04a089104a038007e009) a3aZ))
 (a3aU 0xd04e804b28f06e0ca8646b0c70c2ee2d02a6248134cf06824a07be044d33c1a10a81ef80934cf06824a07b5044d33c1a10a81ed40934ed06842a05f2844d3b41a092817ca0934cf08642a05a2444d33c21892816890952ed08642a051a2454bb4218928146889350ce6842a0679844d4339a092819e60934d0e8642a0661444d343a189281985092411050a0c0248438007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x1006eca8aec8e8a2ad028e4c8e4a424626c01241120c02a0889054048438007e009) a3aZ)
 (a3aU 0xe0ca8610c8ac52b0e230ce87108ce6642428a136d0e28a640e0e00dcc3b2a1908373403530ec42a680a9300d4c33a9a090338883350eca06842ca940cd433a82118b00483211109084a2094064038007e0c8) (a3aN a3aZ
 (a3aU 0xc8eacaa494730e6e2c8aceae2c426286401221141082c02a0891088438007e009) a3aZ)))
 (a3aU 0x10a0e6c80eca86ce947302468f08724d30c622442a1370eca86042496024dc3b2a1900925805370eca8642049600dcc3b2a181088d409730eca86402235015cc3b2a190808d403530eca846203fc4254c3b2a10980ff105530eca842063fc40d4c33a9a01088cc09530cea684022330154c33a9a10808cc03730cea486203fa225cc33a920980fe885730cea482063fa20d4c3b2a19080ce609530eca862403398154c3b2a18810ce603530eca846202214254c3b2a1098088505530eca8420622140dcc33a92188088489730cea48260221215cc33a920818884832110c0a2094038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x26cee50ace0c8a650cb0c652ce6b084a62281530eca4860304c424d43b2129883b9089730eca46802ffa425cc33a11a80b62889370ec64a821061824dc339922882b4489803405220c20a4051038007e0c8) a3aZ)
 (a3aU 0x6ed290a0eb0c30ca86702e68ac6ca842844201370ec6a8420a3600dd433a918a02b7403350cea24806bf480cd343a992082b6c0374d0ea42086bf240cdbb42a18812fa483141088a4088461052038007e0c8) (a3aN a3aZ
 (a3aU 0xe0ca8a4e0b06c4a2e508ecc2f046422c8861805211140c02a088a060438007e009) a3aZ))
 (a3aU 0x12f00ca648e4ac60ca90e28d02c4f08c6422684a1730cea6248089e045cc33a990a0227809750eca80462605045d43b2a1018981409530ce64a28064c8454c33990aa019320952d0e64a2804cc4454b43990aa013310934f0c684a208c2244d3c31a290823088934f0ca68420831444d3c329920820c50952f0c684a206292454bc31a290818a489084c02a2094064038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10e0ca866eac0c84e2b0ae48862e422846ac1241120c02a088906044c038007e009) a3aZ)
 (a3aU 0xe08acb0c9270926ec4ca8c68b246ae6424220136d0ea42680f3e00dcc3b2a09183bf403530eca42860b2300dcc3b2a009931488334f0ca02864cf940cd43b281218afc4832051090c0a4092061038007e0c8) (a3aN a3aZ
 (a3aU 0xa0c52708eecea8ce86a70a8ca70264282401084c02a049108c06084a038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRLLRR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xf2104ac68608d0aacd02e42e8c690e224864a156d0e08a642df6104db3c0929a03ef44134ed08264a0a5c904d343a918a038b141530ec86a420ca2904d3c3211a883868c1084c0291061052048838007e0c8) a3aZ)
 (a3aU 0xa0c69504e320e6ceca8a90f2ceb0722ac428624156f0ca682409b60255bc329a10826d805750eca862409b5025d43b2a190826d40534d0ea86240974824d343aa190825d205530cea682409744254c33a9a10825d105530eca862408342254c3b2a190820d08552f0ca486209ca2254bc3292098272885350eca846209c9224d43b2a1098272484c02a2094064051038007e1c7) (a3aN a3aZ
 (a3aU 0x10e0ca860c6ab0c4a2ea6e470e284228468c1241120c02a0889060451038007e009) a3aZ))
 (a3aU 0x10c0ea24e0c86a0a8cf0e4a8d0a8504e2c6842261530eca864028760254c3b2a1810a1d805530cea846207348254c33aa10981cd20534d0e8a462074c424d343a290981d310574f0c684a205b2425d3c31a10a816c90572ed0648a205aa225cbb41920a816a885370ce84a620851824dc33a1289821460556ed0a486208692255bb429209821a485403090c10a4052038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10cae08ca608eace4c6c308502ce2846426a1403205111088c04a4062038007e009) a3aZ)
 (a3aU 0xc6a50f0ec6a88af08a4d0c64e4cb028426201350eca08642c46084d43b282190bb3421350eca82460c5c2854c3b2a1098308a21530eca68420c124854c3b2a11882bc4a1241102c0289060450838007e0c8) (a3aN a3aZ
 (a3aU 0xc0cae9046ca90e6ad24e290826e628a42401841403205111088a2064038007e009) a3aZ)))
 (a3aU 0xa810ec60c8e30a5270ecc86ad0832a70842462e136cf062480a62e014db3c18922818b80372f0ca48602625015cbc3292188189403530eca6842061c8154c3b29a10098720352d0ea468024d30154b43a91a08134c03730eca8462055a215cc3b2a118095688356f0ca862405794155bc32a188115e50372cf0a84260549215cb3c2a10819524831090c0a1094062038007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xe70ca0ca8aed4925026e2cca84ea8682446201370eca8642108e00dcb3c298a1039340352ed0a26480e4b00d4c33a990a031460372d0ea46820c5140d4bb4290a18326483241111084a2094088838007e0c8) a3aZ)
 (a3aU 0xa08d06ec52f08ec8b068a86ca6aed024624201350eca06842a86084d43b281a10b6b421350ce8a2640c34284d43b298920308a21530eca86420ae22854c3b299208368521241102c0291060448838007e0c8) (a3aN a3aZ
 (a3aU 0x30c90e6ae0ca8cb0850eb0a46e468c24621405221111088c02a4054038007e009) a3aZ))
 (a3aU 0x108eace0c86b00c8e6a8ce70248c47302e24642a1530eca862409e60254c3b2a1908279805530ce864a208042254c33a190a8201085730ec6a842095a425cc3b1aa090256905730ec64a802672225cc3b19282099c885530eca648209a18254c3b2990a026860534f0c864a20909424d3c32190a8242505530eca648207312254c3b2990a01cc485403221110c10a4038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x106ee0ca8406caeead06c2a30ec4824a264814052111210c0c02a4060838007e009) a3aZ)
 (a3aU 0xace0c8a0ace70904c8aec308a30e46428246152d0ea68420f7c4454c3b29a0093daa1172cf0a68024eaa2454c33aa19083dc61152d0ea86420bc94454b3c2a19083c64918094052210c0c0294038007e0c8) (a3aN a3aZ
 (a3aU 0x808b0ec2ec70a84ea6682c6850e64ca2420180540321112108894064038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRLLR : E19B.Tree :=
  a3aN a3aTRLLRL (a3aU 0x8f2ac30ac0650f280d26b0ec728e46b0eca846242134ed08042a636e084d3b42100a98db81134ed08420a636e024d3b42010a990542134ed08402a6415044d3b421082990540952f0c8a64201e44854bc321a90807911152f0c864a201e44254c33a921880d2a21530cea8462034a8454c33aa19080d2a09530cea842601fa4854c33a9209807e911530cea428601fa4254c33aa109810a8a1530cea4826042a2454c33a90a1810a889530cea486203f18854c33aa11880fc611530cea864203f1824d433aa1098098521350cea48260261444d433a90a18098509241082c0248438007e306) a3aTRLLRR

set_option maxRecDepth 100000 in
private def a3aTRLL : E19B.Tree :=
  a3aN a3aTRLLL (a3aU 0xe93014a426c12ca48070eca490ea86ed28eca502642156f0ca286401260855bc32a099004981156f0ca862401260255bc32a1908049805750eca28640125085d43b2a0990049411750eca86240125025d43b2a190804940552cf042a8600ac8854b3c128a1802b21152cf04a82600ac8254b3c12a18802b20534ed042a8600ac484d3b4128a1802b11134ed04a82600ac424d3b412a18802b105530eca286400942854c3b2a0990025091530eca862400942254c3b2a190802508552f0ca8642019a4854bc329a10806691152f0ca6482019a4254bc32990a006690552ed0a8642016a2854bb429a10805a89152ed0a6482016a2254bb42990a005a885350eca86420199884d43b29a108066611350eca64820199824d43b2990a006660534cf0a86420169284d33c29a10805a49134cf0a64820169224d33c2990a005a484c02a4054038007e485) a3aTRLLR

set_option maxRecDepth 100000 in
private def a3aTRLRLL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xe0c6a50a90c8ecaa8cac3024e72282644601241102c02a1090462050838007e009) a3aZ)
 (a3aU 0xc068b302eaf0e8a6ce4ca30c46a8d04482620174cf04860a2fa6025cb3c192028af140952ed04268a0d248254b3c1892283bf109530eca86420f418254bc32a19083e0509084c02a049108c04a038007e0c8) a3aZ)
 (a3aU 0x6ecb443308eca90ecaa2d08e64b0486c4628201570cea6824068e0255c33a9a1081a3805570cea682407850255c33a9a1081e140534cf0a6824084c824d33c29a10821320534ed06482a062c424d3b419228818b10552f0c4862a06f42254bc3121a881bd085530cea684209ca2254c33a9a09027288534f0ca86420a01424d3c32a1890280504c02a409206104c038007e1c7) (a3aN a3aZ
 (a3aU 0xea704ceca8c4b06ac6c4b0864e286428201241102c02a2088861050438007e009) a3aZ))
 (a3aU 0x100e6c2acea72886f30a4ae6cca86b0c42482420136ed046280a756014dbb4118a281d5803730eca84602705015cc3b2a11881c140352f0ca864207444154bc32a19009d1103530cea648024f30154c33a9920813cc03730eca468206ca215cc3b291a009b2883730eca68420769815cc3b29a1009da60352d0ea264805412154b43a899021504832090c0a2094051038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xc900eca406c330aeca70ed2286f08a648a2241530eca86402ebb0154c3b109aa03e2905530ce246a80f8a214d43b190aa03b0605350ec462a80fb1414d433990aa03ec4858034092111410a0a0838007e0c8) a3aZ)
 (a3aU 0xe6b08ce29100ca86ce4b0ca6f04c22446a28172f0ca64802e26015cbc3291a00aad40552ed0a64280c842154bc32a1098384905350eca82640cb9814d3c32a09902ce485241120c02a108c050838007e0c8) (a3aN a3aZ
 (a3aU 0xc306e8ce0c6a90ce70c844f02ca468422a18034051090c0a1094062038007e009) a3aZ)))
 (a3aU 0x8106ceae0ca80ad24f06a870c82cf0826b2e42264152f0ca642804850854bc32918a012141152f0ca426804850254bc32a190090712152f0ca6840241c4454bc329920090710952cf0a8640224c2854b3c29a10089309152cf0a6480224c225cc3b2a081191ea21730eca2804647a845cc3b28821191ea0972cf0a86402442285cb3c29a10091089172cf0a64802442224dc3b2a08190f8621370eca280643e1844dc3b2882190f860956f0ca864023614855bc329a1008d851156f0ca648023614254c3b2a19080c24a1530eca684203092454c3b2992080c2489803240c0494038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xe90a2cf0c500ca68ecaeca8b2c47064286421730ec64a80300e0154c3b1a2908405405530eca64280a942154c3b2a1890344885350ec8a6240fd1414d43b2a1890306485241120c02a0891061038007e0c8) a3aZ)
 (a3aU 0x100ca8e0c84a0ac8eac2e702cb0e64c64226481530eca86420bce0254c33aa11882f120972f0ca46802b724254bb42992082ca889370eca48602bb1424d3b42a11882e64894051410a0c02a4061038007e0c8) (a3aN a3aZ
 (a3aU 0x1006ec8acacaf024a8ca8e508ec2428264601241120c02a0894089060438007e009) a3aZ))
 (a3aU 0xca2e4a9270ed0b52e68c68aec464e2d0486220156ed026840a88e0155bb409a12822380374cf062480a8c5015d33c18922823140334f0ca468025f3014d3c3291a0817cc0352f0ca842607d24154bc32a10819f4903530cea842605722154c33aa108195c883350eca62480619814d43b298902186603350cea84260559214d433aa10819564832111090c0a2054038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10c6848ece08ca6af10c27062ec24a26a4812111210c0c02a4090860438007e009) a3aZ)
 (a3aU 0x1008eae0ca688f0ac68b10ea46a6508642422c1530eca86420f1e0254bc32a118835d109730eca64802d4a825cbb42a1180aca88936f0ca46802bb1424dbb4291a00bc44894052410a0c0294061038007e0c8) (a3aN a3aZ
 (a3aU 0x10cae0ca860cf0a4c8e690d08e648642422a1403211109084c04a4052038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRLRLR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x91006ea8ce0c86b0e4b02ac650ce2246a4281350eca86402fbc4254c33a9a010bdcc09730eca46802f62825cc33aa11882ae889350eca68420e31424dc33aa1900b364898054032110c094062038007e0c8) a3aZ)
 (a3aU 0xca0cf08a500aec86eac68a26f087302c642824152ed08642a0a1c2154bb4219082a87083530ec8620a49e28154c3b218812a78a0352f0c8620a496a4154bc3218812a5a90352d0e8620a480a2154b43a18812a02883350ec8602a49e1814d43b218092a7860334f0c8602a4969414d3c3218092a5a50334d0e8602a4809214d343a18092a02483811409241120c2038007e1c7) (a3aN a3aZ
 (a3aU 0xa08530e6cf0c46ed0648ecaca862826a2401084c02a2094064051048838007e009) a3aZ))
 (a3aU 0x8e730ac050ceb30ca864ca48ce8708ace2462201370eca86204836014dc3b2a189020d803730eca68402555015cc3b29a10815540352cf0a2684055c2154b3c289a0115708352f0ca864025530154bc32a1908154c0372ed0a6284055a215cbb4298a01156883570eca268405618155c3b289a0115860336f0ca62840561414dbc3298a01158503221140a4091048838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x4ce0eca826d08e8c6a6aed0eac86a284240180340522114091088864038007e009) a3aZ)
 (a3aU 0xac6b0ec9308eca4c86aac42e30ec662842401530eca84620ebe0154bc318a12839e90552ed02684a0e7a2154c3b1920a82b2605530ec4286a0d694154c338921a835a4854112091410a0c02a1038007e0c8) (a3aN a3aZ
 (a3aU 0xc6e0ca0af27084ce2ad0e62506c842a264818052211110c0c02a4090838007e009) a3aZ)))
 (a3aU 0xd00b2e642a9052ee08ca70c8652530ec6eca82642174ed068420a4b6045d3b41a090292d80974ed068204a4b60155bb421908292d41156ed086240a4b50255bb421881292d405530ce86a42042c8454c33a1928810b209530ce8642a042c8154b43a1a90810b11152d0e864a2042c4254b43a190a810b10534f0c462a8040a844d3c311a8a0102a0934f0c46a82040a814d43b118aa0102911350ec46a28040a424d43b11aa0810290552f0c642a804098454bc31928a010260952f0c64a8204098154c3b190aa0102511530ec64a2804094254c3b192a08102505082c028c04a038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x108eace08c6a0c8aec8f0c2484f3026246426a1530ec8a64030860154c33aa10982f5085530ec4268a0fe24154c3b109a2834e885350ec2468a1039414d43b091a283ca485403211108c08a4062038007e0c8) a3aZ)
 (a3aU 0x10c8aa70e8ce0ca86d0a62d0f0ae2c26424481530eca86420d7e0154c3b2a190835d40552f0ca68240a724154bb42a189030e885350eca68420ba1814d33c2a189033a4852111410a0c02a4050838007e0c8) (a3aN a3aZ
 (a3aU 0xf00ca860ca850ca6ec86ed0648e2462482a1241102c029086045104a038007e009) a3aZ))
 (a3aU 0xe0ca8ad3086d0944272ea8e486cb0ea626242401370eca864029ce014dc3b2a1908273803730eca86402655015cc3b2a1908195403530eca486026630154c3b292188198c03530eca826409c22154c3b2a0981270883530eca824605d18154c3b2a090197460352f0ca824606f94154bc32a09019be50352ed0a642805592154bb4299082156483241109090a2094038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xead080ca808c70ec8e8e2d0e2c62642644a1221141090c02a0490864038007e009) a3aZ)
 (a3aU 0x10ae8cc02aee0ca690ae8904cb04c2e64248261530eca86240f750254bb429920837d089530eca84602f62825cc3b29a100b88909370eca68402cd1424d433aa19082e4489805221140c028c061038007e0c8) (a3aN a3aZ
 (a3aU 0xc0a70e4cc8eb06ca8f0826502ce8264a24018054032091110c0a2064038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRLRL : E19B.Tree :=
  a3aN a3aTRLRLL (a3aU 0x100ae84ce0a86c08ca70f02c8b0cea693062e264241530eca806423ce0454c3b2a18108f3809530eca864023ce0154bc329a1080f111152f0ca648203c44254bc32990a00f1105530eca684202842454c3b2992080a1089530eca64280284215cc3b2a19080e6a11730eca8462039a825cc3b2a10980e6a0572cf086a4201ea245cb3c21928807a88972cf08642a01ea214d43b1a29080ee611350ec684a203b9824d43b1a10a80ee60574f0ca68420379445d3c32992080de50974f0ca642803794154b43a9a1080b049152d0ea648202c12254b43a990a00b0485403220c2094038007e306) a3aTRLRLR

set_option maxRecDepth 100000 in
private def a3aTRLRRL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xcaea0c8e06aecf0a50e2d0a32e4482626481805409221140c02a0861038007e009) a3aZ)
 (a3aU 0xaec0eb068cc6f0a8c4a88270f04ec224684201350eca86402fac4254c3b29a010bc6c09730eca64802d52825cbb42921882cc88936f0ca64802d19424dbb4291a00b3648980540324109094062038007e0c8) a3aZ)
 (a3aU 0x810b24e6cace74312cac624e508e6ca84248260136ed0a802466a6044dbb42a08119a980936ed0a80264a25044dbb42a0819289409530ce28a4607dc8454c338a12981f720952d0e82a4607dc4454b43a092981f710952f0c684a208828454bc31a2908220a09530ec864a208824454c3b21a908220909350ec6482a06ba244d43b190a281ae889082c0264052048438007e1c7) (a3aN a3aZ
 (a3aU 0xa0ec9250690ceca6ac46a8eaec6262482401082c02a2094060851048438007e009) a3aZ))
 (a3aU 0x100eca86ae4cca652e3068e508ec304a8c248620152f0ca860247e60254bc32a18811f980572d0e8a420666d025cb43a2900999b40552cf0864a2065c2254b3c2190a8197085350eca862407da824d43b2a19081f6a05530eca862405b98254c3b2a190816e605530eca864206d94254c3b2a18901b6505530eca864204f92254c3b2a189013e485241102c029108a038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xa0d0e82cf0eca86ca482ac6e84a644286201221140c02a4090889048438007e009) a3aZ)
 (a3aU 0xe6ad00ca8c092a50f0e268c4e30e6c824246a152f0ca68420e860154bc329a10839940552ed0a86240e4a2154c3b29a10829c60552f0ca68420b694154bc329a1083204852411110a0c02a0894038007e0c8) (a3aN a3aZ
 (a3aU 0xeca0ca8c0f0a8708e46e2c502c84286264a1405221141090c02a4090838007e009) a3aZ)))
 (a3aU 0xe0ca8c7152a84e8b44730284caace30ec846642201370eca860424ae024dc3b2a190092b805370eca864204ae00dd33c09282190d40974cf024a806435015d33c092a1810d40334cf028a064243024d33c0a2981090c0534cf028a64024300d4bc3291a080e890952f0ca462803a24154bc32918820e890352ed0a648203fa2254bb42990a00fe88552ed0a642083fa20cd433a91a080a6609350cea46280299814d433a918820a660334f0ca468202d1424d3c32918a00b450534f0ca462082d140cd3b4291a080c848934ed0a46280321214d3b42918820c8483221141090a4038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x6ce28caf0e0ca86e8c50c6ab250ec4a826421530eca8642107e00d4c3b292009b9908372f0ca84206e6220d4c3b29a0093f660372f0ca86204fd940d4c3b2a1881322483405211140c08a4092038007e0c8) a3aZ)
 (a3aU 0xe10ca86810ac4c6f0a8cee86cf0648426224a1370eca64280c7600dcc3b29a10831f403530eca42608cac40d4c339a1288292c03730cea46208be220d5c33a8109a3024832090a0a4091060454038007e0c8) (a3aN a3aZ
 (a3aU 0xace0ea8c0708ec24ea4eb02b1282864462c1803241105090c04a2050838007e009) a3aZ))
 (a3aU 0xc10a64ee0ca808b0e6ec2a68b0d22c6ae2846241530eca846209550454c3b2a190825540934f0ca684028e4444d3c3299200a39109530cea8640260c2454c33aa1180983089730eca8640293a445cc3b2a1180a4e909750eca86420862245d43b2a1188218889570eca684209498455c3b299208252609570eca684205292455c3b29920814a489803220c04a4054038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x100ca70aee0c8a50a6c6cae6c4ea8426242818032050c0c04a0891052038007e009) a3aZ)
 (a3aU 0x6eb052c2e8caad0e470c82e4c6c4a8426820156cf00468a2d1e1055b3c091a282ed44134ed08246a0adc904d343a109a830b14152f0ca64820f423054c3b2299083d2641084c02a2090451048838007e0c8) (a3aN a3aZ
 (a3aU 0x106eac02ee0ca86f0a6d0a504c2e84246a281803221140c04a108c060838007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRLRRR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xec2aeb06c8e0ca8cb0924ad2846d046824621350eca6824101e0254c3b2a190837108952f0ca864210124254bc329a1082ea889370eca64803009824d43b2a1908346489405221110c02a4054038007e0c8) a3aZ)
 (a3aU 0xc0e2a0a8e50e0ca6a8d10ac86d084e84626421530ec64a820ad60154c3b2a19082b320572f0c6248a0a82415cbb418a1282a088534f0c826a40a89414d3b420a9902a2485421111088c02a2064038007e0c8) (a3aN a3aZ
 (a3aU 0xe90ca0ca8c72a50e8ece84aaec8462624201221109084a109028c064038007e009) a3aZ))
 (a3aU 0xe0ac492710c8a86b0ec4ce90ea46eca482462201730ce64802a856025cc33992082a15805750eca680245b5025d43b29a08116d405350ce426a80774824d433909a281dd20534d0e426a804ec424d343909a2813b10534f0c6842a0882224d3c31a128822088552f0c8a46208294254bc322909820a50552f0c6842a05c92254bc31a1288172485082c02a4092061038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10e0ca8608ac0ca90e6868eaa68e2462442c1241102c029108a060448838007e009) a3aZ)
 (a3aU 0x100c4ae0ca688b0ec704b06ae44708e682422c1530eca86420ee60154bc32118a8357105730eca28640d328154bb421a8902a0885350ec84a260b61414d3b421a8903b2485403209090c0894062038007e0c8) (a3aN a3aZ
 (a3aU 0xc4e0ca868ed070a4a508f0ea466a82422c1805403209090c0894062038007e009) a3aZ)))
 (a3aU 0xa0d02c80470f2ae708d246f106ad2eca8846242134ed0a8026469e044d3b42a08191a780934ed0a80264695044d3b42a08191a5409530cea8624059a8454c33aa0990166a0952d0e8a624059a4454b43a2899016690952ed0a862404da2454bb42a0990136889350cea86240659844d433aa099019660934d0e8a6240659444d343a28990196509241121082c0248438007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xcaee0c8a810ca6ead0f02ac44f22a862484261530ce864a20f9c2254bc3219280c1c909530ec8a4602e922254c3b219280c2060934f0c864a030494254c3b2992083cc489805403221110c10a4038007e0c8) a3aZ)
 (a3aU 0x6c2af0eca8a930ece42cac6906e4a8446220152f0ca86420dd60154bc32a19082a740552ed0a62480cec2154bc32a1098372905530eca84620c798154c3b2a1188290485241120c02a1088854038007e0c8) (a3aN a3aZ
 (a3aU 0xc0ea20caa9270e6b030e65064ea6484822c1803221140c04a1088864038007e009) a3aZ))
 (a3aU 0x1128a6ec0ae6c4e0ca90c6aaf08330ce264228641530eca842069560154c3b2a1098255803530eca820648e44154c3b2a0811a39103530cea8206463c2154c33aa081198f08374f0ca6028491a415d3c3298092246903750eca6028471a215d43b2980921c6883370eca820649e9814dc3b2a0811a7a603370cea82064819214dc33aa0811a06483411220c08a4054038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x108eca0eca86a306eea9068eca6864242c401241121090a049086024c038007e009) a3aZ)
 (a3aU 0xeca8e4c2c6852f0ea6d0684ac50a8642a8201530eca68420e8d0154bb41a10a839d085730ec826a40f8a4154c3b2a19083b660552f0ca86240d994154c33a990a02d8485803209140c08a108a038007e0c8) (a3aN a3aZ
 (a3aU 0xed0a40ca804eacc2e46ec8f30262686428a1403211120c20a0894060438007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRLRR : E19B.Tree :=
  a3aN a3aTRLRRL (a3aU 0xf00d2286a108ca4a06c8eaed0704f28e86ac426421570ce8264a03660855c33a189280d9811570ce8642a03660255c33a09928113421570ce8624a044d0455c33a190a8113409350ce6842a038c884d4339920a80e3211350ce6428a038c8254b3c1a10a806b12152cf06482a01ac4454b3c190a2806b109530ec8a64202ba4854c3b21a9080ae911530ec864a202ba424d3c3192a080dc8a134f0c6a4820372244d3c31aa1080dc889350eca86420301484d43b29a1080c0511350eca648203014254bc3192a0810e4a152f0c6a48204392454bc31aa10810e489084c02a0464038007e306) a3aTRLRRR

set_option maxRecDepth 100000 in
private def a3aTRLR : E19B.Tree :=
  a3aN a3aTRLRL (a3aU 0xb0046ce04c86f30e0ca86c48b102aece902a282461350ce8264a0256084d433a18928095811350ce8642a0256024d433a09928093421350ce8624a024d044d433a190a8093409530eca864202442854c3b29a108091091530eca648202442254c3b2190a808ea21530ec8462a023a8454c3b2109a808ea0952f0c8642a020a4854bc32118a808291152f0c8426a020a424d3c32190a806a8a134f0c8462a01aa244d3c32109a806a889350ec8642a0231884d43b2118a808c611350ec8426a0231824d3c32190a808a52134f0c8462a0229444d3c32109a808a509241104c0248438007e306) a3aTRLRR

set_option maxRecDepth 100000 in
private def a3aTRL : E19B.Tree :=
  a3aN a3aTRLL (a3aU 0x1008ca6eceb47248704e8d2ae4b08a268cd30e2624201350eca0642815e084d43b29810a057811350eca6402815e024d43b299082057805530eca0642815d0854c3b29810a057411530eca6402815d0254c3b29908205740552ed08a64200f42854bb421a90803d09152ed0864a200f42254bb42190a803d08534d0ea2864013a884d343aa099004ea1134d0ea8624013a824d343aa190804ea05350cea286400c2484d433aa0990030911350cea862400c2424d433aa1908030905350eca2864006a284d43b2a099001a891350eca8624006a224d43b2a190801a88552d0ea286401398854b43aa099004e61152d0ea862401398254b43aa190804e605530cea286400c14854c33aa0990030511530cea862400c14254c33aa1908030505530eca286400692854c3b2a099001a491530eca862400692254c3b2a190801a485241102c0238007e485) a3aTRLR

set_option maxRecDepth 100000 in
private def a3aTRRLLL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xec6aae46e0ca8a2e6b0d2902c64822c8641405211120c02a0894064038007e009) a3aZ)
 (a3aU 0xc872b04ead0b2e68c2ea6e2d04c8a2248640172ed0a46280fa6025d3b429a010aef40952ed06428a0e2c8254b3c189228345109530eca86420f398254bc32a19083ba509084c02a109408a04c038007e0c8) a3aZ)
 (a3aU 0xeac50e0ca8048b06d2b0e290d2b24ce306822461530eca8604296d0254c3b2a1900a5b405530ce684a206942254c339a10a81a5085530eca648209fa4254c3b2990a027e905530ec6a48207e22254c3b1a90a01f8885350ec864a20931824d43b2190a824c605530eca648209094254c3b2990a0242505350ce864a206e1224d433a190a81b8485803211120c10a4038007e1c7) (a3aN a3aZ
 (a3aU 0x4c8e30eca8b0ecca4826ce86506a6422801241102c029108a060450838007e009) a3aZ))
 (a3aU 0xe610ca810ca86eb30824ea6270ca6e50c4242c8156cf024680a7660155b3c091a281d980372d0ea64802515015cb43a9920814540352f0ca4682075c2154bc3291a009d708352f0c68a4025830154bc31a2908160c03730eca6824073a815cc3b29a0811cea0352f0ca846206d14154bc32a11809b4503750eca68420541215d43b29a10095048322111094088864038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xc8e0ea6d08e8cb064c8a862c7304e2246a4201530eca86204fc420d4c3b2a1908406c03730eca4602902a80d4c3b29a0092ec88336f0ca6420902940cd3c32a18812ec48380940521112094064038007e0c8) a3aZ)
 (a3aU 0xa8c2712ee8ac04ecce50b0ae2b08c4624826156cf00468a2dd61055b3c091a282a9441530ce8642a0b3c9054b43a1892831d14152f0ca46820e0a3054bc31a290833c641084c02a2091050448838007e0c8) (a3aN a3aZ
 (a3aU 0xed08a62900ca86eac6e4b0246e4246ca281221140c02a109088c060438007e009) a3aZ)))
 (a3aU 0xcea0685306e104a920ca832ed044d02aa6ce22648136cf00648a23ee104db3c1812288fb82136cf06408a23ee044db3c18822911f44136cf02608a447d084db3c081a2911f41134ed08426a022c904d3b41209a808b22134ed04286a022c844d33c2109a80e514134cf04826a0394484d33c10a1a80e5111530ec6a84202ea9054c3b29a1080baa21530eca864202ea8454c3b1aa1080dc941530eca684203724854c3b2a19080dc911530ec6a84204723054c3b29a10811c8a1530eca864204722454c3b2a190810c641530ec8a64204318854c3b21a90810c611084c0250448838007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xec8b008c6b0e0ca9084cec2843126e264426a1530eca8642104e014d3c312289835908552f0ca26840fe24154bc31928a029e885350ec28a461041814d3c31928a036a485403209110c08a4052038007e0c8) a3aZ)
 (a3aU 0x100eca680ca8ac8e30d0e3064af0c4a4246268172ed0a48602bb6015cbb4292180aeb40552ed0a62480ba42154bc32a19082e0905530eca86420b418154c3b2a11882b6505241120c02a088904c038007e0c8) (a3aN a3aZ
 (a3aU 0x10e0ca86c80b0c84e306eca24f0c422a46681241120c02a0491088861038007e009) a3aZ))
 (a3aU 0x100c8ae280ae6ce0ca90ca84d230ee904a6442261530eca864028be0154c3b2a190822f803530eca602845fc8154c3b29809217f20352cf0a602847ac2154b3c2980921eb08372f0ca620845fa415cbc329881217e90372ed0a620847aa215cbb42988121ea883370eca602848b1814dc3b29809222c60356f0ca620848b14155bc329881222c503409140c10a404a038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe0ac8d290e0c8a4b0caec650e6a462624281403241084c04a0891052038007e009) a3aZ)
 (a3aU 0xc04f0a8b08f0eca868c4aa48d086ce26462201730eca48602f16015cc3b29a100b35405530eca84260cec2154c3b2a09182e0885530eca84620ef18154bc32a190832e505221140c02a109084c038007e0c8) (a3aN a3aZ
 (a3aU 0xca08e4cecb06906ac6e910ec6a64822a241803405221110a089404c038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRRLLR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x6c832af0ea8ceb0c46b0904c6ae2c4426280156cf06842a0de60255b3c1a10a838f40952ed04268a0cbc8254b3c109a2831f10952f0ca84620e0a424d43b2291883e0609084c02a108c05044a038007e0c8) a3aZ)
 (a3aU 0x80e6b4250d2ead0eca8926ad04a90682c6244201570eca8624079e0255c3b2a19081e7805750cea6824079d025d433a9a1081e740552d0e6a82408cc8254b439aa10823320552ed04682a07544254bb411a2881d510534f0c4862a0754224d3c3121a881d5085530eca84620a024254c3b2a1098280905350cea48620a01224d433a92098280484c02a108c062054038007e1c7) (a3aN a3aZ
 (a3aU 0x1084ae06e0eca68eca6c9030ec6ac2648a241803221140c04a4091048838007e009) a3aZ))
 (a3aU 0xc0a90e272eb090ea86cc4e8642b0cc68a442620174ed06048a281e085d3b4190228a0781172cf08046a2525085cb3c2101a8949411530ce6824a07048854c3398a1281c121152d0e6824a058c4854b4398a12816311152f0c6a48208222854bc3192a0820889152f0c86a4207c98854bc32299081f2611530ec86a4207614854c3b2299081d8511084c02a4090448838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10c2aca4ee0ca86ead0ca850ae66482864212411110a0c02a0490860838007e009) a3aZ)
 (a3aU 0xecae0ca8c0b30864a2f08b04c90c2e68242461530eca86402eb50154bc32990a039c90552ed06a4280e72214d43b1920a82b060534f0ca64280d59414d3b41a90a03564858032091410a0c08a1038007e0c8) (a3aN a3aZ
 (a3aU 0xca0ca08ceb04ce822e6d0508e68264642a1803405241108c08a2089038007e009) a3aZ)))
 (a3aU 0x10c924ea0c8a6f25146ae82870ceca8a4f226264201370eca860424c6024dc3b2a1900931805370eca864204c600dcc3b29a0108e5409730eca68402395015cc3b29a1080e540352f0ca486203a42254bc32920980e908552f0ca482063a420d4bc32a18108e4c0952f0ca864023930154bc32a19080e4c03730eca846203a2225cc3b2a10980e8885730eca842063a220d4c3b2a19080ec609530eca862403b18154c3b2a18810ec60372f0ca684203b1425cbc329a0900ec50572f0ca682043b140d4c3b2a19080a8489530eca862402a12154c3b2a18810a8483221140a4091038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xecb25068eac20c8a8af032904caec2648246156ed064a803006015d3b411a280c01405530ce4286a10248154b43a190a82d3105530ec8a2640dba414d43b2a189036e505082c02a088a06104c038007e0c8) a3aZ)
 (a3aU 0xf00c62a0ca868b2ec90e24cf106e4c484622a1530eca84602d560154c3b2a1908353405530cea64280b242154c3b2a1890340905350eca84260c29414d43b2a1098294485221140c02a4089060838007e0c8) (a3aN a3aZ
 (a3aU 0xc090a6e8e8b0ec6a8cec64650ce4246a2201241102c02a2090488861038007e009) a3aZ))
 (a3aU 0xe64d30a0ca80ed12a846e2c84d12902e682246a152f0ca860429b60254bc32a1900a6d80552f0ca682049650254bc329a009259405530eca648206642254c3b2990a019908552f0ca846206522254bc32a1098194885530eca864209298254c3b2a189024a60552f0ca864208d94254bc32a1890236505530eca864205512254c3b2a1890154485241120c02a1094038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe0c8a0ca802ceaec68e6c448f0c4266428a14052210c0c02a1090854038007e009) a3aZ)
 (a3aU 0xc0e82af090e0ca868ec4c708a904ec4a626421530eca86420f6e00d4bc329180a3a710372ed0a64208e9a20d4c3b2a18813d6603530eca86024b2940dcc33a9a0812ca4834052110c0c08a2094038007e0c8) (a3aN a3aZ
 (a3aU 0xeca0ca0c8b3064e8c290e6304ec8426264a1803209111084c04a2094038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRRLL : E19B.Tree :=
  a3aN a3aTRRLLL (a3aU 0x130e0c864aa0c86e0a4ce902ac6e430d06ec422468156f0ca2648030e0855bc32989200c381156f0ca6428030e025d43b2899200c3421750eca6248030d045d43b2990a00c3409530ce6a42801cc8854c339928a0073211530ce642a801cc824d3439a90a007312134d0e64a2801cc444d343990aa007310952f0ca864203424854bc329a1080d091152f0ca64820342424d3c3192a080c68a134f0c6a482031a244d3c31aa1080c6889350eca86420341884d43b29a1080d0611350eca648203418254c3b192a080c64a1530ec6a48203192454c3b1aa1080c6489084c02a4054038007e306) a3aTRRLLR

set_option maxRecDepth 100000 in
private def a3aTRRLRL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x2cf06aece0c8a70acd0650e4d2a846a42281803405221140a4090861038007e009) a3aZ)
 (a3aU 0xb100aec68e08c4a90af0a2c9042ec2648426134f0ca84620fb44154c3b11aa00b60c05730ec824a60f2a815cbb40a19282c2885370ec2648a0d09414dc3389229831248580344121108894062038007e0c8) a3aZ)
 (a3aU 0xc0a906ee4b30908eca6ca8ca68330e2c62426401350ec68a0249a6024d43b1a2881269805530ec6a80249a50254c3b1aa081269405530ce864a2053c2254c33a190a814f085350eca462808f2424d43b291a0823c905350eca46280772224d43b291a081dc885530eca642808f14254c3b29920823c505530eca642807712254c3b2992081dc485241102c02a2061038007e1c7) (a3aN a3aZ
 (a3aU 0xe0ca8ca706ae9250ca8c8ea6ec4642428201241121088a109048c060238007e009) a3aZ))
 (a3aU 0x100ea6e0c86a0cb086ea490cf028b0c42e4282461530eca846207c60454c3b2a19081f180952d0ea684207bc4454b43a992081ef109530eca680247928454c3b2982091e4a0952ed0a864206822454bb42a11881a0889530cea864207a98454c33aa11881ea60952d0ea864205214454b43aa118814850952cf0a864207212454b3c2a11881c84894052210c0c0294038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xc08a6f090aeae8cca864d0eec4a424266201221140c02a0489064048838007e009) a3aZ)
 (a3aU 0x10a8c6ecaca8e4752ae508e2d0e2c624286401730eca86420e6e015cbc3291a00b9940552cf0a64280e4c2154c3b2a190834060552f0ca86420d214154c3b2a1908298485221140c02a4090889038007e0c8) (a3aN a3aZ
 (a3aU 0xeca0ca8e0ca904830cc8e70e6242648642a1403209111084c04a2094038007e009) a3aZ)))
 (a3aU 0x80e4b0ce0ca80ec702b30864d04c689264306242a1530eca826403cd0454c3b2a18900f3409530eca864203cd0154bc329a10812311152f0ca6482048c4254bc32990a0123105530eca6842027c2454c3b29920809f089530eca6428027c215cc3b29a081126a11730eca6280449a825cc3b298821126a0572cf086a42046a245cb3c21928811a88972cf08642a046a214dc3b1aa0810ea611370ec6a28043a9824dc3b1a88210ea60556f0c86a4203794455bc32192880de50956f0c8642a0379414d33c21a9080b049134cf0864a202c1224d33c2190a80b0485803220c2094038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x4b0ce0cae2e0c8ab0c4f0a6ce6253086246281350eca6840301c4454c33aa188138109174f0ca68043032445d43b29a010bc6891570eca682410698455c3b29a0902f2491803409220c04a4054038007e0c8) a3aZ)
 (a3aU 0x80b06ced0af0eca866c8ac4a908e464242620152f0ca86402c960154bc329a100b2340552f0ca84260c842154bc32a1098298885350eca82640c79814d3c32a118831c505241120c02a1094048838007e0c8) (a3aN a3aZ
 (a3aU 0x10ae680a8e08ca6eca70ca4d046ec42462281803221140c04a4088861038007e009) a3aZ))
 (a3aU 0xeb0c84c68b0f00ca86e6ace30b1224ce2624481530eca8624091e0254c3b2a1908247805530eca862408ed0254c3b2a190823b405530eca648205a42254c3b2990a016908552f0ca8462092a4254bc32a109824a905530eca8462058a2254c3b2a1098162885350eca846208f9824d43b2a109823e60534f0ca864205e1224d3c32a1890178485221140c02a4051038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe0ca80ca66b04ec8ae90ea508e66428422c12411030a0c02a0891060438007e009) a3aZ)
 (a3aU 0xace92506ea8cec904308a28ac6ca82264640174d0e248a60f06105d34381a290acd441350ce8246a0a349054b43a909a033114152f0c864a20f3a3054bc31aa1083b4641084c02a0892051048838007e0c8) (a3aN a3aZ
 (a3aU 0xc0eca8e692430cca86a2ed06ca46a48224018054032091110c0a2094038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRRLRR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xa4cf0092ec6e0ca906c8270e730e2c628244a1530ec64a820ffe0154c3b2a190835b08572f0c28a460fe2415cc3b2091a82d6885350ec826a41001814d3c310a9a0342485421211108c02a2054038007e0c8) a3aZ)
 (a3aU 0xea308cce8b00ca86aec6304eb0c4e4642628152ed0a64820abe0154bb42992082ad40552ed0a84260aac2154c3b2a1890298905350eca84620a51814d3c32a0990290505221140c02a4089048838007e0c8) (a3aN a3aZ
 (a3aU 0xc0a8ea6f0e0ca90c8aa4ecf04c8642428261405221108c02a109404c038007e009) a3aZ))
 (a3aU 0xf28ac0c92b064eb064c8ca8648eb06c4e462220156ed026840a8460155bb409a12821180374cf042860a85d015d33c10a1a821740334f0ca486025a3014d3c3292188168c0352f0ca8246073a4154bc32a09019ce90352ed0a642805722154bb429908215c883350eca624805d1814d43b29890217460334ed0a642806c9214d3b42990821b2483241109090a2054038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xeaca8ed0c6b0eca482508f0eca22864462018054091410a0c02a0861038007e009) a3aZ)
 (a3aU 0xe810c4a10ca86ca4f0eaceca4b046e62422681370eca64280c2e00dcc33a9a1082d1403530cea42806c0420d4c3b1a1288306c0374f0ca06248c6a40cdc33a8811a2fc483209120a4089060454038007e0c8) (a3aN a3aZ
 (a3aU 0x124d0e86ad04eace8ac4a8ee8a6286226401084c02a4090862051048838007e009) a3aZ)))
 (a3aU 0xe80b0c410ca8626d2b0e8e6ce930f0c4826424a156cf024680a6160155b3c091a2818580372d0e64a8024cd015cb43992a0813340352cf0a268405742154b3c289a0115d08352f0ca864025e30154bc32a1908178c03730eca84260642815cc3b2a1081990a0372f0ca64820561415cbc329920095850336f0ca26840549214dbc3289a0115248322114091088864038007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x108aec2e470ac0ca86ea906f30e62a642842c1370ec642a80fd600dd3c328a1903fb40352f0ca84026c6c20cd43b2a09183fac03730eca48206c6a20cdc3b28821932a483241120a1094060450838007e0c8) a3aZ)
 (a3aU 0xe0c8ad12a62a930e46ca826eccea646424820136d0ea82640db600dcc3b2a0918341403530eca42860a7300d4c33a98120b1488352f0ca42860c6940cd433a809a12f8483241109084a2094061038007e0c8) (a3aN a3aZ
 (a3aU 0x10c8e20c8e0ca86eac6b04d0e42aa46426281805221140c0291088864038007e009) a3aZ))
 (a3aU 0xae40c69126d0e520a8c2cf2908306ef0422846a156cf0048a6294e1055b3c102298a5382136cf0246a809ed104db3c109aa027b42134ed08246a064c904d3b40a11a819322134cf08246a0924504d33c0a11a824912134f0c648a2084a904d3c311a288212a2152f0c648a209725054bc311a28825c921350ec648a20811904d43b11a288204621084c0288850849038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10cae08ca602aed0cb0c6a44eb0c842642681403209111084c04a4062038007e009) a3aZ)
 (a3aU 0x10aec80eca86e47302cac326b1086ca6424280136d0e2486a0f8600dcc3b1a289038b403530eca42860b8b00dcc3b292018b3888352f0ca42860cf940cd43b280a193024832051090c0a1092064038007e0c8) (a3aN a3aZ
 (a3aU 0xe50a8c6eca0ca8a2e90b22b0e86228446c1221140c02a1090860451038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRRLR : E19B.Tree :=
  a3aN a3aTRRLRL (a3aU 0x100eca86a0e84cd07452e28a2f0e4c6b2b0c4426281370eca86042426024dc3b2a1900909805370eca8642042600dcc33a9a010877409730cea684021dd015cc33a9a108077403530cea684203a42254c33a9a0900e9085530cea682043a420d4c3b2a181088ac09530eca8640222b0154c3b2a190808ac0372f0ca864203fa425cbc32a18900fe90572f0ca862043fa40dcc33a9a1080b6609730cea682402d9815cc33a9a0810b660372f0ca648201c1425cbc32990a007050572f0ca642081c140dcc33a92188080489730cea48260201215cc33a92081880483241120a108c038007e306) a3aTRRLRR

set_option maxRecDepth 100000 in
private def a3aTRRL : E19B.Tree :=
  a3aN a3aTRRLL (a3aU 0x100eca82ceb486524834b30e6eca93026b0c692464201370eca8064219e044dc3b2a1810867809370eca8640219e014dc3b2a190806780374cf0240a86115045d33c09282184540974cf024a806115015d33c092a18045403530eca864201642454c3b2a1188059089530eca842601642154c3b2a108185908334d0e2a08640cb044d3438aa019032c0934d0e2a86040cb014d3438aa190032c0372f0ca68420192445cbc329920806490972f0ca64280192415cbc3299082064903730cea684200d2245cc33a99208034889730cea642800d2215cc33a99082034883350eca68420171844d43b29920805c609350eca64280171814d43b29908205c60334f0ca684200b9444d3c329920802e50934f0ca642800b9414d3c329908202e503350cea68420099244d433a99208026489350cea64280099214d433a99082026483221140a4038007e485) a3aTRRLR

set_option maxRecDepth 100000 in
private def a3aTRRRLL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x2ce0c870e0ca906c864ecf25086a648422a1809405221140c02a4051038007e009) a3aZ)
 (a3aU 0x130e0ca84606ae8e2cc8b10c630ce6a24286a4156f0ca68240c96025d43b2a1890325409350ce624a80a4c8254b43990aa029310934f0ca68420ca22254c3b2a1908328489084c02a2094064051038007e0c8) a3aZ)
 (a3aU 0xc090ae652e6a85134cb02ca6c2ea4e84c224860136cf06048a27be084db3c1902289ef81136cf06408a2a0d084db3c181228a83411350ce4826a077c884d43390a1a81df21134d0e6824a0654484d34398a12819511152f0c86a42088a8854bc3229908222a11530ec86a4208424854c3b22990821091134f0c684a20822284d3c3192288208891084c0264050448838007e1c7) (a3aN a3aZ
 (a3aU 0xc0ae8a90e870ecaa4ce8cb0c4e8246462201221141082c02a0891048438007e009) a3aZ))
 (a3aU 0xea1084c0ca8047308ecc4eae2cb0ad02e2626481530eca8604279e0254c3b2a19009e7805530cea682047950254c33a9a0091e5405530cea6482067c2254c33a990a019f085530eca8462077a4254c3b2a10981de905530eca864207898254c3b2a18901e2605530eca864207014254c3b2a18901c0505530eca864204f12254c3b2a189013c485221140c02a108c038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10e0ca8608ca0ca8e2cb0c6ea2ec422466481221140c0291088861048438007e009) a3aZ)
 (a3aU 0xed0a48eca908b26c8a2c8c6b042ae62246401730ec64a802e36015cc3b192a00ae5405530cea64280ccc2154bc322989038a905530eca86420cc1814d3c322989028e485241120c02a0889051038007e0c8) (a3aN a3aZ
 (a3aU 0xe306e8ce0ca690c84e86c4d0e2a468242a18034052210c0a1090854038007e009) a3aZ)))
 (a3aU 0x10048ecae8352ca72c8b064a50cc6e870ea9262420156cf02640a843e0255b3c09928210f80556cf0264a8043e00dd3b409182a10f40974ed0246a0843d015d3b4091aa010f403530eca864203342254c3b2a18900cd085530eca8620433420d4c3b1aa0108d6c09530ec6a840235b0154c3b1aa1080d6c03530eca864204028254c3b2a1890100a05530eca8620440280d4c3b29a108084889530eca682402122154c3b29a08108488334f0ca68420401424d3c329a09010050534f0ca6820440140cd3c32a190808448934f0ca86240211214d3c32a188108448321112094064038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xe0ca80650aca2e70a5050c6f0e52ca46282c81530ec8a640305e0154c33aa10982b1085730ec4286a0fca415cc3390a1a834c885350ec26a481041414d43b09a9203b6485403209110c08a4062038007e0c8) a3aZ)
 (a3aU 0x100ca8e08c4a0c8aeea6cb02c702ea424662481530ec8a6402bde0154c33aa18902f520552f0c68a240b5a4154bb41a28902c488534f0c86a240b61414d3b421a8902c2485403109090c08a4062038007e0c8) (a3aN a3aZ
 (a3aU 0xe70ac0ca8c0ae68d06490ef0c488424622a1411209140c02a108a060438007e009) a3aZ))
 (a3aU 0xe08ca6a95302cd04b2e8c86eea826eca4462420156cf026480a8ae0155b3c09922822b80374ed024680a8ad015d3b4091a2822b403530ec4a86025db0154c3b12a188176c03530eca462806428154c3b291882190a0352f0ca6428075a2154bc32990821d688334f0ca64280641414d3c3299082190503350eca46280759214d43b2918821d648321112108894064038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xe6caacec90a6e8a6eca490e4c68424262018052110c0c02a2094050838007e009) a3aZ)
 (a3aU 0xeb28c6128b0e0ca8d06b0ace470e4c64242281530eca86420f360154c33aa18903c9085530ec48a260c424154c339228982c4885350ec2a6840f29814d43b122898366505403211108c08a404a038007e0c8) (a3aN a3aZ
 (a3aU 0x8c6d0e8e0ca8906d048ce708e4a642422a1805403211108c08a404a038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRRRLR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xc8e0ec6b088b0e2cc862506ea6e49046a22401530eca64820fc4424d433aa1809380c09730eca64802de2825cbb4291a082e688936f0ca64802dd1424d3b429a1083c448980540322109094064038007e0c8) a3aZ)
 (a3aU 0xc6af1008ac6ee0c4a8ecb270a82b2f02c4282641530eca842609dc4154c3b2a1081a77103530cea842609dc2154c33aa1081a77083370eca86240a2b014dc3b2a188128ac03750ec84a06297a415d43b212809a5e903750ce84a06297a215d433a12809a5e883570ec4a80629314155c3b12a009a4c503570ce4a80629312155c3392a009a4c483841409210a2064038007e1c7) (a3aN a3aZ
 (a3aU 0x10e0ca680a8c70ace2cce868c30e4226484a1241120c02a0889061050438007e009) a3aZ))
 (a3aU 0xc04a6f1290e48b28acf02eac24c8e86ca226640156ed0048a6271e1055bb41022989c782156ed0046a828651055bb4101aa0a1942134ed08246a0584904d3b40a11a816122134d0ea2468056c504d3438a91a015b121530ec8a64207525054c3b2a19081d4921530ec846a2084a3054c3b121a882128a152f0c6a84208599054bc329a108216621084c02a0851048838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xea828ceaeca90ca690684e430a4c66422014051110c0c02a0894062038007e009) a3aZ)
 (a3aU 0xcaae10c480d068eea8d0a2c4e8b0262842461530eca86402ec480cd43b11aa082b4c0372f0c2a4806d0a40dcbb40aa101b4288336f0c26480ada940cdbb409a102b6a483841405111088a2064038007e0c8) (a3aN a3aZ
 (a3aU 0xc0a8cf080c6aeeb24e502d0e2c8628a442618054032091410a0c08a1038007e009) a3aZ)))
 (a3aU 0xe10ca866d30a4cb062f084ae8e702a68c248240134cf068a024536024d33c1a288114d80552cf06a80245350254b3c1aa08114d40552ed0a6482053c2254bb42990a014f085350eca462804ea824d43b291a0813aa05530eca846204fa4254c3b2a109813e905530eca642804e98254c3b29920813a605350eca486204f9424d43b29209813e505241102c028a049038007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x108ce40cae0ac7248b12482cf250ce262a28461530eca6824107d0254c3b2a1180ba1089730eca84602e6a2254c3b2a11883fc60972f0ca486210514254c3b2a1908324489803221140c04a4091038007e0c8) a3aZ)
 (a3aU 0xac8f0e0ca8e1068d0c6a650acb0e4664242281350cea68420d85014d3b4128a1835b085530ec4862a0c4a4154c339928a02a2885370ce42a860d39814dbc31a10a82c4505809241110c02a2048838007e0c8) (a3aN a3aZ
 (a3aU 0xc04b2906eea86ec306cd02e6ca822846a401084c02a109088c06404a038007e009) a3aZ))
 (a3aU 0x100a6e2ce92ac524cb086ca8e64b2cf062486220156d0ea862049760155b43aa189025d803730eca6840292d015cc3b29a10824b403530eca486206fc2154c3b2921809bf083530eca864028db0154c3b2a1908236c03730eca846205d2215cc3b2a1180974883730eca682409d1415cc3b29a081274503570eca264805612155c3b289902158483221140a4091060838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xce80eca8c830e48c2aea690a64e6a424260180340522111094088864038007e009) a3aZ)
 (a3aU 0xceae0ca8a0930e642d0e50ac90e2ac68242461530eca86240f7d0254c3b2a19083a0909530cea86420ea22254c33a9a1082ee609530eca68420d794254c33aa190837c489805221141090c02a4038007e0c8) (a3aN a3aZ
 (a3aU 0xcf00c8a40702c88e6cc6e904ec26a24824a184140320510909092064038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRRRL : E19B.Tree :=
  a3aN a3aTRRRLL (a3aU 0x12ea082c506ed08a10a86d042ed26a50c4cae64228152cf0042a683be1054b3c100a9a0ef82152cf0420a683be045cb3c10821a8eb44172cf024086a3ad085cb3c08121a8eb411350cea426801fc904d4339289a007f221350ce42a6801fc844d343aa18900d314134d0e8a624034c484d343a1a8900d311134f0c4a82602ca904d3c32920980b2a2134f0ca842602ca844d43b12a0980e0941350eca48260382484d43b2a10980e0911350eca642801f1904d43b1a90a007c621350ec64a2801f18454c3b12a1881024c1530eca486204092854c3b2a1188102491082c0288850438007e306) a3aTRRRLR

set_option maxRecDepth 100000 in
private def a3aTRRRRL : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xaec0cae0d08a6b04caec252630e826442681803405209110c08a4092038007e009) a3aZ)
 (a3aU 0xce6204ad0e0ca8d04a704e6a70c2e84a62281530cea84206f3480cd343a29009bcd10372d0e86420ad8240dcbb4299082362883370ce68402ad8180cdb3c1a900a362483809405090c10a4052038007e0c8) a3aZ)
 (a3aU 0x12ea08470c8c6eb00a8cd024722708b0a822446e136cf00468a29ae104db3c101a28a6b82156cf00486a29ed1055b3c1021a8a7b42134ed08246a070c904d3b40a11a81c322134cf08246a092c504d33c0a11a824b121530ec64a8208929054c3b11aa08224a2134f0c648a2099a504d3c311a28826692134f0c648a20821904d3c311a288208621084c0289050448838007e1c7) (a3aN a3aZ
 (a3aU 0x6ed0a8eca8b0ec4ac708a68c50244628201221140c02a0489064050838007e009) a3aZ))
 (a3aU 0x90cf206f2ca50e0ca8646ad0f02cab02c246248134ed0a60284806044d3b429882120180934ed0a602847fd044d3b42988211ff409530cea8624072a8454c33aa09901caa0934cf08a426059a444d33c22891816690952ed0a8624053a2454bb42a099014e889350ce8a42607e9844d433a289181fa60934cf08a4260659444d33c2289181965092411030a0c0248438007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x10a6ccea8e0ca68c2e8d0706e288242644a1241121090c02a0894060438007e009) a3aZ)
 (a3aU 0xe08ca0ca80ea904ccae506ca30c26e62426481730ec468a20e9600d4c3b209a8139f103730ce2a8406e5220dcc3b229180b4e603730ec284a06a8140dcc338992822c44834412110a0c04a0894038007e0c8) (a3aN a3aZ
 (a3aU 0xe4c0ca40a8d270cb0e6e2c50ec282a626481803241105090c04a2090838007e009) a3aZ)))
 (a3aU 0x100cea84ceb52846694a30eca8492caf2506262240156cf02640a84760255b3c09928211d80556cf0264a8047600dd33c10982a0f540974cf0426a083d5015d33c109aa00f5403530cea8462029c2254c33aa10980a7085530cea8420629c20d4c3b29a0108e2c09530eca6840238b0154c3b29a1080e2c03730eca64820402425cc3b2990a0100905730eca6420840240dcc33a992080ca889730cea6428032a215cc33a990820ca883350eca486203b1424d43b2920980ec505350eca482063b140cd43b2921880b6489350eca482602d9214d43b2920818b6483211140a2064038007e306) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0x1126ea84c8eacae68826f2c2f04c8a2246c40156ed0a84260ff60255bb42a1098415409350ce6428a0fd48254b3c189228293109530eca86420db2424d43b2a11883ba509084c02a108c06404a038007e0c8) a3aZ)
 (a3aU 0xe0ca88b30c70a72ce4c86b048e8e6c2644220156f0c28a640cf600dcc3b1aa108297403530eca42860ceb00dcbb429081a338883530cea42680bf980d4bc3290a182f8503209141084a209104c038007e0c8) (a3aN a3aZ
 (a3aU 0xcae0a6e90e0ca890caea2d0c2e86284244614052111410a0c02a4050838007e009) a3aZ))
 (a3aU 0xa02f0926c8c6f12a8cec704f2a4c8ea86442620136cf00468a28ee104db3c101a28a3b82156d0e0486a293d1055b439021a8a4f42134ed08246a0504904d3b40a11a814122134d0e8246a08dc504d3438a11a8237121530ec8a64206129054c3b2a1908184a2134f0c846a2099a304d3c3121a882668a1530ec8a64208419054c3b2a1908210621084c0291050448838007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xeac900ca8e0c8b0c4a6eacf04c6624462281405221140c02a4088851038007e009) a3aZ)
 (a3aU 0x10e026caecb2860c8ac906502d0684e484262a1350ec6024a8d3e084d43b18092a3cb421350ce8a2460b04284d43b289a10308921530eca26840afa284d43b289a10364521241102c02a1060848438007e0c8) (a3aN a3aZ
 (a3aU 0xc9080ec2e0ca8f0c6d06490428ea642462a1809405221140c028c061038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRRRRR : E19B.Tree :=
 (a3aN (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xe2c90acb26e80c8aaceaf05046cf246426281350ec6024a8fe6084d43b18092a40f421350eca82460b542854c3b289a10408921530eca48620c22284d43b291a083644a1241102c02a1060850438007e0c8) a3aZ)
 (a3aU 0xae906ca8ec8d306eeca67048eca4842426201530cea68420b360154c33a9a1082cb40552ed0a84260b242154c3b2a10982c6905350eca82640ae9814d3c32a09182b6505221140c02a108c048838007e0c8) (a3aN a3aZ
 (a3aU 0xa0c84712e6cf0ca8ea4a6ecec8a282462401084c02a4092060451048838007e009) a3aZ))
 (a3aU 0xa0f0c9246d02ea50ec6ca84f262c8ea702864201730ce6824a08a6045cc339a10a8229809730ec8604a27ad045cc3b2190289eb409530ce6482a078c8454c33990a281e320952d0e6482a04d44454b43990a2813510934f0c864a2088a244d3c321a908222889350ec6a8420839444d43b1a920820e50952f0c864a207c92454bc321a9081f2489084c02a4090462038007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0xcf08a70ec8a4ae6e4c6c8a86ca246282401241102c028886045104a038007e009) a3aZ)
 (a3aU 0xc86f052ae86cea70d02a62e4c6ca8224a840156d0e048a62d2e1055b438922982df44134ed08246a0a3c9054b43a909a030714152f0c864a20eea3054c3b2299083b4641084c02a2090851048838007e0c8) (a3aN a3aZ
 (a3aU 0x60d304e90ececa8c4864ac506ea284a26201221140c02a089106044c038007e009) a3aZ)))
 (a3aU 0xa0cf283070e8c850eca6a2f0a870c8a6c464220174ed064208a6b6045d3b41900a29ad80972ed06402a84e5045cbb419082a139409350ce24a8605c4844d43389229817120934d0e42a8605c4444d34390a298171109530ec64a2806ba2454c3b190aa01ae88952f0c684a205c98454bc31a2908172609530ec864a205c94454c3b21a908172509082c02a4092048438007e1c7) (a3aN (a3aN (a3aN a3aZ
 (a3aU 0xace0ec8b0e0ca86ec2a4b08d30c24864822461530eca84260f7c2154c3b2980a141e905530eca80462eaa2154c3b2a109841a605530eca842610314154c3b2a109837e485811409221140c02a4038007e0c8) a3aZ)
 (a3aU 0x108c4cb06e8e0ca870ca7062ee430c2a624481530eca86420df60154c3b2a190837b40552f0ca86240aaa4154c33aa1890320885350eca68420b89814d343a9a10833a4852211110c0c02a4050838007e0c8) (a3aN a3aZ
 (a3aU 0x10c20ce6ae0ca8706acec46250ea84a6422818052211110c0c02a4050838007e009) a3aZ))
 (a3aU 0xe48b0cecb250860ca8c4b0b0e26e2d122626481370eca0264895e084dc3b28819225781134f0c6028a49fd084d3c318822927f411350eca8264065c284d43b28a190197091530eca684208f28854c3b2a190823ca11530eca682409024854c3b2a1890240911530eca682406c22854c3b2a18901b0891530eca842607d92854c3b2920981f6491241102c0260850438007e1c7) (a3aN (a3aN a3aZ
 (a3aU 0x90eac0d0ea6e6ca8ac8ae86c86a6422442012111210c0a0888464050238007e009) a3aZ)
 (a3aU 0x10b2c40cae80c6a330c8aeb0c30e86c82646241530ec64a820e950154c33a892183e508572f0c2a8460f8a4154c3b2a19083ca605530ec82a460da94154c3398a9202c2485803211120c20a088c038007e0c8) (a3aN a3aZ
 (a3aU 0x1026ce8ece08ca6ec4690cc5306ea844622a1803221140c04a4090861038007e009) a3aZ))))

set_option maxRecDepth 100000 in
private def a3aTRRRR : E19B.Tree :=
  a3aN a3aTRRRRL (a3aU 0xe0a8cb07528c4492ce6b0d0e28ec4a6b0e28624201350eca8042645e044d43b2a1009917809350eca8420645e0154c3b2a0109917411530eca8402645d0254c3b2a108191740534d0e8a2640272844d343a2989009ca0934d0e8a6420272814d433aa099009c911350cea86240272424d433aa190809c905350eca826401e2244d43b2a1890078889350eca864201e22154b43a2899009c61152d0e8a62402718254b43a2990809c605530cea826402714454c33aa189009c509530cea864202714154c3b2a0990078491530eca862401e12254c3b2a1908078485241121082c0238007e306) a3aTRRRRR

set_option maxRecDepth 100000 in
private def a3aTRRR : E19B.Tree :=
  a3aN a3aTRRRL (a3aU 0xea10c8404d508a682730ec926f2e6d12e5082624a136d0e24a086296024db43892a018a580536d0e24a86029600dcb4390a8218a340972d0e42a80628d015cb4390aa180a3403530eca8642029c8254c3b2a18900a7205530eca8620429c80cd33c29a01086ac0934cf0a684021ab014d33c29a10806ac0352f0ca4862025a4254bc329209809690552f0ca4820625a40dcc33aa1188084889730cea84260212215cc33aa108188488334f0ca64820221424d3c32990a008850534f0ca6420822140cdbb429920808048936ed0a64280201214dbb42990820804831110c0a2064038007e306) a3aTRRRR

set_option maxRecDepth 100000 in
private def a3aTRR : E19B.Tree :=
  a3aN a3aTRRL (a3aU 0x121048eca6ec350a6908c652aa6926924e6b30ec24201570ce2a08640e60455c338aa019039809570ce2a86040e60155c338aa19003980372cf0240a8611d045cb3c09282184740972cf024a80611d015cb3c092a18047403350eca68420134444d43b29920804d109350eca64280134414d43b29908204d103350eca86420084244d43b2a1188021089350eca84260084214d43b2a108182108352cf0420a860ab0454b3c10a82182ac0952cf042a8060ab0154b3c10aa1802ac03730eca864200ba445cc3b2a118802e909730eca842600ba415cc3b2a108182e903750eca8642010a245d43b2a1188042889750eca8426010a215d43b2a1081842883370eca86420171844dc3b2a118805c609370eca84260171814dc3b2a108185c603370cea86420071244dc33aa118801c489370cea84260071214dc33aa108181c483220a4054038007e485) a3aTRRR

set_option maxRecDepth 100000 in
private def a3aTR : E19B.Tree :=
  a3aN a3aTRL (a3aU 0xcea087052e12506a810ca870c2924a84cee2b082246134cf06420a812e104d33c11882a04b82134cf04260a812e044d33c1081aa04b80934d0e0864a2125104d343a0192884942134d0e8604a2125044d343a19028849409530eca864200649054c3b229908019221530ec86a4200648454c3b21928801920952f0ca864200cc3054bc32299080330a152f0c86a4200cc2454bc3219288033089530cea8642007a9054c33a2990801ea21530ce86a42007a8454c33a1928801ea09530ce4a862011a5054c33a92188046921530cea8462011a4454c33aa190804690934ed0a864200e2304d3b42299080388a134ed086a4200e2244d3b421928803888934ed0a864200d9904d3b422990803662134ed086a4200d9844d3b4219288036609530ce4a86201115054c33a92188044521530cea846201114454c33aa1908044509104c0248438007e485) a3aTRR

set_option maxRecDepth 100000 in
private def a3aT : E19B.Tree :=
  a3aN a3aTL (a3aU 0x120a3468ec48eca750650ecb290ec32930eca6a92624201570ec2a864003e1055c3b28a19000f821570eca8264003e0455c3b2a189000f809570eca8642003e015d43b0aa19000f441750eca2864003d085d43b2a099000f411750eca8624003d025d43b2a190800f405530cea864200249054c33a29908009221530ce86a4200248454c33a19288009209530ce8642a00248154b43aa190800914152d0e8a64200244854b43a1a90800911152d0e864a200244254b43a190a800910534d0e2a864001a904d343a8a190006a2134d0ea8264001a844d343aa1890006a0934d0ea8642001a814d4338aa190006941350cea2864001a484d433aa0990006911350cea8624001a424d433aa1908006905350ec2a864004a304d43b28a1900128a1350eca8264004a244d43b2a1890012889350eca8642004a2154b438aa19000664152d0ea286400198854b43aa099000661152d0ea862400198254b43aa1908006605530ce2a86400195054c33a8a190006521530cea826400194454c33aa1890006509530cea864200194154c3b0aa1900124c1530eca286400492854c3b2a0990012491530eca862400492254c3b2a1908012485082c0238007e644) a3aTR

set_option maxRecDepth 100000 in
private def a3apre : List E19Cert.Row :=
  [⟨[63],[],[(193,1,205163983024656),(194,1,205163983024641),(196,1,205163983024161),(200,1,205163983012641),(208,1,205163982766881),(224,1,205163977851681),(321,1,205159956492816),(322,1,205159956492801),(324,1,205159956492321),(328,1,205159956480801),(336,1,205159956235041),(352,1,205159951319841),(385,1,205159453176336),(386,1,205159453176321),(388,1,205159453175841),(392,1,205159453164321),(400,1,205159452918561),(416,1,205159448003361),(577,1,205031107473936),(578,1,205031107473921),(580,1,205031107473441),(584,1,205031107461921),(592,1,205031107216161),(608,1,205031102300961),(641,1,205030604157456),(642,1,205030604157441),(644,1,205030604156961),(648,1,205030604145441),(656,1,205030603899681),(672,1,205030598984481),(769,1,205018524561936),(770,1,205018524561921),(772,1,205018524561441),(776,1,205018524549921),(784,1,205018524304161),(800,1,205018519388961),(1089,1,201938731020816),(1090,1,201938731020801),(1092,1,201938731020321),(1096,1,201938731008801),(1104,1,201938730763041),(1120,1,201938725847841),(1153,1,201938227704336),(1154,1,201938227704321),(1156,1,201938227703841),(1160,1,201938227692321),(1168,1,201938227446561),(1184,1,201938222531361),(1281,1,201926148108816),(1282,1,201926148108801),(1284,1,201926148108321),(1288,1,201926148096801),(1296,1,201926147851041),(1312,1,201926142935841),(1537,1,201668450071056),(1538,1,201668450071041),(1540,1,201668450070561),(1544,1,201668450059041),(1552,1,201668449813281),(1568,1,201668444898081),(2113,1,135968033354256),(2114,1,135968033354241),(2116,1,135968033353761),(2120,1,135968033342241),(2128,1,135968033096481),(2144,1,135968028181281),(2177,1,135967530037776),(2178,1,135967530037761),(2180,1,135967530037281),(2184,1,135967530025761),(2192,1,135967529780001),(2208,1,135967524864801),(2305,1,135955450442256),(2306,1,135955450442241),(2308,1,135955450441761),(2312,1,135955450430241),(2320,1,135955450184481),(2336,1,135955445269281),(2561,1,135697752404496),(2562,1,135697752404481),(2564,1,135697752404001),(2568,1,135697752392481),(2576,1,135697752146721),(2592,1,135697747231521),(3073,1,130543791649296),(3074,1,130543791649281),(3076,1,130543791648801),(3080,1,130543791637281),(3088,1,130543791391521),(3104,1,130543786476321)]⟩,
   ⟨[63,193],[],[(769,2,205163983024656),(1281,2,204133190873616),(1537,2,204004341854736),(2305,2,171147842040336),(2561,2,171018993021456),(3073,2,167926616568336)]⟩,
   ⟨[63,193,769],[],[(1344,1,165719824343301),(1408,1,165719069368581),(1600,1,165526550814981),(1664,1,165525795840261),(2368,1,116241801093381),(2432,1,116241046118661),(2624,1,116048527565061),(2688,1,116047772590341),(3136,0,149162978193936),(3200,0,149161719902736),(3328,0,149218594664976),(3584,0,148896472117776)]⟩]

set_option maxRecDepth 100000 in
private def a3astart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a3aT : a3aT.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
  have ha3aTLLLLL : a3aTLLLLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLLLLR : a3aTLLLLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLLLL : a3aTLLLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLLLL
    exact E19B.Tree.all_node_of ha3aTLLLLL (by decide +kernel) ha3aTLLLLR
  have ha3aTLLLRL : a3aTLLLRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLLLRR : a3aTLLLRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLLLR : a3aTLLLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLLLR
    exact E19B.Tree.all_node_of ha3aTLLLRL (by decide +kernel) ha3aTLLLRR
  have ha3aTLLL : a3aTLLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLLL
    exact E19B.Tree.all_node_of ha3aTLLLL (by decide +kernel) ha3aTLLLR
  have ha3aTLLRLL : a3aTLLRLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLLRLR : a3aTLLRLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLLRL : a3aTLLRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLLRL
    exact E19B.Tree.all_node_of ha3aTLLRLL (by decide +kernel) ha3aTLLRLR
  have ha3aTLLRRL : a3aTLLRRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLLRRR : a3aTLLRRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLLRR : a3aTLLRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLLRR
    exact E19B.Tree.all_node_of ha3aTLLRRL (by decide +kernel) ha3aTLLRRR
  have ha3aTLLR : a3aTLLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLLR
    exact E19B.Tree.all_node_of ha3aTLLRL (by decide +kernel) ha3aTLLRR
  have ha3aTLL : a3aTLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLL
    exact E19B.Tree.all_node_of ha3aTLLL (by decide +kernel) ha3aTLLR
  have ha3aTLRLLL : a3aTLRLLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLRLLR : a3aTLRLLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLRLL : a3aTLRLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLRLL
    exact E19B.Tree.all_node_of ha3aTLRLLL (by decide +kernel) ha3aTLRLLR
  have ha3aTLRLRL : a3aTLRLRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLRLRR : a3aTLRLRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLRLR : a3aTLRLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLRLR
    exact E19B.Tree.all_node_of ha3aTLRLRL (by decide +kernel) ha3aTLRLRR
  have ha3aTLRL : a3aTLRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLRL
    exact E19B.Tree.all_node_of ha3aTLRLL (by decide +kernel) ha3aTLRLR
  have ha3aTLRRLL : a3aTLRRLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLRRLR : a3aTLRRLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLRRL : a3aTLRRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLRRL
    exact E19B.Tree.all_node_of ha3aTLRRLL (by decide +kernel) ha3aTLRRLR
  have ha3aTLRRRL : a3aTLRRRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLRRRR : a3aTLRRRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTLRRR : a3aTLRRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLRRR
    exact E19B.Tree.all_node_of ha3aTLRRRL (by decide +kernel) ha3aTLRRRR
  have ha3aTLRR : a3aTLRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLRR
    exact E19B.Tree.all_node_of ha3aTLRRL (by decide +kernel) ha3aTLRRR
  have ha3aTLR : a3aTLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTLR
    exact E19B.Tree.all_node_of ha3aTLRL (by decide +kernel) ha3aTLRR
  have ha3aTL : a3aTL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTL
    exact E19B.Tree.all_node_of ha3aTLL (by decide +kernel) ha3aTLR
  have ha3aTRLLLL : a3aTRLLLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRLLLR : a3aTRLLLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRLLL : a3aTRLLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRLLL
    exact E19B.Tree.all_node_of ha3aTRLLLL (by decide +kernel) ha3aTRLLLR
  have ha3aTRLLRL : a3aTRLLRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRLLRR : a3aTRLLRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRLLR : a3aTRLLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRLLR
    exact E19B.Tree.all_node_of ha3aTRLLRL (by decide +kernel) ha3aTRLLRR
  have ha3aTRLL : a3aTRLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRLL
    exact E19B.Tree.all_node_of ha3aTRLLL (by decide +kernel) ha3aTRLLR
  have ha3aTRLRLL : a3aTRLRLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRLRLR : a3aTRLRLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRLRL : a3aTRLRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRLRL
    exact E19B.Tree.all_node_of ha3aTRLRLL (by decide +kernel) ha3aTRLRLR
  have ha3aTRLRRL : a3aTRLRRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRLRRR : a3aTRLRRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRLRR : a3aTRLRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRLRR
    exact E19B.Tree.all_node_of ha3aTRLRRL (by decide +kernel) ha3aTRLRRR
  have ha3aTRLR : a3aTRLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRLR
    exact E19B.Tree.all_node_of ha3aTRLRL (by decide +kernel) ha3aTRLRR
  have ha3aTRL : a3aTRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRL
    exact E19B.Tree.all_node_of ha3aTRLL (by decide +kernel) ha3aTRLR
  have ha3aTRRLLL : a3aTRRLLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRRLLR : a3aTRRLLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRRLL : a3aTRRLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRRLL
    exact E19B.Tree.all_node_of ha3aTRRLLL (by decide +kernel) ha3aTRRLLR
  have ha3aTRRLRL : a3aTRRLRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRRLRR : a3aTRRLRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRRLR : a3aTRRLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRRLR
    exact E19B.Tree.all_node_of ha3aTRRLRL (by decide +kernel) ha3aTRRLRR
  have ha3aTRRL : a3aTRRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRRL
    exact E19B.Tree.all_node_of ha3aTRRLL (by decide +kernel) ha3aTRRLR
  have ha3aTRRRLL : a3aTRRRLL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRRRLR : a3aTRRRLR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRRRL : a3aTRRRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRRRL
    exact E19B.Tree.all_node_of ha3aTRRRLL (by decide +kernel) ha3aTRRRLR
  have ha3aTRRRRL : a3aTRRRRL.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRRRRR : a3aTRRRRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by decide +kernel
  have ha3aTRRRR : a3aTRRRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRRRR
    exact E19B.Tree.all_node_of ha3aTRRRRL (by decide +kernel) ha3aTRRRRR
  have ha3aTRRR : a3aTRRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRRR
    exact E19B.Tree.all_node_of ha3aTRRRL (by decide +kernel) ha3aTRRRR
  have ha3aTRR : a3aTRR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTRR
    exact E19B.Tree.all_node_of ha3aTRRL (by decide +kernel) ha3aTRRR
  have ha3aTR : a3aTR.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aTR
    exact E19B.Tree.all_node_of ha3aTRL (by decide +kernel) ha3aTRR
  have ha3aT : a3aT.all (E19C.rowD 12 6 3 2 1 1 2 a3aT) = true := by
    unfold a3aT
    exact E19B.Tree.all_node_of ha3aTL (by decide +kernel) ha3aTR
  exact ha3aT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a3apre : a3apre.all (E19C.preQ 12 3 3 [0,11,2] a3apre a3aT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a3astart : E19C.startP 12 6 a3apre a3astart = true := by
  decide +kernel

private theorem inter_single {n : ℕ} {L : Finset (Finset (Fin n))} {b l : Finset (Fin n)}
    {x : Fin n} (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hl : l ∈ L) (hb : b ∈ L)
    (ne : l ≠ b) (xl : x ∈ l) (xb : x ∈ b) : l ∩ b = {x} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl, xb⟩))
    (by rw [Finset.card_singleton]; exact hlin l hl b hb ne)).symm

private theorem free_ne {n : ℕ} {b g l : Finset (Fin n)} {y : Fin n}
    (dg : Disjoint g b) (h : l ∩ b = {y}) : g ≠ l := by
  rintro rfl
  have : y ∈ g ∩ b := by rw [h]; exact Finset.mem_singleton_self y
  exact Finset.disjoint_left.mp dg (Finset.mem_inter.mp this).1 (Finset.mem_inter.mp this).2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro L b hb hcard hle hsize hlin _hcov hs hB hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 1 1 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
        ⟨(hT x hx).1, let ⟨S, h2, hS⟩ := (hT x hx).2
          le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩)
        (ht))
  obtain ⟨x1, bx1, hx1⟩ := hB
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨g1, hg1⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hLg1, dg1, cg1⟩ := Finset.mem_filter.mp hg1
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have e_g1_l1 := free_ne dg1 il1
  have e_g1_l2 := free_ne dg1 il2
  have wsnd : [b, l1, l2, g1].Nodup := by
    simp [List.nodup_cons, e_g1_l1, e_g1_l2, ne_l1_l2, bl1, bl2, bg1, Ne.symm e_g1_l1, Ne.symm e_g1_l2, Ne.symm ne_l1_l2, Ne.symm bl1, Ne.symm bl2, Ne.symm bg1]
  refine E19C.solveW (by norm_num) (by norm_num) chk_a3apre chk_a3astart chk_a3aT L hsize hlin
    b hb hcard (by norm_num) rest hD [l1, l2, g1] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show l1.card = 3 ∧ (l1 ∩ b).card = 1
      rw [il1, Finset.card_singleton]; exact ⟨cl1, rfl⟩
    | 1, _ =>
      show l2.card = 3 ∧ l2 ∩ b = l1 ∩ b
      rw [il1, il2]; exact ⟨cl2, rfl⟩
    | 2, _ =>
      show g1.card = 3 ∧ Disjoint g1 b
      exact ⟨cg1, dg1⟩
