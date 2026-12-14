import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1

/-!
Step H4 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, s = 2 and at least two 3-point lines missing `b`, has a proper colouring of its intersecting lines with 12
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
Here: bound s ≤ 2; witness lines: the 4-point line, two 3-point lines through one point of `b`, two missing `b`. Each catalog row is checked by the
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

theorem card_le_big {n : ℕ} (hn : n ≤ 12) (S : Finset (Finset (Fin n))) : S.card ≤ 4096 := by
  have h1 := Finset.card_le_univ S
  rw [Fintype.card_finset, Fintype.card_fin] at h1
  have h2 : 2 ^ n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hn
  omega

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

theorem card_le_n {n : ℕ} (hn : n ≤ 4096) (T : Finset (Fin n)) : T.card ≤ 4096 :=
  (Finset.card_le_univ T).trans (by rw [Fintype.card_fin]; exact hn)

/- Phase rows: witness states kept up to relabeling (compared as sets), with witness kinds that
do not depend on the labels. -/

end E19C

private abbrev c4dN := E19B.Tree.node

private abbrev c4dZ := E19B.Tree.leaf

private abbrev c4dU := E19B.unpack 12 7

set_option maxRecDepth 100000 in
private def c4dTLLLLL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x3b2ac23b9a32b39a2b13092b90a18990054c33aa19085f610ab768531420bac05811409281120b028c064058007e049) c4dZ)
 (c4dU 0x2c08309b9a3b2a411aa3b0bc32a2101a90854bc32992084d604a97865321409ac0552f0ca64209358066a1d94c904279224d43b2990a04f2429a8765321049e483811421281140a4098071007e0c8) (c4dN c4dZ
 (c4dU 0xaecca6caeca6ca42ece8442868264018114093010a0c20a8294064058007e00a) c4dZ))

set_option maxRecDepth 100000 in
private def c4dTLLLLR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x320832a0bb1213aba9b2b3899a81091a04d3c32918a0636029a786523104c6c03811409281140b088a064058007e049) c4dZ)
 (c4dU 0xca8c2ea0e82d0e6482ed0ae8c6426684a1530eca684215f012a61d94d0482be014dc33a992083f2449b8675321407e485421283140c10a4098070007e088) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLLLL : E19B.Tree :=
  c4dN c4dTLLLLL (c4dU 0x1d0c581950d91c4a1195dc5951d4c9148048c2a1e594d08412e04543cb29920825c04a87965321404b805730eca86420b5842e5e194d084153045cbc32992082a604b978653214054c04d52f08a6420d8941ae1e54d0841a92435c3ca99208352446b8795321406a485441221180a8294070007e167) c4dTLLLLR

set_option maxRecDepth 100000 in
private def c4dTLLLRL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x22b032a1b13a99333a1ba3099881092285cbc32a190862610ab687524130b6c05841409281120b0289064058007e049) c4dZ)
 (c4dU 0x33abaa43a29b1b934329a1a30ac18a110805cc33a2990855450b9867534210a8889730cea682415110a6a1d94d084259444d43b292188432849a87652413086505811421241180c40b0268007e0c8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLLLRR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x32b1bb29a41bab3a309421b92109892804dc3b291a085f244b9786541230ba485809411283140c20a4098070007e049) c4dZ)
 (c4dU 0x64c2ee2a8cc84eae6c2ceb0ca860a864241881441300d00a406821a007e008) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLLLR : E19B.Tree :=
  c4dN c4dTLLLRL (c4dU 0x2b23b40ab98ba422933ab18ba931099a0104d43b21a9083da08a987653421079409530eca68240f280ae5e194d0841fb025cbc329a0903f602b97865341027cc038213030c0a1098068054007e0c8) c4dTLLLRR

set_option maxRecDepth 100000 in
private def c4dTLLL : E19B.Tree :=
  c4dN c4dTLLLL (c4dU 0x208558195015185dd49a1850954a60cd1c84c2a619d4d08413d0454c33a9920827a04a98675321404f405530cea642089a806e5e1950c84122445cbc32a118824484b978654213048905350cea8642070942e619d50c840c9245cc33aa118819244b986754213032485821241180c40a8270007e167) c4dTLLLR

set_option maxRecDepth 100000 in
private def c4dTLLRLL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x19d159c1194e1c9d9521d4858494cd084269a1d0d4842f9245d433a91a085a2449a687532140b6485809421241180c40a8091070207e069) c4dZ)
 (c4dU 0x32ba8b234aa0c30b92bb2a2a3919920811854bc3291a0857604a9786523140aec0552f0ca6820559806a59e114c841e9284d33c291a083c2449a67852314078485821411241182a8094070007e0c8) (c4dN c4dZ
 (c4dU 0x42cec2caeca4ca68ea2c6a860684241805411241180c20a8094070448807e00a) c4dZ))

set_option maxRecDepth 100000 in
private def c4dTLLRLR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0xcae2ce2c48a8e68eca30ca848624a4601530ce8a642180942e59e10d4842f1245cb3c29a09059242b9678534102b2483821441289110c08a4098070007e089) c4dZ)
 (c4dU 0x73564562776533871543866527142032109a6785423107f40934cf0a84260fe80ae9a1d50c8424b085d343a91a0841604ba68752314082c05811281120b008c064058207e0a8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLLRL : E19B.Tree :=
  c4dN c4dTLLRLL (c4dU 0x5e18d141c9960dd59509d4dc59950c810c482ae1d950840dce2455c3b2a0901b9c44ab87654102373885530eca86420df102a61d950c841b60854c3b2a190834c08a987654231069809530eca84260d300aa61d950840d9600cc3b5a9a1081e8489876b5324103d08930ed6a642807a10a9e1ad4d0840f22453c35a992081e444a786b5321403c885441300d00a406821a007e1e7) c4dTLLRLR

set_option maxRecDepth 100000 in
private def c4dTLLRRL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x1d5919c1949d0e1159e19c508508cd4842a5da114c84309244dc3b229188622449b876452130c4485811421241180c40a8092070207e069) c4dZ)
 (c4dU 0x205d995015c850e156105dd950908cc4982e61d948d0429e025cc3b2918a053c02b9876523104a7803570ce86a42120922ae19d48d042292255c33a918a045242ab8675231048a483421241180c40aa091070007e0e8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLLRRR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0xce6acae88ec6e268c86ca82a46244018114053010c0c40a8292060858007e00a) c4dZ)
 (c4dU 0x3420323a2b3b2a18baa3233a98810911855b3c2129885a608b9768531240b0c05821441301090a8294060858007e049) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLLRR : E19B.Tree :=
  c4dN c4dTLLRRL (c4dU 0x1949461d21059d1d95d48594dd0c5080c82a5da150c841ed0454bb42a11883da04a97685421307b40572ed08a642125822e5da1148c424b025cbb422909849602b976845210390c03841283120a209807004c007e0e8) c4dTLLRRR

set_option maxRecDepth 100000 in
private def c4dTLLR : E19B.Tree :=
  c4dN c4dTLLRL (c4dU 0xd28300906a70eca2aec4a62ec8ca4e460248152f0ca68420a3022a5e194c9041460254bc32990a028c02a978653210451803730eca68420b9822e61d94c904173025cc3b2990a02e602b98765321045cc0336d0ea68420c49226da1d4c904189224db43a990a0312429b68753210462483421241180aa094070007e187) c4dTLLRR

set_option maxRecDepth 100000 in
private def c4dTLL : E19B.Tree :=
  c4dN c4dTLLL (c4dU 0x2cea8e4a6c900a904ecca8684e710e8ac064221714eca8642029442e29d94d084052845c53b2992080a504b8a7653214014a05734d0a864203d142e69a14d08407a245cd342992080f444b9a685321401e885174cea8642028c422e99d4d0840518445d33a992080a3048ba67532140146053750ca864203ca426ea194d084079444dd432992080f2849ba865321401e505901481240c4038207e206) c4dTLLR

set_option maxRecDepth 100000 in
private def c4dTLRLLL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x752064754676543675275614310412230a9678524310bac05821411281140b028c060858007e029) c4dZ)
 (c4dU 0x2ca0eca2a8e6ace48ea8cd0842e806446214f30c86a42129422e25d948d04212825c4bb2918a042502b897652310484a03314ec86a42120522629d9490c4228a24c53b2920984514298a765241038a283821481241110c4098072007e108) (c4dN c4dZ
 (c4dU 0x70ca8ecae82c6a8e6c68e28a4604421811441281120c20b008c061058207e00a) c4dZ))

set_option maxRecDepth 100000 in
private def c4dTLRLLR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x4570654672452767643743163102123509a786523140cac05811409281140b028a064058007e029) c4dZ)
 (c4dU 0x1d9451d4595d8d944e1209e09d490c0c842699e1508c41f5024d33c2a10983ea029a6785421037d40374d0ea8642121842e9a1d48d04203025d343a918a040602ba68752310480c03811281120b008c064059007e0e8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLRLL : E19B.Tree :=
  c4dN c4dTLRLLL (c4dU 0x13b29aa3b32412c9c10bb29c243b289a010853c34a9a10820848a7869532410410894f0d2a642808210ae1da54d084102245c3b4a9920820444b876953214040885530eca86420d8342a61d94d0841a06454c3b299208340c4a987653214068185821441300d00a4068207e147) c4dTLRLLR

set_option maxRecDepth 100000 in
private def c4dTLRLRL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x3c203292a3b329a23b2b90b298810a11855b43aa11885f604ab687542130bec05821411281140b028c062058007e049) c4dZ)
 (c4dU 0x85205465872464561776526247331042130b9786542310aec0972f0ca842615d80aa59e14d0842492454b3c29a10841244a967853412082485811421281140a4098270007e0a8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLRLRR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0xec28cc2aca8eac2e88ea6a8646244018114053010c0c40a8492060858007e00a) c4dZ)
 (c4dU 0x2e6ce8c4ac46c82a4ec82ca8a8426061901441290c88a407001a007e008) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLRLR : E19B.Tree :=
  c4dN c4dTLRLRL (c4dU 0x33aa0b21c3b2a1a13321ba41b89118ba8104d43b29a1083d8489a7865243107508934f0ca48260ea10aea1d950c8421b025d43b2a189043602ba87654310284c03821441302a4098068051007e0c8) c4dTLRLRR

set_option maxRecDepth 100000 in
private def c4dTLRL : E19B.Tree :=
  c4dN c4dTLRLL (c4dU 0xb29026cae24b0ed30e68c6b0e8eca64628041134eca6842092422269d94c9041248244d3b2990a02490279a864532105a620f370ca68420b0c21e6e194c904161823cdc32990a02c30279b8653210456602f52d0a864206c941aa5e150c840d124354bc2a11881a2446a97854213034485821441182d00a8034007e187) c4dTLRLR

set_option maxRecDepth 100000 in
private def c4dTLRRLL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x1854195204dd0dd9d18d8dd04d00848942e5e1950c843030855b43a9209859602ab687524103b2c03841409281120b0889064058007e069) c4dZ)
 (c4dU 0x195019521c4d5490de0d1e1d8d08c0488582de6194d0842aa845bcc329920852504b7986532140a4a054f2d0a86421185429e5a14d084280a453cb42a19083b144a796854312076285821481241110c4098270007e0e8) (c4dN c4dZ
 (c4dU 0xec4a8cca4ca886ec8c26e286a604241805411241180c20a8094070248807e00a) c4dZ))

set_option maxRecDepth 100000 in
private def c4dTLRRLR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x1954d9189e1cd199c50d9d4c90c4848142e9e18d1484309244dc3b2291885a2449b876452130b4485811421283140c40a2098070007e069) c4dZ)
 (c4dU 0x3a18b0093c1bab3a313b0a9b2a1a90218904b43d29a108468489687a532410770892d0f4a64280ee10ae19e950c84232285c33d291a083b444b867a52314076885841421300d00a106821c007e0c8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLRRL : E19B.Tree :=
  c4dN c4dTLRRLL (c4dU 0x1d84d1d898c9585519e0c90550dd5084c02a61d94c9041c86254c3b2990a0390c2a9876532104721839014412a0c90a4070007e067) c4dTLRRLR

set_option maxRecDepth 100000 in
private def c4dTLRRRL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x3b0a8bb3aa3211aba3420b9aa1a91018854c3b2a189063242a9876543102c6483809411241180c20a8094070807e049) c4dZ)
 (c4dU 0x32a41c2293b2c2c9b8c3b1ba3299890902054c3b2a190855c08a9876542310ab809530eca842615700a6e1d950c84231244dc3b2a1188462449b8765421308c485421283140c40a2098070007e0c8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLRRRR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x104ccaace6c2ea4eacca688206642841809421281140c04a4098270049007e00a) c4dZ)
 (c4dU 0x1959c4a1d05591cd5891c4d910c494c8026da1d14c842fb024db43a298905f6029b687453102bcc038414113030a0a8092064058007e069) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTLRRR : E19B.Tree :=
  c4dN c4dTLRRRL (c4dU 0x6540147671658635647217263832125430a987654321099089530eca862413210aea1d950c84273025d43b2a18904e602ba8765431029ac03811421302a4098068054007e0a8) c4dTLRRRR

set_option maxRecDepth 100000 in
private def c4dTLRR : E19B.Tree :=
  c4dN c4dTLRRL (c4dU 0x30c46ae2c84eb068e4e6c9030eca886a04214f0d2a684207e1229e1a54c9040fc2253c34a990a01f842a78695321043f08370ed2a684207d122e1da54c9040fa225c3b4a990a01f442b87695321043e883530eca68420c8322a61d94c9041906254c3b2990a0320c2a987653210464183821441300d00a406a007e187) c4dTLRRR

set_option maxRecDepth 100000 in
private def c4dTLR : E19B.Tree :=
  c4dN c4dTLRL (c4dU 0xca2f0ce6aae904c62e928ca6306c4a8642401314eca684208a422629d94c904114824c53b2990a02290298a7653210443202f350c8a642070c422e9d94d0840c98445d3b299208193048ba7653214032604d730ea864206c941ee6194d0840d1243dcc32992081a2447b98653214034485881441120d02a4038007e187) c4dTLRR

set_option maxRecDepth 100000 in
private def c4dTL : E19B.Tree :=
  c4dN c4dTLL (c4dU 0x403490a9aa0bb214c1abb10bb29c243b29a010855c3b29908215c50ab8765231042b891570eca4260857112ae1d94840d0ae2154c3b2a190814c40a987654321023821530eca6842047022a61d94c90408e0254c3b2990a011c02a98765321041b8030f4d2a86420121421e9a54d0840242443d34a992080484487a695321400908574ed2a8642011142e9da54d084022245d3b4a9920804444ba76953214008885530eca864204c342a61d94d0840986454c3b299208130c4a987653214026185441300d00a4068207e2c6) c4dTLR

set_option maxRecDepth 100000 in
private def c4dTRLLLL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0xbb2c323b20b3a9a3990bb1291a28990054b3c298a105c602a9678531402b8c03821411281140b108c060858007e049) c4dZ)
 (c4dU 0x65767432587346328465268217312435010a97865324109cc0952f0ca642813980a6a19d0d484281244d43b299208512449a876532140a2485811421281140a4098070207e0a8) (c4dN c4dZ
 (c4dU 0xca270c2ecae6a68c6cea28624a40841841421309090c08a2098068054007e00a) c4dZ))

set_option maxRecDepth 100000 in
private def c4dTRLLLR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x3a30232b9b2a9a3b290bbb291081899205cbb422918864604b9768452130c8c058114413010a0a8294062058007e049) c4dZ)
 (c4dU 0x32bb14232a1bb90b191b2a4239919208a8054bc32a190855490a9786543210a490952f0ca862414920a69da14d0842a9244d3b429a108522449a768534120a4485811421241182c40a8070007e0c8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRLLL : E19B.Tree :=
  c4dN c4dTRLLLL (c4dU 0x2c1bb39322c3929b2a40bb294211bb0a1180854c33aa190822848a986754231045089530cea842608a10ae299d50c8413a845c533aa118827504b8a675421304ea05516ec8a6420b4642e29d950c84160c45c53b2a11882c184b8a7654213058305821501240c4098068207e147) c4dTRLLLR

set_option maxRecDepth 100000 in
private def c4dTRLLRL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x1c54099dd945610dd4d9585c90c084c902ada1d508c42f30255b43aa10985e602ab687542103bcc03821411281140b108c062058007e069) c4dZ)
 (c4dU 0x205c152121d9461459149d989cd4c81084c2e5e194c9042b3025cbc32990a056602b9786532104acc0352cf0a8642120942a59e150c842012254b3c2a189040242a967854310280483821411281140a4099070007e0e8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRLLRR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0xaec6acaeae6cc8a6a2ec686242408418114213030c0c40a0498068050807e00a) c4dZ)
 (c4dU 0x2ce64ac28ce4ae86eac248ac08a64261881501240c40b106881a007e008) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRLLR : E19B.Tree :=
  c4dN c4dTRLLRL (c4dU 0x57241675571688654172566543314203209a7685243107940934ed0a48260f280ae5da1508c420b025cbb42a109841602b976854210380c03821283140a4098070049007e0a8) c4dTRLLRR

set_option maxRecDepth 100000 in
private def c4dTRLL : E19B.Tree :=
  c4dN c4dTRLLL (c4dU 0x32a20bb430418ba4298b9bc12ba31990a92044d3b29a1082390889a7653241047209134eca642808e409e6a1950c84179843cd432a11882f30479a865421305e604f350ca84206b8c05aa5e150c840b924354bc2a1188172446a9785421302e485841421182d00a8034007e147) c4dTRLLR

set_option maxRecDepth 100000 in
private def c4dTRLRLL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0xcac2e6ae830c86e86acce286862440a4174ed08a642185822a61d914c843130254c3b22989062602a9876453102c0c03821441303090a4098068052007e089) c4dZ)
 (c4dU 0xcaae63090c2e4e2a86a68d0ea468642c40152f0c86a42155822a5e19508c42a30254bc32a109854602a9786543102a6c0352d0ea864211094269a1d4d0841e9244d33c291a083a2449a67852314074485821441211182a8094070007e108) (c4dN c4dZ
 (c4dU 0x8c48eeacaec4ca86ec62aa6242608418094113030a0c20a4098068054007e00a) c4dZ))

set_option maxRecDepth 100000 in
private def c4dTRLRLR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x195cd90959d5cd1d904e1cd890c4849402a619d148c4311285cb3c2192885f244b9678531420b6485821441283108c10a4098070007e069) c4dZ)
 (c4dU 0xea68c0c4eae8ca64ececa28ca86240682412f0d4a84621461125e1a95084c28c215c3b52a118851444b876a542130a2885811441300d00a406821a007e088) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRLRL : E19B.Tree :=
  c4dN c4dTRLRLL (c4dU 0x2850e6ae2c50acc68e430ec728ec6a06a8421530eca86420dc342a61d94d0841b86454c3b299208370c4a98765321406e185881441300d00a4068207e087) c4dTRLRLR

set_option maxRecDepth 100000 in
private def c4dTRLRRL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x11849d19d961a149590d9cc554c48c1082a61d94c904323025d43b2a190865602ba876543201c6c03811421303088a4098068054007e069) c4dZ)
 (c4dU 0x8765654072547483541787564212331260b9876532410a9809730eca642815300aae19d0d4842492455c33a91a0847244ab8675231408e485421241180c40a8291070007e0a8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRLRRR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x2ecc4e2aac4e2e8c6cea8a864682041811405281140c08a409847004a007e00a) c4dZ)
 (c4dU 0x2b328bc3a893229b4390b1ab9a09120184db3c2989205d6029b678542301b8c038114093030c0a2098068054007e049) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRLRR : E19B.Tree :=
  c4dN c4dTRLRRL (c4dU 0x5cd9459c19498e1590de1c984d094d0842a61d950c8425e0454c3b2a11884bc04a987654213097805530eca842072b0066e1d950c84221244dc3b2a1188442449b87654213088485421241180c40a8092070207e0e8) c4dTRLRRR

set_option maxRecDepth 100000 in
private def c4dTRLR : E19B.Tree :=
  c4dN c4dTRLRL (c4dU 0x6aec20ca2e508aa86f08f026d0eca88046421530cea8642086122a619d508c410c2254c33aa109821842a986754210343083714cea8642099422e299d508c4132825c533aa109826502b8a675421034ca03714eca86420ac622e29d9508c4158c25c53b2a10982b182b8a7654210356303821501240c409806a007e187) c4dTRLRR

set_option maxRecDepth 100000 in
private def c4dTRL : E19B.Tree :=
  c4dN c4dTRLL (c4dU 0x328bc31baabc21b38c1a23292c1309a11890044d3b2a19082090889a7654231041209134eca842608240a269d950840cfc80bdcc329a1081d3087b9865324103a608f730ca6428074c09ee61950c840f1243dcc32a11881e2447b9865421303c485881421140d02a4038007e147) c4dTRLR

set_option maxRecDepth 100000 in
private def c4dTRRLLL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x1d85861195e10c9d5199c6095094cc084269a1d0d4842f1244d343a990a0592429a687532104b2483809421241180c40a8091070807e069) c4dZ)
 (c4dU 0x195d4dd1960d9a1d09194c4d49e050c880429e6190d48425a845c4bb291a0843504b897652314086a05314ce8a642118542629d90d484248a44c53b2921884714498a765241308e285821481241110c4098070207e0e8) (c4dN c4dZ
 (c4dU 0xca6c4a8e68e4ec86e8a2686242a0c41841421303090c08a2098068054007e00a) c4dZ))

set_option maxRecDepth 100000 in
private def c4dTRRLLR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x1d1618d51a18d1d84c9e1c994c85449002e59e1094c42d12454c33a1928864244a9867543120b0485811421283140c40a0898070007e069) c4dZ)
 (c4dU 0x3b1a880bb11a3b2312bb09a32a1a10298904bc352a11884f8449786a5421309f0852f0d4a842073e106e1da9508c427a225c3b52a10984f442b876a5421039e883811441300d00a406901a007e0c8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRRLL : E19B.Tree :=
  c4dN c4dTRRLLL (c4dU 0x6099d921cc55d19414dc8595e1950c0d08482a61d950c409c2c454c3b2a098138584a987654103270b05730eca86420dd602a2e5914c840da88545cb29a10818508a8b9653241030a095172ca642806140a9a6dd50c8419a44534dbaa118833484a69b7542130669054d36ea84206c52065eea14d0840b8c44bdd42992081718497ba85321402e305881501240c406821a007e1e7) c4dTRRLLR

set_option maxRecDepth 100000 in
private def c4dTRRLRL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x1d8585d89d5914dd5195e0491508cc08426e1d9148c4301224dc3b229098602429b876452103c0483811421241180c40a8092071007e069) c4dZ)
 (c4dU 0x4656735653485126753478735223114200a9786542310a580952f0ca842614b00a6de194d084281244dbc32a11883b2449b78654213076485421241182c40a8091070007e0a8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRRLRR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0xae8acea6e6c8e862a8ae662048244c1841421301090c08a8292064058007e00a) c4dZ)
 (c4dU 0x1585d951cca114dd908dc550cd04881942e5a1d4d0842d3044dc33a921885b6029b867524301b2c03841409303090a2098068054007e069) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRRLR : E19B.Tree :=
  c4dN c4dTRRLRL (c4dU 0x16191945e21d04d194cd9d5c4d94c4890082a61d90d4842250454c3b29a1083aa04a98765341207540572d0e8a642119842e5e194d08423b025cbc329a09047602b97865341028ac038413030a0a1098068054007e0e8) c4dTRRLRR

set_option maxRecDepth 100000 in
private def c4dTRRL : E19B.Tree :=
  c4dN c4dTRRLL (c4dU 0x43a9832a2a0bc2b9b42423993b2a1930989054c33aa190825848a98675423104b089530cea842609610ae259d4d084182845c4b3a9920830504b896753214060a056f50ca86420b4642e29d950c84150c45c53b2a11882a184b8a7654213054305821501240c4098268007e147) c4dTRRLR

set_option maxRecDepth 100000 in
private def c4dTRRRLL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x1a1559d1d18e14ddcc559914cc5084880269a1cd508430b0454c3b2299085a604a9876453120b4c05821441301090a8294062058007e069) c4dZ)
 (c4dU 0x1d85951d84dd1609a1d0d5e1054cd5088402e619d490c429a225cc33a9209853442b9867524103a6883350eca6842128a226a1d9490c4211424d43b292098422829a87652410384503811421241180c40b2068007e0e8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRRRLR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x1605d561d8558dd95c491cc99084cc81026e1d94d0842f1245cbc32918a05c242b9786523104b8483811421289140c08a4098070007e069) c4dZ)
 (c4dU 0x3b1a28132ba9bb3213c3a89b2a1890218904b43d229908508489687a452310a10892d0f48a42614210ae19e914c84282245c33d22918850444b867a452130a0885821441300d00a406821a007e0c8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRRRL : E19B.Tree :=
  c4dN c4dTRRRLL (c4dU 0xd85c91d85891594d9d4c50a10dd410c842a61d94c9041c06254c3b2990a0380c2a987653210470183881501240c40b2069007e067) c4dTRRRLR

set_option maxRecDepth 100000 in
private def c4dTRRRRL : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0x3b232b832a429ba3b10b139c0992921884dc3b29920864244a9876543120ca485809411241180c20a8094070207e049) c4dZ)
 (c4dU 0x23c0b2ba3a8b2c19338a2ac3b19099a10054c3b2a118856c04a9876542130ad805530eca842075b0066e19d4c9041f1224dc33a990a03e2429b8675321047c483421291140c10a4098070007e0c8) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRRRRR : E19B.Tree :=
 (c4dN (c4dN c4dZ
 (c4dU 0xe2cca26eeca6cae42ae844a868264018114093010a0c20a8894064058007e00a) c4dZ)
 (c4dU 0x19c5195c5d8d60d91895d5848950c4c802a619d50c842f30855bb42a10985c602ab768542103b8c03811409281120b088c064058007e069) c4dZ)

set_option maxRecDepth 100000 in
private def c4dTRRRR : E19B.Tree :=
  c4dN c4dTRRRRL (c4dU 0x232b0ba29a8bc3b2933a1ba90b1099821054c3b2992084ca04a98765321409940572d0e86a42141822e5e194d08428b025cbc329a09051602b97865341029ec03821303090a4098068054007e0c8) c4dTRRRRR

set_option maxRecDepth 100000 in
private def c4dTRRR : E19B.Tree :=
  c4dN c4dTRRRL (c4dU 0x4862507653582367652737156423781301240a97865432105381152f0ca84620a7012a5e195084c14e015cc3b29a1082f608b98765324105ec09730eca64280bd80a6da1d4d084199244db43a99208332449b68753214066485421241180a8294070007e127) c4dTRRRR

set_option maxRecDepth 100000 in
private def c4dTRR : E19B.Tree :=
  c4dN c4dTRRL (c4dU 0xdd8541161451d9d8d55d8c90661d90810c482a1da54d08414c24543b4a9920829844a87695321405308550ed2a84206a2106e1da550c8411a245c3b4aa118823444b8769542130468856f0d28a64206c342de1a550c840c0645bc34aa1188180c4b786954213030185821501240c40b0268007e167) c4dTRRR

set_option maxRecDepth 100000 in
private def c4dTR : E19B.Tree :=
  c4dN c4dTRL (c4dU 0x38c1321c3b0a9c2b8293b38b2944a131a82190854c3b2a108196590a98765241032cb11530eca4280659612a61d948410cb2c15cc3b2a190814580b8a675432100ca21714cea6842019422e299d4c904032825c533a990a006502b8a965432101c9217152ca6842039222e2a594c904072425c54b2990a00e482b8a96532104169030f72ca86420206421ee594d084040c443dcb2992080818487b9653214010305530eca8642048342a61d94d0840906454c3b299208120c4a987653214024185881501240c4068207e2c6) c4dTRR

set_option maxRecDepth 100000 in
private def c4dT : E19B.Tree :=
  c4dN c4dTL (c4dU 0x257657938413876596248747652158236143200a9b675432100ea21536cea684201d422a6d9d4c90403a8254db3a990a007502b986a543210128a1730d4a6842025122e61a94c90404a225cc352990a0094428ba6754321020621174cea6842040c222e99d4c9040818245d33a990a0103028ba6753210418603370eca8642014a426e1d94d084029444dc3b299208052849b8765321400a505903481240c4038007e226) c4dTR

set_option maxRecDepth 100000 in
private def c4dpre : List E19Cert.Row :=
  [⟨[63],[],[(449,1,205163983024656),(450,1,205163983024641),(452,1,205163983024161),(456,1,205163983012641),(464,1,205163982766881),(480,1,205163977851681),(705,1,205099558515216),(706,1,205099558515201),(708,1,205099558514721),(712,1,205099558503201),(720,1,205099558257441),(736,1,205099553342241),(833,1,205091505451536),(834,1,205091505451521),(836,1,205091505451041),(840,1,205091505439521),(848,1,205091505193761),(864,1,205091500278561),(897,1,205090750476816),(898,1,205090750476801),(900,1,205090750476321),(904,1,205090750464801),(912,1,205090750219041),(928,1,205090745303841),(960,2,205163983024656),(1217,1,203037974213136),(1218,1,203037974213121),(1220,1,203037974212641),(1224,1,203037974201121),(1232,1,203037973955361),(1248,1,203037969040161),(1345,1,203029921149456),(1346,1,203029921149441),(1348,1,203029921148961),(1352,1,203029921137441),(1360,1,203029920891681),(1376,1,203029915976481),(1409,1,203029166174736),(1410,1,203029166174721),(1412,1,203029166174241),(1416,1,203029166162721),(1424,1,203029165916961),(1440,1,203029161001761),(1472,2,204133190873616),(1601,1,202836647621136),(1602,1,202836647621121),(1604,1,202836647620641),(1608,1,202836647609121),(1616,1,202836647363361),(1632,1,202836642448161),(1665,1,202835892646416),(1666,1,202835892646401),(1668,1,202835892645921),(1672,1,202835892634401),(1680,1,202835892388641),(1696,1,202835887473441),(1728,2,204004341854736),(1793,1,202819786519056),(1794,1,202819786519041),(1796,1,202819786518561),(1800,1,202819786507041),(1808,1,202819786261281),(1824,1,202819781346081),(1856,2,203992262259216),(1920,2,203991255626256),(2241,1,153559950963216),(2242,1,153559950963201),(2244,1,153559950962721),(2248,1,153559950951201),(2256,1,153559950705441),(2272,1,153559945790241),(2369,1,153551897899536),(2370,1,153551897899521),(2372,1,153551897899041),(2376,1,153551897887521),(2384,1,153551897641761),(2400,1,153551892726561),(2433,1,153551142924816),(2434,1,153551142924801),(2436,1,153551142924321),(2440,1,153551142912801),(2448,1,153551142667041),(2464,1,153551137751841),(2496,2,171147842040336),(2625,1,153358624371216),(2626,1,153358624371201),(2628,1,153358624370721),(2632,1,153358624359201),(2640,1,153358624113441),(2656,1,153358619198241),(2689,1,153357869396496),(2690,1,153357869396481),(2692,1,153357869396001),(2696,1,153357869384481),(2704,1,153357869138721),(2720,1,153357864223521),(2752,2,171018993021456),(2817,1,153341763269136),(2818,1,153341763269121),(2820,1,153341763268641),(2824,1,153341763257121),(2832,1,153341763011361),(2848,1,153341758096161),(2880,2,171006913425936),(2944,2,171005906792976),(3137,1,149235455767056),(3138,1,149235455767041),(3140,1,149235455766561),(3144,1,149235455755041),(3152,1,149235455509281),(3168,1,149235450594081),(3201,1,149234700792336),(3202,1,149234700792321),(3204,1,149234700791841),(3208,1,149234700780321),(3216,1,149234700534561),(3232,1,149234695619361),(3264,2,167926616568336),(3329,1,149218594664976),(3330,1,149218594664961),(3332,1,149218594664481),(3336,1,149218594652961),(3344,1,149218594407201),(3360,1,149218589492001),(3392,2,167914536972816),(3456,2,167913530339856),(3585,1,148896472117776),(3586,1,148896472117761),(3588,1,148896472117281),(3592,1,148896472105761),(3600,1,148896471860001),(3616,1,148896466944801),(3648,2,167656838935056),(3712,2,167655832302096),(3840,2,167635699642896)]⟩,
   ⟨[63,449],[],[(578,3,205163983024656),(580,3,205163983024416),(584,3,205163983016736),(592,3,205163982832416),(608,3,205163978900256),(642,3,205163731366416),(644,3,205163731366176),(648,3,205163731358496),(656,3,205163731174176),(672,3,205163727242016),(770,3,205155678302736),(772,3,205155678302496),(776,3,205155678294816),(784,3,205155678110496),(800,3,205155674178336),(1090,3,204133190873616),(1092,3,204133190873376),(1096,3,204133190865696),(1104,3,204133190681376),(1120,3,204133186749216),(1154,3,204132939215376),(1156,3,204132939215136),(1160,3,204132939207456),(1168,3,204132939023136),(1184,3,204132935090976),(1282,3,204124886151696),(1284,3,204124886151456),(1288,3,204124886143776),(1296,3,204124885959456),(1312,3,204124882027296),(1537,4,205163983024656),(1538,5,205163983024656),(1540,5,205163983024416),(1544,5,205163983016736),(1552,5,205163982832416),(1568,5,205163978900256),(2114,3,171147842040336),(2116,3,171147842040096),(2120,3,171147842032416),(2128,3,171147841848096),(2144,3,171147837915936),(2178,3,171147590382096),(2180,3,171147590381856),(2184,3,171147590374176),(2192,3,171147590189856),(2208,3,171147586257696),(2306,3,171139537318416),(2308,3,171139537318176),(2312,3,171139537310496),(2320,3,171139537126176),(2336,3,171139533194016),(2561,4,188671308608016),(2562,5,188671308608016),(2564,5,188671308607776),(2568,5,188671308600096),(2576,5,188671308415776),(2592,5,188671304483616),(3073,4,186609724305936),(3074,5,186609724305936),(3076,5,186609724305696),(3080,5,186609724298016),(3088,5,186609724113696),(3104,5,186609720181536)]⟩,
   ⟨[63,960],[],[(1089,6,205163983024656),(1090,6,205163983024641),(1092,6,205163983024161),(1096,6,205163983012641),(1104,6,205163982766881),(1120,6,205163977851681),(1153,6,205163731366416),(1154,6,205163731366401),(1156,6,205163731365921),(1160,6,205163731354401),(1168,6,205163731108641),(1184,6,205163726193441),(1281,6,205155678302736),(1282,6,205155678302721),(1284,6,205155678302241),(1288,6,205155678290721),(1296,6,205155678044961),(1312,6,205155673129761),(1537,6,204962404774416),(1538,6,204962404774401),(1540,6,204962404773921),(1544,6,204962404762401),(1552,6,204962404516641),(1568,6,204962399601441),(2113,6,188671308608016),(2114,6,188671308608001),(2116,6,188671308607521),(2120,6,188671308596001),(2128,6,188671308350241),(2144,6,188671303435041),(2177,6,188671056949776),(2178,6,188671056949761),(2180,6,188671056949281),(2184,6,188671056937761),(2192,6,188671056692001),(2208,6,188671051776801),(2305,6,188663003886096),(2306,6,188663003886081),(2308,6,188663003885601),(2312,6,188663003874081),(2320,6,188663003628321),(2336,6,188662998713121),(2561,6,188469730357776),(2562,6,188469730357761),(2564,6,188469730357281),(2568,6,188469730345761),(2576,6,188469730100001),(2592,6,188469725184801),(3073,7,205163983024656),(3074,7,205163983024641),(3076,7,205163983024161),(3080,7,205163983012641),(3088,7,205163982766881),(3104,7,205163977851681)]⟩,
   ⟨[63,449,578],[],[(1154,8,205163983024656),(1282,8,205159956492816),(2178,8,188671308608016),(2306,8,188667282076176),(3074,9,205163983024656)]⟩,
   ⟨[63,449,1537],[],[]⟩,
   ⟨[63,449,1538],[],[(2114,10,205163983024656),(2178,10,205163731366416),(2306,10,205155678302736)]⟩,
   ⟨[63,960,1089],[],[(2177,11,205163983024656),(2305,11,205159956492816),(2561,11,205031107473936)]⟩,
   ⟨[63,960,3073],[],[]⟩,
   ⟨[63,449,578,1154],[],[(1792,12,205163983024656),(2688,13,205163983024656),(2816,14,205163983024656),(3136,15,205163983024656),(3328,16,205163983024656),(3584,17,205163983024656)]⟩,
   ⟨[63,449,578,3074],[],[(1664,18,205163983024656),(1792,18,205159956492816),(2688,18,188671308608016),(2816,18,188667282076176)]⟩,
   ⟨[63,449,1538,2114],[],[(2688,19,205163983024656),(2816,19,205159956492816),(3200,19,204133190873616),(3328,19,204129164341776)]⟩,
   ⟨[63,960,1089,2177],[],[(3328,20,205163983024656),(3584,20,205099558515216)]⟩,
   ⟨[63,449,578,1154,1792],[],[(2688,2,134924657172816),(3136,2,135955197665616)]⟩,
   ⟨[63,449,578,1154,2688],[],[(1792,2,134924657172816),(3136,1,135955449323856),(3328,0,115000874312016)]⟩,
   ⟨[63,449,578,1154,2816],[],[(3136,0,116031414804816)]⟩,
   ⟨[63,449,578,1154,3136],[],[(1792,2,135955197665616),(2688,1,135955449323856),(2816,0,116031414804816)]⟩,
   ⟨[63,449,578,1154,3328],[],[(2688,0,115000874312016)]⟩,
   ⟨[63,449,578,1154,3584],[],[]⟩,
   ⟨[63,449,578,3074,1664],[],[(2816,3,186605193339216)]⟩,
   ⟨[63,449,1538,2114,2688],[],[(3328,3,205159452057936)]⟩,
   ⟨[63,960,1089,2177,3328],[],[]⟩]

set_option maxRecDepth 100000 in
private def c4dstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4dT : c4dT.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
  have hc4dTLLLLL : c4dTLLLLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLLLLR : c4dTLLLLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLLLL : c4dTLLLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLLLL
    exact E19B.Tree.all_node_of hc4dTLLLLL (by decide +kernel) hc4dTLLLLR
  have hc4dTLLLRL : c4dTLLLRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLLLRR : c4dTLLLRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLLLR : c4dTLLLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLLLR
    exact E19B.Tree.all_node_of hc4dTLLLRL (by decide +kernel) hc4dTLLLRR
  have hc4dTLLL : c4dTLLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLLL
    exact E19B.Tree.all_node_of hc4dTLLLL (by decide +kernel) hc4dTLLLR
  have hc4dTLLRLL : c4dTLLRLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLLRLR : c4dTLLRLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLLRL : c4dTLLRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLLRL
    exact E19B.Tree.all_node_of hc4dTLLRLL (by decide +kernel) hc4dTLLRLR
  have hc4dTLLRRL : c4dTLLRRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLLRRR : c4dTLLRRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLLRR : c4dTLLRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLLRR
    exact E19B.Tree.all_node_of hc4dTLLRRL (by decide +kernel) hc4dTLLRRR
  have hc4dTLLR : c4dTLLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLLR
    exact E19B.Tree.all_node_of hc4dTLLRL (by decide +kernel) hc4dTLLRR
  have hc4dTLL : c4dTLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLL
    exact E19B.Tree.all_node_of hc4dTLLL (by decide +kernel) hc4dTLLR
  have hc4dTLRLLL : c4dTLRLLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLRLLR : c4dTLRLLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLRLL : c4dTLRLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLRLL
    exact E19B.Tree.all_node_of hc4dTLRLLL (by decide +kernel) hc4dTLRLLR
  have hc4dTLRLRL : c4dTLRLRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLRLRR : c4dTLRLRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLRLR : c4dTLRLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLRLR
    exact E19B.Tree.all_node_of hc4dTLRLRL (by decide +kernel) hc4dTLRLRR
  have hc4dTLRL : c4dTLRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLRL
    exact E19B.Tree.all_node_of hc4dTLRLL (by decide +kernel) hc4dTLRLR
  have hc4dTLRRLL : c4dTLRRLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLRRLR : c4dTLRRLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLRRL : c4dTLRRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLRRL
    exact E19B.Tree.all_node_of hc4dTLRRLL (by decide +kernel) hc4dTLRRLR
  have hc4dTLRRRL : c4dTLRRRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLRRRR : c4dTLRRRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTLRRR : c4dTLRRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLRRR
    exact E19B.Tree.all_node_of hc4dTLRRRL (by decide +kernel) hc4dTLRRRR
  have hc4dTLRR : c4dTLRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLRR
    exact E19B.Tree.all_node_of hc4dTLRRL (by decide +kernel) hc4dTLRRR
  have hc4dTLR : c4dTLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTLR
    exact E19B.Tree.all_node_of hc4dTLRL (by decide +kernel) hc4dTLRR
  have hc4dTL : c4dTL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTL
    exact E19B.Tree.all_node_of hc4dTLL (by decide +kernel) hc4dTLR
  have hc4dTRLLLL : c4dTRLLLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRLLLR : c4dTRLLLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRLLL : c4dTRLLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRLLL
    exact E19B.Tree.all_node_of hc4dTRLLLL (by decide +kernel) hc4dTRLLLR
  have hc4dTRLLRL : c4dTRLLRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRLLRR : c4dTRLLRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRLLR : c4dTRLLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRLLR
    exact E19B.Tree.all_node_of hc4dTRLLRL (by decide +kernel) hc4dTRLLRR
  have hc4dTRLL : c4dTRLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRLL
    exact E19B.Tree.all_node_of hc4dTRLLL (by decide +kernel) hc4dTRLLR
  have hc4dTRLRLL : c4dTRLRLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRLRLR : c4dTRLRLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRLRL : c4dTRLRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRLRL
    exact E19B.Tree.all_node_of hc4dTRLRLL (by decide +kernel) hc4dTRLRLR
  have hc4dTRLRRL : c4dTRLRRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRLRRR : c4dTRLRRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRLRR : c4dTRLRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRLRR
    exact E19B.Tree.all_node_of hc4dTRLRRL (by decide +kernel) hc4dTRLRRR
  have hc4dTRLR : c4dTRLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRLR
    exact E19B.Tree.all_node_of hc4dTRLRL (by decide +kernel) hc4dTRLRR
  have hc4dTRL : c4dTRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRL
    exact E19B.Tree.all_node_of hc4dTRLL (by decide +kernel) hc4dTRLR
  have hc4dTRRLLL : c4dTRRLLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRRLLR : c4dTRRLLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRRLL : c4dTRRLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRRLL
    exact E19B.Tree.all_node_of hc4dTRRLLL (by decide +kernel) hc4dTRRLLR
  have hc4dTRRLRL : c4dTRRLRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRRLRR : c4dTRRLRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRRLR : c4dTRRLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRRLR
    exact E19B.Tree.all_node_of hc4dTRRLRL (by decide +kernel) hc4dTRRLRR
  have hc4dTRRL : c4dTRRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRRL
    exact E19B.Tree.all_node_of hc4dTRRLL (by decide +kernel) hc4dTRRLR
  have hc4dTRRRLL : c4dTRRRLL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRRRLR : c4dTRRRLR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRRRL : c4dTRRRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRRRL
    exact E19B.Tree.all_node_of hc4dTRRRLL (by decide +kernel) hc4dTRRRLR
  have hc4dTRRRRL : c4dTRRRRL.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRRRRR : c4dTRRRRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by decide +kernel
  have hc4dTRRRR : c4dTRRRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRRRR
    exact E19B.Tree.all_node_of hc4dTRRRRL (by decide +kernel) hc4dTRRRRR
  have hc4dTRRR : c4dTRRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRRR
    exact E19B.Tree.all_node_of hc4dTRRRL (by decide +kernel) hc4dTRRRR
  have hc4dTRR : c4dTRR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTRR
    exact E19B.Tree.all_node_of hc4dTRRL (by decide +kernel) hc4dTRRR
  have hc4dTR : c4dTR.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dTR
    exact E19B.Tree.all_node_of hc4dTRL (by decide +kernel) hc4dTRR
  have hc4dT : c4dT.all (E19C.rowD 12 6 4 2 4096 4096 2 c4dT) = true := by
    unfold c4dT
    exact E19B.Tree.all_node_of hc4dTL (by decide +kernel) hc4dTR
  exact hc4dT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4dpre : c4dpre.all (E19C.preQ 12 4 5 [4,0,12,2,2] c4dpre c4dT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4dstart : E19C.startP 12 6 c4dpre c4dstart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs hB hf
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 4096 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S _ => E19C.card_le_big (by norm_num) S)
      (fun T _ => E19C.card_le_n (by norm_num) T)
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x1, bx1, hx1⟩ := hB
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨g1, hg1, g2, hg2, ne_g1_g2⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hLg1, dg1, cg1⟩ := Finset.mem_filter.mp hg1
  obtain ⟨hLg2, dg2, cg2⟩ := Finset.mem_filter.mp hg2
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have qg1 : q ≠ g1 := fun h => by subst h; omega
  have bg2 : b ≠ g2 := fun h => by subst h; omega
  have qg2 : q ≠ g2 := fun h => by subst h; omega
  have e_g1_l1 := free_ne dg1 il1
  have e_g1_l2 := free_ne dg1 il2
  have e_g2_l1 := free_ne dg2 il1
  have e_g2_l2 := free_ne dg2 il2
  have wsnd : [b, q, l1, l2, g1, g2].Nodup := by
    simp [List.nodup_cons, e_g1_l1, e_g1_l2, e_g2_l1, e_g2_l2, ne_l1_l2, ne_g1_g2, bl1, bl2, bg1, bg2, qb, ql1, ql2, qg1, qg2, Ne.symm e_g1_l1, Ne.symm e_g1_l2, Ne.symm e_g2_l1, Ne.symm e_g2_l2, Ne.symm ne_l1_l2, Ne.symm ne_g1_g2, Ne.symm bl1, Ne.symm bl2, Ne.symm bg1, Ne.symm bg2, Ne.symm qb, Ne.symm ql1, Ne.symm ql2, Ne.symm qg1, Ne.symm qg2]
  refine E19C.solveW (by norm_num) (by norm_num) chk_c4dpre chk_c4dstart chk_c4dT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, g1, g2] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show q.card = 4
      exact cq
    | 1, _ =>
      show l1.card = 3 ∧ (l1 ∩ b).card = 1
      rw [il1, Finset.card_singleton]; exact ⟨cl1, rfl⟩
    | 2, _ =>
      show l2.card = 3 ∧ l2 ∩ b = l1 ∩ b
      rw [il1, il2]; exact ⟨cl2, rfl⟩
    | 3, _ =>
      show g1.card = 3 ∧ Disjoint g1 b
      exact ⟨cg1, dg1⟩
    | 4, _ =>
      show g2.card = 3 ∧ Disjoint g2 b
      exact ⟨cg2, dg2⟩
