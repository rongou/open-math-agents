import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1

/-!
Step H1 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1: a complete linear space on 12 points with one 6-point line `b` and all other lines of at most 3 points, s = 2, no 3-point line missing `b`, t ≤ 1, has a proper colouring of its intersecting lines with 12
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
Here: bounds s ≤ 2, f = 0, t ≤ 2 checked on every candidate; witness lines: two 3-point lines through one point of `b`. Each catalog row is checked by the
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

private abbrev a2aN := E19B.Tree.node

private abbrev a2aZ := E19B.Tree.leaf

private abbrev a2aU := E19B.unpack 12 10

set_option maxRecDepth 100000 in
private def a2aTLLLLL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xf0a28c6f06ec4eb08c0ca875024d2864a4221530eca86421cf600d44bb2a0190ca3083730eca8604328a20c5bd32a1188734503370eca8460396920c3dd3229188734303316ec8a4603968a0d4c3b2a19084b6183421241110c40a2090860407e108) a2aZ)
 (a2aU 0xc0e6a0ac6ec8eb0e530a8a907270ec82442621314ec8a426157c80d4c33a2881943908370f2c8a64035b240dd343a29900d2c88356f0c8a42615a940d5bc3229018d68483570eca80463598c0c4d33aa1009cfc283841409110c20a046401a007e108) (a2aN a2aZ
 (a2aU 0xf0ae0ac8a830e0ca8d04e672a504c6862421803405209110c209406402a007e009) a2aZ))
 (a2aU 0x2aec10c4a4a8ed0e08ca6d2b06930e8486426214f12c8a2640d0c4153c4b22898134310350ed2a82640d0c21543b4aa0981343083730cea82640e1b015cc33aa0981386c03712ec8a2640e1a815c4bb228981386a03370ec8a2460c09414dc3b228901b02503370cea82460b29214dc33aa0901aca483316ec8a2460b28c14c5bb228901aca303316cea82460c08a14c5b3aa0901b02283530ec8a24607906154c3b2289019e41838114212409208c060807e247) (a2aN (a2aN a2aZ
 (a2aU 0x10c82ca8e0ea8c802ed0ae6c6a86a4264421441203108c10a048c06201a007e009) a2aZ)
 (a2aU 0xeb02ae8ce0ca8a10c468c30f264d06844262172f0ca82461b2600d4bc32a10984c308372f0c8a264188a20d5cbb2a08196bc60336f4ca80265b1940cbd5b2a0091cba303536ce8a0247948a0cd3c32a1908650183409221140c10a409044a007e108) (a2aN a2aZ
 (a2aU 0xcac4e4c8f008ecaea927130a468642a6221805441221110c20a088c060207e009) a2aZ)))
 (a2aU 0x10c8eae0ca8d290a6e0e6a852b06c82751224624421530ec8a642067c8854c3b2a0990197205530eca8260465c80d4c33aa19081950a1530cea864204e42154c33aa190093908372f0c86a42067a445cbc328a19019690572f0ca2860465a40dcb43a9a10819489172d0ea684204e2215cb43a9a100938883750ec846a206618255c3b2891a017e605570eca246085f980cd3c321928819850936f0ca426805f9414dbc329098217e503370eca648205892254c3b2a189015c485530eca8620457120d4bc32a190817c321730eca684205f0c454c3b2992081723094f30ca862405c0c153cc32a1881170303712eca84620460a8544bb292188148291530ec846a20438a254c3b2a099010c285530eca82604430a0dc3cb2a11881481a150f2ca48620460645cbc321928810e18972f0ca28640430615cbc328a18110c183809411140c20a4007e486) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe8ad0cf0a40ac6e08eaca9246d0246862421811409220c2094064030418207e009) a2aZ)
 (a2aU 0x42bb1983b2a34bac3832a1c132c123a1090898534bc289a1064b2094d0f2a284614e4245343ca8992059d08574d0ea86421523085c3d329a09064c91156f0ca268414d94255b43a8992059650574f0c80426b14940d5bb42a18906544a136ed08462a1949214dbb4209812e464832d16e840a27940c25b543a09182e4e3032d0f4a80427510a8435bca11882c68283803441120a048886101c007e1e8) (a2aN a2aZ
 (a2aU 0xacecae0ca88d26b0b0ce509264864242621821409241102c10a049404a007e009) a2aZ))
 (a2aU 0x70eacc2b0ee0ca8090c6aa92e514ec7248426421530eca48261044444d43b282190bf9103530eca68420eb42454c3b28a18130d083730ec8a264104a485d3c3298a1040a909730eca84602fea40dcc3b2291883b28a1730ec864a20f5a225cc3b2a1180b9c883572eca62481039814dc3b2a081940c603370cea82460e112855c3b298920386485370cea8206498120cdd3b29a1083f0311374eca64820fa8c245d3b2891a03f6305156eca60428f98c0c54b3a1a9083a2291530ce864a20b90a2454b3a1892830a285570eca24860b80a0dcc3b2a19083781a1350eca28640900644dc3b289a10228189350eca24680ce86155c3b289218226183805409220c10a4054007e387) (a2aN (a2aN a2aZ
 (a2aU 0x8cf0c60ace4e0ca8670ac8f250ca64284221803409241120c209108c060407e009) a2aZ)
 (a2aU 0x10a8c0ec8ae8b0c2d0a68102aeca86264464214d2f08a0643c1c80cbc3522818950f08372cf0a86043c1b00dc3b52a180950e883530ec8a42613c180dd3cb228901cfe5030f52ca842073f8c0d3b4c2a1900e5e183805411140a089204a02c007e108) a2aZ)))
 (a2aU 0x108ece0ca928070c4aad06e82f0d2272a8646244214d2f086a4204cc84534bc28a11812d2054d2f0a284064b480d343ca8a1181390854d0f2a284064e420dcb43a29908132c2172d0ea824604b3015cb43aa090192cc0370d2ea824604e2415c34baa0901938903712cea864203d18854c3b29a1080f4611530eca648203a98254c3b2a19080e8605530eca864023a180dcb43a129880fc51172d0e846a20271425434ba9a10809a50550d2ea6840226940d4b3c22918811e4a152cf0864a20429225433caa190810848550cf2a8640242120db4c3a1298811e3116d30e846a20428c25b44ba9a1081083056d12ea68402420c0d34bc2291880fc2a14d2f0864a20270a25b43caa190809a2856d0f2a86402268a0d3b4c2992081241894ed30a864204886153b4c2a1900922183809441120a4089007e446) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x1046c0ed08c2ea8eac102e48ca628a466421841421104a2091064048828207e009) a2aZ)
 (a2aU 0xcae4e0ca80cb0e62902cb04aef086286464214cf30a802657ec40d33c4a28091df90836f2d0a8642155a80db43d2a1900cae883314ec8a24611b980cdbc32a188153450372cf48a40637d920db4d3aa0118c26303805411208c409202a01c007e108) (a2aN a2aZ
 (a2aU 0x10cae08cacb0e60ca868a70f0e6c684224421821403109084c108c062034007e009) a2aZ))
 (a2aU 0x6ad0eace910048ecae06ca4d1249290e6428622150f2c8a2640ab441543cb2289812ad10350ed28a2640ab421543b4a289812ad0836f12c8a6240ab2415bc4b2298812ac9036f0d28a6240ab2215bc34a298812ac883174eca86420f498145d3b2a1900bd2603570eca842607f94155c3b2a10819fe503570cea842607f92155c33aa10819fe483316eca824607f8c14c5bb2a09019fe303316cea824607f8a14c5b3aa09019fe283821411240c40a081a007e247) (a2aN (a2aN a2aZ
 (a2aU 0xe0c8a0c8e40cea8ca8906af06e46422a6421821411140c088c060432028207e009) a2aZ)
 (a2aU 0xe6cb0e0c4a0ca90a6e8cca927290e48426242136f0c8a6241bb500cd33c2a0118e6b08374f2c8a6043baa40dd343a29810d08883172ec8a6403ab980c3cdb2a1881560303314eca86025920a0d435baa0109cde183841221110c04a085404a007e108) a2aZ))
 (a2aU 0xe0ca806b0c210ec86aace250c8e730a8426448214f12c8a6420c060153c4b229900b01803512cea8624074421544b3aa18811d10834f12ca82460bfa4153c4b2a0901afe9036ed308a6420bca215bb4c229900af2883152eca8264072981454bb2a09811ca602f512ca82460bf1413d44b2a0901afc502f6d128a4260a01213db44a29081a804830f52ca82460bb8c143d4b2a0901aee302ed712a82460a10a13b5c4aa0901a84283441221108c10a401a007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xea2e0ca8ac30e0c8a850e72704a684c42621805421203108c108c064032007e009) a2aZ)
 (a2aU 0xe0ac60ca8c86b0e0b08e4f06ca704c248462214d12e8a2461a7e00d4bc32a018969d4036d0f28a406327a20d5cb3aa0109cb060356d2e8a240742940cbc5b229900c4a3034f0d2a86403498a0d3b44a28118c681832051110a0c08a409204c007e108) (a2aN a2aZ
 (a2aU 0xcaa0ec60b02c8ecac250ef2704864242861805409211082c20a4054032007e009) a2aZ))
 (a2aU 0xaf0ec68b00aec82e06ca88a4d0842642c426150f2c8640a329a4153c4b211882c9e90350ed2864a0329a2253c34a1180ac9e883134eca468211098244d33a918a044260512f4c86a4032594444bd32918a048250512ed486a0432592444bb5291a084824890f52c8a60251e8c84354ba99020c643050f52ca64029140c0c3d34a2988147a2a10d4f2a64803190a243d34a99082450283403241109084c20a101c007e208) (a2aN (a2aN a2aZ
 (a2aU 0x28e0ca8e0c8490a6cb0c8704e26a4c24621821403109084c10a404c032007e009) a2aZ)
 (a2aU 0xeca0ca8cea43300ea902c8b073086486426421512eca86403c8600d4c33a28901edc883512eca862055d180d4bc32a188157650352f0c8a602562120d3cc32298816003034f30c8a60255c0a0d43cb22980956e1834212091050c0c40a2091007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLLLLR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xa2ce08ead06a4ec8a0ca68f042684422c61803441110a209086044a02c007e009) a2aZ)
 (a2aU 0x10ace0ca86b0328ce0c68f0ac490ea46428426152cf0a862056de00d3c4b2a18815b29034f0d2a840276ba20c4d3b22988143c60312f4c8a620569140c533ca2988159c4830f34ca86025698c0c3cb52a180952c2834052211090c0c40a101a007e108) (a2aN a2aZ
 (a2aU 0xca0ca0b0c2ad0824690ed1248e8462642e1803405211120c2094088864007e009) a2aZ))
 (a2aU 0x108ead00c68ad284ee0ca866292d1302e42644a21314cea84620ecc814c533aa1180bb3203512cea84620ebc21544b3aa1180baf083750eca84620eb3015d43b2a1180bacc03730eca86420eaa415cc3b2a1900baa903350eca84620869414d43b2a1180a1a50374ed08a2460d59215d3b4228901b56483314eca84620bf8c14c53b2a1180afe3036f4d08a2640958a15bd34228981256283712cea82640cd8615c4b3aa0981336183811421140a088a064007e247) (a2aN (a2aN a2aZ
 (a2aU 0x10a8a8d0ee0ca80ec86b08c4f064426c62421809405121082c409106202c007e009) a2aZ)
 (a2aU 0xc2ead0e6e0ca806d08af2690528250864a422134f0ca86025b5c40d4bc32a11884d090352ed0a860439fa20cdc3b229810ed2603370cea824076c120d4c3b22980968a303530ce8a60252f0a0cd3c32a1081d9c1838214052090c0c10a4052007e108) (a2aN a2aZ
 (a2aU 0xaeccae08ace60ceaf22d04b22502486648218054092210c0c20a1094060207e009) a2aZ)))
 (a2aU 0xcae9010728eec1028a90ac252ea8730ec64242614f30ca864029b600d4bb42a190826b0a152ed0a864029a420cc53b210a98264a09314ec8246a096a81544bb281209a58a0330f4c84a260992444c3d320992825a90550f2ca0842696240bd4c3218a90218609172eca460287e980bd44b21a89021851116f2ca406287e940c53cb2129881e8491152ec846a207a122354c3a8a1811a6482d152ea826408f8a83b5c4a90a18248288cf7128426a0890a134d43a88121a22282d134ea862408f8683b45ca92098248190cf1728462a08906134c53a89021a22183405211108c208c034007e307) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xeca0ca8d0a8e02e70aae86d0ec8284664241405221141082c40a109084a007e009) a2aZ)
 (a2aU 0x40eac0aec2e0ca86c50aca2f08530e8624628134f0ca8426121c40d4b43aa1018d47083750ec8a406383a80dd43b229098494883370eca826059d180d5bc32a1180e72503374cea802653d8a0c5b53aa0099524183809421240c1094048432007e108) (a2aN a2aZ
 (a2aU 0xca0ca08f0ac64ad08f0ecb086c842626421803405211140c40a208881a007e009) a2aZ))
 (a2aU 0xca0cea60cb068ee8b04c712a29524f028264421512ec8a2640f1c21544bb2289813c708352f0ca8426105a4154bc32a1081c16903712ec8a2640f02215c4bb2289813c0883512ec8a426103981544bb229081c0e603530ec8a42610294154c3b229081c0a503530ce8a4260dd92154c33a29081b76483512eca84261010c1544bb2a1081c04303512cea84260e78a1544b3aa1081b9e283530eca84260da06154c3b2a1081b68183809411241120c40a2007e247) (a2aN (a2aN a2aZ
 (a2aU 0xb0e4c10cec8aeeb06c0ca86f048682426241405241090a029088a062054007e009) a2aZ)
 (a2aU 0xcaeaf072e0ca8090c6a7290e452b0c86424221530ec8a6403c4c40d4bc3229180d8e903530cea82407bd220c54b3a291886b8603370ce8a604328120c54bb2a1809686303152cea86025738a0cd343aa1081c501838054412090a0c20a4051007e108) a2aZ)))
 (a2aU 0xe0ca8128ea6c80d2e2b0eac6a70c844274f2264421512ec8a64206044854bc32a091817710552f0ca824065dc40c4d3b2a19081610a1314eca8624051c214c53b2a1881147083712eca826405fa815c4bb2a098117ea0372f0c864a205f24254c3b290a1816a905530eca428065aa40d44b3a11a88118889730cea62480302215cc33a989020c0883152ec86a4205e984454bb2a1890178605152eca862045e180cdbc321a90816e51134f0c864a205c9424dbc32909a016850536f0ca426085a140c5cb3a9a1080cc491370cea64820439224dc33aa10980b2485370cea842062c920c4db3a291880fc2a1314cea486203f8a44c533a8992009a285314cea26408268a0bc4d32291880f81a0f134ca68420370643c4d3299208096188f134ca62480250613c4d3298902094183811441208c2034007e446) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xace0c8a0ca8ecb086508aca6f04628264218054411030a0a4092060849007e009) a2aZ)
 (a2aU 0xcae0ac80aec4ceb086926b032304c28466421512ce8a62058b480d4c3b2a1180df290352ed0a8460362a20cdc3b2a1810df0503370cea8604361920c4d3b229881616303134ce8a62058a0a0d4c33a29081c44183805421141088c40a2061007e108) (a2aN a2aZ
 (a2aU 0x102ca6cb0eae90cc8a08702ca86864422e41803441110c208886043202c007e009) a2aZ))
 (a2aU 0x12cae0b2c710cb228e708ac0ca865304e2462824130f4ca82046f7c40cd43b298a10376c09350eca60428c7300cc53b29a090376a11314eca64028c7280d3c34a1a89025089150ed2862a4094222543b4a990821d288314f2c862a40dd142453cb2190a831850514f2ca84026c4140cd3b42290983a84a0f50d2a64820c81223d4b429892036848534ed0a82046aa920c3d4b21a8903743110f52c8624a0c60c143d4b2a0109b103032f4d08a2460ea0a83c534a9a108320290f34d0a64280da0a14bd342a0091aaa2830ed5286a24083064433d4a18a9020c1890ed528642a0740614bb542a10819be1838054112090c092064007e347) (a2aN (a2aN a2aZ
 (a2aU 0xe6eb0c408e64a490e8d07306ec8a2426c21803421205108c10a206401c007e009) a2aZ)
 (a2aU 0xe50c60ca8c08e46aed092e50ad306ea8264221530eca86403bf600d4c33aa09904a3083712eca8624128a40d5c3b2a1180ddc503370ce8a640377120d45bb229180ddc303316cea86403770a0d4c3b2a190845a183441221110c20a4088860407e108) a2aZ))
 (a2aU 0x108af084eac8e10c4a0eb250ca86b2c6462426214f12c86a240d4e0454bc32a1900b51803530cea86420d042854c33aa180920b0834f12ca62840d3a42543cb29892034c9054f12ca40682a4240d44b3a98a102d2889530cea62480d2a215b44ba9188228e883172eca28640ce98444d3b288211a26602f712c8624a0d21413d44b2901a0a8a503370cea64280cd921353cc291820a7e4830f52ca82640d20c83c54b2092983463090f52ca40682a20c0c4d3b2291883362a0d152e846a20d10a24bdc3290982278283409205140c20a4019007e2c7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10a6cac8e030aee6ca10e6c8ca6824642481403241110c40a048884a032007e009) a2aZ)
 (a2aU 0xf06ca0ca88acf00cea6e52ac72469048264221530eca20649ade00d44bb218a815e7109512eca4260985c40dcc33a098295e6885730cea2406985a20d5cbb21a900e90511570eca648037814255cb3aa1180d5a4a1570cea648037392244dbb292018d5a311316eca46083738c144db3a29810e902a1316cea46083780a14dc3b290209c5c189516cea042871706154c3b2990824fc183405241090c40a0892060207e208) (a2aN a2aZ
 (a2aU 0xc8caca10e260508aee82d0c690426a864214112091410a0c40a2090488207e009) a2aZ))
 (a2aU 0xcb00ea20ae8c4af06c8ce9072249086424621530cea864212ac20dcc3b229900cd0c03712ec8a604334280c4bd32a1081c9250334ed0a842071c920c3cd32a1009c923032f4d0a840271c8a0cbb542a1081c201838414092051209108a064007e108) (a2aN (a2aN a2aZ
 (a2aU 0xc4ee0c68a6ed00ca88f06d124eaa86224421821441203104c0894062029007e009) a2aZ)
 (a2aU 0xc0cb0e850e0c8a6cea68683312e250642a82412f50ca62805b62824bd43299082704a032f14ca62841b62424bc532990a07049054d30ea6084331a22533c4a19028d928854d0f286402b64a20bcd4329a0816d8610f350ca62409c1180bcc5329a0906d8510f314ca62481c1141354c3a9a010cc6490d4f128604a3649213543ca1810ad92483314ce8a64218d0a83b54c21a810d94290cf530860a43650a23b544a990824d428330d4e8a64038d0683b4d421a809594190cf350860a25650623b454a990a04d41858114092051030c0c2034007e2c8) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLLLL : E19B.Tree :=
  a2aN a2aTLLLLL (a2aU 0xe0ca80c48f2ab290e4c60e69230b0c86552270c6242130f4ca46820204424c3d32918a008110530f4ca4620820440d43b4a9920807308950ed2a642801cc21543b4a9908207308352f0ca648201fb0254bc32990a007ec0552f0ca642081fb00d44bb22990807ca216f30ca648201aa825bcc32990a006aa056f30ca642081aa80d4c33a299080768a16d12ea648200fa225b44ba990a003e8856d12ea642080fa20cc53b21a90806e611152eca6482017982454bb2990a005e605152eca6420817980cc3d329a10807a51112f4ca468201a14244bd32918a006850512f4ca462081a140d4b43a9a10805049134cf0a46820139224d33c2918a004e48534cf0a4620813920c3cd322990807a3210f34ca68420190c443cd32992080603090f34ca64280180c143cd32990820603032d4f08a6420140a84b53c21a9080782912d4f0a64820110a24b53c2990a00442852d4f0a64208110a0cbb542299080661a12cf50a684200e8644bb542992080381892ed50a642800e0614bb5429908203818381142124094007e585) a2aTLLLLR

set_option maxRecDepth 100000 in
private def a2aTLLLRL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca08aececb050aec8728ca231524e28646421512ce8a64038b420dc4bb229180f30903730cea80427bfa20c54bb2a018972a503152eca80625ae120cc5bb229810f38303316ce8a6043b40a0c54bb2298095d2183805421209140c40a2061007e108) a2aZ)
 (a2aU 0xacd086ea60f0ca8a10c4ef086c8a428464221530cea8602565600d3c4b229081d6e9034f0d28a402760a20c54bb2a188143660312d4ea8620555940c533ca298815464830f34ca86025410c0c3cb52298095302834052211090c0c20a4019007e108) (a2aN a2aZ
 (a2aU 0xe2ae0ca8a70e80c8ac502e92b046c4842261809403205120c4089062034007e009) a2aZ))
 (a2aU 0x90af2e0ca8f2690ca0b06cb06c84c924e6422421512ce8a4620e6c81544b3a29180b9b2034f2d0a82640e442153cb42a09813910836f30ca86240d4a415bcc32a18813529036f2d0a8624084a215bcb42a1881212883172cea84260e898145cb3aa1081ba260356f0c8a46209014155bc3229180a4050356ed0a82460da92155bb42a0901b6a4834f30c8a6240820c153cc3229881208303530ec8a64207d86154c3b2299009f6183841411120c08a202c007e247) (a2aN (a2aN a2aZ
 (a2aU 0xaee08ac0ca8eb0c8630a8cc70e2648462418094051030a0a209406104c007e009) a2aZ)
 (a2aU 0x106acec8240eb0c8c1026e708aca862846a421530eca86421b5600d43b4aa0190ccd0836f12ca8604333240d4c3b2a1900c5a60350d6e8a24616e940cc33daa10985ba4834d16ea824616e8c0cb43da290985ba283441221110c20a4088818407e108) (a2aN a2aZ
 (a2aU 0xce08caaed040c8ae73028d250282864a64218034092051210c0c20a4061007e009) a2aZ)))
 (a2aU 0x90ec6b0cae840af0c6eca480c8a28e302426461512cea864207a601544b3aa19009e9803152cea864207ad01454b3aa19009eb402cf3708a642079c4133cdc2299009e7103516ce8a64207aa81545b3a299009eaa0352f168a462079a2154bc5a291809e6883156ce8a64207a181455b3a299009e860334d16a84620799214d345aa11809e6482ed570a86420798c13b55c2a19009e630330d74a86420790614c35d2a19009e41832110c0c089405202a007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe90caa4f0c0ca6e0ca8ec930ae6246862421811409140c40a206043021a007e009) a2aZ)
 (a2aU 0x8e2b0ca80a70ece90c4a0ca87024e64c426216f0d2a480639b60454c33a810a1d8d405530cea0426961500db44ba19280e6a909734cea820656e1885cd3b280a194f2609152eca642811498155b3ca298816484a116cf284602b4d920d345ba09a9059e3090d34ea04683978c143db52a0118d982a14d2f0a480273f8a4533c5a08192d16183241121088c40a0288451007e1c8) (a2aN a2aZ
 (a2aU 0x102ee0ca8a8f0c0ca86c430f06e4468a26421809405121082c109406402a007e009) a2aZ))
 (a2aU 0xce6a8acf0e0ca860ae42c70ca94e31244822641530eca864210660154c3b2a1900c198034f12ca82640ca42153c4b2a09813290836f30ca86240ca2215bcc32a1881328883512eca84620fc181544bb2a1180bf060350f2c8a4620fc141543cb229180bf0503530eca86420c692154c3b2a1900b1a4834f30ca86420ff8c153cc32a1900bfe303512ec8a4620d30a1544bb229180b4c28350f2ca84620d3061543cb2a1180b4c183411221140c08a4092007e247) (a2aN (a2aN a2aZ
 (a2aU 0x10c6ce80ecb0e08ca66b0c928b04a842642218034211110c0c40a0492060807e009) a2aZ)
 (a2aU 0x10cb06aece0ca8608a4ced086b30e4a8642422152f0ca68025c4d0453cc32898126eca034cf30a84063b0a2853b44a098296f08854cf12a240699f220c53cb299200d7450934f0ca64281ab9414d3b421a90861c49134ed0a64821611224d3b42190a849c485350cea640295c120d3c4b211a80ef6309512ec86a421438a44c533a19288502289314ce84602b688a0cc353a298817061a130f4ca64821418624c3d3219028da41858092051030c0c4091062007e248) a2aZ)))
 (a2aU 0x32c8a03b2c1a843b1214c1bb43929c9cb0a91a088454bb2a0918159205152eca8240656480d43cb22990816112150f2ca8426057c41543cb2a108195f10334d0ea42680573014d343a9098215cc0370f2c86a4203d2445c3cb2918a00c690570f2ca4620831a40dc3b4a1a9080f089170ed2a84260302215c3b4aa10818c0883152ec846a205598245cbb2891a0122605172eca2460848980c5b3caa190811c4a116cf2a468203d9224db3c291a080ca48536cf0a4680232920bc4d329a1080f2310f134ca64820310c243d4b2a09180c23050f52ca82406308c0cbd3421a9080ee2912f4d0864a202f8a24bd342a09180ac2852f4d0a824062b0a0bcb542299081141a0f0d52a68420320643cb542992080ec188f2d50a642802a8613cb542990820aa1838094110c0a2054007e426) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x8ee0ca8804ceb0e6ccb0870e846a4224621841403121084c20a0849034007e009) a2aZ)
 (a2aU 0xeac2e0c8a0ca8ac304e708ed308a44686242114f2c8a246183c40cd343a289184cb08356f0c8a426185300dd33c228118d72883572eca8604384180dbd4b2a188147c303156cea820474d8a0c535baa0811c32183811409240a2094052048407e108) (a2aN a2aZ
 (a2aU 0x10c4a0cae6a8ece6ca0e704ca86862422481803441110a408886044a032007e009) a2aZ))
 (a2aU 0x328c3832a1bacb1902412b1cc212b10cc121b8884c3d32a19083d9103350eca62840d93024d43b29892039ec05350eca60428b8b00cc53b29a090364a11314eca64280e7a814c53b29900a2e2a0350ed286a2408f22453c34a18a9023c88950ed2a6420870a20c53cb218a9035c50914f2c8642a0e5941453cb2a1081acc50314ed28a4260f51283d434a18a9036848914ed2a62048d4120c3d4b21a89035c3110f52c8624a0e58c143d4b2a0901acc3030f4d28a2460f50a83c534a1a8903682910f4d2a60248d40a0c33d4a1a90821e1910ed52864a208786243b54a990821be18384141120908492064007e327) (a2aN (a2aN a2aZ
 (a2aU 0xe08460ae480508c8ceaca8f2c70ca2266421821441210c049406083021a007e009) a2aZ)
 (a2aU 0xca4eeca6e0ca86104caa50ed0728462848221530eca86421bd600d4bc322989058d083730eca8264163220d5c3b22990865860336f0ca8462196140d3cc32a1900dc8303572cea82065918a0c5b4ba28099646183441209120c20a4091048407e108) a2aZ))
 (a2aU 0x3829b032a039c30a92b423b2ca41cc3a0a09118854c3b2a1908327803512eca84620c9448543cb298209323103730cea48260c92245bc34a818a1322883152cea24860c21825cd3b2909a0308605512eca42860b7980cd43b21a890254511750eca42680969415d3c3290a019ba503750cea68420931244d3b4289a10302489350cea280648d120cc53b2a189024c3216f50ca62480c08c15c53b2a0981234303714ce8a6420950a84c533a8921825a2892f4d0a240866e8a0d33cc2299082f21a16ed1286a240bc86454c3b2a19082a0183441211084c20a4090807e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2eea8c0ca8ee0ca6850c72a50248a6642214052411030a0c40a1092060807e009) a2aZ)
 (a2aU 0xcae0ca8a870ce0b046cd0e87306e468424221350ec8a6043aad00d44bb2281894a0a034cf128a46219b220cd3c32a1881618503350cea8620560120d3cc32a1881658303512ec8a40274a0a0d43cb2a1081c4e183841221105088c1092064007e108) (a2aN a2aZ
 (a2aU 0xc20ca0a8ec4e8d06cb08f3086284a662421803405241110c089408a062007e009) a2aZ))
 (a2aU 0xe82ce0ac60ca8650ce2ce90b286b046a8242114f2c8a064321c40d4bc32a091846308374f0c8a246131300dd33c2a0190ca6883572ec8a640330180d3dc3229009c7c303174cea80625148a0c5b53aa098141e183811441220a4092050448807e108) (a2aN (a2aN a2aZ
 (a2aU 0xacee0ca80ca6ce70a6b04f284d0648242281841403205120a2089064050807e009) a2aZ)
 (a2aU 0xe8caac6f0d0ae6e0ca8685308526a42682421512eca42861ba44254c3b2891a06e9105512cea42861ba42254c33a891a06e9085712eca86421ba2485cc3b29a0906e8911712cea86421ba2285cc33a9a0906e8891572eca280657414445cbb2818a15d0505174ec80426b76140d5cb3a8a0195d0491172cea062857412145d33a0109add8483536eca82605740c844dbb2982095d0309156ec84062b760c0d4db3aa09815d02a1136cea60825740a2455b3a1018add8283803421210c08a046401c007e288) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLLLRR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10c8a0eca4e90aa8ec0704cca68642286241821441110a409086024842a007e009) a2aZ)
 (a2aU 0x4eac6ceb0e0ac8a930c6d08ee730a8622442152f0c8a624179440d4b43a29810d3108372f4c8a260578a40dcb43a28981548883174ec8a462174180cdc3b229180c42483350eca84621538c0dc533aa1810d34283841421208c04a105401a007e108) (a2aN a2aZ
 (a2aU 0xeca0ca90e48c0c28ae70a8d0e422648642a14092051030a0c20a409104c007e009) a2aZ))
 (a2aU 0xe0c6a0ca80cb042f0ca8e672ea8528f028246421512ec8a6420f1601544bb229900bc580352f0c8a6240efc4154bc32298813bf10372ed0a82640efa215cbb42a09813be883316eca86420e89814c5bb2a1900ba2603750eca86420819415d43b2a1900a06503350ce8a4620819214d433a29180a064834f70ca86240908c153dc32a18812423032f6d08a2640908a14bdb4228981242283512ec8a6420d2861544bb229900b4a1834412090a0c20a1094007e247) (a2aN (a2aN a2aZ
 (a2aU 0x4ae0c6a0ca8ad08e6690e50ea886c224421821441105082a4088862051007e009) a2aZ)
 (a2aU 0x2b3832c00bab23b2a14a449933cac1a1891188544bb2899026e710372ed08a4261b82285bcb42990a06e4885512cea28461b498454c33a992086b860952f0ca20865341425cbc3211828e2450552ed0a28065b39245cbb4298a015ea489730cea4608385121544bb229009ea83216f30ca06843618c253cc321900adb0303512ce8a4027310a8544b3a1a809632291712cea068432a0a253cb421900ae30283712eca86043a906854c33a9920866c189730eca46083b0861544b3a9900a69e1838094212050c0c02a4091007e2a8) (a2aN a2aZ
 (a2aU 0x24ee90c60ca80a86ece6b15246ea6c842241841421203104a2091060854007e009) a2aZ)))
 (a2aU 0x100c8ae0ca86a8f06c0f2904b0c69246d0642422152f0ca68420b4600cd43b2299082cf421350eca86024b3500dc3d32992082ca90970f4ca8402694a40dc4b3a990a02c888570cf2a28604aea20bdd43289a10208609156ec8642a08e18145d3b29a0091ba60334cf08a4260af92835bcc2899202a4484f730ca68204a3920bc54b29a090296310f156ca64820ac0c23c5d329900a2883032f4d082a6409f0a433dcc2189281f4284ed712a604287c8a0b3cdc2291881ee1a0d2f70a486208906434c53a90a019b0183241105088c10a2054007e2c7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xa2e08ca0ca886b0eca502f0ec446c8264218054031210c0a2094060849007e009) a2aZ)
 (a2aU 0xd0ae8eb0c602cea70ea80ca872c90e26484421314eca20487a0c8144bd3280a11e8310972f4ca08247792445d343a82091c6489172f0c8042a741a215cbc320109ada6883374eca804277918855c33aa0109c644a1370ec840a27419224dc3b21018ada6483174eca82065818a84dd3b28a019536291350cea642812c0a15cbd32a09815361a170f4ca286058186454b43a91a084b01898214110c0c40a0850430207e208) (a2aN a2aZ
 (a2aU 0xeca0ca90ce8a090acae46c730e44682642214052031210c0c40a2091060807e009) a2aZ))
 (a2aU 0xc90f00ca6e830ca0b0e42ca850e6c26448621350cea842610dd00cc533a290984452036cf308a264110a40db3c5228118c3488312d4e8a26410c940d4bb42a09814264834d12ea82641100c0dbcb5229810c30283821141088c10a4062018407e108) (a2aN (a2aN a2aZ
 (a2aU 0xeac0ca80cb046b08ec8f30ad0e4842662421441221105082c10a089404a007e009) a2aZ)
 (a2aU 0x10c2e712ce0ca860c84b08d06a4330e864a422152f0ca86421c6d00dbcc32a1810e2aa036ed308a6043a9220cd3c32a1009e2050334ed0a8420730920c3d4b229009ef6303512ec8a62051c8a0cc353aa1009d541838092211050c0c1092064007e108) a2aZ)))
 (a2aU 0x2eca10e4ca90ae68cc0ea6468a52f4d28506482210f52ca864206044243d4b2a18901811050f52ca8620460440c54bb229908151089152ec8a624054421454bb229881151083730eca864205eb025cc3b2a189017ac05730eca862045eb00d44bb2a190816e909512eca862405ba41544bb2a188116e903730ec8a462039a225cc3b2290980e6885730ec8a420639a20c4d3b2a1188198609134eca842606618144d3b2a1081998603370cea84620271224dc33aa109809c485370cea8420627120cbdc32a11881883092f70ca84260620c14bdc32a1081988303316cea846203c0a24c5b3aa10980f0285316cea842063c0a0bcc53229188098188f314c8a4260260613cc53229081898183821441210a4052007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x8eb06e0ca80ca8a904ed06f0a4c42c266421809411204a028c06205401a007e009) a2aZ)
 (a2aU 0x4323832a43239c8831a139a40cab119a8910a853cc3290a01e30a094f30ca4260987a80d3c4b292081e309114f12ca4620987a40c4d3b2a0190dfe621530eca628418398254c3b2989205ca60512f4ca860437f94854bc329a09060e51152f0ca642817294154bb429a0904e849152cf0a628413a12254bb42990a04384854f2d0a62841480a24b53c2990a05082852d4f0a64029438a0d3b4c29a0905201912cf50a62481420614b3d429810a50e183805403211108c408a034007e268) (a2aN a2aZ
 (a2aU 0xaec0cb0a92e084eacd26912e704862446221821441211104c08a029404a007e009) a2aZ))
 (a2aU 0x2ecae0ca80ae8c70a704ccf08752870464824212f14ca84620ff4414bc532a1180bfd1034f12c8a2640b3c2153c4b2289812cf0836f50c8a6421012815bd43229900c04a036f30c8a6420b62215bcc3229900ad8883536ec8a4620fb98154dbb229180bee60312f6c8a2460fd94144bdb228901bf6503570eca84620a592155c3b2a1180a964834f30c8a64208d8a153cc3229900a362834f16c8a26409306153c5b22898124c183821411240c4090832007e247) (a2aN (a2aN a2aZ
 (a2aU 0x2a68cee0ca8810ca6506e30cea64c842a214052411030a0c10a2094048807e009) a2aZ)
 (a2aU 0xcaad06ee0850d08a6d2ae8c7270e4864224214f2d08a640364c20dcbc32a1810f02c036d12e8a2047b0a20c54bb2a1009c9060312f4c8a420756140c3cd32a1081dd03032f4d0a86025138a0d3b4c2a1081d52183809421241104a209104c007e108) a2aZ))
 (a2aU 0xe0ca80b0c8610c8a6ee8b04c68cb2e70426442214f12c8a6240dbe0153c4b22988136f803512eca8642083421544bb2a1900a0d08370f2ca84620db2415c3cb2a1180b6c90372cf08a2460bda215cb3c228901af6883172eca826409018145cbb2a098124060316f2ca86420da94145bcb2a1900b6a50336ed0a86240ba9214dbb42a18812ea4830f72ca84620ac0c143dcb2a1180ab0302ed712a824609e8a13b5c4aa0901a7a283409221140c10a401a007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x8ce06ca0c6ae8f0ca6704d0a8442a682421809403121084c10a206401c007e009) a2aZ)
 (a2aU 0xad0e90ec8a0a2ce708ec0ce8524b0224664821530ec8a62412f480cd433aa1018c7708372f0c8a26412f240dd343aa0118c76883374eca84063af180c5bd32a0118ebc503356cea82047150a0c535baa0091c54183821409140c10a404a030407e108) (a2aN a2aZ
 (a2aU 0xed064ea0f0c64e1046cb0488ca6a826428218034092051210c0c20a4019007e009) a2aZ))
 (a2aU 0x102ca0ea8ca8d06ec104e30ea4ca864862642152ed0a8462145500d433ca29180d130836ed30a8064344240db3c4aa0190d0e883152cea8204743180d435ba29180c2a5034d16e8a24613f8c0dbcb42a1810d0a283805241120c20a104c018807e108) (a2aN (a2aN a2aZ
 (a2aU 0xacf0ac0ec8ae0ca86904ad12c64864246221803409241120c2094089060407e009) a2aZ)
 (a2aU 0xe2c900ca8f0c8a090e4a708d52e4c66a446221730ec8a2461cc600d44bb2a1900de7083712ec8a046326a20cdbd32a1810f28503572eca864219d920d45bb2a1810f2e303516eca86043960a0c5cbb2a091847e183405221140c20a4091060807e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLLLR : E19B.Tree :=
  a2aN a2aTLLLRL (a2aU 0x10aec28e8104cab08e6c0ca86d270e32864e642421350eca846203dd024d43b2a10980f7405350eca842063dd00c4db3a299080f5209136ce8a62403d48144db3a298810f5203152cea864203cc22454b3aa18900f3085152cea862043cc20d4db3a299080f0a09536ce8a62403c28154db3a298810f0a037350c8a6420262425cd432298900989057350c8a620426240dc534a299080ee889714d28a62403ba215c534a298810ee88316f2ca864203b14245bcb2a18900ec50516f2ca862043b140cdc33a29908096489370ce8a6240259214dc33a29881096483516eca864202f0c2545bb2a18900bc305516eca862042f0c0b3cd5aa11880b6188cf356a842602d86133cd5aa10818b6183821140c4062029007e3c6) a2aTLLLRR

set_option maxRecDepth 100000 in
private def a2aTLLL : E19B.Tree :=
  a2aN a2aTLLLL (a2aU 0x12e2c8b10a92c4ee0ca860a506c8c693054e507264221134eca684201bc84454bb29218806d209152eca482601b481454bb29208186d20312f4ca4862017c4244bd329209805f10512f4ca4820617c40cd3c321a90805109134f0ca48620114224d3c329209804508534f0ca4820611420dd43b2a190806ac09750eca862401ab015d43b2a188106ac0374f2ca684201a2425d3cb29a09006890574f2ca682041a240dd343a1a90806689174d0ea486200e2225d343a9209803888574d0ea482060e220d5c3b2a1908064621570eca864201818255c3b2a1890060605570eca8620418180d5c33a2990803a4a1570cea846200a92255c33aa109802a485570cea842060a920cbdc3229908062321374eca46820170c24dd3b2918a005c305374eca46208170c0d45b3a2990802e2a1374ce86a420128a44d5b3a91a0802c289356cea462800b0a14d5b3a9188202c28370f2ca864200d06855bc329a10802818956f0ca682400a06155bc329a081028183821440a4051007e545) a2aTLLLR

set_option maxRecDepth 100000 in
private def a2aTLLRLL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x32c39b280a3b323c1994a2bd44b29219090a844d3b2a1810e2d0a1152eca684038b4245cc3b209a8172a909712ec8620a5caa415cc33a09a816b8889712ce8620a5ae22154c3b20109af1c883350eca84603ce1484d43b291a00f30509350eca84603b4128454bb201289efe489152ce80642bc7920cc53b292018f38311314eca64083cc0c14c53b292018ed0291134ec8402a7bf8a144d33a18092f1e283350ec8a6205578684c53b21a80955e191512ec864a032206254c3b211828c88185841405209102c10a2064007e2a8) a2aZ)
 (a2aU 0xe0c6a0c4ae0ca88eb0c6b26ed3068482462421370ec8a264162d00cd433a28990589083734ec8a462159280dcc33a29180d2a88316f2c8a60435d140d3c4b2a180954e303714eca820650c0a0d43db2a0811cf2183821211140c409046084a007e108) (a2aN a2aZ
 (a2aU 0x2ceaa6d10e8ce70ca0ca868ad068442e241405241110a029088a06204c007e009) a2aZ))
 (a2aU 0x1082a8ea70ce0ca86070ca8af0c53084246c422152f0ca86240e5e0154bc32a1881397803350ec8a6420e55014d43b229900b954036f14c8a246080a415bc53228901a029034f2d08a2460b4a2153cb4228901ad2883174ec8a6240e018145d3b229881380602d730e8a2460af92135cc3a28901abe4830f74c8a6240e48c143dd32298813923032d4f0a842607b8a14b53c2a10819ee282f2d70a842609d8613cb5c2a1081a761832091210c0c40a2051007e247) (a2aN (a2aN a2aZ
 (a2aU 0x10ace90ca0a6ce0ca86cf04b0e484862264218034211050c0c088a064031007e009) a2aZ)
 (a2aU 0xeb0c820ceaec6b00ca8912a4c52e7042686421314ce802a65b2c2244d33a081a96cb085734eca824072e2485d43b298a0160c909752ec84062b6a240dcd33aa0901dfc8a1750cea628052f2224dd3b28a011cb8511570eca260858314155cbb20109ada8503374cea280477f12455c33a898214bc485136eca86205840c84c5bb29a009610311734cea840634d0684dd33a92180d34191712cea028651606245cb3a881a1458185811421140c40a0460828207e248) (a2aN a2aZ
 (a2aU 0x10c8e0ca8a90ec0ca86d084ee470462a26421809405121082c109406202c007e009) a2aZ)))
 (a2aU 0x382c230c032923b21c2832a1230bc42b99909908543cb29a1081af8116f0d2a426806be015cc3b2a11881ad80314f2ca864206bd083dc34a891a01af405370eca486206b500cc35ba990a01ab104ed370a862406a440d45cb29a0901aea116f4d2a428606ba82545b3a989201aca034d0f6a286406aa2454b45a892181a88831572ca862406b9883dd34a892181ae609156cea264806b180b543daa09901aa4a134d16a428606a120cc55ba992081aa308ed570a864206a0c0cc35d2a19081a6183241088c4092051028407e2a7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe82e0ca86b30e0ca64ed032d0866c4a42281821405203140c0889064032007e009) a2aZ)
 (a2aU 0xb0ec80e2b08ed06a610ce330acca86624844214f2d08a246119480cb43d2a091847508372f0c8a426119300dc353aa109847490352d6e8a04636e940cc33d229810e544836d14e8a0643950c0c34bda29018dba283821441110a4088862018407e108) (a2aN a2aZ
 (a2aU 0x10c60cea26e8ceb0c80ca872290e8a24644218414032050a0a2091064050807e009) a2aZ))
 (a2aU 0xca0aec60b0ec84c6f0a829270f44c8f28624241530ce8a6240f1c2854c33aa0811b3108350f2c862a4105a4254c3b2a0189414903512ce826a40f0222544b3a989203ca885530cea80624c9a20c4d3b29a090408611134ec8642a1039814d43b29890240660334f0c86a240fb14454c3b218a903fc50934f0ca64028fa140d4c33a9a1082e8491530cea62840e812254c33a989203ba485530cea80426b8920cbd432289904103212f50c86a241010c44bd4329810a400303512ce8a2640dc0a8544b3a9a108366291512cea62480f70a1544b3aa0109b6228350f2c8a4260ea06853c4b21a8902ac1914f12c862a40c0062543cb2988122aa183811441209104c20a4007e387) (a2aN (a2aN a2aZ
 (a2aU 0xcaceb0ace8068b0e4eca930e8c864246221821441211104c089028c062007e009) a2aZ)
 (a2aU 0x10eaaed0210ac8e08ca653082cc8a7284626421530cea86403c3c80d4bc32a0901eb090352ed0a82407bb220cd3c32a1009ea850334ed0a84027b3120c4d3b2a18816ca303134cea86205a98a0d4c3b2a1009cdc1838054091410a0c20a4061007e108) a2aZ)))
 (a2aU 0x283a34382329043229ba4b39191acb21c4ba9908884c53b2a1908151221314eca8642051c814c53b2a190094720330f4ca86420544484c3d32a190814710530f4ca8640251c40d44b3a11a88148a09530cea6284044a8154c33a98a01112a0350d2e846a205224254b43a98a1011290552d0ea6280444a40dc3b4a918a014288570ed2a4620850a20c54bb2921880e6611350cea46820439824d433a921880b2605350cea486022c980c53cb2921880e651134d0ea46820439424d343a921880b250534d0ea486022c940c53b4a1298813e49114ed2a268404e921453b4a89a0113a482f14d28a46203e8a843d34a1a9080dc290f14d2a62480240a13c534a98902090282f0d528a46203e86843b54a1a9080dc190f0d52a62480240613c354a98902090183811441088c2034007e426) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe0ca8912eab0c66a2c10c62ae8c6422484e1821109090c04a026204c034007e009) a2aZ)
 (a2aU 0xf0a10ca28ecb270af0c60c8a5122488246462150cf2a8604365420d3cc32a0901e02a036f12c8a260581240c4d3b2298095fc60312f4c8a620579140d4bb42298814444834f2d0a860252b8a0d3b4c2a1009c62183805421209140c408a031007e108) (a2aN a2aZ
 (a2aU 0xc6ea10aecae8cec8a0ca870e48824624261821241110c408846025082a007e009) a2aZ))
 (a2aU 0xae10aec688ed06ae08ca472a30d250c224684210f34ca84260f6c483d4c32a0091bd9103350ec862a40f5b024d43b2a0091b9cc03314ec86a240d9a844c53b21928839aa09314eca82046b9a80d4bb42289183828a14f0d286a420d0a2454bb42a0091a1088314f2ca62840e5142453cb29892035a50514f2ca60428b4140c53b4a18928358484f50d2a62408b1120c3d4b29a0902d83110f52ca62840e40c243d4b2989202dc3050f52ca60428b18c0cbd3429a0902ac2912f4d0a62480d48a13cd342989022922832cf508a4620de86843b54a9a1083401910ed52a642808386143b54a9900a20a18380541124108894062007e347) (a2aN (a2aN a2aZ
 (a2aU 0xa8ce0ac808ca4708ecd30a8a50e2e46642218034211050c0c08a405102a007e009) a2aZ)
 (a2aU 0x106ecaa8d300ec42d086e0ca87230e428464a2114f2c8a264173c40cd3c3228118d43083752eca8264173a80dd43b2a0118d42883570ec8a426199180cdbc32a1098664503156cea80427148a0cd35ba28109c52183811421240c4092048830407e108) a2aZ))
 (a2aU 0x3832a030abc3a1ab01c322aca1b93449099092084c533a8a11830d203512cea48620bec24544b3a92018af5083750eca64820c7b025d43b2a118831cc03730eca84620c5a485cc3b2a099031490334f0c86a420909444dc3b2190a81d850552f0ca4082675940dd3b421289831a49156ed0a42860bf9224d3b42189282a848574ed0a46028a9920cc5bb2290982fe3212f70c8426a0b08c153cc328190a2c03036f4d0a86240938a85c533a98a1021c2896f4d08264a0738a153db429180a1cc2834f12c8a4620ad0685434ba129882ea191530eca62480a00615b3c4a92081a7e183805421108a108c064007e327) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xc80ce2410aceec86b0a330d08e6a648264218034092051410a092089064007e009) a2aZ)
 (a2aU 0x323832a23c29b02c321b11c3ca1c11928908854bc321a8096a3411712ec862a4161a825c4bb218812df0a034cf308402a79b22153b44a09902e7888314f2c864a035e942453cb219028dec505350ce86a241a61244d433a190a858248534ed0a642099a920cbc532298096723214f12c864a03a08c24c533a2989054a2a1314ce86a241420a44c533a9180a45e28350f2c8a62416f8684c353a190a8460185841205103088c2091064007e228) (a2aN a2aZ
 (a2aU 0x102c04ecae08ca90acca68f270e2864a264218094032050a0c10a4054032007e009) a2aZ))
 (a2aU 0x2caf080b2cc08b0e4f30a70ecab0684866242152cf0a8462121500d433caa1180cb50836ed30a8064325a40db3c4aa0190cb2883152ce8a20471b180d435baa1180c1c5034d72e8a2407160c0dbcb4229810cb0283805221140c20a104c018807e108) (a2aN (a2aN a2aZ
 (a2aU 0x8ad068cee0c6a0c6e4ca8f2b044262a4821411205120c08a2094064018207e009) a2aZ)
 (a2aU 0xce0ac692cb0e20704ceb0c8652f02886a24421512ec8a2407b8240d44b3aa0811f20883512ce8a02478b180d4c3b228109eb4503530cea80247c4920d44bb2a0109efa303512cea80247c10a0d44bb2a1009d94183811421205141088c40a2007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLLRLR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2ed0e08ca6ace0ca84f0acd0ae4682648218212110c0c0494060852028207e009) a2aZ)
 (a2aU 0x6eb2cac4f0e08ca090caec8707304a82462421134ec80a26574c84454bb20109add1203530eca08247374244d433a89021ceb08572f4c8a024773a485c3d32100a9dcc90574f0ca82047452285d343a10829da488516f4ca028477294255b43a89201dc2489314eca82461720c844d3b21a8905c6311314eca42861710c244d33a2891850c2a1752eca68241660a45c4b3a10a984f8289809421140c10a4060418207e208) (a2aN a2aZ
 (a2aU 0xeac0ca8c430e08ce2708eb30aec8642642a14412031050a0c10a0894062007e009) a2aZ))
 (a2aU 0xe0c6a0ca80ca250ea930e6f12683306c48246421512eca86420ef601544bb2a1900bbd803512cea84620ca421544b3aa1180b29083730eca86420ca2415cc3b2a1900b28903512eca86420d7981544bb2a1900b5e60336f0c8a42608e1414dbc3229081a3850356ed0a824608e12155bb42a0901a384832f70ca842608e0c14bdc32a1081a383034f6d08a24608e0a153db4228901a38283512eca86420c3861544bb2a1900b0e183421241110c40a2088807e247) (a2aN (a2aN a2aZ
 (a2aU 0xeca900ca88aecf0a8c1068aeac6642624241421203090a409088a060454007e009) a2aZ)
 (a2aU 0x4d00cb0086ec2eb284cd06a932304e8a264621512eca80643b84485cc33a82118ee0891530cea46821b41825c4bb2990a06d0605512eca64209ad980dcbc320a99061e511730ec8246a18a94154bc329081a4a050372ed082a641849245cc33a09a906cc48952ed0a420697c120d3cc3228918612321512ec8624a1b30c15bcc32891825f03034f2d08a2461878a8544b3a10a9862a2896f2d0a24609280a0d44bb2a19086c01a1730cea68241b0064544bb299082678183803441211084c20a4090807e288) (a2aN a2aZ
 (a2aU 0x24ee906c10caeae680ca9526ce4a8c624421821441205102c08a4052031007e009) a2aZ)))
 (a2aU 0x34239a9bc32a02b9a42432b841bb32a19089108543cb2921881f78116f12ca624807de0154c3b298a101b180314f2ca846209ed083dc34a8992027b405370eca486209e500bcc35aa10982770a0cf136a462807b420d45b4a9209827aa116f52ca628409ea82545bb298920278a03512d6a268409da22543cda8a1181ec883156d2a842607d9883dd34a89a101f6609174cea482606c180c53db29892027650514d72a826407b140cbd5b292188276310ed572a648207b0c0cbb5d2a1188274183241108c4092049028407e2a7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xeca0ca890aec0b306e4ce8a70ec4268642214032051210c0c40a109084a007e009) a2aZ)
 (a2aU 0xec90cea6e0ca8610c8b0ea4ca847264242821530eca206499fe00d4c3b2a018956f0a1530eca60825294225cbc328209956e89172f0ca06285292214dd3b29a09067461116f4ca864219d1484bd5b291a0847c3090f74ca642811f0c143d5b299082566303314ec82a4618f0a4454bb289a01636289350eca26085948a15c3d322899063c1a174f0ca62805948625d3cb298821636185405241110c08a2094048207e208) (a2aN a2aZ
 (a2aU 0xeca0ca90ec6a0ae8cc8a4f284708462462214052031210c0c10a4090862007e009) a2aZ))
 (a2aU 0x408eae06ca082b0cea308706cb2e7026c844214ed30a426810a44153b44a90a18429089730eca684210a3045c4bb2a1908428a2114f6ca28605099444db53a980a142650552f0ca2604909140c53b5a8a01942649136cf4a608250992254bb42899024244830f56ca82605098c84b5d3a818a14263054f30ca62049090c0c3d35aa08194262a12d6f4a06825098a253cb42989024242838034212109088846401c007e208) (a2aN (a2aN a2aZ
 (a2aU 0xe2c10ca8e70ca906ac0c6a8cf02684a244218034211050c0c088a061034007e009) a2aZ)
 (a2aU 0xe08c4026ce0cae6870caf0a492a70ca2684421350ec8a64036ac80cd43b22990852308374f0c8a46036aa40dd3c3229188522883570eca84063b1980cdbc32a0118ec6503370ec8a62411a8a0d5bc322899046a183805409140c10a404a032007e108) a2aZ)))
 (a2aU 0x10ce6ae0ca86b270ce80f28650b0682cc5302248421530cea864206560254c33aa1890195805530cea8620465600d4c33aa1908193209530cea8624064c8154c33aa188119320350f2ca8462035242543cb2a10980d490550f2ca8420635240d43b4a2918813688950ed28a42604da21543b4a29081936883350eca864203f1824d43b2a18900fc605350eca862043f180cd343a2990814850934d0e8a6240521414d343a2988114850334ed0a86420551224d3b42a189015448534ed0a8620455120d44bb2291880c4309512ec8a4260310c1544bb2290818c4303512cea84620418a2544b3aa1098106285512cea84206418a0d4b3c2291880dc18952cf08a42603706154b3c2290818dc1834111410a0c20a4007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xc20cae880ec670eacb0ec2f0866a8424421841403121084c20a085102c007e009) a2aZ)
 (a2aU 0xca0eb08e0ca4a90e2cc9124726b0268242461314ec8a62418b480dcbc32a0901e32903730cea824078c220cd3c32a1188578503350cea862417a920cc53b2a1009d74303134cea84207798a0d4c3b2a1081c361838054211090c0c10a2064007e108) (a2aN a2aZ
 (a2aU 0xce8e0ca8e708c0c864870c92b0e6a42422a1809403221104c408a061034007e009) a2aZ))
 (a2aU 0xd28e2b0e4c60f0ac840d02f30e86ca86464a2821512eca86420c8441544bb2a1900b21103512cea86420c8421544b3aa1900b21083730eca86420c82415cc3b2a1900b20903730cea86420c82215cc33aa1900b20883370eca82460f41814dc3b2a0901bd0603730eca84620721415cc3b2a11809c8503730cea84620721215cc33aa11809c8483512eca84620720c1544bb2a11809c8303512cea84620720a1544b3aa11809c8283809421240c40a2019007e247) (a2aN (a2aN a2aZ
 (a2aU 0xe048c06d080ce8a8caeca8b12e4a26426421821409240c40a105023041a007e009) a2aZ)
 (a2aU 0xcaad0e30aec880cea4724d0e8f0328624462134f0c8a6043ad440dcbc32a0901df090372ed0a824079ba20cd433a280996fe60336ed08a402762920cc53b229009e56303314ce8a4027790a0d4b43a29009d3c183821409241084c40a1052007e108) a2aZ))
 (a2aU 0xa50c0ca8e690ecb00eca452ec692b0e66824221530ec8a2640d9d0154c3b22898136740352f0ca82640b644154bc32a09812d9103712ec8a64208f2415c4bb229900a3c903730cea86420d4a215cc33aa1900b52883314ce8a6420d81814c533a29900b6060352ed08a62408192154bb4229881206483516ec8a2460d20c1545bb228901b483032f4d08a42608b8a14bd34229081a2e283530ec8a64207d06154c3b2299009f4183841221090c20a0854007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x8ce06ca0ae708f0ca6704cd08442a682421809403121084c20a106401c007e009) a2aZ)
 (a2aU 0x2b432bcb832a32ca41ba2c99149a4219090884d3c32298906ab12134f0ca68025acc4454c3b201289ca890952f0c8064a37aa4154c3b20109ad78903530ce804a639ba2254c33a0992867e885152ec80624bae980cdbb4228811ea84a136ed08240a7ac121544bb21a908674311512ec864a21988c2544bb21900ae94303350ce86a205758a4544b3a1928849228952d0e8a60258f86854b43a1a80954819152d0e864a034c0624d343a19028e4a185841409205082c10a2054007e268) (a2aN a2aZ
 (a2aU 0xc0cad032ae8090ea64eca8d06f28426a64218094032051210c0c40a2091007e009) a2aZ))
 (a2aU 0xc8ae10ac88f06cae0b084b04c8ca626446221530cea846213ad00cc53b2a1180cdd2036cf50a826053a240db3c52a09814e688372f0ca8604339140dcbb4229810ce24836f14ca86403380c0dbc35229900cde2838051410a0c10a2064018807e108) (a2aN (a2aN a2aZ
 (a2aU 0xec40ca80ea4c8af0cd06e52649086a264221421203141084c40a2091060807e009) a2aZ)
 (a2aU 0x3ab123b2830c2b822b29a43510c9c218989105cc3b2901a0f2b805530ec802a475ec22544bb288121e27085512ec82064b5dc20dc4bb2a1810e008a1730ec86a241aba245cc3b2918a06ca884f712ca62049ca140cdd3b2a0811ec64a1172eca62049af120bc5cb212988726310f370c846a21c88c2455bb2a1900f002a1136eca68421a20a444dbb219288682289356eca084272306454dbb280a11d4c189734eca02487580614dd3b28091a550183411241120c08a0294060407e268) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLLRL : E19B.Tree :=
  a2aN a2aTLLRLL (a2aU 0x2b43a1b23a94c40a34abab9a04c1bb4c1928919084c53b2a18900a5205314eca8620429480c3d4b2992080a31090f52ca648202844143d4b2992008a11030f4d2a6482027c2143d34a9920089f083536ce84a620272845c533a98a1009aa05714cea6280426a80dbd4b2921880989117152ca4682025a425c54b289a100949057152ca2680425240dbd34a92188092891714d2a26840242215c534a89a01090883356ce8a46202718845d33a89a1009a605174cea2680426980bdd4b2a11880985211752ca648202594245d4b298a100945051752ca6280425140bdd34aa11880924a1174d2a628402412145d34a98a01090482f30d68a4620238684bc35a1298808e1915316ca862402186154c5b2a1881086183821410c4034028807e3e6) a2aTLLRLR

set_option maxRecDepth 100000 in
private def a2aTLLRRL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x4ec0cb00ae4c8ed28a48c630314f26826a624152f0ca86025b8420dbcc32281896e0883530eca86403cb180dcbc32a0981730503530ec8a6403a0120d3cc3229881730303712eca84603a00a0d43cb2a1900ef4183805409221140c40a1092007e108) a2aZ)
 (a2aU 0x106ac0ec8ace084b06b0e8b0c4ca86428624214d2f08a462169480d3c34a291885a30836ed30a8064368240db3c52a0189520883570cea8604366180dc353a29180cfc50370cf48a642167920dbcc32a1810c2c303805441120c20a102c018807e108) (a2aN a2aZ
 (a2aU 0xeca0ca90ac6e08b0c4c8eb306ec846246221441203121084c10a4090862007e009) a2aZ))
 (a2aU 0x8eacb28ce2050ecac08e70eb0290ca864626421530eca82460eae0154c3b2a0901bab80334f0ca84260ead014d3c32a1081bab4034f70ca864208728153dc32a1900a1ca034d12ea86420b22215344baa1900ac8882f516ca84620871413d45b2a1180a1c502d530ea84620b2121354c3aa1180ac84830f74ca86420e98c143dd32a1900ba6302cf730a842607c0a133dcc2a10819f0282ed370a824607c0613b4dc2a09019f01832091110a0c2094064007e247) (a2aN (a2aN a2aZ
 (a2aU 0x40aec0e6caeca60ca870caead082868442218094112409408a060452028207e009) a2aZ)
 (a2aU 0x1082ce708e0ca8608a6f0b084d30264a46c4221350eca86421b6500dc4bb229900ecea036ed308a2407a7a20cd3c3229009cce50334ed0a8402729120c3cd32a1081e94303512cea842072d0a0d43cb2a1081e4a1838052091210c0c2091064007e108) (a2aN a2aZ
 (a2aU 0xce8ecacf24e0ca87290c5304eaa862642218054212090c0c40a1092060207e009) a2aZ)))
 (a2aU 0xe8d10ac2e8e090c6a0c8a4cf08724b02264462152f0ca8642091e0154bc32a1900a4780350cf2a8642083c215433caa1900a0f0832f50ca84620912814bd432a1180a44a032f16ca8462090a414bc5b2a1180a42902f350ca864208b9813cd432a1900a2e602f516ca82460901413d45b2a0901a4050314ed2a824606b921453b4aa09019ae482ed7128a42607e0a13b5c4a290819f8282cf370a862408f86133cdc2a188123e183421241108c408a031007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xa6a0ce4e0ca870c8e906cb0ae4824c62421809405121082c408a061034007e009) a2aZ)
 (a2aU 0xe0ca804af0e06aca90c6c870b2708e64282241530ec8a64039dc80d43cb229900e75103730ec8a246120280dcc3b22891853088356f2c8a604383140d5bc3229018c4e483350cea824616e0a0c4b53aa0099606183841409084c2091064032007e108) (a2aN a2aZ
 (a2aU 0xe28e0ca8690ec0ac64a30f30a6c6a4c42281809403205120c408a061034007e009) a2aZ))
 (a2aU 0x2bb3832a3cb422980ab1c2429b11954c3992089054c33aa091841b0a1530cea84602f0c20d4bc3210a98418909512eca6248105a4153c4b29018a414903530cea62840f1222544b3a98920332885530cea04286cba20cc53b29a09040e611350eca6240903180cd3c329a1083fc51134f0c862a41049424d3c32990823fa503530cea68420c792454c33a98a103b2489530cea80426c7120d44bb2298904103212f50c86a241008c44bd432190a840a305512eca84027000c0d44b3a289183ac2a1512cea68240e68a4544b3a989203d6285512cea80246e60a0d4bc32290983d41a14f12c86a420d486453c4b21928836e1894f30ca62480d606154bc32a0811b50183811405209140c20a4007e3a7) (a2aN (a2aN a2aZ
 (a2aU 0xd0ae406e4e650ca8ec0ca8704ce862a28241441221090c029088a060434007e009) a2aZ)
 (a2aU 0x10ad06ecae0ca8608c4aeb0c68f2d048642422152f0ca86043c5500dc4bb2a081957ea034ed308a2047ab220c53cb2a1009ea6503350cea8620527920c3d4b2a1809692303512ec8a6205130a0cc353aa18095141838092211050c0c4092061007e108) a2aZ)))
 (a2aU 0xa12ec86070aec2cf04a8e0430d2904aca864428621314eca8642059c824c53b2a1890167205314eca8620459c80c4d3b2a19080c9109134eca862403244144d3b2a18810c9103134cea864203242244d33aa18900c9085134cea8620432420dd43b2a1908166c09750eca8624059b015d43b2a1881166c03752eca86420322425d4bb2a18900c8905752eca8620432240dd4b3aa19080c8889752cea86240322215d4b3aa18810c8883570eca864203214255c3b2a18900c8505570eca8620432140d5c33aa19080c8489570cea862403212155c33aa18810c8483316eca86420320c24c5bb2a18900c8305316eca86204320c0cc5b3aa19080c8289316cea86240320a14c5b3aa18810c8283821440a4062019007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x70ec40ec48c0f0690eab0ecca68a82264421821441210c02a405042a018807e009) a2aZ)
 (a2aU 0xaec2e0c8a0ca8ad0e4690e2d2650e4682642114f2c8a264175440cd343a2899051d083750eca8264189300dd33c2a0819622883570ec8a460388180cbdd32a0901d4c303350eca86241458a0d43db2a0109c3a183811405240a089205404a007e108) (a2aN a2aZ
 (a2aU 0x104c0aec8e70acec860ca86d290468a242241821441203084c0891062034007e009) a2aZ))
 (a2aU 0x8ecae0ca908ea6c0b0c84d2ea42f30262644621350eca84620f75014d43b2a1180bdd403530eca84620c644154c3b2a1180b19103714cea84620f72815c533aa1180bdca03712cea84620c62215c4b3aa1180b1888356f0ca82640c094155bc32a0981302503350cea82640b09214d433aa09812c2483714eca82640b08c15c53b2a09812c23032f6d0a82640c08a14bdb42a09813022834f2d0a82640a606153cb42a09812981838112410a0c4092060807e247) (a2aN (a2aN a2aZ
 (a2aU 0xcaa0ec40c8b070ce8f08ca84b08246624218054031410a0c089106202c007e009) a2aZ)
 (a2aU 0xe70ca0ca8108acca650ef2a87128c448262421530ec8a4621be600d4bc322990861b08372f0ca824616ba20d5cbb2a1900ef660356f2ca86403a2140d3dcb2a188154c303134ec8a06258e8a0dc3d32a1809652183405241108c40a109204a007e108) a2aZ))
 (a2aU 0xcacf2a860a6d02e8d0ea40f270330a488642421530eca86420cd60154c3b2a1900b35803530eca82460ca24154c3b2a0901b28903530cea84260ca22154c33aa1081b28883152eca8426078981454bb2a10819e2603350eca82460b71414d43b2a0901adc503350cea84260b71214d433aa1081adc483314ec8a2460b70c14c53b228901adc303314ce8a4260b70a14c533a29081adc283530eca842607686154c3b2a10819da183441221111088c20a4007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcec90ac0e8406aeca924312f0282a8646421803441221109084c20a4061007e009) a2aZ)
 (a2aU 0x432339a43832a182c39a2142b4c1b12918908854bc321a9086b34114f30ca26841ac282533cc2a10986a48a14ed128264a1ab2214d3c3219280d7450914f2c8642a179941453cb2990824a250334ed086a2058b9244d433a19028ca4485350ce86402b62120cbc53291a00e8a3094f12ca64209990c0cc533a1a810d20291314ce86402b1c8a0cc3d322989063e1a150d2e8642a1670614c3d321900ad32183803205141088c4091062007e228) (a2aN a2aZ
 (a2aU 0x286b0ee0ca80b0c86c506f2e250c64a842218054212091030c0c10a2054007e009) a2aZ))
 (a2aU 0x40ab042932a33b83229a4329b3c8921909890543cb292009cbf11134f0ca084272cc244d3c328190a4cb083750eca80427343085d43b211a884cea0956d0ea802473092855b3c2900a1c9c48556d0ea4026933120bd5c3211a80cba308f570c8624a1230c1455b3a192884b0289174cea426811a8a15cd33a18902cc828370d4e8a02650b0684db53a02990c2619136f0ca468030c8624d3c3219028c1e1858054092209028c061054007e228) (a2aN (a2aN a2aZ
 (a2aU 0x10ac0cf08e0c2ad0ae4b3072a68e684242681805421203108c408a061034007e009) a2aZ)
 (a2aU 0xcae6f0ace0ca8090c6aa930e5264d08642422134f0ca86025c5440d4c3b2298816a8903530ce8a6205a8220cd43b2a0091eba603350ce8a20475f920cc53b2a1009e82303314cea84027970a0d4bc3229009d141838054092210c0c40a1052007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLLRRR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xaec102acae70cc0502ef086ca848246468218034211050c0c08a2064019007e009) a2aZ)
 (a2aU 0xac4ee06ca0ca8e70a8cca9072e90486224421350eca8246176c80d4c3b22891852908356f0ca842617cb00dd3b42a1018d8888356f0ca8462179940c3dcb229081dc6303172cea82065100a0cc35ba29081db8183841421110a0892064048407e108) (a2aN a2aZ
 (a2aU 0xe8d0a0ae8c8aec0ca8d270f06ea462622441803441110a208886044a034007e009) a2aZ))
 (a2aU 0xf064a0ca900ae62ce8b2c452ca8702e7282c4621512eca86420f2e01544bb2a1900bcb8034f12c8a6240cb44153c4b22988132d10370ed28a2640cb2215c3b4a2898132c883174ec8a6420ed98145d3b229900bb6603750eca86420809415d43b2a1900a0250334ed0a82640cf9214d3b42a098133e4836f50ca86240cf8c15bd432a188133e303314cea84620808a14c533aa1180a02283512eca86420a8861544bb2a1900aa21834412090a0c10a4092007e247) (a2aN (a2aN a2aZ
 (a2aU 0xcaf020685064ececa80ca8628d0864a2e241441221110c029088a06042c007e009) a2aZ)
 (a2aU 0x90ecb0ac8e0e8ac4e1304cc708ca86624246212d4f0a8062570c80cb43d2a018951f08374d0ea8460369300dc353aa1180d5490352f0c8a604345940dcbb42a1810e504830d36ea846038e8c0c3cb5aa1180d9e283805411120a208c064018807e108) (a2aN a2aZ
 (a2aU 0x2ecc8e0ea4ce0ca8b0c86947250a86464221803421209140c40a1092060407e009) a2aZ)))
 (a2aU 0x10e0ca860ace630a870ec0e4c32c68b04e4284621314cea864208fc814c533aa1900a3f20312d4e8a46208fc4144b53a29180a3f10330ed4a86420bac214c3b52a1900aeb083750eca86420753015d43b2a19009d4c034f1728a6420a6a4153c5ca29900a9a9034f1368a64209222153c4da29900a48882f5712a84620a69813d5c4aa1180a9a602f5316a84620921213d4c5aa1180a484830f74ca86420710c143dd32a19009c4303811408a405202a01c007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x8c2ed0a6e0ca804e2cca930a6e4a6284621421241110c40a2090860418207e009) a2aZ)
 (a2aU 0x41bab2bb4100bb2b421b81b2a4c12b8a11a10854bc328a011de311152d0ea082478242454b43a8189268f083714eca40827a4a825cbd3228901e8892170f4c842a07a1a4245d3b2900a1e90605570eca820476912855c3b290821c82485570ec86204b54920dd433a8a11853e291750ce824a61428a25d433a091a85c028552d0e8a46211a8684c3d329a0095ba19130f4ca628053d8624c3d3298821524185805409220c108c054030207e228) (a2aN a2aZ
 (a2aU 0x62c0caed0a8086ecb30c842473084ae64221821409241082c40a1090462007e009) a2aZ))
 (a2aU 0x301a3c2b3a3a41b014ba2a2b1c9c3b0a911888454bb288211c8b209152ec82046b22480d4c3b288211c45089530ec8204a70dc215c3d3290821c8690574d0e8a0247212285d343a100a9c8288516f4ca480272014455bc3229009c764a136d0ea48027141244dd3b20a91847e311752eca268411f0c244d33aa109846c2a1350eca28065120a455c3b288219456289811441120c08a4060418207e1e8) (a2aN (a2aN a2aZ
 (a2aU 0xcc8e700ed068a4e70a10ac6b08ea284642218094032411050a0c4089032007e009) a2aZ)
 (a2aU 0x28cec06ea0906d0ac4f052a6ca7284a628421530eca8264157440cc533aa11886eb083750eca86421baa40dc4b3aa189055c883374eca86403c7980cdd3b2298904ce503156ce8a2641338a0c5d3b22990846c183805421210c08a204c034007e108) a2aZ)))
 (a2aU 0xeb2ce0ca8b210c864e9306c2c6a290a53066244214ed308a46206544253b4c2290981951054ed308a420665440d33c4aa11881950894cf12a8426065421533c4aa1081995083730ec8a4620653025cc3b229098194c05730ec8a420665300dc4b3aa1188194a09712cea84260652815c4b3aa1081994a03512cea864203f982544b3aa18900fe605512cea862043f980d434baa190815650950d2ea86240559415434baa188115650352ed08a64205292254bb422989014a48552ed08a620452920d3cc32a190814a3094f30ca86240528c153cc32a188114a3034d0f28a6420558a25343ca298901562854d0f28a6204558a0db3c4aa19080fe1896cf12a862403f8615b3c4aa18810fe1838114412209408a007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xace0d04290eca708ec0f0c284ae82466a4218034211050c0c0892064029007e009) a2aZ)
 (a2aU 0x100ca80e28cc90a6e0690e2ca870eca624a44212ed50a8026542440d3b44aa091863f08374d0ea8642190b00dc353a29180c4c903356cea8204712980d4b3da28091ce24836f30ca80463900c0cbc35228118cfe283821409210a408845401a007e108) (a2aN a2aZ
 (a2aU 0xaec0eac40cea8a8ce70e8d45290846262241821409205082c4091062034007e009) a2aZ))
 (a2aU 0x42ba81b3c243832a1349b8a41ab514b8a91a08904d43b2299083e10a1530eca86402f6420cbd43298a1040aa09512eca84206fea80cbc5329a09040a91150f2ca82406fea40d3cc321a8902208914f12c862a408822254c3b2a10819d2882f350ca62841009823cd43298920404605152eca84026fa180bcc5329a090402510f314ca6428101141453cb2a0109be8502f530ca68420849243d44b299208212488f530ca64280779214d43b2a10819c2483314ec8a4260df0a843d4b298a102462890f52ca62480d08a14c53b2a0811a3a28330f4c8a2460df06843cd329a0902461910f34ca64280d08614c3d32a0091a3a183805441211108c2034007e367) (a2aN (a2aN a2aZ
 (a2aU 0xcaa90ee08ca06cea90ac50f24c4862642214212031050c0c40a1092060807e009) a2aZ)
 (a2aU 0xb2eea690e0ca8070a4cd2708528f02c6844221530eca86403c1440d4bc32a0901e0490352ed0a82407a0220cdc3b228811ed060334ed0a8402731120c4d3b229009e86303134ce8a4027780a0d4b43aa1009c821838054092210c0c20a4051007e108) a2aZ))
 (a2aU 0x10aec2c6b0ee8050ac0ca86f3062b28c508642421512cea82640ddc81544b3aa09813772034f2d08a2640dd42153cb422898137508370f2ca82640da2415c3cb2a098136890372ed08a264091a215cbb4228981246883536ce8a2640c218154db3a28981308603730ec8a64208b1415cc3b229900a2c503750ce8a2460ac1215d433a28901ab0483712ec8a6420738c15c4bb2299009ce3034cf12a8246071061533c4aa09019c4183811421140c40a2028807e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xc30ea06eb04caea8d00ca86f0c4864428261403221110a409088a06044c007e009) a2aZ)
 (a2aU 0xec8b0ac4e0b048c0ca864d0a86d0e6422682152ed08a6421b0e00d3b4c2a018961d103712ce8a42615ca80dc4b3a288194c860372d4ea806254f940c53b4a290984fa4834f2d0a804633d8a0d3b44a289184521834052110a0c089208c034007e108) (a2aN a2aZ
 (a2aU 0x10c6070aeeb0c848ec0ca86f290c84a2246218414052030a0c1092064030807e009) a2aZ))
 (a2aU 0x10a8c0e8ca860ecb0b0c6f0ce8ca86624424214d2f08a246150c80cb43d228118d010836cf308a624150240db3c5229018d02883712ce8a42073e180c535baa0091cfa50372ed0a846034f920d3c4b2a190842e303821411140c08a402a018407e108) (a2aN (a2aN a2aZ
 (a2aU 0xa2e4e8aca0e280ca86d04f0e8cc68624421421211140c049208c060828207e009) a2aZ)
 (a2aU 0xe70c40ca602eca4b0ecc708e552f0882a48261530ec8a6421cee00d44bb228099611083712eca8460386220bdcc32a0981728503174eca826419d120c55bb2a1890722303156eca86241988a0d4c3b2298905c6183411209140c04a4092062007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLLRR : E19B.Tree :=
  a2aN a2aTLLRRL (a2aU 0x108ec6a8af30210e6ace0ca865306c8c2af2424621530eca648204960254c3b2a1890123805530eca8620448e00c4d3b2a0918121205134eca8240648480d3cb42921880f30914f2d0a4682046c224c533a91a080c3085314cea4680230c20dd4b3a8a118120c05752cea2840648300dcbc32a11880f292172f0ca6482046a425d43b2992080c2905750eca6480230a40d5cc32921880f85115730ca482602794155cc329208189e503572d0a486204512455cb428a190110485572d0a2860444120bcdc32a1188114320f370ca82640440c13cdc32a0981110302f36d0a846203e0a83cdb42a109809e284f36d0a84206278a0cd5b3a291880b61a0f730ca684202d86454c3b2992080da1894ed30a862402a06153b4c2a18810a8183421140a108c060807e406) a2aTLLRRR

set_option maxRecDepth 100000 in
private def a2aTLLR : E19B.Tree :=
  a2aN a2aTLLRL (a2aU 0x402d1a39c03b2a02924c3b239a934cb399324c1908884b543a921880472092d50ea4826011c814b543a920818472034d12e86a4201e4445344ba9a1080451094d12ea68240114415344ba9a0810451034d0f286a4201e4245343ca9a1080450894d0f2a68240114215343ca9a08104508374d0ea8462011b025d343aa1098046c0574d0ea8420611b00dc34ba2990807892170d2ea86420112425c34baa189004490570d2ea8620411240dc33ca299080788a170cf2a86420112225c33caa189004488570cf2a8620411220c5d3b2a1908042609174eca862401098145d3b2a188104260352d6e86a4201d14445b53aa118803250916d4ea842600c94145b53aa108183250352cf686a4201d12445b3d2a118803248916cf4a842600c92145b3d2a10818324830d36e8a64201d0c84b5d3a921880323092d74ea482600c8c14b5d3a920818323030d2f68a64201d0a84b5bd2921880322892d6f4a482600c8a14b5bd292081832283841420a101c007e525) a2aTLLRR

set_option maxRecDepth 100000 in
private def a2aTLL : E19B.Tree :=
  a2aN a2aTLLL (a2aU 0x6092f02ca81124eac6cea8530a0d30e30724eca8644221512eca8642006608544bb2a190800d811512eca8462003602544bb2a109800d805512eca8420603600c54bb2a1908019421152eca8642003504454bb2a118800d409152eca8426003501454bb2a108180d40330d6ea8642002c444c35baa118800b10930d6ea8426002c414c35baa108180b10330cf6a8642002c244c33daa118800b08930cf6a8426002c214c33daa108180b083516eca8642006288545bb2a190800ca11516eca8462003282545bb2a109800ca05516eca8420603280d345baa190800a9114d16ea8462002a425345baa109800a9054d16ea8420602a40d343daa190800a8914d0f6a8462002a225343daa109800a8854d0f6a8420602a20c55bb2a1908018621156eca8642003184455bb2a118800c609156eca8426003181455bb2a108180c602d516ea86420029443545baa118800a508d516ea84260029413545baa108180a502d50f6a86420029243543daa118800a488d50f6a84260029213543daa108180a4833156ea86420028c44c55baa118800a3093156ea84260028c14c55baa108180a303314f6a86420028a44c53daa118800a289314f6a84260028a14c53daa108180a283240c401a007e684) a2aTLLR

set_option maxRecDepth 100000 in
private def a2aTLRLLL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2b10ae680c90ee70c4a08ca74f3084c6844221530eca86205acc20d4bc3228901f36903730eca842077d220c54bb229900f2460336f0c8a20472a120bcc53229009f34303134eca84207770a0c4bd32a1009cb8183805441221108c20a4051007e108) a2aZ)
 (a2aU 0xe0c8608cae0ca8870aecce70530e4a42a6242134f0c8a46215fd00cd433aa099057d083734ec8a260557280dcc3b22918850888316f2c8a60435e940dbc4b2a1810d60303516cea802470a8a0c53db2a0901d26183811241120c409046084a007e108) (a2aN a2aZ
 (a2aU 0x2ec6f0e0ca80d0a4eb0c86e7250a68442821803409241120c109408a060407e009) a2aZ))
 (a2aU 0x10ca8ce870ae0ca860b082c8b06f306c2624244152f0c8a6420e2e0154bc3229900b8b803350eca86420e2d014d43b2a1900b8b4032f14c8a2460952414bc53228901a5490370cf28a6420bda215c33ca29900af6882f350ca82460951813cd432a0901a5460316ed2a86420bd92145bb4aa1900af64830f74ca82460d18c143dd32a0901b46302ed712a824607d8a13b5c4aa09019f6282cf1728a24607d86133c5ca289019f6183221141088c10a4052007e247) (a2aN (a2aN a2aZ
 (a2aU 0xe8e0ca60ca868b0ecea4d0d046462a28421805441121082a1094062048807e009) a2aZ)
 (a2aU 0xe0ca60c4e20ca8c8e630a708f0e7248426a42136f0c8a6421b3500cd343a29018e9908370f2c8a4603a4240dd343aa118845e883172eca84603b2980c3d4b2a188148c303316ce8a40279c0a0c4b5baa0109cd8183841209110c04a205404a007e108) (a2aN a2aZ
 (a2aU 0xaec0cb092ea08aec4cb0e72470e846262421803405211120c20a089404c007e009) a2aZ)))
 (a2aU 0x4f0caa6f0d00aec86e0c4a8d493063348250826421530eca6842067c44544bb292188187105512eca4860261c40d4c33a9a10819f091512cea4862061c21544b3a92180987083712eca8642067a485cc3b2a1188186905730eca8460261a40dc4b3aa190819e8a1730cea8462061a215cc33aa1180986883730eca468206898254c3b2a09901a0605530eca8260468180dcc3b29a108198511530eca468205e9425cc3b292098174505730eca482065d140dcc33a9a108198491530cea468205e9225cc33a92098174485730cea482065d120d44bb2a1908198321712eca648205e8c2544bb2a1098174305512eca842065d0c0d44b3aa19081982a1712cea648205e8a2544b3aa1098174285512cea842065d0a0d4c3b2291881521a1712ec84a6205486454c3b29920813e189530eca862404f06154c3b2a188113c183809421240c40a1007e486) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xed0104ace90acc906a0c6a8e304864a264218054031410a0c208c060831007e009) a2aZ)
 (a2aU 0xb0e6c0ad026f08ca812ce330ecca86824644212d4f082a6414f4844bd342092985692094d0f2a2468151c215d343a2899053cc2174f0c842a615a3025c34ba909a054690516f4ca084639214444b5ba1018adb850336ed4a80463949284533ca1810ae464830f74ca08463948c45b54ba0190ae463032f6d4a80463920a8534bda0118adb8283803441120a4089060418807e1c8) (a2aN a2aZ
 (a2aU 0xa4ee0ca802e8ab0c8f086cc72506c28426418214052030c0c0891064032007e009) a2aZ))
 (a2aU 0x39c32832a382c18b2a4c3143239d313c8a09118854c3b2a1908415803530ec8a4620efc2853c4b218a9032d08950f2ca60842c8c20dc4bb2128983be89170f2c8264a0cb2215bc4b281920b22883730ec842a60fd182544bb2091a83f4605530eca42860f9180dc3cb2921883f651150f2ca08462f9940dcbc328a11836c491730eca26840b09225cc3b289920356485530eca28460a4120d3c4b2a10983f63216f12ca80642f98c0d3cc32a099036c2a1512eca62840d58a2544bb2989202c2285712eca82640a40a0dc3cb2a09182fe1a14f12ca28640bf864543cb2a19082a6183441211104c20a4090807e327) (a2aN (a2aN a2aZ
 (a2aU 0xc8ea6ce0ca8a10c864c70e708c642a42821421241105082c10a2094048807e009) a2aZ)
 (a2aU 0x8c10ca86b0c8e0ce90a8e4c6730e4642a4221530eca86421c2c20d4bc32a018970cc036f12ca80643aa240d44bb2a1009e9660352ed0a8402743920d3cc32a1009e663032d4f0a804273a0a0d33cc2a1081d08183811405209120a408a054007e108) a2aZ)))
 (a2aU 0xa68d0f0e06ca80aec868eb2711264d290c4422421314eca4286050c814c53b290a01943203314eca48620504444c53b292188111105314eca4860244440cc533a92188141091314cea48620444214c533a92180911083750eca2486050b015d43b289201942c03750eca84620502485d43b2a1188110905750eca8460244240dd433aa11881408a1750cea84620442215d433aa1180910883570ec84a6203b94455c3b211a880e0509570eca468202b14155c3b291a008ac503570ce84a6203b92455c33a11a880e0489570cea468202b12155c33a91a008ac483316ec8a46203b8c84c5bb2192880e0309316eca648202b0c14c5bb2992008ac303316ce8a46203b8a84c5b3a192880e0289316cea648202b0a14c5b3a992008ac283809420a106401c007e406) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcaa0ce60ce8aeb0c8504c9068e826442621841403121084c20a106081c007e009) a2aZ)
 (a2aU 0xcea2e0c8a0ca8af06c4902ed2b0464682642150f2ca806437fc40d4b43a29018df9083750eca8426180b00dd343a2891856e883572eca8640380180dbcd32a1900d4e303570ec8a4261510a0c4b5ba28109c30183811405208a409205404a007e108) (a2aN a2aZ
 (a2aU 0x10ad0c6eae08ca0ca86ae48c90e48462246218034211050c0c08a4049032007e009) a2aZ))
 (a2aU 0xe08ac0d08a0ca70e868cb2f28b04f304664224214f30ca24680f544153c4b281920ba51034f2d0a24680f542153c34a81920ba508372f0c8a2640d62485bc4b29920836e909730eca82640b1240dcbb42289903588a16f0d2a64820dba225cc33aa09902c4883152ec82a640f4984454bb281a093ce603350ec86a240cf14454c3b218a9037850936f0ca260847e940cd433a1a89033c491530ce862a40de1224dbb42898211fa483516ec8a46208a0c85c4bb21a89022e311314ec8246a0900c1544bb2920981b8303516ce8a46208a0a85c4b3a1a89022e291314ce8246a0900a1544b3a920981b8283811421208c04a401c007e347) (a2aN (a2aN a2aZ
 (a2aU 0x10c2e0a4c6f12c0ca86c8f0b0642684a28421841403121084c2088864031007e009) a2aZ)
 (a2aU 0xeb050ea20e8b04cb0ec808ca72702482646c2150ed2a86205bbc20dc4bb2a09816b0a0370f2c8a2605bb240c4d3b2a188165c60312f4c8a6205a4140d4bb42298094dc4834f2d08a6025178a0d3b4c2a1009c4c183805409221140c408a031007e108) a2aZ))
 (a2aU 0x402b0b832a1ba1b2c03149aaa41b48bc1211908854bc329a009315803350ec8a6420c4d084d43b2a188131140370f4c864a20c0a425bc4b28a01925890370f2ca62840bca225c4bb2899202f6885712eca48602aea20c5d3b2118a8244605136eca8620475980cd43b2290982f24a0d6f12826a40a9122353c4a891a030e484f4d12a04268a8120bc55b20a9902fc3110f72ca80264ad8c0c354ba920982ec290cf530a64280920a14b5bc2a0819222282cf1728a4620858683cb5c2129882481912f14c864a207106234bd42a11809b21832091050c0c10a2054007e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xeca0ca80cea26d04eab308f04e2482662481405241121082c08a109404a007e009) a2aZ)
 (a2aU 0xe0ca870ad00ac48b2ec6ce70b2904e6248422152f0c8a4621a8600d4bc32a118849f083730ec8a4261a6220d5cbb229180e9260356f2c8a6403a0940cbdd32a1900c8c303516cea80427938a0d435ba29009e36183405241120c40a109084a007e108) (a2aN a2aZ
 (a2aU 0x10c8e2c40eb08cc0b0e30a866ca8a26468421803405241110c08a208c01a007e009) a2aZ))
 (a2aU 0x213832a03a3418ac319109ac39cc31a8b10a053cc32a19084ab0a1712ec8264a12a2815bcc3209902ca0a0370f2c826a412a2425bc4b209812ca0903530ec86a2412618454c3b211828c8660552f0c86a4212614454bc3211a80c8650952cf0a468210f12254bb42918a043c4852d4f08a64211e0a84b53c2918a04622852d4f0a46209130a0cb3d42298904781a12cf50a46821188624b3d429180a44c183841403209104c2089034007e228) (a2aN (a2aN a2aZ
 (a2aU 0x10cae0ca8c8f0a0ca864a70eb0ec468226421809405121082c208c064031007e009) a2aZ)
 (a2aU 0x33832a349a2c380ba9c242931cc3931920a89053c4b29a0907209114f30ca60429b9a40d3c34a9a0906e48914f2d08642a1c822153cb42980926e0883134ec860a258b18244d3b2980a170e60534f0ca68025c69444d3c3298210ed650934ed086a205c41244d3b4299200eaa489530ce8624a1c69214c53b2299087183212f50ca60843c48c24bd43298092714303512ce8a2065b10a84bd34218290eb22892f4d08604a3c10a14bd34218092efa28350d2e8a0625c2868534c3a9a1085921914d2f0a6482164062534bc29810a5b61838094032111050c0c20a4007e2e8) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLRLLR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xace10a268f0ac4090e330aeca6882644c621841421105082c08a2064019007e009) a2aZ)
 (a2aU 0x432283a2b2ba4133013a42c1a32a1918988904bb542918a05bf1054cf12a0826552c245cb3c290a185a6c0970ed28a064366a285c3b4a18290d3a889172ce86a0433e9844d43b209182c5c60370f4c824a07391424d3c3200992cd85034f72c8a4207660c85bcc3289021d343056f50c82604b158c0dbc352298905bc2a12f0d486a0436e8a44bd34218902db8283803421208a409104841c007e1e8) (a2aN a2aZ
 (a2aU 0xec20ca808eac6f04cacf3030a4848a662421405209121082c10a209404c007e009) a2aZ))
 (a2aU 0x42bb2300aba1cabc3832a1934c1acc33899092084c533a918a03b9203512ce84a260dd424544b3a118a83b1085512cea26480c4420dd43b2990a03b8c03730ec8a4260dd2485cc3b2190a83b0905730eca62480c4240cdbc3212898304511370ec824a609914255c3b29018a25850374ed086a420bf92455c33a09a9036c489370cea28640b0120cbd432299082fe321316ec862a40db0c2545bb2a09902c03034f6d08a4260c10a8545b3a10a98264289316cea04628960a0d3b4c22989029a1a16cf1286a240a686453b4c299208286189530eca64280ce06153b4c2a1810a82183809421140a108c060407e327) (a2aN (a2aN a2aZ
 (a2aU 0xb0c0ce430cea8690ec0e48a923082646a421809405121082c108c062034007e009) a2aZ)
 (a2aU 0x3b2832a302c38c91c2cbb2c3a4ba0c1a09109853b44a082996de8894cf3082604bb7220d44bb291820e26605512eca4602986180d43cb21a810e1051152f0ca64281b294154bc321a881622491530eca4620930920d3c4b229810cc03214f30ca46821858c253cc32918a06283054f30c8a6205a60a8544bb291a00dae2894f30ca46209600a0d43cb229900e1a1a14f12c86a20587064543cb299200c9e189409241103084c20a1094007e228) (a2aN a2aZ
 (a2aU 0x48ae0ca80e28a8a6cb0c834d3066ce242641821405241102c10a0854032007e009) a2aZ)))
 (a2aU 0x8ecb010ace68210ecad0a4eb2e8d2870462442614f30ca864209c60153cc32a1900a7180350ed2a864209ac21543b4aa1900a6b0832f70ca8642095a814bdc32a1900a56a032f16ca8462095a414bc5b2a1180a56902f730ca842608a1813dcc32a1081a28602f712ca824608a1413dc4b2a0901a28502d530ea864206a921354c3aa19009aa482cf5128a26407c0a133d44a289811f0282cf1528a62407c06133c54a298811f0183421211108c408a034007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xae6ae904ea6eb08c0ca87308ce8642c4221441221103084c20a4091060807e009) a2aZ)
 (a2aU 0xac4f00ec8e08d0a4652b0ca90f0eca28662421530ec8a64219ee00d3c4b2a1810ca510370ed2a8064329220d44bb2a1900c6c60372f4ca8624192140d43b5aa10985264832f16ca82461498c0c3cb52a09906482834092410a0c40a1092018407e108) (a2aN a2aZ
 (a2aU 0xc70d2ac0ea805068ecea912a86e86a424221821441209105082c10a4052007e009) a2aZ))
 (a2aU 0x506ce8ed040ae6ce0ca874cb230d52842a822641134eca826410244144d3b2a0981409103134cea826410242144d33aa0981409083752eca86241022415d4bb2a1881408903752cea86241022215d4b3aa1881408883570eca862410214155c3b2a1881408503570cea862410212155c33aa1881408483316eca82641020c14c5bb2a0981408303316cea82641020a14c5b3aa0981408283530eca86420f406154c3b2a1900bd0183821441210c08a4062007e247) (a2aN (a2aN a2aZ
 (a2aU 0xace0c8a0ca886ad0eb0ec504ec4628264218054031210c0a0894062049007e009) a2aZ)
 (a2aU 0x8ecaeb0c40ca8e4b0cd2850712a6e64282621152eca804277fc40d44b3a29009dff083752ec8a6403c5b00dd4bb229810d76903572cea806435d920cc5bb229180d64303136cea86403590a0d4dbb2a19084f8183809411204a408a062054007e108) a2aZ)))
 (a2aU 0x108e2cab06ce80eb084cc870e0ca86f45262642421530eca8642062e0254c3b2a189018b805530eca8620462e00c3cdb22990817d1090f36c8a62405f44143cdb22988117d10350f2ca8642038c22543cb2a18900e308550f2ca8620438c20d3dcb2a190817ca094f72ca862405f28153dcb2a188117ca03712ec8a642038a225c4bb2298900e2885712ec8a620438a20bd5c32a1908188608f570ca86240621813d5c32a18811886033516c8a6420621424d45b2298901885053516c8a620462140bdd4b2a1908102488f752ca86240409213dd4b2a1881102483356ec8a46202f0a24d5bb2290980bc285356ec8a42062f0a0c53db2a11880bc18914f6ca842602f061453db2a10818bc183421240c4092031007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x28e0ca60ca868d0ea50c2f0ea646ac28421805441121082a2094061048807e009) a2aZ)
 (a2aU 0xa90ce0ca80ca66cb04e8f0cb306e46424282150f2c8a064373440cd3c3228918503083570eca824618c300dd43b229890616a0356d0ea846218b920bcc5b229018dc6303172ce8a40633c8a0dcb53a2898143218382141124094088862050407e108) (a2aN a2aZ
 (a2aU 0xcaea4d0e0c8acb08690ad304e8846262241821405241082c10a0854032007e009) a2aZ))
 (a2aU 0xb2e6c8d0eae0ca80f264d0b0c683230462486421350eca82460eb4814d43b2a0901bad20352f0ca84260eb44154bc32a1081bad103750cea86240c7a815d433aa188131ea0372ed08a6240eea215cbb42298813ba88356d0ea82640c794155b43aa098131e50336cf08a2640ee9214db3c2289813ba483750eca86420bb8c15d43b2a1900aee30334ed08a4260d50a14d3b4229081b5428352cf08a2460d506154b3c228901b541838094110a0c2094064007e247) (a2aN (a2aN a2aZ
 (a2aU 0x2ec10e6ce8b0e6d0808ca72cb0886a424421821441203104a108c062050807e009) a2aZ)
 (a2aU 0x4c68ed0e0ca90cb2644b28ed2f0a6a6824221530ec8a6241bec4854bc32892185f2909530ec8624a1bb24154c33a128986f889152ed0862a41bd22245cbb2018a96fe605152cea04269bf180cd433a29018e304a1370ce84602b7c920c54bb211a88658309314eca64083bd8c14c53b21180ae64303350ce86a403ba8a4454b3a91a085da289314ce84602b778a0d4bc32298815a01a134f0c864a211986254bc321900ad68183803409241084c40a2051007e248) a2aZ))
 (a2aU 0x10ca8ce870ae0ca860b084c8b06f306c4642422152f0c8a6420d760154bc3229900b5d803350eca86420d6d014d43b2a1900b5b4036f12ca824608ca415bc4b2a0901a329034f0d2a82460d2a2153c34aa0901b4a883136eca824609898144dbb2a0901a62602d6f12a86420af12135bc4aa1900abc4830f56ca86240d20c143d5b2a18813483030d4f2a826407d8a14353caa09811f6282f2d708a62407e0613cb5c2298811f8183221141088c20a4051007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe08ac08ecaeca80ca8ad0e708c6264644221809411140a408a060452028207e009) a2aZ)
 (a2aU 0xc290d2e6e0ca80b0c8672a84f08522a64e4221530eca86241ad4485cbc3210a985ee90972f0c8426a15fa415cbb420a9186a089172ed0842a61a02224d433a010a9eb8605152ec86240bad980cdc33a10a81dea489350ce84062b7c120cd43b229881676321350ec8460a3a48c14d43b21180ae56303350ce8a6241728a854c33a1a88155c291350ce84602b200a0cd343a2989047a1a152d0e846a216986254b43a1180ad2c183803441209084c20a4051007e248) (a2aN a2aZ
 (a2aU 0xceca0e6502ccb0e8410a28d08ea26486421441221111088c20a4090488207e009) a2aZ))
 (a2aU 0xcae064c0f2a82870ceb2c906730c486422a41314eca8642135c80d4bc32290984a890352ed08a46212a220cd3c32a10984a850334ed0a846212a120cc53b2a1009ca2303314cea84207288a0d4c3b2a1081c22183841421109084c10a2064007e108) (a2aN (a2aN a2aZ
 (a2aU 0x2ec104aee906cec900c8a72a50c8a6426421809403221104c208c064031007e009) a2aZ)
 (a2aU 0x86810e2d0eb2840c70eaa32c873084ac46242152f0ca28407b13044d43b281209ec4c09530eca40269c6300d3cc32a0901ec4a21314eca40827b1282544bb28109a718a034f30ca82461c2a2854bc328a11870a891530eca648218d22244bd328a011ec4510f512ca04287b1141453cb29890271850334f0ca284618d1244d43b29920870a488f512ca64281c292143cd32a0811ec4320f152ca40287b10c143d4b2899027183032f50ca824618d0a84c53b291a0870a288f152ca46281c28a143cd32a099070a1a112f4ca28641c28643cc532990a063418580542121110908294064007e308) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLRLL : E19B.Tree :=
  a2aN a2aTLRLLL (a2aU 0x14f30420c2a70e50eca8870eca12a62f152ca8486421314eca86420214844c53b2a1188085209314eca84260214814c53b2a1081885203134eca864201944444d3b2a1188065109134eca842601944144d3b2a1081865103134cea864201942444d33aa1188065089134cea842601942144d33aa1081865083750eca86420213045d43b2a1188084c09750eca84260213015d43b2a1081884c03752eca86420192445d4bb2a1188064909752eca84260192415d4bb2a1081864903752cea86420192245d4b3aa1188064889752cea84260192215d4b3aa1081864883570eca864201914455c3b2a1188064509570eca842601914155c3b2a1081864503570cea864201912455c33aa1188064489570cea842601912155c33aa1081864483316eca86420190c44c5bb2a1188064309316eca84260190c14c5bb2a1081864303316cea86420190a44c5b3aa1188064289316cea84260190a14c5b3aa1081864283530eca864201586454c3b2a1188056189530eca842601586154c3b2a1081856183821440a4062007e585) a2aTLRLLR

set_option maxRecDepth 100000 in
private def a2aTLRLRL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2ecf0ca6e0ca8070c84ca730f4924a86a44221530eca86421c4420dcbc322980973a903730eca8204785220cdc3b2a188173a60336f0c8a240785120c3d4b2a1881726303314ec8a4207730a0c4bd32a1009dcc183809405221140c10a4052007e108) a2aZ)
 (a2aU 0xcb00ca60a8ec46e8b0ccf0a9268508642422150ed28a620564420d4c3b228189586c036f30c8a64035e280cc3d322988156450334ed0a862054a120cbc532a18815583032f4d0a84207408a0cbb542a1009c341838414212091049108a064007e108) (a2aN a2aZ
 (a2aU 0xca0e40e82ca90ce2708cf2c50a8642a6241803405121090c20a0894064007e009) a2aZ))
 (a2aU 0x2b24303aa40233a99a3b294ac23cc1bb1908908544b3a129883a1211512cea28604e7480d3cb429218838b0914f2d0a46820d6c2253cb4291a00ad1083712eca84260e9240dc4b3aa10983828a172ed0a804269ba20dc4b3aa09903a2621530ec8642a0d81814d5b3a81a092e060352f0c824a60ce9425cbc32091a81fe50572f0ca640287f140dd433aa118836a4a156ed0824a60a79225d3b42091a834848556ed0a06428a2920d44bb21a890380311512ec8642a0cf8c15bd4329a0902003034f12ca68420df8645c3cb211a881f0189712cea264809d8615c3cb28a1811ec183805441120c10a082c007e327) (a2aN (a2aN a2aZ
 (a2aU 0xaee0c8a0ca8690ceab04cf0e4c4682264218034051410a0a4088862051007e009) a2aZ)
 (a2aU 0x2ce0ca8a690ce090c6acf0652e250648a4221350ec8a6403b5d00d44bb2280994d0a034ed308a20479e220cd3c32a188162650334ed0a862056b920d3c4b2a1809688303314cea84207668a0d434baa1081c661838412091050a0c1092064007e108) (a2aN a2aZ
 (a2aU 0xaa708ee0ca8090c6ace50724b0ec648242218034212091050c0c40a2051007e009) a2aZ)))
 (a2aU 0xaec272ac8eec10a2892cb050e6b270ec64842214f12ca862408860153c4b2a188122180350ed2a8642087c21543b4aa1900a1f083316ec8a6240872814c5bb22988121ca0330f6c8a624086a414c3db22988121a902f570c8a6240861813d5c3229881218602f712c8a62407f9413dc4b2298811fe50316ed2a842606a92145bb4aa10819aa482cf530a84260858a133d4c2a1081a16282cf1528a26408506133c54a28981214183421209140c108c032007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xacc70eaeb06c0ca8e50a7248d0846224821821405241102c10a085402a007e009) a2aZ)
 (a2aU 0xca8f2caa0506ecec9306b0c6870b2682424214d2f08a64036442854b3c21a810d9109170f2c826a059ba425bc4b21882966e905730ce826a059b2225c4b3a1882966c885530ec80426b9a220d4c3b219082dd860312f4c8a62059994854bc321928865c50952cf08a6205931284d33c219280e4248934ed086420b51920c3cd321a8096663114f30c8462a1970c1534bc21a80964c2912d4f08460a3908a14bd3421180ad46283841405209102c10a201c007e248) (a2aN a2aZ
 (a2aU 0x104c0ca6eeb0c828ec0ca872e90482a6426418214052030c0c0891062034007e009) a2aZ))
 (a2aU 0x10ace0ca86d22af080690eab08c65250ce6428421530eca8642106e0154c3b2a1900c1b803512eca82460cb241544bb2a0901b2c903530ce8a4260cb22154c33a29081b2c883152eca84260e1181454bb2a1081b84603350eca82460c59414d43b2a0901b16503350cea82460e51214d433aa0901b94483314ec8a4260e50c14c53b229081b94303314ce8a4260c58a14c533a29081b16283530eca84260d006154c3b2a1081b401834112091210c0c20a4007e247) (a2aN (a2aN a2aZ
 (a2aU 0xc80ce6e4d270a0a6d0a90cf0e86a84622421809421205141082c4089032007e009) a2aZ)
 (a2aU 0xe08ac0c6eaa0ce30e6c890ca6a722e2648442134f0c8a6043c2440cd3c3229890511083730ec8a046357280dd43b229018e3e883570ec8a6421a4980d5bcb229900e94503734cea860251a0a0cd3c32a09904b0183809405240c409104a032007e108) a2aZ)))
 (a2aU 0xe08c48c0306e08b0e2c46d30b12e4a66d2e8a62421314eca86420594814c53b2a190096520330f4ca86420594414c3d32a1900965103530ce84a6203c2845c4b3a19288118a09530cea268403028154c33a89a010c0a0352d0e84a6203c2445c34ba1928811890952d0ea268403024154b43a89a010c090372ed0a6842054a24543b4a9920814288550ed2a6480250a20cd433a291880f0621172ce846a20461824d433a98a100c0605350cea6280430180cd343a291880f052116d2e846a20461424d343a98a100c050534d0ea6280430140cdbb42a19081524a114ed2a4682050921453b4a91a009424830f4d2a846203e0a83c534a921880f82910f4d2a64280278a143d34a9908209e2830ed52a846203e0683c354a921880f81910ed52a642802786143b54a9908209e183821411088c4034007e446) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xa0ec8ce7104aecec8a0ca8708ae642842261441111084c20a409086022a007e009) a2aZ)
 (a2aU 0xe0c8a0c8300ca884e30c70acef290a4626a42134d0ea4208786c215c3d3218a8160c90970f2c84062b7f240dcb43a28109d128a172f0c842a0768a2245cbb229180e18621172ec84a6038598443cd329a10847e3116f34c8642a1710c143d4b290982550303314eca86421428a8454b3a1a88159e291152ce8602a53d0a14db43a0a901ce019130f4ca468213906245b4ba08129c30185811209120c04a4054048207e208) (a2aN a2aZ
 (a2aU 0xca90ee0ca8102aa90cce63130e6624426841821241110c028886045402a007e009) a2aZ))
 (a2aU 0xce6300c84f0a92ce2e064cb08527270a4a48622150f2ca82640c0441543cb2a098130110350ed2a82640c0421543b4aa098130108370f2ca84260ea2415c3cb2a1081ba890370ed2a84260ea2215c3b4aa1081ba8883536ec8a4260f498154dbb229081bd2603570ec8a42607294155c3b2290819ca503570ce8a42607292155c33a290819ca483714ec8a2460860c15c53b228901a18303714ce8a2460860a15c533a28901a18283811441220c20a081c007e247) (a2aN (a2aN a2aZ
 (a2aU 0x2eb0ec4e90acd086e06ca904e2864a264218054031210c0c088a061034007e009) a2aZ)
 (a2aU 0xcaecb2808a6d0ae470c730cf290a464822421512ce8a640364420d4bc322809966ec034f12c8a02659b220cd43b2a1009d6260312f4ca8420759140cbc532a18815d03034f2d0a86025500a0cb3d4229081d38183841421209104a209104c007e108) a2aZ))
 (a2aU 0x329bb2c204aba3143229b839328cc0a198a109054c3b2a1900b318034f12c864a20cb24253c4b2190a832490550f2ca64208c8a40d3c34a1a90832c8914f0d28624a0c9221543b4a98902322883134ec86a4209798444d33a1928825e609152eca8420678180cd43b298a10312509350eca62480b39414d43b2a0109ac6503350cea68240c49244d433a990a02ce485350cea84026b1920cc53b2290982f8321314eca62840c60c24c53b2a0811ada303314ce8a2460be0a84c533a9a090318291314cea80246b68a0d44bb22990826a1a1512eca642807406154c3b2a10819c0183441205111088c20a4007e327) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca0ac0ae4cc30e4af0a8672d08268486421803409241120c20a108c050407e009) a2aZ)
 (a2aU 0x106e88ea28e104ca06304eca86f0ac2a46c421530eca86421ab600d3c4b229810d7d10370ed2a806435f220d44bb229900d0c60372d4ea8624190140d43b5aa10984684832f16c8a24611a0c0c34bd2289906402834092210c0c40a1092018407e108) (a2aN a2aZ
 (a2aU 0xce80ca20eca8ed0a724cf149124462a86241809411205140c40a028a062007e009) a2aZ))
 (a2aU 0x4cee0ca902a6d2e08c6a6e90d30ec8682a42414f30ca8642131c28544bb2990a04c4a0550f2ca648213124254c3b21a810cbe611530eca462812e18154c3b29180a48060352f0c86a4032f94454bc3291a084b850952f0ca4620920140d4bb4291a00c3448952cf0a460830d12154bb42918824204832d4f08a64032c8a84b53c2990a04ae2852d4f086420b178a0cb3d4229810cb21a12cf50a648212b8624b3d421900ac5e183803441209104c2089034007e248) (a2aN (a2aN a2aZ
 (a2aU 0xe7008ea6e08aca4d2e906d46b30c28442621841403205120c10a2064018807e009) a2aZ)
 (a2aU 0x10e8ace06ca0cea6ca90ea72853046842682421512ec8a260557c40d44b3a2898155f083730ec8a620557a40dcc33a2988155e883572ec8a064322140d5cb3a28190c88483136ec8a6043220c0c4db3a29810c88283805411240c40a086201a007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLRLRR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xad080cea90c2aec8a0c8a706e2624426841821241110c029086044c02a007e009) a2aZ)
 (a2aU 0xe0c860ca808cae86b0eccf06530e4a42a6422152f0c8a46217be00d4bb42a0190d7108370f2c8a60437b240d5cbb2289905ca603370ec8a462152920bdd4b2288195c6303734cea806250b8a0d435baa0901d24183411241120c40a2088850407e108) (a2aN a2aZ
 (a2aU 0xec0ca08eac8eb0c4c470e3306a846a62421803405211120c20a088c054007e009) a2aZ))
 (a2aU 0xcae0ca6a0e2d08c73048e930a62b304c8642421530ce8a4620f1c8154c33a29180bc720350f2c8a4260f1241543cb229081bc490352ed0a84620f022154bb42a1180bc0883530ce8a42609798154c33a29081a5e60334f0c8a4260e69414d3c3229081b9a50334ed08a2460d99214d3b4228901b664834f30ca84260dd0c153cc32a1081b743034f2d0a84260d70a153cb42a1081b5c28352d0e8a42609186154b43a29081a461838094411110a0c20a4007e247) (a2aN (a2aN a2aZ
 (a2aU 0x10a4e0c6aac8f00ca868f064e70a86c224421821441105082c088c062031007e009) a2aZ)
 (a2aU 0xc60ca0ca490e8306ec72f0a530ec882a4642152f0ca86043b9c40dbcb4228190ee6883530eca86421ae980d4c3b229900eb0503530ce8a640334920dc4bb2a1180cd2303712cea84603ac0a0d4c3b2a1900eac1838054092210c0c40a1092007e108) (a2aN a2aZ
 (a2aU 0xca0eca206eca4d0ecae95032a8428686421805409211102c20a4054032007e009) a2aZ)))
 (a2aU 0xac8f0e0ca8f26d08a12906906ca4b250e6422421512ce842a60ba482544b3a882192e72034f2d0a24860b3c2253cb42891a02dd0854f2d0a04682b1c20dc4bb2a18902ac92172f0ca68204a4a40dcbb422990823c8a16f0d2a6824084a245cbb42a18091c2883750cea48260b918454db3a881922e060372f0c8426a08a1414dbc32a18811b850356ed0a28460ae1245d433a1892829e485750cea20684a2920d44bb2299082d4321512ec846a20b28c253dc3290821a0430370d2e8a26409f0685434ba1928827618950d2e8462a07e06154c3b2a19081f2183841421110c08a042c007e307) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2ee08ca0ca88cb0e4f0a6502a646c8622418094051030a0a409206104c007e009) a2aZ)
 (a2aU 0xcea6e0ca8a0e2c690ce90c6b30ae228464421350eca8642175c80d4c3b2a1900c7b08370f2ca8064324a40dd3c32a099052c883572eca86403a2980d5bc32a1908688503134ce8a0625678a0dc353a29809596183821405108c40a104a034007e108) (a2aN a2aZ
 (a2aU 0xcec870e0ca80b046c90ca7306e4a68424221803441221105088c20a4051007e009) a2aZ))
 (a2aU 0x10a6c0ec8ae902acc0702ab06eca862846442134ed08a246119d084d3b421892846540550ed28406a318c215b3cc2992084609096cf1284a60317a245cc33aa0118c5c621572cea4820712184454bb28190a45a60316d4ea406830c94155b4ba1018ac405034d12ea46803160c2435cba0811ac563034f2d684a621150a4434bda19082c52283803241110c40a044881a007e1c8) (a2aN (a2aN a2aZ
 (a2aU 0xeca0ca88ceb00d04eaae690506e4628624214052211030c0c08a109404a007e009) a2aZ)
 (a2aU 0xc2eac6f2e0ca80708c4f092468a33086a4422134f0ca86403c6c40dcbc3228901e2490372ed0a82407b2220c5cbb228901ed260334ed0a820476d120cc53b229009e88303314ce8a40275a8a0d4b43aa1009da41838054092210c0c10a4052007e108) a2aZ)))
 (a2aU 0xcb0e0ca84064d2ea2c92b046f0943326b0c68242130ed4a42680674214c3b529098219d08352ed0a684206530454bb4298920138c0552ed0a624084e300d3cb42a1908194a214f2d0a264804e28153cb4289902138a034cf30a864204ca4853b4c29a1081329114ed30a642803624153b4c2990820d8903530cea648205698254c33a990a0158605530cea6420856180d434ba9a10816051152d0ea648205414254b43a990a014650552d0ea6420851940c4bb529a10819249112ed4864a204c12244bb528992012a48512ed4a264084a920d344baa19081603214d30ea46820540c2534c3a918a01463054d30ea46208518c0c3cb52a19081922a10f2d4846a204c0a243cb529892012a2850f2d4a624084a8a0cb3c52a11881301a12ed14a486204c06443b4d2992080d61890ed34a642803486143b4d2990820d21838094212111408c007e486) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xae10c8aa6ce8f0a6c104ce4ca84826264218054411030a0a1094062048807e009) a2aZ)
 (a2aU 0x90aeca90ce0e70c8e0cb0706caca86624244212d4f0a042874cc814b53c20109ad2d2032f0d4a280474c4245d343a90209d32c0974d0e84062b4b300dc3d32a0901d3092152d6ea280474914454bdb289021d2650530cf4a286058e1245c3b5289a016364896d14ea820658e0c84bc532988216363050d2f6a82407490a843cb5a90a01d26289841421108a1088464018207e1c8) (a2aN a2aZ
 (a2aU 0xcaaf0c4ea50c06cac508e53086684228621809421205082c10a4054032007e009) a2aZ))
 (a2aU 0x2aec0cea66e08b31128cab0c8552e64884624212f50c8a642100c814bd43229900c032034f30c8a6240b742153cc32298812dd0836f14c8a462100a415bc53229180c029036f12c8a2640b72215bc4b2289812dc883314eca82460fc1814c53b2a0901bf060370f4ca84260fc1415c3d32a1081bf0503530eca86420bc12154c3b2a1900af0483712ec8a64208e0a15c4bb229900a3828350f2c8a46208e061543cb229180a38183821409140c10a4032007e247) (a2aN (a2aN a2aZ
 (a2aU 0xeca0ca890eac0d0ae6ae82c630e2468624414032051210c0c08a109404a007e009) a2aZ)
 (a2aU 0xca10caea690ece8ad0410c492eac286244621350eca86421c1500dbcc32a1810e32a036ed308a2047a6a20cd3c3229081e00503350cea8420727120c3cd3229081f00303512ec8a62051c0a0cc353aa1009d561838092211050c0c2091064007e108) a2aZ))
 (a2aU 0x10ac2aec708e0ca860904acd0e652702a684422152f0c8a6420dd60154bc3229900b75803350eca86240dcd014d43b2a188137340350f6c8a426090a41543db229081a429034f2d08a2640a922153cb42289812a4882f750c8a6420991813dd43229900a64602d6f30a82460af12135bcc2a0901abc482f156c8a6240da8c13c55b22988136a3032f4d0a826407d0a14bd342a09811f4282d0f72a842608f861343dcaa1081a3e1832211090c0c20a4051007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x104cae8b0ca30cee860ca870ea42866442c1809441090c20a405043022a007e009) a2aZ)
 (a2aU 0xe0ac20ca90ae6d2c508ea0ea86e30c648426214ed308a6421b0600d4b43aa1180e234036d30e8a604330a80dd34ba28901dc050314ed28a406315120c35cbaa1009c6a3034f2d0a864036f0a0cbb5c228901c5c1832051110a0c089208c064007e108) (a2aN a2aZ
 (a2aU 0xce4ec8e0ca8a050c684cf130a64a68242621803441221108c20a4091048407e009) a2aZ))
 (a2aU 0x10ca80ea8c8e0a6d0d0e6b06a8ca86624424214d2f0802a474cc82534bc200992d312034f0d2820a474a4225343ca00929d2f0856cf30a840274b2485b3c4aa1009d2a8a16cf14a680254a2244c533a9209850c611530eca6420946180c535ba0982951850570cf482a065499244c33d2018a95244854d16ea80427380c84bc532982094da309841421110c08a042c018207e1c8) (a2aN (a2aN a2aZ
 (a2aU 0xca0ca0a4eca8cf06c306f30e24284664821803421141090c40a2090460807e009) a2aZ)
 (a2aU 0x42bb2b39c338ab9432832a1d24b98920a0918544bb290821dad085530eca402696b420dcc3b2299086208a1730ec84a603a9a245c4bb211a886a6888f752ca48063cb9443dcc3219028f34505174ec8a6241a51284dd3b292018e8a491172ec8640a3a11213d5cb290209f2e308f370c86042bcd0c0c55bb2289816942a1356eca40827a28a244dbb21810ae84283734eca08265238645d4bb280a11c8e189536eca064835386155cbb28118a54e183409211120c02a0494064007e268) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLRLR : E19B.Tree :=
  a2aN a2aTLRLRL (a2aU 0x4183b2a03b4218a1c3b2832a1b94c0b42a4910a90844db3a99208113205136cea6480244c80bcd432992080fb108f350ca24860284413cd432892018a1102f14d2a42860444213c534a90a01911083750ec846a2043b025d43b2a091810cc05750eca8240643300d4db3a2918810aa21516cea2684042281545b3a89a01108a03752cea8462041a285d4b3aa1188104885752cea8460241220d5bc32129880ec51156f0ca468203b94255bc32921880de50556f0ca4860237940d5bb42129880dc491570cea486202412155c33a92180890483316ec8a6420408c853dc329a1080e2311316eca864202b8c14c5bb2a19008ae3032d0f68a4620400683cc3521a9080da1915712ca482602986155c4b2920818a618381142094064028807e3e6) a2aTLRLRR

set_option maxRecDepth 100000 in
private def a2aTLRL : E19B.Tree :=
  a2aN a2aTLRLL (a2aU 0x3c34a30a8214c3c839c2a1323d41acc211b192c989084c3d32a190807310930f4ca862401cc414c3d32a188107310330ed4a864201cc224c3b52a189007308530ed4a862041cc20d4b43a9920804cc0952d0ea642801330154b43a9908204cc032d50e86a42016a84534c3a99208046a094d30ea6428011a81534c3a99082046a032cf50a6842019a444bb54291a0803c9092ed50a462800f2414bb5429188203c9032cf14a6842019a244bb45291a0803c8892ed14a462800f2214bb4529188203c882d350e8a642016988354c3a91a08046608d530ea4628011981354c3a91882046602d2f50a86420199483cb5429920803c508f2d50a642800f1413cb5429908203c502d2f14a86420199283cb4529920803c488f2d14a642800f1213cb4529908203c482ed3508a64200e8c833cd421a90803a310ed350a648200a8c23b4d42990a002a304ed350a642080a8c0bb4c522990803a2a0cf31486a4200e8a43b4c529920802a288ed314a642800a8a13b4c529908202a2838214112401c007e565) a2aTLRLR

set_option maxRecDepth 100000 in
private def a2aTLRRLL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xea2ea690e0ca8070a4ccb087528304c6844221530eca86205bec20d4bc3228901f2c90352f0ca824077ba20cdc3b228811f3860334f0ca8602531120bcc53229881722303134ec8a4027738a0c4bd3229081c86183805409221140c20a4051007e108) a2aZ)
 (a2aU 0xac90ec6ac0eb064a108e706cec8a4824624214d2f0a6824164604543cb219028d7090550f2c86420b5f240d43b4a99200d888894f0d28640a361221543b4a1900ad8c883152ce86a2053a18444d33a91a084dc60912d4ea462815514144b3d291a0856848912ed4a4628150121434d3a2990851e3210d34ea64209450c0c3cb52298815482a10f2d4a648034f0a243cb52990825422834032051090c0c20a4019007e208) (a2aN a2aZ
 (a2aU 0x104c60ae2f290e0ca8690a6ca3048a264c2418034051210c0a088a061054007e009) a2aZ))
 (a2aU 0xe0ca808ad10ce86a0b0c8672cae49304e6424221314cea84620e84814c533aa1180ba1203512cea84620b3c21544b3aa1180acf083750eca86420e7b015d43b2a1900b9ec03730eca86420e42415cc3b2a1900b90903370eca82460821414dc3b2a0901a08503750cea82460d39215d433aa0901b4e4832f70ca86240db0c14bdc32a188136c303512ce8a4620950a1544b3a29180a54283712ce8a46209e8615c4b3a29180a7a183841421110a088a064007e247) (a2aN (a2aN a2aZ
 (a2aU 0xe0c8a082ec0ce28ca870acee90a642a46421809411120c408a060434028207e009) a2aZ)
 (a2aU 0x2ecaeb0c40ca84b0ecd1286e4f30664828621512ec8a02652fc40c54b3a288195d7083752ce8a0265b4b00dd4bb2a18095ac903572ce8a046389920cc5bb22918856c303316ce8a4621248a0c4db3a29188598183809411240a048a062054007e108) (a2aN a2aZ
 (a2aU 0x88e6b00d2e4acb068e10846690ec62a44221811405209121082a408a054007e009) a2aZ)))
 (a2aU 0x2ba32c3b18839c2b234239032a1c940b899120853cc321a9081df8114f30ca8642077600d4bb42a19081db0a150ed2a684207442454bb42a19081c1083314ec8426a07628153dc32821189d6a0330f4c842a607624253c5b2821909d6902f750c8624a0729813cdc32812189b8602f714c862a40729423cc5b2811a09b8502f530c82a6406a9244d3b4218a901ae48934cf08624a06b92145bb4a9810a1a4482cf7308a6240750a833d44a918a01c6284d172ea480266d0a0b3cdc2299081d41a0cf152a4682071862344dba920819b4183441209104c208c031007e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x866a4f0e90c404eca8d0b30e6cca2428621841421203104c08a2064019007e009) a2aZ)
 (a2aU 0x52b0e6b0ece0ca8050cb0ace6e46c88624228114f2c8204a776c4154bc320811ad6510352f0c820a4790c224d343a88121d69085750eca6024999a80dd433aa0811d1e8a1174eca48603991844dc3b211a8866260956f0c8a46039814845bcb29a100e58511750ec82a605978a44c53b291a08516289570eca20487900a14c3db2291885441a134d0e86a205900644db43a100a9e48185811441220c0490848234007e208) (a2aN a2aZ
 (a2aU 0x104ce70ac0ca8e8e6c0ca8730ae486a2244218414052030a0c10a2054030807e009) a2aZ))
 (a2aU 0x10aec2ec72a0e904ac6ad080ca8714522e864242150f2ca8624102c41543cb2a188140b1034f12c8a6240d742153c4b22988135d083712ec8a624102a815c4bb22988140aa036f30ca86240d72215bcc32a188135c883714ec8a6420fd1815c53b229900bf460330f4ca86420fd1414c3d32a1900bf4503530eca82640d192154c3b2a0981346483512eca82640738a1544bb2a09811ce28370f2c8a2640738615c3cb2289811ce183809421240c4092031007e247) (a2aN (a2aN a2aZ
 (a2aU 0xca0ca0a4eced024a8ca712f0262864684218034212110c0c40a0492050807e009) a2aZ)
 (a2aU 0x10cb0ca8ee0ca860a64ec70ca92e9046842422152f0c8a6043c4500dc4bb2a1900e1ea036ed128a6403b0a20c53cb2a1081e1850334ed0a842075c920c3d4b2a1881664303512ec8a6025408a0cc3d32a1081d40183805221141088c1092064007e108) a2aZ)))
 (a2aU 0xa0cf024070c8ef2a86c850eca0a53070cae2684221530ec8a462055e0254c3b229098157805530ec8a420655e00cd43b2a1188155409350eca84260555014d43b2a108195540352f0ca864203144254bc32a18900c510552f0ca8620431440dc533aa1188154a09714cea84260552815c533aa1081954a036f2d0a86420312225bcb42a18900c48856f2d0a8620431220c5cbb2a19080f8509172eca862403e14145cbb2a18810f8502f72d0a86420501223dcb42a1890140484f72d0a8620450120d4dc32a19081403095370ca86240500c154dc32a1881140303536cea864203e0a254db3aa18900f8285536cea862043e0a0b4d45a291880b8188d35168a42602e06134d45a290818b81832210c0c2094061007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xb0e8ce0ca80ca88ecb10ec68c6a624246421811441204a028c06205081a007e009) a2aZ)
 (a2aU 0x10aec8e06acc70ea084b0eca86f30c44268242112f4c8a026583c40d4bc322891860908374f0ca8624183240dcb43a29018d06883570eca8064374980cdc33a28118c36483350ec8a64031f8c0cc5b3aa1810c48283809411240c40a2052018407e108) (a2aN a2aZ
 (a2aU 0x1024cb0e6e0a4c0ca865068ee70286ac248218034211050c0c08a2049034007e009) a2aZ))
 (a2aU 0x108eaca08ce6d28f0e0ca86b12c48f12646424221314cea84620f5c814c533aa1180bd7203512cea84620e5c21544b3aa1180b97083750ec8a4620f5b015d43b229180bd6c03730ec8a4620e5a415cc3b229180b9690336f0ca82640b29414dbc32a09812ca50374ed08a2460b09215d3b4228901ac24832f50ca82460b08c14bd432a0901ac23034f6d08a2640b28a153db42289812ca28352f0ca82640d106154bc32a0981344183811421140a408a060807e247) (a2aN (a2aN a2aZ
 (a2aU 0x28e0c860ca8e90a6c704830ce446ca2a421809421105082a2094064049007e009) a2aZ)
 (a2aU 0x10c8f0e6c6e090ca0cf048ca86e8a44262a421512eca86421bc600d43cb22989057110370ed2a826415c220cc5bb229900cf860352f0ca8460351140dcbb4229900d444832f56c8a20653c8c0c3d35aa00994f22834092210c0c10a4092018407e108) a2aZ))
 (a2aU 0xaec6a0ec2ce870a0902ae4d3069270ec8424621530cea80642c7500d4bb42291883190a152ed0a64802c4420dcbc3210a983009096f30ca24680c82415cc3b290a182aa903712ce8426a091a215c3b4a881a11dc883374ce84a620c2184544bb28982130660356f0c86a420931445cc3b2918a024e505530eca2608473140cbd432a189024a3212f70ca28460720c453cc32992082183096f30ca860426d8c0dbd342290982ee2a14f6d086a420ac0a44bd342898212ae2836f12c8a2460718685b44ba9a0901f41914d12e8624a0920615bc4b2982091b2183811205140c20a4048807e307) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2ce0ca808c6870aecd0e46502e64a8422a18094051030a0a409106204c007e009) a2aZ)
 (a2aU 0xe0ca604eca0ca886caf0b06cf30e8c8426242136f0ca86421aa500cd33c2a081969908370f2ca8460397240dd343a2990844c883172ec8a4603a9980c3dcb2a1081c8c303316cea84027978a0c4b5baa0109cda183821209110c04a405404a007e108) (a2aN a2aZ
 (a2aU 0xe2c0ca86ad0e08eacf084d2c50284a6462214052031410a0c10a4090862007e009) a2aZ))
 (a2aU 0xe0ca88d06ec42f006b02caf072f08a264a4821530ec8a264122480d4c33a28118c2108370f4c8a60432fa40dcb43a2980947a88316f2c8a60432f140cdbc3229018c66483752eca826412e8c0dc53b2a118845c283841421110c08a046401a007e108) (a2aN (a2aN a2aZ
 (a2aU 0x8cee0ca8ec8700c865068d12a6e6a42422a1821403205108c4089062034007e009) a2aZ)
 (a2aU 0xc6e0cb0ea92c408e62d0492a72ce6282a4642150f2c8a6241b9c40dbc34a289906e6883530ec8a6421c7980d4c3b229900eec50352ed08a64035f920dbcc3229180d7e303712ce8a4603bb0a0d4c3b229900e7a1838054092410a0c40a1092007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLRRLR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10ca4ce8a0a2ceec6a10e42ca68826642481441205110c02a408884a032007e009) a2aZ)
 (a2aU 0xbcb4413ab042a3b0243aa1ba9ab24a19099084c53b2881925d9203350ce820a473742254c33a00929cdd08572f4ca80427772485cbd3290209dda90974d0ea8042750a285cbc3210289d9c88936f4ca08247771444dbd32810a1dda50556d0ea08247509244dbc32010a9d9c485316eca84261718c844dbb2921885c6311570ce8a4261660a85d433a12988598291811421140c40a0460818207e1e8) (a2aN a2aZ
 (a2aU 0xec0ca10e8ace9064b048e832c684a662421803405221110c20a088c054007e009) a2aZ))
 (a2aU 0x10cae0ca86926b0ce0d0ae2b068c4e50324628241530eca82604f0e00d3cc32992083be9094f30ca62480cb24154bc329900a32a9034f0d286a420efa2453c34a992083288894f2d0a62480c922154bb42a0811b22883134cea68240e1984454bb2a1081a60603350eca62840eb9424d43b2a0091b14503350cea68420ec1244d433a9920838a489350cea84206b4120cc53b2289903aa321314eca62480e58c14c53b2a0109b8e303314ce8a6240be8a84c533a9a090374291314cea64280d70a14c533aa1009ad6283512ce8a4260de868544b3a98a1020c189512eca642808786154c3b2a1081a0a1834052091110c0c20a4007e347) (a2aN (a2aN a2aZ
 (a2aU 0x10cae06a2b0c8e0ca86690cb082e86244c241841421105082a088a061054007e009) a2aZ)
 (a2aU 0xeca0ca8d0328ae0ea906aec85306c4642842614cf12a62805b722253b44a898216dc8854ed12a02469b8a20d4c3b29908262060350f2c8a64036b14854bc3291a086a650952f0c8a6241a712854c3b2992085b2489530eca642095c920d3c4b21a810dac3114f30ca64281a98c153cc321a90869c291512eca462816c8a1544bb29180a5722834f12c8a62058b868543cb21a80962e19150f2ca468212986253c4b2990a04a61854052091030c0c10a2094007e248) (a2aN a2aZ
 (a2aU 0x2ce0cacb0e80ce8a4e906f51268864a46221821411205140c02a4090862007e009) a2aZ)))
 (a2aU 0xc08b00b08e6108e6caa4d08ed26930e6c264422150f2c86a240ab60453c4b29a010aab803530ec8a624083c28544b3aa18091c108330f6c824a60aa24253c4b2a01892a6903530ce842a60a922254c33a989202a2885512cea80624a8220c4d3b28a1181fe610f530c8246a08b181454bb2881a11b660316f2ca82460a7948453cb29820929c503370ce8a4260a69283544ba118a8298485370cea24068a0920bc55b218a90296308f152ca60842a50c0cc5b3a18a9027a289134ec8426a0a10a14c5b3aa0189272283409241104c40a2019007e2c7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xd00ac6e084acd0e68a92b066ce48642a42218414092051030a092089064007e009) a2aZ)
 (a2aU 0x41829439c23b28233c113a32cc1bb212889885344ba1a810d95091530eca26409a0300d344ba09a8167a8894f12c82460b9f220d44bb299020dde605314eca4602983180c53cb21a90860e51152f0c8460a37814153cc3229900d5e3212f50ca46803748c24bd432990a048a3054d2f0864a031d8a253cb42990a05322854f2d086420b418a0d33cc21a810e081914ed30864a212106253b4c2190a853c185805409241102a109404a007e228) (a2aN a2aZ
 (a2aU 0x2cf0a6e0ca80906c4b086f2463086a4c4221805421241109082c10a2054007e009) a2aZ))
 (a2aU 0x10ac60eac2ae470cc1062b290eca84824468212ed50a842610a440d3b44aa1098439083730ec8a46210f300dc4bb22990843ca0352d6ea820470b140dcbb42a0118c3a4834d36ea802470b0c0dbcb42a1018c3a2838214112089048c06401a007e108) (a2aN (a2aN a2aZ
 (a2aU 0x48ee0c86e06ca630ab082d2cf08a2c642841809403205120c108c062034007e009) a2aZ)
 (a2aU 0x8ae0ca90ca84e06b08ca8ce309224246e6421530eca86025c6500dbcc32a00995b4a034cf128a0625a9220cd3c32a0901dac503350cea8240786920c3cd32a0811ec6303512eca84207470a0cc353aa0811d1e1838112091050a0c2094064007e108) a2aZ)))
 (a2aU 0x133c2b832a4b9a8b40294321c32a1cd0a4b91a0908543cb29218819710550f2ca4860265c40d4bc321a90819509152d0ea684204b42154b43a9a10092d083730eca86420642885cc3b2a0990186a05730eca8260461a80dcc3b2a19081328a1730cea84260362215cc33aa10818d8883370eca48620661844d43b291a0818c609370eca264805d1814dc3b28990217460356f0c846a205e9425d3c32918a017850574f0ca462085e140d4b3c21a90816249174ed0846a20531224d33c2a099014448534cf0a8260451120dcbc32a1908188321530eca648205b8c25c4bb29209816c305712eca482065b0c0dcc3b2a19080f02a1712ce84a620550a45c4b3a11a880e6289712eca28460390a15c4bb28a1018e428352f0ca8462047068543cb2192880cc18950f2ca2864032861543cb28a1810ca183809421240c4091007e466) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe0c8a090a680ea4ca8a70ed0e4c426c264218054110c0c0892062034028207e009) a2aZ)
 (a2aU 0x82ce6a90a0c690e8102e66f0504a84ca624214cf30a864038d600d43cb2a0811e2290350ed2a8024788a20c54bb2a1081c2860312f4ca8402748940c4bb52a0109d224830f52ca802476f8c0c3d34aa0811dbe283405221111088c20a401c007e108) (a2aN a2aZ
 (a2aU 0xeaace6e0ca860b08c4eb0d0c6e6428428214412051030a0c10a2094048807e009) a2aZ))
 (a2aU 0x102ecacea900ec70a4a870e0ca87507248684242150f2ca46820ff442543cb289a013fb1034f12ca48620e542453c4b291a083b10894f12ca28604b4420dc53b2a0811bf8a036f30ca84260eaa285bcc32a10982f4883714ec82a460fd984545bb2918a03f4605714eca08642fc980c4bd32298903f052130f6ca62480fb9414c3d32a10983e650372f0ca86240da9285cbc329a0902b8491730eca64280ac92154c3b2a109828a483512eca28460958a45c4bb289a10380289712eca26480b28a15c4bb28a11825228370f2ca8246090868543cb298a1030418950f2ca62480b506153c4b2a0918230183805441220c0891034007e347) (a2aN (a2aN a2aZ
 (a2aU 0xce2e0c4ae86d00ca8ac90312e648a6426421841405203120c209106082c007e009) a2aZ)
 (a2aU 0xe690d08acee08c40ca86d27092f04a2a46422130f4ca862417fc40cd3c32289185fb083730eca8406356280dcc33a29810d38883370eca84603c0180cdbc3229900e84503750ec8a26414f8a0c4b53a298094f4183809405210c409204a034007e108) a2aZ))
 (a2aU 0xa4cee0ca8a0704d0926eaf24c86d30646824221314ce8a4620d94814c533a29180b65203512ce8a4620b7421544b3a29180add083750ec8a6420d93015d43b229900b64c03730ec8a6420b72415cc3b229900adc90334f0ca862408e1414d3c32a188123850374ed08a2460d31215d3b4228901b4c4832f50c8a4260d30c14bd43229081b4c3036f4d0a826408e0a15bd342a0981238283530eca86420a186154c3b2a1900a86183821441110a4088862007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcea90eca0eca4a1086ed0e48ca62864642218054031210c0c08a2064019007e009) a2aZ)
 (a2aU 0xe0ac8108c2eb08c40ca869024cc6f0624a46212cf50a802477ec40cbb45228811dfb083750ce8a460354b00dc53b2a1900d52a03752eca8640332180dcb3d229018e3c4836d34ea804638f0c0d3b4c2a19084ac1838054112089208c05402a007e108) (a2aN a2aZ
 (a2aU 0xa8ee04ace06ca8b066b08d2c4f064c282241809405221102c208c061034007e009) a2aZ))
 (a2aU 0xb08ce8d0ea0eb06cec69010a48c8a4246462212d4f08a26053bc80d343ca289904e908374d0ea862053bb00dc34baa18904e8903350ec8a60433c180c5b3d2298094e24832d74ea80625388c0d3b4c2a1900cda183805411140a088a05202c007e108) (a2aN (a2aN a2aZ
 (a2aU 0xcaaece0ca8c48b0e72b0890ed2864246221821409141084c10a4090262007e009) a2aZ)
 (a2aU 0xeac32e8ce0c8a0ca8e70ca5502a4846864221530eca86421cb600d4c3b2a18905ed083712ec8a26417b220cdd3b229908728503374ec8a62419c920c55bb2a1188728303156eca826419c8a0d4c3b2a19085c8183409221140c40a1092060407e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLRRL : E19B.Tree :=
  a2aN a2aTLRRLL (a2aU 0xa92f26ea8c0830ecace7285010e6a52cb08624421530eca864203660154c3b2a19008d9803530eca8642035c8854c3b2a19080d3205530eca8640234c80d4bc32992080d490970d2ea42680342415c34ba909820d090352ed0a68420352245c33ca918a00d088570cf2a4620834220c54b3a9218809c611152eca468202718245cbb2990a008c605172eca6420823180cd343a91a080cc50914d2ea286402c9414534ba8a1810b250334cf0a48620331244533ca89a100b248514cf2a268042c920d44bb2291880bc3212f50c864a20310c24bd432990a00b03052f50ca642082c0c0d44b3a299080bc2a12f4d086a420310a44bd342989200b02852f4d0a624082c0a0d4b43a299080a21a152d0ea842602286154b43aa108188a183441111088c20a4007e406) a2aTLRRLR

set_option maxRecDepth 100000 in
private def a2aTLRRRL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xce0ca8b2c62f00e90c6906ca5247026842a421512eca82047b9a40d4c33a28091ee6883530eca84207c3980d4c3b2a0901ed8503530ce8a2407c5120d44bb2a1081f14303512ce8a4207b60a0d4c3b2a1081eee1838054112091210c0c20a4007e108) a2aZ)
 (a2aU 0x42cee0c860ca8e90a6c6cb02f2d0aa6824421512ec8a40635ac80cd433a2989047308356f0ca862416c300dd433a29180dae88356f0ca842616b140d3cdb2a00994ba303734ce8a02650e8a0cd3db2a1009d9e183821409140a409046104a007e108) (a2aN a2aZ
 (a2aU 0xeca0ca890cea0b06ecca46ee508428664221405209121082c20a409104c007e009) a2aZ))
 (a2aU 0x10ca48a6f0ce0ca860702cad0ae32904e862244152f0c8a6420ec60154bc3229900bb1803350eca86240ebd014d43b2a18813af40350f6c8a426095a41543db229081a5690370d2e8a2460bca215c34ba28901af2882f750c8a6240969813dd4322988125a60316cf2a84260b212145b3caa1081ac8482f156c8a6240d50c13c55b229881354302ed730a82460850a13b5cc2a0901a14282cf3508a42608906133cd4229081a241832211090c0c10a4052007e247) (a2aN (a2aN a2aZ
 (a2aU 0xca90e0ea680ea650ae70eca68ec426284c21411205140c08a028c06201a007e009) a2aZ)
 (a2aU 0xaec2ecb0e0ca8a10c86c430f3086464842621530eca86421b6e00d4bc32a09904cd083730eca8624133220c5d3b2a1180ebe60316f4c8a4603af940d3cc32a1900cb6303156ce8a0247950a0c535baa0091e54183411221140c08a4092048407e108) (a2aN a2aZ
 (a2aU 0x2a70e8e0ca808d06a46ed0ed302c648a42218094032051210c0c10a2054007e009) a2aZ)))
 (a2aU 0xa8ec10ca6acf268e0c8a47228d10f2422464821512eca624808844154bc3298120a1110350ed2a8426091c28543b4a98920251085530cea642808ec20dd43b2918a0260c03712cea4826097a845c4bb2818a125ca0336f0c824a609694255bc32811a0a58503350cea86240959285cbb4291a08254489370cea0624894920cbd4321a90821a3112f70c842a60820c25bcc3298210a04303316cea84260910a85bcb429218824c291314cea268408e0a24bdb428109a2342834ed3086a24079864533cc2992081ae18952f0ca462807a0615b43caa18091ac1838094112409208c060407e307) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca6d08046ecc0e8aa8f06d28f08642a4221421241103084c40a1092060807e009) a2aZ)
 (a2aU 0xb0e8caf1220e8d04c0304f06a8ca86624846212d4f0a8460320c80cb43d2a1180d5708374f0ca8062582300dc3d32a018949490352d6ea8460381940cdbb42a1009e3c4834d16ea846038e0c0cbdb42a1009df6283805421140a2089064018807e108) (a2aN a2aZ
 (a2aU 0x10ac0cac8f30a640b08f0eca8a6c842626421803405211140c08a208c01a007e009) a2aZ))
 (a2aU 0x230230bac411bb2029b43a3b299d4c389a9090854c3b2a19083e308352f0ca28461043044d43b299208410c09530eca40268fe300d3cc32a0918410a21314eca4682104282544bb28109a3f8a034f30ca82460e0a2854bc328a118382891530eca648209c222543cb29900a26e88312f4ca28641041443d44b2990a041050514f2ca62408fe140cd3c328a118270491350eca64820e09223d44b2990a0382485152eca204689b920c3cd32a0990410320f152ca46281040c143d4b2899023f83032f50ca824609c0a84c53b291a08382288f152ca46280e08a144d3b28091a26e2830f34ca82640e086844bd328a190382190f314ca642809c0614c3d329908226e18380542121110894064007e3a7) (a2aN (a2aN a2aZ
 (a2aU 0xa4e0c8a0ca8c8af06eb04302a6268c46241805441121082a409106084a007e009) a2aZ)
 (a2aU 0xca6b0ece0ac8a912c6d3084e72f048642422134f0ca86205c4c40dcbc32a0811d86903730cea860439ba20cd43b2a0109f16603370ce8a420763920cc53b2a1009e84303314ce8a40277f0a0d4b43a29081d421838214052090c0c40a1052007e108) a2aZ)))
 (a2aU 0xf22c8c0e72b00c8a4eb2ce6446a912730e2468221314ec8a6420584824c53b229890161205314ec8a620458480cc3d322990816110930f4c8a6240584414c3d3229881161103512ce8a642033282544b3a298900cca05512ce8a620433280d434ba299080cc90950d2e8a6240332415434ba298810cc90370ed2a846204fa225c3b4aa109813e88570ed2a842064fa20cd433aa190811c609350cea86240471814d433aa188111c60334d0ea86420471424d343aa189011c50534d0ea8620447140cd3b422990815248934ed08a6240549214d3b4229881152482f14d28a4620248a23c534a29098092284f14d28a4206248a0bc354a29188092188f0d528a4260248613c354a290818921838214110c0c4032007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10ac68c2e0eac860e2ced0aca862846a4421441221110c20a4088860418207e009) a2aZ)
 (a2aU 0xe0c8a0ae2c0ca8ac690e4cf03308e642668421350ec8a62418ad00cd3b422809961b083752eca8406356a80dcc3b2a189059a88336f0ca8462189940d3c4b2a1180d4c303314ec8a6205090a0c53db2a0091dbc183809241110c409206044a007e108) (a2aN a2aZ
 (a2aU 0x10ea0a82ee6cae90ca0ca873062cc82464421821441203084a4090862051007e009) a2aZ))
 (a2aU 0xcb00cea4860eca328ca70af048d2702e682424150f2ca86420f8441543cb2a1900be1103350ec8a2460eeb014d43b228901bbac03314ec8a4260eea814c53b229081bbaa03530ce8a426077a2154c33a290819de88314f2ca84260eb941453cb2a1081bae503152ce8a2460d6121454b3a28901b584830f52ca82460eb8c143d4b2a0901bae303134ce8a4260d60a144d33a29081b582832ed50a84260740614bb542a10819d01838214112090c094062007e247) (a2aN (a2aN a2aZ
 (a2aU 0x2cee0c4ac8e700ca8ea70930ac48a6426421841405203120c108a064030807e009) a2aZ)
 (a2aU 0xcaa0ec6ae690c0850ced06e90b26486424221350eca86421bed00dc4bb2a1900e30a036ed128a6403a6a20cd3c3229009dec50334ed08a42075c120cbc53229809662303512ec8a6025400a0d434ba29081d46183805221141088c2091064007e108) a2aZ))
 (a2aU 0x106eca8c6a4f00b0e72e0ca8708cad04e2428421530eca86420ce60154c3b2a1900b39803314eca864207c4814c53b2a19009f1202f0d368a642085c213c34da29900a17083750cea846207c3015d433aa11809f0c034d1728a462085a415345ca29180a16902d4f728a642089141353dca29900a24502d6f14a86420cd92135bc52a1900b364832f750a84620cd8c14bdd42a1180b363030f5368a4620890a143d4da29180a24283411140a088c06201a007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10ca80a8ece8caca8e0f0688ca6462622441803441110a208886045202c007e009) a2aZ)
 (a2aU 0x2c3433aa01a43b303a12b8a944a42889a1118854bc321a8096b5411512ec8420a77ca8153cc321081ad8aa034cf30a84027a6a2853b44a8982167a88534f0ca6480379942453cb21900aeae50334ed086a205869244d433a99200d8c489350cea642815f1214bd43299200e583090f52ca64029a20c0d44bb21a908508291314ce846a034a0a2544bb2918a059a28530f4c8a6241488684c353a99200c76189809241105082c4091062007e228) (a2aN a2aZ
 (a2aU 0xf0c8cee0ca8a10c86c430f30a64a64842621803411221140c08a4092048407e009) a2aZ))
 (a2aU 0x8ab0ec6260f0ac840b02ef08cca862c644821530eca8642135600d43cb2a1081ccc90350ed2a8402733220c54bb2a188142260312d4e8a60251d140c4b3d2298814744830d34ea860251d0c0c34bd2a1881474283441221109084c20a4019007e108) (a2aN (a2aN a2aZ
 (a2aU 0xc4e0ca8b0c68d06ef0a6d2906468a242241821441203104a4089060852007e009) a2aZ)
 (a2aU 0xc5006eca0b0c8ef0c864d28a652e6886a42221530eca84207a8b00cc3d32a1081eaa903512eca8420764220c4d3b228901eaa60314f2c8a240764120c3d4b2a1081f103032f50ca84207648a0bcc53228901d92183821441211109084a4052007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLRRRR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10c8a0d08aaec8e4ac0ca68e704462622481821241090c029086045402a007e009) a2aZ)
 (a2aU 0x33a0432a32bc21b83229218cc4c093891a918853c4b2a18905b70a1530eca264097bb00dc4bb291a00df2a096f30ca462097d280d43cb21a8905d451152f0c8460a3739414d3b42190a859a48552cf0a6402968920d3c4b21a8905e23112f50ca64803780c253cc32918a05dc3054d2f0a468211c8a2534bc299020d282854d2f0a46029408a0d33cc2298904e61a12ed50864a03370624bb542190a844418580540924110294089062007e228) (a2aN a2aZ
 (a2aU 0x10ca808aceae6ce2ca030ceca86624428461821405110a028886204c034007e009) a2aZ))
 (a2aU 0x31c2bb832a104233aab1bcc49241a3ac910a1888543cb290a183531094f12ca24680d4c4154c3b2891a029310350ed2a42860d4c2253c34a891a0353085530cea24680a4c20dc3cb2a19083529216f12ca68240d4a445cc3b29a09029290370ed2a86420d4a285bc34a9a090352891730cea68240a4a20c5d3b2a11883ce603750ec84a620ce9444d43b21892833a505370eca264807f140dd433a1298833a491350ce8624a0ce9214dc33a899201fc483714ec8a4260ce8c84c53b209a9033a309316eca628407f0c0dc533a2909833a2a1314ce826a40ce8a24c5b3a98a101fc283841421210c08a041c007e327) (a2aN (a2aN a2aZ
 (a2aU 0x10caa90ec064ee0ca8670ca90a4e6842422c1805441121082a109406084a007e009) a2aZ)
 (a2aU 0x10aec8912aee08ca0eca50ca868526c6422462130f4ca8062599c40cd343aa018964d083714ec8a2461ba280dcc3b229018ce888336f0ca8426197140d5b43aa1018e42483750eca84621580c0d4db3aa09814fe283811421204c089406401a007e108) (a2aN a2aZ
 (a2aU 0xaec0ca04ecb0cae68e2ad42730e284668421803411209120c04a2094064007e009) a2aZ)))
 (a2aU 0x23ab2bb14201c3b2b040a3aa4b8cb241190899054c3b2a0901af580334f0ca84206bd500cbd4320a99024ca114f70ca2648086a815c53b2a10819cca03530cea48260bca2454b43a90a182be8894f0d2a02846aea20bcc53209a9024c508f516ca246808694145bd32a09019cc503350cea48260af9244d343a90a182f2488f4d12a08246ae920c3dd32a19082f03210f74ca26480bb8c143dd329908229c302cf5128a42608f8a833dcc2920981c6290d14f2a460826d0a0bb454a2891823e1a0ed370a4286071862433d4a901a09b4183209111084c2094064007e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe0c8a06ec204eca82ceca8b30ec4268a6421811409240c40a205023041a007e009) a2aZ)
 (a2aU 0x3aa34032a4314aba2a31b81ba4243b190891885434ba82109e991116f2d0862a416ba825bcb4218928580a05134ce8426a12c18154dbb2989025f660352f6c8a6205701485cb53a018a950a50536cf08a62051612845bb4a09182d344834d2f0a286053d0a45bc34a81a094542894f2d0a246096e8a0dbb4c2a1900e061a12ed1484a6212b0645b3cc291a00d9e189409221084c109028c034007e1e8) (a2aN a2aZ
 (a2aU 0xaf0aece0c8a08eac72d04930ce48462642218054092210c0c40a1092060207e009) a2aZ))
 (a2aU 0x3823282bc2032a23cb29329bc42149918989084dc3b282109ca141134cf0a0824727c244d343a010a9c9d08574f2c8a2047202485d3cb21081ac9090372f0ca8024717a285cbc32980a1470885370ec864a032698253dc3291a0847e3092f50ca24609230c0cdd33a80a11c54289316ec8264a11a8a15d3c32298814241a136d0ea480270a8645cbc3291a00c2e189809221140c40a1050448207e1e8) (a2aN (a2aN a2aZ
 (a2aU 0xb0e88a4f0eace90ca0ca8670e462462c421405203110a409088a06204c007e009) a2aZ)
 (a2aU 0xce2acf06e0ca8090c6a73084e42f12864a4221530ec8a6421b5c40dcc3b228901e2a903730ce8a2407be220c54b3a2818971c603370ce8a204734120cd43b2a18096f6303350cea86025568a0d4bc3229081c761838054412090a0c10a4052007e108) a2aZ)))
 (a2aU 0xe0ca80d0a860d0a82e870ecab064f294e324642421512ec8a642067e02544bb22989019f805512ec8a620467e00d44b3a29908131089512ce8a62404c421544b3a298811310834f12ca846206124253c4b2a10981849054f12ca8420661240dcc3b2a1188128889730eca842604a2215cc3b2a1081928883174ec8a64206618245d3b229890198605174ec8a620466180c5bcb2a118816e50916f2ca842605b94145bcb2a108196e503370ce8a4620429224dc33a2909810a485370ce8a420642920c3dcb22918817c3090f72c8a42605f0c143dcb22908197c303316ce8a46203d0a24c5b3a290980f4285316ce8a42063d0a0d44bb2291880ec189512ec8a42603b061544bb2290818ec183421211140c40a2007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x86e0ca8810e26b0ecb0c87082e2a4c64421821403109084c40a104a034007e009) a2aZ)
 (a2aU 0x90ecac930e0e70a8e10c630a6cca86624a44214d2f08a246114480cbc352a091850508374d0ea8426141b00dc3cb22909844e90352d6e8a24613d940dcbb42a098163c4836d12ea82641918c0c3cb5a29018cf4283821411140a4088862018407e108) (a2aN a2aZ
 (a2aU 0xec80cb0cb22e604e2c8690b0e8c24a6864218034092210c0c20a1094018407e009) a2aZ))
 (a2aU 0xa0e7002eca10ca86f0a8c930ce4d4a652842642134f0c8a6241014414d3c3229881405103530eca86420d9c2154c3b2a1900b67083730eca84620fb2415cc3b2a1180bec903730eca84620ba2215cc3b2a1180ae8883370ec8a6241039814dc3b22988140e603370ec8a6240979214dc3b22988125e483174ec8a2460fd0c145d3b228901bf4303316cea84260c20a14c5b3aa1081b0828336f0c8a26408b0614dbc322898122c183821409240c40a1052007e247) (a2aN (a2aN a2aZ
 (a2aU 0xcaa90ee0c8a06aec50ac930ec84862642214052211030c0c40a1092060807e009) a2aZ)
 (a2aU 0x8cce690ac0a70e8810a6e50e72c8442a624214d0f2a84207c2e00d43cb2a0811e9890350ed2a82407a7220c54bb2a0091cee60312f4ca842078f940c4b3d2a0109f064830f34ca80247930c0c34bd2a0901e8e283405211121088c20a401c007e108) a2aZ))
 (a2aU 0x100ca8e0ca8608ea70cc904ab06cf30864264422150f2ca84260e0e01543cb2a1081b8380350ed2a86420dec21543b4aa1900b7b0832f50ca86420b2a814bd432a1900acaa032f14ca86420e02414bc532a1900b80902f530ca86240ce9813d4c32a188133a602f316ca84260de1413cc5b2a1081b78502f6d12a824607a9213db44aa09019ea482f350ca846209d8a13cd432a1180a76282d0f72a84260df861343dcaa1081b7e183411221108c408a034007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10c8a0ec8ae08c28e2d0ac6c6a826446a421811441108c02a046202c01a007e009) a2aZ)
 (a2aU 0xac02ecaa8d04ecea90410e6930ac686246421350eca86421b1500d3cc3229881614a034cf128a2605b0a20cd3c32a1009cc0503350cea802478b920c3cd32a0091e74303314cea80427328a0cc3d32a0901d48183805209121090c2094064007e108) (a2aN a2aZ
 (a2aU 0xcc86f0e0ca8070ca4eb08730a4ca68424221803405221141088c20a4051007e009) a2aZ))
 (a2aU 0x120c8a0ae8cc8b0f06ea84ace9306ec6244262150f2ca2840757c4454b43a82091ce709152d0ea062493bc20dc4bb2a099055ca21750cea84621442285d433a99208522889174ec8206a55698145cbb200992d58603570eca028475592255c3b280921d54485570cea0264954920dd3cb22980955032136f4c86a043538c45cbd3209029d4c30552f0c8a04633e8685cbc320289953419170d2e802a471b86254bc3218928518185805421208c109025402c007e248) (a2aN (a2aN a2aZ
 (a2aU 0x6cc0ae4e0ca86ae90906cab04c824e62421811409105082c208c064032007e009) a2aZ)
 (a2aU 0xabb832a29c3a03c11b2b21c54b2411b2110884d3c322990871b0a134f0c86a043c54245c3cb209a9073890972f0ca628416c22254c3b2989205b4885152ec8260a5cd9814d43b21180af30603350eca84063b39284d43b28982160248536f0ca24069ac120d44bb21a900f28311530eca64821cd0c254c3b291882722303314ec86a241260a4544bb219288564289512eca64281560a154c3b29188249228312f4c8a6043c206844bd321a810dd419152f0c864a217f06254bc329908265c183803409241104c10a2054007e2a8) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTLRRR : E19B.Tree :=
  a2aN a2aTLRRRL (a2aU 0x10b2cad2e860e30ca8cb286e41268506930e624421530ce8a64204ce0254c33a29890133805530ce8a62044ce00d44b3a29188131209512ce8a42604c481544b3a2908193120352f0c8a64204a24254bc322989012890552f0c8a62044a240d4bb422918812e88952ed08a42604ba2154bb422908192e883350ce8a6420271824d433a2989009c605350ce8a620427180cd3c32299080e650934f0c8a6240399414d3c32298810e650314cf28a6420439224533ca2989010e48514cf28a620443920d44bb2a11880e2309512eca84260388c1544bb2a10818e2303512cea846203c8a2544b3aa10980f2285512cea842063c8a0d4b43aa118809618952d0ea842602586154b43aa1081896183421141090c40a2007e3c6) a2aTLRRRR

set_option maxRecDepth 100000 in
private def a2aTLRR : E19B.Tree :=
  a2aN a2aTLRRL (a2aU 0x9052ad2ca68e8030ecae10ca64b26c514e852662421530eca864201f60454c3b2a118807d809530eca842601f60154c3b2a108187d80352f0ca864201ec4454bc32a118807b10952f0ca842601ec4154bc32a108187b10352f0ca864200ec2454bc32a118803b08952f0ca842600ec2154bc32a108183b083730ec8a64201ea845cc3b22918807aa09730ec8a42601ea815cc3b22908187aa03730ec8a64200ea245cc3b22918803a889730ec8a42600ea215cc3b22908183a883370eca864201b9844dc3b2a118806e609370eca842601b9814dc3b2a108186e60356f0c8a64201b94455bc322918806e50956f0c8a42601b94155bc322908186e503370eca864201e1244dc3b2a1188078489370eca842601e1214dc3b2a1081878483530eca86420188c454c3b2a1188062309530eca84260188c154c3b2a1081862303750ec8a64200b8a45d43b22918802e289750ec8a42600b8a15d43b22908182e28334f0ca864200b8644d3c32a118802e18934f0ca842600b8614d3c32a108182e183421240c4092007e585) a2aTLRRR

set_option maxRecDepth 100000 in
private def a2aTLR : E19B.Tree :=
  a2aN a2aTLRL (a2aU 0x4e08b0d20e82b00b08c6f074a9248744cad30e262421530cea468201550254c33a918a0055405530cea4620815500d44b3a91a08055209512cea4628015481544b3a9188205520330ed4a4682014c224c3b52918a005308530ed4a4620814c20dd43b2a1908050c2172f0ca8462013b025cbc32a109804ec0572f0ca8420613b00dc53b2a1908050a216f30ca8462013a825bcc32a109804ea056f30ca8420613a80dc3d32a118804c90970f4ca84260132415c3d32a108184c90374f2ca684201294455bcb291a0803650956f2ca462800d94155bcb29188203650316ed4a864200d1284dbb529a10802e49174ed2a486200a1225d3b4a9209802848574ed2a482060a120dbd4b29a10804a3114f72ca468200d8c253dcb2918a00363054f72ca462080d8c0c3db52a19080342a12f6d4a684200b8a45bd34a921880282896f4d2a482600a0a15bd34a920818282834ed3686a4201206443b5ca91a080421890ed72a462801086143b5ca918820421838111208c064007e545) a2aTLRR

set_option maxRecDepth 100000 in
private def a2aTL : E19B.Tree :=
  a2aN a2aTLL (a2aU 0x429b251a9024c3b304aba0c11a4c3a3b29c9d43b089084c53b2a190801f211314eca8462007c824c53b2a109801f205314eca8420607c80cc3d32a190801f11130f4ca8462007c424c3d32a109801f10530f4ca8420607c40cc3b529a10801309130ed4a6482004c224c3b52990a001308530ed4a6420804c20dd43b29a108010c11750eca64820043025d43b2990a0010c05750eca6420804300dbcc329a10801ca116f30ca64820072825bcc32990a001ca056f30ca6420807280dbc4b29a10801c9116f12ca64820072425bc4b2990a001c9056f12ca6420807240db4c3a9a10800a8916d30ea6482002a225b4c3a990a000a8856d30ea6420802a20c4d3b22990801a620f750ca68420039843dd4329920800e608f750ca64280039813dd4329908200e60312f4c8a6420069483dc5329a10800e510f714ca64820039423dc532990a000e504f714ca6420803940c5bb4a299080184a116ed2a684200592445bb4a9920801648916ed2a642800592145bb4a99082016483314ce8a6420050a8435bca9a1080082910d6f2a64820020a2435bca990a00082850d6f2a64208020a0cc353a299080141a10cf72a6842002064433dca992080081890cf72a6428002061433dca9908200818382144034007e6a4) a2aTLR

set_option maxRecDepth 100000 in
private def a2aTRLLLL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca06cb20a6ecec26b04b08d51282e28464821530ec8a6043b64284d3c321a90870509172f0ca24087cc241543cb21081af3c903530ec84a0638ca2454c3b2188294d2885730ec86402b62a20c5cbb210a9873060934f0c8a42618a9284dc3b211a8858e489350ec8264a15f921543cb21928872e308f314c86402bc98c0cc53b21a810daa291512ec864a212f0a24d43b211882d6a28314f2c8a6205570684c3d3211a8856218912f4ca460835686144bd321180ac90183809403205140c40a2051007e288) a2aZ)
 (a2aU 0x432b9c01ab2bb23832a1a4293491c3a10908984d43b282109d0f091350eca0642948420dd43b2a0109d78c2174f2ca486035da445d3c3291a08574909570cea820475c92855c33a10829d7048556ed084026b5b920bd45b211a80d66308f314c8624a1580c15c533a28811cf02a1356ce804a27388a254db3a818a142c28514d6e86a4214f86455bc3209a8153618956f2c8260a5490615c353a1009ad44183805409120a028c061054007e228) (a2aN a2aZ
 (a2aU 0x2ac8aee0c8a08ae6a70c5304e24c86642214052031410a0c40a1092060807e009) a2aZ))
 (a2aU 0x108ec4acf0864e0ca86084b0d0a284f02262a461512eca86420e2601544bb2a1900b89803152eca86420dfd01454bb2a1900b7f402ed1368a64207bc213b44da299009ef083516ce8a6420dfa81545b3a29900b7ea0350d728a46207ba415435ca291809ee903156ce8a6420e2181455b3a29900b8860314f36a846207b921453cdaa11809ee482cf572a864207b8c133d5caa19009ee302f2d74a84620d10613cb5d2a1180b44183211140c088c05202a007e247) (a2aN (a2aN a2aZ
 (a2aU 0x2ae0c8a0ca8e8ad06b04c24f06468c26421805441121082a4091062048807e009) a2aZ)
 (a2aU 0xca06ce28d126e04e30cf08a72b0c88462a42150ed2a8620531c20dcbc3229900ec8c036f12c8a6403b0220c4d3b2a1081cbc60312f4ca842076a140c3cd32a1081c883032d4f0a86205198a0d3b4c2a1081da6183805409241120a209104c007e108) (a2aN a2aZ
 (a2aU 0x10a80a48ee0ca890cacea8712e64c642264218034412050a0c10a0852034007e009) a2aZ)))
 (a2aU 0x32841329bc02bb21324ab9189a3ac9d4c3b21890854bb42a189019d08552ed0a8620467420d44bb21298819ea11512eca6428065a81544bb299082196a0350f2ca486206424454bc3291a0819e90950f2ca6428061a41543cb29908218690352ed084a6204ca2454b3c211a8819488952ed0a462804b22154bb429188212c883152ec8a462067988454bb2918a0196605152eca4620865980c53cb2a118819052134f0ca6482067942453cb2918a018650514f2ca4620861940cd3b42291881324a134cf0864a20651224d3b42990a012c48534ed0a642084b120bcd432291881803212f50c84a620600c443d4b2990a01763050f52ca642085d8c0cc533a299081602a1134ce86a420580a44c533a990a015e285314cea64208578a0c4b53a299081501a130d4e86a420540644c353a1928815a18930d4ea64280538614c353a9908214e183821411209140c4007e4a6) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xaece0ca8e6ad00ca8d048a4930e684242261821441203104c0889062034007e009) a2aZ)
 (a2aU 0xe0ca80a50f0ae68c070c8ae8c70ce4624284214d2f0a824616fc80d3c34aa109847b08374f0ca8462118300dc3d32a19085a690316d4ea864031a940dcbb42a0118e524836d52e8a0247940c0cbd34229908454283821411108a048c06401a007e108) (a2aN a2aZ
 (a2aU 0x8ecc8ee0ca8810ca4ad06f250e6a46262421803409241120c20a1094048407e009) a2aZ))
 (a2aU 0xca0e8b06c6b0c8e0d0ea30ac4834e72424864210f52ca86420f6c2143d4b2a1900bdb083530eca8426104b0154c3b2a1081c12c034f12c8a2460ff24153c4b228901bfc903512eca8426094221544bb2a1081a50882f530ca84260ff1813d4c32a1081bfc60314f2c8a246094121453cb228901a504830f52ca84260fb0c143d4b2a1081bec3032f50ca842608f0a14bd432a1081a3c282f314c8a24608f0613cc53228901a3c183811409221140a4052007e247) (a2aN (a2aN a2aZ
 (a2aU 0xeca0ca820ceb0b28cecea870e68864264241441221105082c10a409084a007e009) a2aZ)
 (a2aU 0xe0ca6090ac0ca86b0c4ecf08b06f2448262421350eca86241c3500cd33c2a091869d08374f2c8a6241c2240dd343a2989050e883370ec8a4621a9980c3d5b2a1081d60303316eca84027900a0dd3c32a09904e2183809221110c04a405404a007e108) a2aZ)))
 (a2aU 0x72ce8ab0c84e80f0ca6410aed28ed0ca864422621512eca648204fe02544bb2a190813d805512eca864024f600d44bb2921880ed111512eca486202ac41544bb2921808ab103512cea486203b424544b3a921880ab085512cea486022ac20dcc3b2a11880ec921730eca846202aa415cc3b2a11808aa903730cea846203b2285cc33aa11880aa885730cea846022aa20c55bb29920813e609156eca864204f181455bb2a190093c603374eca846203b1484dd3b2a11880aa505374eca846022a940cdd33aa11880ec4a1374cea846202a9214dd33aa11808aa483156eca486203b0c4455bb2921880aa305156eca486022a8c0c55b3a921880ec291156cea486202a8a1455b3a921808aa283441220c10a4018807e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2aec10c6aae8ceac808ca6d08e864244261821441110a408846025082a007e009) a2aZ)
 (a2aU 0x108eca8b0ece0ca80f30a4ac86d26502466422134f0ca820657fc40cd343aa1180dfb083730ec8a064374280dcc3b22891843488336f0c8a40637f140cdb43aa1018d04483350eca84621540c0c4db3aa08194fa283811409204c209406401a007e108) (a2aN a2aZ
 (a2aU 0x108acad0e6e4b0c90e0ca868f0a462822461821441090c029086043402a007e009) a2aZ))
 (a2aU 0xe08caa9306d00c6ea8cb2e87084ee653042624214f30ca82640f560153cc32a09813d5803530eca82640dec2154c3b2a098137b08370f2c8a6420b0a415c3cb229900ac29034f0d2a86240afa2153c34aa18812be883174ec8a6420de18145d3b229900b7860316f2c8a4620e494145bcb229180b92502f70d28a2460e21213dc34a28901b884830f72c8a6420ae0c143dcb229900ab8302f16d2a84260ad0a13c5b4aa1081ab4283411209120c20a401c007e247) (a2aN (a2aN a2aZ
 (a2aU 0xc8e1086ced0a8926ea0c6a870aea64224421841403121084c2089060834007e009) a2aZ)
 (a2aU 0xac90e4caa0f0c64c104e8b04e8ca682642621530eca86421bbe00d3c4b229009e6a90350ed2a842079aa20c54bb2a18814ea60314f2ca8602592940c53b4a298096424830f52ca86205908c0c3d34a2988164a2834092051210c0c20a4019007e108) a2aZ))
 (a2aU 0x429b3832a2810b43a43b1b48a9c39ca28a11908544b3a90a01b0d2034f2d0a24860be42253cb4280a192f5083712eca68420c02445c3cb2a18092c49036f0d28a6240882285cc33a1a89025089172ed0a6820474a20dc4b3aa099030a621530ec8642a0c218154db3a8118a30660352f0c824a60901425cbc32091a81ca50534f0ca480266e140d5bb42a10982fc4a174ed0826a40bc12254bb42091a829648556ed0a04628a5120d44bb21a890304311512ec8642a0c08c14bd4328a1902583034f12c86a420bb06454bc3291a0823e189512cea462809f061543cb2a1180a22183805411120c40a082c007e327) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca8ce20ec48e06acc28b0b30466842a4621405221103088c20a1094064007e009) a2aZ)
 (a2aU 0x32a3c02a3233ab832a19422b1cc2b990908984d43b2a1810e9d0a134f0ca680438bc245cd3b298902694a0370f2ca82605a12485c3d3210289e8a90936f0c802a476c9224dc3b2081a94a6485370ec82064b5c920bd4db20a901d4e310f134c8204a7238c15d4b3a8a11863c291752ce8642a1940a14c533a08192e8c28334d6e8a20478f0684dbc321a900e5419130d6ea02865940624d3c32101a8e38185805209102c108c062054007e228) (a2aN a2aZ
 (a2aU 0xc20ca0ec508ac90e2469310a6e86a426421803411241084c40a209081a007e009) a2aZ))
 (a2aU 0xe8b0ec6260f0ac8402b0f0c8eca862c6448214cf3086a4212ae04543cb2990a04a49054f12ca6420927240d43b4a992084a48894f0d2a6402927220c54bb21a908438611134cea468211118244d3b2918a044460514d2ea4608319941453cb29180a44e50314cf2a4680319922453b4a9188244e4830f34c8a6403250c843cd32990a04843050f2d48a6043250a843cb5299208484289441203109084c20a4019007e208) (a2aN (a2aN a2aZ
 (a2aU 0xe064c08ec40a4ceca8d06eb04e8a82266421809441120c108a060434028207e009) a2aZ)
 (a2aU 0xcae6cc21084f092ae6a6ed28d27048642a24150f2ca82461b8440dc4b3aa0990720883530cea82641bf980d4bc32281895f250372ed0a8026563920dbcc32a0190dee3036f2d0a80643810a0d4c33aa0190e7c183811441221088c20a0494007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRLLLR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca0ac8ee02c64cf028d08ae870286446a21821441105082c08a106201c007e009) a2aZ)
 (a2aU 0xcb00ca80a6ec4e8cb06d0a832e4302846462150ed2a864216dc20dcc3b229810db0c034f30c8a60436d280cc3d32a188156c50352cf0a8620566920cbc532a18815a83032f4d08a6025688a0cb3d4229009c3c1838094412051209108c062007e108) (a2aN a2aZ
 (a2aU 0xec20ca884cf00ae8cc6af07122ea648642214032051210c0c08a1094062007e009) a2aZ))
 (a2aU 0x10b282a128ef290ac60c86a4630e930e6c64c2421512ce842a60eec82544b3a90218bb92034f2d0a24860ebc2253cb42891a03730854f2d0a04682c5420dbcc32a10983a89216f30ca86024e9240dbcb42a109837c8a16f0d2a820469b220dd433a920983b6611134eca86024ed180d5bc320a91821851136f0c8246a0de1415d43b29a0901fa50356ed082a460e49245d3b42190a83a648556ed0a42068e3120dc4bb229908242321512ec86a420910c45c4bb211a88256309714eca64820758c0dcc3b22899023e1a1712cea284607e064544bb298a101f018952f0ca62480750615cbc32882191b4183811421140c08a042c007e347) (a2aN (a2aN a2aZ
 (a2aU 0x10a4ca70e10eae0ca86708caf048862c244218094051030a0a109406204c007e009) a2aZ)
 (a2aU 0x128e10c2a68eb30ca104e30ec6ca86462c44821530cea8602535420d43cb2288196da903712cea82047b5220c54bb2a180948a60312f4ca862052e140cd3b42a18094644830f34c8a62052e0c0cbd34229809464283809441221104c20a4019007e108) (a2aN a2aZ
 (a2aU 0xc0cb0a52ec80286ecd08e72a90e82a4664218054092211030c0c20a4091007e009) a2aZ)))
 (a2aU 0x4032a3832a180bca429c213231c3c4b2918910a854c3b2a1900a6f80350ed2a864209a420d3dc3291a08262a09714eca46280952814bd43281920a52a034f16ca4862098a445c3d32909a02549052f14ca0468294a40bd4c32a1098240620f350c824a60929823dd432818a1226602f512ca82460901483cc5320a91824a510f714ca0268489940bdc4b2921881e6490f730ca46820799224d3b42921809a8482d172ea42860858a234dc3a909a01ee284cf512a408627b0a0b44dba92098216190d316ea462807b86133c54a920189ec183405211108c408a034007e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcacaf08eaca4e90c0ec6930a6e864246221821441105090c08a0294062007e009) a2aZ)
 (a2aU 0xc6eb0a8c40f0ac680ecb0b06eca8682426421512eca642099e600d43cb2a09815831216f0d2a2806560a2445d33a98209456609356eca0628515981544bb2881924fc60330d6ea280473d9444c3db289021dbc50550cf680a4278192444bb5289a016704892d16e8a0247818c85bcd32988216703054d0f6a824073d8a853c35a90a01dbc289441211084c20a4090818207e1c8) (a2aN a2aZ
 (a2aU 0xca6ece08c48b270d2cea6d084e8642a2421803405241120c20a109084c007e009) a2aZ))
 (a2aU 0x4b9b2aa43b02b3a38329b0a451951c9408921908454bb20929840f109512ec8426a103c414c53b290a18407103152ce824a6103c22544b3a109a840f085314cea4286101c20dcc3b22899040e921734ec864a2103a425d43b298a10406903730ce8a264103a285cd33a1928840e889750cea6284101a20cdc3b20a91840e511374ec8462a10394155c3b289920406503370ce82a461039244dd33a118a840e485570cea2648101920c55bb22989040e321516ec86a421038c44c5bb2a1908406303156ce8a6241038a8545b3a1a90840e291316cea86421018a0dc53b2a19083d21a1174eca68240f486454c3b298a103d2189350eca26480f486154c3b2a19083cc183811421240c40a0460807e3a7) (a2aN (a2aN a2aZ
 (a2aU 0xc2b0ec68f0cad06e81122ec6a886a424421809405121082c209406102c007e009) a2aZ)
 (a2aU 0x10ec6acf0e0ca80d086ae8b2c53084686424221530ec8a6025aac40dcbc3228901e1e90372ed08a2407c0a20cdc3b229900eb860336ed08a20475e120c4d3b229081e58303152ce8a6205588a0d4b43a29081d06183805441221088c10a4052007e108) a2aZ)))
 (a2aU 0x422bba9a34281243b3043a1a4498ad34b9898909054c3b2a0918187805530eca8240661e00d44bb2a11881310a1530cea8426034c2154c33aa10818d308352f0ca648206124254c3b2a0990182905530eca8260460a40d4c33a9a108136891512ce846a204a22254c33aa09900ce885530cea8260433a20c55bb29a10817a611174eca864205d18145d3b2a1900974602f512c846a205b9423d44b299208168504f512ca648025a140c54bb212988124491152eca46820429224dc33aa09900b4485370cea826042d120bc54b2a190817c321314eca462805c0c14c53b291882170303134eca864203d0a84c533a92188156291316cea264803a0a14c5b3a899020e8283512ec8a46204506854c3b2992080be189512eca824602a861544bb2a09018aa183441209110c20a4007e426) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xce46ec90e0ca810a8eb0c86704ca628244218034211050c0c089406102a007e009) a2aZ)
 (a2aU 0x10cb2ace40c8aee08ca69062cb302e482466241350ec86a2058b4845cbc329892062a905730cea62841892225cc33a9892061e88536f0c8a46036d1484dc3b28918257e50334ed0a84603851284dc33a89201e02489370cea246097b920c4d3b21a9085ac311134eca642815d8c144d3b29900a57a303134ce86a421840a444d33a99208600289134cea642817a0a144d33a9900a5ec283350ce8a62413b86854c33a1a8814e8191530ce8640a30d06154c3b219082c3c1838034051090c0c10a2064007e288) (a2aN a2aZ
 (a2aU 0xca8cb0ee04ad0c48470cf2ea864862622a1803421241084c08a1054032007e009) a2aZ))
 (a2aU 0xca10aec86e82cb060ae2cd30a492f0644682240f530c8a2460f84413d4c3228901be1103350ec8a4260c7b014d43b229081b1ec03314ec8a2460eca814c53b228901bb2a03530cea824608822154c33aa0901a2088314f2ca82460c4941453cb2a0901b12503350cea82460ab1214d433aa0901aac4830f52ca82460ec0c143d4b2a0901bb0303314cea82460c00a14c533aa0901b002832cf50a84260878614b3d42a1081a1e1838094412110a094062007e247) (a2aN (a2aN a2aZ
 (a2aU 0xe4b0ceac7006ce20c62ca930ec828648a421811409140c20a406043021a007e009) a2aZ)
 (a2aU 0xe0ca8a4f0cc26f00c46690f252f0ca64282a81134ec8a6043bfc80c4d33aa091849b083734ec8a604378a40dcc33a298095ca883174ec8a406358940c5cb3aa1810dda483316ec8a64215d0c0d4c3b2a0819448183841421110c08a046402a007e108) a2aZ))
 (a2aU 0xe0ca80b0c84090a4cf0c84eaae6d2e846264622152f0ca86420d660154bc32a1900b59803530cea8624087c2154c33aa188121f08370f2ca84620d5a415c3cb2a1180b569036f2d08a6240b22215bcb42298812c8883134eca826408a18144d3b2a098122860316f2ca86420d514145bcb2a1900b54502f6d128a4260cd9213db44a29081b36482f172ca84620ac8c13c5cb2a1180ab2303316cea86240a00a14c5b3aa1881280283409221140c40a101a007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10ca28cae0a2ece8ca106ec8ca6864642421403221110c40a048884a034007e009) a2aZ)
 (a2aU 0xe08caa8f0ccb0e80ca8f24690512c646226421134eca68205ae48444d33a8a0196a7091314cea04287abc215cd3b228811c86921734eca42087732415d4bb29009a558903734ce8a2047972285cd33a90821d6a885374eca20847839424dd3b288192696503370cea408277512244dbb2291885ec321316eca48603860c44c5bb219280de8309536cea82065460684c5b3a8a1814fe191356cea208653e8625c4b3a809a144a185809421140c10a4060428207e248) (a2aN a2aZ
 (a2aU 0xc0cb0e8d2a4028e72b08c5306ec82a646421805403241121088c40a2091007e009) a2aZ))
 (a2aU 0x10ac04b0cad08ee08ca62730c928af082466241350eca6842135c8454c3b2011a8cd0905530ec80426b28240d4c33a01298cd0889530ce80462b28220cdbc32289904c452136f0c8246a1349414dbb42289184c44a136ed0824a613492244d3b21a810cc0311134eca64083338c144d3b29900a49a303134ce86a403300a444d33a99200cce289134cea64209268a0cd43b2299084281a1530ec86a4210e06454c3b219082c20183841403109084c10a2064007e248) (a2aN (a2aN a2aZ
 (a2aU 0xc2ee0c4a0ca8e8c70ac9030f26486a426421841403205120a2091064048807e009) a2aZ)
 (a2aU 0xcad032e6c0870e20e904f0a69246ca8a6424212f50ca82407b5a80cbc532a1081ed69034f30c8a42072aa20bcd432a1081f1a602f314ca82407c6940bd4c3229081cc64830f52c8a40276d8a0c3cd3228109db61838214052111090c0c4032007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRLLL : E19B.Tree :=
  a2aN a2aTRLLLL (a2aU 0x52b13a4baa1b01342a3a1c3b28439b28d4a09418890544bb2a1908083809512eca8624020e01544bb2a1881083803530ec86a4201ec4454c3b292188061109530eca482601844154c3b292081861103530ce86a4201ec2454c33a92188061089530cea482601842154c33a92081861083712ec8a64201ea485c4bb2a1188060909712eca84260182415c4bb2a1081860903712ce8a64201ea285c4b3aa1188060889712cea84260182215c4b3aa1081860883156eca8642020982455bb2a1890082605156eca8620420980c5d3b22990807a521174eca846201814245d3b2a1098060505174eca8420618140c5d33a2990807a4a1174cea846201812245d33aa1098060485174cea8420618120cd5bb21a90807a311356eca48620180c24d5bb292098060305356eca48206180c0cd5b3a1a90807a291356cea48620180a24d5b3a92098060285356cea48206180a0c4d3b2a19080481a1570eca684201206454c3b2a1908040189530eca862401006154c3b2a1881040183441220c10a4007e565) a2aTRLLLR

set_option maxRecDepth 100000 in
private def a2aTRLLRL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x6ece0ca8cb2e40e8630d086b14924228a46421530eca80427b1420d43cb22809973890352f0ca806258c220c54bb2a1180f3a603350eca8260587920c3d4b2a1081f28303314eca80427838a0c4bd32a0901dca183811405209120c20a4054007e108) a2aZ)
 (a2aU 0xeca70eca0cb08ee30a6c0ca49264b02486482150cf2a8640364c28534bc29a10859509152f0ca260855fb015c3cb291820d8e9056f12ca4602962a40d44bb211a8855a60952ed086a403471244d33c219280d0048952cf0a640834492153c4b291a00d623090f34ca640295a8c0d34bc229900cee2a12f4d0a648030d8a24bd3429900a4ea2834cf3086a4215286453b4c299200d2e1894cf30a4628140061533cc291882470183809403205140a108c052007e248) (a2aN a2aZ
 (a2aU 0xcacf0206ec4e08acb082d2e8508642a4621405203121088c20a1094064007e009) a2aZ))
 (a2aU 0xe08ad290ca6c0a6f088712ea4caf2f0c442624214f12ca80426e9600d4c33aa099037b0a1530cea802469a420d43cb21a90835691150f2c864a20db2424c3d32a1009ac09034f30ca28640b222454b43a90a182f6889530cea42680af22154b43a990a02ba883172ec8264a0cf1813d4c3280a119fa602f512c864a20e49423d44b298210b8c50314f2c842a60e2122454bb2109a8338484d512ea206849d120bc54b22990836a320f152c86a420d50c43c4d3282109ab6302f350c8a6240ba8a833d4c292098336290ed712a46280a68a14c5b3a9881227e283411209104c20a401c007e307) (a2aN (a2aN a2aZ
 (a2aU 0xeac10ac6e90acd068a06ca86f30864224421809405121082c208c061034007e009) a2aZ)
 (a2aU 0xec306eac0d068ae0c6a890a4c4f302846a4221512eca2604981280d3b4c2a1009ec08a16ed128260a59f221533c4a8901a6d488334f0c846a218a1424d3c32118a86ca50534ed0846a21601224d433a190a84c2485350ce86402b5c920c3d4b21a8096bc3114f30c846a03a18c2544bb21a9084b2291314ce864a214e8a2544b3a1900ae0a28330d4e8a6205680684c353a1a88160819150d2e864a21190624c3d3219028c821858092051030c0c1094062007e248) (a2aN a2aZ
 (a2aU 0xc70caee0ca8086d04d0e8af2a6486a424221809405221141082c10a4052007e009) a2aZ)))
 (a2aU 0x2ba3431baa382431a832a11baa444933899108853cc321a89021381150f2ca6820484600d4b3c2a189020f0a150ed2a684208342454b3c2a1810a0b083314ec842a60822824c53b2109a8206a05714eca6024881280cc3d3210a9820290950f6ca0864280240bdd432189281fe604f730ca082647f180c5bd32902189fa50314f2ca482607a9244d3b42990a01e6484d730ea640286a120bcd432289901f82a0cf530824a607d8a23b544a091a81f4284cf530a046827c8a0b4c5ba299081f01a0cf152a468207b86234c5ba920819ec183409241104c208c031007e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2ea108a4ed06aae8c0ca691248ec86426421821441203104c108c062030807e009) a2aZ)
 (a2aU 0x3b292bc1b832a28141b19433ca31418a1208854bc328981266f80352f0ca028659ac2254bc32809a158908572f0ca862055c2285cc3b29a00957c891172ec84a6039918445cbb211a80e5660936f4ca846219894853c4b2099285c63050f52ca64209580c0dd4bb28a18164e291152ec826a058e8a25d43b2811a0e4628530f4ca846219406845b4ba100a9e52185441221110c04a4090848207e1e8) (a2aN a2aZ
 (a2aU 0x42ee06cb0c86e0ca8a26e92e8708a6c24421821405203140c089106202c007e009) a2aZ))
 (a2aU 0xca06e4c0850ce2f0ca86ca712552ae288642a21530cea84260cd42154c33aa1081b3508350f2c8a624106241543cb229881418903712cea84260ef2215c4b3aa1081bbc883530eca842610218154c3b2a1081c08603530eca842610094154c3b2a1081c02503530cea84260d912154c33aa1081b64483512ec8a4261008c1544bb229081c02303512ce8a4260d90a1544b3a29081b64283530eca82460c806154c3b2a0901b20183809441221110c20a4007e247) (a2aN (a2aN a2aZ
 (a2aU 0xcc06ea48f270c090ae6ead10a8c8a6422421821409241105082c4089032007e009) a2aZ)
 (a2aU 0xace0ca8eb08c6090c6acb2652704e64824221350ec8a6421c4d00d3cc3228099578a036ed308a64039b220cd3c3229081d7650334ed08a420763120cbc532a1881700303314cea84207400a0cc3d3229081d041838412091050a0c2091064007e108) a2aZ)))
 (a2aU 0xe0ca809122eb2ae8c66090a2cecb2512c684642421350ec8a4620584824d43b229098161205350ec8a420658480d43cb2a118815b10950f2ca8426056c41543cb2a108195b103370cea8462058b024dc33aa1098162c05370cea8420658b00dc3cb2a118812490970f2ca84260492415c3cb2a108192490372ed08a4620332225cbb42290980cc88572ed08a420633220cd433aa190811e609350cea86240479814d433aa188111e60334cf08a6420461224d33c22989011848534cf08a620446120c3d4b2a118811a3090f52ca84260468c143d4b2a108191a3030f4d2a846202f8a243d34aa10980be2850f4d2a842062f8a0bcb542291880e0188f2d508a4260380613cb542290818e01838214110c0a4052007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xaed0c6ea0eca86e90c0c6a90a8e864224421841403121084c20a084c031007e009) a2aZ)
 (a2aU 0xe50e0ca902cb26e08ca6708ed3048a682a4241530eca8642164c20dc4bb2a1810e14a036f12c8a604384a40c54bb229009e0c60312f4c8a602577940cd33c229009c424834d2f08a4027828a0d3b4c2a188153a183809421205140c4089032007e108) (a2aN a2aZ
 (a2aU 0xd0ea4eb0c810ea0ca8d046ea86e268644221809241120c108a060454028207e009) a2aZ))
 (a2aU 0xca10ca84e4a72eca0ec86f2d0692870468422214f30ca84260f6c4153cc32a1081bdb103350ec8a2460e83014d43b228901ba0c03314ec8a4260ba2814c53b229081ae8a03512ce8a426084a21544b3a29081a1288314f2ca82460e2941453cb2a0901b8a503350cea84260db9214d433aa1081b6e4830f52ca82460b38c143d4b2a0901ace303314cea84260d48a14c533aa1081b522832cf50a82460830614b3d42a0901a0c18382141124108894062007e247) (a2aN (a2aN a2aZ
 (a2aU 0xe08ca042ce0a2ecc68eca90f2686428a6421811409204c20a405403021a007e009) a2aZ)
 (a2aU 0x432c33a2a98234383b21bcc291a4a91892108854b43aa1900eef0a14f30ca62805bd28253cc32989026f2a0350d2ea62805ab2225434ba989026f0883314ec8460a37698144d3b2918825cc60352f0c86a205ba14454bc3219028dd250534cf0a460836712154bb429180a5a44830f52c8a6421728c84bd43291a00dce3092f50c8462a1770c1533cc229810dc21a14ed30846a2145062533cc2118a8542185805409241102c2094029007e228) a2aZ))
 (a2aU 0xf08ca0ca9002ea8c8b2ce4d246aef30866244621530eca86204cbe00d44bb28992032d10552f0ca28064cac40dcbb42289903248a16f2d0a64820ca2225cc33aa0990322883370ec84a260c298444d33aa0109ae060356f0c824a60959424dbc32898121d650334ed0a48620c11244dbb4218a9024e489350cea608248c120dbd432290982ca321516ec8624a0868c14c53b2992082043032f6d0a84620738a84c533a9a0902642914f6d08246a0988a14bd342a01891bc28372f0c8a4260b20685cb43a11a882f618950f2c8246a0af8615b43ca8a011a8e1834212090c0c04a4091007e307) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xc20ca08eacac690e50ec93026e846a642218214051110c0c08a0294062007e009) a2aZ)
 (a2aU 0xacf0ae8c07308ee06ca850c6b290ec6482422152f0ca68043aad0453cc3291a086a8a096ed128624a1a9221453cb21928857650914f2c8642a17a141453cb219082c9a503350ce86a205a71244d433a19028d6e485350ce86402b9a920cbc53229810e743214f12c864a21a10c253c4b299082656303314ce8a6043470a84c533a1a810d0e291314ce86402b130a0cc3d322989064c1a150d2e8642a14e0614c3d329900a52c183803205141088c2091064007e248) (a2aN a2aZ
 (a2aU 0xca02c8ed0ac906eb12e653024c86424a621803441211104c08a408a062007e009) a2aZ))
 (a2aU 0xcaaec7088c10ea60b04cf04e2290c268442614ed308a642131e00d3c4b2a18814c29034f0d2a8602530a20c4d3b22988142060312d4ea860251d940c4b3d2a18814764830d34e8a6025180c0c34bd229881460283421241109084c40a101a007e108) (a2aN (a2aN a2aZ
 (a2aU 0xca6f0ca04ceaeac70b0c93086c268484221803441205120c10a086201c007e009) a2aZ)
 (a2aU 0xb2c8ed04e80e6ca40e6c92f06ca8646422a821350eca8046322c40cd433aa0118c8b083714eca8406322a40dc533aa1018c8a883172eca8406322940c5cb3aa1018c8a483536eca80463228c0d4db3aa0118c8a283821441210c08a4062018407e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRLLRR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x108cac48e0e2c4ace8106e2ca68624a62841421241110c04a028885402a007e009) a2aZ)
 (a2aU 0xeb0c8e0c8a0ca8872b0d0ace492ec44266242136f0ca068437ad024d3b4280a11db308934ed08024a75f4215d4bb29810a5d6a03730eca840274722845bcb2a1900de852116f2ca684037994443cdb21298847c3116f50ca46281718c143d5b28918254e303750ec82a605368a44c53b291a084e2289570eca204870e8a14c3d322990853e1a134d0e86a205658644534ba180a9526185811221140c0490864048207e208) (a2aN a2aZ
 (a2aU 0x6ec0cb0cea26e502c08ecb30a8484a264281803405221110c2094088864007e009) a2aZ))
 (a2aU 0xcaad268e06eb02cc90ea41304e902a728624421512ce8a2460f1e01544b3a28901bc7803512ec8a4260efa41544bb229081bbe903530cea84260c922154c33aa1081b24883152ec8a246099981454bb228901a66603350ec8a4260dc9414d43b229081b72503350ce8a2460d69214d433a28901b5a483314eca84260e40c14c53b2a1081b90303314cea84260b60a14c533aa1081ad8283530ec8a24608386154c3b228901a0e1834112411090a0c40a2007e247) (a2aN (a2aN a2aZ
 (a2aU 0xca60d0aa08ce8b0ecf06c90c6a864224421821441105082c0889062034007e009) a2aZ)
 (a2aU 0xc0a6eca52d0e8c0e87029126f08ec6862a42414f12c860a43b9a4253c4b21810aee09034f0d286a043b9a2453c34a1900aee0883314cea682418b1844c53b298a1062c609134eca642813598154c3b2182896d650934f0c8640a3a894154c3b21900aeaa503530ce86a025b59244d3b4218128ea2485530ce86042baa920cbd432291886c43212f50c864a21b60c24bd432189286b43052f4d08a6421b10a84bd3421a9086d82912f4d08642a1ad0a153b4c2299086341a14cf308642a12a861533cc219082cc6183805441203111088c20a4007e2c8) (a2aN a2aZ
 (a2aU 0xcb0aec06eacc0e8ae30a5428530284646821803441221104c10a4092060807e009) a2aZ)))
 (a2aU 0xa0cf00e690d0cea6880eca650ecb0b262468422152f0c86a240b760454bc329a0812db803350ec8a6420b65084d43b2a18902d74034f16c846a208da425bc5329892020690570f4ca842066f240d3cb42128982bc8914f0d2862a40a8a225434ba881a128c883174eca46280b51813dd43292081a30602d50f28a2460b21283d344a09a902d248934f0ca60842a3920bc5d32918a02b2304f156ca48206a28c0cb53c2920981f0290ed712a640286d0a0bb4d42289182761a0d2f50824a6085062343d4a809a11f2183209141084c40a2051007e2c7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe08ac0c24e0ce2aca870ae90e486428a6421809411140c408a060432028207e009) a2aZ)
 (a2aU 0x106ecaa2ed00eca90c86e0ca872a8ec8246442130f4c8a46217f440d4bc3229180c51083750ec8a246124280dd43b228990532883572eca86421a1980cdbd3229188684503516eca84603148a0d43db2a09814ac183821405240c409104a030807e108) (a2aN a2aZ
 (a2aU 0x10acace0ce8ae508ac08ca73068e8462624218034092410a0c20a1094050407e009) a2aZ))
 (a2aU 0x10a8c0e8ca8f0c6aac4f01048cca864622642134ed082a641145044d3b4209a9044f40950cf280a463134245bd34228918450a216f4d08624a113a815b43ca28190c4c8a1374cea824610b988455b3a8a19042e611730ec86204b0f980dcb43a80a11c4a50936d4e86042b12140d34c3a88121c4a3050d74e80624b120c0c3b55a88192446183803241120c4091048428807e1c8) (a2aN (a2aN a2aZ
 (a2aU 0xc80ca04aceed068a2cb08930e6264a846218034051110a0c20a0894064007e009) a2aZ)
 (a2aU 0x10c2a90ece0ca860f06c470c48ca33068a44221350ec8a6205c6d00dc4bb2a1900e24a036cf128a2407b0220c53cb2a1081e2650334ed0a840276c920c3cd32a1081e8a303512ec8a4027688a0cc353aa1081d681838052091410a0c1092064007e108) a2aZ)))
 (a2aU 0x3823282c31ba4a2b8b0321c39432a19d3ca891889054c3b2a189019b105530eca8620466c40d4c3b2a1890165085530eca8620459420cdc3b212988198c11350eca284605fb014d43b28a10197ec03316ec8a4620662884c53b2a091817ea05314eca824065fa80dcc3b2a11880fc8a1712eca486203f22454c3b2a19080a4885530eca8640229220c54bb212988188511152ec846a205f1423dcc32891a016a504f730ca246085a940c5cb3a1a90811c491370ce864a205212245cb3a89920112485172cea2640844920c4d3b229188188321134ec864a205f0c23cdc32909a016a304f370ca426085a8c0c4db3a2990811c2a1316ce846a20520a244db3a98920112285136cea62408448a0cc3d32a11880fa1a12f14ca486203e8644c3d32992080a218930f4ca64280280614c3d32990820a018380942121094064007e466) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xac10a8cce6aae90c60f0484ca84826264218054411030a0a4091062048807e009) a2aZ)
 (a2aU 0x820e6c884ea700d0a86b0e2c6930eac464221530eca864218d420d4c3b2a0981624c03512eca8620589280d43cb2a0109dd650334ed0a8402748120d3c4b2a1009dd63032f4d0a80427480a0cbb542a1081c381838054112091209408a064007e108) (a2aN a2aZ
 (a2aU 0xb0c6e04aecc0a8e8ecf308a8ca6842622641803441110c208886043402a007e009) a2aZ))
 (a2aU 0x283b20432281a43b32c213ba2c0d30ca1099118854bc322918840542152f0ca8264100500d4c3b2a09903190a1530ec862a40dcc2254c3b298a102db0836f30c84a621012845bcc328a190400a03712eca28640c62245c4bb209a90372889712eca26840b6a20c53cb2909a03ee50516f2ca24806f9940d4c3b2a189025a4a1530eca284608092454c3b28992020848552f0ca682406e920dbd4b2891a03ee3054f72ca42806f98c0dc4bb2a09182022a1712eca68240968a45c4bb2989202082856f30ca862406e8a0d43cb2992083a618950f2ca64280bb861543cb2909a029c183805241110c4092060807e327) (a2aN (a2aN a2aZ
 (a2aU 0xca70c8e0ca88106cad0e64a50e642842a214032051410a0c40a1092048807e009) a2aZ)
 (a2aU 0x10accae30e0ca80d086ae8b247128248426642134f0ca80625b1440d4bc32a098161290352ed0a82605c0a20c54b3a280996d060334ed0a806258c920cc53b2a0811e76303350cea84207788a0d4bc32a0811e08183805411221088c20a4054007e108) a2aZ))
 (a2aU 0x10ecb220eca0ac904f2ac86914e6d26b048246421512ce8a4260dc481544b3a29081b712034f2d08a6240bec2153cb42298812fb083712ec8a6420dba415c4bb229900b6e90372ed0a86420942215cbb42a1900a50883350eca86420c21814d43b2a1900b0860336f0ca862408b9414dbc32a188122e503350cea82460a59214d433aa0901a964834f30ca86240990c153cc32a1881264303712ce8a6240920615c4b3a29881248183809441110c20a402a007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10c8a0ec62a8ec4e8c10e2cca68426a86421811409120a049406024c02a007e009) a2aZ)
 (a2aU 0x4ec260caee0ca8c690a902ed30ae686a42241350ec8a40632e480cd433aa1018c7508374f0c8a04632e240dd343aa0118c74883570eca82407af980cdbc32a1081ebe503174cea802656e8a0cdb53aa08195ba183821409140c10a4048432007e108) (a2aN a2aZ
 (a2aU 0x108c8cece050a80b084eca870e6ca624264218034212090c0c40a1092018407e009) a2aZ))
 (a2aU 0xa8ed080ea7008c6e4ea7290eca70ac4262c42152cf08a064348d00d43b4a28190d210836cf30a8604347a40dbb452a180951c883152eca8602546980cdb53a2818942c5036f50c8a2461460c0c35bd229809516283805211140c08a204c01a007e108) (a2aN (a2aN a2aZ
 (a2aU 0xc60ca048ec8e6ad2ca6f130a868a4264221821441211104c0894088262007e009) a2aZ)
 (a2aU 0x2ecab08c0ca4ee0ca890ca7526f0486464221530eca86421cde00d4c3b2a1810de9083730ec8a06437a220c5d3b2a1900f34503174eca8640398120c55bb2a1908732303156eca86421af8a0d4c3b2a19085c4183421209140c40a1092060407e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRLLR : E19B.Tree :=
  a2aN a2aTRLLRL (a2aU 0x10e0c84ae08ca204ca91290ec6d0a468b122e266421730eca846203fe025cc3b2a10980ff805730eca842063fe00cd433aa11880fd409350cea842603f5014d433aa10818fd403314ec8a46203f4824c53b2290980fd205314ec8a42063f480dc3cb2299080dc90970f2c8a6240372415c3cb2298810dc9036f0d2a86420372225bc34aa18900dc8856f0d2a8620437220c5bcb2a11880f850916f2ca842603e14145bcb2a10818f850316ed2a846203e92245bb4aa10980fa48516ed2a842063e920c3dcb2291880fa3090f72c8a42603e8c143dcb2290818fa3030f6d28a46203e0a243db4a290980f82850f6d28a42063e0a0b5c54a2990808e188d71528a62402386135c54a2988108e1831210c0c20a4061007e3c6) a2aTRLLRR

set_option maxRecDepth 100000 in
private def a2aTRLL : E19B.Tree :=
  a2aN a2aTRLLL (a2aU 0x438232902b438a182a4bb23b14a93241c9d48c3989084c53b2a1908071209314eca862401c4814c53b2a188107120330f4ca864201c4424c3d32a189007110530f4ca862041c440d4c3b2a1908053089530eca8624014c2154c3b2a1881053083752ec86a4201ba845cc3b29a10805ea09730eca6824017a815cc3b29a08105ea0374f2c86a4201ba445cbc329a10805e90972f0ca6824017a415cbc329a08105e903750ec86a42016a245cc3b29a108046889730eca6824011a215cc3b29a081046883572ec8a64201b9884dc3b2a190805e609370eca86240179814dc3b2a188105e60356f2c8a64201b9484dbc32a190805e50936f0ca86240179414dbc32a188105e503570ec8a6420169284dc3b2a1908046489370eca86240119214dc3b2a1881046483516cea864200c0a8455b3a9a108030291530eca86420098a254c3b2a1890026285530eca86204098a0d435baa19080301a114d6ea684200c06454bc32a190802618952f0ca862400986154bc32a1881026183821410c4034007e565) a2aTRLLR

set_option maxRecDepth 100000 in
private def a2aTRLRLL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca82e7006ea4e528cc4b30752b0e84862ca21530cea8620535c20d4c3b22898173c903712cea80427bf220c54bb228901f24503350ce8a6043ad920c4d3b2a0901f24303314cea86043ad8a0c54bb2a1081c8a183805441221108c20a4061007e108) a2aZ)
 (a2aU 0xe0c6a04eac0ca88ea6d0cb06f2a9068246242136f0c8a264163d00cd433aa0190d8d083750ec8a462158a80dd433a29900d2888336f0c8a62415d940cbc5b2a1810d50303512eca860430b8a0c53db2a0901cf4183821241110c409046084a007e108) (a2aN a2aZ
 (a2aU 0x10c6e0c482c8f00ca86e470d0a862a846a421809405121082c2094064029007e009) a2aZ))
 (a2aU 0x108ecb0c8aee0ca860e68aca7124926d046424221350cea26480e7500d4c33a1289835d091530ce8462a0e2c2154c33a81920acd083714eca84260e6a885c53b2990a0398a03712ec8642a0e52415c4bb29892038e90336f0c862a40d594255bc32a09812c050356ed0a84260e01285cbb4291a0826248956ed0a0628494920cbdc32128982d4311316ec824a60818c25c4bb281a09204303714cea84260db0a853cb42921882a8291714ce824a60d30a253db428109a2902834cf3086a240cd864533cc29920827a18950f2ca64280e20615b43ca9a009278183809241120c108c060407e307) (a2aN (a2aN a2aZ
 (a2aU 0x8ee0c860ca8e90a6c6c90230ec264a4a241809421105082a209406104c007e009) a2aZ)
 (a2aU 0xe0ca808ec4c26f0b06d05286f2aec6642a2841314eca82641b4480c4d33a290984c1083730ec8a640379240dcc33a29900c80883374ec8a406324140cdd33a29810dde483136eca846038a0c0dd43b2a0819456183841409110c20a046402a007e108) (a2aN a2aZ
 (a2aU 0x8c064d00a6cece8a8af0d3064ea46282241809403205120c208c061034007e009) a2aZ)))
 (a2aU 0xea2d00ac708d006e2a90ea6528cf270ec8464221530eca8642074e00d4bb42299081d10a150ed2a684206fc20cbdc32091a81cea052f50ca4068273280cbc5b2092981ce9092f14ca4086273240bdcc329a1081ca610f350ca24680721813dd432a01099b6602f712ca68240729443cc532892181c8508f714ca802466d940b5c4ba10a981ae488d730e8426a06b921354c3a882191a4482d370e8a4260718a84bdb42118a81c4284d370ea480266c8a0b4c5ba291881c61a12ed70846a207106234c5ba920819b2183441209104c2089034007e2c7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcacae7008ec4ed0686b085270e862424a21821441203104c10a086201c007e009) a2aZ)
 (a2aU 0x3b428c23ab039319b2c2032a1cc0b91a109288454bb200929ddd205152ec80246b58c80d4c3b200a91e4b089350eca026854f4215c3d328918265c90374d0e80a625452245d343a01289d54889172ec8a46039698845d3b212980e5861116f4ca846039594855c3b2a0811cf22a1174eca284071a0a454c3b291820db828536f4ca804276786845bd3288121d96185821441110c04a4048230807e1e8) (a2aN a2aZ
 (a2aU 0x4ae0ca882f0ab0c8cb0e72e4706c28426418414052030a0c2091060834007e009) a2aZ))
 (a2aU 0xb0cf30aec2e0904ac0ca86d2708f4326482464212f14c8a4261044414bc53229081c111034f12c8a4260bec2153c4b229081afb083712eca8642104a815c4bb2a1900c12a036f30c8a6240e2a215bcc322988138a883516ec8a6240fd981545bb2298813f660312f6c8a6240fd14144bdb2298813f450352f0ca86420d212154bc32a1900b48483512eca84620938a1544bb2a1180a4e28370f4c8a2640988615c3d3228981262183809441210c2094032007e247) (a2aN (a2aN a2aZ
 (a2aU 0xaf0c8a0a6ce8f0a6c0d04e4ca88426426214412051030a0c20a1094048807e009) a2aZ)
 (a2aU 0xe08acc068e0e308a90ca70ac68e6c22644a4212d4f08a0625c1c80cb43d22818951108374d0e8a6025c1b00dc353a29809510903530cea84261a3180c5b53aa180950a5032d6f4a80625428a0d3b4c2a1900e4e183805411140a088c04a032007e108) a2aZ)))
 (a2aU 0xe128c2a06b0ec2a490ecc06a512e5090c86e468221314ec8a462054c824c53b229098153205314ec8a420654c80c4d3b2a19080bf109134eca862402fc4144d3b2a18810bf103134cea864202fc2244d33aa18900bf085134cea862042fc20dd43b229188152c09750ec8a426054b015d43b229081952c03752eca864202fa425d4bb2a18900be905752eca862042fa40dd4b3aa19080be889752cea862402fa215d4b3aa18810be883572ec8a64204514255cbb229890114505572ec8a620445140d5cb3a29908114489572ce8a62404512155cb3a29881114483136ec8a6420450c244dbb229890114305136ec8a6204450c0c4db3a29908114289136ce8a6240450a144db3a29881114283821440a406101a007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xb08ec8ecb0a030c0c2f0ec6ca68264468421841421104c02a106402a018807e009) a2aZ)
 (a2aU 0x100c640e8ca270ace092e50ca870aec28a644214ed30a8460382c40d3b44aa118855308372f0ca8064382300dc353aa01894ca903316ce8a240715980cdbb42a1009c264836d14e8a6421818c0db4bd229890534283805421240a2089054018807e108) (a2aN a2aZ
 (a2aU 0xae2ce0ca8c02ea8ca8f0a6e6d0684426241821441110c028886043402a007e009) a2aZ))
 (a2aU 0x10ec2890eace0ca866108cad12e428b26464a4221530cea82640f5d0154c33aa09813d740352ed08a2640e542154bb4228981395083712ec8a4620f52415c4bb229180bd49036f0d28a6420e0a215bc34a29900b82883516ce8a4260b9181545b3a29081ae460352f0ca862408094154bc32a18812025034f70ca84620ce8c153dc32a1180b3a303714ce8a2460ae0a15c533a28901ab8283530ec8a26407b86154c3b2289811ee183811221140c40a084a007e247) (a2aN (a2aN a2aZ
 (a2aU 0xaec04eca90ecad086e10aec8ea6826462421821403109084c4089062034007e009) a2aZ)
 (a2aU 0xaec4c0e6ae0ca88650c4f0872d06e862422a1350ec8a406372c80cd43b229018d4908374f0c8a426173240dd3c3229018d40883370ec8a642195980c5bcb229900e62503530cea864213c8a0c5b53aa0099536183809441110c20a4048432007e108) a2aZ))
 (a2aU 0xc0a2e0b0e680a8f0c2e46cb10c87306ec6844221530eca86240c860154c3b2a1881321803530cea8624076c2154c33aa18811db08350f2c8a2640c6a41543cb22898131a903712cea82460c3a215c4b3aa0901b0e883174eca842607218145d3b2a10819c860314f2c8a2460bc141453cb228901af0503370ce8a2460a19214dc33a28901a864830f52ca82460bc0c143d4b2a0901af0303316cea82460a18a14c5b3aa0901a86283441221108c20a4019007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe8c2a4ec0ca8c0e8a702e4d08e6a46284212031210c0c04a109406084a007e009) a2aZ)
 (a2aU 0x8acf08c2e408b0c0ca86cf028f06a2466a42150f2c8a2641a9600d433caa1018e1b083712ec8a64036ca80c4d33a2988146a60312f4c8a640346140dcbb42a0118d964834d36e8a0247458c0c3b54aa1180c46183411209120c409048a02c007e108) (a2aN a2aZ
 (a2aU 0xce20ca90eac0b0ec468ce25308e846a62421803405211140c08a409204a007e009) a2aZ))
 (a2aU 0x10aec2e8d06c026e0490ea6ca930e6c486a242112f4ca826412e440cd3c32a0190c6508372f4c8a26412e240dd3c3228190c64883370eca8462122980cdc33aa1180c22483174ec8a20652d8c0cd5b3aa0811c5a283811441220c20a4050418807e108) (a2aN (a2aN a2aZ
 (a2aU 0x4aec70cee0c4a0cae4ca8f128a286824621409221140c40a1092060418207e009) a2aZ)
 (a2aU 0x10ac0cac20a90eea9306c924b06f2848426642152ed0a40863c842253cb42811a0f2108572f0ca86403c82485bcc329a010f20911530eca62409c7180d4c3b2128985b451152f0c8264a1c31415cc3b29009a57850372ed084a261c31245cc33a099285b4485530cea264095e120d44bb2291885b43214f30c862a41c30c25c4bb28118a5783036f2d08a4621c30a85c4b3a18a905b4289512cea620495e0a0dc4b3aa118869a1a1730cea48261a6864544bb298a1069a189530eca26481a686154c3b298902668183803421211140c08a048c007e2c8) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRLRLR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x82e06ca0702e8acf070a4cf0484a6c82421803421109084c10a206401c007e009) a2aZ)
 (a2aU 0xe0ca90ec8ac8b0e0b0c84ae871264c62442621530eca8046376480d4c33a28118c3d08370f4ca8604375a40dcb43aa18095be88316f4c8a026575140d5bc322891851e483370eca86421530c0cd5b3aa0099518283821411140c08a046401a007e108) (a2aN a2aZ
 (a2aU 0xe8c0ca8c270e04aece8b070d28aa246462814412031050a0c10a4090862007e009) a2aZ))
 (a2aU 0xe0ca80c6a02ae50cc90ae6730a8f30ec46428241530eca84260f060154c3b2a1081bc180350f2ca82640c9441543cb2a0981325103730cea86420efa215cc33aa1900bbe883134ce8a6240d818144d33a29881360603570ec8a24608d94155c3b228901a36503350ce8a6420821214d433a29900a08483712ec8a46208c8c15c4bb229180a323032f4d08a6240910a14bd34229881244283530eca86420a906154c3b2a1900aa4183441221090c20a0894007e247) (a2aN (a2aN a2aZ
 (a2aU 0xeae0c6a0ca8eca906b068d0e68862424421821441105082a0894062049007e009) a2aZ)
 (a2aU 0xec60ca828ce5300a70ce70ceaf3084a8426421530eca86403b9600d4c33aa0190ee2883530eca8620528980d4bc32298815e8503530ec8a602561120d3cc32a18815e8303512eca86025610a0d43cb2a18094cc183441221105088c20a4091007e108) (a2aN a2aZ
 (a2aU 0xe3104ec806ecaa8ec0ca8d52830a84626421805421209102c10a4054032007e009) a2aZ)))
 (a2aU 0x1c3b2a318ac383c1a2a83c30c23b32a1892110854c3b2992082878094ed30a64280a160154c3b2a1890283803314cea684207d4843c5cb2909a0215205314eca642806cc80cb3c5a89a101f9088f0d36a264806d420dd43b2a19081f4c21570d2a24680853015d433a918a01b2c034ed70a628407e2425345ca989201b4902f536ca682409f144353dca909a0222503350f6a86240a012835bc529920827e482d156ea68240a00c44bdd4291a0827e303134d6a862409f0a843d4da891a0222283441120a4089060818407e2a7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcb2c6d0ae8810e6a506ceec8a6864242a21821441205090c08a0294052007e009) a2aZ)
 (a2aU 0xe0ca80cae2eb04410c6ab028e52906462862c1152ec8a20659dc80c4bd322881967310374f0c8a4261a0300dd43b22891849c883570ec8a642160920c54db2a081947e303156cea80427918a0cc35ba28109e38183811441088a4092062050407e108) (a2aN a2aZ
 (a2aU 0x10aceac0d08ee50a8c08ca72906a8462624218034052410a0c20a1090854007e009) a2aZ))
 (a2aU 0x4031a80abb3832a12b43a1c11b1ac3a09190a04d43b2909a04394056cf30a486210da445bb4c211a80c349096cf12a846210da285bb44a19280c3488956f0c82a6410c9444dbc32011a8c3050574f0c80246b0b940d5bb42289904324a136ed08406a30c1215d3b420811ac2e4832d14ea480270b0c44b543a09902c2a3032d0f4a840270b0a84b53c218902c2a283803121090c40a046081c007e1e8) (a2aN (a2aN a2aZ
 (a2aU 0x2cc6eb0e0ca8b0c8490e3308ce864a42261821405203140c10a084c032007e009) a2aZ)
 (a2aU 0x820708a90cea40c30e6a6e8d2850ec6a4422150ed2a842078d420d4bc32288196c8c034d12e8a2065b0220c54bb2a0811cbe60314f2ca842076a940c3cd32a1081d5e3032f4d0a840271e8a0d33cc2a0109da0183809411221104a409204c007e108) a2aZ)))
 (a2aU 0x108eace0ca869270ace0cae30b08c654530e2462241530eca8426065e0154c3b2a1081997803530cea8462064c2854c33aa109812b085530cea842064ac20d4bc321298818e911530ec864a206124253c4b2918a01829054f12ca4620860a40d44b3a1a90812e891530ce864a203522254c33a892180d0885530cea2480634220c5d3b2a190817e605174eca864025f980c5bcb21a908188510f512ca682405a9413d44b29a08116a503152eca48620479244dc33aa18900c6485370cea8620431920bc54b2a1188188320f152c864a20628c24bd43298a1016c3052f50ca628045b0c0cc5b3a2990811e2a1316ce846a20528a244db3a891a0108285136cea24608420a0d44bb2299081401a1530eca684203b864544bb2992080e0189530eca824603786154c3b2a09018de183409211140c20a4007e446) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe0ca40ca8b06cc0ae88ea70d0e4862426241441203090a409088a060452007e009) a2aZ)
 (a2aU 0xac6d30af00ae84ce06ca90c8a4e70624824214f12ca648218ba4253c4b299020e1c9054f12ca6204986a40d3c34a9a10862e8914f0d2a604838722153c34a9809261a883152eca6820539984454b3a98a014e660912d4ea648036814244bd3299020d1050512cf4a684036812444bb5298120d104850f34ca860437e8c8434d3a992086083090f34ca64029708c0c3cb52a0190dfa2a10d2f4a68421820a443cb529810a5c2283403205111088c20a401c007e248) (a2aN a2aZ
 (a2aU 0xca0ca04eb0c8ad0e68f08c8a70824662421821411205140c08a028c01a007e009) a2aZ))
 (a2aU 0x30abb832a03941ab241b2ac321c8d39c1a10908543cb2099283ed10550f2ca06284fa440d3c4b2920983910914f12ca46280c4c2153c4b28a0192c7083712ec862a40fb2825c4bb2982093e8a036f30ca84620e42285bcc32992083128896f30ca82604b1a20dcd3b21a8903ea611734eca08264f9980c4bd32299083ea52112f4ca80624f9940d4c3b2a09182fc4a172f0ca28640bf12454c3b2a1908294483712eca28460910a45c4bb289a10302289712eca26480cf8a15bcc328a11823428350f2ca8264091068543cb298a1033e18950f2ca62480c086153c4b2a0990234183841409220c0491034007e327) (a2aN (a2aN a2aZ
 (a2aU 0xec210c84af08cd306a04f02ca68a68426421841403121084c209106082c007e009) a2aZ)
 (a2aU 0xce3048ceae10c480e430cca872906aa6842621530ec8a624165420dc3cb2a0981680903712ce8a24079f220c4d3b2a1009dd260312f4ca8620521940d4b3c2298094824830f34ca86205200c0cb53c2a1881450283805409241120c40a2019007e108) a2aZ))
 (a2aU 0x2b43a34ba282492b98423b3b2a40c8c2909911884c533a8a118367211314cea26480d8c80d44b3a118a835b085512cea06482b6c20dd43b2a0918366c21750eca62480d8b00dcc3b2190a835a905730eca60482b6a40cdbc329209833e511350eca628408d9424dc3b2900a1a34503750cea84260d59285d3b420929834e489570cea04286a4120cc53b2920983563112f50c842a60d38c24c5bb2900a1a903034f6d0a84260cf8a85c533a89a10236289516cea042868d0a0d3b4c2992082841894ed30a64280ce06154c3b2a1809282183809441120a4089060407e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xceb08e6ce064c0708aeca850eca2864a4221809403121084c40a106201c007e009) a2aZ)
 (a2aU 0xca60aec0ed08c90ea6b2904ed306486424221530eca86403a8c40d4bc32a10984a090352ed0a842619ba20c5cbb228811eb8603350ce8a462161920cd43b229009e64303350ce8a6025240a0d4b43aa1009d32183821441209084c10a4052007e108) (a2aN a2aZ
 (a2aU 0x8cce65008aecad0e6e691270a4a62428421803405209120c10a206401c007e009) a2aZ))
 (a2aU 0x48ece06cb002ca88f2c6cf062a70e26a484214d2f08a26413bc80d343ca289904e708372d0e8a62413bb00dc34ba298904e6903530eca842613b180c5b3d2a18094e44832d74ea80625390c0d3b4c2a1900cd8183805411140a088c05202a007e108) (a2aN (a2aN a2aZ
 (a2aU 0xcae8c2046ece08cac308b30a688642a4621421203141084c40a1092060807e009) a2aZ)
 (a2aU 0x2cee0ca9086d204ca6eb0c875270ec6a84422134f0c8a6205b5c284d3c321a80971309152f0c862a41c924254bc32101a8f2a90552f0c804a2761a225cbc32189284d0885730ec86240b5e220c54bb209812f2c60336f0c8a2047b31284dbc3209029eec485370ec82406b81120cbd4321a809728311512ec864a21c88c24c53b21a8094be291512ec864a215b0a2544bb21900ada828312f4c8a6205ba86844bd321a8095e219152f0c864a217906254bc32190a8690185841409205102c10a2054007e288) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRLRL : E19B.Tree :=
  a2aN a2aTRLRLL (a2aU 0x2380b2c02c3b1b022c0bc39a294b29a49c3b1910885c4bb211a880cd809712eca8246032e015c4bb2a09018cb80352f0ca486203244454bc3291a080bf10950f2ca286402ac41543cb28a1810ab10352ed084a62025c2454bb428a19008b08552ed0a2860422c20d45b3aa19080c6a05516cea8640231a80dc4b3aa11880c48a16f4d0a6284030a215bd34298a010c2883156cea6482030181455b3a992008c0603174ec8a46202614845d3b219288092508f750ca82640221413dd432a0981088502f74d28a46202f9283dd34a98a100ac484f74d2a628042b120d4dc32921880bc311536eca482602e8c154dbb2920818ba303174d28a64202e06833dc52129880b619130d6ea642802a0614c35ba990820a8183441220c1094028807e3e6) a2aTRLRLR

set_option maxRecDepth 100000 in
private def a2aTRLRRL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xa8eead0e0ca8604e62a70ca95092c264c228414f12ca80625b9420dbcc32a18096e4883512eca84603cd980d43cb229180f36503530eca86403b6920d3cc32a1900f3c3034f30c8a4603bc8a0d3c4b2a1180ef2183805411221140c08a4092007e108) a2aZ)
 (a2aU 0xeac90e102808ec2c50a92690b270ec642a462130f4c8a60256ac40cd3c32298905a1083730ec8a406357a80dcc33a2881942888356f2c8a64036a140cdb43a29900da6483350eca804632e8c0d44b3aa009945c283809405240c409106201a007e108) (a2aN a2aZ
 (a2aU 0xcae8ac04ceaa0e8cd086f30a68864264221441203121084c10a0894062007e009) a2aZ))
 (a2aU 0xe0ca80c90ed2e84a090ae2b0c286f3064264642150f2ca82640d6441543cb2a098135910352ed0a846208842154bb42a1180a21083730ce8a2640eb3015cc33a289813acc0372ed08a6240eaa215cbb42298813aa883536ce8a2460c298154db3a28901b0a60372f0ca84620969415cbc32a1180a5a5032f50ca864208a0c14bd432a1900a28303314ce8a4620bf0a14c533a29180afc283530eca826408906154c3b2a0981224183811441220a089404a007e247) (a2aN (a2aN a2aZ
 (a2aU 0x10c8a0ea8c80caeb08d0e6cc6a8624426421841411108c04a026202c01a007e009) a2aZ)
 (a2aU 0x8ae0ca8ad286e0b0c84904e2f302626c4462152f0c8a6043b6500dbcc32288194d2a034ed30a820479ea20c53cb2a1009eca50334ed0a8420727920c3d4b229809682303512eca84207178a0cc3d32a18094841838092411050a0c4092061007e108) (a2aN a2aZ
 (a2aU 0xca30cee0ca80d2e84906cb306e48462a64218114092031050a0c2094064007e009) a2aZ)))
 (a2aU 0x100a4ce0ca860a90ec270ca8ce630af3046284241530eca862409460154c3b2a188125180352cf0a862408342154b3c2a188120d0832f70c8a264093a814bdc322898124ea0370f4ca84260932415c3d32a1081a4c902f370c8a2460929813cdc3228901a4a60316f4ca842608b14145bd32a1081a2c502f730ca826406b9213dcc32a09811ae482f350ca84260920a13cd432a1081a48282f316c8a24607d0613cc5b2289019f4183421209140c4089032007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xce8e08cae0ca890c4b0c68e725062a442621821403205108c108c064032007e009) a2aZ)
 (a2aU 0xca8ee0ca8a090c6ed084904ad06ea246642212cf508a460321440cbb452a1900c85083750ce8a460321300dc53b2a1900c84a03174eca864219c180c5b3d2a19086364832f56ca864218d8c0cbb5d2a19086701838054412209408a051028807e108) (a2aN a2aZ
 (a2aU 0xeca0ca9004ca8b2e4c6d0af0c8e862462421421209105082c10a209404c007e009) a2aZ))
 (a2aU 0xaed22eb06ce0ca80906cad285070634528644221530ec8a6240ff44154c3b2298813fd103530eca86240e842154c3b2a18813a108374f0c8a6241042415d3c3229881410903730ec8a6240dc2215cc3b229881370883174ec8a46210398145d3b229180c0e603570ce8a26409992155c33a28981266483374ec8a2460fb8c14dd3b228901bee303516cea82460d80a1545b3aa0901b60283730eca86420928615cc3b2a1900a4a183809441220c10a4052007e247) (a2aN (a2aN a2aZ
 (a2aU 0x106eace0ca8e0c4ab0c6ca86f04c428628421821441204c08a104a034018207e009) a2aZ)
 (a2aU 0x231c3a33832a32ca41a44ba939c932990908854c3b2a1908715121530ec862a41ac24254c3b2891a058a905530ce84a621c0a2454c33a18a9068088952ed08624a1bca214dc3b28190a6fe603350ce8a4603879284d433a09a815ee48936ed084620b7d120cd43b211828e88305512ec86420ba28c0cd433a1a890708291350ce8460a3730a1544b3a19082e0c28352d0e8a60254406854bc3219280d5418934d0e8642a11386154b43a19082d401838034052090c0c40a2051007e268) a2aZ)))
 (a2aU 0xd2ae2b0cf2480e708acf246900ca8645230a648221314eca8642057c814c53b2a190095f20330f4ca8642057c414c3d32a190095f103530cea468203da82544b3a918a00caa05512cea4620832a80d4b43a91a080f690950d2ea4628032a415434ba918820ca90370ed28a642054a28543b4a1928816688970ed2a426804f2215c3b4a9098213c883350cea486203d984454b3a909a00ca605152cea4260832980cd343a921880f651114d2ea42680329414534ba909820ca50316ed28a462054928453b4a1a90816649116ed2a462804f12145bb4a9188213c482f14d286a420260a443d34a192880982890f4d2a64280220a143d34a99082088282f0d5286a4202606443b54a192880981890ed52a642802206143b54a990820881838114090c0c4032007e406) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xed0a4e8cb00ca80a4cf06cb0e86628246421805411240a028c06205081a007e009) a2aZ)
 (a2aU 0x382a3032a033a8a9c233938b44c23a909990a054bb4282109e1d091530cea0624988c20dc3cb218290e2890970f2c8604a389a414dd3b2a0811da8621370cea820478292855c33a988215a2485570cea620492b920bcc5321a908550310f134c862a412e8c24c5b3a280994ec2a1572cea08643098a45d4b3a01289ce428950f2c82a0656e864543cb20829960618912d6ea426817006154b5ba18902df6183409205120c10a028c054007e228) (a2aN a2aZ
 (a2aU 0xc4e0ca8b0c66ce908b0ed306e468a242241841421203084a2091060854007e009) a2aZ))
 (a2aU 0x23841bab233c2a1383229a48c1a948c309929084c3d32a19083e1120f530ca86402f7c40cd43b218a903dcc09350eca80426ee300cc53b21a8903dca11314eca84026ee280d4c33a299082708a14f0d286a42091a24543b4a19288246889530cea6420877220c53cb298a1031650914f2ca64280dc941453cb29900a31450334ed0a62840c01224d3b42990a036e484f52d0a82406b1120c3d4b29a0903163110f52ca62480dc8c143d4b29810a3143032f4d0a68240c00a44bd3429892036e284f34d0a84206b10a0cbb5422990826a1a12cf5086a420838644bb5421928820e1890ed52a642807686143b54a990821c01838054112090c094062007e367) (a2aN (a2aN a2aZ
 (a2aU 0xe2860ae8e0ca8b0c6d04e329064c64a42281803441205120c10a084a034007e009) a2aZ)
 (a2aU 0xca0aec68070eacb04cece709290e482644221530cea860436dc20dc4bb229900ef8a0372d0ea82407a9220c4d3b2a1081d5a60330f4ca8420776140d4b3c2298095544832f14ca86025248c0d3b4c2a1081c60183805409241120c409102a007e108) a2aZ))
 (a2aU 0x2b83ac3438328a134ba29a4c1b2a89cc218910854c3b2a1908335221530eca86420cc480d43cb21928833290970d2ea20648cba40d43b4a1a90833289170cf2a26048cba20d4c33a1a908266611530ec864a20999824d43b2990a01e2605350eca6420878180cd3c321928831e50934f0c8642a0ba1414d3c32988122e650334ed086a420c79244d3b42189282e848534ed0a60248b9920d3cc32291882fa3214f30c864a20c58c253cc32190a82d83054f30ca62408b58c0d3cb42299082fa2a14f2d086a420c58a453cb42189282d82854f2d0a64208b58a0d3b4c2299082701a14ed308642a07786153b4c2a10819dc183805441111088c20a4007e367) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x106ac0cea4e6caae8c0f0648ca6842622841803441110a408886045202a007e009) a2aZ)
 (a2aU 0xac0d0a870ce8acb08e610a4e86f2464824221350eca86241ad500d44bb228109deaa036ed128a24079b220cd3c3229009c9a50334ed0a8402762120c3cd32a1081e62303314cea842071c0a0cc3d32a1081d30183841209121084c2091064007e108) (a2aN a2aZ
 (a2aU 0xc90eca0ae6cc304e810e4ae92c628a6446218034052091210c0c20a4051007e009) a2aZ))
 (a2aU 0xe90cb0ace40ca8a0e82cf06c2d265026468421350ec8a462134d00cd433a289904a5083752ec8a264126280dcc3b22918847888316f2ca8604333940dbc4b2a1810c8e303516ce8a0247070a0c53db2a0901c68183811221140c409046084a007e108) (a2aN (a2aN a2aZ
 (a2aU 0xcaa8f2c04e6cc690ee90730cea682424a21821403205140c08a106401a007e009) a2aZ)
 (a2aU 0x3283239c43832921cb8b241b2c90c391a0a8904bd43298210efaa092f50c8604a3c52814bc5329a010efa9112f14c8640a3c52415343ca1a8815b68914cf12862a056da223cd43298210eb2608f350c8604a3c49813cd432980926b4602f314ca68043ac9443cc53219028f12504f314ca62049ad140b543ca1a890590490d4f12862a4164122354c3a990824aa4832f4d08a6043c28a833d44a99208594288ed512a60249bb8a0cbb54228190f0a1a0cf152a68421650643b454a988126ee183803441211109084c2034007e2a8) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRLRRR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xaec904ec0e2c6c0902ef0a4ca862864a6421821403109084c40a106201c007e009) a2aZ)
 (a2aU 0xace4e06ca0ca8ae690cd068f124868624242134f0ca8246177440d4b43a28118d2f08356f0ca842617d300dd343a29018d84883570eca846217a180cbc53229081dc4303356ce8a02476e8a0dc3cb2a188143e183841421210a0892054048407e108) (a2aN a2aZ
 (a2aU 0x8ceaa8ec10c8ae8ac0ca870c6e624462241441205110c02a209084a02c007e009) a2aZ))
 (a2aU 0x12ace0ca8d22b06e070ae8490c4a730cea6824421512cea82640f1c8854c3b2a0109bc320350f2c86a240f2a445434ba898213c890350ed2a28640f022454bb42190a83c488572cf0a80462cba20cd43b298a10266609350eca64280e11814d43b29809226060334f0c862a40ee9424d3c32980923b850334ed0862a40e81224d3b42189283b248534ed0a60428e7120d3cc32289903aa3214f30c86a240e50c453cc3218a903903094f30ca60428e38c0d3cb42291882f82a14f2d086a240d68a453cb4218a902dc2894f2d08624a0dc8a153cb42989022da28350d2e8a4620e086853b44a9a1082201914ed12862a40848625434ba989022101838094111050c0c20a4007e387) (a2aN (a2aN a2aZ
 (a2aU 0xecab0ec80eac4c906a0508e6ca86824246218034211050c0c08a105402a007e009) a2aZ)
 (a2aU 0x108ace06caa0d086c6a90f04e8eca4426284212d4f08a062548c80cb43d2281895a108374d0e8a602548b00dc353a298095a090314d6ea8602570140c533daa18096504832d56ea80625940c0cb53daa01895c0283805411140a088c06201a007e108) (a2aN a2aZ
 (a2aU 0xaecc8f02e4ce90ca0ca6951246e6842a2461803441211104c08a4092062007e009) a2aZ)))
 (a2aU 0xe712c8aa0c90480b0eced0522a8d0cea82426461512ec8a6420bb601544bb229900aed803152ec8a6420ad501454bb229900ab5402cf136a8642071c2133c4daa19009c7083516ce8a6420ad281545b3a29900ab4a0350f368a462071a21543cda291809c6883156ce8a6420bb181455b3a29900aec60314d728a4620719414535ca291809c6502ed572a86420718c13b55caa19009c63032ed74a84620a60614bb5d2a1180a98183211120c089404c02a007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xce2e0ca8ce7080c8aa4e30930646a4842261803441205120c0889062034007e009) a2aZ)
 (a2aU 0xea70e0ca80ace490c6a708cf2b04c2846422134f0ca86043a5c40cd3c32a1890497083750ec8a406326280dd43b229018e4c883570ec8a6421a0980d5bc3229188694503734ce8a6025498a0cd3c32a099050a183809405220c409104a034007e108) (a2aN a2aZ
 (a2aU 0xcae0ca8eb0ca08ec4cf30712a68864246221821411205140c02a4088862007e009) a2aZ))
 (a2aU 0x39cb2b2c13b832a0241ab2a1c14b3c2091890844bd328a101c9911152d0ea4802725c2454b43a9180a49508374f0c820a6524a425cbd3280921c9090572f0c802a47182225d343a809a144e88572f0c80264b1d220cdd3b2a1900c88621570cea86403109284dc33a92188434491570eca468030f122545bb22990848e321512ec8246a1230c144d3b2280994582a1134ec8206a5128a144d3b20811ac6e283821405208c40a105021c007e228) (a2aN (a2aN a2aZ
 (a2aU 0xed0a70aec80ec6aac40ca86470e284462281809441110c20a404843022a007e009) a2aZ)
 (a2aU 0x3a0a1c33b832a022c319449ab3acc0a993108854c3b2a188171b12134f0ca68205c14445cbc3218a906ce909730eca624818ca415cc33a18a906c8889730cea62481c0a21454bb28190a71e603350ce8a4603891284d433a09a81602489370cea2460981120d44bb21a8096c6311530ec8462a1c00c154c3b29180a694303350ce86a241a58a454c33a118a8558285530cea460296a0a0d4b43a298095221a152d0e86a0252506454bc3219280d5618952f0ca642811d0614d3c32990825461838034052090c0c10a2054007e2a8) a2aZ)))
 (a2aU 0xe0ca810e52cb2ca68ea10c8648724ed2b046642221152ec8a462054482454bb229098151205152ec8a420654480d43cb2a118815110950f2ca8426054441543cb2a1081951103530eca864205330254c3b2a189014cc05530eca8620453300d4b43a2990810a90952d0e8a624042a4154b43a2988110a90370ed28a462043a225c3b4a2909810e88570ed28a420643a20cd433aa190810a609350cea86240429814d433aa188110a60316cf2a846204392245b3caa109810e48516cf2a8420643920c3d4b2a11881023090f52ca84260408c143d4b2a10819023030f4d2a846203b8a243d34aa10980ee2850f4d2a842063b8a0bc354a291880ee188f0d528a42603b8613c354a290818ee183821441090a4052007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xace08ca0ca8a8f04ccf0650ae6468262241809421105082a409206104c007e009) a2aZ)
 (a2aU 0xed06106acce90a4906ea10a4cca86824426212f50c82a64150c844bd432092985412094d12ea2468190c415d3b4228918542c2174ed08426a1503015c33ca90a18642889374eca8462191988455b3a92098646611530eca2460991180c5bb5282190e4049112cf684026b3c920cbdd32a0118e403214d36e80462b3c8c0c33d5a8811a63a1838034410a0a4091050828407e1c8) (a2aN a2aZ
 (a2aU 0xc8e0ca40b0ec6e6930c70a90ce862a482421821409241082c40a109041a007e009) a2aZ))
 (a2aU 0xabb1b43ab832a424b29a924b3d4b9c121910884d3c32291883fd12134f0ca6482100c4254c3b2a09903e9103530ec8a4620c7c2854c3b21928839b089530eca82640b9c20dd3c32128983fc91174f0ca4628100a415cc3b28a1183e8903730ec84a260c7a245cc3b2118a839a885730eca28460b9a20c5d3b2a190840c603570ce8a6240e19284dc33a1a908386491370cea8642097120c55bb211a883f6309356ec8642a0fd8c1455bb2990823f2303134eca24860c28a25cd3b2909a030a285370eca42860c18a0cd43b2a091833c1a1750eca28640cf0645cc3b291a0822e189530eca642808b8614dc3b290a1822a183841405210c08a2054007e367) (a2aN (a2aN a2aZ
 (a2aU 0xea0ca08eaccf0a48a906f24d068462624218214052110c0c08a0294052007e009) a2aZ)
 (a2aU 0x10ae8ce0c8a8cb0e0f0ca4ca87250684622642112f4c8a0625c2440d4bc322899070708372f4ca86025a5a40dcbc32a189068e883370ec8a0265ba180cdc3b229018cee483530eca86421230c0c54b3aa180944a283805411240c08a205401a007e108) a2aZ))
 (a2aU 0x48ecd2e86b0e06ca892e26d0a8326b0e2a642414f12ca82640df60153c4b2a098137d80352ed0a82460dec2154bb42a0901b7b0832f50c8a6420c0a814bd43229900b02a032f14c8a6420c12414bc53229900b04902f530c8a6240cf1813d4c322988133c602f314c8a6240de1413cc53229881378502f6d128a24607a1213db44a289019e8482ed512a846209f0a13b544aa1180a7c282d0f72a84260bb061343dcaa1081aec183411221108c208c034007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x1002ac0e8caac2e0eca8ca870c68684246421841421204a088a061054018207e009) a2aZ)
 (a2aU 0xcae0ca8c8a4f00d0a86ae7033042e2486642152f0ca80463b1500dbcc32a0190cc4a034cf128a0625a6a20cd3c32a0811e10503350cea8402787120c3cd32a0901e72303512eca84207528a0cc3d32a0901c94183811221109084c2094064007e108) (a2aN a2aZ
 (a2aU 0x6ec0ca912ac0d06e4a8ec72e49084a262421803405221110c20a089404c007e009) a2aZ))
 (a2aU 0xa90cee0ca8c1086a8f2a510ce6a50c426264212ed50a8206552c40d3b44aa109854908374f0ca8462151b00dc353a29900c62903356cea802651b980dcbb42a0118c324834d36ea80247510c0cbd34229180cfa283821411208a048c05401a007e108) (a2aN (a2aN a2aZ
 (a2aU 0xaee08ca0ca8c90ae26a4f0eb04468c62421809411105082a408a062054007e009) a2aZ)
 (a2aU 0xeaca30cee0ca80d2e84906cb4b270484626421530eca86421c642854c3b210289f38a09530eca20685cea815cbc32882196a8889530eca402878922154c3b29009a70c88334f0c84a063ce1444d3c328981273a503370eca28047aa1244d3c3290821f0c48534f0ca4206989120cd43b2a1081f32321350eca68205ca0c454bc3298a10728309530eca802657f8a844d3b29a009666291134eca60843758a244d3b29882169628534f0ca820477f8684c3d329a0095d619130f4ca60843998624c3d3298092696183811409203104c2094064007e2c8) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRLRR : E19B.Tree :=
  a2aN a2aTRLRRL (a2aU 0x104ceae0ca86f2a902c0d2a8706d04a8e5302628421530eca826404b60154c3b2a098112d803512eca864204ac81544bb2a190092b20372d0ea648204a242543cb29a1080d090550f2ca6840234240dc33ca1a90812889150cf2846a2049a22543b4a909a00ce88550ed2a4260833a20c5cbb2921880fe611172eca284602698145cbb28a10189a60336d0ea84620461484534ba909a010c50514d2ea4260843140c533caa19080f04a114cf284a6203d9244d33c29a1080e448534cf0a6840239120d44bb29920811a3092f50ca64280308c14bd432990820c23032f4d086a420468a44bd342192881022892f4d0a642802b8a14bd342990820ae28352cf08a46203e06854b43a9920809818952cf0a824602506154b3c2a09018941834091110c0c40a2007e406) a2aTRLRRR

set_option maxRecDepth 100000 in
private def a2aTRLR : E19B.Tree :=
  a2aN a2aTRLRL (a2aU 0x120ae3480926b0cca4930e3006a84f2ce64e86d0462214d30ea8642016c84534c3aa118805b2094d30ea8426016c81534c3aa108185b2034d12ea86420144445344baa11880511094d12ea84260144415344baa10818511034d0f2a86420144245343caa11880510894d0f2a84260144215343caa108185108372d0ea8642016b045cb43aa118805ac0972d0ea8426016b015cb43aa108185ac0370d2ea86420142445c34baa118805090970d2ea84260142415c34baa108185090370cf2a86420142245c33caa118805088970cf2a84260142215c33caa1081850883530eca864201218454c3b2a1188048609530eca842601218154c3b2a108184860370f2ca864200d1445c3cb2a118803450970f2ca842600d1415c3cb2a108183450370ed2a864200d1245c3b4aa118803448970ed2a842600d1215c3b4aa10818344834f12ca864200d0c453c4b2a11880343094f12ca842600d0c153c4b2a10818343034f0d2a864200d0a453c34aa11880342894f0d2a842600d0a153c34aa1081834283821440a401a007e585) a2aTRLRR

set_option maxRecDepth 100000 in
private def a2aTRL : E19B.Tree :=
  a2aN a2aTRLL (a2aU 0x3ac3213ca29c30244992a8492418c393249c3b0989053b4c2a190803f8094ed30a862400fe0153b4c2a188103f8034f2d0a684200f48253cb429a09003d2054f2d0a682040f480d343ca9a10803b0914f0d2a684200e42253c34a9a0900390854f0d2a682040e420dcbc32a190803cc0972f0ca862400f3015cbc32a188103cc0370d2ea864200ea485c3cb2a190803890970f2ca862400e2415c3cb2a1881038903530eca864200d98254c3b2a1890036605530eca862040d980dcbd329a10803051116d4ea648200994245b53a990a002650516d4ea6420809940dc3b521a90803449116cf2a648200c92245b3ca990a003248516cf2a642080c920cbc532299080343214d72ea468200c8c2535cba918a00323054d72ea462080c8c0c3cb52a19080302a12d6f4a46820098a24b5bd2918a00262852d6f4a46208098a0c3b54a2990802e1a16cf3486a4200b86453b4c2a190802c1894ed30a862400b06153b4c2a188102c183421140a108c007e525) a2aTRLR

set_option maxRecDepth 100000 in
private def a2aTRRLLL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca08aec0eca6eb08c2d0a4952630428464621530eca86205ad420d43cb229081f3090372f0ca842077ca20c54bb22918872a603370ec8a204728120bc4d32a1081f22303152eca86025780a0c4bd32a1081c80183805441209120c20a4051007e108) a2aZ)
 (a2aU 0xe0c8a08cea0ca8d0e8a2b0e87226ec2646442136f0ca4062961d00cd3c32881a157b105714eca268415b2825cc33a8a118462891730cea268414ea225cc33a8992050288536ed08a6025611284dbb421a80958249136ed0a6402960120d4c5b228109d4c321752ec8a24070c8a8455b3a89a104e4289512cea46029388a0c5bcb229018cf61a170d2ea48207458644d35ba88121d0a1858212110c0c4090260450807e208) (a2aN a2aZ
 (a2aU 0x102cce804eace0c8a6b0c69290e2a846642218034091210c0c20a1094060407e009) a2aZ))
 (a2aU 0x42a3ba41b2b832a181c32a2b421394c3118908854bc321a89039181152f0ca68024e3e00cd43b229908391421350eca86204e3d00dc3d321928833e9092f16ca6802480240d3cc32128982f68914f0d2a42860a922253cb421892834a88552cf0a26480a3a20c5d3b2118a833e604f370ca8620480180bd44b2291882f64a0f4d30826a40d29223d344a891a02a448534ed0a62840a3920c3dd32a190838c3030d52ea48260df8a44353ca990a0216284ed730a640287b0a0b44d3aa118837e1a0d0f52a468208586233cdc2918821ec1832091050c0c40a2051007e2e7) (a2aN (a2aN a2aZ
 (a2aU 0xe860ec8e0ca890aecb08c706cea642244218034211050c0c0889064032007e009) a2aZ)
 (a2aU 0xe0ca60ce820ca90462ec926ce6f30a4826a421350eca86241b3d00cd343a28118e9d08374f2ca86241a5a40dd343aa18904b2883370eca84621b2980c3d5b2a1081c8e303316ce8a4027920a0dd3c32a09904e4183809241110c04a205404a007e108) (a2aN a2aZ
 (a2aU 0xe6c8f0e0ca80b0c4690ea52702ea68c442218034092211050c0c20a4051007e009) a2aZ)))
 (a2aU 0x1024ee0c8606e2ad0a850ec2d5250944c6b2a86421512eca8462064442544bb2a1098191105512eca8420664440d44b3aa1188191089512cea8426064421544b3aa1081991083730eca84620642425cc3b2a1098190905730eca8420664240dcc33aa1188190889730cea84260642215cc33aa1081990883370eca84620689824dc3b2a10981a2605370eca8420668980d4c3b2a118818c509530eca842606314154c3b2a108198c503530cea846206312254c33aa109818c485530cea8420663120dc4bb2a118818c309712eca84260630c15c4bb2a108198c303712cea84620630a25c4b3aa109818c285712cea84206630a0d4c3b2a1188166189530eca842605986154c3b2a1081966183811421240c40a2007e3c6) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcaa0e4cc0e8ac8f068b04f06ea8264624218054031410a0c2088864031007e009) a2aZ)
 (a2aU 0xcb0e8e8d0a072ac2a1024ef0c50e8c246648212f4d0a824611dc80d343ca2891846708374f0ca842611db00dc34ba2909846690352f6c8a24616f140dcbb52289906524830f34c8a6241948c0c3cb5a290985bc283821411140a088c062018407e108) (a2aN a2aZ
 (a2aU 0x10c60aec6e90cac8e20ca872702e82a4426418034212050c0c0891064032007e009) a2aZ))
 (a2aU 0xeb04c0ca90c4f28a08eac4e6b0302c7526282641512ec8a642105e01544bb229900c178034f30c8a6420c942153cc3229900b2508372f0ca84620c92215cbc32a1180b24883512ec8a6420fa981544bb229900bea60372f0c8a2640fb9415cbc32289813ee50356f0ca86240aa12155bc32a18812a84834f30ca86240fb8c153cc32a18813ee3032f70c8a2640aa0a14bdc32289812a82834f12c8a6420d386153c4b229900b4e183441209120c10a2094007e247) (a2aN (a2aN a2aZ
 (a2aU 0xeb0ca808ceaae50c60f04cc8a6682442621421241105082c40a2091048807e009) a2aZ)
 (a2aU 0x10ac0ca8ecb0e8e08ca632490af126424686421314eca86421c3c80dcc3b228811ece903730cea82047c3220cdc3b228901f0c503370cea82407b3920c4d3b2a1009eae303314ce8a4207ab8a0d4c3b2a1081cea1838094051210c0c10a2064007e108) a2aZ)))
 (a2aU 0xf28ad0e0ca86a8d24e0c85270b064c9270e4462221152eca8426051c81454bb2a108194720352f0c8a462054448543cb2a091814f10550f2ca8240653c40dcb3c21a90814cc1136ed0a24860513014dbb4289201944c0370f2ca6842042a4454b43a11a880ea90952d0ea248602d24154b43a892018b490372cf0a6482039a225c3b4a990a00b288570ed2a642082ca20cd433a1298814a611152cea2846042181454b3a8a10190860336cf0a846205212845b3ca9218810c48516cf2a4860243120bc4d321a908106310f134ca64820388c243d4b2a10980ae3050f52ca842062b8c0c3d34a192880e02890f4d2a642802b0a143d34a990820ac282f2d508a4620500683c354a192880ec188f0d52a64280378613c354a990820de183841409090a2054007e406) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xd0870ec20eac8a104e2e90cca84a246486218034411050a0c20a4060819007e009) a2aZ)
 (a2aU 0xe04ca04ea20ca88e70a4b02ecc72908266c421370ec8a624181500cd343a28118d8308374f2c8a624178a40dd343a29810d4a883370eca8642180180c3dcb2a1881550303350ec8a64217d8a0cc3d32a1900c40183841211120c04a085404a007e108) (a2aN a2aZ
 (a2aU 0xaec6104aeea8c8aec10ce4ca86824624621821441084a4090862051028207e009) a2aZ))
 (a2aU 0x49bb292bc4b832a0241329bcaa431cb14210988854c3b2891a03d7205530eca02864e6480cd3c3290a183d710934f0ca20684e6440dd343a1289836691174d0ea46082b9a40dcb3c28a11836489172cf0a26480e82215cb3c2820992e2883570ce8a4620d998855c33a99200ae660336ed0a82640d91284dbb4298a103a048936ed0a80624b8920d5c3b2289902b232174f0c82a460ac8c454c3b2a19082ae30356ed0a84620a58a85cbb429218834829152ed0a42680e48a15cbb42a098128828336cf0a84260d20685d33c29209829619134cf0a24860e48624db3c28a0192881838214110c0c40a0850407e327) (a2aN (a2aN a2aZ
 (a2aU 0xeac8d0a4c0e8a0ca8a4f070e686242684214111210c0c08a2094060428207e009) a2aZ)
 (a2aU 0xb08ecc02ae6eb30908cea0e6c2ca86624844212ed508a460345440cb3c52a1900d15083750eca8460345300dc533a29900d14a03174ec8a642197980c5b3d22990864e4832f56ca86421938c0cbb5d2a190865e1838054212409408a051028807e108) a2aZ))
 (a2aU 0xa0e2c106c8eecb068810ca650ecab26e2468422152f0c8a6240c660154bc3229881319803350eca86420c5d014d43b2a1900b174036f14c8a2460762415bc532289019d89034f2d0a82460a8a2153cb42a0901aa2883174ec8a6240c118145d3b229881304602d72f0a86420af92135cbc2a1900abe4830f74c8a6240ae0c143dd32298812b83032d4f08a4260718a14b53c2290819c6282ed370a842609f0613b4dc2a1081a7c1832091210c0c20a4051007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x12c60cab032e60ce9050ce2ae86c842a64281803405241120c20a1088854007e009) a2aZ)
 (a2aU 0x32bb41aac3ca3181243b2b499ca2c2099108854b3c229810db70a14d30e86a04364c2453c4b291a00ea0909730ce826a05a7a225cc33a09902e9a883512eca4608322181544bb2918825d060312f4c86a025a594454bc32918a069050552ed086a241a39244d33c291820e4a48552ed0a4602955920c3cd3229900dd63214f30ca648037f0c253cc32990a05e43052d4f08a62056f8a8534bc219280d042894d2f0a640834c0a153cb4219082c74283805409241102c20a101c007e268) (a2aN a2aZ
 (a2aU 0xae0c8b0ae4c0e8a26c8a711224828c466421803405209121090c20a4054007e009) a2aZ))
 (a2aU 0x100c64e08ca0ca866ce902a90ec304e2a84642152d0ea864212bd00d43cb2a1908483103730ce8a46212bb00dc4bb229188482a0316ed4a864032b120c3dd32a190841e3030f2d4a82461158a0dbb4d2290984561838052410a09208c061050807e108) (a2aN (a2aN a2aZ
 (a2aU 0xca4eaec6e064c06ec4ca93048e826284a21421209140c40a1092060418207e009) a2aZ)
 (a2aU 0x6ce0cb08b2ec608e42cd12ea5270e282a446214f12ca86025c8440dbc34a28189720883512eca86421c5980dcbc3229180e0250352ed0a8640380920d44bb2a098158a303712ce8a6205628a0d44bb2a1900ef01838054092210c0c10a4092007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRRLLR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10ca20ce4aec6aa8ce10e24ca68846622841821405110a028886205402c007e009) a2aZ)
 (a2aU 0x104ca0eca8c90ea2a0250f0e6cca86268644214cf308a642155440cbb45229900da308372cf08a064370b00dc3b4a28190d1c883134eca8602566180d4b5ba29180c245034d36ea82407460c0d3cb4229810dc0283805441220a109404a018807e108) (a2aN a2aZ
 (a2aU 0xce308c0b0cee0ca8650ca3270e8a64846221803405211120c089408a064007e009) a2aZ))
 (a2aU 0x1302ae0ca8a10c8668b0ce52e30ccae706484221314ce8a4620eec814c533a29180bbb203512ce8a4620c4c21544b3a29180b13083750ec8a6420eeb015d43b229900bbac03730ec8a6420c4a415cc3b229900b12903370ec8a4260969414dc3b229081a5a503570ce8a2640d592155c33a28981356483316ec8a6240d58c14c5bb229881356303516ce8a2460968a1545b3a28901a5a283530eca86420a106154c3b2a1900a84183821411140a088c062007e247) (a2aN (a2aN a2aZ
 (a2aU 0xce30a0ae50c8aea50c0ca8626d0684628241421203110a409088a06044c007e009) a2aZ)
 (a2aU 0xeca0ca900ae48cace7228f0c5230e628646421530eca86043b8600d44bb2a1900edc883512ec8a602579980d4bc32a18815ec503530ec8a620527120d3cc322980949a3034f30c8a6205630a0d3c4b2a1881582183409241121084c40a2091007e108) (a2aN a2aZ
 (a2aU 0x2aec8f06ecae49060c8a6f52b0868c44a221821441203108c04a4091062007e009) a2aZ)))
 (a2aU 0x23b2b832a40232933a8a42c8a39c91c3189109854c3b2990a027110550f2ca642809bc40d4c33a990a026d083730cea6824099b045cc33a9a010a60c03712cea8624099a885c4b3aa1810a60a03350ec86a4209394455bc3218a90232509350eca64280909414dbc329908223050334ed082a460871244dbb4218a9020248952ed0a4820680120cc53b22990824e3214f70c826a408c8c24c53b2918a02423052f70ca462088c0c0cbd3422891821c2a12f6d0826a40808a253cb42a1081a002834f2d08a62407a86854bb421a8901ea191530cea648206a86253b4c2a18091a818380942121094088464007e327) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcf08ca0ca6e8f0a6c0f04aca488426426214052411030a0c20a1094048807e009) a2aZ)
 (a2aU 0xf0a308ea40f0a8ca102cf06c8ca8668426421530cea864219f600d43cb228190c9d10370ed28a60435ba20c4d33a2899044860334d6ea802656e140d43b5a289184f44832d16e8a4261490c0d3cb42a18815f6283441221090c20a0894018407e108) (a2aN a2aZ
 (a2aU 0x10c86ecc0eb084e10a468b0c6ca8a62428421803441205110c08a208c01a007e009) a2aZ))
 (a2aU 0x10ac60c90e8ea30c40f02b0ceaca68248646212ed50a20487084414bb45288211c21089730eca4820708b045cc3b211882c20c03712eca8420708a885c4bb219082c20a0352d6e82a047079444c3d328982141c50552cf682a407079244c3b5289a0141c4894d36e8a2047078c84bc5329882141c3054d2f68a2407078a84bc35298a0141c28984142121090888464018207e1c8) (a2aN (a2aN a2aZ
 (a2aU 0x10ace0c4a6f0ca0ca86b08ed06c46842284218054031410a0c088c062031007e009) a2aZ)
 (a2aU 0x8c0ec86d0a48e0906eaa68ec7304ca6244221530cea86421c2c2854bc3290209f02c0952f0ca40629be300d3c4b210298ec28894f12c8406a3a6a2153c4b21009aea4883512ec8a02477f988454bb29a010de2611152eca6204975180c53cb29a010eea51114f2ca62841c21424bc5329a09055e3112f14ca62481ba0c153cb42299085fa2a14f2d0a68043520a453cb42990a04942854d2f0a64209478a0d3b4c29a09063e1914cf30a64803c186253b4c299020d22185811405209102a409204c007e288) a2aZ)))
 (a2aU 0xe0ca80b064c0ce4a30e8b0c673048ad52304642821530eca864206460254c3b2a1890191805530eca8620464600d4c33aa11880d7089530cea8426035c2154c33aa10818d708350f2c8a642063a42543cb22989018e90550f2c8a620463a40d4c3b229908126889530ec8a624049a2154c3b229881126883156eca8642063182455bb2a189018c605156eca8620463180c53cb22918817250914f2c8a42605c941453cb229081972503370ce8a46203a9224dc33a290980ea485370ce8a42063a920c3d4b2a11881723090f52ca842605c8c143d4b2a1081972303316cea846203a8a24c5b3aa10980ea285316cea842063a8a0d4c3b2a11880c8189530eca842603206154c3b2a10818c8183441221110c20a4007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xea270eca0ec8aa708c08f02ca6886c424421841403121084c20a0854029007e009) a2aZ)
 (a2aU 0xe06ca0c8e20ca86ea90c4e2d130a864286a421350ec8a64218cd00cd3b4228190e2f083734eca8462156280dcc3b2a190853a88336f0ca842618a140d3c5b2a1009d4e303570ec8a4621098a0d43cb2a1810db8183805211140c409206084a007e108) (a2aN a2aZ
 (a2aU 0x10c40c6aeeb0c8ec860ca872690486a224421821441203084c0894062031007e009) a2aZ))
 (a2aU 0x8c0d28e6a70ce82810a2ead30e46e4c84a62241530eca86024f8c40cd43b28a118370c11350eca26840eb3024d43b28091a30cc03314eca82460dc2884c53b298a103aca09314eca20468c3280d44b3aa189037c8a1530cea68240df22454c33a9900a26c88314f2ca28640be944453cb298a103aa50914f2ca64280be141453cb2988122f4503350cea48260ea124454b3a918a03d4485350cea64028e9120c3d4b2a09902fa3210f52ca26840ea8c243d4b2918a02f83050f52ca26048bd0c0cc533aa10983a82a1134cea64280f50a14c533a9180a3a42830ed52a84260de868433d4a9209837a1910ed52a642809a86143b54a9900a26818380542121108894064007e387) (a2aN (a2aN a2aZ
 (a2aU 0xce8ce690e0ca80c869064f12a64a642422a1803421241104c10a084c032007e009) a2aZ)
 (a2aU 0xa4e8e70ae0ca80b064cd304e706924c6824221530eca86403acc40d4c3b229180df4903530cea82407bca20cd43b228811eb660336ed08a60432a120c54bb229081e5a303152ce8a6205770a0cd3c32a1081c64183805441221088c20a4051007e108) a2aZ))
 (a2aU 0x42bb14339ab832a1a8241313b49a249c3a18908854c33a118a8365405530cea26084d8d00d4bb42918a035d08552ed0a48062b5c20dc4bb29a09035891170f2ca86204d4240dbcb42a18903428a170ed2a682048ea20d5cb3aa1890360621152eca64820d79824d433a9a0812de60372f0c842a608d9425d43b2091a8262505530eca806426f140d3cc328a19033c311714eca248608b0c25bcc32881a122a303714cea86240d50a853db4210a98346289516cea04286a20a0dbc4b290a182141896f30c8642a08586154c3b29900a1b2183809241120c40a0449007e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe04ac0ac8eaf060ca890ce506ec286644221809411120a408a060454028207e009) a2aZ)
 (a2aU 0xce2b04d0aee0c4a0ca8b128e64730286426821350ec8a260526440cc533a29180e67083750eca8640399a40dc533aa1881498883374ec8a6403ae980cdd3b22989057a503156cea826415e8a0c5d3b2a190850c183805441210c08a204a034007e108) (a2aN a2aZ
 (a2aU 0x60ca2af304808c70e6f08d2c4b08ca426421805441221103088c20a4091007e009) a2aZ))
 (a2aU 0x10c4a0eb024eb06cc0a4310ae88ca6826648214cf308a462137440d3b44aa11884dd083730ce8a642137300dc4bb2a19084dca0316f4ca8462136140c5bb52a11884da4830f74c8a4621368c0c3db52291884d82838054412209408a060819007e108) (a2aN (a2aN a2aZ
 (a2aU 0xca04cb00a2eccae870e2b308ce286468421821441203104c089106202c007e009) a2aZ)
 (a2aU 0xca2e90eb04eaceb0c80ca87526e3086464221530eca64209c9600d44bb2a01894cf0a1512ec860a255d42254c3b290982629083730eca0826533a245cc3b2018a9574885712eca240698a220cdbd32990a0722505172ec8a6043a492845cbb292018ef6491370eca46083a192143dd3291a08722309536eca84603bd8a854dbb21a900e92291516eca64803a18a2455bb288211cba189374eca024872e861455bb288192566183441205110c08a4092060207e248) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRRLL : E19B.Tree :=
  a2aN a2aTRRLLL (a2aU 0x328b834abc1438132a2a4b9b0950ca1c42d0b9a190854bc32a190808110952f0ca862402044154bc32a188108110352ed0a864202042254bb42a189008108552ed0a8620420420d44bb21a908084a11712eca4682020a825c4bb2918a0082a05712eca4620820a80dcbc321a90807c911530eca486201aa4254c3b29209806a905530eca482061aa40dcbb421a90807c891530cea486201aa2254c33a9209806a885530cea482061aa20c54bb229908084621172eca648202098245cbb2990a0082605172eca6420820980cdbc322990807c521350eca846201a9424d43b2a109806a505350eca842061a940cdbb422990807c4a1350cea846201a9224d433aa109806a485350cea842061a920d44bb2a190806e321152eca684201b8c44c53b29920806c309314eca642801b0c14c53b29908206c303512cea864201b8a8454b3a9a10806e291314cea648201b0a24c533a990a006c285314cea642081b0a0d4b43aa190805a1a134d0ea684201686454b43a9920805818952d0ea642801606154b43a99082058183821411240c4007e5a5) a2aTRRLLR

set_option maxRecDepth 100000 in
private def a2aTRRLRL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x6ec0cb0e292c60ca48ea906d4930e48a244621512ec8a4603c842853c4b218a816e7089730ec84a063c82245c3cb2098296e6885530eca46821ce1825c4bb2990a0738605530eca20649c9180dc3cb21298873a51170f2ca24609ca940dcbc320a99070249172f0c824a61a81225cc3b2091a86f848552f0ca420699b920d3c4b22909873a3214f12ca42069ca8c0d3cc32289187022a1512ec842a61be0a253cc32109a86a02856f30ca246099b8a0d3c4b2a19086c81a170f2ca68241b2064543cb28819267e183803441211104c20a4090807e2c8) a2aZ)
 (a2aU 0x10ca40e8caa70c8ee0d06904acca866282442134ed0a8246167500cc33d228118d9b0836cf308a62415a240dbb45229018c72883714ce8a420766180c4b53a2989043a5032f74ca86403170c0db4bd2a0990596283821211140c08a404a018407e108) (a2aN a2aZ
 (a2aU 0xcaecac0ea2a930e6c430f3064a864242681803405241090c08a2094052007e009) a2aZ))
 (a2aU 0xc08e2e9126b00a6e8cc7282f08a52ec504a624214f12ca82640ea60153c4b2a09813a9803530cea824609ac2154c33aa0901a6b0836f12c8a2640bfa415bc4b2289812fe9034ed12a86240bca2153b44aa18812f2883172ec8a46208618145cbb229180a1860314f2c8a2460e9941453cb228901ba6502f6d128a2460ce1213db44a28901b384830f72c8a2640bf0c143dcb2289812fc302cf530a84620a00a133d4c2a1180a80283411221108c20a401c007e247) (a2aN (a2aN a2aZ
 (a2aU 0x10c2e08ace70ca0ca8690722f0ca68a4244218054031410a0c2090864029007e009) a2aZ)
 (a2aU 0x30bc1bb283a9a4381b2a24312c9340a11a908854bc329a0816d74114f30ca46029b3280dbb4c2188296c28856cf3082604bb0220c53cb219280cce50914f2c8640a3801414d433a1a89062249134ed0a64821609224d3b42990a04cc48534ed0a642095b920cbc532298096c63214f12ca64803a48c2544bb2299084ca2a1512ec86a421480a44c533a19288462289314ce84602b2b8a0cc353a2988168e1a130f4ca64821698624c3d3299020d521858092051030c0c2091064007e268) (a2aN a2aZ
 (a2aU 0xcce708e0ca80b08c66af053084ca648242218034052091210c0c40a2051007e009) a2aZ)))
 (a2aU 0x100c8ae0ca8606f2b08850acad08f306c42644221530eca684208f60453c4b29a010a3b80352cf0a6824087c245433caa189020b0832f70ca268408e2824c5bb289920236a05314eca048628d280d43cb210a9823290930f4ca048628c240bcdc32a109822e621172eca426808b1813dcc328118a22a602f714ca826408a1483dc4b28091a226502d712e84a260799243544ba190a81e4485370cea420686b120b45cba09a901f6288d370e8264a0850a1345cba820919f2282d314e846a208906233c5ca89182222183409241104c408a031007e2c7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xc8a108ce0ca890c6eca9050e64426a62421809405121082c4089062034007e009) a2aZ)
 (a2aU 0xa0ec40cea6e0ca8a6c908d06e7304e8624224130f4ca2408777c4154bc320109ad6d10334f0c82a0474142454b43a89021c67085714eca4280777a825cc3b21018ad6ca03750ec8a2407412285cc33a90a01c66889172eca684219c98455bcb2a1890672521714ec82a4617d8a45d43b289a01670289750eca26085920a14c3d32289905f61a134f0ca62805920624d3c3298821670185841409220c0491048234007e208) (a2aN a2aZ
 (a2aU 0x1042ed02a02a6e6d0a0ca872e9046c8a844218214052030c0c10a0854032007e009) a2aZ))
 (a2aU 0xceae0ca8f26a2d0090b264b04c8730e2c6824421530eca8624106c8154c3b2a188141b20352f0c8a4260f2a4154bc3229081bca90352ed08a4260cca2154bb4229081b32883530cea84260e198154c33aa1081b8660334f0c8a2460f71414d3c3228901bdc50334ed08a2460f59214d3b4228901bd64834f30ca82460e58c153cc32a0901b963034f2d0a82460c60a153cb42a0901b1828352cf08a4260d086154b3c229081b421838094111210c0c20a4007e247) (a2aN (a2aN a2aZ
 (a2aU 0xf0a6ec2e10c6a0e50c6ca48d08628a644821809405221141082c20a4019007e009) a2aZ)
 (a2aU 0x10ac8acf0e0ca860d26ea70ca53084e64824221350ec8a6421c5500dc4bb2a1900f0ca036ed128a6403a7a20cd3c3229009d7a50334ed08a40275f120cbc53229809694303512ce8a4207448a0d43cb229081e421838052091410a0c2091064007e108) a2aZ)))
 (a2aU 0xe08ca12c28aeb0ec8660ad048930e2c6eb24642421512eca6248059481544bb29890216520314f2ca2648059441453cb289902165103530eca6482058b025d43b2a190815cc05750eca8640257300d4c33a291880f4a21712eca4682047a8254c33aa09180c6a05530cea8240631a80dcbb42a19081548a170cf2a26480482215c33ca8990212088334d0e84a6203d14445bcb29920811e50934d0ea28460319414d343a8a1018c650336cf0a684205512445bb4a9892012048516ed2a6240848120bc54b2a11880bc3210f34ca486202f0c443d4b2992081163090f52ca642802e8c143d4b2990820ba302f14d2a84620450a83c534a92188140290f14d2a42680440a13c534a909821102830ed52a846205006843b54a921881141910ed52a246804406143b54a8918211018381142108894064007e446) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe0ca80b080eca2ae42690ed0a846424628c1441111088c04a029206202c007e009) a2aZ)
 (a2aU 0xe0ca810aec0c8a8b0ec6c4b0ef26846424226136f0ca8246187d00cd3c3229890619103730ec8a064373a80dd43b228918500883370cea8460387120dcd43229009dc8303136ce8a04270b8a0c4b5ba28901cf6183821241088c1094062050407e108) (a2aN a2aZ
 (a2aU 0xac6eeac610a6ceca20ca87082c284842461441221110c02a049084a02c007e009) a2aZ))
 (a2aU 0xc0ae2c08ae0a8f06ae704c72f084328d06844221530ec8a2640f750154c3b2289813dd40352f0ca82640c5c4154bc32a098131710370f2ca84260df2415c3cb2a1081b7c90370ed2a84260f52215c3b4aa1081bd4883516eca84260ed981545bb2a1081bb660352ed08a62407612154bb42298811d8483714ec8a2460e48c15c53b228901b923034f6d08a4620cf0a153db4229180b3c283530cea826407186154c33aa09811c61838112210c0c20a0854007e247) (a2aN (a2aN a2aZ
 (a2aU 0xe2c106ac8f0acd086a070e2c6a886a4244218054031410a0c209106082c007e009) a2aZ)
 (a2aU 0x10cea8a2f0c0ec4a90c6e0ca8730ea46248462134f0c8a604375440cd3c32298905c3083750eca8426156a80dcc33a29810d9c883570eca84621bd980d5bc32a118868a503136ec8a4027118a0cc3db229881454183809405240c409204a031007e108) a2aZ))
 (a2aU 0xe0c860ca8082e6d0eb084cd0b2647290ea244621512ec8a6420cce01544bb229900b338034f30c8a6420cb44153cc3229900b2d10372ed0a84620cb2215cbb42a1180b2c883174eca86420b918145d3b2a1900ae4603750eca86420761415d43b2a19009d850334ed08a2640b51214d3b42289812d44836f50ca86240b50c15bd432a18812d4303314ce8a4620760a14c533a291809d8283512ec8a6420b4861544bb229900ad21834412090a0c10a2094007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcd08e2c0f0a68a050e30e84ca86a28644621803441221109084c20a4019007e009) a2aZ)
 (a2aU 0xe08c40ec900ca8a8c50e70e8d30c4aa626242136f0ca86241ac500cd343a2891866b08374f2ca8624199a40dd343aa1810c78883370ec8a6421ab980c3cdb2a188148e303314ce8a6025900a0d435ba28109ce0183821241110c04a085404a007e108) (a2aN a2aZ
 (a2aU 0x10a682e40f0ca8e070c30c6aca86c2846a421803441221110c20a4088818407e009) a2aZ))
 (a2aU 0x80eacb12cee4d12a608d030ecaa6e8426864214cf308a064325440d3b44a28190ccb0836d2f0a8604325280dbc34aa1810cca883572ce8a24071b980c5b4baa1081c6e50330ed6a8642132120d3cc32a1900c1e303805411240c089202a01c007e108) (a2aN (a2aN a2aZ
 (a2aU 0x2ece0ac4c870e0ca8ea691304ac8a6426421809403205120c208c064031007e009) a2aZ)
 (a2aU 0x8c86d0eb0d28e604ed0a6ec8f3084a264422150ed2a84603c2c20dc4bb2a1810ea0a0350f2c8a6025a7a20c4d3b2a0091c9860312f4ca82407ba140d4bb42a0901c964830f34ca80247570c0d33cc2a0109d10183809411221104c409202c007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRRLRR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca10a8cc106a4aed08e8b0e86c286446221805441121082c08a106201c007e009) a2aZ)
 (a2aU 0x38329813b2832a1c22b3b2c3a4a9ba209189084d3c3289a105f140934ed0a208656bc224d3b4208129d8d085712ec84a20777a845c4bb211882de4a03750cea84027402285d433a92009d9a89136f0ca864217b1485bd4b2189285c83050f52ca64209530c0dd43b28a1814d8291370cea24807378a25d43b2811a0c4028530f4ca84621700684534ba180a95bc185841221110c0490864048207e1e8) (a2aN a2aZ
 (a2aU 0x8c86b0612e480f04cab082e6d08ea6c442218054112091210829408a064007e009) a2aZ))
 (a2aU 0x38329832a00ab2439a42bb3c4932cb41910a190854c3b2a19083c980350ed2a42860efc2253c34a891a03bf085530cea24680cac20dc3cb2a19083be9216f12ca68240efa445cc3b29a09032a903530eca86420ed180cdc3b20a91821c51134f0c8462a0e014155c3b29188220050374ed082a460e012455c33a118a821c485370cea2046880120cc5bb22899021c3212f50c864a20e00c2545bb29900a2003036f4d08a2640e00a8545b3a1928821c289316cea02648800a0dc4bb2291882bc1a1730ec84a260af064544b3a18a902bc189530ce8264a0af06153b4c2a190828c183421211140c08a048c007e327) (a2aN (a2aN a2aZ
 (a2aU 0x108a40eac880e42e8c306caca682c664a421811441208c029046202c01a007e009) a2aZ)
 (a2aU 0xc10c86ec10a62ac9304712e2928e4aa8642421530eca80427b9240d4c33aa1009ee4883530eca8420735980d4c3b2a0901eb2503530cea84207ac920d44bb228901eb2303512ce8a4207ac8a0d4c3b2a1081cd4183805441221111088c20a4007e108) (a2aN a2aZ
 (a2aU 0xe4ae0ca8028aece6a8b0cb147246c8242641803421241104c08a1054032007e009) a2aZ)))
 (a2aU 0x232bb832a284231c3a49b339a494c19299090884c533a918a02e9205314cea48260b8c80d44b3a920982d9091512cea28460b1c20dd43b2992082e8c09750eca84620b8b00dcc3b2a11882d8921730eca82640b1a40d5c3b29a090232511370eca64280809414dbc32909821ba503350cea68420aa12455c33a89a102c2489750cea28064a4120dc53b2a18902a8321316eca62480b08c14c53b2a0981290303316cea864208c8a8545b3a91a082022894f6d0a240686e8a0db3c4a290982801a14ed3084a620a006454c3b2a1908272183841421108a1088464007e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe21084ca6ece90ca60ca490ce2a864264218034051410a0a2088864051007e009) a2aZ)
 (a2aU 0xc08eae0ca8090ca6a906e4eb0cc8f0246462212d4f08a0625a3c80cb43d22818949708374d0ea86025a3b00dc353aa1809496903350cea86043a3180c5b53aa18094b05032d6f48a06252c0a0d3b4c2a1900e36183805411140a088a04c032007e108) (a2aN a2aZ
 (a2aU 0xd0aec80f06a8304ec0eac4c873028a644621803441205121088c20a4051007e009) a2aZ))
 (a2aU 0x203b2bab421344aba043b2ac21ba1b118898904b53c2891a047b2054f0d2a206851e4215bb4c2a11884769216ed30a648211d2425bb44a29900c728a16ed1286a4031c22445cb3a1a90844a611172ce82046b17180d434ba89a0146e50970d4e82604b1b140dcb3c292018c6a49130ed480642b1a120d3dc322899043a3210d72ea426810c0c15bd4321009ac40303803421110c04a402881c007e1e8) (a2aN (a2aN a2aZ
 (a2aU 0xce28cee0ca804ad06f0a6d290a2a68442621803409241120c04a108a054007e009) a2aZ)
 (a2aU 0xc2708eac048ece06cab30c268730ea8464221530eca62409c7600d4c33a08299601089512ce8026a58042154c33a8091a621083730ec8a6205802485c4bb21a809600911730eca4602988240d5cbb28a1185aa511572eca26481c214145cb3a92098708491172cea462816a92154dbb2a09905aa321536eca62841c20c244db3aa11887082a1136cea648216a8a2545bb2a1810c6e1a1570eca684031b8644c5b3a81218c6e189370cea406831b86154c3b29890251a183421211140c08a048c060207e288) a2aZ)))
 (a2aU 0x10ae6c86a92f010c8aee0ca86930c6526e4c424221530ec8a462052e0254c3b22909814b805530ec8a420652e00cc53b229188149209314ec8a4260524814c53b2290819492034f2d08a642041c2253cb42298901070854f2d08a620441c20dd433aa1188148c09750cea84260523015d433aa1081948c0372f0ca8642041a425cbc32a189010690572f0ca8620441a40d5cbb2299080fa509572ec8a62403e94155cbb2298810fa503570d28a46205012255c34a29098140485570d28a420650120bc5cb2a1188140308f172ca84260500c13c5cb2a1081940303136cea864203e8a244db3aa18900fa285136cea862043e8a0b4d5c229188100188d35708a42604006134d5c229081900183441120a208c061007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xcaed0a6c06ea6b08caf2504f084826284218034211050c0c089106402a007e009) a2aZ)
 (a2aU 0xc8aee06ca810c2aeb06ca2d0686f0264844212cf50a246818fc414bb45290a1863f089750cea682418fb045c53b2a190863ea21174eca648034f982455b3a91820d3e605712eca0246911980c53b5a8a01963c49136cf4a608258f12254bb428990263a4830f56ca826058f0c84b5d3a818a163c3054f30ca620498e8c0cbb5d2a0190d3e1a12cf56a084634f86453b44a9180a4461838034212109088845402c007e208) (a2aN a2aZ
 (a2aU 0xcaacf04eb0c808caec69087304864226421821405209082c10a4054032007e009) a2aZ))
 (a2aU 0x90ea4a2e70e0ca8070c4a4d30e74b2e8cc624821530eca46821014424d3c3282190be9103530eca48620eec2454c3b291a0839f089530eca46802b8c20dcc3b22990840a92174f0ca6840300240dcc3b2299083768a1730eca68420f72245cc3b2a1900b62883570eca64281021814dc3b2a0099406603570ec8a42609992855c33a190a825e485370cea8206478120c55bb209a903ee309156ec8462a0fd0c145d3b2918823e4303530ce86a420ed8a44dc3b289a10360289370eca26480c20a14dd33a918822de283750eca86420860684dc3b289a101ca189370eca264807f86155c3b28a1901b6183805441220c08a4051007e347) (a2aN (a2aN a2aZ
 (a2aU 0xaca70d0cae6e50ca0ca87270e88642482214052211030c0c20a4091060807e009) a2aZ)
 (a2aU 0x10c2c68f0e0ca860eb06490c4b2b02ca864422152f0c8a6205c1500dc4bb2a0981602a034cf30a826059f220c53cb2a1081e28503350cea8620529920c3d4b229809684303512ec8a40272b8a0cc3d32a188153c1838052091410a0c4092061007e108) a2aZ))
 (a2aU 0xe0ca80ca328c6b0e070c4aaf2471290e26428421314ce8a4620dc4814c533a29180b71203512ce8a2640be421544b3a289812f9083750ec8a6420ddb015d43b229900b76c03730ec8a6420dca415cc3b229900b7290336f0ca84260911414dbc32a1081a44503530cea84620aa12154c33aa1180aa84832f50ca84260db0c14bd432a1081b6c303512cea84620930a1544b3aa1180a4c283712ce8a6240a68615c4b3a2988129a183809441110a408a062007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe10a80ca8a8e2810a270ecad08e642624c41405203090a409088a062054007e009) a2aZ)
 (a2aU 0x323832a3a2c31812c2334228cb98c09929188544bb2900a1e12a05512eca402696c280d33c4a10298e9e8894ed128402a7b0221453cb29a0094c051114f2ca6082584142453cb29810a5ac50334ed0a68205a61244d3b4298a0162248934ed0a64281a71214bc532291886be3214f12ca682419d8c453c4b2988126bc303512ce8a46037e0a84c533a9a100c78291314cea624812c8a14c3d32290985fa1a150f2ca684031e8644c3d3298a10496189811209105082c2094064007e268) (a2aN a2aZ
 (a2aU 0xc4eec6e0ca8a106c44e70d0b286a62848221803441209120c20a4091048407e009) a2aZ))
 (a2aU 0x10ca2e06caed0a680b228cca86906e8642442152d0e8a24614f500cc353a28118c711036ed508a40634ea40db3c52a1098538883314cea8204712180dc3b52a09904304830d34ea862414d8c0c35bd2a0109d34283821241090c40a0852018407e108) (a2aN (a2aN a2aZ
 (a2aU 0x10c6d0804eacea70c808ca6f2690a84262421803421241090c40a2090450807e009) a2aZ)
 (a2aU 0xe90c60ca8ea50c026ced068b52f0642a464281730ec8a2461ce600d44bb229018e17083712eca8062530220d5c4b2a1810f22503572eca8604395920bcdc32a1900f26303136eca86403990a0c55bb22891847c183409221140c20a0491064007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRRLR : E19B.Tree :=
  a2aN a2aTRRLRL (a2aU 0x8b0ec7008eca2ec86ac10a2e52a709270ec426421350eca8462047d024d43b2a109811f405350eca8420647d00cc53b2a118811d209314eca84260474814c53b2a108191d203134cea8642046c2244d33aa189011b085134cea8620446c20dd433a29188118c09750ce8a4260463015d433a29081918c037530c8a642024a425d4c32298900929057530c8a620424a40dd434a299080e0889750d28a6240382215d434a298810e0883370eca84620459424dc3b2a1098116505370eca8420645940c3dcb2291881143090f72c8a4260450c143dcb2290819143032f6d08a4620288a24bdb42290980a22852f6d08a4206288a0b455caa11880da188d1572a84260368613455caa10818da183821140a406104a007e3c6) a2aTRRLRR

set_option maxRecDepth 100000 in
private def a2aTRRL : E19B.Tree :=
  a2aN a2aTRRLL (a2aU 0x10064ecae0ca86d210a864a4730e2ec863130ca828421530eca864201de0454c3b2a1188077809530eca842601de0154c3b2a10818778034cf308a642019c44533cc2291880671094cf308a426019c41533cc2290818671034ed12a8642019c2453b44aa11880670894ed12a8426019c2153b44aa1081867083730ce8a642019b045cc33a29188066c09730ce8a426019b015cc33a29081866c03712eca8642019a845c4bb2a1188066a09712eca8426019a815c4bb2a1081866a03712cea864200c1845c4b3aa1188030609712cea842600c1815c4b3aa108183060350d2e8a6420129445434ba2918804a50950d2e8a4260129415434ba2908184a50352ed0a864201d12454bb42a118807448952ed0a842601d12154bb42a10818744834f30c8a64201d0c453cc32291880743094f30c8a42601d0c153cc32290818743034d0f2a86420128a45343caa118804a2894d0f2a84260128a15343caa108184a2834cf12a864200c064533c4aa11880301894cf12a842600c061533c4aa10818301834412209408a007e585) a2aTRRLR

set_option maxRecDepth 100000 in
private def a2aTRRRLL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x3ab0323aa8b43b82329cc312512a449a1090984c533aa180970f0a1350cea68205c3c245cc3b291a0873a909712eca64281cea415c4b3a18a816d2889730ce8260a5b4a214d43b228901f3a521152eca26805cd942454bb28990272c503152eca80643b4928454b3a81a09716489152cea06429ae920cc53b20a811f3a311134eca62085cd8c144d3b29881272c303134eca08463b48a444d33a980a1716285134cea60249ae8a0cd43b229900ee81a1314ec86a043ba064544bb2192885d0189530ec8462a17406154c3b2990825d8183803405209140c10a2064007e2e8) a2aZ)
 (a2aU 0x10cae0ca86a2d270e068ed090ad0ae88462424152cf0a8602564e00d43cb2a1081d809034f0d2a862055ca20c4d3b22988143460312f4c8a62054c940c4bb52a18815064830d52e8a60254e0c0c3cb52a1809552283421209141084c40a101a007e108) (a2aN a2aZ
 (a2aU 0xcaaec70eb08c0ca8c90e447308846224621841405203120c10a2054028807e009) a2aZ))
 (a2aU 0x10ca8eeb2c8e6108ca0ca868530ac72f046422421512ce8a2640e7c88544b3aa0190b992034f2d0a84620e5c2853cb4299200b8f0836f30c824a60dba425cbc32109a8368905730eca42680d4240dcc33a109a834288570ed2a2486084220cd5b3a12988360611530eca64082b8180cdbc321a89024a51134f0ca46820de1425cbc32a1018a2650356ed084a620d51244dbb429180a2b64834f70c8a6420950c85c4bb21a8902383112f50ca264808c8c1544bb2990209ba30370f2c8a24607b8685cbc329a0901f619150f2ca624808906153cc32980a11b0183811405140c20a4028807e307) (a2aN (a2aN a2aZ
 (a2aU 0x108ca8caee08ac0ace8ca870c6e6242644214412090a0c10a2094060418207e009) a2aZ)
 (a2aU 0x23b3b20c3832a02c32194ac1b48c23a909990854c3b2a09906c5121730eca28461312445cc3b290a185b4909530ec8426a1852415cc33a8a1186a089152ed08426a1b2221454b3a01298ed2609350ce84026bb4180cd433a101a8ece48536ed0a20649b3120d4c3b2a1018ebe321530eca680259c8c454c3b2982096c6309530eca620499d0c0cc533a29180dfe2a1350cea68421260a44d433a989024be28352d0ea842077e8684d343a9a1085be19152f0ca62085a386154b43a9810a64c183803411205088c20a4054007e2a8) (a2aN a2aZ
 (a2aU 0xaec0cae0c8b08eac4cb2873046e846264221803405221110c089408a064007e009) a2aZ)))
 (a2aU 0x3ac13832a401b22ab1c38a4b8b1a949c18a109054c3b2909a01df10550f2ca4286070c40d4c33a90a181df08950ed2a4268070c20dcc3b29a1081e2c11730eca6842078300dc4bb2a19081e2a21712eca8642078280cd43b29a0901ce51136f0ca62480761414dc3b2990821bc503350cea68420739244dbb4298a101d8489370cea640286f120cc53b2a18901ce3212f70ca26480760c14c5bb2918821bc303314cea86420738a84bdb4289a101d8289316cea460286f0a0db3cc2289901aa1a16ed3082a6406a86454c3b2a19081a418384142121090888464007e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe0c6a06e82048aec6e2ca92b0e8428ca6421805411240c08a205403021a007e009) a2aZ)
 (a2aU 0x810ce06d0850ecb0ce6a80ea6d086a64242e214ed30a624099a600d34bc200a995892094d30e8206a5624815cb3c229809588c2172d0e86a2056230455b4ba0a811d9651116d2e8042a79014155b3ca28901d964a116cf2840a2790122535cba0a811e403110d72e8042a7658c1535bca28901e402a10d6f2840a27658a253b4c29890251a183441121090a4090888460207e1c8) (a2aN a2aZ
 (a2aU 0xe90ca90ace0b300ca86f0accae86244264218114090c0a049406025202a007e009) a2aZ))
 (a2aU 0x50ec2ec906e0ca80b046c72d08af44832a684221530ec8a624100c4154c3b229881403103530ec8a6240d942154c3b229881365083730eca8624100a415cc3b2a1881402903730eca86240d92215cc3b2a1881364883374eca84621021814dd3b2a1180c08603570cea826407892155c33aa09811e2483174eca86240ff8c145d3b2a18813fe303156cea84260d78a1455b3aa1081b5e283730eca82640720615cc3b2a09811c8183809421240c40a2051007e247) (a2aN (a2aN a2aZ
 (a2aU 0xeb0c8608cae6e50ca0f04cc8a6682442a21421241105082c40a1092048807e009) a2aZ)
 (a2aU 0xe8cae06ca0b02e708ca8ec712a30c2648442134f0ca06483bac414d343a82118f0709134d0ea06483684215d43b298210eeaa09750cea80643c1a285d433a98210da0889172ec86a025c018445d3b219082ef660356f2c8a6205c01484dbd321180aef6503536ec80a427320a445d33a882195f6289156cea60483510a144d33a1018ad1628312f6c8a0247320684d35ba81a10d4418936d4ea026857d8615cb53a0109ad16183803409220c049104c034007e248) a2aZ)))
 (a2aU 0xc0ae24e090ac0ac704ef4b268712c8528a30684221314eca8642056c884c53b2a1908159205314eca8640256480cc3d32a190815b12130f4ca86420564414c3d32a1900959103512eca468205528254c33a91a08120a05530cea4680248280d43cb291a0815490952d0ea468204824154b43a91a0092090350ed2a4682054a225cbb42a189014288572ed0a8620450a20c54bb292188154611350cea48620481814d433a9218092060314f2ca48620551444d343a9218812050534d0ea4860248140c53b4a9218815249136ed0a82640509214dbb42a09811424830f4d28a6420288a843d34a1a908096290f14d2864a20258a243d34a990a008a2850f4d2a64208228a0c3b54a299080a21a10ed5286a420258643c354a192880961890ed52a642802286143b54a9908208a1838114090c0c2034007e446) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2ce06ac0ca8ead086530630c6e46a8284218054411030a0a2094061048807e009) a2aZ)
 (a2aU 0xe0ca80c4e20ac66ac90e902ecf30646428a24134f0c8a264184d00cd3c3228918611103750eca8046378280dcc33aa0990470883370cea8640360120c4d5b2a0811c7e303156cea80427100a0c4b5ba28109e06183811241088c4092062050407e108) (a2aN a2aZ
 (a2aU 0x10cae0c4a6acf00ca86d08af0e64684228421821403109084c108c064032007e009) a2aZ))
 (a2aU 0xe0ca84cb0f26ecaa10c4869306ecf2a506428221530eca82640ba48154c3b2a09812e920334f0c8a2640ba4414d3c32289812e910374d0e8a6240e7a415d343a2988139e90372cf0a86240e6a215cb3c2a188139a883570cea86240e798155c33aa188139e60336ed08a6240e69214dbb422988139a483750eca84620d18c15d43b2a1180b46303730cea86240ac0a15cc33aa18812b028336d0e8a6240ac0614db43a298812b0183821441090c08a4052007e247) (a2aN (a2aN a2aZ
 (a2aU 0xe0ac60a8f006e82ce62ca930e48248c6a421811409240c209406043021a007e009) a2aZ)
 (a2aU 0x8ace6e8ce0ca8810ca6d06e52e50a64242a2152f0ca86421bce00d4bc322989058508372f0ca8264161220c5d3b22990866060336f0c8a642196940d3c4b2a1900dc4303174cea82065950a0cc3db2a1900e44183441209120c20a1094048407e108) a2aZ))
 (a2aU 0xace2e0ca8b08ec60ce70472a82d2508e6844221530ce8a4620c7d0154c33a29180b1f40352ed0a82640c4c2154bb42a098131308372f0ca86420ab2415cbc32a1900aac90370ed2a8624077a215c3b4aa18811de883156ec8a6240c2981455bb22988130a60372f0c8a2460869415cbc3228901a1a5036f50c8a4620728c15bd432291809ca303516cea82640ac8a1545b3aa09812b2283530ec8a64208506154c3b229900a14183841211120c08a204c007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2e90ace0ca8a10c86ec5030c64648a42621405241121082c10a2094048807e009) a2aZ)
 (a2aU 0x3a8c1bb282b421b81b2a2432949438a11b108853cc3210829df4a05512ec84206b63a80d33cc2a1009e9e8a16ed30a260859f2214d3c3211a80e1650934f0c84620ba9940cd433a11a80dae489350ce8642a16c92143d4b21a8906763114f30ca64803968c24bd4329900a686303512ec86a4211e0a4544b3a19280d2a289512eca462814e8a14c3d32298905101a130f4c86a24170864543cb219280c50189809241105082c1094062007e228) (a2aN a2aZ
 (a2aU 0x10628ec050aeea906c08ca72e702a84c624218034052210c0c20a1090854007e009) a2aZ))
 (a2aU 0xe10a80e2ca0ca8a50e2cce69072a904626842134cf0802a4730c224d343a009a949f08574f2c8a24072e2485cbd321018acbc90372f0c8a24072ba285cb43a10289cb4889370eca680253018453c5b20a9904b63114f30c8462a11f8c14bd432990824ba303572ce80a4272b0a44c53b291a084b0289370ec8026a5150a14c3db2289904261a134f0ca680250c0644db43a100a9c1c185811221140c04a4050848207e208) (a2aN (a2aN a2aZ
 (a2aU 0xceae0ca8aed060ca6650ecb2850684242281841405203120c2089060834007e009) a2aZ)
 (a2aU 0x72aec90eca0eac8c106f250eaca86442862421314eca2086574c4244d3b2809a15d3105314cea2086574c2244d33a809a15d3085752eca8260574a485d43b2982095d2909752cea8260574a285d433a982095d2889572eca280657494455c3b2818a15d2505572cea280657492455c33a818a15d2485316eca86205748c844dbb29a0095d2311316cea86205748a844db3a9a0095d2291811421240c40a0460818207e208) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRRRLR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10ca80e6ca8aceb04e0f04cca68426826421809411120a209406044c028207e009) a2aZ)
 (a2aU 0x6d0af0ace8e04ac0ca868acf12f0642846422114f2c8a246174c40d4b43a28190c45083752eca8246178280dd433aa0190d3c883570ec8a462177980d5c33a29180d3248356f0c8a40631f0c0dd34ba29900c56183811421240c4092050428807e108) (a2aN a2aZ
 (a2aU 0xcb2ec8e10c806eacd22491082e42486a64218034092411050a0c40a2061007e009) a2aZ))
 (a2aU 0x313832a3832c18a11cab41cc132a0cc39a0a908544bb2a19083c320372d0ea48620f0244543cb29892032e90350cf2a48260ef2245c33ca109a83c088550ed2a46028c9a20cd433a98a1025e609350ec8624a0e198154c3b29908225c60334f0c8a2460eb1484d3c3218a9039e50934f0ca60248e6140cd3b42289903704a134ed0862a40d91224d3b421892837648534ed0a60428d8920d3cc321a8903b03114f30c862a40c48c253cc329810a3103034f2d086a240e28a453cb4218a902ce2894f2d08624a0eb8a153cb42989022cc2834ed308a2460df06854b43a9a10825019152cf0a648208f06253b4c29809223a1838094111050c0c40a2007e367) (a2aN (a2aN a2aZ
 (a2aU 0x8ec10c86e90ca70eac0c6a8cb0ea64224421841421105082c088a061034007e009) a2aZ)
 (a2aU 0xeca0ca8d032a8e0f08a6ae8c4d265042686421530eca86025b9e00d4c33aa0190ede883530eca86205ab980d4bc32a188157a50352f0c8a620529120d3cc32298094ce3034f30c8a60255f0a0d43cb22988166a1834092051210c0c40a2091007e108) (a2aN a2aZ
 (a2aU 0x2aeae8e0c8a10ca870ca552c84ec46864221803409221140c40a1092060407e009) a2aZ)))
 (a2aU 0x3832a02432983b21c2a923b4421b2cc1b899108854c3b2a1900ac5803530ec8a624087c28544b3a1a90820d091530cea860246fc20d43cb2192882c290970f4ca40862b0240dbc4b298a102be889730eca26480af2215cb3c2909822ba883156ec8642a08b98145d3b2918821b8602f512c86a420ae14445bd32a0118ab650314f2ca48260ad124353cc2990a029a485152eca260849f920c3d4b2299082b2320f152c846a20ac0c23c4db280921aae303134ec8a2640a00a833d4c20929827a288cf5308246a0a18a133d4c280921a72283409241104c20a101c007e2e7) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe0ca80ce8208acc24e70e8af0a46424a6281805111088c20a406025402a007e009) a2aZ)
 (a2aU 0xca0aec8eca8700906ac4f0a6d270e6428422150ed2a862052ac20d4bc3228901e7ec034d30e8a60439e220d44bb2a180956a60312f4ca842075b140cbc532a18814883034d2f0a862055a0a0d3b4c2a1081d2c183841409205120a209104c007e108) (a2aN a2aZ
 (a2aU 0x106ccae4e090ac070c8eca8708ea82a4624218034092210c0c40a1092018407e009) a2aZ))
 (a2aU 0x100a6c030eae6b04c0c8a4acf0708ce824648214d2f082a641114844bd342092984432092d0f4824a610f4225cb43a28918444c2174f0c8426a110b015c353a109a843c905356cea842611018845d3b292188440611350eca246090f980cdbb52a0190c3a4a116cf284062b0b920c3dd3282118c3a3114d72e80426b0b8c0c3b5d288192424183803441120a4089050828407e1c8) (a2aN (a2aN a2aZ
 (a2aU 0xca6aece02ca10ce28b0c52c4a2486e842614052031090a0c20a1094064007e009) a2aZ)
 (a2aU 0xe70c2b0ee0ca8090c6a528b07306ec842a6421350eca80643c6440d4bc32a18815b090352ed0a86205be220cd433a289186d260334ed0a860258a920cc53b2a0811ebc303350cea82407750a0d4b43aa0091dc21838054092110a0c20a4054007e108) a2aZ)))
 (a2aU 0x33ac0c3832a1bacb1902412b1cc212d10cb41218884c3d32a190817710530f4ca864025dc40d4c3b22990815b0a1530eca8642053c2154c3b2a190094f083370eca64820633024d43b298a10174c05350eca628045d300cc5bb29a10818ca11314eca682405d2814c53b29a081174a03730eca68420272245c4bb29920809c889530cea286402322154c33a8a18108c882f730c864a20629424dc3b29892016c505370eca624085b140cdc3b2299081544a1172ce846a203d9224dc33a990a00e4485370cea6420839120bcdc321a90818a311316eca642805b0c14c5bb29908216c303316ec8a4620550a844db3a129880f6291316cea62480390a14c5b3a989020e42832f14c86a420248644c3d321928809218930f4ca84260220614c3d32a108188818384141120892064007e426) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca2f00308e90ac04ec6690d0eca4866a42214412090a0c10a4092060418207e009) a2aZ)
 (a2aU 0x8e0870b0c684e0f04aca6ce892306ca642421530cea864218d42854bc3290a01e32c0952f0ca426098ab00d3cc3292081e32a114f30ca462098aa80d43cb298a105aa50930f4ca620855714154bb42a18905f84a152cf0a62841329224d3b42990a054a48534ed0a6402947120d3c4b29a0905aa3112f14ca60285570c153cb42a09905f82a14d2f0a68241328a44bd3429892054a2852f4d0a60429470a0cbb5429a0814ee1912cf50a628053b8624bb542990a04281858054112091029208c064007e288) (a2aN a2aZ
 (a2aU 0xf080cb08af26c40cae66d0f086c642a28421821411205140c02a408881a007e009) a2aZ))
 (a2aU 0x20bb441bb2044b9b3b4212832a1d2ca39299108854c3b211a8840340934f0ca2860500500d4bc321298831709152f0ca46820dd42254bc328a1812d708370f4ca68240fea40dc3cb2298903968a170f2c86a240eba245c3cb29a0902cc883350ec8a6420fb988454bb2190a83fe605152eca68024f9180d4bc32a10981d84a152f0ca648209912254bc32990a0206485530eca824606f120dbcd32899203f43054f16ca48206fc8c0dc4bb2a18903542a1712eca68240e48a45c4bb2990a02b0285512eca64280a20a0d43cb291a0821c18950f2ca46280868615bc4b2892181cc183805241120c40a0851007e327) (a2aN (a2aN a2aZ
 (a2aU 0x42ea6d0ee0ca80c8690e62f12ca86ac42241821405241102c10a084c032007e009) a2aZ)
 (a2aU 0xe8cb00ca8f0c8a0a508cc8ae712e6446262421530ec8a4621c0e00d4bc322989061d08372f0ca8246160220cdd3b2a190870060356f0ca86403a1940cbdd32a1081d50303750ec8a64218f0a0dc3d32a1900e46183405209140c40a109204a007e108) a2aZ))
 (a2aU 0xeac30c8e4a4e10ca80ae30cca87290646842621530eca86420da60154c3b2a1900b69803530ce8a624083c2154c33a2988120f0834f16c8a4260aa24153c5b229081aa8903712ec8a2460a92215c4bb228901aa4883174eca826409298145d3b2a098124a602f512ca82460a79413d44b2a0901a9e503152ec8a4260a6921454bb229081a9a4830f36c8a2640a58c143cdb228981296303134ec8a26409e8a144d3b22898127a283409241120c40a2019007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe0ac40ec628eca0ca8c308b046e8264a6421811409140a048c06025202a007e009) a2aZ)
 (a2aU 0x10ac40ec8a8b02ecd0a6e10e42ca86268464214d2f08a0643a3c80cbc352281894b308372cf0a86043a3b00dc3b52a18094b2883350eca860433b180cd3c32a09184585036f50c8a4261160c0d3b4c2a1900e70183805411140a089204c02a007e108) (a2aN a2aZ
 (a2aU 0x106cce804aeceb0c6808ca6e8730a842624218034092210c0c20a1094050407e009) a2aZ))
 (a2aU 0x4322839a31a43b2b00c3a428bb2a189192890543b4a881a15090856ed30a8462141a485bb4c2992085049096cf128a640340a285b3c4a1a900d00891172ce86a4033f984454b3a0118acfc60330f4c8a4027389484db43a10982cde5036f30ca028473e8c2535cba898214f83056f30c80642b120c0dbc3520a9184f62912f0d48064a33d0a14bd3421180acf2283803221110c04a404881c007e1e8) (a2aN (a2aN a2aZ
 (a2aU 0xcae73004eace0ca706c28a692c684284a21405221141082c40a1092060807e009) a2aZ)
 (a2aU 0xc206eca0a8ec90d264cea7152e42886a44221530eca86421a8c20dc3cb2a0901f2a90352f0ca842617c220c5cbb228811f2a603350ec8a46217c120d4c3b2a1081f26303350ec8a4027778a0d4bc32a1081dde183821441209104c10a4052007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRRRL : E19B.Tree :=
  a2aN a2aTRRRLL (a2aU 0x1008eca4e0ca86a0904cc6a90ef25069124ca624221530eca648203ae0254c3b2a18900e9805530eca862043a600cc533a1a9080e7211314eca86240394814c53b2a18810e5203314ce846a2038c2253cb428a1900b10854f2d0a286042c420dd43b2299080e6c21750cea68240393015d433a9a0810e4c03750ec864a2038a425cbc32a09900b090572f0ca826042c240d5cbb29a1080dc511572eca684202514155cbb29a100894503572d0a864203812855c34a9a0900de485570d2a6820437920bcdc329a1080e0310f172ca86240378c13c5cb2a18810de303136cea86420370a844db3aa1908094285136cea86402250a0d3b4c2992080da189530eca864202a06154c3b2a19008a8183441120a4089060807e3c6) a2aTRRRLR

set_option maxRecDepth 100000 in
private def a2aTRRRRL : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x10a6ca4ec0c2aeec4a0f082ca68824682461441205110c02a208884a034007e009) a2aZ)
 (a2aU 0xeca2e0c8a0ca8a90ce6430cf30a6c46826421152ec8a64216ac80cd433a29908521083750eca862416d300dd433a299085b288356f2ca840636b140dbc532a0811d66303530ec8a26410b0a0c53db2a1009d96183805409140a409206104a007e108) (a2aN a2aZ
 (a2aU 0xeca0ca90e4ca0cea62a708cf042284664281409221105082c20a409104c007e009) a2aZ))
 (a2aU 0xac6ec0e2ac08eb02f06a850b287306ec8426421512cea82640ecc81544b3aa09813b32034f2d08a2640ec42153cb42289813b1083712ec8a4620ea2415c4bb229180ba89036f0d28a24609c2215bc34a28901a70883714eca86420c29815c53b2a1900b0a60374f0ca846207f9415d3c32a11809fe50374ed08a2460ac9215d3b4228901ab24836f30ca82460870c15bcc32a0901a1c303530ec8a26408586154c3b228981216183811421140c40a082a007e247) (a2aN (a2aN a2aZ
 (a2aU 0xace08ac0ca8eb0c8650a8cc70e4628264218094051030a0a2094064049007e009) a2aZ)
 (a2aU 0xc2e8f06ce0ca80b0c8672ae50c5302a6484221530eca86421b64485cbc3210a98602909730eca4268134a4154c33a921886c889152ed0842a61b6a225cc33a909a0680885172ec86240bb4180cdbb4209a81614489370cea2640984920cd43b2298096bc321350eca46083a08c14d43b291882684303350ce8a6241838a84d433a1a8905aa291350cea46083218a14d433a11882cb828352d0e8a60252586854b43a11a80d5218952f0ca46281180614d3c32918825381838034052090c0c20a4051007e288) (a2aN a2aZ
 (a2aU 0x10ca0cac470e20c6ef30a688a6d26284842a1821411205140c08a028c062007e009) a2aZ)))
 (a2aU 0xe0ca80ea5100c68aa2c70e92e4c6b306c6242841350ce8a462097d014d433a29180a5f403314ec8a462099c814c53b229180a67203730eca8642084a415cc3b2a1900a1290370ed28a62408f2215c3b4a2988123c88356f0ca842608194155bc32a1081a0650374ed08a26408d9215d3b42289812364834f70ca84260990c153dc32a1081a64303712ce8a4620988a15c4b3a29180a62283512ce8a46206b861544b3a291809ae1838411110a0c20a0864007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0x2d06ca0cea84f2b0c10e26ca6868a442821405221141082c20a4091048807e009) a2aZ)
 (a2aU 0xa0ec80ec8a0ec8a708ec8b0c52d04a24664221134ec826a05784824c53b209902d6b203350ce80a42755c244d43b281a0948508972f4c8260a5782415c3d3209812d6a90374d0e80a24755a245d3c32818a1484885374eca864219d98845bd32a1890676521174eca840273d0a845d3b289201dbc289174eca24087498a14dbd32a1081cf41a136f4ca24807498624dbd3289021dbc185821405140c08a4048231007e208) (a2aN a2aZ
 (a2aU 0xeca0ca8b12ce0ce508a68ed06e44628624214092031050a0c10a209404c007e009) a2aZ))
 (a2aU 0x33483929c032ba11253c989bb2c24c0baa1a890854c33a9a0903c6a11512eca2468106a81544bb29180a3c2a0352d0ea68420f1a44543cb28921841a90950f2ca46208f0a40d43b4a8a19033489150ed2862a40f1a225433ca189283c688550ed2a20648cc220cd433aa18903c6621152eca4268106981454bb29900a3c260334d0ea86420f1948453cb290a1841a50914f2ca64208f0940c53b4aa09903344a114ed2826a40f19224533ca099283c648514ed2a02648cc120d4c3b2a09903e0321350eca28640f80c443d4b2881923de3032f0d48a4620f68a83cc352129883da2910f2d48642a0f80a143d34a9900a3d82832ed148a4260f68683cb452128983da1910ed34864a20f806243b54a990823d81838214112091050c0c4007e3e7) (a2aN (a2aN a2aZ
 (a2aU 0x10ace70cae04ca0ca86ad06508ec8624248218034211050c0c08a2054029007e009) a2aZ)
 (a2aU 0xc82e6c90e0ca80b0c86552a713082ca64e4221530ec8a6205c44484d3c329a010efb11172f0ca628418c2425cbc329892070c90572ed0a62841be222454bb2018a9716605152cea04269bf980cd433a29018f0c4a136ed0a24069bb120d44bb21a881672311530eca64821980c2544bb2990a0700305530eca46209988c0cd433a1a908666291530cea46821590a254c33a9188256c28352f0c8a6205c186854bc321a88151e19152d0ea64821410624d343a9900a642183803409241084c10a2054007e288) a2aZ)))
 (a2aU 0x812ca2e0f270d0cea68850eca0eca70a748264422150f2ca648205ce0254c3b2a1908171805530eca864025c600c5cbb2a118816f421350eca684205b5014d43b29a10096d40352f0c8a4620314284d43b2192880f308952f0ca846202c42154bc32a11808b1083536eca486205ba845c53b2a190816ca05714eca864025b280dbcc32129880c4891714ec846a203ca225bcc32921880b08856f30ca486022c220cdc53291a0816a5053714ca468025a940c5bd322990811a4a0f712c86a4204192445bd32a18900ae48516f4ca862042b920bc5d329920816a304f174ca648025a8c0d45cb2299081062a12f74c86a420468a44bdd329a0900ae2852f74ca682042b8a0bd4db299208116188f536ca648202e8613d4db2992008ba183241110c4092060807e406) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xa8f0ce0c2a0ca8caf02e6910e6c624846421805441210a408826205081a007e009) a2aZ)
 (a2aU 0x431cb28b83a32b82329a143299cc09210a990854c3b229081db0921530eca4280763a4254c33a29081e128a152ed0a428077d22254c33a09902e04883350ec84a0276c1444d43b289021d8e505350ce84a027849244d3b4289021df4485350ce86204b81120c4d3b219280e26309314ec8460a3898c144d33a19280e18289314ce8460a3860a14c533a19082e20283530ce8a6043398684d433a1a900ce6191350ce864a031086254c33a11828c421858054091030c0c40a1062007e268) (a2aN a2aZ
 (a2aU 0x8ece0a6ccf0680ca86a50f250ca4a6228421821405203140c089106402a007e009) a2aZ))
 (a2aU 0x2bb0b841ab832a214b29c342c89a1cc3a19108854c33aa1188377221530cea64820ecc8254c33aa098131d20334ed08a2640f74284d3b42982093b908372d0ea48620dda445cb43a91a083b290972d0ea28604c7240dd33c20a9903dc89174cf0a06824ee220d5c3b289920370605570eca06482c3180cdbc329892037050536f0ca60482c3140dcc3b2a189029e32152f0ca68240a78c454c3b2992083a6309530eca64280bc0c154c3b290821a9c303750ce8a6240bf0a85d433a129882b829156ed08426a0da8a14dbb4290a182b628334d0e8a4620ae0684d343a1a8902fc19136cf08246a0da86155b3c2892182b6183805411140c20a4048807e367) (a2aN (a2aN a2aZ
 (a2aU 0x8e0a6ce0a6e8c6e2e30c9290642ca648241809421205102c10a204c034007e009) a2aZ)
 (a2aU 0x10c88c70ee0ca86070ecab084cf2904a462422152f0c8a6403bed00dc4bb2a09815eea034ed308a2407bc220c53cb2a1081e1650334ed0a8420729920c3d4b2a1881656303512ec8a6025188a0cc3d32a1881542183805221141088c4092061007e108) a2aZ))
 (a2aU 0xca30b084ce0eb0c6448f0c08ca7302e8864262152f0ca86420d0e0154bc32a1900b4380350cf2a86240d04215433caa18813410832f50ca84620cfa814bd432a1180b3ea032f14ca84620b52414bc532a1180ad4902f570ca82460cf1813d5c32a0901b3c602f516ca82460ce9413d45b2a0901b3a50314cf28a4260799214533ca290819e6482ed7128a62409d8a13b5c4a29881276282f316ca862409f0613cc5b2a188127c183409241120c408a031007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xb0e10c8aaf04c810e6cc50e8ca62864642218054031410a0c20a4060819007e009) a2aZ)
 (a2aU 0xac0aec6ac690ec904ea06f0930e6486424221350eca86421acd00d3cc32281894a8a034cf128a06259a220cd3c3229081de8503350ce8a420761120cbc53229081e60303512ce8a42074b8a0cc353a29081c74183841221105088c2091064007e108) (a2aN a2aZ
 (a2aU 0xc8cac21046e0f0a48ae90d0c86a26486421441209121082c20a4091088407e009) a2aZ))
 (a2aU 0xec890ce20b0ec4e0ca86d0a6925082a64246214ed30a864213542854c33a1a9084c709152f0ca6248134b0153cc3298a104d2a0930f4ca640832f141543cb29900a49050334ed08a64033292854bb42118a84b448534ed084620b1c120cbc53299200cbc3094f12ca64209240c0cbd34229810cca2a14f2d0846a212d0a24bd3421180ac702834ed3086a4210a064533cc211a884361894ed308462a10d8614bb542918824221838034092051409208c061007e248) (a2aN (a2aN a2aZ
 (a2aU 0x4cee0ca80ac6c6f0890a6f2eb0c68a242241821441203104a4089062050807e009) a2aZ)
 (a2aU 0xae26ea92e0ca8070a4ccf24912902ac684422134f0c8a6025b6440d4c3b2298816cc90352ed08a4207a8220cd43b228091f1e60334ed08a204734920cc53b229009e92303314ce8a4027a40a0d4b43a29009c841838054092410a0c40a1052007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRRRRR : E19B.Tree :=
 (a2aN (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca10ac660caead0e650ec848ae8246428218414031050a0c08a106201c007e009) a2aZ)
 (a2aU 0xcaee0ca90eb28c60c46a6b08d290e462844221530eca8642164420d3cc32a00995f0a036f12ca820657aa40d44bb2a18095da60352f0c8a620573140d4bb42298094424834d2f08a40274a8a0cb3d4229009d3a183821409241104c4089032007e108) (a2aN a2aZ
 (a2aU 0xd284eec90a02b00ca870e250cae26a644821821211140c048c060852028207e009) a2aZ))
 (a2aU 0x3c932b41b8a03c1ab10340baa4c1b2a19209928854c3b2921883691114f12ca06824aac40d4c33a921883690914f0d2a06824aac20dc4bb2a118836892170f2ca60824aaa40dc4b3aa11883688a170ed2a60824aaa20d4c3b2992083d2609730eca46280f418154c3b2a08193cc603530eca68240929444dbc321892822c505370eca620486d940d4c33a9a09024a49136ed08624a08b1214dc33a988121b6483712eca86240928c853dc320992822c305516eca260486d8c0dc4b3aa189024a2a14f6d08264a08b0a1545b3a898121b6283805421240c40a1018807e2e7) (a2aN (a2aN a2aZ
 (a2aU 0x10c2e06ac68f0c0ca86d0ae8b0e28a46244218414031050a0c2088864031007e009) a2aZ)
 (a2aU 0x10e8cae06acac90e0ad086e6c5270484622842130f4c8a2605bac40cd343a2818963f083712ec8a0463ba280dcc3b229018ce688336f0c8a4261a4140d5b43a29018e4a483750eca84621238c0d44b3aa0819458283811441204c089406201a007e108) (a2aN a2aZ
 (a2aU 0x70ccae08e4cc06eaf02a7502b242a8464821803421241110c40a2090860407e009) a2aZ)))
 (a2aU 0xe0ca900ca8690f2c20eb04cce82b2a864642426152f0ca86420bee0154bc32a1900afb803350eca82460be5014d43b2a0901af940350f6ca8246093a41543db2a0901a4e9034ed12a82640bda2153b44aa09812f6883156ec8a426073981455bb2290819ce602f4d12a82640af1213d344aa09812bc4830f74ca82640a78c143dd32a098129e302cf530a846207e0a133d4c2a11809f8282cf1528a62407506133c54a298811d4183221109090c20a4054007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xca0cea60aec2ae6c50e8d2290e248684621841405203120c10a204c030807e009) a2aZ)
 (a2aU 0xe0a6c0ca808d0a6eaf0c850ec6506a42826421530ce8a6421a6e00d3c4b2a098162f10370ed28a426129a20cdc3b228190c6e60352d6ea804274f940dcb3d2a01895444836f30ca806434d8c0d3c34aa0118d242834052110a0c08a409201c007e108) (a2aN a2aZ
 (a2aU 0xa2cac85010a4c0ec870ec928a2ee864622418054092030a0c4091062034007e009) a2aZ))
 (a2aU 0x3a9c34323a832a193b2c02bb24c1ba120989084dbc3281209ca940934d0ea2086529c224d33c200929ca508570f4ca6204924a40dcbc32a081944c8a172f0ca620851ca2145cbb2a1900c9a621370eca68403289844bd4321a90847c3116f50ca24609238c0d5cbb228091c462a1370eca48063148a4454b3a980a146828574d2e82a6050e864543cb21928842c189811241120c40a0850448207e1e8) (a2aN (a2aN a2aZ
 (a2aU 0xcb04e8ca0ac80a4d086b0f0e6c682624241403221090a409088a060454007e009) a2aZ)
 (a2aU 0xc60ca08430ecb2690ef306c2cb0688a246421530cea84621b9420dc4bb2a19086e4903530eca86421bf180dcc3b2a09815f4503530ce8a62057d120dc4bb2289815f4303512cea862057d0a0d4c3b2a1900ed4183805441221110c20a4088807e108) a2aZ)))
 (a2aU 0xa4ec0ca6f0e02ca8c72e84a8b27054e523086242150f2c8a462067c42543cb22909819f10550f2c8a420667c40d4b43a2918813308952d0e8a42604cc2154b43a29081933083712eca8462067a825c4bb2a109819ea05712eca8420667a80dcc33aa1188132889730cea842604ca215cc33aa1081932883350eca846205e9824d43b2a109817a605350eca842065e980dd3c322918817a50974f0c8a42605e9415d3c322908197a503370eca84620531224dc3b2a109814c485370eca8420653120d4c3b2a118818a309530eca84260628c154c3b2a108198a303730ec8a64203d8a25cc3b2298900f6285730ec8a62043d8a0d4bc32a19080f618952f0ca862403d86154bc32a18810f6183811421240c4092007e3c6) (a2aN (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xe06ca0e4ac0ac8ecea8ca885306842266421821441210c08a4052030418207e009) a2aZ)
 (a2aU 0x10ca8e048cc90a6e068f04ca870eca6242a42152d0ea8246193500cc353aa00994791036ed508a640317a40dbb452a190864a883156cea8640316180d5b3ca28091ce44836f30ca80463920c0cbc3522899044a283821211088c04a405401a007e108) (a2aN a2aZ
 (a2aU 0x102c6ce40eb06d00cea2a8cec6a8a86428421803441221110c20a088c018407e009) a2aZ))
 (a2aU 0xe8cae0ca80e90a2ccb084a8c71350642246642150f2c8a462104441543cb229180c111034f12c8a4620be42153c4b229180af90836f50c8a642102a815bd43229900c0aa036f30c8a6240d6a215bcc322988135a883714eca82460fa9815c53b2a0901bea60312f4ca86420fd94144bd32a1900bf650372f0ca86420a79215cbc32a1900a9e4836f50ca826408c8a15bd432a09812322834f16c8a26409506153c5b228981254183809411240c2094032007e247) (a2aN (a2aN a2aZ
 (a2aU 0xcab0c6e0ca8a0650cd06e46e906824428214052411030a0c40a1092048807e009) a2aZ)
 (a2aU 0x820708b08cea40c850ea6e8d230e6c6a4242152ed0a82605c2c20d4c3b2288196cec036f30ca84063b3280d43cb2a0901f0850352cf0a824072c920d3c4b2a0109eea3034d2f0a804271e0a0cb3d42a0811ce61838094112211049208c064007e108) a2aZ))
 (a2aU 0x100c6a0ae8ce0c8a4cea708712a43282d02846421350eca84620e1d014d43b2a1180b87403512cea84620e1481544b3aa1180b852036f30ca86240e0a415bcc32a1881382903712cea84620df2215c4b3aa1180b7c883570eca82460b514155c3b2a0901ad4503570ce8a2460cf92155c33a28901b3e483516eca82460c10c1545bb2a0901b04303516ce8a2460e00a1545b3a28901b80283512eca8264079861544bb2a09811e61838111410a0c20a0864007e247) (a2aN (a2aN (a2aN a2aZ
 (a2aU 0xeac30c8a0e8aca0ec3068cc6a8684264421403241088c40a049106201a007e009) a2aZ)
 (a2aU 0xcae2e0ca80e4ac906cab08c72502e6842462152f0c8a62416a440cd343a29018c61083750ec8a26412fa80dcc3b228190dbe883570eca82461af180d5bcb2a10986c6503734ce8a02656f0a0cd3c32a19085c0183841409220c109044a034007e108) (a2aN a2aZ
 (a2aU 0x64e0caaf084c08e69306e4a530c8ca264221805441221110c20a4088860207e009) a2aZ))
 (a2aU 0x303a2b2ba40232bb94c229a2c4c3b18991188854c33aa1810ce90a1350cea684033a4245c3cb2a0901d6492172f4ca4280758a425cbc3228901d388a174d0ea62805502225cbc3218902d4688316f2ca28047591444dbd3289021d6250536f0c82a0474e12455b43a8982154048536f0c82604b51920cd5bb219288560309536ec8462a1580c144d3b218a814fe289314ec8260a53f8a14c53b20109ad1a283805409102c40a106201c007e228) (a2aN (a2aN a2aZ
 (a2aU 0xcae90acacf060a8ced049246b0486226421803441205120c089106202c007e009) a2aZ)
 (a2aU 0xc2ef06ace0ca80906c4a8c7152e24686a44221530eca86421aac20dc3cb2a1081f3a90372f0ca8240784a20cdc3b2a1900f2a603370eca840637a920c4d3b2a1081f2e303134ec8a4207768a0cd3c322980960c183805421241108c10a2054007e108) a2aZ))))

set_option maxRecDepth 100000 in
private def a2aTRRRR : E19B.Tree :=
  a2aN a2aTRRRRL (a2aU 0x2bb13c1b2a033aa40a11cc3b04a91c4b28998a10854c3b2a0990139805530eca826044e600d4c3b229188131221530eca862404ac8154c3b2a188112b20352f0c864a204da425434ba8a19013490550d2ea286044d240d43b4a9a10812e89150ed2a468204a2225cb3c2a18900d088572cf0a8620434220c54b3a921880fc611172cea624802918145cb3a989020a460314d2ea28640481414534ba8a18112050314cf284a620471244533ca9209811248514cf2a4820644920cc53b2299081163212f50ca64820418c24bd432990a01043052f50ca64208410c0cbd342299080bc2a12f4d086a4203c8a44bd342192880e2289512cea824602c0a1544b3aa09018b028352cf08a46203e86854b43a9920809218952cf0a824602406154b3c2a09018901834091110c0c20a4007e426) a2aTRRRRR

set_option maxRecDepth 100000 in
private def a2aTRRR : E19B.Tree :=
  a2aN a2aTRRRL (a2aU 0x2b0239cc02b9b2023b29c91c23b0d1aa41b54c389108544bb299208071209512eca642801c481544bb29908207120314f2ca468201c442453cb2918a007110514f2ca462081c440d4c3b2a1908055089530eca862401542154c3b2a1881055083750eca864201fb025d43b2a189007ec05750eca862041fb00dd4bb2a190807aa21750eca846201a2825d43b2a1098068a05750eca842061a280dd43b2a19080668a1750cea846200f2225d433aa109803c885750cea842060f220d5bcb29a10807a51156f0ca486201a14255bc329209806850556f0ca482061a140d5bc329a10806649156d0ea486200f12255b43a9209803c48556d0ea482060f120bdcd32299080623216f52c86a420188c45d4c32a190805c3097530ca86240170c15d4c32a188105c303356ce8a64200d0a85c53b21a908074291530eca864200c8a254c3b2a1890032285530eca862040c8a0c5bd32299080741a152d6e86a4200d0644d3c329a10803218934f0ca682400c8614d3c329a08103218381142094064007e565) a2aTRRRR

set_option maxRecDepth 100000 in
private def a2aTRR : E19B.Tree :=
  a2aN a2aTRRL (a2aU 0x284b9a30242bb0933ca429b8348c249a9432a19109884b543aa190805b2212d50ea84620164824b543aa10980592052d50ea8420616480cb3d42a190804f1092cf50a8624013c414b3d42a188104f1032cf14a8642013c224b3c52a189004f0852cf14a8620413c20dd343aa190805ac2174d0ea84620163025d343aa1098058c0574d0ea8420616300dbb542a190804e9096ed50a8624013a415bb542a188104e9036ed14a8642013a225bb452a189004e8856ed14a8620413a20c5d3b2a1908048621172ec86a4201598455c3b291a08040609570eca462801018155c3b29188204060372f0ca684200b94455bc3291a0802850956f0ca462800a14155bc329188202850372ed0a684200b92455bb4291a0802848956ed0a462800a12155bb42918820284834f30ca684200b8c44bdc3291a080283092f70ca462800a0c14bdc32918820283034f2d0a684200b8a44bdb4291a080282892f6d0a462800a0a14bdb4291882028283811440a401a007e525) a2aTRRR

set_option maxRecDepth 100000 in
private def a2aTR : E19B.Tree :=
  a2aN a2aTRL (a2aU 0x14a82ec04ecb0868330ecb2d0a84e102eca74852706421314eca68420094844c53b299208025209314eca64280094814c53b29908202520350f2ca6842007c44543cb29920801f10950f2ca6428007c41543cb29908201f10350ed2a6842007c24543b4a9920801f08950ed2a6428007c21543b4a9908201f083750eca68420093045d43b299208024c09750eca64280093015d43b299082024c036f12ca6842007a445bc4b29920801e9096f12ca6428007a415bc4b29908201e9036f0d2a6842007a245bc34a9920801e8896f0d2a6428007a215bc34a9908201e883172ec8a64200898855c3b29a108020611570eca648200818255c3b2990a0020605570eca6420808180d5bc322990801a521530eca864200394454c3b2a118800e509530eca842600394154c3b2a108180e50356ed08a64200692854c33aa190800e491530cea846200392254c33aa109800e485530cea8420603920cbdc322990801a321712eca86420038c45c4bb2a118800e309712eca84260038c15c4bb2a108180e3032f6d08a6420068a85c4b3aa190800e291712cea84620038a25c4b3aa109800e285712cea84206038a0d4c3b2a19080181a1530eca684200306454c3b29920800c189530eca642800306154c3b29908200c183821440a4007e6c4) a2aTRR

set_option maxRecDepth 100000 in
private def a2aT : E19B.Tree :=
  a2aN a2aTL (a2aU 0x28c9d3a44aba41b10143249b98c3b2a0254c3b193252908544bb2a1908005821512eca6842001604544bb299208005809512eca6428001601544bb299082005803152eca8642001508454bb29a108005411152eca6482001502454bb2990a0005405152eca6420801500c3cd32a19080031210f34ca6842000c4443cd32992080031090f34ca6428000c4143cd32990820031030f2d4a8642000c2843cb529a1080030910f2d4a6482000c2243cb52990a00030850f2d4a6420800c20d45bb2a1908004a21516eca6842001284545bb299208004a09516eca6428001281545bb299082004a0372f4ca8642000a485cbd329a10800291172f4ca6482000a425cbd32990a000290572f4ca6420800a40dcbb52a19080028a172ed4a6842000a245cbb529920800288972ed4a6428000a215cbb5299082002883156eca8642001188455bb29a108004611156eca6482001182455bb2990a0004605156eca6420801180cdbd32a190800252136f4ca68420009444dbd329920800250936f4ca64280009414dbd329908200250336ed4a86420009284dbb529a10800249136ed4a64820009224dbb52990a000248536ed4a6420800920c3dd32a19080023210f74ca68420008c443dd32992080023090f74ca64280008c143dd32990820023030f6d4a86420008a843db529a1080022910f6d4a64820008a243db52990a00022850f6d4a64208008a0d4c3b2a19080061a1530eca684200186454c3b299208006189530eca642800186154c3b299082006183240c4007e823) a2aTR

set_option maxRecDepth 100000 in
private def a2apre : List E19Cert.Row :=
  [⟨[63],[],[(193,1,205163983024656),(194,1,205163983024641),(196,1,205163983024161),(200,1,205163983012641),(208,1,205163982766881),(224,1,205163977851681),(321,1,205159956492816),(322,1,205159956492801),(324,1,205159956492321),(328,1,205159956480801),(336,1,205159956235041),(352,1,205159951319841),(385,1,205159453176336),(386,1,205159453176321),(388,1,205159453175841),(392,1,205159453164321),(400,1,205159452918561),(416,1,205159448003361),(577,1,205031107473936),(578,1,205031107473921),(580,1,205031107473441),(584,1,205031107461921),(592,1,205031107216161),(608,1,205031102300961),(641,1,205030604157456),(642,1,205030604157441),(644,1,205030604156961),(648,1,205030604145441),(656,1,205030603899681),(672,1,205030598984481),(769,1,205018524561936),(770,1,205018524561921),(772,1,205018524561441),(776,1,205018524549921),(784,1,205018524304161),(800,1,205018519388961),(1089,1,201938731020816),(1090,1,201938731020801),(1092,1,201938731020321),(1096,1,201938731008801),(1104,1,201938730763041),(1120,1,201938725847841),(1153,1,201938227704336),(1154,1,201938227704321),(1156,1,201938227703841),(1160,1,201938227692321),(1168,1,201938227446561),(1184,1,201938222531361),(1281,1,201926148108816),(1282,1,201926148108801),(1284,1,201926148108321),(1288,1,201926148096801),(1296,1,201926147851041),(1312,1,201926142935841),(1537,1,201668450071056),(1538,1,201668450071041),(1540,1,201668450070561),(1544,1,201668450059041),(1552,1,201668449813281),(1568,1,201668444898081),(2113,1,135968033354256),(2114,1,135968033354241),(2116,1,135968033353761),(2120,1,135968033342241),(2128,1,135968033096481),(2144,1,135968028181281),(2177,1,135967530037776),(2178,1,135967530037761),(2180,1,135967530037281),(2184,1,135967530025761),(2192,1,135967529780001),(2208,1,135967524864801),(2305,1,135955450442256),(2306,1,135955450442241),(2308,1,135955450441761),(2312,1,135955450430241),(2320,1,135955450184481),(2336,1,135955445269281),(2561,1,135697752404496),(2562,1,135697752404481),(2564,1,135697752404001),(2568,1,135697752392481),(2576,1,135697752146721),(2592,1,135697747231521),(3073,1,130543791649296),(3074,1,130543791649281),(3076,1,130543791648801),(3080,1,130543791637281),(3088,1,130543791391521),(3104,1,130543786476321)]⟩,
   ⟨[63,193],[],[(769,0,130471312957701),(1281,0,134594481561861),(1537,0,134787755090181),(2305,0,184072504811781),(2561,0,184265778340101),(3073,0,186327362642181)]⟩]

set_option maxRecDepth 100000 in
private def a2astart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a2aT : a2aT.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
  have ha2aTLLLLL : a2aTLLLLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLLLLR : a2aTLLLLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLLLL : a2aTLLLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLLLL
    exact E19B.Tree.all_node_of ha2aTLLLLL (by decide +kernel) ha2aTLLLLR
  have ha2aTLLLRL : a2aTLLLRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLLLRR : a2aTLLLRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLLLR : a2aTLLLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLLLR
    exact E19B.Tree.all_node_of ha2aTLLLRL (by decide +kernel) ha2aTLLLRR
  have ha2aTLLL : a2aTLLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLLL
    exact E19B.Tree.all_node_of ha2aTLLLL (by decide +kernel) ha2aTLLLR
  have ha2aTLLRLL : a2aTLLRLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLLRLR : a2aTLLRLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLLRL : a2aTLLRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLLRL
    exact E19B.Tree.all_node_of ha2aTLLRLL (by decide +kernel) ha2aTLLRLR
  have ha2aTLLRRL : a2aTLLRRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLLRRR : a2aTLLRRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLLRR : a2aTLLRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLLRR
    exact E19B.Tree.all_node_of ha2aTLLRRL (by decide +kernel) ha2aTLLRRR
  have ha2aTLLR : a2aTLLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLLR
    exact E19B.Tree.all_node_of ha2aTLLRL (by decide +kernel) ha2aTLLRR
  have ha2aTLL : a2aTLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLL
    exact E19B.Tree.all_node_of ha2aTLLL (by decide +kernel) ha2aTLLR
  have ha2aTLRLLL : a2aTLRLLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLRLLR : a2aTLRLLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLRLL : a2aTLRLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLRLL
    exact E19B.Tree.all_node_of ha2aTLRLLL (by decide +kernel) ha2aTLRLLR
  have ha2aTLRLRL : a2aTLRLRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLRLRR : a2aTLRLRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLRLR : a2aTLRLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLRLR
    exact E19B.Tree.all_node_of ha2aTLRLRL (by decide +kernel) ha2aTLRLRR
  have ha2aTLRL : a2aTLRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLRL
    exact E19B.Tree.all_node_of ha2aTLRLL (by decide +kernel) ha2aTLRLR
  have ha2aTLRRLL : a2aTLRRLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLRRLR : a2aTLRRLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLRRL : a2aTLRRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLRRL
    exact E19B.Tree.all_node_of ha2aTLRRLL (by decide +kernel) ha2aTLRRLR
  have ha2aTLRRRL : a2aTLRRRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLRRRR : a2aTLRRRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTLRRR : a2aTLRRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLRRR
    exact E19B.Tree.all_node_of ha2aTLRRRL (by decide +kernel) ha2aTLRRRR
  have ha2aTLRR : a2aTLRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLRR
    exact E19B.Tree.all_node_of ha2aTLRRL (by decide +kernel) ha2aTLRRR
  have ha2aTLR : a2aTLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTLR
    exact E19B.Tree.all_node_of ha2aTLRL (by decide +kernel) ha2aTLRR
  have ha2aTL : a2aTL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTL
    exact E19B.Tree.all_node_of ha2aTLL (by decide +kernel) ha2aTLR
  have ha2aTRLLLL : a2aTRLLLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRLLLR : a2aTRLLLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRLLL : a2aTRLLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRLLL
    exact E19B.Tree.all_node_of ha2aTRLLLL (by decide +kernel) ha2aTRLLLR
  have ha2aTRLLRL : a2aTRLLRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRLLRR : a2aTRLLRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRLLR : a2aTRLLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRLLR
    exact E19B.Tree.all_node_of ha2aTRLLRL (by decide +kernel) ha2aTRLLRR
  have ha2aTRLL : a2aTRLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRLL
    exact E19B.Tree.all_node_of ha2aTRLLL (by decide +kernel) ha2aTRLLR
  have ha2aTRLRLL : a2aTRLRLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRLRLR : a2aTRLRLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRLRL : a2aTRLRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRLRL
    exact E19B.Tree.all_node_of ha2aTRLRLL (by decide +kernel) ha2aTRLRLR
  have ha2aTRLRRL : a2aTRLRRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRLRRR : a2aTRLRRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRLRR : a2aTRLRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRLRR
    exact E19B.Tree.all_node_of ha2aTRLRRL (by decide +kernel) ha2aTRLRRR
  have ha2aTRLR : a2aTRLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRLR
    exact E19B.Tree.all_node_of ha2aTRLRL (by decide +kernel) ha2aTRLRR
  have ha2aTRL : a2aTRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRL
    exact E19B.Tree.all_node_of ha2aTRLL (by decide +kernel) ha2aTRLR
  have ha2aTRRLLL : a2aTRRLLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRRLLR : a2aTRRLLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRRLL : a2aTRRLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRRLL
    exact E19B.Tree.all_node_of ha2aTRRLLL (by decide +kernel) ha2aTRRLLR
  have ha2aTRRLRL : a2aTRRLRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRRLRR : a2aTRRLRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRRLR : a2aTRRLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRRLR
    exact E19B.Tree.all_node_of ha2aTRRLRL (by decide +kernel) ha2aTRRLRR
  have ha2aTRRL : a2aTRRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRRL
    exact E19B.Tree.all_node_of ha2aTRRLL (by decide +kernel) ha2aTRRLR
  have ha2aTRRRLL : a2aTRRRLL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRRRLR : a2aTRRRLR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRRRL : a2aTRRRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRRRL
    exact E19B.Tree.all_node_of ha2aTRRRLL (by decide +kernel) ha2aTRRRLR
  have ha2aTRRRRL : a2aTRRRRL.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRRRRR : a2aTRRRRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by decide +kernel
  have ha2aTRRRR : a2aTRRRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRRRR
    exact E19B.Tree.all_node_of ha2aTRRRRL (by decide +kernel) ha2aTRRRRR
  have ha2aTRRR : a2aTRRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRRR
    exact E19B.Tree.all_node_of ha2aTRRRL (by decide +kernel) ha2aTRRRR
  have ha2aTRR : a2aTRR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTRR
    exact E19B.Tree.all_node_of ha2aTRRL (by decide +kernel) ha2aTRRR
  have ha2aTR : a2aTR.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aTR
    exact E19B.Tree.all_node_of ha2aTRL (by decide +kernel) ha2aTRR
  have ha2aT : a2aT.all (E19C.rowD 12 6 3 2 0 2 2 a2aT) = true := by
    unfold a2aT
    exact E19B.Tree.all_node_of ha2aTL (by decide +kernel) ha2aTR
  exact ha2aT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a2apre : a2apre.all (E19C.preQ 12 3 2 [0,11] a2apre a2aT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a2astart : E19C.startP 12 6 a2apre a2astart = true := by
  decide +kernel

private theorem inter_single {n : ℕ} {L : Finset (Finset (Fin n))} {b l : Finset (Fin n)}
    {x : Fin n} (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hl : l ∈ L) (hb : b ∈ L)
    (ne : l ≠ b) (xl : x ∈ l) (xb : x ∈ b) : l ∩ b = {x} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl, xb⟩))
    (by rw [Finset.card_singleton]; exact hlin l hl b hb ne)).symm

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro L b hb hcard hle hsize hlin _hcov hs hB hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 0 2 2 (L.filter fun A => 3 ≤ A.card) :=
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
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have wsnd : [b, l1, l2].Nodup := by
    simp [List.nodup_cons, ne_l1_l2, bl1, bl2, Ne.symm ne_l1_l2, Ne.symm bl1, Ne.symm bl2]
  refine E19C.solveW (by norm_num) (by norm_num) chk_a2apre chk_a2astart chk_a2aT L hsize hlin
    b hb hcard (by norm_num) rest hD [l1, l2] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show l1.card = 3 ∧ (l1 ∩ b).card = 1
      rw [il1, Finset.card_singleton]; exact ⟨cl1, rfl⟩
    | 1, _ =>
      show l2.card = 3 ∧ l2 ∩ b = l1 ∩ b
      rw [il1, il2]; exact ⟨cl2, rfl⟩
