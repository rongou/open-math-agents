import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1

/-!
Step H2 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1: a complete linear space on 12 points with one 6-point line `b` and all other lines of at most 3 points, s = 2, no 3-point line missing `b`, t = 2, has a proper colouring of its intersecting lines with 12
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
Here: bounds s ≤ 2, f = 0, t ≤ 3; witness lines (phase rows): two 3-point lines through each of three points of `b`. Each catalog row is checked by the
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

end E19C

private abbrev a2bN := E19B.Tree.node

private abbrev a2bZ := E19B.Tree.leaf

private abbrev a2bU := E19B.unpack 12 11

set_option maxRecDepth 100000 in
private def a2bTLLLLL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4ce8ec0caa0e8cce709126eaa862624421811421241104c02a2094060849007e00a) a2bZ)
 (a2bU 0xeacc0e2690ea4eac0ca702ce42868a64218094412050a09108c061052030207e00a) a2bZ)
 (a2bU 0x1d9419515da08060dd95a10e099c508cc8502a619d14c8422a600dcbb42a1810c4c4419b8764352016f660334f0c68a024f3ca05e26990d4481010c0bc4b521a89035a1417869a53412072e1834052411110a0c40a2090849007e0e9) (a2bN a2bZ
 (a2bU 0xb0ea2ee08ac0ca8d06e2f068c264648421805441221090c10a0294052028807e00a) a2bZ))
 (a2bU 0x182049d2185589e01951d20e0dd550cc84842a25d90d40492c440cc533a1a809251841b9a7635421053ca0374ed0a86204af91066de9950c4093b940d5c33aa18812bd24178ba63450213c4303821441210c0894062028419007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaec90e0ca02ec8f0ca730c8628646a4421805421241110c10a208c060850207e00a) a2bZ)
 (a2bU 0xe6e024a0ca8f0a8ce8a2704c24a6864218214052090c094089062051030207e00a) a2bZ)
 (a2bU 0x2195c1949d16181950d60d91a09d0c844c842a619d4d0841c8480d4c3b1a2890430501a869743502194690334d0e68a420c8ca06299e4d5040a16920cd3b41a28903ae1419a687354120694183821405111088c108c064032007e0e9) (a2bN a2bZ
 (a2bU 0xe82e0a6c0702eca890ed06ca4c6a824421809441221104c209104903022c007e00a) a2bZ)))
 (a2bU 0xc460cae0ae8d0d246884d2eb30e4686a2422152f0c8a624058e20aa5e1914c408b1c40dcbc32a1890115482b978654310222a90352ed08a624067d10aa5da114c408cfa20cd433a9a1081af3029a86753420135e603350ce6a842035090a6a19cd508046a120cd43b1aa09019c1829a876354102338303350ce6a824044050a6a19cd50408880a0d4bc329a0900be0c2a978653410217c183811441221088c20a4051007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe240cae086c8e70d302b0a848ac6246421803441205120c089408906102a007e00a) a2bZ)
 (a2bU 0xac0ec6a0cae2b02cca8f0682486846421805409241120c208c061030219007e00a) a2bZ)
 (a2bU 0x21949d05819cc55d902091d950d0c548c842e619d50c84123600bd4b429a009339841b9a68354102672883156cea86420914c06ade18d500859f940cbdc329a100b3f1816a98b435021948183421211140c10a4092048428807e0e9) (a2bN a2bZ
 (a2bU 0xac108caeca8c10e68aeca862684462421821441205088a4091061052018207e00a) a2bZ))
 (a2bU 0x159c18d41951194de15a0ddd20d0c8484482a25d90d4805e1480d4c3b2a190834c601a876943510278288334f0c6a8024f00a06a5e1950c0857e8c0c4bb51aa010a06141a8679543021666183821441105090a109406084a007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0cb0c8ae04ace890ea706ec8624a462218114212051030c0c08a4092049007e00a) a2bZ)
 (a2bU 0xeac0eac26eac0ca2eca9308a82644684218114212090c0a2090464050219007e00a) a2bZ)
 (a2bU 0x1a1925dc194c16189119c965e0c5504c88c42a5e18d1404a4e240d4c3b2a18094534419a87645310291a603350eca86024adc906a61d950c40a750c0cd43b1a28093ea141a978645301250e183809441205121090c20a4051007e0e9) (a2bN a2bZ
 (a2bU 0xe680a42ec04ea8f02ca906ecc2a4866421821441209090c10a405023041a007e00a) a2bZ))))
 (a2bU 0xe0ca8c4af0eb02c0902cb0a86c730e26486421314eca8642042a40a629d950c80485480cd4339aa1080788429a8673542010f108370f4c86a2404b120ae1e990d440896240dcbc321a8900b8442b978643510217088316f4ca682404aca0a2de994d040895940cdb43a9a0901252429b68753410224a483316eca862403d860a62dd950c4087b0c0d4c3b1aa1080b4142a9876354201168283821411140c08a4062019007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xd040cb0a8ec8c6e0ec4b0e8682a6624421803409221110c409048a06102c007e00a) a2bZ)
 (a2bU 0xc2e0c6a0c6e2ca86ecab08e8a64428421811421241088c0292054030429007e00a) a2bZ)
 (a2bU 0x1a11d941895dc1950d611a609c50c94c8442a25d90d480647600d44bb29a010ab44418b7964351027bc503370ec68a240f30905e2e590d4806438c0c4dbb2a19083e91417a8965431204181834412051110a0c10a4092060807e0e9) (a2bN a2bZ
 (a2bU 0x2eb0a80ae8ceca610ce88ca6c6844262418054212110c0c10a0294048832007e00a) a2bZ))
 (a2bU 0x19d1421591cd59589c211c9914c4c88d04422e5d950c08579d00d3c4b21a900b11881a9b67354021620a0374ed06a8402c3d1066e9a150c04987120bcdd31a280930d181a689b3541206181838092110c0c1092062054028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeceb046ece708a0ca6930a2e6ac4884221803441221105090c20a4090861007e00a) a2bZ)
 (a2bU 0xe8c0cac0ae6e904d2904d0a624a6864221805411221140c20a108c060218807e00a) a2bZ)
 (a2bU 0x9d81955da50118a1d8d20a615cd0c548c442a5a1d4d08060a420dcb439aa010c14441a98764532107ec60352f0c8a6204fd0a069e61914c8422e0c0d4c3b2a19083b1141a9786453210786183811421205140c40a0892049007e0e9) (a2bN a2bZ
 (a2bU 0xaceca0ca8a90ecd0e68b06e86246424218114412090a0a2094088460251007e00a) a2bZ)))
 (a2bU 0xcae0ca2ace6900b0c488e30cf126486424621350eca8624073280a6a1d950c408e6500dbcc321a890135502b798643510226aa036cf126a82405b510ad9e24d50408b6a20c53cb2a18901752828a7965431022ea503350ce8a62403fc90a6a19d14c4087f920d3c4b1a2890156182a78963451022ac303512ec6a82403ac50aa25d8d50408758a0cc353aa18900cb0c2986a7543102196183809221141090c2091064007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4ec0cae90cac8ae0c690b2e6826a642421811409221140c4092088261030407e00a) a2bZ)
 (a2bU 0x4ae0e6acae28cf060ca90e2a2c86484621821405209140a408905104a030207e00a) a2bZ)
 (a2bU 0x15d8dd5c195140e099d8ca2150cd04885042a61d950c80669600dcbb429a00940b4418b9763540124ea60316f2c8a60432aca05e6a18d14085858c0bcc352a1810cac1417968a4350214e2183441221105090c20a4091048807e0e9) (a2bN a2bZ
 (a2bU 0x108cec20ec84c04e30a86ca68a264684a21803441221104c08a408a061019007e00a) a2bZ))
 (a2bU 0x219481d591409c51c561cd9950c50cc9884261e98d5040a14c40cd4339a2900a76841a8b764352017cca0374ed0a860247c5106ae5d950c04928140cdd33a9a0093a824179ba64350123de303811421208c409206102841c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x6c0ecb0468b06ec030a50e62a24c8826418034052411110a0c40a0892089007e00a) a2bZ)
 (a2bU 0x20c8e90ca0cea64b0872eb02a48c664221821405241103090c40a0891062007e00a) a2bZ)
 (a2bU 0xace10a28af0c4e6c0e62ca4842866c84218214112090c0c0291052034028407e00a) (a2bN a2bZ
 (a2bU 0xec6084cecf04a08aeca8d06aa8242664218214112090c0c02a4052030419007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLLLLR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa0ca0ae8ca70ceec305225082486c64821803421241105090c40a1092060807e00a) a2bZ)
 (a2bU 0x102ccea0eca88eac102e6ca68864a264421811421209140c40a048a051028207e00a) a2bZ)
 (a2bU 0x19411d5815d9194dde158a5208c850cc48426a19d50c409ebc20d45bb2a1810c7f501a98763541207bc902f712c68a4031a4a066e19d4d040916920c4d33a9a010ba1141a98763542106a8183811405221108c208c064031007e0e9) (a2bN a2bZ
 (a2bU 0xe6e0c240ca88ea4eca8306c82c46a64218214092050c094089061052030207e00a) a2bZ))
 (a2bU 0x1d8c19501856159e0c8e611e09c49054c4902a59e0d148416ce00dcbb42a1810ad74419a8675340124da60336d0e6a8402a38a05e2a58d14480f00c0bc4b51aa0902471417869a3541204e01834052411110a0c20a0894049007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xacc8e04ec8cea8708eab30e6248a426218214091050c0c40a0289061032007e00a) a2bZ)
 (a2bU 0xce60caeb06c04e6cca87308e82a4426821811409241104c40a0292062019007e00a) a2bZ)
 (a2bU 0x59dc118d4d9e0195121cda5a1d550c848842a619d50c805e3c20d45bb1a28904be501a78963542017e6902f712c68a2051aca066a19d50c04978920c4dbb21a900a4c14197a8634512046c183811405241120c208c061030807e0e9) (a2bN a2bZ
 (a2bU 0xc410a0ca2b0e4c70c8eec90268a864421805409241110c10a208c052048207e00a) a2bZ)))
 (a2bU 0xc4e2e0c860ca8c6ea3086b0f30e4aa684242150f2ca6842064620aa1e594d0804c8c40cd3c32299080bb8429a786453201177083750ec86a4206f180aea1d90d4804de300dd43b229908176502ba8764532012eca0356cf086a24056c90aad9e10d4408ad920bcc5b2a190810e182798b654320121c303734ce86a24052050ae699d0d4408a40a0cdbc31aa10809a0c29b78635420113418382144121094089062050807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc8ece04ca0d0a86ecb06b048a824664221805441221103090c20a4088851007e00a) a2bZ)
 (a2bU 0xeacc102eb0e808ce2ca8ec708264a44621821441209090a409026045101a007e00a) a2bZ)
 (a2bU 0x19c5c19520dd94118951c592249cd148844c2269d94d004959c20dc53b29a010cc2501a98764351207f0902f530c86a240a8ca062e59d0d40498c120cc5339aa10833e141a98763542106bc183809405221110c408a061034007e0e9) (a2bN a2bZ
 (a2bU 0x6c0ca0c8c72b0ee708b0ac88a24642241821441105090c02a4088861052007e00a) a2bZ))
 (a2bU 0x1d94195021944da15c95e51a085c904cc4902a59e0d1484208e00dcbb42a1810c0c4419a8763540125b660336f0ca68402d48a05e2a594d0480fc0c0bc4b521a8903aa1417869a5341205221834052411110a0c40a0892049007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2ae6e0ca8610ca8c50e2470ec64a8428218054212031110c0c08a4092049007e00a) a2bZ)
 (a2bU 0x42e6aee0a8608e26ca90ed2a8ca62c4421821411241108c40a0290462019007e00a) a2bZ)
 (a2bU 0x1818e1da4c5415c984d9611e610950c8490429e1a550c80679a20d4c3b2a1881483301a8796354102906503530ec86a0250689069e6190d440a418c0d3cc31aa00941a141a8796543012834183805411221141088c20a4091007e0e9) (a2bN a2bZ
 (a2bU 0xe820ca0ca88d0ae4e6b10e2646ca6284218052411110a0c10a088c060252007e00a) a2bZ))))
 (a2bU 0x10ea2a0ec88ed06a610c2f0aecca866842442134cf0a684203de80a699e14d08047bd00cc3b51a29080ec8429876a3452011d90836f30c68a4202e140ade618d148045c280dbc4b21a908104482b789643520120890316f4c86a240608a0a2de990d4408c1140dcbb42a19080b3242b97685432011664830f56c68a2403a460a1ead8d14408748c0cbd3429a09016614297a685341022cc283841211120c2088864019007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x26a8f0e0ca60ca8d04e30e46c46a824821805403221111088c20a4054029007e00a) a2bZ)
 (a2bU 0xeca0ae6c90cae0caeca8e8c68624244621841421209090c10a2050234018407e00a) a2bZ)
 (a2bU 0x195219c08dd981d515e106619cd0c8548c42a61d90d48424ce00d44b3aa1900c064418b7964351028be503370cea68024cc490626dd8d14842310c0cc5b39aa108341141789a643502140a183421241111084c40a0892061007e0e9) (a2bN a2bZ
 (a2bU 0x8ec90e6c0e8ca0a6e6eaca86a624244c21811421241088c0294061032018407e00a) a2bZ))
 (a2bU 0x1a1c0d581951d5a10ca0d9618dc8c5050842a25d950c805b7c80dcbc31aa009369601a97684530126da88314f2c68a024d5ca0625e9914c481768c0c4bb52298109f8141796a85431206681838054411110a0a2094061048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeca6c0ae40e4aae6cca8c8e82426864218114090c0a048a064051032018207e00a) a2bZ)
 (a2bU 0xf080ca0c6eac9084d0b3064c4a26862421803411241104c40a209106084a007e00a) a2bZ)
 (a2bU 0x19589dc921815d910e254a5a1cd0c854c442a619d0d44815b420dc4bb21a9084084819a8765340217e8503350cea682411d0906e25d914c4823e8c0dc4b3a29890467141a8976345021470183841421211108c10a048a064007e0e9) (a2bN a2bZ
 (a2bU 0x4c0ca80cf08d06d0e6af0a482a6642421803409221090c409048a061034007e00a) a2bZ)))
 (a2bU 0xca0ae2c0cea8a8d0e46ec9035250e8624462134f0c68a4206b610a69e18d14804d6c20d43cb2a18901d4482a87965431023a890352f0c8a642044d10aa5e1914c80489a20cd43b29a0901dd3029a8765341023ba603350ec8a62404b890a6a1d914c40897120d4c3b2a18901d5182a98765431023aa303350ec6a82404a850a6a1d8d50408950a0d4bc32a189010d0c2a978654310221a183811409221140c20a4051007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4c0ca0ac4ec4eae8c730684826a642821803409205110c4092089062034007e00a) a2bZ)
 (a2bU 0x4ce0ec6a70ecd0e80ca90e2628a6484a21809441205120a408905104a030207e00a) a2bZ)
 (a2bU 0x1d5819500959d91e0d55e521a1cd04c8c8442a5da150c0866be00d433c9a28094074418a96735412049860336f0c8a6402ef4a05ea618d50481730c0bd4b41aa1083401417a69835421054a183411221109084c20a409104c007e0e9) (a2bN a2bZ
 (a2bU 0xce0c866ad0e0ca890aed0ec6a8624244218034052411110a0c2094061028807e00a) a2bZ))
 (a2bU 0x185c1914195115e058a1d8cda1c8d50c48422699d4d004a1f480dcbc31aa009440601a867935401287e88316f2c86a0250eca0669e18d14481908c0d4bb41aa10821d141a96873542106ea1838094051110a0a409206104c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xceb02c08acec7080ca87250282a6e64421821441205103090c10a4052030807e00a) a2bZ)
 (a2bU 0x10caace0eac88b0e106ec8ca68642264421811421209140c04a408825102a007e00a) a2bZ)
 (a2bU 0xa8e0a48f0ac8f0260e24ca8662c4c246818094412030849108a061052034007e00a) (a2bN a2bZ
 (a2bU 0x6cec8e0ca80e6c4f0c72f0a848a262a421803441221104c20a4091060849007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLLLL : E19B.Tree :=
  a2bN a2bTLLLLL (a2bU 0x1d1a5c195182150d1a1cd54e61ca50ca0c8484426299d0d484033c824c533a1a89006790298a674351020cf203512ce86a420172112a259d0d44802e421544b3a1a88105c841ba8763452100cec09750ec68a24019d80aea1d8d1440833b00dcc3b1a290805c484b98763451200b8905730ec68a204171206a61d8d508402d14254c3b1aa09005a282a98763541020b4503530ce6a842012c912a619cd504802592154c339aa08104b241b8976534210096309712eca6824012c60ae25d94d0408258c0dc4b3a9a10805a144b89675341200b4285712cea68204168506a61d950c8402006254c3b2a18900400c2a9876543102080183811421140a408a061007e367) a2bTLLLLR

set_option maxRecDepth 100000 in
private def a2bTLLLRL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcb0ce0ac40c4e870a8d0e2a86246a48214052411030a0c08a2094089061007e00a) a2bZ)
 (a2bU 0x10acace0ec8ad08e1086eca688642264421811421241108c40a028845102a007e00a) a2bZ)
 (a2bU 0x85d99d4dc18d40dd859516521d14c508842e61d914c48238e00bcd43229809220841b89a64530215d0882f714c8a62051c0a066e1d914c409b8120cc5d32a189046f1819ab764352108ae283441211120c20a0494060819007e0e9) (a2bN a2bZ
 (a2bU 0xcae02c40ca88acece8b024e82466a642182140524108894089061052030207e00a) a2bZ))
 (a2bU 0x1c95505e1c19502190d60c59a1c9850cc8842a61d94d080565c80dc4bb21a900ac8501a96785432104d688334f0c68a0249f8a066d9e0d14048f0920c4bd321a810a4e181796a84350214a41838054411110a0c1094062028807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa48108e0ca890cac8a712e64c26e642421803405209120c40a2089051034007e00a) a2bZ)
 (a2bU 0xcc0e42ceb080ea6b026e508ca284668421803421241105090c4092061028807e00a) a2bZ)
 (a2bU 0x15dc18d41951d6118ce1499a1c88c50508422a59d4d008670c80dd43b29a100b69601a876935401299688314f2c68a2052e8a0669e18d14481838c0d4bb41aa10831c141a9678345120690183809421111084a209406104c007e0e9) (a2bN a2bZ
 (a2bU 0x10a26ea0ec6aa0ce30e8cca68c864284421809411221104c20a408906021c007e00a) a2bZ)))
 (a2bU 0x102cac8b040e8b0ca10c2f0e68ca8668426421712ec8a64206d700ae25d914c804dae00d3c34aa1908100842a78695432012010836f12c86a2404c520ade2590d440898a40c4d3b29a0900b430289a7653410216860312f6c68a240364a0a25ed8d144086c940cdb3c21a8901172429b67843510222e4830f34c86a24040860a1e6990d4408810c0cbdb42a18900b314297b68543102166283411241120c40a2088819007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeacc102a0ac2e70eaca90ce88624468421821405241088c409106103021a007e00a) a2bZ)
 (a2bU 0xec60ce46c6eb204aeca890eaa8242846218414112090a0c02a2050434019007e00a) a2bZ)
 (a2bU 0x1d915811c5849c195161cca1d0cc4948d0426a19d0d480649500cc5bb229900ab1901b87963452014ee90372ed06a8204e091066e9a14d004918120c4dd32298093a0181a698b3541026181838091110c0c10a2064052028407e0e9) (a2bN a2bZ
 (a2bU 0x10acae20e2a8c0e8b0e86ca868624c64421811421205102c40a088a06101c007e00a) a2bZ))
 (a2bU 0x195419c5c151921d8da4d51605d048cc88422a5d94d0841ec480d44bb2a1881255501b968745320176490336d0e86a40284ca06699e14d0049a3920cd3b41a28903c8141a96783541204ec183811421109084c408a061034007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4e8b0c02ec8b06e0ca8f27042a86c64421805441221103090c20a4051030807e00a) a2bZ)
 (a2bU 0xb04af304e0ca808cae6908c6826c624421841409205102c10a204a034019007e00a) a2bZ)
 (a2bU 0x219559c19611d160981194e60dc908c4c4842a5e1950c84279440dcbc31aa1084d7441b987634510297c603570ce86a402d3c906e5e18d14482448c0d4c3b2299082f1141b86975341026cc1838054112210c0c40a1090852007e0e9) (a2bN a2bZ
 (a2bU 0xce0ac6c70e80ca890a6eb0ec8a624244218114032411050a0c2094061028807e00a) a2bZ))))
 (a2bU 0xe0ca80c2a6f0a8ca8ce500c30f0ac4642486216cf126a84205b700ad9e24d50804b6e00d4b3c1a290808fa02a967834520111f4036d30ea682404d140ada61d4d04089a280c5bcb1aa0901412828b79635410228250352ed06a824031090aa5da0d5040862120c3dcb2a18900ba18287b965431021743030f2d46a84205b050a1e5a8d50804b60a0dbb451aa1080840c2b768a354201108183221141090c2091088864007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcaecaa6ed00a8ccf0490e4a4862268421803441221110c089048a06102c007e00a) a2bZ)
 (a2bU 0xced06a06e4ca0ce6c508b0e82a86484221805421211141082c40a2060819007e00a) a2bZ)
 (a2bU 0x1da2014c9d21580d5d1950e258950c4858842a619d50c8050cc20dc4bb1aa010a98481b8967354120470883172eca68042a60a062e59d4d04811c120c4dbb2a18812a218198a7654310253a283841421205110c10a2064018807e0e9) (a2bN a2bZ
 (a2bU 0xeca0cea46aecb04e0ac90c8e82646284218094052030c09108a061052034007e00a) a2bZ))
 (a2bU 0x11dc0d940d5c591e14d4a121d8898d504842a25d950c40995c80d434b9a2900b29481a967835421062088314d2e8a6204c80a066dda10d404973920d4bc31a29082be181a97683452104c6283805421109090c10a206401c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8c06c0ca70cea890a6eb0e6a264842421803405241120c20a088c049031007e00a) a2bZ)
 (a2bU 0x4ce0caec9026e8c0c28912ea862a462a41821409205140c4090289062031007e00a) a2bZ)
 (a2bU 0x1e19ce19404d9c19519520e615c854d108842a1e5950c84263440d44bb2299084ec501a89763450126b6882f730ca86402f74a066e19d4d084251920c4d3b1aa1082c51418a9764530214e0183805421241090c4092060831007e0e9) (a2bN a2bZ
 (a2bU 0x4e0c86c6af00ca8b0e86f084a862c24421811421241103084c4092061028807e00a) a2bZ)))
 (a2bU 0xb0eeb06ce0ca80906cad064932f0468642422152f0c8a642072a20aa5e1914c804e5440d4c3b1aa0901c7482a987635410238e903530ce68a2406e510aa619cd14408dca20c54bb1a28901643028a9763451022c8603350ce6a842034490a6a19cd5080468920cd43b1a28901531829a8763451022a6303350ce68a24063c50a6a19cd14408c78a0d4b43a9a0900b10c2a96875341021621838094412110a0c20a4051007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x6e20cad0a60e8cb0e24f308484ac642281821409211140c10a4088462050207e00a) a2bZ)
 (a2bU 0xeca0a82b06e0ca8ce8b1086e2864c64421805441121090c20a1094060228807e00a) a2bZ)
 (a2bU 0x1d91585cdc109819516058920dc4c9490c42e25d950c48164600cc5bb1aa100ac9901ba8694531024f4883570eca86204948a062e59cd140492e120d45cb21a900c5718186a9b5341025c6183421141090c40a0892061028407e0e9) (a2bN a2bZ
 (a2bU 0xc8eec60ca8206ec6d08f0e8a26a48a4421803441221104a409108a061048807e00a) a2bZ))
 (a2bU 0x59c18d41950d6119da1c861cc88d5050842629d950c08617c80dd43b29a100aca601b976845310285c88314d2e68a204ff8a0669e18d14481120c0d4bb41aa1083221419a6783451204be183809421111084a2094064049007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa6e0c80ca64f08d08af2e87048c26a2241803441221104c20a4089060851007e00a) a2bZ)
 (a2bU 0x10cace20ec86ae8c0f0288ca68246a64421811441209120c04a408825102a007e00a) a2bZ)
 (a2bU 0xab0f220e8c640c2f0ce8ca68c286446a21811441221105082c20a4061018807e00a) (a2bN a2bZ
 (a2bU 0x2ed084a0e6c0ca884e310ae6a86c4264218034052411110a0c4092060829007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLLLRR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa0ca0af062b0e6c492f0f0c8284c648621803441205121090c10a2094048807e00a) a2bZ)
 (a2bU 0xc04aecb0ce8e0d06d068e8ca82a46624218114052411030a0c40a2060819007e00a) a2bZ)
 (a2bU 0x985c1d58dce041950e115a19d514c8490425e29950c40932c40cbc352a1881385841ba867534021582c03516eca68403129405ee298d14085ec940bcdb529a00937c14168b793542013d01838414212089108a060449034007e0e9) (a2bN a2bZ
 (a2bU 0xaec80ec8ac8eaa6e0ca86ec4266224481803209110c408a05044903202c007e00a) a2bZ))
 (a2bU 0x218c8185d5d95121d82049d194d054c88c426299d14c08575480d4bb429a0092e9841ba8764532015d4c036f30ca68204ba5205ee1a4d1440974120d45cb1a28092e8181698ba4532105c6183811421140a208c061050828407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0280e4a68b0ecd02eb28704a8642c4621809411205121082c20a1094064007e00a) a2bZ)
 (a2bU 0x6ec0ca0c850eb0c8ca9308e48a24246621811441221104c08a4092060219007e00a) a2bZ)
 (a2bU 0x581941d9510a18dda1d4d166050d4884c42a59e114c8065fc20dcc3b29a0904d3501b97865430219cc50352cf0a68024d30906a25d94d0805f90c0d44b3a29900bb9141a9786453120602183811441221104c089408a061007e0e9) (a2bN a2bZ
 (a2bU 0xeca0ce6aeb0c80a8cca890e686242446218114212090c0c02a2050434019007e00a) a2bZ)))
 (a2bU 0x24ece0c6a0ca86b290ee90c52d08686a24421512eca6842064a40aa25d94d0804c9480d4c33aa19080dc842a98675432011b9083750ec86a42070d80aea1d90d4804e1b00dd3c3229908177482ba7864532012ee903570ce68a24057490aae19cd14408ae920bcd432a190810718279a8654320120e303712ce86a24025c50ae259d0d44084b8a0dd3c32a19081670c2ba7865432012ce183821441110a4089062050807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xacc0e460c850aec8a8e870e8264a26421809405241082c10a205203101c007e00a) a2bZ)
 (a2bU 0x108cace8104c0ce4acf066ae86a24284621841421205102c08a208906101c007e00a) a2bZ)
 (a2bU 0x2055819d15d8c8e19c1950e1c84c904914426e19cd5084264500c3d4b29a0812a6881a8b76345120990a0374ed2a86024a99106ae25950c04953140bc5b4a9a0812a61419b876354210940183841209090c049206404a031007e0e9) (a2bN a2bZ
 (a2bU 0xceecaca8f00ca870e8b0e8c82646424218114412050a0c0894088261032007e00a) a2bZ))
 (a2bU 0x1941cc0991cd91d6161d1a60dd10c8548442a619cd144820c420dcc3b1aa108409501a97865430217ea503730ec8a6240e88906a1e590d4085f28c0dcc33aa180933a141b8697453021416183811421209140c409048a061007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0ca804cecb0e48f2b070c868a62464221805411209121082c2094089064007e00a) a2bZ)
 (a2bU 0x8aca0e82460c2eb0c8e508cc4266842a14212051030c0c08a2094089061007e00a) a2bZ)
 (a2bU 0x19c9c4e18158dc1950e195ea50a144d108842a61d950c8065e420cbd4321a9084f4501a98765431208bc88314f2c86a0253e4a0669e194d04822d920bcdc31a2890293141789a653420159c183811421241104c4092061030807e0e9) (a2bN a2bZ
 (a2bU 0x268d0ee0a860ca8b0e430e64a468c24c21803411221109084c20a4054029007e00a) a2bZ))))
 (a2bU 0x10ac2e90acc6f0ab06e80ca8712c2e68424421314ec6a842068a40a629d8d50804d1480d4bc32a19081a1882a978654320134310372f0c8a642046920ae5e1914c8048d240dcbc321a9080c0442b9786435201180883370ec86a420424c0a6e1d90d480484980cdc3b21a9080c72429b87643520118e483134eca684203a050a269d94d0804740a0d5bc32299080de0c2ab7864532011bc1838114210c0c40a2050831007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc50eca0ca802e6ca8f06d04e26a8846421805441221090a089408a060251007e00a) a2bZ)
 (a2bU 0xb00e6ac0ec2aa2ceca890c62486846421821405209140c108c062031018207e00a) a2bZ)
 (a2bU 0x1821145c10c95a1cce258905d524d50498842a61d950c04a4fa40d4c33aa180949d4419a876453102810503152ce86a025200906629d950c40a040c0c4d339a28094801418a976543012432183809441221105090c20a4061007e0e9) (a2bN a2bZ
 (a2bU 0x10c40ec82ae2680ea50ceca86a82664c421821411241108a109406024a018407e00a) a2bZ))
 (a2bU 0x115c1518195196105d214c5a1cc4dc8c88422a59d4d0085c8480dd43b29a100b8f601a867935401271c88314f2c86a204dcca0669e18d14481898c0d4bb41aa1081ff141a96873542106f0183809421111084a409206104c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4e90c60ea68ce6a0ca9306a4ac86224421811403221141084c20a4051030807e00a) a2bZ)
 (a2bU 0xc0300f08a8d06ae470e3290a864a24c621841403205121090c2091088864007e00a) a2bZ)
 (a2bU 0x21941945dd21595d901950e60dc504c8c8842a5e18d5080677c40d44bb2a1900c8b501b9876543201674883172ec6a8240f94a062a5d94d0481d8120cc5bb1aa100ac01419a8763451205241838114212050c0c4092061030807e0e9) (a2bN a2bZ
 (a2bU 0xc20d0cb08a0ec270c8e90aea684642421811409221082a409048a061054007e00a) a2bZ)))
 (a2bU 0x1c10480d940dd4551d9a1c90d21d8d5084842e619d50c840fa600bc534aa1881204841ba896453012408903156ec86a240898c06ade58d500850e940c3db4a9a100a1d141ba976345210434183421209140c04a408a049031007e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc60ca50ce0eca2ae8d28c708a42642861803411221108a1094088464052007e00a) a2bZ)
 (a2bU 0x2a0eca808e46c2e4ca8b0e66c8424a621809405241120c4089062031018207e00a) a2bZ)
 (a2bU 0x1d841950191c9d1a14e149a5605d4d08c8442a61d8d148066ee00dc4bb22989044d4418b976453210558503350ec6a8042ff09061ee5914c40a378c0cc5bb29a1082c91417a8964351205d2183441205121090c20a0894061007e0e9) (a2bN a2bZ
 (a2bU 0xea108acec6aa10ce8ceca862864462421805421241088a1092060254019007e00a) a2bZ))
 (a2bU 0x2185d215818dd41950c95da2105c90d44c842a619d0d48421cc80d4c3b2a180937e501a968745321086a90336d0e68a0247b0a066dda0d50085c2120c4bb521a810abf1417968a5340214901838054411110a0c108c060832007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2ce0cace60ae8ceac55308644a68826421809405241120c40a2091061050207e00a) a2bZ)
 (a2bU 0x6acee0ca808ca4af0b08cae4282664c218034090c0a048a061054032019007e00a) a2bZ)
 (a2bU 0xe2e06ca08e26ca86e8cd0ae8c6442a4218414112090a0c0291052034028407e00a) (a2bN a2bZ
 (a2bU 0x6ae0ca48aee0ac8b08cf308c8c42642261821411241102a0890489062054007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLLLR : E19B.Tree :=
  a2bN a2bTLLLRL (a2bU 0xac4ea90ecf2c86030ecacf0692b042684642152f0c8a62403c680aa5e1914c40878d00d43cb2299080f0882a87964532011e1103730cea684203bd80ae619d4d080477b00dc4bb29a1080ee502b89765342011dca0330ed66a82403b490a61dacd5040876920cbc5b29a090077182978b65341020ee3036d2f46a842036850ada5e8d508046d0a0c3b54a9a0900b60c2876a953410216c1838092410909108a062054007e208) a2bTLLLRR

set_option maxRecDepth 100000 in
private def a2bTLLL : E19B.Tree :=
  a2bN a2bTLLLL (a2bU 0x1c1508195014921d995d061261c8e5ce044d8c842a61d950c84031e0254c3b2a1890063c02a98765431020c7803530eca6842018a212a61d94d04803144154c3b29a081062881b89673542100c4889712ce6a824018910ae259cd5040831220d44bb22990803e304a897645312007c605512ec8a62040f8c06a61d94d08401994254c3b29a090033282a9876534102066503730ce86a420070912e619d0d44800e1215cc33a1a88101c241a8976345210038309512ec68a24007060aa25d8d144080e0c0dc4b39aa108033144b8967354120066285712ce6a82040cc506a61d950c8402186254c3b2a18900430c2a98765431020861834112210c0c40a1092007e367) a2bTLLLR

set_option maxRecDepth 100000 in
private def a2bTLLRLL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcb0e0ec4ae0ca868b0cb0c486426428214112211050c0c40a109088a060207e00a) a2bZ)
 (a2bU 0xcad0ac0ea4b0e86b0e904ce8264642821841405203120c08a108a049034007e00a) a2bZ)
 (a2bU 0x5e591da1481d950195e08da520cc9504c8426a1d94d08062cd00c3cb529a009327841b97a65431024de90372ed4a86204d4d1066ea190d4048f5140bcdd31aa010b8218189b6a34502157a283809205140c40a206104a019007e0e9) (a2bN a2bZ
 (a2bU 0xc40eca0e86cacf08c90f0a688a264264218114052031210c0c20a4060819007e00a) a2bZ))
 (a2bU 0x19d204215d161d881d8e1d95a0d094cd08442a61d950c0854fe00bcd342a18091df841ba9865430123be903572ec68a204978a062e59cd504092f120d4dbb1aa08125e18189b673451024bc283411221140c20a108c060818407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0acce90a0cea65062f2a308248a664821803411221141084c20a4091060807e00a) a2bZ)
 (a2bU 0xb0ee0ca8e02d090a6c8b06ec48c6624421803441209104c10a204a034019007e00a) a2bZ)
 (a2bU 0x2195d2159c19481950d60d91a09cd08448c42629d8d50841f4480dc3cb21a881326481b87693540128b2883370ec86a240dd0c066de18d1408659940c53b49aa0903be1417a6983541206701838054111410a0c08a204c031007e0e9) (a2bN a2bZ
 (a2bU 0xceae06ace0ac6b06cca90e684286824421809405221140c10a404a030219007e00a) a2bZ)))
 (a2bU 0x1082aca6e6e10ca80b0e42ca8690e44c628421530eca864206cb00aa61d950c804d9600d3c4b1a29080d0882a78963452011a110370ed286a42034110ae1da50d480468220d44bb2298900ad302a897645310215a60336f0ca682404e4a0a6de194d04089c940d5bb41a2890116242ab76834510222c4832f70c86a24045860a5ee190d44088b0c0d3db41aa090139142a7b683541022722834112210c0c40a1092018807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x48e0620c862af0c68cf06b28ca26e84421803421241108c40a2090461019007e00a) a2bZ)
 (a2bU 0xc0ec6460aceae8cd12e50a68a8624284218054112211030c0c4092060829007e00a) a2bZ)
 (a2bU 0x2185c18d55921c1950ce1d1a1c510c9448842269d8d5080535480d4c3b29a108279501b879635412096690316f2ca68042c80a0669da0d508051e120d4bb42a1810a4b1418967a3450214a2183821441105090c088c062031007e0e9) (a2bN a2bZ
 (a2bU 0x10caaece0ac80ca8eca8706e886242644218114212050c0c40a0892061018207e00a) a2bZ))
 (a2bU 0x2159c18d5591e01950cd219d61d10c8448842a619d0d4805a6c80d4c3b29a10833a501b879653410276090316f2c6a820482ca0669da0d14049a1920d4bb42a1810a92141a86975430214b4183821441111084c108c062030807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc04e2ccae6e0c2ab0c930e68a864286421811421205109082a4092061054007e00a) a2bZ)
 (a2bU 0xacee06ace04cacb06ca90e484286826421821405209140c10a404a030219007e00a) a2bZ)
 (a2bU 0x214515c19c95d610d81194de4609908cc4842a5e1950c8426ec40dcb43a9a010cd0441b98763541029ce603570ce6a8402a24906e5e18d14482380c0d4c3b2299082ea141b87963541025901838054112210c0c20a1090854007e0e9) (a2bN a2bZ
 (a2bU 0x104cec80cae68cea0b0e4ca86a862246421811441221104c20a4090849028207e00a) a2bZ))))
 (a2bU 0x1002c4e0ca80ca866cb0e290e4cf06a68a2442134ed08a642049a80a69da114c80493500cc3b529a1081658429876a5342012cb083750cea8624024580aea19d50c40848b00dc4b3aa190814c502b8967543201298a0316f4c6a824051ca0a2de98d50408a3940c3d4b29a09007f18287a965341020fe3032f4d06a824029850a5e9a0d50408530a0d3b459aa1081030c2a768b3542012061838212111409108886404a007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10cae4c0d0e668ec10ae4ca8668422a8421811405221140c08a4092049028207e00a) a2bZ)
 (a2bU 0x1062ae80e48cc8ea10e24ca68ca48264621805441221110c10a028c052028807e00a) a2bZ)
 (a2bU 0x2190985d5e0d19d16009605950d44cd08842a619cd1484248600bd4b41a28813bb841ab86753421055cc02f730ca68402e68a0662dd914c4091a8c0cd5b3a1a8813361418a69b5340123da183411221140a1092088464048807e0e9) (a2bN a2bZ
 (a2bU 0x10aceac0e4cad08e070a4ca688642264821805421241108c40a028905102a007e00a) a2bZ))
 (a2bU 0x218c41d951d194959c20519194c9144cc8422e5d950c08592500d3cb41aa081319841a9b67345021646a0372ed086a402c89106ae61950c04972140bd5cb1a2810b131817698b354012608183809211120c109406204c028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10ecec40ca8e86ec10e24ca86864a2a6421811441209102c04a409204902a007e00a) a2bZ)
 (a2bU 0xce24eae0c860a82eca92906e8a642c6421809411241104c40a0292062019007e00a) a2bZ)
 (a2bU 0x1ce19418e1c19521159e1909524d08454c8426e19cd5084275d00c3d4b29a100b58881a8b763541209d6a0374ed2a68042d61106ae25950c085ac140bc5b4aa1900b581419b876354210968183841209090c049106404a032007e0e9) (a2bN a2bZ
 (a2bU 0xc604c0ca6ca4f090caf0e6aa824682241811421209140c40a048a050249007e00a) a2bZ)))
 (a2bU 0xa40ca0ead048a90e2c492d072e270826c642150f2ca6824074220aa1e594d0408e8440dbc349aa0901d0442b78693541023a0883530eca864206c0c0aa61d950c804d8180dcbc31a2890196282b978634510232c50352ed0a6824048890aa5da14d040891120dbcc31aa090122182b79863541022443034f2d086a24065850a9e5a10d4408cb0a0d4c3b2a18901b20c2a98765431023641838094112210c0c40a1092007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce20caea70c04ce2a8d308e684a6264821811405221140c40a0892060219007e00a) a2bZ)
 (a2bU 0xec20e86cad02ee8c0ca90a68a864426421805421241088c4092051030229007e00a) a2bZ)
 (a2bU 0x1a014dc15d91d0da55a108e61cc90c9448442a61d94d004a40a80d4bc329a0814144419a78654301256c50334f0ca6820505490669e194d004a5e0c0d4c3b2298812861419a78653401274e183811421209141084c4092061007e0e9) (a2bN a2bZ
 (a2bU 0x10c8ce2e0c840e24cca869270a264684a218054112210c0c40a1092060218807e00a) a2bZ))
 (a2bU 0x2145d8961c11941950d61048e1d10d884c842a61d8d50805f5480d44b39aa08142b501b967834501274a88314d2e86a2050a8a06699e150c84111920d43cb29a09022f181a76895341204a01838414051110a0c1092064028807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8046ae6d0aee0ac8c90b0e86c264a824218034092051110a0c10a206401c007e00a) a2bZ)
 (a2bU 0xeac6e0ca80c4acae64aeac84282686421803409120a048a06105402c019007e00a) a2bZ)
 (a2bU 0xe08ca08e4ae0ca8c6a6422ce6422c684a1803409240c049204903102a01c007e00a) (a2bN a2bZ
 (a2bU 0xec60d0e2aec20ec8aca92870a8246446218114212090c0a409026045101a007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLLRLR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0cae0ca848d270d0ea8b0e686a2442621811441221103084c08a4092049007e00a) a2bZ)
 (a2bU 0x2ae70ee0ca60ca8f068d308cc86424a4218114212050c0c40a089025102a007e00a) a2bZ)
 (a2bU 0x18c1941d158da109d5a1d1260c90944c8442a61d90d448202c20dc4bb1aa100c82501b97864530128d0503750ce86a024ee0906a61d950c8062f8c0dc4bb2a1809398141a9786453201414183811409221140c4092088461007e0e9) (a2bN a2bZ
 (a2bU 0xaee048a0ca8e8caae8d084cc24662642182140524108894089062051030207e00a) a2bZ))
 (a2bU 0x146119415cd91e194c061c99491098c84c42a61d950c84170e00d4b3c21a8092dd4418b97653401251860316f2c6a8024a30a05e2a590d4480ef8c0bc4b521a8902711417869a3451204e2183405241121090c10a2094048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2cce40cac90aee2b06b3046a864628421811405241120c08a2094061048207e00a) a2bZ)
 (a2bU 0xca0c60eca8a8ce4e8cc9270864242a261811441205082c20a0894051032007e00a) a2bZ)
 (a2bU 0x1d15c0d59c14a14e112158e4e1888d8504482a61d950c08654420d3c4b1aa0094e4481b9867543012614883174ec6a8403328c066a1d8d1484155140cc533a29900a751419a8763451204bc183809421211104c10a204c034007e0e9) (a2bN a2bZ
 (a2bU 0x10c20ecc6aeeb0c80ca8706e2a864248421803421241088a2090489061054007e00a) a2bZ)))
 (a2bU 0xcaa0e2c0cea8ceb0849124e672b028624462134f0c68a4206fe20a69e18d14804dfc40dcbc3229890121482b978645310224290372ed08a642054910ae5da114c804a9220cd43b29a1081be3029a87653420137c603350ce8a62403f890a6a19d14c4087f120cd43b1aa0901a21829a876354102344303350ce6a824047850a6a19cd504088f0a0d4bc321a8900e30c2a97864351021c61838114092210c0c20a4051007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcec806eacad0e48108c4a90ea826446221803441205121090c20a4088851007e00a) a2bZ)
 (a2bU 0xca06ce2ea8c0ca88ce30cae82644a6421821441211108a029405044902a007e00a) a2bZ)
 (a2bU 0x1da1d218c1a15c1951610d9e4e0550c8488426a1d94d084262c40d45bb1a28902af501b897645320173c88336f0c86a043224a066a19d50c04922120c4db3a1a88124c14198a7635412052a1838114052410a0c2094061030807e0e9) (a2bN a2bZ
 (a2bU 0xcae0ac808b0cca8ce6ab0e62468642421809441205120c208905103022c007e00a) a2bZ))
 (a2bU 0x1955c59c194d412189a1cc4a11d048c8d042a5e1950c8420be00dc3b4a1a8092b44418b97635401274260316d2e86a042f50a05e6a18d50085060c0bc4b52a1810b2e1417968a35402173a183441221105090c10a4092048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0cb0a8ec0ce8a4ce691268e846a264221821405203141090c40a1090862007e00a) a2bZ)
 (a2bU 0x4ce02eae6ce0ac8d0a72290ea862486241803421241110a2090489060854007e00a) a2bZ)
 (a2bU 0x99c1c5a1c19510e199d16a6054d054cc88421ea5950c84260c20dbc532298814f7481a78965340218ee882f750c86a0253dcc05ea61950c8063b920bc54b229810c62141879a64352018c4183809405211120c40a2051034007e0e9) (a2bN a2bZ
 (a2bU 0xe4cec860d0e0ca8cb08f084aa826264421821441105090c08a409026102a007e00a) a2bZ))))
 (a2bU 0x10c8aa8ec08aceed0a4808ca730e644626242172f0c6a842065b00ae5e18d50804cb600d4bc31aa108195882a978635420132b10372ed0a8642065110ae5da150c804ca220c5cbb21a9081903028b976435201320603370ce86a24032090a6e19d0d440864120c55cb1aa0901181828ab96354102230303530cea6824028050aa619d4d0408500a0cdbc32a19081390c29b7865432012721834212110c0c40a2091050807e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce4eca0ca8c02e6b02e4708e26a8864421803409221110a409048a06104c007e00a) a2bZ)
 (a2bU 0xf30e70ca0ca8ec420ac8b04c46a8824261841421209090a2091050248434007e00a) a2bZ)
 (a2bU 0x1cd8195011d8a1d8d54e51e5a08d5084c8442a61d950c8424ee00dc4b3aa18812b94418b9763541028bc503370ce6a8420cc090626dd94d040a2f0c0cc5b3a9a108330141798a6543021428183441221111084c20a4090861007e0e9) (a2bN a2bZ
 (a2bU 0x10ca60cf0e90ccea80e86ca868264244a2182141124110894089062050428207e00a) a2bZ))
 (a2bU 0x1c09581d58d9c5419515a04a10dc50d088c4261e9950c409c0440cc3b52a188137f841ba8675340216fcc03536eca68042df5405ee1a950c085b9120bcdc31a290837c18168ba75432103fa1838414212089108a060454029007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x106ceca0ace6ce840ca87064e48a2268421841403205090c08a108a052034007e00a) a2bZ)
 (a2bU 0x2e04cace7080ca8b082f08648a64c26421811405203121088c2094064029007e00a) a2bZ)
 (a2bU 0x195d4e1c19510218d4d609a521c90c8485c42a5e194d08420d420dcc3b1aa10841a441a987643501253860372f0c68a024a70a069e61950c40a350c0d4c339a2881246141b968743510248c183805441211120c20a4091048807e0e9) (a2bN a2bZ
 (a2bU 0xe8c04eed0a80ca8b06c850e6a642268421841405121090c08a108a060234007e00a) a2bZ)))
 (a2bU 0x8c0ca06ed042c90ea6ae330930c646a2484214f0d26a82405fa10a9e1a4d50408bf420dc3cb1aa09017e482b87963541022fc903530eca86420748c0aa61d950c804e9180d4bc31aa090198282a978635410233050372ed068a24066090ae5da0d14408cc120d3cc31a2890198182a79863451023303036f2d06a824066050ade5a0d50408cc0a0d4c3b2a18901790c2a98765431022f2183809411221140c20a108c007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca0cb0aea90ce4f06d2cea68462642281805403241110c10a208c060852007e00a) a2bZ)
 (a2bU 0x124ee6c0ca808ea6d08eaf04686c224a4218114212090c0a2094088460251007e00a) a2bZ)
 (a2bU 0x15a019619d4c15c58921cd86609c490d0c842a1e5914c0866cc40dcbb421a9084d6441a9876543012984603530eca86420b70906de25914c409698c0dc4bb1aa0092f5141a96874352108b4183805409241090c10a2094052007e0e9) (a2bN a2bZ
 (a2bU 0xc4eeca0ce860ca8906aeeb048a62246421811441205082c089408a061032007e00a) a2bZ))
 (a2bU 0x251561d8c1c590c1c8611d994d084d8891442a619d50c408fac20d4c3b1a2900c43481b8967354102868883172ec68a204b3ca066a19d0d408532120c4dbb1aa0812cf18198a674530214c8283805421211108c10a206401c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcb0e0ca6804ec6a270ad068e6428a284c18034092211110c0c04a4092089007e00a) a2bZ)
 (a2bU 0x106ce2c0cf08ec8413024c8a6842a6a4261805421211140c10a028c048832007e00a) a2bZ)
 (a2bU 0xec0ca0904c8ceac50e7062e864a264a21841405203110c08a108a04c032007e00a) (a2bN a2bZ
 (a2bU 0x50eec60c6ea0ca86ae92ea30a86c428241821441211102c0494089060832007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLLRL : E19B.Tree :=
  a2bN a2bTLLRLL (a2bU 0x10c4a0eac28eb06cc0a8310ae48ca6826644212ed5086a42027620a5daa10d48044ec40cb3c51a290809d8429678a34520113b083750ec86a42027180aea1d90d48044e300dc5339a290809c502b8a67345201138a0336f0c86a240268a0a6de190d44084d140cdbb41a289009b2429b7683451021364832f70c86a24026c60a5ee190d44084d8c0cbdb41a289009a14297b683451021342838114212409208c061018807e208) a2bTLLRLR

set_option maxRecDepth 100000 in
private def a2bTLLRRL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce8c0cae6e0ca890c4af0648462462a214112091410a0c40a2091088460207e00a) a2bZ)
 (a2bU 0xaed0ca08ecaeac80ca86d0e68624462241811409221140c20a4088250429007e00a) a2bZ)
 (a2bU 0x189c5c195018d55a0cc5da2509cd14844901e6a1914c48232c80d43cb1aa081205841ab7863541208f0c0352f6ca682411dd205eea5950c40997920c4dd329a010a111417a8b6345012734183821441110a4088861052030407e0e9) (a2bN a2bZ
 (a2bU 0xeae064c0ca8c64eaec70e868624a242818214112090c0a0491052048234007e00a) a2bZ))
 (a2bU 0x1c18c81185de114159c595248e19450c88c41e269914c48169c40c4d3b22988124b841ba876453102546c036f14c68a204789105eea1950c04931920bcdd32a1810ad21818ab764530124e8283811421240a2090860454019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10c2f0c8ececb080ca87306a28a646244218114032210c0c04a4092061050807e00a) a2bZ)
 (a2bU 0xcae8c0d026aec88c6b130e22864a46421809421241090c10a0288454032007e00a) a2bZ)
 (a2bU 0x1181ce15c159158e09e118e0d084c9490442629d950c84271c80dcbc31aa0094b1481a967834501295c88334d0e6a82052b8a066dda0d1440a58920d4bc31a290834b1819a7683541206962838094051110a0c40a106201c007e0e9) (a2bN a2bZ
 (a2bU 0xec48ce0ca80ae6ccb04f0e86a862624421803241111084c40a088a061052007e00a) a2bZ)))
 (a2bU 0xc0ae2eb06c0ca90e872aca68f3082686424421512eca6842054e40aa25d94d0804a9c80d43cb29a1081b8882a8796534201371103750ec86a4206e580aea1d90d4804dcb00dd43b2299080d5442ba8764532011aa883570ec68a4205bc90aae1d8d14804b7920dd4c32a1890119182ba986543102232303530cea682404f850aa619d4d04089f0a0cdbc31aa10814b0c29b786354201296183821441090a1094062050807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc2eace0cac0e8ae470312864486a628421805421241110c02a2094060849007e00a) a2bZ)
 (a2bU 0xec60ac2e90eca0ce2ca88e6c82a4466421821441211088c02a4052030419007e00a) a2bZ)
 (a2bU 0x21944158ddd589e15020499950d08c48d0426e1d914c085b5500d3cb429a100aa5841b9a764530126d8a0372f0c8a6204a55206ae5a114c049aa920bd5cb1a289048418176a9b354102942183811209140c408a061052028407e0e9) (a2bN a2bZ
 (a2bU 0xace06ca04c6eca8ce870ea6426882a4218094052410a0c1094052030229007e00a) a2bZ))
 (a2bU 0x1a5dda095c19501214d4d21a1d09048cc48422699d50c84150c80dcc3b21a810bfe501a867934502174c88334d0e8a6024a80a0669da150c8410c120d43cb1aa010b97181a768935402167a1838414051110a0c109086202c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa84ec81028a0ca88f06cc2462c6e64a4218034052410a0c0894089061032007e00a) a2bZ)
 (a2bU 0xc0ec42e0a6caec6d29030a48a284686421803441205121090c2094061028807e00a) a2bZ)
 (a2bU 0x195c195521d815d91e4d20a6188d08c4c8442a61d8d5080604c40dcc33a9a010c094419b8763451207ea503570ce86a420fd4906a25d914c40a458c0dc4b3aa180948b141a98764532106861838114412050a0c20a0894061007e0e9) (a2bN a2bZ
 (a2bU 0xe6c06ce4d0ea406aeca8e8caa824286421821441209090c02a045103401a007e00a) a2bZ))))
 (a2bU 0xc20ac6e712ea84ed08a108ecd282686a4422134f0c8a62405ea80a69e1914c408bd500dc4bb1aa090094502b8976354102128a034ed1268a24054110a9da24d14408a8220cd3c32a18901772829a7865431022ee503350cea862403e890a6a19d50c4087d120d3c4b1a2890155182a78963451022aa303512ec8a624037050aa25d914c4086e0a0cc353aa18900860c2986a754310210c183841221109090c2091064007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xec80c40ca86d0ae8d30f0e4aa2466824218112031410a0c08a208c061050407e00a) a2bZ)
 (a2bU 0xca0e4082ecaec4c70af0e262684a68421811409221140c20a4088249030407e00a) a2bZ)
 (a2bU 0x19c5c1951961cc191521c4a248dcd094844c22a5d94d00496b420cc53b29a100c96501a9876435120890902f530c86a240a3ca066a19d0d44810a920cc5b39aa100b95141a987635421070c183809421205110c408a061034007e0e9) (a2bN a2bZ
 (a2bU 0x8e06cb072ce08ae64c8af04c42c6a82421803409221105090c20a106401c007e00a) a2bZ))
 (a2bU 0x1c194c1a09c1d5199511ce1615890844cc84262d9d0d4841aec80cd3b421a900b5c841b8a765430216b6a0372f0ca86024d69206ade18d14409ac940cdc339aa100b4a24169a8b3541203ec183811409140c208c061032028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2ae6ca90e60ca8ce690e7028c6424a421821405241082c0894089061032007e00a) a2bZ)
 (a2bU 0x2e4ec60ca6e0ca86ea5308eaa86c284421821411241102c0894089062030407e00a) a2bZ)
 (a2bU 0x1d5819501589dda1152158e60dc90c84c8442a25d90d484277600dc4bb2a18902b54419b8764351207e4503172ec68a240f0490626dd94d00863e0c0cc5b3a9a100b671417a8965340214661834412051110a0c20a4090861007e0e9) (a2bN a2bZ
 (a2bU 0xca04c6c8ea06ced0e690ea46842a284218212091050c0c40a0289061052007e00a) a2bZ)))
 (a2bU 0xd2ae250ea80ec866042f28f0aca8646482ca21512eca8642022a20aa25d950c80445440d44b3aa190808a842a8967543201115083730eca8642022920ae61d950c80445240dcc33aa190808a442b9867543201114883374eca86420228a0a6e9d950c80445140cdd33aa190808a2429ba67543201114483156eca8642022860a2add950c804450c0c55b3aa190808a1428ab67543201114283811421240c40a2061018807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc4e0cb0a8ce090ac8c72e470862a264421803409241120c20a1094060419007e00a) a2bZ)
 (a2bU 0x8ae028e90ac0ca8d0e6312e6c26464a421805441221110c10a029404a028807e00a) a2bZ)
 (a2bU 0x21894619c11d5819d1d8d165a08d04d4c8842a1e5950c8426ac40dc53b29a010ad5501a986754302183e882f730ca86025120a062e59d0d404936120c4d339a28903d61419a876345120864183809405221090c4092061034007e0e9) (a2bN a2bZ
 (a2bU 0x104cec80ad068eac10ce4ca86a862246421805411241120c40a109084a028207e00a) a2bZ))
 (a2bU 0x159c191419511960dd61d88a1cc8c504c842a25d950c8061d480dcbc31aa00938f601a976854301286e88316f2c86a2050c0a0625e9914c481720c0c4bb5229810a02141796a854312067a1838054411110a0a4092061048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x108ce6c0ae6ccea81086eca86a264842421803405211140c10a089204a02c007e00a) a2bZ)
 (a2bU 0xe8ca80ae40eacaec8ca8e842466c264218054110c0a108a060852034018207e00a) a2bZ)
 (a2bU 0xeca0ae4ccea870ec0ca90a4e648228264180542124108892089060254031007e00a) (a2bN a2bZ
 (a2bU 0x2e0c4ac8e700ca8ae9030e648a64c264218114052031410a0c4092060829007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLLRRR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcae0ae4ceca870ce0ca90e4a26846842218054092411209108a06104c030207e00a) a2bZ)
 (a2bU 0xec2108c46f0ced0a0c2ac4a8a846264281841421209090a2090251048434007e00a) a2bZ)
 (a2bU 0x49dc190dcd618195120d4a25d9550d848842a619d14c841a6c20dc4bb2a190848b501a87963451027ca902f530c68a02518ca062a5d8d5048105920cc5b3a9a0812c01418a7964351204b4183811441205120c208c061030807e0e9) (a2bN a2bZ
 (a2bU 0xc6e0c8a0ca84ecaca8ee730428a6264218094052410a094089061052030207e00a) a2bZ))
 (a2bU 0x219441d8d551d9d16020591914d08c48c8426e1d94d00857fd00d3cb42a1900a80841b9a763450125fca0374ed08a6024bf5106ae6194d004919940bd5c31a2810af818176a9b3541025f8183821209140c409106104a028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe0caad0e88f04ac0f0628650846ca642218054092031110a0c2094089064007e00a) a2bZ)
 (a2bU 0xc2e4e8e0c6a08ea2ca92b06ea8642c6421841421211102c04a0892064019007e00a) a2bZ)
 (a2bU 0x19ce21d51215cde194161d9950d048c48842e61d90d4481b3e00cdc339a2908367a01b8a694351027928831752c68a024f24a0662dd8d50409998c0c4db3a9a009333141987ba4532105f81832111210c0c10a4090862048407e0e9) (a2bN a2bZ
 (a2bU 0xac0c8aeeac8a0ec6ec9086a6284244621821409241084a109406025101a007e00a) a2bZ)))
 (a2bU 0xcae0a2c0eca8b0ce8692d0432ac6484626421152cea8642072240a2a59d50c804e4480dcc3b2a1908162482b98765432012c4903730ce8a642065d10ae619d14c804cba20cd43b2298901ac2829a876453102358503350cea862406f090a6a19d50c408de120cc53b21a89017618298a764351022ec303314ce86a2406ac50a6299d0d4408d58a0cd433a1a89009c0c29a8674351021381838114091410a0c20a4061007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x1060ca048ceace88ead2d06e8a42642261811421209140c4092088261030407e00a) a2bZ)
 (a2bU 0xc50e08c40ca8ac6e90ed0ae6a682264241841411221108a0492054048229007e00a) a2bZ)
 (a2bU 0x1d8c19501099cdd1619a25d614c94490c8442a619d4d080667600d43b49a28812b54419a87634521075660336f0c86a042f00a05ea618d14841400c0bd4b41a290839b1417a698345120792183421209105090c10a409204c007e0e9) (a2bN a2bZ
 (a2bU 0xc4eeca0ca8026ecae906f04c26a88464218054112210c0a1092088860254007e00a) a2bZ))
 (a2bU 0x2059c1950d219c1950d961c61cd4d50848842a61d8d1484145480dc4bb1a2809424501a867934501284688316d2e86a024990a06699e10d40490f120c53cb1aa010c1d181896a7534021842183841421111084c109206082c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2ea8e0c8a08ec6ad06524d02c4a86642218034052111210c0c20a0891064007e00a) a2bZ)
 (a2bU 0xec204c0ca86f0accb0e9042aa8466284218052111210c0c10a088a060254007e00a) a2bZ)
 (a2bU 0x195c1954a1d815d90c5e629e250450c8c9042a25d94d080641c20dcc3b1aa100c834419b8765341029ea503530ec6a8420a70906a2dd8d5040a7a8c0dc4bb29a10829c141a98765432018d4183805411221140c40a1092060807e0e9) (a2bN a2bZ
 (a2bU 0xe60ca04ec8f06aaec66c9308a42642281841411209104c2090289064032007e00a) a2bZ))))
 (a2bU 0xc4eaeb06c0ca8a9270ef3087072c486224421512eca6842069640aa25d94d0804d2c80d43cb21a908155882a87964352012ab103750eca684206a980aea1d94d0804d5300dd43b2299080fa442ba8764532011f4883570ec68a42057490aae1d8d14804ae920dd4c32a1890107182ba98654310220e303712ce86a24060450ae259d0d4408c08a0cdbc32299081450c29b78645320128a183821441090a4091062050807e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xecb2c40cea20ca8708ce30e4264886a4218054091410a0c40a0289061032007e00a) a2bZ)
 (a2bU 0xeca0ca6ea50ece8c0ca90ea642688264218054092410a0c4092051030229007e00a) a2bZ)
 (a2bU 0x1c11840d94159d19d4d204ddce18c94508842e619d50c84253e00bc4b522988134b841b98a6543012696903156ce86a2412b8c066dda8d500851d920c3dd329a100a3b181a8b76354210954183421209140c04a408a051029007e0e9) (a2bN a2bZ
 (a2bU 0xc2eeac0ca8086ecb08e70ec286a42464218114092410a0a2094088460251007e00a) a2bZ))
 (a2bU 0x85c1950190d9214dde0c54d608d518488422a59cd50805da480cd3b4229908285601b976854310275688334f0c6a8204ee4a06a1e5950c481030c0cd3b421a810af91418a697435021468183821441111084a0894062049007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaec0cae0a8d0c86850f2e6c484266422a1803405209110c20a4089054032007e00a) a2bZ)
 (a2bU 0xc8cee0c6a0d0ea4ad08508e6a862446221841405221103090c2091088864007e00a) a2bZ)
 (a2bU 0x215819559e0805a1d15d18e248dc4c910c842a5e18d504826cc40dcbb429a1084cf441a98763450129b4603530eca86420e30906e61d8d50805fd0c0dc4bb2a18092f3141a96874352109241838054092110c0c10a2094052007e0e9) (a2bN a2bZ
 (a2bU 0xec60e48ca0c4ec8f0ca906a8a824266421841421209090c10a045403021a007e00a) a2bZ)))
 (a2bU 0x214c81d1595d851d942049d950c5188cc842629d950c08516480cd3b42a188120d841ba876453201458c036f4d08a6024835105ee2990d440908940cc5d31a2809211181698ab5432103da183811441120a2094061048828407e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa2e08ae8b0cec6a0ca9302c6c684264421809411241104c4092089062030207e00a) a2bZ)
 (a2bU 0xeac04e2690c2e0e6aca8e8ca8426ac64218094052210c0c20a1051034018207e00a) a2bZ)
 (a2bU 0x19c5e19c195102158c9861e610d50c9484c42a5e1950c0856f420dcc3b2a1900ade441a987645301288860352f0ca86025110a069e61950c841660c0d4c3b2a1890423141a9786453120846183811409221140c04a4092049007e0e9) (a2bN a2bZ
 (a2bU 0xe4ec60ca8ae306d068e270426c884a4218034212050c0a2094089061050807e00a) a2bZ))
 (a2bU 0x1c551d9c19510218d58861e1cc8c95084c42a5e1950c84228600dc3b4aa1810c4e4418a9763540124f860316d2e86a204f58a05e269950c4810f8c0bd4b41a2810be31417a69843502149e183441221111084c08a4092049007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe2cace0ca0c8e64ace75128246a8826421805409211140c02a4092062051007e00a) a2bZ)
 (a2bU 0xb0e62ee084c0ca8ce502f0a8c264a486218054212110c0c10a0292054028807e00a) a2bZ)
 (a2bU 0xec6a02ace6d0a0ca8ec8e6c42886244a1809103090c20a406044c03101a007e00a) (a2bN a2bZ
 (a2bU 0xb02ec60ca80862c6e90cd0ae86e4a42421811441221088a409048a060251007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLLRR : E19B.Tree :=
  a2bN a2bTLLRRL (a2bU 0xa0e2c0ea900b0c490ce6d0ea32704868424621314ec6a842047a40a629d8d508048f480cd43b1a29080bd8429a87634520117b08370f2ca8642047120ae1e5950c8048e240dcbc329a10807c442b97865342010f8883374ec68a240474c0a6e9d8d144088e980cdc33a1a8900c72429b86743510218e48372f0c8a62403d460ae5e1914c4087a8c0d5bc31a29080df0c2ab7863452011be183811421140c40a2050829007e208) a2bTLLRRR

set_option maxRecDepth 100000 in
private def a2bTLLR : E19B.Tree :=
  a2bN a2bTLLRL (a2bU 0x5d95c1950161a49da150dd0e1a9650c8d084842a1e5950c84037c42543cb2a189006f882a87965431020df1034f12c68a4200f61129e258d144801ec2153c4b1a288103d841b89764532100dea09712ec8a62401bd40ae25d914c40837a80dbcc321a90803d444b798643512007a8856f30c86a2040f5106a6dd8d148403718254dbb1a289006e302a9b763451020dc60312f6c86a4201b8a1225ed90d44803714144bdb21a88106e281a9876543210082489530eca8624010490aa61d950c40820920d3cc329a108020144a79865341200402854f30ca68204080506de258d50840100625bc4b1aa0900200c2b7896354102040183811421240c4092031007e367) a2bTLLRR

set_option maxRecDepth 100000 in
private def a2bTLL : E19B.Tree :=
  a2bN a2bTLLL (a2bU 0x21c11459c0d94815a0c559d20e0d92091c8d048429da60d148402a60253b4c1a2890054c02a76983451020a9802f72d0a684200ca811ee5a14d0480195013dcb429a081032a0179b86354210065208f370c6a82400ca409e6e18d5040819480d345ca9a108032484a68b95341200649054d172a682040c9206a1a6cd50840192225434d9aa090032442a869b3541020648833714ca86420150a126e29950c4802a1414dc532a18810542818a67b45321006448914cf68a62400c890a299ed14c40819120c355baa190803218486ab75431200643050d56ea862040c860662da914c8402a0a24c5b522989005414298b6a4531020a82831210c0c20a4061019007e367) a2bTLLR

set_option maxRecDepth 100000 in
private def a2bTLRLLL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce86e0ca806ce4870cb02e4684a4a2c21405221141090c08a409108a060207e00a) a2bZ)
 (a2bU 0x102e068c06ce2ca88ec70aeca86442a4218414112090a0c029105203042c007e00a) a2bZ)
 (a2bU 0x19019c5965ce01605c9e118e18914904cc842a61d950c04a2ab00d343ca29881450441a897654301258460350f2c8a60250e4a069a25d14c049138c0d34bc2a180926e141a679845301284a1838054092111410a0a4092049007e0e9) (a2bN a2bZ
 (a2bU 0x10cac2e0e8c6ace810e288ca68246a64421811421209140c04a208c051028207e00a) a2bZ))
 (a2bU 0x1c4915e0dc1950218d4e19061c998d5048842a61d8d1484161480d4c3b2a18092c1501a967854321051a88336f0ca6804295ca0629da4d14084f2920c53cb1aa0902bf181796a83450214b61838054411110a0c109206082c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0c804aecacf088c70f126eaa864264221821411203141084c40a0891062007e00a) a2bZ)
 (a2bU 0xaec0ca8f0c60ce48d06f08a48426264a218114052030c0c08a209406101a007e00a) a2bZ)
 (a2bU 0x15cd821895d591195c219c9950d048c48c426299d14c085b5c80d4bc329a081356881ba8764532016d6c036f2d0a68024d59105ee5a0d14805b8120d4dc31a2810b70181798ba45321096a1838114210c0a2094061050828407e0e9) (a2bN a2bZ
 (a2bU 0x10caed0a60eac80a8c8aeca868624244621821441209104c108c062031018207e00a) a2bZ)))
 (a2bU 0xa124e0ae6ce0ca86d08a8ed0730ec48624224130f4c6a84204aa20a61e98d5080495440cd3c31a29080c28429a786345201185083714eca684204a940ae29d94d080495280dd43b21a9080c2442ba876435201184883370ec86a240538c0a6e1d90d4408a7180d5bc31a289014e282ab78634510229c503734ec6a842048c50ae69d8d50804918a0c4bd329a1081230c2897a6534201246183811421240c4092048831007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8a06c260ae2d0e88f04ce70aeca6284421803405209121090c10a204c034007e00a) a2bZ)
 (a2bU 0xe6c0ca0ca8ec306b08c706e22a486844218052111210c0c40a2088860251007e00a) a2bZ)
 (a2bU 0x1c18c41950119d5c9216058a1cd89504c8c42a25d94d048147600bd4b429a0813ce841b8a765430214d0a0356f2c6a84028dca06adda0d504092f920bcdd3229810c561816789b534021608183409241110c109408a062028407e0e9) (a2bN a2bZ
 (a2bU 0xeceac0ca90c28e8ae6cf06a86a4624421811409221102a409048a06104c007e00a) a2bZ))
 (a2bU 0x159c18d41950d59d219611d21cd0c4848842a25d94d0841e3c80cd43b22990834f601b976853401278a88334f0c6a8024ef4a06a5e1950c085780c0c4bb52a1810a09141a8679543021688183821441105090a1094062048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0e8260a2ec84aecae953046a86424c621811421209105082c40a2051034007e00a) a2bZ)
 (a2bU 0xeac04aeb0260ca8d04a290e62864c684218054411110a0c10a089206022c007e00a) a2bZ)
 (a2bU 0x11818dd40e1895d911961e61c8c94c5044826a19d4d040a70c20d3cc31aa0094e5481b986734510263a883174ec6a8403334c066a1d8d1484153940cc533a29900ac61419a87634512047a183809421205110c10a204c034007e0e9) (a2bN a2bZ
 (a2bU 0xceaeca0ae8c0ca8f0a8690c68264642421811441221082c089408a061030407e00a) a2bZ))))
 (a2bU 0xe0ca8d08b0aec6aec5020e82c852704622648172f0ca684204d700ae5e194d08049ae00d4c3b2a1908130902a987654320126120372d0e86a4204d110ae5a1d0d48049a220c5bcb29a1081082828b79653420121050356f0ca864202dc90aade1950c8045b920c5cd31a29081061828b9a634520120c303730eca684202c850ae61d94d0804590a0dd3c329a1080760c2ba7865342010ec1834211110c0c08a2094061007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10ac0eca8c64e80ec50eaca86482662a241821411241108a109046204821c007e00a) a2bZ)
 (a2bU 0xc80ca0b02c8ecad062ee708264a864421811405209140c20a408825102a007e00a) a2bZ)
 (a2bU 0x19c615c119d4c1d159c9a12560490c9484c42a5a1d50c48209c20dcc3b29a10848d501a97864531028fc50334ed086a204f44906a5e190d4085f20c0dc4b3a29900c2b141b9687453021456183811441209120c049408a061007e0e9) (a2bN a2bZ
 (a2bU 0xc6e0c8a0ca8c8e4ae8c470e42a86264218094052410a094089062051030207e00a) a2bZ))
 (a2bU 0x115a021949d8d55d1818a1d194c4c90c84422e5d8d500857ad00cbc5329a081311881a9b67453021630a0374ed06a82049fd1066e9a0d1404983120bcdd32a1810a63181968ab45312062e183809241090c1092062054028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xacf08e0ca890ca08ceaecea84262664421803409140a048a06104c032019007e00a) a2bZ)
 (a2bU 0xc0f0490ae8caec60ce68c904a284662421803405241121090c2094061028807e00a) a2bZ)
 (a2bU 0x1461ce15814d1c1951d1a0e6118518c8488425e298d1480675440d44bb2a190848a501a897645302167688336f0c6a8204f6ca066a19d4d0841d9120c4d339aa100c271419a8763451207781838114212050c0c4092060831007e0e9) (a2bN a2bZ
 (a2bU 0xb00cac0ae88eacaf0870e6c8264642421811409221082c409048a061034007e00a) a2bZ)))
 (a2bU 0xcacea6e070a2cc0a502a906f30e8486424821530eca8642073f00aa61d950c804e7e00d3c34aa19081ce442a786954320139c883530eca86240448c0aa61d950c40889180d43cb1aa090112282a8796354102224503530ec86a24035890aa61d90d44086b120d3cc321a890112182a79864351022243034f30c6a824035850a9e618d504086b0a0d43cb2a18900d60c2a87965431021ac183411221141088c20a4091007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaec0cac4eb00ce6aa8f270e88246624821811409203140c04a4092062019007e00a) a2bZ)
 (a2bU 0x82f0ac60a2e0ce86eca906ea6ca4824421811441221108c20a4088460219007e00a) a2bZ)
 (a2bU 0x1d8811949921c15d91e0d58ca5214d04c8442a61d90d48066a600d4c3b1a2810c0b4418b796435102554503172ec86a2412ac905e6e190d440a5d8c0c4dbb2a190828c1417a8964531206161834412051110a0c10a2094060807e0e9) (a2bN a2bZ
 (a2bU 0xcf20ca06eac6d0eaea90b0e862848244218114052210c0c40a0892060219007e00a) a2bZ))
 (a2bU 0x2099519e00c5dc1950ce19505e08d054489822a59cd50805f5c80dd4339aa010c2c601a876945310285088336f0c6a82410aca0625e994d04810e0c0c53b4a9a0901f1141796a85341207521838054411110a0a0894062049007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8af068806ce0ce870aed08caca624244218114052031090a0c209406102c007e00a) a2bZ)
 (a2bU 0xc0acc06ea28f304b06ed0c4e28a4646821803405241121090c10a2094048807e00a) a2bZ)
 (a2bU 0xca0e40c2aeaec4902e66f0a286468c4218114412090a0c04a2094051028207e00a) (a2bN a2bZ
 (a2bU 0x2ecec40ca808e6cce8724b0e864aa26241841421211102a2090489060854007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLRLLR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcce8e0ca80e70a4b08c6904ca684242621803405221141090c1092088864007e00a) a2bZ)
 (a2bU 0xe8c10c248f0caa4e02a68ca6a264684c21809421241084c1092054031028207e00a) a2bZ)
 (a2bU 0x19419d4c15c58dd891e0c658a1d0c4885142a619d50c841d2420d44bb22990847e501a89764352017c2902f712ca68025184a066a1d914c08514920c4d339aa100bd014198a76435021752183811421241104c408a060831007e0e9) (a2bN a2bZ
 (a2bU 0xace06ca04ce6ca8c86f0e6a426882a4218094052410a0c1094052031028207e00a) a2bZ))
 (a2bU 0x1581d204dd9595c52021d0a1890904cd48422a59d4d008559c80dd433a9a100adc601a876934510256288316d2e86a042b68a0669e18d144813f8c0d4bb41aa0901e2141a96873542104de183809421105090a409206104c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x420c88ea6a0ec2d086f0ae4ac86642421803409221090a409048a061054007e00a) a2bZ)
 (a2bU 0xeca0ace490eca0aecca8ec8484262664218114212090c0c02a2051034018407e00a) a2bZ)
 (a2bU 0x85c1951d4da1218ce1055a1e48d15884482a619d50c841da420dc4bb2a18904e6501a7896534102556902f712c86a205198a066a1d914c0857d120cc5339a29083c0141a7986534120468183811405241120c408a060831007e0e9) (a2bN a2bZ
 (a2bU 0xeb00a8e0ca8d0a6a490f068cc682246421805411241108c40a029204a029007e00a) a2bZ)))
 (a2bU 0xe630c80ce40ca8ad06ee6d2313084aa8462421350cea862406fa80a6a19d50c408df500cd4339a29081328429a867345201265083712ec86a42033520ae25d90d480466a40dc4b3a1a908111442b8967435201222883172eca862403f0a0a2e5d950c4087e140cd5bb1aa10811d1829ab7635420123a303316ce8a624042450a62d9d14c408848a0c5cb3aa19080e00c28b9675432011c0183821211140c10a406084a007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xecca0c84ee0ca4b0c86702ea648682421441221111082c08a409048a061007e00a) a2bZ)
 (a2bU 0x10c40ec2aace6c0e4290eca8682a6648421841411221108a109046024a01c007e00a) a2bZ)
 (a2bU 0x121d66141cc98da491da1d10e14c549048429da610d44815bc40dbc34a29908402441b987654312047260370d2ea86240feca06a19e550c8419d920dbc4b2a1890399181b68794352107fa283811441221088c20a0494019007e0e9) (a2bN a2bZ
 (a2bU 0xe4c0cae08ca86ecd30a4b08682a6624421803409221104c409108a06102c007e00a) a2bZ))
 (a2bU 0x19420c0991d159ce0e1d5a619d10c8548442a619cd1448208420dc4bb1aa100c0d501a97865430217d8503750ec86a024d3c9069e2594d0049f98c0dc4b3aa180939e141b97864531203f2183811409221140c409048a061007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcacee0c8a0c86e90ac524f0684a62642218034052111210c0c40a0891062007e00a) a2bZ)
 (a2bU 0xec8a8ed00ce260ce2ca8f06a2a644684218214052090c0c1094062030219007e00a) a2bZ)
 (a2bU 0x1958de1c19500e190918e1de60950d4848442a5e18d1404a68a40d4bc32298094114419a8764351029a2603350eca86205044906a61d950c40a620c0cd43b1aa08136f141a97865340126de183809405221141090c10a4052007e0e9) (a2bN a2bZ
 (a2bU 0x10c4aec08ee0ca6890c6af04c8a26624421821441105090c02a089406104a007e00a) a2bZ))))
 (a2bU 0x100c4ae0ca80ca8668b2ceb30e50e6c68224421350eca684202be80a6a1d94d080457d00d44bb29a108188902a897653420131120374f0c86a24061d80ae9e190d4408c3b00dc3cb21a908186482b879643520130c90330ed486a24056090a61da90d4408ac120c3dd321a8900a218287ba64351021443030f6d46a82402b850a1eda8d50408570a0dbb54a298901850c2b76a945310230a183841121090a2088861054007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xec4eca0ca8c062eb02e4d08626a8864421803441221110a409048a061048807e00a) a2bZ)
 (a2bU 0xeae08ac0eac8ca6ae8cd0862486642421809405221140c208905103022c007e00a) a2bZ)
 (a2bU 0x1d841951a1d14090e1d5c58e6118950cc4842a59e14d08064de00d43b49a280944e4419a87643501271660316d2e6a802507ca05ea618d50480f58c0bd4b41aa0903721417a6983451207b2183409211121084c10a209404c007e0e9) (a2bN a2bZ
 (a2bU 0xc2e6c0ca8690cec82f10e6a86a42a4421811441221108a409048a060249007e00a) a2bZ))
 (a2bU 0x2159c1591da0d41950d1618a095c90c44c842a619d0d4805b7480dc4bb21a900b66501a96874532106d490336d0e6a80247e4a0669da0d14049b1120c4bb521a810a951417968a53402146c1838054411110a0c108c062030807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10eccea0ec848cea1064e8ca68642264a21803411209120c04a208c054029007e00a) a2bZ)
 (a2bU 0xc40cae08ac68ced0a48a90e86a2264421805441221082c089108a061034007e00a) a2bZ)
 (a2bU 0x10548e1c0c5da1da559d0e6195194c904842a259d4d080595c20dcc3b1a2810bf0481b89673452016be883370ec68a420a6ca066e1d914c4811e120c4dbb1a2900aa318198a7643502153c283805411209120c20a106401c007e0e9) (a2bN a2bZ
 (a2bU 0x10cae2c0c6e8e6ca102a6ca866284a48421811421205140c40a0892049028207e00a) a2bZ)))
 (a2bU 0xca6250e4ea9008e6cd2b0e91526a48642ca21530cea8624025a10aa619d50c4084b420d4c3b2299081da482a98764532013b4903530ec8a64206b910aa61d914c804d7220cd43b1aa1081da2829a8763542013b4503350ec6a84206b890a6a1d8d50804d7120cc53b29a1081da18298a765342013b4303314eca684206b850a629d94d0804d70a0d4c3b2a189008a0c2a9876543102114183811441221108c20a4061007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4ec0caed08608ecb08c72af08a26264421803441209120c20a1094060419007e00a) a2bZ)
 (a2bU 0xe6c06c2ece2b00ea6ca908caa824486421841421209090c02a045103401a007e00a) a2bZ)
 (a2bU 0x158194151a0ddd89612118e1d49084c4c8429a25d0d404a6c440db3c4a1a900c11441b89763452106ca60370d2e8a6420db4a06e19e50d48416d920db44b9aa1082ad181b68794532104822838054092410a0c20a1094019007e0e9) (a2bN a2bZ
 (a2bU 0xec8ca90e0ec2a06e2ca890c626a4468421821405241088c1094062030219007e00a) a2bZ))
 (a2bU 0x184211598dd5d1618c189521c4890d44c842629d950c84220c80d4b3c21a900c40601a879634510287890314ed26a80250f0906a5e18d14841020c0cd3b41aa090204141a9687354210836183805409121090a108c062054007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10aeeac0caad062e102c8ea862846684421803409211140c04a208c052049007e00a) a2bZ)
 (a2bU 0xaed0ae0e8ca8eca0d0e68ca682646424218054112410a0c20a1090854028207e00a) a2bZ)
 (a2bU 0x2ee0c6a08e2aca8cae870e48c6a4264218414112090a0c209105023042c007e00a) (a2bN a2bZ
 (a2bU 0xd0a0cae0a8c4aceb0c66f3088462642281841409211104c2090289064032007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLRLL : E19B.Tree :=
  a2bN a2bTLRLLL (a2bU 0x1e1504195201145c9851e555d0e1cea4998c8c842a61d950c8403a60254c3b2a1890074c02a98765431020e9803512eca86420186112a25d950c48030c21544bb2a1881061841b87964532100c288970f2c8a624018510ae1e5914c40830a20d4c3b29a10806c304a98765341200d8605530eca682041b0c06a1e58d1484036142543cb1a289006c282a87963451020d8503530ec8a6420110912a61d914c4802212154c3b229881044241a79864532100d83094f30c8a62401b060a9e61914c408360c0d3cc31a2908044144a79863451200882854f30c68a204110506a1e594d084022062543cb29a0900440c2a8796534102088183421211140c40a2091007e367) a2bTLRLLR

set_option maxRecDepth 100000 in
private def a2bTLRLRL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe0ca04c8ec90eaea70926b0c8a642642218214112031050c0c40a0891062007e00a) a2bZ)
 (a2bU 0xca10a8cc0a6eea8ae8cec862864462421811441221088c029045203102c007e00a) a2bZ)
 (a2bU 0x1940d5d815d919d0de1909248e10c84845422a5d94d0805ec420dc4bb1a2900c72501a98764351207b6902f512c86a403184a066e19d0d440903920cc5339aa100b93141a9876354120702183811421205108c408a061034007e0e9) (a2bN a2bZ
 (a2bU 0xcae042c0ca8eac8c8af028482466a642182144120508894089061052030207e00a) a2bZ))
 (a2bU 0x19509c600d5c5d20da614da615cd04994842a619d50c804f3420d4c3b229810acc481b89675430124c2883350ec8a6042b3ca062e5d8d5084132120cc53b2a1810acf18189b765342104c8283811441221104c20a4060819007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x82eec80e68a0ca8a8cf2c306ac64264421809411205140c4092089062030207e00a) a2bZ)
 (a2bU 0x500ca0c88d0a6ea70ed08e48a26642241841421105090c02a2088864051007e00a) a2bZ)
 (a2bU 0x1c11840d941d950dd599520e051cc94508842e61d90d484271600bc54b29a100b4b881ba869534021696883156ec8a6241388c06ade5950c085a5940c3db4aa1900b4b141a86b945301295e183441209090c04a409104a032007e0e9) (a2bN a2bZ
 (a2bU 0x10e286e0ec84e1062a70cca86a6842c4a21805441221110c10a088c06021a007e00a) a2bZ)))
 (a2bU 0xca0ae2c0c90ea2a50ce8f0872c70e8624462150ed2a8624040610aa1da550c40880c20dbc4b29a0901b6482b789653410236c903712ec8a62406d510ae25d914c408daa20d44bb22989010a302a897645310221460352f0ca86240230a0aa5e1950c40846140d4bb41a2890081242a97683451021024834f30c8a62403e460a9e61914c4087c8c0d34bc29a0900f7142a69785341021ee283809411241120c40a2019007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xec0ca08caeaec2c62f30e46826a642481805421209140c4090289061032007e00a) a2bZ)
 (a2bU 0x104c0e6cab0e880ec4ed0ca8682a6246421821441211108a029406044901a007e00a) a2bZ)
 (a2bU 0x9d9c19514d9e0190d0da1e5e194d14484482a619d50c84121c20dc4bb29a1084c2501a87964351027f4902f512c86a402a6ca062a5d950c48177920c4db39a2900c8f1417a8965430216c0183805411221140c408a060831007e0e9) (a2bN a2bZ
 (a2bU 0x10caead060eca804ace4cca868426246821821405241108c108c062031018207e00a) a2bZ))
 (a2bU 0x1945dc18d5d94815c59950a520d0c8490c426a1d914c409f8500cbc532a18811fa841b87a64532107f4903730ec8a6024fe51066ea1950c08586920c4dd3229810bf81819ab76354021740283841221108c20a1060454019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x620ca08ea4c84eb0ce6f0828ca4264621803405211140c10a088a04c032007e00a) a2bZ)
 (a2bU 0xec20ec6ad00ac2ed048b290ea864862421805409221082a409108a061054007e00a) a2bZ)
 (a2bU 0x1964d9c159d1da10c818d221c90d0d4848442a5e18d1440a04a40d4bc32298094184419a876435012812603350eca86205060906a61d950c40a778c0cd43b1a288134d141a978643501269a183821441209105090c10a4052007e0e9) (a2bN a2bZ
 (a2bU 0xae10a8ce28cc0e26ea8ca86268446a421821409241084a1094060252019007e00a) a2bZ))))
 (a2bU 0xe0c4a0ca80aec2ad0e86922ed2650e82664241730eca684205cf00ae61d94d0804b9e00d4c33a2990816e842a98674532012dd08372f0c68a4205c920ae5e18d14804b9240d5cbb2a190814f302ab97654320129e603570cea8642024490aae19d50c80448920bd4c329a10808b1827a986534201116303750eca6842028450aea1d94d0804508a0dd3c329a1081540c2ba7865342012a8183421211140c08a408a051007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x102cc90ea0ec860e24ec4ca86648a24a621809421241104c4089061032018207e00a) a2bZ)
 (a2bU 0xca0c80702cc8ae90caf0ae22864a46421841411221108c20a028844c031007e00a) a2bZ)
 (a2bU 0x1c19501951d5d8c1915d49a50e08c848450c226dd8d504824a480cc3db29a090494881ba9865431208d4c036f12ca68204821105ee618d5040904120cd5c321a80933f141a98b634501267e183841421088a1092064051030407e0e9) (a2bN a2bZ
 (a2bU 0x8406c0ae8c6ea4d0a8f08e6a6c2284421803409221140c04a408a051029007e00a) a2bZ))
 (a2bU 0x1c190419501e0c9961d461ce109948c4c9042e61d8d5084196600bc54b29a100b21881ba869543021642883156ce6a8240cb0c06adda54d008590920c3dcb2a1900b2118189a763541205c4183441209090c04a409205102a007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xace0e28aa90c50ce0ca90e2842866c4621805409241120a108a05104c030207e00a) a2bZ)
 (a2bU 0xeca90ace04eac0ad0ca8ace848262664218094212050c0c4092061030219007e00a) a2bZ)
 (a2bU 0x18819410a1d5959ca120d9e11cd0c544c84299e610d408676c40dc33caa1900c54441b987635421071260370d2e68a420d6ca06e19e50d4841bc920db44ba1a9082b0181b78694352104da2838054412090a0c20a1094019007e0e9) (a2bN a2bZ
 (a2bU 0x10c4af0c602ecc02e4e8aca8628a6846421821441211108a0294062049018407e00a) a2bZ)))
 (a2bU 0x6d032ae80c84ee06ca8b062d2f0a4a8464221530eca8624074b00aa61d950c408e9600d44b39aa108092842a8967354201125083730ec6a842024920ae61d8d5080449240cdd3b2a19081932829ba76543201326503174cea6842064c90a2e99d4d0804c9920cd5bb29a1081931829ab76534201326303156cea8642064c50a2ad9d50c804c98a0d4c3b2a19080830c2a9876543201106183411221140c20a108c060807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe28c68e0ca60a462ca928704a4c62e4821803405211120c08a2094064019007e00a) a2bZ)
 (a2bU 0xca0c408c8e306ccf0a7028486422a64a1821441209104c02a408905104a007e00a) a2bZ)
 (a2bU 0x189c5c194c0d85d95161d19e0c914c850841e2a5950c40933440c3d34a29881266841b8a7635421087ea0372ed468a0429511062e99d4d08421f980cdbd321a810a54281986ba5430215c4183821441208c049104903202c007e0e9) (a2bN a2bZ
 (a2bU 0x10aeeca0caac30e81026ce6a82648864421805409211140c10a208c052048207e00a) a2bZ))
 (a2bU 0x1c190c18e08409d9950e119e11d454914c8426299cd1484219c80d43cb2a1900c32881a8b6753421072aa0374ed086a204b45106ae5d8d1440924140c5cb3a9a009345241a698b3450213fa1838094210c0c4091061032028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xec8e04caee08cab0c86e9270a864264221805403221141090c40a1092060807e00a) a2bZ)
 (a2bU 0xe4e06ca0ca8eca8c90e7084862a4242618214112090c0a4091052048230407e00a) a2bZ)
 (a2bU 0x42e0ac606e28ca88ec6d0e48c6a42a4218414112090a0c2091050234028407e00a) (a2bN a2bZ
 (a2bU 0xec0cae0ac8690cc84b108ae86a2264421805409241082c409108a061032007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLRLRR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcc9040ace0f0a68b08ed0c86a846262421803421205141090c1092088864007e00a) a2bZ)
 (a2bU 0xc10a62af0c88024ee70cca8482a464c621841421203105090c10a2064018807e00a) a2bZ)
 (a2bU 0x95a15cd9c18d419d4d950e521d04c508842e25d914c48235e00bcd431a2809209841b98a64530125cc882f714c8a6205224a066e1d8d50409a0120cc5d322989048818189b76534012908283411241120c20a0494060819007e0e9) (a2bN a2bZ
 (a2bU 0xeca0ad064aecd0e80ca90a6e48622826418054212090c092089060254031007e00a) a2bZ))
 (a2bU 0x195c1518195cd16189e1589e0d050c88c442a259cd508057b480d4b43a299082f3481a96785432105ea88314d2e68a042b9ca06299e4d1408577920c53cb1aa010aee1818a7693450215ca2838054411110a0c10a206081c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce860b04ee0a8cc8b0725068a8642c4221803411221141084c20a0891064007e00a) a2bZ)
 (a2bU 0xeac10a2b0e60ca8ca50e90e62864c684218054111210c0c20a1094060228807e00a) a2bZ)
 (a2bU 0x19c194881d1a0d5a611e099120d5144c84c429e25950c04a5fa40d43b4a298814bf441a987654310260660352f0c8a6204ed0a06a5da114c409e1120d3cc32a18093c2181a79685430127682838114092051210c0c20a4019007e0e9) (a2bN a2bZ
 (a2bU 0xaceca0ca8a90ecd0e68b06e8624624421811441209120a2094088460249007e00a) a2bZ)))
 (a2bU 0x6f0cac92e08ca08caf0c70a53046e4826422172f0ca6842071b00ae5e194d0804e3600d4c3b22990815e902a98764532012bd20372d0e68a4205c110ae5a1cd14804b8220c5bd32a18901c12828b7a654310238250356f0ca8642061c90aade1950c804c3920c5cd31a289018d1828b9a634510231a303730eca684204e850ae61d94d08049d0a0dd3c329a1080a20c2ba7865342011441834211110c0c08a4092061007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8ec0ca4b0ecc0ea9086f0ec6264a864221805409203140c40a208906101a007e00a) a2bZ)
 (a2bU 0x104a0ec68f02ac04e3306ca862c68a48421821411241108a1094062048218407e00a) a2bZ)
 (a2bU 0x9d95c194c15921951218dd61d904c84c8421ea5950c4091fc40bc534a2988123f841b8a67534210998a0372ed4a68042a991062e9d8d5084266180cdbd31aa010aa6281896ab5430215d6183841421208c049104903202c007e0e9) (a2bN a2bZ
 (a2bU 0x10caeb0c60e6ac10a4e48ca868426248c21821405209140c4089061032018207e00a) a2bZ))
 (a2bU 0x1c191414a1d41d899510e1da1d8cc4904c8422699cd148420fc80c53cb2a1900c1e881b8a76453021510a0372ed0a86024f291066de194d0805c3140cdbb429a100a652416a89b3450123fa1838214090c0c4091061032028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0ca06caecf04a930e312c242486a86421809405203121090c20a1094064007e00a) a2bZ)
 (a2bU 0xc0c26ceb0aed0480c30f08a4a864248621803405221141090c2091088864007e00a) a2bZ)
 (a2bU 0x1881e1911d94191c4dd5aa548604d50c88421ea594d048261c20dcc3b1aa0814fb601a7986534021928882f512ca864032509061ea58d144827a8c0cbd4321a890460141798a64532108c0183809405221110a4092061054007e0e9) (a2bN a2bZ
 (a2bU 0xeca0ae4c70ac0cea4ca9290e28648624218054212090c0a109406025101a007e00a) a2bZ))))
 (a2bU 0x10c42e90acc6f2af27080ca872d02468a24421314eca8642069e40a629d950c804d3c80c4bd31a2908156882897a63452012ad10372f0c86a24042120ae5e190d440884240dcbc31a289017f442b97863451022fe883370ec6a8240698c0a6e1d8d50408d3180cdc3b1aa0900e62429b8763541021cc483370ec68a4202ac50a6e1d8d14804558a0dcbc32a19080ba0c2b9786543201174183821441090c08a4051032007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2e08ac870ae0ca8d0e2450ea4c6a8264218054212031110c0c4092060829007e00a) a2bZ)
 (a2bU 0xc900ce8f04660e4ad0eb06a86a24284c21811421209140c40a2088460219007e00a) a2bZ)
 (a2bU 0x1a1d14159e1d5911e1820d5d950cc4848c842a1e5950c805a4c40d4bb42a188123e841ba876453021480c03516ce6a8420d45405ee9a14d0049e5920bcdc321a90848518176b8a5342016281838214412089108c061052028407e0e9) (a2bN a2bZ
 (a2bU 0xe4c24d0e0cae0f0a4ca908caa8268664218114212090c0a0492060254019007e00a) a2bZ))
 (a2bU 0x1d5c1908194e159c5119cc6099c508cd48422a59d4d0085cb480dd433a9a100b8c601a867934501272488314f2c6a8024dd0a0669e18d14841878c0d4bb41aa0901fa141a9687345120704183809421105090a209406104c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x502ea60ce866cea0ca930ea2ca86248421803441221110c20a4089050430807e00a) a2bZ)
 (a2bU 0x10e6906e4ae90ac0ca86f024864cc42a21441221109084c20a4090289061007e00a) a2bZ)
 (a2bU 0x195ce1811ca15e4d11d94e60c990c8544842a5da14d08060cc20dcbb429a0094d7441b987643510255e60334f0c8a6204fb0a06de258d14806358c0d4c3b2a1908244141a97865340126d4183805411241120c20a109084c007e0e9) (a2bN a2bZ
 (a2bU 0xc2eeca0ca80c28ea90e70e8686a4642421811441221082a089408a061050407e00a) a2bZ)))
 (a2bU 0x159ca05d81d8d1811e05e115950d04c94c842629d950c840fac80dcbc321a900a1e481b976843502143c88336f0c8a6402878a066dda114c0850f120d4bc31aa0901fe181a97683542103fc283821411109084c40a106201c007e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca4ce06ce70cad06a892b0e6842a82241803411241084c40a2091060852007e00a) a2bZ)
 (a2bU 0xca0c2c086eea8cb0e69028c8246a644218114411050a0c08a028c061032007e00a) a2bZ)
 (a2bU 0x11819409860dd9215c55e11e14c548d0c8429e1a4d5080570c20dc3cb1aa100ae1481a987654321053e60372f0c6a842099ca06a5da0d1484133920dbcc31a2908267181a79683542104ce283805411221140c20a108c018807e0e9) (a2bN a2bZ
 (a2bU 0xec8aec0ca802d068cf06b0ce2a466844218052111210c0c10a2088860254007e00a) a2bZ))
 (a2bU 0x1a05c1915921cc195161c4a48e1c94d04c842a61d950c84212c20d44bb22990844b501a897634501287088316f2c8a6204f70a066e1d94d0840f6120bc54b2298812d01817a8964531204b6183805421241110c4092060829007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc4e2ec0ca0ae708ecb4f3046a826684421811405241120c08a2094061050207e00a) a2bZ)
 (a2bU 0xe4ced0a2082cac8e0ca904e88a624646218214112090c0a409105024a030407e00a) a2bZ)
 (a2bU 0xaf10a80eac68cea0e30cca86c8642464218114212090c0c04a2094051028207e00a) (a2bN a2bZ
 (a2bU 0xec6e0c2aa8d00ce82ca8f06882a4644621821441211088a4090260452019007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLRLR : E19B.Tree :=
  a2bN a2bTLRLRL (a2bU 0x42ece0c860ca86ceb028b0cf30e6aa684242150f2c86a42033220aa1e590d480466440cd343a299080c58429a68745320118b083750eca684203f980aea1d94d08047f300dd343a299080fd442ba6874532011fa883572ec68a4203f0c0aae5d8d148047e180d3cc329a1080f5182a79865342011ea303752ce68a2403a050aea59cd14408740a0cdbc32299080750c29b7864532010ea183821441210a409105084a007e208) a2bTLRLRR

set_option maxRecDepth 100000 in
private def a2bTLRL : E19B.Tree :=
  a2bN a2bTLRLL (a2bU 0x1cc61a19d1588121c41cd4a15258e61148950c442a25d950c84016442544bb2a189002c882a8976543102059103512cea864200b2112a259d50c48016421544b3aa188102c841b9876543210058909730eca862400b120ae61d950c40816240dcc33aa190802c444b9867543120058885730cea862040b1106a61d950c8403418254c3b2a1890068302a98765431020d0603730eca86420060a12e61d950c4800c1415cc3b2a1881018281b9867543210030489730cea8624006090ae619d50c4080c120d44bb2a1908018184a8976543120030305512eca86204060606a259d50c8400c0a2544b3aa1890018142a8967543102030283811421240c40a2019007e367) a2bTLRLR

set_option maxRecDepth 100000 in
private def a2bTLRRLL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0caca92ee6c850050a90ec886a2446221841405211121082c2091088864007e00a) a2bZ)
 (a2bU 0x2ec408af06ecec6a0e6a8ca66a84c2284184142121108891088464050232007e00a) a2bZ)
 (a2bU 0x99c0d941951961d0c5ce099ce04d5090482a25d914c805f4480dcb439aa00938c601b87694530128b488314f2c68a025160a0625e9914c481770c0c53b4aa18901ea141796a85431206c01838054411110a0a2094060849007e0e9) (a2bN a2bZ
 (a2bU 0xcae0a4c0ca8eca4d0e7068a8624624281821441209090a0491052048234007e00a) a2bZ))
 (a2bU 0x99c1914194d9461d121cc6099c514cc8842a25d950c80550c80dcbc31aa0092ca601a976843501256088314f2c6a8024b14a0625e9914c4810d8c0c4bb52a18109e0141796a8543120492183805441121090a2094061048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce690aec0eca404eca8eca8628a4642621809441203084c209106103401a007e00a) a2bZ)
 (a2bU 0xc208c0caecb0688d06b0a2ea846624241821441205090c02a109405084a007e00a) a2bZ)
 (a2bU 0x215199cd1c11941099d950e1d4884c548c42a25d950c84270600bc4d322980931c881b896a543102638883172ec86a420d90a06ae59cd14481b2120d45bb1aa00933418198b675341026682834052210c0c08a4092061019007e0e9) (a2bN a2bZ
 (a2bU 0xc2ea8d00c28eca870eb0ce84a68624421809441205120c209104903022c007e00a) a2bZ)))
 (a2bU 0xca0cea8a8d0e6070c4ef2a6d30a84648224214ed12a6824036210a9da254d04086c420d4bc31aa090152602a97863541022a4c036f30c6a824054510ade618d50408a8a20d44bb1aa0900cd302a897635410219a60350f2c68a240330a0aa1e58d1440866140d3c4b1a289011c182a78963451022383034f2d0a6824030050a9e5a14d0408600a0d33cc2a18900ca0c2a6798543102194183841421211108a209104c007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xec0ca0aec86ce2cea25308e82a6642481809421241104c4090289061032007e00a) a2bZ)
 (a2bU 0xaec0cab08ec0d0ece86b0e868264642421803411241108c20a109044c02a007e00a) a2bZ)
 (a2bU 0x1c1905d219611581951a04ddd14cc9448c8426e1d94d008535d00d3cb42a1900a7a841b9a76453012516a0372f0c8a6204939206ae5a10d404962120bc5d31a288145718176a9b35410296a183821209140c4089061052028407e0e9) (a2bN a2bZ
 (a2bU 0xcaee0a8c0ca8b0c690ecb0e62684462421811421241108a029405044902a007e00a) a2bZ))
 (a2bU 0x21894de1811e1c1950d0da16099d0c54488422a59cd14805e9480d4c3b2a19083d1601a87694351027a088316f2c68a240f34a06a5e1950c0850e0c0cc3b51aa010a10141a8679534021664183821441105090a089406104a007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0ce82e90ca0a6caec93062ea286464421805421241103090c10a2054030807e00a) a2bZ)
 (a2bU 0xca0c4c0ea2a8ec6850f0e2c28646a84218114412050a0c0892088261034007e00a) a2bZ)
 (a2bU 0x1d9419501949d1d61959e0e60d090c84c8442a61d8d5080679600dc4b3a298904074418b9764352107e6503350ec6a8042f149061ee594d040a440c0cc5b3a9a100b681417a8964351205e01834412051110a0c20a0894061007e0e9) (a2bN a2bZ
 (a2bU 0xecaaec0ca808ecaec8710ac686426244218112091210c0c40a2088460251007e00a) a2bZ))))
 (a2bU 0xca50e0ca88c2f0a0b06c2b06f0e842866442134f0c68a42021e80a69e18d1480443d00cc353a1a908086882986a743520110d1036f4d068a42021d40ade9a0d1480443a80db43d21a908086442b687a43520110c88334f0ca6824059ca0a69e194d0408b3940d5bb421a890145242ab76843510228a4832f70c86a24051460a5ee190d4408a28c0dbd3429a090167142b7a685341022ce2838112410a0c4092061018807e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2e0c8ac8f060ca84ae310ea64a68c26421805421241111082c4092060829007e00a) a2bZ)
 (a2bU 0xc80ca064ecec8ab08c50c8e2a46864221805421211108c40a028a05102c007e00a) a2bZ)
 (a2bU 0x1855a11d1c9a161d8c218d205c8d49048c42a619d4d08416b480d434ba298811f3481a86793540124ae883172ec6a8205244c062da5cd14409ca140d4bb41a29084471419a68735412070a183821405109090c10a404c032007e0e9) (a2bN a2bZ
 (a2bU 0xc80ca0aec48eacd046f08e6264a864221803409205140c20a408905102a007e00a) a2bZ))
 (a2bU 0x1d1a15d6118194419519e14e04dc4c8c8904262dd950c84193480d4bc321a8092ee881ba976543210652c036f0d4a86204ca1105ee25914c04987940d4db421a9083271418ab7945320162e183821441090a089406044a031007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10c4eca0b0e668ec0ca870ce468a2248421841403205090c08a108a054032007e00a) a2bZ)
 (a2bU 0xecaf0252030808e64ca8aec68624a6c4218214092050c0a1094060252019007e00a) a2bZ)
 (a2bU 0x21480515dd21955cd81950e5c9a1850cc88426a1d90d484263c40d45bb29a0903ef501b89765432014e488336f0c86a0431c0a066a19d50c049b5920cc5bb1a289023214198a7653412049c1838114052410a0c4092061030807e0e9) (a2bN a2bZ
 (a2bU 0x10aceca0d0e88eac0eb06ca868642264421811441209120c04a2094049028207e00a) a2bZ)))
 (a2bU 0xb02e0e8ace06cab0c870c6e92c86268424421314eca6842056a40a629d94d0804ad480c4bd31aa10815a882897a63542012b510374f0c68a42070520ae9e18d14804e0a40dcbc31a2890186442b978634510230c883570ec86a420704c0aae1d90d4804e0980cdc3b21a8901862429b87643510230c483370ec6a842020850a6e1d8d50804410a0dcbc329a1080820c2b9786534201104183821441090c08a4052031007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x42eea6e0ca60c702ca93086ac8a6284421803421211140c10a0892064018407e00a) a2bZ)
 (a2bU 0xce2e0c68c062e708eca908ea48a6a24421809441205120c10a404a030219007e00a) a2bZ)
 (a2bU 0x2185da151c09941950d20d5861c8d09448c42629d90d4841f3c80dc3cb1a2881325481b97684352108b2883350ce8a6420b68c066de190d408652940c53b4a1a8902301417a6984351204a21838054111210c0c08a104a034007e0e9) (a2bN a2bZ
 (a2bU 0x10c908e0ec84804ecae6cca86a624264a21805441221110c10a088a06021c007e00a) a2bZ))
 (a2bU 0x1c191541d0815d059511861e1c9848d8cc842269d950c80558480cd3c321a881397881b89765430215049036f4d2a68420e211062ad9cd5080617180c5bb522980935c241b7a893452013f6183841421090c04a085403102a007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x48e06cea6d006ae8a8cd290ea2c6824421803405221140c40a0892061019007e00a) a2bZ)
 (a2bU 0xcee0ac60ca86ceacea6f084862a4242818114212090c0a4090250449032007e00a) a2bZ)
 (a2bU 0xca0a40a62ccea490ea2d06e2864e864218114212090c0c04a409025102a007e00a) (a2bN a2bZ
 (a2bU 0x30eec80a6ec8e6a0ca92ec50a8c6426241841421211102c08a2089050434007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLRRLR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcec860aec0d250aad08f0e48a864242621811421241105082c4092088861007e00a) a2bZ)
 (a2bU 0xca0ec0e6c2cea482f046b0c2864486a218114052090c0c20a409025102a007e00a) a2bZ)
 (a2bU 0x18c194091d90d9d6158e1e5a1d11484c8442a5e194d04820a420dcc3b1aa108481501b97865430128e850356ed068a024e8c906a61d950c8062d8c0dcc3b2a18093b5141a9786543210450183811421209140c4092088461007e0e9) (a2bN a2bZ
 (a2bU 0x8ee084c0ca88aeccea904eaa24662642182144120908494089062051030207e00a) a2bZ))
 (a2bU 0x181d945d58a1118e5601a049e50d0c944c842a5a1d50c0496f300d34c3aa18812de501a869745301251450350cf2a86024a289069a25d14c409450c0d343caa188128a141a76985431023cc1838114092051410a09208c061007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xf0a0caceaa0ce870ec4b24908462642281841405211120c02a2088864051007e00a) a2bZ)
 (a2bU 0xec6af02c0ce40c42eca90a6882a46486218114212090c0a2090464051018207e00a) a2bZ)
 (a2bU 0x1d84119619d50115d8995cce605c8d14c8442a25d914c80674e00d44bb1aa010c044418b7965431027e2503172ce86a240f50905e6e1950c40a438c0c4db3aa1900b511417a89645312060a183441205121090c10a2094060807e0e9) (a2bN a2bZ
 (a2bU 0x6d02ccea8e6b0c0ca86b02ea248684421803221105090c08a408a061054007e00a) a2bZ)))
 (a2bU 0x100c4ae0ca80ca8682acf0b0e6d04ce2684642134f0ca862403be80a69e1950c40877d00d434baa19081a4882a8697543201349103750ec8a62403bd80aea1d914c40877b00dc4b3a299081a4502b8967453201348a0330ed6a862405a490a61dad50c408b4920d35c3a1a8900a9182a6b874351021523032f6d068a24036850a5eda0d144086d0a0d3b5c21a8900da0c2a76b84351021b41838092110a09108c062054007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x270ce0ca86050caaed03084ea684c428218054032111410a0c08a4092049007e00a) a2bZ)
 (a2bU 0xcb0caae8ced0a20ca870e262648684421811221105082c08a408a061054007e00a) a2bZ)
 (a2bU 0x15c5d60d81d0d41951a0d1e6104d18c8488425e298d1480663c40dc53b2a18902b2501a897645302173e882f730c6a84031bca066a1d8d5008545920cc5bb1a2900c1c141a89765341206ac1838114052210c0c4092060831007e0e9) (a2bN a2bZ
 (a2bU 0xeca0a4ecf0680d04eca93068826426a4218214112090c0a409106045021a007e00a) a2bZ))
 (a2bU 0x1d9419520159d5a5d05e50da150d0c84c8482a5da10d48420ce00dc33ca29810c074419a87634521073c60336f0c68a0249cca05e26990d4481048c0bd4b421a810a941417a6984350216aa183441211121084c20a4090849007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2e4d0a08ecac8ae069112e62864ca26421809403205121090c20a4054031007e00a) a2bZ)
 (a2bU 0xce2ace0cac0e2a70e85250e8468a862421805403241110c10a209406084a007e00a) a2bZ)
 (a2bU 0x49dda10c1d0d54dd81952a610c9590c48842a61d950c8065bc20cc3d321a9084f6481a97864531208be883172ec6a80433dcc066a1d914c8063c120cc5bb29a090296141789b6345120520183811405221140c20a4051030807e0e9) (a2bN a2bZ
 (a2bU 0xce40cab08ec0ce868e4cf08a826a642421811405209140c20a409024902a007e00a) a2bZ))))
 (a2bU 0xca8af02ca10ec68c104e30a4eec862864462152ed068a42066b00aa5da0d14804cd600d3c4b2a189016e482a78965431022dc90350ed28a624057110aa1da514c408ae220c54bb2a18900a43028a97654310214860314f2c6a8240594a0a29e58d50408b2940c53b4a1a8901832428a7694351023064830f34ca682404f060a1e6994d04089e0c0c3cb51a28901431428796a3451022862834092111410a0c40a2019007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x108ceca04e70a8ce10ec8ca864a62826241805421211140c10a029204882c007e00a) a2bZ)
 (a2bU 0x108c0eac68c2ed0ea0ea2ca862a64486421841411221108a1092054048228407e00a) a2bZ)
 (a2bU 0x18419419d5115e058a0d9e611cd08d4c8442a5e18d508424f420dc3cb1aa100c9a481a98765430128e6603530eca86420e3c906a5e18d14482360c0dc4bb1aa009218141a86975341026f6183805409241110c10a208c052007e0e9) (a2bN a2bZ
 (a2bU 0xca8ceaed0668ce0d0e870ac68242a4421821441111084c08a409026102a007e00a) a2bZ))
 (a2bU 0x1d618d4d9e0195101d95a0de11d904848c8426e19cd50805c4d00cbc35229900b19841b97a64530126f090372ed48a6024d291066ea18d1440901140cd5bb21a90834618198b67345201710283841209120c20a046104c019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaf086e0ca8a90c04cee46ac842c2664821803409120a048a06104c034019007e00a) a2bZ)
 (a2bU 0xca2cd0e6a8f0c410a2ec46a86424a6821441221105082c08a409108a061007e00a) a2bZ)
 (a2bU 0x1d8619181e10954205ca60d9950d4d084c84299e610d404a4dc40dbc34a29908455441a986734512070e60370f2c68a4210e0a06e59e0d50841bf120dbc4b29a108288181b7968435210582283805441221088c20a1094019007e0e9) (a2bN a2bZ
 (a2bU 0x8f0c68f0caea70106a2ca86a6c4284421811441121084c20a0294061028807e00a) a2bZ)))
 (a2bU 0x1591c218c9c59191d41e085950c4c9508c426e1d94d008511d00cbc532a1881200881b9a7643501242ca0372ed0a860248711066e9a14d004911120bcdc321a9081ef18167b9a3452103f81838212090c0c4091061052028407e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca04cce8c90eae6a9126b048642a62241821411241082c40a0491060852007e00a) a2bZ)
 (a2bU 0xce60caecb084e8c08a710e8a84a2246621811409241082c409048a061032007e00a) a2bZ)
 (a2bU 0x1d841950119cdd921494e1a6145d490c8c442a25d8d148426de00dc4bb22989044c4418b796543102548503172ce86a240ff89061ee5914c086360c0cc53b1aa0092681417a8963450215c8183441205121090c08a2094061007e0e9) (a2bN a2bZ
 (a2bU 0x4d00ea6c6c8eb0ec0ca90ce62a86484221809405221140a408905104a030207e00a) a2bZ))
 (a2bU 0x15c85c0d0809c599d15952611cd90d44c84226dd914c049f6c80c53cb2a1809210841b89a654312088c903734ec86a204eb11062de9950c04a22940cdc3b2a1810bc824198ba63542013de283811421140c40a2060430819007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca4e628e08ec6c68f4f26b08642c2aa41821441205108c02a1094062051007e00a) a2bZ)
 (a2bU 0x10eacea0a8ceeac40f064c8a68462624281805441221110c10a028a048834007e00a) a2bZ)
 (a2bU 0x8e06ca06a2cc90e7048ab04e4ea6c82421803421211109084c10a206401c007e00a) (a2bN a2bZ
 (a2bU 0xc60cac8ee870c4d0692eb0684a26422a1811421241102c40a088a060451007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLRRL : E19B.Tree :=
  a2bN a2bTLRRLL (a2bU 0x1042a0eca886eb0ca10e62d04eca866c82442152ed0a8642038e80aa5da150c80471d00cc33d2a19080e28429867a5432011c50836cf30a6842032920ad9e614d080465240dbb452a19080e1442b768a5432011c2883172ce8a6240380c0a2e59d14c40870180d5bc329a090075282ab7865341020ea5034f70ca6824037c60a9ee194d04086f8c0d3db41a28900de142a7b683451021bc283841211120c10a204c018807e208) a2bTLRRLR

set_option maxRecDepth 100000 in
private def a2bTLRRRL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0ca0d08ece87050ea9270a884a62642218214052111030c0c40a0891062007e00a) a2bZ)
 (a2bU 0xea4af08c0e28aec80ca842d02c684646218414112090a0a049105204c030207e00a) a2bZ)
 (a2bU 0x185cca195da0c1951a0c5e2509550c850842a61d950c805dd420d45bb1a2890479501b897645320173088334f0ca68205194a066a1d950c04916120bc5cb1a2810a90181a798634502146a183811405241120c2094061028807e0e9) (a2bN a2bZ
 (a2bU 0xcae0ca806ce2ca8ce828b0e286446a421809421241084c1092054030229007e00a) a2bZ))
 (a2bU 0x9dc195101c5559ce1a1509e60458d0c8842a25d950c8056b480dcb43a298091e5481a8769453102502883152eca68024b50c0669a1cd1484136140d4bb41aa1082d11419a6783451204ca183811405121088c40a2049034007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x20caec8b008eca4b0692e702846ca64221821405203141090c40a0891062007e00a) a2bZ)
 (a2bU 0xe482ae0ca8b0c87042d0ceac62846e241805441221110c10a029204882c007e00a) a2bZ)
 (a2bU 0x1c92180d94118e2158ddd52619cd44c508842a25d914c84272e00bc4d32a1809307841b98a645310260e8833714ca862052e0a06ae1d90d440a56920bc5d32298094b818198b7634501295a283441205120c08a2094061019007e0e9) (a2bN a2bZ
 (a2bU 0xce6ad0e10840ac8b0c4890ec8a624246218114052031090a0c20a4054029007e00a) a2bZ)))
 (a2bU 0xe0c4a0ca80ace2ace90690e2cf247082664241730ec6a84206ef00ae61d8d50804dde00d4bb42a190815c842a97685432012b908370f2c68a2405c920ae1e58d14408b9240d5cbb1aa1081ba302ab976354201374603570ce8a64202e490aae19d14c8045c920bdcc329a1080c91827b986534201192303750ec6a842027c50aea1d8d508044f8a0dd3c31aa1081470c2ba78635420128e183441211120c08a408a051007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8d0ad084eaf0c6104e8ca86a462682421405241121082c08a2094089061007e00a) a2bZ)
 (a2bU 0xa902acea68eb0c10a2eca86c264864421811221109082c20a409046104c007e00a) a2bZ)
 (a2bU 0x1d8d5d58581d4819516049e190c50908cc42e259d50c481b3600cc5b39aa108368901ba86945310254a883570ec6a82048d8a062e59d50c049a2120cd5c321a810c8418186a9b5341025d81834211110c0c40a0892061028407e0e9) (a2bN a2bZ
 (a2bU 0xce08c66f0ac0ca8d08af068aa8624244218114212051030c0c4092061028807e00a) a2bZ))
 (a2bU 0x85dc190d4de1819511e0c5a25d550d848842a61d950c805d2420d44bb2299083ff501a89675430217f688336f0c8a6204f88a066a1d94d008503920cc53b229900bf7181a897635402166e183811421241104c4092060829007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc40ca6eced0a6b068c5290e6a82824421805441221090c02a4091060852007e00a) a2bZ)
 (a2bU 0xe286aee08ca042ecca92cb08c4a6284621811421241108c40a2090461018207e00a) a2bZ)
 (a2bU 0x1501961d24c8dda1165cda5a144d84890542a25d94d08416fc40dcc33a9a0902df441ab8765340217de503570cea6804339c90662dd94d0806738c0cc5b3a9a100bef141a89765432104fc1838114412050a0c08a4092061007e0e9) (a2bN a2bZ
 (a2bU 0xe8cc500cae80ca8b086e70e4a6422684218114031410a0c08a208c061030407e00a) a2bZ))))
 (a2bU 0xe820ca8810ae24c312e68f06b2ea4cca46642150f2ca864205fb00aa1e5950c804bf600d33c4a1a89017d442a67894351022fa883530eca86240248c0aa61d950c40849180d4bc329a090161282a97865341022c2503530eca8624057c90aa61d950c408af920d3cc31aa090161182a79863541022c2303512ec8a624057c50aa25d914c408af8a0d43cb2a18900930c2a8796543102126183441221109090c20a4091007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x102e8e60ec8ae04c30ca4ca86c4862a4621803405241120c08a208906101c007e00a) a2bZ)
 (a2bU 0xc80ca06ec48d0ab04ed0c8e2a46864221803411241108c20a108845402a007e00a) a2bZ)
 (a2bU 0x19519c5c0c981d16196050a614d0c8548c42a61d950c04a4be00dc4b39a28904064417a986453012520503172cea86240eb490662dd914c40a3b8c0cc5b3a9a0812ae14179a86354120422183411205121088c20a1094064007e0e9) (a2bN a2bZ
 (a2bU 0x8e06c0e8ac6caeb0ce8c690a642284421803405221140c20a088c051029007e00a) a2bZ))
 (a2bU 0x21944e1d9c0d941851d950e1d510c8548842a25d914c085b1e00bd4c32a18091f7881b9a684530123ee883172ec86a204d50a06ae59d4d0409a4920c4dbb1aa081349181a9b673451026a82834412110a0c10a2094060818407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca0cb046eaca0ec4e8caf082864862421805421241088a109206025101c007e00a) a2bZ)
 (a2bU 0xca0aceca6a0e8cd04e704a848622864218054112210c0a1094088860252007e00a) a2bZ)
 (a2bU 0x191a0ddc194c160d91d8a1650e09508c48442a5e18d1404a4ca40d4bc31a28814164419a876453102904603350eca8620501490669e18d1404a5b8c0cd43b1a28093ba141a978645301269c183809441211121084c20a4051007e0e9) (a2bN a2bZ
 (a2bU 0xcaaecad02e0ec8f0c63086a2864684421811441221102c089048a06102c007e00a) a2bZ)))
 (a2bU 0xc20ec860ae6ce8d04ac86b1530624a864422134f0ca6842058e10a69e194d0804b1c20dc4bb2299081d6502b89764532013aca03530eca8642045110aa61d950c8048a220c53cb21a8901d82828a7964351023b050334f0ca6842045490a69e194d08048a920d4c3b2a18901d7182a98765431023ae303530eca8624043050aa61d950c408860a0cd3c321a8901280c29a786435102250183811421241108c4092061007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce8eac08eca0ca84ce72a70e426a682421809405221140c4092089061030207e00a) a2bZ)
 (a2bU 0xecaed00ca860ace4b0cf08ac48266284218052411110a0c10a089206024c007e00a) a2bZ)
 (a2bU 0x1841941d610d909861da14e1d91094c4c84299e610d404a4f440db3c4a1a900ad9441b897653421054060370d2ea864210dca06e19e4d50841e7920db44ba9a108284181b68795432104d02838054092210c0c20a1094019007e0e9) (a2bN a2bZ
 (a2bU 0xaececa0ca802eac6c8f10cae2684648421805421241090a089408a060251007e00a) a2bZ))
 (a2bU 0x15d85c1914159c995105a1de09890c4cc841e2a5914c80518c40bc4b5229881383841b8a67345210878a0372ed46a80429e11062add94d08061d980cdbd32a1809358281896ab534021434183821441208c049104a034029007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0caad0e884eb0c10c6e906e8462a642218094052111030a0c2094089064007e00a) a2bZ)
 (a2bU 0xace0a6c0ca88ceaace90ec686244242618114212090c0a2090251048434007e00a) a2bZ)
 (a2bU 0xe0ca80c28ece680e64c8ae426424aa28618034092049208c06105402a019007e00a) (a2bN a2bZ
 (a2bU 0xaceec2e0c6a042ecca930c6882644a6821809405241102c40a1092062019007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLRRRR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xec80c90aace2062ecca9128e26a4468421841421211088a2090264050419007e00a) a2bZ)
 (a2bU 0xeac0ce462eca90ea0ca704ce28468a64218094052410a09108c061052030207e00a) a2bZ)
 (a2bU 0xdc5c19511861c18d5d4a0e615089518c48426a19d50c049ec420cc5bb1aa010c8c501a987635421088a902f530c68a240f88a062e59cd1404914920cc533a9a100bb7141a9876354210852183809411221104c208c064031007e0e9) (a2bN a2bZ
 (a2bU 0x8c06c0c8ea6cb0b08cf0e86a642284421805441221108c20a028c051029007e00a) a2bZ))
 (a2bU 0x195815d00dd45d6050914a1921c50c88d8426a1d8d5084181c80d4b439aa0902fa481a96783451205fc88314d2e6a8042c04a06299e4d5008580120c53cb21a8902fd1818a7694351205f22838054411110a0c10a086201c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x60ca0e48a690ecb08ce730c48ca4264221803441221111084c20a4090861007e00a) a2bZ)
 (a2bU 0x106862c0eca480a42b0ecca86a2c48e4621803441221110c20a4088861018407e00a) a2bZ)
 (a2bU 0x195c098c919e1a0d0d921e561c90c8544542a1e5950c8425bc40d44bb229908468501a896754302166288336f0ca68025188a066a1d8d50085e2120c4d339aa100bad14189a7634502165e183811421241084c4092060831007e0e9) (a2bN a2bZ
 (a2bU 0xe8408a4eed0840a8cca904eaca262664218214112090c0c02a0452034019007e00a) a2bZ)))
 (a2bU 0xcaa106c0cea86aec90930ce51264e86424221530eca6842072620aa61d94d0804e4c40dcbc32a18900d7482b97865431021ae90352ed08a624068110aa5da114c408d0220cd43b1a28901cb3029a876345102396603350ce6a842035c90a6a19cd508046b920cd43b1aa0901b71829a87635410236e303350ce68a24046c50a6a19cd144088d8a0d4b43a9a0900c30c2a96875341021861838114412090a0c20a4051007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcaec6eb0c80c8e4ca89250684262a4621811405221140c08a4092061018207e00a) a2bZ)
 (a2bU 0xe4c0ce86a8ed0ec60ca90e4aa2864264218054092410a0c2094051030229007e00a) a2bZ)
 (a2bU 0x1d8c19518091d4e61c9e10d9a1155048c4842a59e150c40a68600d43b49a280944d4419a87645310246460334f0c6a8421070a05ea258d50841740c0bd4b41aa1083701417a6983542104f4183411221109084c20a109404c007e0e9) (a2bN a2bZ
 (a2bU 0xc70c8aec8e70ac0ca872d0ea842624421803241105090c40a088a061052007e00a) a2bZ))
 (a2bU 0x158c189c1d951e1195920c9610d0c48548422699d14c80612c80d4c33a9a10827c501b96784351027aa88316f2c8a6043080a062dda4d5080510920d4bc31a2810bdf181a86793450214a6183821441105090c089106202c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2c8ee08ca08a6eb0c472f024a4c86642218054112031210c0c20a0891064007e00a) a2bZ)
 (a2bU 0x2eac0c8eae0ca64b0c90e26486a6428214052411110a0c40a0892089060207e00a) a2bZ)
 (a2bU 0x19595d5225815d8c985e28e5e04490cc9042a61d94d08064cc20dcc3b2a1890497441ab7863542019ec503370eca684031a0906e25d8d144827b8c0cc53b21a809495141a98765432018ca183805421211140c10a0892064007e0e9) (a2bN a2bZ
 (a2bU 0xec0ca10ceab0e8ec68d2846826a642421821409205140c4090289061032007e00a) a2bZ))))
 (a2bU 0xcae0ca868b2ec0d0a86ad04f2f06464824221350eca862406b680a6a1d950c408d6d00dc4bb1a2890113502b8976345102226a034ed306a824067910a9da60d50408cf220cd3c322989012f2829a78645310225e50334ed0a8624034890a69da150c40869120d3c4b1a289019d182a789634510233a303512ec86a2402f050aa25d90d44085e0a0cc3d32a18900c20c2987a6543102184183841211121088c2091064007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc2e0cad086e0e908e2ad0e6a8a46264421803441209120c04a109404902a007e00a) a2bZ)
 (a2bU 0xe80e8ca08ce6a8ecca90ec66a24244621821405209140c4089062031018207e00a) a2bZ)
 (a2bU 0x195c0c9819511a15ccdd5a21d090c8454842629d94d084254480d4b439aa108242601a879635410295690314ed268a0252ac906a5e18d50481848c0cd3b41a2908309141a9687345210474183811421109084a208c061054007e0e9) (a2bN a2bZ
 (a2bU 0xceae0a8c0ca8e70ac8acb08e2684462421811441221108a029206044901c007e00a) a2bZ))
 (a2bU 0x185920ddd9610e1d1416059d60d4d08488422699d14c84143c80dc4b3a9a0093b7501a967843501276488336f0c6a80248e4a062dda4d5004907120cc3d32a1810bac181896a7534021750183821441111084c109086202c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcaacee6c60ecac850f3064868424822a18034112410a0c20a0491060854007e00a) a2bZ)
 (a2bU 0x420ec860ae4c8ea2ca90c6ea8c6246421805441221108c208c061030219007e00a) a2bZ)
 (a2bU 0x1940c5521c9da4d0e52099e54610c8594842a619d0d40496c420dc4bb2a1900c9f481ba8763450218fa503750ce68a0431e8906e29d90d40863e8c0dc533a1a810c7a141b896754320153a183805441221108c20a4089061007e0e9) (a2bN a2bZ
 (a2bU 0x108cec80ca808ceaa8ec6ed06a6246424218114412050a0a0894088261052007e00a) a2bZ)))
 (a2bU 0x15da0144dd61901209c5950a0d9d04c898c42a619d50c8410cc80dc3cb1aa08122a481b976835401241e88316f2ca682048a8a066dda14d004907920cc3d32a1890214181a97685431203e4283841421111084c10a2064018807e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x106aa2eceae6b0c0ca8730e28c8246844218214092110c0c10a4090462050207e00a) a2bZ)
 (a2bU 0x4c0caeb0c88cf06d0a70e4882a66244218114052410a0c40a0892060219007e00a) a2bZ)
 (a2bU 0x2199411a1d4dd5a0c8058a21cc4855050c82a25d950c8426fe00d44bb2a19082dd301b869743521081650370cf28a642102c9069a25d14c482058c0d343ca1a89040b141a67985432105701834412051110a0c08a4092089007e0e9) (a2bN a2bZ
 (a2bU 0x4aeca0ca8a30e6d08e70a4e26c88464218054092030a0a4092089061054007e00a) a2bZ))
 (a2bU 0x1d9419514099d1a61c9d60d9610d0c48c4842a5a1d50c84229e00d43b4a298814514419b86735401273260314f2c68a204f34a05e6a194d0085110c0bc534aa18903ac1417968a5430217781834412111050a0c20a0894049007e0e9) (a2bN (a2bN a2bZ
 (a2bU 0xecb02cae08aeace80ca8f08c8264464621821441209090a409105024a030407e00a) a2bZ)
 (a2bU 0xea6cac8e10c6c0e6aea6ca84284268241409205110a409028906204c01a007e00a) (a2bN a2bZ
 (a2bU 0xeac04a0ca86af08c8eb104e882466c2421841205121090c08a108a060254007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTLRRR : E19B.Tree :=
  a2bN a2bTLRRRL (a2bU 0xcae0ca20af068cd0a488ed072b024826446214cf3068a42036210a99e60d148046c420d3cc32a1908121502a7986543201242a034f12ca8624048120a9e25950c40890240d4c3b2a1890111302a987654310222260352f0ca86240468a0aa5e1950c4088d140d4bb41aa09007c242a97683541020f84832d4f086a24031450a5a9e10d4408628a0cb3d41a28900e10c2967a83451021c2183811421241108c408a031007e208) a2bTLRRRR

set_option maxRecDepth 100000 in
private def a2bTLRR : E19B.Tree :=
  a2bN a2bTLRRL (a2bU 0x15a0d951d4211d8840e1d9d50e62588d0508c842a61d950c84039e0254c3b2a1890073c02a98765431020e7803512ce6a84200b6112a259cd5048016c21544b39aa08102d841b987635421005a909730ec6a82400b520ae61d8d5040816a40d4c3b2a1908069304a98765431200d2605530eca862041a4c06e61d8d148401a1425cc3b1a2890034282b9876345102068503530ce6a84200d0912a619cd504801a12154c339aa081034241b8976354210068309712ec6a82400d060ae25d8d504081a0c0d44b39a2908034144a8967345120068285512ce68a2040d0506a61d950c8401506254c3b2a189002a0c2a9876543102054183411221140c20a108c007e367) a2bTLRRR

set_option maxRecDepth 100000 in
private def a2bTLR : E19B.Tree :=
  a2bN a2bTLRL (a2bU 0x11a05c9c15209a19144821d95d8d20d1cd44c841ee6194d08401c5023dcc329a090038a027b986534102071402d16f268a42005e411a2de4d144800bc81345bc9a28810179017896b5342100ab088f12d6a68240156109e25ad4d04082ac20d5b4c29a108055604ab6985341200aac0556d30a68204155806a5ee0d148400ba4254bdc1a2890017482a97b834510202e9034d136a684200e11129a26d4d04801c2215344da9a0810384419a7b654321002e50934f6ca8624005ca0a69ed950c4080b940cc5d322990805e18498ba64531200bc3053174c8a62041786061ade950c8400b8a2435bd2a189001714286b7a54310202e283821140a406104a019007e367) a2bTLRR

set_option maxRecDepth 100000 in
private def a2bTL : E19B.Tree :=
  a2bN a2bTLL (a2bU 0x200995c1950c151a1c5618d0d861e61c98c508482a25d90d484027602544bb21a89004ec02a897643510209d80350cf28a64200d6112a19e514c4801ac215433ca29881035841a897654321009aa09512eca8624013540aa25d950c40826a80d43cb2a1908029484a879654312005290550f2ca862040a52062a5d950c84026182454bb2a189004c3028a97654310209860314f2ca86420108a1229e5950c48021141453cb2a18810422819a78645321002848934f0c8a624005090a69e1914c4080a120cc53b2a190803014498a76543120060285314eca862040c050661e9950c840118624c3d32a18900230c2987a6543102046183411241120c408a031007e367) a2bTLR

set_option maxRecDepth 100000 in
private def a2bTRLLLL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe4c0cac6e60ecaa8f0d306846a82842241803411241120c20a0489060854007e00a) a2bZ)
 (a2bU 0x2ee06ca062e4ca8ce870ea44c6882a4218094212050c0c1092054031028207e00a) a2bZ)
 (a2bU 0x1c591d5c195102194de05894ca0c95084c42a5e1950c8062ae00dcbb422989044e4419b8765342106fa60316d2e68a025128a05e2698d14481008c0bc4b51a28903df1417869a3451207941834052411110a0c08a2094049007e0e9) (a2bN a2bZ
 (a2bU 0x10caaec0eac8cea8108e68ca68642264421811441209120c04a208c051028207e00a) a2bZ))
 (a2bU 0x1c190c185c819d4595121cd6095d4850cc84262d9cd5048160480d4bb41aa009292841a8b76534210580a0372f0ca68204a492062e5d950c4092d140d5cb3a2980925a241769ba5432103c6183811421140c408a061030828407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0ca04e8ca8d0ed0e69126ae8a64264221821411203141084c40a1090862007e00a) a2bZ)
 (a2bU 0xe2a08ae6ea8cb0ce0ca9062cc4682426418214092050c094089060251032007e00a) a2bZ)
 (a2bU 0x2185c0d95da5201950ce6159e0510c9448842269d950c8421d480dcc3b1a2810b73501b968734501294690334f0c8a6420c90a06699e150c049c4920d43b4a9a010a47141a76984350214921838414051110a0c1088864032007e0e9) (a2bN a2bZ
 (a2bU 0xce2e06cae062c6d0aca90ae84a86824421809441221104c10a404a030219007e00a) a2bZ)))
 (a2bU 0x90ead08c2e0e6ac8c106e2f06aca86624a44212d4f068a4202c640a5a9e0d1480458c80cbc3521a9080b08429786a43520116108374d0e86a4202c580ae9a1d0d480458b00dc3d31a29080b0482b87a634520116090374f0c6a8240534a0ae9e18d50408a6940cdbb421a89014b2429b7684351022964834f70c68a24052c60a9ee18d14408a58c0cbd3429a09014d14297a6853410229a283811421140a408a061018807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa40a20caa70ec48ed02d0aec826684421803409241110c04a208c052049007e00a) a2bZ)
 (a2bU 0xeca0ec2d0ae0ca8b06cf0e6826848644218054411110a0c20a1094060228807e00a) a2bZ)
 (a2bU 0x181d441d915459c1951215cce1d8d0848c842a1e5950c8052f440d4c33a29900a3a841ba8764530214cec03516ec6a8402a31405ee9a10d404938920bc5cb1a28814b018176a9b34510261018382144120894089061052028407e0e9) (a2bN a2bZ
 (a2bU 0xac10ceace8aa0ec6ec8a86e6284244621821441205088a109406025101a007e00a) a2bZ))
 (a2bU 0x2145c18d5161d81950ce255de0510c9848842a619cd14841a8480dc4bb1a280933b501b879635410278c90334d0e86a24081ca066dda14d0085a3920d4bb4229810bbf141a8697453021678183841421111084c108a060834007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeac6a0ce80ce4ae6cca8ec442826864218114090c0a048a061054032018207e00a) a2bZ)
 (a2bU 0x8d0c4a6ceecb080ca870e84a246862421803221109084c20a4089061054007e00a) a2bZ)
 (a2bU 0x2195c1951161d81950c95a1dcda08c504c8426a1d950c40a78480dcc33a1a810ccc501a967845301299088334f0c68a205298a06699e0d5040996920cd3c31aa1082a61819a68735421047e183809405121090c109406202c007e0e9) (a2bN a2bZ
 (a2bU 0x10ca0ca8b0eea90c0ca870ec686246424218114412050a0a089028c061052007e00a) a2bZ))))
 (a2bU 0xc4e2e0c6a0ca86ac90e8f02d30e4686a24421512eca6842043640aa25d94d080486c80d4c3b2a19080bc842a987654320117908374f0ca684204b980ae9e194d080497300dd3b42299080d2442ba7684532011a488356f0c68a4204b4a0aade18d1480496940cd43b22990810b1829a876453201216303530eca684201ec50aa61d94d08043d8a0dd3cb1a28901230c2ba796345102246183821441110a1094062048807e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeca0cac0ea4ad04f086e70a86824284621821405203140c08a408906101a007e00a) a2bZ)
 (a2bU 0xca10a6cc06aeea8ae6cec868264428421811421241088c0290454032029007e00a) a2bZ)
 (a2bU 0x19418415d91d20d589a10da461d0c8494c42a59e114c80601420dc4bb29a010c8d501b978645310291450356cf08a62410b09069e6190d4409f08c0dcc33a29810bcd141a978654312041c183811405241120c089408a061007e0e9) (a2bN a2bZ
 (a2bU 0xce0ca0ce488eca704ed0a8e8642264a21841405203110c08a108a05202c007e00a) a2bZ))
 (a2bU 0x1205e19141d9055d901194e1cd94c8c84842a61d914c8417a600bd4b41aa009305841b9a8653410260a903174cea86240c58c06ade190d40498a940cbdb41a2881315141698ab543120628183411221140c40a108a048430807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10ea8c08e6e90ca0ca8ca8ae626442c64214052110c0c10a088a054032018207e00a) a2bZ)
 (a2bU 0xcace206c2eaf12c904f08ac8426a64821805421211140c10a088c06021a007e00a) a2bZ)
 (a2bU 0x15d8196195d010995dd610e618c90c488c442a59e0d148060c420dcbb421a810c184419a8765341027ea60374f0c6a8024fd4a069e25914c842318c0dc4b3a29900bb0141a8697543021760183811421241104c40a0892049007e0e9) (a2bN a2bZ
 (a2bU 0xecaad0e806eac0e8cca8a90e2864462421809421241084c409106103021a007e00a) a2bZ)))
 (a2bU 0x10c2af06ce0ca860c86f08c50b27024846a422152f0c68a42073280aa5e18d14804e6500dbcc32298901c2502b7986453102384a036cf3068a2406a510ad9e60d14408d4a20c53cb2a18901302828a79654310226050334ed0a8624023c90a69da150c40847920d3c4b1a28901a7182a789634510234e303512ec68a24021450aa25d8d14408428a0cc3d32298901800c2987a64531023001838092111210c0c2091064007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcf00cae0c8ae46cb0c67250884a2642281811405241108c2094088261032007e00a) a2bZ)
 (a2bU 0xc4eaf0c8084ece6c0ca8f0a66a82246421805441221108c208c051030229007e00a) a2bZ)
 (a2bU 0x1901940d2189dda14c96119d60cd4485084299e60d1480608440dbb44a1a810c10441a89764532106c260370d2e8a64209cca06e19e514c841e2920d344baa18903c5181a68795431204e62838114412050a0c08a2094019007e0e9) (a2bN a2bZ
 (a2bU 0x10ca0eca6eac4a10e508cca864826826241811441221108a029406104841a007e00a) a2bZ))
 (a2bU 0x218d5591c1d188c09d9da11950c508c49442e619cd1484215600bd4b41aa100a00841b9a864530123d2903572eca68402e04a062e59d0d480614920cc5bb1aa0093a9181a8b6754301266e283409211120c10a208c064018407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8a06ce7028cb02e870b0e8c2c64a844218034212050c0c40a0892061019007e00a) a2bZ)
 (a2bU 0xc0ac0c48eeb06c2d06b250e82a84664821803441221105090c20a4091060807e00a) a2bZ)
 (a2bU 0xcae0ac40ce62ca68ce30ae4248686a4218114412090a0c029045103202c007e00a) (a2bN a2bZ
 (a2bU 0x4ecec20ca8086ecce6912a2e862aa46421821441211102a4090489062050807e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRLLLR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0cae08accf0486b2690d04886a4242621841405221103090c1092088864007e00a) a2bZ)
 (a2bU 0xece0c6a0ca84ec2ae8ccf0646a8824261821441211088a4090450249032007e00a) a2bZ)
 (a2bU 0x55c20d51ce1955d201194e611d990c848842a619d50c841d3c20dc4bb1aa00947d501a89765342017c0902f512c86a025170a066e19d0d404914120cc5bb1aa10824d14198a76543120578183811421241104c408a061030807e0e9) (a2bN a2bZ
 (a2bU 0x8c0620e68aae8ccb06830e6a264c48421805441221108c20a028c049031007e00a) a2bZ))
 (a2bU 0x11d49c19141d1459515906209d858c8cc8421e69950c84141c40bc4b529a090283841a9b673452015b6a0372ed4a86402aa11066add8d500856d980cdbd329a010aa8281876a93542103bc183809405240c409204903102a007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x104c02cf06ced0a80ca870a24a826648421803441221090a409048a061050807e00a) a2bZ)
 (a2bU 0xca4ece0c8ab0c88d0730ce6846262a241811405241082c20a0894051032007e00a) a2bZ)
 (a2bU 0x15d9c19514d9e010d5e108d26188d084845822a5d94d0805ebc20dc53b29a010cb6501a98764351207e2902f512ca682051a4a066a1d914c8058b120c4dbb1a2810b35141a9876354210692183811405221108c408a061034007e0e9) (a2bN a2bZ
 (a2bU 0xce0c4a8c70e0ca8af0c50e688a624264218114052031090a0c2094064029007e00a) a2bZ)))
 (a2bU 0x2c50e870ece0c6a0ca8f12ac72b084a8624421350eca6842043220a6a1d94d080486440cd433a9a1081108429a867534201221083750ec6a842043120aea1d8d5080486240dd4339aa108110442ba867354201220883156cea864206f4c0a2ad9d50c804de980cdd33aa19081362429ba6754320126c483156ec86a42023860a2add90d4804470c0dc4b3aa190807e0c2b89675432010fc183811421240c40a2051028807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2ec6e0ca8a10c466f02cb084a684c42821803441211121084c08a2094049007e00a) a2bZ)
 (a2bU 0x10a20ec4aae64c0a2f08eca868c46628241841411221108a109206024841c007e00a) a2bZ)
 (a2bU 0x18819418920dd161c9a1d4da1d1144c4c84299e60d148055dc40dbb449a2810abb441a89765432104fa60370d2e8a6420e7ca06e19e514c841fe120d344ba298903fc181a687945312073e2838114412050a0c08a4092019007e0e9) (a2bN a2bZ
 (a2bU 0x2e0c68a70ec0ca890e62d0aea86c4244218114212031050c0c4092060829007e00a) a2bZ))
 (a2bU 0x1a0d21dc195080e19520dc61d58d14885842a61d950c84209600d4bb41aa00940a4418b9763540127d260316d2ea86204d44a05e2a58d50480fb8c0bc4b51aa0903cb1417869a35412073a183405221141090c20a4091048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x60caa0e48ec870a9306ce5068c42a642218094112031050a0c2094089064007e00a) a2bZ)
 (a2bU 0xec60cac04e28eb0ace32c5068a24642861821411241102c08a0489054032007e00a) a2bZ)
 (a2bU 0x1819415da491d1a0c5a520e254490548cc842a59e10d440a6f220d4c3b1a28094e9301a978635401291c50352f0c6a82050489069e258d5040a078c0d44bb1aa081417141a87963451029d01838054092211110c0c10a4092007e0e9) (a2bN a2bZ
 (a2bU 0x10ca0aeec30aae8c0ca86f0262864648421811441221082c089048a061034007e00a) a2bZ))))
 (a2bU 0x100ca2e0c6a0ca868b122e6b0ed0ec88642442134ed0a8642041680a69da150c80482d00cc3b51a29081838429876a345201307083750ce8a62402e580aea19d14c4085cb00dc4b3a29908184502b8967453201308a0316f4ca68240550a0a2de994d0408aa140c3d4b1aa0900ac18287a963541021583032f4d0a6824029450a5e9a14d0408528a0c3b559aa0901030c2876ab3541022061838412111209108886404a007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xecaec40c6e80ca8a86d090e48246a62421821409141084c40a0289061032007e00a) a2bZ)
 (a2bU 0xeca0ca6ef0c8a08acca8ae688624244621841421209090c10a045023401a007e00a) a2bZ)
 (a2bU 0x1d8419500d921d61199160a4a05d48d08c442a25d8d148424d600dc4b3aa18902d74418b7963451027ba503172ec86a240dcc9061ee58d14086368c0cc53b29a0093791417a8963540214361834212051110c0c08a2094061007e0e9) (a2bN a2bZ
 (a2bU 0x8cec60ca8eca706ca910e8aa624824421811441221102a409048a061048807e00a) a2bZ))
 (a2bU 0x1d981cc9c195114e1da10d61c8d0c8454842269d914c841b7480dc4b3a9a081368501a97864531206d890314f2c6a80427e4a0669da0d14049b0920c53b4a1a8903551417a6894351206881838054411110a0c1088862034007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca0ce4ab0c6a0ce8e4d0e868264264821805409241082a109206205101c007e00a) a2bZ)
 (a2bU 0xaceeca0ca608cae4f0c70eac4862286421805421241090a089108a060254007e00a) a2bZ)
 (a2bU 0x19e4195da14815d90e449606251c50c8c9042a25d8d1408607c40dcc33a1a810c0f441a987635412096c503530ce6a82411fc906e25d94d04823f8c0dc4b3a9a0904b6141a98765431026c61838094112210c0c40a1092060407e0e9) (a2bN a2bZ
 (a2bU 0x10c2ec808acece6a0ca870e2aa4866242418114092210c0c20a4088250431007e00a) a2bZ)))
 (a2bU 0xea306ae90ae64e90ac0ca875304c2864c4221712ec6a842077300ae25d8d50804ee600d4c3b1aa108133842a9876354201267083712eca8624023910ae25d950c40847220c5cbb21a9081d72828b9764352013ae503172ec86a42067090a2e5d90d4804ce120c4dbb2299081d718289b764532013ae303136ec8a642067050a26dd914c804ce0a0c5d3b1aa0900880c28ba76354102110183421211140c10a2090864007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x42eec60a6e80ca86ecaf302cac68248421809421205140c4092089061030207e00a) a2bZ)
 (a2bU 0xeca0ce26e90ca0c82ca8b0e682644a6421841421209090c02a2051034018407e00a) a2bZ)
 (a2bU 0x1d58195191e14160d1da1d4a1c8c84d0c8442a619d50c8066c600d433c9a288140c4418b97635401258c60316f2c8a604332ca05ea618d504818f0c0bd4b41a28904ad1417a689345120550183409221105090c20a409104c007e0e9) (a2bN a2bZ
 (a2bU 0xae10a2cec6ac0ae28eaca868264468421821441205088a1094060252019007e00a) a2bZ))
 (a2bU 0x1d501d45c1951961cd6118a04dd84d0c88426a1d950c40a20c80dcc33a1a810c3f501b968743501287a90334d0e6a82047d0a0669da0d14409c5120cd3b41a29082781419a6873542104cc183809405121090c108c062034007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x80e6a8e069090caad0e70c68ca62424421803405209121090c10a205402c007e00a) a2bZ)
 (a2bU 0xece06ca0ca88caecb0906ea8624424261821441209090a4091052048230407e00a) a2bZ)
 (a2bU 0xe2c0a6f04eaced080ca8d026486a2826418054212090c094089060251032007e00a) (a2bN a2bZ
 (a2bU 0x48e06ced0a606a8eac930e8aa2c6824421809421241104c40a0292061019007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRLLL : E19B.Tree :=
  a2bN a2bTRLLLL (a2bU 0x140a18194ddc19520928d94da5d0a551e10c48442a5a1d14c8402ec4254b43a2989005d882a96874531020bb10334cf086a420176112699e10d44802ec214d33c21a88105d841b98675432100baa09730cea8624017540ae619d50c4082ea80dd3b41a290805d444ba7683451200ba88574ed068a2041751066e1d94d08402e9824dc3b29a09005d3029b8765341020ba60356f0c6a8420174a12ade18d504802e94155bc31aa08105d281a9876543210094309530eca8624012860aa61d950c408250c0cd433a9a10804a1449a867534120094285350cea68204128506e9a1cd50840250625d3439aa09004a0c2ba687354102094183811421240c4092049007e367) a2bTRLLLR

set_option maxRecDepth 100000 in
private def a2bTRLLRL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xb0e904e86e70ac0c8a6f2c8a6c842a4221821405241103090c40a1090862007e00a) a2bZ)
 (a2bU 0xceaa0ec90e2cec860e828ca668244246a184141122108891088460252034007e00a) a2bZ)
 (a2bU 0x195d418a1c19511e18e119661d4904c8c4842a619d50c049c8420d45bb2a1810c73501a98763541207ba902f730c68a4031b8a066e19cd1404912920c4d33a9a010baf141a98763542106b2183811405209120c208c064031007e0e9) (a2bN a2bZ
 (a2bU 0x60ecae0ca80a8cc502c4eeca4282664a81803409140a048c05104a032029007e00a) a2bZ))
 (a2bU 0x1c190c09c60195c55d19952610dd4850cc8421e69914c48167440c4d3b1aa00924a841b79a654312059c903734eca680249291066add950c48151180c5bd32a1881214241a7b865430123c8283811441220c20a4051030418807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc4eec80a6ce0ca88ead304e6a862462241803409205120c2094089064031007e00a) a2bZ)
 (a2bU 0x2cec80ca68af0cf0c2ad086a864264421805441221110a109408886024a007e00a) a2bZ)
 (a2bU 0x2059c194959e101950d0dda21c850c944c842269d950c841b7c80dcc3b21a810cba501a869734502196490334f0c8a6420c7ca06699e150c049b2920d43b49a2810baa141a76983450216681838414051110a0c1088862034007e0e9) (a2bN a2bZ
 (a2bU 0x102aac70e0e8ca1042a48ca8684c6246e21809403241104c108a06203101c007e00a) a2bZ)))
 (a2bU 0xea2c8acee0ca8a10c86d02e53064a64842621730ec6a84206db00ae61d8d50804db600d4c3b2a19080fb842a98765432011f7083730ec68a4204c510ae61d8d1480498a20cdd3b2298901b43029ba7645310236860356f2c8a64205aca0aade5914c804b5940dbcc32a19080f6182b79865432011ec303750ec68a42060850aea1d8d14804c10a0dd3c31aa1081460c2ba78635420128c183441221110c08a4092049007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4c0ca082cecea2a6cf30e468a62642481805411209140c2090289064032007e00a) a2bZ)
 (a2bU 0x10ac0e4cb0e6ccea80ae4ca868462268241811441221108a0494052048229007e00a) a2bZ)
 (a2bU 0x1d90d8614195181c85611ca0d1d44890cc42e619d0d40854d600cdc3b1a2900a9aa01b8a694351027368831752c68a024e6ca0662dd94d04091a0c0c4db39aa009234141987ba5432105ee1832111410a0c10a4090862048407e0e9) (a2bN a2bZ
 (a2bU 0xe280e8ca8a2e0ca850ed08ac4c6a6246218054212091409108a06104c030207e00a) a2bZ))
 (a2bU 0x195c08581951d19605920ca15cd0c48d48422699d4d0481ebc80d4b439aa108269601a86793540127a888334f0c86a204f30a0669e18d148418a8c0d4bb41aa108212141a968735421047c183811421109084a409206104c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x104ce2c0ae6ccea8102e4ca86a268846421803405211140c10a089204c02a007e00a) a2bZ)
 (a2bU 0x24ec80ca90cae68e6a2a50ea68c246421803405241120a2094089061048807e00a) a2bZ)
 (a2bU 0x1a591c41d915c194d6188d2605094904cc842a61d8d5040a6e240d4c33a9a0094ee4419a8763541029dc503350cea68025370906629d8d5040a698c0c4d33a9a0094d3141a98765431026041838094052111210c0c10a2064007e0e9) (a2bN a2bZ
 (a2bU 0xec8ca90e0ce620ea2ca88f062a64468421821441209084c1094062030219007e00a) a2bZ))))
 (a2bU 0x10c288acee0ca860c6f0a904ad0e4246a426216cf1268a4205c700ad9e24d14804b8e00d4b3c1aa1080cfa02a967835420119f4036d30ea682405c140ada61d4d0408b8280c5bcb1aa09013a2828b79635410227450352cf66a842024090aa59ecd5080448120c3dcb2a189008218287b965431021043030f2d46a842056050a1e5a8d50804ac0a0dbb451a29080ae0c2b768a34520115c1832111410a0c2091088864007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x104c06ef0a62cae80ca86e6a4a862c48421803441221090c089048a061034007e00a) a2bZ)
 (a2bU 0x10a68ae0ec8aa4ec10ce4c8a6c482264621811421241108c40a2088451028207e00a) a2bZ)
 (a2bU 0x9c5c190cd619c1951e1054e521950d848842a61d950c84143420d44bb2a1809493501b987645320176a88314f2c6a8024a60a062a5d8d5048115120c3d4b2298812ce1818a7964351204b2183811441205120c2094061028807e0e9) (a2bN a2bZ
 (a2bU 0xa2e06ca042e6ca86ec8f0ac4c6882a4218094212050c0c1092054030229007e00a) a2bZ))
 (a2bU 0x1d5a1589dc19501920d591491e0d04c8c48422699d4d048195c80dcbc32298092ef481a867934510263488334d0e68a420c60a06299e54d080595120cd3c31aa09030d1819a768354120650283811405121088c40a206101c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8e06ca6030ad0e8b0c8682f02ca4684421803421211109084c10a204c034007e00a) a2bZ)
 (a2bU 0xeca80aec0cea6b0ecca908e628644624218054412090a0c1092060234019007e00a) a2bZ)
 (a2bU 0x1d9419515e1181218dd6098da1c8850cc8442a5da150c04a76e00d433c9a280944c4419a87635421085c60334f0c8a6204d74a05ea258d148418c8c0bd4349a29083ce1417a6983452106ee183405209121090c20a409104c007e0e9) (a2bN a2bZ
 (a2bU 0xc20c8e2a8ec06eca8cef08aa684462421821441211108a029046204901c007e00a) a2bZ)))
 (a2bU 0x69302ad02e048eae06c524c9112ea64ca68221512eca8642022620aa25d950c80444c40d44b3aa1908089842a8967543201113083730eca8642022520ae61d950c80444a40dcc33aa1908089442b9867543201112883374ec86a2403cca0a6e9d90d440879940cdd33a1a8900f32429ba674351021e6483156ec86a2403cc60a2add90d4408798c0c55b3a1a8900f31428ab674351021e6283811421240c40a2060819007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca06cce8c906ee5309304a686424a22a1811421241084c02a2094060851007e00a) a2bZ)
 (a2bU 0xe8c0ca0ca862cf0cb0e908ae2a466844218052111410a0c40a2088860251007e00a) a2bZ)
 (a2bU 0x204d99d501d8d4959c1194e61c49144c9042e61d8d5084264e00bc54b29a08125d881ba8695430124ba883156ec68a241324c06ade5950c0492e940c3db4a9a08125d1418a976345210980183441209090c04a409204a031007e0e9) (a2bN a2bZ
 (a2bU 0xacec80ca8cae30e9027086c26846a4421803409221104a409108a06104c007e00a) a2bZ))
 (a2bU 0x2149a10dd95d1ce1941950e1d08d04494842a619cd1484218e00bd4c31aa0813bc881ab867534210726c02f74d086a204f20906a6dd914c409990c0cc5b3aa180933c141896ab5340213f81834112210c0a1092088464050807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa6e8e0ca88106cac506f0ae4c642842a21803441205121090c20a4091048807e00a) a2bZ)
 (a2bU 0xeca0a8c4aec8d0e60ca8487064822e264182140924108494089060251032007e00a) a2bZ)
 (a2bU 0xec6ac0e68ea4c046f0e6c8a428a282641809203110a408906205044c01a007e00a) (a2bN a2bZ
 (a2bU 0x2e08c66ad0e0ca890ae30ec6a86c4244218034052211110c0c4092060829007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRLLRR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xd0c60cea8e08c6a8c6510e648642a4a221841421205103090c1092088864007e00a) a2bZ)
 (a2bU 0xca0ca0aec4ce4a90e6d0ae62864684221805441221090c10a0292048834007e00a) a2bZ)
 (a2bU 0x1d2194195018d5dd5a0a11a25c8c84c4c9042e61d914c84234e00bc4d32a1900b15841b89a643501242488336f4ca8642121ca06ae5d8d5008642920bcdd32a19084861819ab7653401265c283409241120c04a1094062019007e0e9) (a2bN a2bZ
 (a2bU 0xacf0c20ec688eac0c8a70e2c8264a46421805441221108c10a028c04a031007e00a) a2bZ))
 (a2bU 0x2119415d21d951159c1e0d9194c4c8c884426299d50c08578c80d4bb429a0092f0841ba8764532015e2c036f30c6a8204bc1205ee5a10d480573120d4dc31a2810ae6181698ba4532105d8183811441120a208c061050828407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8cca40ace0ad08d0e870e8664a28624214092051410a0c40a2090289061007e00a) a2bZ)
 (a2bU 0xae84aee0c8a0cae6ca8e8730c624286421811441221104c08a4092061018207e00a) a2bZ)
 (a2bU 0x15c6150115d9c1914da0c966085d8c9084c42a5a1d14c84269420dcc3b2299084d4501b978654301299450336ed0a86204908906a5e1914c40a5c8c0dcc3b2a1809267141b86974351025e4183805421211140c4092089060807e0e9) (a2bN a2bZ
 (a2bU 0x8f0c890eaae90c0e630ca86a6c4624421811241121084c20a0294061048807e00a) a2bZ)))
 (a2bU 0x100ac4e10ac0ca86a2c90ed0e68f04a2684642152f0ca6824071280aa5e194d0408e2500d434baa19081c0882a8697543201381103730ec6a824071180ae61d8d50408e2300dc4b3a299081c0502b8967453201380a0350cf6a8624056490aa19ed50c408ac920d35c39a28900aa182a6b873451021543036f4d286a2404e050ade9a50d44089c0a0c3b549a28901380c2876a93451022701838092110a09108c064052007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10ca0c2e70c8b0e60ca86e30c6284a484218114412050a0c089028c061032007e00a) a2bZ)
 (a2bU 0xce4e08c40ca8c70eae8ab08ea682264241811441221108a029206104841c007e00a) a2bZ)
 (a2bU 0x1c1905c10481c4a1951a144e10d54c98d0842269d950c805b6c80cd3c321a8813aa881ba78653410250690374ed0a68024d911066e99cd5084265980c5bb51a28092a9241b987a354201624183841421090c04a085103402a007e0e9) (a2bN a2bZ
 (a2bU 0xecaa0ec808aec70ceca8d0ae26844624218094052410a0c1094062030219007e00a) a2bZ))
 (a2bU 0x18159cd0e159dda24d41a091d209084d48442a619cd5004a01300d33cc1a2881413481a89673540127d660350ed268a024d409069a61cd50049e90c0d3cb41aa009217141a67893451027481838414092051110a0a2089054007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0cad0ea8810a6e506ecae8c842a664221805409221111082c20a4089054007e00a) a2bZ)
 (a2bU 0xc0280ea648b0ecd0e2b27084a8642c4621805421211109082c10a2094064007e00a) a2bZ)
 (a2bU 0x59c19415d9119e09e0d58d2a4a10d488c442a25d8d5080640c20dc4bb29a010c81441a98765432109f2503530eca8642124c906a25d950c8427c0c0cc5bb21a908475141a98764532108ba183811405241120c08a2094061007e0e9) (a2bN a2bZ
 (a2bU 0xce6b0ce104c0ca8b0c848d0e8a62424621811403221109084c20a4054029007e00a) a2bZ))))
 (a2bU 0x108ead092eae0ac480ca86acf0506ce264462212f50ca862403ba40a5ea1950c40877480cbc532a18901a4882978a654310234910374ed08a62403b980ae9da114c40877300dc3b52298901a4442b876a453102348883174ec8a6420510c0a2e9d914c804a2180c533c9a29080ed2428a6793452011da4836d52e86a4203b460adaa5d0d4804768c0d33dc1a28901a30c2a67b8345102346183809421090a409105402a007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc8eeca0ca8206ecaed0890e626a4864421805411221140a109208886024c007e00a) a2bZ)
 (a2bU 0x10caec20ec8a802ec70caca8682646a4421811441221102c08a408a061018407e00a) a2bZ)
 (a2bU 0x215199161c11941519d950de0d0c484c8842a25d950c84253600bc4d322980931b881b986a5431026368833714c68a4028fca06ae1a4d1440a54920bc5cb21a8094a918178b6a43502147e2834212050c0c08a4092061019007e0e9) (a2bN a2bZ
 (a2bU 0x10ac0ec2acae6a02cf08eca868246648421821411241108a109046024a01c007e00a) a2bZ))
 (a2bU 0x15d9c1951961c4120dda105521cc50c8c8842a259d50c805c6c80d434baa1809384481a8679345102406883152cea68204e54c06299e50d4805ca120d4bc31aa1083711819a687345120700183811405121088c40a205102c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2e0ca0a90cce688ecb30e2686a4264421809405211140c4092089062030207e00a) a2bZ)
 (a2bU 0xc4ca0c4e8e0ca6b064c50e8a8266482214112211050c0c20a1094088860207e00a) a2bZ)
 (a2bU 0x149d60d95d0e01951a0d1e6108d18c4488425e2994d080662c40dc4bb2a18903ec501a89764530214e6882f730c86a403220a066a1d8d50085b6120cc53b1a29083bd141a89765341205281838114052410a0c4092060831007e0e9) (a2bN a2bZ
 (a2bU 0xae8ed0c6e6b08c0c8a70ea2684ca42241821441105090c02a409086104a007e00a) a2bZ)))
 (a2bU 0x19421d45014ddd48521a14dd189048c8d8422699d0d480513c80dc3cb1aa0109f3481b867953420142a88316f2ca6804280ca066dda0d1440910920d4bc31aa010a01181a976843502143e283821441105090c08a406101a007e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x460ca0c28e8ea2a8ed306e48ac2642461803411241120c4091088462030807e00a) a2bZ)
 (a2bU 0xec604e2c0cae2ae8cca9306ea4288664218054092410a0c4092061030219007e00a) a2bZ)
 (a2bU 0x105d5894e45e0120d9e520da1d4d949048429e1a550c4816f420dc3cb2a19082de481a89765432104c260350f2c8a6421090a06e1da550c48212120d3c4b2a1908424181b7869453120848283811421241108c40a2088419007e0e9) (a2bN a2bZ
 (a2bU 0x4ce0e6ca6e28aed00ca830e62a86484c21809441221104a408905104a030207e00a) a2bZ))
 (a2bU 0x19501d88195c5cd6192058e095c508cd48422699d14c80561480dcc3b21a90844a501b876935410286c88336d0e8a6240a04a066dda10d4480f9920c4bd321a89024f181796a84351204a61838054111410a0c089106202c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x24eec80ca08eaca6e8d50724a86c624421811441205120c20a0894061050207e00a) a2bZ)
 (a2bU 0xce808ce50c24f0ac0e628ca66a24a268418414032050889108a061052034007e00a) a2bZ)
 (a2bU 0xc2e0c6a0c62eca8aec7086e8a64428421841421209090c029045103402a007e00a) (a2bN a2bZ
 (a2bU 0xcea0caeac506eac0a8d304e88246642821805409211140c2090289064032007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRLLR : E19B.Tree :=
  a2bN a2bTRLLRL (a2bU 0xcb122e8c70c062e050e8aa907306ec486a242152f0c8a64203d220aa5e1914c8047a440d4bc321a9080db842a97864352011b708372f0ca864203d120ae5e1950c8047a240dcbc31a29080db442b97863452011b6883174ec86a4203ccc0a2e9d90d480479980cdc33a1a8900792429b8674351020f2483174ec8a64203c860a2e9d914c804790c0c5d3b2299080ea1428ba764532011d4283811441220c20a4050819007e208) a2bTRLLRR

set_option maxRecDepth 100000 in
private def a2bTRLL : E19B.Tree :=
  a2bN a2bTRLLL (a2bU 0x15d841ce14e1d9509a151c1261da5504d0c884426a1d90d4840355024d43b21a89006aa029a8764351020d5403530ec86a4200ae212a61d90d448015c4154c3b21a88102b881b8a674352100d4a09714ce86a2401a940ae299d0d440835280dc4b3a1a90802b444b8967435120056885712ce86a2040ad106e61d94d08402b9425cc3b29a090057282b98765341020ae503730cea684200ec912e619d4d04801d9215cc33a9a08103b241a8976534210076309512eca682400ec60aa25d94d04081d8c0d44b3a9a108057144a89675341200ae285512cea6820415c506a61d950c8401286254c3b2a18900250c2a987654310204a1838112410a0c4092061007e367) a2bTRLLR

set_option maxRecDepth 100000 in
private def a2bTRLRLL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xea8ee0ca80850ca470cd0e646826a24214092111410a0c40a2091088460207e00a) a2bZ)
 (a2bU 0xc60e2c4cae80ca4ae8d062ea2846864218054092210c094089061052030207e00a) a2bZ)
 (a2bU 0x159c19514189d21d8da10d615c8d08448c42a619d4d0841c6c80d43cb21a8109ec481a8679345102840883172ce6a82050ccc0669a1d0d4841c8940d4bb41a28903da1419a6873541206fe183821405111088c10a404c032007e0e9) (a2bN a2bZ
 (a2bU 0xea6cec8680ec60caeca86ca428a422641405209090c20a409024c03101a007e00a) a2bZ))
 (a2bU 0x1c11855da0c19509a05d21da10d494c50c8422e59d4d080550500c3cb52a19009f0841ba896354120504903750d26a8024b1d106ae6190d4408f0140c55cb1aa010a5f1818ab69354021586283809221140c20a046104c019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcae90eac0e4ac0ec46f0ca862864642a21841403205088c209106103401a007e00a) a2bZ)
 (a2bU 0x2eec80ca6e8b0cb0c870e2ca864246421805441221090a1094088860252007e00a) a2bZ)
 (a2bU 0x2185c18d4d261c1950d61d91c619148c48842a619d4d0841cb480dcc3b21a810c58501a879645301296690316f2c6a8204ca4a06299e4d14409af920cd3b41a29082741419a67835421057a183821405109090c108c062034007e0e9) (a2bN a2bZ
 (a2bU 0x10acaec0eca8e0c8a906cca868624264421811421205102c08a408a06101c007e00a) a2bZ)))
 (a2bU 0xcb0e8ecae0ca8a10c870e84d26ae464242621530eca864206cf00aa61d950c804d9e00d4bc329a1080d6842a97865342011ad083730ec6a842035910ae61d8d508046b220d5c3b21a89014a302ab87643510229460336f0c68a240528a0a6de18d14408a5140cdc3b2a19081291829b876543201252303730ec68a2404fc50ae61d8d144089f8a0d4bc321a89013f0c2a978643510227e183441211120c20a4091048807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce20c40caae90c702cf3084aa864628421811403241120c04a2094060849007e00a) a2bZ)
 (a2bU 0x2ef08ea70c0ca88f026ad06a86424c421805411241120c20a109084c028207e00a) a2bZ)
 (a2bU 0x1d5a09da14415181950e09d6059cc5090c84262dd8d508421ec80d43b4aa1809278841ab86753421087ac036f12c8a60249e1205eea590d44092a140c55b49a288125414169b8a453102968183805441120a208c060849031007e0e9) (a2bN a2bZ
 (a2bU 0x2c0e6ca8ce20ca8ca8f0ea68a642446218214112411089408906025042a007e00a) a2bZ))
 (a2bU 0x1d9051e18195011d95a1cc84e1cd48c54842a61d8d50085e7e00cd43b1aa100a6da01b98a64530216f4903370d4a68402f38905e2e58d50805a30c0bcdb41aa0092821418ab975342013ec183221141090c40a048a060851007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0e290e90ac0c6aae8cd3026a286464421805403221141090c10a4052030807e00a) a2bZ)
 (a2bU 0xeca0ae2d0e280ec86ca92c68862446a421821441209090a409106045021a007e00a) a2bZ)
 (a2bU 0x145c115819515a11cc9a0de05148d1c4c8426299d4d084278480dcbb41aa0814f1601a879635410299890314ed268a025330906a5e18d504818d8c0cd3b41a290831b141a9678345210952183805409121090a208c061054007e0e9) (a2bN a2bZ
 (a2bU 0xcaaed0c8ae0cae70e8cf0a88642264421841421211088c10a0288454032007e00a) a2bZ))))
 (a2bU 0xc2e4e0ca8e8b0c6610c82ca50f06a6a82442134ed086a42020680a69da10d480440d00cc33d2a19080f88429867a5432011f10836d30ea6842049540ada61d4d080492a80dbc4b2a190808d482b789654320111a90316f4c6a8240518a0a2de98d50408a3140dcb3c1a2908117242b967834520122e4830f74ca8624049060a1ee9950c408920c0d3cb41aa108166142a79683542012cc283811221140c2088864019007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce2eca0ca880d026af0d08ae86a4624421811409241120a2094088460249007e00a) a2bZ)
 (a2bU 0xec60e42ca2ced08a0ca690e4a8428664218214052410889108c061052030207e00a) a2bZ)
 (a2bU 0x1c158c0d9c41849d9515e11a1cc890550c8426299cd1484248c80cd3b42a1900bda841a8b765342015a8a0370f2c86a4029ed2062e5d914c4092d940d5cb3a1a80925324176a8b4531203d0183809421140c4089061032028407e0e9) (a2bN a2bZ
 (a2bU 0x90f06a0ce8aec6410e648ca6c6244822a18054212110c0c10a0292048834007e00a) a2bZ))
 (a2bU 0x1960158c194dd4e1c99d18a15d050c890442629d950c8417b480dcbc329a100b25481b976835420164c88336f0c68a240c68a066dda10d448190120c53cb29a0903061818a76953412061c2838054111410a0c08a4062019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe0ca8e0ca8b0c8e8690caa6e64224624c18094032049108c05404a032029007e00a) a2bZ)
 (a2bU 0x4c0ca0ec8ad0e88e6d30a46826a642421841409205110c2090289064032007e00a) a2bZ)
 (a2bU 0x2185c1951161d81950d8a05dce088d504c8426a1d94d04821f480d4c339a289043b501a96784530129d688314d2e6a8205088a06699e114c40996120cd3c31a29082541819a678354120462183809405121090c109406402a007e0e9) (a2bN a2bZ
 (a2bU 0x2e0c86a70ce0ca890e62cf0aa86c424421811421241103084c4092060829007e00a) a2bZ)))
 (a2bU 0xc84ee06ca810ca2ec470b062c70e826a844212ed50a6824070220a5daa14d0408e0440cb3c52a18901c08429678a543102381083750eca8624070180aea1d950c408e0300dc533a9a0901c0502b8a67534102380a03134ce6a8420564c0a2699cd50804ac980cdbb41a28901572429b7683451022ae4832f70c6a824055c60a5ee18d50408ab8c0dbb549aa1081590c2b76a93542012b21838094112209208905402c007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4d070ce0c6a0ca6eca92a90ea286824421811405221140c40a0892061018207e00a) a2bZ)
 (a2bU 0xc20caacf08c90e2708f0ea686a4264421811409241082c40a209046101a007e00a) a2bZ)
 (a2bU 0x195c195521d815d91e4920e5a0c90c848c442a25d8d5084206c40dcc33a9a09040d441ab87634502155e503570ce68a0432f890662dd90d48065f0c0cc5b3a1a900aaf141a89764532106c41838114412050a0c08a2094061007e0e9) (a2bN a2bZ
 (a2bU 0x10c8a8d0e0eca808ece6cca86642a246421805441209102c108a06203101c007e00a) a2bZ))
 (a2bU 0x1c191559e0819519609d1ce211ccc4850c8426e19d0d484216d00c3cb52a1881322841b9a7645312058e903730d46a8204e211062e6990d4048ff940c4dbb1a280933d1818ab67534102492283809241120c04a206104c019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa8e0640cae906cea8c6e9304c62428a421803405221140c08a4092061019007e00a) a2bZ)
 (a2bU 0xc4e0c6a0ca8ce6a70ce508e862a4242818114212090c0a4090251048432007e00a) a2bZ)
 (a2bU 0xaec10a26af0c8e4c02e4ca6882644c6821841421205088c1092054031028207e00a) (a2bN a2bZ
 (a2bU 0x24eec80ae6c86ea0ca930c4ea8c6246421841421211102c08a2089054030407e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRLRLR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0aceca90c06508b0e86904e86a4242621821411241105082c40a1088852007e00a) a2bZ)
 (a2bU 0x90e0ca80ac862eac2eb08ae62c442468181144122108890288461052034007e00a) a2bZ)
 (a2bU 0x18dc195c09914de11925a0d661c91484c8442a61d950c4820ac20dcc3b1aa108480501b97863541028ea50374cf06a8042e8c906a61d950c8062f0c0d44b3aa18093b6141a8796543201454183811421241108c4092088461007e0e9) (a2bN a2bZ
 (a2bU 0x60ec8e0ca806caa4c2caf04642a26488e18034090a0a049405104c032029007e00a) a2bZ))
 (a2bU 0x1901c409d595218dd9e10e5e0554c8508c42a619d0d44815dc20dc4bb29a100adf5019a786453021564503750eca68024a249069e2594d0049560c0dc4b3aa1809272141b97865431203c2183811409241120c409048a061007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc40ca0c28ee86c8ec32a7048a266424a1803411221108c40a1088452034007e00a) a2bZ)
 (a2bU 0xeac30f2a108e08ea6ca8eac6862446c421821441209090a4091060452018207e00a) a2bZ)
 (a2bU 0x1599d0dc1951020d94ca19e15c8c85085442a61d950c84274600dc33ca1a8094044419b87635402179860314d2e8a6024cd4a05e629950c085828c0bcc3529a010bcb1417968a45312065c183441205121090c20a4091048807e0e9) (a2bN a2bZ
 (a2bU 0x24ce8a0e86cf04b028e70e8ac86264421803409241110c04a209404a029007e00a) a2bZ)))
 (a2bU 0xe084ce06ca0ad0826d082f0ca4e70826a844214cf30a6842062a20a99e614d0804c5440d3b44aa190818a842a7689543201315083730cea6842062980ae619d4d0804c5300dc4bb2a190818a502b8976543201314a0356d0e6a82405a0a0aada1cd50408b4140d4bb41aa090142242a97683541022844834f30c68a24050860a9e618d14408a10c0d35bc1a2890168142a6b783451022d02838094212109208906401c007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2a8ee0ca8050ca6c690f0e82c684a42621803405221141090c20a4088851007e00a) a2bZ)
 (a2bU 0xeca0b04c0ce426e2cca930e8268486a4218054092210c0c409106103021a007e00a) a2bZ)
 (a2bU 0x141da0a15d9da119cd42151d950c4c8d084426a19d0d48062d500cc5b3a29908392901b87963452016bc90372ed068a4029bd1066e9a10d4049df120c4dd3229810a7418196a8b45310262e183809141090c10a2064052028407e0e9) (a2bN a2bZ
 (a2bU 0x102aa0e86ce8b002ece8aca86c486246421821405241108c4089061032018207e00a) a2bZ))
 (a2bU 0x18c19009d58d951e11619e5ce155084c8442a619d50c0860ac20dc4bb29a100c085019a7864351027ec50372d0e8a6240e8c906a25d94d0049f00c0d44bb2a1809330141a978654321041e183811421241108c409048a061007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xae8a0ca4ee08cab0c6912684c864264221805421203141090c40a1092060807e00a) a2bZ)
 (a2bU 0xc402ccae8e02cab0c6506e8a682684421805221111082c08a408a061054007e00a) a2bZ)
 (a2bU 0x5d81961195c19611c990ea254c90c948c442a25d8d5084241420dcc3b29a0904824419a8764350129ec503570ec68a0431e4906e29d8d1440a7b0c0cc5bb21a900c79141a89764532108c8183811441205120c08a2094061007e0e9) (a2bN a2bZ
 (a2bU 0xc40ca0e8ac6c8ed08eb0a4886a2246421821405241102c089408906102a007e00a) a2bZ))))
 (a2bU 0x10a2c8eca0ca4eeb0c6808ca7250e28466242172f0c8a642066300ae5e1914c804cc600d4bc31aa108161882a97863542012c3103730cea8642057d10ae619d50c804afa20c5d3b1a28901933028ba76345102326603370ec86a4204f490a6e1d90d48049e920c5d4b2a189018c1828ba96543102318303530ce86a24027850aa619d0d44084f0a0cdbc32a19081400c29b786543201280183421241090c40a2091050807e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10a6e820eca860ec28d0aca86c2846a4421803441221108c20a4088461019007e00a) a2bZ)
 (a2bU 0x2c0ec686c2e0ca88ce6b0eca864244a2182144121110894089062050428207e00a) a2bZ)
 (a2bU 0x1d8419520119d0e5c599ca1615c894d0c8442a5da14d08064f600d433c9aa0812d74418b97635401275e60316d2e86a042e38a05ea618d14480f80c0bd4b41aa0904561417a6893541206f4183409221105090c10a409204c007e0e9) (a2bN a2bZ
 (a2bU 0x10ac0e62ca8cec0e290e8ca868246a46421811441221108a029406044901a007e00a) a2bZ))
 (a2bU 0x215901d915c1945605e60d9950c4c88d084262d9d14c049c3c80cd3b41aa009201841b87a64351026ec903750cea68402e011062de9914c409c3140d5bb4229900b8524198ba65340213d6303841421110c08a106402841a007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaf04c0ec6e0ac4c8b0ca8a6e26882464214052110c0c10a088a052034018207e00a) a2bZ)
 (a2bU 0x2e8c0c8aee0ca6850c70e2448a6642a21409241121090c40a2091088460207e00a) a2bZ)
 (a2bU 0x15c41d611d21941588e1d1a485608d184c84269e1950c0866ac40dbcc3229881449481b8967354102722883156eca8640312cc062e5d8d50805c5920cc5bb29a100a7c141a98763452104f6183809405221090c20a4054031007e0e9) (a2bN a2bZ
 (a2bU 0xee08c4ecb060ca8b08c4906ea8624264218114052411030a0c4092060829007e00a) a2bZ)))
 (a2bU 0xea20ca3052ae80a8f0c8ac6f14d2268c646421512eca8624073e10aa25d950c408e7c20dc3cb2298901cf442b879645310239e883530eca6824076cc0aa61d94d0408ed980d43cb1a28901db282a87963451023b6503530ec8a62406cc90aa61d914c408d9920d3cc32298901db182a79864531023b63034f30c68a2406cc50a9e618d14408d98a0d43cb29a0901b30c2a8796534102366183809421211140c40a2091007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca4e60a8ec690b086cf30868642ca2241811441221084c20a4090260851007e00a) a2bZ)
 (a2bU 0xec8e0ac2042ce8d0aca8b0ec4a26866421805421241088c4092061030219007e00a) a2bZ)
 (a2bU 0x9c5c195119e0c0d5944de24e11cd51884482a619d50c84135420dc4bb29a1084da501a89764352015a6902f530c86a204a6ca062a5d950c48173920c4d339a29084581417a8964530214b0183805411241120c408a060831007e0e9) (a2bN a2bZ
 (a2bU 0xc4ecac870e0ca8af0690e4c8a622464218414052030a0c0892089061034007e00a) a2bZ))
 (a2bU 0x9c5c150cda15c19511e05a60dd590d448842a61d950c80545420d44bb229900c44501a897645302184888334f0ca86240b3ca066a1d94d08410f120bcd432298814421818a796345120842183811421205140c4092060829007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xec28ea48ee0ca8b0c734c6306a48c24621821441205110c02a0894061052007e00a) a2bZ)
 (a2bU 0xc8f0c80eca88ad008ca70a6ea264642421803411241120c20a108c048430807e00a) a2bZ)
 (a2bU 0x8406c0c8b070a4b02e8708ea6ec284421803405241120c20a088c051029007e00a) (a2bN a2bZ
 (a2bU 0x6ceeac0cac0e68b046ed285048a2628421811441221102c20a4090460849007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRLRL : E19B.Tree :=
  a2bN a2bTRLRLL (a2bU 0xe0ca20cb0500c86aae48c90ae6d02e8642642134cf086a42026680a699e10d48044cd00cc3b52a19080a48429876a5432011490836f30ca864202a140ade61950c80454280db453a9a1080a7482b68a753420114e903174ec6a8240284c0a2e9d8d5040850980c5bd329a09009f2828b7a653410213e5034f2d0a6842029850a9e5a14d0804530a0d3b4c1aa1080a50c2a769835420114a183811241120c208884c031007e208) a2bTRLRLR

set_option maxRecDepth 100000 in
private def a2bTRLRRL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa4cac08ae02ead0ae86ac46682e2648414412051030a0c08a2094089061007e00a) a2bZ)
 (a2bU 0xaec10c8ace6aeb040ec6c4a848266242818414112090a0a0491052048234007e00a) a2bZ)
 (a2bU 0x189dc190dd4e18195118e165e0c950c448842a61d950c805d3c20dc4bb1aa00947a501a896754320176c88314f2ca68025174a066a1d94d008514120bcdc31a2810a93181a89763540214b2183811421241104c4092061028807e0e9) (a2bN a2bZ
 (a2bU 0xc4aee4ca06e4cca80eace84268826a421403209110c409048a04903202c007e00a) a2bZ))
 (a2bU 0x19c5d4e18c1d941950a185e251cc90d450842a61d950c84137420dc4bb29a1082d5501a897635401251088316f2ca86204a3ca062a59d50c480f2920bcd432a1900ad01817a896543120490183805411221140c4092060829007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce24ec0caa0ce86f02d290aea864628421841405211120c02a2090864049007e00a) a2bZ)
 (a2bU 0xce80ca0ae6cc6e8508af2f0842a6862421805409221082c409108a061034007e00a) a2bZ)
 (a2bU 0x191608dd9c19500d95d18e61d14c48514842a61d914c84272600bc4d32a1809309841b89a645310261288316f4ca864212eca066e1d8d1484258120c3dd32a19084b91818ab76543102958283405241120c08a2094061019007e0e9) (a2bN a2bZ
 (a2bU 0xeaceca0cacb08e410a870c4646288624218054092110c0c10a2094052048207e00a) a2bZ)))
 (a2bU 0x104ce30a6d2e0ca80ca868c62f2f06c86a24421314eca864205d240a629d950c804ba480cd433a1a9081438429a86743520128708374f0c8a62406c520ae9e1914c408d8a40dd3439aa0900a7442ba68735410214e883374ec6a82406e8c0a6e9d8d50408dd180cdc33a298901842429b86745310230848330f4ca6824022c60a61e994d0408458c0d4bc329a10807f0c2a97865342010fe183811441120c08a405102a007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaccab04eccf0a60f084ca868462682421441205121082c08a2094089061007e00a) a2bZ)
 (a2bU 0xca04c0ac6e6c8ed0ea46f0868242a8421821441109084c02a409106102a007e00a) a2bZ)
 (a2bU 0x2185c18910e1d81950da1cd485e0d49054842a619d4d084159c80d4c3b1a289048f501a879645301294a90316f2c6a8204ca8a062dda4d144094f120cd3b41a28903a01419a6873541206a6183821405109090c108c064032007e0e9) (a2bN a2bZ
 (a2bU 0x6c0c80ca68b0cecf0a90e6aa842642241821441105090c02a109406084a007e00a) a2bZ))
 (a2bU 0x19c5c0d89d5a0c1950da0562509d50c850842a61d950c841e9420dc53b2a1890400501a897645302173288316f2ca86042fb4a066a1d94d00850b120cbd432a18813f7181a7986534120678183811405221140c4092060829007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xad0eca02aec0ca870c8f0eca28646484218034412050a0c0894089061032007e00a) a2bZ)
 (a2bU 0xf020aeeb08c084e2ca846d3084a62c4621811421241108c40a2090460219007e00a) a2bZ)
 (a2bU 0x1dd4d21c19500e09598d209261c58d1488442a5e18d1404a6da40d4c3b2a18094544419a876543102934603350eca86204b64906a61d950c40a630c0cd43b1aa08143a141a9786543012542183809405221141090c20a4051007e0e9) (a2bN a2bZ
 (a2bU 0xc4eca0ca88d0a6b0e6c8f0486e2246421811441205082a089408a061052007e00a) a2bZ))))
 (a2bU 0xca08e2c070c24ecb08e70ea8f2c646824a4214ed12a8624025610a9da2550c4084ac20d43cb22990817b482a87964532012f6903530ec8a64205e110aa61d914c804bc220d4c3b2a1890089302a987654310211260352f0c8a62403d0a0aa5e1914c4087a140d4bb421a8900db242a97684351021b64834f30ca862403d060a9e61950c4087a0c0d3cb41a28900db142a79683451021b6283811441221108c20a4019007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8eacf02ce0ca68850cb02e66a2c842641805409203090c10a409205404a007e00a) a2bZ)
 (a2bU 0x10268ec0ec8a4f0c10a2eca86a48c264621805411241120c20a1088854028207e00a) a2bZ)
 (a2bU 0x19c5c19519205c191561c8e60dc894d0c48426a19d50c409c6c20cc5bb1aa081496501a9876354120892902f530c68a240f70a062a5d914c84110920cc533a9a100c91141a98763542106ec183809411205120c208c064031007e0e9) (a2bN a2bZ
 (a2bU 0x102cc8e0f0acaec41042ec8a6a486264821803405211140c10a088a05202c007e00a) a2bZ))
 (a2bU 0x1215d99e15141d841c5618dd950c48cc90842a25d90d4049b0440cc533a9a009338841a9b673542106bea0374ed068a402ca11066de9950c409af140d5bb42a1900b5324178ba63450213f4303821441210c089106202841c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca80ad00eac6cea8ead0a866824244621811441221088c02a0452034019007e00a) a2bZ)
 (a2bU 0xc4eec60ea6c0ca8ae6d12864a862482241821411241102c0494089060832007e00a) a2bZ)
 (a2bU 0x15819415d8959ce11e1885244e050c8c9042a25d8d5080677480dcbc31aa1084ce441a978645310297a50336d0ea68402d30906e61d8d144823d8c0dc4bb21a881367141a97863450125fe1838054111210c0c40a1090862007e0e9) (a2bN a2bZ
 (a2bU 0xeca20a8e0e68aacf0ca8d0866284c44621811421241088c029046103201c007e00a) a2bZ)))
 (a2bU 0xcae4ec2a04acee0ca8a704d53086286264821530eca8642076f00aa61d950c804ede00d44bb29a108112842a8976534201225083730ec6a842044910ae61d8d5080489220bdd4b1aa1081d92827ba963542013b2503570ec6a842052890aae1d8d50804a5120bcdd32a18901d918279ba65431023b2303316eca6842052850a62dd94d0804a50a0cc3db2a18901290c2987b6543102252183411221140c40a1092060807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2408c0ca8e8e6aa4ed302e6a6c8264421809405241110c4092089062030207e00a) a2bZ)
 (a2bU 0xc28ecd0e2a0a8ecae870a6ea864642421805441221108c10a029404a029007e00a) a2bZ)
 (a2bU 0x1c14598055c19c5595161cc611cd0c88d0842269d950c8061bc80cd3c329a081247881b978635401268c90372ed06a8042b1d1066e9d94d0841c7180c5bb521a8093ae241b98a7534210608183821441090c04a085103402a007e0e9) (a2bN a2bZ
 (a2bU 0x104c06ce0ca8b06cca86ef046a6822484218094212110c0c10a0288454032007e00a) a2bZ))
 (a2bU 0x15dc1589c19516118d218d61c990c844c842269d8d508061cc80dc4bb21a80937d501b978643520186c90336f0c68a24080ca066dda0d5048210120c4bb529a0903e31417968a53412068a1838054111410a0c088c062031007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10ec6ec0ca046cec8ae6f308a46828a2241805421241090c02a2094060851007e00a) a2bZ)
 (a2bU 0xa8cee0ca808ca8cb0eacc8e4262664421803409140a048a06105202c019007e00a) a2bZ)
 (a2bU 0x2eb0a80eac68eca0af0cca86c864246421811441209082c04a409205102a007e00a) (a2bN a2bZ
 (a2bU 0x260cac8e870ec506e2930ae84ac6422a1811403241120c40a088a060451007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRLRRR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeaccf00ca80aec870ae4d04e4682628421821209141084c40a0289061052007e00a) a2bZ)
 (a2bU 0xec6a2d0e0c8e8cea0ca8e70c824a646421821441209090a409025104a030407e00a) a2bZ)
 (a2bU 0x1941951d51da1d6188d21a609ccc50884c42a619d50c8410bc20dcc3b2a1810a97481a8976453021472883172eca86240fb4a062e5d94d0841f3120cc5bb2a1900be218198b6734512068e283811405241120c40a2060819007e0e9) (a2bN a2bZ
 (a2bU 0x8ee0c8a0ca884eaac8f0e4c42c66264218094412050a094089061052030207e00a) a2bZ))
 (a2bU 0x19c4218d49e19142105d21d9914d14c848c42a25d8d5084181480d4bc32299082fb481a97685432105fe88336f0c6a8024c04a066dda0d1404980120c53cb29a0902331818a7695341204ac2838054411110a0c10a4062018807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0eced0a80ae6c50ca72290ea4826648218034112211050c0c20a0891064007e00a) a2bZ)
 (a2bU 0x10cef0a0caa08ec70ec44d2a84862628421805421241110c10a2094060848207e00a) a2bZ)
 (a2bU 0x214814dd1ce195195c1950e5e09990c448842a61d950c8425e440dc4bb1aa009467501a896754320166088336f0c86a20516ca066a19d0d4049e1920cc5b39aa00924d14198a76543120494183811421241084c4092061030807e0e9) (a2bN a2bZ
 (a2bU 0xad00cac0ae88eaceb27108c68264624421811409221102c409048a06102c007e00a) a2bZ)))
 (a2bU 0xeae0ca88ceb060b064cea6d1308646842422134f0c8a624072a80a69e1914c408e5500dc4bb1a28900d1502b89763451021a2a034ed126a824058110a9da24d50408b0220cd3c32a18901c52829a78654310238a503350cea8624035490a6a19d50c4086a920d3c4b1a28901b8182a7896345102370303512ec86a24030450aa25d90d4408608a0cc3d32a18900b00c2987a65431021601838412111090a0c2091064007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4ec0cae8ad00ce86ca930ae682a6624421811405221140c08a4092060219007e00a) a2bZ)
 (a2bU 0x2c0e6ca8ce20ca8cea90ea68a642446218214412111089408906025042a007e00a) a2bZ)
 (a2bU 0x59cda1c1950c1a1158a1c614c8c95085042a61d914c80667e00dc3b4a298814984418b9765340216e860314f2c68a0249e4a05e6298d50085870c0bcc35229810a301417a6984350217f21834412051110a0c08a2094049007e0e9) (a2bN a2bZ
 (a2bU 0xecab08ec06d0e10e8ca8cea828644624218094412050a0c1094062030219007e00a) a2bZ))
 (a2bU 0x99c18d4195158e11d1a1ce0dc90c5448842a25d94d084213480cd43b2a1908289601b97685340127f888336f0c8a6205070a06a5e18d14085748c0c4bb5229810a20141a86793450214b8183821441105090a4091062048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe0caea90c08ae6c50693042e84ca664221805403221141090c20a4090861007e00a) a2bZ)
 (a2bU 0x2c0ce0cac6e43090ae650ec468a8a2421805409241090c10a2094052048207e00a) a2bZ)
 (a2bU 0x19d1d6205d89d21581950ea60c94d485048c2a61d90d48416c420dc4bb2a1900c9d4419b7864532019e8503750ec68a04319c9065ee1950c8067a0c0dc53b21a810c67141a9876543201544183805441221108c20a4091061007e0e9) (a2bN a2bZ
 (a2bU 0x6ecc50e0c86090c6ca8b30e482a4a26421841409221104c10a0292064019007e00a) a2bZ))))
 (a2bU 0xa4cee0c6a0ca886eb0cd0ae730e848624242150f2c86a42063a20aa1e590d4804c7440d4b43aa19080bf842a968754320117f083750eca684206b180aea1d94d0804d6300dd43b2299081ab502ba876453201356a0356d0e86a42056c90aada1d0d4804ad920bc4db1a289010e182789b634510221c303734ce86a24066c50ae699d0d4408cd8a0cdbc322990809b0c29b7864532011361838214412109108c062050807e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaecea806ace0ca848f0d08ea486226c4218034212050c0c0894089061032007e00a) a2bZ)
 (a2bU 0xca04d0ad288d0aee4c6708e826462a421811441221082c08a049406101a007e00a) a2bZ)
 (a2bU 0x2189c18d5915e01950ce1c92619d0d4448842269d90d480521c80dc4bb2a188133e501b879653412094a90316f2c6a8042c68a0629da50d44091e120c4bb51aa0903f91418967a534021670183841421105090c088a061034007e0e9) (a2bN a2bZ
 (a2bU 0x10ca0eca70a6cd2ae0a6eca868264428421821411241108a109405044a028207e00a) a2bZ))
 (a2bU 0x85c18d41951d5a10cd90621d090d5848842a25d94d0841dd480cd433a299083b8601b876935402176688314d2e68a204eb4a0629e594d0481028c0cd3b429a09020d141896a753402166c183821441111084a1094062048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xee270c08c6e0ca8ce692f0a6826a4a4421811421241103084c4092061030807e00a) a2bZ)
 (a2bU 0x10a4cf0a802e68042eeacca8628c664a421841411221108a109046404a018207e00a) a2bZ)
 (a2bU 0x19d0184961d81e10d515a1e6184d4c4908c42a25d8d508426e480dcbb429a0094ce4419a7864531029cc50336cf06a8402a14906e61d8d144823e0c0dc4b39a280929a141a97865340125f61838054111210c0c20a1090864007e0e9) (a2bN a2bZ
 (a2bU 0xec60ec84a0c4ed0e8ca9086aa824266421821441209090c10a0452034018207e00a) a2bZ)))
 (a2bU 0x1940c5d941d91909e05e10a195d04c894c42a259d4d08050bc80dc3cb29a08122b481a867943502141c88334d0ea682408a4a0669da0d1404909920c53cb21a890210181a97683540213e2283821441111084c10a406081a007e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaceea4026ea0ca8e8ad3046c2864c68421809421241104c4092089061030207e00a) a2bZ)
 (a2bU 0xec4eca068ec0ca8cb0490e8a8a62264421811441121084c08a028a061034007e00a) a2bZ)
 (a2bU 0x1e194121d48d5e18c8061d994c5849050c82a25d914c8426f600d44bb22990840a301b968754321080850372cf0a68420ad09069a61cd504815a0c0d34bc229890404141a768954321081c183441205121090c08a209108c007e0e9) (a2bN a2bZ
 (a2bU 0xecac10240ce26ae70ca8508e8426a684218094052030c0c209106103401a007e00a) a2bZ))
 (a2bU 0x19095a2185d5d21581950e4c61cc4950c482a61d94d084229600dcc3b1a28904514418b97643502188a503370eca68204e4c90662dd94d0481fb8c0c4dbb2a18903d01417a9863541204001834052111090a0c10a2094064007e0e9) (a2bN (a2bN a2bZ
 (a2bU 0xce6ae0ca804c6a4ce4e8e4c428268a6218034090c0a048a061052034019007e00a) a2bZ)
 (a2bU 0xce8ae0ca8ce6804aeac8e64426264a821805209140c02a105204c02a019007e00a) (a2bN a2bZ
 (a2bU 0xeacce20ca808ec2708eab0ce86426a44218112091410a0c40a2088460251007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRLRR : E19B.Tree :=
  a2bN a2bTRLRRL (a2bU 0xcae2cf08e0ca4090c6aaf0870324e8466242172f0c8a642048b00ae5e1914c80491600d4bc31aa10811f882a978635420123f103730cea6842034d10ae619d4d080469a20c5cbb21a90810f3028b97643520121e603570ec68a42032090aae1d8d1480464120c5d4b2a19081181828ba96543201230303530ce68a2401e850aa619cd144083d0a0cdbc329a1081160c29b78653420122c183421241090c40a1092050807e208) a2bTRLRRR

set_option maxRecDepth 100000 in
private def a2bTRLR : E19B.Tree :=
  a2bN a2bTRLRL (a2bU 0x5d8994e61c151a11a48ce491d69a4a1d0d484426a1d94d084036c424d43b29a09006d8829a8765341020db103530ec8a64200fe112a61d914c4801fc2154c3b22988103f841ba8763542100da909750ec6a82401b520aea1d8d5040836a40dcc3b2a190803f444b987654312007e885730eca862040fd106ae1d950c8403918255c3b2a1890072302ab8765431020e4603570eca86420088912ae1d950c4801112155c3b2a18810222419ba764352100e0309374ec86a2401c060a6e9d90d4408380c0d4c3b2a1908050144a98765431200a0285530eca86204140506a61d950c8400f06254c3b2a189001e0c2a987654310203c183811421240c40a2051007e367) a2bTRLRR

set_option maxRecDepth 100000 in
private def a2bTRL : E19B.Tree :=
  a2bN a2bTRLL (a2bU 0x1c194415d8a59c914118e1c9214da545e10c84c42a25d90d48401b442544bb21a890036882a897643510206d103530ce68a4200da112a619cd144801b42154c339a2881036841b98675432100b6c09730cea8624016d80ae619d50c4082db00dc4bb22990805b504b89764531200b6a05712ec8a620416d406a61d8d508402794254c3b1aa09004f282a987635410209e503530ce6a84200f0912a619cd504801e12154c339aa08103c241a8976534210078309512eca682400f060aa25d94d04081e0c0d44b3a9a10804f144a896753412009e285512cea6820413c506a61d950c8400986254c3b2a18900130c2a98765431020261838114212409208c061007e367) a2bTRLR

set_option maxRecDepth 100000 in
private def a2bTRRLLL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcaec0e8cace90a404708c870862a4462218114032051410a0c08a4092049007e00a) a2bZ)
 (a2bU 0xc2e0c6a0d026ca8aec6690e8a64428421841421209090c029045103202c007e00a) a2bZ)
 (a2bU 0x1c0d941d5181609d95115a0da1c89044cc842629d950c0861c480d4bb429a0093df841a8b76435210716a0372f4ca68205079206ade18d14805bb140d5c339aa100b7f241798ab3541023d0183811421140c088c061032028407e0e9) (a2bN a2bZ
 (a2bU 0xe10c8aaf0c4806ed0ec48ca628a64642218054032111210c0c10a2064018807e00a) a2bZ))
 (a2bU 0x1c190c185c815d859511e0d6099d4850cc8422699cd1484163480cd3b429a100aa9841b8a7645302155aa0372f0c8a6024a45206ade190d44091e940cdc33a9a0812602416978b5340123bc183811409140c408a061032028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0c604eacc70eaae708d30e8a684284221821405211141082c40a0891062007e00a) a2bZ)
 (a2bU 0xaee0ca80ca8cae28e2aae70248c646241841403209104a208905104a034007e00a) a2bZ)
 (a2bU 0x219481519dd5199cd421c91950c50cc884422e5d950c0861ad00d3cb41aa081372841a9b67435021722a0370f4ca682050c9206ae5a150c049f1920bd5cb1a2810b71181768ab354102944183809211120c108c062054028407e0e9) (a2bN a2bZ
 (a2bU 0xeca0ae8ceca80ca86d0e8ad02648644221805421209140a108a05104c030207e00a) a2bZ)))
 (a2bU 0x10ace4e8ad0e0c6a0ca866d0a930e4c68224421314eca8642052640a629d950c804a4c80cd4339aa10813c8429a86735420127908370f4c8a64206c520ae1e9914c804d8a40dcbc32298900a8442b9786453102150883374eca8624053cc0a6e9d950c408a7980cdc33aa189014c2429b86754310229848330f6ca6824032460a61ed94d0408648c0d4bc31aa1080ac0c2a9786354201158183811421140c08a405102a007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x6c0ca0ace2c8ae42ed2f086842a642861803441221110c04a0889052034007e00a) a2bZ)
 (a2bU 0xca0ca08cacf08650ce8870e86424622a1821441209104c029108c06104a007e00a) a2bZ)
 (a2bU 0x1c1588158615d181950e61c6099cc5090c842269d8d1448258c80d43b4aa180923b841ba967435120962c036f12c8a60248ed205ee5a94d08052e920c4dd31aa100a5d181b8a7653412095e183805441120a208c060851029007e0e9) (a2bN a2bZ
 (a2bU 0x4c0caec70aa70ced069284e682a2844218114052210c0c08a4092060219007e00a) a2bZ))
 (a2bU 0x1954189dc159121cd9a114e1d490c844c842269d914c841a7480dc4b3a9a009341501a978645312078890316f2c6a8204828a0629da4d14049a1120d4bb42298903bb141a869734512066c183821441111084c1088862034007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcace4e8c80eaca6cf0712488642a62241805403241090c10a2094060852007e00a) a2bZ)
 (a2bU 0xcc0e24cb0e20ea870e4a90cea8624684218054112031410a0c4092060829007e00a) a2bZ)
 (a2bU 0x18419421950990e1d611da51c4d094cc4842a5a1cd5048276c20dc3cb229900cdb481b98765340129d8603530eca86420b28906a5e190d4482368c0dc4bb229809324141a879653410251c183805409211140c10a408a052007e0e9) (a2bN a2bZ
 (a2bU 0x2e08c66cb0e0ca890ea30e6aa86c4244218114052211030c0c4092060829007e00a) a2bZ))))
 (a2bU 0xca0f046e0ca8870e2cd30a62a493086422a41314cea862404de40a6299d50c4089bc80dcc3b1aa090114482b9876354102228903730ce6a824035110ae619cd504086a220cdc3b29a0901142829b876534102228503370cea6824035090a6e19d4d04086a120cc53b2a189013318298a76543102266303314cea862404d850a6299d50c4089b0a0d4c3b2a189007d0c2a98765431020fa183841421111088c10a2064007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10accea0eac4a104d086eca868624264821803441205120c08a208906101c007e00a) a2bZ)
 (a2bU 0xcae0ca80ca68ce4ce68ea5048266242a1821441209090a049025104a034007e00a) a2bZ)
 (a2bU 0x15d8195c19499d60d065521a248c508cc9042a59e0d508060bc20dc4bb22990848e501a97863450128fe503370cea864029a4906a25d914c806430c0dcc3b1a2809299141a978643510245c183805421241110c4092089060807e0e9) (a2bN a2bZ
 (a2bU 0x6ee0c8a0ca8a48eca8ef04642c86264218094412050a094089062051030207e00a) a2bZ))
 (a2bU 0x219141d95151a1159c21cd9194cc8448c8422e5d950c0858fd00d3cb421a88131e841a9b6735402163aa0372ed068a402c71106ae61950c04976940bd5cb1a2810b07181a698b354102624183809211140c109206204c028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe10a6ead0890ca0ca8c6eeac2484662241809203110c408906205042c01a007e00a) a2bZ)
 (a2bU 0xa2e8e4e0c8a0c26eca930e64c6842a6421803441221108c20a4091061018407e00a) a2bZ)
 (a2bU 0x2188210ddce19559d01950e5d09950c448842a5e1914c84275440cc53b29a108472501a8967543201862883370ec8a6240f90a066a1d90d4481e3120cc5bb1aa0902551418a97645302145e183805421241090c4092061030807e0e9) (a2bN a2bZ
 (a2bU 0xc608c0caa8ec70d068ef0a6a8246244218114211090c0c40a0492061048207e00a) a2bZ)))
 (a2bU 0xe6c0ca8104ca2e8d06e2eb2c67308a8a42642150f2ca8642074300aa1e5950c804e8600d33c4a9a09017c442a67895341022f8883512ec6a8240338c0aa25d8d5040867180d4bc31aa090195282a978635410232a503530ec6a824034c90aa61d8d5040869920d3cc321a89011f182a798643510223e3034f30c68a24065050a9e618d14408ca0a0d3c4b1aa0900d00c2a78963541021a01834212111090c0c40a2091007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc60ca048cee6acc6af2b0688a42642281811441209102c2094088461032007e00a) a2bZ)
 (a2bU 0x10a682e0eac860e2d0caeca86c2846a4421811441221108c20a4088461018207e00a) a2bZ)
 (a2bU 0x215c195c195195d20d25609e4c990c848c442a5a1d50c8425fc20dc4bb29a010cd3501ba78654302197a50352d0e6a8024a14906a61d94d0805558c0d4c33a29900bc1141a9786453120600183811421241104c089408a061007e0e9) (a2bN a2bZ
 (a2bU 0x10caacee0ca808eacca870c6e82646244218114052210c0c40a0892061018207e00a) a2bZ))
 (a2bU 0x85c1950194dce15190e18a1c54d158844822a59cd50841f5480dcb439aa00942c601a867943510284e88336f0ca68042ff4a0625e9950c481110c0c53b4aa18901e9141796a8543120750183805441121090a409086104a007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8c06c0ae6cc8ae6d0e8ae90a264842421803405221140c20a088c049031007e00a) a2bZ)
 (a2bU 0xec6aa0c4e0ec8cea6ca8ae424886264218054110a0a108c060852034018207e00a) a2bZ)
 (a2bU 0xac0ce268eca0e4aeca6d02442868a64218054412210889108c061052030207e00a) (a2bN a2bZ
 (a2bU 0xec2c2ee0c86084ecca8b30648a644a6221841421209104c10a0292064019007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRRLLR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe6aee0ca84070cace7030a8ec68a442821803405221141090c20a4091048807e00a) a2bZ)
 (a2bU 0xecae02acad08ca8e0ca70e2662488464218214412050889108c061052030207e00a) a2bZ)
 (a2bU 0x19561d965d8da1d4821d04dd8910c8490c42a61d950c84241e00d44b3a9a0094034418b7964532018c0503152ce6a8420f4c90626dd94d040a300c0c4db3a1a90839c141798a6543021410183411221141084c20a4091060807e0e9) (a2bN a2bZ
 (a2bU 0xe8b0e8ca0c8aa8ce0ca8e8c4266246241403209090a409048a05204c031007e00a) a2bZ))
 (a2bU 0x1c5d59011c99c194d5218984e6150c8c8442a61d950c84170600d44bb21a8092b84418b976453201554503172ec6a84209d490626dd950c805550c0c4dbb29a1082751417a9864350213be183441221105090c20a4091060807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xecb04c02c6e0ca8a86ed0ce42846a684218054091210c0c40a2089061030207e00a) a2bZ)
 (a2bU 0xe860ce24ae50c0e28ca8a906a2c4866421821441209090c10a4052030418207e00a) a2bZ)
 (a2bU 0x1da1c1189d960c1951218d66148550c84c842a619d50c80613420d45bb29a0904e7501a7896534201558902f730c86a2051c4a066a19d50c04975120cc5b39a2810a3214197a865341204a4183811405241120c408a061030807e0e9) (a2bN a2bZ
 (a2bU 0xcaeacad06e0ca850e8cb0e64862268421803441221104c089108a06102c007e00a) a2bZ)))
 (a2bU 0xc2cf0a8ed068a40690eb2c71128266a844221350eca862406fe80a6a1d950c408dfd00dc4bb1aa108120502b8976354201240a034ed306a842054510a9da60d50804a8a20cd3c32298901322829a78645310226450334ed0a862403f490a69da150c4087e920d3c4b1a28901a1182a7896345102342303314cea6824038850a6299d4d0408710a0cc353aa18900bd0c2986a754310217a183841209121090c2091064007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0ca0ce4ac8b0e6a2f130e242648a86421803405221109090c20a1094064007e00a) a2bZ)
 (a2bU 0x8c06c2eeac80ca8ce2a90eaa264486421841421211108a0492054049028207e00a) a2bZ)
 (a2bU 0x215c195c1951925609611cc9e4d90c488c442a5e1950c80609c20dcb3c21a810ab7441ba87645302180060352f0c8a6024ffca06de61914c4814b8c0d4c3b2a18903a5141b968745320178c183811441205120c08a2094049007e0e9) (a2bN a2bZ
 (a2bU 0xce4eac0ca802ecae8a70d046268a6484218034412050a0a2094089061050807e00a) a2bZ))
 (a2bU 0x1d9419518145dd2560d61185ce1908c4c4882a59e0d148060b600d43b4a298814064418a97653401276660334d0e68a420e60a05e6298d14085068c0bcc35229810bbb141786a954312065e1834412051110a0c20a0894049007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaa6ee0ca8a0704ccf0470e86c682442821805441221103090c20a4091048807e00a) a2bZ)
 (a2bU 0xc40ca0cb0262ecae8c9304e86a2462841805409241120c4090289062031007e00a) a2bZ)
 (a2bU 0x1ca019518a1d41d8c6609da0d648550cc9042a259cd5008570420dcc3b1aa010ae0481b9876354120994503530ce68a241328906e25d8d14482650c0d44b39aa0904ca141a987654310253e183809411221140c20a108c060407e0e9) (a2bN a2bZ
 (a2bU 0x2e0c64aed060ca86d0e30a84a864c28421811405221141082c4092060829007e00a) a2bZ))))
 (a2bU 0x10c4a0ae8caf06c44c90e0d0e88ca6286642214d2f0a8642062e40a9a5e150c804c5c80cbc352a189018a8429786a54310231508372d0e8a642062d80ae5a1d14c804c5b00dc3d322989018a482b87a6453102314903174ec8a6420508c0a2e9d914c804a1180cc3b59aa09013b2429876b3541022764834f16ca682404ec60a9e2d94d04089d8c0d33dc1a28901890c2a67b8345102312183809421110a408905402a007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeca0cae4eb04c0ca6ca8f08662848264218094052210c0c10a4052031018207e00a) a2bZ)
 (a2bU 0xa70a8ca8ee70ca0ca86a90ec842624421811241105082c40a088a061052007e00a) a2bZ)
 (a2bU 0x1d4c195189c6010dc5d20d6560d91884c8542a61d90d48424e600d44b3aa1900c514419b8764532107c2503370eca68024fec90626dd950c805ed8c0cc5bb1aa1083b71417a9863540213d2183421241105090c40a0892061007e0e9) (a2bN a2bZ
 (a2bU 0x10ca60acee50cca8e0e64ca864862822a418114212411089408826105042a007e00a) a2bZ))
 (a2bU 0x20d89e1511da14e1582189d950c514c48842a259d4d0481bde00bd4b429a08137a841b8a765430216f2a0356f2c6a8402d64a066e19cd14805bc120bcdd31a2810b7718169a7b3451203f6183409211140c109208c062028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10c2ec60ce8a86ec10e26ca86864a2a4421811441209120c04a409024902a007e00a) a2bZ)
 (a2bU 0xcea8ec0ca80acee470d30a46486262a421803411241120c20a049106084c007e00a) a2bZ)
 (a2bU 0x21198dd5c218d0225d89950d1c95484c508429e258d1480609440dc3b4a1a900c12441a98765432106c660352f0c86a420900a06e5da0d508414c920d3cc329a108299181b79683452104802838054112210c0c40a1092018807e0e9) (a2bN a2bZ
 (a2bU 0xae80a20eca28cea72b0d08ecc642864421811421205140c40a089024902a007e00a) a2bZ)))
 (a2bU 0xcac6e30ed0a808e6cb049275302e486424a21314cea864204de10a6299d50c8049bc20d44bb1a28901d6482a89763451023ac903730cea682406bd10ae619d4d0408d7a20c54bb21a8901d62828a9764351023ac503370ce6a82406bc90a6e19cd50408d7920c4dbb2a18901dc18289b765431023b8303136cea862406f450a26d9d50c408de8a0d4c3b2a18901270c2a987654310224e183841421209110c10a2064007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10c4acece8e90ca0ca693064e8a626422418414052110a0c02a2090864051007e00a) a2bZ)
 (a2bU 0xec604c0ca90cea66ec8ab0e4a842628421811241121084c40a028a061050807e00a) a2bZ)
 (a2bU 0x1d94194815d8559e10e1c9a4521cc5090c482a25d94d004a6ce00d4c339aa1084984418b7965341027f0503172eca86240ac49061ee590d4049690c0c4db3a9a100b9214179a863451206221834092051110a0c20a1094064007e0e9) (a2bN a2bZ
 (a2bU 0xeca2b0ec0eac0ca4eca9048e48268664218054212090c0a1092060254019007e00a) a2bZ))
 (a2bU 0x159c51d4dc19140855d95261cd890c588c42a61d950c84221e00bcd432a18811fe841ba9865430123fc88316f4c8a6241108a066e1d914c04a0e920c3dd32a189044218198b7654301283a283421241108c40a2090461019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeaece08ca0ce8a90c653064e846a2642218054112031210c0c40a0891062007e00a) a2bZ)
 (a2bU 0x10c68ec0eca8ae4c0ed04c8a6a482264621803411221140c20a108c050828407e00a) a2bZ)
 (a2bU 0x82e08ac042eaca8cea670e84c6a628421841421209090c1092054030228407e00a) (a2bN a2bZ
 (a2bU 0x2e4ec60ca80ce6a6ea9304aea68c248421821411241102a0894089062050407e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRRLL : E19B.Tree :=
  a2bN a2bTRRLLL (a2bU 0xc9e611605c109d9c194e1aa4496a5cd85950c842a25d950c84038c42544bb2a1890071882a89765431020e3103512cea864201c6112a259d50c48038c21544b3aa1881071841b98765432100e2909730eca862401c520ae61d950c40838a40dcc33aa1908071444b98675431200e2885730cea862041c51066e9d950c840389424dd3b2a18900712829ba765431020e2503374cea864201c49126e99d50c480389214dd33aa18810712418ab765432100e2309156eca862401c460a2add950c408388c0c55b3aa19080711448ab675431200e2285156cea862041c4506a61d950c8403586254c3b2a189006b0c2a98765431020d6183811421240c40a2061007e367) a2bTRRLLR

set_option maxRecDepth 100000 in
private def a2bTRRLRL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xd0cee0ca80ce86470ad02ea4a86642821405221141090c40a089108a060207e00a) a2bZ)
 (a2bU 0x106ccae0eac84c8e10e8a8ca684a2264621811409221140c20a4088251028407e00a) a2bZ)
 (a2bU 0x1961951dc996015d90d519261cc50c8c8442a61d950c84113c20dc4bb229810bee481b986734502170e883172ec8a6402f70a066e19d0d4481c2120c4dbb229900a8f18198b673451204ae283805421211140c40a2060819007e0e9) (a2bN a2bZ
 (a2bU 0x8c06c0ca90b0e66ed090a8ea642284421803411221108c20a108845402c007e00a) a2bZ))
 (a2bU 0x2550218551e18cc09c55e19950c8c58891442a619d50c804f3c20d4c3b229810acd481b89675430124c4883350ec6a8042b34a066e19cd5004931120cc53b29a010acd18198b675340124c4283811441221104c20a4061018807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xac0cace88acf0f06c53046884626422a18114052210c0c02a4092060851007e00a) a2bZ)
 (a2bU 0x2e0a686b0ec0ca8c8f03068ec86a424421811421203141084c4092060829007e00a) a2bZ)
 (a2bU 0x191dc0d960dd5811e60c9951a1c884d504842a619d50c08671c80d4b439aa0094a7481a96783540129c488314d2ea684032c4a06699e114c40a64920d4bc31aa09025d181a9768345120476283809405121090c10a206401c007e0e9) (a2bN a2bZ
 (a2bU 0x8406a6cb0ec90e6eb090e4ac2a68244218034052410a0c40a0892061019007e00a) a2bZ)))
 (a2bU 0x102aecace700eca8690ce0ca872e90a8642442134f0c86a42046e20a69e190d48048dc40cd3c31a29080c38429a786345201187083750ec68a42046d40aea1d8d148048da80dd43b21a9080c3442ba876435201186883570ec68a4206dcc0aae1d8d14804db980cdbc321a9081b72829b78643520136e503750ec6a842020050aea1d8d50804400a0cd3c329a1080800c29a786534201100183811421240c4092049030807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe2e8ce870a0ca8ad062e4d0ac68246421805409203140c409208906102a007e00a) a2bZ)
 (a2bU 0xecaa0e2890ec0ae26ca8ed066284c44621841411221088a1090464052018207e00a) a2bZ)
 (a2bU 0x1940dd8491d9c18d18610d2615d0c85485426a1d94d040a61c40d5c3b2a1900a9c601b89673542017a6883152cea68402e7090662dd90d404a4a0c0cc5b3a9a009245141a987635412067e183811421209084a2094064051007e0e9) (a2bN a2bZ
 (a2bU 0xe8e0a6c06ceaca88ec6b0ce246a842421809441221104c208905103022c007e00a) a2bZ))
 (a2bU 0x2059c189151a1c1950da1c4a0dd54d084c842a61d8d14841f5c80d44b3aa18093fd501a867935402174a88316d2e86a024f98a06699e10d44810b120d43cb21a8903bf181a768943512066e1838414051110a0c109206082c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xa508c0ca6290eaf0c8cf24828c66a4421805441221090c20a4091060850207e00a) a2bZ)
 (a2bU 0x2c0ca0cacf0864b0e270c4846a8826421805409211140c10a408a052048207e00a) a2bZ)
 (a2bU 0x18d59e1c195019d2152098e61cc90c9448442a61d94d040a79280d4c3b1a28094194419a78654310281a50334f0c6a8205040906a5e18d1440a628c0d4c3b2a180936e1419a78643501278e1838094212051110c0c4092061007e0e9) (a2bN a2bZ
 (a2bU 0xeca06ec2ecb080c82ca908ae82644a6421821441209090c02a405103041a007e00a) a2bZ))))
 (a2bU 0xa102e0ce8090ea6c4d0ea30ecaea8648626421530eca864205e700aa61d950c804bce00d3c349aa108093842a786935420112708370f2c6a842024d20ae1e58d5080449a40d4c3b2a1890083302a987654310210660356f0c68a240500a0aade18d14408a0140cdbb41aa0901402429b7683541022804834f70c6a824050060a9ee18d50408a00c0cbdb41a289014014297b68345102280283411221140c20a108c018807e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10c66ec0eca8c0ae4ea50ca86a428284621803441221110c08a408a061018407e00a) a2bZ)
 (a2bU 0x1062cea048eaea8c102e8c8a68c4a624261811409221140c20a4088248431007e00a) a2bZ)
 (a2bU 0x15d9c19155a0dc19511da0a4a1cc90c44c842a61d950c805a7420cc53b29a108495501a896754320192088334f0ca68025190a066a1d90d448105120c4dbb1a2810a961817a89645312046a183805421241110c4092061028807e0e9) (a2bN a2bZ
 (a2bU 0xeac0cae0ca4a50ccf06908a62684864221803409221110c04a408a054029007e00a) a2bZ))
 (a2bU 0x1c11840d941d84d1d598d5e260d14c9084842e61d90d484196e00bc54b29a100b1b881ba869534021636883156ce8a6240cb4c06adda550c0858d920c3dcb2a1900b1b18198b763541205d6183441209090c04a409105202a007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xea48a0e860ce4ae6cca88ecc2624864218114090a0a048c064051032018207e00a) a2bZ)
 (a2bU 0xae40a8ed0a86cea0ca8e8530c682462241821409241104c4090289062031007e00a) a2bZ)
 (a2bU 0x194dd819c911a14dd5e60e521c90c4948442a619d0d484227c20dcb3c1aa0904d0441b98765341027de60352f0c8a6204ac8a06de6190d4806388c0d4c3b2a190836b141a97863450124d6183805411241120c40a109084a007e0e9) (a2bN a2bZ
 (a2bU 0xeca0b042062aecea4ca8f2906824c846218114212090c0c02a4050432019007e00a) a2bZ)))
 (a2bU 0xc2e8ed06e0ca80b046c6b2e512d082a684422152f0c8a64205ea20aa5e1914c804bd440d4c3b1a28901c3482a9876345102386903530ce6a82406a910aa619cd50408d5220c54bb1aa0901cd3028a97635410239a603350ce6a842025090a6a19cd508044a120cd43b1aa0901a51829a87635410234a303350ce6a824064850a6a19cd50408c90a0d4bc329a0900870c2a978653410210e183809441221090c20a4051007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x82a68ee0c8a0c842ca92af04c4e62a4621803411221140c40a1092060818407e00a) a2bZ)
 (a2bU 0xc08ce4d0a6eae8c0508ee6caa8624264218054112411030a0c4092060829007e00a) a2bZ)
 (a2bU 0x15c99d6041055c1d50e1d1a6099518c4c88425e29950c04a6ac40d45bb229890496501a8967543021866883172eca86240b40a066a19d0d4481ea920cc5bb1aa1082d414198a7634512083c183809421205090c4092061034007e0e9) (a2bN a2bZ
 (a2bU 0x104ceca0c6e2ae8c0304eca862a68846421805421211140c10a029204c028807e00a) a2bZ))
 (a2bU 0x20d95145c1d95141cc60dd9950c508d88842a25d950c8421a600bcd342a19009fe841ba9865430213fc903370ec68a205084a06ae19d0d404a10920cc5bb21a881421181a8b67345012842283421241108c40a2088461019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4e708c02c6e8e6c0ca930ae428a6ca4421805441203121090c20a4051030807e00a) a2bZ)
 (a2bU 0x2cf0c60e64cd0e8106e48ca6a864248a218054112410a0c40a1090852028207e00a) a2bZ)
 (a2bU 0x42e06ca08a2eca8ce8af0648c6a426421841421209090c109045023202c007e00a) (a2bN a2bZ
 (a2bU 0xeed0a480e6c0ca8a250f0e868a6c4264218114032051210c0c2094061028807e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRRLRR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xd08c0ca8e4f0ac8070ea8ca6a628446221805441211121082c10a2094048807e00a) a2bZ)
 (a2bU 0xec6ac0ae40a4eaec8ca8ec628468264218054110a0a208c060854031018207e00a) a2bZ)
 (a2bU 0x195c158d161da1591a095e5d0c90c84844c2a619d50c805a8420dc4bb229900c8a501a87964351027c8902f730ca68421184a066a19d4d084109920c4d339aa100c28141897a6345120664183811421205140c408a060831007e0e9) (a2bN a2bZ
 (a2bU 0xca0ca0eac88ecaad0e7068c8642264421841405203120c08a108a05102c007e00a) a2bZ))
 (a2bU 0x219501d8c985d515d821c85914c48d14c8426e1d914c0857dd00d3c34a9a081280841b9a763540125f4a0374ed08a6024be5106ae61950c0492b140bd5cb1a28902f818176a9b3541025ee183811209140c409206104a028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0c30cea806ad04e2ad2b08ea486264821803405221141090c20a0891064007e00a) a2bZ)
 (a2bU 0xa40ca68b0c0ae8a904f08ec8c62264421805441221082a409108a061050807e00a) a2bZ)
 (a2bU 0x1811d8895a611d9e0d4209d1d60d450c8c442a25d8d1404a67a80d433c9a28094d6441a98763451027d060352d0e68a204bd8a06a59e0d14409f3920d3c4b1aa00926a181a7698354012486183805409221141090c109202c007e0e9) (a2bN a2bZ
 (a2bU 0xeca10ca6af08c0c8e8acca868624244621821441205088c10a4052031018207e00a) a2bZ)))
 (a2bU 0x2aece0c6a0ca86b2e908cb0f2f0c686424421512eca6842063e40aa25d94d0804c7c80d4c33aa19080c1842a9867543201183083750eca6842071d80aea1d94d0804e3b00dd3c32299081c5482ba78645320138a903570ce68a2405bc90aae19cd14408b7920bcd431a290811918279a86345201232303530eca6842026050aa61d94d08044c0a0dd3c32a190814d0c2ba78654320129a183821441110a108c062050807e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeca0c4a30ec0ca8cf086704e264886a4218054091410a0c40a2089061030207e00a) a2bZ)
 (a2bU 0x10ca0eca70ac6cae80a6eca868462248241821411241108a109405044822a007e00a) a2bZ)
 (a2bU 0x194115d941d8dd9518921e614c890c44c842a1e594d084262440d44bb29a1084cd501a897635401255a882f730ca68402a9ca062a59d50c48259120c4d3b1a29083571418a9764530215221838054112410a0c4092060831007e0e9) (a2bN a2bZ
 (a2bU 0xec608c4eaf0c40e8cca90c6aa8242664218114212090c0c02a4051032018407e00a) a2bZ))
 (a2bU 0x1c191559ca0195195e0921ce10dcc4850c8422e59d0d484211500c3cb52a1881321841b97a64530126ea90372ed48a60248c51066e2990d40490e940bc5d31a2900a6618178b69345102836283841209120c04a206104c019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xec80cace2048ec902c6712ae64a28246a1805403241090c40a2091060852007e00a) a2bZ)
 (a2bU 0xe82104c90ea0ca862f050caec6a42684218114051210c0c08a029406102a007e00a) a2bZ)
 (a2bU 0x15c592209cd1ce1941950e2a451cd90948442a25d950c0855d420dcc3b2a1900aba441a97864531209f4503530eca862411d89069e61950c4827d0c0d44bb229890476141a987654321059a183811421241108c40a2090461007e0e9) (a2bN a2bZ
 (a2bU 0xeca0a50c0ce488e6cca930e6862426a4218214092050c0c409106103021a007e00a) a2bZ))))
 (a2bU 0x102cb0eace0ca860ca86ead0490e24468426216cf3068a4206a700ad9e60d14804d4e00d4b439aa1080ffa02a96873542011ff4036d2f0a684206a140ada5e14d0804d4280c5bcb29a0900b22828b79653410216450334cf08a642031090a699e114c80462120c3dcb2a18900ab18287b965431021563030f2d4a6842039450a1e5a94d0804728a0dbb541a29080b50c2b76a834520116a1832111210c0c2091088864007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x10e0c84a6ed00ca890ec4b0eca8624264218034052411110a0c4092061028807e00a) a2bZ)
 (a2bU 0xa2e0a430eac8708e0ca90e8486c46c42218414212091049108a06104c030207e00a) a2bZ)
 (a2bU 0x1949dd15981d14195160dc921cc4d0c48842a259d4d0481a9600bd4b429a0812a8841b8a76543021482a0356f2c6a84028f4a066dda0d50409a4120bcdd32a1810cad1816a89b354120624183409241110c109208c062028407e0e9) (a2bN a2bZ
 (a2bU 0xeca0acea90c0ca8d0a68906e8642264421811441121084c20a028c061030807e00a) a2bZ))
 (a2bU 0x1c19141461c15d85951219cce1d8c8508c8422699cd14841d7c80cd3b42a1900bae841b8a76453021508a0372f0c8a60249c1206ade190d44091b940d5bb421a8812c3241678ab4531023ec183821409140c4089061032028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe2ceac08ce60ca8d068b0ae28a64246421821441205082c0894089061032007e00a) a2bZ)
 (a2bU 0xcae904e86e70ac0ca870ec926a842c4221811441221103084c20a4090861007e00a) a2bZ)
 (a2bU 0x10415cc818d5cdd911e05a609d5894d04482269d950c049cb420dc53b1a2810cda501a98763451205a4902f530c6a8240fc0a062e59cd5004988120c4db3a29810a79141a98763452104ee183809405211120c108c062034007e0e9) (a2bN a2bZ
 (a2bU 0xee0c46c708e0ca89062ef0a48a64c2a421811403241121084c2094061028807e00a) a2bZ)))
 (a2bU 0x14d9d5c59c119419499ce121c845088d0c42e619d50c84117600bd4b422980920c841b9a86543102418903156eca864208b4c06ade18d5008509140cbdb429a100a12141689ba5432103dc183421211140c10a408a048430807e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x42e0a60cae6d08d062b2b0e8c6a8824421821409211140c10a4090462048207e00a) a2bZ)
 (a2bU 0xecae0304a30808e64ca8f0c68624a6c4218214092050c0a109406025101a007e00a) a2bZ)
 (a2bU 0x1d219cdc19500d5e09608da59d054d9088442a61d90d440a6ea80d4bc322988144f4419a7865431025be50334f0c8a6204aec906a5e1914c40a638c0d4c3b2298092cb1419a78653401284c183809421205141090c4092061007e0e9) (a2bN a2bZ
 (a2bU 0xecac028e0ce42b08eca8f0844826a664218054212090c0c1092060234019007e00a) a2bZ))
 (a2bU 0x1d58195019c95194e1d661cdd209048cc8442a619d50c80627e00dc3b4a29810c4d4419a8763542104e460336f0c6a8024e7ca05e269950c481100c0bd4b421a810b561417a698435021588183441221111084c20a4090849007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe84a2ec6ee0ca890cb530246ca62846241811441205120c20a0894060251007e00a) a2bZ)
 (a2bU 0xcea8ece0c460ca8ac70f0e482864a46221809411221140c20a028844c031007e00a) a2bZ)
 (a2bU 0xc40e2c8ce8a0ca4ae8c902ea28664642180544122108894089061052030207e00a) (a2bN a2bZ
 (a2bU 0xca028108cad046ac8e7224842866ae421803421241110c08a2089054030407e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRRLR : E19B.Tree :=
  a2bN a2bTRRLRL (a2bU 0xca8af02ca10ce6840c2f12b0eec86286446214f0d28a642040700a9e1a514c80480e00d43cb2a18900fb482a87965431021f690350ed28a624040110aa1da514c40880220c4d339aa09007830289a673541020f060312d4e8a6240374a0a25a9d14c4086e940c4bb521a8900ec2428976a4351021d84830d34ea6824031860a1a69d4d0408630c0c34bd2a18900f81428697a5431021f0283421211141088c40a2019007e208) a2bTRRLRR

set_option maxRecDepth 100000 in
private def a2bTRRL : E19B.Tree :=
  a2bN a2bTRRLL (a2bU 0x205958d215dc1950c161099d4e1225848c908442a5e18d508403360254bc31aa090066c02a97863541020cd803350eca6842019a8126a1d94d0480335014d43b29a081066a01a87964352100b290950f2c86a24016520aa1e590d44082ca40d4bc31aa108028444a978635412005088552f0c6a82040a11062a5d8d148402c982454bb1a28900593028a9763451020b2603350eca684200a09126a1d94d0480141214d43b29a08102824187a965432100ca3090f52ca8624019460a1ea5950c408328c0c4d3b22990803114489a76453120062285134ec8a62040c450661e9950c840188624c3d32a18900310c2987a6543102062183221141090c10a4052007e367) a2bTRRLR

set_option maxRecDepth 100000 in
private def a2bTRRRLL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2a6f04ec6ea90c0ca870e62864ca42821441221103090c08a409048a061007e00a) a2bZ)
 (a2bU 0xca10ca6e10c70486c4e8eac2864482a21821411241088c4090450232029007e00a) a2bZ)
 (a2bU 0x1ca1941950158e151a1dd1a619cd04c4c8842e25d914c84237600bc4d32a1881313841b98a64350124488833714ca860251b4a06ae1d914c049bb920bc5d322988146c18198b763451028ac283441209120c04a1094062019007e0e9) (a2bN a2bZ
 (a2bU 0xece0c6a0ca8cae66ecae508862a424281821441209090a049105024a034007e00a) a2bZ))
 (a2bU 0x1851c9a141cd9e158da24516109508c4c8422699d50c84165c80dc4b3a9a0092c9501a976845312051688334f0c68a0249f4a0629da4d50084f0920c53cb21a8902c41817a6984351204b81838054411110a0c109086202c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4ecec60ca8070ecca71308aea628842421803421241110a2094089060850407e00a) a2bZ)
 (a2bU 0xee0c86ac70e0ca8708e30e8aa86c424421811441205121082c2094061028807e00a) a2bZ)
 (a2bU 0x2195c1949d16181950d60d91a09d0c844c842a619d4d084270c80dcc3b21a810b57501b968743501296490334d0e6a8420c74a0669da0d1440a70120cd3b41a28902a91419a6873542104c0183821405111088c108c062034007e0e9) (a2bN a2bZ
 (a2bU 0x10caad08e0eca40e4c6aeca866824246821809441205120c108c062031018207e00a) a2bZ)))
 (a2bU 0x2aece0ca8e0b04906cab0c86d304e68424621314eca864203e640a629d950c8047cc80cd433a299080dd8429a8674532011bb08374f0c86a4204b120ae9e190d480496240dcbc31a2890104442b9786345102208883572ec8a64206d0c0aae5d914c804da180d5bc322990816a282ab7864532012d4503350ec68a42040850a6a1d8d14804810a0dd3c32a19081240c2ba786543201248183821441110c08a4049032007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca02a04caeae8c6ecb308e2486268c241803421241110c0494089060832007e00a) a2bZ)
 (a2bU 0x10aceca0a8ecce8a0ca87086e82646424218034112410a0c20a108c050430807e00a) a2bZ)
 (a2bU 0x181c85a1cd1521c160905d961d8d50c48c8422e5d8d5008546d00d3cb421a8813d9841a9b674530214d8a0370f4c6a82049ed206ae5a0d5004927920bd5cb2a1810c4718176a8b534120944183809241110c108a062054028407e0e9) (a2bN a2bZ
 (a2bU 0xec8e0ca8c90ae0a8ce86b0c6642a246421841405209102c108a06203101c007e00a) a2bZ))
 (a2bU 0x15d01605dd2194e11d815a05da09848cd08422699d0d480537480dcc3b229900bd6501b86793542017aa88316d2e86a042a04a066d9e10d44090a920d4bc3229810bca181a867935402168a183841421105090c089206102c007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4e90ca02ea8d26e0ca924f062c86a64421805403221141090c20a4051030807e00a) a2bZ)
 (a2bU 0xeac0ca8d0e64e8c0d06b08ae8462246a21803409241090c409048a061032007e00a) a2bZ)
 (a2bU 0x2158195c1951590e6121d8a5d48d084cc8442a61d8d508426c420dc3cb2a1900cd1481b987634501299a603530eca86420da4906a5e18d144825c0c0dc4bb2a180931f141a86975341026a4183805409211140c10a208c052007e0e9) (a2bN a2bZ
 (a2bU 0x104aeca08aceae680ca870c4e82c66424218114092210c0c20a4088251030407e00a) a2bZ))))
 (a2bU 0xe0ca80ae6c0ace2d0a8648ed12830e24684621314eca8642023240a629d950c80446480cd4339aa1080c68429a86735420118d08374f0c6a84204ad20ae9e18d5080495a40dcbc322989008d442b978645310211a883374eca862405acc0a6e9d950c408b5980c5bd32a189016a2828b7a65431022d4503370ec68a42036450a6e1d8d148046c8a0d5bc31a29080e90c2ab7863452011d2183811421140c08a4049032007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xce0ac48cf060ca8b0e4c870e8a624264218114032411050a0c4092061028807e00a) a2bZ)
 (a2bU 0xb00ca0f0c64aced0e8b0a682486864221803405221140c10a088c052029007e00a) a2bZ)
 (a2bU 0xa1c191419518d521c5e10a15d84d508c482a25d950c805f3c80dcb439aa0092dc601b876945301292488316f2c86a20523ca0625e9914c481728c0c4bb52298109ea141796a85431204b01838054411110a0a4092060849007e0e9) (a2bN a2bZ
 (a2bU 0x8c0ca0a2ce8eacc6e3108e6264a864421803409205110c20a408905402a007e00a) a2bZ))
 (a2bU 0x1c1908211d8d85c19519d215c94454cc8904262dd950c84192c80d4bc321a8092e5881ba976543210654c036f0d468a402af9105ee25914c0853f940d45b4a9a100b2714189b7a354201618183821441090a089106044a034007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x8c06c8ec30c702e70eb0a8c26a4a844218034052210c0c40a0892061019007e00a) a2bZ)
 (a2bU 0xec60f0420c4eaaec2ca91268a2848664218054092410a0c2094061030219007e00a) a2bZ)
 (a2bU 0x19c5c1951961cc18d4de04a2509cd094845022a5d94d004a17c20dc53b29a010cec501a9876435120548902f512ca682051b8a066e19d0d404991920cc5b39a2810b5d141a987635421046e183811405209120c408a061034007e0e9) (a2bN a2bZ
 (a2bU 0xad0ae0eac88cead2b06ea868642264421811421209140c04a409024902a007e00a) a2bZ)))
 (a2bU 0x102ce8cb2e0ca860d2470708cb0f242684a422152f0c86a42074680aa5e190d4804e8d00dbcc32298901c6502b798645310238ca036cf1268a2405c510ad9e24d14408b8a20c53cb2a189015e2828a7965431022bc50334ed08a624033c90a69da114c40867920d3c4b1a289015a182a78963451022b4303512ec68a2402bc50aa25d8d14408578a0cc3d32a18901880c2987a65431023101838092111410a0c2091064007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcaef0cc04ae06aecae93048a2846684221803409205120c10a2094064019007e00a) a2bZ)
 (a2bU 0xace0eac2ed02aa6c0ca908e66482846421805409241120c208c051030229007e00a) a2bZ)
 (a2bU 0x1cd6195a1c40d9c1951e0596114d048c8904226dd950c4821b480d4bc321a8812bf881ab976543120728c036f0d2a86402b45105ee1a50d4049ed120c55cb1aa010b7c181a8b97534201944183821441090a089406045102a007e0e9) (a2bN a2bZ
 (a2bU 0xcaeeca0ca802aecb0e8706ce26846484218034052410a0a2094089061050807e00a) a2bZ))
 (a2bU 0x159c09d59c19519cd211a61615cd04c8c48422a5d94d084217c80dcc3b2a1810ac5501b968745301274c90334d0ea68420894a062dda54d080616920cd3b41a289035c141a9678354210586183811405121088c408a061034007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc80caceae8c50708ad2b04e64a28246218114032410a0c40a0892060451007e00a) a2bZ)
 (a2bU 0xeca0a6ceac8ec90e0ca90e86846224264182144120508894089060251032007e00a) a2bZ)
 (a2bU 0xc4b0e28062e0eca90eacc6908a264c6421811441221105082c20a4060819007e00a) (a2bN a2bZ
 (a2bU 0x6e30680e84cc04e30e8aca86ca842a4621805409241082c40a209106101a007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRRRLR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcec860aec0d048aac90f08e4a864242621805411221141082c2091088864007e00a) a2bZ)
 (a2bU 0x1062a8e0e48cce8a0f024ca68ca48264621809421211140c40a028845102a007e00a) a2bZ)
 (a2bU 0xe1d9580dc5e1499d502049d950d04948d042a1e594d0805aa440cd433a1a900a3e841ba876453021532c03516ec68a402fa5405ee9a0d50049ce920bcdd31a280948518176a9b3541023dc1838114412089408a061052028407e0e9) (a2bN a2bZ
 (a2bU 0xacf0ac0e8caca9008ca7086e8264642421803411241108c20a108844c032007e00a) a2bZ))
 (a2bU 0x191e0c40d49dc1951645a0da610950c858842a61d950c0495d240d4c33aa18812ba4418a976354012574503152ce6a8204ae8906269d94d00495d0c0c4d33a9a0812ba141a98765431023ce183811441221109084c20a4061007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc30a8c0ca80ec650a2d306e848a662e421803409211120c04a2094064049007e00a) a2bZ)
 (a2bU 0xcacaea90ecaec410c726e508642462281811441105082c20a0894061032007e00a) a2bZ)
 (a2bU 0x195e19415d91c1914d1609a60dc90c848c442a59e10d480674420dc4bb2299084e9501b978645301296c50356ed086a2049a49069e61950c40a430c0dcc3b29a009240141b96873541025e8183805411221140c4092089060807e0e9) (a2bN a2bZ
 (a2bU 0x8062eac06e2eb0cb28710e8cca62484421811405203121088c209406102c007e00a) a2bZ)))
 (a2bU 0x8aecca4ee0ca80af0c270c2b30e846422684172f0c6a842070b00ae5e18d50804e1600d4c3b2a1908175902a98765432012eb20372cf086a2406a110ae59e10d4408d4220c5bcb1aa1081a62828b79635420134c50356f0c8a642039c90aade1914c80473920cd45b2a18901061829a8b654310220c303730ec6a842050450ae61d8d50804a08a0dd3c31a29080a30c2ba786345201146183441121090c08a2094061007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xca0ec848aecc0e64ae8d0a62684a62421805441221088a109206025101c007e00a) a2bZ)
 (a2bU 0xace0ac80ca8ca4eac6ef04646286242818414112090a0a2091050248434007e00a) a2bZ)
 (a2bU 0x185dce158195cc1950a1cd61e50490d4508425e298d1480663440dc4bb29a108473501a8976354012508882f730c68a402a90a062a59d50c481d3120c4dbb1a2900c301418a9765430216b41838054112210c0c4092060831007e0e9) (a2bN a2bZ
 (a2bU 0xe2cc850e0e260c8e4ca90ae6a86426a4218214112090c0a4091060452018207e00a) a2bZ))
 (a2bU 0x1a211581951c9e159021cd5194cc5088c442a61d950c8060d600d43b4a1a8094014418a9674350127a660316d2e6a8024e70a05ea61950c481040c0bd4b41aa090339141796a8435021672183441211121084c10a2094048807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x2a8ee0ca880b0c6c50e30e46c64a8426218054412031110a0c08a4092049007e00a) a2bZ)
 (a2bU 0xca702e804e20eacce904ea908a624c4621811405203121088c20a4054029007e00a) a2bZ)
 (a2bU 0x59c1941d951d20999160e2a4d490d488c442a25d94d080640420dc4bb1aa010ab6441ba7863451029e8503530eca682411e8906dea18d1440a7c0c0d45bb1aa010c74141b9876453120530183811405221140c20a4090861007e0e9) (a2bN a2bZ
 (a2bU 0xe2e8ce90a60ca8c6b02a50eac68246421821409205140c409028906102a007e00a) a2bZ))))
 (a2bU 0xcaa04ec0f0c488ad06ed0ea452906864262214cf306a842066610a99e60d50804ccc20d4c3b1a2890162602a98763451022c4c03512ec68a24065d40aa25d8d14408cba80d43cb1a289018e282a879634510231c50334ed0a862402ec90a69da150c4085d920d3c4b1a2890191182a78963451023223034d2f086a2402fc50a9a5e10d44085f8a0cb3d42a189009d0c2967a854310213a1838414212111089108a064007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x48a90e0ca890cad0e8706e4c26a6424218034092050a0c40a2089051034007e00a) a2bZ)
 (a2bU 0x10c40ec2b0ca6c8ae102eca86826a468421811441221108a0494052049028207e00a) a2bZ)
 (a2bU 0x15d1cd60dd49d61181950e609c50c9988442a61d950c8424fe00dc4bb2a1900ab94419b8764532107c0503370ec6a8420ed890662dd950c841f00c0cc5bb29a1083b61417a9865430213e4183441221105090c20a4090861007e0e9) (a2bN a2bZ
 (a2bU 0xca0ac6eeca80ca88ceb0e6c8264426421821441211108a409045024902a007e00a) a2bZ))
 (a2bU 0x151da0211c11d4dc96114e1a1d9484c4c9842a25d914c841c5600bc4d32a1810a04881b986a5432014088835712c6a8402e0ca06ae1a4d50805ba920bc5cb1aa010b7518178b693540217062834212050c0c08a2094061019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xeca8ec0ca02ec8c70a8b30e628646a4421805421241090c10a2094060850207e00a) a2bZ)
 (a2bU 0xc8e706a4eead0808c6a512eca8642c4221821411241103084c40a0891062007e00a) a2bZ)
 (a2bU 0x19c4195d5a100e1189205da4a15d094cc4842a59e0d508424dc20dcbc321a900c50441b987653401289660352f0ca86024b54a069e2594d0481f70c0dc4bb229809435141b879635401251a183805409211140c10a409204a007e0e9) (a2bN a2bZ
 (a2bU 0x10c60e2c6aeea90c0ca870e62a824648421811441221082a409048a061050807e00a) a2bZ)))
 (a2bU 0x1855dc158d91d4194961c85e0d090c50c8422e5d8d500850c500d3cb421a8811f0841a9b6734502144aa0372ed068a4027fd106ae618d140490d940bd5cb2a1810a24181967ab3451023f6183809241110c109206204c028407e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x50684e0ca806ecce70512ae6c8a262a421811421241104c40a2090861048207e00a) a2bZ)
 (a2bU 0xec2e4cb08102e06ecca9068a84a662c421821441209104c10a404a030219007e00a) a2bZ)
 (a2bU 0x1d841950109d9da1155a08e5cc614d08c8442a25d914c8066e600dc4b3aa1810ab54418b976453120556503370ec6a8240ee490626dd950c0863d8c0cc5bb29a10829a1417a8965340214ac183441205121090c20a4090861007e0e9) (a2bN a2bZ
 (a2bU 0x10ca8aed00ea8c0a4ef04ca866428246c21809421205140c4089061032018207e00a) a2bZ))
 (a2bU 0x1960499d5c194c15c59952124dd0c850c842a25d914c409f7600bcc532298811eb841b9a8654310243e8833714ca86043124a06ae5d950c049b8920cc5d3229810c48181a9b7635401288e283441221108c20a1094060419007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xd040ca2ec0e6acac8f5247088a26642841821441205110c02a4090861052007e00a) a2bZ)
 (a2bU 0xcc0e24ecb060a2cf08a4e708a2864864218034052111410a0c40a2060819007e00a) a2bZ)
 (a2bU 0xe6ac030ea4c8e0ecaca8e6c428682a641809203090c20a405044c03101a007e00a) (a2bN a2bZ
 (a2bU 0x4cce80cac8b0ee6a912b046a862624421811441205120c20a0894060249007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRRRL : E19B.Tree :=
  a2bN a2bTRRRLL (a2bU 0xe0ca900c2a0ca86eb026c8b0c4d04e46286421350eca8642021680a6a1d950c80442d00d44b3aa19080cb902a896754320119720374f0c8a624039d80ae9e1914c40873b00dc3cb1aa1080e6482b87963542011cc90330ed486a24039490a61da90d440872920c3dd321a89007618287ba64351020ec3030f6d46a824021050a1eda8d50408420a0db3cd29a1080e40c2b679a5342011c8183841121090a1088862054007e208) a2bTRRRLR

set_option maxRecDepth 100000 in
private def a2bTRRRRL : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcaae0ae50e0ca870ac890e48642642c21411221141084c40a109088a060207e00a) a2bZ)
 (a2bU 0xa40ca0ae2cae4c902e70ce6268c864421811409221140c04a408a051028207e00a) a2bZ)
 (a2bU 0x1d585a05c0d5d981d49d522509490d0c8442a25d914c48233600bc4d329a0812f8841ba98645310240c8833714c8a62051f0a06ae1d914c805e4920cc5d322980947b181a8b76354021736283409205140c40a1092062019007e0e9) (a2bN a2bZ
 (a2bU 0xcae0a6c0ca8cea88acf0ea686244242618214112090c0a049105024a034007e00a) a2bZ))
 (a2bU 0x19519c5a1cc91e2580615ca594d0c8548c42a61d950c0856c600d4c339aa1082b94417a986435012526503350cea68402934905e6a1914c049498c0cc533aa1900a4d1417a9863542103c8183421211105088c10a2094064007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0accf0a80ace62470ed3048248a664821805403221141090c20a4091060807e00a) a2bZ)
 (a2bU 0x240ca6e8a0a8ecd082f08e48c6a246421803441205120a2094089061048807e00a) a2bZ)
 (a2bU 0x195dc195161d8c18d4e1c9a551c8d08484502a619d50c841e1420dc53b2a18904bd501a79865341027e4902f730c86a403198a066a1d950c0857f120cc5b39a2900bab141a7986534120666183811405221140c408a060831007e0e9) (a2bN a2bZ
 (a2bU 0x240ca0ae868e6cf0c2ad0848ca6246421803405241120c089408906102a007e00a) a2bZ)))
 (a2bU 0xcaa0c9004e70c8b0c2ed0ea7230e82864462150ed2a8624066a10aa1da550c408cd420dcc3b21a8901bb602b9876435102376c036f12c8a62405cd20ade25914c408b9a40d44bb1aa090174302a89763541022e860352ed06a824041490aa5da0d5040882920d3cc31aa090149182a79863541022923034f2d0a6824026450a9e5a14d04084c8a0d33cc1a28901260c2a679834510224c183809421241110a2089054007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc2ca40eac0b0ced0e68290e84a66824214052031410a0c08a4092089061007e00a) a2bZ)
 (a2bU 0xecaa10268f0c0ae28ca90ec68264c44621841421209090a2090464051018207e00a) a2bZ)
 (a2bU 0x19541d8c21951e119a109e514c90c84844c2a61d950c80660c40d4bc3229881296481b9876435012788883172ec6a8043254c062a59d4d0805a0920c4d339a2810aae141a9876354120734183811421209084c40a2051034007e0e9) (a2bN a2bZ
 (a2bU 0x8e0ca8c906e0ca8e850b04a64a62c26421803421241111084c4092061028807e00a) a2bZ))
 (a2bU 0x14551d819611c194ca1195d0c6490e0c8442a61d950c84207e00d44b39a280940e4418b9765432017bc503152cea86420cd490626dd950c805f88c0c4dbb1aa1083a11417a9863540213ee183421241105090c40a1092060807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x60caa0e486c930e8e4d10e6a8c2a464221805411209121082c20a4089054007e00a) a2bZ)
 (a2bU 0xc40ca0a2ec6ec2ca8f30e8486a2462841803441211120c0891088462034007e00a) a2bZ)
 (a2bU 0x1d5d21c1950c09c5591618618dc90c44c942a61d950c84279e00d4c33aa1890401301a978635412080250352cf086a2410049069e6194d0482018c0d3c349a2890403141a76984531208061834092211110c0c04a4092089007e0e9) (a2bN a2bZ
 (a2bU 0xecad0e8406c4e0a90ca8ea8c2864a624218054412090a0c109206023101c007e00a) a2bZ))))
 (a2bU 0x10c2ae0ca886b0ce0ca86b0e6d0ce264824421530ec6a842060280aa61d8d50804c0500cc53b1aa1080eb90298a763542011d72036f50c68a2402dd40adea18d144085ba80dbc4b1a290817f482b78963452012fe90316f4c68a24028ca0a2de98d1440851940d5bb42a18900b5242ab76854310216a4832f0d46a82405b050a5e1a8d50408b60a0cb3dd29a0900e40c2967ba5341021c8183821141090c4088862031007e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe2a0c80ca8acf084906f02e646c862a4218052091410a0c40a0289061052007e00a) a2bZ)
 (a2bU 0x6c0ca06ce4ae4cd0e8708ea2a84864221803411241120c20a108c050428807e00a) a2bZ)
 (a2bU 0x8c1941d184d2145d521daa0e491584c8482a61d914c8420b420dcc3b1aa010c97501b97863451028f250356d0e86a402ee0906a61d950c40a3c0c0d44b3a9a081490141a9786453210458183805411241120c4091088862007e0e9) (a2bN a2bZ
 (a2bU 0xec20b0c6c0ae8902ec8aec7086a4244621811421241088c04a025403101a007e00a) a2bZ))
 (a2bU 0x1c15191a1d41951951e160de11ccc4848c8422e59cd14805b2d00c3cb52a1900b1e841b9a76453201506903730d46a8042d91106ae618d50408fc140c4dd329a010b4818179b6a4350214c0283809241120c20a046104c019007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xaec0cae90ac0c8acb06f08e68264642421803405221140c10a088c04a031007e00a) a2bZ)
 (a2bU 0xec0ca86ec0c8aeb0ec70e848a62246421803421241108a209048906104c007e00a) a2bZ)
 (a2bU 0x1ce019501d4990e1d5e608e0e4991944c8442a259d50c4815d420dcc3b2a19082ba4819a8765341028ec503750ce6a80251d8906629d8d5040a3b0c0dc533a9a009476141a89765432104c4183811421241108c40a2088461007e0e9) (a2bN a2bZ
 (a2bU 0xec8c04ae064ec8b0eca8f0ca2a648624218094212050c0c409106103021a007e00a) a2bZ)))
 (a2bU 0xea8cca4e02ecac0ea8b08e694527062486241712ec8a642077700ae25d914c804eee00d44bb22989012d842a897645310225b083712ec86a4204bd10ae25d90d480497a20bdc4b29a1081d32827b8965342013a6503374eca6842053890a6e9d94d0804a7120d45cb1a29081d5182a8b963452013aa303536ec68a42067450aa6dd8d14804ce8a0dbcd32a189010b0c2b79a6543102216183409211140c10a4092062007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4cece6e0ac40ac4eca92f086a826284621803411205120c08a2094064019007e00a) a2bZ)
 (a2bU 0xc0ce280ace2ae8c708ce8f30a862464421805411221141082c4092060829007e00a) a2bZ)
 (a2bU 0x19cdd95c195140a0d99e0c9d520d04885042a5e1950c8066b600dcb3c2a1900c984419b87653420167c60314d2e68a024b68a05e6a194d0085830c0bc4b51a289024b1417968a54302177c1834412111050a0c08a2094049007e0e9) (a2bN a2bZ
 (a2bU 0xaeac90806ea0ca8eb04c50c64c628264218034212051110c0c4092061028807e00a) a2bZ))
 (a2bU 0x15d419c9c1951e190d20d960959048cc48422a5d94d00861f480dcc3b229810c3c501a869735402187a90334d0e68a204898a066dda14d080611120cd3b41a2890358141a9678354210706183809405121090c408a061034007e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc0caa90ec0e8c650c8f0d26a84a6264221803405221141090c20a1090864007e00a) a2bZ)
 (a2bU 0x90e08460ca88ec4cea8470ec62aa242618114212090c0a2090250449034007e00a) a2bZ)
 (a2bU 0x60acee0ca810c8eac2f0acae4282664481803409140a048a05104c032029007e00a) (a2bN a2bZ
 (a2bU 0x8ecceae0c8a0e64cca8a527026a4486221809441221104c10a4092060219007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRRRRR : E19B.Tree :=
 (a2bN (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xec80ad048ace064ecca930ec26a48624218094052210c0a4091061052018207e00a) a2bZ)
 (a2bU 0x102ccea0ec86eac808b02ca868a46264421811421205140c40a088825102a007e00a) a2bZ)
 (a2bU 0x1941c5581921d5d8c9a1521e4c4850cd0842a619d50c80543c20cc53b29a10848c501a789653420188c902f512c86a024a5ca066a1d90d448115920cc5b39aa010a551417a8964530214a0183805421241110c408a061030807e0e9) (a2bN a2bZ
 (a2bU 0xecaa06ecf04ccea80ca90a6448622826418054412090a094089060251032007e00a) a2bZ))
 (a2bU 0x1585e15901d8d515d81194d9e050c848c842e619d4d048179600bd4b429a00930b841b9a86534102616903374cea68240c28c06ade18d1408584940cbdb41a2900b09141798ab534120610183411221140c20a108c048430807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xe0ca8af0c708ea4102cece8484ca664221805409221111082c2094089064007e00a) a2bZ)
 (a2bU 0x420ca8af06c90e2e4b10e6c8ca6264421803409241110c40a208846101a007e00a) a2bZ)
 (a2bU 0x2190194c099d61d26159950da0dcc495048429da610d480602c40dbb449a2810c05441a897645321068460370f2ca86420cc4a06a1da514c48198920d34c39a29083b3181b69784351207662838114412050a0c20a0894019007e0e9) (a2bN a2bZ
 (a2bU 0xe4c0ac0ca8eb0c868d04d08e86a2624421811241121084c20a028c061050807e00a) a2bZ)))
 (a2bU 0xe084cc06e290e72ab04ced3026ae68a26844212cf50a682403c220a59ea14d040878440cbb452a18900f08429768a5431021e1083750cea682403c180aea19d4d040878300dc53b2a18900f0502b8a765431021e0a03134ce6a84205a4c0a2699cd50804b4980d4bb41aa090144242a97683541022884834f30c68a24051060a9e618d14408a20c0db3cd1aa1081690c2b679a3542012d21838094212109208905402c007e208) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x6ec0cae04c8b08e90cb2d0e48a42642261811421241108c4092088261030407e00a) a2bZ)
 (a2bU 0x2e0eca808ea6c2eaca8b0e66c84244621821405241108c4089062031018207e00a) a2bZ)
 (a2bU 0x1d941950158ddd1619a150a49e0d08c48c442a25d8d5084268e00dc4b3a2989040c4418b79643510254e503172ec86a2412e89061ee590d40865c0c0cc53b1aa0092411417a8963540215da1834412051110a0c08a2094061007e0e9) (a2bN a2bZ
 (a2bU 0x10ca8aed00eca80eac6ceca866428246421809405241120c108c062031018207e00a) a2bZ))
 (a2bU 0x15d85c190c185c995121cd6189c90d44c84269e1914c409c0c40cd3b4229881276841b8a67354210850a0374ed06a8024efd1062e99d4d084213980d5bc321a80922f28167a8b4530123f8183821441208c109404a031028407e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xcc40ecb06c0b0e8308af0a6ca264882641803405221141090c40a089108a007e00a) a2bZ)
 (a2bU 0xcea20cf0886502e10ae50a8c86a244c621811403241121084c08a2094049007e00a) a2bZ)
 (a2bU 0xb0ec4cae0e8cec280c2eca648226864a1209105090c02a408a05204c031007e00a) (a2bN a2bZ
 (a2bU 0xec0ca08acec6e8aec912e4682a6642421821409241104c4090289061032007e00a) a2bZ))))
 (a2bU 0xe062c0ca8c8f0aad0e6f248707304248a64221512ec8a62406c300aa25d914c408d8600d4c3b21a9080ce882a987643520119d103712ce68a42033910ae259cd1480467220c5cbb1aa09010f2828b97635410221e503572ce8a624064090aae59d14c408c8120c4dbb2a189019018289b76543102320303536cea6824043c50aa6d9d4d0408878a0d4c3b2a19080ad0c2a987654320115a1834412110a0c10a2094060807e208) (a2bN (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x26b0e8e0c6a0ca8d0e25046ec46a8248218094052031110a0c20a4054029007e00a) a2bZ)
 (a2bU 0x4ceae70c0e908e6c0ca90cea82a6424621821441209104a408905104a030207e00a) a2bZ)
 (a2bU 0x1d60d9a15c414dc1951d0d96058d048c89042629d950c80522480d4bb429a009294841ba867453021488c036f30c6a8204a51205ee6190d4085a0140d4db41a2900b40141798ab543120942183811441120a208c061048430807e0e9) (a2bN a2bZ
 (a2bU 0xeca0caae4cd0a4e108a6e6c868248426218414092050a0a2090289061054007e00a) a2bZ))
 (a2bU 0x2185c0d918d61c1950d21c555e1950c848842a61d94d080543480d4c3b29a1083b5501a967843501276288314d2e68a2048e0a06699e0d1408507920c4bd31a2810a4a181896a7345021578183821441111084c1094062028807e0e9) (a2bN (a2bN (a2bN a2bZ
 (a2bU 0xc80caacee690cc50a9290e464a2842261803411241104c40a2089060852007e00a) a2bZ)
 (a2bU 0xe82cf0460a24ea8e0ca870c8ac648264218054212090c0c4092051030229007e00a) a2bZ)
 (a2bU 0xdc419411d49d90e16249925c60d1948c8442a61d94d00864e440dc4b3a9a0094524419b8765340218fc503370cea68042ffc906629d90d440a390c0cc533a1a88148c141a89673450218541838094212110c0c10a0492064007e0e9) (a2bN a2bZ
 (a2bU 0xeca0af0ce0c6ad0a8ca9086e6824244621821441209090c10a045023401a007e00a) a2bZ)))
 (a2bU 0x211d85c18d59e15005c9950ca1588d4508c422a5d8d504095e440c4d33a1a809259841ba976534102578903734ce68a0249651062ad9d50c8414e980d5bb42a19009e424197b865430123e4303811421240c40a2050829018407e0e9) (a2bN (a2bN (a2bN (a2bN a2bZ
 (a2bU 0x4c0ca8eced08a70ca90af248a62642241811421241104c02a208c060851007e00a) a2bZ)
 (a2bU 0xea80ca0c2e68502eb0c70e8a24c6864a218114052410a0c40a0892061018207e00a) a2bZ)
 (a2bU 0xc1941da514915e0c4e4a1a25c5105948c842a59e10d440a6fa20d44bb2298094d4301a87965430129a8503530eca86204b849069e61950c409700c0d3cc32a18094d2141a78964530129a4183805409241121090c10a2094007e0e9) (a2bN a2bZ
 (a2bU 0xeca0aca2d0e0ca8ce9070a6e26488644218054411110a0c10a088c060232007e00a) a2bZ))
 (a2bU 0x194160195cdd14a195a0c66049c50c890c42a5da10d480629c20dc4bb229900c52501a978645310280050356d0e86a402f449069e25950c40a230c0d44bb29a081431141a9786345012446183805411241120c4090889062007e0e9) (a2bN (a2bN a2bZ
 (a2bU 0x2eaa8ee04c60ca8ce708e490c864246a21809411221140c40a028844a031007e00a) a2bZ)
 (a2bU 0x8ae0ac8070e2ca8cae308ae2c64468421841421205088c1092054030229007e00a) (a2bN a2bZ
 (a2bU 0xc40ca0ce86cf0890e6b0a4e8a62246421821441205102c089408906102a007e00a) a2bZ)))))

set_option maxRecDepth 100000 in
private def a2bTRRRR : E19B.Tree :=
  a2bN a2bTRRRRL (a2bU 0x10c4e2e0c6a8b0ce06ce30ca870f24886a2442152f0c8a64204a220aa5e1914c80494440d4bc31aa1080be842a978635420117d08372f0ca864204a120ae5e1950c80494240dcbc329a1080be442b978653420117c883570eca8642049cc0aae1d950c80493980d5c3b2a190807d242ab8765432010fa483730eca8642022060ae61d950c804440c0dc4b3aa189007e142b89675431020fc283811421240c40a2051018807e208) a2bTRRRRR

set_option maxRecDepth 100000 in
private def a2bTRRR : E19B.Tree :=
  a2bN a2bTRRRL (a2bU 0x15d09a150e1da01d90c124e1d9d49a4d44c48842a5e18d148403260254bc31a2890064c02a97863451020c98030d6f2a684201624121ade54d04802c481435bca9a0810589018796b3542100b10890f2d66a824016210a1e5acd504082c420d5b4b9aa108058604ab6973541200b0c0556d2e6a8204161806a5ed94d08402c24254bdb29a090058482a97b65341020b090334f70a86420160a1269ee150c4802c1414d3dc2a18810582817b96a4532100c8488f72d48a6240190909ee5a914c40832120c4dd32a190806418489ba65431200c83051374ca86204190605a2de950c8402c0a2345bd2a189005814268b7a5431020b0283441120a208c061019007e367) a2bTRRRR

set_option maxRecDepth 100000 in
private def a2bTRR : E19B.Tree :=
  a2bN a2bTRRL (a2bU 0x20595194e1dc1950c15a090e5d5a609c4c908442a5e18d148403060254bc31a2890060c02a97863451020c1803350eca8642017e8126a1d950c4802fd014d43b2a188105fa01a87965432100ac90950f2ca8624015920aa1e5950c4082b240d4bc31a290803a444a978634512007488552f0c68a2040e91062a5d8d1484010982454bb1a28900213028a976345102042603350eca8642009c9126a1d950c480139214d43b2a188102724187a965432100723090f52ca862400e460a1ea5950c4081c8c0cc53b2a190802e14498a7654312005c285314eca862040b850661e9950c8400b0624c3d32a18900160c2987a654310202c183221141090c20a4051007e367) a2bTRRR

set_option maxRecDepth 100000 in
private def a2bTR : E19B.Tree :=
  a2bN a2bTRL (a2bU 0x1d94411d9559e10e018c9cd649da61450c904842a25d950c8400ec42544bb2a189001d882a897654310203b103530ce86a420116112a619d0d448022c2154c33a1a881045841b98764532100a6c09730ec8a624014d80ae61d914c40829b00dcbc321a908052484b97864351200a490572f0c86a204149206e619cd50840289825cc339aa090051302b98673541020a2603530cea68420064912a619d4d04800c92154c33a9a081019241b897645321006e309712ec8a62400dc60ae25d914c4081b8c0dc4b3a2990801b144b8967453120036285712ce8a620406c506e619cd148400a8625cc339a28900150c2b986734510202a183811441220a408a051007e367) a2bTRR

set_option maxRecDepth 100000 in
private def a2bT : E19B.Tree :=
  a2bN a2bTL (a2bU 0x1c195012145819611c5095da1ce165a0dcc488c42a61d950c84024e0254c3b2a1890049c02a9876543102093803512ec8a642006a112a25d914c4800d421544bb22988101a841a78964532100909094f12c8a624012120a9e25914c40824240d4c3b2a1908047444a987654312008e885530eca8620411d106269d914c8400f98244d3b22989001f30289a7645310203e60314f2ca86420098a1229e5950c48013141453cb2a18810262819a876453210048489350ec8a624009090a6a1d914c40812120c3d4b22990804618487a9645312008c3050f52c8a6204118606629d950c840178a24c53b2a189002f14298a7654310205e283411241120c40a2019007e367) a2bTR

set_option maxRecDepth 100000 in
private def a2bpre : List E19Cert.Row :=
  [⟨[63],[],[(193,1,205163983024656),(194,1,205163983024641),(196,1,205163983024161),(200,1,205163983012641),(208,1,205163982766881),(224,1,205163977851681),(321,1,205159956492816),(322,1,205159956492801),(324,1,205159956492321),(328,1,205159956480801),(336,1,205159956235041),(352,1,205159951319841),(385,1,205159453176336),(386,1,205159453176321),(388,1,205159453175841),(392,1,205159453164321),(400,1,205159452918561),(416,1,205159448003361),(577,1,205031107473936),(578,1,205031107473921),(580,1,205031107473441),(584,1,205031107461921),(592,1,205031107216161),(608,1,205031102300961),(641,1,205030604157456),(642,1,205030604157441),(644,1,205030604156961),(648,1,205030604145441),(656,1,205030603899681),(672,1,205030598984481),(769,1,205018524561936),(770,1,205018524561921),(772,1,205018524561441),(776,1,205018524549921),(784,1,205018524304161),(800,1,205018519388961),(1089,1,201938731020816),(1090,1,201938731020801),(1092,1,201938731020321),(1096,1,201938731008801),(1104,1,201938730763041),(1120,1,201938725847841),(1153,1,201938227704336),(1154,1,201938227704321),(1156,1,201938227703841),(1160,1,201938227692321),(1168,1,201938227446561),(1184,1,201938222531361),(1281,1,201926148108816),(1282,1,201926148108801),(1284,1,201926148108321),(1288,1,201926148096801),(1296,1,201926147851041),(1312,1,201926142935841),(1537,1,201668450071056),(1538,1,201668450071041),(1540,1,201668450070561),(1544,1,201668450059041),(1552,1,201668449813281),(1568,1,201668444898081),(2113,1,135968033354256),(2114,1,135968033354241),(2116,1,135968033353761),(2120,1,135968033342241),(2128,1,135968033096481),(2144,1,135968028181281),(2177,1,135967530037776),(2178,1,135967530037761),(2180,1,135967530037281),(2184,1,135967530025761),(2192,1,135967529780001),(2208,1,135967524864801),(2305,1,135955450442256),(2306,1,135955450442241),(2308,1,135955450441761),(2312,1,135955450430241),(2320,1,135955450184481),(2336,1,135955445269281),(2561,1,135697752404496),(2562,1,135697752404481),(2564,1,135697752404001),(2568,1,135697752392481),(2576,1,135697752146721),(2592,1,135697747231521),(3073,1,130543791649296),(3074,1,130543791649281),(3076,1,130543791648801),(3080,1,130543791637281),(3088,1,130543791391521),(3104,1,130543786476321)]⟩,
   ⟨[63,193],[],[(769,2,130471312957701),(1281,2,134594481561861),(1537,2,134787755090181),(2305,2,184072504811781),(2561,2,184265778340101),(3073,2,186327362642181)]⟩,
   ⟨[63,1568,2336],[],[(193,3,205163982954756),(194,3,205163982954816),(196,3,205163982955536),(200,3,205163982963216),(208,3,205163983024656),(321,4,167655832232196),(322,4,167655832232256),(324,4,167655832232976),(328,4,167655832240656),(336,4,167655832302096),(385,4,167656838865156),(386,4,167656838865216),(388,4,167656838865936),(392,4,167656838873616),(400,4,167656838935056),(577,4,151420855853316),(578,4,151420855853376),(580,4,151420855854096),(584,4,151420855861776),(592,4,151420855923216),(641,4,151421862486276),(642,4,151421862486336),(644,4,151421862487056),(648,4,151421862494736),(656,4,151421862556176),(769,5,167862191988996),(770,5,167862191989056),(772,5,167862191989776),(776,5,167862191997456),(784,5,167862192058896),(1089,4,153482440155396),(1090,4,153482440155456),(1092,4,153482440156176),(1096,4,153482440163856),(1104,4,153482440225296),(1153,4,153483446788356),(1154,4,153483446788416),(1156,4,153483446789136),(1160,4,153483446796816),(1168,4,153483446858256),(1281,5,169923776291076),(1282,5,169923776291136),(1284,5,169923776291856),(1288,5,169923776299536),(1296,5,169923776360976),(2113,4,202831614386436),(2114,4,202831614386496),(2116,4,202831614387216),(2120,4,202831614394896),(2128,4,202831614456336),(2177,4,202832621019396),(2178,4,202832621019456),(2180,4,202832621020176),(2184,4,202832621027856),(2192,4,202832621089296),(2561,5,203037974143236),(2562,5,203037974143296),(2564,5,203037974144016),(2568,5,203037974151696),(2576,5,203037974213136),(3073,5,205099558445316),(3074,5,205099558445376),(3076,5,205099558446096),(3080,5,205099558453776),(3088,5,205099558515216)]⟩,
   ⟨[63,208,1568,2336],[],[(784,6,167862192058896),(1296,6,169923776360976),(2576,6,203037974213136),(3088,6,205099558515216)]⟩,
   ⟨[63,416,2592,3088],[],[(208,7,203987983086096),(336,7,204004089213456),(592,6,185505698624016),(656,8,202961469125136),(784,8,202973548720656)]⟩,
   ⟨[63,1312,2592,3088],[],[(208,6,205163983024656),(336,8,186347495436816),(400,8,186347998753296),(592,8,170112519057936),(656,8,170113022374416),(784,9,185514506662416)]⟩,
   ⟨[63,208,1312,2592,3088],[],[(321,10,205026325963011),(322,10,205026325963056),(324,10,205026325963536),(328,10,205026325967376),(385,10,205027080937731),(386,10,205027080937776),(388,10,205027080938256),(392,10,205027080942096),(577,10,188598076055811),(578,10,188598076055856),(580,10,188598076056336),(584,10,188598076060176),(641,10,188598831030531),(642,10,188598831030576),(644,10,188598831031056),(648,10,188598831034896),(769,11,205163983020291),(770,11,205163983020336),(772,11,205163983020816),(776,11,205163983024656),(1089,12,188594049523971),(1090,12,188594049524016),(1092,12,188594049524496),(1096,12,188594049528336),(1153,12,188594552840451),(1154,12,188594552840496),(1156,12,188594552840976),(1160,12,188594552844816),(1537,13,188663003881731),(1538,13,188663003881776),(1540,13,188663003882256),(1544,13,188663003886096),(2113,12,204957874921731),(2114,12,204957874921776),(2116,12,204957874922256),(2120,12,204957874926096),(2177,12,204958378238211),(2178,12,204958378238256),(2180,12,204958378238736),(2184,12,204958378242576),(2305,13,204962404770051),(2306,13,204962404770096),(2308,13,204962404770576),(2312,13,204962404774416)]⟩,
   ⟨[63,1104,1184,2320,2592],[],[(193,14,204953848389891),(194,14,204953848389936),(196,14,204953848390416),(200,14,204953848394256),(321,15,204957874921731),(322,15,204957874921776),(324,15,204957874922256),(328,15,204957874926096),(385,16,205031106486531),(386,16,205031106486576),(388,16,205031106487056),(392,16,205031106490896),(577,16,205159453171971),(578,16,205159453172016),(580,16,205159453172496),(584,16,205159453176336),(641,15,205087226274051),(642,15,205087226274096),(644,15,205087226274576),(648,15,205087226278416),(769,14,188606632435971),(770,14,188606632436016),(772,14,188606632436496),(776,14,188606632440336),(1281,17,188606884094211),(1282,17,188606884094256),(1284,17,188606884094736),(1288,17,188606884098576),(1537,17,188671055962371),(1538,17,188671055962416),(1540,17,188671055962896),(1544,17,188671055966736),(2113,17,205018272899331),(2114,17,205018272899376),(2116,17,205018272899856),(2120,17,205018272903696),(2177,17,204954099065091),(2178,17,204954099065136),(2180,17,204954099065616),(2184,17,204954099069456),(3073,18,205163983020291),(3074,18,205163983020336),(3076,18,205163983020816),(3080,18,205163983024656)]⟩,
   ⟨[63,1168,1568,2336,2576],[],[(193,19,204129164337411),(194,19,204129164337456),(196,19,204129164337936),(200,19,204129164341776),(321,19,171147841052931),(322,19,171147841052976),(324,19,171147841053456),(328,19,171147841057296),(385,20,205163983020291),(386,20,205163983020336),(388,20,205163983020816),(392,20,205163983024656),(577,21,186609724301571),(578,21,186609724301616),(580,21,186609724302096),(584,21,186609724305936),(641,22,170113022370051),(642,22,170113022370096),(644,22,170113022370576),(648,22,170113022374416),(769,22,186609724301571),(770,22,186609724301616),(772,22,186609724302096),(776,22,186609724305936),(1089,23,188671307620611),(1090,23,188671307620656),(1092,23,188671307621136),(1096,23,188671307624976),(1281,24,188671307620611),(1282,24,188671307620656),(1284,24,188671307621136),(1288,24,188671307624976),(2113,23,205159956488451),(2114,23,205159956488496),(2116,23,205159956488976),(2120,23,205159956492816),(2177,24,205159956488451),(2178,24,205159956488496),(2180,24,205159956488976),(2184,24,205159956492816),(3073,25,205163983020291),(3074,25,205163983020336),(3076,25,205163983020816),(3080,25,205163983024656)]⟩,
   ⟨[63,784,1312,2592,3088],[],[(193,26,205163983020291),(194,26,205163983020336),(196,26,205163983020816),(200,26,205163983024656),(321,27,186416199115011),(322,27,186416199115056),(324,27,186416199115536),(328,27,186416199119376),(385,27,186416450773251),(386,27,186416450773296),(388,27,186416450773776),(392,27,186416450777616),(577,27,170116798226691),(578,27,170116798226736),(580,27,170116798227216),(584,27,170116798231056),(641,27,170117049884931),(642,27,170117049884976),(644,27,170117049885456),(648,27,170117049889296),(1089,27,153559699300611),(1090,27,153559699300656),(1092,27,153559699301136),(1096,27,153559699304976),(1153,27,153559950958851),(1154,27,153559950958896),(1156,27,153559950959376),(1160,27,153559950963216),(1537,28,171147842035971),(1538,28,171147842036016),(1540,28,171147842036496),(1544,28,171147842040336),(2113,27,202973298041091),(2114,27,202973298041136),(2116,27,202973298041616),(2120,27,202973298045456),(2177,27,202973549699331),(2178,27,202973549699376),(2180,27,202973549699856),(2184,27,202973549703696),(2305,28,204004341850371),(2306,28,204004341850416),(2308,28,204004341850896),(2312,28,204004341854736)]⟩,
   ⟨[63,592,776,1312,2208,3088],[],[(200,5,188461173977616),(1096,0,135967527948816),(1160,1,135968031265296),(2120,6,201938225676816)]⟩,
   ⟨[63,208,776,1312,2592,3088],[],[(1096,0,171147590320656),(1160,0,171147841978896),(2120,0,204004090135056),(2184,0,204004341793296)]⟩,
   ⟨[63,656,1312,2144,2568,3088],[],[(200,0,201788992279056),(328,0,203935387435536),(392,6,201801826910736),(1096,2,205155425538576),(1160,8,205091504345616)]⟩,
   ⟨[63,400,1568,2144,2568,3088],[],[(200,1,201788992279056),(328,1,201805098406416),(1096,9,205090749370896),(1160,2,188598829928976),(1288,2,188606882992656)]⟩,
   ⟨[63,776,1312,1552,2144,2192],[],[(200,3,188525850145296),(1096,1,188533651550736),(1160,1,188598830051856),(3080,4,188671308608016)]⟩,
   ⟨[63,776,1184,1552,2144,2320],[],[(200,5,149234698764816),(1096,6,171018739274256),(2184,6,204133188784656),(3080,8,205163982041616)]⟩,
   ⟨[63,776,1120,1296,2192,2592],[],[(200,14,205018523578896),(1160,10,188667280048656),(2120,10,205030604096016),(3080,15,205163982041616)]⟩,
   ⟨[63,1312,1552,2128,2208,2568],[],[(200,1,205155425661456),(328,10,203935385408016),(392,6,203935889707536),(1096,13,205086723883536),(1160,7,205159955509776)]⟩,
   ⟨[63,1104,1184,2320,2592,3080],[],[(200,4,188461173977616),(328,8,204957873943056),(392,15,205031107473936),(584,15,205159452193296),(648,8,205087227261456),(776,4,205099306856976)]⟩,
   ⟨[63,328,784,1568,2208,3088],[],[(648,0,185506454581776),(1160,1,153495524426256),(2568,2,185514255004176)]⟩,
   ⟨[63,392,1168,1568,2336,2576],[],[(584,10,149235455767056),(1096,6,188606883115536),(2120,6,205091505451536),(3080,11,205163983024656)]⟩,
   ⟨[63,656,1312,2120,2592,3088],[],[(392,10,202836647621136),(776,15,204132937126416),(1160,15,205155677196816),(1544,16,205159452070416)]⟩,
   ⟨[63,656,1312,2312,2592,3088],[],[(200,1,202961468080656),(584,4,203037720527376),(1096,2,205163982963216),(1160,11,188538431951376),(1544,12,188671308546576)]⟩,
   ⟨[63,1296,1568,2120,2208,2576],[],[(392,6,205099558515216),(648,2,186605697712656),(776,4,185514255925776),(1160,7,205091503362576)]⟩,
   ⟨[63,1296,1568,2208,2312,2576],[],[(200,0,205099557532176),(584,15,186609471541776),(648,11,201934703383056),(1096,7,205163731304976),(1160,17,205091504345616)]⟩,
   ⟨[63,1168,1568,2336,2576,3080],[],[(200,2,188594551861776),(328,2,205099306856976),(392,11,205163983024656),(584,16,186605193351696),(648,12,171143813480976),(776,12,204133190812176)]⟩,
   ⟨[63,200,784,1312,2592,3088],[],[(1544,9,171147842040336),(2312,9,204004341854736)]⟩,
   ⟨[63,1312,1552,2184,2320,2592],[],[(328,8,204004090135056),(584,8,204132937187856),(776,12,167862192058896),(1096,13,205163980935696)]⟩,
   ⟨[63,1296,1568,2336,2576,3080],[],[(200,9,205163983024656),(328,12,188606632440336),(392,12,188606884098576),(584,12,205163731366416),(648,12,205163983024656),(776,18,203037973107216)]⟩]

set_option maxRecDepth 100000 in
private def a2bstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a2bT : a2bT.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
  have ha2bTLLLLL : a2bTLLLLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLLLLR : a2bTLLLLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLLLL : a2bTLLLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLLLL
    exact E19B.Tree.all_node_of ha2bTLLLLL (by decide +kernel) ha2bTLLLLR
  have ha2bTLLLRL : a2bTLLLRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLLLRR : a2bTLLLRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLLLR : a2bTLLLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLLLR
    exact E19B.Tree.all_node_of ha2bTLLLRL (by decide +kernel) ha2bTLLLRR
  have ha2bTLLL : a2bTLLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLLL
    exact E19B.Tree.all_node_of ha2bTLLLL (by decide +kernel) ha2bTLLLR
  have ha2bTLLRLL : a2bTLLRLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLLRLR : a2bTLLRLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLLRL : a2bTLLRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLLRL
    exact E19B.Tree.all_node_of ha2bTLLRLL (by decide +kernel) ha2bTLLRLR
  have ha2bTLLRRL : a2bTLLRRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLLRRR : a2bTLLRRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLLRR : a2bTLLRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLLRR
    exact E19B.Tree.all_node_of ha2bTLLRRL (by decide +kernel) ha2bTLLRRR
  have ha2bTLLR : a2bTLLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLLR
    exact E19B.Tree.all_node_of ha2bTLLRL (by decide +kernel) ha2bTLLRR
  have ha2bTLL : a2bTLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLL
    exact E19B.Tree.all_node_of ha2bTLLL (by decide +kernel) ha2bTLLR
  have ha2bTLRLLL : a2bTLRLLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLRLLR : a2bTLRLLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLRLL : a2bTLRLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLRLL
    exact E19B.Tree.all_node_of ha2bTLRLLL (by decide +kernel) ha2bTLRLLR
  have ha2bTLRLRL : a2bTLRLRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLRLRR : a2bTLRLRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLRLR : a2bTLRLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLRLR
    exact E19B.Tree.all_node_of ha2bTLRLRL (by decide +kernel) ha2bTLRLRR
  have ha2bTLRL : a2bTLRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLRL
    exact E19B.Tree.all_node_of ha2bTLRLL (by decide +kernel) ha2bTLRLR
  have ha2bTLRRLL : a2bTLRRLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLRRLR : a2bTLRRLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLRRL : a2bTLRRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLRRL
    exact E19B.Tree.all_node_of ha2bTLRRLL (by decide +kernel) ha2bTLRRLR
  have ha2bTLRRRL : a2bTLRRRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLRRRR : a2bTLRRRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTLRRR : a2bTLRRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLRRR
    exact E19B.Tree.all_node_of ha2bTLRRRL (by decide +kernel) ha2bTLRRRR
  have ha2bTLRR : a2bTLRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLRR
    exact E19B.Tree.all_node_of ha2bTLRRL (by decide +kernel) ha2bTLRRR
  have ha2bTLR : a2bTLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTLR
    exact E19B.Tree.all_node_of ha2bTLRL (by decide +kernel) ha2bTLRR
  have ha2bTL : a2bTL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTL
    exact E19B.Tree.all_node_of ha2bTLL (by decide +kernel) ha2bTLR
  have ha2bTRLLLL : a2bTRLLLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRLLLR : a2bTRLLLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRLLL : a2bTRLLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRLLL
    exact E19B.Tree.all_node_of ha2bTRLLLL (by decide +kernel) ha2bTRLLLR
  have ha2bTRLLRL : a2bTRLLRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRLLRR : a2bTRLLRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRLLR : a2bTRLLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRLLR
    exact E19B.Tree.all_node_of ha2bTRLLRL (by decide +kernel) ha2bTRLLRR
  have ha2bTRLL : a2bTRLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRLL
    exact E19B.Tree.all_node_of ha2bTRLLL (by decide +kernel) ha2bTRLLR
  have ha2bTRLRLL : a2bTRLRLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRLRLR : a2bTRLRLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRLRL : a2bTRLRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRLRL
    exact E19B.Tree.all_node_of ha2bTRLRLL (by decide +kernel) ha2bTRLRLR
  have ha2bTRLRRL : a2bTRLRRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRLRRR : a2bTRLRRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRLRR : a2bTRLRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRLRR
    exact E19B.Tree.all_node_of ha2bTRLRRL (by decide +kernel) ha2bTRLRRR
  have ha2bTRLR : a2bTRLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRLR
    exact E19B.Tree.all_node_of ha2bTRLRL (by decide +kernel) ha2bTRLRR
  have ha2bTRL : a2bTRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRL
    exact E19B.Tree.all_node_of ha2bTRLL (by decide +kernel) ha2bTRLR
  have ha2bTRRLLL : a2bTRRLLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRRLLR : a2bTRRLLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRRLL : a2bTRRLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRRLL
    exact E19B.Tree.all_node_of ha2bTRRLLL (by decide +kernel) ha2bTRRLLR
  have ha2bTRRLRL : a2bTRRLRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRRLRR : a2bTRRLRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRRLR : a2bTRRLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRRLR
    exact E19B.Tree.all_node_of ha2bTRRLRL (by decide +kernel) ha2bTRRLRR
  have ha2bTRRL : a2bTRRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRRL
    exact E19B.Tree.all_node_of ha2bTRRLL (by decide +kernel) ha2bTRRLR
  have ha2bTRRRLL : a2bTRRRLL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRRRLR : a2bTRRRLR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRRRL : a2bTRRRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRRRL
    exact E19B.Tree.all_node_of ha2bTRRRLL (by decide +kernel) ha2bTRRRLR
  have ha2bTRRRRL : a2bTRRRRL.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRRRRR : a2bTRRRRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by decide +kernel
  have ha2bTRRRR : a2bTRRRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRRRR
    exact E19B.Tree.all_node_of ha2bTRRRRL (by decide +kernel) ha2bTRRRRR
  have ha2bTRRR : a2bTRRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRRR
    exact E19B.Tree.all_node_of ha2bTRRRL (by decide +kernel) ha2bTRRRR
  have ha2bTRR : a2bTRR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTRR
    exact E19B.Tree.all_node_of ha2bTRRL (by decide +kernel) ha2bTRRR
  have ha2bTR : a2bTR.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bTR
    exact E19B.Tree.all_node_of ha2bTRL (by decide +kernel) ha2bTRR
  have ha2bT : a2bT.all (E19C.rowD 12 6 3 2 0 3 2 a2bT) = true := by
    unfold a2bT
    exact E19B.Tree.all_node_of ha2bTL (by decide +kernel) ha2bTR
  exact ha2bT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a2bpre : a2bpre.all (E19C.phQ 12 6 3 6 [20,21,20,21,20,21] a2bpre a2bT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a2bstart : E19C.startPh 12 6 a2bpre a2bstart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro L b hb hcard hle hsize hlin _hcov hs hB hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 0 3 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
        ⟨(hT x hx).1, let ⟨S, h2, hS⟩ := (hT x hx).2
          le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩)
        (le_of_eq ht))
  obtain ⟨x1, m1, x2, m2, x3, m3, n12, n13, n23⟩ := Finset.two_lt_card.mp (by omega : 2 < (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card)
  obtain ⟨bx1, s1⟩ := Finset.mem_filter.mp m1
  obtain ⟨bx2, s2⟩ := Finset.mem_filter.mp m2
  obtain ⟨bx3, s3⟩ := Finset.mem_filter.mp m3
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨l3, hl3, l4, hl4, ne_l3_l4⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x2 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  obtain ⟨hLl4, xl4, cl4⟩ := Finset.mem_filter.mp hl4
  obtain ⟨l5, hl5, l6, hl6, ne_l5_l6⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x3 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl5, xl5, cl5⟩ := Finset.mem_filter.mp hl5
  obtain ⟨hLl6, xl6, cl6⟩ := Finset.mem_filter.mp hl6
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx2
  have bl4 : b ≠ l4 := fun h => by subst h; omega
  have il4 := inter_single hlin hLl4 hb (Ne.symm bl4) xl4 bx2
  have bl5 : b ≠ l5 := fun h => by subst h; omega
  have il5 := inter_single hlin hLl5 hb (Ne.symm bl5) xl5 bx3
  have bl6 : b ≠ l6 := fun h => by subst h; omega
  have il6 := inter_single hlin hLl6 hb (Ne.symm bl6) xl6 bx3
  have e_l1_l3 := ne_of_point il1 il3 n12
  have e_l1_l4 := ne_of_point il1 il4 n12
  have e_l2_l3 := ne_of_point il2 il3 n12
  have e_l2_l4 := ne_of_point il2 il4 n12
  have e_l1_l5 := ne_of_point il1 il5 n13
  have e_l1_l6 := ne_of_point il1 il6 n13
  have e_l2_l5 := ne_of_point il2 il5 n13
  have e_l2_l6 := ne_of_point il2 il6 n13
  have e_l3_l5 := ne_of_point il3 il5 n23
  have e_l3_l6 := ne_of_point il3 il6 n23
  have e_l4_l5 := ne_of_point il4 il5 n23
  have e_l4_l6 := ne_of_point il4 il6 n23
  have wsnd : [b, l1, l2, l3, l4, l5, l6].Nodup := by
    simp [List.nodup_cons, e_l1_l3, e_l1_l4, e_l2_l3, e_l2_l4, e_l1_l5, e_l1_l6, e_l2_l5, e_l2_l6, e_l3_l5, e_l3_l6, e_l4_l5, e_l4_l6, ne_l1_l2, ne_l3_l4, ne_l5_l6, bl1, bl2, bl3, bl4, bl5, bl6, Ne.symm e_l1_l3, Ne.symm e_l1_l4, Ne.symm e_l2_l3, Ne.symm e_l2_l4, Ne.symm e_l1_l5, Ne.symm e_l1_l6, Ne.symm e_l2_l5, Ne.symm e_l2_l6, Ne.symm e_l3_l5, Ne.symm e_l3_l6, Ne.symm e_l4_l5, Ne.symm e_l4_l6, Ne.symm ne_l1_l2, Ne.symm ne_l3_l4, Ne.symm ne_l5_l6, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm bl4, Ne.symm bl5, Ne.symm bl6]
  refine E19C.solvePh (by norm_num) (by norm_num) chk_a2bpre chk_a2bstart chk_a2bT L hsize hlin
    b hb hcard (by norm_num) rest hD [l1, l2, l3, l4, l5, l6] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show E19C.wantS 6 (20 + 0) [b].toFinset l1
      refine E19C.wantS_star (Ws := [b]) (List.Nodup.sublist (List.take_sublist 1 [b, l1, l2, l3, l4, l5, l6]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl1 cl1 ?_
      simp [hcard]
    | 1, _ =>
      show E19C.wantS 6 (20 + 1) [b, l1].toFinset l2
      refine E19C.wantS_star (Ws := [b, l1]) (List.Nodup.sublist (List.take_sublist 2 [b, l1, l2, l3, l4, l5, l6]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl2 cl2 ?_
      simp [hcard, cl1, xl1]
    | 2, _ =>
      show E19C.wantS 6 (20 + 0) [b, l1, l2].toFinset l3
      refine E19C.wantS_star (Ws := [b, l1, l2]) (List.Nodup.sublist (List.take_sublist 3 [b, l1, l2, l3, l4, l5, l6]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl3 cl3 ?_
      simp [hcard, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2]
    | 3, _ =>
      show E19C.wantS 6 (20 + 1) [b, l1, l2, l3].toFinset l4
      refine E19C.wantS_star (Ws := [b, l1, l2, l3]) (List.Nodup.sublist (List.take_sublist 4 [b, l1, l2, l3, l4, l5, l6]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl4 cl4 ?_
      simp [hcard, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2, cl3, xl3]
    | 4, _ =>
      show E19C.wantS 6 (20 + 0) [b, l1, l2, l3, l4].toFinset l5
      refine E19C.wantS_star (Ws := [b, l1, l2, l3, l4]) (List.Nodup.sublist (List.take_sublist 5 [b, l1, l2, l3, l4, l5, l6]) wsnd)
        (List.mem_cons_self ..) hcard bx3 xl5 cl5 ?_
      simp [hcard, cl1, not_on il1 (Ne.symm n13) bx3, cl2, not_on il2 (Ne.symm n13) bx3, cl3, not_on il3 (Ne.symm n23) bx3, cl4, not_on il4 (Ne.symm n23) bx3]
    | 5, _ =>
      show E19C.wantS 6 (20 + 1) [b, l1, l2, l3, l4, l5].toFinset l6
      refine E19C.wantS_star (Ws := [b, l1, l2, l3, l4, l5]) (List.Nodup.sublist (List.take_sublist 6 [b, l1, l2, l3, l4, l5, l6]) wsnd)
        (List.mem_cons_self ..) hcard bx3 xl6 cl6 ?_
      simp [hcard, cl1, not_on il1 (Ne.symm n13) bx3, cl2, not_on il2 (Ne.symm n13) bx3, cl3, not_on il3 (Ne.symm n23) bx3, cl4, not_on il4 (Ne.symm n23) bx3, cl5, xl5]
