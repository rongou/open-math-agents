import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
Step H2 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, a point of `b` on at least three 3-point lines and a 3-point line missing `b`, has a proper colouring of its intersecting lines with 12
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
Here: witness lines: the 4-point line, three 3-point lines through one point of `b`, one missing `b`. Each catalog row is checked by the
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

private abbrev c2aN := E19B.Tree.node

private abbrev c2aZ := E19B.Tree.leaf

private abbrev c2aU := E19B.unpack 12 8

set_option maxRecDepth 100000 in
private def c2aTLLLLL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xaccae86ece824c4a4ca6462826a80134f0c68a24199405530eca864217ca41530eca8642176a05809221141090c8291061052038007e06a) c2aZ)
 (c2aU 0x8caeca6f0e84caf0a26ca84426286401530eca468212b409530eca462812b405530ec864a2125109530ec8642a125105530eca864211f103530eca8642112941530eca8642110909530eca86241109058112410a0c82a2061052038007e109) (c2aN c2aZ
 (c2aU 0xc8ca8cac8a62cae8662a42486401809241121090c82a2091061050438007e00b) c2aZ))
 (c2aU 0xeca8ca90caf046c2b026a8482f024664801530eca8642083121530eca846206f109530eca842606f105730cea6842082891730cea486206e889730cea482606e885570eca8642060521370eca6842076511730eca648205e509730eca642805e505570cea86420764a1370cea6842060491530cea468205e489530cea462805e485c032110c0a2094064038007e1c8) (c2aN (c2aN c2aZ
 (c2aU 0xa08ece6cca902aea8a8c6624284460152f0c6a84217d80952f0c6a82417d805350ec68a4217d409350ec68a2417d4052211110c0c82a4092061054038007e08a) c2aZ)
 (c2aU 0xc6906aa8ecc2a26ece28628a44c6401730eca8642158911730eca826415690536ed0a648215c48936ed0a864215a485c03241121090a088c062054038007e08a) (c2aN c2aZ
 (c2aU 0x8ea8ca26e82a2c82c4a4c686401c032091210c0a109408a064051048838007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTLLLLR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xcaace708ca4cec62ae484286286401350ec4a8621ab409350ec4a8261ab405530eca86421a6941530eca86241a2909530eca86421a29058112411030a0c82a2061052038007e0aa) c2aZ)
 (c2aU 0xcea2ca90c6ea2c2ae50d04646828640136cf020864b4951156cf0402a694750956cf04026a9475052d50e6a820545501350eca6842129411350ec862a40fb409350ec8624a0fb40552f0ca684214111152f0c862a413b10952f0c8624a13b105530ec8a264114541530ec8a2640e4511530ec8a4260d4509530ec8a4620d45058412030a0c82a1092062038007e1c9) (c2aN c2aZ
 (c2aU 0x8ec68caa2c8ea6ca8a624284460152f0c6a8421c940952f0c4a6281d34058112031410a0c82a2090461052038007e04b) c2aZ))
 (c2aU 0xce8a0a8c0ca62ec2c8f06e282466484a1530cea86420c50a1350eca46820c7089350cea46280c108572f0ca48620f2911750eca42680f0905370cea68420cc491370cea64820be489570eca62480bc485c03211140a088c064052038007e109) (c2aN (c2aN c2aZ
 (c2aU 0x64caa8ce62c2cae8242a8c846460172d0ea82461bc4a1750cea82641b8489c032211090c0a4092088461054038007e04b) c2aZ)
 (c2aU 0xaccaca870ea2c2a90c26e2864648401730eca864215252172f0ca4862156511730eca462816250552ed0a84261564a1530cea6824152491530cea6482162489c03211141084a209088c064038007e0ca) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLLLL : E19B.Tree :=
  c2aN c2aTLLLLL (c2aU 0xc0ae850a4e6eca850ac2ec848d026286401530ec86a4209d811530ec864a209d809530ec8642a09d805350ec8a642069411350ec8a462069409350ec8a42606940552f0c8a64209b11152f0c8a46209b10952f0c8a42609b10552f0c8a642099103530eca8264096611530eca8624096609530eca86420966052410a0c82a2094052038007e1a8) c2aTLLLLR

set_option maxRecDepth 100000 in
private def c2aTLLLRL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xc28ec6ea8ae2e82a86caa642844601350eca8624183411350eca8264183409350eca842619d405530ec86a4219f111530ec864a219f1098212030c0c82a4090462054038007e0aa) c2aZ)
 (c2aU 0xc906ae6c8ea44c6ae2cca86242a48601530ec8a2640eb809530ec8a2460eb805350ec8a2640e7409350ec8a2460e7405530ec6a482139109530ec6a42813910552f0c8a6421311032410a0c82a2091061052038007e0e9) (c2aN c2aZ
 (c2aU 0xe6c68ca42c6c84a6c4a2828a6401809241121090c82a0491061050438007e00b) c2aZ))
 (c2aU 0x642e8e62a8ea4a46cca828c6c0a84261c013010c0a409a069054007e008) (c2aN (c2aN c2aZ
 (c2aU 0xc8cead0a8a84ee6c2ce46462a82640152f0ca684219291152f0ca64821ac90952f0ca6482194905350eca84621aa621350eca48621966058214092111030c0c82a4054038007e0aa) c2aZ)
 (c2aU 0x8c2eacae826cc2aee8a66a42844601350eca6824173411350eca826417140952f0c86a4216f111530ec8642a16d1058212030c0c82a4090860454038007e08a) (c2aN c2aZ
 (c2aU 0xac4ca4ca682a68c862c426a84018214092111030c0c82a0494064050438007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTLLLRR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x60ca2ecaa8e2ec26aca688e4248640152f0c8a6421a7811530ec8a26417b809530ec8a24617b805350ec8a26416d409350ec8a24616d4052031210c0c82a2094064051038007e0aa) c2aZ)
 (c2aU 0x6eb0e88e6ac2ec4c86e6c4a4a282640134f0c46a8214f40934f0c46a2814f405530eca8624132909530eca8642132905530ec6a842122641530ec6a8420f662152f0c6a8240f860952f0c6a8420f8605841203121090c82a1051038007e109) (c2aN c2aZ
 (c2aU 0xecaae8cc6ae42ca8644628c286401350eca68421ca511350eca62841d45098094212111050c0c82a2094064038007e04b) c2aZ))
 (c2aU 0xac0ac60ce84a2ecc24f0e6282864486a1530eca68420ee891730cea64820e0889530cea82640de885530eca86420f4521350eca46820f2509350eca28640f0505530eca86420ca4a1530eca48620c4491530cea46820c2489350eca28640c0485c032091110c0a2094064038007e149) (c2aN (c2aN c2aZ
 (c2aU 0xc8ac8ea8ecc266c8a62a42486401530ec4a6821c74098112411030a0c82a0892062050438007e02b) c2aZ)
 (c2aU 0x4ccaa68d0ec2a2e50e28c286a684401530eca6842160511530eca648215c509530eca862415a505730cea684215c491730cea6482160489730cea826415a485c032091210c0a109408a064038007e0ca) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLLLR : E19B.Tree :=
  c2aN c2aTLLLRL (c2aU 0xec26a90e8ea6c2ec50682c64ea4a826401530ec86a420ab411530ec864a20ab409530ec8642a0ab405530eca68420af111530eca64820af109530eca64280af105530eca864208a911530eca846208a909530eca842608a905530ec8a64207c641530ec8a264062611530ec8a624062609530ec8a6420626058412030a0c82a2052038007e1a8) c2aTLLLRR

set_option maxRecDepth 100000 in
private def c2aTLLL : E19B.Tree :=
  c2aN c2aTLLLL (c2aU 0x42e6c20c904e6eca9084cb068eae4ca086421134eca642084eca1134eca462084ec91134eca426084ec89134eca420684ec85530eca864204cc81750eca864204ac21750eca684204ac11750eca648204ac09750eca642804ac05750eca6420846c036ed14a86420348a16ed14a68420348916ed14a64820348896ed14a6428034884f70d4a86420344a0f70d4a6842034490f70d4a6482034488f70d4a64280344859016010c0a4054038207e247) c2aTLLLR

set_option maxRecDepth 100000 in
private def c2aTLLRLL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xcaae0ac8e8468c2ec4e664282c46a152f0c24a8619910552f0c46a82193103530eca8642184621530ec8a642180605821441209090c82a1090851038007e08a) c2aZ)
 (c2aU 0x80d0a2eec64ecc422a8ec86a642a48601530eca28640e9811530eca26840e9809530eca26480e9805350eca28640e5411350eca26840e5409350eca26480e5405350eca6842131111350eca6482131109350eca64281311052030c0c82a4092062054038007e129) (c2aN c2aZ
 (c2aU 0xc6ecac66ea2ea8a68c8a242468401530ec68a421c7103841421209090c82a2091061050438007e02b) c2aZ))
 (c2aU 0x6ec28ca2ec26e8a471084ceca64a8064212cf14a68420ad0912cf14a64820ad0892cf14a64280ad0852cf14a64208ad0836d0f4a68420ac8916d0f4a64820ac8896d0f4a64280ac8856d0f4a64208ac883821501240e009404c03a007e108) (c2aN (c2aN c2aZ
 (c2aU 0x8caac4ce286c6a4ca4426682a801a21541082c089028846024a038007e00a) c2aZ)
 (c2aU 0x10a0ac80ae62ec26ceec2824866484a1530cea864216889152ed0a842615288536f0ca684216651136f0ca8462154505c032111410a0a409086204c038007e08a) (c2aN c2aZ
 (c2aU 0xccacae8ce26ca86682a424864018114212091030c0c82a2094064050438007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTLLRLR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xea0ca4ca4e6c28ceec6886242684a134f0c48a261af10534f0c68a421ad103530eca86421a0a41530eca8642178a05821441209090c8291061052038007e08a) c2aZ)
 (c2aU 0xea84acec8648ee26a8eac24668a20134f0ca86241468a152f0c8a46214c891a41521082c0490260248838007e049) (c2aN c2aZ
 (c2aU 0xeccac8e26cca2ea686a842844601350ec6a8421c3409350ec6a8241c34058112411030a0c82a2094061052038007e04b) c2aZ))
 (c2aU 0xec284ecaca828eca26c86ae6a4286401530ec6a842105411530ec6a48210540952f0c86a420fd11152f0c864a20fd109530eca84620d4a11530eca86420d4a09530eca86420e4a058212030c0c8294064050438007e0e9) (c2aN (c2aN c2aZ
 (c2aU 0xeccacae82eaa2ce248268a846460172d0ea86421c04a1570cea68241b0485c032211110c0a4092089060854038007e04b) c2aZ)
 (c2aU 0x68cec68ac8e4ae2ce64842a2a86401530ec64a82191409530ec6a48218f109530ec8a64218d1038112210c0c82a0494064050438007e06a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLLRL : E19B.Tree :=
  c2aN c2aTLLRLL (c2aU 0x6ec4cae908e6ac26acc42f082ea28a46401530eca864205d091530eca846205d089530eca842605d08572f0ca864205c89172f0ca846205c88972f0ca842605c885530eca8642060611530eca8462060609530eca842606060572f0ca864206051172f0ca846206050972f0ca8426060505c03241120a209404c038007e188) c2aTLLRLR

set_option maxRecDepth 100000 in
private def c2aTLLRRL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xe84aca8c68c66a2c4a6862c248a401530ec468a21a1409530ec4682a17940552f0ca64821a910952f0c8642a1a510552f0ca862419f1038112410a0c82a0892062051038007e0aa) c2aZ)
 (c2aU 0xa0ce6906ceca8d062ea8e8a6242844601530ec8a6420d3811530ec8a4620d3809530eca8426113805350ec8a6420d7411350ec8a4620d7409350ec8a624137111350ec8a264137109530ec8a42613f10552f0c8a42612f1032410a0c82a2094060452038007e129) (c2aN c2aZ
 (c2aU 0xecac8eac8ee4264a68642ac248601530eca86421c4521530eca68421c8511530eca68421ce5058114092211030c0c82a0494064038007e06b) c2aZ))
 (c2aU 0xc2e490acca8e2a8a6ec486e6a248640134f0c6a8240dd41152f0c6a2840db409530ec6a4820d9209530ec6a2480d7205530ec8a4620d520352f0c6a8420d311152f0c6a4820d110952f0c8a4620cf1038410a0c82a1092062050438007e109) (c2aN (c2aN c2aZ
 (c2aU 0x8aca68ecc2a28cea28264c8644a0152cf0a68421b8491530cea62841b6489c032111090c0a4092088462054038007e04b) c2aZ)
 (c2aU 0x24eccaa8ce2ac6aee4c668a2486401350ec648a2181409350ec64a28185405530ec684a2177109530ec6842a17d10552f0c8a64216d1038112210c0c82a0494064052038007e0aa) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLLRRR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xa0c6ee6cca8a2c6ea6e8a8242486401530ec68a24177805350ec68a421a940934f0c68a2417f4052211110c0c82a0894064052038007e06a) c2aZ)
 (c2aU 0x86c06caca8a6c4ea82c8642a826401530eca864214cc05921641082a0288850249038007e029) (c2aN c2aZ
 (c2aU 0xac8a8c2a8c2a28c2684c4646a01c032051410a0a409088906105204c038007e00c) c2aZ))
 (c2aU 0xace690acca8ec2ae2ad0268e284644601350eca864210d091530eca84620cd089530eca84260cd085730eca864211c911730eca84620f2909730eca84260f2905370eca864210a4a1570cea84620ca489570cea84260ca485c03241120a208c061054038007e129) (c2aN (c2aN c2aZ
 (c2aU 0xc4ac8eac2aa6c46c8682a2486401350ec28a461cb405809221141090c82a0491061052038007e02b) c2aZ)
 (c2aU 0xc6ae8c6ea24ec68e6ea44a28268401350ec8a462193409350ec8a426193405530eca862416c909530eca864216c9058112031410a0c82a2064052038007e08a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLLRR : E19B.Tree :=
  c2aN c2aTLLRRL (c2aU 0xce8ce824aecca62648ce82b04266a80134f0ca86420a48a134f0c8a4620a689134f0c8a6420a6889530ec8a6420a44c1530eca84620a6491530eca86420a6489a41521082c0490260238007e0c8) c2aTLLRRR

set_option maxRecDepth 100000 in
private def c2aTLLR : E19B.Tree :=
  c2aN c2aTLLRL (c2aU 0x28ecb0d3068ecca4f0a2e6a49046286401350ec8a642081411350ec8a462081409350ec8a426081405530ec68a4207f211530ec684a207f209530ec6842a07f205530ec8a64207d20352f0c68a4207b11152f0c684a207b10952f0c6842a07b10552f0c8a642079103530eca8264072911530eca8624072909530eca86420729058410a0c82a2064052038007e1c8) c2aTLLRR

set_option maxRecDepth 100000 in
private def c2aTLL : E19B.Tree :=
  c2aN c2aTLLL (c2aU 0xceb062924ca6ea8e2d0a862cef0864286401730cea6420839a41730ce6a420839a21730ce64a20839a11730ce64280a3ba08d53706428a035a01530eca6428013841530ec6a428013821530ec64a2801381152f0c642a8017809350eca6428029441350ec6a428029421350ec64a28029411530eca642801d241530ec6a42801d221530ec64a2801d211350ec642a801f209530ec8642a01b20352f0ca642804314152f0c6a42804312152f0c64a2804311152f0c8642a041103530eca6482020a41530ec6a482020a21530ec64a82020a11350ec864a2024a09084c8290460450838007e327) c2aTLLR

set_option maxRecDepth 100000 in
private def c2aTLRLLL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xcae906eac4e2c8b0aec446282a8461350ec264a8199105350ec486a2197103530eca4862180921350eca4862178911350ec84a62190905841411221088c82a0860450838007e0aa) c2aZ)
 (c2aU 0xca0a4c0aec86a30e28b0264e2648864c1530cea684211a891530eca86420e0889530eca86240e0885350eca684211c51152f0ca86420f250952f0ca86240f2505350cea864210a4a1530eca86420c8491350cea86420c6489350cea86240c6485c032111210c0a2094064038007e149) (c2aN c2aZ
 (c2aU 0xc2ecac62ec8a2ec6a88a64246840134f0ca84261c91058114212030c0c82a2094064050838007e02b) c2aZ))
 (c2aU 0xcb084e6ea4ca8eec48c2f0c4a82628640172cf040826ab791172cf040286ab790972d0e20648ab9904f56d06a4280b5901530ec8a642065811530ec8a462065809530eca842607f805350eca68420a1411350eca64820a1409350ec8a624093111350ec8a264093109350ec6a42809b105350ec8a426089103530eca8642096941350eca824608c911350eca842608c909530eca842608e9052410a0c82a2060452038007e228) (c2aN (c2aN c2aZ
 (c2aU 0xc8ca6cae8e42c8eaa8c44a2628640152f0c468a2199405530ec4a8621a864152f0c48a6217c62152f0c4a86217e605841211121088c82a0891050838007e08a) c2aZ)
 (c2aU 0x6e6e8c8eca290ca2e2e6c2a844a6401730eca864216091172f0ca824615690534ed0a648216048934ed0a824615a485c03221141090a088c064052038007e08a) (c2aN c2aZ
 (c2aU 0xcaeeaa8c6c2ac86682a424864018094212111030c0c82a2094064051038007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTLRLLR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xc8b06eaecc24c86e8e4a4a26286401350ec4a8621ad409350ec4a8261ad405530eca862419e909530eca864219e9058112031410a0c82a2061052038007e08a) c2aZ)
 (c2aU 0xca8e2d02aec7084ace8ce62a6428a406174ed0a864214ac0974ed0a862414ac0574ed0a8620544c038114213030c0a4098068054007e069) (c2aN c2aZ
 (c2aU 0xceca8ea70aac26a8c62842844601350ec4a8621c7409350ec4a8261d34058112411030a0c82a2090461052038007e04b) c2aZ))
 (c2aU 0xa2cece68a8e2c4e683084ac4862a6401530ec6a8420fb411530ec6a4820fb40952f0c86a420f911152f0c864a20f9109530ec8642a0f7105530eca84620ce911530eca86420ce909530eca86420e89058212030c0c82a4060454038007e109) (c2aN (c2aN c2aZ
 (c2aU 0xeccac8ae2caa2ce428286a4866401350eca86241b049172f0ca84621b8489730eca84261b4485c032091050c0a109408a064052038007e06b) c2aZ)
 (c2aU 0x6caec4ca8e42e2ea8e26c2a4886640172ed0a864216088972ed0a862416088536f0ca684216050936f0ca6824160505c032411110a0a109406204c038007e08a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLRLL : E19B.Tree :=
  c2aN c2aTLRLLL (c2aU 0xae6c0ca8c0a690b0e86eace8c702486442152d0ea6842075091530cea6842059089530cea6824059085730cea86420748a172d0ea864205888972d0ea8624058885750eca6842076611350eca684205e609350eca682405e60534f0ca864207652174f0ca864205e50974f0ca862405e505c03221140a409104c038007e188) c2aTLRLLR

set_option maxRecDepth 100000 in
private def c2aTLRLRL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xaec8caca904ae82c8a4e4262866401530ec468a2185409530ec4682a185405530ec864a21a9109530ec8642a1a9105530eca86421a71038112410a0c82a2094061052038007e0aa) c2aZ)
 (c2aU 0xc0e68a6e4eca8eca6c2ec86a2a424860152f0c46a2813d805350ec68a4212540934f0c68a24101405530eca8642136521350eca6842138509350eca68241345052211110c0c82a0894064038007e0c9) (c2aN c2aZ
 (c2aU 0xccecea8c82864ec4a664a2824a60134f0ca68421c251134f0ca84621c45058114092031210c0c82a2094064038007e04b) c2aZ))
 (c2aU 0x4ca0a6e0ca8e2c84e2c2c6e2684864a152d0ea64820c310934f0ca82460c110574ed0a86420c28a172cf0a48260c0885370eca48620c2611570cea24860c0605c032210c0a4091054048838007e0c9) (c2aN (c2aN c2aZ
 (c2aU 0x4aca6ce842c2caa82e286c684a40172d0ea68241b2491750cea62841b0489c032211090c0a1094088464052038007e04b) c2aZ)
 (c2aU 0xc48eacac8a6ce2a884c662a2844601530ec64a8218140952f0c684a217f10952f0c6a42817d10552f0c8a64217b1038112210c0c82a4092060454038007e08a) (c2aN c2aZ
 (c2aU 0xc6ecac8aae2c8a6a826424864018114212091030c0c82a2094064051038007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTLRLRR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xc8cac8e6aea24a8c684c462a28640152f0c68a4219740952f0c64a281ab405530ec6a84219e641530ec6a84216c62152f0c6a82416e60952f0c6a84218c605841203121090c82a1090451038007e0ca) c2aZ)
 (c2aU 0xcae9060ae8c84f08a2ce4ca46282a461350ec286a4151105530ec648a214f103530ec4a862106941350ec48a62126921350ec4a862108905530eca864212a611530ec86a42102605811421241088c82a0850838007e0e9) (c2aN c2aZ
 (c2aU 0xacc6cae2a26ea2c28464a868401c032411090a0a049408906105204c038007e00c) c2aZ))
 (c2aU 0xca82f0caa8ce62ae2c8a6e864284460152f0c8a6240dd41152f0c8a2640dd409530ec8a426119405530ec68a24111211530ec682a4111209530ec6842a113205530ec8a64210f20352f0c68a2411711152f0c682a411710952f0c8a6421151038410a0c82a2090464052038007e149) (c2aN (c2aN c2aZ
 (c2aU 0xce2acca2c6a28e68ca86a4246840134f0ca46821c51098214112030c0c82a0894064050438007e02b) c2aZ)
 (c2aU 0xcad0a60ca82ce2ed0e82626848446a1530eca864216689152f0ca8462164889530eca846215e885350eca864216a4a1350eca864215c491350eca8462152485c032211110c0a4092060854038007e0ca) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLRLR : E19B.Tree :=
  c2aN c2aTLRLRL (c2aU 0xe0c2a08e4cea90c2a83086eca6e6482a641350ec468a20b3209350ec4682a0b3205350ec68a420ab20352f0c486a20b310952f0c4862a0b310552f0c6a8420ab103530eca8642080a21530eca684206ca09530eca682406ca0534f0ca684208051134f0ca864206c50934f0ca862406c5058114210c0c8294064038007e188) c2aTLRLRR

set_option maxRecDepth 100000 in
private def c2aTLRL : E19B.Tree :=
  c2aN c2aTLRLL (c2aU 0xce2b086ecaca8a82f02c4b04e84628460134f0c6a82406d41134f0c6a28406d409530ec6a84206b211530ec6a48206b209530ec6a428069205530ec8a64206720352f0c6a84206511152f0c6a48206510952f0c8a642063103530eca8642056a11530eca8462056a0952f0ca842605aa058410a0c8292062050438007e188) c2aTLRLR

set_option maxRecDepth 100000 in
private def c2aTLRRLL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x10ec6eaae8cc2ac28e2a70246884640152ed0a864219a89152ed0a864216a88952ed0a862416a885370eca864219a511370eca846216a509370eca842616a505c032111410a0a409206204c038007e0ca) c2aZ)
 (c2aU 0xc28ecaae86cce248a2e6c4846a286401350eca6842121411350ec862a4105409350ec8624a105405530eca6284133109530eca6248133105530ec8a26410e641530ec8a2640e8611530ec8a4260ce609530ec8a4620ce6058412030a0c82a2091052038007e129) (c2aN c2aZ
 (c2aU 0x2e8ceca642a8ce8e6446ca2a6840134f0ca48261cf1058214112030c0c82a0894064050838007e02b) c2aZ))
 (c2aU 0x6e4c8a4ced0826a46e4ec8eca62a8064212cf14a68420b50912cf14a64820b50892cf14a64280b50856d0f4a68420b48916d0f4a64820b48896d0f4a64280b4885821501240e009404c038207e0c8) (c2aN (c2aN c2aZ
 (c2aU 0x8cae90ca64e2cec86c8a426044a6821809411281140c20b008c064058207e00a) c2aZ)
 (c2aU 0xaeeac8a6ecc2ac26e28ac2486648401730cea864215c89172ed0a8462168889730cea826415288534f0ca648216450934f0ca8426162505c032091110c0a209406404a038007e0aa) (c2aN c2aZ
 (c2aU 0xec8ca2ca6acac86a682426448018114092211050c0c82a4092061054038007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTLRRLR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x8c86aecae4aeca3084ec462a2c8461350ec648a21af105350ec468a21ab103530ec4a862184941350ec48a621a0921350ec4a862186905811421241088c82a0861050838007e0aa) c2aZ)
 (c2aU 0x2ecca8e8ecaec2506a8eca4646a82640134f0c84a6214f10934f0c84a2614f105350ec8a642120941350eca8624104909350eca8642104905530eca8642128621530ec8a6240fa609530ec8a6420fa605821441203090c82a1051038007e109) (c2aN c2aZ
 (c2aU 0xecacea8a6ca2e4e64c4628a286401530eca86421d2511530eca84621c2509530eca86421c65058114212091030c0c82a2094064038007e06b) c2aZ))
 (c2aU 0xae904ecaac88ace6e2c8a6e624286401530ec64a82109409530ec6a482101109530ec8a6420f9103530eca86420d8a09530eca86420e6a058112210c0c8294064050438007e0a9) (c2aN (c2aN c2aZ
 (c2aU 0xaca6ac8eeacc2a268e286448c640136d0ea86421c049174ed0a84621c048936d0ea84261bc485c032211110c0a089408a064052038007e06b) c2aZ)
 (c2aU 0xa8e6ca68c64e8e2c4a6842c286a401350ec648a219140952f0c684a218f109530ec8a6421891038112210c0c82a4090460454038007e06a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLRRL : E19B.Tree :=
  c2aN c2aTLRRLL (c2aU 0x2caec90a8ea6d02e8aec50d0464682640156cf020a648a551156cf0206a48a550956cf02064a8a5505512ce8a4206ad501350eca68420ab411350eca64820ab409350eca64280ab40552f0ca68420a911152f0ca64820a910952f0ca64280a9105530eca864209ea11530eca846209ea09530eca842609ea05530ec8a642078541530ec8a264066511530ec8a624066509530ec8a6420665058412030a0c8292062038007e228) c2aTLRRLR

set_option maxRecDepth 100000 in
private def c2aTLRRRL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xa6caad068ee2626cee28a2c84846401730eca684219a51172f0ca864216650972f0ca8624166505530cea864219a4a152ed0a684216648952ed0a6824166485c03221141090a109208c064038007e0ca) c2aZ)
 (c2aU 0xc0ea4a4e8eca630cec4aa46c62828640152f0c468a214380952f0c4682a14380534f0c68a420ff40934f0c68a240ff405350eca684213e51134f0ca864213650934f0ca86241365052111210c0c82a2094064038007e0e9) (c2aN c2aZ
 (c2aU 0x4eca0ca8e2c2ce2850286c48664a1730cea68421d0491530eca86421c0489530eca86241c0485c032211110c0a109408a064052038007e06b) c2aZ))
 (c2aU 0xa8c2f0c6c8a2ec4e62c8ea44628a6401530ec6a4820ed409530ec6a4280ed405530ec6a2840eb209530ec6a2480eb205530ec8a2640e920352f0c6a2840e710952f0c6a2480e710552f0c8a2640e51038410a0c82a2091061052038007e109) (c2aN (c2aN c2aZ
 (c2aU 0xc6ecce8ac2a26cea2828a44866401370eca68421b8491750eca82461b6485c032051210c0a109408a064050838007e04b) c2aZ)
 (c2aU 0xe0a2cc6cb02c82af0aec88642a44861530ec68a24181205350eca864217320334f0c6a84218110952f0ca68241731038114210c0c82a4090460854038007e08a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLRRRR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x8ecaae86c6c4e8c2ae4842a628640152f0c46a8219540952f0c46a281ad405530eca68421a2621530eca6842174609530eca6842188605821241103090c82a1090451038007e0aa) c2aZ)
 (c2aU 0xe6802ea4aca8c4ca26c4242a688601530eca8264148c11530eca8624148c09530eca8642148c05921641082a028c05024a038007e069) (c2aN c2aZ
 (c2aU 0xc6c8ca2e62ca82c248aa4686401c032211090c0a109408a064051048838007e00c) c2aZ))
 (c2aU 0x2caea50ea8cce24ea6cca68684286401530ec468a2127409530ec4682a12740552f0ca648212510952f0ca642812510552f0ca8642123103530eca8642116a09530eca8624116a058112410a0c8292062051038007e0e9) (c2aN (c2aN c2aZ
 (c2aU 0xceacae8c2aa6cc846682a248640134f0c8a4621c54098112031410a0c82a4092062050438007e02b) c2aZ)
 (c2aU 0x2cce8ac4e2c286f0ace646a8268a41350ec86a42195109350ec46a28193105350ec86a24170921350ec68a24172909350ec68a2418a905841421203090c82a1060451038007e0aa) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTLRRR : E19B.Tree :=
  c2aN c2aTLRRRL (c2aU 0x10e602c8ae4caae62ca48ec8442a68601530eca82640a4c11530eca86240a4c09530eca86420a4c0552f0ca86420ba8c1530eca82640b8891530eca86240b8889530eca86420b8885a215410829026024a038007e0e8) c2aTLRRRR

set_option maxRecDepth 100000 in
private def c2aTLRR : E19B.Tree :=
  c2aN c2aTLRRL (c2aU 0x810ca2e4ecb106e2ecaa28c906c64268401530eca8642067821530eca6842067811530eca6482067809530eca6428079805350ec8a42608b421350ec84a2608b411350ec842a608b40934f0ca842608912134f0ca482608911134f0ca4286089109530eca8642084a21530eca6842084a11530eca6482084a09350eca6428086a052030c0c8294064050438007e1c8) c2aTLRRR

set_option maxRecDepth 100000 in
private def c2aTLR : E19B.Tree :=
  c2aN c2aTLRL (c2aU 0x630eca924ececa90b028eca70470e482640174cf00a64283b92174cf006a4283b91174cf0064a283b90974cf00642a83b9050d72ea6420847901530ec8a64202f821530ec86a4202f811530ec864a202f809530ec8642a02f805350ec8a64202b421350ec86a4202b411350ec864a202b409350ec8642a02b405530eca8642045121530eca6842045111530eca6482045109530eca6428045105350eca286401a921350eca826401a911350eca862401a909350eca864201a905530eca2864040621530eca8264040611530eca8624040609530eca86420406052030c0c82a4054038007e327) c2aTLRR

set_option maxRecDepth 100000 in
private def c2aTL : E19B.Tree :=
  c2aN c2aTLL (c2aU 0xca473108eca4690ecaca42eb02e462ed028640134d0ea864200912134d0ea684200911134d0ea648200910934d0ea642800910552cf0a86420090a152cf0a684200909152cf0a648200908952cf0a6428009085750cea8642008a21750cea6842008a11750cea6482008a09750cea6428008a0572ed0a86420088a172ed0a684200889172ed0a648200888972ed0a6428008885570eca8642008621570eca6842008611570eca6482008609570eca642800860536f0ca864200852136f0ca684200851136f0ca648200850936f0ca6428008505c032409404c038007e306) c2aTLR

set_option maxRecDepth 100000 in
private def c2aTRLLLL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xca4ecaa8cae2c6aec68e6824286401530eca864217ea21530eca864218ea05809241121090c8291061050438007e04a) c2aZ)
 (c2aU 0xc2eaca0ca82e4d0862e6e4c6482846a1350ec468a212b209350ec4682a12b205350ec68a4212920334f0c68a4212710934f0c68a2412710534f0c68a4212110352f0ca684211851134f0ca86420dc50934f0ca86240dc5058114210c0c82a2094064038007e129) (c2aN c2aZ
 (c2aU 0xacec6ac68cc2e6ea6886242a44801530ec42a861cd105350ec46a821c5103841421209090c82a1090860451038007e04b) c2aZ))
 (c2aU 0x8eca3064ecaeca30ea28d1084e4628640174cf00a6428b992174cf006a428b991174cf0064a28b990972cf006428abb904f56d0a42086ad901530eca8642063821530eca6842063811530eca6482063809530eca642807d805350ec8a42609f421350ec84a2609f411350ec842a609f409350eca8426091121350eca4826091111350eca4286091109350eca6428099105350eca2648084921350eca6248084911350eca6428084909530eca64280869052030c0c82a4060454038007e288) (c2aN (c2aN c2aZ
 (c2aU 0xa8caa8e6cc46ee82a8e442c628640152f0c68a4219340952f0c68a24193405530ec6a8421a664152f0c6a82417a60952f0c6a84217a605841221103090c82a1092051038007e0aa) c2aZ)
 (c2aU 0xa40c8a0ae642e2ec826ec2c686484a1530eca482615e911530eca4628156905370cea864215a4a136ed0a286415e491c032111210c0a4088860454038007e08a) (c2aN c2aZ
 (c2aU 0xc4e6ca6ec2c4e2a2a864a886401c032211110c0a109408a064052048838007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTRLLLR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x2ecaec4ae2d06c8af0648864a26840134f0c68a421ab10934f0c68a241ab105530ec86a4219ca41530ec86a42170a09530ec86a24170a05821441203090c8291061052038007e0aa) c2aZ)
 (c2aU 0xe0c6acaca690e6ce8250704c4282864a136cf042086b4d50936d0e24068b475052d50e46a2814b501350ec864a2103409350eca842612b40552f0c684a213d10952f0c8a42614310552f0c8a642133103530ec86a420d6541530eca6824116521530ec86a240d8509530ec86a420e6505821241090c82a0491061038007e189) (c2aN c2aZ
 (c2aU 0xe4ccaacae6c82a8c46862a2468401350ec68a241d5105530ec86a421d3103821441209090c82a4091061052038007e04b) c2aZ))
 (c2aU 0xac6ce840d084cecae908ea6284a66421350cea86420e3091350eca84620bf089350eca84260bf085750cea68420c8891750eca84620c2889750eca84260c2885570eca84620f4509570eca84260f4505c03241120a209406104c038007e109) (c2aN (c2aN c2aZ
 (c2aU 0xc46caec82e482ee26c2a688a46401730cea48621be489350cea68241b6485c032091110c0a2094089064052038007e04b) c2aZ)
 (c2aU 0x8ecaad08e6a2ce2c8628e264a86440152f0ca6842168511530eca846216450952f0ca842615e505730cea846216a4a172ed0a684215849172ed0a8426154485c032111210c0a2094088864038007e0ca) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRLLL : E19B.Tree :=
  c2aN c2aTRLLLL (c2aU 0xa08d06e32e6cca82caee26a6a8e4248640152f0c2a648073821530ec62a48057811530ec624a8057809350eca264807344134f0c26a4805741134f0c264a8057409350ec2a648097221530ec62a4808d211530ec624a808d209530ec8264a08520352f0ca264809714134f0c26a4808d11134f0c264a808d10934f0c2864a085103084c82a4090460452038007e1c8) c2aTRLLLR

set_option maxRecDepth 100000 in
private def c2aTRLLRL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xac8ecaeac6ea8e2cac866242844601350ec46a821a1409350ec4682a187405530eca64281a5105530eca86241a31038112410a0c82a2090861052038007e08a) c2aZ)
 (c2aU 0xc0a6e6ea4eca8a2cec6ac69082424860152f0c6a28413b80952f0c6a24813b805350ec8a64212341134f0c8a2640f940934f0c8a2460f9405530eca8642130511530eca864212c509530eca862412c5052031210c0c82a1094064038007e109) (c2aN c2aZ
 (c2aU 0x8ecc8ca6e4e2ca846c462a2a68401530ec84a621cf103841421209090c82a0491061050438007e02b) c2aZ))
 (c2aU 0x8a284cac6ca242c68468a64c2a801a41521088c9090860838007e008) (c2aN (c2aN c2aZ
 (c2aU 0xc8ec4c90eca6ee2a864aca624826401530eca48261aea11530eca4286198a0934f0ca84621ae52134f0ca24681985058214112051090c0c8294064038007e08a) c2aZ)
 (c2aU 0xae84caa8ca6e8e2ce48662c2844601350ec64a8217940952f0c6a428177105530ec8a6241751038112210c0c82a4090860454038007e06a) (c2aN c2aZ
 (c2aU 0x4ea6cae462ce62a2a8cc4886401c032211110c0a109408a064052049038007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTRLLRR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x80e6cec4cea42e86c6ca8a2426a840152f0c8a26418980952f0c8a24618980534f0c8a26418d40934f0c8a24618d4052031210c0c82a1094064051038007e08a) c2aZ)
 (c2aU 0xacace8eca86a850ec286e4c426826401350ec642a8151405530eca8642142911530ec86a4213c905530ec4a86212464152f0c48a620fe62152f0c4a862100605841211121088c82a0850838007e0c9) (c2aN c2aZ
 (c2aU 0xcaa46ea242c6c2a2648c868a401c032051090c0a409208906105404a038007e00c) c2aZ))
 (c2aU 0x50a0a6c0ca882ec2e506c2e2684864a134d0ea864210b11134d0ea846210b10934d0ea842610b10572ed0a864210a89172ed0a846210a88972ed0a842610a885570eca864210a611570eca846210a609570eca842610a605c032210c0a409205404a038007e129) (c2aN (c2aN c2aZ
 (c2aU 0x2ed0ecae62ca8eac8686a4246840134f0ca48621c310934f0ca68241c71058114212030c0c82a0894064051038007e04b) c2aZ)
 (c2aU 0xacaf0686ecc2ac27026ec2684844a01530eca82461548a152f0ca286415a89152f0ca4268162885350eca824615a4a134f0ca2864154491350eca2486162489c032111210c0a4090860454038007e0ca) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRLLR : E19B.Tree :=
  c2aN c2aTRLLRL (c2aU 0x6caecae8eac8684cb0ea28c46e42826401530ec6a4820b3409530ec6a4280b3405530eca64820b1109530eca64280b1105530eca86420a9103530eca864209c921530ec8a624094909530ec8a642094905530ec6a84207e641530ec68a24064609530ec68a42064605841221090c82a1051038007e168) c2aTRLLRR

set_option maxRecDepth 100000 in
private def c2aTRLL : E19B.Tree :=
  c2aN c2aTRLLL (c2aU 0xf0c02c6ea4c8aea2c8ea650ec8642a860174ed086a20450c9174ed0862a0450c8974ed08620a450c85350f668420a4ec81530eca8264036c11530eca8624036c09530eca8642036c0534f0ca864203a8a134f0c8a26403889134f0c8a62403888934f0c8a642038885530ec8a64203a4c1530eca8264038491530eca8624038489530eca8642038485a4152108290260238007e1e7) c2aTRLLR

set_option maxRecDepth 100000 in
private def c2aTRLRLL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xae8aec8cae46c2c8e684a462c26840134f0c86a42195103530eca8642186a21530eca8642190a05841421209090c8291061050438007e06a) c2aZ)
 (c2aU 0xe10c872a4ca8eec8eca2a90626424860152f0c682a413380952f0c6824a133805350ec8a64211f411350ec8a2640fd409350ec8a2460fd40534f0ca864212e52134f0ca864213051134f0ca846212c50934f0ca842612c5052211030c0c82a1094064038007e129) (c2aN c2aZ
 (c2aU 0x6c6c8ae68cc244ca642a82a84601350ec6a4821cf4098112411030a0c82a2090460452038007e02b) c2aZ))
 (c2aU 0xe06ac8ca508eca66ed0ec2aa7042482640152f0c468a20b180952f0c4682a0b1805350ec486a20b1409350ec4862a0b1405530eca864209aa21530eca6842092a09530eca6824092a0534f0ca684209a51134f0ca864209250934f0ca86240925052111210c0c8294064038007e148) (c2aN (c2aN c2aZ
 (c2aU 0xa8e2cc4c6a4c86242c42668aa801921641082c04a028c05024a038007e00a) c2aZ)
 (c2aU 0xc4cea6ea8c42cc28a26ae2a6884640172ed0a684215888972ed0a682415888534f0ca864215c50934f0ca862415c505c032111210c0a2094064049038007e08a) (c2aN c2aZ
 (c2aU 0xeacca8ec62cc8a6682a424864018214092111030c0c82a0494064052038007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTRLRLR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xc2eace8cae423086eac6446a8268401350ec68a421ad109350ec68a241ad105350ec68a4219c941350ec68a42182909350ec68a24182905821441203090c82a1062051038007e0aa) c2aZ)
 (c2aU 0xcacea890ce6a4ceea82c46e426826401530ec86a4214f409530ec86a2414f405530eca8642140921530ec8a62413a909530ec8a64213a905530ec6a84211e641530ec6a8240fc609530ec6a8420fc605841221103090c82a1051038007e109) (c2aN c2aZ
 (c2aU 0xe8caac862c8ca8ea66a242844601530ec28a641cb405809221141090c82a1092060851038007e02b) c2aZ))
 (c2aU 0xace68aecca706aee24cc650428264801350ec64a82107409350ec64a28107405530ec684a20ff109530ec6842a0ff10552f0c8a6420f7103530eca86240d6a09530eca86420d6a058112210c0c8294064052038007e0e9) (c2aN (c2aN c2aZ
 (c2aU 0xc4cace8662c2c4e28a2a868644a01350eca68421c049174ed0a68421b4485c032111210c0a4091088862054038007e04b) c2aZ)
 (c2aU 0x82cecae8624eca2e864c46a286a401350eca682418b411350eca628418b40952f0c86a4218d11152f0c864a218d1098212030c0c82a4090460454038007e08a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRLRL : E19B.Tree :=
  c2aN c2aTRLRLL (c2aU 0x2ca8f0caca6e8650aee82a8e4c46286401370ce20a648a7611370ce206a48a7609370ce20648aa56056ed306a4280a360152f0c8a62406d41152f0c8a26406d40952f0c6a428081405530ec86a42095211530ec864a2095209530eca642809d205530eca842608b20352f0c86a420a111152f0c864a20a110952f0ca842609f103530eca864207264152f0ca824605661152f0ca8426056609530eca842605a6058410a0c82a2090452038007e248) c2aTRLRLR

set_option maxRecDepth 100000 in
private def c2aTRLRRL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xe0c2aeaaf02c8268eec868642644ca1350ec6a8421a1209350ec6a8241a1205350eca864219d20352f0c68a421a110952f0c68a241a110552f0ca684219d1038214110c0c82a4091062054038007e0ca) c2aZ)
 (c2aU 0xc0e424ea8eca6a2c2ce4c7046a828640152f0c68a4214181152f0c684a214180952f0c6842a141805350ec8a6420f7411350ec8a4620f7409350ec8a4260f7405530eca864212e511530eca846212e509530eca842612e5052031210c0c82a2094064038007e129) (c2aN c2aZ
 (c2aU 0xc6eeca84cac2a8a4c6a4268284601350eca68241cc51152f0ca82641ca5098094052111210c0c82a2094064038007e04b) c2aZ))
 (c2aU 0xaccea88b06ce2eac8a30c26e24686440152f0ca48620e091152d0ea42680de905350eca84620ca621530cea46820c6609530eca46820c060534ed0a48620cc49152cf0a46820be48934ed0a26840bc485c032111090c0a408a054038007e109) (c2aN (c2aN c2aZ
 (c2aU 0xc4c6ce8ac2a4cee286268a8a44601350eca64821ba48934ed0a68421b8485c032091110c0a4092089062054038007e04b) c2aZ)
 (c2aU 0xae84ca8ac8ca6e2ca48662c2486401530ec64a82187409530ec6a48217f109530ec8a64216f1038112210c0c82a0894064050438007e06a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRLRRR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x80ecace4ea682c4ae6ca86242a6480152f0c6a82418f805350ec68a2418f4052111210c0c82a4090860854038007e04a) c2aZ)
 (c2aU 0xc6808acea4a62cc48ac8442a628601530eca8462146c11530eca8642146c09a215410829028846024a038007e049) (c2aN c2aZ
 (c2aU 0x6ccae8c2a26cc28284a4866a401c032411090a0a049108c062054049038007e00c) c2aZ))
 (c2aU 0x2ecaa4eca92c24eca6ea870684286401530ec68a42121411530ec684a2121409530ec6842a12140552f0c86a4211f11152f0c864a211f10952f0c8642a11f105530eca8264114a11530eca8624114a09530eca8642114a058212030c0c8294064052038007e129) (c2aN (c2aN c2aZ
 (c2aU 0xaeccacaac628ce8ae68624246840152f0c46a281cb105530ec48a621c9103821441209090c82a0491061052038007e04b) c2aZ)
 (c2aU 0x8cc4eaa8ca48ec268ca662a428640134f0c4a862195409530eca864216ea09530eca864218ca058112411030a0c8292062050438007e06a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRLRR : E19B.Tree :=
  c2aN c2aTRLRRL (c2aU 0x1086048ace6eae64aac28ec8624a68201530eca82640a6c11530eca86240a6c0934f0ca86420b88a152f0c8a4260b689152f0c8a2460b6889a4152108290260248438007e0a8) c2aTRLRRR

set_option maxRecDepth 100000 in
private def c2aTRLR : E19B.Tree :=
  c2aN c2aTRLRL (c2aU 0xa4c0ca80ce68a82ec2c6f04e28268464a152f0ca864207509152f0ca846207508952f0ca8426075085730eca8642082a11730eca8462082a09730eca8426082a0552f0ca864207651152f0ca846207650952f0ca842607650552d0e8a6420704a172f0ca864205449172f0ca846205448972f0ca8426054485c032211409208c064038007e1a8) c2aTRLRR

set_option maxRecDepth 100000 in
private def c2aTRL : E19B.Tree :=
  c2aN c2aTRLL (c2aU 0xa70ec0b068048ecaa90f08ec6eca702484621530eca684203d111530eca648203d109530eca642803d105530eca684203ea11530eca648203ea09530eca642803ea05530cea86420188a1530cea8642014891530cea8462014889530cea842601488536f0ca864201852136f0ca684201451136f0ca648201450936f0ca6428014505370cea86420264a136ed0a684202249136ed0a648202248936ed0a6428022485c032210c094064038007e247) c2aTRLR

set_option maxRecDepth 100000 in
private def c2aTRRLLL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x82ece8acae462a2ce8a4646ac26840134f0c46a82197109530ec68a24182a21530ec86a42172a09530ec86a2418aa05841421203090c8291061050438007e08a) c2aZ)
 (c2aU 0x80f0a2ccaec6eec2a28ce86a642468401530eca48620d5811530eca46820d5809530eca2648115805350eca864210f421350eca28640cf411350eca26840cf409530eca842612f121530eca682412d111530eca628412d1092030c0c82a2094064050438007e129) (c2aN c2aZ
 (c2aU 0xce6c6caecaae286ca8a8242844601530ec46a821cb105350ec48a621c3103821441209090c82a1090862051038007e04b) c2aZ))
 (c2aU 0x6aec8c53090ecab02eca6ef26442826401530ec68a420af811530ec684a20af809530ec6842a0af80534f0c68a420a941134f0c684a20a940934f0c6842a0a940552f0ca864208891152f0ca846208890952f0ca8426088905350eca8642098621350eca8642090611350eca8462090609350eca84260906052031210c0c82a4054038007e1a8) (c2aN (c2aN c2aZ
 (c2aU 0xc2e2b0caace6268e4ea8c864a406821809411281140c20b008c064058807e00a) c2aZ)
 (c2aU 0xca0a8e0690ec8ae8cca6e246864a421730cea6842164891730cea8642162885350eca6842166511350eca6482158509350eca8264154505c032111210c0a089406404a038007e0aa) (c2aN c2aZ
 (c2aU 0xccaea8cec26ea68682a424864018114092211030c0c82a0494064052038007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTRRLLR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xaca6eca8ec4ace264ac84286286401350ec26a841af405530eca86421a8921530ec8a6421a4905809221141090c82a1060851038007e06a) c2aZ)
 (c2aU 0x8eaae2cc46e82c6a4c42e42668a80152f0ca86421488c1530eca8264146891530eca8624146889a21541082c049026024a038007e069) (c2aN c2aZ
 (c2aU 0xeacaec8ea6a2c86ac62842844601530ec24a681d5405809241121090c82a1090460851038007e02b) c2aZ))
 (c2aU 0x8caea6ecac8a4cc26f0e8a4426286401530ec48a6210340952f0c684a210110952f0c6a4280ff105530ec8a6420fd103530eca86420d2921530eca86420d0909530eca86420ea9058112210c0c82a4060454038007e0e9) (c2aN (c2aN c2aZ
 (c2aU 0xe6caeca82ce62c824a28ac486640156cf0a86421c04a1730cea84621ba489370cea68241b2485c032091210c0a2094089064051038007e06b) c2aZ)
 (c2aU 0xc26e6ce8a2c46a2ec48648a2a86401530eca862418b411530eca826418b40952f0c86a4218911152f0c864a21891098212030c0c82a0494064050438007e08a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRRLL : E19B.Tree :=
  c2aN c2aTRRLLL (c2aU 0x10628ecb2704ca8a2ec4ec8d086428a4601530ec6a42805b821530ec64a2805b811530ec642a805b80934f0c6a42805b42134f0c64a2805b41134f0c642a805b409530ec6a42808f221530ec64a2808f211530ec642a808f209530ec8642a08720334f0c6a42808f12134f0c64a2808f11134f0c642a808f10934f0c8642a087103084c82a0494064050438007e1c8) c2aTRRLLR

set_option maxRecDepth 100000 in
private def c2aTRRLRL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xe0a2cca6c830e26aeae86684248a4c1530eca6824171411530eca6284171409530eca642819d40552f0c86a421a311152f0c864a21a310952f0c8642a1a71058212030c0c82a0494064052038007e0ca) c2aZ)
 (c2aU 0xace8cacea6864ae8e2cac84426286401350ec486a2109409350ec4a628127405530eca846213d109530eca864213b103530eca6824110621530ec86a240d0609530ec86a420ea605821241090c82a1090451038007e0e9) (c2aN c2aZ
 (c2aU 0xecaaec82c864cea84664a2c24860134f0ca68421c651134f0ca84621ce5058114212031090c0c82a0494064038007e04b) c2aZ))
 (c2aU 0xca40a6e0ac82ec8e42cc26e2684864a152f0ca86420c911134d0ea84620c710934d0ea84260c710574cf0a84620c488974cf0a84260c4885370cea86420ca609370cea86240ca605c032210c0a4092054049038007e0e9) (c2aN (c2aN c2aZ
 (c2aU 0xc46ccae8c2a24c862e268a8a44601370eca64821b4489750eca82461b2485c032051210c0a409088a061054038007e04b) c2aZ)
 (c2aU 0xc4e2ace8ac2aa62e4c6868a2486401530eca8642173411530eca628418340952f0c86a24175111530ec864a217b1098212030c0c82a0894064050438007e08a) (c2aN c2aZ
 (c2aU 0xeecca2ac8eaac68a862428446018114212051090c0c82a4092061054038007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTRRLRR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xc0a6ea6eca8e6cc2a6ec82842844601530ec68a241a580534f0c6a8421a54092111210c0c82a4090860454038007e04a) c2aZ)
 (c2aU 0x10c60ae8c86e8c646ecae8a2c420826a4134cf0a648214ac0934cf0a642814ac05821411281140b028c064058007e049) (c2aN c2aZ
 (c2aU 0x4ca8c6c2a28642c26a84c684a01c032091410a0a049108c064052049038007e00c) c2aZ))
 (c2aU 0xca0ca80c8a6e2e6ce2c9082e2864464a152f0ca864211a91172f0ca84620e090972f0ca84260e0905350eca864210c611530eca86420cc609530eca86240cc60552ed0a864210a4a134cf0a86420c448934cf0a86240c4485c03241121090a208c054038007e129) (c2aN (c2aN c2aZ
 (c2aU 0xc8caa8ee6c8c26a8c62a42844601350ec6a4281c94058112411030a0c82a2090460852038007e02b) c2aZ)
 (c2aU 0xe88ec4ec6a2c482cca2702a646a8401530eca864216089152f0ca846215888952f0ca8642156885350eca864215849134f0ca8462160489350eca8462156485c032091110c0a2094064052038007e0ca) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRRLR : E19B.Tree :=
  c2aN c2aTRRLRL (c2aU 0x26eac10a88ac2e684eec870ae6c408624a14d12ea86420b51114d12ea84620b51094d12ea84260b51054d12ea84206ad1036cf30a68420a29116cf30a64820a29096cf30a64280a29058216010c0c40a8258034007e0e8) c2aTRRLRR

set_option maxRecDepth 100000 in
private def c2aTRRL : E19B.Tree :=
  c2aN c2aTRRLL (c2aU 0xac40a8c0c8ea6c28ee62d024e8268464a152d0ea684205d09152ed0a486205908952ed0a4826059085730eca864206ea09730eca862406ea0534f0ca864206052156f0ca846205e50956f0ca842605e505350cea86420544a156cf0a6842054491350cea8462052489350cea8426052485c032211409108c064038007e188) c2aTRRLR

set_option maxRecDepth 100000 in
private def c2aTRRRLL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x64c8aeae8cc2a248ee26828ca46640172ed0a864219a8a172ed0a684216488972ed0a682416488536f0ca684219a51136f0ca864216450936f0ca8624164505c03241121090a109406204c038007e0ca) c2aZ)
 (c2aU 0xa0ce8708ceca6ea6e82a6ca8242468401530ec8a4620d9809530eca8426117805350eca8624111411350ec8a2640d140934f0c6a824137111350ec6a28413510934f0c8a42612d1032410a0c82a1092062050438007e0e9) (c2aN c2aZ
 (c2aU 0xeac6a8ca4c8c246ac426828a6401530ec6a8421cf4098112411030a0c82a0492062050438007e02b) c2aZ))
 (c2aU 0x10e62424a90c826e8d04a68e4aecca8064219016010c0c80a4054038207e008) (c2aN (c2aN c2aZ
 (c2aU 0xe8ce8ac6c48ca628ca4266a28401921641082c04a0288850249038007e00a) c2aZ)
 (c2aU 0xac086e0ca826ee2a8e82a2846a446c1730eca8642166911730eca6482168909730eca826415e90536ed0a846216a4a136ed0a8624162485c03241121090a208c060854038007e0aa) (c2aN c2aZ
 (c2aU 0xceacace82c6ac68862a426448018094052211110c0c82a4092061054038007e00c) c2aZ)))

set_option maxRecDepth 100000 in
private def c2aTRRRLR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0x60eacecb08eae2c6aca68824248640152f0c8a2641a380952f0c8a246175805350ec8a62419f41134f0c8a24616f4052031210c0c82a1094064050838007e08a) c2aZ)
 (c2aU 0x2d008aeec82c468a6ec8ce2a460826a4134cf0a6482144c0934cf0a6428144c0534cf0a6420944c03821411281140b108c064058007e069) (c2aN c2aZ
 (c2aU 0xccacea8c62a84eca4646a2828640134f0ca68421d251134f0ca84621c85058114212031090c0c82a2094064038007e04b) c2aZ))
 (c2aU 0xe0c2a8a8c6f028c2ae504eac64824ca61350ec46a28103205350ec68a240fb20352f0c68a4210710934f0c68a2410910534f0c68a24105103530eca86420dc52152f0ca68420ec50952f0ca68240da5058214110c0c82a0894064038007e109) (c2aN (c2aN c2aZ
 (c2aU 0xc2aeca826ce2cca866a84284460152f0c8a6421c540952f0c6a4281c34058112031410a0c82a2090464052038007e04b) c2aZ)
 (c2aU 0xe0c2ac48f028c2a6e6cea6482a86c41350ec6a824191205350eca864218b20352f0c68a2419110552f0ca684218b1038114210c0c82a4090860854038007e08a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRRRL : E19B.Tree :=
  c2aN c2aTRRRLL (c2aU 0x2aeca8ec8ec6b3028aec50ca464682640156cf024086aa750956cf024068aa7505512ce86a420b5501350ec8a4620b3409350ec8a4260b340552f0ca84620b110952f0ca84260b110552f0ca86420af103530ec8a6240a0a09530ec8a6420a0a05530ec6a84207a541530ec68a42068521530ec68a2406a509530ec68a4206a505841221090c8291061038007e1c8) c2aTRRRLR

set_option maxRecDepth 100000 in
private def c2aTRRRRL : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xaecae6ae8c2acc2a3068e268484460152f0ca684219a891530eca6842168889530eca6824168885350eca864219a4a134f0ca864216848934f0ca8624168485c032211110c0a4092061054038007e0ca) c2aZ)
 (c2aU 0xca8ecaa8e6cc470e82aa8e4426286401530ec846a2107409530ec8462a107405530eca6482143109530eca6428143105530eca8642141103530ec6a842112641530ec68a240d2609530ec68a420d2605841221090c82a1092051038007e109) (c2aN c2aZ
 (c2aU 0x2cca6f0e22a8eea868a6424684c134f0ca68421d310934f0ca68241d31058114212030c0c82a2094064051038007e04b) c2aZ))
 (c2aU 0xc4ec8ac90a6e2a6ee42c82ca28a64640152cf0a84620ee88952cf0a84260ee885350cea86420e2611350eca86420be609350eca86240be60534d0ea68420c851134f0ca86420c250934f0ca86240c2505c03241121090a209404c038007e109) (c2aN (c2aN c2aZ
 (c2aU 0xaec6cae8c2a8cee2a628644a8640136d0ea86421ba489570cea86241b8485c032211110c0a0894089064052038007e04b) c2aZ)
 (c2aU 0xe290ccae8c82a6c4e4e6c64a2486a01530ec68a24179205530eca684217120352f0c68a4218510934f0c68a2418710534f0ca86421831038214110c0c82a0894064052038007e0aa) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRRRRR : E19B.Tree :=
 (c2aN (c2aN (c2aN c2aZ
 (c2aU 0xa6caa8e6c6c4ea2c6a48428c28640152f0c246a81af405530eca48621a462152f0ca486217661152f0c84a6218e605821241111088c82a0890450838007e08a) c2aZ)
 (c2aU 0xae48ec6ea8c2a2ea88c2e28646a4c01730eca842615492172f0ca2648152905370cea486215449136ed0a6284152489c032411110a0a088c060454038007e08a) (c2aN c2aZ
 (c2aU 0xe86cca26ec28a2c2a464a886401c032211110c0a089408a064052048438007e00c) c2aZ))
 (c2aU 0x2ec8ac6f08a42cc8e708b044a6286401530ec68a42129411530ec684a2129409530ec6842a129405530ec86a42123111530ec864a2123109530ec8642a123105530eca826410e911530eca862410e909530eca864210e9058212030c0c82a4062054038007e129) (c2aN (c2aN c2aZ
 (c2aU 0xc4caac8e2aa6cc684682a2486401350ec68a241cd405809221141090c82a4091061052038007e02b) c2aZ)
 (c2aU 0xa84ecaae8ce68a2f086c62c4284601350ec8a46219740952f0ca864217a941530eca8624174909530eca86421889058112411030a0c82a2060452038007e08a) c2aZ))

set_option maxRecDepth 100000 in
private def c2aTRRRR : E19B.Tree :=
  c2aN c2aTRRRRL (c2aU 0xca0a8e4ce0c8a6e28aa8310264e264864c1530eca8642082a21530eca648206ea09530eca642806ea0552cf0a864205c8a152ed0a684207489152f0ca648205888952f0ca642805888534f0ca684208251134f0ca468206e50934f0ca462806e50534cf0a86420744a134ed0a684205c491350eca4682058489350eca4628058485c032111210c094064038007e1c8) c2aTRRRRR

set_option maxRecDepth 100000 in
private def c2aTRRR : E19B.Tree :=
  c2aN c2aTRRRL (c2aU 0xca86f04ea8ca6eeca68c2ed0a624268401530ec8a64206b811530ec8a46206b809530eca842607b805350eca6842095411350eca648209540934f0c6a82409311134f0c6a28409310934f0c8a426091103530eca864208ca11530eca846208ca09350eca842608ea052410a0c8292062050438007e168) c2aTRRRR

set_option maxRecDepth 100000 in
private def c2aTRR : E19B.Tree :=
  c2aN c2aTRRL (c2aU 0xe0a6c508ca508eca64eac702ce526e282640174cf020864a3991174cf020684a3990974cf020648a399050d72e8a64204b901530ec86a42031811530ec864a2031809530ec8642a031805350ec86a4202d411350ec864a202d409350ec8642a02d405350ec6a842049111350ec6a482049109350ec6a42804910534f0c8a642045103530eca864201e941350eca826401c911350eca862401c909350eca864201c905530eca8264042611530eca8624042609530eca86420426052410a0c82a2052038007e2a7) c2aTRRR

set_option maxRecDepth 100000 in
private def c2aTR : E19B.Tree :=
  c2aN c2aTRL (c2aU 0x26ecb0ea8d0c6e8a84ed0ca28f0644826401370ce20a64837611370ce206a4837609370ce2064a837605512ec8a64203560152f0c6a84203341152f0c6a48203340952f0c6a428033405530eca6842031211530eca6482031209530eca6428031205530eca864202f20352f0ca684202d11152f0ca648202d10952f0ca642802d10552f0ca864202b103530eca8264028911530eca8624028909530eca8642028905530eca864201664152f0ca826401261152f0ca862401260952f0ca86420126058410a0c82a2052038007e2c7) c2aTRR

set_option maxRecDepth 100000 in
private def c2aT : E19B.Tree :=
  c2aN c2aTL (c2aU 0xe10ca46328ca508eca642eca702af06c482640172d0ea642081194172d0e6a42081192172d0e64a2081191172d0e642a08119090d56e8642a00f901530eca6428005841530ec6a428005821530ec64a28005811530ec642a8005809370cea6420811641370ce6a420811621370ce64a20811611370ce642a0811608d174e8642a00f60134f0ca642800544134f0c6a42800542134f0c64a2800541134f0c642a8005409530eca642800d241530ec6a42800d221530ec64a2800d211530ec642a800d209530ec8642a00b20334f0ca642800d14134f0c6a42800d12134f0c64a2800d11134f0c642a800d10934f0c8642a00b103350ec4a862006941350eca4862006921350eca8462006911350eca864200690952f0c4a86200664152f0ca486200662152f0ca846200661152f0ca8642006609084c82a0450438007e486) c2aTR

set_option maxRecDepth 100000 in
private def c2apre : List E19Cert.Row :=
  [⟨[63],[],[(449,1,205163983024656),(450,1,205163983024641),(452,1,205163983024161),(456,1,205163983012641),(464,1,205163982766881),(480,1,205163977851681),(705,1,205099558515216),(706,1,205099558515201),(708,1,205099558514721),(712,1,205099558503201),(720,1,205099558257441),(736,1,205099553342241),(833,1,205091505451536),(834,1,205091505451521),(836,1,205091505451041),(840,1,205091505439521),(848,1,205091505193761),(864,1,205091500278561),(897,1,205090750476816),(898,1,205090750476801),(900,1,205090750476321),(904,1,205090750464801),(912,1,205090750219041),(928,1,205090745303841),(960,2,205163983024656),(1217,1,203037974213136),(1218,1,203037974213121),(1220,1,203037974212641),(1224,1,203037974201121),(1232,1,203037973955361),(1248,1,203037969040161),(1345,1,203029921149456),(1346,1,203029921149441),(1348,1,203029921148961),(1352,1,203029921137441),(1360,1,203029920891681),(1376,1,203029915976481),(1409,1,203029166174736),(1410,1,203029166174721),(1412,1,203029166174241),(1416,1,203029166162721),(1424,1,203029165916961),(1440,1,203029161001761),(1472,2,204133190873616),(1601,1,202836647621136),(1602,1,202836647621121),(1604,1,202836647620641),(1608,1,202836647609121),(1616,1,202836647363361),(1632,1,202836642448161),(1665,1,202835892646416),(1666,1,202835892646401),(1668,1,202835892645921),(1672,1,202835892634401),(1680,1,202835892388641),(1696,1,202835887473441),(1728,2,204004341854736),(1793,1,202819786519056),(1794,1,202819786519041),(1796,1,202819786518561),(1800,1,202819786507041),(1808,1,202819786261281),(1824,1,202819781346081),(1856,2,203992262259216),(1920,2,203991255626256),(2241,1,153559950963216),(2242,1,153559950963201),(2244,1,153559950962721),(2248,1,153559950951201),(2256,1,153559950705441),(2272,1,153559945790241),(2369,1,153551897899536),(2370,1,153551897899521),(2372,1,153551897899041),(2376,1,153551897887521),(2384,1,153551897641761),(2400,1,153551892726561),(2433,1,153551142924816),(2434,1,153551142924801),(2436,1,153551142924321),(2440,1,153551142912801),(2448,1,153551142667041),(2464,1,153551137751841),(2496,2,171147842040336),(2625,1,153358624371216),(2626,1,153358624371201),(2628,1,153358624370721),(2632,1,153358624359201),(2640,1,153358624113441),(2656,1,153358619198241),(2689,1,153357869396496),(2690,1,153357869396481),(2692,1,153357869396001),(2696,1,153357869384481),(2704,1,153357869138721),(2720,1,153357864223521),(2752,2,171018993021456),(2817,1,153341763269136),(2818,1,153341763269121),(2820,1,153341763268641),(2824,1,153341763257121),(2832,1,153341763011361),(2848,1,153341758096161),(2880,2,171006913425936),(2944,2,171005906792976),(3137,1,149235455767056),(3138,1,149235455767041),(3140,1,149235455766561),(3144,1,149235455755041),(3152,1,149235455509281),(3168,1,149235450594081),(3201,1,149234700792336),(3202,1,149234700792321),(3204,1,149234700791841),(3208,1,149234700780321),(3216,1,149234700534561),(3232,1,149234695619361),(3264,2,167926616568336),(3329,1,149218594664976),(3330,1,149218594664961),(3332,1,149218594664481),(3336,1,149218594652961),(3344,1,149218594407201),(3360,1,149218589492001),(3392,2,167914536972816),(3456,2,167913530339856),(3585,1,148896472117776),(3586,1,148896472117761),(3588,1,148896472117281),(3592,1,148896472105761),(3600,1,148896471860001),(3616,1,148896466944801),(3648,2,167656838935056),(3712,2,167655832302096),(3840,2,167635699642896)]⟩,
   ⟨[63,449],[],[(578,3,205163983024656),(580,3,205163983024416),(584,3,205163983016736),(592,3,205163982832416),(608,3,205163978900256),(642,3,205163731366416),(644,3,205163731366176),(648,3,205163731358496),(656,3,205163731174176),(672,3,205163727242016),(770,3,205155678302736),(772,3,205155678302496),(776,3,205155678294816),(784,3,205155678110496),(800,3,205155674178336),(1090,3,204133190873616),(1092,3,204133190873376),(1096,3,204133190865696),(1104,3,204133190681376),(1120,3,204133186749216),(1154,3,204132939215376),(1156,3,204132939215136),(1160,3,204132939207456),(1168,3,204132939023136),(1184,3,204132935090976),(1282,3,204124886151696),(1284,3,204124886151456),(1288,3,204124886143776),(1296,3,204124885959456),(1312,3,204124882027296),(1537,4,205163983024656),(1538,5,205163983024656),(1540,5,205163983024416),(1544,5,205163983016736),(1552,5,205163982832416),(1568,5,205163978900256),(2114,3,171147842040336),(2116,3,171147842040096),(2120,3,171147842032416),(2128,3,171147841848096),(2144,3,171147837915936),(2178,3,171147590382096),(2180,3,171147590381856),(2184,3,171147590374176),(2192,3,171147590189856),(2208,3,171147586257696),(2306,3,171139537318416),(2308,3,171139537318176),(2312,3,171139537310496),(2320,3,171139537126176),(2336,3,171139533194016),(2561,4,188671308608016),(2562,5,188671308608016),(2564,5,188671308607776),(2568,5,188671308600096),(2576,5,188671308415776),(2592,5,188671304483616),(3073,4,186609724305936),(3074,5,186609724305936),(3076,5,186609724305696),(3080,5,186609724298016),(3088,5,186609724113696),(3104,5,186609720181536)]⟩,
   ⟨[63,960],[],[(1089,6,205163983024656),(1090,6,205163983024641),(1092,6,205163983024161),(1096,6,205163983012641),(1104,6,205163982766881),(1120,6,205163977851681),(1153,6,205163731366416),(1154,6,205163731366401),(1156,6,205163731365921),(1160,6,205163731354401),(1168,6,205163731108641),(1184,6,205163726193441),(1281,6,205155678302736),(1282,6,205155678302721),(1284,6,205155678302241),(1288,6,205155678290721),(1296,6,205155678044961),(1312,6,205155673129761),(1537,6,204962404774416),(1538,6,204962404774401),(1540,6,204962404773921),(1544,6,204962404762401),(1552,6,204962404516641),(1568,6,204962399601441),(2113,6,188671308608016),(2114,6,188671308608001),(2116,6,188671308607521),(2120,6,188671308596001),(2128,6,188671308350241),(2144,6,188671303435041),(2177,6,188671056949776),(2178,6,188671056949761),(2180,6,188671056949281),(2184,6,188671056937761),(2192,6,188671056692001),(2208,6,188671051776801),(2305,6,188663003886096),(2306,6,188663003886081),(2308,6,188663003885601),(2312,6,188663003874081),(2320,6,188663003628321),(2336,6,188662998713121),(2561,6,188469730357776),(2562,6,188469730357761),(2564,6,188469730357281),(2568,6,188469730345761),(2576,6,188469730100001),(2592,6,188469725184801),(3073,7,205163983024656),(3074,7,205163983024641),(3076,7,205163983024161),(3080,7,205163983012641),(3088,7,205163982766881),(3104,7,205163977851681)]⟩,
   ⟨[63,449,578],[],[(1154,8,205163983024656),(1282,8,205159956492816),(2178,8,188671308608016),(2306,8,188667282076176),(3074,9,205163983024656)]⟩,
   ⟨[63,449,1537],[],[]⟩,
   ⟨[63,449,1538],[],[(2114,10,205163983024656),(2178,10,205163731366416),(2306,10,205155678302736)]⟩,
   ⟨[63,960,1089],[],[(2177,11,205163983024656),(2305,11,205159956492816),(2561,11,205031107473936)]⟩,
   ⟨[63,960,3073],[],[]⟩,
   ⟨[63,449,578,1154],[],[(2306,12,205163983024656)]⟩,
   ⟨[63,449,578,3074],[],[]⟩,
   ⟨[63,449,1538,2114],[],[]⟩,
   ⟨[63,960,1089,2177],[],[]⟩,
   ⟨[63,449,578,1154,2306],[],[(1792,0,202819786519056),(2688,0,153357869396496),(3136,0,149235455767056),(3584,1,148896470999376)]⟩]

set_option maxRecDepth 100000 in
private def c2astart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2aT : c2aT.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
  have hc2aTLLLLL : c2aTLLLLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLLLLR : c2aTLLLLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLLLL : c2aTLLLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLLLL
    exact E19B.Tree.all_node_of hc2aTLLLLL (by decide +kernel) hc2aTLLLLR
  have hc2aTLLLRL : c2aTLLLRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLLLRR : c2aTLLLRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLLLR : c2aTLLLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLLLR
    exact E19B.Tree.all_node_of hc2aTLLLRL (by decide +kernel) hc2aTLLLRR
  have hc2aTLLL : c2aTLLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLLL
    exact E19B.Tree.all_node_of hc2aTLLLL (by decide +kernel) hc2aTLLLR
  have hc2aTLLRLL : c2aTLLRLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLLRLR : c2aTLLRLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLLRL : c2aTLLRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLLRL
    exact E19B.Tree.all_node_of hc2aTLLRLL (by decide +kernel) hc2aTLLRLR
  have hc2aTLLRRL : c2aTLLRRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLLRRR : c2aTLLRRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLLRR : c2aTLLRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLLRR
    exact E19B.Tree.all_node_of hc2aTLLRRL (by decide +kernel) hc2aTLLRRR
  have hc2aTLLR : c2aTLLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLLR
    exact E19B.Tree.all_node_of hc2aTLLRL (by decide +kernel) hc2aTLLRR
  have hc2aTLL : c2aTLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLL
    exact E19B.Tree.all_node_of hc2aTLLL (by decide +kernel) hc2aTLLR
  have hc2aTLRLLL : c2aTLRLLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLRLLR : c2aTLRLLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLRLL : c2aTLRLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLRLL
    exact E19B.Tree.all_node_of hc2aTLRLLL (by decide +kernel) hc2aTLRLLR
  have hc2aTLRLRL : c2aTLRLRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLRLRR : c2aTLRLRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLRLR : c2aTLRLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLRLR
    exact E19B.Tree.all_node_of hc2aTLRLRL (by decide +kernel) hc2aTLRLRR
  have hc2aTLRL : c2aTLRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLRL
    exact E19B.Tree.all_node_of hc2aTLRLL (by decide +kernel) hc2aTLRLR
  have hc2aTLRRLL : c2aTLRRLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLRRLR : c2aTLRRLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLRRL : c2aTLRRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLRRL
    exact E19B.Tree.all_node_of hc2aTLRRLL (by decide +kernel) hc2aTLRRLR
  have hc2aTLRRRL : c2aTLRRRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLRRRR : c2aTLRRRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTLRRR : c2aTLRRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLRRR
    exact E19B.Tree.all_node_of hc2aTLRRRL (by decide +kernel) hc2aTLRRRR
  have hc2aTLRR : c2aTLRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLRR
    exact E19B.Tree.all_node_of hc2aTLRRL (by decide +kernel) hc2aTLRRR
  have hc2aTLR : c2aTLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTLR
    exact E19B.Tree.all_node_of hc2aTLRL (by decide +kernel) hc2aTLRR
  have hc2aTL : c2aTL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTL
    exact E19B.Tree.all_node_of hc2aTLL (by decide +kernel) hc2aTLR
  have hc2aTRLLLL : c2aTRLLLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRLLLR : c2aTRLLLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRLLL : c2aTRLLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRLLL
    exact E19B.Tree.all_node_of hc2aTRLLLL (by decide +kernel) hc2aTRLLLR
  have hc2aTRLLRL : c2aTRLLRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRLLRR : c2aTRLLRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRLLR : c2aTRLLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRLLR
    exact E19B.Tree.all_node_of hc2aTRLLRL (by decide +kernel) hc2aTRLLRR
  have hc2aTRLL : c2aTRLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRLL
    exact E19B.Tree.all_node_of hc2aTRLLL (by decide +kernel) hc2aTRLLR
  have hc2aTRLRLL : c2aTRLRLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRLRLR : c2aTRLRLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRLRL : c2aTRLRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRLRL
    exact E19B.Tree.all_node_of hc2aTRLRLL (by decide +kernel) hc2aTRLRLR
  have hc2aTRLRRL : c2aTRLRRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRLRRR : c2aTRLRRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRLRR : c2aTRLRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRLRR
    exact E19B.Tree.all_node_of hc2aTRLRRL (by decide +kernel) hc2aTRLRRR
  have hc2aTRLR : c2aTRLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRLR
    exact E19B.Tree.all_node_of hc2aTRLRL (by decide +kernel) hc2aTRLRR
  have hc2aTRL : c2aTRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRL
    exact E19B.Tree.all_node_of hc2aTRLL (by decide +kernel) hc2aTRLR
  have hc2aTRRLLL : c2aTRRLLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRRLLR : c2aTRRLLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRRLL : c2aTRRLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRRLL
    exact E19B.Tree.all_node_of hc2aTRRLLL (by decide +kernel) hc2aTRRLLR
  have hc2aTRRLRL : c2aTRRLRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRRLRR : c2aTRRLRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRRLR : c2aTRRLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRRLR
    exact E19B.Tree.all_node_of hc2aTRRLRL (by decide +kernel) hc2aTRRLRR
  have hc2aTRRL : c2aTRRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRRL
    exact E19B.Tree.all_node_of hc2aTRRLL (by decide +kernel) hc2aTRRLR
  have hc2aTRRRLL : c2aTRRRLL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRRRLR : c2aTRRRLR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRRRL : c2aTRRRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRRRL
    exact E19B.Tree.all_node_of hc2aTRRRLL (by decide +kernel) hc2aTRRRLR
  have hc2aTRRRRL : c2aTRRRRL.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRRRRR : c2aTRRRRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by decide +kernel
  have hc2aTRRRR : c2aTRRRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRRRR
    exact E19B.Tree.all_node_of hc2aTRRRRL (by decide +kernel) hc2aTRRRRR
  have hc2aTRRR : c2aTRRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRRR
    exact E19B.Tree.all_node_of hc2aTRRRL (by decide +kernel) hc2aTRRRR
  have hc2aTRR : c2aTRR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTRR
    exact E19B.Tree.all_node_of hc2aTRRL (by decide +kernel) hc2aTRRR
  have hc2aTR : c2aTR.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aTR
    exact E19B.Tree.all_node_of hc2aTRL (by decide +kernel) hc2aTRR
  have hc2aT : c2aT.all (E19C.rowD 12 6 4 4096 4096 4096 2 c2aT) = true := by
    unfold c2aT
    exact E19B.Tree.all_node_of hc2aTL (by decide +kernel) hc2aTR
  exact hc2aT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2apre : c2apre.all (E19C.preQ 12 4 5 [4,0,12,12,2] c2apre c2aT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2astart : E19C.startP 12 6 c2apre c2astart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hA hf
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 4096 4096 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun _ _ S _ => E19C.card_le_big (by norm_num) S)
      (fun S _ => E19C.card_le_big (by norm_num) S)
      (fun T _ => E19C.card_le_n (by norm_num) T)
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x0, bx0, hx0⟩ := hA
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, ne_l1_l2, ne_l1_l3, ne_l2_l3⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (L.filter fun a => x0 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  obtain ⟨g1, hg1⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hLg1, dg1, cg1⟩ := Finset.mem_filter.mp hg1
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx0
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx0
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx0
  have ql3 : q ≠ l3 := fun h => by subst h; omega
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have qg1 : q ≠ g1 := fun h => by subst h; omega
  have e_g1_l1 := free_ne dg1 il1
  have e_g1_l2 := free_ne dg1 il2
  have e_g1_l3 := free_ne dg1 il3
  have wsnd : [b, q, l1, l2, l3, g1].Nodup := by
    simp [List.nodup_cons, e_g1_l1, e_g1_l2, e_g1_l3, ne_l1_l2, ne_l1_l3, ne_l2_l3, bl1, bl2, bl3, bg1, qb, ql1, ql2, ql3, qg1, Ne.symm e_g1_l1, Ne.symm e_g1_l2, Ne.symm e_g1_l3, Ne.symm ne_l1_l2, Ne.symm ne_l1_l3, Ne.symm ne_l2_l3, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm bg1, Ne.symm qb, Ne.symm ql1, Ne.symm ql2, Ne.symm ql3, Ne.symm qg1]
  refine E19C.solveW (by norm_num) (by norm_num) chk_c2apre chk_c2astart chk_c2aT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, l3, g1] rfl (by norm_num) ?_ wsnd ?_ ?_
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
      show l3.card = 3 ∧ l3 ∩ b = l1 ∩ b
      rw [il1, il3]; exact ⟨cl3, rfl⟩
    | 4, _ =>
      show g1.card = 3 ∧ Disjoint g1 b
      exact ⟨cg1, dg1⟩
