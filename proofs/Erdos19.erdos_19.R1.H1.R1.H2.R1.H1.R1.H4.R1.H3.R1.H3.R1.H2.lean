import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1

/-!
Step H2 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1: a complete linear space on 12 points with one 6-point line `b` and all other lines of at most 3 points, s = 2, exactly one 3-point line missing `b`, t = 2, has a proper colouring of its intersecting lines with 12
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
Here: bounds s ≤ 2, f ≤ 1, t ≤ 2; witness lines (phase rows): two 3-point lines through each of two points of `b`, one missing `b`. Each catalog row is checked by the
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

theorem wantS_free {n K : ℕ} {Ws : List (Finset (Fin n))} {A B : Finset (Fin n)}
    (hA : A ∈ Ws) (cA : A.card = K) (cB : B.card = 3) (dB : Disjoint B A) :
    wantS K 2 Ws.toFinset B := by
  unfold wantS
  rw [if_neg (by omega), if_pos rfl]
  exact ⟨cB, A, List.mem_toFinset.mpr hA, cA, dB⟩

end E19C

private abbrev a3bN := E19B.Tree.node

private abbrev a3bZ := E19B.Tree.leaf

private abbrev a3bU := E19B.unpack 12 11

set_option maxRecDepth 100000 in
private def a3bTLLLLL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8c64f0ca06ece6cd08870ea2a4862a241221140c02a1090888460851038007e00a) a3bZ)
 (a3bU 0x83754857704653726364872836421231150a9876524301917805530eca4860310280aa619d50c48206a214d3c32a09183562829a8675421307e0485221141082c02a4091060838007e0a9) a3bZ)
 (a3bU 0xeb06c0ca80e906ca4ae2a690f30426482264c1730eca68204b0b00ae61d94d048161600d4bc32920189ed842a97865240133db08372f0ca480627a510ae5e1949004cf4a20dcc3b2a1810a9d302b987654301253a60352f0ca68042a64a0aa5e194d00494c940d4c3b2a189018f242a987654310231e483421241110c08a2094038007e188) (a3bN a3bZ
 (a3bU 0xe0ca8b0c84e2c8e2a6e870ec642642a801241121090c02a0490860850438007e00a) a3bZ))
 (a3bU 0x10e0ca866eca0904acae490ae2630ea242846c172d0e4a80268ab012e5a1c95040d1560154bc32298091cfa04a978645310239f40552d0e864a204aa112a5a1d0c8540954214d43b2918a02295049a876523410452a05530eca46280658c12a61d948d040cb1814d43b2a11881522449a8765421302a4485241102c029108a052038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe0ca60af08ced04ae2d0c24e82a4642681805403241111088c08a2094038007e00a) a3bZ)
 (a3bU 0x367065065487297635218738761415212340a987654320197540552d0ea426812e510aa61d94904c1da98154bc329209836e282a98675431209184858032211090c0c08a1094038007e0a9) a3bZ)
 (a3bU 0x4876507638176543847435636543215221009b876231540597803730cea82460c72806a619d50c4818cb00dcc3b228190bef4819a8675413027d2483221141090a408a060850438007e0a9) (a3bN a3bZ
 (a3bU 0xae68cb00e86c70e2e8ce82624c28644a12111210c0c02a4090888460838007e00a) a3bZ)))
 (a3bU 0x7065406854307564285786841659248713121230a987654302123f809530eca8640247f00aa61d950c8408fe00d4c33a192880c9844a9867432150193085530ce86420a326106a5e19094c407b24254bc32128980f6482a97864251031ec903730ec64a820311112e61d8c94500622215cc3b1928820c4441a987643251023a609530ec8642a0474c0aa61d90c84148e980cd3c32192880ee2849a7864321501dc50534f0c86420a3b8a06a61d94c90404f92254c3b2990a009f242a987653210413e483441221110c10a4038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xca0ca0d06a90c684ed06e488e424622a1805409221110c0294088864038007e00a) a3bZ)
 (a3bU 0x706510654763845467482628317234231150a987652430194d805530eca486030f280aa61d9504c821b22154bc32a19083562829a8675421307d6485221141082c02a0891064038007e0a9) a3bZ)
 (a3bU 0x807653465756834516343764615211423200b98675342106d3805730cea48602da280aa5da14c8501b3c2154c3b2a189031b302a9786543120680505241120c02a109088c049038007e0a9) (a3bN a3bZ
 (a3bU 0xe0c8a0ca8ca4f0cece90e82442626486a12411110a0c02a0890462054038007e00a) a3bZ))
 (a3bU 0xce4ae0ca868b0cf086cec3047302e628244a1350eca86240a068126a1d950c84140d0154bb42992081d6844a97685321403ad085530eca846209f9412a61d95084c13f2815cc3b2a19081e0484b98765431203c0905370eca84620844a126e1d95084c1089414d433aa190816f2449a8675431202de485811221140c028c061038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xea70c4ce0ca826ee6b2f02862846a842c1803211140c10a4092060850438007e00a) a3bZ)
 (a3bU 0x536870650673847267163498217142234150a98765243109a3405530eca26840f5e10ae61d950c8422fa214dc3b2a10984c5282ba876521340728485803221140c20a1090864038007e0a9) a3bZ)
 (a3bU 0x762706540654381756386487415145323120a98765432018b940552f0ca64280c2120aa5da148c50218a214d43b2990a03c23029a768524130792485803221109090c08a4054038007e0a9) (a3bN a3bZ
 (a3bU 0xec80ca60ce48ce48e2d02e86a2642846a1405211141088c02a4092062038007e00a) a3bZ))))
 (a3bU 0x4056187935782697654432683417956342312100ab67802154317f84156cf0402a862ff042ad9e084150c5fe0455bb4010a9a0e7a20ab7682015341cf42156ed0420a6839e8226a19d4c850053c904d4339a90a00a79109a86732514014f21152d0ea862401c2282a5a1d14c4803844854b43a1a890070888a98763542100c8941530eca68420191242a61d950c8403224454bc32109a80eb460a97862413501d68a152f0c4286a03ad122a5e18d508407519054bc329a1080ea310a97865432101d4611082c02a0850848438007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xa0d086ece8eacca8ead062ea2426844601221140c02a4090489060851038007e00a) a3bZ)
 (a3bU 0x65065845067375622781687135143223140a978632415089f105730ec82a46125d40aa619c54c901b02214dbc3210a983a42829a867153240818485803441209090c0894062038007e0a9) a3bZ)
 (a3bU 0xca0cea60e8a4d0a90eb028d250e2a86242461530ce864a20a2a112a619d0c85414542154bc32129882ba484a9786425130574905530ec468a20a19112a61d88d0541432214d43b299200abd3049a87653204157a60534f0c864a20abca1269e190c85415794154c3b29920825e244a98765321404bc485803441221110c10a4038007e188) (a3bN a3bZ
 (a3bU 0x810ca0b0e0ca2e6ce2c8ec8664226484a1409241084c0294088862051038007e00a) a3bZ))
 (a3bU 0xe08d08d306ae0ca8d087046ed2864e642422a1530eca8640297b00aa61d950c8412f600d4c33a29890255842a98674531024ab08352f0c824a6081d20aa5e1904940d03a40dcc3392289813d442b986724510327a883350ec2a6840974c0a6a1d854d0092e980cd3c32099281b32829a786413205366503441211108c08a404a038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xa086530cece8ce2ace304ca8224866a401084c02a109048c06085404a038007e00a) a3bZ)
 (a3bU 0x72836567350654716673941837411243250a9786534201987805530eca6842132680aa61d94c85016f42154c3b2a19084154429a8765432107fa485241120c02a0891061054038007e0a9) a3bZ)
 (a3bU 0x7385606546529847562743574634123211009b687513420871803730cea826410de806a61d948c50175b00dcbc3229081be4281b97684501237e6483241111084a089208c062038007e0a9) (a3bN a3bZ
 (a3bU 0xec60ca80cb06eac4c6e6a4f084a2462281411209103084c02a1094062038007e00a) a3bZ)))
 (a3bU 0xa0ec63090cf0eca86a24c6ac90c4a68446220172f0ca8620474f012e5e1950c048e9e0154c3b2299009d2a04a98764530213a5405530eca84620746112a61d95084c0e8c2154c3b2a118812d444a987654213025a885530eca846206ecc12a61d95084c0dd98154bc32291881bb284a9786452130376505241120c02a2094049038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc08aeccae6904ac82e70ec24248a664201803421211109084a2094064038007e00a) a3bZ)
 (a3bU 0x905638472655783716318327645112434200ba76845203195b80974ed08a6042dca812a5da0c851421248254b3c118a282cb884a9876452310920509084c02a109408a06204c038007e0a9) a3bZ)
 (a3bU 0x804656577064257634381681742123324150a987654321076d405530eca68240ed640ae61d94c9041a8a215d3c32a190839d282a96785413205a64858031090c0c08a1094062038007e0a9) (a3bN a3bZ
 (a3bU 0xb0e0a6e0c8acb048caee4d02c684428261803405209110c08a4088452038007e00a) a3bZ))
 (a3bU 0x100a2cc92aee0c86b0ca48ae30f250c68442261530eca86042a56812a61d950c8054ad014d3b42992081d48449a7685321403a9085730eca84620a31212e61d95084c14624154c33aa190823b444a9867543120476885370cea486029f4c126e19d4900c53e9814dc3b2a118812f2849b87654213025e505803211140c10a204c038007e188) (a3bN (a3bN a3bZ
 (a3bU 0x50ce0ca80c6a62ee26b0ea8662a84284c1809403241110a048a060854038007e00a) a3bZ)
 (a3bU 0x503768942715736257884136654146231200ba7681352048e780574ed028a406c4e80aa619c850d4213c814d3439209a8376882a9786453120838505082c02a089108c06104a038007e0a9) (a3bN a3bZ
 (a3bU 0x10c4acee0ca86ecad027042ec82a62644818052111210c0c02a0894062038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLLLLR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcea0ca06b0e846ec86cee4d062484822a1805241109082c02a2089050438007e00a) a3bZ)
 (a3bU 0x56732876457468354658121485141232300ab78640235192382156f0c8046a2d12842a5e191484c16542854c3b2990a0427510a98765342106ec4a1241102c0291088460450838007e0a9) a3bZ)
 (a3bU 0xe0c53086ad048a6ce4306f23068a8c22a6840156ed0a82460acb022adda15084c1596025d3b42289182b2a08ba768452130565409530ce64a280ac6422a619cc8550158c8254b3c1920a8127888a967832145024f109530ec8a6420889222a61d9148c41112424d43b2a19082222889a876542310444509084c02a208c06404a038007e188) (a3bN a3bZ
 (a3bU 0xb00c2ae0ca870ac64ea2ae4c842c646281805403241121088a2094049038007e00a) a3bZ))
 (a3bU 0xae6490ae8cc9306e8e6a4e306ca282c24640152ed08a62408f7012a5da114c8411ee0154bb42298901d9a04a97684532103b340552ed0a8462073a112a5da15084c0e742154c3b2a190823c484a9876543120478905530eca864208e4c12a61d950c4811c9814d3c32291881b92849a786452130372505241120c02a108c04a038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc04f3086aea8c2ce62a8cca822846a6401084c02a209088c06405104a038007e00a) a3bZ)
 (a3bU 0x6502867480764372566427687453245111309a8765243018a2c05530eca824610ed40aa5da15084c1b32214d3c32a09184ab2829a76854213068e48582140324110909094062038007e0a9) a3bZ)
 (a3bU 0x486750657706544863724646732321213150b987653421083780352d0ea68204d4a106e5a1d45080d78220cdc3b292180c14301ab786542301824503421241110c04a2094048838007e0a9) (a3bN a3bZ
 (a3bU 0xe08c40ca8ace6e27048e82eaa2624684c12111210c0c02a0490864048838007e00a) a3bZ)))
 (a3bU 0x6f02acae8ca930cec46ec6e30ca4884426201530ce8a604258f012a619d14c804b1e0154c33a29900962a04a98674530212c540552ed08a4620586112a5da11484c0b0c2154c3b229188140484a9876452130280905530eca84620574c12a61d95084c0ae98154c3b2a190815c284a98765431202b8505241120c02a208c049038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce10c80c6ae24ec50caf0a2628a64462818034112411050a0c04a1050838007e00a) a3bZ)
 (a3bU 0x870653465068524716476348127211423350b987643521095d805730ec84a60312a80aa61d94c850175c2154bc32a189042c282a9876543120642485241120c02a089108c061038007e0a9) a3bZ)
 (a3bU 0x706340654026175617476578456521321430a9876543210715805530cea86240e1e10ae61d950c481c428155bc32992083552829a7865431205b6485409221140c0291088864038007e0a9) (a3bN a3bZ
 (a3bU 0xce408eae0ca704ca4c6eae4c82a6462281421211109082c02a4092048438007e00a) a3bZ))
 (a3bU 0xe08cac930a6eb30864a7084aec6c8e26442201570ce24a806a3700aae19c4950c146e00dcbb4229180a3ca02b9768452310479403530ce4a860267580aa619c950c40ceb00d4bc322989019f482a978645310233e903350ec8a6420664c0a6a1d914c804cc980cd33c2291882482429a678452301490483211121088a408a054038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcae86e8a0ca42ee8d3082e44622c486a1405209110c02a2094064052038007e00a) a3bZ)
 (a3bU 0xeac6ca6e0ca82d0e62c906e84224864a1241121090c02a049086084c038007e00a) a3bZ)
 (a3bU 0x706540653678312763782536581231412540a98765432018d1805530cea48260c1e10ae61d9504c81e82414dc3b2a09182e72829b867541230738485403209120c08a108c064038007e0a9) (a3bN a3bZ
 (a3bU 0xe6a0ca08d06ae4c62e42cf0628c44682a18032051090c0c04a1092064038007e00a) a3bZ))))
 (a3bU 0x647a98127654805437365979824543685123210b976831054223184172ed0260a84463042e5da040d5088c6045cbb4019228896a20b976830245112d42172ed06408a225a822a619d084d4032c9054c339209a8065910a98672143500cb21152d0e8426a026a282a5a1c904d404d44854b4390a1a809a888a987643251022c8c1530ec684a20459142a61d8c914408b22454bc31aa1080d3320a97865342101a662152f0ca8642034cc22a61d8d508407095054c3b29a1080e1290a98765432101c2511084c02a0490848838007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xace8b0c0ca8ea6904f064ea46822642c18034052210c0a0894061052038007e00a) a3bZ)
 (a3bU 0x307482596678565456356277345142113200ab6872035418bd82156d0e604a82da68426a19c904d41a04884d3439209a82cc8909a87624351093e8a1084c02a4090861050448838007e0a9) a3bZ)
 (a3bU 0x507166487706537625856321857423231140a987653421062b805530eca84620c4a40ae59e148c50178a2155bc32992082e9282b96785412305b84854091110c0c02a0894062038007e0a9) (a3bN a3bZ
 (a3bU 0xace064c0ca88a6ee684ae868642a224c18214412111089028c06044a038007e00a) a3bZ))
 (a3bU 0xb0ec4c0f068e0ca82b0d04ea8e82ca68224461530eca846209bf022a61d950c84137e0254c33aa190826d848a98675423104db089530ec8a6420721222a61d9148c40e424254c33aa1908176448a98675423102ec889370cea864029b0c226e19d508c05361824d43b22990826b2889a8764523104d6509405221140c02a404a038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x4e8ece0ca8aecb0c870c6aea6824622418034052210c0c08a4092061038007e00a) a3bZ)
 (a3bU 0x650367506574746246177819244132213509a78623514089f08552f0ca2684131920aa61d950c8417c2214dc3b0a29184cb3029a87654321074c485821403209110c08a4052038007e0a9) a3bZ)
 (a3bU 0x875045167706534862276471386413223150a987653421089f80352f0c46280abd1206a5da090c415a7a20cd43b118a823a13019a76821530481e483421241105090c04a2050838007e0a9) (a3bN a3bZ
 (a3bU 0xaf0c8106e0ca8e4cc84ece8626448262a12111210c0c02a2094060448838007e00a) a3bZ)))
 (a3bU 0xae08330ed09008a6c6acec250aec4a46426281730cea02864803042e619d4410c9006045cc33a80a191a9a10b986751043235341152ed0a826407fe142a5da1450c80ffc244d43b28a1181fb4909a8765412303f6911530eca486207e8c42a61d9508c40fd1844d43b2920981812909a876542130302511241102c02a088c048438007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x82f08e0ca8ca4eb06d0642aa64c4622818054091210c0c02a2091064038007e00a) a3bZ)
 (a3bU 0x816608357064526847514847265435221130a986754321096f091530ec8a6241189222a619d50c481f02244dc3b2a18814713089a876453210708511809405221140c02a404a038007e0a9) a3bZ)
 (a3bU 0x73566834654877431562483217124251300a98765432107a980552f0ca46820f4620ae59e14c4901e42214dc3b290a183443029b6875213406ee4854112210c0c02a1090854038007e0a9) (a3bN a3bZ
 (a3bU 0xeac08ca06eace8aa28eea30882642644c14112051090c0c02a4091062038007e00a) a3bZ))
 (a3bU 0xca2f06ce8ae0ca906c48e6d2490e2684422a1530eca86402ac300aa61d950c84158600cd3c31228981b08429a78624510336108352f0c824a60a8120aa5e1904940d50240d4c3b2a1908155442a98765432012aa883350ec28a460ab0c0a6a1d851480d56180cd43b2a19081b52429a87654320136a483441209110c08a4052038007e188) (a3bN (a3bN a3bZ
 (a3bU 0x10a6ca8e0ca68c4e8d067048842462e2a1241121090c02a089408a060438007e00a) a3bZ)
 (a3bU 0x17456787065437246856386752254313210a987654321090b80952cf0a8460320d112a61d950c841d598254bc32299083ab284a987654321061c489405241121090c02a2094038007e0a9) (a3bN a3bZ
 (a3bU 0x10ca2e8ca0ca86e6aea90e8284626442c12211050c0a4092088261050838007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLLLL : E19B.Tree :=
  a3bN a3bTLLLLL (a3bU 0x85024737065140473864356881735564716231209a67850214312982134cf0a40286253022699e148410c4a6024d33c2810a1893a109a67852014312741134cf0a4208624e812699e15084c0494284d33c2920980928489a678521430125089530eca486201bd442a61d9508c4037a8454c3b2a190806f5049a8765143200dc921350eca826401b92226a1d950c4803724254c3b292188090310a9876542310120611530eca86420240c126a1d94c8500471484d43b2918a008e2889a87652134011c509241102c028c048438007e2a7) a3bTLLLLR

set_option maxRecDepth 100000 in
private def a3bTLLLRL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc8e6b0ca048e8ceaecf0a4c246482a261241102c02a1092088862050438007e00a) a3bZ)
 (a3bU 0x602575873706545286682586742341214130a987654321091b80352d0e086a24d36106e619d014c49a6a20cdc3b128a183fc301ab7865241307f8503421241108c40a1092048438007e0a9) a3bZ)
 (a3bU 0xea690ce70ca4c8b086aca2c4e29122428460134f0c8026a4a9b04269e19040d49536044dbc3100a29ab4a109b78621045356941134f0ca824604aa14269e194508c09542454c3b2989202a7510a987651324054ea11530eca68420809142a61d950c8410122454c3b2a1188215250a987652431042a491241102c0290460450838007e188) (a3bN a3bZ
 (a3bU 0xca8ec2e0c84c6e290ce70c46842a462a1403205111088c04a2094064038007e00a) a3bZ))
 (a3bU 0xeb02e0ca8a86ed104ac8c30f30c4a68442261530cea860428d2812a619d50c8051a50154bb4299208232844a9768532140465085530eca486208c5412a61d94904c118a8154c3b291a081c5484a987652314038a905370eca4860263ca126e1d94900c4c79414d3b42a11881602449a7685421302c0485803211140c108a064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0ca0648f0cea2890ae82f0a8a426264c18054092111210c0c02a0894038007e00a) a3bZ)
 (a3bU 0x607654764918356314825758326325412100a9786523401904c0572f0ca682412e510aa61d95084c24d18154bc32a1098454282a96785412306a2485803421211141088a4092038007e0a9) a3bZ)
 (a3bU 0x368457765457862764635837241223141009a87652431082d805350ec84a602ef680aa619d4c8501dd42154bc32a18904154829a876543210598485221140c02a1088864051038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca8c0ea68ec7084ec4e884264622a14052211090c0c0290489064038007e00a) a3bZ)))
 (a3bU 0x8659437067541482597365437659743122132100ab68751403222f80956d0ea2860445f00aada1d450c808be00dcc3b2a18108fca04b98765432011f9405730eca864203f2806a61d914c84046c2254c3b22989008d842a987645310211b083530eca680423c5812a61d94d080478b0154c3b29a1080f1601b9876543210140889730eca8624028110ae61d950c40850220cdc3b2291881012849b876452130202505370ec8a4206404a06a61d9508c403e92254c3b2a109807d242a98765421030fa483211140a4092062038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x4a0ca4d0e8e2ca2f06eb064826c642a81805403211120c20a088c060438007e00a) a3bZ)
 (a3bU 0x745548764685765143812773852236113200a9876542130953205530eca824611bd20aa619d1448c253a214d43b2a10984a72829a8674521308de4858114091210c0c02a2064038007e0a9) a3bZ)
 (a3bU 0x8706534675406256178742341762113243509a8675342106fd805370cea48602df680aa619d5084c180c2154c3b2a190837a4829a8765432106f8505221140c02a088906104c038007e0a9) (a3bN a3bZ
 (a3bU 0xc0c68ea490cee86ceca6ea68a628442201803421209141084a109204c038007e00a) a3bZ))
 (a3bU 0xeb06c0ca808c5072e6e2cc50f08e26824246a1530eca68024a23012a61d94d04094460154c3b29a0091eaa04a98765341023d5405530eca8642079d112a61d950c480f3a2154c3b2a190813b304a987654312027660552f0ca864207fca12a5e1950c480ff94154c3b2a190818d244a987654312031a485241121082c02a1094038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x2ecc4ee0ca8ed106ad270a8ea468682241803405241108c08a2094061038007e00a) a3bZ)
 (a3bU 0x4073651a9287556653475124375326114200ab876542310909805750cea8642121280aa5a1cc950423948154bb422918848f882a978654231091f084c02a109208c06085404a038007e0a9) a3bZ)
 (a3bU 0x74385676510654267863478621122433150b98764523018ab805730eca84602c0e80a6a1d91448c1c6c2154c3b2289904604829a87654312071c485241120c02a108c062050838007e0a9) (a3bN a3bZ
 (a3bU 0x10ca8c8e0ca68cea702d02ce24626a44812411110a0c02a049088c062038007e00a) a3bZ))))
 (a3bU 0x7562485684378065431657876379381231122409a78645132020581134f0c8a624040b01269e1914c8408160154c3b2a0990102a08a9876543120205409530eca8642040a80aa61d950c8404c42454c3b2a1188098844a987654213013108552f0ca864203f1222a5e19508c407e24254bc32a10980fc482a98765432100b4891530eca84620169112a61d95084c02d2214d43b2299080fc3089a8764523101f8609350ec8a42603f0c0a69e1914c8402d1244d3c322918805a2449a7864521300b4485221140c02a4052038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10e0ca86ea50caecacaea6cf02484626281241102c02a109088a062050438007e00a) a3bZ)
 (a3bU 0x35760654698358673274864827421213150a9876543210939405530cea6824116e10ae61d948d041a3a214dc3b289a10343302b97865342105ce505803211108c08a209404c038007e0a9) a3bZ)
 (a3bU 0x870653405324865716378621473211463250ab867235410601805750ce468a20c0280aa619d4c49017fc2154c3b2a19082d04829a8765423105a0505241120c02a1088860849038007e0a9) (a3bN a3bZ
 (a3bU 0xaf064c8c8d0e6e4ac6ea6c8826a422401221140c02a049208886104c038007e00a) a3bZ))
 (a3bU 0xce8650eca8e8730aa86d02c8ac4302a24640172f0c4802a699b022e5e1890414d336025cbc31200a996fa08b97862410532df40952cf084a260692122a59e10854c0d242254c3b2918a0265508a98765213404caa09530eca6482083ca22a61d94d08410794254c3b299208145248a987653421028a489241102c0292088460438007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8ee8ce0ca8c4e8906cd0846a6424622a18054091210c0c02a4091062038007e00a) a3bZ)
 (a3bU 0x703984254834765546341821679151263200ab78625340198580556f0c4a680330280a69e190c49416ec2154c3b2a18904074429a8765431207f6485241102c02a1092062050838007e0a9) a3bZ)
 (a3bU 0x85466475706543486262743748312213150a968754320188780552d0ea86402d9280aa5da15084c1a52214d433aa09902d5302a97865432107d65052031210c0c02a1094048838007e0a9) (a3bN a3bZ
 (a3bU 0xec40ca80d0e8ace8e6c86f0a68a2462241403205141088c04a4092061038007e00a) a3bZ)))
 (a3bU 0xec7308a0ca680f04ace470e2d082ce242846a1530ec86a04279b012a61d90d4804f360154c3b29a0901dba04a98765342103b7405530cea64820526112a619d4c8500a4c2154c3b2a19081e2484a98765431203c4905350eca8642065ca126a1d950c480cb9414d43b2a19081282449a876543120250485221140c02a4089061038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10c48cee08ca6e30870cd024ea8262644a18052111410a0c02a4090862038007e00a) a3bZ)
 (a3bU 0x617706543068243688641787432354221150a9867513420969085730cea684211a580ae61d95084c1c4a4154c3b289218355282a986751243084a485803409221140a1088864038007e0a9) a3bZ)
 (a3bU 0x738650645806452761614748276142231350a978645312078380952f0c8a4620da2112e61d9148c05dfa824dbc3229900bbe284ba678453210618489405221140c0292089064038007e0a9) (a3bN a3bZ
 (a3bU 0x6ea4ca80b0ce6ce4e30e62c2c828644a1221141090c02a4090888460838007e00a) a3bZ))
 (a3bU 0xca80caf04e10ca6a2ceb048d0e82a62842461530eca84620a5e212a61d95084c14bc414d433a9a010a816049a867534201502c05730eca468209f9412e61d948c5013f2815cc33aa1188130444b9867542130260885350eca68420998a126a1d94d0481331414dc33a921882102449b8675241304204858214032110c094062038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xcaeb08c08aca6ee48a4f06846822642c1803409241110a089206044c038007e00a) a3bZ)
 (a3bU 0x85646556472a39471625375716213134200a97865432018f7805730eca682051ea80aa619d50c841a518154b43aa190840d282a97685423105dc485241121082c02a1094088838007e0a9) (a3bN a3bZ
 (a3bU 0x108acec6a0ca870e8e6aae8664228442c12211050c0a1092088264050838007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLLLRR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xb080ca0f06c82ce6308448ec24c64862a1803221141084c04a4091048838007e00a) a3bZ)
 (a3bU 0x705360654568736752368735872421231140a987654321092f803530cea02684d6e106e61d84d41097a240d5c3b228901b99281ab8674512036b0483409211120c20a088c060438007e0a9) a3bZ)
 (a3bU 0xec4a69126eca0a8c30e930e28c6ce224864a156ed08624a0a8f022adda10c854151e0255bb42189282c1a08ab76843215058340934ed06482a0a7e42269da0c851414fc824d33c1920a81658889a6783214502cb109530eca86420981222a61d9508c41302424d43b2a19082352889a87654231046a509084c02a048c06404a038007e188) (a3bN a3bZ
 (a3bU 0xcc0e8406aed0c9082e430c8ea8264264a1821441205111088c02a4062038007e00a) a3bZ))
 (a3bU 0x60f0a4caf30c828d0ec8a4ca86ce6a28246401370eca864028fb00a6e1d950c8411f600dcb3c1a9200933a02b967835241026740352d0ea8426092220aa5a1d50840d24440d4bb429a100933602a9768534210266c03730ce8a246092140ae619d14480d24280cdbb42a10982012429b7685421034024832110c09088a062054038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc8e0cac0e68aed0a48f08e4a6a42482261803409211120c20a088c060438007e00a) a3bZ)
 (a3bU 0x6680713507835456273716826534235121409a8765243018dac05530eca842611cd40aa619d5048c1792214d3c32a09184b42829a86754123070c4858214032091110c094062038007e0a9) a3bZ)
 (a3bU 0x5036827073676546755836687541424131209a876524310731805350ec84a6030a280a6a19d4c8501bc42154c3b2a18902d94429a78654321084c505221140c02a1090864049038007e0a9) (a3bN a3bZ
 (a3bU 0xceae0c6a0ca8e2cce850426e24864862a1803405209120a208c064051038007e00a) a3bZ)))
 (a3bU 0xb0d28e2090e4ceca68ca86ac2e8ea44626420136d0ea864024b300a6da1d50c84096600dcc339a9200964a02b98673524102c940352ed0a8624062a10aa5da150c408c5420d4c3b29a100964602a98765342102c8c0372f0c8a264062920ae5e19144c08c5240cdc3b2a10981b83029b876542103370603211140a088a05204c038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xac270eca0ec90c2e4d0e84648486262a1241120c02a0891088462054038007e00a) a3bZ)
 (a3bU 0x856056747065346825465782476342121130a987654320196340552f0ca8426129920aa61d95084c21d2214d43b2990a03593029a7865241306c8485803241111088c08a2054038007e0a9) a3bZ)
 (a3bU 0x476076547612386351546338572352121400a9786451230699083530eca86420e91806e61d80d1449d0a80d4bc3129820b99281a987654320166248382144121110894088462038007e0a9) (a3bN a3bZ
 (a3bU 0xce8e08c60ca8ce664ecf06a446a22a4281821441203110a089406044a038007e00a) a3bZ))
 (a3bU 0xe0a8c40ad00c6eb0c865086cf284e6642822a1530ce648a206ca412a619cc90540d94814d34391a2881b28849a68723415036510574f0c4a8620979212e9e189504c12f2415cbb412298825b444b97682451304b6885570eca48620978c12ae1d94904c12f1814db3c21298825b2449b6784251304b6485821441090c02a4052038007e188) (a3bN (a3bN a3bZ
 (a3bU 0x1006e8caca4ce2aecd08ee8c24282646a01241120c02a1094088460849038007e00a) a3bZ)
 (a3bU 0x681706546037565844812787245342521130a97685423108db089730cea648031a5412a61d9508c41c52424d43b299200c1a2849a768542310628489805411221140c0289064038007e0a9) (a3bN a3bZ
 (a3bU 0xcace8864f0c6b0ce6b0a84e6842a42201803205141088c04a1092064038007e00a) a3bZ))))
 (a3bU 0x8536476817537065435428965747162812241309a7865021431a982134f0ca4028635302269e1948410c6a6024d3c32810a18d5a109a7865201431ab41134f0ca42086356812a59e15084c04ec2854b3c29209809d848a967852143013b08934f0ca2864027944269e19504c804f2844d3c32a189009e5049a7865143201b092134f0ca8264036122269e1950c4806c24254bc328a1900ce310a978654132019c61152f0ca86240338c12a5e19450c804812854bc32a0990090248a9786543120120489203140c028c050438007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10c4acae08ca6e2d06c8ce2482626484a12111410a0c02a4090888462038007e00a) a3bZ)
 (a3bU 0x502638974674756185685137645114233200ba76842503194380974ed086a042ee2812a619c84d5021248254b3c109a282e08849a78654321083a509084c02a409108a06104c038007e0a9) a3bZ)
 (a3bU 0x5068742074675462648683783743131221509b876504321679821350eca08426b4e842a5da1508c419cc2854c3b29218833b490a9876534210674621241102c02a0889054048438007e0a9) (a3bN a3bZ
 (a3bU 0xf00a86c04cac6e6caace64ec2486242a81241102c029048a060450849038007e00a) a3bZ))
 (a3bU 0xe06ac0ca8ce930a470e2528c66c2f0824264a1530eca862409df012a61d950c8413be0154c3b2a18901efa04a98765432103df405530eca864207b9112a61d950c480f722154c3b2a1908159304a98765431202b260552f0c8a6420564a12a5e1914c480ac94154c3b2a19081d1244a98765431203a2485241121090c02a2094038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x40c6e8e0ca82d0aae29084aea68c2244618094052211110c0c02a4052038007e00a) a3bZ)
 (a3bU 0x65057467638467248165197284314221530a98765423107c3089530eca84603345212a61d9508c06382224d43b2a11884ca2849a876542310930489805403211140c10a2064038007e0a9) a3bZ)
 (a3bU 0x8647507265447832647257665431323151009b867541230761803730ec8a4260ec2806a61d88550c17d300dcc33aa0118be94419b8764520317d2503205111088a209406404a038007e0a9) (a3bN a3bZ
 (a3bU 0xa4d06ee0ca8e2ab0c9042ae6c282844614052111210c0c02a2094060838007e00a) a3bZ)))
 (a3bU 0xa04cee0ca88d30e7064ce4c7070e84682422a1530eca8640287a80aa61d950c8410f500d4bc32118a81b0882a9786423105361103530ce82a46086140aa619d05480d0c280d4c338a99201b5442a986715320436a883370ec842a60554a0a6e1d908540caa940cd4338a12982082429a867142503410483821209090c0894062038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc8ca4eca930ec630c288ae62a64684201421241109090c40a2090288438007e00a) a3bZ)
 (a3bU 0x367065706984251862537675138451213240a987654312090b40952ed0a86403211112a61d950c841d618254bc32299083ac284a98765432108d4489805241121090c02a2094038007e0a9) a3bZ)
 (a3bU 0x802465677064356183756478641153243120a98765432107c140952f0ca84620f7e212e5e1914c841e6a224dc3b229900b98304ab6784523106524898052210c0c02a4091052038007e0a9) (a3bN a3bZ
 (a3bU 0xc4e0c6a0ca88e6486aee6a886a24224c180540324112094088861048438007e00a) a3bZ))
 (a3bU 0xa0e7002cae0eca8c8ea8ce5112a4c884264261530eca48620abe212a61d94904c157c414d43b21298821f8449a87642513043f085730ec6a8420a71212e61d8d504814e2415cc33a992081b2444b9867532140364885570ec8a4602af4c12ae1d91480c55e98155c3b22918097c244ab8764520312f8485811403220c20a4051038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xce60ca070ae882e8e6ae30a88a242644c1811241109084c02a2094061038007e00a) a3bZ)
 (a3bU 0x8476507654361827641573446523212153009b86745213064d803730ec6a2480e428066a19d48d041bc300d4c33aa1900bf54419b8764530217ce503211141088a209046404a038007e0a9) (a3bN a3bZ
 (a3bU 0xb0ec80ec46e8caea4caec8ae62486224012211050c0a4090888261052038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLLLR : E19B.Tree :=
  a3bN a3bTLLLRL (a3bU 0x7854366539417806548317578626275921231409b68750214317182136d0ea402862e30226da1d48410c5c6024d3c328109a0c6a109a78652013418d41134f0ca4206831a812699e15084c05ec284d33c2920980bd8489a67852143017b089530eca486201e1442a61d9508c403c28454c3b2a1908078504a98765243100e6921530eca846201cd222a61d950c84039a4254c3b29218804e450a987654231009c891530eca86420139112a61d9490c406298854c3b2a11880c5308a987654321018a609241102c0254048438007e2a7) a3bTLLLRR

set_option maxRecDepth 100000 in
private def a3bTLLL : E19B.Tree :=
  a3bN a3bTLLLL (a3bU 0x10ae4c872290ecace86b26508f2ca650a84c24620152cf00642a80a3082a59e0c085501460854b3c1900aa028c08a967832105405180952cf06420a811a882a59e08c41502350854b3c10982a046a08a967821035408d409350cea6428002e4826a19cd4850005c884d4339928a000b9089a86732154001720934d0ea8642009a28269a1d14c840134484d343a1a9080268889a68743251004d10934f0c4a86200ed48269e19490c401da884d3c32a118803b5089a786543210076a09350ec4a86200d52826a1d9490c401aa484d43b2a11880354889a87654321006a909350eca86420064c826a1d914c8400c9884d43b21a9080193089a876432510032609530ec4a8620120982a61d9490c402412854c3b2a1188048248a9876543210090489082c0288450438007e406) a3bTLLLR

set_option maxRecDepth 100000 in
private def a3bTLLRLL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcae0a4d0c48ace50e6e46ca8642622a81821441203090a0494060852038007e00a) a3bZ)
 (a3bU 0x306587256787465325662772348412143100ba78650134272982156f0ca02864fea842a5e19504c818c42854c3b2a118833b450a9876534210808621241102c02a0891054048438007e0a9) a3bZ)
 (a3bU 0xa0c500c86f00b08cd0a8ec2b230e8626842641530eca86240ae7012a61d950c8415ce0154c3b2a11881c0844a987654213038108552f0ca84620a99212a5e195084c15324154c3b2a1908174444a98765431202e8885370eca64820b00c126e1d94c8501601814d43b2a190824b2449a876543120496485403221110c10a4054038007e188) (a3bN a3bZ
 (a3bU 0xe0ca80c84aec2e68e2b0e6846422a684c14052090c0c02a4092062051038007e00a) a3bZ))
 (a3bU 0xe0ca8ad30868730ce4a4cee86aa90c6422420156ed042a6088bf00aadda0854d0117e00dcc33a9a10093fa02b986753421027f40352ed0a8460270980aa5da1508c40e1300d4b43aa091822e482a968754120345c903530eca84620600c0aa61d9508c04c0180d4bb42a11881b8242a9768542301370483221141088a4089052038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x268f0e0ca8686ecd04aa4864a8e246c214032091210c0c04a109408a038007e00a) a3bZ)
 (a3bU 0x35694827567589716358132645112434200ba7685320418eb80974ed0a46082f4e812a5da0c851424948254b3c190a282d7884a9786543210928509084c02a109048c06404a038007e0a9) a3bZ)
 (a3bU 0x7648506845254873654354742763211321009b8763512405a5803730cea62840df2806a619d50c8416b300dcbc32a0109bf64819b7685421037e8483221141090a088c060452038007e0a9) (a3bN a3bZ
 (a3bU 0x102a0ca0ae6c8aec50af04e68468c2864218052091110c0c02a4092062038007e00a) a3bZ)))
 (a3bU 0x7065406543803548761675728569873212311240a9876543102243811530eca82604487012a61d95040c890e0154c3b29a1080c1848a9876532410183089530eca6428030610ae61d950c4087fa445cc3b2a09810ff484b98765410321fe905730cea684202e1122e619d4c90405c2225cc33a990a00b84429a87653421023c611350eca64820478c126a1d94c85008f1814d3c329a1080fb2889a7865324101f650934f0ca642803eca0a6a1d94d0840439244d43b2992080872449a87653214010e485403221140c20a4038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10ca0d0e0ca870ca4e6caa4ec8246462281803221141084c04a4089050838007e00a) a3bZ)
 (a3bU 0x627057843704654676183587416154321320a9876543210951805530eca642810f120aa619d4c8502322214d43b2990a048b2829a867532140892485403211141088c08a2064038007e0a9) a3bZ)
 (a3bU 0x76451657578466237652483456312243100a98765243106e980552f0ca64820dbe20ae59e144c901b22215cc3b291a08345302a967852134063e4854212110c0c02a2094050838007e0a9) (a3bN a3bZ
 (a3bU 0xe0ca80ca6e828af0e4304c8a642428ca614212090c0c02a1092060454038007e00a) a3bZ))
 (a3bU 0xe0c6a0ca808f0ac642ec6d04e70c82284462a1530eca86402a1700aa61d950c84142e00d4bc32189281eb882a97864312053d710372ed06842a07ad10ae5da0d08414f5a20d4c3b2a1908216302a987654320142c603730ec62a480554a0ae61d8c54810aa940d4c338992a0155242a98671325042aa4834092110a0c10a0894038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x6eac0caace84eaea330428e42828664c1803211140c04a2090864052038007e00a) a3bZ)
 (a3bU 0x2056781439a7665724674256813413531200ab7864532108fb805750eca846211f680a69a1d4c90420ec8154c339aa10841d882a9876543210921084c02a089208c06405104a038007e0a9) a3bZ)
 (a3bU 0x817460487065342678856368725532213140a978645321078340952f0c8a462117a112e61d9508c422ea824dbc32a1900c16284ab768542310618489805221140c0292089064038007e0a9) (a3bN a3bZ
 (a3bU 0xcaaecad024eac28ce7068e48642642801803211105088c04a2094064038007e00a) a3bZ))))
 (a3bU 0x7062945385386576284715487136826431124300b98674132501cd821730ce8624a039b022e619d0c8540736025d43b2819208b0a10ba876530241161411750eca640822c2812a619cd0854033c8854c339920a8067908a98673214500cf20952d0e6842a0132242a5a1cc905402644454b43990a2804c8849a7863254101d28a134f0c6a48203a512269e18d5084074a2254c3b2a19080dd290a98765342101ba511530eca64820374a12a5e18c950405a12854bc31a92080b4248a9786354210168489084c02a0494064038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeca08e6ac6e4248ca870e62a2864c4a2018034092050c0a0892064051038007e00a) a3bZ)
 (a3bU 0x56194827650763542868345546343211270ba76852130488380574ed0a42806eaa80aa619d048d41fdc814d343a109a83338829a78654123081c505082c02a409108a06084c038007e0a9) a3bZ)
 (a3bU 0xca0a84ed10ace68a6ee7228f30246628424c1530cea84620a2e112a619d5084c145c214d43b29a010abe6049a87653420157cc05530eca48620acd212a61d94904c159a4154c3b292188251444a98765241304a2885350eca68420ad0a126a1d94d04815a1414d43b29a10822a2449a876534120454485821403211140a4062038007e188) (a3bN a3bZ
 (a3bU 0xe0ca80ca80ce48ec6c4ee8c646262428a14032090a0c049108c064052038007e00a) a3bZ))
 (a3bU 0xc0a70e8528eb0ea8c846d0d08a6cea2624240174d0e0248a6937082e9a1c40914d26e085d343809a29144a20ba687103452289421350cea846204da4826a19d148c409b48854b43a8a1902268a0a968715432044d12152f0c8264a0971182a5e1850c9412e22854bc312298820b320a9786425310416621082c02a0491050848438007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeb04c0ca80cae4a4ea6506e862846282c1405211140c02a208c060852038007e00a) a3bZ)
 (a3bU 0x67140657564386752864498723235143210a98765432109a5409530ec8a6402f02112e61d914c8061ea224dc3b2a11884c9284a987654231077a489803211120c04a2094064038007e0a9) a3bZ)
 (a3bU 0x34761865769584536426137825252431100b987653421087b805730eca48602f6a80aa61d95084c1b3c2154bc32a18903fd282a9876543120598485221140c02a4091088861038007e0a9) (a3bN a3bZ
 (a3bU 0x10caaece0c8a70af0c4ae470c8462462281803241105088c04a2094061038007e00a) a3bZ)))
 (a3bU 0xc0e290aa8f0870caea2ce8e4c4ca904646220172f0ca02486787042e5e1944090cf0e045cbc32809a112fa10b978651034225f411530cea82640636142a619d450c80c6c244d43b28a1181de4909a8765412303bc911530eca4862066cc42a61d9508c40cd9844d43b29a0901812509a876543120302491241102c02a088c050438007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x80cb306e4ecac264ee28cca822a4686401084c02a049108c06105084a038007e00a) a3bZ)
 (a3bU 0x804655717065341586572482467321246130a98765432108c540952ed08a462116a112e5da1508c41e6a224dc3b2a1900b033049b7865423016fc509805241120c02a209104c038007e0a9) a3bZ)
 (a3bU 0x76436573478567162624518357152243100a987654321077340952f0ca84602ee2212e5da150c805b62225cc3b2299083b23049b6785423105f64898032210c0c04a4092051038007e0a9) (a3bN a3bZ
 (a3bU 0x108eacae0c8a68ed0c46e4c842646822a1241121090c02a2094088860438007e00a) a3bZ))
 (a3bU 0xcaa108ce6c0f028a2cef048aea84c4682246134f0ca86420a5e21269e1950c4814bc4154c33a9a0109d7604a98675342013aec05530cea4862099d412a619d4904c133a8154c33a9218814e444a986752413029c88534f0ca64820780a1269e194c8500f01414dbb4291a081902449b7685231403204858034212110c092064038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xec6aca4e0ca82ceec4f028682426846a12211110c0c02a0894060452038007e00a) a3bZ)
 (a3bU 0x56834765619478568752478235212134300b98765342108ed805730eca4860319a80aa619d5084c175c2154bc32a189041f282a98765431205c2485241120c02a0894089061038007e0a9) (a3bN a3bZ
 (a3bU 0xc0eb06e0ac8ec5062aca42d082a4642681841403209111084c04a2064038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLLRLR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x4d0a6eca0eca4ce8ece487082864226a1241102c02a109088a060454038007e00a) a3bZ)
 (a3bU 0x206743895567865745252487436141331200ab68720345188982156d0e604a82e068426a19c904d41694884d3439209a83418909a8762435109288a1084c02a4090860451048838007e0a9) a3bZ)
 (a3bU 0x8ceb525026ca0e6c62f2ca910e86c4862a241750eca862047c3012ea1d950c048f86015d43b2a1810a77a04ba8765432014ef40552d0e8a624088a412a5a1d14c8411148154c33aa1890222884a986754321044510534f0ca8426077611269e19508c40eec2154bb42299082c7244a976845312058e484c02a4092089062054038007e188) (a3bN a3bZ
 (a3bU 0xce40ca070a8ecaf02ca30e4c826a2644818112051090c0c02a2094061038007e00a) a3bZ))
 (a3bU 0x1006e80c90ee08a4cec6b0c2a6f062424a64281530eca86042916812a61d950c80522d0154c33aa1188244904a986754213048920552f0ca468208ed212a5e1948c5011da415cc33aa1180a40444b986754203148088534f0ca648207f8a1269e194c8500ff1414dbb42992081a92449b7685321403524858031110c0c10a2064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc68d0e0ca870c48e6c46cf0a4826242a1803405209110c08a209404c038007e00a) a3bZ)
 (a3bU 0x606725836478527324543782365435211100a98765432108a0c0352f0ca82407149206a61d914840da6220cd43b229081c523019a786541203698483821441211109084a4052038007e0a9) a3bZ)
 (a3bU 0x507469283074665325953785347131241260ab68753402183180956ed0a62048bca8126a19d0c9441974824d343a09a90349884a9786312450838889082c02a2094064051048438007e0a9) (a3bN a3bZ
 (a3bU 0xe0ca80ac4ce4ae506ec6f08464268228a1221141090c02a4090860452038007e00a) a3bZ)))
 (a3bU 0x702ec0f30c8e0c8a4b0e8c6b09046c84a24621530cea680245e7012a619d4d0408bce0154c33a9a009178a04a98675341022f1405530eca846205b5212a61d95084c0b6a4154c33aa1188171444a98675421302e2885350eca84620504a126a1d95084c0a09414d433aa11881582449a8675421302b04852031210c0c02a1064038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce0ca80b046c6ceca6f0c4e668a4242281841421209103084a2091064038007e00a) a3bZ)
 (a3bU 0x837560817046357568563276281421235140a986754312095f409530ce8a4602dca112e61d950c80656a4254c3b2a1188421284b9867452310764489803221140c04a408a061038007e0a9) a3bZ)
 (a3bU 0x603548757832675367484566745124123100ba68750314273d82156d0ea08264e76842a59e150c8419f42854c3b29a10833b510a987653421065a621241102c0290889054048438007e0a9) (a3bN a3bZ
 (a3bU 0xc108e6e90c6aec48ca704ea86424a22801221141082c02a1090860451038007e00a) a3bZ))
 (a3bU 0x100ca648f2e48a8acee30a50e2886ca226c640174cf0406a82943082e99e008d505286085d33c011aa0a42a20ba67820354148542134ed08246a04ce48269da0508d4099c884d343a091a819a8a09a68714235033512152f0c846a20a39182a5e1890d4414722854bc321a90828d320a978634521051a621084c02a0890451048838007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xca2ce06f086cece6524f08c6482a482a1803405209120c08a1094064038007e00a) a3bZ)
 (a3bU 0xe0ca80ac0ca88a2ee26aae8626468442c1803241110c109408846084a038007e00a) a3bZ)
 (a3bU 0x51846757065432586715458627324612130a987654301261f083530ec8a64031ad806e5e1950804e35220dcc3b2a1881300301b9786453102600503805409241120a2094049038007e0a9) (a3bN a3bZ
 (a3bU 0x104c8d0e0ca86c2f0c870e2c4a8262644a18052411110a0c02a0894062038007e00a) a3bZ))))
 (a3bU 0x7843164568923706542768347683475952132109b68752103417d82136d0ea240682fb0226da1d4408d05f6024d3c32810a191ca109a78652014323941134f0ca42086472812699e15084c034c284d33c2920980698489a6785214300d3089530eca48620279442a61d9508c404f28454c3b2a190809e504a98765243101bc921530eca84620379222a61d950c8406f24254c3b29218806e450a98765423100dc891530eca864201b9112a61d9490c408d18854c3b2a118811a308a9876543210234609241102c025044c038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeca0ca8c0ea890e62ec86e2c62482464a14052111090c0c02a409204a038007e00a) a3bZ)
 (a3bU 0x851706534054764725265884671364221130a987654321094180552f0ca48260f3920aa619d4904c1762214d43b2918a03b53029a76853214083c4854032211090c0c08a1054038007e0a9) a3bZ)
 (a3bU 0x870653406450564617553677516211322340a968743520164980552d0e84a602c8e80a699e15084c19042154bc32a19083224829a876543210642605241120c02a108885104c038007e0a9) (a3bN a3bZ
 (a3bU 0xf00ca860c428ca8e6a2e4a8e24a86462c1241102c029208906045084a038007e00a) a3bZ))
 (a3bU 0x6d04aeeca8a912ec4c30c86ab22e682264401730eca682049cf012e61d94d004939e015cc3b29a010976a04b98765342012ed40552ed0a648206f2112a5da14c8500de42154bc32a1908271484a97865431204e2905350eca86420838c126a1d950c481071814d3c32a19081502449a7865431202a0485241120c02a108c051038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x6aaf0e08caaed0a2c42f048248c6482618034212090c0c40a1092060438007e00a) a3bZ)
 (a3bU 0x65057366175845672875987623421321340a9876523410883085530eca8640331180ae61d9508c417ba2154c3b2a18904c02829a876513240736485809403221140a4091060838007e0a9) a3bZ)
 (a3bU 0x586740656087438527745657462312241130a98765432105f140352cf062408b03e106e5e1850d40a29240dcc3b02a118bfc301b9867341520660483821209110c08a4088452038007e0a9) (a3bN a3bZ
 (a3bU 0xe086c0ca8ace2ea8e430e46824a46286c1405221140c02a408a060851038007e00a) a3bZ)))
 (a3bU 0x10e06a4ced286a0a8cd0a86ed090e6a2842624134f0ca0246886b04269e194408d10d6044d3c3280992219a109a78651032443341134d0ea8246050614269a1d4508c0a0c2454c3b292188203510a9876542310406a11530eca6842054d142a61d950c840a9a2454c3b2921881b4310a9876542310368611241102c0290854048438007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0a2cec70a8e8cae24850e8c846a2462018214032051090c0a1094062038007e00a) a3bZ)
 (a3bU 0x764056713684577126654383472325142100a9786543012971103530eca86420f81806e619d50c04a2ca20cdc3b2a1809428301ba6785430126f64838054092210c0a4091052038007e0a9) a3bZ)
 (a3bU 0x706530645025761978861774856124321430a98765432017b980552ed0a42680f2610ae61d950c481eca814dbc32a1188396282ba78652143063c485403221110c1094088864038007e0a9) (a3bN a3bZ
 (a3bU 0xca0ca0cea8c6e88e4ce508686424262a18094052210c0c02a1094050838007e00a) a3bZ))
 (a3bU 0xeac70ac8e6a90eca506c28f25062c28442601530eca86240adf012a61d950c8415be0154c3b2a1188178844a98765421302f1085730eca64820a91212e61d94c8501522415cc33a992081da444b98675321403b4885350eca68420ab8a126a1d94d0481571414d43b29a1082192449a876534120432485403211140c10a2064038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xec40ca806eca48eea488b04e8a624622c1411203109084c02a1094062038007e00a) a3bZ)
 (a3bU 0x765065440275687816673418673321413250a978654321090f805530cea824611e910aa61d9448d01b798154bc32909a0312282a98765421308144854092211110c0c02a4090838007e0a9) (a3bN a3bZ
 (a3bU 0x10c84eca60ca86ea86eae86462a48224c12211050c0a0892088261054038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLLRL : E19B.Tree :=
  a3bN a3bTLLRLL (a3bU 0x54087630684175293876964165349438521321709b76831205416980936ed0624a082d300a6dda0c495005a600dcc3b29a0108b3a04b9876534201167405730eca684202ce806a5e1950c8405944254bc32a18900b2882a9786543102165103530cea86042149812a619d50c8042930154c33aa1908052601b978645321014a88972f0c8a624029510ae5e1914c40852a20cdc3b2299080723049b8764531200e4605370ec8a62041c8c06e99e150c840369225d33c2a189006d242ba6785431020da4832210c0a4091052038007e2a7) a3bTLLRLR

set_option maxRecDepth 100000 in
private def a3bTLLRRL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc8e0ca0f086a4ceacb08e84c624a4822618112211090c0c02a4090449038007e00a) a3bZ)
 (a3bU 0x506394287027665328727687634131441250ab786102453817821570ce6042a8d9a8426a19cd504819a4884d3438a91a03388909a87614325081c8a1082c02a4090461050848438007e0a9) a3bZ)
 (a3bU 0xeb06c0ca80eca630cae50ac6f2704282446281530eca86402b1300aa61d950c84162600d4bc30922981eb842a97861245033d708372f0c42a8607ad10ae5e1885500cf5a20d4c3b192a082ad302a987632540155a60352f0ca86420a80a0aa5e1950c80550140d4c3b2a1908208242a9876543201410483421241108c40a2091038007e188) (a3bN a3bZ
 (a3bU 0xeac486ce0ca8ea8624ef02a28624a64c12111210c0c02a089406044a038007e00a) a3bZ))
 (a3bU 0xe70a8ca8e300ca86ec4b06cf0a4e22446c281730ec8a60428e3012e61d914c8051c6015cc3b229881162a04b98764530122c540552ed08a462063a112a5da11484c0c742154bc3229188236484a978645213046c905530ec8a46208b4c12a61d91484c11698154c3b22918815c244a98764521302b8485221140c02a408a051038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x106c8ece08ca64ce870cd06e4a8424622a1803209141084c04a4092061038007e00a) a3bZ)
 (a3bU 0x6047685153687473586327842163241521009a8765243017c4c05530eca842612b120aa619d5048c220a214d43b2a109849d2829a86754123092a4858214032091110c0a4062038007e0a9) a3bZ)
 (a3bU 0x205861776587645165326582346343412100b98765012345c5821370eca0426904a8426a19d5048c1954284d43b28992033a4509a876521340826521241102c02a1094060848438007e0a9) (a3bN a3bZ
 (a3bU 0xe6ca6cae0ca8ec4e64c8ed082442862a12031210c0c02a0491064048838007e00a) a3bZ)))
 (a3bU 0x608721a493573284765214615639653181543200ab876541320223811570eca86240447012ae1d950c84088e015d3c32a0990111a08ba78654312022340974f0ca8642044680a69a1d504c8087c844d343aa189010f9049a68754321021f205530cea8264043e222a619d50c48087c4254c33aa190810f882a98765413201d9091530eca862403b2112a61d950c8407642154bc32a1908113448a978654231022688952f0ca8426044d10a6a1d950c840899244d43b2a11881132449a876542130226484c02a2094064052038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x1084ec8e08ca6ecb0a2cb0246a26c2644818052111410a0c02a2090864038007e00a) a3bZ)
 (a3bU 0x57467655378466534367264827321241100a98765432107b940552ed0a4268116e10ae61d94d048255a815cbc32a1188406282ba78652143063a485803221110c1094088864038007e0a9) a3bZ)
 (a3bU 0x65805920753465763765161584124343120a9768543012703083530eca86420e11806e61d950c049c1a80d4bc32a1081b7d281ab6874521036f64838054092411209108c062038007e0a9) (a3bN a3bZ
 (a3bU 0x10a8ce8e0ca86cea50cae46c462462a2812411030a0c02a1094088860438007e00a) a3bZ))
 (a3bU 0x8ad2702ecacb2e510468ee6830ca64624820174ed0a46028a2f012e9da148c41145e015d3b429a00917aa04ba7685341022f5405350ce462a808a64126a19c8c514114c814d34389a2902158849a68713425042b105530eca86420970c12a61d950c4812e18154bc32a1908223284a9786543120446505082c02a109408a04c038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xceaaece8cb0a6cc24a522f062648486201803409211120c20a0894060438007e00a) a3bZ)
 (a3bU 0x10e0ca86ea0c8ac2e6ec82e8c42284664a1241120c02a1090888460849038007e00a) a3bZ)
 (a3bU 0x407298365378665158316477546112543200ab6785203418b581156cf08604a2c1a8226a19cc90541be4844d3439920a82d18889a7863245108c6891084c02a2094064050448838007e0a9) (a3bN a3bZ
 (a3bU 0x108acc8e0ca68b0e30c64c2a24626ae4812111410a0c02a049088c062038007e00a) a3bZ))))
 (a3bU 0x7025368065467489325917248369786134113250a9876540321223811530eca86042447012a61d950c80488e0154c3b229881110a08a9876451302221409530ec8a206444280aa61d950c8405bc2454c3b2a11880b7844a987654213016f085530eca864201a1122a61d9508c403422254c3b2a1098068442a98764532101e4611530ec8a46203c8c12a61d91484c07918154bc32a19080f2288a97865423101e450952f0ca842603c8a0aa61d950c8402f92454c3b2a118805f244a98765421300be485241120c02a2094038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8aee0c4a0ca82e686ce4e30c26c48642a1803405211140a048c060852038007e00a) a3bZ)
 (a3bU 0x65607510428754726746381637431232150a978652341093b105530eca86402f5580ae619d50c48218a2155c3b289a1049b3029b6875241305b44858034092210c0a1090854038007e0a9) a3bZ)
 (a3bU 0x706520645064753617147647832143321250a987654320161580552cf0a62840bb210ae61d94c490184a814dbc32921882e22829a7865234105a6485403211140c1092088864038007e0a9) (a3bN a3bZ
 (a3bU 0xe0ca40ca8c4ae8ec506e4c6e68264228a12411030a0c02a089106044c038007e00a) a3bZ))
 (a3bU 0xc0f0408a6f0e0ca82eca708ad02c6e28a42641530eca862409a7012a61d950c84134e0154bc3299208268884a97865321404d1105730cea48620741412e619d4904c0e82815cbb4291a0816f444b97685231402de88536f0ca64820538a126de194c8500a71414d3b42992082102449a768532140420485403221090c1094064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc06ec8ac90e6ca864ceb0e84a468242201803421209141084a1092064038007e00a) a3bZ)
 (a3bU 0x15670657648536744826843792423231150a987654321098d403530eca04862e86106e61d854c90229220dcc3b1a8120cc8281ba876351024732483805211120c20a0894060438007e0a9) a3bZ)
 (a3bU 0x84566547704653684846238247231231150a9876524301893805530eca4860312280aa61d95084c206a214d3c32a09182e4282a98765431207d64852211030c0c02a4091060838007e0a9) (a3bN a3bZ
 (a3bU 0xaea68ee0ca8e2ab0c8f028c68242c4461405241121090c02a2094060838007e00a) a3bZ)))
 (a3bU 0xc27128ae04f0c8aeb07092ecd2a6868a42421530eca864027d700aa61d950c840fae00d4bc32990a01eb482a97865321043d690352ed06a42807ad10aa5da0d48410f5a20d4c3b1920a8131302a987632410526260334f0ca642806c0a0a69e194c8410d8140cd3b41a90a01b02429a7683521043604834112091410a0c08a1038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce2068e0ca90a8ca4e308ea4a64842c261803409221140c04a4092049038007e00a) a3bZ)
 (a3bU 0x816570577065347468825682675324214130a987654321070940952ed08a4621112112e61d914c8425b28254bc32a1180c61284ba687543210650489805241120c029108c062038007e0a9) a3bZ)
 (a3bU 0x627076546384174635375157824351421200a967851432068f085530eca86402f1180ae61d95048c1e1a8154bc329920839c2829a78653142066a48580341122114091088864038007e0a9) (a3bN a3bZ
 (a3bU 0xaeac68e0ca8b0c904a30e4c64c842e2614052111210c0c02a2094048838007e00a) a3bZ))
 (a3bU 0xc06a2530e90eaeca8b04cec6830ac68642240156ed086a0249fb012adda10d44093f6015d33c1a280927ea04ba6783451024fd405530ce462a8083e412a619c8c514107c814d343990aa020f8849a68732145041f105530ec8a642077d412a61d914c480efa814d3c32a19081df2849a7865431203be505082c029108a06104c038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xcea4cb00ea862ce84ecec2662828644a12411110a0c02a049088c060838007e00a) a3bZ)
 (a3bU 0x763065470685316835127638572425121340a987654321090180352f0c4068a31dd106a61d8944c11d0180d4bc31289822f3281a986754230169c483409241105090c04a2090838007e0a9) (a3bN a3bZ
 (a3bU 0xeac8c28e0ca82ececa6e6b06246a442812211030c0c02a4091060448838007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLLRRR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x2aa4ee0ca870caeca2ed086c486628241803405211140c10a4092048838007e00a) a3bZ)
 (a3bU 0x605470650758347163472681642123243150a98765432107bb40552ed0a428610c610ae5e194d04824aa415cc3b292188405302ab78652134063c485803221110c10a4088854038007e0a9) a3bZ)
 (a3bU 0xca0eca8eca93062a30cb28510e4c86482426152ed0a48620b26112a5da14904c164c215cc33aa18901f4604b98675432103e8c05730eca84620a21212e61d95084c14424154c3b2a1188290304a9876542130520605530eca84620800a12a61d95084c10014154bb4291a081e1244a97685231403c2485803411221140a4089038007e188) (a3bN a3bZ
 (a3bU 0x10e0ca68ac0a8ce2cce86c28e42284664a1241120c02a109048c060849038007e00a) a3bZ))
 (a3bU 0xd06a4f208eae0c8a702c6c8510e2c8822644a1530ec8a604294f012a61d914c80529e0154c33a29881252a04a98674530124a5405530cea8462050a112a619d5084c0a142154c3b2a118824c484a9876542130498905530eca864208b4a12a61d950c4811694154c3b2a190815d244a98765431202ba485241120c02a208c061038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce7020e8a0cacea4c2e4b0c684a4266281421209140c02a109206044c038007e00a) a3bZ)
 (a3bU 0x624780650579837654716981647315142230a9876543210989405530eca48620eaa10ae61d94c90421da2154c3b2a18904c2282ba876513240738485809221140c02a4091060838007e0a9) a3bZ)
 (a3bU 0x71648567520645546538426385323142170b9876501234841821370eca04268ba68426a1d95048c195c284d43b28992042e4909a8765413207e44a1241102c02a108c060850438007e0a9) (a3bN a3bZ
 (a3bU 0xce2e0ca80c6a4ceaec30ea4648a6622481803409205140a088a064051038007e00a) a3bZ)))
 (a3bU 0xe0a2d090c4a92eca8e2ca86cb064e86462420134f0ca028464af04269e1944108c95e044d3c3280a119c5a109a78651042338b41134ed0a8246068214269da14508c0d042454c3b29a10818b510a9876543210316a11350eca284604dd1426a1d95048c09ba244d43b2920981c42909a876542130388511241102c0294060848438007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xf0a0ca0a906ceca4ace64e30864c426281803221109084c04a108c054038007e00a) a3bZ)
 (a3bU 0x65358677056454382847573824432121160a976845213096108552f0c8264a103120ae5da09504c1af2214d4338a12984b33029a7864132506be505821403211108c08a404a038007e0a9) a3bZ)
 (a3bU 0x576076455687434376265334827321421100a96785143206cd085530eca86402eb580ae5e1950c481d52414d43b28a190395302a978653124066a485811403221140a4088851038007e0a9) (a3bN a3bZ
 (a3bU 0xec80ca806e8caf04ead0a4cea462462281411205109082c02a1094062038007e00a) a3bZ))
 (a3bU 0xcb00ca84ea0ec86a70d0c469086a4648222e152f0ca84260a4e20aa5e1950840d49c40cd43391aa009b26029a867235410364c03730ec824a6097540ae61d904940d2ea80d4c338a992013c442a9867153204278883370ec84a2606cca0a6e1d909440cd9940cdc33892a182062429b86712540340c48382144121108894062038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xe0c6a0c40ca88b0e8e64e6a88426a224c1805241120c0294088861048438007e00a) a3bZ)
 (a3bU 0x746580635406571678762183276123241350a98674530218e3809530cea84620e0a112e61d9508c05e924254c3b2a1188398284a9867542310606489405211140c02a408a062038007e0a9) (a3bN a3bZ
 (a3bU 0x10aeaece0ca86f0a30ad02ec68264264481805241121090c02a0894062038007e00a) a3bZ))))
 (a3bU 0x7056283493584697654432685278476821211300ab76802145313984156ed04028a6273042adda084114c4e60455bb40109aa0d6a20ab7682013541ad42156ed04206a835a8226a19d4c90404cc904d4339a92080999109a86732541013321152d0ea862401fa282a5a1d14c4803f44854b43a1a89007e888a9876354210146941530eca6842028d242a61d950c84051a4454c3b2109a80da460a98762413501b48a1530ec4286a0369122a5e18950c406e19054bc32921880dc310a97865423101b8611082c02a0450848438007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0c8ae86ead10c6e64d048ea648a242201821403241109084a1094062038007e00a) a3bZ)
 (a3bU 0x76136472486573768354678513542312100a98765432108dd40552f0ca8264119620ae5da14904c2522214dc3b2892184893029a6875423105b84858032110c0c10a2090854038007e0a9) a3bZ)
 (a3bU 0x85764685706543726634838267421231150a98765243016b5805530eca48602d6680aa619d50c481a52214d43b2a09903562829a867541230656485241121082c02a1094060838007e0a9) (a3bN a3bZ
 (a3bU 0xa0d08e4ece8caa48cc6a8a6e6262844201241102c02a109088a054048438007e00a) a3bZ))
 (a3bU 0xc070290af0e0ca86eac490c6b046ec48a26421530eca864029f300aa61d950c8413e600d4c3b2a0099279882a98765401234f3103730ce8a20649e510ae619d14408d3ca20d4c3b2a1098252302a98765421034a4603530eca82460588a0aa61d950480cb1140dcc33a29098162242b98674521032c44834092210c0c10a4092038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xecaf0e0ca68e4ac30ca90e246428a284618094052211110c0c02a4092038007e00a) a3bZ)
 (a3bU 0x837024763086564881476697314541213250a986754213062f085530ec62a48130520aa61d8c54902232214d43b09a9204c12829a87613524088c485821441209110c02a4062038007e0a9) a3bZ)
 (a3bU 0x304861775867654271435698623522413100a9876452301601805530ec8a460316280aa61d91448c1c642154c3b2291882d84429a8765421308ae505241120c02a2094061048838007e0a9) (a3bN a3bZ
 (a3bU 0x10e0ca686a048a82e8e6c62e4422c486ca1241120c02a089048906104c038007e00a) a3bZ)))
 (a3bU 0x806cb0eb0ed0ec86a68aca4c904c8e4242620152f0ca02846893042a5e1944108d126045cbc328819218fa10b978650132431f41152f0ca8264064a142a5e19450c80c94244d43b28a1181394509a876541230272891530eca4862062cc42a61d9508c40c59844d43b2920981862909a87654213030c511241102c02a0894048438007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc6c6cb2e490aec48ae226eca248286401803221141084c04a4091088838007e00a) a3bZ)
 (a3bU 0x673065075483292176863568317451213240a987654312097740952d0e8a64031f5112a61d914c841b918254bc32a19083b8284a97865432108324898052211110c0c02a4092038007e0a9) a3bZ)
 (a3bU 0x17057467063575642648387246245313210a98675423107c520972f0ca46802f75212a5da1508c41eaa224dbc3291a00bad2849a7685423106e64898054111410a0c02a1064038007e0a9) (a3bN a3bZ
 (a3bU 0xe08ac0ca80ec64aeae6908244266248ac14051110c0c02a089206404a038007e00a) a3bZ))
 (a3bU 0xa0ec40eca8068ed0c2ead0a92b082c28646241530eca86042ada812a61d950c8055b50154c3b2a118821c844a987654213043908552f0ca48620afd212a5e194904c15fa4154bc32a19081c5444a978654312038a885370eca46820a64c126e1d948c5014c9814d3c32a190815a2449a7865431202b4485803241110c10a2054038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xe0ca80c8a02ae68ce846e4c2642426c8a1405211108c02a408a05204c038007e00a) a3bZ)
 (a3bU 0x547816874365671635645225762321413009b87650342181582136d0ea06249222842699e1504c8206c2854c3b2921883ec510a98765243107e2921241102c028906085044c038007e0a9) (a3bN a3bZ
 (a3bU 0xc4708eca04e84cee8c8ecb0a268422a61241102c02a2090488861052038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLLRR : E19B.Tree :=
  a3bN a3bTLLRRL (a3bU 0x60758145743894387653167846528245623211009a7865021431c182134f0ca4028638302269e1948410c706024d3c32810a18dfa109a7865201431bf41134f0ca4208637e812a59e15084c03042854b3c292098060848a96785214300c1089530eca4862018d442a61d9508c4031a8454c3b2a19080635049a8765143201bc921350eca826403792226a1d950c4806f24254c3b2921880ce310a987654231019c611530eca86420338c126a1d95084c0471284d43b29209808e2489a87652143011c489241102c028c050438007e2a7) a3bTLLRRR

set_option maxRecDepth 100000 in
private def a3bTLLR : E19B.Tree :=
  a3bN a3bTLLRL (a3bU 0x8706543507634048265837244817375181212360a968745021310581152d0e8a402620b012a5a1d14840c4160154b43a28109881a08a968745201310340952d0e8a420620680a69a1d4d08402cc244d343a992080598449a6875321400b3085350eca428602014226a1d94904c0402824d43b292188080502a98765432100fe911530eca846201fd212a61d95084c03fa4154c3b290a1807e308a98765241300fc609530eca486201f8c0a6a1d950c840289244d43b2a11880512449a8765421300a2485241102c028a052038007e2a7) a3bTLLRR

set_option maxRecDepth 100000 in
private def a3bTLL : E19B.Tree :=
  a3bN a3bTLLL (a3bU 0x92ae30c0cb250e6e46ca9068af08c6490ec246220156d0e420a86077022ada1c85410c0ee0255b4390aa0181dc02ab68721543003b803730ce2a086408e822e619c5500c811d025cc338aa181023a02b9867154320047403350ec8a64200822226a1d9148c40104424d43b2290980208829a876452103041103350ce8a06420498226a19d14c084093024d433a299008126029a867453210024c03730eca86420085422e61d9508c4010a825cc3b2a1098021502b9876542103042a03530cea86420051122a619d508c400a22254c33aa1098014442a9867542103028883350ec8a642004ca226a1d9148c40099424d43b2290980132829a876452103026503350cea864200689226a19d508c400d1224d433aa109801a2429a8675421030344832410a094062038007e406) a3bTLLR

set_option maxRecDepth 100000 in
private def a3bTLRLLL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xaed060e6c0ca8e50e46cce6828448262a12111210c0c02a4090862048438007e00a) a3bZ)
 (a3bU 0x4857603876176543147365464753125221009b867351240643803730eca62840c86806a61d950c84200b00d4bb42288193f34419a7865413027e65032111210c0a4090862048438007e0a9) a3bZ)
 (a3bU 0x108d2ea204e8caaf06ca90ae883270e64264201570ec8a6402a6b00aae1d914c8414d600dcbc31a9200a9fa02b978635241053f403530eca8426065210aa61d950840cca420d4c3b29a100a9f602a987653421053ec0372f0c8a246065110ae5e1914480cca220d5c3b22909820d242ab87645210341a483241110a0892062054038007e188) (a3bN a3bZ
 (a3bU 0xe4cacea60ca82ce6ece902482624864a12211110c0c02a0490860854038007e00a) a3bZ))
 (a3bU 0xa0c4e0c8e70e0a8cec2ad0a870e2a828642641530eca862408b3012a61d950c8411660154bc32992081c0884a9786532140381105530cea8462073d412a619d5084c0e7a815cbb4299208170444b97685321402e088536f0ca468205aca126de1948c500b59414d3b42992082272449a76853214044e4854032110a0c1094064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0cb0028e6c8ec44c8f0c8e68a264462a18034112411050a0c04a1090838007e00a) a3bZ)
 (a3bU 0x617603577064585368732138275432521140a98675324108db089730eca8460324d212a619d50c841ea2224d433a99200cbc3049b876532401628509805411221140c02a104c038007e0a9) a3bZ)
 (a3bU 0x5067384684745763458765224572123113009a7685034125b982136ed0a04862b52842a59e1504c81f842854c3b29a1083f2510a98765142307e2521241102c029088906044c038007e0a9) (a3bN a3bZ
 (a3bU 0xc06c8ee90ac6b086e4caae4ca4286422018054032091410a0a4089052038007e00a) a3bZ)))
 (a3bU 0x7346586529387406545187736858716921132409b8765210341ff821370eca240683ff0226e1d94408d07fe024d43b2810a1920a109a876520143241411350eca4208648281269e195084c05b4284d3c32920980b68489a78652143016d08934f0ca286403b544269e19504c8076a844d3c32a18900ed504a97865243101fa92152f0ca846203f5222a5e1950c8407ea424d3c328a19007b4509a7865413200f689134f0ca862401ed112a5e19450c806292854bc32a09900c5248a978654312018a489203140c0264050438007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0ca6e8304ceac8e4ac8b0e68a26442601821403209141084a4091062038007e00a) a3bZ)
 (a3bU 0x706530645037562761634718276124231450a987654312094f809530ec8a462112a412e59e1508c0619a225cbc32a1900ca3284ba6874532106484894051210c0c02a4091062038007e0a9) a3bZ)
 (a3bU 0x53815476648397652734517238426231100a98765243016dd805530eca48602db680aa619d50c481b0a214d3c32a091833e2829a8675421306304852031210c0c02a4091060838007e0a9) (a3bN a3bZ
 (a3bU 0xa0cf068ececa8a8cc4a684ea4242866201221140c02a049108c061048838007e00a) a3bZ))
 (a3bU 0xcaad06e906f2ca8a8c2f024ca847046822401530eca86402a0b012a61d950c0854160154bc32992081e9484a97865321403d290552ed0a846209d5112a5da15084c13aa214d43b2992081793049a8765321402f260534f0ca64820870a1269e194c85010e1414d3b42a11882322449a7685421304644854032111410a0c10a4038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x6b00ca082e684eae6930e42a8c24462ac1805411209140c02a1092060438007e00a) a3bZ)
 (a3bU 0x675845677064357488126197283213413250a98765432018bb089530eca86241349812e61d9148c05eda224dbc32a1180cc3284a987654231077c489803405211120a2094064038007e0a9) a3bZ)
 (a3bU 0x34617865754986237451687623522431100b98764523108bb805730eca84602efe80aa619d5084c1e3c2154c3b229098411282a98764521305cc485241120c02a0894089062038007e0a9) (a3bN a3bZ
 (a3bU 0xec60cae0c8aac30e4c30a64c824a462681805409221140c02a4089052038007e00a) a3bZ))))
 (a3bU 0x85694370675423498761654748157528312312009b6875140321cb80936d0ea2860439700a6da1d450c8072e00dcc33aa18108ada04b986754320115b405730cea864202b6806a619d148c405ac2254c33a290980b5842a986745210316b083530eca6804219d812a61d94d080433b0154c3b29a108067601b9876543210184909730eca8624030920ae61d950c40861240d4c3b2a1188072284a98765421300e4505530eca842061c8a06a619d508c402f12254c33aa109805e242a98675421030bc483211140a408a062038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe90ca0ae0ca8c2ee68d042e626468c42a1803221140c04a408a060851038007e00a) a3bZ)
 (a3bU 0x857640587065348256647574862312241130a987654321075d40552cf0a4268123210ae5e194d04824d2415d43b2a11883fa302a97865231405a6485803211140c10a4088852038007e0a9) a3bZ)
 (a3bU 0xca0cea80cea906ea2cb084f30a28464822461530eca64280a0a10aa61d94c841141420d4c3b2980a12c2482a9876530124584903530cea602849e110aa619d4c04913c220cd43b2980a12b73029a87653012456e60334f0ca60284ad8a0a69e194c04915b140cd433a980a12342429a867530124468483811409221140c20a4038007e188) (a3bN a3bZ
 (a3bU 0x10e0ca868c0ca4e28906e4e2a422a4668c1241120c02a049108c061048838007e00a) a3bZ))
 (a3bU 0x10cae20ae86ca53068eca8c906e62d06484220136d0e8a260497f00a6da1d144c812fe00dcc3b229180a4ca02b9876452310499403530eca8460250980aa61d9508c40a1300d4c3b2a091820a442a9876541203414883530eca846208c0a0aa61d9508c0518140d4c33a2918817f242a98674523012fe4832411090a0a2094061038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xf06aece0ca86eca50a70c24e846ca422818054032091210c0a2094061038007e00a) a3bZ)
 (a3bU 0x54717563706545728645892436263142310a98765432109a1803530ec8a4026eae106e61d950840dd5a20cdc3b2a18094cc281a98765421038b0483405221140c08a4092061038007e0a9) a3bZ)
 (a3bU 0x86154657706543846272163768342213150a968752340187580552d0ea46802bb680aa59e15084c21b22154c3b2a11882d5302a97865432106565052031410a0c02a109084c038007e0a9) (a3bN a3bZ
 (a3bU 0xcaaecad0e848ac86cee70488642642201811209103084c02a2094061038007e00a) a3bZ)))
 (a3bU 0xaec30e0ca8c090e650ea308ad0a4c868442261350eca8624075e8126a1d950c840ebd0154c33aa11881d6844a98675421303ad085530eca84620641212a61d95084c0c824154bb429a108130444a9768534120260885350cea68420740c126a19d4d0480e81814d43b2a118814f2849a87654213029e505811221140c02a4049038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeb06c04a0ca8a2ec8eb02e4c2846c84261803221140c04a088c061052038007e00a) a3bZ)
 (a3bU 0x706410654574867656328738162235321140a9876543210967803530ec06a284d72206e619cc05509ae220d5c3b229081b572819b8675412036ae4834212090c0c40a1092060438007e0a9) a3bZ)
 (a3bU 0x85264675706453718864382167413132250a9876543210771805530eca86420ede80aa61d950c481b52214d3c322989033f282a987654312075e4852111210c0c02a2094060838007e0a9) (a3bN a3bZ
 (a3bU 0x104cae6e06ca8b0e6c90e6ca62848a22412031410a0c02a4090889060438007e00a) a3bZ))
 (a3bU 0xa08d064f2c2f0aec862f0ca46e906a2648240174cf04068a2793082e99e008d144f26085d33c011a28a3da20ba67820345147b42134ed08246a049a48269da0508d40934884d343a091a824e8a09a68714235049d12152f0c846a20a59182a5e1890d4414b22854c3b29a10828d320a987635421051a621084c02a0490851048838007e188) (a3bN (a3bN a3bZ
 (a3bU 0xa70ce8caf08ca8ec48aae4c4242686201241120c02a0494089061048838007e00a) a3bZ)
 (a3bU 0x47706540584266357271578163136223140a98765342108e9205530eca64802c5580ae59e1484d020ba2154bc329a090420282a96785413205a84858034111090c0a1094062038007e0a9) (a3bN a3bZ
 (a3bU 0xc68ed0ca8f0a4ca30e90ec24a284642601805403209141090c08a2064038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLRLLR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x6cf08aca0ecb04c6cf304e624468282a1221140c02a0492088864051038007e00a) a3bZ)
 (a3bU 0x736580456706548263483787624241312150a987654320192780552d0ea68240f2210ae5da148c501c3a215d43b29a0904913029b78653241084a505403209110c08a209404c038007e0a9) a3bZ)
 (a3bU 0x8c7120cac10f246ae270a8ed462e924a228641530ec8a6240b1a822a61d9144c816350254c3b2a1900a77848a98765423014ef08972f0ca860247c1122e5e19500c48f822254c3b2299082b2308a987645231056460952f0ca86420ac8a22a5e19508c41591425cbc32a18109d3248b97865403213a6489803241120c04a2094038007e188) (a3bN a3bZ
 (a3bU 0xcea0ca090ae6e4c2ec4c630e28644682a18032051090c0c04a2094061038007e00a) a3bZ))
 (a3bU 0xae850cae8cc9306ee28b06c4eca286224640152ed0a8624090b012a5da150c8412160154bb42a1890241a04a976854321048340552ed0a846206b2112a5da15084c0d642154bc32a118823c484a9786542130478905350ec8a46208e4c126a1d91484c11c9814d3c322918823e2849a78645213047c505221140c02a108c04a038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeb06c06c0ca904e6cead0e468244a26281805211140c02a088c060452038007e00a) a3bZ)
 (a3bU 0x604683726587432385625772834524311100a9876543210954c0352f0ca842070f5206a61d950840db4a20cd43b229009c3d3019a7864520136d2483809405221141090a4052038007e0a9) a3bZ)
 (a3bU 0x768510645458729365485623176234312100ab68735241083b803730ce8a6420bbe806a619d508c41b5300d4c3b2a1900be6281a97685401237de4832091410a0a209108c060438007e0a9) (a3bN a3bZ
 (a3bU 0xe0ca80ca84aece90c6f0e68c64264228a1221141090c02a0490864052038007e00a) a3bZ)))
 (a3bU 0x100eca864eca6b0ce28ead0c82ea68c2486240172cf04a80265af012e59e095040cb5e015cb3c12a00996aa04b96782541032d540552cf0864a205a6112a59e10c8540b4c214d43b2918a01385049a876523410270a05530eca462804d4c12a61d948d0409a98154c3b2a1908152284a98765431202a4505241102c029208904a038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8086ece0ca8a870682b02ae6a62e4244c18054092411110a0c02a0854038007e00a) a3bZ)
 (a3bU 0x682706455082637161286758274315421430a9867513420959085530eca8640313180ae61d9504c817ba414d43b2899203962829a867513240846485809403221140a4089060838007e0a9) a3bZ)
 (a3bU 0x405783658764765645683276274212133100b986745230172f805730cea84602e6280aa619d5084c19ec2154c3b2291883264829a87654321071c505241120c02a108c062048838007e0a9) (a3bN a3bZ
 (a3bU 0xb00ca2e0c8a4ace70c6aa4e28642c462818034212091410849208c061038007e00a) a3bZ))
 (a3bU 0xc08a6e530e6a512ca470cae8c48cae2822640136cf00468a29270826d9e080d14524e084db3c101a28a91a209b67802345152342134ed08246a04fe48269da0508d409fc884d343a091a81a38a09a687142350347121530eca864208bd482a61d914c84117a884d3c3211a882604609a7862435104c08a1084c0290861050448838007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce60ca0ad04ec2ae8d22904e82a4642861803405209140c08a2091064038007e00a) a3bZ)
 (a3bU 0xa6d02eca0e8cea8ae430e4a48426862c1221140c02a4090489061048838007e00a) a3bZ)
 (a3bU 0x83574156706543682432168673142237150a98765432108d5805530eca86420c3a80aa5da150c48186a2154c3b22990838c302a9786543210718505241121090c02a2094048838007e0a9) (a3bN a3bZ
 (a3bU 0xec80ca804ec62eaa8e6b082ea4262648c14112051090c0c02a2091064038007e00a) a3bZ))))
 (a3bU 0x58376064792837065434165887125657824112309a76840215321b82134ed08402a643702269da108414c86e024d3b42010a9919a109a76842015323341134ed08420a646681269da10c8540302884d3b42118a80605089a7684213500c0a0934cf08642a0275242699e108c5404ea444d33c2109a809d484a97684321501248a152ed08462a0249122a5da1084d40492224d3b42190a80693109a7684231500d261134ed08426a01a4c1269a1d0c8540639484d343a118a80c72889a68742135018e5092031050c0c0248438007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x6ea0cae10a8d0c86c8e4864e842c4262a1803211109084c04a209404c038007e00a) a3bZ)
 (a3bU 0x468710657096358628154654278352241130a98765243108e1405530cea26840f3e10ae61d950c4822fa415d43b2909a0414282ba86752134073c485803221140c20a1088864038007e0a9) a3bZ)
 (a3bU 0x314568277065378485396483724526132109a87645321062d803530ec86420abcd206a619d0c481579a20cd43b219082af52819a8674312055ea483421205111088c04a2064038007e0a9) (a3bN a3bZ
 (a3bU 0xec60a6cece8ae48ce468ca86842a24620182144121110894088262048438007e00a) a3bZ))
 (a3bU 0xa0ce46912e90c8caea430f02a868ca2264640156cf0046a829af082ad9e080d50535e0855b3c101aa094ba20ab678023541297421530ce8246a0542482a619c508d40a848854b43a091a81c68a0a968714235038d12152f0c846a209c1182a5e1890d4413822854bc31a2908213320a9786435210426621084c02a0891050448838007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xee0ca80906cc6e4d086e704c6a842422a1805403241111088c08a2054038007e00a) a3bZ)
 (a3bU 0x7035628632847657626352598174115432009a87623451099f805530ec46a82133e80aa61d95084c17fc2154c3b2291883ff4429a8764532107fe485241120c02a0891061050838007e0a9) a3bZ)
 (a3bU 0x757065476348538648316841373142122509a7865432108a340552f0ca24680bdd20aa619d490c4205a214d43b2891a03d93029a8675243106904858092111410a0c02a4050838007e0a9) (a3bN a3bZ
 (a3bU 0xb0e0a3088ecac62ecae64ec8c6824642018034052111089408a06204c038007e00a) a3bZ)))
 (a3bU 0xe0ca8a9306c6f308c4ca8eec4a8b062644220156ed042a60884f00aadda0854d0109e00dcbb429a100948a02b976853421029140352ed0a846026a180aa5da1508c40d4300d4b43aa0918212482a9687541203424903350ec8a26407e0c0a6a1d9144c08fc180d4b3c2a1188183242a96785423013064832091410a0a4089052038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc4e0ca0d0a2caee870b0e268682a4826418034092110a0c04a2094064038007e00a) a3bZ)
 (a3bU 0x73862565569384536716284517141432200b9876534210971805730eca48602f7a80aa61d95084c18242154bc32a1890492282a9876543120682485221140c02a089108c061038007e0a9) a3bZ)
 (a3bU 0x706540653358267756675887326321421140a98765243017af805530eca48602f5a80aa619d508c41e2a2154bc32a1908392282a98765431206304852031410a0c02a0891064038007e0a9) (a3bN a3bZ
 (a3bU 0xacae68e0ca8a2e90cb0c2e868242c44614052411110a0c02a2094060838007e00a) a3bZ))
 (a3bU 0xea72c900ca40d0e866ce8e2d3082e4242864a1530ec86a042a8f012a61d90d480551e0154c3b29a0902a5a04a987653421054b405530eca8462059a112a61d95084c0b342154c3b2a19081a3444a987654312034688534f0ca86420a7ca1269e1950c4814f9414d43b2a19081872449a87654312030e485221140c02a4091061038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xaceca8eca9084ac68eaca646248462201403221141084c04a4091048838007e00a) a3bZ)
 (a3bU 0x765064506398574716742817862123423150a987654321090d80572ed0a624811e910aa61d94904c22418154bc3292098310282a98675431206c84854032211090c0c08a4091038007e0a9) (a3bN a3bZ
 (a3bU 0x8a4f0ceca8eca84ce86c6e8626422a401241102c029088a06105044c038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLRLL : E19B.Tree :=
  a3bN a3bTLRLLL (a3bU 0x87654291076545048364876876545378413231209a867402153157821350ce8402a62af0226a19d08414c55e024d433a010a98aaa109a867420153155411350ce8420a62aa8126a19d1484c054c284d433a128980a98489a867421530153089350eca486201c12426a1d9508c40382444d43b2a19080704849a87652431009a8a1350eca846201351226a1d950c84026a2254c3b2921880a8310a9876542310150611530eca864202a0c126a1d950c840539484d43b29a1080a72889a87653241014e509241102c02a0448438007e2a7) a3bTLRLLR

set_option maxRecDepth 100000 in
private def a3bTLRLRL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe40a28b0ec626f08d0ecae88a264c6241805209111082c02a2094048438007e00a) a3bZ)
 (a3bU 0x7045686433679542654286743753122511009b68754321091f803730ec8a6420d8e806a61d9508c41b1b00d4c3b2280993ee281a97684532017f2483241121088a2094089060438007e0a9) a3bZ)
 (a3bU 0xe904c0ca6ee0a8cd024c48b112e24a26a48261530ec4a8620ac2212a61d89504c1584414d43b12298821e8449a87624513043d085730eca48620ac1212e61d94904c1582415d43b21298821e444ba87642513043c885370eca86420aecc126e1d950c4815d9814dc33aa11881322449b867542130264485803421240c40a2051038007e188) (a3bN a3bZ
 (a3bU 0xaeec6aa90ecae462ed042ca4286284601405221111088c02a0494064038007e00a) a3bZ))
 (a3bU 0xc8a6312eea8cf0a64cb062e4c86ca4426820156cf00468a270f082ad9e080d144e1e0855b3c101a28968a20ab6780234512d1421530ce8246a0592482a619c508d40b248854b43a091a81878a0a968714235030f12152f0c846a208d5182a5e1890d4411aa2854c3b1a290822f320a987643521045e621084c02a1090850448838007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe0a460ca86ec4ec4a6e4f0ca82c462a281409211140c02a088c060452038007e00a) a3bZ)
 (a3bU 0x387065804726174366482786713451232150a978615423097d10572ed0a248612f910aa61d950c842599815cbc3091a28360282a97682143506c04858034212090c0c40a1092038007e0a9) a3bZ)
 (a3bU 0x5847606872176543157264575343124321009b8673215405c1803730ec8a2460d0a806a61d950c481d7b00d4c33aa1009be64419a7865412037d25032111210c0a2094060848438007e0a9) (a3bN a3bZ
 (a3bU 0x104c0ca0ca6e8aec2d0af0286268a486241803209111084c04a2094064038007e00a) a3bZ)))
 (a3bU 0x7064301867355428761686a93849635172154320a987654231022b109530eca8426045620aa61d950840c8ac40d4c33aa1188115844a986754213022b085530cea84206456106a61d950c8409230254c3b2a1890124602a9876543102248c03750ec48a620421212ea1d89144c0842415d43b122881908481ba867245310210889750ce48a26042110aea19c91440c84220d5c3b212988108284ab876425130210505570ec84a206420a06ae19d094c408412255c33a12898108242ab867425103210483821441210a4062038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10a8eb0e08ca690f0c85046c8c4624622a18032091050c0c04a4092061038007e00a) a3bZ)
 (a3bU 0x865706534065471567845685174341212230a987654321095580952f0ca86420f69212a61d950c841b42224d43b2299083db3049a7864532108bc489405221141090c02a4052038007e0a9) a3bZ)
 (a3bU 0x756480652068743367167447812123143250a9876532410707805530eca64820e0a80aa61d950c841bfa214d3c32a1908301282a98765432106f04852111210c0c02a4090860838007e0a9) (a3bN a3bZ
 (a3bU 0xad06e4ca06ec6ed0c86e49082824642a1241102c02a109088a062048438007e00a) a3bZ))
 (a3bU 0xcaaf268c08d0ae4cea2c530eb302868242461530eca86402a2b00aa61d950c84145600d4bc31a10a8284482a9786342105508903530ce68a2407b110aa619cd14408f6220d4c3b1a10a817d302a98763421052fa603530ec4862a0954a0aa61d890c4152a940d4c339a28901af242a986734510235e483421211141088c08a2038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x2a8ece8a0cae46e8d3064e86c442682a1405241110c02a0892062054038007e00a) a3bZ)
 (a3bU 0x607654364879214675325785316351422100a987652340190ec0572cf0a246811ed10aa61d95048c23a18154bc32a10984b2282a98675421309104858034212111090c0a2094038007e0a9) a3bZ)
 (a3bU 0x65048626584731487786165738123453120a976854301260d083530eca86421189806e61d914804e2ca20cdc3b2298093023019a7865430126fa503805409241120a209104c038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca8c0a4f08e62c4e6e2c24686248a1403221109084c04a108c054038007e00a) a3bZ))))
 (a3bU 0x5761735498082654773859563449a8763421210a9876543021219809530eca8640243300aa61d950c84086600d4c339a128806b844a98673421500d7085530ce68420a1ae106a61d9094c4085a4254c3b21289810b482a9876425103216903530ce486a2030d112a619c90c54061a2154c339218828c3441a9876432510210609530ec8642a0420c0aa61d90c841484180d4c3b2992080ef284a98765321401de505530eca642083bca066a19d0c94403b9224d433a190a80772429a8674321050ee483441211120c10a4038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10a4cea8c0ca86ea8ea86e4a26864242c12111050c0a089028a062054038007e00a) a3bZ)
 (a3bU 0x652748748536473465614762181312253009b7864015237a182136f0c602a4927684269e19504c81754284d43b298920422510a98765324106668a1241102c0290860451048838007e0a9) a3bZ)
 (a3bU 0x45873665769581364552741267212134300b976843521060d80572ed0a48602c1680aa5da14c85018242154c3b2a18902d7302a97865431205a4505241120c02a1094088849038007e0a9) (a3bN a3bZ
 (a3bU 0xce46e4caec8ca8624ceae42a282684601803211140c049088a06204c038007e00a) a3bZ))
 (a3bU 0xed0a2a0d04806a90ee8d0ae4d0e8ca68426421350ec68a0249a30126a1d8d144093460154bc321a809268a04a97864351024d1405530eca86420535412a61d950c480a6a8154b43aa19081a4444a968754312034888534f0c8a6420534a1269e1914c480a69414d433a299081a42449a867453120348485221141082c0291061038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xaa90cecb0e8ca92624ee50264628c264018094052111210c0c02a2064038007e00a) a3bZ)
 (a3bU 0x71628557680645547835938472343122160a978650412397f82172f0ca062493168426a1d9504c81c94284d43b2899204044509a8765413208264a1241102c02a1094060850438007e0a9) a3bZ)
 (a3bU 0x67545647706546825376858237312231140a987654321088b805530cea8624102a10ae5e1950c4822024155c3b291a08408302b97865132405b8485409221140c02a4088851038007e0a9) (a3bN a3bZ
 (a3bU 0xeca08ca0eca8ec8e62d02c8662842644a1411209141084c02a4091062038007e00a) a3bZ)))
 (a3bU 0xe0c8a0ca84cb308e6b0ceea306ec3026426481530eca860247cb012a61d950c408f960154c3b2a18091f1a04a98765431023e340552ed0a8462079d112a5da15084c0f3a2154c3b2a19081ab304a987654312035660552f0ca864204b8a12a5e1950c4809714154bc32a19081a7244a978654312034e4852211030c0c02a4091038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce80cac0b02ecb04e270a64e462a862481803405221108c08a108c064038007e00a) a3bZ)
 (a3bU 0x63068757064571862856481247214531230a987653241096b109530cea846031a5412e5da148d041ea2224dbc3299200b8a2849a768532410926489805403221090c1094064038007e0a9) a3bZ)
 (a3bU 0x706540645628571671784348367321321450a9876325401787805530ec64a802f0a80aa619d14c841a32214d3c32298902dd2829a8674531206644852411030a0c02a0891061038007e0a9) (a3bN a3bZ
 (a3bU 0xce06c80d06a8e4c68e4c906ea4862242a1805403221141088a4089052038007e00a) a3bZ))
 (a3bU 0xc0a8e52706ea912ca502ec2cae86ca2248640156d0e04a6829bb082ada1c814d053760855b438829a1298a20ab687015342531421350ce8264a05224826a19c50c940a44884d343a099281e28a09a6871432503c5121530ec86a42072d482a61d8d14840e5a884d3c3211a882724609a7862435104e48a1084c0291061050448838007e188) (a3bN (a3bN a3bZ
 (a3bU 0xeca0c8eaace6ca8e84d0468a4826624201803421205110a409206084c038007e00a) a3bZ)
 (a3bU 0x736064540386573728571217854154221360a98765432108fd80572f0ca628411e510aa61d95084c1d118154bc32a10983a7282a98675431205e0485403241109090c08a2094038007e0a9) (a3bN a3bZ
 (a3bU 0xec9060ca8b02e4a4ce28ec862a464286012211050c0a1090888264052038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLRLRR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10ac0ece0ca8650cac6e2ca4e824646a2818052111210c0c02a2094048838007e00a) a3bZ)
 (a3bU 0x768540656054387268317487412132243150a9876524310931405530cea26840dba10ae61d950c4822a2415d43b2909a03fa282ba86752134073a485803221140c20a4088861038007e0a9) a3bZ)
 (a3bU 0x8ece0ca8c0f2a65070eb062ac50c62624a2481530eca86204b16812a61d950c04962d0154c3b2a11881f2484a98765421303e490552ed0a64820a21112a5da14c8501442214d433a992082433049a867532140486605530eca84620754a12a61d95084c0ea9414d3b42992082582449a7685321404b04858032211110c0c10a4038007e188) (a3bN a3bZ
 (a3bU 0xec8a6ce20ca848eea42eb082644a862c12211110c0c02a4092060448838007e00a) a3bZ))
 (a3bU 0xea86d0eca88c730aa86caec504e8642462201530ec8402a692f022a61d908414d25e0254c3b2100a9973a08a98764210532e740952cf084a2606fa122a59e10854c0df42254c3b2918a024a508a9876521340494a09530eca64820808a22a61d94d08410114254c3b299208136248a987653421026c489241102c029048a060438007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce0ca80870e8acf0ca50ae4c6a48242261805403241109090c08a2054038007e00a) a3bZ)
 (a3bU 0x65274765706547163864918372341132250b987654230198f805530eca46820ea610ae61d9504c81d122154bc329a0904c5282ab876524130824485411221140c02a4091060838007e0a9) a3bZ)
 (a3bU 0x7065445986325867458647573461322131009b867452130855803730ec6a2480b968066a19d48d0417e300dcbb4228109c294419b8764520317c8503211141088a049206204c038007e0a9) (a3bN a3bZ
 (a3bU 0xce4e0ca80ca6c6eae6d06ae468a2422481841409203110a088a060454038007e00a) a3bZ)))
 (a3bU 0xed02a084b0c0a906eeca8ae6cf2c504862642134f0c68a02470301269e18d14408e06014d3c31a28091bfa049a78634510237f40552f0c8a64205a5212a5e1914c480b4a4154bb42a19081be444a976854312037c885350ec8a64204a8c126a1d914c480951814d33c2a190819c2449a6785431203384852031210c0c02a1051038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc20cacb0e86304e50ececa68a64462281805241109090c02a209404a038007e00a) a3bZ)
 (a3bU 0x7015864806345867845472257382321314609b8765041236df821370eca062492ca8426a1d9504c81a542854c3b2a118842e490a98765423107d88a1241102c02a106085044c038007e0a9) a3bZ)
 (a3bU 0x85676475706453176864387314412132250a9876543210759805530eca86420eae80aa61d950c481b1a214d43b229890391282a9876453120718485241121090c02a2094060838007e0a9) (a3bN a3bZ
 (a3bU 0xc8ca8ee0c8aec6a50d0e64a4a62642281403241109084c04a2094061038007e00a) a3bZ))
 (a3bU 0x108eac0eca86cb2506e8d068eb06c486424220136d0e2a6804a3b00a6da1c54d08147600dcc3b1aa100a4fa02b987635421049f403530ec8a46026b180aa61d9148c40d6300dcc3b22990819f442b987645320133e88334f0ca82640688a0a69e19504c08d1140cd433aa09902012429a8675413024024832091410a0a2091064038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xc0b08e6eacea2ca864eac24e4242866801221140c02a1090488864049038007e00a) a3bZ)
 (a3bU 0x706350645068577621327673184142231450a98765431208df809530ec8a462119a412e5a1d14c80619a224d3c32a1900c30284ba6874532105fc4894051210c0c02a2091064038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca806aecce88c2f02e8c82642644a1411209141084c02a2091064038007e00a) a3bZ))))
 (a3bU 0x4057670654076532898431681634384273211250a987654032121d411530eca8604243a812a61d950c8048750154bc329a108119888a978653241023310952f0ca6428046620aa619d4d08408e28454c33a9920811c504a9867532140238a0572cf0a6842046d122e59e14c90408da225cb3c2990a011b4429a8675342101c0611350cea64820380c126a19d4c8500701814d3c329a1080942889a78653241012850934f0ca64280250a0a69da14d08406a1244d3b42992080d42449a7685321401a84858032210c0c2094038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xca8ecca906e62e4e2c84eac28464a6201803209141084c04a209104c038007e00a) a3bZ)
 (a3bU 0x6038745238745764168653716582115432009b867452301947805350ce8a64030c280a6a19d1448c171c2154c3b2291884a24829a876543210854505241120c02a108c06084a038007e0a9) a3bZ)
 (a3bU 0x534687876254675437352657462131142009b8675014236a582136cf0a06248d46842699e15048c1a842854c3b29218833a510a987652431065a921241102c0289060854048438007e0a9) (a3bN a3bZ
 (a3bU 0xe08ca0ca8c4eaec9086ec6e464264228a1221141082c02a089106044c038007e00a) a3bZ))
 (a3bU 0xe904caca50d52a68ea2ca84ea2e7062286401730ec8a64029eb012e61d914c0853d6015cc3b229810a79a04b98764532014f340552ed08a46207a2112a5da11484c0f442154c3b22990824c304a987645312049860552f0c8a64208d8a12a5e1914c4811b14154c3b2a1908140244a9876543120280485221140c02a409108a038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe8c4eb306c8ca2ec8a268eca642286401803211141088c10a4092088438007e00a) a3bZ)
 (a3bU 0x65064750476571462367389271123432150a98765423108b908952f0ca8460334d212a61d950c805eea224d43b2a11884d43049a8765432107b8489805403221110c10a4054038007e0a9) a3bZ)
 (a3bU 0x306857176857654543656237215242141300ab7864523105fd805750eca86420bfa80aa5da15084c20842154bc322899042a4829a876543120854605241120c02a108c05084a038007e0a9) (a3bN a3bZ
 (a3bU 0x82ea8e0ca8cb06e4ca30c64c64a4262818034092210c0c04a4092051038007e00a) a3bZ)))
 (a3bU 0xac8e3072ea8c04ce84b0eceb02ad04624286156d0e0248a66ab082ada1c40914cd560855b4380922995ba20ab6871024532b7421350cea826404d64826a19d144c809ac884d343a891a02048a09a68715234040912152f0c8264a088d182a5e1850c94111a2854c3b1a290820b320a9876435210416621082c02a1090450848438007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8eca4ed2a902e6cac288e6a6a42286401421241111088c02a2094088438007e00a) a3bZ)
 (a3bU 0x17754687065437652458686243243513210a987654321097780952d0ea846031f1112a61d914c841b898254bc32a19083b7284a97865432106d64894052211110c0c02a4092038007e0a9) a3bZ)
 (a3bU 0x816064757046355766284387524245313210a98765432017c3405530eca64280f5d20aa619d4c8501e7a214d43b2990a03a72829a8675321406da485803209141090c08a2064038007e0a9) (a3bN a3bZ
 (a3bU 0x10e0ca86ac0c8ace864cee84c42468226a1241120c02a049108c060849038007e00a) a3bZ))
 (a3bU 0xe08ca0ae50ad3068caed0e282930e462428461350eca86240afa8126a1d950c8415f50154c33a9920817a844a98675321402f5085530eca84620a6d212a61d95084c14da4154c3b2a11881ae444a987654213035c885370eca64820a98a126e1d94c8501531414dc33a992081cf2449b86753214039e485811221140c02a4061038007e188) (a3bN (a3bN a3bZ
 (a3bU 0x1060ca0ac8e64cecea70e64c84a2642281841403209110c0892088464038007e00a) a3bZ)
 (a3bU 0x7036464958358472465463773262151231009b86745213064f803730ec6a2480dea806a61d9490c41c7b00dcbb4228091bf54419a7864530127e85032091110c0a049206404a038007e0a9) (a3bN a3bZ
 (a3bU 0x10c6aeca40ca86ec66ece48c84228642a12091210c0a109408a060450238007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLRLR : E19B.Tree :=
  a3bN a3bTLRLRL (a3bU 0x643978157654875429362754815665432312100ba76830215419982174ed06402a8333022e9da0c84150666025d33c2010a9854a10ba6784201530a941174cf08420a61528126a19c550c80404884d4338a29900809089a86714352010120934d0e4a86201d224269a1c914c403a4444d343921a88074884a98763421501968a1530ec6482a032d122a61d8c8514065a2254bc3192a080a3310a978635241014661152f0c6a842028cc12a61d8c950403c94854c3b1a9208079288a98763542100f2509082c02a4090448438007e2a7) a3bTLRLRR

set_option maxRecDepth 100000 in
private def a3bTLRL : E19B.Tree :=
  a3bN a3bTLRLL (a3bU 0xa70ec30b24e806ea90c50af48ec5314d284482621530eca8064212b022a61d950c0842560254c3b2a190084ac02a9876543210095803530ec6a84200a6222a61d8d4904014c4254c3b1a90a0029882a9876352104053103530ce6a84200a6122a619cd4904014c2254c339a90a0029842a9867352104053083730eca684200a5222e61d94c904014a425cc3b2990a0029482b9876532104052903730cea684200a5122e619d4c904014a225cc33a990a0029442b9867532104052883370eca86420124c226e1d9508c40249824dc3b2a10980493029b876542103092603530eca864200b4a22a61d9508c401694254c3b2a109802d282a987654210305a503530cea864200b4922a619d508c401692254c33aa109802d242a986754210305a483421240c40a2038007e406) a3bTLRLR

set_option maxRecDepth 100000 in
private def a3bTLRRLL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcae0ca8ac90e4aea68e904646826224c1803421241090a0892060454038007e00a) a3bZ)
 (a3bU 0x86545647706543286587253768312213140a968754320191980552d0ea86402d9680aa5da15084c1a5a214d433aa11883183029a6875413206725052031210c0c02a4091048838007e0a9) a3bZ)
 (a3bU 0xace2912050ec60a90cae90eb2a68d064284621370ec4026a8aa30426e1d8840d51546044dc3b180a292c0a109b876310452581411350eca824605a61426a1d94508c0b4c244d43b2909a02a74909a87651234054e911350eca426808111426a1d9448d01022244d43b2909a024a2509a876512340494491241102c02a0460850438007e188) (a3bN a3bZ
 (a3bU 0xeac0ca806ace304ae8a2a50e26484628c14052111210c0c0294088862038007e00a) a3bZ))
 (a3bU 0xe610c2a0ca8e92b0c7082c4cf24e70484622a152f0ca460288c7012a5e1948c41118e015cb43aa18091daa04b96875431023b540552d0ea648205b6112a5a1d4c8500b6c2154c3b2990a01c4504a9876532410388a05530eca64280618c12a61d94c9040c318154c3b2990a0153244a98765324102a6485241102c029108a054038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xecaf0e0ca68e42d0ac90e2a464a2828461809405241121090c02a2094038007e00a) a3bZ)
 (a3bU 0x38065056487371623682787531415223140a978643125090110572ed06842a120110aa61d950c8424b1815cc3b18a9203a5282a986713254074a4858034092110a0c10a0894038007e0a9) a3bZ)
 (a3bU 0x6587405812738746645746275611323421009b8763512405af803730cea62840b468066a1d914c481c6b00dcc3b2a01893f64819a8674513027ee483241121090a088c062050438007e0a9) (a3bN a3bZ
 (a3bU 0xe0ca8caca506e8ca48ae68ec6248462201221141082c02a0891088461038007e00a) a3bZ)))
 (a3bU 0x60158a3972405377654785693468546372413120ab867451320179811570ce8a62402f3012ae19d14c8405e6015d43b2a09900bca08ba876543120179409750eca864202f280aa5a1d504c806948454b43aa18900d2904a96875432101a520534ed0462a8023222269da08d4500464424d3b411aa0808c882a978632154011909152f0c64a280232112a5e18c950404642154c33aa1908122448a9867542310244889530cea8426048910a6a1d914c840911444d43b2291881222849a876452130244504c02a209406404a038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce808ce0ca8b04ccae6f046aa624462281805409221140c02a4088851038007e00a) a3bZ)
 (a3bU 0x73046757045656748215668217214531230a986754231095120952f0ca468031b9212e619d508c421fa224d3c329920848a2849b76853240188a4898054031110c0c10a2064038007e0a9) a3bZ)
 (a3bU 0x870354606250564768474652576123142130ab8673024515b7821570ce6048a2dde84269da15048c1bac2854c3b2990a0349510a98765243106ec521241102c0291088460448838007e0a9) (a3bN a3bZ
 (a3bU 0xe06c40ca8acee2c2ceae90c42a86428461403209140c08a108c060452038007e00a) a3bZ))
 (a3bU 0x100c6ea8c6b4292eca82aea4ece469042468201370eca028647b70426e1d94410c8f6e044dc3b280992287a109b87651032450f41134ed0a824609d214269da14508c13a42454c3b29a108220510a9876543210440a11530eca684206d1242a61d950c840da24454c3b29a108139450a9876543210272891241102c0260854048438007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xb0c6c4e80cae2cecb3062e48422a66481421241110c02a2094060850438007e00a) a3bZ)
 (a3bU 0x770654706485354868261542871321451230a987654210390c90352ed0a642091fd1066a19d4c805254180d4c3b2a1081c6c2819a7685320149624838094052211110c0c10a4038007e0a9) a3bZ)
 (a3bU 0x74654767635486725413682514132253100a987654321061540552cf0a628410e610ae61d94904c22fa815cbc328a1904122829b786531420678485803211140c1092088864038007e0a9) (a3bN a3bZ
 (a3bU 0xc0a46e8e70c8aa28c86a4e2ce28264a4012031210c0c02a1090488864038007e00a) a3bZ))))
 (a3bU 0x7561483645798065432657786578312932211409a78650214320d82134f0ca4028641b02269e1948410c836024d3c32810a18fba109a7865201431f741134f0ca420863ee812a61d95084c03ac2854c3b292098075848a98765214300eb08934f0ca286403f524269e19504c807ea444d3c32a18900fd4849a7865143200f08a134f0ca826401e112269e1950c4803c22254bc328a190104310a978654132020861152f0ca86240410c12a5e19450c802d92854bc32a099005b248a97865431200b6489203140c02a4050438007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xace0c8ae8c4e24ce8c6f026a268464a2018034212050c0a0892064051038007e00a) a3bZ)
 (a3bU 0x52634897754667715617456354113243200ab78640352183382156f0ca04862db28426a19cd4490165c884d3439289a02e08909a78634251083a8a1084c02a0894064051048838007e0a9) a3bZ)
 (a3bU 0x8706534056206457146476283172113432509a7862345105f7805530ec64a820bee80aa5da15084c17d42154bc32299082e04829a8765423105c0605241120c02a1088850849038007e0a9) (a3bN a3bZ
 (a3bU 0xe8acace60ca8ae864eb084e42642862c12111210c0c02a0494062048838007e00a) a3bZ))
 (a3bU 0xc08e2a9306f0d28e46eac4c6286e8a6a44220156d0e2a460899300aada1c548d0132600dcb3c22918096ca02b96784523102d940352cf04a68026f180aa59e094d040de300d4c33a298901ca502a9867453102394a0334f0c8a6420608a0a69e1914c804c1140cd3b42299081f92429a7684532013f24832111210889408a064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8070c88b04ece70aa84e6e8ca62c442201805403211121088a408a054038007e00a) a3bZ)
 (a3bU 0x48155763706542574586978362263142310a98764530219a5809530eca86420efe112e61d9508c05ed2224d43b2a1900cc3284a987654231082c489405211140c02a4092062038007e0a9) a3bZ)
 (a3bU 0x706350654053763657527687623421231140a987654321087f80552f0ca682410ca10ae61d94d04821e28155bc3299208400282ba78653412059a485409221110c0294088864038007e0a9) (a3bN a3bZ
 (a3bU 0xe900a6e08cb0c42eca90ca84c6a4482261803441209110c08a4088452038007e00a) a3bZ)))
 (a3bU 0xc830e4eca900ea86eca886d0d0e4a6a24642172f0c86a204793012e5e190d4048f26015cbc321a8109d9a04b97864352013b340552ed0a64820676112a5da14c8500cec2154bc32a19081e3484a97865431203c6905350eca86420668c126a1d950c480cd1814d3c32a19081262449a78654312024c485221140c02a4089051038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10a2eb0e0c8a6ec8d0844c702c4684622a18032091050c0c04a1092064038007e00a) a3bZ)
 (a3bU 0x870654361038265765387256178214352140b9876351204969805730ec8a2406f4680aa619d0c8541c2c2154c3b2a1908427282a9876543210692485241102c02a109088a062038007e0a9) a3bZ)
 (a3bU 0x870653467540625716487234167211324350ba86753421077d805750cea68420ef680aa619d5084c16f42154c3b2a19083bb4829a876543210636505241120c02a088906104c038007e0a9) (a3bN a3bZ
 (a3bU 0xcea068ae0ca86d08e46c8c64648242e2a1403221141084c04a108c050838007e00a) a3bZ))
 (a3bU 0x60a922ed0ed0aeca84870cd04a62ea4428260174ed08624a09b3022e9da10c8541366025d3b42189281e6a08ba7684321503cd40952ed06482a083a422a5da0c851410748254b3c1920a81ba888a967832145037510952f0ca864209c1222a5e19508c41382424d43b2a19082833089a876542310506609084c02a408a05044c038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xa090ce6d0ce8aca8a46eec4a4242866201221140c02a0491088864049038007e00a) a3bZ)
 (a3bU 0x7065450864362187761976874323212143509b8765423108af803730ec8a462115e806a61d88550c17fb00d4c3b2a11883f84419a8764523107f0483211109084a2094064052038007e0a9) (a3bN a3bZ
 (a3bU 0xb0c6e0ec8ec8a6ac8e6aca862846424201209141084a2091088264052038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLRRLR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8c30aeca6ed0c82a4d04e8a464682a201241120c02a0891088461054038007e00a) a3bZ)
 (a3bU 0x7805436058426643754387432871231251609b7864120537b180936f0c6240a925681269a1d0854c1754224d43b2909a03fb504a987653241066e889241102c029046045104a038007e0a9) a3bZ)
 (a3bU 0xcb00c4e28c92ae6e4c930a52ea5026482a261530cea842607da10aa619d50840cfb420d4c3b2a1900abb602a9876543210576c03730ec4286a0ab120ae61d8850c1556240dcc3390a1a8218442b9867214305430883370ec2486a0ab0a0a6e1d8490c1556140cdc338921a82182429b867124305430483821441209110a4062038007e188) (a3bN a3bZ
 (a3bU 0xca0ca0ce6a48ec62ce2f04828464682a18054091210c0c02a0894061038007e00a) a3bZ))
 (a3bU 0x50eca08f0cae08ca62ecc4690cf024826264a1350cea8624091b0126a19d50c8412360154c3b229890246a04a987645321048d405530ec8a6420739212a61d914c480e724154c33a299081ac444a9867453120358885350eca864206b0a126a1d950c480d61414d433aa19081ce2449a86754312039c4852111210c0c02a2064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xae0ca80704ca6e8d06ef048c68c42422a1803421209141084a2091064038007e00a) a3bZ)
 (a3bU 0x213658770645836484571487354356211209a7685324018d9089730eca846210d5212a619d50c806372224d43b2992084bd3049b87653240162a509805403211140c10a204c038007e0a9) a3bZ)
 (a3bU 0x870653406355864785457334817211423260ab876234510843805570ec468a20eca80aa619cd085417d42154c3b2a19084244829a876543210596485241120c02a0889061050838007e0a9) (a3bN a3bZ
 (a3bU 0xceae0ca60ca8ed04ecb0a84e4682284261803421205140a0892064049038007e00a) a3bZ)))
 (a3bU 0xeca90ca62ea50ecac866e8c290e6a64284201350ec8a64205f300a6a1d914c804be600d4c33aa189017d902a98675431022fb203730eca4286055920ae61d948500cab240dcc33a9209813e442b986752410327c883370ec682a4055ca0a6e1d8d05408ab940cdc339aa09013c2429b867354102278483421109090c08a2064038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce80ac2e8eca42d06a8d0e6464a28462018034052090a0a2094064051038007e00a) a3bZ)
 (a3bU 0x8750435677065443867362687233241211509a87645321096180352f0c86420ad71206a61d851480da6a20cd43b29890235d3019a78641250381e483421211109084c04a2054038007e0a9) a3bZ)
 (a3bU 0x703650654056725348543772483412321160a987654321074b80352cf062408ad3a106e5e18114c49d0240cdc3b11a8a039a3019b67842051365e483441209110c08a4088452038007e0a9) (a3bN a3bZ
 (a3bU 0xca0cea6c6eac6f0e490e48648268242a1803421205140a088a064051038007e00a) a3bZ))
 (a3bU 0x100a2cc8eb0e0c86b0ca8a4e310a4ec64842261530eca86042a4a812a61d950c8054950154c33aa1188257844a98675421304af08572f0ca64820a31212e5e194c8501462415cbb4299200a40444b9768532041480885370cea468206b4c126e19d48c500d69814dbc32921881432849b786524130286505803241110c10a204c038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce8aecc8b0e46c2ea90324e626a4486201803409211120c10a0894060438007e00a) a3bZ)
 (a3bU 0xe0c6a0ca8ae4c6ca68d06a4c84264228e12031410a0c02a089106044c038007e00a) a3bZ)
 (a3bU 0x576706540369786184842678612123423150a98765432018d940552f0ca46280c4520aa619d5084c20ba214d43b2920984643029a7685231405da4858032211090c0c08a4051038007e0a9) (a3bN a3bZ
 (a3bU 0xca0ca0c6eaec6284ece304828464862a18054092210c0c02a1090854038007e00a) a3bZ))))
 (a3bU 0x3450268971087650795483697537665471241320ab6870214531e184156d0e4028a63c3042ada1c84114c7860455b3c0109aa0faa20ab6782013541f542156cf04206a83ea8226a19d484d0028c904d4339289a00519109a8672153400a321152d0ea86420416282a5a1d14c84082c4854b43a1a908105888a98763542100f2a41530eca684201e5442a61d950c8403ca844d3c32109a80f84609a7862413501f08a134f0c4286a03e1122a61d8d508406e19054c3b29a1080dc310a98765432101b8611082c0290450848438007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcae0cae10cb08c684ec6f04886424262a1805409221110c02a089404c038007e00a) a3bZ)
 (a3bU 0x36498517566487723575283461224131500ba7684320518bb80974ed0a64082f02812a5da0c851420ac8254b3c190a283bb8849a78654231093e509084c02a409108a06044c038007e0a9) a3bZ)
 (a3bU 0x503267878465763346521875716141322400ba68740352166b82174d0e806a42b6a84269da1504c819942854c3b2a0918334510a9876523410666521241102c0290889060448838007e0a9) (a3bN a3bZ
 (a3bU 0xec60ca2e8ecb04e84ce2c8a6842a6462018054032411109408886044a038007e00a) a3bZ))
 (a3bU 0x108eca0cae82eb24c70ca88a2d086e44626420136d0e2a68049c300a6da1c54d08138600dcc3b229180a6aa02b98764523104d5403530ec4a860252580aa61d8950c40a4b00dcc3b228990212442b987645130242488334f0c8a6420730a0a69e1914c804e6140cd433a291881f72429a8674523013ee4832091110a0a2094064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x608e2ae0ca8ac4ed0a8f042cc482a64261805403211121088c0894064038007e00a) a3bZ)
 (a3bU 0x65426780143775252786975864324151630a986754210362d083730ec24860b305206e619c490c1623220cd43b10a182cd52819a86721430592c483841405209110c08a2064038007e0a9) a3bZ)
 (a3bU 0x57620587356846475584694867431231120a98765432105f340352d0e2840a7026106e61d940d04a29a80dcbc3200a99403281b967842053165e483841209110c0892088464038007e0a9) (a3bN a3bZ
 (a3bU 0x102d08ee0c8a6ec450c8ce682a8644622a18032091050c0c04a2094061038007e00a) a3bZ)))
 (a3bU 0x10ca86b08cee0ca86d04af0cb0e64c6424228134f0ca6802487701269e194d04090ee014d3c329a00921ca049a78653410243940552f0ca84620551212a5e195084c0aa24154c33aa1188205444a986754213040a885350eca864205c4c126a1d950c480b89814d33c2a11881a02449a6785421303404852031410a0c02a4051038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xa070a2caf086ca8e64a4d02ec4628482018054032411090a0a1094062038007e00a) a3bZ)
 (a3bU 0x765064560354878724721614867134221350a987654321097580572d0ea248611e510aa61d94904c1da18154bc329209836d282a98675431206ca4854032211090c0c08a1094038007e0a9) a3bZ)
 (a3bU 0x82466745706543567861382175153132240a98765432107bf805530eca86420f7a80aa619d50c481e5a214d3c322989033d282a987654312064a4852111210c0c02a0894062038007e0a9) (a3bN a3bZ
 (a3bU 0xeca8ca6e0ca88cee64d08e442642862a1221141082c02a0891061048438007e00a) a3bZ))
 (a3bU 0x10c4ee0ca90eac68ce2a68d12286ac28a46241530eca86042ae6812a61d950c8055cd0154c3b2a11881bf844a987654213037f08572f0ca46820ad1212e5e1948c5015a24154c3b2a190821b444a9876543120436885370eca48620aa0c126e1d94904c1541814d43b2a19081732449a8765431202e6485803221110c10a4054038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xcace66508cea8ccea8870ae8642a42201811203109084c02a2094061038007e00a) a3bZ)
 (a3bU 0x650763704825664187864156827435211230a978653214090090552ed06a428120110a6a1d8c945018b1814d3c32990a044e2829a76835214089c4858034112091410a0c08a1038007e0a9) (a3bN a3bZ
 (a3bU 0xeb0c80ca8d0e644ace8a86ae26464282012111090c0a2090488264052038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLRRL : E19B.Tree :=
  a3bN a3bTLRRLL (a3bU 0x7085436065475694832268563817917531213240a9876450321179811530ec8a60422f3012a61d914c8045e60154c33a290818bba08a9867451203177409530ce8a20462ee80aa619d14c8405d42454c33a291880ba844a9867452130175085530ec8a64202e5222a61d9148c405ca4254c3b2290980b9482a9876543210136611530eca8462026cc12a61d95084c04d98154c3b22990808b288a9876452310116509530ec8a426022ca0aa61d950c8402792454c3b2a118804f244a987654213009e485241120c02a208c038007e2a7) a3bTLRRLR

set_option maxRecDepth 100000 in
private def a3bTLRRRL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10e868ee08ca6ceb064cec4642a46a22812211030c0c02a4090889060438007e00a) a3bZ)
 (a3bU 0x7065430862568572276763238473211441509b8763514207fb80372f0ca62480ff68066a1d914c841c9b00d4bc3229900bed4419a8765430217da483241121090a0494062050838007e0a9) a3bZ)
 (a3bU 0x10ace0c86ac0ea8710e8704c286c250426824a1530eca86402b17012a61d950c08562e0154c3b2a11881f1484a98765421303e290552ed0a648207a9112a5da14c8500f52214d433a992082443049a867532140488605530eca84620750a12a61d95084c0ea1414d3b42992082572449a7685321404ae4854032211110c0c10a4038007e188) (a3bN a3bZ
 (a3bU 0x102c908e0ca68e4ccb06ec42a46462a2812111410a0c02a089208c060438007e00a) a3bZ))
 (a3bU 0xe0ca8610c4aeb2290ca2eb0870e864642824c136d0e2a86048d700a6da1c550c811ae00dcc3b2291809c1a02b9876452310383403530ec4a860259980aa61d8950c40b3300dcc33a2989022e442b986745310245c88334f0c8a4620650a0a69e19148c04ca140cd433a2918818a2429a867452301314483211121088a2094064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x4cce6e0ca8b04ccea4b084ea682428261803421241108c40a1092048438007e00a) a3bZ)
 (a3bU 0x306852497687164457172364573152431200ab786230541869811570ce6408a32968226a19c490d4172c844d34390a1a83228889a876324510870891084c02a0490864052048838007e0a9) a3bZ)
 (a3bU 0x508746387438765563825675472213214100a978654320182f80552f0ca86402bc680aa5da15084c1772214d433aa099032b3029a6875423107e0505241121082c02a1094048838007e0a9) (a3bN a3bZ
 (a3bU 0xeb0c60ca80e6cce86e4cc46e48246228a1221141090c02a409086044a038007e00a) a3bZ)))
 (a3bU 0x10e86ac26caf00ac4f08d048ce86d0428462a136ed06028a453f0426dda0c41148a7e044dbb4180a2914ea109b76831045229d41134ed0a8246053614269da14508c0a6c2454c3b29892013a510a9876513240274a11530eca68420515242a61d950c840a2a4454c3b29920814c290a9876523410298511241102c0288460448838007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8ec04ee0ca8acf0ca866f0aca462682241803405241108c08a208c061038007e00a) a3bZ)
 (a3bU 0x61605470487356725568428176324512130a9786534210959105530eca64802dcd80ae5da148c50205a215d43b29209849b302b968754132063c4858114032090c0a2094051038007e0a9) a3bZ)
 (a3bU 0x76453276569483614672345817312154200a9876325401713805530ec64a802e2280aa61d950c841c2a214d43b2a1890353282a98765432106ea485221141082c02a0891061038007e0a9) (a3bN a3bZ
 (a3bU 0x8ec10cee0ca8c6b06e4cace464a2426281421241109082c02a2089050438007e00a) a3bZ))
 (a3bU 0x60a4d30e8ead0ce8ae4c8cae70a8642428620156f0ca68024643012ade194d0408c86015d43b2a1809190a04ba876543102321405530ce864a204ea412a619d0c85409d4814d343a11a8813a8849a68742315027510534f0ca6824064d11269e194d0840c9a2154c3b2a1890193244a9876543210326485082c02a2094064051038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xae8026eaca8ec4aca928e506c426846201821441211108a4090262050438007e00a) a3bZ)
 (a3bU 0xe0ca60ac0ca868ceec46e64c42868242a1803241084c0494088862051038007e00a) a3bZ)
 (a3bU 0x705610654346785476782676128243231150a98765243018cb805530eca4860319280aa619d508c421b22154bc32a19082e4282a98765431207e04852211030c0c02a0891064038007e0a9) (a3bN a3bZ
 (a3bU 0x806ea88ad0e448ec2c6a6c8ec6ae4422018054032111210889408a064038007e00a) a3bZ))))
 (a3bU 0x8762915047563706548326364829832713421150a9876543021213809530eca8640242700aa61d950c84084e00d4c3b12a1880ef884a98762541301df105530ec4a82063be2066a1d8914c403bc224d43b1228980778429a8762451030ef083730eca486203bd212e61d94904c077a415cc3b2920818ef481ba8764253100ee889750ec84a2601dd10aea1d909440c3ba20cdc3b2a19081153049b87654312022a605370eca86204454c066e19d508c40361224dc33aa109806c2429b8675421030d8483421240c40a2051038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeb0c604a0ca82aea8ecd0e242846c84261803211140c10a048c060852038007e00a) a3bZ)
 (a3bU 0x74583667510654267847378621122433150a9876452301843805530ec8a4620ece80aa619d1448c18cc2154c3b2a190849e4829a876543210760485241120c02a208c061050838007e0a9) a3bZ)
 (a3bU 0x507641876876543125656435624322413100b978654231061f80572f0ca86402c3a80aa5da15084c186c2154c3b2289902d8302a97865413205b0505241120c02a2094089048838007e0a9) (a3bN a3bZ
 (a3bU 0xaed086eca8ec6ac8a6ea86c4264228401241102c029088a061054048438007e00a) a3bZ))
 (a3bU 0xe60ac500ca8ed308ae2c650c90826e822644a1730ce8a60429b3012e619d14c805366015cc33aa18109dba04b98675432013b7405530cea846205ba112a619d5084c0b742154c3b2a190826a484a98765431204d4905530eca8642071ca12a61d950c480e394154c3b2a1908151244a98765431202a2485241120c02a108c062038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xd08ec6e08ca70e8704d046cea4682422a18054032411090a0a2094061038007e00a) a3bZ)
 (a3bU 0x14677385758642766543649832352241100a98765432109ab803530eca40682bce106e61d894c10579a20cdc3b082a194cd2819b8765421037fc483409211120c10a0894060438007e0a9) a3bZ)
 (a3bU 0x456780756706546853825686723321231140b986754230189b805530cea26840dbe10ae61d9504c81aca4155c3b292098408282ab8675241305d2485411221140c02a4089060838007e0a9) (a3bN a3bZ
 (a3bU 0xace0cae0c8aa4d0b0e6e704c8624462281811405221140c02a4088851038007e00a) a3bZ)))
 (a3bU 0x100e8c4a6ad2e88f0acca870a6e8ec42624420136ed0a864024d300a6dda150c8409a600dcbc31a9200946a02b978635241028d403530eca862407e640aa61d950c408fcc80d4b43a9a100950602a96875342102a0c0372cf08a24607dd10ae59e114480cfba20cdb43aa10981f82829b6875421033f05031110c0a089206404a038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe086ece0ca906c862ec30e64a628c244a18054092111210c0c02a0854038007e00a) a3bZ)
 (a3bU 0x862706534067456715845618274341512230a987654321096f80952f0ca86420f79212a5e1950c84182a224d43b2299083d33049a7865432108884894052211110c0c02a4052038007e0a9) a3bZ)
 (a3bU 0x705430654638471182358767258621231540a987652430179f805530eca48602f3a80aa61d9504c81e2a2154bc32a190833e282a98765431207164852031210c0c02a0891064038007e0a9) (a3bN a3bZ
 (a3bU 0xec80ca80ac8e4cf06eb0e6c46a424622814032051090c0c04a4092061038007e00a) a3bZ))
 (a3bU 0xc8e30aa6cf0728aec68aa4cc2e5124642820152f0ca02468abb042a5e194408d15760454bc328099229da10a978651032453b41152f0ca82640562142a5e19450c80ac4244d43b28a1181b44509a876541230368891530eca48620aa4c42a61d9508c41549844d43b29a0901862509a87654312030c491241102c02a0894050438007e188) (a3bN (a3bN a3bZ
 (a3bU 0xeca0ca804aec82ae26eab0e626486428c1403241109084c04a2089054038007e00a) a3bZ)
 (a3bU 0x765065470682458624371614873314213250a978653421090580552f0ca648211e510aa61d9484d01d498154bc32909a02f6282a98675423106a4485409221141090c02a4090838007e0a9) (a3bN a3bZ
 (a3bU 0x90eca0ae6cea86ca868e86ae6244c22401241121090a2090288460854038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLRRRR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x120870e4cacb082aec2ec4ca8224866a401084c02a089108c06105404a038007e00a) a3bZ)
 (a3bU 0x865706534057463547382584372324121160a987654321093380552f0ca84260f5920aa5da14c8501762214d43b2990a03a33029a768524130918485403241109090c08a2054038007e0a9) a3bZ)
 (a3bU 0x10e8a64b0ece0ac8c70d29028c722e624284a1350ec8a6420af700a6a1d914c8055ee00d4c33aa109817d842a98675421032fb083530ec2468a0a7920aa61d848d0154f240d4c3b091a28217442a987612340542e883350ec4268a0aaca0a6a1d884d01555940cd43b109a2825d2429a8762134054ba483421211108c08a2064038007e188) (a3bN a3bZ
 (a3bU 0xece0c6a0ca88caeeb0d0ea886244242618054032410a094089060450838007e00a) a3bZ))
 (a3bU 0x90eac0ae6d0e0ca86c6b0ce4b2704e4624228134f0ca6802496301269e194d04092c6014d3c329a009257a049a7865341024af40552f0ca846204ed212a5e195084c09da4154bb42a11881a7444a976854213034e885350eca864208fcc126a1d950c4811f9814d33c2a11881a12449a678542130342485221141082c02a4051038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xee0ca80704ca6f0ea650a2ec68ac4422818034212051090c0a2091064038007e00a) a3bZ)
 (a3bU 0x738260645057632177523984172154231460a9876523401995805530eca28640e9e10ae61d94c90417b2215cc3b2a19084c5282ab876524130828485403221140c20a4091060838007e0a9) a3bZ)
 (a3bU 0x706350654438765187647688317214132250a978652341086980552f0ca468210ce80aa5da14d084175a2154c3b29a1082fc302a97865432106405052211110c0c02a0894048838007e0a9) (a3bN a3bZ
 (a3bU 0xaec0cea6cae8c2b04a24906e2486486201809403241110a049206084c038007e00a) a3bZ)))
 (a3bU 0xe0ca86cb3030eb284ce86aac24ca864628420156cf02a840672f00aad9e05508c0e5e00dcb439aa100929a02b968735421025340352cf08a46026f580aa59e1148c40deb00dcc33a289181ca502b9867451203394a0334d0ea82640614a0a69a1d504c08c2940cd33c2a09901832429a6785413023064832091410a092089064038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0cea86508ec8f030aca308e2a48664201805403211121088a2094064038007e00a) a3bZ)
 (a3bU 0x83560654685736742368797432421231150a987654321088f403530cea02864d76106e61d814c90629240dd43b1a88123fc281ba8673510246b0483805211120c20a088c060438007e0a9) a3bZ)
 (a3bU 0x806753456714765645382675271212341300b9867542301765805730cea84602ece80a6a19d5084c19fc2154c3b2a118831c4829a876543120760505241120c02a208c061048838007e0a9) (a3bN a3bZ
 (a3bU 0x10a20ca0aec86cae4eca6f042846c462281811205109082c02a2094061038007e00a) a3bZ))
 (a3bU 0xa08d2e470d02e4ec8c702a46ee70a82648a201750ec8640a2727022ea1d90c0944e4e025d43b218128a63a08ba8764320514c7409350ce6482a04a24226a19cc85140944824d3439920a81478889a68732145028f10934f0ca8462072d12269e1950c840e5a2254c3b299208264248a98765342104c8489084c02a0494064052038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xe0ca80ca4ca6ee8c8cee847064282642a12031210c0c02a0891061050438007e00a) a3bZ)
 (a3bU 0x897065234065346184531724753112435260ab7865403218d581156f0ca80462c3e8226a19c8d4501684844d3439928a02d0888a98762354108e4891084c02a4092062054048838007e0a9) (a3bN a3bZ
 (a3bU 0xc60ca0a8cecae64e6ce70c4842a642281803405221110c10a4088854038007e00a) a3bZ))))
 (a3bU 0x70654638a9542249583764754768753263211100ab7682130541a380956ed0426a0834700aadda084d50068e00dd33c09182a0d1a04ba6781235041a340574cf0246a80346806a61d950c0844c30254c3b2a1900898602a9876543210130c0352f0ca84620281212a5e195084c05024154bc32a10818a0481a9876542310106889530eca8426020d10aa61d950840c41a20cd43b2291880a03049a876452130140605350ec8a4206280c0669e19148c40419224d3c32290980832429a786452103106483221141090a4052038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc06cea8d0ea6ca864ecb084e846a242201805403241121088a1094062038007e00a) a3bZ)
 (a3bU 0x73656756385476254573158127124234100a98765432108df409530ec8a462119e412e5da1508c4252a224dbc32a1180ca3284ab6785423105fc4898051210c0c02a2091064038007e0a9) a3bZ)
 (a3bU 0x17566473706456582854727684342215130a98765432106bf80352cf062408ad36106e5e18914c05ae240cdc3b09a128358301ab678120453660483405209110c08a4088452038007e0a9) (a3bN a3bZ
 (a3bU 0xea8c6ace0ca890ee2b02ea826424864c12411110a0c02a0894062050438007e00a) a3bZ))
 (a3bU 0xe0c860ca8eca930650ca6430ee62d02a424681530eca860249ff012a61d950c4093fe0154c3b2a1809275a04a98765431024eb405530cea864209d1112a619d50c4813a22154c3b2a190815e304a98765431202bc60552f0ca86420504a12a5e1950c480a094154bc32a1908205244a978654312040a4852211030c0c02a1094038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xaceeac8cb0eca6b042c270e42486648201803405209140c08a208c061038007e00a) a3bZ)
 (a3bU 0x65756830657457662851931827412321340a98675421037c7083530ec24680b319206a61d848d01623a20cd43b109a02ccb2819a87621340592e483841405211108c08a2064038007e0a9) a3bZ)
 (a3bU 0x687250578706543846326177146143123250a96785432108b580552cf0a86420c1680aa5da150c841e5a214d433a298902d6302a978654321071a505241121090c02a089404a038007e0a9) (a3bN a3bZ
 (a3bU 0xeb08c0ac0ca84aee68a90e6462448262c1803209120c04a2094064049038007e00a) a3bZ)))
 (a3bU 0x4e930ac0ac30f0ca86e2aac490ce6462864201370ce6a840259700a6e19cd50840b2e00dcc3b2a118098ca02b9876542310319403350cea8246062a10a6a19d50480cc5420cd43b2992009876029a87653241030ec03750ec8a426060110aea1d914840cc0220cdc3b2298901942829b876453102328503209140a4092062049038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x6cccaf306844ae62e6c8ca2a2842846018032111210c0c04a409088a038007e00a) a3bZ)
 (a3bU 0x703610654368756572187685732425231140b986752431097b803530cea62804c4a106e61d9450c0988240d4c3b291882489281b986752310468a483421211140c04a208c060838007e0a9) a3bZ)
 (a3bU 0x6750254877065357668351157684123132409a8764532107c7803530ec86420ad6d206a619d0c4815cfa20cd43b219082b5d2819a867431205742483421209111084c04a2064038007e0a9) (a3bN a3bZ
 (a3bU 0xc2e0ca88d0a6ae48e30ea64648a4226c1803405221140a088c061052038007e00a) a3bZ))
 (a3bU 0xe0a8d0300ca68ce8acea4aecf0265246426281370eca02486a670426e1d944090d4ce044dc3b2809a12bca109b876510342579411350eca824605521426a1d94508c0aa4244d43b28a1182a94909a876541230552911350eca2846062d1426a1d95048c0c5a2454c3b28a190220250a9876541320440491241102c02a0860454038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xec48ca8ecf0ca46a6e88ea2a2662484014031090a0c04a108c064052038007e00a) a3bZ)
 (a3bU 0x805715877046358652852673861432213140a987654321091540552f0ca8624112620ae61d948d042442215cc3b29a09042b302a967852314059a4858032090c0c08a2094051038007e0a9) (a3bN a3bZ
 (a3bU 0x86d04eca0e6ce6cce8c90eaa248622a41241120c02a1094088460851038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTLRRR : E19B.Tree :=
  a3bN a3bTLRRRL (a3bU 0x40531679886379576544328624567581422113009b67803245115f84136cf06048a22bf0426d9e0c8114457e0455bb40192a08e6a20ab7683025411cd42156ed0640a8239a82269da1084d4059c904d3b41209a80b39109a76821435016721134cf08426a0172282699e0904d402e4484d33c10a1a805c888a9876354210162941530eca684202c5242a61d950c84058a4454c3b2192880e5460a98763425101ca8a1530ec648a20395122a5e18d508407219054bc329a1080e4310a97865432101c8611084c02a0850448838007e2a7) a3bTLRRRR

set_option maxRecDepth 100000 in
private def a3bTLRR : E19B.Tree :=
  a3bN a3bTLRRL (a3bU 0x578362487651238a796581765437642541321009b76832105411980936ed0642a0823300a6dda0c8550046600dcc3b22981088ba04b9876453201117405730ec8a642022e806a5e1950c8404544254bc32a189008a882a9786543102115103530ce8a604213d812a619d14c80427b0154c33a2990804f601b97685432100f888972ed0a862401f110ae5da150c4083e220dcc3b229908084304b9876453120108605730ec8a6204210c066d9e1508c402b1224db3c2a10980562429b6785421030ac4832210c0a4092051038007e2a7) a3bTLRRR

set_option maxRecDepth 100000 in
private def a3bTLR : E19B.Tree :=
  a3bN a3bTLRL (a3bU 0xa8530cec8a6512912ec6ca65024ea72eca226240134ed00642a810f08269da0c0855021e084d3b41900aa043c089a76832105408780934ed00642a810a88269da0c08550215084d3b41900aa042a089a768321054085409530eca8642005a282a61d914c8400b44854c3b21a908016888a987643251002d10934ed02864a009548269da104c94012a884d3b42189280255089a76843215004aa09350ce2864a00312826a19d04c940062484d433a1892800c4889a867432150018909350ce2864a00d91826a19d04c9401b2284d433a189280364489a86743215006c88952ed02864a0104c82a5da104c9402098854bb4218928041308a9768432150082609530ce2864a005ca82a619d04c9400b94854c33a18928017288a986743215002e509205082c0248438007e406) a3bTLRR

set_option maxRecDepth 100000 in
private def a3bTL : E19B.Tree :=
  a3bN a3bTLL (a3bU 0x100ea862a6f42d28875304eca86b0e25082acc4420136cf0240a860bf0226d9e049410c17e024db3c092a0182fc029b67812543005f80372d0e420a860be822e5a1c85410c17d025cb4390aa0182fa02b968721543005f403530eca864200ea422a61d9508c401d48254c3b2a109803a902a987654210307520352d0ea80642041822a5a1d50c0840830254b43aa1900810602a9687543210020c03530eca86420071222a61d9508c400e24254c3b2a109801c482a9876542103038903530ce8a64200e1122a619d148c401c22254c33a29098038442a9867452103070883350eca864200e0a226a1d9508c401c1424d43b2a10980382829a876542103070503350ce8a64200709226a19d148c400e1224d433a2909801c2429a8674521030384831210c0a2064038007e406) a3bTLR

set_option maxRecDepth 100000 in
private def a3bTRLLLL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xceae0ac40ca82cee8c630e6426846842a1803421205140a408a060851038007e00a) a3bZ)
 (a3bU 0x175805277046353862264787624624313150a9678513420911085530eca8640311580ae5e1950c48245a4154c3b289a10400302a97865321405a8485803409221140a4088851038007e0a9) a3bZ)
 (a3bU 0xeb04c0ca908c3452e6c48aeac46a2e6282640136f0c8a6402b0f00a6de1914c84161e00dcc33aa19009e8a02b98675432103d140352d0e8a46027a180aa5a1d148c40f4300dcc3b229188191302b987645230132260352f0ca86420644a0aa5e1950c804c8940d4b3c22990820a242a96784532014144832411090a0a109208c038007e188) (a3bN a3bZ
 (a3bU 0xe90ac04c0ca882e62eae50a62646a842c1803221140c04a4092060849038007e00a) a3bZ))
 (a3bU 0xac490ee906ad08ce86caca28ae43026244601370ec602a845c30426e1d8c41508b86044dc3b180aa122ba109b876310542457411350cea826406721426a19d450c80ce4244d43b2989202265109a87651324044ca11530eca684204d5142a61d950c8409aa2454c3b29a108229290a9876543210452511241102c0290860448838007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe0caa0c708ed0e62ce4a4f02824a642681803409241105090c04a2090838007e00a) a3bZ)
 (a3bU 0x62056036487574564967158147413521320a976853240190d089730eca6480321d212a61d9508c425e9825cc3b2a1180b74284a9867542310914489803405211140c10a208c038007e0a9) a3bZ)
 (a3bU 0x6875103847273654146726565433425121009b876351240599803730cea62840c6e806a619d50c8418d300d4c3b2298903ed4819b7685421037d0483221141090a4088860452038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca8c0ae904e86e4ce8c662844622a14052111210c0c02a2088854038007e00a) a3bZ)))
 (a3bU 0x527606537870654174635438569874134312120a978635421023f11152f0c6a482047e212a5e18d485008fc4154c3b1aa1080ca848a9876352410195089530ec6a428032a10ae61d94d08408fa845cc3b29920811f504b987653214023ea0572f0ca68420329122e5e194c9040652225cbc32990a00ca4429a8764352101ee611350ec864a203dcc126a1d90c85407b9815d3c31a29080f7288ba7863425101ee50974f0c6842a03dca0a6e1d950c8406b9244dc3b2a11880d72449b8765421301ae485803421240c4092038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xec80ca80ae8cb0e6ec50e46c64a2462281403209141084c04a4092061038007e00a) a3bZ)
 (a3bU 0x647046587248633876364538754352121100a9687513402949083530eca864210fd806e61d94d040a53280d4bc3298a01408281ab87654320163e48380540922111094088864038007e0a9) a3bZ)
 (a3bU 0x57486365643978327565376524122413100b97865423106d980572f0c8a6402dae80aa5da15084c1b542154c3b22899031c302a9786541320684505221140c02a409108a048838007e0a9) (a3bN a3bZ
 (a3bU 0x10e0ca862c08caea864ea8e4242468a26c1221140c02a049108c060849038007e00a) a3bZ))
 (a3bU 0xcae0ca8ac930e6430ceb28510c2ea68242461530eca86204a0a812a61d950c0494150154bc3299208276484a97865321404ec90552ed0a846209fd112a5da15084c13fa214d43b2992081783049a8765321402f060534f0ca64820874a1269e194c85010e9414d3b42a11882332449a7685421304664858032111410a0c10a4038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcae0e6c2ac8e84cac88427308426a46201805403221140a4091060450838007e00a) a3bZ)
 (a3bU 0x675045766584376452518913872123423100a9876523410957085730eca6842135180ae61d950c481e1a214dbc32990a04c2282a987651243072a485803409221140a1090864038007e0a9) a3bZ)
 (a3bU 0x672053874704564638761561847154321320a98765432108b980552f0ca64280c1d20aa5da148c501e52214d43b2990a03c33029a7685241308b6485403221109090c08a4054038007e0a9) (a3bN a3bZ
 (a3bU 0x102c0ca0cea68cea84cf0ae6446a8286421805211141088c02a4092062038007e00a) a3bZ))))
 (a3bU 0x706543654a981879524641677435963283212100ab7683120541d380956ed0624a083a700aadda0c4950074e00dd33c09182a0e4a04ba6781235041c940574cf0246a80392806a61d950c0845730254c3b2a19008ae602a987654321015cc0352f0ca846202c9212a5e195084c05924154bc32a10818b2481a97864523100ba88952f0c8a426017510aa5e1914840c2ea20cd43b2291880c23049a876452130184605350ec8a4206308c0669e19148c40389224d3c32290980712429a7864521030e24832211110c0a4052038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8aeb0c80ca82aea6eced02626c46442818034212050c0a4092060851038007e00a) a3bZ)
 (a3bU 0x6081375537498563656712624572421431009b876504213753821370eca0642926a8426a1d9504c81a5c2854c3b2a1188404490a98765423106748a1241102c02a1060854048438007e0a9) a3bZ)
 (a3bU 0xcb08e0caa1126e48e2d0ea8cc9242e64228461530eca86240b0a812a61d950c8416150154bc32a1188276844a97865421304ed08572f0ca68420a1d112e5e194d048143a2154c3b2921882ae304a987652413055c60572f0ca84620af0a12e5e195084c15e14154c3b2a1908224244a9876543120448485803211140c10a4092038007e188) (a3bN a3bZ
 (a3bU 0xe8ca64ea0ca82ece2850ce846228c64a12111210c0c02a4090860448838007e00a) a3bZ))
 (a3bU 0xe0ca8a10c86c69304eecaea710cae46424228136d0ea2860498300a6da1d450c8130600dcc3b29a1009a3a02b9876534210347403530eca846025c980aa61d9508c40b9300d4c33aa190822e442a986754320145c883530eca82640834a0aa61d9504c0906940cd43b2289901802429a876451302300483241121088a1094062038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xee0ca80d068904e50ace8b026ac84422618054032211090c0c08a1054038007e00a) a3bZ)
 (a3bU 0x16736547704657568264945782245321130a987654321099d803530ec06a482e82106e61d8c09505d0220cdbc32a0811ccd2819b876542103806483421209140c40a1092060438007e0a9) a3bZ)
 (a3bU 0x84654756654793524738747652123231100a9876524301873805530eca48602bb280aa5da15048c1e2a2154c3b2a1188339302a9786543210654505221141082c02a109084c038007e0a9) (a3bN a3bZ
 (a3bU 0xca68ce046ecea8e6a8af2908642a422c1411209103084c02a4091062038007e00a) a3bZ)))
 (a3bU 0xac50e0830ece10a86ac32eca8ec6b086246241530eca86024757012a61d950c408eae0154c3b2a18091d4a04a98765431023a940552f0ca846204b9212a5e195084c09724154bb42a118818d444a976854213031a885350eca86420734c126a1d950c480e69814d343aa19081a12449a6875431203424852211030c0c02a4051038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeb086c280ca84ceac70c4e2244ae66281221140c02a049088a064051038007e00a) a3bZ)
 (a3bU 0x61297843654738246738765326523145100ba76853204187b80974ed0a46082f6e812a5da0c85141fec8254b3c190a2831b884a978654321093e509084c02a049108c06404a038007e0a9) a3bZ)
 (a3bU 0x706316489706457564862521847245321130a987654320176d805530eca68240ed240ae5da1448d01a922155bc329a10839e282b96785421306784854031090c0c08a1094062038007e0a9) (a3bN a3bZ
 (a3bU 0xac0ca0ce6a4ec862ed028e428644862a1803405209110c0892088464038007e00a) a3bZ))
 (a3bU 0xe08d28d26b0e0ca9084c6c30ef0428264426a1530eca86240a57012a61d950c8414ae014d3b42992081d58449a7685321403ab085730eca86420679212e61d950c480cf24154c33aa19081d8444a98675431203b0885350eca46820a50c126a1d948c5014a1814dc3b2a19081e12849b8765431203c2505403211140c10a204c038007e188) (a3bN (a3bN a3bZ
 (a3bU 0x10e0ca868c0ca4e28a8e4e62a422a6468c1241120c02a0491088860849038007e00a) a3bZ)
 (a3bU 0x18507460684377465672452817325421130a98765342108e7205530eca64802c5180ae5da1484d020c2214d3c329a090425282a96785214306ee4858114031090c0a2094061038007e0a9) (a3bN a3bZ
 (a3bU 0xeacce2ca90e8e24ca690684e84626a42018054092210c0c02a4091052038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRLLLR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeac86ace0ca84b08e4aa90e26448262c12111410a0c02a4090862048438007e00a) a3bZ)
 (a3bU 0x57620654583768765794848637431213120a987654321092740552d0ea682410fa10ae61d948d041c32215d43b29a090344302b97865324105d0505803209110c08a209404c038007e0a9) a3bZ)
 (a3bU 0xe702a8cf0e0ca86e8a50c6b28704c4c826421530eca86402b1b00aa61d950c84163600d4bc32a08191ef842a97865410233df083730eca802647bd10ae61d950048cf7a20d4c3b2a09182a1302a987654120354260352f0c8a2460a84a0aa5e1914480d50940d4c3b2a10981d2242a98765421033a4483411221140c08a4092038007e188) (a3bN a3bZ
 (a3bU 0x6ccaf0e0ca8acec5082904a48ae6422614032051090c0c04a2094061038007e00a) a3bZ))
 (a3bU 0xc0a6e90eb03268aec2ac9046cec4e64248620136ed0a026846970426dda1440d08d2e044dbb42881a1240a109b76850134248141134ed0a826408fe14269da1450c811fc2454c3b29a1081fa510a98765432103f4a11350eca284605f92426a1d95048c0bf2444d43b29209823a2909a876542130474511241102c028c060848438007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0852b06eea8ce26c2ceaca822486a6401084c02a089208c06405104a038007e00a) a3bZ)
 (a3bU 0x586805617064355766385289721423123140a9867513420965085730cea8642113580ae61d950c481ad24154c3b289218400282a9867512430840485803409221140a4088861038007e0a9) a3bZ)
 (a3bU 0x57460658675435627487587264312241130a9876534201835405530cea8624106210ae5da14c5081792215d43b289a10354302ba7865314206aa505809221140c02a4091048838007e0a9) (a3bN a3bZ
 (a3bU 0x10e0ca86c80c84e2cec6a42ce422a466a81241120c02a049108886104c038007e00a) a3bZ)))
 (a3bU 0x100ec86a0ca8c70e2a8f02f04c86c50424628a172ed086a2045a3012e5da10d4048b46015cbb421a810967a04b97684352012cf40552ed0a6482059a112a5da14c8500b342154c3b2a190813f484a987654312027e905350eca86420594c126a1d950c480b29814d3c32a19081642849a7865431202c8505241120c02a108c049038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcc6f0acb0e9082686eb0e2c886a2424401821441211109084c02a4052038007e00a) a3bZ)
 (a3bU 0x65857627064532478258448327423131160a987645301295d203530eca8642129d806e59e150804e1a220d4bc32a1081c2f281ba6874521036464838054091210c0a4091062038007e0a9) a3bZ)
 (a3bU 0x870653405460625874374155127121233460b976842530165180552ed0a68420dee80aa5da15084c1c7c2154bc32a19083904829a876543210682605221140c02a108885104c038007e0a9) (a3bN a3bZ
 (a3bU 0x102c88ee0ca86aed0c4624ce4a6462a2812211030c0c02a1094088860438007e00a) a3bZ))
 (a3bU 0xd0b2e86108a4ec6ea88caa86c906e424624201370ec6a480266b00a6e1d8d49040cd600dd433a29180a39a02ba867452310473403350eca8624066610a6a1d950c408ccc20cd43b29a100a4e6029a87653421049cc03750ec8a246068920aea1d914480cd1240cdc3b2289902482429b876451302490483211140a208c060852038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x28ece8e0ca8a4f0ca730a6e4a6c4462281803405221140c08a4092061038007e00a) a3bZ)
 (a3bU 0x10e0ca86c608ca82ea6e82e6a422a4864c1241120c02a1090488860849038007e00a) a3bZ)
 (a3bU 0x706580654617587263287486437312231450b98765234018d3805530eca62840f4620ae619d4508c1c422155c3b2a09182e8282ab8675412306a84854212110c0c02a0892064038007e0a9) (a3bN a3bZ
 (a3bU 0xec80ca802ec64eaa8e6b084ea2464628c14112051090c0c02a1092064038007e00a) a3bZ))))
 (a3bU 0x67501349830478506522678943856546721243109b67803245120584136cf06048a240b0426d9e0c81144816044db3c1882290f4a209b6781304521e942136cf02068a43d282269da1084d40284904d3b41209a80509109a7682143500a121134d0e8426a03c628269a1c904d4078c484d34390a1a80f1888a9876354210112a41530eca68420225442a61d950c84044a844d3c32192881174609a78634251022e8a134f0c648a2045d122a61d8d508406899054c3b29a1080d1310a98765432101a2611084c0290850448838007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe08ca0cacb06ec2e24c46f0846228648a18032210c0c04a0894061052038007e00a) a3bZ)
 (a3bU 0x865475814606543567675863711323221409b876231540849803730ec8a264127a8066a1d950c8419fb00d4c3b2289903ef4419a8764513207d24832411110a0a2094060850438007e0a9) a3bZ)
 (a3bU 0x501670650648737426764381274423231150a9876524310629405530eca64820c4e40ae61d950c841792215d3c32a09902e8282a96785142305b64858211110c0c02a0894062038007e0a9) (a3bN a3bZ
 (a3bU 0xcae0a6c0ca870e88ce6e8c686244224a1821441211108a408845024a038007e00a) a3bZ))
 (a3bU 0x1006aced0a8e0c86ac50322c8684e70284462a1530eca826409be822a61d950c48137d0254c33aa190826e848a98675423104dd089530ec8a642098d222a61d9148c4131a4254c33aa1908177448a98675423102ee889370ce8a640276cc226e19d148c04ed9824d43b22990814a2889a876452310294509805221140c02a404a038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce0ca8070ec870ce6c4c490e6a482422a1841403211109084c0492064038007e00a) a3bZ)
 (a3bU 0x1670637570645832657639258374352211409a78624513089d08552f0c824a6133920aa61d950c841d2a214dc3b0aa1904c13029a8765432105f2485803441209110c08a4052038007e0a9) a3bZ)
 (a3bU 0x62061754567836718485634987453123120a987654321089d40352f0c4a2608bd5206a619c90c41604a20cd43b120982ba03019a76821530469c483809241105090c04a2050838007e0a9) (a3bN a3bZ
 (a3bU 0x10e0c6a8ca0ac4e2aa68ee2a442284668c1241120c02a109088846204c038007e00a) a3bZ)))
 (a3bU 0xea84d0a906ce0ca90e484eb2e4690264262c134f0c6028a484704269e18c4114908e044d3c3180a29210a109a786310452421411350eca824606921426a1d94508c0d242454c3b298920198510a9876513240330a11530eca6842083d242a61d950c84107a4454c3b2a118814c250a9876524310298491241102c0288460450838007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe700cae0ca4ec30c28aa904c82a4642861803405209140c08a2089064038007e00a) a3bZ)
 (a3bU 0x504689273674765761551387526113242300ba76842305196d80974ed0a46082e0e812a5da0c851422b48254b3c1892283908849a876542310928509084c02a109408a06044c038007e0a9) a3bZ)
 (a3bU 0x708530654037613576126767825421213540a98765432107ab80552f0ca48620f4220ae619d50c481e522154c3b291a083433029b68752413066a4854092210c0c02a1090854038007e0a9) (a3bN a3bZ
 (a3bU 0x10c40ca0eca870aee2ca7024c826a2644818112051090c0c02a4092061038007e00a) a3bZ))
 (a3bU 0xc4aee0ca8c90a6ee906702d2f0264628244a134f0ca86240aaa81269e1950c8415550154c3b2992081b1844a987653214036308572f0ca64820acd212e5e194c850159a4154c3b2a19081aa444a9876543120354885350eca68420aa0c126a1d94d0481541814d43b2a190816a2449a8765431202d4485811221140c02a4051038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xec80c68e0ca86d0b0e6464ec64a242a281403241111084c04a208c050838007e00a) a3bZ)
 (a3bU 0x607564634978527431672565183315422100a987654321090ac0372cf0a84027211106a61d950840e21180d4bc3229081c42281a987654210361e483809405241121090a2094038007e0a9) (a3bN a3bZ
 (a3bU 0xaed060ce80ca88cee84c6e4c42842662a12211030c0c02a0491064048838007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRLLL : E19B.Tree :=
  a3bN a3bTRLLLL (a3bU 0x40726582795866584378743541286651413132009a67854132012d81134cf0a8624025b012699e150c8404b60154bb4228990096a08a976845312012d40952ed08a642025a80aa5da150c8404ac2454bb42a1188095844a976854213012b085530ec8a642023d422a61d9148c4047a8254c3b22909808f502a978645321012291152f0c8a4620245212a5e191484c048a414d43b2a19080913089a876542310122609350eca84260244c0a69e1950c840479444d3c32a118808f2849a78654213011e505221140c028a04c038007e2a7) a3bTRLLLR

set_option maxRecDepth 100000 in
private def a3bTRLLRL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8cee0ca8084cce8e8c706cea46a2622a41803421205110a408a060854038007e00a) a3bZ)
 (a3bU 0x678520735706543286362768243341214150a987654321091d80352d0e068a24d3a106e5a1cc15049a7220cdc3b10aa183fe3019b786542130806503421241108c40a2091048438007e0a9) a3bZ)
 (a3bU 0xe0ca80850c6eca70e2d06c8ab072e24622a841350ec8a6420ad700a6a1d914c8055ae00d4c33aa1098131842a9867542103263083530ec2486a0ab520aa61d8490c1556a40d4c338921a8216442a986712430542c883350ec62a480ab0a0a6a1d8c5481156140cd43b18a9202182429a876315204430483421209110c08a2064038007e188) (a3bN a3bZ
 (a3bU 0xcb0c8850ec22ae6ecaa86ec6842a42601803205111088c04a2094064038007e00a) a3bZ))
 (a3bU 0x100c6ae0c86aed0a8502c862d0904e6284426a1530cea862408d3012a619d50c8411a60154bb4299208233844a9768532140467085730cea84620769412e619d5084c0ed28154c3b291a0812b484a9876523140256905350eca46820890a126a1d948c501121414d3b42a118815f2449a7685421302be485403211140c108a064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xd0084ce08ca6d048c8e4e46ca4268622a1803421209141084a208c051038007e00a) a3bZ)
 (a3bU 0x763065063948253617857287561451212340a98765432018ff40552f0ca682411ed10aa61d95084c1ad18154bc32a109848b282a978653412082e485803241111088c08a2094038007e0a9) a3bZ)
 (a3bU 0x4857607856257643654634764251233121009b8673512405c3803730eca62840b86806a61d950c84208300d4bb42288193e44419a7865413027c85032111410a0a4090862048438007e0a9) (a3bN a3bZ
 (a3bU 0xa6ca90e02ca2aec50b0a4e84c82642861403209111084c04a2094064038007e00a) a3bZ)))
 (a3bU 0x5740236897386190654318259482575271241360ab6780214531f384156cf04028a63e7042ad9e084114c7ce0455b3c0109aa123a20ab67820135424742156cf04206a848e8226a19d484d003fc904d4339289a007f9109a8672153400ff21152d0ea8642041e282a5a1d14c84083c4854b43a1a9081078889a7863214501b4a4134f0c4628a036944269e1884d1406d28454bc3190a280f84a0a97862314501f092152f0c4268a03e12226a1d8c85140659904d43b118a280cb3109a876213450196611082c0288450448838007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeca0ca808eac8ecc46e70ec464824622a14032091050c0c04a4092061038007e00a) a3bZ)
 (a3bU 0x7035653986464782458534776252141231009b867452130945803730ec6a2480c8a8066a19d48d04190300d4bb42a09814294419b8764520317e6503211141088a049206404a038007e0a9) a3bZ)
 (a3bU 0x807653465748536582685732645122413100b968753421070380572d0e84a602e0280aa5da15084c1bfc2154c3b2a189037c302a97865431206f2505221140c02a109088c049038007e0a9) (a3bN a3bZ
 (a3bU 0xec80ca8c0e264ce308e64e8ca6424268a14112211090c0c0290489064038007e00a) a3bZ))
 (a3bU 0xe0c6a0ca80cb042ecb070a6e506ec282464281530eca86402a2700aa61d950c84144e00d4c3b0a2990284882a9876145302509103730ce826a40a1110ae619d04d40942220d4c3b2a1908261302a98765432014c260372f0c2468a04f8a0ae5e1848d0149f140d4bb410a1a813e242a976821430527c4834212090c0c40a1092038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x2ece470c0ca8ce6ec72d068ea6842842a1821441209110a0294062050438007e00a) a3bZ)
 (a3bU 0x505384764586736549731218267123642100a9876543210952c03530ec8a42071d9206a619d50840e57220cd43b229009cae2819a8675420138ec4838094052111210c0a2064038007e0a9) a3bZ)
 (a3bU 0x48156754706544283861497328362213150a98765431208c580952ed08a4620c16112e61d9148c05e62224dc3b229900c553049a7865432018c2509405241120c02a209104c038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca8c0ae28f064ce26e4c42686428a1403221109084c04a4089054038007e00a) a3bZ))))
 (a3bU 0x3056278705460645977615563489831741423120b9876541320215411730eca8624042a812e61d950c840855014d3c329a1081038889a78653241020710934f0ca6428040e20a6a1d94d084040c244d43b2992080818449a876532140103085750eca864203e9222ea1d9508c407d2425d43b2a10980fa482ba8765432101ac891750eca84620359112ea1d95084c06b22155c3b29a1080f9308ab8765324101f2609570eca642803e4c0aae1d94d08402a12455c3b299208054244ab8765321400a8485803220c20a4054038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeb08c0ac0ca84ae86eae708462448262c1803209120c04a208c064051038007e00a) a3bZ)
 (a3bU 0x486750876706548625563832567231312140a9876543201939805530cea68240f2610ae5da1484d01a42215cc3b291a0849b3029b786534210846505403211108c08a209404c038007e0a9) a3bZ)
 (a3bU 0x653874476558716453826781262121334009a867524310607805350ce84a602c0a80aa5da14c850180c2154c3b2a19082d94829a8765432105a2505221140c02a1088864049038007e0a9) (a3bN a3bZ
 (a3bU 0xcae0ca806c868e464ae8e6a642824a2c18034052111409088a06204c038007e00a) a3bZ))
 (a3bU 0xea6c906902ecc90ac28a48f2ce506424a6201370ec4026a87430426e1d8840d50e86044dc33980a29267a109b8673104524cf411350ce8a24605361426a19d0548c0a6c244d43b2909a01984909a876512340330911350eca426804e91426a1d9448d009d2244d43b2909a02652909a8765123404ca511241102c02a0460848438007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x40ae68e08cac8ec306b0e82cc2a8642641805403211141088c08a2064038007e00a) a3bZ)
 (a3bU 0x748650654067527168634913278321132450b98765234019a9805530eca64820f6610ae61d9450c81e12214dbc32899204c0282ab87654123080a485421211140c02a0892064038007e0a9) a3bZ)
 (a3bU 0x86456745706543481641673874321123250a968745321088980552d0e8a6420e0280aa5da150c841e322154c3b2a19082d63029a68745321064a5052211110c0c02a089404a038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca0906cae4ce2c6c250e28464682a1803205141088c04a4092061038007e00a) a3bZ)))
 (a3bU 0x10ec68aca6cb5284eea2ca84e862d04228640172f0ca864027c3012e5e1950c084f86015cbc32a18109efa04b97865432013df405530eca846207ba112a61d95084c0f742154c3b2299081a6304a987645312034c60552f0ca86420698a12a5e1950c480d314154c3b2a190812d244a987654312025a485241120c02a2094089038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xca0c2c690ee6d06e844d0e26482a482a1803405209120c08a108c064038007e00a) a3bZ)
 (a3bU 0x625483677065468547618817361345213209a87653420196b80552f0ca64280e2120aa61d95084c1e42214d43b2918a03893029a78652413087c485403221111088c08a4054038007e0a9) a3bZ)
 (a3bU 0x582076545387416153436787426364121200a97864530126d308352f0c8a6420f05806e61d914804de0280cdbc32298093bd281ba76854210377848380540922114092089064038007e0a9) (a3bN a3bZ
 (a3bU 0xe8c0ca8a0e2cf04864e28ea662a44628c1405221141090c02a4088852038007e00a) a3bZ))
 (a3bU 0xae2cc0a6ee0ca9084cb2ae828d0e486442261350eca6028475e40a6a1d94c0490ebc80cd33c2980a12818429a67853012450308374f0ca6208475d20ae9e194c4090eba40dd3b4298821281442ba768531024502883370eca602849a4c0a6e1d94c049134980d5bc3298821269282ab7865310244d2503821409140c10a404a038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xacee0c6a0ca8b0e4e6b0e48646822842c1803421241110a089206044c038007e00a) a3bZ)
 (a3bU 0x6573652453a978763551677316124143200a98675432018fb805530ce8a46031f280aa61d914c841b518154bc32a1908362282a96784532105de4852111410a0c02a4092088838007e0a9) (a3bN a3bZ
 (a3bU 0x10ca4e2ca0ca86e8cc2eec6468246824a12111030a0a089208c060454038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRLLRR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc900caa108e64d0eeac8e84c624a4822618052211090c0c02a4089050438007e00a) a3bZ)
 (a3bU 0x706545270583263752768363872321461140b986745231088d403530ce2a8064bd6106e61d8c4914229a40dcc3b21810abfe281ba867430215734483805209140c08a108a060438007e0a9) a3bZ)
 (a3bU 0xec8068f0acec906aca8708c42ea30424a64201530eca84260b2240aa61d950840d64480d4c3b2a1900a47602a987654321048ec03530eca8246079120aa61d950480cf2240d4c33a28918250442a98674512034a0883350eca84260940a0a6a1d950840d28140cd433a290981e42429a8674521033c84838114091210c0a2064038007e188) (a3bN a3bZ
 (a3bU 0xa0c6ee70c68ecc64ae4cc86a284482a2012031410a0c02a0491064048838007e00a) a3bZ))
 (a3bU 0x10a8c6b08cee0ca86c2b0f0cb0ce266242448134f0c8a624092701269e1914c84124e0154c3b2a1890249a04a987654321049340552f0ca864205c9212a5e1950c480b924154bb42a19081c2444a9768543120384885350ec8a64205c8c126a1d914c480b91814d33c2299081c22449a678453120384485221141090c02a4052038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x4c0caed06af0d0a6c8a906e68a2482241803405209140c08a4089062038007e00a) a3bZ)
 (a3bU 0x605687433478656851476221387124352100a987654321096ec0352f0ca842072e1206a5e1914840d83220cd43b229009c753019a7864520137024838094052211110c0a4052038007e0a9) a3bZ)
 (a3bU 0x74836552810654567846751728123462130b987625130484b805370ec4a2608ba280aa619d0c8541bac2154c3b2a18904274829a87654312065c485241102c02a108a062050838007e0a9) (a3bN a3bZ
 (a3bU 0xeb08c0ca80ac4ea68af06e4862446282c1405209140c02a408a062051038007e00a) a3bZ)))
 (a3bU 0x4ad306e090ecaec902ae4ca8e70a2428266401370eca864026e700a6e1d950c840dce00dcb3c1a9200926a02b967835241024d40352d0ea8426066620aa5a1d50840cccc40d4bb429a100926602a976853421024cc03730ce8a246066540ae619d14480ccca80cdbb42a10981882429b7685421033104832110c09088a064052038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xd0a2e08ae0cae6c4ec2ec68464842682a1403221140c04a4092060849038007e00a) a3bZ)
 (a3bU 0x856706534047856572684558726342121130a987654321096380552f0ca842610f120aa61d95084c176a214d43b2990a035a3029a786524130886485403241111088c08a2054038007e0a9) a3bZ)
 (a3bU 0x706540635468573726387634728321241150a9876524301751805530eca48602e9e80aa61d95084c1b0a214d3c32a09183922829a8675421307164852031410a0c02a4091060838007e0a9) (a3bN a3bZ
 (a3bU 0x8ece0ca60ca8e68650eb0e6446a22842c1841409203110a089206044c038007e00a) a3bZ))
 (a3bU 0x100c6ea88a6ed2ca8eca8e472a850e642426201370cea024866b70426e19d44090cd6e044dc33a809a1290a109b867510342521411350cea824604ee1426a19d4508c09dc244d43b28a11819b4909a876541230336911350eca284607e91426a1d95048c0fd22454c3b28a190259290a98765413204b2511241102c02a086044c038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xa0c90e2ececa8a2cc6a86e8a6468244201221140c02a4092088460849038007e00a) a3bZ)
 (a3bU 0x703650645056721573523787314142321460a98765432018dd80552f0ca8264119220ae59e1484d02192214dc3b290a1842b3029b6875412305a84854032110c0c10a2090854038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca80cae68ecec488e47084624622a1411209141084c02a1092064038007e00a) a3bZ))))
 (a3bU 0x57248665837474a9832654346259326731211009b6782130541a780936cf0426a0834f00a6d9e084d50069e00dcbc329a01089aa04b978653420113540572f0ca6842026a806a61d914c8406cc8254c3b2298900d9902a98764531021b320352d0ea86042245812a5a1d50c80448b0154b43aa1908091601b978645321019e88972f0c8a624033d10ae5e1914c40867a20dcbc32a19080d0284b97865431201a050572f0ca86204340a06ad9e1148c404b92255b3c229098097242ab67845210312e4831210c0a4091062038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xa0c93046ececaea846eac8ca2824662401084c02a109088c06045404a038007e00a) a3bZ)
 (a3bU 0x61847567065348256874582671324512130a9786543201943109530eca86240ee5812e5da1148c060ca225cc3b229908421304ab6874532105f64898034052210c0a4092051038007e0a9) a3bZ)
 (a3bU 0x873564358176656475476134561242231009b768104523691821370ec602a48d1e84269da1508c41a34284d43b298920334510a9876532410658921241102c0288860450849038007e0a9) (a3bN a3bZ
 (a3bU 0xc0902eaaeeca830c86ace6ca6468244201241102c02a1092088862048438007e00a) a3bZ))
 (a3bU 0xe06ac0ca806d0a8ee2c4e8c5070e28482264a1730eca860429e3012e61d950c8053c60154bb42992081ed844a97685321403db08572f0ca648209d5212e5e194c85013aa415cc33a9a10821a304b986753412043460572f0ca64820580a12e5e194c8500b01415cc33a91a0815a244b98675231402b4485411241120c02a108c038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0ace28cf0a6ca8e24d084e6846a2462018054032091210c0a1094062038007e00a) a3bZ)
 (a3bU 0x827067537065468147456941275435112230a987654213095508572f0c8a026534920aa61d95048c1e0a214dc3b2a08194d23029a786452130782485811409221140c02a4052038007e0a9) a3bZ)
 (a3bU 0x4857607586276543547625436451323121009b867351240681803730eca62840d02806a61d950c84185b00dcc33a291883e84419b8765421307d05032111210c0a089406044a038007e0a9) (a3bN a3bZ
 (a3bU 0x10c2ec8e0c8a704f068d024c8a8464622a18052111210c0c02a2094060838007e00a) a3bZ)))
 (a3bU 0xe0a6d0886d0b2ea8c86ac4ead0c48e4242620134f0ca0284656b04269e1944108cad6044d3c3280a11a21a109a78651042344341134d0ea8246081614269a1d4508c102c2454c3b29a108203490a9876543210406911530eca684204dd142a61d950c8409ba2454c3b292188220310a9876542310440611241102c02a0854048438007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc6ca2c924f06eacea46ce6aa824648201421241109082c40a1092088438007e00a) a3bZ)
 (a3bU 0x36056076843561276325858731415223140a9786532401975109730cea84603209112a619d4c90424c18254bc32992083b6284a986752341075c4898034052110c0c10a4092038007e0a9) a3bZ)
 (a3bU 0x65457683765842653581684127142321300a98765432107c3805530eca64280f5920aa619d4c8501e72214d43b2990a03a82829a8675321406dc485403209141090c08a2064038007e0a9) (a3bN a3bZ
 (a3bU 0xe8ca62ea0ca84ec248eed0826448c62a12111210c0c02a4090860848438007e00a) a3bZ))
 (a3bU 0xc68b30e24eca0ea8a92d26a2d0c70462842e156ed0a86024a6f012adda150c4094de0155bb42a18092b3a04ab768543102567405530ce846a20a9e412a619d08c54153c8154b43a11a88152884a96874231502a5105530eca864206d9212a61d950c480db2414d43b2a11882232849a876542130446505082c02a108c06404a038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xe60ca04c8e2ec82c8e90aec82a4642a61821403209110c08a4088452038007e00a) a3bZ)
 (a3bU 0x4857607586276543547625443651323121009b8673512406f3803730eca62840d06806a61d950c48192b00dcc33a291883f44419a7865412037ce5032111210c0a0894062048438007e0a9) (a3bN a3bZ
 (a3bU 0xb0e8c04ceec8a6e8aac4ca862646824201209111084a2094088264052038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRLLR : E19B.Tree :=
  a3bN a3bTRLLRL (a3bU 0x7065480654305481767543248327837153122160a9876543021195809530eca8640232b00aa61d950c84065600d4b43a291880c9884a968745213019310552d0e8a4206326206a61d950c8406228254c3b2a18900c4502a9876543102188a0352cf084a620321112a59e10944c06422154b3c2128818c8441a98765324100ec609530eca642801d8c0aa61d94c84103b180d4bc3219288055284a97864321500aa50552f0c86420a154a0669da10c9440511224d3b42190a80a22429a7684321051444834412110a0c1094038007e2a7) a3bTRLLRR

set_option maxRecDepth 100000 in
private def a3bTRLL : E19B.Tree :=
  a3bN a3bTRLLL (a3bU 0x1002eca926f4ca84c904e6a84f308cf2ca65064220156ed0420a860c3022adda085410c1860255bb410aa01830c02ab76821543006180374cf0240a860c2822e99e049410c185025d33c092a01830a02ba678125430061403530eca864200f6122a61d9508c401ec2254c3b2a109803d842a987654210307b083530eca8064209d822a61d950c08413b0254c3b2a1900827602a987654321004ec0372f0ca8642011d222e5e19508c4023a425cbc32a1098047482b978654210308e90352f0c8a6420039122a5e19148c400722254bc322909800e442a978645210301c883370ec8a642011cc226e1d9148c40239824dc3b2290980473029b87645210308e603350eca864200389226a1d9508c40071224d43b2a109800e2429a87654210301c483221140a4052038007e406) a3bTRLLR

set_option maxRecDepth 100000 in
private def a3bTRLRLL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x40d06e80eaccaeacec50a84e2a68248261241102c02a0892061054048438007e00a) a3bZ)
 (a3bU 0x604572153877654651425678326832413100b987625130472b805370ec4a260901680a6a19d0c49419942154c3b2a18903384429a8765432107f6505241102c02a1092062048838007e0a9) a3bZ)
 (a3bU 0xe2870c6d0ea80ca8ecb2c5326ae504a42268136f0ca02864a930426de194410c9526044d3c328091a2bfa109a78651023457f41134f0ca826405c614269e19450c80b8c2454c3b29a1082a9510a9876543210552a11350eca2846080d1426a1d95048c101a244d43b29a0901c42509a876543120388491241102c0294060850438007e188) (a3bN a3bZ
 (a3bU 0x6e4ccae090cae6a5028a2e62a828644c1221141090c02a049088c060838007e00a) a3bZ))
 (a3bU 0x10ce82ae70ca80ca86ad0912d08a62642442e1570ec468a0265700aae1d88d1440cae00dcc33aa118095da02b98675423102bb403530eca824605fe10aa61d950480cbfc20d4c3b229180a2d602a987645231045ac03730eca824608c120ae61d950480d18240cdc3b2a18901b72429b87654310236e483221140a408a060851038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x68cc6a52e908ea6a2e48ec2a2c42486018032111410a0c04a089208c038007e00a) a3bZ)
 (a3bU 0x765065430581765487475278421421321360a978645231097d80352cf02804a71e1106a61d94c4811ae180d4bc329908235b281a987654320169e483421211109084c04a4092038007e0a9) a3bZ)
 (a3bU 0x8576407654338671157384557463122142009b8764512305b1803730ce462a80b428066a1d950c481c6300dcc3b2a0109bf84819a7685420137f2483221141090a0888464052038007e0a9) (a3bN a3bZ
 (a3bU 0x2ce08ce0ca904e6b0690e84aa6844262c1805409241120c029108c062038007e00a) a3bZ)))
 (a3bU 0x706546895434758a3921517643657643232121009b876543021245809370eca8640248b00a6e1d950c84091600dcc3b2298108b9a04b9876453201173405730ec8a64202e6806a61d950c0845d30254c3b2a19008ba602a9876543210174c0352cf0a84620401112a59e15084c08022154b3c2a1081900441a9876452310142609530ec8a4260284c0aa61d914840c50980d4bc32a118808a284a978654213011450552f0ca84206228a06a5e19148c403e12254bc322909807c242a97864521030f84832211110c0a4092038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x106c0cee0ca870c4a70aee4c6824a4622818052111210c0c02a2088854038007e00a) a3bZ)
 (a3bU 0x856067457046358741264882713213413250a9876543201951405530eca6428129920aa619d4c850232a214d43b2990a04402829a867532140890485803211141088c08a2064038007e0a9) a3bZ)
 (a3bU 0x503670650684737643742623874421213150a98765342106e740552f0ca84620dc220ae61d948d041b32214d43b289218343302b968754312063a4858092110c0c02a2094050838007e0a9) (a3bN a3bZ
 (a3bU 0x2ece0c680ca8e4d048e8cf06a4862462a1805403211140a088c060452038007e00a) a3bZ))
 (a3bU 0xe0ca80c4a02ae70ca9250a48f048e6462826c1730ec8a4602a1b00ae61d9148c4143600d4bc32189281ec882a97864312053d910372ed02a8460a1110ae5da055080d42220dcc3b229188217302b987645230142e60372f0c4286a0558a0ae5e18850c14ab140d4c338992a013d242a986713250427a4834412110a0c10a0894038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xec60ca0c8e6ec26e4d22506a824a462a81809405221140c02a4091060838007e00a) a3bZ)
 (a3bU 0x736065605874321877635926318415223140a978612453090108572f0c42a86120110aa61d8c950426a98154bc32a19084ce282a987654321091c485803421241108c40a2091038007e0a9) a3bZ)
 (a3bU 0x57146865627984451736586534323241100b97865013248bf82172f0ca04862c26842a5a1d504c81e2c2854c3b28a118413310a98765142306764a1241102c02a0490889054038007e0a9) (a3bN a3bZ
 (a3bU 0x6e0ca090c2c8e28e4d0e4c68a424626a1805411221140c0291088864038007e00a) a3bZ))))
 (a3bU 0x7082963545186574638275487613628431234100b98675302141c7811730cea6402838f012e619d4c841071e015d43b2a0109861a08ba8765420130c3409750eca8420618680a6a19c4950c0544844d4338922980a89049a86712435015120534d0e24a86013622269a1c4914c026c424d3438921a804d8829a7862315401d489134f0c46a2803a911269e188d5040752214d3c329a1080cd2889a78653241019a50934f0ca64280334a0aa5e188c55003212454bc311a8a0064244a97862354100c8485082c02a2094064038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10e0ca86ca90cae2c8f0270ce42286464a1241120c02a0890489061050838007e00a) a3bZ)
 (a3bU 0x804655767065348325354783472312241160a987654321083740552d0ea8246107a10ae5da1450c81a8a215d43b2992082df302b97865143205c4505803211140c10a4092048838007e0a9) a3bZ)
 (a3bU 0xcb0e808ec4e0ca6e6c62b291306c2e6422a841530eca84062aee20aa61d950804d5dc40d4c33aa1018abb842a9867542013577083730ec4a8260ad520ae61d895040d5aa40dcc3392a0982b5442b986725410356a883370eca48260ad4a0a6e1d949040d5a940cdc33a920982b52429b86752410356a483821441210c08a4062038007e188) (a3bN a3bZ
 (a3bU 0x8d06e8caec8ca862aec8ec2a2424646018032110a0c049088c064052038007e00a) a3bZ))
 (a3bU 0xa0d062e8ed10eca8642acca8706e4a84462201530ec8a624098f012a61d914c84131e0154c3b2298901c8a04a987645321039140552f0ca846206f6112a5e195084c0dec2154bc32a190816c444a97865431202d8885350ec8a462071cc126a1d91484c0e398154bc32a1908262284a97865431204c4505221140c02a409104a038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x80a68ee8d046c6a86ecae8c4ca24642201803421211109084a409204c038007e00a) a3bZ)
 (a3bU 0x56477563548766524716918623213142300b98765342019a3805530eca68240c2610ae61d950c481eb2215d43b2891a04bf2829b8765412307f4485409211120c02a0894064038007e0a9) a3bZ)
 (a3bU 0x706530654468375627838724367142231150a986742530187d805530ce84a602f2280aa5da150c481c2a214d433a298903753029a7864531205945052411030a0c02a1090849038007e0a9) (a3bN a3bZ
 (a3bU 0xce0ca0ce86ce8648ed0e6488a424622a1821441211108c0294088462038007e00a) a3bZ)))
 (a3bU 0xa0468d12ed0e2ea8cc630af0a86a8e2684240174cf0024a86783082e99e040950cf06085d33c009a92130a20ba678103524261421350cea842605164826a19d1484c0a2c8854b43a89a101988a0a968715342033112152f0ca2468077d182a5e18548d00efa2854bc3192288193320a9786234510326621082c02a0891050848438007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeac0ca80cea4c2ee6c48e30626846428a14032091050c0c04a1092064038007e00a) a3bZ)
 (a3bU 0x897062534036556186261737436114234250ab8765023418b382156ed08046a2f368426a19cd085416cc884d3439a10a837a890a98763524108c68a1084c02a0494064051048838007e0a9) a3bZ)
 (a3bU 0x306857258767564653427163157141243200a9876534201619805530ce84a602ef280aa5da15084c1dd42154bc32a18903bb4829a876543210680605221140c02a088905104c038007e0a9) (a3bN a3bZ
 (a3bU 0xaec0e68e0ca8a90cc4eae8a4648242c261403221141084c04a4089050838007e00a) a3bZ))
 (a3bU 0xe0a6492d10a72c8ca2c6e8a2ec850e2244860136cf00468a29b70826d9e080d14536e084db3c101a28a98a209b67802345153142134ed08246a04a648269da0508d4094c884d343a091a82718a09a6871423504e3121530eca8642084d482a61d914c84109a884d3c3211a882834609a7862435105068a1084c0290860451048838007e188) (a3bN (a3bN a3bZ
 (a3bU 0xa0d0690ceae8cca4a8d04ec684246226012031210c0c02a1090860454038007e00a) a3bZ)
 (a3bU 0x65678427085434376516861854124353120a98764530128ed203530eca864211bd806e5a1d14c04a1a220cd3c32a180942f281ba6785421035fa4838054091210c0a2091064038007e0a9) (a3bN a3bZ
 (a3bU 0xd0e8a0a6ecae86ca8a6ce8a662448224012411050a0a0892088261054038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRLRLR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce80508e8ecac8aae68a70eca642622401809403205090a4092060854038007e00a) a3bZ)
 (a3bU 0x865274836506543674637728363411221509b87635124092580372f0ca6284109a806a61d950c8419eb00d4c3b2289903e74419a8764513207ee4832411110a0a0894062050438007e0a9) a3bZ)
 (a3bU 0x10e0ca860cea4290c6a6ec8cf306e24428624a1570eca84602a8b00aae1d9508c4151600dd43b229180aa2a02ba876452310545403530eca8642079610aa61d950c804f2c20d4c3b192a00ab1602a9876325410562c03750ec8a246083110aea1d914480d06220d5c3b2a091820c242ab876541203418483211108a2094064052038007e188) (a3bN a3bZ
 (a3bU 0x2e0ca0d0e86aecaec44f062846a6422818094051210c0c02a1094060838007e00a) a3bZ))
 (a3bU 0xe130408c70ae08caa8d106a2cd026e28a42641530eca86240917012a61d950c84122e0154c33aa1188243904a986754213048720552f0ca46820761212a5e1948c500ec2415cc33aa11881a5444b986754213034a88534f0ca648207f4a1269e194c8500fe9414dbb42992082002449b7685321404004854031110c0c10a2064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe0a8d3046ac8cec24e26cca8228466a401084c02a049108c06085404a038007e00a) a3bZ)
 (a3bU 0x765980656084357268147378312142234150a987654231097b405530cea82640c4610ae61d9450c823a24154c3b28992042d282b9867531240856485803211140c10a208c060838007e0a9) a3bZ)
 (a3bU 0x7065440865258637478745274833211321609b78645213082380372f0c6a2481056806a61d9490c416f300dcc3b228190be54419b8764510237da483241109090a0492062054038007e0a9) (a3bN a3bZ
 (a3bU 0xa90e0ca80c64e2a8c2ecf08462c4428a61809403205110a408a060854038007e00a) a3bZ)))
 (a3bU 0xc02f2e0ca4090ae6ec8a906acea4d084626421350eca862405ee8126a1d950c840bdd0154c33aa118817a904a98675421302f520572f0ca4682056d212e5e1948c500ada4154bb4299208144444a976853214028888536f0ca468205d0a126de1948c500ba1414d3b42a11881702449a7685421302e04858111410a0c02a4061038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0ca8e8b0ec4ca6e42c2906e268a446201803421241109084a2094061038007e00a) a3bZ)
 (a3bU 0x16573867064545387832484213432521160a98765423108a310972f0ca46802f71212e5da1508c064e2224dc3b299200c4c3049b7685324016e64898054112410a0c02a1054038007e0a9) a3bZ)
 (a3bU 0x706540643368472576857673258321521140a9876524301747805530eca48602e8a80aa61d950c481a5a214d43b2a09903922829a8675412306544852411030a0c02a1094060838007e0a9) (a3bN a3bZ
 (a3bU 0x4cee0ca80c68e70690b08a6e6a824224c1803421241110a088a060454038007e00a) a3bZ))
 (a3bU 0x108eace0c86aa08f0d0e90a48c50cae64242261530eca86240a4b012a61d950c8414960154c33aa1188258844a98675421304b108572f0ca46820679212e5e1948c500cf2415cbb42992081a5444b976853214034a885370cea64820a40c126e19d4c8501481814dbc329a10825a2849b7865341204b4505403241110c10a204c038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x8e6ceae0ca8ec2850b230a4e42ac682461803405221108c08a1094064038007e00a) a3bZ)
 (a3bU 0xace0c8a0ca862ae82eaae8626846442c18034052411109408846084a038007e00a) a3bZ)
 (a3bU 0x627078451706548564763543816314523120a98765432108d980552f0ca46280c4120aa619d5084c178a214d43b2920984653029a7685231408744854032211090c0c08a4051038007e0a9) (a3bN a3bZ
 (a3bU 0xeac2ecca90e864eac690e8c484266a42018054112210c0c02a1090854038007e00a) a3bZ))))
 (a3bU 0x215876706546847357289894636793423421150a98765430211ef409530eca864023de80aa61d950c8407bd00d4c3b2921880ee884a98765241301dd105530eca482063ba2066a1d9094c403b4224d43b2128980768429a8764251030ed083730ec6a84203f9212e61d8d504807f2415cc3b1aa0810fe481ba8763452101b6889750ec68a24036d10aea1d8d144086da20cdc3b2a118811d3049b87654213023a605370eca84206474c066e1d9508c402a9224dc3b2a10980552429b8765421030aa483811220c20a4051038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x6ea0cae10a8c8d0648ec6e48842c4262a18052111090c0c02a409204a038007e00a) a3bZ)
 (a3bU 0x61706457538682468465246781345221130a9786532410941109530cea648031c1412a619d48d005852224d3c32a11883b62849a8675234108364898054032110c0c1092064038007e0a9) a3bZ)
 (a3bU 0x406837107657654621869378725522311340ab68745231065380556d0e8a4620ca280aa5da15048c192c2154bc32291883274829a87654312064c605221140c02a408905084a038007e0a9) (a3bN a3bZ
 (a3bU 0x10e0a8c6ac0c4ae8ce86c8c4e42864226a1241102c02a2090888461048838007e00a) a3bZ))
 (a3bU 0xa048ed2700c8ec82f0a92e2f0cb0c82624a46174d0e40a6829cf082e9a1c094d0539e085d3438129a0977a20ba6872053412ef42134ed08264a051a48269da050c940a34884d343a099281978a09a68714325032f12152f0ca468209c9182a5e1894d0413922854bc31a2908264320a97864352104c8621084c02a1090451048838007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc02ce88d06aeca8ea4ca70e4a4628462018034212051090c0a1092064038007e00a) a3bZ)
 (a3bU 0x157706540526384854856937864246331120a987652431092b085730eca6482134d80ae61d9504c81842214d43b2a09184c0282a987651243072c485803411221140a1090864038007e0a9) a3bZ)
 (a3bU 0x5048736629748564537365563781231241009b7865042135ed82136f0ca0642915284269e195048c1b0c2854c3b292188404510a987654231065a8a1241102c0291060854048438007e0a9) (a3bN a3bZ
 (a3bU 0x6ecae8e0c8a8b10c4a2490e4c8a6422614032091050c0c04a2094061038007e00a) a3bZ)))
 (a3bU 0xe08ca510c872aeca84c8aa84c4e6b026426201350ec8024a65d30426a1d904094cba6044d43b200929a1ba109a87641025343741134ed08a246067214269da10548c0ce42454c3b298920204510a9876513240408a11530eca684204d9142a61d950c8409b22454c3b299208215290a987652341042a511241102c0290460448838007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0ca8ecb0e48c6a8e250826e268a4462018034212051090c0a2094061038007e00a) a3bZ)
 (a3bU 0x765465653a2498542747167516132132400a967852140397380572cf0a246091e680aa619d50c841a818154b43aa118834b282a96785432106c2485221141082c02a109088c038007e0a9) a3bZ)
 (a3bU 0x706530645054768457527687624214321130a98765432017bb80552ed0a42860f2a10ae5e1950c481ec2414dc3b292188395302ab78652134063a485403221110c10a4088854038007e0a9) (a3bN a3bZ
 (a3bU 0xeca2cecb08e846eac48e90c686244a62018054092210c0c02a0894051038007e00a) a3bZ))
 (a3bU 0xcac08470e0f0a866e2ceca8d30a622486a241530eca84260a4610aa61d950840d48c20d4c3b2a1900ab8602a9876543210570c0372f0c8a0264a8d20ae5e1914048d51a40d4bc3228918168442a97864512032d0883370eca82064a8cc0a6e1d950408d51980cd43b2a10981682429a8765421032d0483811409221140a4052038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xca8e26048cee6c268e712ec6842a4c2a1411203109084c02a4091062038007e00a) a3bZ)
 (a3bU 0x65036063784556738275178126412321540a98675423018ff08972f0ca8460321d212a61d9508c42269825cbc32a1180b15284b986754230188a489803405241110c10a208c038007e0a9) (a3bN a3bZ
 (a3bU 0x10ac4e4ca0ca86e8cce4ce6468226842a12111030a0a089208c064050438007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRLRL : E19B.Tree :=
  a3bN a3bTRLRLL (a3bU 0x4015876689537379824547627654564833212100ab67821305416380956cf0426a082c700aad9e084d50058e00dcb43a9a01084ca04b968753420109940572d0ea68420132806a5da150c84038c2254bb42a1890071842a97685431020e308352f0ca860422b1812a5e1950c8045630154bc32a19080ac601b987645321016aa09730ec8a62402d540ae61d914c4085aa80dcbc32a19080a6284b978654312014c50572f0ca86204298a06ada1d148c403692255b43a2909806d242ab6874521030da4832411209108c062038007e2a7) a3bTRLRLR

set_option maxRecDepth 100000 in
private def a3bTRLRRL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xaec0cac08aeeb06a4ecc650e8426642281805403209110c08a4092048438007e00a) a3bZ)
 (a3bU 0x7065450832678362278367682433214114509b8763215407ff803730eca8264100a8066a1d914c841c8b00d4c3b2289183ee4419b8764503217f0483241121090a2094060450838007e0a9) a3bZ)
 (a3bU 0xc40ae6c0e4ca90902ea85072708e286a224c1530ce684a207d6112a619cd08540fac2154c3b2129882c4484a9876425130588905530ce486a20a15112a619c90c54142a214d43b299200ab53049a87653204156a605530eca64820ac0a12a61d94c8501581414d433a1928821e2449a86743215043c485803441211120c10a4038007e188) (a3bN a3bZ
 (a3bU 0xaec4caeec8aca6842ae6ec26282486401803211140c04a088a05204c038007e00a) a3bZ))
 (a3bU 0xc8a6530eea8cf0a62cb06c25086ca2246840174d0e24a8608e3082e9a1c8550c11c6085d343892a18163a20ba6872154302c7421530cea26480496482a619c54c90092c8854b43a899201958a0a968715324032b12152f0c846a208dd182a5e1890d4411ba2854bc31a2908225320a978643521044a621084c02a1090851048838007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10ae06ae0ca86870cc48e86c4846242e2a1803221141084c04a108c050838007e00a) a3bZ)
 (a3bU 0x647036844786523567453657824532112100a9786523410949085530eca864030d580ae5a1d4d04821d2215d43b28a118345302a97865314205d2505803409221110a089404c038007e0a9) a3bZ)
 (a3bU 0x506831736787654561265385724242413100b987645230177d805730eca8460305a80a6a19d1448c18d42154c3b2289902e64429a786543210822505241120c02a1094062048838007e0a9) (a3bN a3bZ
 (a3bU 0xe8ac62ce0ca8e48ae430e8a2644a862c1221141090c02a4092060448838007e00a) a3bZ)))
 (a3bU 0xe6102ac0ca40b0ec8ce6a6c4f0a8ce4828642172ed0a6820452f012e5da14d0048a5e015cbb429a01094aa04b976853420129540552ed0a84620526112a5da15084c0a4c2154c3b2a1908148484a9876543120290905350eca8642051cc126a1d950c480a39814d3c32a19081462849a78654312028c505221140c02a108c049038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe6c0cac0e68ec22506f0ac46824a462a81809405221140c02a4089060838007e00a) a3bZ)
 (a3bU 0x75682358806453765375663478412341120b987645231095b805730ec8a6402dc680aa619d5084c1b142154c3b2a099049e282a9876541230638485241120c02a209108c060838007e0a9) a3bZ)
 (a3bU 0x875436758612653546741842651243231009b67834205170f80936f0c6240a8e1a81269da14850c1c2c224d43b2909a032e504a98765324106ec909241102c028846045104a038007e0a9) (a3bN a3bZ
 (a3bU 0xcc06ea4090aec7088ac6ac8686a42242e1841421209105082a2089054038007e00a) a3bZ))
 (a3bU 0xcac0ea830a128e6ea8d0e4c90c24a64284261530eca86420a2e412a61d950c48145c814d433a9a01097b6049a8675342012f6c0552f0ca64820935212a5e194c850126a415cbb42992081aa444b976853214035488534f0ca486208aca1269e194904c1159414dbb429920821b2449b7685321404364858214031110c0a4062038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xca0c6ea8ace4cee2d2f026442862864a1805403211108a2094064052038007e00a) a3bZ)
 (a3bU 0xa0f0c62cec8aeacee62ac6a88462844201221140c02a4091088461048838007e00a) a3bZ)
 (a3bU 0x8576102764563847653576871544231321009b7864521308c180372f0c6a248115a806a61d9490c4180b00d4bc32a11883f54419a7865423107ec4832111090c0a0492062054038007e0a9) (a3bN a3bZ
 (a3bU 0xec40ca80a90c824f0e26e6a86a822644c1405241109090c02a209404a038007e00a) a3bZ))))
 (a3bU 0x70654508326648a97231281767836347232141509b876543021227809370eca8640244f00a6e1d950c84089e00dcbc32a1810868a04b97865432010d140572f0ca864201a2806a61d950c0845bb0254c3b2a19008b7602a987654321016ec0352ed08a6420449112a5da114c4808922154bb4229881112441a98765423100f4609530eca842601e8c0aa61d950840c3d180d4bc322918807a284a97864521300f450552f0c8a42061e8a06a61d9508c403112254c3b2a1098062242a98765421030c4483241121090a2094038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xa08d04f0c68ecca842cd0e2a2626844a01221140c02a109048c060851038007e00a) a3bZ)
 (a3bU 0x65065474076583162786348172214331250a97865324108b9109530cea846031a1412e5da14c9041eaa224dbc3291a00bc42849a7685324109384898054032110a0c1094064038007e0a9) a3bZ)
 (a3bU 0x407862568716475147235476534313522100ab67845231061980574ed0a86420c3280aa5da15084c185c2154bc32291882e64829a8765432105cc605221140c02a4089052048838007e0a9) (a3bN a3bZ
 (a3bU 0xf00ca860ca8ace86c6ce86ce24624482a1241102c029108a060452048838007e00a) a3bZ))
 (a3bU 0xe904cb0ca900ca868e2cc6e902c4e622464a152f0ca862409af012a5e1950c84135e0154bc32a189014aa04a9786543210295405530cea846206a2112a619d5084c0d442154bc32a118826a484a97865421304d4905350ec8a4620988c126a1d91484c1311814d3c32291881342449a786452130268485221140c02a108c052038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xee0ca8090ca690ec4eb0ae4c64c82422618214032051090c0a4091062038007e00a) a3bZ)
 (a3bU 0x704651670586233793568237986321452140b9876452310983403530ec4a8062bd6106e61d8c0914629a20dcc3b011aa0ccd281b9876530124734483805209140c08a1092060438007e0a9) a3bZ)
 (a3bU 0x706250654468375864761818372134132250a9876453210897805530ec8a642112a80aa619d50c4821ba2154bc32a19082e32829a8674531208024852111210c0c02a4090862038007e0a9) (a3bN a3bZ
 (a3bU 0x106cce8e0c8a64cf0c866f048a8424622a1805241121090c02a2094060838007e00a) a3bZ)))
 (a3bU 0xec0a30ec6c8eb052c8b3084ef2cb086244261530eca864207da40aa61d950c804fb480d4c3b2a1900932602a9876543210264c03730ec4a82606d520ae61d895040cdaa40dcc33928a181b5442b986725140336a883370eca482606d4a0a6e1d949040cda940cdc33a90a181b52429b86752140336a483821441111088a4062038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xca0c6e0ce8a4ec30e4c2f08a26a84482618054032211090c0c08a4051038007e00a) a3bZ)
 (a3bU 0x576047565681471759832642783234131200a986754230196d089530cea862411c5812e61d9148c05e9a4254c3b2a1188397284a98675423108aa489803405211120a208c064038007e0a9) a3bZ)
 (a3bU 0x504861776876543654321567625232143100b967845231079b80572f0ca84602f3280aa5da15084c1e5c2154c3b228918327302a978645123071c505241120c02a109408884a038007e0a9) (a3bN a3bZ
 (a3bU 0xe0ec6aac708e90c6846eca48842a6422018054032091410a0a4092049038007e00a) a3bZ))
 (a3bU 0x130e0ca64884ce0ca7028a264f04ae6226a48c174f0ca8406274f022e9e195008c4e9e0255c3b2a10189d3a08ab8765402313a7409350ce64a28049e4226a19cc8550093c8254b439928a0127888a968732154024f109350eca846207751226a1d950c840eea2254bc32a11881dd248a97865432103ba489084c02a2094064052038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xeca0ca8e0ac908c68c4e6e4c42686422a1403209141084c04a209104c038007e00a) a3bZ)
 (a3bU 0x765065406178534276487236487413223150a987653421090380352f0c4806a31e1106a61d88c5411cf980d4bc3118a822f4281a986754230169a483421241105090c04a2090838007e0a9) (a3bN a3bZ
 (a3bU 0xa902ececa8ecae3086ac6ae6464282401241102c02a088a06105044c038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRLRRR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xa6d2490eacecc8b08a4eca82842626401082c02a109048a06085104c038007e00a) a3bZ)
 (a3bU 0x574704650348671572652885716163223140a987654320193340552f0ca84260f5d20aa5da14c85021ca214d43b2990a03a23029a7685241306ca485803241109090c08a2054038007e0a9) a3bZ)
 (a3bU 0x60cae0ca0cf3048ae82ce8704902c6842264a1530eca86240a02812a61d950c8414050154bb42992081f2844a97685321403e5085730eca68420b25212e61d94d048164a4154c3b2a1908294304a9876543120528605730eca48620968a12e61d94904c12d14154c33aa11881fd244a98675421303fa485803211140c10a208c038007e188) (a3bN a3bZ
 (a3bU 0xa0ec708ececa86ae68acc86a2468244201241120c02a209048c060849038007e00a) a3bZ))
 (a3bU 0xa0ce8e0ca88f306ca87070e2b082a6624244c1350eca862409528126a1d950c8412a50154bc32a11881b1884a9786542130363105730eca64820945412e61d94c850128a815cbb42a190824d444b976854312049a88536f0ca468205cca126de1948c500b99414dbb42a11882282449b7685421304504858112410a0c0294061038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc8c8ee0ca890c46c8e4e906a4626242a1803405211108c08a209404c038007e00a) a3bZ)
 (a3bU 0x26037650547674135347981274435112260a98765432108a108572f0c82a46131920aa5e19508c41d22214dc3b0a12984c63029a876453210748485821441211108c02a4052038007e0a9) a3bZ)
 (a3bU 0x706530654468375786342787632214213150a9876325401863805530ec64a802f2a80aa5da150c8417522154c3b229908336302a9786543210664505241121082c02a0891049038007e0a9) (a3bN a3bZ
 (a3bU 0xc6ee0ca80c6a4ceea6ce50a648a2622481803409241110a088a060454038007e00a) a3bZ)))
 (a3bU 0xe06ac300ca8ceb086f04306c9084ec844622a1730ec86a204727012e61d90d4048e4e015cc3b21a8109c8a04b987643520139140552f0ca846206f2112a5e195084c0de42154c3b2a1908129444a9876543120252885350eca864206e8c126a1d950c480dd1814d3c32a19081c62849a78654312038c505241120c02a1094049038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcad08e8ad0e2e6c4d068f04224a8664201805403221109090c08a4054038007e00a) a3bZ)
 (a3bU 0x506398724767645537456428563132141200ba76851230495980574ed0a24806dc280aa619c850d42114814d343891a283378829a87654132081c505082c02a109408a06084c038007e0a9) a3bZ)
 (a3bU 0x6052817584776544526736176343431221009b6874523015f780536cf08a6402ec680aa5da11448c1d7c2154bc32299083424829a876541230760605241120c02a208c050849038007e0a9) (a3bN a3bZ
 (a3bU 0xe62eace08caaecac50c904e482a648261411205109082c02a4091062038007e00a) a3bZ))
 (a3bU 0xa046ed3081086ecca68f0b04ae4e8a242286c156d0e0286a46c7082ada1c410d48d8e0855b3c00992a28fa20ab67810325451f421530cea826404e2482a619d144c809c4884d343a891a024a8a09a687152340495121530eca8642082d482a61d914c84105a884d3c32091a81b64609a78614235036c8a1082c0290461050848438007e188) (a3bN (a3bN a3bZ
 (a3bU 0xc82e8ecad0aa26e4ae8e64c46a6428201403141088c08a409046104a038007e00a) a3bZ)
 (a3bU 0x7586106452649837654517674533422311009b6873254108e5803730eca84620c36806a619d50c84186b00d4c3b2a11883f9281a98674523107f24832111210c0a089408a060438007e0a9) (a3bN a3bZ
 (a3bU 0xc60ca048ec8ce228cf0ec8a824a642a61803405221110c1094088864038007e00a) a3bZ))))
 (a3bU 0x70654640852704378586432923768726332111509a8764523101b7209350ec8a426036e40a6a1d914840c6dc80d4bc32a11880db884a97865421301b710552f0ca8420636e206a61d950c0846bb0254c3b2a19008d7602a98765432101aec0374f0c4a862027d212e9e189504c04fa415d3c312a08189f481b976824531014488972ed048a26028910ae5da091440c51220d5c3b29218809f304ab87652413013e605570eca4820627cc066d9e1094c40511224db3c2128980a22429b678425103144483821441090a4052038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeac0ca80f0a4e2ce8c66c30426486428a1403209141084c04a1092064038007e00a) a3bZ)
 (a3bU 0x47825657759368236562476524132413100b968745231094b805730eca864030ce80aa5da15084c21bc2154c3b2290984a2302a9786451230854505241120c02a109088c04a038007e0a9) a3bZ)
 (a3bU 0x65806530547625348537483427432121160a9768531042699083530eca86420d79806e61d8c91405aea80cd3c32898213572819a87650324166048384140521110892088464038007e0a9) (a3bN a3bZ
 (a3bU 0xe08ca0c4a0ac2ec4e26cc6e864226884a1405141088c02a409046104a038007e00a) a3bZ))
 (a3bU 0x1008ca0ca0ceb2468a4ecae291028ca62428461530cea842609f2822a619d5048c13e50254c33aa1900a7b848a98675423014f7089730ec8a60249e9222e61d9140c493d24254c3b2a1908253308a98765423104a6609730ec8a64208e0a22e61d9148c411c14254c33aa1908163248a98675423102c6489803221140c04a408a038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcae0ca0c8e6e2c4a70e2f0a48246462a818094032110c0c04a2094060838007e00a) a3bZ)
 (a3bU 0x657845767064356478216978123123423150a9876523410935085730eca8642131d80ae61d950c481d1a215cbc32a09904bf282a98765124305c4485803409221140a4090861038007e0a9) a3bZ)
 (a3bU 0x705260654468537816787126734341123250a97865234108b380552f0ca46820f3280aa59e14d0841822214d433a9a10838f3029a68753421059e505221141090c02a4090848838007e0a9) (a3bN a3bZ
 (a3bU 0xce82ace8ec6ca864ae2e8c4a4642682014032090a0c04a109405204c038007e00a) a3bZ)))
 (a3bU 0x108eca0ec6a8ad30e6468eca84eca862644220156f0ca4260889700aade19484d0112e00dcbc32a1180940a02b9786542310281403530eca8460263980aa61d9508c40c7300dcbb42a0990191442b9768541302322883530ec8a2640624c0aa61d9144c08c4980d4b43a2899017f282a96874513022fe5032091410a0a4092049038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x2eaf0e0ca86ea4c90cae4a6486c2648214032091410a0c04a209108c038007e00a) a3bZ)
 (a3bU 0x67675870653475621864584127321514230a9876540132977105730ce8a20652ed10aa61d95084c25798154c3b2a09183b9282b98674521307724858034092210c0c10a4092038007e0a9) a3bZ)
 (a3bU 0x65065727056476438346114827412331250a98675431027c7203730ec862a04e91206e619d4d0409af220cdc3b128a01ba62819b8672541036c0483841405109090c08a2064038007e0a9) (a3bN a3bZ
 (a3bU 0x10e0ca862c08ca6eaae488e4242486a26c1221140c02a109048c060849038007e00a) a3bZ))
 (a3bU 0xeb0c48ca8f00c8a6ecae2ad30462e26264481730ec8a6042b07012e61d914c80560e015cc3b2a1810aa5a04b987654320154b405530eca846205ca112a61d95084c0b942154c3b2a11881c1444a9876542130382885530eca84620a68a12a61d95084c14d14154c3b2a190818c244a9876543120318485241120c02a1094062038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xec28ce640ca8ec4ce868f0aa4628a64212111210c0c02a0894060448838007e00a) a3bZ)
 (a3bU 0x678254536735872746847538561342112009b68750413291382136d0ea084630ae842a5a1d508c417242854c3b29a1083ea510a98765342107e2621241102c029088905044c038007e0a9) (a3bN a3bZ
 (a3bU 0x4ce0ca8d0a6c8e8aed0ae8468a2422461841409203090a0892060454038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRLRR : E19B.Tree :=
  a3bN a3bTRLRRL (a3bU 0x86495170436522895473632847655713632711009b6781230541c380936cf0246a0838700a6d9e048d50070e00dcbc31aa010865a04b97863542010cb40572f0c6a8420196806a61d914c8407148254c3b2298900e2902a98764531021c520352d0e8a604223d812a5a1d14c80447b0154b43a2990808f601b976854231019e88972ed0a8426033d10ae5da150840c67a20cdbc32a11880d02849b7865421301a050536f0ca84206340a06ad9e1508c402c12255b3c2a1098058242ab6785421030b04831210c0a2091064038007e2a7) a3bTRLRRR

set_option maxRecDepth 100000 in
private def a3bTRLR : E19B.Tree :=
  a3bN a3bTRLRL (a3bU 0x87061457549630865438316526578327623211409a78650214311182134f0ca4028622302269e1948410c446024d3c32810a1887a109a78652014310f41134f0ca4208621e812a5a1d5084c04342854b43a92098086848a968752143010d089530eca486201ed442a61d9508c403da8454c3b2a190807b5049a87651432009c8a1350eca826401391226a1d950c4802722254c3b29218805b310a98765423100b6611530eca8642016cc126a1d94c8500429484d43b2918a00852889a87652134010a509241102c0294048438007e2a7) a3bTRLRR

set_option maxRecDepth 100000 in
private def a3bTRL : E19B.Tree :=
  a3bN a3bTRLL (a3bU 0xca0850e10e6a88030ecb0ca650684d2a4c866242e1530eca80642103022a61d950c0842060254c3b2a1900840c02a987654321008180352f0c6a84200fe222a5e18d490401fc4254bc31a90a003f882a978635210407f103530ec6a8420062122a61d8d490400c42254c3b1a90a0018842a9876352104031083730eca684200fd422e61d94c90401fa825cc3b2990a003f502b987653210407ea0372f0ca68420061122e5e194c90400c2225cbc32990a0018442b9786532104030883350ec86a4200d0c226a1d90c94401a1824d43b2190a80343029a87643210506860374f0c68a4200d0a22e9e18d094401a1425d3c31a10a8034282ba786342105068503370eca864200f09226e1d9508c401e1224dc3b2a109803c2429b876542103078483421240c4092038007e406) a3bTRLR

set_option maxRecDepth 100000 in
private def a3bTRRLLL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc90e6acab0e84acce8d064e2448626201221140c02a4092088460851038007e00a) a3bZ)
 (a3bU 0x75623876456358352627682473142314100b978640315280d82136f0c8062a4e5a842a5a1d1484c16742854c3b2990a0407510a987653421066e4a1241102c0290489060450838007e0a9) a3bZ)
 (a3bU 0x106ecae0c86a108ca702e490d2e24c8482246a1530eca86240ae3022a61d9504c815c60254c3b2a1908249848a987654231049308972f0ca86402a95222e5e19508c0552a4254bc3229908167448a97864523102ce889370eca86402b04c226e1d9508c05609824d43b2a19081c32489a876542310386489405221140c02a4052038007e188) (a3bN a3bZ
 (a3bU 0xcae20cace8a8ce70e504e6264842862a18032090a0c04a2094064051038007e00a) a3bZ))
 (a3bU 0xe0ca80ca2e4106acec4890ec30486e462862a1530eca860428b2812a61d950c8051650154bc32992081bf884a978653214037f105730eca468208a9412e61d948c501152815cbb429920822b444b976853214045688536f0ca468205a8a126de1948c500b51414d3b42992082282449a7685321404504858032110a0c1094064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x60ca40e906a30ce6aed0c26a8ca24264818054092411110a0c02a0894038007e00a) a3bZ)
 (a3bU 0x605674840635779158276187642324511230a97865321048fc90352ed0a842072e91066a1d94c8051f0980cd3c329900a4992819a7685420139404838094052111410a0c10a4038007e0a9) a3bZ)
 (a3bU 0x7065434986562587672584375363121241009b86745213071d803730ec6a2480b66806a61d9490c4167b00dcc33a280993f54419b8765420317ee503241111088a049206204c038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca60cea44ec2ec90e82682642846a14052091110c0c02a4092062038007e00a) a3bZ)))
 (a3bU 0x8537670654506973241678854367948132411320a9876542103243411530eca82406486812a61d950408c90d0154c3b29a1080c0848a9876532410181089530eca6428030210aa61d94d08409024454c3b299208120484a9876532140240905530eca86420319122a61d9508c406322254c3b2a10980c64429a8765342101e6611350eca648203ccc126a1d94c8500799814d3c329a1081062889a78653241020c50934f0ca64280418a0a6a1d94d0840441244d43b2992080882449a876532140110485803221140c20a4038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xd08e6ce08ca70e90c47064cea4682422a1805403241121088a2094061038007e00a) a3bZ)
 (a3bU 0x73465766487536254172381367152234100a987654321094f409530ec8a462112e412e5e1914c84252a2254bc32a1180c30284ab6785423106484898051210c0c02a4091062038007e0a9) a3bZ)
 (a3bU 0x83566458706453617684383174412132250a98765432106e5805530eca86420dc680aa61d950c481b12214d43b2a190833f282a98764531206324852411110a0c02a2094060838007e0a9) (a3bN a3bZ
 (a3bU 0xc0b02e48eeca8c6248caec68866a244201241120c02a049408a060849038007e00a) a3bZ))
 (a3bU 0xe0c2acb2906a730e84ca8c86f0e24c6484220136d0ea28604a0f00a6da1d450c8141e00dcc3b29a1009e2a02b98765342103c5403530eca846025b980aa61d9508c40b7300d4c33aa1908212442a9867543201424883530eca84620850a0aa61d9508c050a140d4c33aa1188185242a986754230130a4832411090a0a1094062038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeb0c62e60ca84ec6eb0c652e8244ac6281805221140c02a4091060450838007e00a) a3bZ)
 (a3bU 0x672056075846384566841419738413521320a97865423018fd089730eca64803209112a61d94c90426518254bc32a11884c7284a9876543210836489803405211140c10a4092038007e0a9) a3bZ)
 (a3bU 0x85264385706543486336126178143127250a96875432108bd80552d0ea86420da280aa5da150c841e3a2154c3b2a190830b302a97865432106345052111210c0c02a089404a038007e0a9) (a3bN a3bZ
 (a3bU 0xca8ec2e08c64cf028d0c4e64862a642a1403211105088c04a2094064038007e00a) a3bZ))))
 (a3bU 0x57398460762819865432715327658652421431009b8765410321d9809370eca826043b300a6e1d9504c8076600dcc3b2a181085fa04b98765432010bf405730eca8642017e806a5e1950c8403142254bc32a1890062842a97865431020c508352f0ca8604217d812a5e1950c8042fb0154bc32a190805f601b98765432100c4889730eca8624018910ae61d950c40831220dcc3b2a1908066304b98765431200cc605730eca86204198c06a5e1950c8403314254bc32a1890066282a97865431020cc503221140a4092049038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0b06e48e8eacc8a42c6c2f02826a44601241102c02a2090488861050838007e00a) a3bZ)
 (a3bU 0x63498527568734172617653645114235200ba76845203188580974ed08a6042eb2812a619cc85141ffc8254b3c118a282d0884a987645231091e509084c02a409108a06204c038007e0a9) a3bZ)
 (a3bU 0xc6b0f48432ca0ea902eb086eea648684242c1750eca862049eb012ea1d950c0493d6015d43b2a1810a7ba04ba8765432014f740552d0ea8624097e412a5a1d50c8412fc8154c339aa090237884a986735421046f105350ec4a62808961126a1d894d04112c2154b43a291882c3244a9687452130586484c02a209108c064052038007e188) (a3bN a3bZ
 (a3bU 0x10e0ca86c80c84e2cec6a2ec4422a466a81221140c02a049108886104c038007e00a) a3bZ))
 (a3bU 0xad08ee0ca8608f0cead0d064a6b0e464242281530eca8640296e80aa61d950c8412dd00cd3b42a10982558429a7685421034ab08352f0c8264a081920aa5e1904c81503240dcbb412a09813c442b9768254103278883350ce284a60984c0a6a19c50940d30980cd3c320992813d2829a78641320527a503821211108c08a404a038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xaf046c8cd08e6c4a86e6ca8826a422401221140c02a089048a06104c038007e00a) a3bZ)
 (a3bU 0x745836672506546184671987232114332509b87645320199f805370ec8a462133280a6a1d91484c1c8c2154c3b2299084024429a8765432108ae485241120c02a2094060851038007e0a9) a3bZ)
 (a3bU 0x7064586539145672654156875233212413009b876351240859803730eca6284107e8066a1d914c48171b00d4c3b2289183f34419a8765413207c84832411110a0a0894060452038007e0a9) (a3bN a3bZ
 (a3bU 0xcaa6cead06f0a6904c70e484862842201403241105088c04a2094061038007e00a) a3bZ)))
 (a3bU 0xc06304b308ea9306ecc304ec46ec688a46220156f0ca8240677700aade195048c0eee00dcbc32a118092da02b978654231025b403530eca8460274580aa61d9508c40e8b00d4bb42289901dc442a97684513023b8883350ec8a2640610c0a6a1d9144c08c2180cd3c32a09901842829a786541302308503241121088a2094049038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce206ee0ca90c4aa2cf04ae8a684428261805409241120c02a209104c038007e00a) a3bZ)
 (a3bU 0x7068154586376545162465438272324131009b8764523016fd805350ec8a640318680a6a19d1448c16b42154c3b2289903274429a7865432108c0505241120c02a109406084a038007e0a9) a3bZ)
 (a3bU 0x64716745706545863825718732325213140a987654321077380352f0ca84206ede206e5da114804db5a20dcc3b2298093b33019b6875430127624834092210c0c04a4092051038007e0a9) (a3bN a3bZ
 (a3bU 0x10a6ce8e0c8a6c4ec906e648842462c2a12411110a0c02a2094088860438007e00a) a3bZ))
 (a3bU 0xe084ca8d3070d24e82ca8e8c50642e26a4260136d0ea26804a5b00a6da1d44d0814b600dcc3b29a1009e3a02b98765342103c7403530eca8460273980aa61d9508c40e7300dcc33aa091819f442b986754120333e88352f0ca84620688a0aa5e19508c04d1140cd433a289901882429a8674513023104832091410a0a4091062038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xcaee0ca40ca82ec6c2f0e86426846842a1803421205140a4092060849038007e00a) a3bZ)
 (a3bU 0x74852665568934635416775812131423200b98765342108eb805730eca48602f4a80aa619d4c8501bfc2154bc32a1890426282a98765431205a2485221140c02a4090889061038007e0a9) (a3bN a3bZ
 (a3bU 0xce0c8a0cae6ceb0c2a4e50264826a264818054092111210c0c02a0864038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRRLLR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcae0a6cac50e4ae4a850e8648628226c1803421205090a4092060854038007e00a) a3bZ)
 (a3bU 0x7586206358694723654532625373412141009b687514320929803730eca46280dfe806a61d9504c81e3300dcc3b2a1810bf6281a98674531027ce483241121088a109048c062038007e0a9) a3bZ)
 (a3bU 0x870ea0eacf0b4328c4ca86842ece684c226401370eca86402b1f00a6e1d950c84163e00dcb43aa11809eea02b96875423103dd40352cf0a864027b980aa59e150c840f7300d4c3b2a19081dc302a98765432013b860352d0e8a4620824a0aa5a1d148c0504940d4b3c2a1188209242a96785423014124832111210c0a089408a038007e188) (a3bN a3bZ
 (a3bU 0xc4ca8ee0ca6eca30ad02e46826a2644814112051090c0c02a1094062038007e00a) a3bZ))
 (a3bU 0xb0e8c0c906ee0c8a4caf0ac42ea27026424681530cea68024913012a619d4d04092260154c33a9a009243a04a9867534102487405530eca84620735212a61d95084c0e6a4154c33aa118823f444a986754213047e885350eca846206aca126a1d95084c0d59414d433aa11881ff2449a8675421303fe4852211030c0c02a1064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10e0ca866c90ace7084e506ea4248a226c1241120c02a109048c060851038007e00a) a3bZ)
 (a3bU 0x857306857064585365862775362432121140a986754231096308972f0ca648210d5212e5da14c90421fa224d43b29920844d3049b7865324016e8509805403241110c10a204c038007e0a9) a3bZ)
 (a3bU 0x86314387706543826417265768542215130a968753420183d80552d0ea68402bc280aa5da15084c1a82214d433aa118838b3029a6875413206545052031410a0c02a4091048838007e0a9) (a3bN a3bZ
 (a3bU 0xe0ca80ca6c4e6eca70c46eb06428422a812411030a0c02a1090860454038007e00a) a3bZ)))
 (a3bU 0xea2c50ae8d00c8a6c6aed04e90e8c86246421530cea862405df012a619d50c840bbe0154c33aa1890176a04a98675432102ed40552ed0a846205d6112a5da15084c0bac2154bc32a118816c484a97865421302d8905350ec8a4620544c126a1d91484c0a898154c3b2a1908134284a9876543120268505221140c02a408904a038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0a2ec8cb06ec8b02c50e684846a246201821441209105082a1094062038007e00a) a3bZ)
 (a3bU 0x703650654365878618274671382124231450a987654321095f803530ec8a4026dc6206e619d50840db8a20dcc3b229081bb3281a98675420137664834052210c0c08a4092061038007e0a9) a3bZ)
 (a3bU 0x870654365720645832473677364123411250b968745310273980536d0e8a6204e6e80a69a1d4c49016ec214d43b2a118832c502a9876543210666605241102c029208905084a038007e0a9) (a3bN a3bZ
 (a3bU 0xce870ee0ca90ca90e4cce4264a842a2614112211090c0c02a4089050438007e00a) a3bZ))
 (a3bU 0xe0c72a508ac50a6cf0e264c2e50a8c2286840156cf08a246094f022ad9e11484c129e025d3b42a0918253a08ba7685421304a740934ed04682a065642269da08c5140cac8254b3c1920a8195888a967832145032b10952f0ca8642097d222a5e19508c412fa424d43b22990825f3089a8764523104be609084c02a408a05204c038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x82ef26e0ca8a4e90ad2b0c64a4c6284621803409211120c04a2094064038007e00a) a3bZ)
 (a3bU 0xc08b0e6eaca90ca9064aea4c4246822601221140c02a4091088460849038007e00a) a3bZ)
 (a3bU 0x705165483706548645257184267324216130a98765432108d780352f0ca84206c3a106e61d950804d87220d4c3b2a1809458301a97864530128b0503409221140c04a4092049038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca808c4b04c68cf0ce266824264ea14052411110a0c02a0894062038007e00a) a3bZ))))
 (a3bU 0x8563745749823664758314725647618321132009b7865021340d582136f0ca402681ab0226de194840d0356024db43a810a191ba109b68752014323741136d0ea4208646e81269a1d5084c063c284d343a920980c78489a68752143018f08934f0ca2864018d44269e19504c8031a844d3c32a1890063504a97865243101b092152f0ca84620361222a5e1950c8406c2424d3c328a19006f4509a7865413200de89134f0ca862401bd112a5e19450c808d18854bc32a099011a308a9786543120234609203140c025044c038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeca0ca8a10c62f088a2eae8684622644c1405221111088c02a4088454038007e00a) a3bZ)
 (a3bU 0x65458765638477612572614873143223100a987654320194140552f0ca48260f3d20aa619d4904c21ca214d43b2918a03b43029a7685321405e04858032211090c0c08a1054038007e0a9) a3bZ)
 (a3bU 0x67064727065376158325618572541313240a987654321062f205730ec4a8260be520ae619c9450c17ca214dc3b2920982f92829b8675214305f2485821441111088c02a4062038007e0a9) (a3bN a3bZ
 (a3bU 0xe0a8c90caeca6e4c8c6aaec42464628201221141082c02a1090860449038007e00a) a3bZ))
 (a3bU 0xe0c2aad30866f2850cca8ac4eb08626844220136d0e628a049cb00a6da1cc5148139600dcc3b29a100a71a02b98765342104e3403530eca846025d580aa61d9508c40bab00dcc33aa19081ca442b986754320139488334f0c8a2640850a0a69e19144c090a140d4c3b2a11881f8242a98765423013f04832091210c0a1094062038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc028cead0e86ca8f0c4ae650a4628462018034212051090c0a4092061038007e00a) a3bZ)
 (a3bU 0x837567617046358978236982651421235140a98765431209a1409530ec8a4602eb2112e61d950c806212224dc3b2a11884cf284a9876542310600489803221140c04a4092061038007e0a9) a3bZ)
 (a3bU 0x56075360576456376827338625432121140a98673154208a1085730eca8426103120ae619d4490c17c2214dc33928a184473029a8763251406bc505809411241120c02a1048838007e0a9) (a3bN a3bZ
 (a3bU 0xceae0a8c0ca8d0ee68d08e2626846442a1803405221140a408a060851038007e00a) a3bZ)))
 (a3bU 0x10eca7280ec84a8b06c8ceca86f06a424624201370ec6a840283b00a6e1d8d5084107600dcc33aa1180951a02b98675423102a3403350eca826407de10a6a1d9504c08fbc20cd43b2992009976029a87653241032ec03730eca8246085120ae61d950480d0a240cdc3b2298901822429b876453102304483209140a408a062051038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x120690ea4c8aae2a4ee2caca822c4686401084c02a089108c06105084a038007e00a) a3bZ)
 (a3bU 0x502693478764657168775183645114233200ba76823504197180974ed064a082f7e812a5da048d1421348254b3c091a28379884a98765432108c6509084c02a049108c06104a038007e0a9) a3bZ)
 (a3bU 0x85645748706543657861586173132132240a98765432107b7805530eca86420f6a80aa619d50c481e3a214d43b2298903932829a867453120634485241121090c02a0894062038007e0a9) (a3bN a3bZ
 (a3bU 0x106cce8e0c8a6c4ed087064e8a8424622a18052411110a0c02a2094060838007e00a) a3bZ))
 (a3bU 0xe704caca8f008ca6c2ee68d302e48822644a1530eca86042acb012a61d950c8055960154c3b2a18812a1a04a9876543012543405530ec8a4620566112a61d91484c0acc2154c3b2a11881a6444a987654213034c885530ec8a4620a88a12a61d91484c15114154c3b2299081bb244a9876453120376485221140c02a4092061038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xd00aecc0e68ace4b046eeac6846a2242818214032091410849108c062038007e00a) a3bZ)
 (a3bU 0x367065068795427625831751736415213240a987654320190d405530cea842611ed10aa61d94904c22498154bc3292098311282a98675431208864858032211090c0c08a4091038007e0a9) (a3bN a3bZ
 (a3bU 0x8c50aeca0eacce4e8c6708e62684224a1241102c02a109088a06044c038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRRLL : E19B.Tree :=
  a3bN a3bTRRLLL (a3bU 0x8706245539476806543165762378875163112240a9876541320161811530eca862402c3012a61d950c8405860154c3b2a09900afa08a987654312015f409530eca864202be80aa619d50c8405742454c33aa11880ae844a986754213015d085530eca86420291222a61d9508c405224254c3b2a10980a4482a98765432100a4891530eca84620149112a61d95084c0292214d43b2299080ad3089a87645231015a609350ec8a42602b4c0a69e1914c840561444d3c32291880ac2849a786452130158505221140c02a404a038007e2a7) a3bTRRLLR

set_option maxRecDepth 100000 in
private def a3bTRRLRL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xae2106ee0ca8cb08a24ec4ea64c84282614052211090c0c02a4090449038007e00a) a3bZ)
 (a3bU 0x7854203655297463654372654373162411009b687543210921803730ce8a6420d8a806a61d9508c41b1300d4c3b2280993ef281b98675410327de4832411090a0a2094089060438007e0a9) a3bZ)
 (a3bU 0x8ecaed06ae0a8cc306c9064724e30264482a1530eca68402aaa222a61d94c90055544254c3b29a100a54848a98765324014a908974f0ca68420ae5222e9e194c90415ca425d43b29a10822c448ba876532410458889570eca68420af8c22ae1d94c90415f18255c3b29a10817b248ab8765324102f6489803421240c04a2054038007e188) (a3bN a3bZ
 (a3bU 0xca0ca0ca4e2e6cec82508e682466428a1803405211140c1092088864038007e00a) a3bZ))
 (a3bU 0xe0c2ad0b2870a92e64ca864ec6e8c26844220136d0e6a28048df00a6da1cd450811be00dcc3b2a1180a36a02b987654231046d403530eca8460258580aa61d9508c40b0b00d4c33aa0918191442a986754120332288352f0c8a26408c0a0aa5e19144c0918140d4c3b2a1188189242a98765423013124832091210c0a2094061038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x6e8d0e0ca870c4ec87064eca4826242a18034052090c0c08a2094051038007e00a) a3bZ)
 (a3bU 0x670563407982668178264546158435121230a987625314097c905530ce86a24120510a6a1d8d48501f19814d43b1298a04b0282a986743512089e485803421211141088c08a2038007e0a9) a3bZ)
 (a3bU 0x4876502758676534748654346571233121009b8674521305cd803730ec6a2480eee806a61d9490c41dd300d4c33aa0901be54419a7864530127d05032091110c0a209046404a038007e0a9) (a3bN a3bZ
 (a3bU 0xce20c6e0ca8ce4aad08b042ea684428261805409221140c0291088864038007e00a) a3bZ)))
 (a3bU 0x614870652053876436729328467942583251410a9876354210219111530ec6a4820432212a61d8d485008644154c339aa10810c848a9867352410219089530ce6a428043210ae61d94d0840862445cc3b29920810c484b9876532140218905730cea68420431122e619d4c9040862225cc33a990a010c4429b876543102248611370eca82604490c126e1d95040c89218154c3b2a1908109288a9876542310212509530eca84260424a0aa619d50c8408492454c33aa1188109244a9867542130212485803421240c40a2038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeca0ca80cae6ec2ec490246e24684628a14052111410a0c02a2090864038007e00a) a3bZ)
 (a3bU 0x73865165563984635712647528242431100b9876352104957805730ec8a4206f6680aa619d0c8541a342154c3b2a1908407282a9876543210670485241102c02a1092088862038007e0a9) a3bZ)
 (a3bU 0x706250645067458631614747382143321250a987654312070980952ed08a4620e02112e61d950c805c12825cbc32a1900b7e284ba687543210652489405241120c029108c062038007e0a9) (a3bN a3bZ
 (a3bU 0x10a8ce8e0ca86cea250ac46e46246ca2812411030a0c02a109088c060438007e00a) a3bZ))
 (a3bU 0xcae0ca60a8e2d10864b0648eb0e26862442c152d0e8a4620a2a212a5a1d1484c1454415cc3b229188286504b987645213050ca0552cf084a620a25112a59e10944c144a2154c3b29920821f304a987653214043e60534f0ca648025f0a1269e194c8104be1414d3b421928825b2449a7684321504b64858034412110a0c1094038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xca8ea0ce8a6e48e2d24306e24866c42a1803405209140c08a4091062038007e00a) a3bZ)
 (a3bU 0xe0ca80ca6702cacee6c30eac6428244a812031210c0c02a0889060451038007e00a) a3bZ)
 (a3bU 0x756810654639428754675427615234312100ab6783145208c7803730eca82640f2e806a619d4904c182300d4c3b229900bf4281b97685421037ee4832111050c0a089408a062038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca880caee50c68cee4c646286242a1403211109084c04a209404c038007e00a) a3bZ))))
 (a3bU 0x8062470543605643878165282367781231352140a987654132021d811530eca8624043b012a61d950c8408760154bc329a10810d888a978653241021b10952f0ca6428043620ae61d950c4085f2845cc3b2a09810be504b987654103217ca0572ed0a864201a9122e5da1508c40352225cbb42a109806a4429a8675342101be611350cea6482037cc126a19d4c85006f9814d3c329a1080932889a78653241012650934f0ca6428024ca0a69da14d08406a9244d3b42992080d52449a7685321401aa4854032210c0c2094038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc90e64ca90ae42cec6a2caea228466401241120c02a089048a06104c038007e00a) a3bZ)
 (a3bU 0x751706545028364578167443865246331120a986751432093b085730cea648211a180ae61d95048c18424154c3b28921839b282a9867512430846485803411221140a1088864038007e0a9) a3bZ)
 (a3bU 0x706540356328671148845754378321421560a9876325401611805530ec64a802c1e80aa619d14c4817522154c3b2299082dd2829a86745312059c4852031410a0c02a0891061038007e0a9) (a3bN a3bZ
 (a3bU 0x80e2a6f0ceca624ec86aa8e464c4a28201241121082c02a089106044c038007e00a) a3bZ))
 (a3bU 0x100a6ce0ca88caf2508ad0ac2ee304a24864261530eca860429a6812a61d950c80534d014d43b2a11882688849a8765421304d1105730eca6482099d412e61d94c850133a815cbb4291a08266444b97685231404cc88536f0ca6482053ca126de194c8500a79414d3b42992082112449a768532140422485803221090c1094064038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe08e6ce0ca8c30aeca90ae2ca682424461809405221141090c02a4052038007e00a) a3bZ)
 (a3bU 0x627036587064531867635925718435112240a98765324108a308972f0ca64803351212a5e1950c841e22224dc3b299200cc43049a78654321075a489805411241120c02a1054038007e0a9) a3bZ)
 (a3bU 0x506470650468736275756485726312241130a987654321075b405530cea8624102e10ae5e194d048220a415d43b28a190405302a97865312405b4485811221140c02a4088851038007e0a9) (a3bN a3bZ
 (a3bU 0xc6e0ca0af086ecae62d02ce682a4264481811209141084c02a4092061038007e00a) a3bZ)))
 (a3bU 0xe084c0ca80a508cecea4d062f0e2c662a26481730eca680427d3012e61d94d0804fa60154c3b2921881f3884a98765241303e7105730cea486207a9112e619d4904c0f522154c33a9a1081ad304a986753412035a60552f0ca468204bca12a5e1948c5009794154c33a921881a9244a98675241303524854212110c0c02a4092038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10c6028e0ca86d04864c26e8ca28446e2a1805241121090c02a2094048838007e00a) a3bZ)
 (a3bU 0x72836565806453847371681673141324250b987645231096d805730eca84602e0a80aa61d95048c1e342154c3b228918460282a987645213064c485241120c02a109088c062038007e0a9) a3bZ)
 (a3bU 0x706350654067516471426783724421231350a9876543210789805530cea86240d2210ae61d95048c1e128155bc329920839b2829a7865314205b4485411221140c0291088864038007e0a9) (a3bN a3bZ
 (a3bU 0x104acd0e0c8a6acf0ac6c28a826468e2412111210c0c02a2094088860438007e00a) a3bZ))
 (a3bU 0x80ce4712a10a2ecca246f1086c6c8e264824a156d0e028a6475b082ada1c4114c8eb60855b3c009a92297a20ab67810352452f421530cea48260532482a619c9504c0a64884d343a89a102658a09a6871534204cb121530ec846a2064d482a61d890d440c9a884d3c32091a81df4609a7861423503be8a1082c0290860851048438007e188) (a3bN (a3bN a3bZ
 (a3bU 0xe0ca8caa470ec8ec906ee8ac64284262012031410a0c02a0490889061038007e00a) a3bZ)
 (a3bU 0x765064560758433728417682164142321350a98765432108ff805730eca864211e910aa61d95084c1ac98154bc32a1098440282a97865341205e2485403241111088c08a2094038007e0a9) (a3bN a3bZ
 (a3bU 0x6b0ec48ce8d048b06ca86ec28a6422401241102c02a109088a05044c038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRRLRR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe2c0aee0ca8d06ac4e3046ac864a426281809403211140c04a4092048838007e00a) a3bZ)
 (a3bU 0x706230645378562178715254328154231460a9876523401931805530cea28640db610ae61d94c50817b24155c3b292098394282ab86752413073c485403221140c20a4089060838007e0a9) a3bZ)
 (a3bU 0x100ae6c8aec85274cb04c6c82a68e3024286401370eca028647cf0426e1d94410c8f9e044dbc328091a2c9a109b786510234593411350cea8264079e1426a19d450c80f3c2454c3b29a108259510a98765432104b2a11530eca68420779242a61d950c840ef24454c3b29a1081fb450a98765432103f6891241102c026085044c038007e188) (a3bN a3bZ
 (a3bU 0xe906c0ca8102ccf0eac704e224a462a6812211110c0c02a409086044a038007e00a) a3bZ))
 (a3bU 0xc902e6eca900ea868cae870c6aed04a26442172f0ca68204943012e5e194d0049286015cbc329a010a41a04b9786534201483405530cea84620676112a619d5084c0cec2154bc32a190824f484a978654312049e905350eca86420938c126a1d950c481271814d3c32a19081332449a786543120266485221140c02a108c051038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0ce86a8d0e6ca864cee70a4a468242201803421209141084a4092061038007e00a) a3bZ)
 (a3bU 0x72536856870654754185984713141233260ab786453210987805750eca8462130e80a6a1d91484c1c9c2154c3b2298904114429a786541320822485241120c02a0894062051038007e0a9) a3bZ)
 (a3bU 0x704863506548745467627478326212133150ab876435210861805570ec86a4210be80a6a19d4c85019042154c3b2a18902e54429a87654321083e505221140c02a0891064049038007e0a9) (a3bN a3bZ
 (a3bU 0x4ece0ac60ca90e88ace8f0ac86a2244261809405203110a049406084a038007e00a) a3bZ)))
 (a3bU 0x6ec2b0eca8a930ece502a86cb0c468446220152f0c8a624070f012a5e1914c840e1e0154bc3229890167a04a97864532102cf40552ed0a8462070a112a5da15084c0e142154bc32a19081c1484a9786543120382905350ec8a4620630c126a1d91484c0c618154c3b2a190812c244a9876543120258485221140c02a4089052038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10c20aee0ca86eac6d04a42ec846a4262818052111210c0c0294088862038007e00a) a3bZ)
 (a3bU 0x746015676387453257653487426321542100a9786543210965105530eca46802dd180ae59e1448d0221a215cc3b29a09042d302b968751423059a4858034212090c0a2094051038007e0a9) a3bZ)
 (a3bU 0x702650645065721367721683274143321450a987654320175d80552cf0a42680d9610ae5e1950c481d4a4155c3b299208394302b9786531240678485403211140c10a4088852038007e0a9) (a3bN a3bZ
 (a3bU 0x10ae8b0e0c8a6ec4c70904c6ec8424622a1803241109084c04a2094061038007e00a) a3bZ))
 (a3bU 0xc0a9270e4ea70eca84c87050ca6e4c2428260174ed0a86024947012e9da150c40928e015d3b42a18091aea04ba76854310235d405350ce246a8080a4126a19c48d1410148154b43918aa0196884a968723145032d10552f0ca84620971212a5e195084c12e2414d43b2a11881b63049a87654213036c605082c02a408a05104c038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xe0c680e20ca886ce6ec2e86ca2468442a1805241110c029408886044a038007e00a) a3bZ)
 (a3bU 0x706450643258763178375441873321152460b98675342018e1805530cea48260c2610ae61d950c481e72414dc3b2a091839d2829b8675412305be485409211120c02a088c064038007e0a9) (a3bN a3bZ
 (a3bU 0xe8c0ca80a6ec2e48e6af04284a262648c1405241121090c02a0894062038007e00a) a3bZ))))
 (a3bU 0x70541658a94134395872654312877416536221009b67815403222d80936cf02a860445b00a6d9e0550c808b600dcb43a8a019116a04b968751430222d40572d0ea2864045a806a61d950c0844ab0254c3b2a1900895602a987654321012ac03530ec8a4620389212a61d91484c07124154c3b2290818e2481a98675423101b2889530cea8426036510aa619d50840c6ca20cd43b2291880d92849a8764521301b2505350ec8a4206364a066a19d508c40711224d433aa10980e22429a8675421031c44832111210c0a2064038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10a40aee0ca86d08a68aee8ac86c2426241803241109084c04a2089054038007e00a) a3bZ)
 (a3bU 0x65743846843297456335762746215123100b9876501234949821730cea064830ca842a5da150c8421b42854c3b28a1183f2310a98765142307d4521241102c02a049088904c038007e0a9) a3bZ)
 (a3bU 0x870654363750621675587321367214123540b98672513046ab805370ce4a2608d5280a6a19d0c4941a9c2154c3b2a18903494829a87654321065c505241102c02a108a062048838007e0a9) (a3bN a3bZ
 (a3bU 0xac90e2eca8ecac26c8ae6a86464282401241102c02a088a061054048438007e00a) a3bZ))
 (a3bU 0xe06ac0ca8ce930a46f0248d07262ce824264a1530eca862409ef012a61d950c8413de0154c3b2a1890279a04a98765432104f340552f0c8a64207a1112a5e1914c480f422154c3b229908142304a987645312028460552f0ca86420584a12a5e1950c480b094154bc322990818e244a978645312031c4852211110c0c02a4092038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0caa0d08e6ed0424eceb026826a4426818054032211090c0c08a1094038007e00a) a3bZ)
 (a3bU 0x276065604381797427426986371453121350a9786132540903085730ec62a48120510ae61d890d4426598154bc32129884cb282a987654321091a485803421241108c40a1092038007e0a9) a3bZ)
 (a3bU 0x605827478514765625534613867313421200ba8765342108ab805750eca68420c0a80aa619d4c850167c2154c3b2a19084564829a8765432105ae485241120c02a0889061054038007e0a9) (a3bN a3bZ
 (a3bU 0xe08ac0ca870cee4aaf08248e2464628ac12111210c0c02a0890464048838007e00a) a3bZ)))
 (a3bU 0xe0c4ad30a86a9306e4ca864ceea46c6824220136d0e8a260488b00a6da1d144c8111600dcc3b2a11809a6a02b987654231034d403530eca8460256580aa61d9508c40acb00d4c3b2a0918209442a9876541203412883530eca82640830a0aa61d9504c0906140cd43b2291881842429a876452301308483241121088a2094061038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10ccaac526f02ec6e28ac8ae8462284601409221141084c02a4091088838007e00a) a3bZ)
 (a3bU 0x606572754962834261762478135415323100a9876543210976c0372cf0a840271f5106a61d914840e56980d4bc32a1081ca1281a97864521036d84838094052211110c0a4092038007e0a9) a3bZ)
 (a3bU 0x567658245783664585612148374132132009a8765432107c5405530eca42680dc120aa619d448d01d52214d43b2909a03d02829a8675123407b04858092111210c0c02a4060838007e0a9) (a3bN a3bZ
 (a3bU 0x10e0ca86a60a8c82ece68e26c422c4864a1221140c02a089048906104c038007e00a) a3bZ))
 (a3bU 0xcaa090e2c0d0e8724caca8ef2a25064824261530eca84620a3e112a61d95084c147c214d43b29a010aaa6049a876534201554c05730eca46820a6d412e61d948c5014da8154bc329a10815b444a97865341202b688534f0ca48620b00a1269e194904c1601414d3c329a10816b2449a7865341202d648582140324111094062038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xe8caca6e0ca82ce82ece70846228464a12111410a0c02a0490860848438007e00a) a3bZ)
 (a3bU 0x306498557684567564836722853212143100b9867501234801821370cea042690228426a19d504c81ab4284d43b2899203ec4909a8765213407e4521241102c02a108c060848438007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca8e68ec62cac870ae28628442a401809403241090a0492060854038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRRLR : E19B.Tree :=
  a3bN a3bTRRLRL (a3bU 0x86495170736528295473713647655632823411009b8761540321bb809370ec2a860437700a6e1d8550c806ee00dcc3b1aa01085ca04b98763542010b9405730ec6a8420172806a5da150c8402ec2254bb42a189005d842a97685431020bb083530ec8a6042291812a61d914c8045230154c3b2299080a4601b976854231014a88972ed0a8426029510ae5da150840c52a20cdc3b2a190805e3049b8765431200bc605370eca86204178c066de19508c40531424dbc32a10980a62829b78654210314c503241120a209104c038007e2a7) a3bTRRLRR

set_option maxRecDepth 100000 in
private def a3bTRRL : E19B.Tree :=
  a3bN a3bTRRLL (a3bU 0x4eca306b0ec82c96b530ee6ac84ead23046864201370eca8064212f0226e1d950c08425e024dc3b2a190084bc029b876543210097803730eca806420ae822e61d950c08415d025cc3b2a190082ba02b987654321005740352f0ca864200b2122a5e19508c401642254bc32a109802c842a978654210305908352f0ca806420ad822a5e1950c08415b0254bc32a190082b602a9786543210056c03730eca864200b1122e61d9508c40162225cc3b2a109802c442b9876542103058883730eca864200b8c22e61d9508c40171825cc3b2a109802e302b987654210305c60352f0ca864200b8a22a5e19508c401714254bc32a109802e282a978654210305c503530eca86420088922a61d9508c401112254c3b2a1098022242a9876542103044483221140a4092038007e406) a3bTRRLR

set_option maxRecDepth 100000 in
private def a3bTRRRLL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeca06e8cc8ea64cac870a4e84682a22401803409241090a0892060454038007e00a) a3bZ)
 (a3bU 0x56470657635842586574887462312241130a987654321081940352d0e68a02503e106e619c80d145a6220dcc3b01a128b58301b97863025416ae503805209110c08a4092048438007e0a9) a3bZ)
 (a3bU 0x106ecae0c86a0cae8c6e9024d29042e248426a1530eca86240adb012a61d950c8415b60154c3b2a118821d844a987654213043b08572f0ca84620a91212e5e195084c15224154bc32a190812b444a9786543120256885370eca64820af0c126e1d94c85015e1814d3c32a19082212449a786543120442485403241110c10a2054038007e188) (a3bN a3bZ
 (a3bU 0xc08caead068e4eca2e4ce2682468a642018054032091410a092089064038007e00a) a3bZ))
 (a3bU 0xb0ec2086d0ee0ca86d048e64c26ed0684422a134f0ca860248cf01269e1950c40919e014d3c32a1809232a049a78654310246540552f0ca84620579212a5e195084c0af24154c33aa1188192444a9867542130324885350eca864205b4c126a1d950c480b69814d343aa19081a02449a6875431203404852031210c0c02a4051038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0ca0ad086eae2ccf047024e8246a462818054032211090c0c08a4091038007e00a) a3bZ)
 (a3bU 0x287065840736147266781284637451323150a986741352097d08572f0c8642a120520aa61d950c8424b98154bc3091a283a6282b98673152406be485803409211120c20a088c038007e0a9) a3bZ)
 (a3bU 0x54387676450276564875886527213211430ba78650314282982156f0ca08264b7e842a5a1d50c481c5c2854c3b29a108413510a987651423065a4a1241102c0290889060454038007e0a9) (a3bN a3bZ
 (a3bU 0xc08e6cc4eb08a68eae6ceac6a628442201803421209141084a209104c038007e00a) a3bZ)))
 (a3bU 0x8543a97074265706548542764189851261631230b9876541032215809730eca8260442b00ae61d9504c8085600cd3c32982108f58849a7865302411eb10534f0ca604283d62066a1d94c1084414224d43b2981208828429a87653021410508374f0ca608423c1212e9e194c0904782415d3c329810a0f0481ba876530421138889750eca6048227110aea1d94c08504e220d5c3b2a0190923304ab876540231246605570eca8042648cc06ae19d500c846612255c33aa01188cc242ab867540213198483411220c20a4054038007e2a7) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc6e0ca806ecec8506ed0e8468a424622a1805411209140c02a108a060438007e00a) a3bZ)
 (a3bU 0x8657046350645716781246784322431123509a867543120953809530eca86421199212a619d14c842252224d43b2a190844b2849a8674532108ce4894052111410a0c02a4062038007e0a9) a3bZ)
 (a3bU 0x870653406350641457372457321212143560a978653420165380572f0c84a602dee80a699e15084c1bc42154bc32a189037a4829a8765432106f2605241120c02a088905104c038007e0a9) (a3bN a3bZ
 (a3bU 0xc0ae86ee70a8c82c8c6aac2e6242a48401221141082c02a0890489061038007e00a) a3bZ))
 (a3bU 0xeca80cad0a68e3304eaea2c93084c62448261530cea682409e2812a619d4d08413c50154bb4291a0827f844a97685231404ff08572f0ca84620a1d212e5e195084c143a4154c3b2a1188219304a9876542130432605530eca64820884a12a61d94c85011094154bb4291a0815f244a97685231402be485803221140c20a4089038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xd0a0ca04c8ee2cac6eaf03268264642a81805403211120c20a0894060438007e00a) a3bZ)
 (a3bU 0x745567870653457218645894216326114230a978654103290b085730eca8026521510aa61d95048c26818154bc32289184d0282a98765421308d6485803411221140c08a4092038007e0a9) a3bZ)
 (a3bU 0x64857376545871651462573268212314300ab8764352108c3805570ec86a420df680aa619d4c8501c7c2154bc32a18904564829a8765432105a4485221140c02a0889064051038007e0a9) (a3bN a3bZ
 (a3bU 0x10ac8e8e0ca68d0e502ac2e626426ca481241121090c02a049088c062038007e00a) a3bZ))))
 (a3bU 0x8054769976524438765652748179241861313200a98764021531eb821530ec8402a63d7022a61d908414c7ae0254c3b2010a9903a10a9876420153207411530ec8420a640e81269e191484c02cc284d3c32128980598489a7864215300b3089350eca4862041d2426a1d9508c4083a444d43b2a19081074849a8765243100e88a1350eca846201d11226a1d950c8403a22254c3b292188105310a987654231020a611530eca86420414c126a1d950c8404c9284d43b29a1080992489a876532410132489241102c02a0450438007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xad086ec490eca2cca8270e442286a6401241120c02a0494089060851038007e00a) a3bZ)
 (a3bU 0x743685572606546858647587262134112309b876312504937805730ec642a08d0e80aa619d084d419b42154c3b2a19084224829a876534210668485241102c02a2088861050838007e0a9) a3bZ)
 (a3bU 0x803764547656571457152675726212313400a96875342015fd80552cf084a602bf680a699e15084c17e42154bc32a19082e54829a8765432105c2605241120c02a1088854049038007e0a9) (a3bN a3bZ
 (a3bU 0xa090ce6ececa84aea86cce4a2448266201221140c02a089048a064049038007e00a) a3bZ))
 (a3bU 0x90b2ce40ed026a6e8c8c30e68c865062a44201370ec6a480271b00a6e1d8d49040e3600dd43b229180a62a02ba8764523104c5403350eca8624073220a6a1d950c408e6440cd433a9a1009476029a86753421028ec03730eca8426060d10ae61d950840cc1a20cdc33a289181f92429b8674512033f24832110c0a2094060852038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x108cce8e0c8a6aed0ca4b046ea462462281803209141084c04a1092064038007e00a) a3bZ)
 (a3bU 0x706545638013677267653382967231412540a98765432019a7805530eca68240c1e10ae61d9508c41ec2215d43b2920984c22829b87654123080c485403209120c08a1094064038007e0a9) a3bZ)
 (a3bU 0x74835657804653648762383267212341150b9876542310885805730eca86402eae80aa61d91484c1b1c2154c3b2a0918402282a98765412305b0485221140c02a4092089060838007e0a9) (a3bN a3bZ
 (a3bU 0xca0ae0ca6e4ce88e2cf062428644682a1803421209110c0892088464038007e00a) a3bZ)))
 (a3bU 0xae10c480c702f0ca86d02e86c906e4628442a1370ce648a0249f00a6e19cc9144093e00dcc3b2291809bba02b9876452310377403350ec8a246061210a6a1d914480cc2420d4c3b2a11809bb602a9876542310376c03750eca8246061110aea1d950480cc2220cdc3b2289901e52829b8764513023ca503241120a2094060849038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeac0ca80ca6ed0e4ce70e84224864628a14052111410a0c02a4090862038007e00a) a3bZ)
 (a3bU 0x764067416487535427563425178521332100a9786524310969105530eca86402f5180ae59e14c49021f2214dc3b290a184913029b6875213405b64858034112210c0a1090854038007e0a9) a3bZ)
 (a3bU 0x754680652068743673471612847123143250a9876532410781805530eca64820efe80aa61d950c841b3a214d3c329a1082de2829a867534210774485221141090c02a4090860838007e0a9) (a3bN a3bZ
 (a3bU 0xc0c6f0c70e8a9046a48ee8ca84a6224201821403209141084a108c052038007e00a) a3bZ))
 (a3bU 0xcac0b08e700846e2c90ca86ee630c42682a41350ec8a6024a622226a1d9140c494c4424d433a2818926f6089a8674530124dec09730ec8a6402799422e61d9148c04f328254c33aa180914b448a9867540312296889350ec8a60429cca226a1d9140c85399424d433aa18109c92489a8675403213924898054032410a094062038007e188) (a3bN (a3bN a3bZ
 (a3bU 0x80f0c4a2ea8ec86c48e2ca68266ac44201221140c02a0492088864049038007e00a) a3bZ)
 (a3bU 0x706140654569386758276374286235143210a98675432108e3409530ce8a4602e0e112e61d914c8063aa4254c3b2a1188428284a9867542310604489803211120c04a208c064038007e0a9) (a3bN a3bZ
 (a3bU 0x10c8aeca80ca870af0eceac626464242812091410a0a209108c060250438007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRRRLR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeb08c0a8c0ca4eae6a8e508662446282c1405209140c02a4092062049038007e00a) a3bZ)
 (a3bU 0x706320654653877463784548763451231120a987654321092d803530eca20684bce206e619c54c10979a20d5c3b2a1081b9a2819b8674512037344834092110a0c10a0894060438007e0a9) a3bZ)
 (a3bU 0xa92c4e30cb00c86f2e6caa48ceaec6246842172ed0a64082b23022e5da14c0905646025cbb4218128a46a08b976843205148d40952ed06482a078e422a5da0c85140f1c8254b3c1920a824f888a967832145049f109530eca86420a38c22a61d9508c414718254bc32a1908296288a978654231052c509084c02a049408a04c038007e188) (a3bN a3bZ
 (a3bU 0xc0af06e08cb0e424d0b062ec82a6442681841403205111088c04a2064038007e00a) a3bZ))
 (a3bU 0xec8a8ce6b0cb08ea2c9024af2e68446224601350cea8426091f0226a19d5048c123e0254c3b2a1908246908a987654231048d209530ec8a6420765222a61d9148c40eca4254c33aa1908241448a9867542310482889350ec8a6420908a226a1d9148c41211424d433aa190823d2489a86754231047a4894051410a0c02a4062038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x84e0ca0ce68650e70c49064e6ac24822a18034092110a0c10a0894060438007e00a) a3bZ)
 (a3bU 0x53694718650647826782471864224311350ba7685230418ed80974ed0a6408319e812a619cc491421648254b3c1892282e18849a786542310870509084c02a409048a06104c038007e0a9) a3bZ)
 (a3bU 0x34658775466857346561837158121322400b978640153284782136f0c802a64b9e84269e19504c816742854c3b2a0918422510a98765234106584a1241102c0291088860450838007e0a9) (a3bN a3bZ
 (a3bU 0x4eae0ac40ca826eec2508e6c26c88642a1803409205140a0892064049038007e00a) a3bZ)))
 (a3bU 0xe10ca8680b0c4d0ae3082eec488e6c426264a156cf0a8640257300aad9e150c840ae600dd3b422918095ca02ba7684523102b940352ed0a864206de10aa5da150c804dbc20d4c3b192a00925602a987632541024ac0374d0ea8246062520ae9a1d50480cc4a40d5c33a29098189302ab867452103312603211108a408a05204c038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xe0d0a682c8eca8ca4ece704242468a2601241120c02a0890489061054038007e00a) a3bZ)
 (a3bU 0x437685634762873547465574282151231009a78650143268b82134f0ca048270b6842a5e19508c416ac2854c3b2a11883ea450a987653421085c621241102c02a089105044c038007e0a9) a3bZ)
 (a3bU 0x703650654056273756587378362421321140a987654321074d80352cf02840a6d3e106e61d9014c49cfa80d5bc3190aa03992819b867341502660483421209110c0892088464038007e0a9) (a3bN a3bZ
 (a3bU 0xa09068ed06eaca48ca6b04ecc424622801241121082c02a1090860454038007e00a) a3bZ))
 (a3bU 0xcb00ce86aa0ec644ed0e650d06ae448622281530eca86420a3e212a61d950c48147c414d43b29a010a546049a8765342014a8c05730eca468206b9412e61d948c500d72815cbb4292188144444b976852413028888536f0ca6482092ca126de194c8501259414dbb42921882272449b76852413044e48582140324109094062038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xeca6ace80ca8a2f0e2b06e884224664c12211110c0c02a089406044a038007e00a) a3bZ)
 (a3bU 0x257065467458331788364824133416122509a7865432108db40552f0ca42680c4d20aa61d95084c20c2214d43b2891a03d13029a87654213070e4858092211110c0c02a4050838007e0a9) (a3bN a3bZ
 (a3bU 0xf060ca80eca4e2c8cea2ad042a48642861403205141088c04a1092064038007e00a) a3bZ))))
 (a3bU 0x89651377065240573464356886792748324132109a7865021431e782134f0ca402863cf02269e1948410c79e024d3c32810a191ea109a78652014323d41134f0ca4208647a81269a1d5084c029c284d343a920980538489a6875214300a7089530eca486203b5442a61d9508c4076a8454c3b2a19080ed5049a8765143200e68a1350eca826401cd1226a1d950c48039a2254c3b292188104310a9876542310208611530eca86420410c126a1d95084c0429284d43b2920980852489a87652143010a489241102c0294050438007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10a8ce8e0c8a6f0a304ca64e46246ac281221141082c02a1090488864038007e00a) a3bZ)
 (a3bU 0x73654847806543765572387216212365140b9876542310943805730eca86402ede80aa61d91484c177c2154bc32a091849e282a9876451230684485221140c02a109208c060838007e0a9) a3bZ)
 (a3bU 0x870354604650654867457867456123122130ba78620435163b82174f0c4086a2c7a84269da15048c19b42854c3b2990a0338510a987652431066e521241102c0290489060448838007e0a9) (a3bN a3bZ
 (a3bU 0xe10acb0c8ec8482ea86c42ce428264a601221141082c02a0891060449038007e00a) a3bZ))
 (a3bU 0xe0c6a0ca86cf30a84f02c902ec8470842246a1530eca680249db012a61d94d04093b60154c3b29a0091e9a04a98765341023d340552ed0a846209d1112a5da15084c13a22154c3b2a1908154304a98765431202a860552f0ca86420560a12a5e1950c480ac14154bc32a1908192244a97865431203244852411030a0c02a1094038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc08ecacae9044b0268f062ec268a4642018054032091110a0a2094064038007e00a) a3bZ)
 (a3bU 0x167706450653746578246749582342521130a987654231093308952f0ca64803345212a5e1950c805852224d43b2992084c73049a78654321075c489805403241110c10a2054038007e0a9) a3bZ)
 (a3bU 0x61579384654827346737628563232145100ba76853210487780574ed0a84206bde80aa619d04c94203c814d343a190a832c882a978654231081c505082c02a109088c06404a038007e0a9) (a3bN a3bZ
 (a3bU 0x628aee0c8b0a8f0ca44f0c2c48a6422618034051090c0c08a1094062038007e00a) a3bZ)))
 (a3bU 0x4f0c690ecaeca90eca4b0c6904ae668242201530eca8640287f00aa61d950c8410fe00d4bc32118a81af882a978642310535f103730ec82a46085d40ae61d905480d0ba80d4c338a992013e442a986715320427c88336f0c842a6055ca0a6de1908540cab940cd4338a99202062429a86715320440c483441209090c0894062038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0c8eae308caa8cca46704e86428a426018054032091410a0a4091062038007e00a) a3bZ)
 (a3bU 0x376065067948253671851725836452112340a98765432018fd40552f0ca846212e510aa61d95084c1d198154bc32a10983a8282a986754312083c485803241109090c08a2094038007e0a9) a3bZ)
 (a3bU 0x76535647567482167625487341142231300a98765431207c180952f0ca84620f7a212e619d50c805e62224dc3b2a1900b97304ab6784523106504894052210c0c02a4091052038007e0a9) (a3bN a3bZ
 (a3bU 0xf00a86c04caace6c86f0c64e24628482a1241102c0292088460450849038007e00a) a3bZ))
 (a3bU 0xeb04c0ca8c0e6a3104eaeac4d2506286242681530eca86402aeb00aa61d950c8415d600d4bc30a12981ec842a97861425033d9083730ec82a4607b110ae61d905480cf6220dcc3b121a8829e302b987624350153c60352f0c84a620a78a0aa5e19094c054f140d4c3b2a1908207242a987654320140e483421241108c40a1092038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xaeae8ce0ca6eacd02b02ec68264264481411241109084c02a1094062038007e00a) a3bZ)
 (a3bU 0x607653815487626438361478325435212100a987654321062ec03530ec8a024714d206a619d14408e29a20cd43b2a0091c532819a8675410238a6483821441205111088a4062038007e0a9) (a3bN a3bZ
 (a3bU 0xb0ec208ce6ec8aa8cca8c2ea64826442012111090c0a4092088262050438007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRRRL : E19B.Tree :=
  a3bN a3bTRRRLL (a3bU 0x7465654328795869344723814637765112312009a76840215318382134ed08402a630702269da108414c60e024d3b42010a98c0a109a76842015318141134ed08420a630281269da10c85403aa884d3b42118a80755089a7684213500eaa0934cf08642a0219242699e108c540432444d33c2109a8086484a96784321500a68a152cf08462a014d122a59e1084d4029a224d433a190a80b63109a86742315016c611350ce8426a02d8c1269a1d0c85405e9484d343a118a80bd2889a68742135017a509205141082c0248438007e2a7) a3bTRRRLR

set_option maxRecDepth 100000 in
private def a3bTRRRRL : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xa08f2c704ecca4ace6a8ce8a2824662401082c02a109088c06045404a038007e00a) a3bZ)
 (a3bU 0x608472535877634216653446157311425200ba87653421072f805750eca684210a280aa61d95084c167c2154c3b2a18903904429a876543210924505241120c02a089106104c038007e0a9) a3bZ)
 (a3bU 0xece0a8c08ac6f102ac50c4aec82f06284426152f0ca68042b16222a5e194c108562c4254c33a9a100a80508a9867532401500a0952ed0a684027d1122a5da14c9004fa2224d433a9a100a953089a86753240152a60934f0ca68402914a2269e194c9005229424d3b429a100a922489a7685324015244898054032210c0c2094038007e188) (a3bN a3bZ
 (a3bU 0x826ca8e0ca870ca24a70e4c64ca42e281405241121090c02a2094048838007e00a) a3bZ))
 (a3bU 0xac4e70a8ec8f30c26c4f06c2a8a6e2864240152d0ea480268ef012a5a1d49040d1de0154b43a920099d8a04a96875241033b140552cf0a46820736112a59e148c500e6c2154c3b2990a023a504a9876532410474a05530eca64280604c12a61d94c9040c098154c3b2990a01fc284a98765324103f8505241102c029108a04c038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce40c8e0ca850c6c8e47084ea6824262a1803421241108c40a2091048438007e00a) a3bZ)
 (a3bU 0x506498327767546275428356275123141300ba76842305195d80974ed08640a312e812a619cc491420fc8254b3c1892283218849a876543210870509084c02a049408a06104c038007e0a9) a3bZ)
 (a3bU 0x85645874706543862563578276123231140a9876453210833805530ec8a6420dae80aa59e114c48177a2154c3b2299083af302a97864532106325052111410a0c02a4092048838007e0a9) (a3bN a3bZ
 (a3bU 0x6d04aecaad0eac46e8ce68a8286422401241120c02a209048886104c038007e00a) a3bZ)))
 (a3bU 0xe802d0a10ca48f30c42b0c6aecec6a6462248134cf0a02864583042699e14410c8b06044d33c280a1915fa109a6785104322bf41134cf0a8246057a142699e14508c0af42454c3b292188137510a987654231026ea11530eca4862054d242a61d9508c40a9a4454c3b292188139310a9876542310272611241102c0288854048438007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xce0ca80ce68e86c70c484f066a482422a1809403241105090c04a2050838007e00a) a3bZ)
 (a3bU 0x6042715583776542515264783268324131009a876534210947805370eca486030be80a6a19d4c85017e42154c3b2a18903224429a876543210858505221140c02a089106104c038007e0a9) a3bZ)
 (a3bU 0x65607530584275746761586172132424130a967851342070d085530eca86402e2980ae61d950c481c4a8154bc32992083542829a7865431206ee48580340922114091088864038007e0a9) (a3bN a3bZ
 (a3bU 0xce808e6e0ca906ac6c4ee6c464a242a281411241109082c02a2089050438007e00a) a3bZ))
 (a3bU 0x8ae3310e86ca0eac2aced04ace4704642628136f0ca0248667b0426de1944090ccf6044dbc32809a128ca109b78651034251941134f0ca8246068614269e194508c0d0c2454c3b29a10819b510a9876543210336a11350eca284609592426a1d95048c12b2444d43b29a09023a2509a876543120474491241102c028c060850438007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc6ef0ae08caead02c5302a48248a648261803421209140c40a1092060438007e00a) a3bZ)
 (a3bU 0xe0a8c90caeca6e4a8c6aac4e24646282012031410a0c02a1090860449038007e00a) a3bZ)
 (a3bU 0x705260654648375674871372168143132250a98765432108cf805530eca8642119a80aa61d950c8421ba214d3c32298902e32829a8674531208204852111410a0c02a4090862038007e0a9) (a3bN a3bZ
 (a3bU 0xec80ca804eac62eae8682f0a2a466428c14032051090c0c04a1092064038007e00a) a3bZ))))
 (a3bU 0x26851764387575a9483654523683792134211009b68754103221f80936d0ea8260443f00a6da1d504c8087e00dcc3b2a18108f2a04b98765432011e5405730eca864203ca806a61d950c8403d42254c3b2a189007a842a98765431020f5083530ec8a60423c9812a61d914c8047930154c3b2299080f2601b98764532100f4889730ec8a62401e910ae61d914c4083d220cdc3b2299081142849b876453120228505370ec8a6204450a06a61d9508c403312254c3b2a1098066242a98765421030cc483241120a2094061038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0690eab04ecaa8ca8c4e8d04282664201241102c02a089206105044c038007e00a) a3bZ)
 (a3bU 0x6074153874689372654675331283252141009b68751432093f803730cea48260d9e806a61d9504c81e3b00dcbc3228118be8281a97684503127da4832411090a0a109048c062038007e0a9) a3bZ)
 (a3bU 0x85626751706543586635841875413234120a9876524301623805530eca48602c4280aa619d50c481772214d43b2a09902e42829a8675412305aa4852031210c0c02a1094060838007e0a9) (a3bN a3bZ
 (a3bU 0x10e0ca86ac0c6b0ce6e8ce68c42864224a1241102c02a209048886104a038007e00a) a3bZ))
 (a3bU 0xb0e5206e90ce0ca86c630e28d04ce8862244a1530eca862409bb012a61d950c8413760154c3b2a189026da04a98765432104db40552f0ca864205d5212a5e1950c480baa4154bb42a19081bd444a976854312037a885350ec8a64205b8c126a1d914c480b71814d33c2299081a82449a6784531203504852211110c0c02a4052038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xae0ca80b0c688aec4eb0e84c64c82422618054032091410a0a2091064038007e00a) a3bZ)
 (a3bU 0x564870650374687266714982147132243150a9876524310995405530eca26840ea210ae61d950c8422a22154c3b2992084bf282ba8765213405be485803221140c20a4090861038007e0a9) a3bZ)
 (a3bU 0x845670653075647368267467823321241150a9876543210899405530cea28640dc210ae61d94c50821da415d43b289920406282ba8675132405ce485809221140c02a4089060838007e0a9) (a3bN a3bZ
 (a3bU 0x2ae04ee0ca906caac8f0cea6c486628241803405211140c10a4088852038007e00a) a3bZ)))
 (a3bU 0xf0824cca86f00ca826e510e4c4caea642268134d0ea026847fb04269a1d440d08ff6044d343a809a11fda109a6875103423fb41134cf0a824606ae142699e14508c0d5c2454c3b29218817e510a98765423102fca11530eca486207f1242a61d9508c40fe24454c3b2921881fb310a98765423103f6611241102c028885044c038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x6290ee0c8ad0a4ac8e50ec2c48a6242618034052110c0c10a2090854038007e00a) a3bZ)
 (a3bU 0x826047657065348164761562758354112230a987654312096f40952f0ca86420f7d212a5e1950c8422d2224d43b2299083d23049a7865432107004898052211110c0c02a4052038007e0a9) a3bZ)
 (a3bU 0x85267645706543617864318264413132250a98765432107a7805530eca86420f4a80aa619d50c481e322154c3b2a190833d2829a86745312071a4852411110a0c02a0894062038007e0a9) (a3bN a3bZ
 (a3bU 0xeca0ca08cb06e4d0e2426d0e28644682a18032051090c0c04a4092061038007e00a) a3bZ))
 (a3bU 0x2aece0ca8cf286b064f0c866912c4684422a1530eca86402abe80aa61d950c84157d00cd3c31228981af8429a78624510335f08352f0ca26840aad20aa5e1944d00955a40d4c3b2a19081b3442a9876543201366883370ec28a460a78c0a6e1d851480d4f180cd43b2a19081562429a8765432012ac483821209110c08a4052038007e188) (a3bN (a3bN a3bZ
 (a3bU 0x104ac2ae0ca86aecca70c28a826468e2412031410a0c02a109088c060438007e00a) a3bZ)
 (a3bU 0x843765654a7239712347167365521143200a976854320190980552cf0a8460320e80aa61d950c841b198154bc3229908363282a976854321061a485241121090c02a2094088838007e0a9) (a3bN a3bZ
 (a3bU 0x10a4ce6ca0ca86e708ce4ec686224842a1221141084a4092088261050838007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRRRRR : E19B.Tree :=
 (a3bN (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10ca0cee0ca86a70ce4ca6ec4846242a281803241111084c04a208c050838007e00a) a3bZ)
 (a3bU 0x267706450753684238543734852345121160a978642315089d105730eca2864111940aa619c54c9017ca214dc3b210a983a52829a86714253091c485821403209090c0894062038007e0a9) a3bZ)
 (a3bU 0x10a2ec10ac8e08a6d0ead04a92ec84648626421530eca86042ade812a61d950c8055bd0154c3b2a1188179844a98765421302f3085530eca68420afd212a61d94d04815fa4154c3b29a108231444a9876534120462885350eca48620a74a126a1d94904c14e9414d43b29218821a2449a876524130434485803211140c10a2064038007e188) (a3bN a3bZ
 (a3bU 0xe0c6a0ca0ca8708e86ecec6882464242a18052410a0c0294089060450838007e00a) a3bZ))
 (a3bU 0xe030ca900c86acb086f088c4e48cf0464226a136f0ca0246850f0426de194408d0a1e044dbc328099225aa109b7865103244b541134d0ea8246069e14269a1d4508c0d3c2454c3b29a108256490a98765432104ac911530eca684205f9142a61d950c840bf22454c3b292188259310a98765423104b2611241102c02a085044c038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xeb0c28840ca8ac2e6c6cf04646ea24281241120c02a209048c061050838007e00a) a3bZ)
 (a3bU 0x74653756768546176542594821123241300a9876543210997803530eca04682e7e106e61d88d41057a220cdc3b0a8211cc8281ab8764512037f8483409211120c20a0894060438007e0a9) a3bZ)
 (a3bU 0x758360654063756375582772863421213140a987654231086b80552d0ea428610ca10ae5a1d4c508176a215d43b291a0842d302ab786534210840505411221108c02a109404c038007e0a9) (a3bN a3bZ
 (a3bU 0xce8e08c60ca8acea4ed04e6aa426426281809403205110a409206084c038007e00a) a3bZ)))
 (a3bU 0x90b2e2c0ed0a64e8caae88c6ed0a8246246201370ec6a84026eb00a6e1d8d50840dd600dcc3b2a11809c7a02b987654231038f40334f0ca8246073220a69e1950480ce6440cd433a992009286029a867532410250c03730eca8246061510ae61d950480cc2a20cdc33a290981822429b8674521033044832090c0a4092062051038007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x10ca0a6e0ca8704c886ec8c46864242e2a1805221141090c02a4088852038007e00a) a3bZ)
 (a3bU 0x6575037670645685372836835274321211409a86754312096108552f0c824a6123520ae619c9144c1afa214d43b0a9a104473029a7864132505f0505803441211108c08a404a038007e0a9) a3bZ)
 (a3bU 0x85614657706543726862431867432231150a987652430176b805530eca48602ed280aa61d950c481a82214d43b2a099033e2829a8675412306724852211030c0c02a1094060838007e0a9) (a3bN a3bZ
 (a3bU 0x10a0ca0c8aec68e48ed0e64886424622a1841405211108c0292088464038007e00a) a3bZ))
 (a3bU 0xce708a4a6ed0a2f086ed08cb0268c2482640136d0ea204689f70426da1d4048d13ee044d3c3280921a94a109a78651024352941134d0ea824604ba14269a1d4508c09742454c3b292188256510a98765423104aca11530eca684207f1142a61d950c840fe22454c3b2921881de310a98765423103bc611241102c029085044c038007e188) (a3bN (a3bN a3bZ
 (a3bU 0xe0ca80a8cace64aee8b084e664242682c12411110a0c02a0490860854038007e00a) a3bZ)
 (a3bU 0x7062845806453166574756347181321345209b78650421362582136f0ca064291d284269e195048c17742854c3b29218842e510a98765423107e28a1241102c029106085044c038007e0a9) (a3bN a3bZ
 (a3bU 0xeac0ca80ca6eec4ec290426e42682648a14052111210c0c02a0894062038007e00a) a3bZ))))
 (a3bU 0x86754290675435498372654428373826531211009b6875410321a580936d0ea8260434b00a6da1d504c8069600dcc33aa181089ba04b9867543201137405730cea8642026e806a619d14c84050c2254c33a298900a1842a9867453102143083530ec8a604226d812a61d914c8044db0154c3b22990809b601b9876543210142909730eca8624028520ae61d950c40850a40d4c3b2a1188084284a9876542130108505530eca84206210a06e619d148c40421225cc33a29098084242b9867452103108483221140a408a061038007e2a7) (a3bN (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xcea0ca08b06e48d08ce70ec482464622a1803221109084c04a4089054038007e00a) a3bZ)
 (a3bU 0x601873457387654342664732567522141300ab786542310649805750ec8a6420c9280aa5da15084c200c2154bc32289904a24829a876543120944605221140c02a108c05084a038007e0a9) a3bZ)
 (a3bU 0x672850847706535276568232681431235140a98765432106c180352d0e2a6084d3e106e61d9094c05ada80cdbc31892a03572819b768210543662483405209110c0892088464038007e0a9) (a3bN a3bZ
 (a3bU 0xe0ca80ca4ae26ae2cea64cf0462862c4812211030c0c02a1090860454038007e00a) a3bZ))
 (a3bU 0xe0a8c0ca80cb086ee4cab0e2506ce242626481730cea68204a0300ae619d4d048140600d4bb42918209f3842a97685230143e708372f0ca460827c520ae5e1948c050f8a40d4c3b2a189027d302a98765431024fa603730eca480627f8a0ae61d949004cff140d4c33aa1810943242a9867543012286483421211140c08a208c038007e188) (a3bN (a3bN (a3bN a3bZ
 (a3bU 0xc0cb00286ece8c4ce87048ce8a246462a1803441211109084c04a4092038007e00a) a3bZ)
 (a3bU 0x56568470573687587612139287241313240a98675324107c5089730eca6480334d212e619d4c9006342224d43b2a11884c42849a876542310898489805411221140c02a1064038007e0a9) a3bZ)
 (a3bU 0x768410654074385652781265638352213140a98674253018b7805530ce84a602f2680aa5da150c481a32214d433a29890336302a978654321059c5052411030a0c02a0891049038007e0a9) (a3bN a3bZ
 (a3bU 0xceae0c6a0ca8e2c42ce490e624864862a1803405209120a2094064049038007e00a) a3bZ)))
 (a3bU 0xea6c910ce8a60ca8c6eb04ea6e4d042422681350ec602a848a30426a1d8c41509146044d43b180aa1227a109a87631054244f411350eca826406fa1426a1d9450c80df42454c3b2a0918226510a987651423044ca11530eca68420659242a61d950c840cb24454c3b29a108138250a9876543210270491241102c0288860450838007e188) (a3bN (a3bN (a3bN (a3bN a3bZ
 (a3bU 0x60caa0cf08706e4e24d0ae2682ca442681805403241109090c08a2094038007e00a) a3bZ)
 (a3bU 0x865270654065737467681238174413132250a9867534201979405530cea28640c4e10ae61d94c508239a4154c3b2990a0491282b9867523140688485809221140c02a108c060838007e0a9) a3bZ)
 (a3bU 0x4057813075674651385365736786232112409b76850431263f821350cea06842b36842699e15048c1f5c2854c3b2921883ea490a98765342107d8621241102c02a088905044c038007e0a9) (a3bN a3bZ
 (a3bU 0xcb06a68ec8e624a28f04e684822c4a6014052110c0c02a2094060852038007e00a) a3bZ))
 (a3bU 0xca0e6b02c8d0ea50c6ec6912e4308862442a1530eca86420a4e10aa61d950c80549c20d4c3b2a1900a9c602a9876543210538c0372f0c82a460aad20ae5e1905480d55a40d4bc32a1188157442a97865423012ae883370ec284a60aacc0a6e1d850940d55980cd43b2299081572429a8764532012ae483821441211108a4052038007e188) (a3bN (a3bN a3bZ
 (a3bU 0x8ecac2ec6ae68eaea4c4e2842686a42018032110c0c049088a064052038007e00a) a3bZ)
 (a3bU 0x37587625706542863827662834241314150a987654320191580552f0ca8624112220ae5da148c502052215cc3b29a108489302b968751423063e4854032090c0c08a2094051038007e0a9) (a3bN a3bZ
 (a3bU 0xeac0a8ce8e6a6a48ca6e704c648224c201805409203090a0892060454038007e00a) a3bZ)))))

set_option maxRecDepth 100000 in
private def a3bTRRRR : E19B.Tree :=
  a3bN a3bTRRRRL (a3bU 0x5071486706540468734516862857846253221130a97865421031d141152f0ca824063a2812a5e1950408c7450154bc329a108061888a97865324100c310952f0ca6428018620aa5da14d08405fc2454bb42992080bf844a976853214017f085750cea8642038d422ea19d508c4071a825d433aa10980e3502b97685432101ce89172ed0a8462039d112e5da15084c073a2155c3b29a1080aa308ab876532410154609570eca642802a8c0a6de194d0840559444dbc32992080ab2849b786532140156505821240c029404a038007e2a7) a3bTRRRRR

set_option maxRecDepth 100000 in
private def a3bTRRR : E19B.Tree :=
  a3bN a3bTRRRL (a3bU 0x7408265086543769385176144386874323121250ab67812305411380956cf0246a0822700aad9e048d50044e00dcb439aa010850a04b96873542010a140572d0e6a8420142806a5e1914c84041c2254bc3229890083842a978645310210708352f0c8a6042169812a5e1914c8042d30154bc322990805a601b987654231011aa09730eca8426023540ae61d950840c46a80cdbc32a190807d2849b7865431200fa50536f0ca862041f4a06e99e114c8402b9225d33c229890057242ba6784531020ae48322114092089064038007e2a7) a3bTRRRR

set_option maxRecDepth 100000 in
private def a3bTRR : E19B.Tree :=
  a3bN a3bTRRL (a3bU 0x10cea8520eca862a95306e4eca90846c650ca624201370eca806421170226e1d950c08422e024dc3b2a1900845c029b87654321008b803730cea80642056822e619d50c0840ad025cc33aa1900815a02b986754321002b403530cea86420112122a619d508c402242254c33aa1098044842a9867542103089083530ec8a0642055822a61d914c0840ab0254c3b229900815602a987645321002ac03730ec8a6420111222e61d9148c40222425cc3b229098044482b9876452103088903530eca864200f8c22a61d9508c401f18254c3b2a109803e302a987654210307c603730ec8a6420034a22e61d9148c40069425cc3b22909800d282b987645210301a503530cea86420034922a619d508c400692254c33aa109800d242a986754210301a483221140a408a038007e406) a3bTRRR

set_option maxRecDepth 100000 in
private def a3bTR : E19B.Tree :=
  a3bN a3bTRL (a3bU 0xa050d26e8e8330caec8710ec288b24706c4a24620156f0ca0642807b042ade194c08500f60455bc329900a01ec04ab78653210403d805750eca0642807a842ea1d94c08500f5045d43b29900a01ea04ba87653210403d405530ce2a8640046442a619c514c8008c8454c338a1a90011904a986714325002320534d0e2a864004624269a1c514c8008c444d3438a1a900118849a68714325002310552f0ca86420091242a5e194d08401224454bc3299208024484a978653214004890534f0c42a86007d14269e189450c00fa244d3c312a09801f4449a78625431003e885350eca86420090c426a1d94d0840121844d43b2992080243049a876532140048605530ec42a86007c942a61d89450c00f92454c3b12a09801f244a987625431003e485082c02a4054038007e406) a3bTRR

set_option maxRecDepth 100000 in
private def a3bT : E19B.Tree :=
  a3bN a3bTL (a3bU 0x7008eca08ae50d2e0ca86a863070e4b0628e4224c1350ce0642a80ab0826a19cc08550156084d4339900aa02ac089a867321054055809350ce0642a80e68826a19cc085501cd084d4339900aa039a089a867321054073409530eca864200c6182a61d914c84018c2854c3b21a908031848a987643251006308934f0c2864a006d48269e1904c9400da884d3c321892801b5089a786432150036a09350ec2864a00dd2826a1d904c9401ba484d43b2189280374889a87643215006e90934f0c2864a003d18269e1904c94007a284d3c321892800f4489a78643215001e88952f0c2864a00ccc82a5e1904c9401998854bc3218928033308a9786432150066609530ec2864a00c8a82a61d904c9401914854c3b218928032288a9876432150064509203104c0248438007e406) a3bTR

set_option maxRecDepth 100000 in
private def a3bpre : List E19Cert.Row :=
  [⟨[63],[],[(193,1,205163983024656),(194,1,205163983024641),(196,1,205163983024161),(200,1,205163983012641),(208,1,205163982766881),(224,1,205163977851681),(321,1,205159956492816),(322,1,205159956492801),(324,1,205159956492321),(328,1,205159956480801),(336,1,205159956235041),(352,1,205159951319841),(385,1,205159453176336),(386,1,205159453176321),(388,1,205159453175841),(392,1,205159453164321),(400,1,205159452918561),(416,1,205159448003361),(577,1,205031107473936),(578,1,205031107473921),(580,1,205031107473441),(584,1,205031107461921),(592,1,205031107216161),(608,1,205031102300961),(641,1,205030604157456),(642,1,205030604157441),(644,1,205030604156961),(648,1,205030604145441),(656,1,205030603899681),(672,1,205030598984481),(769,1,205018524561936),(770,1,205018524561921),(772,1,205018524561441),(776,1,205018524549921),(784,1,205018524304161),(800,1,205018519388961),(1089,1,201938731020816),(1090,1,201938731020801),(1092,1,201938731020321),(1096,1,201938731008801),(1104,1,201938730763041),(1120,1,201938725847841),(1153,1,201938227704336),(1154,1,201938227704321),(1156,1,201938227703841),(1160,1,201938227692321),(1168,1,201938227446561),(1184,1,201938222531361),(1281,1,201926148108816),(1282,1,201926148108801),(1284,1,201926148108321),(1288,1,201926148096801),(1296,1,201926147851041),(1312,1,201926142935841),(1537,1,201668450071056),(1538,1,201668450071041),(1540,1,201668450070561),(1544,1,201668450059041),(1552,1,201668449813281),(1568,1,201668444898081),(2113,1,135968033354256),(2114,1,135968033354241),(2116,1,135968033353761),(2120,1,135968033342241),(2128,1,135968033096481),(2144,1,135968028181281),(2177,1,135967530037776),(2178,1,135967530037761),(2180,1,135967530037281),(2184,1,135967530025761),(2192,1,135967529780001),(2208,1,135967524864801),(2305,1,135955450442256),(2306,1,135955450442241),(2308,1,135955450441761),(2312,1,135955450430241),(2320,1,135955450184481),(2336,1,135955445269281),(2561,1,135697752404496),(2562,1,135697752404481),(2564,1,135697752404001),(2568,1,135697752392481),(2576,1,135697752146721),(2592,1,135697747231521),(3073,1,130543791649296),(3074,1,130543791649281),(3076,1,130543791648801),(3080,1,130543791637281),(3088,1,130543791391521),(3104,1,130543786476321)]⟩,
   ⟨[63,193],[],[(769,2,130471312957701),(1281,2,134594481561861),(1537,2,134787755090181),(2305,2,184072504811781),(2561,2,184265778340101),(3073,2,186327362642181)]⟩,
   ⟨[63,1568,2336],[],[(193,3,205163982954756),(194,3,205163982954816),(196,3,205163982955536),(200,3,205163982963216),(208,3,205163983024656),(321,4,167655832232196),(322,4,167655832232256),(324,4,167655832232976),(328,4,167655832240656),(336,4,167655832302096),(385,4,167656838865156),(386,4,167656838865216),(388,4,167656838865936),(392,4,167656838873616),(400,4,167656838935056),(577,4,151420855853316),(578,4,151420855853376),(580,4,151420855854096),(584,4,151420855861776),(592,4,151420855923216),(641,4,151421862486276),(642,4,151421862486336),(644,4,151421862487056),(648,4,151421862494736),(656,4,151421862556176),(769,5,167862191988996),(770,5,167862191989056),(772,5,167862191989776),(776,5,167862191997456),(784,5,167862192058896),(1089,4,153482440155396),(1090,4,153482440155456),(1092,4,153482440156176),(1096,4,153482440163856),(1104,4,153482440225296),(1153,4,153483446788356),(1154,4,153483446788416),(1156,4,153483446789136),(1160,4,153483446796816),(1168,4,153483446858256),(1281,5,169923776291076),(1282,5,169923776291136),(1284,5,169923776291856),(1288,5,169923776299536),(1296,5,169923776360976),(2113,4,202831614386436),(2114,4,202831614386496),(2116,4,202831614387216),(2120,4,202831614394896),(2128,4,202831614456336),(2177,4,202832621019396),(2178,4,202832621019456),(2180,4,202832621020176),(2184,4,202832621027856),(2192,4,202832621089296),(2561,5,203037974143236),(2562,5,203037974143296),(2564,5,203037974144016),(2568,5,203037974151696),(2576,5,203037974213136),(3073,5,205099558445316),(3074,5,205099558445376),(3076,5,205099558446096),(3080,5,205099558453776),(3088,5,205099558515216)]⟩,
   ⟨[63,208,1568,2336],[],[(784,6,167862192058896),(1296,6,169923776360976),(2576,6,203037974213136),(3088,6,205099558515216)]⟩,
   ⟨[63,416,2592,3088],[],[(208,7,203987983086096),(336,7,204004089213456),(592,6,185505698624016),(656,8,202961469125136),(784,8,202973548720656)]⟩,
   ⟨[63,1312,2592,3088],[],[(208,6,205163983024656),(336,8,186347495436816),(400,8,186347998753296),(592,8,170112519057936),(656,8,170113022374416),(784,9,185514506662416)]⟩,
   ⟨[63,208,1312,2592,3088],[],[(832,2,186400344392481),(896,2,186399086101281),(1600,3,202763917406736),(1664,3,202763162432016),(2368,3,153479167685136),(2432,3,153478412710416)]⟩,
   ⟨[63,1104,1184,2320,2592],[],[(448,0,171139531887666),(704,0,170881583174706),(832,0,203992256828466),(896,0,203926826669106),(1792,1,202755110351376),(2240,1,153495274795536)]⟩,
   ⟨[63,1168,1568,2336,2576],[],[(448,4,205163983024656),(704,5,170881833849906),(832,5,203859130602546),(896,6,205090750476816),(1344,7,165647091782706),(2240,7,116185173677106),(3136,8,149235455767056)]⟩,
   ⟨[63,784,1312,2592,3088],[],[(448,9,171147842040336),(704,9,204004341854736),(1216,9,185385658626576),(1600,10,202836647621136),(1664,10,202835892646416),(2240,9,152529158812176),(2368,10,153551897899536),(2432,10,153551142924816)]⟩]

set_option maxRecDepth 100000 in
private def a3bstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a3bT : a3bT.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
  have ha3bTLLLLL : a3bTLLLLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLLLLR : a3bTLLLLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLLLL : a3bTLLLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLLLL
    exact E19B.Tree.all_node_of ha3bTLLLLL (by decide +kernel) ha3bTLLLLR
  have ha3bTLLLRL : a3bTLLLRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLLLRR : a3bTLLLRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLLLR : a3bTLLLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLLLR
    exact E19B.Tree.all_node_of ha3bTLLLRL (by decide +kernel) ha3bTLLLRR
  have ha3bTLLL : a3bTLLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLLL
    exact E19B.Tree.all_node_of ha3bTLLLL (by decide +kernel) ha3bTLLLR
  have ha3bTLLRLL : a3bTLLRLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLLRLR : a3bTLLRLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLLRL : a3bTLLRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLLRL
    exact E19B.Tree.all_node_of ha3bTLLRLL (by decide +kernel) ha3bTLLRLR
  have ha3bTLLRRL : a3bTLLRRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLLRRR : a3bTLLRRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLLRR : a3bTLLRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLLRR
    exact E19B.Tree.all_node_of ha3bTLLRRL (by decide +kernel) ha3bTLLRRR
  have ha3bTLLR : a3bTLLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLLR
    exact E19B.Tree.all_node_of ha3bTLLRL (by decide +kernel) ha3bTLLRR
  have ha3bTLL : a3bTLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLL
    exact E19B.Tree.all_node_of ha3bTLLL (by decide +kernel) ha3bTLLR
  have ha3bTLRLLL : a3bTLRLLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLRLLR : a3bTLRLLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLRLL : a3bTLRLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLRLL
    exact E19B.Tree.all_node_of ha3bTLRLLL (by decide +kernel) ha3bTLRLLR
  have ha3bTLRLRL : a3bTLRLRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLRLRR : a3bTLRLRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLRLR : a3bTLRLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLRLR
    exact E19B.Tree.all_node_of ha3bTLRLRL (by decide +kernel) ha3bTLRLRR
  have ha3bTLRL : a3bTLRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLRL
    exact E19B.Tree.all_node_of ha3bTLRLL (by decide +kernel) ha3bTLRLR
  have ha3bTLRRLL : a3bTLRRLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLRRLR : a3bTLRRLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLRRL : a3bTLRRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLRRL
    exact E19B.Tree.all_node_of ha3bTLRRLL (by decide +kernel) ha3bTLRRLR
  have ha3bTLRRRL : a3bTLRRRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLRRRR : a3bTLRRRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTLRRR : a3bTLRRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLRRR
    exact E19B.Tree.all_node_of ha3bTLRRRL (by decide +kernel) ha3bTLRRRR
  have ha3bTLRR : a3bTLRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLRR
    exact E19B.Tree.all_node_of ha3bTLRRL (by decide +kernel) ha3bTLRRR
  have ha3bTLR : a3bTLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTLR
    exact E19B.Tree.all_node_of ha3bTLRL (by decide +kernel) ha3bTLRR
  have ha3bTL : a3bTL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTL
    exact E19B.Tree.all_node_of ha3bTLL (by decide +kernel) ha3bTLR
  have ha3bTRLLLL : a3bTRLLLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRLLLR : a3bTRLLLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRLLL : a3bTRLLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRLLL
    exact E19B.Tree.all_node_of ha3bTRLLLL (by decide +kernel) ha3bTRLLLR
  have ha3bTRLLRL : a3bTRLLRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRLLRR : a3bTRLLRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRLLR : a3bTRLLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRLLR
    exact E19B.Tree.all_node_of ha3bTRLLRL (by decide +kernel) ha3bTRLLRR
  have ha3bTRLL : a3bTRLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRLL
    exact E19B.Tree.all_node_of ha3bTRLLL (by decide +kernel) ha3bTRLLR
  have ha3bTRLRLL : a3bTRLRLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRLRLR : a3bTRLRLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRLRL : a3bTRLRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRLRL
    exact E19B.Tree.all_node_of ha3bTRLRLL (by decide +kernel) ha3bTRLRLR
  have ha3bTRLRRL : a3bTRLRRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRLRRR : a3bTRLRRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRLRR : a3bTRLRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRLRR
    exact E19B.Tree.all_node_of ha3bTRLRRL (by decide +kernel) ha3bTRLRRR
  have ha3bTRLR : a3bTRLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRLR
    exact E19B.Tree.all_node_of ha3bTRLRL (by decide +kernel) ha3bTRLRR
  have ha3bTRL : a3bTRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRL
    exact E19B.Tree.all_node_of ha3bTRLL (by decide +kernel) ha3bTRLR
  have ha3bTRRLLL : a3bTRRLLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRRLLR : a3bTRRLLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRRLL : a3bTRRLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRRLL
    exact E19B.Tree.all_node_of ha3bTRRLLL (by decide +kernel) ha3bTRRLLR
  have ha3bTRRLRL : a3bTRRLRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRRLRR : a3bTRRLRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRRLR : a3bTRRLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRRLR
    exact E19B.Tree.all_node_of ha3bTRRLRL (by decide +kernel) ha3bTRRLRR
  have ha3bTRRL : a3bTRRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRRL
    exact E19B.Tree.all_node_of ha3bTRRLL (by decide +kernel) ha3bTRRLR
  have ha3bTRRRLL : a3bTRRRLL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRRRLR : a3bTRRRLR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRRRL : a3bTRRRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRRRL
    exact E19B.Tree.all_node_of ha3bTRRRLL (by decide +kernel) ha3bTRRRLR
  have ha3bTRRRRL : a3bTRRRRL.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRRRRR : a3bTRRRRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by decide +kernel
  have ha3bTRRRR : a3bTRRRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRRRR
    exact E19B.Tree.all_node_of ha3bTRRRRL (by decide +kernel) ha3bTRRRRR
  have ha3bTRRR : a3bTRRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRRR
    exact E19B.Tree.all_node_of ha3bTRRRL (by decide +kernel) ha3bTRRRR
  have ha3bTRR : a3bTRR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTRR
    exact E19B.Tree.all_node_of ha3bTRRL (by decide +kernel) ha3bTRRR
  have ha3bTR : a3bTR.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bTR
    exact E19B.Tree.all_node_of ha3bTRL (by decide +kernel) ha3bTRR
  have ha3bT : a3bT.all (E19C.rowD 12 6 3 2 1 2 2 a3bT) = true := by
    unfold a3bT
    exact E19B.Tree.all_node_of ha3bTL (by decide +kernel) ha3bTR
  exact ha3bT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a3bpre : a3bpre.all (E19C.phQ 12 6 3 5 [20,21,20,21,2] a3bpre a3bT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a3bstart : E19C.startPh 12 6 a3bpre a3bstart = true := by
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

private theorem free_ne {n : ℕ} {b g l : Finset (Fin n)} {y : Fin n}
    (dg : Disjoint g b) (h : l ∩ b = {y}) : g ≠ l := by
  rintro rfl
  have : y ∈ g ∩ b := by rw [h]; exact Finset.mem_singleton_self y
  exact Finset.disjoint_left.mp dg (Finset.mem_inter.mp this).1 (Finset.mem_inter.mp this).2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro L b hb hcard hle hsize hlin _hcov hs hB hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 1 2 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T hT => le_trans (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
        ⟨(hT x hx).1, let ⟨S, h2, hS⟩ := (hT x hx).2
          le_trans h2 (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))⟩)
        (le_of_eq ht))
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
  obtain ⟨g1, hg1⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hLg1, dg1, cg1⟩ := Finset.mem_filter.mp hg1
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx2
  have bl4 : b ≠ l4 := fun h => by subst h; omega
  have il4 := inter_single hlin hLl4 hb (Ne.symm bl4) xl4 bx2
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have e_l1_l3 := ne_of_point il1 il3 n12
  have e_l1_l4 := ne_of_point il1 il4 n12
  have e_l2_l3 := ne_of_point il2 il3 n12
  have e_l2_l4 := ne_of_point il2 il4 n12
  have e_g1_l1 := free_ne dg1 il1
  have e_g1_l2 := free_ne dg1 il2
  have e_g1_l3 := free_ne dg1 il3
  have e_g1_l4 := free_ne dg1 il4
  have wsnd : [b, l1, l2, l3, l4, g1].Nodup := by
    simp [List.nodup_cons, e_l1_l3, e_l1_l4, e_l2_l3, e_l2_l4, e_g1_l1, e_g1_l2, e_g1_l3, e_g1_l4, ne_l1_l2, ne_l3_l4, bl1, bl2, bl3, bl4, bg1, Ne.symm e_l1_l3, Ne.symm e_l1_l4, Ne.symm e_l2_l3, Ne.symm e_l2_l4, Ne.symm e_g1_l1, Ne.symm e_g1_l2, Ne.symm e_g1_l3, Ne.symm e_g1_l4, Ne.symm ne_l1_l2, Ne.symm ne_l3_l4, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm bl4, Ne.symm bg1]
  refine E19C.solvePh (by norm_num) (by norm_num) chk_a3bpre chk_a3bstart chk_a3bT L hsize hlin
    b hb hcard (by norm_num) rest hD [l1, l2, l3, l4, g1] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show E19C.wantS 6 (20 + 0) [b].toFinset l1
      refine E19C.wantS_star (Ws := [b]) (List.Nodup.sublist (List.take_sublist 1 [b, l1, l2, l3, l4, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl1 cl1 ?_
      simp [hcard]
    | 1, _ =>
      show E19C.wantS 6 (20 + 1) [b, l1].toFinset l2
      refine E19C.wantS_star (Ws := [b, l1]) (List.Nodup.sublist (List.take_sublist 2 [b, l1, l2, l3, l4, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl2 cl2 ?_
      simp [hcard, cl1, xl1]
    | 2, _ =>
      show E19C.wantS 6 (20 + 0) [b, l1, l2].toFinset l3
      refine E19C.wantS_star (Ws := [b, l1, l2]) (List.Nodup.sublist (List.take_sublist 3 [b, l1, l2, l3, l4, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl3 cl3 ?_
      simp [hcard, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2]
    | 3, _ =>
      show E19C.wantS 6 (20 + 1) [b, l1, l2, l3].toFinset l4
      refine E19C.wantS_star (Ws := [b, l1, l2, l3]) (List.Nodup.sublist (List.take_sublist 4 [b, l1, l2, l3, l4, g1]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl4 cl4 ?_
      simp [hcard, cl1, not_on il1 (Ne.symm n12) bx2, cl2, not_on il2 (Ne.symm n12) bx2, cl3, xl3]
    | 4, _ =>
      show E19C.wantS 6 2 [b, l1, l2, l3, l4].toFinset g1
      exact E19C.wantS_free (List.mem_cons_self ..) hcard cg1 dg1
