import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1

/-!
Step H1 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, s = 2, exactly one 3-point line missing `b`, t ≤ 1, has a proper colouring of its intersecting lines with 12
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
Here: bounds s ≤ 2, f ≤ 1, t ≤ 1; witness lines: the 4-point line, two 3-point lines through one point of `b`, one missing `b`. Each catalog row is checked by the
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

private abbrev c4aN := E19B.Tree.node

private abbrev c4aZ := E19B.Tree.leaf

private abbrev c4aU := E19B.unpack 12 10

set_option maxRecDepth 100000 in
private def c4aTLLLLL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x8cce508c70ae4e2c28aee62a2a6468401c03211109084a408a054038007e009) c4aZ)
 (c4aU 0xe2ca8caea8ce6cea2284d0a4e64682640156cf042a60931d4455b3c109a824c7509350eca68421345044d43b2992084d140952f0ca8642133c4454bc32a11884cf109530eca8462132a8454c3b2a19084caa09530ec8a4260f014454c3b2289183c05098412030a0c8292060438007e148) (c4aN c4aZ
 (c4aU 0x2ce6eaca8e28c8aeea6c8a424664018212030c0c82a0494061050838007e00a) c4aZ))
 (c4aU 0x1b2a02b13832a3a192a8b9c399289218b04d43b228990224911350ec8a6240892424d3c32a19083588a1530eca86240d5a2454c3b2a099035688952f0ca82640a618454bc32a1890298609a41521082c0248438007e0e7) (c4aN (c4aN c4aZ
 (c4aU 0x322b1ab9328a321a93b21109a09a8054c3b2a1098678911a21541082c028846084a038007e029) c4aZ)
 (c4aU 0x302a3829b233ab9b49938c341a11188a12854c3b2a1098595105350eca8642159440d4c3b2a10984e9085350ec6a84216da4154c3b2299085cc505821441210c82a4060838007e0a8) c4aZ))
 (c4aU 0xe82b0cae8cb06e830c86ce2708a6c642440136ed060a24893d844dbb4180a9224f60934f0c6a8240765044d3c31a8a101d9409530eca684209348454c3b29920824d209530eca8642092c80d4bc329a10824911152f0ca648209244254bc32a1908247103530eca8264076a4454c3b2a18901da90952f0c8a26406518454bc32298901946098210c0c82a0452038007e1c7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x30093ac239aa30a33b2a11b39a0a9118054c3b2298906511032410a0c82a1090460852038007e029) c4aZ)
 (c4aU 0xe6806eca84caa82eea8c4c6442a26801530eca846214ab0454c3b2a190852ac09530eca842613824454c3b2a09184e0909a215410828846024a038007e088) (c4aN c4aZ
 (c4aU 0xac6ac4c82cac84ac464288626a01a21541082c089028846104a038007e00a) c4aZ))
 (c4aU 0xea4cf0a6c4b0c2e6ca852870c6e42a8622401730eca64820e92425cc3b2990a03a4905730eca64208e9240cd43b2921883a2509350eca48260e89414d43b292081ba2503c81211140a2064038007e0c7) (c4aN (c4aN c4aZ
 (c4aU 0xcea60a4cca88c308ce6f0488422664a1811241120c8290861050438007e009) c4aZ)
 (c4aU 0x4caeac90b06e8630ce86ce8a6c6822440134f0c8a624175d044d3c32289905d7409530ec86a4214842454c3b219288521089530eca826415724454c3b2a189055c90952f0ca826415f18454bc32a189057c609821203140c82a0452038007e108) c4aZ)))
 (c4aU 0xe0a48c7308a70c8ca4e6e30d04aef0c8622460152f0ca642804a61054bc31a90a012982152f0c64a2804a60455bb421900a89564156ed068402a2558855bb419200a89561134f0ca64280495104d3c31a90a012542134f0c64a280495044d43b2109a8169241350ec4826a05a4884d43b10a1a816921134f0c8642a054c80cd3c32190a81610c134f0c6842a0584284d3c31920a8161091350ec6a8420422504d43b29a108108921350eca864204224454c3b1aa1080b8641530eca684202e18854c3b2a19080b8611104c82a0850838007e2c6) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3932a2b832a1ba318bb3b210a189912854bc32990a0657805350ec8a4261905014d43b2a09906505052211030c0c82a1094060838007e069) c4aZ)
 (c4aU 0x3029ba423ac12b23b2920bb339a8909990054c3b2298903c3811350ec86a241465044d3c31aa10851711134f0c8a264145440cd43b2a109847ea112410a0c8292060450838007e0a8) (c4aN c4aZ
 (c4aU 0x24ac8ecaa2ee6c304e6c68ca246481841421203090c82a0860451038007e00a) c4aZ))
 (c4aU 0xcae470ca8a51286e6e2d08cae86c4822460152f0ca84620e460254bc32a109839180534f0ca84620d95024d3c32a1098365405530eca64820d9c2254c3b2990a0367085530eca86420b018254c3b2a18902c060552f0ca86420b514254bc32a18902d4505241120c82a1094038007e147) (c4aN (c4aN c4aZ
 (c4aU 0x3183b2902c213b0c2b9b31aba1a8909204d3c31218a8674a0934f0c6482a196a424d3c311a0a8648609805441203121090c8250438007e069) c4aZ)
 (c4aU 0xca6ca48f00ca88ce50f02686ce628424a1530ec684a214160454c3b1a290850580934f0c8a2461242844d3c3229098490a09350eca824611ca444d43b2a109847290934f0c8624a1789844d3c32190a85e26094212051030c0c8250438007e108) c4aZ))
 (c4aU 0x303a0ac032a2a39c4338930abac1b111899204d43b21a9082dd411350ec864a20b750254c3b29a1082e9111530eca64820ba44254c3b2a19082e7103530eca6842071c2454c3b2992081c7089530eca84620b928454c3b2a19082e4a09530eca84620b398454c3b2a19082ce609841220c8290452038007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x39aab02b12313b8a33b1190a2189a854bc32291886804c1941621082c04a1088850238007e029) c4aZ)
 (c4aU 0x3b11c2b29ba32ab23a0ab2b9a1208919004d43b1a2890567411530eca684216244454c3b2a1908587103530ec86a4211442454c3b22899056e611821240c82a0890452038007e0a8) c4aZ)
 (c4aU 0x30b9ac2a33c21ab09abab22b3a2109190054c3b1a290846b811350ec8a6420eed0454bc32a190846911152f0ca8264119c40d4c3b2a11884646112410a0c82a0894050438007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x31b2b829a341b092bb33a992128891a054bc32990a0649085530eca68421ad98154bc329a1086aa505811441203120c82a0894038007e069) c4aZ)
 (c4aU 0xb08eaca70c8ec2a2c8ecea30286464401c03241109084a2094061038007e009) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLLLLR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xc8ac850eca88e2c68aeec46642a26401809241121090c8261050438007e009) c4aZ)
 (c4aU 0xb2bb2a3bab21c28a13b2a1b9311a0990054c3b1a92084fb409530eca846213cc4254c3b2299084eb103530ec6a84212228254c3b29a1083c26098212110c0c8294050438007e0a8) (c4aN c4aZ
 (c4aU 0xaec2cae6aae282ceca8686424684018212030c0c82a1090860452038007e00a) c4aZ))
 (c4aU 0x229bb432ba1c32a12a3c1b8b3a311908990054c3b2a19082f1411530eca84620bc50254c3b1aa10837b111530ec6a4820dec4254c3b229908377103530ec68a4206b42454c3b1a12881ad089530eca84620ca28454c3b2a1908328a09530eca84620aea4454c3b2a19082ba909841220c8264050438007e167) (c4aN (c4aN c4aZ
 (c4aU 0x2b2b399a2b3ab23bb0a22b9a099091004d3c31a2908677409530eca8624197a4254bc32a18906346098112211030c0c82a0451038007e069) c4aZ)
 (c4aU 0x2c9270ae8aeacace82e4ae4c6a42466801350ec2864a16ce084d43b0a192856f221350ec4286a152c80cd3c30a11a858112134f0c4268a155c40cd3c30a11a83df0a1404c82a4090461050838007e0c8) c4aZ))
 (c4aU 0x2eca40a90e8ca7330ed4aeca3290a684246156ed02a6408a458855bb409a90229161156ed0264a08a458254c3b2a190828f421530eca68420a3d0454c3b29920828f409530eca86420a348854c3b29a10828d211530eca64820a348254bc3289920246a2152f0ca6248091a8454bc32990a0246a0952f0ca264808aa4854bc329892022a91152f0ca642808aa4254bc32990a01aa62152f0ca462806a98454bc32909a01aa6098051030c0c8250438007e247) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x23282b132a133b8a3133a091a198a84d3c32a10986788a1a41521082c0290861048438007e029) c4aZ)
 (c4aU 0xc8e08ce62ca8e6ac482ca2e8426a6401530eca826413db0454c3b2a09904a0a1194162108288450448838007e048) (c4aN c4aZ
 (c4aU 0x4cea0ca8cae62cee4ca6862a264481821411241102c82a0894060438007e00a) c4aZ))
 (c4aU 0xe0a2c0ce86ac6ac62e2e470e4c8486248a1530ec68a42108d0454c3b1a128842340952f0c86a4210744454bc321928841d109530eca8462103a8454c3b2a190840ea09530eca84620fda4454c3b2a19083f69098212030c0c8260454038007e108) (c4aN (c4aN c4aZ
 (c4aU 0x2b43b42a322b8aa9a3ba1319a08919004d43b29a0906bb411530eca6842180c2454c3b2a118869c911821203140c82a0864050438007e069) c4aZ)
 (c4aU 0xe0a908ca508eca66eacec2aa48c2462640152f0c46a2812ee014d43b1928a04bb405530ec8a6421172814d3c32a190845c505221141090c8290860838007e088) c4aZ)))
 (c4aU 0x10e0ca280c8ae668cc26b02650eaec44624a81350ec8a462068d024d43b2290981a3405530ec6a28406848254c3b1a89201a1205530ec8a264067c80d4bc31a8a1019d10952f0c6a24806744154bc322899019b10352f0ca842606628254bc32a1188198a05530eca842606424254c3b2a11881909058410a0c8261052038007e187) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x2b322b832991ba40b3a3a131209899284d3c32a1188665103821441209090c8294050438007e029) c4aZ)
 (c4aU 0x1ba022b02933b22930abb3a110a98a1854c3b2a19084bea1152f0c8a62414a93054c3b2a190852e491941621082c0488850238007e068) (c4aN c4aZ
 (c4aU 0x6cc8ce68a6e8a2caa6cea2842464018112211030c0c82a0890451038007e00a) c4aZ))
 (c4aU 0x103b2b9c32a4b2a399a12c328ba4130a1890054c3b192a08269821530ec6a48209a60454c3b1aa108269809530eca86420d350854c3b29a10834d411530eca64820d35024d3c32190a8398a2134f0c8462a0e62844d3c32109a8398a0952f0c8642a09024854bc32118a824091152f0c8426a0902424d43b2190a8372621350ec8462a0dc9844d43b2109a8372609241103084c8250438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x233ab2b2b9a3a894229b12b9188a190054bc32a18906a7411530ec68a4219642454bc32a09186a0611821203140c82a0490850438007e069) c4aZ)
 (c4aU 0xe0a8c0cae68c6aec4268f0e84c6462284a1350eca8624173d044d43b2a09905cf409530eca68420f642454c3b2992083d9089530eca8462167a8454c3b2a190859ea09530eca8462151a4454c3b2a1908546909821203140c8264050438007e108) c4aZ))
 (c4aU 0xa20c6f0928ce0a8cc4b0e2aed06e4a426468152f0c8264a0bb61054bc30a19282ed821350ec8624a0aec904d43b1a09282bb221350ec8642a0a9c80cd3c321892832d14134f0c6824a0cb4484d3c32190a832b103350ec8624a0654304d43b1a09281950a152f0c48a620c799054bc321298831e621404c82a0491050838007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x2a3031ab92a0ab2931ab1109a09a0054c3b2a118867ec11a215410829028846084a038007e029) c4aZ)
 (c4aU 0x2809c123cb23b22abb228ba3b293091990054bc31289a059982134f0c2a64816950854bc31218a859122134f0c2846a158c80cd3c30a11a84650a1104c82a4091060450838007e0a8) c4aZ)
 (c4aU 0x10a640ca880e6ca2ec50e2682c6e28c644a1530cea2864101c215cc3b2a09903be905570eca26480f894155c33a899203b4485c03221140a4089060838007e088) (c4aN (c4aN c4aZ
 (c4aU 0xc80c480ca90e2a8a6ee684aa642264c1809411221140c82a4050438007e009) c4aZ)
 (c4aU 0xa30ec8ca6caec26ea6cca68642488401530ec8a642187480d4bc322918861f1038410a0c82a1090864050438007e049) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLLLL : E19B.Tree :=
  c4aN c4aTLLLLL (c4aU 0x10e4b0eca86a46930ec26eca8c2e24ca92286401530eca864203bc2454c3b2a11880ef089530eca842603bc215cbc329a1080e491172f0ca64820392425cbc32990a00e4905730cea68420372245cc33a992080dc889730cea64280372214d43b29a1080ac611350eca648202b1824d43b2990a00ac60534f0ca684201d9444d3c329920807650934f0ca642801d9414d433a9a108070491350cea648201c1224d433a990a0070485c03221140a4038007e246) c4aTLLLLR

set_option maxRecDepth 100000 in
private def c4aTLLLRL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x93a832a322ba0b9a34131b9b209192854c3b1aa10863f41152f0c86a4218f44454c3b2a118862a9118212030c0c82a0860454038007e069) c4aZ)
 (c4aU 0xca8ec4a08ea6c2ec8c2710ec24264864a1530cea26840f1c215cc3b2a1890426905350eca84260ed1414d433aa10983b2485c03211120a088c064038007e088) (c4aN c4aZ
 (c4aU 0xc48caeac86acee284c6a62a82446018112411030a0c8292060850438007e00a) c4aZ))
 (c4aU 0x3982a3403a982b21b9b2343891bb12108a12855b3c092182a2351156cf024680a88d424d43b21a90830d411350ec864a20c350254bc321a90836b11152f0c864a20dac4254bc32a1908369103530ec86a4207542454c3b2192881d5089530eca84620d0a8454c3b2a1908342a09530eca82640b414454c3b2a18902d0509841220c8292060438007e1a7) (c4aN (c4aN c4aZ
 (c4aU 0x3a2ab238329a3940b2b39ba9118b099204d3c321298868f409530eca86421a428254bc31aa090630609841203121090c8290451038007e069) c4aZ)
 (c4aU 0xca810ca60a8ce506c26ce6e48c462824a1530ec6a84214143054c3b29a1085050a134f0c4268a1772904d3c3091a285dca2152f0c4286a16aa5054bc30921a85aa92134f0c4268a1739904d3c3091a285ce621809411205102c8250438007e108) c4aZ))
 (c4aU 0x43b22b829b2023a99932c4298b133a909892054c3b1aa108279441530eca684209e50854c3b1aa108271141530eca684209c44854c3b2a1908269103530ec248a6099a9054c3b10a298266a21530ec248a609125054c3b10a298244921530ec2486a06819054c3b10a1a81a0621809211084c8250438007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xb32b9832a20b38c22ba2b3a1a9091184d3c3192a08675109350eca864218224254c3b2a189063a6098114212030c0c82a0451038007e069) c4aZ)
 (c4aU 0xc2610c4aae8c24e9128e268ae686a424c1530ec68a4214f48454c3b1a128853d20934f0ca6248126a844d3c32990a049aa0934f0c6842a139a444d3c31a09284e690952f0ca824610c98454bc32a10984326098054211030c0c8250438007e108) (c4aN c4aZ
 (c4aU 0xe0ca8d0e6ace50ae2e64c4826a264818114212091030c0c82a4060438007e00a) c4aZ))
 (c4aU 0xa8cee6caa6f08c2e70ca2902e8c2468440152cf0a26840f84215cbc32a18903ee905570eca28640f89815cbc32899203a8485c03221140a4088851038007e088) (c4aN (c4aN c4aZ
 (c4aU 0x60a30e4ceab0826aa2c684ecc82844601221140c82a1090860451038007e009) c4aZ)
 (c4aU 0xea8cca6b284f0e2cac86eca64864228401530eca6824173d0454c3b298a105cf409530eca6842178c2454c3b2992085e308952f0c8a26416998454bc32298905a6609530eca826415694454c3b2a189055a509821203140c82a4090438007e108) c4aZ)))
 (c4aU 0x80a330ec60ca6f0a4e8682d24d0a8c86a4246e174d0e08642a5de485d34381a10a97791174d0e06482a5de4254c3b0a9920067821530ec26a48019e0454c3b0992a0067809570ce08642a5dd8855c3381a10a977611570ce06482a5dd824d3c30a992006742134f0c26a48019d044d3c30992a0067409530ec2a64805848854c3b09a920161211530ec264a805848254c3b0a192814b20334f0c2a6480584484d3c309a92016111134f0c264a80584424d3c30a192814b10352f0ca864201ba4854bc329a10806e91152f0ca648201ba424d43b2a190806e621350eca684201b9844d43b29920806e609084c82a4054038007e346) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xe4ac8ac0ca68ec8c26ee4c82862644a12411110a0c82a0894060438007e009) c4aZ)
 (c4aU 0x8caca2e0ac484cece82f0482426866a1350eca8426128a284d43b22990849e88552f0c8a24612893054bc32a118849e485941621082c02a1050838007e088) (c4aN c4aZ
 (c4aU 0xe0ca8c8aae62ac8caca8662424684012031210c0c82a0891061050438007e00a) c4aZ))
 (c4aU 0xa030e4cc870eeca862ca6e6a90c4e8862440174cf00a6428836485d33c01a90a20d91174cf0064a288364254c3b229908203821530ec86a42080e0454c3b219288203809350ec8a6420985084d43b21a908261411350ec864a209850254c3b2a1098399121530eca48260e644454c3b290a18399109350eca286406ca484d43b2a09901b2911350eca862406ca4254c3b292188286621530eca84620a198454c3b2a19082866092030c0c82a4050438007e247) (c4aN (c4aN c4aZ
 (c4aU 0x2b3a23ab31a92b2b8b2339190989a1004d43b1aa0906ab411530ec86a4218842454c3b2a19086a4911821241102c82a0862050438007e069) c4aZ)
 (c4aU 0xe8a6c40c8a8c2eac4e8ea4c246a8261350ec8a24073bc214d43b2289184ef083350eca86421799414d43b2a1900de6503921640c08a108c049038007e088) c4aZ))
 (c4aU 0x2033ab829a3042a1a1343b0c1a131b918892854c3b1aa108311141530eca68420c444854c3b2a190830f103530ec8a64208cc3054c3b2a19082330a1530ec248a60c329054c3b10a29830ca21350ec24a860b72504d43b10aa182dc921530ec248a60be99054c3b10a2982fa621809411204c8250438007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x32a3ab3429a3922b3a8a91b909a0990054c3b129a08689409530ec86a4219824254c3b1a290860a6098412111030a0c82a2050438007e069) c4aZ)
 (c4aU 0x301ba2c0322a2bc313b8b2ac13b108999204d43b21a9085a3411530ec68a4216844454bc322989059f103530ec68a420eec2454c3b2a0990598a11841220c8290460852038007e0a8) c4aZ)
 (c4aU 0xac8630f2ac88ec2ae8ca2eec6842644601530eca64280fc6104d43b2909a03af441530eca624811fc9054c3b0a11a847d20352f0ca462811345054bc31920a8439103084c82a2091060850438007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0x329b82b1ba33893b1c3a91b21188a92054c3b2990a061b085530eca68421ae98154bc329a10869e505811421203140c82a4090838007e069) c4aZ)
 (c4aU 0x3b2293b2aa322b39a8b3a299890a190054c3b2299086171038112210c0c8290860850438007e029) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLLLRR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xacad04e6ca828ce86eaca488426264018092111210c0c8260850438007e009) c4aZ)
 (c4aU 0xcaa86cf0c86b04e690a2cee46a42682401530ec8a64214151054c3b2a1908505421530ec24a8612329054c3b10aa1848ca21530ec24a8611d25054c3b10aa1847492152f0c2486a0f619054bc310a1a83d8621809205103090c8250438007e108) (c4aN c4aZ
 (c4aU 0xce26aceca2c6a2e9068ca86a4248401841421203090c82a0861050438007e00a) c4aZ))
 (c4aU 0x9c3b2aa1c4b4aa09bc2b13c232c1120918054c3b20a9902f3411530ec826a40bcd0254c3b2099282f340552f0c82a640ddc4454bc3209a9037710952f0c8264a0ddc4154c3b21a9081a7091530ec864a2069c2254c3b2190a81a7085530eca42860caa8454c3b29209832aa09530eca48620caa8154c3b290a182a2911530eca48260a8a4254c3b2921882a2905841202c8262054038007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0xea8ac8eace68c4ac62c8a426628401941621082c0488850249038007e009) c4aZ)
 (c4aU 0x2ba342b9b4122a2b1b89342a1b989092004db438992825e950936d0e2640a979d414d43b2921883dd40952f0c6a48217944254bc32299085e3103530ec86a2412018254c3b21a89046a5098112210c0c82a0492038007e0e8) c4aZ))
 (c4aU 0x6030ecaf0ca8a90e4b028c6512a86c842460174cf020a648a86445d33c081a922a190974cf02064a8a864154c3b20a990259811530ec826a409660254c3b20992825980556d0e08642aa154855b3c00a99227f51156cf0026a489fd4255b3c00992a27f505350ec82a640865044d43b209a90219409350ec8264a08650154c3b29a108241111530eca648209044254c3b2990a0241105350eca42860a1a444d43b292098286909350eca48620a1a4154c3b290a18252511530eca482609494254c3b2921882525052030c0c82a2064038007e2c7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xa6c0a2c4aec28e8c446e2428866ca152f0c8a62419f23054c3b2a1890680891a21541082c089046024a038007e049) c4aZ)
 (c4aU 0xe0ac2ae8c06af0c2e502aceac464862648134f0ca84621594424d3c32a1098565105530eca8462111c2254c3b2a1098447085350ec8a4261542824d43b229188550a05530ec8a42615098254c3b229188542605821441202c8294051038007e108) (c4aN c4aZ
 (c4aU 0x4cca0ca8caf06e2a4ec6862a264481821441211102c82a0894060438007e00a) c4aZ))
 (c4aU 0xc02e6ca046e8d0a26eeac30c6b08a424681350ec4a62810c4814d43b1aa09042b20334f0c4a62810d4414d3c31aa090433103530eca684210118154bc329a1083ec5058114410a0c82a0894038007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0x29bb32b2a1bb929b0a9bb1210a0a190054bc32298906b9411530ec86a4219a42454bc322891869c611841221102c82a0890452038007e069) c4aZ)
 (c4aU 0xcb02e8eaac88e2a26ceca86642486401530ec8a26417fc80d4bc32289185fd1038410a0c82a1092060850438007e049) c4aZ)))
 (c4aU 0x2028cc3b1b1bba12c0a33b192421ab909298054bc30929a01e381152f0c246a8078e024db4382190aa0d52156d0e04862a82d4455b43811a0aa0b50934f0c24a68061d044d3c3091aa0187409350ec24a68084c844d43b091aa0213209350ec2486a084480cd3c30929a01bb11134f0c246a806ec424d3c30921a81b510334f0ca68420729444d3c32992081ca509084c82a2094064038007e1e7) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x8aecca806aec8ae2e8aa7082642644c12111410a0c82a0890464038007e009) c4aZ)
 (c4aU 0xcacea708e8ca6426b068cae4c848262401530ec8a64214e51054c3b2a1908539421530ec248a614ca9054c3b10a298532a21530ec248a6143a5054c3b10a29850e92152f0c24a6810719054bc310a9a041c621809203111084c8250438007e108) (c4aN c4aZ
 (c4aU 0xc68cca8e66a8ec2a6c8aa284246401821241103090c82a0891050438007e00a) c4aZ))
 (c4aU 0x300ba41a1c2bbb21aa18b3b29c1c3229091005d33c10a182a5191174cf042680a9464254c3b21a9081d7811530ec864a2075e024d43b29a1081d5411350eca64820755024d3c322989039b11134f0c8a2640e6c424d3c3229098393103350ec8a2640702444d43b2298901c0909530eca826407818454c3b2a18901e06092210c0c82a0452038007e1a7) (c4aN (c4aN c4aZ
 (c4aU 0x29bb142b32a2ba20bb3932a20891990054c3b2289186ad103841220c82a1090860454038007e029) c4aZ)
 (c4aU 0xc8a60c8e4c8a2ecce4aec6442626a81530ec8a46032942154c3b2291884a5083530eca8624179b0154c3b2a18815e6c03a415209088906104c038007e088) c4aZ))
 (c4aU 0xca0ea68c0c8e50a6c62f024e92630c28644a152f0ca46820c724254bc32918a031c90552ed0a64820c822254bb42990a0320885350cea468206c1824d433a918a01b060534f0ca46820771424d3c32918a01dc50534ed0a468207d9224d3b42918a01f6485c03221141090a4038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x32bb3aa1318b2b9a2932110998a28054c3b2a109866c911a21541082c088846044a038007e029) c4aZ)
 (c4aU 0xe28c08a6cecb04e2cea310c84a46a28461350eca682416f4444d43b298a105bd109530ec68a4210cc2454c3b1a1288433089530ec8a46216d28454c3b2299085b4a09530ec8a46215624454c3b229908558909841421202c8264050438007e108) c4aZ)
 (c4aU 0xac60a2cca4ee8c4ec830462e428866a1350eca864212da2854c3b2a11884be89152f0c8a62412b93054c3b2a11884b0491941621082c04a0850238007e088) (c4aN (c4aN c4aZ
 (c4aU 0xc6caa8ed0468e2cac6e64c8842a26401809241121090c82a1090438007e009) c4aZ)
 (c4aU 0x6cd0a86ac90ec2ae2c8e287028a464401c03209141084a4092061038007e009) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLLLR : E19B.Tree :=
  c4aN c4aTLLLRL (c4aU 0x2eca50490ecaa870e70ec2eca70a4728682401530eca864203551054c3b2299080d5421530ec86a4203550454c3b2192880d5409530eca864205545054c3b229908155121530ec86a4205544454c3b219288155109530eca8642028c3054c3b2299080a30a1530ec86a42028c2454c3b2192880a3089530ec2864a04da9054c3b209928136a21530ec8624a04da8454c3b2190a8136a09530ec2864a02ca5054c3b2099280b2921530ec8624a02ca4454c3b2190a80b2909530ec8642a04b99054c3b1a10a812e621530ec6482a04b98454c3b190a2812e609805202c8250438007e306) c4aTLLLRR

set_option maxRecDepth 100000 in
private def c4aTLLL : E19B.Tree :=
  c4aN c4aTLLLL (c4aU 0x2328bc429233ba1ab1b148a8ba1cb29a19090055c33a190828a9641570ce68420a2a58855c339920828a9611530ec864a2029d1054c3b1a12880a7421530ec648a2029d0454c3b2192880a5241530ec684a202948854c3b1922880a5211530ec864a2028c80d4c3b2192880a1141530ec684a202844854c3b1922880a1111530ec864a2027c40d4c3b0992a007ea41530ec624a801fa8854c3b190aa007ea11530ec264a801d25054c3b1892a0074921530ec642a801d24454bc309922806064152f0c6248a01818854bc3190a28060611805088c8250438007e2e6) c4aTLLLR

set_option maxRecDepth 100000 in
private def c4aTLLRLL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xea8ecaad08e6c2ae82c26af0286464401c032051090c0a4092061038007e009) c4aZ)
 (c4aU 0x20cae90ae0ca90e84c2ec7064ec468264a1530eca4628136c8154c3b29a0904d920334f0c4862a135c414d3c31aa0904d110352f0ca8624105a414d43b29a0903c46058214110c0c82a4050838007e0c8) (c4aN c4aZ
 (c4aU 0xe2ae8cca842ce2cec84a48a62664018112031410a0c8290864050438007e00a) c4aZ))
 (c4aU 0x22b89c349b293bb2a38c328b121ab10a11805d3b4299082283a4174ed06a4208a0e885d3b4192882283a1172ed0642a08a168254bc32a190832384152f0c8a6420c8e0854bc321a90832381134f0ca86420d25104d3c322990834942134f0c86a420d250454c3b2a19082c7241530ec8a6420b1c8854c3b21a9082c721152f0ca864208443054bc32299082110a152f0c86a4208442454c3b2109a82b0a41530ec4826a0ac28854c3b10a1a82b0a11102c8290460450838007e267) (c4aN (c4aN c4aZ
 (c4aU 0xcc04e700ca8e7024c86e8ec6a682424a18094412051110a0c8250438007e009) c4aZ)
 (c4aU 0x3a93312b832293b23a18c1b412218899284d3c3192a085db10934f0c86a24176440d4c3b219288499089350ec6a842159a4254c3b2298905ba609811421240c82a0451038007e0a8) c4aZ))
 (c4aU 0x100c82ea08caace68304ce62eb0ea4c4626481570ce20864a7bd8455c33881a129ef60934f0c6a824081d044d3c31a8a10207409530eca6842099c8454c3b299208267209530eca8642099480d4bc329a10826311152f0ca6482098c4254bc32a1908261103530eca8264095a4454c3b2a189025690952f0ca846206618454bc32a19081986098410a0c82a0452038007e1c7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x30c3b2b3a1a8baa2a0bb3a1a190919004d43b21a890633411530eca684219c44454c3b2298905fe6118412030a0c82a0892050438007e069) c4aZ)
 (c4aU 0x280b94301b23b2a0baba1ac12ba218919305d33c0289924e192174cf002a649386445d34381920ace3909530eca82640f260854c3b28a1903c9811350ec8a2641495084d43b20a990525411350eca82641454484d43b28a190515111350eca268410e2484d43b298a104389112030c0c82a4060850438007e168) (c4aN c4aZ
 (c4aU 0xc8ac24c6ac4c628e2442668aa801921641082c04a108c05104a038007e00a) c4aZ))
 (c4aU 0x100e2ac8ca50c8a308e5026c8c6e642864a134f0c6a8240f550454c3b1aa0903cf211530ec8a6420f3480d4bc31aa1083d311152f0c8a6420f4440d4c3b2a10983aaa118410a0c8290460450838007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0x131bb221bac1ab3a8b231baa8a09190054bc31aa0906b1411530ec86a42197c2454c3b2a18906ac611821241102c82a0890452038007e069) c4aZ)
 (c4aU 0xa8ecf08a8eca6a4cec82a46ce842626401350ec486a217550254c3b121a884bb089530eca684216324254bc321a908572609821241110c82a0450438007e088) c4aZ)))
 (c4aU 0x870ecb0ae692e50a8a46c328ce4ca4e842260156ed086420a3fd9055bb41a10828ff62156ed064820a3fd8454c3b2992080d3441530ec6a482034d0854c3b192a080d3411530eca648205ac9054c3b1a920816b221530ec64a8205ac8454c3b219288155203530eca648202843054c3b1a92080a10a1530ec64a8202842454bc30992a011ca4152f0c624a804728854bc3190aa011ca1152f0c264a804325054bc31892a010c92152f0c642a804324454bc309922811e64152f0c6248a04798854bc3190a2811e611805108c8250438007e2c6) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x30c2a382b190b9b38ab3b2912298992054bc329a09065b105350ec68a42188a8154c3b1a2908608605821441203090c8294050838007e069) c4aZ)
 (c4aU 0xe02ac0ca8d086a2ec68e6310ce8684244a156cf040a62928d4455b3c101a8a4a3509350eca8642126d044d43b2a118849b40952f0ca6842147c4454bc329920851f109530eca8624129a8454c3b2a09904a6a09530eca846210014454c3b2a19084005098212030c0c8290462038007e148) (c4aN c4aZ
 (c4aU 0xccaead06884ace28d04e68426a264018094212111030c0c82a4090438007e00a) c4aZ))
 (c4aU 0xb086e0c8aae4c68ca46ce286e4c426280134f0c8a2406a7c214d3c322891829f083530eca86240d530154c3b2a1881354c03530eca86420db14154c3b2a1900b6c503941620a1088849038007e0c7) (c4aN (c4aN c4aZ
 (c4aU 0x201b38322b3a893b3ab3ab119288999204d3c329a09069f411530eca6842181c2454c3b2a190869ca11821203140c8290864050438007e069) c4aZ)
 (c4aU 0x2a143b32b9a2b1aba309c3ab11988a11004db3c10298a4fd51136d0e20684b3fd424d43b1a29085cd41152f0c86a2416244454bc32a189055d103530ec86a4212a42454c3b228990580511821240c82a0890462038007e0e8) c4aZ))
 (c4aU 0xea1082ccac08a6f2a291024ceec8a46424861350ec682a40bd4824d43b1a09282f5205350ec8a2640bcc80cd3c3298a102f110934f0ca62480bc4414d3c32a09902ef103530eca648206bc2254c3b2990a01af085530eca86420bb18254c3b2a18902ec60552f0ca86420ba94254bc32a18902ea505821440c82a1094038007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xa8cac2e4c68c2c6a44ce242668a80152f0ca84261a1a3054c3b2a1890684891a21541082c089046044a038007e049) c4aZ)
 (c4aU 0x8ca4f04c6eaecae8caa2d0468a26286401530eca862415c60854c3b29a090571811350eca8642162d084d43b29a10858b41134f0c8a246116c284d3c320a91845b091530eca624815828854c3b289920560a11241102c8290460450838007e108) c4aZ)
 (c4aU 0x3828b322b8329a1b89438b22393121899284d43b22918847b409530ec8a46211e44254c3b229908475103530eca864211c28254c3b1aa1083ba6098412110a0c8290451038007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x338ac1a33b28b1ab90c1aa3111a0a92004d43b2a18906b3111530ec86a421864244d43b228918696911841421202c82a0460850438007e069) c4aZ)
 (c4aU 0xcae4caac90e6a2ce2c462a90286468401c03211109084a2094064038007e009) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLLRLR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xc40ca80f086c8ecac6eb0c482a8664421c032051090c0a1092064038007e009) c4aZ)
 (c4aU 0x21b02b082b939b28b92b309390aa19a04d43b2a19085028c1530eca862414022454c3b2a0990500889530eca846212898454c3b2a19084a2609a21541082c029044a038007e0a8) (c4aN c4aZ
 (c4aU 0x2e86e8ccaa268aed0ec6aa6c42484018114212030c0c82a0861050438007e00a) c4aZ))
 (c4aU 0xce028b00ca806e50b0e28a2d0e8c6a462684156cf02a64089754855b3c09a90225d51156cf0264a08975424d43b229908301421350ec86a420c05044d43b21928830140952f0c8a6420e144854bc321a90838511152f0c864a20e144254c3b2a19081e50a1530eca684207942454c3b2992081e5089530eca48620d228854c3b2a1188348a11530eca86420d228254c3b2921882a4521530eca84620a914454c3b2a19082a4509841202c8290460438007e247) (c4aN (c4aN c4aZ
 (c4aU 0xc04aeac90ea6f06270eaa46e6282844c136d0e42086b9fd4254bc32a1890691103841221090c82a0890461038007e049) c4aZ)
 (c4aU 0x650ec206caa8cc2902a8cc870a8a2464e1530ec8a62416d50854c3b21a8905b541152f0c8a64215d44854bc321a908575111530ec8a6420fa42854c3b21a9083e9091530eca6248155a4854c3b289920556911841202c82a0464050838007e108) c4aZ))
 (c4aU 0xec2ac070e4eca8a247310c2a6a6ce8642481530ec68a420a748454c3b1a128829d209530eca86420a6c80d4c3b1aa108297111530ec6a4820a5c4254c3b2a190828f10334f0c6842a0762844d3c31a09281d8a0934f0c6842a0852444d3c31a0928214909350ec8642a06b9844d43b2189281ae6098054210c0c8250438007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x380b1b2b1c2a40ba9b8c3a9b2290991204db3c10218ae7b51156cf02064a99e5414d43b2990a060540552f0ca6248197c4154c3b2a190861c5058212030c0c82a1090862038007e0a9) c4aZ)
 (c4aU 0xa62d0ec4eaca8e82ac82eea48c84266401530ec8a62415650854c3b21a89055941152f0c8a64215544854bc321a908555111530ec8a64210042854c3b21a908401091530eca8246155a8854c3b28a118556a11841202c8290464050838007e108) (c4aN c4aZ
 (c4aU 0xea6a0ca88ce4e2ce48c6c4262486a1821411241102c82a0490860838007e00a) c4aZ))
 (c4aU 0xac2eac90e4ca82e4ce8630ca8668426401530eca628410ad0254c3b29892042b40552f0ca628410a44254bc3298920429105530eca8426102a8254c3b2a118840aa05530eca84260f924254c3b2a11883e49058212030c0c8261052038007e108) (c4aN (c4aN c4aZ
 (c4aU 0x323aab2a41b3b2130aab92190989a10054bc32299086bb411530ec86a42199c2454bc322909869a611841221102c82a0892050438007e069) c4aZ)
 (c4aU 0x6ea0ca80ca8e2c8c62ee28c2844664a1c03141088a4088461052038007e009) c4aZ)))
 (c4aU 0x10c82ae8eca8ca6e24ecae2a70b048462640136ed024a6087bd844dbb4091a821ef60952f0c86a2407b50454bc3218a901ed409530ec8a64207ac8454c3b2291881eb209530eca864207a480d4bc32299081e711152f0c8a462079c4254bc32a19081e5103530eca8462078a4454c3b2a19081e290952f0ca846206198454bc32a19081866098410a0c82a0450438007e1c7) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x30389a2ba39b2b2889b3b1ba22909910054bc31a90a0667805350eca8246180d014d3c32a091864c5052031410a0c82a4091060838007e069) c4aZ)
 (c4aU 0x3aa3403228229c2bb1418bb33929098992054c3b1a92084d7409530eca648214d44254c3b2a1908531103530eca862414624254c3b1a2890410609841221090c82a0451038007e0a8) (c4aN c4aZ
 (c4aU 0xeccaa86ec4c6ee2aac4842862864018212111030c0c82a0891050438007e00a) c4aZ))
 (c4aU 0x60e84d090ecaeca86a68cce2686ca42a24401530ec6a2840dae0254c3b1a892036b80534f0c682a40d8d024d3c31a0928363405530eca64820e6c2254c3b2990a039b08552f0ca84620b024254bc32a10982c0905350eca84620b89824d43b2a10982e2605221140c82a4051038007e147) (c4aN (c4aN c4aZ
 (c4aU 0x1ab40343b2aba10a2bc293a1208999304d3c32299086b1103841421210c8292060450838007e029) c4aZ)
 (c4aU 0xce6aca8a8f306426ceeca4c8ae8242460152f0ca68241796014d3c329a0903db405530eca864211398154bc32a19084685052411110a0c82a0894038007e088) c4aZ))
 (c4aU 0x4382a0b3282bb211b40a28b413a3ab190921855bb4099202b3d60956ed026408acf58155b3c11a88233b51156cf026480ace54255b3c099022b39505530ec6a482068d0254c3b1a90a01a3405530ec6a2840cdc8254c3b1a8920337205530ec8a2640cd480d4bc31a8a1033310952f0c6a2480ccc4154bc322899033110352f0ca842607d18254bc32a11881f4605530eca842607494254c3b2a11881d25058410a0c82a1092038007e227) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x30bb4231abb8b4091acbb291229899204d43b2a1098665105350ec68a42189a4154c3b1a2908604505821441203090c82a4060838007e069) c4aZ)
 (c4aU 0xc2ea8ecaae68c24cf0ca2b08644682640152f0c6a82416ad0454bc31a8a105ab409530ec86a4211d42454c3b219288475089530eca846216ba8454c3b2a19085aea0952f0c8a26416798454bc322989059e609841221102c8290452038007e108) c4aZ)
 (c4aU 0xace6cae48eca66a8e24cf0e6a88242640136cf0624a092fd424d43b29a1084bd40952f0ca864212ec4254bc32a19084b9103530eca864212b28254c3b29a0903ce5098212110c0c8290460438007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0x3a329ab3139a0a312b29210a18a98054c3b22989066d083a41520c089048906104c038007e029) c4aZ)
 (c4aU 0x2b1b829b32a1c3ac38a229ba090911b054bc32a19086251038112210c0c8290860451038007e029) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLLRL : E19B.Tree :=
  c4aN c4aTLLRLL (c4aU 0x403b218aca993b24b2a0c94338ac22a1b1099005d3b420811a92ba4174ed028046a4ae885d3b408211a92ba1174ed0420a684b6825d33c20811a93b94174cf028046a4ee485d33c08211a93b91152f0ca4268017e1054bc31289a005f82152f0c42a68017e044d3c32909a00e744134f0c4a268039d084d3c310a9a00e7411530eca642804849054c3b1a90a0121221530ec64a2804848454c3b2190a811b20352f0ca642804d45054bc31a90a013512152f0c64a2804d44454bc32190a813110352f0c6a84202029054bc329a108080a2152f0ca864202028454bc31aa10806894152f0ca684201a24854bc32a1908068911084c8260450838007e366) c4aTLLRLR

set_option maxRecDepth 100000 in
private def c4aTLLRRL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xce24ca0ca82caf02ae64ec686a264481350ec68a2418fc80cd3c31a28906431038214110c0c82a0894060438007e049) c4aZ)
 (c4aU 0x48cece6a8f2a6cc2ac26f032a8626a84401530eca48620fbc215cc3b2a11883be885730eca682413914155c3b2899203b2485c03221140a4091060838007e088) (c4aN c4aZ
 (c4aU 0xceaec6c8a48cea2c46e8426a2864018112411030a0c8290860850438007e00a) c4aZ))
 (c4aU 0xa0d0e420ca9086ce2ceaca82f0e4a8682446156cf00a642889d4855b3c01a90a22751156cf0064a2889d424d43b229908309421350ec86a420c25044d43b21928830940952f0c8a6420dd44854bc321a90837511152f0c864a20dd44254c3b2299082470a1530ec86a42091c2454c3b219288247089530eca48620d128854c3b2a1188344a11530eca86420d128254c3b2921882a6521530eca84620a994454c3b2a19082a6509841202c8290464038007e247) (c4aN (c4aN c4aZ
 (c4aU 0xa4ceca80ec86ae8e82a64ea2682644c12211110c0c82a0890464038007e009) c4aZ)
 (c4aU 0xac60e4ac0ac88e30aa86f0864a864224c1530eca86421504224d3c31218a85daa0934f0c8462a1652424d3c31218a85c0609805441211120c8250438007e088) c4aZ))
 (c4aU 0x70e02ae8c84caec2e6aca48eca44286601530eca826409730454c3b2a189025cc09530eca86420973014d43b2a19082848c1530eca82640a0a2454c3b2a1890282889530eca86420a0a2154c3b2a0990280611530eca86240a018254c3b2a1908280605a215410829024a038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xeac08ea0ca86e2caac8e8aec6824244618212091110c0c82a0450838007e009) c4aZ)
 (c4aU 0x2b3029b92bb23918cc329bc2b1a189092054c3b2a1188541209530eca864214fc80cd3c312289849ca0934f0c8462a13a24254bc31a2890434609805441121090c8250438007e0a8) (c4aN c4aZ
 (c4aU 0xe8d02e8ca24c682cace4646a26a8401841421202c82a0891061050438007e00a) c4aZ))
 (c4aU 0xe8acc8eaa906cee28cca28ae2702644640152f0ca8642101c415cc3b291a083e0885730eca684210218154b43a899203a6485c032090c0a2094051038007e088) (c4aN (c4aN c4aZ
 (c4aU 0x2839b032a2b3ab10bb431b929208999204d3c31a28906b9103841421210c8291060850438007e029) c4aZ)
 (c4aU 0xc0a8ef08a48aec6ea2cc68a48ea42626401530eca628412e60254c3b2989204b980534f0ca628412cd024d3c32989204b340552f0ca864211124254bc32a1890444905350eca86421169824d43b2a189045a6052031210c0c82a1051038007e108) c4aZ)))
 (c4aU 0x29b0439a30a93b2a1cb9328a3b418a90a1804db3c21a881178c9136cf0862a045e3224db3c218829178c85530eca8264024b0454c3b2a1890092c09530eca8642024b014d3c3228990176a1134f0c8a62405da824d3c3229908176a05350eca8642025a284d43b228990094891350ec8a6240252224d43b22990809488552f0c8a64204113054bc32a099010049152f0ca862404012254bc32a190810048594162108250238007e226) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x382a33a829b2311b8b3a213b1098a192854c3b229908661103841221090c82a1090850438007e029) c4aZ)
 (c4aU 0xc8a2f08c8e6acb042ec2e68ec44626a401570ce20864b2fd844dc33881922cb760552f0c8a6240f150454c3b29a108519211530eca8264143480d4bc329a09052711152f0ca8246149440d4c3b2a09903f06118410a0c82a0890452038007e108) (c4aN c4aZ
 (c4aU 0xec8ac0ca68e426b088e4a4a262864c18212031110c0c82a4090850438007e00a) c4aZ))
 (c4aU 0x314391c3b2a3ac21b29c0b2a3ca39209890054c3b192a0826f821530ec6a48209be0454c3b1aa10826f809530ec8a6420d450854c3b21a908351411530ec864a20d45024d3c32190a8394a2134f0c8462a0e52844d3c32109a8394a0952f0c8642a08e24854bc32118a823891152f0c8426a08e2424d3c32190a837862134f0c8462a0de1844d3c32109a8378609203141084c8250438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0xb3c1932322ab8a2b3ba129aa09199004d43b29892069540552f0c8426a1ab44154c3b2190a861d085841202c82a2091064050838007e069) c4aZ)
 (c4aU 0xeca8eacaec90862cc6e4aac642862401350ec8a64213f24154bc32a11884fc605a41521082c0289048838007e048) c4aZ))
 (c4aU 0x38142902b1b832a3a2b4228b4ba312a18891854c3b1aa108317111530ec6a4820c5c4254c3b2a1908313103530eca86420a742454c3b2a118829d089530eca82460c1a8454c3b2a1098306a09350ec6842a0b0a444d43b1a09282c2909530eca82460bd18454c3b2a10982f4609805421240c8250438007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x32b23a832a123b3a18c1b39118a099284d3c319228868b103811421241088c82a0450838007e029) c4aZ)
 (c4aU 0xb21bc32b241bc0993ab21b92a128a190054c3b29a1085a3411530ec86a4216a44454c3b2a19085a7103530eca684211ac2454c3b2a19085a4611841220c82a0892050438007e0a8) c4aZ)
 (c4aU 0x3828b322b8329a38b2c38aa2ba31a10911854c3b1a9208495409530ec8a462125c4254c3b22990848d103530eca862411c24254c3b1aa1083b66098412110a0c82a0451038007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x32843a02c1bab12bb0bb29912098992054c3b2a109867508552f0ca68241ada414d43b2a18906a2605811441221102c82a4050838007e069) c4aZ)
 (c4aU 0x4ce8ca6a8d0ec2a8e310284c28a664401c032051090c0a2094061038007e009) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLLRRR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x4020bb2b2a1b3a8b3a8b2a3999091a10054c3b2990a05fb805350eca624817e50154c3b2990a064f1052030c0c82a1092062050838007e069) c4aZ)
 (c4aU 0xa02e70c04c8eca8e24a8eb06ae8842664c1530eca82460f060854c3b28a1183c1811350ec8a2461435084d43b20a91850d41134f0ca8264142c484d3c328a19050b111350eca624811f2884d43b28992047ca112030c0c8294060450838007e108) (c4aN c4aZ
 (c4aU 0x2e0ca8ea6ec2a2ec6aec68a42446818114212030c0c8290861050438007e00a) c4aZ))
 (c4aU 0x93b2c32a42a4398c1b1ba2c2329b9a0910054c3b229908305421530ec86a420c150454c3b219288305409530ec8a6420dfc4854c3b21a90837f111530ec864a20dfc4254c3b22990824b0a1530ec86a42092c2454c3b21928824b089530eca28640aaa4854c3b2a09902aa911530eca86240aaa4254c3b29218832a621530eca84620ca98454c3b2a190832a609841202c82a0454038007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x3301ba2823292a3c0a3b2b13918aa09184d3c3091a2868aa4152f0c2864a1a32504d3c3091a28644641809421211103084c8250438007e069) c4aZ)
 (c4aU 0x2933b2ab4211bbb21438a1bab1209899004db3c188212df550936d0e6420a97cd414d43b12a18842540952f0c684a217bc4254c3b2299085eb103530ec68a2413318254c3b1a28904885098112210c0c82a0494038007e0e8) c4aZ))
 (c4aU 0x3818ab432938329a418ab8bb2c2b13a1099204d43b1aa0902c3411350ec6a2840b0d0254c3b29a1082cd111530eca64820b344254c3b2a19082cb103530ec86a4206f42454c3b2192881bd089530eca84620afa8454c3b2a19082bea09530ec8a2640ad98454c3b2298902b6609821240c8290452038007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xae62cea4c82cac84ae6c4428866a01350eca864219f23054c3b2a099067e891a21541082c049026084a038007e049) c4aZ)
 (c4aU 0x293b1c39b2b22c2a1a0bb329ba2089118054c3b21a90857941152f0c68a4215dc4454c3b229890575103530ec68a420f9c2454c3b2a190856ea11841220c8290860454038007e0a8) (c4aN c4aZ
 (c4aU 0xaecaeeac8a2e6ca4ec8464682268401821441203110c82a0894060438007e00a) c4aZ))
 (c4aU 0xe02accae40ca690a42e2ceae6ca86426481350ec6a824111d044d43b1a8a10447409530eca684211244454c3b299208449109530eca862410f28454c3b2a099043ca09530eca84620f918454c3b2a19083e46098212030c0c8290452038007e108) (c4aN (c4aN c4aZ
 (c4aU 0x13239a4332b1c0bc234231ba988921284d43b21a8906ab103811441220c82a0861050438007e029) c4aZ)
 (c4aU 0x20bb2a3b32a0b218bb432299a909190054bc32298906071038112210c0c82a0460852038007e029) c4aZ)))
 (c4aU 0xca80a86ec0c684eeca8e86d29064e2644a21530eca846207742254c3b2a10981dd08572f0ca846208a2425cbc32a109822890552f0ca684206122254bc329a090184885370eca46820859824dc3b2918a021660534f0ca68420639224d3c329a09018e485c03241110a2054038007e147) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xeaca8ce0ca6848e70e2ae4a84286264c18212091110c0c8290850438007e009) c4aZ)
 (c4aU 0xc20c68aee8ac2508cae8304cea46a82461530ec6a84214e45054c3b29a108539121530ec24a8613429054c3b10aa184d0a21350ec4286a13e2504d43b0921a84f8921530ec24a8610899054c3b10aa18422621809411203084c8250438007e108) (c4aN c4aZ
 (c4aU 0xc086e0ca8ec26c86ee6c8a6824244a1809441203121090c82a4050438007e00a) c4aZ))
 (c4aU 0xa6c0ca28e48caea8508ec30e62a428660172ed068a024e83245cbb41a02893a0c8934f0c8a26407bb044d3c32298901eec09350eca864208322854c3b2a118820a891530eca8642082a2254bc32299082804c1530eca846209e92454c3b2a190827a489941621082a0250438007e147) (c4aN (c4aN c4aZ
 (c4aU 0xaec4a6ceca88ae8e2ce4c68826246401811241120c82a0861050438007e009) c4aZ)
 (c4aU 0x8ceaad0e68ca884ce8e2a6a4ce4262640134f0c8a62416fd044d3c32289905bf409530ec86a4210a42454c3b219288429089530eca8462153a8454c3b2a190854ea09530eca846215f24454c3b2a190857c909821241102c8262050438007e108) c4aZ))
 (c4aU 0x2ecaae904c60ca8e86310a872a6e464824c172d0e48206acee485cb4390a01ab3b91172d0e42086acee4254c3b192a08277821530ec6a48209de0454c3b1aa108277809530eca86420d444854c3b29a108351111530eca64820d44424d43b2899201fea21350eca624807fa844d43b2990a01fea09350eca26480872484d43b29892021c911350eca64280872424d43b209928334621350ec8624a0cd1844d43b2190a8334609441203084c8250438007e247) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xaceaec8ace86c4c6a2ca8426628401941621082c0488850849038007e009) c4aZ)
 (c4aU 0xa210ec8e80a9030ed0c64e46eca6424a681350ec8a2461724814d43b2289185c720334f0c8a24615b4414d3c3228918549103530ec8642a0f542154bc32298905c2505841420c82a0891061038007e0c8) c4aZ)
 (c4aU 0xeae0c8a6048ed0aec8ca90b06ec2648462152f0ca8426109a4154c33aa10983b0885350eca62480f59814d433aa10983ac485c032111090c0a2054038007e088) (c4aN (c4aN c4aZ
 (c4aU 0xe6a28c64ca86ceace82e4a8c0842a4261c81241120a1094060450838007e009) c4aZ)
 (c4aU 0x3138a32bb22c398a8a3931a9aa09118054c3b1aa10863341152f0c86a4218c44454c3b2a190862aa118212030c0c8290860454038007e069) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLLRR : E19B.Tree :=
  c4aN c4aTLLRRL (c4aU 0x410eca2870ecb2ec906a624d22aec904e86240172ed084206a526905cbb412081a949a2172ed042806a526845cbb410821a949a09530ec4a86202261054c3b292188089821530eca846202260454c3b2a190808980956ed0a642084159055bb41a908210562156ed064a2084158455bb4190a82105609530eca864203cd1054c3b2299080f3421530ec86a4203cd0454c3b2192880f3409530eca8642057c9054c3b22990815f221530ec86a42057c8454c3b21928815f20934f0c2864a053a904d3c320992814ea2134f0c8624a053a844d3c32190a814ea0952f0c8642a02ba5054bc31a10a80ae92152f0c6482a02ba4454bc3190a280ae90952f0c2864a04699054bc320992811a62152f0c8624a04698454bc32190a811a609103084c8250438007e406) c4aTLLRRR

set_option maxRecDepth 100000 in
private def c4aTLLR : E19B.Tree :=
  c4aN c4aTLLRL (c4aU 0xa1082ce8ce50a0ca66c30f30ea26a68ec642841530eca6482035c9054c3b1a92080d7221530ec64a82035c8454c3b2192880d5203530ec864a2034c5054c3b1a12880d3121530ec648a2034c4454c3b2192880d1103530eca6482029c3054c3b1a92080a70a1530ec64a82029c244d3c3190a280cca4134f0c4628a0332884d3c3109a280cca1152f0c6428a03225054bc3118a280c892152f0c4268a0322444d43b190a280c6641350ec4628a0319884d43b109a280c6611805408c8250438007e286) c4aTLLRR

set_option maxRecDepth 100000 in
private def c4aTLL : E19B.Tree :=
  c4aN c4aTLLL (c4aU 0xf08ac48ca70ea64930ecec430c328a26e8b22640152f0ca8642007c4854bc329a10801f11152f0ca6482007c4254bc32990a001f10552ed0a864200a42854bb429a10802909152ed0a648200a42254bb42990a0029085730eca8642007a885cc3b29a10801ea11730eca6482007a825cc3b2990a001ea0572cf0a864200a2285cb3c29a10802889172cf0a648200a2225cb3c2990a0028885370eca86420049884dc3b29a108012611370eca64820049824dc3b2990a001260556f0ca864200494855bc329a10801251156f0ca648200494255bc32990a0012505530eca864201412854c3b29a108050491530eca648201412254c3b2990a0050485c0324094038007e385) c4aTLLR

set_option maxRecDepth 100000 in
private def c4aTLRLLL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xbab2933aa320b3b2ba3a9221189990054c3b2a19086391038112210c0c8290861050438007e029) c4aZ)
 (c4aU 0xe028cacf00ac862506f06288e4a4a6284c1530ec6a84213650454c3b1a92084d9409530eca6842134c4454c3b2992084d3109530eca846211024454c3b2a1908440909530ec8a6240f218454c3b2289903c86098412030a0c82a2050438007e108) (c4aN c4aZ
 (c4aU 0x2cce8aca8ac2e270c8a668a42464018112031410a0c82a0864050438007e00a) c4aZ))
 (c4aU 0x68ee2c8b0aec462ec8a468cec4642a6801530eca8264089a4454c3b2a1890226909530eca8642089a4154c3b22990835a8c1530eca82640d622454c3b2a1890358889530eca86420d622154c3b2a0990290611530eca86240a418254c3b2a1908290605a21541082c024a038007e147) (c4aN (c4aN c4aZ
 (c4aU 0xa68ac2e4cc684e8ea284242c866a01530ec8a42619ea8454c3b22891867aa09941621082c028a05044c038007e049) c4aZ)
 (c4aU 0x202b38329832a2931c1b0a9c2129188a1384d43b2129885d5109530eca6824174c40d4c3b121a884bd089350ec86a4215b24254c3b29a1085c8609841411220c82a0450438007e0a8) c4aZ))
 (c4aU 0xca80c6a4ea0e70ceca8ec6510a86e2648421350eca86420774424d43b2a18901dd105730eca4682077a825cc3b2918a01dea0572ed0a6842065a225cbb429a09019688536f0ca64820649424dbc32990a019250536ed0a64820741224dbb42990a01d0485c0324109094062038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x8c2e6caec862acce2706ea8a6428440156cf026a4099b5444d43b21a89062f41152f0c86a4219bc4454c3b2290985fc5118412030a0c82a2090860438007e089) c4aZ)
 (c4aU 0xe6a0e8c8a4cea62ecac84c4a42862601530eca846214b30454c3b2a190852cc09530eca846213798454c3b2a19084de609a215410829028844a038007e088) (c4aN c4aZ
 (c4aU 0xaa9048ecaac4ec6e2ea68c6284264018094112211030c0c82a0450438007e00a) c4aZ))
 (c4aU 0x2a4cf08af0ac8d0ea6e28c46ac6824460134f0c6a8240f150454c3b1aa1083c3211530ec8a2640f0480d4bc31aa0903cb11152f0c8a2460f2440d4c3b2a19083aea118410a0c8292060850438007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0xa433b1ba32a8b933aa3b11aa918921804d3c32298906b7103821441210c8290862050438007e029) c4aZ)
 (c4aU 0xea6caec48ac6eea2c6e8cc64a88422640134f0c86a24174d044d3c3218a905d3409530ec86a4212e42454c3b2192884b9089530ec8a462157a4454c3b22990855e90952f0c8a26415c18454bc3229890570609841203120c82a0450438007e108) c4aZ)))
 (c4aU 0x10e0862c8ca64f20ca8630ec4e2a90eca8a4246172d0e4a20684ee485cb4390a81a13b91172d0e420a684ee4254c3b192a08079821530ec6a48201e60454c3b1aa108079809530eca864203a50854c3b29a1080e9411530eca648203a50254c3b2a1908173121530eca684205cc4454c3b299208173109530eca8642056c40d4c3b28992016ea21530eca624805ba8454c3b2990a016ea09350ec8264a0192484d43b218928064911350ec8642a01924254c3b289920112621530eca624804498454c3b2990a01126092050c0c8250438007e2c6) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x33a0b29baa30bb12a0ba12b1298a19004d43b1aa108615411530ec8a64219644454c3b2289185f86118412030a0c82a0490850438007e069) c4aZ)
 (c4aU 0xe6acca68e0ca848cf0e286e4c6248246a152f0c4682a1476014d3c32918a04f3405530eca6842145a414d43b29a0905125052111210c0c82a0864038007e088) (c4aN c4aZ
 (c4aU 0xe20ac8ca2e6aac2ee6c468ca244681841421203090c8290861050438007e00a) c4aZ))
 (c4aU 0x3b29b29c39202a33a1ac338c29b2410a099054c3b192a0830f821530ec6a4820c3e0454c3b1aa10830f809530ec8a6420cfc2854c3b21a90833f091530ec864a20cfc224d3c3289920368a2134f0ca62480da2844d3c32990a0368a09350eca26480b62484d43b2989202d8911350eca64280b62424d3c320992838e62134f0c8624a0e39844d3c32190a838e609441205102c8250438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x3398822b328b9338ab2c1b91228999204d3c31aa1086a3111530ec86a4218242454c3b229890698a11841421202c8292060450838007e069) c4aZ)
 (c4aU 0x39822b44282b1a3b233c091b9321089a1284db3c0929824f751136d0e42680b3bd424d43b21a8905c541152f0c68a4216144454bc322990855b103530eca684212042454c3b2a09185a4511841220c82a0892060438007e0e8) c4aZ))
 (c4aU 0x3811cc2a2c132ba1b131bc328b3a298a0990054c3b2299082d9821530ec86a420b660454c3b2192882d9809350ec8a6420b9d084d43b21a9082e7411350ec864a20b9d024d3c32a10981c30a134f0ca4826070c244d3c3290a181c3089530eca48620b4a8854c3b2a11882d2a11530eca86420b4a8254c3b2921882e0621530eca84620b818454c3b2a19082e0609241102c8294050438007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xc8a06acea8c64aa8c28ac426826401921641082a0488850449038007e009) c4aZ)
 (c4aU 0x28bc2a3b0329c3b090bab3c3191218992054bc32a189059510534f0ca8642164c40d4c3b2a109845f085350ec8a64215e28154c3b229908566605821441210c8294050838007e0a8) c4aZ)
 (c4aU 0xa06ced0e68a8e4cca268e50ca868242460152f0c6a28411d60254bc31a892047580534f0c6a28411cd024d3c31a8920473405530eca864211b24254c3b2a189046c905350eca84621199424d43b2a10984665052031410a0c82a1064038007e108) (c4aN (c4aN c4aZ
 (c4aU 0xa210ec88cce308e6e50ea6846424a68c1350eca86421a5c80d4bc3229890697103821440c82a1090460851038007e049) c4aZ)
 (c4aU 0x2b1bb23ab2a3aa13b0a11ab10a09990054c3b22990860f1038112210c0c8294060850438007e029) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLRLLR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xb031ba29b0bb190b9c3b1212a1892284d3c3122988647109530ec8a64218fa8254c3b229908632909821441203090c8260451038007e069) c4aZ)
 (c4aU 0x1ba82930320a2b3928b3b8b10921a2984d3c32a18904ee8a1350ec8a64213da2454c3b2a190848a611a41521082c0490848838007e068) (c4aN c4aZ
 (c4aU 0xce26aecca42ec28aeac8484a62486018114212030c0c8290860451038007e00a) c4aZ))
 (c4aU 0x328b9c2bb1231c2ba8b0a1bc1b142210990054c3b2a1908301421530eca68420c050454c3b299208301409530eca86420e0c4854c3b29a108383111530eca64820e0c4254c3b2a19081e90a1530eca684207a42454c3b2992081e9089530eca48620aa24854c3b2a11882a8911530eca86420aa24254c3b292188322621530eca84620c898454c3b2a1908322609841202c82a0450438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0xea8ce46eac824eca6ceca8668242a4018092111210c0c82a0450838007e009) c4aZ)
 (c4aU 0x8ce2b0ac6f0a8c2ae4c30a8e6446284601530eca8642171d0854c3b29a1085c741152f0c8a62415c44854bc321a890571111530ec8a6420f442854c3b21a9083d1091530eca624815124854c3b289920544911841202c82a0460850438007e108) c4aZ))
 (c4aU 0x338a922c3b1b2a3bb28c48c1a9b421a1090054c3b2a190829b421530eca68420a6d0454c3b29920829b409530eca86420a4c4854c3b29a108293111530eca64820a4c4254c3b28992024aa21530eca6248092a8454c3b2990a024aa09530eca264806da4854c3b2989201b6911530eca642806da4254c3b2990a01a6621530eca462806998454c3b2909a01a66098052030c0c8250438007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x8ea0a2ce4ca2ee4ac4c2e426866a8152f0ca826419ea3054c3b2a1890678891a21541082c029046084a038007e049) c4aZ)
 (c4aU 0xac290e8cae6caea2ce42ca469046264801530ec8a62415450854c3b21a89055141152f0c8a624153c4854bc321a89054f111530ec8a6420f942854c3b21a9083e5091530eca8246152a8854c3b28a11854aa11841202c8290460854038007e108) (c4aN c4aZ
 (c4aU 0xacecac8e6c84ea824e68c8426264a01841411221102c82a0890464038007e00a) c4aZ))
 (c4aU 0xe0c2a6e0c8ae70c2a62e650e4ac84624a81350ec4682a1094814d43b1a289042320334f0ca46281084414d3c329a09041b103530eca684210598154bc329a1083fa5058114210c0c82a0894038007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0x22b3b282b2213b38b1b3c1191889a12854bc321a9086bb103841421210c82a0891050438007e029) c4aZ)
 (c4aU 0x6ce2ea4cd0a46eca86e844ce62a84a62201730eca682417d9415cc3b29a0815f6503c81221140a4091060838007e048) c4aZ)))
 (c4aU 0xae60ae86ce08ca4ec8b068acc64f02484621530eca864206c48254c3b2a18901b120552f0ca486206924254bc32920981a4905730cea8462064a225cc33aa109819288534f0ca64820659424d3c32990a019650536ed0a64820639224dbb42990a018e485c031110c0a2064038007e147) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xeacae4c0ca682f0c6af0cae48426264818092111210c0c8290450838007e009) c4aZ)
 (c4aU 0x8ace0ac86a4cec4710f22cec68624248a156d0e24086b2c5424d43b1a29084db40952f0ca846214d44254bc32a1908533103530eca8642149a8254c3b1a2890414509841221090c8290461038007e0c8) (c4aN c4aZ
 (c4aU 0xe6caa68ecc64e8e246ac42a8286401821241103090c82a0490850438007e00a) c4aZ))
 (c4aU 0x2b940b1ba32b1ba40a9ba8b243212a1891005d33c0921829f191174cf024680a7c64254c3b21a908267811530ec864a2099e024d43b1aa108201411350ec6a4820805024d3c31aa09039d11134f0c6a2840e74424d3c3229098399103350eca846208fa444d43b2a190823e909530eca826407f18454c3b2a18901fc6092410a0c82a0452038007e1a7) (c4aN (c4aN c4aZ
 (c4aU 0x28194239bb322aa389abb2128b092190054bc32a091869b82134f0ca82461a75084d43b2a099064d0a1241102c82a1094060850438007e069) c4aZ)
 (c4aU 0xe08ac068a0ca68e42aae706eac44622c48134f0c68a42177d0254c3b219288497089530ec8a62416c24254bc31aa10856a609841211120c82a0451038007e088) c4aZ))
 (c4aU 0xa106d42924ee6cca8c82ae2aca864e248640134f0ca68240c6e024d3c329a10831b805530eca86240c6d0254c3b2a190831b40534f0ca68240b14824d3c329a1082c520534f0ca68420ac480d4c3b2a18902c5109530eca86420b144154c3b2a19082b1103530eca8624072c2254c3b2a19081cb084c82a2094064051038007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xe680ca24ceca84c62a24c42a688601530eca826419f30454c3b2a189067cc09941621082a048a05024c038007e049) c4aZ)
 (c4aU 0xae8c50ca8c90e68acea28864ac2626440152f0c6a24816c6014d3c322891859d405530eca642811bc2154bc32a1188590505221140c82a1090864038007e088) c4aZ)
 (c4aU 0x2acf08cac508aae470e82cc68a6428460136ed026a4092c5844dc33909a02caf60952f0c8a6240f550454c3b229908459211530eca8642110c80d4bc32299084ad11152f0ca864212ac40d4bc32a09183aa6118410a0c82a0490850438007e108) (c4aN (c4aN c4aZ
 (c4aU 0x1bb291c3aa30bb22b3a21c2a2890990054c3b2a118861b40952f0c6a82419998254c3b1aa0906525098112031410a0c82a4090438007e069) c4aZ)
 (c4aU 0x10ae60ca80ea62ce2ec6e6c282846448a1c03209120a4089060454038007e009) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLRLL : E19B.Tree :=
  c4aN c4aTLRLLL (c4aU 0x2b020b944c21b3832a3c28a2a0bb133ac1891185cb3c2990820a994172cf06a42082a6485cb3c1928820a9911530ec8426a03361054c3b1209a80cd821530ec4286a0336044d43b2990a011d241350ec6a4280474884d43b1928a011d211350ec8642a045c80cd3c32990a013914134f0c6a42804e4484d3c31928a013911134f0c8642a04dc40cd3c32990a007f0c134f0c6a42801fc284d3c31928a007f091530ec6a842037a5054c3b29a1080de921530eca8642037a4454bc312a1880ec64152f0ca486203b18854bc32a11880ec611404c82a0450838007e2e6) c4aTLRLLR

set_option maxRecDepth 100000 in
private def c4aTLRLRL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x31b8b3a2b2a390a2a0bab1192a09990054c3b1aa10864341152f0c86a2419044454c3b2a1908628a118212030c0c8290864050438007e069) c4aZ)
 (c4aU 0x42a31b9b293ba2b3943b0a29a3090a19005d34398a102cdd91172d0e64280b3864254c3b2299083d3811350ec6a84212b5044d43b29a09045d111350ec8a246111440cd43b2a091844a9112410a0c82a0460850438007e0e8) (c4aN c4aZ
 (c4aU 0x8c6ecaa8c4ac8e2cc84a42a62864018112411030a0c82a0460850438007e00a) c4aZ))
 (c4aU 0xe0a86d28c72a508caa6ce248f090e6242460174d0e26804adb6445d343898212b6d90972d0e4620a8dbe4154c3b2a190818b811530eca8462062e024d43b2a190832f411350eca84620cbd024d43b229890367111350ec8a2640d9c424d43b229098361103530eca846207828454c3b2a19081e0a09350ec8a26406fa444d43b2298901be9092210c0c8260452038007e1c7) (c4aN (c4aN c4aZ
 (c4aU 0xea8c84a08ca68f0e428ec8626426c4a12211110c0c82a4090860438007e009) c4aZ)
 (c4aU 0xc440ace60c8aea8d0e82c8a4f0862a2461530eca864214f42454c3b2a118853d08934f0c8642a1762844d3c32189285d8a0952f0c6842a164a4454bc31a092859290934f0c8642a16f1844d3c32189285bc609805421241102c8250438007e108) c4aZ))
 (c4aU 0xe680eca820ac4c8a4ee2cb0842c42a6861530eca846207ba8454c3b2a19081eea09350eca864209722854c3b2a118825e891530eca8642097a2254bc322990826c4c1530eca846209d12454c3b2a1908274489941621082c0450238007e107) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xeac0ce80a8c6e2ca8caea8ce6824244618212091110c0c82a1050438007e009) c4aZ)
 (c4aU 0xcaad08e4e6a8cc6430a68eca6868242401530ec68a4214fd0454c3b1a128853f409530eca824614828454c3b2a1098520a09530eca824611224454c3b2a109844890952f0ca824610a18454bc32a10984286098052031210c0c8250438007e108) (c4aN c4aZ
 (c4aU 0xae8c8ea6c6a4cac248ca42862e6401821241103090c82a0890451038007e00a) c4aZ))
 (c4aU 0xce8a0ca8e046ac2e4c8c3030e68264648a152f0ca46820ffc215cc3b29a0903fca0552f0ca84620f89415d43b29a1083a6485c0322111094088864038007e088) (c4aN (c4aN c4aZ
 (c4aU 0x1bb29b3b3aa320ba19433922a1288918054c3b2a1890665085530eca86421ac2414d43b2a18906b4505841421203110c82a0864038007e069) c4aZ)
 (c4aU 0xeca8708e40ca86ce42ecb0ea6c6242a481530ec682a412460254c3b1a092849180534f0c6a2841235024d3c31a892048d40552f0ca846210ea4254bc32a109843a905350eca846211b1824d43b2a109846c6052031410a0c82a4051038007e108) c4aZ)))
 (c4aU 0xb060c90a20a84ecec8a2aec853024e428661350ec8a26402a2444d43b2298900a8909350ec8a64202a2414d3c32a19081028a134f0c8a26403fa244d3c32298900fe88934f0c8a64203fa2154bc32a09900a861152f0ca862402a18254bc32a19080a8605530ec8a64204093054c3b2a09900fe491530eca862403f92254c3b2a19080fe485a41521082c0238007e1c6) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x303a93a2aba31b28a1b392b220989910054bc31a90a066180534f0c8a24618f5014d43b2a099065c5052031210c0c82a1094060838007e069) c4aZ)
 (c4aU 0xa06cf02d0e68a8c2ace82b06c8a8424640174cf04a2069296485d33c10a81a4a5911530eca86420fce0854c3b29a1083f3811350ec8a624120d084d43b21a890483411350eca82461444484d43b28a118511111530eca468210e24854c3b2992084389112030c0c82a0864050438007e148) (c4aN c4aZ
 (c4aU 0xeacea0a6c8c2e88cee8c686242464a18212031110c0c82a1090850438007e00a) c4aZ))
 (c4aU 0x4012a33a313aa3c29b142abb0c9c3a098990054c3b2a1908385821530eca68420e160454c3b29920838580934f0c8a6420e0d084d3c321a90838341134f0c864a20e0d024d3c32290983970a134f0c84a260e5c244d3c3210a98397089350eca48620b1a484d43b2a11882c6911350eca86420b1a4254c3b2921882b2621530eca84620ac98454c3b2a19082b2609241102c82a0450438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0xb43a132b2a238a9b3b92299a892190054c3b2990a069740552f0c8246a1aa44154c3b2190a85fb085841202c82a1092062050838007e069) c4aZ)
 (c4aU 0xaccea9046aec8e6308c86a4a6c64282401530eca684214ee024d3c32118a84d4a09350ec8642a13ca424d3c312a0985ee609441211121084c8250438007e088) c4aZ))
 (c4aU 0x3aa3203ac12b9b41b0bcb3a9ab21c1908a1054c3b2a1908317211530eca84620c5c8254c3b2a1908315203530eca86420a5c2454c3b2a118829708934f0ca82460c2a844d3c32a109830aa0934f0c8642a0bfa444d3c32189282fe90952f0c6824a0bc18454bc31a10a82f0609805441120c8250438007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3a301b382a31b9099baa239292898a13054c3b11aa0868b409530ec86a42195a4254bc31aa09060e609841203121090c82a1050438007e069) c4aZ)
 (c4aU 0x100c248e6ca6c8aec82ea2ce46a8a6248401530ec8a642169e0854c3b21a9085a781134f0ca8624167d084d3c329a09059f41152f0ca8264119c2854bc328a190467091530eca486215898854c3b2a1188562611241102c82a0894050438007e108) c4aZ)
 (c4aU 0x3091bc32a339aac389bab21239a28919004dc3389298248b61152f0c8a6420fed0454c3b29a108489211530eca8642121c80d4bc329a10848511152f0ca8642120c40d4c3b2a11883ae6118410a0c82a0892050438007e0e8) (c4aN (c4aN c4aZ
 (c4aU 0x2b3ac3a23b2ab13b39899423118a0990054c3b11a0a868308552f0c8a6421aca414d43b1a29086a6605841421211102c82a0850838007e069) c4aZ)
 (c4aU 0x3a329bb2a2b12b2a0b43a129098a190054c3b2299086131038112210c0c82a0460850438007e029) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLRLRR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x398901bb232c0a3a1b0c3239aa31099284d43b21298864b109530eca8642189a8254c3b2a19086369098114212030c0c8261050438007e069) c4aZ)
 (c4aU 0x2b3a029b38232b92c198a3c139a918a093054c3b1a2908507141530eca6842141440d4c3b0aa190494a41350ec2a68411ea5054c3b0aa1903dc6418094112050a0c8250438007e0a8) (c4aN c4aZ
 (c4aU 0xc20ac8ae4e26e2acc6ae68a424c681841421203090c8290860451038007e00a) c4aZ))
 (c4aU 0x9b2bc2a3c31b240c9bc13ab22b93120918054c3b1aa1082f5411530ec6a4820bd50254bc31a290837b11152f0c684a20dec4254c3b229908371103530ec68a4206a42454c3b1a12881a9089530eca84620cb28454c3b2a190832ca09530eca84620ada4454c3b2a19082b6909841220c8260454038007e167) (c4aN (c4aN c4aZ
 (c4aU 0x3a3032282c1a39309b2bb2939289899204d3c321a908689409530eca86241a424254bc31aa09063c609841203121090c82a0451038007e069) c4aZ)
 (c4aU 0xe8caca6b0ec484caec68308a6e6242840156cf060482b7a5424d43b2a1908421409530ec6a48217bc4254c3b2299085ed103530ec68a2412118254c3b1a28904565098112210c0c82a4090438007e0c8) c4aZ))
 (c4aU 0x203b0ac029331c3ac0aa3bb0aac213190a1184d43b2a10982af421350eca48260abd044d43b290a182af409530ec8a6420ad44854c3b21a9082b5111530ec864a20ad44254c3b2299081b70a1530ec86a4206dc2454c3b2192881b7089530eca48620aaa8854c3b2a11882aaa11530eca86420aaa8254c3b2921882a2621530eca84620a898454c3b2a19082a2609841202c8290454038007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x233c2123b29a933b240b9aa28990990054c3b292188683409530ec68a42198a4254c3b21a9086126098212111030c0c82a0450438007e069) c4aZ)
 (c4aU 0x60c8eb090caed046caae2c8a64e24248601530eca864215360854c3b29a10854d81134f0ca8642157d084d3c329a10855f411350ec8a2461114284d43b20a918445091350eca42681582484d43b2891a0560911241102c82a0460850438007e108) (c4aN c4aZ
 (c4aU 0xce6e6aec8c2a64ce864aea482248601821441203110c82a0490860838007e00a) c4aZ))
 (c4aU 0x8ce430eca68cea68c282ae4c8aa6244601530eca8642104e0854c3b29a108413811350ec8a6241105084d43b21a89044141134f0ca824610fc484d3c328a11843f111530eca864210e28854c3b29a108438a112030c0c8290864050438007e108) (c4aN (c4aN c4aZ
 (c4aU 0xc2b290ecacaea246ad0ce468642846801350eca84261a6480cd3c32a0990695103841420c82a1090860454038007e049) c4aZ)
 (c4aU 0xca80b0690cae2c2ce830ec62648446a1c032090a0a4091060454038007e009) c4aZ)))
 (c4aU 0xa286d0ca8ee8a6d092264eca865084e26401370ce24a60888d844dc33891a8222360934f0c6a8240885044d3c31a8a10221409530ec8a642087c8454c3b22918821f209530eca8642087480d4bc322990821b11152f0c8a462086c4254bc32a1908219103530eca8462074a8454c3b2a19081d2a09530eca846206098454c3b2a19081826098410a0c8292050438007e1c7) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x2b33a2ab239a391c2b0a93210a1899004d3c321a90866b409530eca8642199a8254c3b21a9086006098212111030c0c8291050438007e069) c4aZ)
 (c4aU 0x32b81aa32a3b0b124c2a3b13b2918a091854c3b22990853b241530eca864214e480cd3c30921a84daa4134f0c2a48613d25054bc309a128420641809421111084c8250438007e0a8) (c4aN c4aZ
 (c4aU 0xc10680ca8ec26c86e68cea6824244a1809421203141090c82a4050438007e00a) c4aZ))
 (c4aU 0xea8cc690e4a0ca86ae4310cae70ce6242481530ec864a208c60454c3b21a908231809530ec68a420d050454c3b1a128834140934f0c8642a0e6a844d3c321892839aa0952f0c8642a07124454bc32189281c4909350ec8642a0d99844d43b2189283666092051210c0c8250438007e147) (c4aN (c4aN c4aZ
 (c4aU 0xc0b080ca8ae64e2c8ce4c86e4622684a1811241120c8290460450838007e009) c4aZ)
 (c4aU 0x6aceca8ac930e4c86ee82a864c25024601530ec8a26417ae0254c3b2289185eb805350ec8a2641065024d43b228918419405530eca864210f98254c3b2a189043e60552f0ca864214414254bc32a18905105052211030c0c82a1094038007e108) c4aZ))
 (c4aU 0x2ec68e6d0a4ca8f06a4f2d028a46c4a8260172ed048206ad3e885cbb410a01ab4fa1172ed042086ad3e8254c3b192a0826b821530ec6a48209ae0454c3b1aa10826b809530ec8a6420d348854c3b21a90834d211530ec864a20d34824d3c3289920202a2134f0ca6248080a844d3c32990a0202a0934f0ca26480862484d3c329892021891134f0ca64280862424d3c320992833062134f0c8624a0cc1844d3c32190a8330609441103084c8250438007e247) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xca0c4aa8e6ce2490a8e68ae8624264c18212091110c0c8294050438007e009) c4aZ)
 (c4aU 0xea2c0ce690ca2aeca24f0d046a48624681350ec6a82416fc444d43b1a8a105bf109530ec86a4210ac2454c3b21928842b089530eca846216e28454c3b2a19085b8a09530eca846215424454c3b2a1908550909821441202c8260452038007e108) c4aZ)
 (c4aU 0x232823a8b31941a8b122b0939099a28054c3b2a11884c6c11530eca8642131b0254bc32a10984c88c1530eca862413122454c3b2a09904c4889a215410829046044a038007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x2b3a1a331318aaa1393b210a98a18054c3b229188685083a41520c049108886104c038007e029) c4aZ)
 (c4aU 0x3930a32bb22b8a4298b131a9aa09190054c3b1aa10862f41152f0c86a2418b44454c3b2a11886289118212030c0c82a0864050438007e069) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLRLR : E19B.Tree :=
  c4aN c4aTLRLRL (c4aU 0xc02730e8a8ea7090d246ead0a2cec50a842460152f0ca8642049e1054bc322990812782152f0c86a42049e0454bc321928812780956ed0a6420825d9055bb41a908209762156ed064a20825d8455bb4190a8209760934f0ca8642048d104d3c322990812342134f0c86a42048d044d3c3219288123409530eca8642054c9054c3b229908153221530ec86a42054c8454c3b21928815320934f0ca8642052c304d3c322990814b0a134f0c86a42052c244d3c321928814b089350ec4a862041a504d43b292188106921350eca8462041a444d43b2a1908106909530ec4a86202d19054c3b2921880b4621530eca846202d18454c3b2a19080b4609102c82a0450438007e386) c4aTLRLRR

set_option maxRecDepth 100000 in
private def c4aTLRL : E19B.Tree :=
  c4aN c4aTLRLL (c4aU 0xe08ca60c84f00ea68c2ceaca6303304a6246481350eca68420274444d43b29920809d109350eca64280274414d43b2a190809b091350eca8462026c224d43b2a109809b085730eca864201da445cc3b2a1188076909730eca842601da415d43b2a1908082891750eca8462020a225d43b2a1098082885370eca864202b1844dc3b2a11880ac609370eca842602b1814dc33aa1908062491370cea84620189224dc33aa1098062485c03220a4054038007e246) c4aTLRLR

set_option maxRecDepth 100000 in
private def c4aTLRRLL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x28bb2432b228b2b9b0c2ba19a109190054c3b29a09063b41152f0ca682418e44454c3b2a109861e9118212030c0c82a0460852038007e069) c4aZ)
 (c4aU 0x39aba2b0212b3213bb20bb1910a189a84d3c32289184b0c1152f0c8a62413793054c3b2a19084dc491941621082a0288850438007e068) (c4aN c4aZ
 (c4aU 0x4c8ecaac8a8c6ec2c4a662a82464018112411030a0c82a2060850438007e00a) c4aZ))
 (c4aU 0x3a318c1bb2aa14310b4c210b31ab9128a18055b3c02990a35952156cf006a428d654455b3c01928a35950936d0e0642a8d6d414d43b2a10982fd421350eca48260bf5044d43b290a182fd40952f0c8a6420b2c4854bc321a9082cb11152f0c864a20b2c4254c3b22990822b0a1530ec86a4208ac2454c3b21928822b089530eca28640d124854c3b2a0990344911530eca86240d124254c3b292188326521530eca84620c994454c3b2a1908326509841202c82a0464038007e267) (c4aN (c4aN c4aZ
 (c4aU 0x32a132a2a439b2a4320992b09b89910054bc31a0928691805350ec8a426182d0154bc32a118865c5052211030c0c82a1090864038007e069) c4aZ)
 (c4aU 0x302a4031a832a3b191a40ba1b139188a12854c3b1229885db109530ec68a24175c40d4c3b121a8849d089350eca6824160a4254c3b29a1085cc609841411220c82a1050438007e0a8) c4aZ))
 (c4aU 0x2a33a31abc1b3c2b894b411baa9321098a0055c33a19082a75641570ce68420a9d58854c3b229908273441530eca864209cd0854c3b229908271241530eca864209c48854c3b2a190826f20352f0c248a6098a9054bc310a298262a2152f0c248a6096a5054bc310a29825a92152f0c2486a06719054bc310a1a819c621809111084c8250438007e1a7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x2b2339233a2b1230abaa1091a998804d3c32a118866c8a1a41521082c0490861048838007e029) c4aZ)
 (c4aU 0x8c0ac50e0c6e8a8c6ece8b2e8502a466421530eca46280f1a8154bc32990a03fe88534f0ca64280f19414d43b2918a03fe485c0321112108894064038007e088) (c4aN c4aZ
 (c4aU 0xe0a8c0ca8e428a86e4ea646a28264c18094212031110c0c82a4050438007e00a) c4aZ))
 (c4aU 0x33a2b8231ab24132c0c13992b410989aa054c3b291a083dd40952f0c6a4820f6c4254bc32299083d9103530eca86240eda8254c3b2a18903ba9098112210c0c8260452038007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x1a3b32aba1b1b9323092b2390a8a190054bc31a28906b3411530eca8642198c2454c3b2a19086a8611821241102c82a0490850438007e069) c4aZ)
 (c4aU 0x6aec80ac6a4ce6a4ca82ec4a42826801530eca8264130c20d4c3b2a19085f4c03921640a1088451048838007e048) c4aZ)))
 (c4aU 0xf084acc704e8a0ca86502eaead0a6c4e622481530ec64a8205c60854c3b1a9208171811530ec6a84205c60254c3b229908145421530ec86a4205150454c3b219288145409530ec8a64205cc2854c3b21a908173091530ec864a205cc224d3c32190a8166a2134f0c8462a059a844d3c32109a8166a0952f0c8642a03124854bc32118a80c491152f0c8426a0312424d43b2190a813e621350ec8462a04f9844d43b2109a813e609205140c8250438007e246) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x43832a1a32b299baaa0bbaa189091a1304d3c322989064f1032410a0c82a0891061050438007e029) c4aZ)
 (c4aU 0x2caeac90cae866a2ee6c908a6c68424401530eca6842123d0454c3b29920848f409530eca684214844454c3b299208521109530eca842610f24454c3b2a091843c909530eca846210298454c3b2a190840a6098212030c0c82a0452038007e108) (c4aN c4aZ
 (c4aU 0x6ca068e4ca42eceb0ec6a8ac24264818094412031110a0c82a4090438007e00a) c4aZ))
 (c4aU 0xa02ec90850ec8b3062cb0ca6f052a8462640174cf02a6408a06485d33c09a90228191174cf0264a08a064254c3b2299081e9821530ec86a4207a60454c3b2192881e9809350ec8a6420795084d43b21a9081e5411350ec864a207950254c3b2a1098397121530eca48260e5c4454c3b290a18397109350eca486206d2484d43b2a11881b4911350eca864206d24254c3b292188210621530eca846208418454c3b2a19082106092030c0c82a0450438007e247) (c4aN (c4aN c4aZ
 (c4aU 0x91c3b43b2a3b0a32bb3a29a289199004d43b2909a069940552f0c8642a1a944154c3b2190a861f085841202c82a2091060854038007e069) c4aZ)
 (c4aU 0x2b23c1b2a2bb1b1ab90b44192a108a19004db3c09298252f51136d0e42680b4ad424d43b21a9085c941152f0c68a4216344454bc322990855f103530ec86a4212b42454c3b2a091857a511841220c82a0890460438007e0e8) c4aZ))
 (c4aU 0xa210ec809040c8b0ec24c46f0eac46642a681350eca62840c0c824d43b298920303205350eca82640c0480d4bc31a8a1030310952f0c6a2480c0c4154bc3228990301103530eca846207b42254c3b2a10981ed085530ec8a6420bda8254c3b2298902f6a0534f0ca86420bd9424d3c32a18902f6505821440c8291061038007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x31b8ab2b9b22b0990bc321192289a10055b3c09298268551136cf026480ba1d424d43b21a89063f41152f0c86a4219844454c3b2290985fe5118412030a0c82a0892060438007e0a9) c4aZ)
 (c4aU 0x64ec4ecac6e8aea69082cac84e82a2640152f0c6a824164d0454bc31a8a10593409530ec86a4211842454c3b219288461089530eca8462161a8454c3b2a1908586a09530eca846215d18454c3b2a1908574609821241102c8290452038007e108) c4aZ)
 (c4aU 0x130e0ca826a6cca9082c2e70e86c424864a1530ec642a80eae024d3c31892a03ab409530ec642a8112c8254c3b2190a843720334f0c624a8112c424d3c32118a8437103084c82a2094064051038007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0x298c3ba31b2a10c318a2bb121230a99004d43b2299086b1111530ec86a4218142454c3b229188694911841421202c82a2060850438007e069) c4aZ)
 (c4aU 0x2933a32bb2a2a30c33993b198a09190054c3b22990860b1038112210c0c82a4060850438007e029) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLRRLR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xbb3b22943289322b9a41a329a29099004d3c3212988649109530eca864218ea8254c3b2a19086229098114212030c0c8260451038007e069) c4aZ)
 (c4aU 0x38328b2392c21b38b0c9243b2ba1a10a91855b3c10298a4ff51156cf0406a293fd4255b43881922d03505350ec6a824139d044d43b1a8a104e740952f0ca684211844454bc3299208461109530eca8426129a4454c3b2a09184a6909530eca84620fa14454c3b2a19083e85098212030c0c82a0462038007e168) (c4aN c4aZ
 (c4aU 0x8ce2acca8c24e2ac8ea44a628664018212030c0c82a1090860454038007e00a) c4aZ))
 (c4aU 0x1abb2029bb3a29228b2b11c392290a09804d3c32290819f108534f0c8a42607c420d4c3b2a1908338c05530eca86402ce300d4c3b2a19083884c152f0c8a6240e292154bc322988138a483a4152091088861038007e0e7) (c4aN (c4aN c4aZ
 (c4aU 0x33a23ab1330a9b192b92310998a28054c3b2a1098680911a21541082c088846024a038007e029) c4aZ)
 (c4aU 0xc42f0aa90d0a82ace82708c6ae68246401530ec8a62416e50854c3b21a8905b941152f0c8a62415f44854bc321a89057d111530ec8a642102c2854c3b21a90840b091530eca6248152a4854c3b28992054a911841202c82a0460854038007e108) c4aZ))
 (c4aU 0x2a303409a1232bb9922a3b0b3a0909a9804d43b228990222c11350ec8a624088b024d43b229188250a11350ec8a64209428254bc32299082a04c1530eca84620a792454c3b2a190829e48994162108288450438007e0e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x28b3b2942a3a8b3398c239a9a109218055b3c11a88267f51136cf0246a099f5424d43b1aa10861941152f0c86a42198c4454c3b2289185fa5118412030a0c82a0890460438007e0a9) c4aZ)
 (c4aU 0xc4a30eca86ecb0ec228aea86ec86246401350ec8a624150d084d43b21a890543411530ec8a64215744854c3b21a90855d111530ec8a26410f42854c3b20a99043d091530eca428615298854c3b28921854a611841202c82a0890454038007e108) (c4aN c4aZ
 (c4aU 0xaceaccae86ace24ace8464628286401821441211102c82a4090860438007e00a) c4aZ))
 (c4aU 0x702c4cea70ca88ec22e8b0a8e68a426401530eca628410cd0254c3b298920433405530eca628410b44254c3b29892042d105530eca84260fa28254c3b2a11883e8a05530eca842610024254c3b2a11884009058212030c0c8262051038007e108) (c4aN (c4aN c4aZ
 (c4aU 0x32abc20321b8b323943212b99208929854c3b2990a066b085530eca68421ae2414d43b2a18906ba505811421203140c82a0864038007e069) c4aZ)
 (c4aU 0xa30ec8caa8c2e8cca6eea86642486401530ec8a64217ec80d4bc32299085f91038410a0c82a0891061050438007e049) c4aZ)))
 (c4aU 0xae40a8e4ce0c8a6ec8ac48b10c6e42686421350eca864207dc424d43b2a18901f7105530eca468207e28254c3b2918a01f8a05730cea86420622225cc33aa1890188885350eca68420691424d43b29a0901a4505370cea84620741224dc33aa10981d0485c032110c094062038007e147) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xb1bab329ba0ba1bb2a321aa2909190054c3b2299086671038412110a0c82a0891050438007e029) c4aZ)
 (c4aU 0xc280e6acc8aea502f228ec4eca46a82461530ec6a84214dc9054c3b29a10853722134f0c2468a1362904d3c3109a284d8a2134f0c4286a13b2504d3c30921a84ec92152f0c2486a10699054bc310a1a841a621809411103084c8250438007e108) (c4aN c4aZ
 (c4aU 0xcce868ceaac2ea4704ec8a4826246018094112031410a0c82a0464038007e00a) c4aZ))
 (c4aU 0xb04c490ecaeb068ca6306ecac64e86822401530ec68a420c5d0454c3b1a1288317409530eca86420a542454c3b2a1188295089530eca82460e028454c3b2a1098380a09530eca82460b324454c3b2a10982cc90952f0c8a2460de98454bc322909837a609805241120c8250438007e147) (c4aN (c4aN c4aZ
 (c4aU 0xc0e860ac890aace4c2e64eac42a266481811241120c8290462050838007e009) c4aZ)
 (c4aU 0xe0a8c0c4a0a8c6c26e8ec664e8c642284a1530ec84a62177d0254c3b121a88493089530eca684216124254bc329a09059c609821241110c82a1050438007e088) c4aZ))
 (c4aU 0x33a98c4a1aa3b328b92c230a91a3390921805cbb429900a275a4172ed06a40289d6885cc3399200aa6da1134f0c8246a0bde104d3c30a11a82f7821350ec8642a0af4904d43b1a10a82bd221350ec8642a0aa480cd3c32190a834b14134f0c6842a0d2c484d3c32190a8349103350ec8642a078c304d43b1a10a81e30a1530ec846a20c6a9054c3b121a8831aa21404c8290860851038007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x1b323a9ba32a923c0ab239190a2899004d3c322990868d409530ec86a4219ba8254c3b1a290860e6098412111030a0c8292050438007e069) c4aZ)
 (c4aU 0xacf0832cab0c8e2c702e484c8a646286401350ec6a24816dc814d43b2289185b520334f0c8a24615e4414d3c3228918551103530eca84260fb4214d3c32a09185b2505821440c82a4091060838007e0c8) c4aZ)
 (c4aU 0x323aa3b2a2b1b92b38ba9c43921098990054c3b2921884bd409530eca846212ec4254c3b2a19084b3103530eca864211624254c3b29a1083d26098212110c0c82a0450438007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x39b2ab9b41221b390a3231aa0a90918054bc31a920864540952f0c6a82419598254c3b29a09066e5098112411030a0c82a0492038007e069) c4aZ)
 (c4aU 0x21b3b9b232a22b09c32a329a8909190054c3b2a19086211038112210c0c82a0861050438007e029) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLRRL : E19B.Tree :=
  c4aN c4aTLRRLL (c4aU 0xf00826a60a50c80ca882eb0ca82f306ea4c264172d0e4a20683f6485cb4390a81a0fd91172d0e420a683f64254c3b192a080cf821530ec6a482033e0454c3b1aa1080cf809530eca864205144854c3b29a108145111530eca648205144254c3b2a1908143103530ec8a64203a42854c3b21a9080e9091530ec864a203a4224d43b28992010ea21350eca6248043a844d43b2990a010ea09350eca264802ea484d43b2989200ba911350eca642802ea424d43b289920140621350eca62480501844d43b2990a0140609441204c8250438007e2c6) c4aTLRRLR

set_option maxRecDepth 100000 in
private def c4aTLRRRL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xb9a2b41bb2ab90bb1a414321232899004d43b292188645109530ec68a4218ba8254c3b1a29086429098114212030c0c8264050438007e069) c4aZ)
 (c4aU 0x6ad00c4aa8e6ca8f2502e86ae8824264c156d0e42680b3dd4254c3b1a92084f540952f0ca864213cc4254bc31aa1084f1103530ec6a84212124254c3b29a0903ca5098212110c0c82a4060438007e0c8) (c4aN c4aZ
 (c4aU 0xccac70ae8e8428cae4eca84a26264018094112031410a0c82a4090438007e00a) c4aZ))
 (c4aU 0x60ca2f0e9250acca824caae6308c6e842640174cf068204adbe485d33c18a012b6f91174cf062084adbe4254c3b2a190819b821530eca6842066e0454c3b29920819b809350eca86420cc5084d43b29a108331411350eca64820cc5024d3c32a109837312134f0ca48260dcc444d3c3290a18373109530eca4862094a8854c3b2a1188252a11530eca8642094a8254c3b2921881b2921530eca846206ca4454c3b2a19081b29092030c0c8264050438007e247) (c4aN (c4aN c4aZ
 (c4aU 0x2b322babb1a1ba14328a13290a18990054bc311aa0868d409530ec8a6421a4a8254c3b1aa10862c609841221103090c8290451038007e069) c4aZ)
 (c4aU 0x28d270eac86caace624ce4e86a424a860152f0c6248a170e024d43b099228569209350ec8462a151480cd3c318922857b10934f0c8462a154c40cd3c31892283ab089404c82a2094064051038007e0c8) c4aZ))
 (c4aU 0x8ca0f086c80eca42e8a6a2f10a42824646c1530eca64820a2c4254c3b2990a028b105530cea6842083a8254c33a9a09020ea0572ed0a46820692225cbb42918a01a488536f0ca64820611424dbc32990a018450534ed0a68420741224d3b429a0901d0485c0322109094064038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xb32b9832a3b189b8ac29b3a1a90912054c3b1a9208677109350eca682418da4254c3b29a1086046098114212030c0c82a2050438007e069) c4aZ)
 (c4aU 0xc2c6f0a40a90624f10c2aea6ce86a42481530ec6a84214fc4454c3b1a920853f109530eca8246123a8454c3b2a109848ea09350ec6842a111a444d43b1a0928446909530eca824610a98454c3b2a109842a6098054212030c0c8250438007e108) (c4aN c4aZ
 (c4aU 0x68eccaca8e248acec48a4a22866401821203140c82a4090461050838007e00a) c4aZ))
 (c4aU 0x62ce8d06eaca82e4cae83104a64a826401530eca6842106d0454c3b29920841b40952f0c86a4210644454bc3219288419109530eca84620fca8454c3b2a19083f2a09530eca8462104a4454c3b2a19084129098212030c0c8264050438007e108) (c4aN (c4aN c4aZ
 (c4aU 0x2b3922b3b2a39ab30aba11b18a0911804d3c329a0906b9411530eca684218042454bc32a091869aa11821241102c8294060850438007e069) c4aZ)
 (c4aU 0xea8c864ec0ca86864eea30870a2642a4c1530ec6a428124e014d3c31298a049740552f0ca8624113a414d43b2a189046e6052111410a0c82a4050838007e088) c4aZ)))
 (c4aU 0x486aec6e32910ac864eca730eca6ca42e024281350eca684205f4444d43b29920817d109350eca642805f4414d43b29908217d103730eca864205ea445cc3b2a118817a909730eca842605ea415cc3b2a108197a903370eca864205f9844dc3b2a118817e609370eca842605f9814dc3b2a108197e603c81220a4054038007e186) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3832a322ab91b2b8a313b2a1989091a0054bc31a892066380534f0c8a426185d0154c3b2a190864e5052031210c0c82a0891061038007e069) c4aZ)
 (c4aU 0x2b3a02b2329ba32bbc0994c3129098992055b43898212d2f50936d0e42068b4b5414d43b211a884f540952f0ca846214744254bc32a190850f103530eca8624149a4254c3b1a28903f4509841221090c82a0461038007e0e8) (c4aN c4aZ
 (c4aU 0xc8d0a6aec90d0ec424ae8482a6264018114412091030a0c82a4060438007e00a) c4aZ))
 (c4aU 0x3a32b21a93c2b1c2239943b28c21a899090054c3b192a0822f821530ec6a48208be0454c3b1aa10822f809530eca86420cfd0854c3b29a10833f411530eca64820cfd024d3c32190a8392a2134f0c8462a0e4a844d3c32109a8392a0952f0c8642a070a4854bc32118a81c291152f0c8426a070a424d43b2190a8360621350ec8462a0d81844d43b2109a83606092051030c0c8250438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x3822b428329a3138a3b39b121188a192854bc32a190869f411530ec68a42194c2454c3b2a189069a611821203140c82a4090850438007e069) c4aZ)
 (c4aU 0x10a88c2eaec4c2e68c64ae46242c6a801350ec8a264140a444d43b229890502909350ec8a642140a4154bc32a099050261152f0ca862414098254bc32a1908502605a41521082c028a04c038007e0c8) c4aZ))
 (c4aU 0xec0a631288c60a8d0e6242ace46ed042a468152f0ca24680bde1054bc30a91a02f7821350ec8624a0ae4904d43b1a09282b9221350ec8642a0a9480cd3c32190a832514134f0c6842a0c94484d3c32190a8323103350ec8642a061c304d43b1a10a81870a152f0c648a20c699054bc311a28831a621404c82a0891050838007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x432823a832a13238ba1b1339918a0992854c3b29a1086891038094112210c0c82a4050438007e029) c4aZ)
 (c4aU 0xe0a6ca4ce08ca6e6290ae8e684a842264c152f0ca846216b50254c3b121a88477089530ec68a4216a28254c3b21a90859c609821241110c8294050438007e088) c4aZ)
 (c4aU 0x2ad0e8caea64c704ace270c8a664284801370ce40a62927d844dc33881922ca360552f0c8a6240ef50454c3b29a108451211530eca826410f480d4bc329a0904a911152f0ca8246129c40d4bc32289183de6118210c0c82a0890452038007e108) (c4aN (c4aN c4aZ
 (c4aU 0x8c064c0ca86c2ece68e8c46a642284a1809441221110c82a4050438007e009) c4aZ)
 (c4aU 0x6a4af068ca88ace6e2cc86ac28426401809221141090c8264050438007e009) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLRRRR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3932a2b832a1b23b89b3b210a189912854bc31a90a065380534f0ca8246181d014d43b2a099064c5052411030a0c82a1094060838007e069) c4aZ)
 (c4aU 0xe0c82ae8c0ca682ce50e2ad06e446a26481350ec6a82413e5044d43b1a8a104f9409530eca6842143c4454c3b29920850f109530eca862414328454c3b2a099050ca09530ec8a2640fd98454c3b2298903f66098412030a0c8290452038007e108) (c4aN c4aZ
 (c4aU 0x2ec0ac8ca82f0e6a86a8e68a42464c18114212030c0c82a0860451038007e00a) c4aZ))
 (c4aU 0x32ba1bb0a8232920b3b3923c118909a1a84d3c3228901a5108534f0c8a246094420d4c3b2a190833cc05530eca86402cf300d4c3b2a190836e4c1350ec8a6240db1214d43b22988136c483a4152090889061038007e0e7) (c4aN (c4aN c4aZ
 (c4aU 0xc6d084eaec8c830eea68ac64a64282401809441221111084c8250438007e009) c4aZ)
 (c4aU 0x2a339b08312a8a3a3994390a10a299b04d3c3228901cc708534f0c8a246131c20d4bc32a19085f04a134f0ca862417c9214d3c32a18815f2483a21540c089108c061038007e0a8) c4aZ))
 (c4aU 0xb9b2c32a3aa339c109bbb2a1aa13120990054c3b29a1082dd411530eca64820b750254c3b2299082db111530ec8a4620b6c4254c3b2a19082d9103530ec86a4207242454c3b2192881c9089530eca84620b5a8454c3b2a19082d6a09530eca84620b418454c3b2a19082d0609841220c8292050438007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xc88eca8cea64cea2ace64e8426a264018212091110c0c82a0450438007e009) c4aZ)
 (c4aU 0xab3a432a3b9a892bbb2a421319189a10054c3b21a908583411530ec6a84215fc4454c3b22990857d103530ec68a42100c2454c3b2a1908580a11841220c8290864050438007e0a8) (c4aN c4aZ
 (c4aU 0xcaa80ae86e284ceec84646822c64a1821411203140c82a4090860438007e00a) c4aZ))
 (c4aU 0x42a31bb11ab9a3391a3b09a9a3090a290054c3b2298903cf811350ec6a8421165044d3c321a89045d11134f0c8a246116c40d4c3b2a109844aa112410a0c8290460450838007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x392b32b932b393a09c11c2321889a1284d43b21a8906af103811441220c82a0860451038007e029) c4aZ)
 (c4aU 0x2b8b323ab2a38a98a33ab219a109118054bc32298906031038112210c0c8290460852038007e029) c4aZ)))
 (c4aU 0x38c2a32b239823293b410bb2c29c399091a054c3b20a99023b811530ec826a408ee0254c3b20992823b805350ec82a640875044d43b209a9021d409350ec8264a08750154bc329a10823911152f0ca648208e44254bc32990a0239105350eca428608da844d43b292098236a09350eca486208da8154c3b290a18234611530eca482608d18254c3b2921882346052030c0c8292054038007e1e7) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xaba12c32a38c1babb2a13a9b192099004d3c3211a8866b1038114212090c0c8290850438007e029) c4aZ)
 (c4aU 0x1a3813a32b2a20bb212b39b2092998804d3c32289184bec11350eca826413822854c3b2a11884dc891941621082a0250448838007e068) (c4aN c4aZ
 (c4aU 0xa8e28c4a8c482ac4a2426a6c6801921641082c02a088c05104a038007e00a) c4aZ))
 (c4aU 0xa2ce48b0ecf04ca8ca86ce70ce284a648220172f0ca84620e92425cbc32a10983a490572f0ca84206e9240cdc3b291a083a2609370eca46280e89814dc3b2918823a2603c81241110a2054038007e0c7) (c4aN (c4aN c4aZ
 (c4aU 0x2a43b132aa3242b98b12b1b98892190054c3b2299086a1103841220c82a0891061050438007e029) c4aZ)
 (c4aU 0xcea6acf046ca882ec8a6e64ea884226401350ec86a4217050254c3b1a128842f089530eca864215da8254c3b2a190857e909811241120c8261050438007e088) c4aZ))
 (c4aU 0xe68acc82e0ac4cae2ec4833048a426a861530eca862048242154c3b2a1890209083530ec8a6420cea2854c3b2a1890338885530eca86204ce220cd3c32a190833a4c134f0c8a6240ce1214d3c3229881338483a41520c0891061038007e107) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xbb293432ba0ba1c3b2a121b2192899004d3c321298868d103841421209090c8291050438007e029) c4aZ)
 (c4aU 0x2833a38231aac32a40c3b13b292118892184d3c3192a085d110934f0c86a24173c40d4c3b1a12883dd089530eca86421712824d43b2298905a2909841421210c8260451038007e0a8) c4aZ)
 (c4aU 0x22893c1a32bbb28aa20c3393b2318919005d33c12881a4c592174cf042a069316445cb3c190822cc9905530eca8642103e0854c3b29a10840f811350ec8a624132d084d43b21a8904cb411350eca8246114c484d43b28a118453111530eca428611f24854c3b28921847c9112030c0c82a0860454038007e168) (c4aN (c4aN c4aZ
 (c4aU 0xce82ca8ac2c862ae8a6c6a424864018212030c0c82a0891061050438007e00a) c4aZ)
 (c4aU 0x2eca4a0ca82caea4e70ca6e86426c481350ec68a2418bc80cd3c31a28906331038214110c0c82a4090860438007e049) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTLRRR : E19B.Tree :=
  c4aN c4aTLRRRL (c4aU 0xa943b123b2c44ba1a9b0bb29bc194321a090054c3b2192880d7441530ec684a2035d0854c3b1922880d7411530ec864a205ac5054c3b1a128816b121530ec648a205ac4454c3b21928815d103530eca648202943054c3b1a92080a50a1530ec64a8202942454c3b0992a0138a41530ec624a804e28854c3b190aa0138a11530ec264a802da5054c3b1892a00b6921530ec642a802da4454c3b099228132641530ec6248a04c98854c3b190a28132611805208c8250438007e266) c4aTLRRRR

set_option maxRecDepth 100000 in
private def c4aTLRR : E19B.Tree :=
  c4aN c4aTLRRL (c4aU 0xce0a722906e50a0ca908b22ca2ce8c6f0428641730cea642083fe905cc339a90820ffa21730ce64a2083fe845cc33990a02903a0934f0c8426a0326104d3c31209a80c982134f0c4286a0326044d43b2990a00b7241350ec6a42802dc884d43b1928a00b7211350ec8642a02cc80cd3c32990a010d14134f0c6a4280434484d3c31928a010d11134f0c8642a042c40cd43b2990a00750c1350ec6a42801d4284d43b1928a0075091530ec6a84203629054c3b29a1080d8a21530eca864203628454c3b1aa1080ec641530eca684203b18854c3b2a19080ec611404c8290450838007e306) c4aTLRRR

set_option maxRecDepth 100000 in
private def c4aTLR : E19B.Tree :=
  c4aN c4aTLRL (c4aU 0x82712c8a46f0326eca4930ecb0eca48ca42e0426152f0ca864201744854bc329a10805d11152f0ca648201744254bc32990a005d10552f0ca6420817440dcc3b2a190805ca21730eca68420172845cc3b29920805ca09730eca64280172815cc3b29908205ca03370eca86420169884dc3b29a10805a611370eca64820169824dc3b2990a005a605370eca6420816980d5bc32a190805a52156f0ca684201694455bc329920805a50956f0ca642801694155bc329908205a503c8124094038007e285) c4aTLRR

set_option maxRecDepth 100000 in
private def c4aTL : E19B.Tree :=
  c4aN c4aTLL (c4aU 0xa82ec512470eca90926ecb262ea8ed124a86240174ed084206a156905d3b412081a855a2174ed042806a156845d3b410821a855a0972d0ea42068166505cb4392881a05992172d0e42a068166445cb4390829a059909530ec4a86200361054c3b29218800d821530eca846200360454c3b2a190800d809570ce86420a15d9055c339a1082857621570ce64820a15d8455c33990a02857609530eca864200651054c3b229908019421530ec86a4200650454c3b219288019409530eca864200f49054c3b22990803d221530ec86a4200f48454c3b21928803d209530eca864200c480d4c3b2a1908049141530ec8a64201244854c3b21a908049111530ec864a201244254c3b2a190803710334f0c4a8620132904d3c329218804ca2134f0ca84620132844d3c32a190804ca09350ec4a8620042504d43b292188010921350eca84620042444d43b2a190801090952f0c4a86200999054bc329218802662152f0ca846200998454bc32a1908026609084c8250438007e545) c4aTLR

set_option maxRecDepth 100000 in
private def c4aTRLLLL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x298b12a332a3b28a30ba39aba109990054c3b29a090637411530eca682418d44454c3b2a189061ca118212030c0c8290462050838007e069) c4aZ)
 (c4aU 0xea8d006ca0ca86e8a6702e4ea48426284c156cf062480b305424d43b1229884d740952f0ca864213544254bc31aa1084d3103530ec6a84213328254c3b29a0903c25098212110c0c8294060438007e0c8) (c4aN c4aZ
 (c4aU 0xe2c8aeca862ae2c86ac868a42446018112411030a0c8294060850438007e00a) c4aZ))
 (c4aU 0x1bb03ab219432a2312a0a9b1b93092188054bc32a0990274c1152f0ca862409d3024d43b22899020a911350ec8a624082a424d3c32a19082828a152f0ca826409f22454bc32a189027c889a4152108260248438007e0e7) (c4aN (c4aN c4aZ
 (c4aU 0x231ab313aa3a89b2a132110aa1898054c3b2a1908678605a21541082c029088904a038007e029) c4aZ)
 (c4aU 0xe2acc86e0ca824ecea830b0c484682a46134f0c8a624174c444d3c32289905d3109530ec68a4212d42454c3b1a12884b5089350ec8a4621522444d43b229908548909530eca846217198454c3b2a19085c6609841421202c82a0450438007e108) c4aZ))
 (c4aU 0x80ea2730cc6eb0a8d0a28682ceec864244601730cea60428946905cc339a810a251a21530eca624806461054c3b1a8920191821350eca6248074d104d43b1a89201d3421530eca642808f49054c3b1a90a023d221530ec8642a08d480d4bc32990a025514152f0c6a42809544854bc32190a8253103530ec8a642073a9054c3b2a19081cea21084c8291060850438007e1c7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xe6ad0ea0a6c8ec8d0e2464ce4282684a136d0e24680b9b54254bc32299086531038412110a0c82a0891060438007e049) c4aZ)
 (c4aU 0x3a400bb1aa93320ab1a9293b109a1a0054c3b2a09904b6c11530eca862412db024d43b2a19084e28c1530eca8264137a2454c3b2a18904de889a215410829026044a038007e0a8) (c4aN c4aZ
 (c4aU 0x6acac4c8c2ac84ac464288626a01a21541082c049088906024a038007e00a) c4aZ))
 (c4aU 0x84f06a8ce50ca8630ca70ecaeac6240264281530eca86420e898254c3b2a18903a2605530eca86204e8980dcbc329a1083a250972f0ca68240e89415cbc329a0813a2503c81221140a4091038007e0c7) (c4aN (c4aN c4aZ
 (c4aU 0xa343aab39a3093b2a34391918a1a90054c3b2291886a5103841220c82a1090864050438007e029) c4aZ)
 (c4aU 0x4ceaac906b0e8e2ac68ceec86a6822440134f0c68a42176d0254c3b1a1288523089530eca862416224254bc322989057e609811241120c82a0451038007e088) c4aZ)))
 (c4aU 0x31842a3b82a1b01baa21934130ba3931a108c2854c3b1aa1080cf441530eca6842033d0854c3b2a19080cf411530ec6a84205c45054c3b29a108171121530eca864205c44454c3b2a1908159103530ec6a84201e43054c3b29a1080790a1530eca864201e42454c3b0992a0114a41530ec624a804528854c3b190aa0114a11530ec264a802fa5054c3b1892a00be921530ec642a802fa4454c3b0992a0110641530ec624a804418854c3b190aa0110611809204c8250438007e266) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x380b2b202b1a19388ba2a2939218a99304d43b21a890643411530ec8a642195c4454c3b2298905fc6118412030a0c82a2090850438007e069) c4aZ)
 (c4aU 0x60ecad0ea8b084cc2e86e50ac868242460152f0c682a4146e0254bc31a092851b80534f0c862a413ad024d3c32189284eb405530eca864214524254c3b2a1890514905350eca84621441424d43b2a10985105052031210c0c82a1064038007e108) (c4aN c4aZ
 (c4aU 0x4cc8eaca8a8c628ea4c662a82464018112411030a0c82a0460852038007e00a) c4aZ))
 (c4aU 0xca86f0cb0ae468c6a4d0e2488e4c6422860156d0e46802ad554455b4391820ab5550956d0e4620a8d3d414d43b21a9082fb411350ec864a20bed0254bc31aa09039111152f0c6a2840e444254bc322990838f103530ec68a420cbc2454c3b1a128832f089530eca82640d098454c3b2a1890342609530eca82640b594454c3b2a18902d6509841220c82a0492038007e1c7) (c4aN (c4aN c4aZ
 (c4aU 0xc60ace410a8ca30eec6a4e6c8642a2481805441211121088c8250438007e009) c4aZ)
 (c4aU 0xace8a6c500ca930624ce708ec6682424a1530eca6842141e024d3c3212898492a09350ec86a2411da424d3c31218a85e4609441205121090c8250438007e088) c4aZ))
 (c4aU 0x2029b13c4b1bc2aa320b3b9a2932a3889190054bc32989202d184152f0c6a2480b46084d3c32989202e544134f0c6a2480b95084d43b2099282e3241350ec2864a0b8c8854bc32189282e120352f0c8624a07043054bc31a09281c10a1350ec48a620b7a504d43b2129882de921104c82a0461050838007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x32a23b11b193aaa30bb29091a9a0804d3c32a11886848a1a41521082c0491061048838007e029) c4aZ)
 (c4aU 0x80d02e4ecaeca86c282a8ce8a64a626440152f0c8a4261616014d3c322909856b405530eca6428113c214d43b2a0990590505241120c82a1094060838007e088) c4aZ)
 (c4aU 0x42a1b3b2b919b2993a8b39b1aa090a210054c3b2299083b9811350ec68a4211c5044d3c32a189046f11134f0ca824611b440d4c3b2a1908464a112410a0c8294060850438007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0xc6ca0864ce8e2cce70e8c468a42264a1809441221110c82a4090438007e009) c4aZ)
 (c4aU 0xb39a3ab32a13b0b22bc29912a09990054c3b2a091860d40552f0c8624a182c4154c3b2a19085fea058212030c0c8294061050838007e069) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRLLLR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x39b29c3b2329233b228c11b3920a899004d43b2992086471038094112210c0c8264050438007e029) c4aZ)
 (c4aU 0x2ace0ca88ceae82c50ec724c6e648246a1350ec68a2413d4814d43b29a1084ed20334f0c68a2413ec414d3c329a1084f9103530eca86420f12414d43b29a0903fa5058214110c0c82a0864038007e0c8) (c4aN c4aZ
 (c4aU 0xcee6c8ca88ac28ca68eca2642464018112211030c0c82a0861050438007e00a) c4aZ))
 (c4aU 0x382b1a432129c4b2a12ba1c38b2a3189099005cb3c11a80a36d91172cf0460a28db64254c3b22990819d811530ec8a4620676024d43b229908333411350ec8a4620ccd024d3c322989037d11134f0c8a2640df4424d43b229098379103530eca846209528454c3b2a1908254a09530eca846206e24454c3b2a19081b89092410a0c8262050438007e1a7) (c4aN (c4aN c4aZ
 (c4aU 0x2b2b23aa1b39bb0ba1b321a9a09091004d3c31a2908675409530eca862419524254bc32a18906386098112031210c0c82a0451038007e069) c4aZ)
 (c4aU 0xca0ca8e0cb068502c88c2e2e470264846a152cf0a462817822154c3b2a10983d660552f0ca824610194154c33aa09183e0485c032091110c0a2094038007e088) c4aZ))
 (c4aU 0x2a33a2b413bc21ac9c10b1b24329a189090055c33892182a99611570ce24680aa658254c3b1a2908297411530ec684a20a5d0254c3b1a2908295211530ec684a20a548254c3b2a190829320352f0ca824609228454bc32a1098248a0952f0ca824608b24454bc32a109822c90952f0ca824606b18454bc32a10981ac6098051210c0c8250438007e1a7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xca80ceaac88ac4a82cc8a426626401941621082a0488850849038007e009) c4aZ)
 (c4aU 0x8ea0aec684ac82cae68c4ca442626801530eca846213bb0454c3b2a19084eec09530eca862412924454c3b2a09904a4909a215410828846044a038007e088) (c4aN c4aZ
 (c4aU 0x4ec8ac8ca8ecc266ec8a62a2486401821241102c82a0891061050438007e00a) c4aZ))
 (c4aU 0x2b23ab4239b9abb219398c32129098920054c3b129a0842540952f0c684a2107c4254c3b229908419103530eca864210428254c3b2a19083f89098112210c0c8260454038007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0xcea4a90cca862ce8acae486682244601811221140c8290460852038007e009) c4aZ)
 (c4aU 0x82cc4aac6ac6264c8ac2464a28801891641108d20a0848438007e008) c4aZ)))
 (c4aU 0xec26b04a70ecca908a2d0862eaec6842640134f0ca862406bd044d3c32a09901af409530ec6a84206b48454c3b1a92081ad209530ec8a42606ac80d4bc31aa1081a911152f0c6a48206a44254bc32290981a7103530eca846206328454c3b2a190818ca09530eca846206524454c3b2a19081949098410a0c8264050438007e187) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x1b12bb321ab9ba2c320a9ba20a90990054bc311aa08665409530eca8642197a8254bc32a18906246098112211030c0c8290451038007e069) c4aZ)
 (c4aU 0xc082e0ca8b04e8ec42c2e70a6d06a42468156cf040a6292bd4455b3c101a8a4af509350ec8a6421365044d43b2291884d940952f0ca684214c44454bc3299208531109530eca862414928454c3b2a0990524a09530ec8a26410494454c3b2298904125098412030a0c8290462038007e148) (c4aN c4aZ
 (c4aU 0xe2caa8e6c24ce2ac4c86468a286401821241103090c82a1090850438007e00a) c4aZ))
 (c4aU 0x3831a2ca329423b29bb12a98bc1baa09099005d34390a182a7b91174d0e42680a9ee4254c3b1aa1081eb811530ec6a48207ae024d43b1aa1081e7411350ec6a482079d024d43b21a89039f111350ec862a40e7c424d3c3229098397103350eca846206ea444d43b2a19081ba909530eca846208498454c3b2a19082126092410a0c82a0450438007e1a7) (c4aN (c4aN c4aZ
 (c4aU 0x2142b3c39bb2a32ab8b39aa09892190054c3b2990a06a1805350eca26481aa5014d3c321892864f085241102c82a1092062050838007e069) c4aZ)
 (c4aU 0x6aceca8cb2e904a86e2e4c8c6a2842460152f0ca8264178e0254bc32a09185e380534f0ca82640f65024d3c32a09183d9405530eca864210e98254c3b2a189043a60552f0ca864211994254bc32a18904665052411030a0c82a1094038007e108) c4aZ))
 (c4aU 0x8ca0ca808ecb046e82d026cec825024664a1530eca84620c844254c3b2a1098321105730cea48620c82225cc33a92098320885530eca864207e18254c3b2a18901f8605530eca846206594254c3b2a1098196505730cea48620659225cc33a92098196485c032110c0a2094038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x1ab022b1322b20b212b1190a189a8054c3b2a1908680c05a215410829088906024a038007e029) c4aZ)
 (c4aU 0xa0c4f02ce690ca882ae2ace64a868244601530eca8642166e0854c3b29a10859b811350ec8a64216bd084d43b21a9085af41134f0ca824611b4284d3c328a11846d091530eca6842158a8854c3b2a1908562a11241102c8294060850438007e108) c4aZ)
 (c4aU 0x18233ac3aca432a23b409b2b1aa090919005cb3c09281a4a191172d0e64208b2964154c3b2a18903b7811350ec86a241205044d43b22989044f111350ec8a24610ec40cd43b2289184649112210c0c82a0860452038007e0e8) (c4aN (c4aN c4aZ
 (c4aU 0xc8ca46d308ae2e8cac2e28ea2a4668401c03241111084a2094088838007e009) c4aZ)
 (c4aU 0xac10e8e08ca706caeca88a6e28644c421c03209141084a208c051038007e009) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRLLL : E19B.Tree :=
  c4aN c4aTRLLLL (c4aU 0x43381a0ca811ab032a0c3a9a8b24231ab90a1905cb3c29900a09394172cf06a402824e485cb3c19280a09391152f0c8426a032e1054bc31209a80cb82152f0c4286a032e044d43b2190a8129241350ec6842a04a4884d43b1920a8129211350ec8642a049c80cd3c32190a812514134f0c6842a0494484d3c31920a812511134f0c8642a048c40cd3c32190a80670c134f0c6842a019c284d3c31920a8067091530ec6a842036a5054c3b29a1080da921530eca8642036a4454bc31aa1080ea64152f0ca684203a98854bc32a19080ea611404c82a0850838007e2e6) c4aTRLLLR

set_option maxRecDepth 100000 in
private def c4aTRLLRL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3293c2a332a322b89aa193398a09190054c3b2298906411038112210c0c82a0860454038007e029) c4aZ)
 (c4aU 0x4232b8b299432a40b390ac239a990a11805d33c1298824df92174cf046a20937e445cb3c0992824e3909530eca86420f460854c3b29a1083d1811350ec8a64212ad084d43b21a9084ab411350eca8246116c484d43b28a11845b111350eca426810da484d43b2891a04369112030c0c82a0460850438007e168) (c4aN c4aZ
 (c4aU 0x2ecc6aecac42a6e90ea4848a62864018214112030c0c82a4060850438007e00a) c4aZ))
 (c4aU 0x4281b3a38321a9b2b2a44138b22b93108921854c3b29a1082fb411530eca64820bed0254bc31aa09036511152f0c6a2840d944254bc322990835f103530ec68a42062c2454c3b1a128818b089530eca82640c628454c3b2a1890318a09530eca82640b3a4454c3b2a18902ce909841220c8260452038007e167) (c4aN (c4aN c4aZ
 (c4aU 0x1bb2b23b43aa2b0a39aa1ab20909910054bc31a90a066f80534f0c8a42618b5014d3c32a09186505052031210c0c82a4091060838007e069) c4aZ)
 (c4aU 0xac0e68acce8a304ea8ad04ce8a46822461530ec8a642141c304d3c30921a85dea4134f0c2846a16b2504d3c30921a85d0641809421205110c8250438007e088) c4aZ))
 (c4aU 0xec2aa0e68cca8e84312e2b0c84eca4682461530ec8a64209e49054c3b2a1908279221530eca864209dc80d4c3b1aa108273141530eca684209cc4854c3b2a190826b10334f0c4286a081a904d3c30921a8206a2152f0c4268a08825054bc3091a28220921350ec4268a0689904d43b091a281a2621809411084c8250438007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3ab02ba02a31bb0ab3a2a2b39a090911854c3b11aa08673409530ec8a642194a4254bc31a28906006098412031110a0c82a1050438007e069) c4aZ)
 (c4aU 0x22b30298bb132b8c11abb8b1109a1aa054c3b2a09904a2911530eca8624128a4254bc32299085028c1530eca826413fa2454c3b2a18904fe889a21541082c026044a038007e0a8) (c4aN c4aZ
 (c4aU 0xe8a8c0ca6826e4ecaae4c4c262a6481841203121090c82a0890451038007e00a) c4aZ))
 (c4aU 0xae42d08caec8af062ca2c84ca66824460134f0c6a8420fed0454c3b1aa0903f9211530ec8a6240fdc80d4bc31aa0903f511152f0c8a6240fcc40d4c3b2a18903f0a118410a0c8290460852038007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0xa04ec70e8cc8aa2cca8cea68822644601241120c82a1090860454038007e009) c4aZ)
 (c4aU 0xc8e4cae86a50ca6506e2ce48a662a28401530eca842617450154c3b2a10985e508552f0c6a84216a18154c3b229908584505811221140c82a4090838007e088) c4aZ)))
 (c4aU 0xa08e6c08b04ee0ca86c6a9108c4eed0a624642134d0ea864201c4444d343aa118807110934d0ea842601c44154b3c2a190806b09152cf0a846201ac2254b3c2a109806b085750cea864201c2845d433aa1188070a09750cea842601c2815cbb42a190806a89172ed0a846201aa225cbb42a109806a885570eca684202698455c3b29920809a609570eca64280269814dbc329a10809a51136f0ca64820269424dbc32990a009a505c032409404a038007e246) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x39b2b29a3b2ab238a2b1aa3a0909190054c3b2a190865f1038112210c0c82a0890451038007e029) c4aZ)
 (c4aU 0x32282b9b132a213298ab3b21091a188054c3b2a099048ac1134f0ca82641292284d43b2298904a0891a4152108290460848438007e068) (c4aN c4aZ
 (c4aU 0xc106ee8ac8aa8ce28a4c62a826446012211030c0c82a1090860454038007e00a) c4aZ))
 (c4aU 0x2830943b43a1bb2a1a0ab1a8bab9921a0910054c3b229908369821530ec86a420da60454c3b21928836980934f0c8a6420d75084d3c321a90835d41134f0c864a20d750254c3b2a10983930a1530eca48260e4c2454c3b290a1839308934f0ca28640ab2484d3c32a09902ac91134f0ca86240ab24254bc328a1902e062152f0ca82640b818454bc32a18902e0609203140c82a4050438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x3a8c32b23ab393089ab4311a192091a004d3c32298906ab111530ec86a42188c244d43b229098698a11821441202c8290860452038007e069) c4aZ)
 (c4aU 0xca8cae6500ca8c630ee87104ec642824a1530ec864a214e60454c3b21a90853980934f0ca6248133a844d3c32990a04cea09350eca824613c2444d43b2a10984f090934f0c6a24817b1844d3c31a90a05ec609441203121084c8250438007e108) c4aZ))
 (c4aU 0x230ba0392c429b31ba8c9cc0c3b1a9928a1054c3b229908313221530ec86a420c4c8454c3b219288313209530ec8a6420a3c2854c3b21a90828f091530ec864a20a3c224d3c3289920308a2134f0ca62480c22844d3c32990a0308a0934f0c8642a0bf2484d3c32118a82fc91134f0c8426a0bf24254bc32099282ee62152f0c8624a0bb98454bc32190a82ee609805441102c8250438007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xb2b39823ab8b123b0c432911aa0a1184d3c3122988689109350ec86a4218324254c3b22989063e609821441203090c82a0451038007e069) c4aZ)
 (c4aU 0x4301ba28232a2b293b38ac33a919089992054c3b29a108597411530ec68a4216744454c3b22990859b103530ec68a420ee42454c3b2a11885a4a11841220c8292060850438007e0a8) c4aZ)
 (c4aU 0x8caaec8c090a702eaae2c2e6d02644648152d0ea26840ffc215cc3b2a19083b0885750eca286410218154bc32a11883b4505c03221110a089404c038007e088) (c4aN (c4aN c4aZ
 (c4aU 0xcb080cae86cae84e30eca48642824a61809411221140c82a4090438007e009) c4aZ)
 (c4aU 0xabb2b932b20ab9bb2411ab9920a190054c3b2a190861941152f0c86a24185c4454c3b2a10985f89118212030c0c82a0460850438007e069) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRLLRR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x31831a3932a1340c1a39b23aa09099284d3c321928864b1038094112210c0c8260450838007e029) c4aZ)
 (c4aU 0xeacc10a6806ca8e502886ce4c6e462824a1530eca8642141d1054c3b0a9a10496a41530ec2a68411e25054bc309a1283da6418092051110a0c8250438007e088) (c4aN c4aZ
 (c4aU 0xecca8eca88ac6e2ae468628a2464018112411030a0c82a0862050438007e00a) c4aZ))
 (c4aU 0x283a30c234c11bb2a28bb18aa42a1311899005d33c1a0812b8992174cf062804ae26445d33c188212b8990972cf064208ae364154c3b2a190819f821530eca6842067e0454c3b29920819f809350eca86420cd5084d43b29a108335411350eca64820cd5024d3c32a109837912134f0ca48260de4444d3c3290a18379109530eca486207ea8854c3b2a11881faa11530eca864207ea8254c3b292188234921530eca846208d24454c3b2a19082349092030c0c8260454038007e267) (c4aN (c4aN c4aZ
 (c4aU 0x2b2a3b31ba2a293bb18b2b910a1899004d3c321a90868b409530ec8a6241a4a4254c3b1aa108640609841221103090c82a0451038007e069) c4aZ)
 (c4aU 0xe028cca0ac8650c4e30e82caec86a42846156cf064802b79d4455b3c19020ade7509350eca8642106d044d43b2a118841b40952f0c86a4217ac4454bc32192885eb109530ec8a26412098454c3b229890482609530ec8a26411014454c3b2298904405098212030c0c82a4090438007e148) c4aZ))
 (c4aU 0xec6490a6e8c0c8a4ceb230e644c702a2468174d0e42086aa7e425d3439081a2a9f905530ec862a4096e0254c3b21892825b80536d0e20864aa0d4455b43900a1aa7d50956d0e40268a9f5414d43b1a8a1021b409350ec6a248086d0154c3b1a9208243109530ec6a428090c4154c3b229908239103350eca84260a22424d43b2a1188288905530eca842609514254c3b2a11882545052410a0c82a1062038007e207) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x31a829332ba30ba3113398922198a84d43b2a189067e8a1941621082c04a1050248838007e029) c4aZ)
 (c4aU 0x8ed230a4ce6ecaa82ca2ca864e6248640152f0c864a215160254bc32190a854580534f0c846a2154d024d3c32118a8553405530ec864a215848254c3b2190a856120534f0c846a210dc224d3c32118a8437085102c82a2094064051038007e108) (c4aN c4aZ
 (c4aU 0xa6ca068ce426acee6c4a84c2264a81841421203110c82a0890464038007e00a) c4aZ))
 (c4aU 0xc68ed06aa508ecc2b062ec26c90284a4601530eca6428109a4154c33a989203fc885350eca64281019414d433a989203ee485c032091110c0a2064038007e088) (c4aN (c4aN c4aZ
 (c4aU 0x8caeaeace68ec248ac6ace4462286401821211140c82a0890451038007e009) c4aZ)
 (c4aU 0xcaec8a86b0ceac2e2eca82ac248664401c03209141084a209104c038007e009) c4aZ)))
 (c4aU 0xea4ce0ca860a8c6eca9108ca66f04c268442152f0ca846207dc4254bc32a10981f7105730eca8462083a825cc3b2a109820ea05530cea486206122254c33a9209818488534f0ca84620621424d3c32a109818850536ed0a46820731224dbb42918a01cc485c032110c092064038007e147) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3828b228329a1893bb0a23931218b192854c3b2299086691038412110a0c82a0890451038007e029) c4aZ)
 (c4aU 0x8e0e6ca86c8eae430ca6d050ce4a262481530eca864214ed1054c3b09a290534a41530ec268a414725054bc30a291841e641809221111084c8250438007e088) (c4aN c4aZ
 (c4aU 0x6ecaae68c28e6ca86a8c8c24246401841203121090c82a0891050438007e00a) c4aZ))
 (c4aU 0xe0ac80e86acac8704f02c6ad0e4c6a4622481530ec8a6420c451054c3b2a1908311421530ec8a64208c43054c3b2a19082310a1530ec248a60d8a9054c3b10a298362a21530ec248a60ba25054c3b10a2982e892152f0c4286a0d919054bc30921a8364621809205110c8250438007e147) (c4aN (c4aN c4aZ
 (c4aU 0x31baaba331bb11ba8b1ba9210a09a1004d3c31aa1086b3411530eca6842185c2454c3b2a11886a0a11821241102c8290860850438007e069) c4aZ)
 (c4aU 0x6ce8a906ceca8c86ee42c90e4a42a2460134f0c8a62416f5044d3c32289905bd40952f0c86a4210b42454bc321928842d089530eca826415528454c3b2a1890554a09530eca826415d24454c3b2a1890574909821241102c8260452038007e108) c4aZ))
 (c4aU 0xa06c4f092086cea8cec30acae64eb0224468172ed0a60428a7e905cbb41a810a29fa21730ce64082aa868254bc329892031984152f0c6a2480c66084d3c329892034344134f0c6a2480d0d084d3c32091a82c124134f0c2846a0b048854bc32190a82ad20352f0ca642807843054bc31a90a01e10a1530eca86420b7a9054c3b2299082dea21104c8291060450838007e1c7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3b0312ab9a31438a2a39a2ba1890993054bc3192a0868f409530eca864219c28254bc31aa09060a609841203121090c8291050438007e069) c4aZ)
 (c4aU 0x3a3283229bb2932baba0c42b121188a1184d43b2a11885c110934f0ca862416fc40d4c3b121a88435089530ec68a4216da8254c3b21a908582909841411220c8264050438007e0a8) c4aZ)
 (c4aU 0x22b022b13a9b391ab0aa3b290919a08054c3b2a09904c0c1134f0ca824613122854bc32290984c2891a4152108290860848438007e068) (c4aN (c4aN c4aZ
 (c4aU 0xec6a82cc4a48ec26aac4242a688601530eca86205a1c2154c3b2a1890687083921640c08a108c05104a038007e049) c4aZ)
 (c4aU 0x2a50e8eaca8ea6c82ce4ea66c2844601530ec8a64218ac80d4bc32291886291038410a0c82a1090860452038007e049) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRLLR : E19B.Tree :=
  c4aN c4aTRLLRL (c4aU 0xa2ec50470eca8d3086a70e2cae9048ac86240172d0e84206a4b6505cb4392081a92d92172d0e42806a4b6445cb4390821a92d909530ec4a86202361054c3b29218808d821530eca846202360454c3b2a190808d809530eca864203dd1054c3b2299080f7421530ec86a4203dd0454c3b2192880f7409530eca8642055c5054c3b229908157121530ec86a42055c4454c3b219288157109530ec2864a05329054c3b20992814ca21530ec8624a05328454c3b2190a814ca09530ec8642a01ea5054c3b1a10a807a921530ec6482a01ea4454c3b190a2807a909530ec2864a04c19054c3b209928130621530ec8624a04c18454c3b2190a8130609203084c8250438007e386) c4aTRLLRR

set_option maxRecDepth 100000 in
private def c4aTRLL : E19B.Tree :=
  c4aN c4aTRLLL (c4aU 0x3b280a1c4832921a4ba940bcb28b39b2c9099205cc33a99082095a41730ce6a4208256885cc33992882095a11730ce64280a25e8254c3b2990a0073841530ec6a42801ce0854c3b1928a0073811570ce86402a2ad9055c339a100a8ab621570ce64802a2ad844d43b2990a0085441350ec6a4280215084d43b1928a0085411350eca426801f4904d43b1289a007d221350ec42a6801f4844d43b190a2807b20334f0ca426802c4504d3c31289a00b112134f0c42a6802c4444d3c3190a280af103350ec4a8620202904d43b292188080a21350eca84620202844d43b299208098641350ec6a4820261884d43b192a08098611084c8290450838007e366) c4aTRLLR

set_option maxRecDepth 100000 in
private def c4aTRLRLL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xcae40c6a0ca8e2c2c8f0e6242864864a1c03211140a088c060452038007e009) c4aZ)
 (c4aU 0xc8a8c2eea4c6ac2c6850a2c44266a80134f0ca8264131a284d3c32299084c0889530ec8a26413193054c3b2a19084c0489a41521082c0491061038007e088) (c4aN c4aZ
 (c4aU 0x2ce8aecca4ec2ec908ea448a62664018214112030c0c8291060450838007e00a) c4aZ))
 (c4aU 0xca8470f26a4ec8eb0c28ed046a4ce228460172ed0a640289f6905cbb41a900a27da21730ce64802a9fe8454bc32990a032584152f0c6a4280c96084d3c32990a034b44134f0c6a4280d2d084d3c32091a82c924134f0c2846a0b248854bc32190a82b320352f0c8642a084c3054bc31a10a82130a1530ec846a20b129054c3b121a882c4a21104c8290860851038007e1c7) (c4aN (c4aN c4aZ
 (c4aU 0x39b22a302329bab33989b2b8a909912054bc31a10a8671805350ec8a24618c5014d3c32a091865c5052211030c0c82a4091060838007e069) c4aZ)
 (c4aU 0x80c2e06ea0ca82e4cec2b0ae4c846a28461530ec6a82417644454c3b1a8a105d9109530ec68a42126c2454c3b1a128849b089350eca82641562444d43b2a1890558909530eca846217298454c3b2a19085ca609841421202c82a2050438007e108) c4aZ))
 (c4aU 0x2ecac6a8f0a870c6e5092ca2f048a486240156ed0a642089b59055bb41a908226d62156ed064a2089b58454c3b1aa10826b441530eca684209ad0854c3b2a190826b411530ec6a84209a49054c3b29a108269221530eca864209a48454bc30992a0260a4152f0c624a809828854bc3190aa0260a1152f0c264a809625054bc31892a025892152f0c642a809624454bc309922819a64152f0c6248a06698854bc3190a2819a611809103084c8250438007e247) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xb2bab32a398a3abb2a33a1a1909190054c3b22990866f103841221090c82a0891050438007e029) c4aZ)
 (c4aU 0x30192a42a1c3ab22b2340a39b128b8919005cb3c10298a4dd91172d0e20684b37e4254c3b2299083cb811350ec86a42149d044d43b229908517111350ec8a264142c40cd43b2a099044c9112410a0c82a2060850438007e0e8) (c4aN c4aZ
 (c4aU 0xcce8acea84a8e2ae684c64628a264018094212111030c0c82a4050438007e00a) c4aZ))
 (c4aU 0xec4ca8ee0c8a6aec8ca910e4a626864421530eca68420f5c815cc3b2a11883ac88556f0ca86240ed1415cb3c2a10983a8485c031090c0a1094062038007e088) (c4aN (c4aN c4aZ
 (c4aU 0xcae4caca6e88a2ee8a84e6a862246401811241120c82a0890451038007e009) c4aZ)
 (c4aU 0x8aec60ce84aea62cca84ec4a42628601530ec8a46033142154c3b2291884c5083530eca864217cb0154c3b2a1900df2c03a415209108886104c038007e088) c4aZ)))
 (c4aU 0x43c93211c3b2a4aa1bb2a18c32a3a13c0989005cbb412881a147a2172ed042a06851e845cbb410829a147a09530ec64a82022e0854c3b1a920808b811530ec6a842022e0255bb40a190290162156ed026840a4058455bb4099202901609530ec8a64203d50854c3b21a9080f5411530ec864a203d50254c3b22990816d221530ec86a4205b48454c3b21928816d209530eca8642055c80cd3c3289920164a2134f0ca62480592844d3c32990a0164a0952f0ca642802c24854bc32918a00b091152f0ca426802c24254bc328992012062152f0ca624804818454bc32990a0120609141084c8250438007e326) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x2b293b3229bb9c0a2a32312a109899004d3c321298865b409530eca864219528254bc32a18906206098112031210c0c8290451038007e069) c4aZ)
 (c4aU 0xcae80ca86e4ca64ce8f230ce68624248a156cf062084b27d424d43b2a190849d40952f0ca8462148c4254bc32a1908521103530eca864212a28254c3b2a18904025098112210c0c8290461038007e0c8) (c4aN c4aZ
 (c4aU 0xccac084e6e490e28c8c6e8a264264a18094412111030a0c82a4090438007e00a) c4aZ))
 (c4aU 0x22c1b0132b42a1a98ba9b923b2909218804d43b2288192a1089350ec8a2604a84214d43b2289902a1083530eca86420d3b0254c3b2a189034ec05530eca86204d3b00cd43b2a190836e509350eca86240db9414d43b2a188136e503921640a108c049038007e127) (c4aN (c4aN c4aZ
 (c4aU 0x3828b03229bb893328c2931b92189a9204d3c31a28906a7111530ec86a4218542454c3b2a1098696a11841421202c8290460450838007e069) c4aZ)
 (c4aU 0x2b0a3c32a439ab28b930c29b92118a190055b3c12988252d52156cf046a2094b5444db3c099282529509350ec8a642171d084d43b21a9085c741152f0c8a642162c4854bc321a90858b111530eca864212ac2854c3b29a1084ab091530eca426815494854c3b2891a0552511841202c82a0890460438007e168) c4aZ))
 (c4aU 0xcf02a8ae8c0ca62ceb282e50d0a486424861350eca84620bfc824d43b2a10982ff205350eca86420bf480cd3c32a11882c310934f0ca84260b0c414d3c32a19082af103350eca84620854224d43b2a1098215085530eca86420be24254c3b2a18902f8905350eca84620ba9424d43b2a10982ea505841420c82a1064038007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xa8c0c62a4cc6a4c28ac424268a6801530eca86241a1b0254c3b2a1908686c05921641082a108c05104a038007e049) c4aZ)
 (c4aU 0xc09064ea4e8eca66ca4c306ec4a2a28640152f0c8a2461636014d3c3228918573405530eca84261174214d43b22989058e505241120c82a0891061038007e088) c4aZ)
 (c4aU 0xb2bb2a3ab2398b91c3b2a293a1218990054c3b29920847b409530eca846211dc4254c3b2a1908473103530ec8a64211aa8254c3b29a1083b86098212110c0c8291050438007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x2823b0232b2aba3918c22b991188992304d43b1a28906a7103841421210c82a0460850438007e029) c4aZ)
 (c4aU 0xbb12b23b2a238bb21c391a9aa09190054c3b2a109861140552f0c8624a183c4154c3b2a19085fc9058212030c0c82a4061050838007e069) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRLRLR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3aab439a32a213389ba923390a1899004d43b21a908649409530eca864218828254c3b2a19086389098112211030c0c8261050438007e069) c4aZ)
 (c4aU 0xac8e0ca80ca4e6ecaeca8f0865226446821530eca46820f1c215cc3b2a19083fc885570eca42681391414d43b2a10983e2485c03211120a0894064038007e088) (c4aN c4aZ
 (c4aU 0xc6e2caca824ca82ee4a64a828664018212030c0c82a1090864050438007e00a) c4aZ))
 (c4aU 0x33822c1832a029b931baa28b43a31a9089a104db3c09298225f51136cf0246a0897d424d43b1a2908303411350ec684a20c0d0254bc321a90838711152f0c864a20e1c4254bc32a1908383103530ec86a42079c2454c3b2192881e7089530eca84620d2a8454c3b2a190834aa09530eca82640ae14454c3b2a18902b8509841220c8290460438007e1a7) (c4aN (c4aN c4aZ
 (c4aU 0xa8eac2e4cce684c6a224c426688a01530eca846219f28454c3b2a190867ca09941621082c048a05024c038007e049) c4aZ)
 (c4aU 0x1a133c341a322ab2438a2b931aa889190054c3b1a29085b7411530ec6a84215dc4454c3b22990854f103530ec68a420fac2454c3b2a1188580911841220c82a0864050438007e0a8) c4aZ))
 (c4aU 0x8ec0f062a0ac4ca64ee2ca2c4b04268681530eca8624093a8454c3b2a099024ea09350eca8642089a2854c3b2a1188224891530eca864208922254bc32299082904c1530eca84620a612454c3b2a1908298489941621082c0250438007e107) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xe0a6ccac708aacee6a30c70e82426448136d0e46082b9e54254bc32a18906551038112210c0c82a0890461038007e049) c4aZ)
 (c4aU 0xc902aecaae6c8c24e2a8ea46d046286401350ec8a6421525084d43b21a908549411530ec8a642157c4854c3b21a90855f111530eca8642110c2854c3b29a108443091530eca426815118854c3b2891a0544611841202c82a0490850438007e108) (c4aN c4aZ
 (c4aU 0x48cecae8aa6c8c26ec8a62a2844601821241102c82a0490861050438007e00a) c4aZ))
 (c4aU 0x293392433ab2a3b2a09b3c3a9918a0990054c3b2a118843140952f0ca846210bc4254bc32a190842d103530eca864210328254c3b2a19083e69098112210c0c8260451038007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0xe0a6c4a0ca86e286c8e86e4c8422c64a1821211140c82a0891050438007e009) c4aZ)
 (c4aU 0xac408ae0ca8ec28ce2428ce2864664a1c03141088a409046104a038007e009) c4aZ)))
 (c4aU 0x232c38c93a9a332ba0ba9a30c132298919005cb43a980921f194172d0e6a02487c6485cb4399020a9f390952f0ca624806661054bc31a892019982134f0ca624807d5104d3c31a89201f5421530eca642807f49054c3b1a90a01fd221530ec8642a07ec80d4bc32990a01b914152f0c6a42806e44854bc32190a81b3103530ec6a842073a5054c3b29a1081ce921084c82a1060850438007e1e7) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xea8c4ea08ca6ec82c6ee84c2462684a12111410a0c82a4090860438007e009) c4aZ)
 (c4aU 0xcaa68cf0e68ac468d0a2cee48a42862401530ec8a64214dd1054c3b2a1908537421530ec248a614c29054c3b10a298530a21530ec248a6146a5054c3b10a29851a921530ec24a6810619054c3b10a9a0418621809211103084c8250438007e108) (c4aN c4aZ
 (c4aU 0xecac6cea84caeea28ac442862864018212111030c0c82a0890451038007e00a) c4aZ))
 (c4aU 0xe0b068c8ca508eca6b0e6ec2a648ec242640152f0ca62840e1e0254bc3298920387805350ec6a2840e1d024d43b1a8920387405530eca84620e7c2254c3b2a109839f085530ec8a6420b228254c3b2298902c8a0534f0ca86420b21424d3c32a18902c8505221140c8291061038007e147) (c4aN (c4aN c4aZ
 (c4aU 0x301a2c3b2a43a940aba43922908a1993054c3b2299086a9103841220c82a0490861050438007e029) c4aZ)
 (c4aU 0xe0a8c0ea60ac86c42e86ce6ec48462284a1530ec6a82417750454c3b1a8a105dd409530eca684212442454c3b299208491089530ec8a462156a4454c3b22990855a90952f0c8a26416698454bc322989059a609841203120c82a2050438007e108) c4aZ))
 (c4aU 0x4232ba81b213832a211bc4389aa3c198909305cb4390a81a33d91172d0e420a68cf64254c3b219288233811530ec86a4208ce0254c3b1aa108341111530ec6a4820d044254c3b2a190833f103350eca82460752844d43b2a10981d4a09350eca82460722444d43b2a10981c8909350eca62480cb9844d43b2990a032e6094212050c0c8250438007e1a7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x33aab241b2baa34b8924123292098990054c3b29a10865b103821441209090c82a4060438007e029) c4aZ)
 (c4aU 0xcae80ac8ca6e50e284c4ee8470462268a134f0c64a8216b50254c3b219288479089530ec8a64216c28254c3b1aa1085a0609841211120c8290451038007e088) c4aZ)
 (c4aU 0x2eacb04c8eac6ac2ece6904b0884626401530ec6a84212d50454c3b1a92084b5409530ec8a64212e44454c3b2291884b9109530eca8462110a4454c3b2a1908442909530ec8a4620f418454c3b2299083d06098412030a0c82a0450438007e108) (c4aN (c4aN c4aZ
 (c4aU 0x8eac6acb08ce2ca48ec6a428626401a41520c0890489061048238007e009) c4aZ)
 (c4aU 0x318b9ab3b22a0b3c28a2b9a22909190054c3b29a090627411530eca682418944454c3b2a109861c9118212030c0c82a0462050838007e069) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRLRL : E19B.Tree :=
  c4aN c4aTRLRLL (c4aU 0x10ecaeca708a46930ec2c8708a30ee8a2c24640152cf0a684203bc2454b3c2992080ef08952cf0a642803bc2154c33a9a1080e0a11530cea648203828254c33a990a00e0a0552f0ca864203724454bc32a11880dc90952f0ca842603724154c33a9a10806a611530cea648201a98254c33a990a006a60552d0ea684202094454b43a9920808250952d0ea64280209414d3b429a10806249134ed0a64820189224d3b42990a0062485c032211408c038007e246) c4aTRLRLR

set_option maxRecDepth 100000 in
private def c4aTRLRRL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x32ab4213b2a321b93a8a33998a1091804d3c31aa108645409530eca862419028254c3b2a189062c9098112411030a0c8260452038007e069) c4aZ)
 (c4aU 0x26cec8ea6e8caae324a90ec46848a2640156cf042a6093bd4455b3c109a824ef509530ec8a62413b50454c3b2289904ed40952f0ca864213ac4454bc32a11884eb109530eca8462120a4454c3b2a1908482909530ec8a4260f214454c3b2289183c85098412030a0c82a2060438007e148) (c4aN c4aZ
 (c4aU 0x2cecae4ca2e4e86b0ca8668a42864018214112030c0c82a0460850438007e00a) c4aZ))
 (c4aU 0x2b398c2b43a1b2a30b94218ba1c12920990054c3b28a1902ef411530eca26840bbd0254c3b2899202ef40552f0c82a640dc44454bc3209a9037110952f0c8264a0dc44154c3b21a9081ab091530ec864a206ac2254c3b2190a81ab085530eca42860c9a8454c3b292098326a09530eca48620c9a8154c3b290a182a6911530eca48260a9a4254c3b2921882a6905841202c8264052038007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x3828b328329a38b10bb2194391a0a192854c3b229908693103841221090c82a0890451038007e029) c4aZ)
 (c4aU 0x2b1bc20322ab232bb8b144391a908991a054c3b29a0905c541152f0c68a4215ac4454bc3229890547103530ec68a420edc2454c3b2a1188598911841220c82a0460852038007e0a8) c4aZ))
 (c4aU 0x22b0c93c2a303b1ab89c32c0bb2b9189192054c3b10a9a0257811530ec426a8095e024dc338a1902a8162136ed024a6089ed844dbb4091a8227b609350ec42a68060d044d43b109aa0183409350ec24a6808fc844d43b091aa023f209350ec2486a08dc80cd3c30929a028911134f0c246a80a24424d3c30921a8287103530ec864a207398454c3b21a9081ce609084c82a4092050438007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x32b39a832a23b19ba0c2339a189091284d3c31a12886771038094112210c0c82a0450838007e029) c4aZ)
 (c4aU 0x232b2b9c12b389a2a2932313891a188054bc32a109849ea11350eca826414022854c3b2a11884fc891941621082c0250448838007e068) (c4aN c4aZ
 (c4aU 0xc70e2c6ca42c628ece4a848a28a6401821441202c82a1094060850438007e00a) c4aZ))
 (c4aU 0x1020e68c0c8a8aca4cf0e2cac6e44a26648134f0c6a842105d0454c3b1aa090415211530ec8a624104c80d4bc31aa09041111152f0c8a624103c40d4bc32a10983f0a118410a0c8290462050838007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0x301a2bc32a3ab138bb23c321108a1992854bc322899069d103841220c82a0490861052038007e029) c4aZ)
 (c4aU 0xeca86eac40ca86ce430ec9086e624284a1530ec682a4134e0254c3b1a09284d380534f0c682a414c5024d3c31a092853140552f0ca846210fa4254bc32a109843e905350eca84621451824d43b2a10985146052031210c0c82a4051038007e108) c4aZ)))
 (c4aU 0x1abb200b29bbb22920bb29944c132290a18054c3b2a1810975089530eca864025d42154c3b2a1908175083750eca846205e3225d43b2a1098178c85750eca842065e320d4c3b2a19080fac09530eca862403eb0154c3b2a18810fac03530ec8a64204b22854c3b2a190812a889530eca862404aa2154c3b2a188112a88334f0ca864204b1304d3c322990812a48934f0c8a62404a9214d3c322988112a483a4152091061038007e226) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x2b3a32b2b9a39a90b23a3129098a190054c3b1a29086631038212110c0c82a0490850438007e029) c4aZ)
 (c4aU 0xb2baba33a9a3328c311a4a3929218990055b3c10298a52b51156cf0406a294ad4255b43881922d29505350ec6a82413b5044d43b1a8a104ed40952f0ca6842146c4454bc329920851b109530eca842614924454c3b2a0918524909530ec8a2640fc94454c3b2298903f25098412030a0c82a0462038007e168) (c4aN c4aZ
 (c4aU 0xecca6ec8a42eca8ca48e4a262864018212031110c0c82a0490850438007e00a) c4aZ))
 (c4aU 0x3832a201bac02a1b1339c20b3b9923109892854c3b1aa10830f441530eca68420c3d0854c3b2a190830f411530ec6a84208bc3054c3b29a10822f0a1530eca864208bc2454c3b0992a035ca41530ec624a80d728854c3b190aa035ca11530ec264a80b9a5054c3b1892a02e6921530ec642a80b9a4454bc309922835e64152f0c6248a0d798854bc3190a2835e611809205102c8250438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x2b38832a3c09b3ab0bc391b1a10929a04d3c32298906af111530ec86a4218dc244d43b229890694a11821441202c8290862050438007e069) c4aZ)
 (c4aU 0xe8cca8eac4e82c6ee6a48c4642a62801530eca842614024454c3b2a0918500909530eca846213f98454c3b2a19084fe609a21541082c028844a038007e088) c4aZ))
 (c4aU 0x2a6c530ea8c06ac86f0ae2904ea9282464c152f0c8264a0bae1054bc30a19282eb821350ec8624a0adc904d43b1a09282b7221350ec8642a0a8c80cd3c321892832914134f0c6824a0ca4484d3c32190a832710334f0c8624a0634304d3c31a092818d0a1530ec68a420c799054c3b21a90831e621404c82a1090450838007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xab2ba032a20938c39a143191b20992854c3b2a118868b109350ec6a824190a4254c3b29a1086106098114212030c0c82a4050438007e069) c4aZ)
 (c4aU 0xc6ea8caec6ae8ea47102cae4684282640134f0c8a62416ad044d3c32289905ab409530ec86a4211cc2454c3b219288473089530eca8462169a8454c3b2a19085a6a09530ec8a46216698454c3b22990859a609841221102c8292050438007e108) c4aZ)
 (c4aU 0xc02eb0c640ca842e70c26aee6ac8642a481530ec64a2812748154c3b21a89049b20334f0c46a281264414d3c31a289048f10352f0ca86241012414d43b29a0903bc605821441090c82a4050838007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0x32821b832a1338ba32b2ba111a08a91854c3b2a109867708552f0ca68241aba414d43b29a0906b0605811441203120c82a4050838007e069) c4aZ)
 (c4aU 0x32a9b23c32a3b10aa0b13aa1239899004d43b2a190861b409530eca8642180a8254c3b2a19086069098112031410a0c8264050438007e069) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRLRRR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x280c1b3ba332a0baaa339baa21091990054c3b29a108629811350eca684217f50454bc32921886511112030c0c82a2090864050438007e069) c4aZ)
 (c4aU 0xec6a6a8d00c8a48cec502f06e8284246a152f0c682a4143e0254bc31a092850f80534f0c682a413c5024d3c31a09284f1405530eca8642142a4254c3b2a189050a905350eca84621421424d43b2a10985085052211030c0c82a1064038007e108) (c4aN c4aZ
 (c4aU 0xe284ecca82caea2cce48a4862664018112211030c0c8290861050438007e00a) c4aZ))
 (c4aU 0x93b42b2a41b43a0b2c41a2bba29b1a0910054c3b29a108307411530eca64820c1d0254c3b29a108381111530eca64820e044254c3b2a1908375103530ec86a4209342454c3b21928824d089530eca82640afa4454c3b2a18902be909530ec8a2640cb18454c3b22989032c609821240c82a0452038007e167) (c4aN (c4aN c4aZ
 (c4aU 0x3201ab3823a8c13b2b2393ab11a8a09184d3c3091a28688a4134f0c2648a1a3a504d3c3091a28646641809421203111084c8250438007e069) c4aZ)
 (c4aU 0x321ab9b02b132b8b391c139a90a289a04d3c32299084c1083530eca864217c93054bc32298815f4483a41520c0491088861038007e068) c4aZ))
 (c4aU 0x343a11ca92a3b1ba8aa331ab93229889920054bc32989202b984152f0c6a2480ae6084d3c32990a02bd44134f0c6a4280af5084d43b2891a02c9241350ec2a4680b248854bc32190a82c720352f0c8642a06ec3054bc31a10a81bb0a1350ec648a20b12504d43b11a2882c4921104c82a0861050838007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3ab13c22bb1b8ab21abac122109899004d3c329a108683409530eca864219624254bc321a8906166098212031110c0c82a0450438007e069) c4aZ)
 (c4aU 0x1832a3c0322a3b1933ba8b293c19089a92054c3b29a09056d411530ec6a82415cc4454c3b229908571103530ec68a420f3c2454c3b2a118857aa11841220c8290860850438007e0a8) (c4aN c4aZ
 (c4aU 0xc6ca0eac4e2a68ee684a84a22648c1821411203140c82a0890464038007e00a) c4aZ))
 (c4aU 0x28933c3ab1a323b20aa3ab139a9a09118054c3b229908415811350ec86a24115d044d3c31aa09045511134f0c8a246114c40d4c3b2a190844ca112410a0c8290862050438007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x140b2b9c2b0bb33a0c4322ba1a8921184d43b2298906b7111530ec86a4218ec244d43b228918698911821441202c82a0860452038007e069) c4aZ)
 (c4aU 0x338aaa432b230b90aa3ab1212189990054c3b2299086011038112210c0c8292060850438007e029) c4aZ)))
 (c4aU 0x380ab1a2b43821b2b90b430bc1923b121892854c3b1aa108233441530eca684208cd0854c3b1aa108231141530eca684208c44854c3b2a190822f103530ec248a6075a9054c3b10a2981d6a21530ec248a6071a5054c3b10a2981c6921530ec24a6806299054c3b10a9a018a621809205090c8250438007e167) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xeac8ace0ca68e64d02ce8ec44286264a18212091110c0c8290450838007e009) c4aZ)
 (c4aU 0x32ab1a438232923c30aba42b93118a091854c3b1a290853b141530eca684214dc40d4c3b0aa1904d6a41350ec24a8613ea5054c3b0aa190424641809411221084c8250438007e0a8) (c4aN c4aZ
 (c4aU 0xac88cc4a82cc4a8ca4426a626801a21541082c029088906044a038007e00a) c4aZ))
 (c4aU 0xc2eac4ae68ce2a6c468e8c4264a2801530eca86420e812154c3b2a1900ba0483891641108d20a0838007e047) (c4aN (c4aN c4aZ
 (c4aU 0x232c02a432b12389bb3c11b190891a284d3c32298906b5103821441210c8290860452038007e029) c4aZ)
 (c4aU 0x50ceca8ad308e6c84e8e2a864c26a26401530ec8a26417b60254c3b2289185ed805350ec8a2641075024d43b22891841d405530eca864214218254c3b2a189050860552f0ca864211494254bc32a18904525052211030c0c82a4091038007e108) c4aZ))
 (c4aU 0x3c312a81241b032a123c3230abab9318a09185cb4390a81a33991172d0e420a68ce64254c3b219288279811530ec86a4209e60254c3b1aa108353111530ec6a4820d4c4254c3b2a190834d103350ec6824a0802844d43b1a10a8200a09350ec6824a087a444d43b1a10a821e909350ec8624a0cd9844d43b2190a8336609421241084c8250438007e1a7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xb8322ab39c0bb1328b993b121a8992054bc329a09068f105350ec68a4218ca8154c3b2a190860c6058214112030c0c8294050838007e069) c4aZ)
 (c4aU 0xce1026aca0ca8ae30b024ce6a4c84246681350ec8a4261734814d43b2290985cb20334f0c8a426159c414d3c3229098543103530eca64280ef42154bc32a11885b2505841420c82a1090864038007e0c8) c4aZ)
 (c4aU 0xaec4ea8c8ceb06c2a2c6f102a8428664401530eca82640f5c415cc33a8a1903d6885730eca642810214154c33a918a0408485c032110c0a2094060838007e088) (c4aN (c4aN c4aZ
 (c4aU 0x2ecae8ae4ca26c4e8a6c68424a68018212030c0c82a1090860451038007e00a) c4aZ)
 (c4aU 0x23b13422b2a3a1aab8b193218a89118054c3b22989062d1038112210c0c8290860454038007e029) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRLRR : E19B.Tree :=
  c4aN c4aTRLRRL (c4aU 0xc490eac8a64f0b29064e690eca26a8ce262401530ec4a86205661054c3b292188159821530eca846205660454c3b2a1908159809530eca8642050d1054c3b229908143421530ec86a42050d0454c3b219288143409530eca8642056c3054c3b22990815b0a1530ec86a42056c2454c3b21928815b08934f0c2864a0542904d3c3209928150a2134f0c8624a0542844d3c32190a8150a09350ec2864a030a504d43b2099280c2921350ec8624a030a444d43b2190a80c290952f0c2864a04f19054bc320992813c62152f0c8624a04f18454bc32190a813c609205102c8250438007e306) c4aTRLRRR

set_option maxRecDepth 100000 in
private def c4aTRLR : E19B.Tree :=
  c4aN c4aTRLRL (c4aU 0x12f062aca070e4c0ca8c28730a8c2eea6c48264174ed048206a3f6885d3b410a01a8fda1174ed042086a3f6825cb4392881a0fb92172d0e42a0683ee445cb4390829a0fb909530ec64a8202460854c3b1a9208091811530ec6a84202460254c3b2299080f9221530ec86a4203e48454c3b2192880f9209530eca864203dc80d4c3b2a19080f5121530eca684203d44454c3b2992080f5109530eca864203cc40cd3c328992006ca2134f0ca624801b2844d3c32990a006ca09350eca264801ca484d43b298920072911350eca642801ca424d43b2990a00e6621350eca46280399844d43b2909a00e6609441084c8250438007e346) c4aTRLRR

set_option maxRecDepth 100000 in
private def c4aTRL : E19B.Tree :=
  c4aN c4aTRLL (c4aU 0x28241c933b1b9424bb2a1aa1940b3c291b2a089005cb43a9081a05594172d0e4a2068156485cb4390a81a05591172d0e420a681564254c3b12a188041841530eca486201060854c3b2a1188041811530eca864201060254c3b2a190802b441530ec8a64200ad0854c3b21a90802b411530ec864a200ad0254c3b2a190804b141530ec8a642012c4854c3b21a90804b111530ec864a2012c4254c3b2a1908039103530eca8642010c3054c3b2299080430a1530ec86a42010c2454c3b21928804308934f0c4a8620112904d3c3292188044a2134f0ca84620112844d3c32a1908044a0952f0ca864200525054bc322990801492152f0c86a4200524454bc321928801490952f0c4a86200b19054bc329218802c62152f0ca846200b18454bc32a190802c609204c8250438007e425) c4aTRLR

set_option maxRecDepth 100000 in
private def c4aTRRLLL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x2aed0caf08aeca830c86ca86864264401350ec68a2418ec80cd3c31a2890637103821441090c82a0894060438007e049) c4aZ)
 (c4aU 0x382b21bb2832a1993b0bb24313a1098a12854c3b2921884db409530eca846213544254c3b2299084cf103530ec6a842115a4254c3b29a1083ca6098212110c0c82a4050438007e0a8) (c4aN c4aZ
 (c4aU 0x2ceb0e8ca82c6ce908ca668a42464018214112030c0c82a1060850438007e00a) c4aZ))
 (c4aU 0x68c0830eca70e4ea62eca64c84e42a8601530eca826409b30454c3b2a189026cc09530eca864209b30154c3b2a099020c911530eca862408324254c3b2a190820c90552f0c8a6420a123054c3b2a099027e891530eca862409fa2254c3b2a190827e885a215410826024a038007e147) (c4aN (c4aN c4aZ
 (c4aU 0x3303a1a8232ab9240abb133a118a289184d3c3091a28672a4152f0c2684a19aa504d3c30921a861a641809421205103090c8250438007e069) c4aZ)
 (c4aU 0x20ace104e0c90ec2ace6b0ae64c8642648134f0c6a824175c444d3c31a8a105d7109530ec86a42123c2454c3b21928848f089350eca8462150a444d43b2a1908542909530eca826416e18454c3b2a18905b8609821441202c82a0452038007e108) c4aZ))
 (c4aU 0x30823c2832a2c39a1bc314b0abbb12918992055c33882192a5f611570ce20684a97d824dc33881922a5d60552f0c8a62408850454bc3228990221409530eca684209148454c3b299208245209530eca864208ec80d4bc329a10825b11152f0ca6482096c4254bc32a1908259103530eca8462095a8454c3b2a1908256a09530eca846206418454c3b2a19081906098410a0c8290452038007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x1ab3b2ab9a33228a33c1aba20909910054bc32a1908671103841221090c82a1090860438007e029) c4aZ)
 (c4aU 0x106808eca2ae4eca64a82e24c42a66801530eca826414a30454c3b2a1890528c09530eca864214a30154c3b2a09904e2a11530eca8624138a8254c3b2a19084e2a059416210828a05024c038007e0c8) (c4aN c4aZ
 (c4aU 0x8ac6cc4ca82c46aac4426a826801a21541082c049088906084a038007e00a) c4aZ))
 (c4aU 0xa6e0ca80e48cace2428cf0c268284646a152cf0a26840ec4215cc3b2a10983c6a0572f0ca64820ec9414dbc3289a103a8485c0322114091088864038007e088) (c4aN (c4aN c4aZ
 (c4aU 0xca8eeaace68e2c48aca684e462286401811241120c82a2090850438007e009) c4aZ)
 (c4aU 0xae8cc90a8eca6a4ceae8246ce842626401530ec6a824174d0454c3b1a8a105d3409530ec68a4212cc2454c3b1a12884b3089530eca8462162a4454c3b2a190858a909530eca846215318454c3b2a190854c609821241102c82a0450438007e108) c4aZ)))
 (c4aU 0xe0ad2308486ad0ea86c862d02ceae486a62440152f0ca6428043e1054bc31a90a010f82152f0c64a28043e044dbb429900a0ab64136ed06a40282ad884dbb419280a0ab61134f0ca64280455104d3c31a90a011542134f0c64a2804550454c3b2109a8167241530ec4826a059c8854c3b10a1a8167211530ec8642a054480cd3c32990a016f0c134f0c6a42805bc284d3c31928a016f091350ec4a86203c2504d43b2921880f0921350eca846203c24454c3b1aa1080c0641530eca684203018854c3b2a19080c0611104c82a0450838007e2c6) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3832a322a993b2933b20abb189909920054bc3298920659805350ec8a246184d014d3c32a189064e5052211030c0c82a0891061038007e069) c4aZ)
 (c4aU 0x3828b322b8329a238940bb21b1391a099284d43b211a884fb409530eca648214744254c3b2a190851b103530eca864214628254c3b1a28903f8609841221090c8290451038007e0a8) (c4aN c4aZ
 (c4aU 0x6ca86d0eaa42ee8b0e64884c2a264018094212031110c0c82a4090438007e00a) c4aZ))
 (c4aU 0xe6aca9064ec0ca86ec32aed0ca8704822641530ec864a20c460454c3b21a908311809530eca86420d042454c3b2a118834108934f0c8a2460daa844d3c322909836aa09350ec8624a0b6a444d43b2190a82da90934f0c6842a0e41844d3c31a0928390609441205120c8250438007e147) (c4aN (c4aN c4aZ
 (c4aU 0x21c30bb2aa30b9328bbb292128a199004d43b21892869740552f0c8642a1a844154c3b2190a85f9085841202c82a2091060852038007e069) c4aZ)
 (c4aU 0x403920b32b29ba0b3a38ac421329a8a111855b3c02899250152156cf002a649405444db3c01928a503509350ec8a642172d084d43b21a9085cb41152f0c8a624161c4854bc321a890587111530ec8a264129c2854c3b20a9904a7091530eca428615594854c3b289218556511841202c82a0890464038007e168) c4aZ))
 (c4aU 0x10e0648c68eca0c8a50ea50e2850a862a246c152f0c682a40ba60254bc31a09282e980534f0ca62840b6d024d3c32989202db405530eca648207142254c3b2990a01c5085530eca86420b8a4254c3b2a18902e2905350eca84620b51424d43b2a10982d4505221140c82a1064038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x32a01ba92b3a30b2992b1109a09a0054c3b2a1908684c05a215410829088906084a038007e029) c4aZ)
 (c4aU 0x28234b9943b1b22b0baa9b29a390892190054bc3091aa056980934f0c624a815ed024d43b18922858f20934f0c8462a158480cd3c318922844b089104c82a2094064051038007e0a8) c4aZ)
 (c4aU 0xe6acca8e60ca84ec8642f0e6c8284246a152f0c4a62811e6014d3c31298a0477405530eca864211ba414d43b2a18904685052111410a0c82a0864038007e088) (c4aN (c4aN c4aZ
 (c4aU 0x3022b82b22b234438991a3931188992284d43b1a289069f103841421210c82a0860451038007e029) c4aZ)
 (c4aU 0xcb02ecaeca6e2a42708ca84c846264801350eca6842184480cd3c329a10860d1038214110c0c82a0890464038007e049) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRRLLR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3283b1aa4392bb2b18c3ab11209899204d3c3192288645103811421241088c8260450838007e029) c4aZ)
 (c4aU 0x3a3028b829331a93ba8b393090aa19a04d43b22989049ea1152f0c8a62413f93054c3b2a19084fc491941621082c0288850438007e068) (c4aN c4aZ
 (c4aU 0xe6ca6eca82c88a6e8eca8a242464018112031210c0c82a0861050438007e00a) c4aZ))
 (c4aU 0x3b21c2a3b2a3a9b2b9331a8c1943a108990054c3b2a1908303411530eca84620c0d0254c3b229908387111530ec8a4620e1c4254c3b229908385103530ec86a4207ac2454c3b2192881eb089530eca84620af24454c3b2a19082bc909530eca84620c918454c3b2a1908324609841220c82a0450438007e167) (c4aN (c4aN c4aZ
 (c4aU 0xbb132a32b989c3a9b429439aa0a110055b4388211ae7d51156cf02064a9a05414d43b1a90a061140552f0c8624a1a4c4154c3b2299086285058412030a0c82a1090862038007e0a9) c4aZ)
 (c4aU 0x418323a8322ba1b2bc10bb1abb1108992a054c3b29a1085c941152f0c68a4215cc4454c3b22990854d103530ec68a420f4c2454c3b2a1188568911841220c82a0460850438007e0a8) c4aZ))
 (c4aU 0x2a33ba2c313229b99242c1b8b329a189090054c3b1aa10829d411530ec6a4820a750254c3b1aa108295111530ec6a4820a544254c3b2a190828d103530eca824609328454c3b2a109824ca09530eca824606f24454c3b2a10981bc909530eca824606a18454c3b2a10981a86098052210c0c8250438007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3b2022b2191b0a2132ba910998ab0054c3b2a118866cc05a215410829108886084a038007e029) c4aZ)
 (c4aU 0x28caf0d06ac90a2e90e4aeac4646284601530eca864215250854c3b29a10854941152f0c8a64215344854bc321a90854d111530ec8a6420f342854c3b21a9083cd091530eca6248154a8854c3b289920552a11841202c8290460450838007e108) (c4aN c4aZ
 (c4aU 0x4ec68cca8c8aae2ec86aa282466401821241102c82a0891062050438007e00a) c4aZ))
 (c4aU 0x8c4c8aee0ca8702ac2ecae643026a4648152f0ca4862109c415cb3c2a09183fe885370eca42861021814d343a921883a8485c032210c0a1090854038007e088) (c4aN (c4aN c4aZ
 (c4aU 0x3239ac232b2321228b9ab13908a9990054bc322909869b103841220c82a0892061050438007e029) c4aZ)
 (c4aU 0x8ceaaec2f084acc6eca86c4ae2864284201570eca426817d94155c3b2909825f6503c81211120a0894064038007e048) c4aZ)))
 (c4aU 0x3a01b2c032921bab4413b2b8ab2b9c090992054c3b1aa1081c9811530ec6a4820726024d43b1a29081c7411350ec684a2071d024d3c32a18901c511134f0ca82640714424d3c32a10981c3103530eca846206fa8454c3b2a19081bea09530eca846207018454c3b2a19081c06092410a0c8294050438007e167) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x43832a1b22b2a432ba8b2bb18909199204d43b2a099064d1032410a0c82a1094060850438007e029) c4aZ)
 (c4aU 0x28ce08cad068a2f04ea6d0a4f04a626481530ec86a4213450454c3b2192884d1409530eca684214cc4454c3b299208533109530eca842614324454c3b2a091850c909530ec8a26410398454c3b22989040e6098412030a0c82a0452038007e108) (c4aN c4aZ
 (c4aU 0xcc6ae8ecac82ea470ae4884a2624601841421203111088c82a0464038007e00a) c4aZ))
 (c4aU 0x20343991c32bbab219a2b23a8c19320a891005cb3c10298a20b91172cf0406a2882e4254c3b1aa108205811530ec6a4820816024d43b21a908263411350ec864a2098d0254c3b22989039d111530ec8a2640e744254c3b229098395103350eca826406e2444d43b2a18901b8909530eca84620a218454c3b2a19082886092410a0c82a2050438007e1a7) (c4aN (c4aN c4aZ
 (c4aU 0x32b2b982bb323c3920b42192109891a84d43b2990a065b085530eca68421a8a414d43b2a18906aa505841421211102c82a0864038007e069) c4aZ)
 (c4aU 0xe0c8ae0ca8668cc6b042ecac6e442624a81350eca862417450154c3b2a10983db08552f0c8a64216828154c3b22990856a905811221140c8264050838007e088) c4aZ))
 (c4aU 0xad0708ace6c4b290a28cec2a268e52248640152f0ca48620c742254bc329209831d085730eca84620c72225cc3b2a109831c885530eca864208598254c3b2a189021660572f0ca68420859425cbc329a090216505530eca864207312254c3b2a18901cc485c03221140a4091038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xf0a48e6c0ca8ceac8f246cb02864a6421c03241120a1094060450838007e009) c4aZ)
 (c4aU 0x2993b42bbb1aa1a2b0b23ba2b1208919004d43b21a908597411530ec86a4216c44454c3b2a19085af103530eca684211c42454c3b2a1890598611841220c82a0890452038007e0a8) c4aZ)
 (c4aU 0xc2aecae48eca70e82a24f070c88642640156cf024a6092dd4455b3c091a824b7509350ec8a64212d5044d43b2291884b540952f0c8a64212cc4454bc32291884b3109530eca846212aa8454c3b2a19084aaa09530ec8a4620f314454c3b2299083cc5098412030a0c8290460438007e148) (c4aN (c4aN c4aZ
 (c4aU 0xe4caaec8506c48e682c84ac82a626401809221141090c82a4090438007e009) c4aZ)
 (c4aU 0x2b0b81ab322a2b8b8a439aa2190911b054c3b29a09062341152f0ca682418844454c3b2a189061ea118212030c0c8290460852038007e069) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRRLL : E19B.Tree :=
  c4aN c4aTRRLLL (c4aU 0x82730ecad28ce870aa6e30c4b08aec48424601530ec6842a031e0854c3b1920a80c7811530ec6428a031e024d43b0a1928133221350ec2684a04cc844d43b099228133209350ec8642a04bc80cd3c30a192811f12134f0c2684a047c444d3c309922811f10934f0c8642a046440cd3c30a19280610a134f0c2684a0184244d3c309922806108952f0c64a8203798854bc31a92080de61152f0c6a84203798254c3b192a080d8521530ec6a48203614454c3b1aa1080d8509404c82a4090438007e286) c4aTRRLLR

set_option maxRecDepth 100000 in
private def c4aTRRLRL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xb9b32a3bb2210bbb2a11b292a09990054c3b22990863d1038112210c0c8290864050438007e029) c4aZ)
 (c4aU 0x2eacf0a80ca62ce92648d0e8c4486264a1530eca862413a48154c3b2a19084e720352f0ca8624117c4154bc32a1908447103530eca86240fb2414d43b29a1083bc505821441090c82a4060838007e0c8) (c4aN c4aZ
 (c4aU 0xc2e4aeccaec2682ae68ac86a42684018214112030c0c8290460450838007e00a) c4aZ))
 (c4aU 0x2b0bc13b2a3b21a89ab2309c29b921a0910054c3b29a10830d411530eca64820c350254c3b29a108363111530eca64820d8c4254c3b2a190835d103530eca6842075c2454c3b2992081d7089530eca82640b924454c3b2a18902e4909530eca84620c618454c3b2a1908318609841220c82a0452038007e167) (c4aN (c4aN c4aZ
 (c4aU 0x33a932a1c23abb0a2b39323a0989910054bc31a892069380534f0c8a246183d0154bc32a11886505052031210c0c82a1090864038007e069) c4aZ)
 (c4aU 0xca60b04e0ca9082cec86e86e4c864224a1530eca864214fc2454c3b2a118853f08934f0c6842a175a844d3c31a09285d6a0952f0c8642a15924454bc3218928564909350ec6842a16f9844d43b1a09285be609805441203120c8250438007e108) c4aZ))
 (c4aU 0x1b2813aa31aa43313a2a0abbab189218804d43b22899025ec11350ec8a624097b024d3c32a190827e8a1350ec8a46209f2244d43b22990827c88952f0ca826409e98454bc32a189027a609a4152108290248438007e0e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x40b0291832a40919a8b3b1baa1a90b9204d3c31922886731038114212090c0c82a0450838007e029) c4aZ)
 (c4aU 0xb0ca508ea870c4690e6e2cca6862842401530ec684a215050254c3b1a2890522a09530ec68a24118a4254bc321a89042e609805241121090c8250438007e088) (c4aN c4aZ
 (c4aU 0x26e90ca8ca42eca8ce4a84ac2866401821441202c82a4090861050438007e00a) c4aZ))
 (c4aU 0x100e2ca8eb0cc868503302ac8cae6428a46134f0ca682410150454c3b1aa108403211530ec8a624100480d4bc31aa10840d11152f0c8a624102c40d4c3b2a19083dea118410a0c8290864050438007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0xac8cae06acc8f02ec4ce4864826264a1821441209110c82a4060438007e009) c4aZ)
 (c4aU 0xcae48ae6ca708e6c8eeca26c4a26824401530ec862a4133e0254c3b2189284cf80534f0c682a414cd024d3c31a092853340552f0ca8462114a4254bc32a1098452905350eca84621429824d43b2a109850a6052211030c0c82a4051038007e108) c4aZ)))
 (c4aU 0x2ba1b0318ab923b2b2a0ac1b943b0990a18054bc32a08190ab08952f0ca826042ac2154bc32a09900ab083530eca864203f30254c3b2a18900fcc05530eca862043f300d4c3b2a190813a909530eca862404ea4154c3b2a188113a903350eca86420521304d43b229908146489350ec8a6240519214d43b229881146483a4152089061038007e1a6) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xe4ac8ae0ca68ec862cee4c82862644a12211110c0c82a0894060438007e009) c4aZ)
 (c4aU 0xa064cf0d0e68c8aac8f028a4c6a2824640174d0e64802b2864454c3b2299083f5811350ec86a241215044d43b229890513111350ec8a246142440d4c3b2a118844c9112410a0c82a0862050438007e0c8) (c4aN c4aZ
 (c4aU 0x6ccac68ea26e88acc68e8a242464018112031210c0c82a0890451038007e00a) c4aZ))
 (c4aU 0x2cc11243b2c29ba3a9b0b29b9c13a1a0890054c3b229908315421530ec86a420c550454c3b219288315409530ec8a6420a4c2854c3b21a908293091530ec864a20a4c2254c3b28992037ea21530eca62480dfa8454c3b2990a037ea09530eca26480ad24854c3b2989202b4911530eca64280ad24254bc328992037662152f0ca62480dd98454bc32990a0376609805203140c8250438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x3b11b39ab22b2a18a3a993220a8919004d43b1aa1086af41152f0c86a2418d42454c3b2a11886ac911821241102c82a0460852038007e069) c4aZ)
 (c4aU 0xd08aac0ae8ce64e68c2e8c6426824a134f0c8a42613dc20cd43b229900de8503941620c08a1088449038007e048) c4aZ))
 (c4aU 0x83b2b84c13032a2a18c3aa1c21b92a19093054c3b2a1908315121530eca68420c544454c3b299208315109530ec8a6420a6c2854c3b21a90829b091530ec864a20a6c2254c3b289920304a21530eca62480c128454c3b2990a0304a09350ec8642a0aba484d43b2118a82ae911350ec8426a0aba4254c3b2899202f2621530eca62480bc98454c3b2990a02f2609805441202c8250438007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xeac048c0ca86e62868ae4ae664282a4c18212091110c0c82a4050438007e009) c4aZ)
 (c4aU 0xc046af0ae8e8ca6e2c68cace86a8226440152f0c6a42816a6014d3c32290985a1405530eca642811a4214d3c32a0918590505221140c82a4091060838007e088) c4aZ)
 (c4aU 0xe8ad010e80a8c68ac6d026ac68a624244e156cf062480b22d424d43b2a118849540952f0ca8642124c4254bc3229908491103530ec8a64212028254c3b29a0903b85098212110c0c8291060438007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0xceaa8ec8eca2c6ea4ec6ea48468226401841421209110c8290460438007e009) c4aZ)
 (c4aU 0xe0c2ae4a8cec63030ec4ace68642a6481350eca6824186480cd3c329a0906151038214110c0c82a0490860838007e049) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRRLRR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3b1931c3a32a33a89aa421b2aa09099004d43b2192886491038094112210c0c8260850438007e029) c4aZ)
 (c4aU 0x80a4f02d0a6eca8e28a82cee4686c244601530eca86420fde0854c3b29a1083f7811350ec8a624121d084d43b21a89048741134f0ca82461424484d3c328a118509111530eca824611f28854c3b28a11847ca112030c0c8290860454038007e108) (c4aN c4aZ
 (c4aU 0xc8048cca82f0a8ea48aea4262664c18112031210c0c8290861050438007e00a) c4aZ))
 (c4aU 0xc0a6e50e91246aca8a8c46e30c4cae282640172cf026804ae2e445cb3c098212b8b90972d0e4620a8e264154c3b2299081a1811530ec8a4620686024d43b229908337411350ec8a4620cdd024d43b1aa09037d111350ec6a2840df4424d43b229098373103530eca846207f28454c3b2a19081fca09530eca846208f24454c3b2a190823c9092410a0c8260452038007e1c7) (c4aN (c4aN c4aZ
 (c4aU 0x108a0ca80a68e24b0c6aeea4c4c2626481841211121088c82a0450838007e009) c4aZ)
 (c4aU 0x3828b3282c311a3a8a1a38c4392a118993055b3c18a012df351156cf062084b7cd424db3c190822df1505350ec6a842108d044d43b1a920842340952f0c86a4217b44454bc32192885ed109530ec8a26413298454c3b2298904ca609530ec8a26412194454c3b2298904865098212030c0c82a0494038007e168) c4aZ))
 (c4aU 0x18432ba0ca3b2c42909b2b0ba921ba909218054bc32a19082a584152f0c8a6420a960854bc321a9082a581134f0ca86420aa5104d3c32299082a942134f0c86a420aa50454c3b2a19082b3241530ec8a6420acc8854c3b21a9082b321152f0ca864206d43054bc32299081b50a152f0c86a4206d4244d43b190a282b0941350ec4628a0ac2484d43b109a282b0911102c82a0460850438007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x30ba3b2b29ba0b90c29b94321229899004d3c3291a08683109350eca864218524254c3b29a1086186098114212030c0c82a0450438007e069) c4aZ)
 (c4aU 0xe0a8ca4ec0c8a690c6270a6904a642284e152f0c6a82415950454bc31a8a10565409530ec86a4211242454c3b219288449089530eca846215728454c3b2a190855ca0952f0ca826415398454bc32a189054e609821203140c8290452038007e108) (c4aN c4aZ
 (c4aU 0x8eccaa90cc624e8ccae4646a2286401821441203110c82a4090860438007e00a) c4aZ))
 (c4aU 0xace8308ac4ec6ee2ca24ae86ca64264801530eca86420f360854c3b29a1083cd811350ec8a642110d084d43b21a90844341134f0ca82461114484d3c328a118445111530eca624810da8854c3b289920436a112030c0c8290460450838007e108) (c4aN (c4aN c4aZ
 (c4aU 0x943a241b2b289b9b2c33a1aa9b0921004d43b2298906b5111530ec86a42189c244d43b228990694911821441202c82a0862050438007e069) c4aZ)
 (c4aU 0xf0a86aeca8ecc2ac2e82c8b0246846401c03209120a409106044c038007e009) c4aZ)))
 (c4aU 0xabb422c323193abca11c318bb29a190920055c33882192a25611570ce20684a895824dc33881922a2760534f0c6a8240855044d3c31a8a10215409530eca684206f48454c3b2992081bd209530eca864206dc80d4bc329a10822d11152f0ca648208b44254bc32a190822b103530eca8462076a8454c3b2a19081daa0952f0c8a26406318454bc322989018c6098210c0c8290452038007e1e7) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x2b3ab22bb1a21b14328a39290a18990054bc321298866b409530eca864219a28254bc321a8906026098212111030c0c8290451038007e069) c4aZ)
 (c4aU 0x232b022b92b409a3b193a3930919a0a854c3b2a19084b0a11350eca862414b22854c3b2a118852e891941621082c0450248838007e068) (c4aN c4aZ
 (c4aU 0xc04c80ae684aee8a2ae86a8264264c1809441221103090c82a4050438007e00a) c4aZ))
 (c4aU 0xca802e6ac8a4cf082a6ce50cae44268601750eca84602e83225d43b2a1018ba0c85530eca862408230254c3b2a1908208c0534f0ca826407ca284d3c32290981f088934f0c8a46207c22154c3b2289901f24c1530eca842607c12254c3b2a11881f0485a4152108291061038007e147) (c4aN (c4aN c4aZ
 (c4aU 0x139b39b2b22a9a320b3b2a1a0a8911804d3c31aa1086b541152f0c86a2418942454c3b2a09906aca11821241102c8290460852038007e069) c4aZ)
 (c4aU 0x4cae0ca66a8f0f0c90e28f068c826244a134f0c8a6241765044d3c32289905d9409530ec86a42147c2454c3b21928851f089530eca8264161a4454c3b2a1890586909530eca846215518454c3b2a1908554609821241102c82a0452038007e108) c4aZ))
 (c4aU 0x3829b18329242ba34338ca233abc1a90a09905cbb410a81a355a1172ed0420a68d568254c3b219288273811530ec86a4209ce0254c3b2a1908353211530eca84620d4c8254c3b2a190835120334f0c8624a0812844d3c32190a8204a0934f0c8624a086a444d3c32190a821a90934f0c6824a0cc9844d3c31a10a8332609441121084c8250438007e1a7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x32ba2bb02b232443c9891933918a0992854c3b1a290868f103841421209090c82a1060438007e029) c4aZ)
 (c4aU 0x31ab8229b3b2b3a1b90b443a11920891a84d3c3192a085c110934f0c86a2416f440d4c3b219288431089530ec8a64216ea8254c3b1aa108578909811421240c8260451038007e0a8) c4aZ)
 (c4aU 0xe208ad0ae0ac68cf0648e2cec48462864a1370ce26a409305844dc33909a02cc760952f0c8a642105d0454c3b29a108457211530eca8642110480d4bc329a1084cd11152f0ca8642132c40d4bc32a09903ae6118410a0c82a2090850438007e108) (c4aN (c4aN c4aZ
 (c4aU 0x6ae8c6c8cc6e4c8a2eac842a826401921640c02a1088451048838007e009) c4aZ)
 (c4aU 0x22b3c322b2a23aba8b1bb1a18909190054c3b2299086311038112210c0c82a0864050438007e029) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRRLR : E19B.Tree :=
  c4aN c4aTRRLRL (c4aU 0x270ecb2146910852ca8e6d4ca2eeca9048264156ed0a6420840d9055bb41a908210362156ed064a20840d8455bb4190a82103609530eca864203451054c3b2299080d1421530ec86a4203450454c3b2192880d1409530eca864205749054c3b22990815d221530ec86a4205748454c3b21928815d209530eca8642027c3054c3b22990809f0a1530ec86a42027c2454c3b21928809f08952f0c2864a045a9054bc3209928116a2152f0c8624a045a8454bc32190a8116a0952f0c2864a042a5054bc320992810a92152f0c8624a042a4454bc32190a810a90952f0c8642a04619054bc31a10a811862152f0c6482a04618454bc3190a28118609805102c8250438007e386) c4aTRRLRR

set_option maxRecDepth 100000 in
private def c4aTRRL : E19B.Tree :=
  c4aN c4aTRRLL (c4aU 0x283c1ca091a433ba3290b420a924311aa30918054bc30a99200bf82152f0c26a4802fe0454bc30992a00bf80934f0c2a64802ed084d3c309a9200bb41134f0c264a802ed0254c3b1a10a80c5221530ec6482a03148454c3b190a280c520934f0c2864a030c80cd3c30a19280650a134f0c2684a0194244d3c3099228065089350ec64a820302484d43b1a92080c0911350ec6a84203024254c3b192a080bc521530ec6a48202f14454c3b1aa1080bc509104c82a4060438007e266) c4aTRRLR

set_option maxRecDepth 100000 in
private def c4aTRRRLL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x1b2381a332a23a8bc2a1a2ba8909193054bc32a19086351038112210c0c82a0860451038007e029) c4aZ)
 (c4aU 0x31a38228b132a8a3ba29399090a99a3054c3b2a11884aec11530eca864212bb0254bc32299084e28c1530eca862413822454c3b2a09904e0889a215410829046024a038007e0a8) (c4aN c4aZ
 (c4aU 0x620a8ccae24ac2ae6ec448ca2664818214112030c0c8294060450838007e00a) c4aZ))
 (c4aU 0x100ea86d0a6e8e4acd0a6aec32d086a422864136d0e60a248d5d444db43980a9235750936d0e20648ad65414d43b1aa0902ff411350ec6a2840bfd0254bc321a9082cd11152f0c864a20b344254bc32a19082b5103530ec86a4208b42454c3b21928822d089530eca82640d1a4454c3b2a1890346909530ec8a2640ca14454c3b229890328509821240c82a0462038007e1c7) (c4aN (c4aN c4aZ
 (c4aU 0x380b2ac032a18b13a30b993b11a0a19284d43b1a892060d405530eca64281a444154c3b22990862a6058412030a0c82a1090852038007e069) c4aZ)
 (c4aU 0x300ba023283228933ba98c2b99311a899204d3c3192a085df10934f0c86a24177440d4c3b1a1288495089350ec8a624165a4254c3b2a18905c4609841421210c82a0451038007e0a8) c4aZ))
 (c4aU 0x328ba9c3b21a42b310bc0aa43ba12921890054c3b1aa108277441530eca684209dd0854c3b2a1908277411530ec6a84209bc5054c3b29a10826f121530eca864209bc4454c3b0992a0264a41530ec624a809928854c3b190aa0264a11530ec264a808ea5054c3b1892a023a921530ec642a808ea4454c3b09922819e641530ec6248a06798854c3b190a2819e611809203084c8250438007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x33a33aabc1a1323ab8b1b12909a099004d3c31a2908673409530eca862419a24254bc321a8906066098212111030c0c82a0451038007e069) c4aZ)
 (c4aU 0xcac0a8e4a8c6ee4912cea2a8ce62842461530ec6a84214f50454c3b1a920853d409530eca8246147a8454c3b2a109851ea09530eca824611824454c3b2a109846090952f0ca824610b18454bc32a109842c6098052211030c0c8250438007e108) (c4aN c4aZ
 (c4aU 0xcace8ce8aca2e649084c66482a246018094212031110c0c82a0464038007e00a) c4aZ))
 (c4aU 0xa2d0e606acc8ae291086eaae86842464c1350eca68240fb50454c3b1aa1083eb211530ec8a6240fa480d4bc31aa1083e711152f0c8a6240f9440d4c3b2a11883de9118410a0c82a0864050438007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0xcae6caa86ecc64ea2c648ea428286401811241120c82a0490850438007e009) c4aZ)
 (c4aU 0xa6ec8026eae4c846c6a2e42c42a88601530eca860433242254c3b2a1900cc9085530eca8642132420d4c3b2a19085f0c09530eca862417c30154c3b2a18815f0c03921640a108c05104a038007e0c8) c4aZ)))
 (c4aU 0xc02904b2f086eaea86c6a8d0e2ca72c4862440172cf0a642085de505cb3c1a908217792172cf064a2085de4454c3b2990a006d841530ec6a42801b60854c3b1928a006d811370cea420685d5904dc3392881a175621370ce42a0685d5844d3c32990a008744134f0c6a428021d084d3c31928a0087411530eca642805949054c3b1a90a0165221530ec64a2805948454c3b2190a814f20334f0ca6428058c504d3c31a90a016312134f0c64a28058c444d3c32190a814d10334f0c4a86201a2504d3c329218806892134f0ca846201a2444d3c321928809864134f0c684a20261884d3c3192288098611084c82a0450838007e346) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x28b3a422b39b0ab33aa2ba199091a10054bc322918865d1032410a0c82a1090862050438007e029) c4aZ)
 (c4aU 0x2b23a33ab22b99ba2c18bb321a9890910054c3b2a1188499409530eca6482148c4254c3b2a190851f103530eca862411424254c3b2a189040c6098112210c0c82a0451038007e0a8) (c4aN c4aZ
 (c4aU 0x80ecaaec6cea8cca2c8a626426448012411030a0c82a1090860454038007e00a) c4aZ))
 (c4aU 0xa2c4f068ecaf306826acae8d0490a862440174cf02a64087ce485d33c09a9021f391174cf0264a087ce4254c3b229908265821530ec86a4209960454c3b219288265809350ec8a64207fd084d43b21a9081ff411350ec864a207fd024d3c32a109839512134f0ca48260e54444d3c3290a18395109350eca486208da484d43b2a1188236911350eca864208da4254c3b28a1901fa621530eca826407e98454c3b2a18901fa6092030c0c82a0454038007e247) (c4aN (c4aN c4aZ
 (c4aU 0x3822b029b322b3923b0c19239098a19284d43b29a0906a7411530eca6842184c2454c3b2a11886a8911821241102c82a0460850438007e069) c4aZ)
 (c4aU 0xc4c704e8aae8c846f08c2e4e6a62a82401530ec684a214de0454c3b1a290853780934f0c8a246134a844d3c32290984d2a09350ec6a24813aa444d43b1a90a04ea909350eca624817a9844d43b2990a05ea609421241103084c8250438007e108) c4aZ))
 (c4aU 0xac08e300c6a0ca902c4f0a2e8a8e4c4628461530ec6a2840c2c8254c3b1a892030b205530ec8a2640c2480cd3c31a0a9030710934f0c6824a0c1c414d3c3228990305103530eca846207642254c3b2a10981d908552f0ca84620bb24254bc32a10982ec905350eca84620be1824d43b2a10982f8605821440c82a4051038007e187) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xe2cb0ae0a6c82ed0e4c6c4e84862684a136d0e26480ba154254bc321a908657103841221090c82a0891060438007e049) c4aZ)
 (c4aU 0xa4f0a4ec8ec6a502cea8c86ce48622640134f0c64a8216550254c3b1a1288463089530eca864216228254bc3229890576609811241120c8290451038007e088) c4aZ)
 (c4aU 0x10c6a08f0e0ca86ac90cae6ae6c82486442152cf0a26840eb4215cbb4298a103ac885570eca26840ec9814dbc3298a103b2505c03221140a4091048838007e088) (c4aN (c4aN c4aZ
 (c4aU 0x32b9c1b23b2a313c20a9b3921208a99004d43b1aa1086a3103841421210c82a2060850438007e029) c4aZ)
 (c4aU 0x2b0b93ab2b2328b8b9b239a9a10a190054c3b2a190861541152f0c86a42184c4454c3b2a10985faa118212030c0c8290460450838007e069) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRRRLR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3a22bc31b2a130ba31ba3929289899004d43b21a90864b409530eca864218928254c3b2a19086349098112031210c0c8261050438007e069) c4aZ)
 (c4aU 0x2a338232b193a3b1c3c8992b1b989092a055b43898212cfd50936d0e46028b405414d43b192a084e940952f0ca8462118c4254bc32a1908449103530eca862412a24254c3b2a18903ea5098112210c0c82a0461038007e0e8) (c4aN c4aZ
 (c4aU 0xaca8ecca8c86eac26e8a62842446018112411030a0c8290460852038007e00a) c4aZ))
 (c4aU 0x8aec60a2cca4e8c8a2ec650e24a428660134f0c8a20647cc224d3c32289811f308534f0c8a26407cc20d4c3b2a190833ac09530eca86240ceb0154c3b2a188133ac0352f0ca86420e31284d3c32a190838848934f0ca86240e21214d3c32a1881388483a215409108c061038007e147) (c4aN (c4aN c4aZ
 (c4aU 0x23b32a93b40a1b9b1291b10a9a0a0054c3b2a190867e611a21541082c089028844a038007e029) c4aZ)
 (c4aU 0x9343abac34228bb329a4239b29a09190054c3b1a29085bb41152f0c68a4215fc4454c3b229890555103530ec68a4210342454c3b2a118856e911841220c82a0860454038007e0a8) c4aZ))
 (c4aU 0xae6cc70e8ab0c4e8c2b23068e8c2522844601530cea846206c42254c33aa10981b1085730eca648208a2425cc3b2990a0228905730cea6482083a225cc33a990a020e885350eca48620859424d43b292098216505350eca48620779224d43b2920981de485c03211140a2064038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xace8caca4e88ac624f08c6a62424860136d0e42680ba054254bc32a19086591038212110c0c82a0890460438007e049) c4aZ)
 (c4aU 0xe6850ceca68ca8f0868c284cae2a24640152f0ca8642151e0854bc329a10854781134f0ca8624156d084d3c329a09055b411350eca824610ec284d43b28a11843b091350eca2846158a484d43b2a0918562911241102c82a0860454038007e108) (c4aN c4aZ
 (c4aU 0x46ce8cca8e8aae2ec86aa282644601821241102c82a0490861052038007e00a) c4aZ))
 (c4aU 0x29bb3243a9b2a292409c3392bb10a0990054c3b2a1188435409530eca648210bc4254c3b2a1908429103530eca86420faa8254c3b2a19084029098112210c0c8261050438007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x10aae4c0ca8cae2d0e6ae4c6862426481821411209140c82a4060438007e009) c4aZ)
 (c4aU 0x8c0ae4e0ca86aec8ca90e4c6264a68421c032091410849108c062038007e009) c4aZ)))
 (c4aU 0xe20a8d0ceb00ac86d0e650e628e4c846284a1370ce26a408825844dc33899282209609530ec8a624081d0454c3b228990207409530ec8a64208148454c3b229188205209530eca8642080c80d4bc322990820111152f0c8a46208044254bc32a19081ff103530eca846207d24454c3b2a19081f490952f0ca826406098454bc32a18901826098410a0c82a2050438007e1c7) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x28bb32a343a18b2a28baa1ba1909910054bc31a892066980534f0ca824618050154bc32a118864c5052031410a0c82a1090864038007e069) c4aZ)
 (c4aU 0x22b32a0bc3139a0ba9a1310b9099aa0054c3b2a09904ae911530eca862412ba4254bc32299085288c1530eca826414aa2454c3b2a189052a889a21541082c046024a038007e0a8) (c4aN c4aZ
 (c4aU 0x8aeacc482cac4a8c844268626a01a21541082c049088906104a038007e00a) c4aZ))
 (c4aU 0xae4c470eca8ed068ca630a8ce490e8262401530ec864a209c60454c3b21a908271809530ec68a420d4d0454c3b1a128835340934f0c6842a0e72844d3c31a092839ca0952f0c8642a090a4454bc3218928242909350ec6842a0df1844d43b1a092837c609241121084c8250438007e147) (c4aN (c4aN c4aZ
 (c4aU 0x33a2832a32193428b3ba91c11889a9204d3c32a18906b3103841421210c8290460450838007e029) c4aZ)
 (c4aU 0xca860ca8c8ea4ecaec2e6ca4262648134f0c8a462128420cd43b2298095e8c03941620a1088850449038007e048) c4aZ))
 (c4aU 0x2ba1348c3a1b2b28a34198ab291bb18912005cbb4298902299a4172ed06a2408a66885cc33990a02a91a0934f0c8246a0be6104d3c30a11a82f9821350eca64280afc904d43b1a90a02bf221350ec8642a0aac80cd3c329892034714134f0c6a2480d1c484d3c3218928345103350eca6428076c304d43b1a90a01db0a1530eca86420c7a9054c3b22990831ea21404c8290461050838007e1e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xbb33a2abb22b0c3a194a13191a2899004d43b2a109868d105350ec68a4218ba4154c3b2a19086105058214112030c0c82a4060838007e069) c4aZ)
 (c4aU 0x10208aecea0ca8c82e6ec504ec86462684a1350ec6a24816ec814d43b2289185b920334f0c8a246160c414d3c3228918559103530eca84261014214d43b2a09905b2505821440c82a1094060838007e0c8) c4aZ)
 (c4aU 0xeb02ccea48eca2a871042cea68e86426401350ec46a2812f4814d43b1a28904b520352f0c64a2812f44154bc321a8904b5103530ec68a420f52814d3c321a9083d4505821441090c8290860838007e0c8) (c4aN (c4aN c4aZ
 (c4aU 0x1b32a33c291932b9a38a9a3a0a90990054c3b1a920864740952f0c86a2419c18254c3b29a0906605098112411030a0c82a2090438007e069) c4aZ)
 (c4aU 0xce2aca0ca826cf0e284c64e4682864a1350ec68a24189c80cd3c31a2890623103821441090c82a4090860438007e049) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRRRL : E19B.Tree :=
  c4aN c4aTRRRLL (c4aU 0x28141bb24bb21944b2a0c2b22a1b9339a0899005d433a0811a947a41750ce28046a51e885d43388211a947a11750ce420a685268254bc32990a011184152f0c6a42804460854bc31928a011181134f0ca64280505104d3c31a90a014142134f0c64a280505044d3c32109a813f24134f0c4826a04fc884d3c310a1a813f211530ec8642a04f480d4bc32990a01130c152f0c6a428044c2854bc31928a0113091530ec6a84202f29054c3b29a1080bca21530eca864202f28454c3b1aa1080f0941530eca684203c24854c3b2a19080f0911104c8260450838007e2e6) c4aTRRRLR

set_option maxRecDepth 100000 in
private def c4aTRRRRL : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x32ab3c1a32a2133a28b9329909a099004d43b1aa108647409530eca864218c28254c3b2a190863c9098112411030a0c8262050438007e069) c4aZ)
 (c4aU 0xcea20c4aae86cd042ea2f10a6c86426481530ec8a62413e50454c3b2289904f9409530eca684213c44454c3b2992084f1109530eca8462121a8454c3b2a1908486a09530ec8a6240f018454c3b2289903c06098412030a0c8292050438007e108) (c4aN c4aZ
 (c4aU 0x2ec68cca8e2aac8ee6a8a8424664018212030c0c82a1090862050438007e00a) c4aZ))
 (c4aU 0x2823143832a421b3baa42ba0b4313a98891184db3c10298a22551136cf0406a28895424d43b21a90830b411350ec864a20c2d0254bc321a90838111152f0c864a20e044254bc32a190837f103530ec86a4209242454c3b219288249089530eca84620d1a8454c3b2a1908346a09530ec8a2640ae94454c3b2298902ba509821240c8290462038007e1a7) (c4aN (c4aN c4aZ
 (c4aU 0xeacc8ae0ca68e62510c88e4c4826264a1841211121088c8290450838007e009) c4aZ)
 (c4aU 0xcab0c8aed28506e2c6ac282e85028464601530eca826417822154c3b2a09183be60552f0ca82460fb94154bb42990a03ac485c03241109090a2094038007e088) c4aZ))
 (c4aU 0x8ca10c4e80f0a86e2caca2e2b264c2646481530eca86420a2c2254c3b2a189028b085530eca864208a28254c3b2a1890228a05530eca6842064a2254c3b29a09019288534f0ca684208a1424d3c329a09022850534f0ca86420649224d3c32a1890192485c0321112094064038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x33a0193032a391b21b8c3b1a29890a12854c3b1a29086751038094112210c0c82a1050438007e029) c4aZ)
 (c4aU 0x3281b932bb2a299422ba0c421aa189093054c3b1a9208541109530eca864214f440d4c3b21a890498a09350ec4862a117a4254c3b21a890430609805421241090c8250438007e0a8) (c4aN c4aZ
 (c4aU 0x86cecaca824c8ec4eca64a22866401821203140c82a1090864050438007e00a) c4aZ))
 (c4aU 0x2b9c3a329c32a232941b8b399310a0990054c3b2a1188421409530ec6a482107c4254c3b22990841d103530eca86420fd28254c3b2a19084149098112210c0c8264050438007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0xac4ead08ac86e2cae8e648c682244601811221140c8292060850438007e009) c4aZ)
 (c4aU 0xeca86cae40ca86e62aae9084ae426284c1530eca46281356014d3c31218a853540552f0ca68241152414d43b2a18905166052211110c0c82a4050838007e088) c4aZ)))
 (c4aU 0xc28e6a84ec50eca8270ecb2eca2ce2a6406428172f0ca68420602445cbc329920818090972f0ca64280602415cbc3299082180903350eca684205f9844d43b29920817e609350eca642805f9814d43b29908217e60334f0ca684205e9444d3c329920817a50934f0ca642805e9414d3c329908217a503c81221140a4038007e186) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xce8ac4808e6acae42ecea6c26426a481241121090c82a0490860838007e009) c4aZ)
 (c4aU 0x2ba02b0812b3218bb193b8b11099a2284d43b2a19085288c1530eca826414b22454c3b2a189052c889530eca846212d98454c3b2a19084b6609a21541082c049024a038007e0a8) (c4aN c4aZ
 (c4aU 0xc0ae68ea8caca28ea6e8c82426446012031210c0c82a1090860454038007e00a) c4aZ))
 (c4aU 0x2b94104a42a329bc3b4abb28c132398a091854c3b2a1908313421530eca68420c4d0454c3b299208313409530ec8a6420a342854c3b21a90828d091530ec864a20a342254c3b289920374a21530eca62480dd28454c3b2990a0374a09530eca26480b2a4854c3b2989202ca911530eca64280b2a4254c3b289920370621530eca62480dc18454c3b2990a0370609805241102c8250438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x3832932829a3230ba3b1b93221889192854bc32298906a3411530ec86a4219542454bc32a09906a4611821203140c82a0890452038007e069) c4aZ)
 (c4aU 0xc8e28ecaec68a824cea2ca846e4a62640134f0c8a6241775044d3c32289905dd409530ec86a4212342454c3b21928848d089530eca826416ba4454c3b2a18905ae90952f0c8a26415198454bc3229890546609841221102c82a0452038007e108) c4aZ))
 (c4aU 0xca80c6a0ecb08468c2f028c6e625026448a1530cea68420c742254c33a9a09031d08572f0ca86420c82425cbc32a1890320905730cea68420779825cc33a9a0901de60572f0ca64820621425cbc32990a0188505730cea48620639225cc33a9209818e485c03241120a108c038007e147) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xc680a2cca8a8c48a2c6c242a686401941621082a0288850449038007e009) c4aZ)
 (c4aU 0x302ba3b1c02b234122ba8c213b29188a11854bc321a9085ad10934f0c86a2416ac40d4c3b1a128847b089530eca8642168a8254c3b2a1908596609841421210c8291050438007e0a8) c4aZ)
 (c4aU 0xacc08a6e0c7048eca8e65108a6e26844a2152f0ca82460ff24154bb42990a03b0885350eca62480ef9814d3b42990a03e0485c03241109090a2054038007e088) (c4aN (c4aN c4aZ
 (c4aU 0x32823b032a13a8ba1aba9a111a08993054c3b2a109867308552f0ca68241a7a414d43b2a18906b8605811421203140c82a4050838007e069) c4aZ)
 (c4aU 0x328321c2b2bb1a13a0c133a1209891a84d3c3211a8861b1038114212090c0c8260450838007e029) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRRRRR : E19B.Tree :=
 (c4aN (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x3b28b2a2bb1ba8b0aa331a3a190919004d43b298920609405530eca642819544154c3b2a190861e6058212030c0c82a1090852038007e069) c4aZ)
 (c4aU 0x28093a43239c2a340a2bab213a99b09118054c3b2299083f9811350ec86a241225044d3c31aa09051311134f0c8a246144440d4c3b2a189047ea112410a0c8290860452038007e0a8) (c4aN c4aZ
 (c4aU 0xc6c8eaca8ea84ac2684c428a2664018112411030a0c8290862050438007e00a) c4aZ))
 (c4aU 0x2841bb23b4a19432a430aaa1ba3929908990054c3b2a190835f821530eca68420d7e0454c3b29920835f809350eca86420e3d084d43b29a10838f411350eca64820e3d024d3c32a10983610a134f0ca48260d84244d3c3290a1836108934f0ca28640b4a884d3c32a09902d2a1134f0ca86240b4a8254bc32921882ac92152f0ca84620ab24454bc32a19082ac909203140c8264050438007e1e7) (c4aN (c4aN c4aZ
 (c4aU 0x31b413abab22a1433a18a31aa18a909004d3c32118a8676a0952f0c6842a1992424d3c31920a864a609805421241103090c8250438007e069) c4aZ)
 (c4aU 0x33a41b382b138ab3b12c193890a1a9a04d3c322918848b083530eca862417993054c3b2a18905e8483a41520c0490889061038007e068) c4aZ))
 (c4aU 0x300ab941cba1ac2a332ba18ab131a3a09190054bc32989202cf84152f0c6a2480b3e084d3c32989202d744134f0c6a2480b5d084d43b2091a82d5241350ec2846a0b54884d3c32189282d320334f0c8624a06fc304d3c31a09281bf0a1530ec68a420b7a5054c3b21a9082de921104c82a1060450838007e167) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x30ba3b2b2b990ba0c3a9943212298990054c3b2a19086831038094112210c0c82a0450438007e029) c4aZ)
 (c4aU 0x2b3a41b2b1aa3a993ba0b23929908a19004d43b21a90856d411530ec6a84216344454c3b22990858b103530ec86a4211642454c3b2a1908568611841220c82a0490850438007e0a8) c4aZ)
 (c4aU 0x382b1b2b90329a1c392bb0c1bb2a09099204d43b192a0845f409530eca6482118c4254c3b2a1908461103530eca864211428254c3b2a18903e66098112210c0c8290451038007e0a8) (c4aN (c4aN c4aZ
 (c4aU 0x31bb2ba432990b229b3b9aa121288990054c3b2990a064b085530eca68421ad18154bc329a1086ae505811441203120c82a4090838007e069) c4aZ)
 (c4aU 0xae2cca084c24e90628ee8a6864264ac1350ec6a842181480cd3c31aa1086091038414110a0c82a0890464038007e049) c4aZ)))
 (c4aU 0x2b831a4342398322943929a8b39ab389091a054c3b218a90245809530ec8624a0916014d43b1a8a1021f409350ec6a248087d0154bc322918824310952f0c8a426090c4154bc3229908241103350eca842608fa824d43b2a118823ea05530eca842608f18254c3b2a118823c6052410a0c8291052038007e167) (c4aN (c4aN (c4aN (c4aN c4aZ
 (c4aU 0x2830c39bb2322a8baa0ba29b21099118054c3b29892062b805350eca624817fd0154c3b29892065d1052030c0c82a2090861054038007e069) c4aZ)
 (c4aU 0xec6068aecc8aec84ae2a8ac642826401530eca826414bb044d3c32289184dca1194162108288450248838007e048) (c4aN c4aZ
 (c4aU 0x6aec24c8a4c68e224c42886aa601941621082c04a088a05024c038007e00a) c4aZ))
 (c4aU 0x86ececa8626a850f0ca70eca6eca240424281530eca86420e928254c3b2a18903a4a05530eca86204e9280cd3c329a1083a450934f0ca68240e91414d3c329a0813a4503c8121112094064038007e0c7) (c4aN (c4aN c4aZ
 (c4aU 0x30b98213322b20b8b3bc1922920999284d3c31aa0906b7411530ec86a4218e42454c3b2a11886a4a11821241102c8290862050438007e069) c4aZ)
 (c4aU 0xeac8ca8ac85126e82c48aea86e6242460152f0c6a82417be014d3c31aa09041f405530eca684211518154bc32a19085125052111210c0c82a0894038007e088) c4aZ))
 (c4aU 0x31aa3823b02b13b0ab392a24390909aa184d3c3229081a2308534f0c8a426088c20d4c3b2a189033c905530eca86204cf240cd43b2a190834e4c1350ec8a6420d51214d43b229900b54483a41520c0889061038007e0e7) (c4aN (c4aN (c4aN c4aZ
 (c4aU 0xaecc6eaace864ac28eca8426826401941621082c0288850449038007e009) c4aZ)
 (c4aU 0x290eceac6af0862f30864cec64a46a28401350eca8462164c424d43b2a1098593105530eca8462139c2254c3b2a10984e7085350ec8a42616d2424d43b2291885b4905530ec8a42617294254c3b2291885ca505821441202c82a4061038007e108) c4aZ)
 (c4aU 0x2b140b9ba2b3238b2a8a3c13aa218919005cb3c10a01acc391172d0e64208b3164154c3b229908411811350ec86a241335044d43b229890455111350ec8a24610fc40d4c3b2a099047e9112410a0c82a0860452038007e0e8) (c4aN (c4aN c4aZ
 (c4aU 0x8ec2ceca8c24e2ac84ac4a628664018212030c0c82a4090461050838007e00a) c4aZ)
 (c4aU 0xac0ca808cae62ec82cf0e2c62864644a1c03209141084a1092064038007e009) c4aZ))))

set_option maxRecDepth 100000 in
private def c4aTRRRR : E19B.Tree :=
  c4aN c4aTRRRRL (c4aU 0xae24d0470eca8c690f0a62eca308ac8486240172d0e4a20684ae485cb4390a81a12b91172d0e420a684ae4254c3b192a0808f821530ec6a482023e0454c3b1aa10808f809530eca864203e50854c3b29a1080f9411530eca648203e50254c3b2a190816d121530eca684205b44454c3b29920816d109530eca8642057c40d4c3b289920162a21530eca6248058a8454c3b2990a0162a09530eca642801f24854c3b2918a007c911530eca426801f24254c3b289920134621530eca624804d18454c3b2990a0134609241084c8250438007e2c6) c4aTRRRRR

set_option maxRecDepth 100000 in
private def c4aTRRR : E19B.Tree :=
  c4aN c4aTRRRL (c4aU 0xc06af433048a4e8eca6ec2b042cec468a28640134f0c462a803ae044d3c311a8a00eb80934f0c46a8203ae014db4382190a90552136d0e02a648405444db43809a9210150936d0e0264a84054154bc3118aa00db41152f0c46a28036d0254bc311aa080db40534f0c462a80424844d3c311a8a010920934f0c46a820424814d3c3092a18107203350ec462a802e4444d43b11a8a00b9109350ec46a8202e4414d43b092a180b5103530eca826401bc2454c3b2a189006f089530eca864201bc214d3c329a1080e251134f0ca64820389424d3c32990a00e2504c82a2094064038007e306) c4aTRRRR

set_option maxRecDepth 100000 in
private def c4aTRR : E19B.Tree :=
  c4aN c4aTRRL (c4aU 0xac3b23429ba39aa3211cc2b20b9932a11890055c33a19082893641570ce68420a24d8855c33992082893611530ec6a84202451054c3b29a108091421530eca864202450454c3b1aa10808f241530eca6842023c8854c3b2a190808f211530eca8642023480d4c3b1aa10808b141530eca6842022c4854c3b2a190808b111530eca8642022440d4c3b0992a0086a41530ec624a8021a8854c3b190aa0086a11530ec264a802125054c3b1892a0084921530ec642a802124454c3b190aa005e641530ec462a801798854c3b109aa005e611809084c8250438007e2e6) c4aTRRR

set_option maxRecDepth 100000 in
private def c4aTR : E19B.Tree :=
  c4aN c4aTRL (c4aU 0xe0c702528b48a50c8ca6ee2b050ec2a926e42640172cf00a642815e485cb3c01a90a05791172cf0064a2815e425cb3c0190aa05790534f0c42a860086084d3c3128a1802181134f0c4a8260086024d3c312a18802180536ed00a642815d884dbb401a90a05761136ed0064a2815d824dbb40190aa057605530ec42a8600850854c3b128a18021411530ec4a82600850254c3b12a18802140534f0c42a8600fc884d3c3128a1803f21134f0c4a82600fc824d3c312a18803f20534f0c2a86400cc80d4c3b10aa1803f121530ec4a28600fc4454c3b12a09803f109530ec4a86200fc4154c3b0aa190033103530eca2864013c2854c3b2a099004f091530eca8624013c2254c3b2a190804f08552f0ca864200724854bc329a10801c91152f0ca648200724254bc32990a001c905350eca86420071884d43b29a10801c611350eca64820071824d43b2990a001c604c82a4054038007e4c5) c4aTRR

set_option maxRecDepth 100000 in
private def c4aT : E19B.Tree :=
  c4aN c4aTL (c4aU 0x82730ecb0a728ee850aca463248d0eeca4842601370cea6420814d904dc339a9082053621370ce64a20814d844dc33990a82053609530ec4a862005d1054c3b292188017421530eca8462005d0454c3b2a1908017409530ec4a86200ec9054c3b29218803b221530eca846200ec8454c3b2a190803b209530eca864200bc80d4c3b12a188047141530eca4862011c4854c3b2a1188047111530eca8642011c4254c3b2a1908035103530ec4a862003c3054c3b29218800f0a1530eca8462003c2454c3b2a190800f08934f0c4a862008a904d3c3292188022a2134f0ca8462008a844d3c32a1908022a09350ec4a862006a504d43b29218801a921350eca8462006a444d43b2a190801a909350eca86420091904d43b229908024621350ec86a420091844d43b219288024609804c8250438007e445) c4aTR

set_option maxRecDepth 100000 in
private def c4apre : List E19Cert.Row :=
  [⟨[63],[],[(449,1,205163983024656),(450,1,205163983024641),(452,1,205163983024161),(456,1,205163983012641),(464,1,205163982766881),(480,1,205163977851681),(705,1,205099558515216),(706,1,205099558515201),(708,1,205099558514721),(712,1,205099558503201),(720,1,205099558257441),(736,1,205099553342241),(833,1,205091505451536),(834,1,205091505451521),(836,1,205091505451041),(840,1,205091505439521),(848,1,205091505193761),(864,1,205091500278561),(897,1,205090750476816),(898,1,205090750476801),(900,1,205090750476321),(904,1,205090750464801),(912,1,205090750219041),(928,1,205090745303841),(960,2,205163983024656),(1217,1,203037974213136),(1218,1,203037974213121),(1220,1,203037974212641),(1224,1,203037974201121),(1232,1,203037973955361),(1248,1,203037969040161),(1345,1,203029921149456),(1346,1,203029921149441),(1348,1,203029921148961),(1352,1,203029921137441),(1360,1,203029920891681),(1376,1,203029915976481),(1409,1,203029166174736),(1410,1,203029166174721),(1412,1,203029166174241),(1416,1,203029166162721),(1424,1,203029165916961),(1440,1,203029161001761),(1472,2,204133190873616),(1601,1,202836647621136),(1602,1,202836647621121),(1604,1,202836647620641),(1608,1,202836647609121),(1616,1,202836647363361),(1632,1,202836642448161),(1665,1,202835892646416),(1666,1,202835892646401),(1668,1,202835892645921),(1672,1,202835892634401),(1680,1,202835892388641),(1696,1,202835887473441),(1728,2,204004341854736),(1793,1,202819786519056),(1794,1,202819786519041),(1796,1,202819786518561),(1800,1,202819786507041),(1808,1,202819786261281),(1824,1,202819781346081),(1856,2,203992262259216),(1920,2,203991255626256),(2241,1,153559950963216),(2242,1,153559950963201),(2244,1,153559950962721),(2248,1,153559950951201),(2256,1,153559950705441),(2272,1,153559945790241),(2369,1,153551897899536),(2370,1,153551897899521),(2372,1,153551897899041),(2376,1,153551897887521),(2384,1,153551897641761),(2400,1,153551892726561),(2433,1,153551142924816),(2434,1,153551142924801),(2436,1,153551142924321),(2440,1,153551142912801),(2448,1,153551142667041),(2464,1,153551137751841),(2496,2,171147842040336),(2625,1,153358624371216),(2626,1,153358624371201),(2628,1,153358624370721),(2632,1,153358624359201),(2640,1,153358624113441),(2656,1,153358619198241),(2689,1,153357869396496),(2690,1,153357869396481),(2692,1,153357869396001),(2696,1,153357869384481),(2704,1,153357869138721),(2720,1,153357864223521),(2752,2,171018993021456),(2817,1,153341763269136),(2818,1,153341763269121),(2820,1,153341763268641),(2824,1,153341763257121),(2832,1,153341763011361),(2848,1,153341758096161),(2880,2,171006913425936),(2944,2,171005906792976),(3137,1,149235455767056),(3138,1,149235455767041),(3140,1,149235455766561),(3144,1,149235455755041),(3152,1,149235455509281),(3168,1,149235450594081),(3201,1,149234700792336),(3202,1,149234700792321),(3204,1,149234700791841),(3208,1,149234700780321),(3216,1,149234700534561),(3232,1,149234695619361),(3264,2,167926616568336),(3329,1,149218594664976),(3330,1,149218594664961),(3332,1,149218594664481),(3336,1,149218594652961),(3344,1,149218594407201),(3360,1,149218589492001),(3392,2,167914536972816),(3456,2,167913530339856),(3585,1,148896472117776),(3586,1,148896472117761),(3588,1,148896472117281),(3592,1,148896472105761),(3600,1,148896471860001),(3616,1,148896466944801),(3648,2,167656838935056),(3712,2,167655832302096),(3840,2,167635699642896)]⟩,
   ⟨[63,449],[],[(578,3,205163983024656),(580,3,205163983024416),(584,3,205163983016736),(592,3,205163982832416),(608,3,205163978900256),(642,3,205163731366416),(644,3,205163731366176),(648,3,205163731358496),(656,3,205163731174176),(672,3,205163727242016),(770,3,205155678302736),(772,3,205155678302496),(776,3,205155678294816),(784,3,205155678110496),(800,3,205155674178336),(1090,3,204133190873616),(1092,3,204133190873376),(1096,3,204133190865696),(1104,3,204133190681376),(1120,3,204133186749216),(1154,3,204132939215376),(1156,3,204132939215136),(1160,3,204132939207456),(1168,3,204132939023136),(1184,3,204132935090976),(1282,3,204124886151696),(1284,3,204124886151456),(1288,3,204124886143776),(1296,3,204124885959456),(1312,3,204124882027296),(1537,4,205163983024656),(1538,5,205163983024656),(1540,5,205163983024416),(1544,5,205163983016736),(1552,5,205163982832416),(1568,5,205163978900256),(2114,3,171147842040336),(2116,3,171147842040096),(2120,3,171147842032416),(2128,3,171147841848096),(2144,3,171147837915936),(2178,3,171147590382096),(2180,3,171147590381856),(2184,3,171147590374176),(2192,3,171147590189856),(2208,3,171147586257696),(2306,3,171139537318416),(2308,3,171139537318176),(2312,3,171139537310496),(2320,3,171139537126176),(2336,3,171139533194016),(2561,4,188671308608016),(2562,5,188671308608016),(2564,5,188671308607776),(2568,5,188671308600096),(2576,5,188671308415776),(2592,5,188671304483616),(3073,4,186609724305936),(3074,5,186609724305936),(3076,5,186609724305696),(3080,5,186609724298016),(3088,5,186609724113696),(3104,5,186609720181536)]⟩,
   ⟨[63,960],[],[(1089,6,205163983024656),(1090,6,205163983024641),(1092,6,205163983024161),(1096,6,205163983012641),(1104,6,205163982766881),(1120,6,205163977851681),(1153,6,205163731366416),(1154,6,205163731366401),(1156,6,205163731365921),(1160,6,205163731354401),(1168,6,205163731108641),(1184,6,205163726193441),(1281,6,205155678302736),(1282,6,205155678302721),(1284,6,205155678302241),(1288,6,205155678290721),(1296,6,205155678044961),(1312,6,205155673129761),(1537,6,204962404774416),(1538,6,204962404774401),(1540,6,204962404773921),(1544,6,204962404762401),(1552,6,204962404516641),(1568,6,204962399601441),(2113,6,188671308608016),(2114,6,188671308608001),(2116,6,188671308607521),(2120,6,188671308596001),(2128,6,188671308350241),(2144,6,188671303435041),(2177,6,188671056949776),(2178,6,188671056949761),(2180,6,188671056949281),(2184,6,188671056937761),(2192,6,188671056692001),(2208,6,188671051776801),(2305,6,188663003886096),(2306,6,188663003886081),(2308,6,188663003885601),(2312,6,188663003874081),(2320,6,188663003628321),(2336,6,188662998713121),(2561,6,188469730357776),(2562,6,188469730357761),(2564,6,188469730357281),(2568,6,188469730345761),(2576,6,188469730100001),(2592,6,188469725184801),(3073,7,205163983024656),(3074,7,205163983024641),(3076,7,205163983024161),(3080,7,205163983012641),(3088,7,205163982766881),(3104,7,205163977851681)]⟩,
   ⟨[63,449,578],[],[(1154,8,205163983024656),(1282,8,205159956492816),(2178,8,188671308608016),(2306,8,188667282076176),(3074,9,205163983024656)]⟩,
   ⟨[63,449,1537],[],[]⟩,
   ⟨[63,449,1538],[],[(2114,10,205163983024656),(2178,10,205163731366416),(2306,10,205155678302736)]⟩,
   ⟨[63,960,1089],[],[(2177,11,205163983024656),(2305,11,205159956492816),(2561,11,205031107473936)]⟩,
   ⟨[63,960,3073],[],[]⟩,
   ⟨[63,449,578,1154],[],[(1792,2,202819785400656),(2688,1,153357869396496),(2816,0,153341763269136),(3136,1,149235455767056),(3328,0,149218343006736),(3584,3,114872025293136)]⟩,
   ⟨[63,449,578,3074],[],[(1664,4,202835892646416),(1792,4,202819786519056),(2688,4,153357869396496),(2816,4,153341763269136)]⟩,
   ⟨[63,449,1538,2114],[],[(2688,4,135834402828816),(2816,4,135818296701456),(3200,4,132742026375696),(3328,4,132725920248336)]⟩,
   ⟨[63,960,1089,2177],[],[(3328,5,149081439805701),(3584,5,148888166277381)]⟩]

set_option maxRecDepth 100000 in
private def c4astart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4aT : c4aT.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
  have hc4aTLLLLL : c4aTLLLLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLLLLR : c4aTLLLLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLLLL : c4aTLLLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLLLL
    exact E19B.Tree.all_node_of hc4aTLLLLL (by decide +kernel) hc4aTLLLLR
  have hc4aTLLLRL : c4aTLLLRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLLLRR : c4aTLLLRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLLLR : c4aTLLLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLLLR
    exact E19B.Tree.all_node_of hc4aTLLLRL (by decide +kernel) hc4aTLLLRR
  have hc4aTLLL : c4aTLLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLLL
    exact E19B.Tree.all_node_of hc4aTLLLL (by decide +kernel) hc4aTLLLR
  have hc4aTLLRLL : c4aTLLRLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLLRLR : c4aTLLRLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLLRL : c4aTLLRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLLRL
    exact E19B.Tree.all_node_of hc4aTLLRLL (by decide +kernel) hc4aTLLRLR
  have hc4aTLLRRL : c4aTLLRRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLLRRR : c4aTLLRRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLLRR : c4aTLLRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLLRR
    exact E19B.Tree.all_node_of hc4aTLLRRL (by decide +kernel) hc4aTLLRRR
  have hc4aTLLR : c4aTLLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLLR
    exact E19B.Tree.all_node_of hc4aTLLRL (by decide +kernel) hc4aTLLRR
  have hc4aTLL : c4aTLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLL
    exact E19B.Tree.all_node_of hc4aTLLL (by decide +kernel) hc4aTLLR
  have hc4aTLRLLL : c4aTLRLLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLRLLR : c4aTLRLLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLRLL : c4aTLRLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLRLL
    exact E19B.Tree.all_node_of hc4aTLRLLL (by decide +kernel) hc4aTLRLLR
  have hc4aTLRLRL : c4aTLRLRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLRLRR : c4aTLRLRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLRLR : c4aTLRLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLRLR
    exact E19B.Tree.all_node_of hc4aTLRLRL (by decide +kernel) hc4aTLRLRR
  have hc4aTLRL : c4aTLRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLRL
    exact E19B.Tree.all_node_of hc4aTLRLL (by decide +kernel) hc4aTLRLR
  have hc4aTLRRLL : c4aTLRRLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLRRLR : c4aTLRRLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLRRL : c4aTLRRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLRRL
    exact E19B.Tree.all_node_of hc4aTLRRLL (by decide +kernel) hc4aTLRRLR
  have hc4aTLRRRL : c4aTLRRRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLRRRR : c4aTLRRRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTLRRR : c4aTLRRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLRRR
    exact E19B.Tree.all_node_of hc4aTLRRRL (by decide +kernel) hc4aTLRRRR
  have hc4aTLRR : c4aTLRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLRR
    exact E19B.Tree.all_node_of hc4aTLRRL (by decide +kernel) hc4aTLRRR
  have hc4aTLR : c4aTLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTLR
    exact E19B.Tree.all_node_of hc4aTLRL (by decide +kernel) hc4aTLRR
  have hc4aTL : c4aTL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTL
    exact E19B.Tree.all_node_of hc4aTLL (by decide +kernel) hc4aTLR
  have hc4aTRLLLL : c4aTRLLLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRLLLR : c4aTRLLLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRLLL : c4aTRLLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRLLL
    exact E19B.Tree.all_node_of hc4aTRLLLL (by decide +kernel) hc4aTRLLLR
  have hc4aTRLLRL : c4aTRLLRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRLLRR : c4aTRLLRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRLLR : c4aTRLLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRLLR
    exact E19B.Tree.all_node_of hc4aTRLLRL (by decide +kernel) hc4aTRLLRR
  have hc4aTRLL : c4aTRLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRLL
    exact E19B.Tree.all_node_of hc4aTRLLL (by decide +kernel) hc4aTRLLR
  have hc4aTRLRLL : c4aTRLRLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRLRLR : c4aTRLRLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRLRL : c4aTRLRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRLRL
    exact E19B.Tree.all_node_of hc4aTRLRLL (by decide +kernel) hc4aTRLRLR
  have hc4aTRLRRL : c4aTRLRRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRLRRR : c4aTRLRRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRLRR : c4aTRLRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRLRR
    exact E19B.Tree.all_node_of hc4aTRLRRL (by decide +kernel) hc4aTRLRRR
  have hc4aTRLR : c4aTRLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRLR
    exact E19B.Tree.all_node_of hc4aTRLRL (by decide +kernel) hc4aTRLRR
  have hc4aTRL : c4aTRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRL
    exact E19B.Tree.all_node_of hc4aTRLL (by decide +kernel) hc4aTRLR
  have hc4aTRRLLL : c4aTRRLLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRRLLR : c4aTRRLLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRRLL : c4aTRRLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRRLL
    exact E19B.Tree.all_node_of hc4aTRRLLL (by decide +kernel) hc4aTRRLLR
  have hc4aTRRLRL : c4aTRRLRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRRLRR : c4aTRRLRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRRLR : c4aTRRLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRRLR
    exact E19B.Tree.all_node_of hc4aTRRLRL (by decide +kernel) hc4aTRRLRR
  have hc4aTRRL : c4aTRRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRRL
    exact E19B.Tree.all_node_of hc4aTRRLL (by decide +kernel) hc4aTRRLR
  have hc4aTRRRLL : c4aTRRRLL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRRRLR : c4aTRRRLR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRRRL : c4aTRRRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRRRL
    exact E19B.Tree.all_node_of hc4aTRRRLL (by decide +kernel) hc4aTRRRLR
  have hc4aTRRRRL : c4aTRRRRL.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRRRRR : c4aTRRRRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by decide +kernel
  have hc4aTRRRR : c4aTRRRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRRRR
    exact E19B.Tree.all_node_of hc4aTRRRRL (by decide +kernel) hc4aTRRRRR
  have hc4aTRRR : c4aTRRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRRR
    exact E19B.Tree.all_node_of hc4aTRRRL (by decide +kernel) hc4aTRRRR
  have hc4aTRR : c4aTRR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTRR
    exact E19B.Tree.all_node_of hc4aTRRL (by decide +kernel) hc4aTRRR
  have hc4aTR : c4aTR.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aTR
    exact E19B.Tree.all_node_of hc4aTRL (by decide +kernel) hc4aTRR
  have hc4aT : c4aT.all (E19C.rowD 12 6 4 2 1 1 2 c4aT) = true := by
    unfold c4aT
    exact E19B.Tree.all_node_of hc4aTL (by decide +kernel) hc4aTR
  exact hc4aT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4apre : c4apre.all (E19C.preQ 12 4 4 [4,0,12,2] c4apre c4aT) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c4astart : E19C.startP 12 6 c4apre c4astart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs hB hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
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
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x1, bx1, hx1⟩ := hB
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨g1, hg1⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hLg1, dg1, cg1⟩ := Finset.mem_filter.mp hg1
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have qg1 : q ≠ g1 := fun h => by subst h; omega
  have e_g1_l1 := free_ne dg1 il1
  have e_g1_l2 := free_ne dg1 il2
  have wsnd : [b, q, l1, l2, g1].Nodup := by
    simp [List.nodup_cons, e_g1_l1, e_g1_l2, ne_l1_l2, bl1, bl2, bg1, qb, ql1, ql2, qg1, Ne.symm e_g1_l1, Ne.symm e_g1_l2, Ne.symm ne_l1_l2, Ne.symm bl1, Ne.symm bl2, Ne.symm bg1, Ne.symm qb, Ne.symm ql1, Ne.symm ql2, Ne.symm qg1]
  refine E19C.solveW (by norm_num) (by norm_num) chk_c4apre chk_c4astart chk_c4aT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, g1] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> omega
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
