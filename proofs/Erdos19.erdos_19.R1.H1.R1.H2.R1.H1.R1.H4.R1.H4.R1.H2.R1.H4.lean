import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
Step H4 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1: a complete linear space on 12 points with a 6-point line `b`, all other lines of at most 4 points and one of exactly 4 points, a point of `b` on at least three 3-point lines, none missing `b`, t ≥ 4, has a proper colouring of its intersecting lines with 12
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
Here: bound f = 0; witness lines (phase rows): the 4-point line, three 3-point lines through one point of `b`, two through each of three further points. Each catalog row is checked by the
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

private abbrev c2cN := E19B.Tree.node

private abbrev c2cZ := E19B.Tree.leaf

private abbrev c2cU := E19B.unpack 12 8

set_option maxRecDepth 100000 in
private def c2cTLLLLL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x6208e8cacc6ac2a84a648462136ed0a6284130485803421241111088c08a209048c061054038207e02d) c2cZ)
 (c2cU 0x6c2e0ea8c84ca4642a8c6a84621730eca6840310c0352cf0a42680dc4858054092411110a0a209088c061054038207e04c) c2cZ)
 (c2cU 0x602ac8aeaccae68c284a6844621730eca42860f0c05530eca64802ecc0352d0ea26840e64858114092411050a0a209088c061054038207e06c) (c2cN c2cZ
 (c2cU 0xe0e6e2ca4c862c86a48c6a4218094052411110a0a029208c060854049038407e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLLLLR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x300acae8ae8ca86c428464621350cea68421384918034052111090c0c08a409108a062054038207e02d) c2cZ)
 (c2cU 0xeea20a2cca90ac8c86a48464621530eca4860326c0352f0ca4862118491530eca46820d44838214052111090c0a4091088862054038407e06c) c2cZ)
 (c2cU 0x40e28cea4ce8caec28a6a64642172f0ca6840302c0334d0ea68420e44838054092111410a0a209088c064051038407e04c) (c2cN c2cZ
 (c2cU 0x806c2ca8cac62ac6448a6482172cf0a6248130c05821403211141084a409108886085204c038207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLLLL : E19B.Tree :=
  c2cN c2cTLLLLL (c2cU 0x2cae40ca64ac8e8c686a42c68421530eca84620b1105730eca684206c885370eca48620344858094212110c0c10a2094064050838207e06b) c2cTLLLLR

set_option maxRecDepth 100000 in
private def c2cTLLLRL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x4028cacae48cc286a4a6684218034052111210c0a409088906085404a038207e00d) c2cZ)
 (c2cU 0xa0e2ace8e6ac8cec2846a844621730eca684031ec0334cf0a86421184a134d0ea68420c4483805409241121090a209088c061054038407e06c) c2cZ)
 (c2cU 0xc40acc24ec8c8a28a6864a6421370eca48620f9403730eca86402e88838212091110c0c04a1094064052048838407e04c) (c2cN c2cZ
 (c2cU 0x2e0acac8aa48a864c28c646218034112211090c0c20a4091088860454038207e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLLLRR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0xa2aeac4ac42c86c6a8864218114212091050c0c02a2094088864051048438207e00e) c2cZ)
 (c2cU 0x40ce0caeaa84ac8a28c68466421730cea642810c88534f0c86a4212a511809405241121090c20a109406084c038207e04c) c2cZ)
 (c2cU 0xe06a08ccac8a6acca468284642172ed0a862410c885350eca286410c5058094212051110c0c10a2094064048838207e04c) (c2cN c2cZ
 (c2cU 0x260acca8aa68a864c28c446218034112091210c0c20a4091088860454038207e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLLLR : E19B.Tree :=
  c2cN c2cTLLLRL (c2cU 0xec608cc6eac2ac8248aa46286414f12ca86402d51036f12ca86402d29038094212110c0c10a408a068254030818407e04c) c2cTLLLRR

set_option maxRecDepth 100000 in
private def c2cTLLL : E19B.Tree :=
  c2cN c2cTLLLL (c2cU 0x2604a0acca6e8cca8c8a42864621350cea648206f20572cf0a864206e88556f0ca486206e5058094111410a0c20a409106084c038207e06b) c2cTLLLR

set_option maxRecDepth 100000 in
private def c2cTLLRLL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x6c0e286ca8ca2ac848a46462152ed0a6840334491530eca64803324838094212111030c0c04a409108a060854038407e04d) c2cZ)
 (c2cU 0x260accaecc88a684ac2648642136f0ca846211740372ed0a86420c28858112051210c0c20a0894064051048838207e04c) c2cZ)
 (c2cU 0xe2602cca2e88a6e8ac446a64821530cea84602f740372d0ea48602f4c03805221141088a409088906105204c038407e04c) (c2cN c2cZ
 (c2cU 0x602ccac8c6a882a4c4a66842152f0ca682412ec038214112091050c0a4091088462054048838207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLLRLR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0xe40cac8eae84c864a2e86462156cf0a86421384a18094032211110c0c04a4092089060854038207e02d) c2cZ)
 (c2cU 0xc08a0e2aeea6ac82a486c648421530cea86420cc883350eca4680316503809405221141090c20a409106084c038407e04c) c2cZ)
 (c2cU 0x2c0c6cae6c8c8a8a4624a86421350eca846210d405350eca846210b40372d0e86a421048918092111210c0c20a0494064051048838207e06c) (c2cN c2cZ
 (c2cU 0x6024ca6e8ac882c4aac686421350eca8642132c038114212091050c0a2094088464050849038207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLLRL : E19B.Tree :=
  c2cN c2cTLLRLL (c2cU 0xec80644c6cc2aa82a468ac268414ed30a64820c910370f2ca24860c690570f2ca86402c49038094412050a0c10a208c068250834019007e06c) c2cTLLRLR

set_option maxRecDepth 100000 in
private def c2cTLLRRL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x2e0c86ecae68c648a2864a42136cf0a628412c485803421209141090c08a209048c064051038207e02d) c2cZ)
 (c2cU 0xcce20ae8aecaa90a26848464621730eca8640322c0334d0e86a4211849134ed0a86420be4838054092111210c0a4091088862054038407e06c) c2cZ)
 (c2cU 0x2606ccae6ea6c884ca2a48642136f0ca86420fd40374ed0a62840e68858092051210c0c20a1094064051048838207e04c) (c2cN c2cZ
 (c2cU 0xe20ae8ccaac8c26848a464621370cea648212e4858034212091110c0c08a409048a061054038207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLLRRR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x48a6e8ae66cae82c4a864218054112091210c0c08a409108a062054048438207e00e) c2cZ)
 (c2cU 0x2a0ace86e8acec6c6a48286442152f0ca864212852152f0ca48602ce50372ed0a468030a4838054092211110c0c10a089408a064038407e06c) c2cZ)
 (c2cU 0xa88c8ac8acca2c644a626481885441209120c08a409107024a02901c007e00c) (c2cN c2cZ
 (c2cU 0xe02ccae8c68a82a4c4a6684218034052211110c0a409088906085404a038207e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLLRR : E19B.Tree :=
  c2cN c2cTLLRRL (c2cU 0xec8086ec8cc2a8a24a6a4c286414cf30a64820df1036f12ca42860dc9056f12ca86402da9038094052410a0c10a208c068254030819007e06c) c2cTLLRRR

set_option maxRecDepth 100000 in
private def c2cTLLR : E19B.Tree :=
  c2cN c2cTLLRL (c2cU 0x2c0c6ac8eeac8eac6a4682846421530cea48620a5405530cea48602a340372ed0a864202c885530eca46820305058212091110c0c08a109406404a038207e08b) c2cTLLRR

set_option maxRecDepth 100000 in
private def c2cTLL : E19B.Tree :=
  c2cN c2cTLLL (c2cU 0x4e0acce2a4e8ecea828a68646421530eca4682041105730cea6842064c05730cea6840262c03370cea46820584858094212110c0a4092089060854038207e08b) c2cTLLR

set_option maxRecDepth 100000 in
private def c2cTLRLLL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x2e0ca8cc4c8ac86a42a8646218034052091110c0c08a4092089062054038207e00d) c2cZ)
 (c2cU 0xc0ce02ac86ae86a26a848644c21530cea84260f08858094052111410a0c20a409106084c038207e02c) c2cZ)
 (c2cU 0xe2a028ca28eace44c86a6c64821530cea84602f340372d0ea48602f2c038052411090a0a089408906105204c038407e04c) (c2cN c2cZ
 (c2cU 0x402cca4c6ee6628aca486842152f0ca864212cc038114212051090c0a409048a060854049038207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLRLLR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x300ca8caec8ac8a4626844621350ec86a42138491803405241111088c08a109208c062054038207e02d) c2cZ)
 (c2cU 0xc0640c2c8ea6e8a2a4868ac642172f0ca68420ca903350cea64802d64838094052111410a0c10a208c064050838407e04c) c2cZ)
 (c2cU 0xc04a0e2e48aeac828a46c866421730cea68420ea883350eca64802fe503809405241121090c10a209406084c038407e04c) (c2cN c2cZ
 (c2cU 0x20282ce8caacca486a646482174ed0a6248132c05821403241111084a109408886085204c038207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLRLL : E19B.Tree :=
  c2cN c2cTLRLLL (c2cU 0x4c2606e8ac6c4a8ec286aca84421530eca86420bd805530eca86402bb80334f0ca468203c50574ed0a486203c4854112091210c0c08a109408a064038207e08b) c2cTLRLLR

set_option maxRecDepth 100000 in
private def c2cTLRLRL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x240ace64cc8ae8ca42a8646218034052111090c0c08a4092089062054038207e00d) c2cZ)
 (c2cU 0xae0eac28cb0ca82486864a6421370eca6842121403730cea86421188a1750eca46802c08838092211110c0c04a1094064052048838407e06c) c2cZ)
 (c2cU 0x6ae20ce86ceaa8ec2a848464621730eca86402fac0334f0ca86420e04838054092111210c0a4090889062054038407e04c) (c2cN c2cZ
 (c2cU 0xc086c2e8caea2a468a4c684218094052411110a0a109208c060854048238407e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLRLRR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x42c48caa882a6eac46684218214112091050c0c02a4090889062054048438207e00e) c2cZ)
 (c2cU 0x2aec08ac6aee6c86ca842844621730eca684210888334f0ca86421284a1350eca64802d84838094052211110c0c10a4092060854038407e06c) c2cZ)
 (c2cU 0xe2c026c2a8c8ae68a644ca6482134cf0a648210f40374ed0a468210ec038052411090a0a089408906205104c038207e04c) (c2cN c2cZ
 (c2cU 0x8026cacaecc8c24a684a68421803405241121090a109088c06085404a038207e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLRLR : E19B.Tree :=
  c2cN c2cTLRLRL (c2cU 0x24086cae64ac8aac8624c8642134f0ca84620d94038212111090c0c10a0894064052048438207e02c) c2cTLRLRR

set_option maxRecDepth 100000 in
private def c2cTLRL : E19B.Tree :=
  c2cN c2cTLRLL (c2cU 0xe8c08ec4c48ec2aeca2a466a2864130f4ca864209910530f4ca864029710350f2ca684209490550f2ca684029290350f2ca684208889150cf2a86420248858094112210c0c20a4068254031018807e0cb) c2cTLRLR

set_option maxRecDepth 100000 in
private def c2cTLRRLL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x2c0ace6c8c8668ca4284a462136d0ea64821344898034112091210c0c20a4090889060454038207e02d) c2cZ)
 (c2cU 0xc204aacc48eac88a4626c86421350eca468211d403750ec84a62118891750eca84602c88838052111210c0c20a0894064051048838407e06c) c2cZ)
 (c2cU 0x30c24e4ae42c46c8a86286a1885441209120c08a409107044902a01c007e00c) (c2cN c2cZ
 (c2cU 0x42068cac486aa268cc8644a2152f0ca846032e4838094212031110c0c04a4092089060854038407e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLRRLR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0xea0acac6ea68684ac28c46421530eca84621364858054092111210c0c10a409088a062054038207e02d) c2cZ)
 (c2cU 0x2cca068e50eac848a62684ac2152f0ca846212b80552f0ca846032980336f0ca84621044854112211090c0c08a109408a064052038207e06c) c2cZ)
 (c2cU 0x40ca8e2ceaacea42a68c8464621530eca246810cc05530eca4680306c0352ed084a62104491350eca84620e64858214092111050c0a4091088862054038207e08c) (c2cN c2cZ
 (c2cU 0x620ace6c8ca8c28a48a46462152f0ca82605304838094212111030c0c04a4092089060854038407e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLRRL : E19B.Tree :=
  c2cN c2cTLRRLL (c2cU 0x602c8acecaf06eaa248c864642172f0ca42860d0c0572f0ca64802ccc0352ed0a26840c24858114092051410a0a209088c064051038207e06c) c2cTLRRLR

set_option maxRecDepth 100000 in
private def c2cTLRRRL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x40cecac48ae8826caa6484621370ce8a642138c038094052111210c0a209408906405084a038207e02d) c2cZ)
 (c2cU 0xce640ca286e8cea28a46ca84621730eca4680324c0352ed0846a2118489530eca48620d2483821405241109090a089108c062054038407e06c) c2cZ)
 (c2cU 0xe20c6c86eac8caa486284a6421350eca486210140374f0ca86402e28838052211090c0c20a1094064051048838407e04c) (c2cN c2cZ
 (c2cU 0x60ca826caec82c48a846a64218094052211110c0a409028a060854049038407e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLRRRR : E19B.Tree :=
 (c2cN (c2cN c2cZ
 (c2cU 0x24c0ea86ce8a4c6c6a48286a42152f0ca46802ee50372ed0a48602ee4838054112091210c0c08a109408a064038407e04c) c2cZ)
 (c2cU 0x2408ccacec46a86a8c24a86421350eca48621134038052091210c0c20a1094064051048838207e02c) (c2cN c2cZ
 (c2cU 0x2a0eae6aea8ce8a462c844621803405241109090c08a109208c062054038207e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTLRRR : E19B.Tree :=
  c2cN c2cTLRRRL (c2cU 0xe6c0c4c4c6c2aea2a488a6268414f12ca64820e910370f4ca42860e690570f2ca86402e0903809441221084c20a108c068250834019007e06c) c2cTLRRRR

set_option maxRecDepth 100000 in
private def c2cTLRR : E19B.Tree :=
  c2cN c2cTLRRL (c2cU 0x460caeaca2eac8e862c8a8646241512eca648206b105712cea68420aea05712cea68402aca03714ce8a4620aa2a1316cea48620842858094212110c0c4092089060858234007e0ab) c2cTLRRR

set_option maxRecDepth 100000 in
private def c2cTLR : E19B.Tree :=
  c2cN c2cTLRL (c2cU 0xe8c0cea4c4acc2aa8e2a46682864130f4ca864207f10530f4ca864027d10350f6ca468207a90550f6ca46802789036d0f2a68420368858094412110a0c10a406825203081c007e0ab) c2cTLRR

set_option maxRecDepth 100000 in
private def c2cTL : E19B.Tree :=
  c2cN c2cTLL (c2cU 0xe8c0ce484e8cc2ae8a2a466a2864130f4ca864205510530f4ca864025310350f2ca648205090550f2ca648024e903712eca864203a8858094112210c0c20a4068254030819007e0ab) c2cTLR

set_option maxRecDepth 100000 in
private def c2cTRLLLL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x2c08a68e4a6c6eca82a84462172cf0a24609324838034052091110c0c08a4092089062054038407e02d) c2cZ)
 (c2cU 0xc0ae0e2c86cac8626a848644a21730cea86420ec883350eca46802fc5038094052111410a0c20a409106084c038407e04c) c2cZ)
 (c2cU 0x602aa8ecc6ac8ecc2a848464621530eca24680f0c05530eca46802eac03530eca84620dc4858214092111050c0a4090889062054038207e06c) (c2cN c2cZ
 (c2cU 0xe0c2caeac66c628a448a64821370eca624812cc05803421211141084a409088a06085104c038207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRLLLR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x2c0ca68ce68c68c4a2a84462152f0ca684033849172f0ca428072c483803405241111088c08a109208c062054038407e04d) c2cZ)
 (c2cU 0x40caae2cca8ee84286ac8464621530eca4862124c0352f0ca486211a4918214052111090c0a4091088862054038207e04c) c2cZ)
 (c2cU 0x6c3008aeece8a46428aca68642172f0ca6840300c0334ed0a42680e64858054092111410a0a209088c064051038207e04c) (c2cN c2cZ
 (c2cU 0x608a82e88cca2ca48c644a6218094052211110c0a4092088260854049038407e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRLLL : E19B.Tree :=
  c2cN c2cTRLLLL (c2cU 0x2eca0ae8cc66ea8ce6a842846421530cea86420b9805530cea86402b780374f0ca6482066505530cea84620aa4a134ed0a4682028485409221141090c10a089208c064038207e0ab) c2cTRLLLR

set_option maxRecDepth 100000 in
private def c2cTRLLRL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x2c08c68ae6ca6ac482a84462172d0ea42807304838034052111090c0c08a4092089062054038407e02d) c2cZ)
 (c2cU 0xe02ccea86cce6e86284aa844621730eca684031cc0334cf0a864211a4a152cf0a24680c6485805409241121090a209088c061054038207e06c) c2cZ)
 (c2cU 0x4e086cae6ea8acac8624c86421370eca48620fb4038212091110c0c04a1094064052048838207e02c) (c2cN c2cZ
 (c2cU 0xe40caca8ec48c864a28a646218054112211090c0c20a4091088860454038207e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRLLRR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0xc2ceaa88c8264aa4c6864218114212091050c0c02a2094088464051048838207e00e) c2cZ)
 (c2cU 0xe0c6eac8ecaac68a8c64248642152f0ca62840f0885350eca26840d04858114212091050c0c08a2094064051038207e04c) c2cZ)
 (c2cU 0xe2c026ca2c88b0e8a644ca6482152d0ea846030f403730cea486030ec038052411090a0a089408906205104c038407e04c) (c2cN c2cZ
 (c2cU 0xe60caaee88c6c864a28a446218054112091210c0c20a4091088860454038207e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRLLR : E19B.Tree :=
  c2cN c2cTRLLRL (c2cU 0x2408ccaec4c86a6a8c24a86421350eca46820d740372ed0a62840c68858092211110c0c20a1094064050448838207e04c) c2cTRLLRR

set_option maxRecDepth 100000 in
private def c2cTRLL : E19B.Tree :=
  c2cN c2cTRLLL (c2cU 0xe8c0cea6c6acc2aa8e2a46482864130f4ca684209110530f4ca684028f10350f6ca468208c90550f6ca468028a9036ed30a68420888916d2f0a86420268858094412110a0c20a406825103081c007e0cb) c2cTRLLR

set_option maxRecDepth 100000 in
private def c2cTRLRLL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x6208ccae6ac8c28a4a486642152f0c86a40334491809421241111082c04a109208c060854038407e02d) c2cZ)
 (c2cU 0xe8c0a4c2ac48eac2a466c88642152d0e8a64211b40552d0e8a640319403730cea864211ac05730cea8640318c038092211110c0a109408a064052048838207e08c) c2cZ)
 (c2cU 0xe2c024c2aa4ce6c68a4c8a6482134ed0a64820f7403750eca46820f2c03805221141088a409088906105204c038207e04c) (c2cN c2cZ
 (c2cU 0xc0acc2acaeca2a8644866482172cf0a642812ec05821403211141084a409088906085204c038207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRLRLR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x2a0acae90ac8c84a628646421370ec8a6403344838054092111210c0c10a409088a062054038407e02d) c2cZ)
 (c2cU 0xc0ce0a6e8ae6c8aa2486864c421530cea84260d0885809405221141090c20a409106084c038207e02c) c2cZ)
 (c2cU 0xe02cce8aaccaa8ea28466844621730eca428610cc05530eca6480308c0352f0ca84621044a1811409241121084a209088c061054038207e06c) (c2cN c2cZ
 (c2cU 0x20242ce4caacca648a868642172f0ca8426132c05821403211141084a089108c064052048838207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRLRL : E19B.Tree :=
  c2cN c2cTRLRLL (c2cU 0xca0ae2c8ccaca82486864a6421350eca68420d1405350eca68420cf4038212111090c0c10a0494064052048838207e04c) c2cTRLRLR

set_option maxRecDepth 100000 in
private def c2cTRLRRL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0xc064c2cea6ea2a684ac88462156ed0a8640338c038094052111210c0a209408906405084a038407e02d) c2cZ)
 (c2cU 0xc0cac28eeccaa8e2a6848464621730eca8640320c0334d0e86a4211a491530eca42860c24858054092111210c0a4091088862054038207e06c) c2cZ)
 (c2cU 0x2e06cca6a8cac88c4624a86421370eca86420ff40372ed0a62840dc8858092211050c0c20a1094064051048838207e04c) (c2cN c2cZ
 (c2cU 0x2c08eeaac8acac846268446218034212111090c0c08a2094088464051038207e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRLRRR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x28c4ec8ea4ac6826ac84621805403221141088c08a109208c06405104a038207e00e) c2cZ)
 (c2cU 0xea0eca86eec8ca6c6a48286442152f0ca864212a52152f0ca48620d050572ed0a468210c4858054092211110c0c10a089408a064038207e06c) c2cZ)
 (c2cU 0xe2068ace6c4c8aca8624a86421350eca4862111403750eca86402de8838052091210c0c20a1094064051048838407e04c) (c2cN c2cZ
 (c2cU 0x2c0ec68ce6ca6ac482a84462174f0ca4280732483803405241109090c08a109208c062054038407e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRLRR : E19B.Tree :=
  c2cN c2cTRLRRL (c2cU 0xe8c0c44ceac2a8c2a4668a2864150d2ea24680e71054f12ca86402e51036cf30a64820e29038094112410a0c04a208c068254030819007e06c) c2cTRLRRR

set_option maxRecDepth 100000 in
private def c2cTRLR : E19B.Tree :=
  c2cN c2cTRLRL (c2cU 0x2c0c68cae4eca6ec44a8628a6421530cea86420a9405530cea86402a740372f0ca486202a90556ed0a64820864858092211110c0c20a4089060854038207e08b) c2cTRLRR

set_option maxRecDepth 100000 in
private def c2cTRL : E19B.Tree :=
  c2cN c2cTRLL (c2cU 0x2f08c0a6ec2aac8ace64a4c8864213156ca8460277c053156ca8460275c0372d0ea486207380572d0ea4860271803370cea6842073405370cea6840271403570eca6482072c05570eca6480270c032091210c0a109408a064051048838207e10b) c2cTRLR

set_option maxRecDepth 100000 in
private def c2cTRRLLL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x802ccac66ac862ac448a8462152ed0a8624136c05530ec8a642134c03809411221141084a109208c06405084a038207e04d) c2cZ)
 (c2cU 0x2e064ca4ac8ea8864c2ca86421370eca4862115403730cea68420e68858212111050c0c10a0894064052048838207e04c) c2cZ)
 (c2cU 0xe24028c2aa8aca4ac8646c6482134cf0a64820f540374ed0a46820f4c038052411090a0a089408906105204c038207e04c) (c2cN c2cZ
 (c2cU 0xe0cac24ce8e8286ac846a64218094052111210c0a409028a060854049038407e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRRLLR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x4c0c28ea8ac42a6c88a46462136d0e8a6421384a18094052211110c0c02a4092089060854038207e02d) c2cZ)
 (c2cU 0x406e0cae8a6cc84c2a8684a642172f0ca46280d09058094052111410a0c10a208c064050838207e02c) c2cZ)
 (c2cU 0x406e0caeac48e8cc286a84a6421730cea46280f0885809405241121090c10a209406084c038207e02c) (c2cN c2cZ
 (c2cU 0x80ca26ea8c6c2c46a6488a4218094052411110a0a209028c060854049038407e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRRLL : E19B.Tree :=
  c2cN c2cTRRLLL (c2cU 0xe8c0868cc6c2a8e24a6a4c268414cf30a24680c310550f2ca86402bf1036d14ea64820c09038094412110a0c04a208c068250834019007e06c) c2cTRRLLR

set_option maxRecDepth 100000 in
private def c2cTRRLRL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0xe20acac8aa48a28c6864c4621370cea8462132485803421241109090c08a209048c061054038207e02d) c2cZ)
 (c2cU 0x4e0c8cac6ec86a6a8c24a86421370eca6842123403730cea864211a8a18092211110c0c04a1094064052048838207e04c) c2cZ)
 (c2cU 0x60acc2eac6e88ea28ac48464621730eca86402f8c0352f0ca42860e64858054092111210c0a4090889062054038207e04c) (c2cN c2cZ
 (c2cU 0xc068e2caa6e82a8464ca684218094052111210c0a409108a060854048238407e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRRLRR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0xa28ec86ca628c4c4a8a4621809411241121084c02a109408a06205084c038207e00e) c2cZ)
 (c2cU 0xeae60caeaecec86c86a42844621530eca482610c88534f0ca864212a4a18094052211110c0c10a4092060854038207e04c) c2cZ)
 (c2cU 0x2e264c4a64c2468cac8286a1885441209120c08a409107044a02901c007e00c) (c2cN c2cZ
 (c2cU 0x402ccac4c66a628aca48684218034052111210c0a409108886085404a038207e00d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRRLR : E19B.Tree :=
  c2cN c2cTRRLRL (c2cU 0xe0ca02ccaca88ac2a8648466421730eca86240d0905809421241111084c10a208c060854038207e02c) c2cTRRLRR

set_option maxRecDepth 100000 in
private def c2cTRRL : E19B.Tree :=
  c2cN c2cTRRLL (c2cU 0xe4c0aeaccead028ce828a6684246150f2ca648209d10550f2ca648029b10370f2ca46820a090570f2ca468029e9034d12ea6842088191712eca864202e1858094412110a0c10a208c068250834007e0cb) c2cTRRLR

set_option maxRecDepth 100000 in
private def c2cTRRRLL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0xe60caece8c86c86a4284a462152d0e846a21364898054112091210c0c20a4090889060454038207e02d) c2cZ)
 (c2cU 0x260a4caa48ac868c4a26c86421350eca468211f403750ec84a6211a8918052111210c0c20a0894064051048838207e04c) c2cZ)
 (c2cU 0xa86cacc8a6ca246c8a426481885441209120c08a409107024902a01c007e00c) (c2cN c2cZ
 (c2cU 0x240ca8ceac84c864a2e86462172d0ea826052c4838094052211110c0c20a4090289060854038407e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRRRLR : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x42ca64ea882caea4c6864218114212091050c0c02a049408a064050849038207e00e) c2cZ)
 (c2cU 0xc06e0c2e8ac6c8a28a46a486421730cea864210688334f0c86a42128511350eca4680314503809405241121090c20a109406084c038407e06c) c2cZ)
 (c2cU 0xa02608cacc6aac8c2486a84642172f0ca86240f0905809421211141084c10a208c064050838207e02c) (c2cN c2cZ
 (c2cU 0x620cace8ea86a28c4864c462134d0ea8260532483809421241103090c04a109208c060854038407e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRRRL : E19B.Tree :=
  c2cN c2cTRRRLL (c2cU 0xc0cace28acaee8a2a6848464621530eca24680d0c05530eca46802cac03530eca82640c64858214092051110c0a4090889062054038207e06c) c2cTRRRLR

set_option maxRecDepth 100000 in
private def c2cTRRRRL : E19B.Tree :=
 (c2cN (c2cN (c2cN c2cZ
 (c2cU 0x2c0caaee884c486ca28a6462152ed086a4033849172d0ea248072e4838034052111090c0c08a409108a062054038407e04d) c2cZ)
 (c2cU 0xc0cecae8caceea8a28466844621730eca4682126c0352ed0846a211a489821405241109090a089108c062054038207e04c) c2cZ)
 (c2cU 0xca0c68ea6ca8ac2486a84c6421350eca48621034038052211090c0c20a1094064051048838207e02c) (c2cN c2cZ
 (c2cU 0x4028caeae48cc286a4a66842152f0ca6824130c038214112091050c0a4091088862054048438207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRRRRR : E19B.Tree :=
 (c2cN (c2cN c2cZ
 (c2cU 0x8ce08ca6ea4848646ace286a42152f0ca46820f050572ed0a48620f04858054112091210c0c08a109408a064038207e04c) c2cZ)
 (c2cU 0x4062cae8c64ce8ac2a868a44621730eca6840312c0334d0ea68420da4838054092411110a0a209088c061054038407e04c) (c2cN c2cZ
 (c2cU 0x280c868ca86aa6c84246ca42156cf0a6284132485803421211141088c08a209048c064051038207e02d) c2cZ))

set_option maxRecDepth 100000 in
private def c2cTRRRR : E19B.Tree :=
  c2cN c2cTRRRRL (c2cU 0x2606cca6cc88a68a4c24a86421350eca86420f1405350eca86420ef4038112091210c0c20a0494064051048838207e04c) c2cTRRRRR

set_option maxRecDepth 100000 in
private def c2cTRRR : E19B.Tree :=
  c2cN c2cTRRRL (c2cU 0xca02c6eac8ecaec866824a844261512eca8462069085712eca86420b4a05712eca86402b2a03714eca84620aa2a16f30ca4682032285809441211120c209108c060858234007e0ab) c2cTRRRR

set_option maxRecDepth 100000 in
private def c2cTRR : E19B.Tree :=
  c2cN c2cTRRL (c2cU 0xca0288cae4eae4ea84286ac66421530cea486203f085730eca8642082c05730eca8640280c0336f0ca4682056505809421241110a109408a06084c038207e08b) c2cTRRR

set_option maxRecDepth 100000 in
private def c2cTR : E19B.Tree :=
  c2cN c2cTRL (c2cU 0xec80cea4aec4c2aae824a6682864130f4ca684206110530f4ca684025f1034f16ca648205c9054f16ca648025a9034d0f2a8642038885809421241090c40a206825103081c007e0ab) c2cTRR

set_option maxRecDepth 100000 in
private def c2cT : E19B.Tree :=
  c2cN c2cTL (c2cU 0x2f0c60e48c2ac6eac848aac6864213156ca648024dc053156ca648024bc0352d0ea468204980552d0ea4680247803350cea8642049405350cea8640247403570eca6482044c05570eca6480242c032211090c0a109408a064051048838207e10b) c2cTR

set_option maxRecDepth 100000 in
private def c2cpre0 : List E19Cert.Row :=
  [⟨[63],[],[(449,1,205163983024656),(450,1,205163983024641),(452,1,205163983024161),(456,1,205163983012641),(464,1,205163982766881),(480,1,205163977851681),(705,1,205099558515216),(706,1,205099558515201),(708,1,205099558514721),(712,1,205099558503201),(720,1,205099558257441),(736,1,205099553342241),(833,1,205091505451536),(834,1,205091505451521),(836,1,205091505451041),(840,1,205091505439521),(848,1,205091505193761),(864,1,205091500278561),(897,1,205090750476816),(898,1,205090750476801),(900,1,205090750476321),(904,1,205090750464801),(912,1,205090750219041),(928,1,205090745303841),(960,2,205163983024656),(1217,1,203037974213136),(1218,1,203037974213121),(1220,1,203037974212641),(1224,1,203037974201121),(1232,1,203037973955361),(1248,1,203037969040161),(1345,1,203029921149456),(1346,1,203029921149441),(1348,1,203029921148961),(1352,1,203029921137441),(1360,1,203029920891681),(1376,1,203029915976481),(1409,1,203029166174736),(1410,1,203029166174721),(1412,1,203029166174241),(1416,1,203029166162721),(1424,1,203029165916961),(1440,1,203029161001761),(1472,2,204133190873616),(1601,1,202836647621136),(1602,1,202836647621121),(1604,1,202836647620641),(1608,1,202836647609121),(1616,1,202836647363361),(1632,1,202836642448161),(1665,1,202835892646416),(1666,1,202835892646401),(1668,1,202835892645921),(1672,1,202835892634401),(1680,1,202835892388641),(1696,1,202835887473441),(1728,2,204004341854736),(1793,1,202819786519056),(1794,1,202819786519041),(1796,1,202819786518561),(1800,1,202819786507041),(1808,1,202819786261281),(1824,1,202819781346081),(1856,2,203992262259216),(1920,2,203991255626256),(2241,1,153559950963216),(2242,1,153559950963201),(2244,1,153559950962721),(2248,1,153559950951201),(2256,1,153559950705441),(2272,1,153559945790241),(2369,1,153551897899536),(2370,1,153551897899521),(2372,1,153551897899041),(2376,1,153551897887521),(2384,1,153551897641761),(2400,1,153551892726561),(2433,1,153551142924816),(2434,1,153551142924801),(2436,1,153551142924321),(2440,1,153551142912801),(2448,1,153551142667041),(2464,1,153551137751841),(2496,2,171147842040336),(2625,1,153358624371216),(2626,1,153358624371201),(2628,1,153358624370721),(2632,1,153358624359201),(2640,1,153358624113441),(2656,1,153358619198241),(2689,1,153357869396496),(2690,1,153357869396481),(2692,1,153357869396001),(2696,1,153357869384481),(2704,1,153357869138721),(2720,1,153357864223521),(2752,2,171018993021456),(2817,1,153341763269136),(2818,1,153341763269121),(2820,1,153341763268641),(2824,1,153341763257121),(2832,1,153341763011361),(2848,1,153341758096161),(2880,2,171006913425936),(2944,2,171005906792976),(3137,1,149235455767056),(3138,1,149235455767041),(3140,1,149235455766561),(3144,1,149235455755041),(3152,1,149235455509281),(3168,1,149235450594081),(3201,1,149234700792336),(3202,1,149234700792321),(3204,1,149234700791841),(3208,1,149234700780321),(3216,1,149234700534561),(3232,1,149234695619361),(3264,2,167926616568336),(3329,1,149218594664976),(3330,1,149218594664961),(3332,1,149218594664481),(3336,1,149218594652961),(3344,1,149218594407201),(3360,1,149218589492001),(3392,2,167914536972816),(3456,2,167913530339856),(3585,1,148896472117776),(3586,1,148896472117761),(3588,1,148896472117281),(3592,1,148896472105761),(3600,1,148896471860001),(3616,1,148896466944801),(3648,2,167656838935056),(3712,2,167655832302096),(3840,2,167635699642896)]⟩,
   ⟨[63,449],[],[(578,3,205031107473921),(580,3,205031107473441),(584,3,205031107461921),(592,3,205031107216161),(608,3,205031102300961),(642,3,205030604157441),(644,3,205030604156961),(648,3,205030604145441),(656,3,205030603899681),(672,3,205030598984481),(770,3,205018524561921),(772,3,205018524561441),(776,3,205018524549921),(784,3,205018524304161),(800,3,205018519388961),(1090,3,201938731020801),(1092,3,201938731020321),(1096,3,201938731008801),(1104,3,201938730763041),(1120,3,201938725847841),(1154,3,201938227704321),(1156,3,201938227703841),(1160,3,201938227692321),(1168,3,201938227446561),(1184,3,201938222531361),(1282,3,201926148108801),(1284,3,201926148108321),(1288,3,201926148096801),(1296,3,201926147851041),(1312,3,201926142935841),(1537,4,201668450071056),(1538,5,201668450071041),(1540,5,201668450070561),(1544,5,201668450059041),(1552,5,201668449813281),(1568,5,201668444898081),(2114,3,135968033354241),(2116,3,135968033353761),(2120,3,135968033342241),(2128,3,135968033096481),(2144,3,135968028181281),(2178,3,135967530037761),(2180,3,135967530037281),(2184,3,135967530025761),(2192,3,135967529780001),(2208,3,135967524864801),(2306,3,135955450442241),(2308,3,135955450441761),(2312,3,135955450430241),(2320,3,135955450184481),(2336,3,135955445269281),(2561,4,135697752404496),(2562,5,135697752404481),(2564,5,135697752404001),(2568,5,135697752392481),(2576,5,135697752146721),(2592,5,135697747231521),(3073,4,130543791649296),(3074,5,130543791649281),(3076,5,130543791648801),(3080,5,130543791637281),(3088,5,130543791391521),(3104,5,130543786476321)]⟩,
   ⟨[63,960],[],[(1089,6,201938731020816),(1090,6,201938731020801),(1092,6,201938731020321),(1096,6,201938731008801),(1104,6,201938730763041),(1120,6,201938725847841),(1153,6,201938227704336),(1154,6,201938227704321),(1156,6,201938227703841),(1160,6,201938227692321),(1168,6,201938227446561),(1184,6,201938222531361),(1281,6,201926148108816),(1282,6,201926148108801),(1284,6,201926148108321),(1288,6,201926148096801),(1296,6,201926147851041),(1312,6,201926142935841),(1537,6,201668450071056),(1538,6,201668450071041),(1540,6,201668450070561),(1544,6,201668450059041),(1552,6,201668449813281),(1568,6,201668444898081),(2113,6,135968033354256),(2114,6,135968033354241),(2116,6,135968033353761),(2120,6,135968033342241),(2128,6,135968033096481),(2144,6,135968028181281),(2177,6,135967530037776),(2178,6,135967530037761),(2180,6,135967530037281),(2184,6,135967530025761),(2192,6,135967529780001),(2208,6,135967524864801),(2305,6,135955450442256),(2306,6,135955450442241),(2308,6,135955450441761),(2312,6,135955450430241),(2320,6,135955450184481),(2336,6,135955445269281),(2561,6,135697752404496),(2562,6,135697752404481),(2564,6,135697752404001),(2568,6,135697752392481),(2576,6,135697752146721),(2592,6,135697747231521),(3073,7,130543791649296),(3074,7,130543791649281),(3076,7,130543791648801),(3080,7,130543791637281),(3088,7,130543791391521),(3104,7,130543786476321)]⟩,
   ⟨[63,193,834],[],[(1281,8,135693724754181),(1537,8,135886998282501),(2305,8,201664422420741),(2561,8,201857695949061),(3073,9,186327362642181)]⟩,
   ⟨[63,193,1793],[],[]⟩,
   ⟨[63,193,1794],[],[(2305,9,201660144230661),(2561,9,201788993249541),(3073,9,202819785400581)]⟩,
   ⟨[63,193,1856],[],[(2305,10,201664422420741),(2561,10,201857695949061),(3073,10,203919280251141)]⟩,
   ⟨[63,193,3840],[],[]⟩,
   ⟨[63,833,1312,2592],[],[(224,11,186327363760656)]⟩,
   ⟨[63,449,1568,2336],[],[]⟩,
   ⟨[63,960,1312,2592],[],[]⟩,
   ⟨[63,449,608,1184,2336],[],[(642,12,167914536902976),(644,12,167914536903696),(648,12,167914536911376),(656,12,167914536972816),(770,12,151433942081856),(772,12,151433942082576),(776,12,151433942090256),(784,12,151433942151696),(1090,12,171005906723136),(1092,12,171005906723856),(1096,12,171005906731536),(1104,12,171005906792976),(1282,12,153495274725696),(1284,12,153495274726416),(1288,12,153495274734096),(1296,12,153495274795536),(1537,13,171139537248516),(1538,14,171139537248576),(1540,14,171139537249296),(1544,14,171139537256976),(1552,14,171139537318416),(2114,12,203987229024576),(2116,12,203987229025296),(2120,12,203987229032976),(2128,12,203987229094416),(2178,12,202957191848256),(2180,12,202957191848976),(2184,12,202957191856656),(2192,12,202957191918096),(2561,13,204132939145476),(2562,14,204132939145536),(2564,14,204132939146256),(2568,14,204132939153936),(2576,14,204132939215376),(3073,13,205163982954756),(3074,14,205163982954816),(3076,14,205163982955536),(3080,14,205163982963216),(3088,14,205163983024656)]⟩,
   ⟨[63,672,1217,1312,2144,3088],[],[(336,15,186347496419856),(400,16,202832621089296),(592,16,170112520040976),(784,17,185514507645456)]⟩,
   ⟨[63,464,608,1184,2336,3088],[],[]⟩,
   ⟨[63,449,608,1184,2336,3088],[],[(656,17,204129164341776),(784,17,171147842040336)]⟩,
   ⟨[63,224,833,1312,1552,2320,2592],[],[(386,18,151369517637936),(388,18,151369517638416),(392,18,151369517642256),(642,18,167926616564016),(644,18,167926616564496),(648,18,167926616568336),(1090,19,188606632436016),(1092,19,188606632436496),(1096,19,188606632440336),(1153,20,188606884094211),(1154,21,188606884094256),(1156,21,188606884094736),(1160,21,188606884098576),(2114,19,205163731362096),(2116,19,205163731362576),(2120,19,205163731366416),(2177,20,205163983020291),(2178,21,205163983020336),(2180,21,205163983020816),(2184,21,205163983024656),(3073,22,205163983020291),(3074,23,205163983020336),(3076,23,205163983020816),(3080,23,205163983024656)]⟩,
   ⟨[63,800,1184,1345,1552,2144,2320],[],[(194,24,185506454577456),(196,24,185506454577936),(200,24,185506454581776),(386,25,134739941138736),(388,25,134739941139216),(392,25,134739941143056),(578,26,184410482942256),(580,26,184410482942736),(584,26,184410482946576),(641,27,184415264448771),(642,28,184415264448816),(644,28,184415264449296),(648,28,184415264453136),(2177,29,204129164337411),(2178,30,204129164337456),(2180,30,204129164337936),(2184,30,204129164341776),(2561,31,204133190869251),(2562,32,204133190869296),(2564,32,204133190869776),(2568,32,204133190873616),(3074,33,205163983020336),(3076,33,205163983020816),(3080,33,205163983024656)]⟩,
   ⟨[63,449,800,1120,1296,2208,2576],[],[(578,34,134932459692336),(580,34,134932459692816),(584,34,134932459696656),(642,35,152529158807856),(644,35,152529158808336),(648,35,152529158812176),(1154,36,188671308603696),(1156,36,188671308604176),(1160,36,188671308608016),(1537,37,171147842035971),(1538,38,171147842036016),(1540,38,171147842036496),(1544,38,171147842040336),(2114,39,205099306852656),(2116,39,205099306853136),(2120,39,205099306856976),(2306,40,204004090192176),(2308,40,204004090192656),(2312,40,204004090196496),(3073,41,205163983020291),(3074,42,205163983020336),(3076,42,205163983020816),(3080,42,205163983024656)]⟩,
   ⟨[63,224,1312,1552,2184,2320,2592,3137],[],[(328,43,185385658565136),(584,44,183311743070736),(776,45,184415264453136)]⟩,
   ⟨[63,224,897,1312,1552,2184,2320,2592],[],[(328,43,204004090135056),(584,44,203025139642896),(1096,46,188671056949776)]⟩,
   ⟨[63,224,840,1312,1552,2184,2320,2592],[],[]⟩,
   ⟨[63,224,833,1312,1552,2184,2320,2592],[],[(1096,46,205099558515216)]⟩,
   ⟨[63,224,840,1312,1552,2320,2592,3080],[],[]⟩,
   ⟨[63,224,833,1312,1552,2320,2592,3080],[],[(392,45,170950541980176),(648,45,204129164341776)]⟩,
   ⟨[63,449,584,800,1120,1168,2208,2320],[],[(1288,43,135903105528336),(3080,47,204953848394256)]⟩,
   ⟨[63,224,1296,1568,2192,2336,2568,3137],[],[(328,48,184286415434256),(392,49,184217964392976),(1160,50,205027080942096)]⟩,
   ⟨[63,224,897,1296,1568,2192,2336,2568],[],[(328,48,202767441605136),(1096,51,188606632378896),(1160,52,205027080942096)]⟩,
   ⟨[63,416,712,1120,1552,2192,2312,2592],[],[]⟩,
   ⟨[63,416,705,1120,1552,2192,2312,2592],[],[(1160,53,186400344650256)]⟩,
   ⟨[63,712,800,1184,1552,2144,2192,2312],[],[]⟩,
   ⟨[63,705,800,1184,1552,2144,2192,2312],[],[(1096,51,204954099991056)]⟩,
   ⟨[63,672,840,1312,1552,2144,2320,3080],[],[]⟩,
   ⟨[63,672,833,1312,1552,2144,2320,3080],[],[(200,47,188533651550736),(392,49,170950541980176)]⟩,
   ⟨[63,800,1184,1345,1552,2144,2320,3080],[],[(200,43,205018524561936),(392,50,170950541918736),(584,52,204128660963856),(648,53,171147842040336)]⟩,
   ⟨[63,224,833,1296,1568,2192,2336,2568],[],[(392,49,202836647559696),(1096,51,205163983024656),(1160,54,205027080942096)]⟩,
   ⟨[63,416,705,1120,1552,2184,2320,2592],[],[(328,47,183186920522256),(776,45,203037974151696),(1288,55,186416450777616)]⟩,
   ⟨[63,449,800,1184,1552,2144,2184,2320],[],[(584,51,184410482946576),(1096,46,188525598425616),(1288,53,169855325258256)]⟩,
   ⟨[63,456,672,1312,1552,2144,2320,3080],[],[]⟩,
   ⟨[63,449,672,1312,1552,2144,2320,3080],[],[(584,55,188666778698256),(776,56,204133190812176)]⟩,
   ⟨[63,705,800,1184,1552,2144,2184,2320],[],[(328,47,200774559941136),(1096,46,204954099991056),(1288,55,169855325258256)]⟩]

set_option maxRecDepth 100000 in
private def c2cpre1 : List E19Cert.Row :=
  [⟨[63,672,1217,1312,1552,2144,2320,3080],[],[(328,45,169923524641296),(392,49,169923776299536),(584,53,188666778698256),(776,56,203037974213136)]⟩,
   ⟨[63,456,800,1120,1296,2208,2576,3080],[],[]⟩,
   ⟨[63,449,800,1120,1296,2208,2576,3080],[],[(584,54,171143312130576),(648,55,204133190873616)]⟩,
   ⟨[63,224,776,1168,1345,1568,2128,2336,3080],[],[(386,57,153354597777696),(388,57,153354597777936),(578,58,202960463413536),(580,58,202960463413776),(641,59,185369552437506),(642,60,185369552437536),(644,60,185369552437776),(2177,61,205091505389826),(2178,62,205091505389856),(2180,62,205091505390096),(2561,63,204124886151426),(2562,64,204124886151456),(2564,64,204124886151696)]⟩,
   ⟨[63,352,672,1217,1296,1544,2128,2184,3104],[],[(386,65,167656838934816),(388,65,167656838935056),(578,65,167913530278176),(580,65,167913530278416),(769,66,167926616568066),(770,67,167926616568096),(772,67,167926616568336),(2305,68,204004341793026),(2306,69,204004341793056),(2308,69,204004341793296),(2561,68,204132939215106),(2562,69,204132939215136),(2564,69,204132939215376)]⟩,
   ⟨[63,352,672,1217,1288,1552,2192,2568,3104],[],[(386,70,153483446796576),(388,70,153483446796816),(578,71,186609724244256),(580,71,186609724244496),(769,72,167926616506626),(770,73,167926616506656),(772,73,167926616506896),(2114,74,204132939153696),(2116,74,204132939153936),(2305,75,203037974151426),(2306,76,203037974151456),(2308,76,203037974151696)]⟩,
   ⟨[63,224,833,1096,1296,1568,2184,2336,2576],[],[(386,77,169843245723936),(388,77,169843245724176),(642,78,202961470107936),(644,78,202961470108176),(1153,79,188534406525186),(1154,80,188534406525216),(1156,80,188534406525456),(2114,81,205090750476576),(2116,81,205090750476816),(3073,82,188465703825666),(3074,83,188465703825696),(3076,83,188465703825936)]⟩,
   ⟨[63,224,584,897,1296,1568,2192,2336,3080],[],[(322,84,170873031242016),(324,84,170873031242256),(1089,85,170933429158146),(1090,86,170933429158176),(1092,86,170933429158416),(1154,87,188525850083616),(1156,87,188525850083856),(2113,88,203987229032706),(2114,89,203987229032736),(2116,89,203987229032976),(2562,90,205155426644256),(2564,90,205155426644496)]⟩,
   ⟨[63,352,672,1217,1296,1544,2120,2192,3104],[],[(386,91,167656838873376),(388,91,167656838873616),(578,91,167913530339616),(580,91,167913530339856),(769,92,167861940400386),(770,93,167861940400416),(772,93,167861940400656),(2305,94,204004090134786),(2306,95,204004090134816),(2308,95,204004090135056),(2561,94,204133190873346),(2562,95,204133190873376),(2564,95,204133190873616)]⟩,
   ⟨[63,416,608,1217,1288,1552,2192,2568,3104],[],[(322,96,167926616568096),(324,96,167926616568336),(642,97,185506454581536),(644,97,185506454581776),(769,98,167926616506626),(770,99,167926616506656),(772,99,167926616506896),(2114,100,204133190811936),(2116,100,204133190812176),(2305,101,203037974151426),(2306,102,203037974151456),(2308,102,203037974151696)]⟩,
   ⟨[63,608,1184,1296,1544,2184,2336,2576,3137],[],[(194,103,185506454520096),(196,103,185506454520336),(322,103,152529158811936),(324,103,152529158812176),(385,104,205031107473666),(386,105,205031107473696),(388,105,205031107473936),(641,106,151421862555906),(642,107,151421862555936),(644,107,151421862556176),(769,106,167926616506626),(770,107,167926616506656),(772,107,167926616506896)]⟩,
   ⟨[63,224,833,1096,1296,1568,2192,2336,2568],[],[(386,108,169843245723936),(388,108,169843245724176),(642,109,202957191856416),(644,109,202957191856656),(1153,110,188534406525186),(1154,111,188534406525216),(1156,111,188534406525456),(2114,112,205090750415136),(2116,112,205090750415376),(3073,113,188465703764226),(3074,114,188465703764256),(3076,114,188465703764496)]⟩,
   ⟨[63,608,897,1184,1296,1544,2184,2336,2576],[],[(194,115,204124886090016),(196,115,204124886090256),(322,115,171147590381856),(324,115,171147590382096),(1089,116,188671308607746),(1090,117,188671308607776),(1092,117,188671308608016),(2113,116,205159956431106),(2114,117,205159956431136),(2116,117,205159956431376),(3073,118,205163983024386),(3074,119,205163983024416),(3076,119,205163983024656)]⟩,
   ⟨[63,608,784,1160,1312,2208,2369,2568,3088],[],[(194,120,153547619647776),(196,120,153547619648016),(386,121,203935890813216),(388,121,203935890813456),(641,122,152521105748226),(642,123,152521105748256),(644,123,152521105748496),(1090,124,171143312191776),(1092,124,171143312192016),(1537,125,170113023357186),(1538,126,170113023357216),(1540,126,170113023357456)]⟩,
   ⟨[63,449,608,1184,1296,1544,2184,2336,2576],[],[(642,127,170113023357216),(644,127,170113023357456),(770,127,186609724244256),(772,127,186609724244496),(1090,128,188671308607776),(1092,128,188671308608016),(2114,128,205159956431136),(2116,128,205159956431376),(3073,129,205163983024386),(3074,130,205163983024416),(3076,130,205163983024656)]⟩,
   ⟨[63,449,608,784,1160,1312,2208,2568,3088],[],[(642,131,170113023295776),(644,131,170113023296016),(1090,132,171143312191776),(1092,132,171143312192016),(1537,133,170113023357186),(1538,134,170113023357216),(1540,134,170113023357456),(2114,135,205163982962976),(2116,135,205163982963216),(2306,136,205163982962976),(2308,136,205163982963216)]⟩,
   ⟨[63,449,800,1184,1296,1544,2144,2312,2576],[],[(578,137,170116798230816),(580,137,170116798231056),(642,137,186609724244256),(644,137,186609724244496),(1090,138,188671056888096),(1092,138,188671056888336),(2178,138,205163983024416),(2180,138,205163983024656),(3073,139,205163983024386),(3074,140,205163983024416),(3076,140,205163983024656)]⟩,
   ⟨[63,328,656,800,1120,1540,2208,2320,2625,3080],[],[(196,0,135831131202576),(388,2,166626046784016)]⟩,
   ⟨[63,328,656,800,1120,1409,1540,2208,2320,3080],[],[(196,0,183173834293776),(2116,1,202831614394896)]⟩,
   ⟨[63,452,656,800,1096,1184,1296,2144,2312,2564],[],[]⟩,
   ⟨[63,449,656,800,1096,1184,1296,2144,2312,2564],[],[]⟩,
   ⟨[63,400,608,1220,1312,1544,2120,2208,2564,3088],[],[]⟩,
   ⟨[63,400,608,1217,1312,1544,2120,2208,2564,3088],[],[(324,1,204128660963856)]⟩,
   ⟨[63,416,708,784,1096,1568,2144,2192,2568,3076],[],[]⟩,
   ⟨[63,416,705,784,1096,1568,2144,2192,2568,3076],[],[(324,2,205159453114896)]⟩,
   ⟨[63,392,592,800,1184,1345,1544,2144,2320,3076],[],[(196,4,185502176387856),(644,5,132738754818576)]⟩,
   ⟨[63,452,592,648,800,1120,1296,2208,2312,3076],[],[]⟩,
   ⟨[63,449,592,648,800,1120,1296,2208,2312,3076],[],[]⟩,
   ⟨[63,416,708,784,1120,1544,2120,2192,2592,3076],[],[]⟩,
   ⟨[63,416,705,784,1120,1544,2120,2192,2592,3076],[],[(324,5,205159453176336)]⟩,
   ⟨[63,224,784,1156,1288,1568,2192,2336,2568,3137],[],[(324,2,151369517515536),(580,5,151433942021136)]⟩,
   ⟨[63,352,705,784,1160,1568,2116,2208,2568,3088],[],[(388,5,205091505320976),(1284,6,188606883968016)]⟩,
   ⟨[63,452,648,800,1120,1296,2208,2312,2576,3076],[],[]⟩,
   ⟨[63,449,648,800,1120,1296,2208,2312,2576,3076],[],[(580,3,204132939084816)]⟩,
   ⟨[63,416,705,784,1120,1544,2120,2180,2592,3088],[],[(324,2,205090750350096),(1284,3,188606883968016)]⟩,
   ⟨[63,452,608,784,1184,1288,2184,2336,2564,3088],[],[]⟩,
   ⟨[63,449,608,784,1184,1288,2184,2336,2564,3088],[],[(1092,6,205163982894096)]⟩,
   ⟨[63,449,656,800,1096,1184,1296,2144,2308,2568],[],[(580,5,184414761132816),(1540,6,170117049827856)]⟩,
   ⟨[63,328,400,705,800,1120,1540,2208,2576,3080],[],[(2116,1,205159453107216),(2308,3,204004090135056)]⟩,
   ⟨[63,452,608,1168,1312,1544,2120,2208,2320,2564],[],[]⟩]

set_option maxRecDepth 100000 in
private def c2cpre2 : List E19Cert.Row :=
  [⟨[63,449,608,1168,1312,1544,2120,2208,2320,2564],[],[(1092,17,205159453172496)]⟩,
   ⟨[63,608,897,1168,1312,1544,2120,2208,2320,2564],[],[(196,5,201788742705936),(324,1,201800822236176),(1092,17,205090750476816)]⟩,
   ⟨[63,452,672,1104,1312,1544,2144,2184,2320,3076],[],[]⟩,
   ⟨[63,449,672,1104,1312,1544,2144,2184,2320,3076],[],[(580,3,188662752166416),(772,6,188671056888336)]⟩,
   ⟨[63,449,656,800,1096,1184,1284,2144,2320,2568],[],[(580,8,184414761132816),(2180,9,201934704485136)]⟩,
   ⟨[63,452,608,776,1168,1312,2120,2208,2576,3076],[],[]⟩,
   ⟨[63,449,608,776,1168,1312,2120,2208,2576,3076],[],[(644,12,186605697643536)]⟩,
   ⟨[63,400,705,800,1120,1544,2120,2208,2564,3088],[],[(324,9,205159453049616),(1156,10,205091505324816),(1284,11,205099306856976)]⟩,
   ⟨[63,452,584,800,1184,1296,2144,2184,2576,3076],[],[]⟩,
   ⟨[63,449,584,800,1184,1296,2144,2184,2576,3076],[],[(644,11,186601419584016)]⟩,
   ⟨[63,416,705,776,1104,1568,2144,2192,2564,3080],[],[(324,8,205090750472976),(1156,10,188667282072336),(1284,12,205099558446096)]⟩,
   ⟨[63,400,592,800,1184,1345,1544,2144,2312,3076],[],[(196,0,185502176264976),(644,8,132738754818576)]⟩,
   ⟨[63,452,592,648,800,1120,1288,2208,2320,3076],[],[]⟩,
   ⟨[63,449,592,648,800,1120,1288,2208,2320,3076],[],[]⟩,
   ⟨[63,352,708,784,1184,1544,2120,2192,2592,3076],[],[]⟩,
   ⟨[63,352,705,784,1184,1544,2120,2192,2592,3076],[],[(388,8,205159956431376)]⟩,
   ⟨[63,449,656,800,1092,1184,1288,2144,2320,2568],[],[(2180,1,201934704485136)]⟩,
   ⟨[63,392,672,833,1312,1552,2144,2320,2564,3080],[],[(196,1,205163983020816),(1092,10,188606884029456),(1156,14,188538433053456)]⟩,
   ⟨[63,452,648,800,1184,1296,2144,2312,2576,3076],[],[]⟩,
   ⟨[63,449,648,800,1184,1296,2144,2312,2576,3076],[],[(580,13,203037974086416)]⟩,
   ⟨[63,416,705,784,1120,1544,2116,2184,2592,3088],[],[(1156,10,205159956362256),(1284,13,188671308481296)]⟩,
   ⟨[63,452,672,784,1120,1288,2184,2336,2564,3088],[],[]⟩,
   ⟨[63,449,672,784,1120,1288,2184,2336,2564,3088],[],[(1156,14,205099558388496)]⟩,
   ⟨[63,392,580,800,1184,1345,1552,2144,2320,3080],[],[(2180,9,202832621027856)]⟩,
   ⟨[63,224,772,1160,1312,1552,2192,2312,2592,3140],[],[]⟩,
   ⟨[63,224,772,1160,1312,1552,2192,2312,2592,3137],[],[]⟩,
   ⟨[63,416,656,836,1288,1568,2144,2320,2568,3076],[],[]⟩,
   ⟨[63,416,656,833,1288,1568,2144,2320,2568,3076],[],[(196,9,205099558453776)]⟩,
   ⟨[63,449,648,800,1096,1184,1296,2144,2308,2576],[],[(580,2,184410482816016),(1540,12,171147590382096)]⟩,
   ⟨[63,328,400,705,800,1184,1540,2144,2576,3080],[],[(2180,9,205159956423696),(2308,13,202973549703696)]⟩,
   ⟨[63,452,608,1160,1312,1552,2120,2208,2320,2564],[],[]⟩,
   ⟨[63,449,608,1160,1312,1552,2120,2208,2320,2564],[],[(1092,16,205155426583056)]⟩,
   ⟨[63,608,897,1160,1312,1552,2120,2208,2320,2564],[],[(196,2,201857193681936),(324,9,201800822236176),(1092,16,188598076060176)]⟩,
   ⟨[63,452,672,1104,1312,1544,2144,2192,2312,3076],[],[]⟩,
   ⟨[63,449,672,1104,1312,1544,2144,2192,2312,3076],[],[(580,13,188594049528336),(772,12,205163982963216)]⟩,
   ⟨[63,388,584,800,1184,1345,1552,2144,2320,3080],[],[(2564,10,185514507584016)]⟩,
   ⟨[63,608,900,1160,1312,1552,2116,2208,2320,2568],[],[]⟩,
   ⟨[63,608,897,1160,1312,1552,2116,2208,2320,2568],[],[]⟩,
   ⟨[63,608,900,1184,1296,1544,2184,2336,2576,3076],[],[]⟩,
   ⟨[63,608,897,1184,1296,1544,2184,2336,2576,3076],[],[(196,10,188594552844816),(324,10,205099306795536)]⟩]

set_option maxRecDepth 100000 in
private def c2cpre3 : List E19Cert.Row :=
  [⟨[63,449,644,800,1096,1184,1296,2144,2312,2576],[],[(3076,11,188671056819216)]⟩,
   ⟨[63,224,776,1168,1284,1568,2184,2336,2576,3137],[],[(580,8,151433942082576),(644,14,133833971479056)]⟩,
   ⟨[63,452,800,1184,1296,1544,2144,2192,2312,2564],[],[]⟩,
   ⟨[63,449,800,1184,1296,1544,2144,2192,2312,2564],[],[(1092,16,188671308604176)]⟩,
   ⟨[63,608,897,1168,1312,1544,2120,2208,2308,2576],[],[(196,8,201788742640656),(1092,16,205086723941136)]⟩,
   ⟨[63,708,800,1184,1288,1552,2144,2192,2568,3076],[],[]⟩,
   ⟨[63,705,800,1184,1288,1552,2144,2192,2568,3076],[],[(324,11,205099558446096),(388,14,188534406525456)]⟩,
   ⟨[63,449,672,776,1168,1312,2144,2308,2576,3080],[],[(580,11,186609472643856),(1092,3,205163983020816),(1540,15,204133190746896)]⟩,
   ⟨[63,449,608,1160,1312,1552,2116,2208,2320,2568],[],[(644,3,186605697770256),(772,11,204132939088656)]⟩,
   ⟨[63,452,608,1184,1296,1544,2184,2336,2576,3076],[],[]⟩,
   ⟨[63,449,608,1184,1296,1544,2184,2336,2576,3076],[],[(644,15,186605697647376),(772,15,170117049885456)]⟩,
   ⟨[63,449,800,1184,1296,1544,2144,2184,2308,2576],[],[(580,6,186609472520976),(644,14,185514507514896),(1092,16,205163731235856)]⟩,
   ⟨[63,449,608,1168,1312,1544,2120,2208,2308,2576],[],[(644,13,185506454451216),(1092,16,188666778690576)]⟩,
   ⟨[63,452,800,1184,1288,1552,2144,2192,2568,3076],[],[]⟩,
   ⟨[63,449,800,1184,1288,1552,2144,2192,2568,3076],[],[(580,7,188662752166416),(644,15,204129164272656)]⟩,
   ⟨[63,449,608,776,1168,1312,2116,2208,2576,3080],[],[(644,6,204124886024976),(1540,7,205163982955536)]⟩,
   ⟨[63,449,608,776,1168,1312,2208,2308,2576,3080],[],[(644,14,203029921018896),(1092,13,205099306787856),(1540,15,186609724175376)]⟩,
   ⟨[63,449,672,776,1120,1296,2180,2336,2576,3080],[],[(580,12,186609472520976),(1540,15,171147841978896)]⟩,
   ⟨[63,449,800,1184,1296,1544,2144,2180,2312,2576],[],[(580,12,204133190746896),(1092,17,205163982955536)]⟩,
   ⟨[63,452,800,1184,1296,1544,2144,2312,2576,3076],[],[]⟩,
   ⟨[63,449,800,1184,1296,1544,2144,2312,2576,3076],[],[(580,15,188671056888336),(644,15,205163983024656)]⟩]

private def c2cpre : List E19Cert.Row :=
  c2cpre0 ++ c2cpre1 ++ c2cpre2 ++ c2cpre3

set_option maxRecDepth 100000 in
private def c2cstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2cT : c2cT.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
  have hc2cTLLLLL : c2cTLLLLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLLLLR : c2cTLLLLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLLLL : c2cTLLLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLLLL
    exact E19B.Tree.all_node_of hc2cTLLLLL (by decide +kernel) hc2cTLLLLR
  have hc2cTLLLRL : c2cTLLLRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLLLRR : c2cTLLLRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLLLR : c2cTLLLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLLLR
    exact E19B.Tree.all_node_of hc2cTLLLRL (by decide +kernel) hc2cTLLLRR
  have hc2cTLLL : c2cTLLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLLL
    exact E19B.Tree.all_node_of hc2cTLLLL (by decide +kernel) hc2cTLLLR
  have hc2cTLLRLL : c2cTLLRLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLLRLR : c2cTLLRLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLLRL : c2cTLLRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLLRL
    exact E19B.Tree.all_node_of hc2cTLLRLL (by decide +kernel) hc2cTLLRLR
  have hc2cTLLRRL : c2cTLLRRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLLRRR : c2cTLLRRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLLRR : c2cTLLRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLLRR
    exact E19B.Tree.all_node_of hc2cTLLRRL (by decide +kernel) hc2cTLLRRR
  have hc2cTLLR : c2cTLLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLLR
    exact E19B.Tree.all_node_of hc2cTLLRL (by decide +kernel) hc2cTLLRR
  have hc2cTLL : c2cTLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLL
    exact E19B.Tree.all_node_of hc2cTLLL (by decide +kernel) hc2cTLLR
  have hc2cTLRLLL : c2cTLRLLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLRLLR : c2cTLRLLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLRLL : c2cTLRLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLRLL
    exact E19B.Tree.all_node_of hc2cTLRLLL (by decide +kernel) hc2cTLRLLR
  have hc2cTLRLRL : c2cTLRLRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLRLRR : c2cTLRLRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLRLR : c2cTLRLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLRLR
    exact E19B.Tree.all_node_of hc2cTLRLRL (by decide +kernel) hc2cTLRLRR
  have hc2cTLRL : c2cTLRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLRL
    exact E19B.Tree.all_node_of hc2cTLRLL (by decide +kernel) hc2cTLRLR
  have hc2cTLRRLL : c2cTLRRLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLRRLR : c2cTLRRLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLRRL : c2cTLRRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLRRL
    exact E19B.Tree.all_node_of hc2cTLRRLL (by decide +kernel) hc2cTLRRLR
  have hc2cTLRRRL : c2cTLRRRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLRRRR : c2cTLRRRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTLRRR : c2cTLRRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLRRR
    exact E19B.Tree.all_node_of hc2cTLRRRL (by decide +kernel) hc2cTLRRRR
  have hc2cTLRR : c2cTLRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLRR
    exact E19B.Tree.all_node_of hc2cTLRRL (by decide +kernel) hc2cTLRRR
  have hc2cTLR : c2cTLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTLR
    exact E19B.Tree.all_node_of hc2cTLRL (by decide +kernel) hc2cTLRR
  have hc2cTL : c2cTL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTL
    exact E19B.Tree.all_node_of hc2cTLL (by decide +kernel) hc2cTLR
  have hc2cTRLLLL : c2cTRLLLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRLLLR : c2cTRLLLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRLLL : c2cTRLLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRLLL
    exact E19B.Tree.all_node_of hc2cTRLLLL (by decide +kernel) hc2cTRLLLR
  have hc2cTRLLRL : c2cTRLLRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRLLRR : c2cTRLLRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRLLR : c2cTRLLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRLLR
    exact E19B.Tree.all_node_of hc2cTRLLRL (by decide +kernel) hc2cTRLLRR
  have hc2cTRLL : c2cTRLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRLL
    exact E19B.Tree.all_node_of hc2cTRLLL (by decide +kernel) hc2cTRLLR
  have hc2cTRLRLL : c2cTRLRLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRLRLR : c2cTRLRLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRLRL : c2cTRLRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRLRL
    exact E19B.Tree.all_node_of hc2cTRLRLL (by decide +kernel) hc2cTRLRLR
  have hc2cTRLRRL : c2cTRLRRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRLRRR : c2cTRLRRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRLRR : c2cTRLRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRLRR
    exact E19B.Tree.all_node_of hc2cTRLRRL (by decide +kernel) hc2cTRLRRR
  have hc2cTRLR : c2cTRLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRLR
    exact E19B.Tree.all_node_of hc2cTRLRL (by decide +kernel) hc2cTRLRR
  have hc2cTRL : c2cTRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRL
    exact E19B.Tree.all_node_of hc2cTRLL (by decide +kernel) hc2cTRLR
  have hc2cTRRLLL : c2cTRRLLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRRLLR : c2cTRRLLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRRLL : c2cTRRLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRRLL
    exact E19B.Tree.all_node_of hc2cTRRLLL (by decide +kernel) hc2cTRRLLR
  have hc2cTRRLRL : c2cTRRLRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRRLRR : c2cTRRLRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRRLR : c2cTRRLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRRLR
    exact E19B.Tree.all_node_of hc2cTRRLRL (by decide +kernel) hc2cTRRLRR
  have hc2cTRRL : c2cTRRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRRL
    exact E19B.Tree.all_node_of hc2cTRRLL (by decide +kernel) hc2cTRRLR
  have hc2cTRRRLL : c2cTRRRLL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRRRLR : c2cTRRRLR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRRRL : c2cTRRRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRRRL
    exact E19B.Tree.all_node_of hc2cTRRRLL (by decide +kernel) hc2cTRRRLR
  have hc2cTRRRRL : c2cTRRRRL.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRRRRR : c2cTRRRRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by decide +kernel
  have hc2cTRRRR : c2cTRRRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRRRR
    exact E19B.Tree.all_node_of hc2cTRRRRL (by decide +kernel) hc2cTRRRRR
  have hc2cTRRR : c2cTRRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRRR
    exact E19B.Tree.all_node_of hc2cTRRRL (by decide +kernel) hc2cTRRRR
  have hc2cTRR : c2cTRR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTRR
    exact E19B.Tree.all_node_of hc2cTRRL (by decide +kernel) hc2cTRRR
  have hc2cTR : c2cTR.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cTR
    exact E19B.Tree.all_node_of hc2cTRL (by decide +kernel) hc2cTRR
  have hc2cT : c2cT.all (E19C.rowD 12 6 4 4096 0 4096 2 c2cT) = true := by
    unfold c2cT
    exact E19B.Tree.all_node_of hc2cTL (by decide +kernel) hc2cTR
  exact hc2cT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2cpre : c2cpre.all (E19C.phQ 12 6 4 10 [4,20,21,22,20,21,20,21,20,21] c2cpre c2cT) = true := by
  have h0 : c2cpre0.all (E19C.phQ 12 6 4 10 [4,20,21,22,20,21,20,21,20,21] c2cpre c2cT) = true := by decide +kernel
  have h1 : c2cpre1.all (E19C.phQ 12 6 4 10 [4,20,21,22,20,21,20,21,20,21] c2cpre c2cT) = true := by decide +kernel
  have h2 : c2cpre2.all (E19C.phQ 12 6 4 10 [4,20,21,22,20,21,20,21,20,21] c2cpre c2cT) = true := by decide +kernel
  have h3 : c2cpre3.all (E19C.phQ 12 6 4 10 [4,20,21,22,20,21,20,21,20,21] c2cpre c2cT) = true := by decide +kernel
  have e : c2cpre = c2cpre0 ++ c2cpre1 ++ c2cpre2 ++ c2cpre3 := rfl
  refine (congrArg (fun l => List.all l (E19C.phQ 12 6 4 10 [4,20,21,22,20,21,20,21,20,21] c2cpre c2cT)) e).trans ?_
  simp only [List.all_append, h0, h1, h2, h3, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_c2cstart : E19C.startPh 12 6 c2cpre c2cstart = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hA hf ht
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 4096 0 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun _ _ S _ => E19C.card_le_big (by norm_num) S)
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T _ => E19C.card_le_n (by norm_num) T)
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  obtain ⟨x0, bx0, hx0⟩ := hA
  have x0T : x0 ∈ (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card) := Finset.mem_filter.mpr ⟨bx0, by omega⟩
  have cE : 2 < ((b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).erase x0).card := by
    rw [Finset.card_erase_of_mem x0T]; omega
  obtain ⟨x1, m1, x2, m2, x3, m3, n12, n13, n23⟩ := Finset.two_lt_card.mp cE
  obtain ⟨h01, t1⟩ := Finset.mem_erase.mp m1
  obtain ⟨bx1, s1⟩ := Finset.mem_filter.mp t1
  obtain ⟨h02, t2⟩ := Finset.mem_erase.mp m2
  obtain ⟨bx2, s2⟩ := Finset.mem_filter.mp t2
  obtain ⟨h03, t3⟩ := Finset.mem_erase.mp m3
  obtain ⟨bx3, s3⟩ := Finset.mem_filter.mp t3
  obtain ⟨l1, hl1, l2, hl2, l3, hl3, ne_l1_l2, ne_l1_l3, ne_l2_l3⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (L.filter fun a => x0 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨hLl3, xl3, cl3⟩ := Finset.mem_filter.mp hl3
  obtain ⟨l4, hl4, l5, hl5, ne_l4_l5⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl4, xl4, cl4⟩ := Finset.mem_filter.mp hl4
  obtain ⟨hLl5, xl5, cl5⟩ := Finset.mem_filter.mp hl5
  obtain ⟨l6, hl6, l7, hl7, ne_l6_l7⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x2 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl6, xl6, cl6⟩ := Finset.mem_filter.mp hl6
  obtain ⟨hLl7, xl7, cl7⟩ := Finset.mem_filter.mp hl7
  obtain ⟨l8, hl8, l9, hl9, ne_l8_l9⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x3 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl8, xl8, cl8⟩ := Finset.mem_filter.mp hl8
  obtain ⟨hLl9, xl9, cl9⟩ := Finset.mem_filter.mp hl9
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx0
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx0
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have il3 := inter_single hlin hLl3 hb (Ne.symm bl3) xl3 bx0
  have ql3 : q ≠ l3 := fun h => by subst h; omega
  have bl4 : b ≠ l4 := fun h => by subst h; omega
  have il4 := inter_single hlin hLl4 hb (Ne.symm bl4) xl4 bx1
  have ql4 : q ≠ l4 := fun h => by subst h; omega
  have bl5 : b ≠ l5 := fun h => by subst h; omega
  have il5 := inter_single hlin hLl5 hb (Ne.symm bl5) xl5 bx1
  have ql5 : q ≠ l5 := fun h => by subst h; omega
  have bl6 : b ≠ l6 := fun h => by subst h; omega
  have il6 := inter_single hlin hLl6 hb (Ne.symm bl6) xl6 bx2
  have ql6 : q ≠ l6 := fun h => by subst h; omega
  have bl7 : b ≠ l7 := fun h => by subst h; omega
  have il7 := inter_single hlin hLl7 hb (Ne.symm bl7) xl7 bx2
  have ql7 : q ≠ l7 := fun h => by subst h; omega
  have bl8 : b ≠ l8 := fun h => by subst h; omega
  have il8 := inter_single hlin hLl8 hb (Ne.symm bl8) xl8 bx3
  have ql8 : q ≠ l8 := fun h => by subst h; omega
  have bl9 : b ≠ l9 := fun h => by subst h; omega
  have il9 := inter_single hlin hLl9 hb (Ne.symm bl9) xl9 bx3
  have ql9 : q ≠ l9 := fun h => by subst h; omega
  have e_l1_l4 := ne_of_point il1 il4 (Ne.symm h01)
  have e_l1_l5 := ne_of_point il1 il5 (Ne.symm h01)
  have e_l2_l4 := ne_of_point il2 il4 (Ne.symm h01)
  have e_l2_l5 := ne_of_point il2 il5 (Ne.symm h01)
  have e_l3_l4 := ne_of_point il3 il4 (Ne.symm h01)
  have e_l3_l5 := ne_of_point il3 il5 (Ne.symm h01)
  have e_l1_l6 := ne_of_point il1 il6 (Ne.symm h02)
  have e_l1_l7 := ne_of_point il1 il7 (Ne.symm h02)
  have e_l2_l6 := ne_of_point il2 il6 (Ne.symm h02)
  have e_l2_l7 := ne_of_point il2 il7 (Ne.symm h02)
  have e_l3_l6 := ne_of_point il3 il6 (Ne.symm h02)
  have e_l3_l7 := ne_of_point il3 il7 (Ne.symm h02)
  have e_l1_l8 := ne_of_point il1 il8 (Ne.symm h03)
  have e_l1_l9 := ne_of_point il1 il9 (Ne.symm h03)
  have e_l2_l8 := ne_of_point il2 il8 (Ne.symm h03)
  have e_l2_l9 := ne_of_point il2 il9 (Ne.symm h03)
  have e_l3_l8 := ne_of_point il3 il8 (Ne.symm h03)
  have e_l3_l9 := ne_of_point il3 il9 (Ne.symm h03)
  have e_l4_l6 := ne_of_point il4 il6 n12
  have e_l4_l7 := ne_of_point il4 il7 n12
  have e_l5_l6 := ne_of_point il5 il6 n12
  have e_l5_l7 := ne_of_point il5 il7 n12
  have e_l4_l8 := ne_of_point il4 il8 n13
  have e_l4_l9 := ne_of_point il4 il9 n13
  have e_l5_l8 := ne_of_point il5 il8 n13
  have e_l5_l9 := ne_of_point il5 il9 n13
  have e_l6_l8 := ne_of_point il6 il8 n23
  have e_l6_l9 := ne_of_point il6 il9 n23
  have e_l7_l8 := ne_of_point il7 il8 n23
  have e_l7_l9 := ne_of_point il7 il9 n23
  have wsnd : [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9].Nodup := by
    simp [List.nodup_cons, e_l1_l4, e_l1_l5, e_l2_l4, e_l2_l5, e_l3_l4, e_l3_l5, e_l1_l6, e_l1_l7, e_l2_l6, e_l2_l7, e_l3_l6, e_l3_l7, e_l1_l8, e_l1_l9, e_l2_l8, e_l2_l9, e_l3_l8, e_l3_l9, e_l4_l6, e_l4_l7, e_l5_l6, e_l5_l7, e_l4_l8, e_l4_l9, e_l5_l8, e_l5_l9, e_l6_l8, e_l6_l9, e_l7_l8, e_l7_l9, ne_l1_l2, ne_l1_l3, ne_l2_l3, ne_l4_l5, ne_l6_l7, ne_l8_l9, bl1, bl2, bl3, bl4, bl5, bl6, bl7, bl8, bl9, qb, ql1, ql2, ql3, ql4, ql5, ql6, ql7, ql8, ql9, Ne.symm e_l1_l4, Ne.symm e_l1_l5, Ne.symm e_l2_l4, Ne.symm e_l2_l5, Ne.symm e_l3_l4, Ne.symm e_l3_l5, Ne.symm e_l1_l6, Ne.symm e_l1_l7, Ne.symm e_l2_l6, Ne.symm e_l2_l7, Ne.symm e_l3_l6, Ne.symm e_l3_l7, Ne.symm e_l1_l8, Ne.symm e_l1_l9, Ne.symm e_l2_l8, Ne.symm e_l2_l9, Ne.symm e_l3_l8, Ne.symm e_l3_l9, Ne.symm e_l4_l6, Ne.symm e_l4_l7, Ne.symm e_l5_l6, Ne.symm e_l5_l7, Ne.symm e_l4_l8, Ne.symm e_l4_l9, Ne.symm e_l5_l8, Ne.symm e_l5_l9, Ne.symm e_l6_l8, Ne.symm e_l6_l9, Ne.symm e_l7_l8, Ne.symm e_l7_l9, Ne.symm ne_l1_l2, Ne.symm ne_l1_l3, Ne.symm ne_l2_l3, Ne.symm ne_l4_l5, Ne.symm ne_l6_l7, Ne.symm ne_l8_l9, Ne.symm bl1, Ne.symm bl2, Ne.symm bl3, Ne.symm bl4, Ne.symm bl5, Ne.symm bl6, Ne.symm bl7, Ne.symm bl8, Ne.symm bl9, Ne.symm qb, Ne.symm ql1, Ne.symm ql2, Ne.symm ql3, Ne.symm ql4, Ne.symm ql5, Ne.symm ql6, Ne.symm ql7, Ne.symm ql8, Ne.symm ql9]
  refine E19C.solvePh (by norm_num) (by norm_num) chk_c2cpre chk_c2cstart chk_c2cT L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, l3, l4, l5, l6, l7, l8, l9] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show E19C.wantS 6 4 [b].toFinset q
      exact E19C.wantS_four cq
    | 1, _ =>
      show E19C.wantS 6 (20 + 0) [b, q].toFinset l1
      refine E19C.wantS_star (Ws := [b, q]) (List.Nodup.sublist (List.take_sublist 2 [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx0 xl1 cl1 ?_
      simp [hcard, cq]
    | 2, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1].toFinset l2
      refine E19C.wantS_star (Ws := [b, q, l1]) (List.Nodup.sublist (List.take_sublist 3 [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx0 xl2 cl2 ?_
      simp [hcard, cq, cl1, xl1]
    | 3, _ =>
      show E19C.wantS 6 (20 + 2) [b, q, l1, l2].toFinset l3
      refine E19C.wantS_star (Ws := [b, q, l1, l2]) (List.Nodup.sublist (List.take_sublist 4 [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx0 xl3 cl3 ?_
      simp [hcard, cq, cl1, xl1, cl2, xl2]
    | 4, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2, l3].toFinset l4
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3]) (List.Nodup.sublist (List.take_sublist 5 [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl4 cl4 ?_
      simp [hcard, cq, cl1, not_on il1 h01 bx1, cl2, not_on il2 h01 bx1, cl3, not_on il3 h01 bx1]
    | 5, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1, l2, l3, l4].toFinset l5
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4]) (List.Nodup.sublist (List.take_sublist 6 [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx1 xl5 cl5 ?_
      simp [hcard, cq, cl1, not_on il1 h01 bx1, cl2, not_on il2 h01 bx1, cl3, not_on il3 h01 bx1, cl4, xl4]
    | 6, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2, l3, l4, l5].toFinset l6
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4, l5]) (List.Nodup.sublist (List.take_sublist 7 [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl6 cl6 ?_
      simp [hcard, cq, cl1, not_on il1 h02 bx2, cl2, not_on il2 h02 bx2, cl3, not_on il3 h02 bx2, cl4, not_on il4 (Ne.symm n12) bx2, cl5, not_on il5 (Ne.symm n12) bx2]
    | 7, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1, l2, l3, l4, l5, l6].toFinset l7
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4, l5, l6]) (List.Nodup.sublist (List.take_sublist 8 [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx2 xl7 cl7 ?_
      simp [hcard, cq, cl1, not_on il1 h02 bx2, cl2, not_on il2 h02 bx2, cl3, not_on il3 h02 bx2, cl4, not_on il4 (Ne.symm n12) bx2, cl5, not_on il5 (Ne.symm n12) bx2, cl6, xl6]
    | 8, _ =>
      show E19C.wantS 6 (20 + 0) [b, q, l1, l2, l3, l4, l5, l6, l7].toFinset l8
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4, l5, l6, l7]) (List.Nodup.sublist (List.take_sublist 9 [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx3 xl8 cl8 ?_
      simp [hcard, cq, cl1, not_on il1 h03 bx3, cl2, not_on il2 h03 bx3, cl3, not_on il3 h03 bx3, cl4, not_on il4 (Ne.symm n13) bx3, cl5, not_on il5 (Ne.symm n13) bx3, cl6, not_on il6 (Ne.symm n23) bx3, cl7, not_on il7 (Ne.symm n23) bx3]
    | 9, _ =>
      show E19C.wantS 6 (20 + 1) [b, q, l1, l2, l3, l4, l5, l6, l7, l8].toFinset l9
      refine E19C.wantS_star (Ws := [b, q, l1, l2, l3, l4, l5, l6, l7, l8]) (List.Nodup.sublist (List.take_sublist 10 [b, q, l1, l2, l3, l4, l5, l6, l7, l8, l9]) wsnd)
        (List.mem_cons_self ..) hcard bx3 xl9 cl9 ?_
      simp [hcard, cq, cl1, not_on il1 h03 bx3, cl2, not_on il2 h03 bx3, cl3, not_on il3 h03 bx3, cl4, not_on il4 (Ne.symm n13) bx3, cl5, not_on il5 (Ne.symm n13) bx3, cl6, not_on il6 (Ne.symm n23) bx3, cl7, not_on il7 (Ne.symm n23) bx3, cl8, xl8]
