import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
A finite search certificate for linear block families. A branch either excludes an orbit
of candidate blocks, or fixes one representative and removes incompatible blocks.
At a leaf, each color class forbids intersections of size exactly one.

Mask and permutation lemmas adapted from the merged
proofs/Erdos19.erdos_19.variants.lt_ten.lean (Apache-2.0).
The relabeling lemma is from proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.lean
(Apache-2.0). The imported reduction supplies the coloring pullback.
-/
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

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode,fold_map,permute,decode_encode]
  apply fold_congr
  intro i hi
  simp [hp]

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

namespace OrbitColor
open Finset E19Mask

def pos (w i : ℕ) : ℕ := (w >>> (4*i)) % 16

def permOK (n w : ℕ) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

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
lemma exists_equiv_image_eq {m : ℕ} (A B : Finset (Fin m)) (hcard : A.card = B.card) :
    ∃ σ : Fin m ≃ Fin m, A.map σ.toEmbedding = B := by
  have hc : (Aᶜ : Finset (Fin m)).card = (Bᶜ : Finset (Fin m)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  obtain ⟨e1⟩ := Fintype.card_eq.mp (show Fintype.card ↥A = Fintype.card ↥B by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
  obtain ⟨e2⟩ := Fintype.card_eq.mp (show Fintype.card ↥(Aᶜ) = Fintype.card ↥(Bᶜ) by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hc)
  let toFun : Fin m → Fin m := fun x =>
    if h : x ∈ A then (e1 ⟨x, h⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr h⟩).1
  let invFun : Fin m → Fin m := fun y =>
    if h : y ∈ B then (e1.symm ⟨y, h⟩).1 else (e2.symm ⟨y, Finset.mem_compl.mpr h⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x; dsimp only [toFun, invFun]
    split_ifs with h1 h2 h2
    · exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, h1⟩)
    · exact (h2 (e1 ⟨x, h1⟩).2).elim
    · exact (Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr h1⟩).2 h2).elim
    · exact congrArg Subtype.val (e2.symm_apply_apply ⟨x, Finset.mem_compl.mpr h1⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro y; dsimp only [toFun, invFun]
    split_ifs with h1 h2 h2
    · exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, h1⟩)
    · exact (h2 (e1.symm ⟨y, h1⟩).2).elim
    · exact (Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr h1⟩).2 h2).elim
    · exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, Finset.mem_compl.mpr h1⟩)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩; dsimp only [toFun]; rw [dif_pos hx]; exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    dsimp only [toFun]; rw [dif_pos (e1.symm ⟨y, hy⟩).2]
    exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)

def Linear {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1

def Colored {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def Win (n : ℕ) (D : List ℕ) : Prop :=
  ∀ L : Finset (Finset (Fin n)), Linear L → (∀ a ∈ L, encode a ∈ D) → Colored L

def pack (l : List ℕ) := l.foldr (fun a s ↦ (1 <<< a) ||| s) 0

theorem mem_pack (l : List ℕ) (a : ℕ) : (pack l).testBit a = true ↔ a ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons b l ih =>
    change ((1 <<< b) ||| pack l).testBit a = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    tauto

def unpackAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, w => (w % 4096) :: unpackAux k (w >>> 12)

def unpack (w : ℕ) : List ℕ :=
  if w = 0 then [] else unpackAux (w.log2 / 12 + 1) w

def pairOK (a b : ℕ) : Bool :=
  let z := a &&& b
  z == 0 || clear z != 0

def colorsOK (n : ℕ) (D : List ℕ) (ws : List ℕ) : Bool :=
  let gs := ws.map unpack
  let seen := pack gs.flatten
  gs.length ≤ n && D.all seen.testBit && gs.all fun g ↦ g.all fun a ↦ g.all (pairOK a)

theorem colors_sound {n D ws} (hc : colorsOK n D ws = true) : Win n D := by
  classical
  intro L hlin hmem
  let gs := ws.map unpack
  change (decide (gs.length ≤ n) && D.all (pack gs.flatten).testBit &&
    gs.all (fun g ↦ g.all fun a ↦ g.all (pairOK a))) = true at hc
  obtain ⟨⟨hn, hseen⟩, hg⟩ := (Bool.and_eq_true_iff.mp hc).imp_left Bool.and_eq_true_iff.mp
  have pick (a : L) : ∃ i : Fin gs.length, encode a.val ∈ gs[i.val] := by
    have hm := (mem_pack _ _).mp (List.all_eq_true.mp hseen _ (hmem _ a.property))
    obtain ⟨g, hgs, ha⟩ := List.mem_flatten.mp hm
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hgs
    exact ⟨⟨i,hi⟩, he ▸ ha⟩
  choose f hf using pick
  refine ⟨fun a ↦ Fin.castLE (of_decide_eq_true hn) (f a), ?_⟩
  intro a b hab hmeet he
  have heq : f a = f b := Fin.castLE_injective _ he
  have ge : gs.get (f b) = gs.get (f a) := congrArg gs.get heq.symm
  have hb : encode b.val ∈ gs.get (f a) := ge ▸ (show encode b.val ∈ gs.get (f b) from hf b)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hg _
    (List.getElem_mem (n := (f a).val) (f a).isLt)) _ (hf a)) _ hb
  have cap := hlin a.val a.property b.val b.property (fun h ↦ hab (Subtype.ext h))
  have one : clear (encode a.val &&& encode b.val) == 0 := by
    rw [clear_zero_test, ← encode_inter, count_encode]
    exact decide_eq_true cap
  have nz := (inter_nonzero_iff _ _).mpr hmeet
  simp [pairOK, nz, beq_iff_eq.mp one] at ok

def compatible (x y : ℕ) : Bool := x == y || clear (x &&& y) == 0

theorem comp_mem {n} {L : Finset (Finset (Fin n))} (hl : Linear L)
    {a b} (ha : a ∈ L) (hb : b ∈ L) : compatible (encode a) (encode b) = true := by
  by_cases he : a = b
  · simp [compatible, he]
  · apply Bool.or_eq_true_iff.mpr
    right
    rw [clear_zero_test, ← encode_inter, count_encode]
    exact decide_eq_true (hl _ ha _ hb he)

theorem imageLinear {n} {L : Finset (Finset (Fin n))} (hl : Linear L) (e : Fin n ≃ Fin n) :
    Linear (L.image (Finset.map e.toEmbedding)) := by
  intro a ha b hb hab
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
  rw [← Finset.map_inter, Finset.card_map]
  exact hl u hu v hv (fun h ↦ hab (h ▸ rfl))

def move (n w : ℕ) := permuteFast n (pos w)

def moveOK (n u anchor : ℕ) (D : List ℕ) (p : ℕ × ℕ) : Bool :=
  permOK n p.2 && move n p.2 p.1 == anchor && D.all fun x ↦ u.testBit (move n p.2 x)

def names (a : ℕ) (ps : List (ℕ × ℕ)) := a :: ps.map Prod.fst

def absent (D : List ℕ) (a : ℕ) (ps : List (ℕ × ℕ)) :=
  let excluded := pack (names a ps)
  D.filter fun x ↦ !(excluded.testBit x)

def present (D : List ℕ) (a : ℕ) := D.filter (compatible a)

theorem split_sound {n D a ps}
    (ok : ps.all (moveOK n (pack D) a D) = true)
    (left : Win n (absent D a ps)) (right : Win n (present D a)) : Win n D := by
  classical
  intro L hl hD
  have withAnchor (K : Finset (Finset (Fin n))) (hk : Linear K)
      (hin : ∀ b ∈ K, encode b ∈ D) (b : Finset (Fin n)) (hb : b ∈ K) (he : encode b = a) :
      Colored K := by
    apply right K hk
    intro c hc
    exact List.mem_filter.mpr ⟨hin c hc, he ▸ comp_mem hk hb hc⟩
  by_cases h : ∃ b ∈ L, encode b ∈ names a ps
  · obtain ⟨b,hb,hm⟩ := h
    rcases List.mem_cons.mp hm with he | hp
    · exact withAnchor L hl hD b hb he
    · obtain ⟨⟨k,w⟩,hw,hk⟩ := List.mem_map.mp hp
      have hv := List.all_eq_true.mp ok _ hw
      obtain ⟨⟨pw,pa⟩,pd⟩ := (Bool.and_eq_true_iff.mp hv).imp_left Bool.and_eq_true_iff.mp
      obtain ⟨e,eh⟩ := witness_equiv pw
      have em (c : Finset (Fin n)) : encode (c.map e.toEmbedding) = move n w (encode c) := by
        rw [move, permuteFast_eq, encode_map c e (pos w) eh]
      apply OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1.pullback_coloring L e
      apply withAnchor _ (imageLinear hl e) _ (b.map e.toEmbedding) (Finset.mem_image_of_mem _ hb)
      · rw [em, ← hk]
        exact beq_iff_eq.mp pa
      · intro c hc
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
        rw [em]
        exact (mem_pack _ _).mp (List.all_eq_true.mp pd _ (hD v hv))
  · apply left L hl
    intro c hc
    apply List.mem_filter.mpr
    refine ⟨hD c hc, ?_⟩
    simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun hy ↦ h ⟨c,hc,(mem_pack _ _).mp hy⟩)

inductive Cert where
  | leaf (groups : List ℕ)
  | split (a : ℕ) (ps : List (ℕ × ℕ)) (l r : Cert)

def checkTree (n : ℕ) (D : List ℕ) : Cert → Bool
  | .leaf gs => colorsOK n D gs
  | .split a ps l r => ps.all (moveOK n (pack D) a D) &&
      checkTree n (absent D a ps) l && checkTree n (present D a) r

theorem tree_sound (n : ℕ) (t : Cert) (D : List ℕ) (h : checkTree n D t = true) : Win n D := by
  induction t generalizing D with
  | leaf g => exact colors_sound h
  | split a ps l r il ir =>
    obtain ⟨⟨hok,hl⟩,hr⟩ := (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp
    exact split_sound hok (il _ hl) (ir _ hr)

def rootList (n k mask : ℕ) := (List.range (2^n)).filter fun m ↦
  2 ≤ count m && count m ≤ k && compatible mask m

theorem from_root {n k mask} (cap : mask < 2^n) (pc : count mask = k)
    (win : Win n (rootList n k mask)) (L : Finset (Finset (Fin n))) (hl : Linear L)
    (lo : ∀ b ∈ L, 2 ≤ b.card) (hi : ∀ b ∈ L, b.card ≤ k) (b) (hb : b ∈ L)
    (card : b.card = k) : Colored L := by
  classical
  let t := decode n mask
  have ht : encode t = mask := encode_decode cap
  have tc : t.card = k := by rw [← count_encode, ht, pc]
  obtain ⟨e, he⟩ := exists_equiv_image_eq b t (card.trans tc.symm)
  apply OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1.pullback_coloring L e
  apply win _ (imageLinear hl e)
  intro a ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  have mt := Finset.mem_image_of_mem (Finset.map e.toEmbedding) hb
  have ma := Finset.mem_image_of_mem (Finset.map e.toEmbedding) hu
  have hp := comp_mem (imageLinear hl e) mt ma
  rw [he, ht] at hp
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (encode_lt _), ?_⟩
  simp [count_encode, Finset.card_map, lo u hu, hi u hu, hp]


theorem join {n : ℕ} (D : List ℕ) (a : ℕ) (ps : List (ℕ × ℕ)) {l r : List ℕ}
    (hl : Win n l) (hr : Win n r)
    (check : (ps.all (moveOK n (pack D) a D) && (absent D a ps == l) &&
      (present D a == r)) = true) : Win n D := by
  obtain ⟨⟨h,el⟩,er⟩ := (Bool.and_eq_true_iff.mp check).imp_left Bool.and_eq_true_iff.mp
  exact split_sound h ((beq_iff_eq.mp el).symm ▸ hl) ((beq_iff_eq.mp er).symm ▸ hr)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_0Tree : Cert :=
(.split 76 [(74,0xa9876543120),(70,0xa9876540231),(73,0xa9876543102),(69,0xa9876540213),(67,0xa9876540123)]
(.split 289 [(296,0xa9876540321),(290,0xa9876543201),(292,0xa9876543021),(161,0xa9786543210),(168,0xa9786540321),(162,0xa9786543201),(164,0xa9786543021)]
(.split 21 [(19,0xa9876543120),(22,0xa9876541203),(25,0xa9876542130),(28,0xa9876540213),(26,0xa9876540123)]
(.split 1036 [(1030,0xa9876541230),(1034,0xa9876543120),(1029,0xa9876541302),(1033,0xa9876543012),(1027,0xa9876541032)]
(.split 1042 [(1041,0xa9876543201),(1044,0xa9876542130),(1048,0xa9876541230),(546,0x9a876453210),(545,0x9a876453201),(548,0x9a876452130),(552,0x9a876451230)]
(.split 200 [(196,0xa9876542310),(193,0xa9876542013),(194,0xa9876542031),(328,0xa9786543210),(324,0xa9786542310),(321,0xa9786542013),(322,0xa9786542031)]
(.leaf [0x101082408220014,0x1400a0208006011,0x12025000700d005,0x1300b000b00e00a030,0x9046000300c,0x110088201022044,0x84402041038018,0x780042009034024,0x1080c0404202031021,0x102081410204028,0x104401032012048])
(.leaf [0x14103201204100c,0x140084402021018,0x1020c8204031011,0xa025000700d005,0x130120404202009,0x108081022014,0x780003038044028,0x110082408201024,0x14410441022000b00a,0x10109046000e006,0x1420b0401208042034030]))
(.leaf [0x2010b0090408140006,0x2210c2082404108031021,0x2020c8148034014048,0x224081142018024042,0x2200c141214104100c,0x2280c4401102038028044,0x2500a010100e00a,0x2040c013012000b009,0x78003000d007005,0x208084460110003,0x222088144104011022]))
(.leaf [0xb00a0142102204009,0x4020c4084221021018,0x78003101100a044,0x460088101202014,0xc0104201032038030,0x4120c8148220005012048,0x4010c2108224034024042,0xc1081130110208006,0x40c090141222041022,0x411410082144140228028,0x40312025000b007003]))
(.split 1033 [(1027,0xa9876541230),(1036,0xa9876543012),(1030,0xa9876541032)]
(.leaf [0x4010b0090142204042,0x40a0c013012000e00b00a,0x460108202015,0x78000c003030,0x4120c1104228208012041,0x402084141140038028,0x4040c8088101222032022,0x4100a0148201006048,0x408081102250024,0x4180c414422104401a018021,0xc2082110224220009])
(.leaf [0x4040c2082101228038028,0x78000a041030,0x4020c0120208015,0x460090104003,0x88141140204032022,0x409102250024,0xb00a014220100c042,0x4120c8148224220012048,0x4060c108113011000e006,0x14422104401a018021,0x4100c4084108222202])))
(.split 28 [(26,0xa9876543120),(22,0xa9876541230)]
(.split 1027 [(1033,0xa9876541320),(1029,0xa9876543120)]
(.split 1044 [(1042,0xa9876541320),(1048,0xa9876542310)]
(.split 168 [(162,0xa9876541230),(164,0xa9876541320)]
(.split 7 [(13,0xa9876541230),(11,0xa9876541320)]
(.leaf [0xa0404110202009,0xc108140c22200c032022,0x88406121250006,0xc8411148224204048013011,0xc2401142208042034024,0x84410102228220041,0x82460108015014,0x780028012005,0xc0402104038019018,0xc4408144003044030,0xb009040a14020100e00a])
(.leaf [0x404142102038019018,0x84411410148140222220,0x460104009012,0x78000c032041030,0x82121048014,0xc8088402224204011,0xc40c10c0110202028,0xb00a040a14420100a044,0xc2401108042034024,0x8140c408250022,0x90228208007]))
(.leaf [0x78003401400b009,0x81404148032012048,0xa8411410202144044,0x8240c20114000c030,0xc140a22420411000a041,0x40625012100e006,0x90401208142102024,0x460108007013003,0xc4084408222022011,0xc040222000d015005,0xc2104042019018]))
(.leaf [0x81460110208006,0xc20c0408104220011,0xb009040a14020100e00a,0xa2148048032022005,0x82401144228044038028,0xa4142224042019009024,0xc80a8088204013012,0xa010225000d00c,0xc4084402121018,0x78000b007003030,0xc1414108222202041]))
(.leaf [0x4180c4084102019038018,0x4030a8228144104028,0x4040b00a20a0201148048,0x78004400a011,0xc8088222110005022,0x408081204140032030,0x4140c2208142015034014042,0x40c08225012100c,0x4100c10c022000e006,0xa4224108024041012,0x46009020200d009]))
(.leaf [0xc10c011022400a024,0x4100c2082121208,0x4080c4144222202044011,0x4040c8088220013012,0x4060b0090148108201006,0x4090a2140204032022009,0x780007048005030,0x4030a408425000b003,0x4054114010a8142228042028,0x41240a4020a0104041,0x46008110201c])))
(.split 21 [(25,0xa9876542310),(22,0xa9876543201),(26,0xa9876542301)]
(.split 161 [(162,0xa9876543201),(289,0xa9786543210),(290,0xa9786543201)]
(.split 1030 [(1034,0xa9876542310),(1029,0xa9876543201),(1033,0xa9876542301)]
(.split 168 [(164,0xa9876542310),(296,0xa9786543210),(292,0xa9786542310)]
(.leaf [0xa040325000700b003,0x141101082410204028,0x1300b0402201034038030,0x120088411401006,0x14008141422000a014,0xc0404222032022009,0x142102084418221021018,0x78003101301104c,0x1040c1412228208012041,0x1100c2408224024043042,0x108090460202005])
(.leaf [0x40122203202204c,0x1241200c0411202011,0x11008146000a,0x780007005018,0x1411010a8412204012,0x1420c2414034042009014,0x108082404250021,0x130084402208031030,0x140090408221201006,0x1020c1418410224024041,0x10440322001300b043003]))
(.leaf [0x460088110202005,0x4180c1081104222022018,0x128228028043003014,0x4100a412402404100a,0x4010a80a0102250,0x4090c013012020400b009,0x408084140221031021,0x78003201301204c,0x4110c2082108224220011,0x406090141101208,0xb0142201038034030042]))
(.split 1044 [(1048,0xa9876542310)]
(.split 11 [(7,0xa9876542310)]
(.leaf [0x4091102242040c2082009,0x460108201090006,0x405122128120250005,0x4101020a104c,0x401142208042034014,0x4081042200c0013012,0x40a13008404100a030,0x411124202088011024,0x404141101222032022,0x780043003038018,0x403412406402140228028])
(.leaf [0x402130204041038030,0x1242240c000b034024,0x460101208082014,0x1102020a104c,0x406128120250006,0x4111042280c2042011028,0x780022005018,0x408141140222220090,0x404108201032012,0x405401142122102088,0x412410084]))
(.leaf [0x4081022500a1,0x780038018007006,0x460104202088011,0x409122222084032022009,0x40a14110120403000a,0x4141422282200c2043042,0x40314022402401300b003,0x13011020108204c,0x1281080c0012005,0x402124120208090041,0x401028])))
(.leaf [0x2040b0090142409042009,0x2212200c010441201a012,0x2240c108111040a00a024,0x2500a40a0108403402,0x2080a1140410006021,0x88102460015,0x2010c2082124130120408,0x2280a8128406404038028041,0x202084121141101418018,0x78004300b003030,0x2220a212240103202204c])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_0 : Win 11 (unpack 0x78046041841441241141040c40a4094084064054044034024012502282242222212202082042022011481441421411401301281241221211201101081041021010c80c40c20c10c00b00a80a40a20a10a009008808408208104c04a04904804604504404304204103803403203103002802402202101c01a01901801601501401301201100e00d00c00b00a009007006005003) :=
  tree_sound 11 z1130_0Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_2Tree : Cert :=
(.split 74 [(76,0xa9876543120),(67,0xa9876540213),(69,0xa9876540123)]
(.split 26 [(19,0xa9876540213),(28,0xa9876543120),(21,0xa9876540123)]
(.split 164 [(162,0xa9876543120),(292,0xa9786543210),(290,0xa9786543120)]
(.split 1034 [(1027,0xa9876540213),(1036,0xa9876543120),(1029,0xa9876540123)]
(.split 196 [(194,0xa9876543120),(324,0xa9786543210),(322,0xa9786543120)]
(.leaf [0x1100c8088404202,0x9046000300c,0x78002601604600e007006,0x1200c0208012005,0x1300b0408201032044030,0x148084411222022011048,0x141101406412402220,0x108081414042034014,0x1040a040125000a,0x1020c1418224024018041,0x140082410204029])
(.leaf [0x780016012029,0x12040625000e007006,0x108082460204011,0x1301100c4408003,0x1420b009040104200c,0x104412418411410220,0x141088414222202014041,0x10122400a034024,0x1400a0402005018,0x148201026032022048,0x102081404208030]))
(.leaf [0x780034024003048,0x81208046026016006,0x4140c2142014042029,0x405088120250007005,0x404090141101022,0x4010c4084108032012,0x46008211020100c,0x40a0b0130044030,0xc1102224204041018,0xa0144148140202011,0x4114100c80c0104222220]))
(.leaf [0x40c08200c011,0x406405404120088250,0x460108090202005,0x414122142102081208014,0x4081410c1204032012041,0x4011040c2220042018,0x418411410144222022044,0x780016046006029,0x4031301100c8007003048,0x40a1010c000e00a030,0x4124021481400a4201]))
(.leaf [0x2240c1124402041034024,0x2020b014110140c00c030,0x8110446001a,0x222090401048026022,0x2010a20a0148140414404,0x2080c2082120405015005,0x2500a4084108403003,0xc80c0130110406007006,0x2200c4144408046044011,0x780042014029,0x204088142122102411410]))
(.split 292 [(164,0xa9786543210)]
(.split 162 [(290,0xa9786543210)]
(.leaf [0x46011008120200c,0x412108084201032012,0x40c404141101090222022,0x4081440c4220013003044,0x4021300b0208030045005,0x4184100c1224026024041,0x780016006029,0x41414008203401c015014,0x4011020c0204018,0x403406405120088250007,0x4111040a004a011])
(.leaf [0x4050a2208045015005,0x4184114101020c4084220,0x408140201006030,0x412144104012029,0x4141410c1016034041014,0x403406130110088007,0x780003018044,0x402108081250024,0x46010120201c00c,0x40c4041200c0013011,0x40109022420404a]))
(.leaf [0xa014110141240200c,0x2080c0110405403401,0x780044032012,0xb014040c404003030,0x12441104a011,0x2222020c108141401c014,0x88460015007013016,0x250406029006,0x2040a2082108410041,0x220090102408045005,0x2010c4084418018022])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_2 : Win 11 (unpack 0x78046041841441241141040c40a4084064054044034024012502242222202082042022011481441421411401301241221201101081041021010c80c40c20c10c00b00a40a20a009008808408208104c04a04804604504404304204103403203002902602402201c01a01801601501401301201100e00c00a007006005003) :=
  tree_sound 11 z1130_2Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_4 : Win 11 (unpack 0x78046041841441241141040c40a4094084064054044034024012502282242222212202082042022011481441421411401301281241221211201101081041021010c80c40c20c10c00b00a80a40a20a10a009008808408208104c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) :=
  join (unpack 0x78046041841441241141040c40a4094084064054044034024012502282242222212202082042022011481441421411401301281241221211201101081041021010c80c40c20c10c00b00a80a40a20a10a009008808408208104c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) 41 [(42,0xa9876543201),(35,0xa9876542130),(44,0xa9876543021),(37,0xa9876542310),(38,0xa9876542301)] z1130_0 z1130_2 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_5Tree : Cert :=
(.split 35 [(67,0xa9875643210),(37,0xa9876543120),(69,0xa9875643120),(38,0xa9876543102),(70,0xa9875643102),(41,0xa9876541320),(73,0xa9875641320),(42,0xa9876541302),(74,0xa9875641302),(44,0xa9876541032),(76,0xa9875641032),(49,0xa9876514320),(81,0xa9875614320),(50,0xa9876514302),(82,0xa9875614302),(52,0xa9876514032),(84,0xa9875614032),(56,0xa9876510432),(88,0xa9875610432)]
(.split 1048 [(1044,0xa9876542310),(1036,0xa9876524310),(1042,0xa9876542130),(1034,0xa9876524130),(1030,0xa9876521430),(1041,0xa9876542103),(1033,0xa9876524103),(1029,0xa9876521403),(1027,0xa9876521043)]
(.split 7 [(11,0xa9876542310),(13,0xa9876542130),(14,0xa9876542103),(19,0xa9876524310),(21,0xa9876524130),(22,0xa9876524103),(25,0xa9876521430),(26,0xa9876521403),(28,0xa9876521043)]
(.leaf [0x78003000c003,0x90460009006,0x208082410024041,0x2201020c0408005,0x120084402011048,0x2021040a0401018,0x201110088404042,0x204108081050022,0x21000a044021,0x240101012028,0x140014])
(.leaf [0x78001100a024,0x204140081012028,0x2401080a0410007,0x208104090022041,0x102084460019009,0x2201010c001c01a018,0x201088402030044,0x110082404048021,0x120401014042,0x202408050,0x21000c]))
(.leaf [0x81102240014028,0x403084120208013003,0x418104201022,0x46008201100c,0x404088110202041,0x4060a010100e006050,0x780021016012048,0x401108210042024,0x402090009044,0x40514022000700d015005,0xc020400b00a030]))
(.split 26 [(25,0xa9876543201),(22,0xa9876542310),(21,0xa9876542301),(14,0xa9876524310),(13,0xa9876524301)]
(.split 1029 [(1030,0xa9876543201),(1033,0xa9876542310),(1034,0xa9876542301),(1041,0xa9876524310),(1042,0xa9876524301)]
(.split 82 [(81,0xa9876543201),(74,0xa9876534210),(73,0xa9876534201),(70,0xa9876532410),(69,0xa9876532401)]
(.leaf [0x40c08111004c02c00c,0x401108202054034014,0x414404088101220042,0x41012024000500a,0x4020c0104208030,0x41814020101c038018,0x460090102204009,0x780044028012,0x84058050023,0x82024048011,0x4080a0210006041])
(.leaf [0x78004c049048030,0x40c0c010120201c02c00c,0x402090120204009,0x418102045044038018,0x414088240014023,0x46008411020100a,0x408081104220052,0x401082140208034024,0x4040a0108210041,0x6028011,0x410005]))
(.leaf [0x4051020c0038028,0x88054052051050,0x41224008101202c00c,0x402208140011024,0x460210104082009,0x410108044023,0x78003004c04a049048,0x40a2041100a000a041,0x418202120084058018,0x20101c034014042,0x408220101090046006]))
(.leaf [0x406404208051011,0x411401084140202028,0xa011004c045046044,0x409204009030042,0x408082101054034014,0x40c10220102c00c050,0x4050c012000d015005,0x414410088240023,0x78002401a041,0x460081108210006,0x402090104220049048])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_5 : Win 11 (unpack 0x78046041841441241141040c40a4094084064054044034024012402202102082042022011401201101081041021010c00a009008808408208105805405205105004c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) :=
  tree_sound 11 z1130_5Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_7 : Win 11 (unpack 0x78046041841441241141040c40a4094084064054044034024012502482442422412402302282242222212202102082042022011501481441421411401301281241221211201101081041021010d00c80c40c20c10c00b00a80a40a20a10a009008808408208105805405205105004c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) :=
  join (unpack 0x78046041841441241141040c40a4094084064054044034024012502482442422412402302282242222212202102082042022011501481441421411401301281241221211201101081041021010d00c80c40c20c10c00b00a80a40a20a10a009008808408208105805405205105004c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) 592 [(584,0xa9876534210),(580,0xa9876532410),(578,0xa9876532140),(577,0xa9876532104),(560,0xa9875643210),(552,0xa9875634210),(548,0xa9875632410),(546,0xa9875632140),(545,0xa9875632104),(336,0xa8976543210),(328,0xa8976534210),(324,0xa8976532410),(322,0xa8976532140),(321,0xa8976532104),(304,0xa8975643210),(296,0xa8975634210),(292,0xa8975632410),(290,0xa8975632140),(289,0xa8975632104),(208,0xa8796543210),(200,0xa8796534210),(196,0xa8796532410),(194,0xa8796532140),(193,0xa8796532104),(176,0xa8795643210),(168,0xa8795634210),(164,0xa8795632410),(162,0xa8795632140),(161,0xa8795632104)] z1130_5 z1130_4 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_8Tree : Cert :=
(.split 262 []
(.split 21 []
(.split 265 []
(.split 1036 []
(.split 328 []
(.split 517 []
(.split 70 []
(.split 276 []
(.split 289 []
(.split 1041 []
(.split 14 []
(.split 336 []
(.split 580 []
(.split 521 []
(.split 292 []
(.split 266 []
(.leaf [0x4042120a8041,0x1221024052080d0005050,0x13012040124804c04a048,0x14040a408201084030,0x1051044184100c0022,0x14110141422009401400a,0x142409224024019009042,0x1184022210c4044018021,0x108406241240090026006,0x11046020c204083,0x78000c051031011])
(.leaf [0x141140414208094014022,0x110408224204083,0x101406240090026006,0x78004c044031021,0x10a4010d0024050,0x130405404248048030,0x1044102410a8041,0x105460212005,0x4092200c40c0019009,0x12040220c00c051011,0x418221201084018042]))
(.leaf [0x780019042031011,0x108460212005,0x41020c08304c00c,0x10140a4082200c40d00c0,0x118418241240084018022,0x10a14240540409004a,0x124401208050,0x1414022040a8051041,0x110406248006048021,0x102409044009030,0x14041422120109401400a]))
(.leaf [0x130110204083048,0x78004c044031011,0x124104410209042,0x141140408014022,0x1084062200d0006051050,0x105460212005,0x1014020c40c0030,0x118418224026024018041,0x10a40a09408404a00a021,0x12212040124009000c,0x1421024144054040a8]))
(.leaf [0x780005050022,0x10512410441004a048,0x122120244418019018,0x108220414404083,0x142140408084031011,0x1022094090d0090024009,0x1414064020a8051041,0x10121246000c,0x130208405401030042,0x10a22140a09401400a021,0x1181102010c0026006]))
(.leaf [0x78004c00c011022,0x1502014060a8006,0x10546009000500a,0x20c244224204410083,0x1012124080c4044,0x12024841440540404a048,0x1242094090c0026024019009,0x10422140a402031021,0x10a108220094014041,0x122102241240418084018,0x208401042030]))
(.leaf [0x1012204080940d0090,0x105212460005,0x104209409009050022,0x1411501421402040a8,0x118221201404018042,0x1301102084054010c0,0x122102241240418410084,0x124224402024019051011,0x1082440c4044031021,0x78000e041030,0x120248414083014048]))
(.leaf [0x102204460090009,0x11024140600e026006041,0x10a22120140a09408404a00a,0x15020c4020d000c021050,0x141142140224220018,0x1221202444110c404c044,0x130209248208404030,0x118108240083024,0x780005048022,0x1051241042124080c0,0x1010a8014042]))
(.leaf [0x12141409401404a042,0x1104042410a8041,0x102411401224024048,0x142140418409408220084,0x10a40a2010c404403000a,0x1504062092080d0026006050,0x41024420c24808304c,0x1184022040c0019018,0x108405240090005022,0x78000e00c051011,0x104460212009]))
(.leaf [0x102405404248048030,0x78004c00e00c031011,0x114460208083,0x4064022412010a8,0x140409209090026006009,0x1204082120c0005,0x10a1084114012200c4044,0x12110120c2040d0050,0x14241022108404a042021,0x14140a22402405104100a,0x122418244240019018022]))
(.leaf [0x141101418410224024,0x118460204083018,0x105114124104402248208,0x121404212021048,0x12212020c0d000c051050,0x13024108404103000a,0x1024054114012400a8,0x10a1084142212010c0014,0x15011040a408220005,0x140409209094090009022,0x780046019031011]))
(.leaf [0x1412124040a8041,0x12410424840109004a048,0x1082204060d0006051050,0x1224180c4044019018022,0x142102208414094014021,0x12110141004c00e00c,0x10a24041108403101100a,0x150140409408026024,0x114118110460083,0x13012020540a4020c0,0x780046009042030]))
(.leaf [0x148220414404083,0x124122120208411051011,0x102209201460094084,0x1212214184100c4046044021,0x10124422420440a408090,0x13020c4020c000c031030,0x114240409014009022,0x11024140600e026006041,0x1042124010a8,0x780024019018042,0x1052054050d000500a050]))
(.split 336 []
(.split 292 []
(.leaf [0x104402209248208030,0x121101212084048,0x12212040c2010d0050,0x114130118110240083,0x10546020509000a005,0x1084114012240c0026024,0x780046042018021,0x1412410a8006051041,0x14210a14822122009404a014,0x140410204022009,0x1022440c4031019011044])
(.leaf [0x14140c212041,0x78004a030005048,0x118460204083018,0x1244022080d0051050,0x102241209248094014,0x142411084042031019011,0x1102200c4046044009,0x148140205221201090,0x1014102400a8006,0x10a0c000a021,0x108401244022]))
(.leaf [0x78003104604a042030,0x1210c040c212021,0x150083224204,0x10509046020500500a,0x10a108094221220014,0x1020a8411244011044,0x124104402241041018,0x122240019009026022,0x1200c4084410209201,0x101248006048,0x401208024])))
(.leaf [0x122102401204090048,0x150140405208005022,0x4144064042410a8041,0x1204112440c404400a011,0x114402248240094014021,0x14241020522120104a042,0x13011040c20c08304c00c,0x109460212084,0x10440a4082200d0051050,0x1244182240c0026024018,0x78000e046006031030]))
(.leaf [0x14810a14240122409002404a,0x1411501404022040a8,0x13040a24100e04100a030,0x1214184082210c4046044021,0x101404220018042,0x12041020c24424808304c,0x12210240c2010d000c050,0x1241044092120c0009,0x110460209208084,0x109118108406240026006,0x780015048022]))
(.split 25 []
(.split 517 []
(.leaf [0x24840410104a048030,0x2444021211301200c404c044,0x24140c40a408141090041,0x221418118084042021018,0x2404114101060a8,0x220405148108015005,0x20c208460110083,0x2124091090c0009024,0x2242044011500d005000a,0x78005103101100c,0x209201414140094014022])
(.leaf [0x212460109108084,0x78004c044031030,0x4041410a8051041,0x205418118042018,0x2204091060d0050009,0x24841141441014804a048,0x40c15013011008300c,0x2084021210c4094021,0x401140014022,0x24040a408101090024,0x1200c001100a]))
(.leaf [0x780019044022,0x212460108084,0x2412404101060a8,0x22120140a4080940d00c4,0x22440114809002404a048,0x20c24424840210103004c,0x22040c15014008300c,0x2054051301100c000500a,0x208414141014041,0x204121021042,0x404120050])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_8 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814214114013012412212112011811411010a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101901801501401100e00c00a009006005) :=
  tree_sound 11 z1130_8Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_10Tree : Cert :=
(.split 289 []
(.leaf [0x1421501402054050a8005,0x1221022084040d0051050,0x78002104201c,0x10a148108224411401024,0x20440a03101104a00a,0x141241408090041026022,0x124104248240410083,0x105109101212460,0x1062092014060c0006030,0x1301202444090c4009046044,0x110221220402084048])
(.leaf [0x78004102201c,0x14824840500504a030048,0x1062094090d00c0009026006,0x1102412404064020a8,0x10a108205204460090,0x142208411401046042,0x12124440a0c400a044,0x104212408,0x150220404083050,0x102224051011024,0x140201410084]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_10 : Win 11 (unpack 0x78046041141040a40940840640540440240124824424124022422122021220920820520420115014814214114013012412212112011010a1091081061051041021010d00c40c00a809008408305105004a04804604404204103103002602402202101c01100a009006005) :=
  tree_sound 11 z1130_10Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_12 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814214114013012412212112011811411010a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00c00a009006005) :=
  join (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814214114013012412212112011811411010a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00c00a009006005) 28 [] z1130_8 z1130_10 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_13Tree : Cert :=
(.split 25 []
(.split 1036 []
(.split 21 []
(.leaf [0x220418408144083,0x2044101010a8042,0x212460108005,0x24041412109401c014021,0x241201406118130110006,0x78000e00c031051011,0x20522422140a10a09004a00a,0x2094091090d0026024050009,0x248405404102030048,0x20c2084114011220c0022,0x402120084018041])
(.leaf [0x78001504a048,0x22040a10a09000e00a041,0x2094091090d00c0026009022,0x224418118083024018,0x20c46011000c,0x221406404108050021,0x2124011440a8,0x204408130121120042,0x248208410122102084,0x240402101030,0x241201006]))
(.leaf [0x2241091010d0026024050,0x402241118130110041,0x4012121440a8,0x460208102094015014,0x780009030042,0x40c240121122120090,0x411220108051011006,0x22110a08403102100a,0x2052092010c0022,0x204083018,0x41024800504a048]))
(.leaf [0x780019026024,0x4012121440a8,0x46020c204110083,0x41022422010104a042,0x405205122090005048022,0x402248208121094084021,0x40a408241120014041,0x4062212011080d0050006,0x40c24013003000e00c,0x41440410a0c000a,0x102]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_13 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124824124022422122021220c20920820520420114413012212112011811010a1091081021010d00c00a809409008408305105004a04804204103103002602402202101c01901801501401100e00c00a009006005) :=
  tree_sound 11 z1130_13Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_15 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814414214114013012412212112011811411010a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00c00a009006005) :=
  join (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814414214114013012412212112011811411010a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00c00a009006005) 324 [] z1130_12 z1130_13 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_16Tree : Cert :=
(.split 324 []
(.split 336 []
(.leaf [0x4022200d005000d,0x106124104410241248240,0x142140418408221201084,0x1411014042120a8,0x114110460208083,0x148401224090048026024,0x1184060c0006021018,0x12113012040a2440c404400a,0x108414094041014022,0x78004604a042031030,0x12210a102411204051011])
(.leaf [0x12122104604a042031021,0x108244204083030,0x124418408224041026024,0x122120414248208094014,0x46021200d,0x10610a1024114012200c0,0x1504062010a8006,0x780044018022,0x40a4020c4084011,0x10441024124000a,0x101404090048]))
(.leaf [0x10a22420440a0d000a051050,0x118130110240404083,0x1212214180c0018021006,0x78004a031030042,0x122102241201414094014,0x1444114100a8,0x21246000d,0x248401090048026024,0x120208402084011,0x108220406041,0x101408022]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_16 : Win 11 (unpack 0x78046041841441141040a40840640440240124824424124022422122021220820420115014814414214114013012412212112011811411010a1081061041021010d00c40c00a809409008408305105004a04804604404204103103002602402202101801401100d00a006) :=
  tree_sound 11 z1130_16Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_18 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814414214114013012412212112011811411010a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00d00c00a009006005) :=
  join (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814414214114013012412212112011811411010a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00d00c00a009006005) 13 [] z1130_15 z1130_16 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_19Tree : Cert :=
(.split 76 []
(.split 14 []
(.leaf [0x142208401084030042,0x1442204094184080c4046044,0x11124422420440a402,0x124248410083024048,0x108241240406026006,0x10a22120141409401404a00a,0x12212020c40c0d00c000d00c,0x106104209460090009,0x1022054050a8005050,0x148140212404021,0x78001c041018022])
(.leaf [0x78000e041030,0x108204460083,0x1022442412404100a8,0x1242244094010d0024050,0x148248405404090048022,0x1112084020c4044,0x142205418005018042,0x144104212408021,0x140221220094084,0x1221202094140c0014009,0x201]))
(.leaf [0x4091222090d0090026009022,0x41840a408124104241240,0x40112021204c,0x46010a108201094084,0x404140220083018,0x4051422050a8005042,0x4101061022080c0021,0x78002405000a,0x402111224204,0x406006041030,0x414221014]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_19 : Win 11 (unpack 0x78046041841441040c40a40940840640540440240124824424124022422122021220c20920820520420114814414214012412212011110a1081061041020d00c40c00a809409008408305004c04a04804604404204103002602402202101c01801400e00d00c00a009006005) :=
  tree_sound 11 z1130_19Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_21 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814414214114013012412212112011811411111010a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00d00c00a009006005) :=
  join (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814414214114013012412212112011811411111010a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00d00c00a009006005) 273 [] z1130_18 z1130_19 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_22Tree : Cert :=
(.split 273 [(1041,0x89a72345610)]
(.leaf [0x94248208414101014022,0xa8212405140005,0xc4244418408121021046044,0x83404130110048,0x24040110c030,0xd022440a402150050024,0x241406141018026006041,0x8422122041014204a042,0xc0204409122120019009,0x78003101505101100a,0x90205209201460102])
(.leaf [0x78002400a041,0x8346010c,0xa8212405404140,0xc4221418410021046044,0x94248241240414122014022,0x9022424420440940a408,0x84208111042,0x20503000504a048,0xd0209406402120050009,0x220401142102018,0xc0201026006]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_22 : Win 11 (unpack 0x78046041841441141040a40940840640540440240124824424124022422122021220920820520420115014214114013012212112011111010c1021010d00c40c00a809409008408305105004a04804604404204103103002602402202101901801501401100a009006005) :=
  tree_sound 11 z1130_22Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_24 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814414214114013012412212112011811411111010c10a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00d00c00a009006005) :=
  join (unpack 0x78046041841441141040c40a40940840640540440240124824424124022422122021220c20920820520420115014814414214114013012412212112011811411111010c10a1091081061051041021010d00c40c00a809409008408305105004c04a04804604404204103103002602402202101c01901801501401100e00d00c00a009006005) 268 [] z1130_21 z1130_22 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_25Tree : Cert :=
(.split 276 [(261,0xa7896503214),(280,0xa9876542310),(265,0xa7896502314)]
(.split 296 [(328,0xa9875643210),(292,0xa9876542310),(324,0xa9875642310)]
(.split 1044 [(1029,0xa7896503214),(1048,0xa9876542310),(1033,0xa7896502314)]
(.split 42 [(74,0xa9875643210),(38,0xa9876542310),(70,0xa9875642310)]
(.split 336 [(304,0xa9875643210),(321,0xa7896503214),(289,0xa7895603214)]
(.split 152 [(148,0xa9876542310),(521,0xa7896503214),(517,0xa7896502314)]
(.split 28 [(13,0xa7896503214)]
(.leaf [0x1064060c0220019018006,0x10c41108c20c00e02c00c051011,0x10a1084040d0221201050,0x122120401088240014,0x102410084241028041,0x14040a0b020400a031030,0x110083208024,0x14240c408090021042,0x1111014020a004c044,0x780048015005022,0x104460212009])
(.leaf [0x12212024101c041,0x10a1061020d0090221201,0x142140411401084028,0x108410083240024,0x4040b0009030042,0x460088212005,0x11110140a4064020c0220,0x780048006031021,0x408204051011022,0x1100a000a044,0x104208050]))
(.leaf [0x14022008441140100a,0x106104241028051041,0x142209410024009042,0x1012080c0406006030,0x122102205408005050,0x11020c204083460,0x1112400a040c40a00e011,0x10c21200d04c02c00c,0x120201098402044,0x780015014048022,0x10a108221404031021]))
(.leaf [0x1210c0208406404031021,0x120090209402009044,0x104088212460,0x150083408024,0x10109422040a00a014,0x102098205221241201018,0x122084240411019011022,0x780028015005042,0x10c08c20c40c00d01c02c04c00e00c,0x1060b0401048006030,0x10a1080a0204410041]))
(.split 28 [(13,0xa7896503214)]
(.leaf [0x1022050c0408015005,0x10c1061042410a0410041,0x10121208c088460,0x1502040d040105002a,0x780024019009042,0x120209201090046044,0x13011020c08340c04c00c,0x141142140220098404018,0x111208084411031051011,0x1082400b0406006030,0x121221094402014021048])
(.leaf [0x78001c021042,0x108204083460,0x101212024048,0x11108441105101102a,0x1501421402050a0408005,0x1412410b0406404041030,0x121130088046044031,0x1061022080d0401050,0x120240410006009,0x1102092212010c0402,0x104220090])))
(.split 44 [(76,0xa9875643210)]
(.split 290 [(322,0xa9875643210)]
(.split 81 [(49,0xa9875643210)]
(.leaf [0x120212084401048,0x12120409004a021042,0x111101240088026024,0x140209208414022,0x78002a028011044,0x102205098460018005,0x10c10a1082212010d00c0,0x1060a0409019009046006,0x1412410b040a00e00a041030,0x13015011020c08c40200d00c,0x104220083408050])
(.leaf [0x13011020108c084042,0x121120208090402044,0x104408051022,0x780048026024,0x10124041402a028,0x1082120a0005,0x1022052040c0018,0x10a22140a00e04a00a021,0x106220098088401046006,0x10c20c08346000c,0x1402090b040900d009030]))
(.leaf [0x1102050c0402028005,0x10c20c09046000d00e00c,0x12224109808c088041,0x104212401048,0x11108404a00a031011,0x780018021046044,0x209221201414042,0x1411012040b040a408030,0x2400a0409019009006,0x1082200d0051050,0x150140208083024]))
(.leaf [0x15011008302c,0x780048031021006,0x1042120c0409009,0x141111121101204088402,0x10a108220084051041,0x106102098460019018,0x142140209221201414,0x1300b040104a046042030,0x122241240090408022,0x1202050d040a00a005050,0x2080a0011044])))
(.split 28 [(13,0xa7896503214)]
(.split 1029 [(1044,0xa7896503214)]
(.split 1048 [(1033,0xa7896503214)]
(.split 524 [(140,0xa7896503214)]
(.leaf [0xd00c0402205128005,0x8340c22015000c050,0xb0408204142140030,0xa0404209110042009,0x410221201106104048,0x84411111051019011022,0x98406240101026006018,0x78004c04600e04a031021,0x88401212144044,0x94460208102015014,0x9040a24114102404100a])
(.leaf [0x88404142140031021,0x8346020c110,0xd00c0220102009,0x78000504a042030,0x94101014048022,0x408212141024041,0x406241240106026006018,0xa0402111015051019011,0x980b0090401144104,0x8440a22120115005000a,0x411410128046044]))
(.leaf [0x14124108c084051041022,0x460104212009,0x142140209221094014,0x78002400a050,0x4181012040a0042,0x4011442080b0046044030,0x4061062010d009000e026006,0x404102240088031021,0x4021282050c0015005,0x15011020c08300c,0x11122004c04a048011]))
(.leaf [0x40a1500d022100e05002100a,0x1020c020c00c031011,0x4081420a0201014042,0x144106104209030009,0x402128094084241240,0x418141098204018041022,0x780026006019051,0x4050b009004a048,0x46010108c088212,0x410140083208024,0x11111022004c046044]))
(.leaf [0x4054094010b00a0042,0x78000504a048030,0x4021282040d0051050,0x408144212044021,0x406404141101220090,0x460104208083,0x40a1111100c002400a,0x24101c041022,0x150142140205221201088,0x411102240084031011,0x410106209046026006009])))
(.split 44 [(76,0xa9875643210)]
(.split 74 [(42,0xa9875643210)]
(.split 289 [(321,0xa9875643210)]
(.split 81 [(49,0xa9875643210)]
(.leaf [0x406404148221220090048,0x4011142080a0042,0x40a10a2010d000e00a,0x40c12020c08300c050,0x46010121208c088,0x4051421022050b000d005030,0x411410128108240006,0x402140204098018021,0x418408122241084041022,0x780028011046044,0x4091092090c0019009026024])
(.leaf [0x78000a051024,0x40220c08c00d00c030,0x406101098018026046006,0x4091421022090b00a0009,0x405128205028005042,0x401148204090048022,0x404140212088021,0x41010910a108220044,0x418408122120240084,0x460114208083,0x40c40a2212010c000e]))
(.leaf [0x114402241028041,0x148140410204083,0x1084062010b0090046006,0x121212084048,0x10a4054012200d000a050,0x46020c08c00d00e00c,0x142205098088005042,0x1024042090c0009030,0x40940c40a4184082400a0,0x780019018044022,0x411208051011026024]))
(.leaf [0x14040c22108c00c031021,0x1094090d0009024050,0x10246020920c09000d,0x121101406404240098088,0x120411208084051011,0x1414022040b0041030,0x1284052120c0028005,0x108410220083044,0x780019018026006,0x1144010a004a,0x122418408205241201022]))
(.leaf [0x114460208083,0x78002c051041,0x1091411014042120a0,0x1084062412400b0006030,0x142411019031011046042,0x1221204092090d0009050,0x148402220090048005,0x12140a418408221021044,0x10a41020108404a00a,0x140405401098088022,0x1022052040c0018])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_25 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124124022122021220c20920820520420115014814414214114013012812412212112011811411111010c10a1091081061051041021010d00c00b00a009809409008c08808408305105004c04a04804604404204103103002c02a02802602402202101c01901801501401100e00d00c00a009006005) :=
  tree_sound 11 z1130_25Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_27 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124824424124022822422122021220c20920820520420115014814414214114013012812412212112011811411111010c10a1091081061051041021010d00c80c40c00b00a80a40a009809409008c08808408305105004c04a04804604404204103103002c02a02802602402202101c01901801501401100e00d00c00a009006005) :=
  join (unpack 0x78046041841441141040c40a40940840640540440240124824424124022822422122021220c20920820520420115014814414214114013012812412212112011811411111010c10a1091081061051041021010d00c80c40c00b00a80a40a009809409008c08808408305105004c04a04804604404204103103002c02a02802602402202101c01901801501401100e00d00c00a009006005) 168 [(200,0xa9875643210),(164,0xa9876542310),(196,0xa9875642310),(552,0xa7896503214),(584,0xa7895603214),(548,0xa7896502314),(580,0xa7895602314)] z1130_25 z1130_24 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_28Tree : Cert :=
(.split 296 []
(.split 14 []
(.split 292 []
(.split 25 []
(.split 266 []
(.split 56 []
(.split 37 []
(.split 328 []
(.split 521 []
(.split 1036 []
(.split 261 []
(.split 168 []
(.split 289 []
(.split 524 []
(.split 73 []
(.leaf [0x111141101228220402084,0x1301202014064040c8088,0x10c22141008c00c021042,0x142102205405090028005,0x122241240418098018026022,0x118108204460083,0x1062084110c0031011006,0x1042484010b004a048030,0x11022440a408041024,0x78002a00a054,0x1402124090a40a0009])
(.leaf [0x780049030006,0x10c21246008c00c,0x228083028054,0x12224041141002a026022,0x1082052044020b00a0,0x11110122440a0a400a024,0x1061042214180c0018021,0x142140208084031011,0x120408090005042,0x118130110201406404,0x102220405401098088]))
(.leaf [0x106241240098018026006,0x104220410083048,0x1181082214064020c0021,0x120212084049041,0x14110140409002a028,0x1024090a0009054,0x1224054114010c8088022,0x1421402014184080a4024,0x11111020c460,0x780031011042,0x13040a0b004a00a005030]))
(.leaf [0x780049009030006,0x12121208c0c8088,0x10c20c46008300c,0x11020540a02a04a00a005,0x118241240418098018026022,0x1061042284110c0028011,0x108224204402090041,0x102220409408054,0x2484054064040b00a0048,0x1421402084010a4084,0x201410024042]))
(.leaf [0x130122120409405401240,0x11040a22420520404a00a,0x1061024102200c0009,0x121101406248208090006,0x142140408005030,0x118418241201084018022,0x1414042120a8041,0x11141120c00c031011042,0x780049048026024,0x10c104460083,0x108402221054021]))
(.leaf [0x78002a028054,0x11008346020c00c,0x142140090401228224220,0xa4409212049009024,0x10208c0a80980c8088201,0x118418241018041026006,0x1050b0402248048030,0x1080c0406404221031021,0x13012040a20404a00a,0x122084408240011022,0xa0411410208042]))
(.leaf [0x1042120c8048021,0x141140224098018026024,0x118108460204083,0x1012400a80a40b00a0,0x121130111402248208084031,0x12240c241090022041,0x11020522120104a042,0x780049009006030,0x1054102280c002a028005,0x12040100a054,0x106142102411220088011]))
(.leaf [0x1211300c8406048031006,0x12008c21240c00c041,0x1421020a8098088405401,0x12208424041102a011022,0x10c1181080c0402021,0x1411010a4224418410026024,0x780028054,0x1050b0408005030042,0x140083220404018,0x1111100a020440a04a00a,0x106104090209460]))
(.leaf [0x102460084208011,0x1014064020a80b00a0240,0x122410088204041022,0x1484114010a4224026024,0x106409209009030006,0x12111113040c08c20c00c031042,0x12040a408090205241201,0x1054050c0212028005,0x110404083228220,0x104418098221018021,0x78002a00a054]))
(.leaf [0x10c148118108083220,0x11008c20c46000c,0x1221061020c8248410049048,0x1200c021240940c408,0x11108424040a02a00a011,0x1040a0208411401,0x1421400b0090209404009,0x1010a8228402028054,0x141098204418018041022,0x130088241201406030006,0x78004a025042]))
(.leaf [0x12114110140c08c21200c,0x1204040c824804904a048,0x11140a0a408424000a011,0x10c1051061044100c0220,0x140411401088224026024,0x1024090a0209009054,0x122408090205241201022,0x11046008320c204,0x780038041006,0x148108406402221021,0x142405208025005042]))
(.leaf [0x10a0c0221205410025,0x1100a4224409049009026024,0x140090228209208406404,0x105088212460005,0x1411010a80b00a0204402,0x111084240411028011,0x104098241201418018022,0x83220408054,0x1301200c8248405401048,0x12108c20c40c00c031021042,0x780038030041006]))
(.split 266 []
(.split 37 []
(.leaf [0x11020c208083460,0x1411012120a4084408,0x105104248240090022,0x108221402054021,0x122142102205088410005,0x1062410b00a80a0406006041,0x1301211202040c040a00a,0x10c20108c40c03004200c,0x1482242200c840104a048,0x14022840540402a028,0x780019026024])
(.leaf [0x780019006,0x10c20c08346000c,0x148108212025,0x1022280a8401054028,0x1102040c040a02a00a,0x12224108c088410022041,0x1061042480c8030048,0x14222009040c408042,0x13012020108404a,0x1411402080b00a0406404,0x101240402]))
(.leaf [0x780054022,0x204460019,0x10a2212242050c0410025,0x13012020c08340c00c,0x1052280a8405028005042,0x1102480c8401048026024,0x12121208c084021,0x1402010b00a40a0408,0x104220090402041,0x141101208406404030,0x241240088006])))
(.split 25 []
(.leaf [0x22820c208410140083,0x2124041411010a8088,0x24124041840a408124,0x2044111110c80c0011022,0x220406402108090041,0x2484054011480b004a048030,0x205118098038018042005,0x2094091100a0049009006,0x22140c14210208c00c031021,0x20146010a08400a,0x78002a028054])
(.leaf [0x78002a00a054,0x460019006,0x248208410124083,0x2284054011420a8028042,0x20c40c11008c00c022041,0x2052041480b009004a048,0x22040a408141101084,0x212404140088021,0x24124010a108030,0x2212014064020c80c0,0x1020a0005])))
(.split 25 []
(.leaf [0x1421402040b0409401030,0x122120209241248090404049,0x1411012280a8402038028,0x1022080a4084410041,0x1212210c0408031025021,0x1112400a041101100e,0x118148108224220083,0x105104212088460,0x1301102050c8405005048,0x124201098418018024042,0x780009022054])
(.leaf [0x78002100e,0x104208083460,0x102221228220054,0x121130124122120240408,0x1421402240a4019024,0x1052120c8088405025005,0x141241090404041028,0x1481082052010b0402030,0x110248084401048022,0x1012040a80a0410042,0xc0])))
(.leaf [0x128083240404,0x780019049009026006,0x1020c8248410048025021,0x1050b020540504a00a030005,0x1100a024120140c40600e,0x106104090209208460,0x141098204418018022041,0x1111010c022440a408024,0x14208c20c41100c031011042,0x88221220402054,0x1400a4084212409401]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_28 : Win 11 (unpack 0x78046041841141040c40a40940840640540440240124824124022822422122021220c20920820520420114814214114013012812412212112011811111010c10a1081061051041021010c80c00b00a80a40a009809008c08808408305404a04904804204103803103002a02802602502402202101901801100e00c00a009006005) :=
  tree_sound 11 z1130_28Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_30Tree : Cert :=
(.split 296 []
(.leaf [0x10a22122422040a09004a00a,0x130110201408042,0x1022084040c0031021,0x1042124010c80a8088,0x111141101228402084028,0x1421404100a000d,0x121124122120240418098018,0x118108204460083,0x1062414060b0041038030006,0x1482484110a4011048026024,0x78005402a022])
(.leaf [0x14222122422009004a042,0x1111102484060c8048026006,0x14124140a4080b00a40a0041,0x106104201460098088,0x128240410083,0x2120c000d,0x78002105400a,0x140208402084031030,0x101204418018022,0x102411401024,0x404011]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_30 : Win 11 (unpack 0x78046041841141040a40840640440240124824124022822422122021220820420114814214114013012812412212112011811111010a1081061041021010c80c00b00a80a40a009809008808408305404a04804204103803103002a02802602402202101801100d00a006) :=
  tree_sound 11 z1130_30Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_32 : Win 11 (unpack 0x78046041841141040c40a40940840640540440240124824124022822422122021220c20920820520420114814214114013012812412212112011811111010c10a1081061051041021010c80c00b00a80a40a009809008c08808408305404a04904804204103803103002a02802602502402202101901801100e00d00c00a009006005) :=
  join (unpack 0x78046041841141040c40a40940840640540440240124824124022822422122021220c20920820520420114814214114013012812412212112011811111010c10a1081061051041021010c80c00b00a80a40a009809008c08808408305404a04904804204103803103002a02802602502402202101901801100e00d00c00a009006005) 13 [] z1130_28 z1130_30 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_33Tree : Cert :=
(.leaf [0x1241051061040c8248410048,0x11008c088240401022,0x10a0a422441104a00a024011,0x1080b0205204402030,0x122142102090208405005,0x1481411400a0212404,0x1111010c022040c40a40600e,0x118098241418018026041006,0x10c08320c46000c,0x780029054,0x130120084201408042])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_33 : Win 11 (unpack 0x78046041841141040c40a40840640540440240124824124022422021220c20820520420114814214114013012412212011811111010c10a1081061051041021010c80c00b00a40a009809008c08808408305404a04804204103002902602402201801100e00c00a006005) :=
  tree_sound 11 z1130_33Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_35 : Win 11 (unpack 0x78046041841141040c40a40940840640540440240124824124022822422122021220c20920820520420114814214114013012812412212112011811111010c10a1081061051041021010c80c00b00a80a40a009809008c08808408305404a04904804204103803103002a02902802602502402202101901801100e00d00c00a009006005) :=
  join (unpack 0x78046041841141040c40a40940840640540440240124824124022822422122021220c20920820520420114814214114013012812412212112011811111010c10a1081061051041021010c80c00b00a80a40a009809008c08808408305404a04904804204103803103002a02902802602502402202101901801100e00d00c00a009006005) 41 [] z1130_32 z1130_33 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_36Tree : Cert :=
(.leaf [0x122102405090248208005,0x14040c08c20c00e00c031030,0x1044114010c022802a028,0x142418410221025021042,0x1301204040c8088201,0x109460084212,0x1064060a80980b0241240038006,0x12440a0a422404a00a011024,0x1104020a0205204048,0x780018041026022,0x408083220054])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_36 : Win 11 (unpack 0x78046041841141040c40a40840640540440240124824124022822422122021220c2082052042011421401301241221201101091061041020c80c00b00a80a40a009809008c08808408305404a04804204103803103002a02802602502402202101801100e00c00a006005) :=
  tree_sound 11 z1130_36Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_38 : Win 11 (unpack 0x78046041841141040c40a40940840640540440240124824124022822422122021220c20920820520420114814214114013012812412212112011811111010c10a1091081061051041021010c80c00b00a80a40a009809008c08808408305404a04904804204103803103002a02902802602502402202101901801100e00d00c00a009006005) :=
  join (unpack 0x78046041841141040c40a40940840640540440240124824124022822422122021220c20920820520420114814214114013012812412212112011811111010c10a1091081061051041021010c80c00b00a80a40a009809008c08808408305404a04904804204103803103002a02902802602502402202101901801100e00d00c00a009006005) 265 [] z1130_35 z1130_36 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_39Tree : Cert :=
(.leaf [0x1480c820441104a048031011,0x10512114111110140a408,0x109084212460009,0x106142102098220418019018,0x130120088205405005042,0x78000a021054,0x1100a0209248208406006,0x10a1181080c0221201404,0x14008341002c,0x122090240409401022,0x1040b0241402049041030])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_39 : Win 11 (unpack 0x78046041841141040a40940840640540440240124824124022122021220920820520420114814214114013012212112011811111010a1091081061051041021010c80c00b00a009809008808408305404a04904804204103103002c02202101901801100a009006005) :=
  tree_sound 11 z1130_39Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_41 : Win 11 (unpack 0x78046041841141040c40a40940840640540440240124824124022822422122021220c20920820520420114814214114013012812412212112011811111010c10a1091081061051041021010c80c00b00a80a40a009809008c08808408305404a04904804204103803103002c02a02902802602502402202101901801100e00d00c00a009006005) :=
  join (unpack 0x78046041841141040c40a40940840640540440240124824124022822422122021220c20920820520420114814214114013012812412212112011811111010c10a1091081061051041021010c80c00b00a80a40a009809008c08808408305404a04904804204103803103002c02a02902802602502402202101901801100e00d00c00a009006005) 44 [] z1130_38 z1130_39 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_42 : Win 11 (unpack 0x78046041841441141040c40a40940840640540440240124824424124022822422122021220c20920820520420115014814414214114013012812412212112011811411111010c10a1091081061051041021010d00c80c40c00b00a80a40a009809409008c08808408305805405105004c04a04904804604504404204103803403103002c02a02902802602502402202101c01901801501401100e00d00c00a009006005) :=
  join (unpack 0x78046041841441141040c40a40940840640540440240124824424124022822422122021220c20920820520420115014814414214114013012812412212112011811411111010c10a1091081061051041021010d00c80c40c00b00a80a40a009809409008c08808408305805405105004c04a04904804604504404204103803403103002c02a02902802602502402202101c01901801501401100e00d00c00a009006005) 84 [(69,0xa7896503214),(52,0xa9875643210),(37,0xa7895603214),(88,0xa9876542310),(73,0xa7896502314),(56,0xa9875642310),(41,0xa7895602314)] z1130_27 z1130_41 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_43Tree : Cert :=
(.split 44 [(76,0xa9875643210),(13,0x798a1043265),(14,0x798a1043256),(52,0xa9876534210),(84,0xa9875634210),(21,0x798a1034265),(22,0x798a1034256),(56,0xa9876532410),(88,0xa9875632410),(25,0x798a1032465),(26,0x798a1032456)]
(.split 82 [(81,0xa9876543201),(50,0xa9875643210),(49,0xa9875643201),(74,0xa9876534210),(73,0xa9876534201),(42,0xa9875634210),(41,0xa9875634201),(70,0xa9876532410),(69,0xa9876532401),(38,0xa9875632410),(37,0xa9875632401)]
(.split 1029 [(1030,0xa9876543201),(1033,0xa9876542310),(1034,0xa9876542301),(1041,0xa9876524310),(1042,0xa9876524301),(164,0x798a1043265),(196,0x798a0143265),(168,0x798a1042365),(200,0x798a0142365),(176,0x798a1024365),(208,0x798a0124365)]
(.split 536 [(532,0xa9876542310),(524,0xa9876524310),(280,0xa8976543210),(276,0xa8976542310),(268,0xa8976524310)]
(.leaf [0x108221241201402094014,0x104240408083030,0x780006009050,0x110222401084048022,0x142242090005028042,0x101208024012,0x12120240c4144180c001c021,0x10246008c00c011,0x1411402104040a000a,0x122120204098018041,0x220410088044])
(.leaf [0x780044009030,0x104218460083,0x122142102204401090,0x1211014080c0006,0x141241088024012041,0x14022240c08c00c011022,0x10c1082014020a0050,0x114202414094014048021,0x120242410005042,0x110240404028,0x22122008400a]))
(.split 176 [(208,0xa9875643210),(168,0xa9876534210),(200,0xa9875634210)]
(.split 268 [(276,0xa9876534210),(524,0xa8976543210),(532,0xa8976534210)]
(.leaf [0x78005000a024,0x242104030009042,0x204122102088011,0x208120083410044,0x20211809846001c018,0x222101094014048022,0x2182101421400a0405,0x221220108090006,0x24012108c41201200c021,0x2411410a408441840a408041,0x2011100c40c0402028])
(.leaf [0x218214210083460,0x20414040a408011,0x242202121120084418018,0x241141098090402024041,0x2200c40c0012009,0x221110048006021,0x78003000a044,0x201142102014028,0x222122088405050022,0x24010c0a0412410,0x2081010940a4042]))
(.leaf [0x78000a050024,0xb014110120c204402,0x84142122102218208,0xc0118108202405,0xc8104222048011022,0x12124241801c018042021,0x114460009014,0x88120241240410006,0x8c10c22041200c012041,0xc411022120140a408044,0x83140214210028])))
(.split 1044 [(1048,0xa9876542310),(148,0x798a1043265),(152,0x798a1042365)]
(.split 168 [(164,0xa9876542310),(1033,0x798a1043265),(1029,0x798a1042365)]
(.split 38 [(69,0x798a1043265),(42,0xa9876542310),(73,0x798a1042365)]
(.leaf [0x122120201410084048,0x10424040a0b000a031030,0x1102210c8088006021,0x780028005052,0x14112110120c21821440201c,0x1082044114010c0022,0x10c22222040c08c00c011,0x1022100c4029009044,0x114208460083014,0x1182414064040a0018041,0x140202408090025024])
(.leaf [0x118218018026041,0x10c20c40c0c001c00c021,0x141121101214204402088,0x108210460083,0x1042204100c8049048,0x1022084110c4044031011,0x11024122120108c084,0x1142404010a000a014,0x1402024040b0009030,0x780029028052,0x12040a408090045005]))
(.leaf [0x22122010c40c00c052,0x241108410026024041,0x2401044110a8011,0x201120406404090048,0x20414040a00a031021,0x2221104094010c4084022,0x780006049009030,0x20c21421812114110140201c,0x208114460083014,0x210122102408045044,0x2021184050c0025005018]))
(.leaf [0xc4084409210102029009,0x980c8088401204122022,0xc022222122010c108,0x9040a20112000a044,0x8c20c12100c052021,0xb0408202140005030,0xa841414110102a028,0x83460218208104,0xa4240118018026025024,0xa0402241110049045041,0x780048006031011])))
(.split 26 [(22,0xa9876542310),(25,0xa9876543201),(21,0xa9876542301)]
(.split 69 [(73,0xa9876542310),(70,0xa9876543201),(74,0xa9876542301)]
(.split 280 [(276,0xa9876542310),(536,0xa8976543210),(532,0xa8976542310)]
(.split 1029 [(1033,0xa9876542310),(1030,0xa9876543201),(1034,0xa9876542301)]
(.leaf [0x204411102031011048,0x241404122120098090041,0x220418104083058018,0x208414410141140022,0x201412088032012044,0x2214021210c80c0014021,0x2222024011080d00940c4054,0x2401100a0006009,0x21046010108400a,0x2424081420b0030042005,0x78005205105002c])
(.leaf [0x2081020c4084031011,0x202418104018041,0x2214124101210c8048021,0x2221220d0051058054050022,0x2014021100c002c,0x20440a1411400b003000a,0x220405142088052042,0x2104081010a0006,0x780032012044009,0x460108083014,0x242241240120098094090]))
(.leaf [0xa0242142411401042,0xd0094090221102408021,0x202118460005,0x208140406031011006,0xb020414140a402030041,0xc80c0210122405404022,0x88241201104412032012,0xc4222220409054044009,0x83214120414014048,0x8424012110141000a,0x78005105205002c]))
(.leaf [0x2212204020c8088114110,0x2014040d0122102058050,0x24040a409408094120014,0x4060b0140030006009,0x208412084101052032012,0x2142040c012100a021,0x222418098118018045022,0x218210460083104,0x24240109014204202c,0x78003101104a048,0x2024114144100a0108]))
(.split 545 [(578,0x798a0123456),(289,0xa8976543210),(322,0x789a0123456)]
(.leaf [0xc4108046045044030,0xb0090402140201,0xa040524001a005,0x94408122102214054015014,0x88411104222202051011,0xd0409120204050009,0x40121004202c,0x780006048031021,0x84410141241022049041,0x83460114110208,0xc80c0406414404101220])
(.leaf [0xc8406404049048030,0x780006051011,0x94414141214022041014,0xa0408210046045,0xc0405122102015005,0x83460114110208,0xb0090409104242042009,0xd010120205002c,0x88411410142140204,0xc4402108221054044,0x8440112024001a]))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_43 : Win 11 (unpack 0x78046041841441241141040c40a40940840640540440240124224124022222122021821421020c20820420220114214114012212112011811411010c1081041021010d00c80c40c00b00a80a40a009809409008c08808408305805405205105004c04a04904804604504404204103803403203103002c02a02902802602502402202101c01a01901801601501401201100e00d00c00a009006005) :=
  tree_sound 11 z1130_43Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_45 : Win 11 (unpack 0x78046041841441241141040c40a40940840640540440240125024824424224124023022822422222122021821421221121020c20a20920820620520420220115014814414214114013012812412212112011811411211111010c10a1091081061051041021010d00c80c40c00b00a80a40a009809409008c08808408305805405205105004c04a04904804604504404204103803403203103002c02a02902802602502402202101c01a01901801601501401201100e00d00c00a009006005) :=
  join (unpack 0x78046041841441241141040c40a40940840640540440240125024824424224124023022822422222122021821421221121020c20a20920820620520420220115014814414214114013012812412212112011811411211111010c10a1091081061051041021010d00c80c40c00b00a80a40a009809409008c08808408305805405205105004c04a04904804604504404204103803403203103002c02a02902802602502402202101c01a01901801601501401201100e00d00c00a009006005) 530 [(529,0xa9876543201),(592,0x798a1043265),(560,0x798a0143265),(522,0xa9876534210),(521,0xa9876534201),(584,0x798a1034265),(552,0x798a0134265),(518,0xa9876532410),(517,0xa9876532401),(580,0x798a1032465),(548,0x798a0132465),(274,0xa8976543210),(273,0xa8976543201),(336,0x789a1043265),(304,0x789a0143265),(266,0xa8976534210),(265,0xa8976534201),(328,0x789a1034265),(296,0x789a0134265),(262,0xa8976532410),(261,0xa8976532401),(324,0x789a1032465),(292,0x789a0132465)] z1130_43 z1130_42 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_46 : Win 11 (unpack 0x78046041841441241141040c40a40940840640540440340240125024824424224124023022822422222122021821421221121020c20a20920820620520420320220115014814414214114013012812412212112011811411211111010c10a1091081061051041031021010d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808608508408308208105805405205105004c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) :=
  join (unpack 0x78046041841441241141040c40a40940840640540440340240125024824424224124023022822422222122021821421221121020c20a20920820620520420320220115014814414214114013012812412212112011811411211111010c10a1091081061051041031021010d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808608508408308208105805405205105004c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) 131 [(133,0xa9876543120),(134,0xa9876543102),(137,0xa9876541320),(138,0xa9876541302),(140,0xa9876541032),(145,0xa9876514320),(146,0xa9876514302),(148,0xa9876514032),(152,0xa9876510432),(259,0xa9786543210),(261,0xa9786543120),(262,0xa9786543102),(265,0xa9786541320),(266,0xa9786541302),(268,0xa9786541032),(273,0xa9786514320),(274,0xa9786514302),(276,0xa9786514032),(280,0xa9786510432),(515,0xa7986543210),(517,0xa7986543120),(518,0xa7986543102),(521,0xa7986541320),(522,0xa7986541302),(524,0xa7986541032),(529,0xa7986514320),(530,0xa7986514302),(532,0xa7986514032),(536,0xa7986510432)] z1130_7 z1130_45 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_47Tree : Cert :=
(.split 7 [(11,0xa9876542310),(13,0xa9876542130),(14,0xa9876542103),(19,0xa9876524310),(21,0xa9876524130),(22,0xa9876524103),(25,0xa9876521430),(26,0xa9876521403),(28,0xa9876521043),(35,0xa9876254310),(37,0xa9876254130),(38,0xa9876254103),(41,0xa9876251430),(42,0xa9876251403),(44,0xa9876251043),(49,0xa9876215430),(50,0xa9876215403),(52,0xa9876215043),(56,0xa9876210543),(67,0xa9872654310),(69,0xa9872654130),(70,0xa9872654103),(73,0xa9872651430),(74,0xa9872651403),(76,0xa9872651043),(81,0xa9872615430),(82,0xa9872615403),(84,0xa9872615043),(88,0xa9872610543),(97,0xa9872165430),(98,0xa9872165403),(100,0xa9872165043),(104,0xa9872160543),(112,0xa9872106543)]
(.leaf [0x780048012005,0x404202120041018,0x402044028011,0x420208084050003,0x440102088021014,0x4102010a004200c,0x4012201100c0006,0x408240104090022,0x210140082024009,0x204108081030,0x10106000a])
(.split 100 [(98,0xa9876543120),(97,0xa9876543102),(84,0xa9876453210),(82,0xa9876453120),(81,0xa9876453102),(52,0xa9874653210),(50,0xa9874653120),(49,0xa9874653102),(76,0xa9876435210),(74,0xa9876435120),(73,0xa9876435102),(44,0xa9874635210),(42,0xa9874635120),(41,0xa9874635102),(28,0xa9874365210),(26,0xa9874365120),(25,0xa9874365102)]
(.leaf [0x780038058068070007,0x90201402028044,0xa0104202009050,0x88140204420012,0xc0401018022,0x84120408011042,0x8210124000c030,0x81108210404060,0x102410048024,0x11022000a041,0x208440014021])
(.split 41 [(73,0xa9875643210),(42,0xa9876543201),(74,0xa9875643201),(49,0xa9876534210),(81,0xa9875634210),(50,0xa9876534201),(82,0xa9875634201)]
(.leaf [0x78001903801c018042,0xa0058048007,0x404220110088041,0x401208102090064,0x21014008100c022,0x4101040c000a021,0x44020412001a012,0x420240082014009,0x402201084050028,0x408202101030,0x108011])
(.leaf [0x440102014029,0x4082101200c0007,0x78001a012064,0x204108032030041,0x220084058052051050,0x42024010108201c018,0x40420109004a00a,0x410208104081042,0x401110088022,0x4021400a001100c,0x202048]))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_47 : Win 11 (unpack 0x7804404204104084044024012402202102082042022011401201101081041021010c00a009008808408208107006806406206106005805405205105004c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) :=
  tree_sound 11 z1130_47Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_49 : Win 11 (unpack 0x78046045044844444244144043042842442242142041841441241141040c40a40940840640540440340240126025024824424224124023022822422222122021821421221121020c20a20920820620520420320220116015014814414214114013012812412212112011811411211111010c10a1091081061051041031021010e00d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808608508408308208107006806406206106005805405205105004c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) :=
  join (unpack 0x78046045044844444244144043042842442242142041841441241141040c40a40940840640540440340240126025024824424224124023022822422222122021821421221121020c20a20920820620520420320220116015014814414214114013012812412212112011811411211111010c10a1091081061051041031021010e00d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808608508408308208107006806406206106005805405205105004c04a04904804604504404304204103803403203103002c02a02902802602502402302202101c01a01901801601501401301201100e00d00c00b00a009007006005003) 1120 [(1104,0xa9876453210),(1072,0xa9874653210),(1096,0xa9876435210),(1064,0xa9874635210),(1048,0xa9874365210),(1092,0xa9876432510),(1060,0xa9874632510),(1044,0xa9874362510),(1036,0xa9874326510),(1090,0xa9876432150),(1058,0xa9874632150),(1042,0xa9874362150),(1034,0xa9874326150),(1030,0xa9874321650),(1089,0xa9876432105),(1057,0xa9874632105),(1041,0xa9874362105),(1033,0xa9874326105),(1029,0xa9874321605),(1027,0xa9874321065),(608,0x9a876543210),(592,0x9a876453210),(560,0x9a874653210),(584,0x9a876435210),(552,0x9a874635210),(536,0x9a874365210),(580,0x9a876432510),(548,0x9a874632510),(532,0x9a874362510),(524,0x9a874326510),(578,0x9a876432150),(546,0x9a874632150),(530,0x9a874362150),(522,0x9a874326150),(518,0x9a874321650),(577,0x9a876432105),(545,0x9a874632105),(529,0x9a874362105),(521,0x9a874326105),(517,0x9a874321605),(515,0x9a874321065),(352,0x98a76543210),(336,0x98a76453210),(304,0x98a74653210),(328,0x98a76435210),(296,0x98a74635210),(280,0x98a74365210),(324,0x98a76432510),(292,0x98a74632510),(276,0x98a74362510),(268,0x98a74326510),(322,0x98a76432150),(290,0x98a74632150),(274,0x98a74362150),(266,0x98a74326150),(262,0x98a74321650),(321,0x98a76432105),(289,0x98a74632105),(273,0x98a74362105),(265,0x98a74326105),(261,0x98a74321605),(259,0x98a74321065),(224,0x987a6543210),(208,0x987a6453210),(176,0x987a4653210),(200,0x987a6435210),(168,0x987a4635210),(152,0x987a4365210),(196,0x987a6432510),(164,0x987a4632510),(148,0x987a4362510),(140,0x987a4326510),(194,0x987a6432150),(162,0x987a4632150),(146,0x987a4362150),(138,0x987a4326150),(134,0x987a4321650),(193,0x987a6432105),(161,0x987a4632105),(145,0x987a4362105),(137,0x987a4326105),(133,0x987a4321605),(131,0x987a4321065)] z1130_47 z1130_46 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_50Tree : Cert :=
(.split 1096 [(1092,0xa9876542310),(1090,0xa9876542130),(1089,0xa9876542103),(1064,0xa9875643210),(1060,0xa9875642310),(1058,0xa9875642130),(1057,0xa9875642103),(1048,0xa9875463210),(1044,0xa9875462310),(1042,0xa9875462130),(1041,0xa9875462103),(584,0x9a876543210),(580,0x9a876542310),(578,0x9a876542130),(577,0x9a876542103),(552,0x9a875643210),(548,0x9a875642310),(546,0x9a875642130),(545,0x9a875642103),(536,0x9a875463210),(532,0x9a875462310),(530,0x9a875462130),(529,0x9a875462103),(328,0x98a76543210),(324,0x98a76542310),(322,0x98a76542130),(321,0x98a76542103),(296,0x98a75643210),(292,0x98a75642310),(290,0x98a75642130),(289,0x98a75642103),(280,0x98a75463210),(276,0x98a75462310),(274,0x98a75462130),(273,0x98a75462103),(200,0x987a6543210),(196,0x987a6542310),(194,0x987a6542130),(193,0x987a6542103),(168,0x987a5643210),(164,0x987a5642310),(162,0x987a5642130),(161,0x987a5642103),(152,0x987a5463210),(148,0x987a5462310),(146,0x987a5462130),(145,0x987a5462103)]
(.split 176 [(208,0xa9875643210),(224,0xa9875463210),(304,0xa9786543210),(336,0xa9785643210),(352,0xa9785463210),(560,0xa7986543210),(592,0xa7985643210),(608,0xa7985463210),(1072,0x7a986543210),(1104,0x7a985643210),(1120,0x7a985463210)]
(.leaf [0x110042024,0x42021014000f,0x780078074072071070068064062061060,0x440081038034032030,0x402204090048021,0x220088054052051050,0x410108084041022,0x401208120044012,0x2021010c0028014,0x408240104082031011,0x4042011020a0058018])
(.leaf [0x410204160140082,0x2021040b0048,0x402201064044018,0x420150081058054052050,0x780041028012,0x404250240102088021,0x45044012000f,0x460260110068062061060,0x4082201010c0014,0x401210108042024,0x208084051022011]))
(.split 145 [(146,0xa9876543201),(148,0xa9876543021),(161,0xa9876453210),(162,0xa9876453201),(164,0xa9876453021),(273,0xa9786543210),(274,0xa9786543201),(276,0xa9786543021),(289,0xa9786453210),(290,0xa9786453201),(292,0xa9786453021),(529,0xa7986543210),(530,0xa7986543201),(532,0xa7986543021),(545,0xa7986453210),(546,0xa7986453201),(548,0xa7986453021)]
(.split 608 [(592,0xa9876453210),(352,0xa8976543210),(336,0xa8976453210),(224,0xa8796543210),(208,0xa8796453210)]
(.split 81 [(82,0xa9876543201),(84,0xa9876543021),(97,0xa9876453210),(98,0xa9876453201),(100,0xa9876453021)]
(.split 580 [(578,0xa9876543120),(577,0xa9876543102),(324,0xa8976543210),(322,0xa8976543120),(321,0xa8976543102),(196,0xa8796543210),(194,0xa8796543120),(193,0xa8796543102)]
(.leaf [0x422402098101218018,0x420084108210042,0x4010a80a0140202014,0x421088102204071050021,0x82120208011044,0x404128012028041,0x78007006000f,0x424081118110240024,0x4300b0130230072074031032034038030,0x4114124144100c0228220,0x448090104201022])
(.leaf [0x4300b0130230071070031032034038030,0x421084142102218210021,0x412088101072012060,0x404120208011042,0x4114010c20c0104228220,0x402090128244028,0x422424420098118018041,0x4144100a80a0141140202,0x448082110201024,0xc1081108014022,0x78005000f]))
(.leaf [0x412244144088064012044,0x4242181180c2024018042,0x78006000f,0x448210104082021,0x414410242202128120081,0x404101098090062022,0x4022401080a0014,0x401230228220142140084,0x4224214202081100c40c0,0x4302011300b0034032038030,0x2041020a8028051]))
(.split 193 [(194,0xa9876543201),(196,0xa9876543021),(321,0xa9786543210),(322,0xa9786543201),(324,0xa9786543021)]
(.leaf [0x1010d0098090422420204,0x1300b0430034032038030,0x1280a8404201028052012,0x108082421210021044,0x120084401218042018,0x780022054051050,0x102081448014,0x118110424202024041,0x1040c0402208031011,0x1501400a000f,0x88414412411410260])
(.leaf [0x78005000f,0x1420a80a0411410042,0x118098404218022018,0x102090448201024,0x144140082210021,0x1300b0032031038030044,0x101412204028052012,0x150110084422421420208,0x128120401202054014,0x104088402260011,0x1080c1430424414034])))
(.split 532 [(530,0xa9876543120),(580,0x798a4560213),(578,0x798a4560123),(276,0xa8976543210),(274,0xa8976543120),(324,0x789a4560213),(322,0x789a4560123)]
(.split 352 [(304,0x798a4560213),(608,0xa8976543210),(560,0x789a4560213)]
(.split 52 [(50,0xa9876543120),(100,0x798a4560213),(98,0x798a4560123)]
(.split 114 [(116,0xa9876543120)]
(.leaf [0x78007006000f,0x2021010e00a80a0414014,0x224222220091448,0x228128404028012041,0x221108084412402061021,0x2081241211200c20c0410,0x2041411400a2422022018,0x241240104082430038030,0x2011181100a4424024042,0x250150088421420054052050,0x2182101221020c4401044])
(.leaf [0x2412401020a80a0414014,0x78000f,0x208101404072,0x2241240a4424024018041,0x202128120091044,0x2182101210c4084421021,0x221201110082448,0x2041181080c0401,0x228141140410028,0x220104088402,0x420]))
(.leaf [0x780021044012,0x141241412402088061041,0x1042010e0062060018,0x222202448091,0x150140221228220404082,0x121128120250084052050,0x1012080c2034042,0x1181084224214200c40c0,0x1102400a000f,0x1222182104010a2022,0x1022044100a8028]))
(.leaf [0x230034032038030041,0x222104091448022,0x2502182101020a4424024,0x1080c40c2430421420,0x202088410021044,0x241240118110084422402,0x2242282212200c0412012,0x201160082404018,0x2040a8401028052042,0x78005000f,0x2081010a20a0414054014]))
(.split 224 [(608,0xa7896543012)]
(.split 114 []
(.split 292 [(289,0xa7896543012)]
(.leaf [0x128402228091028044,0x1014242080c2024052042,0x1084122212200c40c0012,0x1504012020a40a80a0050,0x142102421420214088,0x122130112448201084032,0x1411441404222220a2022018,0x104430241082038030041,0x118110404242240021,0x16012041000f,0x780062070061064060])
(.leaf [0x78007006000f,0x124448202091,0x102421214088061021,0x1424302420c2038030042,0x1014222220a2062032022,0x150221228220084052050,0x1084124022412400a0,0x1184202010c40c0018,0x141140410208082,0x1124010a8028044012,0x110404041]))
(.leaf [0x780028044,0x1214210c40c0221021018,0x124448091202024,0x110424420082208041,0x144104401228220,0x1020a80a0214,0x101404088072,0x128120402084241201,0x41024000f,0x1181080a4,0x141140]))
(.leaf [0x112201448024012,0x1082140e0402,0x78003000f,0x141144140422430412032,0x221228220082410044,0x122130124128120241240,0x101404028052050,0x121242088421021042,0x142102208091424420,0x104202038041018,0x150118110222084401022])))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_50 : Win 11 (unpack 0x7804604504484444424414404304284244224214204184144124114104084044024012602502482442422412402302282242222212202182142122112102082042022011601501481441421411401301281241221211201181141121111101081041021010e00d00c80c40c20c10c00b00a80a40a20a10a009809409209109008808408208107807407207107006806406206106005805405205105004804404204103803403203103002802402202101801401201100f) :=
  tree_sound 11 z1130_50Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_52 : Win 11 (unpack 0x78046045044844444244144043042842442242142041841441241141040c40a40940840640540440340240126025024824424224124023022822422222122021821421221121020c20a20920820620520420320220116015014814414214114013012812412212112011811411211111010c10a1091081061051041031021010e00d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808608508408308208107807407207107006c06a06906806606506406306206106005c05a05905805605505405305205105004e04d04c04b04a04904804704604504404304204103c03a03903803603503403303203103002e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78046045044844444244144043042842442242142041841441241141040c40a40940840640540440340240126025024824424224124023022822422222122021821421221121020c20a20920820620520420320220116015014814414214114013012812412212112011811411211111010c10a1091081061051041031021010e00d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808608508408308208107807407207107006c06a06906806606506406306206106005c05a05905805605505405305205105004e04d04c04b04a04904804704604504404304204103c03a03903803603503403303203103002e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) 15 [(23,0xa9876534210),(27,0xa9876532410),(29,0xa9876532140),(30,0xa9876532104),(39,0xa9876354210),(43,0xa9876352410),(45,0xa9876352140),(46,0xa9876352104),(51,0xa9876325410),(53,0xa9876325140),(54,0xa9876325104),(57,0xa9876321540),(58,0xa9876321504),(60,0xa9876321054),(71,0xa9873654210),(75,0xa9873652410),(77,0xa9873652140),(78,0xa9873652104),(83,0xa9873625410),(85,0xa9873625140),(86,0xa9873625104),(89,0xa9873621540),(90,0xa9873621504),(92,0xa9873621054),(99,0xa9873265410),(101,0xa9873265140),(102,0xa9873265104),(105,0xa9873261540),(106,0xa9873261504),(108,0xa9873261054),(113,0xa9873216540),(114,0xa9873216504),(116,0xa9873216054),(120,0xa9873210654)] z1130_49 z1130_50 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_53Tree : Cert :=
(.split 25 [(41,0xa9876453210),(26,0xa9876543201),(42,0xa9876453201),(28,0xa9876543021),(44,0xa9876453021)]
(.split 38 [(22,0xa9876453210),(37,0xa9876543201),(21,0xa9876453201),(35,0xa9876543021),(19,0xa9876453021)]
(.split 265 [(266,0xa9876543201),(268,0xa9876543021),(137,0xa9786543210),(138,0xa9786543201),(140,0xa9786543021)]
(.split 1038 [(1037,0xa9876543201),(1035,0xa9876543021)]
(.split 529 [(545,0xa9876453210),(530,0xa9876543201),(546,0xa9876453201),(532,0xa9876543021),(548,0xa9876453021)]
(.split 196 [(194,0xa9876543120),(193,0xa9876543102),(324,0xa9786543210),(322,0xa9786543120),(321,0xa9786543102)]
(.split 1027 [(1029,0xa9876543120),(1030,0xa9876543102)]
(.leaf [0x78000f00700e00d00b,0x402201098088140024,0x205082108045005,0x408206110046006021,0x409220090104042009,0x470204081102,0x4074042030a0118043003018,0x40c2100c010100c022,0x40a12004400a011,0x401248084012,0x2020a8128014041028])
(.leaf [0x47000e00d00c,0x4042480a0102011,0x780024042009,0x40c408220082110041,0x206098118046006021018,0x4032100a8088104,0x20509012004500500a,0x202081128108014,0x2040c0101012028,0x201084140022,0x44]))
(.leaf [0x78000f00b00d009,0x1280a8402041014028,0x118203098403043003024018,0x108206202081470,0x12021040740600700e006,0x142205088405005042,0x1102010c4408022,0x14008240c02100c,0x14110120409040a00a,0x1022480a0404011,0x104220409401012]))
(.split 196 [(194,0xa9876543120),(324,0xa9786543210),(322,0xa9786543120)]
(.leaf [0x1022200c1081408014,0x104248401022,0x1202040c0409012009,0x128118108082405045005,0x14021108440a00a,0x14122220209040c404041,0x78004200c021,0x1102060a8407406046006028,0x224098088403043003024,0x47000f00700e00b00d,0x1010a0402044018])
(.leaf [0x14040740200d005,0x102224204098041018,0x78000b043003024,0x1181082020c4021,0x14110122040a00e00a,0x128081404012028,0x1102480a0406403405007,0x20647000f006009,0x12021108240c00c,0x104222090409408022,0x1420a8088401042014])))
(.leaf [0x2241181100c1081024,0x2122222021440c4009044,0x780045005012028,0x248101084022,0x40e220141090041,0x214128120043003014,0x203221201104098018,0x470205204102088,0x2111420a80a0011042,0x2101080c20c0021,0x401140082]))
(.leaf [0x2240c2082109024,0x4012142040a8088142042,0x405220098102045005018,0x40740e4062060a011000700e046006,0x4082220c4144044022011,0x47020320208c084,0x40a20522121120108a14000a,0x4022100c000c021,0x40c4042120c1081120012,0x780014043041028,0x403248090104003]))
(.split 138 [(140,0xa9876543120),(266,0xa9786543210),(268,0xa9786543120)]
(.split 1037 [(1035,0xa9876543120)]
(.split 194 [(196,0xa9876543120),(322,0xa9786543210),(324,0xa9786543120)]
(.leaf [0x118098221201018042,0x1020a021140c01100c,0x104089081202470,0x1090c022040900b009014,0x12008220540500d045015005,0x14009020440a408,0x110248401026,0x84203403043013003028,0x1411010a8088214210402,0x78002100a044,0x1281080c1212404041012])
(.leaf [0x78000d00c012,0x102089081204470,0x120084248403013003,0x118108203221201404,0x141101088210026,0x1090a021440900b009014,0x1280c2211015011028,0x14009040c40a408021,0x11020540504500500a,0x1440a8212202401044,0x104098220402041018]))
(.leaf [0xc1081118110026,0xc2142214043028042014,0xc40c0128108203212202,0x88102470204,0x8212040d210,0x9014414022120100a,0x780013003044,0xa80a0104402211011,0x84248021012,0x98141101220018,0x41]))
(.leaf [0x1180c4401018044,0x101084202470,0x14410408a211221201,0x120248015013011,0x1090c0210409009026,0x1410c1220408041014,0x1400a021240d40540c404012,0x142102081214204028,0x78002100c042,0x11020540200d045005,0x10c128108090203403043003])))
(.split 140 [(138,0xa9876543120),(268,0xa9786543210),(266,0xa9786543120)]
(.split 322 [(324,0xa9876543120),(194,0xa9786543210),(196,0xa9786543120)]
(.split 517 [(515,0xa9876543120)]
(.leaf [0x201404120088012,0x202405108090025045005,0x47010108400a,0x2221040c002302a022,0x780042024019,0x221408110082044021,0x21221040c1410c102c00c041,0x22422040a402140081,0x2484011020a0014,0x20640740e40600702600e046016006,0x2142044031280a8043003028])
(.leaf [0x222108090023022044,0x20540a1100a000a,0x404120042019,0x40e406101026046016006,0x2100c10c000e02a,0x47010208100c,0x4034021400a8088014,0x78004300302c024,0x248104082021,0x212202401128084028,0x22040c408141012041]))
(.leaf [0x21040a0c408410102a00a,0x22440102602c024,0x2032122024040a8128028,0x2222204080c10c0014,0x248407403110007023003,0x205405088045025005012,0x201470082104,0x780044022019,0x20640e40608112000e016006,0x2142044020a0108041,0x22140c09014200c021]))
(.leaf [0x22120114040a402014,0x22014410409040100a,0x210101082044028,0x248110407403007023003,0x20510a1020a0405045005,0x2121080c0012025021,0x2242142041420c2408043042,0x206128120081406046016006,0x780026024019,0x2221410c140402a022041,0x20320208c470])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_53 : Win 11 (unpack 0x78047040e40d40c40b40a40940840740640540440340240124822422222122021421221121020620520420320220114414214114012812011811010c10a1091081041021010c40c20c10c00a80a009809008c08a08908808408208104604504404304204102c02a02902802602502402302202101c01a01901801601501401301201100f00e00d00c00b00a009007006005003) :=
  tree_sound 11 z1130_53Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_55Tree : Cert :=
(.split 19 [(35,0xa9876453210),(21,0xa9876543120),(37,0xa9876453120)]
(.split 44 [(28,0xa9876453210),(42,0xa9876543120),(26,0xa9876453120)]
(.split 1035 [(1037,0xa9876543120)]
(.split 13 [(11,0xa9876543120)]
(.split 530 [(546,0xa9876453210),(532,0xa9876543120),(548,0xa9876453120)]
(.leaf [0x850c1081220402118108,0x8a0a8098088205405140005,0xc0211408011024,0xc4401128028044012,0xc208222120140c404110,0x8321040312004300300c,0x89204409109029019009042,0xa040a14110100a014,0x90248106021,0x8c084203202470,0x780045041018022])
(.leaf [0x9022040c14104304100c,0xc2224409109019009024042,0x205405118108045005022,0x8c098088221201402140,0xa8212404128029028,0xc408440a11002100a,0xc0408106011,0x890850830c1081120,0x780003018044,0x8a082204470101,0xa0248403401014]))
(.leaf [0x98090222404141101022,0xa80a0203403110043003,0xc10c20c0224204118018,0x88201470106,0x78000d042,0x81248012024,0xc4084212202401128028,0x8308a082214210140,0x21140a408120011044,0x220402108041014,0x22102100a]))
(.leaf [0xa021440b140014,0x8c0a8088212141041012,0x98090221201106,0x85222202118110045005,0x78002100c042,0x82205204470108,0xc20c0211210404128120,0x81248024,0xc1224220018,0xc4084101022,0x11028044]))
(.leaf [0xc1212210408141045041,0xa0204109019009042,0xc2082220409405401110,0x85202470108005,0x9020340304300302c,0xc408421140a12001100a,0x78002101a012044,0x98088222404101022,0x8908308a21440b14000b014,0xc0205221201402118018,0x81248106]))
(.split 1037 []
(.leaf [0x89081470106,0xc020140a12001400a,0x850c4084220402118018,0x8c22240c14110101c00c022,0xc1210408024041,0x90202401128108044,0xc2082224214204409109009,0x8a098088221404140021,0xa0248013,0xa820540511004500502a028,0x78000d02502c029042])
(.leaf [0xa821420412804102a028,0xc40c0221402118108021,0x98090224222220141101,0xa040d110042,0x88201470106,0x84248120013,0x780044018022,0x8a0c2082210024,0xc1081202014,0x14000a])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_55 : Win 11 (unpack 0x78047040d40c40b40a4094084054044034024012482242222212202142122112102052042032022011411401281201181101091081061010c40c20c10c00a80a009809008c08a08908808508408308208104504404304204102c02a02902802502402302202101c01a01901801501401301201100d00c00b00a009005003) :=
  tree_sound 11 z1130_55Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_57 : Win 11 (unpack 0x78047040e40d40c40b40a40940840740640540440340240124822422222122021421221121020620520420320220114414214114012812011811010c10a1091081061051041031021010c40c20c10c00a80a009809008c08a08908808608508408308208104604504404304204102c02a02902802602502402302202101c01a01901801601501401301201100f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047040e40d40c40b40a40940840740640540440340240124822422222122021421221121020620520420320220114414214114012812011811010c10a1091081061051041031021010c40c20c10c00a80a009809008c08a08908808608508408308208104604504404304204102c02a02902802602502402302202101c01a01901801601501401301201100f00e00d00c00b00a009007006005003) 262 [(261,0xa9876543201),(259,0xa9876543021),(134,0xa9786543210),(133,0xa9786543201),(131,0xa9786543021)] z1130_53 z1130_55 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_58Tree : Cert :=
(.split 515 [(517,0xa9876543120),(138,0xa7894560213),(140,0xa7894560123)]
(.split 28 [(69,0xa7894560213),(26,0xa9876543120),(67,0xa7894560123)]
(.split 1031 [(1038,0xa7894560213)]
(.split 276 [(324,0xa7894560213),(274,0xa9876543120),(322,0xa7894560123)]
(.split 546 [(548,0xa9876543120),(162,0xa7894560213),(164,0xa7894560123)]
(.split 1037 [(1035,0xa9876543120)]
(.split 518 [(134,0xa7894560213)]
(.leaf [0x122120214408014041,0x121082221044018021,0x78002400b003,0x1400a8204401012028,0x1090c4084212202409029009,0x1100c022000f00500a,0x124104091248402,0x10247000d00c,0x141101088210026022,0x1281181080c2201404042,0x1060a040600e007016046006])
(.leaf [0x1090c021040900d00b029009,0x1210c2221408014042021,0x104091248022,0x1400a8206401028,0x102088470005,0x14110108222000c,0x780044003018,0x1181100c4084201402,0x124122128120041,0x1080a0404012,0x2400a]))
(.leaf [0x106102201088470,0x1100c040d022,0x78000a024041,0x124104248091402,0x1411012062122020a8028,0x118108086026046006,0x1221211281202100c4044,0x1402040a0003018,0x221220084042,0x2140c2082014021,0x16012]))
(.leaf [0x1410a8214016014028041,0x1400a040d00f00e00d00c,0x121101082404018,0x104091222408,0x1240c021040b40102400a,0x1090a40c4084409012009,0x78004400b003,0x128118108086406007046006,0x1100c2204042029021,0x106102088201470,0x120248402005]))
(.leaf [0x128206086406046006029028,0x1411012240a400a024,0x1142480a2082401,0x1092222122020c4084409009,0x1212210c204200c021,0x108220091402044,0x1202100c040b00f00700e00b00d,0x780026022041018,0x1402010a80a0404012,0x12214210240d408005,0x204088470003]))
(.leaf [0x780014042029028,0x10120247000c,0x110088220407,0x124122120091248,0x1121421020a4224024009,0x1210c422104400a021,0x1141441040a2222408022,0x1411400a80a0212012,0x1091281181080c20c0204,0x84201018,0x82214210041]))
(.split 1031 []
(.split 38 []
(.leaf [0x1040c0222212202409009,0x1200c220104201c,0x1240a422440b00b043003024,0x1100a80a0204402041,0x122091248404022,0x1441411400a2082210408,0x10108447000a,0x106142112102088220401,0x121109128086206406046006029,0x780007045005028,0x1080c4221012044021])
(.leaf [0x78004300301c,0x108082470005,0x91248026,0x1090c421040b40900b044029009,0x1411010a80a0204012,0x142112102084221201408,0x1211281200c2404042,0x110088220402045041,0x1040c0212202401028,0x14414000a021]))
(.leaf [0x1410a222202201c041,0x1421441400a8210029028,0x1121020c40c0221220408,0x1100a0248407,0x78000a044021,0x104088201470,0x108091224204042,0x122121128120084,0x1240a4212202024009,0x1091010c2082,0x12])))
(.split 1038 []
(.split 262 []
(.split 1037 []
(.split 134 []
(.split 14 []
(.split 292 []
(.split 70 []
(.leaf [0x78000d045005012,0x14008a40401a00a021,0x1411010a2026018022,0x142091224408024042,0x1281211200c2082214204,0x1121100a40c4084409009,0x104088203470,0x1440a8210402044029028,0x1140a0248401016014,0x12210208c01c00c041,0x1091181080c0220406006])
(.leaf [0x109108084470,0x78000d01c00c022,0x122102091248404,0x118046018021,0x11211008c0a8088401,0x12112008a20401a00a,0x114104082409029009,0x1280c0203014028,0x140220408005012,0x1411010a4224402024,0xa20a0214210041]))
(.leaf [0x8c20347000c,0x12408a40101a00a,0x780016028012041,0x108091220406046006,0x1180c4045044018022,0x142112102084409029009,0x1100a2082248005,0xc221401c014042021,0x1090c021040200d,0x1411400a8088404,0x1010a0204408]))
(.leaf [0x1220a2045005018022,0x1120c4409044029009012,0x1141181100a0203,0x142091220404042,0x78000e021,0x1441411400a8088210402,0x124104082248401,0x1020a4224408024041,0x1281211200c20c0214014,0x109108204470,0x101084028]))
(.leaf [0x109108086470,0x78000d045005012,0x124122120091248,0x11822420401a018041,0x1141441040a8203028,0x128121214210042029,0x1121020a0409408044,0x14110101c00c022,0x1100c040400a021,0x142140088220401014,0x402024009]))
(.leaf [0x104088470203,0x1140a8402214014028041,0x1221121020c4084,0x12408a22402401a00a,0x1100c240d220042,0x1010a0248016006,0x118108086082021,0x780044018022,0x1281211200c0204012,0x144142091046,0x1411400a40a2210026]))
(.leaf [0x1280a8402214014029028,0x106088470,0x78001c00c022041,0x1411010a40a20a0408210,0x121404248012021,0x1090c20c040d40922000d009,0x108091224024042,0x12008c0c4084203,0x11804504401a018,0x11008a40120400a,0x140082005]))
(.leaf [0x1280a8203014028,0x1210c40c20c0210029021,0x124122120009,0x1141441040a2401022,0x1121181100a4224024041,0x102088470005,0x1411400a040e,0x142091220042,0x780045044018,0x109108082214204,0x101084248012])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_58 : Win 11 (unpack 0x78047040e40d40b4094084074064044024012482242222212202142122102062052042032022011441421411401281241221211201181141121101091081061041021010c40c20c00a80a40a20a009108c08a08808608408204604504404304204102902802602402202101c01a01801601401200f00e00d00c00b00a009007006005003) :=
  tree_sound 11 z1130_58Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_60Tree : Cert :=
(.split 262 []
(.split 518 []
(.split 7 []
(.split 38 []
(.split 70 []
(.split 290 []
(.split 515 []
(.leaf [0x1090c2082214029009014,0x124114144104088201402,0x1100a422440300b043003024,0x1281200c40c0212202401,0x108091222022044,0x1411400a20a021040c,0x78001a012045041,0x1121421020a8205005028,0x121086248016006021,0x10108a20447000a,0x118084221220042018])
(.leaf [0x104088203470,0x780012045044028,0x12414409100a,0x11214210240c021,0x1211280860c4084210029,0x1140a208a082041014,0x1400a80a0401016006,0x1411010a401a024018,0x1200c2214204042009,0x110248022005,0x1091181080c0224220402]))
(.leaf [0x1181100c4084221201402,0x14110108222040c,0x144091202044028,0x1140a0203403003014,0x1220c0205005018,0x1091080c2224214204042,0x10408a47000b00a,0x86248006021,0xa8088210043045041,0x780016029009,0x1400a421240101a012024]))
(.leaf [0x780046029021,0x10920447000b009,0x12209122240c022,0x1241211200c021201a012,0x112102088205224221,0x1100a2082248005,0x128108214403003014,0x1180a4203201024018,0x11410408a22000a041,0x1411010a80a0210402,0x140084202401028]))
(.leaf [0x780026041018,0x12009140c042,0x10408a20147000a,0x121109141101084212202,0x128118108203403043003,0x11222001a012045005,0x1100c20c40c0221029021,0x114082248401014,0x1440a021000b044009,0x1421020a8088205214204,0x140402028]))
(.leaf [0x88470007,0x780042014029028,0x1121020a40a0248401,0x12209122240c022,0x1091281181080c4202044,0x1441141040a208a0a8201,0x14122421420400a041,0x1241211200c021201a012,0x142140084221021018,0x1010c2082210024,0x110220402009]))
(.leaf [0x109101470206,0x78000b044029009,0x12214210240c091,0x12412112021008a0c2082,0x1122480a0012005,0x1441410a2022045018,0x1284030c4084003028,0x1141040a8088043041,0x1402010a401a00a024,0x1181104022210c0021,0x108401220042014]))
(.leaf [0x8447020100a,0x780043045041018,0x14009140c222202,0x1100a2248022005,0x1060c0221029021,0xa040320300b003014,0x1211200c421201a012044,0x1181080c2082401224220,0x1090a4210042024009,0x1280a8402205214204028,0x14110108a088]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_60 : Win 11 (unpack 0x78047040c4034024012482242222212202142122102062052042032022011441421411401281241221211201181141121101091081061041021010c40c20c00a80a40a20a009108a08808608408204604504404304204102902802602402202101a01801601401200b00a009007006005003) :=
  tree_sound 11 z1130_60Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_62 : Win 11 (unpack 0x78047040e40d40c40b40a4094084074064054044034024012482242222212202142122102062052042032022011441421411401281241221211201181141121101091081061041021010c40c20c00a80a40a20a009108c08a08808608408204604504404304204102902802602402202101c01a01801601401200f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047040e40d40c40b40a4094084074064054044034024012482242222212202142122102062052042032022011441421411401281241221211201181141121101091081061041021010c40c20c00a80a40a20a009108c08a08808608408204604504404304204102902802602402202101c01a01801601401200f00e00d00c00b00a009007006005003) 1036 [(1029,0xa7894560213),(1034,0xa9876543120),(1027,0xa7894560123)] z1130_58 z1130_60 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_63Tree : Cert :=
(.split 1038 []
(.split 1037 []
(.split 14 []
(.split 22 []
(.leaf [0x1010c40a4084212210408,0x106114124104248401,0x1120c0201404012028,0x102088205204470,0x1200c2082214409014009,0x14208c40c01c00d02c00c042,0x118109128108086206406046006,0x144140091220402,0x780044023018,0x1100a80a0202405045005,0x14108a22440a02401a00a041])
(.leaf [0x780016028041,0x110248404023,0x10208c47000d00c,0x14209140c02c042,0x14408a0a8088201044,0x1181091281080c4084202,0x1411010a4224402024018,0x1241040c021040a409408,0x12020540504500500a,0xc2082220009,0x1400a0204401]))
(.leaf [0x1120a4212409024012009,0x780044023018,0x142102224205214204408,0x1281181080c2405404042,0x120082248401014,0x144140091402028,0x88202470005,0x1100c022000e,0x124114104201,0x1410a80a0210045041,0x1091010c4084]))
(.leaf [0x780046044018,0x106086470206006,0x1121421020a040d,0x124091402248024,0x114144104088023,0x1281080c2214204042,0x1181100a40c4084202,0x14108a22422001a00a041,0x1400a8212016028012,0x120082201014,0x1010c0210]))
(.leaf [0x1180c0204018023,0x1091281080c2082214014,0x1141121100a0401248,0x102088470205201,0x141140224220012,0x144124104091202,0x1420a8210005028042,0x12040e041,0x1010c40a4084212,0x780024009,0x45044]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_63 : Win 11 (unpack 0x78047040e40d40c40a4094084064054044024012482242202142122102062052042022011441421411401281241201181141121101091081061041021010c40c20c00a80a40a009108c08a08808608408204604504404204102c02802402301c01a01801601401200e00d00c00a009006005) :=
  tree_sound 11 z1130_63Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_65 : Win 11 (unpack 0x78047040e40d40c40b40a4094084074064054044034024012482242222212202142122102062052042032022011441421411401281241221211201181141121101091081061041021010c40c20c00a80a40a20a009108c08a08808608408204604504404304204102c02a02902802602502402302202101c01a01801601401200f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047040e40d40c40b40a4094084074064054044034024012482242222212202142122102062052042032022011441421411401281241221211201181141121101091081061041021010c40c20c00a80a40a20a009108c08a08808608408204604504404304204102c02a02902802602502402302202101c01a01801601401200f00e00d00c00b00a009007006005003) 35 [(42,0xa7894560213),(37,0xa9876543120),(44,0xa7894560123)] z1130_62 z1130_63 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_66Tree : Cert :=
(.split 1031 []
(.split 1035 []
(.split 7 []
(.split 35 []
(.split 38 []
(.split 518 []
(.split 11 []
(.leaf [0x88205122112102405045005,0xc2224214204142409042009,0xc422112101a021044018,0x780046016006029028,0xc022220210c401,0x8422011040a00a041,0xa80a0203103403043003014,0x91248120406402,0xa221014110140402a022,0x8608a082201470,0xa4212140408012025024])
(.leaf [0x20210c470,0x78000b024,0x91222122408022044,0xa40c4084212210101,0x88224214204141402041,0xa20a80a0205110405045005,0x86221121406046006021018,0xc2201142042014028,0x82248120404,0xc0112102025,0x220140401016012]))
(.leaf [0x206088101470,0x9112202a022044,0x780043042024018,0x2100a40c408410340300b003,0xa20c2082110405409401,0x8a12101a00a025021,0xa8142112102404029028,0xa0140402009014,0x22014140a408045041,0x2212010c010c,0x248120012005]))
(.leaf [0x780043045041018,0x248091026,0x20308410347000b003,0x2200c0110403405409401,0x221121402029021014,0x2050a8088142112102005,0x2122020c4120009044,0x2010a010c012,0x20408a14110140a01a00a,0x214210082140408,0xc2404042028]))
(.leaf [0x2100c010c023,0x780046016006028,0x248091120406404,0x206086470009,0x2200c440a01a00a045044,0x21408a0c2082101014,0x205224204088142112102,0x2122020a80a0140405005,0xa4110409401042024,0x84141402041018,0x201408012]))
(.leaf [0x88470007,0x78001a012041024,0x2480a2122401022014,0x222212202084140409009,0x2010a40a80a0142112102,0x2100c2404042029028,0x20409140a02a00a,0x2210c010c402021,0x22421408a082141101,0xc4121120044018,0x220110408]))
(.leaf [0x86201470006,0xa40c408440b110,0x780046045044028,0x9122220210c,0xa2248122026022,0xc0206212214121016021,0xa80a0205142112102005,0xc2224042025024018,0x82221220140014,0x88204120012041,0x210404141101]))
(.leaf [0x47010120408a00a,0x4071102480a0,0x780012041028,0x12222209102a022044,0x1411402100a20a40a8,0x142112102221224220088,0x1212122140c0029021,0x10c2010c2042,0x82009024,0x1200c408401a018,0x408202014]))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_66 : Win 11 (unpack 0x78047040b40a40940840740640540440340240124822422222122021421221020620520420320220114214114012212112011211010c1031021010c40c20c00a80a40a20a009108a08808608408204604504404304204102a02902802602502402302202101a01801601401200b00a009007006005003) :=
  tree_sound 11 z1130_66Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_68 : Win 11 (unpack 0x78047040e40d40c40b40a40940840740640540440340240124822422222122021421221020620520420320220114414214114012812412212112011811411211010c10a1091081061051041031021010c40c20c00a80a40a20a009108c08a08808608408204604504404304204102c02a02902802602502402302202101c01a01801601401200f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047040e40d40c40b40a40940840740640540440340240124822422222122021421221020620520420320220114414214114012812412212112011811411211010c10a1091081061051041031021010c40c20c00a80a40a20a009108c08a08808608408204604504404304204102c02a02902802602502402302202101c01a01801601401200f00e00d00c00b00a009007006005003) 268 [(261,0xa7894560213),(266,0xa9876543120),(259,0xa7894560123)] z1130_65 z1130_66 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_69 : Win 11 (unpack 0x78047040e40d40c40b40a40940840740640540440340240124822422222122021421221121020620520420320220114414214114012812412212112011811411211111010c10a1091081061051041031021010c40c20c10c00a80a40a20a10a009809409209109008c08a08908808608508408308208104604504404304204102c02a02902802602502402302202101c01a01901801601501401301201100f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047040e40d40c40b40a40940840740640540440340240124822422222122021421221121020620520420320220114414214114012812412212112011811411211111010c10a1091081061051041031021010c40c20c10c00a80a40a20a10a009809409209109008c08a08908808608508408308208104604504404304204102c02a02902802602502402302202101c01a01901801601501401301201100f00e00d00c00b00a009007006005003) 145 [(161,0xa9876453210),(146,0xa9876543201),(162,0xa9876453201),(148,0xa9876543021),(164,0xa9876453021),(273,0xa9786543210),(289,0xa9786453210),(274,0xa9786543201),(290,0xa9786453201),(276,0xa9786543021),(292,0xa9786453021)] z1130_57 z1130_68 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_70Tree : Cert :=
(.split 131 [(133,0xa9876543120),(134,0xa9876543102),(137,0xa9876541320),(138,0xa9876541302),(140,0xa9876541032),(259,0xa9786543210),(261,0xa9786543120),(262,0xa9786543102),(265,0xa9786541320),(266,0xa9786541302),(268,0xa9786541032),(515,0xa7986543210),(517,0xa7986543120),(518,0xa7986543102),(521,0xa7986541320),(522,0xa7986541302),(524,0xa7986541032)]
(.split 76 [(44,0xa9875643210),(28,0xa9875463210),(74,0xa9876543120),(42,0xa9875643120),(26,0xa9875463120),(70,0xa9876541320),(38,0xa9875641320),(22,0xa9875461320),(73,0xa9876543102),(41,0xa9875643102),(25,0xa9875463102),(69,0xa9876541302),(37,0xa9875641302),(21,0xa9875461302),(67,0xa9876541032),(35,0xa9875641032),(19,0xa9875461032)]
(.split 1027 [(1029,0xa9876543120),(1030,0xa9876543102),(1033,0xa9876541320),(1034,0xa9876541302),(1036,0xa9876541032)]
(.leaf [0x204102081018,0x40d24012009000d007005,0x104088022041,0x40e4022100c000c021,0x408220101044012,0x470202084009,0x4074011100a0048006,0x40b14000f00e00b00a,0x780028014003,0x208082024011,0x404201108042])
(.leaf [0x78000e00d00c,0x470208102005,0x4032041100a0048,0x40c4042101010c0022,0x408140084012021,0x201120082018044,0x90028006041,0x220104088042011,0x24008100a024,0x202108014,0x9]))
(.split 21 [(37,0xa9876453210),(25,0xa9876542310),(41,0xa9876452310),(22,0xa9876543201),(38,0xa9876453201),(26,0xa9876542301),(42,0xa9876452301)]
(.leaf [0x4062101400a0006009,0x40a2011200c000a014,0x84022041018,0x40b407403409405401220090,0x404208110042021,0x10108204c,0x470102088005,0x408204012,0x202104081028,0x78000b007023013043003,0x402240108011024])
(.leaf [0x470201108082,0x78002302204c,0x40a4021400a0015,0x40b4012040c002a01a00a,0x406208101090026006,0x40321000b043003024,0x409240102084029009,0x408104012021,0x404110081042028,0x220088041,0x202120018])))
(.split 74 [(42,0xa9875643210),(26,0xa9875463210),(73,0xa9876543201),(41,0xa9875643201),(25,0xa9875463201),(70,0xa9876542310),(38,0xa9875642310),(22,0xa9875462310),(69,0xa9876542301),(37,0xa9875642301),(21,0xa9875462301)]
(.split 261 [(262,0xa9876543201),(265,0xa9876542310),(266,0xa9876542301),(517,0xa8976543210),(518,0xa8976543201),(521,0xa8976542310),(522,0xa8976542301)]
(.leaf [0x4022081040a0011,0x404240083028,0x780009044022,0x405220108005012,0x204102018041,0x47010108400a,0x401202090048024,0x40a4094081200c0014,0x406210140088006021,0x40e40d40c20c11008c00e00d04c,0x20110c02c01c00c042])
(.leaf [0x78004c048012021,0x47020a208105,0x408204110083,0x409209090009024042,0x40e40a20110a0a000e00a,0x406206140088006011,0x40220c08c02c01c00c041,0x40c4042021200c0,0x401220108014,0x240084018022,0x210102028044]))
(.leaf [0x40c14020c08c02c00c011,0x404110202028041,0x470104208083,0x4021012400a001c014,0x406106201088016006,0x40d10c1051092200c000d012,0x408206204090021,0x405108205015045005022,0x40112021008404a,0x780025026024018,0x409102209044019029009])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_70 : Win 11 (unpack 0x78047040e40d40c40b40a40940840740640540440340240124022021020c20a20920820620520420320220114012011010c10a1091081061051041031021010c00a009008c08a08908808608508408308208104c04a04904804604504404304204102c02a02902802602502402302202101c01a01901801601501401301201100f00e00d00c00b00a009007006005003) :=
  tree_sound 11 z1130_70Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_72 : Win 11 (unpack 0x78047040e40d40c40b40a40940840740640540440340240124824424224124022822422222122021821421221121020c20a20920820620520420320220114814414214114012812412212112011811411211111010c10a1091081061051041031021010c80c40c20c10c00a80a40a20a10a009809409209109008c08a08908808608508408308208104c04a04904804604504404304204102c02a02902802602502402302202101c01a01901801601501401301201100f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047040e40d40c40b40a40940840740640540440340240124824424224124022822422222122021821421221121020c20a20920820620520420320220114814414214114012812412212112011811411211111010c10a1091081061051041031021010c80c40c20c10c00a80a40a20a10a009809409209109008c08a08908808608508408308208104c04a04904804604504404304204102c02a02902802602502402302202101c01a01901801601501401301201100f00e00d00c00b00a009007006005003) 584 [(552,0xa9875643210),(536,0xa9875463210),(580,0xa9876542310),(548,0xa9875642310),(532,0xa9875462310),(578,0xa9876542130),(546,0xa9875642130),(530,0xa9875462130),(577,0xa9876542103),(545,0xa9875642103),(529,0xa9875462103),(328,0xa8976543210),(296,0xa8975643210),(280,0xa8975463210),(324,0xa8976542310),(292,0xa8975642310),(276,0xa8975462310),(322,0xa8976542130),(290,0xa8975642130),(274,0xa8975462130),(321,0xa8976542103),(289,0xa8975642103),(273,0xa8975462103),(200,0xa8796543210),(168,0xa8795643210),(152,0xa8795463210),(196,0xa8796542310),(164,0xa8795642310),(148,0xa8795462310),(194,0xa8796542130),(162,0xa8795642130),(146,0xa8795462130),(193,0xa8796542103),(161,0xa8795642103),(145,0xa8795462103)] z1130_70 z1130_69 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_73Tree : Cert :=
(.split 580 [(578,0xa9876543120),(577,0xa9876543102),(548,0xa9875643210),(546,0xa9875643120),(545,0xa9875643102),(324,0xa8976543210),(322,0xa8976543120),(321,0xa8976543102),(292,0xa8975643210),(290,0xa8975643120),(289,0xa8975643102),(196,0xa8796543210),(194,0xa8796543120),(193,0xa8796543102),(164,0xa8795643210),(162,0xa8795643120),(161,0xa8795643102)]
(.leaf [0xa8128210404029028042,0xa010c118108201402,0x8411020a40a02a00a041,0x780018021044,0x9014824804904a048024,0x8c10120240c02c04c00c,0x120240408017,0xc808908a098088104220,0xc0109209409009022,0x8214022820c218208401,0x8110a102204470])
(.split 137 [(138,0xa9876543201),(265,0xa9786543210),(266,0xa9786543201)]
(.split 290 [(289,0xa9876543201),(162,0xa9786543210),(161,0xa9786543201)]
(.leaf [0x84110222409049009022,0xc0102221404018021,0x8210c104201470,0x8114020240c02c00c,0x780048017,0xc2142228209218208042,0xa812824402902a028,0xa40a0148118108,0xc114121040a408024041,0xc808c098088101220402,0x9012412020a40104a00a])
(.leaf [0xa80c8088017,0x8420920a208470,0x90244409029009,0x78004904a048024,0x8c14110120240c02c00c,0x98122218401018,0xa114810c118108221402021,0x81110228404028042,0xa40a014020140a00a,0xc10c20c0104220408,0x82210041]))
(.leaf [0x128148108017,0x104089202470,0x10a09024440a02a00a,0x11022840202c028041,0x78004a048021,0x1220a222240c00c022,0x1211241200c020a218208,0x10c1180c2082221201,0x142102084220401018,0x1411400a4210408024,0x1010a0404042])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_73 : Win 11 (unpack 0x78047040c40a40940840440240124824424224124022822422222122021821020c20a20920820420220114814414214114012812412212112011811010c10a1091081041021010c80c40c20c10c00a80a40a20a10a009809008c08a08908808408208104c04a04904804404204102c02a02902802402202101801700c00a009) :=
  tree_sound 11 z1130_73Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_75 : Win 11 (unpack 0x78047040e40d40c40b40a40940840740640540440340240124824424224124022822422222122021821421221121020c20a20920820620520420320220114814414214114012812412212112011811411211111010c10a1091081061051041031021010c80c40c20c10c00a80a40a20a10a009809409209109008c08a08908808608508408308208104e04d04c04b04a04904804704604504404304204102e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047040e40d40c40b40a40940840740640540440340240124824424224124022822422222122021821421221121020c20a20920820620520420320220114814414214114012812412212112011811411211111010c10a1091081061051041031021010c80c40c20c10c00a80a40a20a10a009809409209109008c08a08908808608508408308208104e04d04c04b04a04904804704604504404304204102e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) 23 [(39,0xa9876453210),(71,0xa9874653210),(27,0xa9876542310),(43,0xa9876452310),(75,0xa9874652310),(29,0xa9876542130),(45,0xa9876452130),(77,0xa9874652130),(30,0xa9876542103),(46,0xa9876452103),(78,0xa9874652103)] z1130_72 z1130_73 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_76Tree : Cert :=
(.split 146 [(152,0x9a873214650),(148,0xa9876543120),(162,0xa9876453210),(168,0x9a873124650),(164,0xa9876453120),(194,0xa9874653210),(200,0x9a871324650),(196,0xa9874653120),(274,0xa9786543210),(280,0x9a783214650),(276,0xa9786543120),(290,0xa9786453210),(296,0x9a783124650),(292,0xa9786453120),(322,0xa9784653210),(328,0x9a781324650),(324,0xa9784653120)]
(.leaf [0x1210c0221025029021012,0x104089409220019009042,0x102088470201,0x1100a0402241045049041,0x105085405015005048022,0x120091408211013011044,0x103084403240023003018,0x14009040120e,0x141111109101082024,0x1080c10a1083081404210,0x780043028014])
(.split 265 [(321,0x9a873215640),(289,0x9a872315640),(261,0xa9876542310)]
(.leaf [0x148140092401024,0x1141441040a8088403003,0x1420a40a0211201408042,0x1181281080c1241404043041,0x102085405025045005018,0x124122120089240409019009,0x1110c80c0220402015011,0x780049014022048,0x1100a1221023029021044,0x1031010c4084210028,0x8120e470])
(.leaf [0x109084470,0x780023043003014,0x120092241408045041,0x1100a10c108120e,0x1440c4210403401044028,0x122085240405015005022,0x1240a4211402011024048,0x1020c80c0221025021,0x1141040a80a0201042,0x142140088220404,0x18])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_76 : Win 11 (unpack 0x78047040940840540440340240124124022122021121020e2011481441421411401281241221211201181141121111101091081051041031021010c80c40c20c10c00a80a40a20a10a0098094092091090089088085084083082081049048045044043042041029028025024023022021019018015014013012011009005003) :=
  tree_sound 11 z1130_76Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_78 : Win 11 (unpack 0x78047040e40d40c40b40a40940840740640540440340240124824424224124022822422222122021821421221121020e20d20c20b20a20920820720620520420320220114814414214114012812412212112011811411211111010e10d10c10b10a1091081071061051041031021010c80c40c20c10c00a80a40a20a10a009809409209109008e08d08c08b08a08908808708608508408308208104e04d04c04b04a04904804704604504404304204102e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047040e40d40c40b40a40940840740640540440340240124824424224124022822422222122021821421221121020e20d20c20b20a20920820720620520420320220114814414214114012812412212112011811411211111010e10d10c10b10a1091081071061051041031021010c80c40c20c10c00a80a40a20a10a009809409209109008e08d08c08b08a08908808708608508408308208104e04d04c04b04a04904804704604504404304204102e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) 526 [(525,0xa9876543201),(523,0xa9876543021),(519,0xa9876540321),(270,0xa8976543210),(269,0xa8976543201),(267,0xa8976543021),(263,0xa8976540321),(142,0xa8796543210),(141,0xa8796543201),(139,0xa8796543021),(135,0xa8796540321)] z1130_75 z1130_76 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private def z1130_79Tree : Cert :=
(.split 586 [(585,0xa9876543201),(554,0xa9875643210),(553,0xa9875643201),(582,0xa9876542310),(581,0xa9876542301),(550,0xa9875642310),(549,0xa9875642301),(330,0xa8976543210),(329,0xa8976543201),(298,0xa8975643210),(297,0xa8975643201),(326,0xa8976542310),(325,0xa8976542301),(294,0xa8975642310),(293,0xa8975642301)]
(.split 300 [(332,0xa9875643210),(269,0x798a1043265),(270,0x798a1043256),(556,0xa8976543210),(588,0xa8975643210),(525,0x789a1043265),(526,0x789a1043256)]
(.split 522 [(521,0xa9876543201),(584,0x798a1043265),(552,0x798a0143265),(518,0xa9876542310),(517,0xa9876542301),(580,0x798a1042365),(548,0x798a0142365),(266,0xa8976543210),(265,0xa8976543201),(328,0x789a1043265),(296,0x789a0143265),(262,0xa8976542310),(261,0xa8976542301),(324,0x789a1042365),(292,0x789a0142365)]
(.split 45 [(77,0xa9875643210),(46,0xa9876543201),(78,0xa9875643201)]
(.split 204 [(172,0xa9875643210),(1038,0x798a1043265),(1037,0x798a1043256)]
(.split 37 [(69,0xa9875643210),(38,0xa9876543201),(70,0xa9875643201),(41,0xa9876542310),(73,0xa9875642310),(42,0xa9876542301),(74,0xa9875642301)]
(.leaf [0x2422021140a8401028014,0x2412011181080a4402024,0x2101221200c4409408044,0x102084470009,0x2142041211010c040a00a,0x21c20c11c10c08c40c00e00d04c02c01c00c,0x222141088404022041,0x2182081421400a0405005,0x2212201100c8406048006,0x240104093,0x780018042021])
(.leaf [0x24124011008440a02a00a,0x2142041221020c0409408,0x2101411010a8406028006,0x780009014022,0x242222202114104088401,0x1200c804c04a049048,0x22014009340c404,0x2011080c4046044,0x21c21811c1180a040201c018041,0x20c10c08c47000e00c,0x208142025042]))
(.leaf [0x118218405025005018042,0x78001402902a028,0x114104222242202409009,0x140220404093,0x101208470006,0x1212214020cc021,0x14124140640a0a0041,0x122142102214210408,0x110201026024,0x12020440100a,0x108240022]))
(.leaf [0x2011200c440a00a044,0x780018046006,0x2421140a040104a014042,0x2221040c8048022,0x218214210142122102,0x220140093408,0x2021100c002d,0x241141088406402041,0x208101084470,0x240118108404,0x204]))
(.split 45 [(77,0xa9875643210)]
(.split 204 [(172,0xa9875643210)]
(.split 44 [(76,0xa9875643210)]
(.split 324 [(292,0xa9875643210)]
(.split 37 [(69,0xa9875643210)]
(.leaf [0x1212440c4046044018021,0x780014049029009,0x11020540d4050a000d005042,0x1411402142044020a8028,0x1482244010a4026024048,0x142122102210409408084,0x11c10c24140c08c01c00c041022,0x10510120a470,0x1061141042212010c8088,0x1091181082204060c0006,0x128120240404093])
(.leaf [0x780025018042,0x10420a470,0x10c24040c09300c,0x11c1142414020a001c014041,0x10121008c0c4084022,0x1061421022010a8028,0x1482204060c8006049048,0x141140214204408,0x122120244409044009,0x1091281181084040c0,0x110401088046]))
(.leaf [0x144093028,0x10120a470084,0x780026006018041,0x1022104010a40a80a0,0x11022040d4050c000d005,0x12122140c08c01c00c021042,0x109214409014029049009,0x2244020c8025024048,0x128118108241240406404,0x122205204408022,0x120201088]))
(.leaf [0x14009302c,0x780014009042,0x105205470088005,0x1482204054064040c8048,0x1061141042410a0049041,0x109141121101214204402,0x14420a0c4044021,0x142122102210409401084,0x118108244240022,0x1102212014080c0006,0x120045046018]))
(.leaf [0x124224093408024,0x1212210cc402021,0x780025005018042,0x10510420a470,0x109141101210406026006,0x128122120240405404,0x114118110241041022,0x106142102201028,0x1082052142040a0,0x140220409401014,0x29009]))
(.leaf [0x120093404048,0x1442440c4401046044018,0x1411421402142100a0408,0x78002d042,0x106104201088470,0x1012200c80c0406006,0x122102241240014,0x11411020a041,0x148118108084022,0x204402])))
(.leaf [0x206202101088470,0x2440c4018046045044,0x780049009014022,0x2481020c8405401048,0x24012c093,0x2100c040a402021,0x20a2182081410a0404041,0x242222110084409408,0x209241221201406006,0x20521420414204a042,0x22014000a005]))
(.split 269 [(293,0x9a876315240),(300,0x798a1043265)]
(.split 1029 [(1036,0xa7894560213),(548,0x7a894015263),(517,0x9a876315240),(164,0x798a1043265),(140,0x978a1360245)]
(.leaf [0x1051010a024a,0x1181100c0225201026024,0x1291221200c4084210409009,0x11c10c114145126106124104041,0x1280a8214402014029028,0x121221406404018021,0x78002d00d045025005,0x1020ac40d40101c02c00c,0x144093220408044,0x141140088204022,0x109108470006])
(.leaf [0x1100a024a405,0x780026024009,0x10c08c20147000c,0x140093224204408,0x1261241291281211221200c0210,0x1181091080c4044022,0x1411010ac0a40a840202c,0x11c11421401c014021,0x106144104029028,0x88221220006,0x102084018041]))
(.leaf [0x4060a8210006028041,0x1024080c4084221021,0x1104010a4224026024,0xa024a014,0x1221204040c0201018,0x10d470,0x780044022,0x140093220,0x402088214204])))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_79 : Win 11 (unpack 0x78047040e40d40c40a40940840640540440240124c24a24924824624524424224124022c22a22922822622522422222122021c21821421020e20d20c20a20920820620520420220114c14a14914814614514414214114012c12a12912812612512412212112011c11811411010e10d10c10a1091081061051041021010cc0c80c40c00ac0a80a40a009308c08808404e04d04c04a04904804604504404204102e02d02c02a02902802602502402202101c01801400e00d00c00a009006005) :=
  tree_sound 11 z1130_79Tree _ (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_81 : Win 11 (unpack 0x78047040e40d40c40b40a40940840740640540440340240124c24a24924824624524424324224124022c22a22922822622522422322222122021c21a21921821621521421321221121020e20d20c20b20a20920820720620520420320220114c14a14914814614514414314214114012c12a12912812612512412312212112011c11a11911811611511411311211111010e10d10c10b10a1091081071061051041031021010cc0ca0c90c80c60c50c40c30c20c10c00ac0aa0a90a80a60a50a40a30a20a10a009c09a09909809609509409309209109008e08d08c08b08a08908808708608508408308208104e04d04c04b04a04904804704604504404304204102e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047040e40d40c40b40a40940840740640540440340240124c24a24924824624524424324224124022c22a22922822622522422322222122021c21a21921821621521421321221121020e20d20c20b20a20920820720620520420320220114c14a14914814614514414314214114012c12a12912812612512412312212112011c11a11911811611511411311211111010e10d10c10b10a1091081071061051041031021010cc0ca0c90c80c60c50c40c30c20c10c00ac0aa0a90a80a60a50a40a30a20a10a009c09a09909809609509409309209109008e08d08c08b08a08908808708608508408308208104e04d04c04b04a04904804704604504404304204102e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) 147 [(163,0xa9876453210),(195,0xa9874653210),(149,0xa9876543120),(165,0xa9876453120),(197,0xa9874653120),(150,0xa9876543102),(166,0xa9876453102),(198,0xa9874653102),(153,0xa9876541320),(169,0xa9876451320),(201,0xa9874651320),(154,0xa9876541302),(170,0xa9876451302),(202,0xa9874651302),(156,0xa9876541032),(172,0xa9876451032),(204,0xa9874651032),(275,0xa9786543210),(291,0xa9786453210),(323,0xa9784653210),(277,0xa9786543120),(293,0xa9786453120),(325,0xa9784653120),(278,0xa9786543102),(294,0xa9786453102),(326,0xa9784653102),(281,0xa9786541320),(297,0xa9786451320),(329,0xa9784651320),(282,0xa9786541302),(298,0xa9786451302),(330,0xa9784651302),(284,0xa9786541032),(300,0xa9786451032),(332,0xa9784651032),(531,0xa7986543210),(547,0xa7986453210),(579,0xa7984653210),(533,0xa7986543120),(549,0xa7986453120),(581,0xa7984653120),(534,0xa7986543102),(550,0xa7986453102),(582,0xa7984653102),(537,0xa7986541320),(553,0xa7986451320),(585,0xa7984651320),(538,0xa7986541302),(554,0xa7986451302),(586,0xa7984651302),(540,0xa7986541032),(556,0xa7986451032),(588,0xa7984651032)] z1130_78 z1130_79 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem z1130_82 : Win 11 (unpack 0x78047046846446246146045845445245145044c44a44944844644544444344244144043843443243143042c42a42942842642542442342242142041c41a41941841641541441341241141040e40d40c40b40a40940840740640540440340240127026826426226126025825425225125024c24a24924824624524424324224124023823423223123022c22a22922822622522422322222122021c21a21921821621521421321221121020e20d20c20b20a20920820720620520420320220117016816416216116015815415215115014c14a14914814614514414314214114013813413213113012c12a12912812612512412312212112011c11a11911811611511411311211111010e10d10c10b10a1091081071061051041031021010f00e80e40e20e10e00d80d40d20d10d00cc0ca0c90c80c60c50c40c30c20c10c00b80b40b20b10b00ac0aa0a90a80a60a50a40a30a20a10a009c09a09909809609509409309209109008e08d08c08b08a08908808708608508408308208107807407207107006c06a06906806606506406306206106005c05a05905805605505405305205105004e04d04c04b04a04904804704604504404304204103c03a03903803603503403303203103002e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) :=
  join (unpack 0x78047046846446246146045845445245145044c44a44944844644544444344244144043843443243143042c42a42942842642542442342242142041c41a41941841641541441341241141040e40d40c40b40a40940840740640540440340240127026826426226126025825425225125024c24a24924824624524424324224124023823423223123022c22a22922822622522422322222122021c21a21921821621521421321221121020e20d20c20b20a20920820720620520420320220117016816416216116015815415215115014c14a14914814614514414314214114013813413213113012c12a12912812612512412312212112011c11a11911811611511411311211111010e10d10c10b10a1091081071061051041031021010f00e80e40e20e10e00d80d40d20d10d00cc0ca0c90c80c60c50c40c30c20c10c00b80b40b20b10b00ac0aa0a90a80a60a50a40a30a20a10a009c09a09909809609509409309209109008e08d08c08b08a08908808708608508408308208107807407207107006c06a06906806606506406306206106005c05a05905805605505405305205105004e04d04c04b04a04904804704604504404304204103c03a03903803603503403303203103002e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003) 1136 [(1128,0xa9876534210),(1112,0xa9876354210),(1080,0xa9873654210),(1124,0xa9876532410),(1108,0xa9876352410),(1076,0xa9873652410),(1100,0xa9876325410),(1068,0xa9873625410),(1052,0xa9873265410),(1122,0xa9876532140),(1106,0xa9876352140),(1074,0xa9873652140),(1098,0xa9876325140),(1066,0xa9873625140),(1050,0xa9873265140),(1094,0xa9876321540),(1062,0xa9873621540),(1046,0xa9873261540),(1038,0xa9873216540),(1121,0xa9876532104),(1105,0xa9876352104),(1073,0xa9873652104),(1097,0xa9876325104),(1065,0xa9873625104),(1049,0xa9873265104),(1093,0xa9876321504),(1061,0xa9873621504),(1045,0xa9873261504),(1037,0xa9873216504),(1091,0xa9876321054),(1059,0xa9873621054),(1043,0xa9873261054),(1035,0xa9873216054),(1031,0xa9873210654),(624,0x9a876543210),(616,0x9a876534210),(600,0x9a876354210),(568,0x9a873654210),(612,0x9a876532410),(596,0x9a876352410),(564,0x9a873652410),(588,0x9a876325410),(556,0x9a873625410),(540,0x9a873265410),(610,0x9a876532140),(594,0x9a876352140),(562,0x9a873652140),(586,0x9a876325140),(554,0x9a873625140),(538,0x9a873265140),(582,0x9a876321540),(550,0x9a873621540),(534,0x9a873261540),(526,0x9a873216540),(609,0x9a876532104),(593,0x9a876352104),(561,0x9a873652104),(585,0x9a876325104),(553,0x9a873625104),(537,0x9a873265104),(581,0x9a876321504),(549,0x9a873621504),(533,0x9a873261504),(525,0x9a873216504),(579,0x9a876321054),(547,0x9a873621054),(531,0x9a873261054),(523,0x9a873216054),(519,0x9a873210654),(368,0x98a76543210),(360,0x98a76534210),(344,0x98a76354210),(312,0x98a73654210),(356,0x98a76532410),(340,0x98a76352410),(308,0x98a73652410),(332,0x98a76325410),(300,0x98a73625410),(284,0x98a73265410),(354,0x98a76532140),(338,0x98a76352140),(306,0x98a73652140),(330,0x98a76325140),(298,0x98a73625140),(282,0x98a73265140),(326,0x98a76321540),(294,0x98a73621540),(278,0x98a73261540),(270,0x98a73216540),(353,0x98a76532104),(337,0x98a76352104),(305,0x98a73652104),(329,0x98a76325104),(297,0x98a73625104),(281,0x98a73265104),(325,0x98a76321504),(293,0x98a73621504),(277,0x98a73261504),(269,0x98a73216504),(323,0x98a76321054),(291,0x98a73621054),(275,0x98a73261054),(267,0x98a73216054),(263,0x98a73210654),(240,0x987a6543210),(232,0x987a6534210),(216,0x987a6354210),(184,0x987a3654210),(228,0x987a6532410),(212,0x987a6352410),(180,0x987a3652410),(204,0x987a6325410),(172,0x987a3625410),(156,0x987a3265410),(226,0x987a6532140),(210,0x987a6352140),(178,0x987a3652140),(202,0x987a6325140),(170,0x987a3625140),(154,0x987a3265140),(198,0x987a6321540),(166,0x987a3621540),(150,0x987a3261540),(142,0x987a3216540),(225,0x987a6532104),(209,0x987a6352104),(177,0x987a3652104),(201,0x987a6325104),(169,0x987a3625104),(153,0x987a3265104),(197,0x987a6321504),(165,0x987a3621504),(149,0x987a3261504),(141,0x987a3216504),(195,0x987a6321054),(163,0x987a3621054),(147,0x987a3261054),(139,0x987a3216054),(135,0x987a3210654)] z1130_52 z1130_81 (by decide +kernel)

end OrbitColor

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  classical
  intro L lo lin cov core size large hi four
  obtain ⟨b, hb, card⟩ := four
  apply OrbitColor.from_root (n := 11) (k := 4) (mask := 1920) (by decide) (by decide) _ L lin lo hi b hb card
  have same : OrbitColor.rootList 11 4 1920 = OrbitColor.unpack 0x78047046846446246146045845445245145044c44a44944844644544444344244144043843443243143042c42a42942842642542442342242142041c41a41941841641541441341241141040e40d40c40b40a40940840740640540440340240127026826426226126025825425225125024c24a24924824624524424324224124023823423223123022c22a22922822622522422322222122021c21a21921821621521421321221121020e20d20c20b20a20920820720620520420320220117016816416216116015815415215115014c14a14914814614514414314214114013813413213113012c12a12912812612512412312212112011c11a11911811611511411311211111010e10d10c10b10a1091081071061051041031021010f00e80e40e20e10e00d80d40d20d10d00cc0ca0c90c80c60c50c40c30c20c10c00b80b40b20b10b00ac0aa0a90a80a60a50a40a30a20a10a009c09a09909809609509409309209109008e08d08c08b08a08908808708608508408308208107807407207107006c06a06906806606506406306206106005c05a05905805605505405305205105004e04d04c04b04a04904804704604504404304204103c03a03903803603503403303203103002e02d02c02b02a02902802702602502402302202101e01d01c01b01a01901801701601501401301201100f00e00d00c00b00a009007006005003 := by decide +kernel
  rw [same]
  exact OrbitColor.z1130_82
