import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
A finite search certificate for linear block families. A branch either excludes an orbit
of candidate blocks, or fixes one representative and removes incompatible blocks.
At a leaf, each color class forbids intersections of size exactly one.

Mask and permutation lemmas adapted from the merged
proofs/Erdos19.erdos_19.variants.lt_ten.lean (Apache-2.0).
The relabeling lemma is from proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H3.lean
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

def nibble (w i : ℕ) : ℕ := (w >>> (4 * i)) % 16

def selectColor : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | x :: xs, w, i, c =>
    let rest := selectColor xs w (i + 1) c
    if nibble w i = c then x :: rest else rest

def pack12 (l : List ℕ) : ℕ := l.foldr (fun a s ↦ (a % 4096) + 4096 * s) 0

def colorGroups (n : ℕ) (D : List ℕ) (w : ℕ) : List ℕ :=
  (List.range n).map fun c ↦ pack12 (selectColor D w 0 c)

inductive Cert where
  | leaf (colors : ℕ)
  | split (a : ℕ) (ps : List (ℕ × ℕ)) (l r : Cert)

def checkTree (n : ℕ) (D : List ℕ) : Cert → Bool
  | .leaf w => colorsOK n D (colorGroups n D w)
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


set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def tripleTree : Cert :=
(.split 56 [(88,0xa9875643210),(104,0xa9875463210),(112,0xa9875436210),(152,0xa9857643210),(168,0xa9857463210),(176,0xa9857436210),(200,0xa9854763210),(208,0xa9854736210),(224,0xa9854376210),(280,0xa9587643210),(296,0xa9587463210),(304,0xa9587436210),(328,0xa9584763210),(336,0xa9584736210),(352,0xa9584376210),(392,0xa9548763210),(400,0xa9548736210),(416,0xa9548376210),(448,0xa9543876210),(536,0xa5987643210),(552,0xa5987463210),(560,0xa5987436210),(584,0xa5984763210),(592,0xa5984736210),(608,0xa5984376210),(648,0xa5948763210),(656,0xa5948736210),(672,0xa5948376210),(704,0xa5943876210),(776,0xa5498763210),(784,0xa5498736210),(800,0xa5498376210),(832,0xa5493876210),(896,0xa5439876210),(1048,0x5a987643210),(1064,0x5a987463210),(1072,0x5a987436210),(1096,0x5a984763210),(1104,0x5a984736210),(1120,0x5a984376210),(1160,0x5a948763210),(1168,0x5a948736210),(1184,0x5a948376210),(1216,0x5a943876210),(1288,0x5a498763210),(1296,0x5a498736210),(1312,0x5a498376210),(1344,0x5a493876210),(1408,0x5a439876210),(1544,0x54a98763210),(1552,0x54a98736210),(1568,0x54a98376210),(1600,0x54a93876210),(1664,0x54a39876210),(1792,0x543a9876210)]
(.split 28 [(25,0xa9876543102),(26,0xa9876543120),(41,0xa9876453102),(42,0xa9876453120),(44,0xa9876453210),(49,0xa9876435102),(50,0xa9876435120),(52,0xa9876435210),(73,0xa9874653102),(74,0xa9874653120),(76,0xa9874653210),(81,0xa9874635102),(82,0xa9874635120),(84,0xa9874635210),(97,0xa9874365102),(98,0xa9874365120),(100,0xa9874365210),(137,0xa9847653102),(138,0xa9847653120),(140,0xa9847653210),(145,0xa9847635102),(146,0xa9847635120),(148,0xa9847635210),(161,0xa9847365102),(162,0xa9847365120),(164,0xa9847365210),(193,0xa9843765102),(194,0xa9843765120),(196,0xa9843765210),(265,0xa9487653102),(266,0xa9487653120),(268,0xa9487653210),(273,0xa9487635102),(274,0xa9487635120),(276,0xa9487635210),(289,0xa9487365102),(290,0xa9487365120),(292,0xa9487365210),(321,0xa9483765102),(322,0xa9483765120),(324,0xa9483765210),(385,0xa9438765102),(386,0xa9438765120),(388,0xa9438765210),(521,0xa4987653102),(522,0xa4987653120),(524,0xa4987653210),(529,0xa4987635102),(530,0xa4987635120),(532,0xa4987635210),(545,0xa4987365102),(546,0xa4987365120),(548,0xa4987365210),(577,0xa4983765102),(578,0xa4983765120),(580,0xa4983765210),(641,0xa4938765102),(642,0xa4938765120),(644,0xa4938765210),(769,0xa4398765102),(770,0xa4398765120),(772,0xa4398765210),(1033,0x4a987653102),(1034,0x4a987653120),(1036,0x4a987653210),(1041,0x4a987635102),(1042,0x4a987635120),(1044,0x4a987635210),(1057,0x4a987365102),(1058,0x4a987365120),(1060,0x4a987365210),(1089,0x4a983765102),(1090,0x4a983765120),(1092,0x4a983765210),(1153,0x4a938765102),(1154,0x4a938765120),(1156,0x4a938765210),(1281,0x4a398765102),(1282,0x4a398765120),(1284,0x4a398765210),(1537,0x43a98765102),(1538,0x43a98765120),(1540,0x43a98765210)]
(.leaf 0x8139742652457a91869730a4510a28673816942625145839307a)
(.split 97 [(98,0xa9876543201),(161,0xa9867543210),(162,0xa9867543201),(193,0xa9865743210),(194,0xa9865743201),(289,0xa9687543210),(290,0xa9687543201),(321,0xa9685743210),(322,0xa9685743201),(385,0xa9658743210),(386,0xa9658743201),(545,0xa6987543210),(546,0xa6987543201),(577,0xa6985743210),(578,0xa6985743201),(641,0xa6958743210),(642,0xa6958743201),(769,0xa6598743210),(770,0xa6598743201),(1057,0x6a987543210),(1058,0x6a987543201),(1089,0x6a985743210),(1090,0x6a985743201),(1153,0x6a958743210),(1154,0x6a958743201),(1281,0x6a598743210),(1282,0x6a598743201),(1537,0x65a98743210),(1538,0x65a98743201)]
(.split 41 [(42,0xa9876543201),(49,0xa9876534210),(50,0xa9876534201),(73,0xa9875643210),(74,0xa9875643201),(81,0xa9875634210),(82,0xa9875634201),(137,0xa9857643210),(138,0xa9857643201),(145,0xa9857634210),(146,0xa9857634201),(265,0xa9587643210),(266,0xa9587643201),(273,0xa9587634210),(274,0xa9587634201),(521,0xa5987643210),(522,0xa5987643201),(529,0xa5987634210),(530,0xa5987634201),(1033,0x5a987643210),(1034,0x5a987643201),(1041,0x5a987634210),(1042,0x5a987634201)]
(.split 164 [(100,0xa9867543210),(196,0xa9875643210),(292,0xa9786543210),(324,0xa9785643210),(388,0xa9758643210),(548,0xa7986543210),(580,0xa7985643210),(644,0xa7958643210),(772,0xa7598643210),(1060,0x7a986543210),(1092,0x7a985643210),(1156,0x7a958643210),(1284,0x7a598643210),(1540,0x75a98643210)]
(.leaf 0x60832a45917a03519842a483615794605319246865807730a92)
(.leaf 0x99884001a672343a25601278066712459152836379a844092365a71))
(.split 196 [(324,0xa9786543210),(388,0xa9768543210),(580,0xa7986543210),(644,0xa7968543210),(772,0xa7698543210),(1092,0x7a986543210),(1156,0x7a968543210),(1284,0x7a698543210),(1540,0x76a98543210)]
(.split 74 [(81,0xa9876510243),(138,0xa9867543210),(145,0xa9867510243),(266,0xa9687543210),(273,0xa9687510243),(522,0xa6987543210),(529,0xa6987510243),(1034,0x6a987543210),(1041,0x6a987510243)]
(.leaf 0x493170a5672870569882a311855630462788a249566290a394443611a770)
(.leaf 0x68a911353740213a00857298407229594a6348721158263600158a49356a57))
(.leaf 0x66990244758a3175874082999a581351aa44462360763a289819366a4583175003aa2)))
(.split 138 [(146,0xa9876534210),(162,0xa9874365012),(194,0xa9873465012),(266,0xa9786543210),(274,0xa9786534210),(290,0xa9784365012),(322,0xa9783465012),(522,0xa7986543210),(530,0xa7986534210),(546,0xa7984365012),(578,0xa7983465012),(1034,0x7a986543210),(1042,0x7a986534210),(1058,0x7a984365012),(1090,0x7a983465012)]
(.split 385 [(388,0xa9874365012),(641,0xa8976543210),(644,0xa8974365012),(769,0xa8796543210),(772,0xa8794365012),(1153,0x8a976543210),(1156,0x8a974365012),(1281,0x8a796543210),(1284,0x8a794365012),(1537,0x87a96543210),(1540,0x87a94365012)]
(.split 137 [(145,0xa9876534210),(164,0xa9874365012),(196,0xa9873465012),(265,0xa9786543210),(273,0xa9786534210),(292,0xa9784365012),(324,0xa9783465012),(521,0xa7986543210),(529,0xa7986534210),(548,0xa7984365012),(580,0xa7983465012),(1033,0x7a986543210),(1041,0x7a986534210),(1060,0x7a984365012),(1092,0x7a983465012)]
(.leaf 0x66310025874a93075a84297192576a8344631a9801983781a4932012465)
(.leaf 0x2286475531aa934034aa01975580368077a5221a89296613254636a8608029049771))
(.split 642 [(770,0xa9786543210),(1154,0x9a876543210),(1282,0x9a786543210)]
(.leaf 0x7777636211a08899654898183a20655840a54572051993457306a7a20a9981a8431632)
(.leaf 0x588222593a5711445609613492707a973801a45877744a80652913983001865932a)))
(.split 290 [(292,0xa9846573120),(322,0xa9875643210),(324,0xa9845673120),(546,0xa8976543210),(548,0xa8946573120),(578,0xa8975643210),(580,0xa8945673120),(1058,0x8a976543210),(1060,0x8a946573120),(1090,0x8a975643210),(1092,0x8a945673120)]
(.split 770 [(772,0xa9846573120),(1282,0x9a876543210),(1284,0x9a846573120),(1538,0x98a76543210),(1540,0x98a46573120)]
(.split 529 [(273,0xa8976543210),(385,0xa8946573120),(641,0xa9846573120),(1041,0x9a876543210),(1153,0x9a846573120)]
(.leaf 0x66805274998a1389988532a4470144a15527362995a76153043624889670275a)
(.leaf 0x4a05998377a216a1aa69038246697835548273502158451075a682a9473))
(.leaf 0xa44a607672519163a86522273908168133947872178480a598a13305a22a9746950))
(.split 641 [(772,0xa9784365012),(1153,0x9a876543210),(1284,0x9a784365012)]
(.split 529 [(580,0xa9784365012),(1041,0x9a876543210),(1092,0x9a784365012)]
(.leaf 0x188877a269154403160667700993a4253435382a905145a406189a1355781280679a2)
(.leaf 0x800779684482aa158319551714a3627000361244a83a47189259903269475a6))
(.leaf 0x1331225510847999a610a05822296aa79409a68334407334a2175749a702485106))))))
(.split 193 [(194,0xa9876543201),(196,0xa9876543021),(200,0xa9876210543),(208,0xa9876201543),(224,0xa9876021543),(321,0xa9786543210),(322,0xa9786543201),(324,0xa9786543021),(328,0xa9786210543),(336,0xa9786201543),(352,0xa9786021543),(385,0xa9768543210),(386,0xa9768543201),(388,0xa9768543021),(392,0xa9768210543),(400,0xa9768201543),(416,0xa9768021543),(577,0xa7986543210),(578,0xa7986543201),(580,0xa7986543021),(584,0xa7986210543),(592,0xa7986201543),(608,0xa7986021543),(641,0xa7968543210),(642,0xa7968543201),(644,0xa7968543021),(648,0xa7968210543),(656,0xa7968201543),(672,0xa7968021543),(769,0xa7698543210),(770,0xa7698543201),(772,0xa7698543021),(776,0xa7698210543),(784,0xa7698201543),(800,0xa7698021543),(1089,0x7a986543210),(1090,0x7a986543201),(1092,0x7a986543021),(1096,0x7a986210543),(1104,0x7a986201543),(1120,0x7a986021543),(1153,0x7a968543210),(1154,0x7a968543201),(1156,0x7a968543021),(1160,0x7a968210543),(1168,0x7a968201543),(1184,0x7a968021543),(1281,0x7a698543210),(1282,0x7a698543201),(1284,0x7a698543021),(1288,0x7a698210543),(1296,0x7a698201543),(1312,0x7a698021543),(1537,0x76a98543210),(1538,0x76a98543201),(1540,0x76a98543021),(1544,0x76a98210543),(1552,0x76a98201543),(1568,0x76a98021543)]
(.split 73 [(74,0xa9876543201),(76,0xa9876543021),(81,0xa9876534210),(82,0xa9876534201),(84,0xa9876534021),(97,0xa9876354210),(98,0xa9876354201),(100,0xa9876354021),(137,0xa9867543210),(138,0xa9867543201),(140,0xa9867543021),(145,0xa9867534210),(146,0xa9867534201),(148,0xa9867534021),(161,0xa9867354210),(162,0xa9867354201),(164,0xa9867354021),(265,0xa9687543210),(266,0xa9687543201),(268,0xa9687543021),(273,0xa9687534210),(274,0xa9687534201),(276,0xa9687534021),(289,0xa9687354210),(290,0xa9687354201),(292,0xa9687354021),(521,0xa6987543210),(522,0xa6987543201),(524,0xa6987543021),(529,0xa6987534210),(530,0xa6987534201),(532,0xa6987534021),(545,0xa6987354210),(546,0xa6987354201),(548,0xa6987354021),(1033,0x6a987543210),(1034,0x6a987543201),(1036,0x6a987543021),(1041,0x6a987534210),(1042,0x6a987534201),(1044,0x6a987534021),(1057,0x6a987354210),(1058,0x6a987354201),(1060,0x6a987354021)]
(.split 448 [(704,0xa8976543210),(832,0xa8796543210),(896,0xa8769543210),(1216,0x8a976543210),(1344,0x8a796543210),(1408,0x8a769543210),(1600,0x87a96543210),(1664,0x87a69543210),(1792,0x876a9543210)]
(.leaf 0x72045896319851a24065a408173967a2140613273892945760a)
(.leaf 0x3733194506a280a6985214875294a240536a9705134606a21897))
(.split 146 [(148,0xa9876543120),(162,0xa9876453210),(164,0xa9876453120),(274,0xa9786543210),(276,0xa9786543120),(290,0xa9786453210),(292,0xa9786453120),(530,0xa7986543210),(532,0xa7986543120),(546,0xa7986453210),(548,0xa7986453120),(1042,0x7a986543210),(1044,0x7a986543120),(1058,0x7a986453210),(1060,0x7a986453120)]
(.split 138 [(140,0xa9876543120),(145,0xa9876210543),(161,0xa9876120543),(266,0xa9786543210),(268,0xa9786543120),(273,0xa9786210543),(289,0xa9786120543),(522,0xa7986543210),(524,0xa7986543120),(529,0xa7986210543),(545,0xa7986120543),(1034,0x7a986543210),(1036,0x7a986543120),(1041,0x7a986210543),(1057,0x7a986120543)]
(.split 448 [(704,0xa8976543210),(832,0xa8796543210),(1216,0x8a976543210),(1344,0x8a796543210),(1600,0x87a96543210)]
(.leaf 0x44149a20873654a90725683135682078632570444a5a67198a2051139)
(.leaf 0x64440735819a2681230759a915283329605066597852a874490341))
(.split 273 [(289,0xa9876453210),(529,0xa8976543210),(545,0xa8976453210),(1041,0x8a976543210),(1057,0x8a976453210)]
(.split 448 [(704,0xa8976543210),(1216,0x8a976543210)]
(.leaf 0x3a31221a86779450007492686519367545a85aa442861771889163402a9003)
(.leaf 0x4484378615a209130a7969255068289a8922106142aa9714375848053))
(.split 1664 [(1792,0xa9786210543)]
(.leaf 0x472807066a53519166515332779a844205a9a3322986a89a87718941570624)
(.leaf 0xa0102268387983615927401248a795962668150799a534150748a223))))
(.split 268 [(276,0xa9867534201),(289,0xa9876210543),(290,0xa9867201534),(524,0xa8976543210),(532,0xa8967534201),(545,0xa8976210543),(546,0xa8967201534),(1036,0x8a976543210),(1044,0x8a967534201),(1057,0x8a976210543),(1058,0x8a967201534)]
(.split 832 [(896,0xa9867534201),(1344,0x9a876543210),(1408,0x9a867534201),(1600,0x98a76543210),(1664,0x98a67534201)]
(.leaf 0x9571a82266a3429695477a15a8aa81153776455300824217274634093260a859)
(.leaf 0x6531664997a8208791a34477a28380556486aa7220554975528023174663391))
(.split 545 [(548,0xa9678543012),(1057,0x9a876543210),(1060,0x9a678543012)]
(.split 704 [(896,0xa9678543012),(1216,0x9a876543210),(1408,0x9a678543012)]
(.leaf 0x750733a081694826896456928889a391898aaa5102574660312555aa49174302367)
(.leaf 0x2902204aa535168138130a4a55674a566619347455274873976a7881320109))
(.split 1344 [(1600,0xa8976210543)]
(.leaf 0x2969299473355510a18777818403a50a053816a486022463a65a112659708779)
(.leaf 0x3476122888995a025306a791871203114098175a94145aa2046182336))))))
(.split 266 [(268,0xa9876543120),(274,0xa9876534210),(276,0xa9876534120),(290,0xa9876354210),(292,0xa9876354120),(328,0xa9821543760),(336,0xa9821534760),(352,0xa9821354760),(392,0xa9812543760),(400,0xa9812534760),(416,0xa9812354760),(522,0xa8976543210),(524,0xa8976543120),(530,0xa8976534210),(532,0xa8976534120),(546,0xa8976354210),(548,0xa8976354120),(584,0xa8921543760),(592,0xa8921534760),(608,0xa8921354760),(648,0xa8912543760),(656,0xa8912534760),(672,0xa8912354760),(1034,0x8a976543210),(1036,0x8a976543120),(1042,0x8a976534210),(1044,0x8a976534120),(1058,0x8a976354210),(1060,0x8a976354120),(1096,0x8a921543760),(1104,0x8a921534760),(1120,0x8a921354760),(1160,0x8a912543760),(1168,0x8a912534760),(1184,0x8a912354760)]
(.split 770 [(772,0xa9876543120),(832,0xa9821543760),(896,0xa9812543760),(1282,0x9a876543210),(1284,0x9a876543120),(1344,0x9a821543760),(1408,0x9a812543760),(1538,0x98a76543210),(1540,0x98a76543120),(1600,0x98a21543760),(1664,0x98a12543760)]
(.split 322 [(324,0xa9876543120),(386,0xa9867543210),(388,0xa9867543120),(578,0xa8976543210),(580,0xa8976543120),(642,0xa8967543210),(644,0xa8967543120),(1090,0x8a976543210),(1092,0x8a976543120),(1154,0x8a967543210),(1156,0x8a967543120)]
(.split 776 [(784,0xa9876534210),(800,0xa9876354210),(1288,0x9a876543210),(1296,0x9a876534210),(1312,0x9a876354210),(1544,0x98a76543210),(1552,0x98a76534210),(1568,0x98a76354210)]
(.split 265 [(273,0xa9876534210),(289,0xa9876354210),(521,0xa8976543210),(529,0xa8976534210),(545,0xa8976354210),(1033,0x8a976543210),(1041,0x8a976534210),(1057,0x8a976354210)]
(.leaf 0x990957a3648219486271a3523a8610709564139aa9574159258859074841a3726)
(.leaf 0x222109a4887536874a511036965094a73191444852896876a06a16a328a725950))
(.split 82 [(84,0xa9876543120),(98,0xa9876453210),(100,0xa9876453120),(146,0xa9867543210),(148,0xa9867543120),(162,0xa9867453210),(164,0xa9867453120)]
(.leaf 0x8581339372809596a4902387aa9648511264a76a0151399178a7846258722530)
(.leaf 0x3333a4961055449827904726a859a317a72857800095aaa624963231482907461)))
(.split 776 [(784,0xa9876534210),(800,0xa9876354210),(1288,0x9a876543210),(1296,0x9a876534210),(1312,0x9a876354210)]
(.split 521 [(529,0xa9876534210),(545,0xa9876354210),(1033,0x9a876543210),(1041,0x9a876534210),(1057,0x9a876354210)]
(.split 76 [(84,0xa9876534210),(100,0xa9876354210),(138,0xa9821543760),(146,0xa9821534760),(162,0xa9821354760)]
(.leaf 0x99095977888263412a5aa4774180246332510864431066a9a5a1a38775421280369)
(.leaf 0x86666699a004237a1588999740532a5160a742350377728284685a09831157a24))
(.leaf 0x94119975572448067a32666537a0584806a77345a0902332912981968485326948a71))
(.split 84 [(100,0xa9876453210),(146,0xa9821543760),(162,0xa9821453760)]
(.split 1092 [(1154,0xa9821543760)]
(.split 1552 [(1568,0xa9876453210)]
(.leaf 0x706a88551664a79237311162a499685709154271392868448a87a54097a354a620)
(.leaf 0xa616927004398181614253495aa09974573740805506156a827a83166742))
(.leaf 0x53337687aa144828908499985510a7652390165a0887736134295a6194510672))
(.leaf 0x999958a0666755a3a421a2aaa8034675443967881618227590940a061840725873))))
(.split 1288 [(1296,0xa9876534210),(1312,0xa9876354210),(1544,0xa8976543210),(1552,0xa8976534210),(1568,0xa8976354210)]
(.split 76 [(84,0xa9876534210),(100,0xa9876354210),(140,0xa9867543210),(148,0xa9867534210),(164,0xa9867354210)]
(.split 265 [(273,0xa9876534210),(289,0xa9876354210),(521,0xa8976543210),(529,0xa8976534210),(545,0xa8976354210)]
(.split 1284 [(1540,0xa8976543210)]
(.split 1090 [(1154,0xa9867543210)]
(.leaf 0x83338696887192aa940591967450a92a455320a7071757327aa98227964083411856)
(.leaf 0x555a6672809440310288a3417097a4430598166939470562a82a757261a3))
(.leaf 0x27009656744183a63422a153986731605933aa1108080452a076925214587))
(.split 82 [(98,0xa9876453210),(146,0xa9867543210),(162,0xa9867453210)]
(.leaf 0x33833168a99986622470854760225911a455104329574a2862a91501610838073a)
(.leaf 0xa4755a6337aa7622180791286849300189110947853009452415a06a874a976)))
(.split 273 [(289,0xa9876453210),(529,0xa8976543210),(545,0xa8976453210)]
(.leaf 0x9354422282999778a1180568188362770a7309456a567017a5a47a5589143402680293)
(.leaf 0x4048057a95556781283a681425779aa36883046296aa6317067248a18592373420)))
(.split 84 [(100,0xa9876453210),(148,0xa9867543210),(164,0xa9867453210)]
(.split 82 [(98,0xa9876453210),(146,0xa9867543210),(162,0xa9867453210)]
(.split 580 [(644,0xa9867543210)]
(.leaf 0x6a467461755333409978203a495188259968a57243018a42a47459962386a0a75761)
(.leaf 0x551a5604798a2a103a783662400222a903514139aaa647694584197035278))
(.leaf 0x7888788a73029415523667150332924a24451927389a556988927456506a4173710))
(.leaf 0x97aaaaa562218440361009978214663147a8196425030881aa136924047568598937))))
(.split 532 [(548,0xa9876453210),(832,0xa9254760813),(896,0xa9245760813),(1044,0x9a876543210),(1060,0x9a876453210),(1344,0x9a254760813),(1408,0x9a245760813)]
(.split 580 [(644,0xa9867543210),(784,0xa9254760813),(800,0xa9254670813),(1092,0x9a876543210),(1156,0x9a867543210),(1296,0x9a254760813),(1312,0x9a254670813)]
(.split 592 [(608,0xa9876453210),(656,0xa9867543210),(672,0xa9867453210),(1104,0x9a876543210),(1120,0x9a876453210),(1168,0x9a867543210),(1184,0x9a867453210)]
(.split 529 [(545,0xa9876453210),(584,0xa9254760813),(648,0xa9245760813),(1041,0x9a876543210),(1057,0x9a876453210),(1096,0x9a254760813),(1160,0x9a245760813)]
(.split 530 [(546,0xa9876453210),(578,0xa9254760813),(642,0xa9245760813),(1042,0x9a876543210),(1058,0x9a876453210),(1090,0x9a254760813),(1154,0x9a245760813)]
(.split 84 [(100,0xa9876453210),(148,0xa9867543210),(164,0xa9867453210),(336,0xa9254760813),(352,0xa9254670813),(400,0xa9245760813),(416,0xa9245670813)]
(.split 524 [(769,0xa9254760813),(1036,0x9a876543210),(1281,0x9a254760813)]
(.split 1600 [(1552,0xa9254760813),(1568,0xa9254670813),(1664,0xa9867543210)]
(.leaf 0x63433376a285007910089a2514753155942388a34750496264136684a1795610a892)
(.leaf 0x845a97162796732884a18a917278305834961130298566a2a3418257a390))
(.leaf 0x788588487772051a936a4a39162046163688999562599770a4a7a214a402353061))
(.split 772 [(1284,0x9a876543210)]
(.split 1664 []
(.split 769 [(1281,0x9a876543210)]
(.leaf 0x4444774446320a7815983961875a205858071877952a9a8667244175509839a216603)
(.leaf 0x669866630a29515741a21453807564698190247a5513a981002437183a8369))
(.leaf 0x771a9854836aa647222583556598319120414328aa7761770a5632048159))
(.leaf 0x39333333a219704a546a146a807525770355468982929a660900521184624907)))
(.split 1600 [(1664,0xa9867543210)]
(.split 100 [(164,0xa9867543210)]
(.split 772 []
(.split 324 [(388,0xa9867543210)]
(.split 352 [(416,0xa9867543210)]
(.split 1537 []
(.leaf 0x699090667733aa50840125582347aa71919a474839283450a236a588675510126760389)
(.leaf 0x985aa363074182a3840656994012234471676625402835aa9291879a31435))
(.leaf 0x997629833a4115508278a2003418aaa6555a412647822761910795023304671549))
(.leaf 0xa29aaa3360556789991640456213783799971865202334a4147443a905a126658))
(.leaf 0x43398a61604427775680852136a9993415764252aa30454733a7a9a8860136109))
(.leaf 0xaaa7aa111885533679970203049628518355558672978497099a13627432a018a4356))
(.leaf 0x2853aa9467507158a4570966316161098760089928a3688229407a55a4a1a6319257984)))
(.split 100 [(164,0xa9867543210)]
(.split 1600 [(1664,0xa9867543210)]
(.split 1090 [(1154,0xa9867543210)]
(.split 1096 [(1160,0xa9867543210)]
(.split 352 [(416,0xa9867543210)]
(.split 578 [(642,0xa9867543210)]
(.split 584 [(648,0xa9867543210)]
(.split 76 [(140,0xa9867543210)]
(.split 84 [(148,0xa9867543210)]
(.split 324 [(388,0xa9867543210)]
(.leaf 0x753333911245550096698a8762a09418a55a0644aa26389743a019361756819224407)
(.leaf 0x66a0661257314980aa091394225181740899a576381427135029a7a3030634))
(.leaf 0xa98888aaa1359970462476617244500633537288492046028a526a9501763a371))
(.leaf 0x677777a6621555008439891458a209355837444532a0a6956730680496412838a91))
(.leaf 0x1611188802666754aa4397958a2304272673700a6574184a89636899a045013a5a7972))
(.leaf 0x45774800915552273386a692231870a36356562261a6748a077515870a982430909961))
(.split 1792 []
(.split 1538 []
(.leaf 0x896830025aaa1734931462700141453a764a1179489596386a5546822a603029185a27)
(.leaf 0x5666741a0822813068a19476324a85714930512299105960a0732475875a))
(.leaf 0x92a18156333470141038257606235a70185264084379842592413a9680575a)))
(.split 388 []
(.split 416 []
(.split 292 []
(.split 772 []
(.leaf 0x42a927776588833190481813056a7a153a889aa802612479a59094668740713092a435)
(.leaf 0x988a6109993453703a34167254875893482a6a2905449a55a7a37186360781))
(.leaf 0x1a0a15387a5466295744426a93550299486a02a721503617304549183175398))
(.leaf 0x983882997a65614305016265527a44024767553280913959a93612640a9181127))
(.leaf 0x7404099254336186a76563142899a53028502a178a09489943a43761550102)))
(.split 1792 []
(.split 772 []
(.split 1540 []
(.split 388 []
(.leaf 0x4003a589244677731786615992a1a320288981669049a3aa477585174a660310545298)
(.leaf 0x76088994223616a553113877a23294912990a76858278a71550416075813))
(.leaf 0x71058433266aa511886492324462595812437910974aa5539a67131086568a42))
(.leaf 0x14077856aa2844395976281132a2aa49382601033471894749917a579808162))
(.leaf 0x8007993654a1349aa5706124a57531060aa11904281766737839488524569a653)))
(.split 416 []
(.split 400 []
(.leaf 0x90881a155574033062735a488026217915527115647a6a03a2853a33578aa40962417879)
(.leaf 0x137680459a22888357087993254a46a405044102631572088973929767391453a))
(.leaf 0x40882697773301105a2a76710988315721269230188a2a6a85a7635a492610654)))
(.split 1664 []
(.split 1792 []
(.split 1154 []
(.split 1160 []
(.split 1538 []
(.split 1042 []
(.split 524 []
(.leaf 0x484941667022888a000135332026a1057690448459228078a39a69651597558a36121a94)
(.leaf 0x86899953030a67142015927a4130771184427aa632633190a495229184a6578))
(.leaf 0x86808022a41553099073714129966a22359999558146a48643825574a0477208631))
(.leaf 0x76660453319449a44321150a6aa87a32107957194654833148a3762975a082))
(.leaf 0x404446721585995a3571135999806a7a3a99433aa98065062977867126a48101532))
(.leaf 0x1aa9a977384005888269347501882656058a26645a01a496180403772a92114735))
(.leaf 0x613a9775005482985212752849a30328959308822a714660001153a135174368469))
(.leaf 0x93337872228a16048666aaa445138784a82977025a101673422715614690a03189))))
(.split 1540 [(1792,0xa9254760813)]
(.split 1568 [(1664,0xa9254760813)]
(.split 164 [(416,0xa9254760813)]
(.split 1036 [(1281,0xa9254760813)]
(.split 1057 [(1160,0xa9254760813)]
(.split 140 [(289,0xa9254760813)]
(.split 545 [(648,0xa9254760813)]
(.split 1120 [(1168,0xa9254760813)]
(.split 148 [(352,0xa9254760813)]
(.split 524 [(769,0xa9254760813)]
(.split 1042 [(1090,0xa9254760813)]
(.leaf 0xaaaa44550885693927193316679255048a9a528756605145182397a9061a34893180672)
(.leaf 0x77400129938756a19a603aa28152575768274a3748119436444a052687520a19))
(.leaf 0x64622a015959a9884379439255081a8744481005aa7636223789034728a634553291))
(.leaf 0x3733102a985522a64881a65556801962a427a4aa2a398679711358a940063789002914))
(.leaf 0x9999664a23077851083331a1588407260490989792a1926a584437a42a760248314a5))
(.split 1284 []
(.split 1184 []
(.split 1538 []
(.leaf 0x110777696462aaa9983595a830476722668a813922497190484a58a6723a5519316280)
(.leaf 0x74139206a1225aa399684108a81a1a29556707542220653998584730934431))
(.leaf 0x9a635888a70112a441777503942200a769a92259891384a371432706811473a6))
(.leaf 0x432177a799a9a056844a67691085a53384652a095224936093448721136452837)))
(.split 1058 []
(.split 1184 []
(.split 1284 []
(.split 672 []
(.leaf 0x99990aa156553a82864787516308224a76494a88aaa656325780a952914231798614310)
(.leaf 0x88a8956547774033a210a7423900751a1666055a8a304267468aa531182724869))
(.leaf 0x23227531aa3a05459638547aa197758695998261aa030228648848796354627491))
(.leaf 0xaa4a9213336664708481890752216391564a493753509384a246509a1865a12957))
(.leaf 0x44433086725911a55783112030a5604210a1716749079a0075456438966a328)))
(.split 672 []
(.split 1284 []
(.split 1042 []
(.split 140 []
(.leaf 0xa339444418056a27744555218600719880a353a81123676289a319964919870650368a)
(.leaf 0x7576050141392a512266a88439044a03700184935917328122265454a63807))
(.leaf 0x81699075402344777609a883022821191a87758036605414a184a25837201a69))
(.leaf 0x1aa622225859074877198463101295502921138374a55a6a701a7701856306904))
(.leaf 0x866225855890a1183449a17500529646545478883412903979a6931a69208a04167)))
(.split 672 []
(.split 1184 []
(.split 1281 []
(.split 545 []
(.split 546 []
(.split 162 []
(.leaf 0x77622a11418923350835a6668412391117299222154805051294836137a5067a7a694)
(.leaf 0x88814a025673639264aa267532410537039328555632198408008a4a1420937))
(.leaf 0x367aaa191445552085a1084239736563883a390245a29111043057a980797016))
(.leaf 0x58a479133110446524037396a426267887711195358827a12704a2065943087a))
(.leaf 0x603aa588781a9247599912aa843684846aa9082172736a6017986340592403765))
(.leaf 0x5a3620547891584446660177a298a157aaa86956135692aa834813762481227350))
(.leaf 0xa99734a4880861a552a66740218351819a65a2a88806731667127849713592970a4)))
(.split 1284 []
(.split 1281 []
(.split 1537 []
(.split 1160 []
(.split 545 []
(.leaf 0x225a617364777aaa333869464737935a80a3188a00617639262905408a1518240714685)
(.leaf 0x2227665993930688a11a34698014a735033888120a46524678a76001557210769))
(.leaf 0x4a513223836069477270810956936093964081323a42a2575768859478a80051))
(.leaf 0x56aa2a9188004371728a9147132601075552411138936509599204687294624a))
(.leaf 0x777014935a9598916269184603aaa555129a564274a3472684616a801043752918))
(.leaf 0x111389895a5a5448727067a2574976355587a61870905402a86305866131264a3289)))
(.split 1284 []
(.split 388 []
(.split 148 []
(.split 164 []
(.split 140 []
(.leaf 0x435901086617728821a866a55039317272799a91083248348399a6892571736a214a5590)
(.leaf 0x724551080529a6382503296481a46aa1575118889503065472a4a2943209017a6))
(.leaf 0x2809a9966671153a47319678735401a94457755aaa2382650181a9981837256540))
(.leaf 0x7a28884443560591356a63552033891145595880073a70192a56301a6a40914062))
(.leaf 0x7a418915003a62a523a558a391116a2037918269625478982344810a24548937))
(.leaf 0xa3895871760422104495028618367776611590832521aa994508854a930491655a7)))
(.split 416 []
(.split 1184 []
(.split 164 []
(.split 672 []
(.split 162 []
(.split 1281 []
(.split 1057 []
(.split 1160 []
(.split 1168 []
(.leaf 0x32447858a7961609699a66288847057550606338a416a19837aa024a4939551a2830247)
(.leaf 0x208949691775a56aaa3487091094277a33951895105352a9544806a48074126))
(.leaf 0x837a21094645622345017aa69a96497454000195821aa1360a63628301293547))
(.leaf 0x624484a93075a7975aa8413302036544380a013917922959829520796a413a875))
(.leaf 0x768685253aa6149197982665a4355504498aa32a4362101795062717921309658))
(.leaf 0x411858279266a3a770398331a7065276a065090797269412095938aa3945a265108))
(.leaf 0x9aa63531282811666478058a3460224066965375714571228915644550a0279a98843))
(.leaf 0x48037a759a2a8568399a8796880333a51a5543366a7a217124460748867190962045))
(.leaf 0x742955584630a155444160a392808a38987704018623756617463a740256038aa39))
(.leaf 0x4712aaa858890027255673a871092688525298360836949330773724231a9454a691))))
(.split 1168 [(1184,0xa9876453210)]
(.split 1296 [(1312,0xa9876453210)]
(.split 1552 [(1568,0xa9876453210)]
(.split 1041 [(1057,0xa9876453210)]
(.split 1042 [(1058,0xa9876453210)]
(.split 1104 [(1120,0xa9876453210)]
(.split 400 [(416,0xa9876453210)]
(.split 656 [(672,0xa9876453210)]
(.split 784 [(800,0xa9876453210)]
(.split 530 [(546,0xa9876453210)]
(.split 146 [(162,0xa9876453210)]
(.split 529 [(545,0xa9876453210)]
(.split 148 [(164,0xa9876453210)]
(.split 336 [(352,0xa9876453210)]
(.split 273 [(289,0xa9876453210)]
(.leaf 0x999999777aaaa6581046635231766205874a584626a06304152537a79173985824481)
(.leaf 0x8883882511119aa06999237147709a2652a96a740a36044524281785841793a6))
(.leaf 0x8868680442022a1397a6a0157735540961a26625a395191a73747650427a168803))
(.leaf 0x7595753739a19a0289496a47488820a613621685aa9605936074717457349825a21))
(.leaf 0x9457122244445aa6035537892226a38083044000a5671789a610853182987534a11a9))
(.split 1792 []
(.leaf 0xaaaaa66688579143877290524138690947993a4408a7571052976809558602138a1534)
(.leaf 0xa9874443652580194255076816610956774823483625090809a619843072a)))
(.split 1284 []
(.split 1156 []
(.leaf 0x65484337557002a77719816aa390722902a9a45701980146668891931856234152650a)
(.leaf 0x1005118372a403794a7392260749055636732873615a240014a9417081a5))
(.leaf 0x55826634719334a9108243a6697a6a42035019995542a385698760412487)))
(.split 1160 []
(.leaf 0x539998a0565177243a386a14446a807728223973354609a19379893a5821867a4a05021)
(.leaf 0x97955501623a17844251066a31299744360a76816536537480a751029928)))
(.split 1792 []
(.split 1096 []
(.leaf 0x81889227977440695a91376032a9954a651788747a4a354a88860426590192361157650)
(.leaf 0x13aaa949568701899267484a5456204533070157817a303472a1991704a5862))
(.leaf 0x906225a54700068117026340aa31008772526454a55a8a731a62a9832348139)))
(.split 1792 []
(.split 545 []
(.split 1664 []
(.split 1538 []
(.split 1154 []
(.leaf 0x2285544407a190006737a789635886a4a96a0932691841aaa72754428625206137389)
(.leaf 0x813740566a288879616727a449551091895222a34311920897140358047a976))
(.leaf 0x4888006125701139035299703836316a97629452a2074833008941a7a525a6))
(.leaf 0x1676900823794a73442668a0558a93a5321086a7a30827155844570731329))
(.leaf 0x786633387978554288810a124205439402698a54163a6569727937193a86472))
(.leaf 0x150997274366a02864739806a5244a0854a23079a17125278560319a82465813)))
(.split 1792 []
(.split 416 [(800,0xa7896543012)]
(.split 400 [(784,0xa7896543012)]
(.split 1154 [(1538,0xa7896543012)]
(.split 164 [(545,0xa7896543012)]
(.split 648 []
(.split 388 [(769,0xa7896543012)]
(.leaf 0x188847499130966a57536330729494a740616968aa283248766957a4a781549205301)
(.leaf 0x1431564a072942857792225996380a6082922a4316037750a48116a895a794))
(.leaf 0x994a500213a637a22860a011577780468939143495a6612339a7296a45508))
(.leaf 0x66452826910aaa3787136a38949a7042a44aa559790630755186634832426591))
(.leaf 0x56100029a48378447000233386895a69853915a7a692a673541304712801147495))
(.leaf 0x993798660444a18208324421220855876a187531a037298666337a97654a909035a1))
(.leaf 0xaaa9a494671238590719677444425105668351381aa2105000669869177a64892583))
(.leaf 0x2396581a74a074a3a40757a6689188770a46aa79156318887a2339693620295539124)))
(.split 1792 []
(.split 416 [(800,0xa7896543012)]
(.split 1281 [(1284,0xa7896543012)]
(.split 289 [(292,0xa7896543012)]
(.split 164 [(545,0xa7896543012)]
(.leaf 0x75552aa413810a3369aa079177433a2816833365768a198428899a605a950a452076271)
(.leaf 0x6083354a2944476557aaaa14385299434460963532a1296515507317a87680))
(.leaf 0x4a9964842352013387185556573021aa32aa7904a9231999a30026aa68476848165))
(.leaf 0x891683825a2075474672220333a7995a5308881199a24a66553139793614a7562708))
(.leaf 0x1aa1999884276208a7536763333087822a9570a1484238579862a93a495a1471106))
(.leaf 0x67729490a18415405552777118a393888171a33547952a444907691853062a8664380)))
(.split 1792 []
(.split 1664 []
(.split 672 []
(.split 416 []
(.split 162 []
(.split 164 []
(.split 1284 []
(.split 642 []
(.split 648 []
(.split 656 []
(.leaf 0x494327776565618a0a9a2aa38555106617666497444528010854a921462391a730953932)
(.leaf 0x833487210aaa55688791aa49677220566155281297303950526087483a6801194))
(.leaf 0x442a631818570a9a663637056a21898819759698704a405952912aa63435862157))
(.leaf 0xa269094343458aa177999683341501327a077755834580147041aa69290a63412))
(.leaf 0x8540aaa726217936a7aa663692220788512855566193492021753138a08481030157))
(.leaf 0x2099a5a78886743316a8887427523a119426631221166745089915493a645030329a))
(.leaf 0xaaa5345088886127594484999022336675a669a29997a0187188243366155a072234))
(.leaf 0x4849a332307772051192033a9aa657100228742522681871659013934a38a5679504))
(.leaf 0x7aa1175352796908474929913625584484a558aa770860a69a2a3421184365706912))
(.leaf 0x85142643397a70a02937771166546366a78aaa5045202924a3151a956726809142938))
(.split 164 []
(.leaf 0x61121a7a7a45983087095211194aa938aa3911799a2450428a776062a06853375606928)
(.leaf 0x8609211142566a7250274396135a3430407644921a10870556983a4736048))))
(.split 416 []
(.split 164 []
(.split 292 []
(.split 1284 []
(.split 672 []
(.split 1281 []
(.split 162 []
(.leaf 0xa5911848483352567247462615a589378836956689902107824aa9282a37a109a765384)
(.leaf 0x30666152277555a9466679480a15a1889a9257213723a0527216a87438069901))
(.leaf 0x63220289414a7954978043555a12a5158209446a6071a9881088725736120a8749))
(.leaf 0x211a79963636554847086a8107595337547796528620406a64608a98123497350a))
(.leaf 0x50682aa9a444718388214a4768193099934483675a0773a3665a6521890962826271))
(.leaf 0x3aa7717845562804491296aa4a20778501537149029099545668463779a165a86083))
(.leaf 0x5356669444299a77823aa499938a1257672666a098719814a58387a2053851a4a20))
(.leaf 0x87a7555526431a20a609a00467a635226181564239493aa14320701809413675178)))
(.split 672 []
(.split 1568 [(1664,0x9a254760813)]
(.split 648 [(1057,0x9a254760813)]
(.split 164 [(416,0x9a254760813),(545,0xa7896543012),(800,0x952a4760318),(1156,0x59376a48210),(1160,0x7a054962813),(1537,0x57396a48012),(1544,0x750a4962318)]
(.leaf 0x923114868a457759055a7318874046748670797241200a5a9984a5693616a92580a3)
(.leaf 0x500869a24442277719364627391a15428854177a532954706783a61098a3a1a26))
(.leaf 0x112a667303977a85a08a9326aaa8574585511868749433391071528a954096983102))
(.leaf 0x72888853069564a88049215663a933a1469047507363a5044a6a8392319a5754092))
(.leaf 0x7777a8890449462285539109128643a505433787268a53286536587100a69186934)))
(.split 1792 []
(.split 800 []
(.split 1568 []
(.split 1312 []
(.split 1057 []
(.split 545 []
(.split 1284 []
(.split 672 []
(.split 292 []
(.split 1281 []
(.leaf 0x91993a787472858605777285a40666321390062286485a1819497638739905154a430742)
(.leaf 0x5553a426210878947933a828446081620955911a2861649574460163715927460))
(.leaf 0x800095a3473726186717672425491613346321840a9861997560924956a384072))
(.leaf 0xa373406155581aaa29487256071740731aaa3998886352987a8049372486543901))
(.leaf 0x982361a545aa7047a2764641658aa9982859998843103767aa290076822431074365))
(.leaf 0xa0a2227581155999364995826143706017a7060883053a9a454894aa82289546107))
(.leaf 0x646107933a89158889a4109945257453337a5476662492586aa5081aa46028913817))
(.leaf 0x414802a9a743765777601621a5333491a3456a9a2198979503a7355198472641560))
(.leaf 0x281904337447a6a165780433954944455530087a281299963a78769a1138a267685))
(.leaf 0x5300a4a728393621551341aaa488897299257535693185503640a0680489621a027))
(.leaf 0x87a4a4a65011039456a144490933271913503634a472a28089596a985682706610a85))))
(.split 1344 [(1408,0xa9867543210),(1600,0xa8976534120),(1664,0xa8967534120)]
(.split 1090 [(1092,0xa8976534120),(1154,0xa9867543210),(1156,0xa8967534120)]
(.split 1096 [(1104,0xa8976534120),(1160,0xa9867543210),(1168,0xa8967534120)]
(.split 352 [(416,0xa9867543210),(608,0xa8976534120),(672,0xa8967534120)]
(.split 98 [(100,0xa8976534120),(162,0xa9867543210),(164,0xa8967534120)]
(.split 324 [(388,0xa9867543210),(578,0xa8976534120),(642,0xa8967534120)]
(.split 336 [(400,0xa9867543210),(584,0xa8976534120),(648,0xa8967534120)]
(.split 1312 [(1568,0xa8976534120)]
(.split 1057 []
(.split 76 [(82,0xa8976534120),(140,0xa9867543210),(146,0xa8967534120)]
(.leaf 0x699390aaa81828884307557436677625a70184a8413739825905a39797a43621452016)
(.leaf 0x409999525855574146a3412711826a93a56a3a7775684564aa7093701428107832))
(.leaf 0x1999a352780034361244178365003a02996a7869583664aa44110527187a52))
(.leaf 0x5717684202959a300aaa0849235641398415725a1447935600157809a8236))
(.split 1544 []
(.split 1568 []
(.split 1057 []
(.split 1184 []
(.leaf 0x383aaaa164666589787258697066a599914a248247513730a7925a19087348246950)
(.leaf 0x767637a108982224590870a4a29531aa95258684318369753466710a26a4930))
(.leaf 0x3226659871aa043193608511466a74a750791a8297980883632970145))
(.leaf 0x9083542760110a7687665513302a925142807238891672a3a48554796))
(.leaf 0x4271766289222a035a18388a5373206540aa609347912171a069895710a54)))
(.split 1057 []
(.split 1184 []
(.split 800 []
(.split 1792 []
(.split 1538 []
(.split 1537 []
(.leaf 0x6229853a616668887570450008793757a14a37a64a99721723568815899400524a1963)
(.leaf 0xa646351055972829189114627354747392440508aa9962a6876104932a68))
(.leaf 0x26a8546706831110874387a0915969a19224a0453908869812a4745a16237))
(.leaf 0x72aa9993145568319619832240a95a546339a18076533a657248810679274))
(.leaf 0x1141747369666522aaa854a79782805623865880105a422197a1433489a6957))
(.leaf 0x55a556441298377709878309a96a1838426a3679a2a61a052338445783057951a26))
(.leaf 0x29227746a008315866618873a3549930395033412765a10689179291a8857)))
(.split 1184 []
(.split 896 []
(.split 1792 []
(.split 1284 []
(.split 800 []
(.split 832 []
(.split 769 []
(.split 1036 []
(.leaf 0x60666a33321978575709471a77a95384a24900475aaa2486284499565306327125a0391)
(.leaf 0x53856466a79122203809992647142a4482485a9a34187133605760a3982973a5))
(.leaf 0x5555486301948881221a717468820a92529393a703a801197547544268934936))
(.leaf 0x85828979714396a2a5253021933aa604704a52923360867048a9a25083917495871))
(.leaf 0x5733444210986965550a9a4990681071136295728378775144a04a979316506a2))
(.leaf 0x77727056a48a8a19aa8443339a2156602673188932909946882a5249706347451))
(.leaf 0xa7849306026125656233008551730316769511468411aa98062590a749929a3))
(.leaf 0x6673621811a5232939034873029a45228a63395546a748972215131a07489007096))
(.leaf 0x57373a59542aaa67861066666a91a48207a98777383190924195883230719085a364912)))
(.split 1184 []
(.split 1538 []
(.split 1792 []
(.split 1544 []
(.split 388 []
(.split 1568 []
(.split 1537 []
(.leaf 0x699a98745a21a043341a5879a351449992810846044231213177aa0383595a685785706)
(.leaf 0x96a483022765517301761a4a55284537891a82499a54746019680308aa4903))
(.leaf 0x49a2180797525632666a2a19781093338954a75129207742aa3326615a14980))
(.leaf 0x843299106566522a4a7547129226a5878076a754380383a649797223919306a851))
(.leaf 0x2141785639a3104393a31079954486a959216850610144aa20aa0431765825037))
(.leaf 0x9031855827626482a344727a6a5180112643358a82971133296a9902013669a47))
(.leaf 0x6aa8a72403894554844411198053a7202267135939aa0088954509072780466a1))
(.leaf 0x33353999942888a7a1676428a69a1a57059a55718aa0740558839734657261346412)))
(.split 896 []
(.split 1792 []
(.split 416 []
(.split 800 []
(.split 1184 []
(.split 672 []
(.split 832 []
(.split 162 []
(.split 1312 []
(.split 1568 []
(.split 1058 []
(.split 769 []
(.split 1060 []
(.split 164 []
(.split 1168 []
(.leaf 0x2a28888697054315758881304119a76a077a6a6a994012325a14349a4877532346a4650)
(.leaf 0x2a3777968801545257886991a02a635252501089a01a8780577aa93426356324))
(.leaf 0x2770000854a316892a1a0a60508438908249a77996238531996766aa2875216514))
(.leaf 0x8a866673925051415257660973a42a7445200558a3981697808a4842a410990627))
(.leaf 0x61455802aaa77796327aa899403754697a7a734015612863627481603524910418))
(.leaf 0x764a4a329043181044488893572a7899227275548371a66710507416635a4990862))
(.leaf 0x19080972a99645776568834a94444a156aaa81328380a2818597470575962a6701))
(.leaf 0x2227984519a01457779969aa38810a26811403943215a2024090587a648557596))
(.leaf 0x654597878a31266a7a204a299777a01a38a6669505999734018147074322a684590523))
(.leaf 0x81568737244a88889703150777aaa29349aaa9497561415309658527329865173693420))
(.leaf 0x74486aaa6352791766079350a22186984748973858291751889250444a06a326052973))
(.leaf 0x7aa55551098632481344488852209679726474490917a2139a8580a5692a1375098176))
(.leaf 0x444888800013733959a261888597a30a494a005a62726a531979a4783645267935501))
(.leaf 0x2932aa3a7514680737463577844a95aaa068969466220810163a327378428513819945))
(.split 416 []
(.split 1060 []
(.leaf 0x24540691a857a3a8885396aa1740793357a7800661a412729966078652243386948925)
(.leaf 0xa84570331230204265551872975547880179326163689a96940a392800448a))
(.leaf 0x273a8898057461515747aa3680984919587a620a96915550314102905243)))
(.split 1184 []
(.split 1537 []
(.leaf 0x3553999976043338a721a496a61708268818782261a505a0a8319128994234540186647)
(.leaf 0x136a627038392a452a6847939487199442803106084a902a2115a51879a486))
(.leaf 0x31754220859546a69a4212815313011333907a851423789a9a26a654719240))))
(.split 896 []
(.split 1792 []
(.split 416 []
(.split 1184 []
(.split 1312 []
(.split 1568 []
(.split 388 []
(.split 672 []
(.split 800 []
(.split 1284 []
(.split 1060 []
(.split 292 []
(.split 164 []
(.split 1156 []
(.split 769 []
(.leaf 0x111a56a307828a4934809888a56aaa277347714805154235244996615993558076316a90)
(.leaf 0x674a868025241669232224a9145081167228950590aa77396678a83a1760194))
(.leaf 0x222a11459078767858371639aaa04374a27477935a0650889956264aa2154926983))
(.leaf 0x861952984a6769868367775552229994aa30338066585a4151a72063099510478732))
(.leaf 0x9a9005777723411888637275368108a84a53a883490362911aa00246511a20796345))
(.leaf 0x2a6870424135592a43177744488893503aa9855797862705531886962aa70a236194))
(.leaf 0x9998732516aa0412331a4888070651a555a007a49646999773308443771253718a02))
(.leaf 0x1986373aaaa24906659149566674033a24419a810970731958829683576273a78541))
(.leaf 0x222686693817854993038a17568840a93aa9301079734074007572aa2665123558901))
(.leaf 0x557420493816144959a63a23a111a66a0a85490659188297272255805502243749610a3))
(.leaf 0x353389941769aa5229963377a8154077a28286a10481512288961a394306547697280))
(.leaf 0x4661050087a322970507777aaa3921443828a47436975166622358455936284095330a))
(.leaf 0x24230901583a86781aaa99963874753304687211125296489022a543964a790385a7a16))
(.leaf 0xa8986666725405319729259503666a72aaa1774085954a172133aa09968349047324358))
(.split 416 []
(.leaf 0x1780a8596264a63a67969380aaa288453554a6490073287277711004693a176598109143)
(.leaf 0x17777540a9983620a258a087763a9494378a035623810211492954321883a)))
(.split 1184 []
(.split 1060 []
(.leaf 0x5052a4444688815a967903938448581a6976000917885212944aa715096573a2930737a6)
(.leaf 0x87752539416a380aa562055486033833216940208821595798aa77a426219))
(.leaf 0x1208733542a9297249579896a138281a1009861960087a222305043a7718a5))))
(.split 672 [(1184,0x9a254760813),(1568,0x750a6942318),(1664,0x57394a68012)]
(.split 648 [(896,0x57394a68012),(1057,0x9a254760813),(1060,0x750a6942318)]
(.split 164 [(416,0x9a254760813),(1537,0x57394a68012),(1544,0x750a6942318)]
(.split 100 [(400,0x9a254760813),(584,0x750a6942318),(1041,0x57394a68012)]
(.leaf 0x9a06569648927337916447033366682172229a971835811a3454a2754a612054a57a90)
(.leaf 0xa0328777462521519a58721941517367417a4a0811659655038840a8729942840a3))
(.leaf 0x26664901013199858a177883451515a90a23a5a073692126857858aa369042073354))
(.split 1060 []
(.leaf 0xaaa671938009472521952110345892647aaaa5954370824665845783009a91178924863)
(.leaf 0x434a65195667752192a670751873433358006798049720361155422359401a)))
(.leaf 0x9191326a72a888700a96a757402a8395a6599672a8017155884359594720916436a742)))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem tripleWin : Win 11 (unpack 0x7006806406206106086046026016005805405205105085045025015004c04a049048848448248148046045044844444244144043042842442242142041841441241141040c40a4094084044024013803403203103083043023013002c02a029028828428228128026025024824424224124023022822422222122021821421221121020c20a2092082042022011c01a019018818418218118016015014814414214114013012812412212112011811411211111010c10a1091081041021010e00d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808408208107006806406206106005805405205105004c04a04904804404204103803403203103002c02a02902802402202101c01a01901801401201100c00a009007) :=
  tree_sound 11 tripleTree _ (by decide +kernel)

end OrbitColor

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro L lo lin cov core size large hi
  have hnon : (L.filter fun b => 3 ≤ b.card).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨b, hb⟩ := hnon
  have hbL : b ∈ L := (Finset.mem_filter.mp hb).1
  have hb3le : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
  have hbCard : b.card = 3 := le_antisymm (hi b hbL) hb3le
  apply OrbitColor.from_root (n := 11) (k := 3) (mask := 7) (by decide) (by decide) _ L lin lo hi b hbL hbCard
  have same : OrbitColor.rootList 11 3 7 = OrbitColor.unpack 0x7006806406206106086046026016005805405205105085045025015004c04a049048848448248148046045044844444244144043042842442242142041841441241141040c40a4094084044024013803403203103083043023013002c02a029028828428228128026025024824424224124023022822422222122021821421221121020c20a2092082042022011c01a019018818418218118016015014814414214114013012812412212112011811411211111010c10a1091081041021010e00d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808408208107006806406206106005805405205105004c04a04904804404204103803403203103002c02a02902802402202101c01a01901801401201100c00a009007 := by decide +kernel
  rw [same]
  exact OrbitColor.tripleWin
