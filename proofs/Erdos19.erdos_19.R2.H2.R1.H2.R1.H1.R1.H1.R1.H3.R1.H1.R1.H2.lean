import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.Colex

/-!
Small-support coloring on thirteen points.
The finite certificates and their checkers are due to AlexZander-666 (PR #186195)
and the contributors to the accepted n=13 six-block certificate. The first
checker includes mask lemmas by zarnab222-dev. We adapt both support
normalizations to an upper bound, so a single pair of certificates handles
every support of at most eleven vertices for this branch.
-/
/-!
Choose a labeling of the support maximizing the colex order on its large blocks.
A branch of the certificate fixes the first few blocks in that order. A permutation
can rule out the branch, or a common coloring covers all its remaining completions.
The mask encoding and permutation lemmas are from the merged
proofs/Erdos19.erdos_19.variants.lt_ten.lean by @zarnab222-dev, Apache-2.0.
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

namespace SupportCertificate
open E19Mask

def compatible (a b : Nat) : Bool := clear (a &&& b) == 0
def conflict (a b : Nat) : Bool := (a &&& b) != 0 && compatible a b

def digit (p i : Nat) := (p >>> (4*i)) % 16
def position (w p i : Nat) := if i < w then digit p i else i
def permOK (w p q : Nat) : Bool :=
  (List.range w).all fun i => digit p i < w && digit q (digit p i) == i
def act (w p : Nat) := permuteFast 13 (position w p)

private theorem permExists {w p q : Nat} (hw : w ≤ 13) (hp : permOK w p q = true) :
    ∃ e : Equiv.Perm (Fin 13), (∀ i : Fin 13, position w p i.val = (e i).val) ∧
      ∀ i : Fin 13, i.val < w → (e i).val < w := by
  simp only [permOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at hp
  let f (i : Fin 13) : Fin 13 := ⟨position w p i.val, by
    by_cases h : i.val < w
    · simpa [position,h] using (hp _ h).1.trans_le hw
    · simp [position,h]⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : position w p i.val = position w p j.val := congrArg Fin.val h
    apply Fin.ext
    by_cases hi : i.val < w <;> by_cases hj : j.val < w <;> simp [position,hi,hj] at eq
    · simpa only [(hp _ hi).2,(hp _ hj).2] using congrArg (digit q) eq
    · have := (hp _ hi).1
      omega
    · have := (hp _ hj).1
      omega
    · exact eq
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun _ => rfl,
    fun i hi => by change position w p i.val < w; simpa [position,hi] using (hp _ hi).1⟩

def rank (m : Nat) : Nat :=
  let t := 4841987667533046032
  (digit t (m % 16) + digit t ((m >>> 4) % 16) + digit t ((m >>> 8) % 16)) * 8192 + (8191 - m)

structure Model (w : Nat) where
  big : Finset Nat
  small : Finset Nat
  bb : ∀ a ∈ big, ∀ b ∈ big, a ≠ b → compatible a b = true
  bs : ∀ a ∈ big, ∀ b ∈ small, compatible a b = true
  maximal : ∀ p q, permOK w p q = true →
    toColex ((big.image (act w p)).image rank) ≤ toColex (big.image rank)

def Colored {w : Nat} (M : Model w) : Prop :=
  ∃ c : Nat → Fin 13, ∀ a ∈ M.big ∪ M.small, ∀ b ∈ M.big ∪ M.small,
    conflict a b = true → c a ≠ c b

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, m => if m = 0 then [] else (m % 8192) :: unpack k (m >>> 13)

def bits : List Nat → Nat
  | [] => 0
  | a :: t => (1 <<< a) ||| bits t

private theorem bits_mem (l : List Nat) (a : Nat) : (bits l).testBit a = true ↔ a ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons b l ih =>
    simp only [bits,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def groups (codes : List Nat) := codes.map (unpack 96)
def groupsOK (gs : List (List Nat)) (blocks : List Nat) : Bool :=
  let covered := bits gs.flatten
  gs.length ≤ 13 && gs.all (fun g => g.all (fun a => g.all fun b => !(conflict a b))) &&
    blocks.all (fun a => covered.testBit a)

private theorem colors {w : Nat} (M : Model w) (gs : List (List Nat)) (blocks : List Nat)
    (sub : ∀ a ∈ M.big ∪ M.small, a ∈ blocks) (ok : groupsOK gs blocks = true) : Colored M := by
  classical
  simp only [groupsOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',bits_mem,List.mem_flatten] at ok
  obtain ⟨⟨hlen,hproper⟩,hcover⟩ := ok
  have hit (a) (ha : a ∈ M.big ∪ M.small) : ∃ i : Fin 13,
      ∃ hi : i.val < gs.length, a ∈ gs[i.val]'hi := by
    obtain ⟨g,hg,ha⟩ := hcover a (sub a ha)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨j,hj.trans_le hlen⟩,hj,ha⟩
  let c (a : Nat) : Fin 13 := if h : a ∈ M.big ∪ M.small then (hit a h).choose else 0
  have member (a) (ha : a ∈ M.big ∪ M.small) :
      ∃ hi : (c a).val < gs.length, a ∈ gs[(c a).val]'hi := by
    simpa only [c,dif_pos ha] using (hit a ha).choose_spec
  refine ⟨c,?_⟩
  intro a ha b hb hbad eq
  obtain ⟨ha',ha''⟩ := member a ha
  have hb' := member b hb
  rw [← eq] at hb'
  obtain ⟨_,hb''⟩ := hb'
  have := hproper _ (List.getElem_mem ha') a ha'' b hb''
  simp_all

def improve (w p q pivot lim : Nat) (fixed : List Nat) : Bool :=
  let dst := fixed.map (fun a => rank (act w p a))
  permOK w p q && lim < pivot && dst.contains pivot &&
    fixed.all (fun a => rank a != pivot && (rank a < pivot || dst.contains (rank a)))

private theorem impossible {w : Nat} (M : Model w) {fixed : List Nat} {p q pivot lim : Nat}
    (lower : ∀ a ∈ fixed, a ∈ M.big)
    (upper : ∀ a ∈ M.big, a ∈ fixed ∨ rank a ≤ lim)
    (h : improve w p q pivot lim fixed = true) : False := by
  simp only [improve,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    List.all_eq_true,Bool.or_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨hp,hlim⟩,hit⟩,above⟩ := h
  have inc (i) (hi : i ∈ fixed.map (fun a => rank (act w p a))) :
      i ∈ (M.big.image (act w p)).image rank := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact mem_image_of_mem _ (mem_image_of_mem _ (lower _ ha))
  have absent : pivot ∉ M.big.image rank := by
    rintro hpiv
    obtain ⟨a,ha,eq⟩ := mem_image.mp hpiv
    rcases upper a ha with h | h
    · exact (above _ h).1 eq
    · omega
  obtain ⟨b,hb,hb',hle⟩ :=
    Finset.Colex.toColex_le_toColex.mp (M.maximal p q hp) (inc _ hit) absent
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  rcases upper a ha with h | h
  · exact hb' (inc _ ((above a h).2.resolve_left (by omega)))
  · omega

structure State where
  fixed : List Nat
  options : List Nat
  pairs : List Nat
deriving DecidableEq

def bound : List Nat → Nat
  | [] => 1000000
  | a :: _ => rank a

def Sorted (l : List Nat) := l.Pairwise (fun a b => rank b ≤ rank a)

def Valid (w : Nat) (s : State) : Prop :=
  ∀ M : Model w, (∀ a ∈ s.fixed, a ∈ M.big) →
    (∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options) →
    (∀ a ∈ M.small, a ∈ s.pairs) → Sorted s.options →
    (∀ a ∈ s.options, rank a ≤ bound s.fixed) → Colored M

def nextState (fixed tail pairs : List Nat) (b : Nat) : State :=
  ⟨b :: fixed,tail.filter (compatible b),pairs.filter (compatible b)⟩

private theorem visitBranch {w : Nat} {fixed tail pairs : List Nat} {b : Nat}
    (yes : Valid w (nextState fixed tail pairs b))
    (no : Valid w ⟨fixed,tail,pairs⟩) : Valid w ⟨fixed,b::tail,pairs⟩ := by
  intro M hf hb hs hsort hbound
  obtain ⟨hbt,ht⟩ := List.pairwise_cons.mp hsort
  by_cases h : b ∈ M.big
  · apply yes M
    · simpa [nextState] using And.intro h hf
    · intro a ha
      rcases hb a ha with h | h'
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · by_cases eq : a = b
        · exact Or.inl (List.mem_cons.mpr (Or.inl eq))
        · exact Or.inr (List.mem_filter.mpr ⟨(List.mem_cons.mp h').resolve_left eq,
            M.bb b h a ha (Ne.symm eq)⟩)
    · intro a ha
      exact List.mem_filter.mpr ⟨hs _ ha,M.bs _ h _ ha⟩
    · exact ht.filter _
    · intro a ha
      exact hbt a (List.mem_filter.mp ha).1
  · apply no M hf _ hs ht (fun a ha => hbound a (List.mem_cons_of_mem _ ha))
    intro a ha
    rcases hb a ha with h' | h'
    · exact Or.inl h'
    · exact Or.inr ((List.mem_cons.mp h').resolve_left (fun eq => h (eq ▸ ha)))

def readVec (words : List Nat) : List Nat := words.flatMap (unpack 32)

def selectMasks : Nat → List Nat → List Nat
  | _, [] => []
  | m, a :: t => if m % 2 = 1 then a :: selectMasks (m >>> 1) t else selectMasks (m >>> 1) t

def packGroups : List Nat → Nat → Array (List Nat) → Array (List Nat)
  | [], _, acc => acc
  | a :: t, digits, acc =>
    packGroups t (digits >>> 4) (acc.modify ((digits % 16) % 13) (a :: ·))

private theorem conflict_comm (a b : Nat) : conflict a b = conflict b a := by
  simp only [conflict,compatible,Nat.and_comm a b]

def tidy : List Nat → Bool
  | [] => true
  | a :: t => !conflict a a && t.all (fun b => !conflict a b) && tidy t

private theorem tidy_sound (g : List Nat) (hg : tidy g = true) :
    ∀ a ∈ g, ∀ b ∈ g, conflict a b = false := by
  induction g with
  | nil => simp
  | cons x t ih =>
    simp only [tidy,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hg
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
    · exact hg.1.1
    · exact hg.1.2 _ hbt
    · rw [conflict_comm]; exact hg.1.2 _ hat
    · exact ih hg.2 a hat b hbt

def Located (a : Nat) (gs : Array (List Nat)) : Prop :=
  ∃ i : Nat, ∃ hi : i < gs.size, a ∈ gs[i]'hi

private theorem modified {a b j : Nat} {gs : Array (List Nat)} (hj : j < gs.size)
    (h : Located a gs ∨ a = b) : Located a (gs.modify j (b :: ·)) := by
  rcases h with ⟨i,hi,hm⟩ | rfl
  · refine ⟨i,by simpa using hi,?_⟩
    rw [Array.getElem_modify]
    split <;> simp [hm]
  · refine ⟨j,by simpa using hj,?_⟩
    simp [Array.getElem_modify]

private theorem placed (blocks : List Nat) (d : Nat) (gs : Array (List Nat)) (sz : gs.size = 13) :
    (packGroups blocks d gs).size = 13 ∧
    ∀ a, Located a gs ∨ a ∈ blocks → Located a (packGroups blocks d gs) := by
  induction blocks generalizing d gs with
  | nil => simp [packGroups,sz]
  | cons b t ih =>
    let j := (d % 16) % 13
    have hj : j < gs.size := sz ▸ Nat.mod_lt _ (by decide)
    obtain ⟨hsize,hAll⟩ := ih (d >>> 4) (gs.modify j (b :: ·)) (by simpa using sz)
    refine ⟨hsize,?_⟩
    intro a ha
    apply hAll
    rcases ha with h | h
    · exact Or.inl (modified hj (Or.inl h))
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl (modified hj (Or.inr h))
      · exact Or.inr h

def paint (digits : Nat) (blocks : List Nat) : Bool :=
  (packGroups blocks digits (Array.replicate 13 [])).toList.all tidy

private theorem paint_sound {w : Nat} (d : Nat) (s : State)
    (h : paint d (s.pairs ++ s.fixed ++ s.options) = true) : Valid w s := by
  intro M _ hb hs _ _
  let blocks := s.pairs ++ s.fixed ++ s.options
  let bins := packGroups blocks d (Array.replicate 13 [])
  have sub (a) (ha : a ∈ M.big ∪ M.small) : a ∈ blocks := by
    rcases mem_union.mp ha with h | h
    · rcases hb _ h with h | h <;> simp [blocks,h]
    · simp [blocks,hs a h]
  obtain ⟨hsz,hcov⟩ := placed blocks d (Array.replicate 13 []) (by simp)
  apply colors M bins.toList blocks sub
  simp only [groupsOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',bits_mem,List.mem_flatten]
  refine ⟨⟨by simp [bins,hsz], ?_⟩,?_⟩
  · intro g hg
    exact tidy_sound g (List.all_eq_true.mp h g hg)
  · intro a ha
    obtain ⟨i,hi,hmem⟩ := hcov a (Or.inr ha)
    exact ⟨bins[i]'hi,Array.getElem_mem_toList hi,hmem⟩

def readWord (page i : Nat) := (page >>> (88*i)) % (2^88)

def wordAt (dict : Array Nat) (code : Nat) :=
  readWord (dict[(code % 2048) / 16]?.getD 0) (code % 16)

def DictSpec (w : Nat) (dict : Array Nat) : Prop :=
  ∀ code, wordAt dict code ≠ 0 → permOK w (wordAt dict code % (2^44))
    (wordAt dict code >>> 44) = true

def tableOK (w : Nat) (dict : Array Nat) : Bool :=
  dict.toList.all fun page => (List.range 16).all fun i =>
    let word := readWord page i
    word == 0 || permOK w (word % (2^44)) (word >>> 44)

private theorem validDict (w : Nat) (dict : Array Nat) (ok : tableOK w dict = true) :
    DictSpec w dict := by
  intro code hn
  simp only [tableOK,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq] at ok
  cases hg : dict[(code % 2048) / 16]? with
  | none => simp [wordAt,hg,readWord] at hn
  | some pg =>
    have hmem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg)
    have h := ok pg hmem _ (Nat.mod_lt code (by decide : 0 < 16))
    simp only [wordAt,hg,Option.getD_some] at hn ⊢
    exact h.resolve_left hn

def better (w p pivot lim : Nat) (fixed : List Nat) : Bool :=
  let dst := fixed.map (fun a => rank (act w p a))
  lim < pivot && dst.contains pivot &&
    fixed.all (fun a => rank a != pivot && (rank a < pivot || dst.contains (rank a)))

def rejects (w : Nat) (dict : Array Nat) (code : Nat) (fixed : List Nat) : Bool :=
  let word := wordAt dict code
  word != 0 && better w (word % (2^44)) (rank (code >>> 11)) (bound fixed) fixed

private theorem reject_sound {w : Nat} {dict : Array Nat} {code : Nat} (hd : DictSpec w dict)
    (s : State) (ok : rejects w dict code s.fixed = true) : Valid w s := by
  intro M hf hb _ _ hbound
  have ⟨hn,hb'⟩ := Bool.and_eq_true_iff.mp ok
  have hp := hd code (bne_iff_ne.mp hn)
  apply False.elim
  refine impossible M hf (fun a ha => (hb _ ha).imp_right (hbound _))
    (p := wordAt dict code % (2^44)) (q := wordAt dict code >>> 44)
    (pivot := rank (code >>> 11)) (lim := bound s.fixed) ?_
  simpa only [improve,better,hp,Bool.true_and] using hb'

def skips (w : Nat) (dict : Array Nat) (fixed : List Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | _+1, _, [] => false
  | n+1, v, b :: t =>
    rejects w dict (v % (2^22)) (b :: fixed) && skips w dict fixed n (v >>> 22) t

private theorem skips_sound {w : Nat} {dict : Array Nat} {fixed pairs : List Nat}
    (hd : DictSpec w dict) (n v : Nat) (opts : List Nat) (ok : skips w dict fixed n v opts = true)
    (rest : Valid w ⟨fixed,opts.drop n,pairs⟩) : Valid w ⟨fixed,opts,pairs⟩ := by
  induction n generalizing v opts with
  | zero => exact rest
  | succ n ih =>
    cases opts with
    | nil => contradiction
    | cons b t =>
      obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp ok
      exact visitBranch (reject_sound hd _ hb) (ih _ t ht rest)

inductive Tree where
  | C : Nat → Tree
  | P : Nat → Nat → Tree → Tree
  | B : Tree → Tree → Tree
  | R : Nat → Tree

def checkTree (w : Nat) (dict : Array Nat) (targets : List State) : Tree → State → Bool
  | .C d, s => paint d (s.pairs ++ s.fixed ++ s.options)
  | .R i, s => decide (targets[i]? = some s)
  | .P n v t, s =>
    skips w dict s.fixed n v s.options &&
      checkTree w dict targets t ⟨s.fixed,s.options.drop n,s.pairs⟩
  | .B y n, s =>
    match s.options with
    | [] => false
    | b :: rest =>
      checkTree w dict targets y (nextState s.fixed rest s.pairs b) &&
        checkTree w dict targets n ⟨s.fixed,rest,s.pairs⟩

private theorem checked {w : Nat} {dict : Array Nat} {targets : List State}
    (hd : DictSpec w dict) (t : Tree) (s : State) (h : checkTree w dict targets t s = true)
    (known : ∀ t ∈ targets, Valid w t) : Valid w s := by
  induction t generalizing s with
  | C d => exact paint_sound _ _ h
  | R i => exact known _ (List.mem_of_getElem? (of_decide_eq_true h))
  | P n v t ih =>
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp h
    exact skips_sound hd _ _ _ hs (ih _ ht)
  | B y n iy inz =>
    obtain ⟨f,o,p⟩ := s
    cases o with
    | nil => contradiction
    | cons b rest =>
      obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp h
      exact visitBranch (iy _ hy) (inz _ hn)

private theorem knownNil (w : Nat) : ∀ t ∈ ([] : List State), Valid w t := by simp

private theorem knownCons {w : Nat} {s : State} {ss : List State} (h : Valid w s)
    (hs : ∀ t ∈ ss, Valid w t) : ∀ t ∈ s :: ss, Valid w t := by
  simpa using And.intro h hs

end SupportCertificate
namespace E19Mask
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

private theorem encode_bound {n w : Nat} (A : Finset (Fin n))
    (h : ∀ i ∈ A, i.val < w) : encode A < 2^w := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (h _ (mem_insert_self ..)))
      (ih (fun i hi => h _ (mem_insert_of_mem hi)))

end E19Mask

namespace SupportCertificate
open E19Mask

def strip : Nat → Nat → Nat
  | 0, m => m
  | k+1, m => strip k (clear m)

private theorem count_strip (k m : Nat) : count (strip k m) = count m - k := by
  induction k generalizing m with
  | zero => simp [strip]
  | succ k ih => rw [strip,ih,count_clear]; omega

private theorem strip_zero (k m : Nat) : strip k m = 0 ↔ count m ≤ k := by
  rw [← count_zero_iff,count_strip]
  omega

def ordered : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => rank b ≤ rank a && ordered (b :: t)

private theorem sorted_of_ordered (l : List Nat) (h : ordered l = true) : Sorted l := by
  match l with
  | [] => exact List.Pairwise.nil
  | [a] => exact List.pairwise_singleton ..
  | a :: b :: t =>
    obtain ⟨hle,ht⟩ := Bool.and_eq_true_iff.mp h
    have hba := of_decide_eq_true hle
    have rest := sorted_of_ordered (b :: t) ht
    apply List.pairwise_cons.mpr ⟨?_,rest⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hba
    · exact (List.pairwise_cons.mp rest).1 _ hc |>.trans hba

def startOK (w k : Nat) (s : State) : Bool :=
  let large := bits s.options
  let edges := bits s.pairs
  s.fixed.isEmpty && ordered s.options && s.options.all (fun a => rank a ≤ bound []) &&
    (List.range (1 <<< w)).all (fun a =>
      strip 2 a == 0 || strip k a != 0 || large.testBit a) &&
    (List.range 13).all (fun j => (List.range j).all (fun i =>
      edges.testBit ((1 <<< i) ||| (1 <<< j))))

abbrev Block := Finset (Fin 13)
def label (e : Equiv.Perm (Fin 13)) (A : Block) := encode (A.map e.toEmbedding)

private theorem fit_label (e : Equiv.Perm (Fin 13)) {A B : Block}
    (h : (A ∩ B).card ≤ 1) : compatible (label e A) (label e B) = true := by
  simp only [compatible,label,clear_zero_test,decide_eq_true_eq,← encode_inter,
    ← Finset.map_inter,count_encode,card_map,h]

private theorem solve {w k : Nat} (hw : w ≤ 13) (s : State)
    (start : startOK w k s = true) (valid : Valid w s)
    (L : Finset Block) (size : ∀ A ∈ L, 2 ≤ A.card)
    (lin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (cap : ∀ A ∈ L, A.card ≤ k)
    (support : ((L.filter (fun A => 3 ≤ A.card)).biUnion id).card ≤ w) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let J := L.filter (fun A => 3 ≤ A.card)
  let E := L.filter (fun A => A.card = 2)
  let U := J.biUnion id
  let norm (e : Equiv.Perm (Fin 13)) := ∀ v ∈ U, (e v).val < w
  let perms : Finset (Equiv.Perm (Fin 13)) := univ.filter norm
  have nonempty : perms.Nonempty := by
    obtain ⟨f⟩ : Nonempty (U ↪ Fin w) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using support)
    let g : U → Fin 13 := fun v => (f v).castLE hw
    obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (fun v : U => v.val) g
      Subtype.val_injective ((Fin.castLE_injective hw).comp f.injective)
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro v hv
    have eq := he ⟨v,hv⟩
    change e v = g ⟨v,hv⟩ at eq
    rw [eq]
    exact (f ⟨v,hv⟩).isLt
  let score (e : Equiv.Perm (Fin 13)) := toColex ((J.image (label e)).image rank)
  obtain ⟨e,he,best⟩ := perms.exists_max_image score nonempty
  have normalized : norm e := (mem_filter.mp he).2
  let big := J.image (label e)
  let small := E.image (label e)
  have maximal (p q : Nat) (ok : permOK w p q = true) :
      toColex ((big.image (act w p)).image rank) ≤ toColex (big.image rank) := by
    obtain ⟨g,hg,hgBound⟩ := permExists hw ok
    have hn : e.trans g ∈ perms := mem_filter.mpr ⟨mem_univ _,
      fun v hv => hgBound _ (normalized v hv)⟩
    have comm (A : Block) : label (e.trans g) A = act w p (label e A) := by
      calc
        _ = encode ((A.map e.toEmbedding).map g.toEmbedding) := by rw [map_map]; rfl
        _ = _ := by rw [encode_map _ g (position w p) hg,act,permuteFast_eq]; rfl
    have eq : J.image (label (e.trans g)) = big.image (act w p) := by
      rw [Finset.image_image]
      exact image_congr (fun A _ => comm A)
    simpa only [score,eq,big] using best (e.trans g) hn
  let M : Model w := {
    big := big
    small := small
    bb := by
      rintro _ ha _ hb hn
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
      exact fit_label e (lin _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1
        (fun eq => hn (congrArg _ eq)))
    bs := by
      rintro _ ha _ hb
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
      obtain ⟨haL,ha3⟩ := mem_filter.mp hA
      obtain ⟨hbL,hb2⟩ := mem_filter.mp hB
      exact fit_label e (lin A haL B hbL (fun eq => by subst B; omega))
    maximal := maximal }
  simp only [startOK,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,
    List.mem_range,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,bits_mem,
    Nat.shiftLeft_eq,one_mul] at start
  obtain ⟨⟨⟨⟨hempty,hordered⟩,hbound⟩,hcover⟩,hpairs⟩ := start
  have coversBig : ∀ a ∈ M.big, a ∈ s.fixed ∨ a ∈ s.options := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨haL,hlarge⟩ := mem_filter.mp hA
    have smallMask : label e A < 2^w := by
      apply encode_bound
      rintro _ hv
      obtain ⟨v,hvA,rfl⟩ := mem_map.mp hv
      exact normalized v (mem_biUnion.mpr ⟨A,hA,hvA⟩)
    have countEq : count (label e A) = A.card := by simp [label,count_encode]
    have boundA := cap A haL
    have h := hcover _ smallMask
    simp only [ne_eq,strip_zero,countEq] at h
    exact Or.inr (by rcases h with (h|h)|h <;> first | exact h | omega)
  have coversSmall : ∀ a ∈ M.small, a ∈ s.pairs := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    have sizeA : (A.map e.toEmbedding).card = 2 := by simpa using (mem_filter.mp hA).2
    obtain ⟨i,j,hij,hij'⟩ := (pair_mask_iff _).mp sizeA
    change encode _ ∈ s.pairs
    rw [hij']
    exact hpairs j.val j.isLt i.val hij
  obtain ⟨c,hc⟩ := valid M (by simp [hempty]) coversBig coversSmall
    (sorted_of_ordered _ hordered) (by simpa only [hempty] using hbound)
  have member (A : L) : label e A.val ∈ M.big ∪ M.small := by
    by_cases h : 3 ≤ A.val.card
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨A.property,h⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
        ⟨A.property,by have := size _ A.property; omega⟩))
  refine ⟨fun A => c (label e A.val),?_⟩
  intro A B hn hm
  apply hc _ (member A) _ (member B)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨bne_iff_ne.mpr ?_,fit_label e (lin _ A.property _ B.property
    (fun eq => hn (Subtype.ext eq)))⟩
  apply (inter_nonzero_iff _ _).mpr
  rw [← map_inter]
  exact hm.map

end SupportCertificate

namespace SupportCertificate
open SupportCertificate.Tree
private def initialOptions : List Nat := (readVec [0x5a82cc15c0ad055829c13c09d04d825c11e07c03d01e40ec07503981b80da06b03381780ba05b02b813c07c03d01d80dc05e01f,0x9684ac24e11e08e846c22e10f07c03d01e40f107603a81d20e6072838c1b80da06c83581aa0d306703341960c705e02e81720b6,0xc9863831a18b0c385e02e81720b885b02d41690b305942c615c0ad05642ac1550a9853829a14b0a384f027413909b04d426612e,0x10b883c3e01e80f207883c21d80ea07483a21cc0e5072438c1c50e186e03681b20d886b03541a90d3069434619c0cd066432c195,0x13a09c84e226c13509a44cc26513189704b425912b09544a624e126892c48e23c11d08e446c23511988b845a22b113887843a21b,0x1708b605a82d21688b305942c91630b145862b815a0ac85622ac1550aa454c2a51518a7053429914b0a5452628e1468a2c50e278,0x1a90d4469834a1a48d1868a34319c0cd06643311960ca86523261928c8c63831a18c8c5862a3131870c346163071780ba05c82e2,0x20e906c82e40f1f00f407903c41e10f047603a81d20e887423981ca0e4872238c1c50e2470c3851c18dc06d03641b10d846b0354,0x24391e08e847223891b08d446923311948c645c22d11648ac455229913889a44b22390f087443921b10d486642e21690ac84e41e,0x27213889c24d826a13489a24cc265132498c4c526192e09684b225892b09544a9253129494649c24d126492c495249923891a48b,0x2ac1550aa45512a61528a925462a2950ca7053429914c4a5852a2949498a4a52328e1468a3251628a944ca1c50d285941c9e04e8,0x30a984cc1c60d305981cbc05d02e41710b845c12d816a0b485a22d09660b285922c89630b145892c31614b065702b41590ac4561,0x3431a14d066703341990cc466132c1950ca46513261928c92646322990cc7063431918c4c5862a3149898c4a62330e1868c32616,0x3941c90e4472138c1c50e247113861c28e127063829c0cdc06d03641b10d846c13581aa0d486a23509a60d286923489a30d14689,0x26812c08e03c01d00e406c03501980b805a02b013807803a01b00b803cf807a03c81e20f087823c09d80ea07483a21d08e82730,0x5502a414c0a5051827013409904b025412608e046822c10e07803a01c80e206c03501a40cc06503181700b405902b01540a604e,0x92848c23811a08c845822a113087043421610707803a01c80e207083601a80d206883301940c906303141860b805a02c81620ac,0xca064832218c0c5062430c1850c185c02d01640b105842b01540a9054429814a0a4851828a14309c04d026413109604a8252126,0x11c08d046423111608a8452226112888c43821a10c885842a21310708344162070f007403901c40e107043601a80d20688342198,0x1610b045602a81520a8854229814a0a4852228c1450a2450c28514189c04d026413109844b0254129094449824a124891848a243,0x1e00e807203881c20e087023601a80d206883421a08cc06503241910c846303141890c4461830a1848c1860a3031700b405902c4,0x23111848b0454229114489844a224911888a44321c10d086443121610a8852426212908c83841a20c905882a4132071034816407,0x2891444a1850a2849418a0a50327013409904c426113049604a8252128894249824a124892248c245122490c48524191c08d0464,0x3111884c306143091844c1860a3049818c0a6032e01680b205882c21608b025602a81520a885422a094c0a505242911484a30514,0xc805802a01300700340160073c01d00e407103841c10e047013601a80d206883421a08d026603281920c8864232098c0c50624,0x45022410c08504181c00d006403101840b0054029014409804a024811808a04301c00d006403101600a8052026012808c03801a,0xa084c02501240910484230114089044421810a084841820a10307003401900c406103041600a8052028814209804a024812208c,0x128092048824212088c04502241110884430214109084441820a104881840a2030e006803201880c206083021600a80520288142,0x22090c08504242111084830414209104481840a204901880a4031c00d006403101840c106043011600a805202881420a08502260,0x7003401900c406103041810c046012c01500a405102841410a04501260128092048824212089024602281120888442])
private def initialPairs : List Nat := (readVec [0x84041020410106002801200880420208102060028012008804202080c00500240110084030014009004401800a004801800a003,0x480220108082040820210088024009800a0048022010808204082021008802300140090044021010408104042010c00500240110,0x3001400900440210104081040420110048014005800a00])
private def table : Array Nat := #[0xa9876512340a9876512340a7698543210a7698543210a9543876210a9543876210a9854210763a9821760543a9876534210a9876534210a9867453201a9867453201a9875643201a9875643201a9867543120a9867543120a9876542310a9876542310a9786453201a9786453201a9873216540a9873216540a9875643120a9875643120a9867521430a98675214308a97654321098a765432109a8765432109a876543210a9786543210a9786543210,0xa7689240513a6798240513a9876534120a9876534120a6543291807a4209876531a6453092817a4209786315a6204395718a4029365817a8976521430a8976521430a9873456210a9873456210a8967521430a8967521430a2918675043a8645310972a9785634210a9785634210765a9843210765a9843210a9567834120a9567834120a6598721430a7659821430a8794365201a7984365201a9875643210a9875643210a9874365201a9874365201,0xa8975612340a8975612340a9785634120a9785634120a7204968351a5394162807a5218976340a5643912870a8215976340a5943612870a5934812760a8521967340a9543876120a9543876120a4312985076a5410398672a7698453201a7698453201a9876521430a9876521430a3109548276a6310549287a3105948276a5310649287a5310984276a5410938276a8967543210a8967543210a9786521430a9786521430a9876453201a9876453201,0xa8310975462a5941328076a9785612340a9785612340a8967453201a8967453201a3109875462a6541329087a3109785426a6450329187a3109587426a6430529187a3018597264a4631509278a6534290718a4029867513a4029687351a6435192708a5346291807a4206978531a6435291807a4209687531a6534291807a4209867531a9875634120a9875634120a9875612340a9875612340a6435092817a4209687315a8975634120a8975634120,0xa5410987632a5432981076a6829103754a6829103754a5410987362a5431982076a5410987263a5431980276a9628103754a9628103754a8976453201a8976453201a6521987430a5439821760a9846072315a9846072315a8795634120a7985634120a7583946012a5793846012a9768251403a9687420531a3109875642a6542319087a9573846012a9573846012a9648072315a9648072315a8649072315a6948072315a7958364102a8694735021,0xa7496082315a7496082315a9785463102a9784653021a6928503714a8629503714a9470581236a9470581236a6892571034a7849501632a5320986741a5423918706a5320986471a5413928706a9784563012a9784563012a5320986174a5413908726a2139057684a6132407985a7894563012a7894563012a8794653021a7985463102a9785643120a9785643120a6543987120a5439876120a6132047985a2139047685a6219534870a6219534870,0xa9408726153a9653180427a7540392168a4091875326a8796453201a7986453201a7684290315a4798062513a7643081529a04982761359a7856431209a785643120a7453182609a0492786351a9768420531a9687251403a9685271304a9748602531a8795463102a7984653021a8571490236a4970851263a8574190326a4970862153a8265093147a4907613825a7948602531a8695271304a8695271304a7948602531a6285093147a4709613825,0xa7890123456a7890123456a7982103654a8792103654a9780123456a9780123456a6529817304a6539802741a8972013645a8972013645a9872013645a987201364598a754631028a974653021a7894653021a7895463102a8470962153a5974180326a0941785362a8451372069a9574180326a9470862153a9260853471a9517423806a5971480236a8470951263a7543986210a5493876210a4807926513a5863290417a4901283567a8401293567,0xa9786512340a9786512340a9867534120a9867534120a4205973168a5041693827a5320974168a5041938726a9867512340a9867512340a8976534120a8976534120a7968402351a8697152304a7968435021a8697354102a8976512340a8976512340a5432198760a4321987650a9786042315a9786042315a8967534120a8967534120a9874653021a9875463102a9081745326a9750342168a9806325417a9806325417a9807145236a9860341257,0xa9867453120a9867453120a8976453120a8976453120a8967453120a8967453120a9876541320a9876542130a9876453120a9876453120a9854763210a9854763210a7654983102a5498763021a9876453210a9876453210a9854763201a9854763201a9786453120a9786453120a7698453210a7698453210a9867453210a9867453210a9658743201a9658743201a9870523416a9870523416a8976042315a8976042315a9876042315a9876042315,0xa8967452310a8967452310a7594863012a7594863012a8967453210a8967453210a9846571032a9846571032a9875642301a9875642301a9648571032a9648571032a9785643201a9785643201a9785642301a9785642301a6549783120a6459873120a6549783210a6459873210a6549783102a6459873021a8975643201a8975643201a6549873210a6549873210a6459873120a6549783120a6459871032a6549781032a9786543120a9786543120,0xa9786542310a9786542310a9857643021a9865743102a7594862013a7594860312a7495682013a7495680312a9865743102a9857643021a6589471302a6749852031a8967543120a8967543120a7698452310a7698452310a8957643021a8965743102a8956743012a8956743012a8965743102a8957643021a9845673210a9845673210a9854763012a9854763012a6498570321a7649582103a9867452310a9867452310a5497681032a7465981032,0xa9785642130a9785641320a9785641230a9785641230a9873126450a9873126450a8973216540a8973216540a8975642310a8975642310a9832017645a9832017645a8975643102a8975643021a9867543210a9867543210a8967543201a8967543201a9832107654a9832107654a9854760213a9854760213a9685741302a9758642031a8967451230a8967451230a9867451230a9867451230a9658741032a965874103287a9645312087a96453120,0xa8769542103a6987540321a6985740321a8759642103a9867543201a9867543201a6549873201a6549873201a9875642310a9875642310a9786451230a9786451230a8795642130a7985641320]
private theorem dictProof : DictSpec 11 table := validDict _ _ (by decide +kernel)
/-- Construct the remaining options and pairs from the fixed blocks. -/
private def stateFrom (fixed : List Nat) (offset : Nat) : State :=
  let allowed := fun a => fixed.all (compatible a)
  ⟨fixed, (initialOptions.drop offset).filter allowed, initialPairs.filter allowed⟩

private theorem check0 (t : Tree) (s : State) 
    (ok : checkTree 11 table [] t s = true) : Valid 11 s :=
  checked dictProof t s ok (knownNil _)

private theorem check1 (t : Tree) (s : State) {s0 : State} (h0 : Valid 11 s0)
    (ok : checkTree 11 table [s0] t s = true) : Valid 11 s :=
  checked dictProof t s ok (knownCons h0 (knownNil _))

private theorem check2 (t : Tree) (s : State) {s0 s1 : State} (h0 : Valid 11 s0) (h1 : Valid 11 s1)
    (ok : checkTree 11 table [s0, s1] t s = true) : Valid 11 s :=
  checked dictProof t s ok (knownCons h0 (knownCons h1 (knownNil _)))

private theorem check3 (t : Tree) (s : State) {s0 s1 s2 : State} (h0 : Valid 11 s0) (h1 : Valid 11 s1) (h2 : Valid 11 s2)
    (ok : checkTree 11 table [s0, s1, s2] t s = true) : Valid 11 s :=
  checked dictProof t s ok (knownCons h0 (knownCons h1 (knownCons h2 (knownNil _))))

private theorem check4 (t : Tree) (s : State) {s0 s1 s2 s3 : State} (h0 : Valid 11 s0) (h1 : Valid 11 s1) (h2 : Valid 11 s2) (h3 : Valid 11 s3)
    (ok : checkTree 11 table [s0, s1, s2, s3] t s = true) : Valid 11 s :=
  checked dictProof t s ok (knownCons h0 (knownCons h1 (knownCons h2 (knownCons h3 (knownNil _)))))

private theorem check5 (t : Tree) (s : State) {s0 s1 s2 s3 s4 : State} (h0 : Valid 11 s0) (h1 : Valid 11 s1) (h2 : Valid 11 s2) (h3 : Valid 11 s3) (h4 : Valid 11 s4)
    (ok : checkTree 11 table [s0, s1, s2, s3, s4] t s = true) : Valid 11 s :=
  checked dictProof t s ok (knownCons h0 (knownCons h1 (knownCons h2 (knownCons h3 (knownCons h4 (knownNil _))))))

private theorem check6 (t : Tree) (s : State) {s0 s1 s2 s3 s4 s5 : State} (h0 : Valid 11 s0) (h1 : Valid 11 s1) (h2 : Valid 11 s2) (h3 : Valid 11 s3) (h4 : Valid 11 s4) (h5 : Valid 11 s5)
    (ok : checkTree 11 table [s0, s1, s2, s3, s4, s5] t s = true) : Valid 11 s :=
  checked dictProof t s ok (knownCons h0 (knownCons h1 (knownCons h2 (knownCons h3 (knownCons h4 (knownCons h5 (knownNil _)))))))

private theorem check7 (t : Tree) (s : State) {s0 s1 s2 s3 s4 s5 s6 : State} (h0 : Valid 11 s0) (h1 : Valid 11 s1) (h2 : Valid 11 s2) (h3 : Valid 11 s3) (h4 : Valid 11 s4) (h5 : Valid 11 s5) (h6 : Valid 11 s6)
    (ok : checkTree 11 table [s0, s1, s2, s3, s4, s5, s6] t s = true) : Valid 11 s :=
  checked dictProof t s ok (knownCons h0 (knownCons h1 (knownCons h2 (knownCons h3 (knownCons h4 (knownCons h5 (knownCons h6 (knownNil _))))))))

private def s0 : State := ⟨[],(initialOptions.drop 906),initialPairs⟩
private def t0 := (P 12 0x418009050024120090300240a0090180268000d600005400014800051000142000 (P 12 0x488009210024820091800245000912002444009108024300090a00242400908802 (P 12 0x90400240800580009500025200094400250800941002502009300024a000924002 (P 12 0x640009880026100098200260400980802700006600009400024800091000242000 (C 0x64ba5293c714b8691074b3586cb840173ca26a53980c7572bca1426cb1088a16930954a642527039b)))))
private def s1 : State := ⟨[],(initialOptions.drop 858),initialPairs⟩
private def t1 := (P 12 0x28200c700001a00006400018800061000182000580001500005200014400050800 (P 12 0x218008850022120088300220a00881802340010b000328800ca10032a000ca4003 (P 12 0x288008a10022820089800225000892002244008908022300088a00222400888802 (P 12 0x50400140800380008d0002320008c4002308008c1002302008b00022a0008a4002 (R 0)))))
private def s2 : State := ⟨[],(initialOptions.drop 810),initialPairs⟩
private def t2 := (P 12 0x70010190040680101880405401016004052010130040460101280404c00c19008 (P 12 0x8a00c2900309400c218030b000c2880309200c070050c801c310040a201829006 (P 12 0x18400c51004148010508040c800c310030e000c340030c200c230030a800c26003 (P 12 0x1300004a00012400048800118000450001120004300010a0004180011801462003 (R 0)))))
private def s3 := stateFrom [7] 899
private def t3 := (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (P 12 0x45000912002444009108024300090a0024240090880241800905002412009a0008 (P 12 0x5200094400250800941002502009300024a0009240024880092100248200918002 (P 12 0x604009808027000066000094000248000910002420009040024080058000950002 (C 0x44a44348a52b1c387940081c59b4763468a192b7c90bc73516537c80a26a2b397809124602b55a316ca)))))
private def s4 := stateFrom [7] 845
private def t4 := (P 12 0x144000508001300004a00012400048800118000450001120006800a16001054004 (P 12 0x304010a2008282020700001a000064000188000610001820005800015000052000 (P 12 0x2420088c002228008890022220088600221400884802340010b00082a0020a4008 (P 12 0x304008c08022c0008a8002290008a2002284008a08022600089400224800891002 (R 0)))))
private def s5 := stateFrom [56,7] 892
private def t5 := (P 12 0x380008d0002320008c4002308008c1002302008b00022a0008a4002288008a1002 (P 12 0x422009060024140090480268002160000540001480005100014200050400140800 (P 12 0x502009300024a00092400248800921002482009120024440091080242800909002 (P 12 0x940002480009100024200090400240800580009500025200094400250800941002 (C 0xb83888888245045c80a3712b960578932a1b84231ca907ba159672496a170c35c4b361b29c70642ba643c)))))
private def s6 := stateFrom [448,56,7] 879
private def t6 := (P 10 0x2820089200224400890802228008890022220088600221400884802 (P 12 0x502000d0002320008c4002308008c1002302008b00022a0008a4002288008a1002 (P 12 0x4420050a0014240050880141800505001412005500005200014400050800141000 (P 12 0x51000542001504005408014c000528001490005220014840052080144800511001 (C 0x2022222226ccccc8934123c06b1a79487834c0596b12c8a69541b405a3176997b58acb3a75386094b571068a0)))))
private def s7 := stateFrom [56,7] 830
private def t7 := (P 12 0x1840206080a032034310080c8020308080a40202a0080a20202500809802024808 (P 12 0x148000510001420004a00012400048800118000450001120006800a19002c6080c (P 12 0x2c0020a8008290020a1008288020a08081c0000680001900006200018400060800 (B (R 0) (P 10 0x2820089200224400890802228008890022220088600221400884802 (R 1))))))
private def s8 := stateFrom [25,7] 892
private def t8 := (P 12 0x380008d0002320008c4002308008c1002302008b00022a0008a4002288008a1002 (P 12 0x428009090024180090500268000d60000540001480005100014200050400140800 (P 12 0x502009300024a00092400248800921002482009180024500091200244400910802 (P 12 0x940002480009100024200090400240800580009500025200094400250800941002 (C 0xbc4cccccc155263028c15a94b29c3a40b781c514a79068b51286a73963a78047064b2a8302b9b56974113)))))
private def s9 := stateFrom [224,25,7] 909
private def t9 := (B (P 4 0x4280090900241800905002 (P 12 0x504009408024a00092400248800921002482009180024500091200244400910802 (C 0x9929919666a6165503ccb5bc7836902a186ca0934172965732ac144573a0832084951b027418baa2540b876))) (P 8 0x44400910802428009090024180090500268000d90004 (P 12 0x51000942002504009408024a000924002488009210024820091800245000912002 (C 0xc0bbbbbbb444444467932c935ba76208454b93680712b408a71326c8952a167173982a0c653a056c11980ca5c7))))
private def s10 := stateFrom [224,25,7] 852
private def t10 := (P 7 0x52000144000508001280004900011800045000 (P 12 0x28800ca10032a000ca400328200c68000190000620001840006080016000054000 (P 12 0x288008a10022820089800225000892002244008908022280088900221800885002 (P 12 0x60800d810036040106100e182038c8002310008c2002304008c08022a0008a4002 (R 0)))))
private def s11 := stateFrom [98,25,7] 911
private def t11 := (B (P 2 4501135183874 (P 12 0x504009408024a00092400248800920802460009140024480091080242800909002 (C 0xc6c34cc7777777b818814401094785bc6a357940b86c32c78b61a42921a358b3a25b689c6235a51a63920900b))) (P 11 0x1240024880092080246000914002448009108024280090900241800905002 (P 12 0x910002420009040024080058000950002520009440025080094100250200928002 (C 0x822222222687895a743910bca5685a2c910b436286c9b301a10b469c57a57403bc359784b16743860a71c))))
private def s12 := stateFrom [392,98,25,7] 902
private def t12 := (B (P 3 0x14200050400140800 (P 12 0x488005208014600051400144800510801428005090014180050500152004948000 (C 0x2494444c322b2c15119cc5a7860314b2c98577c4b51a3089421c39a5685106a7b0986ba2690378364b70b312))) (P 12 0x4420050a0014240050600141400560000540001480005080014100050200150011 (P 12 0x540005480015080054100150200528001490005220014820051800145000512001 (C 0xcccc5c2cc4444647a799a0376b8c192594153702c86c4b7a182638a61507b925a30b0321488a516b02b365))))
private def s13 := stateFrom [98,25,7] 872
private def t13 := (B (P 4 0x2280088900221800885002 (P 12 0x14804cc2002304008c08022a0008a4002288008a08022600089400224800890802 (R 0))) (P 5 0x86002214008d0011310040c400b (P 12 0x304008c08022a0008a4002288008a0802260008940022480089080222800889002 (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (R 1)))))
private def s14 := stateFrom [98,25,7] 871
private def t14 := (B (P 6 0x248008908022280088900221800885002 (P 12 0x5400454401051002d28014304008c08022a0008a4002288008a080226000894002 (P 12 0x448005108014280050900141800505001580001500005200014400050400140800 (P 12 0x5800055000152000544001504005408014a0005240014880052080146000514001 (C 0x300008000aa68aa8c9bb17098ca65349c4852107630a475682cb3a4b52916c19725362571b162834734ab))))) (R 0))
private def s15 := stateFrom [168,98,25,7] 890
private def t15 := (P 12 0x60204030815380008c8002308008c1002302008a8002290008a200228200898002 (B (P 8 0x48200918002448009108024280090900241800905002 (C 0x2228422905855599997aaac1b86a657c102b483312bc659748259ac84b17a39bc70104c3ab56304478671a0326)) (P 8 0x42400906002414009a00036200418401060800d81003 (P 12 0x52000942002504009408024a00092400248800920802460009120024420090a002 (C 0x311111111433339332b9673a08c9b562477b1948206a5136258b90c25c96a8744b07ca560b38aa5784c20c42)))))
private def s16 := stateFrom [336,168,98,25,7] 880
private def t16 := (P 12 0x290060a0818290008a200228200898002248008908022280088900221800885002 (B (P 8 0x42800509001418005050016100418101850405940816 (C 0x8a0600bbbbb512318c8aa573906909bc647158a27538219c64a0b18a24c3513c7624a27489745ca0b8365c21)) (P 6 0x5200594201650405940816520040a2018 (P 12 0x490005220014820051800144800510801428005090014180050500150805d60016 (C 0xccbcccccc2111112262a5749318a9b72054363265ca9407bc12b54079a5417839607b8a0401683689638ba2b)))))
private def s17 := stateFrom [168,98,25,7] 842
private def t17 := (P 1 329745 (P 12 0x260040520161420589200314800050800128000490001180004500018800c52011 (B (P 2 2817511786499 (B (P 8 0x28200898002248008908022280088900221800885002 (P 12 0x4180050500158005981003504059408165200412200349000d20803290008a2002 (C 0x88888a888276b054409b29b550ca61a710cb45a8326c6495302b1a874025a93b32719b4c50569c3713624c77b19))) (R 0))) (P 11 0x920022420088a00222400886002214008c801028800ca800329000ca0803 (R 1)))))
private def s18 := stateFrom [25,7] 824
private def t18 := (P 5 0x2900309400c3400b0c803c31004 (P 12 0x18800c6100314401052004142010320030c400c380030d000c308030a800c26003 (B (R 0) (P 8 0x15000052000144000508001280004900011800045000 (P 12 0x28800ca10032a000ca400328200c700001a0000640001880006100018200058000 (P 12 0x2820089800225000892002244008908022280088900221800885002340010b0003 (R 1)))))))
private def s19 := stateFrom [97,25,7] 911
private def t19 := (B (P 1 1069058 (P 12 0x502009280024900092200248400918002450009120024440090a00242400906002 (C 0xaaa6caab40441432333151980952b1348a7c59a4c82716ba437206c18417b032b7956c365ca79050286cb08b92))) (P 10 0x4880092100246000914002448009110024280090900241800905002 (P 12 0x90800241000902001600025400094800251000942002504009408024a000924002 (C 0x33033333354444cb2384cab716250670b91c2a453420ca7b1991a82c5b656b7a128c6984075178059a8609))))
private def s20 := stateFrom [386,97,25,7] 900
private def t20 := (B (P 4 0x6806d8201a50800140800 (P 12 0x4900052200148400518001450005120014440050a0014240050600141400590011 (C 0x8727777180898130330126247613a24b98505069ca3124b783120acb4cb56a39ab47955786c93481c095cb0))) (P 1 1327115 (P 12 0x428005090014180050500158000150000520001440005080014080054004548019 (P 12 0x52000544001508005408014a000524001488005210014600051400144800511001 (C 0x2333330331c2222aaa186a84012b9c3769c3b056812432a1c456b78761ba05947ab9552c48079bc06495870)))))
private def s21 := stateFrom [97,25,7] 870
private def t21 := (B (P 2 2302111404034 (P 12 0x54070c08022a0008a4002288008a1002260008940022480089100222800889002 (R 0))) (P 7 0x86002214008d0004320064c400b30803cc1004 (P 12 0x304008c08022a0008a4002288008a1002260008940022480089100222800889002 (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (R 1)))))
private def s22 := stateFrom [97,25,7] 869
private def t22 := (B (P 5 0x910022280088900221800885002 (P 12 0x5200654400b50803d41004054074a8002290008a20022840089800225000892002 (P 12 0x4440050a0014240050600141400560000540001480005100014200050400150004 (P 12 0x540005480015100054200150400528001490005220014840051800145000512001 (C 0x333333333558515b0264324697b0ac1860c829b147535cb74019a728c6b5a9a0892b0157a61c94a4827c68))))) (R 0))
private def s23 := stateFrom [25,7] 823
private def t23 := (B (P 6 0x118040308030a800c260030a400c25003 (B (R 0) (P 7 0x460001140006400b150044520111420445400b (P 12 0x302040308141a00006400018800060800160000540001480005080012800049000 (R 1))))) (R 2))
private def s24 := stateFrom [42,25,7] 888
private def t24 := (P 12 0x310008c2002304008c08022c0008a8002290008a2002284008a080226000892002 (P 12 0x418009a0003580001500005200014400050800141000502000e0002340008c8002 (P 12 0x502009300024a00092400248800921002482009180024480091080242800909002 (P 12 0x940002480009100024200090400240800580009500025200094400250800941002 (C 0xb50bbbbbb77a582896cb7a130448ab536019cb7109ca263251a4c63793184c50a6320484298c6052917)))))
private def s25 := stateFrom [42,25,7] 875
private def t25 := (B (P 3 9943985515257159682 (P 12 0x308008c1002302008b00022a0008a4002288008a10022820089800224800890802 (P 12 0x42800509001418005500005200014400050800141000502000d0002320008c4002 (P 12 0x50800541001502005300014a000524001488005210014820051800144800510801 (C 0x66856666623222299740c0a4c9b261837507c263851b96298b37a1c14b52390aab45871ca853759c314087ab))))) (P 4 0x2420088a00222400886002 (R 0)))
private def s26 := stateFrom [196,42,25,7] 907
private def t26 := (P 1 395295 (B (P 6 0x460009120024420090a00242400906002 (C 0x47277774300000244563313342b9a7a98b41032659620b4c53a170432b1c58305c18b7569b1c81ac6c862a7a9598)) (P 1 1605642 (B (P 10 0x4a00092400248400920802460009120024420090a00242400906002 (C 0xb2999994414440bbbab2587c3470b2835ca168ca97501b3294b52136ac564a18779658c0830611a604c0a722)) (P 5 0x11080242800909002418009a000a (P 12 0x5400094800251000941002502009300024a0009240024840092080246000912002 (C 0x777783777555555558bc4295a16074cb34a9b180736c75cb681a20b0c413692283c60149683a23a09ab1249)))))))
private def s27 := stateFrom [336,196,42,25,7] 897
private def t27 := (P 4 0x29008ca4022284088a0822 (B (P 8 0x4420050a001424005060015040854802151008540821 (C 0xc52222268cccc149354a5101838b717092c635ab4ba209c563472c958140a3139b48664057aca5b2160ab9607)) (P 5 0x1500215040854802151008540821 (B (P 1 1073153 (C 0x3383733caa64c0060cb99c2478c6545185c390b1462a1b25a64c3073a09c8b7646a290450897b837b27218921ba1)) (P 8 0x48400520801460005120014420050a00142400506001 (C 0x888c888886111116676652a03b424690371a5bc0b71a83964581625a739b3a1c254075ab0c29c4230679b2475c))))))
private def s28 := stateFrom [336,196,42,25,7] 869
private def t28 := (P 3 0xa400a282028a100a (B (P 8 0x284008a0802260008920022420088a00222400886002 (P 12 0x4240050600150408548021602029408214c00292400a4820292100a0c2094a4002 (C 0x244444449c232677a0c008885c151b95b7108c923641c42a630b87427086c53a0853ab61987a6c3b526937ab029))) (P 9 0xa4002284008a0802260008920022420088a00222400886002 (B (P 12 0x42800509001418004308245040854802151008540821340088a4022284088a0822 (C 0x5aa9aaac5555370cccb6371372029852ca1046738b84067ab3c19a5cb7491637316b204216b8b0895a41c96834)) (R 0)))))
private def s29 := stateFrom [196,42,25,7] 853
private def t29 := (P 9 0x6102118400060800160000520001420004a00012400046000 (B (R 0) (P 12 0x260008920022420088a002224008860022a0028b000a290028a080a284028a8020 (P 12 0x6020286080e340008c8002310008c1002302008b00022a0008a4002284008a0802 (B (P 10 0x4a00092400248400920802460009120024420090a00242400906002 (C 0x3253338bbb9bbb777775a62014cb6830a57920726c18a3593b7a59164892a406ca7854c042c1561984c93b08)) (R 1))))))
private def s30 := stateFrom [193,42,25,7] 907
private def t30 := (P 2 6631443664899 (B (P 9 0x12400248800921002460009120024420090a00242400906002 (C 0x9baaaaa935363309949b55b66448317a2659b026a39587b0ca39b05c47150712c8b8c0627a12c8c2471319048)) (B (P 9 0x12400248800921002460009120024420090a00242400906002 (C 0x200000125131166666c574b2954769b08ac23710a64b293c016c2598ab38acb56bac73485784c713a8319295)) (P 3 0x109002418009a0003 (P 12 0x51000942002504009300024a00092400248800921002460009120024420090a002 (C 0xb05555555334333330ac86481325796c0bac75263041ab53084a7296b6ac91842c1a7068981b972c9b0b7142a))))))
private def s31 := stateFrom [193,42,25,7] 904
private def t31 := (B (P 12 0x504009300024a00092400248800921002460009120024420090a00242400906002 (C 0x707377748588684344cb3a97c23951a0b46b1209c45a6878409326a184a6c5bcb57a10b16256c132280099)) (B (P 11 0x1300024a00092400248800921002460009120024420090a00242400906002 (C 0xb6cbbbb8889248000001795aa3162b7c485959c741832b6b806c1247a405287317b95303a69ca31c246256a)) (B (P 11 0x1300024a00092400248800921002460009120024420090a00242400906002 (C 0x488288861b111c444457a9baba1872c953063c0956872418147b2095c0973b656457239ac38236c0a0125b6)) (R 0))))
private def s32 := stateFrom [352,193,42,25,7] 904
private def t32 := (B (P 5 0x1120014420050a00142400506001 (C 0x2b22223c0517885880b1b056ca494958173ca602ac2b6571390278b60513468a4701cb3a69307459c21b79a4)) (P 1 688167 (B (P 3 0x10a00142400506001 (C 0xb78bbbbc6c42111116a576829758b33061a9758c2495721c84ba6bc1786354290a42c15a98043076ca43903206)) (P 2 6631590465574 (B (P 2 4552670601217 (C 0x6666366893442853cbb3b82289037a187b06193a45c14c095a7b23645b28930a0c287a55267bb94ac4c58701c11)) (P 11 0x1410014a00052400148800521001460005120014420050a00142400506001 (C 0xbcccccccc0bbbbb040721796564cb289a13082134b069a7cb01942a53718a3509652984a2a8767350534684)))))))
private def s33 := stateFrom [352,193,42,25,7] 870
private def t33 := (P 6 0x2240088600228800ca10032a000ca4003 (P 12 0x288060a10182a0060a40182a0008a4002288008a1002260008920022420088a002 (B (P 11 0x118001448005108014280050900141800582018604060380281600a01a028 (C 0x99899c933a3332a428b0b70862006ac84b93251721bc95684a932b18a4c573b1564564b08c719750a46ca1c)) (R 0))))
private def s34 := stateFrom [324,193,42,25,7] 902
private def t34 := (B (P 3 0x1300294480a510829 (B (C 0x14a445790538a31b107a7aba10563bc96740831c5ab201ca456b8345317b9a0c5369228b6a9847247c609822) (P 4 0x4420050a00142400506001 (C 0xa9a999955a5b504cc701107862b4128436a9b71506b9854c30a195c17042b3c8706322618079a3732c68ac54b)))) (P 4 0x5400a5300294480a510829 (B (P 4 0x4420050a00142400506001 (C 0xcbbbb7bc6889ccacc46a560a23732b3a70285916428591a3064cb8c516a07969045134a1b0b158248c0795497)) (P 11 0x1300014a00052400148400518001448005108014280050900141800518029 (C 0x8666666660288810b00092a872a96547c183b3b41089ca5768094b5c71c2130754aa239b59743cba3251c41b)))))
private def s35 := stateFrom [324,193,42,25,7] 896
private def t35 := (B (P 7 0xd001f4480a510829340060a1018340088a1022 (B (C 0x82444ab26b31888126353115c67570c4c65781ba2900712365cba94b89312567b195aa9038c4960a4b8a2023) (P 9 0x12400148400518001448005108014280050900141800518029 (C 0x4aaaaa4995999bbbbb5570c633c5b29a6174082a0714596b49b1756032069c1787c1823534810288462c3)))) (P 3 0xa10184240a4a1022 (B (P 3 0x1810184480a510829 (B (C 0x222320a53514001666a717a98cb349c18692c3b054ac8b60423a9725061a473bb71507812658bc85a7069319) (P 2 4552670601217 (C 0x2202522a0aaaa73b70119008417663c9c1748a3025b6841ab2c7302a71043b98673ba499158bc25805b4c9c4689)))) (R 0))))
private def s36 := stateFrom [322,193,42,25,7] 901
private def t36 := (B (P 3 0x14400650801941006 (B (C 0x470502979867324b4c6363b37c0511b519c43802a6ba238074b69109246b73586a8c30564ac9ba278ca19285) (P 3 0x10a00142400506001 (C 0x55b5855777777bc8ca043bbba6391376491bc582032630c5a198457cab04891a719c2040cb622a566823948140)))) (B (P 3 0x14400650801941006 (B (C 0x8b88a3aca7176301c2c322c0b72b9124a7b569081c96508b431a78a70321c6572bc480946c4354a695a1635) (P 3 0x10a00142400506001 (C 0x3777c7733251325aa92998c8214c8080297b16a4c565b1429c73073a9825cb441a8b6967c01a4b89a530b56306)))) (P 6 0x460035480065400194400650801941006 (P 12 0x508005410014c00052800149000522001460005120014420050a00142400506001 (C 0x7a777777733333329a6b8ca349578126c0a061b4a5c89273a6c915b8853b102c460c2b9284019051645a49)))))
private def s37 := stateFrom [322,193,42,25,7] 894
private def t37 := (B (P 3 0xc201a428034c4022 (P 12 0x460005120014420050a001424005060014600354800654001942006504018d001a (C 0xab7bbbb4aaa3a41454713176c80c246a9b018359517b8326a4ba4671c30893182c625cb700685925a9c3429))) (B (P 3 0xc2018428034c8022 (P 12 0x460005120014420050a001424005060014600343802d0c80b11200d4420343802b (C 0x282322b8bb3b444448c3160971875634ba109c14c5b9236a72b4a89c3650679bca125a94a07c8652c53738))) (P 4 0x4a00350a00d42403528006 (R 0))))
private def s38 := stateFrom [193,42,25,7] 864
private def t38 := (B (P 11 0x10600d260008920022420088a002224008860023200185800d0e00341a00d (R 0)) (B (P 1 106537 (P 12 0x2840a8a101a284008980022480089080222800889002218008980291600a4a1003 (R 1))) (P 2 2783298850854 (B (R 2) (P 9 0x9080222800889002218008b000328800ca10032a000ca4003 (P 12 0x340008c8002310008c2002304008b00022a0008a4002288008a100226000892002 (R 3)))))))
private def s39 := stateFrom [84,42,25,7] 899
private def t39 := (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (P 8 0x49000921002482009180024480091080242400906002 (C 0xcccc09c23330335456555bb108157bc3120894a1682a7493c0c3524a609838754a2956ba740ab7c89b46791622)) (P 5 0x1180024480091080242400906002 (P 12 0x902001600025400094800251000942002504009408024c00092400248400920802 (C 0xa8aaaaaaa7444444698b5249a8c7601bb614072389ca481965c30c29b503717568b20360319b53c27152c7)))))
private def s40 := stateFrom [416,84,42,25,7] 881
private def t40 := (P 2 2353651015682 (P 12 0x320008c4002308008c1002302008b0002290008a10022820089800224800890802 (B (P 7 0x109001418005480005100014200050400140800 (C 0x69222226b6660771a79c449183ab82b45a7c206398b35a67c08b9126749bc1a8831407c359c1030459a105476c5)) (P 1 1312768 (P 12 0x484005208014600051200144200509001418005600005200014400050800141000 (C 0xb9bbbbbbb11a181699c9966031744315b296087c73c1908562ab19620ac4507ac42568327986058a328c54a37c4))))))
private def s41 := stateFrom [386,84,42,25,7] 902
private def t41 := (B (P 4 0x5200014400050800140800 (B (C 0x30098b8892b749a311a4ab3246c5c616273498b5a05b2a809c7360821ab34c95a187130ac01768759b2b579) (P 1 1073153 (C 0x9b79999b66666ccc81bab473357b224ab21765904a8c062795381ca96cb37a8515840c323ca108093b5176484015)))) (B (P 8 0x44200509001418005500005200014400050800140800 (C 0x3ccccc03317934bb904656442900679a20c86745b124a3b86517cc3b6418950b98a615c25784521a8129aab733)) (P 5 0x1500005200014400050800140800 (P 12 0x508005408014c00052400148400520801460005120014420050900141800560000 (C 0x4444444810090057553b68a43b809562a1cb726389a50140517a92c651a2c36986b3c74b328c9c02719a71)))))
private def s42 := stateFrom [386,84,42,25,7] 899
private def t42 := (B (P 11 0x1208014600051200144200509001418005900301840c58403018407140800 (C 0x585595587777ac2c9c28890a14b947b0a625831b10a5842c6757c8239016360a4c29c612a718633b0494bb3)) (B (P 4 0x6806d8201a50800140800 (B (C 0x19531790778c24ac88accc9024511b216453ba0c879bc87923a6051728c9053a07a684a3b659640674383bb9) (P 6 0x482005180014480051080142400506001 (C 0x383333a771777b466a4bb492a95257039ab48169ba01c48573376b4102ca481c062c526b8287c1630509b81)))) (B (P 1 1312768 (P 12 0x490005210014820051800144800510801424005060016400bc7001b51000142000 (C 0x6661669404484a0177ab0799bab234c976085c4287b69103647a021359708a53cb15c8a235c65318c42a2))) (R 0))))
private def s43 := stateFrom [385,84,42,25,7] 898
private def t43 := (B (P 9 0x11200144200509001418004700361900d4610341840741a01d (C 0x8bccccc878838b759a7bbb24359133109c5847ba24120cb6a578c8ab729360549a6270ab46c64528312a01610)) (P 3 0x1410325080c941033 (B (P 4 0x5200014400050800141000 (B (C 0xb636275051c444170c2b92b9ac516894a1256c7809b8cba3061279654c7b0912a7304a83c4b92734a853612b) (P 4 0x4480051080142400506001 (C 0xbbbb3b0000054a1aa4444c7395c52987bc14a3657143ab65c09b0a42c1658279c43a9a861b62798382178612)))) (P 4 0x5100014200050400150032 (P 12 0x4c0005240014840052080146000512001442005090014180056000054000148000 (C 0x8777777776389882322220b1ca30c18b24a569cb76a8501927826315ab42130649a55409bc0b9c459841a6c33))))))
private def s44 := stateFrom [224,84,42,25,7] 904
private def t44 := (B (P 3 0x11080242400906002 (C 0x2cc9ccc277737792822146bb05a20b104c7b6a8359508a32649bcc726b9384a6a5371815940a6cb53419884316)) (B (P 3 0x11080242400906002 (C 0x4333733990979b244447aa21569b82569c14b83702c8a76410239394a52718bbc65a01350416805a6c210ac778)) (P 3 0x1810326080c981030 (B (P 2 4552674795522 (C 0x3b88889ccccccc335331276594a704a14c7893b0652a7268c953b08c370615291b54206034b16872a9b6a52b119)) (P 1 1638450 (B (C 0x888838c111131c4775c269aaa42b3cc02cb06a3925471014b735a9268179a4235ca76b594b5798a096138465b6200) (P 8 0x49000921002482009180024480091080242400906002 (C 0x888888288ccc6ccccaaaaa93b10b1a3629c57400c93a1528648ca93b42750b547931647a61b529752163b26700))))))))
private def s45 := stateFrom [386,224,84,42,25,7] 899
private def t45 := (B (P 3 0x1840301840701a01c (C 0x7555555777371c20aaabbbc3b22691364496c5812ba738a5b2601937572abc3640092381cba9481a79c044c880)) (P 1 155703 (B (P 3 0x18202f1900e464038 (C 0x9b9999922a22231c0bc888a1444bc5a02763b981c4a505c8b964a321924b8a317c465708a7315c68750130b766)) (B (C 0x1115a553828b2a77a3c4b42a9b705402679b8a314c59653b0c48a1587342ab0cc49823b7ca6190689626231c) (B (C 0x8999930ac6a065b2444cc0658170317814bc7a23906729461ac3b59a24c65b30815b6ca5248370a9b2c86b52) (B (C 0x9999981222b236cc4415753b0716a53104a7568c329a674b0c529892c4536b8127c05ba08416108b8c3b74aa) (B (C 0x1b0bbbba0c6c116739a8078432a7243a529304c7816247b8396150bc1a084697c695a781b825a0593c46c109) (P 1 167991 (B (C 0x5552b55882bc33b311c6046280c9a06a90785324cb6783421c659b5831462bacc7a93419451a1769b37b027a) (P 3 0x11080142400506001 (C 0xbbb92bbbbaaaaa011807442c2c865cc37862b490a5682a90b3571ba14c2785014c90536a345697927301871634)))))))))))
private def s46 := stateFrom [385,224,84,42,25,7] 881
private def t46 := (P 8 0x290008a1002282008980022480089080222400886002 (B (P 2 1666569052189 (C 0x2222222bbbbb8c767aac55c61a07843895c387b6095421176249508b32b4a5c76904136c9b5a03c8a1090c7161a)) (P 3 0x1410325080c941033 (B (C 0xbbb97bb64675275208a44a9765139800ca9125768b315a6738b2c4b62849753a34618c2c2b310ca4051c07a9) (P 3 0x1810326080c981033 (B (C 0xb64b4bb69957a333071a5c70856b4025218c370a64983b190c72a4b936ca0571958ca07a34c162758c219321) (P 4 0x4420050900141800590032 (C 0xb000000373333a5aab9b484722c2912b306ca57827ab438c61503ab74689c546a981c38914c6657815a5b1b9))))))))
private def s47 := stateFrom [84,42,25,7] 853
private def t47 := (P 9 0x7000019000061000182000580001480005080012400046000 (B (P 9 0xb0002290008a1002282008980022480089080222400886002 (R 0)) (B (P 10 0x302008b0002290008a1002282008980022480089080222400886002 (R 1)) (P 3 0xc2021304084c102e (B (R 2) (P 12 0x304008c08022c0008a4002284008a08022600089200224200889002218008d002e (R 3)))))))
private def s48 := stateFrom [164,84,42,25,7] 907
private def t48 := (B (P 4 0x4600091080242400906002 (C 0x7ccaccc76000006a75766632917bb32089175c6a4b21c0564978c0769a814389415362a3c49543051258b8ab3)) (B (P 5 0x1208024600091080242400906002 (C 0x98ccccc93363339994b888a256004732a56cb90857c62ab3891c3982a61405ab1264847ab15c372b10b74974)) (P 1 1605642 (B (P 3 0x11080242400906002 (C 0x711c1116666669777774505228a93a230786ca1b54a38017594bc167542c809294b58615b3c40bc49a82c30b30)) (P 12 0x5100094100250200930002490009210024820091800244200909002418009a000a (C 0x966666666999999098745ca33bc74051a298a46510c2b87697c4215035a21b3870c3b481a280b21745b8a37))))))
private def s49 := stateFrom [448,164,84,42,25,7] 881
private def t49 := (P 12 0x320008c4002304008c08022c0008a4002284008a08022600089080222400886002 (B (C 0xcac8cccb87bb5519271622870164a0494127b8305ac0652c4ba137cb562873193a70b921c369684b39589572) (P 2 704619481098 (B (C 0x409989917857235b100b21582463c628c7912b654a06a4097bc513973012a85b4c51b363a0bc897a478508c1) (B (C 0x84444a4c15a08188bbb3c371c29a09b3274c651890b9187ca50b46458bc716a3602c359732604a2585176137) (P 5 0x118001442005090014180058800a (C 0x452555555464a446199318c08b9c00b95841762c37a8359b24165493061a8c3b280c1677c9b2147a26a7b2a33)))))))
private def s50 := stateFrom [352,164,84,42,25,7] 901
private def t50 := (B (B (C 0x9996c27262aaaab4033cb9655014591a35c42078b51ab628c37492a037b6c88b7239b4807861342a711) (C 0xa5555b5aa8aba4c7084020b8222173967171845c906ba394621a30c585a742683b023c970635109cbc89a6284c4)) (P 1 167996 (B (C 0xc4cccc0b1a90b090866b295b471635c3841902675a7b64a153089ca064b85927296a31c7182532a8b47ac09) (B (C 0x640097c8199991455b164a3823632380ba941576a94537106bc0c95b64821275ca1ba75b2c8647b18a407) (P 1 167995 (B (C 0x87886880499950000acb4bca5173c1c721598ab6034123609a5b4c890534a6cbb7094a3268b74731a9625622) (B (C 0x56505a543331444440ccb1a20891a721935ba806c2787c0923b46a534cb702a1964c81b8a6b93c1765826357) (B (C 0x9993994555a4700043a726b83a44a8b41c032786b59ca75136902b95076b38a450176823c2616c218bc02c71) (P 3 0x11080142400506001 (C 0x9c7999999888858bcccca56117327cc253698a047b48790a3162598cb01a3561376b2a402460ba105a4483526b))))))))))
private def s51 := stateFrom [164,84,42,25,7] 869
private def t51 := (P 4 0x2c0028a400a282028a100a (B (R 0) (P 1 548866 (P 12 0x380008c8002310008c1002302008b0002290008a10022820089800224200889002 (B (P 6 0x484009208024600091080242400906002 (C 0x74999995455b5547777440ca3c6a63c90b85741c031b7482699574013a82852a1bca910b826203b821a63b6)) (P 1 1574922 (B (P 7 0x124002484009208024600091080242400906002 (C 0xc000009c3233335bcac528b471348029a71bc67b54c96a08103c52168a93a624756b8974a8b9101267c455)) (R 1))))))))
private def s52 := stateFrom [328,164,84,42,25,7] 897
private def t52 := (P 2 2757625516093 (B (P 2 6605916866622 (B (C 0x8841293420aaa9003c473611453c3b916a2c08746ba1c07498582a09375416a2577b0688bc972b5c9a) (P 3 0x1060016200f54103e (C 0x44944c2333332a1c1ac28b896407b04038691ac527580b729a16c431ab876c21697ba5965c7a8254513c0b8)))) (B (P 1 1312830 (C 0x599999040000bb8b42c4c1322b45aa58c561a49b2c738a31967b08c290b541738c27846ba369c5712760233161)) (B (P 3 0x14403e5200f94083e (C 0xbbbbbbb040000873743595313294876ca56984bc1032aa07b12694c3b072481c35175684c932a56c51206891a2)) (P 5 0x16003e5040f94403e5200f94083e (B (C 0xc0300004aaab8878849b3b672511c2131285760abc4270a59c48b10a8c43756b684b95a5963c0b649a932773) (P 3 0x11080142400506001 (C 0x8a8888888555504acaaa9bbcc91277579cb0a124363618c2a4b9085ab9c6124321b4c05796ba02360414650373))))))))
private def s53 := stateFrom [322,164,84,42,25,7] 897
private def t53 := (B (P 1 657472 (C 0xbbbacbb66766600c02c255749331b88357b18496ac572392153467ac0b60257c438340a1568920ca142a7a91c99)) (P 1 657469 (B (P 2 5514932258862 (C 0x1111111aaaaa87277b682429676b0c8355cb03476129a38410c97ba21a764290582a934c0b67c59904cb255383)) (B (P 2 5514932258862 (C 0x888888899919921bb5265c312b2a703c654a38b02679109ac1683b4789b2571a3c571c403724b6040a5a96b415)) (B (P 3 0x14802e5040b94082e (C 0xc366666c3c0cb57773145b511132cb228182a964035bc2b56c07498a6c74351a9b17954a04680793b019a5a848)) (P 5 0x16002e5100b94802e5040b94082e (B (C 0x222227b4904b890886cc6b90a13bc16ba0c37948526382195a67c4248c69015b41ca379a3785a7b420538709) (P 6 0x490005208014600051080142400506001 (C 0x767777777181a116666684bcca37b260135498ac59426a13b071648395024ca093b18b50a2c98253b054928)))))))))
private def s54 := stateFrom [322,164,84,42,25,7] 872
private def t54 := (B (P 6 0x260100a08022600089080222400886002 (B (C 0xc666666c4cc1118704845782554b92273bb8b39246c1a75216953ba0c76c179435a8a5708945012c30a80a184) (P 2 2757626003522 (B (C 0x58555517774999c88c13ab9362408a6470a234659b1c628a13bc4055798c3a2b136b79c001c457b2b79a83) (B (C 0x3000033c9cc9468a68695a6228b71308b62c107543ba9b8512439ac03c7a8915462a74915b647c2a9c42156) (P 2 2757638684738 (C 0x88888888865bb1514aa47759113642c70824a70bc369137c695421a08b1a7590c41962ab50c6942b32a3c509b7))))))) (P 7 0x11802e2820089800224200889002218008c402e (B (P 8 0x5100b94802e5040b94082e0680fca08412820f4c803d (C 0x48838b89444449999937171c6308b2c54208c1a3765b52b389a6701849a013c6776c19ba135a0207b45266c25)) (R 0))))
private def s55 := stateFrom [164,84,42,25,7] 866
private def t55 := (B (P 9 0xa10022820089800224200889002218008c103e282028a100a (B (P 8 0x5040f94403e5200f94083e0680fcc803d2820f4a103d (C 0x22222228696668888830b03409ac57b9658a94217b0c743a210985b268cab41307361ab5059c416c514a74373)) (R 0))) (B (P 2 2757411606538 (P 12 0x2900f4a083d2840f4a4002284008a080226000890802224008860020680eca400a (R 1))) (R 2)))
private def s56 := stateFrom [304,164,84,42,25,7] 892
private def t56 := (B (B (C 0x109b91517168c330b60cb44879368a2845a9132607ca39bc25016491380cb7264768c05c2b37a5442950a) (B (C 0x96696244944b203ba330a0b892548c748ac5673b290c5a82970b61642b51a703b14326130759c1a087cb6) (P 3 5801873339643498564 (C 0xaaaa6a2996999555551334c6877802b346b541790283a7024c5b93a1a9531c608473c9b128015bc67c208ab664)))) (P 6 0x4c00292400a4820292100a09811121021 (B (P 2 6605702957089 (C 0x2222b250300063ba13118b31147559c40958c271ba63c721934ab8520514637b81a368c97a469b802ab87c6ac)) (P 11 0x1210014820051080142400506001680029600215040854802160202940821 (C 0xcc7ccccccaa5aaa4444077790028720b3c6a15988409256a1b3ca479b5631619a3b852732914b56801865b23)))))
private def s57 := stateFrom [304,200,164,84,42,25,7] 863
private def t57 := (P 1 395297 (B (B (C 0x444444444b255c615b557b080b6798a9263a4a976b583c12729c5a3186b4286c0b39153107a6bcc110783c0) (P 3 0x9080222400886002 (C 0x31333333310081916887b6666b02924a15acca6a7b3049512cca4812097b53014672b586b9584c0257294977b068))) (P 6 0x2420bc9080222400886002282028a100a (B (P 1 788527 (C 0x2a22222333133ca96698166601b5ca4074a0c47239b5615bc2806931423a6b841796153897b5a890c581ca07)) (P 4 0x4c00292080a48402826044 (B (C 0x39333c9841c8bb579452c1745a69b5a169280b473073c1682ba938b4761c25482a50670a25102c3a0c8) (P 1 1574922 (C 0x44b44440433333311122660acc2c9c8579b4c7908a651b2597613a02c84312987a06c5b13286a8a16502ab04757b))))))))
private def s58 := stateFrom [200,164,84,42,25,7] 853
private def t58 := (P 3 5800637574183936000 (B (R 0) (P 4 0x284028a08482600c85082e (P 12 0x320008c1002302008b0002284008a080226000890802224008860022c0028a080a (B (C 0xccc9cccb86bbbb444801967538aa17aba746325098c34c59726810cb4869250182b6305053197239246b0574) (P 1 1574922 (B (C 0x8488888a767707a01c442129c5a0522a538497c61b0bc57843069287a4c239019106b7acb64139b633569b14) (P 8 0x44200909002418009a000a6400c98800a6040c982032 (C 0x444444448c555555507a222bc7618b51269308c7ab31b68792a0445a2b0967875c96a3b0c03a1289213a96c130)))))))))
private def s59 := stateFrom [164,84,42,25,7] 842
private def t59 := (P 2 1657899649074 (B (R 0) (P 3 5800637574183936000 (B (P 11 0x50847242008890022180081a044290028a080a2840286102119008460821 (R 1)) (P 1 329774 (B (B (P 6 0x4600b8a08022600089080222400886002 (B (C 0x2888888a465b3cc6131361b2aaab72c7904c9076ab25143078435b1a6284cba365712a6395cc1b32591059604) (P 7 0x14402e5200b94102e51010d3000a4900292080a (C 0x111196111844cbbbbaa088977a2359237309a821c4652a586c3104914ba897c507235c6b84ba06765c49c0678)))) (R 2)) (R 3)))))))
private def s60 := stateFrom [84,42,25,7] 822
private def t60 := (P 4 0xa4028260030a400c29006 (B (R 0) (P 4 0x1480c8580321420c85201a (B (P 8 0x19000061000182000580001480005080012400046000 (B (R 1) (B (P 9 0xc0802290008a1002282008980022480089080222400886002 (R 2)) (P 4 0x218008c10323080c8c1033 (P 12 0x320008c4002308008c1002302008a4002284008a08022600089200224200889002 (R 3)))))) (R 4)))))
private def s61 := stateFrom [76,42,25,7] 899
private def t61 := (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (P 8 0x4a000921002482009180024480091080242800909002 (C 0x8588408b59bbbb633a3336651022ca143b69750736b5814a9c8b3659a1029cb6471c07384a170c58924a7a94c2)) (P 4 0x4480091080242800909002 (P 12 0x580009500025200094400250800941002502009300024a00092100248200918002 (C 0x535555555141111118bca7bc9516a8043a13c8406b2951378c02968ab76490264b27ca090827b4236c93a47)))))
private def s62 := stateFrom [400,76,42,25,7] 883
private def t62 := (P 1 561154 (P 12 0x310008c2002304008c08022c0008a8002284008a0802260008920022420088a002 (B (P 4 0x5100014200050400140800 (B (C 0xb38bb010c1666c7444720522987b5197a6342b0518c92b0c864513b1645238c77a450a2764893a2310a9c6a3) (P 1 1085441 (C 0x6c0cccc696866a3821aaaa09180784b4a58c60732b14420c569173bc63a90b8717319ab515a24370529b298c3265)))) (P 4 0x5080014100050200150004 (P 12 0x4c00052800148400520801460005120014420050a0014240056000054000144000 (C 0x222222222833333c9ccac9057b2579360cab841b0536a984723c8b740a6405c38a61a716c5196478490b81a51))))))
private def s63 := stateFrom [392,76,42,25,7] 901
private def t63 := (B (P 3 0x14200050400140800 (B (C 0x5aaa652082510775589b11bb589239c9386b12a57c0c278a43160ba2751b408607314b194a6a42c7439083c6) (P 8 0x48400520801460005120014420050a00142400590004 (C 0x48a444433033387797a8ba05b33b5710648ac96ba514790284378a5c19262c7910c90251426acb976185c6)))) (P 9 0x10900158000150000520001420005040014080054001148020 (P 12 0x52000542001504005408014c00052800148400520801460005120014420050a001 (C 0xb00000000b4cbbb31c39454831a6c9b725970c26b851a0b1345a67224ca6185978ca369b72685a8123714))))
private def s64 := stateFrom [385,76,42,25,7] 902
private def t64 := (B (P 4 0x5200014400050800141000 (B (C 0x257ab3cccc8914438a897b9954620c9c015a64b387264b372a01895c483917ab2803687a61567b201bc5a130) (P 2 4569850482689 (C 0x77277479899991ab0a161128568c44993b5c841027ac8362745a0b79a182b045a5c613006b1c237258a6bc0b335)))) (P 5 0x1480005100014200050400150004 (P 12 0x504005300014a00052100148200518001448005108014280050900158000150000 (C 0x7797b777745444490000a9c1883a910472cb520a5761b394740956a81cc438b5261b12360a3c6b22856a9b53))))
private def s65 := stateFrom [385,76,42,25,7] 899
private def t65 := (P 1 1314820 (B (P 3 1874787206486560768 (B (P 2 4569850482689 (C 0xc3899b3b8ac6365cc5c344358001762b5490837ca05283b9ac179b6c43785120a4616c9a79a2ba468152b2)) (P 9 0x12800148400520801460005120014420050a00142400590004 (C 0x8a7333388b89867b55602a4106c43a598b21702a31459b7838567b19245ab169c024c762c98437b9015ac)))) (B (P 3 0x14400050800141000 (B (C 0x278992444ab6b5a22a2c60ca7631c3121a57380c9b436b1c78504a94b26c75a0408c5698300492897585abb1) (P 6 0x460005120014420050a00142400590004 (C 0x4024440c11111c255bccc083097818b59760ca347a03589b62c415c26a3b96397c5123a8b91460aa46bb7527)))) (R 0))))
private def s66 := stateFrom [385,76,42,25,7] 883
private def t66 := (P 9 0xb00022a0008a1002282008980022480089080222800889002 (B (P 1 106525 (B (C 0x3a9cc3a17188987b3339aa99b02565ba489c70b3261520b61c7348c183a96702076142c548432a0bac946587) (B (C 0x2c7972c0002c55526a2cc4168a1b13ba8456197c2b0b17085326497052c631a40a695384a94b897795c03642) (P 1 1605706 (B (C 0xb3222037509b395b3cc3bb53a08117871c460a2b358a5b02184693209cb3756461a09ca692a24c85746947cb) (P 6 0x482005180014480051080142800509001 (C 0x55a6555cacccc9060399982b6476782c04b9a1312b8450a9375c09a6824b91c43b0813706b2a13372a87615))))))) (R 0)))
private def s67 := stateFrom [176,76,42,25,7] 907
private def t67 := (B (P 4 0x4480091080242800909002 (C 0xc3333632a22228cccccaaa70b5601350b18697a42b54697c218a32ca410968a2987b470c653948b95b5178147)) (B (P 6 0x484009208024480091080242800909002 (C 0xc9cccc2897777788888ba394004a583479c2b16072348b519cc789b314625613ab01c6b50a269ab3a512562)) (P 1 1605664 (B (P 2 4569854676994 (C 0x88888a0566666002005c4b2571c97771526894bca339b46105a28860c59724ac6b341283a419c1a5b9a23b0435)) (B (C 0x944448477377879bbb6c99612130c65ac907b415682ca56274803cab47b923a1863b20a15a05164902351cb289387) (P 11 0x142002504009408024c000928002484009208024480091080242800909002 (C 0x78888888807777777609acb37cb45a296031a98c2b0136587091b345252ca1460313962cab69ab445105624)))))))
private def s68 := stateFrom [448,176,76,42,25,7] 883
private def t68 := (P 12 0x310008c2002304008c08022c0008a8002284008a08022480089080222800889002 (B (C 0x1444446aac70c70b211c6c2a786348c59ba71830628a15926b7044a0b629c7363752bc09523189ba05c591b) (P 1 1574944 (B (C 0x72999a94c44b357b80ab58ca3567268764a9538210c159c3b4802a94708c35ab0213bc607152a481c194a76b) (B (P 1 1085441 (C 0xc13191188986baa625723354ac0434a4b52c7381900815492673b18a235b976ca06257a7b2c1809b96865cb)) (B (C 0xbbbb1bb59999cca870a8151a270596ca69802cb3741351798240c6b9c05421a82468a302ab731354731c4a68) (P 5 0x1120014420050a00142400588020 (C 0x555555555bbbbb866769998c03a4053a9b6827014173ab2c48695b690ac4284c2638901c612a7937217437a18))))))))
private def s69 := stateFrom [392,176,76,42,25,7] 883
private def t69 := (P 11 0xc2002304008c08022c0008a8002284008a08022480089080222800889002 (B (P 4 0x48212c1a04c6020812804b (C 0x1b118112b722289033908bccc49762378695b1a427034261c90b5371253bca890c4603a540798aa6c5ab816b5)) (P 5 0x18802048212d6004b6020812804b (B (C 0x88c87889c3362a159212797cb4266756492385ac071b240c3815a783a29c07164b3a1601b80abc95a0434c95) (P 5 0x1208014480051080142800509001 (C 0x555755585000a00233622248b9479cb284a160534180b56ac7250327b1a964c369028ac9361b1ba98a671c7c))))))
private def s70 := stateFrom [388,176,76,42,25,7] 903
private def t70 := (B (B (C 0xb9bb32aaa6511093200c9a34724a7a743b681250c4508167c2b9b612095c38106825981c976cb843565) (P 2 447001135136 (B (C 0x18688c479479b103a1a697c653842327b568a09415c167b492a084b310769a9ba03c0356ac228b9c5b1) (C 0xb6bbbb24003005856982c67799c4032c9a380b2674c110cb758263ab059673c8297415a8415a67614a1538ba2)))) (B (C 0xb1111810392c0bcb0a0083ac5694414169a82b0734c4a59c7206b819b03a58c76325c07b672873a25869cab3) (P 1 1574944 (B (C 0x67606668335c7222a077ac0519b314a7920b18c45a3416395b028a6327a01b5c9b48c358729b5c0826c49074) (B (C 0x2572222173036608755548c07a183562a39cb587640ba870c4536123657c940814bc089124cb9ba4a23c96b9) (P 1 1605664 (B (C 0x56c554533233b288bc4797cc2903a6030274856b1ac1987ac24056538b9c2a4736817ba14a9b9c10256184b7) (P 3 0x11080142800509001 (C 0x966666666509919aaa35555721842ca476913805cbc524b17309869a57b2813812acb3403047ba8507907cb4a3)))))))))
private def s71 := stateFrom [176,76,42,25,7] 872
private def t71 := (B (R 0) (B (R 1) (P 1 561154 (P 12 0x380008c4002308008c1002302008b00022a0008a1002282008920022420088a002 (B (P 4 0x4480091080242800909002 (C 0x8abbbbb666069288828aaaa37543c9578ac02164b7134b8c0a65b68ac031245346920b514a977c09129107958)) (P 1 1574944 (B (P 4 0x4480091080242800909002 (C 0xa4444427877777aaaaa88180b59cb9b01472a853c57083612cb447a803c6926c3918592a56c350321b0161926)) (R 2))))))))
private def s72 := stateFrom [385,176,76,42,25,7] 905
private def t72 := (B (C 0x292722290000914b67996345ac43a768c420a769b31a513092b7c4201967845381b3ac04cb58c65b582b1891) (B (C 0x5c7555599804c2227c3ca18879c1463561a8037b492b2c180369a4592c780a4194ba86052b71a30b623b5860) (B (C 0x7377677359691bba3ca365cc12480ca12b085ca67344c239857a0679b35c06a840185297b1481925246b9a3b) (B (C 0x2ca7777c5516c026cccb1318064a9a06938702ac5b1417b3059ca2752c38016b46ab8959b3428135721468b3) (B (C 0xb88888869aaa6b0369665103bc722706c4b80a53129728a1cb93058ab619403215a67c3341c5c549b74a5461) (B (C 0x9323333826b699b0817488221cb0a7cac831507264b5043b6879c2369182ab0454b17a6105a964c8237a5945) (P 2 4569850482689 (C 0x4441448445aaaaa57735555c91286bc560798413b2a2ab8076c4934a75c0b8393621c95b7128096a12039cb0637))))))))
private def s73 := stateFrom [385,176,76,42,25,7] 898
private def t73 := (B (P 1 106525 (B (C 0x68798aa191620a7669475bc7837cb6b3c9154a280c1482b0539a8106472953402a506852514cb39126a) (P 2 6734819496016 (C 0x61111113a66663c930338700ba852247b5c81763a4902a15904378616c3a0b9470895432bc975260b4ac58bcb)))) (B (P 1 106578 (B (C 0x988886c7c19b1566650a73592240a03c2547b16a9259631c87ba8cb6574a1076321b308587ca10c4b94) (P 2 3023997374544 (C 0x91b999922a2221c4114166a4558a05b35046837cb91a7c8ab90346292c16a58437ab268050341c970867cc47b)))) (P 1 565326 (B (B (C 0x43676c43c787522227431973460ba8a2617940cb301543cb967a6c9243871b8950c9b821a251068a55c) (B (C 0x55a37b48ab22290b01988a105751c1c06a8b349726b0c28a7354542098a1372964873291809a4636cbc) (B (C 0x3370b25970c702a0b88aa62734a61315b84c76920698b70ca51435c28a470ba824cc69439159185b10b) (P 1 1183824 (B (C 0xc051a288814512c1956cc31abbc878b3a659271403b42a17c09508726c45194926a3056b390067448a5) (P 1 1085441 (C 0x8cccccc868855a246111267a23953ba37215b94680b61c2945307c50167a2499a01425c4a70b689037418b6))))))) (R 0)))))
private def s74 := stateFrom [336,176,76,42,25,7] 898
private def t74 := (B (P 1 1312851 (C 0xaa2aa69cccccc41014342908088a6b75279b37ac64012871685a3240bac142850398b0c465b19543639281037b9)) (B (P 1 1312851 (B (C 0x950bb3714a9133998450076c2bcc6561b40397a8cc286ba40319b73950142878a342059a58a06411285) (C 0x557555a333313b66671b72c40b91a48918942c35a76b00369a17c524536b748c120c9628aa4b8c72075608bc03))) (B (P 2 5532267317331 (C 0x1c55552111111c606907898b7ba03226a2a8071bc634530ab56197c4516c9b48079473b62548c233498a8b0c97)) (B (P 2 5532267317331 (C 0x500aaaaca34329c2598c299618b678cb619a7450286a810b327950a319875c293b4c175263b4c47b4531c2a)) (P 5 0x16005351014d4105350814d40853 (B (C 0x8888c8822c9645c55146cbc914673513a64b971c8027a8904615bc8254103c96b5792300b3a72067aac39ba2) (P 5 0x1208014480051080142800509001 (C 0xc5ccccccc777277555643a0b41945b802713649a046c8b7a913c7538192a4ba90627311a835903b682b66582))))))))
private def s75 := stateFrom [386,336,176,76,42,25,7] 883
private def t75 := (P 6 0x284008a08022480089080222800889002 (B (C 0x522232581357737c96934995aaab635ca0b3b065149c278a67b458019228706413c99a78c142b4c6481837005) (B (C 0x44444745555b9b83328763b8c201107a8c0157b9632405a62c3749b45b32697a1269cb813c96c30a5967a8) (B (C 0x430000aaaa6c23443911771658b49350b257a136c9876ca12849b30a6431c85978bc9a1624b0125c70c72) (P 1 598094 (B (C 0xc111111cc3c55a44a779256a48b3287b06b927805a4c38b1c3a470521c5476092a8236a745930469965b6ca) (B (C 0xc5c4cbc61b22b869968b026a77a574762930c85b1a906b32587cc329641b0815280a394c430a1804b31) (B (C 0xb55555590a40ba434998702ca1b64a20759834cb1635927cb1485cb497083a816a927283732c0863b69) (B (C 0x770777703b11110880b39c0a5c64c8c57a93b2406a950c7146b3725804639b8362b14189b39242a25a5) (C 0x66616666633258aaa14b2127ac085591890c4261b75305b3a4c719263a817c245ab7c893247408c29703bb94a))))))))))
private def s76 := stateFrom [336,176,76,42,25,7] 870
private def t76 := (B (R 0) (P 8 0x284008a0802248008908022280088900228212cc1053 (B (P 7 0x14105350814d4085331015140855302150c2054 (C 0x38355538000008888b9b2b2922461a5c42a9b61704c3841570683bca5086c1729b20ab67c4a91673c9a125397b)) (B (B (C 0x2c802aca6b93319196c81067c0553957043a2b168468703c2a512a39c80617b1a492417b68bc8a45249) (B (C 0x5a428babb73333585a7c84ac7016006c8791245ab97c84b356214b35ac0187b392154963a12960c92b5) (B (C 0x6b25c09000111c963935cb648a49794082b73c6157456c102a38201698a5c3ab13836ca15b470272c79) (C 0x8a28828999909a6cc40a245071357bc58b1529074a363c645a21b9089ca4165077369b0431a42b10878b23c6a)))) (R 1)))))
private def s77 := stateFrom [176,76,42,25,7] 868
private def t77 := (P 1 688160 (B (P 8 0x2c0008a8002284008a08022480089080222800889002 (R 0)) (P 1 788512 (B (P 10 0x304008c08022c0008a8002284008a08022480089080222800889002 (B (P 5 0x1a04f620080a084e602080a804e (C 0x9a95990444446abbaa1a8851392b0c3b24a95c86071310795c84a294ba85c71628b76c073b185254630c1726)) (R 1))) (R 2)))))
private def s78 := stateFrom [76,42,25,7] 842
private def t78 := (P 1 329732 (P 12 0x1c00006800018400060800160000520001420004a0001240006802016001052004 (B (R 0) (P 2 3315732318214 (B (P 12 0x308008c1002302008b00022a0008a1002282008980022480089080222800889002 (R 1)) (B (R 2) (P 1 819206 (P 12 0x304008c08022c0008a8002284008a0802260008920022420088a002224008d0004 (R 3)))))))))
private def s79 := stateFrom [146,76,42,25,7] 906
private def t79 := (B (P 6 0x48400920802460009120024420090a002 (C 0x56bbbb75999997727a653c5a6203a159b26c7489c3b271645b9756421ca04c3817b0483a6c14983182a800)) (P 2 6631443664899 (B (P 2 4681523830786 (C 0x57355550004209111117777b28ca92c5807c261ba34a16bc8430925017b342c696824baa358b19846735a4b9306)) (B (P 4 0x460009120024420090a002 (C 0x77a7777913333391998444615c8008c37a5b2046925431976cab73941ab056c612b9462ba58cb54283c2a8a06)) (P 1 1703939 (P 12 0x54000944002508009408024c00092800248400920802460009120024420090a002 (C 0xcbcccaccc666666661b7258c964528a037129a07b51438c6b173805432810a7457952b81043c9a0ba34a91)))))))
private def s80 := stateFrom [448,146,76,42,25,7] 884
private def t80 := (P 12 0x340008c4002308008c08022c0008a8002284008a0802260008920022420088a002 (B (C 0x9999959ca11bc2227a77ccc8a5834843019ac574b284c275a1096b9127ca65b30b26a73637053b611206b408) (B (C 0x77b7777b53329992baaa51b8c420bc6a609154cb27842801c95b36739ab5c80234a185970a4186a562933106) (B (C 0x66666472a88b10c12555222a93a7793a3972148c6b09503c74b16868152a0c4bba0c217514c6854a3b049bc0) (P 2 6631443664899 (B (C 0xb01800022427933391661471a9b77566579a2380b14a40cb23159802369184c7b3ca952ac83b8621a48c0c56) (P 2 4681519636481 (C 0x533733333c65555a98ac001c8674a1714a35b08c792248053a697c35a0c698b12697b81c01904ab2bc464285b92))))))))
private def s81 := stateFrom [352,146,76,42,25,7] 904
private def t81 := (B (C 0x4585555c320c9444437938862c6a0ba0a9526c831b71645c728b935c4983267b720b1c3697088ab314101957) (B (C 0x777c7634ca6a4b444919cb0c8590a30a8920b56c147547c620193b7a49bc26105a81b239b8518163225c4a67) (B (C 0x676666600c00bbbbb39288135a40251250876a914c34368a0179bc60b783ca914c952a8ab934135c9482c277) (B (C 0x91110119b062a3999a723334870bcc3357820a961bcc4179805a26169a3480728652cab5b74a4b1608356245) (B (C 0xcc61ccca1bb5aaa803336864a95210852ac4930718b739b14ac608cba364189595b40727632462350b47c917) (B (C 0x6604666033a8c9258ccc77751b803178bac15267904196b304ac72632c7045a88b1c25325b49496a09baa458) (P 4 0x460005120014420050a001 (C 0x999998999acccccaaa4a007547b88c63421b758a0107b6259a489ca05b842357c4a61b201326b5c1362373016))))))))
private def s82 := stateFrom [352,146,76,42,25,7] 869
private def t82 := (P 1 657411 (P 12 0x284060a8018282060a8002284008a0802260008920022420088a00228400ca8003 (B (B (C 0xb98bb3484128cc925a0508397564286107cb245a970594cba236b432a98015365acacb97106b80a7311) (B (C 0x52caa00001884825b9994c516346b463c7958b2a030851ac2b96a08592c4717198496753ca12a0bb377) (B (C 0x99992661b408825005cc56342c81067c9b328a4153857cb409a19680c51ab26ab37a7c24453917b07ab) (C 0xb575535b7b9bb0a4402c79c9cc73815363846cb5270a9695180a4bc25b4017a92cca12830280a417938496b2a6)))) (B (B (C 0x410229aaac90695c513418c6bb08638b4c672109a7921ab65c402a954106cbc735a53871a2474718329) (B (C 0x3320c6666c180cbbb47c457ac2857159372bc0a48a824790b3c6368b74209c6a4b1b9514139a1695208) (B (C 0xcccc3474435513768bb315973a2ba9a508416bc320462183a7bcc459b7216392081c819b069750846a0) (C 0x998999933353321aa4b0820c6667c807c26708359b4a173a96410b5893a42815b061ba025b2418c6574512a3bc)))) (R 0)))))
private def s83 := stateFrom [336,146,76,42,25,7] 904
private def t83 := (B (C 0x746444455812377776306b61a3199b98c340795b261916b237c05445736a8120c802a5bac03714268ac58b2c) (B (P 1 1089537 (C 0x100b624746252225995b501867b51c7398045a2b8a0c72645b304295a7b364c123988a91c16b3a3a49c78)) (B (C 0x973777793111a9b92aa23334095cc8690123b85a74cc2574b06a38719a34856250ca48b470ba10b86695124b) (B (C 0x7777477c84ca11119822888430baa6210a95362874bb0784a392567c1285346a359bc8103b15b246909cc549) (B (C 0x315555544724138330160767b19cc383bc569a27480ca92516b847543109a72674b0962b610aa5809b7842ca) (B (C 0x797777492c1288ac4634994ca850ba3ab0721c534695687214cb03728390ac14ca1b825b65405091669b3276) (P 5 0x120801460005120014420050a001 (C 0x7777777779cccc59b999b0203aa371c83425609b36042a9851c7c90b8264aa1892b3542614b5c0586561418b))))))))
private def s84 := stateFrom [336,146,76,42,25,7] 897
private def t84 := (P 1 657432 (B (B (C 0x375b427c6c32127337775b45a619069c5ab03728181ac5423079bc2375160a6a824b38494805c28916c) (B (C 0xb37804464abcca3ba3337cb21685101ac76b93845562341ca97884cb37629ac9240905b728017095a60) (P 1 1576984 (C 0x2bbbbb3022222ca08a5caaa671589785498a275c130b1c5b26038a7b20ca647536071a4931cb9419684363c04)))) (P 1 659480 (B (B (C 0xccc1caaaa9631629288b1076425582746980abc530734bc685a9ca6284519b0b2630412773bc31a9713) (C 0x5555a5422222433a3bb4616a000914687c7021689cb3a58694052ab3c523b69ca74093781bb38c6a1950ac20184)) (B (B (C 0xc5ccc26846302239a33345627ac67c18572a046b971a4b523980c62a35849b4b9a0b9103851c0487b18) (P 1 106583 (B (C 0x8bb64585542122a6a88acb347920a29104b3765ac73ba460c185b5238c1064c5279c7916b8375c11906) (C 0x8888786bbbbbb497943644470c0a1569aba24109368c505682a1437c8b914c2756c0b39415271a330c2c385672)))) (R 0))))))
private def s85 := stateFrom [416,336,146,76,42,25,7] 884
private def t85 := (P 6 0x284008a0802260008920022420088a002 (B (P 1 657432 (C 0x38333334144851ca7bb7122229708166504b0693127c45a6ac438075913489b251a729c07b5a8762baccbac99)) (P 1 657432 (B (C 0xbbbbbbb33339419a1c8c60064a2578a2c2a407631b98037b2516a89b349c576a10419c5691c2c853604870) (P 1 659480 (B (C 0x8ccccc588983b52012b5702336a798467841bc6935a27a679c05b412c931276b053ab024915ac21085b1340) (B (C 0xc9999987124ccb44461a162b8ab85a04c91736b583b926c8150792c4a5718b62370a1403037157c6204) (C 0xbbbb11c1995a35ca9ca9863240856ab71c2437b19a24586c0b19a64c25a631874c239588257c74b367))))))))
private def s86 := stateFrom [388,336,146,76,42,25,7] 884
private def t86 := (P 6 0x284008a0802260008920022420088a002 (B (C 0x999999215a500b06213233376c18ca5c483c4b81a6072985024971cb695061473a231a6b0c628737ba7bb542) (P 3 0x13000348400d20803 (B (C 0xb7555557b4c81673677791611a308b03c5a327b6194c8089a134cb725b8379124614a60295a8c920a942cb6) (B (C 0xa97aaaa86022227447775981b6c1b9b457a03c28118a03547cb6a82475630c59c10633978943650b4a0) (B (C 0x2b0000b745372573b775823b961b90632ca9b547897318c2a6540423781ca5458c61a6c00a8924c4315) (P 1 1576963 (C 0x2aaaaaaa25bb201715035559c704627356019c73248a87a42361c9bab105479c3489c13b560968b65c814b298))))))))
private def s87 := stateFrom [146,76,42,25,7] 868
private def t87 := (B (R 0) (P 4 0x2c000ca10032a000ca0803 (B (R 1) (P 1 565250 (P 12 0x380008d0002310008c2002302008b00022a0008a10022820089800224800890802 (B (P 8 0x4c00092800248400920802460009120024420090a002 (C 0x8898888b5bbb6b4a44491275281490b73c5a6274135c9a6b8b459706c33a165b0c08a3179a627621c4c00)) (B (P 7 0x12800248400920802460009120024420090a002 (C 0x33c633354c5055aaaaa4c9574aa2537c61840b97165bc423035a4c6b18798201b4b97206818c020b263918)) (R 2))))))))
private def s88 := stateFrom [322,146,76,42,25,7] 900
private def t88 := (B (P 3 0x18201850216142058 (B (C 0x3c330255908b278c8b909a6400b966a5c47123b894815973ac2b3528bc1960a7412a48736317214a5c8) (P 3 0x1120014420050a001 (C 0x4014444612666077703911cb5978bc3918457a6056ca1984203467013ab89bac792535208a42cb6b2a380)))) (B (P 2 5506518491224 (C 0x19a99995b111125352acb34a77b2c6046263c9b84a5108c9b716305a9152ba037c705b428a038261487583974c)) (B (P 4 0x681654405850216142058 (C 0xc91c5cc333333944b91b929207510a5650a1c37869427362c80ba91c34891a26b20475b87ab984581047acb66)) (P 5 0x1500585801614405850216142058 (B (C 0x1b41111242c50b806336bbbc30645b907831c52b64aa364719c5821203b48c955c6a207017a82a37c8a97948) (P 4 0x460005120014420050a001 (C 0x6606666662222225c5559048c4baccb480257a39132516ab87096250981a74a91853cb73b49108c74b73a1039)))))))
private def s89 := stateFrom [322,146,76,42,25,7] 884
private def t89 := (P 5 0xa0802260008920022420088a002 (B (P 1 657432 (B (C 0x4344199999963ca213330abb276ab8582b6c794a35187930c8156a4496238c051ba07c502176412a70cb54) (P 1 794648 (B (C 0x8889c662666045cb3baba115405c1763c7ba8405326114095732ba88603b24a9c1702ab4c9352a57198927) (P 10 0x48200518001448005108014280041a05a5401614405850216142058 (C 0xaaacaaa45333344464295b77609140b36a85c283b5a710c46a34b29c607719685b95812cc320881c104)))))) (P 2 2757470814296 (B (B (C 0x60511444497072a5600054a28b0a808c214b35769b4a8c963157147605c932239b757c63369ca1b8c52) (B (C 0x162883677b133b61b60643ab89554b5a9608c124793ca7285614873162c0abc9b708a012270c4395c14) (B (C 0x43aaa5300053c13413632462b0c81586940cb3a7290a267c4318a0543276b12b59c6487ba9c7879a155) (C 0x5bbbbbbc82555480a42a88871492c6935694b13c82a792b76ca4081b50482371a08a467cc137a659127035601)))) (R 0)))))
private def s90 := stateFrom [392,322,146,76,42,25,7] 884
private def t90 := (P 5 0xa0802260008920022420088a002 (B (P 1 1181699 (B (C 0x969326002c626286a4cc56031baab17580439ca6bb07352c48a9905c681432c4871531497817b9a7) (P 3 0x1408585081609205d (C 0xbbbbb7403a848749444310861925c415837960cab6a9c5017283b0894523c716839427b6a02a136a5c7)))) (P 9 0x15005860800d408585081614085c4c000d2800348200d18058 (C 0x88a8288881b9b717c10a11c9579632a851794acb36263059b4c2718b7a10394c64c725b0935c4b206583640a))))
private def s91 := stateFrom [146,76,42,25,7] 867
private def t91 := (B (P 1 657411 (B (R 0) (P 1 659459 (B (R 1) (P 6 0x284008a0802260008920022420088a002 (B (P 3 0xa1018340060a0818 (B (C 0xa155590429aaaaa8c02b1023b6793837b25ca6941621b05397c459a801427cc486b56c8a470381684bc) (B (C 0x610712502244474c957976cb39ba44b8902ca7153ac3b6109528124c5807396329b168a7835ca752804) (B (C 0x1cc24bbb2417611240343ca9887a6c87a3b120549a905381276bcb190563240b5389c153c74a2066254) (C 0x4004040575555999993a71a11bc602b8698c0653a1b24b52304c7a18059372c16aba937821ca693c28477158b3))))) (R 2))))))) (R 3))
private def s92 := stateFrom [292,146,76,42,25,7] 903
private def t92 := (B (C 0xa8a888811a1114bb9466949cac5c423a073150482c369a7276c8ab509381b64c0379c2941b620895b576ab7c5105) (B (C 0x2527222099990a0005555ca371ba44c014bc39a6582ba534627c192905ac436898173b0726831856b7bc6038) (B (C 0x733333328b2061777888011b94015ca4923076cb5185c13926807b32781bca408b40965947566ba4c5ac29a2) (B (P 1 1089537 (C 0x9a59998253388c842222a458b476137c9b65420a11842b796a0c9382a5cb64073624ba0bc759316c31a10c)) (B (C 0x107707015bba1861155558a98c4a36493c8ab205716462780a15c30b15896c2a59b83a29c3072c04b3764192) (B (C 0x999993815030121b1244428527c807a072b89364c15c147568b39a901425a63845b607c6c289ca5b303b61ba) (B (C 0xb22222739999b64671b8bc1c367a5ba5a6c290318b4032168ab74c296b1c4587498c01530568c389057024a1) (P 4 0x482005180014420050a001 (C 0x5000000a222225aaaa557634cc7c8a960245b3142b386a719502a596137bc1637b4894316589b8271ba48c9)))))))))
private def s93 := stateFrom [292,146,76,42,25,7] 900
private def t93 := (B (B (C 0x8333398999666688882452b1aa7418ab4239c70650a312b76c59396845c1b75c097cb6207583014c2a4) (P 2 3848694669407 (B (C 0x6a646bbbb910193349205241cca32581c27496b3acb46891a0736b130a75497095857081a847b6052c8) (P 1 1089537 (C 0xb9bbbbc656666818c57551c9481335ca394068b52131896a57240b68517240c490a6782a0c17b70a42c392c))))) (B (B (C 0x467aa5455398884999bc6736c293120967314a58b1c7468093b5a584b6723c082b5a8cb0b1065a12701) (P 1 1312863 (B (C 0x277738101128582222030a5b669a4c467185a3b09a529078134b718260c593b9180ba3c6374cc45714c) (B (C 0x72264b00001ab17771948c3b445ca4c893b056a1250c793b862a20b798a3643195b827366509ac85681) (B (C 0xaa1ab428c4736472775b256940086a071c3695b28925b014c763a8675231cbc034997b3a51a2ab813c8) (P 1 1089537 (C 0x40999194474420b660050827562c579a562c43718b3c057b61824946087bc528623b1a931abca8311b98a34))))))) (R 0)))
private def s94 := stateFrom [292,146,76,42,25,7] 896
private def t94 := (B (P 1 917601 (B (C 0x888832a0002c17a57a74b67b253b659ac6345807219a958b420a61380c2ba1457b2c4131967c08493c614c) (B (C 0x555350bbbbca2226ac1c67664873ca9487c4615a0b93403b2691c5a5b2a16983c6218b0872195891407300) (P 4 0x380188a1062282188a8062 (C 0x7c7777a4344443cccc333989061025a44052816c93a7629a7385b1074c319b52819638ba06b8c5b7612a892b0))))) (P 1 1245281 (B (B (C 0xb5501422941114404aba2978cc989c702531a4868163250b74a5214ba6397c234aba735760596b380b) (B (C 0x990491a015a2bba0a822016c24462c7560418ab936397b815a0491ba204c351bc8a8cb37359c7568307) (B (C 0x6322ca111c63ac66867c975b344583b05891a2c645762bac910821a637408c49ba1b2390701950ca829) (B (C 0x50c549b884b094bb5b3073542c182ca372460b91819568a43072c89b036724671ba30a6ca571c197896) (B (C 0x7702c166241111b8b4338a95c403a1948b362a7c0a538940b672761b3805249b81c5c79b0c262567a81) (P 1 1089537 (C 0x399949c102222014c05007768c33570ab982416c536285c3ba47992107548bc3a8601567cba4b29a6481ab0))))))) (R 0))))
private def s95 := stateFrom [292,146,76,42,25,7] 884
private def t95 := (P 2 2482500050946 (B (P 6 0x380060a10182a0060a0818310060c0818 (B (C 0x2229301866100001131c5739ac2650bc49572861a7896c4b13522601a5493ca0b14378cb4578bb98684) (P 2 6614351087711 (B (C 0x66669b433cabbbb24a9c4519cc835c5a9376b20488062b79431a63ba24017c487b21a72080597160342) (P 2 4569851101208 (C 0x96aaaaa6c9999c6666ccb11c523073542039a6c1872c8469a701ba96c8705311508b74a52b437b12848b204)))))) (B (P 3 0xe00661c019470064 (C 0x791111177b777a99998b855b500063b52248c261349a05b6b90174c3a217985b243005386ac3ca841a648c069ca7)) (P 1 591957 (B (P 1 788577 (B (C 0xccc6000006ab86aaa569a89b2134215812c3b465a703b4c70a6195c08a597426a7439157b832b9796c388) (P 1 802915 (B (C 0x799995777776a8a66424c4ac35cb1130506b7a398421319487b6a0297a62c18b44258c5280a6c32b950a80) (C 0x7777770b000088888ba9536355a2163b427c491603ab85182a09c453b708b5426a953cb196678c1a529c414ca39))))) (R 0))))))
private def s96 := stateFrom [292,146,76,42,25,7] 875
private def t96 := (B (P 2 2482500050946 (B (C 0xb06664ccc483b88a3c1992aa3b728b74a275390c8416968b132450706c3175ab4c9a38529a21a165654c91) (B (C 0xaa549aa43b3cccc54b550888bbb4a02210798c75a6b431070263ac185ba3c15460b28b2196395c64791869397) (P 1 591957 (B (P 1 788577 (C 0x25222281118436c0a84464475553ac90ab367a02c35b489913a482705b21c04b36a845b0c67c6959871172768)) (B (C 0x44444448323aaa7807b71999c8bb82153012465a9b3c02719172386bc5043a058c1279b0736a56bcc865ac6b97) (B (C 0x32808883394c775055c401663209a2b936a85719b420b508694ca718375c0a19462714cb75ca316a81cb65) (B (C 0x1bb4bbb47019735453994333572c1168072cab6350948a925c164b80b1c594786332876a5b90c2a6709aa4c) (B (C 0x63666669999c8c153754548018bc77259b7a183c640221c468a705369c31508a7b9a42c013859ab0b4a243) (B (C 0x5555555bbbb93622c6404744a13a7881ba702c45916388135b96c0725ba20493c6487296a069c0243a0917c) (B (C 0xcccc7ca9706225633395960b17ab2a8541072c39b46c85319027c123697b05391b48a6580a492a48845) (C 0xaaaaaaaaa666204437577505435c820b19a8971c40563bc0862b79314a647051b9352b6c37814b02c7858146399)))))))))))) (R 0))
private def s97 := stateFrom [289,146,76,42,25,7] 892
private def t97 := (P 1 1181702 (B (P 1 1181699 (B (C 0x411a1494444cc68799735332b50002b40651b2c897a25638b9a71c14c97563a8389c7218caba975463a61) (P 1 1183747 (B (C 0xb7797bbabbb1511000a6c12c493a8534c8a36470291b406951783a27b102a5c931625879408c2c0ac76b65) (P 1 1181800 (C 0xa30000b22272aaa7accc37788849b111b0123c9486ba5916248a7c3b02ac345768849c657b5c4a905396673025)))))) (P 5 0x13000348400d2800348200d28006 (B (C 0xa434444aa3baa5cc7030758877572a31bc839c014728b656b129a457c84ac05328177260591429b686930bc56190) (P 9 0x1180014480050a00168000d6000660800d8100350801940806 (C 0x8a8828888373333aaa5a777720941bc6ba83295041b04913876a583a70415c917642c9530952c62c6b45b0c61a))))))
private def s98 := stateFrom [289,146,76,42,25,7] 884
private def t98 := (P 3 0x1120034280188a002 (B (P 2 1924569432164 (B (C 0x166a011511139a92737274898b25ccc5b8c2a54130697bc72931a5646193274a0884397605b3287406baa08) (P 2 1924587077736 (B (C 0xccacc87333888085a74441ca9994b892abc71354019c7035426bc3875a20b65067841065316a26b22b8) (B (C 0x9b7675545209999032b66c01a43180a49b7c231651ca3479528b7590bc4628a520316cb0c268783ba47) (B (C 0xb9bb736667a5aaa3972449308c82091c2b47a508684a6b15273cb6a359c470a8136cb451197246052c1) (C 0x577000bbbb2b35555483728129a48919837ca0642ba4602b5c3870b534812c612ca3b695c47a618ca017369))))))) (R 0)))
private def s99 := stateFrom [146,76,42,25,7] 860
private def t99 := (B (P 5 0x7005d1c019c7006214216038062 (R 0)) (P 2 2508655763459 (B (P 2 3307494574083 (B (R 1) (B (P 5 0xa0802260008920022420088a002 (B (C 0x53556554a4b3133cbc6b4222b7987302788b70364258c918c04173956a5a32c9160b2ba4719169c5ca096014b) (P 2 2757470814296 (B (C 0x88888370101a57ca72cc05994b736b315b2a490c681346cb21307a8819ac2563794b5ac074260c261545a9) (P 1 622683 (B (C 0xba566664bbbc28a48a282c2c743150351019ab6c873253497c6b8a526bc0a49278c352087608149ab799701) (P 2 5506518491224 (C 0x110011111b33358840b4baca8c0549279c752a13064989450a13728b1385cb2a64c7628ab39406a3bc68c26577)))))))) (R 2)))) (R 3))))
private def s100 := stateFrom [276,146,76,42,25,7] 890
private def t100 := (P 4 0x46014d1205344214d12003 (B (P 6 0x51014d4205350214d210034a000d20803 (B (C 0x900a5b8885b9cc75ab1a956b1a84241906c8a73b356a09c74b108c5b7962a623c7c317227386943210) (P 1 1116161 (C 0x224226278888877175bbb03095a3112c5ba946381790384bac571287b04136acb879a365a094094c5c2626c)))) (P 4 0x4c000d210034a000d20803 (B (P 3 0x18100350814d40853 (C 0xa5aaaa4118111597900045556682c39896b2c5a40873b372a46508ca1905237c4c61729003845bb64a97b2c17)) (P 2 5532267317331 (P 12 0x502005300014a000521001482005180014480051080168000d5005358014d81003 (C 0x7aaaaaaaa677777b5662b90c57c9a152348b60b29864c315a76b82193440236518c31b80945278c963041)))))))
private def s101 := stateFrom [276,146,76,42,25,7] 888
private def t101 := (B (P 5 0x7005b1c01847005414215510853 (B (C 0x719117cc77c62248888646256ba193b36a895b243c073a8149750c21c286095b46c420ba10450c8a725953) (P 2 1924595255316 (B (C 0x959690500a7b77755553acb23a148acb9316458701025b86c943907538426aca7124c7362b1689084c1) (B (C 0x242405a510332338880a0216907b6173cba524098c98a246053b4538a9b610157ca423b9798c61b54c7) (B (C 0xa022247914ac9c8aaa877938648438675b29c4a303962c0b175a24ca7095b8b156c02c1b15706397561) (P 1 1116161 (B (C 0xa653aab8bbb6661553710854c32965a7b81404bc7150a862ab65970110723c828347939ca4249c6) (P 1 1116266 (C 0x8b88888b377774abbba443920c150546871a3cb29c43587621a87b4a2160c2913a60039ca526571cb9604)))))))))) (R 0))
private def s102 := stateFrom [146,76,42,25,7] 858
private def t102 := (B (P 4 0x28400ca80031c001860806 (B (P 3 0x1120034280188a002 (B (P 1 458852 (C 0x66666663983a9bba0c070baca8827b315797432c61a05982015b98ca4363bca09851a824517b4c03240428c79)) (P 1 1181702 (B (C 0xaaaaa1a37836bbb6156999894444628c502bac6b7418320925198b067c3a3b0647915942037cc584c1083a7751) (P 5 0x13000348400d2800348200d28006 (C 0xccccccccc3323762700005b878085a47119c15a863204b9ab504269178c370b86294843971a264b06a53b8ba2569)))))) (R 0))) (R 1))
private def s103 := stateFrom [336,224,146,76,42,25,7] 869
private def t103 := (P 1 657411 (B (P 5 0xa0802260008920022420088a002 (C 0x7ccccccc0b6602290bb017477bb15987058aa85c4b670923569741230bcc623b4a1907b293481a253118a6a346)) (P 8 0x282060a10022820089800224800890802228008a1003 (B (C 0x1111113505555c3a300067772c98bb2c479cb8652410ab9a05c8632115c40726a878a506b963842a697394a) (P 1 659480 (B (C 0xaaa4aaa1866b031bc88c32b31679339b7261a85c420a58b74916a6158473bcc26157942c050b940045c) (B (C 0xcc9ccbc061110b04a9ba79528613a851c3b42907620579c1b634c104973b8a45786238674ba5207038a) (B (C 0x7772775bbb951aacc005269355984546a23cb09878976b4321a07b1c02639530ac8b106c234c8141827) (B (C 0x15150552bb63202a344401c063c1a1c35a768924b74c908b35261b2a498063b826c9749870578b973aa) (B (C 0x38888856b466343c5245a27190b3cb9482a6c0531120768543ac86307ab4c5a1967b09215a5c874209b) (C 0x44444441499999b5a5c0222a2610386558063a172cb96310b89c74a495c237a10729b6a85cca803bb1778c53b)))))))))))
private def s104 := stateFrom [322,224,146,76,42,25,7] 897
private def t104 := (P 1 657432 (B (C 0x22c222211111130808c7893954a65c47754a08b26739c6142c370ba9215ac839b0960b485ab3c68b6935a70) (B (C 0xbbbbbbb1111110353ccca7089745968ccc2159407b3a8942b1a87605b176c580437a30526463a892a20942a) (B (C 0x444a42450602555b93332612776ab683725c9ba0479438b0a15c405b36c219017a68c9183c8bac25984) (B (C 0x861bbbb449425529293136a281acaba289350174c70365c29184b45619c302847c3590b5677b3706084) (B (C 0x3ccc63161839a38b67c2b1a12987a64035cbc9348a25670c17a85643561b7844572089a599421) (B (C 0xbb3bbb073252777183305461082a48ca16740523b47b35a2910cb27839a56059c862106c894ca13795a) (B (C 0x9919c99616c64c2851c014c870a244a27b05619c33601cb72a58964801bc757b5083a8a53b352319672) (B (C 0x4444147852aa0075958712693a2733c294b68a715b06ca1279544a068521378a956bcb0c41b58c93c0b) (C 0x1111211118988786cca02307534b9537450368bc2a953c48b1296a18ca3267b0ba76098c4295a4670b42ca76))))))))))
private def s105 := stateFrom [224,146,76,42,25,7] 867
private def t105 := (B (R 0) (P 1 657411 (P 12 0x310008c2002302008a8002284008a0802260008920022420088a00228400ca8003 (B (C 0x9991729aaaaaab6664880002c9513b46ca01547392b357028bc4a19a680472b5c0318b656c8231487c736725) (B (C 0x4555355488888c47c699bab60a6220ab0653ac71984289a713c4565849b6371c9c70b126b210375b84319a3c) (B (C 0x6666696777537c3bb44200053128c52b13489a20765856234ac10767b4053a920c17b8410b89aca49b1a3c89) (P 2 6631443664899 (B (C 0x11112a14c0cccc523088623042ba7957b38c2a506199cab41835061c586072a30648b97473916b68ab35c709) (B (C 0x94997b9558c55511182a44a76380a7603a1cb265897684b531a9c2951248c70a01523bc392ba70428c340cbb) (P 4 0x44800910802428009a0003 (C 0xaaaaaaaa000000048996c6352617b654a197bc283b1c57489320a0962187c46328c5b972359781b46c5483c14)))))))))))
private def s106 := stateFrom [321,224,146,76,42,25,7] 897
private def t106 := (B (B (C 0x46492c6ccca7050760431692a07c8a5314629b7b5049a183624ca3609751c38b28924b51b858ba) (B (C 0xa57550934c08ac7918bc86235411bc27406a539628b7c59403540a9728c106b396b37a1a9142a0) (C 0x90b11119969993a006a26b773a52b7c698a5130467cb7514a82cb6019c0263a4574b38c223840a0898c415))) (B (C 0x4482444000000c37b7831599928655266c50148963b7a6a2194b7385409b87c1a39cb2137853b7caba1ca14) (B (C 0x64844445555959a3c89836cb609a17273107ab5428c362a84bc06593451c8379ba6901b2503c4218ca8b716) (B (C 0xb4444a4b6c71babc80a0c61c235a9b280491a537c9c36087a51241b80c7a531732605265840786bb978) (B (C 0x8c3cccc879778105a33058249b2b432b69784a05169271a85b04c78435b1a0605a127ac9013c5631697) (B (C 0x9999a93333a0608ac71c846b75c86439c28ba0175c7802a149393081c26ab47b2156b41209a26407a5) (B (C 0xb333383b4222a196c61467b5038a137a951024b6c57624ba189032bc46a1890296c45c78507465bca29) (C 0x484444044b1bbbb9cc6361107785c21a957c048ba1326a1c6b2934074bc316905278532a69b2538a6053c78907))))))))
private def s107 := stateFrom [321,224,146,76,42,25,7] 871
private def t107 := (P 1 598133 (B (P 4 0x260008920022420088a002 (B (C 0x66c6666115158b0ccaa28193582c4077930cb157a4627542a68cb01618bc0952483a4b19329b0a397ba) (P 3 0x908704841d090873 (C 0x111131b114446b9a68b8a70003652c0b3154c8962b7a00ca453b8972142c8a7b690a8739625258957749ca1)))) (P 4 0x260008920022420088a002 (B (P 5 0x380720681c8308710e01c4c4018 (C 0x411a151404444333aa90a2328c52975b4809b321a7c67ca51b39602143c0a692b2638759c87b1680a06c4b)) (B (P 1 794648 (B (C 0xa1451aaaaaa3c570b6378756b186c9c261704b85938b90754132a1a3907465c837025c204b24392b8) (P 1 395363 (C 0x11111144446499927675030ab0bac6b58936174502bc8b2c57016483149a75862c0c357948927ab32a3c823)))) (R 0))))))
private def s108 := stateFrom [292,224,146,76,42,25,7] 895
private def t108 := (B (C 0xb3333332bbbb120267479797a444860aa968ba605312874980461a5729c3b264950c7742c51a8c39511cb20c51) (B (C 0x322222203033355cccabab69b084678c1b9c8a13407656452073c19a235cba1487b70598a4a6712b995416b) (B (C 0x1aa1aa4221222c45557479177798140b56295a78c3b16003b178a9c46a2c56738b4792c08b80463c5a6c1932) (B (C 0xb225222bbabbb7ca00aca311698514900149856302ca79c5a8627b342b108a376c137548a2479c683c75b13) (B (C 0x777707736866031a5a224051bb4a4ab67c19045389cb52617843763a240c51835921a208c9a96c893c6) (B (C 0xbbbbbcba945a6629924348ca31016a87b31c02956103875692b4ba69340c7254238a1c8250479ac5875) (B (C 0x888888842426556926060c2a41c7153082a17b96416c072a9b438459b0ca769b4c25aa3b9073b501396) (B (C 0x4222228b3bb8448338770568ac1ca2cb6750918a46910ca8574b2ba3759018675c30154790392b69431) (B (C 0x864668833230550470409271c62812a56c3708b4913c76ab90548357b429c0b9207ac9a4b5a4189ac31) (C 0x3c233333376666677b12b14140c8950b8a093467b2c1570639b4ca2367241089b4ca5916b88c251a2a9875a74))))))))))
private def s109 := stateFrom [336,292,224,146,76,42,25,7] 869
private def t109 := (B (C 0x888888b88547240993323596a6b12ca6107a8a49bc20673517c92b506a3867093524c2c9a13b061b455b47c) (P 3 0x908022280081a070 (B (C 0x727577788b8220b006aaa9bbbc6546991c28790368b51a2c146c59b308a78243ac6b0abc531950417433621) (B (C 0xca999a97ccc7a76854bbb8a81a534323c0481a65397b379581a06249c71b82465b20681504166c90c2b) (P 1 591970 (B (C 0xa62282274447965c59c5c10a343b0c041b97528a33b0128a647924761c89b5a397c15298656186b0) (P 1 591990 (B (C 0x2bbbbb7656617aa0702248c258a4aac08b623751984c9362b701b64a3051972596c83093b3c70159) (C 0xccccccccc0000348662a15aa12b8597385b291a076834982a46017b3c03621745aa53b6904764712b81945a)))))))))
private def s110 := stateFrom [224,146,76,42,25,7] 862
private def t110 := (P 1 598019 (B (R 0) (B (P 8 0x2820089800224800890802228008290700e01bca0803 (B (P 1 657432 (B (C 0x2b1229b9999acc54c8bca578b13767c381257b609473569124a0829a045186ca9540804c630b1a263) (P 1 794648 (B (C 0x41c21477c2c4aa099081a52b98326b0315a8c475a18c490b36174390c2ba06975685ba7154c326) (P 1 598126 (B (C 0x40b85419b16b337739cb94ac62c427310b6a859ca75b618320514a796b83901368502a20788a25) (C 0x3111111333338969856a6575482b49a6481ab2970c3c028391ab471390a2b67845bc926c706ab072c5c08))))))) (R 1))) (R 2))))
private def s111 := stateFrom [289,224,146,76,42,25,7] 890
private def t111 := (P 1 1122307 (B (B (C 0x33694cccc2c776062200583159b41a812a6405b379acb179420353c7056824b0879b8916754282acb) (C 0x6333333777777bbb45488c584681c2a96096c7328ba1045a1b0c72598437b19408526ca082b12594a45ab01c6)) (B (P 3 3496782190410336259 (C 0x1118241777747aaa6364633332958428b45a2693bc7100968c7a1b3517a3b6249c35c86079acb500cb54091)) (B (C 0x6666666a44444c3c5173ba32378b7ab91200b84796a350c291c57468a2364c57b23013bc7295ab9158084a881c) (P 3 0x1210034a000d20803 (B (C 0x5555657cb399c8c007383b87aa9019a45786b10c328a4cb1573659c01368470329bca6b742312421c46) (B (C 0x97969908a6a4588772616bc830c75b3c9a8510764c82760549a19a87b65142b43a120103bc2469154a2) (P 2 6631443664899 (B (C 0xc833333c16b65cc474122580196a940b52a37c916a7218c596b03bc4815279a56204130478b87c2bb4a) (P 2 4569851101187 (C 0x111b12111aaaaaa666ccc90205bb24647250a38c9b5ab73c218491a6c3920780c6b89435857c36493487675)))))))))))
private def s112 := stateFrom [289,224,146,76,42,25,7] 864
private def t112 := (P 1 395270 (B (B (C 0x8848c888819a544733337150c62790c692b006a54718b92329738415ba689a47013b53b06c72516c2c1aa54) (P 3 0x10a006228008a1003 (B (C 0xb4bbabb67964a4130a233322806c5a89c1477850b931642a2ca35680b49b6410c7a5332691085c981707256) (B (C 0xc03337306662004a77ac4ca4540b96951c5b319208a76967b348512a3608a1274bca52948812b73cab8c) (P 1 1181702 (C 0xccccccccc90b3999567bb64447357362212ac2974036b8a1428a35916b0c09578ab1645b81730a651380b980a5)))))) (P 3 9943985927578353667 (B (P 3 9946060422895706196 (B (C 0x5bcbb58555544caacc072423896361896ab1240c875231b578a604b54a9c17304076998a23c0a4172b) (P 1 329847 (C 0x20a77770333531008aa88222221b0c454b241ac7609358b3970c14a85730a9815c6284569cb1c876a636b9a9)))) (R 0)))))
private def s113 := stateFrom [276,224,146,76,42,25,7] 890
private def t113 := (P 1 1122307 (B (C 0x5a5555544444426183bcb8071aa8691c73c104c9b3a872593b5684c0725468b72c311a02b968267a93b09012a) (B (P 2 962547812355 (C 0x16666608111158884539392994cb522b0342ba5081c396bac79053182618c34a9759c784503627b40a1a7c4a)) (B (P 1 1181699 (B (C 0xbbbb933337c5979aaa122250641c857306a2b47c981845a102769bb362a4517928ac306194c84a8927) (P 1 1183747 (C 0xabbbbbbaacaa377325883200001243c991b96740238c5a685041ac279ba75841023027943c1bc684568675a6)))) (P 3 0x1210034a000d20803 (B (C 0x40500051911744499acca1b87a363a82b069453c76c8b14325095149c23b7a78b19a6c40a26985bc726) (B (C 0xccc1cac7678b00096655b73a2b8c2c2703b6a198536495287b0ac706518a4b5094b381a359462731014) (P 1 1576963 (B (C 0xaaa5aa17ccc87772226b85b39053923ba84051c690c5931786baac72b6549827860416b21441318642c) (C 0xcc9cccccc554554aaa990114777b248b3273b4c6018a9ba863957041c5a91286307180462b521a906093a62758))))))))))
private def s114 := stateFrom [276,224,146,76,42,25,7] 858
private def t114 := (P 5 0xa100328200c5205314214c52006 (B (P 1 335957 (B (C 0x4444433313399982a7ac521c5ba750699576cb48021a6820c1b73a44392ca1b80cb310a7985b2686127) (C 0x67000009666669998885444828514abbcc34c9b018736521ba6209587c06985a243b47a185c35172012a39727))) (B (P 2 1383336321108 (B (C 0xc9999ccc07b3336b8b2222841c470a46395087421bac64b56072ac389c318a026b281a719367a5b48550) (B (C 0x595570010006b99a3a8443187c46c26c1b730492588375c9ab02450b923647a460ab9812ac31b157b) (P 1 329847 (B (C 0xa6424ccc21a5566689215b34a3ba059671234c83c5b12086974c56b8271910978786409805a37a) (C 0x616666c030002111353acbbbb743cc952375c68b92a40409a782561b6013ab985cb3487a9714a8284502a16)))))) (R 0))))
private def s115 := stateFrom [224,146,76,42,25,7] 856
private def t115 := (B (R 0) (B (R 1) (B (P 2 1383348797538 (B (R 2) (P 4 0x2420088a0020681c0a8067 (B (P 4 0x2a0060a0818310060c0818 (C 0xaaaaa8a3c3b33446cc66202222c5913b984c139572a6b405b7243601a8a34c0279862c15697051b6487180bc0)) (B (C 0xba22922554555aa3814348bbb8c86c37b14ac302681459b61c49537b0225a8049713b8750c667a239190ca9a0) (B (P 2 962547196017 (C 0xa885888aaaaaa22203b3045b93b104797187c61b529a30901bca463258a26b0c1434325769023b8c5c687649)) (R 3))))))) (R 4))))
private def s116 := stateFrom [76,42,25,7] 835
private def t116 := (P 3 5332826163025055748 (B (P 8 0x14814c50853148000508001280004900014801050804 (B (B (P 6 0x284008a08022480089080222800889002 (B (B (C 0xcc25c0111aa5b90958834b7c367466702c8149b5a4b587c139a2c1ab086539a9271b4391022086a0) (C 0x7255755967b223bbc1134c7c442b7ac08318ba74520c93a9257683b04592c1463b0c4a80164153196a898a96)) (B (C 0x778b7678999246822886323350a1c5a11a9b36072c84c049358ba7679528346013a2b54c1c0608b9cb7324) (B (C 0x11111b144647cb577556bc82c29b839a28475a6c391ba3b16795804142750c6b38905726ca054032803a7a) (P 2 1383340744782 (C 0xccccccccc44440865aaa11655601803523bc248ab0917659ba46817302c40a17b65363758a21972091897924b6ab)))))) (R 0)) (R 1))) (R 2)))
private def s117 := stateFrom [112,76,42,25,7] 873
private def t117 := (P 11 0xc1002302008a1002282008920022420088a002224008d0004320018c107a (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (P 2 4569854676994 (C 0x4b665664cccc1c000030a1aba83428898c0635a142b237bc1480a56c04b9731a921a57063b5a9257291c4b76975)) (P 8 0x50400940802484009208024480091080242800909002 (C 0x711111111a777776700000a3b4a0ba1732865c4c325946a87b1708549362b468c5209ac358940b92c63825c6b9)))))
private def s118 := stateFrom [385,112,76,42,25,7] 899
private def t118 := (P 1 1314820 (B (P 3 1874787206486560768 (B (C 0x65110b5b3a89538cc305a485a11481426c5ab907379ca0b438651b8c9523a063cba47029726b0397692) (C 0x3bb6bbbca3333506055c1a12168c292a3825964cba104cb782a6901b30ca67129105489776094838bc4a47357))) (B (P 3 0x14400050800141000 (C 0x5ccc1cc5555552974b22191b02630a886937a564cb281843cb6017a5c5429a61b00328b9a9b74c11a703743794)) (B (P 3 0x14400050800141000 (C 0xa1c1111aaaaaa2c999573435b2c620957a64713c8520b0593614c7b21a978cb3540b23689c61483208464850b7)) (P 1 1376260 (P 12 0x484005208014480051080142800509001580001500005200014400050800141000 (C 0x33343333aa4aaa59555591407b0123ac5986747b564832c1a3a5294b86c0861a97c59c261810c742b826b0)))))))
private def s119 := stateFrom [112,76,42,25,7] 869
private def t119 := (B (P 6 0x284008a08022480089080222800889002 (B (P 1 106525 (B (C 0x48782007b01119b44cc561b73a5a1135a46b9c728ab6795c24808014c79b62c90638429c23860b72653) (B (C 0xb6b639a74795205896a42089a3c402193bc0547a6ca580491367b759a2048378c211268b67a3154cbb1) (C 0xa1aaaa90030022526991c6555317b34b17ca36b40825b32089c45a6a029153648546789278b6c11a9c7c04c28)))) (R 0))) (P 2 3315732318214 (B (P 10 0x5041e8c2002304008c0802284008a08022480089080222800889002 (P 12 0x448005108014280050900158000150000520001420005040014080054001148020 (C 0x58545555511a11168888b962c74b99c3058a72b6476b1c5280a351862a039bc2041a9b7263748734ac03ac960))) (R 1))))
private def s120 := stateFrom [146,112,76,42,25,7] 874
private def t120 := (P 12 0x380008d0002310008c2002302008a1002282008920022420088a0023081e8c087a (B (C 0x2454444277b7772c222990c0b8a36504a3968b75c0187cb1920a364729cb6013ab51c684a8315603987c5149) (B (C 0x93a333694111114995986005a47b2c2374a1560829b21b0956a84731940bc586b7a80c530c7568a86721c439) (B (C 0x5855501b222221bbb4b073349016c7c2cb064917a856750983c1b452b73a94013849a6293764a81a82c5a06b) (B (P 1 1089538 (C 0xaa8aaaa5666666555517701b84c3076240c1a7b85330a8bc21794a6578b94c1b92c13598b421c4763220099)) (P 3 0x18207a6021e98107a (B (C 0x11c11a1656646622b438953c04cab575769c3810b2a0ba1468723c16285cb4a35408392c03281b0a96879977) (P 8 0x5100094200250200921002482009120024420090a002 (C 0xaa88aa88acccccccc7738624219283ab650472c685934ba08c703b1456b43150679592137046091bb1a59)))))))))
private def s121 := stateFrom [388,146,112,76,42,25,7] 884
private def t121 := (P 6 0x302008a1002282008920022420088a002 (B (C 0xcccccc16666967287752047440a90181b30b914a37528c328c91a76b4c6a72045984ba5861572a30095234b3) (P 1 788603 (B (C 0x2522222444418590a050cbbbbb457836372b45a9c067836374c180b9a249a573c10b81a6c96a9c0821c5196a) (B (C 0x79599996332345774858c64a1b2acba409321c785124876503c993745c20b83a168b0697510c6b52408) (B (C 0x66466661433c1595112079a85c20a9a75c2641308852a071cb3463514792b08910bc289b7c3b474ba38) (B (C 0xc11911705887063600559c297c7b654b9137ac06828c9601a34b1860593ab7c54023a423a18a5429834) (B (C 0x60666620cc3c88820077b9413ac1819c704b325a6a745c9602b86c807154323b59a4162b5a74ab2503b) (C 0x3b33333300000a19117a998b567b5252458763c12ba02a3c96b8015301796c84a57b4c619261498c8a4bc478a)))))))))
private def s122 := stateFrom [385,146,112,76,42,25,7] 884
private def t122 := (P 5 0xa1002282008920022420088a002 (B (C 0x4676666844344173c2a75a00001829bacb89562017acb4b2164c9703a6412753ac00a31c89892b7558473653) (B (P 1 565372 (C 0x1111111c88b8809300797252a5c293678947658c0a2b36c325ba7048183095b7a2260943bc540a9a4c746ab)) (B (C 0xcc3cccc000000a51aa19166a795843b2385841c27a9b3020b483c6917c05a97b16465317b2425a8997671a64) (B (C 0x95555559999392136b22cb2bb1803a7bc0ba645c03812903581ca2476597b281364b8247ca8a67014694361c) (B (C 0x22a42228bbb1836078a91b0596a46a539b0824c17c03542876912b08a461799b7c185c07a513c73a4c3) (B (C 0x95999a95413350c06b241c2583876c8023914a5b673b426a1905930641c2ab24c7b18a8c091b6a707ab) (C 0x33033373399999944a4221178c88540ba60964a237b508c86b1520c3a7394215a7cb850c21ab9751624cb781668c))))))))
private def s123 := stateFrom [292,146,112,76,42,25,7] 875
private def t123 := (P 3 0x90802228008c087d (B (C 0x17bbbbb666566777772842111292a24390002a473b1506c9053b86ca174b67c84592312a36c884ac9bac951558) (P 1 591957 (B (C 0x898888b0000079bb775c224243a1463136a84b17c9524c52a0967b880b79c2a15257b463a6179c3850c965) (B (C 0x833333388888c9b116cc5b9979b027ac0a82c67094b35aa01456bc2973816b7450c92415763b2a4595621486) (B (C 0x2cc6cc2414444335b11b588823c627290c0367421ba98813a60b7459c431a6957b85497bacba5079816a050) (B (B (C 0x2acb26061605b5397a0b98c7583047ba512638c8924b31a7c626507acb39604159741a13c24a49) (C 0x59255554188889a409002bbbba9364c989bc063a548176a238517c0b5849c2a370b73014671ac6352b12c27)) (B (C 0x18888743111153a357c56bbbb279404c280571b496ac39c4037251a6813c26ab75ba3096468a209bc785a15) (P 4 0x5081f54407d5401f56007d (C 0x222222222a444445aaaa8cc1070539bc520539618c4b739c10478b5624a879b16c0438a6c1bb7619856783a193))))))))))
private def s124 := stateFrom [292,146,112,76,42,25,7] 863
private def t124 := (P 2 1383348904034 (B (P 2 2482500050946 (B (C 0x11171116444a8936b30aa6669870c5525a0c8419b5236597c426b80314a68723cba6403b839cbb0972aa) (P 1 591957 (B (C 0xa7aaaca7555721709622294c381bc30c850ab47912641b658307a2a5279613cb2364b9848619546079) (B (C 0xa9aaaa944865c159b07c741268b90463218b0795ca70b9c43a812a425c0816b7135b862c53a730352) (C 0x66666666699998a0a83c51cbc494a3c21876b2ac71380591a5304879b269a8c74523c9450b37814205b02ab0b)))))) (B (P 2 2482500050946 (B (C 0x333334368667277958978c10c21ab1bab12937460581056c4793b2367058a49c78695a24c0a50c4896) (P 1 591957 (B (C 0x20000009a2a911788c57c593a68b6ba4305b92c86136842c5791002195cb67875a184914c33724c43) (C 0x33343333388857715005697776224c6a190b7ba64c80251921c0b3459a63870a691c5729450cb84a216c8a52bb))))) (R 0))))
private def s125 := stateFrom [289,146,112,76,42,25,7] 872
private def t125 := (B (P 5 0x8a05d4820191207a4280188a002 (B (C 0x535555599993473216ac4b8a4b13b84b02a68375c10b89562137c597346c18a1a276497c06c06027a) (P 2 5532430895226 (C 0x99999999928180300cc114430632a7bb53b5ac602871467c85401ba2980c35714a42bca680126371647385c)))) (P 5 0x1208064481e90a006228008c207a (B (C 0x9999999555555088b31bb68220836a27ac3254a7c601b96ac9850142795837acb412b48731361b700146c40c) (B (C 0x469999944444c3383c67173330c1a0225920ac1576b480c8a246537b94367b81ca378a2b11b509696b785c8) (B (C 0x88888816666567b4bc7440c77093b15a239548a7b012609b15c746a886b723a4c1706a3b432c15990ac4392) (P 6 0x54001944006508019408065081e94087a (C 0xc66666666c9cc5caaaaa1155249207843c2a71349b058b76851342a06ca1703584420b1983509a81bb95372ccb)))))))
private def s126 := stateFrom [146,112,76,42,25,7] 860
private def t126 := (B (R 0) (P 2 2371334250618 (B (R 1) (B (R 2) (B (P 9 0x14207a5021e8c2002302008a1002282008920022420088a002 (B (C 0x6599999778335a6c5c1a175ca401090bc31576284ba6703c85429765a8412c42837c19b24ab2896806b) (B (C 0x192212177774956594886a06b182c2b8076a594130b6ca39514717598ac634a5047368b359340b029cc) (B (C 0x832818839b77006c3c9961a68524a64c59187b0a2a9814b327c087039b165cb6207452c106a7539b344) (P 2 6606172983418 (C 0x11611111100000c67846657549347ca51a9835640c7b276cb39a45010867b953c403b82ac59a73b229b48a286)))))) (R 3))))))
private def s127 := stateFrom [276,146,112,76,42,25,7] 891
private def t127 := (P 2 4707633399891 (B (C 0x59555556616669444b92240740891a73a0768b53429c181953b6a724564920cab3420cb832c17ab083c876c) (B (C 0x6666661bbbbbb943a91883aaa534107c9260b41a935c82c8174352b096ba9823751a3c0947082c7554862c50) (B (P 1 1312851 (C 0x89888813733336a6691aacc67c1b0544a425c36109b82b1759683c08369ab5c01ca7306507b2a9821b4254)) (B (C 0x49bbbba55c555933a29ca42440c9637a167c04b28a9310398a5174c2b539c6812a4052867b76183c026187b) (B (C 0x5cccccc555555022246b6366b81a38399c8a76b9205133284a1076b9c527ba9146634807bc1240a0ba72074) (P 5 0x15005358014d4405350814d40853 (B (C 0x66606668b8753ccc173b50b25982ac956b087a1422405a1397b86813ba0475b71389cc413920697143a) (P 1 1116161 (C 0xc3ccccccc8b8888a3333b579b5241ac4835927610a9b521a30874c83b72106519706a542609427ab7403661))))))))))
private def s128 := stateFrom [276,146,112,76,42,25,7] 875
private def t128 := (P 1 852051 (B (P 1 335957 (B (C 0x2522b9599995030b41cac564031b7616934a587c2b804a7c9b3622905173abcc1483768a012bc8842) (B (C 0x355553b233377708b61a1a94c288bca2560198b4746983b01275537b21c6894970cc107a6a49062a) (B (C 0x1c519776666bb3492a22094c1543660459a8b32c78a904c2751b17b2ac5394280b7c308ba2a81857) (C 0x7cccccc7777779666614b1b3391a2380593842a1657b00a83642b15cc764258b1a31b9042a5c9629045b088))))) (B (P 2 1383337101395 (B (C 0xa4444919999667611003b35abc0852b3c2a7190486c9415362a7849618b7250387165076bc348c2ab) (B (C 0x122126666165359aa9b180c580494a1c02897ab365065c483729b265a3b47897c5380ba3c412b7731) (P 5 0xc087f3101fcd007f3801fd4087f (C 0x93999901811113c3336005568b2bc40416853a72c9b63217459ac9136c52a70b5c7a2878a402a906447b))))) (R 0))))
private def s129 := stateFrom [276,146,112,76,42,25,7] 874
private def t129 := (B (B (C 0xb787a778bbb8555483ca16a632681bc424b95012ca786302635189ca77b5862c341c639a01735994b00a9) (B (P 2 1383336321108 (C 0x55555554446c8cc779933291480c6261a74b60738c2a9118c2b0795a354c73a8029319ba0287b60b341ab)) (B (C 0x9c99b09221244445385417b6c81ac0a8a26597b013c63b2c457901924537b0185c681747a83b3696a5) (B (C 0x555555580aabbbcc4c46371027616c2226018394cab77c3940ba1585ab849123c41ba896709ba374983) (B (C 0x5a000005213828aab348854c3269ac8c67b1435a294bc3095a672058a672b9384719236b10917b718) (C 0x744444444bcc90509bba9777a8113086ca8373b06219ac588c42a6b39054c0b215a6971306952a52168b7c91b7)))))) (R 0))
private def s130 := stateFrom [276,146,112,76,42,25,7] 858
private def t130 := (P 4 0xc20505205314214c52006 (B (B (C 0x55b5555b9a4b777b32712096231c438a91863a07b4c5632c541a87b547b280ca31246c09790c61a980b) (B (P 1 1116243 (C 0x743444477705bbb8006cc696582ca09a8965281c7043a208cb45631747b31c9a80c26b1a945b35371926)) (P 4 0x4840512081444814d10853 (B (C 0xc999939b426106b6447cc715c0483b9a80c375216b56124ca7b03921b478036c524a107a9585aa238) (B (C 0xb9bbbab00a49637795228096a41375320649ba58c117908a542b6b0379c86a5236c148c1548ca327c) (P 2 5532267317331 (C 0x5555550553833b446b6164b2bc8a0675a621c079b48c719028a364534b192076c84b23a9198a023ca1779))))))) (R 0)))
private def s131 := stateFrom [164,146,112,76,42,25,7] 863
private def t131 := (B (P 3 0x9080222800890881 (C 0xbbbbb7bbb30000055514822222c966c798364c829458017c63a687049ab15cb0514c78a2269531ac03a14967a1235)) (P 11 0xe0002310008c0802284008a08022420088a002282200a100328200c90880 (B (C 0x6766b62100300071177c3b582b9aab4052871ac39a97865c31426017c3b9583c18452b49268c5c01344) (B (C 0x713033378888887721295715a6406869b5c7321a0a2013b76c9438719b45c28540cbac41a9259b60bc9) (B (C 0x33a33234cbbbcb544c778a6921069b168c4325079601798ac3523b45a90827b85c7412607a35a18b0c4) (P 5 0x1a00036022018408060800d81003 (C 0xccccccccc000000054774983b235769920b5a618473b6713254a80c0748316a982b5a971431a462958ba2618)))))))
private def s132 := stateFrom [276,164,146,112,76,42,25,7] 858
private def t132 := (B (P 3 5802926070210889734 (B (C 0xccccccc040410a132b4237ab6918013762859b40c2a7bc406389c4a1678b95281596b395a5473) (C 0x444444444c6ccaaa11353b8185702976b19479a2c65b0838029b1365ac4ca102539b385ac72b6768001532))) (P 5 0xa088028400ca080324220050853 (B (C 0x7777777cccccc25503951b80898369413201346b859a279c83a7b42517c534ab806b08614a95a2602ab14) (B (C 0x840000088882a44437cccc9831a2a54689a03b4c2761b210ca563490843615c27c73b9156597ba1b27b) (P 4 0x4822012100348200d10880 (B (C 0x6060610233332acbb85719c9b89a9b1780526c457c3491b286632b84a17c85a2c344750a1506a2) (B (C 0x3868888c9c1c930a469a7024162c7a85b90643220481b397658c39651ba0b749c51a305b627543) (P 3 0x18088061020181003 (C 0xcc9ccccc56aaaaa66639830251b7496b0587234a9c241bc903587ca691407383a86172b520784b591243)))))))))
private def s133 := stateFrom [164,146,112,76,42,25,7] 842
private def t133 := (B (B (B (C 0x55333535599c9b67777a20ab9815c48625a831c6b27040b824916c3759b678c24176014a92c0b413a) (C 0x1000000c0484444786111111b5756a89ca239919a064b7253c597c384620b047823abc618276b453a6c3b2575)) (P 6 0x28400890802228008a10032281e88a083 (C 0x5555a5555111111b1823c99999999c47ab630a5918bc406a7268a43b2071c51807a4c239742bc30667c432b02888))) (B (R 0) (B (B (C 0x6666666662222898ca1bcb114a9a538707c936378b92154a005732acb891628c5491b7b1a38c902a540504ba) (P 1 659459 (B (C 0x444444444000076c89ccc815776b39a2a81b419ac068b352b3691c5872a4038a925c6c270b1685752370691) (P 1 565250 (B (C 0xaaaaaaa000100855b2c44b4978c671321b60873492c5a3792a6c0184a0589214bc4956382c537b64b695) (B (C 0x33ac33377707744481999956a26c380c23216ca50b849684207a15cb3749a501b8964c7b0a1b825b5154) (P 2 4964995958787 (C 0xb19999999bbbbbb3332282622206761c0cac27c94153806ac849a31765b9b326845a02167a5304587a13708454)))))))) (R 1))))
private def s134 := stateFrom [112,76,42,25,7] 834
private def t134 := (B (P 1 198659 (B (R 0) (P 1 335994 (B (R 1) (B (P 1 395270 (B (P 4 0x4820188a07e4280188a002 (B (C 0xb29bbbbaaa520c22484c44016579865b360a81572c46371c50298aba0248c157419c0a79231b3836c3) (B (C 0x3777754c133cb2c201666b015845a91a08342cb6978b97345ac2673bc91605261ca284b270068a939) (C 0xbbbbbbbbb33319a7a192257aa53c5046448b5490c1a863246c1a509378b3a98c6210a3598c02107262c768771)))) (R 2))) (R 3)))))) (P 11 0x61000182000520001420004a000124000520041420104a02012408049004 (R 4)))
private def s135 := stateFrom [42,25,7] 819
private def t135 := (P 1 155681 (B (R 0) (P 9 0x320030e000c308030a800c260030a400c320210a801829006 (B (P 6 0x160000520001420004a00012400046000 (R 1)) (P 1 395274 (B (R 2) (P 9 0x5800014800050800128000490001180006800a18800c61003 (P 12 0x2c000ca200328400ca800329000ca08031c0000680001900006200018400060800 (R 3)))))))))
private def s136 := stateFrom [52,42,25,7] 881
private def t136 := (P 5 0xa10022820089080222400886002 (P 12 0x502000e0002340008c8002310008c2002304008c08022c0008a8002290008a2002 (P 12 0x4840092080244200909002418009a0003580001500005200014400050800141000 (P 12 0x902001600025400094800251000942002504009408024c00092800249000922002 (C 0x6856666661111111034b091b64582c372c7b639a48561a50473cb38b920a74408ac529320579cc792a8a58)))))
private def s137 := stateFrom [193,52,42,25,7] 904
private def t137 := (B (P 6 0x490009220024840091080242400906002 (C 0x551555589cccc4a2aaa997306c65b37608a249160a973142b85ca91273404a278bc8350b127b103b4681489)) (B (P 3 0x11080242400906002 (C 0x87c777784c333380858aa9aab249c1c197a26b0458b3246751890738ac09526b024a6594b650a3162758b131cc)) (P 3 0x18200360400d81084 (B (P 6 0x490009220024840091080242400906002 (C 0x5aaaa9acb66666c78ccb72b7001b06743ac19854806591c7a3a6cb2783915c23b04a2348593921b68941845)) (B (P 1 1073154 (C 0xbc6bb4b7060000c777755a35c8649182491b60a35c272710b6985cab075c6a3815803a4994ac8353214a7c6912b2)) (P 9 0x1300024a0009240024880092100244200909002418009a0003 (C 0xbbbbabb1b33333333555550c76476319a480cb5054c68b129ab3579a48c268c20941705c287a9a76120129814a)))))))
private def s138 := stateFrom [352,193,52,42,25,7] 870
private def t138 := (P 3 0xa10032a000ca4003 (P 12 0x288060a10182a0060a40182a0008a4002288008a100224200889002218008a2003 (B (B (C 0x73138959985b6c7768a56783c3b4c54a3827bc1602647c810ba939c705168a9052b162a0ab024a51694) (P 5 0x1060016080618101860421141085 (C 0x4cccc3c449444a6630078ba23199304167c58b239059a26c7b108c4602a973b825ab711250c6875b14a8568))) (P 5 0x18100f60803d8101e50421550085 (B (C 0x55c5535cb1bb997190006a67c183270081a54cb32794a3c8156b275b902c716ab67283429458b846aac9104a) (P 7 0x128001490005220014840051080142400506001 (C 0xaaaaaaaa94cccc9bbbb64298c5c762804319b582b39064571acb2315069751c4830b406138790217368657)))))))
private def s139 := stateFrom [322,193,52,42,25,7] 899
private def t139 := (B (P 1 1314822 (B (C 0xacaa37445478712892c857b01039280714c953ab6b6c25a34091a472c865131b048b896a3ca56794568) (C 0xa5a5555babbbb71374134c13a6a96262928195734acb06014ab8c5375b74c130926b874c3c538740a289c08101))) (B (P 3 0x18201850801941006 (C 0x4402444bbbbab0211c55a726303a968c185047269cba3a679480b524b15026a973b6187995712c8a53c0231c7)) (B (C 0xa2001c1111542433a259a78773b28966a6128b97305c739b840c512014359a2b875b89c43c45baa0c71c746a6) (B (P 2 5531944357894 (C 0x66634660070007bbb5539273aa514c4284ab5c763920885361b027a960b51734c2a02719c194c8b95a3ab89386)) (P 5 0x1480065400194400650801941006 (B (C 0x90000098648a16bacccb91b647272c05a7291638bc763984b5ac108ac916b324b723855a14b0385465a1399) (P 5 0x1240014880051080142400506001 (C 0x98222222200700088388171c45569572483016cab1c23768a042084173ca69c0a3645bab453861b97ca9b997))))))))
private def s140 := stateFrom [322,193,52,42,25,7] 894
private def t140 := (B (P 7 0x15000650801941006340068c201a320210c4022 (C 0x993699911111188888a5b37b47206473cb215640937ca08a562c7314918a354b7c0276a5b4cb268b3ac09205a5)) (B (P 8 0x34022582087340220c800e34021cc2018310210c8022 (B (C 0xc7000ca535ca266b73c937612824198304675abc11267c0b485a056bca2394685ab87b495309ba9138c) (C 0xc00a00c66666c81ac27a2578c39913b9532ca1406737950148c2a06cb287a5486492b1472a5bb01378545ab))) (P 1 1212422 (B (P 1 198790 (B (C 0x237339474ba7c9a2c2a7c40b8850a685340ca71295403b9ca7823492a7c06161b9c1268b652b7913516) (B (C 0x855592b63b122318731678ac4c5400a1cb4893625467a92c8b135b28167309a3bc2891a4076960b2731) (B (C 0x7a00b7c3cbbb399a956ab7141825b890672145c314295a306780cb976a342bc386a69140c87326c5a2) (C 0xbb0bb2b66466609a974c7042aa13821731694a270bc55c2804a71b9b69704c283a81395435c807b5ac9653c24))))) (R 0)))))
private def s141 := stateFrom [400,322,193,52,42,25,7] 881
private def t141 := (P 3 0x9080222400886002 (B (C 0x7c8cccc8bbb0100899351a57a64a427213374028cb1a935219bac03468cb098a165374a25b940c696575b7188) (B (C 0x55555551a20bb2b364392966a74a760173087c46a21590bc1b057a432951b436a29864ab83298c0c97882b4c1) (B (P 3 0xc20183102102908c (B (C 0xc9bbbc9cc930111a63a07587248b56c5418630b9a2832a7b90641bc0147932aa2817560357c0ca964) (C 0x111c111aaaa89b433380b4502942c0c6a8573a90214bc29bc46507a31a4380cb76234806b95877925b75536))) (B (C 0x8888988636ba37a139b2900014bc47564c240359bc6281a5a1278b630986ac41392b0b7c4659a27017505a33b) (P 4 0x4c022d2208b49022d2808b (B (C 0x8a9995966731883a1a32718b09540943128a7cb65c2b0685a347968a32170bbc16457c3975ca2b04432) (B (C 0x3373033702bb4655c47905a120bc9385197cb2a041b52a0786c93ab579046212a648c368857a98c1643) (P 1 1581195 (C 0x66666666635c30544999c012457ca2786712358c40b9b9ac02513846349015ca8ba352870c40917b1914abb32))))))))))
private def s142 := stateFrom [392,322,193,52,42,25,7] 881
private def t142 := (P 3 0x9080222400886002 (B (C 0x96666662937111ba45a43454ca35c702c075c0671b342a882a4637b9106910a453b743c518b28b15a898b992a) (B (P 1 155789 (B (C 0x531844785282c5a16917b30724b8b23ca41570667b139205ca0472c8a9536ac891ac569a5b6848) (P 1 1187843 (C 0x55b5555b999a8ca08c08cb0a796b724362b74129c6830a1c20a84579359a6083c427963a18408c371b51b1c4)))) (B (C 0x66269662aaa804823927337355504a6c4989c40a7b152381ac36458b276a8520397b35c07b11b8572410b19cc) (P 7 0x1420065040193000348800d2800349000d28006 (C 0x6889888887646751105007542ba9bc29c1ca39b875604a580c426973861075342b2419b73c0a0513ab664a7532))))))
private def s143 := stateFrom [322,193,52,42,25,7] 871
private def t143 := (B (P 4 0x4180349080222400886002 (B (C 0x4b44444373327bb97a17a8a08338205c295857b1360c2a9c2604b9731a43b0278a610381c96ca15a64598b7c6) (B (C 0x77777770410933395a9855b6c404c6bbc224b1867a02c95c9a532706187036945a82bc3a8065913814a481159) (P 8 0x540019440065040193008e4902392800d42403528006 (C 0x444b4044433335ac59ac9ba7ac921162c619b248507a82b30654a974359bac712795ac0836c015768087b30b6))))) (B (R 0) (B (R 1) (P 4 0x24200889002218008c8006 (B (P 8 0x5200195000651001941006340228c408a320060c2022 (B (C 0xaa8a3676170c81c048348615b5b241562b3c0a784bc36a482079a6c90481239501b89c50723a9167239) (C 0x72aaaaa7778734b2221b86b894300c31c0486b39a579423ac5b678a7216b8503598c61ba960b1415c6297581))) (R 2))))))
private def s144 := stateFrom [52,42,25,7] 843
private def t144 := (P 8 0x142000490001180006800a18800c610031842106080a (P 12 0x2c000ca200328400ca800329000ca08031c0000680001900006200018400060800 (B (P 5 0xa10022820089080222400886002 (P 12 0x50400140800340008c8002310008c2002304008c08022c0008a8002290008a2002 (P 12 0x4a0005240014880052100148200510801424005060015400014800051000142000 (C 0xa64666622222915bc850cb246571a98851bca649320623145b798623c97419a7cb37381acb9a487413)))) (R 0))))
private def s145 := stateFrom [76,52,42,25,7] 883
private def t145 := (P 8 0x304008c08022c0008a8002284008a080224200889002 (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (P 4 0x4840092080244200909002 (C 0x6c666664babb1b4222212485493c5b54c92013a8792367a514086b24c87013187a93006a872937b08ac59ba1c)) (P 10 0x51000942002504009408024c0009280024840092080244200909002 (C 0xb9999999961bbbbbb666837ac1324cb08576aa89b3c704569b675c8042a7035461c518023c7841a23024a512)))))
private def s146 := stateFrom [388,76,52,42,25,7] 883
private def t146 := (P 8 0x304008c08022c0008a8002284008a080224200889002 (B (P 4 0x6200818108750400140800 (B (C 0xc8c6b3836370779011bb8209a4b1a540c298b73a6a34821960bcc37108256b24957725013654a56c843) (P 2 4681519632385 (C 0x8284888b9bbbb3901a222a09a36573697b15c8a42c50284a19768b0294571aa0b1c6341623c368c4c79575)))) (P 2 5635132100743 (B (P 5 0x1500005200014400050400140800 (C 0x6636656111911a2257445ba340753b0308547c6a192c146a2b89056124a3985babc4729207c83391c7986c8a)) (P 9 0x12080144200509001580001500005200014400050400140800 (C 0x5955555551bbbbb16c999110c63942c760b948a31243956201b875b918c2a03c8ba4702137a86476304ac2a807))))))
private def s147 := stateFrom [385,76,52,42,25,7] 900
private def t147 := (P 2 5514802241551 (B (P 4 0x5200014400050800141000 (C 0x5b3bb9b855555030ca88882ac01c73610182b74c693a62351b98a7cb508234ca77c0a694a0b94194782624536)) (B (P 3 0x14400050800141000 (C 0x78588880111113cca93590b5c446a0b5184a326975c0160ab45973c281c0352a9b76432b98cb962480762a7c73)) (P 11 0x1280014840052080144200509001580001500005200014400050800141000 (C 0x332333333c6cccc5998996a6b2129b1a7485062cac86341250b3c926087410ba5798649147b55ca4010b7878)))))
private def s148 := stateFrom [385,76,52,42,25,7] 883
private def t148 := (P 6 0x2c0008a8002284008a080224200889002 (B (B (C 0xb17bbc1722caaa01ccc874156836a84951702c3b690b52743c1ab2ac8760355c3426480942b7939a090) (B (C 0x9b9892b3441b118622253a80c50c66c19a03b278405a9874c31b9412b3a8754a027c8715745366ab316) (B (C 0x7accc766467a313a077a904b5885b0812c647ab39b63457a9182c637a0249548023c95a190216312b1c) (P 1 1605706 (C 0x333333c119111287775222c9b450aca5c0271946853ba450698b2733172894b6c8761a90b2460c4bc9650a87b))))) (B (P 1 1314816 (B (C 0x21ab27144b70a0b99991a7b35a6c92c6895b1730454a3b87601c24071a86b3073853c025148526c48a6) (P 1 1314959 (B (C 0xb3b197300674346737793512682a8b80452c7639a27ac5103986b04753ac69625c495c1b1b890ac403a) (B (C 0xbb74896739c06c41222047a65019aca65b781920452036a9148bb9c2067348c0315482cb8275a13593c) (C 0x68888087666662a9107477a432b195b2c51763b08a43486b0a579c8697a4150b9a273c1340ac22c3485c1095)))))) (R 0))))
private def s149 := stateFrom [193,76,52,42,25,7] 883
private def t149 := (P 10 0x340008c8002310008c2002304008b00022a0008a100224200889002 (B (P 1 1085442 (C 0xb8cbbb095c5555c99998a8c273040303265971c8ba19723b46ca5b598ca26744756a101b280a4a38766219c)) (B (C 0x3414444388c888133336c650cb7210b97a64308c512205cb316a8748361cab9582c65797a49201b596a975a0) (B (P 1 1085442 (C 0x2c111112bbbb9b78322ccc732594909a415237860c0bc1526784a1b2c743596a3659784783a65086cba084a)) (P 2 6614314131471 (B (C 0x400008045555554444871231acb83b1cba95402876165a082371490542c1a98376b9c323c62b08a916c7a967) (B (C 0x6aa1aaa6822222676648b48b35c4905304b2a91785697a8210bc64a2638b154c32c8b09c39407157a19761b8) (B (C 0x99199996666636a1aaac03b31c5475cc40a7139b8625496a1720b396a0b18237b2a35788750b248b430c2408) (P 6 0x504009300024a00092100244200909002 (C 0xb4bbbbbcb777777775585413c9c2673104ac8b919cb8a46305b753928ac054a6021839428061a03a2616289))))))))))
private def s150 := stateFrom [388,193,76,52,42,25,7] 900
private def t150 := (B (B (C 0x98bbbcccc08aa8291a2730ab92aa3c205b198645761029bc48bc79826401164353754153c46798) (B (C 0xbbb3b020807c75562c5a3878a018a571c964b0319b530462a7b0752c8469267c44c95643ba1912) (C 0x11111113b5555b6ab4ab63c7307ac72979b6502c148aca415036b921504b627a8c852046387a0938c6924b))) (P 1 790663 (B (C 0x93333339929992c8156a8866c674bcab14941b376082acba36c572841397612c08a68b750247a5c090505281) (B (C 0xb30a88b88666c5995b3c27ab26c28537b4096a72916305b4808695b31c45c9174a3ca10a84742115) (B (C 0x9959999332bb6266321523081a7c4201748ba369c8b63ca475019b6152c7a4a67c2080951a085b4b527) (B (C 0xbbba9bb75a77333166681a2908020127495a86b0c08ca475b639b7368ac914614c32535b86c74529c14) (B (C 0xc1111a1647a34cca69649c087a7b8153c8b2a90760795ca2483b17c649b2a860b25492051391323455b) (B (C 0xc04005178122785c89c5ab636a30652b1a7c894ba637145c2801259c7483928617bb094cc54149a73) (C 0x6070000099b999cbc811178a236a8419584032c76b12367c05b4a809c17b438aa654219cb28753c3925b6754)))))))))
private def s151 := stateFrom [386,193,76,52,42,25,7] 899
private def t151 := (B (B (C 0x68c3122c227c46658c059b738974956ba0381720ab2137c56932768c4a5bb420105914a16c841a) (C 0x4818885c4444419bc9c1333632795a0a7b29581706c43729348a106c84bc19063a3ba6c057012b82c5625bb)) (B (B (C 0x1a1749222ca5ca19a32c864069ba06148b953c7bc8267039157259a36c48238503547017bcb74a) (C 0x6a66662a0000ab4777ab1181238c985278390b426ac5cb6135a48096037ab54911c985472347bc69705ab1)) (B (C 0x8010090b888881a21bb1cc3ccc5269360526a538c0b417576c9031b8a084b1ca273c23469ba24719b975744a) (B (C 0x7aaaaca278777831282946000032b645a44b1523079c860236ba1589ca73258614909385cb6cb1949cb1c085) (B (C 0x10cb00188884c743c93970a52569a547302b69812508b94c31608413c769a2876ba3ab34c1a9b674c2) (B (C 0xa227221c550598aa98c139c60561676590acb3184438b0a91c5225ac980b31cb879403b24a34724177a) (B (C 0x484844477c9a02290850c8713c13021c583649a0b3985ba1407c47250c69ba7ab526342b16cab696259) (B (C 0x5c6c55c46a7a60904416b972868396820c7913a453a87915b4c0ca046b97121b703842b5c1a24b5a036) (C 0x644444344666666a888c7ca7201592b3bc514608937a2b7a59130468468ca719208920ba35c13c75971205a8b0)))))))))
private def s152 := stateFrom [352,193,76,52,42,25,7] 871
private def t152 := (B (P 4 0x2a0008a100224200889002 (B (C 0x9bbbbab99991213c4265c806c257b44038ca257916670389ac1b2b91c428a57218650c14a308a40a7) (C 0x444444444cc7c6b67572512889929013810540698ba751c313609b87c254c63859a7289c5a270b13bacba32a76))) (P 6 0x2a0008a10022420088900230403cc200f (B (C 0x7777777bcbccc96ba638590332a6495a442a8c0b356710167c2b38a97ca39641583852cb629051438101b00) (B (C 0x3333353cccccc4b94b5816787a0654691b02471c9a8356ca381720943c4a2b975870a4b89561b020a8227b1) (P 2 5514802241551 (B (C 0x11111719999796555672720000ab4c23ab9485103ac6b73abc5086714195c86ab72095346c4283c607824853) (P 4 0x60803d4408550421550085 (C 0xa1aaaaaaa575555111147627bbb8069346072c854b391308a1b57429a51b97c862b953c6284693c10802742c73))))))))
private def s153 := stateFrom [193,76,52,42,25,7] 870
private def t153 := (B (P 5 0xb00022a0008a100224200889002 (R 0)) (B (P 6 0x304008b00022a0008a100224200889002 (R 1)) (P 2 3315778461711 (B (P 9 0xc8002310008c2002304008b00022a0008a100224200889002 (B (C 0x774c4743b6b2aaaa3c25c318950ca58b139a67c041374a08269c4ba35c60299625081809452b1614bb7) (B (C 0x56666644a348a0275579a0bc8c914b8c510a2763ca06b513982640579a3217932c4b6b72584b3a3087) (B (C 0x66672865755544c4bb83708a23291c0b8a7539461a43801569b7654b371c89590c23aa6c2b07b141cc9) (P 2 6614314131471 (C 0xccc0cccc7077675aa622295a38b6013c378b61954a0b14830a9275c7a2451869a29536b845c219b74908b4a1)))))) (R 2)))))
private def s154 := stateFrom [322,193,76,52,42,25,7] 874
private def t154 := (P 3 0x90802224008c8006 (B (P 4 0x34021cc208731021cc8087 (C 0xa771777aaaaaab000054c59ccc9561b642a96bc704235130641c795287a054816c2c59843b123780b932883b)) (P 1 1212422 (B (C 0x666606688888832bb32a21bc77c594a14a8c5a470129b34359c7a106268b932715a781902402bc39c76550b3) (B (C 0x336333300000a954965652ccc897412b73891c0a2b645146b98a25073097654b2aca5b810827594316ac816) (B (C 0xa1a111122229257550b07a3ccb834a34bb8019c75432a34702ca9865125b0769c4c5692878b35061c6a8690) (B (C 0x977277799a999c443c5cb3c33a60212408162ab543c9001763a9b5247945cb26383a4cb85b8a501178568bc) (B (C 0x577777725155c2a306bcb1bbb289015381869b0234c5a90a7cb5268375264ba30cb2c3a494716806c91a91a) (P 5 0x1480065400194400650801941006 (B (C 0x4414424717770ab8a316190c5a20585027c9461bac7a9623105b47a901b826ba9836cbc963163c43887) (C 0xc44444444ac7ccc0a5aa873750293b006548971b2ca912c6b5a7384ca83751b2b32a68097953681027611c68)))))))))))
private def s155 := stateFrom [322,193,76,52,42,25,7] 872
private def t155 := (B (P 2 2482500046850 (B (C 0xc7cc6cc300037783392bb44024b89576a0b18ac562347294b67c8a51c07439518ab423608a15992c1063) (P 1 1212422 (B (C 0xbbbbbbb772269c3969c6637c50450a1c508b64371a982471953a60b203691c4a678a954c193243a812) (C 0x8888888882444263325256306bbc1049bac9802b19ac5673c15460732ab8437251ab96b473ac951a07567031c2))))) (B (P 2 2482500046850 (B (B (C 0x7abb037634c4a352224761c09b013b1c8675a394289c1502436ab742a9c650265849a1578a8b8) (C 0x44444442bb3c080cca595a36391762587049bc2683a0177861b093c524b01ca5863531c72a291096ababc)) (B (C 0x777777748112c6c0350bc1aa829c3469579328b06541ab635c1a492071ca408653ca81249a0b52b031bb) (B (C 0x77877778222946813b464419a0bc930905b241a3c68cb1a0648375726a9145b343c269a5ca071825b8) (B (C 0x90908905555c11c7b33c7c90aba8b6cab49278315665a091248b39517c4823bc4312a726014726586) (C 0xccccccc0c12118888b5ba6bb8595637a274b37a692854109a5380172c4c185ba2647b915243086093a10b4099)))))) (R 0)))
private def s156 := stateFrom [193,76,52,42,25,7] 855
private def t156 := (P 2 1382979768320 (B (B (P 2 2482500046850 (B (C 0x9129999bbb7441422c84871b1563703aa750c98163ba43c561a9048b9b4620a8c78b74653012658c29c7) (P 3 0x12800d42403528006 (B (C 0x66a666b4074a5822a0888c39541539794bc06a2815c5269341ba06453a0718b871c032c1a90b7b87b) (B (C 0x7c3333711b80b2c050557c642a36492a6c843b95714837b6ac910312c50b69851420baa902c1a87b8) (C 0x922292222b9bb6577006aa9cc0194598181b0c4726a53c62471b093a2b706583a4c01a73845534738abc68c)))))) (R 0)) (P 1 659471 (B (B (P 4 0x2a0008a100224200889002 (B (C 0x888888862203c5c40c7a7537a12590cb53871296a419470b5682a823a9657407324c16bac161b96c0) (B (C 0x6766b6b299932320a2aa0147c6c451214c6a0537b8c9741b305a66937a28405a3582c01b83870b829) (C 0xccccccccc9279b50013b1baaa3356924264ca2169805b734659a18b327c903b12768a35748901b380a571784a)))) (R 1)) (R 2)))))
private def s157 := stateFrom [146,76,52,42,25,7] 886
private def t157 := (P 10 0x380008d0002310008c2002302008b00022a0008a100228200890802 (B (C 0x7b277770b0444055555bbbb2c691388419537c0b86a817c2690a53745b2ca639a635c046ca3192942b18a147) (B (C 0xc24222290aaaab0cccc4000b31968b1c7582b39604a6b3a10857242ac045318b3a87096962c7457145853c97) (P 4 0x6022418200360400d81084 (B (C 0x68111116c33333066a6c0055c429b841b38567c02494c93206a75b1360c29a7598b50a221a75b01bc473798a) (P 6 0x4c00092800248400920802442009a0003 (C 0x6212222220bbbbbbb10000a3695c3a09bc5741865b286c1a7092b01387c946597a843ca784c31534967a0481)))))))
private def s158 := stateFrom [322,146,76,52,42,25,7] 896
private def t158 := (P 2 2757470849168 (B (C 0x72222227777771513c0c98601046b58ac98520613c4baa34270581cb271c50b6436b4a091b8c3954a963989) (P 2 5506753372304 (B (B (C 0x97777c9108c38cbbb9a8651950686a4597c23b0ab317065c4271cb94382583c4172a0bab644231) (C 0x5955555bc8888b2a340392242b10674a62180795ab43c6b75ca9318458b4902a73237c01a1c349689c01b27)) (B (C 0x8aaaaaa8cccc81808122195083b670493cb56217a9c2a564173bac8213705630b16525904b7296449c3) (B (C 0x14aaaaacb52311181453b57c09b87b9607a5c814278a5c643219a214b508630b2953cc9146236a47608) (P 1 1581200 (B (C 0xa222a1265333666a0bb0598a71584b731298ac54689a34c65201236b594c108507b6cc9b077194b3ca4) (P 1 1575056 (B (C 0x777771732565099903a04a1c0289438a06b154c72c27b1590846759a32b61458c3b69ab81cc2a53648b) (P 1 1116161 (C 0xb444444442bb7bc6066688871c925171a98b365c02964c3528ab04b680375ac8752c019326a305a193b709a))))))))))))
private def s159 := stateFrom [322,146,76,52,42,25,7] 869
private def t159 := (P 1 657411 (B (P 2 2757377984514 (B (C 0x929999931102220b0b4447ac370c84ab304b716593a28a5c3482b1769127b6c580487a0613862965c15a) (P 4 0x4c02392808e282060a0891 (B (C 0x1118111778799046543556a2bc780422a79b86045c3cab7103685917964b82355340b9c2ac6530a9b8) (C 0xcccccccccbbbba45548365449a0396612c06a3917254893670a218b4cb5a48712640751ab820389b8912537))))) (P 4 0x28200890802302240c2090 (B (P 4 0x502240c2018310210a0818 (B (C 0x64077c41c36969942268ba5293b35268a709b41897b064215a7c9b4103a2a51c8085a213745c70) (B (C 0x3b3338116c58885b5c20439a06789a3bc04561709243671acb318ab2647cc52819a5b412706789) (P 1 1581200 (C 0xbb6bbbb5ccccc51555122a3140766701756c48b3a293c07892a456bc5a1890424261897a3129894830b3a))))) (R 0)))))
private def s160 := stateFrom [321,146,76,52,42,25,7] 895
private def t160 := (P 1 1183759 (B (P 1 851992 (C 0x88888886656669994957bbaaaa073250bc0160c2538179baa39284b15078697253c1ba764295b73c14a304142c)) (B (C 0xaaaa4aacccccc6927958982622b856110551c7320b946ab018c297346ac259047832b17693483b596ba03477) (B (C 0x4444444666666799c5775021c903ac13331690a7c248b09746c582b1469753b8a2280b75aab815cb25c1908) (P 1 1318927 (B (C 0xbb2bbbb442444370c323c33379827a1157840bca9126591624ba0c53b4731265ac390c68aa9c58789066500) (B (C 0x2622222444444c35c919b7999167a0b88a98b560231a74740268a51c324c9b1350a9658c30b76c3110793c55) (B (C 0xa90004292b6111119ac9ac378437c730a548291b318b429a567021a95b6c8825b6c4ca15476935b600) (B (C 0xbbb7bbb04005aaaaa9cc80235861c06a2571bc98338bc52a6174b0ac47125816049258697a27439934c) (P 2 6614314131471 (B (C 0x911111c625559909644ac796a8338376a4b5820918297615ac041594320baca0b734510b4c5bc287c20) (C 0x177777777231111b2222344390cab956102765493a8bc8b0a926534712438569a9ac03b46545a08cbc8311028))))))))))))
private def s161 := stateFrom [388,321,146,76,52,42,25,7] 886
private def t161 := (P 1 591874 (B (C 0xc8cccc8599900a8525602111074a86a4303a8972451c6471598362acc90652a71b01952b46b37c7b2b13) (B (C 0x714111177760005c8c4c583836a59c2aaca63419b572032b9568407a1708c9b265584cb09108962373bb) (B (C 0x454c44482c235c593733b118ba177a9041a7052893c6a7186b02593425379cb6031682b98560b642c1c) (B (C 0x14444441a879525995000586b2112bc6c9340875a2bb248735ac0141095a267308ab7366c85673c3a9) (B (C 0x95556259c99b8b8008383c3ba7115cca10764983523b24917508a59b08c41273a086747ba6320c246) (B (C 0x85555547818999706722916a94bc313ac67b81024526501b47ac858967c1b342a7309b4ab08c23020) (C 0x11111113122220800b5b8a95527b90aa348ab09764351260b7953c24a120b874c39526a978c47c86c365458c))))))))
private def s162 := stateFrom [146,76,52,42,25,7] 864
private def t162 := (B (R 0) (P 6 0x2c000ca10032a000ca0803282240a100f (B (P 9 0xd0002310008c2002302008b00022a0008a100228200890802 (B (C 0x4aaaaa31c2cc42541000716b2487b1b65a837c0928c6b253094aac4019263795018728493a615ccb639) (B (C 0x666566a3797a0001344aa32785a21a890372bc1542057b1c34966704359bca8cb3427468cb5b919180c) (P 4 0x6022418200360400d8108e (C 0x4444444427777770982cccc09681ab58a71c269503b3c6712a0b54478c05b61296b3015a8b23c0aa93198635))))) (R 1))))
private def s163 := stateFrom [289,146,76,52,42,25,7] 864
private def t163 := (P 4 0x28400ca80031c001860806 (B (B (C 0x7777677063325552ab99a488bc3a406bc1ac310658729445839cb1627735a2168b99802cb402a5941a358) (P 2 4965046290438 (C 0x4444c4444b3ab00a577759999888836a51b3c649b120a5c38787519b062a34b076c1a2598a362510237097cb28c1))) (B (B (C 0x66666999292a117aa47c5c894703135390482ca17b804c27136ba621acb05475824a8b7ca16b52053) (P 1 1318927 (C 0x8888888c3ccc1000003334a5aa1b765129c623b58c1a904507ba4923c88c0376b49aa12b9674605219a376b45))) (P 7 0x13000348400d2800348200d2800648403d20806 (B (C 0x811118627222203cc047600084b67895b752b41a8963093a1526cb0812c7043ab6045a9c769c431875ac3a2) (P 4 0x60800d8100350801940806 (C 0x4bbbbbbbbc3cccc1111133337a04876a210362c98745a56b8902a34cbc13a62978478c902150a1589463595027)))))))
private def s164 := stateFrom [322,193,146,76,52,42,25,7] 871
private def t164 := (B (C 0x97797777794b2380509333bcb2b914c664a146072c5b983ac18937a2b057b35048a123c2b8a456605ca0198) (B (P 1 591874 (C 0x111111111c9cc404842422b8b66ba39ca561b072c6a45386a3927084b51c08492a73236b5c89784b057079)) (B (C 0x6666666664474883b1992953808a27c117cb697142a83b500c8a927b43564835ba72c93a80524ba053c0451) (P 1 591874 (B (P 2 3332996087940 (C 0x556551573bbbb7076644444a079128ca30cb19784a6539786bc53a415b7462081a4a0c9282306c9b1352)) (B (C 0x9bc0000999913b7b6a55555227b84ca4b7b430c25718698471a60395209b5a6712352ca6188c24a606311) (B (C 0xaaaaaaa33373310c2c0c22048b578b4b981a340c726674905832c1a312c5084b2196b3550c76926697) (B (C 0x158848811111107050bb4762c983baa1306924abc75b6c29a753048175069a2cb32c49785032965743) (B (C 0xacaaaaa333233b45c944b4c51602170c8169a4732b012064a8795ba3bc50246943965875c19b8c78b2) (B (C 0x4422022ac888aa1bbc43596023b5967c04a23b13a278041b6948abc5017685317c9916406b57c8) (C 0xaaa9aaaaa333333444b2b85555c0289b54102c97a48b5654b6379c082a34cb267185019cb637867129c71061)))))))))))
private def s165 := stateFrom [193,146,76,52,42,25,7] 864
private def t165 := (B (R 0) (P 1 659471 (B (P 7 0xa10182a0060a80022840089080228400ca8003 (C 0xccccccccc5558559996203b0bbb4378210a7c176285340a972980b13546c59b36a420b15490a683a28146b7491)) (P 10 0x340008c4002308008b00022a0008a1002242008b000328400ca8003 (B (C 0x80000056696b65883ccc9147b992c519708a3c46b430b72a1c86068c97235a7b61a241432b8a45a1535) (B (C 0xcc3cccc26362665250003254a3715ca479523186071a348260b9c65034b918a29807b08cb91468bb9a7) (P 3 0x18200360400d81084 (B (C 0xbbab3bb18111117778896423b60c41c9b4527a0832036ac54978b1785a03962168c57a79c265958032a) (C 0x77b27777711111111999bab6448b3422c20193578ca64893b7c6a540719b6a43c5408256ca3a68c0b52586039a)))))))))
private def s166 := stateFrom [193,146,76,52,42,25,7] 858
private def t166 := (B (B (B (C 0x8888888884b552051a9b592437710c28c23097165baa79b41c0653846290b13719bc534066aac6a) (B (C 0x999899999c10783b62284874506ba5886c457b13a02257369014bc91730c5ba40247ba631231cca) (C 0x5577777775b08c44c95111aba68ba9052143764a90b3c2583290b1c86457b4ac908121a638b90c762c86324))) (P 3 0xa10032a000ca100f (B (C 0x6366666777777553a8aaca9b3b93410c148b126573409a47016bca5236759a80c12a925c8043b8958b202) (P 1 1183759 (B (C 0x8b88488555555b6470c2222cc7140339365309742cba1613708ca96b285b297a40c2c971a5a140b6168bc) (P 2 4964995989507 (C 0xb6666616624bbbbc22c443333335c01857bac84710b2a6595a6983147026b24ca70933570c9128015c9848a29a))))))) (R 0))
private def s167 := stateFrom [76,52,42,25,7] 837
private def t167 := (P 1 299040 (B (R 0) (P 9 0x700001a000061000182000508001240006802018403c60820 (B (R 1) (P 1 788486 (B (R 2) (P 3 0xc800630403cc200f (B (P 9 0xc2002304008c08022c0008a8002284008a080224200889002 (P 12 0x48200510801424005500005200014400050800141000502000d0002320008c4002 (C 0x6555555253666679b9999aaac482724c1968b32a5089516c7ab32569a3b1047a4c70b8231c04b808c37a490161))) (R 3)))))))))
private def s168 := stateFrom [82,76,52,42,25,7] 871
private def t168 := (P 10 0x304008c08022c0008a0802242008d0004302240c100f30803cc1004 (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (C 0x600000c655558c34333a34ccb8672970b12879c463a2539184bc7605364179ac83b9a240ba1489b26c150a51) (P 4 0x5020093000248200910802 (C 0x46666666604444444000010b31ac2ba03415928c79162ac8573064038cb2752c57b938a87b1a95cb3571a9982)))))
private def s169 := stateFrom [385,82,76,52,42,25,7] 886
private def t169 := (P 3 0xb000228200890802 (B (B (C 0x11181222827937355984679005674b92c38051603586c9b1a21235968cba40ac7a4b3cbac1483b) (C 0x3a0a5aac33333c0b77cc4161110a89594097a845cb263185a794cb26a37c0b268412695cb02784b31265b87)) (P 3 0x14100f50803d41004 (B (C 0x555555511711a2b8ba22cb7b2b7a68c004b06c53724a984a6c751032951b2c689a3b8c903149732893761a6b) (P 4 0x5100014200050400150004 (C 0x1535555551111118a8888a2a32263749b9c78b456a03216b51430a2985182a9cb04273964ca0c876a46bc20307c))))))
private def s170 := stateFrom [161,82,76,52,42,25,7] 871
private def t170 := (P 3 0xc100f30803cc101e (B (P 6 0x320008c4002308008c10022c0008a0802 (C 0x111111111000000b788c3bcc3ccb64957591956c083b4275072b649c3a1084c27a63c467a8392b8a254b36aa8)) (P 7 0xe0002320008c4002308008c10022c0008a0802 (B (C 0xcccccc06766111aaaaa97694b581bc43a2b076958b5986710324c6a795280391a2847508432c40b7332) (B (C 0x3808888a99a99a13333110b42a671ac4097315b82b6582c904738a310475262ba5c79b387264406c55c) (P 4 0x6022418100f60803d8101e (B (C 0x53155550779077aaa0a3b320b8996387ab125496c295801476ca57ab319c4624cba80483c2b1c637154) (B (C 0x111141ccaccca0b22203b6a9788946a175b2380c98bca6350121a207b854323cb6756240357154a349) (P 1 1181698 (C 0xba9999999bbbb2bbb77777cca4061676492a1c580306598a3b1249b7c842351ca372158014380a6705c4325))))))))))
private def s171 := stateFrom [321,161,82,76,52,42,25,7] 870
private def t171 := (B (B (C 0xb8b888b5a559999c7c3716437a5a326a6594018c3b73465701b2c885914a207cc0271a98014c36b) (C 0x393373333a7aabbbb5888c992945c67a765ac124893657b65b3c4102983ab5174082894b02c6a04910c182)) (P 3 0xc100f30803cc1053 (B (P 3 0x14200f504078c1091 (C 0x30333330aa2aa0000077771c8945126cba9243608bc51185937b64c03a0584c67b74ca9658962b1a152b)) (B (C 0x212b2223333361878a40440157c4b898435c912ba760c7459a61b32381a5796c478ba65ac09b126056) (P 3 0x14100f50803d4101e (B (C 0x711117122a2276456c959994058627b82364b10ca7850c815437ba91269ca45b89a4b3020653c19ca33) (P 2 5515087454291 (C 0x3777777776aaaaa668660cb335b2c1834a962b381540c5871b4962307a60148bc23a5b20941c50981254099))))))))
private def s172 := stateFrom [82,76,52,42,25,7] 842
private def t172 := (P 5 0x700001820005080018224050804 (B (R 0) (B (P 4 0x302008b000228200890802 (B (P 1 1312768 (C 0x812111188588ab2533b4299995bc4a2401cb6857349a094bc3570268183b25670a9ca653773021c61a79046)) (P 10 0x5800015000052000144000508001408005022494089050824942090 (C 0x9b1bbbbbb9a999677757746a0168321b84c20137659c023856a174b974a05236761352a8cb04853a9c048c52)))) (R 1))))
private def s173 := stateFrom [97,82,76,52,42,25,7] 869
private def t173 := (B (B (C 0x440412222277b77bb9bb1c9a568a8b957c21308466182350a4c902713b8ca5bac7632c4936546519) (P 5 0x1500045200654100f50803d41004 (C 0xccccccccc000000666276aa2aa797b8512bcb56471a9283819a3746b20c0694523a1a0b924638453817839175))) (P 7 0xc0802340010c800630403cc200f304010c0806 (P 12 0x540001480005100014200050400140800380008d0002320008c4002308008c1002 (C 0x149999999455555554444444112c130a64c5a6b27810323b5780a6c19543ab7860108c267ba92063c78c782a3b))))
private def s174 := stateFrom [76,52,42,25,7] 822
private def t174 := (P 1 167942 (B (P 1 198659 (B (R 0) (P 1 395408 (B (R 1) (B (B (R 2) (P 1 794639 (B (P 1 591874 (B (C 0x14144115555c3660cb380929c0287a276287c0a9614359561ba7c304456c023a7b39cb80a9ab45b28413) (P 1 1183759 (C 0x66666666644442a82300baccc57334a5179b7965014ba9327871bca23805464203ca19bc348a7b2982535081c180)))) (P 1 591874 (B (P 1 802840 (B (C 0x83313884188a5aa625b5b70c15b94047a06c298351c973b086a1238a254190bb7c262a53c6194c674) (C 0x99773779bbbbb6866681890aaa444952003c60b75438c91a425a79c813b7b628135aca4061851642c8bc732a51))) (R 3)))))) (R 4)))))) (R 5)))
private def s175 := stateFrom [52,42,25,7] 819
private def t175 := (P 5 0x3080309800c290030a401826021 (B (P 3 5800637574183936000 (B (R 0) (P 3 0xa100f28803ca101e (B (R 1) (P 6 0x218008b000328800ca10032a000ca4003 (P 12 0x340008c8002310008c2002304008b00022a0008a4002288008a100224200889002 (R 2))))))) (R 3)))
private def s176 := stateFrom [42,25,7] 817
private def t176 := (B (P 2 704399908868 (B (R 0) (B (P 3 5910852327706920963 (B (R 1) (B (P 8 0x34014cb000328400ca08031c014c5205314214c52006 (B (P 4 0x48400d280031c01b452055 (B (C 0x80000788318c7779619cbb6a24c89154a2cb071953627a936b18c50879c65b14b4a392453600643a72b32) (P 2 6614262677612 (B (C 0x934a95bb1b5605523226a3871bc06078a4b1239c6813a7c952649b52634a1c27cb589247c30714a8958) (C 0x88466668111114cccc444477838a5b9235ca7891402bb529a0c748661c470329a713a9b0306bc5652a0b27938))))) (R 2))) (R 3)))) (R 4)))) (R 5))
private def s177 := stateFrom [42,25,7] 810
private def t177 := (B (B (B (B (R 0) (B (B (R 1) (P 1 657552 (B (P 2 3023666022402 (B (C 0x44474440ccccc67308baaaa095613b92ab968c2074151c2098463b74c609725a8a518063b35871a1372) (P 1 1319056 (B (C 0x91bbbbb888a803a411999997c630a51226a3b5041c987859ba63104b83125a4c096c7543c7b42678642) (B (C 0x5888888a5555b037aa222c26904171464610257ba93c1a8923c6057857ac032942934cb096173bacbb3) (C 0x336333333440444655566777a779c2a0b0c7c2ba5941608a0943c682513456b8917278159ac4b210685927b8a)))))) (R 2)))) (R 3))) (R 4)) (R 5)) (R 6))
private def s178 := stateFrom [7] 800
private def t178 := (P 8 0x640201880605202c150080320180d0060340100c809 (B (P 9 0x2a0060a2018290060640101a0040620101500405801014804 (R 0)) (P 3 1513280221514647556 (P 12 0x114010260080920203400b0b0018310040a2018290060700101900406801018804 (P 12 0x14401052004142010380080d0020310080c8020308080b0020490040a802028808 (R 1))))))
private def s179 := stateFrom [7] 799
private def t179 := (B (B (R 0) (P 7 0x19004068010150040580101900805800c15008 (B (P 12 0x160010540041440105200415002c5200f144078490190a800c260030a400c25003 (P 12 0x1a0000640001880006100016000054000148000510001280004900011800045000 (R 1))) (R 2)))) (R 3))
private def s180 : State := ⟨[],(initialOptions.drop 768),initialPairs⟩
private def t180 := (P 12 0x708009c1002702009b00026a0009a4002688009a10026820099800265000992002 (P 12 0xe8000f60000d4000348000d1000342000d0400340800780009d0002720009c4002 (B (R 0) (P 5 0x980401a00c0680601601003807 (P 12 0x5800c128030540201300704600c0a8060460200980602c00c0700300e00c0a809 (R 1))))))
private def s181 : State := ⟨[],(initialOptions.drop 720),initialPairs⟩
private def t181 := (P 12 0x9120024300090a002418005c000968002590009620025840096080256000954002 (P 12 0x9820025800095000252000944002508009300024a0009240024880091800245000 (P 12 0x780005d0001720005c4001708005c1001702006700009a00026400098800261000 (P 12 0x644009908026300098a00262400988802618009850026120098300260a00981802 (R 0)))))
private def s182 : State := ⟨[],(initialOptions.drop 672),initialPairs⟩
private def t182 := (P 12 0x44a009118024380090d0024320090b00242a0090980241c0090680241600903802 (P 12 0x4920092300248a009218024700091a002464009188024580091500245200913002 (P 12 0x506009380024d0009320024c4009308024b00092a0024a40092880249800925002 (P 12 0x548009510025420094c00252800949002522009460025140094480250c00942802 (R 0)))))
private def s183 : State := ⟨[],(initialOptions.drop 624),initialPairs⟩
private def t183 := (P 12 0x348008d1002342008cc002328008c9002322008c6002314008c480230c008c2802 (P 12 0x5120014300050a001418003c0008e8002390008e2002384008e0802360008d4002 (P 12 0x5820015800055000152000544001508005300014a0005240014880051800145000 (P 12 0x740011b000368800da10036a000da400368200d700005a00016400058800161000 (R 0)))))
private def s184 : State := ⟨[],(initialOptions.drop 576),initialPairs⟩
private def t184 := (P 12 0x3a0018e200338400cd1004348010d08042c800cb10032e000cb40032c200ca3003 (P 12 0x24a008918022380088d0022320088b00222a0088980221c0088680221600883802 (P 12 0x292008a300228a008a18022700089a002264008988022580089500225200893002 (P 12 0x306008b80022d0008b20022c4008b08022b0008aa0022a4008a8802298008a5002 (R 0)))))
private def s185 : State := ⟨[],(initialOptions.drop 528),initialPairs⟩
private def t185 := (P 12 0x1320004b00012a0004980011c00046800116000438001c800c710031c401070809 (P 12 0x1700005a00016400058800158000550001520005300014a000518001380004d000 (P 12 0x1c4000708001b00006a0001a400068800198000650001920006300018a00061800 (P 12 0x2a800ca600328a00ca900329400ca18032b000ca880329200c780001d000072000 (R 0)))))
private def s186 : State := ⟨[],(initialOptions.drop 480),initialPairs⟩
private def t186 := (P 12 0xcc01c328070aa018318040a60181d0040780101c80406c0101980406a01017004 (P 12 0xb800c2a80309a00c2d0030a600c258030b200c3a0070e40103880601e01435004 (P 12 0xe800c360030ca00c390030d400c318030f000c388030d200c2b00309c00c23803 (P 12 0x11a014630031640106600318a00c550041580106180314c0105180414a01033003 (R 0)))))
private def s187 := stateFrom [15] 892
private def t187 := (P 12 0x380008d0002320008c4002308008c1002302008b00022a0008a4002288008a1002 (P 12 0x4300090a0024240090880268002160000540001480005100014200050400140800 (P 12 0x502009300024a00092400248800921002482009180024500091200244400910802 (P 12 0x940002480009100024200090400240800580009500025200094400250800941002 (C 0x28a8888885341b9837a6c25007b6849a523835a14967c2c40b316546701c9a1970ba22c50b95b3c62a31)))))
private def s188 := stateFrom [112,15] 899
private def t188 := (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (P 12 0x490009220024840092080245000912002444009108024300090a00242400908802 (C 0xbb4bb5baa4aaa92388188666a68b9572341c790c18b4532ba82c401593017c2a85c127343a50b7c79029419305)) (P 10 0x4840092080245000912002444009108024300090a00242400908802 (P 12 0x908002410009020016000254000948002510009420025040094080249000922002 (C 0x900000b0aaaaa7685320c194b6a76415c29a030a8231c4b6597842ca1c37b61894b73652189b592483c5)))))
private def s189 := stateFrom [400,112,15] 902
private def t189 := (B (P 4 0x5100014200050400140800 (B (P 1 1083393 (C 0x1181165805979097cc47604b8a22453b362c5a984702ac18904357159c6b78047904c1a79bb3a86016acb3865a3)) (P 7 0x112001444005108014300050a00142400508801 (C 0x1555b556191116900a66269c7c8287b50613a94c45b1a978605106439b273c602a9a027484137a89b3b532a48b)))) (P 10 0x4280050900142200560000540001440005080014100050200150004 (P 12 0x50800541001502005240014880052100148200514001448005110014420050c001 (C 0x3b337333369666649180a78a032b6c419294658301bc36149750ca8b1624c05c1725b8c25709ba7a724b941))))
private def s190 := stateFrom [112,15] 858
private def t190 := (P 12 0x30801cc10043020183109319000062000184000608001500005200014400050800 (B (P 4 0x2300088a00222400888802 (P 12 0x310008c2002304008c0802290008a2002284008a08022500089200224400890802 (R 0))) (P 4 0x22400888802340010c8006 (P 12 0x304008c0802290008a2002284008a080225000892002244008908022300088a002 (R 1)))))
private def s191 := stateFrom [15] 833
private def t191 := (P 11 0x520041420103800814801c310080c80203080812801c490040a802028808 (P 12 0x15000052000144000508001300004a000124000488001a00285800415001051004 (P 12 0x2a0020c2007304010a2008282020700001a0000640001880006100018200058000 (P 12 0x2820089800225000892002244008908022300088a00222400888802340010b0008 (R 0)))))
private def s192 := stateFrom [49,15] 888
private def t192 := (P 12 0x310008c2002304008c08022c0008a8002290008a2002284008a080225000892002 (P 12 0x424009a0008580001500005200014400050800141000502000e0002340008c8002 (P 12 0x502009300024a0009240024880092100248200914002448009110024300090a002 (P 12 0x940002480009100024200090400240800580009500025200094400250800941002 (C 0xa636666664a343851c60b94a254609271a8c6a4bc20197073912cb88239cb751a3592b5c7840b71805)))))
private def s193 := stateFrom [49,15] 875
private def t193 := (B (P 11 0xa8002290008a2002284008a0802250008920022440088c00222800889002 (P 12 0x5200014400050800141000502000d0002320008c4002308008c1002302008b0002 (P 12 0x4a0005240014880052100148200514001448005110014300050a00142400550000 (C 0xc66b666664cccc50200001bab1906c3752a48a20576b439c6c01423875a38b754193917828479a1c0a524925813)))) (P 4 0x2440088c00222800889002 (R 0)))
private def s194 := stateFrom [208,49,15] 909
private def t194 := (B (P 9 0x12200248400920802450009120024440090c00242800909002 (C 0x15557550b09000191163b27aa0294516ba38cc25789316ba501b3497a880634cbc21687324b36c79640548c9)) (B (P 7 0x120802450009120024440090c00242800909002 (C 0x999a599bbbabb63888841573728b207a38c9465c3079684a129b8140a576416c72b15329c43605ccb60a02a514)) (P 4 0x4300090a002424009a0008 (P 12 0x51000942002504009408024c000924002488009210024820091400244800911002 (C 0x84444404476666666a390891567b3240a564b27109ac4673abc0128293c7ab53a02bc91195c8c518b825a87)))))
private def s195 := stateFrom [352,208,49,15] 869
private def t195 := (P 6 0x2280088900230801ca1008288020a0808 (P 12 0x50801ca2022284088a0822290008a2002284008a0802250008920022440088c002 (B (P 4 0x60801d4109650825940896 (B (C 0xa7222bb5690509aa33756756c021c3014c3b29867acb786a431952b0a48756906958a20844716584793b1ba) (P 1 1085441 (C 0x5707777451555134463b613b1a8c826428a7c56b903ca8b973261075468013b994bc132073c6b92ca50a10494a2)))) (P 5 0x15009660801d4109650825940896 (B (C 0x101181142a96558b5383620b24b739730c257b6a91487916a45832b1a530428b64c76b5a8bc90142acc502a9806c) (P 5 0x1120014440050c00142800509001 (C 0xaba2aaaaacccc4cb6bbb610063435b538a7c0192694382a106c5acb038614791c2650780b726174592b489981275)))))))
private def s196 := stateFrom [208,49,15] 855
private def t196 := (P 10 0x1900006200018400060800150000520001440004c00012800049000 (B (R 0) (P 1 657416 (P 12 0x284008a0802250008920022440088c002228008890022c0020c2007284020a2008 (P 12 0x60801d8100818425460895340008c4002308008c1002302008b0002290008a2002 (B (P 10 0x4900092200248400920802450009120024440090c00242800909002 (C 0xa161111accc5ccaaa8a9040b73064a189cb5081b35c26a91ca462758bc52497397032487532698b62b83679)) (R 1)))))))
private def s197 := stateFrom [194,49,15] 906
private def t197 := (B (P 10 0x4a00092400248800920802450009120024440090c00242800909002 (C 0x5246222590999955555ab7338b069423ac51791c5b4620a295a06c8137c4b1a8abc287481460187063960ac)) (P 1 1581063 (B (P 9 0x12400248800920802450009120024440090c00242800909002 (C 0x633333369444a4266062921722ba7416095c8c70b853196a346928501714908b5358b1acc58a9abc607b0ac4)) (P 6 0x4300090a002424009a009462025d88094 (P 12 0x52000944002508009408024c000928002490009220024820091400244800911002 (C 0x11117111188a888886a50c389240a567bb205a8134691869c74520ba546c093c3a47256739b4b267c2930cb))))))
private def s198 := stateFrom [336,194,49,15] 897
private def t198 := (P 4 0x4c025d42007288088a0822 (B (P 2 6606293436565 (B (C 0x83342bba426662ca99ac4374b8309145c61b72089a158a709c3268b69c7a0426b7a05397cc84712545261a5) (P 1 1581063 (C 0x63444448892885bba0323900925719778750342bac161c36b405a2948b30592ca61a29b04b15acc012a685c36863)))) (P 2 6606293436565 (B (P 2 4569850482689 (C 0x101113148a88c4444c500ccc5b92621b475a3c086275cb9608a431840c2593678ab69c3ba150896a431725773a)) (P 1 1581063 (B (P 1 1085441 (C 0x68885886a2226c6567a54a99c57009330712c4b985a1c89b274a6582679ca53bb2401a97b04c8a14313645cb231)) (P 8 0x48200514001448005110014300050a00142400590097 (C 0x905000004a4444a99993c816b267b8019435a2245190b8a3c0493a1c86b16758ac233c6b978c275456ab27735))))))))
private def s199 := stateFrom [416,336,194,49,15] 883
private def t199 := (P 9 0xa4002288008a0802250008920022440088c00222800889002 (B (P 2 4982784002196 (C 0xa989ba3ba37a312353b33816c2169342596078cb167c50b492a809bc15a38731654ca7b428c74b854572a9)) (P 6 0x60225c608954c02514200748825120894 (B (C 0x4344444a507abbc333c6ca62980b313974165c0ab28c251b964a740b3c2a65128a0b6578c78c6752a201153) (P 1 1581063 (C 0x3c4cccccca3231a886757a5615109380897c203a4b510617c42b9a5c38761a52b594b0218a67b4b54619a2827364))))))
private def s200 := stateFrom [336,194,49,15] 869
private def t200 := (P 3 0xc2007288250a0894 (B (R 0) (P 9 0xa4002288008a0802250008920022440088c00222800889002 (B (P 8 0x60801cd00993400386089534008942007288088a0822 (B (C 0x23004545711231c3c24b28895496aa671589b40239580b3712c6051cb823a74bc18c3b628c67b71a0a7a63) (P 1 1085441 (C 0x1bbbbb341011144044093292c987a8636025b814c7a89514b2a7c0b1472a0953c857a427a936bc362915c503c60)))) (R 1)))))
private def s201 := stateFrom [194,49,15] 855
private def t201 := (P 9 0xa200722825c60800150000520001440004c00012800049000 (B (R 0) (P 12 0x250008920022440088c002228008890022a0250b009430801ca2094282250a8098 (P 12 0x60225c60895340008c8002310008c2002302008b00022a0008a4002288008a0802 (R 1)))))
private def s202 := stateFrom [193,49,15] 905
private def t202 := (B (P 10 0x4a00092400248800921002450009120024440090c00242800909002 (C 0xa888b8823692226aaaa11c47a0c81742365b5619c20874382a169b4c73201495b354c0a750c8ab6509b3736)) (P 2 6631460442120 (B (P 8 0x48800921002450009120024440090c00242800909002 (C 0xc89cccc7bbbb2b7777768a6246837c510429ba4ba67c01259cb7891a0253250a410915483ab8196c35048393a)) (P 6 0x4300090a002424009a000862026988094 (P 12 0x52000944002508009410024c000928002490009220024840091400244800911002 (C 0xc00000003333333377827a2b0954861c63ca41b258903c89214b5497b5a86185a79126765b461bca42cca9))))))
private def s203 := stateFrom [336,193,49,15] 904
private def t203 := (B (P 5 0x1120014440050c00142800509001 (C 0x2212c22065a8000004ca417a67947b1a05c69329037821ab65250413ca8b457638ab624c389159b318cb459)) (B (P 3 0x10c00142800509001 (C 0x153555513ac7311c13bbb83324928a265b708314c42058b39671571b398c064cab79069a4b2708a14a6c7560c)) (P 2 6631460442268 (B (P 1 1085441 (C 0x3383c332aa7a2222705195c05c41c4684935ba6c720b41a29376c53a29085c76ba71052905b8406817816b389ba)) (P 9 0x12200148400514001448005110014300050a0014240059009a (C 0x434344444000b0036666a23c7337c12940a5b68a240159c7b4065a92bc17962b1058c6598a58b1abc818797a2))))))
private def s204 := stateFrom [336,193,49,15] 896
private def t204 := (B (P 5 0xd000e34008942007284274a209d (B (C 0x12b115aa9a52555b80496b923896375c82a71496b039164708ca21a5842b9070564c8bc04c37b42a102617c) (P 2 6631460442270 (B (C 0xab9b85c9c80424727589029679631a6207bc49185167c408b952bc478052935a7c8a23b46b35a801142ca3) (P 4 0x4440050c00142800509001 (C 0x199999080808117117b3ab504a20571b6c48a2348965372cb1981ca27b36c5b346a35b74298c2a10846763c)))))) (P 4 0x4c026942007284274a209d (B (B (P 1 1085441 (C 0xbbb2a9033ac999472172a7249386c75914036a82b634598a2cb0b3910c72a8540172b67518b04ca615c503)) (B (C 0x27125c0b9b719c61630037438208842805a4b9c763a9645cb31072bc6071935bc63a372a165b2a9c7459a41) (P 6 0x4440050c0014280050900160801d8109d (C 0x57770774888984c092cbbc03961b8623741b95c0a603952b74c784b23c09158c491aa76c2b512835a0a4606a)))) (R 0))))
private def s205 := stateFrom [416,336,193,49,15] 883
private def t205 := (P 9 0xa4002288008a1002250008920022440088c00222800889002 (B (P 3 0x14200748825121094 (B (C 0x6111145664089984584b837bba3c1a026ac0b71928353981ab5c40716097c4582b87543c29569b3462c0b7) (C 0x111111133332b20b60b698689862408ca585079413ca2bacb41395076132748b60c23497ba0865765c29a7c9ab5))) (P 4 0x4c02514200748825121094 (B (P 1 1085441 (C 0x55558b53b3444120b082186abca90093428a761c5a7269c358b453402c8b17a6419c2c570b383174706269)) (B (C 0xb1b7bbb9c670c0494a5c59ca713ba34395267081ca2c71583a0b9b604579ca851286a412064980c82369254) (P 4 0x4280050900160801d8109f (C 0x22a9222227505b733a74a140b98c16b834192ac670c498253601a253a1b7406c069581b7ab8395a4b08537c4c6)))))))
private def s206 := stateFrom [193,49,15] 867
private def t206 := (B (P 3 0xc2007284020a2008 (B (R 0) (P 9 0xa4002288008a1002250008920022440088c00222800889002 (R 1)))) (P 10 0x2440088c002228008890022c0020a800830801ca1008288020a809b (P 12 0x340008c8002310008c2002304008b00022a0008a4002288008a100225000892002 (B (P 11 0x1300024a00092400248800921002450009120024440090c00242800909002 (C 0x47b4444222a2225655567b850291468cb7a86130c279a44257ba913c05391acc645b30a687991ac808130b)) (R 2)))))
private def s207 := stateFrom [82,49,15] 899
private def t207 := (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (P 6 0x48200914002448009110024300090a002 (C 0xcc7c5cc94111119330333a9949bb9843160c5a722ac6314b708c139a7056b182309654082a74752c8a27806b5a6)) (P 10 0x502009300024900092200248200914002448009110024300090a002 (P 12 0x940002480009100024200090400240800580009500025200094400250800941002 (C 0x699999299106b7b5c231a64908439860c2751901c83a2b76751a8b40b875c4a3a6205c44b325c318)))))
private def s208 := stateFrom [82,49,15] 874
private def t208 := (B (P 2 2405190639618 (P 12 0x320008c4002308008c1002302008b0002290008a20022820089400224800891002 (B (P 5 0x1480005100014200050400140800 (C 0x111b6115055550888a9b69bc3b604a72b45631ac2978704c3581a621589c0b62aa89374c829bc3541960c4762373)) (P 12 0x48200514001448005110014300050a001580001480005100014200050400140800 (C 0x7670777779bbbbb96866699205ccb49a7620c3585260478319a7b691a823c5b8041ca3034812315a24ba5164829))))) (P 12 0x304008c08022c0008a4002288008a0802250008920022440088c002228008d0009 (R 0)))
private def s209 := stateFrom [388,82,49,15] 902
private def t209 := (B (P 4 0x5200014400050400140800 (B (C 0x89997681a6c833321cb122884c77a0642c958b7a100b9587421ca963c2815a71c36543b52420b13a695b060) (P 4 0x448005110014300050a001 (C 0x2300003c22822c4454c8cc8a513a61b52a07c83997ab54321c8024cba875669c54814197b008197762b396b6)))) (P 3 0x14100050200150009 (P 12 0x4900052200148200514001448005110014300050a0015800015000052000144000 (C 0x99b993999b444447a7777a06229178642cab350273c5a641b947ba58c621450836ca6c05a30b1c583981178b3))))
private def s210 := stateFrom [82,49,15] 872
private def t210 := (P 1 794631 (B (P 1 565250 (P 12 0x310008c2002304008c08022c0008a4002288008a0802250008920022440088c002 (B (P 4 0x5100014200050400140800 (B (C 0x32333126158cc958265aaa0682c46a9bc8374a652075310c8426b31c8a026457b401097bcb709a93145b719) (P 3 0x1110014300050a001 (C 0xc88c68849c9994161144643720a32cb0253618a4754192a7086b891472360aa79b1530875b6ba07c19c55bc64)))) (P 4 0x5080014100050200150009 (P 12 0x4c00052400148800520801450005120014440050c0014280056000054000144000 (C 0xac0000bb8bbb377777c159b157c4036a989862c5741a30b734c85621b7a23946ac532416a4858269923b8)))))) (R 0)))
private def s211 := stateFrom [385,82,49,15] 902
private def t211 := (B (P 4 0x5200014400050800141000 (B (C 0xa31336a61c8000c471b71971ac5759c2b09a34187552310ab496836089a71cb6c780b854232b6442c682093) (P 2 4604210225153 (C 0xabbb7bbaa65aa8157148885034700c49836cba0175c07b285196aba1806573241263599182bc34a2947569623c)))) (B (P 8 0x4440050c001428005500005200014400050800141000 (C 0xc44a444c0cc7c565750a33806b79869ba42c50187b53049a781c4c5306a721671329012845b13bca69b58a329)) (P 4 0x5200014400050800141000 (P 12 0x504005300014900052200148200514001448005110014300050a00158000150000 (C 0x545055555266666444c92391813b275a90c6a97562c0314564287c93ba6102b78c3984c0ba0387c8a071b1b)))))
private def s212 := stateFrom [385,82,49,15] 898
private def t212 := (B (P 10 0x450005120014440050c001428005900a42c028c700a360801c320a3 (C 0x8333b338988682970622224b6c1a1405c723b9849b35806c2738029ab6c5276c5a04a5713b47a8190ac5019)) (B (P 9 0x1120014440050c001428005300a21c0288b00a20d028941000 (C 0xbb43bbb242222a47c76aaac45808b8276c9405a3058941a6c37b27a43c159a07c19693156c52b3167318b090)) (P 1 1318919 (B (P 3 0x14400050800141000 (B (C 0x2666bb27c049990070a7c271958312196c48a307b573a6b1c8046b904827c3c4b85905a41672b283aa5364) (B (C 0x2633a727bc4244cc690002685a6b165c30894b27a14850793bc2374c0826b989a57a045973a91b5346121c) (P 4 0x448005110014300050a001 (C 0xc756ccc7bbbbb750005797158a69a214cb359760385bc072491cb0754198aa04623b19083232a146482ca736))))) (R 0)))))
private def s213 := stateFrom [82,49,15] 870
private def t213 := (P 1 788489 (B (P 11 0xc1002302008b0002290008a200228200894002248008910022300088a002 (B (P 6 0x428005900091c0284b00a150400140800 (C 0x55b4955aaaaa721ccc22221114b0903430b71925c8a81ca73b95265ac21469072cb6a78461839b58648063c7473)) (B (P 3 0x14400050400140800 (B (C 0x3707638bc821b221333b01ba47674245a169832c0b9b6c7a2183078231ab0c68c591450a90358acab569591) (P 6 0x450005120014440050c00142800590009 (C 0x303b3332852220a4490b0054cc22ca654907b8118b3957a40c3240a5b67945c196778109a6781b13a862b98)))) (R 0)))) (R 1)))
private def s214 := stateFrom [224,82,49,15] 904
private def t214 := (B (P 1 1089538 (C 0x99cb199044414400600222c6c18a783ca8635024b197082613ba549402c816354a2b576bc79a52571ac30193b6c)) (P 1 1574921 (B (C 0x28878883393133222a255cb991704604b037842591ca4c05a79382683259716ac19a065b62c8ab5b4c797b1b31ca) (P 1 1581063 (B (P 1 1089538 (C 0x10700001aa6aaa11c116bb4c268943bb9a40c153762563a28079c40a1b786c23285943c890c2757b59651746b23)) (B (P 1 1089538 (C 0x61cccc7999a99777283a63ab3025c5847c9160b3a55a24b0c6173c976b13a28048293b3064b81b561a827184a4)) (P 1 1638409 (B (C 0xaaa4aa39025555b46bb96946c2208471b10c8253a49678a509c6312a5b9c24683529b76cb0638740c92a8c11b371) (P 9 0x1408024900092200248200914002448009110024300090a002 (C 0xbbb5bbbb20000000242286c8b16507a82c39831762a954cb029c34a678a245c971c39b76a496153a4553117))))))))))
private def s215 := stateFrom [388,224,82,49,15] 884
private def t215 := (P 10 0x304008c0802290008a200228200894002248008910022300088a002 (B (P 1 204961 (C 0x99b9999aaaaca3c57772bb0388884124263427b5c69018654109cb8729a87b321c58174a0c60b1537a03cb56305)) (B (P 1 790693 (C 0x33333331544442b01112aa2988085bc46547c9a5036b288723a91bc0634c1a629b0861a492b5a07c819927c7670)) (B (C 0x2161166b8aaa542249b4985907c0354c09a35268b10367ab821591a2b85497387a4bc921074691c856c233b) (P 1 1574921 (B (C 0x1119114b6664a5aa57732392b0c430a83c095b2471c75b08319461ba739520462b8a5ca71297c82683ac945) (B (C 0xaa67aaa9682511257bb762709c54cb64917cb8a230c53029ab714a81b637025801c3429a40793b668105824) (B (C 0x774b37759b910020b55b3cba6234ca18c360952ba4604a97c385b7905cab32156412892670819b3c1a50187) (P 3 0x10c00142800590009 (C 0x66666666677b7770c03223981b29416a0251b347c8529b037148c67021bc84387bc43951c5a0348a2985a90a5c))))))))))
private def s216 := stateFrom [385,224,82,49,15] 899
private def t216 := (B (P 1 204962 (C 0x96999995554558474004cc8218016132c37bc3596a21041269a0c548b95a0c842731674ab5b807a2601c873bab7)) (P 1 1318919 (B (P 3 0x18200750829d410a6 (B (C 0x203552ccc603a01204603817b4680b13287965ca7a1c435269b5ca2480369c49b79a7b0571a169a2b2) (C 0xcc7aaaac0010019519679733c81237b426ba85c079385307a6bc19a04673195b9082134a2854662c4b5c6495))) (B (C 0xb38588877596b96b96c9aa567245317068123ac9544ab28190c6587bca59621c307429a4c208a40b106bc13) (B (C 0x8666366b9111c828b2b3995ca73a3070a5b812634cac861b09425618b9c327417542b942a7c9075c504805b) (P 1 1581063 (B (C 0xc76c6ccbb492545249716248b0a86360b8a5379214341b0c95a82cb5718492a92a8051c5a7010376137492c) (B (C 0x339353347077bbbc14405c9582679168752ab3c901243809c7ab537b4a905c6680ac2bb826aa50112c63441) (B (C 0x2c2222136033645a0970ca098b48cb1b38724a50c98749c25ab062347c609a1058946a917a53b51163617c7) (P 2 4604210225153 (C 0x966666c66939899080b7778a314aca65327b1804c94519027c38b6907318ab24120bac7857cb6032544839b552)))))))))))
private def s217 := stateFrom [224,82,49,15] 870
private def t217 := (P 1 788489 (B (R 0) (P 1 794631 (B (P 12 0x310008c2002304008c0802290008a200228200894002248008910022300088a002 (B (C 0x6296366aa1ca880b1c29997c538490241659cba0785483071cab96a82971c0ba7853bc5b423271cb3661204) (P 1 1574921 (B (C 0xb09bbbb592a82464270976115ac17693c104856b72c43ab567281ba409127685823a175b04c8c933a9c0349) (P 1 1581063 (B (C 0x9694999547553323b7b411470238c33c1970582b6405b6271a84c953b1a472806b8ac7a128654ba9c1c6a65) (P 1 1638409 (C 0xb99999399bbb2ab0111055444026c3755c072864a9b36c94a3b80729b154802a74612a73586138c0cb8a2c45a017)))))))) (P 1 565250 (P 12 0x320008c4002308008c1002302008a4002288008a0802250008920022440088c002 (R 1)))))))
private def s218 := stateFrom [82,49,15] 847
private def t218 := (B (P 8 0x1900006200018200054000148000510001300004a000 (B (P 8 0x290008a200228200894002248008910022300088a002 (B (P 2 6631459070115 (B (C 0x9a222ba6bb488c79a75674c1613863c7284b059a1740529b3a82b89a467504016b2359057cca391830) (C 0x94443849959995c8c66222c8207b313a9a16b83245c00b42576a318497625c8b102673c57ca1b8964b0a8a501))) (R 0))) (R 1))) (P 9 0x700001900006200018200054000148000510001300004a000 (B (P 9 0xb0002290008a200228200894002248008910022300088a002 (R 2)) (R 3))))
private def s219 := stateFrom [164,82,49,15] 904
private def t219 := (B (P 3 0x1110024300090a002 (C 0x35b655531444443393311119659087c15a46b280989a56c103b25431269a7042b07ca607cb9278c1ba8bc38a7)) (B (P 6 0x48800920802450009110024300090a002 (C 0xb666660b8ccccc8babb8a3a90501c7632854a954a91b387c26cb842a97027319a83094216c71455b247105)) (P 1 1577117 (B (C 0x191141137ccccc93333699266aa7988b386120b7c5945c964708b2a1c396a04b275320a8a754206cb450a13b2456) (B (C 0xb009000b2292227b9bb177796531c9870c265b48397aa1823764bc902b76593483a56c841ca045340ca61865b32a) (P 1 1605789 (B (C 0xb5bbbb04414442000671a2171859c38932c5b0a4687c46b58231a0b402751a96ac3796195b273a4781c6903a268) (P 9 0x13000249000922002482009140024440090c002428009a009d (C 0x125222222311111113333397b8140972a68c5b892063cb574213ab9706c7b548c3a6c460ab859564ac078504a)))))))))
private def s220 := stateFrom [164,82,49,15] 875
private def t220 := (B (P 12 0x320008c4002304008c08022c0008a4002288008a0802250008910022300088a002 (B (C 0x2944444100bb23229387110c93a045ca06715923846a39271850b4b291c38578c6b71328ca75b6ab560ac67) (B (C 0x1181c11b3bbb99947c24c53a7680a0963470ab2c150715b3ca8621b9283ca54b62549a9786c26c875391404) (P 1 1577119 (B (C 0x9997a9a4222c55553b1348710b66863625b4a09c170c72a1489b6925347b18c1053b48093a1c3747c522ca8) (B (C 0x4a4544ccc8c6700333172759bc4b95b34c29017689c78a6102b34c0326758118ab672051a6325a560781a8) (P 1 1605791 (C 0xb1bbb1111442444323350602577b8ca76908b431ac27c314a958072143057268a9827a456cc053a66c9513896092)))))))) (P 1 565250 (P 12 0x380008c8002310008c1002302008b0002290008a2002282008940022440088c002 (R 0))))
private def s221 := stateFrom [352,164,82,49,15] 901
private def t221 := (B (C 0x5bb2bbb552545007623327c19000a89963b96a480237518a3c5104269b503ac217607c98141b8c47ab8214c5376) (B (C 0x66266c6aaaaaa20007b4797201333816c89418c6ab350728a2350bc7196a03527b94340b5c775194b84b521c3294) (B (C 0x94444089c12299199bbb18c7621c73c62b70985431310465b987a429bac1785ba6570c86a54532a083c3b0a) (B (C 0xa0905439c18888111363a57c48142c06a91783bb82c715639a04816a397c75264b35ba7632ba9264cb90) (B (C 0x63ccccc6a88b66546511005a38bb758720ac39b4659b234106c5ac8630a524b89417a0c391402179a822947) (B (C 0x75661668b188777079aa909bc514c4a389c274b650c06b4835972687a2b910435ac2b9527a36a29180b1308) (B (C 0x4363333272091444471a667b5120c57c0134a629b8583c9b0a612324a687b09ab2179c684ab59b8708697ca) (B (C 0xc030c003b66125555bc2ba349873590768c91a45b3852b4796a3c065293b4a114ba8270c74aa67148062c12) (P 2 4604210225153 (C 0x8888888884bcbbb19111777c3465a085b6041a29c367abc4391258b1729c03a1295463a04235793756ca62b90c))))))))))
private def s222 := stateFrom [328,164,82,49,15] 884
private def t222 := (P 6 0x288008a0802250008910022300088a002 (B (P 3 0xc809d288274a089d (B (C 0x7bb4b77754accca2a61606667c581327918605a4cb235cb6a48190b7c218604a60a8909b5234531982093) (P 2 5506854031528 (C 0xc1333331ccccc16111428b66a4a0785504059c73b216aa970621c85b3c128697b5a84b276360b28b2794494aa9)))) (P 2 2783797971101 (B (P 2 5506854031528 (C 0x88888802000071b92c3221113674639546c820a53b9157b810c6a328093214cba1a9264b4735ac7ac6b45c5b9)) (B (C 0x88c8888aaaaaa5160c44c612b111b59903ab42c6185037309812b765c8a54c712691ab97267465c3b240732304c) (B (P 1 1314984 (C 0x6999499666666285237133ccb78c048aa05031c48a29b7a24b9c0617896213c875b8b7541a9032c517435bc12b5)) (P 5 0x1600a85202a1440a85022a1410a8 (B (C 0x66a666611711b9999cb3c25a8b044304968153acb782b59a6134c619bca0723708b1549c0a5a72c08527352) (C 0xcccccccccaa7aaa888885b0537742699c4527a0968b39083764a52bca8b572136b618a32974136052b051430b710)))))))))
private def s223 := stateFrom [164,82,49,15] 868
private def t223 := (B (P 3 0xa409f28827ca089f (B (P 10 0x290274a209d282274a4002288008a0802250008910022300088a002 (C 0xbbbbbbbbb33710070a66a7a2400299344c6b479520c613856a13907c24b30689a27c03915ca82485182ca1575687)) (P 10 0x290274a209d282274a4002288008a0802250008910022300088a002 (R 0)))) (P 4 0x2c027ca409f28827ca089f (R 1)))
private def s224 := stateFrom [324,164,82,49,15] 900
private def t224 := (B (C 0x6111111666666b2a2bb89044389435c800c32596401a8b5b273a98640162b047ca84ac8597137cba435c75992ab) (B (P 2 5506858225833 (C 0xcc9cccc4888884647065996b651a75a191b7c2453860a7b01c32654c8459b623768340a23125099a2b0b37b09)) (B (P 3 0x1440a95022a5410a9 (C 0x33a33339ccccc6062b020baa5479846cc86b7a215094592a3804b163c67ba014247b182015780a3b581956a25)) (P 5 0x1600a95202a5440a95022a5410a9 (B (C 0x400a0555a5b49b83229391478a733789256a1c0bcb40912865a05b23491a662c75198062116c784acbc3b) (P 2 4604210225153 (C 0x22222b2227aaaaa777678ccb180943107684c59a3b3a80b7c26592a7c84b9655916840c3c9b104a35b15063161)))))))
private def s225 := stateFrom [324,164,82,49,15] 884
private def t225 := (P 6 0x4502a4a0802250008910022300088a002 (B (P 2 3436633000093 (B (C 0x1ccbc1111a144493357662062a5078a409b61287ac523c5ab98160c1437658b9574068329a42b37cb4903) (B (C 0x72339aa6aca4bbb24202607753acb15a1b56387402c5c397b014823ab40628c976a482480918310c67691) (P 3 0x1440a95022a5410a9 (C 0x9a1c999333333a1aaa57b8b1824c06b46034c8759ab14b503a97c1893a581b267286c07571a6c09425b120287))))) (P 1 657565 (B (B (C 0x1250586b068b08101aa052744779074235c819ba984123a6bc52681ab0c346b3caa5c31c2569b38096) (B (C 0x4cc28a1996a3aa406113240b650737a48951b0c2b50c27a8961c9a41302581b639b283c74258c39a57) (B (C 0x2b0556444426012910bcc2a530c3286157c9340b3ac467b59805469bc07a149718b5a97a7898bc6118) (P 2 4569851003037 (C 0xcc47c8c333233b020bb5412a96c0529ab64583107615730c94b8c30b4a2815692703b9a1784a481812675b))))) (R 0)))))
private def s226 := stateFrom [324,164,82,49,15] 869
private def t226 := (P 3 0xa08aa3022a4a089f (B (P 6 0x4502a4a0802250008910022300088a002 (B (C 0xbbbbbbb6577333898919ccac15903624078209715a63c4a436b057192b730649c18c9218a68521c45a25a487) (P 1 657565 (B (C 0x4c444449999c16a360a35685c283b7b5b2a84c9613779c02b1a648491ca53826301a875621095a57107b0) (B (C 0x8bbbbbb8608793c73cc6a247102591a721b854c03a650c4163b289b8971a64037639c45253a062a849747) (B (C 0x5555555cccc672a646a609a6a97112b3c128593a7b06b07a52946315c94a86073a9c178b43600420b88b23) (P 2 5506858225833 (C 0xaaaaaaaaa56b12c9c4624463795906c8a743b5c209180624987b1c3a5c24368917531c208b09b41730b87321b)))))))) (R 0)))
private def s227 := stateFrom [352,200,164,82,49,15] 869
private def t227 := (P 2 2783806359711 (B (P 3 0x910022300088a002 (C 0xbbbbbbbbb3333874528c480726492a10a5061bac4931572060153c72489ab3719c6485749a350628ac92c782496)) (P 8 0x288274a089d288008a0802250008910022300088a002 (B (C 0xcbbbbbbccc8cc00851714334a68a9466b67150c98234a5783409c21bc05721893392018ab520491772a574) (B (C 0xccccc7b3881b3b3796644215a02572408159bc3aa245b86390cc8396457b0983016a6791c2173674ab) (P 3 0x1820ab6022b1808ab (C 0x8966666669555550991a7b00812c7a426374c50289a12305b4917c8659170c4ba82c51ab046abc37b13309838)))))))
private def s228 := stateFrom [200,164,82,49,15] 856
private def t228 := (P 6 0x2502ac510a923027c510001300004a000 (B (R 0) (P 1 657567 (P 12 0x320008c1002302008b0002288008a0802250008910022300088a0022c027ca209f (B (C 0x424444a70cc0c0b7829233b91a50a501b43c587a2663a5817924c4c723b59a81690c7823b16896c97b48623) (P 3 0x1820ab604275808ab (B (C 0x3333243bb0bbbc8ac727006281945ab5089a647c329831c572a603b8706124c76c915b21946750a6804a2c3) (P 4 0x428009a009d6402ad8809d (C 0x1bbbbbbbb11511111000229cc65833704578c1926a33cba5478962b102c6a789968023a47c45a082659460a974c)))))))))
private def s229 := stateFrom [162,82,49,15] 905
private def t229 := (B (P 5 0x120802450009120024300090a002 (C 0x90c0307abbbbb77177aa35142114658b3270c9253c068947a0b7a5c1386b97a284469082c596a38c124c36)) (B (P 2 4604214419458 (C 0x60686665055555777770b00918a9b97ca69832150441a068c3b29657018b3a2357b24c81c347b24ac14ca39206)) (P 1 1581063 (B (P 4 0x450009120024300090a002 (C 0xb4888883336133bbbbb4444a165cb5941ca83627a0845632c7983b40791c22a75316a9b62058970c2170c905)) (P 1 1605780 (B (P 2 4604214419458 (C 0x75555552228222777470993b41a48ba10765c923b4c14b238607952790684a396c4a38593a60ca13c01c86b70b)) (P 9 0x13000249000922002482009140024480090c002428009a0094 (C 0x630333333566666665555b8214a8c39b041257187635c29b03654c9a72bb201a7495a298410c87c0179caba0b))))))))
private def s230 := stateFrom [448,162,82,49,15] 884
private def t230 := (P 12 0x320008c4002308008c08022c0008a4002288008a0802250008920022300088a002 (B (C 0xccc4c5c788586b562b2275a54b3943c0b97831562a31ba6472950c86274b51920896a76201a0381a97510ac) (B (C 0x333343329487966625b5224b9cabc53c9b04781a62a267950bc413765294b1081a6c0b0138a2a1460788475) (B (C 0x339bb33902250aa5761769b142cb461ca720483b694cb7a53029832a790618582147503a81c91c6895bc057) (P 1 1581063 (B (C 0x5b5535510a9ac6368038010c271b7607154ac3986b2cb869517a35a681c03942ba79402843c9a014c59364b) (P 3 0x10c00142800588094 (C 0x5cccccccc55a5528a664b1ba740937493650127ba830c26b1897ac56b48a102b4a269817940381b1098523673a))))))))
private def s231 := stateFrom [352,162,82,49,15] 903
private def t231 := (B (B (C 0xaaa73545730599b7b828045176484c6ba89315021ba250c6387a49b208736129c5c9012b3812a3cb76) (C 0x97799900000083b34b24b781a4156378671239a0c864b6b2c05a93849035c84ba2135a4c8596cb7421ac711ab2)) (B (C 0x71114117ba9ac777749c2989b53862a03c1b465879598b70263c11a7c2b496358bac60301452490605a3a8c) (B (C 0x49969994585a2640410a8080613a6063c18427ab957bc15490a829541b680ca375a2189273b2b5c7b8c37c4) (B (C 0x7cccccc71bbb776572a965110a318480a526b473914ba01265c73cb7a3165893095862c03264ba982b54798) (P 1 1581063 (B (C 0xaaa91aac9100ccc1c65561627913479406732a1cb8b4327c05a61a0c5729183b8523c65a82b98064b028b34) (B (C 0x9595993b6044111036885cb0263827b268547c3a19a239c1804659418cb6073a048bc1591acb2c6a75043a7) (P 6 0x48800520801450005120014300050a001 (C 0xbbbbb4bbb1606661a1119a2c9412ca8673b540c387a056429b6193a4785265a17908590c730432c2375880)))))))))
private def s232 := stateFrom [352,162,82,49,15] 869
private def t232 := (P 3 0xc2007288250a0894 (B (P 10 0x50801d22094482250a4002288008a0802250008920022300088a002 (B (C 0x2222c2200031c31c31a1c774a50675900b56a2c78914718694532ac2058a41c937b8963ac14bb484b768a3) (C 0x244442444277786aa8b36b6b2966c820c56084c59731b2cb12a73458947a8196b536713c09a5a83b9b317605210))) (P 10 0x50801ca20ad2822b4a4002288008a0802250008920022300088a002 (B (B (C 0x8b678c4c7c05995705b4418b41155148b6703a2c2a9346c780b8c90b4573ac062923b06a867932ac25) (B (C 0x720823aa8a408977908551487b699c4015a38627b17523064c82a37150869a5b3cc142642ab3c0c99b) (B (C 0xaa62a876884b0b4056967329533c73526c4b18a9c9b2815a460a8b4916025b0847a0514791c2617bca) (C 0x9937999baaaaa57bb5c57272c6c30815687cba01324064a19b87c29ab5347218ca524b026305164830c7b195)))) (R 0)))))
private def s233 := stateFrom [324,162,82,49,15] 901
private def t233 := (B (C 0x55b955588388829aab20b797272264acc61ca60758349b60458a2c9b358a2b19740241783cb93a0134176190350) (B (B (C 0x53999baaa034615785573b41cca26245930bc187c092b158a439ab8537601bc6877861384056203702) (C 0x33333a36c60669755c71c2799199ba84ab98c5267b1430b64351280c73651c972a495427088b10720a1c049685c)) (B (C 0xbbbbbab811c1598880c5c044937a300247196a5b8c729ca45316bb18504ca36369875c652a449027812276c) (B (C 0x577797756693059b509011aa621a2874b12a89350c21a65b4803976501a98c346302ca74c0b38cb1c4859b3) (B (C 0x8aaaaaa8cb9b888886652277c13b43249a7c36b1800763185ab49ab86c713950b42516150279c5647029049) (B (C 0x555c5150433b0020b477c8c64ab7970ab546139c82942c835b761530746c81b8a9632016ac8392a621c0b81) (B (C 0x73677772a52288888c335b5a60b3183420a967c5811b762a409c57283ca5b09901ac5443b9c5c10b74a2492) (B (C 0x33083339089957776c852280cba81a3b9c2701a854142cb65097a3975208a4667cb521536b7493b0c921446) (P 3 0x1120014300050a001 (C 0x4aaaa6aaa14443410111277983566983a5c7b2416c753016a24ba417209b35b98c1652078209c48bc2b3950c7))))))))))
private def s234 := stateFrom [608,324,162,82,49,15] 897
private def t234 := (P 3 0xc80af3202b4a08ad (B (C 0x17b771013115955ac9b9635908b226438a6091257cb208c475b196715a069b4c98c52bc73a4768a1343ca) (B (C 0x389953777733ba214ca186b9852a26b85c0a31490719b6584c39734c81a52c640109c2b64b71a05302) (P 1 819374 (B (C 0xc0777aaa9a1c11c64850031822b46381ba492c502574903a8cb7a16508b9462a193c506075987596b4) (B (C 0x7aaa8750b8770770801013b59c23735914a2b086902ba38461cab76c40128c9b64a5641362451978c9) (C 0x609000066686611211448a99773b552ac1b374062895c0b89716420614798a3b478b3a5c1239a9a248accb5c)))))))
private def s235 := stateFrom [324,162,82,49,15] 884
private def t235 := (P 6 0x1302b8a0802250008920022300088a002 (B (R 0) (P 1 657581 (B (B (C 0x775074658cb50b6aa62025c480c9b3421c987a06967a501c42878ba6502c18a3b141a3b97233124b96) (P 1 1312942 (B (C 0x49899b38a6481b44213187a305c007319bc28a645197a2436bc9ab43810c276b2527c4665a38c05b69) (B (C 0x16aaabc3c51b0b611663740530c4b408721ac5969265a41837cacb1673285985b72a71949087b39b28) (C 0xc888888c6c1cc099921012330a753964a9387b05c12578bc9201638c902317b4530a421a6427b4175ab6c56b))))) (B (C 0x7967777cccccc9bab958661118110563b283c01472b59a25641037cb97cb9615a4810b83a454a9237086a328249) (R 1))))))
private def s236 := stateFrom [324,162,82,49,15] 873
private def t236 := (B (P 6 0x1302b8a0802250008920022300088a002 (B (C 0x33633337477b111a84040b02882cb266a512ac79830b46578043962ba371bc6409808c94121b59c594a02a75) (P 1 657581 (B (C 0x3bccccc9759b70872787623361394c1571a0936852b4418ca52690bc90b867a523420987b4a662a105a0b4) (B (C 0x3aaa33a9bbb1871119948814c3542c01c5793b2a4806c034592a783b71904825172b69485a6b520896771) (B (C 0x147177721226665b8b4b9619b3c410837a542c018b6938c09a641b5726549bc08960a2cb375ac54721985a) (C 0x84444b4447388caa9c3c7730000026ab6202c438976b1a67a8b2945c348ac713059062a5b931519b051719583c8))))))) (R 0))
private def s237 := stateFrom [162,82,49,15] 866
private def t237 := (P 1 663559 (B (R 0) (P 4 0x2c0250c2007288250a0894 (B (R 1) (P 1 565250 (P 12 0x380008c8002310008c2002302008b0002290008a2002282008940022480088c002 (B (P 4 0x450009120024300090a002 (C 0x43444941111111bbbbb3a338097a971c68ba20340cba487625141b368592c852607b9253746023c5ca679ac5)) (R 2))))))))
private def s238 := stateFrom [321,162,82,49,15] 900
private def t238 := (P 1 1318919 (B (P 3 0x1820075082a5408a9 (C 0x9c5555579999973770ca383aabc468b5421ab7806c9b740912ac83597c013a2663a8410cb523051242614870)) (B (P 4 0x5202a5820075082a5408a9 (C 0x998b9992aaaaa22134b144b75c05b6c9cab678315245670ac48b329a2048b163531024741c308958a2937667)) (P 5 0x1600a95202a5820075082a5408a9 (B (C 0x6aaa2aa87988cc9c34954272b60724a08c27b56439bc163942750a8c6479213b5301970b3a6a8501185c319) (P 4 0x450005120014300050a001 (C 0x7b4444444827777188081c0b35c94a3b57916c206c03a7b1592478129c0351b85029a64ac536269a7b3608a2)))))))
private def s239 := stateFrom [321,162,82,49,15] 897
private def t239 := (B (B (C 0x999b54c020a624a25cc659375b0a6139702c58b43c5984ba201904ac62587482b131876c18b613074a) (B (C 0xb781b599196555aa2771862488935426c01b397ac0ab7368421b95a781203c6a45047bc632a5910cc0) (P 1 1581063 (B (C 0x27647839198864224336b81ca53a1a967052bc34c829340a56b79823b64501c50b0bc14b51267a0947) (P 2 4569851003053 (C 0x9b11111399c9935334c042c536b181635297a8b0ca5b48c26739193b45c28742670ac70826aa09c570a8b4)))))) (B (P 1 1312937 (B (C 0x23a9b40449555502c7caa023668ca653784c92b116209583b47b4520a7c9873014ab157b913a4189b7) (B (C 0x6606638989c333c015807c984b9aab72153c640823c097485b1693c5701a44b12571465a5b2273a02b) (B (C 0x3aaaa6502635443031255b02881bcb81245360978790a412653a64395027c56902ac374b7c96791a84) (P 1 1089537 (C 0xcc725cc0000001114b5b585763aa30398b7ca2145a672419b583c01b8256944078ab153b62167c9289944c)))))) (R 0)))
private def s240 := stateFrom [400,321,162,82,49,15] 884
private def t240 := (P 6 0x48801d120a9250008920022300088a002 (B (C 0xc0c3ccc455507007171b11a19ab46a23851a62c4b507392495bc38607c5094b71681b73a8206b76931c2a829) (B (C 0x2666660789478578557844440ca21b54bc69315a278172a6308bc960c453789a4289ba1a3c5013bc99721) (B (C 0x3733333459975ba505a5648a79b86124cb7682a9350192037cb56a39b7a65028ac608154cb09ac1240c48) (P 1 1318919 (B (C 0x979b9990b00bc27bcba8c3323761884004819357ab2c1475a9368cb902678bc5331ac265c56a13a2944a25) (P 3 0x1820075082a5408a9 (C 0x4000600a3aa936983588b6745c2240c58ba1923672a957431b8c0a958b36717c438921b65cb1a78b60c971))))))))
private def s241 := stateFrom [321,162,82,49,15] 872
private def t241 := (P 1 794631 (B (R 0) (P 6 0x48801d120a9250008920022300088a002 (B (P 1 819373 (B (C 0x64a446666662252aba0990c273589738793a65c24b0357941ab20c465c09ab188bc214b015a170b384c81) (P 1 1318919 (B (C 0xbb4b0500503633687868362c4b17c752a4c063879198cba314076b5317c684a216598b931a29a55429a2) (P 4 0x5202a5820075082a5408a9 (B (C 0xc85116bbab77857458aca6530c296045b83971ca9b831c250741b746c8a23637a07123464ac29b1908) (P 1 1089537 (C 0xa3aacaab88b8831b335c7c50672193067cb549a1861240ac85b9a832715c9408b2745539c46a0697461b32)))))))) (R 1)))))
private def s242 := stateFrom [321,162,82,49,15] 871
private def t242 := (B (P 6 0x4502a5120a9250008920022300088a002 (B (C 0xb00011116466b8aab569549a48c77b202185943c6ab374cab981650168a5b79c5869c3aca321423530972) (P 2 1306345652402 (B (C 0x132b22211b16bc6b87758ca96bc4730c46875a21b39986a23740b121c675b80a93ca475042519890a8539) (B (C 0x99999992aab1c72c8c2010777386a16383159a7c6b246a4093b571c9a4521c8b77652c4b038c2b5b401504) (P 1 1312937 (C 0x4000028a853a52bba2a4ccc3b7167893b61405a2c174c36925ba085b24a6c7cba5289613519839294c7861))))))) (R 0))
private def s243 := stateFrom [196,162,82,49,15] 869
private def t243 := (P 1 657556 (P 12 0x320008c4002302008b0002290008a0802250008920022300088a0022c0250a4094 (B (C 0xccccc922b2229100b543a31b976930865a32b74c167c381a9542c204b13a97b154a827a4816054c0568760) (B (C 0x1211911cccccbc696598957702b8a6a38251b946c7048b76352191c62579ba4730abc5407519a023468a384) (P 1 1575091 (B (C 0x44744445555c251a9bbb7c6610780093cb712845a608163ab52c7451b768c29ba12953384976aca262c933a) (B (C 0x822322200057008584cc47a765bc9c5b4621a07c8369b1a320874208c4a571975130ab4382a913ba6879b14) (P 7 0x1140024480090c002428009a00946202cd88094 (C 0x8747777772222c222aaa449105b3762510ac894b1506ac82b9472a43bc5098cb1690a34791ba3690886c5634)))))))))
private def s244 := stateFrom [196,162,82,49,15] 856
private def t244 := (P 6 0x2302cc8a0b32302508a0941300004a000 (B (P 2 2818119960724 (B (P 1 565250 (C 0x5575545551aaa00791c1c888343434942607629c260b53a91476071a8b53945a07b81c398ac924b1364bcc8b1a037)) (P 8 0x2902b4a08ad290008a0802250008920022300088a002 (B (C 0x788c888757077c9c1ca552262b62369b735a14b8690c6ab25493c10879b25ca4123091644180c3a50a1743) (B (C 0xa444944ac888a9a7b96c65237216251968c03ba717b4c59a06348ab3c962030852cb5743081c690ab1) (B (C 0x97499995256825b78a0a21cb6a1a61c97485032a31b8c90254796b742a0c83026b85074c31c4623b84) (C 0x8cccc8cccaa8aaa333b2b100978948958416a3b704c52942c63a59b87ca3590b1729406753b11b6205270a62716))))))) (R 0)))
private def s245 := stateFrom [352,193,162,82,49,15] 871
private def t245 := (P 2 3332924645524 (B (P 6 0x290008a2002250008920022300088a002 (C 0x7777777779600969696934444ab28a51c2786a324109b5a210b358c6970452b961c4a80c1593583bcb30ba63)) (P 8 0x50801ca20ad290008a2002250008920022300088a002 (B (C 0x22257224447449757535c88886790bc30b9a5486127364b189a753c24903857a18610bca613950caa1b420) (B (C 0x88c8808932021606a6063975a2b62b9a573016c4418bc59a730829ac36075342a75b745c11c40148b2) (P 1 1574921 (B (C 0x900080c4584c33382b6551a75b3a473125980bc617ba92c60380432b586ac961b42506297178acc794) (P 1 1581063 (B (C 0x3332b330266600a77cb2154c7215987a4b536c205471a0b328c3607c12b49c6910a88439b6ba94a889) (P 1 1605812 (C 0x33333303722c222abbc5c5a56b7480894a7b1653c062509ac41b332b48ac517b516980ac64178919c2a7908)))))))))))
private def s246 := stateFrom [193,162,82,49,15] 856
private def t246 := (P 6 0x28801c9200924801c8a0941300004a000 (B (R 0) (P 1 663700 (P 12 0x320008c4002308008b0002290008a2002250008920022300088a0022c0250c2007 (B (P 2 4604214419458 (C 0x600040a885898aba7b6b7521c9131ab5296c8472c085a91b6408a675b43c735892b2c634974634a0317c)) (P 1 1574921 (B (C 0x8b68888abccccc79a69b96574a1b5501c96a3b2857437c81269ab8cab6792032049a71348016240123c7053) (P 1 1581063 (B (C 0x717577722b2a22ccab115b3a64513968015a27b94c4c7803ba59172c1b65a09b6a423864c038509497c8038) (P 8 0x488009140024480090c002428009a009464002588094 (C 0xccc0c0bbbbbbbb877191764c73bc15048a964629a510c380b712896a51a892357467a3548952334268a9)))))))))))
private def s247 := stateFrom [162,82,49,15] 842
private def t247 := (B (R 0) (B (R 1) (P 5 0x920072282504c00012800062007 (B (R 2) (B (P 1 657556 (B (P 6 0x1302b8a0802250008920022300088a002 (B (C 0x59999995255aaaac613127a1761740cb88b73951684c200c42976a13895acb21846a6704b10c63430b3223b5) (P 3 0x1300b14902c4a08ad (B (C 0x222b22215559001a47899aaac1b86b83a319b2560c48684c90127b3250a19b8c4a90467c370645ac6774c3) (P 1 303280 (C 0x303333333171100b9522567bbab0c6798bc603785142aa854c0261973102574b89b219ac75424c6a1c54b8a698)))))) (R 3))) (R 4))))))
private def s248 := stateFrom [148,82,49,15] 904
private def t248 := (B (P 6 0x48800920802450009120024440090c002 (C 0x62b22224c44944c66660c519003a9b265c078454897c61a02246cb79813537a81c152376aa837b04b8a93b)) (P 2 6614284765193 (B (P 3 0x1120024440090c002 (C 0x7022222763666653777555530bc1c9c856217b3a4b120845673a2675394a18a0634599a048b1b824c7193ac98)) (B (P 4 0x450009120024440090c002 (C 0x5a7cccc58818889755579993b2434380c19562b7b1903c8256ac8597610426a20b942c4ba76b38a15460a107)) (B (P 2 4690113773570 (C 0x121b112373b333aaaaa77779950824259a8037c46b06c7b843a9123a79cb64853a807c91528066c0b454c91b26)) (P 10 0x4c00092400248800920802450009120024440090c00268002190009 (C 0x335033333bbbbbbbb444440ac809b4a8357c2127ac31684593b47016a8cc652491a821805976051979a62c762)))))))
private def s249 := stateFrom [352,148,82,49,15] 902
private def t249 := (B (B (C 0xbb18b4777724c05825663a419a763a51b608c247940a7c2b185b7426358c00c139852c3365194c8b20) (C 0x11115188547997ba782886c42693cb762094a182640c8a97b50189a67b53815a437b32c9aac7453b352b)) (P 1 1376265 (B (C 0x8292822154cc718117779a940b830383ab2950c674047b12a596c2c17954ab60c76b156928a5ca493ba6431) (P 1 1574921 (B (C 0x5a1aa1a547775555082283186b39c876b3c0a1459893a4126c085a752348bc0296704cb0129673a1b749402) (B (C 0x47b344488086aaaaa501bb253762424c95623a870b96ac30b751248a1b35026178ca50391bcb5079c9896c1) (B (C 0x3c84444bbb2a333339cc97290ba5403526ab0c89710b14768c2954b3c76912a758a61997358016822865ac1) (B (C 0x4aaaaaa38999228c58446b632cb15bc79a4312b6500216978534ba924638b15635108740c76a97c3c714809) (P 4 0x450005120014440050c001 (C 0xb5bbb7bbb4444430070089827c317c60924a3851a8cb4590136b40862791325391c0a486957aa216c675ac85))))))))))
private def s250 := stateFrom [296,148,82,49,15] 896
private def t250 := (B (P 2 4982196799496 (C 0x14111114aaaa64494422250955955ac873bc47bc6510382a827c3ab56901a423c950b5a67083802936120b78b9764)) (P 4 0x4c00212400848802120808 (B (B (C 0x20292333384144babb77a6c120715c329687b10a6a7b01834c9231b70a985658cb64b595ca09582a34) (C 0x9aaaaaa5696695c51b202bbc44c861213746ba835910c8126c90b543a652b7c03148b07257a83c0049b4597c73)) (B (C 0x82555956cb9688808cccc7712093313a75c026948b408a1976bc5568c7b1903b26c4a32740a54719ab641ba) (B (C 0xa2caa6a7b0007c777b3bbcc3518461c48315ab92061582607ba43a07bc53698b2790345ac9203869941c822) (P 1 1576968 (B (C 0xac99999ac1114aaa42cc42276cb0b22b6739418ac5086c15a3b4791ac267583b3714509530881572607a834) (B (C 0x5555355b69990bbbb18001186472347cb296814a0346ac50b983259b01a8327a2907c11058c3674892bacac) (P 2 4604210839560 (C 0xaaaaaaaaa9299994bbbb222155437c0ac972b483106641389250c7a9b25078313701bc628564b8c48610c935761))))))))))
private def s251 := stateFrom [296,148,82,49,15] 863
private def t251 := (P 4 0x288020a080824802491009 (B (P 5 0x920a4244290920022440088c002 (B (C 0x99999394434b222c80aa7b776441536085aa502637c4198180742593bc942ca76830745b2c1ac16b38a1b7601) (B (C 0x88884887ccc393394b059bb61767a6154ac71a508b46329a93c58026b48c3627945bb73026529011b4237007c) (P 3 0x12400848802120808 (C 0x2cccccccc03227bba7899718784756b5196a5bc928630746910b427583c2b974831a75a6318400ba524383041a0a))))) (P 5 0x920a4244290920022440088c002 (B (P 3 0xe00a448802120808 (B (C 0x72bbc7166c770c825122a7049b64740a3c9851b293840c21a5bb6712a35c85a18929503b10a683a46c) (C 0x7c4cc0c777777aaaaa49944b68386021c1a8204c967b31691b57432c8c7a943b512865a30b2b9a54830956038b5))) (R 0)))))
private def s252 := stateFrom [290,148,82,49,15] 903
private def t252 := (B (C 0x5777477333c331999004bc1c5a58241a6252c0b796483161b7c20394a739018c4ab539a0b6492178860ca8655bb) (B (C 0xc0001047727c4444c2ccaa28ba6969b2a8651c4308ac50143b72074ca32569943571b1b85037b2a8195629) (B (C 0x6366c66477c144c443b338857c09b06a197c0b345209a51284c3b674385c291b274a8535268812a0ab69951) (B (C 0x855555c8909c1b888111122409ba4b2a160c37589b79540a8cb16598120436c23064a73217a7b9c58a646c3) (B (C 0x400a3004cacc54a44555511a93877b398164a502cb8c507b9241a0c4512ab679627351238061c3b89ba2684) (B (C 0x2b1111166a3922222cac4bca605478b5c28613094a861c05297a31624b7a309a4970350b45c1359b93b78ac) (B (C 0x4555655a0877c18cc144486013824bc9134026b87a20157a43b6957c410863b9ca7328a92c637a90b65290c) (P 5 0x122001482005140014480050c001 (C 0x9b999a9997444442777622358aa406b81c7952a5319abc8702947231a8c6cb782514005362834c5160cb10b)))))))))
private def s253 := stateFrom [290,148,82,49,15] 897
private def t253 := (P 1 1188021 (B (B (C 0x7b4549025399597577bb523c6a8c2c173b6980458367a419c0b4397b25a6120a69b084142a01386c57) (P 1 1575094 (B (C 0x4a24439bbb9a339965878213c4b5207c61b54a8916a5b34097c4b39a287c58c9102068770182c6a657) (B (C 0xc35552c761c3703ccc337a20bb643a895261b7c4ba5948c0216560c3874919021b2a8031a485687199) (B (C 0x70060338b194849899778cab561cca30b456219852406b1a87303497c86218954b729a5ac620327134) (C 0x41bbbbb5449441695191166a2c077a18062a597cb3368bc02459ab4516a90c72785c39cb31a034082586398)))))) (B (C 0xc5bbbbbcccccc53335550aa66146947800698b4ac073154a52873b0c1bc35a61782639142779a328b16a2410862) (B (B (C 0x57bbb2522c4a645a54a9a1c3843a23c9b61504a714b0c896a75b26597ac80068297803615c9297b704) (B (C 0xc15450c1302349c3ac37382b5a8228b475069c13635a91804c7509c713a4b7069ab89762c6161044ba) (C 0x7971777bbbbbb21aa21221519c3c9538643b5087a9126c5076b8a9137ba2541860c902a484a2361c8953704046))) (R 0)))))
private def s254 := stateFrom [290,148,82,49,15] 896
private def t254 := (B (P 2 3849054978229 (B (C 0x1333311155572c279b890cc71a8665a168a32c79b04a2890b5c47631274089cbc40b9b3942740586ac37b) (B (C 0x5ccbc5883824555326343a2471a42a36190b4c8796ca07583b1c852413b708970207a29b963c156b60) (B (C 0x62c22997a916666114cb701a55082016c83b497a571064c938b296187cb34a4b934b3ac273b85c72a8) (B (C 0x5aaaa4444455bbb87766851627c04c256ba398101367a852c09a45760839217b463291809a8c19340c) (B (C 0x946932a46a5228246b464503b785507b39a284617134cb69a089a2b1c4683ab02c01c895c716027391) (C 0x515c5556777b7a1111aa4cbc909b3a3b064c5719823320794a81c6571a82cb94980b47a61832c2054b6c8264))))))) (R 0))
private def s255 := stateFrom [290,148,82,49,15] 893
private def t255 := (B (P 4 0x3802dca40b72822d8c08b5 (B (C 0x632b6ca1b17ccc93aa33b28047c0a453120c8b96094386517bc61ca32b58981a7429658750abb644a9) (B (C 0x45c1166c86449447aa78c592b002b09125a6437c374c92581a0164a7c98b2a386b5ba9331087c18b63) (B (C 0x8b2448679c68888b26bb2a3951c0053b789614c235ac42b98674786ba29011a6794352ca032b70546c) (C 0x2222122700700aa7aa5bb1516673b9c26ac17b93845853410697bc20ab5419c3b3480796854a19c50862483a))))) (B (P 2 2818262712501 (B (C 0xbbbb707007a8aa959cc814c3526662a3729b8051c663958bc7201b0a9c485124a958b31a8cc1401744a9) (B (C 0xa5965a3020aabaa83386b9714b04a1b7394258c04196c057b2850a389b67c7c82386c1559c0127b316) (B (C 0x871c680525842880004421b7a953234a0918bc57b91c486a703c5804129a6b702a7bc641536932cc69) (B (C 0x45b8b46662c51440025519352b393ac06928b175925b84a076cb64057138271a06a17c8c983074aa8c) (C 0x4444244666666aaaaacc53907b87159976acb125830b8c506a432746ac30128517b5ac3b832093089224179c)))))) (R 0)))
private def s256 := stateFrom [448,290,148,82,49,15] 889
private def t256 := (B (C 0x88888072a06666bbbb57c402191c2a035a295bc614830a3b6ac8901458a6bc72514c793621194894b3032775) (B (C 0xb5555851bbb666620c420393c9c18b4a8a0a16b937852c37215b6ca845b6c2108793c02964c705723013749a) (B (C 0x3333333b8b21111786ac8c078b4b50976a1b45160927ac89650321487a3b16758c02cb8a2494097592cbc4a46) (B (C 0x4404a4429a90bbc558006bbb7752109c1cc7682ba5319019062ba485349b5026a38b72831535763a8c947867) (B (C 0x737777755543b09bc9b8b981862231846a4c1b0852349a660317529a4b75328abc09829a15cc2b476c5160c00) (B (C 0x666668600007357311c83949728412b0b78c9a5134645a1b97263860517a38299031a2cc45308a45cacbb) (B (C 0x81111190588b59a57a52077c7bc8332a9cb406728a15361cb8a2570184a20576974053c2ba96b619c03469) (B (C 0xb7ab777b393ac40104aa652582a3480a58cb239461084653179c2b7320a619c456c1239071a69195bcb5c) (B (C 0xa550555404403761170c2a82c9bc81b939b64271c0a8815c940ab625431620cb7a36874c972362a84a0533) (B (C 0x8bbb8bb6072893cc5c020482154a3409b76528c1a12c8945067b79c260513534c9673bc7a0616903a7) (C 0x222222222338b7155a18ac861a1749a0c29c4376085b1037b41896ac235a76184b106b754895a96946850b3c3b)))))))))))
private def s257 := stateFrom [290,148,82,49,15] 885
private def t257 := (P 1 573442 (B (P 12 0x4300056009538025470095190254608953802e4a40b93022d8a08b5310254a20a4 (C 0xb99919953bbbb55555333618a10065834c0b6a12702a149367bc9b53c714a27a850c46289c1b27437ca642)) (B (P 4 0x3102d8a40b53102e0a40a4 (B (C 0x15555111111c49988bac06a672c80b0832c564a901b795b234c6a0519bc0426a3748c79b2a86a23753493) (P 3 8073689213239167160 (C 0x419444488c8889111199997252c5baa6b079c1485263ac305814692481936275b2503b8a67cb104b327ca3600)))) (B (P 3 0xe00a4310290c08a4 (B (C 0x16c1509c4033133a99aa48b6514392ab65807c418754bc160a26039ac4b578920ba782627bc90c1523) (B (C 0x88c0ab9959bbbab2772568743c647430ca619b253b6189ac20489b72c65a1912057381a5406201c3a5) (C 0x4344244bbabbb35333c112c211a860959063c4ab57127ac621345b04b31ca268917b9c80805627a5924789037)))) (R 0)))))
private def s258 := stateFrom [392,290,148,82,49,15] 891
private def t258 := (B (C 0x2a242223767aaaa5c35841169b30c4883b5a02187964970b4c51a8627a354c610196b30cb95c175296708a) (B (C 0x27a7777c66b8888accaa48900621bc5134157926a08c35cab9328160768ca9403b2048b160349524a7649b5) (B (C 0x55545559c023bb2302774333a99c8a641646c8059b213aa8bc16539705cb37480123912b0797a67a84c4b029) (B (C 0x661666a777a3333bcb995c3c98460ab1434750ac28b19824b609c1a5673b91502ac9b0358982057c2281a53) (P 1 1130682 (B (C 0x1caabaac099c56cc3c53b11150762873576290bc1843406a7193cb8a98c50b3261894275a3b4401295b468) (B (C 0x9599999bbba56a545148406360ca221747ac06b521832c89701563b9bc530486a628b314074534898c16a3) (B (C 0x335533366260b74447805a14a908c9c597028a3c61ba8b3924076136140c82b74ba6920571864513b2751) (B (C 0x425555528827447111079c6a33601c695384a072635b0ac42975842790ab3a9c17b8b74c1084865b92) (C 0x6666667664999b333bbbb11088854c27a35107a9b4c28cb5490786a1693b1a07828c325940a413c18905207ca3))))))))))
private def s259 := stateFrom [328,290,148,82,49,15] 889
private def t259 := (P 2 2783932195000 (B (C 0xaaaaaaa255c299294c3483bb6444623c0712b5689140ac37c41a56b380a52648301cb4702983981065b785cb1) (B (C 0xa9aa8aa94549999987161cccb51105b27300b72a549c18626174a8b95ca49c601837c13542b06586b843a2237) (B (C 0x744544477673abba889a9b35c61106b2c5918370a4012857a6c9347b8a596c1890ba32c49a352027b3b8) (B (C 0x110311122226666b5908a4a47c09988ac6304279b1879b531824c0126503a8494275cabc6057a43bca53b) (B (C 0xbbbbbbb422519049659981871075a030a59b316c742ca37259b486b2419873051c240696c87a82c4686ca) (B (C 0x55595556186aaa7cc728074c14829b00b12c46a897348a1359c76b56ac209837c673b2a314095481027a6) (B (C 0x3c1ccc451556aa46842023a26b9740b0b761ca54238967c28a54b1c5a86120743509a828cb99320713138) (P 1 663740 (B (C 0x366666184893333c55cc7908172b0a8953b214c6b21c79a83546895c470217059a4c63a4a0b21ab48b) (B (C 0x3a2777754588c882aa22c304191ba94267c3501b08c96374b52758a26c4b13510c697860ab24b9c658) (C 0x88a888c885000595559aa94116c472c5647203ba1c9304c8b62917805a92147b91b657c326ab33ab04721053))))))))))))
private def s260 := stateFrom [324,290,148,82,49,15] 894
private def t260 := (B (C 0x7777777104011111c3cc49b25cc56a8360cb6a358270499a5b70123687018c54a23bc531849c822460a9bb29) (B (B (C 0x87888b09062936692964b81ac70194c27a6b10531a38b7c062480362795ac62539b54a45c025a43) (C 0x62ccccc0636003003539398bb12819a517675a4c820b1910c8ab59473c6084b39a5b28134a9724bc56762a24)) (B (C 0xbb42b2b5888c455c3c343a1604170770c26a5b483968cb1a90523285c473a91a965130369429a88752bc) (B (C 0x5090000c556197497172731798c60ab7a692b31c84538205496b1c05419b728674a31c2c48b853a623b1a) (B (C 0xb355555b2423777938490c6ba681715670943b2a8c1a8c2b396405b73904ca8c084296a9535204ca1607) (B (C 0x939799c00705542372bb722c81c3618210bc854a7368146b759c0a9053ba764226b4a5ca83591b7a04c26) (B (C 0x333b3336ca19b219b099b727c6a884cc8a532b1076478b41a536923a209cb54174960156029570a758124) (B (C 0x5455a55792478770a4009ca314619c756b324a1812ca760b385527409ab633c9b680b832c890859127) (B (C 0x868a88801c7b777b969b910543abc518a062479b379214b06a58176ba924c542c90307431c69c82a56) (C 0x8888888881454111167397757aa3290c8b93a457216ca420691c37584197052c6a352c06b1769bbc452a3064b))))))))))
private def s261 := stateFrom [324,290,148,82,49,15] 885
private def t261 := (P 1 573442 (B (P 3 0xa08b5310254c0895 (B (C 0x30bbbc3530ccc0405567267944b8a7658bc10a32494165b23c08b3c0a8527161c799a02328562a91) (B (C 0x98b44442a11222ac2c03a8b75647a8061b93c557ab3601c290412ac368b2193c31569c574b887) (B (C 0x77777004b3133c4b12369546b810838524791cab654a79bc0812703ac2469b9abc1536c692a230a8) (P 1 395413 (C 0xbbb1bbb799987277c5a22543c50381a548ac2b769303c2694b78a1b975c1206a40763925c0689a1464318)))))) (B (P 1 802990 (C 0x855555520882222b66a797cc773041839a730498ca16b21ba6052c38958267094cbc7462911b56c04a3b3a17)) (B (C 0x111111137203343364664bc2888752aa9a4b7651c0a398a35287690cb103c674859c849056b82479c0605b23) (R 0)))))
private def s262 := stateFrom [290,148,82,49,15] 866
private def t262 := (B (P 2 2405190738107 (B (P 2 2758128836772 (C 0x6666666c700ccccc19b37b99a441402a8878c214b5a693401526a9cb860c917352a9431572b345a903757b2b)) (R 0))) (P 1 663739 (B (P 1 573442 (B (P 1 663716 (B (C 0x45555c2220000c1c380878b63c199236a5b7810429b6728a450c1520c3981a7410786b3aa463b547a) (C 0x5bbbbb52225acccaaaa813c587730461946410293a7c5830a1c97482bb2ca718069c7396a278b68504605125))) (B (P 1 671908 (B (C 0x72bb438113224a54a87a8ac3955b961c560b42a738902c8b674a5b123a8506478c1ac490167902781) (C 0xbb1bbbb3c3398861116207888700c5244a3b5421c0a89374c53861209ab381ac027680765a909619c52b5a477))) (R 1)))) (B (P 1 573442 (B (P 2 3367879975076 (C 0x8cc8ccc8711aaaa070b47895917895bb33c5b48a6017939a04871b526c1a046723b5162940c6a22067129453)) (R 2))) (R 3)))))
private def s263 := stateFrom [321,290,148,82,49,15] 889
private def t263 := (B (P 1 1122313 (C 0x6896666bbbb333339997a82c88a1870a45c1352ab9684047951638a2b6b390ca752c8b140a127364c97c2524)) (P 2 4741682765833 (B (C 0x141a111000099a99a3a3a488844354cb270465ac173928079c15b63a02109285a3bc842c76b59b686273641c7) (B (C 0x57677c745b516b41b363b1221a68c03ca96025347b82085a74963b754160b38924b18ca793ac9a285904c) (P 1 1312777 (B (C 0x8a888887777000049c55b004c3991683941572c6ba6cb47a5012387045b9c120ab4357563a23ab68b12a) (B (C 0x3a888886623c2cca2a2150036394b592918045bc73abc48367950186ca0521470627b547ca913ab8b04c1) (P 1 1376265 (B (C 0x8b0b6bb846878883336264579c2abac725489130520c68a1793b98374621c4103759315a1b069c0ab2) (B (C 0x99549990cb800005835b1c675147a6c23b4091587031c98426b9c08541ba2612a8b3a962cb47a63372) (C 0x4444444441333518115a5bba670c62ab4635c72918ba250ac8b76394315b0a9c77b091ca28689c90873321675)))))))))))
private def s264 := stateFrom [290,148,82,49,15] 865
private def t264 := (B (B (P 1 573442 (B (C 0x111111168328230a88a457708b0c4529c473c06b5a182c20b91356a71b2396854aa78b496735ac670462) (B (C 0x88c888805717a6691294b20b5673ca8b042197ca633620bc49715807c1254a91b29537ab453908a21) (P 2 4742441935038 (C 0x881188888b755551cc707a97c971a69143009bca2854761a25489cb617865c0b7432a76c4950321b362a042b3))))) (B (P 1 573442 (B (C 0x33433336600004cc81056659b475cc1ba3514972b06a82c74ab86591360c8917ba869072529817232b5a) (B (C 0x77277778c335b622083980b935b62141346b25c1a980a4610725c987c326890515083ac90ac9aba748c) (B (C 0xa5aabaa4795559c11c24c38166b863615a4cb709287125b09c4aa35914c2072c03b9890047b3a275) (C 0x363033333128666882aa9a4b099bb1c0476534792c1b05a8b1ca94578203168a79c5249b0ac2858b13c754a296))))) (R 0))) (R 1))
private def s265 := stateFrom [148,82,49,15] 860
private def t265 := (P 1 593928 (B (R 0) (P 3 0x9400924802491009 (B (P 1 657416 (P 12 0x2502d5408092442d4a4002288008a0802250008920022440088c002290020a2008 (R 1))) (P 6 0x230008d00092c0020a4008288020a0808 (P 12 0x380008d0002310008c1002302008b0002290008a20022820089400224800891002 (R 2)))))))
private def s266 := stateFrom [280,148,82,49,15] 888
private def t266 := (P 5 0x114009448025110094482fd11008 (B (P 5 0x1808095042a12400848802120808 (C 0x5c5555b777777ccaac211363828a03b954a1682c90b303a148679c257c138269b2870416930c64b54206a51b4)) (P 4 0x4c00212400848802120808 (P 12 0x4880052080145000512001444005a0008640025600a8604021808095042a150009 (C 0xc33533333b050006bbbb661429a9708a135c4622834ba6075c30b6518a49c192b46a7741296802c5c75a987)))))
private def s267 := stateFrom [280,148,82,49,15] 859
private def t267 := (P 9 0xd00092c0020a2008282020700a82480249100924402034095 (B (B (C 0x74715222222444b4999880a0701c3c3138c9a75264ba297064b38572498610bca0b6516b4588356a5cba1) (B (B (C 0xba2bbbbb5037730033a82495692134c9a5876b48765c0b193ab703c2986014a1683c82514c710) (C 0x888b83aaaa533333411b47507cb1412b7364c05289a2c1a58093468a3149bc60796a4c09b256205b78965)) (P 2 4982947586239 (B (C 0x83828476666394133339299b7c5b11c7b5c084621395a361b48092864390a2c196740a7052b2785abc458) (B (C 0x84622111b110553aaba0b88c78a23c2c7a4953b1067a9b5813640215a046b938095b73c4656829270449) (P 3 0x1600bf5102fd408bf (C 0x82555557c8881c22229ccc9ba7a3141b34502c78a966c29a783450582c90ab41a37b0697609b385b64410b63))))))) (R 0)))
private def s268 := stateFrom [224,148,82,49,15] 863
private def t268 := (P 4 0x2820209400924802491009 (P 12 0x310008c1002302008a4002288008a0802250008920022440088c002290020a2008 (B (C 0x5505555b2226226c483800c6b7481151849b632c7073c208b14a652480a63c9acb9476b750a9870396a3a9c) (P 2 6614284765193 (B (C 0x388888c3c6cccb04373555b274397b1c48230967aa41762c80398c0352b79425a9b1658069aba61ca064b1) (B (C 0x77a7775bbb3b8bccc611aa8327963129c7856b13400645a1cb9387bc1a2348502498b32c9056a4196045c08) (B (C 0x212c202515555a777191344360ba8b085792614b3cb36c79421a8257146390a6a7c89443c8029b130c5a7c9) (P 4 0x4440090c00268002190009 (C 0xc66666666ccccc9cca0033342ba78598a73b025c417b6243510a86c032ba915318940527ba1084527942194789)))))))))
private def s269 := stateFrom [290,224,148,82,49,15] 891
private def t269 := (B (C 0xaaaaaaabbb6bb67762886155524c083c29b98c537140620c89412375aab758c6134543706b10479320812b49) (B (P 1 788661 (C 0xbccccca4655557447a797bb2b99613a2a130718564bc2985c6b09a472c54692731ab9460833902781504c3b8)) (B (C 0x5bbb5bb666656004aa217205911859c8cc5c38710a4b628619732b04cb60a17293401a84792b4a375a320973) (P 1 1188021 (B (C 0x4144444555555cac33c6c2aac80168b399870345b12ac75628a031cb450329c6baa1036b8127bc9769a7892) (B (C 0x3b88a88333333617a40acb6662519244692150748cab259783a14c083640c7a516b1079c0c2a87ba6599bb) (B (C 0x66a666980b828cc0005a538a49153186a7b095244091267cb5a6bc0a35297bc3241734ca7702b812c1) (B (C 0x9191899554537778bb8241c03a6abc418635972a052137964c8157b2486a3c7063b2b98c00462c4b5a) (B (C 0x5bbb55544444111a8a082b79a6a9b9a63520814c6407c315289b41a0278c30218c76b1532c28370496) (B (C 0xbbbbbbb6c1669904a08815963748956a482b370c23b150c6487b69c871a30a1509c459702c28423ac2) (C 0x333330000aaaaaa8881221911437640b3c60b7a89124bc6752048913a824519761248975ab98c27565ccb95cb)))))))))))
private def s270 := stateFrom [290,224,148,82,49,15] 866
private def t270 := (B (P 2 2405190738107 (B (C 0x22555552bbc88cac91277b4a624960a43a096128374cb41397520cb85b8a91376c7a68c405019b73816a) (C 0x11111111899997775c4565266558b092a80603604a27b58c91ba8492307c519723645ac2507c9b38c74bab3a4c8b))) (P 1 663739 (B (P 1 573442 (B (C 0xb99999b871b55883a724b77cc28130365a680c7923b412351b7c4986915847a0c347c61a02ac9ba5a4b0) (C 0x666466666bbbb78252101121cbcaaa395c39a00c59276ab481a9513b8c2476b724910381ba82370c4783548507c4))) (P 1 573442 (B (P 3 0xa08b53102e4a20a4 (C 0xcc8c6cc03333300078a77959996328651b032b874601a959a7b0c25186c308547b1a932164725a4618a4c9bab)) (B (P 3 0xa40b53102dca40a4 (C 0x99cccc0955555360111a3926225b9074379817ab52634c2b0c71a4683c561b43a7025368a4b81c4a218a9608)) (R 0)))))))
private def s271 := stateFrom [290,224,148,82,49,15] 865
private def t271 := (B (B (C 0x2222222220bb644bcb968c8b0487531715a257896a410bc7140c965b83236480bca165a4983cb7c349006a) (B (C 0x999999999bb4a0a256a4b374cca8150603191627cb85430c0851423ba79b8073654a528ca71b4c6c3b22a4) (P 1 573442 (B (C 0x4aaaaaa593955b3b33c744011057c487b698cba4901653273261a594c0a95216308b4187026c018293c58b) (B (C 0x3555553b443b21aa8992389c6b376c103678cb5a1902ca6497182b554ba8970212946b1ca057380283c) (B (C 0x333393365661179909c22a8cab427a11b7458c639a2a6097b84523361c0592482840ab5c18bb070517) (B (C 0x47777775581cc113a894499523686264257a01b93866832bc9710a75c9308ab1490ac1bbca0043c4b1) (C 0x77777777709b90003a35c22414668b43ca67493a0186b5c65cb190a23479085c312a26b8a40c385b191552241)))))))) (R 0))
private def s272 := stateFrom [224,148,82,49,15] 860
private def t272 := (P 1 593928 (B (P 9 0x920a4244290920022440088c002288020a080824802491009 (B (C 0x335555a300000ccc6a678311116b93b7924497ba1c208351c983065a2750c248b67a108926b57c486142c8baa) (P 3 0x12400848802120808 (B (C 0x535551522222a0a43316870c47c897c081462ab5b74c58a603152a36841096a2b0943916a91bb86b93) (B (C 0x16cccccb6bb91a16663a5871050537214c68b50a087c49a2165cb183542a990b3a74824a337279b429) (P 1 1576968 (C 0x5515555554444c43c3aa68c7633b921b119b2056a8c47b9a784c0632543a8072c6321a8470c67b09898ac90376))))))) (R 0)))
private def s273 := stateFrom [280,224,148,82,49,15] 859
private def t273 := (P 6 0x288020a08082480249100924402034095 (B (B (C 0x37a7ab363337892161157b762589895b0ac83472642c073b16a5a3b260c1895640c1a297434c94a0) (B (C 0x4aa5ac414449cc97128251381b366026c34b5708a903b6a4c7985a4c81392b72795b859a70201c6bc) (B (C 0x20b0022962211868a634c3b149b77514687a320c9579ba085c234021cab36584381a519a0c4c67925) (P 1 1188027 (C 0x47422226666667b09c9ac54bb547832c12390a745b8c15c14b0a6978267981acb0b5a680383972a19c01535))))) (P 1 1118216 (B (P 2 4707323023369 (C 0x1b11111a6aa3abbb667825000076c953c4305c2847b196349c136872a51ab60c982707a248659b7380948b254)) (P 6 0x490021220084820211400944802511009 (B (C 0x777007082343a58a22ccc1a69075814a6c95b3709cb134265a77382cba456b921368c16092438b458b) (C 0x666666666000000bab9445354797718b9c2610825b7ac397b35120489c60b45c83a274813c52a1a9bc53879237a4)))))))
private def s274 := stateFrom [148,82,49,15] 857
private def t274 := (B (R 0) (B (B (B (P 1 573442 (B (C 0xcc0444c660777009227229b3851b45aa153469b82c0b32814c6095467053298a1287b690836abca719) (C 0xaaaaaaaaa2b67778661b5770911c00c203c648a06cb72143984205b36798ca376825bc9710c4385b95294359114b))) (P 1 573442 (B (P 1 802965 (B (C 0x5655577b762c26b6aba8149332b90941b8723ac581953c6427a5726a1b0438ca200c64a1c807590) (B (C 0x3c77046931444c9c9988a32b57199b623574081c52bca601438734ca6928084ab5a1c0106283625) (C 0x77775776000c1111c5c554b3446439a82b2918a06c753ac230617849701c38549bb46a3806c952ba059b182)))) (R 1)))) (R 2)) (R 3)))
private def s275 := stateFrom [82,49,15] 836
private def t275 := (P 1 303111 (B (R 0) (B (P 1 331785 (B (R 1) (P 5 0x510a923027c510001300004a000 (B (R 2) (B (P 2 2783806359711 (B (P 6 0x288008a0802250008910022300088a002 (B (C 0x777777711218828635254bba65496aa4c94a069b823c15c19057ba8327180b45623b4823ca3580165b2cc010) (P 2 2783797971101 (C 0x22222222b6484a585aaa9690511166c74b3c1ca9370548b27cb4083a956245a61908316948730b57a01079c5813b6)))) (R 3))) (R 4)))))) (P 4 0x18801c5200914402452007 (R 5)))))
private def s276 := stateFrom [100,82,49,15] 874
private def t276 := (P 10 0x304008c0802290008a0802250008910022300088a002340024c8096 (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (C 0xa1aaaa30bbbb7b9c29999808782c4136a5b21c9734864c9820617b5ab90c2867351948024ac5138b53704a672605) (P 10 0x510009420025040094080249000920802450009110024300090a002 (C 0xa000000002caaaaaa44428b33b85a2c197641708a5249cb0a4c795836491236b5c26b73189765bc138519c6)))))
private def s277 := stateFrom [100,82,49,15] 873
private def t277 := (B (P 10 0x310008c2002304008c0802290008a0802250008910022300088a002 (B (P 1 1312768 (C 0x4144434cc6ccc16227516a6b888802933920ca4b8537199b0847ca1634c21a86b378a0267521795b0c5ba56b41a)) (P 9 0x10c00142800560000540001440005080014100050200150009 (C 0x994999999225222a666765411a807b70ca23b6845182649a10bc392641c537b3165a78b080c147ac3085bc4325)))) (R 0))
private def s278 := stateFrom [385,100,82,49,15] 899
private def t278 := (P 1 1314971 (B (P 1 1314816 (C 0x4444444999999715a17788bb56775360806cab41503879390b87a42c149178b6a027368c2b52c13a2c563caab21)) (B (P 3 0x14400050800141000 (B (C 0xa3ccca2bbba07007a3975618286521879c6ba43060c1b4389a5cb0a8275949172b690144b23553c74a) (C 0x860002222213b4443361674b48989492cab308561cb5670318920243b76a154c8735aa7b963150c756acc1))) (P 1 1343643 (B (P 3 0x14400050800141000 (C 0xc455555c4cccc413ba262421b87a9807389150746abc7a2c15094685c364120a9b380612567a93968b24b10b3)) (P 11 0x120801450005110014300050a001580001500005200014400050800141000 (C 0x220222222aabaaa7179770bc98073c9b540816a5a482b369c12a701bc68483b617459c7653165a9c4133045)))))))
private def s279 := stateFrom [100,82,49,15] 870
private def t279 := (P 2 3316344686601 (B (P 9 0xc2002304008c0802290008a0802250008910022300088a002 (B (P 1 1312768 (C 0x7677777abaaaacbccc48b930255564b118b1ac69875320540a72698317ac6b3209853c0b192694830394245a0c2)) (P 8 0x5800015000052000142000504001408005400254809b (C 0x4844444449999b98718880077116ac5576589a20cb1336a4b18905c498071ac25c07b32a911062b76c23ab3283b7)))) (R 0)))
private def s280 := stateFrom [152,100,82,49,15] 875
private def t280 := (P 11 0xe0002340008c2002304008c0802290008a080225000891002228008d0009 (B (C 0x50000025aaa4aa5555611cc93286783872b941ac05b109c74526a0a51c34976ab9c642c736b1931840248bb) (P 1 1574921 (B (C 0x888888697771779c90944c25a0c1330bc2a53968413481a627c958794ca15267091b525ba406c6420b235bb) (B (C 0x9599999086a8880001055662a34b8bab49328175067854910c3b2980562341c63ac7212c7a134a5c7b172c6) (B (C 0xa20aaaa8888558444442200c36b75936409c57b821bc125a87960a842039c1773b61853a24b7c016cb19c90) (B (C 0x71ccc7c8999993188885154b27a60ab69542c1873a24ca8357109c9810b5a43238b560b726014c93564b1b4) (P 1 1638409 (B (C 0xc33383619118112925676950c7b487ba40c982617542a13c60789312790b856c195ba05bc46230a34ba826a) (P 2 4690113765378 (C 0xcccccc3cca4aaaaaa77777b9518264a67805239c4b821b0497536ca7b512309b6a1508943407695219285833b0)))))))))))
private def s281 := stateFrom [385,152,100,82,49,15] 899
private def t281 := (B (B (C 0xccccc4664307a2077168ba39b04b82693a0c5185c1607a92bc6a0712395749121b58782453912) (C 0xa60000cccccca94aa593161714572b81b54702689a3239cba740860c1a9853471469b2c28a753306693bb)) (B (C 0x55555458666668a38872c1111c03a44702084cb59a37116a9c80b75456389c7a2b1372b4a0b239c62b92c18) (B (C 0x2388888922222b15cac043117136750c447602193acb5658301c9ba78259b4c10a13ab0c9ba54768a962749) (B (C 0x527555566686271182734a1099397901a54c38b6ca403526b89561a74803b61b8c347ab02b8c44c2c7) (B (C 0x44a24440a20cb99c773a2bc15a3176b85a1024395941cb86a20409ba238c16307c5867b59820792863) (B (C 0x4aabaaa1111250725399b470c6bc5c70348ab612637ab241089a1459b8723125896064953908c783b2) (B (C 0x57559852c222bcb877ac1425336b2347acb098614351a79c6b852b7c6a18020619ac840a949706981c) (B (C 0x4b44443bac118958cb99625371783216094b7ac807421c85ba6418b96c573c29605a523906a3b04b6c) (C 0xccccccccc666660218135bb8b70a45aca67b8310542715402b8396c615b43809807592a34b93412279691a82)))))))))
private def s282 := stateFrom [152,100,82,49,15] 870
private def t282 := (P 1 788489 (B (P 7 0xc1002302008a4002282008940022440088a002 (B (C 0xa999991888888544050cb76a2a731221b128963ac405b3c07b5468a298457b06c1a4653207453bca09c616a) (P 1 1376265 (B (C 0x300000b26bbc44c8384629a779a0a9765b238c1764293ca5180bc32681958215cb70c3151a3b46564) (P 1 1574921 (B (C 0x1cc5c1c860002214386659b708b2598ac4710326ab7619c4283c0286537b406394a7543c19a35ba15a) (B (C 0xccc21cc93a9543047730162a59744ba286105c39856b19c0273c94736a105637298008c1b2a51b84b3) (C 0xccccccccc5550554a2244aa614190bb8cb930a71254612637049a8bc524a689734518a73609270ba619738632)))))))) (B (P 8 0x308008c1002302008a4002282008940022440088a002 (C 0xcb11111115c2ccc5446257809999998a4633ac3a19458027b9741a6b58021c457a20869b8024653076b38c720b7cb5)) (R 0))))
private def s283 := stateFrom [296,152,100,82,49,15] 871
private def t283 := (P 1 790678 (B (C 0x11111111120049b59a476cacc8868b5632b8c457134bc2a06597c78260534ba109a728654c8b2309659a363ba09347) (P 3 0x910a42440088a002 (B (P 4 0x380290c20a4302290c10a4 (C 0x99959994aaaaa44484b8132222530c60886ac295743b0315a279b0c69a4725c18b20bc64736b71851b7c168)) (B (C 0x1bb1bbb66666655540043a575197882362937c1054ab849037ba2c51650c3794a5a62c08b4c7081ac9923a) (B (C 0x7999997aaaaa75ccc55186c5724b77b89048b2a1c376b120c65843a9ac5126843632cab040359113694850) (B (C 0x7666666b777771cb91104a9aac523a8258c239ab7014a81602c9b4367b1c43502a41305b4c96305789b891) (B (P 1 1312918 (C 0x55555556666664bb848c1bc789b20731b2905c638a749342750c8a156b47a01388ac6240ab9712930c13c4)) (B (C 0x888808696606444c9cb7410439a5b77b5c3a410629739a826140758649b72a1c4a35b622851cb3951102c) (P 5 0x1600965402594109650825940896 (C 0xaccccc3cc8888880000099b397a564291857430ac2b70c3a5b8246c809b25364a9746b5126b743121ba51399)))))))))))
private def s284 := stateFrom [152,100,82,49,15] 838
private def t284 := (P 4 0x1282584a0001440244a09b (B (P 1 593929 (B (P 3 0x910a42440088a002 (C 0x5555555553334c707bb4902126b660c1824685a7934c628b068c21a03b94537b891042260bca4397b1ac9a19a07)) (B (P 3 0x910a42440088a002 (B (C 0x755555577a0bbbb8312638937a62c94069cb730458a2ca5017923b457b8316420284b613c8a1a1969c0) (B (C 0x67777774366a824a820989c130ab44c21359b6a089c7620831a5761a83b25090ba153c58295c8b44) (C 0xcccccc5cc4228776744a16999b4406388514980351a7c6b01b2a956783c274a136b894b30a572673a90a5212b)))) (R 0)))) (P 2 2542658981897 (B (P 5 0xa4002282008940022440088a002 (B (B (C 0x52202b630356455068b14c9871b9c71235a084145c78a23092345680ac789b3a9ac42ab260756) (C 0x9993b965ccccc5a4b5aa088881b429729741063a58b22cb810546739c15a0b486871305aa42630c6b30757)) (R 1))) (R 2)))))
private def s285 := stateFrom [148,100,82,49,15] 875
private def t285 := (P 11 0xe0002340008c4002304008c0802290008a080225000891002230008d0009 (B (C 0x2cccccc2055455222234a1147b3906091cb5a78364793cb8254a1c52a1648b3574a0b88071ba916a4968309) (P 1 1574921 (B (P 1 1097730 (C 0x8949999803333c847887b4427a61a917234a8bc56a2b63c45810938b42756c051c6b390561742bac5c1800)) (B (C 0x979999907300305555578a3b47a23cc1a240659b834158b02376a9057a6bc2863b4802a9486b11c27b6c811) (B (C 0x2cc0ccc2444448220221b330658a1aa64c978250b353689142b07c42b3709a876b8519b50739136a541097b) (B (C 0x99a5994866666688888115c5a942c367b920a3451c21ab740983596810a53cb6c8072445bc107a1370b37b2) (P 1 1638409 (B (C 0xaaaaaaa944744496111992876c275b257a46198bc33c6a408b197a4196b7c801964235351c802c30785b2b3) (P 6 0x50200924002482009140024440090c002 (C 0x394444444222622229a996185c2864b7c913a001c46b3a958429ba651c735a72c80b8195b07a067133c830)))))))))))
private def s286 := stateFrom [148,100,82,49,15] 874
private def t286 := (B (P 8 0x310008c1002302008a4002282008940022440088c002 (B (C 0x444444400000097b9396cb7bb1a5178ac458c0219b637a623b071c8940186c927bb2a3951567398526638c2) (B (C 0x9cccc5c42044a019a3060b57167a586b32a97c01b71c04a6238c49a62051748b310268539b85293284) (B (C 0x22c29c2b6977b44abb916349580a98b43a7c26013051427ab8cc74b16905a783514613c2865c970860) (C 0x779777777c5cccc1a33a1a4a01119b23691063872cb5a4ba2c65934087c3145a286149c358b2084b6ab25085610))))) (R 0))
private def s287 := stateFrom [385,148,100,82,49,15] 885
private def t287 := (P 5 0xa4002282008940022440088c002 (B (C 0xb655a55bbbbbb04aa044a484748931639673912085ca4905b8371a2c5b8041a3c2468c721ca260157297c60) (B (C 0x68888b866666652c7572790cca0b14973c0716ba38259958b2301a7686452a73c1c9021b43542ba018acc95) (B (C 0xb070222222499b4b8b95557a96c716ca268574310b5a4b308691202941cb386513847c93ac8ba0378451) (B (C 0x481111145444456b737b7aa0a3260c37232b1864ca750c7691025b8414635970baa85963c92b08c1cab5398) (B (C 0xbb5bbbbc6922c7373a553c460a54c16a25b7498048b1935a726b27c59380a072c913168734869821a0) (B (C 0x767717755815aa4066228a1936202b94176058c338a519c7b4075a6281c09c24a3b5bc3968b43c408b) (B (C 0x862cccc6777742446b230a180b3bb530ca897216a4105928367c74620193b87a5109c4a52165992c53) (B (C 0x555559a87b7984c3ba4918b73a169683041c7b25024b683ac17573841b29a71034bcca20592c6026c9) (B (C 0x6661656b33334949bb191c2a7510672c01349b850923c47a1b8634b8c125ac3b8a74586948b7220560) (C 0x855555555322222419493919ba807b61ba7024683c9a95386c04b75243179c6082b01c674ca4109ac7861b33)))))))))))
private def s288 := stateFrom [296,148,100,82,49,15] 875
private def t288 := (B (C 0x44444444433b0676670a79abacc8c318925c9b124207a6b1589395c1a02b6374365a87c10ac329678165b830598b7a) (P 3 0x910a42440088c002 (B (P 1 790692 (C 0x90999a9077777000008bc222826a514a83185cb1670932a175b326ac949702b3c4682645ba34ca1869573cbcb)) (B (C 0x7757778000008188bb16c33958a9baa5a81c6b7043236b71029a4c708b164c293c4512b254697453623cc) (B (C 0x37777773a33335112a20985558b19649c6298b503a414b1738a5260731ac89b025064c1ab8c0765a0c6422) (B (C 0x555555561777736b634bc88838236a107380b527a194c26a87409bc157639ca0b48c194ab412c399c0ab084) (B (C 0x7bbbbbb777771092900266a26c3459153b8935c10264ac546302a897b790a3642564a801cb89201a4c8128c) (B (C 0xc1111c13333c35557460200c5b4ac68b1867c2b50439ba60739c5821356a24907028374541b29a9a289067) (B (C 0xc888688ca2aa91ccc95142b3c5542b58a4013679730869c145a8ac9124305072a69bb167923746b060) (B (C 0x7aaaaacb2bbb3777323516294c91c4b3261057a9628ab350147ab7258190c95068340745a16485c0c3) (C 0x8c88888889666669999900a5a5aa4b32718b674c52301a7240b31695c86904523a1ac40971b3350bc216b25a77c)))))))))))
private def s289 := stateFrom [148,100,82,49,15] 863
private def t289 := (P 2 2542658981897 (B (R 0) (P 1 788489 (B (P 7 0xc1002302008a4002282008940022440088c002 (B (C 0x3a77777333335ab5c40bc99999a85141c02843b7195c615c729a6b83739a06c8b5960421b7ab62006284542) (P 1 1376265 (B (C 0x773776784464000088c295bca13c8ba7c5602931591a4730cb6740839162ab152408b952a986263c1a) (P 1 1574921 (B (C 0x991972905555014470717b28438a08b7263c95a1b3c5284167a95401a7c36c506428b6193ab673cac0) (C 0xbbbbbbbbb0aaaaa59170691c9c9534724b837ac501629265ca487391ba709c341698125a0743c1862563028806))))))) (R 1)))))
private def s290 := stateFrom [290,148,100,82,49,15] 891
private def t290 := (B (C 0x5551655bbbbbb7777766697a7222908ac4c724109b5386aab8649201c35b73c964087281a03903c26138a4514) (B (B (C 0x3bbbb37774355590aa9581620cc79c168a750342680243cb15ab35182a490a046218925bb46a993) (C 0xa0000622225666668a7444533b1a5c895b8c13460972c1a20b348970268a71349437b62cb193757985a4c5)) (B (C 0xaaa5caa33333377c8220c02b27b641c98b374c20591a971253a40bca37204c6812015684698b54b5a01889) (B (P 1 1312918 (C 0x49a7777444544615156550c008923b73426978b13a058512706c9ab7416a05cb3098cb128b362aac901c4a)) (B (C 0x86999998688885011434422220571cc39c05483ab627271a0835b6c98160b47a32ca154b9b0a3457b69a26) (B (C 0x4bccccc844444821827223555903a1bb030ac9581b74252740c6a98bc48769231a5b71869a30621c3759678) (B (C 0xb11611158bb55cc3c6a66999987cb002497c615802a30c789351ab61bc842673a984a35013a462a74b5423) (P 5 0x1600965402594409650425940896 (B (C 0x700623713bb7bb74ac87a32c835b94816072c840c625b91a03b4ac7196c913a52246b5961305149) (C 0x16bbbbbbb131111cc0cc0309862a47c506b137429aa2b37485910b1c38907428649ca35729ac04857a96523))))))))))
private def s291 := stateFrom [290,148,100,82,49,15] 869
private def t291 := (B (P 2 4604834660354 (B (C 0x5c558550b42c9cc8881113b2927b66842793061c5a4b607a9c438b552c09b83a11b3a672a94c54712a0) (B (C 0x5222222bbb566663871507098143ccb9408276a3c14a617c039582b60871ca38301b769a275a9ba45) (C 0x8000000aa5a8333b4553363177718c9bb939b14567c28a79c5021a8460a38165c24371a2645c24876c2ab749)))) (B (P 2 4604834660354 (B (C 0x222222a998844a50bc6688975abc71a6c59730814237018945c2b29401cb7a5685340bba34603c361) (B (C 0x141111195296663b756662574c28938a609bc453278a83ab09715c2196b75c2a36420b5874c01a0750b) (B (C 0x888488b357739b31acaa9437b2c1630cb79482a6527480619c5b8793a5c6b1a214053609245a5c7b) (C 0x200000accc42999228113116463b4a82a268b307594ac798c31a4b500c923185b416543b7ca9765b51778c6))))) (B (P 2 4604834660354 (B (C 0x8708888cccc71773332b5cb495640a910261589a7bc3496ac81573b8c7b09365a53c2ba470346128a24) (C 0x8588888857377c3c53b43c00027227a6514ba86a41279cb032b596a01c7487c04a391b0249c763116290b689c52))) (P 2 4604834660354 (R 0)))))
private def s292 := stateFrom [280,148,100,82,49,15] 891
private def t292 := (P 2 4741682761737 (B (C 0x4747777bc4cccbb2a99882499b2608353687c59ba2141b098c46a277cb98025a3916ac3012a65837044a13) (P 1 1312777 (B (B (C 0x1a333518841225b0a214a960864902a861c5b767c951b328a3851acb7402b9c5b73a940736c7c) (C 0xaaaaaa07000078bb7781cbbc95861264216903b5c789853120a76ca0b783c546c974253a498315c243241)) (B (C 0x69999995666660542bab41080752313ac34ab78062511726598a40b965ac7b84201c25b39c7b84083c4801) (P 1 1376265 (B (C 0xc333b33c01912acccb2aa0b7c6276708ba5c129382a719034b530c2a5b94649815a6364b5509814872) (P 1 1574921 (B (C 0xcb88888c550accc0c723357a0324a473b12568c9937584c026185c236710a2b69a108619b9a174439b) (B (C 0xcb9999688872cccccb233584a7011475a9b26c03529630c4b8798cb31a07240583a6364ba5912b7126) (C 0x97bbbbbbb33333387777886669194520b13a5208479c48217c6395ab3786c5a2096015c4a2b148c5ca904a628)))))))))))
private def s293 := stateFrom [280,148,100,82,49,15] 889
private def t293 := (B (P 1 1118217 (B (C 0x79099332333a211aa47ab8926b5366b897451c2a084195a307c2931a206c4571c5bc08a648045bc7) (B (C 0x455234614449999667bba5c2808084875ca69b132b926357ac1054967ac203bc16a3019c7721b41a) (B (C 0xa9979aaaaa42b34047b2b65b317455c6307ba8291831960c274a9a3016b574b0c1868902c2c8712c) (B (C 0x662857b1bb67777cc16980a5b013c6872409ab049b3c6a5288b7c12945a1a739328c4954c2153) (B (C 0x1211052540aaaaa60b8259373c138a246b5c0786907c42a3515a27c64b07b954b386184c961c1) (B (C 0x97444978c8769997b3a78923209a81b3456c7023b815a046c4c9760153ba6c5154a260c41352b) (C 0x4a73333ab4444aaaaabb5007092c2cc623957a08b12b654379a0834ab91805c06785197819c51b482366)))))))) (R 0))
private def s294 := stateFrom [280,148,100,82,49,15] 870
private def t294 := (P 1 788489 (B (B (C 0xa0aaaaa93320002656c44b16cc9081cb725c9084a637b1781a39240cba305b4681241c37569658b543278) (B (C 0x111111156660994048b94acccb37a28235130c6849ab75287a39c45b01690ab7c849cb372a50487b52690) (B (C 0x33333332122444495846a676ba2c984b0a532768917981cb0265a32465a908c47c1b5671050acb101) (B (C 0x2b500003318bbbb8612227647695c416c9084b127359472038a15c03b7546a1826ca8735ba9c391a08) (B (C 0x7777776a8855326444550ac843b281b2c03596a7c179a0263b47856492a3b0368ac9491c186b912) (C 0x7bbbbbbbb96869ccc49383774662570a3a565ab0c48219319ca7250438b6c932408a765018c24321087411296)))))) (P 1 851977 (B (P 2 1718792556629 (B (C 0x600b0c666634abc77a88281c9531982a3b16057c5710243cba606c7a2b19385c4a7924b045683a9) (B (C 0xa838c01aaaa17991c79553142c662c6143705a982502ab3891748a91734b2c59b470387cb65b850b) (B (C 0x4830044a4ab53551b377869c1226691802bc7a34259a380cb4104517836cb7ba9cc015639b725a0) (C 0x4464044177777111116905555ba3c899137a946250c8c863b5749204716b50a825cab213b2830c027a6893))))) (R 0)))))
private def s295 := stateFrom [148,100,82,49,15] 859
private def t295 := (B (P 2 1718616459414 (R 0)) (B (P 1 593929 (B (P 3 0x910a42440088c002 (B (C 0x70002099995773521a3c44837b25662487b36c910aab108c435690975861c2ba4953c1284bc1a34ab) (B (C 0x383334322427cb77a69b904cb1156c016a578924b1274659a3b832c7a6b4599807c5a0ba83284195) (C 0x5b555555549840cbb20136aaa688cb8340386375b4c19027cb2a90463154b0c3281aa86219074c91217a97966)))) (B (P 3 0x910a42440088c002 (B (C 0x9990909333321a164b76a55289740b19c348a21605b5c2643a7b1003124ba87675b2684851a0c37cac) (C 0xbbb2bbbbb777740009928ccca855a640a331b69573c241a8a086275c941b7092185c3c5816743a6902492c158a))) (R 1)))) (R 2)))
private def s296 := stateFrom [168,148,100,82,49,15] 869
private def t296 := (P 2 2818312898754 (B (P 2 2491089993730 (C 0xaa5aaa9b7b917222223464c65378c0c5912b3486731629c4b5780a6728149b2a87c69b44b518335a119)) (P 7 0xe0002304008c0802290008a08022440088c002 (B (C 0x5545555966661670077234b98ac33a7564108bc98b7425c901a569743b12c1c9826a2ba40c83b8a131) (B (C 0xaaaaaac567757711c6603b153644b961048c257343a70c98265a5162b380cb75210932b89c0982c890) (B (C 0x99699987171711228446bc2734527a491c068b53c0368a5294b912460b53835bc1a7ca486b0b0a0683) (P 1 1577154 (B (C 0x5c595554479444100c2b319602a85a413b80697c60ac9214783541c7398b2b3126a76530c2b7988ac7) (P 1 1605826 (C 0x7787777773444444489988126636b20a762c4983150b540c3ba986174980c2b1a6ba39c1503591ba821250cc5))))))))))
private def s297 := stateFrom [280,168,148,100,82,49,15] 863
private def t297 := (B (C 0x222222222bbbbc7ca139153334560a9648c729601b357c845c4087639ab2bc048a31613407ba58a9865791c) (P 2 2758191419585 (B (C 0x8cc3ccccc888824660556b6a0b691420739592783c614b0b4c1a982673c82607a1545a139076b4a123587a) (B (P 1 331861 (C 0xaaaaaab3022220440035557867c386b1191085b674ca36c7214853baa24075c98b5762948349bc6c9129)) (B (C 0xb1bbb2b000000474c9aac81a1536577063592c8174b851267a493cb04a93c275a1409c6396482bc882) (B (C 0x6666666aaaa2a99441cbbbb73c73012582ba3019c748571456cb38a96a9c580324b349250c78901b7821) (B (C 0x117771755559509008bbb0a1c9862cc398b2a01456b8a2603471975a086c294ba2453634c60774833) (B (C 0x2288888bbbbbb06074293452a19c7163b17804a29cca82530b4718b60519a479c7560456a3c043396) (B (C 0x8117111488880a373cbbbb452ac03609c12b64573865c843ab9721845cb72a3b49230a792560591c9) (B (C 0x81aaaaa95999578257608c241b46280a3b715cc6713850b29a985b32074c1543703064c6ba971) (C 0x111111111844444b33bb60009208a279c1a7326c048590ca693b2587143b657c92048b36a258759b65ca3c7)))))))))))
private def s298 := stateFrom [168,148,100,82,49,15] 859
private def t298 := (P 1 573634 (B (B (C 0x7aaaaaaa1b117934c6000118b8736c5223324ca5716b905ca6097b418a1734bc6890196283b58459b4459) (P 2 2491089993730 (C 0x8c8888888922222ccc545111110a33a9ab340443b75190c6a2a23895c6b1782c6b7504113a6947059c6ba526b773))) (B (P 1 657602 (B (C 0xbbbbbbb1b77779435c2038585246a80131abac624137509075c689a231b79362c854365249a18409c702c5) (P 4 0x28230ca08022440088c002 (B (C 0x6767766cccccc3118b228a2465a045c51720a86b392406915a7b86c3a80b9412cb930ab9381587b71) (C 0x18818888831000034394a61666601c7527b07481635cba2ba7c189643580326a5c4960c9b23575249caa9b4b3))))) (R 0))))
private def s299 := stateFrom [148,100,82,49,15] 842
private def t299 := (P 2 1443147091977 (B (P 2 2491119124630 (B (B (C 0x47777475948502055233cc6a9c48a06196b18073ac54a0c1245b6787805912bc33ca9852ba729b43613) (B (C 0x9979999455b628677b11150238ac42ca1a46b83092c53c8a965472b95672c80b11523b8640a73710b04) (B (C 0xb6bbbbb777769a38998a522264a580c0b2417c36598a59412a37c08b7689c4031a287c319625b0a431c) (B (C 0x90b00003b3377274bb99246c31287a876c09ba51482138bac246950374bc25a8954a7215614c136605) (P 2 4690914918593 (B (C 0x44482440baa58510b677735891623530c967a4b289687243a0c14a50b7826c7ab5c193159c0b1bc0) (C 0x5666666661955777211998bbb8c3a04200c2a935b4187b463c2759186571983a04bc8a107394c3751a2b284))))))) (R 0))) (R 1)))
private def s300 := stateFrom [162,148,100,82,49,15] 869
private def t300 := (P 2 2817532758024 (B (P 2 2542629601282 (C 0x533333333cc2ccc69292255555782801a76401346a751bc928190ac86724b3c6b7820a95c0418ab2b94867b5a490)) (P 7 0xe0002310008c0802290008a08022500088c002 (B (C 0x464444b777a9776229689ab12508915b8ac603273c2a468b1504726809cb510a2793c35a604b395c1c) (B (C 0x2644222363333b0001611478b6c587c4b92a6035c97a362b5014306851a9b870ba1312a089c4795a9c) (P 1 1576968 (B (C 0xb81b9bbaccc9ccaa468362a1b097a53b12690c472c43085b169bca837690464125a025086317859354) (B (C 0xaab9aaac55555c200219967c8b30178a90453c2b6537bc24908ac02b39481631c742862b19441579a8) (P 1 1605780 (B (C 0xc03000a8881898bbb2211c7a5264c672a9b0813451b48a9762308b243179ac2b69857c6a3501593694) (P 1 1703944 (C 0x69666666641111111cb9bcbb739058c0b3184729a521967548a3b619c78b35a7a32054c845ca08b2230a49c))))))))))))
private def s301 := stateFrom [162,148,100,82,49,15] 861
private def t301 := (P 1 573588 (B (B (C 0x333c33333a44422887c88897a4195c1a0b550294736cb1a901842b67ac3425a786b18bac145676027960b2) (P 2 2542629601282 (B (C 0x88ccccc866366aaa278aaaa048035776a57b3294081604961b3c785c6a42731b9a152930c41502b921b) (B (C 0x1111110b00006aa45aa7aa36c5728ca75130c9846b2361704cb951063b5ac89a48269b493725b924b) (B (C 0x17011118999995570a22a284037a6b1650c9b8427ab9402853c6719570a243c286ca43873c5b49156) (C 0x888888885555552c2caca06200a61734b90738956a4c1b1536472b9ca8526a9cb340ab46719c1cb274037190)))))) (B (P 5 0xa08ad28200894002230008a0808 (B (C 0x1188818bbbbbb747c970775a162c0421a698b3475206bca85703491b47c29053739a4c53a068256c63) (C 0x733333333116111020522b77778b6a84c996ca072518b494938ab0125c31058629ab7b16540c2ac452865470b))) (R 0))))
private def s302 := stateFrom [162,148,100,82,49,15] 857
private def t302 := (B (B (C 0xbbb9b0bbb1111c44c287cc8880095a37636b36402c95a875a93741620cb14c96287ac847205315a029a21b) (P 1 657416 (B (C 0x55155555ba6667bc8c333364110a74b91b0547c3a6128b0391a68c47025678a2c09b3210a6c8424798c359) (B (P 1 788653 (C 0xbbbbbb29999996665457555818a30422453980a7c124ba34c2b89107b965810c725170a6ca136c0873c4)) (B (C 0xb677777bbbbbb9494469592625a83318c02736a1945a375619b0c47b92504318968425a1c048a0ac8c) (B (C 0x3303335266666222581111180bac599b6a75013248c919c4850a273362984c7b51a0642cb04a8776847) (P 2 5016556537864 (B (C 0xa000b00aaaa7a51318555842978cb672c948b561a3c410b3a92860a548639715972b1820436c7bc51) (B (C 0x5bc2555a0006aaa7bc24c9b797380c9627b415492c85617a050abc3716941a286385134236436) (C 0x522222222015555b8b1163c33304981a71342c7985b6a9864075bac325b16a847c36c0ba7190ab94859736c)))))))))) (R 0))
private def s303 := stateFrom [162,148,100,82,49,15] 842
private def t303 := (B (B (C 0x800000001c1111893555559222a8b639468a12b3795c466c30ab54927018932b475567a42b39ac478b71c) (P 7 0xc400229000894002230008a40082500248c094 (B (C 0x4644444bbbb0ba7800c65a28028206345c91baca4512960374b789305a196c1b37c318579123a) (C 0x9aaaa4aaa999999997177ccc8cccb6405189b1a473c5280c67325ba104a961207835c03b84752b54203612683)))) (B (B (C 0x1c1cccccc91aaaa008b1bbbb552381463874582971c0ab53634cab190257ca975b8640b6a237085326408299) (P 7 0xc080228200894002230008a08082303148c094 (B (C 0x93333c677a777742a106ab516b70a13c4b8259526840c9a313792a1b86401745c8295843cc8c2) (C 0x3333333336266666697514444414209c51b3c5b762a0981065a17284cb3697b158a442a9bc708028c917ac5a7)))) (R 0)))
private def s304 := stateFrom [100,82,49,15] 836
private def t304 := (B (R 0) (P 10 0x19000060800150000510001300004a0001500245100913026c4a09b (B (P 6 0x290008a0802250008910022300088a002 (B (B (C 0x562227777756811c5c6ca8402bac24807b3156c9975c3860b4127156ac0b341b30193a2908436ab595) (B (C 0xa18aa378b72c11853b6895cc6802b53a94747309615b2a0a7218b59c13a625274b3a461744c92) (B (C 0x612118887b3c323265c440719a80105c7b386a92ab94705386c1836c427b9a47c352164069b5c45aa2) (C 0xbb5bb2b44484495a8a998533acc280739c8206b745a30754c3126b8b4a9538716a1960243c061926c1b75a759)))) (R 1))) (R 2))))
private def s305 := stateFrom [82,49,15] 825
private def t305 := (P 1 204807 (B (P 4 0x150024510090d002032008 (B (B (R 0) (B (B (B (C 0x7777770c7b033121015481b3aa56c09529c1623ba948c7096a2c8305b47b324a105848ba593c1614a483b2) (P 1 573442 (B (C 0x544444430606c3621615c2880ac7bab9907a45168bc329ba7c41362540381a62cb5803c6712782905389) (B (C 0x76666a67577b4b122184183057c95b994920c71a3b6885cab60237167b3c51240480b1ac236a0134848) (P 2 4741682765833 (C 0xccccccccc5555b118686803680a029472bac42731569b08a92804b7356c51702869380b7164a59341b64391aa)))))) (R 1)) (R 2))) (R 3))) (R 4)))
private def s306 := stateFrom [49,15] 820
private def t306 := (P 11 0x520070c40203200812801c290080a8020320070a42582a0960a801c290a0 (B (P 9 0xa200728426c8909a150000520001440004c00012800049000 (R 0)) (B (R 1) (P 2 1683656937480 (B (R 2) (P 7 0x54000148000510001300004a00012400068094 (P 12 0x2c0020a800830801ca1008288020a08081c0000680001900006200018400060800 (R 3))))))))
private def s307 := stateFrom [49,15] 819
private def t307 := (B (B (B (B (R 0) (B (P 1 331785 (B (B (P 2 2758183094422 (B (C 0xaaaaaaaaa7751445039226c904b38c08c97612534bb41836792c5a76420c9535327681b9b02178) (B (C 0x70c3333721700924b4c28461066348c590ab271b2ac174509837028561a9b4c9a5185933ba7) (B (C 0x333b3a37977888266c29b13c0a85131704b82596ac0214b76a9537896b054262458acba145c96) (C 0xbb9999999b000accaab836776235c851aa35c9267418b2c916048b3790ca167548378420a162475304b1))))) (R 1)) (R 2))) (R 3))) (R 4)) (R 5)) (R 6))
private def s308 := stateFrom [15] 780
private def t308 := (P 12 0xe8002360000d4000348000d1000342000d0400340800780009d0002720009c4002 (B (R 0) (P 11 0x320070c4010288060a40181c0040640101a0040620101a00706402018806 (B (P 4 0x12801c490040a802028808 (P 12 0x1300004a00012400048800150010510041480105080414801c310080c802030808 (R 1))) (R 2)))))
private def s309 := stateFrom [15] 720
private def t309 := (P 12 0x9300024a000924002488005c000968002590009620025840096080256000954002 (P 12 0x702006700009a00026400098800261000982002580009500025200094400250800 (P 12 0x644009908026300098a00262400988802780005d0001720005c4001708005c1001 (P 12 0x708009c1002702009b00026a0009a4002688009a10026820099800265000992002 (R 0)))))
private def s310 := stateFrom [15] 638
private def t310 := (P 12 0x544001508005300014a000524001488003c0008e8002390008e2002384008e0802 (P 12 0x704011a2008682021700005a000164000588001610005820015800055000152000 (P 12 0x4b00092a0024a4009288024700091a00246400918802740011b00086a0021c2007 (P 12 0x548009510025420094c00252800949002522009380024d0009320024c400930802 (R 0)))))
private def s311 := stateFrom [240,15] 886
private def t311 := (P 12 0x310008c2002304008c0802290008a2002284008a08022500089200224400890802 (B (P 6 0x444009108024300090a00242400908802 (C 0xa79949997c111c22243b85352a46b1809c8912475ac6009124bca76b31c6486bc2380573a15a723597643)) (P 9 0x109002422009a00086400118800a6023198200760401180809 (P 12 0x50400940802490009220024840092080245000912002444009108024300090a002 (C 0xaaaa6aaaa48888888924bac7286401395380149c762ba89156b207159240bc343c765b9c076275c31605932)))))
private def s312 := stateFrom [273,240,15] 884
private def t312 := (P 3 0x1090c642801d09004 (B (P 6 0x50801ca203d2840f5220073080f510804 (B (C 0xa2a4a99b4933662202bbb47758c3665c81ba29047c935470a821a932b7410871b802501a0cb47ac3c49691) (P 3 0x1a003d60831982007 (C 0x84aaaaa828380394419013b6c9025711736c42b908550a289467c3a841bc3906b7625c912c45906abb37c740816)))) (P 10 0x50801d4100448802120808450011110044480111080444801d11008 (B (C 0x1411111c555a2acc203499992a7bb360ba486793c1287b31c6452a15c4972a369c35028092877645a08764a0c80) (P 10 0x444005108014300050a001424005a0008640011810c660801d81004 (C 0x878888818a5aaaa2b002555cb3364621875cb09a30c5a6179828a05c42b193794a5c6b9b042764c1164c912707b))))))
private def s313 := stateFrom [290,273,240,15] 884
private def t313 := (B (P 1 1085450 (B (C 0x35a6a3c332558c76c49267074001152cb5b8a93c70642128b40379a6a35c40276917094694ba0c8528b879b) (P 1 1085641 (B (C 0x55555112107009739639aa6ba44cb02c4379621ab58b796a053281510c6897a34a8198023bc3285bca776) (B (C 0xa9ccc96a3990930127754436bb85081b2c7503469a85bc29a7460ca967453014317627011a85ca428362) (P 3 0x1240c8484321090b5 (C 0x5555555868687cc24442710a13b3b79c1b2a38c56970964a703c5b856c43027a1093478a1cb240621a09a8691))))))) (P 6 0x4820810a0c644801d0a00a4240290a007 (B (P 1 1183754 (C 0x7777c7788c81151996cbacb3a5b044912946bc35187a00126c357a8b7819a3cb264b98503a0633952ab5068206)) (P 5 0x1420074880292080a48402922007 (B (C 0x2122652ccc6aaa67776b89b54063980b473912c653a759c416202ca7496b58417830cba08193528ba5173c) (P 2 6632261558279 (C 0xbbbbbbbbbccc9488809004134920aa56ba831456209c617230895c4bc80324157a95c763420214573686717293c1)))))))
private def s314 := stateFrom [324,290,273,240,15] 872
private def t314 := (B (B (C 0x2222247111067999c468b8b08aab75492a3691478cb5b5139c67840231698c457a6c1b08b0c03453612) (C 0x88588888831b75bc3b062ccc306a1abb443795a47b9c21603594c086512b78a15c6732b2c6ab3109a622a1950079)) (B (B (C 0xc66c63c133b12a88177c7530c85b41948605b3a1c7021847a5cb3693a85172ba70b94295a23894a62) (C 0x2722b227b7677ba4b14b61ca9a66c853960469548ca03b21c0a2957438b237518b6041a68c935804bc1a89702a)) (P 1 1085444 (B (C 0xb1bb1bbc9c1c5905a353801223c994416a5a642780cb593768921b3c50b4c0a2938502c983a378ba661727867) (P 5 0x1120044420110c02042808109020 (C 0xa7aaa8aaa99c1cc8265158b373377734406ca065b72c18934cb59726081a9c25b81364710532b982a60205bb38791))))))
private def s315 := stateFrom [273,240,15] 860
private def t315 := (P 8 0x30801cc1004288020940042440109200424801c91008 (B (P 9 0x142007308290c10a448801c920a424429112007288290a10a4 (B (C 0x638c2118757bb2733378887a4c61960ab8953172c9034528ac71c1b3847a5264b570a42c359a860b0169b2) (P 1 1581063 (B (C 0x6ab8a292826806b8397801b8c5374759ac6201b8440c329681a5a2697cb8011c532b1065a49747303a6b92) (P 2 7147666079908 (B (C 0xccc96c519852a2bab99716a74c01742b3a56935619a80b24c52b96a74b823a001382b793857034c85c) (P 1 2138119 (B (C 0x95055998b91b10a3425b794c3875621a02a165347c8b5910c6b3748632104a862c37aba6c980a9) (P 1 2164935 (C 0x18885881b1511500052bb3c67428a90b621453c6b2a9430751810b395c47c64073a3a6897c49212c39ba5ba)))))))))) (R 0)))
private def s316 := stateFrom [273,240,15] 859
private def t316 := (B (B (R 0) (P 3 0xc2007288028a2007 (B (B (P 4 0x50801d2200a48801cc20ad (C 0x965028599728875557272bbb46913ca4a72186b5c903165c802b790985c4721bb63840ac7a34c41021038)) (B (C 0x765567703999958880c032a480537b15c13496517820ab1b8c097a26567982a03bc40a8329bc1a34c6423a64) (P 2 4708132528135 (B (C 0x426c82943c222c97c37aabb9354017091570b862c3401c832574a664295ac3b7b3a985a86176a68109b38) (P 4 0x50801d220c848232122007 (C 0xccccccc59994555381148b48828400679c01375a26b846a0945b7128c951b748a286b354712baa2b3376a26913)))))) (R 1)))) (R 2))
private def s317 := stateFrom [240,15] 762
private def t317 := (P 12 0x690009a2002684009a080265000992002644009908026300098a00262400988802 (P 12 0xe8002390004e2002b808c6e0801f81004e0202470815710009c2002704009c0802 (B (R 0) (P 7 0x920072440208880a2240288a00722401088809 (P 12 0x2300088a0022240088880230801cc1004288020a08082500109100424801090804 (R 1))))))
private def s318 := stateFrom [15] 548
private def t318 := (P 2 1529008719872 (P 12 0x2a2020780001d0000720001c4000708001b00006a0001a4000688001700005a000 (P 12 0x350010d1004348010d08042e0020d20072c4020b20082c2020ca007324010aa008 (P 12 0x2c4008b08022b0008aa0022a4008a88022700089a002264008988023a0018d8004 (P 12 0x360008d4002348008d1002342008cc002328008c9002322008b80022d0008b2002 (R 0))))))
private def s319 := stateFrom [113,15] 899
private def t319 := (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (P 5 0x1120024440090c00242800909002 (C 0x66b166a09ccccc2222342000194817059c3a842b524c806ab736c209b13483c9475a7a132b6b756a1051ab58783)) (P 8 0x48800921002450009120024440090c00242800909002 (P 12 0x910002420009040024080058000950002520009440025080094100250200924002 (C 0x3333333337111a44a862c5b91702acb69780513195c80b46547b0c61270a924b8a86150cb8967252c)))))
private def s320 := stateFrom [386,113,15] 899
private def t320 := (B (P 1 1312768 (B (C 0x33b237ab77c9b96555a8a4bbc23a1207981ca634b14678b5390a3795ab48269068505c24c4120b46761809) (B (C 0x287aa9879b28474221788700c535cc34a68129750506179a4b28a942c0761b6b19302541cab093ab634816) (P 3 0x10900164004588098 (C 0x4484444555b556a2bc666b3823a737179a4c283056059834ac27b45c682b391ca6b1232167801a0598b009c9c1))))) (P 1 1318919 (B (P 3 0x14400050800140800 (C 0x6bbbbbb676636a7244a3a17713894521cb5a2680439c101c57a94623b64a78139c458023795b80a03289c149c67a0)) (P 4 0x5080014080054004548098 (P 12 0x48800521001450005120014440050c001428005090015800015000052000144000 (C 0x11119111106006655575529c88c65a79142034bc9a3250671052897a3b7240a3c58924b3a3b6c4068ba748b7))))))
private def s321 := stateFrom [385,113,15] 883
private def t321 := (P 9 0xa4002288008a1002250008920022440088c00222800889002 (B (B (C 0x38acc98a19354153328881a246b621645803927bab537408a6c2c9538a1027b1079c4760a24095179babc3) (P 1 1581063 (B (C 0x25c9328b9baa0c9222887c90a414ac413806b57921b6539274803ba280c976850677045c6273b9151c3631) (P 5 0x10c0014280050900164004588098 (C 0xbc8b8bb44444359a15c7c879a16716304a59b28c09582ac7643b45c9a1732a0625148c7291b230c93630b685))))) (P 7 0x142000504001500045080154100550801d41004 (P 12 0x48800521001450005120014440050c001428005090015800015000052000144000 (C 0x22292222233b43378888849a6a605b9c31478c891620375b2387914a05a3175bc6480b71cc4950a05b6b1c64)))))
private def s322 := stateFrom [146,113,15] 904
private def t322 := (B (P 5 0x114002448009110024300090a002 (C 0xb777877b2222a25b8bb33356935c2138a409b79607b3841a272b3418a60105a9c44c957685c62aa41180b0)) (B (P 4 0x448009110024300090a002 (C 0xc33283301118110a0906668c58a05b31c469a727165ac4b2383106a289b4c9604572b7c5494b376782209ab)) (B (C 0x4656666499929945244ccca832b70a0608a912cb5437c31a48590b694c5b2831b31792a6b7518c7c038825a6b31) (P 4 0x6100158200560401582007 (B (C 0x2122422aaaba6ac9b99ccc141b7564360b5a8c9327459c2403a18b2a9c18b46358c60a77214890058619b373b07) (P 9 0x1408024900092200248400914002448009110024300090a002 (C 0x316666666199999991111385608b9351c47aa94bc3285016917cb284530524b7ac6a0c528747ac20b24ab70)))))))
private def s323 := stateFrom [388,146,113,15] 884
private def t323 := (P 9 0xc0802290008a200228400894002248008910022300088a002 (B (C 0xb999999bbbbbba26aaa337c08488841370a83012c49b65459b6078c239b5a30c1768c4a6173a61c242c75068552) (B (C 0x73777779599993623336bc6ab12bb580845194ba73806c80c9732a14679230a6bc4bc5268a6510a35c1421192b4) (P 1 1376273 (B (C 0x558552568bba6c4146a42a99c0234536c079418b20397c1a24865b168942a791bc7a0257018cab3b967381) (B (C 0x555514a0633b76770001661859ba90968237ab14c235c6a49b7853706814cb8bc027a247c11043ac883262) (B (C 0x9989199a8b66a222aa3713b15487495a042671bc845237ca6801962a8b013c6cb032759c1315cb86b70a32) (B (C 0x162666642b3311b1ccc222b79580c25b93a06417c85a69c0731b631c29b7a0973084a4615727543b08aba4) (B (C 0xa17aaaa17003199942146547803523c084a79516b84906a57c21a091b74653c8639b5ba64c78b6c2913c2b) (C 0x444444444699999a5212668802b5573747809c65312b36bc01879a249a68b2c011b93a027c52ca838560b31cab10))))))))))
private def s324 := stateFrom [385,146,113,15] 884
private def t324 := (P 8 0x290008a200228400894002248008910022300088a002 (B (B (C 0x277a72c5ac288a923115506946ba09853247bc16413b0c92757c8215a94b0581c790631bc48534aba) (B (C 0x8c2228bba1800888cc1937a5394361cb987a2407a9c54860b12b08c35a143506b27650621b1c36994) (B (C 0x18aa0cc4b018847111840bc735196842a0b75c5ba93276c84ac201684b3c74291926365a5973869a) (C 0x222a2280000071aa7744433598cb3c4cb150a892366820b3759c1201743ab595396714874c6a482619b561a)))) (P 3 0x14400550801542007 (B (C 0x5555c5a677c731c36261814209a48ab4098c356210728c46b135573614c29a2b0139613b9a067ba4728b8c) (B (C 0xac6aaaa29989c0058c766785412632184b0c37a593b71a56908ca90c64857b79402152ab1048395b6b23c7) (P 9 0x114001448005110014300050a0016100158200560401582007 (C 0x8b588888847444457915c5b1c686402ac5173921c3b59a6748415709ca32b637c09a9ba351840a73229662)))))))
private def s325 := stateFrom [292,146,113,15] 894
private def t325 := (B (P 2 3368106592459 (C 0xb4444445bbbcb55555117328a08810a7938094b7c16253957026c4ba14b51782a368a1672c3601c282c69c98b93)) (B (B (C 0x8aaca766c577c7b8811c204bb12b304a2985c760512c83764aa67812c495967438a0390369b132595) (B (C 0x7468b37330711197794556a9c5a3a09c561742b2964078cba163174598c013c2b8b41220ba4388520) (C 0x8611111444344aa323663577baa28c5ac406173b928902758bc43114a65732b0879a23c1b9576cb900894065))) (B (P 1 1312918 (B (C 0x21242b594ac1bbc7c43465800a750c689a31427801347b9ca629bc16473ab653925c8369740312ba1) (C 0x7777777b5bb4ba10a0550c09683843a4b60973825ca18a0c13547697ba51903c239bc21526814c8596cb269a6))) (B (C 0xb2222226b8bbb9cc599a4740099963113031abc67245814286b57a3c2bc97840a597568ca60c5474a7015880ab) (P 7 0x184005604015440965082594089651001542005 (B (C 0xccc6cc2b7b3ba4552a016367450982854b3a1c679975c4b3018acb5a4760329043ab1621ac71936281728b) (C 0x5cccccccc152755444a4bbb787a216940a628b9517369c3a2b8710c54b327a89b02681437134a087598b6090a35)))))))
private def s326 := stateFrom [292,146,113,15] 872
private def t326 := (B (P 6 0x4842588c0cc430258910022300088a002 (B (C 0x2029222bbbb777711aa9317156a064934783012ba64c94b62830ca952b71a9536c165c87aa8549cb8c31825) (B (C 0x8333303469641544419205858ba2b78b20315c7a6471a02496bc5365412c09a86a49cbc7138c6a900751) (C 0x4094444449666858a99373bbb88800151ca38c2764ba10931304a672cb946895b723a80bc561a7521c297bc678203)))) (P 7 0x1140054300150c0962440088c002228008c4005 (R 0)))
private def s327 := stateFrom [292,146,113,15] 864
private def t327 := (P 2 1718616637445 (B (P 6 0x4500150c005430258910022300088a002 (B (C 0x62a66a61888123249ca0040bc13597797350a614b2c512a80cb7646821c0349b4b89c05cba364985b572a) (B (C 0x22252207c068c616cbc7388845361b84cb57361a909642a0b357c50a687c1b383417a99a25470b8ca190) (B (C 0x9999999a878a053a342112010bc64676cb9034a852b4381c692a5980a41752c085a7b325c171b5c68723) (P 1 1318917 (C 0x33333433379487bbb4771a4c6666a9825045821c970ab607a6925381b39b71c46a269a0b52c1b1c85c8421074a0)))))) (R 0)))
private def s328 := stateFrom [276,146,113,15] 899
private def t328 := (B (P 1 1312851 (B (C 0xb931024914c2281cc9991750b4a475c963a8012a8759c6b321042c931658b72c6680537b3a023a864) (C 0xc333333ccc0cc499904457709848a6ba8a263b47c95016372bca0943c947802b6491570b2781a580b16515622))) (B (C 0xc2ccccc111111359822b55570400492bab6154c7890a3098c4256137c1825479ba05438767a6392306b876b380) (B (P 1 1312851 (C 0xcbbbbbbccc3cc637536634019458a4015a68b42703912078169ac34bc5681340958342a7a9b2160972752597c)) (P 6 0x54014d6005351014d4205350214d50011 (B (C 0x99989593c876300003438bba27812710b452368ca2ca5834961b9703ba8456ba673410c59461b7c1ca456c) (P 5 0x121001450005120014440050c001 (C 0x303333393441444008005516c9425769810a3bb7c31a0682534051a867c61a42cb98582b0a7ba292cb9757)))))))
private def s329 := stateFrom [276,146,113,15] 888
private def t329 := (P 1 1118368 (B (P 2 4690453536851 (B (C 0x4444167666673a375181a3c0c8195c28a1b704953068425b173a463789c51bc02b703b59292bc86aa43) (B (C 0x772336766660bbb005c527ca18ab49b1825ca67304a132604957c36b0c28459ab0c58195404137a2972c) (B (C 0x3bbbb363333757c528489c7614a2a7015bc6248a919863b0c524b3c649528a450c82b01979810097c57) (P 3 0x1600a0508281408a0 (C 0x33436339999995bbbb744887126a0a9c0a83245761ac6015b437839b482761071289b52b485c576c40ac101)))))) (P 3 0x11405344414d12053 (B (B (C 0x6668a0c484c0809ac55583b725b431a6279b80cb972085c6a1640c518a2773c04351694a1b9182c94) (B (C 0x653b3161118888964ccc9506720578b014a639c094b368a1273186c29b4ac514aca3895739b272ab4) (C 0x2933c33825222981499b5551448ca757a8b05193c466b32805a19432895014b747a6c01c1960a367b0a6b274))) (R 0)))))
private def s330 := stateFrom [416,276,146,113,15] 885
private def t330 := (B (C 0xc1999993cc701116a022b5ab563556a4c7840c5802419b36a841925a7b309c10246ab7b3576a23926bac8871308) (B (P 3 0xc08cc290330940cc (C 0x22222204988baaa444959717989c156c6c6301a48579235a782401b928a47c951079ca8b4513bb306630b87)) (P 1 1118368 (B (C 0x23b444452c233615556a8b77aa5b09c239127c64950a1b809871b54c364235a986c17ab6805401a8c0b72678b) (B (C 0x4c333384064ac2c0a01102a1b1928c55296801ca574bb019c64a53734ca170265a1792b89b7337468648b6) (P 1 1183904 (B (C 0x26666663222800a7955945517c139cb1c90253a6b78b8652073a49620354179a574c3a0a784891b40a2b8) (B (C 0xa077777a9aa69600398291114c5b489c50b4a261874372816a5c07a6051982b1b642c92c6573a593b308) (B (C 0x86666605058a9a88ac4ab3bb17c91487acb25146931c63904b25a6528b3ac49b19537242a8670c538320) (C 0x4c444644477071ccc1118b088688a6a672383219bac465095a42c1b06347c1ba850280a1b6739c9b5528b0395923))))))))))
private def s331 := stateFrom [392,276,146,113,15] 887
private def t331 := (B (C 0x42444443555388b333969bca2960a261716159473a2cb0c7a08451b934583a0967b82a360cb0261c5959cb7c) (P 1 1118368 (B (C 0x11c121177765555ccc93b05892b290a83a6683974c051a20abc1853729175c9b4a368b94257024c30648b64b7) (P 3 0x11405344414d12053 (B (C 0x38333398591862488000cbbb5216a09b6045c71a2371250a46c3831680c429aba7524cc57439b7968149) (B (C 0xaaa6aaa3ccc305334800291226b184bcb85a1640793740629ab158ac538629412953c7061b77295c87439) (B (C 0x377070033c358155c98421a96a90b29b563804712c6c74015a23803a54298c191684ab25846c749bcb73) (P 3 0x14205350214d50011 (C 0xb4bbbbbbb50a580448880132999a53cbc389250a7616a137c45028b5480921a792c867510467217a63604231)))))))))
private def s332 := stateFrom [276,146,113,15] 872
private def t332 := (B (B (P 5 0xc08cb44414d12053444280a10cc (B (C 0x224442b786c3106ccc2130270a5683a7c1408b9565a49c8276b14b36c910781b59c9630a2b35893a) (B (C 0xa227253756116c63c70ac9a56219608149b253c79540127ab83251638bc74ab43608bc3a8784450) (C 0xc676656abaa7b88777bb5c3c1039249a839642705c1b2b7a5c310946a87b14950c0432818205315c61b0a4)))) (R 0)) (B (R 1) (P 1 852051 (B (P 12 0x54014d6005350814d40853540044e00cb31032cc08cb44414d12053444280a10cc (C 0x6888388b96266bbbbb939777cc2314ba784c10562945067c982a386b97c0315c2109ba7a3254591a0640a54)) (B (P 6 0x310330e00cc340330c08cc290330940cc (C 0x923222294999900000a44a8a7b6b36b1c06423915bca8b18a72c5964290457a81cb7308a55c360a84c611527b4)) (R 2))))))
private def s333 := stateFrom [276,146,113,15] 869
private def t333 := (B (B (P 4 0x44414d12053444280a10cc (C 0x8888888411c467744499900056ba7162c0a19c348b576ba79c34826181749320c50592b34ba35a6036125cb)) (B (P 2 2818354790604 (B (C 0x233339208911499476502871ba43a7651b280c4b8760c49a15321976458cc69b1530420c7cb56a) (C 0x444444406c60555c00c7317aa1872b32153c7ba9640b0536418ac9465029c78a8a962bc1a792168b35093))) (P 1 1118368 (B (C 0x9999999c220c838ccc16a557462741baba517b092834640163c79582928c7a316b542ca388340750216b0a5) (P 3 0x11405344414d12053 (B (C 0xaaaaaaa49294102441152b73786b05c4b51a0c37629896250cba17a90417236c7821604b83c739c934b55) (B (C 0xc9c9999bc31b40bba40a30c05278a1b72564910c83284951c6730915b4630a8065ba47769238281c73ba) (B (C 0xaaaaa1a32449893638678c6904c570ac5142b39768b4837965c21a4937086159cb7283026b12bb85c1a1) (P 4 0x58014d4405350814d50011 (C 0x7808888880523bb2b20025527741c66158ac07b923cb108935a4283b059246a74136a29c9a4b57c336a61c0)))))))))) (R 0))
private def s334 := stateFrom [164,146,113,15] 875
private def t334 := (P 11 0xe0002310008c0802290008a2002284008940022440088c002228008c4005 (B (C 0x6666976881191183357594008b7c20ba7213469c5c1a93584b27613520974a5c83b40b405c63014a297a2a) (B (C 0x499c949a0acaaa5656006162b487547213b5a8c9036b078159a24a50bc6218ba071839823467c21312c305) (P 1 1577115 (B (C 0x323033342ccccc277b2a5ab0648987943bc6518026b15983042a3c7250b1a8c671a59670ab950a13512b97) (P 3 0x18400560801581005 (B (C 0x77c77778aaaaa1820884252c9b63bc3579184b2069137205648a7a086c2b41a49062369045c2c15503c131) (C 0x444444434a0000000581666828b5397b9073a65c1487560192a38c40562c8b312b7c618a9a85139cbc2692bb17a))))))))
private def s335 := stateFrom [164,146,113,15] 869
private def t335 := (B (P 7 0xa4002288008a1002250008910022300088a002 (B (C 0x5cccccc999989111162aab554a5403781460a57829b3392c8a7406bc9b16a78205b01732316c4a2067b83b) (P 1 1327109 (B (C 0x66666a6bb9bb04008424a37b95c6570843c92a17b32ca514986b30294a1c1903582182a6a7258c581) (C 0xcc1c7ccccbbbbbba993a95931aaaa70843a245761c09388045c76321bcb6a579304ab1358629782609215842641))))) (B (P 8 0x302008a4002288008a1002250008910022300088a002 (B (C 0x10000001111c15a8a3b686a666243a87342b068c57197c069251b8a012ab638c565b439839a547cbc5c779) (B (C 0x6c6606633b385705508bb94321a0a4786123cb5236b9c75a4163459b01879cb57822594cac871a7c0) (C 0x9aaaaaaaa999929464441513c0c6c08b28281a56b09c7303bc1467895a964731b5cc7204568b73512401b53c627)))) (R 0)))
private def s336 := stateFrom [280,164,146,113,15] 884
private def t336 := (P 2 2371678150658 (B (P 2 2766622302412 (C 0x159999911111175577b26c3343aca830069a7840321b5630a8251bc7491574c86203cab84295b26762bc4bc5)) (B (C 0xaaaaa867777773330902b2432bb480c95750b6c92813a4965b312a80a7392b081c2b1c7368140c541962565) (B (C 0x6777977c66666bcca1880822208345abcc21463985b0a3a7280165b976ca809415285304b9531a0b41791c9) (B (C 0xaaaabaa888888ccc7592b1c1c19034626c38701594ab662954b0a317a8c7219b54190743530456bb722917c) (B (C 0x99979991111112522366b435a45800620b89643175aa167084c3b991426c5b38a4278c0b7352ca3b8ca7a) (B (C 0xb500000bbbbbb885a52612c22247c5a904157c32689a7a8694b1c350b8529316c23c4786061379410a18a6) (B (C 0x4494442c21699532728b17c92b1805a639c774530196cba04c89a25632c85ba6ba3671a5713453) (B (C 0x72c222214490761bbb6c3408aa30a5c4126983b542ba1c8769241bc36908968b10a58b673025c9751) (B (C 0x4434444cc2879556993a8cb20a1cb70a84913560243a1586794c593168a780c695a659b37b1213767) (C 0xcccccccccaaaaaa7987770b4052529311c51920478b631476238a905ca970234b65068ab39743268bb58481650)))))))))))
private def s337 := stateFrom [280,164,146,113,15] 859
private def t337 := (P 2 2371690733573 (B (B (C 0x80062997a46393c55b594c81bb14b52c7439108616832c5a94702976c43ab7ac945831a5683b277) (P 2 2371678150658 (B (C 0x818888800002c15aa3446259246791367a2908b1c5347a8c520b19801563c9ab45bc0963b7c2ba73c5) (P 2 4690969444557 (C 0xb11111111296622230805bb3bca84a97085a270438b6c94916b2c7a80162397850cb8c4650374ca55a397653))))) (B (P 2 2371678150658 (B (C 0x6222929c673cbccc3a888050671445174c0918652ba14b3ac92058968c5ab7308a0b573921a673b493) (B (C 0xcc6c8ac4644220069ab18b8173034b5a96c073213026b15c879c420671a9514b98277598a5954a6) (C 0x888888888bc20b7bbb6c1777750364269a38594a1b0c3264b62c079a51827bc3619a705a4261c91504130a53c)))) (B (P 2 2371678150658 (B (C 0xbbbbbbb0454778a30977aa06c2433c5ac386740b29569254b70813b473098a21721c08a915610956a6) (C 0x9999999991ccc5b22a5a62a32440b8132076975014bca368364c17b850a9c821456a0248c10b378ab53bc75648))) (R 0)))))
private def s338 := stateFrom [276,164,146,113,15] 889
private def t338 := (B (B (C 0x993991bbbb8a48c70c10b15724741657c2ab839458a394206c79b4a03c728cb6a21632500563889) (C 0x8568888000000633646bc51995c3572ab292437c50861a7ba12854c3680369ca4b1953a07c4167c289bb9a41)) (P 2 4605065904333 (B (C 0x4bbbb9b4655452221609ccccca7486380a527b194c3883759a2b416b42607c193ca76201108ab9390a5321) (B (C 0xcbbb1bb299999616681713ccc3048777368915c402a056c432a918b9267a1584c2a98405340abab7c5265) (B (C 0x9999999c3cc0c661117a73b8b3520a515a24c8306b7b25943ca8609c61a87402b0167c4736481b882724b) (P 1 1327309 (B (C 0x222272216478aaa6667b31948cb1c496b382a059c2380547a624a6b37580516a83915a03097c475cb) (B (C 0x5b553551181c6363b93834ac79a609582c7a1b3274a0b19358516b843a7c2840c61b70624095c926b) (B (C 0x22b2b3b05988006a5599a24c864ac815b2964034923807c165280591a736a6c50177c3ba1b93975a8) (P 1 1577165 (C 0x9cb999999222221404bbb050aaa73865a30196b847234b98a21c06924b580761ac61572807c354856b3014cc)))))))))))
private def s339 := stateFrom [276,164,146,113,15] 872
private def t339 := (B (C 0x55555552593339099988a4424a8caac07b1c601173b40986c52c963b72084a53b986a41048ab7c1268a7c27376204) (P 1 803021 (B (P 2 2818371621068 (B (C 0x177771b61138289466a999ba204740c0829a16b354a54670389217189652c439b3c6abc08553cc35b) (B (C 0x19511bbbbbba49795807701c6a6813a502cb78692b65408c9a31ba9504c867c43290234c32875a3) (B (C 0x27717a222124300155b6ba671989b6a50392148c8c725a4639172305c4b19b0564ac4308b578bc3) (C 0x88888880700001513a3c467aac76c9314b0975182c636b53c70812a8013c25a49a643295b7241c2a490bb5))))) (B (P 4 0x380330c08cc290330940cc (C 0x17111114444448c2888cc50a6775a9b2ca976382501bb821970345a142806c5396704b3c5c3a98b032a669)) (R 0)))))
private def s340 := stateFrom [276,164,146,113,15] 864
private def t340 := (P 1 606413 (B (B (C 0x6c6666666205a4521a4b339b541c09b5815b29817c03a49076ca8412b60c523a718a394158b7c3274798b) (B (C 0x81888881c4c05500bb1aabc9422167353059608b1ac237739b1048ac28c50b3264aac75429276ba649549) (B (C 0x2522425b9990bb004437995b8a71566b60ac18954328ac2350761429b07143ac39b81c780414a67c3c) (C 0x6669666664444770332b2b323bbb4298591c12ca538714b09819a064375c6473ba25103b498c027807ac529aac0)))) (B (B (C 0x1111111aaa60b000874c6344c2ba587714856c2397ba20b8796c3541ac085b973234ca9590362456863) (B (C 0x8ccc8cc6944636663338922a94087a7904b5762a1c8a6041c87352c47695321b59a12b031c2b10585b) (B (C 0x3383333ccc68450165b5bbb74a192019c80376b52aa40593b28c63c4827506b57b2a917a1469a2188) (P 2 4605065904333 (B (C 0x1277777101b626b8b3665a412847493a825cb015a4b9360c12712603a9bc60583cb5c9ac70289b) (C 0x66666666607475445522411c83b9810a261a9c7b58234943a2c7180567852b4ca31b392578005cb97abc340)))))) (R 0))))
private def s341 := stateFrom [290,276,164,146,113,15] 866
private def t341 := (P 1 409760 (B (C 0x22222222243494449905c550055a3b81c6104938bac67559b0a4c673823a4689b17ac076538b7817b9610) (B (C 0xbb6bbbbbbc377ccc0951213663324850766208abc74315574c02a1938b37c01984a5968c34a1a920819a5) (P 1 802821 (B (C 0x74a77771222a10aaa6c0b4480c183693691857c4b23a39a2c4b5018721a8c6b50b405826c345b799560) (P 3 0x1140054300150c09b (B (C 0x27777770c21c50cc6684382a1951189a43c07b25ac72408b536720cb3649146a50b3863bb59a094) (B (C 0xbb4bc4a2244323165c9936b129a8745c54706b2918a0bc239481785c726aa35681a746b) (B (C 0x74141417797aca0a99ca8b24650a5b8960137c429168374c05478a6390bcac85362b320135297c) (P 1 1327109 (C 0xaaaaaaaaa552560026922b8331b7306a3794086b52c10c23486b57a5067c24b83b159c2461874c8947995)))))))))))
private def s342 := stateFrom [164,146,113,15] 857
private def t342 := (B (R 0) (P 4 0x2500148c00523026c8a005 (B (B (P 1 565250 (C 0x777777777c23a95385c54bbbb2a5401c2a06647b8510264c930618b439a5c7298c45361b320ca519980acb148319)) (P 6 0x288008a1002250008910022300088a002 (B (C 0x6111111668a660b0424b8b2223a5759475312906b8cca1293675b8163028b945238704ccb4a908467c09c) (B (C 0x222022933033896711bbac0cca405534c8b61792350a72b3c1096823981b4675c96514b1a7486a7cb8968) (P 1 1327109 (B (C 0x9799995111c000aa7722b53c438b106c9a5342629b30c145a915a7238c4a64bc587b86228971a660) (C 0xbbbbbbbbb73333372704aa664444282599b5803a6c4179816037952c4b37ca620414c650379aa81c2581651c07a))))))) (R 1))))
private def s343 := stateFrom [200,164,146,113,15] 857
private def t343 := (P 5 0x940052300148c09b2280148a0d2 (B (P 6 0x288008a1002250008910022300088a002 (C 0x93333b3339999996c55860111184ab8279463180ca27b7ac65243b0839ac58062114075bc82b4265a71c670)) (P 7 0xc0802288008a1002250008910022300088a002 (B (C 0x9c6199988818884ca2320b95a17c7a9b5483162b803416752a984c3120a5026b5346b5342cc60c7a7) (B (C 0x1111a15676ba66577883340ab99294076a5c81b471c896b53a160783a2c58b3c602234b5c83a57229) (C 0x4bbbcbbbb444444440157361aaaaaac87624a6157cb390283bc65012a7b495726130a109c87258c2350693390195))))))
private def s344 := stateFrom [164,146,113,15] 856
private def t344 := (B (B (R 0) (B (P 1 409683 (B (C 0x1111111115453554c727242c2540a8736919b8c325a46723cb74098a51a05cb76487a2094c560b638b93c) (B (C 0x6066666b71813bb12acb77745093ac3414367850ab925986072b4c36983ca12b7ac745812b519525a14) (B (C 0x255555810421110004797744cca962ba83596b0321478cabc679823105210cb764374c01a839658caa2b3) (P 1 1097937 (B (C 0x3000b30444a888129b5155632182c358670ca9412c27a6b10984048196b27a15694a7cb0993ba5a7) (B (C 0x3bbb2b34443c772c020830015627ca765b38ac9024a4290685c3bb47c812509107968c59a618ab793) (P 1 1183953 (C 0x748888888c2cc2b42229b17791115037a65a308b1c94623a89c264b178c4251b096715b2c60954b360a39a47))))))))) (R 1))) (R 2))
private def s345 := stateFrom [164,146,113,15] 845
private def t345 := (B (B (B (C 0x122222222131ac60570500955aa68143bc7693b78c041a5b82a795c41321c458760a09546a7cb83946a963) (B (C 0x2999999991a523bac066667430c0781b523b0489c53a172b7b48c263a15921a680bc36a40c5137085c40747) (P 1 606413 (B (C 0x888c88388502599272444426c65013a76c310a4b5768c9ba7108c9526856904237a4b2c9516739b1ca3ba) (B (C 0xccccccc4848841593a92909846b7056ab190712b53c84ab5a078c4326c875a63291984ba63327605b1321) (B (C 0x9baaaaa66666608174902c749b3c5186c5b173980a423a4915b708a6b1743850970614c83427522c0c) (B (C 0x66666c6838888a31472bb14aa023c945807914b5c263935701a4b2c68a347251bb4a08c92c0a7157591) (C 0x96766666699999aac4858222222473b1035550167ba234892b3164ca97069bc53814a2470ac835c8b01780a7c4)))))))) (R 0)) (R 1))
private def s346 := stateFrom [113,15] 835
private def t346 := (P 5 0x5200712426c4a00512801c49004 (P 12 0x1900006200018400054000148000510001300004a0001240005400414401052004 (B (R 0) (B (P 10 0x302008a4002288008a1002250008920022440088c00222800889002 (R 1)) (P 4 0x308014c100530801cc1004 (P 12 0x304008c0802290008a200228400894002248008910022300088a002224008d0004 (R 2)))))))
private def s347 := stateFrom [113,15] 834
private def t347 := (B (B (R 0) (P 3 7061768804149567495 (B (P 4 0x15014c5205319014c62053 (R 1)) (P 2 2370843484167 (B (R 2) (P 4 0x28801c9400523001492007 (B (R 3) (B (R 4) (P 4 0x228008c4005308014c2007 (P 12 0x380008d0002310008c2002302008a4002288008a1002250008920022440088c002 (R 5))))))))))) (R 6))
private def s348 := stateFrom [113,15] 755
private def t348 := (P 12 0x704009c0802690009a200268400994002648009910026300098a002624009e0001 (P 12 0xd8000350000d2000344000d0800341000d02001e0002740009c8002710009c2002 (B (B (C 0x98607a17b81055ba7c04bb89580623342b617485a03c4c5ba10637992c17a5152b4977b94c0629c1a58606c8a) (P 10 0x12800049000150010510041480105200712426c4a00512801c49004 (C 0x2184ca515c4963ac87758922a0bb7621ca5489b39504382bac60452137960c371523964c609371a7481caa86))) (R 0))))
private def s349 := stateFrom [898,113,15] 736
private def t349 := (P 12 0x690009a2002650009920026300098a00299000262000950002520009300024a000 (B (B (C 0x2ccc2c8048685732560346230bb57a11896189bc752034a7320b941c5c87504369b4ab539b5a7c2a36974206) (P 2 1443994353681 (B (C 0x88888895139610b2b161a51240977bcb43826907a5c7928a43c61585096a12c35bc60a46abc5340132042) (B (C 0x4aa2c177c1b323bbb502008963ac54879b6a24130856390ab54128a73b582c014960873b2491765617693) (P 2 2542692540433 (C 0x78888b31323371202772112646301599494203c576ba15a861c0b23783071a296c53c40bb65ac4abc80687a41b)))))) (P 3 5908847128360558599 (P 12 0x44801ca40cb42801c8c0cb19000062000150000520001300004a00018801c52011 (C 0x888388b722ac9963a93bb0a06a6a27552179c643508b5b804679c31829b063a4c1c049607416371b842a2cb32c19)))))
private def s350 := stateFrom [146,897,113,15] 839
private def t350 := (B (B (C 0x1511114220c2c4b79c36cc747939a658b3a2c3986b1042a7a21704589b3128459bc76ac47085360793660ab) (B (C 0xbbb0b746064044402a66a8513a39c723a8a347bc159206c951246b783b6842a051965c1371c3b9750a892) (B (C 0x828088746790997226636ab7a7b401355a5436b9c701835921748bc684c92106ab6c7a3928c04bca53b2) (P 4 0x2500148c00523026c8a005 (C 0xc33733999916277227b886cc24b5a018a625134b07ca96a04c85637193902b87164cab6940c25b731a452845))))) (P 6 0x2280148a00714828c6200715001452007 (B (C 0x9996993a603b6763381670bc313277a548c2459a871b06cc781a4056b395b38a6702ba238c7b12209501421c4) (P 9 0x1120072483310a00542801c910cc28801c9400523001492007 (C 0x4333307776b04c6c00164862179b827ac3b8046251562139abc84379048c6b2a592b79ac54153a741618c05)))))
private def s351 := stateFrom [897,113,15] 744
private def t351 := (P 12 0x690009a200268400994002648009910026300098a00262400a6400098800261000 (B (R 0) (P 2 1271339978756 (P 12 0x150000520001440004c00012800049000150010510041480105200712426c4a005 (P 12 0x45001111004448011120074242590a00542801d090042243306400018800061000 (B (C 0x650865ca25c3c35368948912476b3c057c06549b21a01265c3bb7248a4b37a801a8b7a1990c15) (C 0x626c64827999a2bc0a888204c0b91430b9285a1761968cba732069a827c045b785a33a405c53b4761406c5321)))))))
private def s352 := stateFrom [113,15] 665
private def t352 := (B (P 3 0x14c00252800949002 (P 12 0x950002520009440024c00092800249000590009620025840095400254800951002 (R 0))) (B (P 6 0x59000962002550009520025300094a002 (R 1)) (P 5 0x1d0004708015c100570801dc1004 (P 12 0x9300024a0009240016400258800961002550009520025440094c00252800949002 (P 12 0x740005c8001710005c2001704005c0801990002620009840025400094800251000 (R 2))))))
private def s353 := stateFrom [402,113,15] 885
private def t353 := (P 2 4569867264007 (B (P 1 1097733 (B (C 0x1202c61a1cbbabc748407873259543a0815c967b5329a71b8c021b980a74c87b646374936401c0ca6a) (P 1 1118355 (C 0xbbbbbbb66206335339992c44c39461587018792b6ca54a54219c8637b639c4207891406a2c135a7a5c0a800472)))) (P 3 0x11400543001512007 (P 12 0x4280056000054000144000508001408005100154200550801d1209344424d22007 (C 0x44444444458505b37367bb8087c2152c9801b367ac2398b0a167453b8a709175a63b8096c2abca02619397565)))))
private def s354 := stateFrom [532,164,402,113,15] 887
private def t354 := (B (C 0xb20004bb8b49c944991c172537801a60197b62c458a78a6c4253b90bc45398a6127c453692a833b2a1) (B (C 0x773738882c456444150092a973a867b1682ca3054a491520c368386409521c0b9c514a5bc02b6ab2) (B (C 0xaa666cccc52151b173b7240a463836913ba8c054745970a182b3ac2b73108520b9c807419485729b) (B (C 0x99988000b0626771c564792a4c37ab28139406542509b1683c9067152bc31760ac87345c1aba5b) (P 2 4742261575827 (B (C 0x61bbb61666c9c7704cca78a0245ca8364b2901520ba9374561b68715c34979a238c59274213051) (C 0x777777c099995151aa1212b5b64c381b3806a2c59739a68c5b702795a26148cb42051a064139a83cb850)))))))
private def s355 := stateFrom [164,402,113,15] 845
private def t355 := (B (B (C 0xaa7aaaaacb4412b9827022915b9370c851c58634719b0a0359a27618ba41b68329c04756b9128396c6445) (P 1 606213 (B (C 0xbbbb0bb6366615838a2482a199405c7374c063a1b928c6a84125039b69537a2812a190759487c3ac26c) (P 1 1089746 (C 0xaaaaaaa5a99999b7588c4434c4822731076390164bc528a33b2c1486507a91682c45b402397c68810b527c5bb3))))) (P 2 2542642020499 (B (C 0x8000600099982b5a11354331551262ab47cab1c9a345602b847503b2869a098a13257b3514a6b2c871976c6c398) (B (R 0) (B (C 0x66a666699099577555881758814b00a3bc253c4082a6791c92a6b73410697584012b83a5b047a13c192c24470) (P 1 1089541 (B (C 0x9999999233332ba122c50cc035734816238b7c614950264b0a92715c93b24750cac536a815a68048717b7cb) (P 2 4741665964037 (B (C 0xabbbbbb40484313770028a125c1968bc758923a4109372c5460a8b437021856a4901656cb3207a52385a) (P 2 4742261575827 (C 0x40000000a11119446996c63552b58ab726b3c01a98542273a4815cb90149c563875189a2b6ca4986cb337273c4)))))))))))
private def s356 := stateFrom [402,113,15] 768
private def t356 := (B (C 0x53187a2c30a481310199ab84572b942bca65017867c0354821b5720391450916c98a7689b6364c43ca) (P 2 13400322154503 (P 12 0xd8000350000d1000342000d0200344005d0801742007c4824f11093c8801f14005 (B (R 0) (P 7 0x64000188000540001480006200715001452007 (B (B (C 0xbb3bb36667c4acc033a4a14468695207c71253a09cb482ac54b61093b6c345a98746590182a97982108b713) (B (C 0x56955c7cc16680399907a00a7862b1b9b2653c41a08243c58607ab5c697a804107a3c4a289194237b8413) (P 4 0x45024d1109345004511011 (B (C 0x99859aa8aa1111bbb844cc770536b421b670958ac3015672ac9b9a1b4087567c423026544298328931c) (P 2 5506149449745 (C 0xb959999bbb4b50277255aa6271014ac4365c189702ac82167539b09b75a1246873a10429c683804b6c305238)))))) (R 1)))))))
private def s357 := stateFrom [402,113,15] 635
private def t357 := (B (C 0xbbbbbb855558ac887a4a269a4574c945abbbb885846310a310596824c792360b5c784b5c846a201a5c738679c22394171209) (P 3 0x16200755001552007 (P 12 0x990002620009500025200059000562001550005520015900016200055000152000 (B (B (C 0x6223c59562bb545c461949bb7a80173b13a07869c244087319ca52396b50a528a496b709ccab1246c3) (B (C 0x2888b56310b5b0160911372c64419c7a80536b472c346b908a8b21c30b10a793135a9785a95570) (P 1 335889 (C 0x7474368371090b6697a94057781c4ba5275ca263b9480b19c2843a6543190ac6907a388b132b680145c5c2c)))) (P 2 13365962383367 (R 0))))))
private def s358 := stateFrom [15] 494
private def t358 := (P 3 4179464578771683334 (P 12 0x1c801c710041c20246900a170010590041680105880416801c390080e802038808 (B (P 8 0x64801d910086220298900a62801d8900462202470895 (P 12 0x6300058a0016240058880170801dc1004688021a08086500119100464801190804 (P 12 0x710005c2001704005c0801690005a2001684005a08016500059200164400590801 (R 0)))) (R 1))))
private def s359 : State := ⟨[],(initialOptions.drop 462),initialPairs⟩
private def t359 := (B (B (B (R 0) (P 2 3470363758596 (P 12 0x350008d2002344008cc002328008c9002350010d1004348010d2007324258ca005 (P 12 0x5900016200058400154000548001510005300014a000524000e4002388008e1002 (R 1))))) (R 2)) (P 5 0xb80603a0240b80301e00c0780b (P 12 0x560101680404e0101b00305c00c1380306a0181980805a00c0e80605602013807 (R 3))))
private def s360 : State := ⟨[],(initialOptions.drop 414),initialPairs⟩
private def t360 := (P 12 0x748009d1002742009cc002728009c9002722009c6002714009c480270c009c2802 (P 12 0xd1200343000d0a003418007c0009e8002790009e2002784009e0802760009d4002 (P 12 0xd8200358000d5000352000d4400350800d300034a000d2400348800d1800345000 (P 12 0xf40013b0003e8800fa1003ea000fa4003e8200f70000da000364000d8800361000 (R 0)))))
private def s361 : State := ⟨[],(initialOptions.drop 366),initialPairs⟩
private def t361 := (P 12 0x7c0005e8001790005e2001784005e0801760005d4001748005d1001742005cc001 (P 12 0x64a009918026380098d0026320098b00262a0098980261c0098680261600983802 (P 12 0x692009a300268a009a18026700099a002664009988026580099500265200993002 (P 12 0x706009b80026d0009b20026c4009b08026b0009aa0026a4009a8802698009a5002 (R 0)))))
private def s362 : State := ⟨[],(initialOptions.drop 318),initialPairs⟩
private def t362 := (P 12 0x9320024b00092a0024980091c00246800916002438005e0009740025c800971002 (P 12 0x9700025a00096400258800958002550009520025300094a002518009380024d000 (P 12 0x9c4002708009b00026a0009a400268800998002650009920026300098a00261800 (P 12 0x728005c9001722005c6001714005c480170c005c2801706006780009d000272000 (R 0)))))
private def s363 : State := ⟨[],(initialOptions.drop 270),initialPairs⟩
private def t363 := (P 12 0x4d4009348024cc009328024c60092e0024b40092c8024ac0092a8024a600927002 (P 12 0x52c0094a8025260094700251a0094580250e0093c0024e8009390024e200936002 (P 12 0x56800959002562009560025540095480254c009528025460094e0025340094c802 (P 12 0x5c20096c0025a8009690025a2009660025940096480258c009628025860095c002 (R 0)))))
private def s364 : State := ⟨[],(initialOptions.drop 222),initialPairs⟩
private def t364 := (P 12 0x6b000da880369200d780005d0001720005c4001708005b00016a0005a400168800 (P 12 0x6c800db10036e000db40036c200da30036a800da600368a00da900369400da1803 (P 12 0x44e0090f00243a0090d80242e009078027a0019e200378400dd1004748011d0804 (P 12 0x49a0092580248e0091e0024740091c80246c0091a8024660091700245a00915802 (R 0)))))
private def s365 : State := ⟨[],(initialOptions.drop 174),initialPairs⟩
private def t365 := (P 12 0x394008e480238c008e2802386008dc002368008d9002362008d6002354008d4802 (P 12 0x516001438003e0008f40023c8008f10023c2008ec0023a8008e90023a2008e6002 (P 12 0x5520015300054a001518005380014d0005320014b00052a0014980051c00146800 (P 12 0x598001650005920016300058a001618005700015a0005640015880055800155000 (R 0)))))
private def s366 : State := ⟨[],(initialOptions.drop 126),initialPairs⟩
private def t366 := (P 12 0x26c0089a8022660089700225a0089580224e0088f00223a0088d80222e00887802 (P 12 0x2b4008ac8022ac008aa8022a6008a700229a008a580228e0089e0022740089c802 (P 12 0x30e008bc0022e8008b90022e2008b60022d4008b48022cc008b28022c6008ae002 (P 12 0x34c008d2802346008ce002334008cc80232c008ca802326008c700231a008c5802 (R 0)))))
private def s367 : State := ⟨[],(initialOptions.drop 78),initialPairs⟩
private def t367 := (P 12 0x1e8000790001e2000760001d4000748001cc000728001c60006e0001b40006c800 (P 12 0x2d200cab00329c00ca38032b800caa80329a00cad0032a600ca58032b200c7c000 (P 12 0x34c010d180434a010b30032e800cb60032ca00cb90032d400cb18032f000cb8803 (P 12 0x3c800cf10033c4010e88063a4018e3003364010e600338a00cd5004358010e1803 (R 0)))))
private def s368 : State := ⟨[],(initialOptions.drop 30),initialPairs⟩
private def t368 := (P 12 0x1660106680315c0105580415a010538040ec00c370030ce00c3e0030ea00c36803 (P 12 0x1d800c728031d4010730071c600c728091c60104e8051ac00c6700318e00c5b004 (P 12 0x1660005700015a0005580014e0004f00013a0004d80012e000478001cc00c79004 (P 12 0x1ac0006a8001a60006700019a0006580018e0005e0001740005c80016c0005a800 (R 0)))))
private def s369 := stateFrom [31] 888
private def t369 := (P 12 0x308008c1002302008b00022a0008a4002288008a10022820089800225000892002 (P 12 0x68000d60000540001480005100014200050400140800380008d0002320008c4002 (P 12 0x502009300024a00092400248800921002482009180024500091200244400910802 (P 12 0x940002480009100024200090400240800580009500025200094400250800941002 (C 0xa47777777a8a928c3a50146bb5486ac20137a1835c60904b61923c7196b352c0259b6293540b41c8)))))
private def s370 := stateFrom [224,31] 858
private def t370 := (P 11 0xa08031a00006400018800061000182000580001500005200014400050800 (P 12 0x288008a100228200898002250008920022440089080228800ca10032a000ca4003 (P 12 0x60800d8100360401180809182038c8002310008c2002304008c08022a0008a4002 (B (P 1 1116162 (C 0xcbc5ccc003020088888bb2bba52146839ac48701b527041cb29a65c08b4352169416327b56a791725a39317aac039)) (P 10 0x4880092100248200918002450009120024440091080268000d90004 (C 0x5bbbbbbbb555555554444408c25c3b14620987948c713602ab548a62173079c1a2686c4917a2a983003a1687309))))))
private def s371 := stateFrom [97,31] 875
private def t371 := (P 11 0xc1002302008a8002290008a20022840089800225000892002244008d0004 (P 12 0x580001500005200014400050800141000502000e0002340008c8002310008c2002 (B (P 1 1118210 (C 0x7162222444484471bbbbb77771c1095b04a8129536c90c2a78153624b713c8a5b369ac80b2691760ca49353c8a865)) (P 2 4707293663234 (P 12 0x5400094800251000942002504009408024a0009240024880092100246000914002 (C 0xb99999999c8bbbbbb24747895b61ca20a05bc3217689b2846501314a25367cc40763a2610783a3015a85c))))))
private def s372 := stateFrom [97,31] 871
private def t372 := (P 3 0xc400b30801cc1004 (B (P 1 593922 (P 12 0x320008c4002308008c1002302008a8002290008a20022840089800225000892002 (B (P 4 0x5100014200050400140800 (C 0x7207777388888646c633bc12b2c94980514796ab23c9621784c3a57863214bcac30a45bab156050ab3260175c0)) (P 10 0x4600051400144800511001580001480005100014200050400140800 (C 0x63333333c08000cbbbbbccc456ab7c3804126a919235074a6830bc5a8942567b4128ab697149204718a12978c))))) (R 0)))
private def s373 := stateFrom [385,97,31] 887
private def t373 := (P 12 0x51002d42007504011220142a0008a4002288008a10022600089400224800891002 (B (P 4 0x5200014400050800141000 (B (C 0x45c9c1888ba42024a0a45117b687c6b3780a124971a92364b05c82a1450b33069290c45c1b53539626ac) (C 0x6666a06b1111147840cccc7999b0cbb3c259a407682196740358a614c978a055387249b8a40719a32258a3265))) (P 12 0x484005180014500051200144400560000540001480005100014200050400150004 (C 0x8999999998888c8a72222aaab54154b82c736a00b963a4c857982ab14c63ac1356072623751b70513c0746140))))
private def s374 := stateFrom [162,97,31] 888
private def t374 := (P 12 0x380008c8002310008c2002302008a8002290008a20022840089800225000892002 (B (C 0x74aaaaa7838888777c72444193602120ca9684b51368b5340c179a874319cb565b90234c65290ab30821b9c57) (P 1 1575124 (B (C 0xbb42bbbc1aaaaa155552111204c399a65b491837028137c549b26ba51420379a6c0837c5862400362874a8b76) (P 2 6665836961799 (B (P 1 1122306 (C 0xb58c5556966666bbbbb9999137a87643590ba182c72b0c945a3856b931c2a0168a049a4c2103734c22831504)) (B (P 1 1122306 (C 0x51744445ccc9cc05555a300a3b286a63b4c092817b84c95063714c501a39282b70ca9a718230b61738715496)) (P 11 0x144002508009408024a0009240024880092100246000914002448009a00d4 (C 0xbbbbbbbbb53555555880645436ca02789172901c4a368b5802c6a190157986caa381247c9637274c2a19)))))))))
private def s375 := stateFrom [324,162,97,31] 869
private def t375 := (P 1 659668 (B (P 6 0x46014d140532840089800225000892002 (C 0x9992499990b00aaa3777b22cc3cb4bb145563812c079b46a17a82954cb690a72b56c3cb6a40835184710723c8683)) (P 8 0x28431d1805345014ca100226000894002248008c400b (B (C 0x1caccc802242263006463aa11111b75822b0c134586795978bc46103c206a3479815b7346b6953a9a7402a890) (B (C 0x177377781888803203aa999100a1c55b0b8971a46c35c56184a3b92780a93526409264ca437c2b6ca924bb06) (P 1 1327115 (B (C 0x8c1bbbb8848884663497cca995992513250769ab8314c26bc83749a0b867c49a53941503a02a7c1ba57016607) (P 5 0x16005352014d4405350814d40853 (C 0xb1bbb7bbb55555526666372889110c45a26b1370c4949c061ab732b56283790c8156c30a437029aa49879c824a)))))))))
private def s376 := stateFrom [322,162,97,31] 872
private def t376 := (P 8 0x49002d22007448058980022500089200231002cc2007 (B (B (C 0x999b96231163604443c0254bac184a90bc7563524ca8b9630916423b0a716087875092157738ac1) (C 0xbb3b8bb0000002c82c66379cac18477810493572ca6461a0b5973cb0263c895ac91a54256938216b34a527a)) (B (C 0x444484c1718115a00a85a3355557b866521b90c648a36724913abc841053a89bc530b29a370ca97cb221c962) (P 2 5566325071879 (B (P 3 0x18200750805940816 (C 0x8818888444462505299a1cc5a739cb47c0a86b2951391670c52ab8459c10ab2a706324753b69831c6102ab)) (P 5 0x16001661002d8200750805940816 (B (C 0x78111115556533b324769b6807ac0a915846c7b3c498b17623a153794b60228b3a56302b41a409c952ac) (C 0xb6bb2b88888a7a17c62a509a86b43257c5b3269741ca0b8ac1723471482c395c69a4134579c1953b))))))))
private def s377 := stateFrom [162,97,31] 865
private def t377 := (B (R 0) (P 6 0x31002cc2007288350a10d429002ca2007 (B (P 11 0xc8002310008c2002302008a8002290008a20022840089800225000892002 (B (C 0xbbbb7bb10a3807552222013c7a641ca945236078402c8569a3bba521073962c98516c5b789381a091486) (P 1 1575124 (B (C 0x828a88893333404420229996a7159b48632c5a10c3726081ba586429a01579c607b14ba0c5c3b74891bc) (P 2 6665836961799 (C 0x9999799992aaaaa8384006b7114c50c6c0178a9b4235cba18247309a801736b43ba4185622570866521423736b)))))) (R 1))))
private def s378 := stateFrom [292,162,97,31] 890
private def t378 := (P 1 1130507 (B (B (C 0x87b00188c889b52b99bc2a71a3565acb326981403178c46ba0908597bc264293a4104695704ca3652) (B (C 0x88b523333337772bcc106548567018479a6c51b20a9cb1206357837c1b069243c5a026ab1894ca944b) (B (C 0x9a7a169995907310002bb067913464872bc5a9138c3520417baa93027bc5106b256ca284ac8b15438) (C 0x9933c339aaaaa888886776c9565494712541c29ab3067173ab9204c63a8756c2b050846abb074823156cc1502)))) (P 1 1183904 (B (P 2 4983052439764 (B (C 0x7774860000061663b922115489cb856c9a14b237ca20156347b706b231a481302945a8b3273c789c6) (C 0x40040023333322242b55b799a96a8cc6835a92c10b4128c03ab94503256b7a9c965871bb674a11503748719))) (P 5 0x14400b490351220d44843512400b (B (C 0xaabaaaa9999925365b117b3060046152381b4072596c45c0a96b821a951cb307204c7389841637ac7b38c580) (P 5 0x1600a061002d440a0602351408a0 (C 0xbbbbbbbbb8333337888877779aa5c01c687542a93102503874169ab38750ac4141932c067a562c96c49210a296))))))))
private def s379 := stateFrom [292,162,97,31] 864
private def t379 := (P 6 0x31002ca40d4284350a400b190280620a0 (B (B (C 0x7477777222248450aaa065bac088896b391cb2861a37504390748b516a724a9086c1b08ac53641c13255cb3c) (P 1 1130507 (B (C 0x600700c46664111429338a32a22b57cb165923a10c748b51c089432a0619342a8c82b7a4357906589c86a9) (P 1 1183904 (C 0x22222222230009a99babbca35cc6111447354727b9410a6835891c0b53a46209b6ca514c1476508a386b0b388c6919))))) (B (P 10 0x520281808d4502280e00d64a0351220d4484350680d6484280620d6 (C 0x16aaaaa11111176666778722004b9ca54783192b6c473095b81c2a167029c3bb208593a6c458c45395b823)) (R 0))))
private def s380 := stateFrom [196,162,97,31] 862
private def t380 := (P 4 0x260010940042480109400b (P 12 0x320008c4002302008a8002290008a100226000894002248008c400b290350a10d4 (B (C 0x96662661ab1111c29328bb4a13534012ab87539c7a589c03b26619abc2485b7084c56479c8047030c592) (P 2 6614267988180 (B (C 0x2222220a1b17115aa33cbb895764b456c9072a839a01734c56821a3b568c09bc8137389c75208ba04614) (P 1 1589259 (C 0x9991999900000000777bbba5a44746810689ca451b72432a719c86b907ba25c384b271a6c55cb8631a623385c32)))))))
private def s381 := stateFrom [292,196,162,97,31] 866
private def t381 := (B (P 1 659668 (C 0x4844444448222088550bb9bb66691921a7c23c21a74b6c08937c63a5b90814285a0b93cb61293570a1057593681)) (P 4 0x31002ca40d4284350a400b (B (P 1 688176 (C 0x9393333b9bbbb7aa78871955711c25c0a651236b8097ac40c82ba16793ba827c50651acb482480679546314)) (P 1 1130507 (B (C 0x29699992222225bb535343554c40a867b280b19ca7356a790146853c92bc0531475463a81a0c6187c384b1) (B (C 0x7ccccca844444888b6b21777691037537583216a9b0c0b94583c2a6c4861b239a79460251c06b250b289a) (P 4 0x51002d240d44843512400b (B (C 0x8878688ba9c496baa29675c32373a5468b19025c821a03b6484ba7960215402b19706c110ac9b34) (P 1 1575124 (B (C 0x6cccccc117516460007a9487683b79c821546a84c950b21a7c14097a352093251b2b430ab336251) (C 0x944440444c99999ccc2226355b51b62312a7b5849c05a49c87106b49c236b7a8517cb0386081673a823a007)))))))))))
private def s382 := stateFrom [196,162,97,31] 860
private def t382 := (B (B (B (C 0x355555555720c020a332babcb6371849594a37681c2b106ac29738457c6a024b8368c2b791b048a914) (B (C 0x4c4c444cc87171322929a779b0832ab62a0c46735819610854ac793c803219b572a759b38651b5ca61) (P 1 802827 (B (C 0x14555554622494693a172a208c79b6b7085129ac46a906457c2135240369b8c1ac283b3c578b1a3b) (P 1 1130507 (C 0x944494444895ac88c5c529227770b31a60737840296ac151a658b4029c4a832c5b6027035b1c631cbb19a986)))))) (R 0)) (B (P 1 598020 (B (C 0x662222222699933814c5a3aa444058b1630c7b3bc826459a10012976a84bc2934ac1578a49b8035710c575ba891) (P 3 0x920022a0350a10d4 (B (C 0xa5aaaaa777777696000bbb6bb5533481c2c2305a47bc1694780961b35ca760b892c1b5319824136902835625) (P 1 598064 (B (C 0x8cccc8b0a000bb8a3a244444789b6576743c92085b1a9b5184603acc0b32a16574795a213921860a21738) (B (C 0x3311311424444bbb97555666882301ccb601c42378a5029a8415c3734b2589a7c68749ba5ba780769a56b) (C 0x4000000b888888444666a5aacaaac55371bb876432cb19501350467a2bc08463ac592a519c872b23167997659c24)))))))) (R 1)))
private def s383 := stateFrom [97,31] 839
private def t383 := (P 3 6053032822011400222 (P 12 0x1a0000640001880006100016000054000148000510001600105400414401052004 (B (R 0) (B (P 12 0x51002d4200744824cc08022a0008a4002288008a10022600089400224800891002 (B (P 3 0x14400050800140800 (C 0xcccccc30a8aaa075779000116125b598cb46a17398504b3170a2568ca701956235a061792b8741b432c68342493)) (P 10 0x4500051200144400560000540001480005100014200050200150011 (C 0x551555553070003666667333c14239c54a70b862b610958a4c75063c72a488b21479a36a94bc18ac79b8c0392b)))) (R 1)))))
private def s384 := stateFrom [97,31] 838
private def t384 := (B (B (R 0) (P 2 1718033457159 (B (R 1) (P 2 2542667374599 (B (B (P 9 0x14400b50801d220d449002d220074480589800225000892002 (B (C 0x922222219b9355304311c430c598677c6521b048398a24c01635b295013746a48530b1c7baa8bb966a7) (P 1 1318934 (C 0x44444444495796878266003cabc5a304b96c723a508c38106b5792498602731aa5816b027c521b93219a78b)))) (B (P 8 0x248354940d549002d180164480589800225000892002 (C 0xccccc8ccc7555a1aa2221863a116634284a309b154c7684529307b816c5a2618b0916b3a4972706b5807970b9a)) (R 2))) (R 3)))))) (R 4))
private def s385 := stateFrom [31] 780
private def t385 := (P 12 0xe8000f60000d4000348000d1000342000d0400340800780009d0002720009c4002 (B (R 0) (P 2 841830565897 (P 12 0x18800c6100314401052004142010320030c400c380030d000c308030d002c32007 (B (R 1) (P 8 0x18800061000182000580001500005200014400050800 (P 12 0x24400890802340010b000328800ca10032a000ca400328200c700001a000064000 (R 2))))))))
private def s386 := stateFrom [31] 702
private def t386 := (P 12 0x584009608025600095400254800951002542009380024d0009320024c400930802 (P 12 0x988002610009820025800095000252000944002508005c00096800259000962002 (P 12 0x64400990802780005d0001720005c4001708005c1001702006700009a000264000 (P 12 0x708009c1002702009b00026a0009a4002688009a10026820099800265000992002 (R 0)))))
private def s387 := stateFrom [480,31] 766
private def t387 := (P 8 0xc4401312004c4201312003c4400f11008c42350e0815 (P 12 0xd2000344000d0800341000d0200322003c8400f28003c9000f20803c6001314004 (B (B (C 0x9a9a092222bb0bc87338701937616445c94b0216c583764c3527810aa2b318705c86237165ab51978a9b03ca9) (P 4 0x49000d2400b48801d210a0 (C 0x666666658aaacccc498199371b5b9472700ca2079c815b3601c356498276ac97381b4b7a823453912a158bb42732a45))) (P 3 0x111003444021108d4 (P 12 0x5020012200348400d2800349000d20803460011140044440111200444201112003 (C 0xaaaaaaaaa999c96bbcb1511230433528277a70314b86295876239b4c01a9b13604c229b15364c418b008354c50682c586))))))
private def s388 := stateFrom [31] 565
private def t388 := (P 12 0x38800ce1003344010d2004342010b20032c400cb80032d000cb08031e000074000 (B (R 0) (P 10 0x360008d4002348008d1002342008b80022d0008b20022c4008b0802 (P 12 0x5820015800055000152000544001508003c0008e8002390008e2002384008e0802 (P 12 0x740011b000368800da10036a000da400368200d700005a00016400058800161000 (R 1))))))
private def s389 := stateFrom [290,225,31] 889
private def t389 := (P 2 4741691154439 (B (P 2 5531948040395 (C 0x4b44444aaaaaabcbb16033076177629c3075932acb8462a845b971634ab6319058782609c2b51300c5178c856)) (B (C 0x8999999488488747706c0332a7a522b15485b0c9731a64a1637bc0245987b3061c2a265c03b3179c6a0825a48c) (P 6 0x51002d42007488321210c849002d22007 (B (C 0x9499449b6bb7133366661872a489a05423718cbc205b647a139b3621870567ca51b213a98c07c95850b) (B (C 0x55575650b494090c7bbb883a67cb1a62305c847a253c917408540b87936214b93808a321b47c2019c12) (P 2 6665836961799 (C 0x81511111165666600c075c579b783acb3205148c7a9a01346c79851605b79c42876394abc932a4b4b82b209582))))))))
private def s390 := stateFrom [290,225,31] 865
private def t390 := (B (B (C 0x775757777cac4952602066aaa514b99385b03b2460175c898c9b7a1620573460c219a6a39b1840822519ac4c6) (P 1 802827 (B (C 0xbbbbbbb52229555a68a60446387c1c04392245ac0b137987981356ab4cb2580a6c1347c31a607c198a657289) (B (C 0x799999945774443aa3c2162bba6415803410a8c932576b5927186ac0974a6c0238cb468a215b37c6028b07) (P 2 4707302064139 (C 0x1111111113bbb97335705725aaa9555c3648916802ab34c75a4cb63807921b30c57248a5c673b2064279c0a28b09a)))))) (P 5 0xc400b30801ca20c829002ca2007 (B (P 6 0x51002ca80842882112400b320210c2084 (B (C 0xc1141c3336b4cc88889956b0ab57210a46398081357a294c13c89b4a27926b384706072acab72c) (B (C 0xc400024262c79c444458ab7211b604ca79835ab30598c72402c4857613389578abc91596621936) (P 1 1589259 (C 0x3722222386333bbbb888801c4769ab512478a06c99871024653c23b8061c4a47b5960c51a0b95203c9ac4))))) (R 0))))
private def s391 := stateFrom [225,31] 790
private def t391 := (P 2 15942934921220 (B (R 0) (P 11 0xa200328400ca800329000c98004250010910042480109200324400c91008 (P 12 0x320008c4002308008c10022a0008a4002288008a10022600089400224800891002 (B (C 0x13111a1908000059963b3658882ac42ba897635c0c830127a659109385b76425096a7726451bbc4387c4c4b9) (B (C 0x77777179aaaaaa389955556616203b285693140ac4a6512c03897a9563c10bc25b9462bc017848b1836c9b84) (P 3 0x18200360400d81004 (B (C 0xaaaa95a0ccc6cc7090484472221b351c42309ba78b4961a23780ac0427895317860b282b76a554c309566589) (P 4 0x4480091100268000d90004 (C 0xaaaaaaaaa1131111150557797802ca2059b1463c7c1678204b93a157b809647265c38b94239c08bb86335406974))))))))))
private def s392 := stateFrom [225,31] 739
private def t392 := (P 12 0x720005c4001708005c10016a0005a4001688005a10016600059400164800591001 (P 12 0x720009c4002708009c10026a0009a4002688009a10026600099400264800991002 (B (B (C 0x7c7715361a3311100c056534a9498b2c54b1872c96a30876a9b324c98a1c3b105a7490964b32a525c6460) (P 6 0x250010910042480109200324400c91008 (C 0x32921ba13c6c66160309a7b9c09ac54860cb7584923a5478219acb021c34676052319562c134b09a7ba8a7b0))) (B (C 0x444b27c58502b0761677186c0b3a998634ba21c9501ca65429b0742ac503a4650287c38b52381cb6710187) (P 3 0x382003e0400f81004 (B (C 0x388acc9c0b0a74414967babb252405c2698173b168c2ba75908c56947049bc187b4a651391a703813a0) (R 0)))))))
private def s393 := stateFrom [31] 527
private def t393 := (B (B (B (C 0xca5ba18377cc724b8c9510140796b2a3c86480a2537bc513a72bc982633c624b26183604) (P 11 0x34400bd0801ea2022c9002f22007b0808ac400bb0801ea20c8a9002ea2007 (B (C 0xcbbbbb54324ccc40093116388195a76974b0c86a213850b2ca7436bac09431623802a95c981682319240) (P 2 2817545347079 (C 0x148111b49666bbbb473487333769228c50a9a5361b728c42c15b6a043816b458730c36097bc5980724a9ca281c9))))) (P 11 0x1a200368400da800369000d98004650011910046480119200364400d91008 (R 0))) (P 7 0x720001c4000708001c800c710031c401070809 (R 1)))
private def s394 := stateFrom [31] 354
private def t394 := (P 12 0x790005e2001784005e0801760005d4001748005d1001742006780009d000272000 (P 12 0x760009d4002748009d1002742009b80026d0009b20026c4009b08027c0005e8001 (P 12 0xd8200358000d5000352000d44003508007c0009e8002790009e2002784009e0802 (P 12 0xf40013b0003e8800fa1003ea000fa4003e8200f70000da000364000d8800361000 (R 0)))))
private def s395 := stateFrom [481,31] 767
private def t395 := (B (C 0x84ca6714c555b17b0032930a6458c21b952b9a0476c186124cb5c0b1480a91a87069877cb) (P 3 0x312003c4400f11008 (P 12 0xd2000344000d0800341000c8800f21003ca000f24003c6001314004c4401312004 (B (B (C 0x91c11c994c654c73c7a7a338b5450832a96b17cb610834c29a1983ac7542a37202506967a501046) (C 0xbb1bbbb9c695c885a6a50045433a08126a3789416250c4c013b27958b98a05c6274310829a53776a4c97b84c)) (P 11 0x12200348400d2800349000d18004450011110044480111200344400d11008 (C 0x1111111a100003699262b38c8bc564ab72480695ac3489052a761c1092836cb56490bc3a782535b72c38779b5))))))
private def s396 := stateFrom [31] 121
private def t396 := (B (R 0) (P 12 0x5c8001710005c2000f80023d0008f20023c4008f08023c800cf10033c4010f0809 (P 12 0x78800de1003744011d2004742011b20036c400db80036d000db08035e000174000 (B (C 0x888840b5cc66594ab5aa073342232a18c5b074619608a74c5b8c6a30b5941c60543a79cab1331967971b8) (P 7 0x2710009c2001780025d0009720025c400970802 (R 1))))))
private def s397 : State := ⟨[],initialOptions,initialPairs⟩
private def t397 := (B (R 0) (P 5 0x1e80606e00c1780305e02c0f806 (P 12 0xea0183980403e0142e8060d6010338070ae0181f0040760101e80406e01017804 (P 12 0xf400c398030d600c3c8030bc00c2b80309e00c2e8030b600c3d0040ec01c3a807 (R 1)))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 40000000 in
private theorem v397 : Valid 11 s397 := by
  have h0 := check0 t0 s0 (by decide +kernel)
  have h1 := check1 t1 s1 h0 (by decide +kernel)
  clear h0
  have h2 := check1 t2 s2 h1 (by decide +kernel)
  clear h1
  have h3 := check0 t3 s3 (by decide +kernel)
  have h4 := check1 t4 s4 h3 (by decide +kernel)
  clear h3
  have h5 := check0 t5 s5 (by decide +kernel)
  have h6 := check0 t6 s6 (by decide +kernel)
  have h7 := check2 t7 s7 h6 h5 (by decide +kernel)
  clear h6 h5
  have h8 := check0 t8 s8 (by decide +kernel)
  have h9 := check0 t9 s9 (by decide +kernel)
  have h10 := check1 t10 s10 h9 (by decide +kernel)
  clear h9
  have h11 := check0 t11 s11 (by decide +kernel)
  have h12 := check0 t12 s12 (by decide +kernel)
  have h13 := check2 t13 s13 h12 h11 (by decide +kernel)
  clear h12 h11
  have h14 := check1 t14 s14 h13 (by decide +kernel)
  clear h13
  have h15 := check0 t15 s15 (by decide +kernel)
  have h16 := check0 t16 s16 (by decide +kernel)
  have h17 := check2 t17 s17 h16 h15 (by decide +kernel)
  clear h16 h15
  have h18 := check2 t18 s18 h10 h8 (by decide +kernel)
  clear h10 h8
  have h19 := check0 t19 s19 (by decide +kernel)
  have h20 := check0 t20 s20 (by decide +kernel)
  have h21 := check2 t21 s21 h20 h19 (by decide +kernel)
  clear h20 h19
  have h22 := check1 t22 s22 h21 (by decide +kernel)
  clear h21
  have h23 := check3 t23 s23 h17 h14 h18 (by decide +kernel)
  clear h17 h14 h18
  have h24 := check0 t24 s24 (by decide +kernel)
  have h25 := check1 t25 s25 h24 (by decide +kernel)
  clear h24
  have h26 := check0 t26 s26 (by decide +kernel)
  have h27 := check0 t27 s27 (by decide +kernel)
  have h28 := check1 t28 s28 h27 (by decide +kernel)
  clear h27
  have h29 := check2 t29 s29 h28 h26 (by decide +kernel)
  clear h28 h26
  have h30 := check0 t30 s30 (by decide +kernel)
  have h31 := check1 t31 s31 h30 (by decide +kernel)
  clear h30
  have h32 := check0 t32 s32 (by decide +kernel)
  have h33 := check1 t33 s33 h32 (by decide +kernel)
  clear h32
  have h34 := check0 t34 s34 (by decide +kernel)
  have h35 := check1 t35 s35 h34 (by decide +kernel)
  clear h34
  have h36 := check0 t36 s36 (by decide +kernel)
  have h37 := check1 t37 s37 h36 (by decide +kernel)
  clear h36
  have h38 := check4 t38 s38 h37 h35 h33 h31 (by decide +kernel)
  clear h37 h35 h33 h31
  have h39 := check0 t39 s39 (by decide +kernel)
  have h40 := check0 t40 s40 (by decide +kernel)
  have h41 := check0 t41 s41 (by decide +kernel)
  have h42 := check1 t42 s42 h41 (by decide +kernel)
  clear h41
  have h43 := check0 t43 s43 (by decide +kernel)
  have h44 := check0 t44 s44 (by decide +kernel)
  have h45 := check0 t45 s45 (by decide +kernel)
  have h46 := check0 t46 s46 (by decide +kernel)
  have h47 := check4 t47 s47 h43 h42 h40 h39 (by decide +kernel)
  clear h43 h42 h40 h39
  have h48 := check0 t48 s48 (by decide +kernel)
  have h49 := check0 t49 s49 (by decide +kernel)
  have h50 := check0 t50 s50 (by decide +kernel)
  have h51 := check2 t51 s51 h49 h48 (by decide +kernel)
  clear h49 h48
  have h52 := check0 t52 s52 (by decide +kernel)
  have h53 := check0 t53 s53 (by decide +kernel)
  have h54 := check1 t54 s54 h53 (by decide +kernel)
  clear h53
  have h55 := check3 t55 s55 h52 h50 h51 (by decide +kernel)
  clear h52 h50 h51
  have h56 := check0 t56 s56 (by decide +kernel)
  have h57 := check0 t57 s57 (by decide +kernel)
  have h58 := check1 t58 s58 h57 (by decide +kernel)
  clear h57
  have h59 := check4 t59 s59 h58 h56 h54 h55 (by decide +kernel)
  clear h58 h56 h54 h55
  have h60 := check5 t60 s60 h59 h46 h45 h44 h47 (by decide +kernel)
  clear h59 h46 h45 h44 h47
  have h61 := check0 t61 s61 (by decide +kernel)
  have h62 := check0 t62 s62 (by decide +kernel)
  have h63 := check0 t63 s63 (by decide +kernel)
  have h64 := check0 t64 s64 (by decide +kernel)
  have h65 := check1 t65 s65 h64 (by decide +kernel)
  clear h64
  have h66 := check1 t66 s66 h65 (by decide +kernel)
  clear h65
  have h67 := check0 t67 s67 (by decide +kernel)
  have h68 := check0 t68 s68 (by decide +kernel)
  have h69 := check0 t69 s69 (by decide +kernel)
  have h70 := check0 t70 s70 (by decide +kernel)
  have h71 := check3 t71 s71 h69 h68 h67 (by decide +kernel)
  clear h69 h68 h67
  have h72 := check0 t72 s72 (by decide +kernel)
  have h73 := check1 t73 s73 h72 (by decide +kernel)
  clear h72
  have h74 := check0 t74 s74 (by decide +kernel)
  have h75 := check0 t75 s75 (by decide +kernel)
  have h76 := check2 t76 s76 h75 h74 (by decide +kernel)
  clear h75 h74
  have h77 := check3 t77 s77 h73 h70 h71 (by decide +kernel)
  clear h73 h70 h71
  have h78 := check4 t78 s78 h66 h63 h62 h61 (by decide +kernel)
  clear h66 h63 h62 h61
  have h79 := check0 t79 s79 (by decide +kernel)
  have h80 := check0 t80 s80 (by decide +kernel)
  have h81 := check0 t81 s81 (by decide +kernel)
  have h82 := check1 t82 s82 h81 (by decide +kernel)
  clear h81
  have h83 := check0 t83 s83 (by decide +kernel)
  have h84 := check1 t84 s84 h83 (by decide +kernel)
  clear h83
  have h85 := check0 t85 s85 (by decide +kernel)
  have h86 := check0 t86 s86 (by decide +kernel)
  have h87 := check3 t87 s87 h82 h80 h79 (by decide +kernel)
  clear h82 h80 h79
  have h88 := check0 t88 s88 (by decide +kernel)
  have h89 := check1 t89 s89 h88 (by decide +kernel)
  clear h88
  have h90 := check0 t90 s90 (by decide +kernel)
  have h91 := check4 t91 s91 h86 h85 h84 h87 (by decide +kernel)
  clear h86 h85 h84 h87
  have h92 := check0 t92 s92 (by decide +kernel)
  have h93 := check1 t93 s93 h92 (by decide +kernel)
  clear h92
  have h94 := check1 t94 s94 h93 (by decide +kernel)
  clear h93
  have h95 := check1 t95 s95 h94 (by decide +kernel)
  clear h94
  have h96 := check1 t96 s96 h95 (by decide +kernel)
  clear h95
  have h97 := check0 t97 s97 (by decide +kernel)
  have h98 := check1 t98 s98 h97 (by decide +kernel)
  clear h97
  have h99 := check4 t99 s99 h96 h90 h89 h91 (by decide +kernel)
  clear h96 h90 h89 h91
  have h100 := check0 t100 s100 (by decide +kernel)
  have h101 := check1 t101 s101 h100 (by decide +kernel)
  clear h100
  have h102 := check2 t102 s102 h98 h99 (by decide +kernel)
  clear h98 h99
  have h103 := check0 t103 s103 (by decide +kernel)
  have h104 := check0 t104 s104 (by decide +kernel)
  have h105 := check1 t105 s105 h103 (by decide +kernel)
  clear h103
  have h106 := check0 t106 s106 (by decide +kernel)
  have h107 := check1 t107 s107 h106 (by decide +kernel)
  clear h106
  have h108 := check0 t108 s108 (by decide +kernel)
  have h109 := check0 t109 s109 (by decide +kernel)
  have h110 := check3 t110 s110 h107 h104 h105 (by decide +kernel)
  clear h107 h104 h105
  have h111 := check0 t111 s111 (by decide +kernel)
  have h112 := check1 t112 s112 h111 (by decide +kernel)
  clear h111
  have h113 := check0 t113 s113 (by decide +kernel)
  have h114 := check1 t114 s114 h113 (by decide +kernel)
  clear h113
  have h115 := check5 t115 s115 h114 h112 h109 h108 h110 (by decide +kernel)
  clear h114 h112 h109 h108 h110
  have h116 := check3 t116 s116 h76 h77 h78 (by decide +kernel)
  clear h76 h77 h78
  have h117 := check0 t117 s117 (by decide +kernel)
  have h118 := check0 t118 s118 (by decide +kernel)
  have h119 := check2 t119 s119 h118 h117 (by decide +kernel)
  clear h118 h117
  have h120 := check0 t120 s120 (by decide +kernel)
  have h121 := check0 t121 s121 (by decide +kernel)
  have h122 := check0 t122 s122 (by decide +kernel)
  have h123 := check0 t123 s123 (by decide +kernel)
  have h124 := check1 t124 s124 h123 (by decide +kernel)
  clear h123
  have h125 := check0 t125 s125 (by decide +kernel)
  have h126 := check4 t126 s126 h124 h122 h121 h120 (by decide +kernel)
  clear h124 h122 h121 h120
  have h127 := check0 t127 s127 (by decide +kernel)
  have h128 := check1 t128 s128 h127 (by decide +kernel)
  clear h127
  have h129 := check1 t129 s129 h128 (by decide +kernel)
  clear h128
  have h130 := check1 t130 s130 h129 (by decide +kernel)
  clear h129
  have h131 := check0 t131 s131 (by decide +kernel)
  have h132 := check0 t132 s132 (by decide +kernel)
  have h133 := check2 t133 s133 h132 h131 (by decide +kernel)
  clear h132 h131
  have h134 := check5 t134 s134 h133 h130 h125 h126 h119 (by decide +kernel)
  clear h133 h130 h125 h126 h119
  have h135 := check4 t135 s135 h60 h38 h29 h25 (by decide +kernel)
  clear h60 h38 h29 h25
  have h136 := check0 t136 s136 (by decide +kernel)
  have h137 := check0 t137 s137 (by decide +kernel)
  have h138 := check0 t138 s138 (by decide +kernel)
  have h139 := check0 t139 s139 (by decide +kernel)
  have h140 := check1 t140 s140 h139 (by decide +kernel)
  clear h139
  have h141 := check0 t141 s141 (by decide +kernel)
  have h142 := check0 t142 s142 (by decide +kernel)
  have h143 := check3 t143 s143 h142 h141 h140 (by decide +kernel)
  clear h142 h141 h140
  have h144 := check1 t144 s144 h136 (by decide +kernel)
  clear h136
  have h145 := check0 t145 s145 (by decide +kernel)
  have h146 := check0 t146 s146 (by decide +kernel)
  have h147 := check0 t147 s147 (by decide +kernel)
  have h148 := check1 t148 s148 h147 (by decide +kernel)
  clear h147
  have h149 := check0 t149 s149 (by decide +kernel)
  have h150 := check0 t150 s150 (by decide +kernel)
  have h151 := check0 t151 s151 (by decide +kernel)
  have h152 := check0 t152 s152 (by decide +kernel)
  have h153 := check3 t153 s153 h151 h150 h149 (by decide +kernel)
  clear h151 h150 h149
  have h154 := check0 t154 s154 (by decide +kernel)
  have h155 := check1 t155 s155 h154 (by decide +kernel)
  clear h154
  have h156 := check3 t156 s156 h155 h152 h153 (by decide +kernel)
  clear h155 h152 h153
  have h157 := check0 t157 s157 (by decide +kernel)
  have h158 := check0 t158 s158 (by decide +kernel)
  have h159 := check1 t159 s159 h158 (by decide +kernel)
  clear h158
  have h160 := check0 t160 s160 (by decide +kernel)
  have h161 := check0 t161 s161 (by decide +kernel)
  have h162 := check2 t162 s162 h159 h157 (by decide +kernel)
  clear h159 h157
  have h163 := check0 t163 s163 (by decide +kernel)
  have h164 := check0 t164 s164 (by decide +kernel)
  have h165 := check1 t165 s165 h164 (by decide +kernel)
  clear h164
  have h166 := check1 t166 s166 h165 (by decide +kernel)
  clear h165
  have h167 := check4 t167 s167 h156 h148 h146 h145 (by decide +kernel)
  clear h156 h148 h146 h145
  have h168 := check0 t168 s168 (by decide +kernel)
  have h169 := check0 t169 s169 (by decide +kernel)
  have h170 := check0 t170 s170 (by decide +kernel)
  have h171 := check0 t171 s171 (by decide +kernel)
  have h172 := check2 t172 s172 h169 h168 (by decide +kernel)
  clear h169 h168
  have h173 := check0 t173 s173 (by decide +kernel)
  have h174 := check6 t174 s174 h166 h163 h161 h160 h162 h167 (by decide +kernel)
  clear h166 h163 h161 h160 h162 h167
  have h175 := check4 t175 s175 h143 h138 h137 h144 (by decide +kernel)
  clear h143 h138 h137 h144
  have h176 := check6 t176 s176 h134 h115 h101 h102 h116 h135 (by decide +kernel)
  clear h134 h115 h101 h102 h116 h135
  have h177 := check7 t177 s177 h173 h171 h170 h172 h174 h175 h176 (by decide +kernel)
  clear h173 h171 h170 h172 h174 h175 h176
  have h178 := check2 t178 s178 h7 h4 (by decide +kernel)
  clear h7 h4
  have h179 := check4 t179 s179 h177 h22 h23 h178 (by decide +kernel)
  clear h177 h22 h23 h178
  have h180 := check2 t180 s180 h179 h2 (by decide +kernel)
  clear h179 h2
  have h181 := check1 t181 s181 h180 (by decide +kernel)
  clear h180
  have h182 := check1 t182 s182 h181 (by decide +kernel)
  clear h181
  have h183 := check1 t183 s183 h182 (by decide +kernel)
  clear h182
  have h184 := check1 t184 s184 h183 (by decide +kernel)
  clear h183
  have h185 := check1 t185 s185 h184 (by decide +kernel)
  clear h184
  have h186 := check1 t186 s186 h185 (by decide +kernel)
  clear h185
  have h187 := check0 t187 s187 (by decide +kernel)
  have h188 := check0 t188 s188 (by decide +kernel)
  have h189 := check0 t189 s189 (by decide +kernel)
  have h190 := check2 t190 s190 h189 h188 (by decide +kernel)
  clear h189 h188
  have h191 := check1 t191 s191 h187 (by decide +kernel)
  clear h187
  have h192 := check0 t192 s192 (by decide +kernel)
  have h193 := check1 t193 s193 h192 (by decide +kernel)
  clear h192
  have h194 := check0 t194 s194 (by decide +kernel)
  have h195 := check0 t195 s195 (by decide +kernel)
  have h196 := check2 t196 s196 h195 h194 (by decide +kernel)
  clear h195 h194
  have h197 := check0 t197 s197 (by decide +kernel)
  have h198 := check0 t198 s198 (by decide +kernel)
  have h199 := check0 t199 s199 (by decide +kernel)
  have h200 := check2 t200 s200 h199 h198 (by decide +kernel)
  clear h199 h198
  have h201 := check2 t201 s201 h200 h197 (by decide +kernel)
  clear h200 h197
  have h202 := check0 t202 s202 (by decide +kernel)
  have h203 := check0 t203 s203 (by decide +kernel)
  have h204 := check1 t204 s204 h203 (by decide +kernel)
  clear h203
  have h205 := check0 t205 s205 (by decide +kernel)
  have h206 := check3 t206 s206 h205 h204 h202 (by decide +kernel)
  clear h205 h204 h202
  have h207 := check0 t207 s207 (by decide +kernel)
  have h208 := check1 t208 s208 h207 (by decide +kernel)
  clear h207
  have h209 := check0 t209 s209 (by decide +kernel)
  have h210 := check1 t210 s210 h208 (by decide +kernel)
  clear h208
  have h211 := check0 t211 s211 (by decide +kernel)
  have h212 := check1 t212 s212 h211 (by decide +kernel)
  clear h211
  have h213 := check2 t213 s213 h209 h210 (by decide +kernel)
  clear h209 h210
  have h214 := check0 t214 s214 (by decide +kernel)
  have h215 := check0 t215 s215 (by decide +kernel)
  have h216 := check0 t216 s216 (by decide +kernel)
  have h217 := check2 t217 s217 h215 h214 (by decide +kernel)
  clear h215 h214
  have h218 := check4 t218 s218 h216 h217 h212 h213 (by decide +kernel)
  clear h216 h217 h212 h213
  have h219 := check0 t219 s219 (by decide +kernel)
  have h220 := check1 t220 s220 h219 (by decide +kernel)
  clear h219
  have h221 := check0 t221 s221 (by decide +kernel)
  have h222 := check0 t222 s222 (by decide +kernel)
  have h223 := check2 t223 s223 h221 h220 (by decide +kernel)
  clear h221 h220
  have h224 := check0 t224 s224 (by decide +kernel)
  have h225 := check1 t225 s225 h224 (by decide +kernel)
  clear h224
  have h226 := check1 t226 s226 h225 (by decide +kernel)
  clear h225
  have h227 := check0 t227 s227 (by decide +kernel)
  have h228 := check1 t228 s228 h227 (by decide +kernel)
  clear h227
  have h229 := check0 t229 s229 (by decide +kernel)
  have h230 := check0 t230 s230 (by decide +kernel)
  have h231 := check0 t231 s231 (by decide +kernel)
  have h232 := check1 t232 s232 h231 (by decide +kernel)
  clear h231
  have h233 := check0 t233 s233 (by decide +kernel)
  have h234 := check0 t234 s234 (by decide +kernel)
  have h235 := check2 t235 s235 h234 h233 (by decide +kernel)
  clear h234 h233
  have h236 := check1 t236 s236 h235 (by decide +kernel)
  clear h235
  have h237 := check3 t237 s237 h232 h230 h229 (by decide +kernel)
  clear h232 h230 h229
  have h238 := check0 t238 s238 (by decide +kernel)
  have h239 := check1 t239 s239 h238 (by decide +kernel)
  clear h238
  have h240 := check0 t240 s240 (by decide +kernel)
  have h241 := check2 t241 s241 h240 h239 (by decide +kernel)
  clear h240 h239
  have h242 := check1 t242 s242 h241 (by decide +kernel)
  clear h241
  have h243 := check0 t243 s243 (by decide +kernel)
  have h244 := check1 t244 s244 h243 (by decide +kernel)
  clear h243
  have h245 := check0 t245 s245 (by decide +kernel)
  have h246 := check1 t246 s246 h245 (by decide +kernel)
  clear h245
  have h247 := check5 t247 s247 h246 h244 h242 h236 h237 (by decide +kernel)
  clear h246 h244 h242 h236 h237
  have h248 := check0 t248 s248 (by decide +kernel)
  have h249 := check0 t249 s249 (by decide +kernel)
  have h250 := check0 t250 s250 (by decide +kernel)
  have h251 := check1 t251 s251 h250 (by decide +kernel)
  clear h250
  have h252 := check0 t252 s252 (by decide +kernel)
  have h253 := check1 t253 s253 h252 (by decide +kernel)
  clear h252
  have h254 := check1 t254 s254 h253 (by decide +kernel)
  clear h253
  have h255 := check1 t255 s255 h254 (by decide +kernel)
  clear h254
  have h256 := check0 t256 s256 (by decide +kernel)
  have h257 := check1 t257 s257 h255 (by decide +kernel)
  clear h255
  have h258 := check0 t258 s258 (by decide +kernel)
  have h259 := check0 t259 s259 (by decide +kernel)
  have h260 := check0 t260 s260 (by decide +kernel)
  have h261 := check1 t261 s261 h260 (by decide +kernel)
  clear h260
  have h262 := check4 t262 s262 h259 h258 h256 h257 (by decide +kernel)
  clear h259 h258 h256 h257
  have h263 := check0 t263 s263 (by decide +kernel)
  have h264 := check2 t264 s264 h261 h262 (by decide +kernel)
  clear h261 h262
  have h265 := check3 t265 s265 h251 h249 h248 (by decide +kernel)
  clear h251 h249 h248
  have h266 := check0 t266 s266 (by decide +kernel)
  have h267 := check1 t267 s267 h266 (by decide +kernel)
  clear h266
  have h268 := check0 t268 s268 (by decide +kernel)
  have h269 := check0 t269 s269 (by decide +kernel)
  have h270 := check1 t270 s270 h269 (by decide +kernel)
  clear h269
  have h271 := check1 t271 s271 h270 (by decide +kernel)
  clear h270
  have h272 := check1 t272 s272 h268 (by decide +kernel)
  clear h268
  have h273 := check0 t273 s273 (by decide +kernel)
  have h274 := check4 t274 s274 h267 h263 h264 h265 (by decide +kernel)
  clear h267 h263 h264 h265
  have h275 := check6 t275 s275 h247 h228 h226 h222 h223 h218 (by decide +kernel)
  clear h247 h228 h226 h222 h223 h218
  have h276 := check0 t276 s276 (by decide +kernel)
  have h277 := check1 t277 s277 h276 (by decide +kernel)
  clear h276
  have h278 := check0 t278 s278 (by decide +kernel)
  have h279 := check1 t279 s279 h277 (by decide +kernel)
  clear h277
  have h280 := check0 t280 s280 (by decide +kernel)
  have h281 := check0 t281 s281 (by decide +kernel)
  have h282 := check1 t282 s282 h280 (by decide +kernel)
  clear h280
  have h283 := check0 t283 s283 (by decide +kernel)
  have h284 := check3 t284 s284 h283 h281 h282 (by decide +kernel)
  clear h283 h281 h282
  have h285 := check0 t285 s285 (by decide +kernel)
  have h286 := check1 t286 s286 h285 (by decide +kernel)
  clear h285
  have h287 := check0 t287 s287 (by decide +kernel)
  have h288 := check0 t288 s288 (by decide +kernel)
  have h289 := check2 t289 s289 h287 h286 (by decide +kernel)
  clear h287 h286
  have h290 := check0 t290 s290 (by decide +kernel)
  have h291 := check1 t291 s291 h290 (by decide +kernel)
  clear h290
  have h292 := check0 t292 s292 (by decide +kernel)
  have h293 := check1 t293 s293 h292 (by decide +kernel)
  clear h292
  have h294 := check1 t294 s294 h293 (by decide +kernel)
  clear h293
  have h295 := check3 t295 s295 h291 h288 h289 (by decide +kernel)
  clear h291 h288 h289
  have h296 := check0 t296 s296 (by decide +kernel)
  have h297 := check0 t297 s297 (by decide +kernel)
  have h298 := check1 t298 s298 h296 (by decide +kernel)
  clear h296
  have h299 := check2 t299 s299 h294 h295 (by decide +kernel)
  clear h294 h295
  have h300 := check0 t300 s300 (by decide +kernel)
  have h301 := check1 t301 s301 h300 (by decide +kernel)
  clear h300
  have h302 := check1 t302 s302 h301 (by decide +kernel)
  clear h301
  have h303 := check1 t303 s303 h302 (by decide +kernel)
  clear h302
  have h304 := check3 t304 s304 h284 h278 h279 (by decide +kernel)
  clear h284 h278 h279
  have h305 := check5 t305 s305 h273 h271 h272 h274 h275 (by decide +kernel)
  clear h273 h271 h272 h274 h275
  have h306 := check4 t306 s306 h206 h201 h196 h193 (by decide +kernel)
  clear h206 h201 h196 h193
  have h307 := check7 t307 s307 h303 h297 h298 h299 h304 h305 h306 (by decide +kernel)
  clear h303 h297 h298 h299 h304 h305 h306
  have h308 := check3 t308 s308 h307 h190 h191 (by decide +kernel)
  clear h307 h190 h191
  have h309 := check1 t309 s309 h308 (by decide +kernel)
  clear h308
  have h310 := check1 t310 s310 h309 (by decide +kernel)
  clear h309
  have h311 := check0 t311 s311 (by decide +kernel)
  have h312 := check0 t312 s312 (by decide +kernel)
  have h313 := check0 t313 s313 (by decide +kernel)
  have h314 := check0 t314 s314 (by decide +kernel)
  have h315 := check1 t315 s315 h312 (by decide +kernel)
  clear h312
  have h316 := check3 t316 s316 h314 h313 h315 (by decide +kernel)
  clear h314 h313 h315
  have h317 := check2 t317 s317 h316 h311 (by decide +kernel)
  clear h316 h311
  have h318 := check1 t318 s318 h310 (by decide +kernel)
  clear h310
  have h319 := check0 t319 s319 (by decide +kernel)
  have h320 := check0 t320 s320 (by decide +kernel)
  have h321 := check0 t321 s321 (by decide +kernel)
  have h322 := check0 t322 s322 (by decide +kernel)
  have h323 := check0 t323 s323 (by decide +kernel)
  have h324 := check0 t324 s324 (by decide +kernel)
  have h325 := check0 t325 s325 (by decide +kernel)
  have h326 := check1 t326 s326 h325 (by decide +kernel)
  clear h325
  have h327 := check1 t327 s327 h326 (by decide +kernel)
  clear h326
  have h328 := check0 t328 s328 (by decide +kernel)
  have h329 := check1 t329 s329 h328 (by decide +kernel)
  clear h328
  have h330 := check0 t330 s330 (by decide +kernel)
  have h331 := check0 t331 s331 (by decide +kernel)
  have h332 := check3 t332 s332 h331 h330 h329 (by decide +kernel)
  clear h331 h330 h329
  have h333 := check1 t333 s333 h332 (by decide +kernel)
  clear h332
  have h334 := check0 t334 s334 (by decide +kernel)
  have h335 := check1 t335 s335 h334 (by decide +kernel)
  clear h334
  have h336 := check0 t336 s336 (by decide +kernel)
  have h337 := check1 t337 s337 h336 (by decide +kernel)
  clear h336
  have h338 := check0 t338 s338 (by decide +kernel)
  have h339 := check1 t339 s339 h338 (by decide +kernel)
  clear h338
  have h340 := check1 t340 s340 h339 (by decide +kernel)
  clear h339
  have h341 := check0 t341 s341 (by decide +kernel)
  have h342 := check2 t342 s342 h337 h335 (by decide +kernel)
  clear h337 h335
  have h343 := check0 t343 s343 (by decide +kernel)
  have h344 := check3 t344 s344 h341 h340 h342 (by decide +kernel)
  clear h341 h340 h342
  have h345 := check2 t345 s345 h343 h344 (by decide +kernel)
  clear h343 h344
  have h346 := check3 t346 s346 h321 h320 h319 (by decide +kernel)
  clear h321 h320 h319
  have h347 := check7 t347 s347 h345 h333 h327 h324 h323 h322 h346 (by decide +kernel)
  clear h345 h333 h327 h324 h323 h322 h346
  have h348 := check1 t348 s348 h347 (by decide +kernel)
  clear h347
  have h349 := check0 t349 s349 (by decide +kernel)
  have h350 := check0 t350 s350 (by decide +kernel)
  have h351 := check1 t351 s351 h350 (by decide +kernel)
  clear h350
  have h352 := check3 t352 s352 h351 h349 h348 (by decide +kernel)
  clear h351 h349 h348
  have h353 := check0 t353 s353 (by decide +kernel)
  have h354 := check0 t354 s354 (by decide +kernel)
  have h355 := check1 t355 s355 h354 (by decide +kernel)
  clear h354
  have h356 := check2 t356 s356 h355 h353 (by decide +kernel)
  clear h355 h353
  have h357 := check1 t357 s357 h356 (by decide +kernel)
  clear h356
  have h358 := check2 t358 s358 h317 h318 (by decide +kernel)
  clear h317 h318
  have h359 := check4 t359 s359 h357 h352 h358 h186 (by decide +kernel)
  clear h357 h352 h358 h186
  have h360 := check1 t360 s360 h359 (by decide +kernel)
  clear h359
  have h361 := check1 t361 s361 h360 (by decide +kernel)
  clear h360
  have h362 := check1 t362 s362 h361 (by decide +kernel)
  clear h361
  have h363 := check1 t363 s363 h362 (by decide +kernel)
  clear h362
  have h364 := check1 t364 s364 h363 (by decide +kernel)
  clear h363
  have h365 := check1 t365 s365 h364 (by decide +kernel)
  clear h364
  have h366 := check1 t366 s366 h365 (by decide +kernel)
  clear h365
  have h367 := check1 t367 s367 h366 (by decide +kernel)
  clear h366
  have h368 := check1 t368 s368 h367 (by decide +kernel)
  clear h367
  have h369 := check0 t369 s369 (by decide +kernel)
  have h370 := check0 t370 s370 (by decide +kernel)
  have h371 := check0 t371 s371 (by decide +kernel)
  have h372 := check1 t372 s372 h371 (by decide +kernel)
  clear h371
  have h373 := check0 t373 s373 (by decide +kernel)
  have h374 := check0 t374 s374 (by decide +kernel)
  have h375 := check0 t375 s375 (by decide +kernel)
  have h376 := check0 t376 s376 (by decide +kernel)
  have h377 := check2 t377 s377 h375 h374 (by decide +kernel)
  clear h375 h374
  have h378 := check0 t378 s378 (by decide +kernel)
  have h379 := check1 t379 s379 h378 (by decide +kernel)
  clear h378
  have h380 := check0 t380 s380 (by decide +kernel)
  have h381 := check0 t381 s381 (by decide +kernel)
  have h382 := check2 t382 s382 h381 h380 (by decide +kernel)
  clear h381 h380
  have h383 := check2 t383 s383 h373 h372 (by decide +kernel)
  clear h373 h372
  have h384 := check5 t384 s384 h382 h379 h376 h377 h383 (by decide +kernel)
  clear h382 h379 h376 h377 h383
  have h385 := check3 t385 s385 h384 h370 h369 (by decide +kernel)
  clear h384 h370 h369
  have h386 := check1 t386 s386 h385 (by decide +kernel)
  clear h385
  have h387 := check0 t387 s387 (by decide +kernel)
  have h388 := check2 t388 s388 h387 h386 (by decide +kernel)
  clear h387 h386
  have h389 := check0 t389 s389 (by decide +kernel)
  have h390 := check1 t390 s390 h389 (by decide +kernel)
  clear h389
  have h391 := check1 t391 s391 h390 (by decide +kernel)
  clear h390
  have h392 := check1 t392 s392 h391 (by decide +kernel)
  clear h391
  have h393 := check2 t393 s393 h392 h388 (by decide +kernel)
  clear h392 h388
  have h394 := check1 t394 s394 h393 (by decide +kernel)
  clear h393
  have h395 := check0 t395 s395 (by decide +kernel)
  have h396 := check2 t396 s396 h395 h394 (by decide +kernel)
  clear h395 h394
  have h397 := check2 t397 s397 h396 h368 (by decide +kernel)
  clear h396 h368
  exact h397
end SupportCertificate

open SupportCertificate in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem initialCheck : startOK 11 5 s397 = true := by
  decide +kernel


/-!
Step proof for Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3 (n = 13, |⋃ L₃| = 11, ∃ b, 6 ≤ |b|).
-/

open Finset
open scoped Classical

namespace E19Cert13_H3_w11_b6

def encode13 (A : Finset (Fin 13)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode13 (mask : Nat) : Finset (Fin 13) :=
  univ.filter (fun i => mask.testBit i.val)

def count13 (mask : Nat) : Nat := mask.bitIndices.length

theorem testBit_encode13_nat (A : Finset (Fin 13)) (j : Nat) :
    (encode13 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode13]
  | @insert a A ha ih =>
    rw [show encode13 (insert a A) = 2 ^ a.val ||| encode13 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode13 (A : Finset (Fin 13)) (i : Fin 13) :
    (encode13 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode13_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem encode13_lt_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 11) :
    encode13 A < 2048 := by
  change encode13 A < 2 ^ 11
  induction A using Finset.induction_on with
  | empty => simp [encode13]
  | @insert a A ha ih =>
    rw [show encode13 (insert a A) = 2 ^ a.val ||| encode13 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

theorem decode13_dom {mask : Nat} (hlt : mask < 2048) :
    ∀ x ∈ decode13 mask, x.val < 11 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ x.val)))
  rw [this] at ht; contradiction

theorem decode13_encode13 (A : Finset (Fin 13)) : decode13 (encode13 A) = A := by
  ext i; simp [decode13, testBit_encode13]

theorem encode13_injective : Function.Injective encode13 := by
  intro A B eq; simpa only [decode13_encode13] using congrArg decode13 eq

theorem encode13_decode13 {mask : Nat} (lt : mask < 8192) : encode13 (decode13 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode13_nat]
  by_cases hj : j < 13
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

theorem encode13_inter (A B : Finset (Fin 13)) : encode13 (A ∩ B) = encode13 A &&& encode13 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode13_nat, testBit_encode13_nat, testBit_encode13_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

theorem count13_encode13 (A : Finset (Fin 13)) : count13 (encode13 A) = A.card := by
  have eq : (encode13 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode13_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count13, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode13_eq_zero (A : Finset (Fin 13)) : encode13 A = 0 ↔ A = ∅ := by
  have zero : encode13 (∅ : Finset (Fin 13)) = 0 := rfl
  rw [← zero, encode13_injective.eq_iff]

theorem inter13_nonzero_iff (A B : Finset (Fin 13)) :
    (encode13 A &&& encode13 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode13_inter, ne_eq, encode13_eq_zero, nonempty_iff_ne_empty]

theorem encode13_pair (i j : Fin 13) (hne : i ≠ j) : encode13 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode13, fold_insert, hne]

theorem pair13_mask_iff (A : Finset (Fin 13)) :
    A.card = 2 ↔ ∃ i j : Fin 13, i < j ∧ encode13 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode13_pair i j hn⟩
    · exact ⟨j, i, hi, (encode13_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode13_injective (e.trans (encode13_pair i j lo.ne).symm)
    rw [eq, card_pair lo.ne]

def clearBit (x : Nat) : Nat := x &&& (x - 1)

theorem count13_clear (x : Nat) : count13 (clearBit x) = count13 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count13, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count13, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count13, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count13, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

theorem count13_zero_iff (x : Nat) : count13 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count13]

theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count13 x ≤ 1 := by
  rw [beq_iff_eq, ← count13_zero_iff, count13_clear]; omega

def eligible13 (F : Finset (Finset (Fin 13))) (A : Finset (Fin 13)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def stateOf13 (blocks : List Nat) : Finset (Finset (Fin 13)) :=
  blocks.toFinset.image decode13

def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (b &&& u) == 0)

def allPairs13 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,4097,6,10,18,34,66,130,258,514,1026,2050,4098,12,20,36,68,132,260,516,1028,2052,4100,24,40,72,136,264,520,1032,2056,4104,48,80,144,272,528,1040,2064,4112,96,160,288,544,1056,2080,4128,192,320,576,1088,2112,4160,384,640,1152,2176,4224,768,1280,2304,4352,1536,2560,4608,3072,5120,6144]

theorem mem_allPairs13 (i j : Fin 13) (hij : i < j) :
    (2 ^ i.val ||| 2 ^ j.val) ∈ allPairs13 := by
  revert i j hij; decide

def popM (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1) + ((x >>> 8) &&& 1) + ((x >>> 9) &&& 1) + ((x >>> 10) &&& 1)

set_option maxHeartbeats 16000000 in
theorem popM_eq_count13 (x : Nat) (hx : x < 2048) : popM x = count13 x := by
  have hall : (List.range 2048).all (fun t => popM t == count13 t) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall x (List.mem_range.mpr hx))

def candOfSize : Nat → List Nat
  | 3 => [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448,515,517,518,521,522,524,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,656,672,704,769,770,772,776,784,800,832,896,1027,1029,1030,1033,1034,1036,1041,1042,1044,1048,1057,1058,1060,1064,1072,1089,1090,1092,1096,1104,1120,1153,1154,1156,1160,1168,1184,1216,1281,1282,1284,1288,1296,1312,1344,1408,1537,1538,1540,1544,1552,1568,1600,1664,1792]
  | 4 => [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480,519,523,525,526,531,533,534,537,538,540,547,549,550,553,554,556,561,562,564,568,579,581,582,585,586,588,593,594,596,600,609,610,612,616,624,643,645,646,649,650,652,657,658,660,664,673,674,676,680,688,705,706,708,712,720,736,771,773,774,777,778,780,785,786,788,792,801,802,804,808,816,833,834,836,840,848,864,897,898,900,904,912,928,960,1031,1035,1037,1038,1043,1045,1046,1049,1050,1052,1059,1061,1062,1065,1066,1068,1073,1074,1076,1080,1091,1093,1094,1097,1098,1100,1105,1106,1108,1112,1121,1122,1124,1128,1136,1155,1157,1158,1161,1162,1164,1169,1170,1172,1176,1185,1186,1188,1192,1200,1217,1218,1220,1224,1232,1248,1283,1285,1286,1289,1290,1292,1297,1298,1300,1304,1313,1314,1316,1320,1328,1345,1346,1348,1352,1360,1376,1409,1410,1412,1416,1424,1440,1472,1539,1541,1542,1545,1546,1548,1553,1554,1556,1560,1569,1570,1572,1576,1584,1601,1602,1604,1608,1616,1632,1665,1666,1668,1672,1680,1696,1728,1793,1794,1796,1800,1808,1824,1856,1920]
  | 5 => [31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,369,370,372,376,391,395,397,398,403,405,406,409,410,412,419,421,422,425,426,428,433,434,436,440,451,453,454,457,458,460,465,466,468,472,481,482,484,488,496,527,535,539,541,542,551,555,557,558,563,565,566,569,570,572,583,587,589,590,595,597,598,601,602,604,611,613,614,617,618,620,625,626,628,632,647,651,653,654,659,661,662,665,666,668,675,677,678,681,682,684,689,690,692,696,707,709,710,713,714,716,721,722,724,728,737,738,740,744,752,775,779,781,782,787,789,790,793,794,796,803,805,806,809,810,812,817,818,820,824,835,837,838,841,842,844,849,850,852,856,865,866,868,872,880,899,901,902,905,906,908,913,914,916,920,929,930,932,936,944,961,962,964,968,976,992,1039,1047,1051,1053,1054,1063,1067,1069,1070,1075,1077,1078,1081,1082,1084,1095,1099,1101,1102,1107,1109,1110,1113,1114,1116,1123,1125,1126,1129,1130,1132,1137,1138,1140,1144,1159,1163,1165,1166,1171,1173,1174,1177,1178,1180,1187,1189,1190,1193,1194,1196,1201,1202,1204,1208,1219,1221,1222,1225,1226,1228,1233,1234,1236,1240,1249,1250,1252,1256,1264,1287,1291,1293,1294,1299,1301,1302,1305,1306,1308,1315,1317,1318,1321,1322,1324,1329,1330,1332,1336,1347,1349,1350,1353,1354,1356,1361,1362,1364,1368,1377,1378,1380,1384,1392,1411,1413,1414,1417,1418,1420,1425,1426,1428,1432,1441,1442,1444,1448,1456,1473,1474,1476,1480,1488,1504,1543,1547,1549,1550,1555,1557,1558,1561,1562,1564,1571,1573,1574,1577,1578,1580,1585,1586,1588,1592,1603,1605,1606,1609,1610,1612,1617,1618,1620,1624,1633,1634,1636,1640,1648,1667,1669,1670,1673,1674,1676,1681,1682,1684,1688,1697,1698,1700,1704,1712,1729,1730,1732,1736,1744,1760,1795,1797,1798,1801,1802,1804,1809,1810,1812,1816,1825,1826,1828,1832,1840,1857,1858,1860,1864,1872,1888,1921,1922,1924,1928,1936,1952,1984]
  | 6 => [63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,243,245,246,249,250,252,287,303,311,315,317,318,335,343,347,349,350,359,363,365,366,371,373,374,377,378,380,399,407,411,413,414,423,427,429,430,435,437,438,441,442,444,455,459,461,462,467,469,470,473,474,476,483,485,486,489,490,492,497,498,500,504,543,559,567,571,573,574,591,599,603,605,606,615,619,621,622,627,629,630,633,634,636,655,663,667,669,670,679,683,685,686,691,693,694,697,698,700,711,715,717,718,723,725,726,729,730,732,739,741,742,745,746,748,753,754,756,760,783,791,795,797,798,807,811,813,814,819,821,822,825,826,828,839,843,845,846,851,853,854,857,858,860,867,869,870,873,874,876,881,882,884,888,903,907,909,910,915,917,918,921,922,924,931,933,934,937,938,940,945,946,948,952,963,965,966,969,970,972,977,978,980,984,993,994,996,1000,1008,1055,1071,1079,1083,1085,1086,1103,1111,1115,1117,1118,1127,1131,1133,1134,1139,1141,1142,1145,1146,1148,1167,1175,1179,1181,1182,1191,1195,1197,1198,1203,1205,1206,1209,1210,1212,1223,1227,1229,1230,1235,1237,1238,1241,1242,1244,1251,1253,1254,1257,1258,1260,1265,1266,1268,1272,1295,1303,1307,1309,1310,1319,1323,1325,1326,1331,1333,1334,1337,1338,1340,1351,1355,1357,1358,1363,1365,1366,1369,1370,1372,1379,1381,1382,1385,1386,1388,1393,1394,1396,1400,1415,1419,1421,1422,1427,1429,1430,1433,1434,1436,1443,1445,1446,1449,1450,1452,1457,1458,1460,1464,1475,1477,1478,1481,1482,1484,1489,1490,1492,1496,1505,1506,1508,1512,1520,1551,1559,1563,1565,1566,1575,1579,1581,1582,1587,1589,1590,1593,1594,1596,1607,1611,1613,1614,1619,1621,1622,1625,1626,1628,1635,1637,1638,1641,1642,1644,1649,1650,1652,1656,1671,1675,1677,1678,1683,1685,1686,1689,1690,1692,1699,1701,1702,1705,1706,1708,1713,1714,1716,1720,1731,1733,1734,1737,1738,1740,1745,1746,1748,1752,1761,1762,1764,1768,1776,1799,1803,1805,1806,1811,1813,1814,1817,1818,1820,1827,1829,1830,1833,1834,1836,1841,1842,1844,1848,1859,1861,1862,1865,1866,1868,1873,1874,1876,1880,1889,1890,1892,1896,1904,1923,1925,1926,1929,1930,1932,1937,1938,1940,1944,1953,1954,1956,1960,1968,1985,1986,1988,1992,2000,2016]
  | _ => []

def candsLe (ms : Nat) : List Nat :=
  (if 6 ≤ ms then candOfSize 6 else []) ++
  (if 5 ≤ ms then candOfSize 5 else []) ++
  (if 4 ≤ ms then candOfSize 4 else []) ++
  (if 3 ≤ ms then candOfSize 3 else [])

def checkSizeList (k : Nat) : Nat → Nat → List Nat → Bool
  | _, 0, _ => true
  | cur, rem + 1, xs =>
      if popM cur == k then
        match xs with
        | y :: ys => (y == cur) && checkSizeList k (cur + 1) rem ys
        | [] => false
      else
        checkSizeList k (cur + 1) rem xs

theorem checkSizeList_mem (k start len : Nat) (xs : List Nat)
    (h : checkSizeList k start len xs = true) (x : Nat)
    (hlo : start ≤ x) (hhi : x < start + len) (hk : popM x = k) : x ∈ xs := by
  induction len generalizing start xs with
  | zero => omega
  | succ n ih =>
    unfold checkSizeList at h
    by_cases hcur : popM start = k
    · rw [if_pos (beq_iff_eq.mpr hcur)] at h
      cases xs with
      | nil => simp at h
      | cons y ys =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        by_cases hxs : x = start
        · subst hxs; rw [h.1]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih (start + 1) ys h.2 (by omega) (by omega))
    · rw [if_neg (mt beq_iff_eq.mp hcur)] at h
      by_cases hxs : x = start
      · subst hxs; exact absurd hk hcur
      · exact ih (start + 1) xs h (by omega) (by omega)

set_option maxHeartbeats 8000000 in
private theorem check_cand_3 : checkSizeList 3 0 2048 (candOfSize 3) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem check_cand_4 : checkSizeList 4 0 2048 (candOfSize 4) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem check_cand_5 : checkSizeList 5 0 2048 (candOfSize 5) = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem check_cand_6 : checkSizeList 6 0 2048 (candOfSize 6) = true := by decide +kernel

theorem mem_candOfSize (x : Nat) (hlt : x < 2048) (h3 : 3 ≤ popM x) (hmax : popM x ≤ 6) :
    x ∈ candOfSize (popM x) := by
  generalize hk : popM x = k at h3 hmax ⊢
  interval_cases k
  · exact checkSizeList_mem 3 0 2048 (candOfSize 3) check_cand_3 x (Nat.zero_le _) hlt hk
  · exact checkSizeList_mem 4 0 2048 (candOfSize 4) check_cand_4 x (Nat.zero_le _) hlt hk
  · exact checkSizeList_mem 5 0 2048 (candOfSize 5) check_cand_5 x (Nat.zero_le _) hlt hk
  · exact checkSizeList_mem 6 0 2048 (candOfSize 6) check_cand_6 x (Nat.zero_le _) hlt hk

theorem mem_candsLe (x ms : Nat) (hlt : x < 2048)
    (h3 : 3 ≤ popM x) (hle : popM x ≤ ms) (hmax : popM x ≤ 6) :
    x ∈ candsLe ms := by
  have hm := mem_candOfSize x hlt h3 hmax
  generalize hk : popM x = k at h3 hle hmax hm
  interval_cases k <;> simp [candsLe, hle, hm]

/- Relabeling Helpers on Fin 13 -/

theorem card_prefix_eq (k : Nat) (hk : k ≤ 13) :
    (Finset.univ.filter (fun i : Fin 13 => i.val < k)).card = k := by
  interval_cases k <;> decide

theorem card_le_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 11) :
    A.card ≤ 11 := by
  have hsub : A ⊆ Finset.univ.filter (fun i : Fin 13 => i.val < 11) :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom x hx⟩
  calc A.card ≤ (Finset.univ.filter (fun i : Fin 13 => i.val < 11)).card := Finset.card_le_card hsub
    _ = 11 := card_prefix_eq 11 (by decide)

theorem card_sdiff_sub {s t : Finset (Fin 13)} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

theorem relabel_support_lt (W : Finset (Fin 13)) (hW : W.card ≤ 11) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ x ∈ W, (e x).val < 11 := by
  let S : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < 11)
  have hS : S.card = 11 := card_prefix_eq 11 (by decide)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hW.trans_eq hS.symm)
  have hcomp_card : (Finset.univ \ W).card = (Finset.univ \ T).card := by
    rw [card_sdiff_sub (Finset.subset_univ W), card_sdiff_sub (Finset.subset_univ T), hTcard]
  have e1 : {x : Fin 13 // x ∈ W} ≃ {x : Fin 13 // x ∈ T} :=
    Fintype.equivOfCardEq (by simp [hTcard])
  have e2 : {x : Fin 13 // x ∉ W} ≃ {x : Fin 13 // x ∉ T} := by
    refine Fintype.equivOfCardEq ?_
    have hcW : Fintype.card {x : Fin 13 // x ∉ W} = (Finset.univ \ W).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have hcT : Fintype.card {x : Fin 13 // x ∉ T} = (Finset.univ \ T).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [hcW, hcT, hcomp_card]
  let e : Fin 13 ≃ Fin 13 :=
    (Equiv.sumCompl (· ∈ W)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e, ?_⟩
  intro x hx
  have hmem : e x ∈ T := by
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e1 ⟨x, hx⟩).property
  exact (Finset.mem_filter.mp (hTS hmem)).2

theorem relabel_support_and_block (W b : Finset (Fin 13)) (hbW : b ⊆ W) (hW : W.card ≤ 11) :
    ∃ e : Fin 13 ≃ Fin 13, (∀ x ∈ W, (e x).val < 11) ∧ (∀ x ∈ b, (e x).val < b.card) := by
  have hb_le : b.card ≤ 13 := le_trans (Finset.card_le_card (Finset.subset_univ b)) (by decide)
  have hb_le_W : b.card ≤ W.card := Finset.card_le_card hbW
  let P1 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < b.card)
  let P2 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => b.card ≤ i.val ∧ i.val < W.card)
  let P3 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => W.card ≤ i.val)
  have hP1 : P1.card = b.card := card_prefix_eq b.card hb_le
  have hP12_union : P1 ∪ P2 = Finset.univ.filter (fun i : Fin 13 => i.val < W.card) := by
    ext i; simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  have hP2 : P2.card = (W \ b).card := by
    have hu := Finset.card_union_of_disjoint hP12_disj
    rw [hP12_union, card_prefix_eq W.card (by omega), hP1] at hu
    rw [card_sdiff_sub hbW]; omega
  have hP3 : P3.card = (Finset.univ \ W).card := by
    have hP3eq : P3 = Finset.univ \ (P1 ∪ P2) := by
      ext i; rw [hP12_union]; simp only [P3, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hP3eq, card_sdiff_sub (Finset.subset_univ _), hP12_union,
      card_prefix_eq W.card (by omega), card_sdiff_sub (Finset.subset_univ W)]
  have e1 : ↥b ≃ ↥P1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP1])
  have e2 : ↥(W \ b) ≃ ↥P2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP2])
  have e3 : ↥(Finset.univ \ W) ≃ ↥P3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP3])
  let f : Fin 13 → Fin 13 := fun x =>
    if h1 : x ∈ b then (e1 ⟨x, h1⟩).val
    else if h2 : x ∈ W then (e2 ⟨x, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val
    else (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).val
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx1 : x ∈ b <;> by_cases hy1 : y ∈ b
    · simp only [f, dif_pos hx1, dif_pos hy1] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · by_cases hy2 : y ∈ W
      · simp only [f, dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        have h1 := (Finset.mem_filter.mp (e1 ⟨x, hx1⟩).property).2
        have h2 := (Finset.mem_filter.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩⟩).property).2
        rw [hxy] at h1; omega
      · simp only [f, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        have h1 := (Finset.mem_filter.mp (e1 ⟨x, hx1⟩).property).2
        have h3 := (Finset.mem_filter.mp (e3 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy2⟩⟩).property).2
        rw [hxy] at h1; omega
    · by_cases hx2 : x ∈ W
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        have h2 := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩⟩).property).2
        have h1 := (Finset.mem_filter.mp (e1 ⟨y, hy1⟩).property).2
        rw [hxy] at h2; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        have h3 := (Finset.mem_filter.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩⟩).property).2
        have h1 := (Finset.mem_filter.mp (e1 ⟨y, hy1⟩).property).2
        rw [hxy] at h3; omega
    · by_cases hx2 : x ∈ W <;> by_cases hy2 : y ∈ W
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        have h2 := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩⟩).property).2
        have h3 := (Finset.mem_filter.mp (e3 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy2⟩⟩).property).2
        rw [hxy] at h2; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        have h3 := (Finset.mem_filter.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩⟩).property).2
        have h2 := (Finset.mem_filter.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩⟩).property).2
        rw [hxy] at h3; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
  let e : Fin 13 ≃ Fin 13 := Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  have he_eq : ∀ x, e x = f x := fun _ => rfl
  refine ⟨e, ?_, ?_⟩
  · intro x hx
    rw [he_eq]
    by_cases h1 : x ∈ b
    · simp only [f, dif_pos h1]
      have := (Finset.mem_filter.mp (e1 ⟨x, h1⟩).property).2; omega
    · simp only [f, dif_neg h1, dif_pos hx]
      have := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, h1⟩⟩).property).2; omega
  · intro x hx
    rw [he_eq]; simp only [f, dif_pos hx]
    exact (Finset.mem_filter.mp (e1 ⟨x, hx⟩).property).2

/- Balanced Binary Tree for O(log N) State Lookup -/

inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node l r, idx =>
      if (idx &&& 1) == 0 then l.get? (idx >>> 1) else r.get? (idx >>> 1)

/- Permutations on Fin 11 extended to Fin 13 -/

def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode13 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0) |||
  (if (x &&& 512) != 0 then b9 else 0) |||
  (if (x &&& 1024) != 0 then b10 else 0)

private theorem and_two_pow_ne_zero (x i : Nat) :
    ((x &&& (1 <<< i)) != 0) = x.testBit i := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : i = k
    · subst hik; simp [Bool.eq_false_iff.mpr hf]
    · simp [hik]
  · intro ht h0; have := congrArg (fun t => t.testBit i) h0
    simp [Nat.testBit_and, ht] at this

private theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 2048) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 11, x.testBit i = true ∧ pos i = j := by
  have bits (A : Finset (Fin 13)) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 13 => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
      simp
  rw [permuteM, bits]
  constructor
  · rintro ⟨i, hi, h2⟩
    have ht : x.testBit i.val = true := (mem_filter.mp hi).2
    have hlt : i.val < 11 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

theorem permuteMBits_eq (w x : Nat) (hx : x < 2048) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10) x = permuteM (posM w) x := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testBit_permuteM _ _ _ hx]
  simp only [permuteMBits, Nat.testBit_or, Bool.or_eq_true,
    ite_mask_testBit x 0 1 _ j rfl,
    ite_mask_testBit x 1 2 _ j rfl,
    ite_mask_testBit x 2 4 _ j rfl,
    ite_mask_testBit x 3 8 _ j rfl,
    ite_mask_testBit x 4 16 _ j rfl,
    ite_mask_testBit x 5 32 _ j rfl,
    ite_mask_testBit x 6 64 _ j rfl,
    ite_mask_testBit x 7 128 _ j rfl,
    ite_mask_testBit x 8 256 _ j rfl,
    ite_mask_testBit x 9 512 _ j rfl,
    ite_mask_testBit x 10 1024 _ j rfl]
  constructor
  · intro h; rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
    · exact ⟨10, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

theorem witness_equiv13 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) = 2047) :
    ∃ e : Fin 13 ≃ Fin 13,
      (∀ i : Fin 13, i.val < 11 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 13, i.val < 11 → (e i).val < 11) := by
  have hlt_m : ∀ k < 11, posM w k < 11 := by
    intro k hk
    by_contra hge
    have hbit : (2047 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 11 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 11 → Fin 11 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (2047 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with ((((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨9, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨10, by decide⟩, Fin.ext hk⟩
  let em : Fin 11 ≃ Fin 11 := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hem_eq : ∀ i : Fin 11, em i = f i := fun _ => rfl
  let g13 : Fin 13 → Fin 13 := fun i =>
    if hi : i.val < 11 then ⟨(em ⟨i.val, hi⟩).val, by have := (em ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hg_inj : Function.Injective g13 := by
    intro a b hab
    by_cases ha : a.val < 11 <;> by_cases hb : b.val < 11
    · simp only [g13, dif_pos ha, dif_pos hb] at hab
      have hval : (em ⟨a.val, ha⟩).val = (em ⟨b.val, hb⟩).val := congrArg (fun x : Fin 13 => x.val) hab
      have hfin : (⟨a.val, ha⟩ : Fin 11) = ⟨b.val, hb⟩ := em.injective (Fin.ext hval)
      exact Fin.ext (congrArg (fun x : Fin 11 => x.val) hfin)
    · simp only [g13, dif_pos ha, dif_neg hb] at hab
      have hlt := (em ⟨a.val, ha⟩).isLt; have hv := congrArg (fun x : Fin 13 => x.val) hab; simp at hv; omega
    · simp only [g13, dif_neg ha, dif_pos hb] at hab
      have hlt := (em ⟨b.val, hb⟩).isLt; have hv := congrArg (fun x : Fin 13 => x.val) hab; simp at hv; omega
    · simp only [g13, dif_neg ha, dif_neg hb] at hab; exact hab
  let e13 : Fin 13 ≃ Fin 13 := Equiv.ofBijective g13 ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  have he13_eq : ∀ i, e13 i = g13 i := fun _ => rfl
  refine ⟨e13, ?_, ?_⟩
  · intro i hi; rw [he13_eq]; simp only [g13, dif_pos hi, hem_eq, f]
  · intro i hi; rw [he13_eq]; simp only [g13, dif_pos hi]; exact (em ⟨i.val, hi⟩).isLt

theorem encode13_map_dom (A : Finset (Fin 13)) (e : Fin 13 ≃ Fin 13) (pos : Nat → Nat)
    (hdom : ∀ i ∈ A, i.val < 11)
    (hp : ∀ i : Fin 13, i.val < 11 → (e i).val = pos i.val) :
    encode13 (A.map e.toEmbedding) = permuteM pos (encode13 A) := by
  rw [encode13, fold_map, permuteM, decode13_encode13]
  apply fold_congr; intro i hi; simp [hp i (hdom i hi)]

/- 13-Color Linear Bitmask Verifier (4-bit Hex Packed) -/

def checkColorGo13 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | x :: xs, code, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12 =>
      let d := code &&& 15
      let next := code >>> 4
      match d with
      | 0  => (c0  &&& x) == 0 && checkColorGo13 xs next (c0  ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 1  => (c1  &&& x) == 0 && checkColorGo13 xs next c0 (c1  ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 2  => (c2  &&& x) == 0 && checkColorGo13 xs next c0 c1 (c2  ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 3  => (c3  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 (c3  ||| x) c4 c5 c6 c7 c8 c9 c10 c11 c12
      | 4  => (c4  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 (c4  ||| x) c5 c6 c7 c8 c9 c10 c11 c12
      | 5  => (c5  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 (c5  ||| x) c6 c7 c8 c9 c10 c11 c12
      | 6  => (c6  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 (c6  ||| x) c7 c8 c9 c10 c11 c12
      | 7  => (c7  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 (c7  ||| x) c8 c9 c10 c11 c12
      | 8  => (c8  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 (c8  ||| x) c9 c10 c11 c12
      | 9  => (c9  &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9  ||| x) c10 c11 c12
      | 10 => (c10 &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 c12
      | 11 => (c11 &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) c12
      | _  => (c12 &&& x) == 0 && checkColorGo13 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (c12 ||| x)

def checkColor13 (blocks : List Nat) (col : Nat) : Bool :=
  checkColorGo13 (blocks ++ allPairs13.filter (quickFits blocks)) col 0 0 0 0 0 0 0 0 0 0 0 0 0

def getAcc13 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Nat) (k : Fin 13) : Nat :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else if k.val = 3 then c3 else if k.val = 4 then c4 else if k.val = 5 then c5 else if k.val = 6 then c6 else if k.val = 7 then c7 else if k.val = 8 then c8 else if k.val = 9 then c9 else if k.val = 10 then c10 else if k.val = 11 then c11 else c12

private theorem getAcc13_upd0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 (c0 ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨0, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨0, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 (c1 ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨1, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨1, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 (c2 ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨2, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨2, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 (c3 ||| x) c4 c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨3, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨3, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 (c4 ||| x) c5 c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨4, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨4, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 (c5 ||| x) c6 c7 c8 c9 c10 c11 c12 k =
      if k = ⟨5, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨5, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 (c6 ||| x) c7 c8 c9 c10 c11 c12 k =
      if k = ⟨6, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨6, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 (c7 ||| x) c8 c9 c10 c11 c12 k =
      if k = ⟨7, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨7, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| x) c9 c10 c11 c12 k =
      if k = ⟨8, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨8, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| x) c10 c11 c12 k =
      if k = ⟨9, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨9, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 c12 k =
      if k = ⟨10, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨10, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) c12 k =
      if k = ⟨11, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨11, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]
private theorem getAcc13_upd12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : Nat) (k : Fin 13) :
    getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (c12 ||| x) k =
      if k = ⟨12, by decide⟩ then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ⟨12, by decide⟩ ||| x
      else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 k := by
  fin_cases k <;> simp [getAcc13]

def colorOf13 (code i : Nat) : Fin 13 :=
  ⟨min 12 ((code >>> (4 * i)) &&& 15), by omega⟩

private theorem colorOf13_succ (code i : Nat) :
    colorOf13 code (i + 1) = colorOf13 (code >>> 4) i := by
  apply Fin.ext
  simp only [colorOf13]
  rw [show 4 * (i + 1) = 4 + 4 * i by omega, Nat.shiftRight_add]

private theorem land_or_zero_left {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (a &&& x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun t => t.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hx : x.testBit k <;> simp_all

private theorem land_or_zero_right {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (b &&& x) = 0 := by
  rw [Nat.or_comm] at h; exact land_or_zero_left h

private theorem checkColorGo13_step {xs : List Nat} {x next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Nat}
    {d : Fin 13}
    (hhead : (getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 d &&& x) = 0)
    (h1 : ∀ (i : Nat) (hi : i < xs.length),
      ((if colorOf13 next i = d then getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 d ||| x
        else getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 (colorOf13 next i)) &&& xs[i]) = 0)
    (h2 : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf13 next i = colorOf13 next j → (xs[i] &&& xs[j]) = 0) :
    (∀ (i : Nat) (hi : i < (x :: xs).length),
      (getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
        (if i = 0 then d else colorOf13 next (i - 1)) &&& (x :: xs)[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < (x :: xs).length) (hj : j < (x :: xs).length),
      i < j → (if i = 0 then d else colorOf13 next (i - 1)) = (if j = 0 then d else colorOf13 next (j - 1)) →
      ((x :: xs)[i] &&& (x :: xs)[j]) = 0) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa using hhead
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hspec := h1 i' hi'
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      split_ifs at hspec with heq
      · rw [heq]; exact land_or_zero_left hspec
      · exact hspec
  · intro i j hi hj hij hcol
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hcol
        have hspec := h1 j' hj'
        rw [if_pos hcol.symm] at hspec
        simpa [List.getElem_cons_zero, List.getElem_cons_succ] using land_or_zero_right hspec
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcol
        simpa [List.getElem_cons_succ] using h2 i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hcol

theorem checkColorGo13_spec (xs : List Nat) (code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Nat)
    (h : checkColorGo13 xs code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 = true) :
    (∀ (i : Nat) (hi : i < xs.length),
      (getAcc13 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 (colorOf13 code i) &&& xs[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf13 code i = colorOf13 code j → (xs[i] &&& xs[j]) = 0) := by
  induction xs generalizing code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hcol_eq : ∀ i, colorOf13 code i =
        if i = 0 then ⟨min 12 (code &&& 15), by omega⟩ else colorOf13 (code >>> 4) (i - 1) := by
      intro i; cases i with
      | zero => simp [colorOf13]
      | succ k => simp [colorOf13_succ]
    simp only [hcol_eq]
    simp only [checkColorGo13] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨0, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd0]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨1, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd1]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨2, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd2]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨3, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd3]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨4, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd4]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨5, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd5]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨6, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd6]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨7, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd7]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨8, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd8]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨9, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd9]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨10, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd10]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨11, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd11]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd12 : 12 ≤ code &&& 15 := by
        have haux : ∀ n : Nat, (n = 0 → False) → (n = 1 → False) → (n = 2 → False) → (n = 3 → False) →
            (n = 4 → False) → (n = 5 → False) → (n = 6 → False) → (n = 7 → False) → (n = 8 → False) →
            (n = 9 → False) → (n = 10 → False) → (n = 11 → False) → 12 ≤ n := by
          intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
          by_contra hlt; have : n < 12 := by omega
          interval_cases n <;> simp_all
        exact haux (code &&& 15) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hd : (⟨min 12 (code &&& 15), by omega⟩ : Fin 13) = ⟨12, by decide⟩ := by
        apply Fin.ext; exact Nat.min_eq_left hd12
      rw [hd]; apply checkColorGo13_step h.1 _ h2
      intro i hi; rw [← getAcc13_upd12]; exact h1 i hi

theorem coloring_of_checkColor13 (blocks : List Nat) (col : Nat)
    (hlt : ∀ x ∈ blocks, x < 8192)
    (hchk : checkColor13 blocks col = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      eligible13 (stateOf13 blocks) A → eligible13 (stateOf13 blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let ms := blocks ++ allPairs13.filter (quickFits blocks)
  have hspec := (checkColorGo13_spec ms col 0 0 0 0 0 0 0 0 0 0 0 0 0 hchk).2
  have hmem : ∀ A, eligible13 (stateOf13 blocks) A → encode13 A ∈ ms := by
    intro A hA
    rcases hA with hF | ⟨hA2, hfit⟩
    · simp only [stateOf13, Finset.mem_image, List.mem_toFinset] at hF
      obtain ⟨x, hx, rfl⟩ := hF
      rw [encode13_decode13 (hlt x hx)]
      exact List.mem_append_left _ hx
    · obtain ⟨i, j, hij, heq⟩ := (pair13_mask_iff A).mp hA2
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨heq ▸ mem_allPairs13 i j hij, ?_⟩)
      rw [quickFits, List.all_eq_true]
      intro u hu
      rw [clearBit_zero_iff, ← encode13_decode13 (hlt u hu), ← encode13_inter, count13_encode13]
      exact hfit (decode13 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  let c : Finset (Fin 13) → Fin 13 := fun A => colorOf13 col (ms.idxOf (encode13 A))
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet heq
  have hmA : encode13 A ∈ ms := hmem A hA
  have hmB : encode13 B ∈ ms := hmem B hB
  let i := ms.idxOf (encode13 A)
  let j := ms.idxOf (encode13 B)
  have hi : i < ms.length := List.idxOf_lt_length_iff.mpr hmA
  have hj : j < ms.length := List.idxOf_lt_length_iff.mpr hmB
  have hgi : ms[i] = encode13 A := List.getElem_idxOf hi
  have hgj : ms[j] = encode13 B := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h
    apply hne
    apply encode13_injective
    have hms : ms[i] = ms[j] := by congr
    exact hgi.symm.trans (hms.trans hgj)
  have hdisj : (encode13 A &&& encode13 B) = 0 := by
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · rw [← hgi, ← hgj]; exact hspec i j hi hj hltij heq
    · rw [Nat.and_comm, ← hgi, ← hgj]; exact hspec j i hj hi hgtij heq.symm
  exact (inter13_nonzero_iff A B).mpr hmeet hdisj

/- Row & Transition Verification (polymorphic in tree for zero unfolding!) -/

structure Row where
  blocks : List Nat
  col : Nat
  exts : List Nat

def minBlockSize (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => min acc (popM b)) 6

theorem le_minBlockSize (blocks : List Nat) (k : Nat) (hk : k ≤ 6)
    (hall : ∀ x ∈ blocks, k ≤ popM x) : k ≤ minBlockSize blocks := by
  have hgen : ∀ (l : List Nat) (init : Nat), k ≤ init →
      (∀ y ∈ l, k ≤ popM y) → k ≤ l.foldl (fun acc b => min acc (popM b)) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
      intro init hi ha
      exact ih (min init (popM a)) (le_min hi (ha a (List.mem_cons_self ..)))
        (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  exact hgen blocks 6 hk hall

def rowCands (blocks : List Nat) : List Nat :=
  (candsLe (minBlockSize blocks)).filter (quickFits blocks)

def rowsCount : Nat := 383

def checkOneExt (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 44
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) == 2047 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false

def checkExts (tree : BTree Row) (blocks : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | b :: bs, code :: cs => checkOneExt tree blocks b code && checkExts tree blocks bs cs
  | _, _ => false

theorem checkExts_mem (tree : BTree Row) (blocks : List Nat) (bs cs : List Nat)
    (h : checkExts tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt tree blocks b code = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkExts] at h
    | cons c cs' =>
      simp only [checkExts, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨c, h.1⟩
      · exact ih cs' h.2 hmem

def checkRow (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 2048) &&
  checkColor13 r.blocks r.col &&
  checkExts tree r.blocks (rowCands r.blocks) r.exts

def checkIdx (tree : BTree Row) (idx : Nat) : Bool :=
  match tree.get? idx with
  | none => false
  | some r => checkRow tree r

def checkRange (tree : BTree Row) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx tree start && checkRange tree (start + 1) n

theorem checkRange_mem {tree : BTree Row} {start len idx : Nat}
    (h : checkRange tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

/- Generic Soundness & Descending Induction (abstract over `tree`, fast elaboration!) -/

private theorem get?_some_of_lt {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) : ∃ row, tree.get? idx = some row := by
  have h := hall idx hidx
  unfold checkIdx at h
  cases hget : tree.get? idx with
  | none => simp [hget] at h
  | some r => exact ⟨r, rfl⟩

private theorem row_colored {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      eligible13 (stateOf13 row.blocks) A → eligible13 (stateOf13 row.blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have h := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact coloring_of_checkColor13 row.blocks row.col
    (fun x hx => lt_trans (h.1.1 x hx) (by decide : 2048 < 8192)) h.1.2

private theorem step_of_checked {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 13)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 6)
    (hBdom : ∀ x ∈ B, x.val < 11)
    (hBmin : ∀ U ∈ stateOf13 row.blocks, B.card ≤ U.card)
    (hBfit : ∀ U ∈ stateOf13 row.blocks, (B ∩ U).card ≤ 1) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 13 ≃ Fin 13),
      (∀ x : Fin 13, x.val < 11 → (e x).val < 11) ∧
      stateOf13 dst.blocks = (insert B (stateOf13 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 2048 := hrow.1.1
  have hbm_lt : encode13 B < 2048 := encode13_lt_of_dom hBdom
  have hb_pop : popM (encode13 B) = B.card := (popM_eq_count13 _ hbm_lt).trans (count13_encode13 B)
  have hb_le_min : popM (encode13 B) ≤ minBlockSize row.blocks := by
    rw [hb_pop]
    apply le_minBlockSize row.blocks B.card hBmax
    intro u hu
    have hu_lt_m := hblks_lt u hu
    have hu_lt := lt_trans hu_lt_m (by decide : 2048 < 8192)
    have hmemU : decode13 u ∈ stateOf13 row.blocks :=
      Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩
    have hc := hBmin (decode13 u) hmemU
    rw [← count13_encode13 (decode13 u), encode13_decode13 hu_lt, ← popM_eq_count13 u hu_lt_m] at hc
    exact hc
  have hb_in_cand : encode13 B ∈ candsLe (minBlockSize row.blocks) :=
    mem_candsLe (encode13 B) (minBlockSize row.blocks) hbm_lt (hb_pop ▸ hB3) hb_le_min (hb_pop ▸ hBmax)
  have hb_qfits : quickFits row.blocks (encode13 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := lt_trans (hblks_lt u hu) (by decide : 2048 < 8192)
    rw [clearBit_zero_iff, ← encode13_decode13 hu_lt, ← encode13_inter, count13_encode13]
    exact hBfit (decode13 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hb_rc : encode13 B ∈ rowCands row.blocks :=
    List.mem_filter.mpr ⟨hb_in_cand, hb_qfits⟩
  obtain ⟨code, hcode⟩ := checkExts_mem tree row.blocks (rowCands row.blocks) row.exts hrow.2 (encode13 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 44) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv13 code hmask_eq
        have hdst_row := hall (code >>> 44) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 2048 := hdst_row.1.1
        refine ⟨code >>> 44, hdest_lt, dst, hgd, e, he_dom, ?_⟩
        ext X
        simp only [stateOf13, Finset.mem_image, List.mem_toFinset, Finset.mem_insert]
        constructor
        · rintro ⟨y, hy_dst, rfl⟩
          have hy_img := hcode.2 y hy_dst
          obtain ⟨u, hu_cons, huy⟩ := List.mem_map.mp hy_img
          rcases List.mem_cons.mp hu_cons with rfl | hu_row
          · refine ⟨B, Or.inl rfl, ?_⟩
            apply encode13_injective
            rw [encode13_map_dom B e (posM code) hBdom he_pos,
              ← permuteMBits_eq code (encode13 B) hbm_lt, huy,
              encode13_decode13 (lt_trans (hdst_lt y hy_dst) (by decide : 2048 < 8192))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode13 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode13_injective
            rw [encode13_map_dom (decode13 u) e (posM code) (decode13_dom hu_lt) he_pos,
              encode13_decode13 (lt_trans hu_lt (by decide : 2048 < 8192)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode13_decode13 (lt_trans (hdst_lt y hy_dst) (by decide : 2048 < 8192))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · subst A
            have hm : permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (1 <<< posM code 10) (encode13 B) ∈ dst.blocks :=
              hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (1 <<< posM code 10) (encode13 B), hm, ?_⟩
            apply encode13_injective
            rw [encode13_decode13 (lt_trans (hdst_lt _ hm) (by decide : 2048 < 8192)),
              permuteMBits_eq code (encode13 B) hbm_lt,
              encode13_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm : permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (1 <<< posM code 10) u ∈ dst.blocks :=
              hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨permuteMBits (1 <<< posM code 0) (1 <<< posM code 1) (1 <<< posM code 2) (1 <<< posM code 3) (1 <<< posM code 4) (1 <<< posM code 5) (1 <<< posM code 6) (1 <<< posM code 7) (1 <<< posM code 8) (1 <<< posM code 9) (1 <<< posM code 10) u, hm, ?_⟩
            apply encode13_injective
            rw [encode13_decode13 (lt_trans (hdst_lt _ hm) (by decide : 2048 < 8192)),
              permuteMBits_eq code u hu_lt,
              encode13_map_dom (decode13 u) e (posM code) (decode13_dom hu_lt) he_pos,
              encode13_decode13 (lt_trans hu_lt (by decide : 2048 < 8192))]
      · contradiction
  · contradiction

private theorem reaches_descending_from_seed {tree : BTree Row}
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    (J : Finset (Finset (Fin 13))) (J0 : Finset (Finset (Fin 13)))
    (hJ0_sub : J0 ⊆ J)
    (hseed_eq : stateOf13 seedBlocks = J0)
    (hJ0_ge : ∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card)
    (hlarge : ∀ B ∈ J, 3 ≤ B.card)
    (hmax : ∀ B ∈ J \ J0, B.card ≤ 6)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 11)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 13 ≃ Fin 13),
      (∀ x : Fin 13, x.val < 11 → (g x).val < 11) ∧
      stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 13))),
      (J \ J0).card = k → J0 ⊆ J →
      (∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card) →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J \ J0, B.card ≤ 6) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 11) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 13 ≃ Fin 13),
        (∀ x : Fin 13, x.val < 11 → (g x).val < 11) ∧
        stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) from
    h (J \ J0).card J rfl hJ0_sub hJ0_ge hlarge hmax hdom hlin
  intro k
  induction k with
  | zero =>
    intro J hk hsub _ _ _ _ _
    have hJe : J = J0 := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx; by_contra hx0
      have : 0 < (J \ J0).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx0⟩⟩
      omega
    obtain ⟨r0, hr0⟩ := get?_some_of_lt hall hinit_lt
    have hr0b : r0.blocks = seedBlocks := by
      simp only [hr0, Option.map_some, Option.some.injEq] at hinit_get; exact hinit_get
    refine ⟨initIdx, hinit_lt, r0, hr0, Equiv.refl _, fun _ hx => hx, ?_⟩
    rw [hr0b, hseed_eq, hJe]
    ext X; simp
  | succ k ih =>
    intro J hk hsub hge hlarge hmax hdom hlin
    have hne : (J \ J0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hB_sd, hB_min_sd⟩ := Finset.exists_min_image (J \ J0) Finset.card hne
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hB_sd).1
    have hBJ0 : B ∉ J0 := (Finset.mem_sdiff.mp hB_sd).2
    let J' := J.erase B
    have hJ0_sub' : J0 ⊆ J' := fun x hx => Finset.mem_erase.mpr ⟨fun heq => hBJ0 (heq ▸ hx), hsub hx⟩
    have hsd_eq : J' \ J0 = (J \ J0).erase B := by
      ext x; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hk' : (J' \ J0).card = k := by
      rw [hsd_eq, Finset.card_erase_of_mem hB_sd, hk]; rfl
    have hJ'_sub : J' ⊆ J := Finset.erase_subset B J
    obtain ⟨idx, hidx, row, hget, g, hg_dom, hstate⟩ :=
      ih J' hk' hJ0_sub'
        (fun X hX U hU => hge X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX) U hU)
        (fun X hX => hlarge X (hJ'_sub hX))
        (fun X hX => hmax X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX))
        (fun X hX => hdom X (hJ'_sub hX))
        (fun A hA C hC => hlin A (hJ'_sub hA) C (hJ'_sub hC))
    let Bg := B.map g.toEmbedding
    have hBg3 : 3 ≤ Bg.card := by simp only [Bg, Finset.card_map]; exact hlarge B hBJ
    have hBg_max : Bg.card ≤ 6 := by simp only [Bg, Finset.card_map]; exact hmax B hB_sd
    have hBg_dom : ∀ x ∈ Bg, x.val < 11 := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; exact hg_dom y (hdom B hBJ y hy)
    have hBg_min : ∀ U ∈ stateOf13 row.blocks, Bg.card ≤ U.card := by
      intro U hU; rw [hstate] at hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      simp only [Bg, Finset.card_map]
      by_cases hV0 : V ∈ J0
      · exact hge B hB_sd V hV0
      · exact hB_min_sd V (Finset.mem_sdiff.mpr ⟨hJ'_sub hV, hV0⟩)
    have hBg_fit : ∀ U ∈ stateOf13 row.blocks, (Bg ∩ U).card ≤ 1 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hBV : B ≠ V := (Finset.ne_of_mem_erase hV).symm
      rw [show Bg ∩ V.map g.toEmbedding = (B ∩ V).map g.toEmbedding from (Finset.map_inter B V).symm,
        Finset.card_map]
      exact hlin B hBJ V (hJ'_sub hV) hBV
    obtain ⟨dest, hdest, dst, hgdst, e, he_dom, hdest_state⟩ :=
      step_of_checked hall hidx hget Bg hBg3 hBg_max hBg_dom hBg_min hBg_fit
    refine ⟨dest, hdest, dst, hgdst, g.trans e, fun x hx => he_dom (g x) (hg_dom x hx), ?_⟩
    rw [hdest_state, hstate, ← Finset.image_insert, Finset.image_image]
    have hJeq : insert B J' = J := Finset.insert_erase hBJ
    rw [← hJeq, Finset.image_insert, Finset.image_insert]
    have htrans : g.toEmbedding.trans e.toEmbedding = (g.trans e).toEmbedding := rfl
    simp only [Function.comp_def, Finset.map_map, htrans]

/- Certified Data Tree -/

private def subTree_0 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[63],0xc0420c51241253cba98769876345ab3567445ba98376ab8928967ba16789ab0c,[0x3a9876543210,0x3a9876543201,0x3a9876543021,0x3a9876540321,0x3a9876504321,0x3a9876054321,0x4a4321987650,0x4a4321987605,0x4a4321987065,0x4a4321980765,0x4a4321908765,0x4a4321098765,0x44a321987650,0x44a321987605,0x44a321987065,0x44a321980765,0x44a321908765,0x44a321098765,0x443a21987650,0x443a21987605,0x443a21987065,0x443a21980765,0x443a21908765,0x443a21098765,0x4432a1987650,0x4432a1987605,0x4432a1987065,0x4432a1980765,0x4432a1908765,0x4432a1098765,0x44321a987650,0x44321a987605,0x44321a987065,0x44321a980765,0x44321a908765,0x44321a098765,0x543210a98765,0x6a9321876540,0x6a9321876504,0x6a9321876054,0x6a9321870654,0x6a9321807654,0x6a9321087654,0x6a3921876540,0x6a3921876504,0x6a3921876054,0x6a3921870654,0x6a3921807654,0x6a3921087654,0x6a3291876540,0x6a3291876504,0x6a3291876054,0x6a3291870654,0x6a3291807654,0x6a3291087654,0x6a3219876540,0x6a3219876504,0x6a3219876054,0x6a3219870654,0x6a3219807654,0x6a3219087654,0x7a3210987654,0x63a921876540,0x63a921876504,0x63a921876054,0x63a921870654,0x63a921807654,0x63a921087654,0x63a291876540,0x63a291876504,0x63a291876054,0x63a291870654,0x63a291807654,0x63a291087654,0x63a219876540,0x63a219876504,0x63a219876054,0x63a219870654,0x63a219807654,0x63a219087654,0x73a210987654,0x632a91876540,0x632a91876504,0x632a91876054,0x632a91870654,0x632a91807654,0x632a91087654,0x632a19876540,0x632a19876504,0x632a19876054,0x632a19870654,0x632a19807654,0x632a19087654,0x732a10987654,0x6321a9876540,0x6321a9876504,0x6321a9876054,0x6321a9870654,0x6321a9807654,0x6321a9087654,0x7321a0987654,0x73210a987654,0x8a9821765430,0x8a9821765403,0x8a9821765043,0x8a9821760543,0x8a9821706543,0x8a9821076543,0x8a9281765430,0x8a9281765403,0x8a9281765043,0x8a9281760543,0x8a9281706543,0x8a9281076543,0x8a9218765430,0x8a9218765403,0x8a9218765043,0x8a9218760543,0x8a9218706543,0x8a9218076543,0x9a9210876543,0x8a2981765430,0x8a2981765403,0x8a2981765043,0x8a2981760543,0x8a2981706543,0x8a2981076543,0x8a2918765430,0x8a2918765403,0x8a2918765043,0x8a2918760543,0x8a2918706543,0x8a2918076543,0x9a2910876543,0x8a2198765430,0x8a2198765403,0x8a2198765043,0x8a2198760543,0x8a2198706543,0x8a2198076543,0x9a2190876543,0x9a2109876543,0x82a981765430,0x82a981765403,0x82a981765043,0x82a981760543,0x82a981706543,0x82a981076543,0x82a918765430,0x82a918765403,0x82a918765043,0x82a918760543,0x82a918706543,0x82a918076543,0x92a910876543,0x82a198765430,0x82a198765403,0x82a198765043,0x82a198760543,0x82a198706543,0x82a198076543,0x92a190876543,0x92a109876543,0x821a98765430,0x821a98765403,0x821a98765043,0x821a98760543,0x821a98706543,0x821a98076543,0x921a90876543,0x921a09876543,0x9210a9876543]⟩) (.leaf ⟨[35,69,134,265,530,1048,2016],0xb1aa93897c67584635a23567b4236c9786157895067894cbaabc,[0x13ba9786453120,0x13ba7968435102,0x139a8973651402,0x139a9837615420,0x146a8467915023,0x146a4876951032]⟩)) (.leaf ⟨[21,26,38,41,195,1868],0xb8ac9081754a46352b46c243569a8a3c92b5196c706ab789abc,[0xc7a9876105432,0xc8a9867105432,0xc9a9687105432,0xbea9768504321,0xbea9768053421,0xc9a6987105432,0xbea7968504321,0xbea7968053421,0xc96a987105432,0xbe7a968504321,0xbe7a968053421]⟩)) (.node (.node (.leaf ⟨[7,41,82,1948],0xb5a09a8c726345a158234774c83c928a3178459a6045789a6bbc,[0x76a9874265031,0x74a9847256301,0x74a9842765310,0x78a9873265410,0x74a9487256301,0x74a9482765310,0x78a9783265410,0x74a4987256301,0x74a4982765310,0x78a7983265410,0x744a987256301,0x744a982765310,0x787a983265410]⟩) (.leaf ⟨[25,42,67,133,289,518,1044,1992],0xb1a39a8c78675364c24736ba9342678a516798607859c9babc,[0x163a9874365120,0x15da9785326410,0x162a8947625310,0x16b9a768315240,0x15ca9587624310,0x170a6798215430]⟩)) (.leaf ⟨[22,25,37,106,131,321,1932],0xb8a4918a736485752b4c243579a8c392b517ab60976c89abc,[0x112a9847316520,0x116a9843716520,0x116a9587216430,0x119a9876215430,0x11aa9873615420,0x1199a876215430,0x11a9a873615420]⟩))) (.node (.node (.node (.leaf ⟨[11,21,998],0x1ba369538927c964856748235c2534687ba7c298b19a4057689abc,[0x3ca9876521430,0x3ca9875621430,0x3ca9857621430,0x3ca9587621430,0x3ca5987621430,0x3d5a987642031,0x3d5a987624301,0x3e5a987621430,0x3f6a987354210,0x406a987451320,0x406a987415230,0x3f6a983754210,0x406a984751320,0x406a984715230,0x3f6a938754210,0x406a948751320,0x406a948715230,0x3f6a398754210,0x406a498751320,0x406a498715230,0x3f63a98754210,0x4064a98751320,0x4064a98715230]⟩) (.leaf ⟨[19,28,37,42,70,137,321,1776],0xb1ac938242759685ca46435a7c72659c5176ab60973b889abc,[0x154a9867543210,0x154a9867453120,0x155a9786543201,0x155a9786453021,0x156a9786541320,0x1559a786543201,0x1559a786453021,0x1569a786541320]⟩)) (.leaf ⟨[11,21,38,321,642,1272],0xb8a0911823c7426845c6a45c73ab324675c85169789057689baabc,[0xe4a9487653210,0xe3a9378625401,0xf3a9438567012,0xe4a4978563201,0xe3a3987265410,0xf3a4983657021,0xfba4398657021,0xfca5498762310,0xfda5497826310,0xfda4579286301,0xf46a379584201,0xf58a397645120,0xf463a97854210,0xf583a79465102,0x100a4398765210]⟩)) (.node (.node (.leaf ⟨[13,22,49,74,1923],0xb8a190837261034750426894231576342519042356091513c05baa87,[0xa8a9876543021,0x94a9856710432,0x96a9867534021,0xa5a9867450321,0x96a9865743012,0xa5a9864705312,0xaba9876543210,0x94a9586710432,0x96a9687534021,0xa5a9687450321,0x96a9685743012,0xa5a9684705312,0xaba9786543210,0x94a5986710432,0x96a6987534021,0xa5a6987450321,0x96a6985743012,0xa5a6984705312,0xaba7986543210,0x945a986710432,0x966a987534021,0xa56a987450321,0x966a985743012,0xa56a984705312,0xab7a986543210]⟩) (.leaf ⟨[21,26,41,70,162,193,259,524,1904],0xb3aa9c817234566594a23956c42569b81657086789bcaabc,[0x173a9536874210,0x173a9538672401,0x17a9a836754021,0x17aa9847560321]⟩)) (.leaf ⟨[13,19,42,70,161,276,1752],0xb0ac91892a7536c25634774c93b42756b51476c80567a8a99abc,[0x123a9685734120,0x12ca9786354201,0x12da9758634201,0x128a7986354021,0x12ea8679534210,0x12fa8697534201,0x130a9687354210,0x1287a986354021,0x12e8a679534210,0x12f8a697534201,0x1309a687354210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,1017],0x5bac497984178762353646c390213546780213465789180ab,[0x244a987652301,0x244a987652031,0x244a987625301,0x244a987625031,0x244a987265301,0x244a987265031,0x244a982765301,0x244a982765031,0x244a928765301,0x244a928765031,0x244a298765301,0x244a298765031,0x2442a98765301,0x2442a98765031]⟩) (.leaf ⟨[19,28,37,73,134,266,2032],0xb8a190837267594631450423675516743a04352b2071a8,[]⟩)) (.leaf ⟨[35,69,138,276,537,2016],0xb0a1928c796a554387b8365c732756894157689a608794acbbc,[0xc2a9786351042,0xc2a9873615402,0xd3a3987654102,0xd75a987643102,0xc66a795842031,0xc66a978524301]⟩)) (.node (.node (.leaf ⟨[7,42,84,153,1889],0xb0ac9a8172bc36565984623c53864c423856a9714568a9907abbc,[0x87a9847156032,0x87a9841765302,0x88a9586741032,0x88a9587614302,0x89a9748653201,0x89a9746835021,0x88a5986741032,0x88a5987614302,0x89a7948653201,0x89a7946835021,0x885a986741032,0x885a987614302,0x897a948653201,0x897a946835021]⟩) (.leaf ⟨[37,50,70,73,131,156,273,522,2016],0xb1aa928c736859456c7369a4297b518760784ca89babc,[]⟩)) (.leaf ⟨[13,26,67,134,289,564,1992],0xb1a3948c7962534884736ca397286b61487c5067895ab9abc,[0x113a9857634210,0x11b7a896534210,0x11c8a976354201]⟩))) (.node (.node (.node (.leaf ⟨[14,19,37,969],0x6baa297388975163b5621a95416230183c7402713c8041396782c049ab,[0x5da9876531420,0x58a9875634021,0x58a9875364201,0x5ea9876435210,0x58a9857634021,0x58a9857364201,0x5ea9867435210,0x58a9587634021,0x58a9587364201,0x5ea9687435210,0x58a5987634021,0x58a5987364201,0x5ea6987435210,0x5f6a987534021,0x606a987531420,0x5f6a987354201,0x606a987351240,0x616a987435210,0x626a984753201,0x626a984573021,0x637a985624310,0x637a985264130,0x626a948753201,0x626a948573021,0x637a958624310,0x637a958264130,0x626a498753201,0x626a498573021,0x637a598624310,0x637a598264130,0x6264a98753201,0x6264a98573021,0x6375a98624310,0x6375a98264130]⟩) (.leaf ⟨[21,26,35,100,134,265,584,1968],0xb8a092837160527594763204421305513274a04653c81698ab,[0x15ba9873564120,0x168a9683572401,0x1637a986541032,0x16a8a794563210,0x16b8a974562301]⟩)) (.leaf ⟨[13,19,38,74,385,1776],0xb0a19289b97a63654845738465ba325876b94176c8506789ca9abc,[0x106a9578634210,0x106a9576832410,0x10aa9586370421,0x10aa9583674021,0xfaa8497653201,0x10ba8479653120,0x10ba8476951320,0xfa8a497653201,0x10b8a479653120,0x10b8a476951320]⟩)) (.node (.node (.leaf ⟨[7,25,42,52,1985],0xb0ac9388796752bc341463ac7237496c42376ba8514679b8a0859abc,[0xa7a9876541032,0xa7a9876514302,0xa7a9867541032,0xa7a9867514302,0xa7a9687541032,0xa7a9687514302,0xa7a6987541032,0xa7a6987514302,0xa76a987541032,0xa76a987514302]⟩) (.leaf ⟨[35,44,70,88,133,265,529,1042,2016],0xb1aa928c736857465a932564267c85167b8607849ba9cabc,[0x1759a857641302,0x179a9587613042,0x178958a7641302]⟩)) (.leaf ⟨[13,22,67,138,289,560,1988],0xb8a0938a7c66524914376823486b7a92a4176c85067895cb9abc,[0x127a9874631502,0x130a9874361520,0x126a9837615420,0x137a9578610423,0x13a7a896524310,0x13b89a67521403,0x1407a986245301,0x1419a876351420]⟩))))

private def subTree_1 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[127],0x8a77cbcb89ba9871523066104252061340215434630523452615346107,[0xa4321a987650,0xa4321a987605,0xa4321a987065,0xa4321a980765,0xa4321a908765,0xa4321a098765,0xa43210a98765,0xba3219876540,0xba3219876504,0xba3219876054,0xba3219870654,0xba3219807654,0xba3219087654,0xba3210987654,0xb3a219876540,0xb3a219876504,0xb3a219876054,0xb3a219870654,0xb3a219807654,0xb3a219087654,0xb3a210987654,0xb32a19876540,0xb32a19876504,0xb32a19876054,0xb32a19870654,0xb32a19807654,0xb32a19087654,0xb32a10987654,0xb321a9876540,0xb321a9876504,0xb321a9876054,0xb321a9870654,0xb321a9807654,0xb321a9087654,0xb321a0987654,0xc3210a987654,0xda9218765430,0xda9218765403,0xda9218765043,0xda9218760543,0xda9218706543,0xda9218076543,0xda9210876543,0xda2918765430,0xda2918765403,0xda2918765043,0xda2918760543,0xda2918706543,0xda2918076543,0xda2910876543,0xda2198765430,0xda2198765403,0xda2198765043,0xda2198760543,0xda2198706543,0xda2198076543,0xda2190876543,0xea2109876543,0xd2a918765430,0xd2a918765403,0xd2a918765043,0xd2a918760543,0xd2a918706543,0xd2a918076543,0xd2a910876543,0xd2a198765430,0xd2a198765403,0xd2a198765043,0xd2a198760543,0xd2a198706543,0xd2a198076543,0xd2a190876543,0xe2a109876543,0xd21a98765430,0xd21a98765403,0xd21a98765043,0xd21a98760543,0xd21a98706543,0xd21a98076543,0xd21a90876543,0xe21a09876543,0xe210a9876543]⟩) (.leaf ⟨[19,28,37,42,70,73,1968],0xb7ac9a837263b5985c94a132ac842957c5147ba60589b6789abc,[]⟩)) (.leaf ⟨[22,25,37,67,170,1868],0xb4a09183794a865653b4c248356a9c392b516ab70586c789abc,[0xc7a9874316520,0xcaa9873615420,0xcba9786215430,0xc0a9867543210,0xcca9867504321,0xcba7986215430,0xc0a8967543210,0xcca8967504321,0xcb7a986215430,0xc08a967543210,0xcc8a967504321]⟩)) (.node (.node (.leaf ⟨[11,21,38,2040],0xb8a190837267594634270563151632407a0523146c8b9,[]⟩) (.leaf ⟨[19,52,69,134,265,522,1064,2000],0xb1a899837c67536a4a4236794276c86147b85067895cab9abc,[0x15da8976254301,0x15da9867254310,0x16fa7689253401,0x16fa6798253410]⟩)) (.leaf ⟨[14,21,67,137,289,562,1988],0xb0a19a8c7463564974936c234678ba92a5179b608758c9abc,[0x113a9874631520,0x117a9874361520,0x117a9578621430,0x11b9a867521430,0x11c9a867351420]⟩))) (.node (.node (.node (.leaf ⟨[7,25,2017],0xbca5978978625345b210963b1527c024a15c6784102a65789103ab,[0x3da9876352410,0x3da9876352140,0x3da9876325410,0x3da9876325140,0x3da9873652410,0x3da9873652140,0x3da9873625410,0x3da9873625140,0x3da9837652410,0x3da9837652140,0x3da9837625410,0x3da9837625140,0x3da9387652410,0x3da9387652140,0x3da9387625410,0x3da9387625140,0x3da3987652410,0x3da3987652140,0x3da3987625410,0x3da3987625140,0x3d3a987652410,0x3d3a987652140,0x3d3a987625410,0x3d3a987625140]⟩) (.leaf ⟨[19,28,37,42,73,262,641,1520],0xb0a392c8417a6585c94a2357ac42869c5168ab60793b789abc,[0x155a7896542310,0x155a7896452130,0x156a7698450321,0x157a6897543210,0x157a6897453120,0x15896a87541320]⟩)) (.leaf ⟨[19,37,73,134,776,1520],0xb7a09318674568c5aa4b23856742675c893145678b9056789caabc,[0xe4a9876531042,0xe4a9876351402,0xf0a4978625130,0xf0a4978265310,0xf9a4982763510,0xf9a4982673150,0xeea2918765430,0xf56a985742310,0xf56a985472130,0xff84a97653210,0x10094a78653210,0x10094a78563120]⟩)) (.node (.node (.leaf ⟨[11,21,38,88,1953],0xb8a190837263041758941235063245014205167851432896a05baac7,[0x95a9857641032,0x95a9857614302,0xaca9874652301,0xaca9874625031,0x95a9587641032,0x95a9587614302,0xaca9784652301,0xaca9784625031,0x95a5987641032,0x95a5987614302,0xaca7984652301,0xaca7984625031,0x955a987641032,0x955a987614302,0xac7a984652301,0xac7a984625031]⟩) (.leaf ⟨[19,28,37,98,137,262,522,1089,1968],0xb1a39a8c7265344594a83257c72485c5178607b68a99babc,[0x1789a874563120,0x179a8694752301,0x17a978a3654210]⟩)) (.leaf ⟨[21,26,38,67,161,265,1740],0xb0ac93842a7956c153467247356a973c92b41567c80678ab9abc,[0x120a9874326510,0x12aa9687315420,0x123a9683715420,0x12da9783265410,0x131a9738654210,0x12da9658714320,0x128a8976315420,0x132a9587643210,0x12fa9587614320,0x133a9687254310,0x1288a976315420,0x1329a587643210,0x12f9a587614320,0x1339a687254310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,2040],0xb6a89c84706a5542312364b8c70319478c6b5704c53b9861a,[]⟩) (.leaf ⟨[19,37,73,134,266,524,2032],0xb7a09188796c5a42396784286796157895068793cbaabc,[]⟩)) (.leaf ⟨[30,35,69,137,273,2016],0xb1a2998374665a49b65873254ba82765b951876a9c068c79abc,[]⟩)) (.node (.node (.leaf ⟨[11,21,38,120,1985],0xb9ac9182786356bc4742a6c6374ab423796c8514679b8a0859abc,[0x82a9867541032,0x82a9867514302,0x82a9687541032,0x82a9687514302,0x82a6987541032,0x82a6987514302,0x826a987541032,0x826a987514302]⟩) (.leaf ⟨[37,50,70,73,131,273,522,1052,2016],0xb0aa918c726953456c7358a8276b5187607849ca9babc,[]⟩)) (.leaf ⟨[19,41,74,116,133,262,1944],0xb1ac938875623cb2534aca4937248c4175986057986ba9abc,[0x116a9847265301,0x116a9482765310,0x11aa7896254301,0x11aa7982654310,0x11a7a896254301,0x11a7a982654310]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,984],0xba239cb89c75961256347864c783b672845c9451768b9a4057689aabc,[0x64a9876354210,0x64a9867354210,0x64a9687354210,0x64a6987354210,0x5f5a987641032,0x5f5a987614302,0x656a987354210,0x666a987350412,0x666a987305142,0x676a985743210,0x687a984653201,0x687a984635021,0x697a986254103,0x676a958743210,0x687a948653201,0x687a948635021,0x697a968254103,0x676a598743210,0x687a498653201,0x687a498635021,0x697a698254103,0x6765a98743210,0x6874a98653201,0x6874a98635021,0x6976a98254103]⟩) (.leaf ⟨[37,50,70,73,138,145,259,1820],0xb0aa9c847923162345253468964c83a92b5186706879acbabc,[0x164a9834267510,0x154a9483276510,0x154a9428357610,0x154a9432865710,0x160a9873265410,0x160a9827346510,0x160a9832754610,0x1609a873265410,0x1609a827346510,0x1609a832754610]⟩)) (.leaf ⟨[13,22,35,81,138,2016],0xb0a1998a726357412368638547ba427658a9c1576850687bc99abc,[0x104a9876413520,0x10ca9876531420,0x10ca8976531420,0x10c8a976531420]⟩)) (.node (.node (.leaf ⟨[11,21,38,88,2016],0xb0a19a82796356475238738245bc2385679514768b940567a89caabc,[0xb1a9857631042,0xb1a9857613402,0xb1a9587631042,0xb1a9587613402,0xb1a5987631042,0xb1a5987613402,0xb15a987631042,0xb15a987613402]⟩) (.leaf ⟨[38,56,74,84,131,261,521,1041,2016],0xb9a791887c6a534a6c23579427b68516897607948cab9abc,[0x176a9857641032,0x1769a587614302,0x17695a86713402,0x176598a6731042]⟩)) (.leaf ⟨[19,37,73,134,266,524,1008],0x7ba019908127c468c5ab42936784826796517895608793cbaabc,[0x13fa7968543021,0x13fa7695840321,0x13fa9768453201,0x13fa6795480231,0x13fa9674852301,0x13fa6974582031,0x13fa9847653210,0x13fa6547980213,0x13fa9486752310,0x13fa6459782013,0x13fa4986572130,0x13fa4659872103]⟩))))

private def subTree_2 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[255],0xc1001cba982653772456673455376445673ab89298ba189ab0c,[0xf321a9876540,0xf321a9876504,0xf321a9876054,0xf321a9870654,0xf321a9807654,0xf321a9087654,0xf321a0987654,0xf3210a987654,0x10a2198765430,0x10a2198765403,0x10a2198765043,0x10a2198760543,0x10a2198706543,0x10a2198076543,0x10a2190876543,0x10a2109876543,0x102a198765430,0x102a198765403,0x102a198765043,0x102a198760543,0x102a198706543,0x102a198076543,0x102a190876543,0x102a109876543,0x1021a98765430,0x1021a98765403,0x1021a98765043,0x1021a98760543,0x1021a98706543,0x1021a98076543,0x1021a90876543,0x1021a09876543,0x11210a9876543]⟩) (.leaf ⟨[11,21,38,76,82,161,1944],0xb1ac92837463bc585234794ca3b72845c51479b60587a6989abc,[0x122a9783654210,0x147a9874265103,0x122a7983654210,0x147a8974265103,0x1227a983654210,0x1478a974265103]⟩)) (.leaf ⟨[14,21,41,67,178,1988],0xb0ac9189786354bc77436ac238746b9a29617ab50687c589abc,[0xc8a9874631520,0xcda9786521430,0xcda7986521430,0xcd7a986521430]⟩)) (.node (.node (.leaf ⟨[19,37,73,398,1776],0xb1a29a8bcc73656549467354cb4276ca5167ba80957689abc,[0x79a8497653210,0x798a497653210]⟩) (.leaf ⟨[22,35,69,137,273,522,1036,2016],0xb0a1928a736c574365ba93657882756951678960784ba9cabc,[0x166a8769531420,0x1668a765931240]⟩)) (.leaf ⟨[11,28,69,161,274,550,1992],0xb0a1948a7c635469243768c93a7269c6179b50867958ababc,[0x118a9875416230,0x119a5987614320,0x11b6a987514320,0x11d9a786415320]⟩))) (.node (.node (.node (.leaf ⟨[7,25,2018],0xb7a0938c7a695546823c72347658c12345678a9819a4056789abbc,[0x3ea9876452031,0x3ea9876425031,0x3ea9874652031,0x3ea9874625031,0x3ea9847652031,0x3ea9847625031,0x3ea9487652031,0x3ea9487625031,0x3ea4987652031,0x3ea4987625031,0x3e4a987652031,0x3e4a987625031]⟩) (.leaf ⟨[19,28,37,42,70,137,321,1968],0xb0a8938a716239c5794a534a7c72549c4175ab60976b889abc,[0x159a9874651320,0x1599a874651320]⟩)) (.leaf ⟨[21,26,38,41,67,1932],0xb0ac91887369245253bc47542379a8a3c92b41759c6057ab689abc,[0x101a9876215430,0xdaa9867105432,0x102a9875604321,0x102a9875063421,0xdaa9687105432,0x102a9785604321,0x102a9785063421,0xdaa6987105432,0x102a7985604321,0x102a7985063421,0xda6a987105432,0x1027a985604321,0x1027a985063421]⟩)) (.node (.node (.leaf ⟨[13,35,81,134,1818],0xbca59a8072bc2634951582347846c638ba3246589b91c7058697aabc,[0x94a9876435120,0xa9a9874365120,0x96a9875361420,0xa3a9857362410,0xa5a9857326410,0xa5a9854761320,0xaca9854276310,0x98a9578364120,0x9ba9683754120,0x9da9784265310,0x97a9538764210,0xa6a9748265310,0xada9743865210,0x98a5978364120,0x9ba6983754120,0x9da7984265310,0x97a5938764210,0xa6a7948265310,0xada7943865210,0x985a978364120,0x9b6a983754120,0x9d7a984265310,0x975a938764210,0xa67a948265310,0xad7a943865210]⟩) (.leaf ⟨[22,25,37,98,131,266,577,1036,1968],0xb0aa918c7364958594a23587c4275b85178608769ca9babc,[0x174a8953674102,0x178a9854762310,0x1789a783654012]⟩)) (.leaf ⟨[11,44,49,69,134,274,1752],0xb0ac9189237ca65257346c7493a52476c41657980567b8ba9abc,[0x120a9875264301,0x12ca9785264130,0x12da9648753210,0x134a9768354120,0x128a6978254301,0x135a8697543210,0x136a9687543021,0x137a9687154230,0x1286a978254301,0x1358a697543210,0x1369a687543021,0x1379a687154230]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,117,1926],0xb9a094887564ca9253ac434857c13245b789c2a7189a60789a6bc,[0x25a9847620531,0x25a9847260531,0x25a9842760531,0x25a9487620531,0x25a9487260531,0x25a9482760531,0x25a4987620531,0x25a4987260531,0x25a4982760531,0x254a987620531,0x254a987260531,0x254a982760531]⟩) (.leaf ⟨[21,26,38,41,67,204,385,1904],0xb1a2958673436c5894aa348c829b641569c706a7b589abc,[0x14ca9847653210,0x14c9a847653210]⟩)) (.leaf ⟨[21,26,38,41,67,972],0x1ba829c482873967354b6c654379a8ac39b247169c5607ab589abc,[0xd8a9876215430,0xd9a9876325410,0xd9a9786325410,0xd9a7986325410,0xda7a986325410,0xdb7a985624310,0xdb7a985263410,0xdc8a976543210,0xdc8a976453201,0xdd8a976504321,0xdd8a976053421,0xdc8a796543210,0xdc8a796453201,0xdd8a796504321,0xdd8a796053421,0xdc87a96543210,0xdc87a96453201,0xdd87a96504321,0xdd87a96053421]⟩)) (.node (.node (.leaf ⟨[11,21,38,216,1889],0xb0ac918275bc3695484623c53864b423856c9714568b9a097aabc,[0x84a9587641032,0x84a9587614302,0x8ba9748653201,0x8ba9748635021,0x84a5987641032,0x84a5987614302,0x8ba7948653201,0x8ba7948635021,0x845a987641032,0x845a987614302,0x8b7a948653201,0x8b7a948635021]⟩) (.leaf ⟨[37,42,67,92,137,262,529,1042,2016],0xb0a192837c6958456aa367c428ab518960794cb789abc,[]⟩)) (.leaf ⟨[19,37,73,134,266,540,1520],0xb1a293c8437c86b65aa47346c5276c41657890567898baabc,[0x11aa6879453201,0x11aa6784952301,0x11aa6948753210,0x11aa6497852310,0x11e85a97643210,0x11e8576a943201]⟩))) (.node (.node (.node (.leaf ⟨[19,37,73,910],0xbac395984b7326a796152480874b2513763ca1425c2514ba801320b76,[0x58a9876321540,0x58a9873625140,0x58a9873265410,0x64a9873216540,0x59a9867215430,0x59a9862714530,0x59a9862174350,0x59a9687215430,0x59a9682714530,0x59a9682174350,0x59a6987215430,0x59a6982714530,0x59a6982174350,0x627a986524130,0x627a985621430,0x627a986254310,0x627a985261340,0x677a986215430,0x627a982653410,0x627a982563140,0x677a982614530,0x677a982164350,0x6a8a947653210,0x6b8a957614320,0x6b8a957164230,0x6b8a951762430,0x6a8a497653210,0x6b8a597614320,0x6b8a597164230,0x6b8a591762430,0x6a84a97653210,0x6b85a97614320,0x6b85a97164230,0x6b85a91762430]⟩) (.leaf ⟨[21,26,41,70,131,321,546,1932],0xb4a09a8c71694535248724375a8983c92b518760786cb9aabc,[0x165a9874326510,0x155a8947325610,0x155a9843726501,0x15fa9843275610,0x15ea9687324510,0x15ea6983725401,0x162a8976324510,0x162a9873625401,0x16ca9873264510]⟩)) (.leaf ⟨[13,22,42,81,161,1986],0xb0a19a83796652347748536c237658b942576a8981506879cbaabc,[0x105a9873165042,0x105a9837610542,0x10aa9687520431,0x10aa9678254031,0xf6a9687105432,0x10aa6987520431,0x10aa6978254031,0xf6a6987105432,0x10a6a987520431,0x10a6a978254031,0xf66a987105432]⟩)) (.node (.node (.leaf ⟨[19,37,73,142,2032],0xb0a19a8c726459483765cb72856ca61587ba50679839abc,[]⟩) (.leaf ⟨[35,44,69,74,134,137,273,530,1044,2016],0xb0a192897c68534579a375c8527961b770984cab689abc,[]⟩)) (.leaf ⟨[19,37,73,134,266,524,1520],0xb0a792583674168c5aa4b2385673276584165789056789cbaabc,[0x13ca5869473102,0x13ca5684971302,0x13ca5948673120,0x13ca5496871320,0x14284a96572130,0x1428465a972103]⟩))))

private def subTree_3 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[63,1985],0xb0a193827c69576234645a9877395a6842876a9516879aa0bc,[]⟩) (.leaf ⟨[21,26,38,41,193,322,1932],0xb9aa9182736187532bc454239a78c3a829417596057a86cb9abc,[0x147a9872106543,0x124a9867105432,0x124a9687104523,0x125a7986543210,0x127a7986105432,0x143a7983605421,0x143a7983064521,0x1257a986543210,0x1277a986105432,0x1437a983605421,0x1437a983064521]⟩)) (.leaf ⟨[11,21,50,76,225,1926],0xb5aa9c8470634575234148735c234578b982c91b6078a69aabc,[0xcaa9856710432,0xcea9785610432,0xbfa9786250431,0xbfa9782605341,0xcea7985610432,0xbfa7986250431,0xbfa7982605341,0xce7a985610432,0xbf7a986250431,0xbf7a982605341]⟩)) (.node (.node (.leaf ⟨[11,21,102,184,1985],0xb1ac9288796354bc743a6c6374ab42967c851679b8a0859abc,[0x7aa9587631042,0x7aa9587613402,0x7aa5987631042,0x7aa5987613402,0x7a5a987631042,0x7a5a987613402]⟩) (.leaf ⟨[19,37,84,98,137,266,524,1968],0xb9a09a837263b5cc58413278952479417a586057986cba9abc,[0x15aa9847653102,0x15ba9681754320,0x15ba6981574230,0x15c798a6543102,0x15d7a983654210,0x171a9874650321]⟩)) (.leaf ⟨[26,41,67,133,276,550,1992],0xb0a19c8a74635469c243768a937269a6179b50867958bcabc,[0x114a9875316420,0x118a9867215340,0x11aa5987614320,0x11c6a987514320,0x11d7a986215430]⟩))) (.node (.node (.node (.leaf ⟨[13,50,1987],0xb9a09a817c665723a42436597432765ab832457698b719a809abcc,[0x40a9872615043,0x40a9872610543,0x40a9872165043,0x40a9872160543,0x40a9827615043,0x40a9827610543,0x40a9827165043,0x40a9827160543,0x40a9287615043,0x40a9287610543,0x40a9287165043,0x40a9287160543,0x40a2987615043,0x40a2987610543,0x40a2987165043,0x40a2987160543,0x402a987615043,0x402a987610543,0x402a987165043,0x402a987160543]⟩) (.leaf ⟨[13,19,38,74,97,148,385,1848],0xb0a59981743263a45c5684ca3b62845b41586c70967a989abc,[0x154a9782564130,0x155a8973564120,0x15aa9837645210,0x15ba9843765210,0x1558a973564120,0x15a9a837645210,0x15b9a843765210]⟩)) (.leaf ⟨[11,21,44,50,193,1862],0xb0ac9384718586156bc345423a6c234569b892ca1b7056987a9abc,[0xdba9875610432,0x102a9857621430,0xdda9687521430,0xdca9687154320,0xf7a9867541320,0xf7a9867514230,0x103a9867154320,0xdda6987521430,0xdca6987154320,0xf7a8967541320,0xf7a8967514230,0x103a8967154320,0xdd6a987521430,0xdc6a987154320,0xf78a967541320,0xf78a967514230,0x1038a967154320]⟩)) (.node (.node (.leaf ⟨[7,26,73,164,1841],0xb0ac9a8172ac5612b3654945c235846c423658a97145689a8097babc,[0xa3a9874625031,0x96a9873265401,0xaaa9843765201,0xaba9863712540,0x98a9487651032,0x99a9684753201,0xa6a9583674021,0x9da9648753201,0xada9638750421,0xaea9854762310,0x98a4987651032,0x99a6984753201,0xa6a5983674021,0x9da6948753201,0xada6938750421,0xaea8954762310,0x984a987651032,0x996a984753201,0xa65a983674021,0x9d6a948753201,0xad6a938750421,0xae8a954762310]⟩) (.leaf ⟨[21,26,44,97,131,265,518,1090,1968],0xb3a19a88726345c594a7345c84275b9517960876c89ababc,[0x178a8963754120,0x17aa9854762301,0x176a9684753120,0x179a7894650312]⟩)) (.leaf ⟨[13,22,35,81,266,641,1508],0xb0a19238cc7a63856743865c437568ba92a51678c60874b99abc,[0x121a9876432510,0x128a9856721430,0x12ba5986721430,0x12ea6987352410,0x12fa6987325410,0x132a6982745310,0x135a6984751320,0x136a6498725310,0x1299a876531420,0x138a5897643210,0x139a5987641320,0x13aa5987624310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[27,101,1926],0xb0a49a8973652c475234c1437b5a823457b89c29a819a60789a6bc,[0x26a9827160543,0x26a9827106543,0x26a9821760543,0x26a9821706543,0x26a9287160543,0x26a9287106543,0x26a9281760543,0x26a9281706543,0x26a2987160543,0x26a2987106543,0x26a2981760543,0x26a2981706543,0x262a987160543,0x262a987106543,0x262a981760543,0x262a981706543]⟩) (.leaf ⟨[21,26,38,41,131,321,588,1968],0xb8a1938a72639c5794a734ac5297b41579c607a68b89abc,[0x14d9a874653210]⟩)) (.leaf ⟨[13,22,35,81,138,996],0x4ba629908ac7c86165254861a7130c98b5728317ba3b0c183279ca,[0xd9a9876512430,0xdea9876531420,0xdea8976531420,0xdf8a976532410,0xe08a967452310,0xe08a976425301,0xe18a973645201,0xe28a974651320,0xe18a937654210,0xe28a947615302,0xe39a786543210,0xe39a768534201,0xe49a867541320,0xe49a876514302,0xe397a86543210,0xe397a68534201,0xe498a67541320,0xe498a76514302]⟩)) (.node (.node (.leaf ⟨[14,19,37,201,1904],0xb9a19a8273ab5635464583764ba728456b9415768a9c0687c9abc,[0x82a9847625031,0x82a9847265301,0x8aa9648753201,0x8aa9648573021,0x8aa6948753201,0x8aa6948573021,0x8a6a948753201,0x8a6a948573021]⟩) (.leaf ⟨[19,28,37,42,70,73,385,642,1904],0xb7a1928374965c56849a356c842679c51b760983ab789abc,[0x172a9847653210,0x172a9846752310]⟩)) (.leaf ⟨[11,60,69,134,273,546,1992],0xb9ac91827863526c97436aca34278c6147b85067b85a99abc,[0x119a8974625301,0x119a9847265310,0x11e78a69534201,0x11e7a896354210]⟩))) (.node (.node (.node (.leaf ⟨[7,41,82,924],0xcba529958207016a74195b48376406432482563b160527a70326851cc9,[0x5ea9874265031,0x59a9847256301,0x59a9842765310,0x6ca9873265410,0x59a9487256301,0x59a9482765310,0x6ca9783265410,0x59a4987256301,0x59a4982765310,0x6ca7983265410,0x625a986741302,0x625a987614320,0x686a987245301,0x636a987354021,0x6d7a986205413,0x686a982754310,0x636a983745012,0x6d7a982650431,0x6e7a983265410,0x6b7a948653210,0x6b7a946835201,0x6f8a967254310,0x6f8a962745301,0x6b7a498653210,0x6b7a496835201,0x6f8a697254310,0x6f8a692745301,0x6b74a98653210,0x6b74a96835201,0x6f86a97254310,0x6f86a92745301]⟩) (.leaf ⟨[14,41,50,81,131,261,580,1944],0xb1a59c8a73625425347c98493a7245894157b860786ba9cabc,[0x156a9847365120,0x15ba9853176420,0x160a9483756210,0x168a9682175340,0x1639a786254130,0x16c9a872645310,0x16b9a872165430]⟩)) (.leaf ⟨[22,35,69,137,280,2016],0xb8a190837267594326506314024203618551203498a04521b7976a,[0xe9a9876351042,0xe9a9873651402,0xfba6978542301,0xfba6975842031,0xfaa5987614320,0xfb6a978542301,0xfb6a975842031,0xfa5a987614320]⟩)) (.node (.node (.leaf ⟨[14,21,41,67,1970],0xb0a491897267534c5884c738245b9324758a9a160587c69abc,[0xb8a9874631520,0xb8a9874365120,0xb9a9873654120,0xb9a9873561420,0xb9a9783654120,0xb9a9783561420,0xb9a7983654120,0xb9a7983561420,0xb97a983654120,0xb97a983561420]⟩) (.leaf ⟨[35,44,70,73,133,146,266,273,532,2016],0xb8a193897c6a524379435ac872695198607b4ca7b89abc,[0x17c9a876542310]⟩)) (.leaf ⟨[25,35,69,134,276,522,1512],0xb8a190087372264756943517263421305512430c04815ca68a9b,[0x128a9874615302,0x136a5978364012,0x143a6987425310,0x13ea6894725130,0x133a5938764210,0x144a6957824130,0x13da5498763210,0x13f6a978524301,0x14085a97643210,0x14595876a43021,0x146a5896714230]⟩))))

private def subTree_4 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,993],0x8ba719028137c463c56543a98726359a78472856a95b16789aa90bc,[0x123a987165402,0x123a987165042,0x123a987160542,0x123a987106542,0x123a981765402,0x123a981765042,0x123a981760542,0x123a981706542,0x123a918765402,0x123a918765042,0x123a918760542,0x123a918706542,0x123a198765402,0x123a198765042,0x123a198760542,0x123a198706542,0x1231a98765402,0x1231a98765042,0x1231a98760542,0x1231a98706542]⟩) (.leaf ⟨[21,26,38,41,67,140,2000],0xb8ac9183796253bc67a48734a6c62947b41769c5067ab5889abc,[]⟩)) (.leaf ⟨[14,21,35,73,402,1764],0xb1ac9384b47a6c75664357c237456ba92a5167b80567c899abc,[0xc9a9876431520,0xcea9687351420,0xcfa7985621430,0xc1a8597643210,0xd0a8596740321,0xcf7a985621430,0xc18a597643210,0xd08a596740321]⟩)) (.node (.node (.leaf ⟨[11,21,166,353,1752],0xb0ac9183b97c263564a45c73ab52476c941567b9807a689abc,[0x7aa9487652130,0x7aa9487625310,0x7ba6398754210,0x7ba6398745120,0x7b6a398754210,0x7b6a398745120]⟩) (.leaf ⟨[21,42,88,100,131,265,518,1968],0xb1a39c8a726345c859473258427b5951479a60578968ababcc,[0x15fa8947651032,0x169a9682571403,0x169a6982754130,0x16c789a6541032,0x1707a892653140,0x17078a92561304]⟩)) (.leaf ⟨[13,54,67,145,289,522,1988],0xb1a29c83796456ca884376c73246b9aa25179c608b5879abc,[0x119a9874631520,0x119a9784361520,0x11aa9748261530,0x11aa9478621530,0x11ea9876531420,0x11ea9786351420]⟩))) (.node (.node (.node (.leaf ⟨[11,21,2022],0xb7a590837a6852438657c1327568b9c2a91a4056789a4bc,[0x41a9876521430,0x41a9875621430,0x41a9857621430,0x41a9587621430,0x41a5987621430,0x415a987621430]⟩) (.leaf ⟨[21,26,38,41,67,196,392,1904],0xb0a8938271396c56a486324a426598514c697056ba7cb89abc,[0x156a8976541032,0x15ba8946753210,0x15ba8946573201,0x1568a976541032,0x15b8a946753210,0x15b8a946573201]⟩)) (.leaf ⟨[13,22,49,74,131,1892],0xb0ac9a8173bc365654841236c236548b992a41865c70586b79aabc,[0x104a9857612430,0x105a9857461320,0x105a9854716302,0xdfa9586710432,0x106a9846751320,0x106a9847615302,0xdfa5986710432,0x106a8946751320,0x106a8947615302,0xdf5a986710432,0x1068a946751320,0x1068a947615302]⟩)) (.node (.node (.leaf ⟨[14,19,37,73,1008],0x7ba8195b8a97426645054963012c7302764c8231c45781c0576389ab,[0xa97a986524130,0xa97a985621430,0xa97a986254310,0xa97a985261340,0xa97a982653410,0xa97a982563140,0xaf8a976543210,0xb08a976543201,0xb08a976453021,0xb08a974650321,0xaf8a796543210,0xb08a796543201,0xb08a796453021,0xb08a794650321,0xaf87a96543210,0xb087a96543201,0xb087a96453021,0xb087a94650321]⟩) (.leaf ⟨[28,37,50,70,73,138,145,259,2016],0xb9a09a81736c524635b73256982567a518760784c9ba9abc,[]⟩)) (.leaf ⟨[11,28,37,70,145,770,1512],0xb0a192c8875a6c653743658c93a32876c41768a50687b4b99abc,[0x121a9786524301,0x130a6978524031,0x12fa5984763210,0x137a6985734012,0x133a6948753021,0x1296a795834201,0x13985a79643210,0x13a85a97643021,0x13ba5978634120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,53,966],0x9ba1890b8367276705b2148c4370151304986a452cc4132a30218ca9b,[0x27a9874620531,0x27a9874260531,0x27a9847620531,0x27a9847260531,0x27a9487620531,0x27a9487260531,0x27a4987620531,0x27a4987260531,0x284a987651032,0x295a987624301,0x2a5a987620431,0x295a987264301,0x2a5a987260431,0x2b5a982764310,0x2c5a983760421,0x2d6a983715420,0x2d6a983175420,0x2b5a928764310,0x2c5a938760421,0x2d6a938715420,0x2d6a938175420,0x2b5a298764310,0x2c5a398760421,0x2d6a398715420,0x2d6a398175420,0x2b52a98764310,0x2c53a98760421,0x2d63a98715420,0x2d63a98175420]⟩) (.leaf ⟨[37,42,70,73,145,274,540,2016],0xb1a296837c6859437aa357c729b6417695067a848cb9abc,[0x14ca7986543210,0x14d7a986543210]⟩)) (.leaf ⟨[21,26,35,73,134,1836],0xb8a190837124263018756494235071635425510439c04529caab86,[0xdba9876314520,0xdba9867315402,0xe5a9865704321,0xe6a9876254310,0xe1a9785642301,0xe0a9785603421,0xe1a9758643210,0xe0a9758604312,0xe7a9865743210,0xe1a7985642301,0xe0a7985603421,0xe1a7958643210,0xe0a7958604312,0xe7a8965743210,0xe17a985642301,0xe07a985603421,0xe17a958643210,0xe07a958604312,0xe78a965743210]⟩)) (.node (.node (.leaf ⟨[7,41,82,156,2016],0xb0a19a8279665741238c385675267b89317856a9405678a9cabbc,[0x8aa9586741302,0x8aa9587614320,0x8aa5986741302,0x8aa5987614320,0x8a5a986741302,0x8a5a987614320]⟩) (.leaf ⟨[19,28,37,42,73,134,322,385,1776],0xb1ac93845279685ca464357ac52967c716a607b39b889abc,[0x173a9478653201,0x173a9487652310,0x1739a478653201,0x1739a487652310]⟩)) (.leaf ⟨[19,37,73,134,266,540,2016],0xb8a190837267594312066310242031512073a04321b54689b,[]⟩))) (.node (.node (.node (.leaf ⟨[11,21,97,1926],0xb8a0928371602347513409431058263245178a4259051967a04512bb6c,[0x5fa9876352140,0x5fa9876325410,0x65a9876321540,0x5fa9873652140,0x5fa9873625410,0x65a9873621540,0x5aa9857621430,0x68a9856271430,0x68a9856217340,0x68a9852671430,0x68a9852617340,0x5aa9587621430,0x68a9586271430,0x68a9586217340,0x68a9582671430,0x68a9582617340,0x5aa5987621430,0x68a5986271430,0x68a5986217340,0x68a5982671430,0x68a5982617340,0x5a5a987621430,0x685a986271430,0x685a986217340,0x685a982671430,0x685a982617340]⟩) (.leaf ⟨[21,26,41,70,164,200,259,1904],0xb1aa9c827934366594a8364542856951486c70568b79cbaabc,[0x154a9486751032,0x160a8975641032,0x16da8937652140,0x16da9845762103,0x1608a975641032,0x16d8a937652140,0x16d9a845762103]⟩)) (.leaf ⟨[21,41,70,138,259,1776],0xb7a091825973c6445ca4b63129573264759a5146798057698acbbc,[0x10ca9487653210,0x10aa9478632510,0x10aa9487365210,0x10aa9463782501,0x10aa9436875201,0xf2a4986751032,0x10ba9386754210,0x10ba9368572410,0xf24a986751032,0x10b9a386754210,0x10b9a368572410]⟩)) (.node (.node (.leaf ⟨[11,21,70,161,1912],0xb8a190837685260759426344275316051064923c03214cb8a7,[0xb9a9847652130,0xb9a9847625310,0xbaa9837654210,0xbaa9837645120,0xbaa8937654210,0xbaa8937645120,0xba8a937654210,0xba8a937645120]⟩) (.leaf ⟨[37,42,70,73,131,148,268,529,1042,2016],0xb0a192897c68534679a356c842985179607b4ca7b89abc,[]⟩)) (.leaf ⟨[19,37,73,262,522,1008,1153],0xb3a79108217c6485ca4b23695784256879c517689608793baabc,[0x129a9876543210,0x13fa9846572130,0x1424a986572130,0x1394a978635210,0x13949a76832510,0x1384a879265310,0x14059a86371420,0x13848a72963510,0x1405a983674120,0x1455a397862410,0x14553a98764210]⟩))))

private def subTree_5 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,2016],0xb8a09283716759431025663124509420351785124308aa0451623bb,[]⟩) (.leaf ⟨[11,37,50,76,81,134,1944],0xb9a09a8c7261435152348c6473982765c41876b50687ab99aabc,[0x148a9874165230,0x12aa9782654301,0x149a9873265140,0x12aa7982654301,0x149a8973265140,0x12a7a982654301,0x1498a973265140]⟩)) (.leaf ⟨[13,22,49,74,387,1764],0xb1aa938bcc7465654742365c234576b992a5176c8067b89aabc,[0xcba9856710432,0xcda9586710432,0xbfa9687450321,0xbfa9684705312,0xcfa5986710432,0xc2a7596840321,0xc2a7598604312,0xcf5a986710432,0xc27a596840321,0xc27a598604312]⟩)) (.node (.node (.leaf ⟨[19,44,197,330,1968],0xb1aa928c7463c95834983725b72845a51478b960587a96abcc,[0x7ba4897653102,0x7ba4987651320,0x7b4a897653102,0x7b4a987651320]⟩) (.leaf ⟨[26,44,67,133,273,545,1030,1992],0xb8a19c8379675346c2463b79a34276a851678a6079598acbbc,[0x1638a974625031,0x170a8795326410,0x16389a47265301,0x170a7859236140,0x16e894a7265301,0x16e8497a625031,0x1716a897425310]⟩)) (.leaf ⟨[35,69,137,273,518,1050,2016],0xb8a0918c7a6253475ca9356787235698c5178960784ba9abc,[0x11ba9876453120,0x11ba9786435120,0x11ca9746825130,0x11ca9476852130]⟩))) (.node (.node (.node (.leaf ⟨[11,21,230,1848],0xb1a296897bc436549c5845ca38b4286c95168b97045a6897abc,[0x42a9683754210,0x42a9638754210,0x42a6983754210,0x42a6938754210,0x426a983754210,0x426a938754210]⟩) (.leaf ⟨[21,26,38,41,131,321,578,1932],0xb4a59a8973685153b7c424935a78c3a8297159607a6cb89abc,[0x159a9874326510,0x153a9847326510,0x15aa9843726510,0x15aa9843275610,0x156a9687325410,0x156a6987324501,0x158a9876325410,0x15ca9873625410,0x15ca9873264510]⟩)) (.leaf ⟨[11,44,50,81,133,1862],0xbca49a83712c569056324c148536234658a982c91b7058697ababc,[0x105a9857620431,0xe6a9854761320,0x107a9873165420,0xe2a9687520431,0xe1a9687154320,0xeba9748561320,0xf8a9847615320,0x108a9857164320,0xe2a6987520431,0xe1a6987154320,0xeba7948561320,0xf8a8947615320,0x108a8957164320,0xe26a987520431,0xe16a987154320,0xeb7a948561320,0xf88a947615320,0x1088a957164320]⟩)) (.node (.node (.leaf ⟨[14,19,37,73,1968],0xb2a1998a7561243657748836524ba328765b9417856a9c05678c9abc,[0xa7a9874625130,0xa7a9874265310,0xb1a9873652410,0xb1a9873562140,0xb1a9783652410,0xb1a9783562140,0xb1a7983652410,0xb1a7983562140,0xb17a983652410,0xb17a983562140]⟩) (.leaf ⟨[28,37,50,70,73,131,273,522,2016],0xb0a19a89736c524356b73658982576a518760784b9ca9abc,[]⟩)) (.leaf ⟨[11,21,50,76,97,134,1944],0xb3a29a8c706432515243874c93b82754c41875b60587a699aabc,[0x12aa9876345021,0x12aa9873654201,0x12aa8976345021,0x12aa8973654201,0x12a8a976345021,0x12a8a973654201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,57,1985],0xb8ac90837964516c9a64283c7236748c12436b87a9513476b89aa05bc,[0x28a9873652410,0x28a9873652140,0x28a9873625410,0x28a9873625140,0x28a9873265410,0x28a9873265140,0x28a9837652410,0x28a9837652140,0x28a9837625410,0x28a9837625140,0x28a9837265410,0x28a9837265140,0x28a9387652410,0x28a9387652140,0x28a9387625410,0x28a9387625140,0x28a9387265410,0x28a9387265140,0x28a3987652410,0x28a3987652140,0x28a3987625410,0x28a3987625140,0x28a3987265410,0x28a3987265140,0x283a987652410,0x283a987652140,0x283a987625410,0x283a987625140,0x283a987265410,0x283a987265140]⟩) (.leaf ⟨[37,50,70,73,138,145,284,2016],0xb1aa9c82736956453c7325a8276b4187650687949acbabc,[0x14ea9876543210,0x14fa8976543210,0x14f8a976543210]⟩)) (.leaf ⟨[14,21,35,73,146,1892],0xb0a39a81734bc65856641238c236548ba92a41865b70586c799abc,[0xdaa9876431520,0xe5a9867352401,0xdfa9785621430,0xe8a9857634210,0xe9a9857641302,0xdfa7985621430,0xe8a8957634210,0xe9a8957641302,0xdf7a985621430,0xe88a957634210,0xe98a957641302]⟩)) (.node (.node (.leaf ⟨[11,21,38,449,1656],0xb0ac9184b27959665c4743ca36b327456c9415678b9806798aabc,[0x84a9847652031,0x84a9847625301,0x84a9487652031,0x84a9487625301,0x8da6938574201,0x8da6938547021,0x8da6398574201,0x8da6398547021,0x8d6a938574201,0x8d6a938547021,0x8d6a398574201,0x8d6a398547021]⟩) (.leaf ⟨[19,28,38,41,69,194,266,641,1904],0xb0a1928374596c56849a3568c42679c5198607b3a7b89abc,[0x173a9847563012,0x174a9847653120,0x175a9847652310]⟩)) (.leaf ⟨[25,42,67,133,262,564,1992],0xb1a3928c79685364c74836ba3427896147895068795acbabc,[0x117a9847625301,0x117a9487265310,0x11c7a896524301,0x11c7a986254310]⟩))) (.node (.node (.node (.leaf ⟨[11,49,70,1925],0xb8a0928371632457514320942150863051478a4263951430697a09cab2,[0x60a9876542130,0x60a9876452130,0x66a9874631520,0x66a9874361520,0x62a9836725401,0x63a9847631520,0x62a9836275401,0x63a9847361520,0x5ba9853762410,0x6da9853726410,0x6da9853276410,0x62a9386725401,0x63a9487631520,0x62a9386275401,0x63a9487361520,0x5ba9583762410,0x6da9583726410,0x6da9583276410,0x62a3986725401,0x63a4987631520,0x62a3986275401,0x63a4987361520,0x5ba5983762410,0x6da5983726410,0x6da5983276410,0x623a986725401,0x634a987631520,0x623a986275401,0x634a987361520,0x5b5a983762410,0x6d5a983726410,0x6d5a983276410]⟩) (.leaf ⟨[11,44,49,82,133,321,518,1944],0xb0a59a8c736945152834c8493a72548c417589608b6a79babc,[0x155a8957264310,0x168a9874156230,0x15aa9687254310,0x16da7893265410,0x16189a76254310,0x16ea9873654120,0x16fa9783265410]⟩)) (.leaf ⟨[7,41,81,138,276,2016],0xb8a092837167594310263124054203156851240736a04512c798bc,[0x106a9876315402,0x106a9783651042,0x10ba6897542130,0x10ba6985724310,0xfba7986521430,0x10b6a897542130,0x10b6a985724310,0xfb7a986521430]⟩)) (.node (.node (.leaf ⟨[13,22,42,49,1987],0xb8a1908372675632049425360630245714230685151c0b897a,[0xb8a9876510432,0xb8a9876154032,0xb8a9867510432,0xb8a9867154032,0xb8a9687510432,0xb8a9687154032,0xb8a6987510432,0xb8a6987154032,0xb86a987510432,0xb86a987154032]⟩) (.leaf ⟨[35,44,69,74,137,146,262,529,1044,2016],0xb8a19083726759450363041242505120a042b166857389,[0x17ca9785641302]⟩)) (.leaf ⟨[19,37,70,137,266,1008,1540],0xb3a09982179c67458a4b23468c7725689615789506879c3baabc,[0x129a7986541032,0x1415a769842310,0x13a498a6375102,0x1465a978463120,0x13a49a83675120,0x1465a794863102,0x1404a837965201,0x1404a389765210]⟩))))

private def subTree_6 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,497],0x948ba90b3831b72376602585a41653724a0c76250a315c01a48b2a210c9,[0x1365a98724301,0x1365a98724031,0x1365a98720431,0x1365a98274301,0x1365a98274031,0x1365a98270431,0x1365a92874301,0x1365a92874031,0x1365a92870431,0x1365a29874301,0x1365a29874031,0x1365a29870431,0x13652a9874301,0x13652a9874031,0x13652a9870431,0x14a3987615402,0x14a3987615042,0x14a3987610542,0x14a3987165402,0x14a3987165042,0x14a3987160542,0x14a3981765402,0x14a3981765042,0x14a3981760542,0x14a3918765402,0x14a3918765042,0x14a3918760542,0x14a3198765402,0x14a3198765042,0x14a3198760542,0x143a987615402,0x143a987615042,0x143a987610542,0x143a987165402,0x143a987165042,0x143a987160542,0x143a981765402,0x143a981765042,0x143a981760542,0x143a918765402,0x143a918765042,0x143a918760542,0x143a198765402,0x143a198765042,0x143a198760542,0x1521a98765430,0x1632a98765401,0x1632a98765041,0x1632a98760541,0x1732a98706541,0x1732a98076541,0x1732a90876541,0x1732a09876541,0x17320a9876541]⟩) (.leaf ⟨[11,21,44,70,161,274,1992],0xb0a4998a7c6153647247368c83972856c61578b50687aba99abc,[0x149a9876425031,0x12ba7896354201,0x14aa9867425130,0x12b7a896354201,0x14a9a867425130]⟩)) (.leaf ⟨[7,26,73,164,305,1986],0xb1a39a8c7468564724873c732846c524678a991a607b859babc,[0xbea9874625031,0xcca9487651032,0xd0a6987541032,0xc2a6978524031,0xc3a7986250431,0xd06a987541032,0xc26a978524031,0xc37a986250431]⟩)) (.node (.node (.leaf ⟨[19,37,73,142,1008],0x3ba019cb8ac742694529487365cb78256ca65187ba56079839abc,[0x7c8a976524130,0x7c8a975621430,0x7c8a976254310,0x7c8a975261340,0x7c8a972653410,0x7c8a972563140,0x7d8a917654320,0x7e9a786543210,0x7f9a786543210,0x7f9a786453120,0x7f9a784651320,0x7e97a86543210,0x7f97a86543210,0x7f97a86453120,0x7f97a84651320]⟩) (.leaf ⟨[19,56,69,137,262,524,1058,2000],0xb7a0928c78635a46ca413279624879416b7850679859caabbc,[0x161a9784651302,0x170a7958162043,0x16a9a687254310,0x16b95a78163420]⟩)) (.leaf ⟨[35,69,145,266,524,1046,2016],0xb0a1928c736957456cba3125788256a6178a50687949cbabc,[0x11da9768531420,0x11da7965831240,0x11e4a987651320]⟩))) (.node (.node (.node (.leaf ⟨[7,89,170,1844],0xb1ac9985723626345935ca4c6348c82ba94165b897056a897abc,[0x43a9842765031,0x44a9482675301,0x44a9428765310,0x45a9532876410,0x44a4982675301,0x44a4928765310,0x45a5932876410,0x444a982675301,0x444a928765310,0x455a932876410]⟩) (.leaf ⟨[11,22,44,49,133,321,578,1944],0xb9a0958173625253b4c7c4883942759c614798a0576ab89abc,[0x153a9857364210,0x15ba9864257130,0x155a9687254301,0x1578a976254310,0x15c9a873654120,0x15da9874265310]⟩)) (.leaf ⟨[7,26,41,148,321,1762],0xb0ac9581427ca6759647235c432675c324567b991a8057698baabc,[0xe0a9874651032,0x106a9478652031,0xeba9487365021,0x108a9687214530,0xf8a9438750621,0xe4a5978642031,0xe3a5987614320,0xfca7396854120,0xf9a8597641320,0x109a9578614320,0xe45a978642031,0xe35a987614320,0xfc7a396854120,0xf98a597641320,0x1099a578614320]⟩)) (.node (.node (.leaf ⟨[7,26,52,73,1953],0xb9a39a8c7163549657748235c237856c524768b941567a89809baabc,[0xa8a9874265301,0xa9a9857641032,0xaaa9865743201,0xaca9863745021,0xb2a9875603421,0xa9a9587641032,0xaaa9685743201,0xaca9683745021,0xb2a9785603421,0xa9a5987641032,0xaaa6985743201,0xaca6983745021,0xb2a7985603421,0xa95a987641032,0xaa6a985743201,0xac6a983745021,0xb27a985603421]⟩) (.leaf ⟨[28,37,42,67,137,262,529,1042,2016],0xb1a3928a796c574358983256b42786a517860874ba99cabc,[]⟩)) (.leaf ⟨[7,41,50,81,138,196,1820],0xb0ac998172354635a3564c8764c83ca295146b870586a7b99abc,[0x12da9872645301,0x12ca9873145620,0x12da9827654310,0x12ca9837154602,0x12da8972645301,0x12ca8973145620,0x12da8927654310,0x12ca8937154602,0x12d8a972645301,0x12c8a973145620,0x12d8a927654310,0x12c8a937154602]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,51,1986],0xb9a09a8172665134a9c45638743256b87a324756b89819a506879acbc,[0x2aa9873615042,0x2aa9873610542,0x2aa9873165042,0x2aa9873160542,0x2aa9837615042,0x2aa9837610542,0x2aa9837165042,0x2aa9837160542,0x2aa9387615042,0x2aa9387610542,0x2aa9387165042,0x2aa9387160542,0x2aa3987615042,0x2aa3987610542,0x2aa3987165042,0x2aa3987160542,0x2a3a987615042,0x2a3a987610542,0x2a3a987165042,0x2a3a987160542]⟩) (.leaf ⟨[21,26,38,67,161,204,265,1904],0xb1aa93827439c66584a9354c5296b41856c70687a8b9abc,[0x14ea9738654210,0x150a9837654210,0x1509a837654210]⟩)) (.leaf ⟨[13,19,42,97,148,1862],0xb0aa9483791bc65658234143568c234856b982b91c7056a87a9abc,[0xdba9874621530,0xe6a9873561240,0xe0a9687521430,0xe2a9786215430,0xeaa9867534210,0xeba9867450231,0xeca9867154320,0xe0a6987521430,0xe2a7986215430,0xeaa8967534210,0xeba8967450231,0xeca8967154320,0xe06a987521430,0xe27a986215430,0xea8a967534210,0xeb8a967450231,0xec8a967154320]⟩)) (.node (.node (.leaf ⟨[19,37,74,396,1776],0xb7a09182397265c5aa4b5394673256794137659a8045769a8cbbc,[0x8ba9387164502,0x8ba9381765420,0x8da4986753102,0x8da4987651320,0x8ea7398654210,0x8ea7396852401,0x8d4a986753102,0x8d4a987651320,0x8e7a398654210,0x8e7a396852401]⟩) (.leaf ⟨[21,26,38,41,76,193,259,642,1904],0xb1a2998374576c56a485376ca4257b98169608a3c7b89abc,[0x173a9748653120,0x173a9748561320,0x1759a847653021,0x1759a847560321]⟩)) (.leaf ⟨[19,37,73,134,266,1008,1548],0xb7a09182274469c58a4b9367882679615789506879c3baabc,[0x11c5a879463201,0x11c5a784962301,0x11c5a948763210,0x11c5a497862310]⟩))) (.node (.node (.node (.leaf ⟨[7,25,98,1932],0xb7a8998a7c6140b453021340b1256637c0298721c74389102374895aab,[0x61a9876425031,0x61a9874625031,0x5aa9847625301,0x67a9847265310,0x6ea9867314520,0x67a9842765310,0x6ea9863714520,0x5aa9487625301,0x67a9487265310,0x6ea9687314520,0x67a9482765310,0x6ea9683714520,0x5aa4987625301,0x67a4987265310,0x6ea6987314520,0x67a4982765310,0x6ea6983714520,0x5a4a987625301,0x674a987265310,0x6e6a987314520,0x674a982765310,0x6e6a983714520]⟩) (.leaf ⟨[14,41,50,84,131,261,577,1944],0xb8a1958a73629525384c7c493a7245894157b860786ca9babc,[0x156a9857364021,0x169a9854276310,0x15ea9483765201,0x16da9584276130,0x15ea5897264031,0x1638a796354021,0x16e8a973654201,0x170a9874165320]⟩)) (.leaf ⟨[19,37,138,268,577,1520],0xb8a190087375267569426324017421307851382406c04128ca599b,[0xefa9873654102,0x10ba3879654102,0xf0a3897625041,0x109a4976821530,0xf0a3987265401,0x109a4796281350,0xfda3728694051,0xfda3278964501,0xf54a879653102,0xf44a987651320,0x10072a96854310,0x100729a6584130,0x10da4987651320]⟩)) (.node (.node (.leaf ⟨[11,21,38,88,2017],0xb8a1908372675941652363541024205713851372480c0b76a9,[0xb9a9857631042,0xb9a9857613402,0xb9a9587631042,0xb9a9587613402,0xb9a5987631042,0xb9a5987613402,0xb95a987631042,0xb95a987613402]⟩) (.leaf ⟨[35,44,73,82,138,145,261,518,1044,2016],0xb1a2938a7c6859456a4368c772685187607b4ca989babc,[0x17c9a865721430,0x17c98a56721403]⟩)) (.leaf ⟨[25,42,52,67,133,262,1992],0xb3a1928c796852364c748236ba34276896147895068795cbaabc,[0x12aa9847615302,0x12aa9487165320,0x13ca6897514302,0x13ca6987154320,0x13c6a897514302,0x13c6a987154320]⟩))))

private def subTree_7 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,1008],0xcbaa899b810701632523476354ba9867245ab895417698ba4506789abcc,[0x182a987615430,0x182a987615403,0x182a987615043,0x182a987610543,0x182a987165430,0x182a987165403,0x182a987165043,0x182a987160543,0x182a981765430,0x182a981765403,0x182a981765043,0x182a981760543,0x182a918765430,0x182a918765403,0x182a918765043,0x182a918760543,0x182a198765430,0x182a198765403,0x182a198765043,0x182a198760543,0x1821a98765430,0x1821a98765403,0x1821a98765043,0x1821a98760543]⟩) (.leaf ⟨[37,50,70,73,138,145,1820],0xb0aa9c837429162435256348964c83a92b418657058697acbabc,[0x148a9812067543,0x131a9876543210,0x134a9871056432,0x134a9817046523,0x134a9810764532,0x131a8976543210,0x134a8971056432,0x134a8917046523,0x134a8910764532,0x1318a976543210,0x1348a971056432,0x1348a917046523,0x1348a910764532]⟩)) (.leaf ⟨[13,19,74,116,161,1926],0xb0ac918873624cb753845473ac234579b8a291c6057986a9abc,[0xcaa9847621530,0xcca9785621430,0xd1a9876251430,0xc0a9781654320,0xcca7985621430,0xd1a8976251430,0xc0a7981654320,0xcc7a985621430,0xd18a976251430,0xc07a981654320]⟩)) (.node (.node (.leaf ⟨[14,21,67,169,1842],0xb5aa908273ca162345c58846c43865ba3245689a91b7068c79abc,[0x80a9874631520,0x81a9874365021,0x82a9853764021,0x83a9863725410,0x84a9683754021,0x85a9683751420,0x7ca9648753021,0x86a9752864310,0x84a6983754021,0x85a6983751420,0x7ca6948753021,0x86a7952864310,0x846a983754021,0x856a983751420,0x7c6a948753021,0x867a952864310]⟩) (.leaf ⟨[7,41,50,74,81,140,276,2016],0xb0a199827a6357493683756c42867961587b5067a9cba89abc,[0x159a7986510432,0x1597a986510432]⟩)) (.leaf ⟨[21,26,38,41,67,204,1904],0xb0a395817346a6c5894a238ac6298b41659c7056ab7589abc,[0x112a9876543210,0x112a9876453201,0x112a8976543210,0x112a8976453201,0x1128a976543210,0x1128a976453201]⟩))) (.node (.node (.node (.leaf ⟨[11,21,102,952],0x9ba219cb83471264397c5834ca53b58274c967185b946057a896abc,[0x46a9863754210,0x46a9683754210,0x46a6983754210,0x476a987541032,0x476a987514302,0x486a987154320,0x497a983654210,0x4a7a983650421,0x4a7a983605241,0x4b7a958643210,0x4c7a948653201,0x4c7a948635021,0x4d8a963754210,0x4b7a598643210,0x4c7a498653201,0x4c7a498635021,0x4d8a693754210,0x4b75a98643210,0x4c74a98653201,0x4c74a98635021,0x4d86a93754210]⟩) (.leaf ⟨[21,26,38,41,131,324,584,1968],0xb1a8998372635c57a487325a4275985147c9605b7a6cb89abc,[0x153a9847651032,0x158798a6541032,0x15d8a974652130,0x15d8a974562103]⟩)) (.leaf ⟨[13,22,42,49,67,1988],0xb0ac9288796354bc6774136ac632479b8a2841769c5067ab589abc,[0x101a9875631420,0x104a9876532410,0x104a9786532410,0x104a7986532410,0x1047a986532410]⟩)) (.node (.node (.leaf ⟨[11,21,97,134,1848],0xbca5998a70cb861ba2354743c235462b13508012347c8103458699ab,[0x95a9873652140,0x95a9873625410,0xaca9853671420,0xaca9853617240,0x9ca9782564310,0x9ca9782546130,0xafa9638754210,0xb3a9843765210,0x9ca7982564310,0x9ca7982546130,0xafa6938754210,0xb3a8943765210,0x9c7a982564310,0x9c7a982546130,0xaf6a938754210,0xb38a943765210]⟩) (.leaf ⟨[35,56,69,74,134,145,265,276,2016],0xb3a19a887c695241394325c7256a85167b860784c9a9abbc,[0x177a9675832140,0x177a9867524310,0x1779a675832140,0x1779a867524310]⟩)) (.leaf ⟨[21,26,41,70,131,352,1932],0xb0a19a887263457513454273a89c3992b417c5860587b6c9aabc,[0x124a9847315620,0x124a9843716502,0x133a8976253401,0x130a8976304521,0x133a8972654310,0x130a8973605412,0x1338a976253401,0x1308a976304521,0x1338a972654310,0x1308a973605412]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,114,1923],0xb8a190837261034750426942315634251780423560817519aa0536bcc,[0x2ca9827615043,0x2ca9827610543,0x2ca9827165043,0x2ca9827160543,0x2ca9821765043,0x2ca9821760543,0x2ca9287615043,0x2ca9287610543,0x2ca9287165043,0x2ca9287160543,0x2ca9281765043,0x2ca9281760543,0x2ca2987615043,0x2ca2987610543,0x2ca2987165043,0x2ca2987160543,0x2ca2981765043,0x2ca2981760543,0x2c2a987615043,0x2c2a987610543,0x2c2a987165043,0x2c2a987160543,0x2c2a981765043,0x2c2a981760543]⟩) (.leaf ⟨[21,26,38,97,131,265,588,1968],0xb1aa938c7263544594a7395c5279b81457c608768a9babc,[0x14fa9783654210,0x1519a873654210]⟩)) (.leaf ⟨[14,21,41,131,321,1650],0xb0a593892173a4965c56b74ac237456b9425678a9a1b80678c9abc,[0xdca9847631520,0xdca9847365120,0xe1a9843765120,0xe1a9843671520,0xe1a9587621430,0xe1a9587264130,0xe8a9538764120,0xe8a9538671420,0xeaa9638725410,0xeaa9638274510,0xe3a8937654120,0xe3a8937561420,0xeda8497653120,0xeda8497561320,0xeea9528764310,0xe38a937654120,0xe38a937561420,0xed8a497653120,0xed8a497561320,0xee9a528764310]⟩)) (.node (.node (.leaf ⟨[19,37,73,142,1904],0xb1ac928a73bc46535494683654cb62845ca51486ba70569879abc,[0x91a9847653210,0x91a8947653210,0x918a947653210]⟩) (.leaf ⟨[19,28,37,42,137,262,577,1090,1968],0xb8a19083726717549406347154203585124a053c3b6201a8,[0x175a9874563120,0x1759a784561302]⟩)) (.leaf ⟨[35,69,134,265,530,1052,2016],0xb2aa90897c63514235a83567b728696157895067894cbaabc,[0x11ba8974652301,0x11ba9847625310]⟩))) (.node (.node (.node (.leaf ⟨[19,37,200,1806],0xb8a0928371241634075213899403568a63024257151024c04519a8cbb7,[0x5ba9876210543,0x63a9872615043,0x63a9872165403,0x69a9872106543,0x63a9827615043,0x63a9827165403,0x69a9827106543,0x5ca9587216430,0x6ba9281765430,0x6fa9482706531,0x6fa9482076351,0x6ba9218765430,0x6fa9428706531,0x6fa9428076351,0x5ca5987216430,0x6ba2981765430,0x6fa4982706531,0x6fa4982076351,0x6ba2918765430,0x6fa4928706531,0x6fa4928076351,0x5c5a987216430,0x6b2a981765430,0x6f4a982706531,0x6f4a982076351,0x6b2a918765430,0x6f4a928706531,0x6f4a928076351]⟩) (.leaf ⟨[22,25,35,104,133,268,578,1968],0xb1aa928c7362948594a7384542387b5147896057c86ba9cabc,[0x155a9847651302,0x168a9782651430,0x162798a6541302,0x16f89a74562310,0x1709a874653012]⟩)) (.leaf ⟨[35,69,138,276,536,2016],0xb0a8918c796a564257b2365c732756985137689a40567a894acbbc,[0xfca7698231054,0xfca7962813504,0xfca9726815340,0xfca9278651430,0xfca2987654103,0x1005a987643102,0x10059a78641320,0x10057698a21043,0x100597a6814230,0x1005796a812403]⟩)) (.node (.node (.leaf ⟨[14,19,37,73,2032],0xb1a2998a7566574836524ba328765b9417856a9c05678c9abc,[]⟩) (.leaf ⟨[35,52,69,74,137,146,268,273,518,2016],0xb1a29a8c736859456c4367a872965179608b487ca9babc,[0x17da9867532410,0x17ea9876543210]⟩)) (.leaf ⟨[7,25,42,52,193,322,1932],0xb1ac9288736917532cb45423ac793ca284175986057986ba9abc,[0x123a9847615302,0x123a9487165320,0x126a7896524301,0x126a7986254310,0x143a9873625410,0x143a9783265401,0x1267a896524301,0x1267a986254310,0x1439a873625410,0x1439a783265401]⟩))))

private def subTree_8 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,249],0x6ab921ba98c4037735060c37535764416c3108a2546c7892b16c40557c4023,[0x19a9487652301,0x19a9487652031,0x19a9487625301,0x19a9487625031,0x19a9487265301,0x19a9487265031,0x19a9482765301,0x19a9482765031,0x19a9428765301,0x19a9428765031,0x19a4987652301,0x19a4987652031,0x19a4987625301,0x19a4987625031,0x19a4987265301,0x19a4987265031,0x19a4982765301,0x19a4982765031,0x19a4928765301,0x19a4928765031,0x1aa4398765210,0x1ba4398765201,0x1ba4398765021,0x1ca5498761320,0x1ca5498716320,0x1ca5498176320,0x1ca5491876320,0x1ca5419876320,0x194a987652301,0x194a987652031,0x194a987625301,0x194a987625031,0x194a987265301,0x194a987265031,0x194a982765301,0x194a982765031,0x194a928765301,0x194a928765031,0x1a4a398765210,0x1b4a398765201,0x1b4a398765021,0x1c5a498761320,0x1c5a498716320,0x1c5a498176320,0x1c5a491876320,0x1c5a419876320,0x1a43a98765210,0x1b43a98765201,0x1b43a98765021,0x1c54a98761320,0x1c54a98716320,0x1c54a98176320,0x1c54a91876320,0x1c54a19876320,0x1d543a9876210]⟩) (.leaf ⟨[21,26,41,70,193,290,1932],0xb0a19a8c74635935824724735a8983c92b514786058796cbaabc,[0x149a9782105643,0x12ca9857104632,0x12ca9581706423,0x132a7986543210,0x137a7896204531,0x137a7982605413,0x144a7891064532,0x1327a986543210,0x1377a896204531,0x1377a982605413,0x1447a891064532]⟩)) (.leaf ⟨[13,35,81,138,278,1764],0xb8a190834376261752940213631054874251230a04572ba986c,[0xcba9876431520,0xcca9578361420,0xd1a9683751420,0xc0a9528764310,0xd2a8976531420,0xc4a8597643210,0xd3a9578641320,0xd28a976531420,0xc48a597643210,0xd39a578641320]⟩)) (.node (.node (.leaf ⟨[21,41,67,142,1842],0xb0aa9384762a16234595c884b963845ca52486bac170569879abc,[0x81a9874621530,0x81a9874265130,0x87a9863715420,0x87a9863174520,0x88a9783654120,0x88a9783561420,0x7da9748653210,0x89a9852764310,0x88a7983654120,0x88a7983561420,0x7da7948653210,0x89a8952764310,0x887a983654120,0x887a983561420,0x7d7a948653210,0x898a952764310]⟩) (.leaf ⟨[7,41,52,74,81,140,146,2016],0xb9a09a81726356452373254c82765b41876950687acb99aabc,[0x164a9876510432,0x164a8976510432,0x1648a976510432]⟩)) (.leaf ⟨[21,26,38,41,67,204,1968],0xb1ac958a7364b785c94a238ac7298b41759c6057ab6589abc,[]⟩))) (.node (.node (.node (.leaf ⟨[14,19,101,1929],0xb2a09a8975634bc3587241452387c839ba42785b961457a89c06abc,[0x4ea9876530421,0x4ea9875630421,0x4fa9857634021,0x48a9857364201,0x50a9867425310,0x48a9853764201,0x50a9864725310,0x4fa9587634021,0x48a9587364201,0x50a9687425310,0x48a9583764201,0x50a9684725310,0x4fa5987634021,0x48a5987364201,0x50a6987425310,0x48a5983764201,0x50a6984725310,0x4f5a987634021,0x485a987364201,0x506a987425310,0x485a983764201,0x506a984725310]⟩) (.leaf ⟨[19,28,38,69,137,266,545,1520],0xb1a392c84275a6c8594a73568c42786c51678b60873b9a9abc,[0x15aa7985643210,0x15ea7985641230,0x15fa7958642310,0x160a7958643120,0x15ea7698543021,0x161a6798543201,0x16296a87543021,0x163a6978541320]⟩)) (.leaf ⟨[11,21,50,76,97,1926],0xb3a49a8c7062543157324748235c234758b982c91b60587a69aabc,[0xe5a9875621430,0x105a9875261430,0x105a9872516340,0xe5a9785621430,0x105a9785261430,0x105a9782516340,0xe5a7985621430,0x105a7985261430,0x105a7982516340,0xe57a985621430,0x1057a985261430,0x1057a982516340]⟩)) (.node (.node (.leaf ⟨[11,38,69,145,1848],0xb8a092837124163458750294063594201365751230976c04513cbab8,[0xa9a9873625401,0xa4a9847652130,0xb1a9842765310,0xaaa9853761420,0xb2a9853176240,0xb0a9683574210,0x9ca9528674301,0xb4a9738654120,0xb5a9842765130,0xb0a6983574210,0x9ca5928674301,0xb4a7938654120,0xb5a8942765130,0xb06a983574210,0x9c5a928674301,0xb47a938654120,0xb58a942765130]⟩) (.leaf ⟨[35,56,70,73,133,146,273,524,2016],0xb1a29a8c786953496c435287265a8517869608b4c7a9abbc,[0x173a9687532410,0x1788a976542310,0x1799a857624130]⟩)) (.leaf ⟨[13,22,42,67,145,289,1988],0xb1a394897c6853467746238c234768b9a2951867c60785ba9abc,[0x122a9874632510,0x12aa9874326510,0x12aa9578621430,0x12ba9876531420,0x13ca9876325410,0x12b9a876531420,0x13c9a876325410]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,57,1986],0xb9ac9a807366543ca924863c7435768c12345687a97189a506879abbc,[0x2ea9874652031,0x2ea9874625031,0x2ea9874265031,0x2ea9847652031,0x2ea9847625031,0x2ea9847265031,0x2ea9487652031,0x2ea9487625031,0x2ea9487265031,0x2ea4987652031,0x2ea4987625031,0x2ea4987265031,0x2e4a987652031,0x2e4a987625031,0x2e4a987265031]⟩) (.leaf ⟨[37,50,70,73,145,266,540,2016],0xb1a29a8c786953496c7359a6279b4167850867948cababc,[0x150a7986543210,0x1517a986543210]⟩)) (.leaf ⟨[13,19,42,134,321,1652],0xb4ac90893173a496565cb746c237456b9a2b81567c5067898a9abc,[0xdda9857632410,0xdca9857364210,0xe2a9854670321,0xe0a9587631420,0xe9a9548670321,0xeba9658724310,0xeca9658374201,0xe3a6947853210,0xe4a7948560321,0xeda7498653201,0xefa8497651320,0xf0a9548763210,0xe36a947853210,0xe47a948560321,0xed7a498653201,0xef8a497651320,0xf09a548763210]⟩)) (.node (.node (.leaf ⟨[14,21,41,67,946],0xbac399183971265344c58874c783245b9642758a9ab156087c69abc,[0x92a9874631520,0x92a9874365120,0x93a9873654120,0x93a9873561420,0x93a9783654120,0x93a9783561420,0x93a7983654120,0x93a7983561420,0x947a986521430,0x947a986254130,0x957a984653120,0x957a984561320,0x967a984625310,0x967a984263510,0x978a967543210,0x988a967543021,0x988a967450321,0x998a972654310,0x978a697543210,0x988a697543021,0x988a697450321,0x998a792654310,0x9786a97543210,0x9886a97543021,0x9886a97450321,0x9987a92654310]⟩) (.leaf ⟨[21,26,38,41,131,321,578,1036,1968],0xb0a8918973645c57a482375ca4257b97159607a68cb89abc,[0x1748a974653210,0x1748a974562310]⟩)) (.leaf ⟨[19,28,37,42,70,73,1008],0x7ba109018927cb68c5a84243ac849267c6517ba56089b3789abc,[0x11f8a976543210,0x11f8a975643201,0x11f8a975463021,0x11f8a974560321,0x11f8a796543210,0x11f8a795643201,0x11f8a795463021,0x11f8a794560321,0x11f87a96543210,0x11f87a95643201,0x11f87a95463021,0x11f87a94560321]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,1985],0xb3a29c887a675163a2946521305301629c742b713c80123a67810849ab,[0x70a9876542310,0x5fa9874652031,0x5fa9874625301,0x61a9875621430,0x66a9875462310,0x66a9875426130,0x5fa9847652031,0x5fa9847625301,0x61a9857621430,0x66a9857462310,0x66a9857426130,0x5fa9487652031,0x5fa9487625301,0x61a9587621430,0x66a9587462310,0x66a9587426130,0x5fa4987652031,0x5fa4987625301,0x61a5987621430,0x66a5987462310,0x66a5987426130,0x5f4a987652031,0x5f4a987625301,0x615a987621430,0x665a987462310,0x665a987426130]⟩) (.leaf ⟨[13,22,67,145,266,545,1058,1988],0xb4a39a8c7860534914386c723746b8a92a517860875cb99abc,[0x166a9876432510,0x157a9874632510,0x161978a4362510,0x16179a84326501,0x16ea8957362410,0x16e8a597326401,0x163a5987632410,0x1635a897623401]⟩)) (.leaf ⟨[21,26,38,41,67,1996],0xb1a8928a7367534b6c642379a8c39241769c5067ab589abc,[0x10ea9876215430,0x10fa9876325410,0x10fa9786325410,0x10fa7986325410,0x10f7a986325410]⟩)) (.node (.node (.leaf ⟨[19,37,74,140,2032],0xb8a09189776c5a4236597852476893178569a4056789a3cbbc,[0xbaa9486753102,0xbaa9487651320,0xbaa4986753102,0xbaa4987651320,0xba4a986753102,0xba4a987651320]⟩) (.leaf ⟨[35,52,69,74,137,146,262,529,1036,2016],0xb0a19a8c726953495c8356a772685187607b4c89a9babc,[0x17ea9867523401]⟩)) (.leaf ⟨[25,37,70,104,131,274,1932],0xb1aa9c84736245b75324c24735898392a5147896058796baacbc,[0x12ca9847215630,0x134a9843716502,0x12da9381675420,0x136a7985164302,0x13ea8976214530,0x133a7981564320,0x144a9782615403,0x1367a985164302,0x13e8a976214530,0x1337a981564320,0x1449a782615403]⟩))))

private def subTree_9 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,504],0x8c0ba99148ab2725b602a569347683176254ab8943716598ba34507689abcc,[0x1ba2987651430,0x1ba2987651403,0x1ba2987651043,0x1ba2987615430,0x1ba2987615403,0x1ba2987615043,0x1ba2987165430,0x1ba2987165403,0x1ba2987165043,0x1ba2981765430,0x1ba2981765403,0x1ba2981765043,0x1ba2918765430,0x1ba2918765403,0x1ba2918765043,0x1ba2198765430,0x1ba2198765403,0x1ba2198765043,0x1b2a987651430,0x1b2a987651403,0x1b2a987651043,0x1b2a987615430,0x1b2a987615403,0x1b2a987615043,0x1b2a987165430,0x1b2a987165403,0x1b2a987165043,0x1b2a981765430,0x1b2a981765403,0x1b2a981765043,0x1b2a918765430,0x1b2a918765403,0x1b2a918765043,0x1b2a198765430,0x1b2a198765403,0x1b2a198765043,0x1e43a98765210,0x1e43a98765201,0x1e43a98765021,0x1d21a98760543,0x1d21a98706543,0x1d21a98076543,0x1d21a90876543,0x1d21a09876543,0x1d210a9876543]⟩) (.leaf ⟨[13,22,81,138,289,546,1988],0xb8a09a837c64536914283c723746b8992a614785067895cbaabc,[0x14aa9867210543,0x13ea9874160532,0x13ea8947106523,0x130a9587610432,0x130a5978601423,0x1386a987543210,0x13b6a978510432,0x1466987a250431,0x146689a7205413]⟩)) (.leaf ⟨[7,58,73,145,292,1986],0xb9a09c82786152c49743a6c63487c32746b89a15067b85a9abc,[0xcca9873625041,0xcca9837652041,0xd3a7986542130,0xd3a7968524130,0xc4a6987154320,0xd37a986542130,0xd37a968524130,0xc46a987154320]⟩)) (.node (.node (.leaf ⟨[19,37,78,137,1904],0xb2a199847123c65a5834a83654cb62845c951486b97056a879abc,[0x82a9837625140,0x82a9837265410,0x8aa9728653410,0x8aa9728563140,0x8aa7928653410,0x8aa7928563140,0x8a7a928653410,0x8a7a928563140]⟩) (.leaf ⟨[7,42,49,73,84,146,268,2016],0xb0a1998a726657423583456c32768941876a50687bca9b9abc,[0x165a7895610432,0x1657a895610432]⟩)) (.leaf ⟨[21,26,38,41,67,396,1776],0xb0ac9384b1796585ca47238ac7298b41769c5067ab3689abc,[0x113a8697543210,0x113a8697453201,0x1138a697543210,0x1138a697453201]⟩))) (.node (.node (.node (.leaf ⟨[19,37,78,1929],0xb8a190837263415752340894025176631a42153685140289c09bca3,[0x4ea9876321540,0x51a9875216430,0x47a9847625031,0x47a9847265301,0x52a9857216430,0x4aa9854716320,0x4aa9854176230,0x47a9487625031,0x47a9487265301,0x52a9587216430,0x4aa9584716320,0x4aa9584176230,0x47a4987625031,0x47a4987265301,0x52a5987216430,0x4aa5984716320,0x4aa5984176230,0x474a987625031,0x474a987265301,0x525a987216430,0x4a5a984716320,0x4a5a984176230]⟩) (.leaf ⟨[19,28,37,73,262,522,1008,1153],0xb3a09218cc7265954a4973865c42678c51768b6087b3a99abc,[0x161698a7543210,0x16268a97541230,0x161689a5742310,0x1626a895742130,0x163685a7940231,0x163658a9742031]⟩)) (.leaf ⟨[13,26,35,81,134,1892],0xb9ac9a8173ac365654742536c237658a982a41876c50687bb99abc,[0x102a9867352410,0x105a9867325401,0x105a9864750321,0xe8a9748653210,0x106a9758640321,0x10aa9857614302,0xe8a7948653210,0x106a7958640321,0x10aa8957614302,0xe87a948653210,0x1067a958640321,0x10a8a957614302]⟩)) (.node (.node (.leaf ⟨[7,25,42,196,1904],0xb8a0928370211675494663140524231560751234807a0453971ca9bc,[0xaaa9827615403,0xaaa9827165430,0xb0a9487651032,0xb5a9648753210,0xb5a9648573201,0xb3a9738650421,0xb0a4987651032,0xb5a6948753210,0xb5a6948573201,0xb3a7938650421,0xb04a987651032,0xb56a948753210,0xb56a948573201,0xb37a938650421]⟩) (.leaf ⟨[35,52,69,74,134,152,265,529,2016],0xb0a1928a7c695345697325a4267c851867a607b489c9babc,[0x177a9687523401,0x177a6985732041,0x1798a965742031,0x17989a67524301]⟩)) (.leaf ⟨[11,28,49,69,134,290,1992],0xb3a1998c746852367247638ca3972846c61478950687b5ba9abc,[0x122a9875624301,0x12ba6879524301,0x13ca8976354021,0x12b6a879524301,0x13c8a976354021]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,21,486],0x31ba95908cb279c4663751684235c2453687ba87c2978b1945a07689abc,[0x2fa9876521430,0x2fa9875621430,0x2fa9857621430,0x2fa9587621430,0x30a5987642031,0x30a5987624301,0x31a5987621430,0x32a6987354210,0x33a6987451320,0x33a6987415230,0x32a6983754210,0x33a6984751320,0x33a6984715230,0x32a6938754210,0x33a6948751320,0x33a6948715230,0x32a6398754210,0x33a6498751320,0x33a6498715230,0x305a987642031,0x305a987624301,0x315a987621430,0x326a987354210,0x336a987451320,0x336a987415230,0x326a983754210,0x336a984751320,0x336a984715230,0x326a938754210,0x336a948751320,0x336a948715230,0x326a398754210,0x336a498751320,0x336a498715230,0x3465a98743210,0x3554a98763201,0x3554a98736021,0x3665a98741320,0x3665a98714230,0x3776a98354210,0x3776a93854210,0x3776a39854210,0x37763a9854210]⟩) (.leaf ⟨[21,26,35,108,137,321,518,1968],0xb0a1928a736845c594a734ac527ab41579c609768b89abc,[0x150a9854762310,0x152a8974653210]⟩)) (.leaf ⟨[7,26,41,81,388,1762],0xb0a59183cc7a64259647253c432765c324657a991a805b768b9abc,[0xdda9876425031,0xdda9874652031,0xe7a9687214530,0xe7a9682741530,0xe4a6987542130,0xe4a6985724130,0xeea8597643210,0xf0a8597630421,0xf0a8596703421,0xe46a987542130,0xe46a985724130,0xee8a597643210,0xf08a597630421,0xf08a596703421]⟩)) (.node (.node (.leaf ⟨[11,21,70,161,888],0xba129cb8237494c65695854ca63b382546c9741658b95708697aabc,[0x93a9847652130,0x93a9847625310,0x9aa9837654210,0x9aa9837645120,0x9aa8937654210,0x9aa8937645120,0x987a985642130,0x987a985624310,0x9b8a976254310,0x9b8a976245130,0x977a981654320,0x9c8a937654210,0x9c8a937645120,0x9d8a937561420,0x9d8a937516240,0x9e8a941765320,0x9f9a687543210,0xa09a785643210,0xa09a785634120,0xa19a837654210,0x9f96a87543210,0xa097a85643210,0xa097a85634120,0xa198a37654210]⟩) (.leaf ⟨[28,37,42,70,73,131,273,530,2016],0xb0a192897a6c534687973569b42786a518760974bac89abc,[]⟩)) (.leaf ⟨[21,26,38,41,67,140,1008],0x3ba219cb81279468c5a84753a6c69257b47169c5607ab3889abc,[0x1208a976543021,0x1208a976450321,0x1208a967542130,0x1208a967452103,0x1219a786542130,0x1219a786452103,0x1219a768543021,0x1219a768450321,0x12197a86542130,0x12197a86452103,0x12197a68543021,0x12197a68450321]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,1992],0xb9a69a8c78675b30145460123c4367127b43c8012734a82034967859ab,[0x70a9876430521,0x65a9875624301,0x65a9875264310,0x71a9876435021,0x65a9857624301,0x65a9857264310,0x71a9867435021,0x65a9587624301,0x65a9587264310,0x71a9687435021,0x65a5987624301,0x65a5987264310,0x71a6987435021,0x655a987624301,0x655a987264310,0x716a987435021]⟩) (.leaf ⟨[11,28,69,145,289,518,1058,1992],0xb1a29a8c7864563774236c893a32794c5176ba6087598b9abc,[0x157a8975634210,0x16ba9875436120,0x16ca9857364120,0x161a7589624301,0x170a6987435210]⟩)) (.leaf ⟨[13,22,35,81,138,2020],0xb8a190837267594605136374150242510324a01234b876a9,[0x10fa9876512430,0x110a9876531420,0x110a8976531420,0x1108a976531420]⟩)) (.node (.node (.leaf ⟨[35,69,137,273,542,2016],0xb0a19c8273685a4c6577365cb9276ca5197ba6087489abc,[]⟩) (.leaf ⟨[35,44,73,84,138,145,261,518,1042,2016],0xb0a19a8c726359456a8356c77268517b607848a9b9cabc,[0x17ca9675831240,0x17ea8975640231]⟩)) (.leaf ⟨[13,22,67,161,290,536,1988],0xb0a39a8c7864536914863c723746b892a6147895068795acbabc,[0x137a9874261530,0x137a9784216503,0x12fa9837651402,0x12fa9387615420,0x13a698a7541302,0x13a69a87514320,0x1468a967251430,0x1468a697215403]⟩))))

private def subTree_10 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[31,2017],0xb9a79081756c56423a98723659a78327856a94156789aa0bc,[]⟩) (.leaf ⟨[19,28,41,69,134,290,1992],0xb0a19a89746253467347658a98372856c61578950687bcba9abc,[0x147a9875416320,0x149a9867305421,0x13ca7986254031,0x14aa7896315420,0x13c7a986254031,0x14a7a896315420]⟩)) (.leaf ⟨[13,35,81,134,282,2016],0xb0a19a837966574236823768ba4285679bc1578506879c9aabc,[0xcda9876435120,0xd4a8976534120,0xd48a976534120]⟩)) (.node (.node (.leaf ⟨[7,50,92,137,1889],0xb3a199857234c6985664823c23685c4256b8971456a89a097babc,[0x83a9847265031,0x87a9832756401,0x7ca9587641302,0x8ba9628745301,0x86a9638754021,0x8ca9738605421,0x7ca5987641302,0x8ba6928745301,0x86a6938754021,0x8ca7938605421,0x7c5a987641302,0x8b6a928745301,0x866a938754021,0x8c7a938605421]⟩) (.leaf ⟨[7,41,50,81,138,268,532,2016],0xb0a199827a6657435883567c32768941876b50687acba99abc,[0x1666a978510432]⟩)) (.leaf ⟨[13,22,35,81,138,228,1848],0xb1a399827643563a4c584ca3b6295a41865c70586b7899abc,[0x116a9873645201,0x116a9837654210,0x116a8973645201,0x116a8937654210,0x1168a973645201,0x1168a937654210]⟩))) (.node (.node (.node (.leaf ⟨[11,37,86,1944],0xb9ac9a8372635c9158236474c837a62785c9514768940567a89babc,[0x51a9874260531,0x53a9857264301,0x49a9852764310,0x54a9864175230,0x53a9587264301,0x49a9582764310,0x54a9684175230,0x53a5987264301,0x49a5982764310,0x54a6984175230,0x535a987264301,0x495a982764310,0x546a984175230]⟩) (.leaf ⟨[19,28,38,74,97,133,265,1968],0xb0aa928c71623453594a73548c82475c41857b60786a9b9abc,[0x164a9783654120,0x165a9873654120,0x1659a873654120]⟩)) (.leaf ⟨[7,25,42,97,148,1986],0xb0a1998c7a6751234348567c237856c425678b98195067a8ba9abc,[0x102a9874652031,0x106a9687542130,0xe9a9786254130,0x10aa9786214530,0x106a6987542130,0xe9a7986254130,0x10aa7986214530,0x1066a987542130,0xe97a986254130,0x10a7a986214530]⟩)) (.node (.node (.leaf ⟨[35,69,137,273,1566],0xb5a49a8bc379521672342536489c4657635cb726ca917ba806789abc,[0x97a9873261540,0x97a9783216540,0x97a9837265140,0x97a9738215640,0x97a9832765410,0x97a9732815460,0xafa9832176540,0x97a9387256140,0x97a9378251640,0x97a9382756410,0x97a9372851460,0xafa9382167540,0x97a9328754610,0x97a9327854160,0xafa9328165740,0xafa9321865470,0x9fa7982165430,0x9fa7928164530,0x9fa7921864350,0x9fa7298146530,0x9fa7291846350,0x9fa7219843650,0x9f7a982165430,0x9f7a928164530,0x9f7a921864350,0x9f7a298146530,0x9f7a291846350,0x9f7a219843650]⟩) (.leaf ⟨[35,52,69,74,137,273,518,1048,2016],0xb1a7928a7c695345898365a4296c751796a608b4c879babc,[0x178a9867523401,0x178a9685732041]⟩)) (.leaf ⟨[11,21,50,76,161,321,1926],0xb5a49a8c736954752348147835c234758b982c91b608a679aabc,[0x123a9857612430,0x12da9842617350,0x123a9586721340,0x12da9486271530,0x12ea9785621430,0x135a9876251430,0x135a9782615340,0x13da9872156430,0x12e9a785621430,0x1359a876251430,0x1359a782615340,0x13d9a872156430]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,993],0x2ba4599181b7c76865304ba6910c3145ba782cba1059591034abc2a30276,[0x30a9876352410,0x30a9876352140,0x30a9876325410,0x30a9876325140,0x30a9873652410,0x30a9873652140,0x30a9873625410,0x30a9873625140,0x30a9837652410,0x30a9837652140,0x30a9837625410,0x30a9837625140,0x30a9387652410,0x30a9387652140,0x30a9387625410,0x30a9387625140,0x30a3987652410,0x30a3987652140,0x30a3987625410,0x30a3987625140,0x385a987642310,0x385a987642130,0x385a987624310,0x385a987624130,0x356a987254310,0x356a987254130,0x356a987231540,0x356a987213540,0x356a982754310,0x356a982754130,0x356a982731540,0x356a982713540,0x356a928754310,0x356a928754130,0x356a928731540,0x356a928713540,0x356a298754310,0x356a298754130,0x356a298731540,0x356a298713540,0x3562a98754310,0x3562a98754130,0x3562a98731540,0x3562a98713540]⟩) (.leaf ⟨[22,35,81,108,133,265,522,1968],0xb0a891827364b5cc5947385ba275b41579860976ac89abc,[0x14ca9853764210,0x150a9682753410,0x1528a972654310]⟩)) (.leaf ⟨[19,37,73,134,266,1008],0x7ba019908127c468c5ab429346784825679c6517895608793baabc,[0xdea9876543210,0xf1a9876543210,0xf29a876543210,0xef9a867534210,0xef9a685732410,0xed9a768254301,0xf39a785361420,0xed9a672853401,0xf39a873564120,0xed9a827654310,0xf39a537861402,0xed9a286753410,0xf39a358764102,0xf4a7986543210,0xf4a7659843201,0xf5a9867543210,0xf5a9685742310]⟩)) (.node (.node (.leaf ⟨[11,21,38,193,1848],0xb6a49285792106239c53484c5a3b8128546c9314658b97058697aabc,[0x95a9874652031,0x95a9874625301,0x95a9847652031,0x95a9847625301,0x9ca9683574201,0x9ca9683547021,0x9ca9638574201,0x9ca9638547021,0x9ca6983574201,0x9ca6983547021,0x9ca6938574201,0x9ca6938547021,0x9c6a983574201,0x9c6a983547021,0x9c6a938574201,0x9c6a938547021]⟩) (.leaf ⟨[19,28,37,70,162,193,265,522,1904],0xb1a29a837954c64594a83265c62485c5186706b7a98b9abc,[0x173a9836574120,0x173a8935674102,0x1748a936574210,0x176a9847652310]⟩)) (.leaf ⟨[21,26,38,41,67,140,1904],0xb0a893817234a69c5694a634a5c52946b41659c7056ab7889abc,[0x122a9867542130,0x122a9867452103,0x122a8967542130,0x122a8967452103,0x1228a967542130,0x1228a967452103]⟩))) (.node (.node (.node (.leaf ⟨[19,37,74,1932],0xb8a19083726301475142089402517363984256512346a0a0453291cbbc,[0x66a9876210534,0x66a9872615043,0x71a9874206531,0x68a9837164502,0x69a9857316420,0x68a9831765420,0x69a9853714602,0x6ea9841076532,0x68a9387164502,0x69a9587316420,0x68a9381765420,0x69a9583714602,0x6ea9481076532,0x68a3987164502,0x69a5987316420,0x68a3981765420,0x69a5983714602,0x6ea4981076532,0x683a987164502,0x695a987316420,0x683a981765420,0x695a983714602,0x6e4a981076532]⟩) (.leaf ⟨[14,25,67,133,289,530,1060,1992],0xb4a09a8c7163568424396c793a72468a5167b960875b8c9abc,[0x1589a874635120,0x16aa9875426310,0x162a9847365201,0x16f9a857426130,0x1629a578624031]⟩)) (.leaf ⟨[19,37,73,134,266,2032],0xb7a09188796c5a423946784285679c6157895068793baabc,[0x110a9876543210,0x111a9876543210,0x1119a876543210]⟩)) (.node (.node (.leaf ⟨[13,22,35,209,330,1956],0xb4a19c8a756bc75834875c23548ba92a8195c6078b679abc,[0xbba9876512430,0xbca6987532410,0xbc6a987532410]⟩) (.leaf ⟨[35,52,69,74,140,146,262,521,1041,2016],0xb0aa9c81736752435c9356a782765187607b4989acbabc,[0x17c9a567823104]⟩)) (.leaf ⟨[14,35,69,137,273,530,2016],0xb1a3998a786c524935773256ba84287569b51678960784ac9abc,[0x12ba9786435210,0x12ba9768432510,0x13ca9764821530,0x13ca9746825130,0x142a9786534210,0x142a9768532410]⟩))))

private def subTree_11 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,1009],0x6ba879018527936c857c4243659a783524687a94b157689aa90bc,[0x1f3a987615402,0x1f3a987615042,0x1f3a987610542,0x1f3a987165402,0x1f3a987165042,0x1f3a987160542,0x1f3a981765402,0x1f3a981765042,0x1f3a981760542,0x1f3a918765402,0x1f3a918765042,0x1f3a918760542,0x1f3a198765402,0x1f3a198765042,0x1f3a198760542,0x1f31a98765402,0x1f31a98765042,0x1f31a98760542]⟩) (.leaf ⟨[11,37,70,145,274,524,2016],0xb9a09a817862564357873456ba932769c416789508679c8baabc,[0x14aa7968541320,0x14aa7695841302,0x14278a96534021,0x14ba7986542310]⟩)) (.leaf ⟨[11,38,69,145,312,1986],0xb0a1948c79685234c2476873846b324768c9a195068795ababc,[0xcea9847652130,0xd0a7986452130,0xd5a8976524130,0xc1a6987154320,0xd07a986452130,0xd58a976524130,0xc16a987154320]⟩)) (.node (.node (.leaf ⟨[11,21,161,326,1656],0xb0a1938bc27934c65659745ca36b42756c951678b98056798aabc,[0x84a9837652140,0x84a9837625410,0x8ba9528671430,0x8ba9528617340,0x8da7928564310,0x8da7928546130,0x7ea6398754210,0x8ea8419576320,0x8d7a928564310,0x8d7a928546130,0x7e6a398754210,0x8e8a419576320]⟩) (.leaf ⟨[7,41,74,140,273,530,1044,2016],0xb0a1928a736459435763785c7256ba815769506789c8ba9abc,[]⟩)) (.leaf ⟨[21,26,35,73,134,300,1776],0xb1a3928bc673764c594aa345c526ab41765c80576b8799abc,[0x116a9785642301,0x116a9758643210,0x119a8697543210,0x119a8679542301,0x1198a697543210,0x1198a679542301]⟩))) (.node (.node (.node (.leaf ⟨[19,37,201,1806],0xb4ac9a8075bc2695435826471423568963cb928ca819ba706897abc,[0x4fa9876321540,0x47a9873625140,0x47a9873265410,0x53a9873216540,0x47a9837625140,0x47a9837265410,0x53a9837216540,0x55a9587216430,0x4ca9582716430,0x4ca9582176340,0x4ca9528716430,0x4ca9528176340,0x55a5987216430,0x4ca5982716430,0x4ca5982176340,0x4ca5928716430,0x4ca5928176340,0x555a987216430,0x4c5a982716430,0x4c5a982176340,0x4c5a928716430,0x4c5a928176340]⟩) (.leaf ⟨[19,28,38,69,137,289,522,2000],0xb9a193847c6752368a4923497c82746c51679b608758ba9abc,[0x165a9875461230,0x166a8967451320]⟩)) (.leaf ⟨[13,22,49,74,224,1923],0xb0a89a83716543753242473c58432758b962457a98c1990b6caabc,[0xe6a9826710543,0xe7a9785610432,0xeca9786145032,0xf8a9784160532,0xeca9781654023,0xf8a9781406523,0xe7a7985610432,0xeca7986145032,0xf8a7984160532,0xeca7981654023,0xf8a7981406523,0xe77a985610432,0xec7a986145032,0xf87a984160532,0xec7a981654023,0xf87a981406523]⟩)) (.node (.node (.leaf ⟨[7,73,145,290,1596],0xb8a190832371042604787561946563524215351239a04c04592cbab7,[0x98a9873625401,0x98a9837652401,0xb0a9832765401,0x99a9843765120,0x9ea9832165740,0xa6a9483765120,0xada9482715630,0xa6a9438756120,0xada9428751630,0xb3a9421865730,0xa0a5982764310,0xa0a5928746310,0xa1a7921854630,0x9fa4298765310,0xb6a8392765410,0xb6a8329756410,0xa05a982764310,0xa05a928746310,0xa17a921854630,0x9f4a298765310,0xb68a392765410,0xb68a329756410]⟩) (.leaf ⟨[35,56,69,74,137,273,518,1044,2016],0xb1a2938a7c695743588356c4296a75167b960874c8a9abbc,[0x175a9867523401,0x17a9a685732041]⟩)) (.leaf ⟨[7,25,42,100,146,321,1932],0xb8a190837263047514609402573635421512348a04592c169a8b,[0x123a9837265410,0x134a9687214503,0x12fa7896254310,0x137a8976324501,0x135a7982564301,0x13ea9783614520,0x12f7a896254310,0x1378a976324501,0x1357a982564301,0x13e9a783614520]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,994],0xba129c189c7a36695564823c72437658c3b245678a97819a4506789abbc,[0x31a9876452031,0x31a9876425031,0x31a9874652031,0x31a9874625031,0x31a9847652031,0x31a9847625031,0x31a9487652031,0x31a9487625031,0x31a4987652031,0x31a4987625031,0x384a987652301,0x395a987642130,0x384a987625301,0x395a987624130,0x344a987265310,0x364a987365021,0x3a6a987341520,0x3a6a987314520,0x344a982765310,0x364a983765021,0x3a6a983741520,0x3a6a983714520,0x344a928765310,0x364a938765021,0x3a6a938741520,0x3a6a938714520,0x344a298765310,0x364a398765021,0x3a6a398741520,0x3a6a398714520,0x3442a98765310,0x3643a98765021,0x3a63a98741520,0x3a63a98714520]⟩) (.leaf ⟨[21,26,67,137,289,518,1068,2000],0xb0aa918c7462548934a836ac926ab71496c6087578b9abc,[0x151a9857462310]⟩)) (.leaf ⟨[19,41,74,133,262,1652],0xb8a190832370462671754294156310582427512390c04593cab4a6,[0xe2a9857632410,0xe1a9847265301,0xe2a9586732401,0xe1a9482765310,0xf6a9548762310,0xf7a9548726310,0xf8a9658374210,0xf8a9563874201,0xeda6937854201,0xf3a8947652310,0xeda6398754210,0xf3a8496752301,0xf9a9438765210,0xed6a937854201,0xf38a947652310,0xed6a398754210,0xf38a496752301,0xf99a438765210]⟩)) (.node (.node (.leaf ⟨[7,26,44,193,1841],0xb0a69584792a16239c53484c5236845c3254b689714568a9a097babc,[0x96a9874615032,0x96a9874165302,0x96a9847615032,0x96a9847165302,0x9da9583764201,0x9da9583674021,0x9ea9784650321,0x9da9538764201,0x9da9538674021,0x9ea9748650321,0x9da5983764201,0x9da5983674021,0x9ea7984650321,0x9da5938764201,0x9da5938674021,0x9ea7948650321,0x9d5a983764201,0x9d5a983674021,0x9e7a984650321,0x9d5a938764201,0x9d5a938674021,0x9e7a948650321]⟩) (.leaf ⟨[37,42,67,84,134,137,273,536,2016],0xb8a1938a7c6952436a7326942587a5167c8607b4c989babc,[0x173a9768542031,0x1758a967542130,0x1769a875624310]⟩)) (.leaf ⟨[13,22,35,74,81,164,1848],0xb9aa938073241623b545cc4683a62845a51486c70569b7989abc,[0x120a9783654021,0x123a9876453210,0x123a9876435201,0x124a9873654210,0x120a7983654021,0x123a8976453210,0x123a8976435201,0x124a8973654210,0x1207a983654021,0x1238a976453210,0x1238a976435201,0x1248a973654210]⟩))) (.node (.node (.node (.leaf ⟨[11,21,102,1976],0xb1a299837765439c584ca3b52874c941785b960457a896abc,[0x72a9863754210,0x72a9683754210,0x72a6983754210,0x726a983754210]⟩) (.leaf ⟨[21,26,67,137,262,548,1064,2000],0xb1a3978a7c62534994a8346742768a6148c75067b85cb99abc,[0x157a9784651032,0x16b9a867251403,0x16ba9687254130]⟩)) (.leaf ⟨[21,26,38,41,195,332,1968],0xb1ac92847364b75c84aa385c9258b5197c607ab6789abc,[]⟩)) (.node (.node (.leaf ⟨[19,37,74,393,646,1904],0xb1aa928375c6495c84b63458942965ac5169a7086978abbc,[0xbca9876543120,0xbd7a986541320]⟩) (.leaf ⟨[41,52,74,81,140,146,259,517,1030,2016],0xb0aa9c817563524375638579926c816a706b4789caabbc,[0x17c9a586710423,0x17ca5978610342,0x17c59a67810234]⟩)) (.leaf ⟨[25,35,69,134,266,532,2016],0xb8a190837267594362516312570420138512380a04521c7469bc,[0x12ba8976451032,0x12ba9874615302,0x14268a75942031,0x1426a879524301]⟩))))

private def subTree_12 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,2032],0xb9a89a80716253473654ba9862745ab895147698ba4056789abcc,[]⟩) (.leaf ⟨[19,28,37,73,134,266,2016],0xb0a1998a73645743658a9237468c2856761578b50687bca99abc,[]⟩)) (.leaf ⟨[22,42,69,137,305,1986],0xb0a19c8379685346c2483b743276895246789aa1607895acbbc,[0xbfa9873610542,0xbfa9837165042,0xd1a9487651032,0xd5a6987541032,0xc3a6978510432,0xc3a6987154032,0xd56a987541032,0xc36a978510432,0xc36a987154032]⟩)) (.node (.node (.leaf ⟨[11,38,145,325,1656],0xb0a19583c27934c65a56c64973ba32756c94156789a806798abbc,[0x85a9847652130,0x88a9832675401,0x7ca9387625401,0x8aa9328675401,0x86a9438761520,0x8ca9538176420,0x8da5928674301,0x8fa7938654120,0x7fa6398574201,0x90a8429765310,0x8d5a928674301,0x8f7a938654120,0x7f6a398574201,0x908a429765310]⟩) (.leaf ⟨[37,42,70,73,131,156,273,530,2016],0xb0a192857c6359438aa358c829b77169607a4cb689abc,[]⟩)) (.leaf ⟨[13,19,42,116,134,321,1944],0xb8a1958a736285253b7cc493b724ab41759c6057986a89abc,[0x112a9857364210,0x119a7896354210,0x11aa8973654201,0x1197a896354210,0x11a8a973654201]⟩))) (.node (.node (.node (.leaf ⟨[7,41,210,1820],0xb0ac918573ac3654a258634784c936c6298a416859a7045689a7bbc,[0x52a9874265031,0x52a9847265031,0x55a9487265301,0x4ba9482765310,0x56a9683174520,0x4ba9428765310,0x56a9638174520,0x55a4987265301,0x4ba4982765310,0x56a6983174520,0x4ba4928765310,0x56a6938174520,0x554a987265301,0x4b4a982765310,0x566a983174520,0x4b4a928765310,0x566a938174520]⟩) (.leaf ⟨[22,25,35,69,164,200,266,1904],0xb8a190837026267594563140423015512340a04521c78976b8,[0x167a9748562310,0x15ea8975641032,0x168a8945763120,0x169a9847563201,0x15e8a975641032,0x1688a945763120,0x1699a847563201]⟩)) (.leaf ⟨[7,42,52,73,145,1986],0xb0a4918c796851324c247638738246c324768b9a195068795baabc,[0xe5a9847652031,0xe9a9687452031,0xf6a9876521430,0xe8a9687154320,0xe9a6987452031,0xf6a8976521430,0xe8a6987154320,0xe96a987452031,0xf68a976521430,0xe86a987154320]⟩)) (.node (.node (.leaf ⟨[19,37,74,140,1008],0x8ba469138c075263759c474319c2012c578651bc923ab0861c5ab097,[0x9aa9486753102,0x9aa9487651320,0x9aa4986753102,0x9aa4987651320,0xb48a975643102,0xb48a976541320,0xad8a967513042,0xad8a965710324,0xad8a976153402,0xad8a956170234,0xad8a971654320,0xad8a951672043,0xad8a917564230,0xad8a915762403,0xb69a687543210,0xb69a685742301,0xb69a658472031,0xb69a654870213,0xb696a87543210,0xb696a85742301,0xb696a58472031,0xb696a54870213]⟩) (.leaf ⟨[21,42,82,97,131,265,518,1036,1968],0xb1a29c8a736549c859443587a72458b5187607869ab9abcc,[0x175a8953764210,0x175a9853672401,0x179a9783654120,0x179a7983561402]⟩)) (.leaf ⟨[22,25,37,104,131,322,1932],0xb0a19a8c73614575324b542378a99382941758a6057c86b9cabc,[0x124a9857216430,0x12ca9843706512,0x12ca9687205431,0x136a8976254301,0x130a7986215430,0x13da8972654310,0x13ea7983605412,0x1368a976254301,0x1307a986215430,0x13d8a972654310,0x13e7a983605412]⟩)))) (.node (.node (.node (.node (.leaf ⟨[13,50,963],0x2ba1697086870b6c45b9a88347b1a5c381072945206913ca71689107620a,[0x33a9872615043,0x33a9872610543,0x33a9872165043,0x33a9872160543,0x33a9827615043,0x33a9827610543,0x33a9827165043,0x33a9827160543,0x33a9287615043,0x33a9287610543,0x33a9287165043,0x33a9287160543,0x33a2987615043,0x33a2987610543,0x33a2987165043,0x33a2987160543,0x353a987546102,0x353a987541602,0x353a987615420,0x3a4a987615032,0x3a4a987610532,0x353a987165420,0x3a4a987165032,0x3a4a987160532,0x375a982764031,0x375a982760431,0x375a982407613,0x375a982047613,0x375a928764031,0x375a928760431,0x375a928407613,0x375a928047613,0x375a298764031,0x375a298760431,0x375a298407613,0x375a298047613,0x3752a98764031,0x3752a98760431,0x3752a98407613,0x3752a98047613]⟩) (.leaf ⟨[22,49,67,133,265,522,1068,2000],0xb1aa928c7863546ac947369a427ab516789607858bc9abc,[0x14da9857364210,0x151a9687253410]⟩)) (.leaf ⟨[19,37,73,134,266,1776],0xb7a095823174c69a5c64a23945673247659c4165798056798baabc,[0xdfa9876543120,0xe9a9468735201,0xf6a9583674120,0xe8a9328765410,0xf2a8976453120,0xfaa7396852410,0xfba9468753201,0xf28a976453120,0xfa7a396852410,0xfb9a468753201]⟩)) (.node (.node (.leaf ⟨[11,21,38,448,1656],0xb8a1908343712267528947063544203158751206943a0459631baac8,[0x99a9827651043,0x99a9827615403,0x99a9827165430,0x99a9287651043,0x99a9287615403,0x99a9287165430,0xa1a6938754210,0xa1a6938574201,0xa1a6938547021,0xa1a6398754210,0xa1a6398574201,0xa1a6398547021,0xa16a938754210,0xa16a938574201,0xa16a938547021,0xa16a398754210,0xa16a398574201,0xa16a398547021]⟩) (.leaf ⟨[21,38,82,97,131,265,522,1036,1968],0xb0a89a817364b5cc5942357a84257a87159607a69cb89abc,[0x172a9853764210,0x176a9853672410,0x1759a783654021,0x17597a83564012]⟩)) (.leaf ⟨[21,26,38,41,67,385,1740],0xbca19081287463253b46c742369a8a3c92751679c607a5b89abc,[0x11fa9874326510,0x120a9867215430,0x122a9687215430,0x123a9784625310,0x123a9784263510,0x121a8976215430,0x125a9687543210,0x126a9687514320,0x126a9687153420,0x1218a976215430,0x1259a687543210,0x1269a687514320,0x1269a687153420]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,1016],0x2ba519038947796c658c4ab3182765c9371856b9450678a92abc,[0x736a987541032,0x736a987514302,0x736a987154320,0x747a985643210,0x747a985463201,0x747a985436021,0x747a958643210,0x747a958463201,0x747a958436021,0x747a598643210,0x747a598463201,0x747a598436021,0x7475a98643210,0x7475a98463201,0x7475a98436021]⟩) (.leaf ⟨[22,42,49,67,133,265,524,2000],0xb1a3998c7a6253746c8443687972468951867a60785acb9abc,[0x159a9875364120,0x165a9678253140,0x1668a967254130]⟩)) (.leaf ⟨[21,26,35,76,393,646,1904],0xb1aa9c827c36545664a8345c9265b5196c7086b789aabc,[]⟩)) (.node (.node (.leaf ⟨[13,35,81,154,262,1764],0xb1ac9283ba7c36565474236c43657ba92b5176c8057968a9abc,[0xbea9587362410,0xbfa9587326410,0xbfa9584761320,0xc0a9438765210,0xc1a7398654210,0xc2a8497651320,0xc3a8497625310,0xc17a398654210,0xc28a497651320,0xc38a497625310]⟩) (.leaf ⟨[35,44,69,74,137,146,262,273,532,1048,2016],0xb0a192837c695548aa36c8259618a706b47c97b89abc,[]⟩)) (.leaf ⟨[7,52,73,138,273,546,1988],0xb8a190837267532419406156314502427512403a04326c8798ab,[0x12ea8974625301,0x12ea9847265310,0x144a8579361402,0x144a5897631420,0x1396798a425301,0x1469a786532410,0x139697a8245310,0x14697a68352401]⟩))))

private def subTree_13 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,505],0x251ba967b836074b86094590a4a8631c32457680c521043867837019,[0x20a4987652301,0x20a4987652031,0x20a4987625301,0x20a4987625031,0x20a4987265301,0x20a4987265031,0x20a4982765301,0x20a4982765031,0x20a4928765301,0x20a4928765031,0x20a4298765301,0x20a4298765031,0x204a987652301,0x204a987652031,0x204a987625301,0x204a987625031,0x204a987265301,0x204a987265031,0x204a982765301,0x204a982765031,0x204a928765301,0x204a928765031,0x204a298765301,0x204a298765031,0x2143a98765210,0x2243a98765201,0x2243a98765021,0x2354a98761320,0x2354a98716320,0x2354a98176320,0x2354a91876320,0x2354a19876320,0x23541a9876320]⟩) (.leaf ⟨[37,73,145,262,522,1042,2016],0xb0a1978c7a6856435cb23568973276598a4167a50679849cbabc,[0x14ba9876521043,0x14198a76410532,0x1419a874615032,0x141a9847651032,0x14176498a10523,0x1417469a815023,0x141476a9851023]⟩)) (.leaf ⟨[19,37,73,134,778,1520],0xb7a09318274c68a5c64a4385673247658c516789056789baabc,[0xcfa9876543120,0xd0a4978635120,0xd5a5983674120,0xc1a4928765310,0xd68a976453120,0xc584a97653210,0xd794a78563120]⟩)) (.node (.node (.leaf ⟨[19,37,142,328,1776],0xb0aa9189327b96c5474a53267b326c57941576b9804576a98cabc,[0x86a9287615043,0x86a9287165403,0x89a9218765430,0x7fa4987651320,0x8ea5198764320,0x90a6298754301,0x90a6298574031,0x7f4a987651320,0x8e5a198764320,0x906a298754301,0x906a298574031]⟩) (.leaf ⟨[37,42,70,73,131,273,530,1052,2016],0xb0a1928a7c6853497a537ac9267b7169607a48cb89abc,[]⟩)) (.leaf ⟨[21,26,35,73,134,300,2000],0xb9a19c8273645bc68749a346c826ab61874c50786b5799abc,[]⟩))) (.node (.node (.node (.leaf ⟨[37,74,147,1820],0xb6a09a85734c26453a1523467c48a938b829b418659a705869a7bcc,[0x50a9872106543,0x4aa9827160534,0x4aa9821765043,0x54a9821076543,0x4ca9387164502,0x4ca9381765420,0x56a9481076532,0x4da9528076431,0x4da9520874613,0x4ca3987164502,0x4ca3981765420,0x56a4981076532,0x4da5928076431,0x4da5920874613,0x4c3a987164502,0x4c3a981765420,0x564a981076532,0x4d5a928076431,0x4d5a920874613]⟩) (.leaf ⟨[11,22,81,98,140,161,261,1848],0xb0ac958179362634c5a584c93b62458c4156a8706879ba9abc,[0x154a9538674210,0x167a9842765310,0x15ea9873645120,0x15fa9827564310,0x168a9832675410,0x15e9a873645120,0x15f9a827564310,0x1689a832675410]⟩)) (.leaf ⟨[22,37,73,152,259,1762],0xb8a190832374267756940351263241042109635517a04516cb898a,[0x10aa9487651032,0xeca9487261530,0x103a9487316520,0xe7a9483765120,0x108a9483715620,0xeca9438756021,0xf3a6987542031,0xeda5987614320,0xf0a7398645120,0xfda8396751420,0x109a7398615420,0xf36a987542031,0xed5a987614320,0xf07a398645120,0xfd8a396751420,0x1097a398615420]⟩)) (.node (.node (.leaf ⟨[26,44,67,133,1841],0xb8a09283712416345875099460632105742051a3514369a7a04bc28c,[0xa5a9873614052,0xa5a9837164502,0xb2a9832760541,0xaba9842716530,0xaba9824176350,0x9ba9487653102,0xada9582673041,0x9ea9683750421,0xada9528763401,0x9ea9638570241,0xaea9621875430,0x9ba4987653102,0xada5982673041,0x9ea6983750421,0xada5928763401,0x9ea6938570241,0xaea6921875430,0x9b4a987653102,0xad5a982673041,0x9e6a983750421,0xad5a928763401,0x9e6a938570241,0xae6a921875430]⟩) (.leaf ⟨[35,52,69,74,140,146,265,529,2016],0xb1aa9c82776953495c4365a782576518679607b489acbabc,[0x173a9586743102,0x173a5987634012,0x17a8a976543210,0x17ba9876521430]⟩)) (.leaf ⟨[14,35,73,145,274,517,1508],0xb0a19358487ac6b65c34865723756b89a2b415768906798acabc,[0x128a9876432510,0x13ca5986731420,0x126a5987362410,0x135a5978326410,0x125a4983765210,0x13da6984725310,0x132a4938756210,0x133a5947861320,0x136a5497861320,0x13f9a876532410,0x13883a97654210,0x13a94a86751320,0x140a4978625310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,56,1985],0xb8a09283716753142094130526324517420516387a51423086a9a0968bbc,[0x36a9872651403,0x36a9872651043,0x36a9872615403,0x36a9872615043,0x36a9872165403,0x36a9872165043,0x36a9827651403,0x36a9827651043,0x36a9827615403,0x36a9827615043,0x36a9827165403,0x36a9827165043,0x36a9287651403,0x36a9287651043,0x36a9287615403,0x36a9287615043,0x36a9287165403,0x36a9287165043,0x36a2987651403,0x36a2987651043,0x36a2987615403,0x36a2987615043,0x36a2987165403,0x36a2987165043,0x362a987651403,0x362a987651043,0x362a987615403,0x362a987615043,0x362a987165403,0x362a987165043]⟩) (.leaf ⟨[37,42,73,134,273,530,1052,2016],0xb0a19a827c6953467a8365c7286b6157850678949cbaabc,[0x1526a987543210]⟩)) (.leaf ⟨[7,41,81,148,266,1762],0xb8a190832374267756940312632410542105837517c04592ca6a8b,[0xe0a9873652041,0xf7a9587364120,0xf8a9687215430,0xeba9573846120,0xeaa9428765310,0xefa6987542130,0xf3a7986521430,0xeea7498653210,0xfca9576834120,0xfda9586714320,0xef6a987542130,0xf37a986521430,0xee7a498653210,0xfc9a576834120,0xfd9a586714320]⟩)) (.node (.node (.leaf ⟨[13,22,42,49,963],0x1ba429248c57a06785304183401259731502b6925314b5613c0b6a78,[0x92a9876510432,0x92a9876154032,0x92a9867510432,0x92a9867154032,0x92a9687510432,0x92a9687154032,0x92a6987510432,0x92a6987154032,0xa26a987510432,0xa26a987154032,0xa37a986543021,0xa37a986450321,0xa37a986305421,0xa37a986034521,0xa37a968543021,0xa37a968450321,0xa37a968305421,0xa37a968034521,0xa37a698543021,0xa37a698450321,0xa37a698305421,0xa37a698034521,0xa376a98543021,0xa376a98450321,0xa376a98305421,0xa376a98034521]⟩) (.leaf ⟨[35,44,69,74,137,273,530,1044,2016],0xb0a199827c68534689a356c7725695167b860974cab89abc,[0x172a9876543210,0x174a9786543102]⟩)) (.leaf ⟨[11,21,44,50,70,385,1752],0xbca39081287263753b46ca4c93b42769c614a7b5067985a89abc,[0x11fa9876354210,0x124a9786245103,0x121a6978354210,0x126a8697543201,0x126a8697534021,0x127a9687354102,0x1216a978354210,0x1268a697543201,0x1268a697534021,0x1279a687354102]⟩))) (.node (.node (.node (.leaf ⟨[14,19,37,1993],0xb8a0928371675486039407362163284236718551634279a05cb0,[0x75a9876531420,0x73a9875634021,0x73a9875364201,0x76a9876435210,0x73a9857634021,0x73a9857364201,0x76a9867435210,0x73a9587634021,0x73a9587364201,0x76a9687435210,0x73a5987634021,0x73a5987364201,0x76a6987435210,0x735a987634021,0x735a987364201,0x766a987435210]⟩) (.leaf ⟨[42,49,73,84,131,261,518,1944],0xb1a29a8c756374b752834994833258a941758a608c6b79cabc,[0x15ea9847256130,0x15ba9872165430,0x15ea9482765310,0x15ba9781256340,0x169a7982156430,0x16e9a786245130,0x16e9a872654310,0x16a9a872156430]⟩)) (.leaf ⟨[21,41,70,138,771,1292,1776],0xb1a2938a74c6595c74b4367a6275a516798076989acbbc,[]⟩)) (.node (.node (.leaf ⟨[30,37,73,145,259,1762],0xb0a39189b572c6465c74253ba23765b942576a9a1806c879abc,[0xc0a9487261530,0xc0a9478216530,0xc0a9482765130,0xc0a9472815630,0xc0a9428756130,0xc0a9427851630,0xc4a9387654120,0xc4a9386751420,0xc4a9368715420,0xc49a387654120,0xc49a386751420,0xc49a368715420]⟩) (.leaf ⟨[35,56,69,74,134,145,265,276,524,530,2016],0xb1a29a837c6955439435c627a816b7086478c9a9abbc,[]⟩)) (.leaf ⟨[13,52,67,145,266,546,1988],0xb8a3908c79675234a14376c2346b789a24176895068795caabbc,[0x130a9874620531,0x137a8794360521,0x143a9758260431,0x135a9387165420,0x13ea5789620431,0x145798a6524301,0x1417a968521430,0x14069a87154320,0x146796a8350421]⟩))))

private def subTree_14 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[7,1016],0xcba8092189275b6a65694783172654ab8943176598ba34057689abcc,[0x222a987651430,0x222a987651403,0x222a987651043,0x222a987615430,0x222a987615403,0x222a987615043,0x222a987165430,0x222a987165403,0x222a987165043,0x222a981765430,0x222a981765403,0x222a981765043,0x222a918765430,0x222a918765403,0x222a918765043,0x222a198765430,0x222a198765403,0x222a198765043,0x2221a98765430,0x2221a98765403,0x2221a98765043]⟩) (.leaf ⟨[19,28,37,42,70,73,2032],0xb8a190837267594634512426075512764a03246b7301a8,[]⟩)) (.leaf ⟨[35,69,137,274,540,2016],0xb1a29a897c67584235a63857b3276894157689a5068794cbabc,[0xd0a9873652401,0xd0a9837654201,0xd77a986543210,0xd77a968542310,0xc55a987614320]⟩)) (.node (.node (.leaf ⟨[14,21,41,114,1923],0xb8ac918273612587534cb5473ac432795b8624579a8a190c69abc,[0x81a9867510432,0x81a9867154032,0x87a9875643021,0x87a9875460321,0x81a9687510432,0x81a9687154032,0x87a9785643021,0x87a9785460321,0x81a6987510432,0x81a6987154032,0x87a7985643021,0x87a7985460321,0x816a987510432,0x816a987154032,0x877a985643021,0x877a985460321]⟩) (.leaf ⟨[37,50,70,73,138,145,259,284,2016],0xb0aa9c81736752453c9365a8296b51876078479acbabc,[]⟩)) (.leaf ⟨[13,22,49,74,131,356,1944],0xb0aa938c7164352534874c93b8275a41875c60587b699aabc,[0x117a8976345201,0x117a8973654210,0x1178a976345201,0x1178a973654210]⟩))) (.node (.node (.node (.leaf ⟨[11,21,102,1944],0xb1ac99837263bc9752438845ca37b52874c941785b960457a896abc,[0x57a9867354210,0x57a9863754210,0x57a9687354210,0x57a9683754210,0x57a6987354210,0x57a6983754210,0x576a987354210,0x576a983754210]⟩) (.leaf ⟨[11,21,50,76,161,321,518,1944],0xb5a39a8c71645325374884c93b72954c41795b608a6879aabc,[0x15fa9863754210,0x15fa9687345120,0x169a7984365210,0x16198a76345120,0x161987a3654210,0x16aa9874365210]⟩)) (.leaf ⟨[11,21,70,168,304,1985],0xb8a0938a7c665149246387132678a42386c795147b68990a5cbabc,[0xf7a9872610543,0xeba9827605413,0xeba9287650143,0xf0a6987540132,0xf0a6897504312,0xf9a6879510432,0xfda6987153402,0xfda6897135042,0xf06a987540132,0xf06a897504312,0xf96a879510432,0xfd6a987153402,0xfd6a897135042]⟩)) (.node (.node (.leaf ⟨[19,37,74,140,1904],0xb8a19083702126575494663142054230517512348a6c04539a7ca98b,[0xaca9827164503,0xaca9821765430,0x9ca9486753102,0x9ca9487651320,0xb3a9628574130,0xb3a9625871403,0x9ca4986753102,0x9ca4987651320,0xb3a6928574130,0xb3a6925871403,0x9c4a986753102,0x9c4a987651320,0xb36a928574130,0xb36a925871403]⟩) (.leaf ⟨[21,44,82,97,131,265,518,1034,1968],0xb1a3928a746573cc58493458a5274897158608b6ca79abbc,[0x175a8963754120,0x1799a853672410,0x176a9783654120,0x17ba7894651320,0x17968a93754021]⟩)) (.leaf ⟨[7,26,73,145,289,548,1986],0xb8a0918c796356482436ac7432768c52476b89a1960785ab9abc,[0x126a9874625130,0x133a9873215640,0x126a9847652130,0x133a9837251640,0x12fa9487562130,0x12fa9478526130,0x1399a876542130,0x1399a867524130,0x1409a786251430,0x1409a768215430]⟩)))) (.node (.node (.node (.node (.leaf ⟨[7,25,2016],0xb7a49a887361564c01293536c0124921345c678012a34578920457689bab,[0x39a9876351402,0x39a9876351042,0x39a9876315402,0x39a9876315042,0x39a9873651402,0x39a9873651042,0x39a9873615402,0x39a9873615042,0x39a9837651402,0x39a9837651042,0x39a9837615402,0x39a9837615042,0x39a9387651402,0x39a9387651042,0x39a9387615402,0x39a9387615042,0x39a3987651402,0x39a3987651042,0x39a3987615402,0x39a3987615042,0x393a987651402,0x393a987651042,0x393a987615402,0x393a987615042]⟩) (.leaf ⟨[19,60,69,137,289,518,1034,2000],0xb0a19c82736456c89a4836ac7296c5196ba608b57879abc,[0x152a8795364210,0x1528a759362410]⟩)) (.leaf ⟨[14,37,73,145,274,1762],0xb7a09189227ac6495c54137643256b793247569aa18056798bcabc,[0xe2a9876310542,0xe2a9873615042,0xeca9587260431,0xeca9582764031,0xf8a9528764031,0xf8a9527860431,0xf3a5978614032,0xf3a5976810432,0xfea9587643210,0xfda7498653021,0xfda7496850321,0xf35a978614032,0xf35a976810432,0xfe9a587643210,0xfd7a498653021,0xfd7a496850321]⟩)) (.node (.node (.leaf ⟨[11,21,38,88,993],0x1ba0895786b7796a058346ba94235687c42a09b1351790829601065a,[0x93a9857631042,0x93a9857613402,0x93a9587631042,0x93a9587613402,0x93a5987631042,0x93a5987613402,0xa47a986531042,0xa47a986513402,0xa57a986240531,0xa57a986204351,0xa57a982653401,0xa57a982635041,0xa68a967542301,0xa68a967524031,0xa68a965730421,0xa68a965703241,0xa68a697542301,0xa68a697524031,0xa68a695730421,0xa68a695703241,0xa686a97542301,0xa686a97524031,0xa686a95730421,0xa686a95703241]⟩) (.leaf ⟨[22,25,37,76,162,193,259,522,1904],0xb1a29c837954a68594a43856c5246b8615870687a9cb9abc,[0x173a9638574021,0x177a9548762310,0x177a8947563021,0x1789a847563021,0x179a9847651320]⟩)) (.leaf ⟨[19,28,37,73,134,266,1008],0x3ba019c281c72b6945a9447368c78256c65178b56087b3a99abc,[0x1289a768543201,0x1289a786540132,0x1289a675842301,0x1289a875641032,0x1289a857643210,0x1289a657840123,0x1289a586742310,0x1289a568741023,0x129a7986543210,0x129a7659843201,0x129a7968541032,0x129a7695840132]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,2008],0xb6ac9789786a53601404c13742b16308510734c82053467829ab,[0x77a9876354210,0x77a9867354210,0x77a9687354210,0x77a6987354210,0x776a987354210]⟩) (.leaf ⟨[19,37,84,104,137,262,522,1968],0xb1aa9c83726354b9584732595247c841758a6058796b9acabc,[0x16da8962753401,0x15ba9582674130,0x168a5981764230,0x16e7a896451032,0x16b7a983564120,0x170897a3654201]⟩)) (.leaf ⟨[11,21,44,50,193,326,1944],0xb0ac938178635257bc34a4c93b4298c518ab60579867a9abc,[0x112a9687154320,0x113a7986154320,0x114a8974165320,0x1137a986154320,0x1148a974165320]⟩)) (.node (.node (.leaf ⟨[19,37,73,270,641,1520],0xb1a39ba8cc746125494273654cb82765ca51876ba6097389abc,[0xc1a3978625140,0xc1a3976821540,0xc1a3978265410,0xc1a3976281450,0xc1a3972864510,0xc1a3972684150,0xc592a68754310,0xc592a68574130,0xc592a65871430]⟩) (.leaf ⟨[35,52,69,74,137,146,268,273,518,1048,2016],0xb0a19a8c72635946c537a72966179806b4887ca9babc,[]⟩)) (.leaf ⟨[14,50,69,137,273,545,1986],0xbca79483796053a4c1483672364b8795246789aa1607958cabbc,[0x136a9873621540,0x136a8973261540,0x136a9837625140,0x136a8937265140,0x136a7398156240,0x136a7389152640,0x136a3798516240,0x136a3789512640,0x145a9786524130,0x145a9768521430,0x145a7986254130,0x145a7968251430]⟩))))

private def subTree_15 : BTree Row :=
  .node (.node (.node (.node (.node (.leaf ⟨[15,2033],0xb6a7928579685c4432659a781254687a931457689aa0bc,[]⟩) (.leaf ⟨[21,26,38,41,67,140,2032],0xb0a89182796c5a4735a6c62957b41769c5067ab3889abc,[]⟩)) (.leaf ⟨[21,41,70,138,771,1520],0xb0a19528874c6765ca4b43286573246758a51678907689acbbc,[0xd2a9486751032,0xd4a4986751032,0xc3a5978630421,0xc3a5987364021,0xc3a5963780412,0xc3a5936874012,0xd64a986751032,0xc674a96853021,0xc674a69580321]⟩)) (.node (.node (.leaf ⟨[14,21,41,195,1842],0xb0ac9985732b1653465c884ac238456b9324568a9a17068c79abc,[0x81a9875620431,0x81a9875264031,0x81a9857620431,0x81a9857264031,0x88a9684753021,0x88a9684570321,0x88a9648753021,0x88a9648570321,0x88a6984753021,0x88a6984570321,0x88a6948753021,0x88a6948570321,0x886a984753021,0x886a984570321,0x886a948753021,0x886a948570321]⟩) (.leaf ⟨[37,50,70,73,138,145,259,540,2016],0xb0aa9c81726357465c9356a5297b81766087489acbabc,[]⟩)) (.leaf ⟨[21,26,35,73,134,780,1520],0xb0a392c817c26b954a467358c6278b41876c50687b3a99abc,[0x117a6985742301,0x117a6958743210,0x11b85a97643210,0x11b85a79642301]⟩))) (.node (.node (.node (.leaf ⟨[11,21,38,504],0x821ba91238cba753866c4575c4a6b3376254c8947165b8495076a89abc,[0x58a6987541032,0x58a6987514302,0x58a6987154320,0x59a7985643210,0x59a7985463201,0x59a7985436021,0x59a7958643210,0x59a7958463201,0x59a7958436021,0x59a7598643210,0x59a7598463201,0x59a7598436021,0x586a987541032,0x586a987514302,0x586a987154320,0x597a985643210,0x597a985463201,0x597a985436021,0x597a958643210,0x597a958463201,0x597a958436021,0x597a598643210,0x597a598463201,0x597a598436021,0x5a76a98543210,0x5a76a98453201,0x5a76a98435021,0x5b76a98540321,0x5b76a98504231,0x5b76a98054213,0x5c87a96543210,0x5c87a69543210,0x5c876a9543210]⟩) (.leaf ⟨[11,22,49,76,133,321,546,1944],0xb0a19a8c73645825394774c93b82745c4157a9608768b9aabc,[0x155a9853764201,0x168a9854367120,0x160a9687245130,0x1628a976345120,0x1617a983654201,0x16ba9874265310]⟩)) (.leaf ⟨[14,19,37,73,385,1776],0xb8a19083437267752941631250474203681551209438a045cb896a,[0xe8a9478625130,0xe8a9476821530,0xe8a9478265310,0xe8a9476281350,0xe8a9472863510,0xe8a9472683150,0xfaa9487653210,0xfaa9487563120,0xfaa9485761320,0xfa9a487653210,0xfa9a487563120,0xfa9a485761320]⟩)) (.node (.node (.leaf ⟨[11,21,162,324,1656],0xb0a19381227934a65c5964ac73ba52346798145679a4056789a8cbbc,[0xa6a9826751043,0x9da9821756340,0xa6a9287615403,0x9da9287165430,0xb5a9218765430,0xaea9428670513,0xaea9246807153,0xa0a3987654102,0xa1a5928764310,0xb6a5926847031,0xa1a5297846130,0xb6a5298674301,0xb7a9438765210,0xa03a987654102,0xa15a928764310,0xb65a926847031,0xa15a297846130,0xb65a298674301,0xb79a438765210]⟩) (.leaf ⟨[35,52,69,74,137,273,530,1036,2016],0xb1a29a8c786953495c4372a872856517689608b4ca79babc,[0x1748a965743210,0x174a8697534120]⟩)) (.leaf ⟨[11,37,70,145,274,524,1512],0xb6a19238a874c6b75c248356a3742765c51476890567898baabc,[0x126a5897463201,0x13ea6978534210,0x126a5984763210,0x13ea6795834201,0x135a5847963201,0x135a5489763210,0x13f7a986534021,0x13974a89653210,0x139748a6953201,0x141a5987634210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[11,53,1990],0xb8a09283716751642394613506378145024295187c023514cab,[0x3ba9874620531,0x3ba9874260531,0x3ba9847620531,0x3ba9847260531,0x3ba9487620531,0x3ba9487260531,0x3ba4987620531,0x3ba4987260531,0x3b4a987620531,0x3b4a987260531]⟩) (.leaf ⟨[19,28,37,42,70,73,385,1776],0xb8a09382417a65c5694a234ac842579c516b7a60983b789abc,[0x153a9786543210,0x153a9786453120,0x153a9784651320,0x1539a786543210,0x1539a786453120,0x1539a784651320]⟩)) (.leaf ⟨[11,21,134,289,577,1272],0xb1a59b683227c5c64853a47c73ab326475c8415697b8907698aabc,[0xe3a9487652130,0xe3a9487625310,0xeda9382675410,0xeda9382657140,0xe3a4986752130,0xe3a4986725310,0xeda3986275410,0xeda3986257140,0xfaa3297685410,0xfaa3297658140,0xeea4397681520,0xeea4397618250,0xfea5419876320,0xf49a387654210,0xf49a387645120,0xf493a86754210,0xf493a86745120,0xffa4398765210]⟩)) (.node (.node (.leaf ⟨[14,21,35,73,1938],0xb0ac928a74615c38521347548c738245ba324758a991b60587c69abc,[0xa2a9876431520,0xa7a9875364120,0xa8a9876325410,0x95a9867354021,0xa4a9867351420,0xa9a9864753021,0xaaa9874263510,0x95a9687354021,0xa4a9687351420,0xa9a9684753021,0xaaa9784263510,0x95a6987354021,0xa4a6987351420,0xa9a6984753021,0xaaa7984263510,0x956a987354021,0xa46a987351420,0xa96a984753021,0xaa7a984263510]⟩) (.leaf ⟨[19,28,37,74,162,193,265,518,1904],0xb1ac9a83745c264584a93568c72956c5179608b3879baabc,[0x177a9837654210,0x177a8936752401,0x178a8937654210,0x178a9836752401]⟩)) (.leaf ⟨[21,26,35,73,134,268,1776],0xb5a69c82197046ba5484903125c320a5621456710745637889ab,[0x12aa9685741302,0x12aa9658743120,0x12ba8596742130,0x12ba8569741203,0x12b8a596742130,0x12b8a569741203]⟩))) (.node (.node (.node (.leaf ⟨[19,37,73,1934],0xb4aa958c706359425134871427358973cb82ca91ba6058796abc,[0x73a9876321540,0x73a9873625140,0x73a9873265410,0x77a9873216540,0x74a9867215430,0x74a9862714530,0x74a9862174350,0x74a9687215430,0x74a9682714530,0x74a9682174350,0x74a6987215430,0x74a6982714530,0x74a6982174350,0x746a987215430,0x746a982714530,0x746a982174350]⟩) (.leaf ⟨[22,35,69,137,266,524,1008,1041],0xb3a291182475c6b85ca4934578728569516789608793bacabc,[0x15c69a87453120,0x16e6a978451320,0x15c6a984753210,0x16e69a74851230,0x16c6a948752310,0x16c69a47852130,0x16e685a7943021,0x16e658a9743201]⟩)) (.leaf ⟨[11,44,50,81,133,326,1944],0xb4a09a8c726345152348c7493a8275c5187b60587969ababc,[0x115a9873165420,0x116a9687154320,0x117a7986154320,0x118a8973165420,0x1177a986154320,0x1188a973165420]⟩)) (.node (.leaf ⟨[19,37,73,270,642,1520],0xb2a391a8cc716285494673856cb42578ca6178a5068793b9abc,[0xc2a4987635210,0xc2a4986732510,0xc3a4986371520,0xc3a4983675120,0xc4a3298765410,0xc562a98754310,0xc693a87654210,0xc693a86752410]⟩) (.leaf ⟨[35,69,137,273,518,1048,2016],0xb8a793897c6a51435ab2365875236c8794157698b60784ca9abc,[0x13aa9876352140,0x13aa9786325140,0x13aa9873652410,0x13aa9783625410,0x13a9a638714520,0x13a9a637814250,0x13a9a368741520,0x13a9a367841250]⟩))))

def rowsTree : BTree Row :=
  .node (.node (.node (.node (subTree_0) (subTree_8)) (.node (subTree_4) (subTree_12))) (.node (.node (subTree_2) (subTree_10)) (.node (subTree_6) (subTree_14)))) (.node (.node (.node (subTree_1) (subTree_9)) (.node (subTree_5) (subTree_13))) (.node (.node (subTree_3) (subTree_11)) (.node (subTree_7) (subTree_15))))




private theorem checkRange_add {tree : BTree Row} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange tree s a = true) (hb : checkRange tree s2 b = true) :
    checkRange tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩

set_option maxHeartbeats 128000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx rowsTree idx = true) := PLift.up (by
  have checked_part_0_a : checkRange rowsTree 0 8 = true := by decide +kernel
  have checked_part_0_b : checkRange rowsTree 8 8 = true := by decide +kernel
  have checked_part_0 : checkRange rowsTree 0 16 = true := checkRange_add rfl rfl checked_part_0_a checked_part_0_b
  have checked_part_1_a : checkRange rowsTree 16 8 = true := by decide +kernel
  have checked_part_1_b : checkRange rowsTree 24 8 = true := by decide +kernel
  have checked_part_1 : checkRange rowsTree 16 16 = true := checkRange_add rfl rfl checked_part_1_a checked_part_1_b
  have checked_part_2_a : checkRange rowsTree 32 8 = true := by decide +kernel
  have checked_part_2_b : checkRange rowsTree 40 8 = true := by decide +kernel
  have checked_part_2 : checkRange rowsTree 32 16 = true := checkRange_add rfl rfl checked_part_2_a checked_part_2_b
  have checked_part_3_a : checkRange rowsTree 48 8 = true := by decide +kernel
  have checked_part_3_b : checkRange rowsTree 56 8 = true := by decide +kernel
  have checked_part_3 : checkRange rowsTree 48 16 = true := checkRange_add rfl rfl checked_part_3_a checked_part_3_b
  have checked_part_4 : checkRange rowsTree 64 16 = true := by decide +kernel
  have checked_part_5 : checkRange rowsTree 80 16 = true := by decide +kernel
  have checked_part_6 : checkRange rowsTree 96 16 = true := by decide +kernel
  have checked_part_7 : checkRange rowsTree 112 16 = true := by decide +kernel
  have checked_part_8 : checkRange rowsTree 128 16 = true := by decide +kernel
  have checked_part_9 : checkRange rowsTree 144 16 = true := by decide +kernel
  have checked_part_10 : checkRange rowsTree 160 16 = true := by decide +kernel
  have checked_part_11 : checkRange rowsTree 176 16 = true := by decide +kernel
  have checked_part_12 : checkRange rowsTree 192 16 = true := by decide +kernel
  have checked_part_13 : checkRange rowsTree 208 16 = true := by decide +kernel
  have checked_part_14 : checkRange rowsTree 224 16 = true := by decide +kernel
  have checked_part_15 : checkRange rowsTree 240 16 = true := by decide +kernel
  have checked_part_16 : checkRange rowsTree 256 16 = true := by decide +kernel
  have checked_part_17 : checkRange rowsTree 272 16 = true := by decide +kernel
  have checked_part_18 : checkRange rowsTree 288 16 = true := by decide +kernel
  have checked_part_19 : checkRange rowsTree 304 16 = true := by decide +kernel
  have checked_part_20 : checkRange rowsTree 320 16 = true := by decide +kernel
  have checked_part_21 : checkRange rowsTree 336 16 = true := by decide +kernel
  have checked_part_22 : checkRange rowsTree 352 16 = true := by decide +kernel
  have checked_part_23 : checkRange rowsTree 368 15 = true := by decide +kernel
  intro idx hidx
  change idx < 383 at hidx
  by_cases h_0_12 : idx < 192
  ·
    by_cases h_0_6 : idx < 96
    ·
      by_cases h_0_3 : idx < 48
      ·
        by_cases h_0_1 : idx < 16
        ·
          exact checkRange_mem checked_part_0 (by omega) (by omega)
        ·
          by_cases h_1_2 : idx < 32
          ·
            exact checkRange_mem checked_part_1 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_2 (by omega) (by omega)
      ·
        by_cases h_3_4 : idx < 64
        ·
          exact checkRange_mem checked_part_3 (by omega) (by omega)
        ·
          by_cases h_4_5 : idx < 80
          ·
            exact checkRange_mem checked_part_4 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_5 (by omega) (by omega)
    ·
      by_cases h_6_9 : idx < 144
      ·
        by_cases h_6_7 : idx < 112
        ·
          exact checkRange_mem checked_part_6 (by omega) (by omega)
        ·
          by_cases h_7_8 : idx < 128
          ·
            exact checkRange_mem checked_part_7 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_8 (by omega) (by omega)
      ·
        by_cases h_9_10 : idx < 160
        ·
          exact checkRange_mem checked_part_9 (by omega) (by omega)
        ·
          by_cases h_10_11 : idx < 176
          ·
            exact checkRange_mem checked_part_10 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_11 (by omega) (by omega)
  ·
    by_cases h_12_18 : idx < 288
    ·
      by_cases h_12_15 : idx < 240
      ·
        by_cases h_12_13 : idx < 208
        ·
          exact checkRange_mem checked_part_12 (by omega) (by omega)
        ·
          by_cases h_13_14 : idx < 224
          ·
            exact checkRange_mem checked_part_13 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_14 (by omega) (by omega)
      ·
        by_cases h_15_16 : idx < 256
        ·
          exact checkRange_mem checked_part_15 (by omega) (by omega)
        ·
          by_cases h_16_17 : idx < 272
          ·
            exact checkRange_mem checked_part_16 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_17 (by omega) (by omega)
    ·
      by_cases h_18_21 : idx < 336
      ·
        by_cases h_18_19 : idx < 304
        ·
          exact checkRange_mem checked_part_18 (by omega) (by omega)
        ·
          by_cases h_19_20 : idx < 320
          ·
            exact checkRange_mem checked_part_19 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_20 (by omega) (by omega)
      ·
        by_cases h_21_22 : idx < 352
        ·
          exact checkRange_mem checked_part_21 (by omega) (by omega)
        ·
          by_cases h_22_23 : idx < 368
          ·
            exact checkRange_mem checked_part_22 (by omega) (by omega)
          ·
            exact checkRange_mem checked_part_23 (by omega) (by omega)
)
private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx rowsTree idx = true := all_rows_checked_wrap.down


private theorem init_row_6 : (rowsTree.get? 0).map Row.blocks = some [63] := by decide
private theorem init_row_7 : (rowsTree.get? 1).map Row.blocks = some [127] := by decide
private theorem init_row_8 : (rowsTree.get? 2).map Row.blocks = some [255] := by decide

theorem solve_size_six
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ A ∈ L, 2 ≤ A.card)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (hcap : ∀ A ∈ L, A.card ≤ 6)
    (hL3 : 3 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hw11 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11)
    (h6 : ∃ b ∈ L, 6 ≤ b.card) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let W := L3.biUnion id
  have hL3_card : 3 ≤ L3.card := hL3
  have hW_card : W.card ≤ 11 := hw11
  have hL3_ne : L3.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨bmax, hbmax_L3, hbmax_ge⟩ := Finset.exists_max_image L3 Finset.card hL3_ne
  have hbmax_L : bmax ∈ L := (Finset.mem_filter.mp hbmax_L3).1
  obtain ⟨b6, hb6_L, hb6_card⟩ := h6
  have hb6_L3 : b6 ∈ L3 := Finset.mem_filter.mpr ⟨hb6_L, by omega⟩
  have h6_le : 6 ≤ bmax.card := le_trans hb6_card (hbmax_ge b6 hb6_L3)
  have hle_6 : bmax.card ≤ 6 := hcap bmax hbmax_L
  have hmax_all : ∀ b ∈ L3, b.card ≤ bmax.card := fun b hb => hbmax_ge b hb
  have hbmax_sub : bmax ⊆ W := Finset.subset_biUnion_of_mem id hbmax_L3
  obtain ⟨e, heW, heb⟩ := relabel_support_and_block W bmax hbmax_sub (by omega : W.card ≤ 11)
  refine OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1.pullback_coloring L e ?_
  let L' := L.image (Finset.map e.toEmbedding)
  let J := L'.filter (fun b => 3 ≤ b.card)
  let b0 := bmax.map e.toEmbedding
  have hb0_J : b0 ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨bmax, hbmax_L, rfl⟩, by simp only [b0, Finset.card_map]; omega⟩
  have hb0_card : b0.card = bmax.card := Finset.card_map _
  have hL'_lin : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hne₀ : a₀ ≠ b₀ := fun h => hne (by subst h; rfl)
    rw [← Finset.map_inter, Finset.card_map]
    exact hlin a₀ ha₀ b₀ hb₀ hne₀
  have hL'_size : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    simpa using hsize a₀ ha₀
  have hJ_large : ∀ b ∈ J, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hJ_lin : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL'_lin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 11 := by
    intro b hb x hx
    obtain ⟨hbL', hb3⟩ := Finset.mem_filter.mp hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hbL'
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    have hb₀3 : 3 ≤ b₀.card := by simpa using hb3
    have hx₀W : x₀ ∈ W := Finset.mem_biUnion.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hb₀3⟩, hx₀⟩
    exact heW x₀ hx₀W
  have hJ_ge : ∀ B ∈ J \ {b0}, ∀ U ∈ ({b0} : Finset (Finset (Fin 13))), B.card ≤ U.card := by
    intro B hB U hU
    rw [Finset.mem_singleton.mp hU, hb0_card]
    obtain ⟨hBL', hB3⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hB).1
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hBL'
    rw [Finset.card_map]
    exact hmax_all B₀ (Finset.mem_filter.mpr ⟨hB₀, by simpa using hB3⟩)
  have hJ_max6 : ∀ B ∈ J \ {b0}, B.card ≤ 6 := by
    intro B hB
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hB).1
    have hBne : B ≠ b0 := by simpa using (Finset.mem_sdiff.mp hB).2
    obtain ⟨hBL', hB3⟩ := Finset.mem_filter.mp hBJ
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hBL'
    have hB₀_L3 : B₀ ∈ L3 := Finset.mem_filter.mpr ⟨hB₀, by simpa using hB3⟩
    have hB₀_ne : B₀ ≠ bmax := fun h => hBne (by subst h; rfl)
    rw [Finset.card_map]
    exact hcap B₀ hB₀
  have hb0_eq_prefix : b0 = Finset.univ.filter (fun x : Fin 13 => x.val < bmax.card) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heb x₀ hx₀⟩
    · rw [hb0_card, card_prefix_eq bmax.card (by omega)]
  have hreach : ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : rowsTree.get? idx = some row)
      (g : Fin 13 ≃ Fin 13), stateOf13 row.blocks = J.image (Finset.map g.toEmbedding) := by
    have h6c : bmax.card = 6 := by omega
    have hst : stateOf13 [63] = {b0} := by
        have hd : decode13 63 = b0 := by
          rw [hb0_eq_prefix, h6c]; ext x
          simp only [decode13, Finset.mem_filter, Finset.mem_univ, true_and]; fin_cases x <;> decide
        simp [stateOf13, hd]
    obtain ⟨idx, hidx, row, hget, g, _, hsg⟩ :=
      reaches_descending_from_seed (by decide : 0 < rowsCount) init_row_6 all_rows_checked
        J {b0} (Finset.singleton_subset_iff.mpr hb0_J) hst hJ_ge hJ_large hJ_max6 hJ_dom hJ_lin
    exact ⟨idx, hidx, row, hget, g, hsg⟩

  obtain ⟨idx, hidx, row, hget, g, hstate⟩ := hreach
  obtain ⟨c, hc⟩ := row_colored all_rows_checked hidx hget
  refine ⟨fun A => c (A.val.map g.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hA_elig : eligible13 (stateOf13 row.blocks) (A.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hA3 : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨A.val, Finset.mem_filter.mpr ⟨A.property, hA3⟩, rfl⟩)
    · have hA2 : A.val.card = 2 := by have := hL'_size A.val A.property; omega
      refine Or.inr ⟨by simpa using hA2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hAV : A.val ≠ V := fun h => by rw [h] at hA2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin A.val A.property V hVL' hAV
  have hB_elig : eligible13 (stateOf13 row.blocks) (B.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hB3 : 3 ≤ B.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨B.val, Finset.mem_filter.mpr ⟨B.property, hB3⟩, rfl⟩)
    · have hB2 : B.val.card = 2 := by have := hL'_size B.val B.property; omega
      refine Or.inr ⟨by simpa using hB2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hBV : B.val ≠ V := fun h => by rw [h] at hB2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin B.val B.property V hVL' hBV
  have hne_map : A.val.map g.toEmbedding ≠ B.val.map g.toEmbedding := fun h =>
    hne (Subtype.ext (Finset.map_injective g.toEmbedding h))
  have hmeet_map : (A.val.map g.toEmbedding ∩ B.val.map g.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]; exact hmeet.map
  exact hc _ _ hA_elig hB_elig hne_map hmeet_map


end E19Cert13_H3_w11_b6


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro L hsize hlin _ hcap _ hlarge _ hsupport _ _ _
  by_cases h6 : ∃ b ∈ L, 6 ≤ b.card
  · exact E19Cert13_H3_w11_b6.solve_size_six L hsize hlin hcap (by omega) hsupport h6
  · have hsmall : ∀ b ∈ L, b.card ≤ 5 := by
      intro b hb
      by_contra! h
      exact h6 ⟨b, hb, h⟩
    exact SupportCertificate.solve (by decide) _ initialCheck SupportCertificate.v397 L hsize hlin hsmall hsupport
