import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.Colex

/-!
Choose a labeling of the support maximizing the colex order on its large blocks.
A branch of the certificate fixes the first few blocks in that order. A permutation
can rule out the branch, or a common coloring covers all its remaining completions.
Within a color class two candidate blocks may overlap in at least two points,
since linearity prevents them from occurring together. The mask encoding and
permutation lemmas are from the merged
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

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode,testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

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

/-- Among support masks, prefer larger blocks, then smaller masks. The four-bit
digits of the constant give the population counts of the numbers from zero to fifteen. -/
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

/-- Fixed large blocks, remaining possible large blocks in descending rank,
and all pairs still compatible with the fixed blocks. -/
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

/-- Each dictionary word stores a point permutation and its inverse in four-bit digits. -/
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

/-- The image contains a new rank above every optional block and retains
all fixed ranks at least as large as that new rank. -/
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

/-- Decode a postfix tree. A color instruction packs one four-bit color for each
candidate block. A pruning instruction packs a run of 22-bit permutation and
pivot references. The two other instructions join branches or cite a checked subtree. -/
def readTree : Nat → Nat → List Tree → Tree
  | 0, _, t :: _ => t
  | 0, _, [] => .C 0
  | fuel+1, word, stack =>
    let x := word >>> 2
    match word % 4 with
    | 0 =>
      let n := x % 128
      let rest := x >>> 7
      readTree fuel (rest >>> (4*n)) (.C (rest % (1 <<< (4*n))) :: stack)
    | 1 =>
      let n := x % 16
      let rest := x >>> 4
      match stack with
      | t :: ts => readTree fuel (rest >>> (22*n)) (.P n (rest % (1 <<< (22*n))) t :: ts)
      | [] => .C 0
    | 2 =>
      match stack with
      | n :: y :: ts => readTree fuel x (.B y n :: ts)
      | _ => .C 0
    | _ => readTree fuel (x >>> 8) (.R (x % 256) :: stack)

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
    (support : ((L.filter (fun A => 3 ≤ A.card)).biUnion id).card = w) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let J := L.filter (fun A => 3 ≤ A.card)
  let E := L.filter (fun A => A.card = 2)
  let U := J.biUnion id
  let norm (e : Equiv.Perm (Fin 13)) := ∀ v ∈ U, (e v).val < w
  let perms : Finset (Equiv.Perm (Fin 13)) := univ.filter norm
  have nonempty : perms.Nonempty := by
    let f : U ≃ Fin w := Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans support)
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
private def initialOptions : List Nat := (readVec [18408514174704638263872631508324599135564977986748349638759442650717610432138363778223422522281005663371290619164993588814335,6590542285780480062151519358728763515031910829097122435638220093039532211092591487141290446773466975119146212797113007326077,13119420783099494547486122390809342297485179417757913761580105697586892910502675048247250835821464674060292667739145843368287,17747377500753957860305130673987394576808994575729713842166642987584566517597507883738963494773243419104005735202845759619709,20226637508188230641448905775033197738336924852656289350961308641910505549578695554560465142758908380475906162912042748199773,4565970109167339579208117935221662589566795378998428559206453872808335253565823870669711246985552413150208212683592365163477,7850992958783382053086259783534883459742266592004287609327808053916801276965943875102434039639826650572720853072470358155486,10268266356498842819125865886105635185089629830656192550882805993968210772474555108437336135225309138016471017998294382207375,14152451881451625057288109595607364734082794587829283107912337889066699874267194738098485532195622068348124467507838547034610,16487093283992014733349905110747235154592316999652354758931146439287962313129745720655295603372937408738847913186941929415342,18739082509525350576288360443933112476195839736612199145752324384488164668115812464930293422009012402351002110792629385257767,20660510972196774214515329772632724850947238769393363762044840045536372543330302336262469554599900621589837792365579450041229,3698220659422156527745685102248467783222732344753859094646504856562333174131139447237276668480234072971515240490690398118896,6177485706310441521747307028659890281177493875146191587539678955542286830974284821076382751158686601743604901161914800193717,8222884859608977644395474303046494832006620652462929071607075578601558184764472446490630036253778206891529903386242004140333,10888016413537442909054449761873588226412700558709356497690194782962194805614496386328395940341240028959463130471173350138259,12933483660583786729530695576721911347163262837283533354441818831421854009332201981994288188482207451356050387045141602066967,15040849243616309034207202941092118035490033779644529282675283292382787215703425935125107266808618468651983522987262014849652,17540769769955915429155775816172249873406360239808101672526658767345472604381533229482209476244391900974108271924681281127137,557823978074596494504225868764010892124732937359999568937168679827471803663487318201032441278232924819401585779242582049618,2479252438554092707791903970919398366681459156224680696382710083282269595610422756733697089280889107754445335243126777036829,4669275234969211486841470518206596479518434389868371284680766579157728421643151047651220335301959972266190589373309512671367,7024572116345003180276282415048709887616787944227699967034876943278309981753227314267771415327957215656941511121980633186532,10970724072879229137758793870535217505939286473337500929256892457911748222260098902481710849790923228021857891308344500298072,13326031034395372598935900370899969696971215449211048663168638580653479479355986736708268527035671340901681344161557264908821,16611053888629175831973599237841239834873169906146847104819488176099121040061512993022197397490447997416461882446035110929030,1012352921189841315451435065978368060704319577963299805513766678575384187120207258213593530008274640397849945238652322186024,3470957449480057136262815392396371619945948300106562949189659290197626068604135635291027391050596302542810100569912017059890,8098914167134557777991936661114886855209128850067898688932205967851791733586215046145031695000231532122460516771050179535024,15887776753667032199973262322308071742049036745245706645469051061492216065484983427623844263481795281335642354126772814217616,270830082579126350365360898])
private def initialPairs : List Nat := (readVec [5454367471331985772988449952618360938287590419061148625946259989178162401928576705268747635359962221142401569591363803062275,47601517684100105011668197058082333659278415299237627276754688984068564153435367511977776901451954390315846150802401938112784,4597954354508453738783548495530325440950009802421963264])
private def table : Array Nat := #[263553726834063859995231817321391118437640522298293035864168780198719909810187712119802552819027278797844828129356593970964664335353046649199935722332059469797550577153666996267500292347584674273602885324529517369882932400151054489797651451455062230744310340275187468944265961509534368164376580288963177442665792845268945305642508481625205462995355409370825517730781715180479540150217991345863166773716552232274234054029600,263652919581163932495187396311989080120656846180109203284705460657831055762416153093952086580841673706927650454937571414084389295230615160204020227490364779639119181575361930304204398643028138271501857111329642160471733650978323823745620396944556125198060875109171769900801683599617963967212276410189339552455246410812930154992432715916598155412845987678510139537344620922175296418082468136016087884612190430303510003602480,92826325994047357403980498240201018673817864256661671547740486704582342901191309054978212553465139324842130156899029362878028624916637824904097425887825995909415452621352145081001657586081383801718518418161180647119666588660437153137055483951700056040180334138227410142752688839581755581200]
private theorem dictProof : DictSpec 10 table := validDict _ _ (by decide +kernel)
private def s0 : State := ⟨[],(initialOptions.drop 928),initialPairs⟩
private def t0 := readTree 4 1006340757222182238109979821718301789006019115461656926938192777329765536260380890763920392159548332147981470870876262872970518044491994273604991401856460097048416206905599277898038190918045900117097151267432381991696263206061939527299795434760798758666049824992924573046361656449352405175480418644927885311253371987090897978311047415394932544 []
private def s1 : State := ⟨[],(initialOptions.drop 892),initialPairs⟩
private def t1 := readTree 4 447238900351608810343763979746893949848568901813309763700477076224087482049982064247052072809717424388861662722242880682750097634765603870242229167880225212186281352412134106133451804832047553351763630560335512981563297080177945723024970245850115 []
private def s2 : State := ⟨[7],(readVec [13388007558739701494377325701187610926286448994463837400571657005222498354812304700643811430217347961673596753584316406694216,1219710258984074091766546650680959268291216]),(selectMasks 302231454903657293676536 initialPairs)⟩
private def t2 := readTree 4 3972625206867813315207790563332271411479030429076626271033702063170818619277170960630067944104883384157907886780645314377821573183662154780779758117473667852976888920337566932147556009498013961798275002767170871027072292363369383498056999532589086952079732349784381625887549661247743782840649201187803797052919160441892427416181801823549518964556 []
private def s3 : State := ⟨[56,7],(readVec [2259724786431263279962000670040085093267664667186455609154525750374570676923827297001580473058914195460912939078082699712]),(selectMasks 302231454903657293651448 initialPairs)⟩
private def t3 := readTree 6 800505779365805273630977356592223249607078557627929702669808012615778399108572121609772885490170290129401834690767210521819724800810072069990267857134646178246496357702393712258686678642574502189159922390216991667194116811004688542719768494057992025523219565626743417532364749394056282419035199872999521529045065855237863746275617024336337425257200293308437307146809833066826795865947994456736069012328 []
private def s4 : State := ⟨[56,7],(readVec [5991548581639109564348044490558343988044724845656629600624924175655783595911656540698281738425108699913255283999514460504137,13305370518875059003725525188586453082702054291678210896218855910632778284775642751436832652922959957752540381455989342740772,9991866441597534959751550162378418325841642120]),(selectMasks 302231454903657293651448 initialPairs)⟩
private def t4 := readTree 5 7373438164328240261296356958472488667847151088416746971482001495976879374771265824921506136415291290479345490051614559163243672362928893453220345737374125546517115300667170330164559274836816552185984622606915296661406251553116419340863412529769094680356836042951622552496846307809351504916246211049549841411 []
private def s5 : State := ⟨[7],(readVec [5495696067555360040070253339226593374952382778392574039430682140756698106362887318736213678102063131195968260644452686184521,11280641974475641132323206818297501559660394832936479763623557451599786691533403839049158306802884380274597755610821982036236,912695572774156250166732013754544417945008309382179002334670096196126775253774785696854508068]),(selectMasks 302231454903657293676536 initialPairs)⟩
private def t5 := readTree 5 7110104229953915963859392879601671238287084403850232531846513474047425985902679271742124783492336257979859268560407860656873987443082220729541276549749724216766270349829391438439558935796917493174683099608730599338829313924254067609744935879766041610338821417432719875255470283012734283500564604397369279491 []
private def s6 : State := ⟨[25,7],(readVec [13264051988938340910937001385458955448080993623418905213325318504543305720713825194680631569855611106810504728457759133401384,81853369889567006390284698930204002925294732247684]),(selectMasks 302231454903657293675952 initialPairs)⟩
private def t6 := readTree 4 4420657511577972231809278538887091927921765003229628119945053537416972764720694284253756737743004701274978602893458048420276711277186501840876401963108009949946103205063293239811194426064167955410373136509907176106404554222067117872817730532665123181358820387039336184512222982242962475620639640928380409337607140730887869706935801091793961129292 []
private def s7 : State := ⟨[25,7],(readVec [11569871616614615102348519329750989022499852201055860058039630372614017413679583500496256076128417817299613995538563939254496,1660183575539406320179718047719769707227912130078364502577951673076544057501041217]),(selectMasks 302231454903657293675952 initialPairs)⟩
private def t7 := readTree 7 330342327306149770004445170991202969678463121573741014055405291005723491196305319297509602054363109456439332442308804122063019480888466192353717855405548375950330874796902149367301079070919191409798803575637105122768435551063988979730229861906517714934507739597247943570964196186340370846277457072920097122666216470322551702868826335609249730415525936370038598102095587232055484756 []
private def s8 : State := ⟨[98,25,7],(readVec [18511665450444908789448709488968377084048708953591444350193868364648494667295912191011413453065076033473592373464276789166468]),(selectMasks 302231454903657292559792 initialPairs)⟩
private def t8 := readTree 9 66870869291154643493299863783132435906237701954517768051536065468577278316344886890224137537134816180814647314769404962894420954064138214612784375503270711051369226569546782742126216420603443363265889346033223155805824899866682216119694693851877834206911562892793783579406743508454197613742392924552510709300554180439000185651523640384771135708095099111155446704873125360042056964604689221155419384031907576288924985927489394973413837844910035383342520111046400193199127687183851776169316051861316769104 []
private def s9 : State := ⟨[168,98,25,7],(readVec [13264051984012789504587426466223184883888332644441929255266620350077309608426414084042847716486988430595276301799024156508353,1219710258984074091766546650680959268160132]),(selectMasks 302231454903657208665520 initialPairs)⟩
private def t9 := readTree 7 417704237930693518410034488187570455232712073567173058146768975015937568385841201188360423648859178528672383001894363449328157701913110562919579976639810834809882705844023872540418837172175318784128605425102311936986967972400578297030146544605103929469897456871601682165698735414836724973524119893211287845042292451626478715885784687800122849836421517183059878621848693954016106539573595775776015208 []
private def s10 : State := ⟨[98,25,7],(readVec [10784605353284145902043099462619548228640937555260234751600165235968503415433864620594874681258216400789922234583161421004938,61249963066702954507189196035499850725830722113198574691333036191091997014346064120107177716224246284]),(selectMasks 302231454903657292559792 initialPairs)⟩
private def t10 := readTree 6 277017824484223137269278701463348944941379964707704687015453636548119342220413858257445344052604363140244637006196980783210689228053202442375550307583600011423666277011491396611 []
private def s11 : State := ⟨[97,25,7],(readVec [17189472812630169969302438304055040846871188206143162152567578338365549997943572230455468251825481369677461940983838261936514,896]),(selectMasks 302231454903657292593584 initialPairs)⟩
private def t11 := readTree 6 2772230336888381901339272260407821764647165261460052872179597866564895812361641202408958361588724870655259204321403288082452177831932755649987128532331459741195611111459257960971471407429861936351715082321309888984565281419868511114063872665457725776721797983551753109021340493994336549841801502617745842572402161080666587979449559544368214018044491375954180937203528746863918391310684 []
private def s12 : State := ⟨[97,25,7],(readVec [10784605353284145902043099462619548228640937557112908179397224774121778505874381684989490075266374080708861662032284211052682,61249963066702954507189196035499850725830722113198574691333036191091997016821944198677938815778308620]),(selectMasks 302231454903657292593584 initialPairs)⟩
private def t12 := readTree 6 41598213158583883397298333168477857735370507485496001441094435600977523551257006852869147010217453675706506608642415187064320032187799785145674283819479695820318464927878184390878868340936238328496277101730328668633755378759778863201835232488352705933175530602143301914572562066636330421471305439452508136585944298948357350097051988 []
private def s13 : State := ⟨[42,25,7],(readVec [14544926116827598111109743784285726086649509972570886429352381635447201843902689027156837066865683604689798733520387791405377,2218640036488203062193036477185]),(selectMasks 302231454903657293665696 initialPairs)⟩
private def t13 := readTree 7 1557632061268396916973615991028636983308861035920885110251650258259031900082334981234259060199811744773417250257015100530828367736828505615112291928589640845628548755945970306444949889662121126331308518165010597980426007355624167055018112823036312024392725996898996393777350377222059412648219959414093730939009724481555536866895722994373349037783131107107426919380974171444607211618229808477739888805225714389600913097503076904982641602404 []
private def s14 : State := ⟨[196,42,25,7],(readVec [13883829797920153543068480988081699329182589499243977117962589719520960528194781976701246165337029861320773048121125274534156,2218640036488203062193036477185]),(selectMasks 302231454903657150928288 initialPairs)⟩
private def t14 := readTree 8 8833150306521863409429117554471542601071592194598045600476793453885213927287163432952908439318646573404668537724517494099775496790627592803589102981686923028886047257886399836195251800844392668385525877633852222482042388020973294437378765189021442705897299318764686649017485764467990935085609251898307518875990118610807081814688091194595504828917240892607070674689328262458664045552054281105318713938289375234732176235257441694376318655887953732056729284036122396776304622886436796664656 []
private def s15 : State := ⟨[193,42,25,7],(readVec [16528376493722800559229296115541070315805310552389428809714049210537803380016316790545333399463879285181271441238087606763842,7340864]),(selectMasks 302231454903657157318048 initialPairs)⟩
private def t15 := readTree 12 84040380515991531291022604644220787113479423904307963797587455203867548309878132936352441341033584678339781547271095881181410482895096055329243636350021019566887498881170595706912495623871117507494800487288081683065397242828201216511461709235192532498112468013986421445530009740699596923868693069177272035749837188298370552899201352109683485254642760195181348198807402507319389670918892268205936190257061061243215068861302030172142862667782902308240298185416668982729053187295465924907313689917332862114343428957440828667851712983469978387387216330439202033285278888719327262043389128790844058080903559725985588275934040 []
private def s16 : State := ⟨[84,42,25,7],(readVec [14544926116827598111109743784285717937759574215355019200994483975653274919934690858935911429970811934910438735758623535939852,2218640036488203062193036477185]),(selectMasks 302231454903657293010080 initialPairs)⟩
private def t16 := readTree 12 697092912634771925163640071367064954470622131401131615565463137067471581658919956612553211283644375813015138059472403971092970499438716094886569501983354998414271792868228831810505360802693431688523444930552918006848640563359590537521272237833012427601358932811053615163995257603558585532578606696317103570164766242350397385098680730429274974392358088086407553391352870098597168547877290792393866359259241894208134871979606410395276197538455229114092000592530281727539625063628170646254281244746698238395949998297352764006673145752060597794599417231737285610869346329211089876704453988 []
private def s17 : State := ⟨[164,84,42,25,7],(readVec [16528376493722800559229298302791795098568558129584232675702994107286600600364891752321999856188191840664143792853300180828428,7340864]),(selectMasks 302231454903657217508512 initialPairs)⟩
private def t17 := readTree 16 7044117474961884063245492825987732053998507719747278791919366097503573916502949066789661144689453158666579117720763243658205540903304650680590119628711633220127739803196848359224783503480589919971394060080940132667705502433293145770579801065644776527405055115682422472498602110268571801473363420648721950415088500882516282308696918987502633628833462183018720955178654774309397110995869661573895195880867497223520430512012735174472868638283570736995705560382145461540388554814364443304072689465771204773763551821349370590004041367194999868496490752550883087789398213114317219718610519196803081273421919079142637377072121073398339687093892820020327428648261754158784539402882901964670248506870381701635943790377314834737717975320521914455292194140 []
private def s18 : State := ⟨[84,42,25,7],(readVec [13264051988938040269962741903797778849714247967232178080046985468945927250158049960152109461975210749352942770009626096705712,81853369889567006390284698930204002925294732247684]),(selectMasks 302231454903657293010080 initialPairs)⟩
private def t18 := readTree 10 19996737890889249442254282508068688896890851422643722401211835841046771003079517180588575749665512041686648258168650365096477781503259253815015919195422793458739941928654056435943184358865810143995236871267570137026135626639972185611440349738167453777062868539422245059119672780807758984124783702557032380091227553262836698122413270309253977013406969773697294315937930992981729071439090374429037099336086404576118096 []
private def s19 : State := ⟨[42,25,7],(readVec [8264188246861400279596450131740340498691876057664191086531977463427846176860365838648303800639047200232209357176671023431777,33672523296345223187834034413696603376681576180256241696395363664248148753104020610504960352441829093897148039584]),(selectMasks 302231454903657293665696 initialPairs)⟩
private def t19 := readTree 9 85065847263628461539237178787315407823906405464693408297837746478449636583543970375795122456061288348192169923895497621708562439966592828324480404650957554114005261009780466708997123 []
private def s20 : State := ⟨[76,42,25,7],(readVec [2259724786431263279962000670040085093267664667186455609154525750374566186916565113288231371249464214286328328425921593729]),(selectMasks 302231454903657293272448 initialPairs)⟩
private def t20 := readTree 12 13301902090885923540811081498523732254678670625630257870928740078246930327696219346602927810801578013731211648130137200221267760769415791323901141029299144923152067054404540110065213675851046882721846546148271573414776574715312505741004716874748837862193484380167411071135859057482092071057075969884831214487770214904974582826861643541077673255885306988183905053057462955682641359672795698212229643161680377328463397410250869801658116654569432981483365361931270656508950045735532954593930075097118125231115946801041140231309664047657624743636221131526478482388406593415733975478620 []
private def s21 : State := ⟨[176,76,42,25,7],(readVec [16032554254542273205745788744041655205613062339693929696065237294585077379389891413278968749325551272579700670951168411189441,492637050372880]),(selectMasks 302231454903657192592768 initialPairs)⟩
private def t21 := readTree 14 660368343870297788641071478775778704336731255270240864849631366222076380010889408057010306185287863445615396211639675379670783125572812808413305740235786794811905481056360757494623562030900938305118309971407221802475131231338601947944577587656443290348417429828920113519435054908977837247621010666344121521638972693442833627994600430024828883307377028262127864463440275029122195577429036595739230627244651269422836512056086325605530705375343251842366635206719991323743345350711083877288089018544833231814521063405455627597684924620843277238018954193302232213561675823286382005075179181634178230279330070376605381987352233664828389816160223760766788043290404146274718627891972711093418411729590117848113834848 []
private def s22 : State := ⟨[146,76,42,25,7],(readVec [17189472812630169969302438304055040845876481019354995859616787941698054834320251145574912082746000800002710998130389934178593,896]),(selectMasks 302231454903657255523584 initialPairs)⟩
private def t22 := readTree 17 51383872541601724446319306433669238553137167524036400853956993609816624940843317380625939404522437528568621814371045088931168808899387361873993290607416650997719538478075336161202662370721476701167101450283906977704700722083137257950927022939131657056743085580560703399799127337603908177124653805025445040582719963702873001741240405332418339098718771143866170546731496949297877300036202828105962222134384803271313628511176922270986325375011414980979385019951691495380482872868044544402026616074147165084642494036685862258627372708825523091543953716209109190648187336766621488921446921282074321610020978604058385839996739779022261534458677354290779331476156589552109671510334092517140086117074069377389060404774554519555499262696378927197820290953771527999972069334383040811724225516110143491719963525834915548017736895332 []
private def s23 : State := ⟨[146,76,42,25,7],(readVec [15908598674888607245723842592240068640198934312814979576086353128303775952890136410627846784043747587166041444441278597333153,33060312814834759566084]),(selectMasks 302231454903657255523584 initialPairs)⟩
private def t23 := readTree 14 73558266322162340898271704427009586218836182548823503056676852986267815842081905106914843375192710626034507176324520178425635471812333688390952544772621168681206096052179247337877141615674691037441084720315547696791449423317891170177949729065819596373535955354369427427045613292467380861049115797256872929942601158700332007759878251171035750489169959282565644495321976522070866978661893895943136766652411264095842177707689090258146307960513719493744804642312212088231024279113975430054369985365256887614365549737630936458604926131402436948437186028587811525651342202432477888249494711911784483258373960 []
private def s24 : State := ⟨[146,112,76,42,25,7],(readVec [2259724786431263279962000670040085093267649844894324498852912846357153303041959106270323066607574177044828077630632001697]),(selectMasks 302231454903657253934336 initialPairs)⟩
private def t24 := readTree 15 36654316629909313419052304490982158820917727152701655153683900282184145049400407985017079970238087731725747680465566910615663167442369802004071158177807326100216020229780321549135883418071674139917971292726371017465274569242462740946347473691264157034303427844996448989790116272378257943382778848252540328080595272417564786865499953951774946370870549416238601914366542726878502402201258365539222323759957255952051757563901095341840569965191973197532190027328518563830297488119862413372979290853507917355803989221679957667368322728156598940278445911164013207495307548697359307821431595050432676741897133715435829850234772337151369378911098832422701785036115246159840092 []
private def s25 : State := ⟨[112,76,42,25,7],(readVec [14544926116827598111109743784035399823631265402197664934593015672367447095190586472827115525639959331761118554536149253259410,2218640036488203062193036477185]),(selectMasks 302231454903657291683200 initialPairs)⟩
private def t25 := readTree 10 8352780644594845920837720512931957439546914099956338684350329920134278613695985361312722342286065566943569645560527613524015767218255173190334483292084885275300263760089653757113990277978720605029514875727338235268127279271258485344207765039378314439466779374326006651164994285952275210706353049482685687618719439444637206656684093093501797741450479106995209859635018968151939769384089559359294927864239408202222070847695927590166171303939 []
private def s26 : State := ⟨[42,25,7],(readVec [8016277127269915287340136148513729013116734210713073138045416664164754967131923832979294969722220838504706790174376556396626,2259724786431263279962000670040085093267664667186455609154525750374570676923827297003574355617410776573586937776312549768]),(selectMasks 302231454903657293665696 initialPairs)⟩
private def t26 := readTree 14 27325477412052434566634521686716663767385053577152860273939613780501585998602346766914889432165118560494877402705797639239482741725343042646583837194622179621577276639120279562078296139766924226542764532702952188158361625294102081447589554132906791754017427603419123384762849557335540777319543056506914687301948 []
private def s27 : State := ⟨[52,42,25,7],(readVec [13264051988938340910937001385458940167575528882510965596494654424671819754510588026192638328361052721485725246987374947762370,81853369889567006390284698930204002925294732247684]),(selectMasks 302231454903657293644960 initialPairs)⟩
private def t27 := readTree 7 518598623521425438320973761037453689404592579810569171803886887760426530747507343815564653509797572180990104559903978599039323164495123506251711570888689421030684873581656021023501502400157460384031264427398721616404877415760619254355722807286435037024543214722212223042355585071542626434472818055052240951357719062088467733252436925263438681820783893860215237397881597943385723595334698887833161668701281389021536 []
private def s28 : State := ⟨[76,52,42,25,7],(readVec [15949917214676428187908611842960298831193259779738140019858618515849267648223401171729985617322564611067447788827454954143938,4035682716654633736]),(selectMasks 302231454903657293251712 initialPairs)⟩
private def t28 := readTree 11 1735207952941135302411831512170948510201117920670030204971753533798591638919845439301847864069748919819150195601668330643596994848159951936418745584610306147655271233411890344597229930415119560984088721023200754220725940369466422132169797231412432162311229753264902033554331530030634401043420395115177251323922638211788239387719754138653219033392291939897695101443238244365175047677800284502178194135131233547559847941326489455923210445584765714040943784238255640453269392318245687625008093255556937037139175731566562228746576 []
private def s29 : State := ⟨[146,76,52,42,25,7],(readVec [2259724786431263279962000670040085093267649844894324599958884996962592705490461985977681710256257957652280053264425689249]),(selectMasks 302231454903657255502848 initialPairs)⟩
private def t29 := readTree 12 35987893258588244275832242976057037811799360598854498369916174213721873899044431117749830434926082647636368293164291660525624580087096030207683905756524892560127838990981775671404791075305879596423074912388135217201633393647072140498083715855369372647505385708221836317728057602858785377995362797974197267635285646097883706666044525539421264940286578889887717590014059262469861452471805199733428778890562032127480441086980758401732278535429471517055409972814593596761538683482783729583280352127426533297380897528300633019672096735021019454034730003198901278442562347552036326232 []
private def s30 : State := ⟨[82,76,52,42,25,7],(readVec [18511665450444908789448709488968377084048708953591444350193874946314991609020290111436717864055824113464605543577633787486305]),(selectMasks 302231454903657292661760 initialPairs)⟩
private def t30 := readTree 13 7823024372020426365910903219097375774109073321517617619032425390310536591085873374062337350365224199400435991085158453603312213041888519733617631107878347929128522603621316723083624313835995663542110961056859856024037765395264308907700942031339712281368949676494084378913436365206715270673054354549890815565776247594663941703116254422567883733742763092532264765335986679681050177387573025971457429226517691175942159072049100080563858312954868535931974446488433619520448804685252420302972406451973037768544325735627945058438107664133632925629591911284270887393164888540206144493209226445730156015010481484798580421194406602026731841987395896135973519167520528916476463400 []
private def s31 : State := ⟨[52,42,25,7],(readVec [11941778641344958326922541324855257701926403026628503239731830473054959810725819809376275215973206533945786949691423054372946,24738663070491050484474272246953393626628996880030103066235060588665963076]),(selectMasks 302231454903657293644960 initialPairs)⟩
private def t31 := readTree 11 69401625444257150780810555397211916607122723187323210390479610957797808585570824960367881041852054330386124558699817003915829005861363893849517184801270337012162411512196751462853273382407651845049465735721391376243130319259733793883004824833934239917957885316332944394367770342350358465384723498090861240522392613474892207202474241530476043950481475882002731641173355087085125059865226054159511536737753589765276330317233956946941792 []
private def s32 : State := ⟨[52,42,25,7],(readVec [11921039942393924432454234221205872851709465281935084772242296102954651811398659348849478908716657755510230953481379859021900,202659127873462685568813238247042200589344742441206604318597616342351569519170]),(selectMasks 302231454903657293644960 initialPairs)⟩
private def t32 := readTree 19 1273268177897918763878089188240328708882656961307454218204429209168072362682704174488097169847704679726914529660775012825146755985861032372406661167907037588121475273332227441012175073403871718120009217328207549499047100714623222274412944155402690286392447898850277430872192336529230949318434610879832648373090212687299338990086780872426462658339496810372846427848284104976974849135374231391021166812118981219907844942243751655394851902916348159581035594235989081463811 []
private def s33 : State := ⟨[42,25,7],(readVec [7954217376345863734345254837704364656010830754247105222244175845285622568354062124257750746972696936841969014965014324936756,17189472812630169969302438304055040846871188206143162152621501522909845448913174101878611196322660010149949955263489480098178,896]),(selectMasks 302231454903657293665696 initialPairs)⟩
private def t33 := readTree 15 2002414397830362994235564593330687606443759356552178889583193663305034405142248544319107738500343090229763364143525770612654108821836801670598630403 []
private def s34 : State := ⟨[],(initialOptions.drop 848),initialPairs⟩
private def t34 := readTree 5 293021325819188812189801899655551363213569848408831620708443999391326855651493933840584956945906424297275769543594569570598112924560791316991778502491958499136140751229917011813956646930855409545663351311980735999200166073421361278762744431352013194741301764575513140809386773584479059490792357938179 []
private def s35 : State := ⟨[],(initialOptions.drop 847),initialPairs⟩
private def t35 := readTree 17 3459876163942287219107730796028490565727349853211697553264562106073141922346791654785922253769709079461859103627669524112809375838609117470884383791455081726141147995764749598080817351719363283966068490705700201481991701892048693643593972194307 []
private def s36 : State := ⟨[],(initialOptions.drop 811),initialPairs⟩
private def t36 := readTree 4 1341713176577410088213444876363353881590121509517173396955583611125499745277092756967046389556130772860824057219990392874585407737472507606428235432830703275044820754817175067230142611396245440370560496650362948317512561089215570112641556094764035 []
private def s37 : State := ⟨[],(initialOptions.drop 775),initialPairs⟩
private def t37 := readTree 4 1123215627546927846338835173203131338882310498132010881090000922525605954752573029340041357420012031216553669491067065623744976727780633983855336438464091516598613012985982855029337400404833457153272431433908630166225733887114322780019387434845187 []
private def s38 : State := ⟨[],(initialOptions.drop 739),initialPairs⟩
private def t38 := readTree 4 1044691407929926236050154110661421953683673778838269364533238180135517985286353859586251394243565812281017468028720466261548742218055041896961001095620982179710282612533581635494716575985390885608343179413337965659909461307397641269671301658821635 []
private def s39 : State := ⟨[],(initialOptions.drop 703),initialPairs⟩
private def t39 := readTree 4 522347367713101681183658500014338377121382197119687834535104897587711284027158501359133655479493213602784103330035214326169319311503512660720345996718003550150390022331882200709613953900563857073811184034157850395737293526418566829115974097159171 []
private def s40 : State := ⟨[],(initialOptions.drop 667),initialPairs⟩
private def t40 := readTree 4 184357304552569380788107988397874840974498667327715950388075235726575700562299671252683205320802476617105330660439258345787514801094135354702277627318953647632992866253663373384195292568429592601535479780632895313284448083525202187365362348114947 []
private def s41 : State := ⟨[15],(readVec [13243310767951007450730643877777092801533308502125460371341748426354458057168687067244347558812375392718177781124680982528292,670542806135332916349212253636231191964014446573027970]),(selectMasks 302231454903657293676480 initialPairs)⟩
private def t41 := readTree 4 4331049617098515677546902152602893668951214162186687592046866114454172407007117906037755556118826151464922203323438641666925471156192042090081389664421510889068642627258764051101122713331944659205875326758776044817451009533539037946692611734635208966664533795364296986564400507663284131284404753330932989656675895347421101010946031390528520219980 []
private def s42 : State := ⟨[112,15],(readVec [13553281638466543995968399883090910695934977878380506466840619166408896585547484751277498729895668074180458902484422135922977,148890412473641856905096026694453035680]),(selectMasks 302231454903657292087232 initialPairs)⟩
private def t42 := readTree 7 21986646287693918467575683078792804285446383271539400238265950023960605673146175928168365730854796639470316385546724171398527916529145877161059135398163880862559186376400598773702135000065186334411087108486767298515956353884888548277753040060761743836460992704296389247913473493096298533314207765056836077306614086152156096677236345113173613376066391958097635329618649232782756852966473389055508292517143286022653903948772053856 []
private def s43 : State := ⟨[15],(readVec [7954217376345863734345254837704368730455988357729521659702297390590983761255090207048822564039589135400110426931685240217712,16032554254542273205759228032763809080442230707853026049225162063919575644380756014266330371381737561823698681677675913838978,492637050372880]),(selectMasks 302231454903657293676480 initialPairs)⟩
private def t43 := readTree 7 3948953875220386982450322127349224119214750267110713949722819939189493629116467213604497622631600164441933468012510655770992008340277939487794111308041034711409241081984587703883748226231780640884265602851194942302815166541697373734288896367626925704539587587 []
private def s44 : State := ⟨[49,15],(readVec [12561556450018942771940259257501620447499666652962462900813311205200191292211916831783336401056254300282579556173021710532832,5493086667860647250732746781788005924569206346326245130881]),(selectMasks 302231454903657293659008 initialPairs)⟩
private def t44 := readTree 8 790886247808938035773203111349794493296549033320339799977535499948074950869428236741358062618957918827662159085291827672638357759043869258551968160097598858435607299368902453539276790963726839552931275494054797909544926752397855007903963916900624168558319606031998618143643742852413235755276487248752533430310783771261334324474035286765478347614814831414556846927045571280343300703252593087620755455031449289646880421362979614581661411980223038310310206631399268 []
private def s45 : State := ⟨[49,15],(readVec [11983097170974073779834277326830364998425102077320556654992688134098623852888229184729450002994743379759536607338760523808964,3019856331847052061093050811395677932938109970706799690702522044514888]),(selectMasks 302231454903657293659008 initialPairs)⟩
private def t45 := readTree 9 1899884718982061812068279126668073609592929555438913532865712417733580115800942599483454077497378573820397182986511282011634144264523255079676505640610468742152593456555544256207059201670055033271112836495146300022305670355089463571849950609599573233839338140633839817765753171088443834828331674946894632708478738671686264048592998681856190886358558404893313931109456946272802156 []
private def s46 : State := ⟨[193,49,15],(readVec [13883829797920228701018126982725136852943514275416022109173861905905906103336992814455043254745479803754039584917877139079442,2218640036488203062193036477185]),(selectMasks 302231454903657157311360 initialPairs)⟩
private def t46 := readTree 9 14068317004887533690690467253991065892083189107372105442491089654904386696908608352598224574690270038547950366572048312411282550049066230666349980202971656018860045483580441591254934186436088780480041653992227068101075623780355185444553805931721516495149607647313148441575943342623855708216461408992351296347975507063519897518852011799248377174387213393572499107509526221058970862182410285272219892101892727144919884750792795517085608884573880964932914938992588858474662053375438156 []
private def s47 : State := ⟨[82,49,15],(readVec [14544926116827598111109743784285717938008235818738525127322910723681332030869974749477758898999725439381093522201178565443860,2218640036488203062193036477185]),(selectMasks 302231454903657293069056 initialPairs)⟩
private def t47 := readTree 14 181760427761257466997645937096730338761281552808343246261711757330441749543046516189321618573622923335127958764229927122824723835909749051757992056359321877291622041885920391725977297698250128998751357769900973184019332883260105827922138306501063847762854856537825411028434706019017252063857543953580224484927426461330085074967098066090210787763680665423895938828237334081593415103555202714732162133048886423735385633281797903648043206682403403795860468267514368898364368466106957894881526961059885775504400108305174142912191142155026067882863171875332053418398626339756860407693524465738349613162850262365915599768455624340552734983287394590759846686153559242075867157821956440 []
private def s48 : State := ⟨[164,82,49,15],(readVec [16032554254542273205750268506932351411910546357717427832282650229498225974346926148004971844595821819497158286317590735814849,492637050372880]),(selectMasks 302231454903657217567488 initialPairs)⟩
private def t48 := readTree 13 87836557415114785451940761760537437794940145216244376751420782317905398531554144103857888907105465448055527227782628346360707637691831310223001535258600816492968517513014198526536027377513731995459013331724100965168239141374065526932438577000884211555272562303838198317094731085617796211632240727106436698139214392719614268829084650035851720102364725538148800619670477284731327827316412568035861899140789278902787418946346283094844295973576594863571873017932546676085983138865313786675273721796319759117584364913029890407905377594327982798594861865487622857440655348690959869988321525949657538685831199833909007727740860836716 []
private def s49 : State := ⟨[162,82,49,15],(readVec [16197828334269115854156611358876492653385102803726908444121767657055224642523926862399001217688717345628624608305136546250952,60136358688]),(selectMasks 302231454903657221763840 initialPairs)⟩
private def t49 := readTree 15 600713161514401119932594275681095218218893959805601149841461510969671506086388204611883070168094234212745755757659532097038061708771321024029439539003103779856716595242563625700020841812617334005237827954578623934226119396215312705016308442378359725761920030233637812983098281012968005264695905956771161293412051158235448931511300989895384984733487562075899166569835200341141702676638206348919014433216291738718779617936696850667007594358445969429062346607062035978043481230149432961858910104702588780731079944841334930934425422775224529073553015648985956905093189674513438585734274530159109831453922791962422470503665987903819435656392770979302402306912538420194722462121985374184555247739990476881587777848 []
private def s50 : State := ⟨[82,49,15],(readVec [13243310765488231742955139382605685647572516925966806650779036978512617007890985219050304698294228204282764933170910807261348,670542806135332916349212253636231191964014446573027970]),(selectMasks 302231454903657293069056 initialPairs)⟩
private def t50 := readTree 13 1855555587933563655371750609779147852323686755672651829245490658583397382034525134040208928638228718485534697133598148727306109844996972499981585410593857477188504678197789179169902279088349436231365020832145478338938015155006600565470937922660657685000056714257859816143469324118556801823098931356150779764443260432100302970335634500538442730442451265138774379776341861904233003385995615581855536031731377348466993779781635 []
private def s51 : State := ⟨[148,82,49,15],(readVec [16528376493722800559229298302925294288313615009733921587552558597915413820421507132107551459640088743685665972265997568327960,7340864]),(selectMasks 302231454903657251125760 initialPairs)⟩
private def t51 := readTree 15 56795771278893416112761470639486498350025905658466626221560687244070535553263373245684447555156422207636587049732249663443884995445798470093946325313869702423312387170524224642681126298304601304541955540679323784715300133837095941769930820966787249087035795552634203833194758658783570413558339647659277287595729795237158524767479172657664778135812393194140078619170030637488919687914055888696107916144057618189966810259004141257592502439989840114654570151945460570691189762210288180844139353610553670896597709779289652836288494264986641687778606325483203680974421111936716890837257081684916370792965716606073834962547523802510586530532232179688311066568689658008033510130324048914557283675161986803273190194822403321939216669113153715041043885912 []
private def s52 : State := ⟨[148,100,82,49,15],(readVec [2259724786431263279962000670040085093267649844442011670489606659220197496544634533350749299151647047279376755537632305320]),(selectMasks 302231454903657249942016 initialPairs)⟩
private def t52 := readTree 15 393348966270980412820427331508717842191311536944591323405747050791128281982412153821177538089391573694520947467308209286533977160124197443755367727322666074172423299224335754256354658683756046930282832798440215530949509582856747228066228951387306205673088140043296166676282312139571515267795538679003777279467821903901972185696043538344907014447967313719727229295837783102839748519806319933096090200239143365780730835973084196539471597401133899298189154840469330123727052674676286924575355084428697012378426939628516538080683434253002650683071576900126531700477077204446208279202750120950617133712242367221298103250031702909471938445544315409464220761405795917418836 []
private def s53 : State := ⟨[100,82,49,15],(readVec [15887776753667032199973262322308047295751872864652518726158280318118971559837791532678640602813039350401273240111764540244120,270830082579126350365360898]),(selectMasks 302231454903657291885312 initialPairs)⟩
private def t53 := readTree 15 12613729605978877922778730394010565538722409673018006070525753551014893494008158118554518299982275223557623372403737360070915032485940889452513609049988812798509397480962338375479070006942697767964918977023783276985785702071269774150375991781152542253899987243662637660016048231590009084108944832140681908427709688864631436990750953649451612365308012645843449804901285781180552904050432586013753907863225561065014617347101815643688496433557042898415248384221348065528200204370272238583111355102608293018479347584893638746544780651233913716707600719596152223345187086093887816835400988208797481327891141596381139068215179408487321359980331514304883087038591900124415449028485965897555614389445936604936353006139931624099709932581960111113588473068209703756 []
private def s54 : State := ⟨[82,49,15],(readVec [11921057600034434629258743643590885375009219229748250928478965791895668672412946190909182841981692550275840231588393422848104,3019856331847052061093050811395677932938109970706799690702522044449348]),(selectMasks 302231454903657293069056 initialPairs)⟩
private def t54 := readTree 18 251393998817808965695241758780994452284719139936911305676551403913424942713321227569144281260801730268283713643574870203431988812806970331933598596145582490376199194938680709237578974532360484259975903441487221748233095854784985643658082334466450158363013759626713400429569793957500380923093686990084952665848694884086155025520982881336263442722365610145128330365863109456484758057761657312231917855285049329135920034282768374242479386771159199027336823131601231960574709697412578737625156518860874965720170806291938433832692638951168624607773744425123247988 []
private def s55 : State := ⟨[49,15],(readVec [8016277127269915287340136148513729012122087739747077962463068561749868974714445590837602268139664144834087474047735210639444,2259724786431263279962000670040085093267664667186455609154525750374570676923827297002245127624102949778887503787607589256]),(selectMasks 302231454903657293659008 initialPairs)⟩
private def t55 := readTree 11 7124843422785004408480790867540752196334404179841082506420854668720614016341270112711442308157168916154190591145546534319585481535316619230998711149659146040293550381837150262782994007637883578832287685531418256814687571893703218316544741294243560759816739060655732059669196307288222775064524291771746281770399974943492399296598643538177837244113733707414846948347275528245920786056733967030666221547331481866411311350207199819848064113117139084087299 []
private def s56 : State := ⟨[15],(readVec [5784935808307307328672413171673192606195937316919058482912894189236525008227289364871112142923597338853033942355274403037233,12231008290565258066894452531435292497549137994212404970063762341687940283881592978886468446162000942051218867493017967935777,44999365983114422278002661636407344534070938389104600112177760]),(selectMasks 302231454903657293676480 initialPairs)⟩
private def t56 := readTree 16 348374389399327446865757975488577531964160257614620715659054920906645848254604547543964638803401662166628598206576840585807391856260353941723058170724657065522900235527507911528965474299959310889765113942298971157253849026556367066308048160809713952534970396243203893297530963707593772108886411226384919951272548626892386474055990177247161981853676736107456420854264113150872697522463609652 []
private def s57 : State := ⟨[15],(readVec [18594463910480202720110914228659177155271435213469019502834287339449332601479653525619612036503518752345346869012617132933778,4627916362611227197362176244238592372352413488486494230415242540442439120210172157474380794806352215770139477815593939370888,11921077775092995076109334074627431914255949889945957362784669213041531023090752427633865850372805263897797440633219829612817,202659127873462685568813238247042200589344742441206604318597616342351569519170]),(selectMasks 302231454903657293676480 initialPairs)⟩
private def t57 := readTree 4 2321536453565073410201433507124434339662769777097478928221783469893107355848699699833468566428400474311307780733561495209776853100088881425046333896152138661795134021001725264995971819091960453846965437551781371899994441480539431636592388173054979 []
private def s58 : State := ⟨[240,15],(readVec [13388007558739701384282672489303076476369941403578134571572128016257558516382416192082780266384385147015682670835408616702225,2218640036488203062193036477185]),(selectMasks 302231454903657057206208 initialPairs)⟩
private def t58 := readTree 8 690611056882689881188986492556530126484298047054807014797026555794239068461517237444040688969638724662512380247474674730256356687360223050949199536259127278761104300103902420631306952488099706775641515453365303841263617308919468415191910648062714835019651622773006859233583830114366359951978614111503524279114493548505704377484864441219384683003793620615667126621247002959450669501463054510533659015446055778032399395612832464000763291620194469313115772930883942913639768 []
private def s59 : State := ⟨[15],(readVec [11735165873863093862804144272935252250324194539413255494153172706747404799966733325377586230168110275958310185448833945059633,16693690928492916427226287992578136975635595740622171595876089741291691365470170792622372398100253437678172326577111728538193,3326321191256273314202395806961005626230202576578057268276615881784261818476522945060906182150036692191432634013984659874608,9255832725222454394724354744213002015572189828174947717726411806241615886561364909984683758815703268839797025450543746941090,275845310843660068354736409917002574861775472068659131976870819137520834585428136841256645111630989161353268800143889]),(selectMasks 302231454903657293676480 initialPairs)⟩
private def t59 := readTree 5 249819480768225408056523441485841107956658543525207222651807051706025265693580441128317482898676217482885570248721741892780112533717762817272512050649919865221307628380365875008430346632997662884241657215509357375261023397053202171570516143504825630988656003911879694732017991743921308675 []
private def s60 : State := ⟨[146,113,15],(readVec [15949917214676428187904132080044512445190507741105071937477000025586313252496066504265377198724471602138430969671886673838248,4035682716654633736]),(selectMasks 302231454903657254304512 initialPairs)⟩
private def t60 := readTree 14 1660480169783060728905886489634881388020399452153210525438114401777281589609827953384783201319155113859143195376136256790512053347753964692467762867345027769358711519480837781176533340292983814746563990759325303363800257558209934013560943318414263455280684807646950316425237224406571794656395273598864040159347238153117933208660058333578383875707021959792155517683232760168337026737113088702993206348518301030321215346830024820571949580884570433290160126676957559508751511324893566856083003465976768872598411796107044155604489363670267932647504079213362598339379658352620012673711420790607820179597961726239079653534909045084 []
private def s61 : State := ⟨[113,15],(readVec [11983097163278219128696088981116687976089449691313259201441939616920165831862132815990929185290213213511682611961116834857108,44999365983114422278002661636407344534070938389104600112177736]),(selectMasks 302231454903657292053376 initialPairs)⟩
private def t61 := readTree 9 35261794100548976555666904539326160745293920724869479909648798057985538389837596602570025911962609573771687710487830848446129002451579807763003532031585105321572345051344030683381991422785570655182612217898901011259459013114542925907871223210617611844888738949647044386988334537501066077708056670665000443932629616462999323312872428737127110205634036830933630071791586380959415562279158217402543436594763827812626001386937202943610622055894986484457058328473816424136998620721440934411622862584017790593754456 []
private def s62 : State := ⟨[113,15],(readVec [9255832725222454394724354744012741007992336632011828134931677834529846254382672062263408610668249706574632008127834712195969,912695572774156250166732013754544417945008309382179002334669609388583912248953269260885590546]),(selectMasks 302231454903657292053376 initialPairs)⟩
private def t62 := readTree 19 2490031943524262630214351084587234342767717141123319748791696293397154171050676287401250087163507365755014105264949992336602908688962742012520113704796701730735743538174530907901649398776991833042654239285066003847838032965633063541183821671513394805047283925922032534697691739507722328233787189509412891761832433832023380823433018013290026879385214211095455519266622958591834389934467057592324397357365240809934081026143030116234024788895877989988859809119425086841993223802816761265974135672360794334202025917597149496824296279834753797531476619023227788170873996030900631348409759269010487099358240548868621304103404528416725784781588671825963253508616797225074599256099519358326703491201675354363069546552154867729074535519906172478445930624984084846821017607484687996156216380740 []
private def s63 : State := ⟨[113,15],(readVec [19172923189525372417421993370074769775300049922203481465782690112190543835226083371540754420254267206728143288872808406516116,11404597536887434502359865114456034049926067827583421540356928165128133652699460652561980897637046691261995408471852051481536,3019856331847052061093050811395677932938109970706799690702520433803842]),(selectMasks 302231454903657292053376 initialPairs)⟩
private def t63 := readTree 4 818562912266162935932811055441602874076414074564779623097061764570888744905980416838857058482565637692242955658759579031355488529884934471455876850862340001575252913409131727340547 []
private def s64 : State := ⟨[15],(readVec [8346845464245236806316921010633306581030569834584897230736952359113292040341600525967111483345097628707639009685168928489586,13966507192826603973780904717571219583068276228301022301856533292606350565505308765610719667430946314916398346285386483114392,1033023811476117146024516745274273753528068842285404135133353429364671346909031836376571808879460991597868770094174910677672,5991548582870497415937814770271030145944455963633882249899291657782850571072094899813759096782767081906694600443063968399412,13243310767951007450730643877777092801533308502125460371341748426354458057168687067244347558812375392718177781124680982528292,670542806135332916349212253636231191964014446573027970]),(selectMasks 302231454903657293676480 initialPairs)⟩
private def t64 := readTree 7 79978996446724641522425147938017415846470107093780190946275263651883897825308963545815818943192543140179469417219620997199874190407203035536082271920196774486471070833967206746401490485007356415567511430039171017917443 []
private def s65 : State := ⟨[],(initialOptions.drop 638),initialPairs⟩
private def t65 := readTree 4 3438694277539390237421211246282498263773218877373624962532919739226089134412553672542788306185025266558089643085232121746144550412598196017376330832119311779895239366435943514323965720493090161214467 []
private def s66 : State := ⟨[],(initialOptions.drop 625),initialPairs⟩
private def t66 := readTree 13 463942474478844060530479735549098514459427943229128786157199100235013386984782975500639752255951662906981292039923382919485752091369237360393190116539295408284321571741331793269438635117151411695286966973929777891588436907873061754170404921551784872378645785304734080194516755354119322034520922921736415179804621225589093422302023598981443214493552633941918489585770234949279784469584275654695049529817752813502215507542430257530741012 []
private def s67 : State := ⟨[],(initialOptions.drop 589),initialPairs⟩
private def t67 := readTree 4 1502172313332703490884387940581914585317766497047588541514542633912561458223855805503303363738048347645207513289927944136207868309114761317031600699583039076181123634120927255663832296257711210781499499924420062164951363043832081514193900724667395 []
private def s68 : State := ⟨[],(initialOptions.drop 553),initialPairs⟩
private def t68 := readTree 4 2137179153082337445423202607488659794754163504436850202567741721914241206980810113260166543916153783026188792142296603988002353956937430339575123324091074464472820254520298018110178528815462184179811702572373326614759945775167828386307201359332355 []
private def s69 : State := ⟨[],(initialOptions.drop 517),initialPairs⟩
private def t69 := readTree 4 1136871725175299203902120335313869346485337889154170937531665423248076444032407180806637206466715452212172857069940967685379331664504519982034371251221345931802023483894158847483454967760702004914618042531059583657633053560466530591471203906601987 []
private def s70 : State := ⟨[],(initialOptions.drop 481),initialPairs⟩
private def t70 := readTree 4 1259774925431106966451040107342166870950065728235310899530688577194662469123721383936324080156632039696167310807445145662611853275640243252609489710643582552848133054010394035721791444010300622732843510663218287446636568152852128507277985120830467 []
private def s71 : State := ⟨[],(initialOptions.drop 445),initialPairs⟩
private def t71 := readTree 4 679392474567026201338577544380812863375716829167471308855534981041674197822026255792757779821821730619096022054986719249808139374848211582219466897623654765432757939851297395913621083645298097373274660400014070804051944492177523552418511982806019 []
private def s72 : State := ⟨[],(initialOptions.drop 409),initialPairs⟩
private def t72 := readTree 4 416510954467289790660836299553526802804090071915457663222169624385742457796095545080724277047805761109405534107444004059270363470212022798392575907228065815903296371417515410496282053481512425225348270905202495540341065546102529495977718850962435 []
private def s73 : State := ⟨[31],(readVec [13305370518875059003725525188586453084194115069073080790898229162578780946328762972444283544259637395132749948058546376818977,9991866441597534959751550162378418325841642120]),(selectMasks 302231454903657293675520 initialPairs)⟩
private def t73 := readTree 4 9882948962153042885970191315838130560754237254038549432695321624958858728086446427972803972257447345881250562860560512602934550647356247250647971629851547039862328062514008691136143564269300716039867811118609455030528613767271983539940394173334383562086072713179862996352583210563639796160267346779120745242051960942160704 []
private def s74 : State := ⟨[97,31],(readVec [13264051984012789504587986402442107189670587331837471291143775350028096166266160814932297454649812287834524838167511666327716,81853369889567006390284698930204002925294732247684]),(selectMasks 302231454903657292593152 initialPairs)⟩
private def t74 := readTree 11 27667487138173214278063302922381794528945287281046602234384338435684442062069687615658802831857474999836044856001483362343476669595530829527873753609757756510387652934170257912602207464127728910536150598014271767688420760925380194849846180468319791782492470860336819418842200459192685839199585985159401788779454749676171336426040036937118741161988707522541817756432374248554084267998296480202717678671462171697432249344588948889280310758559795062611947195624565141805814824823764471474048577468248285862565245158533349855697908085658383567552967442177546481574802260 []
private def s75 : State := ⟨[97,31],(readVec [13243270417833886639599903003756159903484967867017865179208866491023192782147086863883634303175766669116595531616586535567522,670542806135332916349212253636231191964014446573027970]),(selectMasks 302231454903657292593152 initialPairs)⟩
private def t75 := readTree 15 460042607939259440592373625821729254915177818435646525118672505267598036586147447905990263684207097606849382383739073643595651876978384427353968222410734041377711252280580386307857695826884757603274102890855635702330494797338946134287769009657332071585802888652466968742260315429040312973200656072689239186005613828379082632188169455366544154761020317190129582830608816331783521967726904941810549266054949013624056152589140832300460669238520730489132828043419882770699845169113806165069429893911872075073424745344064185557687359224673566218783338265026113791241429626046137341976690016572359710251983716 []
private def s76 : State := ⟨[31],(readVec [8264188246861400279596450131740340498691876057665095795097286232791323952003738767813478802910076462050189236295393539276897,4110415441448391502421146779015698654380075217316435753954512166045916595837893140930781440610155301709545888]),(selectMasks 302231454903657293675520 initialPairs)⟩
private def t76 := readTree 9 753952856030798556785577059291102879859263210192060710680331130506045859532776116704075124515581829062433908263059661518331100434223773180046160001773157670602641204420999935777429137670067657624794048863436877515868002168039064457422597314988129399442575144908871148899179463001354900603262137903055274245468163 []
private def s77 : State := ⟨[31],(readVec [18677100950344845210762714741260334997363769138859776112211085002114205458798352737640787148522984062494213864105588774674912,7974958597333197194551612345386231377003673479022965065900179797638699387094037401452437602600666645939269964237596903342992,2259724786431263279962000670040085093267664667186455609154525750374570676923827297003574436754481063209409597463170449796]),(selectMasks 302231454903657293675520 initialPairs)⟩
private def t77 := readTree 6 65650373187592285865864880453869021820804546267119193621589621210268198548713802303364210501198890914875304969005605382216945108878866952831073230626563013033350023659661964972245455819383639195667998178716233150978421310412817549682374209530975165992039629922400555757950691614839752577059568053281071659927288738341268758440297288076624 []
private def s78 : State := ⟨[225,31],(readVec [12231008290565257988911019824865328775114357321199349585320123603612328532784717411251130407778445553594472807103197092283170,9991866441597534959751550162378391935951864450]),(selectMasks 302231454903657089169408 initialPairs)⟩
private def t78 := readTree 7 7911019448084537347457943059657592270035081079309934642985334492591972930963919146930051105422910800519384541528182492130102688539901232057975364576396004959693880548046985404179380720358862624951845126077591969686497906667512783395466192699213355919295514496056254573477730000459292053301586103630948207663831791158370448534379084724803090465627458302489845806586572919868680711544557437011163520340799356650154780 []
private def s79 : State := ⟨[31],(readVec [9421187515035843780493680015363149807639375671313025243767520163299210878900109111223271434496605980515449605796866976252776,18594463910480202720110914228659177155271435213469019502645539735485287403988730504740483899615359383651323073977569932739024,7954217376345863734345254837704368730455988357716855022417548420542712267012443636471821693755576034926339569685657992430472,18511665450444908789448709488968377084048708953591444350193874947068482985359993217053281785892708869811483422418292324729218]),(selectMasks 302231454903657293675520 initialPairs)⟩
private def t79 := readTree 8 36798314406097371842852221899428657743526741473829409955933213270334628620666324095762969393548502367162380819014567629685571381411365207429847134359312445802678121410242203259725384845835848442648818944061608430562169377438545971493519353867011279872605192979395291743402082144177013798622960 []
private def s80 : State := ⟨[],(initialOptions.drop 385),initialPairs⟩
private def t80 := readTree 8 232725057272050935187795438097907425004155605678279529566407953338000733007693809154480725815271552150700576630393704111026214610637908230304924875421636405929012280060803416921579206099197474672457695712207857336658916776324382786292555025712073874488516734515408801724580117212334808881404172124026982646204768571764272613596264094108976 []
private def s81 : State := ⟨[],(initialOptions.drop 349),initialPairs⟩
private def t81 := readTree 4 2966786997928944694021800255948235964219248015755562008947805593903395332621300862200591686329546156191190355572474141230601981846498852228262448985411829575302564842058616795273568456861544415309996391172310345760067644421907199887627878444090371 []
private def s82 : State := ⟨[],(initialOptions.drop 313),initialPairs⟩
private def t82 := readTree 4 1485102191500730460161733702982901342158061496375667142187227442645729885555259963671065857855403063758826115665888210959200315604554950893189341283010767698081341281237967249598932817164817966129765674067581297123943872539011816141861879342547971 []
private def s83 : State := ⟨[],(initialOptions.drop 277),initialPairs⟩
private def t83 := readTree 4 2123523052198099277425315338502763106377665631887131163397530018010533040933160683918223547193722436188077407442110287249523328488675861301416612610017225037035986871918496011542909522616402159207337986091186014700188067822858086386223648323191811 []
private def s84 : State := ⟨[],(initialOptions.drop 241),initialPairs⟩
private def t84 := readTree 4 1618250802445189151775982660484974130122039550151233138288785936401708244720495868402076830914786499444241396985166406966590372017166404255201968525844051255367562294243262133058963305168026786107987907756830375524429415375644980065498463658427395 []
private def s85 : State := ⟨[],(initialOptions.drop 205),initialPairs⟩
private def t85 := readTree 4 809125401629575841090298323588190863873879452270050674919072955495704187608052857367138557331690912398220795274233401771331147145585272865207263515809974093068616394218588449525157896038795998856683695165655154018656246861660937966985859888628739 []
private def s86 : State := ⟨[63],(readVec [9255832725222454394724354744213002015572189828174945508870983568596765563604226833859145558935480592981234635437408789218113,1660183575539406320179718047719769707227912130078364502577951673076544057501041217]),(selectMasks 302231454903657293643776 initialPairs)⟩
private def t86 := readTree 8 2657470171582018449072196698991094377365371103754975333490989783235683649186186776207058425514791600068887683609646480018347463420677865962101605762427998066470713842507668854036519730039420554432346984603849829884991325742625213711007121650525671463495162800760723378540819131209496393831596466442547102608393250737905498304086841521682900995115513560344354106602974176531580336344046528936309460236704475597044862638049820498366931968021293838360426634602183440153070631573328286570848492 []
private def s87 : State := ⟨[],(initialOptions.drop 176),initialPairs⟩
private def t87 := readTree 4 17790967398525186370009096302150373822815142532869138196975991014141093831232554232393559356881820047126162882146262746994195072216600298678156929740786393113972922372397768183291926222811357729965059 []
private def s88 : State := ⟨[],(initialOptions.drop 163),initialPairs⟩
private def t88 := readTree 10 8194003994995805367414211673196985188225100927637822190383608854101001447448337150220297586701014011517683164107020457348169486783794271092914733473054819964378795243790404118144708656748838307034109569311439464677992384554649788858841847864865737556126804059347163744759539691860392250155463588707993225990802863481264171584609220071742875286181378304280280 []
private def s89 : State := ⟨[],(initialOptions.drop 127),initialPairs⟩
private def t89 := readTree 4 1727497913212288507675657064148486130186609794698279607010162999076695757322688017696606052169309101173611105997108318661378943397442574104494580899980218301402143489465792930696866208168095730441681278176687184954838650698986060084022777909134339 []
private def s90 : State := ⟨[],(initialOptions.drop 91),initialPairs⟩
private def t90 := readTree 4 2167905370914748428492349908521586190274620645896807127605641009190890146057752916492436453133409425954551868532628023068426133850373646783715319406867299276559913061998349984025432921797958532064540375142507133272870437288040803675049098739893251 []
private def s91 : State := ⟨[],(initialOptions.drop 55),initialPairs⟩
private def t91 := readTree 6 1037779108033075351716067040414794995249395458552819390677945584288019221794648069490478664037493718271255382168913985533483600664365814220344673076861807900276759902654660577920300835253439365178288541950485868645495271752481808813506570866445378275041010588919474325938763033259475874945332810342340348861703858132189062783748031315588084900382556 []
private def s92 : State := ⟨[],(initialOptions.drop 11),initialPairs⟩
private def t92 := readTree 5 10652325331543303690009874466176988793437638449076847703309989019777767174118298186757171760274954139776855833227680221763286433957107860068699501874828063125417392554995508726986777945545132434777215474438799824490919459105790293594338354713326320821481405383394068675721695942325155523213634723431427 []
private def s93 : State := ⟨[],initialOptions,initialPairs⟩
private def t93 := readTree 6 2849855249550744702913115854295458021549166241467194065890503112334232005707441308338777442642958578151512382022673319708863137801289398320553313345606981268558871175693321473505331667680961192 []
set_option maxRecDepth 18000 in
set_option maxHeartbeats 40000000 in
private theorem v93 : Valid 10 s93 := by
  have h0 : Valid 10 s0 := checked (dict := table) (targets := []) dictProof t0 s0 (by decide +kernel) (knownNil _)
  have h1 : Valid 10 s1 := checked (dict := table) (targets := [s0]) dictProof t1 s1 (by decide +kernel) (knownCons h0 (knownNil _))
  clear h0
  have h2 : Valid 10 s2 := checked (dict := table) (targets := []) dictProof t2 s2 (by decide +kernel) (knownNil _)
  have h3 : Valid 10 s3 := checked (dict := table) (targets := []) dictProof t3 s3 (by decide +kernel) (knownNil _)
  have h4 : Valid 10 s4 := checked (dict := table) (targets := [s3]) dictProof t4 s4 (by decide +kernel) (knownCons h3 (knownNil _))
  clear h3
  have h5 : Valid 10 s5 := checked (dict := table) (targets := [s2]) dictProof t5 s5 (by decide +kernel) (knownCons h2 (knownNil _))
  clear h2
  have h6 : Valid 10 s6 := checked (dict := table) (targets := []) dictProof t6 s6 (by decide +kernel) (knownNil _)
  have h7 : Valid 10 s7 := checked (dict := table) (targets := [s6]) dictProof t7 s7 (by decide +kernel) (knownCons h6 (knownNil _))
  clear h6
  have h8 : Valid 10 s8 := checked (dict := table) (targets := []) dictProof t8 s8 (by decide +kernel) (knownNil _)
  have h9 : Valid 10 s9 := checked (dict := table) (targets := []) dictProof t9 s9 (by decide +kernel) (knownNil _)
  have h10 : Valid 10 s10 := checked (dict := table) (targets := [s9,s8]) dictProof t10 s10 (by decide +kernel) (knownCons h9 (knownCons h8 (knownNil _)))
  clear h9 h8
  have h11 : Valid 10 s11 := checked (dict := table) (targets := []) dictProof t11 s11 (by decide +kernel) (knownNil _)
  have h12 : Valid 10 s12 := checked (dict := table) (targets := [s11]) dictProof t12 s12 (by decide +kernel) (knownCons h11 (knownNil _))
  clear h11
  have h13 : Valid 10 s13 := checked (dict := table) (targets := []) dictProof t13 s13 (by decide +kernel) (knownNil _)
  have h14 : Valid 10 s14 := checked (dict := table) (targets := []) dictProof t14 s14 (by decide +kernel) (knownNil _)
  have h15 : Valid 10 s15 := checked (dict := table) (targets := []) dictProof t15 s15 (by decide +kernel) (knownNil _)
  have h16 : Valid 10 s16 := checked (dict := table) (targets := []) dictProof t16 s16 (by decide +kernel) (knownNil _)
  have h17 : Valid 10 s17 := checked (dict := table) (targets := []) dictProof t17 s17 (by decide +kernel) (knownNil _)
  have h18 : Valid 10 s18 := checked (dict := table) (targets := [s16]) dictProof t18 s18 (by decide +kernel) (knownCons h16 (knownNil _))
  clear h16
  have h19 : Valid 10 s19 := checked (dict := table) (targets := [s15,s14,s13]) dictProof t19 s19 (by decide +kernel) (knownCons h15 (knownCons h14 (knownCons h13 (knownNil _))))
  clear h15 h14 h13
  have h20 : Valid 10 s20 := checked (dict := table) (targets := []) dictProof t20 s20 (by decide +kernel) (knownNil _)
  have h21 : Valid 10 s21 := checked (dict := table) (targets := []) dictProof t21 s21 (by decide +kernel) (knownNil _)
  have h22 : Valid 10 s22 := checked (dict := table) (targets := []) dictProof t22 s22 (by decide +kernel) (knownNil _)
  have h23 : Valid 10 s23 := checked (dict := table) (targets := [s22]) dictProof t23 s23 (by decide +kernel) (knownCons h22 (knownNil _))
  clear h22
  have h24 : Valid 10 s24 := checked (dict := table) (targets := []) dictProof t24 s24 (by decide +kernel) (knownNil _)
  have h25 : Valid 10 s25 := checked (dict := table) (targets := [s24]) dictProof t25 s25 (by decide +kernel) (knownCons h24 (knownNil _))
  clear h24
  have h26 : Valid 10 s26 := checked (dict := table) (targets := [s17,s18,s19]) dictProof t26 s26 (by decide +kernel) (knownCons h17 (knownCons h18 (knownCons h19 (knownNil _))))
  clear h17 h18 h19
  have h27 : Valid 10 s27 := checked (dict := table) (targets := []) dictProof t27 s27 (by decide +kernel) (knownNil _)
  have h28 : Valid 10 s28 := checked (dict := table) (targets := []) dictProof t28 s28 (by decide +kernel) (knownNil _)
  have h29 : Valid 10 s29 := checked (dict := table) (targets := []) dictProof t29 s29 (by decide +kernel) (knownNil _)
  have h30 : Valid 10 s30 := checked (dict := table) (targets := []) dictProof t30 s30 (by decide +kernel) (knownNil _)
  have h31 : Valid 10 s31 := checked (dict := table) (targets := [s27]) dictProof t31 s31 (by decide +kernel) (knownCons h27 (knownNil _))
  clear h27
  have h32 : Valid 10 s32 := checked (dict := table) (targets := [s30,s29,s28,s31]) dictProof t32 s32 (by decide +kernel) (knownCons h30 (knownCons h29 (knownCons h28 (knownCons h31 (knownNil _)))))
  clear h30 h29 h28 h31
  have h33 : Valid 10 s33 := checked (dict := table) (targets := [s32,s25,s23,s21,s20,s26]) dictProof t33 s33 (by decide +kernel) (knownCons h32 (knownCons h25 (knownCons h23 (knownCons h21 (knownCons h20 (knownCons h26 (knownNil _)))))))
  clear h32 h25 h23 h21 h20 h26
  have h34 : Valid 10 s34 := checked (dict := table) (targets := [s1]) dictProof t34 s34 (by decide +kernel) (knownCons h1 (knownNil _))
  clear h1
  have h35 : Valid 10 s35 := checked (dict := table) (targets := [s33,s12,s10,s7,s4,s5,s34]) dictProof t35 s35 (by decide +kernel) (knownCons h33 (knownCons h12 (knownCons h10 (knownCons h7 (knownCons h4 (knownCons h5 (knownCons h34 (knownNil _))))))))
  clear h33 h12 h10 h7 h4 h5 h34
  have h36 : Valid 10 s36 := checked (dict := table) (targets := [s35]) dictProof t36 s36 (by decide +kernel) (knownCons h35 (knownNil _))
  clear h35
  have h37 : Valid 10 s37 := checked (dict := table) (targets := [s36]) dictProof t37 s37 (by decide +kernel) (knownCons h36 (knownNil _))
  clear h36
  have h38 : Valid 10 s38 := checked (dict := table) (targets := [s37]) dictProof t38 s38 (by decide +kernel) (knownCons h37 (knownNil _))
  clear h37
  have h39 : Valid 10 s39 := checked (dict := table) (targets := [s38]) dictProof t39 s39 (by decide +kernel) (knownCons h38 (knownNil _))
  clear h38
  have h40 : Valid 10 s40 := checked (dict := table) (targets := [s39]) dictProof t40 s40 (by decide +kernel) (knownCons h39 (knownNil _))
  clear h39
  have h41 : Valid 10 s41 := checked (dict := table) (targets := []) dictProof t41 s41 (by decide +kernel) (knownNil _)
  have h42 : Valid 10 s42 := checked (dict := table) (targets := []) dictProof t42 s42 (by decide +kernel) (knownNil _)
  have h43 : Valid 10 s43 := checked (dict := table) (targets := [s42,s41]) dictProof t43 s43 (by decide +kernel) (knownCons h42 (knownCons h41 (knownNil _)))
  clear h42 h41
  have h44 : Valid 10 s44 := checked (dict := table) (targets := []) dictProof t44 s44 (by decide +kernel) (knownNil _)
  have h45 : Valid 10 s45 := checked (dict := table) (targets := [s44]) dictProof t45 s45 (by decide +kernel) (knownCons h44 (knownNil _))
  clear h44
  have h46 : Valid 10 s46 := checked (dict := table) (targets := []) dictProof t46 s46 (by decide +kernel) (knownNil _)
  have h47 : Valid 10 s47 := checked (dict := table) (targets := []) dictProof t47 s47 (by decide +kernel) (knownNil _)
  have h48 : Valid 10 s48 := checked (dict := table) (targets := []) dictProof t48 s48 (by decide +kernel) (knownNil _)
  have h49 : Valid 10 s49 := checked (dict := table) (targets := []) dictProof t49 s49 (by decide +kernel) (knownNil _)
  have h50 : Valid 10 s50 := checked (dict := table) (targets := [s48,s47]) dictProof t50 s50 (by decide +kernel) (knownCons h48 (knownCons h47 (knownNil _)))
  clear h48 h47
  have h51 : Valid 10 s51 := checked (dict := table) (targets := []) dictProof t51 s51 (by decide +kernel) (knownNil _)
  have h52 : Valid 10 s52 := checked (dict := table) (targets := []) dictProof t52 s52 (by decide +kernel) (knownNil _)
  have h53 : Valid 10 s53 := checked (dict := table) (targets := []) dictProof t53 s53 (by decide +kernel) (knownNil _)
  have h54 : Valid 10 s54 := checked (dict := table) (targets := [s51,s49,s50]) dictProof t54 s54 (by decide +kernel) (knownCons h51 (knownCons h49 (knownCons h50 (knownNil _))))
  clear h51 h49 h50
  have h55 : Valid 10 s55 := checked (dict := table) (targets := [s46,s45]) dictProof t55 s55 (by decide +kernel) (knownCons h46 (knownCons h45 (knownNil _)))
  clear h46 h45
  have h56 : Valid 10 s56 := checked (dict := table) (targets := [s52,s53,s54,s55,s43]) dictProof t56 s56 (by decide +kernel) (knownCons h52 (knownCons h53 (knownCons h54 (knownCons h55 (knownCons h43 (knownNil _))))))
  clear h52 h53 h54 h55 h43
  have h57 : Valid 10 s57 := checked (dict := table) (targets := [s56]) dictProof t57 s57 (by decide +kernel) (knownCons h56 (knownNil _))
  clear h56
  have h58 : Valid 10 s58 := checked (dict := table) (targets := []) dictProof t58 s58 (by decide +kernel) (knownNil _)
  have h59 : Valid 10 s59 := checked (dict := table) (targets := [s57]) dictProof t59 s59 (by decide +kernel) (knownCons h57 (knownNil _))
  clear h57
  have h60 : Valid 10 s60 := checked (dict := table) (targets := []) dictProof t60 s60 (by decide +kernel) (knownNil _)
  have h61 : Valid 10 s61 := checked (dict := table) (targets := []) dictProof t61 s61 (by decide +kernel) (knownNil _)
  have h62 : Valid 10 s62 := checked (dict := table) (targets := [s60,s61]) dictProof t62 s62 (by decide +kernel) (knownCons h60 (knownCons h61 (knownNil _)))
  clear h60 h61
  have h63 : Valid 10 s63 := checked (dict := table) (targets := [s62]) dictProof t63 s63 (by decide +kernel) (knownCons h62 (knownNil _))
  clear h62
  have h64 : Valid 10 s64 := checked (dict := table) (targets := [s58,s59]) dictProof t64 s64 (by decide +kernel) (knownCons h58 (knownCons h59 (knownNil _)))
  clear h58 h59
  have h65 : Valid 10 s65 := checked (dict := table) (targets := [s40]) dictProof t65 s65 (by decide +kernel) (knownCons h40 (knownNil _))
  clear h40
  have h66 : Valid 10 s66 := checked (dict := table) (targets := [s63,s64,s65]) dictProof t66 s66 (by decide +kernel) (knownCons h63 (knownCons h64 (knownCons h65 (knownNil _))))
  clear h63 h64 h65
  have h67 : Valid 10 s67 := checked (dict := table) (targets := [s66]) dictProof t67 s67 (by decide +kernel) (knownCons h66 (knownNil _))
  clear h66
  have h68 : Valid 10 s68 := checked (dict := table) (targets := [s67]) dictProof t68 s68 (by decide +kernel) (knownCons h67 (knownNil _))
  clear h67
  have h69 : Valid 10 s69 := checked (dict := table) (targets := [s68]) dictProof t69 s69 (by decide +kernel) (knownCons h68 (knownNil _))
  clear h68
  have h70 : Valid 10 s70 := checked (dict := table) (targets := [s69]) dictProof t70 s70 (by decide +kernel) (knownCons h69 (knownNil _))
  clear h69
  have h71 : Valid 10 s71 := checked (dict := table) (targets := [s70]) dictProof t71 s71 (by decide +kernel) (knownCons h70 (knownNil _))
  clear h70
  have h72 : Valid 10 s72 := checked (dict := table) (targets := [s71]) dictProof t72 s72 (by decide +kernel) (knownCons h71 (knownNil _))
  clear h71
  have h73 : Valid 10 s73 := checked (dict := table) (targets := []) dictProof t73 s73 (by decide +kernel) (knownNil _)
  have h74 : Valid 10 s74 := checked (dict := table) (targets := []) dictProof t74 s74 (by decide +kernel) (knownNil _)
  have h75 : Valid 10 s75 := checked (dict := table) (targets := [s74]) dictProof t75 s75 (by decide +kernel) (knownCons h74 (knownNil _))
  clear h74
  have h76 : Valid 10 s76 := checked (dict := table) (targets := [s75,s73]) dictProof t76 s76 (by decide +kernel) (knownCons h75 (knownCons h73 (knownNil _)))
  clear h75 h73
  have h77 : Valid 10 s77 := checked (dict := table) (targets := [s76]) dictProof t77 s77 (by decide +kernel) (knownCons h76 (knownNil _))
  clear h76
  have h78 : Valid 10 s78 := checked (dict := table) (targets := []) dictProof t78 s78 (by decide +kernel) (knownNil _)
  have h79 : Valid 10 s79 := checked (dict := table) (targets := [s78,s77]) dictProof t79 s79 (by decide +kernel) (knownCons h78 (knownCons h77 (knownNil _)))
  clear h78 h77
  have h80 : Valid 10 s80 := checked (dict := table) (targets := [s79,s72]) dictProof t80 s80 (by decide +kernel) (knownCons h79 (knownCons h72 (knownNil _)))
  clear h79 h72
  have h81 : Valid 10 s81 := checked (dict := table) (targets := [s80]) dictProof t81 s81 (by decide +kernel) (knownCons h80 (knownNil _))
  clear h80
  have h82 : Valid 10 s82 := checked (dict := table) (targets := [s81]) dictProof t82 s82 (by decide +kernel) (knownCons h81 (knownNil _))
  clear h81
  have h83 : Valid 10 s83 := checked (dict := table) (targets := [s82]) dictProof t83 s83 (by decide +kernel) (knownCons h82 (knownNil _))
  clear h82
  have h84 : Valid 10 s84 := checked (dict := table) (targets := [s83]) dictProof t84 s84 (by decide +kernel) (knownCons h83 (knownNil _))
  clear h83
  have h85 : Valid 10 s85 := checked (dict := table) (targets := [s84]) dictProof t85 s85 (by decide +kernel) (knownCons h84 (knownNil _))
  clear h84
  have h86 : Valid 10 s86 := checked (dict := table) (targets := []) dictProof t86 s86 (by decide +kernel) (knownNil _)
  have h87 : Valid 10 s87 := checked (dict := table) (targets := [s85]) dictProof t87 s87 (by decide +kernel) (knownCons h85 (knownNil _))
  clear h85
  have h88 : Valid 10 s88 := checked (dict := table) (targets := [s86,s87]) dictProof t88 s88 (by decide +kernel) (knownCons h86 (knownCons h87 (knownNil _)))
  clear h86 h87
  have h89 : Valid 10 s89 := checked (dict := table) (targets := [s88]) dictProof t89 s89 (by decide +kernel) (knownCons h88 (knownNil _))
  clear h88
  have h90 : Valid 10 s90 := checked (dict := table) (targets := [s89]) dictProof t90 s90 (by decide +kernel) (knownCons h89 (knownNil _))
  clear h89
  have h91 : Valid 10 s91 := checked (dict := table) (targets := [s90]) dictProof t91 s91 (by decide +kernel) (knownCons h90 (knownNil _))
  clear h90
  have h92 : Valid 10 s92 := checked (dict := table) (targets := [s91]) dictProof t92 s92 (by decide +kernel) (knownCons h91 (knownNil _))
  clear h91
  have h93 : Valid 10 s93 := checked (dict := table) (targets := [s92]) dictProof t93 s93 (by decide +kernel) (knownCons h92 (knownNil _))
  clear h92
  exact h93
end SupportCertificate

open SupportCertificate in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem initialCheck : startOK 10 9 s93 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro L hsize hlin _ _ _ _ hmax _ hs
  exact SupportCertificate.solve (by decide) _ initialCheck SupportCertificate.v93 L hsize hlin hmax hs
