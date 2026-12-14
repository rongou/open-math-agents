import OMAStatements.S_oeis_a229016
import Mathlib

namespace OMAUnpack
def u (a : Nat) : List (Nat × Nat) → Nat
  | [] => a
  | (s, 0) :: r => u (Nat.shiftLeft a s) r
  | (s, 1) :: r => u (Nat.lor (Nat.shiftLeft a s) (Nat.sub (Nat.shiftLeft 1 s) 1)) r
  | (s, v) :: r => u (Nat.lor (Nat.shiftLeft a s) v) r
end OMAUnpack

/-! STATUS: NEW

The distinct sliding-median arrays in OEIS A229016. The polynomial is due to
R. H. Hardin and the conjectured generating function and recurrence to Colin
Barker. Thresholding a median returns the majority of the three threshold
bits (Fitch, Coyle and Gallagher, 1984, doi:10.1109/TASSP.1984.1164468).
Reading the alphabet in ascending order, each threshold word represents one
possible median array. At a given input threshold, several masks can witness
the same output prefix. Keeping their set counts each output once.

The declarations below identify the original image with this language. They
then check the finite transitions and a vector recurrence using exact natural
numbers and derive all three claims for the original sequence. An alternative
proof by rank patterns and gaps is available at
https://github.com/Mapika/open-math-agents/tree/27356ca7e3650b42a8ccf215b55889e0940e3aea/research/distinct-sliding-medians.
-/

namespace SlidingMedian
abbrev Mask := BitVec 8
abbrev Label := BitVec 6

def med (t : Mask) : Label := (((t &&& (t >>> 1)) ||| ((t >>> 1) &&& (t >>> 2)) ||| (t &&& (t >>> 2)))).setWidth 6

def admissible (s t : Mask) : Bool :=
  let fresh := s ^^^ t
  (s &&& t == s) && (fresh &&& (fresh <<< 1) == 0)

def advance (S : Finset Mask) (y : Label) : Finset Mask :=
  Finset.univ.filter fun t => med t = y ∧ ∃ s ∈ S, admissible s t = true

def ways : ℕ → Finset Mask → ℕ
  | 0, S => if (255 : Mask) ∈ S then 1 else 0
  | n+1, S => ∑ y : Label, ways n (advance S y)

end SlidingMedian

namespace SlidingMedian
open OMA.S_oeis_a229016

def bit {d : ℕ} (b : BitVec d) (i : Fin d) : Bool := b.getLsbD i.val

def lower (i : Fin 7) : Fin 8 := ⟨i.val,by omega⟩
def upper (i : Fin 7) : Fin 8 := ⟨i.val+1,by omega⟩

private def encodeBits {d : ℕ} (b : Fin d → Bool) : BitVec d :=
  (BitVec.ofBoolListLE (List.ofFn b)).cast (by simp)

@[simp] private theorem bit_encode {d : ℕ} (b : Fin d → Bool) (i : Fin d) : bit (encodeBits b) i = b i := by
  simp only [bit,encodeBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [i.isLt]

theorem bit_ext {d : ℕ} {u v : BitVec d} (h : ∀ i, bit u i = bit v i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact h ⟨j,hj⟩

def threshold {d m : ℕ} (x : Fin d → Fin m) (k : ℕ) : BitVec d :=
  encodeBits (fun j => decide ((x j).val < k))

@[simp] theorem bit_threshold {d m : ℕ} (x : Fin d → Fin m) (k : ℕ) (i : Fin d) :
    bit (threshold x k) i = decide ((x i).val < k) := bit_encode _ _

private theorem contains_bits (s t : Mask) : s &&& t = s ↔
    ∀ j : Fin 8, bit s j = true → bit t j = true := by
  constructor
  · intro he j h
    have hh := congrArg (fun z : Mask => bit z j) he
    change s.getLsbD j.val = true at h
    simpa [bit, h] using hh
  · intro h
    apply bit_ext; intro j
    change (s &&& t).getLsbD j.val = s.getLsbD j.val
    rw [BitVec.getLsbD_and]
    change (bit s j && bit t j) = bit s j
    cases hs : bit s j with
    | false => rfl
    | true => simp [h j hs]

private theorem isolated_bits (x : Mask) : x &&& (x <<< 1) = 0 ↔
    ∀ i : Fin 7, ¬ (bit x (lower i) = true ∧ bit x (upper i) = true) := by
  have shift (i : Fin 7) : bit (x &&& (x <<< 1)) (upper i) =
      (bit x (upper i) && bit x (lower i)) := by
    simp [bit,upper,lower,show i.val+1<8 by omega,show i.val<8 by omega]
  constructor
  · intro he i ⟨ha,hb⟩
    have p := shift i
    rw [he,ha,hb] at p
    simp [bit] at p
  · intro h
    apply bit_ext
    refine Fin.cases ?_ (fun i => ?_)
    · simp [bit]
    · change bit (x &&& (x <<< 1)) (upper i) = bit 0 (upper i)
      rw [shift]
      by_cases hi : bit x (lower i) = true
      · have hf : bit x (upper i) = false := by
          cases he : bit x (upper i)
          · rfl
          · exact False.elim (h i ⟨hi,he⟩)
        rw [hf]; simp [bit]
      · have hf : bit x (lower i) = false := by simpa using hi
        rw [hf]; simp [bit]

theorem adm_bits (s t : Mask) : admissible s t = true ↔
    (∀ j : Fin 8, bit s j = true → bit t j = true) ∧
    ∀ j : Fin 7, ¬ (bit s (lower j) = false ∧ bit t (lower j) = true ∧
      bit s (upper j) = false ∧ bit t (upper j) = true) := by
  simp only [admissible,Bool.and_eq_true,beq_iff_eq,contains_bits,isolated_bits]
  refine and_congr_right (fun h => forall_congr' (fun i => ?_))
  have fresh (j : Fin 8) : bit (s ^^^ t) j = true ↔ bit s j = false ∧ bit t j = true := by
    change (s ^^^ t).getLsbD j.val = true ↔ _
    rw [BitVec.getLsbD_xor]
    change (bit s j ^^ bit t j) = true ↔ _
    cases hs : bit s j with
    | false => simp
    | true => simp [h j hs]
  rw [fresh, fresh]
  tauto

private theorem med_bit (s : Mask) (j : Fin 6) :
    bit (med s) j =
      ((bit s ⟨j.val,by omega⟩ && bit s ⟨j.val+1,by omega⟩) ||
       (bit s ⟨j.val+1,by omega⟩ && bit s ⟨j.val+2,by omega⟩) ||
       (bit s ⟨j.val,by omega⟩ && bit s ⟨j.val+2,by omega⟩)) := by
  simp [bit,med,j.isLt,Nat.add_comm]

theorem med_threshold (n : ℕ) (x : Fin 8 → Fin (n+1)) (k : ℕ) :
    med (threshold x k) = threshold (medArray n x) k := by
  apply bit_ext
  intro j
  rw [med_bit]
  simp only [bit_threshold,medArray,median3]
  apply Bool.eq_iff_iff.mpr
  simp
  tauto

theorem first_mask {m : ℕ} (x : Fin 8 → Fin m) : threshold x 0 = 0 := by
  apply bit_ext; intro j; rw [bit_threshold]; simp [bit]

theorem last_mask {m : ℕ} (x : Fin 8 → Fin m) : threshold x m = 255 := by
  apply bit_ext; intro j
  rw [bit_threshold,decide_eq_true (x j).isLt]
  fin_cases j <;> rfl

theorem input_step {n : ℕ} {x : Fin 8 → Fin (n+1)} (hx : noAdjEq n x) (k : ℕ) :
    admissible (threshold x k) (threshold x (k+1)) = true := by
  rw [adm_bits]
  simp only [bit_threshold,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · intro j hj; omega
  · intro j h
    apply hx j
    apply Fin.ext
    change (x (lower j)).val = (x (upper j)).val
    omega

def outputWord {m : ℕ} (y : Fin 6 → Fin m) (k : Fin m) : Label := threshold y (k.val+1)

theorem word_inj {m : ℕ} : Function.Injective (@outputWord m) := by
  intro y z e
  funext j
  apply Fin.ext
  have h (k:Fin m) : ((y j).val < k.val+1) ↔ ((z j).val < k.val+1) := by
    have t := congrArg (fun s => bit s j) (congrFun e k)
    simpa [outputWord] using t
  have := h (y j); have := h (z j); omega

end SlidingMedian

namespace SlidingMedian

/-- Distinct output words with at least one accepting hidden mask history. -/
def Accept {m : ℕ} (S : Finset Mask) (w : Fin m → Label) : Prop :=
  ∃ f : Fin (m+1) → Mask, f 0 ∈ S ∧ f (Fin.last m) = 255 ∧
    ∀ j : Fin m, admissible (f j.castSucc) (f j.succ) = true ∧ med (f j.succ) = w j

private theorem accept_step {m : ℕ} {S : Finset Mask} (w : Fin (m+1) → Label) :
    Accept S w ↔ Accept (advance S (w 0)) (fun i => w i.succ) := by
  constructor
  · rintro ⟨f, h0, he, hf⟩
    refine ⟨fun j => f j.succ, ?_, he, fun j => hf j.succ⟩
    simpa [advance] using And.intro (hf 0).2 (show ∃ s ∈ S, admissible s (f (0 : Fin (m+1)).succ) = true from
      ⟨f 0,h0,(hf 0).1⟩)
  · rintro ⟨f, h0, he, hf⟩
    simp only [advance, Finset.mem_filter, Finset.mem_univ, true_and] at h0
    obtain ⟨hm,s,hs,ha⟩ := h0
    refine ⟨Fin.cons s f, by simpa, by exact he, ?_⟩
    refine Fin.cases ?_ (fun j => ?_) 
    · simpa using And.intro ha hm
    · exact hf j

private noncomputable def splitWords {m : ℕ} (S : Finset Mask) :
    {w : Fin (m+1) → Label // Accept S w} ≃
    (Σ y : Label, {w : Fin m → Label // Accept (advance S y) w}) where
  toFun w := ⟨w.1 0, fun i => w.1 i.succ, (accept_step _).mp w.2⟩
  invFun q := ⟨Fin.cons q.1 q.2.1, (accept_step _).mpr (by simpa using q.2.2)⟩
  left_inv w := by apply Subtype.ext; funext j; exact Fin.cases rfl (fun _ => rfl) j
  right_inv q := by rcases q with ⟨y,w,hw⟩; rfl

theorem card_words (m : ℕ) (S : Finset Mask) :
    Nat.card {w : Fin m → Label // Accept S w} = ways m S := by
  induction m generalizing S with
  | zero =>
    classical
    have h (w : Fin 0 → Label) : Accept S w ↔ (255 : Mask) ∈ S := by
      constructor
      · rintro ⟨f,hf,he,_⟩
        simpa [←he] using hf
      · intro hh
        exact ⟨fun _ => 255,hh,rfl,fun j => j.elim0⟩
    by_cases hs : (255 : Mask) ∈ S
    · simp only [ways, if_pos hs]
      exact Nat.card_eq_one_iff_exists.mpr ⟨⟨Fin.elim0,(h _).mpr hs⟩,fun g => Subsingleton.elim _ _⟩
    · let : IsEmpty {w : Fin 0 → Label // Accept S w} := ⟨fun w => hs ((h _).mp w.2)⟩
      rw [Nat.card_of_isEmpty,ways,if_neg hs]
  | succ m ih =>
    classical
    rw [Nat.card_congr (splitWords S),Nat.card_sigma]
    simp only [ih,ways]

end SlidingMedian

namespace SlidingMedian
open OMA.S_oeis_a229016

theorem forward {n : ℕ} {x : Fin 8 → Fin (n+1)} (hx : noAdjEq n x) :
    Accept ({0} : Finset Mask) (outputWord (medArray n x)) := by
  refine ⟨fun k => threshold x k.val, by simp [first_mask], last_mask x, ?_⟩
  exact fun k => ⟨input_step hx k.val,med_threshold n x (k.val+1)⟩

theorem card_via_thresholds
    (decode : ∀ {n : ℕ} {w : Fin (n+1) → Label}, Accept ({0} : Finset Mask) w →
      ∃ x : Fin 8 → Fin (n+1), noAdjEq n x ∧ outputWord (medArray n x) = w) (n : ℕ) :
    a n = ways (n+1) ({0} : Finset Mask) := by
  classical
  let I := (Finset.univ.filter (noAdjEq n)).image (medArray n)
  let g (v : ↥I) : {w : Fin (n+1) → Label // Accept ({0} : Finset Mask) w} :=
    ⟨outputWord v.1, by
      obtain ⟨x,hx,e⟩ := Finset.mem_image.mp v.2
      rw [←e]
      exact forward (Finset.mem_filter.mp hx).2⟩
  have eq := Equiv.ofBijective g (by
    constructor
    · intro v u e
      exact Subtype.ext (word_inj (congrArg Subtype.val e))
    · intro w
      obtain ⟨x,hx,e⟩ := decode w.2
      exact ⟨⟨medArray n x,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩⟩,
        Subtype.ext e⟩)
  rw [← card_words]
  simpa only [a,I,Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr eq

end SlidingMedian

namespace SlidingMedian
open OMA.S_oeis_a229016

/-- Each coordinate first appears at a unique alphabet level. -/
private theorem firstHit {m : ℕ} {f : Fin (m+2) → Mask}
    (h0 : f 0 = 0) (he : f (Fin.last (m+1)) = 255)
    (hf : ∀ k : Fin (m+1), admissible (f k.castSucc) (f k.succ) = true) (j : Fin 8) :
    ∃ x : Fin (m+1), ∀ k, bit (f k) j = true ↔ x.val < k.val := by
  classical
  have hm : Monotone (fun k => bit (f k) j = true) :=
    Fin.monotone_iff_le_succ.mpr (fun k => (adm_bits _ _ |>.mp (hf k)).1 j)
  let S : Finset (Fin (m+2)) := Finset.univ.filter (fun k => bit (f k) j = true)
  have hlast : Fin.last (m+1) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, he]
    fin_cases j <;> rfl
  have hs : S.Nonempty := ⟨_,hlast⟩
  let p := S.min' hs
  have hp : bit (f p) j = true := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have hp0 : p ≠ 0 := by
    intro e
    rw [e,h0] at hp
    simp [bit] at hp
  have hpos : 0 < p.val := by
    by_contra! hn
    exact hp0 (Fin.ext (show p.val = 0 by omega))
  refine ⟨⟨p.val-1,by have := p.isLt; omega⟩,?_⟩
  intro k
  change (bit (f k) j = true ↔ p.val-1 < k.val)
  constructor
  · intro h
    have hle : p ≤ k := S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    change p.val ≤ k.val at hle
    omega
  · intro h
    exact hm (show p ≤ k from (show p.val ≤ k.val by omega)) hp

theorem decode {n : ℕ} {w : Fin (n+1) → Label} (hw : Accept ({0} : Finset Mask) w) :
    ∃ x : Fin 8 → Fin (n+1), noAdjEq n x ∧ outputWord (medArray n x) = w := by
  classical
  obtain ⟨f,h0,he,hstep⟩ := hw
  have hz : f 0 = 0 := by simpa using h0
  choose x h using firstHit hz he (fun k => (hstep k).1)
  have hx (k : Fin (n+2)) : threshold x k.val = f k := by
    apply bit_ext
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [bit_threshold, decide_eq_true_eq]
    exact (h j k).symm
  refine ⟨x,?_,?_⟩
  · intro j ej
    change x (lower j) = x (upper j) at ej
    let k := x (lower j)
    have hkl : (x (lower j)).val = k.val := rfl
    have hku : (x (upper j)).val = k.val := congrArg Fin.val ej.symm
    have hbefore (i : Fin 8) (e : (x i).val = k.val) : bit (f k.castSucc) i = false := by
      rw [←hx,bit_threshold]
      simp [e]
    have hafter (i : Fin 8) (e : (x i).val = k.val) : bit (f k.succ) i = true := by
      rw [←hx,bit_threshold]
      simp [e]
    exact ((adm_bits _ _).mp (hstep k).1).2 j
      ⟨hbefore _ hkl,hafter _ hkl,hbefore _ hku,hafter _ hku⟩
  · funext k
    change threshold (medArray n x) k.succ.val = w k
    rw [←med_threshold,hx]
    exact (hstep k).2

end SlidingMedian

namespace SlidingMedian

theorem source_ways (n : ℕ) : OMA.S_oeis_a229016.a n = ways (n+1) ({0} : Finset Mask) :=
  card_via_thresholds (fun h => decode h) n

end SlidingMedian

/-! An exact deterministic threshold automaton for sliding medians on eight positions.
The 689 nodes include the empty state. The successor-set and label tables are
certified bit by bit against the finite-mask semantics. Each table is stored
in machine-independent natural-number blocks with 32 fixed-width entries.
The 37 suffix-count classes include the dead class. Their transition
multiplicities are certified using base 128, since a node has 64 labels. -/

namespace SlidingMedianDigits

private def lowDigit (B k e : ℕ) : ℕ := if e < k then B^e else 0

private theorem decompose_powers (xs : List ℕ) (B k : ℕ) :
    ∃ h, (xs.map (B^·)).sum =
      (xs.map (lowDigit B k)).sum + B^k * (xs.count k + B * h) := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons e xs ih =>
    obtain ⟨h,hh⟩ := ih
    rcases lt_trichotomy e k with lt|eq|gt
    · exact ⟨h, by simp [List.count_cons,lowDigit,lt,ne_of_lt lt,hh,Nat.add_assoc]⟩
    · subst e
      exact ⟨h, by simp [List.count_cons,lowDigit,hh]; ring⟩
    · have p : B^e = B^k * B * B^(e-(k+1)) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      exact ⟨B^(e-(k+1))+h, by
        simp [List.count_cons, lowDigit, not_lt_of_ge gt.le, ne_of_gt gt,hh,p]; ring⟩

private theorem packed_digit (xs : List ℕ) {B : ℕ} (small : xs.length < B) (k : ℕ) :
    ((xs.map (B^·)).sum / B^k) % B = xs.count k := by
  have bpos : 0 < B := by omega
  have low : (xs.map (lowDigit B k)).sum < B^k := by
    cases k with
    | zero => simpa [show lowDigit B 0 = fun _ => 0 by funext e; simp [lowDigit]]
    | succ k =>
      have h (s : List ℕ) : (s.map (lowDigit B (k+1))).sum ≤ s.length * B^k := by
        induction s with
        | nil => simp
        | cons x s ih =>
          have le : lowDigit B (k+1) x ≤ B^k := by
            unfold lowDigit
            split_ifs with h
            · exact Nat.pow_le_pow_right bpos (by omega)
            · omega
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
          omega
      exact (h xs).trans_lt (by
        rw [pow_succ, Nat.mul_comm (B^k) B]
        exact Nat.mul_lt_mul_of_pos_right small (pow_pos bpos _))
  obtain ⟨h,hh⟩ := decompose_powers xs B k
  rw [hh,Nat.add_mul_div_left _ _ (pow_pos bpos k),Nat.div_eq_of_lt low,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((List.count_le_length).trans_lt small)]

end SlidingMedianDigits

namespace SlidingMedian

private def fanData : Array ℕ := #[
  (_root_.OMAUnpack.u 0 [(36,0x800000008),(128,0x80000000800000008),(128,0xc0000000c),(128,0xc0000000c0000000c),(128,0xa0000000a),(128,0xa0000000a0000000a),(128,0x700000007),(128,0x70000000700000007),(132,0x8800000088),(128,0x880000008800000088),(128,0xcc000000cc),(128,0xcc000000cc000000cc),(128,0x2a0000002a),(128,0x2a0000002a0000002a),(128,0x3700000037),(128,0x370000003700000037),(132,0x80800000808),(128,0x8080000080800000808),(128,0xc0c00000c0c),(128,0xc0c00000c0c00000c0c),(128,0xa0a00000a0a),(128,0xa0a00000a0a00000a0a),(128,0x70700000707),(128,0x7070000070700000707),(132,0x88800000888),(128,0x8880000088800000888),(128,0xccc00000ccc),(128,0xccc00000ccc00000ccc),(128,0xa2a00000a2a),(128,0xa2a00000a2a00000a2a),(128,0x73700000737),(128,0x7370000073700000737),(132,0x800080008),(128,0x800080000000800080008),(128,0xc000c000c),(128,0xc000c0000000c000c000c),(128,0xa000a000a),(128,0xa000a0000000a000a000a),(128,0x700070007),(128,0x700070000000700070007),(132,0x8800880088),(128,0x8800880000008800880088),(128,0xcc00cc00cc),(128,0xcc00cc000000cc00cc00cc),(128,0x2a002a002a),(128,0x2a002a0000002a002a002a),(128,0x3700370037),(128,0x3700370000003700370037),(132,0x80800080808),(128,0x808080000080800080808),(128,0xc0c000c0c0c),(128,0xc0c0c00000c0c000c0c0c),(128,0xa0a000a0a0a),(128,0xa0a0a00000a0a000a0a0a),(128,0x70700070707),(128,0x707070000070700070707),(132,0x88800880888),(128,0x8808880000088800880888),(128,0xccc00cc0ccc),(128,0xcc0ccc00000ccc00cc0ccc),(128,0xa2a002a0a2a),(128,0x2a0a2a00000a2a002a0a2a),(128,0x73700370737),(128,0x3707370000073700370737)]),
  (_root_.OMAUnpack.u 0 [(4,8),(64,8),(64,8),(128,12),(64,12),(64,12),(128,10),(64,10),(64,10),(128,7),(64,7),(64,7),(132,0x88),(64,0x88),(64,0x88),(128,0xcc),(64,0xcc),(64,0xcc),(128,0x2a),(64,0x2a),(64,0x2a),(128,0x37),(64,0x37),(64,0x37),(132,0x808),(64,0x808),(64,0x808),(128,0xc0c),(64,0xc0c),(64,0xc0c),(128,0xa0a),(64,0xa0a),(64,0xa0a),(128,0x707),(64,0x707),(64,0x707),(132,0x888),(64,0x888),(64,0x888),(128,0xccc),(64,0xccc),(64,0xccc),(128,0xa2a),(64,0xa2a),(64,0xa2a),(128,0x737),(64,0x737),(64,0x737),(132,0x80008),(64,0x80008),(64,0x80008),(128,0xc000c),(64,0xc000c),(64,0xc000c),(128,0xa000a),(64,0xa000a),(64,0xa000a),(128,0x70007),(64,0x70007),(64,0x70007),(132,0x880088),(64,0x880088),(64,0x880088),(128,0xcc00cc),(64,0xcc00cc),(64,0xcc00cc),(128,0x2a002a),(64,0x2a002a),(64,0x2a002a),(128,0x370037),(64,0x370037),(64,0x370037),(132,0x80808),(64,0x80808),(64,0x80808),(128,0xc0c0c),(64,0xc0c0c),(64,0xc0c0c),(128,0xa0a0a),(64,0xa0a0a),(64,0xa0a0a),(128,0x70707),(64,0x70707),(64,0x70707),(132,0x880888),(64,0x880888),(64,0x880888),(128,0xcc0ccc),(64,0xcc0ccc),(64,0xcc0ccc),(128,0x2a0a2a),(64,0x2a0a2a),(64,0x2a0a2a),(128,0x370737),(64,0x370737),(64,0x370737),(32,0)]),
  (_root_.OMAUnpack.u 0 [(36,0x800000008),(128,0x800000008),(128,0xc0000000c),(128,0xc0000000c),(128,0xa0000000a),(128,0xa0000000a),(128,0x700000007),(128,0x700000007),(132,0x8800000088),(128,0x8800000088),(128,0xcc000000cc),(128,0xcc000000cc),(128,0x2a0000002a),(128,0x2a0000002a),(128,0x3700000037),(128,0x3700000037),(132,0x80800000808),(128,0x80800000808),(128,0xc0c00000c0c),(128,0xc0c00000c0c),(128,0xa0a00000a0a),(128,0xa0a00000a0a),(128,0x70700000707),(128,0x70700000707),(132,0x88800000888),(128,0x88800000888),(128,0xccc00000ccc),(128,0xccc00000ccc),(128,0xa2a00000a2a),(128,0xa2a00000a2a),(128,0x73700000737),(128,0x73700000737),(132,0x800080008),(128,0x800080008),(128,0xc000c000c),(128,0xc000c000c),(128,0xa000a000a),(128,0xa000a000a),(128,0x700070007),(128,0x700070007),(132,0x8800880088),(128,0x8800880088),(128,0xcc00cc00cc),(128,0xcc00cc00cc),(128,0x2a002a002a),(128,0x2a002a002a),(128,0x3700370037),(128,0x3700370037),(132,0x80800080808),(128,0x80800080808),(128,0xc0c000c0c0c),(128,0xc0c000c0c0c),(128,0xa0a000a0a0a),(128,0xa0a000a0a0a),(128,0x70700070707),(128,0x70700070707),(132,0x88800880888),(128,0x88800880888),(128,0xccc00cc0ccc),(128,0xccc00cc0ccc),(128,0xa2a002a0a2a),(128,0xa2a002a0a2a),(128,0x73700370737),(128,0x73700370737),(64,0)]),
  (_root_.OMAUnpack.u 0 [(4,8),(128,8),(128,12),(128,12),(128,10),(128,10),(128,7),(128,7),(132,0x88),(128,0x88),(128,0xcc),(128,0xcc),(128,0x2a),(128,0x2a),(128,0x37),(128,0x37),(132,0x808),(128,0x808),(128,0xc0c),(128,0xc0c),(128,0xa0a),(128,0xa0a),(128,0x707),(128,0x707),(132,0x888),(128,0x888),(128,0xccc),(128,0xccc),(128,0xa2a),(128,0xa2a),(128,0x737),(128,0x737),(132,0x80008),(128,0x80008),(128,0xc000c),(128,0xc000c),(128,0xa000a),(128,0xa000a),(128,0x70007),(128,0x70007),(132,0x880088),(128,0x880088),(128,0xcc00cc),(128,0xcc00cc),(128,0x2a002a),(128,0x2a002a),(128,0x370037),(128,0x370037),(132,0x80808),(128,0x80808),(128,0xc0c0c),(128,0xc0c0c),(128,0xa0a0a),(128,0xa0a0a),(128,0x70707),(128,0x70707),(132,0x880888),(128,0x880888),(128,0xcc0ccc),(128,0xcc0ccc),(128,0x2a0a2a),(128,0x2a0a2a),(128,0x370737),(128,0x370737),(96,0)]),
  (_root_.OMAUnpack.u 0 [(68,0x80000000800000008),(256,0xc0000000c0000000c),(256,0xa0000000a0000000a),(256,0x70000000700000007),(260,0x880000008800000088),(256,0xcc000000cc000000cc),(256,0x2a0000002a0000002a),(256,0x370000003700000037),(260,0x8080000080800000808),(256,0xc0c00000c0c00000c0c),(256,0xa0a00000a0a00000a0a),(256,0x7070000070700000707),(260,0x8880000088800000888),(256,0xccc00000ccc00000ccc),(256,0xa2a00000a2a00000a2a),(256,0x7370000073700000737),(260,0x800080000000800080008),(256,0xc000c0000000c000c000c),(256,0xa000a0000000a000a000a),(256,0x700070000000700070007),(260,0x8800880000008800880088),(256,0xcc00cc000000cc00cc00cc),(256,0x2a002a0000002a002a002a),(256,0x3700370000003700370037),(260,0x808080000080800080808),(256,0xc0c0c00000c0c000c0c0c),(256,0xa0a0a00000a0a000a0a0a),(256,0x707070000070700070707),(260,0x8808880000088800880888),(256,0xcc0ccc00000ccc00cc0ccc),(256,0x2a0a2a00000a2a002a0a2a),(256,0x3707370000073700370737),(128,0)]),
  (_root_.OMAUnpack.u 0 [(4,8),(64,8),(192,12),(64,12),(192,10),(64,10),(192,7),(64,7),(196,0x88),(64,0x88),(192,0xcc),(64,0xcc),(192,0x2a),(64,0x2a),(192,0x37),(64,0x37),(196,0x808),(64,0x808),(192,0xc0c),(64,0xc0c),(192,0xa0a),(64,0xa0a),(192,0x707),(64,0x707),(196,0x888),(64,0x888),(192,0xccc),(64,0xccc),(192,0xa2a),(64,0xa2a),(192,0x737),(64,0x737),(196,0x80008),(64,0x80008),(192,0xc000c),(64,0xc000c),(192,0xa000a),(64,0xa000a),(192,0x70007),(64,0x70007),(196,0x880088),(64,0x880088),(192,0xcc00cc),(64,0xcc00cc),(192,0x2a002a),(64,0x2a002a),(192,0x370037),(64,0x370037),(196,0x80808),(64,0x80808),(192,0xc0c0c),(64,0xc0c0c),(192,0xa0a0a),(64,0xa0a0a),(192,0x70707),(64,0x70707),(196,0x880888),(64,0x880888),(192,0xcc0ccc),(64,0xcc0ccc),(192,0x2a0a2a),(64,0x2a0a2a),(192,0x370737),(64,0x370737),(160,0)]),
  (_root_.OMAUnpack.u 0 [(36,0x800000008),(256,0xc0000000c),(256,0xa0000000a),(256,0x700000007),(260,0x8800000088),(256,0xcc000000cc),(256,0x2a0000002a),(256,0x3700000037),(260,0x80800000808),(256,0xc0c00000c0c),(256,0xa0a00000a0a),(256,0x70700000707),(260,0x88800000888),(256,0xccc00000ccc),(256,0xa2a00000a2a),(256,0x73700000737),(260,0x800080008),(256,0xc000c000c),(256,0xa000a000a),(256,0x700070007),(260,0x8800880088),(256,0xcc00cc00cc),(256,0x2a002a002a),(256,0x3700370037),(260,0x80800080808),(256,0xc0c000c0c0c),(256,0xa0a000a0a0a),(256,0x70700070707),(260,0x88800880888),(256,0xccc00cc0ccc),(256,0xa2a002a0a2a),(256,0x73700370737),(192,0)]),
  (_root_.OMAUnpack.u 0 [(4,8),(256,12),(256,10),(256,7),(260,0x88),(256,0xcc),(256,0x2a),(256,0x37),(260,0x808),(256,0xc0c),(256,0xa0a),(256,0x707),(260,0x888),(256,0xccc),(256,0xa2a),(256,0x737),(260,0x80008),(256,0xc000c),(256,0xa000a),(256,0x70007),(260,0x880088),(256,0xcc00cc),(256,0x2a002a),(256,0x370037),(260,0x80808),(256,0xc0c0c),(256,0xa0a0a),(256,0x70707),(260,0x880888),(256,0xcc0ccc),(256,0x2a0a2a),(256,0x370737),(224,0)])
]
private def fan (i : ℕ) := ((fanData[i/32]?.getD 0) >>> (256*(i%32))) % 2^256

private def labelBitsData : Array ℕ := #[
  (_root_.OMAUnpack.u 0 [(44,0xe8000000e8c),(252,0x1400000014),(260,2),(256,0x3000000031),(772,8),(256,7),(220,12),(512,2),(255,0),(1,1),(772,8),(256,7),(184,0xe8),(128,0xe000e8),(128,0x14),(128,0x100014),(384,3),(128,3),(240,8),(256,4),(512,3),(156,0xc0e),(64,14),(64,0xc0e),(127,0),(1,1),(63,0),(1,1),(63,0),(1,1),(120,2),(128,2),(127,0),(1,1),(127,0),(1,1),(144,0x8c),(128,0x8c0000000c0000008c),(124,4),(64,4),(64,4),(136,0x80028),(128,0x280000002800080028),(128,0x70317),(128,0x3170000001700070317)]),
  (_root_.OMAUnpack.u 0 [(76,0xe8c0e000e8000000e8c),(72,0xe8c0e),(180,0x140010001400000014),(76,0x14001),(120,2),(64,2),(64,2),(192,0x310000003000000031),(64,0x31),(140,8),(128,8),(128,4),(128,4),(120,8),(64,8),(64,8),(136,0x703),(56,7),(72,0x703),(148,12),(512,2),(255,0),(1,1),(240,12),(128,12),(404,0x280008),(112,0x28),(144,0x170007),(112,0x17),(180,14),(255,0),(1,1),(772,8),(256,4),(512,3),(220,14),(255,0),(1,1),(808,0x8c0000000c),(220,4),(296,0x2800000028),(256,0x31700000017),(160,0)])
]
private def labelBits (i : ℕ) := ((labelBitsData[i/32]?.getD 0) >>> (256*(i%32))) % 2^256

private def elemLengthData : Array ℕ := #[
  0x28c2508c413148150d6a08824084611084327020,
  0x108420844822ca2308425082121562084412848a,
  0x94a411441084a20848211c2210461408c330442,
  0x12062104e31204608c2240861114a40844110841,
  0x2194818c87408a520881084c1108211204220848,
  0x2b4e96190a21084210842844168c674b4c330cca,
  0x194c4120a8190678a1e73986c428c4118c618d42,
  0x2e6284b4e93284669c691b4c5288214214432926,
  0x1a546118463188228d83218c4190450984821881,
  0x18c4d30cc61410821842184c6310863108c308c4,
  0x109a9198c26c106318c6210c34108430c4242884,
  0x910431064298cd30923330ca218c321423318c6,
  0x4a66d324aa81545494c61990a2106311c4c20865,
  0xac92e5a58631990420c63210819061abdea2b104,
  0x6a20a2a4a629874ab9724a4c37b129515043228e,
  0x1a88d4a10228e9471aaf410630b1b369925524c3,
  0x799231a8a44b14c218af48d845208731066518a6,
  0x18d2361144929842258f514c918d66414c212892,
  0x49166414c210cc333528315055288f3290539882,
  0x141ca82dca42d24930cf31451930d072a085b94b,
  0x62503290ce320e32192e33109414ca60d047c4c5,
  0x630d6b50d6b51c6453106
]
private def elemLength (i : ℕ) := ((elemLengthData[i/32]?.getD 0) >>> (5*(i%32))) % 2^5

private def elemDataData : Array ℕ := #[
  (_root_.OMAUnpack.u 0 [(40,0x5d5b3b3736),(224,0x5c5a3a),(224,0x35),(224,0x5958393834),(224,0x33),(220,0x32313),(228,0x5756),(224,0x53),(224,0x9d9b2e2d1d1b),(224,0x9c9a2c1c1a),(224,0x99981918),(224,0x2b),(224,0x97968e8d4e4d17160e0d),(224,0x8c4c0c),(224,0x8b87864b474627260b0706),(224,0x93858345432523130503),(224,0xaa),(224,0xa9a8),(224,0xa5),(220,0xa4a2a1a),(228,0x55),(224,0x54),(220,0x52515),(228,0x2a),(224,0x2928),(224,0x9515),(224,0x9414),(224,0x8a4a0a),(440,0x85452505929190898884828180494844424140242221201211100908040201),(456,0)]),
  (_root_.OMAUnpack.u 0 [(16,0xafad),(224,0xcfcd),(224,0xc7a7),(224,0xc5a5),(224,0x37),(224,0x57),(224,0x2f2d),(224,0x978f8d4f4d170f0d),(224,0x87472707),(224,0xeeeddddbbbb7b677766e6d),(224,0xecdcdaba6c),(224,0xb575),(224,0xd9d8b9b8b474),(224,0xeb6b),(224,0xea6a),(224,0xb373),(224,0xe9e8b2b1b07271706968),(224,0xd7d6),(224,0xd5),(224,0xd4),(224,0xe7e66766),(224,0xe5e3d36563),(220,0xe4e2e1e0d2d1d06462616),(228,0xaead),(224,0xac),(224,0xab),(224,0xcecd),(224,0xcc),(224,0xcbc7c6a7a6),(224,0xca),(224,0xc5c3a5a3),(224,0xc9c8c4c2c1c0a4a2a1a0)]),
  (_root_.OMAUnpack.u 0 [(8,0x2c),(224,0xdfddbfbdb7),(224,0x5f5d3f3d37),(224,0x9f9d1f1d),(224,0x9717),(224,0xdeddbebdb6),(224,0xdcbc),(224,0xb5),(224,0xb4),(224,0xd6),(224,0x5e5d3e3d36),(224,0x5c3c),(224,0x34),(224,0x56),(224,0x9e9d1e1d),(224,0x9c1c),(224,0x9616),(224,0xefeedfdedb6f6e),(224,0xda),(224,0xafae),(224,0xcfce),(224,0xcb),(224,0x5f5e5b),(224,0x5a),(224,0x9f9e9b2f2e1f1e1b),(224,0x9a1a),(224,0x8f8e4f4e0f0e),(224,0x8b4b0b),(224,0xefedb7776f6d),(224,0xd7),(224,0xe767),(224,0xe565)]),
  (_root_.OMAUnpack.u 0 [(16,0x5f5d),(224,0xfefdf6dedd7e7d76),(224,0xfcdc7c),(224,0xf474),(224,0x5e5d),(224,0x5c),(224,0xfbf7f6db7b7776),(224,0xfada7a),(224,0xf575),(224,0xf9f8f4d9d8797874),(224,0xf373),(220,0xf2f1f072717),(228,0xd3),(220,0xd2d1d),(228,0x5b),(224,0x5958),(224,0xbfbebb7f7e7b6f6e),(224,0xba7a),(224,0x3f3e3b),(224,0x3a),(224,0x2f2e),(224,0xbdbb7d7b6d),(224,0xbcba7c7a6c),(224,0xb9b87978),(224,0x6b),(224,0x6a),(224,0x6968),(224,0xad),(224,0x3d3b),(224,0x3c3a),(224,0x3938),(224,0x2d)]),
  (_root_.OMAUnpack.u 0 [(32,0x5f5b3736),(224,0x9f9b2f2e1f1b),(224,0x97968f8e4f4e17160f0e),(224,0xefeddbbbb7776f6d),(224,0xcbc7a7),(224,0x5b3b37),(224,0x9b2f2d1b),(224,0x8b874b47270b07),(224,0xfffefbefeebfbebb),(224,0xfaba),(224,0xfdfbedbdbb),(224,0xfcfaecbcba),(224,0xf9f8b9b8),(224,0xe9e8),(224,0xf7efedb7),(224,0xe7),(224,0xe5),(224,0xa7),(224,0xf7f6eeedb7b6),(224,0xec),(224,0xf5b5),(224,0xf4b4),(224,0xeb),(224,0xea),(224,0xf3b3),(220,0xf2f1f0e9e8b2b1b),(228,0xe7e6),(224,0xe5e3),(220,0xe4e2e1e),(228,0xa7a6),(224,0xa5a3),(224,0xfffdf7dfdd7f7d77)]),
  (_root_.OMAUnpack.u 0 [(40,0xfbf7db7b77),(224,0xdfdddbbfbebdbb7f7e7d6f6e6d),(224,0x5f5d5b3f3e3d3b),(224,0x9f9d9b2f2e2d1f1d1b),(224,0xdfdedddbbfbebdbb7e7d6e6d),(224,0xdcdabcba7c6c),(224,0x5f5e5d5b3f3e3d3b),(224,0x9f9e9d9b2e2d1f1e1d1b),(224,0xdddbbdbb),(224,0xdcdabcba),(224,0xd9d8b9b8),(224,0x5d5b3d3b),(224,0x5c5a3c3a),(224,0x59583938),(224,0x9d9b1d1b),(224,0x9c9a1c1a),(224,0xbfbb7f7b6f),(224,0xaf),(224,0x3f3b),(224,0x2f),(224,0xefeeeddfdeddbfbeb7b66f6e6d),(224,0xafaead),(224,0xcfcecd),(224,0x5f5e5d3f3e3736),(224,0x9f9e9d2f2e2d1f1e1d),(224,0x97968f8e8d4f4e4d17160f0e0d),(224,0xeeeddedd6e6d),(224,0xecdc6c),(224,0x9e9d2e2d1e1d),(224,0x9c2c1c),(224,0x8e8d4e4d0e0d),(224,0xefeedfdbb7b677766f6e)]),
  (_root_.OMAUnpack.u 0 [(24,0xfcecbc),(224,0xfffbefbfbb),(224,0xefeeeddfdedd),(224,0xeeeddedd),(224,0xecdc),(224,0xf7f6efeedfdbb7b6),(224,0xefeedfdedb),(224,0xf7f6eeeddddbb7b6),(224,0xecdcda),(224,0xf4d9d8b4),(224,0xe5e3d3),(220,0xe4e2e1e0d2d1d),(228,0xfffdfbdfdddbbfbebbb7b67f7e7d7b7776),(224,0x5f5d5b3f3e3b3736),(224,0xfffefdfbdfdedddbbfbebb7f7e7d7b),(224,0xfcfadcdaba7c7a),(224,0x5f5e5d5b3f3e3b),(224,0xbfbdb77f7d77),(224,0x3f3d37),(224,0xfdfbdddbbebdbbb67e7d7b76),(224,0xfcfadcdabcba7c7a),(224,0xf9f8d9d8b9b8b4797874),(224,0x5d5b3e3d3b36),(224,0xbbb77b77),(224,0x3b37),(224,0xbbb7b67b7776),(224,0xb9b8b4797874),(220,0xb2b1b072717),(228,0x3b3736),(224,0x393834),(224,0xfffef7f6dfde7f7e7776),(224,0x5f5e)]),
  (_root_.OMAUnpack.u 0 [(264,0x978f4f170f000000fffefdfbf7f6efeeeddfdddbbfbebbb7b67f7e7d77766f6e6d),(224,0xfffefdfbeeeddfdedddbbfbebb7e7d6e6d),(224,0xfcfaecdcdaba7c6c),(224,0xfffdf7bfbdb77f7d77),(224,0xfefdfbf6dddbbebdbbb67e7d76),(224,0xfcfadcdabcba7c),(224,0xf9f8f4d9d8b9b8b474),(224,0xfffbef7f7b6f),(224,0xfffefbefee7f7e7b6f6e),(224,0xfa7a),(224,0xfbf7bbb77b77),(224,0xfdfbf7f6edbbb7b67d7b77766d),(224,0xfcfaecba7c7a6c),(224,0xf5b575),(224,0xf9f8f4b9b8b4797874),(224,0xf3b373),(224,0xf2f1f0e9e8b2b1b07271706968),(224,0xfffef7f6dfde),(224,0xfffdf7dfdd),(224,0xfefdf6dedd),(224,0xfcdc),(224,0xf5),(224,0xf4),(224,0xf7f6efee77766f6e),(224,0xfbf7efeddb776f6d),(224,0xfbf7f6eeeddb77766e6d),(224,0xfaecda6c),(224,0xf9f8f4d9d874),(224,0xf2f1f0e9e87271706968),(224,0xfffefdefeeedbfbebd),(224,0xfefdeeedbebd)]),
  (_root_.OMAUnpack.u 0 [(24,0xefdfdb),(224,0xfffefbdfdedb7f7e7b),(224,0xdfdedbbfbebb7f7e6f6e),(224,0xdfdedbbfbebb),(224,0xdaba),(224,0x5f5e5b3f3e3b),(224,0x5a3a),(224,0x9f9e9b1f1e1b),(224,0xefeedfde6f6e),(224,0x9f9e2f2e1f1e),(224,0xefdfdb6f),(224,0x5f5b),(224,0x9f9b2f1f1b),(224,0x8f4f0f),(224,0xfffdf7efedbfb77f7d776f6d),(224,0xfff7df),(224,0xf7ef776f),(224,0xf7efed776f6d),(224,0xfffdefedbfbd),(224,0xefeddfdd),(224,0xf7efb7),(224,0xbfb77f77),(224,0x3f37),(224,0xfff7df7f77),(224,0x5f),(224,0xbfbd7f7d6f6d),(224,0x3f3d),(224,0xefeddfddbfb76f6d),(224,0x5f5d3f37),(224,0x9f9d2f2d1f1d),(224,0xefb7776f),(224,0xcf)]),
  (_root_.OMAUnpack.u 0 [(24,0xdfbfb7),(224,0x5f3f37),(224,0x9f1f),(224,0xfffefdf7f6dfdeddbfbebdb7b6),(224,0xfefddeddbebd),(224,0xfcdcbc),(224,0xfffdf7bfbdb7),(224,0xfefdf6bebdb6),(224,0xfcbc),(224,0xfffefddfdeddbfbebdb7b67f7e7d7776),(224,0x5f5e5d3f3e3d3736),(224,0xfefddeddbebd7e7d),(224,0xfcdcbc7c),(224,0xbebdb67e7d76),(224,0xbc7c),(224,0xb474),(224,0x3e3d36),(224,0x3c),(224,0xdfdeddbfbebd),(224,0x5f5e5d3f3e3d),(224,0x9f9e9d1f1e1d),(224,0xdeddbebd),(224,0x5e5d3e3d),(224,0xdfdebfbeb7b6),(224,0x5f5e3f3e3736),(224,0x9f9e1f1e),(224,0x97961716),(224,0xfffefbefeedfdedb7f7e6f6e),(224,0xfffefbdfdedb),(224,0xfada),(224,0xfffeefeebfbe),(224,0xefeedfde)]),
  (_root_.OMAUnpack.u 0 [(16,0x5d5b),(224,0x5c5a),(224,0xfffefbefeebfbebb7f7e7b6f6e),(224,0xfffefbbfbebb7f7e7b),(224,0xfaba7a),(224,0xbfbebb7f7e7b),(224,0xbfbe7f7e6f6e),(224,0x3f3e),(224,0xfffdfbefedbfbdbb7f7d7b6f6d),(224,0xfffefdfbeeedbfbebdbb7f7e7d7b6e6d),(224,0xfcfaecbcba7c7a6c),(224,0xfdfbbdbb7d7b),(224,0xfcfabcba7c7a),(224,0xf9f8b9b87978),(224,0xfdfbed7d7b6d),(224,0xfcfaec7c7a6c),(224,0xf9f87978),(224,0xe9e86968),(224,0xbfbdbb7f7d7b),(224,0x3f3d3b),(224,0xbfbebdbb7f7e7d7b),(224,0x3f3e3d3b),(224,0xbdbb7d7b),(224,0xbcba7c7a),(224,0xbebd7e7d6e6d),(224,0xbc7c6c),(224,0x3e3d),(224,0x2e2d),(224,0xfffdf7dfddbfbdb7),(224,0xfffddfddbfbdb77f7d77),(224,0xdfddbfbd),(224,0x5f5d3f3d)]),
  (_root_.OMAUnpack.u 0 [(8,0xfa),(224,0xfbf7bbb7),(224,0xfdfbf7f6edbbb7b6),(224,0xfcfaecba),(224,0xf9f8f4b9b8b4),(224,0xf7f6efee),(224,0xf7efed),(224,0xf7f6eeed),(224,0xf2f1f0e9e8),(224,0xf7f6efeeb7b6),(224,0xfffddfdd7f7d),(224,0xfffefdf7f6dfdedd7f7e7d7776),(224,0xfefdf67e7d76),(224,0xfc7c),(224,0xfffefddfdedd7f7e7d),(224,0x5f5e5d),(224,0xfefddedd7e7d),(224,0xfffefbf7f6dfdb7f7e7b7776),(224,0xfffdf77f7d77),(224,0xfefdfbf6dddb7e7d7b76),(224,0xfbf77b77),(224,0xfbf7f67b7776),(224,0xf9f8f4797874),(224,0xfbf7db),(224,0xfbf7f6db),(224,0xf9f8f4d9d8),(224,0xf3),(220,0xf2f1f),(228,0xfffbdfdb7f7b),(224,0xfdfbdddb7d7b),(224,0xfcfadcda7c7a),(224,0xf9f8d9d87978)]),
  (_root_.OMAUnpack.u 0 [(72,0xefeeeddfdedd6f6e6d),(224,0x8f8e8d4f4e4d0f0e0d),(224,0xfffefbf7f6efeedfdbbfbeb7b67f7e77766f6e),(224,0xfffbdfdbbfbeb7b67f7e7b7776),(224,0x5f5b3f3e3736),(224,0xdfdbbfbebb7f7e6f6e),(224,0x5f5b3f3e3b),(224,0xefeedfdebfbeb7b66f6e),(224,0xfffdfbf7efeddfdbbfbbb77f7d776f6d),(224,0xf7efdfdbb7),(224,0xfffbdfdbbfbbb77f7b77),(224,0x5f5b3f3b37),(224,0xdfdbbfbdbb7f7d6f6d),(224,0x5f5b3f3d3b),(224,0x9f9b2f2d1f1b),(224,0xefdfdbb7776f),(224,0x5f5b37),(224,0xfffefbbfbebb),(224,0xfffdfbefedbfbdbb),(224,0xfffefdfbeeedbfbebdbb),(224,0xfdfbbdbb),(224,0xfcfabcba),(224,0xfdfbed),(224,0xfcfaec),(224,0xf9f8),(224,0xfffdf7efedbfb7),(224,0xf7ef),(224,0xfffefdf7f6efeeedbfbeb7b6),(224,0xfefdeeed),(224,0xfcec),(224,0xfffbef),(224,0xfffefbefee)]),
  (_root_.OMAUnpack.u 0 [(168,0xfffefdfbefeeeddfdedddbbfbebdbb7f7e7d6f6e6d),(224,0xfffefdfbeeeddfdedddbbfbebdbb7e7d6e6d),(224,0xfcfaecdcdabcba7c6c),(224,0xdfdedddbbfbebdbb7f7e7d6f6e6d),(224,0x9f9e9d9b2f2e2d1f1e1d1b),(224,0xfffdfbdfdddbbfbdbb),(224,0xfffefdfbdfdedddbbfbebdbb),(224,0xfdfbdddbbdbb),(224,0xfcfadcdabcba),(224,0xf9f8d9d8b9b8),(224,0xfffdfbdfdddbbfbdbb7f7d7b),(224,0xfffefdfbdfdedddbbfbebdbb7f7e7d7b),(224,0xfdfbdddbbdbb7d7b),(224,0xf9f8d9d8b9b87978),(224,0xdfdddbbfbdbb),(224,0x5f5d5b3f3d3b),(224,0x9f9d9b1f1d1b),(224,0xdfdedddbbfbebdbb),(224,0x9f9e9d9b1f1e1d1b),(224,0xfffbefbfbb7f7b6f),(224,0xffefbf),(224,0xbfbb7f7b),(224,0xbf7f6f),(224,0x3f),(224,0xfffefdf7f6efeeeddfdeddbfbeb7b67f7e7d6f6e6d),(224,0xfffefddfdeddbfbeb7b67f7e7d7776),(224,0xfffefdefeeeddfdedd7f7e7d6f6e6d),(224,0xfefdeeeddedd7e7d6e6d),(224,0xfcecdc7c6c),(224,0xdfdeddbfbebd7f7e7d6f6e6d),(224,0xdeddbebd7e7d6e6d),(224,0xdcbc7c6c)]),
  (_root_.OMAUnpack.u 0 [(104,0xfffefbf7f6efeedfdbbfbeb7b6),(224,0xfffefbefeedfdedb),(224,0xfffefdfbf7f6efeeeddfdddbbfbeb7b6),(224,0xfffefdfbeeeddfdedddb),(224,0xfcfaecdcda),(224,0xfefdfbf6dddbbebdb6),(224,0xfcfadcdabc),(224,0xf9f8f4d9d8b4),(224,0xfbf7efeddb),(224,0xfbf7f6eeeddb),(224,0xfaecda),(224,0xfffefdfbf7f6dfdddbbfbebbb7b67f7e7d7b7776),(224,0xfffefdfbf7f6dfdddbbfbebdbbb7b67f7e7d7b7776),(224,0xfefdfbf6dddbbebdbbb67e7d7b76),(224,0xf9f8f4d9d8b9b8b4797874),(224,0xfffdfbdfdddbbfbebdbbb7b67f7e7d7b7776),(224,0x5f5d5b3f3e3d3b3736),(224,0xfffbf7bfbbb77f7b77),(224,0xbfbbb77f7b77),(224,0x3f3b37),(224,0xfffefbf7f6bfbebbb7b67f7e7b7776),(224,0xfefdfbf6bebdbbb67e7d7b76),(224,0xfbf7f6bbb7b67b7776),(220,0xf2f1f0b2b1b072717),(228,0xbfbebbb7b67f7e7b7776),(224,0x3f3e3b3736),(224,0xbebdbbb67e7d7b76),(224,0x3e3d3b36),(224,0xfffedfde7f7e),(224,0xfffbf7dfdb7f7b77),(224,0xfffefdfbefeeeddfdddbbfbebdbb7f7e7d6f6e6d),(224,0xfffdfbdfdddbbfbebdbb7f7e7d7b)]),
  (_root_.OMAUnpack.u 0 [(24,0xffdf7f),(224,0xfffdefedbfbd7f7d6f6d),(224,0xbfbd7f7d),(224,0xfffdf7efeddfddbfb77f7d6f6d),(224,0xfffddfddbfb77f7d77),(224,0xdfddbfbd7f7d6f6d),(224,0xfff7efbfb77f776f),(224,0xefdf),(224,0xefdfbfb76f),(224,0x9f2f1f),(224,0xfffefdfbefeeeddfdedddbbfbebb7f7e7d6f6e6d),(224,0xfffefdfbf7f6dfdddbbfbebdbbb7b67f7e7d7776),(224,0xfffefdfbdfdedddbbfbebdbb7e7d),(224,0xfffefb7f7e7b),(224,0xfffefdfbf7f6efedbfbebbb7b67f7e7d7b77766f6d),(224,0xfffefdfbeeedbfbebb7f7e7d7b6e6d),(224,0xfffefdf7f6dfdedd),(224,0xfefddedd),(224,0xfffdf7),(224,0xfefdf6),(224,0xfc),(224,0xfffef7f6efee7f7e77766f6e),(224,0xfffdfbf7efeddfdb7f7d776f6d),(224,0xfffefdfbf7f6efeeeddfdb7f7e7d77766f6e6d),(224,0xfffefdfbeeeddfdedb7e7d6e6d),(224,0xfcfaecda7c6c),(224,0xfefdfbf6dddb7e7d76),(224,0xfcfadcda7c),(224,0xfdfbf7f6ed7d7b77766d),(224,0xfffefdefeeeddfdedd),(224,0xfefdeeeddedd),(224,0xfcecdc)]),
  (_root_.OMAUnpack.u 0 [(120,0xfffefdf7f6bfbebdb7b67f7e7d7776),(224,0xfefdbebd7e7d),(224,0xfefdf6bebdb67e7d76),(224,0xfcbc7c),(224,0xf4b474),(224,0xbfbebdb7b67f7e7d7776),(224,0x3f3e3d3736),(224,0xbebd7e7d),(224,0xfffefddfdeddbfbebd),(224,0xfffefddfdeddbfbebd7f7e7d),(224,0xfffef7f6dfdebfbeb7b6),(224,0xfffedfdebfbeb7b67f7e7776),(224,0xdfdebfbe),(224,0xfffeefeedfde),(224,0xfffbefdfdb),(224,0xfffefbefeedfdedbbfbebb7f7e6f6e),(224,0xfffefbdfdedbbfbebb),(224,0xfadaba),(224,0xfffefbdfdedbbfbebb7f7e7b),(224,0xfadaba7a),(224,0xfffeefeedfde7f7e6f6e),(224,0xdfdebfbe7f7e6f6e),(224,0x5f5e3f3e),(224,0xfffbefdfdb7f6f),(224,0xdfdbbfbb7f6f),(224,0x5f5b3f3b),(224,0xefdf6f),(224,0xfff7ef7f776f),(224,0xfffdf7efed7f7d776f6d),(224,0xfffdefeddfdd),(224,0xfff7efbfb7),(224,0xfff7bfb77f77)]),
  (_root_.OMAUnpack.u 0 [(24,0xfbf7f6),(224,0xf9f8f4),(224,0xfffdfbdfdddb7f7d7b),(224,0x5f5d5b),(224,0xfffefdfbdfdedddb7f7e7d7b),(224,0x5f5e5d5b),(224,0xfffeefeebfbe7f7e6f6e),(224,0xbfbe7f7e),(224,0xfffefdfbefeeedbfbebdbb7f7e7d7b6f6e6d),(224,0xfffdfbefed7f7d7b6f6d),(224,0xfffefdfbeeed7f7e7d7b6e6d),(224,0xfdfb7d7b),(224,0xfcfa7c7a),(224,0xfffdfbbfbdbb7f7d7b),(224,0xfffefdfbbfbebdbb7f7e7d7b),(224,0xfffefdefeeedbfbebd7f7e7d6f6e6d),(224,0xfefdeeedbebd7e7d6e6d),(224,0xfcecbc7c6c),(224,0xbfbebd7f7e7d),(224,0xbfbebd7f7e7d6f6e6d),(224,0x3f3e3d),(224,0x2f2e2d),(224,0xfffdf7dfddbfbdb77f7d77),(224,0xfffddfddbfbd),(224,0xfffddfddbfbd7f7d),(224,0xfff7dfbfb7),(224,0xffdfbfb77f77),(224,0xdfbf),(224,0x5f3f),(224,0xfffefdf7f6bfbebdb7b6),(224,0xfefdbebd),(224,0xfffefdf7f6dfdeddbfbebdb7b67f7e7d7776)]),
  (_root_.OMAUnpack.u 0 [(72,0xfffbdfdbbfb77f7b77),(224,0x5f5b3f37),(224,0xfffefdfbefeeedbfbebdbb),(224,0xfffdfbbfbdbb),(224,0xfffefdfbbfbebdbb),(224,0xfffdfbefed),(224,0xfffefdfbeeed),(224,0xfdfb),(224,0xfcfa),(224,0xfff7ef),(224,0xfffefdefeeed),(224,0xfffefb),(224,0xfffbf7bfbbb7),(224,0xfffefdfbf7f6efedbfbebbb7b6),(224,0xfffefdfbeeedbfbebb),(224,0xfefdfbf6bebdbbb6),(224,0xfffef7f6efee),(224,0xfffdf7efed),(224,0xfffefdf7f6efeeed),(224,0xfdfbf7f6ed),(224,0xfffef7f6efeebfbeb7b6),(224,0xfffefdf7f67f7e7d7776),(224,0xfefd7e7d),(224,0xfffefdfbf7f6dfdddb7f7e7d7b7776),(224,0xfffbf77f7b77),(224,0xfffefbf7f67f7e7b7776),(224,0xfefdfbf67e7d7b76),(224,0xfffbf7dfdb),(224,0xfffefbf7f6dfdb),(224,0xfefdfbf6dddb),(224,0xfcfadcda),(224,0xfbf7)]),
  (_root_.OMAUnpack.u 0 [(16,0xfefd),(224,0xfffefdfbefeeeddfdedb7f7e7d6f6e6d),(224,0xfffefdfbf7f6dfdddb7f7e7d7776),(224,0xfffefdfbdfdedddb7e7d),(224,0xfffefdfbf7f6efed7f7e7d7b77766f6d),(224,0xfffefdfbefeeeddfdedddb),(224,0xfffefdfbf7f6dfdddbbfbebdb7b6),(224,0xfffefdfbdfdedddbbebd),(224,0xfffdfbf7efeddfdb),(224,0xfffefdfbf7f6efeeeddfdb),(224,0xfffefdfbeeeddfdedb),(224,0xfcfaecda),(224,0xfffefdfbf7f6bfbebdbbb7b67f7e7d7b7776),(224,0xbfbebdbbb7b67f7e7d7b7776),(224,0x3f3e3d3b3736),(224,0xfffefdfbdfdddbbfbebdbb7f7e7d7b),(224,0xfffbbfbb7f7b),(224,0xffefbf7f6f),(224,0xbf7f),(224,0xfffefdf7f6dfdeddbfbeb7b67f7e7d7776),(224,0xfffefdefeeeddfdeddbfbebd7f7e7d6f6e6d),(224,0xfefdeeeddeddbebd7e7d6e6d),(224,0xfcecdcbc7c6c),(224,0xfffefbf7f6dfdbbfbeb7b67f7e7b7776),(224,0xfffefbefeedfdbbfbebb7f7e6f6e),(224,0xfffbdfdbbfbebb7f7e7b),(224,0xfffef7f6efeedfdebfbeb7b67f7e6f6e),(224,0xfffbf7efdfdbbfb7),(224,0xfffbf7dfdbbfbbb77f7b77),(224,0xfffdfbefeddfdbbfbdbb7f7d6f6d),(224,0xfffbdfdbbfbdbb7f7d7b),(224,0xfffbf7efdfdbbfb77f776f)]),
  (_root_.OMAUnpack.u 0 [(96,0xfffefdfbf7f67f7e7d7b7776),(224,0xfffefdfbf7f6dfdddb),(224,0xfffefdfbdfdedddb),(224,0xfffbf7),(224,0xfffefbf7f6),(224,0xfefdfbf6),(224,0xfffebfbe7f7e),(224,0xfffefdfbefeeed7f7e7d7b6f6e6d),(224,0xfffdfb7f7d7b),(224,0xfffefdfb7f7e7d7b),(224,0xfff7dfbfb77f77),(224,0xffdfbf),(224,0xffdfbf7f),(224,0xfffefdbfbebd),(224,0xfffefdbfbebd7f7e7d),(224,0xfffef7f6dfdebfbeb7b67f7e7776),(224,0xfffedfdebfbe),(224,0xfffeefeedfdebfbe7f7e6f6e),(224,0xfffedfdebfbe7f7e),(224,0xfffbefdfdbbfbb7f6f),(224,0xfffbdfdbbfbb7f7b),(224,0xffefdf7f6f),(224,0xfffdbfbd7f7d),(224,0xfffdf7dfddbfb77f7d77),(224,0xfffdefeddfddbfbd7f7d6f6d),(224,0xffefdf),(224,0xfff7efdfbfb77f6f),(224,0xdfbf7f6f),(224,0xfffefdfbdfdedddbbfbebdbb7f7e7d),(224,0xfffefdfbefeeedbfbebb7f7e7d7b6f6e6d),(224,0xfffefddfdedd),(224,0xfffefdf7f6)]),
  (_root_.OMAUnpack.u 0 [(48,0xfffefdfbf7f6),(224,0xffefdfbf7f6f),(224,0xfffefd),(224,0xfffefdfbdfdedddb7f7e7d),(224,0xfffefdfbdfdedddbbfbebd),(224,0xfffefdfbefeeeddfdedb),(224,0xffbf7f),(224,0xfffefbdfdbbfbebb7f7e7b),(224,0xfffdfbdfdbbfbdbb7f7d7b),(224,0xfffbf7dfdbbfb77f7b77),(224,0xfffefdfbefeeed),(224,0xfffdfb),(224,0xfffefdfb),(224,0xfffefdfbefeeedbfbebb),(224,0xfffefdfbf7f6bfbebdbbb7b6),(224,0xfffefdfbf7f6efed),(224,0xfffefd7f7e7d)])
]
private def elemData (i : ℕ) := ((elemDataData[i/32]?.getD 0) >>> (224*(i%32))) % 2^224

private def elems (i : ℕ) : List Mask := (List.range (elemLength i)).map fun j => BitVec.ofNat 8 ((elemData i >>> (8*j)) % 256)

private def nodeBitsData : Array ℕ := #[
  (_root_.OMAUnpack.u 0 [(44,0x2800000008c),(252,0x1400000004),(260,2),(256,0x3000000031),(260,8),(256,7),(220,12),(260,8),(184,0x28),(128,0x600028),(128,0x14),(128,0x100014),(128,3),(128,3),(240,8),(156,0xc06),(64,6),(64,0xc06),(127,0),(1,1),(63,0),(1,1),(63,0),(1,1),(136,0x8c),(128,0x8c0000000c0000008c),(132,0x80028),(128,0x280000002800080028),(88,4),(256,3),(260,2),(260,0x17),(332,2),(255,0),(1,1),(260,7),(296,4),(256,3),(148,2),(128,2),(127,0),(1,1),(127,0),(1,1),(140,4),(64,4),(64,4),(132,2),(128,0x20000000200000002),(132,0x70317),(128,0x3170000001700070317),(255,0),(1,1),(256,0)]),
  (_root_.OMAUnpack.u 0 [(4,10),(224,10),(296,0x800000008),(256,0x200000002),(368,8),(224,8),(296,10),(160,0x80a),(64,10),(64,0x80a),(136,8),(208,0x800000008000000080000060002800000008c),(72,0xc06),(180,0x10001400000004),(75,0),(1,1),(184,2),(64,2),(192,0x3000000031),(63,0),(1,1),(140,8),(128,8),(128,4),(128,4),(184,8),(64,8),(136,3),(56,7),(72,0x703),(148,12),(256,2),(255,0),(1,1),(240,12),(128,12),(148,0x280008),(112,0x28),(144,0x170007),(112,0x17),(180,6),(255,0),(1,1),(260,8),(220,6),(255,0),(1,1),(296,0x8c0000000c),(220,4),(296,0x2800000028),(256,0x31700000017),(160,0)]),
  (_root_.OMAUnpack.u 0 [(3,0),(1,1),(120,0xa0000000a08),(384,0xa0000000a08),(152,10),(128,10),(136,8),(128,8),(96,0x60000000604),(248,0x100000001),(264,2),(255,0),(1,1),(224,4),(416,0x60000000604),(248,0x100000001),(263,0),(1,1),(224,4),(184,6),(128,6),(127,0),(1,1),(127,0),(1,1),(136,4),(128,4),(60,0xc000c8),(108,12),(148,4),(300,12),(224,12),(260,8),(368,0xc8),(256,4),(192,0xc8),(128,0xc000c8),(128,4),(128,4),(140,12),(64,12),(64,12),(132,8),(64,8),(92,0x8000000a),(56,8),(72,0x80a),(152,8),(240,8),(128,8),(128,2),(128,2),(100,0)]),
  (_root_.OMAUnpack.u 0 [(4,10),(128,0x604000006),(104,0x604),(152,0x100000001),(95,0),(1,1),(135,0),(1,1),(127,0),(1,1),(280,6),(255,0),(1,1),(132,0x8c0000008),(100,0x8c),(156,0x400000004),(96,4),(132,2),(128,2),(156,0x310000003),(100,0x31),(132,8),(128,8),(128,7),(128,7),(160,8),(256,7),(376,8),(256,3),(160,0xc8),(76,0xc800c),(180,4),(64,4),(320,0xc8),(256,4),(268,12),(116,0x28),(76,0x28002),(180,0x14),(76,0x14001),(180,3),(64,3),(272,8),(256,4),(256,3),(188,2),(372,0x28),(256,0x14),(256,3),(268,2),(44,0)]),
  (_root_.OMAUnpack.u 0 [(8,0x88),(36,12),(156,0x88),(128,0xc00088),(140,0xc0c),(64,12),(152,0xc0c0000000a00008000000088),(72,0x80a),(200,0x8800000008),(368,0x8000000088),(156,8),(128,0xa00008),(148,0x88),(152,0x8800000008000000880c800c),(52,0xc8),(192,4),(64,4),(204,0x28002),(52,0x28),(204,0x14001),(52,0x14),(192,3),(64,3),(208,3),(252,0x80a),(56,8),(208,8),(256,2),(320,8),(184,0xc06),(56,12),(199,0),(1,1),(248,2),(64,2),(191,0),(1,1),(63,0),(1,1),(204,8),(256,4),(248,8),(64,8),(200,0x703),(56,7),(204,12),(260,0x28),(256,0x17),(316,12),(260,0x28),(196,0xa0800000a),(104,0xa08),(116,0)]),
  (_root_.OMAUnpack.u 0 [(36,0x880000008),(100,0x88),(188,0xa8000000e8),(76,0xe000e),(308,0xa8000000e8),(160,0xa8),(128,0xe000a8),(96,0xe8000000e8),(76,0x60006),(180,0x1400000014),(76,0x10001),(308,0xe8000000e8),(160,0xe8),(128,0x6000e8),(96,0x2800000028),(256,0x1400000014),(256,0x300000003),(384,0x2800000028),(256,0x1400000014),(256,0x300000003),(160,0x28),(128,0x28),(128,0x14),(128,0x14),(96,0x88),(76,0x88008),(192,8),(372,0x88),(268,8),(120,0xe000e0000000c0c),(72,14),(192,14),(224,14),(408,0xe0000000c0c),(152,14),(128,0xe000e),(144,0xc0e),(64,14),(112,0xc0e000000060006),(112,6),(144,0x10001),(111,0),(1,1),(208,6),(128,0x60006),(127,0),(1,1),(128,0x10001),(144,6),(64,6),(116,0x60000000c00088),(36,12),(72,0xc0c),(108,0)]),
  (_root_.OMAUnpack.u 0 [(20,0x10001),(47,0),(1,1),(208,0x88008),(52,0x88),(220,0xe000e),(256,0x60006),(256,0x10001),(260,0xc0c00088),(36,12),(220,0xc000c8),(256,0xc0600028),(36,12),(220,0x100014),(256,0x10000003),(35,0),(1,1),(228,0x280008),(256,0x170007),(284,0xa8000000a8000000c8c),(64,0xe8c),(320,0xa8000000c8c),(124,0xe8000000e8000000c8),(64,0xe8),(192,0x140000001400000004),(64,0x14),(320,0xe8000000c8),(132,0xa08),(64,0xa08),(320,0xa08),(128,0x2800000028000000684),(64,0x684),(188,0x140000001400000014),(64,0x14),(196,0x300000003000000031),(64,0x31),(320,0x28000000684),(128,0x88),(64,0x88),(320,0x88),(128,0x8c),(64,0x8c),(192,0x31),(64,0x31),(196,7),(64,7),(316,0x8c),(256,0x31),(88,0xc0c00000c),(104,0xc0c),(280,12),(92,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x808),(64,8),(152,0x808000e8c0e000a8000000c8c),(72,0xe0c0e),(180,0xe8006000e8000000c8),(76,0x60006),(180,0x140010001400000004),(76,0x10001),(120,0xa08),(64,0xa08),(64,0xa08),(192,0x6840000028000000684),(64,0x604),(188,0x140000001400000014),(59,0),(1,1),(200,0x310000003000000031),(63,0),(1,1),(136,0x88008),(128,0x88008),(128,0xc800c),(128,0xc800c),(116,4),(128,4),(132,0x88),(64,0x88),(64,0x88),(136,0x28c02),(56,0x8c),(72,0x28c02),(128,0x14001),(52,4),(76,0x14001),(120,2),(64,2),(64,2),(128,0x31),(64,0x31),(64,0x31),(132,8),(64,8),(64,8),(136,0x703),(56,7),(72,0x703),(140,0xc0c00000c),(256,0xa0800000a),(256,0x604000006),(256,0x100000001),(232,2),(255,0),(1,1),(264,0xc0c),(128,0xc0c),(148,0x880a00008),(108,0x80a),(148,0x8c0600008),(108,0xc06),(148,0x400100004),(107,0),(1,1),(148,0x310000003),(99,0),(1,1),(140,0x703),(128,0x703),(124,0xe000e),(48,14),(208,0x60006),(48,6),(188,0)]),
  (_root_.OMAUnpack.u 0 [(24,0x800088),(256,0xc8000000c8),(96,0xc8),(192,0xc8000000c8),(76,0xc000c),(180,0xc8000000c8),(256,0x400000004),(384,0xc8000000c8),(256,0x400000004),(160,0xc8),(128,0xc8),(60,0xc000c),(112,12),(208,12),(128,0xc000c),(68,0x800088),(108,8),(276,0x88),(192,0x88),(128,0x800088),(140,8),(64,8),(96,0x8000a080a),(56,0x808),(72,0xa080a),(144,0x808000008),(240,0x808),(128,0x808),(128,0x80a),(128,0x80a),(128,0xa000a),(48,10),(224,0xa000a),(240,0x808),(56,8),(256,0x808),(64,0x808),(320,0x808),(88,0x808000008),(104,0x808),(280,8),(160,10),(80,0xa000a),(304,10),(136,0xa000a0000000808),(72,10),(312,0xa0000000808),(152,10),(128,0xa000a),(48,8),(56,8),(72,0x808),(160,8),(204,0)]),
  (_root_.OMAUnpack.u 0 [(44,0x80000000808),(384,0x80000000808),(152,8),(232,0x80000000e0c00000e0000000e0c),(248,0x60000000600000006),(256,0x10000000100000001),(200,0xa08),(64,0xa08),(192,0x604),(64,0x604),(183,0),(1,1),(63,0),(1,1),(264,0xe0000000e0000000e0c),(64,0xe0c),(320,0xe0000000e0c),(120,0x60000000600000006),(64,6),(192,0x10000000100000001),(63,0),(1,1),(200,0x604),(64,0x604),(183,0),(1,1),(63,0),(1,1),(199,0),(1,1),(63,0),(1,1),(320,0x604),(247,0),(1,1),(128,0xe0000000e),(384,0xe0000000e),(160,14),(128,14),(96,0x600000006),(384,0x600000006),(136,0xc0000000c0c),(384,0xc0000000c0c),(152,12),(128,12),(136,12),(188,0xc00000c800c000c8),(108,0xc000c),(148,0xc8000000c8),(256,0x400000004),(236,0xc000c),(48,12),(224,0xc000c),(220,0)]),
  (_root_.OMAUnpack.u 0 [(8,0x28),(256,0x14),(108,0xc800c),(52,0xc8),(76,0xc800c),(116,0xc8),(64,0xc8),(64,0xc8),(128,4),(64,4),(64,4),(192,0xc8),(64,0xc8),(188,12),(80,0xc000c),(304,12),(80,0xa800a),(52,0xa8),(76,0xa800a),(128,0xe8006),(52,0xe8),(76,0xe8006),(128,0x14001),(52,0x14),(76,0x14001),(116,0x28),(64,0x28),(64,0x28),(128,0x14),(64,0x14),(64,0x14),(128,3),(64,3),(64,3),(140,0x28002),(128,0x28002),(128,0x14001),(128,0x14001),(116,3),(128,3),(144,3),(128,3),(176,0xa8),(64,0xa8),(320,0xa8),(128,0xe8),(64,0xe8),(320,0xe8),(128,0x28),(64,0x28),(192,0x14),(64,0x14),(188,6),(80,0x60006),(175,0),(1,1),(80,0x10001),(304,6),(272,6),(120,0xa0800000a0000000a08),(256,0xa0000000a0000000a08),(64,0xa08),(184,0xa0000000a),(384,0xa0000000a),(60,0)]),
  (_root_.OMAUnpack.u 0 [(4,4),(260,0x88),(64,0x88),(200,0x28c02),(56,0x8c),(200,0x14001),(52,4),(196,0x31),(64,0x31),(200,0xc0c),(256,0x80a),(256,0xc06),(260,0x703),(252,0xc0c),(56,12),(216,0xa0000000a),(96,10),(160,0xe0c00000e),(104,0xe0c),(128,0x604),(128,0x604),(119,0),(1,1),(127,0),(1,1),(160,0xe0000000e),(96,14),(288,14),(128,0x600000006),(96,6),(164,0xc8c0000088),(100,0xc8c),(128,0xa08),(128,0xa08),(156,0x6840000028),(100,0x684),(128,0x88),(128,0x88),(128,0x8c),(128,0x8c),(128,0x31),(128,0x31),(156,0x880000008),(256,0x8c0000008),(256,0x310000003),(232,8),(256,7),(280,0x8800000088),(96,0x88),(160,0x2800000028),(96,0x28),(160,0x1400000014),(96,0x14),(160,0x300000003),(96,3),(120,0)]),
  (_root_.OMAUnpack.u 0 [(20,0xe000e),(112,14),(224,14),(64,14),(152,0xe000c8c0c00088000000c0c),(72,0xc0c0c),(184,0x8800000088000000c0c),(64,0xc8c),(320,0x88000000c0c),(124,0x88000000c8),(76,0xc000c),(308,0x88000000c8),(132,0xc000c0000000c0c),(72,12),(184,0xa880a00088000000888),(72,0xa080a),(148,0x80800088),(36,8),(256,0x8800000088000000888),(64,0x888),(320,0x88000000888),(124,0x88000000a8),(76,0xa000a),(308,0x88000000a8),(160,0x88),(128,0xa00088),(64,0x800088),(36,8),(72,0x808),(276,0x88),(36,8),(60,0xc8),(64,0xc8),(204,0xa800a),(52,0xa8),(204,0xe8006),(52,0xe8),(192,0x28),(64,0x28),(192,0x14),(64,0x14),(204,0x28002),(256,0x14001),(244,3),(268,0xa080a),(56,0x808),(200,0x808),(256,0xe0c0e),(56,0xc0c),(200,0x60006),(256,0x10001),(256,0x88008),(256,0xc800c),(236,0)]),
  (_root_.OMAUnpack.u 0 [(72,0xe800e000e8000000e8),(76,0xe000e),(180,0xe8006000e8000000e8),(76,0x60006),(180,0x140010001400000014),(76,0x10001),(180,0xe8000000e8),(76,0xe000e),(212,0xe8),(224,0xe000e8000000a8000000a8000000a8),(256,0xe8000000e8000000e8),(256,0x280000002800000028),(256,0x140000001400000014),(256,0x30000000300000003),(256,0xa8000000a8000000a8),(64,0xa8),(192,0xe8000000e8000000e8),(64,0xe8),(192,0x280000002800000028),(64,0x28),(192,0x30000000300000003),(64,3),(192,0xa8000000a8),(384,0xa8000000a8),(160,0xa8),(128,0xa8),(96,0xe8000000e8),(288,0xe8),(172,0xe800000088008),(52,0x88),(76,0x88008),(128,0x80008),(48,8),(260,0x88),(64,0x88),(188,8),(80,0x80008),(304,8),(136,0xe0c0e000e0000000c0c),(72,0xe000e),(184,0xe0000000e0000000c0c),(64,0xe0c),(152,0xe000e000e),(112,0xe000e),(144,0x600060006),(112,0x60006),(144,0x100010001),(112,0x10001),(176,0xe0000000e),(80,0xe000e),(176,0x600000006),(80,0x60006),(176,0x100000001),(80,0x10001),(108,0)]),
  (_root_.OMAUnpack.u 0 [(76,0xc8c0c00088000000c0c),(220,0xc800c000c8),(292,0xe8c0e000a8000000c0c),(220,0xe8006000e8),(256,0x1400100014),(292,0x6840000028000000604),(248,0x14000000140000001),(228,0x310000003),(35,0),(1,1),(220,0x880a00008),(256,0x8c0600008),(256,0x400100004),(292,0xe8c00000a8000000c8c),(64,0xe8c),(192,0xe8c00000a8000000e8c),(64,0xe8c),(192,0x6840000028000000684),(64,0x684),(192,0x310000003000000031),(64,0x31),(192,0xa8000000a8000000e8c),(64,0xe8c),(320,0xa8000000e8c),(64,0x888),(64,0x888),(64,0x888),(192,0x888),(64,0x888),(320,0x888),(64,0xc8c),(64,0xc8c),(64,0xc8c),(128,0x684),(64,0x684),(64,0x684),(128,0x8c),(64,0x8c),(64,0x8c),(132,7),(64,7),(64,7),(188,0xc8c),(64,0xc8c),(320,0xc8c),(128,0x684),(64,0x684),(320,0x684),(88,0xc0000000c),(96,12),(164,0x8880000088),(100,0x888),(188,0xe800e000a8000000e8),(76,0xe000e),(180,0xa8000000a8000000e8),(64,0xe8),(120,0)]),
  (_root_.OMAUnpack.u 0 [(36,0x800000008),(96,8),(144,0xa000a),(48,10),(80,0xa000a),(176,10),(64,10),(200,0xa080a000a0000000808),(72,0xa000a),(184,0xa0000000a0000000808),(64,0xa08),(184,0xa0000000a),(80,0xa000a),(128,0x80808),(56,0x808),(72,0x80808),(144,0x80008),(296,0x800080000000808),(72,8),(208,8),(228,0x800080000000e800e000e8000000c8),(76,0xe000e),(184,0xe8c00000a8000000e8c),(64,0xe0c),(188,0xe8000000e8000000e8),(60,6),(132,0xc8),(128,0xc8),(140,0xe8c0a),(56,0xc8c),(72,0xe8c0a),(128,0xe8006),(52,0xc8),(76,0xe8006),(144,0xe0c00000e),(256,0x600000006),(232,0xa08),(256,0x604),(247,0),(1,1),(272,0xc0c0c),(128,0xc0c0c),(148,0xa880a00088),(108,0xa080a),(148,0xe8c0e00088),(108,0xe0c0e),(148,0xe8006000c8),(108,0x60006),(148,0x1400100004),(108,0x10001),(148,0x6840000028),(100,0x604),(156,0x1400000014),(91,0),(1,1),(144,0x28c02),(128,0x28c02),(144,0xe000e000e),(256,0x600060006),(256,0x100010001),(220,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xe0c),(64,0xe0c),(64,0xe0c),(120,6),(64,6),(64,6),(136,0x604),(64,0x604),(64,0x604),(119,0),(1,1),(63,0),(1,1),(63,0),(1,1),(135,0),(1,1),(63,0),(1,1),(63,0),(1,1),(192,0xe0c),(64,0xe0c),(320,0xe0c),(120,6),(64,6),(192,0xe0000000e0000000e),(256,0xe0000000e0000000e),(64,14),(200,0xc0c00000c0000000c0c),(256,0xc0000000c0000000c0c),(64,0xc0c),(184,0xc0000000c),(224,0xc000c000c),(260,0x8800800088),(288,0xc800c000c8000000c8),(76,0xc000c),(180,0xc8000000c8000000c8),(256,0x40000000400000004),(256,0xc8000000c8000000c8),(64,0xc8),(192,0x40000000400000004),(64,4),(156,0xc000c000c),(112,0xc000c),(176,0xc0000000c),(80,0xc000c),(304,0xc0000000c),(100,0x8800800088),(108,0x80008),(180,0x8800000088),(76,0x80008),(308,0x8800000088),(92,0x80008),(112,8),(128,0x80808),(128,0x80808),(128,0xa080a),(128,0xa080a),(144,0xa000a000a),(240,0x80808),(56,0x808),(192,0x808),(64,0x808),(64,0x808),(116,0)]),
  (_root_.OMAUnpack.u 0 [(8,0x8c),(256,0x31),(284,0xa8000000a8),(96,0xa8),(288,0xa8),(128,0xe8000000e8),(96,0xe8),(288,0xe8),(108,0xc000c),(48,12),(80,0xc000c),(176,12),(64,12),(144,0xe800e),(52,0xe8),(76,0xe800e),(128,0xa800a),(128,0xa800a),(128,0xe8006),(128,0xe8006),(116,0x28),(128,0x28),(128,0x14),(128,0x14),(128,0xa8),(64,0xa8),(64,0xa8),(128,0xe8),(64,0xe8),(64,0xe8),(140,0xe000e),(48,14),(80,0xe000e),(128,0x60006),(48,6),(80,0x60006),(128,0x10001),(47,0),(1,1),(80,0x10001),(176,14),(64,14),(192,14),(80,0xe000e),(304,14),(272,14),(120,0xa0800000a0000000a08),(64,0xa08),(184,0xa0000000a0000000a),(256,0xa0000000a0000000a),(64,10),(200,0x8080000080000000808),(256,0x8000000080000000808),(64,0x808),(184,0x800000008),(384,0x800000008),(72,0xe0c),(64,0xe0c),(184,6),(64,6),(264,0xe0c00000e0000000e0c),(64,0xe0c),(116,0)]),
  (_root_.OMAUnpack.u 0 [(76,0x8800000088000000808),(64,0x888),(320,0x88000000808),(72,0xe800e),(52,0xe8),(192,0xa8),(64,0xa8),(192,0xe8),(64,0xe8),(204,0xa800a),(256,0xe8006),(244,0x28),(256,0x14),(268,0x80808),(256,0xe000e),(244,0xc8),(260,0x888),(64,0x888),(200,0xe8c0a),(56,0xc8c),(200,0xe8006),(52,0xc8),(196,0x684),(64,0x684),(200,0xc0c0c),(256,0xa080a),(256,0xe0c0e),(256,0x28c02),(256,0xc0c0c),(56,0xc0c),(192,0xe0c),(128,0xe0c),(120,6),(128,6),(164,0xe8c00000a8),(100,0xe8c),(128,0x888),(128,0x888),(128,0xc8c),(128,0xc8c),(128,0x684),(128,0x684),(156,0x8880000088),(256,0xc8c0000088),(256,0x6840000028),(256,0x1400000014),(228,0x88),(244,0)]),
  (_root_.OMAUnpack.u 0 [(4,6),(292,0xe800e000c8),(108,0xe000e),(148,0xe8c00000a8),(100,0xe0c),(156,0xe8000000e8),(92,6),(144,0xe8c0a),(128,0xe8c0a),(148,0xe800e000e8),(292,0xe8c00000a8000000e0c),(248,0xe8000000e80000006),(228,0xa880a00088),(256,0xe8c0e00088),(256,0xe8006000c8),(256,0x1400100004),(228,0xe8c),(64,0xe8c),(64,0xe8c),(192,0xe8c),(64,0xe8c),(320,0xe8c),(124,0xe8000000a8000000e8),(64,0xe8),(128,0x88),(64,0x88),(64,0x88),(140,0x80008),(48,8),(80,0x80008),(176,8),(64,8),(200,0xe0c00000e0000000c0c),(64,0xe0c),(184,0xe000e000e0000000e),(80,0xe000e),(176,0x60006000600000006),(80,0x60006),(176,0x10001000100000001),(80,0x10001),(184,0xc8c0000088000000c0c),(64,0xc8c),(188,0xc800c00088000000c8),(76,0xc000c),(180,0x8800000088000000c8),(64,0xc8),(196,0xc0c0c000c0000000c0c),(72,0xc000c),(184,0x8880800088000000808),(256,0x8880000088000000888),(64,0x888),(188,0xa800a00088000000a8),(76,0xa000a),(180,0x8800000088000000a8),(64,0xa8),(196,0x8880800088000000808),(72,0x80808),(108,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xe8c),(128,0xe8c),(156,0xe8c00000a8),(256,0xe8000000e8),(228,0x888),(256,0xc8c),(256,0x684),(248,12),(64,12),(64,12),(144,0xe800e),(128,0xe800e),(116,0xa8),(128,0xa8),(128,0xe8),(128,0xe8),(196,0x8080000080000000808),(64,0x808),(184,0x80000000800000008),(256,0x80000000800000008),(64,8),(128,14),(64,14),(192,14),(64,14),(64,14),(200,0xc0c00000c0000000c0c),(64,0xc0c),(184,0xc0000000c0000000c),(256,0xc000c000c0000000c),(80,0xc000c),(176,0xc0000000c0000000c),(64,12),(196,0x880080008800000088),(76,0x80008),(180,0x880000008800000088),(64,0x88),(156,0x800080008),(112,0x80008),(112,10),(64,10),(64,10),(200,0xa0800000a0000000808),(64,0xa08),(184,0xa000a000a0000000a),(80,0xa000a),(144,0x800080008),(296,0x8080800080000000808),(72,0x80008),(176,0x800000008),(80,0x80008),(180,0xe8000000e8000000e8),(60,14),(144,0xe800e),(52,0xc8),(76,0xe800e),(144,0xe0000000e),(232,0xe0c),(244,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xe8c),(312,0x80008000800000008),(80,0x80008),(112,14),(292,0xe8000000e8),(92,14),(192,0xe8000000e8000000e),(228,0xe800e000c8),(220,8),(64,8),(64,8),(196,0xc800000088000000c8),(64,0xc8),(192,0xa800000088000000a8),(64,0xa8),(196,0x8880000088000000808),(64,0x888),(136,0xe800e),(244,0xa8),(256,0xe8),(268,0xe800e),(52,0xc8),(196,0xe8c),(64,0xe8c),(200,0xe8c0a),(240,14),(128,14),(124,0)])
]
private def nodeBits (i : ℕ) := ((nodeBitsData[i/32]?.getD 0) >>> (256*(i%32))) % 2^256

private def reachData : Array ℕ := #[
  (_root_.OMAUnpack.u 0 [(76,0xa8000000a8000000c8c),(128,0xe8c00000a8000000c8c),(124,0xfc000000fc000000cc),(128,0xfc000000fc000000cc),(132,0xa0a),(64,0xa0a),(64,0xa0a),(128,0x3f0000003f0000007f7),(128,0x7f7000003f0000007f7),(132,0x888),(64,0x888),(64,0x888),(128,0xfff),(64,0xfff),(64,0xfff),(92,0xc0c00000c0c),(128,0xc0c00000c0c),(132,0x88800000888),(128,0x88800000888),(312,0xa8000000e800e000a8000000e000e000a8000000e800e000a8),(256,0xfc000000fc007000fc00000070007000fc000000fc007000fc),(128,0x3f0000003f0000003f),(128,0x3f0000003f0000003f),(112,0x880088),(64,0x880088),(64,0x880088),(1088,0xe000e0c0e000c0c0e000e0c0e0000000e000e0c0e000c0c0e000e0c0e00000007000700070000000700070007000000070007000700000007000700070000000c8c088c0c8c000c0c8c088c0c8c000c0c8c088c0c8c000c0c8c088c0c8c00000a8a808a8a8a808a8a8a808a8a8a800a8a8a808a8a8a808a8a8a808a8a8a8cc00cc),(64,0xcc00cc),(192,0x3f003f),(64,0x3f003f),(196,0xa0a0a),(64,0xa0a0a),(196,0xff7fff),(64,0xff7fff),(204,0xa0a00000a0a),(128,0xa0a00000a0a),(128,0x70700000707),(128,0x70700000707),(132,0xfff00000fff),(128,0xfff00000fff),(168,0xcc00cc),(64,0xcc00cc),(64,0xcc00cc),(128,0x3f003f),(64,0x3f003f),(64,0x3f003f),(148,0xa0a00000a0a00000a0a),(128,0xa0a00000a0a00000a0a),(128,0x7070000070700000707),(128,0x7070000070700000707),(788,0xcc00cc00cc000000cc00cc00cc000000cc00cc00cc000000cc00cc00cc000000a0a000a0a0a000a0a0a000a0a0a000a0a0a000a0a0a000a0a0a000a0a0a000007fff3fff7fff0fff7fff3fff7fff00ff7fff3fff7fff0fff7fff3fff7fff),(128,0x73700370737),(128,0x3707370000073700370737),(256,0)]),
  (_root_.OMAUnpack.u 0 [(20,0xa000a),(64,0xa000a),(224,0xa000a000a),(296,0x808080008080800080808),(256,0xa0a0a000a0a0a000a0a0a),(240,0x808),(64,0x808),(64,0x808),(96,0x80800000808),(128,0x80800000808),(168,0xa000a),(64,0xa000a),(64,0xa000a),(632,0xa000a080a0008080a000a080a0000000a000a080a0008080a000a080a0000000808000808080008080800080808000808080008080800080808000808080e8c0e000a8000000c8c),(72,0xe0c0e),(180,0xfc007000fc000000cc),(76,0x70007),(120,0xa0a),(64,0xa0a),(64,0xa0a),(192,0x7f7000003f0000007f7),(64,0x707),(140,0x880088),(128,0x880088),(128,0xcc00cc),(128,0xcc00cc),(120,0x888),(64,0x888),(64,0x888),(136,0x3fff3f),(56,0xfff),(72,0x3fff3f),(148,0xc0c00000c0c),(256,0xa0a00000a0a),(256,0x70700000707),(240,0xc0c0c),(128,0xc0c0c),(148,0x8a8a8a80888),(112,0xa8a8a8),(144,0xfff7fff0fff),(112,0xff7fff),(116,0xe000e),(64,0xe000e),(192,0x70007),(64,0x70007),(196,0x880088),(64,0x880088),(220,0xe000e000e),(256,0x700070007),(296,0xc0c8c088c0c8c000c0c0c),(220,0xcc00cc00cc),(296,0xa8a8a800a8a8a800a8a8a8),(256,0xff7fff3fff7fff00ff7fff),(160,0)]),
  (_root_.OMAUnpack.u 0 [(20,0x70007),(64,0x70007),(64,0x70007),(120,0xa0800000a0000000a08),(256,0xa0000000a0000000a08),(128,0xa0800000a0000000a08),(152,0xa0000000a0000000a),(128,0xa0000000a0000000a),(136,0x8080000080800000808),(224,0x808000008080000080800000e0c00000e0000000e0c),(248,0x70000000700000007),(200,0xa0a),(64,0xa0a),(192,0x707),(64,0x707),(224,0xc0c00000c0c),(288,0xe0000000e0000000e0c),(128,0xe0c00000e0000000e0c),(120,0x70000000700000007),(128,0x70000000700000007),(136,0x707),(64,0x707),(64,0x707),(96,0xc0c00000c0c),(128,0xc0c00000c0c),(184,0xe0000000e0000000e),(128,0xe0000000e0000000e),(128,0x70000000700000007),(128,0x70000000700000007),(136,0xc0c00000c0c00000c0c),(188,0xc0c00000c0c00000c0c00000c800c000c8),(108,0xc000c),(148,0xcc000000cc),(236,0xc000c),(64,0xc000c),(224,0xc000c000c),(260,0x8800880088),(240,0xc8000000c8),(128,0xc8000000c8),(128,0xcc000000cc),(128,0xcc000000cc),(320,0xc8000000c800c000c8000000c000c000c8000000c800c000c8),(128,0xcc000000cc000000cc),(128,0xcc000000cc000000cc),(556,0xc000c000c0000000c000c000c0000000c000c000c0000000c000c000c0000000880088008800000088008800880000008800880088000000880088008800a080a),(56,0x808),(72,0xa080a),(152,0x80800000808),(240,0x80808),(128,0x80808),(128,0xa0a0a),(128,0xa0a0a),(100,0)]),
  (_root_.OMAUnpack.u 0 [(36,0xa0000000a),(128,0xa0000000a),(128,0xe0c00000e),(104,0xe0c),(152,0x700000007),(96,7),(136,0x707),(128,0x707),(152,0xe0000000e),(128,0xe0000000e),(128,0x700000007),(128,0x700000007),(132,0xc8c0000088),(100,0xc8c),(156,0xcc000000cc),(96,0xcc),(132,0xa0a),(128,0xa0a),(156,0x7f7000003f),(100,0x7f7),(132,0x888),(128,0x888),(128,0xfff),(128,0xfff),(160,0x88800000888),(256,0xfff00000fff),(248,0x8800000088),(128,0x8800000088),(128,0x3f0000003f),(128,0x3f0000003f),(108,0xc800c),(52,0xc8),(76,0xc800c),(116,0xcc),(64,0xcc),(64,0xcc),(192,0xc8),(64,0xc8),(64,0xc8),(128,0xcc),(64,0xcc),(64,0xcc),(140,0xc000c),(64,0xc000c),(64,0xc000c),(64,0xa800a),(52,0xa8),(76,0xa800a),(128,0xfc007),(52,0xfc),(76,0xfc007),(116,0x3f),(64,0x3f),(64,0x3f),(144,0x880088),(128,0x880088),(128,0xcc00cc),(128,0xcc00cc),(128,0x3f003f),(128,0x3f003f),(124,0xa000a),(64,0xa000a),(244,0xa8),(64,0xa8),(64,0xa8),(128,0xfc),(64,0xfc),(64,0xfc),(128,0x3f),(64,0x3f),(64,0x3f),(140,0xa000a),(64,0xa000a),(64,0xa000a),(44,0)]),
  (_root_.OMAUnpack.u 0 [(76,0x8800000088000000c0c),(128,0xc8c0000088000000c0c),(284,0x88000000c800c00088000000c000c00088000000c800c00088),(356,0xc000c0c0c000c0c0c000c0c0c0000000c000c0c0c000c0c0c000c0c0c000a880a00088000000888),(72,0xa080a),(200,0x808880888088800080808),(240,0x8800000088000000888),(128,0x8880000088000000888),(284,0x88000000a800a00088000000a000a00088000000a800a00088),(300,0x888088808880008088808880888000808880888088800080888088808880c800c),(52,0xc8),(192,0xcc),(64,0xcc),(204,0xa800a),(52,0xa8),(204,0xfc007),(52,0xfc),(192,0x3f),(64,0x3f),(208,0x3f003f),(252,0xa080a),(56,0x808),(208,0x80808),(256,0xa0a0a),(256,0x80808),(64,0x80808),(184,0xe0c0e),(56,0xc0c),(200,0x70007),(248,0xa0a),(64,0xa0a),(192,0x707),(64,0x707),(204,0x880088),(256,0xcc00cc),(248,0x888),(64,0x888),(200,0x3fff3f),(56,0xfff),(204,0xc0c0c),(260,0xa8a8a8),(256,0xff7fff),(252,0xc0c0c),(64,0xc0c0c),(196,0xa8a8a8),(64,0xa8a8a8),(196,0xa0800000a),(104,0xa08),(116,0)]),
  (_root_.OMAUnpack.u 0 [(40,0x8880000088),(100,0x888),(188,0xe800e000a8000000e8),(76,0xe000e),(180,0xa8000000a8000000e8),(128,0xe8000000a8000000e8),(384,0xa8000000e800e000a8000000e000e000a8000000e800e000a8000000e800e000e8000000e8),(76,0xe000e),(180,0xfc007000fc000000fc),(76,0x70007),(180,0xe8000000e8000000e8),(128,0xe8000000e8000000e8),(384,0xe8000000e800e000e8000000e000e000e8000000e800e000e8000000a8000000a8000000a8),(256,0xfc000000fc000000fc),(256,0x3f0000003f0000003f),(256,0xa8000000a8000000a8),(128,0xa8000000a8000000a8),(128,0xfc000000fc000000fc),(128,0xfc000000fc000000fc),(128,0x3f0000003f0000003f),(128,0x3f0000003f0000003f),(160,0xa8000000a8000000a8),(128,0xa8000000a8000000a8),(128,0xfc000000fc000000fc),(172,0xfc000000fc000000fc00000088008),(52,0x88),(76,0x88008),(128,0x80008),(64,0x80008),(244,0x88),(64,0x88),(64,0x88),(140,0x80008),(64,0x80008),(64,0x80008),(120,0xe0c0e000e0000000c0c),(72,0xe000e),(128,0xe000e),(64,0xe000e),(224,0xe000e000e),(280,0xe0000000e0000000c0c),(128,0xe0c00000e0000000c0c),(280,0xe0000000e000e000e0000000e000e000e0000000e000e000e),(320,0xe000e0c0e000c0c0e000e0c0e0000000e000e0c0e000c0c0e000e0c0e000e000e000e),(112,0xe000e),(144,0x700070007),(112,0x70007),(336,0xe0000000e000e000e0000000e000e000e0000000e000e000e),(256,0x7000000070007000700000007000700070000000700070007),(360,0xe000e000e0000000e000e000e0000000e000e000e0000000e000e000e000c8c0c00088000000c0c),(72,0xc0c0c),(108,0)]),
  (_root_.OMAUnpack.u 0 [(20,0x70007),(48,7),(208,0x88008),(52,0x88),(220,0xe000e000e),(256,0xe000e000e),(256,0x700070007),(296,0xc8c0c00088000000c0c),(220,0xc800c000c8),(292,0xe8c0e000a8000000c0c),(220,0xfc007000fc),(292,0x7f7000003f000000707),(228,0x8a8a8a80888),(256,0xfff7fff0fff),(284,0xe8c00000a8000000c8c),(64,0xe8c),(192,0xa8000000a8000000c8c),(128,0xe8c00000a8000000c8c),(124,0xe8000000e8000000c8),(64,0xe8),(192,0xfc000000fc000000cc),(64,0xfc),(192,0xe8000000e8000000c8),(128,0xe8000000e8000000c8),(68,0xa08),(64,0xa08),(64,0xa08),(192,0xa08),(64,0xa08),(64,0xa08),(128,0xe8c00000a8000000e8c),(64,0xe8c),(188,0xfc000000fc000000fc),(64,0xfc),(196,0x7f7000003f0000007f7),(64,0x7f7),(192,0xa8000000a8000000e8c),(128,0xe8c00000a8000000e8c),(64,0x888),(64,0x888),(64,0x888),(192,0x888),(64,0x888),(64,0x888),(64,0xc8c),(64,0xc8c),(64,0xc8c),(128,0x7f7),(64,0x7f7),(64,0x7f7),(132,0xfff),(64,0xfff),(64,0xfff),(188,0xc8c),(64,0xc8c),(64,0xc8c),(128,0x7f7),(64,0x7f7),(64,0x7f7),(88,0xc0c00000c),(104,0xc0c),(152,0xc0000000c),(128,0xc0000000c),(92,0)]),
  (_root_.OMAUnpack.u 0 [(316,0x800080808000808080008080800000008000808080008080800080808000e8c0e000a8000000c8c),(72,0xe0c0e),(180,0xe800e000e8000000c8),(76,0xe000e),(180,0xfc007000fc000000cc),(76,0x70007),(120,0xa08),(64,0xa08),(64,0xa08),(192,0xe8c00000a8000000e8c),(64,0xe0c),(188,0xfc000000fc000000fc),(60,7),(200,0x7f7000003f0000007f7),(64,0x707),(136,0x88008),(128,0x88008),(128,0xc800c),(128,0xc800c),(116,0xcc),(128,0xcc),(132,0x888),(64,0x888),(64,0x888),(136,0xe8c0a),(56,0xc8c),(72,0xe8c0a),(128,0xfc007),(52,0xcc),(76,0xfc007),(120,0xa0a),(64,0xa0a),(64,0xa0a),(128,0x7f7),(64,0x7f7),(64,0x7f7),(132,0x888),(64,0x888),(64,0x888),(136,0x3fff3f),(56,0xfff),(72,0x3fff3f),(140,0xc0c00000c),(256,0xa0800000a),(256,0xe0c00000e),(256,0x700000007),(232,0xa0a),(256,0x707),(264,0xc0c0c),(128,0xc0c0c),(148,0xa880a00088),(108,0xa080a),(148,0xe8c0e00088),(108,0xe0c0e),(148,0xfc007000cc),(108,0x70007),(148,0x7f7000003f),(100,0x707),(140,0x3fff3f),(128,0x3fff3f),(124,0xe000e),(48,14),(208,0xe000e),(48,14),(188,0)]),
  (_root_.OMAUnpack.u 0 [(40,0x8800800088),(256,0xc8000000c8),(96,0xc8),(192,0xc800c000c8000000c8),(76,0xc000c),(180,0xc8000000c8000000c8),(256,0xcc000000cc000000cc),(256,0xc8000000c8000000c8),(128,0xc8000000c8000000c8),(128,0xcc000000cc000000cc),(128,0xcc000000cc000000cc),(160,0xc8000000c8000000c8),(188,0xc8000000c8000000c8000000c000c000c),(112,0xc000c),(404,0xc0000000c000c000c0000000c000c000c0000000c000c000c00000008800800088),(108,0x80008),(148,0x8800000088),(128,0x8800000088),(320,0x88000000880080008800000080008000880000008800800088),(300,0x800080008000000080008000800000008000800080000000800080008000a080a),(56,0x808),(72,0xa080a),(144,0x808000008),(240,0x80808),(128,0x80808),(128,0xa080a),(128,0xa080a),(128,0xa000a),(48,10),(224,0xa000a000a),(240,0x80808),(56,0x808),(192,0x808),(64,0x808),(64,0x808),(192,0x808),(64,0x808),(64,0x808),(88,0x808000008),(104,0x808),(152,0x800000008),(128,0x800000008),(112,0xa000a),(48,10),(80,0xa000a),(176,10),(64,10),(64,10),(136,0xa080a000a0000000808),(72,0xa000a),(184,0xa0000000a0000000808),(128,0xa0800000a0000000808),(328,0xa0000000a000a000a0000000a000a000a0000000a000a000a000000080808),(56,0x808),(72,0x80808),(160,0x800080008),(204,0)]),
  (_root_.OMAUnpack.u 0 [(76,0x8080000080000000808),(256,0x8000000080000000808),(128,0x8080000080000000808),(152,0x80000000800000008),(232,0x800000008000000080000000e0c00000e0000000e0c),(248,0xe0000000e0000000e),(256,0x70000000700000007),(200,0xa08),(64,0xa08),(192,0xe0c),(64,0xe0c),(184,7),(64,7),(264,0xe0c00000e0000000e0c),(64,0xe0c),(192,0xe0000000e0000000e0c),(128,0xe0c00000e0000000e0c),(120,0xe0000000e0000000e),(64,14),(192,0x70000000700000007),(64,7),(136,0xe0c),(64,0xe0c),(64,0xe0c),(120,7),(64,7),(64,7),(136,0x707),(64,0x707),(64,0x707),(192,0xe0c),(64,0xe0c),(64,0xe0c),(120,7),(64,7),(64,7),(128,0xe0000000e0000000e),(256,0xe0000000e0000000e),(128,0xe0000000e0000000e),(160,0xe0000000e0000000e),(224,0xe0000000e0000000e0000000e0000000e0000000e),(256,0xe0000000e0000000e),(128,0xe0000000e0000000e),(136,0xc0c00000c0000000c0c),(256,0xc0000000c0000000c0c),(128,0xc0c00000c0000000c0c),(152,0xc0000000c0000000c),(128,0xc0000000c0000000c),(136,0xc0c00000c0c00000c0c),(188,0xc0c00000c0c00000c0c00000c800c000c8),(108,0xc000c),(148,0xc8000000c8),(256,0xcc000000cc),(236,0xc000c),(48,12),(224,0xc000c000c),(220,0)]),
  (_root_.OMAUnpack.u 0 [(40,0xa8000000a8),(128,0xa8000000a8),(128,0xfc000000fc),(128,0xfc000000fc),(108,0xc800c),(52,0xc8),(76,0xc800c),(116,0xc8),(64,0xc8),(64,0xc8),(128,0xcc),(64,0xcc),(64,0xcc),(128,0xc8),(64,0xc8),(64,0xc8),(140,0xc000c),(48,12),(80,0xc000c),(176,12),(64,12),(64,12),(80,0xa800a),(52,0xa8),(76,0xa800a),(128,0xe800e),(52,0xe8),(76,0xe800e),(128,0xfc007),(52,0xfc),(76,0xfc007),(116,0xa8),(64,0xa8),(64,0xa8),(128,0xfc),(64,0xfc),(64,0xfc),(128,0x3f),(64,0x3f),(64,0x3f),(140,0xa800a),(128,0xa800a),(128,0xfc007),(128,0xfc007),(116,0x3f),(128,0x3f),(144,0x3f003f),(128,0x3f003f),(112,0xa8),(64,0xa8),(64,0xa8),(192,0xa8),(64,0xa8),(64,0xa8),(64,0xe8),(64,0xe8),(64,0xe8),(192,0xe8),(64,0xe8),(64,0xe8),(64,0xa8),(64,0xa8),(64,0xa8),(128,0xfc),(64,0xfc),(64,0xfc),(140,0xe000e),(48,14),(80,0xe000e),(128,0x70007),(48,7),(80,0x70007),(176,14),(64,14),(64,14),(144,0xe000e),(64,0xe000e),(64,0xe000e),(120,0xa0800000a0000000a08),(256,0xa0800000a0000000a08),(64,0xa08),(184,0xa0000000a0000000a),(256,0xa0000000a0000000a),(128,0xa0000000a0000000a),(60,0)]),
  (_root_.OMAUnpack.u 0 [(8,0xcc),(260,0x888),(64,0x888),(200,0xe8c0a),(56,0xc8c),(200,0xfc007),(52,0xcc),(196,0x7f7),(64,0x7f7),(200,0xc0c0c),(256,0xa080a),(256,0xe0c0e),(260,0x3fff3f),(252,0xc0c0c),(56,0xc0c),(216,0xa0000000a),(96,10),(160,0xe0c00000e),(104,0xe0c),(128,0xe0c),(128,0xe0c),(120,7),(128,7),(160,0xe0000000e),(96,14),(160,0xe0000000e),(128,0xe0000000e),(128,0xe0000000e),(96,14),(164,0xc8c0000088),(100,0xc8c),(128,0xa08),(128,0xa08),(156,0xe8c00000a8),(100,0xe8c),(128,0x888),(128,0x888),(128,0xc8c),(128,0xc8c),(128,0x7f7),(128,0x7f7),(156,0x8880000088),(256,0xc8c0000088),(256,0x7f7000003f),(232,0x888),(256,0xfff),(280,0x8800000088),(96,0x88),(160,0xa8000000a8),(96,0xa8),(160,0xfc000000fc),(96,0xfc),(160,0x3f0000003f),(96,0x3f),(120,0)]),
  (_root_.OMAUnpack.u 0 [(36,0xe000e000e),(112,0xe000e),(440,0xe000e000e0000000e000e000e0000000e000e000e0000000e000e000e000c8c0c00088000000c0c),(72,0xc0c0c),(184,0xc8c0000088000000c0c),(64,0xc8c),(192,0x8800000088000000c0c),(128,0xc8c0000088000000c0c),(124,0xc800c00088000000c8),(76,0xc000c),(180,0x8800000088000000c8),(128,0xc800000088000000c8),(132,0xc0c0c000c0000000c0c),(72,0xc000c),(184,0xa880a00088000000888),(72,0xa080a),(184,0x8880800088000000808),(256,0x8880000088000000888),(64,0x888),(192,0x8800000088000000888),(128,0x8880000088000000888),(124,0xa800a00088000000a8),(76,0xa000a),(180,0x8800000088000000a8),(128,0xa800000088000000a8),(388,0x88000000a800a00088000000a000a00088000000a800a000880000008880800088000000808),(72,0x80808),(184,0x8800000088000000808),(128,0x8880000088000000808),(60,0xc8),(64,0xc8),(204,0xa800a),(52,0xa8),(204,0xe800e),(52,0xe8),(192,0xa8),(64,0xa8),(192,0xfc),(64,0xfc),(204,0xa800a),(256,0xfc007),(244,0x3f),(268,0xa080a),(56,0x808),(200,0x80808),(256,0xe0c0e),(56,0xc0c),(200,0xe000e),(256,0x70007),(256,0x88008),(256,0xc800c),(236,0)]),
  (_root_.OMAUnpack.u 0 [(72,0xe800e000e8000000e8),(76,0xe000e),(180,0xe800e000e8000000e8),(76,0xe000e),(180,0xfc007000fc000000fc),(76,0x70007),(180,0xe800e000e8000000e8),(76,0xe000e),(436,0xe8000000e800e000e8000000e000e000e8000000e800e000e8000000a8000000a8000000a8),(256,0xe8000000e8000000e8),(256,0xa8000000a8000000a8),(256,0xfc000000fc000000fc),(256,0x3f0000003f0000003f),(256,0xa8000000a8000000a8),(64,0xa8),(192,0xe8000000e8000000e8),(64,0xe8),(192,0xa8000000a8000000a8),(64,0xa8),(192,0x3f0000003f0000003f),(64,0x3f),(192,0xa8000000a8000000a8),(256,0xa8000000a8000000a8),(128,0xa8000000a8000000a8),(160,0xa8000000a8000000a8),(224,0xa8000000a8000000a8000000e8000000e8000000e8),(288,0xe8000000e8000000e8),(172,0xe8000000e8000000e800000088008),(52,0x88),(76,0x88008),(128,0x80008),(48,8),(196,0x88),(64,0x88),(64,0x88),(140,0x80008),(48,8),(80,0x80008),(176,8),(64,8),(64,8),(136,0xe0c0e000e0000000c0c),(72,0xe000e),(184,0xe0c00000e0000000c0c),(64,0xe0c),(152,0xe000e000e),(112,0xe000e),(144,0xe000e000e),(112,0xe000e),(144,0x700070007),(112,0x70007),(176,0xe000e000e0000000e),(80,0xe000e),(176,0xe000e000e0000000e),(80,0xe000e),(176,0x70007000700000007),(80,0x70007),(108,0)]),
  (_root_.OMAUnpack.u 0 [(76,0xc8c0c00088000000c0c),(220,0xc800c000c8),(292,0xe8c0e000a8000000c0c),(220,0xe800e000e8),(256,0xfc007000fc),(292,0xe8c00000a8000000e0c),(248,0xfc000000fc0000007),(264,0x7f7000003f000000707),(220,0xa880a00088),(256,0xe8c0e00088),(256,0xfc007000cc),(292,0xe8c00000a8000000c8c),(64,0xe8c),(192,0xe8c00000a8000000e8c),(64,0xe8c),(192,0xe8c00000a8000000e8c),(64,0xe8c),(192,0x7f7000003f0000007f7),(64,0x7f7),(192,0xe8c00000a8000000e8c),(64,0xe8c),(192,0xa8000000a8000000e8c),(128,0xe8c00000a8000000e8c),(64,0x888),(64,0x888),(64,0x888),(128,0x888),(64,0x888),(64,0x888),(192,0x888),(64,0x888),(64,0x888),(64,0xc8c),(64,0xc8c),(64,0xc8c),(128,0xe8c),(64,0xe8c),(64,0xe8c),(128,0xc8c),(64,0xc8c),(64,0xc8c),(132,0xfff),(64,0xfff),(64,0xfff),(124,0xc8c),(64,0xc8c),(64,0xc8c),(192,0xc8c),(64,0xc8c),(64,0xc8c),(64,0xe8c),(64,0xe8c),(64,0xe8c),(192,0xe8c),(64,0xe8c),(64,0xe8c),(88,0xc0000000c),(96,12),(164,0x8880000088),(100,0x888),(188,0xe800e000a8000000e8),(76,0xe000e),(180,0xe8000000a8000000e8),(64,0xe8),(120,0)]),
  (_root_.OMAUnpack.u 0 [(36,0x800000008),(96,8),(144,0xa000a),(48,10),(80,0xa000a),(112,10),(64,10),(64,10),(200,0xa080a000a0000000808),(72,0xa000a),(184,0xa0800000a0000000808),(64,0xa08),(184,0xa000a000a0000000a),(80,0xa000a),(128,0x80808),(56,0x808),(72,0x80808),(144,0x800080008),(296,0x8080800080000000808),(72,0x80008),(436,0x80000000800080008000000080008000800000008000800080000000e800e000e8000000c8),(76,0xe000e),(184,0xe8c00000a8000000e8c),(64,0xe0c),(188,0xe8000000e8000000e8),(60,14),(132,0xc8),(128,0xc8),(140,0xe8c0a),(56,0xc8c),(72,0xe8c0a),(128,0xe800e),(52,0xc8),(76,0xe800e),(144,0xe0c00000e),(256,0xe0000000e),(232,0xa08),(256,0xe0c),(248,7),(272,0xc0c0c),(128,0xc0c0c),(148,0xa880a00088),(108,0xa080a),(148,0xe8c0e00088),(108,0xe0c0e),(148,0xe800e000c8),(108,0xe000e),(148,0xfc007000cc),(108,0x70007),(148,0xe8c00000a8),(100,0xe0c),(156,0xfc000000fc),(92,7),(144,0xe8c0a),(128,0xe8c0a),(144,0xe000e000e),(256,0xe000e000e),(256,0x700070007),(220,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xe0c),(64,0xe0c),(64,0xe0c),(120,14),(64,14),(64,14),(136,0xe0c),(64,0xe0c),(64,0xe0c),(120,7),(64,7),(64,7),(136,0x707),(64,0x707),(64,0x707),(128,0xe0c),(64,0xe0c),(64,0xe0c),(192,0xe0c),(64,0xe0c),(64,0xe0c),(56,14),(64,14),(64,14),(192,0xe0000000e0000000e),(256,0xe0000000e0000000e),(64,14),(200,0xc0c00000c0000000c0c),(256,0xc0c00000c0000000c0c),(64,0xc0c),(184,0xc0000000c0000000c),(224,0xc000c000c),(260,0x8800800088),(288,0xc800c000c8000000c8),(76,0xc000c),(180,0xc8000000c8000000c8),(256,0xcc000000cc000000cc),(256,0xc8000000c8000000c8),(64,0xc8),(192,0xcc000000cc000000cc),(64,0xcc),(156,0xc000c000c),(112,0xc000c),(176,0xc000c000c0000000c),(80,0xc000c),(176,0xc0000000c0000000c),(128,0xc0000000c0000000c),(100,0x8800800088),(108,0x80008),(180,0x880080008800000088),(76,0x80008),(180,0x880000008800000088),(128,0x880000008800000088),(92,0x800080008),(112,0x80008),(128,0x80808),(128,0x80808),(128,0xa080a),(128,0xa080a),(144,0xa000a000a),(240,0x80808),(56,0x808),(192,0x808),(64,0x808),(64,0x808),(116,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xc8c),(256,0x7f7),(284,0xa8000000a8),(96,0xa8),(160,0xa8000000a8),(128,0xa8000000a8),(128,0xe8000000e8),(96,0xe8),(160,0xe8000000e8),(128,0xe8000000e8),(108,0xc000c),(48,12),(80,0xc000c),(112,12),(64,12),(64,12),(144,0xe800e),(52,0xe8),(76,0xe800e),(128,0xa800a),(128,0xa800a),(128,0xe800e),(128,0xe800e),(116,0xa8),(128,0xa8),(128,0xfc),(128,0xfc),(128,0xa8),(64,0xa8),(64,0xa8),(128,0xe8),(64,0xe8),(64,0xe8),(140,0xe000e),(48,14),(80,0xe000e),(128,0xe000e),(48,14),(80,0xe000e),(128,0x70007),(48,7),(80,0x70007),(112,14),(64,14),(64,14),(144,0xe000e),(48,14),(80,0xe000e),(176,14),(64,14),(64,14),(144,0xe000e),(64,0xe000e),(64,0xe000e),(120,0xa0800000a0000000a08),(64,0xa08),(184,0xa0000000a0000000a),(256,0xa0000000a0000000a),(64,10),(200,0x8080000080000000808),(256,0x8080000080000000808),(64,0x808),(184,0x80000000800000008),(256,0x80000000800000008),(128,0x80000000800000008),(72,0xe0c),(64,0xe0c),(184,14),(64,14),(264,0xe0c00000e0000000e0c),(64,0xe0c),(116,0)]),
  (_root_.OMAUnpack.u 0 [(76,0x8880000088000000808),(64,0x888),(192,0x8800000088000000808),(128,0x8880000088000000808),(72,0xe800e),(52,0xe8),(192,0xa8),(64,0xa8),(192,0xe8),(64,0xe8),(204,0xa800a),(256,0xe800e),(244,0xa8),(256,0xfc),(268,0x80808),(256,0xe000e),(244,0xc8),(260,0x888),(64,0x888),(200,0xe8c0a),(56,0xc8c),(200,0xe800e),(52,0xc8),(196,0xe8c),(64,0xe8c),(200,0xc0c0c),(256,0xa080a),(256,0xe0c0e),(256,0xe8c0a),(256,0xc0c0c),(56,0xc0c),(192,0xe0c),(128,0xe0c),(120,14),(128,14),(164,0xe8c00000a8),(100,0xe8c),(128,0x888),(128,0x888),(128,0xc8c),(128,0xc8c),(128,0xe8c),(128,0xe8c),(156,0x8880000088),(256,0xc8c0000088),(256,0xe8c00000a8),(256,0xfc000000fc),(228,0x888),(244,0)]),
  (_root_.OMAUnpack.u 0 [(4,14),(292,0xe800e000c8),(108,0xe000e),(148,0xe8c00000a8),(100,0xe0c),(156,0xe8000000e8),(92,14),(144,0xe8c0a),(128,0xe8c0a),(148,0xe800e000e8),(292,0xe8c00000a8000000e0c),(248,0xe8000000e8000000e),(228,0xa880a00088),(256,0xe8c0e00088),(256,0xe800e000c8),(256,0xfc007000cc),(228,0xe8c),(64,0xe8c),(64,0xe8c),(128,0xe8c),(64,0xe8c),(64,0xe8c),(192,0xe8c),(64,0xe8c),(64,0xe8c),(124,0xe8000000a8000000e8),(64,0xe8),(128,0x88),(64,0x88),(64,0x88),(140,0x80008),(48,8),(80,0x80008),(112,8),(64,8),(64,8),(200,0xe0c00000e0000000c0c),(64,0xe0c),(184,0xe000e000e0000000e),(80,0xe000e),(176,0xe000e000e0000000e),(80,0xe000e),(176,0x70007000700000007),(80,0x70007),(184,0xc8c0000088000000c0c),(64,0xc8c),(188,0xc800c00088000000c8),(76,0xc000c),(180,0xc800000088000000c8),(64,0xc8),(196,0xc0c0c000c0000000c0c),(72,0xc000c),(184,0x8880800088000000808),(256,0x8880000088000000888),(64,0x888),(188,0xa800a00088000000a8),(76,0xa000a),(180,0xa800000088000000a8),(64,0xa8),(196,0x8880800088000000808),(72,0x80808),(108,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xe8c),(128,0xe8c),(156,0xe8c00000a8),(256,0xe8000000e8),(228,0x888),(256,0xc8c),(256,0xe8c),(248,12),(64,12),(64,12),(144,0xe800e),(128,0xe800e),(116,0xa8),(128,0xa8),(128,0xe8),(128,0xe8),(196,0x8080000080000000808),(64,0x808),(184,0x80000000800000008),(256,0x80000000800000008),(64,8),(128,14),(64,14),(192,14),(64,14),(64,14),(200,0xc0c00000c0000000c0c),(64,0xc0c),(184,0xc0000000c0000000c),(256,0xc000c000c0000000c),(80,0xc000c),(176,0xc0000000c0000000c),(64,12),(196,0x880080008800000088),(76,0x80008),(180,0x880000008800000088),(64,0x88),(156,0x800080008),(112,0x80008),(112,10),(64,10),(64,10),(200,0xa0800000a0000000808),(64,0xa08),(184,0xa000a000a0000000a),(80,0xa000a),(144,0x800080008),(296,0x8080800080000000808),(72,0x80008),(176,0x80008000800000008),(80,0x80008),(180,0xe8000000e8000000e8),(60,14),(144,0xe800e),(52,0xc8),(76,0xe800e),(144,0xe0000000e),(232,0xe0c),(244,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xe8c),(312,0x80008000800000008),(80,0x80008),(112,14),(292,0xe8000000e8),(92,14),(192,0xe8000000e8000000e),(228,0xe800e000c8),(220,8),(64,8),(64,8),(196,0xc800000088000000c8),(64,0xc8),(192,0xa800000088000000a8),(64,0xa8),(196,0x8880000088000000808),(64,0x888),(136,0xe800e),(244,0xa8),(256,0xe8),(268,0xe800e),(52,0xc8),(196,0xe8c),(64,0xe8c),(200,0xe8c0a),(240,14),(128,14),(124,0)])
]
private def reach (i : ℕ) := ((reachData[i/32]?.getD 0) >>> (256*(i%32))) % 2^256

private def packedEdgesData : Array ℕ := #[
  (_root_.OMAUnpack.u 0 [(12,0x34c),(320,0x348),(324,0x344d),(324,0x33c1e),(328,0x338000d),(324,0x33400074),(328,0x330cb0d0ca),(320,0x324b30741c),(288,0x32),(60,12),(264,0x31c),(60,0x6c),(328,0x3186e0d0c5000000c0c4),(320,0x30c6c074c20000006c1a),(252,0x304),(80,0xb8),(232,3),(88,0x64),(240,0x2fc),(80,0x1d400108),(60,0x1cc),(180,0x1c4),(80,0xe8),(56,6),(184,0x2f8),(160,0x2a8),(160,0x2f4),(156,0x2f),(172,0x2ecba),(160,0xa027),(160,0x2e4b3),(160,0x2e016),(180,0x2dcb6000b5),(320,0x2d0b3000b2),(160,0x2c4b000015),(172,0x2bc000000019c),(120,0x2b8),(40,0x98),(120,0x2b4),(156,0x2b),(40,5),(124,0x2ac),(80,0xb8),(80,0x2a8),(80,0x2a4),(76,0x2a),(84,0x64),(80,0x29c),(80,0x298),(88,0x294a4),(160,0xa027),(80,0x9424),(80,0x1ec7a),(160,0x28ca2),(80,0x28412),(68,0x28),(44,0xc8),(40,0xb8),(76,0xac000000013),(84,0x98000000012c),(80,0x8c000000027c),(80,0x64),(80,0x278),(36,5),(44,0x274),(240,0x440000000270000d0000c8000c000108000b400104000a8000fc),(40,0x98),(140,0xf8000000026c000840026800074),(80,0x6c000e80002c),(60,0x6000264),(36,5),(172,0xe00001800260000400025c960000022488),(108,0x13),(52,0x980f),(500,0x25494000932248800092),(160,0x19027000000980f0000e),(432,0x2440022c),(140,0x2400023c000fc),(140,0x23800034),(408,0x2348c22c8a2248821c86),(160,0x21400210830a027000000980f0000e),(80,0x208002040c),(352,0x200001dc),(80,0x108000b4),(220,0x1fc),(100,0xe80002c),(248,0x1f87d1dc7c),(80,0x158000b42c),(220,0x1ec7a),(100,0x1480002c0a),(360,0x1e4781dc76000001d4740b8000b42c000001cc72),(196,0x1c4480007),(124,0x640002c0a0000006009),(220,0x1bc6e0000019c66),(108,0x13),(52,0x980f),(120,0x1b46c),(152,0x1ac),(48,0x5008),(180,0x1a8690006819c6600065),(160,0x19027000000980f0000e),(120,0x18c6200061),(200,0x1805f000000500800007),(108,0x1780016),(84,0x108000b4),(240,0x17400074),(80,0xe80002c),(56,0x17),(104,0x16c00018),(88,0x1685916057),(80,0x158000b42c),(240,0x1545407453),(80,0x1480002c0a),(56,0x1445),(104,0x13c0001805),(100,0x1384d000000c831),(108,0x13),(172,0x980f0000012c0000000128220000012448),(328,0x11c460000005008000001140000000110040000010c000d),(144,0x108000b40010400100000fc),(80,0xf8),(100,0xf4000f0000ec00074),(80,0xe80002c),(60,0xe4),(788,0xe000018000dc0000c000d8350d0330c8310c02f0b8000b42c0ac000a8290a027000000980f0000e094240000008c220842007c1e0741c0000006c1a0640002c0a000000600905c1600015050080000704c12018050440404002),(240,0xf0000e),(80,0x340c),(120,0x2c0a),(40,9),(160,0x80000700000018050000400c02),(640,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x434),(160,0xfc),(476,0x43),(244,0xf8),(400,0x42c),(116,0x108000000024),(44,0x2b8),(72,4),(48,0xf4),(380,0x2440022c),(140,0x108000b4002400023c000fc),(80,0xf8),(56,0xf4000f),(344,0x428),(320,0x424),(316,0x42),(84,0x108),(240,0x41c),(80,0xe8),(240,0x418),(160,0xfc),(160,0x414),(160,0xe4),(156,0x41),(84,0x108),(80,0xfc),(80,0xf8),(80,0x40c),(80,0xe8),(80,0x408),(76,14),(84,0x404),(160,0x108000000010400000002b8),(72,4),(48,0xf4),(40,0xec),(80,0xe8),(76,0x2b),(84,0x3fc),(80,0xdc00000003f8),(648,0x3f4fc),(652,0x3ec003c4),(648,0x3e8f93c4f8),(612,0x3dc),(40,0xc8),(648,0x3d8f5000000c831),(588,0x3d),(64,0x3bc),(648,0x3ccf23c4f00c8313bcee),(572,0x3b4),(80,0xb8),(580,0x3b0003a4),(80,0x108000b4),(568,0x3acea3a4e8),(80,0x158000b42c),(532,0x39c),(120,0xac),(660,0x398001dc000c8001d4001080000000104000a8),(648,0x394e41dce30c8311d4e20b8000b42c0ac000a829),(492,0x384),(160,0x2a8),(488,0x380df),(160,0xa027),(512,0x3780000000224),(120,0x2b8),(40,0x98),(440,0x374),(240,0x2a4),(408,0x370db),(240,0x9424),(432,0x3680000000224),(116,0xb80000000214000000013),(84,0x12c),(40,0x8c),(408,0x3644d0000022488),(240,0x12c000000012822),(512,0x2440022c002240021c00108000b40024000354000fc),(40,0x98),(100,0xf8000000026c00084),(644,0x360d722cd62248821c860b8000b42c21400354d40a027000000980f0000e094240000008c220842),(324,0)]),
  (_root_.OMAUnpack.u 0 [(20,0x51d46),(160,0xa027),(160,0x5152e),(160,0x5105f),(152,0x50c),(640,0x508),(320,0x174),(320,0x504),(312,5),(164,0x17),(164,0x4fc),(80,0x108),(240,0x4f8),(80,0xe8),(80,0x4f4),(80,0x16c),(76,0x4f),(652,0x4ed3a),(652,0x4e40022c),(648,0x4e13722c8a),(612,0x3b4),(80,0xb8),(560,0x4d8),(320,0x4d4),(328,0x4d133),(320,0x4a454),(336,0x4c9310d13),(324,0x4bd2e07453),(292,0x304),(80,0xb8),(232,3),(88,0x64),(240,0x4b4),(316,0x4b),(164,0x4ac),(168,0x4a859),(320,0x4a454),(156,0x1445),(152,0x4a),(84,0xb8),(240,0x49c),(80,0x64),(80,0x498),(80,0x494),(76,0x49),(652,0x48d22),(632,0x484),(156,0x13),(480,0x48),(244,0x12c),(440,0x47c0000000224),(192,4),(48,0x128),(360,0x478),(320,0x124),(328,0x47878),(320,0x12448),(312,0x474),(156,0x13),(164,0x468),(160,0x11c),(168,0x4711b),(320,0x46919),(160,0x46046),(152,0x45c),(156,0x13),(84,0x12c),(72,3),(168,0x458),(80,0x114),(80,0x454),(40,0xc8),(120,0x2b8),(72,0x9800000004),(84,0x128000000045),(164,0x44c),(36,5),(80,0x448000000011),(44,0x444),(636,0x44),(84,0x108),(560,0x43c),(120,0x104),(540,0x438001dc),(112,0x104001),(496,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x5d4),(320,0x1fc),(316,0x5d),(652,0x5bc7d),(660,0x5cd721dc7c),(612,0x5c4),(316,0x5c),(332,0x5bc7d),(320,0x1ec7a),(312,0x5b8),(648,0x47878),(652,0x5b4001dc),(648,0x5b1611dc76),(612,0x5ac),(60,0x1d4),(648,0x5a8f51dd69000001d474),(568,0x5a),(84,0x59400108),(60,0x1cc),(648,0x59d223a56600000595640b8000b42c000001cc72),(492,0x58c),(316,0x45),(348,0x589610016),(320,0x57d5e0007),(296,0x574),(648,0x5715b),(632,0x568),(320,0x1b4),(328,0x5686e),(320,0x1b46c),(312,0x564),(156,0x13),(160,0x56),(164,0x1ac),(160,0x55c),(648,0x55955),(660,0x5515300152),(612,0x3dc),(40,0xc8),(648,0x3d8f5000000c831),(660,0x545500014f0c8310014e),(572,0x434),(160,0xfc),(480,0x534),(316,0x53),(332,0x52d48),(320,0x52862),(340,0x5254800068),(320,0x18c6200061),(292,0x418),(160,0xfc),(160,0x414),(160,0xe4),(148,0)]),
  (_root_.OMAUnpack.u 0 [(8,0x67),(324,0x66c),(320,0x668),(156,0x13),(164,0x664),(160,0x278),(156,0x66),(84,0xb8),(76,0x13),(84,0x12c),(80,0x49c),(80,0x64),(80,0x458),(80,0x274),(80,0x65c),(756,0x65800000002240000000108000000024),(44,0x2b8),(72,4),(48,0x26c),(360,0x654),(316,0x65),(324,0x64c),(160,0xfc),(160,0x648),(160,0x644),(156,0x64),(164,0xc80000000108000000010400000002b8),(72,0x9800000004),(88,0x26c000000063c),(80,0xe8),(80,0x44c),(36,5),(80,0x3fc000000026),(44,0x25c),(648,0x63896),(632,0x634),(648,0x63094),(660,0x62d8a00093),(680,0x62588001872248800092),(572,0x618),(640,0x614),(116,0x24),(544,0x5e4003a4),(120,0x2400023c),(500,0x42c),(116,0x24),(44,0x2b8),(120,0x238),(356,0x61),(652,0x60d82),(652,0x4e40022c),(648,0x4e13722c8a),(652,0x6040000000224),(648,0x6017f0000022488),(592,0x5f8),(60,0x21c),(648,0x5f57c22d7b2248821c86),(572,0x5e8),(120,0x214),(580,0x5e4003a40022400594),(76,0x2400021),(572,0x5e08c3a4e82248859577),(80,0x2140021083),(492,0x5d8),(156,0x214000000013),(124,0x208),(420,0x2440022c002240021c),(100,0x24000210000fc),(40,0x98),(100,0x23800204),(332,2),(636,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x708),(640,0x704),(632,7),(328,0x2f4),(320,0x2f8),(160,0x2a8),(160,0x2f4),(156,0x2f),(164,0x6fc),(648,0x6f9bd),(628,0x6d),(324,0x2e4),(316,0x6f),(164,0x2a8),(160,0x2e4),(160,0x6ec),(160,0x6e8),(648,0x6e5b7),(660,0x6e1b7001b6),(612,0x6d4),(316,0x6c),(332,0x6d0cb),(320,0x2e4b3),(340,0x6cccb001b2),(320,0x2d0b3000b2),(292,0x6c4),(316,0x6c),(164,0x6bc),(168,0x6b8b6),(320,0x2e4b3),(156,0x6b4b),(152,0x6b),(644,0x6ac),(160,0x2b8),(480,0x6a8),(320,0x2b4),(320,0x6a4),(160,0x2b8),(156,0x6a),(160,0x2b),(164,0x69c),(640,0x384),(160,0x2a8),(480,0x374),(240,0x2a4),(400,0x698),(316,0x2a),(324,0x688),(160,0x2a8),(156,0x4b),(164,0x29c),(160,0x2ac),(80,0xb8),(80,0x2a8),(80,0x2a4),(76,0x2a),(84,0x64),(80,0x29c),(80,0x298),(80,0x694),(648,0x691a3),(632,0x688),(160,0x2a8),(156,0x4b),(164,0x29c),(164,0x685a),(164,0xa027),(160,0x4a454),(160,0x28ca2),(152,0x67c),(160,0x2a8),(80,0x2a4),(76,0x5c),(164,0x29c),(80,0x678),(80,0x674),(628,0)]),
  (_root_.OMAUnpack.u 0 [(20,0x380df),(632,0x378),(640,0x788),(640,0x788),(644,0x785e),(636,0x77c),(640,0x778),(640,0x774),(648,0x771db),(660,0x769d922dd8),(752,0x75c003a4002240059400108000000024000354),(648,0x759d53a56622488595770b8000b42c21400354d4),(488,0x75),(644,0x34c),(320,0x348),(320,0x344),(644,0x344d),(636,0x344),(320,0x33c),(320,0x3ec),(640,0x338),(320,0x334),(320,0x74c),(648,0x6d0cb),(660,0x748cb3c5d1),(608,0x74),(324,0x73c),(320,0x738),(640,0x734),(316,0x73),(324,0x72c),(664,0x729533c4f),(684,0x7255b3c4f0000003bdc8),(572,0x71c),(320,0x718),(348,0x715480d0c5),(320,0x71062074c2),(292,0x304),(640,0x70c),(312,3),(316,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x7dc),(80,0x108),(80,0x2b8),(72,4),(88,0x4f8),(80,0xe8),(80,0x7d8),(80,0x3fc),(80,0x3f8),(640,0x7d4),(648,0x3f4fc),(632,0x3ec),(636,0x7d),(652,0x7ccf9),(660,0x3e8f93c4f8),(612,0x3dc),(640,0x3d8),(648,0x7c8f5),(632,0x738),(640,0x7c4),(648,0x7c0f2),(652,0x3ec003c4),(644,0x729533c4f),(612,0x3d),(64,0x3bc),(648,0x3ccf23c4f00c8313bcee),(572,0x3b4),(636,0x3b),(644,0x7bc),(648,0x7b8ea),(652,0x7b4003a4),(648,0x7b1eb3a4e8),(612,0x7a8),(640,0x7a4),(636,0x7a),(652,0x79de6),(660,0x795e41dce3),(680,0x78d501dd690c8311d4e2),(572,0x384),(640,0x384),(628,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x844),(640,0x478),(636,0x84),(644,0x83c),(648,0x83e0e),(632,0x834),(320,0x468),(328,0x8360c),(320,0x46919),(308,0x47),(324,0x468),(156,0x46),(164,0x82c),(640,0x828),(156,0x13),(164,0x824),(160,0x458),(156,0x82),(644,0x58c),(316,0x45),(324,0x81c),(160,0x2b8),(160,0x818),(160,0x44c),(160,0x814),(160,0x2b8),(72,4),(88,0x41c),(160,0x7d8),(80,0x448),(80,0x444),(636,0x44),(640,0x81),(644,0x80c),(640,0x434),(640,0x808),(640,0x804),(632,8),(648,0x428),(320,0x424),(316,0x42),(644,0x7fc),(320,0x41c),(320,0x7f8),(640,0x7f4),(320,0x414),(316,0x7f),(644,0x7ec),(320,0x40c),(320,0x7e8),(160,0xfc),(152,5),(168,0x408),(160,0x7e4),(636,0x7e),(236,4),(396,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x898),(640,0x894),(320,0x4f8),(316,0x89),(324,0x88c),(160,0x4f4),(156,0x4f),(644,0x85c),(648,0x4ed3a),(632,0x4e4),(640,0x888),(648,0x88537),(628,0x88),(644,0x4d8),(320,0x4d4),(320,0x858),(648,0x4d133),(632,0x87c),(648,0x87a1c),(660,0x8761c3c61b),(612,0x868),(320,0x864),(328,0x86131),(320,0x5152e),(312,0x85c),(640,0x858),(316,0x4b),(324,0x4b4),(316,0x4b),(164,0x4ac),(160,0x85c),(640,0x858),(316,0x4b),(324,0x854),(636,0x85),(324,0x49c),(320,0x84c),(320,0x824),(160,0x498),(156,0x4a),(84,0xb8),(240,0x49c),(80,0x64),(80,0x498),(80,0x494),(76,0x49),(644,0x48c),(648,0x48d22),(632,0x484),(640,0x848),(628,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x8f4),(316,0x8f),(332,0x8ed61),(320,0x8e95e),(312,0x574),(636,0x57),(652,0x5715b),(628,0x57),(644,0x8e4),(636,0x8e),(320,0x56),(324,0x55c),(640,0x8dc),(648,0x55955),(632,0x8c8),(648,0x8c553),(660,0x5515300152),(612,0x8d8),(644,0x8d55),(664,0x8d2330014f),(680,0x545500014f0c8310014e),(572,0x8c8),(640,0x534),(316,0x53),(324,0x8c4),(640,0x52c),(320,0x528),(320,0x8c8),(648,0x8c553),(628,0x8c),(652,0x8be2e),(632,0x8b4),(320,0x8ac),(316,0x8b),(164,0x2a8),(160,0x8ac),(160,0x8a8),(160,0x50c),(640,0x8a4),(636,0x8a),(644,0x89c),(312,5),(316,0)]),
  (_root_.OMAUnpack.u 0 [(20,0x9517f),(632,0x94c),(640,0x948),(648,0x9457c),(660,0x9418a22d7b),(612,0x93c),(640,0x938),(640,0x934),(708,0x931883a63e2248859577),(572,0x92c),(640,0x5d4),(636,0x5d),(644,0x928),(648,0x92572),(632,0x5c4),(640,0x5c4),(316,0x5c),(324,0x5c4),(640,0x5b8),(640,0x5b4),(636,0x92),(644,0x91c),(640,0x918),(668,0x916331dd69),(608,0x91),(644,0x90c),(668,0x90a413a566),(604,9),(68,0x594),(648,0x8fd7f3a63e0000059564),(572,0x58c),(640,0x8f4),(648,0x8ed61),(656,0x589610016),(604,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x694),(640,0x67c),(160,0x2a8),(80,0x2a4),(76,0x5c),(164,0x29c),(80,0x678),(80,0x674),(636,0x9a),(640,0x67),(324,0x66c),(320,0x99c),(640,0x998),(320,0x664),(320,0x994),(640,0x65c),(636,0x99),(644,0x98c),(640,0x654),(316,0x65),(324,0x988),(640,0x984),(320,0x648),(320,0x64c),(160,0xfc),(160,0x648),(160,0x644),(156,0x98),(644,0x97c),(320,0x978),(320,0x638),(640,0x634),(640,0x974),(636,0x97),(652,0x96d8a),(632,0x968),(648,0x96588),(660,0x9625700187),(612,0x618),(640,0x958),(636,0x61),(644,0x954),(648,0x60d82),(632,0x604),(632,6),(636,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x6fc),(640,0x6fc),(648,0x6f9bd),(632,0x6fc),(636,0x6f),(164,0x2a8),(160,0x2e4),(160,0x6ec),(160,0x6e8),(640,0x6e4),(640,0x6e8),(648,0x6e5b7),(660,0x6e1b7001b6),(612,0x6d4),(636,0x6d),(644,0x6d4),(668,0x6cccb001b2),(612,0x6e8),(640,0x6d4),(316,0x6c),(324,0x6c4),(316,0x6c),(164,0x6bc),(160,0x6e4),(640,0x6b8),(320,0x2e4),(160,0x6b4),(156,0x6b),(644,0x6ac),(640,0x9bc),(640,0x9b8),(640,0x9b4),(316,0x6a),(324,0x69c),(636,0x9b),(644,0x694),(640,0x694),(648,0x691a3),(632,0x9ac),(640,0x9ac),(648,0x9aa69),(620,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x77c),(640,0x778),(640,0x774),(640,0x9e8),(648,0x771db),(632,0x9e4),(648,0x9e1d9),(660,0x769d922dd8),(612,0x9dc),(640,0x9d8),(648,0x9d674),(628,0x75),(644,0x74c),(640,0x74c),(668,0x748cb3c5d1),(612,0x74c),(636,0x74),(324,0x73c),(320,0x738),(640,0x738),(640,0x734),(316,0x73),(324,0x72c),(640,0x9cc),(640,0x72c),(708,0x7255b3c4f0000003bdc8),(572,0x72c),(640,0x71c),(320,0x718),(320,0x9cc),(640,0x9c8),(320,0x9c4),(320,0x70c),(640,0x708),(640,0x704),(636,0x9c),(632,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x7fc),(640,0x7f8),(640,0xa24),(636,0x7f),(640,0xa2),(644,0xa1c),(640,0x7e4),(640,0xa18),(640,0xa14),(636,0xa1),(164,0x2b8),(160,0x88c),(160,0x7d8),(160,0x7d4),(636,0x7d),(644,0xa0c),(640,0x7c8),(640,0x7c4),(640,0xa08),(640,0x7bc),(640,0xa04),(640,0x7b4),(632,10),(656,0x9fdeb),(632,0x7a8),(640,0x7a4),(636,0x7a),(644,0x9f8),(648,0x79de6),(632,0x9f4),(648,0x9f1e4),(632,0x9ec),(640,0x788),(640,0x788),(644,0x785e),(624,0)]),
  (_root_.OMAUnpack.u 0 [(12,0x87c),(640,0xa44),(640,0x87c),(648,0x87a1c),(660,0x8761c3c61b),(612,0x87c),(640,0x868),(320,0x864),(320,0xa44),(640,0x85c),(640,0x858),(640,0x854),(636,0xa4),(644,0xa3c),(640,0x848),(640,0x844),(636,0x84),(644,0x83c),(648,0x83e0e),(632,0x834),(648,0x8360c),(632,0x82c),(640,0xa38),(640,0xa34),(320,0x824),(316,0x82),(640,0xa3),(644,0xa2c),(320,0x818),(320,0xa28),(636,0x81),(644,0x80c),(640,0x808),(640,0x804),(632,8),(636,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xa6c),(668,0xa6a573a63e),(612,0x8f4),(640,0x8f4),(316,0x8f),(324,0x8ec),(640,0x8ec),(320,0x8e8),(320,0x8e4),(640,0xa64),(640,0x8dc),(640,0x8d8),(636,0xa6),(644,0xa5c),(648,0xa5a33),(632,0x8c8),(640,0x8c4),(636,0x8c),(640,0x8c),(652,0x8be2e),(632,0xa44),(636,0x8c),(644,0x8b4),(320,0x8ac),(316,0x8b),(164,0x2a8),(160,0x8ac),(160,0x8a8),(160,0x8a4),(636,0x8a),(644,0x89c),(640,0x898),(640,0xa54),(636,0xa5),(644,0xa4c),(320,0x88c),(320,0x888),(640,0xa48),(636,0x88),(632,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xa9c),(640,0x97c),(320,0x978),(320,0x974),(636,0x97),(644,0x96c),(640,0x968),(640,0xa98),(640,0xa94),(648,0xa9257),(632,0x958),(640,0x954),(636,0x95),(644,0x94c),(640,0x948),(640,0xa8c),(640,0xa88),(640,0x93c),(640,0x938),(640,0x934),(640,0xa84),(640,0x92c),(640,0x928),(636,0xa8),(640,0x92),(644,0x91c),(640,0x918),(640,0xa7c),(636,0x91),(644,0x90c),(640,0xa78),(648,0xa7641),(628,0xa7),(632,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xab8),(640,0x9f8),(640,0x9f4),(640,0xab4),(640,0x9ec),(640,0x9e8),(640,0x9e4),(636,0xab),(644,0x9dc),(640,0x9d8),(640,0xaac),(648,0x9d674),(632,0x9cc),(640,0x9cc),(640,0x9c8),(320,0x9c4),(316,0x9c),(644,0x9bc),(640,0x9b8),(640,0xaa8),(636,0x9b),(644,0x9ac),(640,0x9ac),(648,0x9aa69),(628,0x9a),(644,0x99c),(640,0xaa4),(640,0x994),(636,0x99),(644,0x98c),(640,0x988),(636,0xaa),(640,0x98),(632,0)]),
  (_root_.OMAUnpack.u 0 [(12,0xa7c),(640,0xa78),(640,0xa74),(636,0xa7),(644,0xa6c),(636,0xac),(644,0xa64),(636,0xa6),(644,0xa5c),(640,0xa58),(640,0xa54),(636,0xa5),(644,0xa4c),(640,0xa48),(640,0xa44),(636,0xa4),(644,0xa3c),(640,0xa38),(640,0xa34),(636,0xa3),(644,0xa2c),(640,0xa28),(640,0xa24),(636,0xa2),(644,0xa1c),(640,0xa18),(640,0xa14),(640,0xabc),(640,0xa0c),(640,0xa08),(640,0xa04),(632,10),(636,0)]),
  (_root_.OMAUnpack.u 0 [(8,0xac),(644,0xabc),(640,0xab8),(640,0xab4),(636,0xab),(644,0xaac),(640,0xaa8),(640,0xaa4),(636,0xaa),(644,0xa9c),(640,0xa98),(640,0xa94),(636,0xa9),(644,0xa8c),(640,0xa88),(640,0xa84),(636,0xa8),(632,0)])
]
private def packedEdges (i : ℕ) := ((packedEdgesData[i/32]?.getD 0) >>> (640*(i%32))) % 2^640

private def classIDData : Array ℕ := #[
  0x5525104cc48e4503ce34c2ca2062432071071461440c2040,
  0x55871b61250d69955545549835548e6172d55126135ce58a,
  0x8995617d96155155548928607d955561455245f79d655614,
  0x55961455465555161e51d55f6556145195615527d5614814,
  0x5513595d544b8d565585f65851465855455260d61c6946e3,
  0x65955165555165585549f85f65561465561544d658464799,
  0x6236596196595515cb8d58d555961955155961945e6248d5,
  0x3638d58d95518e355965555160d8e365855465965544d8d9,
  0x6636595554a165165545e8e36598d9659623559619551658,
  0x6558636588d96235596196146136558595595617e38d58d9,
  0x5528e35596588e355956165585f6586586556586148e3655,
  0x5596554596593598e36588d56638d965945965161e8d9561,
  0x65e8e35595598d98d56554595638e36556558636636588e3,
  0x8e35594638d95618e36616558598638d96588e38d9619658,
  0x8e38e35595516595638d94635636588d965e6586588e38e3,
  0x8e36638d98d96518e38e38e38d98d96238e38d5655663658,
  0x8d96585196198e38e36638e38d58d58d95636556638e38e3,
  0x6518d58d58d98e38d95638e36586596148e38e38d9563663,
  0x8d58e38e38d95638e38e38d98e38d98e36638e36638d9559,
  0x6638e38e38e38e38d58d96238e36638d96238e38e38e38e3,
  0x8e38e38d98e38e38e38e38e38e38e38e38e38e38d98e38e3,
  0x238e38e38e38e38e38e38e38e3
]
private def classID (i : ℕ) := ((classIDData[i/32]?.getD 0) >>> (6*(i%32))) % 2^6

private def rawScoreData : Array ℕ := #[
  0x0,
  (_root_.OMAUnpack.u 0 [(3,0),(1,1),(255,0),(1,1),(191,0),(1,1),(639,0),(1,1),(639,0),(1,1),(192,0)]),
  (_root_.OMAUnpack.u 0 [(4,2),(64,2),(63,0),(1,1),(64,4),(64,3),(64,5),(64,4),(64,4),(64,5),(64,3),(64,7),(64,10),(64,3),(64,7),(64,7),(64,7),(64,7),(64,9),(64,7),(64,14),(64,2),(191,0),(1,1),(512,0)]),
  (_root_.OMAUnpack.u 0 [(8,0x15),(64,0x19),(59,0),(1,1),(68,0x14),(64,0x18),(64,0x2a),(64,0x5b),(64,13),(64,0x16),(64,0x26),(64,0x25),(60,4),(68,0x46),(64,0x3e),(64,0xe7),(64,0x69),(128,3),(63,0),(1,1),(64,2),(64,2),(64,2),(64,4),(64,3),(64,5),(64,3),(64,5),(64,4),(63,0),(1,1),(63,0),(1,1),(64,4),(64,7)]),
  (_root_.OMAUnpack.u 0 [(8,0x86),(64,0x174),(64,0x22),(64,0x32),(64,0x76),(64,0x71),(64,0x10b),(64,0x112),(64,0xfc),(64,0x541),(64,0x33e),(123,0),(1,1),(67,0),(1,1),(64,12),(64,5),(64,10),(64,15),(64,12),(64,0x1d),(64,10),(64,0x17),(64,0x1a),(63,0),(1,1),(64,2),(64,13),(64,0x23),(64,3),(64,6),(64,4),(64,9),(64,8)]),
  (_root_.OMAUnpack.u 0 [(12,0x109),(64,0x30c),(64,0x306),(64,0x2d1),(60,0x136),(68,0xdc7),(128,0x2d),(63,0),(1,1),(64,0x24),(64,9),(64,0x1b),(64,0x24),(64,0x1d),(64,0x5c),(64,0x15),(64,0x3e),(64,0x54),(63,0),(1,1),(64,3),(64,0x1b),(64,0x62),(64,4),(64,12),(64,9),(59,0),(1,1),(68,15),(64,0x36),(64,0x51),(64,0x28),(64,0x31),(64,0x57)]),
  (_root_.OMAUnpack.u 0 [(16,0x2a6c),(124,6),(67,0),(1,1),(60,5),(68,14),(64,0x38),(64,0x46),(64,0x38),(64,0xdc),(64,0x24),(64,0x82),(64,0xc8),(63,0),(1,1),(64,4),(64,0x2e),(64,0xd2),(64,5),(64,0x14),(59,0),(1,1),(68,0x19),(64,0x18),(64,0x6e),(64,0xc4),(60,5),(64,6),(64,14),(64,0x14),(68,0x428),(64,0x46),(64,0x5f),(64,0x118)]),
  0x1400000000000000640000000000000078000000000000005f00000000000001bd000000000000003700000000000000eb000000000000019000000000000000010000000000000005000000000000004600000000000001810000000000000006000000000000001e00000000000000190000000000000024000000000000002300000000000000c30000000000000190000000000000008c00000000000000a500000000000001db000000000000028500000000000009ab000000000000007d00000000000000a100000000000002350000000000000212000000000000073a000000000000070700000000000006910000000000003702,
  (_root_.OMAUnpack.u 0 [(8,0x4e),(64,0x181),(64,0x2ca),(63,0),(1,1),(64,6),(64,0x63),(64,0x27d),(64,7),(64,0x2a),(64,0x24),(64,0x31),(60,3),(68,0x13b),(64,0x2d9),(60,14),(68,0x104),(64,0x378),(64,0x48a),(64,0x13a1),(64,0xcb),(64,0xfc),(64,0x3fe),(64,0x3b8),(64,0xeee),(64,0xe54),(64,0xd5f),(64,0x83a3),(64,0x6af3),(128,0xaf),(63,0),(1,1),(64,0x96)]),
  0x8500000000000003d40000000000000008000000000000003800000000000000310000000000000040000000000000003f00000000000001dc00000000000004c90000000000000150000000000000018100000000000005ef000000000000078c000000000000242d0000000000000134000000000000017400000000000006ac000000000000062e0000000000001bf20000000000001a9400000000000018b80000000000011719000000000000eb1400000000000000000000000000000120000000000000000100000000000000fc000000000000001b00000000000000a200000000000000bd00000000000000940000000000000325,
  0x51000000000000005000000000000002ac000000000000079000000000000001e0000000000000022000000000000009800000000000000bd00000000000003e0000000000000001bc000000000000020d0000000000000a8000000000000009ae00000000000030900000000000002de40000000000002a7e0000000000021c88000000000001d365000000000000000000000000000001b900000000000000010000000000000188000000000000002300000000000000f5000000000000011800000000000000d900000000000005400000000000000069000000000000024c000000000000049800000000000000010000000000000007,
  0x28000000000000000010000000000000240000000000000002c0000000000000160000000000000018c000000000000013000000000000008400000000000000088000000000000035400000000000007200000000000000001000000000000000800000000000000ac0000000000000594000000000000000900000000000000480000000000000040
]
private def rawScore (i : ℕ) := ((rawScoreData[i/32]?.getD 0) >>> (64*(i%32))) % 2^64

private def score (h i : ℕ) := rawScore (h*37+classID i)

private def edgeID (i y : ℕ) := ((packedEdges i) >>> (10*y)) % 1024
private def edge (i : Fin 689) (y : Label) : Fin 689 := Fin.ofNat 689 (edgeID i.val y.toNat)
private def node (i : Fin 689) := (elems i.val).toFinset

private def blob : List ℕ → ℕ := List.foldr (· ||| ·) 0
private theorem blob_testBit (l : List ℕ) (i : ℕ) :
    (blob l).testBit i = true ↔ ∃ x ∈ l, x.testBit i = true := by
  induction l with
  | nil => simp [blob]
  | cons x xs ih => change (x ||| blob xs).testBit i = true ↔ _
                    ; rw [Nat.testBit_or,Bool.or_eq_true,ih]; simp

private theorem upto {m : ℕ} (P : ℕ → Bool) (h : (List.range m).all P = true) {i : ℕ} (hi : i < m) :
    P i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

private def repData : Array ℕ := #[
  0x118451103d0f0370d82508c2107c1d06c1905c160541404c12044100340b020060140400c0200400,
  0xa22005314450
]
private def rep (i : ℕ) := ((repData[i/32]?.getD 0) >>> (10*(i%32))) % 2^10

private def signatureData : Array ℕ := #[
  (_root_.OMAUnpack.u 0 [(16,0x8002),(92,0x8000001000004),(124,0x3a),(52,4),(92,0x810000100000008),(116,0x3a),(164,0x40800000081000018100040800004),(96,0x35),(112,0x1000008200001),(148,0x3a),(136,0x1020008200001810004),(124,0x36),(136,0x1000408300001010004),(36,8),(104,0x350002),(244,0x3f),(92,0x81),(168,0x3e),(116,0x82020018),(144,0x39),(136,0x8304042000008),(140,0x330002),(100,8),(144,0x3e),(120,0x810000081),(140,0x3c),(92,0x82),(36,2),(148,0x3c0002),(120,0x1000004),(124,0x3c),(144,0x800000100000008),(116,0x3c),(148,0x8000001810004081),(156,0x3800000010004),(112,0x800000100000400002),(104,0x37),(164,0x81000010100040000004),(96,0x39),(172,0x8100001800004080000008),(96,0x3801),(44,4),(124,0x82000010202000800000001),(84,0x34),(184,0x8202002000008080000408002),(76,0x32),(220,0x830404281020c080000808002040010004),(40,0x27),(120,0x810000102),(80,8),(76,0x390002),(120,0x1800008),(67,0),(1,1),(56,0x39),(164,0x81000018200080000004),(48,0x102),(92,0x3400000008002),(92,0x8000001810008),(84,0x10004),(84,0x3500000408102),(120,0x81000018300080000004),(96,0x10204080000002d),(164,0x20408000000810000201000c0800008),(96,0x10200001000002d),(136,0x1020408300001830008),(124,0x8000000010004000020002d),(260,0x8304043020414102021010204080020408102000400e),(260,0x8204081020404032),(260,0x40)]),
  0x10000000000000000000810000102000008000000000000000000000000000380002000000000000000000000000000000000000000000000000000000000003f000004000000000000000820000082020000000000000000000000000000000380000000800000000000008000000800000000000000000000000000000000003d0000000810000000000008100000810000000000000000000000000000000003a
]
private def signature (i : ℕ) := ((signatureData[i/32]?.getD 0) >>> (260*(i%32))) % 2^260

private def classSucc (i : ℕ) := (List.range 64).map fun y => classID (edgeID i y % 689)

private theorem scoreAux : (List.range 37).all (fun c => rep c < 689 && classID (rep c) == c) = true := by decide +kernel
private theorem classBound : (List.range 689).all (fun i => classID i < 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem fanCheck :
    (List.range 256).all (fun s => (List.range 256).all (fun t =>
      (fan s).testBit t == admissible (BitVec.ofNat 8 s) (BitVec.ofNat 8 t))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem labCheck :
    (List.range 64).all (fun y => (List.range 256).all (fun t =>
      (labelBits y).testBit t == (med (BitVec.ofNat 8 t) == BitVec.ofNat 6 y))) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem nodeCheck :
    (List.range 689).all (fun i => nodeBits i == blob ((elems i).map fun s => 2^s.toNat)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem reachCheck :
    (List.range 689).all (fun i => reach i == blob ((elems i).map fun s => fan s.toNat)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem edgeCheck :
    (List.range 689).all (fun i => (List.range 64).all fun y =>
      (reach i &&& labelBits y) == nodeBits ((edgeID i y) % 689)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem acceptCheck :
    (List.range 689).all (fun i => score 0 i == ((nodeBits i).testBit 255).toNat) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem diffCheck :
    (List.range 689).all (fun i => score 9 i + 21*score 7 i + 35*score 5 i + 7*score 3 i ==
      7*score 8 i + 35*score 6 i + 21*score 4 i + score 2 i) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem histCheck : (List.range 689).all (fun i =>
    ((classSucc i).map (128^·)).sum == signature (classID i)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem reprCheck : (List.range 9).all (fun h => (List.range 37).all fun c =>
    rawScore ((h+1)*37+c) == ((classSucc (rep c)).map (fun k => rawScore (h*37+k))).sum) = true := by decide +kernel

private theorem scoreStep {h i : ℕ} (hh : h < 9) (hi : i < 689) :
    score (h+1) i = ((List.range 64).map fun y => score h (edgeID i y % 689)).sum := by
  let c := classID i
  have hc : c < 37 := of_decide_eq_true (upto _ classBound hi)
  have aux := upto _ scoreAux hc
  simp only [Bool.and_eq_true] at aux
  have hr : rep c < 689 := of_decide_eq_true aux.1
  have eq : classID (rep c) = c := beq_iff_eq.mp aux.2
  have same : ((classSucc i).map (128^·)).sum = ((classSucc (rep c)).map (128^·)).sum := by
    rw [beq_iff_eq.mp (upto _ histCheck hi),beq_iff_eq.mp (upto _ histCheck hr),eq]
  have perm : (classSucc i).Perm (classSucc (rep c)) := by
    apply List.perm_iff_count.mpr
    intro k
    rw [← SlidingMedianDigits.packed_digit (classSucc i) (B := 128) (by simp [classSucc]) k,
      ← SlidingMedianDigits.packed_digit (classSucc (rep c)) (B := 128) (by simp [classSucc]) k,same]
  have g := beq_iff_eq.mp (upto _ (upto _ reprCheck hh) hc)
  have x := (perm.map (fun k => rawScore (h*37+k))).sum_eq
  change rawScore ((h+1)*37+c) = _
  rw [g,← x]
  simp only [classSucc,List.map_map,Function.comp_def,score]

private theorem fan_good (s t : Mask) : (fan s.toNat).testBit t.toNat = admissible s t := by
  have h := upto _ (upto _ fanCheck s.toFin.isLt) t.toFin.isLt
  simpa using h

private theorem label_good (y : Label) (t : Mask) :
    (labelBits y.toNat).testBit t.toNat = true ↔ med t = y := by
  have h := upto _ (upto _ labCheck y.toFin.isLt) t.toFin.isLt
  simpa using congrArg (fun b => b = true) (beq_iff_eq.mp h)

private theorem node_good (i : Fin 689) (t : Mask) :
    (nodeBits i.val).testBit t.toNat = true ↔ t ∈ node i := by
  rw [beq_iff_eq.mp (upto _ nodeCheck i.isLt),blob_testBit]
  simp [node,Nat.testBit_two_pow,BitVec.toNat_inj]

private theorem reach_good (i : Fin 689) (t : Mask) :
    (reach i.val).testBit t.toNat = true ↔ ∃ s ∈ node i, admissible s t = true := by
  rw [beq_iff_eq.mp (upto _ reachCheck i.isLt),blob_testBit]
  simp [node,fan_good]

private theorem edge_good (i : Fin 689) (y : Label) : advance (node i) y = node (edge i y) := by
  ext t
  have hx := beq_iff_eq.mp (upto _ (upto _ edgeCheck i.isLt) y.toFin.isLt)
  change reach i.val &&& labelBits y.toNat = nodeBits ((edgeID i.val y.toNat)%689) at hx
  rw [← node_good]
  change _ ↔ (nodeBits ((edgeID i.val y.toNat)%689)).testBit t.toNat = true
  rw [← hx,Nat.testBit_and,Bool.and_eq_true,reach_good,label_good]
  simp only [advance,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

private theorem label_sum (f : ℕ → ℕ) :
    ∑ y : Label, f y.toNat = ((List.range 64).map f).sum := by
  calc
    _ = ∑ j : Fin 64, f j.val :=
      Fintype.sum_equiv (BitVec.equivFin (m := 6)).toEquiv (fun y => f y.toNat) (fun j => f j.val) (fun _ => rfl)
    _ = ∑ j ∈ Finset.range 64, f j := Fin.sum_univ_eq_sum_range _ _
    _ = _ := by simpa only [List.toFinset_range] using (List.sum_toFinset f (List.nodup_range (n := 64)))





private theorem score_good (h : ℕ) (hh : h ≤ 9) (i : Fin 689) :
    ways h (node i) = score h i.val := by
  induction h generalizing i with
  | zero =>
    rw [ways,beq_iff_eq.mp (upto _ acceptCheck i.isLt)]
    have H := node_good i 255
    change (nodeBits i.val).testBit 255 = true ↔ _ at H
    rcases Bool.eq_false_or_eq_true ((nodeBits i.val).testBit 255) with e|e <;> simp_all
  | succ h ih =>
    rw [ways,scoreStep (show h < 9 by omega) i.isLt]
    simp_rw [edge_good,ih (by omega)]
    exact label_sum (fun y => score h ((edgeID i.val y)%689))

private theorem succ_at (k n : ℕ) (i : Fin 689) :
    ways (k.succ+n) (node i) = ∑ y : Label, ways (k+n) (node (edge i y)) := by
  rw [Nat.succ_add,ways]; simp_rw [edge_good]

private theorem diff_induct (k : ℕ) (i : Fin 689) :
    ways (k+9) (node i) + 21*ways (k+7) (node i) + 35*ways (k+5) (node i) + 7*ways (k+3) (node i) =
      7*ways (k+8) (node i) + 35*ways (k+6) (node i) + 21*ways (k+4) (node i) + ways (k+2) (node i) := by
  induction k generalizing i with
  | zero =>
    simpa only [Nat.zero_add,score_good _ (by decide : 9 ≤ 9),score_good _ (by decide : 8 ≤ 9),
      score_good _ (by decide : 7 ≤ 9),score_good _ (by decide : 6 ≤ 9),
      score_good _ (by decide : 5 ≤ 9),score_good _ (by decide : 4 ≤ 9),
      score_good _ (by decide : 3 ≤ 9),score_good _ (by decide : 2 ≤ 9)] using
      beq_iff_eq.mp (upto _ diffCheck i.isLt)
  | succ k ih =>
    have Z := Finset.sum_congr (s₁ := (Finset.univ : Finset Label)) rfl (fun y _ => ih (edge i y))
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at Z
    simp only [succ_at]; exact Z

theorem med_initial :
    ways 1 {0} = 0 ∧ ways 2 {0} = 2 ∧ ways 3 {0} = 105 ∧ ways 4 {0} = 830 ∧
    ways 5 {0} = 3527 ∧ ways 6 {0} = 10860 ∧ ways 7 {0} = 27379 ∧ ways 8 {0} = 60180 := by
  have start : node 1 = {0} := by decide +kernel
  rw [← start]
  simp only [score_good _ (by decide : 1 ≤ 9),score_good _ (by decide : 2 ≤ 9),
    score_good _ (by decide : 3 ≤ 9),score_good _ (by decide : 4 ≤ 9),
    score_good _ (by decide : 5 ≤ 9),score_good _ (by decide : 6 ≤ 9),
    score_good _ (by decide : 7 ≤ 9),score_good _ (by decide : 8 ≤ 9)]
  decide +kernel

theorem med_recur (k : ℕ) :
    ways (k+9) {0} + 21*ways (k+7) {0} + 35*ways (k+5) {0} + 7*ways (k+3) {0} =
      7*ways (k+8) {0} + 35*ways (k+6) {0} + 21*ways (k+4) {0} + ways (k+2) {0} := by
  have start : node 1 = {0} := by decide +kernel
  simpa only [start] using diff_induct k 1

end SlidingMedian

namespace MedianFormulas
open OMA.S_oeis_a229016 PowerSeries

def P (n : ℚ) := (11/90:ℚ)*n^6 + (11/5:ℚ)*n^5 + (167/36:ℚ)*n^4 -
  (43/6:ℚ)*n^3 + (583/180:ℚ)*n^2 - (61/30:ℚ)*n + 1

def Rec (f : ℕ → ℕ) : Prop := ∀ k : ℕ, (f (k+8) : ℤ) =
  7*f (k+7) - 21*f (k+6) + 35*f (k+5) - 35*f (k+4) + 21*f (k+3) - 7*f (k+2) + f (k+1)

theorem source_of_rec
    (h0 : a 0 = 0) (h1 : a 1 = 2) (h2 : a 2 = 105) (h3 : a 3 = 830)
    (h4 : a 4 = 3527) (h5 : a 5 = 10860) (h6 : a 6 = 27379) (h7 : a 7 = 60180)
    (r : Rec a) : type_of% @OMA.S_oeis_a229016.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      change (a n : ℚ) = P n
      by_cases small : n ≤ 7
      · interval_cases n <;> norm_num [P,h0,h1,h2,h3,h4,h5,h6,h7]
      obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8, by omega⟩
      have er : (a (k+8) : ℚ) = 7*a (k+7) - 21*a (k+6) + 35*a (k+5) - 35*a (k+4)
        + 21*a (k+3) - 7*a (k+2) + a (k+1) := by exact_mod_cast r k
      rw [er]
      change ∀ m < k+8, 1 ≤ m → (a m : ℚ) = P m at ih
      rw [ih (k+7) (by omega) (by omega), ih (k+6) (by omega) (by omega),
          ih (k+5) (by omega) (by omega), ih (k+4) (by omega) (by omega),
          ih (k+3) (by omega) (by omega), ih (k+2) (by omega) (by omega),
          ih (k+1) (by omega) (by omega)]
      push_cast
      unfold P
      ring
  · let F : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
    change (1-X)^7 * F = _
    have lhs : (1-X)^7*F = F - C (7:ℤ)*(F*X^1) + C (21:ℤ)*(F*X^2)
        - C (35:ℤ)*(F*X^3) + C (35:ℤ)*(F*X^4) - C (21:ℤ)*(F*X^5)
        + C (7:ℤ)*(F*X^6) - F*X^7 := by norm_num; ring
    have rhs : (X : PowerSeries ℤ) * (2+91*X+137*X^2-148*X^3-4*X^4+9*X^5+X^6) =
        C (2:ℤ)*X^1 + C (91:ℤ)*X^2 + C (137:ℤ)*X^3 - C (148:ℤ)*X^4
        - C (4:ℤ)*X^5 + C (9:ℤ)*X^6 + C (1:ℤ)*X^7 := by norm_num; ring
    rw [lhs,rhs]
    ext n
    simp only [map_sub,map_add]
    simp only [coeff_C_mul_X_pow]
    simp only [coeff_C_mul,coeff_mul_X_pow', F, coeff_mk]
    by_cases hn : n ≤ 7
    · interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7]
    obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8,by omega⟩
    simp
    linarith [r k]
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k+8 := ⟨n-8,by omega⟩
    simpa using r k

end MedianFormulas

namespace MedianFormulas
open OMA.S_oeis_a229016 SlidingMedian

theorem solution_of_count
    (hc : ∀ n, a n = ways (n+1) {0})
    (hi : ways 1 {0} = 0 ∧ ways 2 {0} = 2 ∧ ways 3 {0} = 105 ∧ ways 4 {0} = 830 ∧
      ways 5 {0} = 3527 ∧ ways 6 {0} = 10860 ∧ ways 7 {0} = 27379 ∧ ways 8 {0} = 60180)
    (hr : ∀ k, ways (k+9) {0} + 21*ways (k+7) {0} + 35*ways (k+5) {0} + 7*ways (k+3) {0} =
      7*ways (k+8) {0} + 35*ways (k+6) {0} + 21*ways (k+4) {0} + ways (k+2) {0}) :
    type_of% @OMA.S_oeis_a229016.main := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hi
  apply source_of_rec ((hc 0).trans h0) ((hc 1).trans h1) ((hc 2).trans h2)
      ((hc 3).trans h3) ((hc 4).trans h4) ((hc 5).trans h5) ((hc 6).trans h6) ((hc 7).trans h7)
  intro k
  simp only [hc]
  have t := congrArg (Nat.cast : ℕ → ℤ) (hr k)
  push_cast at t
  change (ways (k+9) {0#8} : ℤ) = 7*ways (k+8) {0#8} - 21*ways (k+7) {0#8}
    + 35*ways (k+6) {0#8} - 35*ways (k+5) {0#8} + 21*ways (k+4) {0#8}
    - 7*ways (k+3) {0#8} + ways (k+2) {0#8}
  linarith only [t]
end MedianFormulas

theorem OMA.solution : type_of% @OMA.S_oeis_a229016.main :=
  MedianFormulas.solution_of_count SlidingMedian.source_ways SlidingMedian.med_initial SlidingMedian.med_recur
