import OMAReductions.R_GoldbachConjecture_goldbach_R3_H1_R2
import Mathlib

/-!
# A lower bound for the von Mangoldt convolution through 100000000

There are 49975000 even inputs in the required interval. Split them into
three classes modulo 6, then partition each class into 60 consecutive
intervals. Each interval uses one to four products of natural numbers.

In a product, the left primes are of the form a+6j for 0 ≤ j < H and
the right primes are c+6j for 0 ≤ j < 2H. Here H is a power of two.
The masks come from an Eratosthenes sieve using all primes from 5 to
9973. A binary digit expansion puts the prime indicators into base 4H.
Every coefficient of the product is at most H, so there are no carries.
The spare high bit in each digit checks a uniform lower bound on many
coefficients simultaneously. The relevant indices begin at H−1.

For each product, use the endpoint logarithms as lower bounds for the
weights. The selected left windows are disjoint and strictly below n/2.
Reflection doubles their contribution to the full sum. The omitted terms
are nonnegative. All 338 claimed lower counts are checked by the kernel.

The packed convolution and binary digit expansion adapt Genbox's #39542.
The window sieve adapts DavidHallgren's #32500, following caa1982's
#12751 and Neal Patel. The leading-bit estimate is adapted from #261781.
The source links and licence are preserved below.
-/

namespace GoldbachConv
open Finset

/- Packed convolution, simultaneous digit comparisons, and binary digit
spreading adapted from @Genbox, Left to Solve #39542. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a085264.R1.H3.lean#L7-L91 (via LTS Wiki)
def pack (base count : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range count, f i * base^i

theorem pack_succ (base count : ℕ) (f : ℕ → ℕ) :
    pack base (count+1) f = f 0 + base * pack base count (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', add_comm, Finset.mul_sum]
  simp only [pow_zero, mul_one, add_right_inj]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

theorem digit_pack {base count i : ℕ} (f : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ j < count, f j < base) (hi : i < count) :
    pack base count f / base^i % base = f i := by
  induction count generalizing f i with
  | zero => omega
  | succ count ih =>
    rw [pack_succ]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (bound 0 (by omega))
    | succ i =>
      have hzero : f 0 / base = 0 := Nat.div_eq_of_lt (bound 0 (by omega))
      rw [pow_succ' base i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ positive,
        hzero, Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => bound (j+1) (by omega)) (by omega)

def convolution (m n : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range m, ∑ j ∈ range n, if k = i+j then f i*g j else 0

theorem pack_mul (base m n : ℕ) (f g : ℕ → ℕ) :
    pack base m f * pack base n g = pack base (m+n) (convolution m n f g) := by
  unfold pack convolution
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    ∑ i ∈ range m, ∑ j ∈ range n, (f i*base^i)*(g j*base^j) =
        ∑ i ∈ range m, ∑ j ∈ range n, ∑ k ∈ range (m+n),
          (if k=i+j then f i*g j else 0)*base^k := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have ht : i+j ∈ range (m+n) := by
        have := mem_range.mp hi
        have := mem_range.mp hj
        rw [mem_range]
        omega
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos ht, pow_add]
      ring
    _ = ∑ i ∈ range m, ∑ k ∈ range (m+n), ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k ∈ range (m+n), ∑ i ∈ range m, ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := Finset.sum_comm
    _ = ∑ k ∈ range (m+n),
        (∑ i ∈ range m, ∑ j ∈ range n, if k=i+j then f i*g j else 0)*base^k := by
      simp_rw [Finset.sum_mul]

theorem digit_mul {base m n k : ℕ} (f g : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ j < m+n, convolution m n f g j < base) (hi : k < m+n) :
    pack base m f * pack base n g / base^k % base = convolution m n f g k := by
  rw [pack_mul]
  exact digit_pack _ positive bound hi

theorem convolution_right (m n k : ℕ) (f g : ℕ → ℕ) :
    convolution m n f g k =
      ∑ j ∈ range n, if j ≤ k ∧ k - j < m then f (k-j)*g j else 0 := by
  unfold convolution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ≤ k
  · have eq (i : ℕ) : k = i+j ↔ i = k-j := by omega
    simp_rw [eq]
    simp only [Finset.sum_ite_eq', Finset.mem_range, hj, true_and]
  · have ne (i : ℕ) : ¬ k = i+j := by omega
    simp [hj, ne]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a085264.R1.H3.lean#L259-L362 (via LTS Wiki)
theorem pack_add (base count : ℕ) (f g : ℕ → ℕ) :
    pack base count f + pack base count g = pack base count (fun i => f i + g i) := by
  simp only [pack, Nat.add_mul, Finset.sum_add_distrib]

theorem pack_const (base count c : ℕ) (large : 2 ≤ base) :
    pack base count (fun _ => c) = c * ((base^count-1)/(base-1)) := by
  simp only [pack, ← Finset.mul_sum, Nat.geomSum_eq large]

theorem pack_lt_pow {base count : ℕ} (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < base) :
    pack base count f < base^count := by
  induction count generalizing f with
  | zero => simp [pack]
  | succ count ih =>
    rw [pack_succ]
    let rest := pack base count (fun i => f (i+1))
    have tail : rest < base^count := ih _ (fun i hi => bound _ (by omega))
    have head : f 0 < base := bound 0 (by omega)
    change f 0 + base * rest < base^(count+1)
    calc
      _ < base + base*rest := Nat.add_lt_add_right head _
      _ = base*(rest+1) := by ring
      _ ≤ base*base^count := Nat.mul_le_mul_left _ (by omega)
      _ = base^(count+1) := (pow_succ' base count).symm

theorem pack_bit_in_lane (width count : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) {i bit : ℕ} (hi : i < count) (hb : bit < width) :
    (pack (2^width) count f).testBit (width*i+bit) = (f i).testBit bit := by
  let word := pack (2^width) count f
  calc
    word.testBit (width*i+bit) = (word / 2^(width*i)).testBit bit := by
      simpa only [Nat.add_comm] using (Nat.testBit_div_two_pow (n := width*i) word bit).symm
    _ = ((word / (2^width)^i)%2^width).testBit bit := by
      rw [Nat.pow_mul, Nat.testBit_mod_two_pow]
      simp [hb]
    _ = (f i).testBit bit := by
      rw [show word / (2^width)^i % 2^width = f i from digit_pack f (by positivity) bound hi]

theorem pack_testBit (width count : ℕ) (f : ℕ → ℕ)
    (widthPos : 0 < width) (bound : ∀ i < count, f i < 2^width) (j : ℕ) :
    (pack (2^width) count f).testBit j =
      if j/width<count then (f (j/width)).testBit (j%width) else false := by
  have address : width*(j/width)+j%width = j := by
    simpa [Nat.add_comm] using Nat.mod_add_div j width
  by_cases inside : j/width < count
  · rw [if_pos inside]
    calc
      _ = (pack (2^width) count f).testBit (width*(j/width)+j%width) :=
        congrArg (fun b => (pack (2^width) count f).testBit b) address.symm
      _ = _ := pack_bit_in_lane width count f bound inside (Nat.mod_lt _ widthPos)
  · rw [if_neg inside]
    have pos : width*count ≤ j := (Nat.mul_le_mul_left width (Nat.le_of_not_gt inside)).trans
      (by omega)
    apply Nat.testBit_lt_two_pow
    calc
      pack (2^width) count f < (2^width)^count := pack_lt_pow _ bound
      _ = 2^(width*count) := Nat.pow_mul 2 width count |>.symm
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pos

def repeated (width count c : ℕ) : ℕ :=
  c * ((2^((width+1)*count)-1)/(2^(width+1)-1))

theorem repeated_eq_pack (width count c : ℕ) :
    repeated width count c = pack (2^(width+1)) count (fun _ => c) := by
  unfold repeated
  rw [pack_const, Nat.pow_mul]
  exact Nat.one_lt_two_pow (by omega)

def thresholdBits (word padding guards : ℕ) : ℕ :=
  (word+padding) &&& guards

theorem thresholdBits_eq_of_padded (width count level : ℕ) (f : ℕ → ℕ)
    (padded : ∀ i < count, f i + (2^width-level) < 2^(width+1)) (levelBound : level ≤ 2^width) :
    thresholdBits (pack (2^(width+1)) count f)
      (repeated width count (2^width-level)) (repeated width count (2^width)) =
        pack (2^(width+1)) count (fun i => if level ≤ f i then 2^width else 0) := by
  have highSmall : 2^width < 2^(width+1) := by
    have p : 0 < 2^width := by positivity
    rw [pow_succ]
    omega
  have indicators (i : ℕ) (_ : i < count) :
      (if level≤f i then 2^width else 0) < 2^(width+1) := by
    split <;> omega
  rw [thresholdBits, repeated_eq_pack, repeated_eq_pack, pack_add]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,
    pack_testBit _ _ _ (by omega) padded j,
    pack_testBit _ _ _ (by omega) (fun _ _ => highSmall) j,
    pack_testBit _ _ _ (by omega) indicators j]
  by_cases inside : j/(width+1) < count
  · simp only [if_pos inside]
    by_cases high : j%(width+1) = width
    · rw [high, Nat.testBit_two_pow_self, Bool.and_true]
      by_cases marked : level ≤ f (j/(width+1))
      · rw [if_pos marked, Nat.testBit_two_pow_self]
        exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (padded _ inside)
      · rw [if_neg marked, Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow (by omega)
    · have hg : (2^width).testBit (j%(width+1)) = false :=
        Nat.testBit_two_pow_of_ne (Ne.symm high)
      by_cases marked : level ≤ f (j/(width+1)) <;> simp [hg,marked]
  · simp [inside]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a085264.R1.H3.lean#L415-L483 (via LTS Wiki)
theorem pack_append (base a b : ℕ) (f : ℕ → ℕ) :
    pack base (a+b) f = pack base a f + base^a*pack base b (fun i => f (a+i)) := by
  unfold pack
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ring

theorem pack_slice {base count offset width : ℕ} (f : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ i < count, f i < base) (within : offset+width ≤ count) :
    pack base count f / base^offset % base^width =
      pack base width (fun i => f (offset+i)) := by
  let tail := pack base (count-offset) (fun i => f (offset+i))
  have decomp : pack base count f = pack base offset f + base^offset*tail := by
    rw [← pack_append, Nat.add_sub_of_le (by omega)]
  have first : pack base offset f < base^offset := pack_lt_pow f (fun i hi => bound i (by omega))
  have quote : pack base count f / base^offset = tail := by
    rw [decomp, Nat.add_mul_div_left _ _ (pow_pos positive _), Nat.div_eq_of_lt first, zero_add]
  rw [quote]
  let slice := pack base width (fun i => f (offset+i))
  have sliceSmall : slice < base^width := pack_lt_pow _ (fun i hi => bound _ (by omega))
  have tailSplit : tail = slice + base^width*pack base (count-offset-width) (fun i => f (offset+(width+i))) := by
    dsimp only [tail,slice]
    rw [← pack_append, Nat.add_sub_of_le (by omega)]
  rw [tailSplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sliceSmall]

theorem threshold_full_iff_of_padded (width count level : ℕ) (f : ℕ → ℕ)
    (padded : ∀ i < count, f i + (2^width-level) < 2^(width+1)) (levelBound : level ≤ 2^width) :
    thresholdBits (pack (2^(width+1)) count f)
      (repeated width count (2^width-level)) (repeated width count (2^width)) =
        repeated width count (2^width) ↔
      ∀ i < count, level ≤ f i := by
  rw [thresholdBits_eq_of_padded _ _ _ _ padded levelBound, repeated_eq_pack]
  constructor
  · intro checked i hi
    have h := congrArg (fun n : ℕ => n / (2^(width+1))^i % 2^(width+1)) checked
    have positive : 0 < (2:ℕ)^(width+1) := by positivity
    have highSmall : 2^width < 2^(width+1) := by
      have p : 0 < 2^width := by positivity
      rw [pow_succ]
      omega
    have checkSmall (j : ℕ) (_ : j < count) :
        (if level ≤ f j then 2^width else 0) < 2^(width+1) := by
      split <;> omega
    rw [digit_pack _ positive checkSmall hi,
      digit_pack (fun _ => 2^width) positive (fun _ _ => highSmall) hi] at h
    by_contra bad
    rw [if_neg bad] at h
    exact (pow_ne_zero width (by decide : (2:ℕ) ≠ 0)) h.symm
  · intro h
    unfold pack
    apply Finset.sum_congr rfl
    intro i hi
    simp only [if_pos (h i (Finset.mem_range.mp hi))]

theorem threshold_full_iff (width count level : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) (levelBound : level ≤ 2^width) :
    thresholdBits (pack (2^(width+1)) count f)
      (repeated width count (2^width-level)) (repeated width count (2^width)) =
        repeated width count (2^width) ↔
      ∀ i < count, level ≤ f i := by
  apply threshold_full_iff_of_padded width count level f _ levelBound
  intro i hi
  have := bound i hi
  rw [pow_succ]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a085264.R1.H3.lean#L1240-L1383 (via LTS Wiki)
private theorem pack_bitwise (width count : ℕ) (op : Bool → Bool → Bool)
    (opZero : op false false = false) (f g : ℕ → ℕ) (positive : 0 < width)
    (hf : ∀ i < count, f i < 2^width) (hg : ∀ i < count, g i < 2^width) :
    Nat.bitwise op (pack (2^width) count f) (pack (2^width) count g) =
      pack (2^width) count (fun i => Nat.bitwise op (f i) (g i)) := by
  have hfg : ∀ i < count, Nat.bitwise op (f i) (g i) < 2^width :=
    fun i hi => Nat.bitwise_lt_two_pow (hf i hi) (hg i hi)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_bitwise opZero, pack_testBit _ _ _ positive hf,
    pack_testBit _ _ _ positive hg, pack_testBit _ _ _ positive hfg]
  by_cases h : j/width < count
  · simp [h,Nat.testBit_bitwise opZero]
  · simp [h,opZero]

private theorem pack_and (width count : ℕ) (f g : ℕ → ℕ) (positive : 0 < width)
    (hf : ∀ i < count, f i < 2^width) (hg : ∀ i < count, g i < 2^width) :
    (pack (2^width) count f) &&& (pack (2^width) count g) =
      pack (2^width) count (fun i => f i &&& g i) :=
  pack_bitwise width count Bool.and rfl f g positive hf hg

private theorem pack_or (width count : ℕ) (f g : ℕ → ℕ) (positive : 0 < width)
    (hf : ∀ i < count, f i < 2^width) (hg : ∀ i < count, g i < 2^width) :
    (pack (2^width) count f) ||| (pack (2^width) count g) =
      pack (2^width) count (fun i => f i ||| g i) :=
  pack_bitwise width count Bool.or rfl f g positive hf hg

theorem pack_shiftLeft (base count shift : ℕ) (f : ℕ → ℕ) :
    (pack base count f) <<< shift = pack base count (fun i => f i <<< shift) := by
  simp only [pack,Nat.shiftLeft_eq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem shifted_lt {x old shift cap : ℕ} (hx : x < 2^old) (hcap : old+shift ≤ cap) :
    x <<< shift < 2^cap := by
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2^old*2^shift := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2^(old+shift) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hcap

private theorem high_half {x block : ℕ} (bound : x < 2^(2*block)) :
    x &&& ((2^block-1) <<< block) = (x >>> block) <<< block := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases hb : block ≤ j
  · simp only [hb,decide_true,Bool.true_and,show block+(j-block)=j by omega]
    by_cases hj : j-block < block
    · simp [hj]
    · have hx : x < 2^j := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
      simp [Nat.testBit_lt_two_pow hx]
  · simp [hb]

/-- Regroup the low and high halves of each radix digit as consecutive digits. -/
theorem pack_pairs (base count : ℕ) (low high : ℕ → ℕ) :
    pack (base^2) count (fun i => low i + base*high i) =
      pack base (2*count) (fun i => if i%2=0 then low (i/2) else high (i/2)) := by
  induction count generalizing low high with
  | zero => simp [pack]
  | succ count ih =>
    let pair := fun i : ℕ => if i%2=0 then low (i/2) else high (i/2)
    have hzero : pair 0 = low 0 := by simp [pair]
    have hone : pair (0+1) = high 0 := by simp [pair]
    have shift : (fun i => pair (i+1+1)) =
        (fun i => if i%2=0 then low (i/2+1) else high (i/2+1)) := by
      funext i
      simp only [pair, show (i+1+1)%2=i%2 by omega, show (i+1+1)/2=i/2+1 by omega]
    change pack (base^2) (count+1) (fun i => low i + base*high i) = pack base (2*(count+1)) pair
    rw [show 2*(count+1)=(2*count+1)+1 by omega,
      pack_succ (base^2) count, pack_succ base (2*count+1), pack_succ base (2*count),
      hzero, hone, shift, ← ih (fun i => low (i+1)) (fun i => high (i+1))]
    ring

/-- Expand each pair of adjacent blocks to two separate radix positions. -/
theorem spreadStep_eq_of_mask {lane block groups guard : ℕ} (f : ℕ → ℕ)
    (hlane : 0<lane) (hblock : 0<block) (hf : ∀ i < groups, f i < 2^(2*block))
    (hguard : guard = pack (2^(lane*(2*block))) groups (fun _ => 2^block-1)) :
    let word := pack (2^(lane*(2*block))) groups f
    (word &&& guard) ||| ((word &&& (guard <<< block)) <<< ((lane-1)*block)) =
      pack (2^(lane*block)) (2*groups)
        (fun i => if i%2=0 then f (i/2)%2^block else f (i/2)/2^block) := by
  let w := lane*block
  let width := lane*(2*block)
  let base := (2 : ℕ)^width
  let half := (2 : ℕ)^block
  have hw : block ≤ w := by
    simpa only [one_mul] using Nat.mul_le_mul_right block (show 1 ≤ lane by omega)
  have hwidth : width = 2*w := by dsimp [width,w]; ring
  have len : 0 < width := by dsimp [width]; positivity
  have half_lt : half-1 < half := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have extend : 2*block ≤ width := by rw [hwidth]; omega
  have grow : block+(lane-1)*block=w := by
    dsimp [w]
    rw [Nat.sub_mul,one_mul]
    change block ≤ lane*block at hw
    omega
  have fits : ∀ i < groups, f i < 2^width :=
    fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) extend)
  have maskFits : ∀ _i : ℕ, _i < groups → half-1 < 2^width :=
    fun _ _ => half_lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  have hiMaskFits : ∀ _i : ℕ, _i < groups → (half-1) <<< block < 2^width :=
    fun _ _ => shifted_lt half_lt (by omega)
  let lo := fun i => f i % half
  let hi := fun i => (f i / half) <<< w
  have hlo (i : ℕ) : lo i < 2^w :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hw)
  have hlo' (i : ℕ) (_ : i<groups) : lo i < 2^width :=
    (hlo i).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  have hhi (i : ℕ) (hin : i<groups) : hi i < 2^width := by
    apply shifted_lt _ (by omega : block+w ≤ width)
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add]
    simpa only [two_mul] using hf i hin
  have lower : (pack base groups f) &&& guard = pack base groups lo := by
    rw [show guard = pack (2^width) groups (fun _ => half-1) from hguard]
    rw [pack_and width groups f (fun _ => half-1) len fits maskFits]
    simp only [lo,half,base,Nat.and_two_pow_sub_one_eq_mod]
  have upper : ((pack base groups f) &&& (guard <<< block)) <<< ((lane-1)*block) = pack base groups hi := by
    rw [show guard = pack (2^width) groups (fun _ => half-1) from hguard,pack_shiftLeft,
      pack_and width groups f (fun _ => (half-1) <<< block) len fits hiMaskFits,pack_shiftLeft]
    unfold pack
    apply Finset.sum_congr rfl
    intro i hmem
    change ((f i &&& ((half-1) <<< block)) <<< ((lane-1)*block))*base^i = hi i*base^i
    rw [show f i &&& ((half-1) <<< block) = (f i >>> block) <<< block from high_half (hf i (mem_range.mp hmem))]
    apply congrArg (fun value => value*base^i)
    simp only [hi,half,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_assoc,← pow_add,grow]
  have both : (pack base groups lo) ||| (pack base groups hi) =
      pack base groups (fun i => lo i + 2^w*(f i / half)) := by
    rw [pack_or width groups lo hi len hlo' hhi]
    unfold pack
    apply Finset.sum_congr rfl
    intro i _
    change (lo i ||| ((f i / half) <<< w))*base^i = (lo i + 2^w*(f i / half))*base^i
    rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (hlo i),Nat.shiftLeft_eq]
    congr 1
    ring
  change ((pack base groups f) &&& guard) |||
      (((pack base groups f) &&& (guard <<< block)) <<< ((lane-1)*block)) = _
  rw [lower,upper,both,show base=(2^w)^2 by dsimp [base]; rw [hwidth,Nat.mul_comm 2 w,Nat.pow_mul]]
  exact pack_pairs (2^w) groups lo (fun i => f i / half)

/-- Construct a mask with 2^k identical digits by k shifts and additions. -/
def copies (stride x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 =>
    let v := copies stride x k
    v + (v <<< (stride <<< k))

theorem copies_eq (w x k : ℕ) :
    copies w x k = pack (2^w) (2^k) (fun _ => x) := by
  induction k with
  | zero => simp [copies, pack]
  | succ k ih =>
    rw [copies, show (2:ℕ)^(k+1) = 2^k + 2^k by rw [pow_succ, mul_two], pack_append, ih]
    simp only [Nat.shiftLeft_eq, pow_mul, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a085264.R1.H3.lean#L1390-L1473 (via LTS Wiki)
def spreadStep (lane bits scale word : ℕ) : ℕ :=
  let block := 1 <<< scale
  let groups := bits - 1 - scale
  let guard := copies (lane * (2 * block)) ((1 <<< block) - 1) groups
  (word &&& guard) ||| ((word &&& (guard <<< block)) <<< ((lane-1)*block))

def spread (lane bits word : ℕ) : ℕ :=
  (List.range bits).reverse.foldl (spreadStep lane bits |> fun step n i => step i n) word

private def rawDigit (source block i : ℕ) : ℕ := source / 2^(block*i) % 2^block

private theorem split_rawDigit (source block i : ℕ) :
    (if i%2=0 then rawDigit source (2*block) (i/2) % 2^block
      else rawDigit source (2*block) (i/2) / 2^block) = rawDigit source block i := by
  have address : block*i = 2*block*(i/2) + block*(i%2) := by
    calc
      block*i = block*(2*(i/2)+i%2) := congrArg (fun n => block*n) (by omega)
      _ = _ := by ring
  have splitPower : (2:ℕ)^(2*block) = 2^block*2^block := by rw [two_mul,pow_add]
  by_cases even : i%2=0
  · rw [if_pos even]
    simp only [even,mul_zero,add_zero] at address
    unfold rawDigit
    rw [address,splitPower,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  · rw [if_neg even]
    have odd : i%2=1 := by omega
    simp only [odd,mul_one] at address
    unfold rawDigit
    rw [splitPower,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_add,address]

private theorem spreadStep_eq (lane bits scale source : ℕ) (hlane : 0<lane) :
    spreadStep lane bits scale
      (pack (2^(lane*(2*2^scale))) (2^(bits-1-scale)) (rawDigit source (2*2^scale))) =
      pack (2^(lane*2^scale)) (2*2^(bits-1-scale)) (rawDigit source (2^scale)) := by
  unfold spreadStep
  have powerShift (n : ℕ) : (1 : ℕ) <<< n = 2^n := by simp [Nat.shiftLeft_eq]
  simp only [powerShift]
  let block := (2:ℕ)^scale
  let groups := (2:ℕ)^(bits-1-scale)
  have hp : 0<block := Nat.two_pow_pos _
  have hg := copies_eq (lane*(2*block)) (2^block-1) (bits-1-scale)
  have hf : ∀ i < groups, rawDigit source (2*block) i < 2^(2*block) :=
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  change _ = pack (2^(lane*block)) (2*groups) (rawDigit source block)
  refine (spreadStep_eq_of_mask (rawDigit source (2*block)) hlane hp hf hg).trans ?_
  exact congrArg (pack (2^(lane*block)) (2*groups)) (funext (split_rawDigit source block))

private theorem spread_fold (lane bits stages source : ℕ) (hlane : 0<lane) (hstages : stages≤bits) :
    (List.range stages).reverse.foldl (fun word i => spreadStep lane bits i word)
      (pack (2^(lane*2^stages)) (2^(bits-stages)) (rawDigit source (2^stages))) =
      pack (2^lane) (2^bits) (rawDigit source 1) := by
  induction stages with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    have step : spreadStep lane bits i
        (pack (2^(lane*2^(i+1))) (2^(bits-(i+1))) (rawDigit source (2^(i+1)))) =
        pack (2^(lane*2^i)) (2^(bits-i)) (rawDigit source (2^i)) := by
      rw [show (2:ℕ)^(i+1)=2*2^i by exact pow_succ' 2 i,
        show bits-(i+1)=bits-1-i by omega, spreadStep_eq _ _ _ _ hlane]
      rw [show bits-i=(bits-1-i)+1 by omega,pow_succ']
    rw [step]
    exact ih (by omega)

theorem spread_eq_pack (lane bits source : ℕ) (hlane : 0<lane) (hsize : source < 2^(2^bits)) :
    spread lane bits source = pack (2^lane) (2^bits) (fun i => source / 2^i % 2) := by
  have start : source = pack (2^(lane*2^bits)) (2^(bits-bits)) (rawDigit source (2^bits)) := by
    simp [pack,rawDigit,Nat.mod_eq_of_lt hsize]
  unfold spread
  calc
    _ = (List.range bits).reverse.foldl (fun word i => spreadStep lane bits i word)
        (pack (2^(lane*2^bits)) (2^(bits-bits)) (rawDigit source (2^bits))) :=
      congrArg ((List.range bits).reverse.foldl (fun word i => spreadStep lane bits i word)) start
    _ = pack (2^lane) (2^bits) (rawDigit source 1) := spread_fold lane bits bits source hlane le_rfl
    _ = pack (2^lane) (2^bits) (fun i => source / 2^i % 2) :=
      congrArg (pack (2^lane) (2^bits)) (funext (fun i => by simp [rawDigit]))

end GoldbachConv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H2.lean (via LTS Wiki)
/-
The window sieve correctness proofs are adapted from upstream PR #12751
for A262999, which credits Neal Patel’s A262995Refutation.lean (commit
e0c9810910fd2faa896326257d0a7b95216756cc). The divisor basis, window width, and
certificates in the source have been adapted to the present range.

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

-/

namespace GoldbachConv

/- ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/- ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/- ## The sieving primes: the primes below `10000` -/

/-- The prime bitmask of `[0, 10000)`, sieved by `2, ..., 99`. -/
def smallSieve : ℕ := sieveW 0 10000 (List.range' 2 98)

theorem testBit_smallSieve {i : ℕ} (hi : i < 10000) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 98, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 10000 → p ∈ List.range' 2 98 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 98, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 10000) _ hall h2, zero_add]

/-- Each entry packs a sieving prime d and the exponent of its leading bit.
Only the primes 5 through 9973 are needed on the two classes modulo six. -/
def basis : List ℕ :=
  [82, 114, 179, 211, 276, 308, 372, 468, 500, 597, 661, 693, 757, 853, 949, 981,
   1078, 1142, 1174, 1270, 1334, 1430, 1558, 1622, 1654, 1718, 1750, 1814, 2038, 2103, 2199, 2231,
   2391, 2423, 2519, 2615, 2679, 2775, 2871, 2903, 3063, 3095, 3159, 3191, 3383, 3575, 3639, 3671,
   3735, 3831, 3863, 4023, 4120, 4216, 4312, 4344, 4440, 4504, 4536, 4696, 4920, 4984, 5016, 5080,
   5304, 5400, 5560, 5592, 5656, 5752, 5880, 5976, 6072, 6136, 6232, 6360, 6424, 6552, 6712, 6744,
   6904, 6936, 7032, 7096, 7192, 7320, 7384, 7416, 7480, 7672, 7800, 7864, 7992, 8056, 8152, 8345,
   8377, 8665, 8761, 8921, 9017, 9113, 9145, 9241, 9401, 9497, 9593, 9625, 9721, 9817, 9881, 9913,
   10105, 10265, 10297, 10361, 10457, 10553, 10585, 10777, 10841, 10937, 11065, 11225, 11353, 11513, 11641, 11737,
   11833, 11897, 12025, 12121, 12185, 12313, 12377, 12601, 12761, 12953, 12985, 13145, 13177, 13241, 13273, 13433,
   13657, 13721, 13753, 13817, 14041, 14105, 14137, 14201, 14521, 14585, 14713, 14873, 15001, 15065, 15161, 15257,
   15481, 15545, 15641, 15737, 15865, 15961, 16153, 16217, 16313, 16345, 16506, 16538, 16634, 16794, 16826, 16986,
   17018, 17114, 17402, 17466, 17498, 17562, 17658, 17754, 17882, 17978, 18074, 18426, 18458, 18618, 18746, 18906,
   19002, 19098, 19226, 19418, 19482, 19578, 19674, 19706, 19802, 19994, 20154, 20442, 20474, 20538, 20634, 20666,
   20762, 20826, 20858, 20922, 21114, 21146, 21242, 21786, 21882, 21978, 22106, 22394, 22554, 22778, 22842, 22874,
   22938, 23034, 23162, 23226, 23258, 23354, 23546, 23706, 23738, 23802, 23834, 23898, 23994, 24186, 24378, 24506,
   24698, 24794, 24858, 24954, 25082, 25146, 25274, 25338, 25562, 25626, 25722, 25754, 25818, 25914, 25946, 26042,
   26202, 26522, 26618, 26682, 26714, 27098, 27162, 27194, 27354, 27546, 27578, 27738, 27866, 27962, 28058, 28154,
   28442, 28538, 28602, 28634, 28826, 28986, 29178, 29306, 29562, 29786, 29882, 29946, 29978, 30042, 30074, 30234,
   30426, 30522, 30618, 30906, 30938, 31194, 31226, 31578, 31674, 31802, 31898, 31962, 31994, 32058, 32186, 32282,
   32442, 32474, 32634, 32859, 33019, 33115, 33307, 33339, 33403, 33435, 33595, 33787, 33819, 34075, 34107, 34203,
   34267, 34299, 34459, 34587, 34875, 35259, 35323, 35419, 35547, 35803, 35835, 35899, 36027, 36283, 36315, 36379,
   36507, 36603, 36699, 36763, 36955, 36987, 37339, 37435, 37467, 37563, 37627, 37723, 37947, 38043, 38107, 38139,
   38235, 38299, 38395, 38587, 38683, 38779, 39003, 39067, 39163, 39355, 39483, 39579, 39643, 40059, 40347, 40507,
   40635, 40699, 40795, 40827, 40923, 41275, 41467, 41499, 41755, 41883, 41947, 42139, 42363, 42523, 42555, 42619,
   42747, 42843, 42939, 43003, 43035, 43099, 43195, 43323, 43387, 43419, 43515, 43675, 43707, 43867, 43995, 44059,
   44283, 44443, 44635, 44667, 44763, 44827, 44859, 45115, 45339, 45403, 45499, 45627, 45723, 45787, 46075, 46203,
   46363, 46459, 46555, 46683, 46843, 47035, 47259, 47323, 47419, 47515, 47547, 47995, 48027, 48187, 48315, 48379,
   48603, 48667, 48795, 48987, 49083, 49275, 49339, 49435, 49755, 49915, 49947, 50203, 50619, 50683, 50715, 50907,
   51003, 51067, 51259, 51355, 51483, 51547, 51675, 52027, 52059, 52123, 52155, 52347, 52795, 52827, 52923, 53019,
   53115, 53179, 53275, 53307, 53499, 53563, 53755, 53787, 53947, 53979, 54235, 54267, 54523, 54619, 54939, 55195,
   55323, 55387, 55419, 55483, 55515, 55867, 55995, 56187, 56283, 56443, 56475, 56539, 56635, 56667, 56763, 56923,
   56955, 57147, 57307, 57339, 57499, 57723, 57819, 57883, 57979, 58107, 58203, 58299, 58555, 58747, 58779, 58843,
   59067, 59163, 59227, 59355, 59515, 59643, 59739, 59835, 60187, 60283, 60315, 60475, 60699, 60763, 60859, 61147,
   61179, 61339, 61563, 61627, 61659, 61819, 62043, 62107, 62235, 62523, 62587, 62683, 62715, 62779, 62875, 62907,
   63099, 63163, 63483, 63835, 64027, 64059, 64123, 64219, 64315, 64347, 64443, 64795, 64827, 64923, 65179, 65275,
   65467, 65499, 65596, 65788, 66044, 66076, 66140, 66236, 66460, 66524, 66556, 66844, 67228, 67388, 67484, 67516,
   67676, 67708, 67868, 67900, 68060, 68156, 68188, 68348, 68380, 68540, 68636, 68764, 69244, 69404, 69436, 69596,
   69724, 69820, 69980, 70268, 70364, 70556, 70748, 70780, 71068, 71164, 71228, 71324, 71420, 71708, 71740, 71900,
   72124, 72220, 72284, 72316, 72380, 72764, 72796, 72988, 73084, 73340, 73468, 73564, 73660, 73948, 74204, 74236,
   74300, 74396, 74428, 74524, 74620, 74780, 74876, 75068, 75260, 75548, 75580, 75676, 75740, 76028, 76156, 76540,
   76604, 76636, 76700, 76796, 76828, 77020, 77084, 77308, 77788, 77948, 78044, 78236, 78460, 78556, 78716, 78908,
   78940, 79004, 79100, 79228, 79324, 79484, 79516, 79580, 79804, 79900, 79996, 80060, 80156, 80188, 80348, 80380,
   80636, 80828, 80956, 81244, 81308, 81404, 81596, 81628, 81724, 81820, 81916, 82364, 82460, 82684, 82748, 82876,
   83036, 83164, 83356, 83644, 83708, 83740, 83804, 84188, 84380, 84476, 84508, 84764, 84860, 84956, 85180, 85340,
   85564, 85628, 86108, 86204, 86300, 86396, 86524, 86620, 86684, 86716, 86908, 87004, 87068, 87100, 87196, 87548,
   87644, 87676, 87740, 88028, 88060, 88124, 88316, 88348, 88444, 88508, 88924, 89020, 89116, 89180, 89308, 89468,
   89980, 90236, 90268, 90364, 90428, 90460, 90524, 90556, 90716, 90940, 91036, 91100, 91228, 91388, 91484, 91804,
   91868, 91900, 91996, 92476, 92540, 92668, 92828, 92924, 93020, 93148, 93244, 93436, 93500, 93596, 93628, 93724,
   93788, 93884, 93916, 94076, 94108, 94364, 94460, 94780, 94844, 95036, 95260, 95708, 95804, 96124, 96188, 96476,
   96604, 96700, 96764, 96860, 97084, 97180, 97276, 97436, 97468, 97628, 97820, 97948, 98108, 98140, 98300, 98428,
   98620, 98780, 99164, 99196, 99260, 99388, 99484, 99548, 99676, 99964, 100124, 100220, 100316, 100348, 100444, 100604,
   100796, 100828, 100988, 101084, 101180, 101276, 101404, 101500, 101660, 101756, 101788, 101884, 101980, 102076, 102236, 102364,
   102748, 102844, 103196, 103228, 103516, 103580, 103708, 103868, 104348, 104476, 104764, 104828, 104860, 105020, 105116, 105148,
   105244, 105308, 105596, 105724, 105916, 106204, 106460, 106556, 106588, 106780, 106876, 107036, 107068, 107228, 107260, 107356,
   107516, 107740, 107804, 108188, 108220, 108476, 108508, 108668, 108700, 108860, 109180, 109244, 109276, 109340, 109468, 109724,
   109820, 109916, 109948, 110140, 110396, 110524, 110588, 110684, 111164, 111196, 111356, 111388, 111484, 111548, 111644, 111740,
   111868, 111964, 112028, 112220, 112316, 112444, 112636, 112700, 112924, 113116, 113276, 113660, 113756, 113948, 114044, 114076,
   114428, 114556, 114844, 115004, 115100, 115324, 115388, 115420, 115516, 115676, 115804, 115900, 115964, 116060, 116540, 116764,
   116924, 116956, 117148, 117308, 117340, 117596, 117628, 117916, 118300, 118588, 118684, 118940, 119228, 119324, 119356, 119644,
   119708, 119804, 119836, 119996, 120124, 120284, 120380, 120476, 120604, 120668, 120764, 120796, 120956, 120988, 121180, 121244,
   121340, 121436, 121468, 121660, 121724, 121948, 122236, 122300, 122396, 122716, 122780, 122908, 123004, 123068, 123196, 123260,
   123484, 123580, 123644, 123868, 124060, 124124, 124156, 124636, 124700, 125084, 125180, 125276, 125468, 125660, 125884, 125980,
   126044, 126076, 126140, 126428, 126524, 126716, 126844, 126940, 127004, 127196, 127228, 127420, 127900, 128156, 128188, 128284,
   128636, 128860, 128956, 129116, 129308, 129404, 129436, 129500, 129628, 129788, 129884, 129980, 130364, 130588, 130684, 130748,
   130876, 131068, 131357, 131517, 131549, 131709, 131741, 131805, 131901, 132221, 132317, 132381, 132605, 132669, 132701, 132765,
   132989, 133085, 133277, 133661, 133821, 133917, 134045, 134205, 134237, 134717, 134781, 134877, 134909, 135101, 135165, 135389,
   135485, 136029, 136221, 136349, 136445, 136605, 136637, 136701, 137021, 137181, 137309, 137565, 137597, 137757, 137981, 138045,
   138077, 138269, 138365, 138621, 138717, 138845, 138909, 139037, 139101, 139197, 139325, 139421, 139517, 139709, 139805, 139869,
   139965, 140061, 140189, 140477, 140541, 140861, 140925, 141117, 141149, 141309, 141405, 141437, 141597, 141789, 141821, 141885,
   142205, 142301, 142781, 142877, 142941, 143069, 143229, 143421, 143517, 143549, 143997, 144029, 144125, 144189, 144221, 144477,
   144669, 144701, 144797, 144957, 145085, 145469, 145661, 145757, 146045, 146141, 146205, 146429, 146525, 146589, 146781, 146909,
   147005, 147197, 147261, 147357, 147549, 147645, 147837, 147869, 148125, 148445, 148509, 148541, 148701, 148989, 149117, 149181,
   149405, 149469, 149501, 149597, 149949, 150045, 150269, 150365, 150461, 150621, 150717, 150749, 150909, 150941, 151005, 151037,
   151389, 151421, 151485, 151581, 151677, 151869, 151965, 152189, 152349, 152541, 152637, 152765, 152829, 153405, 153629, 153821,
   153917, 153981, 154077, 154109, 154301, 154397, 154589, 154845, 154877, 155037, 155165, 155517, 155549, 155741, 155837, 155901,
   155997, 156285, 156317, 156509, 156605, 156669, 156861, 156989, 157085, 157277, 157341, 157437, 157629, 157725, 157757, 157949,
   158141, 158205, 158429, 158525, 158781, 158877, 158909, 159069, 159197, 159485, 159581]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem basis_eq :
    basis = ((List.range 10000).filter (fun d => decide (5 ≤ d) && smallSieve.testBit d)).map
      (fun d => 16*d + d.log2) := by decide +kernel

theorem key_mem {d : ℕ} (hd : d.Prime) (h₁ : 5 ≤ d) (h₂ : d < 10000) :
    16*d + d.log2 ∈ basis := by
  rw [basis_eq]
  apply List.mem_map_of_mem
  simp only [List.mem_filter, List.mem_range, h₂, Bool.and_eq_true, decide_eq_true_eq,
    h₁, testBit_smallSieve h₂, hd, and_self]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a085264.R1.H3.lean#L952-L988 (via LTS Wiki)
def firstMultiple (start square : ℕ) : ℕ := (square - start % square) % square

theorem firstMultiple_iff {square start i : ℕ} (positive : 0 < square) :
    square ∣ start+i ↔ ∃ q, i = firstMultiple start square + square*q := by
  have below : firstMultiple start square < square := Nat.mod_lt _ positive
  have startBelow := Nat.mod_lt start positive
  have divides : square ∣ start + firstMultiple start square := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    unfold firstMultiple
    by_cases z : start % square = 0
    · simp [z]
    · have offsetLt : square - start % square < square := by omega
      have total : start % square + (square - start % square) = square := by omega
      rw [Nat.mod_mod, Nat.mod_eq_of_lt offsetLt, total, Nat.mod_self]
  constructor
  · intro h
    have eq := Nat.ModEq.add_left_cancel' start
      ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr divides).symm)
    change i%square = firstMultiple start square % square at eq
    rw [Nat.mod_eq_of_lt below] at eq
    exact ⟨i/square, by simpa only [eq] using (Nat.mod_add_div i square).symm⟩
  · rintro ⟨q, eq⟩
    rw [eq, ← Nat.add_assoc]
    exact dvd_add divides (dvd_mul_right square q)

def inv6 (d : ℕ) := if d%6 == 1 then d-(d-1)/6 else (d+1)/6

theorem inverse {d : ℕ} (hd : d.Prime) (h₁ : 5 ≤ d) :
    ∃ t, inv6 d * 6 = 1 + d*t := by
  have h2 : ¬2 ∣ d := fun h => by
    rcases hd.eq_one_or_self_of_dvd _ h with h'|h' <;> omega
  have h3 : ¬3 ∣ d := fun h => by
    rcases hd.eq_one_or_self_of_dvd _ h with h'|h' <;> omega
  unfold inv6
  simp only [beq_iff_eq]
  split
  · exact ⟨5,by omega⟩
  · have hr : d%6 = 5 := by
      have := Nat.mod_lt d (by decide : 0 < 6)
      interval_cases h : d%6 <;> omega
    exact ⟨1,by omega⟩

/-- Union of masks of offsets i for which d divides a + 6*i. -/
def wheel (a k : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws =>
    let d := w/16
    (multMask d (k-w%16) <<< firstMultiple (a * inv6 d) d) ||| wheel a k ws

theorem marked {d a k i : ℕ} (hd : d.Prime) (hl : 5 ≤ d) (hu : d < 10000)
    (hi : i < 2^k) (hdiv : d ∣ a + 6*i) (ws : List ℕ)
    (hmem : 16*d+d.log2 ∈ ws) : (wheel a k ws).testBit i = true := by
  induction ws with
  | nil => simp at hmem
  | cons w ws ih =>
    rw [wheel, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with h|h
    · left
      subst w
      have hlog : d.log2 < 16 := (Nat.log2_lt hd.ne_zero).mpr (by omega)
      rw [show (16*d+d.log2)/16 = d by omega, show (16*d+d.log2)%16 = d.log2 by omega]
      have hdiv' : d ∣ a * inv6 d + i := by
        obtain ⟨t,ht⟩ := inverse hd hl
        have h := dvd_mul_of_dvd_right hdiv (inv6 d)
        rw [mul_add, ← mul_assoc, ht, add_mul, one_mul, ← add_assoc, mul_comm (inv6 d) a] at h
        exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_right d t) i)).mpr h
      obtain ⟨q,hq⟩ := (firstMultiple_iff hd.pos).mp hdiv'
      have hbound : 2^k ≤ d * 2^(k-d.log2) :=
        calc (2:ℕ)^k ≤ 2^(d.log2+(k-d.log2)) := Nat.pow_le_pow_right (by decide) (by omega)
             _ = 2^d.log2 * 2^(k-d.log2) := pow_add ..
             _ ≤ _ := Nat.mul_le_mul_right _ (Nat.log2_self_le hd.ne_zero)
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, testBit_multMask hd.pos]
      refine ⟨by omega, ?_, by omega⟩
      rw [hq, Nat.add_sub_cancel_left]
      exact dvd_mul_right _ _
    · exact Or.inr (ih h)

def primeMask (a k : ℕ) : ℕ :=
  clear ((1 <<< (1 <<< k))-1) (wheel a k basis)

theorem mask_lt (a k : ℕ) : primeMask a k < 2^(2^k) := by
  have hl : primeMask a k ≤ (1 <<< (1 <<< k))-1 := by
    apply Nat.le_of_testBit
    intro i h
    rw [primeMask, testBit_clear, Bool.and_eq_true] at h
    exact h.1
  simp only [Nat.shiftLeft_eq, one_mul] at hl
  exact lt_of_le_of_lt hl (Nat.sub_lt (by positivity) (by decide))

theorem bit_prime {a k i : ℕ} (ha : 2 ≤ a) (hr : a%6=1 ∨ a%6=5)
    (hi : i < 2^k) (hu : a+6*i ≤ 100000000) (hb : (primeMask a k).testBit i = true) :
    (a+6*i).Prime := by
  by_contra h
  let d := (a+6*i).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hsq : d^2 ≤ a+6*i := Nat.minFac_sq_le_self (by omega) h
  have hdv : d ∣ a+6*i := Nat.minFac_dvd _
  have hl : 5 ≤ d := by
    have := hd.two_le
    by_contra hh
    interval_cases d <;> omega
  have h₁ : d ≤ 10000 := by nlinarith
  have hu' : d < 10000 := by
    by_contra hh
    rw [show d = 10000 by omega] at hd
    have := hd.even_iff.mp (by decide)
    omega
  have hm := marked hd hl hu' hi hdv basis (key_mem hd hl hu')
  rw [primeMask, testBit_clear, hm] at hb
  simp at hb

end GoldbachConv

namespace GoldbachConv
open Finset

/-- One bit per candidate in the progression a + 6i. -/
def digit (a k i : ℕ) : ℕ := primeMask a k / 2^i % 2

theorem digit_lt (a k i : ℕ) : digit a k i < 2 :=
  Nat.mod_lt _ (by decide)

theorem prime_of_digit {a k i : ℕ} (ha : 2 ≤ a) (hr : a%6=1 ∨ a%6=5)
    (hi : i < 2^k) (hu : a+6*i ≤ 100000000) (hb : digit a k i = 1) :
    (a+6*i).Prime := by
  apply bit_prime ha hr hi hu
  rw [Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_true hb

def pairCount (a c k j : ℕ) :=
  convolution (2^(k+1)) (2^k) (digit c (k+1)) (digit a k) j

theorem pairBound (a c k j : ℕ) : pairCount a c k j < 2^(k+1) := by
  unfold pairCount
  rw [convolution_right]
  calc
    _ ≤ ∑ _i ∈ range (2^k), 1 := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact Nat.mul_le_mul (Nat.le_of_lt_succ (digit_lt _ _ _))
          (Nat.le_of_lt_succ (digit_lt _ _ _))
      · exact Nat.zero_le _
    _ = 2^k := by simp
    _ < 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega

/-- Count pairs at t consecutive positions at once. There are 2^k left
slots and 2^(k+1) right slots. The radix is 2^(k+2), leaving a spare
high bit per coefficient. Mark this bit by adding 2^(k+1) - m. -/
def verify (a c k t m : ℕ) : Bool :=
  let b := k+2
  let u := spread b (k+1) (primeMask c (k+1))
  let v := spread b k (primeMask a k)
  let y := ((u*v) >>> (b * (2^k - 1))) % (1 <<< (b*t))
  let hi := repeated (k+1) t (2^(k+1))
  let bonus := repeated (k+1) t (2^(k+1)-m)
  thresholdBits y bonus hi == hi

theorem verify_correct {a c k t m : ℕ} (ht : t ≤ 2^k) (hm : m ≤ 2^(k+1))
    (h : verify a c k t m = true) :
    ∀ i < t, m ≤ pairCount a c k (2^k-1+i) := by
  rw [verify] at h
  simp only [beq_iff_eq, spread_eq_pack _ _ _ (by omega : 0 < k+2) (mask_lt _ _),
    Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow] at h
  change thresholdBits
    (pack (2^(k+2)) (2^(k+1)) (digit c (k+1)) * pack (2^(k+2)) (2^k) (digit a k) /
      2^((k+2)*(2^k-1)) % 2^((k+2)*t)) _ _ = _ at h
  have hsize : 2^k-1+t ≤ 2^(k+1)+2^k := by rw [pow_succ]; omega
  have bound : ∀ j < 2^(k+1)+2^k, pairCount a c k j < 2^(k+2) := by
    intro j _
    have := pairBound a c k j
    rw [pow_succ 2 (k+1)]
    omega
  rw [pack_mul, Nat.pow_mul 2 (k+2) (2^k-1), Nat.pow_mul 2 (k+2) t,
    pack_slice (convolution (2^(k+1)) (2^k) (digit c (k+1)) (digit a k)) (by positivity) bound hsize] at h
  exact (threshold_full_iff (k+1) t m (fun i => pairCount a c k (2^k-1+i))
    (fun _ _ => pairBound _ _ _ _) hm).mp h

end GoldbachConv

namespace GoldbachConv
open Finset ArithmeticFunction Real

/- Integer lower bounds for logarithms, using the same binary search as #261781. -/
/-- Locate the leading bit by bisecting a range of 2^k positions. -/
def findBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x =>
    let q := x >>> (2^k)
    if q == 0 then findBits k x else 2^k + findBits k q

theorem bracket (k x : ℕ) (hx : 0 < x) (hu : x < 2^(2^k)) :
    2^(findBits k x) ≤ x ∧ x < 2^(findBits k x + 1) := by
  induction k generalizing x with
  | zero => simp only [findBits, pow_zero, Nat.zero_add]; exact ⟨hx, hu⟩
  | succ k ih =>
    have hd : 0 < (2:ℕ)^(2^k) := by positivity
    rw [pow_succ, mul_two, pow_add] at hu
    rw [findBits, Nat.shiftRight_eq_div_pow]
    simp only [beq_iff_eq]
    split_ifs with h
    · exact ih _ hx ((Nat.div_eq_zero_iff.mp h).resolve_left hd.ne')
    · have hlo := Nat.pos_of_ne_zero h
      have hh := (Nat.div_lt_iff_lt_mul hd).mpr hu
      obtain ⟨h₁,h₂⟩ := ih _ hlo hh
      rw [Nat.add_assoc, pow_add, pow_add]
      exact ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h₁,
        by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp h₂⟩

def scale : ℕ := 128000
def lower (n : ℕ) : ℕ := 693 * findBits 12 (n^128)

lemma lower_log {n : ℕ} (hn : 0 < n) (hn' : n ≤ 100000000) :
    (lower n : ℝ) ≤ scale * Real.log n := by
  have h : n < 2^32 := by omega
  have bound : n^128 < 2^(2^12) :=
    lt_of_lt_of_eq (Nat.pow_lt_pow_left h (show 128 ≠ 0 by decide)) (pow_mul 2 32 128).symm
  have hlo := (bracket 12 (n^128) (by positivity) bound).1
  set u := findBits 12 (n^128)
  have h1 := log_le_log (by positivity : 0 < (2:ℝ)^u)
    (show (2:ℝ)^u ≤ (n:ℝ)^128 by exact_mod_cast hlo)
  rw [log_pow, log_pow] at h1
  have l2 : (693:ℝ)/1000 ≤ Real.log 2 := by linarith [log_two_gt_d9]
  have h3 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α := ℝ) u)
  unfold lower scale
  rw [← show findBits 12 (n^128) = u from rfl] at h1 h3
  push_cast at h1 h3 ⊢
  linarith only [h1,h3]

noncomputable def mass (n p : ℕ) : ℝ := Λ p * Λ (n-p)
noncomputable def energy (n : ℕ) : ℝ := ∑ p ∈ Icc 1 (n-1), mass n p

lemma mass_nn (n p : ℕ) : 0 ≤ mass n p :=
  mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

lemma digit_lower {a k i : ℕ} (ha : 2 ≤ a) (hr : a%6=1 ∨ a%6=5)
    (hi : i < 2^k) (hu : a+6*i ≤ 100000000) :
    (digit a k i : ℝ) * lower a ≤ scale * Λ (a+6*i) := by
  by_cases h : digit a k i = 1
  · have hp := prime_of_digit ha hr hi hu h
    rw [h, Nat.cast_one, one_mul, vonMangoldt_apply_prime hp]
    refine (lower_log (by omega) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (Nat.cast_le.mpr (by omega))) (by positivity)
  · have h0 : digit a k i = 0 := by have := digit_lt a k i; omega
    rw [h0, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) vonMangoldt_nonneg

/-- A disjoint subinterval of the lower summation half, with its certified mass. -/
def Window (n t a z v : ℕ) : Prop :=
  a ≤ z ∧ ∀ i < t, n+6*i ≤ 100000000 →
    (v:ℝ) ≤ (scale:ℝ)^2 * ∑ p ∈ Icc a z, mass (n+6*i) p

lemma window {a c k t m n : ℕ}
    (checks : ∀ i < t, m ≤ pairCount a c k (2^k-1+i))
    (ha : 2 ≤ a) (hc : 2 ≤ c) (hra : a%6=1 ∨ a%6=5) (hrc : c%6=1 ∨ c%6=5)
    (ht : t ≤ 2^k) (hn : n = a+c+6*(2^k-1)) :
    Window n t a (a+6*(2^k-1)) (m * lower a * lower c) := by
  refine ⟨by omega,fun i hi hu => ?_⟩
  have hh : 2^(k+1) = 2^k*2 := pow_succ _ _
  let x (j : ℕ) := a+6*j
  have hx : Set.InjOn x (range (2^k) : Finset ℕ) := by
    intro j _ j' _ heq; unfold x at heq; omega
  have sub : (range (2^k)).image x ⊆ Icc a (a+6*(2^k-1)) := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    have hj' := mem_range.mp hj
    unfold x
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    _ ≤ (pairCount a c k (2^k-1+i) : ℝ) * lower a * lower c := by
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (checks i hi)) (by positivity)) (by positivity)
    _ ≤ (scale:ℝ)^2 * ∑ p ∈ (range (2^k)).image x, mass (n+6*i) p := by
      rw [pairCount, convolution_right, Nat.cast_sum, sum_mul, sum_mul, sum_image hx, mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hq : 2^k-1+i-j < 2^(k+1) := by omega
      have heq : n+6*i-x j = c+6*(2^k-1+i-j) := by unfold x; omega
      have hp := digit_lower ha hra hj' (by omega)
      have hr := digit_lower hc hrc hq (by omega)
      rw [if_pos ⟨by omega,hq⟩, Nat.cast_mul, mass, heq]
      unfold x
      convert mul_le_mul hp hr (by positivity) (mul_nonneg (by positivity) vonMangoldt_nonneg)
        using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mass_nn _ p)) (sq_nonneg _)

end GoldbachConv

namespace GoldbachConv
open Finset

theorem join {n t a b c d v w : ℕ} (h : Window n t a b v) (h' : Window n t c d w)
    (hbc : b < c) : Window n t a d (v+w) := by
  obtain ⟨hab,hl⟩ := h
  obtain ⟨hcd,hr⟩ := h'
  refine ⟨by omega,fun i hi hu => ?_⟩
  have dis : Disjoint (Icc a b) (Icc c d) := by
    rw [disjoint_left]
    exact fun p hp hp' => (not_lt_of_ge ((mem_Icc.mp hp').1.trans (mem_Icc.mp hp).2)) hbc
  have sub : Icc a b ∪ Icc c d ⊆ Icc a d := by
    intro p hp
    simp only [mem_union,mem_Icc] at hp ⊢
    omega
  rw [Nat.cast_add]
  refine (add_le_add (hl i hi hu) (hr i hi hu)).trans ?_
  rw [← mul_add, ← sum_union dis]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mass_nn _ p)) (sq_nonneg _)

/-- The reflection p ↦ n-p counts a second, disjoint, equally weighted set. -/
theorem reflected {n a b : ℕ} (ha : 0 < a) (hb : 2*b < n) :
    2 * (∑ p ∈ Icc a b, mass n p) ≤ energy n := by
  let r (p : ℕ) := n-p
  have inj : Set.InjOn r (Icc a b : Finset ℕ) := by
    intro p hp q hq h
    have := (mem_Icc.mp hp).2
    have := (mem_Icc.mp hq).2
    unfold r at h
    omega
  have dis : Disjoint (Icc a b) ((Icc a b).image r) := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
    unfold r at hp
    have := (mem_Icc.mp hp).2
    have := (mem_Icc.mp hq).2
    omega
  have sub : Icc a b ∪ (Icc a b).image r ⊆ Icc 1 (n-1) := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · have := mem_Icc.mp h
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      have := mem_Icc.mp hq
      unfold r
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have same : (∑ q ∈ (Icc a b).image r, mass n q) = ∑ p ∈ Icc a b, mass n p := by
    rw [sum_image inj]
    apply sum_congr rfl
    intro p hp
    have := mem_Icc.mp hp
    rw [mass, mass, show n - r p = p by unfold r; omega, mul_comm]
  have h := sum_le_sum_of_subset_of_nonneg (f := mass n) sub (fun p _ _ => mass_nn n p)
  rw [sum_union dis, same, ← two_mul] at h
  exact h

def Portion (n t : ℕ) : Prop :=
  ∀ i < t, n+6*i ≤ 100000000 → (3:ℝ)/10 * (n+6*i : ℕ) < energy (n+6*i)

theorem finish {n t a b v : ℕ} (h : Window n t a b v) (ha : 0 < a) (hb : 2*b < n)
    (hv : 3*(n+6*(t-1))*scale^2 < 20*v) : Portion n t := by
  intro i hi hu
  have gl : 3*(n+6*i)*scale^2 < 20*v :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by omega))) hv
  have gl' : (3:ℝ)*((n+6*i : ℕ):ℝ)*(scale:ℝ)^2 < 20*(v:ℝ) := by exact_mod_cast gl
  have htr := reflected ha (show 2*b < n+6*i by omega)
  have hz := mul_le_mul_of_nonneg_left htr (sq_nonneg (scale:ℝ))
  have hp : 0 < (scale:ℝ)^2 := by norm_num [scale]
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [gl',h.2 i hi hu,hz]

theorem append {n t u : ℕ} (ha : Portion n t) (hb : Portion (n+6*t) u) :
    Portion n (t+u) := by
  intro i hi hu
  rcases lt_or_ge i t with hit|hti
  · exact ha i hit hu
  · have e : n+6*i = n+6*t+6*(i-t) := by omega
    rw [e]
    exact hb (i-t) (by omega) (by omega)

end GoldbachConv

namespace GoldbachConv

def interval (n a c k t m : ℕ)
    (ha : 2 ≤ a := by decide) (hc : 2 ≤ c := by decide)
    (hra : a%6=1 ∨ a%6=5 := by decide) (hrc : c%6=1 ∨ c%6=5 := by decide)
    (ht : t ≤ 2^k := by decide) (hn : n = a+c+6*(2^k-1) := by decide)
    (hm : m ≤ 2^(k+1) := by decide)
    (h : verify a c k t m = true := by decide +kernel) :
    PLift (Window n t a (a+6*(2^k-1)) (m * lower a * lower c)) :=
  ⟨window (verify_correct ht hm h) ha hc hra hrc ht hn⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g0_0 := interval 50004 12715 25007 11 2048 134

set_option maxRecDepth 5000 in
private theorem portion0 : Portion 50004 2048 := by
  exact finish g0_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g1_0 := interval 62292 18859 31151 11 2048 127

set_option maxRecDepth 5000 in
private theorem portion1 : Portion 62292 2048 := by
  exact finish g1_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g2_0 := interval 74580 25003 37295 11 2048 123

set_option maxRecDepth 5000 in
private theorem portion2 : Portion 74580 2048 := by
  exact finish g2_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g3_0 := interval 86868 31147 43439 11 2048 123

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g3_1 := interval 86868 18859 55727 11 2048 121

set_option maxRecDepth 5000 in
private theorem portion3 : Portion 86868 2048 := by
  exact finish (join g3_1.down g3_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g4_0 := interval 99156 25003 49583 12 4096 242

set_option maxRecDepth 5000 in
private theorem portion4 : Portion 99156 4096 := by
  exact finish g4_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g5_0 := interval 123732 37291 61871 12 4096 227

set_option maxRecDepth 5000 in
private theorem portion5 : Portion 123732 4096 := by
  exact finish g5_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g6_0 := interval 148308 49579 74159 12 4096 219

set_option maxRecDepth 5000 in
private theorem portion6 : Portion 148308 4096 := by
  exact finish g6_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g7_0 := interval 172884 61867 86447 12 4096 218

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g7_1 := interval 172884 37291 111023 12 4096 223

set_option maxRecDepth 5000 in
private theorem portion7 : Portion 172884 4096 := by
  exact finish (join g7_1.down g7_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g8_0 := interval 197460 49579 98735 13 8192 437

set_option maxRecDepth 5000 in
private theorem portion8 : Portion 197460 8192 := by
  exact finish g8_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g9_0 := interval 246612 74155 123311 13 8192 420

set_option maxRecDepth 5000 in
private theorem portion9 : Portion 246612 8192 := by
  exact finish g9_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g10_0 := interval 295764 98731 147887 13 8192 391

set_option maxRecDepth 5000 in
private theorem portion10 : Portion 295764 8192 := by
  exact finish g10_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g11_0 := interval 344916 123307 172463 13 8192 397

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g11_1 := interval 344916 74155 221615 13 8192 410

set_option maxRecDepth 5000 in
private theorem portion11 : Portion 344916 8192 := by
  exact finish (join g11_1.down g11_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g12_0 := interval 394068 98731 197039 14 16384 797

set_option maxRecDepth 5000 in
private theorem portion12 : Portion 394068 16384 := by
  exact finish g12_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g13_0 := interval 492372 147883 246191 14 16384 765

set_option maxRecDepth 5000 in
private theorem portion13 : Portion 492372 16384 := by
  exact finish g13_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g14_0 := interval 590676 197035 295343 14 16384 740

set_option maxRecDepth 5000 in
private theorem portion14 : Portion 590676 16384 := by
  exact finish g14_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g15_0 := interval 688980 246187 344495 14 16384 720

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g15_1 := interval 688980 147883 442799 14 16384 743

set_option maxRecDepth 5000 in
private theorem portion15 : Portion 688980 16384 := by
  exact finish (join g15_1.down g15_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g16_0 := interval 787284 197035 393647 15 32768 1444

set_option maxRecDepth 5000 in
private theorem portion16 : Portion 787284 32768 := by
  exact finish g16_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g17_0 := interval 983892 295339 491951 15 32768 1408

set_option maxRecDepth 5000 in
private theorem portion17 : Portion 983892 32768 := by
  exact finish g17_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g18_0 := interval 1180500 393643 590255 15 32768 1368

set_option maxRecDepth 5000 in
private theorem portion18 : Portion 1180500 32768 := by
  exact finish g18_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g19_0 := interval 1377108 491947 688559 15 32768 1322

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g19_1 := interval 1377108 295339 885167 15 32768 1372

set_option maxRecDepth 5000 in
private theorem portion19 : Portion 1377108 32768 := by
  exact finish (join g19_1.down g19_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g20_0 := interval 1573716 393643 786863 16 65536 2663

set_option maxRecDepth 5000 in
private theorem portion20 : Portion 1573716 65536 := by
  exact finish g20_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g21_0 := interval 1966932 590251 983471 16 65536 2573

set_option maxRecDepth 5000 in
private theorem portion21 : Portion 1966932 65536 := by
  exact finish g21_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g22_0 := interval 2360148 786859 1180079 16 65536 2493

set_option maxRecDepth 5000 in
private theorem portion22 : Portion 2360148 65536 := by
  exact finish g22_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g23_0 := interval 2753364 983467 1376687 16 65536 2405

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g23_1 := interval 2753364 590251 1769903 16 65536 2476

set_option maxRecDepth 5000 in
private theorem portion23 : Portion 2753364 65536 := by
  exact finish (join g23_1.down g23_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g24_0 := interval 3146580 786859 1573295 17 131072 4871

set_option maxRecDepth 5000 in
private theorem portion24 : Portion 3146580 131072 := by
  exact finish g24_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g25_0 := interval 3933012 1180075 1966511 17 131072 4716

set_option maxRecDepth 5000 in
private theorem portion25 : Portion 3933012 131072 := by
  exact finish g25_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g26_0 := interval 4719444 1573291 2359727 17 131072 4597

set_option maxRecDepth 5000 in
private theorem portion26 : Portion 4719444 131072 := by
  exact finish g26_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g27_0 := interval 5505876 1966507 2752943 17 131072 4503

set_option maxRecDepth 5000 in
private theorem portion27 : Portion 5505876 131072 := by
  exact finish g27_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g28_0 := interval 6292308 1573291 3146159 18 262144 8902

set_option maxRecDepth 5000 in
private theorem portion28 : Portion 6292308 262144 := by
  exact finish g28_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g29_0 := interval 7865172 2359723 3932591 18 262144 8666

set_option maxRecDepth 5000 in
private theorem portion29 : Portion 7865172 262144 := by
  exact finish g29_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g30_0 := interval 9438036 3146155 4719023 18 262144 8467

set_option maxRecDepth 5000 in
private theorem portion30 : Portion 9438036 262144 := by
  exact finish g30_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g31_0 := interval 11010900 3932587 5505455 18 262144 8303

set_option maxRecDepth 5000 in
private theorem portion31 : Portion 11010900 262144 := by
  exact finish g31_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g32_0 := interval 12583764 3146155 6291887 19 524288 16389

set_option maxRecDepth 5000 in
private theorem portion32 : Portion 12583764 524288 := by
  exact finish g32_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g33_0 := interval 15729492 4719019 7864751 19 524288 15952

set_option maxRecDepth 5000 in
private theorem portion33 : Portion 15729492 524288 := by
  exact finish g33_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g34_0 := interval 18875220 6291883 9437615 19 524288 15544

set_option maxRecDepth 5000 in
private theorem portion34 : Portion 18875220 524288 := by
  exact finish g34_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g35_0 := interval 22020948 7864747 11010479 19 524288 15292

set_option maxRecDepth 5000 in
private theorem portion35 : Portion 22020948 524288 := by
  exact finish g35_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g36_0 := interval 25166676 9437611 12583343 19 524288 15091

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g36_1 := interval 25166676 6291883 15729071 19 524288 15238

set_option maxRecDepth 5000 in
private theorem portion36 : Portion 25166676 524288 := by
  exact finish (join g36_1.down g36_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g37_0 := interval 28312404 11010475 14156207 19 524288 14782

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g37_1 := interval 28312404 7864747 17301935 19 524288 14974

set_option maxRecDepth 5000 in
private theorem portion37 : Portion 28312404 524288 := by
  exact finish (join g37_1.down g37_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g38_0 := interval 31458132 12583339 15729071 19 524288 14652

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g38_1 := interval 31458132 9437611 18874799 19 524288 14731

set_option maxRecDepth 5000 in
private theorem portion38 : Portion 31458132 524288 := by
  exact finish (join g38_1.down g38_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g39_0 := interval 34603860 14156203 17301935 19 524288 14500

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g39_1 := interval 34603860 11010475 20447663 19 524288 14514

set_option maxRecDepth 5000 in
private theorem portion39 : Portion 34603860 524288 := by
  exact finish (join g39_1.down g39_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g40_0 := interval 37749588 15729067 18874799 19 524288 14317

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g40_1 := interval 37749588 12583339 22020527 19 524288 14399

set_option maxRecDepth 5000 in
private theorem portion40 : Portion 37749588 524288 := by
  exact finish (join g40_1.down g40_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g41_0 := interval 40895316 17301931 20447663 19 524288 14225

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g41_1 := interval 40895316 14156203 23593391 19 524288 14298

set_option maxRecDepth 5000 in
private theorem portion41 : Portion 40895316 524288 := by
  exact finish (join g41_1.down g41_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g42_0 := interval 44041044 18874795 22020527 19 524288 14133

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g42_1 := interval 44041044 15729067 25166255 19 524288 14189

set_option maxRecDepth 5000 in
private theorem portion42 : Portion 44041044 524288 := by
  exact finish (join g42_1.down g42_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g43_0 := interval 47186772 20447659 23593391 19 524288 13991

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g43_1 := interval 47186772 17301931 26739119 19 524288 14052

set_option maxRecDepth 5000 in
private theorem portion43 : Portion 47186772 524288 := by
  exact finish (join g43_1.down g43_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g44_0 := interval 50332500 22020523 25166255 19 524288 13899

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g44_1 := interval 50332500 18874795 28311983 19 524288 13934

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g44_2 := interval 50332500 15729067 31457711 19 524288 13960

set_option maxRecDepth 5000 in
private theorem portion44 : Portion 50332500 524288 := by
  exact finish (join g44_2.down (join g44_1.down g44_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g45_0 := interval 53478228 23593387 26739119 19 524288 13884

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g45_1 := interval 53478228 20447659 29884847 19 524288 13825

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g45_2 := interval 53478228 17301931 33030575 19 524288 13878

set_option maxRecDepth 5000 in
private theorem portion45 : Portion 53478228 524288 := by
  exact finish (join g45_2.down (join g45_1.down g45_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g46_0 := interval 56623956 25166251 28311983 19 524288 13690

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g46_1 := interval 56623956 22020523 31457711 19 524288 13727

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g46_2 := interval 56623956 18874795 34603439 19 524288 13840

set_option maxRecDepth 5000 in
private theorem portion46 : Portion 56623956 524288 := by
  exact finish (join g46_2.down (join g46_1.down g46_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g47_0 := interval 59769684 26739115 29884847 19 524288 13564

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g47_1 := interval 59769684 23593387 33030575 19 524288 13636

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g47_2 := interval 59769684 20447659 36176303 19 524288 13708

set_option maxRecDepth 5000 in
private theorem portion47 : Portion 59769684 524288 := by
  exact finish (join g47_2.down (join g47_1.down g47_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g48_0 := interval 62915412 28311979 31457711 19 524288 13493

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g48_1 := interval 62915412 25166251 34603439 19 524288 13601

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g48_2 := interval 62915412 22020523 37749167 19 524288 13578

set_option maxRecDepth 5000 in
private theorem portion48 : Portion 62915412 524288 := by
  exact finish (join g48_2.down (join g48_1.down g48_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g49_0 := interval 66061140 29884843 33030575 19 524288 13447

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g49_1 := interval 66061140 26739115 36176303 19 524288 13476

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g49_2 := interval 66061140 23593387 39322031 19 524288 13526

set_option maxRecDepth 5000 in
private theorem portion49 : Portion 66061140 524288 := by
  exact finish (join g49_2.down (join g49_1.down g49_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g50_0 := interval 69206868 31457707 34603439 19 524288 13396

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g50_1 := interval 69206868 28311979 37749167 19 524288 13376

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g50_2 := interval 69206868 25166251 40894895 19 524288 13421

set_option maxRecDepth 5000 in
private theorem portion50 : Portion 69206868 524288 := by
  exact finish (join g50_2.down (join g50_1.down g50_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g51_0 := interval 72352596 33030571 36176303 19 524288 13291

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g51_1 := interval 72352596 29884843 39322031 19 524288 13327

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g51_2 := interval 72352596 26739115 42467759 19 524288 13325

set_option maxRecDepth 5000 in
private theorem portion51 : Portion 72352596 524288 := by
  exact finish (join g51_2.down (join g51_1.down g51_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g52_0 := interval 75498324 34603435 37749167 19 524288 13280

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g52_1 := interval 75498324 31457707 40894895 19 524288 13309

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g52_2 := interval 75498324 28311979 44040623 19 524288 13253

set_option maxRecDepth 5000 in
private theorem portion52 : Portion 75498324 524288 := by
  exact finish (join g52_2.down (join g52_1.down g52_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g53_0 := interval 78644052 36176299 39322031 19 524288 13198

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g53_1 := interval 78644052 33030571 42467759 19 524288 13214

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g53_2 := interval 78644052 29884843 45613487 19 524288 13212

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g53_3 := interval 78644052 26739115 48759215 19 524288 13269

set_option maxRecDepth 5000 in
private theorem portion53 : Portion 78644052 524288 := by
  exact finish (join g53_3.down (join g53_2.down (join g53_1.down g53_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g54_0 := interval 81789780 37749163 40894895 19 524288 13168

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g54_1 := interval 81789780 34603435 44040623 19 524288 13125

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g54_2 := interval 81789780 31457707 47186351 19 524288 13158

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g54_3 := interval 81789780 28311979 50332079 19 524288 13184

set_option maxRecDepth 5000 in
private theorem portion54 : Portion 81789780 524288 := by
  exact finish (join g54_3.down (join g54_2.down (join g54_1.down g54_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g55_0 := interval 84935508 39322027 42467759 19 524288 13071

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g55_1 := interval 84935508 36176299 45613487 19 524288 13115

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g55_2 := interval 84935508 33030571 48759215 19 524288 13110

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g55_3 := interval 84935508 29884843 51904943 19 524288 13152

set_option maxRecDepth 5000 in
private theorem portion55 : Portion 84935508 524288 := by
  exact finish (join g55_3.down (join g55_2.down (join g55_1.down g55_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g56_0 := interval 88081236 40894891 44040623 19 524288 12984

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g56_1 := interval 88081236 37749163 47186351 19 524288 13058

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g56_2 := interval 88081236 34603435 50332079 19 524288 13028

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g56_3 := interval 88081236 31457707 53477807 19 524288 13104

set_option maxRecDepth 5000 in
private theorem portion56 : Portion 88081236 524288 := by
  exact finish (join g56_3.down (join g56_2.down (join g56_1.down g56_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g57_0 := interval 91226964 42467755 45613487 19 524288 12943

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g57_1 := interval 91226964 39322027 48759215 19 524288 12861

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g57_2 := interval 91226964 36176299 51904943 19 524288 13057

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g57_3 := interval 91226964 33030571 55050671 19 524288 12998

set_option maxRecDepth 5000 in
private theorem portion57 : Portion 91226964 524288 := by
  exact finish (join g57_3.down (join g57_2.down (join g57_1.down g57_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g58_0 := interval 94372692 44040619 47186351 19 524288 12950

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g58_1 := interval 94372692 40894891 50332079 19 524288 12907

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g58_2 := interval 94372692 37749163 53477807 19 524288 12941

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g58_3 := interval 94372692 34603435 56623535 19 524288 12949

set_option maxRecDepth 5000 in
private theorem portion58 : Portion 94372692 524288 := by
  exact finish (join g58_3.down (join g58_2.down (join g58_1.down g58_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g59_0 := interval 97518420 45613483 48759215 19 413597 12867

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g59_1 := interval 97518420 42467755 51904943 19 413597 12896

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g59_2 := interval 97518420 39322027 55050671 19 413597 12880

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g59_3 := interval 97518420 36176299 58196399 19 413597 12921

set_option maxRecDepth 5000 in
private theorem portion59 : Portion 97518420 413597 := by
  exact finish (join g59_3.down (join g59_2.down (join g59_1.down g59_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g60_0 := interval 50006 12715 25009 11 2048 135

set_option maxRecDepth 5000 in
private theorem portion60 : Portion 50006 2048 := by
  exact finish g60_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g61_0 := interval 62294 18859 31153 11 2048 127

set_option maxRecDepth 5000 in
private theorem portion61 : Portion 62294 2048 := by
  exact finish g61_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g62_0 := interval 74582 25003 37297 11 2048 122

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g62_1 := interval 74582 12715 49585 11 2048 121

set_option maxRecDepth 5000 in
private theorem portion62 : Portion 74582 2048 := by
  exact finish (join g62_1.down g62_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g63_0 := interval 86870 31147 43441 11 2048 118

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g63_1 := interval 86870 18859 55729 11 2048 117

set_option maxRecDepth 5000 in
private theorem portion63 : Portion 86870 2048 := by
  exact finish (join g63_1.down g63_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g64_0 := interval 99158 25003 49585 12 4096 242

set_option maxRecDepth 5000 in
private theorem portion64 : Portion 99158 4096 := by
  exact finish g64_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g65_0 := interval 123734 37291 61873 12 4096 238

set_option maxRecDepth 5000 in
private theorem portion65 : Portion 123734 4096 := by
  exact finish g65_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g66_0 := interval 148310 49579 74161 12 4096 224

set_option maxRecDepth 5000 in
private theorem portion66 : Portion 148310 4096 := by
  exact finish g66_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g67_0 := interval 172886 61867 86449 12 4096 218

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g67_1 := interval 172886 37291 111025 12 4096 224

set_option maxRecDepth 5000 in
private theorem portion67 : Portion 172886 4096 := by
  exact finish (join g67_1.down g67_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g68_0 := interval 197462 49579 98737 13 8192 434

set_option maxRecDepth 5000 in
private theorem portion68 : Portion 197462 8192 := by
  exact finish g68_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g69_0 := interval 246614 74155 123313 13 8192 424

set_option maxRecDepth 5000 in
private theorem portion69 : Portion 246614 8192 := by
  exact finish g69_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g70_0 := interval 295766 98731 147889 13 8192 406

set_option maxRecDepth 5000 in
private theorem portion70 : Portion 295766 8192 := by
  exact finish g70_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g71_0 := interval 344918 123307 172465 13 8192 391

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g71_1 := interval 344918 74155 221617 13 8192 397

set_option maxRecDepth 5000 in
private theorem portion71 : Portion 344918 8192 := by
  exact finish (join g71_1.down g71_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g72_0 := interval 394070 98731 197041 14 16384 802

set_option maxRecDepth 5000 in
private theorem portion72 : Portion 394070 16384 := by
  exact finish g72_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g73_0 := interval 492374 147883 246193 14 16384 762

set_option maxRecDepth 5000 in
private theorem portion73 : Portion 492374 16384 := by
  exact finish g73_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g74_0 := interval 590678 197035 295345 14 16384 747

set_option maxRecDepth 5000 in
private theorem portion74 : Portion 590678 16384 := by
  exact finish g74_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g75_0 := interval 688982 246187 344497 14 16384 724

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g75_1 := interval 688982 147883 442801 14 16384 733

set_option maxRecDepth 5000 in
private theorem portion75 : Portion 688982 16384 := by
  exact finish (join g75_1.down g75_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g76_0 := interval 787286 197035 393649 15 32768 1454

set_option maxRecDepth 5000 in
private theorem portion76 : Portion 787286 32768 := by
  exact finish g76_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g77_0 := interval 983894 295339 491953 15 32768 1413

set_option maxRecDepth 5000 in
private theorem portion77 : Portion 983894 32768 := by
  exact finish g77_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g78_0 := interval 1180502 393643 590257 15 32768 1368

set_option maxRecDepth 5000 in
private theorem portion78 : Portion 1180502 32768 := by
  exact finish g78_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g79_0 := interval 1377110 491947 688561 15 32768 1336

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g79_1 := interval 1377110 295339 885169 15 32768 1368

set_option maxRecDepth 5000 in
private theorem portion79 : Portion 1377110 32768 := by
  exact finish (join g79_1.down g79_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g80_0 := interval 1573718 393643 786865 16 65536 2639

set_option maxRecDepth 5000 in
private theorem portion80 : Portion 1573718 65536 := by
  exact finish g80_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g81_0 := interval 1966934 590251 983473 16 65536 2571

set_option maxRecDepth 5000 in
private theorem portion81 : Portion 1966934 65536 := by
  exact finish g81_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g82_0 := interval 2360150 786859 1180081 16 65536 2517

set_option maxRecDepth 5000 in
private theorem portion82 : Portion 2360150 65536 := by
  exact finish g82_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g83_0 := interval 2753366 983467 1376689 16 65536 2440

set_option maxRecDepth 5000 in
private theorem portion83 : Portion 2753366 65536 := by
  exact finish g83_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g84_0 := interval 3146582 786859 1573297 17 131072 4851

set_option maxRecDepth 5000 in
private theorem portion84 : Portion 3146582 131072 := by
  exact finish g84_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g85_0 := interval 3933014 1180075 1966513 17 131072 4702

set_option maxRecDepth 5000 in
private theorem portion85 : Portion 3933014 131072 := by
  exact finish g85_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g86_0 := interval 4719446 1573291 2359729 17 131072 4602

set_option maxRecDepth 5000 in
private theorem portion86 : Portion 4719446 131072 := by
  exact finish g86_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g87_0 := interval 5505878 1966507 2752945 17 131072 4491

set_option maxRecDepth 5000 in
private theorem portion87 : Portion 5505878 131072 := by
  exact finish g87_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g88_0 := interval 6292310 1573291 3146161 18 262144 8889

set_option maxRecDepth 5000 in
private theorem portion88 : Portion 6292310 262144 := by
  exact finish g88_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g89_0 := interval 7865174 2359723 3932593 18 262144 8614

set_option maxRecDepth 5000 in
private theorem portion89 : Portion 7865174 262144 := by
  exact finish g89_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g90_0 := interval 9438038 3146155 4719025 18 262144 8456

set_option maxRecDepth 5000 in
private theorem portion90 : Portion 9438038 262144 := by
  exact finish g90_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g91_0 := interval 11010902 3932587 5505457 18 262144 8312

set_option maxRecDepth 5000 in
private theorem portion91 : Portion 11010902 262144 := by
  exact finish g91_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g92_0 := interval 12583766 3146155 6291889 19 524288 16379

set_option maxRecDepth 5000 in
private theorem portion92 : Portion 12583766 524288 := by
  exact finish g92_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g93_0 := interval 15729494 4719019 7864753 19 524288 15943

set_option maxRecDepth 5000 in
private theorem portion93 : Portion 15729494 524288 := by
  exact finish g93_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g94_0 := interval 18875222 6291883 9437617 19 524288 15606

set_option maxRecDepth 5000 in
private theorem portion94 : Portion 18875222 524288 := by
  exact finish g94_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g95_0 := interval 22020950 7864747 11010481 19 524288 15208

set_option maxRecDepth 5000 in
private theorem portion95 : Portion 22020950 524288 := by
  exact finish g95_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g96_0 := interval 25166678 9437611 12583345 19 524288 15080

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g96_1 := interval 25166678 6291883 15729073 19 524288 15226

set_option maxRecDepth 5000 in
private theorem portion96 : Portion 25166678 524288 := by
  exact finish (join g96_1.down g96_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g97_0 := interval 28312406 11010475 14156209 19 524288 14842

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g97_1 := interval 28312406 7864747 17301937 19 524288 14984

set_option maxRecDepth 5000 in
private theorem portion97 : Portion 28312406 524288 := by
  exact finish (join g97_1.down g97_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g98_0 := interval 31458134 12583339 15729073 19 524288 14640

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g98_1 := interval 31458134 9437611 18874801 19 524288 14763

set_option maxRecDepth 5000 in
private theorem portion98 : Portion 31458134 524288 := by
  exact finish (join g98_1.down g98_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g99_0 := interval 34603862 14156203 17301937 19 524288 14479

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g99_1 := interval 34603862 11010475 20447665 19 524288 14615

set_option maxRecDepth 5000 in
private theorem portion99 : Portion 34603862 524288 := by
  exact finish (join g99_1.down g99_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g100_0 := interval 37749590 15729067 18874801 19 524288 14372

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g100_1 := interval 37749590 12583339 22020529 19 524288 14403

set_option maxRecDepth 5000 in
private theorem portion100 : Portion 37749590 524288 := by
  exact finish (join g100_1.down g100_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g101_0 := interval 40895318 17301931 20447665 19 524288 14244

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g101_1 := interval 40895318 14156203 23593393 19 524288 14299

set_option maxRecDepth 5000 in
private theorem portion101 : Portion 40895318 524288 := by
  exact finish (join g101_1.down g101_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g102_0 := interval 44041046 18874795 22020529 19 524288 14092

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g102_1 := interval 44041046 15729067 25166257 19 524288 14138

set_option maxRecDepth 5000 in
private theorem portion102 : Portion 44041046 524288 := by
  exact finish (join g102_1.down g102_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g103_0 := interval 47186774 20447659 23593393 19 524288 13987

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g103_1 := interval 47186774 17301931 26739121 19 524288 14031

set_option maxRecDepth 5000 in
private theorem portion103 : Portion 47186774 524288 := by
  exact finish (join g103_1.down g103_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g104_0 := interval 50332502 22020523 25166257 19 524288 13912

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g104_1 := interval 50332502 18874795 28311985 19 524288 13901

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g104_2 := interval 50332502 15729067 31457713 19 524288 13985

set_option maxRecDepth 5000 in
private theorem portion104 : Portion 50332502 524288 := by
  exact finish (join g104_2.down (join g104_1.down g104_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g105_0 := interval 53478230 23593387 26739121 19 524288 13810

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g105_1 := interval 53478230 20447659 29884849 19 524288 13849

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g105_2 := interval 53478230 17301931 33030577 19 524288 13848

set_option maxRecDepth 5000 in
private theorem portion105 : Portion 53478230 524288 := by
  exact finish (join g105_2.down (join g105_1.down g105_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g106_0 := interval 56623958 25166251 28311985 19 524288 13703

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g106_1 := interval 56623958 22020523 31457713 19 524288 13709

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g106_2 := interval 56623958 18874795 34603441 19 524288 13779

set_option maxRecDepth 5000 in
private theorem portion106 : Portion 56623958 524288 := by
  exact finish (join g106_2.down (join g106_1.down g106_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g107_0 := interval 59769686 26739115 29884849 19 524288 13591

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g107_1 := interval 59769686 23593387 33030577 19 524288 13652

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g107_2 := interval 59769686 20447659 36176305 19 524288 13688

set_option maxRecDepth 5000 in
private theorem portion107 : Portion 59769686 524288 := by
  exact finish (join g107_2.down (join g107_1.down g107_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g108_0 := interval 62915414 28311979 31457713 19 524288 13518

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g108_1 := interval 62915414 25166251 34603441 19 524288 13565

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g108_2 := interval 62915414 22020523 37749169 19 524288 13609

set_option maxRecDepth 5000 in
private theorem portion108 : Portion 62915414 524288 := by
  exact finish (join g108_2.down (join g108_1.down g108_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g109_0 := interval 66061142 29884843 33030577 19 524288 13475

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g109_1 := interval 66061142 26739115 36176305 19 524288 13459

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g109_2 := interval 66061142 23593387 39322033 19 524288 13499

set_option maxRecDepth 5000 in
private theorem portion109 : Portion 66061142 524288 := by
  exact finish (join g109_2.down (join g109_1.down g109_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g110_0 := interval 69206870 31457707 34603441 19 524288 13400

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g110_1 := interval 69206870 28311979 37749169 19 524288 13390

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g110_2 := interval 69206870 25166251 40894897 19 524288 13445

set_option maxRecDepth 5000 in
private theorem portion110 : Portion 69206870 524288 := by
  exact finish (join g110_2.down (join g110_1.down g110_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g111_0 := interval 72352598 33030571 36176305 19 524288 13315

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g111_1 := interval 72352598 29884843 39322033 19 524288 13349

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g111_2 := interval 72352598 26739115 42467761 19 524288 13363

set_option maxRecDepth 5000 in
private theorem portion111 : Portion 72352598 524288 := by
  exact finish (join g111_2.down (join g111_1.down g111_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g112_0 := interval 75498326 34603435 37749169 19 524288 13183

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g112_1 := interval 75498326 31457707 40894897 19 524288 13291

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g112_2 := interval 75498326 28311979 44040625 19 524288 13289

set_option maxRecDepth 5000 in
private theorem portion112 : Portion 75498326 524288 := by
  exact finish (join g112_2.down (join g112_1.down g112_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g113_0 := interval 78644054 36176299 39322033 19 524288 13200

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g113_1 := interval 78644054 33030571 42467761 19 524288 13143

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g113_2 := interval 78644054 29884843 45613489 19 524288 13228

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g113_3 := interval 78644054 26739115 48759217 19 524288 13213

set_option maxRecDepth 5000 in
private theorem portion113 : Portion 78644054 524288 := by
  exact finish (join g113_3.down (join g113_2.down (join g113_1.down g113_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g114_0 := interval 81789782 37749163 40894897 19 524288 13165

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g114_1 := interval 81789782 34603435 44040625 19 524288 13176

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g114_2 := interval 81789782 31457707 47186353 19 524288 13167

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g114_3 := interval 81789782 28311979 50332081 19 524288 13132

set_option maxRecDepth 5000 in
private theorem portion114 : Portion 81789782 524288 := by
  exact finish (join g114_3.down (join g114_2.down (join g114_1.down g114_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g115_0 := interval 84935510 39322027 42467761 19 524288 13083

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g115_1 := interval 84935510 36176299 45613489 19 524288 13152

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g115_2 := interval 84935510 33030571 48759217 19 524288 13075

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g115_3 := interval 84935510 29884843 51904945 19 524288 13149

set_option maxRecDepth 5000 in
private theorem portion115 : Portion 84935510 524288 := by
  exact finish (join g115_3.down (join g115_2.down (join g115_1.down g115_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g116_0 := interval 88081238 40894891 44040625 19 524288 13022

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g116_1 := interval 88081238 37749163 47186353 19 524288 13085

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g116_2 := interval 88081238 34603435 50332081 19 524288 13020

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g116_3 := interval 88081238 31457707 53477809 19 524288 13103

set_option maxRecDepth 5000 in
private theorem portion116 : Portion 88081238 524288 := by
  exact finish (join g116_3.down (join g116_2.down (join g116_1.down g116_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g117_0 := interval 91226966 42467755 45613489 19 524288 12988

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g117_1 := interval 91226966 39322027 48759217 19 524288 12955

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g117_2 := interval 91226966 36176299 51904945 19 524288 13016

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g117_3 := interval 91226966 33030571 55050673 19 524288 13038

set_option maxRecDepth 5000 in
private theorem portion117 : Portion 91226966 524288 := by
  exact finish (join g117_3.down (join g117_2.down (join g117_1.down g117_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g118_0 := interval 94372694 44040619 47186353 19 524288 12980

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g118_1 := interval 94372694 40894891 50332081 19 524288 12899

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g118_2 := interval 94372694 37749163 53477809 19 524288 12936

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g118_3 := interval 94372694 34603435 56623537 19 524288 12949

set_option maxRecDepth 5000 in
private theorem portion118 : Portion 94372694 524288 := by
  exact finish (join g118_3.down (join g118_2.down (join g118_1.down g118_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g119_0 := interval 97518422 45613483 48759217 19 413597 12902

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g119_1 := interval 97518422 42467755 51904945 19 413597 12875

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g119_2 := interval 97518422 39322027 55050673 19 413597 12901

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g119_3 := interval 97518422 36176299 58196401 19 413597 12949

set_option maxRecDepth 5000 in
private theorem portion119 : Portion 97518422 413597 := by
  exact finish (join g119_3.down (join g119_2.down (join g119_1.down g119_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g120_0 := interval 50002 12713 25007 11 2048 132

set_option maxRecDepth 5000 in
private theorem portion120 : Portion 50002 2048 := by
  exact finish g120_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g121_0 := interval 62290 18857 31151 11 2048 126

set_option maxRecDepth 5000 in
private theorem portion121 : Portion 62290 2048 := by
  exact finish g121_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g122_0 := interval 74578 25001 37295 11 2048 124

set_option maxRecDepth 5000 in
private theorem portion122 : Portion 74578 2048 := by
  exact finish g122_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g123_0 := interval 86866 31145 43439 11 2048 121

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g123_1 := interval 86866 18857 55727 11 2048 123

set_option maxRecDepth 5000 in
private theorem portion123 : Portion 86866 2048 := by
  exact finish (join g123_1.down g123_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g124_0 := interval 99154 25001 49583 12 4096 250

set_option maxRecDepth 5000 in
private theorem portion124 : Portion 99154 4096 := by
  exact finish g124_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g125_0 := interval 123730 37289 61871 12 4096 218

set_option maxRecDepth 5000 in
private theorem portion125 : Portion 123730 4096 := by
  exact finish g125_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g126_0 := interval 148306 49577 74159 12 4096 220

set_option maxRecDepth 5000 in
private theorem portion126 : Portion 148306 4096 := by
  exact finish g126_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g127_0 := interval 172882 61865 86447 12 4096 221

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g127_1 := interval 172882 37289 111023 12 4096 223

set_option maxRecDepth 5000 in
private theorem portion127 : Portion 172882 4096 := by
  exact finish (join g127_1.down g127_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g128_0 := interval 197458 49577 98735 13 8192 432

set_option maxRecDepth 5000 in
private theorem portion128 : Portion 197458 8192 := by
  exact finish g128_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g129_0 := interval 246610 74153 123311 13 8192 425

set_option maxRecDepth 5000 in
private theorem portion129 : Portion 246610 8192 := by
  exact finish g129_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g130_0 := interval 295762 98729 147887 13 8192 409

set_option maxRecDepth 5000 in
private theorem portion130 : Portion 295762 8192 := by
  exact finish g130_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g131_0 := interval 344914 123305 172463 13 8192 403

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g131_1 := interval 344914 74153 221615 13 8192 409

set_option maxRecDepth 5000 in
private theorem portion131 : Portion 344914 8192 := by
  exact finish (join g131_1.down g131_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g132_0 := interval 394066 98729 197039 14 16384 801

set_option maxRecDepth 5000 in
private theorem portion132 : Portion 394066 16384 := by
  exact finish g132_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g133_0 := interval 492370 147881 246191 14 16384 772

set_option maxRecDepth 5000 in
private theorem portion133 : Portion 492370 16384 := by
  exact finish g133_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g134_0 := interval 590674 197033 295343 14 16384 756

set_option maxRecDepth 5000 in
private theorem portion134 : Portion 590674 16384 := by
  exact finish g134_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g135_0 := interval 688978 246185 344495 14 16384 730

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g135_1 := interval 688978 147881 442799 14 16384 746

set_option maxRecDepth 5000 in
private theorem portion135 : Portion 688978 16384 := by
  exact finish (join g135_1.down g135_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g136_0 := interval 787282 197033 393647 15 32768 1447

set_option maxRecDepth 5000 in
private theorem portion136 : Portion 787282 32768 := by
  exact finish g136_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g137_0 := interval 983890 295337 491951 15 32768 1404

set_option maxRecDepth 5000 in
private theorem portion137 : Portion 983890 32768 := by
  exact finish g137_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g138_0 := interval 1180498 393641 590255 15 32768 1361

set_option maxRecDepth 5000 in
private theorem portion138 : Portion 1180498 32768 := by
  exact finish g138_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g139_0 := interval 1377106 491945 688559 15 32768 1327

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g139_1 := interval 1377106 295337 885167 15 32768 1363

set_option maxRecDepth 5000 in
private theorem portion139 : Portion 1377106 32768 := by
  exact finish (join g139_1.down g139_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g140_0 := interval 1573714 393641 786863 16 65536 2668

set_option maxRecDepth 5000 in
private theorem portion140 : Portion 1573714 65536 := by
  exact finish g140_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g141_0 := interval 1966930 590249 983471 16 65536 2569

set_option maxRecDepth 5000 in
private theorem portion141 : Portion 1966930 65536 := by
  exact finish g141_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g142_0 := interval 2360146 786857 1180079 16 65536 2509

set_option maxRecDepth 5000 in
private theorem portion142 : Portion 2360146 65536 := by
  exact finish g142_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g143_0 := interval 2753362 983465 1376687 16 65536 2473

set_option maxRecDepth 5000 in
private theorem portion143 : Portion 2753362 65536 := by
  exact finish g143_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g144_0 := interval 3146578 786857 1573295 17 131072 4876

set_option maxRecDepth 5000 in
private theorem portion144 : Portion 3146578 131072 := by
  exact finish g144_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g145_0 := interval 3933010 1180073 1966511 17 131072 4689

set_option maxRecDepth 5000 in
private theorem portion145 : Portion 3933010 131072 := by
  exact finish g145_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g146_0 := interval 4719442 1573289 2359727 17 131072 4584

set_option maxRecDepth 5000 in
private theorem portion146 : Portion 4719442 131072 := by
  exact finish g146_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g147_0 := interval 5505874 1966505 2752943 17 131072 4489

set_option maxRecDepth 5000 in
private theorem portion147 : Portion 5505874 131072 := by
  exact finish g147_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g148_0 := interval 6292306 1573289 3146159 18 262144 8938

set_option maxRecDepth 5000 in
private theorem portion148 : Portion 6292306 262144 := by
  exact finish g148_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g149_0 := interval 7865170 2359721 3932591 18 262144 8661

set_option maxRecDepth 5000 in
private theorem portion149 : Portion 7865170 262144 := by
  exact finish g149_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g150_0 := interval 9438034 3146153 4719023 18 262144 8469

set_option maxRecDepth 5000 in
private theorem portion150 : Portion 9438034 262144 := by
  exact finish g150_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g151_0 := interval 11010898 3932585 5505455 18 262144 8309

set_option maxRecDepth 5000 in
private theorem portion151 : Portion 11010898 262144 := by
  exact finish g151_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g152_0 := interval 12583762 3146153 6291887 19 524288 16412

set_option maxRecDepth 5000 in
private theorem portion152 : Portion 12583762 524288 := by
  exact finish g152_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g153_0 := interval 15729490 4719017 7864751 19 524288 15950

set_option maxRecDepth 5000 in
private theorem portion153 : Portion 15729490 524288 := by
  exact finish g153_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g154_0 := interval 18875218 6291881 9437615 19 524288 15594

set_option maxRecDepth 5000 in
private theorem portion154 : Portion 18875218 524288 := by
  exact finish g154_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g155_0 := interval 22020946 7864745 11010479 19 524288 15315

set_option maxRecDepth 5000 in
private theorem portion155 : Portion 22020946 524288 := by
  exact finish g155_0.down (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g156_0 := interval 25166674 9437609 12583343 19 524288 15048

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g156_1 := interval 25166674 6291881 15729071 19 524288 15247

set_option maxRecDepth 5000 in
private theorem portion156 : Portion 25166674 524288 := by
  exact finish (join g156_1.down g156_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g157_0 := interval 28312402 11010473 14156207 19 524288 14903

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g157_1 := interval 28312402 7864745 17301935 19 524288 14970

set_option maxRecDepth 5000 in
private theorem portion157 : Portion 28312402 524288 := by
  exact finish (join g157_1.down g157_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g158_0 := interval 31458130 12583337 15729071 19 524288 14677

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g158_1 := interval 31458130 9437609 18874799 19 524288 14696

set_option maxRecDepth 5000 in
private theorem portion158 : Portion 31458130 524288 := by
  exact finish (join g158_1.down g158_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g159_0 := interval 34603858 14156201 17301935 19 524288 14531

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g159_1 := interval 34603858 11010473 20447663 19 524288 14620

set_option maxRecDepth 5000 in
private theorem portion159 : Portion 34603858 524288 := by
  exact finish (join g159_1.down g159_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g160_0 := interval 37749586 15729065 18874799 19 524288 14374

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g160_1 := interval 37749586 12583337 22020527 19 524288 14463

set_option maxRecDepth 5000 in
private theorem portion160 : Portion 37749586 524288 := by
  exact finish (join g160_1.down g160_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g161_0 := interval 40895314 17301929 20447663 19 524288 14198

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g161_1 := interval 40895314 14156201 23593391 19 524288 14285

set_option maxRecDepth 5000 in
private theorem portion161 : Portion 40895314 524288 := by
  exact finish (join g161_1.down g161_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g162_0 := interval 44041042 18874793 22020527 19 524288 14026

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g162_1 := interval 44041042 15729065 25166255 19 524288 14204

set_option maxRecDepth 5000 in
private theorem portion162 : Portion 44041042 524288 := by
  exact finish (join g162_1.down g162_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g163_0 := interval 47186770 20447657 23593391 19 524288 14004

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g163_1 := interval 47186770 17301929 26739119 19 524288 14087

set_option maxRecDepth 5000 in
private theorem portion163 : Portion 47186770 524288 := by
  exact finish (join g163_1.down g163_0.down (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g164_0 := interval 50332498 22020521 25166255 19 524288 13909

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g164_1 := interval 50332498 18874793 28311983 19 524288 13927

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g164_2 := interval 50332498 15729065 31457711 19 524288 13969

set_option maxRecDepth 5000 in
private theorem portion164 : Portion 50332498 524288 := by
  exact finish (join g164_2.down (join g164_1.down g164_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g165_0 := interval 53478226 23593385 26739119 19 524288 13845

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g165_1 := interval 53478226 20447657 29884847 19 524288 13803

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g165_2 := interval 53478226 17301929 33030575 19 524288 13887

set_option maxRecDepth 5000 in
private theorem portion165 : Portion 53478226 524288 := by
  exact finish (join g165_2.down (join g165_1.down g165_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g166_0 := interval 56623954 25166249 28311983 19 524288 13722

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g166_1 := interval 56623954 22020521 31457711 19 524288 13710

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g166_2 := interval 56623954 18874793 34603439 19 524288 13796

set_option maxRecDepth 5000 in
private theorem portion166 : Portion 56623954 524288 := by
  exact finish (join g166_2.down (join g166_1.down g166_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g167_0 := interval 59769682 26739113 29884847 19 524288 13616

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g167_1 := interval 59769682 23593385 33030575 19 524288 13622

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g167_2 := interval 59769682 20447657 36176303 19 524288 13726

set_option maxRecDepth 5000 in
private theorem portion167 : Portion 59769682 524288 := by
  exact finish (join g167_2.down (join g167_1.down g167_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g168_0 := interval 62915410 28311977 31457711 19 524288 13542

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g168_1 := interval 62915410 25166249 34603439 19 524288 13596

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g168_2 := interval 62915410 22020521 37749167 19 524288 13602

set_option maxRecDepth 5000 in
private theorem portion168 : Portion 62915410 524288 := by
  exact finish (join g168_2.down (join g168_1.down g168_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g169_0 := interval 66061138 29884841 33030575 19 524288 13510

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g169_1 := interval 66061138 26739113 36176303 19 524288 13500

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g169_2 := interval 66061138 23593385 39322031 19 524288 13528

set_option maxRecDepth 5000 in
private theorem portion169 : Portion 66061138 524288 := by
  exact finish (join g169_2.down (join g169_1.down g169_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g170_0 := interval 69206866 31457705 34603439 19 524288 13394

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g170_1 := interval 69206866 28311977 37749167 19 524288 13403

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g170_2 := interval 69206866 25166249 40894895 19 524288 13452

set_option maxRecDepth 5000 in
private theorem portion170 : Portion 69206866 524288 := by
  exact finish (join g170_2.down (join g170_1.down g170_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g171_0 := interval 72352594 33030569 36176303 19 524288 13332

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g171_1 := interval 72352594 29884841 39322031 19 524288 13355

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g171_2 := interval 72352594 26739113 42467759 19 524288 13321

set_option maxRecDepth 5000 in
private theorem portion171 : Portion 72352594 524288 := by
  exact finish (join g171_2.down (join g171_1.down g171_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g172_0 := interval 75498322 34603433 37749167 19 524288 13237

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g172_1 := interval 75498322 31457705 40894895 19 524288 13288

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g172_2 := interval 75498322 28311977 44040623 19 524288 13316

set_option maxRecDepth 5000 in
private theorem portion172 : Portion 75498322 524288 := by
  exact finish (join g172_2.down (join g172_1.down g172_0.down (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g173_0 := interval 78644050 36176297 39322031 19 524288 13181

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g173_1 := interval 78644050 33030569 42467759 19 524288 13170

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g173_2 := interval 78644050 29884841 45613487 19 524288 13272

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g173_3 := interval 78644050 26739113 48759215 19 524288 13265

set_option maxRecDepth 5000 in
private theorem portion173 : Portion 78644050 524288 := by
  exact finish (join g173_3.down (join g173_2.down (join g173_1.down g173_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g174_0 := interval 81789778 37749161 40894895 19 524288 13167

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g174_1 := interval 81789778 34603433 44040623 19 524288 13104

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g174_2 := interval 81789778 31457705 47186351 19 524288 13141

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g174_3 := interval 81789778 28311977 50332079 19 524288 13248

set_option maxRecDepth 5000 in
private theorem portion174 : Portion 81789778 524288 := by
  exact finish (join g174_3.down (join g174_2.down (join g174_1.down g174_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g175_0 := interval 84935506 39322025 42467759 19 524288 13062

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g175_1 := interval 84935506 36176297 45613487 19 524288 13105

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g175_2 := interval 84935506 33030569 48759215 19 524288 13075

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g175_3 := interval 84935506 29884841 51904943 19 524288 13192

set_option maxRecDepth 5000 in
private theorem portion175 : Portion 84935506 524288 := by
  exact finish (join g175_3.down (join g175_2.down (join g175_1.down g175_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g176_0 := interval 88081234 40894889 44040623 19 524288 13009

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g176_1 := interval 88081234 37749161 47186351 19 524288 13061

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g176_2 := interval 88081234 34603433 50332079 19 524288 13060

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g176_3 := interval 88081234 31457705 53477807 19 524288 13041

set_option maxRecDepth 5000 in
private theorem portion176 : Portion 88081234 524288 := by
  exact finish (join g176_3.down (join g176_2.down (join g176_1.down g176_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g177_0 := interval 91226962 42467753 45613487 19 524288 12963

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g177_1 := interval 91226962 39322025 48759215 19 524288 12978

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g177_2 := interval 91226962 36176297 51904943 19 524288 13055

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g177_3 := interval 91226962 33030569 55050671 19 524288 13014

set_option maxRecDepth 5000 in
private theorem portion177 : Portion 91226962 524288 := by
  exact finish (join g177_3.down (join g177_2.down (join g177_1.down g177_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g178_0 := interval 94372690 44040617 47186351 19 524288 12867

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g178_1 := interval 94372690 40894889 50332079 19 524288 12931

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g178_2 := interval 94372690 37749161 53477807 19 524288 12987

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g178_3 := interval 94372690 34603433 56623535 19 524288 12954

set_option maxRecDepth 5000 in
private theorem portion178 : Portion 94372690 524288 := by
  exact finish (join g178_3.down (join g178_2.down (join g178_1.down g178_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g179_0 := interval 97518418 45613481 48759215 19 413598 12859

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g179_1 := interval 97518418 42467753 51904943 19 413598 12889

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g179_2 := interval 97518418 39322025 55050671 19 413598 12889

set_option maxRecDepth 40000 in
set_option maxHeartbeats 24000000 in
private def g179_3 := interval 97518418 36176297 58196399 19 413598 12827

set_option maxRecDepth 5000 in
private theorem portion179 : Portion 97518418 413598 := by
  exact finish (join g179_3.down (join g179_2.down (join g179_1.down g179_0.down (by decide)) (by decide)) (by decide)) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem all50002 : Portion 50002 16658334 :=
  (append (append (append (append (append portion120
    (append portion121
    portion122))
    (append (append portion123
    portion124)
    (append portion125
    portion126)))
    (append (append (append portion127
    portion128)
    (append portion129
    portion130))
    (append (append portion131
    portion132)
    (append portion133
    portion134))))
    (append (append (append portion135
    (append portion136
    portion137))
    (append (append portion138
    portion139)
    (append portion140
    portion141)))
    (append (append (append portion142
    portion143)
    (append portion144
    portion145))
    (append (append portion146
    portion147)
    (append portion148
    portion149)))))
    (append (append (append (append portion150
    (append portion151
    portion152))
    (append (append portion153
    portion154)
    (append portion155
    portion156)))
    (append (append (append portion157
    portion158)
    (append portion159
    portion160))
    (append (append portion161
    portion162)
    (append portion163
    portion164))))
    (append (append (append portion165
    (append portion166
    portion167))
    (append (append portion168
    portion169)
    (append portion170
    portion171)))
    (append (append (append portion172
    portion173)
    (append portion174
    portion175))
    (append (append portion176
    portion177)
    (append portion178
    portion179))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem all50004 : Portion 50004 16658333 :=
  (append (append (append (append (append portion0
    (append portion1
    portion2))
    (append (append portion3
    portion4)
    (append portion5
    portion6)))
    (append (append (append portion7
    portion8)
    (append portion9
    portion10))
    (append (append portion11
    portion12)
    (append portion13
    portion14))))
    (append (append (append portion15
    (append portion16
    portion17))
    (append (append portion18
    portion19)
    (append portion20
    portion21)))
    (append (append (append portion22
    portion23)
    (append portion24
    portion25))
    (append (append portion26
    portion27)
    (append portion28
    portion29)))))
    (append (append (append (append portion30
    (append portion31
    portion32))
    (append (append portion33
    portion34)
    (append portion35
    portion36)))
    (append (append (append portion37
    portion38)
    (append portion39
    portion40))
    (append (append portion41
    portion42)
    (append portion43
    portion44))))
    (append (append (append portion45
    (append portion46
    portion47))
    (append (append portion48
    portion49)
    (append portion50
    portion51)))
    (append (append (append portion52
    portion53)
    (append portion54
    portion55))
    (append (append portion56
    portion57)
    (append portion58
    portion59))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem all50006 : Portion 50006 16658333 :=
  (append (append (append (append (append portion60
    (append portion61
    portion62))
    (append (append portion63
    portion64)
    (append portion65
    portion66)))
    (append (append (append portion67
    portion68)
    (append portion69
    portion70))
    (append (append portion71
    portion72)
    (append portion73
    portion74))))
    (append (append (append portion75
    (append portion76
    portion77))
    (append (append portion78
    portion79)
    (append portion80
    portion81)))
    (append (append (append portion82
    portion83)
    (append portion84
    portion85))
    (append (append portion86
    portion87)
    (append portion88
    portion89)))))
    (append (append (append (append portion90
    (append portion91
    portion92))
    (append (append portion93
    portion94)
    (append portion95
    portion96)))
    (append (append (append portion97
    portion98)
    (append portion99
    portion100))
    (append (append portion101
    portion102)
    (append portion103
    portion104))))
    (append (append (append portion105
    (append portion106
    portion107))
    (append (append portion108
    portion109)
    (append portion110
    portion111)))
    (append (append (append portion112
    portion113)
    (append portion114
    portion115))
    (append (append portion116
    portion117)
    (append portion118
    portion119))))))

theorem complete (n : ℕ) (hl : 50000 < n) (hu : n ≤ 100000000) (he : Even n) :
    (3:ℝ)/10 * n < energy n := by
  rw [Nat.even_iff] at he
  have hs : n%6=4 ∨ n%6=0 ∨ n%6=2 := by
    have := Nat.mod_lt n (by decide : 0 < 6)
    interval_cases h : n%6 <;> omega
  rcases hs with h|h|h
  · have e : n = 50002+6*((n-50002)/6) := by omega
    rw [e]
    exact all50002 _ (by omega) (by omega)
  · have e : n = 50004+6*((n-50004)/6) := by omega
    rw [e]
    exact all50004 _ (by omega) (by omega)
  · have e : n = 50006+6*((n-50006)/6) := by omega
    rw [e]
    exact all50006 _ (by omega) (by omega)

end GoldbachConv

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R3_H1_R2.H3 := by
  intro n hn hu he
  exact GoldbachConv.complete n hn hu he
