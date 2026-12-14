import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# The finite signed Möbius tail for binary Goldbach

This proves the finite hypothesis of @chenran818's reduction, for every
even n from 50002 through 1000000. The identity of @nisbenz writes the
tail as a short divisor sum minus a reflected von Mangoldt sum.

Use sixteen intervals. On a ≤ n ≤ b the true integer cutoff D is between
edge a b and edge b a. Include the positive short-divisor terms up to
the upper cutoff and retain the negative terms up to the lower cutoff.
For the reflected term keep the primes, bounding the rest below by zero.
The coprimality condition is removed at a cost bounded by the sum of
the logarithms of the distinct prime divisors of n, times a uniform
bound for the reflected weights.

Integer logarithm bounds in units of 1/256 use leading bits of 256th
powers. Each dyadic range has 64 buckets. A checked sieve selects the
primes and geometric series select the multiples of each divisor.
From 32-bit input digits take only odd arguments into 64-bit digits.
At n = 2j+2 the score comparison is the high bit in digit j of a
difference of natural numbers. The bounds below prevent borrowing or
carrying between digits. Every interval is checked in the kernel.

The earlier computations of @drkang7 and @yxydw98 (notes 909748 and
915904) motivated this verification. The sieve adapts DavidHallgren,
caa1982 and Neal Patel. The packed arithmetic adapts Genbox, as used
in #262498. The leading-bit estimates follow #261781. The logarithmic
prime-factor bound comes from @bigdegenenergy. Source links and licence
notices are included with the proofs.
-/

namespace GoldbachTail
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

theorem pack_and (width count : ℕ) (f g : ℕ → ℕ) (positive : 0 < width)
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

end GoldbachTail

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R1.H2.lean (via LTS Wiki)
/-
The window sieve and population-count correctness proofs are adapted from upstream PR #12751
for A262999, which credits Neal Patel’s A262995Refutation.lean (commit
e0c9810910fd2faa896326257d0a7b95216756cc). The divisor basis, window width, and
certificates in the source have been adapted to the present theta ranges.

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

namespace GoldbachTail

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

/- ## The sieving primes: the primes below `1024` -/

/-- The prime bitmask of `[0, 1024)`, sieved by `2, ..., 31`. -/
def smallSieve : ℕ := sieveW 0 1024 (List.range' 2 30)

theorem testBit_smallSieve {i : ℕ} (hi : i < 1024) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 30, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 1024 → p ∈ List.range' 2 30 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 30, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 1024) _ hall h2, zero_add]

/-- The primes below `1024`. -/
def ds : List ℕ := (List.range 1024).filter (fun p => smallSieve.testBit p)

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 1024 ∧ p.Prime := by
  rw [ds, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨hp, hbit⟩ => ⟨hp, (testBit_smallSieve hp).mp hbit⟩,
    fun ⟨hp, hprime⟩ => ⟨hp, (testBit_smallSieve hp).mpr hprime⟩⟩

/-- Sieving by `ds` is exact below `1024 ^ 2`. -/
def NMax : ℕ := 1024 * 1024

def dsUp (bound : ℕ) : List ℕ := ds.filter (fun d => decide (d * d < bound))

theorem testBit_sieveW_dsUp {lo S bound : ℕ} (hB : bound ≤ NMax) (hN : lo + S ≤ bound) :
    ∀ i < S, (sieveW lo S (dsUp bound)).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ dsUp bound, 0 < d := fun d hd => (mem_ds.mp (List.mem_filter.mp hd).1).2.pos
  have h2 : ∀ d ∈ dsUp bound, 2 ≤ d := fun d hd => (mem_ds.mp (List.mem_filter.mp hd).1).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < bound → p ∈ dsUp bound := by
    intro p hp hpp
    refine List.mem_filter.mpr ⟨mem_ds.mpr ⟨?_, hp⟩, decide_eq_true hpp⟩
    by_contra hbig
    unfold NMax at hB
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < bound) _ hall h2]

end GoldbachTail

namespace GoldbachTail
open Real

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

def fineScale : ℕ := 256 * 1000000
def fineLow (n : ℕ) : ℕ := 693147 * findBits 13 (n^256)
def fineHigh (n : ℕ) : ℕ := 693148 * (findBits 13 (n^256) + 1)

lemma pow_bound {n : ℕ} (h : n < 2^32) (e : ℕ) (he : e ≠ 0) :
    n^e < 2^(32 * e) :=
  lt_of_lt_of_eq (Nat.pow_lt_pow_left h he) (pow_mul 2 32 e).symm

lemma log_bracket (n : ℕ) (hn : 0 < n) (hn' : n ≤ 1048576) :
    (fineLow n : ℝ) ≤ fineScale * log n ∧ fineScale * log n ≤ fineHigh n := by
  have bound : n^256 < 2^(2^13) := by
    have h : n < 2^32 := by omega
    exact pow_bound h 256 (by decide)
  obtain ⟨hlo,hhi⟩ := bracket 13 (n^256) (by positivity) bound
  set u := findBits 13 (n^256)
  have h1 := log_le_log (by positivity : 0 < (2:ℝ)^u)
    (show (2:ℝ)^u ≤ (n:ℝ)^256 by exact_mod_cast hlo)
  have h2 := log_le_log (by positivity : 0 < (n:ℝ)^256)
    (show (n:ℝ)^256 ≤ 2^(u+1) by exact_mod_cast hhi.le)
  rw [log_pow, log_pow] at h1 h2
  have l2 : (693147:ℝ)/1000000 ≤ log 2 := by linarith [log_two_gt_d9]
  have u2 : log 2 ≤ (693148:ℝ)/1000000 := by linarith [log_two_lt_d9]
  have h3 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α := ℝ) u)
  have h4 := mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α := ℝ) (u+1))
  unfold fineLow fineHigh fineScale
  rw [← show findBits 13 (n^256) = u from rfl] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

def low (x : ℕ) : ℕ := min 4096 (fineLow x / 1000000)
def high (x : ℕ) : ℕ := min 4096 (fineHigh x / 1000000 + 1)

/-- All weights are in units of 1/256 of a natural logarithm. -/
lemma log14 {x : ℕ} (hx : 0 < x) (hu : x ≤ 1048576) : log x ≤ 14 := by
  have h := log_le_log (by positivity : 0 < (x:ℝ))
    (show (x:ℝ) ≤ 2^20 by exact_mod_cast hu)
  rw [log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

lemma low_le {x : ℕ} (hx : 0 < x) (hu : x ≤ 1048576) :
    (low x:ℝ) ≤ 256 * log x := by
  have h : low x * 1000000 ≤ fineLow x :=
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have h' : (low x:ℝ) * 1000000 ≤ fineLow x := by exact_mod_cast h
  have h₁ := (log_bracket _ hx hu).1
  norm_num [fineScale] at h₁
  linarith

lemma le_high {x : ℕ} (hx : 0 < x) (hu : x ≤ 1048576) :
    256 * log x ≤ (high x:ℝ) := by
  unfold high
  rw [Nat.cast_min, le_min_iff]
  constructor
  · norm_num
    linarith only [log14 hx hu]
  have h : fineHigh x ≤ (fineHigh x / 1000000 + 1) * 1000000 := by omega
  have h' : (fineHigh x:ℝ) ≤ ((fineHigh x / 1000000 + 1:ℕ):ℝ) * 1000000 := by exact_mod_cast h
  have h₂ := (log_bracket _ hx hu).2
  norm_num [fineScale] at h₂
  linarith

/-- Use one integer lower and upper weight over each dyadic bucket. -/
def endpoint (up : Bool) (a w : ℕ) : ℕ :=
  if up then high (a+w-1) else low a

lemma endpoint_cap (u a w) : endpoint u a w ≤ 4096 := by
  unfold endpoint
  split <;> exact min_le_left _ _

theorem endpoint_bounds {a w p : ℕ} (ha : 0 < a) (h : a ≤ p) (hw : p < a+w)
    (hu : a+w ≤ 1048576) :
    (endpoint false a w:ℝ) ≤ 256 * log p ∧ 256 * log p ≤ endpoint true a w := by
  simp only [endpoint, Bool.false_eq_true, ↓reduceIte]
  constructor
  · exact (low_le ha (by omega)).trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (Nat.cast_le.mpr h)) (by norm_num))
  · refine le_trans ?_ (le_high (by omega) (by omega))
    exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
      (by norm_num)

end GoldbachTail

namespace GoldbachTail

open Finset

def radix : ℕ := 2^32

def dim (k : ℕ) : ℕ := 64*2^k

lemma dim_pow (k) : dim k = 2^(6+k) := by rw [pow_add]; rfl
lemma dim_succ (k) : dim (k+1) = dim k + dim k := by
  rw [dim, dim, pow_succ, ← mul_assoc, mul_two]

lemma pack_congr {f g : ℕ → ℕ} {m b : ℕ} (h : ∀ i < m, f i = g i) :
    pack b m f = pack b m g := by
  unfold pack
  exact sum_congr rfl fun i hi => congrArg (· * b^i) (h _ (mem_range.mp hi))

/-- Repeat each digit 2^k times. -/
def line (k : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => line k f n + (copies 32 (f n) k <<< (32*(n*2^k)))

lemma line_eq (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    line k f n = pack radix (n*2^k) (fun i => f (i/2^k)) := by
  induction n with
  | zero => simp [line, pack]
  | succ n ih =>
    rw [line, ih, Nat.succ_mul n, pack_append, copies_eq, Nat.shiftLeft_eq, pow_mul, mul_comm _ ((2^32)^(n*2^k))]
    refine congrArg (_ + ·) (congrArg (radix ^ (n * 2 ^ k) * ·) (pack_congr ?_))
    intro i hi
    rw [Nat.mul_comm n, Nat.mul_add_div (by positivity : 0 < (2:ℕ)^k), Nat.div_eq_of_lt hi, add_zero]

def stripe (u : Bool) (k i : ℕ) : ℕ := endpoint u ((64+i)*2^k) (2^k)

/-- The low 64 arguments get individual weights. Each subsequent dyadic
range has 64 consecutive buckets, doubling the bucket length each time. -/
def sample (u : Bool) : ℕ → ℕ → ℕ
  | 0, i => endpoint u i 1
  | k+1, i => if i < dim k then sample u k i else stripe u k ((i-dim k)/2^k)

def word (u : Bool) : ℕ → ℕ
  | 0 => line 0 (fun i => endpoint u i 1) 64
  | k+1 => word u k + (line k (stripe u k) 64 <<< (32*dim k))

theorem word_eq (u k) : word u k = pack radix (dim k) (sample u k) := by
  induction k with
  | zero =>
    rw [word, line_eq]
    exact pack_congr (fun i _ => by simp [sample])
  | succ k ih =>
    rw [word, ih, line_eq, dim_succ, pack_append, Nat.shiftLeft_eq, pow_mul,
      mul_comm _ ((2^32)^(dim k))]
    refine congrArg₂ (· + ·) (pack_congr ?_) (congrArg (radix ^ dim k * ·) (pack_congr ?_))
    · intro i hi
      simp only [sample, if_pos hi]
    · intro i _
      rw [sample, if_neg (by omega), Nat.add_sub_cancel_left]

lemma sample_cap (u k i) : sample u k i ≤ 4096 := by
  induction k with
  | zero => exact endpoint_cap _ _ _
  | succ k ih =>
    rw [sample]
    split
    · exact ih
    · exact endpoint_cap _ _ _

lemma sample_bounds {k i : ℕ} (hk : dim k ≤ 1048576) (hi : 0 < i) (hi' : i < dim k) :
    (sample false k i:ℝ) ≤ 256 * Real.log i ∧ 256 * Real.log i ≤ sample true k i := by
  induction k with
  | zero => exact endpoint_bounds hi le_rfl (by omega) (by omega)
  | succ k ih =>
    rw [dim_succ] at hi' hk
    rw [sample, sample]
    split_ifs with h
    · exact ih (by omega) h
    set r := (i - dim k)/2^k
    have hw : 0 < (2:ℕ)^k := by positivity
    have h₁ : r*2^k ≤ i-dim k := Nat.div_mul_le_self ..
    have h₂ : i-dim k < (r+1)*2^k := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self r)
    have h₃ : r < 64 := (Nat.div_lt_iff_lt_mul hw).mpr (by unfold dim at *; omega)
    have h₄ := Nat.mul_le_mul_right (2^k) (Nat.succ_le_of_lt h₃)
    rw [Nat.succ_mul] at h₂ h₄
    have hd : (64+r)*2^k = dim k + r*2^k := (Nat.add_mul _ _ _)
    change r*2^k+2^k ≤ dim k at h₄
    unfold stripe
    exact endpoint_bounds (by positivity) (by omega) (by omega) (by omega)

end GoldbachTail

namespace GoldbachTail

open Finset

lemma pack_scale (b m c : ℕ) (f : ℕ → ℕ) :
    c * pack b m f = pack b m (fun i => c * f i) := by
  simp only [pack, Finset.mul_sum, mul_assoc]

def bits (k : ℕ) := sieveW 0 (dim k) (dsUp (dim k)) % 2^(dim k)
def flag (k i : ℕ) := bits k / 2^i % 2

lemma flag_eq {k i : ℕ} (hk : dim k ≤ 1048576) (hi : i < dim k) :
    flag k i = if i.Prime then 1 else 0 := by
  have h : (bits k).testBit i = true ↔ i.Prime := by
    rw [bits, Nat.testBit_mod_two_pow]
    simpa only [hi, decide_true, Bool.true_and, Nat.zero_add] using
      testBit_sieveW_dsUp (lo := 0) (bound := dim k) (S := dim k) hk (by omega) i hi
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
  unfold flag
  by_cases hp : i.Prime
  · exact (h.mpr hp).trans (if_pos hp).symm
  · rw [if_neg hp]
    exact (Nat.mod_two_eq_zero_or_one _).resolve_right (mt h.mp hp)

def primeWord (u : Bool) (k : ℕ) :=
  word u k &&& ((radix-1) * spread 32 (6+k) (bits k))

def wt (u : Bool) (k i : ℕ) := if i.Prime then sample u k i else 0

theorem wt_cap (u k i) : wt u k i ≤ 4096 := by
  unfold wt
  split
  · exact sample_cap _ _ _
  · decide

theorem primeWord_eq {k : ℕ} (hk : dim k ≤ 1048576) (u : Bool) :
    primeWord u k = pack radix (dim k) (wt u k) := by
  have b : bits k < 2^(2^(6+k)) := by
    rw [← dim_pow]
    exact Nat.mod_lt _ (by positivity)
  have h₁ (i : ℕ) (_ : i < dim k) : sample u k i < 2^32 :=
    lt_of_le_of_lt (sample_cap _ _ _) (by decide)
  have h₂ (i : ℕ) (hi : i < dim k) : (radix-1)*flag k i < 2^32 := by
    rw [flag_eq hk hi]
    split <;> decide
  rw [primeWord, word_eq, spread_eq_pack _ _ _ (by decide) b, ← dim_pow, pack_scale]
  refine (pack_and 32 _ (sample u k) (fun i => (radix-1)*flag k i) (by decide) h₁ h₂).trans ?_
  refine pack_congr fun i hi => ?_
  rw [flag_eq hk hi, wt]
  by_cases hp : i.Prime
  · rw [if_pos hp, if_pos hp, mul_one, radix, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (h₁ _ hi)]
  · simp [hp]

end GoldbachTail

namespace GoldbachTail

/-- For a sign giving an upper contribution, μ = -1. -/
def indices (u : Bool) (m : ℕ) : List ℕ :=
  (List.range (m+1)).filter (fun d => decide
    (3 ≤ d ∧ ¬ 2 ∣ d ∧ ArithmeticFunction.moebius d = if u then -1 else 1))

def price (u : Bool) (d : ℕ) := if u then high d else low d

def charges (m : ℕ) := ((indices false m).map low).sum

def allowance (m : ℕ) : ℕ := 3584 * (3584 + charges m)

/-- Set a unit digit at the multiples of d in the first dim k digits. -/
def multiples (k d : ℕ) :=
  let slots := (dim k - 1) / d + 1
  ((1 <<< (32*(d*slots)))-1)/(2^(32*d)-1)

def series (u : Bool) (k m : ℕ) : ℕ :=
  ((indices u m).map fun d => price u d * multiples k d).sum

def half (k : ℕ) : ℕ := 2^(5+k)

/-- Every coprime prime input is odd. Extract odd digits into twice-wide lanes. -/
def extractOdds (k x : ℕ) : ℕ := (x >>> 32) &&& copies 64 (2^32-1) (5+k)

def pick (a b : ℕ) :=
  (((1 <<< (64*(b-a+1)))-1)/(2^64-1)) <<< (64*a+63)

/-- For n = 2j+2, digit j of the two products involves arguments
2i+1 and 2(j-i)+1. The square of the all-ones word contributes j+1
in that digit, exactly n/2 for the range being checked. -/
def verifier (k a b L U : ℕ) : Bool :=
  let x := extractOdds k (primeWord false k)
  let y := extractOdds k (primeWord true k)
  let rep := copies 64 1 (5+k)
  let right := (extractOdds k (series false k L) + x) * x + (rep * rep) * 65536
  let left := extractOdds k (series true k U) * y + copies 64 (allowance L) (6+k)
  let test := copies 64 (2^63) (6+k) + right - left
  let mask := pick (a/2-1) (b/2-1)
  test &&& mask == mask

end GoldbachTail

namespace GoldbachTail

open Finset

def mods (u : Bool) (m : ℕ) := (indices u m).toFinset

lemma indices_nodup (u m) : (indices u m).Nodup :=
  (List.nodup_range).filter _

lemma mem_mods {d m : ℕ} {u : Bool} :
    d ∈ mods u m ↔ d ≤ m ∧ 3 ≤ d ∧ ¬ 2 ∣ d ∧
      ArithmeticFunction.moebius d = if u then -1 else 1 := by
  simp only [mods, indices, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Nat.lt_succ_iff]

lemma mods_card {u : Bool} {m : ℕ} (hm : m ≤ 182) : (mods u m).card ≤ 183 := by
  have h : mods u m ⊆ range 183 := fun d hd => mem_range.mpr (by
    have := (mem_mods.mp hd).1
    omega)
  exact (card_le_card h).trans (card_range _).le

def sumPrice (u : Bool) (m : ℕ) := ∑ d ∈ mods u m, price u d

lemma charges_eq (m) : charges m = sumPrice false m := by
  rw [sumPrice, mods, List.sum_toFinset _ (indices_nodup _ _)]
  rfl

lemma price_cap (u d) : price u d ≤ 4096 := by
  unfold price
  split <;> exact min_le_left _ _

lemma sumPrice_cap {m : ℕ} (hm : m ≤ 182) (u : Bool) :
    sumPrice u m ≤ 749568 := by
  calc
    _ ≤ ∑ _ ∈ mods u m, 4096 := sum_le_sum fun d _ => price_cap _ _
    _ = (mods u m).card * 4096 := by rw [sum_const, smul_eq_mul]
    _ ≤ 183 * 4096 := Nat.mul_le_mul_right _ (mods_card hm)

theorem multiples_eq {d : ℕ} (hd : 0 < d) (k : ℕ) :
    multiples k d = pack radix (dim k) (fun i => if d ∣ i then 1 else 0) := by
  have hp : 0 < dim k := by unfold dim; positivity
  have hb : 2 ≤ (2:ℕ)^(32*d) := Nat.one_lt_two_pow (by omega)
  unfold multiples
  dsimp only
  rw [Nat.shiftLeft_eq, one_mul, ← Nat.mul_assoc, pow_mul, ← Nat.geomSum_eq hb, pack]
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_bij (fun j _ => d*j) ?_ ?_ ?_ ?_
  · intro j hj
    have := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [Nat.mul_comm j] at this
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_mul_right _ _⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro i hi
    obtain ⟨hi,hdvd⟩ := mem_filter.mp hi
    have hh := mem_range.mp hi
    refine ⟨i/d, mem_range.mpr ?_, Nat.mul_div_cancel' hdvd⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i ≤ dim k - 1))
  · intro i _
    rw [radix, ← pow_mul, ← pow_mul, mul_assoc]

def kernelAt (u : Bool) (m i : ℕ) : ℕ :=
  ∑ d ∈ mods u m, if d ∣ i then price u d else 0

lemma kernelAt_le (u m i) : kernelAt u m i ≤ sumPrice u m := by
  refine sum_le_sum fun d _ => ?_
  split <;> simp

theorem series_eq (u k m) : series u k m = pack radix (dim k) (kernelAt u m) := by
  rw [series, ← List.sum_toFinset _ (indices_nodup u m)]
  change ∑ d ∈ mods u m, price u d * multiples k d = _
  calc
    _ = ∑ d ∈ mods u m, pack radix (dim k) (fun i => if d ∣ i then price u d else 0) := by
      refine sum_congr rfl fun d hd => ?_
      have h₃ := (mem_mods.mp hd).2.1
      rw [multiples_eq (by omega : 0 < d), pack_scale]
      exact pack_congr fun i _ => by split <;> simp
    _ = _ := by
      unfold pack kernelAt
      rw [sum_comm]
      simp only [Finset.sum_mul]

end GoldbachTail

namespace GoldbachTail

open Finset

lemma pick_bit {a b i : ℕ} (hl : a ≤ i) (hu : i ≤ b) :
    (pick a b).testBit (64*i+63) = true := by
  have ht : (i-a) < (b-a)+1 := by omega
  have h := pack_bit_in_lane 64 _ (fun _ => 1) (fun _ _ => by decide)
    ht (by decide : 0 < 64)
  rw [pack_const _ _ _ (by decide), ← pow_mul, one_mul, add_zero] at h
  rw [pick, Nat.shiftLeft_eq _ (64*(b-a+1)), one_mul, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
    show 64*i+63-(64*a+63) = 64*((i-a)) by omega, h]
  decide

lemma comparison {m a b i : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j < m, f j < 2^63) (hg : ∀ j < m, g j < 2^63)
    (h : ((pack (2^64) m (fun _ => 2^63) + pack (2^64) m g - pack (2^64) m f) &&&
      pick a b) = pick a b)
    (hl : a ≤ i) (hu : i ≤ b) (hm : i < m) : f i ≤ g i := by
  let diff := fun j => 2^63 + g j - f j
  have hd : ∀ j < m, diff j < 2^64 := by
    intro j hj
    unfold diff
    have := hg j hj
    omega
  have sub : pack (2^64) m (fun _ => 2^63) + pack (2^64) m g - pack (2^64) m f =
      pack (2^64) m diff := by
    apply Nat.sub_eq_of_eq_add
    rw [pack_add, pack_add]
    exact pack_congr fun j hj => (Nat.sub_add_cancel (by have := hf j hj; omega :
      f j ≤ 2^63 + g j)).symm
  have hh := congrArg (fun x : ℕ => x.testBit (64*i+63)) h
  rw [sub, Nat.testBit_and, pick_bit hl hu, Bool.and_true] at hh
  have he := pack_bit_in_lane 64 _ _ hd hm (by decide : 63 < 64)
  change (pack (2^64) m diff).testBit _ = _ at he
  rw [he] at hh
  by_contra hbad
  have lt : diff i < 2^63 := by unfold diff; omega
  rw [Nat.testBit_lt_two_pow lt] at hh
  contradiction

end GoldbachTail

namespace GoldbachTail

def onOdds (f : ℕ → ℕ) (j : ℕ) := f (2*j+1)

lemma double_half (k : ℕ) : dim k = half k + half k := by
  rw [dim_pow, half, show 6+k = 5+k+1 by omega, pow_succ, mul_two]

lemma extract_eq {k : ℕ} (f : ℕ → ℕ) (hf : ∀ i, f i < 2^32) :
    extractOdds k (pack radix (dim k) f) = pack (2^64) (half k) (onOdds f) := by
  have hc : ∀ i < half k, onOdds f i < 2^64 :=
    fun i _ => lt_of_lt_of_le (hf (2*i+1)) (by decide)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [extractOdds, copies_eq, Nat.testBit_and, Nat.testBit_shiftRight, radix,
    pack_testBit _ _ f (by decide) (fun i _ => hf i),
    pack_testBit 64 (2^(5+k)) (fun _ => 2^32-1) (by decide) (fun _ _ => by decide),
    pack_testBit _ _ _ (by decide) hc]
  change (_ && (if j/64 < half k then (2^32-1 : ℕ).testBit (j%64) else false)) = _
  by_cases h : j/64 < half k
  · rw [if_pos h, if_pos h, Nat.testBit_two_pow_sub_one]
    by_cases hb : j%64 < 32
    · have h₁ : (32+j)/32 = 2*(j/64)+1 := by omega
      have h₂ : (32+j)%32 = j%64 := by omega
      have h₃ : (32+j)/32 < dim k := by rw [double_half]; omega
      rw [decide_eq_true hb, Bool.and_true, if_pos h₃, h₁, h₂]
      rfl
    · have ht : onOdds f (j/64) < 2^(j%64) :=
        lt_of_lt_of_le (hf _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb))
      rw [decide_eq_false hb, Bool.and_false, Nat.testBit_lt_two_pow ht]
  · rw [if_neg h, if_neg h, Bool.and_false]

lemma odd_primes {k : ℕ} (hk : dim k ≤ 1048576) (u : Bool) :
    extractOdds k (primeWord u k) = pack (2^64) (half k) (onOdds (wt u k)) := by
  rw [primeWord_eq hk]
  exact extract_eq _ fun i => lt_of_le_of_lt (wt_cap _ _ _) (by decide)

lemma odd_series {k m : ℕ} (hm : m ≤ 182) (u : Bool) :
    extractOdds k (series u k m) = pack (2^64) (half k) (onOdds (kernelAt u m)) := by
  rw [series_eq]
  exact extract_eq _ fun i =>
    lt_of_le_of_lt ((kernelAt_le _ _ _).trans (sumPrice_cap hm u)) (by decide)

end GoldbachTail

namespace GoldbachTail
open Finset

def pos (k m : ℕ) :=
  convolution (half k) (half k) (onOdds (kernelAt true m)) (onOdds (wt true k))
def neg (k m : ℕ) :=
  convolution (half k) (half k)
    (fun i => onOdds (kernelAt false m) i + onOdds (wt false k) i) (onOdds (wt false k))
def linear (k : ℕ) := convolution (half k) (half k) (fun _ => 1) (fun _ => 1)

lemma convolution_bound {m a b : ℕ} {f g : ℕ → ℕ} (hf : ∀ i, f i ≤ a) (hg : ∀ i, g i ≤ b)
    (j : ℕ) : convolution m m f g j ≤ m * (a*b) := by
  rw [convolution_right]
  calc
    _ ≤ ∑ _ ∈ range m, a*b := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact Nat.mul_le_mul (hf _) (hg _)
      · exact Nat.zero_le _
    _ = _ := by simp

lemma convolution_short {m j : ℕ} (hj : j < m) (f g : ℕ → ℕ) :
    convolution m m f g j = ∑ i ∈ range (j+1), f (j-i)*g i := by
  rw [convolution_right]
  have h (i : ℕ) : (i ≤ j ∧ j-i < m) ↔ i < j+1 := by omega
  simp only [h, ← sum_filter]
  have hr : (range m).filter (fun x => x < j+1) = range (j+1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [hr]

lemma linear_eq {k n : ℕ} (hn : n < half k) : linear k n = n+1 := by
  simp [linear, convolution_short hn]

lemma cost_cap {k L U : ℕ} (hk : half k ≤ 1048576) (hL : L ≤ 182) (hU : U ≤ 182) (i : ℕ) :
    pos k U i + allowance L < 2^63 := by
  have h : pos k U i ≤ 1048576 * (749568 * 4096) :=
    (convolution_bound (fun j => (kernelAt_le true U (2*j+1)).trans (sumPrice_cap hU _))
      (fun j => wt_cap true k (2*j+1)) i).trans (Nat.mul_le_mul_right _ hk)
  have hc := sumPrice_cap hL false
  rw [allowance, charges_eq]
  omega

lemma credit_cap {k L : ℕ} (hk : half k ≤ 1048576) (hL : L ≤ 182) (i : ℕ) :
    neg k L i + 65536 * linear k i < 2^63 := by
  have h : neg k L i ≤ 1048576 * ((749568 + 4096) * 4096) :=
    (convolution_bound (fun j => Nat.add_le_add
      ((kernelAt_le false L (2*j+1)).trans (sumPrice_cap hL _)) (wt_cap false k (2*j+1)))
      (fun j => wt_cap false k (2*j+1)) i).trans (Nat.mul_le_mul_right _ hk)
  have hh : linear k i ≤ 1048576 * (1*1) :=
    (convolution_bound (fun _ => le_rfl) (fun _ => le_rfl) i).trans (Nat.mul_le_mul_right _ hk)
  omega

def mid (n : ℕ) := n/2-1

lemma mid_lt {n k : ℕ} (hn₀ : 2 ≤ n) (hn : n < dim k) : mid n < half k := by
  rw [double_half] at hn
  unfold mid
  omega

theorem verified {k a b L U : ℕ} (hk : dim k ≤ 1048576) (hL : L ≤ 182) (hU : U ≤ 182)
    (hv : verifier k a b L U = true) {n : ℕ} (he : Even n) (hn₀ : 2 ≤ n)
    (hl : a ≤ n) (hu : n ≤ b) (hn : n < dim k) :
    pos k U (mid n) + allowance L ≤ neg k L (mid n) + 32768 * n := by
  have ht : 2^(6+k) = half k + half k := (dim_pow k).symm.trans (double_half k)
  have hh : half k ≤ 1048576 := by rw [double_half] at hk; omega
  have hj := mid_lt hn₀ hn
  unfold verifier at hv
  dsimp only at hv
  rw [beq_iff_eq, odd_primes hk, odd_primes hk, odd_series hL, odd_series hU,
    copies_eq, copies_eq, copies_eq, ht, ← show half k = 2^(5+k) from rfl, pack_add,
    pack_mul, pack_mul, pack_mul] at hv
  rw [mul_comm _ 65536, pack_scale,
    pack_add _ _ (convolution _ _ (onOdds (kernelAt true U)) (onOdds (wt true k))) _,
    pack_add] at hv
  have h := comparison (fun j _ => cost_cap hh hL hU j)
    (fun j _ => credit_cap hh hL j) hv (i := mid n) (by unfold mid; omega)
      (by unfold mid; omega) (by omega)
  change pos k U (mid n) + allowance L ≤ neg k L (mid n) + 65536 * linear k (mid n) at h
  rw [linear_eq hj] at h
  obtain ⟨m,hm⟩ := he
  unfold mid at *
  omega

end GoldbachTail

namespace GoldbachTail

open Finset Real ArithmeticFunction

def divisors (n D : ℕ) := (Icc 1 D).filter (fun d => d.Coprime n)

noncomputable def shortSum (n D y : ℕ) : ℝ :=
  ∑ d ∈ divisors n D, if d ∣ y then (moebius d : ℝ) * Real.log d else 0

lemma sum_on {s t : Finset ℕ} (h : s ⊆ t) (f : ℕ → ℝ) :
    ∑ d ∈ s, f d = ∑ d ∈ t, if d ∈ s then f d else 0 := by
  rw [← sum_filter]
  exact sum_congr (by ext d; simp only [mem_filter]; exact (and_iff_right_of_imp (@h d)).symm) (fun _ _ => rfl)

/-- At a fixed divisor, include every positive charge through U. Retain
each negative one through L. No estimate on cancellation is necessary. -/
lemma divisor_price {n d y L D U : ℕ} (he : Even n) (hc : y.Coprime n)
    (hl : L ≤ D) (hu : D ≤ U) (hU : U ≤ 182) (hd : d ∣ y) :
    -(256 * (if d ∈ divisors n D then (moebius d:ℝ) * Real.log d else 0)) +
      (if d ∈ mods false L then (low d:ℝ) else 0) ≤
      (if d ∈ mods true U then (high d:ℝ) else 0) := by
  have hdn := hc.coprime_dvd_left hd
  have ho : ¬ 2 ∣ d := by
    intro h
    have h₂ := Nat.dvd_gcd h he.two_dvd
    rw [hdn.gcd_eq_one] at h₂
    exact (by decide : ¬ 2 ∣ 1) h₂
  have hz : (0:ℝ) ≤ (if d ∈ mods true U then (high d:ℝ) else 0) := by
    split <;> positivity
  by_cases hm : d ∈ mods false L
  · obtain ⟨ha,hb,_,hh⟩ := mem_mods.mp hm
    change moebius d = 1 at hh
    have hj : d ∈ divisors n D := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hdn⟩
    rw [if_pos hm, if_pos hj, hh, Int.cast_one, one_mul]
    apply le_trans _ hz
    linarith only [low_le (by omega : 0 < d) (by omega)]
  rw [if_neg hm, add_zero]
  by_cases hj : d ∈ divisors n D
  · obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hj).1
    rw [if_pos hj]
    by_cases h₁ : d = 1
    · subst d
      simpa using hz
    have h₃ : 3 ≤ d := by omega
    rcases moebius_eq_or d with h|h|h
    · simpa [h] using hz
    · rw [h, Int.cast_one, one_mul]
      have hlo : 0 ≤ Real.log d := log_nonneg (by exact_mod_cast ha)
      apply le_trans _ hz
      linarith
    · have ht : d ∈ mods true U := mem_mods.mpr ⟨by omega,h₃,ho,h⟩
      rw [if_pos ht, h, Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg, neg_neg]
      exact le_high (by omega) (by omega)
  · simpa only [if_neg hj, mul_zero, neg_zero] using hz

lemma signed_bound {n y L D U : ℕ} (he : Even n) (hc : y.Coprime n)
    (hl : L ≤ D) (hu : D ≤ U) (hU : U ≤ 182) :
    -(256 * shortSum n D y) + (kernelAt false L y:ℝ) ≤ kernelAt true U y := by
  have h₁ : divisors n D ⊆ range (U+1) := by
    intro d hd
    have := (mem_Icc.mp (mem_filter.mp hd).1).2
    exact mem_range.mpr (by omega)
  have h₂ : mods false L ⊆ range (U+1) := by
    intro d hd
    have := (mem_mods.mp hd).1
    exact mem_range.mpr (by omega)
  have h₃ : mods true U ⊆ range (U+1) :=
    fun _ hd => mem_range.mpr (Nat.lt_succ_of_le (mem_mods.mp hd).1)
  rw [shortSum, kernelAt, kernelAt, Nat.cast_sum, Nat.cast_sum, sum_on h₁, sum_on h₂,
    sum_on h₃, Finset.mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  by_cases hd : d ∣ y
  · simpa only [if_pos hd, price, Bool.false_eq_true, ↓reduceIte] using
      divisor_price he hc hl hu hU hd
  · simp [hd]

end GoldbachTail

namespace GoldbachTail
open Finset Real ArithmeticFunction

def inputs (n : ℕ) := (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n)

def P (k U n x : ℕ) := kernelAt true U (n-x) * wt true k x
def Q (k L n x : ℕ) := (kernelAt false L (n-x) + wt false k (n-x)) * wt false k x

def oddArgs (n : ℕ) : Finset ℕ := (range (n+1)).filter (fun x => x%2=1)

lemma odd_sum {n : ℕ} (he : Even n) (hn₀ : 2 ≤ n) (f : ℕ → ℕ) :
    ∑ x ∈ oddArgs n, f x = ∑ i ∈ range (mid n+1), f (2*i+1) := by
  obtain ⟨m,hm⟩ := he
  unfold mid
  symm
  refine sum_bij (fun i _ => 2*i+1) ?_ ?_ ?_ (by intros; rfl)
  · intro i hi
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  · intro i _ j _ h
    omega
  · intro i hi
    obtain ⟨hr,hh⟩ := mem_filter.mp hi
    have := mem_range.mp hr
    exact ⟨i/2, mem_range.mpr (by omega), by omega⟩

lemma reflect_index {n i : ℕ} (he : Even n) (hn₀ : 2 ≤ n) (hi : i < mid n+1) :
    n-(2*i+1) = 2*(mid n-i)+1 := by
  obtain ⟨m,hm⟩ := he
  unfold mid at *
  omega

lemma p_total {n k : ℕ} (he : Even n) (hn₀ : 2 ≤ n) (hn : n < dim k) (U : ℕ) :
    ∑ x ∈ oddArgs n, P k U n x = pos k U (mid n) := by
  rw [pos, convolution_short (mid_lt hn₀ hn), odd_sum he hn₀]
  refine sum_congr rfl fun i hi => ?_
  rw [P, reflect_index he hn₀ (mem_range.mp hi)]
  rfl

lemma q_total {n k : ℕ} (he : Even n) (hn₀ : 2 ≤ n) (hn : n < dim k) (L : ℕ) :
    ∑ x ∈ oddArgs n, Q k L n x = neg k L (mid n) := by
  rw [neg, convolution_short (mid_lt hn₀ hn), odd_sum he hn₀]
  refine sum_congr rfl fun i hi => ?_
  rw [Q, reflect_index he hn₀ (mem_range.mp hi)]
  rfl

lemma wt_bounds {k x : ℕ} (hk : dim k ≤ 1048576) (hx : x < dim k) (hp : x.Prime) :
    (wt false k x:ℝ) ≤ 256 * Real.log x ∧ 256 * Real.log x ≤ wt true k x := by
  simp only [wt, if_pos hp]
  exact sample_bounds hk hp.pos hx

lemma wt_le {k x : ℕ} (hk : dim k ≤ 1048576) (hx : x < dim k) :
    (wt false k x:ℝ) ≤ 256 * vonMangoldt x := by
  by_cases hp : x.Prime
  · rw [vonMangoldt_apply_prime hp]
    exact (wt_bounds hk hx hp).1
  rw [wt, if_neg hp, Nat.cast_zero]
  exact mul_nonneg (by norm_num) vonMangoldt_nonneg

lemma wt_limit {k x : ℕ} (hk : dim k ≤ 1048576) (hx : x < dim k) :
    wt false k x ≤ 3584 := by
  by_cases hp : x.Prime
  · have h := (wt_bounds hk hx hp).1
    have hx' : (wt false k x:ℝ) ≤ 3584 := by
      linarith only [h, log14 hp.pos (hx.le.trans hk)]
    exact_mod_cast hx'
  · simp [wt, hp]

lemma real_term {a b c p q r s t u v : ℝ}
    (h : -(256 * a) + p ≤ q) (hc : 0 ≤ c)
    (ht : t ≤ 256 * b) (hu : u ≤ 256 * c) (hv : 256 * c ≤ v)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu0 : 0 ≤ u) (ht0 : 0 ≤ t)
    (hr : r = q * v) (hs : s = (p+t) * u) :
    65536 * (-c * a - c * b) + s ≤ r := by
  have h₁ := mul_le_mul_of_nonneg_right h (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) hc)
  have h₂ := mul_le_mul (add_le_add_right ht p) hu hu0 (add_nonneg hp (ht0.trans ht))
  have h₃ := mul_le_mul_of_nonneg_left hv hq
  linarith only [h₁,h₂,h₃,hr,hs]

lemma bound_term {n x L D U k : ℕ} (he : Even n) (hc : (n-x).Coprime n)
    (hp : x.Prime) (hx : x ≤ n) (hn : n < dim k) (hk : dim k ≤ 1048576)
    (hl : L ≤ D) (hu : D ≤ U) (hU : U ≤ 182) :
    65536 * (-Real.log x * shortSum n D (n-x) - Real.log x * vonMangoldt (n-x)) +
      (Q k L n x:ℝ) ≤ P k U n x := by
  have hn' : n-x < dim k := by omega
  obtain ⟨h₁,h₂⟩ := wt_bounds hk (hx.trans_lt hn) hp
  apply real_term (signed_bound he hc hl hu hU) (log_nonneg (by exact_mod_cast hp.one_lt.le))
    (wt_le hk hn') h₁ h₂ <;> first | positivity | simp only [P, Q, Nat.cast_mul, Nat.cast_add]

end GoldbachTail

namespace GoldbachTail
open Finset Real

/- The product of the distinct prime factors divides n. This is the only
loss from admitting x with gcd(x,n)>1 into the negative convolution.
The logarithm lemma is due to @bigdegenenergy, Left to Solve #215874. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-334159.lean#L979-L990 (via LTS Wiki)
private lemma sum_log_primeFactors_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
  have hprod_dvd : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have hprod_le : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
  have hprod_pos : 0 < ∏ p ∈ n.primeFactors, (p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  exact Real.log_le_log hprod_pos hprod_le

lemma inputs_subset (n) : inputs n ⊆ range (n+1) := by
  intro x hx
  have := (mem_Icc.mp (mem_filter.mp hx).1).2
  exact mem_range.mpr (by omega)

lemma inputs_odd {n : ℕ} (he : Even n) : inputs n ⊆ oddArgs n := by
  intro i hi
  have hc := (mem_filter.mp hi).2.2
  have h : ¬ 2 ∣ i := by
    intro h₂
    have := Nat.dvd_gcd h₂ he.two_dvd
    rw [hc.gcd_eq_one] at this
    exact (by decide : ¬ 2 ∣ 1) this
  exact mem_filter.mpr ⟨inputs_subset n hi, by omega⟩

lemma plus_le {n k : ℕ} (he : Even n) (hn₀ : 2 ≤ n) (hn : n < dim k) (U : ℕ) :
    (∑ x ∈ inputs n, (P k U n x:ℝ)) ≤ (pos k U (mid n):ℝ) := by
  rw [← p_total he hn₀ hn, Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg (inputs_odd he) fun x _ _ => Nat.cast_nonneg _

lemma one_zero (L : ℕ) : kernelAt false L 1 = 0 := by
  refine sum_eq_zero fun d hd => ?_
  have h := (mem_mods.mp hd).2.1
  exact if_neg fun h' => (by have := Nat.dvd_one.mp h'; omega)

lemma outside {n k x L : ℕ} (hx : x ≤ n) (hn : n < dim k) (hk : dim k ≤ 1048576)
    (hn₁ : 1 < n) :
    (Q k L n x:ℝ) ≤ (if x ∈ inputs n then (Q k L n x:ℝ) else 0) +
      (if x ∈ n.primeFactors then ((charges L:ℝ)+3584) * (256 * log x) else 0) := by
  by_cases hp : x.Prime
  · have hnlog : 0 ≤ log x := log_nonneg (by exact_mod_cast hp.one_lt.le)
    by_cases hc : x.Coprime n
    · have hnmem : x ∉ n.primeFactors := by
        intro h
        exact (hp.coprime_iff_not_dvd.mp hc) (Nat.mem_primeFactors.mp h).2.1
      rw [if_neg hnmem, add_zero]
      by_cases hu : x ≤ n-2
      · rw [if_pos (show x ∈ inputs n from mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hp.pos,hu⟩,hp,hc⟩)]
      · have hxne : x ≠ n := by
          rintro rfl
          exact (hp.coprime_iff_not_dvd.mp hc) dvd_rfl
        have hy : n-x = 1 := by omega
        have hq : Q k L n x = 0 := by simp [Q,hy,one_zero,wt,Nat.not_prime_one]
        rw [hq, Nat.cast_zero]
        split <;> simp
    · have hd : x ∣ n := by_contra fun h => hc (hp.coprime_iff_not_dvd.mpr h)
      have hm : x ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
      rw [if_pos hm]
      apply le_add_of_nonneg_of_le (by split <;> positivity)
      have h₁ : kernelAt false L (n-x) ≤ charges L := by
        rw [charges_eq]
        exact kernelAt_le ..
      have h₂ := wt_limit hk (by omega : n-x < dim k)
      rw [Q, Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast Nat.add_le_add h₁ h₂)
        (wt_bounds hk (hx.trans_lt hn) hp).1 (by positivity) (by positivity)
  · have hnmem : x ∉ n.primeFactors := fun h => hp (Nat.mem_primeFactors.mp h).1
    simp [Q, wt, hp, hnmem]

lemma minus_le {n k : ℕ} (he : Even n) (hn₁ : 1 < n) (hn : n < dim k) (hk : dim k ≤ 1048576) (L : ℕ) :
    (neg k L (mid n):ℝ) ≤ (∑ x ∈ inputs n, (Q k L n x:ℝ)) + (allowance L:ℝ) := by
  have hf : n.primeFactors ⊆ range (n+1) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hx).2.1))
  have hr : ∑ x ∈ n.primeFactors, ((charges L:ℝ)+3584) * (256 * log x) ≤ allowance L := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h := (sum_log_primeFactors_le n hn₁.le).trans (log14 (by omega) (by omega))
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ ((charges L:ℝ)+3584)*256 by positivity)
    unfold allowance
    push_cast
    linarith
  apply le_trans _ (add_le_add_right hr _)
  rw [← q_total he hn₁ hn, Nat.cast_sum]
  have hall : oddArgs n ⊆ range (n+1) := filter_subset _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg hall (fun _ _ _ => Nat.cast_nonneg _)) ?_
  rw [sum_on (inputs_subset n), sum_on hf, ← sum_add_distrib]
  exact sum_le_sum fun i hi => outside (Nat.le_of_lt_succ (mem_range.mp hi)) hn hk hn₁

end GoldbachTail

namespace GoldbachTail
open Finset Real

noncomputable def mainTerm (n D : ℕ) : ℝ :=
  -(∑ d ∈ divisors n D,
    (ArithmeticFunction.moebius d : ℝ) * Real.log d *
      ∑ x ∈ (inputs n).filter (fun x => d ∣ n-x), Real.log x)

noncomputable def reflected (n : ℕ) : ℝ :=
  ∑ x ∈ inputs n, Real.log x * ArithmeticFunction.vonMangoldt (n-x)

lemma mainTerm_eq (n D) :
    mainTerm n D = ∑ x ∈ inputs n, -Real.log x * shortSum n D (n-x) := by
  unfold mainTerm
  simp_rw [sum_filter, Finset.mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [shortSum, Finset.mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun d _ => ?_
  split <;> ring

theorem tail_from_check {n k L D U : ℕ} (he : Even n) (hn₀ : 2 ≤ n)
    (hn : n < dim k) (hk : dim k ≤ 1048576) (hl : L ≤ D) (hu : D ≤ U) (hU : U ≤ 182)
    (hc : ∀ x ∈ inputs n, (n-x).Coprime n)
    (h : pos k U (mid n) + allowance L ≤ neg k L (mid n) + 32768 * n) :
    mainTerm n D - reflected n ≤ (1:ℝ) / 2 * n := by
  have h₁ : 65536 * (mainTerm n D - reflected n) + (∑ x ∈ inputs n, (Q k L n x:ℝ)) ≤
      ∑ x ∈ inputs n, (P k U n x:ℝ) := by
    rw [mainTerm_eq, reflected, ← sum_sub_distrib, Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hi,hp,_⟩ := mem_filter.mp hx
    exact bound_term he (hc x hx) hp ((mem_Icc.mp hi).2.trans (Nat.sub_le _ _)) hn hk hl hu hU
  have h₂ := h₁.trans (plus_le he hn₀ hn U)
  have h₃ := minus_le he hn₀ hn hk L
  have h₄ : (pos k U (mid n):ℝ) + allowance L ≤ (neg k L (mid n):ℝ) + 32768*n :=
    by exact_mod_cast h
  linarith only [h₂,h₃,h₄]

def edge (a b : ℕ) : ℕ := Nat.sqrt (a / Nat.sqrt (Nat.sqrt b))

lemma edge_mono {a b c d : ℕ} (ha : a ≤ c) (hb : d ≤ b) (hd : 0 < d) :
    edge a b ≤ edge c d :=
  Nat.sqrt_le_sqrt ((Nat.div_le_div_right ha).trans
    (Nat.div_le_div_left (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hb))
      (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hd))))

def Segment (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n ≤ b → Even n → (∀ x ∈ inputs n, (n-x).Coprime n) →
    mainTerm n (edge n n) - reflected n ≤ (1:ℝ) / 2 * n

/-- A certificate recomputes both cutoff bounds and the entire score test. -/
def certify (k a b L U : ℕ) (ha : 2 ≤ a := by decide) (hb : b < dim k := by decide)
    (hk : dim k ≤ 1048576 := by decide) (hU : U ≤ 182 := by decide)
    (hl : L ≤ edge a b := by norm_num [edge]) (hu : edge b a ≤ U := by norm_num [edge])
    (hv : verifier k a b L U = true := by decide +kernel) :
    PLift (Segment a b) := by
  refine ⟨?_⟩
  intro n h₁ h₂ he hc
  have hL : L ≤ edge n n := hl.trans (edge_mono h₁ h₂ (by omega))
  have hR : edge n n ≤ U := (edge_mono h₂ h₁ (by omega)).trans hu
  have hn := h₂.trans_lt hb
  exact tail_from_check he (by omega) hn hk hL hR hU hc
    (verified hk (hL.trans (hR.trans hU)) hU hv he (by omega) h₁ h₂ hn)

lemma glue {a b c : ℕ} (h : Segment a b) (h' : Segment (b+2) c)
    (hb : 2 ∣ b := by decide) : Segment a c := by
  intro n hl hu he
  by_cases hx : n ≤ b
  · exact h _ hl hx he
  · have h₂ := he.two_dvd
    exact h' _ (by omega) hu he

end GoldbachTail

namespace GoldbachTail

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg0 := certify 10 50002 62844 57 66

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg1 := certify 11 62846 67334 62 66

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg2 := certify 11 67336 71822 64 66

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg3 := certify 11 71824 82020 67 71

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg4 := certify 11 82022 99854 69 78

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg5 := certify 11 99856 113502 74 81

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg6 := certify 12 113504 142576 77 88

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg7 := certify 12 142578 159998 86 91

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg8 := certify 12 160000 220498 87 104

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg9 := certify 13 220500 268148 100 112

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg10 := certify 13 268150 285366 107 113

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg11 := certify 13 285368 331774 111 120

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg12 := certify 13 331776 456974 115 137

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg13 := certify 14 456976 640872 127 156

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg14 := certify 14 640874 923520 146 181

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
private def seg15 := certify 14 923522 1000000 172 179

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem segments : Segment 50002 1000000 := by
  exact (glue (glue (glue (glue seg0.down
    seg1.down)
    (glue seg2.down
    seg3.down))
    (glue (glue seg4.down
    seg5.down)
    (glue seg6.down
    seg7.down)))
    (glue (glue (glue seg8.down
    seg9.down)
    (glue seg10.down
    seg11.down))
    (glue (glue seg12.down
    seg13.down)
    (glue seg14.down
    seg15.down))))

end GoldbachTail

open GoldbachTail

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H3_R2.H1 := by
  intro n hn he hu
  have hv := segments n (by have := he.two_dvd; omega) hu he (by
    intro x hx
    obtain ⟨hi,_,hc⟩ := Finset.mem_filter.mp hx
    exact OMA.R_GoldbachConjecture_goldbach_R2.coprime_sub_of_coprime
      ((Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)) hc)
  have hi := OMA.R_GoldbachConjecture_goldbach_R2.divisor_cutoff_identity n (edge n n) (by omega)
  simp only [mainTerm, reflected, divisors, inputs, Finset.filter_filter, and_assoc] at hv
  rw [hi, sub_sub_cancel] at hv
  exact hv
