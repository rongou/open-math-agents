import OMAStatements.S_oeis_a262395
import Mathlib.Data.Multiset.Replicate
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Set
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.CauSeqFilter
import Mathlib.Topology.Order.IntermediateValue

-- Problem: OEIS A262395, even and odd leaf counts for unlabeled free trees.
-- Source: https://oeis.org/A262395 and https://mathoverflow.net/questions/218394
-- Statement attribution: @jarrettbranch.
-- Credit: @Lavi246.

namespace A262395NewtonIntKernel

def maxMagnitude : List Int → Nat
  | [] => 0
  | a :: rest => max a.natAbs (maxMagnitude rest)

def horner (base : Nat) : List Int → Int
  | [] => 0
  | a :: rest => a + (base : Int) * horner base rest

def combinePairs (base : Nat) : List Int → List Int
  | a :: b :: rest => (a + (base : Int)*b) :: combinePairs base rest
  | rest => rest

def packRounds : Nat → Nat → List Int → Int
  | 0, base, values => horner base values
  | steps + 1, base, values => packRounds steps (base*base) (combinePairs base values)

def pack (base : Nat) (values : List Int) : Int :=
  packRounds values.length.log2 base values

def radix (xs ys zs : List Int) : Nat :=
  let size := max (xs.length + ys.length) zs.length + 1
  let offset := max (size * maxMagnitude xs * maxMagnitude ys) (maxMagnitude zs)
  2*offset+2

/-- Integer validation for the full signed polynomial product. -/
def checkFull (xs ys zs : List Int) : Bool :=
  let base := radix xs ys zs
  pack base xs * pack base ys == pack base zs

def pad (n : Nat) (xs : List Int) : List Int :=
  xs ++ List.replicate (n - xs.length) 0

def norm (xs : List Int) : Nat := (xs.map Int.natAbs).sum

def derivative (p g : List Int) : List Int :=
  ((p.zipWith (· + ·) (pad p.length g)).zipIdx).map fun (x, i) => x * (i : Int)

def differentialNumerators (den : Int) (p product : List Int) : List Int :=
  let linear := p.zipIdx.map fun (x, i) => ((i : Int) - 1)*x*den
  product.zipWith (· - ·) (pad product.length linear)

def inverseNumerators (den : Int) (j product : List Int) : List Int :=
  let linear := j.zipIdx.map fun (x, i) => (x - if i = 0 then den else 0)*den
  product.zipWith (· - ·) (pad product.length linear)

/-- Read the little-endian digits of a nonnegative packed integer. -/
private def readDigits (base offset : Nat) : Nat → Nat → List Int
  | 0, _ => []
  | n + 1, value =>
    (((value % base : Nat) : Int) - (offset : Int)) ::
      readDigits base offset n (value / base)

private theorem readDigits_length (base offset count value : Nat) :
    (readDigits base offset count value).length = count := by
  induction count generalizing value with
  | zero => rfl
  | succ count ih => rw [readDigits, List.length_cons, ih]

/-- Multiply packed signed coefficient lists, then extract the full product.
The existing `checkFull` lemmas independently certify the generated values. -/
def productCoefficients (xs ys : List Int) : List Int :=
  let count := xs.length + ys.length - 1
  let offset := count * maxMagnitude xs * maxMagnitude ys
  let base := 2 * offset + 2
  let bias := offset * ((base ^ count - 1) / (base - 1))
  let value := pack base xs * pack base ys + (bias : Int)
  readDigits base offset count value.toNat

theorem zz29 (xs ys : List Int) :
    (productCoefficients xs ys).length = xs.length + ys.length - 1 := by
  rw [productCoefficients, readDigits_length]

end A262395NewtonIntKernel

namespace A262395RoundedLogInt

def entry (xs : List Int) (n : Nat) : Int := xs[n]?.getD 0

def signedWeightPart (t b : List Int) (n d : Nat) : Int :=
  if (n / d) % 2 = 0 then entry t d else if d = 1 then -1 else entry b d

def ordinaryWeight (t : List Int) (n : Nat) : Int :=
  ((List.range (n+1)).map fun d => if n % d = 0 then (d : Int)*entry t d else 0).sum

def signedWeight (t b : List Int) (n : Nat) : Int :=
  ((List.range (n+1)).map
    fun d => if n % d = 0 then (d : Int)*signedWeightPart t b n d else 0).sum

def higherWeight (t b : List Int) (n : Nat) : Int :=
  ((List.range (n/3+1)).map
    fun d => if n % d = 0 ∧ 3 ≤ n/d then (d : Int)*signedWeightPart t b n d else 0).sum

end A262395RoundedLogInt

namespace A262395RoundedLogData

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def t : List Int := [
  0, 1, 1, 2, 4, 9, 20, 48, 115, 286,
  719, 1842, 4766, 12486, 32973, 87811, 235381, 634847, 1721159, 4688676,
  12826228, 35221832, 97055181, 268282855, 743724984, 2067174645, 5759636510, 16083734329, 45007066269, 126186554308,
  354426847597, 997171512998, 2809934352700, 7929819784355, 22409533673568, 63411730258053, 179655930440464, 509588049810620, 1447023384581029, 4113254119923150,
  11703780079612453, 33333125878283632, 95020085893954917, 271097737169671824, 774088023431472074, 2212039245722726118, 6325843306177425928, 18103111141539779470, 51842285219378800562, 148558992149369434381,
  425976989835141038353, 1222179262369751914558, 3508609802706585591648, 10078062032127180323468, 28963544938490115587690, 83281891024323882188934, 239588251950971630070883, 689586695750027771528858, 1985698827814122851389544, 5720475695410470698034352,
  16486885726043465205200778, 47536435298225838513777689, 137116646299836640013582158, 395661426200172120893172166, 1142146565612503377367247619, 3298218689025396468807928287, 9527778769277367435762139714, 27533018688066675122704256503, 79590547737981375530085744985, 230149693903609741713900061706,
  665727478405857651614359412994, 1926264145029683789201902595481, 5575255070241458769777337977216, 16141340753693289446826761342965, 46745197819192522341803684458539, 135410903503191503503384705970501, 392361462360303212219218458046293, 1137187531620128717310046733793377, 3296764685809404767411359346950251, 9559850833672724865816863589301148]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def b : List Int := [
  0, 1, -1, 0, 0, 1, 0, 0, -1, 2,
  1, 4, -2, 6, -1, 23, 3, 47, -11, 116,
  10, 340, 13, 783, -14, 2181, 248, 5811, 321, 15026,
  1335, 41660, 4938, 111237, 11384, 301857, 39610, 831896, 112673, 2263974,
  315069, 6252982, 962897, 17280616, 2699066, 47760078, 7830950, 132931348, 22759720, 369884919,
  64726655, 1032244936, 187331836, 2889218776, 537613196, 8093813288, 1540657359, 22732097026, 4436185030, 63945607606,
  12718488294, 180129900471, 36531322368, 508326640706, 104976571153, 1436266460451, 301351644560, 4063678074811, 866162838457, 11512608256942,
  2489179170392, 32651899571669, 7154751555682, 92714785376221, 20577680327637, 263539684977325, 59187046092593, 749845823382791, 170310822097717, 2135603536539362]
end A262395RoundedLogData

namespace A262395Packed

open Polynomial A262395NewtonIntKernel
open scoped BigOperators

noncomputable def polyList : List ℤ → ℤ[X]
  | [] => 0
  | a :: rest => C a + X * polyList rest

theorem zz1z (xs : List ℤ) (i : ℕ) : (polyList xs).coeff i = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [polyList]
  | cons a xs ih =>
    cases i with
    | zero => simp [polyList]
    | succ i => simp only [polyList, coeff_add, coeff_C_succ, coeff_X_mul, ih,
        zero_add, List.getD_cons_succ]

theorem zz3j (xs : List ℤ) (i : ℕ) : (xs.getD i 0).natAbs ≤ maxMagnitude xs := by
  induction xs generalizing i with
  | nil => simp [maxMagnitude]
  | cons a xs ih =>
    cases i with
    | zero => exact le_max_left _ _
    | succ i => exact (ih i).trans (le_max_right _ _)

theorem zz3y (xs : List ℤ) : (polyList xs).natDegree ≤ xs.length := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [zz1z, List.getD_eq_default xs 0 hi.le]

theorem natAbs_coeff_mul_le (p q : ℤ[X]) (a b : ℕ)
    (hp : ∀ i, (p.coeff i).natAbs ≤ a) (hq : ∀ i, (q.coeff i).natAbs ≤ b) (i : ℕ) :
    ((p*q).coeff i).natAbs ≤ (i + 1)*a*b := by
  rw [coeff_mul]
  calc
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (p.coeff x.1 * q.coeff x.2).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal i, a*b := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hp x.1) (hq x.2)
    _ = (i+1)*a*b := by simp [Finset.Nat.card_antidiagonal, mul_assoc]

private def certificateSize (xs ys zs : List ℤ) : ℕ :=
  max (xs.length + ys.length) zs.length + 1

private def certificateOffset (xs ys zs : List ℤ) : ℕ :=
  max (certificateSize xs ys zs * maxMagnitude xs * maxMagnitude ys) (maxMagnitude zs)

private theorem radix_zero_step (base : ℕ) (hb : 0 < base) (p : ℤ[X])
    (hval : p.eval (base : ℤ) = 0) (hsmall : (p.coeff 0).natAbs < base) :
    p.coeff 0 = 0 ∧ p.divX.eval (base : ℤ) = 0 := by
  have he : p.divX.eval (base : ℤ) * (base : ℤ) + p.coeff 0 = 0 := by
    simpa only [eval_add, eval_mul, eval_X, eval_C, hval] using
      congrArg (Polynomial.eval (base : ℤ)) (divX_mul_X_add p)
  have hd : (base : ℤ) ∣ p.coeff 0 :=
    ⟨-p.divX.eval (base : ℤ), by linear_combination he⟩
  have h0 : p.coeff 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hsmall)
  rw [h0, add_zero] at he
  exact ⟨h0, (mul_eq_zero.mp he).resolve_right (Int.natCast_ne_zero_iff_pos.mpr hb)⟩

private theorem coeff_zero_of_eval (base : ℕ) (hb : 0 < base) (p : ℤ[X])
    (hval : p.eval (base : ℤ) = 0) (hsmall : ∀ i, (p.coeff i).natAbs < base) (i : ℕ) :
    p.coeff i = 0 := by
  induction i generalizing p with
  | zero => exact (radix_zero_step base hb p hval (hsmall 0)).1
  | succ i ih =>
    rw [← coeff_divX]
    exact ih p.divX (radix_zero_step base hb p hval (hsmall 0)).2
      (fun j => by rw [coeff_divX]; exact hsmall (j + 1))

private theorem zz5u {base offset : ℕ} (hb : 2 * offset < base)
    (p q : ℤ[X]) (hp : ∀ i, (p.coeff i).natAbs ≤ offset)
    (hq : ∀ i, (q.coeff i).natAbs ≤ offset) (he : p.eval (base : ℤ) = q.eval (base : ℤ)) :
    p = q := by
  apply sub_eq_zero.mp
  apply Polynomial.ext
  intro i
  rw [coeff_zero]
  apply coeff_zero_of_eval base (by omega)
  · rw [eval_sub, he, sub_self]
  · intro j
    rw [coeff_sub]
    have h1 := hp j
    have h2 := hq j
    exact (Int.natAbs_sub_le _ _).trans_lt (by omega)

private theorem zz50 (base : ℕ) (xs : List ℤ) :
    horner (base * base) (combinePairs base xs) = horner base xs := by
  match xs with
  | [] => rfl
  | [a] => simp [combinePairs, horner]
  | a :: b :: rest =>
    simp only [combinePairs, horner, Nat.cast_mul, zz50 base rest]
    ring

private theorem packRounds_eq_horner (fuel base : ℕ) (xs : List ℤ) :
    packRounds fuel base xs = horner base xs := by
  induction fuel generalizing base xs with
  | zero => rfl
  | succ fuel ih => simp only [packRounds, ih, zz50]

private theorem eval_polyList_pack (base : ℕ) (xs : List ℤ) :
    (polyList xs).eval (base : ℤ) = pack base xs := by
  rw [pack, packRounds_eq_horner]
  induction xs with
  | nil => simp [polyList, horner]
  | cons a xs ih => simp [polyList, horner, ih]

/-- A successful Boolean check certifies the complete mathematical integer polynomial product. -/
theorem zz7w (xs ys zs : List ℤ) (h : checkFull xs ys zs = true) :
    polyList xs * polyList ys = polyList zs := by
  let n := certificateSize xs ys zs
  let m := certificateOffset xs ys zs
  have hdeg : (polyList xs * polyList ys).natDegree < n := by
    have hle := natDegree_mul_le_of_le (zz3y xs) (zz3y ys)
    unfold n certificateSize
    omega
  have hbz (i : ℕ) : ((polyList zs).coeff i).natAbs ≤ m := by
    rw [zz1z]
    exact (zz3j zs i).trans (le_max_right _ _)
  have hbxy (i : ℕ) : ((polyList xs * polyList ys).coeff i).natAbs ≤ m := by
    by_cases hi : i < n
    · have hle := natAbs_coeff_mul_le (polyList xs) (polyList ys) (maxMagnitude xs) (maxMagnitude ys)
        (fun j => by simpa only [zz1z] using zz3j xs j)
        (fun j => by simpa only [zz1z] using zz3j ys j) i
      exact hle.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : i+1 ≤ n))).trans
        (le_max_left _ _))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Nat.zero_le _
  apply zz5u (base := 2*m+2) (offset := m) (by omega) _ _ hbxy hbz
  simp only [eval_mul, eval_polyList_pack]
  simpa only [checkFull, beq_iff_eq, radix, m, n, certificateOffset, certificateSize] using h

end A262395Packed

namespace A262395RenewalMoment

open Finset PowerSeries
open scoped PowerSeries

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- For nonnegative formal series, a partial coefficient sum of a product is
bounded by the product of the two corresponding partial sums. -/
theorem prefix_mul_le (P Q : R⟦X⟧) (hP : ∀ n, 0 ≤ coeff n P)
    (hQ : ∀ n, 0 ≤ coeff n Q) (N : ℕ) :
    (∑ n ∈ range N, coeff n (P * Q)) ≤
      (∑ n ∈ range N, coeff n P) * (∑ n ∈ range N, coeff n Q) := by
  let rect := range N ×ˢ range N
  let grade (p : ℕ × ℕ) := p.1 + p.2
  let weight (p : ℕ × ℕ) := coeff p.1 P * coeff p.2 Q
  calc
    _ = ∑ n ∈ range N, ∑ p ∈ rect.filter (fun p => grade p = n), weight p := by
      refine sum_congr rfl fun n hn => ?_
      rw [coeff_mul]
      have hsets : antidiagonal n = rect.filter (fun p => grade p = n) := by
        apply Finset.ext
        intro p
        rw [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter]
        change p.1 + p.2 = n ↔ p ∈ range N ×ˢ range N ∧ p.1 + p.2 = n
        rw [Finset.mem_product]
        have hN := mem_range.mp hn
        constructor
        · intro hp
          exact ⟨⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hp⟩
        · exact And.right
      rw [hsets]
    _ = ∑ p ∈ rect.filter (fun p => grade p ∈ range N), weight p :=
      sum_fiberwise_eq_sum_filter rect (range N) grade weight
    _ ≤ ∑ p ∈ rect, weight p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
        mul_nonneg (hP p.1) (hQ p.2)
    _ = _ := (Finset.sum_product (range N) (range N) weight).trans
      (Finset.sum_mul_sum (range N) (range N) (fun i => coeff i P) (fun j => coeff j Q)).symm

theorem zz04 (P : R⟦X⟧) (hP : ∀ n, 0 ≤ coeff n P) (k : ℕ) :
    ∀ n, 0 ≤ coeff n (P ^ k) := by
  induction k with
  | zero =>
    intro n
    by_cases hn : n = 0 <;> simp [hn]
  | succ k ih =>
    intro n
    rw [pow_succ, coeff_mul]
    exact sum_nonneg fun p _ => mul_nonneg (ih p.1) (hP p.2)

theorem prefix_pow_le (P : R⟦X⟧) (hP : ∀ n, 0 ≤ coeff n P) {M : R} (hM : 0 ≤ M)
    (N : ℕ) (hm : (∑ n ∈ range N, coeff n P) ≤ M) (k : ℕ) :
    (∑ n ∈ range N, coeff n (P ^ k)) ≤ M ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hN : 0 < N
    · simp [coeff_one, mem_range, hN]
    · have hN' : N = 0 := by omega
      simp [hN']
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hp := zz04 P hP k
    exact (prefix_mul_le (P ^ k) P hp hP N).trans
      (mul_le_mul ih hm (sum_nonneg fun n _ => hP n) (pow_nonneg hM k))

end A262395RenewalMoment

namespace A262395PrefixNorm

open Finset PowerSeries
open scoped PowerSeries

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

noncomputable def prefixNorm (q : R) (f : R⟦X⟧) (N : ℕ) : R :=
  ∑ n ∈ range N, |coeff n f| * q^n

noncomputable def absoluteSeries (f : R⟦X⟧) : R⟦X⟧ := mk fun n => |coeff n f|

omit [IsStrictOrderedRing R] in
theorem zz1d (f : R⟦X⟧) (n : ℕ) :
    coeff n (absoluteSeries f) = |coeff n f| := coeff_mk _ _

theorem zz02 {q : R} (hq : 0 ≤ q) (f : R⟦X⟧) (N : ℕ) :
    0 ≤ prefixNorm q f N := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hq _)

theorem zz03 {q : R} (hq : 0 ≤ q) (p f : R⟦X⟧) (N : ℕ) :
    prefixNorm q (p+f) N ≤ prefixNorm q p N + prefixNorm q f N := by
  simp only [prefixNorm, ← sum_add_distrib, map_add, ← add_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hq i)

omit [IsStrictOrderedRing R] in
theorem zz1b (q : R) (p : R⟦X⟧) (N : ℕ) :
    prefixNorm q (-p) N = prefixNorm q p N := by
  simp only [prefixNorm, map_neg, abs_neg]

theorem zz2h {q : R} (hq : 0 ≤ q) (p f : R⟦X⟧) (N : ℕ) :
    prefixNorm q (p-f) N ≤ prefixNorm q p N + prefixNorm q f N := by
  simpa only [← sub_eq_add_neg, zz1b] using zz03 hq p (-f) N

theorem abs_coeff_mul_le (p f : R⟦X⟧) (n : ℕ) :
    |coeff n (p*f)| ≤ coeff n (absoluteSeries p * absoluteSeries f) := by
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul, zz1d]

theorem zz1j {q : R} (hq : 0 ≤ q) (p f : R⟦X⟧) (N : ℕ) :
    prefixNorm q (p*f) N ≤ prefixNorm q p N * prefixNorm q f N := by
  have hp (n : ℕ) : 0 ≤ coeff n (rescale q (absoluteSeries p)) := by
    rw [coeff_rescale, zz1d]
    exact mul_nonneg (pow_nonneg hq _) (abs_nonneg _)
  have hf (n : ℕ) : 0 ≤ coeff n (rescale q (absoluteSeries f)) := by
    rw [coeff_rescale, zz1d]
    exact mul_nonneg (pow_nonneg hq _) (abs_nonneg _)
  calc
    _ ≤ ∑ n ∈ range N, coeff n (absoluteSeries p * absoluteSeries f) * q^n :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (abs_coeff_mul_le p f n) (pow_nonneg hq n)
    _ = ∑ n ∈ range N, coeff n ((rescale q (absoluteSeries p)) * (rescale q (absoluteSeries f))) := by
      simp only [← map_mul, coeff_rescale, mul_comm (q ^ _)]
    _ ≤ _ := by
      simpa only [prefixNorm, coeff_rescale, zz1d, mul_comm (q ^ _)] using
        A262395RenewalMoment.prefix_mul_le (rescale q (absoluteSeries p)) (rescale q (absoluteSeries f)) hp hf N

theorem zz00 {q a b : R} (hq : 0 ≤ q) (ha : 0 ≤ a)
    {p f : R⟦X⟧} {N : ℕ} (hp : prefixNorm q p N ≤ a) (hf : prefixNorm q f N ≤ b) :
    prefixNorm q (p*f) N ≤ a*b :=
  (zz1j hq p f N).trans (mul_le_mul hp hf (zz02 hq f N) ha)

end A262395PrefixNorm

namespace A262395FixedPointData

open Finset PowerSeries A262395Packed A262395PrefixNorm
open scoped PowerSeries

private abbrev Series := ℚ⟦X⟧

/-- A list of integer numerators in the already rescaled coordinate. -/
noncomputable def values (den : ℚ) (xs : List ℤ) : Series :=
  C den⁻¹ * (((polyList xs : Polynomial ℤ) : ℤ⟦X⟧).map (Int.castRingHom ℚ))

@[simp] theorem zz01 (den : ℚ) (xs : List ℤ) (i : ℕ) :
    coeff i (values den xs) = (xs.getD i 0 : ℚ) / den := by
  rw [values, coeff_C_mul, coeff_map, Polynomial.coeff_coe, zz1z]
  simp only [Int.coe_castRingHom, div_eq_mul_inv, mul_comm]

private theorem getD_of_length_le (xs : List ℤ) {i : ℕ} (hi : xs.length ≤ i) :
    xs.getD i 0 = 0 := List.getD_eq_default xs 0 hi

/-- The checked product is enough to identify the complete power series. -/
theorem values_mul {x y : ℚ} {xs ys zs : List ℤ}
    (h : A262395NewtonIntKernel.checkFull xs ys zs = true) :
    values x xs * values y ys = values (x*y) zs := by
  ext n
  have hp := congrArg (fun f : Polynomial ℤ => f.coeff n) (zz7w xs ys zs h)
  simp only [Polynomial.coeff_mul, zz1z] at hp
  have hc := congrArg (fun b : ℤ => (b : ℚ)) hp
  simp only [Int.cast_sum, Int.cast_mul] at hc
  simp only [PowerSeries.coeff_mul, zz01, div_mul_div_comm, ← sum_div, hc]

/-- The prefix norm at radius one uses absolute integer numerators. -/
theorem norm_of_values (den : ℚ) (hd : 0 < den) (xs : List ℤ) (N : ℕ) :
    prefixNorm (1 : ℚ) (values den xs) N =
      (∑ i ∈ range N, ((xs.getD i 0).natAbs : ℚ)) / den := by
  rw [prefixNorm, sum_div]
  apply sum_congr rfl
  intro i _
  rw [one_pow, mul_one, zz01, abs_div, abs_of_pos hd]
  congr 1
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem norm_of_values_le (den : ℚ) (hd : 0 < den) (xs : List ℤ) (N : ℕ) :
    prefixNorm (1 : ℚ) (values den xs) N ≤
      (∑ i ∈ range xs.length, ((xs.getD i 0).natAbs : ℚ)) / den := by
  rw [norm_of_values den hd]
  apply div_le_div_of_nonneg_right _ hd.le
  by_cases hN : N ≤ xs.length
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hN) fun _ _ _ => by positivity
  · apply le_of_eq
    symm
    refine sum_subset (range_mono (Nat.le_of_not_ge hN)) ?_
    intro i _ hi
    rw [getD_of_length_le xs (Nat.le_of_not_gt (fun ht => hi (mem_range.mpr ht)))]
    rfl

theorem norm_sum (xs : List ℤ) :
    (∑ i ∈ range xs.length, ((xs.getD i 0).natAbs : ℚ)) =
      (A262395NewtonIntKernel.norm xs : ℚ) := by
  unfold A262395NewtonIntKernel.norm
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.sum_cons, Nat.cast_add, ih]
    exact add_comm _ _

theorem zz09 (den : ℚ) (hd : 0 < den) (xs : List ℤ) (N : ℕ) :
    prefixNorm (1 : ℚ) (values den xs) N ≤ (A262395NewtonIntKernel.norm xs : ℚ) / den := by
  exact (norm_of_values_le den hd xs N).trans_eq (by rw [norm_sum])


end A262395FixedPointData

namespace A262395Prefix

open scoped BigOperators

/-- Logarithmic derivative of the ordinary rooted-tree multiset series. -/
def ordinaryWeight (t : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 m, if m % d = 0 then (d : ℚ) * t d else 0

/-- Even repetitions erase the sign. A singleton has planted sign minus one. -/
def signedWeight (t b : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ d ∈ Finset.Icc 1 m, if m % d = 0 then
    (d : ℚ) * (if (m / d) % 2 = 0 then t d else if d = 1 then -1 else b d) else 0

def ordinaryRecurrence (t : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ n, 2 ≤ n → n ≤ N →
    ((n : ℚ)-1) * t n =
      ∑ j ∈ Finset.Icc 1 (n-1), t j * ordinaryWeight t (n-j)

def signedRecurrence (t b : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ n, 2 ≤ n → n ≤ N →
    ((n : ℚ)-1) * b n =
      ∑ j ∈ Finset.Icc 1 (n-1), b j * signedWeight t b (n-j)

theorem ordinaryWeight_congr {t t' : ℕ → ℚ} (m : ℕ)
    (ht : ∀ i, 1 ≤ i → i ≤ m → t i = t' i) :
    ordinaryWeight t m = ordinaryWeight t' m := by
  unfold ordinaryWeight
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
  rw [ht i hi₁ hi₂]

theorem signedWeight_congr {t t' b b' : ℕ → ℚ} (m : ℕ)
    (ht : ∀ i, 1 ≤ i → i ≤ m → t i = t' i)
    (hb : ∀ i, 1 ≤ i → i ≤ m → b i = b' i) :
    signedWeight t b m = signedWeight t' b' m := by
  unfold signedWeight
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
  rw [ht i hi₁ hi₂, hb i hi₁ hi₂]

/-- Exact checks of the two coupled recurrences suffice within their range. -/
theorem prefix_unique {t t' b b' : ℕ → ℚ} {N : ℕ}
    (ht1 : t 1 = t' 1) (hb1 : b 1 = b' 1)
    (hT : ordinaryRecurrence t N) (hT' : ordinaryRecurrence t' N)
    (hB : signedRecurrence t b N) (hB' : signedRecurrence t' b' N) :
    ∀ n, 1 ≤ n → n ≤ N → t n = t' n ∧ b n = b' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hnN
    by_cases h1 : n = 1
    · subst n
      exact ⟨ht1,hb1⟩
    have h2 : 2 ≤ n := by omega
    have hnz : (n : ℚ)-1 ≠ 0 := by
      have hlt : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (show 1 < n by omega)
      exact sub_ne_zero.mpr hlt.ne'
    have tp (j : ℕ) (hj : 1 ≤ j) (hj' : j < n) := (ih j hj' hj (by omega)).1
    have bp (j : ℕ) (hj : 1 ≤ j) (hj' : j < n) := (ih j hj' hj (by omega)).2
    constructor
    · apply mul_left_cancel₀ hnz
      rw [hT n h2 hnN, hT' n h2 hnN]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
      rw [tp j hj₁ (by omega), ordinaryWeight_congr (n-j)
        (fun i hi hi' => tp i hi (by omega))]
    · apply mul_left_cancel₀ hnz
      rw [hB n h2 hnN, hB' n h2 hnN]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
      rw [bp j hj₁ (by omega), signedWeight_congr (n-j)
        (fun i hi hi' => tp i hi (by omega)) (fun i hi hi' => bp i hi (by omega))]


end A262395Prefix

namespace A262395Glue

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

def glue (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) : SimpleGraph (V ⊕ W) :=
  G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)

def glueComm (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) :
    glue G H v w ≃g glue H G w v where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    rintro (x | x) (y | y) <;> simp [glue, SimpleGraph.edge, and_comm]

private theorem reachable_projection {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    {a b : V ⊕ W} (hab : (glue G H v w).Reachable a b) :
    G.Reachable (Sum.elim id (fun _ => v) a) (Sum.elim id (fun _ => v) b) := by
  have step (x y : V ⊕ W) (h : (glue G H v w).Adj x y) :
      G.Reachable (Sum.elim id (fun _ => v) x) (Sum.elim id (fun _ => v) y) := by
    rcases x with x | x <;> rcases y with y | y
    · exact (show G.Adj x y by simpa [glue, SimpleGraph.edge] using h).reachable
    · have hx : x = v := (show x = v ∧ y = w by
        simpa [glue, SimpleGraph.edge, eq_comm] using h).1
      subst x
      exact .refl _
    · have hy : y = v := (show y = v ∧ x = w by
        simpa [glue, SimpleGraph.edge, eq_comm, and_comm] using h).1
      subst y
      exact .refl _
    · exact .refl _
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact .refl _
  | cons h _ ih => exact (step _ _ h).trans ih

theorem zz4z {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    (h : (glue G H v w).IsTree) : G.IsTree := by
  constructor
  · let _ : Nonempty V := ⟨v⟩
    exact ⟨fun x y => reachable_projection (h.connected.preconnected (.inl x) (.inl y))⟩
  · exact h.isAcyclic.comap ((SimpleGraph.Hom.ofLE le_sup_left).comp
        SimpleGraph.Embedding.sumInl.toHom) Sum.inl_injective

theorem isTree_right_of_glue {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    (h : (glue G H v w).IsTree) : H.IsTree :=
  zz4z ((glueComm G H v w).isTree_iff.mp h)

theorem glue_isTree [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (v : V) (w : W) : (glue G H v w).IsTree := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hG.connected.sum_sup_edge hH.connected, ?_⟩
  have he : (glue G H v w).edgeSet = insert s(Sum.inl v, Sum.inr w) (G.sum H).edgeSet := by
    unfold glue
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne (by simp), Set.union_singleton]
  have hn : s(Sum.inl v, Sum.inr w) ∉ (G.sum H).edgeSet := by simp
  change (glue G H v w).edgeSet.ncard + 1 = Nat.card (V ⊕ W)
  rw [he, Set.ncard_insert_of_notMem hn]
  change Nat.card (G.sum H).edgeSet + 1 + 1 = Nat.card (V ⊕ W)
  rw [Nat.card_congr (SimpleGraph.edgeSetSumEquiv (G := G) (H := H)), Nat.card_sum, Nat.card_sum]
  have h₁ := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  have h₂ := (SimpleGraph.isTree_iff_connected_and_card.mp hH).2
  omega

theorem neighborSet_inl [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W)
    (v x : V) (w : W) :
    (glue G H v w).neighborSet (.inl x) =
      if x = v then insert (.inr w) (Sum.inl '' G.neighborSet x) else Sum.inl '' G.neighborSet x := by
  by_cases h : x = v
  · subst x
    ext y
    cases y <;> simp [glue, SimpleGraph.edge]
  · ext y
    cases y <;> simp [glue, SimpleGraph.edge, h]

theorem neighborSet_inr [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w x : W) :
    (glue G H v w).neighborSet (.inr x) =
      if x = w then insert (.inl v) (Sum.inr '' H.neighborSet x) else Sum.inr '' H.neighborSet x := by
  by_cases h : x = w
  · subst x
    ext y
    cases y <;> simp [glue, SimpleGraph.edge, eq_comm]
  · ext y
    cases y <;> simp [glue, SimpleGraph.edge, h, Ne.symm h, eq_comm]

theorem ncard_neighbor_inl [Finite V] [Finite W] [DecidableEq V] (G : SimpleGraph V)
    (H : SimpleGraph W) (v x : V) (w : W) :
    ((glue G H v w).neighborSet (.inl x)).ncard = (G.neighborSet x).ncard + if x = v then 1 else 0 := by
  rw [neighborSet_inl]
  by_cases hx : x = v
  · rw [if_pos hx, if_pos hx, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_image_of_injective _ Sum.inl_injective]
  · simp [hx, Set.ncard_image_of_injective _ Sum.inl_injective]

theorem ncard_neighbor_inr [Finite V] [Finite W] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (w x : W) :
    ((glue G H v w).neighborSet (.inr x)).ncard = (H.neighborSet x).ncard + if x = w then 1 else 0 := by
  rw [neighborSet_inr]
  by_cases hx : x = w
  · rw [if_pos hx, if_pos hx, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_image_of_injective _ Sum.inr_injective]
  · simp [hx, Set.ncard_image_of_injective _ Sum.inr_injective]

noncomputable def freeLeafCount (G : SimpleGraph V) : ℕ :=
  {x | (G.neighborSet x).ncard = 1}.ncard

noncomputable def plantedLeafCount (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact {x | (G.neighborSet x).ncard = if x = v then 0 else 1}.ncard

theorem freeLeafCount_glue [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) :
    freeLeafCount (glue G H v w) = plantedLeafCount G v + plantedLeafCount H w := by
  classical
  let L : Set V := {x | (G.neighborSet x).ncard = if x = v then 0 else 1}
  let R : Set W := {x | (H.neighborSet x).ncard = if x = w then 0 else 1}
  have he : {x | ((glue G H v w).neighborSet x).ncard = 1} = Sum.inl '' L ∪ Sum.inr '' R := by
    ext x
    cases x with
    | inl x =>
      change (((glue G H v w).neighborSet (.inl x)).ncard = 1) ↔ _
      rw [ncard_neighbor_inl]
      by_cases h : x = v <;> simp [L, h]
    | inr x =>
      change (((glue G H v w).neighborSet (.inr x)).ncard = 1) ↔ _
      rw [ncard_neighbor_inr]
      by_cases h : x = w <;> simp [R, h]
  have hd : Disjoint (Sum.inl '' L : Set (V ⊕ W)) (Sum.inr '' R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨l, _, rfl⟩
    simp
  change {x | ((glue G H v w).neighborSet x).ncard = 1}.ncard = L.ncard + R.ncard
  rw [he, Set.ncard_union_eq hd, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

end A262395Glue

namespace A262395Dissymmetry

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The unique simple walk from one vertex of a tree to another. -/
noncomputable def treeWalk (h : G.IsTree) (u v : V) : G.Walk u v :=
  Classical.choose (h.existsUnique_path u v).exists

theorem zz0j (h : G.IsTree) (u v : V) : (treeWalk h u v).IsPath :=
  Classical.choose_spec (h.existsUnique_path u v).exists

theorem treeWalk_eq (h : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    treeWalk h u v = p :=
  (h.existsUnique_path u v).unique (zz0j h u v) hp

theorem treeWalk_map (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) (u v : V) :
    (treeWalk hG u v).map e.toHom = treeWalk hH (e u) (e v) :=
  (treeWalk_eq hH _ ((zz0j hG u v).map e.injective)).symm

/-- The first step towards the root, remaining at the root when already there. -/
noncomputable def rootward (h : G.IsTree) (r u : V) : V :=
  (treeWalk h u r).snd

theorem zz4u (h : G.IsTree) (r : V) : rootward h r r = r := by
  rw [rootward, treeWalk_eq h .nil .nil]
  rfl

theorem adj_rootward (h : G.IsTree) {r u : V} (hne : u ≠ r) :
    G.Adj u (rootward h r u) :=
  Walk.adj_snd (Walk.not_nil_of_ne hne)

theorem rootward_map (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) (r u : V) :
    rootward hH (e r) (e u) = e (rootward hG r u) := by
  change rootward hH (e r) (e u) = e.toHom (rootward hG r u)
  simpa only [rootward, Walk.getVert_map] using
    (congrArg (fun p : H.Walk (e u) (e r) => p.snd) (treeWalk_map hG hH e u r)).symm

/-- Every edge has exactly one orientation towards the chosen root. -/
theorem zz7d (h : G.IsTree) {r u v : V} (hAdj : G.Adj u v) :
    rootward h r u = v ↔ rootward h r v ≠ u := by
  classical
  let p := treeWalk h u r
  let q := treeWalk h v r
  have hp : p.IsPath := zz0j h u r
  have hq : q.IsPath := zz0j h v r
  change p.snd = v ↔ q.snd ≠ u
  by_cases hv : v ∈ p.support
  · have hfirst : v = p.snd := h.isAcyclic.eq_snd_of_adj_start hp hAdj hv
    have hu : u ∉ q.support := by
      have hh := h.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
        hp.reverse hq.reverse hAdj (show v ∈ p.reverse.support by simpa using hv)
      simpa using hh
    exact iff_of_true hfirst.symm (fun hEq => hu (hEq ▸ q.getVert_mem_support 1))
  · have hq_eq : q = .cons hAdj.symm p :=
      treeWalk_eq h _ ((Walk.cons_isPath_iff _ _).2 ⟨hp, hv⟩)
    have hfirst : q.snd = u := by rw [hq_eq]; exact p.snd_cons hAdj.symm
    exact iff_of_false (fun hEq => hv (hEq ▸ p.getVert_mem_support 1)) (not_not_intro hfirst)

/-- The vertices on the far side when starting at `u` and crossing towards `v`. -/
def side (h : G.IsTree) (u v : V) : Set V := {r | rootward h r u = v}

theorem side_compl (h : G.IsTree) {u v : V} (hAdj : G.Adj u v) :
    (side h u v)ᶜ = side h v u := by
  ext r
  exact (zz7d h (r := r) hAdj.symm).symm

theorem zz45 (h : G.IsTree) {u v : V} (hAdj : G.Adj u v) : v ∈ side h u v := by
  change rootward h v u = v
  rw [rootward, treeWalk_eq h _ (.cons .nil (by simpa using hAdj.ne) :
    (Walk.cons hAdj Walk.nil).IsPath)]
  exact Walk.nil.snd_cons hAdj

theorem side_strict_nested (h : G.IsTree) {u v w : V} (huv : G.Adj u v)
    (hvw : G.Adj v w) (huw : u ≠ w) : side h v w ⊂ side h u v := by
  apply Set.ssubset_iff_exists.mpr
  refine ⟨?_, v, zz45 h huv, ?_⟩
  · intro r hr
    change rootward h r v = w at hr
    exact (zz7d h huv).2 (fun heq => huw (heq.symm.trans hr))
  · change rootward h v v ≠ w
    rw [zz4u]
    exact hvw.ne

theorem side_card_add [Finite V] (h : G.IsTree) {u v : V} (hAdj : G.Adj u v) :
    (side h u v).ncard + (side h v u).ncard = Nat.card V := by
  rw [← side_compl h hAdj]
  exact Set.ncard_add_ncard_compl _

theorem side_card_map (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) (u v : V) :
    (side hG u v).ncard = (side hH (e u) (e v)).ncard :=
  Set.ncard_congr' (e.toEquiv.subtypeEquiv fun r => by
    change rootward hG r u = v ↔ rootward hH (e r) (e u) = e v
    rw [rootward_map]
    exact e.injective.eq_iff.symm)

theorem zz7b {u r s : V} (p : G.Walk u r) (hadj : G.Adj r s) (hne : u ≠ r) :
    (p.concat hadj).snd = p.snd := by
  have hlen : 1 ≤ p.length := by
    have hpos := Walk.not_nil_iff_lt_length.mp (p.not_nil_of_ne hne)
    omega
  change (p.concat hadj).getVert 1 = p.getVert 1
  rw [Walk.concat_eq_append, Walk.getVert_append', if_pos hlen]

/-- Moving the root by an edge away from `u` does not change the first step from `u`. -/
theorem zz42 (h : G.IsTree) {u r s : V} (hrs : G.Adj r s)
    (hur : u ≠ r) (hus : u ≠ s) : rootward h r u = rootward h s u := by
  classical
  let p := treeWalk h u r
  let q := treeWalk h u s
  have hp : p.IsPath := zz0j h u r
  have hq : q.IsPath := zz0j h u s
  change p.snd = q.snd
  by_cases hmem : r ∈ q.support
  · have hq' := h.isAcyclic.path_concat hp hq hrs hmem
    rw [hq', zz7b p hrs hur]
  · have hp' : p = q.concat hrs.symm := treeWalk_eq h _ (hq.concat hmem hrs.symm)
    rw [hp', zz7b q hrs.symm hus]

theorem zz1o (h : G.IsTree) {u v r s : V} (huv : G.Adj u v)
    (hrs : G.Adj r s) (hr : r ∈ side h u v) (hs : s ∉ side h u v) : r = v ∧ s = u := by
  change rootward h r u = v at hr
  change rootward h s u ≠ v at hs
  have hru : u ≠ r := by
    intro hEq
    subst r
    rw [zz4u] at hr
    exact huv.ne hr
  by_cases hsu : s = u
  · subst s
    have hstep : rootward h r u = r := zz45 h hrs.symm
    exact ⟨hstep.symm.trans hr, rfl⟩
  · exact (hs ((zz42 h hrs hru (Ne.symm hsu)).symm.trans hr)).elim

theorem zz1s (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
  obtain ⟨ed, hed⟩ := e
  induction ed using Sym2.inductionOn with
  | _ a b => exact ⟨⟨(a, b), hed⟩, rfl⟩

/-- Point towards a side containing at least half the vertices. -/
def TowardCenter (h : G.IsTree) (d : G.Dart) : Prop :=
  Nat.card V ≤ 2 * (side h d.fst d.snd).ncard

theorem zz65 [Finite V] (h : G.IsTree) {a b : G.Dart}
    (ha : TowardCenter h a) (hb : TowardCenter h b) (hf : a.fst = b.fst) : a = b := by
  apply Dart.ext _ _
  refine Prod.ext hf ?_
  by_contra hne
  change Nat.card V ≤ 2 * (side h a.fst a.snd).ncard at ha
  change Nat.card V ≤ 2 * (side h b.fst b.snd).ncard at hb
  rw [← hf] at hb
  have hAdj : G.Adj a.fst b.snd := hf.symm ▸ b.adj
  have hlt := Set.ncard_lt_ncard (side_strict_nested h hAdj.symm a.adj (Ne.symm hne))
  have hadd := side_card_add h hAdj
  omega

theorem zz6y [Finite V] (h : G.IsTree) (d : G.Dart) :
    TowardCenter h d ∨ TowardCenter h d.symm := by
  change Nat.card V ≤ 2 * (side h d.fst d.snd).ncard ∨
    Nat.card V ≤ 2 * (side h d.snd d.fst).ncard
  have := side_card_add h d.adj
  omega

/-- A dart marks its start when pointing towards the center, and its edge otherwise. -/
noncomputable def dartMark (h : G.IsTree) (d : G.Dart) : V ⊕ G.edgeSet := by
  classical
  exact if TowardCenter h d then .inl d.fst else .inr ⟨d.edge, d.edge_mem⟩

theorem zz5n [Finite V] (h : G.IsTree) : Function.Injective (dartMark h) := by
  classical
  intro d f heq
  by_cases hd : TowardCenter h d <;> by_cases hf : TowardCenter h f <;>
    simp [dartMark, hd, hf] at heq
  · exact zz65 h hd hf heq
  · rcases (dart_edge_eq_iff d f).mp heq with hEq | hRev
    · exact hEq
    · subst d
      exact ((zz6y h f).elim hf hd).elim

private theorem zz79 [Finite V] : Finite G.edgeSet := by
  let : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  exact Finite.of_surjective (fun d : G.Dart => ⟨d.edge, d.edge_mem⟩) (fun ed =>
    ⟨(zz1s ed).choose, Subtype.ext (zz1s ed).choose_spec⟩)

private theorem card_marks [Finite V] (h : G.IsTree) :
    Nat.card (V ⊕ G.edgeSet) = Nat.card (Option G.Dart) := by
  classical
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option,
    G.dart_card_eq_twice_card_edges, ← G.edgeFinset_card]
  have := h.card_edgeFinset
  omega

/-- The single mark outside the range of the dart marking is the central feature. -/
theorem zz6t [Finite V] (h : G.IsTree) :
    ∃ m : V ⊕ G.edgeSet, (Set.range (dartMark h))ᶜ = {m} := by
  let := zz79 (G := G)
  let : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  let := Fintype.ofFinite G.Dart
  apply Set.ncard_eq_one.mp
  apply Set.ncard_compl_of_ncard_eq_add
  rw [Set.ncard_range_of_injective (zz5n h), card_marks h]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.add_comm 1]

noncomputable def centerMark [Finite V] (h : G.IsTree) : V ⊕ G.edgeSet :=
  (zz6t h).choose

theorem zz3k [Finite V] (h : G.IsTree) {m : V ⊕ G.edgeSet} :
    m = centerMark h ↔ m ∉ Set.range (dartMark h) := by
  change m ∈ ({centerMark h} : Set _) ↔ m ∈ (Set.range (dartMark h))ᶜ
  have hcenter : (Set.range (dartMark h))ᶜ = ({centerMark h} : Set _) :=
    (zz6t h).choose_spec
  exact Iff.of_eq (congrArg (fun s : Set (V ⊕ G.edgeSet) => m ∈ s) hcenter.symm)

noncomputable def expandMark [Finite V] (h : G.IsTree) : Option G.Dart → V ⊕ G.edgeSet
  | none => centerMark h
  | some d => dartMark h d

theorem zz4g [Finite V] (h : G.IsTree) : Function.Injective (expandMark h) := by
  have hn (d : G.Dart) : dartMark h d ≠ centerMark h := fun he =>
    (zz3k h).mp he (Set.mem_range_self d)
  rintro (_ | d) (_ | e) he
  · rfl
  · exact (hn e he.symm).elim
  · exact (hn d he).elim
  · exact congrArg some (zz5n h he)

noncomputable def markedTreeEquiv [Finite V] (h : G.IsTree) : Option G.Dart ≃ V ⊕ G.edgeSet := by
  letI := zz79 (G := G)
  exact Equiv.ofBijective (expandMark h)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨zz4g h, (card_marks h).symm⟩)

def isoMark (e : G ≃g H) : V ⊕ G.edgeSet → W ⊕ H.edgeSet
  | .inl v => .inl (e v)
  | .inr ed => .inr ⟨ed.val.map e, e.map_mem_edgeSet_iff.mpr ed.property⟩

def isoDart (e : G ≃g H) (d : G.Dart) : H.Dart :=
  ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩

theorem dartMark_map (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) (d : G.Dart) :
    dartMark hH (isoDart e d) = isoMark e (dartMark hG d) := by
  classical
  have he : TowardCenter hH (isoDart e d) ↔ TowardCenter hG d := by
    change Nat.card W ≤ 2 * (side hH (e d.fst) (e d.snd)).ncard ↔
      Nat.card V ≤ 2 * (side hG d.fst d.snd).ncard
    rw [← Nat.card_congr e.toEquiv, ← side_card_map hG hH e]
  by_cases hd : TowardCenter hG d
  · rw [dartMark, if_pos (he.mpr hd), dartMark, if_pos hd]
    rfl
  · rw [dartMark, if_neg (mt he.mp hd), dartMark, if_neg hd]
    rfl

theorem centerMark_map [Finite V] [Finite W] (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) :
    centerMark hH = isoMark e (centerMark hG) := by
  symm
  apply (zz3k hH).mpr
  rintro ⟨d, hd⟩
  have heq : isoDart e (isoDart e.symm d) = d :=
    Dart.ext _ _ (Prod.ext (e.apply_symm_apply d.fst) (e.apply_symm_apply d.snd))
  rw [← heq, dartMark_map hG hH e] at hd
  have hinj : Function.Injective (isoMark e) := by
    have he : isoMark e = Equiv.sumCongr e.toEquiv e.mapEdgeSet := by
      funext m
      cases m <;> rfl
    rw [he]
    exact Equiv.injective _
  exact (zz3k hG).mp rfl ⟨_, hinj hd⟩

/-- The marked-tree correspondence commutes with graph isomorphisms. -/
theorem expandMark_map [Finite V] [Finite W] (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H)
    (m : Option G.Dart) : expandMark hH (m.map (isoDart e)) = isoMark e (expandMark hG m) := by
  cases m with
  | none => exact centerMark_map hG hH e
  | some d => exact dartMark_map hG hH e d

abbrev GraphFamily {V : Type*} (P : SimpleGraph V → Prop) :=
  {G : SimpleGraph V // G.IsTree ∧ P G}

abbrev FreeOrDart {V : Type*} (P : SimpleGraph V → Prop) :=
  Σ G : GraphFamily P, Option G.val.Dart

abbrev VertexOrEdge {V : Type*} (P : SimpleGraph V → Prop) :=
  Σ G : GraphFamily P, V ⊕ G.val.edgeSet

def freeOrDartIso {V : Type*} {P : SimpleGraph V → Prop} (x y : FreeOrDart P) : Prop :=
  ∃ e : x.1.val ≃g y.1.val, x.2.map (isoDart e) = y.2

def vertexOrEdgeIso {V : Type*} {P : SimpleGraph V → Prop} (x y : VertexOrEdge P) : Prop :=
  ∃ e : x.1.val ≃g y.1.val, isoMark e x.2 = y.2

/-- Dissymmetry on isomorphism classes, restricted to any condition on the underlying tree. -/
noncomputable def markedTreesQuotEquiv [Finite V] (P : SimpleGraph V → Prop) :
    Quot (@freeOrDartIso V P) ≃ Quot (@vertexOrEdgeIso V P) :=
  Quot.congr (Equiv.sigmaCongrRight fun G => markedTreeEquiv G.property.1) (by
    intro x y
    change (∃ e : x.1.val ≃g y.1.val, x.2.map (isoDart e) = y.2) ↔
      ∃ e : x.1.val ≃g y.1.val,
        isoMark e (expandMark x.1.property.1 x.2) = expandMark y.1.property.1 y.2
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e, ?_⟩
      rw [← expandMark_map x.1.property.1 y.1.property.1 e, he]
    · rintro ⟨e, he⟩
      exact ⟨e, zz4g y.1.property.1
        ((expandMark_map x.1.property.1 y.1.property.1 e x.2).trans he)⟩)

abbrev DartFamily {V : Type*} (P : SimpleGraph V → Prop) :=
  Σ G : GraphFamily P, G.val.Dart

abbrev VertexFamily {V : Type*} (P : SimpleGraph V → Prop) :=
  Σ _ : GraphFamily P, V

abbrev EdgeFamily {V : Type*} (P : SimpleGraph V → Prop) :=
  Σ G : GraphFamily P, G.val.edgeSet

def graphIso {V : Type*} {P : SimpleGraph V → Prop} (x y : GraphFamily P) : Prop :=
  Nonempty (x.val ≃g y.val)

def dartIso {V : Type*} {P : SimpleGraph V → Prop} (x y : DartFamily P) : Prop :=
  ∃ e : x.1.val ≃g y.1.val, isoDart e x.2 = y.2

def vertexIso {V : Type*} {P : SimpleGraph V → Prop} (x y : VertexFamily P) : Prop :=
  ∃ e : x.1.val ≃g y.1.val, e x.2 = y.2

def edgeIso {V : Type*} {P : SimpleGraph V → Prop} (x y : EdgeFamily P) : Prop :=
  ∃ e : x.1.val ≃g y.1.val, x.2.val.map e = y.2.val

def splitFreeOrDart {V : Type*} (P : SimpleGraph V → Prop) :
    FreeOrDart P ≃ GraphFamily P ⊕ DartFamily P where
  toFun
    | ⟨G, none⟩ => .inl G
    | ⟨G, some d⟩ => .inr ⟨G, d⟩
  invFun
    | .inl G => ⟨G, none⟩
    | .inr ⟨G, d⟩ => ⟨G, some d⟩
  left_inv := by rintro ⟨G, (_ | _)⟩ <;> rfl
  right_inv := by rintro (G | ⟨G, d⟩) <;> rfl

def quotSumEquiv {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} :
    Quot (Sum.LiftRel r s) ≃ Quot r ⊕ Quot s where
  toFun := Quot.lift (Sum.map (Quot.mk r) (Quot.mk s)) (by
    intro a b hab
    cases hab with
    | inl hab => exact congrArg Sum.inl (Quot.sound hab)
    | inr hab => exact congrArg Sum.inr (Quot.sound hab))
  invFun := Sum.elim (Quot.map Sum.inl (fun _ _ => Sum.LiftRel.inl))
    (Quot.map Sum.inr (fun _ _ => Sum.LiftRel.inr))
  left_inv := by
    rintro ⟨a⟩
    cases a <;> rfl
  right_inv := by
    rintro (a | b)
    · induction a using Quot.ind
      rfl
    · induction b using Quot.ind
      rfl

def freeAndDartQuot {V : Type*} (P : SimpleGraph V → Prop) :
    Quot (@freeOrDartIso V P) ≃ Quot (@graphIso V P) ⊕ Quot (@dartIso V P) :=
  (Quot.congr (splitFreeOrDart P) (by
    rintro ⟨G, (_ | d)⟩ ⟨H, (_ | f)⟩ <;>
      simp [freeOrDartIso, splitFreeOrDart, Sum.liftRel_iff, graphIso, dartIso])).trans
    quotSumEquiv

def vertexAndEdgeQuot {V : Type*} (P : SimpleGraph V → Prop) :
    Quot (@vertexOrEdgeIso V P) ≃ Quot (@vertexIso V P) ⊕ Quot (@edgeIso V P) :=
  (Quot.congr (Equiv.sigmaSumDistrib (fun _ : GraphFamily P => V) (fun G => G.val.edgeSet)) (by
    rintro ⟨G, (v | d)⟩ ⟨H, (w | f)⟩ <;>
      simp [vertexOrEdgeIso, Equiv.sigmaSumDistrib, Sum.liftRel_iff, isoMark, vertexIso, edgeIso,
        Subtype.ext_iff])).trans
    quotSumEquiv

/-- Counting dissymmetry for any subfamily, including each leaf parity. -/
theorem markedTrees_count [Finite V] (P : SimpleGraph V → Prop) :
    Nat.card (Quot (@graphIso V P)) + Nat.card (Quot (@dartIso V P)) =
      Nat.card (Quot (@vertexIso V P)) + Nat.card (Quot (@edgeIso V P)) := by
  have (G : GraphFamily P) : Finite G.val.Dart := Finite.of_injective _ Dart.toProd_injective
  have (G : GraphFamily P) : Finite G.val.edgeSet := zz79
  rw [← Nat.card_sum, ← Nat.card_sum]
  exact Nat.card_congr ((freeAndDartQuot P).symm.trans
    ((markedTreesQuotEquiv P).trans (vertexAndEdgeQuot P)))

end A262395Dissymmetry

namespace A262395Split

open SimpleGraph A262395Glue A262395Dissymmetry

variable {V : Type*} {G : SimpleGraph V}

theorem zz6r (h : G.IsTree) {u v : V} (huv : G.Adj u v) :
    u ∉ side h u v := by
  change rootward h u u ≠ v
  rw [zz4u]
  exact huv.ne

abbrev farRoot (h : G.IsTree) {u v : V} (huv : G.Adj u v) : side h u v :=
  ⟨v, zz45 h huv⟩

abbrev nearRoot (h : G.IsTree) {u v : V} (huv : G.Adj u v) : ↥((side h u v)ᶜ) :=
  ⟨u, zz6r h huv⟩

/-- Reattach the two induced sides of an edge using only that edge. -/
noncomputable def splitEdgeIso (h : G.IsTree) {u v : V} (huv : G.Adj u v) :
    glue (G.induce (side h u v)) (G.induce (side h u v)ᶜ)
      (farRoot h huv) (nearRoot h huv) ≃g G := by
  classical
  refine ⟨Equiv.Set.sumCompl (side h u v), ?_⟩
  rintro (a | a) (b | b)
  · change G.Adj a b ↔ _
    simp [glue, SimpleGraph.edge]
  · change G.Adj a b ↔ _
    suffices G.Adj a b ↔ a = farRoot h huv ∧ b = nearRoot h huv by
      simpa [glue, SimpleGraph.edge] using this
    constructor
    · intro hab
      obtain ⟨ha, hb⟩ := zz1o h huv hab a.property b.property
      exact ⟨Subtype.ext ha, Subtype.ext hb⟩
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      exact huv.symm
  · change G.Adj a b ↔ _
    suffices G.Adj a b ↔ a = nearRoot h huv ∧ b = farRoot h huv by
      simpa [glue, SimpleGraph.edge] using this
    constructor
    · intro hab
      obtain ⟨hb, ha⟩ := zz1o h huv hab.symm b.property a.property
      exact ⟨Subtype.ext ha, Subtype.ext hb⟩
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      exact huv
  · change G.Adj a b ↔ _
    simp [glue, SimpleGraph.edge]

theorem zz49 (h : G.IsTree) {u v : V} (huv : G.Adj u v) :
    (G.induce (side h u v)).IsTree ∧ (G.induce (side h u v)ᶜ).IsTree := by
  have ht := (splitEdgeIso h huv).isTree_iff.mpr h
  exact ⟨zz4z ht, isTree_right_of_glue ht⟩

theorem zz1k {W : Type*} {H : SimpleGraph W} (f : G ≃g H) :
    freeLeafCount G = freeLeafCount H := by
  apply Set.ncard_congr'
  exact f.toEquiv.subtypeEquiv fun x => by
    change (G.neighborSet x).ncard = 1 ↔ (H.neighborSet (f x)).ncard = 1
    rw [Set.ncard_congr' (f.mapNeighborSet x)]

theorem plantedLeafCount_iso {W : Type*} {H : SimpleGraph W} (f : G ≃g H) (r : V) :
    plantedLeafCount G r = plantedLeafCount H (f r) := by
  classical
  apply Set.ncard_congr'
  exact f.toEquiv.subtypeEquiv fun x => by
    change ((G.neighborSet x).ncard = if x = r then 0 else 1) ↔
      ((H.neighborSet (f x)).ncard = if f x = f r then 0 else 1)
    rw [Set.ncard_congr' (f.mapNeighborSet x), f.injective.eq_iff]

theorem zz6f [Finite V] (h : G.IsTree) {u v : V} (huv : G.Adj u v) :
    freeLeafCount G = plantedLeafCount (G.induce (side h u v)) (farRoot h huv) +
      plantedLeafCount (G.induce (side h u v)ᶜ) (nearRoot h huv) :=
  (zz1k (splitEdgeIso h huv)).symm.trans (freeLeafCount_glue _ _ _ _)

end A262395Split

namespace A262395Planted

open SimpleGraph A262395Glue A262395Split

structure RootedOn (V : Type) where
  graph : SimpleGraph V
  tree : graph.IsTree
  root : V

structure Planted where
  carrier : Type
  finite : Finite carrier
  rooted : RootedOn carrier

instance (p : Planted) : Finite p.carrier := p.finite

def onFinite {V : Type} [Finite V] (p : RootedOn V) : Planted :=
  ⟨V, inferInstance, p⟩

def RootIso {V W : Type} (p : RootedOn V) (q : RootedOn W) :=
  {e : p.graph ≃g q.graph // e p.root = q.root}

def RootIso.refl {V : Type} (p : RootedOn V) : RootIso p p :=
  ⟨SimpleGraph.Iso.refl, rfl⟩

def RootIso.symm {V W : Type} {p : RootedOn V} {q : RootedOn W}
    (e : RootIso p q) : RootIso q p :=
  ⟨e.val.symm, e.val.toEquiv.symm_apply_eq.mpr e.property.symm⟩

def RootIso.trans {V W Z : Type} {p : RootedOn V} {q : RootedOn W} {r : RootedOn Z}
    (e : RootIso p q) (f : RootIso q r) : RootIso p r :=
  ⟨e.val.trans f.val, (congrArg f.val e.property).trans f.property⟩

def rootedOnSetoid (V : Type) : Setoid (RootedOn V) where
  r p q := Nonempty (RootIso p q)
  iseqv := ⟨fun p => ⟨RootIso.refl p⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

def plantedSetoid : Setoid Planted where
  r p q := Nonempty (RootIso p.rooted q.rooted)
  iseqv := ⟨fun p => ⟨RootIso.refl p.rooted⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev PlantedClass := Quotient plantedSetoid

def classOf (p : Planted) : PlantedClass := Quotient.mk _ p

noncomputable def classSize : PlantedClass → ℕ :=
  Quotient.lift (fun p => Nat.card p.carrier)
    (fun _ _ ⟨e⟩ => Nat.card_congr e.val.toEquiv)

noncomputable def classLeaves : PlantedClass → ℕ :=
  Quotient.lift (fun p => plantedLeafCount p.rooted.graph p.rooted.root)
    (fun _ _ ⟨e⟩ => (plantedLeafCount_iso e.val _).trans (by rw [e.property]))

noncomputable def pullback {V W : Type} (p : RootedOn V) (f : W ≃ V) : RootedOn W :=
  ⟨p.graph.comap f, (SimpleGraph.Iso.comap f p.graph).isTree_iff.mpr p.tree, f.symm p.root⟩

def pullbackIso {V W : Type} (p : RootedOn V) (f : W ≃ V) : RootIso (pullback p f) p :=
  ⟨SimpleGraph.Iso.comap f p.graph, f.apply_symm_apply p.root⟩

abbrev Grade (n : ℕ) := {p : PlantedClass // classSize p = n}

def gradeOfFin (n : ℕ) : Quotient (rootedOnSetoid (Fin n)) → Grade n :=
  Quotient.lift (fun p => ⟨classOf (onFinite p), Nat.card_fin n⟩) (fun _ _ hi =>
    Subtype.ext (Quotient.sound hi))

theorem gradeOfFin_injective (n : ℕ) : Function.Injective (gradeOfFin n) := by
  rintro ⟨p⟩ ⟨q⟩ he
  have hc : classOf (onFinite p) = classOf (onFinite q) := congrArg Subtype.val he
  have hr : Nonempty (RootIso p q) := Quotient.exact hc
  exact Quotient.sound hr

theorem gradeOfFin_surjective (n : ℕ) : Function.Surjective (gradeOfFin n) := by
  rintro ⟨⟨p⟩, hp⟩
  let e : p.carrier ≃ Fin n := Finite.equivFinOfCardEq hp
  refine ⟨Quotient.mk _ (pullback p.rooted e.symm), Subtype.ext ?_⟩
  exact Quotient.sound ⟨pullbackIso p.rooted e.symm⟩

noncomputable def gradeEquiv (n : ℕ) : Quotient (rootedOnSetoid (Fin n)) ≃ Grade n :=
  Equiv.ofBijective _ ⟨gradeOfFin_injective n, gradeOfFin_surjective n⟩

end A262395Planted

namespace A262395GlueCut

open SimpleGraph A262395Dissymmetry A262395Glue

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}

def leftHom : G →g glue G H v w :=
  (SimpleGraph.Hom.ofLE le_sup_left).comp SimpleGraph.Embedding.sumInl.toHom

def rightHom : H →g glue G H v w :=
  (SimpleGraph.Hom.ofLE le_sup_left).comp SimpleGraph.Embedding.sumInr.toHom

theorem glue_side_left (hG : G.IsTree) (ht : (glue G H v w).IsTree) (a : V) :
    (Sum.inl a : V ⊕ W) ∉ side ht (.inl v) (.inr w) := by
  let f : G →g glue G H v w := leftHom
  let p := treeWalk hG v a
  let p' := p.map f
  have hp' : p'.IsPath := (zz0j hG v a).map Sum.inl_injective
  change (treeWalk ht (f v) (f a)).snd ≠ .inr w
  rw [treeWalk_eq ht p' hp']
  change (p.map f).getVert 1 ≠ .inr w
  rw [Walk.getVert_map]
  exact Sum.inl_ne_inr

theorem glue_side_right (hH : H.IsTree) (ht : (glue G H v w).IsTree) (a : W) :
    (Sum.inr a : V ⊕ W) ∈ side ht (.inl v) (.inr w) := by
  let f : H →g glue G H v w := rightHom
  let p := treeWalk hH w a
  let p' := p.map f
  have hp' : p'.IsPath := (zz0j hH w a).map Sum.inr_injective
  have he : (glue G H v w).Adj (.inl v) (.inr w) := by simp [glue, SimpleGraph.edge]
  have hnot : (Sum.inl v : V ⊕ W) ∉ p'.support := by
    change (Sum.inl v : V ⊕ W) ∉ (p.map f).support
    rw [Walk.support_map]
    rintro ha
    obtain ⟨a, _, ha⟩ := List.mem_map.mp ha
    exact Sum.inr_ne_inl ha
  change (treeWalk ht (.inl v) (f a)).snd = .inr w
  rw [treeWalk_eq ht (.cons he p') ((Walk.cons_isPath_iff _ _).mpr ⟨hp', hnot⟩)]
  exact p'.snd_cons he

end A262395GlueCut

namespace A262395Darted

open SimpleGraph A262395Glue A262395Split A262395Dissymmetry
open A262395Planted
open A262395GlueCut

structure Darted where
  carrier : Type
  finite : Finite carrier
  graph : SimpleGraph carrier
  tree : graph.IsTree
  dart : graph.Dart

instance (d : Darted) : Finite d.carrier := d.finite

structure DartIso (d e : Darted) where
  iso : d.graph ≃g e.graph
  source : iso d.dart.fst = e.dart.fst
  target : iso d.dart.snd = e.dart.snd

def DartIso.refl (d : Darted) : DartIso d d := ⟨SimpleGraph.Iso.refl, rfl, rfl⟩

def DartIso.symm {d e : Darted} (f : DartIso d e) : DartIso e d :=
  ⟨f.iso.symm, f.iso.toEquiv.symm_apply_eq.mpr f.source.symm,
    f.iso.toEquiv.symm_apply_eq.mpr f.target.symm⟩

def DartIso.trans {d e f : Darted} (a : DartIso d e) (b : DartIso e f) : DartIso d f :=
  ⟨a.iso.trans b.iso, (congrArg b.iso a.source).trans b.source,
    (congrArg b.iso a.target).trans b.target⟩

def dartedSetoid : Setoid Darted where
  r d e := Nonempty (DartIso d e)
  iseqv := ⟨fun d => ⟨DartIso.refl d⟩, fun ⟨f⟩ => ⟨f.symm⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

abbrev DartedClass := Quotient dartedSetoid

def dartClass (p : Darted) : DartedClass := Quotient.mk _ p

noncomputable def dartSize : DartedClass → ℕ :=
  Quotient.lift (fun d => Nat.card d.carrier) (fun _ _ ⟨f⟩ => Nat.card_congr f.iso.toEquiv)

noncomputable def dartLeaves : DartedClass → ℕ :=
  Quotient.lift (fun d => freeLeafCount d.graph) (fun _ _ ⟨f⟩ => zz1k f.iso)

def farSide (d : Darted) : Set d.carrier := side d.tree d.dart.fst d.dart.snd

def near (d : Darted) : Planted :=
  onFinite ⟨d.graph.induce (farSide d)ᶜ, (zz49 d.tree d.dart.adj).2,
    nearRoot d.tree d.dart.adj⟩

def far (d : Darted) : Planted :=
  onFinite ⟨d.graph.induce (farSide d), (zz49 d.tree d.dart.adj).1,
    farRoot d.tree d.dart.adj⟩

theorem side_iso {d e : Darted} (f : DartIso d e) (x : d.carrier) :
    x ∈ farSide d ↔ f.iso x ∈ farSide e := by
  change rootward d.tree x d.dart.fst = d.dart.snd ↔
    rootward e.tree (f.iso x) e.dart.fst = e.dart.snd
  rw [← f.source, ← f.target, rootward_map]
  exact f.iso.injective.eq_iff.symm

def nearIso {d e : Darted} (f : DartIso d e) : RootIso (near d).rooted (near e).rooted :=
  ⟨⟨f.iso.toEquiv.subtypeEquiv fun x => not_congr (side_iso f x), f.iso.map_adj_iff⟩,
    Subtype.ext f.source⟩

def farIso {d e : Darted} (f : DartIso d e) : RootIso (far d).rooted (far e).rooted :=
  ⟨⟨f.iso.toEquiv.subtypeEquiv (side_iso f), f.iso.map_adj_iff⟩, Subtype.ext f.target⟩

def split : DartedClass → PlantedClass × PlantedClass :=
  Quotient.lift (fun d => (classOf (near d), classOf (far d)))
    (fun _ _ ⟨f⟩ => Prod.ext (Quotient.sound ⟨nearIso f⟩) (Quotient.sound ⟨farIso f⟩))

theorem split_leaf_count (d : DartedClass) :
    dartLeaves d = classLeaves (split d).1 + classLeaves (split d).2 := by
  refine Quotient.inductionOn d ?_
  intro d
  exact (zz6f d.tree d.dart.adj).trans (Nat.add_comm _ _)

theorem split_size (d : DartedClass) :
    classSize (split d).1 + classSize (split d).2 = dartSize d := by
  refine Quotient.inductionOn d ?_
  intro d
  change Nat.card ↥((farSide d)ᶜ) + Nat.card (farSide d) = Nat.card d.carrier
  rw [add_comm]
  exact Set.ncard_add_ncard_compl _

def join (p q : Planted) : Darted where
  carrier := p.carrier ⊕ q.carrier
  finite := inferInstance
  graph := glue p.rooted.graph q.rooted.graph p.rooted.root q.rooted.root
  tree := glue_isTree p.rooted.tree q.rooted.tree p.rooted.root q.rooted.root
  dart := ⟨(.inl p.rooted.root, .inr q.rooted.root), by simp [glue, SimpleGraph.edge]⟩

def joinIso {p p' q q' : Planted} (f : RootIso p.rooted p'.rooted) (g : RootIso q.rooted q'.rooted) :
    DartIso (join p q) (join p' q') := by
  refine ⟨⟨Equiv.sumCongr f.val.toEquiv g.val.toEquiv, ?_⟩, ?_, ?_⟩
  · rintro (a | a) (b | b)
    · change (join p' q').graph.Adj (.inl (f.val a)) (.inl (f.val b)) ↔ _
      simpa [join, glue, SimpleGraph.edge] using f.val.map_adj_iff (v := a) (w := b)
    · change (join p' q').graph.Adj (.inl (f.val a)) (.inr (g.val b)) ↔ _
      simp [join, glue, SimpleGraph.edge, ← f.property, ← g.property]
    · change (join p' q').graph.Adj (.inr (g.val a)) (.inl (f.val b)) ↔ _
      simp [join, glue, SimpleGraph.edge, ← f.property, ← g.property]
    · change (join p' q').graph.Adj (.inr (g.val a)) (.inr (g.val b)) ↔ _
      simpa [join, glue, SimpleGraph.edge] using g.val.map_adj_iff (v := a) (w := b)
  · exact congrArg Sum.inl f.property
  · exact congrArg Sum.inr g.property

def joinClass (a b : PlantedClass) : DartedClass :=
  Quotient.liftOn₂ a b (fun p q => dartClass (join p q))
    (fun _ _ _ _ ⟨f⟩ ⟨g⟩ => Quotient.sound ⟨joinIso f g⟩)

noncomputable def rejoinIso (d : Darted) : DartIso (join (near d) (far d)) d := by
  classical
  let f := glueComm (near d).rooted.graph (far d).rooted.graph
    (near d).rooted.root (far d).rooted.root
  exact ⟨f.trans (splitEdgeIso d.tree d.dart.adj), rfl, rfl⟩

theorem join_split (a : DartedClass) : joinClass (split a).1 (split a).2 = a := by
  refine Quotient.inductionOn a ?_
  intro d
  exact Quotient.sound ⟨rejoinIso d⟩

private theorem joinNear_mem (p q : Planted) (x : p.carrier) :
    Sum.inl x ∈ (farSide (join p q))ᶜ :=
  glue_side_left p.rooted.tree (join p q).tree x

private theorem joinFar_mem (p q : Planted) (x : q.carrier) :
    Sum.inr x ∈ farSide (join p q) :=
  glue_side_right q.rooted.tree (join p q).tree x

noncomputable def joinNearIso (p q : Planted) : RootIso p.rooted (near (join p q)).rooted := by
  let coe : p.carrier → (near (join p q)).carrier := fun x => ⟨Sum.inl x, joinNear_mem p q x⟩
  have hi : Function.Injective coe := fun _ _ eq => Sum.inl_injective (congrArg Subtype.val eq)
  have hs : Function.Surjective coe := by
    rintro ⟨a | b, h⟩
    · exact ⟨a, rfl⟩
    · exact (h (joinFar_mem p q b)).elim
  refine ⟨⟨Equiv.ofBijective coe ⟨hi, hs⟩, ?_⟩, rfl⟩
  intro a b
  change (join p q).graph.Adj (.inl a) (.inl b) ↔ p.rooted.graph.Adj a b
  simp [join, glue, SimpleGraph.edge]

noncomputable def joinFarIso (p q : Planted) : RootIso q.rooted (far (join p q)).rooted := by
  let coe : q.carrier → (far (join p q)).carrier := fun x => ⟨Sum.inr x, joinFar_mem p q x⟩
  have hi : Function.Injective coe := fun _ _ eq => Sum.inr_injective (congrArg Subtype.val eq)
  have hs : Function.Surjective coe := by
    rintro ⟨a | b, h⟩
    · exact (joinNear_mem p q a h).elim
    · exact ⟨b, rfl⟩
  refine ⟨⟨Equiv.ofBijective coe ⟨hi, hs⟩, ?_⟩, rfl⟩
  intro a b
  change (join p q).graph.Adj (.inr a) (.inr b) ↔ q.rooted.graph.Adj a b
  simp [join, glue, SimpleGraph.edge]

theorem split_join (a b : PlantedClass) : split (joinClass a b) = (a, b) := by
  refine Quotient.inductionOn₂ a b ?_
  intro p q
  exact Prod.ext (Quotient.sound ⟨(joinNearIso p q).symm⟩)
    (Quotient.sound ⟨(joinFarIso p q).symm⟩)

/-- The ordered pair of rooted halves is equivalent to a tree with a marked dart. -/
def dartedEquiv : DartedClass ≃ PlantedClass × PlantedClass where
  toFun := split
  invFun ab := joinClass ab.1 ab.2
  left_inv := join_split
  right_inv ab := split_join ab.1 ab.2

end A262395Darted

namespace A262395GraphParity

open OMA.S_oeis_a262395

def isoSetoid {n : ℕ} (p : SimpleGraph (Fin n) → Prop) : Setoid {G // p G} where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
    fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

abbrev AllClasses (n : ℕ) := Quotient (isoSetoid (fun G : SimpleGraph (Fin n) => G.IsTree))

def classOf {n : ℕ} (G : {G : SimpleGraph (Fin n) // G.IsTree}) : AllClasses n :=
  Quotient.mk _ G

end A262395GraphParity

namespace A262395MarkedCount

open SimpleGraph OMA.S_oeis_a262395 A262395Dissymmetry

abbrev LeafParity {n : ℕ} (e : Bool) (G : SimpleGraph (Fin n)) : Prop :=
  Even (leaves G) ↔ e = true

noncomputable def dartCount (n : ℕ) (e : Bool) : ℕ :=
  Nat.card (Quot (@dartIso (Fin n) (LeafParity e)))

noncomputable def vertexCount (n : ℕ) (e : Bool) : ℕ :=
  Nat.card (Quot (@vertexIso (Fin n) (LeafParity e)))

noncomputable def edgeCount (n : ℕ) (e : Bool) : ℕ :=
  Nat.card (Quot (@edgeIso (Fin n) (LeafParity e)))

theorem count_add_dart (n : ℕ) (e : Bool) :
    count n e + dartCount n e = vertexCount n e + edgeCount n e :=
  markedTrees_count (LeafParity e)

noncomputable def signedDart (n : ℕ) : ℤ := (dartCount n true : ℤ) - dartCount n false

noncomputable def signedVertex (n : ℕ) : ℤ := (vertexCount n true : ℤ) - vertexCount n false

noncomputable def signedEdge (n : ℕ) : ℤ := (edgeCount n true : ℤ) - edgeCount n false

theorem signed_count_eq (n : ℕ) :
    (count n true : ℤ) - count n false = signedVertex n + signedEdge n - signedDart n := by
  have he := congrArg (fun a : ℕ => (a : ℤ)) (count_add_dart n true)
  have ho := congrArg (fun a : ℕ => (a : ℤ)) (count_add_dart n false)
  push_cast at he ho
  unfold signedVertex signedEdge signedDart
  omega

end A262395MarkedCount

namespace A262395DartGrade

open SimpleGraph A262395Dissymmetry A262395Darted A262395Planted
open A262395MarkedCount A262395Glue A262395Split

abbrev Grade (n : ℕ) (e : Bool) :=
  {d : DartedClass // dartSize d = n ∧ (Even (dartLeaves d) ↔ e = true)}

def finRep {n : ℕ} {e : Bool} (d : DartFamily (LeafParity (n := n) e)) : Darted :=
  ⟨Fin n, inferInstance, d.1.val, d.1.property.1, d.2⟩

noncomputable def gradeOfFin (n : ℕ) (e : Bool) :
    Quot (@dartIso (Fin n) (LeafParity e)) → Grade n e :=
  Quot.lift (fun d => ⟨dartClass (finRep d), Nat.card_fin n, d.1.property.2⟩) (by
    intro d d' hh
    obtain ⟨f, hf⟩ := hh
    apply Subtype.ext
    exact Quotient.sound ⟨⟨f, congrArg (fun a : d'.1.val.Dart => a.fst) hf,
      congrArg (fun a : d'.1.val.Dart => a.snd) hf⟩⟩)

theorem gradeOfFin_injective (n : ℕ) (e : Bool) : Function.Injective (gradeOfFin n e) := by
  rintro ⟨d⟩ ⟨d'⟩ hh
  have hc : dartClass (finRep d) = dartClass (finRep d') := congrArg Subtype.val hh
  have hi : Nonempty (DartIso (finRep d) (finRep d')) := Quotient.exact hc
  obtain ⟨f⟩ := hi
  apply Quot.sound
  refine ⟨f.iso, ?_⟩
  exact Dart.toProd_injective (Prod.ext f.source f.target)

theorem gradeOfFin_surjective (n : ℕ) (e : Bool) : Function.Surjective (gradeOfFin n e) := by
  rintro ⟨⟨d⟩, hs, hp⟩
  let v : d.carrier ≃ Fin n := Finite.equivFinOfCardEq hs
  let G := d.graph.comap v.symm
  let f := SimpleGraph.Iso.comap v.symm d.graph
  have hG : G.IsTree := f.isTree_iff.mpr d.tree
  have hl : freeLeafCount G = freeLeafCount d.graph := zz1k f
  have hpar : LeafParity e G := by
    change Even (freeLeafCount G) ↔ e = true
    rw [hl]
    exact hp
  let d' : G.Dart := ⟨(v d.dart.fst, v d.dart.snd), f.symm.map_adj_iff.mpr d.dart.adj⟩
  refine ⟨Quot.mk _ ⟨⟨G, hG, hpar⟩, d'⟩, Subtype.ext ?_⟩
  exact Quotient.sound ⟨⟨f, v.symm_apply_apply d.dart.fst, v.symm_apply_apply d.dart.snd⟩⟩

noncomputable def gradeEquiv (n : ℕ) (e : Bool) :
    Quot (@dartIso (Fin n) (LeafParity e)) ≃ Grade n e :=
  Equiv.ofBijective _ ⟨gradeOfFin_injective n e, gradeOfFin_surjective n e⟩

abbrev PairGrade (n : ℕ) (e : Bool) :=
  {p : PlantedClass × PlantedClass // classSize p.1 + classSize p.2 = n ∧
    (Even (classLeaves p.1 + classLeaves p.2) ↔ e = true)}

noncomputable def markedDartsPairEquiv (n : ℕ) (e : Bool) :
    Quot (@dartIso (Fin n) (LeafParity e)) ≃ PairGrade n e :=
  (gradeEquiv n e).trans (dartedEquiv.subtypeEquiv fun d => by
    change _ ↔ (classSize (split d).1 + classSize (split d).2 = n ∧
      (Even (classLeaves (split d).1 + classLeaves (split d).2) ↔ e = true))
    rw [split_size, split_leaf_count])

theorem zz3l (n : ℕ) (e : Bool) : dartCount n e = Nat.card (PairGrade n e) :=
  Nat.card_congr (markedDartsPairEquiv n e)

end A262395DartGrade

namespace A262395PlantedSeries

open SimpleGraph A262395Planted PowerSeries
open scoped PowerSeries

theorem zz3b (p : PlantedClass) : 0 < classSize p := by
  refine Quotient.inductionOn p ?_
  intro p
  let _ : Nonempty p.carrier := ⟨p.rooted.root⟩
  exact Nat.card_pos

instance rootedOnFinite {V : Type} [Finite V] : Finite (RootedOn V) :=
  Finite.of_injective (fun p : RootedOn V => (p.graph, p.root)) (by
    rintro ⟨G, hG, r⟩ ⟨H, hH, s⟩ eq
    have h₁ : G = H := congrArg Prod.fst eq
    have h₂ : r = s := congrArg Prod.snd eq
    subst H
    subst s
    rfl)

instance gradeFinite (n : ℕ) : Finite (Grade n) := Finite.of_equiv _ (gradeEquiv n)

abbrev Through (n : ℕ) := {p : PlantedClass // classSize p ≤ n}

def gradedToThrough (n : ℕ) : (Σ k : Fin (n + 1), Grade k) → Through n :=
  fun ⟨k, a⟩ => ⟨a.val, a.property.symm ▸ (Nat.lt_succ_iff.mp k.isLt)⟩

instance throughFinite (n : ℕ) : Finite (Through n) :=
  Finite.of_surjective (gradedToThrough n) (by
    intro a
    exact ⟨⟨⟨classSize a.val, Nat.lt_succ_iff.mpr a.property⟩, ⟨a.val, rfl⟩⟩, rfl⟩)

noncomputable def ordinary (n : ℕ) : ℚ := Nat.card (Grade n)

noncomputable def plantedSign (p : PlantedClass) : ℚ := (-1 : ℚ) ^ classLeaves p

noncomputable def signed (n : ℕ) : ℚ :=
  @Finset.sum (Grade n) ℚ _ (@Finset.univ _ (Fintype.ofFinite _)) (fun p => plantedSign p.val)

noncomputable def ordinarySeries : ℚ⟦X⟧ := PowerSeries.mk ordinary

noncomputable def signedSeries : ℚ⟦X⟧ := PowerSeries.mk signed

instance no_grade_zero : IsEmpty (Grade 0) :=
  ⟨fun p => (zz3b p.val).ne' p.property⟩

theorem zz2r : ordinary 0 = 0 := by simp [ordinary]

theorem signed_zero : signed 0 = 0 := by simp [signed]

end A262395PlantedSeries

namespace A262395Branches

open SimpleGraph A262395Dissymmetry A262395Split

variable {V : Type*} {G : SimpleGraph V}

abbrev BranchVertex (h : G.IsTree) (root : V) :=
  Σ w : G.neighborSet root, side h root w.val

def branchVertexOrRoot (h : G.IsTree) (root : V) : BranchVertex h root ⊕ Unit → V
  | .inl p => p.2.val
  | .inr _ => root

theorem zz2p (h : G.IsTree) (root : V) (w : G.neighborSet root)
    (x : side h root w.val) : x.val ≠ root := by
  intro he
  apply zz6r h w.property
  exact (congrArg (fun v => v ∈ side h root w.val) he).mp x.property

theorem branch_index_eq (h : G.IsTree) (root : V) {w z : G.neighborSet root}
    {x : side h root w.val} {y : side h root z.val} (hxy : x.val = y.val) : w = z := by
  apply Subtype.ext
  have hx : rootward h x.val root = w.val := x.property
  have hy : rootward h y.val root = z.val := y.property
  rw [hxy] at hx
  exact hx.symm.trans hy

/-- Every non-root vertex has a unique branch, indexed by the first step from the root. -/
noncomputable def branchPartition (h : G.IsTree) (root : V) : BranchVertex h root ⊕ Unit ≃ V :=
  Equiv.ofBijective (branchVertexOrRoot h root) (by
    constructor
    · intro a b hab
      rcases a with ⟨w, x⟩ | ⟨⟩ <;> rcases b with ⟨z, y⟩ | ⟨⟩
      · change x.val = y.val at hab
        have hwz := branch_index_eq h root hab
        subst z
        have hxy : x = y := Subtype.ext hab
        subst y
        rfl
      · exact (zz2p h root w x hab).elim
      · exact (zz2p h root z y hab.symm).elim
      · rfl
    · intro x
      by_cases hx : x = root
      · exact ⟨.inr (), hx.symm⟩
      · let w : G.neighborSet root := ⟨rootward h x root, adj_rootward h (Ne.symm hx)⟩
        exact ⟨.inl ⟨w, ⟨x, rfl⟩⟩, rfl⟩)

theorem zz1r (h : G.IsTree) (root : V) (w : G.neighborSet root)
    (x : side h root w.val) : G.Adj root x.val ↔ x.val = w.val := by
  constructor
  · intro hx
    exact (zz45 h hx : rootward h x.val root = x.val).symm.trans x.property
  · intro hx
    rw [hx]
    exact w.property

theorem zz2z (h : G.IsTree) (root : V) {w z : G.neighborSet root}
    (hwz : w ≠ z) (x : side h root w.val) (y : side h root z.val) : ¬G.Adj x.val y.val := by
  intro hxy
  have hy : y.val ∉ side h root w.val := by
    intro hmem
    exact hwz (branch_index_eq h root (x := ⟨y.val, hmem⟩) (y := y) rfl)
  exact zz2p h root z y (zz1o h w.property hxy x.property hy).2

theorem branch_isTree (h : G.IsTree) (root : V) (w : G.neighborSet root) :
    (G.induce (side h root w.val)).IsTree :=
  (zz49 h w.property).1

end A262395Branches

namespace A262395BranchIso

open SimpleGraph A262395Dissymmetry A262395Branches

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def branchRoot (h : G.IsTree) (r : V) (w : G.neighborSet r) : side h r w.val :=
  ⟨w.val, zz45 h w.property⟩

def neighborEquiv (e : G ≃g H) {r : V} {s : W} (er : e r = s) :
    G.neighborSet r ≃ H.neighborSet s :=
  e.toEquiv.subtypeEquiv (fun v => by
    change G.Adj r v ↔ H.Adj s (e v)
    rw [← er]
    exact e.map_adj_iff.symm)

def branchIso (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) {r : V} {s : W}
    (er : e r = s) (w : G.neighborSet r) :
    G.induce (side hG r w.val) ≃g H.induce (side hH s (neighborEquiv e er w).val) where
  toEquiv := e.toEquiv.subtypeEquiv (fun v => by
    change rootward hG v r = w.val ↔ rootward hH (e v) s = e w.val
    rw [← er, rootward_map]
    exact e.injective.eq_iff.symm)
  map_rel_iff' := e.map_adj_iff

theorem branchIso_root (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) {r : V} {s : W}
    (er : e r = s) (w : G.neighborSet r) :
    branchIso hG hH e er w (branchRoot hG r w) = branchRoot hH s (neighborEquiv e er w) := by
  rfl

variable (hG : G.IsTree) (hH : H.IsTree) (r : V) (s : W)
variable (b : G.neighborSet r ≃ H.neighborSet s)
variable (f : ∀ w, G.induce (side hG r w.val) ≃g H.induce (side hH s (b w).val))

noncomputable def combineEquiv : V ≃ W :=
  (branchPartition hG r).symm.trans
    ((Equiv.sumCongr (Equiv.sigmaCongr b (fun w => (f w).toEquiv)) (Equiv.refl Unit)).trans
      (branchPartition hH s))

@[simp] theorem zz3n : combineEquiv hG hH r s b f r = s := by
  change combineEquiv hG hH r s b f (branchPartition hG r (.inr ())) = s
  simp [combineEquiv]
  rfl

@[simp] theorem zz1t (w) (x : side hG r w.val) :
    combineEquiv hG hH r s b f x.val = (f w x).val := by
  change combineEquiv hG hH r s b f (branchPartition hG r (.inl ⟨w, x⟩)) = (f w x).val
  simp [combineEquiv]
  rfl

variable (hf : ∀ w, f w (branchRoot hG r w) = branchRoot hH s (b w))

include hf in
theorem zz6w (w) (x : side hG r w.val) :
    (f w x).val = (b w).val ↔ x.val = w.val := by
  change (f w x).val = (branchRoot hH s (b w)).val ↔ x.val = (branchRoot hG r w).val
  rw [← hf w, ← Subtype.ext_iff]
  exact (f w).injective.eq_iff.trans Subtype.ext_iff

include hf in
/-- Branch isomorphisms carrying the branch roots glue to a rooted tree isomorphism. -/
noncomputable def combineIso : G ≃g H where
  toEquiv := combineEquiv hG hH r s b f
  map_rel_iff' := by
    intro x y
    obtain ⟨a, rfl⟩ := (branchPartition hG r).surjective x
    obtain ⟨c, rfl⟩ := (branchPartition hG r).surjective y
    rcases a with ⟨w, x⟩ | ⟨⟩ <;> rcases c with ⟨z, y⟩ | ⟨⟩
    · change H.Adj (combineEquiv hG hH r s b f x.val) (combineEquiv hG hH r s b f y.val) ↔
        G.Adj x.val y.val
      rw [zz1t, zz1t]
      by_cases h : w = z
      · subst z
        exact (f w).map_adj_iff
      · exact iff_of_false (zz2z hH s (b.injective.ne h) _ _)
          (zz2z hG r h _ _)
    · change H.Adj (combineEquiv hG hH r s b f x.val) (combineEquiv hG hH r s b f r) ↔ G.Adj x.val r
      rw [zz1t, zz3n, H.adj_comm, G.adj_comm,
        zz1r hH s (b w), zz1r hG r w]
      exact zz6w hG hH r s b f hf w x
    · change H.Adj (combineEquiv hG hH r s b f r) (combineEquiv hG hH r s b f y.val) ↔ G.Adj r y.val
      rw [zz1t, zz3n, zz1r hH s (b z), zz1r hG r z]
      exact zz6w hG hH r s b f hf z y
    · change H.Adj (combineEquiv hG hH r s b f r) (combineEquiv hG hH r s b f r) ↔ G.Adj r r
      simp

theorem combineIso_root : combineIso hG hH r s b f hf r = s :=
  zz3n hG hH r s b f

/-- A rooted isomorphism is equivalent to a matching of the rooted branches. -/
theorem rootedIso_iff_match : (∃ e : G ≃g H, e r = s) ↔
    ∃ b : G.neighborSet r ≃ H.neighborSet s,
      ∀ w, ∃ i : G.induce (side hG r w.val) ≃g H.induce (side hH s (b w).val),
        i (branchRoot hG r w) = branchRoot hH s (b w) := by
  constructor
  · rintro ⟨e, er⟩
    exact ⟨neighborEquiv e er, fun w => ⟨branchIso hG hH e er w, branchIso_root hG hH e er w⟩⟩
  · rintro ⟨b, hb⟩
    classical
    choose f hf using hb
    exact ⟨combineIso hG hH r s b f hf, combineIso_root hG hH r s b f hf⟩

/-- Two finite families give the same multiset exactly when an index bijection matches their entries. -/
theorem zz26 {α β γ : Type*} [Fintype α] [Fintype β] (f : α → γ) (g : β → γ) :
    ((Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g) ↔
      ∃ b : α ≃ β, ∀ a, f a = g (b a) := by
  classical
  constructor
  · intro heq
    have hc (c : γ) : Fintype.card {a // f a = c} = Fintype.card {a // g a = c} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have h := congrArg (Multiset.count c) heq
      simpa [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, eq_comm (a := c)] using h
    let m (c) := Fintype.equivOfCardEq (hc c)
    exact ⟨Equiv.ofFiberEquiv m, fun a => (Equiv.ofFiberEquiv_map m a).symm⟩
  · rintro ⟨b, hb⟩
    refine Multiset.map_eq_map_of_bij_of_nodup f g Finset.univ.nodup Finset.univ.nodup
      (fun a _ => b a) (fun a _ => ?_) (fun _ _ _ _ he => b.injective he) ?_ (fun a _ => hb a)
    · exact Finset.mem_univ _
    · intro a _
      obtain ⟨x, rfl⟩ := b.surjective a
      exact ⟨x, Finset.mem_univ _, rfl⟩

end A262395BranchIso

namespace A262395BranchClass

open SimpleGraph A262395Dissymmetry A262395Branches A262395BranchIso A262395Planted

abbrev BranchIndex (p : Planted) := p.rooted.graph.neighborSet p.rooted.root

noncomputable def branch (p : Planted) (w : BranchIndex p) : Planted :=
  onFinite ⟨p.rooted.graph.induce (side p.rooted.tree p.rooted.root w.val),
    branch_isTree p.rooted.tree p.rooted.root w, branchRoot p.rooted.tree p.rooted.root w⟩

noncomputable def branchesOn (p : Planted) : Multiset PlantedClass := by
  letI := Fintype.ofFinite (BranchIndex p)
  exact (Finset.univ : Finset (BranchIndex p)).val.map (fun w => classOf (branch p w))

theorem zz6v (p q : Planted) :
    branchesOn p = branchesOn q ↔ Nonempty (RootIso p.rooted q.rooted) := by
  classical
  let := Fintype.ofFinite (BranchIndex p)
  let := Fintype.ofFinite (BranchIndex q)
  change (Finset.univ : Finset (BranchIndex p)).val.map (fun w => classOf (branch p w)) =
    (Finset.univ : Finset (BranchIndex q)).val.map (fun w => classOf (branch q w)) ↔ _
  rw [zz26]
  constructor
  · rintro ⟨b, hb⟩
    have hc (w) : Nonempty (RootIso (branch p w).rooted (branch q (b w)).rooted) :=
      Quotient.exact (hb w)
    have h := (rootedIso_iff_match p.rooted.tree q.rooted.tree p.rooted.root q.rooted.root).mpr
      ⟨b, fun w => by obtain ⟨e⟩ := hc w; exact ⟨e.val, e.property⟩⟩
    obtain ⟨e, he⟩ := h
    exact ⟨⟨e, he⟩⟩
  · rintro ⟨⟨e, he⟩⟩
    refine ⟨neighborEquiv e he, fun w => Quotient.sound ?_⟩
    exact ⟨⟨branchIso p.rooted.tree q.rooted.tree e he w, branchIso_root p.rooted.tree q.rooted.tree e he w⟩⟩

/-- The multiset of rooted branch classes of a planted tree. -/
noncomputable def branches : PlantedClass → Multiset PlantedClass :=
  Quotient.lift branchesOn (fun p q h => (zz6v p q).mpr h)

theorem zz22 : Function.Injective branches := by
  rintro ⟨p⟩ ⟨q⟩ h
  exact Quotient.sound ((zz6v p q).mp h)

end A262395BranchClass

namespace A262395Graft

open SimpleGraph A262395Dissymmetry A262395BranchIso
open scoped BigOperators

variable {I : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)

abbrev Carrier (V : I → Type*) := (Σ i, V i) ⊕ Unit

def center : Carrier V := .inr ()

def embed (i : I) (u : V i) : Carrier V := .inl ⟨i, u⟩

def graftAdj : Carrier V → Carrier V → Prop
  | .inl ⟨i, x⟩, .inl ⟨j, y⟩ => ∃ h : i = j, (G j).Adj (h ▸ x) y
  | .inl ⟨i, x⟩, .inr _ => x = r i
  | .inr _, .inl ⟨j, y⟩ => y = r j
  | .inr _, .inr _ => False

def graft : SimpleGraph (Carrier V) where
  Adj := graftAdj G r
  symm := by
    constructor
    rintro (⟨i, x⟩ | ⟨⟩) (⟨j, y⟩ | ⟨⟩) h
    · obtain ⟨hij, hab⟩ := h
      subst j
      exact ⟨rfl, hab.symm⟩
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (⟨i, x⟩ | ⟨⟩) h
    · obtain ⟨hii, hh⟩ := h
      exact (G i).irrefl (show (G i).Adj x x from hh)
    · exact h

@[simp] theorem embed_adj (i : I) (x y : V i) :
    (graft G r).Adj (embed i x) (embed i y) ↔ (G i).Adj x y := by
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

@[simp] theorem center_adj (i : I) (x : V i) :
    (graft G r).Adj center (embed i x) ↔ x = r i := Iff.rfl

@[simp] theorem zz7i (i : I) (x : V i) :
    (graft G r).Adj (embed i x) center ↔ x = r i := Iff.rfl

theorem zz27 (i : I) : Function.Injective (embed (V := V) i) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

def embedHom (i : I) : G i →g graft G r where
  toFun := embed i
  map_rel' := fun h => (embed_adj G r _ _ _).mpr h

theorem graft_connected (h : ∀ i, (G i).IsTree) : (graft G r).Connected := by
  let _ : Nonempty (Carrier V) := ⟨center⟩
  have reach : ∀ x : Carrier V, (graft G r).Reachable center x := by
    rintro (⟨i, x⟩ | ⟨⟩)
    · exact ((center_adj G r i (r i)).mpr rfl).reachable.trans
        (((h i).connected.preconnected (r i) x).map (embedHom G r i))
    · exact .refl _
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

noncomputable def graftNeighborEquiv : I ≃ (graft G r).neighborSet center :=
  Equiv.ofBijective (fun i => ⟨embed i (r i), (center_adj G r i _).mpr rfl⟩) (by
    constructor
    · intro i j hij
      exact (Sigma.mk.inj (Sum.inl.inj (congrArg Subtype.val hij))).1
    · rintro ⟨(⟨i, x⟩ | ⟨⟩), hx⟩
      · change x = r i at hx
        subst x
        exact ⟨i, rfl⟩
      · exact hx.elim)

@[simp] theorem graftNeighborEquiv_val (i : I) : (graftNeighborEquiv G r i).val = embed i (r i) := rfl

theorem zz38 (i j : I) (x : V i) (y : V j) :
    (graft G r).Adj (embed i x) (embed j y) ↔ embed j y ∈ embed i '' (G i).neighborSet x := by
  constructor
  · rintro ⟨hij, h⟩
    subst j
    exact ⟨y, h, rfl⟩
  · rintro ⟨z, hz, he⟩
    have hij := (Sigma.mk.inj (Sum.inl.inj he)).1
    subst j
    have hzy := zz27 i he
    subst y
    exact ⟨rfl, hz⟩

theorem neighborSet_embed (i : I) (x : V i) [DecidableEq (V i)] :
    (graft G r).neighborSet (embed i x) =
      if x = r i then insert A262395Graft.center (embed i '' (G i).neighborSet x)
      else embed i '' (G i).neighborSet x := by
  ext z
  by_cases hx : x = r i <;> rcases z with ⟨j, y⟩ | ⟨⟩
  · change (graft G r).Adj (embed i x) (embed j y) ↔ embed j y ∈ _
    rw [if_pos hx, Set.mem_insert_iff, or_iff_right (show embed j y ≠ A262395Graft.center from Sum.inl_ne_inr)]
    exact zz38 G r i j x y
  · change (graft G r).Adj (embed i x) A262395Graft.center ↔ A262395Graft.center ∈ _
    rw [zz7i, if_pos hx]
    simp [hx]
  · change (graft G r).Adj (embed i x) (embed j y) ↔ embed j y ∈ _
    rw [if_neg hx]
    exact zz38 G r i j x y
  · change (graft G r).Adj (embed i x) A262395Graft.center ↔ A262395Graft.center ∈ _
    rw [zz7i, if_neg hx]
    simp [hx, A262395Graft.center, embed]

theorem zz4f (i : I) (x : V i) [DecidableEq (V i)] [Finite (V i)] :
    ((graft G r).neighborSet (embed i x)).ncard =
      ((G i).neighborSet x).ncard + if x = r i then 1 else 0 := by
  rw [neighborSet_embed]
  by_cases hx : x = r i
  · rw [if_pos hx, if_pos hx, Set.ncard_insert_of_notMem (by simp [A262395Graft.center, embed]),
      Set.ncard_image_of_injective _ (zz27 i)]
  · simp [hx, Set.ncard_image_of_injective _ (zz27 i)]

theorem zz3x : ((graft G r).neighborSet A262395Graft.center).ncard = Nat.card I :=
  Nat.card_congr (graftNeighborEquiv G r).symm

private theorem total_neighbors {A : Type*} [Fintype A] (X : SimpleGraph A) :
    (∑ a, (X.neighborSet a).ncard) = 2 * Nat.card X.edgeSet := by
  classical
  simp_rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
  rw [X.sum_degrees_eq_twice_card_edges, X.edgeFinset_card, Nat.card_eq_fintype_card]

theorem graft_isTree [Fintype I] [∀ i, Finite (V i)] (h : ∀ i, (G i).IsTree) :
    (graft G r).IsTree := by
  classical
  let _ (i : I) : Fintype (V i) := Fintype.ofFinite _
  rw [isTree_iff_connected_and_card]
  refine ⟨graft_connected G r h, ?_⟩
  have hg := total_neighbors (graft G r)
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hg
  change ((∑ i, ∑ x : V i, ((graft G r).neighborSet (embed i x)).ncard) +
    ∑ _ : Unit, ((graft G r).neighborSet center).ncard) = _ at hg
  have hi (i : I) : (∑ x : V i, ((graft G r).neighborSet (embed i x)).ncard) + 1 =
      2 * Nat.card (V i) := by
    simp_rw [zz4f]
    rw [Finset.sum_add_distrib, total_neighbors]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hc := (isTree_iff_connected_and_card.mp (h i)).2
    omega
  have he := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl fun i _ => hi i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at he
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] at he
  rw [zz3x] at hg
  simp only [Fintype.sum_unique] at hg
  rw [Nat.card_sum, Nat.card_sigma]
  have hu : Nat.card Unit = 1 := by simp
  omega

variable (h : ∀ i, (G i).IsTree) (t : (graft G r).IsTree)

include h in
theorem rootward_graft (i : I) (x : V i) : rootward t (embed i x) center = embed i (r i) := by
  let p : (graft G r).Walk (embed i (r i)) (embed i x) :=
    (treeWalk (h i) (r i) x).map (embedHom G r i)
  have hp : p.IsPath := (zz0j (h i) _ _).map (zz27 i)
  have hn : center ∉ p.support := by
    have hs : p.support = (treeWalk (h i) (r i) x).support.map (embedHom G r i) :=
      Walk.support_map (embedHom G r i) (treeWalk (h i) (r i) x)
    rw [hs]
    rintro hm
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hm
    exact Sum.inl_ne_inr hy
  have ha := (center_adj G r i _).mpr rfl
  unfold rootward
  rw [treeWalk_eq t (.cons ha p) (hp.cons hn)]
  exact Walk.snd_cons p ha

noncomputable def graftBranchEquiv (i : I) : V i ≃ side t center (embed i (r i)) :=
  Equiv.ofBijective (fun x => ⟨embed i x, rootward_graft G r h t i x⟩) (by
    constructor
    · intro x y he
      exact zz27 i (congrArg Subtype.val he)
    · rintro ⟨(⟨j, x⟩ | ⟨⟩), hx⟩
      · change rootward t (embed j x) center = embed i (r i) at hx
        rw [rootward_graft G r h t] at hx
        have hj := (Sigma.mk.inj (Sum.inl.inj hx)).1
        subst j
        exact ⟨x, rfl⟩
      · change rootward t center center = embed i (r i) at hx
        rw [zz4u] at hx
        exact (Sum.inr_ne_inl hx).elim)

noncomputable def graftBranchIso (i : I) :
    G i ≃g (graft G r).induce (side t center (graftNeighborEquiv G r i).val) where
  toEquiv := graftBranchEquiv G r h t i
  map_rel_iff' := embed_adj G r i _ _

theorem graftBranchIso_root (i : I) :
    graftBranchIso G r h t i (r i) = branchRoot t center (graftNeighborEquiv G r i) := rfl

end A262395Graft

namespace A262395Multiset

open SimpleGraph A262395BranchIso A262395BranchClass A262395Planted A262395Graft

variable {I : Type} [Fintype I]

/-- Join the roots of an indexed finite family of planted trees to a new root. -/
noncomputable def ofFamily (p : I → Planted) : Planted :=
  onFinite ⟨graft (fun i => (p i).rooted.graph) (fun i => (p i).rooted.root),
    graft_isTree (fun i => (p i).rooted.graph) (fun i => (p i).rooted.root) (fun i => (p i).rooted.tree),
    center⟩

noncomputable def graftIndex (p : I → Planted) : I ≃ BranchIndex (ofFamily p) :=
  graftNeighborEquiv (fun i => (p i).rooted.graph) (fun i => (p i).rooted.root)

theorem graftBranchClass (p : I → Planted) (i : I) :
    classOf (p i) = classOf (branch (ofFamily p) (graftIndex p i)) := by
  apply Quotient.sound
  exact ⟨⟨graftBranchIso (fun i => (p i).rooted.graph) (fun i => (p i).rooted.root)
      (fun i => (p i).rooted.tree) (ofFamily p).rooted.tree i,
    graftBranchIso_root (fun i => (p i).rooted.graph) (fun i => (p i).rooted.root)
      (fun i => (p i).rooted.tree) (ofFamily p).rooted.tree i⟩⟩

theorem zz3o (p : I → Planted) :
    branches (classOf (ofFamily p)) = (Finset.univ : Finset I).val.map (fun i => classOf (p i)) := by
  classical
  let := Fintype.ofFinite (BranchIndex (ofFamily p))
  change (Finset.univ : Finset (BranchIndex (ofFamily p))).val.map (fun i => classOf (branch (ofFamily p) i)) = _
  apply (zz26 _ _).mpr
  refine ⟨(graftIndex p).symm, fun w => ?_⟩
  calc
    classOf (branch (ofFamily p) w) =
        classOf (branch (ofFamily p) (graftIndex p ((graftIndex p).symm w))) :=
      congrArg (fun j => classOf (branch (ofFamily p) j)) ((graftIndex p).apply_symm_apply w).symm
    _ = classOf (p ((graftIndex p).symm w)) := (graftBranchClass p _).symm

theorem branches_surjective : Function.Surjective branches := by
  classical
  intro m
  let e := (Fintype.equivFin m.toEnumFinset).symm
  let p : Fin (Fintype.card m.toEnumFinset) → Planted := fun i => Quotient.out (e i).val.1
  refine ⟨classOf (ofFamily p), ?_⟩
  rw [zz3o]
  calc
    (Finset.univ : Finset (Fin (Fintype.card m.toEnumFinset))).val.map (fun i => classOf (p i)) =
        (Finset.univ : Finset m.toEnumFinset).val.map (fun i => i.val.1) :=
      (zz26 _ _).mpr ⟨e, fun i => Quotient.out_eq (e i).val.1⟩
    _ = m := by
      rw [Finset.univ_eq_attach, Finset.attach_val]
      change m.toEnumFinset.val.attach.map (Prod.fst ∘ Subtype.val) = m
      rw [← Multiset.map_map Prod.fst Subtype.val, Multiset.attach_map_val, Multiset.map_toEnumFinset_fst]

/-- A planted tree up to root-preserving isomorphism is a multiset of planted branches. -/
noncomputable def branchesEquiv : PlantedClass ≃ Multiset PlantedClass :=
  Equiv.ofBijective branches ⟨zz22, branches_surjective⟩

end A262395Multiset

namespace A262395GraftWeight

open SimpleGraph A262395Dissymmetry A262395Graft A262395Glue
open scoped BigOperators

variable {I : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)

def unfoldSubtypeSigma (P : ∀ i, V i → Prop) :
    {x : Σ i, V i // P x.1 x.2} ≃ Σ i, {v : V i // P i v} where
  toFun x := ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
  invFun x := ⟨⟨x.1, x.2.val⟩, x.2.property⟩
  left_inv := by rintro ⟨⟨i, x⟩, hx⟩; rfl
  right_inv := by rintro ⟨i, ⟨x, hx⟩⟩; rfl

theorem graft_size [Fintype I] [∀ i, Finite (V i)] :
    Nat.card (Carrier V) = (∑ i, Nat.card (V i)) + 1 := by
  rw [Nat.card_sum, Nat.card_sigma]
  simp

noncomputable def leafAt {A : Type*} (X : SimpleGraph A) (root : A) (k : ℕ) : ℕ := by
  classical
  exact {x | (X.neighborSet x).ncard = if x = root then k else 1}.ncard

/-- When the graft root is counted at prescribed degree k, all other leaves come from the branches. -/
theorem zz7g [Fintype I] [∀ i, Finite (V i)] (k : ℕ) :
    leafAt (graft G r) A262395Graft.center k =
      (∑ i, plantedLeafCount (G i) (r i)) + if Nat.card I = k then 1 else 0 := by
  classical
  let L (i : I) (x : V i) := ((G i).neighborSet x).ncard = if x = r i then 0 else 1
  let M (x : Carrier V) := ((graft G r).neighborSet x).ncard = if x = A262395Graft.center then k else 1
  have hL (x : Σ i, V i) : M (.inl x) ↔ L x.1 x.2 := by
    rcases x with ⟨i, x⟩
    change (((graft G r).neighborSet (embed i x)).ncard = if embed i x = A262395Graft.center then k else 1) ↔ L i x
    rw [if_neg (show embed i x ≠ A262395Graft.center from Sum.inl_ne_inr), zz4f]
    by_cases hx : x = r i <;> simp [L, hx]
  have hM (u : Unit) : M (.inr u) ↔ Nat.card I = k := by
    cases u
    change (((graft G r).neighborSet A262395Graft.center).ncard = if (A262395Graft.center : Carrier V) = A262395Graft.center then k else 1) ↔ _
    rw [if_pos rfl, zz3x]
  let e : {x // M x} ≃ (Σ i, {x // L i x}) ⊕ {u : Unit // Nat.card I = k} :=
    Equiv.subtypeSum.trans (Equiv.sumCongr ((Equiv.subtypeEquivRight hL).trans (unfoldSubtypeSigma L))
      (Equiv.subtypeEquivRight hM))
  have hm : leafAt (graft G r) A262395Graft.center k = ({x | M x} : Set (Carrier V)).ncard := by
    unfold leafAt
    apply congrArg Set.ncard
    ext x
    by_cases hx : x = A262395Graft.center <;> simp [M, hx]
  have hc : ({x | M x} : Set (Carrier V)).ncard =
      Nat.card ((Σ i, {x // L i x}) ⊕ {u : Unit // Nat.card I = k}) := Nat.card_congr e
  rw [hm, hc, Nat.card_sum, Nat.card_sigma]
  have hu : Nat.card {u : Unit // Nat.card I = k} = if Nat.card I = k then 1 else 0 := by
    by_cases hn : Nat.card I = k
    · rw [if_pos hn, Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : Unit => hn))]
      simp
    · rw [if_neg hn]
      exact Finite.card_eq_zero_iff.mpr ⟨fun u => hn u.property⟩
  have hw (i : I) : Nat.card {x // L i x} = plantedLeafCount (G i) (r i) := by
    calc
      Nat.card {x // L i x} = ({x | L i x} : Set (V i)).ncard := rfl
      _ = plantedLeafCount (G i) (r i) := by
        unfold plantedLeafCount
        apply congrArg Set.ncard
        ext x
        by_cases hx : x = r i <;> simp [L, hx]
  simp only [hu, hw]

theorem zz7s [Fintype I] [∀ i, Finite (V i)] :
    plantedLeafCount (graft G r) A262395Graft.center =
      (∑ i, plantedLeafCount (G i) (r i)) + if Nat.card I = 0 then 1 else 0 :=
  zz7g G r 0

theorem graft_freeLeafCount [Fintype I] [∀ i, Finite (V i)] :
    freeLeafCount (graft G r) =
      (∑ i, plantedLeafCount (G i) (r i)) + if Nat.card I = 1 then 1 else 0 := by
  classical
  simpa [freeLeafCount, leafAt] using zz7g G r 1

end A262395GraftWeight

namespace A262395BranchWeight

open SimpleGraph A262395Planted A262395BranchClass A262395Multiset A262395Graft
  A262395GraftWeight A262395Glue
open scoped BigOperators

noncomputable def classFreeLeaves : PlantedClass → ℕ :=
  Quotient.lift (fun p => freeLeafCount p.rooted.graph) (fun _ _ ⟨e⟩ => A262395Split.zz1k e.val)

theorem every_class_graft (q : PlantedClass) :
    ∃ (I : Type) (hI : Fintype I) (p : I → Planted), q = classOf (@ofFamily I hI p) := by
  let p := Quotient.out q
  let := Fintype.ofFinite (BranchIndex p)
  refine ⟨BranchIndex p, inferInstance, branch p, ?_⟩
  apply zz22
  calc
    branches q = branches (classOf p) := congrArg branches (Quotient.out_eq q).symm
    _ = branches (classOf (ofFamily (branch p))) := by rw [zz3o]; rfl

/-- Rooting adds one vertex. Summing the branch leaf counts omits only the root. -/
theorem zz06 (q : PlantedClass) :
    classSize q = ((branches q).map classSize).sum + 1 ∧
    classLeaves q = ((branches q).map classLeaves).sum + (if (branches q).card = 0 then 1 else 0) ∧
    classFreeLeaves q = ((branches q).map classLeaves).sum + (if (branches q).card = 1 then 1 else 0) := by
  obtain ⟨I, hI, p, rfl⟩ := every_class_graft q
  let _ : Fintype I := hI
  let G (i : I) := (p i).rooted.graph
  let r (i : I) := (p i).rooted.root
  let _ : ∀ i, Finite (p i).carrier := fun i => inferInstance
  rw [zz3o]
  simp only [Multiset.map_map, Multiset.card_map]
  refine ⟨?_, ?_, ?_⟩
  · exact graft_size (V := fun i => (p i).carrier)
  · change plantedLeafCount (graft G r) center =
      (∑ i, plantedLeafCount (G i) (r i)) + if Fintype.card I = 0 then 1 else 0
    rw [← Nat.card_eq_fintype_card]
    exact zz7s G r
  · change freeLeafCount (graft G r) =
      (∑ i, plantedLeafCount (G i) (r i)) + if Fintype.card I = 1 then 1 else 0
    rw [← Nat.card_eq_fintype_card]
    exact graft_freeLeafCount G r

end A262395BranchWeight

namespace A262395VertexGrade

open SimpleGraph A262395Dissymmetry A262395Planted A262395BranchWeight
open A262395MarkedCount A262395Glue A262395Split A262395BranchClass A262395Multiset

abbrev Grade (n : ℕ) (e : Bool) :=
  {c : PlantedClass // classSize c = n ∧ (Even (classFreeLeaves c) ↔ e = true)}

def finRep {n : ℕ} {e : Bool} (v : VertexFamily (LeafParity (n := n) e)) : Planted :=
  onFinite ⟨v.1.val, v.1.property.1, v.2⟩

noncomputable def gradeOfFin (n : ℕ) (e : Bool) :
    Quot (@vertexIso (Fin n) (LeafParity e)) → Grade n e :=
  Quot.lift (fun v => ⟨classOf (finRep v), Nat.card_fin n, v.1.property.2⟩) (by
    intro v w h
    obtain ⟨f, hf⟩ := h
    exact Subtype.ext (Quotient.sound ⟨⟨f, hf⟩⟩))

theorem gradeOfFin_injective (n : ℕ) (e : Bool) : Function.Injective (gradeOfFin n e) := by
  rintro ⟨v⟩ ⟨w⟩ h
  have h' : classOf (finRep v) = classOf (finRep w) := congrArg Subtype.val h
  have hf : Nonempty (RootIso (finRep v).rooted (finRep w).rooted) := Quotient.exact h'
  obtain ⟨f⟩ := hf
  exact Quot.sound ⟨f.val, f.property⟩

theorem gradeOfFin_surjective (n : ℕ) (e : Bool) : Function.Surjective (gradeOfFin n e) := by
  rintro ⟨⟨p⟩, hs, hp⟩
  let f : p.carrier ≃ Fin n := Finite.equivFinOfCardEq hs
  let q := pullback p.rooted f.symm
  have hq : LeafParity e q.graph := by
    change Even (freeLeafCount q.graph) ↔ e = true
    rw [zz1k (pullbackIso p.rooted f.symm).val]
    exact hp
  refine ⟨Quot.mk _ ⟨⟨q.graph, q.tree, hq⟩, q.root⟩, Subtype.ext ?_⟩
  exact Quotient.sound ⟨pullbackIso p.rooted f.symm⟩

abbrev Forest := Multiset PlantedClass

noncomputable def forestSize (m : Forest) : ℕ := (m.map classSize).sum

noncomputable def forestLeaves (m : Forest) : ℕ := (m.map classLeaves).sum

abbrev PlantedForestGrade (n : ℕ) := {m : Forest // forestSize m + 1 = n}

noncomputable def plantedForestEquiv (n : ℕ) : A262395Planted.Grade n ≃ PlantedForestGrade n :=
  branchesEquiv.subtypeEquiv fun p => by
    change classSize p = n ↔ forestSize (branches p) + 1 = n
    simp only [forestSize, (zz06 p).1]

end A262395VertexGrade

namespace A262395ForestProduct

open A262395Planted A262395PlantedSeries A262395VertexGrade

abbrev ForestAt (n : ℕ) := {m : Forest // forestSize m = n}

theorem zz4i (m : Forest) {p : PlantedClass} (hp : p ∈ m) :
    classSize p ≤ forestSize m := by
  induction m using Multiset.induction_on with
  | empty => simp at hp
  | cons a m ih =>
    rw [Multiset.mem_cons] at hp
    rcases hp with h | h
    · subst a
      simp [forestSize]
    · exact (ih h).trans (by simp [forestSize])

theorem forest_sign (m : Forest) : (m.map plantedSign).prod = (-1 : ℚ) ^ forestLeaves m := by
  induction m using Multiset.induction_on with
  | empty => simp [forestLeaves]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp [plantedSign, forestLeaves, pow_add]

end A262395ForestProduct

namespace A262395ForestCoeff

open PowerSeries A262395Planted A262395PlantedSeries A262395VertexGrade
open A262395ForestProduct
open scoped PowerSeries

noncomputable def plantedForestSuccEquiv (n : ℕ) : A262395Planted.Grade (n + 1) ≃ ForestAt n :=
  (plantedForestEquiv (n + 1)).trans (Equiv.refl Forest |>.subtypeEquiv fun m => by
    change forestSize m + 1 = n + 1 ↔ forestSize m = n
    omega)

instance forestAtFinite (n : ℕ) : Finite (ForestAt n) :=
  Finite.of_equiv _ (plantedForestSuccEquiv n)

noncomputable def forestSigned (n : ℕ) : ℚ :=
  @Finset.sum (ForestAt n) ℚ _ (@Finset.univ _ (Fintype.ofFinite _))
    (fun m => (-1 : ℚ) ^ forestLeaves m.val)

noncomputable def forestOrdinary (n : ℕ) : ℚ := Nat.card (ForestAt n)

theorem ordinary_succ (n : ℕ) : ordinary (n + 1) = forestOrdinary n := by
  unfold ordinary forestOrdinary
  rw [Nat.card_congr (plantedForestSuccEquiv n)]

theorem zz5g (n : ℕ) (hn : 0 < n) : signed (n + 1) = forestSigned n := by
  classical
  let _ : Fintype (A262395Planted.Grade (n + 1)) := Fintype.ofFinite _
  let _ : Fintype (ForestAt n) := Fintype.ofFinite _
  unfold signed forestSigned
  apply Fintype.sum_equiv (plantedForestSuccEquiv n)
  intro p
  have hleaf := (A262395BranchWeight.zz06 p.val).2.1
  have hn0 : (A262395BranchClass.branches p.val).card ≠ 0 := by
    intro h
    have he := Multiset.card_eq_zero.mp h
    have hsize := (A262395BranchWeight.zz06 p.val).1
    rw [p.property, he] at hsize
    simp at hsize
    omega
  rw [plantedSign, hleaf, if_neg hn0, add_zero]
  rfl

end A262395ForestCoeff

namespace A262395GradeSums

open A262395Planted A262395PlantedSeries

noncomputable def sumGrade {R : Type*} [AddCommMonoid R] (n : ℕ) (f : PlantedClass → R) : R :=
  @Finset.sum (Grade n) R _ (@Finset.univ _ (Fintype.ofFinite _)) (fun p => f p.val)

noncomputable def sumThrough {R : Type*} [AddCommMonoid R] (n : ℕ) (f : PlantedClass → R) : R :=
  @Finset.sum (Through n) R _ (@Finset.univ _ (Fintype.ofFinite _)) (fun p => f p.val)

noncomputable def sizeIndex {n : ℕ} (c : Through n) : Fin (n + 1) :=
  ⟨classSize c.val, Nat.lt_succ_iff.mpr c.property⟩

noncomputable def sizeIndexFiber {n : ℕ} (d : Fin (n + 1)) :
    {c : Through n // sizeIndex c = d} ≃ Grade d where
  toFun c := ⟨c.val.val, congrArg Fin.val c.property⟩
  invFun c := ⟨⟨c.val, c.property.symm ▸ Nat.lt_succ_iff.mp d.isLt⟩, Fin.ext c.property⟩
  left_inv := by intro c; rfl
  right_inv := by intro c; rfl

theorem zz7n {R : Type*} [AddCommMonoid R] (n : ℕ) (f : PlantedClass → R) :
    sumThrough n f = ∑ d : Fin (n + 1), sumGrade d f := by
  classical
  let _ : Fintype (Through n) := Fintype.ofFinite _
  unfold sumThrough
  calc
    _ = ∑ d : Fin (n + 1), ∑ c : {c : Through n // sizeIndex c = d}, f c.val.val :=
      (Fintype.sum_fiberwise (sizeIndex (n := n)) (fun c => f c.val)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      let _ : Fintype (Grade d) := Fintype.ofFinite _
      exact Fintype.sum_equiv (sizeIndexFiber d) _ _ (fun _ => rfl)

theorem plantedSign_sq (p : PlantedClass) : plantedSign p ^ 2 = 1 := by
  unfold plantedSign
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem plantedSign_pow (p : PlantedClass) (n : ℕ) :
    plantedSign p ^ n = if n % 2 = 0 then 1 else plantedSign p := by
  have h := Nat.mod_add_div n 2
  calc
    _ = plantedSign p ^ (n % 2) * (plantedSign p ^ 2) ^ (n / 2) := by rw [← pow_mul, ← pow_add, h]
    _ = _ := by
      by_cases he : n % 2 = 0
      · simp [plantedSign_sq, he]
      · have ho : n % 2 = 1 := by omega
        simp [plantedSign_sq, ho]

theorem sumGrade_ones (n : ℕ) : sumGrade n (fun _ => (1 : ℚ)) = ordinary n := by
  let _ : Fintype (Grade n) := Fintype.ofFinite _
  simp [sumGrade, ordinary, Nat.card_eq_fintype_card]

theorem sumGrade_sign_pow (n k : ℕ) : sumGrade n (fun p => plantedSign p ^ k) =
    if k % 2 = 0 then ordinary n else signed n := by
  by_cases he : k % 2 = 0
  · simpa only [plantedSign_pow, if_pos he] using sumGrade_ones n
  · simp only [plantedSign_pow, if_neg he, sumGrade, signed]

end A262395GradeSums

namespace A262395VertexSign

open SimpleGraph A262395Planted A262395PlantedSeries A262395GradeSums
open A262395VertexGrade A262395MarkedCount A262395ForestCoeff A262395BranchWeight

noncomputable def freeSign (p : PlantedClass) : ℚ := (-1 : ℚ) ^ classFreeLeaves p

theorem sum_sign_eq {I : Type*} [Fintype I] (leaves : I → ℕ) :
    (∑ x, (-1 : ℚ) ^ leaves x) = (Nat.card {x // Even (leaves x)} : ℚ) -
      (Nat.card {x // ¬Even (leaves x)} : ℚ) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : Even (leaves p)
  · simp [hp, hp.neg_pow]
  · have ho := Nat.not_even_iff_odd.mp hp
    simp [hp, ho.neg_pow]

noncomputable def vertexMarkEquiv (n : ℕ) (e : Bool) :
    Quot (@A262395Dissymmetry.vertexIso (Fin n) (LeafParity e)) ≃
      {p : A262395Planted.Grade n // Even (classFreeLeaves p.val) ↔ e = true} :=
  (Equiv.ofBijective _ ⟨gradeOfFin_injective n e, gradeOfFin_surjective n e⟩).trans
    { toFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
      invFun := fun p => ⟨p.val.val, p.val.property, p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem signedVertex_eq (n : ℕ) : (signedVertex n : ℚ) = sumGrade n freeSign := by
  classical
  let _ : Fintype (A262395Planted.Grade n) := Fintype.ofFinite _
  have ht : vertexCount n true = Nat.card {p : A262395Planted.Grade n // Even (classFreeLeaves p.val)} := by
    refine (Nat.card_congr (vertexMarkEquiv n true)).trans (Nat.card_congr ?_)
    exact (Equiv.refl _).subtypeEquiv fun _ => by simp
  have hf : vertexCount n false = Nat.card {p : A262395Planted.Grade n // ¬Even (classFreeLeaves p.val)} := by
    refine (Nat.card_congr (vertexMarkEquiv n false)).trans (Nat.card_congr ?_)
    exact (Equiv.refl _).subtypeEquiv fun _ => by simp
  rw [signedVertex, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ht, hf]
  exact (sum_sign_eq (fun p : A262395Planted.Grade n => classFreeLeaves p.val)).symm

def oneBranch (n : ℕ) (p : A262395Planted.Grade n) :
    {m : A262395ForestProduct.ForestAt n // m.val.card = 1} :=
  ⟨⟨{p.val}, by simpa [forestSize] using p.property⟩, by simp⟩

noncomputable def singletonEquiv (n : ℕ) :
    {m : A262395ForestProduct.ForestAt n // m.val.card = 1} ≃ A262395Planted.Grade n :=
  (Equiv.ofBijective (oneBranch n) (by
    constructor
    · intro p q h
      apply Subtype.ext
      have hk : ({p.val} : Multiset PlantedClass) = {q.val} := congrArg (fun m => m.val.val) h
      exact Multiset.singleton_inj.mp hk
    · rintro ⟨⟨m, hm⟩, hc⟩
      obtain ⟨p, rfl⟩ := Multiset.card_eq_one.mp hc
      have hp : classSize p = n := by simpa [forestSize] using hm
      exact ⟨⟨p, hp⟩, rfl⟩)).symm

theorem sum_one_branch (n : ℕ) [Fintype (A262395ForestProduct.ForestAt n)] :
    (∑ m : A262395ForestProduct.ForestAt n, if m.val.card = 1 then (-1 : ℚ) ^ forestLeaves m.val else 0) =
      signed n := by
  classical
  let _ : Fintype (A262395Planted.Grade n) := Fintype.ofFinite _
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun m : A262395ForestProduct.ForestAt n =>
    m.val.card = 1) (by simp)]
  apply Fintype.sum_equiv (singletonEquiv n)
  intro m
  obtain ⟨p, rfl⟩ := (singletonEquiv n).symm.surjective m
  rw [(singletonEquiv n).apply_symm_apply]
  change (-1 : ℚ) ^ forestLeaves {p.val} = (-1 : ℚ) ^ classLeaves p.val
  simp [forestLeaves]

theorem signedVertex_succ (n : ℕ) : (signedVertex (n + 1) : ℚ) = forestSigned n - 2 * signed n := by
  classical
  let _ : Fintype (A262395Planted.Grade (n + 1)) := Fintype.ofFinite _
  let _ : Fintype (A262395ForestProduct.ForestAt n) := Fintype.ofFinite _
  rw [signedVertex_eq]
  calc
    _ = ∑ m : A262395ForestProduct.ForestAt n,
        (-1 : ℚ) ^ (forestLeaves m.val + if m.val.card = 1 then 1 else 0) := by
      apply Fintype.sum_equiv (plantedForestSuccEquiv n)
      intro p
      exact congrArg (fun n : ℕ => (-1 : ℚ) ^ n) (zz06 p.val).2.2
    _ = ∑ m : A262395ForestProduct.ForestAt n, ((-1 : ℚ) ^ forestLeaves m.val -
        2 * (if m.val.card = 1 then (-1 : ℚ) ^ forestLeaves m.val else 0)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m.val.card = 1
      · simp [hm, pow_add]
        ring
      · simp [hm]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_one_branch]
      rfl

end A262395VertexSign

namespace A262395PairSigned

open A262395Planted A262395PlantedSeries A262395MarkedCount A262395GradeSums
open A262395DartGrade A262395VertexSign PowerSeries
open scoped PowerSeries

abbrev PairAt (n : ℕ) := {p : PlantedClass × PlantedClass // classSize p.1 + classSize p.2 = n}

theorem pair_left_le {n : ℕ} (p : PairAt n) : classSize p.val.1 ≤ n := by
  have h := p.property
  omega

theorem pair_right_le {n : ℕ} (p : PairAt n) : classSize p.val.2 ≤ n := by
  have h := p.property
  omega

instance pairAtFinite (n : ℕ) : Finite (PairAt n) :=
  Finite.of_injective (fun p : PairAt n => (⟨p.val.1, pair_left_le p⟩, ⟨p.val.2, pair_right_le p⟩) :
    PairAt n → Through n × Through n) (by
      intro p q h
      exact Subtype.ext (Prod.ext (congrArg (fun x : Through n × Through n => x.1.val) h)
        (congrArg (fun x : Through n × Through n => x.2.val) h)))

noncomputable def pairGrades (n : ℕ) :
    (Σ d : Fin (n + 1), A262395Planted.Grade d × A262395Planted.Grade (n - d)) ≃ PairAt n where
  toFun x := ⟨(x.2.1.val, x.2.2.val), by
    rw [x.2.1.property, x.2.2.property]
    exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp x.1.isLt)⟩
  invFun p := ⟨⟨classSize p.val.1, Nat.lt_succ_iff.mpr (pair_left_le p)⟩,
    ⟨p.val.1, rfl⟩, ⟨p.val.2, by have h := p.property; change _ = n - classSize p.val.1; omega⟩⟩
  left_inv := by
    rintro ⟨d, ⟨p, hp⟩, ⟨q, hq⟩⟩
    obtain ⟨v, hv⟩ := d
    change classSize p = v at hp
    subst v
    rfl
  right_inv _ := rfl

noncomputable def markedPairAtEquiv (n : ℕ) (e : Bool) : PairGrade n e ≃
    {p : PairAt n // Even (classLeaves p.val.1 + classLeaves p.val.2) ↔ e = true} where
  toFun p := ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  invFun p := ⟨p.val.val, p.val.property, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem zz7o (n : ℕ) : (signedDart n : ℚ) =
    @Finset.sum (PairAt n) ℚ _ (@Finset.univ _ (Fintype.ofFinite _)) (fun p =>
      plantedSign p.val.1 * plantedSign p.val.2) := by
  classical
  let _ : Fintype (PairAt n) := Fintype.ofFinite _
  have ht : dartCount n true = Nat.card {p : PairAt n // Even (classLeaves p.val.1 + classLeaves p.val.2)} := by
    refine (zz3l n true).trans ((Nat.card_congr (markedPairAtEquiv n true)).trans ?_)
    exact Nat.card_congr ((Equiv.refl _).subtypeEquiv fun _ => by simp)
  have hf : dartCount n false = Nat.card {p : PairAt n // ¬Even (classLeaves p.val.1 + classLeaves p.val.2)} := by
    refine (zz3l n false).trans ((Nat.card_congr (markedPairAtEquiv n false)).trans ?_)
    exact Nat.card_congr ((Equiv.refl _).subtypeEquiv fun _ => by simp)
  rw [signedDart, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ht, hf]
  simpa only [plantedSign, pow_add] using
    (sum_sign_eq (fun p : PairAt n => classLeaves p.val.1 + classLeaves p.val.2)).symm

theorem signedDart_coeff (n : ℕ) : (signedDart n : ℚ) = coeff n (signedSeries * signedSeries) := by
  classical
  let _ (k : ℕ) : Fintype (A262395Planted.Grade k) := Fintype.ofFinite _
  let _ : Fintype (PairAt n) := Fintype.ofFinite _
  rw [zz7o n]
  calc
    _ = ∑ d : (Σ i : Fin (n + 1), A262395Planted.Grade i × A262395Planted.Grade (n - i)),
        plantedSign d.2.1.val * plantedSign d.2.2.val :=
      (Fintype.sum_equiv (pairGrades n) _ _ (fun _ => rfl)).symm
    _ = ∑ d : Fin (n + 1), signed d * signed (n - d) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [signed, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [signedSeries, coeff_mk]
      exact Fin.sum_univ_eq_sum_range (fun d : ℕ => signed d * signed (n - d)) (n + 1)

end A262395PairSigned

section A262395Edged0308

namespace A262395Edged

open SimpleGraph A262395Dissymmetry A262395Darted A262395Planted

abbrev reverse (d : Darted) : Darted := { d with dart := d.dart.symm }

theorem reverse_far (d : Darted) : farSide (reverse d) = (farSide d)ᶜ :=
  (side_compl d.tree d.dart.adj).symm

private def induceCongr {V : Type} (G : SimpleGraph V) {s t : Set V} (h : s = t) :
    G.induce s ≃g G.induce t :=
  ⟨(Equiv.refl V).subtypeEquiv (fun x => Iff.of_eq (congrArg (fun z : Set V => x ∈ z) h)), .rfl⟩

private def reverseFarIso (d : Darted) : RootIso (far (reverse d)).rooted (near d).rooted :=
  ⟨induceCongr d.graph (reverse_far d), by
    apply Subtype.ext
    rfl⟩

private def reverseNearIso (d : Darted) : RootIso (near (reverse d)).rooted (far d).rooted :=
  ⟨induceCongr d.graph ((congrArg (fun s : Set d.carrier => sᶜ) (reverse_far d)).trans
    (compl_compl _)), by
    apply Subtype.ext
    rfl⟩

theorem split_reverse (d : Darted) : split (dartClass (reverse d)) = (split (dartClass d)).swap :=
  Prod.ext (Quotient.sound ⟨reverseNearIso d⟩) (Quotient.sound ⟨reverseFarIso d⟩)

def undirected (d e : Darted) : Prop :=
  ∃ f : d.graph ≃g e.graph, d.dart.edge.map f = e.dart.edge

theorem undirected_iff (d e : Darted) :
    undirected d e ↔ Nonempty (DartIso d e) ∨ Nonempty (DartIso d (reverse e)) := by
  constructor
  · rintro ⟨f, hf⟩
    have h : s(f d.dart.fst, f d.dart.snd) = s(e.dart.fst, e.dart.snd) := hf
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact .inl ⟨⟨f, ha, hb⟩⟩
    · exact .inr ⟨⟨f, ha, hb⟩⟩
  · intro h
    rcases h with h | h
    · obtain ⟨f⟩ := h
      exact ⟨f.iso, Sym2.eq_iff.mpr (.inl ⟨f.source, f.target⟩)⟩
    · obtain ⟨f⟩ := h
      exact ⟨f.iso, Sym2.eq_iff.mpr (.inr ⟨f.source, f.target⟩)⟩

end A262395Edged

namespace A262395EdgeGrade

open SimpleGraph A262395Dissymmetry A262395Darted A262395Planted A262395Edged
open A262395MarkedCount A262395DartGrade

def sumOf (f : PlantedClass → ℕ) : Sym2 PlantedClass → ℕ :=
  Sym2.lift ⟨fun a b => f a + f b, fun _ _ => Nat.add_comm _ _⟩

abbrev PairGrade (n : ℕ) (e : Bool) :=
  {p : Sym2 PlantedClass // sumOf classSize p = n ∧ (Even (sumOf classLeaves p) ↔ e = true)}

def undirect {n : ℕ} {e : Bool} (p : A262395DartGrade.PairGrade n e) : PairGrade n e :=
  ⟨s(p.val.1, p.val.2), p.property⟩

theorem zz2t {n : ℕ} {e : Bool} :
    Function.Surjective (undirect (n := n) (e := e)) := by
  rintro ⟨s, hs⟩
  revert hs
  refine Sym2.inductionOn s ?_
  intro a b hs
  exact ⟨⟨(a, b), hs⟩, rfl⟩

private def unorderedPair (d : Darted) : Sym2 PlantedClass :=
  s((split (dartClass d)).1, (split (dartClass d)).2)

private theorem zz4b (d e : Darted) :
    unorderedPair d = unorderedPair e ↔ undirected d e := by
  rw [undirected_iff]
  constructor
  · intro h
    change s((split (dartClass d)).1, (split (dartClass d)).2) =
      s((split (dartClass e)).1, (split (dartClass e)).2) at h
    rcases Sym2.eq_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact .inl (Quotient.exact (dartedEquiv.injective (Prod.ext hl hr)))
    · refine .inr (Quotient.exact (dartedEquiv.injective ?_))
      change split (dartClass d) = split (dartClass (reverse e))
      rw [split_reverse]
      exact Prod.ext hl hr
  · rintro (h | h)
    · unfold unorderedPair
      rw [show dartClass d = dartClass e from Quotient.sound h]
    · unfold unorderedPair
      rw [show dartClass d = dartClass (reverse e) from Quotient.sound h, split_reverse]
      exact Sym2.eq_swap

private noncomputable def finDart {n : ℕ} {e : Bool} (ed : EdgeFamily (LeafParity (n := n) e)) :
    ed.1.val.Dart := (zz1s ed.2).choose

private theorem finDart_edge {n : ℕ} {e : Bool} (ed : EdgeFamily (LeafParity (n := n) e)) :
    (finDart ed).edge = ed.2.val := (zz1s ed.2).choose_spec

private noncomputable def toPair {n : ℕ} {e : Bool} (ed : EdgeFamily (LeafParity (n := n) e)) :
    PairGrade n e := undirect (markedDartsPairEquiv n e (Quot.mk _ ⟨ed.1, finDart ed⟩))

private theorem toPair_eq_iff {n : ℕ} {e : Bool} (d f : EdgeFamily (LeafParity (n := n) e)) :
    toPair d = toPair f ↔ edgeIso d f := by
  rw [Subtype.ext_iff]
  change unorderedPair (A262395DartGrade.finRep ⟨d.1, finDart d⟩) =
    unorderedPair (A262395DartGrade.finRep ⟨f.1, finDart f⟩) ↔ edgeIso d f
  rw [zz4b]
  change (∃ i : d.1.val ≃g f.1.val, (finDart d).edge.map i = (finDart f).edge) ↔ edgeIso d f
  simp only [finDart_edge, edgeIso]

noncomputable def markedEdgesPairEquiv (n : ℕ) (e : Bool) :
    Quot (@edgeIso (Fin n) (LeafParity e)) ≃ PairGrade n e :=
  Equiv.ofBijective (Quot.lift toPair (fun d f => (toPair_eq_iff d f).mpr)) (by
    constructor
    · rintro ⟨d⟩ ⟨f⟩ hh
      exact Quot.sound ((toPair_eq_iff d f).mp hh)
    · intro p
      obtain ⟨q, rfl⟩ := zz2t p
      obtain ⟨q, rfl⟩ := (markedDartsPairEquiv n e).surjective q
      refine Quot.inductionOn q ?_
      intro d
      let ed : EdgeFamily (LeafParity (n := n) e) := ⟨d.1, ⟨d.2.edge, d.2.edge_mem⟩⟩
      refine ⟨Quot.mk _ ed, Subtype.ext ?_⟩
      change unorderedPair (A262395DartGrade.finRep ⟨ed.1, finDart ed⟩) =
        unorderedPair (A262395DartGrade.finRep d)
      apply (zz4b _ _).mpr
      refine ⟨SimpleGraph.Iso.refl, ?_⟩
      change (finDart ed).edge.map id = d.2.edge
      rw [finDart_edge, Sym2.map_id]
      rfl)

theorem edgeCount_eq_pair (n : ℕ) (e : Bool) : edgeCount n e = Nat.card (PairGrade n e) :=
  Nat.card_congr (markedEdgesPairEquiv n e)

end A262395EdgeGrade


end A262395Edged0308

namespace A262395EdgeSigned

open A262395Planted A262395PlantedSeries A262395DartGrade A262395EdgeGrade
open A262395MarkedCount A262395PairSigned

private theorem double_card_of_fibers {P Q : Type*} [Finite P] [Finite Q]
    (f : P → Q) (diagonal : Q → Prop) [DecidablePred diagonal]
    (h : ∀ q, Nat.card {p // f p = q} = if diagonal q then 1 else 2) :
    Nat.card P + Nat.card (Subtype diagonal) = 2 * Nat.card Q := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hp := Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [Nat.card_sigma] at hp
  have hd : Nat.card (Subtype diagonal) = ∑ q : Q, if diagonal q then 1 else 0 := by
    let _ : Fintype (Subtype diagonal) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hp, hd, ← Finset.sum_add_distrib, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by
    rw [h q]
    by_cases hq : diagonal q <;> simp [hq]

private def swapPair {n : ℕ} {e : Bool} (p : A262395DartGrade.PairGrade n e) :
    A262395DartGrade.PairGrade n e :=
  ⟨p.val.swap, by simpa only [Prod.swap, Nat.add_comm] using p.property⟩

private theorem undirect_fiber [DecidableEq PlantedClass] {n : ℕ} {e : Bool}
    (q : A262395EdgeGrade.PairGrade n e) :
    Nat.card {p : A262395DartGrade.PairGrade n e // undirect p = q} =
      if q.val.IsDiag then 1 else 2 := by
  obtain ⟨p, rfl⟩ := zz2t q
  have he : {x | undirect x = undirect p} = ({p, swapPair p} : Set _) := by
    ext x
    change undirect x = undirect p ↔ _
    simp only [Subtype.ext_iff, undirect, Sym2.mk_eq_mk_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, swapPair]
  change ({x | undirect x = undirect p} : Set _).ncard = _
  rw [he]
  have hdiag : (undirect p).val.IsDiag ↔ p.val.1 = p.val.2 := Sym2.mk_isDiag_iff
  by_cases hp : p.val.1 = p.val.2
  · have hs : p = swapPair p := Subtype.ext (Prod.ext hp hp.symm)
    rw [if_pos (hdiag.mpr hp)]
    simp [← hs]
  · rw [if_neg (hdiag.not.mpr hp), Set.ncard_pair]
    exact fun hs => hp (congrArg (fun x : A262395DartGrade.PairGrade n e => x.val.1) hs)

private abbrev DiagonalGrade (n : ℕ) (e : Bool) :=
  {p : A262395EdgeGrade.PairGrade n e // p.val.IsDiag}

private theorem diagonal_count (n : ℕ) (e : Bool) : Nat.card (DiagonalGrade n e) =
    if n % 2 = 0 ∧ e = true then Nat.card (A262395Planted.Grade (n / 2)) else 0 := by
  classical
  have hsum (f : PlantedClass → ℕ) (q : DiagonalGrade n e) :
      sumOf f q.val.val = f (q.val.val.diagElem q.property) + f (q.val.val.diagElem q.property) :=
    congrArg (sumOf f) (Sym2.diag_diagElem q.property).symm
  have hsize (q : DiagonalGrade n e) :
      classSize (q.val.val.diagElem q.property) + classSize (q.val.val.diagElem q.property) = n :=
    (hsum classSize q).symm.trans q.val.property.1
  have hpar (q : DiagonalGrade n e) : e = true := q.val.property.2.mp (by
    rw [hsum]
    exact ⟨_, rfl⟩)
  split_ifs with hn
  · apply Nat.card_congr
    exact {
      toFun := fun q => ⟨q.val.val.diagElem q.property, by have := hsize q; omega⟩
      invFun := fun p => ⟨⟨Sym2.diag p.val, by
        change classSize p.val + classSize p.val = n ∧ (Even (classLeaves p.val +
          classLeaves p.val) ↔ e = true)
        refine ⟨?_, iff_of_true ⟨_, rfl⟩ hn.2⟩
        have := p.property
        have := hn.1
        omega⟩, Sym2.diag_isDiag _⟩
      left_inv := fun q => Subtype.ext (Subtype.ext (Sym2.diag_diagElem q.property))
      right_inv := fun _ => rfl }
  · let _ : IsEmpty (DiagonalGrade n e) := ⟨fun q => hn ⟨by have := hsize q; omega, hpar q⟩⟩
    simp

private theorem marked_count (n : ℕ) (e : Bool) :
    dartCount n e + Nat.card (DiagonalGrade n e) = 2 * edgeCount n e := by
  classical
  let toPair : A262395DartGrade.PairGrade n e → PairAt n := fun p => ⟨p.val, p.property.1⟩
  let _ : Finite (A262395DartGrade.PairGrade n e) := Finite.of_injective toPair
    (fun _ _ h => Subtype.ext (congrArg (fun p : PairAt n => p.val) h))
  let _ : Finite (A262395EdgeGrade.PairGrade n e) := Finite.of_surjective _ zz2t
  rw [zz3l, edgeCount_eq_pair]
  exact double_card_of_fibers undirect (fun q => q.val.IsDiag) undirect_fiber

theorem signedEdge_relation (n : ℕ) : (signedDart n : ℚ) +
    (if n % 2 = 0 then ordinary (n / 2) else 0) = 2 * (signedEdge n : ℚ) := by
  have he := marked_count n true
  have ho := marked_count n false
  rw [diagonal_count] at he ho
  simp only [and_true, Bool.false_eq_true, and_false, if_false, Nat.add_zero] at he ho
  have he' := congrArg (fun k : ℕ => (k : ℚ)) he
  have ho' := congrArg (fun k : ℕ => (k : ℚ)) ho
  rw [signedDart, signedEdge, Int.cast_sub, Int.cast_sub]
  push_cast at he' ho' ⊢
  unfold ordinary
  split_ifs at he' ⊢ <;> linarith

end A262395EdgeSigned

namespace A262395Euler

open PowerSeries
open scoped PowerSeries

abbrev Series := ℚ⟦X⟧

noncomputable def euler (f : Series) : Series := X * derivative ℚ f

theorem euler_leibniz (f g : Series) : euler (f * g) = f * euler g + g * euler f := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

theorem euler_coeff (f : Series) (n : ℕ) : coeff n (euler f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [euler]
  | succ n =>
    rw [euler, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem euler_rooted {f g : Series} (hg : HasSubst (f + g))
    (hf : f = X * (exp ℚ).subst (f + g)) :
    euler f - f = f * euler (f + g) := by
  have hder : derivative ℚ f = (exp ℚ).subst (f + g) + f * derivative ℚ (f + g) := by
    calc
      derivative ℚ f = derivative ℚ (X * (exp ℚ).subst (f + g)) :=
        congrArg (fun a : Series => derivative ℚ a) hf
      _ = (exp ℚ).subst (f + g) + f * derivative ℚ (f + g) := by
        simp only [Derivation.leibniz, smul_eq_mul, derivative_X, mul_one,
          derivative_subst hg, derivative_exp, ← mul_assoc]
        rw [← hf, add_comm]
  rw [euler, euler, hder, mul_add, ← hf]
  ring

end A262395Euler

namespace A262395FormalExp

open PowerSeries
open scoped PowerSeries
open A262395Euler (Series)

noncomputable def formalExp (p : Series) : Series := (exp ℚ).subst p

theorem zz28 {p : Series} (hp : constantCoeff p = 0) :
    derivative ℚ (formalExp p) = formalExp p * derivative ℚ p := by
  rw [formalExp, derivative_subst (HasSubst.of_constantCoeff_zero' hp), derivative_exp]

theorem zz10 {p : Series} (hp : constantCoeff p = 0) :
    constantCoeff (formalExp p) = 1 := by
  rw [formalExp, ← coeff_zero_eq_constantCoeff,
    coeff_subst' (HasSubst.of_constantCoeff_zero' hp), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff, hp, zero_pow hd]

theorem zz2c {f g A : Series}
    (hf : derivative ℚ f = f * A) (hg : derivative ℚ g = g * A)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hmul : coeff n (f * A) = coeff n (g * A) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
        rw [ih j.1 (by omega)]
      have he := congrArg (coeff n) hf
      have he' := congrArg (coeff n) hg
      rw [coeff_derivative, hmul, ← he', coeff_derivative] at he
      exact mul_right_cancel₀ (by positivity) he

theorem zz1v {p q : Series} (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    formalExp (p + q) = formalExp p * formalExp q := by
  have hpq : constantCoeff (p + q) = 0 := by simp [hp, hq]
  apply zz2c (A := derivative ℚ p + derivative ℚ q)
  · rw [zz28 hpq, map_add]
  · rw [Derivation.leibniz, zz28 hp, zz28 hq]
    simp only [smul_eq_mul]
    ring
  · simp [zz10 hpq, zz10 hp, zz10 hq]

noncomputable def geom : Series := PowerSeries.mk fun _ => 1

theorem geom_identity : (1 - (X : Series)) * geom = 1 := by
  ext n
  cases n <;> simp [geom, sub_mul, coeff_succ_X_mul]

theorem zz63 : formalExp 0 = 1 := by
  simp [formalExp, subst_zero_eq_C_constantCoeff]

end A262395FormalExp

namespace A262395SeriesPrefix

open PowerSeries
open scoped PowerSeries
open A262395Euler (Series)
open A262395FormalExp

def Agree (k : ℕ) (p q : Series) : Prop := ∀ i < k, coeff i p = coeff i q

theorem agree_iff {k : ℕ} {p q : Series} : Agree k p q ↔ X ^ k ∣ p - q := by
  rw [X_pow_dvd_iff]
  simp only [Agree, map_sub, sub_eq_zero]

theorem agree_exp {k : ℕ} {p q : Series} (hp : constantCoeff p = 0) (hq : constantCoeff q = 0)
    (h : Agree k p q) : Agree k (formalExp p) (formalExp q) := by
  intro i hi
  rw [formalExp, formalExp, coeff_subst' (HasSubst.of_constantCoeff_zero' hp),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hq)]
  refine finsum_congr fun j => ?_
  have hpow : Agree k (p ^ j) (q ^ j) := agree_iff.mpr
    ((agree_iff.mp h).trans (sub_dvd_pow_sub_pow p q j))
  rw [hpow i hi]

end A262395SeriesPrefix

namespace A262395TreeGrowth

open A262395Planted A262395PlantedSeries A262395BranchClass A262395Multiset A262395BranchWeight

theorem zz0e (m : Multiset PlantedClass) :
    branches (branchesEquiv.symm m) = m :=
  branchesEquiv.apply_symm_apply m

theorem zz17 (m : Multiset PlantedClass) :
    classSize (branchesEquiv.symm m) = (m.map classSize).sum + 1 := by
  rw [(zz06 (branchesEquiv.symm m)).1, zz0e]

noncomputable def singleVertex : PlantedClass := branchesEquiv.symm 0

theorem zz6l : classSize singleVertex = 1 := by
  simp [singleVertex, zz17]

theorem singleVertex_leaves : classLeaves singleVertex = 1 := by
  rw [(zz06 singleVertex).2.1]
  simp [singleVertex, zz0e]

theorem size_one_unique (p : PlantedClass) (h : classSize p = 1) : p = singleVertex := by
  have hs : ((branches p).map classSize).sum = 0 := by
    have hsize := (zz06 p).1
    omega
  have hm : branches p = 0 := by
    refine Multiset.eq_zero_of_forall_notMem ?_
    intro q hq
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hq
    rw [hrest, Multiset.map_cons, Multiset.sum_cons] at hs
    have hpos := zz3b q
    omega
  apply zz22
  simpa [singleVertex, zz0e] using hm

noncomputable def addRoot {n : ℕ} (p : Grade n) : Grade (n + 1) :=
  ⟨branchesEquiv.symm {p.val}, by simpa [zz17] using p.property⟩

noncomputable def addLeaf {n : ℕ} (p : Grade n) : Grade (n + 1) :=
  ⟨branchesEquiv.symm (singleVertex ::ₘ branches p.val), by
    rw [zz17, Multiset.map_cons, Multiset.sum_cons, zz6l]
    have hsize := (zz06 p.val).1
    have hp := p.property
    omega⟩

theorem addRoot_injective (n : ℕ) : Function.Injective (@addRoot n) := by
  intro p q h
  have hm := congrArg (fun x : Grade (n + 1) => branches x.val) h
  exact Subtype.ext (Multiset.singleton_inj.mp (by simpa only [addRoot, zz0e] using hm))

theorem addLeaf_injective (n : ℕ) : Function.Injective (@addLeaf n) := by
  intro p q h
  have hm := congrArg (fun x : Grade (n + 1) => branches x.val) h
  apply Subtype.ext
  apply zz22
  exact (Multiset.cons_inj_right singleVertex).mp (by simpa only [addLeaf, zz0e] using hm)

theorem zz5p {n : ℕ} (hn : 2 ≤ n) (p q : Grade n) : addRoot p ≠ addLeaf q := by
  intro h
  have he := congrArg (fun x : Grade (n + 1) => (branches x.val).card) h
  have hq : 1 = (branches q.val).card + 1 := by
    simpa only [addRoot, addLeaf, zz0e, Multiset.card_singleton, Multiset.card_cons] using he
  have hzero : branches q.val = 0 := Multiset.card_eq_zero.mp (by omega)
  have hsize : classSize q.val = 1 := by simpa [hzero] using (zz06 q.val).1
  have hp := q.property
  omega

/-- Attach a new root or a new leaf, giving two disjoint images in the next grade. -/
theorem card_double {n : ℕ} (hn : 2 ≤ n) :
    2 * Nat.card (Grade n) ≤ Nat.card (Grade (n + 1)) := by
  have hi : Function.Injective (Sum.elim (@addRoot n) (@addLeaf n)) := by
    rintro (p | p) (q | q) h
    · exact congrArg Sum.inl (addRoot_injective n h)
    · exact (zz5p hn p q h).elim
    · exact (zz5p hn q p h.symm).elim
    · exact congrArg Sum.inr (addLeaf_injective n h)
  have hcard := Nat.card_le_card_of_injective _ hi
  simpa only [Nat.card_sum, two_mul] using hcard

theorem card_growth {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    2 ^ d * Nat.card (Grade n) ≤ Nat.card (Grade (n + d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_comm (2 ^ d) 2, mul_assoc, Nat.add_succ]
    exact (Nat.mul_le_mul_left 2 ih).trans (card_double (by omega))

theorem ordinary_growth {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    (2 : ℚ) ^ d * ordinary n ≤ ordinary (n + d) := by
  unfold ordinary
  exact_mod_cast card_growth hn d

noncomputable def singletonGrade : Grade 1 := ⟨singleVertex, zz6l⟩

theorem grade_one_eq (p : Grade 1) : p = singletonGrade :=
  Subtype.ext (size_one_unique p.val p.property)

theorem ordinary_one : ordinary 1 = 1 := by
  let _ : Nonempty (Grade 1) := ⟨singletonGrade⟩
  let _ : Subsingleton (Grade 1) := ⟨fun a b => (grade_one_eq a).trans (grade_one_eq b).symm⟩
  simp [ordinary, Nat.card_unique]

theorem signed_one : signed 1 = -1 := by
  classical
  unfold signed
  rw [Finset.sum_eq_single singletonGrade]
  · simp [plantedSign, singletonGrade, singleVertex_leaves]
  · intro p _ hp
    exact (hp (grade_one_eq p)).elim
  · simp

theorem abs_signed_le_ordinary (n : ℕ) : |signed n| ≤ ordinary n := by
  let _ : Fintype (Grade n) := Fintype.ofFinite _
  change |∑ p : Grade n, plantedSign p.val| ≤ (Nat.card (Grade n) : ℚ)
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ p : Grade n, |plantedSign p.val| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [plantedSign, abs_pow]

end A262395TreeGrowth

namespace A262395ForestLog

open PowerSeries A262395Planted A262395PlantedSeries A262395ForestCoeff
open A262395FormalExp A262395ForestProduct A262395VertexGrade A262395Euler
open A262395GradeSums
open scoped PowerSeries

def throughEquiv (k n : ℕ) (hk : k ≤ n) :
    Through k ≃ {p : Through n // classSize p.val ≤ k} where
  toFun p := ⟨⟨p.val, p.property.trans hk⟩, p.property⟩
  invFun p := ⟨p.val.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sumThrough_agree {R : Type*} [AddCommMonoid R] {k n : ℕ} (hk : k ≤ n)
    (f : PlantedClass → R) (hf : ∀ p, k < classSize p → f p = 0) :
    sumThrough n f = sumThrough k f := by
  classical
  let _ : Fintype (Through k) := Fintype.ofFinite _
  let _ : Fintype (Through n) := Fintype.ofFinite _
  unfold sumThrough
  calc
    _ = ∑ p : Through n, if classSize p.val ≤ k then f p.val else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hh
      · rfl
      · exact hf p.val (lt_of_not_ge hh)
    _ = ∑ p : {p : Through n // classSize p.val ≤ k}, f p.val.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (p := fun p : Through n => classSize p.val ≤ k) (by simp) _
    _ = _ := (Fintype.sum_equiv (throughEquiv k n hk) _ _ (fun _ => rfl)).symm

section

open scoped Classical

private theorem size_add (m k : Forest) : forestSize (m + k) = forestSize m + forestSize k := by
  simp only [forestSize, Multiset.map_add, Multiset.sum_add]

private theorem zz62 (p : PlantedClass) (k : ℕ) :
    forestSize (Multiset.replicate k p) = k * classSize p := by
  simp only [forestSize, Multiset.map_replicate, Multiset.sum_replicate, Nat.nsmul_eq_mul]

private noncomputable def copiesEquiv (p : PlantedClass) (n k : ℕ) (h : k * classSize p ≤ n) :
    {m : ForestAt n // k ≤ m.val.count p} ≃ ForestAt (n - k * classSize p) where
  toFun m := ⟨m.val.val - Multiset.replicate k p, by
    have hm := congrArg forestSize
      (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp m.property))
    rw [size_add, zz62, m.val.property] at hm
    exact Nat.eq_sub_of_add_eq hm⟩
  invFun m := ⟨⟨m.val + Multiset.replicate k p, by
    rw [size_add, zz62, m.property, Nat.sub_add_cancel h]⟩, by simp⟩
  left_inv m := Subtype.ext <| Subtype.ext <|
    Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp m.property)
  right_inv _ := Subtype.ext Multiset.add_sub_cancel_right

private noncomputable def weight (w : PlantedClass → ℚ) (m : Forest) : ℚ := (m.map w).prod

private noncomputable def weighted (w : PlantedClass → ℚ) (n : ℕ) : ℚ :=
  @Finset.sum (ForestAt n) ℚ _ (@Finset.univ _ (Fintype.ofFinite _)) fun m => weight w m.val

private theorem weighted_copies (w : PlantedClass → ℚ) (p : PlantedClass) (n k : ℕ)
    (hk : k * classSize p ≤ n) :
    letI : Fintype (ForestAt n) := Fintype.ofFinite _
    (∑ m : ForestAt n, if k ≤ m.val.count p then weight w m.val else 0) =
      w p ^ k * weighted w (n - k * classSize p) := by
  let _ : Fintype (ForestAt n) := Fintype.ofFinite _
  let _ : Fintype (ForestAt (n - k * classSize p)) := Fintype.ofFinite _
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun m : ForestAt n =>
    k ≤ m.val.count p) (by simp), weighted, Finset.mul_sum]
  apply Fintype.sum_equiv (copiesEquiv p n k hk)
  intro m
  change weight w m.val.val = w p ^ k * weight w (m.val.val - Multiset.replicate k p)
  have h := congrArg (weight w)
    (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp m.property))
  simpa only [weight, Multiset.map_add, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate, mul_comm] using h.symm

private theorem sum_counts {n : ℕ} (m : ForestAt n) :
    letI : Fintype (Through n) := Fintype.ofFinite _
    (∑ p : Through n, (m.val.count p.val) * classSize p.val) = n := by
  let _ : Fintype (Through n) := Fintype.ofFinite _
  let g : Through n → ℕ := fun p => m.val.count p.val * classSize p.val
  let support := @Fintype.ofFinset PlantedClass (fun p => p ∈ m.val)
    m.val.toFinset (fun _ => Multiset.mem_toFinset)
  let _ : Fintype {p // p ∈ m.val} := support
  have he : (∑ p : Through n, g p) = ∑ p ∈ m.val.toFinset, m.val.count p * classSize p := by
    calc
      _ = ∑ p ∈ Finset.univ.filter (fun p : Through n => p.val ∈ m.val), g p := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.val ∈ m.val <;> simp [g, hp]
      _ = ∑ p : {p : Through n // p.val ∈ m.val}, g p.val :=
        Finset.sum_subtype _ (by simp) _
      _ = ∑ p : {p // p ∈ m.val}, m.val.count p.val * classSize p.val := by
        refine Fintype.sum_equiv ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
          (Equiv.subtypeEquivRight fun p => and_iff_right_of_imp fun hp =>
            (zz4i m.val hp).trans_eq m.property)) _ _ ?_
        intro p
        rfl
      _ = _ := (Finset.sum_subtype _ (F := support) (fun _ => Multiset.mem_toFinset)
        (fun p => m.val.count p * classSize p)).symm
  calc
    _ = _ := he
    _ = forestSize m.val := by
      simpa only [forestSize, Nat.nsmul_eq_mul] using (Finset.sum_multiset_map_count m.val classSize).symm
    _ = n := m.property

private theorem copies_le_size {n : ℕ} (m : ForestAt n) (p : PlantedClass) :
    m.val.count p * classSize p ≤ n := by
  have le : Multiset.replicate (m.val.count p) p ≤ m.val :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  have hm := congrArg forestSize (Multiset.sub_add_cancel le)
  rw [size_add, zz62, m.property] at hm
  omega

private theorem count_multiples {d c n : ℕ} (hd : 0 < d) (hn : c * d ≤ n) :
    (∑ j ∈ Finset.range (n + 1), if 0 < j ∧ d ∣ j ∧ j / d ≤ c then (1 : ℚ) else 0) = c := by
  let t := Finset.Icc 1 c
  have he : (Finset.range (n + 1)).filter (fun j => 0 < j ∧ d ∣ j ∧ j / d ≤ c) =
      t.image (fun k => k * d) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, t, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hj, hdiv, hc⟩
      exact ⟨j / d, ⟨Nat.div_pos (Nat.le_of_dvd hj hdiv) hd, hc⟩, Nat.div_mul_cancel hdiv⟩
    · rintro ⟨k, ⟨hk, hc⟩, rfl⟩
      exact ⟨Nat.lt_succ_of_le ((Nat.mul_le_mul_right d hc).trans hn),
        Nat.mul_pos hk hd, Nat.dvd_mul_left d k, by rwa [Nat.mul_div_cancel _ hd]⟩
  rw [← Finset.sum_filter, he, Finset.sum_const, Finset.card_image_of_injective _
    (mul_left_injective₀ hd.ne')]
  simp [t, Nat.card_Icc]

private noncomputable def logWeight (w : PlantedClass → ℚ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else sumThrough n (fun p =>
    if classSize p ∣ n then (classSize p : ℚ) * w p ^ (n / classSize p) else 0)

noncomputable def globalLog (w : PlantedClass → ℚ) : Series :=
  PowerSeries.mk fun n => logWeight w n / n

theorem zz0o (w : PlantedClass → ℚ) : constantCoeff (globalLog w) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, globalLog, coeff_mk]
  simp [logWeight]

private theorem euler_logWeight (w : PlantedClass → ℚ) (n : ℕ) :
    coeff n (euler (globalLog w)) = logWeight w n := by
  rw [euler_coeff, globalLog, coeff_mk]
  by_cases hn : n = 0
  · simp [hn, logWeight]
  · rw [mul_comm]
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)

theorem euler_log_coeff (w : PlantedClass → ℚ) {n : ℕ} (hn : 0 < n) :
    coeff n (euler (globalLog w)) = sumThrough n (fun p =>
      if classSize p ∣ n then (classSize p : ℚ) * w p ^ (n / classSize p) else 0) := by
  rw [euler_logWeight, logWeight, if_neg hn.ne']

private theorem logWeight_through (w : PlantedClass → ℚ) {j n : ℕ} (hj : j ≤ n) :
    letI : Fintype (Through n) := Fintype.ofFinite _
    logWeight w j = ∑ p : Through n,
      if 0 < j ∧ classSize p.val ∣ j then (classSize p.val : ℚ) * w p.val ^
        (j / classSize p.val) else 0 := by
  let _ : Fintype (Through n) := Fintype.ofFinite _
  by_cases hp : 0 < j
  · simp only [hp, Nat.ne_zero_of_lt hp, if_false, true_and, logWeight]
    exact (sumThrough_agree hj _ (fun p hpj => by
      rw [if_neg (fun h => (not_le_of_gt hpj) (Nat.le_of_dvd hp h))])).symm
  · simp [Nat.eq_zero_of_not_pos hp, logWeight]

private theorem weighted_recurrence (w : PlantedClass → ℚ) (n : ℕ) :
    (n : ℚ) * weighted w n =
      ∑ j ∈ Finset.range (n + 1), logWeight w j * weighted w (n - j) := by
  let _ : Fintype (Through n) := Fintype.ofFinite _
  let _ : Fintype (ForestAt n) := Fintype.ofFinite _
  let term (m : ForestAt n) (p : Through n) (j : ℕ) : ℚ :=
    if 0 < j ∧ classSize p.val ∣ j ∧ j / classSize p.val ≤ m.val.count p.val then
      (classSize p.val : ℚ) * weight w m.val else 0
  have hm (m : ForestAt n) (p : Through n) :
      ∑ j ∈ Finset.range (n + 1), term m p j =
        ((m.val.count p.val : ℚ) * classSize p.val) * weight w m.val := by
    rw [← count_multiples (zz3b p.val) (copies_le_size m p.val), Finset.sum_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by dsimp [term]; split_ifs <;> simp)
  have hj (j : ℕ) (hjn : j ≤ n) :
      ∑ p : Through n, ∑ m : ForestAt n, term m p j = logWeight w j * weighted w (n - j) := by
    rw [logWeight_through w hjn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hd : 0 < j ∧ classSize p.val ∣ j
    · have hmul := Nat.div_mul_cancel hd.2
      have he := weighted_copies w p.val n (j / classSize p.val) (hmul.trans_le hjn)
      rw [hmul] at he
      rw [if_pos hd, mul_assoc, ← he, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by simp [term, hd.1, hd.2, mul_ite])
    · rw [if_neg hd, zero_mul]
      exact Finset.sum_eq_zero fun m _ => if_neg (fun h => hd ⟨h.1, h.2.1⟩)
  calc
    _ = ∑ m : ForestAt n, ∑ p : Through n, ∑ j ∈ Finset.range (n + 1), term m p j := by
      unfold weighted
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [hm]
      rw [← Finset.sum_mul]
      exact congrArg (fun a : ℚ => a * weight w m.val) (by exact_mod_cast (sum_counts m).symm)
    _ = ∑ j ∈ Finset.range (n + 1), ∑ p : Through n, ∑ m : ForestAt n, term m p j := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (ForestAt n)))]
      trans ∑ p : Through n, ∑ j ∈ Finset.range (n + 1), ∑ m : ForestAt n, term m p j
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j hj' => hj j (Nat.le_of_lt_succ (Finset.mem_range.mp hj'))

private noncomputable def weightedSeries (w : PlantedClass → ℚ) : Series :=
  PowerSeries.mk (weighted w)

private theorem weighted_zero (w : PlantedClass → ℚ) : weighted w 0 = 1 := by
  let _ : Fintype (ForestAt 0) := Fintype.ofFinite _
  let _ : Unique (ForestAt 0) := ⟨⟨0, by simp [forestSize]⟩, fun m => Subtype.ext
    (Multiset.eq_zero_of_forall_notMem fun p hp => (not_le_of_gt (zz3b p))
      ((zz4i m.val hp).trans_eq m.property))⟩
  rw [weighted, Fintype.sum_unique]
  change weight w 0 = 1
  simp [weight]

private theorem weighted_exp (w : PlantedClass → ℚ) :
    weightedSeries w = formalExp (globalLog w) := by
  have he : euler (weightedSeries w) = euler (globalLog w) * weightedSeries w := by
    ext n
    rw [euler_coeff, weightedSeries, coeff_mk, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [coeff_mk, euler_logWeight]
    exact weighted_recurrence w n
  apply zz2c (A := derivative ℚ (globalLog w))
  · unfold euler at he
    rw [mul_assoc, mul_comm (derivative ℚ (globalLog w))] at he
    exact mul_left_cancel₀ X_ne_zero he
  · exact zz28 (zz0o w)
  · rw [zz10 (zz0o w), ← coeff_zero_eq_constantCoeff, weightedSeries, coeff_mk]
    exact weighted_zero w

private theorem zz5e (n : ℕ) :
    coeff n (formalExp (globalLog plantedSign)) = forestSigned n := by
  rw [← weighted_exp, weightedSeries, coeff_mk]
  simp only [weighted, forestSigned, weight, forest_sign]

private theorem zz4n (n : ℕ) :
    coeff n (formalExp (globalLog fun _ => 1)) = forestOrdinary n := by
  rw [← weighted_exp, weightedSeries, coeff_mk]
  simp [weighted, weight, forestOrdinary, Multiset.map_const']
  exact (@Nat.card_eq_fintype_card (ForestAt n) (Fintype.ofFinite _)).symm

end

theorem ordinary_rooted : ordinarySeries = X * formalExp (globalLog fun _ => 1) := by
  ext n
  cases n with
  | zero => simp [ordinarySeries, zz2r]
  | succ n => rw [coeff_succ_X_mul, ordinarySeries, coeff_mk, ordinary_succ, zz4n]

noncomputable def shiftedSeries : Series := signedSeries + C 2 * X

theorem signed_rooted : shiftedSeries = X * formalExp (globalLog plantedSign) := by
  ext n
  cases n with
  | zero => simp [shiftedSeries, signedSeries, signed_zero]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [shiftedSeries, map_add, coeff_succ_mul_X, signedSeries, coeff_mk, coeff_C]
    by_cases hn : n = 0
    · subst n
      rw [if_pos rfl, A262395TreeGrowth.signed_one, coeff_zero_eq_constantCoeff,
        zz10 (zz0o plantedSign)]
      norm_num
    · rw [if_neg hn, add_zero, zz5g n (Nat.pos_of_ne_zero hn), zz5e]

end A262395ForestLog

namespace A262395LogDeriv

open PowerSeries A262395Planted A262395PlantedSeries A262395ForestLog
open A262395FormalExp A262395Euler
open A262395GradeSums
open A262395Prefix
open scoped PowerSeries

theorem zz52 {t g : Series} (hg : constantCoeff g = 0)
    (ht : t = X * formalExp g) : euler t - t = t * euler g := by
  have he : t + (g - t) = g := by ring
  have hs : HasSubst (t + (g - t)) := by rw [he]; exact HasSubst.of_constantCoeff_zero' hg
  have h := euler_rooted hs (by rw [he]; exact ht)
  simpa only [he] using h

theorem zz7h (w : PlantedClass → ℚ) {n : ℕ} (hn : 0 < n) :
    coeff n (euler (globalLog w)) = ∑ d : Fin (n + 1),
      if (d : ℕ) ∣ n then (d : ℚ) * sumGrade d (fun p => w p ^ (n / (d : ℕ))) else 0 := by
  rw [euler_log_coeff w hn, zz7n]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : (d : ℕ) ∣ n
  · rw [if_pos h]
    unfold sumGrade
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (if classSize p.val ∣ n then (classSize p.val : ℚ) * w p.val ^ (n / classSize p.val) else 0) =
      (d : ℚ) * w p.val ^ (n / (d : ℕ))
    rw [p.property, if_pos h]
  · rw [if_neg h]
    unfold sumGrade
    refine Finset.sum_eq_zero fun p _ => ?_
    change (if classSize p.val ∣ n then (classSize p.val : ℚ) * w p.val ^ (n / classSize p.val) else 0) = 0
    rw [p.property, if_neg h]

private theorem zz4c (f : ℕ → ℚ) (n : ℕ) (h0 : f 0 = 0) :
    (∑ d : Fin (n + 1), f d) = ∑ d ∈ Finset.Icc 1 n, f d := by
  let shift : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hs : (Finset.range n).map shift = Finset.Icc 1 n := by
    ext i
    rw [Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := Finset.mem_range.mp hx
      exact ⟨Nat.succ_pos _, h⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
      change i - 1 + 1 = i
      omega
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ', h0, add_zero, ← hs, Finset.sum_map]
  rfl

theorem zz4y {n : ℕ} (hn : 0 < n) :
    coeff n (euler (globalLog fun _ => 1)) = ordinaryWeight ordinary n := by
  rw [zz7h _ hn]
  simp only [one_pow, sumGrade_ones]
  refine (zz4c (fun d => if d ∣ n then (d : ℚ) * ordinary d else 0) n (by simp)).trans ?_
  unfold ordinaryWeight
  exact Finset.sum_congr rfl fun d _ => by simp [Nat.dvd_iff_mod_eq_zero]

theorem zz56 (d : ℕ) : (if d = 1 then (-1 : ℚ) else coeff d shiftedSeries) = signed d := by
  rcases d with _ | _ | d
  · simp [shiftedSeries, signedSeries]
  · simp [A262395TreeGrowth.signed_one]
  · simp [shiftedSeries, signedSeries, coeff_succ_mul_X]

theorem zz6m {n : ℕ} (hn : 0 < n) :
    coeff n (euler (globalLog plantedSign)) = signedWeight ordinary (fun n => coeff n shiftedSeries) n := by
  rw [zz7h _ hn]
  simp only [sumGrade_sign_pow]
  refine (zz4c (fun d => if d ∣ n then (d : ℚ) *
    (if (n / d) % 2 = 0 then ordinary d else signed d) else 0) n (by simp)).trans ?_
  unfold signedWeight
  exact Finset.sum_congr rfl fun d _ => by simp [Nat.dvd_iff_mod_eq_zero, zz56]

end A262395LogDeriv

namespace A262395FreeFormula

open OMA.S_oeis_a262395 PowerSeries A262395Euler A262395PlantedSeries
open A262395ForestLog A262395MarkedCount A262395VertexSign A262395ForestCoeff
open A262395PairSigned A262395EdgeSigned A262395LogDeriv

theorem zz68 : shiftedSeries ^ 2 = signedSeries ^ 2 +
    C 4 * (X * signedSeries) + C 4 * X ^ 2 := by
  have h₂ : (C (2 : ℚ) : Series) = 2 := map_natCast (C : ℚ →+* Series) 2
  have h₄ : (C (4 : ℚ) : Series) = 4 := map_natCast (C : ℚ →+* Series) 4
  rw [shiftedSeries, h₂, h₄]
  ring

theorem zz5m (n : ℕ) (hn : 2 ≤ n) :
    2 * ((count n true : ℚ) - count n false) =
      2 * coeff n shiftedSeries - coeff n (shiftedSeries ^ 2) +
        (if n % 2 = 0 then ordinary (n / 2) else 0) + (if n = 2 then 4 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  have hdis := congrArg (fun z : ℤ => (z : ℚ)) (signed_count_eq (m + 1))
  push_cast at hdis
  have hv := signedVertex_succ m
  have hd := signedDart_coeff (m + 1)
  have he := signedEdge_relation (m + 1)
  have hu := zz56 (m + 1)
  rw [if_neg (show m + 1 ≠ 1 by omega), zz5g m hm] at hu
  have hsq := congrArg (coeff (m + 1)) zz68
  rw [map_add, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_C_mul_X_pow, signedSeries, coeff_mk] at hsq
  simp only [pow_two] at hsq ⊢
  unfold signedSeries at hd
  linarith

end A262395FreeFormula

namespace A262395RootRecurrences

open PowerSeries A262395Euler A262395LogDeriv A262395ForestLog A262395PlantedSeries
open A262395Prefix
open scoped PowerSeries

theorem zz7k {f g : Series} (hf : coeff 0 f = 0)
    (he : euler f - f = f * euler g) {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1) * coeff n f =
      ∑ j ∈ Finset.Icc 1 (n - 1), coeff j f * coeff (n - j) (euler g) := by
  have hh := congrArg (coeff n) he
  rw [map_sub, euler_coeff] at hh
  calc
    _ = coeff n (f * euler g) := by rw [← hh]; ring
    _ = ∑ j ∈ Finset.range (n + 1), coeff j f * coeff (n - j) (euler g) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = _ := by
      have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range (n + 1) := by
        intro j hj
        have hp := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      refine (Finset.sum_subset hsub fun j hj hnot => ?_).symm
      have hj' := Finset.mem_range.mp hj
      have hu : j = 0 ∨ j = n := by
        rw [Finset.mem_Icc] at hnot
        omega
      rcases hu with rfl | rfl
      · rw [hf, zero_mul]
      · simp [euler_coeff]

theorem ordinary_recurrence (N : ℕ) : ordinaryRecurrence ordinary N := by
  intro n hn _
  have hf : coeff 0 ordinarySeries = 0 := by simpa only [ordinarySeries, coeff_mk] using zz2r
  have he := zz52 (zz0o fun _ => 1) ordinary_rooted
  have hh := zz7k hf he hn
  simp only [ordinarySeries, coeff_mk] at hh
  rw [hh]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_Icc.mp hj
  exact congrArg (fun x => ordinary j * x) (zz4y (by omega : 0 < n - j))

theorem signed_recurrence (N : ℕ) :
    signedRecurrence ordinary (fun n => coeff n shiftedSeries) N := by
  intro n hn _
  have hf : coeff 0 shiftedSeries = 0 := by simp [shiftedSeries, signedSeries, signed_zero]
  have he := zz52 (zz0o plantedSign) signed_rooted
  rw [zz7k hf he hn]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_Icc.mp hj
  rw [zz6m (by omega : 0 < n - j)]

end A262395RootRecurrences

namespace A262395FiniteBridge

open OMA.S_oeis_a262395 PowerSeries A262395FreeFormula A262395RootRecurrences
open A262395ForestLog A262395PlantedSeries A262395TreeGrowth A262395Prefix A262395Packed
open scoped PowerSeries

theorem zz4o (N : ℕ) (t b : ℕ → ℤ)
    (ht0 : t 0 = 0) (hb0 : b 0 = 0) (ht1 : t 1 = 1) (hb1 : b 1 = 1)
    (ht : ordinaryRecurrence (fun n => (t n : ℚ)) N)
    (hb : signedRecurrence (fun n => (t n : ℚ)) (fun n => (b n : ℚ)) N)
    (n : ℕ) (hn : n ≤ N) : ordinary n = (t n : ℚ) ∧ coeff n shiftedSeries = (b n : ℚ) := by
  have htBase : ordinary 1 = (t 1 : ℚ) := by simp [ht1, ordinary_one]
  have hbBase : coeff 1 shiftedSeries = (b 1 : ℚ) := by
    norm_num [shiftedSeries, signedSeries, signed_one, hb1, coeff_C_mul]
  by_cases h0 : n = 0
  · subst n
    simp [ht0, hb0, zz2r, shiftedSeries, signedSeries, signed_zero]
  · exact prefix_unique htBase hbBase (ordinary_recurrence N) ht (signed_recurrence N) hb
      n (by omega) hn

/-- The integer expression checked for the candidate coefficient tables. -/
def candidateFree (t b q : ℕ → ℤ) (n : ℕ) : ℤ :=
  2 * b n - q n + (if n % 2 = 0 then t (n / 2) else 0) + (if n = 2 then 4 else 0)

end A262395FiniteBridge

namespace A262395RoundedRootBridge


open Finset PowerSeries
open A262395RoundedLogInt A262395RoundedLogData
open A262395FiniteBridge A262395ForestLog A262395PlantedSeries

set_option maxRecDepth 5000 in
theorem zz1w {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

set_option maxRecDepth 5000 in
theorem zz25 {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (h0 : f 0 = 0) :
    (∑ d ∈ range (n+1), f d) = ∑ d ∈ Icc 1 n, f d := by
  symm
  apply sum_subset
  · intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)
  · intro d hd hn
    have hr := mem_range.mp hd
    have hd0 : d = 0 := by rw [mem_Icc] at hn; omega
    simpa only [hd0] using h0

set_option maxRecDepth 5000 in
theorem castOrdinaryWeight (xs : List ℤ) (n : ℕ) :
    (A262395RoundedLogInt.ordinaryWeight xs n : ℚ) =
      A262395Prefix.ordinaryWeight (fun d => (entry xs d : ℚ)) n := by
  rw [A262395RoundedLogInt.ordinaryWeight, zz1w, zz25 _ _
    (by split <;> simp)]
  simp only [A262395Prefix.ordinaryWeight, Int.cast_sum, Int.cast_ite, Int.cast_mul,
    Int.cast_natCast, Int.cast_zero]

set_option maxRecDepth 5000 in
theorem castSignedWeight (xs ys : List ℤ) (n : ℕ) :
    (A262395RoundedLogInt.signedWeight xs ys n : ℚ) =
      A262395Prefix.signedWeight (fun d => (entry xs d : ℚ)) (fun d => (entry ys d : ℚ)) n := by
  rw [A262395RoundedLogInt.signedWeight, zz1w, zz25 _ _
    (by split <;> simp)]
  simp only [A262395Prefix.signedWeight, signedWeightPart, Int.cast_sum, Int.cast_ite,
    Int.cast_mul, Int.cast_natCast, Int.cast_zero, Int.cast_neg, Int.cast_one]

private def productsAt (xs ys : List ℤ) (n : ℕ) : List ℤ :=
  (xs.take (n + 1)).zipWith (· * ·) (ys.take (n + 1)).reverse

private def recurrenceRow (xs ws : List ℤ) (n : ℕ) : Bool :=
  decide (((n : ℤ) - 1) * entry xs n = (productsAt xs ws n).sum)

private def weights (f : ℕ → ℤ) : List ℤ := (List.range 80).map f

private theorem entry_weights (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ 79) :
    entry (weights f) n = f n := by
  simp only [entry, weights, List.getElem?_map, List.getElem?_range (by omega : n < 80),
    Option.map_some, Option.getD_some]

private theorem productsAt_eq (xs ws : List ℤ) {n : ℕ}
    (hx : n < xs.length) (hw : n < ws.length) :
    productsAt xs ws n = (List.range (n + 1)).map fun i => entry xs i * entry ws (n - i) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n + 1
  · have htake : (ws.take (n + 1)).length = n + 1 := List.length_take_of_le (by omega)
    rw [productsAt, List.getElem?_zipWith, List.getElem?_take_of_lt hi,
      List.getElem?_reverse' (j := n-i) (by omega), List.getElem?_take_of_lt (by omega : n-i < n+1),
      List.getElem?_map, List.getElem?_range hi, Option.map_some]
    simp only [entry, List.getElem?_eq_getElem (by omega : i < xs.length),
      List.getElem?_eq_getElem (by omega : n-i < ws.length), Option.getD_some]
  · rw [List.getElem?_eq_none, List.getElem?_eq_none]
    · simp only [List.length_map, List.length_range]; omega
    · simp only [productsAt, List.length_zipWith, List.length_take, List.length_reverse]; omega

private theorem recurrenceRow_sound {xs ws : List ℤ} {n : ℕ}
    (hxs : n < xs.length) (hws : n < ws.length)
    (hx : entry xs 0 = 0) (hw : entry ws 0 = 0)
    (h : recurrenceRow xs ws n = true) :
    ((n : ℚ) - 1) * (entry xs n : ℚ) =
      ∑ i ∈ Icc 1 (n - 1), (entry xs i : ℚ) * (entry ws (n - i) : ℚ) := by
  rw [recurrenceRow, decide_eq_true_eq, productsAt_eq xs ws hxs hws, zz1w] at h
  have hc := congrArg (fun x : ℤ => (x : ℚ)) h
  push_cast at hc
  refine hc.trans (Finset.sum_subset (fun i hi => ?_) (fun i hi hnot => ?_)).symm
  · have hmem := mem_Icc.mp hi
    exact mem_range.mpr (by omega)
  · have hmem := mem_range.mp hi
    have hend : i = 0 ∨ i = n := by rw [mem_Icc] at hnot; omega
    rcases hend with rfl | rfl
    · simp [hx]
    · simp [hw]

private def checkBlock (xs : List ℤ) (weight : ℕ → ℤ) (start len : ℕ) : Bool :=
  let w := weights weight
  (List.range len).all fun i =>
    let n := start + i
    decide (n < 2) || recurrenceRow xs w n

private def checkRows (xs : List ℤ) (weight : ℕ → ℤ) : Bool := checkBlock xs weight 0 80

private theorem joinBlocks {xs : List ℤ} {f : ℕ → ℤ} {a b c : ℕ}
    (h₁ : checkBlock xs f a b = true) (h₂ : checkBlock xs f (a+b) c = true) :
    checkBlock xs f a (b+c) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have htotal := List.mem_range.mp hi
  by_cases hb : i < b
  · exact List.all_eq_true.mp h₁ i (List.mem_range.mpr hb)
  · have h := List.all_eq_true.mp h₂ (i-b) (List.mem_range.mpr (by omega : i-b < c))
    dsimp only at h ⊢
    rwa [show a+b+(i-b) = a+i by omega] at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem ordinaryBlock0 : checkBlock t (A262395RoundedLogInt.ordinaryWeight t) 0 16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem ordinaryBlock16 : checkBlock t (A262395RoundedLogInt.ordinaryWeight t) 16 16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem ordinaryBlock32 : checkBlock t (A262395RoundedLogInt.ordinaryWeight t) 32 16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem ordinaryBlock48 : checkBlock t (A262395RoundedLogInt.ordinaryWeight t) 48 16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem ordinaryBlock64 : checkBlock t (A262395RoundedLogInt.ordinaryWeight t) 64 16 = true := by
  decide +kernel

private theorem ordinaryRows : checkRows t (A262395RoundedLogInt.ordinaryWeight t) = true :=
  joinBlocks (a := 0) (b := 16) (c := 64) ordinaryBlock0
    (joinBlocks (a := 16) (b := 16) (c := 48) ordinaryBlock16
    (joinBlocks (a := 32) (b := 16) (c := 32) ordinaryBlock32
    (joinBlocks (a := 48) (b := 16) (c := 16) ordinaryBlock48
    (ordinaryBlock64))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem signedBlock0 : checkBlock b (A262395RoundedLogInt.signedWeight t b) 0 16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem signedBlock16 : checkBlock b (A262395RoundedLogInt.signedWeight t b) 16 16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem signedBlock32 : checkBlock b (A262395RoundedLogInt.signedWeight t b) 32 16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem signedBlock48 : checkBlock b (A262395RoundedLogInt.signedWeight t b) 48 16 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem signedBlock64 : checkBlock b (A262395RoundedLogInt.signedWeight t b) 64 16 = true := by
  decide +kernel

private theorem signedRows : checkRows b (A262395RoundedLogInt.signedWeight t b) = true :=
  joinBlocks (a := 0) (b := 16) (c := 64) signedBlock0
    (joinBlocks (a := 16) (b := 16) (c := 48) signedBlock16
    (joinBlocks (a := 32) (b := 16) (c := 32) signedBlock32
    (joinBlocks (a := 48) (b := 16) (c := 16) signedBlock48
    (signedBlock64))))

private theorem zz6u {xs : List ℤ} {f : ℕ → ℤ}
    (hxs : xs.length = 80) (hx : entry xs 0 = 0) (hw : f 0 = 0) (h : checkRows xs f = true)
    {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 79) :
    ((n : ℚ) - 1) * (entry xs n : ℚ) =
      ∑ i ∈ Icc 1 (n - 1), (entry xs i : ℚ) * (f (n - i) : ℚ) := by
  have hc := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  have hr : recurrenceRow xs (weights f) n = true := by
    simpa [Nat.not_lt_of_ge hn] using hc
  have hwlen : (weights f).length = 80 := by simp [weights]
  refine (recurrenceRow_sound (by omega) (by omega) hx
      ((entry_weights f 0 (by decide)).trans hw) hr).trans ?_
  exact Finset.sum_congr rfl fun i _ => by rw [entry_weights _ _ (by omega)]

set_option maxRecDepth 5000 in
theorem zz1a (n : ℕ) (hn : n ≤ 79) :
    ordinary n = (entry t n : ℚ) ∧ coeff n shiftedSeries = (entry b n : ℚ) := by
  apply zz4o 79 (entry t) (entry b) rfl rfl rfl rfl _ _ n hn
  · intro i hi hN
    refine (zz6u (f := A262395RoundedLogInt.ordinaryWeight t)
      (by decide) rfl rfl ordinaryRows hi hN).trans ?_
    exact Finset.sum_congr rfl fun j _ => by rw [castOrdinaryWeight]
  · intro i hi hN
    refine (zz6u (f := A262395RoundedLogInt.signedWeight t b)
      (by decide) rfl rfl signedRows hi hN).trans ?_
    exact Finset.sum_congr rfl fun j _ => by rw [castSignedWeight]

end A262395RoundedRootBridge

namespace A262395Cutoff58

open Finset PowerSeries A262395ForestLog A262395PlantedSeries
open A262395RoundedRootBridge A262395RoundedLogInt A262395RoundedLogData
open A262395FreeFormula A262395FiniteBridge
open scoped PowerSeries

def finiteSquare58 (n : ℕ) : ℤ :=
  ((List.range (n+1)).map fun i => entry b i * entry b (n-i)).sum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem finiteCounts58 : ∀ i : Fin 56,
    0 ≤ candidateFree (entry t) (entry b) finiteSquare58 (i.val+2) := by
  decide +kernel

theorem registered_finite58 (n : ℕ) (hn : 2 ≤ n) (hN : n < 58) :
    OMA.S_oeis_a262395.count n false ≤ OMA.S_oeis_a262395.count n true := by
  have h := zz5m n hn
  have hSquare : coeff n (shiftedSeries^2) = (finiteSquare58 n : ℚ) := by
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      finiteSquare58, zz1w, Int.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [Int.cast_mul]
    rw [(zz1a i (by have := mem_range.mp hi; omega)).2,
      (zz1a (n-i) (by omega)).2]
  rw [(zz1a n (by omega)).2, hSquare, (zz1a (n/2) (by omega)).1] at h
  have hFin := finiteCounts58 ⟨n-2, by omega⟩
  change 0 ≤ candidateFree (entry t) (entry b) finiteSquare58 (n-2+2) at hFin
  rw [show n-2+2 = n by omega] at hFin
  have hInt : (0 : ℚ) ≤ (candidateFree (entry t) (entry b) finiteSquare58 n : ℚ) := by
    exact_mod_cast hFin
  have hExact : 2 * ((OMA.S_oeis_a262395.count n true : ℚ) -
      OMA.S_oeis_a262395.count n false) = (candidateFree (entry t) (entry b) finiteSquare58 n : ℚ) := by
    simpa only [candidateFree, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_ite, Int.cast_zero] using h
  have hCounts : (OMA.S_oeis_a262395.count n false : ℚ) ≤
      OMA.S_oeis_a262395.count n true := by linarith only [hExact,hInt]
  exact_mod_cast hCounts


end A262395Cutoff58

namespace A262395HigherSignedLog

open PowerSeries Finset A262395Euler A262395FormalExp A262395ForestLog
open A262395PlantedSeries A262395LogDeriv A262395Prefix
open scoped PowerSeries

noncomputable def evenOrdinary : Series := expand 2 (by decide) ordinarySeries

noncomputable def higherSignedLog : Series :=
  globalLog plantedSign - signedSeries - C (1/2) * evenOrdinary

noncomputable def signedTerm (n d : ℕ) : ℚ :=
  (d : ℚ) * (if (n/d) % 2 = 0 then ordinary d else signed d)

noncomputable def higherTerm (n d : ℕ) : ℚ :=
  if n % d = 0 ∧ 3 ≤ n/d then signedTerm n d else 0

private theorem partition_term {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (if n % d = 0 then signedTerm n d else 0) =
      (if d = n then (n : ℚ)*signed n else 0) +
      (if n = 2*d then (d : ℚ)*ordinary d else 0) + higherTerm n d := by
  by_cases hv : n % d = 0
  · have hprod : d*(n/d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hv)
    have hPos : 0 < n/d := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,mul_zero] at hprod
      exact hn.ne' hprod.symm
    by_cases h1 : n/d = 1
    · have hEq : d = n := by simpa [h1] using hprod
      have h2 : n ≠ 2*d := by omega
      have hbad : ¬(n % d = 0 ∧ 3 ≤ n/d) := by omega
      rw [if_pos hv, if_pos hEq, if_neg h2, higherTerm, if_neg hbad, signedTerm, h1]
      norm_num [hEq]
    by_cases h2 : n/d = 2
    · have hEq : n = 2*d := by rw [h2] at hprod; omega
      have hne : d ≠ n := by omega
      have hbad : ¬(n % d = 0 ∧ 3 ≤ n/d) := by omega
      rw [if_pos hv, if_neg hne, if_pos hEq, higherTerm, if_neg hbad, signedTerm, h2]
      norm_num
    have h3 : 3 ≤ n/d := by omega
    have hne : d ≠ n := by
      intro h
      apply h1
      simpa only [← h] using Nat.div_self hd
    have hne' : n ≠ 2*d := by
      intro h
      apply h2
      rw [h, Nat.mul_comm, Nat.mul_div_cancel_left _ hd]
    simp [hv, h3, hne, hne', higherTerm]
  · have hne : d ≠ n := by
      intro h
      subst d
      exact hv (Nat.mod_self _)
    have hne' : n ≠ 2*d := by
      intro h
      apply hv
      rw [h]
      exact Nat.mod_eq_zero_of_dvd ⟨2, Nat.mul_comm _ _⟩
    simp [hv, hne, hne', higherTerm]

private theorem even_sum_term {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ Icc 1 n, if n = 2*d then (d : ℚ)*ordinary d else 0) =
      (n : ℚ)*coeff n (C (1/2)*evenOrdinary) := by
  by_cases h : 2 ∣ n
  · obtain ⟨k,rfl⟩ := h
    have hk : 0 < k := by omega
    have hkk : k ∈ Icc 1 (2*k) := mem_Icc.mpr ⟨by omega,by omega⟩
    have he (d : ℕ) : 2*k = 2*d ↔ k = d := by omega
    rw [coeff_C_mul, evenOrdinary, coeff_expand_mul, ordinarySeries, coeff_mk]
    simp only [he, sum_ite_eq, hkk, if_true, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [coeff_C_mul, evenOrdinary, coeff_expand_of_not_dvd _ _ _ h, mul_zero, mul_zero]
    exact sum_eq_zero fun d _ => if_neg fun he => h ⟨d,he⟩

theorem zz40 {n : ℕ} (hn : 0 < n) :
    coeff n higherSignedLog = (∑ d ∈ Icc 1 n, higherTerm n d)/(n : ℚ) := by
  have hw := zz6m hn
  rw [euler_coeff, signedWeight] at hw
  simp only [zz56] at hw
  change (n : ℚ)*coeff n (globalLog plantedSign) =
    ∑ d ∈ Icc 1 n, if n % d = 0 then signedTerm n d else 0 at hw
  have hs : (∑ d ∈ Icc 1 n, if n % d = 0 then signedTerm n d else 0) =
      (n : ℚ)*signed n + (n : ℚ)*coeff n (C (1/2)*evenOrdinary) + ∑ d ∈ Icc 1 n, higherTerm n d := by
    calc
      _ = ∑ d ∈ Icc 1 n, ((if d = n then (n : ℚ)*signed n else 0) +
          (if n = 2*d then (d : ℚ)*ordinary d else 0) + higherTerm n d) := by
        refine sum_congr rfl fun d hd => ?_
        exact partition_term hn (mem_Icc.mp hd).1
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, even_sum_term hn]
        simp [mem_Icc, hn.ne']
  apply (eq_div_iff (show (n : ℚ) ≠ 0 by positivity)).2
  simp only [higherSignedLog, map_sub, signedSeries, coeff_mk]
  calc
    _ = (n : ℚ)*coeff n (globalLog plantedSign) - (n : ℚ)*signed n -
        (n : ℚ)*coeff n (C (1/2)*evenOrdinary) := by ring
    _ = _ := by rw [hw,hs]; ring

theorem zz67 : shiftedSeries = X * formalExp
    (shiftedSeries - C 2*X + C (1/2)*evenOrdinary + higherSignedLog) := by
  have h : shiftedSeries - C 2*X + C (1/2)*evenOrdinary + higherSignedLog = globalLog plantedSign := by
    unfold shiftedSeries higherSignedLog
    ring
  rw [h]
  exact signed_rooted


end A262395HigherSignedLog

namespace A262395TreeCatalan

open A262395Planted A262395PlantedSeries A262395BranchClass A262395Multiset
  A262395BranchWeight A262395TreeGrowth

noncomputable def forestWeight (m : Multiset PlantedClass) : ℕ := (m.map classSize).sum

/-- Interpret the left subtree as the first tree and the right subtree as the remaining forest. -/
noncomputable def forestOf : BinaryTree Unit → Multiset PlantedClass
  | .nil => 0
  | .node _ left right => branchesEquiv.symm (forestOf left) ::ₘ forestOf right

theorem zz6s (p : PlantedClass) (m : Multiset PlantedClass) :
    forestWeight (p ::ₘ m) = classSize p + forestWeight m := by
  simp [forestWeight]

theorem zz41 (t : BinaryTree Unit) : forestWeight (forestOf t) = t.numNodes := by
  induction t with
  | nil => simp [forestOf, forestWeight]
  | node _ left right hl hr =>
    rw [forestOf, zz6s, zz17, ← forestWeight, hl, hr]
    simp only [BinaryTree.numNodes]
    omega

theorem forestOf_surjective : Function.Surjective forestOf := by
  have all (n : ℕ) : ∀ m : Multiset PlantedClass, forestWeight m = n → ∃ t, forestOf t = m := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m
      refine Multiset.induction_on m ?_ ?_
      · intro _
        exact ⟨.nil, rfl⟩
      · intro p rest _ hsize
        rw [zz6s] at hsize
        have hbranch : forestWeight (branches p) + 1 = classSize p := (zz06 p).1.symm
        have hpos := zz3b p
        have hleft : forestWeight (branches p) < n := by omega
        have hright : forestWeight rest < n := by omega
        obtain ⟨left, hl⟩ := ih _ hleft (branches p) rfl
        obtain ⟨right, hr⟩ := ih _ hright rest rfl
        refine ⟨.node () left right, ?_⟩
        rw [forestOf, hl, hr]
        exact congrArg (fun q => q ::ₘ rest) (branchesEquiv.symm_apply_apply p)
  intro m
  exact all (forestWeight m) m rfl

noncomputable def treeGrade (n : ℕ) : BinaryTree.treesOfNumNodesEq n → Grade (n + 1) :=
  fun t => ⟨branchesEquiv.symm (forestOf t.val), by
    rw [zz17, ← forestWeight, zz41, BinaryTree.mem_treesOfNumNodesEq.mp t.property]⟩

theorem treeGrade_surjective (n : ℕ) : Function.Surjective (treeGrade n) := by
  intro p
  obtain ⟨t, ht⟩ := forestOf_surjective (branches p.val)
  have hnodes : t.numNodes = n := by
    have hs := (zz06 p.val).1
    have hw : forestWeight (forestOf t) = forestWeight (branches p.val) := congrArg forestWeight ht
    rw [zz41] at hw
    have hp := p.property
    change classSize p.val = forestWeight (branches p.val) + 1 at hs
    omega
  refine ⟨⟨t, BinaryTree.mem_treesOfNumNodesEq.mpr hnodes⟩, Subtype.ext ?_⟩
  change branchesEquiv.symm (forestOf t) = p.val
  rw [ht]
  exact branchesEquiv.symm_apply_apply p.val

/-- Forgetting the order of children from plane rooted trees gives the Catalan upper bound. -/
theorem card_le_catalan (n : ℕ) : Nat.card (Grade (n + 1)) ≤ catalan n := by
  have hcard := Nat.card_le_card_of_surjective _ (treeGrade_surjective n)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan] using hcard

theorem card_le_four_pow (n : ℕ) : Nat.card (Grade (n + 1)) ≤ 4 ^ n := by
  refine (card_le_catalan n).trans ?_
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)

theorem zz4e (n : ℕ) : ordinary (n + 1) ≤ (4 : ℚ) ^ n := by
  unfold ordinary
  exact_mod_cast card_le_four_pow n

end A262395TreeCatalan

namespace A262395HigherSignedLog

open PowerSeries Finset A262395ForestLog A262395PlantedSeries A262395TreeCatalan A262395TreeGrowth

def higherIndices (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun d => n % d = 0 ∧ 3 ≤ n/d

theorem zz3z : constantCoeff higherSignedLog = 0 := by
  simp [higherSignedLog, zz0o, evenOrdinary, signedSeries, ordinarySeries,
    zz2r, signed_zero]

theorem zz5v (n : ℕ) :
    |coeff n higherSignedLog| ≤ ∑ d ∈ higherIndices n, (4 : ℚ)^(d-1)/3 := by
  by_cases hz : n = 0
  · subst n
    simp [higherIndices, zz3z, coeff_zero_eq_constantCoeff]
  have hn := Nat.pos_of_ne_zero hz
  have hCoeffs : coeff n higherSignedLog = ∑ d ∈ higherIndices n, signedTerm n d * (n : ℚ)⁻¹ := by
    rw [zz40 hn]
    simp only [higherTerm]
    rw [← sum_filter, div_eq_mul_inv, sum_mul]
    rfl
  rw [hCoeffs]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  obtain ⟨hds, hm, hk⟩ := mem_filter.mp hd
  have hd₀ : 0 < d := (mem_Icc.mp hds).1
  have hProd : d*(n/d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
  have hSmall : d*3 ≤ n := (Nat.mul_le_mul_left d hk).trans_eq hProd
  have hSmall' : (d : ℚ)*3 ≤ (n : ℚ) := by exact_mod_cast hSmall
  have hDiv : (d : ℚ)/(n : ℚ) ≤ 1/3 := (div_le_iff₀ (by positivity)).2 (by linarith only [hSmall'])
  let a := if (n/d)%2 = 0 then ordinary d else signed d
  have hSign : |a| ≤ ordinary d := by
    unfold a
    split
    · rw [abs_of_nonneg (show 0 ≤ ordinary d by unfold ordinary; positivity)]
    · exact abs_signed_le_ordinary d
  have hGrowth : ordinary d ≤ (4 : ℚ)^(d-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd₀.ne'
    exact zz4e j
  calc
    _ = ((d : ℚ)/(n : ℚ)) * |a| := by
      change |(d : ℚ)*a*(n : ℚ)⁻¹| = _
      simp only [abs_mul, abs_inv, abs_of_nonneg (show (0 : ℚ) ≤ d by positivity),
        abs_of_nonneg (show (0 : ℚ) ≤ n by positivity)]
      ring
    _ ≤ (1/3) * (4 : ℚ)^(d-1) :=
      mul_le_mul hDiv (hSign.trans hGrowth) (abs_nonneg _) (by norm_num)
    _ = _ := by ring


end A262395HigherSignedLog

namespace A262395NewtonPrefix

open PowerSeries A262395FormalExp A262395SeriesPrefix
open A262395Euler (Series)
open scoped PowerSeries

noncomputable def newtonStep (J G b : Series) : Series :=
  b - J * (b - X * formalExp (b + G))

theorem newtonStep_const {J G b : Series} (hb : constantCoeff b = 0) :
    constantCoeff (newtonStep J G b) = 0 := by
  simp [newtonStep, hb]

/-- Exact expansion around the rational approximation used in the certificate. -/
theorem newtonStep_expand (J G P v : Series)
    (hG : constantCoeff G = 0) (hP : constantCoeff P = 0) (hv : constantCoeff v = 0) :
    let W := X * formalExp (P+G)
    let F := P-W
    newtonStep J G (P+v)-P = -J*F + (1-J*(1-P))*v - J*F*v +
      J*W*(formalExp v-1-v) := by
  dsimp only
  unfold newtonStep
  rw [show P+v+G = (P+G)+v by ring, zz1v (by simp [hP,hG]) hv]
  ring

/-- Multiplication by the approximate inverse improves agreement by one degree. -/
theorem zz48 {J G b c : Series} {n : ℕ}
    (hJ : constantCoeff J = 1) (hG : constantCoeff G = 0)
    (hb : constantCoeff b = 0) (hc : constantCoeff c = 0) (h : Agree n b c) :
    Agree (n+1) (newtonStep J G b) (newtonStep J G c) := by
  have hJ' : Agree 1 (1 : Series) J := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simp [coeff_zero_eq_constantCoeff, hJ]
  have hJd : (X : Series)^1 ∣ 1-J := agree_iff.mp hJ'
  have hbc : (X : Series)^n ∣ b-c := agree_iff.mp h
  have hbg : Agree n (b+G) (c+G) := by
    intro i hi
    simp only [map_add, h i hi]
  have hEG : Agree n (formalExp (b+G)) (formalExp (c+G)) :=
    agree_exp (by simp [hb,hG]) (by simp [hc,hG]) hbg
  have hE : (X : Series)^n ∣ formalExp (b+G)-formalExp (c+G) := agree_iff.mp hEG
  have h1 : (X : Series)^(n+1) ∣ (1-J)*(b-c) := by
    rw [Nat.add_comm n 1, pow_add]
    exact mul_dvd_mul hJd hbc
  have h2 : (X : Series)^(n+1) ∣ J*X*(formalExp (b+G)-formalExp (c+G)) := by
    have h21 : (X : Series)^(1+n) ∣ X*(formalExp (b+G)-formalExp (c+G)) := by
      rw [pow_add, pow_one]
      exact mul_dvd_mul (dvd_refl _) hE
    rw [Nat.add_comm n 1, mul_assoc]
    exact dvd_mul_of_dvd_right h21 J
  apply agree_iff.mpr
  have he : newtonStep J G b-newtonStep J G c =
      (1-J)*(b-c)+J*X*(formalExp (b+G)-formalExp (c+G)) := by
    unfold newtonStep
    ring
  rw [he]
  exact dvd_add h1 h2

noncomputable def newtonOrbit (J G P : Series) : ℕ → Series
  | 0 => P
  | n+1 => newtonStep J G (newtonOrbit J G P n)

theorem zz0y {J G P : Series} (hP : constantCoeff P = 0) (n : ℕ) :
    constantCoeff (newtonOrbit J G P n) = 0 := by
  induction n with
  | zero => exact hP
  | succ _ ih => exact newtonStep_const ih

theorem newtonOrbit_agrees {J G P exactRoot : Series}
    (hJ : constantCoeff J = 1) (hG : constantCoeff G = 0) (hP : constantCoeff P = 0)
    (hC : constantCoeff exactRoot = 0)
    (hf : exactRoot = X * formalExp (exactRoot+G)) (n : ℕ) :
    Agree n (newtonOrbit J G P n) exactRoot := by
  have hf' : newtonStep J G exactRoot = exactRoot := by
    unfold newtonStep
    rw [← hf, sub_self, mul_zero, sub_zero]
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h := zz48 hJ hG (zz0y hP n) hC ih
    rw [hf'] at h
    exact h

private theorem zeroOrbit_adjacent {G : Series} (hG : constantCoeff G = 0) (n : ℕ) :
    Agree n (newtonOrbit 1 G 0 n) (newtonOrbit 1 G 0 (n+1)) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    exact zz48 (by simp) hG (zz0y (by simp) n)
      (zz0y (by simp) (n+1)) ih

private theorem zeroOrbit_agrees_from {G : Series} (hG : constantCoeff G = 0) {i n : ℕ}
    (hi : i < n) (k : ℕ) :
    coeff i (newtonOrbit 1 G 0 n) = coeff i (newtonOrbit 1 G 0 (n+k)) := by
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (zeroOrbit_adjacent hG (n+k) i (by omega))

/-- Coefficientwise limit of the rational formal rooted recurrence. -/
noncomputable def zeroFixed (G : Series) : Series :=
  PowerSeries.mk fun i => coeff i (newtonOrbit 1 G 0 (i+1))

theorem zz7a {G : Series} (hG : constantCoeff G = 0) (n : ℕ) :
    Agree n (zeroFixed G) (newtonOrbit 1 G 0 n) := by
  intro i hi
  rw [zeroFixed, coeff_mk]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
  exact zeroOrbit_agrees_from hG (by omega) k

theorem zz55 (G : Series) : constantCoeff (zeroFixed G) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, zeroFixed, coeff_mk, coeff_zero_eq_constantCoeff]
  exact zz0y (by simp) 1

theorem zeroFixed_eq {G : Series} (hG : constantCoeff G = 0) :
    zeroFixed G = X * formalExp (zeroFixed G + G) := by
  have hs : newtonStep 1 G (zeroFixed G) = zeroFixed G := by
    ext i
    have h := zz48 (by simp : constantCoeff (1 : Series) = 1) hG
      (zz55 G) (zz0y (by simp) i) (zz7a hG i)
    exact (h i (by omega)).trans ((zz7a hG (i+1) i (by omega)).symm)
  simpa [newtonStep] using hs.symm

end A262395NewtonPrefix

namespace A262395ExpRemainder

open Finset PowerSeries A262395FormalExp A262395SeriesPrefix A262395PrefixNorm
open A262395Euler (Series)
open scoped PowerSeries

noncomputable def expTerm (v : Series) (k : ℕ) : Series := C ((k.factorial : ℚ)⁻¹) * v^k

theorem zz0w {v : Series} (hv : constantCoeff v = 0) (N : ℕ) :
    Agree N (formalExp v) (∑ k ∈ range N, expTerm v k) := by
  intro i hi
  have hx : (X : Series) ∣ v := X_dvd_iff.mpr hv
  rw [formalExp, coeff_subst' (HasSubst.of_constantCoeff_zero' hv), map_sum]
  rw [finsum_eq_sum_of_support_subset _ (s := range N)]
  · apply sum_congr rfl
    intro j _
    simp [expTerm, coeff_C_mul, coeff_exp, div_eq_mul_inv]
  · intro j hj
    change j ∈ range N
    rw [mem_range]
    by_contra! hj'
    have hc : coeff i (v^j) = 0 := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx j) i (by omega)
    exact hj (by simp [hc])

theorem zz0l (q a : ℚ) (p : Series) (N : ℕ) :
    prefixNorm q (C a * p) N = |a| * prefixNorm q p N := by
  simp only [prefixNorm, mul_sum, coeff_C_mul, abs_mul, mul_assoc]

set_option maxHeartbeats 600000 in
theorem zz2g {q : ℚ} (hq : 0 ≤ q) {ι : Type*}
    (s : Finset ι) (p : ι → Series) (N : ℕ) :
    prefixNorm q (∑ i ∈ s, p i) N ≤ ∑ i ∈ s, prefixNorm q (p i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prefixNorm]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hadd := zz03 hq (p a) (∑ i ∈ s, p i) N
    exact hadd.trans (add_le_add le_rfl ih)

theorem zz1i {q e : ℚ} (hq : 0 ≤ q) (he : 0 ≤ e)
    (p : Series) (N k : ℕ) (hp : prefixNorm q p N ≤ e) :
    prefixNorm q (p^k) N ≤ e^k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    cases N with
    | zero => norm_num [prefixNorm]
    | succ N => rw [prefixNorm, sum_range_succ']; simp [coeff_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (zz1j hq _ _ N).trans (mul_le_mul ih hp (zz02 hq p N) (pow_nonneg he k))

theorem zz1n {e : ℚ} (he : 0 ≤ e) (he' : e ≤ 1/2) (N : ℕ) :
    (∑ k ∈ range N, e^k) ≤ 2 := by
  have hgeom := geom_sum_mul_neg e N
  have hnon : 0 ≤ ∑ k ∈ range N, e^k := sum_nonneg fun _ _ => pow_nonneg he _
  have h₁ : (∑ k ∈ range N, e^k) * (1/2) ≤ (∑ k ∈ range N, e^k) * (1-e) :=
    mul_le_mul_of_nonneg_left (by linarith) hnon
  linarith only [hgeom, h₁, pow_nonneg he N]

/-- A rational quadratic upper bound for the exponential remainder in the
finite weighted coefficient norm, uniform in the prefix length. -/
theorem zz1e {q e : ℚ} (hq : 0 ≤ q) (he : 0 ≤ e) (he' : e ≤ 1/2)
    {v : Series} (hv : constantCoeff v = 0) (N : ℕ) (hNorm : prefixNorm q v N ≤ e) :
    prefixNorm q (formalExp v-1-v) N ≤ e^2 := by
  have hr : (∑ k ∈ range (N+2), expTerm v k) = 1+v+∑ k ∈ range N, expTerm v (k+2) := by
    rw [sum_range_succ', sum_range_succ']
    simp only [expTerm, pow_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, inv_one, map_one, one_mul, pow_one]
    ring
  have ht := zz0w hv (N+2)
  rw [hr] at ht
  have hn : prefixNorm q (formalExp v-1-v) N = prefixNorm q (∑ k ∈ range N, expTerm v (k+2)) N := by
    apply sum_congr rfl
    intro i hi
    have h₁ := ht i (by have := mem_range.mp hi; omega)
    simp only [map_add, map_sub] at h₁ ⊢
    have heq : coeff i (formalExp v)-coeff i (1 : Series)-coeff i v =
        coeff i (∑ k ∈ range N, expTerm v (k+2)) := by linarith only [h₁]
    rw [heq]
  rw [hn]
  calc
    _ ≤ ∑ k ∈ range N, prefixNorm q (expTerm v (k+2)) N := zz2g hq _ _ _
    _ ≤ ∑ k ∈ range N, (1/2) * (e^2 * e^k) := by
      refine sum_le_sum fun k _ => ?_
      have hk : 2 ≤ (k+2).factorial := by
        rw [show k+2 = (k+1)+1 by omega, Nat.factorial_succ]
        exact (show 2 ≤ (k+1)+1 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
      have hkp : (2 : ℚ) ≤ (k+2).factorial := by exact_mod_cast hk
      have hf : (0 : ℚ) < (k+2).factorial := by positivity
      have hh : |((k+2).factorial : ℚ)⁻¹| ≤ 1/2 := by
        rw [abs_of_nonneg (inv_nonneg.mpr hf.le)]
        simpa only [one_div] using (inv_le_inv₀ hf (by norm_num : (0 : ℚ) < 2)).2 hkp
      rw [expTerm, zz0l, ← pow_add, Nat.add_comm 2 k]
      exact mul_le_mul hh (zz1i hq he v N (k+2) hNorm)
        (zz02 hq _ N) (by norm_num)
    _ ≤ e^2 := by
      simp_rw [← mul_assoc, ← mul_sum]
      have h := mul_le_mul_of_nonneg_left (zz1n he he' N)
        (by positivity : 0 ≤ (1/2 : ℚ)*e^2)
      linarith only [h]

end A262395ExpRemainder

namespace A262395NewtonPrefix

open PowerSeries A262395FormalExp A262395PrefixNorm A262395ExpRemainder
open A262395Euler (Series)
open scoped PowerSeries

/-- Sufficient finite norm bounds for one step of the certified Newton orbit. -/
theorem zz6c {J G P v : Series} {q e j d f w : ℚ} {N : ℕ}
    (hq : 0 ≤ q) (he : 0 ≤ e) (heMax : e ≤ 1/2) (hj : 0 ≤ j) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hG : constantCoeff G = 0) (hP : constantCoeff P = 0) (hv : constantCoeff v = 0)
    (hJ : prefixNorm q J N ≤ j) (hD : prefixNorm q (1-J*(1-P)) N ≤ d)
    (hF : prefixNorm q (P-X*formalExp (P+G)) N ≤ f)
    (hW : prefixNorm q (X*formalExp (P+G)) N ≤ w) (hV : prefixNorm q v N ≤ e)
    (hball : j*f + d*e + j*f*e + (j*w)*e^2 ≤ e) :
    prefixNorm q (newtonStep J G (P+v)-P) N ≤ e := by
  let W : Series := X*formalExp (P+G)
  let F := P-W
  let D := 1-J*(1-P)
  let E := formalExp v-1-v
  have hw : 0 ≤ w := (zz02 hq W N).trans hW
  have ha : prefixNorm q (-(J*F)) N ≤ j*f := by
    rw [zz1b]
    exact zz00 hq hj hJ hF
  have hb : prefixNorm q (D*v) N ≤ d*e := zz00 hq hd hD hV
  have hc : prefixNorm q (J*F*v) N ≤ (j*f)*e :=
    zz00 hq (mul_nonneg hj hf) (zz00 hq hj hJ hF) hV
  have hδ : prefixNorm q (J*W*E) N ≤ (j*w)*e^2 :=
    zz00 hq (mul_nonneg hj hw) (zz00 hq hj hJ hW)
      (zz1e hq he heMax hv N hV)
  have hstep : newtonStep J G (P+v)-P = -(J*F)+(D*v)-(J*F*v)+(J*W*E) := by
    simpa only [W, F, D, E, neg_mul] using newtonStep_expand J G P v hG hP hv
  rw [hstep]
  have h₁ := zz03 hq (-(J*F)+(D*v)-(J*F*v)) (J*W*E) N
  have h₂ := zz2h hq (-(J*F)+(D*v)) (J*F*v) N
  have h₃ := zz03 hq (-(J*F)) (D*v) N
  linarith only [h₁,h₂,h₃,ha,hb,hc,hδ,hball]

/-- Bound every finite prefix of the exact formal rooted solution using a
finite coefficient ball for the same prefix. -/
theorem zeroFixed_prefix_ball {J G P : Series} {q e j d f w : ℚ} {N : ℕ}
    (hq : 0 ≤ q) (he : 0 ≤ e) (heMax : e ≤ 1/2) (hj : 0 ≤ j) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hG : constantCoeff G = 0) (hP : constantCoeff P = 0) (hJ₀ : constantCoeff J = 1)
    (hJ : prefixNorm q J N ≤ j) (hD : prefixNorm q (1-J*(1-P)) N ≤ d)
    (hF : prefixNorm q (P-X*formalExp (P+G)) N ≤ f)
    (hW : prefixNorm q (X*formalExp (P+G)) N ≤ w)
    (hball : j*f + d*e + j*f*e + (j*w)*e^2 ≤ e) :
    prefixNorm q (zeroFixed G-P) N ≤ e := by
  have hOrbitBall (k : ℕ) : prefixNorm q (newtonOrbit J G P k-P) N ≤ e := by
    induction k with
    | zero => change prefixNorm q (P-P) N ≤ e; simpa [prefixNorm] using he
    | succ k ih =>
      let v := newtonOrbit J G P k-P
      have hv : constantCoeff v = 0 := by simp [v, zz0y hP, hP]
      have had : P+v = newtonOrbit J G P k := by unfold v; ring
      have hh := zz6c hq he heMax hj hd hf hG hP hv hJ hD hF hW ih hball
      rw [had] at hh
      exact hh
  have ha := newtonOrbit_agrees hJ₀ hG hP (zz55 G) (zeroFixed_eq hG) N
  refine le_trans ?_ (hOrbitBall N)
  apply le_of_eq
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sub, map_sub, ha i (Finset.mem_range.mp hi)]

end A262395NewtonPrefix

namespace A262395NewtonPrefix

open Finset PowerSeries A262395FormalExp A262395SeriesPrefix A262395PrefixNorm A262395ExpRemainder
open A262395Euler (Series)
open scoped PowerSeries

theorem zz6e {v : Series} (hv : constantCoeff v = 0) :
    (1-v)*geom.subst v = 1 := by
  let hs := HasSubst.of_constantCoeff_zero' hv
  have hh := congrArg (substAlgHom hs) geom_identity
  simpa only [map_mul, map_sub, map_one, coe_substAlgHom, subst_X hs] using hh

private theorem geometric_subst_agree {v : Series} (hv : constantCoeff v = 0) (N : ℕ) :
    Agree N (geom.subst v) (∑ k ∈ range N, v^k) := by
  intro i hi
  have hx : (X : Series) ∣ v := X_dvd_iff.mpr hv
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hv), map_sum]
  simp only [geom, coeff_mk, one_smul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  change j ∈ range N
  rw [mem_range]
  by_contra! hj'
  exact hj (X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx j) i (by omega))

theorem zz3r {q d : ℚ} (hq : 0 ≤ q) (hd : 0 ≤ d) (h₁ : d < 1)
    {v : Series} (hv : constantCoeff v = 0) (N : ℕ) (hNorm : prefixNorm q v N ≤ d) :
    prefixNorm q (geom.subst v-1) N ≤ d/(1-d) := by
  have he := geometric_subst_agree hv (N+1)
  rw [sum_range_succ', pow_zero] at he
  have hEq : prefixNorm q (geom.subst v-1) N = prefixNorm q (∑ k ∈ range N, v^(k+1)) N := by
    apply sum_congr rfl
    intro i hi
    have hh := he i (by have := mem_range.mp hi; omega)
    rw [map_sub, hh, map_add, add_sub_cancel_right]
  have hgeom : (∑ k ∈ range N, d^k) ≤ 1/(1-d) := by
    apply (le_div_iff₀ (by linarith)).2
    rw [geom_sum_mul_neg]
    linarith only [pow_nonneg hd N]
  rw [hEq]
  calc
    _ ≤ ∑ k ∈ range N, prefixNorm q (v^(k+1)) N := zz2g hq _ _ _
    _ ≤ ∑ k ∈ range N, d^(k+1) := sum_le_sum fun k _ => zz1i hq hd v N (k+1) hNorm
    _ = d*(∑ k ∈ range N, d^k) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => pow_succ' d k
    _ ≤ _ := by simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hgeom hd

noncomputable def invApprox (J B : Series) : Series := J * geom.subst (1-J*(1-B))

theorem zz1c {J B : Series} (hJ : constantCoeff J = 1) (hB : constantCoeff B = 0) :
    (1-B) * invApprox J B = 1 := by
  have hD : constantCoeff (1-J*(1-B)) = 0 := by simp [hJ,hB]
  unfold invApprox
  have he := zz6e hD
  rw [sub_sub_cancel] at he
  simpa only [mul_assoc, mul_left_comm (1-B) J] using he

theorem norm_inverse_defect {J B P : Series} {q j d e : ℚ} (hq : 0 ≤ q) (hj : 0 ≤ j)
    (N : ℕ) (hJ : prefixNorm q J N ≤ j) (hP : prefixNorm q (1-J*(1-P)) N ≤ d)
    (hE : prefixNorm q (B-P) N ≤ e) : prefixNorm q (1-J*(1-B)) N ≤ d+j*e := by
  have h : 1-J*(1-B) = (1-J*(1-P))+J*(B-P) := by ring
  rw [h]
  exact (zz03 hq _ _ N).trans (add_le_add hP (zz00 hq hj hJ hE))


end A262395NewtonPrefix

namespace A262395Cutoff58

open PowerSeries A262395Euler A262395FormalExp A262395PlantedSeries
open A262395HigherSignedLog A262395NewtonPrefix
open scoped PowerSeries

noncomputable def ordinaryTrunc28 : Series := PowerSeries.mk fun n => if n ≤ 28 then ordinary n else 0

noncomputable def evenTrunc28 : Series := expand 2 (by decide) ordinaryTrunc28

noncomputable def baseLog58 : Series := -C 2 * X + C (1/2) * evenTrunc28 + higherSignedLog

theorem zz1l : constantCoeff baseLog58 = 0 := by
  simp [baseLog58, evenTrunc28, ordinaryTrunc28, zz2r, zz3z]

noncomputable def baseRoot58 : Series := zeroFixed baseLog58

theorem zz07 : constantCoeff baseRoot58 = 0 := zz55 _

theorem baseRoot58_eq : baseRoot58 = X * formalExp (baseRoot58 + baseLog58) :=
  zeroFixed_eq zz1l

noncomputable def inverse58 : Series := invApprox 1 baseRoot58 - 1

theorem zz60 : (1 - baseRoot58) * inverse58 = baseRoot58 := by
  have hI := zz1c (J := (1 : Series)) (by simp) zz07
  unfold inverse58
  linear_combination hI

theorem inverse58_const : constantCoeff inverse58 = 0 := by
  have h := congrArg (fun f : Series => constantCoeff f) zz60
  simpa [zz07] using h

noncomputable def basePolynomial58 (P : Series) : Series :=
  P - C (1/2)*P^2 + C (1/2)*evenTrunc28 - C 2*X + C 2*X^2

noncomputable def baseResidual58 (P : Series) : Series := P - X*formalExp (P+baseLog58)

end A262395Cutoff58

namespace A262395Dres

open PowerSeries A262395Euler A262395FormalExp
open scoped PowerSeries

noncomputable def linearTerm (first : ℚ) : Series := C first * X

noncomputable def differentialDefect (P H : Series) : Series :=
  euler P - P - P * euler H

noncomputable def conjugatedResidual (P H : Series) (first : ℚ) : Series :=
  P * formalExp (-H) - linearTerm first

theorem euler_sub (P Q : Series) : euler (P-Q) = euler P - euler Q := by
  simp only [euler, map_sub, mul_sub]

theorem euler_neg (P : Series) : euler (-P) = -euler P := by
  simp only [euler, map_neg, mul_neg]

theorem euler_linearTerm (a : ℚ) : euler (linearTerm a) = linearTerm a := by
  simp [euler, linearTerm, Derivation.leibniz, smul_eq_mul, mul_comm]

theorem euler_formalExp {H : Series} (hH : constantCoeff H = 0) :
    euler (formalExp H) = formalExp H * euler H := by
  simp only [euler, zz28 hH]
  ring

theorem zz3q {P H : Series} (hH : constantCoeff H = 0) (a : ℚ) :
    euler (conjugatedResidual P H a) - conjugatedResidual P H a =
      differentialDefect P H * formalExp (-H) := by
  have hn : constantCoeff (-H) = 0 := by simp [hH]
  unfold conjugatedResidual differentialDefect
  rw [euler_sub, euler_leibniz, euler_formalExp hn, euler_neg, euler_linearTerm]
  ring

theorem residual_zero {P H : Series} (hP : constantCoeff P = 0) (a : ℚ) :
    coeff 0 (conjugatedResidual P H a) = 0 := by
  simp [conjugatedResidual, linearTerm, coeff_zero_eq_constantCoeff, hP]

theorem residual_one {P H : Series} {a : ℚ} (hP : constantCoeff P = 0)
    (hH : constantCoeff H = 0) (hPa : coeff 1 P = a) :
    coeff 1 (conjugatedResidual P H a) = 0 := by
  have hn : constantCoeff (-H) = 0 := by simp [hH]
  simp [conjugatedResidual, linearTerm, coeff_one_mul, hP, hPa, zz10 hn]

theorem residual_unconjugate {P H : Series} (hH : constantCoeff H = 0) (a : ℚ) :
    conjugatedResidual P H a * formalExp H = P - linearTerm a * formalExp H := by
  have hn : constantCoeff (-H) = 0 := by simp [hH]
  have hprod := zz1v hn hH
  rw [neg_add_cancel, zz63] at hprod
  simp only [conjugatedResidual, sub_mul, mul_assoc, ← hprod, mul_one]


end A262395Dres

namespace A262395Dres

open PowerSeries Finset A262395Euler A262395FormalExp A262395PrefixNorm
open scoped PowerSeries

noncomputable def eulerInverse (F : Series) : Series :=
  PowerSeries.mk fun n => if 2 ≤ n then coeff n F / ((n : ℚ) - 1) else 0

noncomputable def throughDegree (F : Series) (L : ℕ) : Series :=
  PowerSeries.mk fun n => if n ≤ L then coeff n F else 0

theorem zz0g (F : Series) (L n : ℕ) :
    coeff n (throughDegree F L) = if n ≤ L then coeff n F else 0 :=
  coeff_mk _ _

theorem zz3p (F : Series) (L n : ℕ) :
    coeff n (F-throughDegree F L) = if n ≤ L then 0 else coeff n F := by
  rw [map_sub, zz0g]
  by_cases hn : n ≤ L <;> simp [hn]

theorem aboveDegree_support (F : Series) (L : ℕ) :
    (X : Series)^(L+1) ∣ F-throughDegree F L := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [zz3p, if_pos (by omega)]

private theorem one_lt_cast {n : ℕ} (hn : 2 ≤ n) : (1 : ℚ) < n := by
  exact_mod_cast (show 1 < n by omega)

theorem eulerInverse_add (f g : Series) :
    eulerInverse (f+g) = eulerInverse f + eulerInverse g := by
  ext n
  simp only [eulerInverse, map_add, coeff_mk]
  by_cases hn : 2 ≤ n <;> simp [hn, add_div]

theorem eulerInverse_recovers {A : Series} (h0 : coeff 0 A = 0) (h1 : coeff 1 A = 0) :
    eulerInverse (euler A-A) = A := by
  ext n
  rw [eulerInverse, coeff_mk]
  by_cases hn : 2 ≤ n
  · rw [if_pos hn, map_sub, euler_coeff]
    have h : (n : ℚ) - 1 ≠ 0 := (sub_pos.mpr (one_lt_cast hn)).ne'
    apply (div_eq_iff h).2
    ring
  · rw [if_neg hn]
    have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl
    · exact h0.symm
    · exact h1.symm

theorem eulerInverse_norm_le {q : ℚ} (hq : 0 ≤ q) (F : Series) (N : ℕ) :
    prefixNorm q (eulerInverse F) N ≤ prefixNorm q F N := by
  unfold prefixNorm
  refine sum_le_sum fun n _ => ?_
  rw [eulerInverse, coeff_mk]
  by_cases hn : 2 ≤ n
  · have hcast : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have h : (1 : ℚ) ≤ (n : ℚ)-1 := by linarith
    rw [if_pos hn, abs_div, abs_of_nonneg (by linarith : (0 : ℚ) ≤ (n : ℚ)-1)]
    exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) h) (pow_nonneg hq _)
  · rw [if_neg hn, abs_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (pow_nonneg hq _)

theorem zz5x {q : ℚ} (hq : 0 ≤ q) {L : ℕ} (hL : 0 < L)
    {F : Series} (hF : (X : Series)^(L+1) ∣ F) (N : ℕ) :
    prefixNorm q (eulerInverse F) N ≤ (L : ℚ)⁻¹ * prefixNorm q F N := by
  have hLp : (0 : ℚ) < L := by exact_mod_cast hL
  rw [prefixNorm, prefixNorm, mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [eulerInverse, coeff_mk]
  by_cases hn : n < L+1
  · rw [X_pow_dvd_iff.mp hF n hn]
    simp
  · have hn₂ : 2 ≤ n := by omega
    have hcast : (L : ℚ) + 1 ≤ n := by exact_mod_cast (show L+1 ≤ n by omega)
    have hdiff : (L : ℚ) ≤ (n : ℚ)-1 := by linarith
    rw [if_pos hn₂, abs_div, abs_of_nonneg (hLp.le.trans hdiff)]
    calc
      _ ≤ (|coeff n F|/(L : ℚ))*q^n :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg _) hLp hdiff)
          (pow_nonneg hq _)
      _ = _ := by simp only [div_eq_mul_inv]; ring

/-- Dividing the high residual by degree minus one saves a factor `L`,
because a formal product retains its initial zero coefficients. -/
theorem zz4t {q : ℚ} (hq : 0 ≤ q) {L : ℕ} (hL : 0 < L)
    {A E V : Series} (hA0 : coeff 0 A = 0) (hA1 : coeff 1 A = 0)
    (hAE : euler A-A = E*V) (N : ℕ) :
    prefixNorm q A N ≤
      (prefixNorm q (throughDegree E L) N +
        (L : ℚ)⁻¹ * prefixNorm q (E-throughDegree E L) N) * prefixNorm q V N := by
  let lo := throughDegree E L
  let hi := E-throughDegree E L
  have hsplit : E = lo+hi := by unfold lo hi; ring
  have hiV : (X : Series)^(L+1) ∣ hi*V :=
    dvd_mul_of_dvd_left (aboveDegree_support E L) V
  have hinv : A = eulerInverse (lo*V) + eulerInverse (hi*V) := by
    calc
      A = eulerInverse (euler A-A) := (eulerInverse_recovers hA0 hA1).symm
      _ = eulerInverse (lo*V+hi*V) := by rw [hAE, ← add_mul, ← hsplit]
      _ = _ := eulerInverse_add _ _
  have hLinv : (0 : ℚ) ≤ (L : ℚ)⁻¹ := by positivity
  rw [hinv]
  calc
    _ ≤ prefixNorm q (eulerInverse (lo*V)) N + prefixNorm q (eulerInverse (hi*V)) N :=
      zz03 hq _ _ _
    _ ≤ prefixNorm q lo N * prefixNorm q V N +
        (L : ℚ)⁻¹ * (prefixNorm q hi N * prefixNorm q V N) :=
      add_le_add ((eulerInverse_norm_le hq _ _).trans (zz1j hq _ _ _))
        ((zz5x hq hL hiV _).trans
          (mul_le_mul_of_nonneg_left (zz1j hq _ _ _) hLinv))
    _ = _ := by change _ = (prefixNorm q lo N + (L : ℚ)⁻¹ * prefixNorm q hi N) * _; ring

theorem zz5r {q a : ℚ} (hq : 0 ≤ q) {L : ℕ} (hL : 0 < L)
    {P H : Series} (hP : constantCoeff P = 0) (hPa : coeff 1 P = a)
    (hH : constantCoeff H = 0) (N : ℕ) :
    prefixNorm q (P - linearTerm a * formalExp H) N ≤
      (prefixNorm q (throughDegree (differentialDefect P H) L) N +
        (L : ℚ)⁻¹ * prefixNorm q (differentialDefect P H -
          throughDegree (differentialDefect P H) L) N) *
      prefixNorm q (formalExp (-H)) N * prefixNorm q (formalExp H) N := by
  rw [← residual_unconjugate hH a]
  have hr := zz4t hq hL (residual_zero (H := H) hP a)
    (residual_one hP hH hPa) (zz3q hH a) N
  exact (zz1j hq _ _ _).trans
    (mul_le_mul_of_nonneg_right hr (zz02 hq _ _))


end A262395Dres

namespace A262395Dres

open PowerSeries Finset A262395Euler A262395FormalExp A262395PrefixNorm A262395ExpRemainder
open scoped PowerSeries

def scalarExpTerm (x : ℚ) (k : ℕ) : ℚ := x^k / (k.factorial : ℚ)

def expMajorant (K : ℕ) (x : ℚ) : ℚ :=
  (∑ k ∈ range K, scalarExpTerm x k) + 2 * scalarExpTerm x K

private theorem scalarExpTerm_succ (x : ℚ) (k : ℕ) :
    scalarExpTerm x (k+1) = scalarExpTerm x k * (x / ((k : ℚ)+1)) := by
  simp only [scalarExpTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : (k : ℚ)+1 ≠ 0 := by positivity
  have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private theorem scalarExpTerm_tail {x : ℚ} (hx : 0 ≤ x) {K : ℕ}
    (hxK : 2*x ≤ (K : ℚ)+1) (j : ℕ) :
    scalarExpTerm x (K+j) ≤ scalarExpTerm x K * (1/2)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show K+(j+1) = K+j+1 by omega, scalarExpTerm_succ, pow_succ]
    have hKj : (K : ℚ) ≤ ((K+j : ℕ) : ℚ) := by exact_mod_cast (show K ≤ K+j by omega)
    have hp : (0 : ℚ) < ((K+j : ℕ) : ℚ)+1 := by positivity
    have hr : x / (((K+j : ℕ) : ℚ)+1) ≤ 1/2 :=
      (div_le_iff₀ hp).2 (by linarith only [hxK, hKj])
    rw [← mul_assoc]
    exact mul_le_mul ih hr (div_nonneg hx hp.le) (by unfold scalarExpTerm; positivity)

private theorem scalarExp_partial_le {x : ℚ} (hx : 0 ≤ x) {K : ℕ}
    (hxK : 2*x ≤ (K : ℚ)+1) (N : ℕ) :
    (∑ k ∈ range N, scalarExpTerm x k) ≤ expMajorant K x := by
  have hpad : (∑ k ∈ range N, scalarExpTerm x k) ≤
      ∑ k ∈ range (K+N), scalarExpTerm x k := by
    apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
    intro i _ _
    unfold scalarExpTerm
    positivity
  apply hpad.trans
  rw [sum_range_add, expMajorant]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ j ∈ range N, scalarExpTerm x K * (1/2)^j :=
      sum_le_sum fun j _ => scalarExpTerm_tail hx hxK j
    _ ≤ _ := by
      rw [← mul_sum, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (zz1n (by norm_num) (by norm_num) N)
        (by unfold scalarExpTerm; positivity)

theorem zz1m {q x : ℚ} (hq : 0 ≤ q) (hx : 0 ≤ x) {K : ℕ}
    (hxK : 2*x ≤ (K : ℚ)+1) {v : Series} (hv : constantCoeff v = 0)
    (N : ℕ) (hN : prefixNorm q v N ≤ x) : prefixNorm q (formalExp v) N ≤ expMajorant K x := by
  have heq : prefixNorm q (formalExp v) N =
      prefixNorm q (∑ k ∈ range N, expTerm v k) N := by
    apply sum_congr rfl
    intro i hi
    rw [zz0w hv N i (mem_range.mp hi)]
  rw [heq]
  calc
    _ ≤ ∑ k ∈ range N, prefixNorm q (expTerm v k) N := zz2g hq _ _ _
    _ ≤ ∑ k ∈ range N, scalarExpTerm x k := by
      refine sum_le_sum fun k _ => ?_
      have hfac : (0 : ℚ) ≤ k.factorial := by positivity
      rw [expTerm, zz0l, abs_of_nonneg (inv_nonneg.mpr hfac),
        scalarExpTerm, div_eq_mul_inv, mul_comm (x^k)]
      exact mul_le_mul_of_nonneg_left (zz1i hq hx _ _ _ hN) (inv_nonneg.mpr hfac)
    _ ≤ _ := scalarExp_partial_le hx hxK N

/-- A simple exact bound for replacing a truncated logarithm by the full one. -/
theorem zz6a {q e : ℚ} (hq : 0 ≤ q) (he : 0 ≤ e) (he' : e ≤ 1/2)
    {G : Series} (hG : constantCoeff G = 0) (N : ℕ)
    (hN : prefixNorm q G N ≤ e) : prefixNorm q (formalExp G-1) N ≤ e+e^2 := by
  have hr := zz1e hq he he' hG N hN
  rw [show formalExp G-1 = G+(formalExp G-1-G) by ring]
  exact (zz03 hq _ _ _).trans (add_le_add hN hr)


end A262395Dres

namespace A262395Dres

open PowerSeries Finset A262395Euler A262395FormalExp A262395PrefixNorm A262395ExpRemainder
open scoped PowerSeries

theorem zz6p {p : Series} (hp : constantCoeff p = 0) (q : ℚ) :
    rescale q (formalExp p) = formalExp (rescale q p) := by
  unfold formalExp
  rw [rescale_eq_subst q ((exp ℚ).subst p),
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hp) (HasSubst.smul_X' q),
    ← rescale_eq_subst]

theorem zz0d {q : ℚ} (hq : 0 ≤ q) (f : Series) (N : ℕ) :
    prefixNorm 1 (rescale q f) N = prefixNorm q f N := by
  unfold prefixNorm
  apply sum_congr rfl
  intro n _
  rw [coeff_rescale, one_pow, mul_one, abs_mul, abs_of_nonneg (pow_nonneg hq _), mul_comm]

theorem rescale_residual {P H : Series} (hH : constantCoeff H = 0) (q : ℚ) :
    rescale q (P-X*formalExp H) = rescale q P-linearTerm q*formalExp (rescale q H) := by
  simp only [map_sub, map_mul, rescale_X, zz6p hH, linearTerm]

theorem zz2x {q : ℚ} (hq : 0 ≤ q) (a : ℚ) (N : ℕ) :
    prefixNorm q (linearTerm a) N ≤ |a| * q := by
  rw [linearTerm, zz0l]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
  unfold prefixNorm
  by_cases h : 1 ∈ range N
  · rw [sum_eq_single_of_mem 1 h]
    · simp [coeff_one_X]
    · intro i _ hi
      simp [coeff_X, hi]
  · have hzero : (∑ n ∈ range N, |coeff n (X : Series)| * q^n) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      have hn' : n ≠ 1 := fun he => h (he ▸ hn)
      simp [coeff_X, hn']
    rwa [hzero]

/-- The concrete polynomial certificate needs two differential defect norms,
both exponential majorants, and a bound for the omitted logarithm. -/
theorem zz3g {q a elo ehi mNeg mPos hErr : ℚ} (hq : 0 ≤ q)
    {L : ℕ} (hL : 0 < L) {P H Gtail : Series} (hP : constantCoeff P = 0) (hPa : coeff 1 P = a)
    (hH : constantCoeff H = 0) (hG : constantCoeff Gtail = 0)
    (hErr0 : 0 ≤ hErr) (hErr1 : hErr ≤ 1/2) (N : ℕ)
    (hlo : prefixNorm q (throughDegree (differentialDefect P H) L) N ≤ elo)
    (hhi : prefixNorm q (differentialDefect P H - throughDegree (differentialDefect P H) L) N ≤ ehi)
    (hNeg : prefixNorm q (formalExp (-H)) N ≤ mNeg)
    (hPos : prefixNorm q (formalExp H) N ≤ mPos)
    (hTail : prefixNorm q Gtail N ≤ hErr) :
    prefixNorm q (P-linearTerm a*formalExp (H+Gtail)) N ≤
      (elo+(L : ℚ)⁻¹*ehi)*mNeg*mPos + |a| * q*mPos*(hErr+hErr^2) := by
  let e := elo+(L : ℚ)⁻¹*ehi
  have helo : 0 ≤ elo := (zz02 hq _ _).trans hlo
  have hehi : 0 ≤ ehi := (zz02 hq _ _).trans hhi
  have hmneg : 0 ≤ mNeg := (zz02 hq _ _).trans hNeg
  have hL' : (0 : ℚ) ≤ (L : ℚ)⁻¹ := by positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hbase : prefixNorm q (P-linearTerm a*formalExp H) N ≤ e*mNeg*mPos := by
    apply (zz5r hq hL hP hPa hH N).trans
    exact mul_le_mul (mul_le_mul (add_le_add hlo (mul_le_mul_of_nonneg_left hhi hL'))
      hNeg (zz02 hq _ _) he) hPos (zz02 hq _ _) (mul_nonneg he hmneg)
  have hchange : prefixNorm q (linearTerm a*formalExp H*(formalExp Gtail-1)) N ≤
      |a| * q*mPos*(hErr+hErr^2) := by
    have ha : 0 ≤ |a| * q := mul_nonneg (abs_nonneg a) hq
    have hm : 0 ≤ mPos := (zz02 hq _ _).trans hPos
    exact zz00 hq (mul_nonneg ha hm)
      (zz00 hq ha (zz2x hq a N) hPos)
      (zz6a hq hErr0 hErr1 hG N hTail)
  rw [zz1v hH hG, show P-linearTerm a*(formalExp H*formalExp Gtail) =
    (P-linearTerm a*formalExp H)-linearTerm a*formalExp H*(formalExp Gtail-1) by ring]
  exact (zz2h hq _ _ _).trans (add_le_add hbase hchange)


end A262395Dres

namespace A262395Dres

open PowerSeries Finset A262395Euler A262395PrefixNorm
open scoped PowerSeries

/-- A finite coefficientwise enclosure plus an explicit truncation tail
certifies the whole rounded logarithm, uniformly in the prefix length. -/
theorem zz2q {q e b : ℚ} (hq : 0 ≤ q)
    {F P : Series} {L : ℕ} (N : ℕ)
    (hCoeffs : ∀ n ≤ L, |coeff n F - coeff n P| * q^n ≤ e)
    (hP : ∀ n > L, coeff n P = 0)
    (hTail : prefixNorm q (F-throughDegree F L) N ≤ b) :
    prefixNorm q (F-P) N ≤ ((L : ℚ)+1)*e + b := by
  have he : 0 ≤ e := (mul_nonneg (abs_nonneg _) (pow_nonneg hq 0)).trans (hCoeffs 0 L.zero_le)
  have hcap : (range N).filter (fun n => n ≤ L) ⊆ range (L+1) := by
    intro n hn
    rw [mem_filter] at hn
    exact mem_range.mpr (by omega)
  have hlow : prefixNorm q (throughDegree F L-P) N ≤ ((L : ℚ)+1)*e := by
    unfold prefixNorm
    calc
      _ ≤ ∑ n ∈ range N, if n ≤ L then e else 0 := by
        refine sum_le_sum fun n _ => ?_
        rw [map_sub, zz0g]
        by_cases hn : n ≤ L
        · simpa only [if_pos hn] using hCoeffs n hn
        · simp [hn, hP n (by omega)]
      _ = ∑ _n ∈ (range N).filter (fun n => n ≤ L), e := by rw [sum_filter]
      _ ≤ ∑ _n ∈ range (L+1), e := sum_le_sum_of_subset_of_nonneg hcap (fun _ _ _ => he)
      _ = _ := by simp
  rw [show F-P = (throughDegree F L-P)+(F-throughDegree F L) by ring]
  exact (zz03 hq _ _ _).trans (add_le_add hlow hTail)


end A262395Dres

namespace A262395PrefixNorm

open Finset PowerSeries A262395HigherSignedLog
open scoped PowerSeries

private theorem zz5w (n : ℕ) :
    |coeff n higherSignedLog| ≤ (127/80 : ℚ)^n / 9 := by
  let m := n / 3
  have hsub : higherIndices n ⊆ Ico 1 (m + 1) := by
    intro d hd
    obtain ⟨hIcc, _, hquot⟩ := mem_filter.mp hd
    have hpos := (mem_Icc.mp hIcc).1
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hquot
    exact mem_Ico.mpr ⟨hpos, by dsimp [m]; omega⟩
  have hpow : (4 : ℚ)^m ≤ (127/80 : ℚ)^n := by
    calc
      _ ≤ ((127/80 : ℚ)^3)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ = (127/80 : ℚ)^(3*m) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [m]; omega)
  calc
    _ ≤ ∑ d ∈ Ico 1 (m + 1), (4 : ℚ)^(d-1)/3 :=
      (zz5v n).trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    _ = (∑ k ∈ range m, (4 : ℚ)^k)/3 := by
      rw [sum_Ico_eq_sum_range, ← sum_div, show m+1-1 = m by omega]
      exact congrArg (fun x : ℚ => x/3) (sum_congr rfl fun k _ => by rw [show 1+k-1=k by omega])
    _ ≤ _ := by
      have hg := geom_sum_mul (4 : ℚ) m
      norm_num at hg
      linarith

noncomputable def keepFrom (f : ℚ⟦X⟧) (L : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if L ≤ n then coeff n f else 0

theorem higherLog_tail_norm (L N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (keepFrom higherSignedLog L) N ≤
      (187071/200000 : ℚ)^L / (9*(1-187071/200000)) := by
  let r : ℚ := 187071/200000
  have hsum : (∑ k ∈ range (N - L), r^k) ≤ 1/(1-r) := by
    apply (le_div_iff₀ (by norm_num [r])).2
    rw [geom_sum_mul_neg]
    linarith only [pow_nonneg (by norm_num [r] : 0 ≤ r) (N-L)]
  calc
    _ ≤ ∑ n ∈ range N, if L ≤ n then r^n/9 else 0 := by
      unfold prefixNorm
      apply sum_le_sum
      intro n _
      rw [keepFrom, coeff_mk]
      by_cases hn : L ≤ n
      · rw [if_pos hn, if_pos hn]
        calc
          _ ≤ ((127/80 : ℚ)^n/9)*(1473/2500 : ℚ)^n :=
            mul_le_mul_of_nonneg_right (zz5w n) (by positivity)
          _ = ((127/80 : ℚ)^n*(1473/2500 : ℚ)^n)/9 := by ring
          _ = _ := by rw [← mul_pow]; norm_num [r]
      · simp [hn]
    _ = ∑ n ∈ Ico L N, r^n/9 := by
      rw [← sum_filter]
      congr 1
      ext n
      simp [and_comm]
    _ = (r^L/9) * ∑ k ∈ range (N-L), r^k := by
      rw [sum_Ico_eq_sum_range, mul_sum]
      exact sum_congr rfl fun k _ => by rw [pow_add]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ r^L/9)
      simpa only [div_mul_div_comm, mul_one] using h

end A262395PrefixNorm

namespace A262395Cutoff58

open Finset PowerSeries A262395Euler A262395PrefixNorm A262395Dres
open A262395ForestLog A262395PlantedSeries A262395HigherSignedLog
open A262395RoundedRootBridge A262395RoundedLogInt A262395RoundedLogData A262395FixedPointData
open scoped PowerSeries

def logNumerator28 (n : ℕ) : ℤ :=
  (if n = 1 then -2 else 0) +
    (if n % 2 = 0 ∧ n/2 ≤ 28 then ((n/2 : ℕ) : ℤ)*entry t (n/2) else 0) +
    higherWeight t b n

def rounding28 (g : List ℤ) (n : ℕ) : Bool :=
  if n = 0 then entry g n == 0 else
    let divisor := n*2500^n
    decide ((entry g n * (divisor : ℤ) - 1000000000000*logNumerator28 n*
      ((1473^n : ℕ) : ℤ)).natAbs ≤ divisor)

private theorem higherNumerator58 {n : ℕ} (hN : n ≤ 239) :
    (higherWeight t b n : ℚ) = ∑ d ∈ Icc 1 n, higherTerm n d := by
  let f (d : ℕ) : ℤ :=
    if n % d = 0 ∧ 3 ≤ n/d then (d : ℤ)*signedWeightPart t b n d else 0
  have hr : (∑ d ∈ range (n/3+1), f d) = ∑ d ∈ range (n+1), f d := by
    apply sum_subset (range_mono (Nat.succ_le_succ (Nat.div_le_self n 3)))
    intro d _ hd
    unfold f
    apply if_neg
    intro hh
    have hlarge : n / 3 + 1 ≤ d := Nat.le_of_not_gt (fun hlt => hd (mem_range.mpr hlt))
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hh.2
    omega
  rw [higherWeight, zz1w]
  change ((∑ d ∈ range (n/3+1), f d : ℤ) : ℚ) = _
  rw [hr, zz25 _ _ (by simp [f])]
  dsimp only [f]
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro d hd
  unfold higherTerm
  by_cases h : n % d = 0 ∧ 3 ≤ n/d
  · have hpos := (mem_Icc.mp hd).1
    have hm := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp h.2
    have hD : d ≤ 79 := by omega
    have hb : signed d = if d = 1 then -1 else (entry b d : ℚ) := by
      by_cases h1 : d = 1
      · simp [h1, A262395TreeGrowth.signed_one]
      · have he := (zz1a d hD).2
        simpa [shiftedSeries, signedSeries, coeff_C_mul, coeff_X, h1] using he
    rw [if_pos h, if_pos h, signedTerm, (zz1a d hD).1, hb]
    simp only [signedWeightPart, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_neg, Int.cast_one]
  · simp only [if_neg h, Int.cast_zero]

private theorem evenNumerator58 (n : ℕ) :
    (n : ℚ) * coeff n (C (1/2)*evenTrunc28) =
      ((if n % 2 = 0 ∧ n/2 ≤ 28 then ((n/2 : ℕ) : ℤ)*entry t (n/2) else 0) : ℤ) := by
  rw [coeff_C_mul, evenTrunc28]
  by_cases h : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h
    have hd : (2*k)/2 = k := by omega
    have hm : (2*k) % 2 = 0 := by omega
    rw [coeff_expand_mul, ordinaryTrunc28, coeff_mk, hd]
    by_cases hk : k ≤ 28
    · rw [if_pos hk, (zz1a k (by omega)).1, if_pos ⟨hm,hk⟩]
      push_cast
      ring
    · rw [if_neg hk, if_neg (fun h => hk h.2), mul_zero, mul_zero, Int.cast_zero]
  · have hm : n % 2 ≠ 0 := fun he => h (Nat.dvd_of_mod_eq_zero he)
    rw [coeff_expand_of_not_dvd _ _ _ h, mul_zero, mul_zero, if_neg (fun he => hm he.1), Int.cast_zero]

theorem zz7r {n : ℕ} (hn : 0 < n) (hN : n ≤ 239) :
    (n : ℚ) * coeff n baseLog58 = (logNumerator28 n : ℚ) := by
  have hHigh : (n : ℚ)*coeff n higherSignedLog = (higherWeight t b n : ℚ) := by
    rw [zz40 hn, higherNumerator58 hN]
    field_simp
  have hX : (n : ℚ) * coeff n (-C 2 * (X : A262395Euler.Series)) =
      ((if n = 1 then -2 else 0 : ℤ) : ℚ) := by
    by_cases hx : n = 1
    · subst n
      norm_num [neg_mul, coeff_C_mul, coeff_X]
    · simp [neg_mul, coeff_C_mul, coeff_X, hx]
  simp only [baseLog58, map_add, logNumerator28, Int.cast_add, mul_add, hX, hHigh, evenNumerator58]

theorem rounding28_sound {n : ℕ} {g : List ℤ} (hn : 0 < n) (hN : n ≤ 239)
    (h : rounding28 g n = true) :
    |coeff n (rescale (1473/2500 : ℚ) baseLog58) -
      coeff n (values 1000000000000 g)| ≤ (1 : ℚ)/1000000000000 := by
  rw [rounding28, if_neg hn.ne', decide_eq_true_eq] at h
  let s : ℚ := 1000000000000
  let v : ℚ := 2500
  let u : ℚ := 1473
  have hi : |entry g n * ((n*2500^n : ℕ) : ℤ) -
      1000000000000*logNumerator28 n*((1473^n : ℕ) : ℤ)| ≤ ((n*2500^n : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  have ha : |(entry g n : ℚ)*((n : ℚ)*v^n)-s*(logNumerator28 n : ℚ)*u^n| ≤ (n : ℚ)*v^n := by
    dsimp [s,v,u]
    exact_mod_cast hi
  rw [coeff_rescale, zz01, ← abs_sub_comm]
  change |(entry g n : ℚ)/s-(u/v)^n*coeff n baseLog58| ≤ 1/s
  have hc : coeff n baseLog58 = (logNumerator28 n : ℚ)/(n : ℚ) := by
    apply (eq_div_iff (by positivity : (n : ℚ) ≠ 0)).2
    rw [mul_comm, zz7r hn hN]
  rw [hc]
  have hp : 0 < s*((n : ℚ)*v^n) := by dsimp [s,v]; positivity
  apply (le_of_mul_le_mul_right _ hp)
  have he : ((entry g n : ℚ)/s-(u/v)^n*((logNumerator28 n : ℚ)/(n : ℚ))) *
      (s*((n : ℚ)*v^n)) = (entry g n : ℚ)*((n : ℚ)*v^n)-s*(logNumerator28 n : ℚ)*u^n := by
    rw [div_pow]
    have hs : s ≠ 0 := by norm_num [s]
    have hv : v^n ≠ 0 := by dsimp [v]; positivity
    have hnn : (n : ℚ) ≠ 0 := by positivity
    field_simp [hs,hv,hnn]
  have he' : (1/s)*(s*((n : ℚ)*v^n)) = (n : ℚ)*v^n := by
    have hs : s ≠ 0 := by norm_num [s]
    field_simp [hs]
  have habs : |(entry g n : ℚ)/s-(u/v)^n*((logNumerator28 n : ℚ)/(n : ℚ))| *
      (s*((n : ℚ)*v^n)) = |(entry g n : ℚ)*((n : ℚ)*v^n)-s*(logNumerator28 n : ℚ)*u^n| := by
    rw [← he, abs_mul, abs_of_pos hp]
  rw [habs, he']
  exact ha

private theorem log58_tail_identity :
    baseLog58-throughDegree baseLog58 239 = keepFrom higherSignedLog 240 := by
  ext n
  rw [zz3p, keepFrom, coeff_mk]
  by_cases hn : n ≤ 239
  · rw [if_pos hn, if_neg (by omega)]
  · rw [if_neg hn, if_pos (by omega)]
    have hx : coeff n (X : A262395Euler.Series) = 0 := by rw [coeff_X, if_neg (by omega)]
    have he : coeff n evenTrunc28 = 0 := by
      unfold evenTrunc28
      by_cases hd : 2 ∣ n
      · obtain ⟨k,rfl⟩ := hd
        rw [coeff_expand_mul, ordinaryTrunc28, coeff_mk, if_neg (by omega)]
      · exact coeff_expand_of_not_dvd _ _ _ hd
    simp [baseLog58, neg_mul, coeff_C_mul, hx, he]

theorem rounding_norm58 {g : List ℤ} (hZero : ∀ n, 239 < n → entry g n = 0)
    (hRound : ∀ n ≤ 239, rounding28 g n = true) (N : ℕ) :
    prefixNorm 1 (rescale (1473/2500 : ℚ) baseLog58-values 1000000000000 g) N ≤
      200/1000000000 := by
  let q : ℚ := 1473/2500
  have hcf (n : ℕ) (hn : n ≤ 239) :
      |coeff n (rescale q baseLog58)-coeff n (values 1000000000000 g)| * (1 : ℚ)^n ≤
      1/1000000000000 := by
    rw [one_pow, mul_one]
    by_cases h0 : n = 0
    · subst n
      have hz : entry g 0 = 0 := by simpa [rounding28] using hRound 0 (by decide)
      rw [coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply baseLog58,
        zz1l, zz01]
      change |0-(entry g 0 : ℚ)/1000000000000| ≤ _
      norm_num [hz]
    · exact rounding28_sound (Nat.pos_of_ne_zero h0) hn (hRound n hn)
  have hs (n : ℕ) (hn : 239 < n) : coeff n (values 1000000000000 g) = 0 := by
    rw [zz01, List.getD_eq_getElem?_getD,
      show g[n]?.getD 0 = 0 from hZero n hn, Int.cast_zero, zero_div]
  have ht : prefixNorm 1 (rescale q baseLog58-throughDegree (rescale q baseLog58) 239) N ≤
      (187071/200000 : ℚ)^240 / (9*(1-187071/200000)) := by
    have he : throughDegree (rescale q baseLog58) 239 = rescale q (throughDegree baseLog58 239) := by
      ext n
      rw [zz0g, coeff_rescale, coeff_rescale, zz0g]
      split <;> simp
    rw [he, ← map_sub, zz0d (by norm_num [q]), log58_tail_identity]
    exact higherLog_tail_norm 240 N
  exact (zz2q (by norm_num) N hcf hs ht).trans (by decide +kernel)


end A262395Cutoff58

namespace A262395Cutoff58MajorantKernelPilot

open A262395NewtonIntKernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def denominator : Nat := 1000000000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def gHead : List Int := [
  0, -1178400000000, 173578320000, -68181564096, 90388299522, -14201809621, 34865442619, -3521608936, 34495744249, -950872164,
  22186053616, -270083116, 18817473898, -79336355, 14541027834, 95479427, 12380820306, -7311688, 10493204193, -2271111,
  9201176181, -713343, 8128650210, -226108, 7319288077, 288861, 6640822186, 394620, 6092618014, -7503,
  5628865288, -2437, 5239107364, 34168, 4904244724, 1040, 4616226647, -85, 4365201269, 2166,
  4145632059, -9, 3952001864, -3, 3780535578, 374, 3627846303, 0, 3491364777, 0,
  3368868684, 30, 3258576611, 0, 3158964597, 0, 3068769054, 3, 0, 0,
  363, 0, 0, 0, 117, 0, 0, 0, 38, 0,
  0, 0, 12, 0, 0, 0, 4, 0, 0, 0,
  1
]

def g : List Int := gHead ++ List.replicate 240 0

theorem g_tail_zero (n : ℕ) (hn : 239 < n) : A262395RoundedLogInt.entry g n = 0 := by
  have hlen : gHead.length = 81 := by decide
  rw [A262395RoundedLogInt.entry, g, List.getElem?_append_right (by omega), List.getElem?_replicate]
  split <;> rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def p : List Int := [
  0, 589200000000, -347156640000, 0, 0, 71009048104, -1, -1, -14524523895, 17115698957,
  5042284913, 11883657082, -3500925378, 6188235694, -607684746, 8235100594, 632885382, 5842038393, -805604666, 5005529375,
  254246371, 5093266708, 114742310, 4071971596, -42897676, 3937532212, 263804908, 3642040794, 118539120, 3269360350,
  171144682, 3146763824, 219765090, 2916887150, 175884668, 2747875724, 212453267, 2628998560, 209799238, 2483809155,
  203664436, 2381548571, 216080131, 2284846143, 210268387, 2192240743, 211787539, 2118244574, 213687120, 2046165674,
  210969693, 1982359459, 211969791, 1926218507, 211182428, 1873284677, 210096781, 1826482757, 210014105, 23774399,
  209025747, 639197608, 568402991, 416377443, 184025694, 264312404, 314633432, 391440365, 281872217, 245735782,
  191255849, 251927334, 237260180, 247604899, 185740092, 191995414, 170370190, 198368084, 171350442, 174700340,
  142828270, 155176592, 138834002, 150398580, 128089476, 132374771, 114385251, 123100515, 109208141, 114286144,
  98937076, 102804889, 91137649, 95684615, 84936573, 87242681, 77194095, 79400180, 71358243, 72958856,
  65442657, 65982764, 59568153, 59882521, 54537265, 54122025, 49394199, 48418489, 44615007, 43249374,
  40146941, 38203538, 35738256, 33382864, 31618704, 28838388, 27639613, 27040872, 26887271, 25316629,
  23472627, 21730956, 21273323, 20895039, 20303888, 18881137, 17715998, 16880167, 16622632, 16069937,
  15331999, 14335048, 13705829, 13221909, 12891587, 12295694, 11690135, 11066181, 10682197, 10293887,
  9926595, 9426840, 8996896, 8591196, 8295880, 7955477, 7624055, 7251472, 6946636, 6653841,
  6402148, 6118764, 5851904, 5582128, 5353508, 5127160, 4915675, 4693673, 4488281, 4290377,
  4111902, 3935166, 3765393, 3598024, 3442169, 3294849, 3155632, 3020682, 2890482, 2767203,
  2650844, 2541741, 2436919, 2337455, 2242531, 2151356, 2061467, 1974710, 1893256, 1818545,
  1747064, 1676053, 1605151, 1538161, 1476750, 1419724, 1363302, 1306779, 1251853, 1201241,
  1154395, 1109313, 1064137, 1019894, 978104, 939541, 902796, 866720, 831072, 797046,
  765156, 735141, 705952, 677371, 649709, 623607, 598929, 575276, 552197, 529873,
  508545, 488375, 469080, 450447, 432385, 415083, 398602, 382898, 367778, 353187,
  339148, 325745, 312944, 300671, 288843, 277465, 266559, 256132, 246135, 236522,
  227266, 218377, 209854, 201680, 193827, 186282, 179037, 172080, 165391, 158961,
  152789, 146871, 141189, 135721, 130456, 125399, 120552, 115904, 111433, 107125,
  102981, 99006, 95198, 91539, 88013, 84618, 81358, 78234, 75236, 72349,
  69568, 66895, 64332, 61872, 59506, 57228, 55036, 52932, 50913, 48972,
  47104, 45307, 43580, 41921, 40327, 38794, 37319, 35901, 34538, 33229,
  31970, 30758, 29592, 28471, 27394, 26359, 25363, 24404, 23482, 22596,
  21744, 20924, 20135, 19376, 18647, 17945, 17270, 16621, 15996, 15395,
  14817, 14261, 13725, 13210, 12715, 12239, 11780, 11339, 10915, 10507,
  10114, 9735, 9371, 9021, 8685, 8361, 8049, 7749, 7460, 7182,
  6915
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def j : List Int := [
  1000000000000, 589200000000, 0, -204544692288, -120517732697, 71009048103, 125515593427, 49302525096, -43573571685, -42789247393,
  10084569826, 47534628329, 29757865697, -2062745237, -15192118636, 1432191407, 17087905342, 18644803383, 5419522285, -1639742387,
  76273909, 8358949480, 9938449383, 7155853020, 1954908316, 2366852234, 4235770757, 6821540526, 5299917317, 4020229680,
  2541915181, 3919858583, 4271133204, 4860351024, 3508485073, 3469389161, 3016986588, 3943769619, 3562399378, 3785313768,
  2965870919, 3353258223, 3018183877, 3557417633, 3030443839, 3293744672, 2773656706, 3202361715, 2829816755, 3202946739,
  2727604832, 3043456185, 2640175199, 3017435808, 2634601128, 2956592743, 2551836896, 2877146863, 2516683690, 1088625892,
  410424050, 1074584247, 2211854045, 2343805635, 1439660525, 548904457, 646487819, 1348126174, 1739032057, 1360997003,
  768534045, 586803498, 910484786, 1210406041, 1145437389, 810925251, 617447618, 694042949, 879996298, 901619348,
  758820641, 604581974, 595680461, 670254790, 713924450, 652603566, 565138592, 521839598, 546569334, 567575481,
  550789455, 497471515, 462512679, 455235383, 465149915, 455035059, 429422565, 399298187, 387237407, 382750571,
  377816558, 360187654, 341241758, 325360008, 318212321, 310048694, 299300213, 283994318, 271242831, 260915466,
  253039942, 243134155, 231927355, 220309004, 210470268, 201810730, 192929592, 186039078, 182526212, 179319463,
  171729736, 160403431, 151238153, 148386766, 148555087, 145118138, 136121050, 126635071, 122112638, 122018771,
  120863143, 115244509, 107430424, 102133755, 100654441, 99967346, 96709413, 91141022, 86179780, 83742840,
  82668163, 80626124, 76865674, 72837032, 70094223, 68597923, 66996853, 64439354, 61366452, 58816428,
  57100520, 55647618, 53768545, 51483152, 49309789, 47624384, 46236922, 44751859, 43014295, 41257166,
  39731954, 38451844, 37203240, 35850508, 34446197, 33148981, 32007859, 30946361, 29859738, 28746573,
  27675985, 26703298, 25804701, 24925395, 24041988, 23179453, 22359357, 21577255, 20818501, 20088386,
  19397137, 18736541, 18081792, 17427857, 16799960, 16223790, 15688024, 15155737, 14608579, 14070242,
  13575740, 13127983, 12694197
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def pDerivative : List Int := productCoefficients p (derivative p g)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def pJ : List Int := productCoefficients p j

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def pSquare : List Int := productCoefficients p p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def jMinus : List Int := 0 :: j.drop 1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem derivativeProduct : checkFull p (derivative p g) pDerivative = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem inverseProduct : checkFull p j pJ = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rootSquare : checkFull p p pSquare = true := by
  decide +kernel

private def penalty (scale : Int) (sq pc : Option Int) : Nat :=
  (max 0 (sq.getD 0 - 2 * scale * pc.getD 0)).natAbs

def basePenalty (n : Nat) : Nat := penalty denominator pSquare[n]? p[n]?

-- R_HI / Q = 38777 / 39280. Squared and cleared of denominators.
def baseCriterion (n val : Nat) : Bool :=
  let threshold := if n = 58 then (83, 1000) else if n < 116 then (3, 1000) else (1, 10000)
  if val = 0 then true else
    decide (val^2 * 38777^(2*n) * n^3 * threshold.2^2 <
      32 * denominator^4 * 39280^(2*n) * threshold.1^2)

def baseOK (n : Nat) : Bool := baseCriterion n (basePenalty n)

private def penalties (sq pc : List Int) : List Nat := sq.zipWithAll (penalty denominator) pc

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem baseScanChecked :
    ((penalties pSquare p).zipIdx).all (fun (v, n) => decide (n < 58) || baseCriterion n v) = true := by
  decide +kernel

theorem baseScan_sound (n : Nat) (hn : 58 ≤ n) : baseOK n = true := by
  have h (v : Nat) (hv : (penalties pSquare p)[n]? = some v) : baseCriterion n v = true := by
    have hz : ((penalties pSquare p).zipIdx)[n]? = some (v, n) := by
      simp [List.getElem?_zipIdx, hv]
    have hc := List.all_eq_true.mp baseScanChecked _ (List.mem_of_getElem? hz)
    simpa [Nat.not_lt_of_ge hn] using hc
  have hg := @List.getElem?_zipWithAll _ _ _ pSquare p (penalty denominator) n
  change (penalties pSquare p)[n]? = _ at hg
  cases hs : pSquare[n]? <;> cases hp : p[n]?
  · simp [baseOK, basePenalty, hs, hp, penalty, baseCriterion]
  all_goals exact h _ (by simpa only [basePenalty, hs, hp] using hg)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def residualData := differentialNumerators denominator p pDerivative

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem headBound : norm (residualData.take 321)*100000000000 ≤ 2672*denominator^2 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem tailBound : norm (residualData.drop 321)*1000000000 ≤ 34891*denominator^2 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem logBound : norm (p.zipWith (· + ·) g)*20 ≤ 29*denominator := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem inverseDefectBound : norm (inverseNumerators denominator j pJ)*1000000000 ≤
    204627*denominator^2 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem inverseBound : norm j*1000000 ≤ 2581694*denominator := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem polynomialBound : norm p ≤ 2*denominator := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem nonneg_after_drop (xs : List Int) (start : Nat)
    (h : (xs.drop start).all (fun x => decide (0 ≤ x)) = true) (i : Nat) :
    0 ≤ (getElem? xs (start + i)).getD 0 := by
  rw [← List.getElem?_drop]
  cases hi : getElem? (xs.drop start) i with
  | none => exact Int.le_refl 0
  | some x =>
    exact of_decide_eq_true (List.all_eq_true.mp h x (List.mem_of_getElem? hi))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem dropped_p_nonnegative : (p.drop 25).all (fun x => decide (0 ≤ x)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem lateNonnegative : ∀ i : Fin 296, 0 ≤ p[25+i.val]?.getD 0 := by
  intro i
  exact nonneg_after_drop p 25 dropped_p_nonnegative i.val

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def negativeList (xs : List Int) : List Int := xs.map fun x => max 0 (-x)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem negativeInverseBound : norm (negativeList jMinus)*100000 ≤ 43032*denominator := by
  decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem positiveInverseBound :
    norm (negativeList (jMinus.map fun x => -x))*1000000 ≤ 1151374*denominator := by
  decide +kernel

end A262395Cutoff58MajorantKernelPilot

namespace A262395Cutoff58

open A262395Cutoff58MajorantKernelPilot

private def roundBlock (start length : Nat) : Bool :=
  (List.range length).all fun i => rounding28 g (start + i)

private theorem zz47 {start length n : Nat} (hc : roundBlock start length = true)
    (hl : start ≤ n) (hu : n < start + length) : rounding28 g n = true := by
  have hm : n - start ∈ List.range length := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (show (List.range length).all _ = true from hc) (n - start) hm
  rwa [Nat.add_sub_of_le hl] at h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem round0 : roundBlock 0 81 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem round1 : roundBlock 81 80 = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem round2 : roundBlock 161 79 = true := by decide +kernel

theorem rounding_checked58 (n : ℕ) (hn : n ≤ 239) : rounding28 g n = true := by
  rcases (show n < 81 ∨ (81 ≤ n ∧ n < 161) ∨ (161 ≤ n ∧ n < 240) by omega)
    with h | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact zz47 round0 (Nat.zero_le n) h
  · exact zz47 round1 lo hi
  · exact zz47 round2 lo hi

theorem base_checked58 (n : ℕ) (hlo : 58 ≤ n) (_hhi : n ≤ 640) : baseOK n = true :=
  baseScan_sound n hlo


end A262395Cutoff58

namespace A262395FixedPointData

open Finset PowerSeries A262395Euler A262395Dres
open scoped PowerSeries

private theorem getD_pad (xs : List ℤ) (n i : ℕ) :
    (A262395NewtonIntKernel.pad n xs).getD i 0 = xs.getD i 0 := by
  unfold A262395NewtonIntKernel.pad
  by_cases hi : i < xs.length
  · exact List.getD_append _ _ _ _ hi
  · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hi), List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    simp [List.getD_eq_getElem?_getD]

private theorem zz61 (f : ℤ → ℤ → ℤ) (hf : f 0 0 = 0)
    (xs ys : List ℤ) (h : ys.length ≤ xs.length) (i : ℕ) :
    (xs.zipWith f (A262395NewtonIntKernel.pad xs.length ys)).getD i 0 =
      f (xs.getD i 0) (ys.getD i 0) := by
  let zs := A262395NewtonIntKernel.pad xs.length ys
  have hl : zs.length = xs.length := by simp [zs, A262395NewtonIntKernel.pad, Nat.add_sub_of_le h]
  have he := getD_pad ys xs.length i
  change zs.getD i 0 = ys.getD i 0 at he
  rw [← he]
  change (xs.zipWith f zs).getD i 0 = _
  by_cases hi : i < xs.length
  · have hz : i < zs.length := by rwa [hl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      getElem?_pos xs i hi, getElem?_pos zs i hz, Option.getD_some]
  · have hz : ¬ i < zs.length := fun hzi => hi (hl ▸ hzi)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      getElem?_neg xs i hi, getElem?_neg zs i hz, Option.getD_none, hf]

private theorem zz57 (f : ℤ → ℕ → ℤ) (xs : List ℤ) (i : ℕ)
    (hz : xs.length ≤ i → f 0 i = 0) :
    (xs.zipIdx.map fun (a,j) => f a j).getD i 0 = f (xs.getD i 0) i := by
  by_cases hi : i < xs.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      getElem?_pos xs i hi, Option.map_some, Option.getD_some, Nat.zero_add]
  · have hl := Nat.le_of_not_gt hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      getElem?_neg xs i hi, Option.map_none, Option.getD_none, hz hl]

theorem values_add_zip (s : ℚ) (p g : List ℤ) (h : g.length ≤ p.length) :
    values s (p.zipWith (·+·) (A262395NewtonIntKernel.pad p.length g)) = values s p+values s g := by
  ext n
  rw [map_add, zz01, zz01, zz01, zz61 _ (by simp) _ _ h, Int.cast_add, add_div]

theorem derivative_values (s : ℚ) (p g : List ℤ) (h : g.length ≤ p.length) :
    values s (A262395NewtonIntKernel.derivative p g) = euler (values s p+values s g) := by
  ext n
  unfold A262395NewtonIntKernel.derivative
  rw [zz01, zz57 (fun x i => x * (i : ℤ)) _ _ (by simp),
    zz61 _ (by simp) _ _ h,
    euler_coeff, map_add, zz01, zz01, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  ring

theorem differential_values {s : ℕ} (hs : 0 < s) {p g der product : List ℤ} (hg : g.length ≤ p.length)
    (hp : p.length ≤ product.length) (hd : der = A262395NewtonIntKernel.derivative p g)
    (hproduct : A262395NewtonIntKernel.checkFull p der product = true) :
    differentialDefect (values s p) (values s p+values s g) =
      -values ((s : ℚ)^2) (A262395NewtonIntKernel.differentialNumerators s p product) := by
  have he : values s p * euler (values s p+values s g) = values ((s : ℚ)^2) product := by
    rw [← derivative_values s p g hg, ← hd, pow_two, values_mul hproduct]
  ext n
  rw [differentialDefect, he, map_sub, map_sub, map_neg, euler_coeff, zz01,
    zz01, zz01, A262395NewtonIntKernel.differentialNumerators,
    zz61 _ (by simp) _ _ (by simpa using hp),
    zz57 (fun x i => ((i : ℤ)-1)*x*s) _ _ (by simp)]
  push_cast
  field_simp
  ring

theorem inverse_values {s : ℕ} (hs : 0 < s) {p j product : List ℤ}
    (hj : 0 < j.length) (hjp : j.length ≤ product.length)
    (hproduct : A262395NewtonIntKernel.checkFull p j product = true) :
    1-values s j*(1-values s p) =
      values ((s : ℚ)^2) (A262395NewtonIntKernel.inverseNumerators s j product) := by
  have he : values s j * values s p = values ((s : ℚ)^2) product := by
    rw [mul_comm, pow_two, values_mul hproduct]
  rw [show (1 : Series)-values s j*(1-values s p) =
    1-values s j+values s j*values s p by ring, he]
  ext n
  rw [map_add, map_sub, coeff_one, zz01, zz01, zz01,
    A262395NewtonIntKernel.inverseNumerators, zz61 _ (by simp) _ _ (by simpa using hjp),
    zz57 (fun x i => (x-if i=0 then (s : ℤ) else 0)*s) _ _
      (fun hi => by
        have hn : n ≠ 0 := by omega
        simp [hn])]
  split_ifs <;> push_cast <;> field_simp <;> ring


end A262395FixedPointData

namespace A262395FixedPointData

open Finset PowerSeries A262395Euler A262395Dres A262395PrefixNorm
open scoped PowerSeries

theorem throughDegree_values (s : ℚ) (xs : List ℤ) (L : ℕ) :
    throughDegree (values s xs) L = values s (xs.take (L+1)) := by
  ext n
  simp only [zz0g, zz01, List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases hn : n ≤ L
  · simp [hn, Nat.lt_succ_of_le hn]
  · have hn' : ¬n < L+1 := by omega
    simp [hn, hn']

theorem zz6k (p : Series) (L : ℕ) :
    throughDegree (-p) L = -(throughDegree p L) := by
  ext n
  rw [map_neg, zz0g, zz0g, map_neg]
  split <;> simp

theorem aboveDegree_values (s : ℚ) (xs : List ℤ) (L : ℕ) :
    values s xs-throughDegree (values s xs) L = X^(L+1)*values s (xs.drop (L+1)) := by
  ext n
  rw [zz3p, coeff_X_pow_mul']
  by_cases hn : n ≤ L
  · rw [if_pos hn, if_neg (by omega)]
  · have hm : L+1 ≤ n := by omega
    rw [if_neg hn, if_pos hm, zz01, zz01]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_of_le hm]

theorem prefixNorm_Xpow_le (k N : ℕ) : prefixNorm (1 : ℚ) ((X : Series)^k) N ≤ 1 := by
  simp only [prefixNorm, coeff_X_pow, one_pow, mul_one, apply_ite abs, abs_zero, abs_one, sum_ite_eq']
  split <;> norm_num

theorem smallDegree_norm (s : ℚ) (hs : 0 < s) (xs : List ℤ) (L N : ℕ) :
    prefixNorm (1 : ℚ) (throughDegree (-values s xs) L) N ≤
      (A262395NewtonIntKernel.norm (xs.take (L+1)) : ℚ)/s := by
  rw [zz6k, throughDegree_values, zz1b]
  exact zz09 s hs _ N

theorem largeDegree_norm (s : ℚ) (hs : 0 < s) (xs : List ℤ) (L N : ℕ) :
    prefixNorm (1 : ℚ) ((-values s xs)-throughDegree (-values s xs) L) N ≤
      (A262395NewtonIntKernel.norm (xs.drop (L+1)) : ℚ)/s := by
  rw [zz6k,
    show -values s xs - -throughDegree (values s xs) L =
      -(values s xs-throughDegree (values s xs) L) by ring,
    zz1b, aboveDegree_values]
  simpa only [one_mul] using zz00 (by norm_num : (0 : ℚ) ≤ 1)
    (by norm_num : (0 : ℚ) ≤ 1) (prefixNorm_Xpow_le (L+1) N) (zz09 s hs _ N)


end A262395FixedPointData

namespace A262395FixedPointData

open PowerSeries A262395Euler A262395FormalExp A262395PrefixNorm A262395Dres
open scoped PowerSeries

noncomputable def unscale (q : ℚ) (p : Series) : Series := rescale q⁻¹ p

theorem zz39 {q : ℚ} (hq : q ≠ 0) (p : Series) :
    rescale q (unscale q p) = p := by
  ext n
  rw [unscale, coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]

theorem zz14 (q : ℚ) (p : Series) :
    constantCoeff (unscale q p) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff,
    unscale, coeff_rescale, pow_zero, one_mul]

theorem zz5h {q : ℚ} (hq : 0 < q) (p : Series) (N : ℕ) :
    prefixNorm q (unscale q p) N = prefixNorm 1 p N := by
  rw [← zz0d hq.le, zz39 hq.ne']

theorem zz5s {q : ℚ} (hq : 0 < q) (p j : Series) (N : ℕ) :
    prefixNorm q (1-unscale q j*(1-unscale q p)) N = prefixNorm 1 (1-j*(1-p)) N := by
  rw [← zz0d hq.le]
  simp only [map_sub, map_one, map_mul, zz39 hq.ne']

/-- The finite polynomial defect is in the rescaled coordinate, but the
Newton fixed point itself uses the actual formal series. -/
theorem zz4p {q : ℚ} (hq : 0 < q) {G p : Series}
    (hG : constantCoeff G = 0) (hP : constantCoeff p = 0) (N : ℕ) :
    prefixNorm q (unscale q p-X*formalExp (unscale q p+G)) N =
      prefixNorm 1 (p-linearTerm q*formalExp (p+rescale q G)) N := by
  rw [← zz0d hq.le, rescale_residual (by simp [zz14,hG,hP]),
    map_add, zz39 hq.ne']

theorem prefixNorm_unscale_W {q : ℚ} (hq : 0 < q) {G p : Series}
    (hG : constantCoeff G = 0) (hP : constantCoeff p = 0) (N : ℕ) :
    prefixNorm q (X*formalExp (unscale q p+G)) N =
      prefixNorm 1 (linearTerm q*formalExp (p+rescale q G)) N := by
  have hH : constantCoeff (unscale q p+G) = 0 := by
    rw [map_add, zz14, hP, hG, add_zero]
  rw [← zz0d hq.le, map_mul, rescale_X, zz6p hH, map_add,
    zz39 hq.ne', linearTerm]

/-- Reuse the same concrete certificate estimate for either radius. -/
theorem zz2e {q : ℚ} (hq : 0 < q) {G p g : Series}
    (hG : constantCoeff G = 0) (hp : constantCoeff p = 0) (hg : constantCoeff g = 0)
    (hp1 : coeff 1 p = q) {L : ℕ} (hL : 0 < L) (N : ℕ)
    {elo ehi h δ M : ℚ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hs : 2*h ≤ 17) (hs' : 2*(h+δ) ≤ 17)
    (hM : expMajorant 16 h ≤ M) (hM' : expMajorant 16 (h+δ) ≤ M)
    (hH : prefixNorm 1 (p+g) N ≤ h) (hTail : prefixNorm 1 (rescale q G-g) N ≤ δ)
    (hlo : prefixNorm 1 (throughDegree (differentialDefect p (p+g)) L) N ≤ elo)
    (hhi : prefixNorm 1 (differentialDefect p (p+g)-throughDegree (differentialDefect p (p+g)) L) N ≤ ehi) :
    prefixNorm q (unscale q p-X*formalExp (unscale q p+G)) N ≤
        (elo+(L : ℚ)⁻¹*ehi)*M*M + q*M*(δ+δ^2) ∧
      prefixNorm q (X*formalExp (unscale q p+G)) N ≤ q*M := by
  let H := p+g
  let E := rescale q G-g
  have hH0 : constantCoeff H = 0 := by simp [H,hp,hg]
  have hE0 : constantCoeff E = 0 := by
    have hRG : constantCoeff (rescale q G) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff, hG]
    simp [E,hRG,hg]
  have hSum : p+rescale q G = H+E := by dsimp [H,E]; ring
  have hplus : prefixNorm 1 (formalExp H) N ≤ M := by
    exact (zz1m (by norm_num) hh (K := 16) (by norm_num; exact hs) hH0 N hH).trans hM
  have hminus : prefixNorm 1 (formalExp (-H)) N ≤ M := by
    refine (zz1m (by norm_num) hh (K := 16) (by norm_num; exact hs) (by simp [hH0]) N ?_).trans hM
    simpa only [zz1b] using hH
  have hn : prefixNorm 1 (H+E) N ≤ h+δ :=
    (zz03 (by norm_num) _ _ N).trans (add_le_add hH hTail)
  have hTotal : prefixNorm 1 (formalExp (H+E)) N ≤ M := by
    exact (zz1m (by norm_num) (add_nonneg hh hδ) (K := 16)
      (by norm_num; exact hs') (by simp [hH0,hE0]) N hn).trans hM'
  constructor
  · rw [zz4p hq hG hp, hSum]
    have hR := zz3g (by norm_num : (0 : ℚ) ≤ 1) hL hp hp1 hH0 hE0
      hδ hδ' N hlo hhi hminus hplus hTail
    simpa [abs_of_pos hq] using hR
  · rw [prefixNorm_unscale_W hq hG hp, hSum]
    have hL' : prefixNorm 1 (linearTerm q) N ≤ q := by
      simpa [abs_of_pos hq] using zz2x (by norm_num : (0 : ℚ) ≤ 1) q N
    exact zz00 (by norm_num) hq.le hL' hTotal


end A262395FixedPointData

namespace A262395FixedPointData

open PowerSeries A262395Euler A262395PrefixNorm A262395Dres A262395FormalExp
open scoped PowerSeries

structure Witness where
  scale : ℕ
  cutoff : ℕ
  p : List ℤ
  g : List ℤ
  j : List ℤ
  derivative : List ℤ
  differentialProduct : List ℤ
  inverseProduct : List ℤ

structure ValidWitness (w : Witness) : Prop where
  scale_pos : 0 < w.scale
  cutoff_pos : 0 < w.cutoff
  g_fits : w.g.length ≤ w.p.length
  p_fits : w.p.length ≤ w.differentialProduct.length
  j_nonempty : 0 < w.j.length
  j_fits : w.j.length ≤ w.inverseProduct.length
  p_zero : w.p.getD 0 0 = 0
  g_zero : w.g.getD 0 0 = 0
  j_one : w.j.getD 0 0 = w.scale
  derivative_eq : w.derivative = A262395NewtonIntKernel.derivative w.p w.g
  product_ok : A262395NewtonIntKernel.checkFull w.p w.derivative w.differentialProduct = true
  inverse_ok : A262395NewtonIntKernel.checkFull w.p w.j w.inverseProduct = true

noncomputable def Witness.P (w : Witness) : Series := values w.scale w.p
noncomputable def Witness.G (w : Witness) : Series := values w.scale w.g
noncomputable def Witness.J (w : Witness) : Series := values w.scale w.j

def Witness.defect (w : Witness) : List ℤ :=
  A262395NewtonIntKernel.differentialNumerators w.scale w.p w.differentialProduct

def Witness.inverseDefect (w : Witness) : List ℤ :=
  A262395NewtonIntKernel.inverseNumerators w.scale w.j w.inverseProduct

def Witness.headNorm (w : Witness) : ℚ :=
  (A262395NewtonIntKernel.norm (w.defect.take (w.cutoff+1)) : ℚ)/(w.scale : ℚ)^2

def Witness.tailNorm (w : Witness) : ℚ :=
  (A262395NewtonIntKernel.norm (w.defect.drop (w.cutoff+1)) : ℚ)/(w.scale : ℚ)^2

def Witness.logNorm (w : Witness) : ℚ :=
  (A262395NewtonIntKernel.norm (w.p.zipWith (·+·) (A262395NewtonIntKernel.pad w.p.length w.g)) : ℚ)/w.scale

theorem Witness.P_const {w : Witness} (hw : ValidWitness w) : constantCoeff w.P = 0 := by
  rw [← coeff_zero_eq_constantCoeff, Witness.P, zz01, hw.p_zero, Int.cast_zero, zero_div]

theorem Witness.G_const {w : Witness} (hw : ValidWitness w) : constantCoeff w.G = 0 := by
  rw [← coeff_zero_eq_constantCoeff, Witness.G, zz01, hw.g_zero, Int.cast_zero, zero_div]

theorem Witness.J_const {w : Witness} (hw : ValidWitness w) : constantCoeff w.J = 1 := by
  rw [← coeff_zero_eq_constantCoeff, Witness.J, zz01, hw.j_one, Int.cast_natCast,
    div_self (by have := hw.scale_pos; positivity)]

theorem Witness.log_small {w : Witness} (hw : ValidWitness w) (N : ℕ) :
    prefixNorm 1 (w.P+w.G) N ≤ w.logNorm := by
  rw [Witness.P, Witness.G, ← values_add_zip _ _ _ hw.g_fits, Witness.logNorm]
  exact zz09 _ (by have := hw.scale_pos; positivity) _ N

theorem Witness.residual_parts {w : Witness} (hw : ValidWitness w) (N : ℕ) :
    prefixNorm 1 (throughDegree (differentialDefect w.P (w.P+w.G)) w.cutoff) N ≤ w.headNorm ∧
    prefixNorm 1 (differentialDefect w.P (w.P+w.G) -
      throughDegree (differentialDefect w.P (w.P+w.G)) w.cutoff) N ≤ w.tailNorm := by
  have he : differentialDefect w.P (w.P+w.G) = -values ((w.scale : ℚ)^2) w.defect :=
    differential_values hw.scale_pos hw.g_fits hw.p_fits hw.derivative_eq hw.product_ok
  have hs : 0 < (w.scale : ℚ)^2 := by have := hw.scale_pos; positivity
  rw [he]
  exact ⟨smallDegree_norm _ hs _ _ N, largeDegree_norm _ hs _ _ N⟩

theorem Witness.inverse_defect_norm {w : Witness} (hw : ValidWitness w) {q : ℚ} (hq : 0 < q) (N : ℕ) :
    prefixNorm q (1-unscale q w.J*(1-unscale q w.P)) N ≤
      (A262395NewtonIntKernel.norm w.inverseDefect : ℚ)/(w.scale : ℚ)^2 := by
  rw [zz5s hq, Witness.J, Witness.P, inverse_values hw.scale_pos hw.j_nonempty hw.j_fits hw.inverse_ok]
  exact zz09 _ (by have := hw.scale_pos; positivity) _ N


end A262395FixedPointData

namespace A262395Cutoff58

open PowerSeries A262395Euler A262395FormalExp A262395PrefixNorm A262395Dres
open A262395FixedPointData A262395NewtonPrefix A262395Cutoff58MajorantKernelPilot
open scoped PowerSeries


def newtonInput58 : Witness := {
  scale := A262395Cutoff58MajorantKernelPilot.denominator, cutoff := 320, p := p, g := g, j := j,
  derivative := A262395NewtonIntKernel.derivative p g,
  differentialProduct := pDerivative, inverseProduct := pJ
}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem newtonInput58_valid : ValidWitness newtonInput58 := {
  scale_pos := by decide, cutoff_pos := by decide, g_fits := by decide +kernel,
  p_fits := by decide +kernel, j_nonempty := by decide, j_fits := by
    change j.length ≤ pJ.length
    rw [pJ, A262395NewtonIntKernel.zz29]
    decide +kernel,
  p_zero := rfl, g_zero := rfl, j_one := rfl, derivative_eq := rfl,
  product_ok := derivativeProduct, inverse_ok := inverseProduct
}

noncomputable def polynomial58 : A262395Euler.Series := unscale (1473/2500 : ℚ) newtonInput58.P
noncomputable def inversePolynomial58 : A262395Euler.Series := unscale (1473/2500 : ℚ) newtonInput58.J

theorem zz5i : constantCoeff polynomial58 = 0 := by
  rw [polynomial58, zz14, newtonInput58.P_const newtonInput58_valid]

theorem zz19 : constantCoeff inversePolynomial58 = 1 := by
  rw [inversePolynomial58, zz14, newtonInput58.J_const newtonInput58_valid]

private theorem normFraction_le {a den : ℕ} {B : ℚ} (hD : 0 < den)
    (h : (a : ℚ) ≤ B*(den : ℚ)) : (a : ℚ)/den ≤ B :=
  (div_le_iff₀ (by exact_mod_cast hD)).2 h

theorem polynomial58_norm (N : ℕ) : prefixNorm (1473/2500 : ℚ) polynomial58 N ≤ 2 := by
  rw [polynomial58, zz5h (by norm_num), Witness.P]
  apply (zz09 _ (by decide) _ N).trans
  change (A262395NewtonIntKernel.norm p : ℚ)/A262395Cutoff58MajorantKernelPilot.denominator ≤ 2
  apply normFraction_le (by decide)
  exact_mod_cast polynomialBound

theorem zz1g (N : ℕ) : prefixNorm (1473/2500 : ℚ) inversePolynomial58 N ≤ 2581694/1000000 := by
  rw [inversePolynomial58, zz5h (by norm_num), Witness.J]
  apply (zz09 _ (by decide) _ N).trans
  change (A262395NewtonIntKernel.norm j : ℚ)/A262395Cutoff58MajorantKernelPilot.denominator ≤ 2581694/1000000
  rw [div_le_div_iff₀ (by decide : (0 : ℚ) < A262395Cutoff58MajorantKernelPilot.denominator) (by norm_num : (0 : ℚ) < 1000000)]
  exact_mod_cast inverseBound

private theorem zz3i {a d k b : ℕ} (hd : 0 < d) (hk : 0 < k)
    (h : a*k ≤ b*d^2) : (a : ℚ)/(d : ℚ)^2 ≤ (b : ℚ)/k := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  exact_mod_cast h

set_option maxRecDepth 2400 in
theorem zz2b (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (1-inversePolynomial58*(1-polynomial58)) N ≤ 204627/1000000000 := by
  apply (newtonInput58.inverse_defect_norm newtonInput58_valid (by norm_num) N).trans
  have hc := zz3i (by decide : 0 < A262395Cutoff58MajorantKernelPilot.denominator)
    (by decide : 0 < 1000000000) inverseDefectBound
  simpa only [Witness.inverseDefect, newtonInput58, Nat.cast_ofNat] using hc

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
theorem zz3v (hRound : ∀ n ≤ 239, rounding28 g n = true) (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (baseResidual58 polynomial58) N ≤ 33/10000000 ∧
    prefixNorm (1473/2500 : ℚ) (X*formalExp (polynomial58+baseLog58)) N ≤ 3 := by
  have logSize : prefixNorm 1 (newtonInput58.P+newtonInput58.G) N ≤ 29/20 := by
    apply (newtonInput58.log_small newtonInput58_valid N).trans
    change (A262395NewtonIntKernel.norm (p.zipWith (·+·) (A262395NewtonIntKernel.pad p.length g)) : ℚ)/A262395Cutoff58MajorantKernelPilot.denominator ≤ 29/20
    have hp : A262395NewtonIntKernel.pad p.length g = g := by decide +kernel
    rw [hp, div_le_div_iff₀ (by decide : (0 : ℚ) < A262395Cutoff58MajorantKernelPilot.denominator) (by norm_num : (0 : ℚ) < 20)]
    exact_mod_cast logBound
  have headSmall : newtonInput58.headNorm ≤ 2672/100000000000 := by
    have hc := zz3i (by decide : 0 < A262395Cutoff58MajorantKernelPilot.denominator)
      (by decide : 0 < 100000000000) headBound
    simpa only [Witness.headNorm, Witness.defect, newtonInput58, residualData, Nat.cast_ofNat,
      show (320 + 1 : ℕ) = 321 by rfl] using hc
  have tailSmall : newtonInput58.tailNorm ≤ 34891/1000000000 := by
    have hc := zz3i (by decide : 0 < A262395Cutoff58MajorantKernelPilot.denominator)
      (by decide : 0 < 1000000000) tailBound
    simpa only [Witness.tailNorm, Witness.defect, newtonInput58, residualData, Nat.cast_ofNat,
      show (320 + 1 : ℕ) = 321 by rfl] using hc
  have hRound' : prefixNorm 1 (rescale (1473/2500 : ℚ) baseLog58-newtonInput58.G) N ≤ 200/1000000000 :=
    rounding_norm58 g_tail_zero hRound N
  have hOne : coeff 1 newtonInput58.P = (1473/2500 : ℚ) := by
    rw [Witness.P, zz01]
    decide +kernel
  have hlog := newtonInput58.residual_parts newtonInput58_valid N
  have hBounds := zz2e (by norm_num : 0 < (1473/2500 : ℚ)) zz1l
    (newtonInput58.P_const newtonInput58_valid) (newtonInput58.G_const newtonInput58_valid)
    hOne newtonInput58_valid.cutoff_pos N (M := 44817/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) logSize hRound'
    (hlog.1.trans headSmall) (hlog.2.trans tailSmall)
  exact ⟨hBounds.1.trans (by
    rw [show newtonInput58.cutoff = 320 by rfl]
    norm_num),
    hBounds.2.trans (by norm_num)⟩

set_option maxHeartbeats 1200000 in
theorem zz3e (hRound : ∀ n ≤ 239, rounding28 g n = true) (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (baseRoot58-polynomial58) N ≤ 1/100000 := by
  have hR := zz3v hRound N
  exact zeroFixed_prefix_ball (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zz1l zz5i zz19
    (zz1g N) (zz2b N) hR.1 hR.2 (by norm_num)


end A262395Cutoff58

namespace A262395RenewalScalar

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ)*Real.sqrt n

theorem zz0z (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity

theorem scale_sq (n : ℕ) : scale n ^ 2 = (n : ℝ)^3 := by
  rw [scale, mul_pow, Real.sq_sqrt (by positivity)]
  ring

end A262395RenewalScalar

namespace A262395CertBridge

open A262395RenewalScalar

theorem scale_two_pos : 0 < scale 2 := by unfold scale; positivity

noncomputable def weight (n : ℕ) : ℝ := scale n / scale 2

theorem zz0m (n : ℕ) : 0 ≤ weight n :=
  div_nonneg (zz0z n) scale_two_pos.le

theorem scale_mul (a b : ℕ) : scale (a*b) = scale a*scale b := by
  simp only [scale, Nat.cast_mul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ a)]
  ring

theorem weight_even (n : ℕ) : weight (2*n) = scale n := by
  unfold weight
  apply (div_eq_iff scale_two_pos.ne').2
  rw [scale_mul, mul_comm]

theorem weight_mono {m n : ℕ} (h : m ≤ n) : weight m ≤ weight n := by
  unfold weight
  apply div_le_div_of_nonneg_right _ scale_two_pos.le
  have hn : (m : ℝ) ≤ n := by exact_mod_cast h
  exact mul_le_mul hn (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg _) (by positivity)

theorem weight_odd_lower (n : ℕ) : scale n ≤ weight (2*n+1) := by
  rw [← weight_even]
  exact weight_mono (by omega)


end A262395CertBridge

namespace A262395Cutoff58

open PowerSeries A262395Euler A262395RenewalScalar A262395CertBridge

noncomputable def weightedCoefficient (r : ℝ) (n : ℕ) (p : Series) : ℝ :=
  ((coeff n p : ℚ) : ℝ) * (r^n * weight n)

noncomputable def baseAllowance (n : ℕ) : ℝ :=
  if n = 58 then 83/1000 else if n < 116 then 3/1000 else 1/10000

theorem zz36 (r : ℝ) (n : ℕ) (a b : Series) :
    weightedCoefficient r n (a+b) = weightedCoefficient r n a + weightedCoefficient r n b := by
  simp only [weightedCoefficient, map_add, Rat.cast_add, add_mul]

theorem zz6x (r : ℝ) (n : ℕ) (a b : Series) :
    weightedCoefficient r n (a-b) = weightedCoefficient r n a - weightedCoefficient r n b := by
  simp only [weightedCoefficient, map_sub, Rat.cast_sub, sub_mul]

theorem zz31 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    0 < r^n * weight n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : 0 < weight n := by
    unfold weight scale
    exact div_pos (mul_pos hnR (Real.sqrt_pos.2 hnR)) scale_two_pos
  exact mul_pos (pow_pos hr _) hw

end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries A262395Euler A262395PrefixNorm A262395Dres A262395RenewalScalar
open A262395CertBridge A262395FixedPointData A262395Cutoff58MajorantKernelPilot
open scoped PowerSeries


private theorem zz2w (n : ℕ) : 0 < baseAllowance n := by
  by_cases h58 : n = 58 <;> by_cases h116 : n < 116 <;> norm_num [baseAllowance, h58, h116]

private theorem weight_sq58 (n : ℕ) : weight n ^ 2 = (n : ℝ)^3/8 := by
  have h0 : (0 : ℝ) ≤ n := by positivity
  unfold weight scale
  simp only [Nat.cast_ofNat]
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt h0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem basePolynomial_coeff58 (n : ℕ) (hn : 58 ≤ n) :
    coeff n (basePolynomial58 polynomial58) =
      (((2*(A262395Cutoff58MajorantKernelPilot.denominator : ℤ)*p[n]?.getD 0-pSquare[n]?.getD 0 : ℤ) : ℚ)/(2*(A262395Cutoff58MajorantKernelPilot.denominator : ℚ)^2))*(1473/2500 : ℚ)⁻¹^n := by
  have hP2 : polynomial58^2 = unscale (1473/2500 : ℚ) (values ((A262395Cutoff58MajorantKernelPilot.denominator : ℚ)^2) pSquare) := by
    unfold polynomial58 Witness.P unscale
    rw [← map_pow]
    congr 1
    change values (A262395Cutoff58MajorantKernelPilot.denominator : ℚ) p ^ 2 = values ((A262395Cutoff58MajorantKernelPilot.denominator : ℚ)^2) pSquare
    simpa only [pow_two] using (values_mul (x := (A262395Cutoff58MajorantKernelPilot.denominator : ℚ)) (y := (A262395Cutoff58MajorantKernelPilot.denominator : ℚ)) rootSquare)
  have hEven : coeff n evenTrunc28 = 0 := by
    unfold evenTrunc28
    by_cases hd : 2 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      rw [coeff_expand_mul, ordinaryTrunc28, coeff_mk, if_neg (by omega)]
    · exact coeff_expand_of_not_dvd _ _ _ hd
  unfold basePolynomial58
  rw [map_add, map_sub, map_add, map_sub, hP2, coeff_C_mul, coeff_C_mul,
    hEven, mul_zero, add_zero, coeff_C_mul, coeff_C_mul_X_pow, coeff_X,
    if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2), mul_zero, add_zero, sub_zero]
  unfold polynomial58 Witness.P unscale
  rw [coeff_rescale, coeff_rescale, zz01, zz01]
  simp only [newtonInput58, List.getD_eq_getElem?_getD, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat]
  have hD : (A262395Cutoff58MajorantKernelPilot.denominator : ℚ) ≠ 0 := by decide
  field_simp [hD]

theorem zz43 {n : ℕ} (hn : 25 ≤ n) : 0 ≤ coeff n polynomial58 := by
  unfold polynomial58 Witness.P unscale
  rw [coeff_rescale, zz01]
  apply mul_nonneg (by positivity)
  change 0 ≤ ((p.getD n 0 : ℤ) : ℚ)/A262395Cutoff58MajorantKernelPilot.denominator
  apply div_nonneg _ (by decide)
  have hValue : 0 ≤ p.getD n 0 := by
    by_cases hi : n < 321
    · have hh := lateNonnegative ⟨n-25, by omega⟩
      change 0 ≤ p[25+(n-25)]?.getD 0 at hh
      rw [Nat.add_sub_of_le hn] at hh
      simpa only [List.getD_eq_getElem?_getD] using hh
    · rw [List.getD_eq_default _ _ ((by decide +kernel : p.length ≤ 321).trans (Nat.le_of_not_lt hi))]
  exact_mod_cast hValue

private theorem baseCriterion_weighted {n a : ℕ} (h : baseCriterion n a = true) :
    (a : ℝ)/(2*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^2) * (38777/39280 : ℝ)^n * weight n ≤ baseAllowance n := by
  let T : ℕ × ℕ := if n = 58 then (83,1000) else if n < 116 then (3,1000) else (1,10000)
  let w := (a : ℝ)/(2*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^2) * (38777/39280 : ℝ)^n * weight n
  have hT : baseAllowance n = (T.1 : ℝ)/(T.2 : ℝ) := by
    by_cases h58 : n = 58 <;> by_cases h116 : n < 116 <;> norm_num [baseAllowance, T, h58, h116]
  have hT2 : 0 < (T.2 : ℝ) := by
    by_cases h58 : n = 58 <;> by_cases h116 : n < 116 <;> norm_num [T, h58, h116]
  have hd : (0 : ℝ) < A262395Cutoff58MajorantKernelPilot.denominator := by norm_num [A262395Cutoff58MajorantKernelPilot.denominator]
  have ha : 0 ≤ w := by unfold w weight scale; positivity
  change w ≤ _
  by_cases h0 : a = 0
  · simpa [w,h0] using (zz2w n).le
  have hRaw : a^2 * 38777^(2*n) * n^3 * T.2^2 <
       32 * A262395Cutoff58MajorantKernelPilot.denominator^4 * 39280^(2*n) * T.1^2 := by
    change (if a = 0 then true else decide _) = true at h
    rwa [if_neg h0, decide_eq_true_eq] at h
  have hR : (a : ℝ)^2 * (38777 : ℝ)^(2*n) * (n : ℝ)^3 * (T.2 : ℝ)^2 <
      32 * (A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^4 * (39280 : ℝ)^(2*n) * (T.1 : ℝ)^2 := by
    exact_mod_cast hRaw
  let factor : ℝ := 32*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^4*(39280 : ℝ)^(2*n)*(T.2 : ℝ)^2
  have hf : 0 < factor := by
    dsimp only [factor]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hd _)) (pow_pos (by norm_num) _)) (pow_pos hT2 _)
  have hRatioSquare : ((38777/39280 : ℝ)^n)^2 = (38777 : ℝ)^(2*n)/(39280 : ℝ)^(2*n) := by
    rw [← pow_mul, Nat.mul_comm n 2, div_pow]
  have hleft : w^2*factor = (a : ℝ)^2*(38777 : ℝ)^(2*n)*(n : ℝ)^3*(T.2 : ℝ)^2 := by
    unfold w factor
    rw [mul_pow, mul_pow, weight_sq58, hRatioSquare]
    field_simp [hd.ne']
    ring
  have hright : (baseAllowance n)^2*factor =
      32*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^4*(39280 : ℝ)^(2*n)*(T.1 : ℝ)^2 := by
    rw [hT]
    unfold factor
    field_simp [hT2.ne']
  have hsq : w^2 < (baseAllowance n)^2 := by
    apply lt_of_mul_lt_mul_right _ hf.le
    rw [hleft,hright]
    exact hR
  exact (sq_lt_sq₀ ha (zz2w n).le).mp hsq |>.le

private theorem baseOK_weighted {n : ℕ} (h : baseOK n = true) :
    (basePenalty n : ℝ)/(2*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^2) * (38777/39280 : ℝ)^n * weight n ≤ baseAllowance n :=
  baseCriterion_weighted (a := basePenalty n) h


theorem zz5z (hBase : ∀ n, 58 ≤ n → n ≤ 640 → baseOK n = true)
    {r : ℝ} (hr : 0 ≤ r) (hU : r ≤ 581655/1000000) (n : ℕ) (hn : 58 ≤ n) :
    -baseAllowance n ≤ weightedCoefficient r n (basePolynomial58 polynomial58) := by
  have hcast : (basePenalty n : ℤ) = max 0 (pSquare[n]?.getD 0-2*(A262395Cutoff58MajorantKernelPilot.denominator : ℤ)*p[n]?.getD 0) := by
    change ((max 0 (pSquare[n]?.getD 0-2*(A262395Cutoff58MajorantKernelPilot.denominator : ℤ)*p[n]?.getD 0)).natAbs : ℤ) = _
    rw [← Int.abs_eq_natAbs, abs_of_nonneg (le_max_left _ _)]
  have hc : -(basePenalty n : ℤ) ≤ 2*(A262395Cutoff58MajorantKernelPilot.denominator : ℤ)*p[n]?.getD 0-pSquare[n]?.getD 0 := by
    rw [hcast]
    have hh := le_max_right (0 : ℤ) (pSquare[n]?.getD 0-2*(A262395Cutoff58MajorantKernelPilot.denominator : ℤ)*p[n]?.getD 0)
    omega
  have hraw : -(basePenalty n : ℝ) ≤ ((2*(A262395Cutoff58MajorantKernelPilot.denominator : ℤ)*p[n]?.getD 0-pSquare[n]?.getD 0 : ℤ) : ℝ) := by
    exact_mod_cast hc
  have hq : 0 < (1473/2500 : ℝ) := by norm_num
  have hratio : r/(1473/2500) ≤ (38777/39280 : ℝ) := by
    exact (div_le_div_of_nonneg_right hU hq.le).trans (by norm_num)
  have hw : 0 ≤ weight n := by unfold weight scale; positivity
  have hPow : (r/(1473/2500 : ℝ))^n = (1473/2500 : ℝ)⁻¹^n * r^n := by
    rw [div_eq_mul_inv r (1473/2500 : ℝ), mul_pow, mul_comm]
  have hLower : -(basePenalty n : ℝ)/(2*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^2) * (r/(1473/2500))^n * weight n ≤
      weightedCoefficient r n (basePolynomial58 polynomial58) := by
    unfold weightedCoefficient
    rw [basePolynomial_coeff58 n hn]
    push_cast
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hraw (by positivity :
        0 ≤ 2*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^2)) (pow_nonneg (div_nonneg hr hq.le) n)) hw
    push_cast at hh
    rw [hPow] at hh ⊢
    simpa only [mul_assoc] using hh
  have hBound : (basePenalty n : ℝ)/(2*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^2)*(38777/39280 : ℝ)^n*weight n ≤ baseAllowance n := by
    by_cases hi : n ≤ 640
    · exact baseOK_weighted (hBase n hn hi)
    · have hp : p.length ≤ n := (by decide +kernel : p.length ≤ 641).trans (by omega)
      have hs : pSquare.length ≤ n := (by
        rw [pSquare, A262395NewtonIntKernel.zz29]
        decide +kernel : pSquare.length ≤ 641).trans (by omega)
      have h0 : basePenalty n = 0 := by
        rw [basePenalty, List.getElem?_eq_none_iff.mpr hp, List.getElem?_eq_none_iff.mpr hs]; rfl
      simpa [h0] using (zz2w n).le
  have hfrac : 0 ≤ (basePenalty n : ℝ)/(2*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^2) :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hSmall := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hr hq.le) hratio n) hfrac) hw).trans hBound
  calc
    -baseAllowance n ≤ -((basePenalty n : ℝ)/(2*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^2) * (r/(1473/2500))^n * weight n) :=
      neg_le_neg hSmall
    _ = -(basePenalty n : ℝ)/(2*(A262395Cutoff58MajorantKernelPilot.denominator : ℝ)^2) * (r/(1473/2500))^n * weight n := by ring
    _ ≤ weightedCoefficient r n (basePolynomial58 polynomial58) := hLower


end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries A262395Euler A262395PrefixNorm A262395NewtonPrefix A262395SeriesPrefix
open A262395Cutoff58MajorantKernelPilot
open scoped PowerSeries


private theorem comparisonInverse58 : invApprox inversePolynomial58 baseRoot58 = invApprox 1 baseRoot58 := by
  have hJ := zz1c zz19 zz07
  have hOne := zz1c (by simp : constantCoeff (1 : Series) = 1) zz07
  calc
    _ = ((1-baseRoot58)*invApprox 1 baseRoot58)*invApprox inversePolynomial58 baseRoot58 := by rw [hOne, one_mul]
    _ = invApprox 1 baseRoot58*((1-baseRoot58)*invApprox inversePolynomial58 baseRoot58) := by ring
    _ = _ := by rw [hJ, mul_one]

private theorem zz35 (hRound : ∀ n ≤ 239, rounding28 g n = true) (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (1-inversePolynomial58*(1-baseRoot58)) N ≤ 230444/1000000000 := by
  exact (norm_inverse_defect (by norm_num) (by norm_num) N (zz1g N)
    (zz2b N) (zz3e hRound N)).trans (by norm_num)

theorem inverse58_error (hRound : ∀ n ≤ 239, rounding28 g n = true) (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (inverse58-(inversePolynomial58-1)) N ≤ 596/1000000 := by
  let E := 1-inversePolynomial58*(1-baseRoot58)
  have hE : constantCoeff E = 0 := by simp [E, zz19, zz07]
  have hNorm := zz3r (by norm_num : 0 ≤ (1473/2500 : ℚ))
    (by norm_num : (0 : ℚ) ≤ 230444/1000000000) (by norm_num) hE N
    (zz35 hRound N)
  have he : inverse58-(inversePolynomial58-1) = inversePolynomial58*(A262395FormalExp.geom.subst E-1) := by
    unfold inverse58
    rw [← comparisonInverse58]
    unfold invApprox E
    ring
  rw [he]
  exact (zz00 (by norm_num) (by norm_num) (zz1g N) hNorm).trans
    (by norm_num)

end A262395Cutoff58

namespace A262395Bivar

open PowerSeries
open scoped PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def expAt (p : R⟦X⟧) : R⟦X⟧ := (exp R).subst p

theorem expAt_deriv {p : R⟦X⟧} (hp : constantCoeff p = 0) :
    derivative R (expAt p) = expAt p * derivative R p := by
  rw [expAt, derivative_subst (HasSubst.of_constantCoeff_zero' hp), derivative_exp]

noncomputable def responseCore (k : R) : R⟦X⟧ := X - C k*(exp R-1-X)

@[simp] theorem responseCore_const (k : R) : constantCoeff (responseCore k) = 0 := by
  simp [responseCore]

private theorem responseCore_linear (k : R) : coeff 1 (responseCore k) = 1 := by
  norm_num [responseCore, coeff_X, coeff_C_mul, coeff_one]

private theorem zz6o (k : R) : IsUnit (coeff 1 (responseCore k)) := by
  rw [responseCore_linear]
  exact isUnit_one

noncomputable def responseInverse (k : R) : R⟦X⟧ :=
  (responseCore k).substInvOfIsUnit (zz6o k)

@[simp] theorem zz3s (k : R) : constantCoeff (responseInverse k) = 0 := by
  simp [responseInverse]

private theorem responseCore_subst {w : R⟦X⟧} (h : HasSubst w) (k : R) :
    (responseCore k).subst w = w-C k*(expAt w-1-w) := by
  have hC : (substAlgHom h) (C k) = C k := by
    simpa only [coe_substAlgHom, C_apply] using (subst_C (a := w) k)
  simp only [responseCore, expAt, ← coe_substAlgHom h, map_sub, map_mul, map_one,
    substAlgHom_X, hC]

noncomputable def response (a k : R) : R⟦X⟧ := (responseInverse k).subst (C a * X)

@[simp] theorem zz0b (a k : R) : constantCoeff (response a k) = 0 := by
  exact constantCoeff_subst_eq_zero (by simp : constantCoeff (C a*X : R⟦X⟧) = 0) _
    (zz3s k)

theorem response_eq (a k : R) : response a k = C a*X + C k*(expAt (response a k)-1-response a k) := by
  have hI : HasSubst (responseInverse k) := HasSubst.of_constantCoeff_zero' (zz3s k)
  have hQ : HasSubst (C a*X : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hR : HasSubst (response a k) := HasSubst.of_constantCoeff_zero' (zz0b a k)
  have he : (responseCore k).subst (responseInverse k) = X :=
    subst_substInvOfIsUnit_right _ (responseCore_const k) (zz6o k)
  have he' : (responseCore k).subst (response a k) = C a*X := by
    rw [response, ← subst_comp_subst_apply hI hQ, he, subst_X hQ]
  rw [responseCore_subst hR] at he'
  linear_combination he'

noncomputable def half (R : Type*) [CommRing R] [Algebra ℚ R] : R := algebraMap ℚ R (1/2)

private theorem half_add_half : half R + half R = 1 := by
  unfold half
  rw [← map_add, show (1/2 : ℚ)+1/2 = 1 by norm_num, map_one]

noncomputable def perturbationSeries (k : R) : R⟦X⟧ := response ((1+k)*half R) k

noncomputable def rootSeries (b k : R) : R⟦X⟧ := C b * expAt (perturbationSeries k)

theorem zz3w {b k : R} (hk : (1-b)*k=b) :
    perturbationSeries k = rootSeries b k - C b + C (half R)*X := by
  let V := perturbationSeries k
  have hk' : (1-C b)*C k = C b := by
    rw [show (1:R⟦X⟧) = C (1:R) by simp, ← map_sub, ← map_mul, hk]
  have hk'' : (1-C b)*(1+C k) = 1 := by linear_combination hk'
  have hv : V = C ((1+k)*half R)*X + C k*(expAt V-1-V) := response_eq _ _
  have hm : (1-C b)*V = C (half R)*X + C b*(expAt V-1-V) := by
    calc
      _ = (1-C b)*(C ((1+k)*half R)*X + C k*(expAt V-1-V)) :=
        congrArg (fun t : R⟦X⟧ => (1-C b)*t) hv
      _ = ((1-C b)*(1+C k))*C (half R)*X + ((1-C b)*C k)*(expAt V-1-V) := by
        simp only [map_mul, map_add, map_one]
        ring
      _ = _ := by rw [hk'', one_mul, hk']
  change V = C b*expAt V-C b+C (half R)*X
  linear_combination hm

noncomputable def freeResponse (b k : R) : R⟦X⟧ :=
  rootSeries b k - C (half R)*(rootSeries b k)^2 + C (half R)*X

/-- Differentiate before taking absolute values. This cancels the quadratic
terms of the implicit equation and retains the useful constant in the tail. -/
theorem zz5l {b k : R} (hk : (1-b)*k=b) :
    derivative R (freeResponse b k) = C (half R)*(1+rootSeries b k) := by
  let B := rootSeries b k
  let V := perturbationSeries k
  have hv : constantCoeff V = 0 := zz0b _ _
  have hB : derivative R B = B*derivative R V := by
    change derivative R (C b*expAt V) = (C b*expAt V)*derivative R V
    rw [Derivation.leibniz, expAt_deriv hv, derivative_C]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_assoc]
  have hV : derivative R V = derivative R B + C (half R) := by
    have hh := congrArg (fun t : R⟦X⟧ => derivative R t) (zz3w hk)
    simpa only [map_add, map_sub, derivative_C, Derivation.leibniz, derivative_X, smul_eq_mul,
      sub_zero, mul_zero, add_zero, mul_one] using hh
  rw [hV] at hB
  have hE : (1-B)*derivative R B = C (half R)*B := by linear_combination hB
  have hTwo : C (half R) + C (half R) = (1 : R⟦X⟧) := by rw [← map_add, half_add_half, map_one]
  change derivative R (B-C (half R)*B^2+C (half R)*X) = _
  simp only [map_add, map_sub, Derivation.leibniz, derivative_C, derivative_pow, derivative_X,
    smul_eq_mul, mul_zero, add_zero, mul_one, show (2:ℕ)-1=1 by decide, pow_one, Nat.cast_ofNat]
  change derivative R B - C (half R)*(2*B*derivative R B) + C (half R) = C (half R)*(1+B)
  linear_combination hE - (B*derivative R B)*hTwo


end A262395Bivar

namespace A262395Bivar

open PowerSeries Finset
open scoped PowerSeries MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

section Exponential

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def expMonom (w : R⟦X⟧) (j : ℕ) : R⟦X⟧ :=
  C (algebraMap ℚ R (1/(j.factorial : ℚ)))*w^j

theorem zz2i {w : R⟦X⟧} (hw : constantCoeff w = 0)
    {n N : ℕ} (hn : n < N) :
    coeff n (expAt w) = coeff n (∑ j ∈ range N, expMonom w j) := by
  have hx : (X : R⟦X⟧) ∣ w := X_dvd_iff.mpr hw
  rw [expAt, coeff_subst' (HasSubst.of_constantCoeff_zero' hw), map_sum,
    finsum_eq_sum_of_support_subset _ (s := range N)]
  · refine sum_congr rfl fun j _ => ?_
    rw [coeff_exp, expMonom, coeff_C_mul, smul_eq_mul]
  · intro j hj
    change j ∈ range N
    rw [mem_range]
    by_contra! h
    have hz : coeff n (w^j) = 0 := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx j) n (hn.trans_le h)
    exact hj (by simp [hz])

end Exponential

abbrev Inner := ℚ⟦X⟧
abbrev Outer := Inner⟦X⟧

local instance : UniformSpace ℚ := ⊥

private theorem inner_hasEval {d : Inner} (hd : constantCoeff d = 0) : HasEval d :=
  PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero hd

/-- Substitution of an inner series into the outer indeterminate. The product
topology on the inner series makes this an ordinary topologically nilpotent evaluation. -/
noncomputable def evalOuter {d : Inner} (hd : constantCoeff d = 0) : Outer →+* Inner :=
  eval₂Hom (show Continuous (RingHom.id Inner) from continuous_id) (inner_hasEval hd)

@[simp] theorem evalOuter_C {d : Inner} (hd : constantCoeff d = 0) (a : Inner) :
    evalOuter hd (C a) = a := by simp [evalOuter, coe_eval₂Hom]

@[simp] theorem evalOuter_X {d : Inner} (hd : constantCoeff d = 0) : evalOuter hd X = d := by
  simp [evalOuter, coe_eval₂Hom]

/-- Each coefficient of substitution uses just a finite prefix of the outer series. -/
theorem zz3a {d : Inner} (hd : constantCoeff d = 0) (f : Outer) (n : ℕ) :
    coeff n (evalOuter hd f) = ∑ j ∈ range (n+1), coeff n (coeff j f*d^j) := by
  have hs := hasSum_eval₂ (show Continuous (RingHom.id Inner) from continuous_id) (inner_hasEval hd) f
  have hcoeff := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp hs n
  have hcoeff' : HasSum (fun j => coeff n (coeff j f*d^j)) (coeff n (evalOuter hd f)) := by
    simpa only [RingHom.id_apply, evalOuter, coe_eval₂Hom] using hcoeff
  have hnz : ∀ j ∉ range (n+1), coeff n (coeff j f*d^j) = 0 := by
    intro j hj
    have h := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hd) j
    have h' := dvd_mul_of_dvd_right h (coeff j f)
    exact X_pow_dvd_iff.mp h' n (by simpa only [mem_range, Nat.lt_succ_iff, not_le] using hj)
  exact hcoeff'.unique (hasSum_sum_of_ne_finset_zero hnz)

theorem evalOuter_const {d : Inner} (hd : constantCoeff d = 0) (f : Outer) :
    constantCoeff (evalOuter hd f) = constantCoeff (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply (evalOuter hd f), zz3a]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem evalOuter_expAt {d : Inner} (hd : constantCoeff d = 0) {f : Outer} (hf : constantCoeff f = 0) :
    evalOuter hd (expAt f) = expAt (evalOuter hd f) := by
  have he : constantCoeff (evalOuter hd f) = 0 := by simp [evalOuter_const, hf]
  ext n
  let T := ∑ j ∈ range (n+1), expMonom f j
  have hEq : evalOuter hd T = ∑ j ∈ range (n+1), expMonom (evalOuter hd f) j := by
    unfold T
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [expMonom, Algebra.algebraMap_self]
  calc
    _ = coeff n (evalOuter hd T) := by
      rw [zz3a, zz3a]
      refine sum_congr rfl fun j hj => ?_
      rw [zz2i hf (mem_range.mp hj)]
    _ = coeff n (∑ j ∈ range (n+1), expMonom (evalOuter hd f) j) := by rw [hEq]
    _ = _ := (zz2i he n.lt_succ_self).symm


end A262395Bivar

namespace A262395Bivar

open PowerSeries Finset A262395PrefixNorm A262395ExpRemainder
open scoped PowerSeries

theorem zz0n {R : Type*} [CommRing R] [Algebra ℚ R] {w : R⟦X⟧}
    (hw : constantCoeff w = 0) (n : ℕ) :
    coeff n (expAt w-1-w) = coeff n (∑ j ∈ range (n+1), expMonom w (j+2)) := by
  have ht := zz2i hw (show n < n+1+2 by omega)
  have hsum : (∑ j ∈ range (n+1+2), expMonom w j) =
      1+w+∑ j ∈ range (n+1), expMonom w (j+2) := by
    rw [sum_range_succ', sum_range_succ']
    simp [expMonom, Nat.factorial]
    ring
  rw [hsum, map_add, map_add] at ht
  simp only [map_sub]
  rw [ht]
  ring

theorem zz6q (q : ℚ) (N : ℕ) : prefixNorm q (1 : Inner) N ≤ 1 := by
  cases N with
  | zero => simp [prefixNorm]
  | succ _ => rw [prefixNorm, sum_range_succ']; simp [coeff_one]

end A262395Bivar

namespace A262395ResponseBall

open Finset PowerSeries A262395FormalExp A262395SeriesPrefix A262395PrefixNorm
open A262395Euler (Series)
open A262395ExpRemainder
open scoped PowerSeries

noncomputable def step (K delta v : Series) : Series :=
  (1+K)*(C (1/2)*delta) + K*(formalExp v-1-v)

theorem step_agree {K delta u v : Series} (hK : constantCoeff K = 0)
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) {n : ℕ} (h : Agree n u v) :
    Agree (n+1) (step K delta u) (step K delta v) := by
  have hE := agree_exp hu hv h
  have hd : X^n ∣ (formalExp u-1-u) - (formalExp v-1-v) := by
    apply agree_iff.mp
    intro i hi
    simp only [map_sub, hE i hi, h i hi]
  apply agree_iff.mpr
  rw [show step K delta u - step K delta v =
      K*((formalExp u-1-u) - (formalExp v-1-v)) by unfold step; ring,
    Nat.add_comm n 1, pow_add, pow_one]
  exact mul_dvd_mul (X_dvd_iff.mpr hK) hd

end A262395ResponseBall

namespace A262395ResponseBall

open Finset PowerSeries A262395FormalExp A262395SeriesPrefix A262395ExpRemainder
open A262395Euler (Series)
open scoped PowerSeries

theorem response_support {K delta v : Series} {L : ℕ} (hK : constantCoeff K = 0)
    (hv : constantCoeff v = 0) (heq : v = step K delta v) (hd : X^L ∣ delta) :
    X^L ∣ v := by
  have hd' : (X : Series)^L ∣ step K delta 0 := by
    simp only [step, zz63, sub_self, mul_zero, add_zero]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  have h (n : ℕ) (hn : n ≤ L) : Agree n v 0 := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      have hstep := step_agree (delta := delta) hK hv (by simp : constantCoeff (0 : Series) = 0)
        (ih (by omega)) i hi
      rw [← heq, X_pow_dvd_iff.mp hd' i (by omega)] at hstep
      simpa using hstep
  simpa only [sub_zero] using (agree_iff.mp (h L le_rfl))

end A262395ResponseBall

namespace A262395Bivar

open PowerSeries Finset A262395PrefixNorm A262395ExpRemainder
open scoped PowerSeries

theorem half_inner : half Inner = C (1/2) := by
  simp [half]

theorem expAt_const {R : Type*} [CommRing R] [Algebra ℚ R] {w : R⟦X⟧}
    (hw : constantCoeff w = 0) : constantCoeff (expAt w) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, zz2i hw (show 0 < 1 by decide)]
  simp [expMonom]

theorem zz7e {R : Type*} [CommRing R] [Algebra ℚ R] (b k : R) :
    constantCoeff (rootSeries b k) = b := by
  simp [rootSeries, perturbationSeries, expAt_const (zz0b _ _)]

theorem zz20 {R : Type*} [CommRing R] [Algebra ℚ R] (a k : R) :
    coeff 1 (response a k) = a := by
  have hc := zz0b a k
  have hp : (X : R⟦X⟧) ∣ response a k := X_dvd_iff.mpr hc
  have hR : coeff 1 (expAt (response a k)-1-response a k) = 0 := by
    rw [zz0n hc, map_sum]
    refine sum_eq_zero fun j _ => ?_
    have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hp (j+2)) 1 (by omega)
    rw [expMonom, coeff_C_mul, hz, mul_zero]
  have h := congrArg (coeff 1) (response_eq a k)
  simpa [coeff_C_mul, coeff_one_X, hR] using h

noncomputable def higherResponse (b k : Inner) : Outer :=
  freeResponse b k - C (b-C (1/2)*b^2) - C (C (1/2)*(1+b))*X

theorem zz51 (b k : Inner) : coeff 0 (higherResponse b k) = 0 := by
  simp [higherResponse, freeResponse, coeff_zero_eq_constantCoeff_apply, zz7e, half_inner]

theorem zz5k {b k : Inner} (hk : (1-b)*k=b) : coeff 1 (higherResponse b k) = 0 := by
  have h := congrArg (coeff 0) (zz5l hk)
  simp only [coeff_derivative, Nat.cast_zero, zero_add, mul_one, coeff_C_mul, map_add,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_one, zz7e, half_inner] at h
  rw [higherResponse, map_sub, map_sub, h, coeff_C, coeff_C_mul, coeff_one_X]
  simp only [if_neg (by decide : (1 : ℕ) ≠ 0), mul_one, sub_zero, sub_self]

theorem higherResponse_coeff {b k : Inner} (j : ℕ) :
    coeff (j+2) (higherResponse b k) = coeff (j+2) (freeResponse b k) := by
  rw [higherResponse, map_sub, map_sub, coeff_C, coeff_C_mul, coeff_X]
  simp only [if_neg (show j+2 ≠ 0 by omega), if_neg (show j+2 ≠ 1 by omega), mul_zero, sub_zero]

/-- Above the linear term the coefficients are those of the inner response's
outer antiderivative. -/
theorem freeResponse_coeff {b k : Inner} (hk : (1-b)*k=b) (j : ℕ) :
    coeff (j+2) (freeResponse b k) = C (1/(2*((j+2:ℕ):ℚ))) *
      coeff (j+1) (perturbationSeries k - C (half Inner)*X) := by
  have hb : coeff (j+1) (rootSeries b k) =
      coeff (j+1) (perturbationSeries k - C (half Inner)*X) := by
    have h := congrArg (coeff (j+1)) (zz3w hk)
    simp only [map_add, map_sub, coeff_C, if_neg (Nat.succ_ne_zero j), sub_zero] at h
    rw [map_sub, h, add_sub_cancel_right]
  have h := congrArg (coeff (j+1)) (zz5l hk)
  simp only [coeff_derivative, coeff_C_mul, map_add, coeff_one, if_neg (Nat.succ_ne_zero j),
    zero_add, hb, half_inner] at h
  let s := ((j+2:ℕ):ℚ)
  have hs : s ≠ 0 := by dsimp [s]; positivity
  have hS : C s = ((j+1+1:ℕ):Inner) := by unfold s; exact map_natCast C _
  rw [← Nat.cast_succ (j+1)] at h
  change coeff (j+2) (freeResponse b k) * ((j+1+1:ℕ):Inner) = _ at h
  rw [← hS] at h
  calc
    _ = (C (1/s)*C s)*coeff (j+2) (freeResponse b k) := by
      rw [← map_mul, one_div_mul_cancel hs, map_one, one_mul]
    _ = C (1/s) * (coeff (j+2) (freeResponse b k) * C s) := by ring
    _ = _ := by
      rw [h, ← mul_assoc, ← map_mul]
      congr 1
      apply congrArg (fun a : ℚ => (C a : Inner))
      change 1/s*(1/2) = 1/(2*s)
      field_simp [hs]

theorem zz6d {b k d : Inner} (hd : constantCoeff d = 0)
    (hk : (1-b)*k=b) {n : ℕ} (hn : 2 ≤ n) :
    coeff n (evalOuter hd (higherResponse b k)) =
      ∑ j ∈ range (n-1), coeff n (coeff (j+2) (higherResponse b k)*d^(j+2)) := by
  rw [zz3a, show n+1 = n-1+2 by omega, sum_range_succ', sum_range_succ']
  simp [zz51, zz5k hk]


end A262395Bivar

namespace A262395RadiusData

open PowerSeries A262395Euler A262395ForestLog A262395PlantedSeries A262395FreeFormula
open A262395HigherSignedLog OMA.S_oeis_a262395
open scoped PowerSeries

noncomputable def freeSeries : Series :=
  shiftedSeries - C (1/2)*shiftedSeries^2 + C (1/2)*evenOrdinary - C 2*X + C 2*X^2

theorem coeff_evenOrdinary (n : ℕ) : coeff n evenOrdinary =
    if n % 2 = 0 then ordinary (n/2) else 0 := by
  simp [evenOrdinary, coeff_expand, ordinarySeries, Nat.dvd_iff_mod_eq_zero]

theorem freeSeries_coeff {n : ℕ} (hn : 2 ≤ n) : coeff n freeSeries = (count n true : ℚ) - count n false := by
  have h := zz5m n hn
  have hx : coeff n (X : Series) = 0 := by simp [coeff_X, show n ≠ 1 by omega]
  rw [freeSeries, map_add, map_sub, map_add, map_sub, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, hx, mul_zero, sub_zero, coeff_evenOrdinary, coeff_C_mul_X_pow]
  by_cases he : n % 2 = 0 <;> by_cases h₂ : n = 2 <;>
    simp [he,h₂] at h ⊢ <;> linarith only [h]

end A262395RadiusData

namespace A262395CertBridge

open PowerSeries Finset A262395FormalExp A262395RadiusData
open A262395Euler (Series)
open A262395NewtonPrefix A262395PrefixNorm A262395ExpRemainder
open scoped PowerSeries

noncomputable def negativeTail (p : Series) (L : ℕ) : Series :=
  PowerSeries.mk fun n => if L ≤ n then max 0 (-coeff n p) else 0

theorem zz0c (p : Series) (L n : ℕ) : coeff n (negativeTail p L) =
    if L ≤ n then max 0 (-coeff n p) else 0 := coeff_mk _ _

theorem zz71 {q : ℚ} (hq : 0 ≤ q) {B P : Series} {L N : ℕ}
    (hP : ∀ n, L ≤ n → 0 ≤ coeff n P) :
    prefixNorm q (negativeTail B L) N ≤ prefixNorm q (B-P) N := by
  unfold prefixNorm
  apply sum_le_sum
  intro n _
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq n)
  rw [zz0c, map_sub]
  by_cases hn : L ≤ n
  · rw [if_pos hn, abs_of_nonneg (le_max_left _ _)]
    apply max_le (abs_nonneg _)
    have ha := le_abs_self (coeff n P - coeff n B)
    rw [abs_sub_comm] at ha
    linarith only [ha, hP n hn]
  · rw [if_neg hn, abs_zero]
    exact abs_nonneg _

end A262395CertBridge

namespace A262395Cutoff58

open PowerSeries A262395Bivar A262395Euler A262395CertBridge A262395PrefixNorm

noncomputable def responseCoeff58 (j : ℕ) : Series :=
  coeff j (higherResponse baseRoot58 inverse58)

noncomputable def negativeResponseNorm58 (j N : ℕ) : ℝ :=
  (Rat.cast (prefixNorm (1473/2500 : ℚ) (negativeTail (responseCoeff58 j) 0) N) : ℝ)

end A262395Cutoff58

section A262395PositiveResponse

namespace A262395Bivar

open PowerSeries Finset A262395PrefixNorm A262395ExpRemainder
open scoped PowerSeries

/- Bounds by the even and odd parts of the nonnegative expansion in the inverse. -/
noncomputable def positivePart (f : Inner) : Inner := PowerSeries.mk fun i => max 0 (coeff i f)

@[simp] theorem zz0i (f : Inner) (i : ℕ) :
    coeff i (positivePart f) = max 0 (coeff i f) := coeff_mk _ _

private def nonnegative (f : Inner) : Prop := ∀ i, 0 ≤ coeff i f

private theorem zz0f (f : Inner) : nonnegative (positivePart f) :=
  fun i => by rw [zz0i]; exact le_max_left _ _

private theorem zz1q {f g : Inner} (hf : nonnegative f) (hg : nonnegative g) :
    nonnegative (f*g) := fun i => by
  rw [coeff_mul]
  exact sum_nonneg fun j _ => mul_nonneg (hf j.1) (hg j.2)

private theorem zz4v (f : Inner) : f = positivePart f-positivePart (-f) := by
  ext i
  simp only [map_sub, map_neg, zz0i]
  by_cases h : 0 ≤ coeff i f
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
  · have h' := le_of_not_ge h
    rw [max_eq_left h', max_eq_right (neg_nonneg.mpr h'), zero_sub, neg_neg]

private theorem norm_pos_le {q : ℚ} (hq : 0 ≤ q) (N : ℕ) {f g : Inner}
    (hg : nonnegative g) (h : ∀ i, coeff i f ≤ coeff i g) :
    prefixNorm q (positivePart f) N ≤ prefixNorm q g N := by
  unfold prefixNorm
  apply sum_le_sum
  intro i _
  rw [zz0i, abs_of_nonneg (le_max_left _ _), abs_of_nonneg (hg i)]
  exact mul_le_mul_of_nonneg_right (max_le (hg i) (h i)) (pow_nonneg hq i)

private structure Enclosed (q : ℚ) (N : ℕ) (f : Inner) (a b : ℚ) : Prop where
  even : prefixNorm q (positivePart f) N ≤ (a+b)/2
  odd : prefixNorm q (positivePart (-f)) N ≤ (a-b)/2

private theorem enclosed_C {q : ℚ} {N : ℕ} {c : ℚ} (hc : 0 ≤ c) :
    Enclosed q N (C c) c c := by
  have hpos : positivePart (C c) = C c := by
    ext i
    simp only [zz0i, coeff_C]
    split_ifs <;> simp [max_eq_right hc]
  have hneg : positivePart (-(C c : Inner)) = 0 := by
    ext i
    simp only [zz0i, map_neg, map_zero, coeff_C]
    split_ifs <;> simp [max_eq_left (neg_nonpos.mpr hc)]
  constructor
  · rw [hpos, show (c+c)/2 = c by ring, ← mul_one (C c : Inner), zz0l, abs_of_nonneg hc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (zz6q q N) hc
  · rw [hneg, sub_self, zero_div]
    simp [prefixNorm]

private theorem norm_pos_add {q : ℚ} (hq : 0 ≤ q) (N : ℕ) (f g : Inner) :
    prefixNorm q (positivePart (f+g)) N ≤
      prefixNorm q (positivePart f) N + prefixNorm q (positivePart g) N := by
  refine (norm_pos_le hq N (g := positivePart f+positivePart g)
    (fun i => by rw [map_add]; exact add_nonneg (zz0f f i) (zz0f g i)) ?_).trans
    (zz03 hq _ _ _)
  intro i
  simp only [map_add, zz0i]
  exact add_le_add (le_max_right _ _) (le_max_right _ _)

private theorem enclosed_add {q : ℚ} (hq : 0 ≤ q) {N : ℕ}
    {f g : Inner} {a b c d : ℚ} (h : Enclosed q N f a b) (h' : Enclosed q N g c d) :
    Enclosed q N (f+g) (a+c) (b+d) := by
  constructor
  · have hh := norm_pos_add hq N f g
    linarith only [hh, h.even, h'.even]
  · rw [neg_add]
    have hh := norm_pos_add hq N (-f) (-g)
    linarith only [hh, h.odd, h'.odd]

private theorem zz2j {q : ℚ} (hq : 0 ≤ q) {N : ℕ}
    {f g : Inner} {a b c d : ℚ} (h : Enclosed q N f a b) (h' : Enclosed q N g c d) :
    Enclosed q N (f*g) (a*c) (b*d) := by
  let fp := positivePart f
  let fm := positivePart (-f)
  let gp := positivePart g
  let gm := positivePart (-g)
  let p := fp*gp+fm*gm
  let m := fp*gm+fm*gp
  have hp (i : ℕ) : 0 ≤ coeff i p := by
    rw [show p = fp*gp+fm*gm from rfl, map_add]
    exact add_nonneg (zz1q (zz0f f) (zz0f g) i)
      (zz1q (zz0f (-f)) (zz0f (-g)) i)
  have hm (i : ℕ) : 0 ≤ coeff i m := by
    rw [show m = fp*gm+fm*gp from rfl, map_add]
    exact add_nonneg (zz1q (zz0f f) (zz0f (-g)) i)
      (zz1q (zz0f (-f)) (zz0f g) i)
  have he : f*g = p-m := by
    calc
      _ = (fp-fm)*(gp-gm) := congrArg₂ (·*·) (zz4v f) (zz4v g)
      _ = _ := by dsimp [p, m]; ring
  have ha := (zz02 hq fp N).trans h.even
  have hb := (zz02 hq fm N).trans h.odd
  constructor
  · have h0 := norm_pos_le hq N hp (f := f*g) (fun i => by
      rw [he, map_sub]
      linarith only [hm i])
    have hbnd := (zz03 hq (fp*gp) (fm*gm) N).trans (add_le_add
      (zz00 hq ha h.even h'.even) (zz00 hq hb h.odd h'.odd))
    exact (h0.trans hbnd).trans_eq (by ring)
  · have h0 := norm_pos_le hq N hm (f := -(f*g)) (fun i => by
      rw [he, map_neg, map_sub]
      linarith only [hp i])
    have hbnd := (zz03 hq (fp*gm) (fm*gp) N).trans (add_le_add
      (zz00 hq ha h.even h'.odd) (zz00 hq hb h.odd h'.even))
    exact (h0.trans hbnd).trans_eq (by ring)

private theorem enclosed_sum {q : ℚ} (hq : 0 ≤ q) {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Inner) (a b : ι → ℚ) (h : ∀ i ∈ s, Enclosed q N (f i) (a i) (b i)) :
    Enclosed q N (∑ i ∈ s, f i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (enclosed_C (q := q) (N := N) (c := 0) le_rfl)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact enclosed_add hq (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem enclosed_pow {q : ℚ} (hq : 0 ≤ q) {N n : ℕ}
    {f : Outer} {a b : Inner}
    (h : ∀ i < n, Enclosed q N (coeff i f) (coeff i a) (coeff i b))
    (k i : ℕ) (hi : i < n) : Enclosed q N (coeff i (f^k)) (coeff i (a^k)) (coeff i (b^k)) := by
  induction k generalizing i with
  | zero =>
    by_cases hz : i = 0
    · subst i
      simpa only [pow_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_one, map_one]
        using (enclosed_C (q := q) (N := N) (c := 1) zero_le_one)
    · simpa only [pow_zero, coeff_one, if_neg hz, map_zero]
        using (enclosed_C (q := q) (N := N) (c := 0) le_rfl)
  | succ k ih =>
    simp only [pow_succ, coeff_mul]
    apply enclosed_sum hq
    intro j hj
    have hij := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    exact zz2j hq (ih _ (by omega)) (h _ (by omega))

private theorem enclosed_remainder {q : ℚ} (hq : 0 ≤ q) {N n : ℕ}
    {f : Outer} {a b : Inner} (hf : constantCoeff f = 0)
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (h : ∀ i < n, Enclosed q N (coeff i f) (coeff i a) (coeff i b)) :
    Enclosed q N (coeff n (expAt f-1-f)) (coeff n (expAt a-1-a)) (coeff n (expAt b-1-b)) := by
  rw [zz0n hf, zz0n ha, zz0n hb]
  simp only [map_sum]
  apply enclosed_sum hq
  intro k _
  simp only [expMonom, coeff_C_mul, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  apply zz2j hq (enclosed_C (by positivity))
  simp only [pow_succ _ (k+1), coeff_mul]
  apply enclosed_sum hq
  intro i hi
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  by_cases hi₁ : i.1 = 0
  · have zeroCoeff {R : Type} [CommRing R] {s : R⟦X⟧}
        (hs : constantCoeff s = 0) : coeff 0 (s^(k+1)) = 0 := by
      simp [coeff_zero_eq_constantCoeff_apply, hs]
    simpa only [hi₁, zeroCoeff hf, zeroCoeff ha, zeroCoeff hb, zero_mul, map_zero]
      using (enclosed_C (q := q) (N := N) (c := 0) le_rfl)
  by_cases hi₂ : i.2 = 0
  · simpa only [hi₂, coeff_zero_eq_constantCoeff_apply, hf, ha, hb, mul_zero, map_zero]
      using (enclosed_C (q := q) (N := N) (c := 0) le_rfl)
  exact zz2j hq (enclosed_pow hq h (k+1) _ (by omega)) (h _ (by omega))

private theorem zz6n {q : ℚ} (hq : 0 ≤ q) {N : ℕ} {f p : Inner}
    {A B K L : ℚ} (ha : Enclosed q N f A B) (hk : Enclosed q N p K L) (n : ℕ) :
    Enclosed q N (coeff n (response f p)) (coeff n (response A K)) (coeff n (response B L)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [congrArg (coeff n) (response_eq f p), congrArg (coeff n) (response_eq A K),
      congrArg (coeff n) (response_eq B L)]
    simp only [map_add, coeff_C_mul]
    apply enclosed_add hq
    · simp only [coeff_X]
      split_ifs
      · simpa only [mul_one] using ha
      · simpa only [mul_zero, map_zero] using (enclosed_C (q := q) (N := N) (c := 0) le_rfl)
    · exact zz2j hq hk (enclosed_remainder hq (zz0b _ _)
        (zz0b _ _) (zz0b _ _) ih)

theorem zz7p {A K : ℚ} (hA : 0 ≤ A) (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ coeff n (response A K) := by
  have h0 {c : ℚ} (hc : 0 ≤ c) : Enclosed 0 0 (0 : Inner) c c := by
    constructor
    · rw [show (c+c)/2 = c by ring]
      simpa only [prefixNorm, sum_range_zero] using hc
    · simp [prefixNorm]
  have h := (zz6n le_rfl (h0 hA) (h0 hK) n).even
  simp [prefixNorm] at h
  linarith only [h]

noncomputable def scalarPositiveResponse (k : ℚ) : Inner :=
  perturbationSeries k - C (1/2)*X

private theorem beta_coeff_one {R : Type*} [CommRing R] [Algebra ℚ R] (k : R) :
    coeff 1 (perturbationSeries k - C (half R)*X) = k*half R := by
  rw [perturbationSeries, map_sub, zz20, coeff_C_mul, coeff_one_X, mul_one]
  ring

/-- Only products with an odd number of negative factors can contribute to a negative term. -/
theorem zz2a {q : ℚ} (hq : 0 ≤ q) (N j : ℕ) {b k : Inner}
    (hk : (1-b)*k=b) {P T : ℚ}
    (hP : prefixNorm q (positivePart k) N ≤ P)
    (hT : prefixNorm q (positivePart (-k)) N ≤ T) :
    prefixNorm q (positivePart (-coeff (j+2) (higherResponse b k))) N ≤
      (coeff (j+1) (scalarPositiveResponse (P+T))-coeff (j+1) (scalarPositiveResponse (P-T))) /
        (4*((j+2:ℕ):ℚ)) := by
  have hK : Enclosed q N k (P+T) (P-T) := by
    constructor
    · rw [show (P+T+(P-T))/2 = P by ring]
      exact hP
    · rw [show (P+T-(P-T))/2 = T by ring]
      exact hT
  have hHalf : Enclosed q N (C (1/2)) (1/2) (1/2) := enclosed_C (by norm_num)
  have hOne : Enclosed q N (1 : Inner) 1 1 := by simpa only [map_one] using
    (enclosed_C (q := q) (N := N) (c := 1) zero_le_one)
  let f := perturbationSeries k - C (half Inner)*X
  have hβ : Enclosed q N (coeff (j+1) f)
      (coeff (j+1) (scalarPositiveResponse (P+T))) (coeff (j+1) (scalarPositiveResponse (P-T))) := by
    by_cases h : j = 0
    · subst j
      change Enclosed q N (coeff 1 f)
        (coeff 1 (scalarPositiveResponse (P+T))) (coeff 1 (scalarPositiveResponse (P-T)))
      have hHalfQ : half ℚ = 1/2 := by simp [half]
      have hScalar (k : ℚ) : coeff 1 (scalarPositiveResponse k) = k*(1/2) := by
        simpa only [scalarPositiveResponse, hHalfQ] using beta_coeff_one k
      have hf : coeff 1 f = k*C (1/2) := by
        change coeff 1 (perturbationSeries k - C (half Inner)*X) = _
        rw [beta_coeff_one, half_inner]
      rw [hf, hScalar (P+T), hScalar (P-T)]
      exact zz2j hq hK hHalf
    · simp only [f, scalarPositiveResponse, perturbationSeries, half,
        Algebra.algebraMap_self, RingHom.id_apply, map_sub, coeff_C_mul, coeff_X,
        if_neg (show j+1 ≠ 1 by omega), mul_zero, sub_zero]
      exact zz6n hq (zz2j hq (enclosed_add hq hOne hK) hHalf) hK (j+1)
  let c : ℚ := 1/(2*((j+2:ℕ):ℚ))
  have hβ' := zz2j hq (enclosed_C (q := q) (N := N) (c := c) (by dsimp [c]; positivity)) hβ
  rw [higherResponse_coeff, freeResponse_coeff hk]
  exact hβ'.odd.trans_eq (by unfold c; ring)


end A262395Bivar

namespace A262395Bivar

open PowerSeries Finset A262395PrefixNorm
open scoped PowerSeries

private theorem zz7j {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    0 ≤ coeff (j+1) (scalarPositiveResponse (a+b)) -
      coeff (j+1) (scalarPositiveResponse a) := by
  have h := zz2a (q := 0) le_rfl 0 j
    (b := 0) (k := 0) (by simp) (P := a+b/2) (T := b/2)
    (by simp only [prefixNorm, sum_range_zero]; positivity)
    (by simp only [prefixNorm, sum_range_zero]; positivity)
  rw [show a+b/2+b/2 = a+b by ring, show a+b/2-b/2 = a by ring] at h
  have hDen : (0 : ℚ) < 4*((j+2:ℕ):ℚ) := by positivity
  simpa only [zero_mul] using
    (le_div_iff₀ hDen).mp ((zz02 (q := 0) le_rfl _ _).trans h)

private theorem scalar_coeff_one (k : ℚ) :
    coeff 1 (scalarPositiveResponse k) = k/2 := by
  rw [scalarPositiveResponse, perturbationSeries, map_sub, zz20,
    coeff_C_mul, coeff_one_X, mul_one]
  norm_num [half]
  ring

private theorem zz46 {w : Inner} (hw : constantCoeff w = 0)
    {n k : ℕ} (hn : n < k) : coeff n (w^k) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hw) k) n hn

private theorem zz7c (k : ℚ) :
    coeff 2 (scalarPositiveResponse k) = k*((1+k)/2)^2/2 := by
  let a := (1+k)/2
  change coeff 2 (scalarPositiveResponse k) = k*a^2/2
  let w := perturbationSeries k
  have hw : constantCoeff w = 0 := zz0b _ _
  have h1 : coeff 1 w = a := by
    dsimp [w, perturbationSeries, a, half]
    rw [zz20]
    simp [div_eq_mul_inv]
  have h2 : coeff 2 (w^2) = a^2 := by
    rw [pow_two, coeff_mul,
      show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} by decide]
    simp [hw, h1, pow_two]
  have hW := congrArg (coeff 2) (response_eq ((1+k)*half ℚ) k)
  change coeff 2 w = coeff 2 (C ((1+k)*half ℚ)*X+C k*(expAt w-1-w)) at hW
  rw [map_add, coeff_C_mul, coeff_C_mul, coeff_X, if_neg (by decide : (2:ℕ) ≠ 1),
    mul_zero, zero_add, zz0n hw, map_sum, sum_eq_single 0] at hW
  · rw [scalarPositiveResponse, map_sub, coeff_C_mul, coeff_X, if_neg (by decide : (2:ℕ) ≠ 1),
      mul_zero, sub_zero]
    change coeff 2 w = _
    rw [hW, expMonom, coeff_C_mul]
    norm_num [h2]
    ring
  · intro i _ hi
    rw [expMonom, coeff_C_mul, zz46 hw (by omega : 2 < i+2), mul_zero]
  · simp

private theorem scalar_coeff_three (k : ℚ) :
    coeff 3 (scalarPositiveResponse k) =
      k*(((1+k)/2)*(k*((1+k)/2)^2/2)+((1+k)/2)^3/6) := by
  let a := (1+k)/2
  change coeff 3 (scalarPositiveResponse k) = k*(a*(k*a^2/2)+a^3/6)
  let w := perturbationSeries k
  have hw : constantCoeff w = 0 := zz0b _ _
  have h1 : coeff 1 w = a := by
    dsimp [w, perturbationSeries, a, half]
    rw [zz20]
    simp [div_eq_mul_inv]
  have h2 : coeff 2 w = k*a^2/2 := by
    simpa [scalarPositiveResponse, w, coeff_C_mul, coeff_X] using zz7c k
  have h22 : coeff 2 (w^2) = a^2 := by
    rw [pow_two, coeff_mul,
      show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} by decide]
    simp [hw, h1, pow_two]
  have h3sq : coeff 3 (w^2) = 2*a*(k*a^2/2) := by
    rw [pow_two, coeff_mul,
      show Finset.HasAntidiagonal.antidiagonal (3 : ℕ) = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
    simp [hw, h1, h2]
    ring
  have h3cube : coeff 3 (w^3) = a^3 := by
    rw [show w^3 = w^2*w from pow_succ w 2, coeff_mul,
      show Finset.HasAntidiagonal.antidiagonal (3 : ℕ) = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
    simp [hw, h1, h22, zz46 hw (by decide : 1 < 2)]
    ring
  have hW := congrArg (coeff 3) (response_eq ((1+k)*half ℚ) k)
  change coeff 3 w = coeff 3 (C ((1+k)*half ℚ)*X+C k*(expAt w-1-w)) at hW
  rw [map_add, coeff_C_mul, coeff_C_mul, coeff_X, if_neg (by decide : (3:ℕ) ≠ 1),
    mul_zero, zero_add, zz0n hw, map_sum, show 3+1=2+2 by decide, sum_range_add] at hW
  have hz : (∑ i ∈ range 2, coeff 3 (expMonom w (2+i+2))) = 0 :=
    sum_eq_zero fun i _ => by
      rw [expMonom, coeff_C_mul, zz46 hw (by omega : 3 < 2+i+2), mul_zero]
  rw [hz, add_zero] at hW
  rw [scalarPositiveResponse, map_sub, coeff_C_mul, coeff_X, if_neg (by decide : (3:ℕ) ≠ 1),
    mul_zero, sub_zero]
  change coeff 3 w = _
  have hSum : (∑ i ∈ range 2, coeff 3 (expMonom w (i+2))) =
      (1/2)*coeff 3 (w^2)+(1/6)*coeff 3 (w^3) := by
    calc
      _ = coeff 3 (expMonom w (0+2))+coeff 3 (expMonom w (1+2)) := by
        rw [show (2:ℕ) = 1+1 by decide, sum_range_succ, sum_range_one]
      _ = _ := by norm_num [expMonom, coeff_C_mul]
  rw [hW, hSum, h3sq, h3cube]
  ring

private abbrev responseY : ℚ := (9/8)*(1651/10000)
private abbrev responseHigh : ℚ := 1583/1000
private abbrev responseLow : ℚ := 721/1000

private noncomputable def scalarMass (k : ℚ) (j : ℕ) : ℚ :=
  coeff (j+1) (scalarPositiveResponse k) * responseY^(j+1)

private theorem scalar_lower : (777/10000 : ℚ) ≤ ∑ j ∈ range 3, scalarMass responseLow j := by
  norm_num [sum_range_succ, scalarMass, scalar_coeff_one, zz7c, scalar_coeff_three]

/-- Bound the odd portion using a single tilted value and three lower terms. -/
theorem zz4j
    (hMass : ∀ N > 1, (∑ j ∈ range N,
      coeff j (scalarPositiveResponse responseHigh)*responseY^j) ≤ 348/1000-responseY/2)
    (K : ℕ) :
    (∑ j ∈ range K, (coeff (j+1) (scalarPositiveResponse responseHigh) -
       coeff (j+1) (scalarPositiveResponse responseLow)) * responseY^(j+1)) ≤
       348/1000-responseY/2-777/10000 := by
  let F j := scalarMass responseHigh j - scalarMass responseLow j
  have hF (j : ℕ) : 0 ≤ F j := by
    have h := zz7j (a := 721/1000) (b := 862/1000) (by norm_num) (by norm_num) j
    rw [show (721/1000 : ℚ)+862/1000 = responseHigh by norm_num] at h
    dsimp only [F, scalarMass]
    rw [← sub_mul]
    exact mul_nonneg h (by positivity)
  have hL (j : ℕ) : 0 ≤ scalarMass responseLow j := by
    have h := zz7j (a := 0) (b := responseLow) le_rfl (by norm_num) j
    have hzero : scalarPositiveResponse 0 = 0 := by
      have hz := response_eq ((1+(0:ℚ))*half ℚ) 0
      unfold scalarPositiveResponse perturbationSeries
      rw [hz]
      simp [half]
    rw [zero_add, hzero, map_zero, sub_zero] at h
    exact mul_nonneg h (by positivity)
  have hU := hMass (K+3+1) (by omega)
  rw [sum_range_succ'] at hU
  have hZero : coeff 0 (scalarPositiveResponse responseHigh) = 0 := by
    simp [scalarPositiveResponse, coeff_zero_eq_constantCoeff_apply, perturbationSeries]
  rw [hZero, zero_mul, add_zero] at hU
  calc
    _ = ∑ j ∈ range K, F j := by
      refine sum_congr rfl fun j _ => ?_
      simp only [F, scalarMass, sub_mul]
    _ ≤ ∑ j ∈ range (K+3), F j :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun j _ _ => hF j
    _ ≤ _ := by
      have hLower := scalar_lower.trans <| sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr (by omega : 3 ≤ K+3)) fun j _ _ => hL j
      simp only [F, sum_sub_distrib]
      change (∑ j ∈ range (K+3), scalarMass responseHigh j) ≤ _ at hU
      linarith only [hU, hLower]


end A262395Bivar

end A262395PositiveResponse

namespace A262395Cutoff58

open PowerSeries Finset A262395Euler A262395PrefixNorm A262395CertBridge A262395Bivar A262395ExpRemainder
open scoped PowerSeries


private theorem zz3f (B J : Series) (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (negativeTail B 0) N ≤
      prefixNorm (1473/2500 : ℚ) (negativeTail J 0) N + prefixNorm (1473/2500 : ℚ) (B-J) N := by
  unfold prefixNorm
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [zz0c, zz0c, if_pos (Nat.zero_le i), if_pos (Nat.zero_le i),
    abs_of_nonneg (le_max_left _ _), abs_of_nonneg (le_max_left _ _), map_sub, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) _)
  apply max_le
  · exact add_nonneg (le_max_left _ _) (abs_nonneg _)
  · have h1 := le_max_right (0 : ℚ) (-coeff i J)
    have h2 := neg_le_abs (coeff i B-coeff i J)
    linarith only [h1,h2]

private theorem zz08 (f : Series) :
    positivePart f = negativeTail (-f) 0 := by
  ext i
  simp only [zz0i, zz0c, Nat.zero_le, if_true, map_neg, neg_neg]

end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries A262395Euler A262395PrefixNorm A262395CertBridge A262395Dres
open A262395FixedPointData A262395Cutoff58MajorantKernelPilot
open scoped PowerSeries


private theorem zz7f (p : A262395Euler.Series) (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (negativeTail (unscale (1473/2500 : ℚ) p) 0) N = prefixNorm 1 (negativeTail p 0) N := by
  have he : rescale (1473/2500 : ℚ) (negativeTail (unscale (1473/2500 : ℚ) p) 0) = negativeTail p 0 := by
    ext n
    simp only [coeff_rescale, zz0c, Nat.zero_le, if_true, unscale]
    have hq : 0 ≤ (1473/2500 : ℚ)^n := by positivity
    rw [mul_max_of_nonneg _ _ hq, mul_zero, ← mul_neg, ← mul_assoc, ← mul_pow]
    norm_num
  rw [← zz0d (by norm_num : 0 ≤ (1473/2500 : ℚ)), he]

private theorem negative_values {s : ℚ} (hs : 0 < s) (xs : List ℤ) :
    negativeTail (values s xs) 0 = values s (negativeList xs) := by
  ext i
  have hm : (negativeList xs).getD i 0 = max 0 (-xs.getD i 0) := by
    simpa [negativeList] using (List.getD_map xs (0 : ℤ) (fun x => max 0 (-x)) (n := i))
  rw [zz0c, if_pos (Nat.zero_le i), zz01, zz01, hm]
  let x := xs.getD i 0
  change max 0 (-((x : ℚ)/s)) = (max 0 (-x) : ℤ)/s
  by_cases hx : 0 ≤ x
  · have hX : (0 : ℚ) ≤ x := by exact_mod_cast hx
    rw [max_eq_left (neg_nonpos.mpr hx), max_eq_left (neg_nonpos.mpr (div_nonneg hX hs.le))]
    norm_num
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hX : (x : ℚ) ≤ 0 := by exact_mod_cast hx'
    rw [max_eq_right (neg_nonneg.mpr hx'), max_eq_right (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hX hs.le)),
      Int.cast_neg, neg_div]

private theorem values_jMinus : values A262395Cutoff58MajorantKernelPilot.denominator jMinus = values A262395Cutoff58MajorantKernelPilot.denominator j-1 := by
  ext i
  rw [map_sub, zz01, zz01, coeff_one]
  cases i with
  | zero =>
      rw [show jMinus.getD 0 0 = 0 by rfl, show j.getD 0 0 = (A262395Cutoff58MajorantKernelPilot.denominator : ℤ) by rfl]
      norm_num [A262395Cutoff58MajorantKernelPilot.denominator]
  | succ i =>
      have hj : j = (A262395Cutoff58MajorantKernelPilot.denominator : ℤ) :: j.drop 1 := rfl
      have hi : jMinus.getD (i+1) 0 = j.getD (i+1) 0 := by
        change (j.drop 1).getD i 0 = j.getD (i+1) 0
        exact (congrArg (fun xs : List ℤ => xs.getD (i+1) 0) hj).symm
      have h : i + 1 ≠ 0 := by omega
      simp only [List.getD_eq_getElem?_getD] at hi
      simp only [List.getD_eq_getElem?_getD, h, if_false, sub_zero, hi]

private theorem zz24 : inversePolynomial58-1 = unscale (1473/2500 : ℚ) (values A262395Cutoff58MajorantKernelPilot.denominator jMinus) := by
  rw [values_jMinus]
  unfold inversePolynomial58 Witness.J
  change unscale (1473/2500 : ℚ) (values A262395Cutoff58MajorantKernelPilot.denominator j)-1 = unscale (1473/2500 : ℚ) (values A262395Cutoff58MajorantKernelPilot.denominator j-1)
  rw [unscale, unscale, map_sub, map_one]

theorem zz33 (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (negativeTail (inversePolynomial58-1) 0) N ≤ 43032/100000 := by
  rw [zz24, zz7f, negative_values (by decide)]
  apply (zz09 _ (by decide) _ N).trans
  rw [div_le_div_iff₀ (by decide : (0 : ℚ) < A262395Cutoff58MajorantKernelPilot.denominator) (by norm_num : (0 : ℚ) < 100000)]
  exact_mod_cast negativeInverseBound

private theorem zz32 (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (A262395Bivar.positivePart (inversePolynomial58-1)) N ≤
      1151374/1000000 := by
  have hn : -(values A262395Cutoff58MajorantKernelPilot.denominator jMinus) =
      values A262395Cutoff58MajorantKernelPilot.denominator (jMinus.map fun x => -x) := by
    ext i
    rw [map_neg, zz01, zz01]
    have h := List.getD_map jMinus (0 : ℤ) (fun x => -x) (n := i)
    rw [show (jMinus.map fun x => -x).getD i 0 = -jMinus.getD i 0 by simpa using h, Int.cast_neg, neg_div]
  rw [zz08, zz24]
  rw [show -(unscale (1473/2500 : ℚ) (values A262395Cutoff58MajorantKernelPilot.denominator jMinus)) =
      unscale (1473/2500 : ℚ) (-(values A262395Cutoff58MajorantKernelPilot.denominator jMinus)) by
        simp [unscale], hn, zz7f, negative_values (by decide)]
  apply (zz09 _ (by decide) _ N).trans
  rw [div_le_div_iff₀ (by decide : (0 : ℚ) < A262395Cutoff58MajorantKernelPilot.denominator)
    (by norm_num : (0 : ℚ) < 1000000)]
  exact_mod_cast positiveInverseBound

theorem zz30 (hRound : ∀ n ≤ 239, rounding28 g n = true) (N : ℕ) :
    prefixNorm (1473/2500 : ℚ) (A262395Bivar.positivePart inverse58) N ≤ 1152/1000 ∧
    prefixNorm (1473/2500 : ℚ) (A262395Bivar.positivePart (-inverse58)) N ≤ 431/1000 := by
  let J := inversePolynomial58-1
  have he := inverse58_error hRound N
  change prefixNorm (1473/2500 : ℚ) (inverse58-J) N ≤ 596/1000000 at he
  have hp := zz3f (-inverse58) (-J) N
  rw [← zz08, ← zz08,
    show -inverse58- -J = -(inverse58-J) by ring, zz1b] at hp
  rw [zz08 (-inverse58), neg_neg]
  exact ⟨hp.trans ((add_le_add (zz32 N) he).trans (by norm_num)),
    (zz3f inverse58 J N).trans
      ((add_le_add (zz33 N) he).trans (by norm_num))⟩

end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries Finset A262395Euler A262395FormalExp A262395PrefixNorm A262395ExpRemainder A262395Dres
open scoped PowerSeries

def expRemainderCap (x : ℚ) : ℚ :=
  (∑ j ∈ range 3, scalarExpTerm x (j+2)) + 2*scalarExpTerm x 5

private theorem factorial_ge_dyadic (j : ℕ) : 120*2^j ≤ (5+j).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 5+(j+1) = (5+j)+1 by omega, Nat.factorial_succ, pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right 2 ih).trans (by
      rw [mul_comm (5+j+1)]
      exact Nat.mul_le_mul_left _ (by omega))

private theorem scalarExp_tail5 {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) (j : ℕ) :
    scalarExpTerm x (5+j) ≤ scalarExpTerm x 5*(1/2)^j := by
  have hNum : x^(5+j) ≤ x^5 := by
    rw [pow_add]
    have hj : x^j ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hx hx' j
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hj (pow_nonneg hx 5)
  have hDen : (120 : ℚ)*2^j ≤ ((5+j).factorial : ℚ) := by exact_mod_cast factorial_ge_dyadic j
  unfold scalarExpTerm
  calc
    _ ≤ x^5/((5+j).factorial : ℚ) := div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ x^5/((120 : ℚ)*2^j) := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = _ := by
      rw [div_pow, one_pow]
      have hPow : (2 : ℚ)^j ≠ 0 := by positivity
      norm_num [Nat.factorial]
      field_simp [hPow]

private theorem scalarExp_remainder5 {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) (N : ℕ) :
    (∑ j ∈ range N, scalarExpTerm x (j+2)) ≤ expRemainderCap x := by
  have hpad : (∑ j ∈ range N, scalarExpTerm x (j+2)) ≤
      ∑ j ∈ range (3+N), scalarExpTerm x (j+2) := by
    apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
    intro j _ _
    unfold scalarExpTerm
    positivity
  refine hpad.trans ?_
  rw [sum_range_add, expRemainderCap]
  apply add_le_add le_rfl
  calc
    _ = ∑ j ∈ range N, scalarExpTerm x (5+j) := by
      apply sum_congr rfl
      intro j _
      rw [show 3+j+2 = 5+j by omega]
    _ ≤ ∑ j ∈ range N, scalarExpTerm x 5*(1/2)^j :=
      sum_le_sum fun j _ => scalarExp_tail5 hx hx' j
    _ ≤ _ := by
      rw [← mul_sum, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (zz1n (by norm_num) (by norm_num) N)
        (by unfold scalarExpTerm; positivity)

/-- Five exponential terms suffice for the scalar supersolution at .348. -/
theorem zz5t {q x : ℚ} (hq : 0 ≤ q) (hx : 0 ≤ x) (hx' : x ≤ 1)
    {v : Series} (hv : constantCoeff v = 0) (N : ℕ) (hNorm : prefixNorm q v N ≤ x) :
    prefixNorm q (formalExp v-1-v) N ≤ expRemainderCap x := by
  have hS : (∑ k ∈ range (N+2), expTerm v k) = 1+v+∑ k ∈ range N, expTerm v (k+2) := by
    rw [sum_range_succ', sum_range_succ']
    simp only [expTerm, pow_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, inv_one, map_one, one_mul, pow_one]
    ring
  have hT := zz0w hv (N+2)
  rw [hS] at hT
  have hEq : prefixNorm q (formalExp v-1-v) N = prefixNorm q (∑ k ∈ range N, expTerm v (k+2)) N := by
    apply sum_congr rfl
    intro i hi
    have hh := hT i (by have := mem_range.mp hi; omega)
    simp only [map_add, map_sub] at hh ⊢
    have he : coeff i (formalExp v)-coeff i (1 : Series)-coeff i v =
        coeff i (∑ k ∈ range N, expTerm v (k+2)) := by linarith only [hh]
    rw [he]
  rw [hEq]
  refine (zz2g hq _ _ _).trans ?_
  refine (sum_le_sum fun k _ => ?_).trans (scalarExp_remainder5 hx hx' N)
  have hxk : (0 : ℚ) ≤ (k+2).factorial := by positivity
  rw [expTerm, zz0l, abs_of_nonneg (inv_nonneg.mpr hxk),
    scalarExpTerm, div_eq_mul_inv, mul_comm (x^(k+2))]
  exact mul_le_mul_of_nonneg_left (zz1i hq hx v N (k+2) hNorm) (inv_nonneg.mpr hxk)


end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries Finset A262395Euler A262395Bivar A262395FormalExp
open A262395PrefixNorm A262395ExpRemainder A262395SeriesPrefix A262395RenewalScalar A262395CertBridge
open scoped PowerSeries

private def majorK : ℚ := 1583/1000
private def majorA : ℚ := 2583/2000
private def majorY : ℚ := (9/8)*(1651/10000)
private def majorV : ℚ := 348/1000

private noncomputable def scalar58 : Series := response majorA majorK
private noncomputable def scalarBeta58 : Series := scalar58 - C (1/2)*X

private noncomputable def step58 (v : Series) : Series :=
  C majorA*X + C majorK*(formalExp v-1-v)

private theorem zz76 : 0 ≤ majorY := by norm_num [majorY]
private theorem majorV_nonneg : 0 ≤ majorV := by norm_num [majorV]
private theorem majorV_le_one : majorV ≤ 1 := by norm_num [majorV]
private theorem zz78 : 0 ≤ majorA := by norm_num [majorA]
private theorem zz77 : 0 ≤ majorK := by norm_num [majorK]

private theorem scalar58_const : constantCoeff scalar58 = 0 := zz0b _ _
private theorem scalar58_eq : scalar58 = step58 scalar58 := response_eq _ _

private theorem exp_remainder_agree {u v : Series} {n : ℕ}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) (h : Agree n u v) :
    Agree (n+1) (formalExp u-1-u) (formalExp v-1-v) := by
  intro i hi
  change coeff i (expAt u-1-u) = coeff i (expAt v-1-v)
  rw [zz0n hu, zz0n hv, map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have hGeom : (X : Series) ∣ ∑ k ∈ range (j+2), u^k*v^(j+2-1-k) := by
    apply X_dvd_iff.mpr
    rw [map_sum]
    refine sum_eq_zero fun k _ => ?_
    by_cases h0 : k = 0
    · subst k
      simp [hv]
    · simp [hu, hv, zero_pow h0]
  have hDvd : (X : Series)^(n+1) ∣ u^(j+2)-v^(j+2) := by
    rw [← geom_sum₂_mul, pow_succ']
    exact mul_dvd_mul hGeom (agree_iff.mp h)
  have hh := sub_eq_zero.mp (by simpa only [map_sub] using X_pow_dvd_iff.mp hDvd i hi)
  rw [expMonom, expMonom, coeff_C_mul, coeff_C_mul, hh]

private theorem X_norm_exact (q : ℚ) {N : ℕ} (hN : 1 < N) : prefixNorm q (X : Series) N = q := by
  rw [prefixNorm, sum_eq_single_of_mem 1 (mem_range.mpr hN)]
  · simp [coeff_one_X]
  · intro i _ hi
    simp [coeff_X, hi]

private theorem X_norm_le {q : ℚ} (hq : 0 ≤ q) (N : ℕ) : prefixNorm q (X : Series) N ≤ q := by
  by_cases hN : 1 < N
  · rw [X_norm_exact q hN]
  · have hZero : prefixNorm q (X : Series) N = 0 := by
      apply sum_eq_zero
      intro i hi
      have hi' := mem_range.mp hi
      simp [coeff_X, show i ≠ 1 by omega]
    rwa [hZero]

private theorem step58_norm {v : Series} (hv : constantCoeff v = 0) (N : ℕ)
    (hN : prefixNorm majorY v N ≤ majorV) : prefixNorm majorY (step58 v) N ≤ majorV := by
  have h := zz5t zz76 majorV_nonneg majorV_le_one hv N hN
  have hX := X_norm_le zz76 N
  unfold step58
  apply (zz03 zz76 _ _ N).trans
  rw [zz0l, zz0l, abs_of_nonneg zz78, abs_of_nonneg zz77]
  calc
    _ ≤ majorA*majorY+majorK*expRemainderCap majorV :=
      add_le_add (mul_le_mul_of_nonneg_left hX zz78) (mul_le_mul_of_nonneg_left h zz77)
    _ ≤ _ := by decide +kernel

private theorem scalar58_norm (N : ℕ) : prefixNorm majorY scalar58 N ≤ majorV := by
  let orbit (j : ℕ) := step58^[j] 0
  have hs (j : ℕ) : orbit (j+1) = step58 (orbit j) := Function.iterate_succ_apply' _ _ _
  have hc (j : ℕ) : constantCoeff (orbit j) = 0 := by
    induction j with
    | zero => simp [orbit]
    | succ j hj => rw [hs]; simp [step58, hj, zz10 hj]
  have hN (j : ℕ) : prefixNorm majorY (orbit j) N ≤ majorV := by
    induction j with
    | zero => simpa [orbit, prefixNorm] using majorV_nonneg
    | succ j hj => rw [hs]; exact step58_norm (hc j) N hj
  have hAg (j : ℕ) : Agree j (orbit j) scalar58 := by
    induction j with
    | zero => intro i hi; omega
    | succ j hj =>
      rw [hs]
      intro i hi
      have h := exp_remainder_agree (hc j) scalar58_const hj i hi
      conv_rhs => rw [scalar58_eq]
      simp only [step58, map_add, coeff_C_mul, h]
  refine (le_of_eq ?_).trans (hN N)
  apply sum_congr rfl
  intro i hi
  rw [hAg N i (mem_range.mp hi)]

private theorem scalar58_nonneg (n : ℕ) : 0 ≤ coeff n scalar58 :=
  zz7p zz78 zz77 n

private theorem zz4x (q : ℚ) (f : Series) (hf : ∀ n, 0 ≤ coeff n f) (N : ℕ) :
    prefixNorm q f N = ∑ n ∈ range N, coeff n f*q^n := by
  simp only [prefixNorm, abs_of_nonneg (hf _)]

private theorem beta_mass58 {N : ℕ} (hN : 1 < N) :
    (∑ j ∈ range N, coeff j scalarBeta58*majorY^j) ≤ majorV-majorY/2 := by
  have hX := X_norm_exact majorY hN
  have hNX (n : ℕ) : 0 ≤ coeff n (X : Series) := by rw [coeff_X]; split_ifs <;> norm_num
  rw [zz4x _ _ hNX] at hX
  have hV := scalar58_norm N
  rw [zz4x _ _ scalar58_nonneg] at hV
  simp only [scalarBeta58, map_sub, coeff_C_mul, sub_mul, sum_sub_distrib]
  simp_rw [mul_assoc]
  rw [← mul_sum, hX]
  linarith only [hV]

private theorem tilted_sqrt (j : ℕ) :
    Real.sqrt (j+2:ℕ)/2 ≤ (703/1000 : ℝ)*(9/8 : ℝ)^(j+1) := by
  have hSquare (i : ℕ) : ((i : ℝ)+2)/4 ≤ ((703/1000 : ℝ)*(9/8 : ℝ)^(i+1))^2 := by
    by_cases hi : i < 2
    · interval_cases i <;> norm_num
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    subst i
    rw [Nat.add_comm]
    clear hi
    induction k with
    | zero => norm_num
    | succ k ih =>
      have he : k.succ+2+1 = (k+2+1)+1 := by omega
      rw [he, pow_succ]
      push_cast at ih ⊢
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      calc
        _ ≤ (81/64 : ℝ)*(((k : ℝ)+2+2)/4) := by linarith only [hk]
        _ ≤ (81/64 : ℝ)*((703/1000 : ℝ)*(9/8 : ℝ)^(k+2+1))^2 :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (j+2:ℕ))]
  push_cast
  norm_num only [show (2:ℝ)^2 = 4 by norm_num]
  exact hSquare j

/-- A single bound for the weighted negative norms from the quadratic term onwards. -/
theorem zz4l
    (hP : ∀ N, prefixNorm (1473/2500 : ℚ) (positivePart inverse58) N ≤ 1152/1000)
    (hT : ∀ N, prefixNorm (1473/2500 : ℚ) (positivePart (-inverse58)) N ≤ 431/1000) (N K : ℕ) :
    (∑ j ∈ range K, negativeResponseNorm58 (j+2) N *
      (scale (j+2)*(1651/10000 : ℝ)^(j+1))) ≤ 624/10000 := by
  let B (j : ℕ) : ℝ :=
    ((coeff (j+1) (scalarPositiveResponse (1583/1000)) -
      coeff (j+1) (scalarPositiveResponse (721/1000)) : ℚ) : ℝ)
  let Y : ℝ := 1651/10000
  let Z : ℝ := (9/8)*Y
  have hY : 0 ≤ Y := by norm_num [Y]
  have hHigh : scalarPositiveResponse (1583/1000) = scalarBeta58 := by
    norm_num [scalarPositiveResponse, perturbationSeries, half, scalarBeta58, scalar58, majorK, majorA]
  have hN := zz4j (fun L hL => by rw [hHigh]; exact beta_mass58 hL) K
  have hSum : (∑ j ∈ range K, B j*Z^(j+1)) ≤ 348/1000-Z/2-777/10000 := by
    change (∑ j ∈ range K, (coeff (j+1) (scalarPositiveResponse (1583/1000)) -
      coeff (j+1) (scalarPositiveResponse (721/1000))) * ((9/8 : ℚ)*(1651/10000))^(j+1)) ≤
      348/1000-((9/8 : ℚ)*(1651/10000))/2-777/10000 at hN
    simpa only [B, Z, Y, Rat.cast_sum, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hN
  have hSum' : (∑ j ∈ range K, (703/2000 : ℝ)*B j*Z^(j+1)) ≤ 624/10000 := by
    rw [show (∑ j ∈ range K, (703/2000 : ℝ)*B j*Z^(j+1)) =
      (703/2000 : ℝ)*(∑ j ∈ range K, B j*Z^(j+1)) by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
    norm_num [Z, Y] at hSum ⊢
    linarith only [hSum]
  refine (sum_le_sum fun j _ => ?_).trans hSum'
  have hTerm : negativeResponseNorm58 (j+2) N ≤ B j/(4*((j+2:ℕ):ℝ)) := by
    have h := zz2a (by norm_num) N j zz60 (hP N) (hT N)
    rw [zz08, neg_neg,
      show (1152/1000:ℚ)+431/1000 = 1583/1000 by norm_num,
      show (1152/1000:ℚ)-431/1000 = 721/1000 by norm_num] at h
    simpa only [negativeResponseNorm58, responseCoeff58, B, Rat.cast_div, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr h
  have hNorm : 0 ≤ negativeResponseNorm58 (j+2) N := by
    unfold negativeResponseNorm58
    exact_mod_cast zz02 (by norm_num : (0:ℚ) ≤ 1473/2500)
      (negativeTail (responseCoeff58 (j+2)) 0) N
  have hDen : (0:ℝ) < 4*((j+2:ℕ):ℝ) := by positivity
  have hPos : 0 ≤ B j := (mul_nonneg hNorm hDen.le).trans ((le_div_iff₀ hDen).mp hTerm)
  calc
    _ ≤ (B j/(4*((j+2:ℕ):ℝ)))*(scale (j+2)*Y^(j+1)) :=
      mul_le_mul_of_nonneg_right hTerm (mul_nonneg (zz0z _) (pow_nonneg hY _))
    _ = (Real.sqrt (j+2:ℕ)/2)*(B j/2)*Y^(j+1) := by
      unfold scale
      have hj : (0:ℝ) < (j+2:ℕ) := by positivity
      field_simp [hj.ne']
      ring
    _ ≤ ((703/1000 : ℝ)*(9/8:ℝ)^(j+1))*(B j/2)*Y^(j+1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (tilted_sqrt j) (div_nonneg hPos (by norm_num))) (pow_nonneg hY _)
    _ = _ := by dsimp [Z]; rw [mul_pow]; ring


end A262395Cutoff58

namespace A262395TreeFunction

open PowerSeries
open scoped PowerSeries
open A262395Euler (Series)

noncomputable def E (a : ℚ) : Series := rescale a (exp ℚ)

theorem coeff_E (a : ℚ) (k : ℕ) : coeff k (E a) = a ^ k / k.factorial := by
  simp [E, div_eq_mul_inv]

theorem E_add (a b : ℚ) : E (a + b) = E a * E b :=
  (exp_mul_exp_eq_exp_add a b).symm

theorem E_zero : E 0 = 1 := by simp [E]

theorem E_pow (a : ℚ) (m : ℕ) : E a ^ m = E (a * m) := by
  induction m with
  | zero => simp [E_zero]
  | succ m hm =>
    rw [pow_succ, hm, ← E_add]
    congr 1
    push_cast
    ring

noncomputable def treeForward : Series := X * E (-1)

theorem treeForward_pow (m : ℕ) : treeForward ^ m = E (-(m : ℚ)) * X ^ m := by
  simp [treeForward, mul_pow, E_pow, mul_comm]

theorem zz0r : HasSubst treeForward :=
  HasSubst.of_constantCoeff_zero' (by simp [treeForward])

private theorem coeff_kernel_zero (k : ℕ) :
    coeff k ((1 - X) * E (k : ℚ)) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [E_zero]
  | succ k =>
    rw [sub_mul, map_sub, one_mul, coeff_succ_X_mul, coeff_E, coeff_E,
      if_neg (Nat.succ_ne_zero _), Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- On degree `n`, substitution by `x exp(-x)` has the indicated left inverse. -/
theorem zz5q (n m : ℕ) :
    coeff n ((1 - X) * E (n : ℚ) * treeForward ^ m) = if n = m then 1 else 0 := by
  rw [treeForward_pow, ← mul_assoc, mul_assoc (1 - X), ← E_add, coeff_mul_X_pow']
  by_cases hm : m ≤ n
  · have hcast : (n : ℚ) + -(m : ℚ) = ((n - m : ℕ) : ℚ) := by
      rw [Nat.cast_sub hm, sub_eq_add_neg]
    rw [if_pos hm, hcast, coeff_kernel_zero]
    have hzero : n - m = 0 ↔ n = m := by
      rw [Nat.sub_eq_zero_iff_le]
      exact ⟨fun hn => Nat.le_antisymm hn hm, fun he => he.le⟩
    by_cases hnm : n = m
    · rw [if_pos hnm, if_pos (hzero.mpr hnm)]
    · rw [if_neg hnm, if_neg (fun h => hnm (hzero.mp h))]
  · have hne : n ≠ m := fun he => hm he.ge
    rw [if_neg hm, if_neg hne]

theorem treeForward_coeff (f : Series) (n : ℕ) :
    coeff n ((1 - X) * E (n : ℚ) * f.subst treeForward) = coeff n f := by
  let polynomial := ∑ m ∈ Finset.range (n + 1), C (coeff m f) * X ^ m
  have hcoeff (k : ℕ) (hk : k < n + 1) : coeff k polynomial = coeff k f := by
    simp [polynomial, map_sum, Finset.mem_range.mpr hk]
  have hdiv : (X ^ (n + 1) : Series) ∣ f - polynomial := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, hcoeff k hk, sub_self]
  obtain ⟨q, hq⟩ := hdiv
  have hq' : f.subst treeForward - polynomial.subst treeForward =
      treeForward ^ (n + 1) * q.subst treeForward := by
    have hc := congrArg (substAlgHom zz0r) hq
    simpa only [map_sub, map_mul, map_pow, coe_substAlgHom, subst_X zz0r] using hc
  have hmul : (X ^ (n + 1) : Series) ∣
      (1 - X) * E (n : ℚ) * (f.subst treeForward - polynomial.subst treeForward) := by
    rw [hq', treeForward_pow]
    refine ⟨(1 - X) * E (n : ℚ) * E (-(↑(n + 1) : ℚ)) * q.subst treeForward, ?_⟩
    ring
  have hzero := (X_pow_dvd_iff.mp hmul) n (Nat.lt_succ_self n)
  rw [mul_sub, map_sub, sub_eq_zero] at hzero
  rw [hzero]
  rw [← coe_substAlgHom zz0r]
  simp only [polynomial, map_sum, Finset.mul_sum, map_mul, map_pow, coe_substAlgHom,
    subst_X zz0r, subst_C]
  calc
    _ = ∑ m ∈ Finset.range (n + 1), coeff m f * (if n = m then 1 else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      change coeff n ((1 - X) * E (n : ℚ) * (C (coeff m f) * treeForward ^ m)) = _
      rw [show (1 - X) * E (n : ℚ) * (C (coeff m f) * treeForward ^ m) =
            C (coeff m f) * ((1 - X) * E (n : ℚ) * treeForward ^ m) by ring,
        coeff_C_mul, zz5q]
    _ = _ := by simp [Finset.mem_range]

theorem treeForward_one : coeff 1 treeForward = 1 := by
  rw [treeForward, show (1 : ℕ) = 0 + 1 by rfl, coeff_succ_X_mul, coeff_E]
  norm_num

noncomputable def treeSeries : Series :=
  treeForward.substInvOfIsUnit (by rw [treeForward_one]; exact isUnit_one)

theorem treeSeries_inv : treeSeries.subst treeForward = X :=
  subst_substInvOfIsUnit_left _ (by simp [treeForward]) _

theorem coeff_treeSeries (n : ℕ) (hn : 0 < n) :
    coeff n treeSeries = (n : ℚ) ^ (n - 1) / n.factorial := by
  rw [← treeForward_coeff treeSeries n, treeSeries_inv]
  rw [show (1 - X) * E (n : ℚ) * X = E (n : ℚ) * X ^ 1 - E (n : ℚ) * X ^ 2 by ring,
    map_sub, coeff_mul_X_pow', coeff_mul_X_pow', if_pos (show 1 ≤ n by omega)]
  rcases n with _ | _ | n
  · contradiction
  · simp [coeff_E]
  · rw [if_pos (by omega), coeff_E, coeff_E]
    have h₁ : n + 1 + 1 - 1 = n + 1 := by omega
    have h₂ : n + 1 + 1 - 2 = n := by omega
    rw [h₁, h₂, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    rw [pow_succ]
    field_simp
    ring

end A262395TreeFunction

namespace A262395TreeInverse

open PowerSeries A262395TreeFunction A262395FormalExp
open A262395Euler (Series)
open scoped PowerSeries

theorem zz15 : constantCoeff treeSeries = 0 := by simp [treeSeries]

theorem exp_neg_subst {p : Series} (hp : HasSubst p) :
    (E (-1)).subst p = formalExp (-p) := by
  rw [E, rescale_eq_subst, formalExp,
    subst_comp_subst_apply (HasSubst.smul_X' (-1 : ℚ)) hp, subst_smul hp, subst_X hp]
  simp

theorem zz6j {p : Series} (hp : HasSubst p) :
    treeForward.subst p = p * formalExp (-p) := by
  rw [treeForward, ← coe_substAlgHom hp, map_mul, coe_substAlgHom, subst_X hp, exp_neg_subst hp]

theorem treeSeries_fixed : treeSeries = X * formalExp treeSeries := by
  have hRoot := HasSubst.of_constantCoeff_zero' zz15
  have hf : treeForward.subst treeSeries = X :=
    subst_substInvOfIsUnit_right _ (by simp [treeForward]) _
  rw [zz6j hRoot] at hf
  have he := zz1v (p := -treeSeries) (q := treeSeries) (by simp [zz15]) zz15
  rw [neg_add_cancel, zz63] at he
  calc
    treeSeries = treeSeries * (formalExp (-treeSeries) * formalExp treeSeries) := by rw [← he, mul_one]
    _ = (treeSeries * formalExp (-treeSeries)) * formalExp treeSeries := (mul_assoc _ _ _).symm
    _ = X * formalExp treeSeries := by rw [hf]

end A262395TreeInverse

namespace A262395OrdinaryComposition

open PowerSeries A262395TreeFunction A262395TreeInverse A262395FormalExp
open A262395Euler A262395ForestLog A262395PlantedSeries A262395LogDeriv A262395Prefix
open scoped PowerSeries

noncomputable def ordinaryCorrection : Series := globalLog (fun _ => 1) - ordinarySeries

theorem zz2n : constantCoeff ordinarySeries = 0 := by
  simp [ordinarySeries, zz2r]

theorem zz05 : constantCoeff ordinaryCorrection = 0 := by
  simp [ordinaryCorrection, zz0o, zz2n]

noncomputable def renewalSeed : Series := X * formalExp ordinaryCorrection

theorem zz3h : constantCoeff renewalSeed = 0 := by simp [renewalSeed]

theorem zz1f {n : ℕ} (hn : 0 < n) :
    coeff n ordinaryCorrection =
      (∑ d ∈ (Finset.Icc 1 n).erase n, if n % d = 0 then (d : ℚ) * ordinary d else 0)/(n : ℚ) := by
  have h := zz4y hn
  rw [euler_coeff] at h
  let term (d : ℕ) : ℚ := if n % d = 0 then (d : ℚ) * ordinary d else 0
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hs := (Finset.sum_erase_add _ term hmem).symm
  change ordinaryWeight ordinary n = _ at hs
  have hlast : term n = (n : ℚ) * ordinary n := by simp [term]
  rw [hlast] at hs
  apply (eq_div_iff (show (n : ℚ) ≠ 0 by positivity)).2
  simp only [ordinaryCorrection, map_sub, ordinarySeries, coeff_mk]
  calc
    _ = (n : ℚ)*coeff n (globalLog fun _ => 1) - (n : ℚ)*ordinary n := by ring
    _ = _ := by rw [h, hs]; ring

theorem zz18 (n : ℕ) : 0 ≤ coeff n ordinaryCorrection := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff, zz05]
  | succ n =>
    rw [zz1f (Nat.succ_pos _)]
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro d _
    split
    · unfold ordinary; positivity
    · exact le_rfl

/-- The ordinary planted tree counts are a formal substitution of the Cayley series. -/
theorem zz59 : ordinarySeries = treeSeries.subst renewalSeed := by
  have hT := HasSubst.of_constantCoeff_zero' zz2n
  have hseed : treeForward.subst ordinarySeries = renewalSeed := by
    rw [zz6j hT, renewalSeed, ordinaryCorrection, sub_eq_add_neg,
      zz1v (zz0o _) (by simp [zz2n]), ← mul_assoc]
    nth_rewrite 1 [ordinary_rooted]
    rfl
  have h := congrArg (fun p : Series => p.subst ordinarySeries) treeSeries_inv
  rw [subst_comp_subst_apply zz0r hT, hseed, subst_X hT] at h
  exact h.symm

end A262395OrdinaryComposition

namespace A262395CayleyMass

noncomputable def cayleyMass (n : ℕ) : ℝ :=
  (n : ℝ) ^ (n - 1) * Real.exp (-(n : ℝ)) / n.factorial

private theorem zz70 {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * Real.sqrt n * cayleyMass n = (Real.sqrt 2 * Stirling.stirlingSeq n)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (n : ℝ) ^ (n-1) * n = (n : ℝ)^n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hE : (n : ℝ)^n * Real.exp (-(n : ℝ)) = ((n : ℝ)/Real.exp 1)^n := by
    rw [Real.exp_neg, div_pow, div_eq_mul_inv, ← Real.exp_nat_mul, mul_one]
  calc
    _ = Real.sqrt n * (((n : ℝ) ^ (n-1) * n) * Real.exp (-(n : ℝ))) / n.factorial := by
      unfold cayleyMass
      ring
    _ = Real.sqrt n * (((n : ℝ)/Real.exp 1)^n) / n.factorial := by rw [hN,hE]
    _ = _ := by
      rw [Stirling.stirlingSeq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc, inv_div]
      rw [mul_assoc, mul_div_mul_left _ _ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']

theorem zz23 {n : ℕ} (hn : 0 < n) :
    9/25 < (n : ℝ) * Real.sqrt n * cayleyMass n ∧
      (n : ℝ) * Real.sqrt n * cayleyMass n < 2/5 := by
  rw [zz70 hn]
  have hRoot : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hLow := Stirling.sqrt_pi_le_stirlingSeq hn.ne'
  have hUp : Stirling.stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] using
      Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  have hLo' : (5/2 : ℝ) < Real.sqrt 2 * Stirling.stirlingSeq n := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hLow hRoot.le)
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 5/2)]
    nlinarith only [Real.pi_gt_d2]
  have hUp' : Real.sqrt 2 * Stirling.stirlingSeq n < 25/9 := by
    have hle := (le_div_iff₀ hRoot).mp hUp
    linarith only [hle, Real.exp_one_lt_d9]
  have hPos : 0 < Real.sqrt 2 * Stirling.stirlingSeq n := by linarith only [hLo']
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hPos]
    exact hUp'.trans_le (by norm_num)
  · rw [inv_lt_comm₀ hPos (by norm_num)]
    exact (show (2/5 : ℝ)⁻¹ ≤ 5/2 by norm_num).trans_lt hLo'

theorem cayleyMass_summable : Summable (fun n : ℕ => cayleyMass (n+1)) := by
  have hp := (Real.summable_nat_rpow_inv (p := (3/2 : ℝ))).mpr (by norm_num)
  have h := ((summable_nat_add_iff 1).mpr hp).mul_left (2/5 : ℝ)
  apply Summable.of_nonneg_of_le (fun n => by unfold cayleyMass; positivity) _ h
  intro n
  have hn : (0 : ℝ) < (n+1 : ℕ) := by positivity
  have he : ((n+1 : ℕ) : ℝ) ^ (3/2 : ℝ) = (n+1 : ℕ) * Real.sqrt (n+1 : ℕ) := by
    rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add hn, Real.rpow_one,
      Real.sqrt_eq_rpow]
  change cayleyMass (n+1) ≤ (2/5) * (((n+1 : ℕ) : ℝ) ^ (3/2 : ℝ))⁻¹
  rw [he, ← div_eq_mul_inv]
  exact (le_div_iff₀ (mul_pos hn (Real.sqrt_pos.2 hn))).2
    ((mul_comm _ _).trans_le (zz23 (Nat.succ_pos n)).2.le)

end A262395CayleyMass

namespace A262395CayleySeries

open PowerSeries A262395TreeFunction A262395FormalExp A262395CayleyMass A262395TreeInverse
open A262395Euler (Series)
open scoped PowerSeries

noncomputable def realFormalExp (p : ℝ⟦X⟧) : ℝ⟦X⟧ := (exp ℝ).subst p

theorem zz75 {p : Series} (hp : constantCoeff p = 0) :
    (formalExp p).map (Rat.castHom ℝ) = realFormalExp (p.map (Rat.castHom ℝ)) := by
  have he := PowerSeries.map_subst (h := Rat.castHom ℝ) (HasSubst.of_constantCoeff_zero' hp) (exp ℚ)
  change (map (Rat.castHom ℝ)) ((exp ℚ).subst p) =
    (map (Rat.castHom ℝ) (exp ℚ)).subst (map (Rat.castHom ℝ) p) at he
  rw [map_exp] at he
  exact he

theorem zz3t (r : ℝ) {p : ℝ⟦X⟧} (hp : constantCoeff p = 0) :
    rescale r (realFormalExp p) = realFormalExp (rescale r p) := by
  unfold realFormalExp
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hp) (HasSubst.smul_X' r)]
  rw [rescale_eq_subst]

noncomputable def cayleySeries : ℝ⟦X⟧ :=
  rescale (Real.exp (-1)) (treeSeries.map (Rat.castHom ℝ))

theorem zz21 : constantCoeff cayleySeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff, cayleySeries, coeff_rescale, coeff_map, coeff_zero_eq_constantCoeff,
    zz15, map_zero, mul_zero]

theorem zz1p (n : ℕ) : coeff (n+1) cayleySeries = cayleyMass (n+1) := by
  rw [cayleySeries, coeff_rescale, coeff_map, coeff_treeSeries _ (by omega), cayleyMass,
    ← Real.exp_nat_mul]
  change Real.exp (((n+1 : ℕ) : ℝ) * (-1)) *
    ((((n+1 : ℕ) : ℚ) ^ (n+1-1) / (n+1).factorial : ℚ) : ℝ) = _
  push_cast
  rw [mul_neg_one]
  ring

theorem zz1u (n : ℕ) : 0 ≤ coeff n cayleySeries := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff, zz21]
  | succ n => rw [zz1p]; unfold cayleyMass; positivity

theorem cayleySeries_summable : Summable (fun n => coeff n cayleySeries) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [zz1p] using cayleyMass_summable

theorem cayleySeries_fixed :
    cayleySeries = C (Real.exp (-1)) * (X * realFormalExp cayleySeries) := by
  have hcast := congrArg (map (Rat.castHom ℝ)) treeSeries_fixed
  rw [map_mul, map_X, zz75 zz15] at hcast
  have h := congrArg (rescale (Real.exp (-1))) hcast
  have hc : constantCoeff (treeSeries.map (Rat.castHom ℝ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, zz15, map_zero]
  rw [map_mul, rescale_X, zz3t _ hc] at h
  exact h.trans (mul_assoc _ _ _)

end A262395CayleySeries

namespace A262395SubstitutionMass

open PowerSeries
open scoped PowerSeries

/-- A product of nonnegative, summable coefficient sequences has the expected mass. -/
theorem coeff_mul_hasSum (p q : ℝ⟦X⟧) (hp : ∀ n, 0 ≤ coeff n p)
    (hq : ∀ n, 0 ≤ coeff n q)
    (hps : Summable fun n => coeff n p) (hqs : Summable fun n => coeff n q) :
    HasSum (fun n => coeff n (p*q)) ((∑' n, coeff n p) * (∑' n, coeff n q)) := by
  let f : ℕ → ℝ := fun n => coeff n p
  let g : ℕ → ℝ := fun n => coeff n q
  have hf : Summable f := hps
  have hg : Summable g := hqs
  have hfn : 0 ≤ f := hp
  have hgn : 0 ≤ g := hq
  have hprod : Summable (fun x : ℕ × ℕ => f x.1 * g x.2) :=
    Summable.mul_of_nonneg (f := f) (g := g) hf hg hfn hgn
  let c (n : ℕ) := ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2
  have hc : (fun n => coeff n (p*q)) = c := funext fun n => coeff_mul n p q
  have hm : ((∑' n, f n) * (∑' n, g n)) = ∑' n, c n :=
    Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (f := f) (g := g) hf hg hprod
  have hs : Summable c := summable_sum_mul_antidiagonal_of_summable_mul (f := f) (g := g) hprod
  change HasSum (fun n => coeff n (p*q)) ((∑' n, f n) * (∑' n, g n))
  rw [hc, hm]
  exact hs.hasSum

theorem coeff_pow_hasSum (p : ℝ⟦X⟧) (hp : ∀ n, 0 ≤ coeff n p)
    (hps : Summable fun n => coeff n p) (k : ℕ) :
    HasSum (fun n => coeff n (p^k)) ((∑' n, coeff n p)^k) := by
  induction k with
  | zero => simpa only [pow_zero, coeff_one] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have h := coeff_mul_hasSum (p^k) p
      (A262395RenewalMoment.zz04 p hp k) hp ih.summable hps
    rwa [ih.tsum_eq] at h

theorem zz54 (p : ℝ⟦X⟧) (hp₀ : constantCoeff p = 0) (a : ℕ → ℝ) (n : ℕ) :
    coeff n ((PowerSeries.mk a).subst p) = ∑' k, a k * coeff n (p^k) := by
  have hsub := HasSubst.of_constantCoeff_zero' hp₀
  have hfin := coeff_subst_finite' hsub (PowerSeries.mk a) n
  simpa only [coeff_mk, smul_eq_mul] using
    (coeff_subst' hsub (PowerSeries.mk a) n).trans (tsum_eq_finsum hfin).symm

theorem coeff_subst_nonneg (p : ℝ⟦X⟧) (hp₀ : constantCoeff p = 0)
    (hp : ∀ n, 0 ≤ coeff n p) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ coeff n ((PowerSeries.mk a).subst p) := by
  rw [zz54 p hp₀ a n]
  exact tsum_nonneg fun k => mul_nonneg (ha k) (A262395RenewalMoment.zz04 p hp k n)

/-- The total mass of a nonnegative formal substitution is the scalar
evaluation at the mass of its inner series. -/
theorem zz5o (p : ℝ⟦X⟧) (hp₀ : constantCoeff p = 0)
    (hp : ∀ n, 0 ≤ coeff n p) (hps : Summable fun n => coeff n p)
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (has : Summable fun k => a k * (∑' n, coeff n p)^k) :
    HasSum (fun n => coeff n ((PowerSeries.mk a).subst p))
      (∑' k, a k * (∑' n, coeff n p)^k) := by
  let f (k n : ℕ) := a k * coeff n (p^k)
  have hrow (k : ℕ) : HasSum (f k) (a k * (∑' n, coeff n p)^k) :=
    (coeff_pow_hasSum p hp hps k).mul_left (a k)
  have hrowValue : (fun k => ∑' n, f k n) = fun k => a k * (∑' n, coeff n p)^k :=
    funext fun k => (hrow k).tsum_eq
  have hprod : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg fun x => mul_nonneg (ha x.1)
      (A262395RenewalMoment.zz04 p hp x.1 x.2)).2
      ⟨fun k => (hrow k).summable, hrowValue.symm ▸ has⟩
  have hcolumns : Summable fun n => ∑' k, f k n := hprod.prod_symm.prod
  have hcolumnValue : (fun n => coeff n ((PowerSeries.mk a).subst p)) = fun n => ∑' k, f k n :=
    funext fun n => zz54 p hp₀ a n
  have htotal : (∑' n, ∑' k, f k n) = ∑' k, a k * (∑' n, coeff n p)^k :=
    (Summable.tsum_comm (f := f) hprod).trans (congrArg (fun g : ℕ → ℝ => ∑' k, g k) hrowValue)
  rw [hcolumnValue, ← htotal]
  exact hcolumns.hasSum

end A262395SubstitutionMass

namespace A262395CayleySeries

open PowerSeries A262395SubstitutionMass A262395CayleyMass
open scoped PowerSeries

private theorem scalarExp_hasSum {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun k : ℕ => s^k / (k.factorial : ℝ)) (Real.exp s) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) _).mpr
  let E := Complex.exp' (s : ℂ)
  have h : Filter.Tendsto (fun n : ℕ => (E n).re) Filter.atTop (nhds (Real.exp s)) := by
    rw [Real.exp, Complex.exp]
    exact (Complex.continuous_re.tendsto _).comp E.tendsto_limit
  refine h.congr fun n => ?_
  change (∑ k ∈ Finset.range n, (s : ℂ)^k / (k.factorial : ℂ)).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : ((s^k / (k.factorial : ℝ) : ℝ) : ℂ) = (s : ℂ)^k / (k.factorial : ℂ) := by
    push_cast
    rfl
  rw [← hk, Complex.ofReal_re]

theorem exp_mass (p : ℝ⟦X⟧) (hp0 : constantCoeff p = 0)
    (hp : ∀ n, 0 ≤ coeff n p) (hps : Summable (fun n => coeff n p)) :
    HasSum (fun n => coeff n (realFormalExp p)) (Real.exp (∑' n, coeff n p)) := by
  let s := ∑' n, coeff n p
  have he : HasSum (fun k => coeff k (exp ℝ) * s^k) (Real.exp s) := by
    have hs : 0 ≤ s := tsum_nonneg hp
    have hcoef : (fun k => coeff k (exp ℝ) * s^k) = fun k : ℕ => s^k / (k.factorial : ℝ) := by
      funext k
      rw [coeff_exp]
      simp [div_eq_mul_inv, mul_comm]
    rw [hcoef]
    exact scalarExp_hasSum hs
  have hc (k : ℕ) : 0 ≤ coeff k (exp ℝ) := by rw [coeff_exp]; positivity
  have hh := zz5o p hp0 hp hps (fun k => coeff k (exp ℝ)) hc he.summable
  have heq : (PowerSeries.mk (fun k => coeff k (exp ℝ))) = exp ℝ := by
    ext k
    rw [coeff_mk]
  rw [heq, he.tsum_eq] at hh
  exact hh

theorem zz74 : (∑' n, coeff n cayleySeries) = 1 := by
  let s := ∑' n, coeff n cayleySeries
  have he := exp_mass cayleySeries zz21 zz1u cayleySeries_summable
  have htail (n : ℕ) : coeff (n+1) cayleySeries =
      Real.exp (-1) * coeff n (realFormalExp cayleySeries) := by
    have h := congrArg (coeff (n+1)) cayleySeries_fixed
    rwa [coeff_C_mul, coeff_succ_X_mul] at h
  have heq : s = Real.exp (-1) * Real.exp s := by
    change (∑' n, coeff n cayleySeries) = _
    rw [cayleySeries_summable.tsum_eq_zero_add, coeff_zero_eq_constantCoeff, zz21, zero_add]
    simp_rw [htail]
    exact (he.mul_left _).tsum_eq
  rw [← Real.exp_add] at heq
  by_contra! hne
  have hn : (-1 : ℝ)+s ≠ 0 := by
    intro h
    apply hne
    change s = 1
    linarith only [h]
  have h := Real.add_one_lt_exp hn
  linarith only [h, heq]

end A262395CayleySeries

namespace A262395OrdinaryComposition

open PowerSeries A262395TreeFunction A262395PlantedSeries
open A262395CayleySeries A262395SubstitutionMass
open scoped PowerSeries

noncomputable def normalizedOrdinary (r : ℝ) : ℝ⟦X⟧ :=
  rescale r (ordinarySeries.map (Rat.castHom ℝ))

noncomputable def renewalLaw (r : ℝ) : ℝ⟦X⟧ :=
  Real.exp 1 • rescale r (renewalSeed.map (Rat.castHom ℝ))

theorem zz0k (r : ℝ) : constantCoeff (renewalLaw r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, renewalLaw, map_smul, coeff_rescale, coeff_map,
    coeff_zero_eq_constantCoeff, zz3h, map_zero, mul_zero, smul_zero]

theorem zz0h (r : ℝ) (n : ℕ) :
    coeff n (normalizedOrdinary r) = r^n * (ordinary n : ℝ) := by
  rw [normalizedOrdinary, coeff_rescale, coeff_map, ordinarySeries, coeff_mk]
  rfl

theorem zz2y (r : ℝ) :
    normalizedOrdinary r = cayleySeries.subst (renewalLaw r) := by
  let f := Rat.castHom ℝ
  let W := treeSeries.map f
  let D := renewalSeed.map f
  have hD : constantCoeff D = 0 := by
    change constantCoeff (renewalSeed.map f) = 0
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, zz3h, map_zero]
  have hC := congrArg (map f) zz59
  have hm := PowerSeries.map_subst (h := f) (HasSubst.of_constantCoeff_zero' zz3h) treeSeries
  have hM : (ordinarySeries.map f) = W.subst D := hC.trans hm
  have hscale : rescale r (W.subst D) = W.subst (rescale r D) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hD) (HasSubst.smul_X' r)]
    rw [rescale_eq_subst]
  have hscaled : Real.exp (-1) • renewalLaw r = rescale r D := by
    rw [renewalLaw, smul_smul, ← Real.exp_add]
    norm_num [D, f]
  have hP := HasSubst.of_constantCoeff_zero' (zz0k r)
  rw [normalizedOrdinary, hM, hscale, cayleySeries, rescale_eq_subst (Real.exp (-1)) (treeSeries.map f),
    subst_comp_subst_apply (HasSubst.smul_X' (Real.exp (-1))) hP, subst_smul hP, subst_X hP, hscaled]

theorem zz1h {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ coeff n (renewalLaw r) := by
  let H := ordinaryCorrection.map (Rat.castHom ℝ)
  have hH : constantCoeff H = 0 := by
    change constantCoeff (ordinaryCorrection.map (Rat.castHom ℝ)) = 0
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, zz05, map_zero]
  have hpos (j : ℕ) : 0 ≤ coeff j H := by
    change 0 ≤ coeff j (ordinaryCorrection.map (Rat.castHom ℝ))
    rw [coeff_map]
    change (0 : ℝ) ≤ ((coeff j ordinaryCorrection : ℚ) : ℝ)
    exact_mod_cast zz18 j
  have hexp : (PowerSeries.mk (fun k => coeff k (exp ℝ))) = exp ℝ := by
    ext k
    rw [coeff_mk]
  have hp (j : ℕ) : 0 ≤ coeff j (realFormalExp H) := by
    rw [realFormalExp, ← hexp]
    exact coeff_subst_nonneg H hH hpos _ (by intro k; rw [coeff_exp]; positivity) j
  have hseed : (renewalSeed.map (Rat.castHom ℝ)) = X * realFormalExp H := by
    rw [renewalSeed, map_mul, map_X, zz75 zz05]
  rw [renewalLaw, map_smul, smul_eq_mul, coeff_rescale, hseed]
  apply mul_nonneg (Real.exp_nonneg _)
  apply mul_nonneg (pow_nonneg hr _)
  cases n with
  | zero => simp
  | succ n => simpa only [coeff_succ_X_mul] using hp n

/-- A normalized renewal law has exactly the full ordinary tree mass. -/
theorem zz0v {r : ℝ} (hr : 0 ≤ r)
    (hLaw : HasSum (fun n => coeff n (renewalLaw r)) 1) :
    HasSum (fun n => coeff n (normalizedOrdinary r)) 1 := by
  have hw : Summable (fun k => coeff k cayleySeries * (∑' n, coeff n (renewalLaw r))^k) := by
    rw [hLaw.tsum_eq]
    simpa only [one_pow, mul_one] using cayleySeries_summable
  have hh := zz5o (renewalLaw r) (zz0k r) (zz1h hr)
    hLaw.summable (fun k => coeff k cayleySeries) zz1u hw
  have hc : (PowerSeries.mk (fun k => coeff k cayleySeries)) = cayleySeries := by ext k; rw [coeff_mk]
  rw [hLaw.tsum_eq, hc, ← zz2y] at hh
  simpa only [one_pow, mul_one, zz74] using hh

end A262395OrdinaryComposition

namespace A262395Renewal

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A renewal convolution with a nonnegative tail has mass at most one and at
least one minus the sum of the positive-index tails. -/
theorem renewal_bounds (u tail : ℕ → R)
    (hu : ∀ i, 0 ≤ u i) (ht : ∀ i, 0 ≤ tail i) (ht0 : tail 0 = 1)
    (h : ∀ n, ∑ i ∈ Finset.range (n + 1), u (n - i) * tail i = 1) (n : ℕ) :
    1 - (∑ i ∈ Finset.range n, tail (i + 1)) ≤ u n ∧ u n ≤ 1 := by
  have hsplit (m : ℕ) : (∑ i ∈ Finset.range m, u (m - (i + 1)) * tail (i + 1)) + u m = 1 := by
    simpa only [Finset.sum_range_succ', Nat.sub_zero, ht0, mul_one] using h m
  have hupper (m : ℕ) : u m ≤ 1 := calc
    u m ≤ (∑ i ∈ Finset.range m, u (m - (i + 1)) * tail (i + 1)) + u m :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_nonneg (hu _) (ht i.succ))
    _ = 1 := hsplit m
  refine ⟨?_, hupper n⟩
  have hsum : (∑ i ∈ Finset.range n, u (n - (i + 1)) * tail (i + 1)) ≤
      ∑ i ∈ Finset.range n, tail (i + 1) :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (ht i.succ) (hupper _)
  rw [sub_le_iff_le_add, add_comm]
  exact (hsplit n).symm.le.trans (by simpa only [add_comm (u n)] using add_le_add_right hsum (u n))

end A262395Renewal

namespace A262395RenewalSeries

open PowerSeries
open scoped PowerSeries

variable {R : Type*} [CommRing R]

noncomputable def prefixTail (P : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => 1 - ∑ i ∈ Finset.range (n + 1), coeff i P

theorem zz16 (P : R⟦X⟧) (n : ℕ) :
    coeff n (prefixTail P) = 1 - ∑ i ∈ Finset.range (n + 1), coeff i P :=
  coeff_mk _ _

theorem prefixTail_eq (P : R⟦X⟧) : (1 - X) * prefixTail P = 1 - P := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_sub]
  cases n with
  | zero => rw [coeff_zero_X_mul, zz16]; simp
  | succ n =>
    rw [coeff_succ_X_mul, zz16, zz16, Finset.sum_range_succ, coeff_one]
    simp only [Nat.succ_ne_zero, if_false, zero_sub]
    ring

theorem zz5y {V : R⟦X⟧} (hv : (1 - X) * V = 1) (n : ℕ) : coeff n V = 1 := by
  induction n with
  | zero =>
    have he := congrArg (coeff 0) hv
    simpa [sub_mul] using he
  | succ n hn =>
    have he := congrArg (coeff (n + 1)) hv
    simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero,
      if_false, sub_eq_zero] at he
    exact he.trans hn

theorem renewal_convolution {P V : R⟦X⟧} (hv : (1 - P) * V = 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), coeff (n - i) V * coeff i (prefixTail P) = 1 := by
  have hg : (1 - X) * (prefixTail P * V) = 1 := by rw [← mul_assoc, prefixTail_eq, hv]
  have hc := zz5y hg n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simpa only [mul_comm] using hc

theorem renewal_mass_bounds [LinearOrder R] [IsStrictOrderedRing R] {P V : R⟦X⟧}
    (hv : (1 - P) * V = 1) (h0 : coeff 0 P = 0)
    (hV0 : ∀ i, 0 ≤ coeff i V) (hP1 : ∀ n, ∑ i ∈ Finset.range (n + 1), coeff i P ≤ 1)
    (n : ℕ) :
    1 - (∑ i ∈ Finset.range n, coeff (i + 1) (prefixTail P)) ≤ coeff n V ∧ coeff n V ≤ 1 :=
  A262395Renewal.renewal_bounds (fun i => coeff i V) (fun i => coeff i (prefixTail P)) hV0
    (fun i => (zz16 P i).symm ▸ sub_nonneg.mpr (hP1 i))
    (by simp [zz16, h0]) (renewal_convolution hv) n

end A262395RenewalSeries

namespace A262395RadiusData

open PowerSeries Finset A262395OrdinaryComposition A262395CayleySeries
open scoped PowerSeries

theorem zz2d {p f : ℝ⟦X⟧} (hp0 : constantCoeff p = 0) (n : ℕ) :
    coeff n (f.subst p) = ∑ k ∈ range (n+1), coeff k f * coeff n (p^k) := by
  have hx : (X : ℝ⟦X⟧) ∣ p := X_dvd_iff.mpr hp0
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hp0)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  change k ∈ range (n+1)
  rw [mem_range]
  by_contra! hn
  have hc : coeff n (p^k) = 0 := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx k) n (by omega)
  exact hk (by simp [hc])

noncomputable def renewalInverse (p : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  (PowerSeries.mk fun _ => (1 : ℝ)).subst p

theorem zz37 {p : ℝ⟦X⟧} (hp0 : constantCoeff p = 0) :
    (1-p) * renewalInverse p = 1 := by
  let g : ℝ⟦X⟧ := PowerSeries.mk fun _ => (1 : ℝ)
  have hg : (1-X)*g = 1 := by
    ext k
    cases k <;> simp [g, sub_mul, coeff_succ_X_mul]
  let hs := HasSubst.of_constantCoeff_zero' hp0
  have hh := congrArg (substAlgHom hs) hg
  simpa only [map_mul, map_sub, map_one, coe_substAlgHom, subst_X hs, renewalInverse, g] using hh

theorem zz2l {p : ℝ⟦X⟧} (hp0 : constantCoeff p = 0) (n : ℕ) :
    coeff n (renewalInverse p) = ∑ k ∈ range (n+1), coeff n (p^k) := by
  rw [renewalInverse, zz2d hp0]
  simp only [coeff_mk, one_mul]

theorem zz1y (r : ℝ) (n : ℕ) :
    coeff n (normalizedOrdinary r) =
      ∑ k ∈ range (n+1), coeff k cayleySeries * coeff n (renewalLaw r ^ k) := by
  rw [zz2y, zz2d (zz0k r)]

end A262395RadiusData

namespace A262395RadiusData

open Finset

def smallOrdinary (n : ℕ) : ℕ :=
  [0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973, 87811,
    235381, 634847, 1721159, 4688676, 12826228, 35221832, 97055181, 268282855,
    743724984, 2067174645, 5759636510, 16083734329, 45007066269, 126186554308,
    354426847597, 997171512998, 2809934352700, 7929819784355, 22409533673568,
    63411730258053, 179655930440464, 509588049810620, 1447023384581029,
    4113254119923150, 11703780079612453, 33333125878283632, 95020085893954917,
    271097737169671824, 774088023431472074, 2212039245722726118, 6325843306177425928,
    18103111141539779470, 51842285219378800562, 148558992149369434381,
    425976989835141038353, 1222179262369751914558, 3508609802706585591648,
    10078062032127180323468, 28963544938490115587690, 83281891024323882188934,
    239588251950971630070883, 689586695750027771528858, 1985698827814122851389544,
    5720475695410470698034352, 16486885726043465205200778, 47536435298225838513777689,
    137116646299836640013582158, 395661426200172120893172166].getD n 0

def correctionData (n : ℕ) : ℚ :=
  (∑ d ∈ (Icc 1 n).erase n, if n % d = 0 then (d : ℚ) * smallOrdinary d else 0) / n

def rL : ℚ := (581654/1000000)^2
def rU : ℚ := (581655/1000000)^2
def hU : ℚ := 83757290073/1000000000000
def hL : ℚ := 83758032754/1000000000000

def correctionPrefix (r : ℚ) : ℚ := ∑ n ∈ range 64, correctionData n * r^n

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem correctionLowData : correctionPrefix rL + (2*rL)^64 / (1-2*rL) ≤ hU := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem correctionHighData : hL ≤ correctionPrefix rU := by
  decide +kernel

def expLower (x : ℚ) : ℚ := ∑ k ∈ range 16, x^k / (k.factorial : ℚ)
def expUpper (x : ℚ) : ℚ := expLower x + x^16 * (17 : ℚ) / ((Nat.factorial 16 : ℚ)*16)

set_option maxRecDepth 12000 in
theorem radiusLowerData : expUpper 1 * rL * expUpper hU < 1 := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem radiusUpperData : 1 < expLower 1 * rU * expLower hL := by
  decide +kernel


end A262395RadiusData

namespace A262395RadiusData

open A262395OrdinaryComposition A262395PlantedSeries PowerSeries
open A262395RoundedLogInt A262395RoundedLogData A262395RoundedRootBridge

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem ordinarySmallCheck : ∀ i : Fin 64, (smallOrdinary i.val : ℤ) = entry t i.val := by
  decide +kernel

theorem zz5j {i : ℕ} (hi : i < 64) : ordinary i = smallOrdinary i := by
  have hInt : (smallOrdinary i : ℤ) = entry t i := ordinarySmallCheck ⟨i, hi⟩
  have hOrd := (zz1a i (by omega)).1
  calc
    ordinary i = (entry t i : ℚ) := hOrd
    _ = ((smallOrdinary i : ℤ) : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) hInt.symm
    _ = (smallOrdinary i : ℚ) := Int.cast_natCast _

theorem correctionDataExact {n : ℕ} (hn : n < 64) : coeff n ordinaryCorrection = correctionData n := by
  rcases n with _ | n
  · simp [correctionData, coeff_zero_eq_constantCoeff, zz05]
  · rw [zz1f (Nat.succ_pos _), correctionData]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hmem := Finset.mem_Icc.mp (Finset.mem_erase.mp hd).2
    rw [zz5j (by omega : d < 64)]


end A262395RadiusData

namespace A262395OrdinaryComposition

open PowerSeries A262395PlantedSeries A262395TreeCatalan Finset

private theorem divisor_le_half {n d : ℕ} (hdiv : d ∣ n) (hlt : d < n) : d ≤ n/2 := by
  obtain ⟨k, rfl⟩ := hdiv
  have hk : 2 ≤ k := by
    by_contra! h
    have ha : d*k ≤ d*1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h := Nat.mul_le_mul_left d hk
  omega

private theorem geometric_upper (m : ℕ) : (∑ i ∈ range m, (4 : ℚ)^i) ≤ 4^m := by
  have h := geom_sum_mul_add (3 : ℚ) m
  norm_num only [show (3:ℚ)+1=4 by norm_num] at h
  have hp : (0 : ℚ) ≤ ∑ i ∈ range m, (4 : ℚ)^i :=
    sum_nonneg fun i _ => pow_nonneg (by norm_num) i
  linarith only [h, hp]

/-- The ordinary logarithmic correction is uniformly dominated by a geometric
series, since every contributing proper divisor is at most half the index. -/
theorem zz6b (n : ℕ) : coeff n ordinaryCorrection ≤ (2 : ℚ)^n := by
  by_cases hzero : n = 0
  · simp [hzero, coeff_zero_eq_constantCoeff, zz05]
  have hn : 0 < n := Nat.pos_of_ne_zero hzero
  let divs := ((Icc 1 n).erase n).filter (fun d => n % d = 0)
  have hdivs (d : ℕ) (hd : d ∈ divs) : 0 < d ∧ d ≤ n/2 := by
    obtain ⟨hd, hmod⟩ := mem_filter.mp hd
    obtain ⟨hne, hinterval⟩ := mem_erase.mp hd
    have hIcc := mem_Icc.mp hinterval
    exact ⟨by omega, divisor_le_half (Nat.dvd_of_mod_eq_zero hmod) (by omega)⟩
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hmap : (range (n/2)).map e = Icc 1 (n/2) := by
    ext d
    rw [mem_map, mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by change 1 ≤ i+1; omega, by have := mem_range.mp hi; change i+1 ≤ n/2; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨d-1, mem_range.mpr (by omega), by change d-1+1=d; omega⟩
  rw [zz1f hn, ← sum_filter]
  calc
    _ = ∑ d ∈ divs, (d : ℚ) * ordinary d / (n : ℚ) := by simp only [divs, div_eq_mul_inv, sum_mul]
    _ ≤ ∑ d ∈ divs, (4 : ℚ)^(d-1) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd0, hd1⟩ := hdivs d hd
      have hc : ordinary d ≤ (4:ℚ)^(d-1) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        exact zz4e j
      apply le_trans _ hc
      apply (div_le_iff₀ (by positivity)).2
      rw [mul_comm (ordinary d)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ n by omega)) (by unfold ordinary; positivity)
    _ ≤ ∑ d ∈ Icc 1 (n/2), (4 : ℚ)^(d-1) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => pow_nonneg (by norm_num) (d-1))
      intro d hd
      have h := hdivs d hd
      exact mem_Icc.mpr ⟨by omega,h.2⟩
    _ = ∑ i ∈ range (n/2), (4 : ℚ)^i := by
      rw [← hmap, sum_map]
      simp [e]
    _ ≤ (4 : ℚ)^(n/2) := geometric_upper _
    _ ≤ _ := by
      rw [show (4 : ℚ) = 2^2 by decide, ← pow_mul]
      exact pow_le_pow_right₀ (by decide) (by omega)

end A262395OrdinaryComposition

namespace A262395OrdinaryComposition

open PowerSeries

noncomputable def correctionTerm (r : ℝ) (n : ℕ) : ℝ :=
  ((coeff n ordinaryCorrection : ℚ) : ℝ) * r^n

theorem zz12 {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ correctionTerm r n :=
  mul_nonneg (by exact_mod_cast zz18 n) (pow_nonneg hr n)

theorem zz3m {r b : ℝ} (hr : 0 ≤ r) (hb : r ≤ b) (n : ℕ) :
    correctionTerm r n ≤ (2*b)^n := by
  rw [correctionTerm, mul_pow]
  have h : ((coeff n ordinaryCorrection : ℚ) : ℝ) ≤ (2 : ℝ)^n := by
    exact_mod_cast zz6b n
  exact mul_le_mul h (pow_le_pow_left₀ hr hb n) (pow_nonneg hr n) (by positivity)

theorem zz0t {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1/2) :
    Summable (correctionTerm r) :=
  (summable_geometric_of_lt_one (show 0 ≤ 2*r by positivity) (by linarith)).of_nonneg_of_le
    (zz12 hr) (zz3m hr le_rfl)

noncomputable def correctionEval (r : ℝ) : ℝ := ∑' n, correctionTerm r n

theorem zz4s {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1/2) :
    ContinuousOn correctionEval (Set.Icc 0 b) := by
  unfold correctionEval
  apply continuousOn_tsum (u := fun n : ℕ => (2*b)^n)
  · intro n
    unfold correctionTerm
    exact (continuous_const.mul (continuous_id.pow n)).continuousOn
  · exact summable_geometric_of_lt_one (by positivity) (by linarith)
  · intro n r hr
    rw [Real.norm_of_nonneg (zz12 hr.1 n)]
    exact zz3m hr.1 hr.2 n

noncomputable def criticalMap (r : ℝ) : ℝ := Real.exp 1 * r * Real.exp (correctionEval r)

theorem zz6i {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1/2) :
    ContinuousOn criticalMap (Set.Icc 0 b) := by
  exact ((continuous_const.mul continuous_id).continuousOn).mul
    (Real.continuous_exp.comp_continuousOn (zz4s hb hb'))

/-- Strictly bracketed rational bounds can select a positive normalized radius. -/
theorem zz5d {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1/2)
    (hlo : criticalMap a ≤ 1) (hhi : 1 ≤ criticalMap b) :
    ∃ r ∈ Set.Icc a b, criticalMap r = 1 := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 b := fun _ h => ⟨ha.trans h.1, h.2⟩
  exact intermediate_value_Icc hab ((zz6i (ha.trans hab) hb).mono hsub) ⟨hlo,hhi⟩

end A262395OrdinaryComposition

namespace A262395OrdinaryComposition

open PowerSeries A262395CayleySeries A262395PlantedSeries
open scoped PowerSeries

theorem zz2k {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1/2) :
    HasSum (fun n => coeff n (renewalLaw r)) (criticalMap r) := by
  let H := ordinaryCorrection.map (Rat.castHom ℝ)
  let Q := rescale r H
  have hH : constantCoeff H = 0 := by
    change constantCoeff (ordinaryCorrection.map (Rat.castHom ℝ)) = 0
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      zz05, map_zero]
  have hQ (n : ℕ) : coeff n Q = correctionTerm r n := by
    change coeff n (rescale r (ordinaryCorrection.map (Rat.castHom ℝ))) = correctionTerm r n
    rw [coeff_rescale, coeff_map, correctionTerm]
    exact mul_comm _ _
  have hQ0 : constantCoeff Q = 0 := by
    change constantCoeff (rescale r H) = 0
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, coeff_zero_eq_constantCoeff, hH, mul_zero]
  have hQS : Summable (fun n => coeff n Q) := by
    simp_rw [hQ]
    exact zz0t hr hr'
  have hQU (n : ℕ) : 0 ≤ coeff n Q := by rw [hQ]; exact zz12 hr n
  have hSum : HasSum (fun n => coeff n (realFormalExp Q)) (Real.exp (correctionEval r)) := by
    have h := exp_mass Q hQ0 hQU hQS
    simpa only [hQ, correctionEval] using h
  have hSeed : renewalSeed.map (Rat.castHom ℝ) = X * realFormalExp H := by
    rw [renewalSeed, map_mul, map_X, zz75 zz05]
  have hSucc (n : ℕ) : coeff (n+1) (renewalLaw r) =
      (Real.exp 1*r) * coeff n (realFormalExp Q) := by
    rw [renewalLaw, map_smul, smul_eq_mul, hSeed, map_mul, rescale_X,
      zz3t r hH, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    ring
  have hTail : HasSum (fun n => coeff (n+1) (renewalLaw r)) (criticalMap r) := by
    simpa only [hSucc, criticalMap] using hSum.mul_left (Real.exp 1*r)
  have hWhole : Summable (fun n => coeff n (renewalLaw r)) :=
    (summable_nat_add_iff 1).mp hTail.summable
  convert hWhole.hasSum using 1
  rw [hWhole.tsum_eq_zero_add, coeff_zero_eq_constantCoeff, zz0k, zero_add]
  exact hTail.tsum_eq.symm

end A262395OrdinaryComposition

namespace A262395OrdinaryComposition

open Finset

/-- The logarithmic correction can be evaluated with an explicit geometric tail. -/
theorem zz0u {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1/2) (N : ℕ) :
    (∑ n ∈ range N, correctionTerm r n) ≤ correctionEval r ∧
      correctionEval r ≤ (∑ n ∈ range N, correctionTerm r n) + (2*r)^N / (1-2*r) := by
  have hS := zz0t hr hr'
  have hTail : Summable (fun n => correctionTerm r (n+N)) := (summable_nat_add_iff N).mpr hS
  have hGeom := (hasSum_geometric_of_lt_one (show 0 ≤ 2*r by positivity) (by linarith)).mul_left ((2*r)^N)
  have hBound : (∑' n, correctionTerm r (n+N)) ≤ (2*r)^N / (1-2*r) := by
    rw [div_eq_mul_inv, ← hGeom.tsum_eq]
    refine hTail.tsum_le_tsum (fun n => ?_) hGeom.summable
    rw [← pow_add, Nat.add_comm N n]
    exact zz3m hr le_rfl _
  unfold correctionEval
  rw [← hS.sum_add_tsum_nat_add N]
  exact ⟨le_add_of_nonneg_right (tsum_nonneg fun n => zz12 hr (n+N)),
    add_le_add le_rfl hBound⟩

end A262395OrdinaryComposition

namespace A262395RadiusData

open A262395OrdinaryComposition A262395PlantedSeries PowerSeries Finset

theorem zz13 (r : ℚ) :
    (∑ n ∈ range 64, correctionTerm (r : ℝ) n) = (correctionPrefix r : ℝ) := by
  rw [correctionPrefix, Rat.cast_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [correctionTerm, correctionDataExact (mem_range.mp hn)]
  simp only [Rat.cast_mul, Rat.cast_pow]

theorem correctionValue_upper : correctionEval (rL : ℝ) ≤ (hU : ℝ) := by
  have ht := zz0u (r := (rL : ℝ)) (by norm_num [rL]) (by norm_num [rL]) 64
  refine ht.2.trans ?_
  rw [zz13]
  exact_mod_cast correctionLowData

theorem correctionValue_lower : (hL : ℝ) ≤ correctionEval (rU : ℝ) := by
  have ht := zz0u (r := (rU : ℝ)) (by norm_num [rU]) (by norm_num [rU]) 64
  refine le_trans ?_ ht.1
  rw [zz13]
  exact_mod_cast correctionHighData

theorem exp_lower_cast {x : ℚ} (hx : 0 ≤ (x : ℝ)) : (expLower x : ℝ) ≤ Real.exp (x : ℝ) := by
  simpa [expLower, Rat.cast_sum] using Real.sum_le_exp_of_nonneg hx 16

theorem zz64 {x : ℚ} (hx : 0 ≤ (x : ℝ)) (hx' : (x : ℝ) ≤ 1) :
    Real.exp (x : ℝ) ≤ (expUpper x : ℝ) := by
  simpa [expUpper, expLower, Rat.cast_sum, show (16 : ℝ)+1 = 17 by norm_num] using
    Real.exp_bound' hx hx' (n := 16) (by decide)

theorem criticalAtLower : criticalMap (rL : ℝ) < 1 := by
  have h₁ : Real.exp 1 ≤ (expUpper 1 : ℝ) := by
    simpa using zz64 (x := 1) (by norm_num) (by norm_num)
  have h₂ : Real.exp (correctionEval (rL : ℝ)) ≤ (expUpper hU : ℝ) :=
    (Real.exp_le_exp.mpr correctionValue_upper).trans
      (zz64 (by norm_num [hU]) (by norm_num [hU]))
  have hr : (0 : ℝ) ≤ (rL : ℝ) := by norm_num [rL]
  have hx : (0 : ℝ) ≤ (expUpper 1 : ℝ) := (Real.exp_nonneg _).trans h₁
  unfold criticalMap
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hr) h₂
    (Real.exp_nonneg _) (mul_nonneg hx hr)) ?_
  exact_mod_cast radiusLowerData

theorem criticalAtUpper : 1 < criticalMap (rU : ℝ) := by
  have h₁ : (expLower 1 : ℝ) ≤ Real.exp 1 := by
    simpa using exp_lower_cast (x := 1) (by norm_num)
  have h₂ : (expLower hL : ℝ) ≤ Real.exp (correctionEval (rU : ℝ)) :=
    (exp_lower_cast (by norm_num [hL])).trans (Real.exp_le_exp.mpr correctionValue_lower)
  have hPos : (0 : ℝ) ≤ (expLower hL : ℝ) := by
    have h : (0 : ℚ) ≤ expLower hL := by
      unfold expLower
      exact sum_nonneg fun k _ => div_nonneg (pow_nonneg (by norm_num [hL]) k) (by positivity)
    exact_mod_cast h
  unfold criticalMap
  have hr : (0 : ℝ) ≤ (rU : ℝ) := by norm_num [rU]
  refine lt_of_lt_of_le ?_ (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hr) h₂ hPos
    (mul_nonneg (Real.exp_nonneg _) hr))
  exact_mod_cast radiusUpperData

/-- The exact rational bracket used for the analytic tail. Both endpoint signs
are certified from the corresponding Lean-enumerated rooted-tree counts. -/
theorem zz4k : ∃ r ∈ Set.Icc (rL : ℝ) (rU : ℝ),
    HasSum (fun n => coeff n (renewalLaw r)) 1 ∧ HasSum (fun n => r^n * (ordinary n : ℝ)) 1 := by
  obtain ⟨r, hr, he⟩ := zz5d (a := (rL : ℝ)) (b := (rU : ℝ))
    (by norm_num [rL]) (by norm_num [rL,rU]) (by norm_num [rU]) criticalAtLower.le criticalAtUpper.le
  have hr₀ : 0 ≤ r := le_trans (by norm_num [rL]) hr.1
  have hr₁ : r < 1/2 := lt_of_le_of_lt hr.2 (by norm_num [rU])
  have hp := zz2k hr₀ hr₁
  rw [he] at hp
  refine ⟨r,hr,hp,?_⟩
  simpa only [zz0h] using zz0v hr₀ hp


end A262395RadiusData

namespace A262395Cutoff58

open PowerSeries Finset A262395RadiusData A262395RenewalMoment A262395RenewalScalar
open scoped PowerSeries

private theorem cube_tangent {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) :
    3 * c * u^2 - c^3 ≤ 2 * u^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (u-c)) (show 0 ≤ 2*u+c by positivity)]

theorem scale_split (j a b : ℕ) (hj : 0 < j) :
    scale (a+b) / Real.sqrt (j+1 : ℕ) ≤ scale a / Real.sqrt j + scale b := by
  let J : ℝ := j
  let A : ℝ := a
  let B : ℝ := b
  have hJ : 0 < J := by
    change (0 : ℝ) < (j : ℝ)
    exact_mod_cast hj
  have hJ1 : 0 < J+1 := by positivity
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  let u := Real.sqrt (A/J)
  let v := Real.sqrt B
  let c := Real.sqrt ((A+B)/(J+1))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hu2 : J*u^2 = A := by
    unfold u
    rw [Real.sq_sqrt (div_nonneg hA hJ.le), mul_div_cancel₀ _ hJ.ne']
  have hv2 : v^2 = B := Real.sq_sqrt hB
  have hc2 : (J+1)*c^2 = A+B := by
    unfold c
    rw [Real.sq_sqrt (div_nonneg (add_nonneg hA hB) hJ1.le), mul_div_cancel₀ _ hJ1.ne']
  have htan := mul_le_mul_of_nonneg_left (cube_tangent hu hc) hJ.le
  have hmean : (J+1)*c^3 ≤ J*u^3+v^3 := by
    nlinarith only [htan, cube_tangent hv hc,
      congrArg (fun t : ℝ => c*t) hu2,
      congrArg (fun t : ℝ => c*t) hv2,
      congrArg (fun t : ℝ => c*t) hc2]
  rw [scale, scale, scale, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  change (A+B)*Real.sqrt (A+B)/Real.sqrt (J+1) ≤ A*Real.sqrt A/Real.sqrt J+B*v
  rw [mul_div_assoc, mul_div_assoc, ← Real.sqrt_div (add_nonneg hA hB), ← Real.sqrt_div hA]
  change (A+B)*c ≤ A*u+B*v
  calc
    _ = (J+1)*c^3 := by rw [← hc2]; ring
    _ ≤ J*u^3+v^3 := hmean
    _ = _ := by rw [← hu2, ← hv2]; ring

/-- Mark the size of one increment with the weight n√n. -/
noncomputable def weightedLaw (P : ℝ⟦X⟧) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => scale n * coeff n P

theorem zz0x (P : ℝ⟦X⟧) (n : ℕ) :
    coeff n (weightedLaw P) = scale n * coeff n P := coeff_mk _ _

/-- Jensen's inequality on each ordered convolution, with one marked factor. -/
theorem marked_power_bound (P : ℝ⟦X⟧) (hP : ∀ n, 0 ≤ coeff n P) (k n : ℕ) :
    scale n * coeff n (P^(k+1)) ≤ scale (k+1) * coeff n (weightedLaw P * P^k) := by
  let W := weightedLaw P
  have h (k : ℕ) : ∀ n, scale n / Real.sqrt (k+1 : ℕ) * coeff n (P^(k+1)) ≤
      ((k+1 : ℕ) : ℝ) * coeff n (W*P^k) := by
    induction k with
    | zero => intro n; simp [W, zz0x]
    | succ k ih =>
      intro n
      have hpow : P^(k+1+1) = P^(k+1)*P := pow_succ _ _
      have hassoc : (W*P^k)*P = W*P^(k+1) := by rw [pow_succ, mul_assoc]
      have hcomm : P^(k+1)*W = W*P^(k+1) := mul_comm _ _
      change scale n / Real.sqrt (k+1+1 : ℕ) * coeff n (P^(k+1+1)) ≤
        ((k+1+1 : ℕ) : ℝ) * coeff n (W*P^(k+1))
      rw [hpow, coeff_mul, mul_sum]
      calc
        _ ≤ ∑ i ∈ antidiagonal n,
            (((k+1 : ℕ) : ℝ) * (coeff i.1 (W*P^k) * coeff i.2 P)
              + coeff i.1 (P^(k+1)) * coeff i.2 W) := by
          refine sum_le_sum fun i hi => ?_
          have hs := scale_split (k+1) i.1 i.2 (Nat.succ_pos _)
          rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hi] at hs
          have hp := zz04 P hP (k+1) i.1
          have hq := hP i.2
          calc
            _ ≤ (scale i.1 / Real.sqrt (k+1 : ℕ) + scale i.2) *
                (coeff i.1 (P^(k+1)) * coeff i.2 P) :=
              mul_le_mul_of_nonneg_right hs (mul_nonneg hp hq)
            _ = (scale i.1 / Real.sqrt (k+1 : ℕ) * coeff i.1 (P^(k+1))) * coeff i.2 P
                + coeff i.1 (P^(k+1)) * coeff i.2 W := by
              rw [show coeff i.2 W = scale i.2 * coeff i.2 P from zz0x _ _]
              ring
            _ ≤ _ := by
              have hLeft : (scale i.1 / Real.sqrt (k+1 : ℕ) * coeff i.1 (P^(k+1))) * coeff i.2 P ≤
                  ((k+1 : ℕ) : ℝ) * (coeff i.1 (W*P^k) * coeff i.2 P) := by
                rw [← mul_assoc (((k+1 : ℕ) : ℝ))]
                exact mul_le_mul_of_nonneg_right (ih i.1) hq
              exact add_le_add hLeft le_rfl
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← coeff_mul, ← coeff_mul, hassoc, hcomm]
          push_cast
          ring
  have hs : 0 < Real.sqrt (k+1 : ℕ) := Real.sqrt_pos.2 (by positivity)
  have hm := mul_le_mul_of_nonneg_right (h k n) hs.le
  calc
    _ = scale n / Real.sqrt (k+1 : ℕ) * coeff n (P^(k+1)) * Real.sqrt (k+1 : ℕ) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hs.ne']
    _ ≤ _ := hm
    _ = _ := by unfold scale; ring

theorem zz3u {P : ℝ⟦X⟧} (hP0 : constantCoeff P = 0)
    (hP : ∀ n, 0 ≤ coeff n P) (n : ℕ) : 0 ≤ coeff n (renewalInverse P) := by
  rw [zz2l hP0]
  exact sum_nonneg fun k _ => zz04 P hP k n

private theorem zz58 {P : ℝ⟦X⟧} (hP0 : constantCoeff P = 0)
    {i n : ℕ} (hi : i ≤ n) :
    coeff i (renewalInverse P) = ∑ k ∈ range (n+1), coeff i (P^k) := by
  rw [zz2l hP0]
  refine sum_subset (range_mono (Nat.succ_le_succ hi)) fun k _ hk => ?_
  have hdiv := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hP0) k
  exact X_pow_dvd_iff.mp hdiv i (by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hk)

theorem marked_power_sum {P : ℝ⟦X⟧} (hP0 : constantCoeff P = 0) (n : ℕ) :
    (∑ k ∈ range (n+1), coeff n (weightedLaw P * P^k)) =
      coeff n (weightedLaw P * renewalInverse P) := by
  let W := weightedLaw P
  change (∑ k ∈ range (n+1), coeff n (W*P^k)) = coeff n (W*renewalInverse P)
  simp_rw [coeff_mul n, sum_comm (s := range (n+1)) (t := antidiagonal n)]
  refine sum_congr rfl fun i hi => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  rw [← mul_sum, zz58 hP0 (show i.2 ≤ n by omega)]

end A262395Cutoff58

namespace A262395RenewalSeries

open PowerSeries Finset

private theorem finite_tails (p : ℕ → ℝ) (h0 : p 0 = 0) (n : ℕ) :
    (∑ i ∈ range n, (1 - ∑ j ∈ range (i+2), p j)) =
      (∑ j ∈ range (n+1), (j : ℝ)*p j) - (∑ j ∈ range (n+1), p j) +
        (n : ℝ)*(1-(∑ j ∈ range (n+1), p j)) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ (n := n), ih, sum_range_succ (n := n+1) (f := fun j => (j : ℝ)*p j),
      sum_range_succ (n := n+1) (f := p)]
    push_cast
    ring

/-- A finite sum of overshoot tails is bounded by the excess mean. -/
theorem zz6g {p : ℕ → ℝ} {m : ℝ} (hp : ∀ n, 0 ≤ p n) (h0 : p 0 = 0)
    (h1 : HasSum p 1) (hm : HasSum (fun n : ℕ => (n : ℝ)*p n) m) (n : ℕ) :
    (∑ i ∈ range n, (1 - ∑ j ∈ range (i+2), p j)) ≤ m-1 := by
  have hptail := (summable_nat_add_iff (n+1)).mpr h1.summable
  have hmtail := (summable_nat_add_iff (n+1)).mpr hm.summable
  have hP : (∑ j ∈ range (n+1), p j) + ∑' k, p (k+(n+1)) = 1 := by
    rw [h1.summable.sum_add_tsum_nat_add (n+1), h1.tsum_eq]
  have hM : (∑ j ∈ range (n+1), (j : ℝ)*p j) +
      ∑' k, ((k+(n+1) : ℕ) : ℝ)*p (k+(n+1)) = m := by
    rw [hm.summable.sum_add_tsum_nat_add (n+1), hm.tsum_eq]
  have htail : ((n : ℝ)+1) * (∑' k, p (k+(n+1))) ≤
      ∑' k, ((k+(n+1) : ℕ) : ℝ)*p (k+(n+1)) := by
    rw [← hptail.tsum_mul_left]
    exact (hptail.mul_left _).tsum_le_tsum (fun k =>
      mul_le_mul_of_nonneg_right (by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        push_cast
        linarith only [hk]) (hp (k+(n+1)))) hmtail
  rw [finite_tails p h0 n]
  have he : (∑ j ∈ range (n+1), p j) = 1 - ∑' k, p (k+(n+1)) := by linarith only [hP]
  rw [he]
  linarith only [hM, htail]

theorem zz3d {P V : ℝ⟦X⟧} {m : ℝ}
    (hv : (1-P)*V = 1) (h0 : coeff 0 P = 0) (hP : ∀ i, 0 ≤ coeff i P) (hV : ∀ i, 0 ≤ coeff i V)
    (h1 : HasSum (fun i => coeff i P) 1) (hM : HasSum (fun i : ℕ => (i : ℝ)*coeff i P) m) (n : ℕ) :
    2-m ≤ coeff n V ∧ coeff n V ≤ 1 := by
  have hs (j : ℕ) : (∑ i ∈ range (j+1), coeff i P) ≤ 1 :=
    (h1.summable.sum_le_tsum (range (j+1)) (fun i _ => hP i)).trans_eq h1.tsum_eq
  obtain ⟨hl, hr⟩ := renewal_mass_bounds hv h0 hV hs n
  have h := zz6g hP h0 h1 hM n
  simp only [zz16] at hl
  exact ⟨by linarith only [hl,h], hr⟩


end A262395RenewalSeries

namespace A262395Cutoff58

open PowerSeries Finset A262395RadiusData A262395OrdinaryComposition A262395CayleySeries
open A262395CayleyMass A262395RenewalMoment A262395RenewalScalar A262395RenewalSeries
open scoped PowerSeries

private theorem cayley_weight {k : ℕ} (hk : 0 < k) :
    9/25 < scale k * coeff k cayleySeries ∧ scale k * coeff k cayleySeries < 2/5 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [zz1p, scale]
  exact zz23 hk

end A262395Cutoff58

namespace A262395RadiusData

open A262395OrdinaryComposition PowerSeries Finset

private theorem zz53 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1/2) :
    correctionEval a ≤ correctionEval b :=
  (zz0t ha (hab.trans_lt hb)).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab i)
      (by exact_mod_cast zz18 i))
    (zz0t (ha.trans hab) hb)

private def tiltedRadius : ℚ := (5/4)*rU

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem tiltedUpperData : correctionPrefix tiltedRadius +
    (2*tiltedRadius)^64/(1-2*tiltedRadius) ≤ 155/1000 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem tiltedLowerData : (837/10000 : ℚ) ≤ correctionPrefix rL := by decide +kernel

private theorem tiltedEval_upper : correctionEval (tiltedRadius : ℝ) ≤ 155/1000 := by
  refine (zz0u (r := (tiltedRadius : ℝ)) (by norm_num [tiltedRadius, rU])
    (by norm_num [tiltedRadius, rU]) 64).2.trans ?_
  rw [zz13]
  simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr tiltedUpperData

private theorem tiltedEval_lower : (837/10000 : ℝ) ≤ correctionEval (rL : ℝ) := by
  refine le_trans ?_ (zz0u (r := (rL : ℝ))
    (by norm_num [rL]) (by norm_num [rL]) 64).1
  rw [zz13]
  simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr tiltedLowerData

private theorem renewalLaw_tilt_coeff (r : ℝ) (i : ℕ) :
    coeff i (renewalLaw ((5/4)*r)) = (5/4 : ℝ)^i * coeff i (renewalLaw r) := by
  simp only [renewalLaw, map_smul, coeff_rescale, smul_eq_mul, mul_pow]
  ring

private theorem zz7v {r : ℝ} (hR : (rL : ℝ) ≤ r) (hU : r ≤ (rU : ℝ))
    (hC : criticalMap r = 1) : criticalMap ((5/4)*r) ≤ 1343/1000 := by
  have hrL : 0 ≤ (rL : ℝ) := by norm_num [rL]
  have hr := hrL.trans hR
  have hUpper : (5/4)*r ≤ (tiltedRadius : ℝ) := by
    unfold tiltedRadius
    push_cast
    exact mul_le_mul_of_nonneg_left hU (by norm_num)
  have hLow := tiltedEval_lower.trans
    (zz53 hrL hR (hU.trans_lt (by norm_num [rU])))
  have hHigh := (zz53 (mul_nonneg (by norm_num) hr) hUpper
    (by norm_num [tiltedRadius, rU])).trans tiltedEval_upper
  have hDiff : correctionEval ((5/4)*r)-correctionEval r ≤ (713/10000 : ℝ) := by
    linarith only [hLow, hHigh]
  have hExp : Real.exp (correctionEval ((5/4)*r)-correctionEval r) ≤
      (expUpper (713/10000 : ℚ) : ℝ) :=
    (Real.exp_le_exp.mpr hDiff).trans
      (by simpa using zz64 (x := 713/10000) (by norm_num) (by norm_num))
  have hRatio : criticalMap ((5/4)*r) = (5/4 : ℝ)*
      Real.exp (correctionEval ((5/4)*r)-correctionEval r) := by
    calc
      _ = (5/4 : ℝ)*criticalMap r*Real.exp (correctionEval ((5/4)*r)-correctionEval r) := by
        unfold criticalMap
        rw [Real.exp_sub]
        field_simp [Real.exp_ne_zero]
      _ = _ := by rw [hC, mul_one]
  rw [hRatio]
  refine (mul_le_mul_of_nonneg_left hExp (by norm_num)).trans ?_
  have he : (5/4 : ℚ)*expUpper (713/10000) ≤ 1343/1000 := by decide +kernel
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr he

theorem renewalLaw_tilt58 {r : ℝ} (hR : (rL : ℝ) ≤ r) (hU : r ≤ (rU : ℝ))
    (hLaw : HasSum (fun i => coeff i (renewalLaw r)) 1) :
    ∃ E : ℝ, E ≤ 1343/1000 ∧ HasSum (fun i => (5/4 : ℝ)^i * coeff i (renewalLaw r)) E := by
  have hr : 0 ≤ r := (by norm_num [rL] : (0 : ℝ) ≤ (rL : ℝ)).trans hR
  have hc := (zz2k hr (hU.trans_lt (by norm_num [rU]))).unique hLaw
  refine ⟨_, zz7v hR hU hc, ?_⟩
  rw [← show (fun i => coeff i (renewalLaw ((5/4)*r))) =
    (fun i => (5/4 : ℝ)^i * coeff i (renewalLaw r)) from funext (renewalLaw_tilt_coeff r)]
  exact zz2k (mul_nonneg (by norm_num) hr) (by
    exact (mul_le_mul_of_nonneg_left hU (by norm_num : (0 : ℝ) ≤ 5/4)).trans_lt (by norm_num [rU]))

end A262395RadiusData

namespace A262395Cutoff58

open PowerSeries Finset A262395RenewalScalar

private theorem tilt_mean_power (k : ℕ) :
    (5/16 : ℝ)*(k : ℝ) ≤ (5/4 : ℝ)^(k+1)-5/4 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ _ (k+1)]
    push_cast
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [ih, hk]

private theorem tilt_weight_step (k : ℕ) :
    (k : ℝ)+6 ≤ (2 : ℝ)*(5/4 : ℝ)^(k+5) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : k.succ+5 = (k+5)+1 := by omega
    rw [h, pow_succ]
    push_cast
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [ih, hk]

private theorem tilt_weight_quadratic (j : ℕ) (hj : 0 < j) :
    (j : ℝ)*((j : ℝ)+1)/2 ≤ 1+8*((5/4 : ℝ)^j-5/4) := by
  by_cases h : j < 5
  · interval_cases j <;> norm_num
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 5 ≤ j by omega)
  subst j
  rw [Nat.add_comm]
  clear h hj
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : k.succ+5 = (k+5)+1 := by omega
    rw [h, pow_succ]
    push_cast at ih ⊢
    have hstep := tilt_weight_step k
    nlinarith only [ih, hstep]

private theorem tilt_weight_power (j : ℕ) (hj : 0 < j) :
    scale j ≤ 1+8*((5/4 : ℝ)^j-5/4) := by
  have hsq := Real.sq_sqrt (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have havg : Real.sqrt (j : ℝ) ≤ ((j : ℝ)+1)/2 := by
    nlinarith only [hsq, sq_nonneg (Real.sqrt (j : ℝ)-1)]
  exact (show scale j ≤ (j : ℝ)*((j : ℝ)+1)/2 by
    simpa only [scale, mul_div_assoc] using
      mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg j)).trans (tilt_weight_quadratic j hj)

private theorem tilt_mean_le {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (h0 : p 0 = 0)
    {E : ℝ} (hLaw : HasSum p 1) (hTilt : HasSum (fun i => (5/4 : ℝ)^i*p i) E) :
    ∃ μ : ℝ, μ ≤ 1+(E-5/4)/(5/16) ∧ HasSum (fun i : ℕ => (i : ℝ)*p i) μ := by
  have hMajor := (hLaw.add ((hTilt.sub (hLaw.mul_left (5/4 : ℝ))).mul_left (16/5 : ℝ)))
  have hLe (i : ℕ) : (i : ℝ)*p i ≤ p i+(16/5)*((5/4 : ℝ)^i*p i-(5/4)*p i) := by
    cases i with
    | zero => simp [h0]
    | succ i =>
      have ht := mul_le_mul_of_nonneg_right (tilt_mean_power i) (hp (i+1))
      push_cast
      nlinarith only [ht]
  have hs := hMajor.summable.of_nonneg_of_le (fun i =>
    mul_nonneg (Nat.cast_nonneg _) (hp i)) hLe
  have hb := hs.tsum_le_tsum hLe hMajor.summable
  rw [hMajor.tsum_eq] at hb
  exact ⟨_, by linarith only [hb], hs.hasSum⟩

private theorem zz66 {P : ℝ⟦X⟧} (hP : ∀ i, 0 ≤ coeff i P)
    (hP0 : coeff 0 P = 0) (hV : ∀ i, coeff i (A262395RadiusData.renewalInverse P) ≤ 1)
    {E : ℝ} (hLaw : HasSum (fun i => coeff i P) 1)
    (hTilt : HasSum (fun i => (5/4 : ℝ)^i*coeff i P) E) (n : ℕ) :
    coeff n (weightedLaw P*A262395RadiusData.renewalInverse P) ≤ 1+8*(E-5/4) := by
  have hMajor := hLaw.add ((hTilt.sub (hLaw.mul_left (5/4 : ℝ))).mul_left 8)
  have hLe (i : ℕ) : coeff i (weightedLaw P) ≤
      coeff i P+8*((5/4 : ℝ)^i*coeff i P-(5/4)*coeff i P) := by
    rw [zz0x]
    cases i with
    | zero => simp [hP0]
    | succ i =>
      calc
        _ ≤ (1+8*((5/4 : ℝ)^(i+1)-5/4))*coeff (i+1) P :=
          mul_le_mul_of_nonneg_right (tilt_weight_power (i+1) (by omega)) (hP _)
        _ = _ := by ring
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ i ∈ range (n+1), coeff i (weightedLaw P) := by
      refine sum_le_sum fun i _ => ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hV (n-i))
        (by rw [zz0x]; exact mul_nonneg (zz0z _) (hP _))
    _ ≤ _ := by
      have hNN (i : ℕ) : 0 ≤ coeff i P+8*((5/4 : ℝ)^i*coeff i P-(5/4)*coeff i P) :=
        (by rw [zz0x]; exact mul_nonneg (zz0z _) (hP _) : 0 ≤ coeff i (weightedLaw P)).trans (hLe i)
      simpa only [mul_one] using (sum_le_sum (fun i (_ : i ∈ range (n+1)) => hLe i)).trans
        ((hMajor.summable.sum_le_tsum (range (n+1)) (fun i _ => hNN i)).trans_eq hMajor.tsum_eq)

end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries Finset A262395RadiusData A262395OrdinaryComposition A262395CayleySeries
open A262395CayleyMass A262395RenewalMoment A262395RenewalScalar A262395RenewalSeries

private theorem cayley_marked_upper {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    scale (n+1) * coeff (n+1) (normalizedOrdinary r) ≤
      (2/5 : ℝ)*coeff (n+1) (weightedLaw (renewalLaw r) * renewalInverse (renewalLaw r)) := by
  let P := renewalLaw r
  let W := weightedLaw P
  have hP (i : ℕ) := zz1h hr i
  have hW (i : ℕ) : 0 ≤ coeff i W := by
    rw [show coeff i W = scale i * coeff i P from zz0x P i]
    exact mul_nonneg (zz0z i) (hP i)
  have hmarked (k : ℕ) : 0 ≤ coeff (n+1) (W*P^k) := by
    rw [coeff_mul]
    exact sum_nonneg fun i _ => mul_nonneg (hW i.1) (zz04 P hP k i.2)
  rw [zz1y, sum_range_succ']
  simp only [coeff_zero_eq_constantCoeff_apply cayleySeries, zz21, zero_mul, add_zero]
  change scale (n+1) * (∑ k ∈ range (n+1), coeff (k+1) cayleySeries * coeff (n+1) (P^(k+1))) ≤
    (2/5 : ℝ)*coeff (n+1) (W*renewalInverse P)
  calc
    _ ≤ (2/5 : ℝ) * (∑ k ∈ range (n+1), coeff (n+1) (W*P^k)) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun k _ => ?_
      calc
        _ = coeff (k+1) cayleySeries * (scale (n+1)*coeff (n+1) (P^(k+1))) := by ring
        _ ≤ coeff (k+1) cayleySeries * (scale (k+1)*coeff (n+1) (W*P^k)) :=
          mul_le_mul_of_nonneg_left (marked_power_bound P hP k (n+1)) (zz1u _)
        _ = (scale (k+1)*coeff (k+1) cayleySeries) * coeff (n+1) (W*P^k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (cayley_weight (Nat.succ_pos k)).2.le (hmarked k)
    _ ≤ (2/5 : ℝ) * (∑ k ∈ range (n+1+1), coeff (n+1) (W*P^k)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr (by omega)) (fun i _ _ => hmarked i)) (by norm_num)
    _ = _ := by rw [marked_power_sum (zz0k r)]

/-- The one exponential moment controls the marked renewal convolution. -/
theorem zz5a {r μ E : ℝ} (hr : 0 ≤ r)
    (hLaw : HasSum (fun i => coeff i (renewalLaw r)) 1)
    (hMean : HasSum (fun i : ℕ => (i : ℝ)*coeff i (renewalLaw r)) μ)
    (hTilt : HasSum (fun i => (5/4 : ℝ)^i*coeff i (renewalLaw r)) E)
    (hE : E ≤ 1343/1000) (n : ℕ) : scale n * coeff n (normalizedOrdinary r) < 7/10 := by
  cases n with
  | zero => norm_num [scale]
  | succ n =>
    have hP0 := zz0k r
    have hP (i : ℕ) := zz1h hr i
    have h0 : coeff 0 (renewalLaw r) = 0 := by rw [coeff_zero_eq_constantCoeff, hP0]
    have hV i := (zz3d (zz37 hP0) h0 hP
      (zz3u hP0 hP) hLaw hMean i).2
    have h := (cayley_marked_upper hr n).trans (mul_le_mul_of_nonneg_left
      (zz66 hP h0 hV hLaw hTilt (n+1)) (by norm_num))
    linarith only [h, hE]

/-- The renewal mass and monotonicity of the Cayley weight suffice for a uniform lower bound. -/
theorem zz5b {r μ : ℝ} (hr : 0 ≤ r)
    (hLaw : HasSum (fun i => coeff i (renewalLaw r)) 1)
    (hMean : HasSum (fun i : ℕ => (i : ℝ)*coeff i (renewalLaw r)) μ)
    (hμ : μ ≤ 12976/10000) {n : ℕ} (hn : 0 < n) :
    1/4 < scale n * coeff n (normalizedOrdinary r) := by
  let P := renewalLaw r
  have hP0 := zz0k r
  have hP (i : ℕ) := zz1h hr i
  have hV := (zz3d (zz37 hP0)
    (by rw [coeff_zero_eq_constantCoeff, hP0]) hP (zz3u hP0 hP) hLaw hMean n).1
  change 2-μ ≤ coeff n (renewalInverse P) at hV
  have hBound : (9/25 : ℝ)*coeff n (renewalInverse P) ≤ scale n*coeff n (normalizedOrdinary r) := by
    rw [zz2l hP0, zz1y, mul_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases h0 : k = 0
    · subst k
      simp [coeff_one, hn.ne']
    have hWeight : scale k ≤ scale n := by
      unfold scale
      exact mul_le_mul (by exact_mod_cast hkn) (Real.sqrt_le_sqrt (by exact_mod_cast hkn))
        (Real.sqrt_nonneg _) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((cayley_weight (Nat.pos_of_ne_zero h0)).1.le.trans
        (mul_le_mul_of_nonneg_right hWeight (zz1u k)))
      (zz04 P hP k n)
  linarith only [hV, hBound, hμ]

end A262395Cutoff58

namespace A262395RadiusData

open A262395OrdinaryComposition PowerSeries

theorem zz7q : ∃ r : ℝ,
    (581654 / 1000000 : ℝ)^2 ≤ r ∧ r ≤ (581655 / 1000000 : ℝ)^2 ∧
      HasSum (fun n => coeff n (renewalLaw r)) 1 := by
  obtain ⟨r, hRadius, hLaw, _⟩ := zz4k
  refine ⟨r, ?_, ?_, hLaw⟩
  · simpa [rL] using hRadius.1
  · simpa [rU] using hRadius.2

end A262395RadiusData

namespace A262395Cutoff58

open PowerSeries Finset A262395RadiusData A262395OrdinaryComposition A262395CayleySeries
open A262395SubstitutionMass A262395RenewalScalar A262395PlantedSeries
open scoped PowerSeries

private def tailMassPrefix : ℚ := ∑ i ∈ range 29, (smallOrdinary i : ℚ)*rL^i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem tailMassData : 1-1651/10000 < tailMassPrefix := by decide +kernel

/-- The tail from degree 29 of the normalized ordinary series has mass below .1651. -/
theorem zz44
    (hData : ∀ i : ℕ, i < 29 → ordinary i = smallOrdinary i)
    {r : ℝ} (hR : (rL : ℝ) ≤ r) (hLaw : HasSum (fun i => coeff i (renewalLaw r)) 1) :
    (∑' i : ℕ, coeff (i+29) (normalizedOrdinary r)) < 1651/10000 := by
  have hrL : 0 ≤ (rL : ℝ) := by norm_num [rL]
  have hSum := zz0v (hrL.trans hR) hLaw
  have hPrefix : (tailMassPrefix : ℝ) ≤ ∑ i ∈ range 29, coeff i (normalizedOrdinary r) := by
    rw [tailMassPrefix, Rat.cast_sum]
    refine sum_le_sum fun i hi => ?_
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, zz0h, hData i (mem_range.mp hi), Rat.cast_natCast]
    rw [mul_comm (r^i)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrL hR _) (by positivity)
  have hExact : (1-1651/10000 : ℝ) < (tailMassPrefix : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr tailMassData
  have hBreak := hSum.summable.sum_add_tsum_nat_add 29
  rw [hSum.tsum_eq] at hBreak
  linarith only [hBreak, hPrefix, hExact]

/-- The three ordinary estimates needed by the cutoff-58 perturbation argument. -/
theorem zz4q {r : ℝ} (hR : (rL : ℝ) ≤ r) (hU : r ≤ (rU : ℝ))
    (hLaw : HasSum (fun i => coeff i (renewalLaw r)) 1) :
    (∀ n : ℕ, scale n * coeff n (normalizedOrdinary r) < 7/10) ∧
    (∀ n : ℕ, 29 ≤ n → 1/4 < scale n * coeff n (normalizedOrdinary r)) ∧
    (∑' i : ℕ, coeff (i+29) (normalizedOrdinary r)) < 1651/10000 := by
  have hr : 0 ≤ r := (by norm_num [rL] : (0 : ℝ) ≤ (rL : ℝ)).trans hR
  obtain ⟨E, hE, hTilt⟩ := renewalLaw_tilt58 hR hU hLaw
  obtain ⟨μ, hμ, hMean⟩ := tilt_mean_le (zz1h hr)
    (by rw [coeff_zero_eq_constantCoeff, zz0k]) hLaw hTilt
  exact ⟨zz5a hr hLaw hMean hTilt hE,
    fun _ hn => zz5b hr hLaw hMean (by linarith only [hμ, hE]) (by omega),
    zz44 (fun _ hi => zz5j (by omega)) hR hLaw⟩


end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries A262395RadiusData A262395OrdinaryComposition A262395PlantedSeries
open A262395RenewalScalar A262395Euler
open scoped PowerSeries

noncomputable def ordinaryTail29 : Series := ordinarySeries - ordinaryTrunc28

theorem zz0s (n : ℕ) :
    coeff n ordinaryTail29 = if 29 ≤ n then ordinary n else 0 := by
  rw [ordinaryTail29, map_sub, ordinarySeries, ordinaryTrunc28, coeff_mk, coeff_mk]
  by_cases h : 29 ≤ n
  · rw [if_neg (by omega : ¬n ≤ 28), sub_zero, if_pos h]
  · rw [if_pos (by omega : n ≤ 28), sub_self, if_neg h]

noncomputable def ordinaryDelta58 : Series := expand 2 (by decide) ordinaryTail29

noncomputable def scaledDelta58 (ρ : ℝ) : ℝ⟦X⟧ :=
  expand 2 (by decide) (rescale ρ (ordinaryTail29.map (Rat.castHom ℝ)))

theorem scaledDelta58_of_sqrt {ρ : ℝ} (hρ : 0 ≤ ρ) :
    rescale (Real.sqrt ρ) (ordinaryDelta58.map (Rat.castHom ℝ)) = scaledDelta58 ρ := by
  ext n
  rw [ordinaryDelta58, scaledDelta58, map_expand, coeff_rescale]
  by_cases h : 2 ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [coeff_expand_mul, coeff_expand_mul, coeff_rescale, pow_mul, Real.sq_sqrt hρ]
  · rw [coeff_expand_of_not_dvd _ _ _ h, coeff_expand_of_not_dvd _ _ _ h, mul_zero]

theorem zz0p (ρ : ℝ) (n : ℕ) : coeff (2*n) (scaledDelta58 ρ) =
    if 29 ≤ n then coeff n (normalizedOrdinary ρ) else 0 := by
  rw [scaledDelta58, coeff_expand_mul, coeff_rescale, coeff_map,
    zz0s, zz0h]
  split <;> simp

theorem zz2f (ρ : ℝ) {n : ℕ} (h : ¬ 2 ∣ n) : coeff n (scaledDelta58 ρ) = 0 := by
  rw [scaledDelta58, coeff_expand_of_not_dvd _ _ _ h]

theorem scaledDelta58_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) : 0 ≤ coeff n (scaledDelta58 ρ) := by
  by_cases hd : 2 ∣ n
  · obtain ⟨k,rfl⟩ := hd
    rw [zz0p]
    split
    · rw [zz0h]
      have ho : 0 ≤ ordinary k := by unfold ordinary; positivity
      exact mul_nonneg (pow_nonneg hρ _) (by exact_mod_cast ho)
    · exact le_rfl
  · rw [zz2f ρ hd]

theorem zz4d {ρ : ℝ} (hr : 0 ≤ ρ)
    (hLaw : HasSum (fun n => coeff n (renewalLaw ρ)) 1) :
    HasSum (fun n => coeff n (scaledDelta58 ρ)) (∑' n : ℕ, coeff (n+29) (normalizedOrdinary ρ)) := by
  let g (n : ℕ) := 2*(n+29)
  have hg : Function.Injective g := by intro a b h; dsimp [g] at h; omega
  have hZero (n : ℕ) (hn : n ∉ Set.range g) : coeff n (scaledDelta58 ρ) = 0 := by
    by_cases hd : 2 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have hk : ¬29 ≤ k := by
        intro h
        exact hn ⟨k-29, by dsimp [g]; omega⟩
      rw [zz0p, if_neg hk]
    · exact zz2f ρ hd
  apply (hg.hasSum_iff hZero).1
  have hs := (summable_nat_add_iff 29).mpr (zz0v hr hLaw).summable
  have he : (fun n => coeff n (scaledDelta58 ρ)) ∘ g = fun n : ℕ => coeff (n+29) (normalizedOrdinary ρ) := by
    funext n
    change coeff (2*(n+29)) (scaledDelta58 ρ) = _
    rw [zz0p, if_pos (by omega)]
  rw [he]
  exact hs.hasSum

theorem scaledDelta58_bounds {ρ : ℝ} (hR : (rL : ℝ) ≤ ρ) (hU : ρ ≤ (rU : ℝ))
    (hLaw : HasSum (fun n => coeff n (renewalLaw ρ)) 1) :
    (∀ n : ℕ, scale (n/2) * coeff n (scaledDelta58 ρ) < 7/10) ∧
    (∀ n : ℕ, 29 ≤ n → 1/4 < scale n * coeff (2*n) (scaledDelta58 ρ)) ∧
    (∑' n : ℕ, coeff n (scaledDelta58 ρ)) < 1651/10000 := by
  obtain ⟨hUpper, hLower, hMass⟩ := zz4q hR hU hLaw
  refine ⟨?_, ?_, ?_⟩
  · intro n
    by_cases hd : 2 ∣ n
    · obtain ⟨k,rfl⟩ := hd
      rw [zz0p, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      split
      · exact hUpper k
      · norm_num
    · rw [zz2f ρ hd, mul_zero]
      norm_num
  · intro n hn
    rw [zz0p, if_pos hn]
    exact hLower n hn
  · rw [(zz4d ((by norm_num [rL] : (0 : ℝ) ≤ (rL : ℝ)).trans hR) hLaw).tsum_eq]
    exact hMass

theorem scaledDelta58_radius :
    ∃ ρ : ℝ, (rL : ℝ) ≤ ρ ∧ ρ ≤ (rU : ℝ) ∧
      HasSum (fun n => coeff n (renewalLaw ρ)) 1 ∧
      (∀ n : ℕ, scale (n/2) * coeff n (scaledDelta58 ρ) < 7/10) ∧
      (∀ n : ℕ, 29 ≤ n → 1/4 < scale n * coeff (2*n) (scaledDelta58 ρ)) ∧
      (∑' n : ℕ, coeff n (scaledDelta58 ρ)) < 1651/10000 := by
  obtain ⟨ρ, hL', hU', hLaw⟩ := zz7q
  have hL : (rL : ℝ) ≤ ρ := by simpa [rL] using hL'
  have hU : ρ ≤ (rU : ℝ) := by simpa [rU] using hU'
  exact ⟨ρ, hL, hU, hLaw, scaledDelta58_bounds hL hU hLaw⟩

end A262395Cutoff58

namespace A262395Bivar

open PowerSeries Finset A262395FormalExp A262395SeriesPrefix A262395NewtonPrefix
open A262395RadiusData
open scoped PowerSeries

theorem eval_perturbation {d k v : Inner} (hd : constantCoeff d = 0)
    (hk : constantCoeff k = 0) (hv : constantCoeff v = 0)
    (he : v = A262395ResponseBall.step k d v) :
    evalOuter hd (perturbationSeries k) = v := by
  let S := evalOuter hd
  let V := perturbationSeries k
  let w := S V
  have hV : constantCoeff V = 0 := zz0b _ _
  have hw : constantCoeff w = 0 := by
    change constantCoeff (evalOuter hd V) = 0
    rw [evalOuter_const, hV, map_zero]
  have hFixed : w = A262395ResponseBall.step k d w := by
    have hh := congrArg S (response_eq ((1+k)*half Inner) k)
    change (evalOuter hd V) = evalOuter hd
      (C ((1+k)*half Inner)*X+C k*(expAt V-1-V)) at hh
    simp only [map_add, map_sub, map_mul, map_one, evalOuter_C, evalOuter_X,
      evalOuter_expAt hd hV, half_inner] at hh
    change w = (1+k)*C (1/2)*d+k*(formalExp w-1-w) at hh
    unfold A262395ResponseBall.step
    rw [mul_assoc] at hh
    exact hh
  have ha (n : ℕ) : Agree n w v := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih => rw [hFixed, he]; exact A262395ResponseBall.step_agree hk hw hv ih
  apply PowerSeries.ext
  intro n
  exact ha (n+1) n n.lt_succ_self

theorem eval_higherResponse {b k v d : Inner} (hd : constantCoeff d = 0)
    (hk : constantCoeff k = 0) (hv : constantCoeff v = 0)
    (he : v = A262395ResponseBall.step k d v) :
    evalOuter hd (higherResponse b k) =
      b*formalExp v-C (1/2)*(b*formalExp v)^2+C (1/2)*d - (b-C (1/2)*b^2) -
        (C (1/2)*(1+b))*d := by
  have hV : constantCoeff (perturbationSeries k) = 0 := zz0b _ _
  simp only [higherResponse, freeResponse, rootSeries, map_add, map_sub, map_mul, map_pow,
    evalOuter_C, evalOuter_X, evalOuter_expAt hd hV, eval_perturbation hd hk hv he, half_inner]
  rfl

end A262395Bivar

namespace A262395Cutoff58

open PowerSeries A262395Euler A262395FormalExp A262395PlantedSeries
open A262395HigherSignedLog A262395RadiusData A262395NewtonPrefix A262395Bivar
open A262395ForestLog (shiftedSeries)
open scoped PowerSeries

theorem zz4h : evenOrdinary = evenTrunc28 + ordinaryDelta58 := by
  unfold evenOrdinary evenTrunc28 ordinaryDelta58 ordinaryTail29
  rw [map_sub]
  ring

theorem zz0a : (X : Series)^58 ∣ ordinaryDelta58 := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [ordinaryDelta58]
  by_cases h : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_expand_mul, zz0s, if_neg (by omega)]
  · exact coeff_expand_of_not_dvd _ _ _ h

theorem zz11 : constantCoeff ordinaryDelta58 = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact X_pow_dvd_iff.mp zz0a 0 (by decide)

noncomputable def change58 : Series := shiftedSeries - baseRoot58

noncomputable def perturbation58 : Series := change58 + C (1/2) * ordinaryDelta58

theorem zz2m : constantCoeff perturbation58 = 0 := by
  have hShifted : constantCoeff shiftedSeries = 0 := by
    simp [shiftedSeries, signedSeries, signed_zero]
  simp [perturbation58, change58, hShifted, zz07, zz11]

theorem zz3c : shiftedSeries = baseRoot58 * formalExp perturbation58 := by
  have he : shiftedSeries - C 2 * X + C (1/2) * evenOrdinary + higherSignedLog =
      (baseRoot58 + baseLog58) + perturbation58 := by
    unfold baseLog58 perturbation58 change58
    rw [zz4h]
    ring
  calc
    shiftedSeries = X * formalExp ((baseRoot58 + baseLog58) + perturbation58) := by
      rw [← he]
      exact zz67
    _ = _ := by
      rw [zz1v (by simp [zz07, zz1l]) zz2m,
        ← mul_assoc, ← baseRoot58_eq]

theorem zz2s :
    perturbation58 = A262395ResponseBall.step inverse58 ordinaryDelta58 perturbation58 := by
  have hD : change58 = baseRoot58 * (formalExp perturbation58 - 1) := by
    unfold change58
    rw [zz3c]
    ring
  have hP : (1 - baseRoot58) * change58 =
      baseRoot58 * (C (1/2) * ordinaryDelta58 + (formalExp perturbation58 - 1 - perturbation58)) := by
    have hV : perturbation58 = change58 + C (1/2) * ordinaryDelta58 := rfl
    linear_combination hD + baseRoot58 * hV
  let I := invApprox 1 baseRoot58
  have hI : (1 - baseRoot58) * I = 1 := zz1c (by simp) zz07
  have hIB : I * baseRoot58 = inverse58 := by
    change I * baseRoot58 = I - 1
    linear_combination -hI
  have hChange : change58 = inverse58 *
      (C (1/2) * ordinaryDelta58 + (formalExp perturbation58 - 1 - perturbation58)) := by
    calc
      change58 = I * ((1 - baseRoot58) * change58) := by
        rw [← mul_assoc, mul_comm I (1 - baseRoot58), hI, one_mul]
      _ = _ := by rw [hP, ← mul_assoc, hIB]
  change change58 + C (1/2) * ordinaryDelta58 = _
  rw [hChange]
  unfold A262395ResponseBall.step
  ring

theorem change58_support : (X : Series)^58 ∣ change58 := by
  have hV := A262395ResponseBall.response_support inverse58_const zz2m
    zz2s zz0a
  have h : change58 = perturbation58 - C (1/2) * ordinaryDelta58 := by
    rw [perturbation58, add_sub_cancel_right]
  rw [h]
  exact dvd_sub hV (dvd_mul_of_dvd_right zz0a _)

noncomputable def baseFree58 : Series := baseRoot58 - C (1/2) * baseRoot58^2 +
  C (1/2) * evenTrunc28 - C 2 * X + C 2 * X^2

noncomputable def linear58 : Series := C (1/2) * (1 + baseRoot58) * ordinaryDelta58

noncomputable def nonlinear58 : Series :=
  evalOuter zz11 (higherResponse baseRoot58 inverse58)

theorem zz7t : freeSeries = baseFree58 + linear58 + nonlinear58 := by
  rw [nonlinear58, eval_higherResponse zz11 inverse58_const zz2m
    zz2s, ← zz3c]
  unfold freeSeries baseFree58 linear58
  rw [zz4h]
  ring

theorem nonlinear58_support : (X : Series)^116 ∣ nonlinear58 := by
  have h : (X : Outer)^2 ∣ higherResponse baseRoot58 inverse58 := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact zz51 _ _
    · exact zz5k zz60
  obtain ⟨f, hf⟩ := h
  rw [nonlinear58, hf, map_mul, map_pow, evalOuter_X]
  have hs := pow_dvd_pow_of_dvd zz0a 2
  rw [← pow_mul] at hs
  exact dvd_mul_of_dvd_left hs _


end A262395Cutoff58

namespace A262395Weighted

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Transport a coefficient bound under convolution, with a geometric factor
for the series measured at the larger radius. -/
theorem convolution_bound (a b weight : ℕ → R) {scale bound : R} {n first : ℕ}
    (hs : 0 ≤ scale) (hw : 0 ≤ weight n) (hm : 0 ≤ bound)
    (hz : ∀ m < first, b m = 0) (hb : ∀ m, weight m * |b m| ≤ bound)
    (hratio : ∀ i ≤ n, first ≤ n - i → weight n * scale ^ i ≤ weight (n - i)) :
    weight n * |∑ i ∈ Finset.range (n + 1), a i * scale ^ i * b (n - i)| ≤
      bound * ∑ i ∈ Finset.range (n + 1), |a i| := by
  calc
    _ ≤ weight n * ∑ i ∈ Finset.range (n + 1), |a i * scale ^ i * b (n - i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h : first ≤ n - i
      · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs _)]
        have hc := (mul_le_mul_of_nonneg_right
          (hratio i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h) (abs_nonneg (b (n - i)))).trans
            (hb (n - i))
        calc
          _ = weight n * scale ^ i * |b (n - i)| * |a i| := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (abs_nonneg (a i))
      · simp [hz _ (not_le.mp h), mul_nonneg hm (abs_nonneg (a i))]

end A262395Weighted

namespace A262395Weighted

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A one-step weighted transport inequality extends to every shift that
keeps the residual index inside the coefficient support. -/
theorem transport_of_step (weight : ℕ → R) {scale : R} {first n : ℕ}
    (hs : 0 ≤ scale) (hstep : ∀ m, first ≤ m → weight (m + 1) * scale ≤ weight m)
    (i : ℕ) (hin : i ≤ n) (hsup : first ≤ n - i) :
    weight n * scale ^ i ≤ weight (n - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have him : i ≤ n := by omega
    have hsp : first ≤ n - i := by omega
    have hidx : n - i = n - (i + 1) + 1 := by omega
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih him hsp) hs).trans
      (by simpa only [← hidx] using hstep (n - (i + 1)) hsup)

end A262395Weighted

namespace A262395RenewalScalar

theorem scale_step {s n : ℕ} {a : ℝ} (hs : 0 < s) (hn : s ≤ n) (ha : 0 ≤ a)
    (h : a^2*(((s : ℝ)+1)/(s : ℝ))^3 ≤ 1) : scale (n+1)*a ≤ scale n := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hns : (s : ℝ) ≤ n := by exact_mod_cast hn
  have hmul : (n : ℝ)+1 ≤ (((s : ℝ)+1)/(s : ℝ))*n := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hs').2 (by nlinarith only [hns])
  have hPos := mul_nonneg (zz0z (n+1)) ha
  apply (pow_le_pow_iff_left₀ hPos (zz0z n) (by decide : 2 ≠ 0)).1
  rw [mul_pow,scale_sq,scale_sq,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ((((s : ℝ)+1)/(s : ℝ))*n)^3*a^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmul 3) (by positivity)
    _ = (a^2*(((s : ℝ)+1)/(s : ℝ))^3)*(n : ℝ)^3 := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h

end A262395RenewalScalar

namespace A262395CertBridge

open PowerSeries Finset A262395RenewalScalar A262395PrefixNorm
open scoped PowerSeries

theorem zz2u (q : ℚ) (f : ℚ⟦X⟧) (N : ℕ) :
    prefixNorm (q : ℝ) (f.map (Rat.castHom ℝ)) N = ((prefixNorm q f N : ℚ) : ℝ) := by
  simp only [prefixNorm, coeff_map, Rat.coe_castHom, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_abs]

theorem norm_coeff_le {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {q : R} (hq : 0 ≤ q) (f : R⟦X⟧) (n : ℕ) :
    |coeff n f| * q^n ≤ prefixNorm q f (n+1) := by
  unfold prefixNorm
  exact single_le_sum (f := fun i : ℕ => |coeff i f| * q^i)
    (fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg hq i))
    (mem_range.mpr (Nat.lt_succ_self n))

/-- A coefficient supported at degrees at least `s` transfers from the real
radius to multiplication by a second series with a rationally certified norm. -/
theorem zz7l {r q C : ℝ} (hr : 0 ≤ r) (hq : 0 < q) (hC : 0 ≤ C)
    (f g : ℝ⟦X⟧) (n s : ℕ) (hs : ∀ i < s, coeff i g = 0)
    (hg : ∀ i, |coeff i g| * r^i*weight i ≤ C)
    (ht : ∀ i ≤ n, s ≤ n-i → weight n*(r/q)^i ≤ weight (n-i)) :
    |coeff n (f*g)| * r^n*weight n ≤ prefixNorm q f (n+1)*C := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, prefixNorm, sum_mul]
  calc
    _ ≤ (∑ i ∈ range (n+1), |coeff i f*coeff (n-i) g|)*r^n*weight n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_nonneg hr _)) (zz0m _)
    _ = ∑ i ∈ range (n+1), |coeff i f*coeff (n-i) g| * r^n*weight n := by
      simp only [sum_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hin : i ≤ n := by have := mem_range.mp hi; omega
      by_cases hi' : s ≤ n-i
      · have hA : q^i*(r/q)^i = r^i := by rw [← mul_pow, mul_comm q, div_mul_cancel₀ _ hq.ne']
        have hR : r^n = r^i*r^(n-i) := by rw [← pow_add, Nat.add_sub_of_le hin]
        have hf0 : 0 ≤ |coeff i f| * q^i := mul_nonneg (abs_nonneg _) (pow_nonneg hq.le _)
        have hg0 : 0 ≤ |coeff (n-i) g| * r^(n-i) := mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
        calc
          _ = (|coeff i f| * q^i)*((|coeff (n-i) g| * r^(n-i))*(weight n*(r/q)^i)) := by
            rw [abs_mul, hR, ← hA]
            ring
          _ ≤ (|coeff i f| * q^i)*((|coeff (n-i) g| * r^(n-i))*weight (n-i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ht i hin hi') hg0) hf0
          _ ≤ _ := mul_le_mul_of_nonneg_left (hg _) hf0
      · rw [hs _ (Nat.lt_of_not_ge hi'), mul_zero, abs_zero, zero_mul, zero_mul]
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hq.le _)) hC


end A262395CertBridge

namespace A262395Cutoff58

open A262395RenewalScalar A262395CertBridge

noncomputable def q58 : ℝ := 1473 / 2500

theorem q58_pos : 0 < q58 := by norm_num [q58]

private theorem cutoff_ratio {r : ℝ} (hr : r ≤ 581655/1000000) :
    r / q58 ≤ 38777/39280 :=
  (div_le_iff₀ q58_pos).2 (hr.trans (by norm_num [q58]))

theorem zz2v {r : ℝ} (hr : 0 ≤ r) (hU : r ≤ 581655/1000000)
    {n i : ℕ} (hi : i ≤ n) (hs : 116 ≤ n-i) :
    weight n * (r/q58)^i ≤ weight (n-i) := by
  have ha : 0 ≤ r/q58 := div_nonneg hr q58_pos.le
  have hA := cutoff_ratio hU
  have hScale : scale n * (r/q58)^i ≤ scale (n-i) := by
    apply A262395Weighted.transport_of_step scale ha (first := 116) _ i hi hs
    intro m hm
    apply scale_step (by decide : 0 < 116) hm ha
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hA 2) (by positivity)).trans ?_
    norm_num
  rw [weight, div_mul_eq_mul_div, weight]
  exact div_le_div_of_nonneg_right hScale scale_two_pos.le

/-- The radius transport at support 58 follows from the support-116 estimate. -/
theorem cutoff_weight_loose {r : ℝ} (hr : 0 ≤ r) (hU : r ≤ 581655/1000000)
    {n i : ℕ} (hi : i ≤ n) (hs : 58 ≤ n-i) :
    weight n * (r/q58)^i ≤ 3 * weight (n-i) := by
  let m := n-i
  have hm : 58 ≤ m := hs
  have hn : n ≤ 2*m+i := by dsimp [m]; omega
  have htwo : 2*m+i-i = 2*m := by omega
  have h116 : 116 ≤ 2*m+i-i := by rw [htwo]; omega
  have htight := zz2v hr hU (show i ≤ 2*m+i by omega) h116
  rw [htwo] at htight
  have h2 : scale 2 ≤ 3 := by
    have hh : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    norm_num [scale]
    linarith only [hh]
  calc
    _ ≤ weight (2*m+i) * (r/q58)^i :=
      mul_le_mul_of_nonneg_right (weight_mono hn) (pow_nonneg (div_nonneg hr q58_pos.le) i)
    _ ≤ weight (2*m) := htight
    _ = scale 2 * weight m := by rw [weight_even, weight, mul_div_cancel₀ _ scale_two_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (zz0m m)

theorem cutoff_weight_global {r : ℝ} (hr : 0 ≤ r) (hU : r ≤ 581655/1000000) (n : ℕ) :
    weight n * (r/q58)^n ≤ scale 58 := by
  have ha : 0 ≤ r/q58 := div_nonneg hr q58_pos.le
  have hA : r/q58 ≤ 1 := (cutoff_ratio hU).trans (by norm_num)
  have hPow (i : ℕ) : (r/q58)^i ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ha hA i
  have h58 : weight 116 = scale 58 := by
    simpa only [show (2*58 : ℕ) = 116 by decide] using weight_even 58
  by_cases hn : 116 ≤ n
  · have hin : n-116 ≤ n := Nat.sub_le _ _
    have he : n-(n-116) = 116 := by omega
    have ht := zz2v hr hU hin (show 116 ≤ n-(n-116) by omega)
    rw [he, h58] at ht
    have hsplit : n-116+116 = n := Nat.sub_add_cancel hn
    calc
      _ = (weight n*(r/q58)^(n-116))*(r/q58)^116 := by rw [mul_assoc, ← pow_add, hsplit]
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul ht (hPow 116) (pow_nonneg ha 116) (zz0z 58)
  · calc
      _ ≤ weight 116 * 1 :=
        mul_le_mul (weight_mono (by omega)) (hPow _) (pow_nonneg ha _) (zz0m _)
      _ = _ := by rw [mul_one, h58]


end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries A262395Euler A262395RadiusData A262395RenewalScalar A262395CertBridge
open scoped PowerSeries

/-- The three ranges use the same decomposition and different certified constants. -/
theorem zz4m {r : ℝ} (hr : 0 < r) (polynomial : Series)
    (hPolynomial : ∀ n, 58 ≤ n → -baseAllowance n ≤ weightedCoefficient r n polynomial)
    (hBaseError : ∀ n, 58 ≤ n → |weightedCoefficient r n (baseFree58-polynomial)| ≤ 15/10000)
    (hStart : (1/8 : ℝ) ≤ weightedCoefficient r 58 linear58)
    (hLinear : ∀ n, 59 ≤ n → (4661/100000 : ℝ) ≤ weightedCoefficient r n linear58)
    (hNonlinear : ∀ n, 116 ≤ n → -(437/10000 : ℝ) ≤ weightedCoefficient r n nonlinear58)
    (n : ℕ) (hn : 58 ≤ n) : 0 < coeff n freeSeries := by
  have hSum : weightedCoefficient r n freeSeries =
      weightedCoefficient r n baseFree58 + weightedCoefficient r n linear58 +
        weightedCoefficient r n nonlinear58 := by
    rw [zz7t, zz36, zz36]
  have hError := (neg_le_abs (weightedCoefficient r n (baseFree58-polynomial))).trans (hBaseError n hn)
  rw [zz6x] at hError
  have hBase : -baseAllowance n - 15/10000 ≤ weightedCoefficient r n baseFree58 := by
    linarith only [hError, hPolynomial n hn]
  have hMissing (h : n < 116) : weightedCoefficient r n nonlinear58 = 0 := by
    simp [weightedCoefficient, X_pow_dvd_iff.mp nonlinear58_support n h]
  have hPositive : 0 < weightedCoefficient r n freeSeries := by
    by_cases h0 : n = 58
    · subst n
      have hZero := hMissing (by decide : 58 < 116)
      norm_num [baseAllowance] at hBase
      linarith only [hSum, hBase, hStart, hZero]
    · have hNext := hLinear n (by omega)
      by_cases hSmall : n < 116
      · have hZero := hMissing hSmall
        simp only [baseAllowance, if_neg h0, if_pos hSmall] at hBase
        linarith only [hSum, hBase, hNext, hZero]
      · have hNon := hNonlinear n (Nat.le_of_not_gt hSmall)
        simp only [baseAllowance, if_neg h0, if_neg hSmall] at hBase
        linarith only [hSum, hBase, hNext, hNon]
  have hScale := zz31 hr (show 0 < n by omega)
  have hRat : (0 : ℝ) < ((coeff n freeSeries : ℚ) : ℝ) := pos_of_mul_pos_left hPositive hScale.le
  exact_mod_cast hRat

/-- Join an independently certified finite prefix to the strict tail. -/
theorem zz69
    (hFinite : ∀ n, 2 ≤ n → n < 58 →
      OMA.S_oeis_a262395.count n false ≤ OMA.S_oeis_a262395.count n true)
    (hTail : ∀ n, 58 ≤ n → 0 < coeff n freeSeries) :
    ∀ n, 2 ≤ n → OMA.S_oeis_a262395.count n false ≤ OMA.S_oeis_a262395.count n true := by
  intro n hn
  by_cases h : n < 58
  · exact hFinite n hn h
  have hp := (hTail n (Nat.le_of_not_gt h)).le
  rw [freeSeries_coeff hn] at hp
  exact_mod_cast (sub_nonneg.mp hp)


end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries Finset A262395Euler A262395CertBridge A262395PlantedSeries
open A262395RadiusData A262395TreeGrowth A262395RenewalScalar
open scoped PowerSeries

private abbrev earlySigned58 := A262395RoundedLogInt.entry A262395RoundedLogData.b

private theorem zz4a {n : ℕ} (hn : n ≤ 24) :
    coeff n baseRoot58 = (earlySigned58 n : ℚ) := by
  have h := X_pow_dvd_iff.mp change58_support n (by omega)
  rw [change58, map_sub, sub_eq_zero] at h
  exact h.symm.trans (A262395RoundedRootBridge.zz1a n (by omega)).2

private theorem zz73 : ∀ n : Fin 25,
    (n : ℕ) % 2 = 1 → 0 ≤ earlySigned58 n := by
  decide +kernel

private theorem early_odd_nonneg58 {n : ℕ} (hn : n ≤ 24) (hodd : n % 2 = 1) :
    0 ≤ coeff n baseRoot58 := by
  rw [zz4a hn]
  exact_mod_cast zz73 ⟨n, Nat.lt_succ_of_le hn⟩ hodd

private theorem base_linear_term58 : coeff 1 baseRoot58 = 1 := by
  rw [zz4a (by decide)]
  decide +kernel

private theorem early_even_penalty58 :
    (∑ d ∈ range 13, max 0 (-coeff (2*d) baseRoot58) / (2:ℚ)^d) = 1283/2048 := by
  calc
    _ = ∑ d ∈ range 13, max 0 (-(earlySigned58 (2*d) : ℚ)) / (2:ℚ)^d := by
      apply sum_congr rfl
      intro d hd
      rw [zz4a (by have := mem_range.mp hd; omega)]
    _ = _ := by decide +kernel

noncomputable def earlyNegativeHalf58 : Series := PowerSeries.mk fun d =>
  if d < 13 then max 0 (-coeff (2*d) baseRoot58) else 0

noncomputable def earlyNegative58 : Series := expand 2 (by decide) earlyNegativeHalf58

theorem earlyNegative58_coeff (n : ℕ) : coeff n earlyNegative58 =
    if n ≤ 24 then max 0 (-coeff n baseRoot58) else 0 := by
  unfold earlyNegative58
  by_cases hd : 2 ∣ n
  · obtain ⟨d,rfl⟩ := hd
    rw [coeff_expand_mul, earlyNegativeHalf58, coeff_mk]
    by_cases h : d < 13
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [coeff_expand_of_not_dvd _ _ _ hd]
    by_cases h : n ≤ 24
    · have hodd : n % 2 = 1 := by
        rw [Nat.dvd_iff_mod_eq_zero] at hd
        omega
      rw [if_pos h, max_eq_left (neg_nonpos.mpr (early_odd_nonneg58 h hodd))]
    · rw [if_neg h]

theorem zz2o {m : ℕ} (hm : 29 ≤ m) :
    coeff (2*m) ordinaryDelta58 = ordinary m := by
  rw [ordinaryDelta58, coeff_expand_mul, zz0s, if_pos hm]

theorem ordinaryDelta58_odd (m : ℕ) : coeff (2*m+1) ordinaryDelta58 = 0 := by
  rw [ordinaryDelta58, coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 2 ∣ 2*m+1)]

theorem zz1x (n : ℕ) : 0 ≤ coeff n ordinaryDelta58 := by
  unfold ordinaryDelta58
  by_cases hd : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hd
    rw [coeff_expand_mul, zz0s]
    split
    · unfold ordinary
      positivity
    · exact le_rfl
  · rw [coeff_expand_of_not_dvd _ _ _ hd]

noncomputable def lateLinear58 : Series := negativeTail baseRoot58 25 * ordinaryDelta58

private theorem early_product_even58 (m : ℕ) (hm : 29 ≤ m) :
    coeff (2*m) (earlyNegative58*ordinaryDelta58) ≤ (1283/2048)*ordinary m := by
  rw [earlyNegative58, ordinaryDelta58, ← map_mul, coeff_expand_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : range 13 ⊆ range (m+1) := range_mono (by omega)
  calc
    _ = ∑ d ∈ range 13, coeff d earlyNegativeHalf58 * coeff (m-d) ordinaryTail29 := by
      symm
      apply sum_subset hsub
      intro d _ hd
      rw [earlyNegativeHalf58, coeff_mk, if_neg (mt mem_range.mpr hd), zero_mul]
    _ ≤ ∑ d ∈ range 13, max 0 (-coeff (2*d) baseRoot58) * (ordinary m/(2:ℚ)^d) := by
      apply sum_le_sum
      intro d hd
      have hd' := mem_range.mp hd
      rw [earlyNegativeHalf58, coeff_mk, if_pos hd', zz0s]
      apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
      by_cases hs : 29 ≤ m-d
      · rw [if_pos hs]
        apply (le_div_iff₀ (by positivity)).mpr
        have hg := ordinary_growth (n := m-d) (by omega) d
        rwa [Nat.sub_add_cancel (by omega : d ≤ m), mul_comm] at hg
      · rw [if_neg hs]
        unfold ordinary
        positivity
    _ = (∑ d ∈ range 13, max 0 (-coeff (2*d) baseRoot58) / (2:ℚ)^d)*ordinary m := by
      rw [sum_mul]
      apply sum_congr rfl
      intro d _
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [early_even_penalty58]

private theorem early_product_odd58 (m : ℕ) : coeff (2*m+1) (earlyNegative58*ordinaryDelta58) = 0 := by
  rw [earlyNegative58, ordinaryDelta58, ← map_mul,
    coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 2 ∣ 2*m+1)]

private theorem base_coeff_lower58 (n : ℕ) :
    coeff n ((X : Series)-earlyNegative58-negativeTail baseRoot58 25) ≤ coeff n baseRoot58 := by
  rw [map_sub, map_sub, earlyNegative58_coeff, zz0c]
  by_cases h1 : n = 1
  · subst n
    norm_num [base_linear_term58, coeff_X]
  · rw [coeff_X, if_neg h1]
    have h := le_max_right (0 : ℚ) (-coeff n baseRoot58)
    by_cases hn : n ≤ 24
    · rw [if_pos hn, if_neg (by omega : ¬ 25 ≤ n)]
      linarith only [h]
    · rw [if_neg hn, if_pos (by omega : 25 ≤ n)]
      linarith only [h]

private theorem raw_linear58 (n : ℕ) :
    coeff n ordinaryDelta58 + coeff n (X*ordinaryDelta58) - coeff n (earlyNegative58*ordinaryDelta58) ≤
      coeff n ((1+baseRoot58)*ordinaryDelta58) + coeff n lateLinear58 := by
  have h : coeff n (((X : Series)-earlyNegative58-negativeTail baseRoot58 25)*ordinaryDelta58) ≤
      coeff n (baseRoot58*ordinaryDelta58) := by
    rw [coeff_mul, coeff_mul]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (base_coeff_lower58 p.1)
      (zz1x p.2)
  simp only [sub_mul, map_sub] at h
  rw [lateLinear58, add_mul, one_mul, map_add]
  linarith only [h]

private theorem raw_linear_even58 (m : ℕ) (hm : 29 ≤ m) :
    (1-1283/2048)*ordinary m ≤ coeff (2*m) ((1+baseRoot58)*ordinaryDelta58) +
      coeff (2*m) lateLinear58 := by
  have hl := raw_linear58 (2*m)
  have hp := early_product_even58 m hm
  have hx : 0 ≤ coeff (2*m) ((X : Series)*ordinaryDelta58) := by
    rw [← pow_one (X : Series), coeff_X_pow_mul']
    split
    · exact zz1x _
    · exact le_rfl
  rw [zz2o hm] at hl
  linarith only [hl, hp, hx]

private theorem raw_linear_odd58 (m : ℕ) (hm : 29 ≤ m) :
    ordinary m ≤ coeff (2*m+1) ((1+baseRoot58)*ordinaryDelta58) +
      coeff (2*m+1) lateLinear58 := by
  have hl := raw_linear58 (2*m+1)
  rw [coeff_succ_X_mul, zz2o hm, ordinaryDelta58_odd, early_product_odd58] at hl
  linarith only [hl]

theorem zz72 {r : ℝ} (hL : 581654/1000000 ≤ r)
    (hTau : ∀ m, 29 ≤ m → (1/4 : ℝ) < scale m * (r^(2*m) * (ordinary m : ℝ)))
    (n : ℕ) (hn : 59 ≤ n) (hLate : weightedCoefficient r n lateLinear58 ≤ 11/500000) :
    (4661/100000 : ℝ) ≤ weightedCoefficient r n linear58 := by
  have hr : 0 ≤ r := le_trans (by norm_num : (0 : ℝ) ≤ 581654/1000000) hL
  have hLr : (1-627/1000 : ℝ) ≤ r :=
    (by norm_num : (1-627/1000 : ℝ) ≤ 581654/1000000).trans hL
  have hRaw : (1-627/1000)*(1/4) ≤
      weightedCoefficient r n ((1+baseRoot58)*ordinaryDelta58) + weightedCoefficient r n lateLinear58 := by
    simp only [weightedCoefficient, ← add_mul]
    by_cases hp : 2 ∣ n
    · obtain ⟨m,rfl⟩ := hp
      have hlin : (1-1283/2048)*(ordinary m : ℝ) ≤
          ((coeff (2*m) ((1+baseRoot58)*ordinaryDelta58) : ℚ) : ℝ) +
          ((coeff (2*m) lateLinear58 : ℚ) : ℝ) := by
        have h := raw_linear_even58 m (by omega)
        simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
          Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr h
      rw [weight_even]
      calc
        _ ≤ (1-1283/2048 : ℝ)*(1/4) := by norm_num
        _ ≤ (1-1283/2048 : ℝ)*(scale m*(r^(2*m)*(ordinary m : ℝ))) :=
          mul_le_mul_of_nonneg_left (hTau m (by omega)).le (by norm_num)
        _ = ((1-1283/2048 : ℝ)*(ordinary m : ℝ))*(r^(2*m)*scale m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlin (mul_nonneg (pow_nonneg hr _) (zz0z _))
    · obtain ⟨m,hm⟩ : ∃ m, n = 2*m+1 := by
        refine ⟨n/2, ?_⟩
        rw [Nat.dvd_iff_mod_eq_zero] at hp
        omega
      subst n
      have hlin : (ordinary m : ℝ) ≤
          ((coeff (2*m+1) ((1+baseRoot58)*ordinaryDelta58) : ℚ) : ℝ) +
          ((coeff (2*m+1) lateLinear58 : ℚ) : ℝ) := by
        simpa only [Rat.cast_add] using (Rat.cast_le (K := ℝ)).mpr (raw_linear_odd58 m (by omega))
      have hOrd : (0 : ℝ) ≤ (ordinary m : ℝ) := by unfold ordinary; positivity
      rw [pow_succ]
      calc
        _ ≤ r*(1/4) := mul_le_mul_of_nonneg_right hLr (by norm_num)
        _ ≤ r*(scale m*(r^(2*m)*(ordinary m : ℝ))) :=
          mul_le_mul_of_nonneg_left (hTau m (by omega)).le hr
        _ = (ordinary m : ℝ)*(r^(2*m)*r)*scale m := by ring
        _ ≤ (ordinary m : ℝ)*(r^(2*m)*r)*weight (2*m+1) :=
          mul_le_mul_of_nonneg_left (weight_odd_lower m) (mul_nonneg hOrd (mul_nonneg (pow_nonneg hr _) hr))
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hlin
            (mul_nonneg (mul_nonneg (pow_nonneg hr _) hr) (zz0m _))
  have hHalf : weightedCoefficient r n linear58 =
      (1/2)*weightedCoefficient r n ((1+baseRoot58)*ordinaryDelta58) := by
    simp only [linear58, mul_assoc, weightedCoefficient, coeff_C_mul, Rat.cast_mul,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  linarith only [hRaw, hHalf, hLate]

theorem linear58_start {r : ℝ}
    (hTau : (1/4 : ℝ) < scale 29 * (r^(2*29) * (ordinary 29 : ℝ))) :
    (1/8 : ℝ) ≤ weightedCoefficient r 58 linear58 := by
  have hOrd : coeff 58 ordinaryDelta58 = ordinary 29 := zz2o (m := 29) (by decide)
  have hCore : coeff 58 ((1+baseRoot58)*ordinaryDelta58) = ordinary 29 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_eq_single 0]
    · simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff_apply, map_add, map_one,
        zz07, add_zero, one_mul, hOrd]
    · intro i hi hi0
      rw [X_pow_dvd_iff.mp zz0a _ (by omega), mul_zero]
    · simp
  rw [weightedCoefficient, linear58, mul_assoc, coeff_C_mul, hCore]
  change (1/8 : ℝ) ≤ ((1/2 * ordinary 29 : ℚ) : ℝ) * (r^(2*29) * weight (2*29))
  rw [weight_even]
  push_cast
  linarith only [hTau]


end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries Finset A262395CertBridge A262395PrefixNorm A262395RenewalScalar
open A262395PlantedSeries A262395RadiusData A262395OrdinaryComposition
open scoped PowerSeries

/-- Reuse the original convolution inequality by enlarging the input-side weight
away from the output index. At equal indices the transport shift is zero. -/
theorem zz6h {r bnd : ℝ} (hr : 0 ≤ r) (hU : r ≤ 581655/1000000)
    (hB : 0 ≤ bnd) (f g : ℝ⟦X⟧) (n : ℕ) (hs : ∀ j < 58, coeff j g = 0)
    (hg : ∀ j, |coeff j g| * r^j*weight j ≤ bnd) :
    |coeff n (f*g)| * r^n * weight n ≤ prefixNorm q58 f (n+1) * (3*bnd) := by
  let W (j : ℕ) := if j = n then weight n else 3*weight j
  let a (j : ℕ) := q58^j * coeff j f
  let b (j : ℕ) := r^j * coeff j g
  have hW (j : ℕ) : W j ≤ 3*weight j := by
    by_cases hj : j = n
    · subst j
      have h0 := zz0m n
      simp only [W, if_pos rfl]
      linarith only [h0]
    · simp [W, hj]
  have hb (j : ℕ) : W j * |b j| ≤ 3*bnd := by
    calc
      _ ≤ (3*weight j) * |b j| := mul_le_mul_of_nonneg_right (hW j) (abs_nonneg _)
      _ = 3*(|coeff j g| * r^j*weight j) := by
        dsimp only [b]
        rw [abs_mul, abs_of_nonneg (pow_nonneg hr _)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg j) (by norm_num)
  have ht (i : ℕ) (hi : i ≤ n) (hj : 58 ≤ n-i) : W n * (r/q58)^i ≤ W (n-i) := by
    by_cases hi0 : i = 0
    · subst i
      simp
    · have hk : n-i ≠ n := by omega
      simp only [W, if_pos rfl, if_neg hk]
      exact cutoff_weight_loose hr hU hi hj
  have hsum := A262395Weighted.convolution_bound a b W (n := n) (first := 58)
    (div_nonneg hr q58_pos.le) (by simpa only [W, if_pos rfl] using zz0m n)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hB)
    (fun j hj => by simp [b, hs j hj]) hb ht
  have hc : coeff n (rescale r (f*g)) =
      ∑ i ∈ range (n+1), a i * (r/q58)^i * b (n-i) := by
    rw [map_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro i _
    simp only [coeff_rescale, a, b]
    have hi : q58^i*(r/q58)^i = r^i := by
      rw [← mul_pow, mul_comm q58, div_mul_cancel₀ _ q58_pos.ne']
    rw [← hi]
    ring
  rw [← hc, coeff_rescale, abs_mul, abs_of_nonneg (pow_nonneg hr n)] at hsum
  simp only [W, if_pos rfl] at hsum
  have hNorm : (∑ i ∈ range (n+1), |a i|) = prefixNorm q58 f (n+1) := by
    unfold prefixNorm
    apply sum_congr rfl
    intro i _
    dsimp only [a]
    rw [abs_mul, abs_of_nonneg (pow_nonneg q58_pos.le i), mul_comm]
  rw [hNorm] at hsum
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hsum

noncomputable def realDelta58 : ℝ⟦X⟧ := ordinaryDelta58.map (Rat.castHom ℝ)

theorem zz4w {n : ℕ} (hn : n < 58) : coeff n realDelta58 = 0 := by
  rw [realDelta58, coeff_map, X_pow_dvd_iff.mp zz0a n hn, map_zero]

theorem zz0q (n : ℕ) : 0 ≤ coeff n realDelta58 := by
  rw [realDelta58, coeff_map, Rat.coe_castHom]
  exact_mod_cast zz1x n

theorem zz4r {r : ℝ} (hr : 0 ≤ r) (hU : r ≤ 581655/1000000)
    (hDelta : ∀ i, |coeff i realDelta58| * r^i*weight i ≤ 7/10) (n : ℕ)
    (hNorm : prefixNorm (1473/2500 : ℚ) (negativeTail baseRoot58 25) (n+1) ≤ 1/100000) :
    weightedCoefficient r n lateLinear58 ≤ 11/500000 := by
  let f := (negativeTail baseRoot58 25).map (Rat.castHom ℝ)
  have hq : (((1473/2500 : ℚ) : ℝ)) = q58 := by norm_num [q58]
  have hNorm' : prefixNorm q58 f (n+1) ≤ 1/100000 := by
    unfold f
    rw [← hq, zz2u]
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hNorm
  have h := zz6h hr hU (by norm_num : (0 : ℝ) ≤ 7/10)
    f realDelta58 n (fun _ hi => zz4w hi) hDelta
  have hp : coeff n (f*realDelta58) = ((coeff n lateLinear58 : ℚ) : ℝ) := by
    simp only [f, realDelta58, lateLinear58, ← map_mul, coeff_map, Rat.coe_castHom]
  rw [hp] at h
  have ha : ((coeff n lateLinear58 : ℚ) : ℝ) ≤ |((coeff n lateLinear58 : ℚ) : ℝ)| := le_abs_self _
  calc
    _ ≤ |((coeff n lateLinear58 : ℚ) : ℝ)| * r^n * weight n := by
      unfold weightedCoefficient
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (pow_nonneg hr _))
        (zz0m _)
    _ ≤ _ := h.trans ((mul_le_mul_of_nonneg_right hNorm' (by norm_num)).trans (by norm_num))

theorem zz6z : ∃ r : ℝ,
    581654/1000000 ≤ r ∧ r ≤ 581655/1000000 ∧
    (∀ m, 29 ≤ m → (1/4 : ℝ) < scale m * (r^(2*m)*(ordinary m : ℝ))) ∧
    (∀ N, (∑ i ∈ range N, |coeff i realDelta58| * r^i) ≤ 1651/10000) ∧
    (∀ i, |coeff i realDelta58| * r^i*weight i ≤ 7/10) := by
  obtain ⟨ρ,hL,hU,hLaw,hWeight,hLower,hMass⟩ := scaledDelta58_radius
  have hp : 0 ≤ ρ := le_trans (by norm_num [rL]) hL
  let r := Real.sqrt ρ
  have hL' : (581654/1000000 : ℝ)^2 ≤ ρ := by simpa [rL] using hL
  have hU' : ρ ≤ (581655/1000000 : ℝ)^2 := by simpa [rU] using hU
  have hC (i : ℕ) : coeff i realDelta58 * r^i = coeff i (scaledDelta58 ρ) := by
    unfold realDelta58 r
    rw [mul_comm, ← coeff_rescale, scaledDelta58_of_sqrt hp]
  refine ⟨r,?_,?_,?_,?_,?_⟩
  · simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 581654/1000000)] using Real.sqrt_le_sqrt hL'
  · simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 581655/1000000)] using Real.sqrt_le_sqrt hU'
  · intro m hm
    unfold r
    rw [pow_mul, Real.sq_sqrt hp, ← zz0h]
    have h := hLower m hm
    rwa [zz0p ρ m, if_pos hm] at h
  · intro N
    have hs := (zz4d hp hLaw).summable
    calc
      _ = ∑ n ∈ range N, coeff n (scaledDelta58 ρ) := by
        apply sum_congr rfl
        intro i _
        rw [abs_of_nonneg (zz0q i), hC]
      _ ≤ _ := (hs.sum_le_tsum (range N) (fun i _ => scaledDelta58_nonneg hp i)).trans hMass.le
  · intro i
    rw [abs_of_nonneg (zz0q i), hC]
    by_cases hd : 2 ∣ i
    · obtain ⟨m,rfl⟩ := hd
      rw [weight_even, mul_comm]
      have h := (hWeight (2*m)).le
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      exact h
    · rw [zz2f ρ hd, zero_mul]
      norm_num


end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries A262395Euler A262395FormalExp A262395CertBridge A262395RenewalScalar
open A262395PrefixNorm A262395ExpRemainder A262395Bivar
open scoped PowerSeries

private theorem base_cancellation {P : Series} (hP : constantCoeff P = 0) :
    let h := baseRoot58-P
    let F := baseResidual58 P
    baseFree58-basePolynomial58 P =
      -F*(1+h) + (P-F)*(formalExp h-1-h) - C (1/2)*h^2 := by
  let h := baseRoot58-P
  let F := baseResidual58 P
  have hB : baseRoot58 = P+h := by unfold h; ring
  have hConst : constantCoeff h = 0 := by simp [h, zz07, hP]
  have hG : constantCoeff (P+baseLog58) = 0 := by simp [hP, zz1l]
  have hScaled : baseRoot58 = (P-F)*formalExp h := by
    have he : baseRoot58+baseLog58 = (P+baseLog58)+h := by rw [hB]; ring
    have hf : X*formalExp (P+baseLog58) = P-F := by unfold F baseResidual58; ring
    calc
      baseRoot58 = X*formalExp ((P+baseLog58)+h) := by rw [← he]; exact baseRoot58_eq
      _ = _ := by rw [zz1v hG hConst, ← mul_assoc, hf]
  have hFirst : (1-P)*h = -F*(1+h) + (P-F)*(formalExp h-1-h) := by
    have hEq : P+h = (P-F)*(1+h+(formalExp h-1-h)) := by
      calc
        P+h = baseRoot58 := hB.symm
        _ = (P-F)*formalExp h := hScaled
        _ = _ := by ring
    linear_combination hEq
  have hHalf : C (1/2 : ℚ)+C (1/2 : ℚ) = (1 : Series) := by rw [← map_add]; norm_num
  change baseFree58-basePolynomial58 P =
    -F*(1+h) + (P-F)*(formalExp h-1-h) - C (1/2)*h^2
  calc
    _ = (1-P)*h - C (1/2)*h^2 := by
      unfold baseFree58 basePolynomial58
      rw [hB]
      linear_combination (-P*h)*hHalf
    _ = _ := by rw [hFirst]

theorem base_difference_norm58 {P : Series} (hP : constantCoeff P = 0) (N : ℕ)
    (hSize : prefixNorm (1473/2500 : ℚ) P N ≤ 2)
    (hResidual : prefixNorm (1473/2500 : ℚ) (baseResidual58 P) N ≤ 33/10000000)
    (hRoot : prefixNorm (1473/2500 : ℚ) (baseRoot58-P) N ≤ 1/100000) :
    prefixNorm (1473/2500 : ℚ) (baseFree58-basePolynomial58 P) N ≤ 3301/1000000000 := by
  let q : ℚ := 1473/2500
  let f : ℚ := 33/10000000
  let e : ℚ := 1/100000
  let h := baseRoot58-P
  let F := baseResidual58 P
  have hq : 0 ≤ q := by norm_num [q]
  have hf : 0 ≤ f := by norm_num [f]
  have he : 0 ≤ e := by norm_num [e]
  have hConst : constantCoeff h = 0 := by simp [h, zz07, hP]
  have hExp := zz1e hq he (by norm_num [e]) hConst N hRoot
  have hOne : prefixNorm q (1+h) N ≤ 1+e :=
    (zz03 hq _ _ N).trans (add_le_add (zz6q q N) hRoot)
  have hSub : prefixNorm q (P-F) N ≤ 2+f :=
    (zz2h hq _ _ N).trans (add_le_add hSize hResidual)
  have hMain : prefixNorm q (-F*(1+h)) N ≤ f*(1+e) := by
    apply zz00 hq hf _ hOne
    simpa only [zz1b] using hResidual
  have hR : prefixNorm q ((P-F)*(formalExp h-1-h)) N ≤ (2+f)*e^2 :=
    zz00 hq (by positivity) hSub hExp
  have hSq : prefixNorm q (C (1/2)*h^2) N ≤ (1/2)*e^2 := by
    rw [zz0l, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left (zz1i hq he h N 2 hRoot) (by norm_num)
  change prefixNorm q (baseFree58-basePolynomial58 P) N ≤ _
  rw [base_cancellation hP]
  change prefixNorm q (-F*(1+h) + (P-F)*(formalExp h-1-h) - C (1/2)*h^2) N ≤ _
  refine (zz2h hq _ _ N).trans ?_
  refine (add_le_add ((zz03 hq _ _ N).trans (add_le_add hMain hR)) hSq).trans ?_
  norm_num [f,e]

theorem zz5f {r : ℝ} (hr : 0 ≤ r) (hU : r ≤ 581655/1000000)
    (P : Series) (n : ℕ)
    (hNorm : prefixNorm (1473/2500 : ℚ) (baseFree58-basePolynomial58 P) (n+1) ≤ 3301/1000000000) :
    |weightedCoefficient r n (baseFree58-basePolynomial58 P)| ≤ 15/10000 := by
  let V := baseFree58-basePolynomial58 P
  let VR := V.map (Rat.castHom ℝ)
  have hq : (((1473/2500 : ℚ) : ℝ)) = q58 := by norm_num [q58]
  have hN : prefixNorm q58 VR (n+1) ≤ 3301/1000000000 := by
    unfold VR
    rw [← hq, zz2u]
    change ((prefixNorm (1473/2500 : ℚ) (baseFree58-basePolynomial58 P) (n+1) : ℚ) : ℝ) ≤ _
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hNorm
  have hCoeff := (norm_coeff_le q58_pos.le VR n).trans hN
  simp only [VR, coeff_map, Rat.coe_castHom] at hCoeff
  have hRad : q58^n*(r/q58)^n = r^n := by
    rw [← mul_pow, mul_comm q58, div_mul_cancel₀ _ q58_pos.ne']
  have hSqrt : Real.sqrt 58 ≤ 443/58 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hS : scale 58 ≤ 443 := by
    norm_num [scale]
    linarith only [hSqrt]
  calc
    _ = (|((coeff n V : ℚ) : ℝ)| * q58^n)*(weight n*(r/q58)^n) := by
      unfold weightedCoefficient
      rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hr n) (zz0m n)), ← hRad]
      ring
    _ ≤ (3301/1000000000)*scale 58 :=
      mul_le_mul hCoeff (cutoff_weight_global hr hU n)
        (mul_nonneg (zz0m n) (pow_nonneg (div_nonneg hr q58_pos.le) n)) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hS (by norm_num)).trans (by norm_num)


end A262395Cutoff58

namespace A262395Cutoff58

open PowerSeries Finset A262395Euler A262395PrefixNorm A262395CertBridge
open scoped PowerSeries

/-- Exact target after discharging the finite, Newton and nonlinear certificates. -/
theorem zz34 (P : Series) (hP : constantCoeff P = 0)
    (hFinite : ∀ n, 2 ≤ n → n < 58 →
      OMA.S_oeis_a262395.count n false ≤ OMA.S_oeis_a262395.count n true)
    (hSize : ∀ N, prefixNorm (1473/2500 : ℚ) P N ≤ 2)
    (hResidual : ∀ N, prefixNorm (1473/2500 : ℚ) (baseResidual58 P) N ≤ 33/10000000)
    (hRoot : ∀ N, prefixNorm (1473/2500 : ℚ) (baseRoot58-P) N ≤ 1/100000)
    (hNonneg : ∀ n, 25 ≤ n → 0 ≤ coeff n P)
    (hPolynomial : ∀ {r : ℝ}, 0 ≤ r → r ≤ 581655/1000000 →
      ∀ n, 58 ≤ n → -baseAllowance n ≤ weightedCoefficient r n (basePolynomial58 P))
    (hNonlinear : ∀ {r : ℝ}, 0 < r → r ≤ 581655/1000000 →
      (∀ N, (∑ i ∈ range N, |coeff i realDelta58| * r^i) ≤ 1651/10000) →
      (∀ i, |coeff i realDelta58| * r^i*weight i ≤ 7/10) →
      ∀ n, 116 ≤ n → -(437/10000 : ℝ) ≤ weightedCoefficient r n nonlinear58) :
    ∀ n, 2 ≤ n → OMA.S_oeis_a262395.count n false ≤ OMA.S_oeis_a262395.count n true := by
  obtain ⟨r,hL,hU,hTau,hMass,hDelta⟩ := zz6z
  have hr : (0 : ℝ) < r := (by norm_num : (0 : ℝ) < 581654/1000000).trans_le hL
  have hLateNorm (N : ℕ) : prefixNorm (1473/2500 : ℚ) (negativeTail baseRoot58 25) N ≤ 1/100000 :=
    (zz71 (by norm_num) hNonneg).trans (hRoot N)
  apply zz69 hFinite
  refine zz4m hr (basePolynomial58 P) (hPolynomial hr.le hU) ?_
    (linear58_start (hTau 29 (by decide))) ?_ (hNonlinear hr hU hMass hDelta)
  · intro n _
    exact zz5f hr.le hU P n
      (base_difference_norm58 hP (n+1) (hSize (n+1)) (hResidual (n+1)) (hRoot (n+1)))
  · intro n hn
    exact zz72 hL hTau n hn (zz4r hr.le hU hDelta n (hLateNorm (n+1)))


end A262395Cutoff58

namespace A262395Bivar

open A262395RenewalScalar A262395RenewalMoment PowerSeries Finset
open scoped PowerSeries

/-- One convolution step, measured with the normalized (n^{3/2}) weight. -/
private theorem normalized_mul_bound (P Q : ℝ⟦X⟧) {j : ℕ} (hj : 0 < j)
    (hP : ∀ n, 0 ≤ coeff n P) (hQ : ∀ n, 0 ≤ coeff n Q)
    {N M : ℝ} (hP' : ∀ n, scale n / Real.sqrt j * coeff n P ≤ N)
    (hQ' : ∀ n, scale n * coeff n Q ≤ M) (n : ℕ) :
    scale n / Real.sqrt (j+1 : ℕ) * coeff n (P*Q) ≤
      N*(∑ i ∈ range (n+1), coeff i Q) + M*(∑ i ∈ range (n+1), coeff i P) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ i ∈ range (n+1),
        (scale n / Real.sqrt (j+1 : ℕ)) * (coeff i P * coeff (n-i) Q) := by rw [mul_sum]
    _ ≤ ∑ i ∈ range (n+1), (N*coeff (n-i) Q + M*coeff i P) := by
      refine sum_le_sum fun i hi => ?_
      have hni : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hsplit := A262395Cutoff58.scale_split j i (n-i) hj
      rw [Nat.add_sub_of_le hni] at hsplit
      calc
        _ ≤ (scale i / Real.sqrt j + scale (n-i)) * (coeff i P * coeff (n-i) Q) :=
          mul_le_mul_of_nonneg_right hsplit (mul_nonneg (hP i) (hQ (n-i)))
        _ = (scale i / Real.sqrt j * coeff i P) * coeff (n-i) Q +
              (scale (n-i) * coeff (n-i) Q) * coeff i P := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hP' i) (hQ (n-i)))
          (mul_le_mul_of_nonneg_right (hQ' (n-i)) (hP i))
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have h := sum_range_reflect (fun i => coeff i Q) (n+1)
      simp only [Nat.add_sub_cancel] at h
      rw [h]

/-- The `j`-fold convolution gains the factor `j * √j`. -/
theorem weighted_power (P : ℝ⟦X⟧) (hP : ∀ n, 0 ≤ coeff n P) {Y M : ℝ}
    (hY : 0 ≤ Y) (hM : 0 ≤ M)
    (hMass : ∀ k, ∑ i ∈ range k, coeff i P ≤ Y)
    (hWeight : ∀ n, scale n * coeff n P ≤ M) (k n : ℕ) :
    scale n * coeff n (P^(k+1)) ≤ scale (k+1) * M * Y^k := by
  have hAux (j : ℕ) : ∀ n, scale n / Real.sqrt (j+1 : ℕ) * coeff n (P^(j+1)) ≤
      (j+1 : ℕ)*M*Y^j := by
    induction j with
    | zero => intro n; simpa using hWeight n
    | succ j ih =>
      intro n
      rw [pow_succ P (j+1)]
      have hstep := normalized_mul_bound (P^(j+1)) P (show 0 < j+1 by omega)
        (zz04 P hP _) hP ih hWeight n
      have hpow := prefix_pow_le P hP hY (n+1) (hMass (n+1)) (j+1)
      refine hstep.trans ?_
      calc
        _ ≤ ((j+1 : ℕ)*M*Y^j)*Y + M*Y^(j+1) :=
          add_le_add (mul_le_mul_of_nonneg_left (hMass (n+1)) (by positivity))
            (mul_le_mul_of_nonneg_left hpow hM)
        _ = _ := by push_cast; rw [pow_succ Y j]; ring
  have hs : 0 < Real.sqrt (k+1 : ℕ) := Real.sqrt_pos.2 (by positivity)
  have h := mul_le_mul_of_nonneg_right (hAux k n) hs.le
  have hl : scale n / Real.sqrt (k+1 : ℕ) * coeff n (P^(k+1)) * Real.sqrt (k+1 : ℕ) =
      scale n * coeff n (P^(k+1)) := by
    rw [mul_right_comm, div_mul_cancel₀ _ hs.ne']
  rw [hl] at h
  calc
    _ ≤ _ := h
    _ = _ := by unfold scale; ring


end A262395Bivar

namespace A262395Cutoff58

open PowerSeries Finset A262395Bivar A262395Euler A262395RenewalScalar
open A262395CertBridge A262395PrefixNorm A262395RenewalMoment
open scoped PowerSeries

private theorem zz7u {r : ℝ} (hr : 0 < r)
    (hMass : ∀ N, (∑ i ∈ range N, |coeff i realDelta58| * r^i) ≤ 1651/10000)
    (hWeight : ∀ i, |coeff i realDelta58| * r^i*weight i ≤ 7/10) (j n : ℕ) :
    |coeff n (realDelta58^(j+1))| * r^n*weight n ≤ scale (j+1)*(7/10)*(1651/10000)^j := by
  let p := rescale r realDelta58
  have hp (i : ℕ) : 0 ≤ coeff i p := by
    dsimp only [p]
    rw [coeff_rescale]
    exact mul_nonneg (pow_nonneg hr.le _) (zz0q i)
  have hS (N : ℕ) : (∑ i ∈ range N, coeff i p) ≤ 1651/10000 := by
    simpa only [p, coeff_rescale, abs_of_nonneg (zz0q _), mul_comm (r ^ _)] using hMass N
  have hw (i : ℕ) : weight i*coeff i p ≤ 7/10 := by
    simpa only [p, coeff_rescale, abs_of_nonneg (zz0q _), mul_comm, mul_assoc,
      mul_left_comm] using hWeight i
  have hB (i : ℕ) : scale i*coeff i p ≤ (7/10)*scale 2 := by
    have h := mul_le_mul_of_nonneg_right (hw i) scale_two_pos.le
    change (scale i/scale 2)*coeff i p*scale 2 ≤ _ at h
    rw [mul_right_comm, div_mul_cancel₀ _ scale_two_pos.ne'] at h
    exact h
  have h := weighted_power p hp (by norm_num)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7/10) scale_two_pos.le) hS hB j n
  have hn := div_le_div_of_nonneg_right h scale_two_pos.le
  have hrp : rescale r (realDelta58^(j+1)) = p^(j+1) := map_pow (rescale r) _ _
  have hpos := zz04 p hp (j+1) n
  rw [← hrp, coeff_rescale] at hn hpos
  have h0 : 0 ≤ coeff n (realDelta58^(j+1)) := nonneg_of_mul_nonneg_right hpos (pow_pos hr _)
  rw [abs_of_nonneg h0]
  calc
    _ = (scale n*(r^n*coeff n (realDelta58^(j+1))))/scale 2 := by unfold weight; ring
    _ ≤ _ := hn
    _ = _ := by field_simp [scale_two_pos.ne']

private theorem zz7m {r : ℝ} (hr : 0 < r) (hU : r ≤ 581655/1000000)
    (hMass : ∀ N, (∑ i ∈ range N, |coeff i realDelta58| * r^i) ≤ 1651/10000)
    (hWeight : ∀ i, |coeff i realDelta58| * r^i*weight i ≤ 7/10) (j n : ℕ) :
    -(negativeResponseNorm58 (j+2) (n+1)*(scale (j+2)*(7/10)*(1651/10000)^(j+1))) ≤
      weightedCoefficient r n (responseCoeff58 (j+2)*ordinaryDelta58^(j+2)) := by
  let f := responseCoeff58 (j+2)
  let fR := f.map (Rat.castHom ℝ)
  let fneg := (negativeTail f 0).map (Rat.castHom ℝ)
  let g := realDelta58^(j+2)
  have hD : (X : ℝ⟦X⟧)^58 ∣ realDelta58 :=
    X_pow_dvd_iff.mpr (fun i hi => zz4w hi)
  have hSupport (i : ℕ) (hi : i < 116) : coeff i g = 0 := by
    have h := pow_dvd_pow_of_dvd hD (j+2)
    rw [← pow_mul] at h
    exact X_pow_dvd_iff.mp h i (by omega)
  have hG (i : ℕ) : 0 ≤ coeff i g :=
    zz04 realDelta58 zz0q (j+2) i
  have hCmp (i : ℕ) : coeff i (-fR) ≤ coeff i fneg := by
    simp only [fR,fneg,map_neg,coeff_map,Rat.coe_castHom,zz0c,if_pos (Nat.zero_le i)]
    exact_mod_cast le_max_right (0 : ℚ) (-coeff i f)
  have hC : -coeff n (fR*g) ≤ coeff n (fneg*g) := by
    rw [← map_neg, ← neg_mul, coeff_mul, coeff_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hCmp i.1) (hG i.2)
  have hProd : coeff n (fR*g) = ((coeff n (f*ordinaryDelta58^(j+2)) : ℚ) : ℝ) := by
    simp only [fR,g,realDelta58,← map_pow,← map_mul,coeff_map,Rat.coe_castHom]
  rw [hProd] at hC
  have hAbs := zz7l hr.le q58_pos
    (mul_nonneg (mul_nonneg (zz0z (j+2)) (by norm_num : (0 : ℝ) ≤ 7/10))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1651/10000) (j+1)))
    fneg g n 116 hSupport (zz7u hr hMass hWeight (j+1))
    (fun _ hi hs => zz2v hr.le hU hi hs)
  have hQ : (((1473/2500 : ℚ) : ℝ)) = q58 := by norm_num [q58]
  have hNorm : prefixNorm q58 fneg (n+1) = negativeResponseNorm58 (j+2) (n+1) := by
    rw [← hQ]
    unfold fneg negativeResponseNorm58
    rw [zz2u]
  rw [hNorm] at hAbs
  have hLower : -weightedCoefficient r n (f*ordinaryDelta58^(j+2)) ≤
      negativeResponseNorm58 (j+2) (n+1)*(scale (j+2)*(7/10)*(1651/10000)^(j+1)) := by
    calc
      _ = (-((coeff n (f*ordinaryDelta58^(j+2)) : ℚ) : ℝ))*(r^n*weight n) := by
        unfold weightedCoefficient
        ring
      _ ≤ |coeff n (fneg*g)| * (r^n*weight n) :=
        mul_le_mul_of_nonneg_right (hC.trans (le_abs_self _))
          (mul_nonneg (pow_nonneg hr.le n) (zz0m n))
      _ = |coeff n (fneg*g)| * r^n*weight n := by ring
      _ ≤ _ := hAbs
  linarith only [hLower]

/-- Transport the summed one-sided response bounds. -/
theorem zz5c {r : ℝ} (hr : 0 < r) (hU : r ≤ 581655/1000000)
    (hMass : ∀ N, (∑ i ∈ range N, |coeff i realDelta58| * r^i) ≤ 1651/10000)
    (hWeight : ∀ i, |coeff i realDelta58| * r^i*weight i ≤ 7/10)
    (hNegative : ∀ N K, (∑ j ∈ range K, negativeResponseNorm58 (j+2) N *
      (scale (j+2)*(1651/10000 : ℝ)^(j+1))) ≤ 624/10000)
    (n : ℕ) (hn : 116 ≤ n) :
    -(437/10000 : ℝ) ≤ weightedCoefficient r n nonlinear58 := by
  let Y : ℝ := 1651/10000
  let T (j : ℕ) := weightedCoefficient r n (responseCoeff58 (j+2)*ordinaryDelta58^(j+2))
  let M (j : ℕ) := negativeResponseNorm58 (j+2) (n+1)*(scale (j+2)*Y^(j+1))
  have hT : weightedCoefficient r n nonlinear58 = ∑ j ∈ range (n-1), T j := by
    simp only [T, weightedCoefficient, nonlinear58, responseCoeff58]
    rw [zz6d zz11 zz60 (by omega), Rat.cast_sum, sum_mul]
  have hTerm (j : ℕ) : -((7/10)*M j) ≤ T j := by
    convert zz7m hr hU hMass hWeight j n using 1
    unfold M Y
    ring
  calc
    _ ≤ -((7/10)*∑ j ∈ range (n-1), M j) := by
      dsimp only [M, Y]
      have h := hNegative (n+1) (n-1)
      linarith only [h]
    _ = ∑ j ∈ range (n-1), -((7/10)*M j) := by simp only [mul_sum, sum_neg_distrib]
    _ ≤ ∑ j ∈ range (n-1), T j := sum_le_sum fun j _ => hTerm j
    _ = _ := hT.symm

end A262395Cutoff58

section A262395Cutoff58Root

namespace A262395Cutoff58

open A262395Cutoff58MajorantKernelPilot

theorem root58 : type_of% @OMA.S_oeis_a262395.main := by
  have hR : ∀ n ≤ 239, rounding28 g n = true := rounding_checked58
  exact zz34 polynomial58 zz5i registered_finite58
    polynomial58_norm (fun N => (zz3v hR N).1) (zz3e hR)
    (fun _ hn => zz43 hn) (zz5z base_checked58)
    (fun hr hU hMass hWeight => zz5c hr hU hMass hWeight
      (zz4l (fun N => (zz30 hR N).1)
        (fun N => (zz30 hR N).2)))

end A262395Cutoff58

end A262395Cutoff58Root

theorem OMA.solution : type_of% @OMA.S_oeis_a262395.main :=
  A262395Cutoff58.root58
