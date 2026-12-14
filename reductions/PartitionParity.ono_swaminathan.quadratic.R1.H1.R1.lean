import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R1
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib

/-!
Finite odd witnesses in Ono–Swaminathan's quadratic partition progressions.
The 131072 parity coefficients are certified by carry-free multiplication
of the packed Euler product and inverse. Through discriminant 23999 this
settles 887 of the 919 squarefree cases and isolates the remaining 32
explicit parity checks. The large-discriminant input is the nonvanishing
in Section 4.1 of https://arxiv.org/html/2509.09553v4.
-/

/- Partition parity as an inverse and a finite product in characteristic two. -/

open Finset PowerSeries PowerSeries.WithPiTopology
open scoped BigOperators PowerSeries.WithPiTopology

namespace QuadraticPartitionParity


/-- Euler's two inverse series, in characteristic two. The generating-function
argument is as in the merged certificate for OeisA41.noPowerPartitionNumber.R1.H2.R1.H1. -/
theorem gf : (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2))) * (pentagonalSeries (ZMod 2)) = 1 := by
  have h1 : (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2))) = PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : (ZMod 2))) := by
    ext n
    simp [Nat.partitionNumber,Nat.Partition.restricted]
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True),
    ← tprod_one_sub_X_pow (ZMod 2),
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow (ZMod 2))]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

private theorem square_eq_expand (A : PowerSeries (ZMod 2)) :
    A^2 = A.expand 2 (by decide) := by
  have hs := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) A 1
  have h2 : iterateFrobenius (ZMod 2) 2 1 = RingHom.id (ZMod 2) := by
    ext x
    exact ZMod.pow_card_pow x
  rw [h2, MvPowerSeries.map_id] at hs
  exact hs.symm

theorem parity_step : (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2))) = (pentagonalSeries (ZMod 2)) * (PowerSeries.expand 2 (by decide) (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2)))) := by
  rw [← square_eq_expand]
  calc
    _ = (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2))) * ((PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2)))*(pentagonalSeries (ZMod 2))) := by rw [gf,mul_one]
    _ = _ := by ring

/-- A finite product of binary dilations of Euler's series computes the
partition parity series through degree 2^d - 1. -/
theorem factorization (d : ℕ) :
    (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2))) = (∏ j ∈ range d, (PowerSeries.expand (2^j) (by positivity) (pentagonalSeries (ZMod 2)))) *
        (PowerSeries.expand (2^d) (by positivity) (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2)))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e := congrArg (PowerSeries.expand (2^d) (by positivity))
      parity_step
    rw [map_mul,← PowerSeries.expand_mul] at e
    simp only [← pow_succ] at e
    rw [prod_range_succ, mul_assoc, ← e]
    exact ih

theorem coeff_product (d n : ℕ) (hn : n < 2^d) :
    (Nat.partitionNumber n : (ZMod 2)) = coeff n (∏ j ∈ range d, (PowerSeries.expand (2^j) (by positivity) (pentagonalSeries (ZMod 2)))) := by
  let F := ∏ j ∈ range d, (PowerSeries.expand (2^j) (by positivity) (pentagonalSeries (ZMod 2)))
  have eq := congrArg (coeff n) (factorization d)
  simp only [coeff_mk] at eq
  change (Nat.partitionNumber n : (ZMod 2)) = coeff n (F * (PowerSeries.expand (2^d) (by positivity) (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2))))) at eq
  rw [eq, coeff_mul, sum_eq_single (n,0)]
  · rw [show coeff 0 ((PowerSeries.expand (2^d) (by positivity) (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2))))) = 1 by
      rw [coeff_zero_eq_constantCoeff, constantCoeff_expand, ← coeff_zero_eq_constantCoeff,coeff_mk]
      decide]
    simp [F]
  · intro ij mem ne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
    have hj : 0 < ij.2 := by
      rcases ij with ⟨i,j⟩
      by_contra! h
      apply ne
      exact Prod.ext (by simp only at *; omega) (by simp only at *; omega)
    have nd : ¬ 2^d ∣ ij.2 := fun dv => (not_le_of_gt hn) ((Nat.le_of_dvd hj dv).trans (by omega))
    rw [coeff_expand_of_not_dvd _ _ _ nd,mul_zero]
  · exact fun h => (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp))).elim


end QuadraticPartitionParity

/- Base-b packed coefficient vectors and a balanced digit checker. -/

open Finset
open scoped BigOperators

namespace QuadraticPartitionParity

private def pack (b n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * b^i

private def digit (b x i : ℕ) : ℕ := x / b^i % b

theorem pack_succ (b n : ℕ) (f : ℕ → ℕ) :
    pack b (n+1) f = f 0 + b * pack b n (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ',pow_zero,mul_one,mul_sum,add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring

theorem digit_div_pow (b x k i : ℕ) : digit b (x / b^k) i = digit b x (k+i) := by
  simp only [digit,Nat.div_div_eq_div_mul,pow_add]

private theorem digit_succ (b x i : ℕ) : digit b x (i+1) = digit b (x/b) i := by
  simpa only [pow_one, Nat.add_comm] using (digit_div_pow b x 1 i).symm

theorem digit_mod_pow (b x k i : ℕ) (hi : i<k) :
    digit b (x % b^k) i = digit b x i := by
  unfold digit
  have h : b^k=b^i*b^(k-i) := by rw [←pow_add,Nat.add_sub_of_le hi.le]
  rw [h,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))]

theorem digit_pack (b n : ℕ) (f : ℕ → ℕ) (hb : 0<b)
    (hf : ∀ i<n, f i<b) (i : ℕ) (hi : i<n) :
    digit b (pack b n f) i = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pack_succ,digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hf 0 (by omega))
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pack_succ,digit_succ,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      exact ih _ _ (fun j hj => hf (j+1) (by omega)) (by omega)

theorem pack_digits_mod (b x n : ℕ) :
    pack b n (digit b x) = x % b^n := by
  induction n generalizing x with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack_succ]
    simp_rw [digit_succ]
    rw [ih,pow_succ,Nat.mul_comm (b^n) b,Nat.mod_mul]
    simp [digit]

private def checkDigits (b : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, offset, x => f offset (x%b)
  | d+1, offset, x =>
    let k := 2^d
    let split := b^k
    checkDigits b f d offset (x%split) &&
    checkDigits b f d (offset+k) (x/split)

theorem checkDigits_sound (b : ℕ) (f : ℕ→ℕ→Bool) (d offset x : ℕ)
    (h : checkDigits b f d offset x = true) (i : ℕ) (hi : i<2^d) :
    f (offset+i) (digit b x i) = true := by
  induction d generalizing offset x i with
  | zero =>
    simp only [pow_zero] at hi
    have il : i=0 := by omega
    subst i
    simpa [checkDigits,digit] using h
  | succ d ih =>
    simp only [checkDigits,Bool.and_eq_true] at h
    by_cases low : i<2^d
    · have eh := ih _ _ h.1 i low
      rwa [digit_mod_pow b x (2^d) i low] at eh
    · have right : i-2^d < 2^d := by rw [pow_succ] at hi; omega
      have eh := ih _ _ h.2 (i-2^d) right
      rw [digit_div_pow, Nat.add_sub_of_le (Nat.le_of_not_gt low)] at eh
      rwa [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt low)] at eh

end QuadraticPartitionParity

/- Carry-free base-b packing of truncated power-series multiplication. -/

open Finset PowerSeries
open scoped BigOperators

namespace QuadraticPartitionParity

private def convolution (f g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * g ij.2

private theorem eval_pack (b n : ℕ) (f : ℕ → ℕ) :
    (trunc (n+1) (PowerSeries.mk (fun i => (f i : ℤ)))).eval (b : ℤ) =
      (pack b (n+1) f : ℤ) := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ n)]
  simp only [pack,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  apply sum_congr rfl
  intro i hi
  rw [coeff_trunc,if_pos (mem_range.mp hi),coeff_mk]

theorem pack_mul_mod (b n : ℕ) (f g : ℕ → ℕ) :
    pack b (n+1) f * pack b (n+1) g ≡ pack b (n+1) (convolution f g) [MOD b^(n+1)] := by
  let F := PowerSeries.mk (fun i => (f i : ℤ))
  let G := PowerSeries.mk (fun i => (g i : ℤ))
  have hcoef : ∀ i < n+1,
      (trunc (n+1) F * trunc (n+1) G - trunc (n+1) (F*G)).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hi,
      coeff_mul_eq_coeff_trunc_mul_trunc F G hi, ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
  have hdvd := Polynomial.eval_dvd (x := (b:ℤ)) (Polynomial.X_pow_dvd_iff.mpr hcoef)
  have eq : F*G = PowerSeries.mk (fun k => (convolution f g k : ℤ)) := by
    ext i
    simp [F,G,coeff_mul,convolution]
  rw [eq] at hdvd
  simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_mul] at hdvd
  change (b:ℤ)^(n+1) ∣
    (trunc (n+1) (PowerSeries.mk (fun i => (f i:ℤ)))).eval (b:ℤ) *
    (trunc (n+1) (PowerSeries.mk (fun i => (g i:ℤ)))).eval (b:ℤ) -
    (trunc (n+1) (PowerSeries.mk (fun i => (convolution f g i:ℤ)))).eval (b:ℤ) at hdvd
  rw [eval_pack,eval_pack,eval_pack] at hdvd
  have h : (pack b (n+1) (convolution f g) : ℤ) ≡
      ((pack b (n+1) f * pack b (n+1) g : ℕ) : ℤ) [ZMOD ((b^(n+1) : ℕ) : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    push_cast
    exact hdvd
  exact_mod_cast h.symm

private theorem convolution_bound (f g : ℕ→ℕ) (n : ℕ)
    (hf : ∀ j≤n, f j≤1) (hg : ∀ j≤n,g j≤1) : convolution f g n ≤ n+1 := by
  calc
    _ ≤ ∑ _ ∈ Finset.HasAntidiagonal.antidiagonal n, 1 := by
      apply sum_le_sum
      intro ij hi
      exact Nat.mul_le_mul (hf _ (Finset.HasAntidiagonal.antidiagonal.fst_le hi)) (hg _ (Finset.HasAntidiagonal.antidiagonal.snd_le hi))
    _ = _ := by simp [Finset.Nat.card_antidiagonal]

theorem digit_packed_product (b n : ℕ) (f g : ℕ → ℕ) (hb : n+1<b)
    (hf : ∀ i<n+1, f i≤1) (hg : ∀ i<n+1,g i≤1) (i : ℕ) (hi : i<n+1) :
    digit b (pack b (n+1) f * pack b (n+1) g) i = convolution f g i := by
  have h := pack_mul_mod b n f g
  change _ % b^(n+1) = _ % b^(n+1) at h
  have eq := congrArg (fun p => digit b p i) h
  simp only [digit_mod_pow b _ (n+1) i hi] at eq
  rw [eq]
  refine digit_pack _ _ _ (by omega) (fun j hj => ?_) _ hi
  have hbound := convolution_bound f g j (fun u hu => hf u (hu.trans_lt hj))
    (fun u hu => hg u (hu.trans_lt hj))
  omega

end QuadraticPartitionParity

/- A checked finite prefix of the partition parity sequence. The identity
of the Euler and witness products modulo two is verified by carry-free
integer multiplication and a balanced check of the resulting digits. -/

open Finset PowerSeries
open scoped BigOperators

namespace QuadraticPartitionParity


private def stretchBits (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | d+1, x =>
    let k := 2^d
    stretchBits b d (x%2^k) + b^k * stretchBits b d (x/2^k)

private theorem pack_add (b m n : ℕ) (f : ℕ → ℕ) :
    pack b (m+n) f = pack b m f + b^m * pack b n (fun i => f (m+i)) := by
  unfold pack
  rw [sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [pow_add]
  ring

theorem stretch_eq (b d x : ℕ) : stretchBits b d x = pack b (2^d) (digit 2 x) := by
  induction d generalizing x with
  | zero => simp [stretchBits, pack, digit]
  | succ d ih =>
    simp only [stretchBits,ih,show 2^(d+1)=2^d+2^d by rw [pow_succ]; omega,pack_add]
    have lo : pack b (2^d) (digit 2 (x%2^(2^d))) = pack b (2^d) (digit 2 x) := by
      apply sum_congr rfl
      intro i hi
      rw [digit_mod_pow 2 x (2^d) i (mem_range.mp hi)]
    have high : pack b (2^d) (digit 2 (x/2^(2^d))) =
        pack b (2^d) (fun i => digit 2 x (2^d+i)) := by
      apply sum_congr rfl
      intro i _
      rw [digit_div_pow]
    rw [lo,high]

private def offsets (J N : ℕ) : Finset ℕ :=
  ((Icc (-(J:ℤ)) (J:ℤ)).image pentagonal).filter (fun n => n<N)

private def eulerPack (b J N : ℕ) : ℕ := ∑ i ∈ offsets J N,b^i

private theorem pentagonal_bound {J N n : ℕ} (hJ : N≤pentagonal ((J:ℤ)+1))
    (hn : n<N) : n ∈ offsets J N ↔ n ∈ Set.range pentagonal := by
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := mem_image.mp (mem_filter.mp h).1
    exact ⟨k,hk⟩
  · rintro ⟨k,rfl⟩
    have htop : k≤J := by
      by_contra! h
      have hb := pentagonal_strictMonoOn.monotoneOn (a := (J:ℤ)+1) (b := k)
        (by simp; omega) (by simp; omega) (by omega)
      omega
    have hbot : -(J:ℤ)≤k := by
      by_contra! h
      have hb := pentagonal_strictAntiOn.antitoneOn (a := k) (b := -((J:ℤ)+1))
        (by simp; omega) (by simp) (by omega)
      have hneg := pentagonal_lt_pentagonal_neg (k := (J:ℤ)+1) (by omega)
      omega
    exact mem_filter.mpr ⟨mem_image.mpr ⟨k,mem_Icc.mpr ⟨hbot,htop⟩,rfl⟩,hn⟩

private theorem euler_bit (J N n : ℕ) (hJ : N≤pentagonal ((J:ℤ)+1)) (hn : n<N) :
    (coeff n (pentagonalSeries (ZMod 2))).val = if n ∈ offsets J N then 1 else 0 := by
  have e := pentagonal_bound hJ hn
  by_cases hm : n ∈ offsets J N
  · rw [if_pos hm]
    obtain ⟨k,rfl⟩ := e.mp hm
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with hk|hk
    · rw [Int.negOnePow_even _ hk]
      decide
    · rw [Int.negOnePow_odd _ hk]
      decide
  · rw [if_neg hm,coeff_pentagonalSeries_eq_zero _ (fun h => hm (e.mpr h)), ZMod.val_zero]

theorem euler_eq (b J N : ℕ) (hJ : N≤pentagonal ((J:ℤ)+1)) :
    eulerPack b J N = pack b N (fun i => (coeff i (pentagonalSeries (ZMod 2))).val) := by
  unfold eulerPack pack
  have sub : offsets J N ⊆ range N := fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  symm
  calc
    _ = ∑ i ∈ range N, if i ∈ offsets J N then b^i else 0 := by
      apply sum_congr rfl
      intro i hi
      change (coeff i (pentagonalSeries (ZMod 2))).val*b^i = _
      rw [euler_bit J N i hJ (mem_range.mp hi)]
      split_ifs <;> simp
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext i
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => sub h

theorem checked_prefix (d J x : ℕ) (hJ : 2^d≤pentagonal ((J:ℤ)+1))
    (check : checkDigits (2^(d+1))
      (fun i z => decide (z%2=(if i=0 then 1 else 0))) d 0
      (stretchBits (2^(d+1)) d x * eulerPack (2^(d+1)) J (2^d)) = true) :
    ∀ i<2^d, (Nat.partitionNumber i : ZMod 2) = (digit 2 x i : ZMod 2) := by
  let N := 2^d
  let b := 2^(d+1)
  let f := digit 2 x
  let g : ℕ → ℕ := fun i => (coeff i (pentagonalSeries (ZMod 2))).val
  let Q := PowerSeries.mk (fun i => (f i : ZMod 2))
  have hb : N<b := by dsimp [N,b]; rw [pow_succ]; have h := Nat.two_pow_pos d; omega
  obtain ⟨n,hn⟩ : ∃ n, N=n+1 := ⟨N-1,Nat.sub_add_cancel (Nat.two_pow_pos d) |>.symm⟩
  have check_coeff (i : ℕ) (hi : i<N) : coeff i (Q*(pentagonalSeries (ZMod 2))) = coeff i (1 : PowerSeries (ZMod 2)) := by
    have ok := checkDigits_sound b _ d 0 _ check i hi
    simp only [zero_add, decide_eq_true_eq,stretch_eq,euler_eq _ _ _ hJ] at ok
    change digit b (pack b N f * pack b N g) i % 2 = _ at ok
    have hf (j : ℕ) : f j ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hg (j : ℕ) : g j ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt _)
    have hd := digit_packed_product b n f g (hn ▸ hb) (fun j _ => hf j)
      (fun j _ => hg j) i (hn ▸ hi)
    rw [← hn] at hd
    rw [hd] at ok
    have hc : (convolution f g i : ZMod 2) = ((if i=0 then 1 else 0 : ℕ) : ZMod 2) := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).2
      rw [ok]
      split_ifs <;> decide
    calc
      _ = (convolution f g i : ZMod 2) := by simp [Q,g,convolution,coeff_mul]
      _ = _ := by
        rw [hc,coeff_one]
        split_ifs <;> rfl
  have htrunc : trunc N (Q*(pentagonalSeries (ZMod 2))) = trunc N (1 : PowerSeries (ZMod 2)) := by
    ext i
    rw [coeff_trunc,coeff_trunc]
    split_ifs with hi
    · exact check_coeff i hi
    · rfl
  have eq : trunc N Q = trunc N (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2))) := by
    calc
      _ = trunc N ((Q*(pentagonalSeries (ZMod 2)))*(PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2)))) := by rw [mul_assoc,mul_comm (pentagonalSeries (ZMod 2)) (PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2))),gf,mul_one]
      _ = trunc N (↑(trunc N (Q*(pentagonalSeries (ZMod 2))))*(PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2)))) := (trunc_trunc_mul _ _).symm
      _ = trunc N (↑(trunc N (1 : PowerSeries (ZMod 2)))*(PowerSeries.mk (fun n => (Nat.partitionNumber n : ZMod 2)))) := by rw [htrunc]
      _ = _ := by rw [trunc_trunc_mul,one_mul]
  intro i hi
  have eqi := congrArg (fun v : Polynomial (ZMod 2) => v.coeff i) eq.symm
  have hiN : i < N := hi
  simpa only [coeff_trunc,if_pos hiN,coeff_mk,Q,f] using eqi


end QuadraticPartitionParity

/- Data for the finite discriminant certificate. -/
namespace QuadraticPartitionParity
private def certificateBound : ℕ := 23999
private def certificateDepth : ℕ := 17
private def certificateEulerIndex : ℕ := 295
private def certificateBits : ℕ := 0x45c697cefe6f7a1e0f5f15040b63529784fb773ce3e689572a0253205c89da23cf961bce0567a9b72dfcede3e12b341bbbf2cbdc18c4edb7d8c22c63155a28f112ffb2411eaa252a6e27e6fdcbffbeb3f5070a7002885785c575aa993e460cef042cc401b06d3635c89ea04551a1f403a45f5139a2ebf6dcb54a9a6aa81ae409b3b618248c7ae6c3c0c3e2d24a6a8ca383b1ce7ddeab90f34b79ef98ffaf3cf9534726ee34cbb2dca7997720d6bbfc15841f0ff3eb1b44d5f8ed52d9ec9a04e6230d50c81cec3321613944522bccd5cde95114a357b53a8dfb0ac77f000d5b863d3c2268d28a918caf4eedf77381265cdb64e93351bf03e6137b7dfaa98575f46dd1d75a7afb0c3a374350a46369691522d92de0889dbe5e3f8356088def9d56ab4867be831860c5b2717920666f6e156a18fa764691e3d35285158724b64084bbc2fd976ea8c0db0b839df98b7200df26de450213aabd6e43f4e0917e8e0d936f648155e854cff26ba04a3b5332d376d971a81d68dc08b6a2d198128d9c21e85f6561a86a8a264f01533f748e58d9152050a1bde30ee44e4e84bd6ba1e6e020463f408e3209df6bfee6b178bbcdf950a0fd6177997a3f314ab1cdf51bc2c2abd0543273dc5a058f8db5aa5238b9068c40ef7f4d8cc3becedfcec12e025264a751c5bf820e5a39c11cd1ab59af411eeb60371f1ddc4c8a3ce95be4c98120dcfed2cb1c92d91c2631c838dc946b42066d0b091ad9432d54ce365340a8b3fa4f39c6bdca211c6f57bd1071df9ac2f59ed406629d74f1cbf3e78969494744b75fc63d6b5c7c6bbd150c092bca643b009ce24fab3f6708155af55190a0c879833cfb8dac3a10f4b2fa14f7ede1497cd5c3039ccd2c39c6182c79a8d328b5112b0cdb25246ddac9143accc4088d889250897d24d8a7b9350fcc006bda9cee215c0989272d5e1cc0430854e03dda128a8d6237442c662ed6b6461141dd530b560460f4c3e1943619166e7e49dac7e2c1ee1ed7c8b4f921514acd7d53d62baf8cd8fc213929e1b4362575bcc051810f6041a02cad08520bae5fed2ca9066714950095f56b5a9fe3b2ecd77a98e72f8880a3aeb4fbd91ae5b19018b2207be3a28bdcdedae9c235f2bd666125ce05ea4ca4f419666ab95c863f24a6e8d67a65f1c5200fec13e0b04cdb22c5bf57a0c5b509e731f0eb6a55f9bf8e37c83ddd48fb8637659e62bc8a14b11f20eb632634b5f32ec922a1061e8fd7eecefeb772bf16d4b5070c36e2197228149bb6f5279e8d32148f81f3c4424540f5e533412f55396f4bf521e7b0f8e5f59e5542e56eab67d45a36b773798fbd79fd06131acaf93361cf1f829555a98dcf14fd18404bef64fb11b3f0e129d18754eceb9cdcd382433211b6c95d045b88bf1f738b60decc08688ba65ec2aedbddad1622dd3ec3829b333a338995b293a5c40142b177c7022e59da14d6eefecd53d3ef476475a36fe6ab6f973534e1059711cb0c19ca4de027d935f4f7380277a32b7147cc672606eb22c81574d472b7c5d7429cfc1a404a8e9990e4299b188df3781749268a416f90a1668a126937ed6f181875084659e0c16f4e1da2949442be350fa938ddd7777438b27ccc9920c08aa8a21ba2b5f01a0621d25817eadc881b88346472ffca99776c79247ce29ac25f4f2da86517ee21a57c7c4861ece97ea0dea69cb0e2a244e71eae3c7858c662077844f793ca5499c8ea2a7934fafb3e221cacdc2cd2f532d6c04da89aee22df7637dbf2eb6a77ca4513f9e5d60e377e05bd5281ca5d3bff918d625bb868c54135af3809c413b2422126251f3d8d35dd7a46b985125c976b60d7d074efba9b0fe8b20fb02c882e5fc4d7f55382737fb3ea776072b4789f53169cde2c25d652bc732d4749b66371eec59579fdc76e7aebb39260535ace41bf6b6acf01e874f2c8bcf5a592aaa24745a4c2e7d44651510e32b56005b90926ebd8efdce2101cac92c60241c0c630b43245142a1849d7192aef62c17f8beab0a1e69d9c6ef03d41a9711b3b882a20985cbbbc65ab9cd9e21dcd505bc7442d33000a4ec7dca1c8e5e0cc5d748ca186928ea2db26c5a8d9c6ddc3144f0f51c0ac6e908b607da263ef9ebc92ab051c3b69ae35ef6cdf70bd13550ce75692f8f3d00bda24a6eb0f4606031577559cce8b1b7507a8722c87e2c56312382e514ba7eb37d7c723036d70a73ac6b77e0c1e84ca694e96d80c75b922a437090853d05c761ea7d46eac5c1e2a077be4476a3aa43191a575fe71142e9c413fdd67d239a01ef284a708be9ce54eda90b3cdc6efbc6ca52ff3bfabda480d1c4dfc7d519e83dfad3db506705205dde1463c4de602a09f9a0e8742c0ebbeb54efa8dc81d69131062d1cb62279fc70d502e34c3625b2c2281c954594f50c4eb7b3817ff42c9a1aced9e952e7001913d13660939e6b46927cc123429c083011f475f292bacce6dfabefed198aecf9effed17b8e215ea97de81997107318d47bded83f2c88a96269a2ffcf1e9f8d5b1a108fb3eb92c153f18e02bd7e60930e550ecd95ab9cd14eadfaa6fec47dd9d3480f7d82fdd1f63fadf37d959f23e8ce52e58730751fe7743b9a4a42314e69c3bd9caafadffca9aa9c13e5070392370fb2297228fb59055f4f526d363c619158e9782f52250f11cb72467404c322dbc489a0b9dd7f9e84adf21cfc852e43b1b52513d656c8f80fad32c81b05bca690d312418f34a2074a5a584c7d841c151e4520c30ef79ee64b26166babe89afdff1a5fbac8415e480bdcf9da2e3fcbb5334127446246719cee0bc569265d45efcb0443f1de73202de00e5c80b302a41ee67dcfaf6b3c471b850cae867583973e2d106b78774356bcd38d18ad46349d85264ca1241f4a01ce2a6bfd54ba43b182fd85f1be67eedbb0015f6289fe3ba3ee015d16fa0d23782d7df1d96ae05f794bfed6c823623c50d15d6ff83f968af1ca4e57d7c33760d193262825158fb170c4d2af4cd0075c152f0898c55bdcd6b41cf8a895d34229ce01d0bdbe88c4c84172eceb6bf91d4f3ecd87bb0202e01af5cf7febbcb5508d6009a1003c3f3bcb6ccb6f1b01f41bbd2910bf4872836b647ee0253d35a9853086650e119fc5f100f534e4eee93466d9aa4202fa154a4ef5dc3f00aaeb6f22da8fdeccbb11071c81425c0be55bfc0649590a8498b450da685c2a0069fd33189195d99dceb6ce2604d9c48d530425540e700588d1e9ec0b32121d89d84bf386ae8c9e4428ed20e1cb0156eff87aae60d56c8913eeb2a65f121aedd68838f4494a18c8fcdf775bcfc0c79ca53c60da31064de20fbcf356e7c592dc2df9f1662af731a8a80ca3aa3072e2ea39b047f6879f4b88c47b31195e037260812878fb1b073326e3aa7ab92dd967a7cc4a9f5bfb83b9c9a013f14857e823b30c1fc60d6ad8142478ceec147843184f97fcd06caf1027f02bc9a1e375ad512b51bef7b892e0199796677e8f7d5abdeba29a07e15b60f7538ba79a448998eac6ea1330d0ed0bafaafa1be374778d5734c378aa895c4138bb4a27b7f24a9646603aa1d1817d8fad342dc97e65a3879fd8d0d27c2f514317e143d0f70158530b4f4822a5112b275650240718dbb47e5dc5d0afbbc0ef82a5ed45949df88efe52d39d5f8fa21db85fba8545bac5bffac4f72ca1e380bbf948890c8a31c680778e65ce3bbd1776e3dc3809135ce9d1d8fb3c96c75ca2d2abd44f4aaaeff508d960c6cdbd521a0e4763087b6a9da1998ceebe103a93c6721429179e9d80ad9db4e5bf4748d2d6bba6ef197410dcdcba69112450f3f49af1a0aae30c4e00e7606950528dfc685f30d0bdc90dcebf0252ee70a4966e194800f073d8afca279dd4bf173c55a8ecf111dd62aa4a1521e7921cb11eb953133b7821649dbad37c4f10519d083c4af44580be38cd5ed7b94db96c6eae7bbc3e90af00451148072721dc79cc3f97ea4ab3a614e898fffe2bec6a5938bd624bceea23f0b492cbd48a390fe05d44ccbc79af4cfe7fad1a7581628bdc4ea7e8261c7a778727712c0fc7415266c4f3a399310790a80a738703b0cc6b3246a249d77d9aff702e5a743e86bdbb2630694d800e65f5c349420433364e73c33093a825f2ebf038e6beca65c212451cd695ab141617c30de0071385d3b4a74d2bbac5d8bb18d94979eb3a45c6b7e95374e48cab0026000a9eb01418cf7c8381404832432233f7368f2aa25b301a06c2e07139a7d88c4abb6ff99279fb78dc9601eca2b26fe9e4a9c21a2b81c0f1977f13cc6cf79c0ef48252950b67cb1799d1540130d3864a4b4c7e8f877de62b9fb3ec5f71734b81b36e23f1e6910b10ed08b946b31d7f2bd1f80f97fb4f0b3b55523224093679168f7a519e3281f818cadc0a43ad3b917c62915fe390566669e177ebf71ec6aba68a2b28429c3ee51670cda4e50808433b85ce1c9ec7c3c3f1fbd034e12cb891f63e604361e1266302d71c70e2f22858e3df6e4b7ec24cdf9fb855585cc4032a842b4cd66783f94eb731bc6ee1d09399b40ac60730245f905136aa450096ca5ddb38d6eb3a32ab3b1a8c8036f0cec3ba7dfdc34334c9ab8388d880d23caf1a5d237f25bf1c5b5c7d887e64f74a55c43a20212685f785d796d49a7ade3cedadb7f8309281e65235a40d0451f00c32f785e22e427884d829468b093f0bcb464785a75343b465af70e51a7e7f14136ada8c0bb647574893052d57f336696b9631050aa4ab24028b9045aedfce57202d4262391e219f97b1a75a8e883ebc8cbe0e321c417664c136dcff9215e23928be1293c0a2cad028e8545a093cab994906580947610c0074af24471381726406cc9443778070dd05b91f50b07161bc52c81073f5f061f4fcfe1a421810a08d787a29e39bf227eff3ef62608cc7fd9daf23156aabbed591e9a148ca62db457226735925e69b299994591b395d1af7f00d797ccc43d31ceea299f9c95209f1faaabf8bc714157bce757e50c343341d2491e2e10ee4dd8ef55b866cbd21c3baf9c3ba20a6478a2659cf0896ad16cf09974bcbfabaaeb2ebc3defcaaa394e61260f9d91c659035624e28de53d6dbcbb1882abdd6c3b2fe0778d32b8b99a510f365a8548e1a86a69f833cd3966faad6c5f55843f4dfb5a0e0e7b37c503250e96f25c3502c32ee418105d47107c82059cec2a7ffd0baa92ec2201986018082f00b13a6bce967a4a51e4d1b93c0cbf58f22b30ba035c222f78402a4a2a1c3d0790a96f4e57e2f633175447d378d55a9b720ca632a025ad35858bce70238929c8f9b7a5280075336b0398e3e34255f1eda7f2b2e764b3969bc00740341d05b43433edfffaffc17251a63eebd4b734d77cdd4dd2672eb587b5de83d766e9c06e0d20c2417b24e850b81ca58868301cf40c349b503de81728a673d61298c2060de8794571345b75e2e733386f6c0e501045db3570277adacd81aa48a7f5b47cd11c05dc013dac9c1ee20e71eceabf3360084b058ece403986d4c708218e911e06cc84cad45fd218310094ccf124daf29ed3a51c51801a9b13a331d8b5aaabc98ef3c81267cb08554a01784661c4248919498d9e4ae21025b7fc6f273a688606838aebcb3d317fdabeddce00207a13c43ec6fc26ac5a12ae1b2b45aa3a195dd6d716242c352bd64564eb3c90aa33942679c0ecb629b758c77c17ebe98b90163505eb7a975b53fde0f0ac0911e82b1995f4e16da4a0424e8923b33cb3c0efb4eaa9602f8dbc1edb0aee871af12e82d53ad55103f64bd8aa1b278fd50eef448239933d1601d0d05867309cbb30cd88ee140a8763fb5f925a90ce04c3f735d459711504b9375ec70fb76f78d1f458ce94fc89bcb7cb5c8c9a79910d9e77a65a787fd315f4b01f34aa12102162a27b09309f8f2610fff7c59a4718225f633e87341ef240719521efa01f4458347223b3b9c45c7383578da92522ac4e419522c48d71221737910a29d0aa1145bfc5af79a9d668abc9b3a39cc4433797f7ad1da4e75255f20fc70a4e816680f14c42e99496afdb48543c8ce05a198a05d075d1b3607c5dd0a89f0a5e47c083c4384b82f0aad337250f60c4ca8b61f6627c6f47123388584764670d16c566a0fce4b3d03e40f99ff68502ebcccf21630820b12ec5c08b5402a887fb71cb8cac6e3f790f8c65eb91883b77dc94f004533a834b736a001dca16adf4d9d4d7e61505019b1dab65172fafc1a415b6261ed6af56a321076025169ed88f910036ca4bf3effb5491fcb65d90b1cb7344a00d3177f13c1b57373fe11d726d33777188447c30c9e26d42aae8942dcfa71f05a381b907dcefb66a5c86db46ab215ffcf8c6d26f63b5db81a961ae21b9caf765988dd56ceeba9e2a1b5ba2f3797056509fdcf4f7a7c51395fee81e88e96c3c171495f2899b6e7507678a43742164b053dd5cb89531fc6d446c837716dbb8fa89a09741f8ceeb34fe9f6c832c708121b99ce951699810c64b20bcedb0d935a0bca9530bc68ee2e4b1313dc0095c0608dc8e993ed13cbaeac6e66863a406c3b193abda8e8981521a1cb698ecccebb96746229e347eaed8d85f5b5a939fa32e863e00b5e4f3409c0446d0f6b0b6f6cb53e2a341065cc68529c0c7d7344af3c9d357e31d71ba8eb869650a288fc34a9bf39c371dd7e741316207b3aa90af1871df8b5d35e86063454f0ec27094281421452b977eddbc5477cbbc3ed8c3662d80c230adc45f836cc6c29cad9348aecb75c1dc3af8dc0a42da85eb7c24d111024f81f447b424535b48ad75970c32d1f756ed754ced1c860cf0e0eb1a049232b2f0ecec333ca13648348bd942cbd80e05062f7a6d87c6fe916a70365d45abea2856a928d2cbc6e3c6e56665ab3e0ef3742935d1486226c203b5d8bfb34e0f6bfda7acd865ee657285b976d06f9415b6848e246f1d4589ddb95f07659e7cc5ca823c80db38f0014f9bfb17af68af566d60a5d694ce8c5d8ba067e057f4425e9aa1839fb95a4a3bf467de801f919891bc1be616d78ae0c9eb9a3ab34d90254e2bfb377f0674eb7d7101b0b5489a3965161de4972093e72f860626426d8232f1222ee6de839305a71ac01895a0837228adfbfab502ef0a90c28b0054a97ce1f2b371db883741fc8b787c0eb7df9c59f7e1b4c373d5216958c522caa6af80d06b5911ca0b83c9d444a28fba889328ee63361cc3600c91448f002a50baf2822b60521dbb2040d69790b7098fae0018a8b5efcd6fa3f927524acfc8ff03047fd3e6d62807b70c82b824863c4dc7cb7d937b41394cef9fea43f5544d8b68258cfac90c1a1b21f1b21e8ba1321823cfc498f31a5db6a18464be190c897dc3c09040d9dad0d71c7d9b1bc9da262feb081fbf575f12829f0e9be4389c5ce9ab183aafa086ffbdec12f0b8ae13fe402aa345c5cfbcfb889dad6061f1c9eeac32edd8486d00b4d1c71bcc2d3aa043945549fdc5288030971e8713c72fcebb3113a90642f89f5224c7549ee2a7de9445d2ddeba60bd870d99424f4b846109783b09bd8fdc64092e8506bf8f036273a1c0b3eca3316c1fd056a5275e63adfd1e8245a30126c0bb05f31fed46e4f71474075170fd6dc1fb8c92a335113aaf185fbfec720b3097e2ae9198b6e7e9ec01cfcd38c0304553fdd581290a14d615c244be23577f7d0b0dc97b0df4cbbe1d31cbcac6a8ff71dfb5243c99387903f8c3d8d632f1e4c7d0872762e834a9b9fddb3912741bed892b3838f0d37ab7c6ff78593386fe0029cd2f55c2500deac439dfc305f2ae73efb27b3ac6d9b732c0504630c86e5d3e7a6738bca9782183a8316d19346947577d2e7b02d30776c6d77b1d1fc28f9863b90b49b8d03e3c1a062113d6403f9c93ca60216f99585a9ccd4611e7a40a26654bacc1130979bbe554ba2da98a662bdfc05e75560ab12dfbd7944225435c3873d553c0c1224fb8eb62e11b3b970fa169734b0a755fa8fabf1fc8218d9b2c36eb1ba44e3c33d834e67edc543d8cea645228dd80b10d98cf978e1d726500817b4fc1cd73b8993be8fae869e153ef31cfd46f33345687dd26d3c82c5c33279138a110b3e2f29bcfc2ae34f7eda4c85428beb2d6db7169105dea1e56c643ef25e85a385064801d09f7d7f8279dc3d045f605c1e45fc6ec5535d85a351b96a02c47fdd9ff0478b1f62048cd4f12629ec46de2da878edc8008bbcd8236507c7029d5b932051846fdb74758a63585a04ba67801ee9dcf847c3bd76593d9094b18e4480e5c24ff1b8abc8dec0e2ac06f712e775e03b85f02979f9e802f186904587da80c2f3f75447882c449efdfd38174f01051a9a4176605c89a9a75884da50f31de8ac8c7f4b6527afa3104a5018229a26cddf3bece31cfd2a000f805a4561011b9065570732f8e5d08b23b5e3fe31037c8f0fe33f7001aa81c447261a9e04ce967ae5dbafd46794ade56cb5036f378ed0095ac66c241173049356b0bb8adec485437460ce84596a6d1c07475a72a490831e89a5658375edc55223d04fdd673c89f513545725905a0322f12d03de1fd0f42ba5b7d3e6680fd5f806c3bd5703dee6c3ba9833763a1809ff8012d23be028bfb59ef70b20000a9e2e3abfc788d91672b7147cbb97111b1f077a34ac1cc85560dd3ef2ee774342e51a5b8b11c888e8382ae0d2ec5a2794b4b70f2f15b18ab29d10f4a67870280a655e9732e81fa8c13adbb4d0b724b4471e1cc75b10d490ee4eb479308f81d2f4ed794a5f4b0410eb96ec1d972b81d84ed37229158dd88cbdb80a57494addf6106425faba3245319800a241cd5618dcc6258bbbd6d05630d415a5a2e7302f4b1d4a143a7a0a3e56e3186e40e7dfa93e50e9e4ba54630318774e0f28b5ab268017f4b5d44577056f5b7059cb065fc9796f68baf439145d401f589335c7d5642a43de02428582fcd3ceb875f256446f9674705ae93aca8d46fb0e634e0f03401ac9efbaa0a6c43128a18f46724c6457dbf81eb92455534c1d7f6598ea499d788ee29bae52c64d3db5c2c7ed4a938c6b6968f23b0671ef6c0b546132de74881543beb8ab9a985e90d3793865bcd13ec31dc84e1e3700b200824d9fcb6d301437d32c9c535f588024a43e5ee8e7d56e5db42622976259079b4f70ea0e291b64061a0e732177e545d50219fe4186bb7aed0f391be0e846b0b181cebd171aae95f2f22157450bb06bcd8da76c24284321ce7a6f14312d327bb6f526ab2d3fe9ea89d6aa78c2dfcdceb956fe413fb32c16df5cad3b7d8db53e75ada46edd8514c336ee80dc236e387b3fc6ff36e621b434df93848b4c7f4f6a4cc513a34934e7312c88f5c43cdafa71579e3213ac2a2f6627673c504dd2e4f08d83749f966fb5873a85d6dc765131195881ed496dd7183f66c6f7d560d8be7f44703b0d87e77172d636a804a9c7d00bbd1eb6240ef569241953bb8f2b1d0d44c08fafc791073b7dbac103deeef6175c83b44aa822a77eded1bdc150fb9e0682565b2c6232f99538b99639cc206427afe1940051a8bf5f23247ee52d8c77c1ce6f904129151eb7efe65da2bfcbe471b18c5a59242f673562b25ef055ccd14a75ae8db2729f2da9e09e979b7dd9cce80a0f85251b9252e4e4486ab6ab6ddb45cb33fb6f23a3ffcbcacbaf13838e1d18a35d54d13c07793835851bea9e68afcd3342691a79b4430abf2d13dd5bc6257f23f2dc51032ddf83c0af7ee83fa4707dcc965beb4784d034210e0c3691666472c30ca084c3fc41d172f35516ff0fb7779bc13ed8a0b7eb3213359e1a697212bf6f5368bc307d0e900fc1bb5137a11c81c16c2574529685e32ff456a3ece56d2783fc11eb535457969e330ae4719c07a11dd253bdc99acebbfebaab3f5fb2688e21ce6ea9991c7d7a88ba330d6a145caa2f06176a5171891df57cf230560653867f88454691316491d014c0eb63a6076bbf656fc22faf040ccd30b20885c3b523572f4e8fbac81b099f7024efc14c35705c1ce480a80557514562847e6749df772119b2fed94b1aa8edf2be25f0ebef08b5759b8644724882b48c9069759a5f4222427f5c929ea373ac910b6e6686d93f28b90a8473df728fd446cc09b0c5d4357ee8d03078e9a17e7718656f07044e7d7ce80057743114349c01dffb91b14ae07c6b226783b86c062bb6f821a062e46842ad7a735257c2affd1136659d7f2af320f5093dea860afaa82604b6310f2efdf2e3c38aa747d806ae608558eeb975660ff761f9370199d622bda4edefdd7a6bed78f6b1b66f982d8cb9c76f9a945b3d0b6a95955fd5d7dca72349b15aed434041de73680444f888e4b435c9874ca8d38bb9b63b819f68ba05d2e2623c25bc161521967df26ac61d50f56e97ff67645c486003140db4b38b5f56024b49af68d352f303a2a873e7cea3134e636d4d5349ecb57cc7637bcae967fa6cbea3688e37b995a221afaaaedffc4db5beffe3f7d91a1b5b80be5dd468f1275292893116338d5fd061a8f9c9fd2d065732c50b3d40dadd845db7fb569f7ced104cbdefed260480e26771daa59ba2cea8ae6a4c7fc335a01daf93e275e1c61a45b9499cc01453cac09dbf92d55003845a2f9f68971349204a4fba70151b393f9741eff724326f6998cc395156746a8c37c4feda43f75f22bcd63fb46baa7db17a7d715fececdcc18152966a14c54a8aafe41e4c041737139094ae59ec2ec2c7d42c15ed8349005fdb5f05aa24a97a7d966dfe5e2174b3f9ece7b925348fa10df187569436657ae02e605bb747d5c1b4c9661e6dd7ed71a9f70c74e08ef8933f2c8493e40ca90beccf957cf83bf67dcfcfa496d7ef707ab699c3a338cdbed726b70f7a231b803345ee9ede111d446d4272453f37dfde74b62a8e3e6f80cfdfae29f42c73f768ec9b9dc8755fa6ce55bf3bd9410a2156a5333c4737e66a9237c93938915fd2c7c8e18cb2a27a174e201b0b8d820d53ab7692efc8071d8e0c82454c4cdc7766ecb29b66efc6fe7697dfd2593eb7e2b86f4407f1ada25fa4ca2984a55d3a74fea7b676e20bb16999474dc1a6bb104421be8dcac37bb9d4cad4108280f1cbcf37ee60642ff950f986c4cfce7ffd38d2fbad80a7db85bedd08a78987ca3d9c975932adbd1ce14a773c309e7b8852ef73234cb202d052b8c174edb4f3b4ece9e0ac1020775ea64b79852e66d32fa44bdde8c1b482a706a03aa43c6f1de834a6da8c8999e9485ef1342b1389d9e40587270ecc31f894bbafa665fbdc9f95ba59541c6eab29c713998527712b0e349a842ca3aa24c614b5ac077c9b825e075bbc3dbcabcc3e9d301920a46883608af4dcf314c75cfdc0024760b27cdb9b3ae81e3ba7f5dc0ca172f09638d4b9d46dccc5e7e0b4cfbcc4d30ff560bce210d33ef28a246dfb83288d072466104a50f75e2ae9bfbe0e3a773b044eb033bf426bd6f01a61a43e14fc7ab237e6940ae5c07e0389f60f370e3ca5ddb3727aa2dfa0bf27e66f147bb5bb60228f8360ee220befc9f2cfc793a656e1af14209251ce84ddcf7fe857dcbf73076853c2f82e5e9799f6a9d78b13274ab45dbf88f93f61a04cc0295ee5b097a0606311ae6e5857e7d02c396cc03213e907bccf14fd61fe8526faa7b555b26b6e02474733f1e79f9bf1438318aaf891f838675d23620a2f7ebaf07fc6ac4dbc3de20c3abe925728bf22b4ce9b5f6c7c901bfaacbf32bedf0a79ee6ab8fd3957e7733dfb1ddc5f03180df247c79f0ad3622b136ecb5c27f738cbf48c81d9bca09554f434383e525e5f343584e99d590fea4623e0c4d17a8231bac1a584b783b8ffb3c82868d6f483ff516bc8e67575b335cedd63b42d6481b57f8c0274ba5b7210b5f73d551eff26ec55aa02d8d0ccdb77161b58959e57cc4e5bcbda136bb8c02680bb2544247a131abb9e3b6915ad477b88cc3ebea6fe5d48bde1d9032bb1b04fde78cd0181fe5d7fdd6ddf47f118bedf91e26cab1209858788f3a8cfb76b56057f95cd49f6be224c8c08dab87fc9d6138354d04c5468f0c10eaca63ca88ba0f14d250f7ce0e4076d90d4bb51f25af0a46db0f67abc8ce172d7f50ed0163472f29c353d3661db898e1f0c66e52db0874f187f57cc4eb2c53a7a1c9eef4e503e5168fa7a7bb5f83941303767c3b5fb41afec4e176f5859d7144a948a69dc3de2a8830193c09ea208466b222ed0c48923ac8b005442afb395ece0d506ccfffd52ec8df1d81c544e2c62f2c0bbe9231e690fdb657fe300b82de1843b885becd1a1a8e93d55c3ed55b98aa504d8adf98135223c44433a587caf9d52baaa18ef745f24e061e886baa176cc43bc23f46312c9bc103de0a8fa919767a6c15abeddf330a7b44da4f6951a50797b1358daadb87f379420ac4c45bea3fbd663b799454263e7c60f43d4df3765395723506a6e769fc530d864e2f4890776e63b7280786e5f9ea03b5b2b39c260f1ce1892620998132ed70b8fe467926b75e258414f9fecacf384c0d7d6c735b9023e179c561064feadafed778f5eebcb768100072712c54adc2f959866e68a6860938e6aed94956dea74e5d13a95fb4e356e37abb15f6d289a38a375e1ae831921cf307a5f47268ca28355b770d97491dd99fe44235e535bb9c653c629d64565a1c970dd20278062a24ed6ed5c66cab5455594d9f7ddc562ceba65cfde5ebc4854c40a11ca84562f3cb7d247b9a385b4f1209985f90996b16480d56d92ffb244595fc75c6fbc4c5f350f08922f6dbe71bd24c17e22d05f1d05a7ea29a67fda95d29f24114ec2d74771f9768192642740a8a30098a0ce18f5cc8efd867b3f93621d0f85402e75a055414b07292450af137a4e05cc7558c5ad6072f8aa85ea42e3119e6d4163d28f1295564e1e7071f0286dd44e58953e837833b6bf8db11fde879e29591fd79796f36af78c4d043018f573ffbd8e536958c97eb6e2434caad98874ba825bf7e8d570f060b9046cada30912cdd2ad8ba176c5f72db84ef044bcee12d2867d16fe736d57185f46647ee1df389e66392f8f3a37d4aab207bb80e4b73fd1ff9eb5c1b2b208235c36b572b8faa9a1ae340ff36efb20e767c92e79e345d2e62568d59c03762cac1cff29ede26b4f067e81e7f23acab35913b9831fb66641c01efa05dc984ef8c0fb2c6dbcfed3c883193a998f7f24a67c758d1369d0b76bbf4d39d6897b7fbc1a32db6fce90396f61745242939e358edecfe5ad57e85106338c1303c8e67e5f8bb5894b193e632dacb8099310c71141f991c6095fca72d72d7b97789fbf84c4bdd31afcc45fa3f4e5362620f4bd4a230d38164ba37df00cb136bd377fee10251c7c9019e01957e9b68478e57f0c6809df9a9ad40328a65778185727a17bbc3f200854d58cbb498c6a0e503e2dfce53a554656a2cecf55df19f52a3a7faf155a0e61801a1b4fac2b79ce6b728f664ffbfdbcef35b6e4df787bff970c025a821d3d7d9f67bbbdf05baf7265ffd7e6e2db99096d0bbc5a50dc6cc32d9403e8862486c4f4541cdfb08ea9f38f9fb80ec1894f13b65a20bd9fd74f79e98016b5e5cd6eae573088136564529d89e419be236fb51ee14f617be8e2286cc57b5b1ca2ab9b8d13f945875adc893356814318d99817d6891a467eabf62c2f81f5399e890bcdd39753f62e21e72b35514706b5709ff0023e35a51cb521b0c8c0afde27475f8475f0ebcc89cfedfac65a8019be597b1655b79aa64fd1b38ff27bfbfad4f2c91bfec2ccd7d8c6b01b13a8366e9d2db5f3b329898e50aabffee8b5bb36a9e733e7716cd5c2a27cbd8090191a4cd692fbfae4b72f4f49eebc41a725446c1fee436a84bc77724704eb1f3ea261f27b50dd728af149b558ba28e94a2f11afc5aa5b08748882089d978a6f593b7313f7b40289567bbef5e16253b21e34857dbd2c472222c4c86e0f70363f26f432f4385aa596f7c570ce1d144ceb6ce05b07caf8df6785538a0af87133373d1e4541889e5466f06e38f7f642e3fd8695cc1745016c53bba622d1e5ea4ef0bde1b9a446e2cff4f2efcd2b6caa633a16a44103304f6aff69e840a6fdc86bb92b1990dc339436efd80ca7c4997b4298cce5a3f794edd0835f5a905bafb663d562ccf1d8e6c6db363c7017cc3a6d2bbd317246e1787c542b25f10ac771e63ff895c74d434b14bc54aa25975727010bf1834cf50d43d266ebfe44f14a6d961d1ec1b63bb4e2b1aabdc9727c4995730c1b2b21ed40bd16a49296db3bbb90c062d9c411c9686539e500754d56cdc6ef86672fddaa7ed860f5f3618d6275b25010a3015c8377cf3f4ccda262331cb7219897a4039b7bd6510731dfe1651fb32b22b261f32e07089ba9233e697b99c973e06711b64a5649a7b08986e4aab5cf63baa780895cd1bd2fa0d3a49de8ef2c6130f4bde704445f6b7c002170856b7df257ed23ed1b8704c9305a5a9388d27d2ebf5d5fabaaaaeb379c7bfde0954dbf2bd650acc3f2719bc9bcf3d19f760c2e51461a9b602bd32f7059e56064b680379be0f97471430d4ef47ce39c2639128f85b2fac75476f26f9ca0f465c58f9d98f5275d2dfab12548c469c8c3ed038cb07ff876407a1daa956f964f74cf8826d598504d7176d1b15d6fa20cbc179377b11c506587c0577571ac7f263c4aa671a8e15bd45fb02d2c33ef752132d73957679d352237607b5b341f66d138e41fb2ce4fea72916b77ec1b69bb5b0a60c2694a8249910eba5efc202b80717885a5073fe43bc6d6db28d8c266d24331b2e8e9cbfcf1a1df31555dbc8608b70a81c2ef891c523e3ad4d5bf0d846b246effddff2ebd2c92e94a5b088aba97fe7dd3b22c525d20df467b74785d949e2f762e55dce1c3a62bd0d3266e76aacbe82d2df859433b63b8453a444b4373e3afabd43979718e63ff96ba49357a3d8f35afc541465a6fad82bab3c29110df61db7c1659ff6076930d289c1541baebff5f50a48b7072772486cfeb1e99efc03254b462c36c377807bf264a8c7c6c07e1ec4432f3a8bb974165d1eb7642eeaa4eee8599e1dacde66fc4c1c69b4b8869f158e45b7ab3a0d3daca9de48f072f0b8ee58bab7d446aa911256a7626323ca4ec959c6ebb15b2fb8c5ec60df45394452f2aa4fda0cda315f172f616b86b7a37f73ee0444b6745a93b5d01c2e21c4d9dd149d0f5f444c7012919db1c2c636034010b4f37bbcc8c5c86ecacf32ec2a78cde78841fc6c09488ca88645c1f74bd9c025e893294977d101575d59e81d89b3c560383fb06d9ae4b01461691bfcd3c302a4dcea14f10da07b001d90592b75318fb532c837bc179fd7049e8fe77d75acff0b23fd6da7a7b398f8ba8c0913305a71c4f56cea10469852ada199e83d34e6f5274634366fea12703e670871547656cf9cb5e1060ef456ecfe27646a28d980b048691dfae0873e3683408e18344cf7bc003a5f96c3323d8bdf4c6427dd40b772c8b01970746c911a164622919b52f86085a4e765cbe264407e07b461d447ed4cc92f9531f09e7546784a7a73ba8ec9c05d9a75b5d76f6fc3ede3a74d2f44b02e22068643751c325a14e5c224329e4698397e81727d2c743f7adefe5f186bfc82a0725b66b0b189e274901394091e0a4b51ab662482ec6da90eb5ae38f2de4717cd2cc11dca7939de96bc0cb17be20bd75d67a790084679eec0e704b9cdf9104d1272c9ffedb8bba4bed91a99c48746cefcaf803cb6f31c0912577e783b36d0f9f0f3cdb8fcbc5e89a1bd3bac9311810363822432e72d19c87dbb18cd4af4996b41ee9bf71f251b7d3801a6115640ca9d314ed54b5354c0b3398e1228fdbdb32a0a3723920cb6461c7c9d00665a65fb3edd75f8dc6ee7eee792797b837688709b1678d14fde0b471a14f789584c82a074a7d19fc5ee2160ad28a7571bc8b7da33ea08faeb0ffbb05c139904beb6b30fd02725ce357328a71b7d14bb822a005fdacb40e691fd2315facc16cd424b423124b2c73dd2f986242ed046143303e1d08ce9ffa8d926f0c06df88c90b8e2f6600ecb56d836b0b555e249c317db23c507818e9cde7aeb6b96a1ff05575f126bfd0fb5031daba59b82476e6a9ac8f37ac4188fbd908deac049c663a21ffccdc41102ba074a835de954ef7fbc8c3385acd3fb1c9d224f842fdf756ba26a4f185bed7904714aee1711ab967617b496ca26be9561ee52bbb74daaebaf2044283c42bb0d1039aa4a51e5ee6111af4a4b98f9ff9aa8795641f3674d6f6928775072e3293eb1f73526ece84aa9a5d51fc68155adc83a9e0a3ab22f2bb7bd12abb19e1bd08e1f964aac6f62bce5683c60d169d2ea006ce449909fe2e60155b662903a6c41341f070f643290a2568441718f94ff745c6249d46108b139fe2ef83389c7dbe64c6b4086f52b737d43cf6f21efd92265b84e9f9fe6f96ac90188c65fd221f2294412a49993ac1cf9ff9985dbb3ae5d44476bbc5ac63c933b227cf64fb14e365827447cc641485a0ab96947062dc39c21c2fee642cf9f5168c418538ded7391723f866fb151644ba18ee2afddb448d21dc6a12f5e7d4817350f7923ab4d72448a28ba70fa52cf0e83235eb6d410f40b8f79201bbd942f496706916df2cf542c5f4d2d84e6d16b591214f333186d205db71b043c07a7a23f41ffe843b15ce2c4ec0c2c81bbaaea01340da070620520a604946fa5e9bb91614f536ccf399eb4e0e8b8f21049ae55f7ffbc48d99ff933550fc21c30789985d016c599fce6ad4763b8492585472b7771ec3d677aa6c4e4ef3fa5d64e40fc80f30856d179b534914ead7b4379454b5571f7a703b75f0e43f7dcd138c2e2a953b8d59ae038efeb8d5a1c7175f52490a977a9bf87b255c3074438d22a8b4ddfec9de4d78126c9a233b4ac227f949d0ffd65c7a08ba028e7bec2def13b4353fcb64115c63fbb72e2fd49ed68039f61a5a220ebb3a56bcc0fda9fbedb76f28ccdd8b508491a2011a9b6fac589a74b5837b6cab4cec4f11adff960e1c8d3eae8da6bc9a86b6552231db273603b302582d6cbbbcfc6985bfcee926efe0dcf22931ca9d7dad2ac9999493004064c080fa8ca20d22912b58ccdfeab420c22766e081042642fe9d26165a20dddfb253788a326e8bf30d6a697bc62b6ce06266cfdc504f19687236315a65951f9597e155f08d110a20ace29e24027153a207dd09a9b76c2b2bbdb48fef2f51c364593b0fdf519e729f1e57b0f12fef67f053310871e6eccdeaeef4f8b944a27049df6c24f686e9228ff7f597e9d7497606fc088b5bb8ad3ae74e79dee4dee691198b0e6c731b61047cdc2da6236eba874960d79d2bf7981fd42929ae8df8d0b1ee9626c8e6b91062c14d4e8c5255bc95fa84fdcf0bd250c1c1ba861f3dd500fd676162fedbb5ba6b4308efaa906426a3a79004fd15e19083b1f43b780bb611b27ad6c34eca479d237a39d4164dac459cd381f68e0e23cd434e07a433485781013bfc6a7df3071690cc6c8375050d3feced1882bd9bae1bfec9bb7a878b36c0a17b616db46af01ee50337675b6eed790994aef7f3a87de25105c28d5467db5a0da7938c21d2e856c723bdec7c7b9375f5b8f793e04a714cd1efe0dbc688fd8a65d2793727b8029e5f08acba780f7422cf750c2f3f3441f6ed8e20fe209006474495c40edd8063bd59eb6fda36db2ef2e095d9115492dcc288cbaadd3c35bc66401ff5f396e258b2689683d58cbc6cbe48535b40116c1b9d6afb3db3fbb2f05f8044b642c368c17876bb5fe1ff14295a7cceb842ed3dc42cd8cb1875c8bd379ca2f9e2740eeaf503f895a8bf93ee5a349246d601ec180095e727ce7c5286c5d56d2ab0876c06f8a441332f33aaa938b86aa7ecd6ffab627eb737d42461a611eb4b0a1eb7c905dd78fcfafc02f4d90092d6682944754b1d8e0b99989a8894a92bcef372df9ace726d8f96aea500dc0adcae9e0ebff2ee29ec6464e163df4840371c0efafcfb7e4a52631ce8c25ca122bd516f446430ba572e4b9c5d18e7220bb7916f1c9bd6580b2cfcb21bba62d72e67d3babc040bf5c91e7afc1c03722b0d00e4c77015562972c896c1d5069aa38a0669c3bf76d6345ba5865509984136b7a206be1fa11d4d4c627f408a91b01a6ce0ca6f5d0d6d8fce40287018a1b32958ca48807a04b0a69972adf0a659f922aceaf174cec9abb49a2d11acc40f91280649910a55c7bf713fae5310440c753e636c2a67e0d042299aea4afc43c865512e1542be31835a99733a723f7dffc1cb453c9956a36fd3b831fe0c548b6dc7863f3e5c3980125feca7d583114ff04d64d5eff3e04f3588f98b9cf37b2e94c88cbd96d0f98c182f04c311226794d278ebbaca00552473a333cf7b37dc2b5f4c60132161e7e964d64893e6d768d2567b2a0c88918faf125fe99b454b04bf702e771ffb5e2f6c7a43418da3f517f79809a5ab5356571573f52723a06f41b1e3914bb2489f879d774703029eba6e730828c6e70e145b255abc4612eb38315ce8151a98e7176f94ab903915a62b24354610d6b7bfe03e2a57db4dd6269651867a6f298d283dda750c5eb9079267d433ad83e8cef08cab4c9b3dfd171ecd91493e7878c9ea4e9ed1e6b59d91d77bd375259d5aeea56ef21f7a575c5be3b3971bb481b13ad4ae72dda8ad0b5726cd61684b87f0d54a6ea22f470a4d238b4b4155ba32b5f535aee6e7b8ab8d2ccf697264c4ffd0167c0769ad8f164ffc218245b0f3ede143899c3503ad16caf18790bcd32540897d9e531b423d0b6cf37cd9108f99c4a70941cbf1bc6445a9a4172975a316f029b28a36ac50b3d0516e91b3e5a747ebcaa0ea1466d7202a862ab4706e3bb2a731368bad00385af80dab4171de1b3fd2f22bfd8e2532a0011fc19839164f0f085ae9afb9f44f14a73b89c2ee443fd4da62591ca969b84710c76f5de0bc80fc6281906e38015a2e12ab039d6aada33b8d472abad3ed16cec9d9f2c3bb9d1e758ffb593b5bbf832bfc65e69556e48edd92e7c5d5b49f0aa8c786cd25d08cbe0eca325179606bac6db52cda933869c3580d1bff294d5d6a40f175bfd4ff9f9d1a3f605c0c1d9a2f6d42e677d26b08f4016640682a454d3a0d9d9486a4160832a4db3e4a97bfc65a6ae6172bcc3a5f80ba3a6c6056ea38f674bc3c7b98f2a5cb84dfdd300d79d1a27c7010a459208c942bbe42473c53e0175f8df23fccca334a3673e8427cad23b4f4fdca79fe26971da18e4b10af59f85ec59ed810e4bc739ac1f386aa6ce75a4ca74239f4ee4702a636b0af0faec26c2eb03410ce80d94a0ac598ff5b18d7f90d33346e7c926e418940937e2e55b7489f218d9d96f2e6798e407d3aaec9070c7ecfd66ee30514fa7044b3c66b4c75641da60e2656ca6a7c6f61f569294b9d59c51d09439a92daf1d93430b1471bd75f2ab46b7cdfa9e59e02fbdf6b221ac06fe7d3b47d58e4e4eb1e4c822ce8a8c0cebe88b911dfa2656015da719c39266b544c9803f08d9edd246c35b8395542a5ecb69ae8e6780e74043318a42430f858f0bbfcb2ea53cf2c95c675111de83ee7c65035ae040418521972b64a8b2db20637ec946ec780db91a7f3df89321125ad86a27c34ffdcc264869a0ce8ffeb55235f1c9975e2784fe4b1bc1d2c9387dc0066beea02338b52db6cc4118ba1396254f000704a3df12a0ba007bc4569c6db2396a3b9db0998b67cbc111967b3141f370879e20307e07195319c7924151e97a7880dbf509e51c0c103396094c8732412b0bf5893748132178ff8ffb786f2c0c27ffd9e5aaa3cceafc4867efba44c60650f6ea189f270175a28f908d8d8fa3da9854f2aa92ba7462ff07e3cd8855099115a41a1766000a038210e88c06a753afff576c1026987432d675ab39d807bda6c2c5ac309cf439128d1323c7a229aa0b445956ca0df9ac7c7c18ec9231a2395083f8dcaaaccfd49da88813840934d51e2c8ddd23665b23df69a4a5e6f603b711d06fa6d7e5966c9d3a84dd1c8a988db57c54a24fea7a44bd3d8018052af0529617a270951d08474ff253e8c9a716fd202d947ddceabc7d94355d1b86530011767b0ea7aae41c4f63d45419917d3e08ec7444a4005f27f4e27a241bee9af57c5007598d09b420ebee048827f74438c39bb64784dc17390925221dfa6908209d97d4d4bb31ed3ee4285b5023f6998034b31760ca57149598903e0a77c4472ac69448aba1badb9de324f48c7012959e2f013877ac6bce99e6ac131d38e2e021cb0ad0ef8edcf1a2c5ee3b5339054e3d881a5092f4a04606041a20000ab1fccf5d58a9219134c0d62155c4a3189af90f872dd35a5ccbeae20583914aea98d40e94dbb199b5d3470f8e82871e869d2b4ef1fcc015d996a3aad2e86d865585c4e4e01ba460f87546aa1b5e6884be2cc2154be7fb09cfa7d0ebcec27ee1209be1bd674147739528bf53c9dd37b608f77bf49b2f0aa58e291428d25b4997d782989d1aeb02076d64bbf163178c84132d5030641a55508407d2f0df71076cc62dfc81f45fc8f646567c4b6bac2c85ed3929888516e9560eabe4217a87cce72b14e9b10427964dd5c13d9037d2648e8fd516ee0f0a89674d70cc5551c79130bc65cafb25a80d66b38d7ae39ae7a6f9ab01f365cff85f7e652f6135de94add070dce844a738bf2f3a33ee7474be467dbc2b3fb792246653e0ac629a1dfebebf26159b0e4d33136909ba9e943426820354b727881682eb15fe2e0dc6745a24aad661398c57f5de9dc299fd94561e05d6d5e800fead3213f2dcd6fe1185796457a41fc9a9119b7f7e13b74d9041ee0c9c6787e02de8281f8a6711e488590acbb65fa963e66b0183894d8c2bc7f79ed2ab70b4a7e206d355b99626a5f9a82676099fdf4ebc3a5b7d1f32ee0338b2b33437a7d2e21e2e99934f917db2fb596a1b8719f067e3d0d45459b32ae33120595d0cc157128fd0cefb70eb73ed3f46aaa95f728f8305852821b46008cec00a73c5019d9ecbfcfe9398f7208aa1ca69416af5516b8e938dad3a2990e6e34bebd090f989804fb92e73700cc51b9ac32121d9cef2dd10cf9318772651c5fc1b14a85748536dbe2c2460bed7ac61e05ddcce166a823bbb92906132c30effb32bcb02469c00631852be2314e5a5335fc33eadef16d8eeab685ba8c61c3c55acde20e4f642e147b0674ae00f4ac452e9dcc6ea3e4aea7b6fdc5edd31eaf0a1f25900e188bdef63519f0ae1af5574164409767cc6bea0c9f45969a930b06733e59af6212611b40a3ddc9d46c2490345f01db381e25823ae9edaf21ce7e805d9549dac622c137ee29db5d3ca272c1e4c048037b9da9ee53a39282181a16c45b6d7425eb85992a367d80b2c8e49fdb7aff2c49846add981e7a3ee58beac30065672bc8e10faf67724807c9109b8b6bc463a4673d71428dd3f62b746bbf21165f83efa71f15d9596ac085a151c2b13505f4ac52eeb7f5cf07059c3fdf03486a8e347b8c0fd1344bf21f290443c2693600bf41ade9f8b14dc3644176ffc55f9b7cf3f8d509379986b2650089295f332bf25beba5600cf8d44d5443da230334d13ce3f47df77dab345b4a8e1cde9406667baf8b4dd8ec840a5d0a174b9bf9298e6a6d1d23d6ef1011d3cb45a0d456b7c7973d90998bf8cfdd0b435d128b59dac1c5ea6a89466c66fce431cb3f7603f4b35082824a31d08e2e8bc1fa9ba9ab64ae24026c496e82fd6d93723770d9956c6b8a231b7633cb76e97b05a8bd045ff6d89c06785c048d3e88b264fe0fd75f2febddc649fd048fec073ab55f99aab2f9261f6b228146fc00fd783b219e629fe8708d56d5c6c1ab62e2586aef3892c7058994d1534668e846f3c9f79ebabd67cc66e145f232a4a1f545e38c6207723df0890cddee4d9046f2976faa047d37b73b3278d0dd0390b6e6f0080525c835a9607f3a1e4fe545cc68c2ddd78a6754c295a5976c3279e0256c18f0daf1de906382a900bd202f684a0ed051168aa0ca04b89583c8378b6f07732bc983d8b1d12b250a0d024b2225b2da46b0a058bc8ef33dcf935613851ce18c4d79e7f54d2e1b3a95013485b51d6953ed7d926e01e04dc74d601b2acbf137889c19f2af744d23fc331ae435783c9ace3c6237d188cb449b2be91833ac68da0d44544bd45b0d4e46eba2da0b2371c430cecdb8b66212911215c10f22a4c5a5f088b3b237588369d10cc5e9c877c9fa97431c7713fb6f3acf93e5259f56b987ac568d23773602010f9317984f6da05ab9610c03d4d01f52615e08e08f321028ff112cfdfd1afb58b6ba5b2233fe5864e4c1d234b978b92f4765fde7b5ed73165cbb609b816da0b4d64623be26a7452245796c14be65ec440498215da2e27deddc77c38790f3b4b9c58c5a72e33d204f88b7bf786258768b2017cf604c8e104e740842fad245961357c22450dd5f02a60273e89ddf8b18142ec1cc16265477644db91c296cb63ef57c1222273bfbcffa54bf164119bdfd888d871bd8ddfcd376685e0656055d29d72456bfdbe5bfa9d7eb29f157def4a129828edf3bf6f78f6ab8cd55eff1bad668040059e4cdd919094be1234afb868a4ee6e2d221209752b5b3e71e9a20fe29de777a4c55a459350caab70ecf2da4a9f1c6902ee200f87a15a075bfb2f3ab3f26ff6746131d59856fea050618da17782dcbc2d34fecc88791c837e380787043d4794d9c4ffff88008a01e001de9fa11469979f2f3c0abdbe3af3a19161db6a7342858618e8ffd8e4b4516be495ecb3c29526917ad30b5dfae91107ad49ad01ce72fd30ccfc829381f32b89428ebdf1ecca3b35266fc98af07305277232523c804cc65a911f5e87c9ff64861958b47802bf84a5ac71835ec79121c4837ab9402f421ab66efafc2852f586472cdfd04a06e5b34899f2f09c14afa93c454e44b29172a1fc2faf05fbc88945d41e1c9218251c9aa223bb2951f397d129bab9523cd87a8f1d29fb3f2b95deb606527a194890d72d02a1c873c879aac505fe4e67edc5975f37c462ce6a753b711948c030cba6c7b9f7db53111ae6a431f35b4851c6f7a7d0a4f0fc5f1e1c80cd3c12494195eae55ad5dfa684d7736b600cedd626723cf2c2684bc7313b56962fabb64aa5e15ef26fddf1e9f76e63376b9579c508acc8b48bfae33b8b17b1afb219770fb
private def certificateExceptions : Finset ℕ := {7655, 8255, 9887, 9935, 9959, 12023, 12263, 12695, 12719, 13295, 14567, 15455, 16199, 18191, 18647, 18719, 18839, 19031, 19463, 19655, 19679, 19871, 20063, 20903, 20951, 21479, 21599, 21695, 22151, 22607, 22727, 23231}
private def certificateWitnesses : List (ℕ × ℕ) := [
  (1, 0), (5, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (5, 0), (11, 0), (5, 0),
  (7, 0), (1, 0), (1, 0), (1, 0), (13, 0), (1, 0), (1, 0), (1, 0), (5, 0), (1, 0),
  (13, 0), (7, 0), (1, 0), (0, 5), (5, 0), (7, 0), (13, 0), (7, 0), (1, 0), (5, 0),
  (7, 0), (1, 0), (1, 0), (7, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (13, 0),
  (1, 0), (19, 0), (1, 0), (1, 0), (17, 0), (5, 0), (0, 7), (1, 0), (0, 5), (7, 0),
  (1, 0), (1, 0), (1, 0), (1, 0), (7, 0), (1, 0), (7, 0), (5, 0), (5, 0), (1, 0),
  (1, 0), (7, 0), (1, 0), (5, 0), (5, 0), (5, 0), (1, 0), (1, 0), (1, 0), (13, 0),
  (1, 0), (1, 0), (1, 0), (0, 5), (7, 0), (1, 0), (1, 0), (11, 0), (7, 0), (13, 0),
  (1, 0), (1, 0), (1, 0), (5, 0), (1, 0), (5, 0), (1, 0), (1, 0), (1, 0), (1, 0),
  (1, 0), (1, 0), (1, 0), (13, 0), (1, 0), (0, 7), (7, 0), (7, 0), (0, 5), (7, 0),
  (5, 0), (1, 0), (17, 0), (1, 0), (1, 0), (11, 0), (1, 0), (7, 0), (19, 0), (7, 0),
  (1, 0), (7, 0), (7, 0), (1, 0), (1, 0), (0, 11), (17, 0), (1, 0), (1, 0), (7, 0),
  (1, 0), (7, 0), (1, 0), (0, 5), (5, 0), (13, 0), (1, 0), (5, 0), (5, 0), (5, 0),
  (19, 0), (1, 0), (11, 0), (1, 0), (11, 0), (5, 0), (11, 0), (1, 0), (1, 0), (1, 0),
  (5, 0), (11, 0), (1, 0), (1, 0), (0, 7), (1, 0), (5, 0), (1, 0), (0, 5), (1, 0),
  (5, 0), (1, 0), (5, 0), (11, 0), (1, 0), (1, 0), (1, 0), (5, 0), (1, 0), (5, 0),
  (1, 0), (0, 13), (5, 0), (1, 0), (1, 0), (1, 0), (5, 0), (1, 0), (1, 0), (7, 0),
  (7, 0), (1, 0), (1, 0), (0, 5), (17, 0), (7, 0), (1, 0), (1, 0), (11, 0), (11, 0),
  (1, 0), (1, 0), (1, 0), (5, 0), (1, 0), (1, 0), (5, 0), (1, 0), (1, 0), (1, 0),
  (5, 0), (1, 0), (1, 0), (0, 7), (1, 0), (1, 0), (5, 0), (7, 0), (0, 5), (5, 0),
  (1, 0), (1, 0), (1, 0), (1, 0), (5, 0), (5, 0), (11, 0), (1, 0), (1, 0), (1, 0),
  (1, 0), (1, 0), (7, 0), (1, 0), (1, 0), (1, 0), (5, 0), (1, 0), (1, 0), (1, 0),
  (1, 0), (1, 0), (1, 0), (0, 5), (1, 0), (1, 0), (5, 0), (5, 0), (1, 0), (11, 0),
  (5, 0), (1, 0), (1, 0), (1, 0), (1, 0), (7, 0), (0, 11), (1, 0), (1, 0), (1, 0),
  (7, 0), (1, 0), (0, 7), (1, 0), (13, 0), (5, 0), (5, 0), (7, 0), (0, 5), (1, 0),
  (1, 0), (1, 0), (5, 0), (1, 0), (7, 0), (5, 0), (1, 0), (7, 0), (1, 0), (7, 0),
  (1, 0), (17, 0), (1, 0), (7, 0), (7, 0), (1, 0), (7, 0), (5, 0), (1, 0), (1, 0),
  (7, 0), (1, 0), (1, 0), (0, 5), (1, 0), (1, 0), (0, 17), (5, 0), (1, 0), (7, 0),
  (1, 0), (7, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (5, 0), (1, 0), (11, 0),
  (5, 0), (0, 7), (1, 0), (1, 0), (5, 0), (1, 0), (7, 0), (5, 0), (0, 5), (17, 0),
  (1, 0), (1, 0), (5, 0), (1, 0), (11, 0), (1, 0), (5, 0), (1, 0), (1, 0), (5, 0),
  (1, 0), (1, 0), (1, 0), (5, 0), (7, 0), (1, 0), (5, 0), (5, 0), (0, 0), (1, 0),
  (1, 0), (11, 0), (5, 0), (0, 5), (1, 0), (1, 0), (7, 0), (17, 0), (5, 0), (1, 0),
  (0, 13), (1, 0), (1, 0), (5, 0), (1, 0), (5, 0), (5, 0), (1, 0), (5, 0), (11, 0),
  (0, 7), (11, 0), (1, 0), (0, 0), (1, 0), (0, 19), (5, 0), (7, 0), (0, 5), (5, 0),
  (7, 0), (5, 0), (5, 0), (1, 0), (1, 0), (5, 0), (1, 0), (0, 11), (5, 0), (1, 0),
  (1, 0), (1, 0), (1, 0), (17, 0), (5, 0), (1, 0), (1, 0), (1, 0), (1, 0), (11, 0),
  (5, 0), (5, 0), (1, 0), (0, 5), (5, 0), (1, 0), (1, 0), (1, 0), (11, 0), (5, 0),
  (1, 0), (1, 0), (5, 0), (7, 0), (1, 0), (5, 0), (5, 0), (11, 0), (1, 0), (0, 7),
  (11, 0), (1, 0), (5, 0), (1, 0), (1, 0), (1, 0), (7, 0), (1, 0), (0, 5), (7, 0),
  (1, 0), (1, 0), (1, 0), (5, 0), (5, 0), (1, 0), (1, 0), (13, 0), (7, 0), (7, 0),
  (11, 0), (0, 0), (5, 0), (0, 0), (0, 0), (5, 0), (1, 0), (1, 0), (7, 0), (1, 0),
  (1, 0), (11, 0), (1, 0), (0, 5), (1, 0), (1, 0), (7, 0), (1, 0), (1, 0), (7, 0),
  (5, 0), (1, 0), (1, 0), (1, 0), (5, 0), (1, 0), (1, 0), (1, 0), (0, 7), (1, 0),
  (11, 0), (1, 0), (1, 0), (5, 0), (7, 0), (1, 0), (5, 0), (5, 0), (0, 5), (5, 0),
  (1, 0), (7, 0), (1, 0), (1, 0), (7, 0), (5, 0), (1, 0), (5, 0), (1, 0), (1, 0),
  (1, 0), (1, 0), (1, 0), (1, 0), (5, 0), (1, 0), (1, 0), (1, 0), (5, 0), (1, 0),
  (5, 0), (1, 0), (11, 0), (0, 5), (1, 0), (5, 0), (1, 0), (7, 0), (0, 11), (1, 0),
  (7, 0), (1, 0), (7, 0), (1, 0), (5, 0), (1, 0), (11, 0), (0, 7), (1, 0), (1, 0),
  (1, 0), (5, 0), (1, 0), (11, 0), (1, 0), (5, 0), (1, 0), (1, 0), (0, 5), (0, 13),
  (0, 0), (1, 0), (5, 0), (1, 0), (11, 0), (13, 0), (0, 23), (1, 0), (5, 0), (7, 0),
  (0, 0), (5, 0), (7, 0), (1, 0), (11, 0), (1, 0), (11, 0), (5, 0), (1, 0), (7, 0),
  (5, 0), (1, 0), (7, 0), (0, 5), (1, 0), (7, 0), (11, 0), (1, 0), (0, 0), (0, 0),
  (5, 0), (7, 0), (5, 0), (1, 0), (1, 0), (1, 0), (0, 7), (11, 0), (5, 0), (1, 0),
  (7, 0), (1, 0), (1, 0), (11, 0), (5, 0), (1, 0), (1, 0), (5, 0), (0, 5), (13, 0),
  (5, 0), (5, 0), (11, 0), (0, 0), (1, 0), (5, 0), (5, 0), (1, 0), (1, 0), (1, 0),
  (11, 0), (11, 0), (11, 0), (7, 0), (1, 0), (0, 17), (1, 0), (1, 0), (5, 0), (5, 0),
  (7, 0), (1, 0), (1, 0), (0, 5), (1, 0), (1, 0), (5, 0), (1, 0), (5, 0), (13, 0),
  (5, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 7), (1, 0), (5, 0), (5, 0), (5, 0),
  (11, 0), (1, 0), (1, 0), (1, 0), (1, 0), (5, 0), (7, 0), (1, 0), (0, 5), (0, 11),
  (1, 0), (7, 0), (1, 0), (7, 0), (5, 0), (5, 0), (0, 0), (1, 0), (5, 0), (1, 0),
  (1, 0), (1, 0), (1, 0), (1, 0), (5, 0), (11, 0), (1, 0), (13, 0), (1, 0), (1, 0),
  (1, 0), (1, 0), (5, 0), (0, 5), (1, 0), (1, 0), (1, 0), (7, 0), (1, 0), (1, 0),
  (5, 0), (7, 0), (5, 0), (1, 0), (0, 7), (1, 0), (13, 0), (5, 0), (7, 0), (1, 0),
  (11, 0), (1, 0), (5, 0), (0, 0), (5, 0), (11, 0), (1, 0), (7, 0), (0, 5), (1, 0),
  (7, 0), (1, 0), (1, 0), (5, 0), (1, 0), (1, 0), (5, 0), (1, 0), (7, 0), (1, 0),
  (1, 0), (5, 0), (7, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 13), (7, 0),
  (5, 0), (1, 0), (1, 0), (0, 5), (0, 0), (5, 0), (7, 0), (1, 0), (7, 0), (7, 0),
  (1, 0), (5, 0), (1, 0), (0, 7), (1, 0), (1, 0), (5, 0), (5, 0), (1, 0), (1, 0),
  (1, 0), (5, 0), (1, 0), (5, 0), (1, 0), (1, 0), (5, 0), (7, 0), (0, 5), (1, 0),
  (5, 0), (5, 0), (5, 0), (1, 0), (5, 0), (5, 0), (0, 19), (1, 0), (1, 0), (7, 0),
  (5, 0), (1, 0), (7, 0), (1, 0), (5, 0), (1, 0), (1, 0), (11, 0), (1, 0), (1, 0),
  (0, 11), (1, 0), (1, 0), (0, 5), (1, 0), (1, 0), (5, 0), (1, 0), (1, 0), (1, 0),
  (1, 0), (1, 0), (0, 7), (7, 0), (1, 0), (1, 0), (1, 0), (11, 0), (1, 0), (1, 0),
  (1, 0), (1, 0), (11, 0), (7, 0), (5, 0), (1, 0), (1, 0), (7, 0), (0, 5), (1, 0),
  (7, 0), (11, 0), (1, 0), (13, 0), (1, 0), (1, 0), (1, 0), (0, 0), (1, 0), (11, 0),
  (5, 0), (1, 0), (1, 0), (7, 0), (7, 0), (7, 0), (5, 0), (1, 0), (1, 0), (5, 0),
  (7, 0), (7, 0), (5, 0), (0, 5), (5, 0), (5, 0), (0, 0), (1, 0), (1, 0), (0, 0),
  (7, 0), (0, 7), (1, 0), (7, 0), (0, 0), (1, 0), (7, 0), (1, 0), (11, 0), (5, 0),
  (1, 0), (1, 0), (0, 0), (5, 0), (5, 0), (1, 0), (7, 0), (7, 0), (0, 5), (1, 0),
  (1, 0), (1, 0), (11, 0), (1, 0), (1, 0), (0, 29), (1, 0), (1, 0), (1, 0), (5, 0),
  (0, 0), (1, 0), (5, 0), (1, 0), (7, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0),
  (1, 0), (5, 0), (1, 0), (0, 5), (1, 0), (1, 0), (5, 0), (0, 0), (1, 0), (1, 0),
  (0, 7), (5, 0), (7, 0), (1, 0), (1, 0), (0, 0), (1, 0), (0, 13), (5, 0), (11, 0),
  (1, 0), (0, 11), (11, 0), (7, 0), (7, 0), (1, 0), (7, 0), (11, 0), (0, 5), (1, 0),
  (1, 0), (1, 0), (1, 0), (1, 0), (0, 17), (1, 0), (1, 0), (5, 0), (5, 0), (1, 0),
  (1, 0), (1, 0), (1, 0), (1, 0), (11, 0), (1, 0), (5, 0), (1, 0), (1, 0), (1, 0),
  (0, 0), (1, 0), (0, 0), (0, 5), (1, 0), (1, 0), (7, 0), (1, 0), (7, 0), (0, 7),
  (7, 0), (1, 0), (1, 0), (1, 0), (7, 0), (1, 0), (1, 0), (5, 0), (1, 0), (1, 0),
  (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (7, 0), (1, 0), (1, 0), (0, 5), (0, 0),
  (1, 0), (1, 0), (1, 0), (0, 0), (5, 0), (1, 0), (5, 0), (11, 0), (1, 0), (1, 0),
  (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (5, 0), (1, 0), (7, 0), (11, 0),
  (0, 31), (5, 0), (0, 0), (0, 5), (7, 0), (1, 0), (5, 0), (5, 0), (0, 7), (1, 0),
  (1, 0), (5, 0), (1, 0), (11, 0), (1, 0), (11, 0), (1, 0), (5, 0), (1, 0), (1, 0),
  (5, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (7, 0), (0, 5), (11, 0),
  (1, 0), (5, 0), (5, 0), (1, 0), (1, 0), (1, 0), (1, 0), (5, 0), (7, 0), (1, 0),
  (1, 0), (1, 0), (0, 11), (11, 0), (7, 0), (11, 0), (1, 0), (0, 0), (11, 0), (1, 0),
  (1, 0), (1, 0), (5, 0), (0, 5), (5, 0), (5, 0), (1, 0), (0, 7), (1, 0), (7, 0),
  (1, 0), (5, 0), (7, 0), (7, 0), (5, 0), (7, 0), (5, 0), (1, 0), (5, 0), (1, 0),
  (1, 0), (5, 0), (1, 0), (7, 0), (7, 0), (1, 0), (1, 0), (1, 0), (0, 5), (1, 0)
]
end QuadraticPartitionParity
/- These checks use an explicit packed parity vector and one entry per
discriminant. A zero witness is accompanied by a nontrivial square divisor. -/

open Nat Finset

namespace QuadraticPartitionParity

private def validEntry (entry : (ℕ × ℕ) × ℕ) : Bool :=
  let D := 24*entry.2+23
  let m := entry.1.1
  let s := entry.1.2
  let n := (D*m^2+1)/24
  if m=0 then
    if s=0 then decide (D ∈ certificateExceptions)
    else decide (1<s ∧ D%s^2=0)
    else decide (m.Coprime 6 ∧ n<2^certificateDepth ∧ digit 2 certificateBits n=1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem packed_ok :
    checkDigits (2^(certificateDepth+1))
      (fun i z => decide (z%2=(if i=0 then 1 else 0))) certificateDepth 0
      (stretchBits (2^(certificateDepth+1)) certificateDepth certificateBits *
        eulerPack (2^(certificateDepth+1)) certificateEulerIndex (2^certificateDepth)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem table_ok : certificateWitnesses.zipIdx.all validEntry = true := by
  decide +kernel

theorem bounded_odd_witness (D : ℕ) (hD : D≤certificateBound)
    (hs : Squarefree D) (hm : D%24=23) (he : D ∉ certificateExceptions) :
    ∃ m : ℕ, m.Coprime 6 ∧ Odd (Nat.partitionNumber ((D*m^2+1)/24)) := by
  let i := D/24
  have dEq : D=24*i+23 := by
    have h := Nat.mod_add_div D 24
    dsimp [i]
    omega
  have hi : i<certificateWitnesses.length := by
    have h : certificateWitnesses.length = (certificateBound+1)/24 := by decide +kernel
    rw [h]
    dsimp [i] at dEq ⊢
    simp only [certificateBound] at hD ⊢
    omega
  let entry := certificateWitnesses[i]
  have member : (entry,i) ∈ certificateWitnesses.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have ok := List.all_eq_true.mp table_ok _ member
  have hJ : 2^certificateDepth≤pentagonal ((certificateEulerIndex:ℤ)+1) := by decide +kernel
  have parity := checked_prefix certificateDepth certificateEulerIndex certificateBits hJ packed_ok
  by_cases h : entry.1=0
  · by_cases hz : entry.2=0
    · have hh : D ∈ certificateExceptions := by
        simpa only [validEntry,h,hz,if_true,decide_eq_true_eq,← dEq] using ok
      exact (he hh).elim
    · have hh : 1<entry.2 ∧ D%entry.2^2=0 := by
        simpa only [validEntry,h,hz,if_true,if_false,decide_eq_true_eq,← dEq] using ok
      have hdvd := Nat.dvd_of_mod_eq_zero hh.2
      have unit := hs entry.2 (by simpa only [pow_two] using hdvd)
      exact (ne_of_gt hh.1 (Nat.isUnit_iff.mp unit)).elim
  · have hh : entry.1.Coprime 6 ∧ (D*entry.1^2+1)/24 < 2^certificateDepth ∧
        digit 2 certificateBits ((D*entry.1^2+1)/24)=1 := by
      simpa only [validEntry,h,if_false,decide_eq_true_eq,← dEq] using ok
    have eq := parity _ hh.2.1
    rw [hh.2.2] at eq
    exact ⟨entry.1, hh.1,
      Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff' _ 1 2).mp eq)⟩


end QuadraticPartitionParity

open Nat Finset

namespace OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H1_R1

/-- The remaining finite parity checks through discriminant 23999.
The proposed multipliers are the least witnesses in the exact numerical table. -/
def H1 : Prop :=
  ∀ w ∈ ([(7655, 37), (8255, 29), (9887, 23), (9935, 35), (9959, 19), (12023, 17),
      (12263, 17), (12695, 17), (12719, 19), (13295, 19), (14567, 17), (15455, 17),
      (16199, 17), (18191, 23), (18647, 13), (18719, 29), (18839, 17), (19031, 17),
      (19463, 13), (19655, 17), (19679, 17), (19871, 17), (20063, 23), (20903, 17),
      (20951, 13), (21479, 13), (21599, 13), (21695, 13), (22151, 29), (22607, 17),
      (22727, 13), (23231, 13)] : List (ℕ × ℕ)),
    Odd (partitionNumber ((w.1*w.2^2+1)/24))

/-- Nonvanishing of the Lambert expansion for the remaining discriminants
whose coefficient at the first admissible multiplier vanishes. -/
def H2 : Prop :=
  ∀ D : ℕ, 23999 < D → Squarefree D → D%24=23 →
    Even (partitionNumber ((D+1)/24)) →
    ∃ n : ℕ, (∑ m ∈ n.divisors,
      if m.Coprime 6 ∧ (n/m).Coprime D then
        (partitionNumber ((D*m^2+1)/24) : ZMod 2) else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_swaminathan_quadratic_R1.H1 := by
  intro finiteTail largeD D hD hsq hmod
  by_cases hd : D≤23999
  · by_cases he : D ∈ QuadraticPartitionParity.certificateExceptions
    · let table : List (ℕ × ℕ) := [(7655, 37), (8255, 29), (9887, 23), (9935, 35), (9959, 19), (12023, 17),
      (12263, 17), (12695, 17), (12719, 19), (13295, 19), (14567, 17), (15455, 17),
      (16199, 17), (18191, 23), (18647, 13), (18719, 29), (18839, 17), (19031, 17),
      (19463, 13), (19655, 17), (19679, 17), (19871, 17), (20063, 23), (20903, 17),
      (20951, 13), (21479, 13), (21599, 13), (21695, 13), (22151, 29), (22607, 17),
      (22727, 13), (23231, 13)]
      have keys : (table.map Prod.fst).toFinset =
          QuadraticPartitionParity.certificateExceptions := by decide +kernel
      have good : ∀ w ∈ table, w.2.Coprime 6 := by decide +kernel
      have mem : D ∈ table.map Prod.fst := List.mem_toFinset.mp (keys.symm ▸ he)
      obtain ⟨w,hw,e⟩ := List.mem_map.mp mem
      exact ⟨w.2,good w hw,by rw [← e]; exact finiteTail w hw⟩
    · exact QuadraticPartitionParity.bounded_odd_witness D hd hsq hmod he
  · by_cases h1 : Odd (partitionNumber ((D+1)/24))
    · exact ⟨1,by decide,by simpa using h1⟩
    · obtain ⟨n,hn⟩ := largeD D (lt_of_not_ge hd) hsq hmod
        (Nat.not_odd_iff_even.mp h1)
      by_contra! none
      apply hn
      apply Finset.sum_eq_zero
      intro m _
      split_ifs with h
      · exact (Nat.not_odd_iff_even.mp (none m h.1)).natCast_zmod_two
      · rfl

end OMA.R_PartitionParity_ono_swaminathan_quadratic_R1_H1_R1
