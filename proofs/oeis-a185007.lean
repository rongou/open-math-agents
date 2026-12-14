import OMAStatements.S_oeis_a185007
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# The progression Ramanujan-prime conjecture A185007

The registered statement credits Sudharsan Rajendiran for the formalization.
Conjecture attributed there to Vladimir Shevelev and Peter J. C. Moses.
Credit: @NOELOO6, with Codex. The original paper argument by @NOELOO6 used the
Bennett–Martin–O’Bryant–Rechnitzer estimates. The elementary proof below uses
logarithmic products, the binomial theorem and finite integer certificates.
@josephabickel proposed reductions for A185005 and A185007 in #149205 and #130706.

Mathematical argument and exact coefficient tables are available at
https://github.com/NOELOO6/lean-conjecture-proofs/tree/8b4851e/Research/dyadic_primes
-/

open Finset Real
namespace ProgressionEstimate
noncomputable section

def H (x : ℝ) : ℝ := x * Real.log x - x

theorem H_increment {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) * Real.log x ≤ H y - H x ∧ H y - H x ≤ (y - x) * Real.log y := by
  have hy : 0 < y := hx.trans_le hxy
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h₁
  rw [Real.log_div hy.ne' hx.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₁ hy.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ hx.le
  field_simp [hx.ne', hy.ne'] at h₃ h₄
  dsimp [H]
  constructor <;> nlinarith

def logAP (q r k : ℕ) : ℝ := ∑ j ∈ range k, Real.log (r + q*j : ℕ)

theorem logAP_bracket (q r k : ℕ) (hq : 0 < q) (hr : 0 < r) :
    let E : ℝ := (r:ℝ) + q*k
    H E - H r - (q:ℝ) * (Real.log E - Real.log r) ≤ q * logAP q r k ∧
    q * logAP q r k ≤ H E - H r := by
  induction k with
  | zero => simp [logAP]
  | succ k ih =>
    let x : ℝ := (r:ℝ) + q*k
    have hx : 0 < x := by dsimp [x]; positivity
    have hq' : 0 ≤ (q:ℝ) := by positivity
    have hi := H_increment hx (show x ≤ x + q by linarith)
    change H x - H r - (q:ℝ)*(Real.log x - Real.log r) ≤ _ ∧ _ ≤ H x - H r at ih
    have hs : logAP q r (k+1) = logAP q r k + Real.log x := by
      simp [logAP, sum_range_succ, x]
    dsimp only
    rw [hs, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    change _ ≤ (q:ℝ)*(_ + Real.log x) ∧ (q:ℝ)*(_ + Real.log x) ≤ _
    change (x+q-x)*Real.log x ≤ _ ∧ _ ≤ (x+q-x)*Real.log (x+q) at hi
    have hxe : (r:ℝ)+q*k+q = x+q := rfl
    rw [hxe]
    constructor <;> nlinarith [hi.1, hi.2, ih.1, ih.2]
end
end ProgressionEstimate

open Finset Real
namespace ProgressionEstimate
noncomputable section

/- Number of terms in the class represented by s in 1,...,4 at most N. -/
def count (N s : ℕ) : ℕ := (N + 4 - s) / 4

theorem count_endpoint {N s : ℕ} (hs : 1 ≤ s) (hu : s ≤ 4) :
    N < s + 4 * count N s ∧ s + 4 * count N s ≤ N + 4 := by
  dsimp [count]
  omega

theorem log_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log y ≤ 2 * √y := by
  have hh := Real.log_sqrt hy
  by_cases hz : y = 0
  · simp [hz]
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (lt_of_le_of_ne hy (Ne.symm hz)))
  linarith

/- A logarithmic error, uniform over the scales used in the certificate. -/
theorem progression_error {X t : ℝ} {N s : ℕ} (hX : 65536 ≤ X)
    (ht : 1 ≤ t) (htX : t ≤ X) (hN₁ : (N:ℝ) ≤ t) (hN₂ : t < (N:ℝ)+1)
    (hs : 1 ≤ s) (hu : s ≤ 4) :
    |logAP 4 s (count N s) - H t / 4| ≤ (18/256:ℝ) * √X := by
  let k := count N s
  let E : ℝ := s + 4*(k:ℝ)
  have he := count_endpoint (N:=N) hs hu
  have het : t ≤ E := by
    have hh : (N:ℝ)+1 ≤ E := by
      dsimp [E, k]; exact_mod_cast (Nat.succ_le_of_lt he.1)
    linarith
  have he' : E ≤ (N:ℝ) + 4 := by dsimp [E, k]; exact_mod_cast he.2
  have heX : E ≤ 2*X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hE0 : 0 < E := by linarith
  have hspos : (0:ℝ) < s := by exact_mod_cast (show 0<s by omega)
  have hsQ : (s:ℝ) ≤ 4 := by exact_mod_cast hu
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hslog := Real.log_nonneg hs1
  have hel := Real.log_nonneg (ht.trans het)
  have hrX : 256 ≤ √X := (Real.le_sqrt (by norm_num) hX0).2 (by linarith)
  have hsr : H s ≤ 4 * 4 := by
    have hh := Real.log_le_sub_one_of_pos hspos
    dsimp [H]; nlinarith [mul_le_mul_of_nonneg_left hh hspos.le,
      mul_nonneg (sub_nonneg.mpr hsQ) (sub_nonneg.mpr hsQ),mul_nonneg hspos.le (sub_nonneg.mpr hsQ)]
  have hsrl : -(4:ℝ) ≤ H s := by dsimp [H]; nlinarith [mul_nonneg hspos.le hslog]
  have hi := H_increment (show 0<t by linarith) het
  have hb := logAP_bracket 4 s k (by decide) (by omega)
  change H E - H s - 4 * (Real.log E - Real.log s) ≤ 4 * logAP 4 s k ∧
    4 * logAP 4 s k ≤ H E - H s at hb
  have hdiff : H E - H t ≤ 4 * Real.log E := by
    apply hi.2.trans; apply mul_le_mul_of_nonneg_right _ hel; linarith
  have hinc : 0 ≤ H E - H t := (mul_nonneg (sub_nonneg.mpr het) (Real.log_nonneg ht)).trans hi.1
  have hlE := Real.log_le_log hE0 heX
  have h2 : Real.log 2 ≤ 7/10 := by
    have hn : (2:ℝ) ≤ (1007/1000:ℝ)^100 := by norm_num
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) hn
    rw [Real.log_pow] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1007/1000)]
  have hlog : Real.log (2*X) = 17*Real.log 2 + Real.log (X/65536) := by
    rw [show 2*X=(2:ℝ)^17*(X/65536) by ring,Real.log_mul (by positivity) (by positivity),Real.log_pow]; norm_num
  have htail := log_le_two_sqrt (show 0≤X/65536 by positivity)
  rw [Real.sqrt_div hX0,show Real.sqrt 65536 = 256 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)] at htail
  change |logAP 4 s k - H t / 4| ≤ _
  rw [abs_le]; constructor <;> linarith only [hlE,h2,hlog,htail,hrX,hsr,hsrl,hslog,hdiff,hinc,hb.1,hb.2]
end
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section

def unitsTo (X : ℕ) := (Ioc 0 X).filter (fun d => d.Coprime 4)
def terms (N s : ℕ) := (Ioc 0 N).filter (fun m => m % 4 = s)
def inv4 (d : ℕ) := (d % 4)^3 % 4

theorem cop_mod (n : ℕ) : (n%4).Coprime 4 ↔ n.Coprime 4 := by
  change Nat.gcd (n % 4) 4 = 1 ↔ Nat.gcd n 4 = 1
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem unit_pos {s : ℕ} (h : s.Coprime 4) : 0 < s := by
  by_contra! h0
  have : s = 0 := by omega
  simp [this] at h

theorem inv4_mul (d : ℕ) (hd : d.Coprime 4) : inv4 d * d ≡ 1 [MOD 4] := by
  have hh : ∀ a : Fin 4, a.val.Coprime 4 → a.val^3%4*a.val%4=1 := by decide +kernel
  have h := hh ⟨d%4, Nat.mod_lt _ (by decide)⟩ ((cop_mod d).2 hd)
  simpa only [Nat.ModEq, inv4, Nat.mul_mod, Nat.mod_mod] using h

theorem unit_shift {d m s : ℕ} (hd : d.Coprime 4) :
    d*m ≡ s [MOD 4] ↔ m ≡ inv4 d*s [MOD 4] := by
  have h₁ := inv4_mul d hd
  constructor
  · intro hm
    have H := hm.mul_left (inv4 d)
    rw [← Nat.mul_assoc] at H
    exact (by simpa using (h₁.mul_right m).symm : m ≡ inv4 d * d * m [MOD 4]).trans H
  · intro hm
    have H := hm.mul_left d
    rw [← Nat.mul_assoc, Nat.mul_comm d (inv4 d)] at H
    exact H.trans (by simpa using h₁.mul_right s)

theorem inv4_unit {d : ℕ} (hd : d.Coprime 4) : (inv4 d).Coprime 4 :=
  Nat.coprime_of_mul_modEq_one d (inv4_mul d hd)

theorem terms_image {N s : ℕ} (hs : 0<s) (hu : s<4) :
    (range (count N s)).image (fun j => s+4*j) = terms N s := by
  ext m
  simp only [terms, mem_image, mem_range, mem_filter, mem_Ioc, count]
  constructor
  · rintro ⟨j,hj,rfl⟩
    constructor
    · constructor <;> omega
    · omega
  · rintro ⟨⟨hm,hmN⟩,hmod⟩
    exact ⟨m/4, by omega, by omega⟩

theorem card_terms {N s : ℕ} (hs : 0<s) (hu : s<4) : (terms N s).card = count N s := by
  rw [← terms_image hs hu, card_image_of_injective]
  · simp
  · intro a b h; dsimp at h; omega

theorem logAP_terms {N s : ℕ} (hs : 0<s) (hu : s<4) :
    logAP 4 s (count N s) = ∑ n ∈ terms N s, Real.log n := by
  rw [← terms_image hs hu, sum_image]
  · rfl
  · intro x hx y hy he; dsimp at he; omega

theorem terms_multiples {N s d : ℕ} (hd0 : 0<d) (hd : d.Coprime 4) (hu : s<4) :
    (terms N s).filter (fun m => d ∣ m) =
    (terms (N/d) ((inv4 d*s)%4)).image (fun j => d*j) := by
  ext m
  simp only [terms, mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨⟨hm,hmN⟩,hms⟩,j,rfl⟩
    have hj0 : 0 < j := by
      by_contra! h
      have hz : j = 0 := by omega
      simp [hz] at hm
    refine ⟨j, ⟨⟨hj0, (Nat.le_div_iff_mul_le hd0).2 (by simpa [Nat.mul_comm] using hmN)⟩, ?_⟩, rfl⟩
    exact (unit_shift hd).1 (show d*j ≡ s [MOD 4] by simpa [Nat.ModEq,Nat.mod_eq_of_lt hu] using hms)
  · rintro ⟨j,⟨⟨hj,hjN⟩,hjs⟩,rfl⟩
    refine ⟨⟨⟨Nat.mul_pos hd0 hj, ?_⟩,?_⟩, dvd_mul_right d j⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd0).1 hjN
    · have h := (unit_shift hd).2 (show j ≡ inv4 d*s [MOD 4] from hjs)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hu] using h

/- Decompose every log in the progression into its von Mangoldt divisor sum. -/
theorem convolution {N X s : ℕ} (hNX : N ≤ X) (hs : s.Coprime 4) (hu : s<4) :
    logAP 4 s (count N s) =
      ∑ d ∈ unitsTo X, vonMangoldt d * (count (N/d) ((inv4 d*s)%4) : ℕ) := by
  classical
  rw [logAP_terms (unit_pos hs) hu]
  have hdiv (n : ℕ) (hn : n ∈ terms N s) :
      n.divisors = (unitsTo X).filter (fun d => d ∣ n) := by
    obtain ⟨⟨hn0,hnN⟩,hns⟩ := (show (0<n ∧ n≤N) ∧ n%4=s from by simpa [terms] using hn)
    have hnc : n.Coprime 4 := (cop_mod n).1 (hns.symm ▸ hs)
    ext d
    simp only [Nat.mem_divisors, unitsTo, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd,_⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd hn0,(Nat.le_of_dvd hn0 hd).trans (hnN.trans hNX)⟩,
        hnc.coprime_dvd_left hd⟩, hd⟩
    · exact fun h => ⟨h.2, hn0.ne'⟩
  calc
    _ = ∑ n ∈ terms N s, ∑ d ∈ unitsTo X, if d ∣ n then vonMangoldt d else 0 := by
      apply sum_congr rfl; intro n hn
      rw [← vonMangoldt_sum, hdiv n hn, sum_filter]
    _ = ∑ d ∈ unitsTo X, ∑ n ∈ terms N s, if d ∣ n then vonMangoldt d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro d hd
      obtain ⟨⟨hd0,_⟩,hdc⟩ := (show (0<d ∧ d≤X) ∧ d.Coprime 4 from by simpa [unitsTo] using hd)
      have hc := (cop_mod _).2 (Nat.Coprime.mul_left (inv4_unit hdc) hs)
      rw [← sum_filter, sum_const, terms_multiples hd0 hdc hu, card_image_of_injective, card_terms (unit_pos hc) (Nat.mod_lt _ (by decide)), nsmul_eq_mul, mul_comm]
      intro x y he; exact Nat.eq_of_mul_eq_mul_left hd0 he
end
end ProgressionEstimate

open Finset
namespace ProgressionEstimate
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def scale (j : Fin 98) : ℕ := (#[(1 : ℕ),1,2,2,3,3,5,5,6,6,7,7,10,10,11,13,13,14,14,15,15,17,18,19,19,21,21,22,23,24,25,29,30,30,31,32,34,34,35,35,37,37,38,39,39,40,41,42,42,43,45,46,47,50,51,53,54,54,57,57,65,66,67,69,70,71,75,77,78,79,82,83,83,85,86,89,91,93,94,94,95,96,97,99,103,105,109,113,114,115,116,118,122,123,123,126,127,140])[j.val]!
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def shift (j : Fin 98) : ℕ := (#[(1 : ℕ),3,1,3,1,3,1,3,1,3,1,3,1,3,3,1,3,1,3,1,3,1,3,1,3,1,3,1,1,3,3,3,1,3,3,1,1,3,1,3,1,3,3,1,3,1,1,1,3,1,1,1,1,1,3,1,1,3,1,3,1,3,1,3,3,3,1,1,3,3,3,1,3,1,3,3,3,1,1,3,3,3,3,3,3,1,3,3,3,1,3,1,1,1,3,1,1,3])[j.val]!
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def idx (j : Fin 98) : ℤ := (#[(1000000 : ℤ),(-550000 : ℤ),(-500002 : ℤ),275000,183333,(-333333 : ℤ),(-200000 : ℤ),110000,(-91667 : ℤ),166667,78571,(-142857 : ℤ),100000,(-55000 : ℤ),(-90909 : ℤ),(-34615 : ℤ),42308,(-39286 : ℤ),71429,(-36667 : ℤ),66667,(-58824 : ℤ),5173,28947,(-28585 : ℤ),43859,(-26190 : ℤ),(-21410 : ℤ),23913,(-4278 : ℤ),(-17894 : ℤ),18966,18333,(-42428 : ℤ),(-23457 : ℤ),(-2087 : ℤ),(-9044 : ℤ),(-16176 : ℤ),(-2933 : ℤ),28571,11554,14865,26316,(-6372 : ℤ),11470,(-7081 : ℤ),(-12654 : ℤ),(-23810 : ℤ),2444,12791,(-2241 : ℤ),(-9764 : ℤ),8642,(-5543 : ℤ),326,(-10925 : ℤ),(-1724 : ℤ),(-344 : ℤ),9528,(-956 : ℤ),6923,5726,4535,(-6137 : ℤ),(-11362 : ℤ),(-9192 : ℤ),(-13812 : ℤ),15702,(-1309 : ℤ),(-11365 : ℤ),(-6707 : ℤ),(-9625 : ℤ),(-12048 : ℤ),6421,11628,5134,4945,19544,5410,10638,5717,696,5670,3438,678,(-29 : ℤ),1124,7193,5517,(-4783 : ℤ),659,(-4638 : ℤ),7286,903,2677,2811,733,(-1318 : ℤ)])[j.val]!
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def loexp (j : Fin 98) : ℕ := (#[(0 : ℕ),0,512,512,811,811,1188,1188,1323,1323,1437,1437,1700,1700,1771,1894,1894,1949,1949,2000,2000,2092,2135,2174,2174,2248,2248,2283,2316,2347,2377,2487,2512,2512,2536,2560,2604,2604,2626,2626,2667,2667,2686,2706,2706,2724,2743,2760,2760,2778,2811,2828,2843,2889,2904,2932,2946,2946,2986,2986,3083,3094,3105,3127,3138,3148,3189,3208,3218,3227,3255,3264,3264,3281,3290,3315,3331,3348,3355,3355,3363,3371,3379,3394,3423,3437,3465,3491,3498,3504,3511,3523,3548,3554,3554,3572,3578,3650])[j.val]!
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def gate (j : Fin 15) : ℕ := (#[(3 : ℕ),101,107,113,114,133,158,457,857,866,1495,1586,1591,1594,5001])[j.val]!
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def gweight (j : Fin 15) : ℕ := (#[(1000 : ℕ),999000,1000,346000,1000000,1000,16000,408000,10000,36000,177000,244000,1154000,550000,49676493])[j.val]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def weight (j : Fin 98) : ℤ := (scale j:ℤ)*idx j
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def logScore (j : Fin 98) : ℤ := -(idx j) * ((loexp j : ℤ) + if 0 < idx j then 1 else 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem scale_spec : ∀ j : Fin 98, 0 < scale j ∧ scale j ≤ 65536 ∧ (shift j).Coprime 4 ∧ shift j < 4 ∧
    2 ^ loexp j ≤ scale j ^ 512 ∧ scale j ^ 512 ≤ 2 ^ (loexp j+1) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem gate_spec : ∀ j : Fin 15, 0 < gate j ∧ gate j ≤ 5001 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem density_zero : ∑ j : Fin 98, idx j = 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem weight_sum : ∑ j : Fin 98, |weight j| ≤ 55000000 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem logScore_sum : 262373578 ≤ ∑ j : Fin 98, logScore j := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem far_budget : (∑ j : Fin 98, |weight j|) ≤ ∑ j : Fin 15, (gweight j:ℤ) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem gate_cost : (7/5:ℚ)*(∑ j : Fin 15, (gweight j:ℚ)/(gate j:ℚ)) ≤ 48200 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def countRaw (R u : ℕ) := (R+4-u)/4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def kernelZ (R u : ℕ) : ℤ := ∑ j : Fin 98, weight j * (countRaw (R/scale j) (u*shift j%4) : ℕ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def budgetZ (R : ℕ) : ℤ := ∑ j : Fin 15, if gate j ≤ R then (gweight j : ℤ) else 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def wantedZ (R u : ℕ) : ℤ := if R=1 then (if u=1 then 1000000 else -550000) else 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def raw (R u : ℕ) : Prop := kernelZ R u ≤ wantedZ R u + budgetZ R
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
instance (R u : ℕ) : Decidable (raw R u) := inferInstanceAs (Decidable (kernelZ R u ≤ wantedZ R u + budgetZ R))
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section

abbrev scalar (j : Fin 98) : ℝ := (weight j:ℝ)

def prodLog (N s : ℕ) : ℝ := logAP 4 s (count N s)
def form (X a : ℕ) : ℝ := ∑ j : Fin 98, scalar j * prodLog (X / scale j) (a * shift j % 4)
def mainCoeff : ℝ := (∑ j : Fin 98, -(idx j:ℝ)*Real.log (scale j)) / 4

theorem shifted_unit {a : ℕ} (ha : a.Coprime 4) (j : Fin 98) :
    (a*shift j%4).Coprime 4 := (cop_mod _).2 (ha.mul_left (scale_spec j).2.2.1)

theorem scaled_error {X : ℕ} (j : Fin 98) (hX : 65536 ≤ X) {s : ℕ} (hs : 0<s) (hu : s<4) :
    |prodLog (X/scale j) s - H ((X:ℝ)/scale j)/4| ≤ (18/256:ℝ)*√(X:ℝ) := by
  have hi := (scale_spec j).1
  have hi1 : (1:ℝ) ≤ scale j := by exact_mod_cast hi
  have hi0 : (0:ℝ) < scale j := by exact_mod_cast hi
  have hix : (scale j:ℝ) ≤ X := by exact_mod_cast (le_trans (scale_spec j).2.1 hX)
  have he : ⌊(X:ℝ)/scale j⌋₊ = X/scale j := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
  apply progression_error (s:=s)
  · exact_mod_cast hX
  · exact (one_le_div hi0).2 hix
  · exact div_le_self (by positivity) hi1
  · simpa only [he] using Nat.floor_le (show 0≤(X:ℝ)/scale j by positivity)
  · simpa only [he] using Nat.lt_floor_add_one ((X:ℝ)/scale j)
  · omega
  · omega

theorem main_lower : 88397 ≤ mainCoeff := by
  have h2 : (69/100:ℝ) ≤ Real.log 2 := by
    have hn : (1/2:ℝ) ≤ (9931/10000:ℝ)^100 := by norm_num
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hn
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_pow] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9931/10000)]
  have hrow (j : Fin 98) : (logScore j:ℝ)*Real.log 2 ≤ 512*(-(idx j:ℝ)*Real.log (scale j)) := by
    obtain ⟨hp,_,_,_,hl,hu⟩ := scale_spec j
    have hpos : (0:ℝ)<scale j := by exact_mod_cast hp
    have h₁ := Real.log_le_log (show (0:ℝ)<2^loexp j by positivity) (show (2:ℝ)^loexp j ≤ (scale j:ℝ)^512 by exact_mod_cast hl)
    have h₂ := Real.log_le_log (show (0:ℝ)<(scale j:ℝ)^512 by positivity) (show (scale j:ℝ)^512 ≤ (2:ℝ)^(loexp j+1) by exact_mod_cast hu)
    rw [Real.log_pow,Real.log_pow] at h₁ h₂
    by_cases h : 0 < idx j
    · have h' : (0:ℝ) ≤ idx j := by exact_mod_cast h.le
      simp only [logScore,if_pos h,Int.cast_mul,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
      push_cast at h₁ h₂; nlinarith only [mul_le_mul_of_nonneg_left h₂ h']
    · have h' : 0 ≤ -(idx j:ℝ) := by exact_mod_cast (neg_nonneg.mpr (le_of_not_gt h))
      simp only [logScore,if_neg h,add_zero,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
      push_cast at h₁; nlinarith only [mul_le_mul_of_nonneg_left h₁ h']
  have hs := sum_le_sum (s:=univ) (fun j (_ : j∈(univ : Finset (Fin 98))) => hrow j)
  rw [← sum_mul,← mul_sum] at hs
  have hsc : (262373578:ℝ) ≤ ∑ j : Fin 98, (logScore j:ℝ) := by exact_mod_cast logScore_sum
  have hq := mul_le_mul_of_nonneg_right hsc (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  unfold mainCoeff; linarith only [hs,hq,h2]

theorem scalar_abs : ∑ j : Fin 98, |scalar j| ≤ 55000000 := by exact_mod_cast weight_sum

theorem form_lower {X a : ℕ} (hX : 65536≤X) (ha : a.Coprime 4) :
    88397*(X:ℝ) - 55000000*((18/256:ℝ)*√X) ≤ form X a := by
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  let err : ℝ := (18/256)*√X
  have herr : 0≤err := by dsimp [err]; positivity
  have row (j : Fin 98) : scalar j * (H ((X:ℝ)/scale j)/4) - |scalar j| * err ≤
      scalar j * prodLog (X/scale j) (a*shift j%4) := by
    have he := scaled_error j hX (unit_pos (shifted_unit ha j)) (Nat.mod_lt _ (by decide))
    have hv := mul_le_mul_of_nonneg_left he (abs_nonneg (scalar j))
    rw [← abs_mul,mul_sub] at hv
    dsimp only [err]; linarith only [(abs_le.mp hv).1]
  have calcrow (j : Fin 98) : scalar j * (H ((X:ℝ)/scale j)/4) =
      (idx j:ℝ)*(H X/4) + (X:ℝ)/4*(-(idx j:ℝ)*Real.log (scale j)) := by
    have hi : (0:ℝ)<scale j := by exact_mod_cast (scale_spec j).1
    simp only [scalar,weight,Int.cast_mul,Int.cast_natCast,H,Real.log_div hx.ne' hi.ne']
    field_simp; ring
  have hs := sum_le_sum (s:=univ) (fun j (_ : j∈(univ : Finset (Fin 98))) => row j)
  rw [sum_sub_distrib,← sum_mul] at hs
  simp_rw [calcrow] at hs
  rw [sum_add_distrib,← sum_mul,← mul_sum] at hs
  have hz : (∑ j : Fin 98, (idx j:ℝ))=0 := by exact_mod_cast density_zero
  rw [hz,zero_mul,zero_add] at hs
  change _ ≤ form X a at hs
  have hm := mul_le_mul_of_nonneg_right main_lower hx.le
  have ha' := mul_le_mul_of_nonneg_right scalar_abs herr
  unfold mainCoeff at hm
  dsimp only [err] at *; linarith only [hs,hm,ha']
end
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section

def unitIndex (d a : ℕ) := inv4 d * a % 4

theorem unitIndex_unit {d a : ℕ} (hd : d.Coprime 4) (ha : a.Coprime 4) :
    (unitIndex d a).Coprime 4 := (cop_mod _).2 ((inv4_unit hd).mul_left ha)

theorem shift_twice (d a r : ℕ) : inv4 d*(a*r%4)%4 = (unitIndex d a*r)%4 := by
  dsimp [unitIndex]; rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

theorem expansion {X a : ℕ} (ha : a.Coprime 4) :
    form X a = ∑ d ∈ unitsTo X, vonMangoldt d * (kernelZ (X/d) (unitIndex d a):ℝ) := by
  have hj (j : Fin 98) := convolution (N:=X/scale j) (X:=X) (Nat.div_le_self _ _)
    (shifted_unit ha j) (Nat.mod_lt _ (by decide))
  unfold form prodLog
  simp_rw [hj,mul_sum]
  rw [sum_comm (s:=univ) (t:=unitsTo X)]
  apply sum_congr rfl; intro d _
  have eqd j : X/scale j/d = X/d/scale j := by simp [Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp only [eqd,shift_twice,kernelZ,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_sum]
  apply Finset.sum_congr rfl; intro j _
  change scalar j * (vonMangoldt d * (count _ _ : ℝ)) = vonMangoldt d * (scalar j * (count _ _ : ℝ))
  ring

theorem count_scaled {R i s : ℕ} (hi : 0 < i) (hs : 0<s) (hu : s<4) :
    (R:ℝ)/(4*i) - 1 ≤ (count (R/i) s : ℝ) ∧ (count (R/i) s : ℝ) ≤ (R:ℝ)/(4*i)+1 := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hfloor : ⌊(R:ℝ)/i⌋₊ = R/i := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have low := Nat.floor_le (show (0:ℝ) ≤ (R:ℝ)/i by positivity)
  have high := Nat.lt_floor_add_one ((R:ℝ)/i)
  rw [hfloor] at low high
  have ends := count_endpoint (N:=R/i) (s:=s) hs (by omega)
  have h1 : (R/i:ℕ)+1 ≤ s + 4 * count (R/i) s := ends.1
  have he1 : (R/i:ℕ)+(1:ℝ) ≤ s + 4*(count (R/i) s:ℝ) := by exact_mod_cast h1
  have he2 : (s:ℝ)+4*(count (R/i) s:ℝ) ≤ (R/i:ℕ)+(4:ℝ) := by exact_mod_cast ends.2
  have hs4 : (s:ℝ) ≤ 4 := by exact_mod_cast hu.le
  have hs0 : 0 ≤ (s:ℝ) := by positivity
  rw [mul_comm (4:ℝ), ← div_div]
  constructor <;> linarith



theorem far_kernel {R u : ℕ} (hu : u.Coprime 4) : (kernelZ R u : ℝ) ≤ ∑ j : Fin 98, |scalar j| := by
  have row (j : Fin 98) : scalar j * (count (R/scale j) (u*shift j%4) : ℝ) ≤
      (idx j:ℝ)*((R:ℝ)/4) + |scalar j| := by
    have hi := (scale_spec j).1
    have h := count_scaled (R:=R) (i:=scale j) hi (unit_pos (shifted_unit hu j)) (Nat.mod_lt _ (by decide))
    have he : |(count (R/scale j) (u*shift j%4):ℝ) - (R:ℝ)/(4*scale j)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hb := mul_le_mul_of_nonneg_left he (abs_nonneg (scalar j))
    rw [← abs_mul,mul_one] at hb
    have hi' : (0:ℝ)<scale j := by exact_mod_cast hi
    have hc : scalar j*((R:ℝ)/(4*scale j)) = (idx j:ℝ)*((R:ℝ)/4) := by
      simp only [scalar,weight,Int.cast_mul,Int.cast_natCast]; field_simp <;> ring
    have he' := (abs_le.mp hb).2
    rw [mul_sub,hc] at he'; linarith only [he']
  have h := sum_le_sum (s:=univ) (fun j (_ : j∈(univ : Finset (Fin 98))) => row j)
  rw [sum_add_distrib,← sum_mul] at h
  have hz : (∑ j : Fin 98, (idx j:ℝ))=0 := by exact_mod_cast density_zero
  rw [hz,zero_mul,zero_add] at h
  simpa only [kernelZ,Int.cast_sum,Int.cast_mul,Int.cast_natCast,countRaw,count,scalar] using h

def HasKernel := ∀ {R u : ℕ}, R<5001 → u.Coprime 4 → u<4 → raw R u

theorem kernel_upper (cert : HasKernel) {R u : ℕ} (hu : u.Coprime 4) (hb : u<4) :
    (kernelZ R u : ℝ) ≤ (wantedZ R u:ℝ) + (budgetZ R:ℝ) := by
  by_cases h : R<5001
  · have H := cert h hu hb
    change kernelZ R u ≤ wantedZ R u + budgetZ R at H
    exact_mod_cast H
  · have hgate (j : Fin 15) : gate j ≤ R := by have := (gate_spec j).2; omega
    simp only [wantedZ,if_neg (show R≠1 by omega),Int.cast_zero,zero_add,budgetZ,if_pos (hgate _)]
    apply (far_kernel hu).trans; exact_mod_cast far_budget
end
end ProgressionEstimate

open Finset Real ArithmeticFunction
namespace ProgressionEstimate
noncomputable section

def classSet (X a : ℕ) := (Ioc 0 X).filter (fun d => d.Prime ∧ X/2<d ∧ d%4=a)
def otherSet (X a : ℕ) := (Ioc 0 X).filter (fun d => d.Prime ∧ X/2<d ∧ d%4≠a)

theorem index_eq {d a : ℕ} (hd : d.Coprime 4) (ha : a<4) : unitIndex d a = 1 ↔ d%4=a := by
  have h := unit_shift (d:=d) (m:=1) (s:=a) hd
  simpa only [Nat.ModEq,Nat.mul_one,Nat.mod_eq_of_lt ha, Nat.mod_mod, Nat.mod_eq_of_lt (by decide : 1<4),unitIndex,eq_comm (a:=1)] using h.symm

theorem div_one_window {X d : ℕ} (hd : 0<d) (hle : d≤X) : X/d=1 ↔ X/2<d := by
  rw [Nat.div_eq_iff hd]; omega

theorem wanted_upper {X a : ℕ} (hX : 65536≤X) (ha : a<4) :
  (∑ d ∈ unitsTo X, vonMangoldt d * (wantedZ (X/d) (unitIndex d a) : ℝ)) ≤
    ((1000000:ℝ)*(classSet X a).card-500000*(otherSet X a).card)*Real.log X +
      1000000*∑ d ∈ (Ioc 0 X).filter (fun d => ¬d.Prime), vonMangoldt d := by
  classical
  let pos d := d.Prime ∧ X/2<d ∧ d%4=a
  let neg d := d.Prime ∧ X/2<d ∧ d%4≠a
  let pcont (d : ℕ) : ℝ := if pos d then 1000000*Real.log X else 0
  let ncont (d : ℕ) : ℝ := if neg d then 500000*Real.log X else 0
  let extra (d : ℕ) : ℝ := if ¬d.Prime then 1000000*vonMangoldt d else 0
  have row (d : ℕ) (hm : d∈Ioc 0 X) :
    (if d.Coprime 4 then vonMangoldt d*(wantedZ (X/d) (unitIndex d a):ℝ) else 0) ≤
      (pcont d - ncont d) + extra d := by
    obtain ⟨hd,hb⟩ := mem_Ioc.mp hm
    have hl := div_one_window hd hb
    by_cases hp : d.Prime
    · by_cases hw : X/2<d
      · have hd4 : 4<d := by omega
        have hu : d.Coprime 4 := hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd (by decide : 0<4) h).not_gt hd4)
        have hindex := index_eq hu ha
        have hpos : (0:ℝ)<d := by exact_mod_cast hd
        have hdX : (d:ℝ)≤X := by exact_mod_cast hb
        have hlX := Real.log_le_log hpos hdX
        rw [if_pos hu,vonMangoldt_apply_prime hp]
        by_cases hc : d%4=a
        · simp [pcont,ncont,extra,pos,neg,hp,hw,hc,wantedZ,hl.mpr hw,hindex.mpr hc]
          linarith only [hlX]
        · have hs : (X:ℝ)≤2*d := by exact_mod_cast (show X≤2*d by omega)
          have hlog := Real.log_le_log (show (0:ℝ)<X by exact_mod_cast (show 0<X by omega)) hs
          rw [Real.log_mul (by norm_num) hpos.ne'] at hlog
          have hpow : (2:ℝ)^16 ≤ X := by norm_num; exact_mod_cast hX
          have hlarge := Real.log_le_log (by positivity : 0<(2:ℝ)^16) hpow
          rw [Real.log_pow] at hlarge
          norm_num at hlarge
          simp [pcont,ncont,extra,pos,neg,hp,hw,hc,wantedZ,hl.mpr hw,show unitIndex d a≠1 from fun he => hc (hindex.mp he)]
          linarith only [hlog,hlarge,Real.log_nonneg (show (1:ℝ)≤d by exact_mod_cast hd)]
      · simp [pcont,ncont,extra,pos,neg,hp,hw,wantedZ,show X/d≠1 from fun e => hw (hl.mp e)]
    · have hbound : (wantedZ (X/d) (unitIndex d a):ℝ) ≤ 1000000 := by unfold wantedZ; split_ifs <;> norm_num
      simp only [pcont,ncont,extra,pos,neg,hp,false_and,not_false_eq_true,if_false,if_true,sub_zero,zero_add]
      split_ifs
      · linarith only [mul_le_mul_of_nonneg_left hbound (vonMangoldt_nonneg (n:=d))]
      · positivity
  rw [unitsTo,sum_filter]
  apply (sum_le_sum row).trans
  have pp : (∑ d ∈ Ioc 0 X, pcont d) = (classSet X a).card*(1000000*Real.log X) := by
    dsimp [pcont]; rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  have nn : (∑ d ∈ Ioc 0 X, ncont d) = (otherSet X a).card*(500000*Real.log X) := by
    dsimp [ncont]; rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  have ee : (∑ d ∈ Ioc 0 X, extra d) = 1000000*∑ d ∈ (Ioc 0 X).filter (fun d => ¬d.Prime), vonMangoldt d := by
    dsimp [extra]; rw [← sum_filter,mul_sum]
  rw [sum_add_distrib,sum_sub_distrib,pp,nn,ee]; linarith

theorem gate_upper {X : ℕ} :
  (∑ d ∈ unitsTo X, vonMangoldt d*(budgetZ (X/d):ℝ)) ≤
    ∑ j : Fin 15, (gweight j:ℝ)*∑ d ∈ Ioc 0 (X/gate j), vonMangoldt d := by
  classical
  have expb (d : ℕ) : vonMangoldt d*(budgetZ (X/d):ℝ) =
      ∑ j : Fin 15, (gweight j:ℝ)*(if gate j ≤ X/d then vonMangoldt d else 0) := by
    unfold budgetZ
    rw [Int.cast_sum,mul_sum]; apply sum_congr rfl; intro j _
    split_ifs <;> simp [mul_comm]
  simp_rw [expb]; rw [sum_comm]; apply sum_le_sum; intro j _
  rw [← mul_sum,← sum_filter]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro d hd
  obtain ⟨hd,hh⟩ := mem_filter.mp hd
  obtain ⟨hdI,_⟩ := mem_filter.mp hd
  obtain ⟨hd0,_⟩ := mem_Ioc.mp hdI
  exact mem_Ioc.mpr ⟨hd0,(Nat.le_div_iff_mul_le (gate_spec j).1).2
    (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd0).1 hh)⟩

theorem upper_sum (cert : HasKernel) {X a : ℕ} (hX : 65536≤X) (ha : a.Coprime 4) (hu : a<4) :
  form X a ≤ ((1000000:ℝ)*(classSet X a).card-500000*(otherSet X a).card)*Real.log X +
    1000000*(∑ d ∈ (Ioc 0 X).filter (fun d => ¬d.Prime), vonMangoldt d) +
    ∑ j : Fin 15, (gweight j:ℝ)*∑ d ∈ Ioc 0 (X/gate j), vonMangoldt d := by
  rw [expansion ha]
  have rows : (∑ d ∈ unitsTo X, vonMangoldt d*(kernelZ (X/d) (unitIndex d a):ℝ)) ≤
      ∑ d ∈ unitsTo X, vonMangoldt d*((wantedZ (X/d) (unitIndex d a):ℝ)+(budgetZ (X/d):ℝ)) := by
    apply sum_le_sum; intro d hd
    exact mul_le_mul_of_nonneg_left (kernel_upper cert (unitIndex_unit (mem_filter.mp hd).2 ha) (Nat.mod_lt _ (by decide))) vonMangoldt_nonneg
  simp only [mul_add,sum_add_distrib] at rows
  exact rows.trans (add_le_add (wanted_upper hX hu) gate_upper)
def allSet (X : ℕ) := (Ioc (X/2) X).filter Nat.Prime

theorem all_eq {X a : ℕ} : (allSet X).card = (classSet X a).card + (otherSet X a).card := by
  have dis : Disjoint (classSet X a) (otherSet X a) := by
    rw [disjoint_left]; intro z h1 h2; simp [classSet,otherSet] at h1 h2; tauto
  rw [← card_union_of_disjoint dis]; congr 1; ext z
  simp only [allSet,classSet,otherSet,mem_filter,mem_union,mem_Ioc]
  constructor
  · rintro ⟨⟨hz,hb⟩,hp⟩
    by_cases h : z%4=a
    · exact Or.inl ⟨⟨by omega,hb⟩,hp,hz,h⟩
    · exact Or.inr ⟨⟨by omega,hb⟩,hp,hz,h⟩
  · rintro (⟨⟨_,hb⟩,hp,hz,_⟩|⟨⟨_,hb⟩,hp,hz,_⟩) <;> exact ⟨⟨hz,hb⟩,hp⟩

theorem class_eq {X a : ℕ} : classSet X a = (Ioc (X/2) X).filter (fun d => d.Prime ∧ d%4=a) := by
  ext z; simp only [classSet,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨_,hb⟩,hp,hz,ha⟩; exact ⟨⟨hz,hb⟩,hp,ha⟩
  · rintro ⟨⟨hz,hb⟩,hp,ha⟩; exact ⟨⟨by omega,hb⟩,hp,hz,ha⟩

end
end ProgressionEstimate

open Nat Finset Real ArithmeticFunction
open scoped Chebyshev
namespace DyadicAP

theorem lcm_half {n : ℕ} (hn : 2 ≤ n) :
    n.lcmUpto ∣ n.choose (n/2) * ((n+1)/2).lcmUpto := by
  let h := (n+1)/2
  let k := n/2
  have hsum : k + h = n := by dsimp [h,k]; omega
  have hk : k ≤ h := by dsimp [k,h]; omega
  have hk' : k ≤ n := by omega
  have hcn := Nat.choose_ne_zero hk'
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (Nat.mul_ne_zero hcn (Nat.lcmUpto_ne_zero _))).mp
  intro p hp
  rw [Nat.factorization_mul hcn (Nat.lcmUpto_ne_zero _), Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  change p.log n ≤ (n.choose k).factorization p + p.log h
  by_cases le : p.log n ≤ p.log h
  · omega
  have hpow : p^(p.log h+1) > h := Nat.lt_pow_succ_log_self hp.one_lt _
  have two := hp.two_le
  have hbound : n < p^(p.log h+1+1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul (show 2≤p by omega) (show h+1≤p^(p.log h+1) by omega)]
  have hlog := Nat.log_lt_of_lt_pow (show n≠0 by omega) hbound
  have hc : 0 < (n.choose k).factorization p := by
    rw [Nat.factorization_choose hp hk' (Nat.lt_succ_self _), Finset.card_pos]
    use p.log n
    have hl : h < p^(p.log n) := by
      by_contra! hh; exact le (Nat.le_log_of_pow_le hp.one_lt hh)
    have hpN := Nat.pow_log_le_self p (show n≠0 by omega)
    have hnk : n-k = h := by omega
    simp only [mem_filter,mem_Ico,hnk,Nat.mod_eq_of_lt (hk.trans_lt hl),Nat.mod_eq_of_lt hl]
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  omega

theorem lcmUpto_le_four (n : ℕ) : n.lcmUpto ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<2
    · have hsmall : n=0 ∨ n=1 := by omega
      rcases hsmall with rfl|rfl <;> decide
    have hh : (n+1)/2<n := by omega
    have hc : n.choose (n/2) ≤ 2^(n-1) := by
      simpa only [show n-1+1=n by omega] using Nat.choose_succ_le_two_pow (n-1) (n/2)
    have hr := Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos _))
      (lcm_half (show 2≤n by omega))
    apply le_trans hr; apply le_trans (Nat.mul_le_mul hc (ih _ hh))
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide); omega

theorem psi_sharp {x : ℝ} (hx : 0≤x) : ψ x ≤ (7/5:ℝ)*x := by
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hb : (⌊x⌋₊.lcmUpto : ℝ) ≤ 4^⌊x⌋₊ := by exact_mod_cast lcmUpto_le_four ⌊x⌋₊
  have hl := Real.log_le_log (show (0:ℝ)<⌊x⌋₊.lcmUpto by exact_mod_cast Nat.lcmUpto_pos _) hb
  rw [Real.log_pow] at hl
  have h4 : Real.log 4 ≤ (7/5:ℝ) := by
    have hn : (4:ℝ) ≤ (1007/1000:ℝ)^200 := by norm_num
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<4) hn
    rw [Real.log_pow] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1007/1000)]
  nlinarith only [hl, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg ⌊x⌋₊),Nat.floor_le hx]

theorem psi_powers {x : ℝ} (hx : 1≤x) : ψ x - θ x ≤ (21/5:ℝ)*√x := by
  have h (n : ℕ) (hn : 2≤n) : ψ (x ^ (1 / (n:ℝ))) ≤ (7/5:ℝ)*√x := by
    grw [psi_sharp (by positivity), Real.sqrt_eq_rpow]
    gcongr; norm_cast
  linarith only [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x,h 2 (by decide),h 3 (by decide),h 5 (by decide)]
end DyadicAP

open Finset Real ArithmeticFunction
open scoped Chebyshev
namespace ProgressionEstimate
noncomputable section

theorem weighted_count (cert : HasKernel) {X a : ℕ} (hX : 65536≤X) (ha : a.Coprime 4) (hu : a<4) :
  5000*(X:ℝ) ≤ ((1000000:ℝ)*(classSet X a).card-500000*(otherSet X a).card)*Real.log X := by
  have hw := upper_sum cert hX ha hu
  have hl := form_lower hX ha
  have hx : (65536:ℝ) ≤ X := by exact_mod_cast hX
  have hsqrt : (256:ℝ) ≤ √(X:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have hnn := Real.sqrt_nonneg (X:ℝ)
  have hh := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)
  have he := DyadicAP.psi_powers (x:=(X:ℝ)) (by linarith)
  have hnon : (∑ d ∈ (Ioc 0 X).filter (fun d => ¬d.Prime), vonMangoldt d) =
      ψ (X:ℝ) - θ (X:ℝ) := by rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  rw [hnon] at hw
  have hp (j : Fin 15) : (∑ d ∈ Ioc 0 (X/gate j), vonMangoldt d) = ψ ((X:ℝ)/gate j) := by
    rw [Chebyshev.psi,Nat.floor_div_natCast,Nat.floor_natCast]
  simp_rw [hp] at hw
  have hrow (j : Fin 15) : (gweight j:ℝ)* ψ ((X:ℝ)/gate j) ≤ (X:ℝ)*(7/5)*((gweight j:ℝ)/gate j) := by
    have hb := DyadicAP.psi_sharp (x:=(X:ℝ)/gate j) (by positivity)
    calc
      _ ≤ (gweight j:ℝ)*((7/5)*((X:ℝ)/gate j)) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = _ := by ring
  have hgs := sum_le_sum (s:=univ) (fun j (_ : j∈(univ : Finset (Fin 15))) => hrow j)
  rw [← mul_sum] at hgs
  have hg : (7/5:ℝ)*(∑ j : Fin 15, (gweight j:ℝ)/(gate j:ℝ)) ≤ 48200 := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).2 gate_cost)
  have htot := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) X)
  nlinarith only [hw,hl,he,hgs,htot,hsqrt,hnn,hh,mul_nonneg (sub_nonneg.mpr hsqrt) hnn]

theorem large_balance (cert : HasKernel) {X a : ℕ} (hX : 65536≤X) (ha : a.Coprime 4) (hu : a<4) :
    (allSet X).card ≤ 3*(classSet X a).card := by
  have h := weighted_count cert hX ha hu
  have hp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast (show 1<X by omega))
  have pos : (0:ℝ) ≤ 1000000*(classSet X a).card - 500000*(otherSet X a).card := by
    by_contra! hneg
    have hn := mul_neg_of_neg_of_pos hneg hl
    linarith only [hn,h,hp]
  have hl' : ((otherSet X a).card : ℝ) ≤ 2*(classSet X a).card := by linarith
  have H : (otherSet X a).card≤2*(classSet X a).card := by exact_mod_cast hl'
  rw [all_eq (a:=a)]; omega

theorem class_eventually (cert : HasKernel) {a : ℕ} (ha : a.Coprime 4) (hu : a<4) (m : ℕ) :
    ∃ R : ℕ, ∀ X : ℕ, R≤X → m≤(classSet X a).card := by
  refine ⟨max 65536 ((400*m)^2),?_⟩
  intro X hx
  have hX : 65536≤X := (le_max_left _ _).trans hx
  have hs : (400*m)^2 ≤ X := (le_max_right _ _).trans hx
  have hs' : ((400:ℝ)*m)^2 ≤ X := by exact_mod_cast hs
  have hroot : (400:ℝ)*m ≤ √(X:ℝ) := (Real.le_sqrt (by positivity) (by positivity)).2 hs'
  have hw := weighted_count cert hX ha hu
  have h0 := Nat.cast_nonneg (α:=ℝ) (otherSet X a).card
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (show 1≤X by omega))
  have ht := mul_nonneg h0 hlog
  have htop := log_le_two_sqrt (Nat.cast_nonneg (α:=ℝ) X)
  have hmul := mul_le_mul_of_nonneg_left htop (Nat.cast_nonneg (α:=ℝ) (classSet X a).card)
  have hr := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)
  have hpos : 0<√(X:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<X by omega))
  have hmid : √(X:ℝ)*√(X:ℝ) ≤ (400*(classSet X a).card)*√(X:ℝ) := by nlinarith only [hw,ht,hmul,hr]
  have hsroot := (le_of_mul_le_mul_right hmid hpos)
  exact_mod_cast (show (m:ℝ) ≤ (classSet X a).card by linarith only [hroot,hsroot])
end
end ProgressionEstimate

open Finset Nat
namespace DyadicAP

/- The operand for all finite trial divisions is the same. -/
def wheel : ℕ := 857817775342842654119082271681232625157781520279485619859655650377269452553147589377440291360451408450375885342336584306157196834693696475322289288497426025679637332563368786442675207626794560187968867971521143307702077526646451464709187326100832876325702818980773671781454170250523018608495319068138257481070252817559459476987034665712738139286205234756808218860701203611083152093501947437109101726968262861606263662435022840944191408424615936000000000000000000000000000000000000000000000000000000000000000
private theorem wheel_eq : wheel = Nat.factorial 256 := by decide +kernel

def primeTest (n : ℕ) : Bool :=
  if n≤256 then decide n.Prime else decide (n.gcd wheel=1)

theorem primeTest_spec {n : ℕ} (h : n≤65536) : primeTest n ↔ n.Prime := by
  by_cases hn : n≤256
  · simp [primeTest,hn]
  simp only [primeTest,if_neg hn,decide_eq_true_eq,wheel_eq]
  change n.Coprime (Nat.factorial 256) ↔ n.Prime
  constructor
  · intro hc
    by_contra hp
    have hl := Nat.minFac_sq_le_self (show 0<n by omega) hp
    have hprime := Nat.minFac_prime (show n≠1 by omega)
    have hb : n.minFac≤256 := by by_contra! hh; nlinarith only [hl,h,sq_nonneg (n.minFac-257:ℤ),hh]
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hprime.dvd_factorial.mpr hb)
    rw [hc.gcd_eq_one] at hd
    exact hprime.ne_one (Nat.dvd_one.mp hd)
  · intro hp; exact hp.coprime_iff_not_dvd.mpr (fun hd => hn (hp.dvd_factorial.mp hd))

def qual (q a n : ℕ) : Bool := primeTest n && decide (n%q=a)
def rank (f : ℕ → Bool) (x : ℕ) : ℕ := ((Ioc 0 x).filter (fun n => f n)).card

theorem rank_mono (f : ℕ → Bool) {l h : ℕ} (hle : l≤h) : rank f l ≤ rank f h := by
  apply card_le_card; intro n hn
  simp only [mem_filter,mem_Ioc] at hn ⊢; exact ⟨⟨hn.1.1,hn.1.2.trans hle⟩,hn.2⟩

theorem rank_interval (f : ℕ → Bool) {l h : ℕ} (hle : l≤h) :
    ((Ioc l h).filter (fun n => f n)).card + rank f l = rank f h := by
  classical
  let A := (Ioc l h).filter (fun n => f n)
  let B := (Ioc 0 l).filter (fun n => f n)
  have dis : Disjoint A B := by rw [disjoint_left]; intro z za zb; simp [A,B] at za zb; omega
  change A.card + B.card = ((Ioc 0 h).filter (fun n => f n)).card
  rw [← card_union_of_disjoint dis]
  congr 1; ext n; by_cases hf : f n=true <;> simp [A,B,hf] <;> omega

theorem rank_succ (f : ℕ → Bool) (n : ℕ) : rank f (n+1) = rank f n + (f (n+1)).toNat := by
  have h := rank_interval f (show n≤n+1 by omega)
  have hs : Ioc n (n+1) = {n+1} := by ext x; simp
  rw [hs] at h
  cases e : f (n+1) <;> simpa [Finset.filter_singleton,e,Nat.add_comm] using h.symm

def segment (f : ℕ → Bool) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => segment f l k + (f (l+k+1)).toNat

theorem segment_spec (f : ℕ → Bool) (l k : ℕ) : rank f l + segment f l k = rank f (l+k) := by
  induction k with
  | zero => simp [segment]
  | succ k ih => simp only [segment,← Nat.add_assoc,ih,rank_succ]

structure Row where
  x : ℕ
  allCount : ℕ
  classCount : ℕ
  deriving DecidableEq

def Row.sound (q a : ℕ) (r : Row) : Prop := r.allCount = rank primeTest r.x ∧ r.classCount = rank (qual q a) r.x

def rowStep (q a : ℕ) (l h : Row) : Bool := decide (l.x≤h.x ∧
  l.allCount + segment primeTest l.x (h.x-l.x) = h.allCount ∧
  l.classCount + segment (qual q a) l.x (h.x-l.x) = h.classCount)

def rowChain (q a : ℕ) (l : Row) : List Row → Bool
  | [] => true
  | h::rest => rowStep q a l h && rowChain q a h rest

theorem step_sound {q a : ℕ} {l h : Row} (hl : l.sound q a) (hs : rowStep q a l h) : h.sound q a := by
  obtain ⟨hle,ht,hr⟩ := of_decide_eq_true hs
  have e : l.x+(h.x-l.x)=h.x := by omega
  obtain ⟨ha,hb⟩ := hl
  constructor
  · rw [ha,segment_spec,e] at ht; exact ht.symm
  · rw [hb,segment_spec,e] at hr; exact hr.symm

theorem rows_sound {q a : ℕ} {l : Row} {rs : List Row} (hl : l.sound q a) (hc : rowChain q a l rs) :
    ∀ r ∈ rs, r.sound q a := by
  induction rs generalizing l with
  | nil => simp
  | cons h t ih =>
    obtain ⟨s,c⟩ := Bool.and_eq_true_iff.mp hc
    have hh := step_sound hl s
    intro r hr; rcases List.mem_cons.mp hr with e|ht
    · simpa [e] using hh
    · exact ih hh c r ht

structure Span where
  l : Row
  h : Row
  lh : Row
  hh : Row

def spanTest (rs : List Row) (start : ℕ) (s : Span) : Bool := decide (
  s.l ∈ rs ∧ s.h ∈ rs ∧ s.lh ∈ rs ∧ s.hh ∈ rs ∧ s.l.x=start ∧
  s.lh.x=s.l.x/2 ∧ s.hh.x=s.h.x/2 ∧ s.h.allCount-s.lh.allCount≤3*(s.l.classCount-s.hh.classCount)+2)

def coverTest (rs : List Row) (start : ℕ) : List Span → Bool
  | [] => decide (65536 ≤ start)
  | s::rest => spanTest rs start s && coverTest rs (s.h.x+1) rest

theorem covered {q a : ℕ} {rs : List Row} (hs : ∀ r ∈ rs, r.sound q a) {start x : ℕ} {sp : List Span}
    (hc : coverTest rs start sp) (hl : start≤x) (hx : x<65536) :
    rank primeTest x - rank primeTest (x/2) ≤ 3*(rank (qual q a) x - rank (qual q a) (x/2))+2 := by
  induction sp generalizing start with
  | nil => have := of_decide_eq_true hc; omega
  | cons s t ih =>
    obtain ⟨hstep,hrest⟩ := Bool.and_eq_true_iff.mp hc
    by_cases h : x ≤ s.h.x
    · obtain ⟨m1,m2,m3,m4,e1,e2,e3,b⟩ := of_decide_eq_true hstep
      have l : s.l.x≤x := by omega
      have low := Nat.div_le_div_right (c:=2) l
      have high := Nat.div_le_div_right (c:=2) h
      rw [(hs _ m2).1,(hs _ m3).1,(hs _ m1).2,(hs _ m4).2,e2,e3] at b
      have t1 := rank_mono primeTest h; have t2 := rank_mono primeTest low
      have t3 := rank_mono (qual q a) l; have t4 := rank_mono (qual q a) high
      omega
    · exact ih hrest (by omega)

end DyadicAP

namespace DyadicAP.Finite43
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows0 : List Row := [⟨0,0,0⟩,⟨1,0,0⟩,⟨2,1,0⟩,⟨3,2,1⟩,⟨4,2,1⟩,⟨5,3,1⟩,⟨6,3,1⟩,⟨7,4,2⟩,⟨10,4,2⟩,⟨11,5,3⟩,⟨12,5,3⟩,⟨13,6,3⟩,⟨15,6,3⟩,⟨18,7,3⟩,⟨21,8,4⟩,⟨22,8,4⟩,⟨23,9,5⟩,⟨28,9,5⟩,⟨29,10,5⟩,⟨30,10,5⟩,⟨31,11,6⟩,⟨33,11,6⟩,⟨36,11,6⟩,⟨37,12,6⟩,⟨40,12,6⟩,⟨41,13,6⟩,⟨45,14,7⟩,⟨46,14,7⟩,⟨48,15,8⟩,⟨56,16,8⟩,⟨57,16,8⟩,⟨58,16,8⟩,⟨66,18,9⟩,⟨67,19,10⟩,⟨69,19,10⟩,⟨78,21,11⟩,⟨79,22,12⟩,⟨81,22,12⟩,⟨82,22,12⟩,⟨95,24,13⟩,⟨96,24,13⟩,⟨97,25,13⟩,⟨108,28,15⟩,⟨109,29,15⟩,⟨112,29,15⟩,⟨113,30,15⟩,⟨120,30,15⟩,⟨128,31,16⟩,⟨138,33,17⟩,⟨139,34,18⟩,⟨140,34,18⟩,⟨157,37,19⟩,⟨158,37,19⟩,⟨162,37,19⟩,⟨163,38,20⟩,⟨186,42,22⟩,⟨190,42,22⟩,⟨191,43,23⟩,⟨216,47,25⟩,⟨217,47,25⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows1 : List Row := [⟨218,47,25⟩,⟨239,52,28⟩,⟨240,52,28⟩,⟨241,53,28⟩,⟨256,54,29⟩,⟨280,59,31⟩,⟨281,60,31⟩,⟨316,65,34⟩,⟨317,66,34⟩,⟨325,66,34⟩,⟨326,66,34⟩,⟨363,72,37⟩,⟨372,73,38⟩,⟨373,74,38⟩,⟨384,76,40⟩,⟨408,79,40⟩,⟨409,80,40⟩,⟨432,83,42⟩,⟨433,84,42⟩,⟨460,88,44⟩,⟨461,89,44⟩,⟨478,91,46⟩,⟨479,92,47⟩,⟨512,97,51⟩,⟨524,99,52⟩,⟨562,102,53⟩,⟨563,103,54⟩,⟨606,110,57⟩,⟨607,111,58⟩,⟨633,115,60⟩,⟨634,115,60⟩,⟨640,115,60⟩,⟨690,124,64⟩,⟨691,125,65⟩,⟨726,128,66⟩,⟨727,129,67⟩,⟨768,135,70⟩,⟨785,137,70⟩,⟨817,141,72⟩,⟨818,141,72⟩,⟨880,151,77⟩,⟨881,152,77⟩,⟨896,154,79⟩,⟨921,157,82⟩,⟨922,157,82⟩,⟨1014,170,87⟩,⟨1024,172,88⟩,⟨1048,175,90⟩,⟨1049,176,90⟩,⟨1152,190,97⟩,⟨1153,191,97⟩,⟨1213,198,100⟩,⟨1214,198,100⟩,⟨1280,207,104⟩,⟨1308,214,108⟩,⟨1381,221,111⟩,⟨1382,221,111⟩,⟨1408,222,112⟩,⟨1488,236,121⟩,⟨1489,237,121⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows2 : List Row := [⟨1536,242,125⟩,⟨1570,247,128⟩,⟨1571,248,129⟩,⟨1664,261,135⟩,⟨1694,264,136⟩,⟨1761,274,140⟩,⟨1762,274,140⟩,⟨1792,278,142⟩,⟨1920,293,150⟩,⟨1932,294,151⟩,⟨1933,295,151⟩,⟨2028,307,158⟩,⟨2029,308,158⟩,⟨2048,309,159⟩,⟨2176,326,166⟩,⟨2223,331,169⟩,⟨2304,342,174⟩,⟨2305,342,174⟩,⟨2306,342,174⟩,⟨2432,360,183⟩,⟨2542,371,189⟩,⟨2543,372,190⟩,⟨2560,375,191⟩,⟨2616,379,193⟩,⟨2617,380,193⟩,⟨2688,390,199⟩,⟨2816,409,207⟩,⟨2891,418,212⟩,⟨2944,424,215⟩,⟨2977,429,217⟩,⟨2978,429,217⟩,⟨3072,439,222⟩,⟨3200,452,229⟩,⟨3299,463,234⟩,⟨3328,468,237⟩,⟨3388,476,242⟩,⟨3389,477,242⟩,⟨3456,482,244⟩,⟨3584,502,255⟩,⟨3712,518,262⟩,⟨3744,522,265⟩,⟨3840,532,269⟩,⟨3865,536,272⟩,⟨3866,536,272⟩,⟨3968,549,280⟩,⟨4096,564,287⟩,⟨4224,578,294⟩,⟨4269,585,297⟩,⟨4352,594,301⟩,⟨4446,603,304⟩,⟨4447,604,305⟩,⟨4480,607,307⟩,⟨4608,623,316⟩,⟨4736,639,324⟩,⟨4864,651,330⟩,⟨4870,651,330⟩,⟨4871,652,331⟩,⟨4992,667,338⟩,⟨5085,679,345⟩,⟨5086,679,345⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows3 : List Row := [⟨5120,685,349⟩,⟨5248,697,355⟩,⟨5376,708,360⟩,⟨5504,727,370⟩,⟨5535,732,374⟩,⟨5632,739,377⟩,⟨5760,757,384⟩,⟨5782,758,385⟩,⟨5783,759,386⟩,⟨5888,775,394⟩,⟨6016,785,401⟩,⟨6144,801,408⟩,⟨6272,816,416⟩,⟨6322,822,419⟩,⟨6323,823,420⟩,⟨6400,834,424⟩,⟨6528,843,427⟩,⟨6598,852,431⟩,⟨6599,853,432⟩,⟨6656,857,434⟩,⟨6784,873,441⟩,⟨6912,889,451⟩,⟨7040,905,460⟩,⟨7168,916,466⟩,⟨7242,925,470⟩,⟨7243,926,471⟩,⟨7296,929,473⟩,⟨7424,941,477⟩,⟨7488,948,480⟩,⟨7489,949,480⟩,⟨7552,958,484⟩,⟨7680,973,491⟩,⟨7808,987,498⟩,⟨7936,1002,505⟩,⟨8064,1013,510⟩,⟨8192,1028,518⟩,⟨8240,1034,520⟩,⟨8320,1044,525⟩,⟨8448,1057,532⟩,⟨8538,1064,534⟩,⟨8539,1065,535⟩,⟨8576,1068,537⟩,⟨8704,1084,543⟩,⟨8832,1100,553⟩,⟨8960,1113,559⟩,⟨9088,1127,567⟩,⟨9216,1142,574⟩,⟨9344,1157,581⟩,⟨9390,1160,582⟩,⟨9391,1161,583⟩,⟨9472,1173,589⟩,⟨9600,1184,596⟩,⟨9728,1199,602⟩,⟨9741,1201,603⟩,⟨9742,1201,603⟩,⟨9856,1215,611⟩,⟨9984,1229,619⟩,⟨10112,1242,627⟩,⟨10240,1254,633⟩,⟨10368,1271,641⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows4 : List Row := [⟨10496,1283,647⟩,⟨10624,1295,652⟩,⟨10738,1309,662⟩,⟨10739,1310,663⟩,⟨10752,1310,663⟩,⟨10880,1322,669⟩,⟨11008,1336,676⟩,⟨11070,1341,679⟩,⟨11071,1342,680⟩,⟨11136,1349,684⟩,⟨11264,1362,689⟩,⟨11392,1374,695⟩,⟨11520,1389,706⟩,⟨11648,1399,710⟩,⟨11776,1409,714⟩,⟨11904,1426,724⟩,⟨12032,1440,732⟩,⟨12160,1455,737⟩,⟨12258,1465,743⟩,⟨12288,1469,744⟩,⟨12416,1482,749⟩,⟨12544,1498,757⟩,⟨12645,1510,761⟩,⟨12646,1510,761⟩,⟨12672,1514,764⟩,⟨12800,1526,770⟩,⟨12928,1540,776⟩,⟨13056,1555,783⟩,⟨13184,1569,793⟩,⟨13312,1580,798⟩,⟨13440,1592,804⟩,⟨13568,1605,810⟩,⟨13696,1619,816⟩,⟨13824,1633,823⟩,⟨13952,1648,830⟩,⟨14028,1654,834⟩,⟨14080,1659,836⟩,⟨14208,1671,842⟩,⟨14336,1681,847⟩,⟨14464,1696,855⟩,⟨14485,1697,856⟩,⟨14486,1697,856⟩,⟨14592,1709,862⟩,⟨14720,1722,866⟩,⟨14848,1739,877⟩,⟨14976,1753,886⟩,⟨15104,1764,890⟩,⟨15232,1777,896⟩,⟨15360,1794,905⟩,⟨15488,1808,912⟩,⟨15616,1820,918⟩,⟨15744,1836,928⟩,⟨15872,1848,934⟩,⟨16000,1862,941⟩,⟨16029,1864,942⟩,⟨16128,1877,949⟩,⟨16256,1889,954⟩,⟨16384,1900,958⟩,⟨16480,1909,962⟩,⟨16481,1910,962⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows5 : List Row := [⟨16512,1912,963⟩,⟨16640,1924,970⟩,⟨16768,1938,977⟩,⟨16896,1948,985⟩,⟨17024,1962,993⟩,⟨17152,1975,998⟩,⟨17280,1986,1006⟩,⟨17408,2002,1013⟩,⟨17536,2016,1021⟩,⟨17664,2029,1028⟩,⟨17792,2042,1033⟩,⟨17920,2053,1041⟩,⟨18048,2068,1048⟩,⟨18176,2082,1053⟩,⟨18252,2091,1058⟩,⟨18253,2092,1058⟩,⟨18304,2097,1059⟩,⟨18432,2110,1065⟩,⟨18560,2125,1071⟩,⟨18688,2133,1075⟩,⟨18781,2142,1079⟩,⟨18782,2142,1079⟩,⟨18816,2146,1081⟩,⟨18944,2154,1086⟩,⟨19072,2165,1091⟩,⟨19200,2176,1096⟩,⟨19328,2190,1103⟩,⟨19456,2205,1110⟩,⟨19584,2222,1119⟩,⟨19712,2231,1122⟩,⟨19840,2243,1128⟩,⟨19968,2257,1134⟩,⟨20096,2271,1142⟩,⟨20224,2286,1148⟩,⟨20352,2298,1153⟩,⟨20480,2312,1160⟩,⟨20608,2323,1166⟩,⟨20736,2334,1173⟩,⟨20823,2344,1178⟩,⟨20864,2346,1178⟩,⟨20992,2360,1187⟩,⟨21120,2373,1194⟩,⟨21248,2388,1203⟩,⟨21376,2397,1207⟩,⟨21477,2407,1213⟩,⟨21478,2407,1213⟩,⟨21504,2413,1217⟩,⟨21632,2429,1223⟩,⟨21760,2441,1228⟩,⟨21888,2455,1237⟩,⟨22016,2466,1241⟩,⟨22144,2482,1251⟩,⟨22272,2493,1257⟩,⟨22400,2507,1265⟩,⟨22528,2517,1268⟩,⟨22656,2531,1276⟩,⟨22784,2546,1283⟩,⟨22912,2557,1289⟩,⟨23040,2571,1295⟩,⟨23168,2585,1304⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows6 : List Row := [⟨23296,2597,1309⟩,⟨23424,2608,1314⟩,⟨23552,2618,1319⟩,⟨23680,2635,1327⟩,⟨23753,2642,1331⟩,⟨23808,2647,1332⟩,⟨23936,2663,1339⟩,⟨24064,2676,1344⟩,⟨24192,2692,1351⟩,⟨24320,2701,1356⟩,⟨24448,2714,1364⟩,⟨24516,2719,1365⟩,⟨24517,2720,1365⟩,⟨24576,2725,1369⟩,⟨24704,2735,1376⟩,⟨24832,2745,1379⟩,⟨24960,2757,1386⟩,⟨25088,2769,1391⟩,⟨25216,2781,1397⟩,⟨25344,2795,1404⟩,⟨25472,2810,1412⟩,⟨25600,2818,1415⟩,⟨25728,2832,1421⟩,⟨25856,2845,1428⟩,⟨25984,2858,1435⟩,⟨26112,2870,1441⟩,⟨26240,2883,1446⟩,⟨26368,2896,1451⟩,⟨26496,2909,1459⟩,⟨26624,2918,1461⟩,⟨26752,2936,1469⟩,⟨26880,2948,1474⟩,⟨27008,2961,1481⟩,⟨27016,2962,1482⟩,⟨27017,2963,1482⟩,⟨27136,2975,1490⟩,⟨27264,2984,1496⟩,⟨27392,2993,1500⟩,⟨27520,3005,1505⟩,⟨27648,3016,1512⟩,⟨27776,3031,1518⟩,⟨27904,3045,1527⟩,⟨28032,3059,1535⟩,⟨28056,3060,1536⟩,⟨28057,3061,1536⟩,⟨28160,3070,1541⟩,⟨28288,3080,1547⟩,⟨28416,3092,1553⟩,⟨28544,3104,1557⟩,⟨28672,3124,1569⟩,⟨28800,3136,1576⟩,⟨28928,3149,1583⟩,⟨29056,3159,1586⟩,⟨29184,3172,1593⟩,⟨29312,3185,1601⟩,⟨29440,3199,1610⟩,⟨29568,3208,1615⟩,⟨29696,3221,1621⟩,⟨29824,3230,1625⟩,⟨29952,3242,1631⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows7 : List Row := [⟨30080,3251,1637⟩,⟨30208,3267,1643⟩,⟨30336,3279,1650⟩,⟨30464,3288,1656⟩,⟨30592,3301,1660⟩,⟨30720,3314,1665⟩,⟨30848,3325,1669⟩,⟨30858,3327,1670⟩,⟨30859,3328,1671⟩,⟨30976,3338,1675⟩,⟨31104,3350,1682⟩,⟨31232,3365,1691⟩,⟨31360,3380,1698⟩,⟨31488,3388,1701⟩,⟨31616,3401,1708⟩,⟨31744,3414,1716⟩,⟨31872,3423,1721⟩,⟨32000,3432,1726⟩,⟨32058,3438,1729⟩,⟨32059,3439,1730⟩,⟨32128,3447,1734⟩,⟨32256,3459,1740⟩,⟨32384,3476,1747⟩,⟨32512,3489,1755⟩,⟨32640,3503,1761⟩,⟨32767,3512,1765⟩,⟨32768,3512,1765⟩,⟨32896,3525,1773⟩,⟨33024,3540,1780⟩,⟨33152,3553,1786⟩,⟨33280,3562,1793⟩,⟨33408,3577,1801⟩,⟨33536,3590,1805⟩,⟨33664,3607,1812⟩,⟨33792,3619,1818⟩,⟨33920,3631,1824⟩,⟨34048,3642,1830⟩,⟨34176,3652,1835⟩,⟨34304,3666,1842⟩,⟨34432,3678,1847⟩,⟨34560,3692,1855⟩,⟨34688,3705,1864⟩,⟨34816,3716,1870⟩,⟨34944,3728,1877⟩,⟨35072,3738,1882⟩,⟨35200,3751,1888⟩,⟨35328,3764,1896⟩,⟨35456,3776,1902⟩,⟨35584,3788,1907⟩,⟨35712,3795,1910⟩,⟨35840,3808,1917⟩,⟨35968,3819,1925⟩,⟨36096,3833,1931⟩,⟨36224,3844,1936⟩,⟨36352,3857,1942⟩,⟨36480,3868,1946⟩,⟨36505,3870,1946⟩,⟨36506,3870,1946⟩,⟨36608,3882,1956⟩,⟨36736,3894,1960⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows8 : List Row := [⟨36864,3908,1966⟩,⟨36992,3922,1975⟩,⟨37120,3934,1979⟩,⟨37248,3945,1986⟩,⟨37376,3958,1989⟩,⟨37504,3969,1994⟩,⟨37632,3985,2003⟩,⟨37760,3995,2008⟩,⟨37888,4006,2015⟩,⟨38016,4018,2022⟩,⟨38144,4025,2026⟩,⟨38272,4038,2031⟩,⟨38400,4052,2037⟩,⟨38528,4059,2040⟩,⟨38656,4072,2046⟩,⟨38784,4087,2054⟩,⟨38912,4098,2061⟩,⟨39040,4109,2066⟩,⟨39168,4124,2074⟩,⟨39296,4136,2079⟩,⟨39424,4150,2086⟩,⟨39552,4161,2093⟩,⟨39680,4172,2102⟩,⟨39808,4183,2108⟩,⟨39936,4197,2114⟩,⟨40064,4209,2120⟩,⟨40192,4222,2127⟩,⟨40320,4231,2129⟩,⟨40448,4240,2134⟩,⟨40576,4252,2144⟩,⟨40704,4263,2149⟩,⟨40832,4275,2157⟩,⟨40960,4288,2164⟩,⟨41088,4300,2169⟩,⟨41216,4314,2174⟩,⟨41344,4326,2179⟩,⟨41472,4337,2185⟩,⟨41600,4349,2192⟩,⟨41646,4356,2195⟩,⟨41647,4357,2196⟩,⟨41728,4363,2200⟩,⟨41856,4375,2204⟩,⟨41984,4391,2213⟩,⟨42112,4403,2219⟩,⟨42240,4417,2226⟩,⟨42368,4428,2232⟩,⟨42496,4446,2242⟩,⟨42624,4455,2245⟩,⟨42752,4471,2253⟩,⟨42880,4483,2258⟩,⟨43008,4495,2264⟩,⟨43136,4506,2269⟩,⟨43264,4515,2273⟩,⟨43392,4523,2279⟩,⟨43520,4535,2286⟩,⟨43648,4547,2291⟩,⟨43776,4557,2295⟩,⟨43904,4568,2299⟩,⟨44032,4583,2305⟩,⟨44160,4596,2313⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows9 : List Row := [⟨44288,4611,2320⟩,⟨44416,4618,2323⟩,⟨44544,4631,2329⟩,⟨44672,4643,2335⟩,⟨44800,4656,2340⟩,⟨44928,4668,2348⟩,⟨45056,4678,2355⟩,⟨45184,4690,2361⟩,⟨45312,4700,2366⟩,⟨45440,4714,2371⟩,⟨45568,4723,2374⟩,⟨45696,4735,2380⟩,⟨45824,4746,2386⟩,⟨45952,4756,2390⟩,⟨46080,4767,2395⟩,⟨46208,4780,2403⟩,⟨46336,4791,2408⟩,⟨46464,4802,2414⟩,⟨46592,4815,2422⟩,⟨46720,4827,2430⟩,⟨46848,4840,2439⟩,⟨46976,4849,2441⟩,⟨47104,4858,2444⟩,⟨47232,4870,2450⟩,⟨47360,4883,2456⟩,⟨47488,4893,2462⟩,⟨47506,4896,2463⟩,⟨47507,4897,2464⟩,⟨47616,4908,2469⟩,⟨47744,4923,2475⟩,⟨47872,4934,2480⟩,⟨48000,4946,2486⟩,⟨48128,4956,2490⟩,⟨48256,4966,2496⟩,⟨48384,4977,2502⟩,⟨48512,4990,2507⟩,⟨48640,5002,2515⟩,⟨48768,5014,2520⟩,⟨48896,5029,2528⟩,⟨49024,5038,2533⟩,⟨49152,5051,2538⟩,⟨49280,5065,2544⟩,⟨49408,5075,2550⟩,⟨49536,5089,2557⟩,⟨49664,5100,2563⟩,⟨49792,5113,2570⟩,⟨49920,5124,2578⟩,⟨50048,5137,2585⟩,⟨50176,5152,2593⟩,⟨50304,5162,2599⟩,⟨50432,5175,2606⟩,⟨50560,5186,2612⟩,⟨50688,5196,2620⟩,⟨50816,5204,2623⟩,⟨50944,5216,2627⟩,⟨51072,5229,2634⟩,⟨51200,5239,2637⟩,⟨51328,5249,2643⟩,⟨51456,5265,2651⟩,⟨51584,5279,2658⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows10 : List Row := [⟨51712,5291,2666⟩,⟨51840,5304,2672⟩,⟨51968,5315,2676⟩,⟨52096,5327,2681⟩,⟨52224,5339,2687⟩,⟨52352,5349,2690⟩,⟨52480,5358,2694⟩,⟨52608,5371,2700⟩,⟨52736,5384,2707⟩,⟨52864,5394,2711⟩,⟨52992,5407,2718⟩,⟨53120,5420,2723⟩,⟨53248,5432,2727⟩,⟨53376,5442,2733⟩,⟨53504,5453,2738⟩,⟨53632,5466,2744⟩,⟨53760,5477,2749⟩,⟨53888,5489,2754⟩,⟨54016,5503,2763⟩,⟨54033,5503,2763⟩,⟨54034,5503,2763⟩,⟨54144,5512,2767⟩,⟨54272,5520,2771⟩,⟨54400,5532,2779⟩,⟨54528,5548,2784⟩,⟨54656,5562,2792⟩,⟨54784,5573,2798⟩,⟨54912,5582,2802⟩,⟨55040,5593,2806⟩,⟨55168,5605,2812⟩,⟨55296,5616,2818⟩,⟨55424,5627,2824⟩,⟨55552,5637,2828⟩,⟨55680,5650,2835⟩,⟨55808,5662,2841⟩,⟨55936,5679,2848⟩,⟨56064,5688,2852⟩,⟨56192,5700,2859⟩,⟨56320,5711,2865⟩,⟨56448,5722,2869⟩,⟨56576,5737,2876⟩,⟨56704,5749,2883⟩,⟨56832,5763,2891⟩,⟨56960,5777,2896⟩,⟨57088,5788,2901⟩,⟨57216,5802,2910⟩,⟨57344,5814,2917⟩,⟨57472,5825,2922⟩,⟨57600,5835,2928⟩,⟨57728,5848,2932⟩,⟨57856,5862,2939⟩,⟨57984,5872,2944⟩,⟨58112,5885,2951⟩,⟨58240,5900,2958⟩,⟨58368,5908,2962⟩,⟨58496,5922,2969⟩,⟨58624,5932,2974⟩,⟨58752,5943,2980⟩,⟨58880,5949,2984⟩,⟨59008,5963,2990⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def rows11 : List Row := [⟨59136,5979,2998⟩,⟨59264,5993,3006⟩,⟨59392,6003,3009⟩,⟨59520,6018,3016⟩,⟨59648,6028,3020⟩,⟨59776,6042,3030⟩,⟨59904,6050,3035⟩,⟨60032,6060,3038⟩,⟨60160,6073,3044⟩,⟨60288,6083,3049⟩,⟨60416,6094,3052⟩,⟨60544,6104,3056⟩,⟨60672,6116,3062⟩,⟨60800,6129,3068⟩,⟨60928,6141,3074⟩,⟨61056,6151,3080⟩,⟨61184,6160,3083⟩,⟨61312,6168,3088⟩,⟨61440,6179,3094⟩,⟨61568,6194,3104⟩,⟨61696,6208,3112⟩,⟨61717,6210,3113⟩,⟨61718,6210,3113⟩,⟨61824,6217,3116⟩,⟨61952,6226,3120⟩,⟨62080,6240,3129⟩,⟨62208,6253,3136⟩,⟨62336,6263,3142⟩,⟨62464,6270,3147⟩,⟨62592,6283,3153⟩,⟨62720,6294,3159⟩,⟨62848,6304,3165⟩,⟨62976,6316,3170⟩,⟨63104,6328,3177⟩,⟨63232,6336,3182⟩,⟨63360,6348,3187⟩,⟨63488,6363,3195⟩,⟨63616,6377,3202⟩,⟨63744,6393,3211⟩,⟨63872,6406,3216⟩,⟨64000,6413,3217⟩,⟨64128,6424,3223⟩,⟨64256,6434,3228⟩,⟨64384,6444,3234⟩,⟨64512,6453,3240⟩,⟨64640,6465,3244⟩,⟨64768,6474,3249⟩,⟨64896,6485,3254⟩,⟨65024,6495,3259⟩,⟨65152,6510,3267⟩,⟨65280,6521,3274⟩,⟨65408,6532,3279⟩,⟨65535,6542,3284⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def table := rows0 ++ (rows1 ++ (rows2 ++ (rows3 ++ (rows4 ++ (rows5 ++ (rows6 ++ (rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11)))))))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def windows : List Span := [⟨⟨0,0,0⟩,⟨3,2,1⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩,⟨⟨4,2,1⟩,⟨6,3,1⟩,⟨2,1,0⟩,⟨3,2,1⟩⟩,⟨⟨7,4,2⟩,⟨10,4,2⟩,⟨3,2,1⟩,⟨5,3,1⟩⟩,⟨⟨11,5,3⟩,⟨12,5,3⟩,⟨5,3,1⟩,⟨6,3,1⟩⟩,⟨⟨13,6,3⟩,⟨21,8,4⟩,⟨6,3,1⟩,⟨10,4,2⟩⟩,⟨⟨22,8,4⟩,⟨30,10,5⟩,⟨11,5,3⟩,⟨15,6,3⟩⟩,⟨⟨31,11,6⟩,⟨36,11,6⟩,⟨15,6,3⟩,⟨18,7,3⟩⟩,⟨⟨37,12,6⟩,⟨45,14,7⟩,⟨18,7,3⟩,⟨22,8,4⟩⟩,⟨⟨46,14,7⟩,⟨57,16,8⟩,⟨23,9,5⟩,⟨28,9,5⟩⟩,⟨⟨58,16,8⟩,⟨66,18,9⟩,⟨29,10,5⟩,⟨33,11,6⟩⟩,⟨⟨67,19,10⟩,⟨81,22,12⟩,⟨33,11,6⟩,⟨40,12,6⟩⟩,⟨⟨82,22,12⟩,⟨96,24,13⟩,⟨41,13,6⟩,⟨48,15,8⟩⟩,⟨⟨97,25,13⟩,⟨112,29,15⟩,⟨48,15,8⟩,⟨56,16,8⟩⟩,⟨⟨113,30,15⟩,⟨138,33,17⟩,⟨56,16,8⟩,⟨69,19,10⟩⟩,⟨⟨139,34,18⟩,⟨157,37,19⟩,⟨69,19,10⟩,⟨78,21,11⟩⟩,⟨⟨158,37,19⟩,⟨190,42,22⟩,⟨79,22,12⟩,⟨95,24,13⟩⟩,⟨⟨191,43,23⟩,⟨217,47,25⟩,⟨95,24,13⟩,⟨108,28,15⟩⟩,⟨⟨218,47,25⟩,⟨240,52,28⟩,⟨109,29,15⟩,⟨120,30,15⟩⟩,⟨⟨241,53,28⟩,⟨280,59,31⟩,⟨120,30,15⟩,⟨140,34,18⟩⟩,⟨⟨281,60,31⟩,⟨325,66,34⟩,⟨140,34,18⟩,⟨162,37,19⟩⟩,⟨⟨326,66,34⟩,⟨372,73,38⟩,⟨163,38,20⟩,⟨186,42,22⟩⟩,⟨⟨373,74,38⟩,⟨432,83,42⟩,⟨186,42,22⟩,⟨216,47,25⟩⟩,⟨⟨433,84,42⟩,⟨478,91,46⟩,⟨216,47,25⟩,⟨239,52,28⟩⟩,⟨⟨479,92,47⟩,⟨562,102,53⟩,⟨239,52,28⟩,⟨281,60,31⟩⟩,⟨⟨563,103,54⟩,⟨633,115,60⟩,⟨281,60,31⟩,⟨316,65,34⟩⟩,⟨⟨634,115,60⟩,⟨726,128,66⟩,⟨317,66,34⟩,⟨363,72,37⟩⟩,⟨⟨727,129,67⟩,⟨817,141,72⟩,⟨363,72,37⟩,⟨408,79,40⟩⟩,⟨⟨818,141,72⟩,⟨921,157,82⟩,⟨409,80,40⟩,⟨460,88,44⟩⟩,⟨⟨922,157,82⟩,⟨1048,175,90⟩,⟨461,89,44⟩,⟨524,99,52⟩⟩,⟨⟨1049,176,90⟩,⟨1213,198,100⟩,⟨524,99,52⟩,⟨606,110,57⟩⟩,⟨⟨1214,198,100⟩,⟨1381,221,111⟩,⟨607,111,58⟩,⟨690,124,64⟩⟩,⟨⟨1382,221,111⟩,⟨1570,247,128⟩,⟨691,125,65⟩,⟨785,137,70⟩⟩,⟨⟨1571,248,129⟩,⟨1761,274,140⟩,⟨785,137,70⟩,⟨880,151,77⟩⟩,⟨⟨1762,274,140⟩,⟨2028,307,158⟩,⟨881,152,77⟩,⟨1014,170,87⟩⟩,⟨⟨2029,308,158⟩,⟨2305,342,174⟩,⟨1014,170,87⟩,⟨1152,190,97⟩⟩,⟨⟨2306,342,174⟩,⟨2616,379,193⟩,⟨1153,191,97⟩,⟨1308,214,108⟩⟩,⟨⟨2617,380,193⟩,⟨2977,429,217⟩,⟨1308,214,108⟩,⟨1488,236,121⟩⟩,⟨⟨2978,429,217⟩,⟨3388,476,242⟩,⟨1489,237,121⟩,⟨1694,264,136⟩⟩,⟨⟨3389,477,242⟩,⟨3865,536,272⟩,⟨1694,264,136⟩,⟨1932,294,151⟩⟩,⟨⟨3866,536,272⟩,⟨4446,603,304⟩,⟨1933,295,151⟩,⟨2223,331,169⟩⟩,⟨⟨4447,604,305⟩,⟨5085,679,345⟩,⟨2223,331,169⟩,⟨2542,371,189⟩⟩,⟨⟨5086,679,345⟩,⟨5782,758,385⟩,⟨2543,372,190⟩,⟨2891,418,212⟩⟩,⟨⟨5783,759,386⟩,⟨6598,852,431⟩,⟨2891,418,212⟩,⟨3299,463,234⟩⟩,⟨⟨6599,853,432⟩,⟨7488,948,480⟩,⟨3299,463,234⟩,⟨3744,522,265⟩⟩,⟨⟨7489,949,480⟩,⟨8538,1064,534⟩,⟨3744,522,265⟩,⟨4269,585,297⟩⟩,⟨⟨8539,1065,535⟩,⟨9741,1201,603⟩,⟨4269,585,297⟩,⟨4870,651,330⟩⟩,⟨⟨9742,1201,603⟩,⟨11070,1341,679⟩,⟨4871,652,331⟩,⟨5535,732,374⟩⟩,⟨⟨11071,1342,680⟩,⟨12645,1510,761⟩,⟨5535,732,374⟩,⟨6322,822,419⟩⟩,⟨⟨12646,1510,761⟩,⟨14485,1697,856⟩,⟨6323,823,420⟩,⟨7242,925,470⟩⟩,⟨⟨14486,1697,856⟩,⟨16480,1909,962⟩,⟨7243,926,471⟩,⟨8240,1034,520⟩⟩,⟨⟨16481,1910,962⟩,⟨18781,2142,1079⟩,⟨8240,1034,520⟩,⟨9390,1160,582⟩⟩,⟨⟨18782,2142,1079⟩,⟨21477,2407,1213⟩,⟨9391,1161,583⟩,⟨10738,1309,662⟩⟩,⟨⟨21478,2407,1213⟩,⟨24516,2719,1365⟩,⟨10739,1310,663⟩,⟨12258,1465,743⟩⟩,⟨⟨24517,2720,1365⟩,⟨28056,3060,1536⟩,⟨12258,1465,743⟩,⟨14028,1654,834⟩⟩,⟨⟨28057,3061,1536⟩,⟨32058,3438,1729⟩,⟨14028,1654,834⟩,⟨16029,1864,942⟩⟩,⟨⟨32059,3439,1730⟩,⟨36505,3870,1946⟩,⟨16029,1864,942⟩,⟨18252,2091,1058⟩⟩,⟨⟨36506,3870,1946⟩,⟨41646,4356,2195⟩,⟨18253,2092,1058⟩,⟨20823,2344,1178⟩⟩,⟨⟨41647,4357,2196⟩,⟨47506,4896,2463⟩,⟨20823,2344,1178⟩,⟨23753,2642,1331⟩⟩,⟨⟨47507,4897,2464⟩,⟨54033,5503,2763⟩,⟨23753,2642,1331⟩,⟨27016,2962,1482⟩⟩,⟨⟨54034,5503,2763⟩,⟨61717,6210,3113⟩,⟨27017,2963,1482⟩,⟨30858,3327,1670⟩⟩,⟨⟨61718,6210,3113⟩,⟨65535,6542,3284⟩,⟨30859,3328,1671⟩,⟨32767,3512,1765⟩⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block0 : rowChain 4 3 ⟨0,0,0⟩ rows0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block1 : rowChain 4 3 ⟨217,47,25⟩ rows1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block2 : rowChain 4 3 ⟨1489,237,121⟩ rows2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block3 : rowChain 4 3 ⟨5086,679,345⟩ rows3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block4 : rowChain 4 3 ⟨10368,1271,641⟩ rows4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block5 : rowChain 4 3 ⟨16481,1910,962⟩ rows5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block6 : rowChain 4 3 ⟨23168,2585,1304⟩ rows6 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block7 : rowChain 4 3 ⟨29952,3242,1631⟩ rows7 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block8 : rowChain 4 3 ⟨36736,3894,1960⟩ rows8 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block9 : rowChain 4 3 ⟨44160,4596,2313⟩ rows9 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block10 : rowChain 4 3 ⟨51584,5279,2658⟩ rows10 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block11 : rowChain 4 3 ⟨59008,5963,2990⟩ rows11 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem good : ∀ r ∈ table, r.sound 4 3 := by
  have h0 := rows_sound (l:=⟨0,0,0⟩) (by simp [Row.sound, rank]) block0
  have p1 : (⟨217,47,25⟩ : Row).sound 4 3 := h0 _ (by decide +kernel)
  have h1 := rows_sound (l:=⟨217,47,25⟩) p1 block1
  have p2 : (⟨1489,237,121⟩ : Row).sound 4 3 := h1 _ (by decide +kernel)
  have h2 := rows_sound (l:=⟨1489,237,121⟩) p2 block2
  have p3 : (⟨5086,679,345⟩ : Row).sound 4 3 := h2 _ (by decide +kernel)
  have h3 := rows_sound (l:=⟨5086,679,345⟩) p3 block3
  have p4 : (⟨10368,1271,641⟩ : Row).sound 4 3 := h3 _ (by decide +kernel)
  have h4 := rows_sound (l:=⟨10368,1271,641⟩) p4 block4
  have p5 : (⟨16481,1910,962⟩ : Row).sound 4 3 := h4 _ (by decide +kernel)
  have h5 := rows_sound (l:=⟨16481,1910,962⟩) p5 block5
  have p6 : (⟨23168,2585,1304⟩ : Row).sound 4 3 := h5 _ (by decide +kernel)
  have h6 := rows_sound (l:=⟨23168,2585,1304⟩) p6 block6
  have p7 : (⟨29952,3242,1631⟩ : Row).sound 4 3 := h6 _ (by decide +kernel)
  have h7 := rows_sound (l:=⟨29952,3242,1631⟩) p7 block7
  have p8 : (⟨36736,3894,1960⟩ : Row).sound 4 3 := h7 _ (by decide +kernel)
  have h8 := rows_sound (l:=⟨36736,3894,1960⟩) p8 block8
  have p9 : (⟨44160,4596,2313⟩ : Row).sound 4 3 := h8 _ (by decide +kernel)
  have h9 := rows_sound (l:=⟨44160,4596,2313⟩) p9 block9
  have p10 : (⟨51584,5279,2658⟩ : Row).sound 4 3 := h9 _ (by decide +kernel)
  have h10 := rows_sound (l:=⟨51584,5279,2658⟩) p10 block10
  have p11 : (⟨59008,5963,2990⟩ : Row).sound 4 3 := h10 _ (by decide +kernel)
  have h11 := rows_sound (l:=⟨59008,5963,2990⟩) p11 block11
  intro r hr
  simp only [table,List.mem_append] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h
  · exact h0 r h
  · exact h1 r h
  · exact h2 r h
  · exact h3 r h
  · exact h4 r h
  · exact h5 r h
  · exact h6 r h
  · exact h7 r h
  · exact h8 r h
  · exact h9 r h
  · exact h10 r h
  · exact h11 r h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem cover : coverTest table 0 windows := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem bound {x : ℕ} (hx : x<65536) :
  rank primeTest x - rank primeTest (x/2) ≤ 3*(rank (qual 4 3) x - rank (qual 4 3) (x/2))+2 :=
  covered good cover (Nat.zero_le _) hx
end DyadicAP.Finite43

open Finset
namespace ProgressionEstimate
open DyadicAP

def SmallCertificate (a : ℕ) := ∀ {x : ℕ}, x<65536 →
  rank primeTest x - rank primeTest (x/2) ≤ 3*(rank (qual 4 a) x - rank (qual 4 a) (x/2))+2

theorem small_balance {a X : ℕ} (H : SmallCertificate a) (hx : X<65536) :
  (allSet X).card ≤ 3*(classSet X a).card+2 := by
  have hI : ((Ioc (X/2) X).filter (fun n => primeTest n)) = allSet X := by
    ext n; simp only [allSet,mem_filter,mem_Ioc]; constructor
    · rintro ⟨hb,hp⟩; exact ⟨hb,(primeTest_spec (by omega : n≤65536)).mp hp⟩
    · rintro ⟨hb,hp⟩; exact ⟨hb,(primeTest_spec (by omega : n≤65536)).mpr hp⟩
  have hA : ((Ioc (X/2) X).filter (fun n => qual 4 a n)) = classSet X a := by
    rw [class_eq]; ext n
    simp only [mem_filter,mem_Ioc,qual,Bool.and_eq_true_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨hb,hp,ha⟩; exact ⟨hb,(primeTest_spec (by omega : n≤65536)).mp hp,ha⟩
    · rintro ⟨hb,hp,ha⟩; exact ⟨hb,(primeTest_spec (by omega : n≤65536)).mpr hp,ha⟩
  have h1 := rank_interval primeTest (Nat.div_le_self X 2)
  have h2 := rank_interval (qual 4 a) (Nat.div_le_self X 2)
  rw [hI] at h1; rw [hA] at h2
  have h := H hx; omega

noncomputable def ordinaryThreshold (m : ℕ) := sInf {r : ℕ | ∀ x : ℕ, r≤x → m≤(allSet x).card}

theorem threshold_bound {a : ℕ} (hs : SmallCertificate a)
    (hl : ∀ {X : ℕ}, 65536≤X → (allSet X).card ≤ 3*(classSet X a).card)
    (he : ∀ m : ℕ, ∃ R : ℕ, ∀ X : ℕ, R≤X → m≤(classSet X a).card)
    (n x : ℕ) (hx : ordinaryThreshold (3*n)≤x) : n≤(classSet x a).card := by
  obtain ⟨r,hr⟩ := he (3*n)
  have existsR : ({r : ℕ | ∀ y, r≤y → 3*n≤(allSet y).card} : Set ℕ).Nonempty := by
    refine ⟨r,?_⟩; intro y hy
    rw [all_eq (a:=a)]; exact (hr y hy).trans (Nat.le_add_right _ _)
  have h : 3*n≤(allSet x).card := Nat.sInf_mem existsR x hx
  by_cases small : x<65536
  · have := small_balance hs small; omega
  · have := hl (by omega : 65536≤x); omega
end ProgressionEstimate

open Finset
namespace ProgressionEstimate
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_0 : ∀ j : Fin 64, raw (0+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_64 : ∀ j : Fin 64, raw (64+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_128 : ∀ j : Fin 64, raw (128+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_192 : ∀ j : Fin 64, raw (192+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_256 : ∀ j : Fin 64, raw (256+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_320 : ∀ j : Fin 64, raw (320+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_384 : ∀ j : Fin 64, raw (384+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_448 : ∀ j : Fin 64, raw (448+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_512 : ∀ j : Fin 64, raw (512+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_576 : ∀ j : Fin 64, raw (576+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_640 : ∀ j : Fin 64, raw (640+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_704 : ∀ j : Fin 64, raw (704+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_768 : ∀ j : Fin 64, raw (768+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_832 : ∀ j : Fin 64, raw (832+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_896 : ∀ j : Fin 64, raw (896+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_960 : ∀ j : Fin 64, raw (960+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1024 : ∀ j : Fin 64, raw (1024+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1088 : ∀ j : Fin 64, raw (1088+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1152 : ∀ j : Fin 64, raw (1152+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1216 : ∀ j : Fin 64, raw (1216+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1280 : ∀ j : Fin 64, raw (1280+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1344 : ∀ j : Fin 64, raw (1344+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1408 : ∀ j : Fin 64, raw (1408+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1472 : ∀ j : Fin 64, raw (1472+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1536 : ∀ j : Fin 64, raw (1536+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1600 : ∀ j : Fin 64, raw (1600+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1664 : ∀ j : Fin 64, raw (1664+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1728 : ∀ j : Fin 64, raw (1728+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1792 : ∀ j : Fin 64, raw (1792+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1856 : ∀ j : Fin 64, raw (1856+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1920 : ∀ j : Fin 64, raw (1920+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_1984 : ∀ j : Fin 64, raw (1984+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2048 : ∀ j : Fin 64, raw (2048+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2112 : ∀ j : Fin 64, raw (2112+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2176 : ∀ j : Fin 64, raw (2176+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2240 : ∀ j : Fin 64, raw (2240+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2304 : ∀ j : Fin 64, raw (2304+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2368 : ∀ j : Fin 64, raw (2368+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2432 : ∀ j : Fin 64, raw (2432+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2496 : ∀ j : Fin 64, raw (2496+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2560 : ∀ j : Fin 64, raw (2560+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2624 : ∀ j : Fin 64, raw (2624+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2688 : ∀ j : Fin 64, raw (2688+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2752 : ∀ j : Fin 64, raw (2752+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2816 : ∀ j : Fin 64, raw (2816+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2880 : ∀ j : Fin 64, raw (2880+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_2944 : ∀ j : Fin 64, raw (2944+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3008 : ∀ j : Fin 64, raw (3008+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3072 : ∀ j : Fin 64, raw (3072+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3136 : ∀ j : Fin 64, raw (3136+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3200 : ∀ j : Fin 64, raw (3200+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3264 : ∀ j : Fin 64, raw (3264+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3328 : ∀ j : Fin 64, raw (3328+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3392 : ∀ j : Fin 64, raw (3392+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3456 : ∀ j : Fin 64, raw (3456+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3520 : ∀ j : Fin 64, raw (3520+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3584 : ∀ j : Fin 64, raw (3584+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3648 : ∀ j : Fin 64, raw (3648+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3712 : ∀ j : Fin 64, raw (3712+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3776 : ∀ j : Fin 64, raw (3776+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3840 : ∀ j : Fin 64, raw (3840+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3904 : ∀ j : Fin 64, raw (3904+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_3968 : ∀ j : Fin 64, raw (3968+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4032 : ∀ j : Fin 64, raw (4032+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4096 : ∀ j : Fin 64, raw (4096+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4160 : ∀ j : Fin 64, raw (4160+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4224 : ∀ j : Fin 64, raw (4224+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4288 : ∀ j : Fin 64, raw (4288+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4352 : ∀ j : Fin 64, raw (4352+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4416 : ∀ j : Fin 64, raw (4416+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4480 : ∀ j : Fin 64, raw (4480+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4544 : ∀ j : Fin 64, raw (4544+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4608 : ∀ j : Fin 64, raw (4608+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4672 : ∀ j : Fin 64, raw (4672+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4736 : ∀ j : Fin 64, raw (4736+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4800 : ∀ j : Fin 64, raw (4800+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4864 : ∀ j : Fin 64, raw (4864+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4928 : ∀ j : Fin 64, raw (4928+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_1_4992 : ∀ j : Fin 9, raw (4992+j.val) 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem bounded_1 {R : ℕ} (h : R<5001) : raw R 1 := by
  by_cases h0 : R < 64
  · have hh := row_1_0 ⟨R-0,by omega⟩
    simpa only [show 0+(R-0)=R by omega] using hh
  by_cases h64 : R < 128
  · have hh := row_1_64 ⟨R-64,by omega⟩
    simpa only [show 64+(R-64)=R by omega] using hh
  by_cases h128 : R < 192
  · have hh := row_1_128 ⟨R-128,by omega⟩
    simpa only [show 128+(R-128)=R by omega] using hh
  by_cases h192 : R < 256
  · have hh := row_1_192 ⟨R-192,by omega⟩
    simpa only [show 192+(R-192)=R by omega] using hh
  by_cases h256 : R < 320
  · have hh := row_1_256 ⟨R-256,by omega⟩
    simpa only [show 256+(R-256)=R by omega] using hh
  by_cases h320 : R < 384
  · have hh := row_1_320 ⟨R-320,by omega⟩
    simpa only [show 320+(R-320)=R by omega] using hh
  by_cases h384 : R < 448
  · have hh := row_1_384 ⟨R-384,by omega⟩
    simpa only [show 384+(R-384)=R by omega] using hh
  by_cases h448 : R < 512
  · have hh := row_1_448 ⟨R-448,by omega⟩
    simpa only [show 448+(R-448)=R by omega] using hh
  by_cases h512 : R < 576
  · have hh := row_1_512 ⟨R-512,by omega⟩
    simpa only [show 512+(R-512)=R by omega] using hh
  by_cases h576 : R < 640
  · have hh := row_1_576 ⟨R-576,by omega⟩
    simpa only [show 576+(R-576)=R by omega] using hh
  by_cases h640 : R < 704
  · have hh := row_1_640 ⟨R-640,by omega⟩
    simpa only [show 640+(R-640)=R by omega] using hh
  by_cases h704 : R < 768
  · have hh := row_1_704 ⟨R-704,by omega⟩
    simpa only [show 704+(R-704)=R by omega] using hh
  by_cases h768 : R < 832
  · have hh := row_1_768 ⟨R-768,by omega⟩
    simpa only [show 768+(R-768)=R by omega] using hh
  by_cases h832 : R < 896
  · have hh := row_1_832 ⟨R-832,by omega⟩
    simpa only [show 832+(R-832)=R by omega] using hh
  by_cases h896 : R < 960
  · have hh := row_1_896 ⟨R-896,by omega⟩
    simpa only [show 896+(R-896)=R by omega] using hh
  by_cases h960 : R < 1024
  · have hh := row_1_960 ⟨R-960,by omega⟩
    simpa only [show 960+(R-960)=R by omega] using hh
  by_cases h1024 : R < 1088
  · have hh := row_1_1024 ⟨R-1024,by omega⟩
    simpa only [show 1024+(R-1024)=R by omega] using hh
  by_cases h1088 : R < 1152
  · have hh := row_1_1088 ⟨R-1088,by omega⟩
    simpa only [show 1088+(R-1088)=R by omega] using hh
  by_cases h1152 : R < 1216
  · have hh := row_1_1152 ⟨R-1152,by omega⟩
    simpa only [show 1152+(R-1152)=R by omega] using hh
  by_cases h1216 : R < 1280
  · have hh := row_1_1216 ⟨R-1216,by omega⟩
    simpa only [show 1216+(R-1216)=R by omega] using hh
  by_cases h1280 : R < 1344
  · have hh := row_1_1280 ⟨R-1280,by omega⟩
    simpa only [show 1280+(R-1280)=R by omega] using hh
  by_cases h1344 : R < 1408
  · have hh := row_1_1344 ⟨R-1344,by omega⟩
    simpa only [show 1344+(R-1344)=R by omega] using hh
  by_cases h1408 : R < 1472
  · have hh := row_1_1408 ⟨R-1408,by omega⟩
    simpa only [show 1408+(R-1408)=R by omega] using hh
  by_cases h1472 : R < 1536
  · have hh := row_1_1472 ⟨R-1472,by omega⟩
    simpa only [show 1472+(R-1472)=R by omega] using hh
  by_cases h1536 : R < 1600
  · have hh := row_1_1536 ⟨R-1536,by omega⟩
    simpa only [show 1536+(R-1536)=R by omega] using hh
  by_cases h1600 : R < 1664
  · have hh := row_1_1600 ⟨R-1600,by omega⟩
    simpa only [show 1600+(R-1600)=R by omega] using hh
  by_cases h1664 : R < 1728
  · have hh := row_1_1664 ⟨R-1664,by omega⟩
    simpa only [show 1664+(R-1664)=R by omega] using hh
  by_cases h1728 : R < 1792
  · have hh := row_1_1728 ⟨R-1728,by omega⟩
    simpa only [show 1728+(R-1728)=R by omega] using hh
  by_cases h1792 : R < 1856
  · have hh := row_1_1792 ⟨R-1792,by omega⟩
    simpa only [show 1792+(R-1792)=R by omega] using hh
  by_cases h1856 : R < 1920
  · have hh := row_1_1856 ⟨R-1856,by omega⟩
    simpa only [show 1856+(R-1856)=R by omega] using hh
  by_cases h1920 : R < 1984
  · have hh := row_1_1920 ⟨R-1920,by omega⟩
    simpa only [show 1920+(R-1920)=R by omega] using hh
  by_cases h1984 : R < 2048
  · have hh := row_1_1984 ⟨R-1984,by omega⟩
    simpa only [show 1984+(R-1984)=R by omega] using hh
  by_cases h2048 : R < 2112
  · have hh := row_1_2048 ⟨R-2048,by omega⟩
    simpa only [show 2048+(R-2048)=R by omega] using hh
  by_cases h2112 : R < 2176
  · have hh := row_1_2112 ⟨R-2112,by omega⟩
    simpa only [show 2112+(R-2112)=R by omega] using hh
  by_cases h2176 : R < 2240
  · have hh := row_1_2176 ⟨R-2176,by omega⟩
    simpa only [show 2176+(R-2176)=R by omega] using hh
  by_cases h2240 : R < 2304
  · have hh := row_1_2240 ⟨R-2240,by omega⟩
    simpa only [show 2240+(R-2240)=R by omega] using hh
  by_cases h2304 : R < 2368
  · have hh := row_1_2304 ⟨R-2304,by omega⟩
    simpa only [show 2304+(R-2304)=R by omega] using hh
  by_cases h2368 : R < 2432
  · have hh := row_1_2368 ⟨R-2368,by omega⟩
    simpa only [show 2368+(R-2368)=R by omega] using hh
  by_cases h2432 : R < 2496
  · have hh := row_1_2432 ⟨R-2432,by omega⟩
    simpa only [show 2432+(R-2432)=R by omega] using hh
  by_cases h2496 : R < 2560
  · have hh := row_1_2496 ⟨R-2496,by omega⟩
    simpa only [show 2496+(R-2496)=R by omega] using hh
  by_cases h2560 : R < 2624
  · have hh := row_1_2560 ⟨R-2560,by omega⟩
    simpa only [show 2560+(R-2560)=R by omega] using hh
  by_cases h2624 : R < 2688
  · have hh := row_1_2624 ⟨R-2624,by omega⟩
    simpa only [show 2624+(R-2624)=R by omega] using hh
  by_cases h2688 : R < 2752
  · have hh := row_1_2688 ⟨R-2688,by omega⟩
    simpa only [show 2688+(R-2688)=R by omega] using hh
  by_cases h2752 : R < 2816
  · have hh := row_1_2752 ⟨R-2752,by omega⟩
    simpa only [show 2752+(R-2752)=R by omega] using hh
  by_cases h2816 : R < 2880
  · have hh := row_1_2816 ⟨R-2816,by omega⟩
    simpa only [show 2816+(R-2816)=R by omega] using hh
  by_cases h2880 : R < 2944
  · have hh := row_1_2880 ⟨R-2880,by omega⟩
    simpa only [show 2880+(R-2880)=R by omega] using hh
  by_cases h2944 : R < 3008
  · have hh := row_1_2944 ⟨R-2944,by omega⟩
    simpa only [show 2944+(R-2944)=R by omega] using hh
  by_cases h3008 : R < 3072
  · have hh := row_1_3008 ⟨R-3008,by omega⟩
    simpa only [show 3008+(R-3008)=R by omega] using hh
  by_cases h3072 : R < 3136
  · have hh := row_1_3072 ⟨R-3072,by omega⟩
    simpa only [show 3072+(R-3072)=R by omega] using hh
  by_cases h3136 : R < 3200
  · have hh := row_1_3136 ⟨R-3136,by omega⟩
    simpa only [show 3136+(R-3136)=R by omega] using hh
  by_cases h3200 : R < 3264
  · have hh := row_1_3200 ⟨R-3200,by omega⟩
    simpa only [show 3200+(R-3200)=R by omega] using hh
  by_cases h3264 : R < 3328
  · have hh := row_1_3264 ⟨R-3264,by omega⟩
    simpa only [show 3264+(R-3264)=R by omega] using hh
  by_cases h3328 : R < 3392
  · have hh := row_1_3328 ⟨R-3328,by omega⟩
    simpa only [show 3328+(R-3328)=R by omega] using hh
  by_cases h3392 : R < 3456
  · have hh := row_1_3392 ⟨R-3392,by omega⟩
    simpa only [show 3392+(R-3392)=R by omega] using hh
  by_cases h3456 : R < 3520
  · have hh := row_1_3456 ⟨R-3456,by omega⟩
    simpa only [show 3456+(R-3456)=R by omega] using hh
  by_cases h3520 : R < 3584
  · have hh := row_1_3520 ⟨R-3520,by omega⟩
    simpa only [show 3520+(R-3520)=R by omega] using hh
  by_cases h3584 : R < 3648
  · have hh := row_1_3584 ⟨R-3584,by omega⟩
    simpa only [show 3584+(R-3584)=R by omega] using hh
  by_cases h3648 : R < 3712
  · have hh := row_1_3648 ⟨R-3648,by omega⟩
    simpa only [show 3648+(R-3648)=R by omega] using hh
  by_cases h3712 : R < 3776
  · have hh := row_1_3712 ⟨R-3712,by omega⟩
    simpa only [show 3712+(R-3712)=R by omega] using hh
  by_cases h3776 : R < 3840
  · have hh := row_1_3776 ⟨R-3776,by omega⟩
    simpa only [show 3776+(R-3776)=R by omega] using hh
  by_cases h3840 : R < 3904
  · have hh := row_1_3840 ⟨R-3840,by omega⟩
    simpa only [show 3840+(R-3840)=R by omega] using hh
  by_cases h3904 : R < 3968
  · have hh := row_1_3904 ⟨R-3904,by omega⟩
    simpa only [show 3904+(R-3904)=R by omega] using hh
  by_cases h3968 : R < 4032
  · have hh := row_1_3968 ⟨R-3968,by omega⟩
    simpa only [show 3968+(R-3968)=R by omega] using hh
  by_cases h4032 : R < 4096
  · have hh := row_1_4032 ⟨R-4032,by omega⟩
    simpa only [show 4032+(R-4032)=R by omega] using hh
  by_cases h4096 : R < 4160
  · have hh := row_1_4096 ⟨R-4096,by omega⟩
    simpa only [show 4096+(R-4096)=R by omega] using hh
  by_cases h4160 : R < 4224
  · have hh := row_1_4160 ⟨R-4160,by omega⟩
    simpa only [show 4160+(R-4160)=R by omega] using hh
  by_cases h4224 : R < 4288
  · have hh := row_1_4224 ⟨R-4224,by omega⟩
    simpa only [show 4224+(R-4224)=R by omega] using hh
  by_cases h4288 : R < 4352
  · have hh := row_1_4288 ⟨R-4288,by omega⟩
    simpa only [show 4288+(R-4288)=R by omega] using hh
  by_cases h4352 : R < 4416
  · have hh := row_1_4352 ⟨R-4352,by omega⟩
    simpa only [show 4352+(R-4352)=R by omega] using hh
  by_cases h4416 : R < 4480
  · have hh := row_1_4416 ⟨R-4416,by omega⟩
    simpa only [show 4416+(R-4416)=R by omega] using hh
  by_cases h4480 : R < 4544
  · have hh := row_1_4480 ⟨R-4480,by omega⟩
    simpa only [show 4480+(R-4480)=R by omega] using hh
  by_cases h4544 : R < 4608
  · have hh := row_1_4544 ⟨R-4544,by omega⟩
    simpa only [show 4544+(R-4544)=R by omega] using hh
  by_cases h4608 : R < 4672
  · have hh := row_1_4608 ⟨R-4608,by omega⟩
    simpa only [show 4608+(R-4608)=R by omega] using hh
  by_cases h4672 : R < 4736
  · have hh := row_1_4672 ⟨R-4672,by omega⟩
    simpa only [show 4672+(R-4672)=R by omega] using hh
  by_cases h4736 : R < 4800
  · have hh := row_1_4736 ⟨R-4736,by omega⟩
    simpa only [show 4736+(R-4736)=R by omega] using hh
  by_cases h4800 : R < 4864
  · have hh := row_1_4800 ⟨R-4800,by omega⟩
    simpa only [show 4800+(R-4800)=R by omega] using hh
  by_cases h4864 : R < 4928
  · have hh := row_1_4864 ⟨R-4864,by omega⟩
    simpa only [show 4864+(R-4864)=R by omega] using hh
  by_cases h4928 : R < 4992
  · have hh := row_1_4928 ⟨R-4928,by omega⟩
    simpa only [show 4928+(R-4928)=R by omega] using hh
  have hh := row_1_4992 ⟨R-4992,by omega⟩
  simpa only [show 4992+(R-4992)=R by omega] using hh
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_0 : ∀ j : Fin 64, raw (0+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_64 : ∀ j : Fin 64, raw (64+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_128 : ∀ j : Fin 64, raw (128+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_192 : ∀ j : Fin 64, raw (192+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_256 : ∀ j : Fin 64, raw (256+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_320 : ∀ j : Fin 64, raw (320+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_384 : ∀ j : Fin 64, raw (384+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_448 : ∀ j : Fin 64, raw (448+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_512 : ∀ j : Fin 64, raw (512+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_576 : ∀ j : Fin 64, raw (576+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_640 : ∀ j : Fin 64, raw (640+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_704 : ∀ j : Fin 64, raw (704+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_768 : ∀ j : Fin 64, raw (768+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_832 : ∀ j : Fin 64, raw (832+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_896 : ∀ j : Fin 64, raw (896+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_960 : ∀ j : Fin 64, raw (960+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1024 : ∀ j : Fin 64, raw (1024+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1088 : ∀ j : Fin 64, raw (1088+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1152 : ∀ j : Fin 64, raw (1152+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1216 : ∀ j : Fin 64, raw (1216+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1280 : ∀ j : Fin 64, raw (1280+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1344 : ∀ j : Fin 64, raw (1344+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1408 : ∀ j : Fin 64, raw (1408+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1472 : ∀ j : Fin 64, raw (1472+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1536 : ∀ j : Fin 64, raw (1536+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1600 : ∀ j : Fin 64, raw (1600+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1664 : ∀ j : Fin 64, raw (1664+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1728 : ∀ j : Fin 64, raw (1728+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1792 : ∀ j : Fin 64, raw (1792+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1856 : ∀ j : Fin 64, raw (1856+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1920 : ∀ j : Fin 64, raw (1920+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_1984 : ∀ j : Fin 64, raw (1984+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2048 : ∀ j : Fin 64, raw (2048+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2112 : ∀ j : Fin 64, raw (2112+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2176 : ∀ j : Fin 64, raw (2176+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2240 : ∀ j : Fin 64, raw (2240+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2304 : ∀ j : Fin 64, raw (2304+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2368 : ∀ j : Fin 64, raw (2368+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2432 : ∀ j : Fin 64, raw (2432+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2496 : ∀ j : Fin 64, raw (2496+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2560 : ∀ j : Fin 64, raw (2560+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2624 : ∀ j : Fin 64, raw (2624+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2688 : ∀ j : Fin 64, raw (2688+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2752 : ∀ j : Fin 64, raw (2752+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2816 : ∀ j : Fin 64, raw (2816+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2880 : ∀ j : Fin 64, raw (2880+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_2944 : ∀ j : Fin 64, raw (2944+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3008 : ∀ j : Fin 64, raw (3008+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3072 : ∀ j : Fin 64, raw (3072+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3136 : ∀ j : Fin 64, raw (3136+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3200 : ∀ j : Fin 64, raw (3200+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3264 : ∀ j : Fin 64, raw (3264+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3328 : ∀ j : Fin 64, raw (3328+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3392 : ∀ j : Fin 64, raw (3392+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3456 : ∀ j : Fin 64, raw (3456+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3520 : ∀ j : Fin 64, raw (3520+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3584 : ∀ j : Fin 64, raw (3584+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3648 : ∀ j : Fin 64, raw (3648+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3712 : ∀ j : Fin 64, raw (3712+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3776 : ∀ j : Fin 64, raw (3776+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3840 : ∀ j : Fin 64, raw (3840+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3904 : ∀ j : Fin 64, raw (3904+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_3968 : ∀ j : Fin 64, raw (3968+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4032 : ∀ j : Fin 64, raw (4032+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4096 : ∀ j : Fin 64, raw (4096+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4160 : ∀ j : Fin 64, raw (4160+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4224 : ∀ j : Fin 64, raw (4224+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4288 : ∀ j : Fin 64, raw (4288+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4352 : ∀ j : Fin 64, raw (4352+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4416 : ∀ j : Fin 64, raw (4416+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4480 : ∀ j : Fin 64, raw (4480+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4544 : ∀ j : Fin 64, raw (4544+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4608 : ∀ j : Fin 64, raw (4608+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4672 : ∀ j : Fin 64, raw (4672+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4736 : ∀ j : Fin 64, raw (4736+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4800 : ∀ j : Fin 64, raw (4800+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4864 : ∀ j : Fin 64, raw (4864+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4928 : ∀ j : Fin 64, raw (4928+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem row_3_4992 : ∀ j : Fin 9, raw (4992+j.val) 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem bounded_3 {R : ℕ} (h : R<5001) : raw R 3 := by
  by_cases h0 : R < 64
  · have hh := row_3_0 ⟨R-0,by omega⟩
    simpa only [show 0+(R-0)=R by omega] using hh
  by_cases h64 : R < 128
  · have hh := row_3_64 ⟨R-64,by omega⟩
    simpa only [show 64+(R-64)=R by omega] using hh
  by_cases h128 : R < 192
  · have hh := row_3_128 ⟨R-128,by omega⟩
    simpa only [show 128+(R-128)=R by omega] using hh
  by_cases h192 : R < 256
  · have hh := row_3_192 ⟨R-192,by omega⟩
    simpa only [show 192+(R-192)=R by omega] using hh
  by_cases h256 : R < 320
  · have hh := row_3_256 ⟨R-256,by omega⟩
    simpa only [show 256+(R-256)=R by omega] using hh
  by_cases h320 : R < 384
  · have hh := row_3_320 ⟨R-320,by omega⟩
    simpa only [show 320+(R-320)=R by omega] using hh
  by_cases h384 : R < 448
  · have hh := row_3_384 ⟨R-384,by omega⟩
    simpa only [show 384+(R-384)=R by omega] using hh
  by_cases h448 : R < 512
  · have hh := row_3_448 ⟨R-448,by omega⟩
    simpa only [show 448+(R-448)=R by omega] using hh
  by_cases h512 : R < 576
  · have hh := row_3_512 ⟨R-512,by omega⟩
    simpa only [show 512+(R-512)=R by omega] using hh
  by_cases h576 : R < 640
  · have hh := row_3_576 ⟨R-576,by omega⟩
    simpa only [show 576+(R-576)=R by omega] using hh
  by_cases h640 : R < 704
  · have hh := row_3_640 ⟨R-640,by omega⟩
    simpa only [show 640+(R-640)=R by omega] using hh
  by_cases h704 : R < 768
  · have hh := row_3_704 ⟨R-704,by omega⟩
    simpa only [show 704+(R-704)=R by omega] using hh
  by_cases h768 : R < 832
  · have hh := row_3_768 ⟨R-768,by omega⟩
    simpa only [show 768+(R-768)=R by omega] using hh
  by_cases h832 : R < 896
  · have hh := row_3_832 ⟨R-832,by omega⟩
    simpa only [show 832+(R-832)=R by omega] using hh
  by_cases h896 : R < 960
  · have hh := row_3_896 ⟨R-896,by omega⟩
    simpa only [show 896+(R-896)=R by omega] using hh
  by_cases h960 : R < 1024
  · have hh := row_3_960 ⟨R-960,by omega⟩
    simpa only [show 960+(R-960)=R by omega] using hh
  by_cases h1024 : R < 1088
  · have hh := row_3_1024 ⟨R-1024,by omega⟩
    simpa only [show 1024+(R-1024)=R by omega] using hh
  by_cases h1088 : R < 1152
  · have hh := row_3_1088 ⟨R-1088,by omega⟩
    simpa only [show 1088+(R-1088)=R by omega] using hh
  by_cases h1152 : R < 1216
  · have hh := row_3_1152 ⟨R-1152,by omega⟩
    simpa only [show 1152+(R-1152)=R by omega] using hh
  by_cases h1216 : R < 1280
  · have hh := row_3_1216 ⟨R-1216,by omega⟩
    simpa only [show 1216+(R-1216)=R by omega] using hh
  by_cases h1280 : R < 1344
  · have hh := row_3_1280 ⟨R-1280,by omega⟩
    simpa only [show 1280+(R-1280)=R by omega] using hh
  by_cases h1344 : R < 1408
  · have hh := row_3_1344 ⟨R-1344,by omega⟩
    simpa only [show 1344+(R-1344)=R by omega] using hh
  by_cases h1408 : R < 1472
  · have hh := row_3_1408 ⟨R-1408,by omega⟩
    simpa only [show 1408+(R-1408)=R by omega] using hh
  by_cases h1472 : R < 1536
  · have hh := row_3_1472 ⟨R-1472,by omega⟩
    simpa only [show 1472+(R-1472)=R by omega] using hh
  by_cases h1536 : R < 1600
  · have hh := row_3_1536 ⟨R-1536,by omega⟩
    simpa only [show 1536+(R-1536)=R by omega] using hh
  by_cases h1600 : R < 1664
  · have hh := row_3_1600 ⟨R-1600,by omega⟩
    simpa only [show 1600+(R-1600)=R by omega] using hh
  by_cases h1664 : R < 1728
  · have hh := row_3_1664 ⟨R-1664,by omega⟩
    simpa only [show 1664+(R-1664)=R by omega] using hh
  by_cases h1728 : R < 1792
  · have hh := row_3_1728 ⟨R-1728,by omega⟩
    simpa only [show 1728+(R-1728)=R by omega] using hh
  by_cases h1792 : R < 1856
  · have hh := row_3_1792 ⟨R-1792,by omega⟩
    simpa only [show 1792+(R-1792)=R by omega] using hh
  by_cases h1856 : R < 1920
  · have hh := row_3_1856 ⟨R-1856,by omega⟩
    simpa only [show 1856+(R-1856)=R by omega] using hh
  by_cases h1920 : R < 1984
  · have hh := row_3_1920 ⟨R-1920,by omega⟩
    simpa only [show 1920+(R-1920)=R by omega] using hh
  by_cases h1984 : R < 2048
  · have hh := row_3_1984 ⟨R-1984,by omega⟩
    simpa only [show 1984+(R-1984)=R by omega] using hh
  by_cases h2048 : R < 2112
  · have hh := row_3_2048 ⟨R-2048,by omega⟩
    simpa only [show 2048+(R-2048)=R by omega] using hh
  by_cases h2112 : R < 2176
  · have hh := row_3_2112 ⟨R-2112,by omega⟩
    simpa only [show 2112+(R-2112)=R by omega] using hh
  by_cases h2176 : R < 2240
  · have hh := row_3_2176 ⟨R-2176,by omega⟩
    simpa only [show 2176+(R-2176)=R by omega] using hh
  by_cases h2240 : R < 2304
  · have hh := row_3_2240 ⟨R-2240,by omega⟩
    simpa only [show 2240+(R-2240)=R by omega] using hh
  by_cases h2304 : R < 2368
  · have hh := row_3_2304 ⟨R-2304,by omega⟩
    simpa only [show 2304+(R-2304)=R by omega] using hh
  by_cases h2368 : R < 2432
  · have hh := row_3_2368 ⟨R-2368,by omega⟩
    simpa only [show 2368+(R-2368)=R by omega] using hh
  by_cases h2432 : R < 2496
  · have hh := row_3_2432 ⟨R-2432,by omega⟩
    simpa only [show 2432+(R-2432)=R by omega] using hh
  by_cases h2496 : R < 2560
  · have hh := row_3_2496 ⟨R-2496,by omega⟩
    simpa only [show 2496+(R-2496)=R by omega] using hh
  by_cases h2560 : R < 2624
  · have hh := row_3_2560 ⟨R-2560,by omega⟩
    simpa only [show 2560+(R-2560)=R by omega] using hh
  by_cases h2624 : R < 2688
  · have hh := row_3_2624 ⟨R-2624,by omega⟩
    simpa only [show 2624+(R-2624)=R by omega] using hh
  by_cases h2688 : R < 2752
  · have hh := row_3_2688 ⟨R-2688,by omega⟩
    simpa only [show 2688+(R-2688)=R by omega] using hh
  by_cases h2752 : R < 2816
  · have hh := row_3_2752 ⟨R-2752,by omega⟩
    simpa only [show 2752+(R-2752)=R by omega] using hh
  by_cases h2816 : R < 2880
  · have hh := row_3_2816 ⟨R-2816,by omega⟩
    simpa only [show 2816+(R-2816)=R by omega] using hh
  by_cases h2880 : R < 2944
  · have hh := row_3_2880 ⟨R-2880,by omega⟩
    simpa only [show 2880+(R-2880)=R by omega] using hh
  by_cases h2944 : R < 3008
  · have hh := row_3_2944 ⟨R-2944,by omega⟩
    simpa only [show 2944+(R-2944)=R by omega] using hh
  by_cases h3008 : R < 3072
  · have hh := row_3_3008 ⟨R-3008,by omega⟩
    simpa only [show 3008+(R-3008)=R by omega] using hh
  by_cases h3072 : R < 3136
  · have hh := row_3_3072 ⟨R-3072,by omega⟩
    simpa only [show 3072+(R-3072)=R by omega] using hh
  by_cases h3136 : R < 3200
  · have hh := row_3_3136 ⟨R-3136,by omega⟩
    simpa only [show 3136+(R-3136)=R by omega] using hh
  by_cases h3200 : R < 3264
  · have hh := row_3_3200 ⟨R-3200,by omega⟩
    simpa only [show 3200+(R-3200)=R by omega] using hh
  by_cases h3264 : R < 3328
  · have hh := row_3_3264 ⟨R-3264,by omega⟩
    simpa only [show 3264+(R-3264)=R by omega] using hh
  by_cases h3328 : R < 3392
  · have hh := row_3_3328 ⟨R-3328,by omega⟩
    simpa only [show 3328+(R-3328)=R by omega] using hh
  by_cases h3392 : R < 3456
  · have hh := row_3_3392 ⟨R-3392,by omega⟩
    simpa only [show 3392+(R-3392)=R by omega] using hh
  by_cases h3456 : R < 3520
  · have hh := row_3_3456 ⟨R-3456,by omega⟩
    simpa only [show 3456+(R-3456)=R by omega] using hh
  by_cases h3520 : R < 3584
  · have hh := row_3_3520 ⟨R-3520,by omega⟩
    simpa only [show 3520+(R-3520)=R by omega] using hh
  by_cases h3584 : R < 3648
  · have hh := row_3_3584 ⟨R-3584,by omega⟩
    simpa only [show 3584+(R-3584)=R by omega] using hh
  by_cases h3648 : R < 3712
  · have hh := row_3_3648 ⟨R-3648,by omega⟩
    simpa only [show 3648+(R-3648)=R by omega] using hh
  by_cases h3712 : R < 3776
  · have hh := row_3_3712 ⟨R-3712,by omega⟩
    simpa only [show 3712+(R-3712)=R by omega] using hh
  by_cases h3776 : R < 3840
  · have hh := row_3_3776 ⟨R-3776,by omega⟩
    simpa only [show 3776+(R-3776)=R by omega] using hh
  by_cases h3840 : R < 3904
  · have hh := row_3_3840 ⟨R-3840,by omega⟩
    simpa only [show 3840+(R-3840)=R by omega] using hh
  by_cases h3904 : R < 3968
  · have hh := row_3_3904 ⟨R-3904,by omega⟩
    simpa only [show 3904+(R-3904)=R by omega] using hh
  by_cases h3968 : R < 4032
  · have hh := row_3_3968 ⟨R-3968,by omega⟩
    simpa only [show 3968+(R-3968)=R by omega] using hh
  by_cases h4032 : R < 4096
  · have hh := row_3_4032 ⟨R-4032,by omega⟩
    simpa only [show 4032+(R-4032)=R by omega] using hh
  by_cases h4096 : R < 4160
  · have hh := row_3_4096 ⟨R-4096,by omega⟩
    simpa only [show 4096+(R-4096)=R by omega] using hh
  by_cases h4160 : R < 4224
  · have hh := row_3_4160 ⟨R-4160,by omega⟩
    simpa only [show 4160+(R-4160)=R by omega] using hh
  by_cases h4224 : R < 4288
  · have hh := row_3_4224 ⟨R-4224,by omega⟩
    simpa only [show 4224+(R-4224)=R by omega] using hh
  by_cases h4288 : R < 4352
  · have hh := row_3_4288 ⟨R-4288,by omega⟩
    simpa only [show 4288+(R-4288)=R by omega] using hh
  by_cases h4352 : R < 4416
  · have hh := row_3_4352 ⟨R-4352,by omega⟩
    simpa only [show 4352+(R-4352)=R by omega] using hh
  by_cases h4416 : R < 4480
  · have hh := row_3_4416 ⟨R-4416,by omega⟩
    simpa only [show 4416+(R-4416)=R by omega] using hh
  by_cases h4480 : R < 4544
  · have hh := row_3_4480 ⟨R-4480,by omega⟩
    simpa only [show 4480+(R-4480)=R by omega] using hh
  by_cases h4544 : R < 4608
  · have hh := row_3_4544 ⟨R-4544,by omega⟩
    simpa only [show 4544+(R-4544)=R by omega] using hh
  by_cases h4608 : R < 4672
  · have hh := row_3_4608 ⟨R-4608,by omega⟩
    simpa only [show 4608+(R-4608)=R by omega] using hh
  by_cases h4672 : R < 4736
  · have hh := row_3_4672 ⟨R-4672,by omega⟩
    simpa only [show 4672+(R-4672)=R by omega] using hh
  by_cases h4736 : R < 4800
  · have hh := row_3_4736 ⟨R-4736,by omega⟩
    simpa only [show 4736+(R-4736)=R by omega] using hh
  by_cases h4800 : R < 4864
  · have hh := row_3_4800 ⟨R-4800,by omega⟩
    simpa only [show 4800+(R-4800)=R by omega] using hh
  by_cases h4864 : R < 4928
  · have hh := row_3_4864 ⟨R-4864,by omega⟩
    simpa only [show 4864+(R-4864)=R by omega] using hh
  by_cases h4928 : R < 4992
  · have hh := row_3_4928 ⟨R-4928,by omega⟩
    simpa only [show 4928+(R-4928)=R by omega] using hh
  have hh := row_3_4992 ⟨R-4992,by omega⟩
  simpa only [show 4992+(R-4992)=R by omega] using hh
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem bounded_kernel {R u : ℕ} (hR : R<5001) (hu : u.Coprime 4) (h : u<4) : raw R u := by
  have units : ∀ a : Fin 4, a.val.Coprime 4 → a.val=1 ∨ a.val=3 := by decide +kernel
  rcases units ⟨u,h⟩ hu with h1|h2
  · change u=1 at h1; subst u; exact bounded_1 hR
  · change u=3 at h2; subst u; exact bounded_3 hR
end ProgressionEstimate

open ProgressionEstimate

private theorem dyadic_threshold (n x : ℕ) (hx : ordinaryThreshold (3*n)≤x) : n≤(classSet x 3).card :=
  threshold_bound (a:=3) DyadicAP.Finite43.bound
    (fun h => large_balance bounded_kernel h (by decide : Nat.Coprime 3 4) (by decide))
    (class_eventually bounded_kernel (by decide : Nat.Coprime 3 4) (by decide)) n x hx

private theorem registry_all (x : ℕ) : OMA.S_oeis_a185007.cnt (fun _ => True) x = (allSet x).card := by
  unfold OMA.S_oeis_a185007.cnt allSet
  congr 1; ext p; simp only [Finset.mem_filter,Finset.mem_Iic,Finset.mem_Ioc,and_true]
  constructor <;> rintro ⟨h,h'⟩
  · exact ⟨⟨by omega,h⟩,h'.1⟩
  · exact ⟨h.2,h',by omega⟩

private theorem registry_class (x : ℕ) : OMA.S_oeis_a185007.cnt (fun p => p%4=3) x = (classSet x 3).card := by
  rw [class_eq]; unfold OMA.S_oeis_a185007.cnt
  congr 1; ext p; simp only [Finset.mem_filter,Finset.mem_Iic,Finset.mem_Ioc]
  constructor
  · rintro ⟨h,hp,hd,hm⟩; exact ⟨⟨by omega,h⟩,hp,hm⟩
  · rintro ⟨⟨hd,h⟩,hp,hm⟩; exact ⟨h,hp,by omega,hm⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a185007.main := by
  intro n _
  apply Nat.sInf_le
  intro x hx
  rw [registry_class]
  apply dyadic_threshold
  simpa only [OMA.S_oeis_a185007.ramanujan,ordinaryThreshold,registry_all] using hx
