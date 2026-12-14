import OMAReductions.R_oeis_a005385_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction oeis-a005385.R1.H2.R1.H2.R1 of step oeis-a005385.R1.H2.R1.H2
-- Credit: @Eloitor

namespace OMA.R_oeis_a005385_R1_H2_R1_H2_R1

/-!
For a prime q in [⌈n/2⌉, n) in the residue class 2 modulo 3, the von Mangoldt
function at 2q+1 detects primality exactly. The lemma positive_iff proves
both directions of the resulting interval criterion.

Expand the von Mangoldt function by Möbius inversion. For d up to the cube
root of n, the congruence d ∣ 2q+1 together with q ≡ 2 mod 3 selects one
reduced class modulo 3d when d is coprime to 6. This motivates the expected
logarithmic weight n/(4 φ(d)) in H2. H1 bounds its coefficient. H3 concerns
the large divisors and retains the difficult cancellation problem.
-/

open OMA.S_oeis_a005385
open Finset
open ArithmeticFunction (moebius vonMangoldt)

/-- A bound for the main term involving only the Möbius function and the totient. -/
def H1 : Prop :=
  ∀ D : ℕ, 1625 ≤ D →
    (∑ d ∈ Icc 1 D with d.Coprime 6,
      (moebius d : ℝ) * Real.log d / Nat.totient d) ≤ -2

/-- Mean error for one reduced residue class per modulus 3d, up to the cube root. -/
def H2 : Prop :=
  ∀ n : ℕ, 2^32 ≤ n →
    let D := Nat.nthRoot 3 n
    let Q := (Ico ((n + 1) / 2) n).filter (fun q => q.Prime ∧ q % 3 = 2)
    Real.log D * (∑ d ∈ Icc 1 D with d.Coprime 6,
      |(∑ q ∈ Q with d ∣ 2*q+1, Real.log q) - (n : ℝ) / 4 / Nat.totient d|) ≤
      (n : ℝ) / 8

/-- A one-sided cancellation estimate for the complementary large divisors. -/
def H3 : Prop :=
  ∀ n : ℕ, 2^32 ≤ n →
    let D := Nat.nthRoot 3 n
    let Q := (Ico ((n + 1) / 2) n).filter (fun q => q.Prime ∧ q % 3 = 2)
    (∑ q ∈ Q, Real.log q *
      ∑ d ∈ (2*q+1).divisors with D < d, (moebius d : ℝ) * Real.log d) ≤
      (n : ℝ) / 4

/-- If 2q+1 = r^k, then (r-1)/2 divides q. The exceptional base 3 is
excluded by the residue class, so no proper prime power contributes. -/
lemma prime_of_power (q : ℕ) (hq : q.Prime) (hr : q % 3 = 2)
    (h : IsPrimePow (2*q+1)) : (2*q+1).Prime := by
  obtain ⟨r, k, hp, hk, he⟩ := (isPrimePow_nat_iff _).mp h
  have hd : r ∣ 2*q+1 := he ▸ dvd_pow_self r hk.ne'
  have ho := hp.eq_two_or_odd.resolve_left (by rintro rfl; omega)
  have ht : r - 1 ∣ 2*q := by
    simpa only [he, Nat.add_sub_cancel] using Nat.sub_one_dvd_pow_sub_one r k
  have hf : 2 * (r / 2) = r - 1 := by omega
  rw [← hf] at ht
  rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ht) with h1 | hq'
  · have : r = 3 := by omega
    subst r
    omega
  · rwa [show 2*q+1 = r by omega]

lemma coprime_six {q : ℕ} (hr : q % 3 = 2) : (2*q+1).Coprime 6 := by
  change (2*q+1).Coprime (2*3)
  apply Nat.coprime_mul_iff_right.mpr
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm⟩

lemma split_weight (D m : ℕ) :
    (∑ d ∈ m.divisors with d ≤ D, (moebius d : ℝ) * Real.log d) +
    (∑ d ∈ m.divisors with D < d, (moebius d : ℝ) * Real.log d) =
    -vonMangoldt m := by
  simp_rw [show ∀ d : ℕ, D < d ↔ ¬d ≤ D from fun _ => not_le.symm]
  rw [sum_filter_add_sum_filter_not]
  exact ArithmeticFunction.sum_moebius_mul_log_eq

/-- Exchange the two sums and remove the moduli divisible by 2 or 3. -/
lemma switch_small (D : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q % 3 = 2) :
    (∑ q ∈ Q, Real.log q *
      ∑ d ∈ (2*q+1).divisors with d ≤ D, (moebius d : ℝ) * Real.log d) =
    ∑ d ∈ Icc 1 D with d.Coprime 6,
      (moebius d : ℝ) * Real.log d * ∑ q ∈ Q with d ∣ 2*q+1, Real.log q := by
  let S := (Icc 1 D).filter (fun d => d.Coprime 6)
  have key (q : ℕ) (hq : q ∈ Q) :
      ((2*q+1).divisors.filter (fun d => d ≤ D)) = S.filter (fun d => d ∣ 2*q+1) := by
    ext d
    simp only [S, mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, hn⟩, hle⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), hle⟩,
        Nat.Coprime.of_dvd_left hd (coprime_six (hQ q hq))⟩, hd⟩
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hd⟩
      exact ⟨⟨hd, by omega⟩, hle⟩
  conv_rhs =>
    arg 2
    ext d
    rw [sum_filter, mul_sum]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro q hq
  rw [key q hq, sum_filter, mul_sum]
  apply sum_congr rfl
  intro d _
  split <;> simp [mul_comm]

/-- Transfer the unweighted progression error to the small-divisor sum. -/
lemma small_bound (D : ℕ) (X : ℝ) (hx : 0 ≤ X) (A : ℕ → ℝ)
    (hm : (∑ d ∈ Icc 1 D with d.Coprime 6,
      (moebius d : ℝ) * Real.log d / Nat.totient d) ≤ -2)
    (he : Real.log D * (∑ d ∈ Icc 1 D with d.Coprime 6,
      |A d - X / 4 / Nat.totient d|) ≤ X / 8) :
    (∑ d ∈ Icc 1 D with d.Coprime 6,
      (moebius d : ℝ) * Real.log d * A d) ≤ -(3 * X / 8) := by
  let S := (Icc 1 D).filter (fun d => d.Coprime 6)
  let w := fun d : ℕ => (moebius d : ℝ) * Real.log d
  have hw (d : ℕ) (hd : d ∈ S) : |w d| ≤ Real.log D := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hl)
    have hmu : |(moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    dsimp only [w]
    rw [abs_mul, abs_of_nonneg hlog]
    exact (mul_le_of_le_one_left hlog hmu).trans
      (Real.log_le_log (by positivity : (0 : ℝ) < d) (by exact_mod_cast hu))
  have hdiff :
      (∑ d ∈ S, w d * A d) - X / 4 * (∑ d ∈ S, w d / Nat.totient d) ≤ X / 8 := by
    apply le_trans _ he
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro d hd
    rw [show w d * A d - X / 4 * (w d / Nat.totient d) =
          w d * (A d - X / 4 / Nat.totient d) by ring]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw d hd) (abs_nonneg _)
  have hmain := mul_le_mul_of_nonneg_left hm (show 0 ≤ X / 4 by positivity)
  change X / 4 * (∑ d ∈ S, w d / Nat.totient d) ≤ _ at hmain
  change (∑ d ∈ S, w d * A d) ≤ _
  linarith

/-- The three estimates give a lower bound with room to spare. -/
theorem weighted_lower (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 2^32 ≤ n) :
    (n : ℝ) / 8 ≤ ∑ q ∈ Ico ((n + 1) / 2) n with q.Prime ∧ q % 3 = 2,
      Real.log q * vonMangoldt (2*q+1) := by
  let D := Nat.nthRoot 3 n
  let Q := (Ico ((n + 1) / 2) n).filter (fun q => q.Prime ∧ q % 3 = 2)
  have hD : 1625 ≤ D := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    (le_trans (by decide : 1625^3 ≤ (2:ℕ)^32) hn)
  have hs := small_bound D n (by positivity)
    (fun d => ∑ q ∈ Q with d ∣ 2*q+1, Real.log q) (h₁ D hD) (h₂ n hn)
  rw [← switch_small D Q (fun _ hq => (mem_filter.mp hq).2.2)] at hs
  have hl := h₃ n hn
  change (∑ q ∈ Q, Real.log q *
    ∑ d ∈ (2*q+1).divisors with D < d, (moebius d : ℝ) * Real.log d) ≤ _ at hl
  have h := add_le_add hs hl
  rw [← sum_add_distrib] at h
  simp_rw [← mul_add, split_weight, mul_neg, sum_neg_distrib] at h
  change (n : ℝ) / 8 ≤ ∑ q ∈ Q, Real.log q * vonMangoldt (2*q+1)
  linarith

/-- Exact positivity criterion, valid even without any estimates. -/
theorem positive_iff (n : ℕ) (hn : 7 ≤ n) :
    (0 < ∑ q ∈ Ico ((n + 1) / 2) n with q.Prime ∧ q % 3 = 2,
      Real.log q * vonMangoldt (2*q+1)) ↔
    ∃ p : ℕ, n < p ∧ p < 2*n ∧ IsSafePrime p := by
  constructor
  · intro h
    by_contra hnone
    apply h.not_ge
    refine sum_nonpos fun q hq => ?_
    obtain ⟨hb, hp, hr⟩ := mem_filter.mp hq
    obtain ⟨hl, hu⟩ := mem_Ico.mp hb
    have hz : ¬ IsPrimePow (2*q+1) := by
      intro hw
      exact hnone ⟨2*q+1, by omega, by omega, prime_of_power q hp hr hw, by simpa using hp⟩
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hz, mul_zero]
  · rintro ⟨p, hl, hu, hp, hq⟩
    let q := (p-1)/2
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    have he : 2*q+1 = p := by dsimp [q]; omega
    have hr : q % 3 = 2 := by
      have hnp : ¬ 3 ∣ p := by
        intro hd
        have := (Nat.dvd_prime hp).mp hd
        omega
      have hnq : ¬ 3 ∣ q := by
        intro hd
        have := (Nat.dvd_prime hq).mp hd
        change 3 = 1 ∨ 3 = q at this
        omega
      omega
    have hlog {a : ℕ} (ha : a.Prime) : 0 < Real.log a :=
      Real.log_pos (by exact_mod_cast ha.one_lt)
    refine sum_pos' (fun a ha => ?_) ⟨q, ?_, ?_⟩
    · exact mul_nonneg (hlog (mem_filter.mp ha).2.1).le ArithmeticFunction.vonMangoldt_nonneg
    · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hq, hr⟩
    · rw [he, ArithmeticFunction.vonMangoldt_apply_prime hp]
      exact mul_pos (hlog hq) (hlog hp)

-- The finite range uses the chain criterion and Lucas certificates of @teamwong111.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/oeis-a005385.R2.lean (via LTS Wiki)

/-- Each successive safe prime covers inputs from the preceding witness up to itself. -/
theorem coverChain (ps : List {p : ℕ // IsSafePrime p}) (lo n : ℕ) (hlo : lo ≤ n)
    (links : (lo :: ps.map Subtype.val).IsChain (fun a b => b < 2 * a))
    (bound : n < (ps.map Subtype.val).getLastD lo) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  induction ps generalizing lo with
  | nil => simp at bound; omega
  | cons p ps ih =>
    obtain ⟨hover, htail⟩ := List.isChain_cons_cons.mp links
    by_cases h : n < p.val
    · exact ⟨p.val, h, by omega, p.property⟩
    · apply ih p.val (by omega) htail
      cases ps <;> exact bound

-- Lucas' criterion needs only two tests when the predecessor has the form 2^k * r
-- with r prime. Each test uses binary modular exponentiation.
theorem prime_of_two_factors {p k r a : ℕ} (hr : r.Prime) (hf : p - 1 = 2 ^ k * r)
    (full : (a : ZMod p) ^ (p - 1) = 1)
    (half : (a : ZMod p) ^ ((p - 1) / 2) ≠ 1)
    (rest : (a : ZMod p) ^ ((p - 1) / r) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) full
  intro d hd hdiv
  rw [hf] at hdiv
  rcases hd.dvd_mul.mp hdiv with h2 | h
  · have he := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h2)
    subst d
    exact half
  · have he := (Nat.prime_dvd_prime_iff_eq hd hr).mp h
    subst d
    exact rest

theorem safe_of_lucas_pair {p q r k a b : ℕ} (hr : r.Prime)
    (hq : q - 1 = 2 ^ k * r) (hp : p = 2 * q + 1)
    (tests :
      (a : ZMod q) ^ (q - 1) = 1 ∧ (a : ZMod q) ^ ((q - 1) / 2) ≠ 1 ∧
      (a : ZMod q) ^ ((q - 1) / r) ≠ 1 ∧
      (b : ZMod p) ^ (p - 1) = 1 ∧ (b : ZMod p) ^ ((p - 1) / 2) ≠ 1 ∧
      (b : ZMod p) ^ ((p - 1) / q) ≠ 1) : IsSafePrime p := by
  obtain ⟨qa, qb, qc, pa, pb, pc⟩ := tests
  have primeQ := prime_of_two_factors hr hq qa qb qc
  have hp' : p - 1 = 2 ^ 1 * q := by omega
  refine ⟨prime_of_two_factors primeQ hp' pa pb pc, ?_⟩
  rwa [show (p - 1) / 2 = q by omega]

lemma safe_7 : IsSafePrime 1619 := by
  constructor <;> norm_num

lemma safe_8 : IsSafePrime 2819 := by
  constructor <;> norm_num

lemma safe_9 : IsSafePrime 5507 := by
  constructor <;> norm_num

lemma safe_10 : IsSafePrime 9587 := by
  constructor <;> norm_num

lemma safe_11 : IsSafePrime 18947 := by
  constructor <;> norm_num

lemma safe_12 : IsSafePrime 33347 := by
  constructor <;> norm_num

lemma safe_13 : IsSafePrime 53699 := by
  constructor <;> norm_num

lemma safe_14 : IsSafePrime 91139 := by
  constructor <;> norm_num

lemma safe_15 : IsSafePrime 165059 := by
  apply safe_of_lucas_pair (q := 82529) (r := 2579) (k := 5) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_16 : IsSafePrime 287747 := by
  apply safe_of_lucas_pair (q := 143873) (r := 281) (k := 9) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_17 : IsSafePrime 502787 := by
  apply safe_of_lucas_pair (q := 251393) (r := 491) (k := 9) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_18 : IsSafePrime 997379 := by
  apply safe_of_lucas_pair (q := 498689) (r := 487) (k := 10) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_19 : IsSafePrime 1918979 := by
  apply safe_of_lucas_pair (q := 959489) (r := 937) (k := 10) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_20 : IsSafePrime 3178499 := by
  apply safe_of_lucas_pair (q := 1589249) (r := 97) (k := 14) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_21 : IsSafePrime 5574659 := by
  apply safe_of_lucas_pair (q := 2787329) (r := 1361) (k := 11) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_22 : IsSafePrime 8953859 := by
  apply safe_of_lucas_pair (q := 4476929) (r := 1093) (k := 12) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_23 : IsSafePrime 14680067 := by
  apply safe_of_lucas_pair (q := 7340033) (r := 7) (k := 20) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_24 : IsSafePrime 22544387 := by
  apply safe_of_lucas_pair (q := 11272193) (r := 43) (k := 18) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_25 : IsSafePrime 36798467 := by
  apply safe_of_lucas_pair (q := 18399233) (r := 1123) (k := 14) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_26 : IsSafePrime 60932099 := by
  apply safe_of_lucas_pair (q := 30466049) (r := 3719) (k := 13) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_27 : IsSafePrime 95289347 := by
  apply safe_of_lucas_pair (q := 47644673) (r := 727) (k := 16) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_28 : IsSafePrime 152797187 := by
  apply safe_of_lucas_pair (q := 76398593) (r := 4663) (k := 14) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_29 : IsSafePrime 255328259 := by
  apply safe_of_lucas_pair (q := 127664129) (r := 487) (k := 18) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_30 : IsSafePrime 490471427 := by
  apply safe_of_lucas_pair (q := 245235713) (r := 1871) (k := 17) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_31 : IsSafePrime 796000259 := by
  apply safe_of_lucas_pair (q := 398000129) (r := 6073) (k := 16) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_32 : IsSafePrime 1320157187 := by
  apply safe_of_lucas_pair (q := 660078593) (r := 1259) (k := 19) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_33 : IsSafePrime 2323644419 := by
  apply safe_of_lucas_pair (q := 1161822209) (r := 277) (k := 22) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_34 : IsSafePrime 4261412867 := by
  apply safe_of_lucas_pair (q := 2130706433) (r := 127) (k := 24) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

lemma safe_35 : IsSafePrime 6903824387 := by
  apply safe_of_lucas_pair (q := 3451912193) (r := 823) (k := 22) (a := 3) (b := 2) (by norm_num) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> reduce_mod_char <;> decide

theorem certified (n : ℕ) (hn : 1150 < n) (hb : n < 2^32) :
    ∃ p : ℕ, n < p ∧ p < 2*n ∧ IsSafePrime p := by
  let ps : List {p : ℕ // IsSafePrime p} :=
    [⟨_, safe_7⟩, ⟨_, safe_8⟩, ⟨_, safe_9⟩, ⟨_, safe_10⟩, ⟨_, safe_11⟩,
     ⟨_, safe_12⟩, ⟨_, safe_13⟩, ⟨_, safe_14⟩, ⟨_, safe_15⟩, ⟨_, safe_16⟩,
     ⟨_, safe_17⟩, ⟨_, safe_18⟩, ⟨_, safe_19⟩, ⟨_, safe_20⟩, ⟨_, safe_21⟩,
     ⟨_, safe_22⟩, ⟨_, safe_23⟩, ⟨_, safe_24⟩, ⟨_, safe_25⟩, ⟨_, safe_26⟩,
     ⟨_, safe_27⟩, ⟨_, safe_28⟩, ⟨_, safe_29⟩, ⟨_, safe_30⟩, ⟨_, safe_31⟩,
     ⟨_, safe_32⟩, ⟨_, safe_33⟩, ⟨_, safe_34⟩, ⟨_, safe_35⟩]
  have hu : n < 6903824387 := by omega
  exact coverChain ps 1151 n hn (by dsimp only [ps]; decide) hu

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005385_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  rcases lt_or_ge n (2^32) with h | h
  · exact certified n hn h
  · apply (positive_iff n (by omega)).mp
    exact lt_of_lt_of_le (by positivity) (weighted_lower h₁ h₂ h₃ n h)

end OMA.R_oeis_a005385_R1_H2_R1_H2_R1
