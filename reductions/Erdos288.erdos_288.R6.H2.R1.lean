import OMAReductions.R_Erdos288_erdos_288_R6
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Reduction Erdos288.erdos_288.R6.H2.R1 of step Erdos288.erdos_288.R6.H2
-- Credit: @Ho2ru

/-!
In the short upper interval, every prime b/2 < p ≤ b forces a term
y = j*p² - p. For each coefficient j, the candidate terms of distinct
such primes are at least b apart. The number of these primes tends to
infinity, so every short upper solution eventually has d above A*b² for
any fixed A. The remaining assumptions treat total sum one and larger sums.
The prime-count estimate uses the central-binomial proof of Bertrand's
postulate and the dyadic prime consequence in Ramanujan's 1919 paper.
https://ramanujan.sirinudi.org/Volumes/published/ram24.html
-/

namespace Erdos288Dyadic

open Finset
open scoped BigOperators

/-- A prime in the upper half of the lower block has a uniquely matched upper term. -/
theorem matches_dyadic_prime {a b c d N p : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = (N : ℚ))
    (ha2 : 2 * a ≤ b) (hshort : 2 * (d - c + 1) < b)
    (hp : p.Prime) (hpLo : b / 2 < p) (hpHi : p ≤ b) :
    ∃ y ∈ Icc c d, p ^ 2 ∣ y + p := by
  have hpMem : p ∈ Icc a b := mem_Icc.mpr ⟨by omega, hpHi⟩
  have singleLower {x : ℕ} (hx : x ∈ Icc a b) (hpX : p ∣ x) : x = p := by
    have hx' := mem_Icc.mp hx
    obtain ⟨k, hk⟩ := hpX
    have hkPos : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp only [this, mul_zero] at hk
      omega
    have hkOne : k = 1 := by
      by_contra h
      have h2 : 2 ≤ k := by omega
      have hle : p * 2 ≤ p * k := Nat.mul_le_mul_left _ h2
      omega
    simpa only [hkOne, mul_one] using hk
  have hasUpper : ∃ y ∈ Icc c d, p ∣ y := by
    by_contra! hnone
    have hU := Erdos288.NL5.PI_sum hp (Icc c d) hnone
    have hLower : ¬ p ∣ (∑ x ∈ (Icc a b).erase p, ((x : ℚ))⁻¹).den := by
      apply Erdos288.NL5.PI_sum hp
      intro x hx hpx
      exact (Finset.ne_of_mem_erase hx) (singleLower (Finset.mem_of_mem_erase hx) hpx)
    have hsum := hS.2.2.2.2
    rw [Erdos288.NL5.H_split hpMem] at hsum
    have hw : ((p : ℚ))⁻¹ =
        (N : ℚ) - (∑ x ∈ (Icc a b).erase p, ((x : ℚ))⁻¹) -
          (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) := by linarith only [hsum]
    have hnon : ¬ p ∣ ((p : ℚ)⁻¹).den := by
      rw [hw]
      exact Erdos288.NL5.PI_sub hp (Erdos288.NL5.PI_sub hp (Erdos288.NL5.PI_nat hp N) hLower) hU
    rw [Rat.inv_natCast_den, if_neg hp.ne_zero] at hnon
    exact hnon dvd_rfl
  obtain ⟨y, hy, hpy⟩ := hasUpper
  obtain ⟨x, hx, hpx, hdiv⟩ := Erdos288.NL5.matching hS hp hy hpy
    (fun z hz hpz => Erdos288.NL5.uniq_of_short hz hy (by omega) hpz hpy)
    (fun x₁ hx₁ x₂ hx₂ hp₁ hp₂ => (singleLower hx₁ hp₁).trans (singleLower hx₂ hp₂).symm)
  refine ⟨y, hy, ?_⟩
  simpa only [singleLower hx hpx, Nat.add_comm] using hdiv

end Erdos288Dyadic

namespace Erdos288Dyadic

open Finset

/-- Equal multipliers place two distinct dyadic prime candidates more than b apart. -/
private theorem multiplier_gap {b p q j x y : ℕ}
    (hp : b / 2 < p) (_hq : b / 2 < q) (hpq : p < q) (hj : 0 < j)
    (hx : x + p = j * p ^ 2) (hy : y + q = j * q ^ 2) :
    x + b ≤ y := by
  have h1 : (1 : ℤ) ≤ (q : ℤ) - p := by omega
  have h2n : b + 1 ≤ p + q := by omega
  have h2 : (b : ℤ) + 1 ≤ (p : ℤ) + q := by exact_mod_cast h2n
  have hjz : (1 : ℤ) ≤ j := by omega
  have hjpq := mul_le_mul_of_nonneg_right hjz (by positivity : (0 : ℤ) ≤ (q : ℤ) + p)
  have h3 : (b : ℤ) ≤ (j : ℤ) * ((q : ℤ) + p) - 1 := by nlinarith only [h2, hjpq]
  have hprod : (b : ℤ) ≤ ((q : ℤ) - p) * ((j : ℤ) * ((q : ℤ) + p) - 1) := by
    calc (b : ℤ) = 1 * b := by ring
      _ ≤ ((q : ℤ) - p) * ((j : ℤ) * ((q : ℤ) + p) - 1) :=
        mul_le_mul h1 h3 (by positivity) (le_trans (by norm_num) h1)
  have hxz : (x : ℤ) + p = (j : ℤ) * (p : ℤ) ^ 2 := by exact_mod_cast hx
  have hyz : (y : ℤ) + q = (j : ℤ) * (q : ℤ) ^ 2 := by exact_mod_cast hy
  have hdiff : (y : ℤ) - x = ((q : ℤ) - p) * ((j : ℤ) * ((q : ℤ) + p) - 1) := by
    linarith only [hxz, hyz, show
      ((q : ℤ) - p) * ((j : ℤ) * ((q : ℤ) + p) - 1) =
      (j : ℤ) * (q : ℤ) ^ 2 - (j : ℤ) * (p : ℤ) ^ 2 - (q : ℤ) + p by ring]
  have hz : (x : ℤ) + b ≤ y := by omega
  exact_mod_cast hz

/-- Every dyadic prime contributes a distinct bounded multiplier. -/
theorem cardinal_bound {A b c d : ℕ}
    (hb : 0 < b) (_hbc : b < c) (hL : d - c < b) (hd : d ≤ A * b ^ 2)
    (matchPrime : ∀ p ∈ (Ioc (b / 2) b).filter Nat.Prime,
      ∃ y ∈ Icc c d, p ^ 2 ∣ y + p) :
    ((Ioc (b / 2) b).filter Nat.Prime).card ≤ 4 * (A + 1) := by
  classical
  let D := (Ioc (b / 2) b).filter Nat.Prime
  have witnesses (p : D) : ∃ y j : ℕ, y ∈ Icc c d ∧
      y + p.val = j * p.val ^ 2 ∧ 0 < j ∧ j ≤ 4 * (A + 1) := by
    obtain ⟨y, hy, j, hEq⟩ := matchPrime p p.property
    have hy' := mem_Icc.mp hy
    have hp := mem_Ioc.mp (mem_filter.mp p.property).1
    have hpos : 0 < p.val := by omega
    have hj : 0 < j := by
      by_contra! hz
      have : j = 0 := by omega
      simp only [this, mul_zero] at hEq
      omega
    have hEq' : y + p.val = j * p.val ^ 2 := hEq.trans (Nat.mul_comm _ _)
    have hbb : b ≤ 2 * p.val := by omega
    have h4 : b ^ 2 ≤ 4 * p.val ^ 2 := by
      have hm := Nat.mul_le_mul hbb hbb
      simpa only [pow_two, show 2 * p.val * (2 * p.val) = 4 * (p.val * p.val) by ring] using hm
    have hsmall : b ≤ b ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left b hb
    have hle : j * p.val ^ 2 ≤ (4 * (A + 1)) * p.val ^ 2 := calc
      _ = y + p.val := hEq'.symm
      _ ≤ A * b ^ 2 + b := Nat.add_le_add (hy'.2.trans hd) hp.2
      _ ≤ (A + 1) * b ^ 2 := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hsmall _
      _ ≤ (A + 1) * (4 * p.val ^ 2) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring
    exact ⟨y, j, hy, hEq', hj, Nat.le_of_mul_le_mul_right hle (by positivity)⟩
  choose y j hm he hj hbound using witnesses
  let f : D → ↥(Icc 1 (4 * (A + 1))) := fun p =>
    ⟨j p, mem_Icc.mpr ⟨hj p, hbound p⟩⟩
  have hInj : Function.Injective f := by
    intro p q h
    have hjEq : j p = j q := congrArg Subtype.val h
    have contra {p q : D} (hlt : p.val < q.val) (hEq : j p = j q) : False := by
      have hp := (mem_Ioc.mp (mem_filter.mp p.property).1).1
      have hq := (mem_Ioc.mp (mem_filter.mp q.property).1).1
      have hy := mem_Icc.mp (hm p)
      have hz := mem_Icc.mp (hm q)
      have gap := multiplier_gap hp hq hlt (hj p) (he p) (hEq.symm ▸ he q)
      omega
    rcases lt_trichotomy p.val q.val with hlt | hEq | hgt
    · exact (contra hlt hjEq).elim
    · exact Subtype.ext hEq
    · exact (contra hgt hjEq.symm).elim
  simpa only [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel_left, Nat.add_sub_cancel] using
    Fintype.card_le_of_injective f hInj

end Erdos288Dyadic

namespace Erdos288Dyadic

open Finset Filter
open scoped BigOperators

/-- Retain the prime factors in the upper half in the estimate used for Bertrand's postulate. -/
private theorem centralBinom_le_dyadic (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ (Nat.sqrt (2 * n) + ((Ioc n (2 * n)).filter Nat.Prime).card) *
        4 ^ (2 * n / 3) := by
  have hn2 : 0 < 2 * n := by omega
  let P := (range (2 * n + 1)).filter Nat.Prime
  let S := (range (2 * n / 3 + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have allFactors : n.centralBinom = ∏ p ∈ P, f p := by
    calc
      n.centralBinom = ∏ p ∈ range (2 * n + 1), f p :=
        n.prod_pow_factorization_centralBinom.symm
      _ = _ := by
        symm
        apply prod_filter_of_ne
        intro p _ h
        contrapose h
        simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
  have lowerFactors : (∏ p ∈ P.filter (· ≤ n), f p) = ∏ p ∈ S, f p := by
    symm
    apply prod_subset
    · intro p hp
      simp only [S, mem_filter, mem_range] at hp
      simp only [P, mem_filter, mem_range]
      exact ⟨⟨by omega, hp.2⟩, by omega⟩
    · intro p hp hS
      simp only [P, mem_filter, mem_range] at hp
      have hlarge : 2 * n < 3 * p := by
        by_contra! h
        apply hS
        simp only [S, mem_filter, mem_range]
        exact ⟨by omega, hp.1.2⟩
      simp only [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp.2 hlarge,
        pow_zero]
  have lowerBound : (∏ p ∈ S, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le hn2 : f p ≤ 2 * n)).trans ?_
      have hcard : (Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [prod_const]
      refine pow_right_mono₀ hn2 ((card_le_card fun p hp => ?_).trans hcard.le)
      obtain ⟨hpS, hps⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hpS).2.one_lt.le, hps⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hpS, hps⟩ := mem_filter.mp hp
        refine (pow_right_mono₀ (mem_filter.mp hpS).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hps))
      refine prod_le_prod_of_subset_of_one_le' (filter_subset _ _) ?_
      exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  have upperSet : P.filter (fun p => ¬ p ≤ n) = (Ioc n (2 * n)).filter Nat.Prime := by
    ext p
    simp only [P, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨⟨hp, hprime⟩, hn'⟩
      exact ⟨⟨by omega, by omega⟩, hprime⟩
    · rintro ⟨⟨hn', hp⟩, hprime⟩
      exact ⟨⟨by omega, hprime⟩, by omega⟩
  have upperBound :
      (∏ p ∈ P.filter (fun p => ¬ p ≤ n), f p) ≤
        (2 * n) ^ ((Ioc n (2 * n)).filter Nat.Prime).card := by
    rw [upperSet, ← prod_const]
    exact prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hn2
  rw [allFactors, ← prod_filter_mul_prod_filter_not P (· ≤ n), lowerFactors, pow_add]
  exact (mul_le_mul' lowerBound upperBound).trans_eq (by ac_rfl)

private theorem even_dyadic_prime_count (A : ℕ) :
    ∃ T : ℕ, ∀ n ≥ T, A < ((Ioc n (2 * n)).filter Nat.Prime).card := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hevent : ∀ᶠ x : ℝ in atTop, Real.log x ≤ Real.log 4 / 20 * Real.sqrt x := by
    filter_upwards
      [(isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).bound
        (show 0 < Real.log 4 / 20 from div_pos hlog4 (by norm_num)), eventually_ge_atTop (1 : ℝ)] with x hx h1
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (Real.sqrt_nonneg x)] at hx
    exact hx
  obtain ⟨x, hx⟩ := eventually_atTop.mp hevent
  obtain ⟨T, hT⟩ := exists_nat_ge x
  refine ⟨max 4 (max T ((A + 1) ^ 2)), ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := le_max_left _ _ |>.trans hn
  have hnA : (A + 1) ^ 2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnT : T ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hnx : x ≤ 2 * (n : ℝ) := by
    have hnT' : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnT
    linarith
  have hsqrtA : (A : ℝ) + 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
    have hA : ((A : ℝ) + 1) ^ 2 ≤ 2 * (n : ℝ) := by
      have : ((A : ℝ) + 1) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnA
      linarith
    have h := Real.sqrt_le_sqrt hA
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (A : ℝ) + 1)] using h
  have hsqrtN : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    simpa using (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
  have hlog2n : 0 ≤ Real.log (2 * (n : ℝ)) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact Real.log_nonneg (by linarith)
  have hcoef : ((Nat.sqrt (2 * n) + A : ℕ) : ℝ) + 1 ≤ 2 * Real.sqrt (2 * (n : ℝ)) := by
    push_cast
    linarith
  have hcost :
      Real.log n + ((Nat.sqrt (2 * n) + A : ℕ) : ℝ) * Real.log (2 * (n : ℝ)) ≤
        (n : ℝ) * Real.log 4 / 5 := by
    calc
      _ ≤ (2 * Real.sqrt (2 * (n : ℝ))) * Real.log (2 * (n : ℝ)) := by
        have hmono := Real.log_le_log hn0 (by linarith : (n : ℝ) ≤ 2 * (n : ℝ))
        have hmul := mul_le_mul_of_nonneg_right hcoef hlog2n
        linarith
      _ ≤ (2 * Real.sqrt (2 * (n : ℝ))) * (Real.log 4 / 20 * Real.sqrt (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hx _ hnx) (by positivity)
      _ = (Real.log 4 / 10) * Real.sqrt (2 * (n : ℝ)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hn2.le]; ring
  by_contra! hcard
  have hupper : n.centralBinom ≤ (2 * n) ^ (Nat.sqrt (2 * n) + A) * 4 ^ (2 * n / 3) := by
    refine (centralBinom_le_dyadic n (by omega)).trans ?_
    exact Nat.mul_le_mul_right _ (pow_right_mono₀ (by omega) (Nat.add_le_add_left hcard _))
  have hstrict := (Nat.four_pow_lt_mul_centralBinom n hn4).trans_le (Nat.mul_le_mul_left n hupper)
  have hstrictR : (4 : ℝ) ^ n <
      (n : ℝ) * ((2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) + A) * (4 : ℝ) ^ (2 * n / 3)) := by
    exact_mod_cast hstrict
  have hstrictLog := Real.log_lt_log (by positivity) hstrictR
  rw [Real.log_pow, Real.log_mul hn0.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hstrictLog
  have hthird : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3))
  have hthirdLog := mul_le_mul_of_nonneg_right hthird hlog4.le
  nlinarith only [hstrictLog, hcost, hthirdLog, mul_pos hn0 hlog4]

theorem dyadic_prime_count_unbounded (A : ℕ) :
    ∃ B : ℕ, ∀ b ≥ B, A < ((Ioc (b / 2) b).filter Nat.Prime).card := by
  obtain ⟨T, hT⟩ := even_dyadic_prime_count A
  refine ⟨2 * T, fun b hb => (hT (b / 2) (by omega)).trans_le (card_le_card ?_)⟩
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp ⊢
  exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩

end Erdos288Dyadic

namespace OMA.R_Erdos288_erdos_288_R6_H2_R1

open Finset
open scoped BigOperators

/-- The superquadratic upper endpoint case when the total sum is one. -/
def H1 : Prop :=
  ∃ A B : ℕ, ∀ a b c d : ℕ, 1 ≤ a → 2 * a ≤ b → b < c → c < d →
    2 * (d - c + 1) < b → A * b ^ 2 < d →
    (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = 1 → b ≤ B

/-- The superquadratic upper endpoint case when the total sum is at least two. -/
def H2 : Prop :=
  ∃ A B : ℕ, ∀ a b c d N : ℕ, 1 ≤ a → 2 * a ≤ b → b < c → c < d →
    2 * (d - c + 1) < b → A * b ^ 2 < d → 2 ≤ N →
    (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = (N : ℚ) → b ≤ B

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R6.H2 := by
  rintro ⟨A₁, B₁, h₁⟩ ⟨A₂, B₂, h₂⟩
  let A := max A₁ A₂
  obtain ⟨P, hP⟩ := Erdos288Dyadic.dyadic_prime_count_unbounded (4 * (A + 1))
  refine ⟨2, max P (max B₁ B₂), ?_⟩
  intro a b c d N ha hab hbc hcd hshort hsum
  by_cases hsmall : b ≤ P
  · exact hsmall.trans (le_max_left _ _)
  have hab' : a ≤ b := by omega
  have hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Icc a b, ((x : ℚ))⁻¹) + (∑ x ∈ Icc c d, ((x : ℚ))⁻¹) = (N : ℚ) :=
    ⟨ha, hab', hbc, hcd.le, hsum⟩
  have hfar : A * b ^ 2 < d := by
    by_contra! hnear
    have hcard := Erdos288Dyadic.cardinal_bound (A := A) (c := c) (by omega) hbc
      (by omega) hnear (fun p hp => by
        obtain ⟨hi, hprime⟩ := mem_filter.mp hp
        exact Erdos288Dyadic.matches_dyadic_prime hS hab hshort hprime
          (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)
    exact (not_lt_of_ge hcard) (hP b (by omega))
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    rw [← hsum]
    exact add_pos (H_pos' a b ha hab') (H_pos' c d (by omega) hcd.le)
  have hN : 0 < N := by exact_mod_cast hNpos
  by_cases hOne : N = 1
  · subst N
    have hA₁ : A₁ * b ^ 2 < d :=
      (Nat.mul_le_mul_right _ (le_max_left A₁ A₂)).trans_lt hfar
    exact (h₁ a b c d ha hab hbc hcd hshort hA₁ (by simpa using hsum)).trans
      ((le_max_left B₁ B₂).trans (le_max_right P _))
  · have hA₂ : A₂ * b ^ 2 < d :=
      (Nat.mul_le_mul_right _ (le_max_right A₁ A₂)).trans_lt hfar
    exact (h₂ a b c d N ha hab hbc hcd hshort hA₂ (by omega) hsum).trans
      ((le_max_right B₁ B₂).trans (le_max_right P _))

end OMA.R_Erdos288_erdos_288_R6_H2_R1
