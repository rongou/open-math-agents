import OMAStatements.S_mo_204617
import Mathlib

-- Credit: @i-kacba


section

/-!
# Prime reciprocals between two powers

Chebyshev bounds give a positive lower bound on the reciprocal mass of primes
in `(B^a, B^b]` for fixed `0 < a < b` and all sufficiently large `B`.
-/

open Filter Finset MeasureTheory Real
open scoped BigOperators

namespace PolynomialPrimeWindow

private theorem q0 :
    ∀ᶠ t : ℝ in atTop, (log 2 / 2) * t ≤ Chebyshev.theta t := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (div_pos hlog2 (show (0 : ℝ) < 10 by norm_num))
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsmall] with t ht hsmall
  have ht₀ : 0 ≤ t := by linarith
  have ht₁ : 1 ≤ t := by linarith
  rw [← sqrt_eq_rpow, norm_of_nonneg (log_nonneg ht₁),
    norm_of_nonneg (sqrt_nonneg t)] at hsmall
  have hlog : log t ≤ (log 2 / 10) * t :=
    hsmall.trans (mul_le_mul_of_nonneg_left (sqrt_le_self_iff.mpr (Or.inr ht₁)) (by positivity))
  have hlogAdd : log (t + 2) ≤ 2 * log t := by
    calc
      _ ≤ log (t ^ 2) := by
        apply log_le_log (by positivity)
        nlinarith [mul_nonneg (show 0 ≤ t - 2 by linarith) (show 0 ≤ t + 1 by positivity)]
      _ = _ := by simp [log_pow]
  have hsqrtLog : 2 * √t * log t ≤ (log 2 / 5) * t := calc
    _ ≤ 2 * √t * (log 2 / 10 * √t) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = (log 2 / 5) * (√t) ^ 2 := by ring
    _ = _ := by rw [sq_sqrt ht₀]
  have hlogTwo := log_le_log (show (0 : ℝ) < 2 by norm_num) ht
  linarith only [Chebyshev.theta_ge' ht₁, hlog, hlogAdd, hsqrtLog, hlogTwo]

/-- Partial summation of the log-weighted prime reciprocals. -/
private theorem q1 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (∑ p ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, log p / p) =
      Chebyshev.theta y / y - Chebyshev.theta x / x +
        ∫ t in x..y, Chebyshev.theta t / t ^ 2 := by
  let weight (n : ℕ) : ℝ := if n.Prime then log n else 0
  have hweight (t : ℝ) : ∑ n ∈ Icc 0 ⌊t⌋₊, weight n = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  have hderiv : IntegrableOn (deriv (fun t : ℝ ↦ t⁻¹)) (Set.Icc x y) := by
    rw [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht₀ : t ^ 2 ≠ 0 := pow_ne_zero _ (hx.trans_le ht.1).ne'
    fun_prop
  have hsum := sum_mul_eq_sub_sub_integral_mul (f := fun t : ℝ ↦ t⁻¹) weight hx.le hxy
    (fun t ht ↦ (hasDerivAt_inv (hx.trans_le ht.1).ne').differentiableAt) hderiv
  simp_rw [hweight, deriv_inv', neg_mul, integral_neg, sub_neg_eq_add] at hsum
  calc
    _ = ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (p : ℝ)⁻¹ * weight p := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.Prime <;> simp [weight, hp, div_eq_mul_inv, mul_comm]
    _ = _ := by
      rw [intervalIntegral.integral_of_le hxy]
      simpa only [div_eq_mul_inv, mul_comm] using hsum

private theorem q2 {x y k : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (htheta : ∀ t ∈ Set.Icc x y, k * t ≤ Chebyshev.theta t) :
    k * (log y - log x) - log 4 ≤
      ∑ p ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, log p / p := by
  have hy := hx.trans_le hxy
  have htpos : ∀ t ∈ Set.uIcc x y, 0 < t := by
    rw [Set.uIcc_of_le hxy]
    exact fun t ht ↦ hx.trans_le ht.1
  have hinv : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc x y) := by
    intro t ht
    have ht₀ : t ^ 2 ≠ 0 := pow_ne_zero _ (htpos t ht).ne'
    fun_prop
  have hleft : IntervalIntegrable (fun t : ℝ ↦ k * t⁻¹) volume x y := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht₀ : t ≠ 0 := (htpos t ht).ne'
    fun_prop
  have hright : IntervalIntegrable (fun t ↦ Chebyshev.theta t / t ^ 2) volume x y := by
    simpa only [div_eq_mul_inv] using Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn hinv
  have hint := intervalIntegral.integral_mono_on hxy hleft hright (fun t ht ↦ by
    have ht₀ := hx.trans_le ht.1
    calc k * t⁻¹ = (k * t) / t ^ 2 := by field_simp
      _ ≤ Chebyshev.theta t / t ^ 2 := div_le_div_of_nonneg_right (htheta t ht) (sq_nonneg t))
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx hy, log_div hy.ne' hx.ne'] at hint
  have hu : Chebyshev.theta x / x ≤ log 4 :=
    (div_le_iff₀ hx).mpr (Chebyshev.theta_le_log4_mul_x hx.le)
  rw [q1 hx hxy]
  linarith only [hint, hu, div_nonneg (Chebyshev.theta_nonneg y) hy.le]

/-- The prime reciprocals in `(B^a, B^b]` have uniformly positive mass
as the natural number `B` tends to infinity. -/
theorem q3 {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop,
      c ≤ ∑ p ∈ (Ioc ⌊(B : ℝ) ^ a⌋₊ ⌊(B : ℝ) ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
  let k := log 2 / 2
  have hk : 0 < k := div_pos (log_pos (by norm_num)) (by norm_num)
  have hb : 0 < b := ha.trans hab
  have hgap : 0 < k * (b - a) := mul_pos hk (sub_pos.mpr hab)
  refine ⟨k * (b - a) / (2 * b), by positivity, ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp q0
  have hB : Tendsto (fun B : ℕ ↦ (B : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hBa : Tendsto (fun B : ℕ ↦ (B : ℝ) ^ a) atTop atTop := (tendsto_rpow_atTop ha).comp hB
  have hlogB : Tendsto (fun B : ℕ ↦ log (B : ℝ)) atTop atTop := tendsto_log_atTop.comp hB
  filter_upwards [hB.eventually (eventually_gt_atTop 1), hBa.eventually (eventually_ge_atTop T),
    hlogB.eventually (eventually_ge_atTop (2 * log 4 / (k * (b - a))))] with B hB₁ hBaT hlogLarge
  have hB₀ : 0 < (B : ℝ) := zero_lt_one.trans hB₁
  let x := (B : ℝ) ^ a
  let y := (B : ℝ) ^ b
  have hx : 0 < x := rpow_pos_of_pos hB₀ _
  have hxy : x ≤ y := rpow_le_rpow_of_exponent_le hB₁.le hab.le
  change _ ≤ ∑ p ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / p
  have hweighted := q2 hx hxy (k := k)
    (fun t ht ↦ hT t (hBaT.trans ht.1))
  have hsum : (∑ p ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, log p / p) ≤
      log y * ∑ p ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hpIoc, hpPrime⟩ := mem_filter.mp hp
    have hpy := (Nat.le_floor_iff (hx.le.trans hxy)).mp (mem_Ioc.mp hpIoc).2
    have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hpPrime.pos
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (log_le_log hp₀ hpy) hp₀.le
  have hylog : log y = b * log (B : ℝ) := log_rpow hB₀ _
  have hxlog : log x = a * log (B : ℝ) := log_rpow hB₀ _
  have hylogPos : 0 < log y := by rw [hylog]; exact mul_pos hb (log_pos hB₁)
  refine (mul_le_mul_iff_right₀ hylogPos).mp ?_
  calc
    log y * (k * (b - a) / (2 * b)) = k * (b - a) * log (B : ℝ) / 2 := by
      rw [hylog]
      field_simp [hb.ne']
    _ ≤ k * (log y - log x) - log 4 := by
      rw [hylog, hxlog]
      have h := (div_le_iff₀ hgap).mp hlogLarge
      linarith only [h]
    _ ≤ _ := hweighted.trans hsum

end PolynomialPrimeWindow

end

section

open Polynomial

namespace PolynomialQuadraticFamily

noncomputable def q4 (a : ℤ) : Polynomial ℤ := X ^ 2 - C a

theorem q5 (a : ℤ) : (q4 a).natDegree = 2 := by
  exact natDegree_X_pow_sub_C

theorem q6 (a : ℤ) (ha : a ∈ ({-1, 2, -2} : Finset ℤ)) : Irreducible (q4 a) := by
  have hm : (q4 a).Monic := monic_X_pow_sub_C _ (by decide)
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [q5]) (by rw [q5]; decide),
    Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot.def] at hx
  simp [q4] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · nlinarith [sq_nonneg x]
  · by_cases h : x ≤ -2
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x + 2 ≤ 0 by omega) (show x - 2 ≤ 0 by omega)]
    by_cases h' : 2 ≤ x
    · nlinarith [mul_nonneg (show 0 ≤ x + 2 by omega) (show 0 ≤ x - 2 by omega)]
    interval_cases x <;> norm_num at hx
  · nlinarith [sq_nonneg x]

theorem q7 (a : ℤ) (p : ℕ) (hp : p.Prime) :
    ∃ n : ℤ, ¬ (p : ℤ) ∣ (q4 a).eval n := by
  by_contra! h
  have hd := dvd_sub (h 1) (h 0)
  have h1 : (p : ℤ) ∣ 1 := by simpa [q4] using hd
  exact hp.not_dvd_one (by exact_mod_cast h1)

/-- Every prime splits for at least one of these three quadratic congruences. -/
theorem q8 (p : ℕ) (hp : p.Prime) :
    ∃ a ∈ ({-1, 2, -2} : Finset ℤ), IsSquare (a : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : IsSquare (-1 : ZMod p)
  · exact ⟨-1, by simp, by simpa using h⟩
  by_cases h' : IsSquare (2 : ZMod p)
  · exact ⟨2, by simp, by simpa using h'⟩
  refine ⟨-2, by simp, ?_⟩
  have h₁ := quadraticChar_neg_one_iff_not_isSquare.mpr h
  have h₂ := quadraticChar_neg_one_iff_not_isSquare.mpr h'
  by_contra hn
  have h₃ := quadraticChar_neg_one_iff_not_isSquare.mpr hn
  rw [show ((-2 : ℤ) : ZMod p) = (-1) * 2 by norm_num, map_mul, h₁, h₂] at h₃
  norm_num at h₃

theorem q9 (a : ℤ) (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) (hs : ∀ p ∈ s, IsSquare (a : ZMod p)) :
    IsSquare (a : ZMod (∏ p ∈ s, p)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨0, Subsingleton.elim _ _⟩
  | @insert p s hps ih =>
    have hp' := hp p (Finset.mem_insert_self _ _)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp' (hp q (Finset.mem_insert_of_mem hq))).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps]
    obtain ⟨x, hx⟩ := hs p (Finset.mem_insert_self _ _)
    obtain ⟨y, hy⟩ := ih (fun q h => hp q (Finset.mem_insert_of_mem h)) (fun q h => hs q (Finset.mem_insert_of_mem h))
    let e := ZMod.chineseRemainder hcop
    refine ⟨e.symm (x,y), e.injective ?_⟩
    rw [map_intCast, map_mul, e.apply_symm_apply]
    exact Prod.ext hx hy

theorem q10 (a : ℤ) (B d : ℕ) (hd : 0 < d) (hs : IsSquare (a : ZMod d)) :
    B / d ≤ ((Finset.Icc 1 B).filter (fun n : ℕ => d ∣ ((q4 a).eval (n : ℤ)).natAbs)).card := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨y, hy⟩ := hs
  have hr := y.val_lt
  let g (j : ℕ) := d - y.val + j * d
  have hg (j : ℕ) : d ∣ ((q4 a).eval (g j : ℤ)).natAbs := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hx : (g j : ZMod d) = -y := by simp [g, Nat.cast_sub hr.le]
    simp [q4, hx, pow_two, hy]
  have hb := Finset.card_le_card_of_injOn (s := Finset.range (B / d))
    (t := (Finset.Icc 1 B).filter (fun n : ℕ => d ∣ ((q4 a).eval (n : ℤ)).natAbs)) g (by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hi := (Nat.le_div_iff_mul_le hd).1 (Nat.succ_le_of_lt hj')
      rw [Nat.succ_mul] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩, hg j⟩) (by
      intro j _ k _ h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))
  simpa using hb

/-- One quadratic admits a square root for primes carrying at least one third of the mass. -/
theorem q11 (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) :
    ∃ a ∈ ({-1, 2, -2} : Finset ℤ), ∃ Q : Finset ℕ, Q ⊆ P ∧
      (∀ p ∈ Q, IsSquare (a : ZMod p)) ∧ (∑ p ∈ P, w p) ≤ 3 * ∑ p ∈ Q, w p := by
  classical
  let A : Finset ℤ := {-1, 2, -2}
  let Q (a : ℤ) := P.filter (fun p => IsSquare (a : ZMod p))
  have hsum : ∑ p ∈ P, w p ≤ ∑ a ∈ A, ∑ p ∈ Q a, w p := by
    simp only [Q, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p hP => ?_
    obtain ⟨a, ha, hs⟩ := q8 p (hp p hP)
    apply le_trans _ (Finset.single_le_sum (s := A) (f := fun x : ℤ => if IsSquare (x : ZMod p) then w p else 0) (fun _ _ => by split <;> simp [hw p hP]) ha)
    simp [hs]
  by_contra! h
  have hl (a : ℤ) (ha : a ∈ A) : 3 * ∑ p ∈ Q a, w p < ∑ p ∈ P, w p := by
    exact h a ha (Q a) (Finset.filter_subset _ _) (fun p h => (Finset.mem_filter.mp h).2)
  have h₁ := hl (-1) (by decide)
  have h₂ := hl 2 (by decide)
  have h₃ := hl (-2) (by decide)
  simp [A, Finset.sum_insert] at hsum
  linarith

end PolynomialQuadraticFamily

end

section

/-!
# Multiplicity of large prime divisors

The product of the distinct prime divisors of `m` divides `m`. If `m ≤ B^3`,
this bounds the number of its prime divisors exceeding `B^u` in terms of `u`.
-/

open Finset
open scoped BigOperators

namespace PolynomialPrimeMultiplicity

/-- The cutoff `M = ⌈3/u⌉₊` depends only on the positive exponent `u`. -/
theorem q12 {u : ℝ} (hu : 0 < u) :
    3 ≤ u * (Nat.ceil (3 / u) : ℝ) := by
  calc
    3 ≤ (Nat.ceil (3 / u) : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
    _ = _ := mul_comm _ _

variable {B u : ℝ} {m M : ℕ} {P : Finset ℕ}

/-- At most `M` primes from `P` divide `m` whenever `3 ≤ u * M`. -/
theorem q13 (hB : 1 < B) (hu : 0 < u) (hm : 0 < m)
    (hmB : (m : ℝ) ≤ B ^ (3 : ℕ)) (hM : 3 ≤ u * (M : ℝ))
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, B ^ u < (p : ℝ)) :
    (P.filter fun p ↦ p ∣ m).card ≤ M := by
  let D := P.filter fun p ↦ p ∣ m
  have hD : D ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hpP, hpDvd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime p hpP, hpDvd, hm.ne'⟩
  have hdvd : (∏ p ∈ D, p) ∣ m :=
    (prod_dvd_prod_of_subset D m.primeFactors id hD).trans (Nat.prod_primeFactors_dvd m)
  have hprod : (∏ p ∈ D, (p : ℝ)) ≤ (m : ℝ) := by
    rw [← Nat.cast_prod (fun p ↦ p) D]
    exact_mod_cast Nat.le_of_dvd hm hdvd
  have hB₀ : 0 ≤ B := (zero_lt_one.trans hB).le
  have hpow : B ^ (u * (D.card : ℝ)) ≤ B ^ (3 : ℝ) := calc
    _ = (B ^ u) ^ D.card := Real.rpow_mul_natCast hB₀ u D.card
    _ = ∏ _p ∈ D, B ^ u := (prod_const _).symm
    _ ≤ ∏ p ∈ D, (p : ℝ) := prod_le_prod
      (fun _ _ ↦ Real.rpow_nonneg hB₀ u) (fun p hp ↦ (hlarge p (mem_filter.mp hp).1).le)
    _ ≤ B ^ (3 : ℕ) := hprod.trans hmB
    _ = _ := by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast B 3).symm
  have hexp := (Real.rpow_le_rpow_left_iff hB).mp hpow
  have hcard : (D.card : ℝ) ≤ (M : ℝ) :=
    (mul_le_mul_iff_right₀ hu).mp (hexp.trans hM)
  exact_mod_cast hcard

/-- The prime divisors from `P` have at most `2^M` subsets. -/
theorem q14 (hB : 1 < B) (hu : 0 < u) (hm : 0 < m)
    (hmB : (m : ℝ) ≤ B ^ (3 : ℕ)) (hM : 3 ≤ u * (M : ℝ))
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, B ^ u < (p : ℝ)) :
    (P.filter fun p ↦ p ∣ m).powerset.card ≤ 2 ^ M := by
  rw [card_powerset]
  exact pow_le_pow_right' (by decide) (q13 hB hu hm hmB hM hprime hlarge)

/-- At most `2^M` of the `r`-element subsets of `P` have product dividing `m`. -/
theorem q15 (r : ℕ) (hB : 1 < B) (hu : 0 < u) (hm : 0 < m)
    (hmB : (m : ℝ) ≤ B ^ (3 : ℕ)) (hM : 3 ≤ u * (M : ℝ))
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, B ^ u < (p : ℝ)) :
    ((P.powersetCard r).filter fun s ↦ (∏ p ∈ s, p) ∣ m).card ≤ 2 ^ M := by
  refine le_trans (card_le_card ?_) (q14 hB hu hm hmB hM hprime hlarge)
  intro s hs
  obtain ⟨hsP, hsDvd⟩ := mem_filter.mp hs
  apply mem_powerset.mpr
  intro p hp
  exact mem_filter.mpr ⟨(mem_powersetCard.mp hsP).1 hp, (dvd_prod_of_mem id hp).trans hsDvd⟩

end PolynomialPrimeMultiplicity

end

section

/-!
# Reciprocal mass of products of distinct primes

A bound on each weight keeps at least half the total mass available after
choosing a subset. Double counting the addition of one element gives a
lower bound on elementary symmetric sums and hence on reciprocal sums of
squarefree prime products.
-/

open Finset
open scoped BigOperators

namespace PolynomialSubsetMass

variable {α : Type*}

/-- A set of size `j + 1` is obtained once for each choice of its last element. -/
private theorem q16 [DecidableEq α] (P : Finset α) (w : α → ℝ) (j : ℕ) :
    (∑ T ∈ P.powersetCard j, (∑ p ∈ P \ T, w p) * ∏ p ∈ T, w p) =
      ((j : ℝ) + 1) * ∑ U ∈ P.powersetCard (j + 1), ∏ p ∈ U, w p := by
  simp_rw [sum_mul]
  calc
    _ = ∑ U ∈ P.powersetCard (j + 1), ∑ _p ∈ U, ∏ q ∈ U, w q := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun x ↦ ⟨insert x.2 x.1, x.2⟩) (fun x ↦ ⟨x.1.erase x.2, x.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨T, p⟩ hx
        rcases mem_sigma.mp hx with ⟨hT, hp⟩
        rcases mem_powersetCard.mp hT with ⟨hTP, hTcard⟩
        rcases mem_sdiff.mp hp with ⟨hpP, hpT⟩
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset hpP hTP, by rw [card_insert_of_notMem hpT, hTcard]⟩, mem_insert_self _ _⟩
      · rintro ⟨U, p⟩ hx
        rcases mem_sigma.mp hx with ⟨hU, hp⟩
        rcases mem_powersetCard.mp hU with ⟨hUP, hUcard⟩
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr
          ⟨(erase_subset _ _).trans hUP, by simp [card_erase_of_mem hp, hUcard]⟩,
          mem_sdiff.mpr ⟨hUP hp, notMem_erase _ _⟩⟩
      · rintro ⟨T, p⟩ hx
        exact congrArg (fun S : Finset α ↦ (⟨S, p⟩ : Σ _ : Finset α, α))
          (erase_insert (mem_sdiff.mp (mem_sigma.mp hx).2).2)
      · rintro ⟨U, p⟩ hx
        exact congrArg (fun S : Finset α ↦ (⟨S, p⟩ : Σ _ : Finset α, α))
          (insert_erase (mem_sigma.mp hx).2)
      · rintro ⟨T, p⟩ hx
        exact (prod_insert (mem_sdiff.mp (mem_sigma.mp hx).2).2).symm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun U hU ↦ ?_
      simp [sum_const, (mem_powersetCard.mp hU).2, nsmul_eq_mul]

/-- If individual weights are small compared with `L`, the `r`-th elementary
symmetric sum is at least `(L / 2)^r / r!`. -/
theorem q17 (P : Finset α) (w : α → ℝ) (r : ℕ) {L : ℝ}
    (hL : 0 < L) (hnonneg : ∀ p ∈ P, 0 ≤ w p) (hmass : L ≤ ∑ p ∈ P, w p)
    (hcap : ∀ p ∈ P, w p ≤ L / (2 * ((r : ℝ) + 1))) :
    (L / 2) ^ r / (r.factorial : ℝ) ≤ ∑ T ∈ P.powersetCard r, ∏ p ∈ T, w p := by
  classical
  have houtside (j : ℕ) (hj : j ≤ r) (T : Finset α) (hT : T ∈ P.powersetCard j) :
      L / 2 ≤ ∑ p ∈ P \ T, w p := by
    rcases mem_powersetCard.mp hT with ⟨hTP, hTcard⟩
    have hj' : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj
    have hr' : 0 < (r : ℝ) + 1 := by positivity
    have hinside : ∑ p ∈ T, w p ≤ L / 2 := calc
      _ ≤ ∑ _p ∈ T, L / (2 * ((r : ℝ) + 1)) := sum_le_sum fun p hp ↦ hcap p (hTP hp)
      _ = (j : ℝ) * (L / (2 * ((r : ℝ) + 1))) := by simp [hTcard, nsmul_eq_mul]
      _ ≤ ((r : ℝ) + 1) * (L / (2 * ((r : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L / 2 := by field_simp
    linarith only [sum_sdiff hTP (f := w), hmass, hinside]
  have hstep (j : ℕ) (hj : j ≤ r) :
      L / 2 * (∑ T ∈ P.powersetCard j, ∏ p ∈ T, w p) ≤
        ((j : ℝ) + 1) * ∑ U ∈ P.powersetCard (j + 1), ∏ p ∈ U, w p := by
    rw [← q16 P w j, mul_sum]
    refine sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_right (houtside j hj T hT) ?_
    exact prod_nonneg fun p hp ↦ hnonneg p ((mem_powersetCard.mp hT).1 hp)
  have hind (j : ℕ) (hj : j ≤ r) :
      (L / 2) ^ j ≤ (j.factorial : ℝ) * ∑ T ∈ P.powersetCard j, ∏ p ∈ T, w p := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      calc
        _ = L / 2 * (L / 2) ^ j := pow_succ' _ _
        _ ≤ L / 2 * ((j.factorial : ℝ) * ∑ T ∈ P.powersetCard j, ∏ p ∈ T, w p) :=
          mul_le_mul_of_nonneg_left (ih hj') (by positivity)
        _ = (j.factorial : ℝ) * (L / 2 * ∑ T ∈ P.powersetCard j, ∏ p ∈ T, w p) := by ring
        _ ≤ (j.factorial : ℝ) * (((j : ℝ) + 1) *
            ∑ U ∈ P.powersetCard (j + 1), ∏ p ∈ U, w p) :=
          mul_le_mul_of_nonneg_left (hstep j hj') (by positivity)
        _ = _ := by rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hind r le_rfl)

/-- Products of `r` distinct members of `P`. -/
def q18 (P : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (P.powersetCard r).image fun T ↦ ∏ p ∈ T, p

/-- For a set of primes, the products are exactly the squarefree numbers
with `r` prime factors drawn from that set. -/
theorem q19 {P : Finset ℕ} {r d : ℕ} (hprime : ∀ p ∈ P, p.Prime) :
    d ∈ q18 P r ↔ Squarefree d ∧ d.primeFactors ⊆ P ∧ d.primeFactors.card = r := by
  rw [q18, mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rcases mem_powersetCard.mp hT with ⟨hTP, hTcard⟩
    have hpT : ∀ p ∈ T, p.Prime := fun p hp ↦ hprime p (hTP hp)
    rw [Nat.primeFactors_prod hpT]
    refine ⟨squarefree_prod_of_pairwise_isCoprime (f := id) ?_ ?_, hTP, hTcard⟩
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpT p hp) (hpT q hq)).2 hpq)
    · exact fun p hp ↦ (hpT p hp).prime.squarefree
  · rintro ⟨hs, hsub, hcard⟩
    exact ⟨d.primeFactors, mem_powersetCard.mpr ⟨hsub, hcard⟩,
      Nat.prod_primeFactors_of_squarefree hs⟩

/-- The product map gives an exact transport of reciprocal mass. -/
theorem q20 (P : Finset ℕ) (r : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    (∑ d ∈ q18 P r, (1 : ℝ) / d) =
      ∑ T ∈ P.powersetCard r, ∏ p ∈ T, (1 : ℝ) / p := by
  have hinj : Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) ↑(P.powersetCard r) := by
    intro T hT U hU h
    have hT' := Nat.primeFactors_prod fun p hp ↦ hprime p ((mem_powersetCard.mp hT).1 hp)
    have hU' := Nat.primeFactors_prod fun p hp ↦ hprime p ((mem_powersetCard.mp hU).1 hp)
    exact hT'.symm.trans ((congrArg Nat.primeFactors h).trans hU')
  rw [q18, sum_image hinj]
  refine sum_congr rfl fun T _ ↦ ?_
  simp only [one_div, Nat.cast_prod, prod_inv_distrib]

/-- A lower bound for the sum of reciprocals of the distinct prime products. -/
theorem q21 (P : Finset ℕ) (r : ℕ) {L : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (hL : 0 < L) (hmass : L ≤ ∑ p ∈ P, (1 : ℝ) / p)
    (hcap : ∀ p ∈ P, (1 : ℝ) / p ≤ L / (2 * ((r : ℝ) + 1))) :
    (L / 2) ^ r / (r.factorial : ℝ) ≤ ∑ d ∈ q18 P r, (1 : ℝ) / d := by
  rw [q20 P r hprime]
  exact q17 P (fun p ↦ (1 : ℝ) / p) r hL
    (fun _ _ ↦ by positivity) hmass hcap

end PolynomialSubsetMass

end

section

namespace PolynomialLargeFactorsObstruction

open scoped BigOperators

/-- A small-prime divisor and a bounded positive cofactor exclude a set of large primes
at the threshold determined by its cardinality. -/
theorem q22 {m d c : ℕ} {B e : ℝ} (s : Finset ℕ)
    (hB : 0 < B) (hm : m = d * c) (hc : 0 < c) (hbound : (c : ℝ) ≤ B ^ e)
    (hs : s.Nonempty)
    (hd : ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ B ^ (e / s.card))
    (hp : ∀ p ∈ s, p.Prime ∧ p ∣ m ∧ B ^ (e / s.card) < (p : ℝ)) : False := by
  have hsubset : s ⊆ c.primeFactors := by
    intro p hp_mem
    obtain ⟨hprime, hdiv, hlarge⟩ := hp p hp_mem
    rw [hm, hprime.dvd_mul] at hdiv
    refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, hc.ne'⟩
    exact hdiv.resolve_left fun h => (not_le_of_gt hlarge) (hd p hprime h)
  have hdvd : (∏ p ∈ s, p) ∣ c :=
    (Finset.prod_dvd_prod_of_subset s c.primeFactors id hsubset).trans
      (Nat.prod_primeFactors_dvd c)
  have hprod : (∏ p ∈ s, (p : ℝ)) ≤ (c : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hc hdvd
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have hlarge : B ^ e < ∏ p ∈ s, (p : ℝ) := by
    calc
      B ^ e = (B ^ (e / s.card)) ^ s.card := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, div_mul_cancel₀ _ hcard]
      _ = ∏ _p ∈ s, B ^ (e / s.card) := (Finset.prod_const _).symm
      _ < ∏ p ∈ s, (p : ℝ) :=
        Finset.prod_lt_prod_of_nonempty (fun _ _ => Real.rpow_pos_of_pos hB _)
          (fun p hp_mem => (hp p hp_mem).2.2) hs
  exact (not_lt_of_ge (hprod.trans hbound)) hlarge


end PolynomialLargeFactorsObstruction

end

section

namespace PolynomialLargeFactorsObstruction

open OMA.S_mo_204617 (A largestPrimeFactor positiveIntegersUpTo)

/-- A small-prime divisor and a bounded cofactor rule out membership in each
of the sets indexed by `1 ≤ k ≤ K`. -/
theorem q23 {f : Polynomial ℤ} {n d c k K : ℕ} {B δ : ℝ}
    (hB : 1 < B) (hδ : 0 < δ) (hk : 1 ≤ k) (hkK : k ≤ K)
    (hm : (f.eval (n : ℤ)).natAbs = d * c) (hc : 0 < c) (hbound : (c : ℝ) ≤ B ^ (1 + δ))
    (hd : ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ B ^ ((1 + δ) / (K : ℝ))) :
    n ∉ A f δ B k := by
  have hexponent : 0 ≤ 1 + δ := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hthreshold : B ^ ((1 + δ) / (K : ℝ)) ≤ B ^ ((1 + δ) / (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hB.le
      (div_le_div_of_nonneg_left hexponent hkpos (by exact_mod_cast hkK))
  have hexclude (s : Finset ℕ) (hcard : s.card = k)
      (hp : ∀ p ∈ s, p.Prime ∧ p ∣ (f.eval (n : ℤ)).natAbs ∧
        B ^ ((1 + δ) / (k : ℝ)) < (p : ℝ)) : False := by
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    refine q22 s (zero_lt_one.trans hB) hm hc hbound hs ?_ ?_
    · intro p hprime hdiv
      rw [hcard]
      exact (hd p hprime hdiv).trans hthreshold
    · simpa only [hcard] using hp
  intro ha
  by_cases h1 : k = 1
  · subst k
    simp only [A, Set.mem_ofPred_eq] at ha
    rcases (f.eval (n : ℤ)).natAbs.primeFactors.eq_empty_or_nonempty with hempty | hnonempty
    · have hlarge : B ^ (1 + δ) < (1 : ℝ) := by
        simpa [largestPrimeFactor, hempty] using ha.2
      exact (not_lt_of_ge (Real.one_le_rpow hB.le hexponent)) hlarge
    · obtain ⟨p, hmax⟩ := Finset.max_of_nonempty hnonempty
      obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_max hmax)
      refine hexclude {p} (Finset.card_singleton p) ?_
      intro q hq
      rw [Finset.mem_singleton.mp hq]
      exact ⟨hprime, hdiv, by simpa [largestPrimeFactor, hmax] using ha.2⟩
  · simp only [A, Set.mem_ofPred_eq, if_neg h1] at ha
    obtain ⟨_, p, hinj, hp⟩ := ha.2
    let s : Finset ℕ := Finset.univ.map ⟨p, hinj⟩
    refine hexclude s (by simp [s]) ?_
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨hprime, hdiv, hlarge⟩ := hp i
    exact ⟨hprime, Int.natCast_dvd.mp hdiv, hlarge⟩

/-- A bounded positive index with the cofactor obstruction belongs to the
exceptional set in the definition of admissible exponents. -/
theorem q24 {f : Polynomial ℤ} {n d c K : ℕ} {B δ : ℝ}
    (hn : n ∈ positiveIntegersUpTo B) (hB : 1 < B) (hδ : 0 < δ)
    (hm : (f.eval (n : ℤ)).natAbs = d * c) (hc : 0 < c) (hbound : (c : ℝ) ≤ B ^ (1 + δ))
    (hd : ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ B ^ ((1 + δ) / (K : ℝ))) :
    n ∈ positiveIntegersUpTo B \ ⋃ k ∈ Set.Icc (1 : ℕ) K, A f δ B k := by
  refine ⟨hn, ?_⟩
  intro h
  obtain ⟨k, hk, ha⟩ := Set.mem_iUnion₂.mp h
  exact q23 hB hδ hk.1 hk.2 hm hc hbound hd ha


end PolynomialLargeFactorsObstruction

end

section

namespace PolynomialWindowMass

open Filter Finset
open scoped Topology

theorem q25 {u v : ℝ} (hu : 0 < u) (huv : u < v) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∃ a ∈ ({-1, 2, -2} : Finset ℤ), ∃ Q : Finset ℕ,
        (∀ p ∈ Q, p.Prime) ∧ (∀ p ∈ Q, IsSquare (a : ZMod p)) ∧
        (∀ p ∈ Q, (B : ℝ) ^ u < p ∧ (p : ℝ) ≤ (B : ℝ) ^ v) ∧
        C ≤ ∑ d ∈ PolynomialSubsetMass.q18 Q r, (1 : ℝ) / d := by
  classical
  obtain ⟨L, hL, hsum⟩ := PolynomialPrimeWindow.q3 hu huv
  let l := L / 3
  have hl : 0 < l := by dsimp [l]; positivity
  let c := l / (2 * ((r : ℝ) + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have huB : Tendsto (fun B : ℕ => (B : ℝ) ^ u) atTop atTop :=
    (tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop
  refine ⟨(l / 2) ^ r / (r.factorial : ℝ), by positivity, ?_⟩
  filter_upwards [hsum, huB.eventually_ge_atTop (1/c)] with B hsumB hsize
  let P := (Ioc ⌊(B : ℝ) ^ u⌋₊ ⌊(B : ℝ) ^ v⌋₊).filter Nat.Prime
  have hP (p : ℕ) (h : p ∈ P) : p.Prime := (mem_filter.mp h).2
  obtain ⟨a, ha, Q, hQ, hsquare, hweight⟩ := PolynomialQuadraticFamily.q11 P hP
    (fun p => (1 : ℝ) / p) (fun p _ => by positivity)
  have hwin (p : ℕ) (hp : p ∈ Q) : (B : ℝ)^u < p ∧ (p : ℝ) ≤ (B : ℝ)^v := by
    obtain ⟨hp₁, hp₂⟩ := mem_Ioc.mp (mem_filter.mp (hQ hp)).1
    exact ⟨Nat.floor_lt' (hP p (hQ hp)).ne_zero |>.mp hp₁, (Nat.le_floor_iff (by positivity)).mp hp₂⟩
  refine ⟨a, ha, Q, fun p h => hP p (hQ h), hsquare, hwin, ?_⟩
  apply PolynomialSubsetMass.q21 Q r (fun p h => hP p (hQ h)) hl
  · change L ≤ ∑ p ∈ P, (1 : ℝ) / p at hsumB
    dsimp [l]
    linarith
  · intro p hp
    change (1 : ℝ) / p ≤ c
    have hlp := hsize.trans (hwin p hp).1.le
    rw [div_le_iff₀ hc] at hlp
    exact (div_le_iff₀ (show (0:ℝ)<p by exact_mod_cast (hP p (hQ hp)).pos)).mpr (by linarith)

theorem q26 (Q : Finset ℕ) (r m M : ℕ) (B u : ℝ) (hB : 1 < B)
    (hu : 0 < u) (hm : 0 < m) (hmB : (m : ℝ) ≤ B ^ (3 : ℕ)) (hM : 3 ≤ u * (M : ℝ))
    (hq : ∀ p ∈ Q, p.Prime) (hlarge : ∀ p ∈ Q, B ^ u < (p : ℝ)) :
    ((PolynomialSubsetMass.q18 Q r).filter (fun d => d ∣ m)).card ≤ 2 ^ M := by
  unfold PolynomialSubsetMass.q18
  rw [Finset.filter_image]
  apply Finset.card_image_le.trans
  exact PolynomialPrimeMultiplicity.q15 r hB hu hm hmB hM hq hlarge

end PolynomialWindowMass

end

section

/-!
# A finite incidence bound for quadratic values

Each product of splitting primes supplies one root class. The reciprocal mass
of the products bounds the total number of incidences from below, and a bound
on the number of products dividing each value controls the number of distinct inputs.
-/

open Finset PolynomialQuadraticFamily PolynomialSubsetMass
open scoped BigOperators

namespace PolynomialFiniteSieve

private theorem q27 {B d : ℕ} (hd : 0 < d) (hsize : d ≤ B) :
    (B : ℝ) / (2 * (d : ℝ)) ≤ ((B / d : ℕ) : ℝ) := by
  have hone : 1 ≤ B / d := (Nat.le_div_iff_mul_le hd).2 (by simpa using hsize)
  have hlt : B < (B / d + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self _)
  have hB : B ≤ (B / d * 2) * d :=
    hlt.le.trans (Nat.mul_le_mul_right d (by omega))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply (div_le_iff₀ (by positivity)).2
  rw [← mul_assoc]
  exact_mod_cast hB

/-- Reciprocal mass of the splitting prime products gives a lower bound on the
number of inputs, provided each input is counted by at most `M` products. -/
theorem q28 (a : ℤ) (B r M : ℕ) (Q E : Finset ℕ) {C : ℝ}
    (hM : 0 < M) (hprime : ∀ p ∈ Q, p.Prime) (hsquare : ∀ p ∈ Q, IsSquare (a : ZMod p))
    (hsize : ∀ d ∈ q18 Q r, d ≤ B)
    (hmass : C ≤ ∑ d ∈ q18 Q r, (1 : ℝ) / d)
    (hE : ∀ n ∈ Icc 1 B, ∀ d ∈ q18 Q r,
      d ∣ ((q4 a).eval (n : ℤ)).natAbs → n ∈ E)
    (hmult : ∀ n ∈ E, n ∈ Icc 1 B →
      ((q18 Q r).filter (fun d ↦ d ∣ ((q4 a).eval (n : ℤ)).natAbs)).card ≤ M) :
    C / (2 * (M : ℝ)) * (B : ℝ) ≤ (E.card : ℝ) := by
  let D := q18 Q r
  let N := (Icc 1 B).filter (· ∈ E)
  let value (n : ℕ) := ((q4 a).eval (n : ℤ)).natAbs
  have hper_modulus (d : ℕ) (hd : d ∈ D) :
      (B : ℝ) / (2 * (d : ℝ)) ≤ ((N.filter (fun n ↦ d ∣ value n)).card : ℝ) := by
    obtain ⟨hs, hsub, _⟩ := (q19 hprime).mp hd
    have hpos := Nat.pos_of_ne_zero hs.ne_zero
    have hroot : IsSquare (a : ZMod d) := by
      have h := q9 a d.primeFactors
        (fun p hp ↦ hprime p (hsub hp)) (fun p hp ↦ hsquare p (hsub hp))
      rwa [Nat.prod_primeFactors_of_squarefree hs] at h
    have hcount : B / d ≤ (N.filter (fun n ↦ d ∣ value n)).card := by
      refine (q10 a B d hpos hroot).trans (card_le_card ?_)
      intro n hn
      obtain ⟨hnB, hnd⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hnB, hE n hnB d hd hnd⟩, hnd⟩
    exact (q27 hpos (hsize d hd)).trans (by exact_mod_cast hcount)
  have hincidences : (∑ d ∈ D, (N.filter (fun n ↦ d ∣ value n)).card) ≤ E.card * M := calc
    _ = ∑ n ∈ N, (D.filter (fun d ↦ d ∣ value n)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _n ∈ N, M := sum_le_sum fun n hn ↦ hmult n (mem_filter.mp hn).2 (mem_filter.mp hn).1
    _ = N.card * M := by simp
    _ ≤ E.card * M := Nat.mul_le_mul_right M (card_le_card fun _ hn ↦ (mem_filter.mp hn).2)
  have hmass_bound : (B : ℝ) / 2 * C ≤ (E.card : ℝ) * (M : ℝ) := calc
    _ ≤ (B : ℝ) / 2 * ∑ d ∈ D, (1 : ℝ) / d :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = ∑ d ∈ D, (B : ℝ) / (2 * (d : ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun d _ ↦ by rw [div_mul_div_comm, mul_one]
    _ ≤ ∑ d ∈ D, ((N.filter (fun n ↦ d ∣ value n)).card : ℝ) := sum_le_sum hper_modulus
    _ ≤ _ := by exact_mod_cast hincidences
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  calc
    C / (2 * (M : ℝ)) * (B : ℝ) = ((B : ℝ) / 2 * C) / (M : ℝ) := by field_simp
    _ ≤ (E.card : ℝ) := (div_le_iff₀ hM').2 hmass_bound

end PolynomialFiniteSieve

end

section

/-!
# Size and cofactor bounds for the quadratic sieve

Products of `K` primes chosen from the prescribed window fit below `B`.
When such a product divides a quadratic value, its cofactor fits below `B^(1 + δ)`.
-/

open Finset
open scoped BigOperators
open OMA.S_mo_204617 (A positiveIntegersUpTo)
open PolynomialQuadraticFamily (q4)

namespace PolynomialWindowParameters

/-- Sizes and prime divisors of a product selected from the prime window. -/
theorem q29 {B δ : ℝ} {K d : ℕ} {Q : Finset ℕ}
    (hB : 2 ≤ B) (hδ : 0 < δ) (hK : 1 ≤ K) (hprime : ∀ p ∈ Q, p.Prime)
    (hlower : ∀ p ∈ Q, B ^ ((1 - δ / 2) / (K : ℝ)) < (p : ℝ))
    (hupper : ∀ p ∈ Q, (p : ℝ) ≤ B ^ (1 / (K : ℝ)))
    (hd : d ∈ PolynomialSubsetMass.q18 Q K) :
    0 < d ∧ (d : ℝ) ≤ B ∧ B ^ (1 - δ / 2) ≤ (d : ℝ) ∧
      ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ B ^ ((1 + δ) / (K : ℝ)) := by
  rw [PolynomialSubsetMass.q18, mem_image] at hd
  obtain ⟨T, hT, rfl⟩ := hd
  obtain ⟨hTQ, hTcard⟩ := mem_powersetCard.mp hT
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp ↦ hprime p (hTQ hp)
  have hdpos : 0 < ∏ p ∈ T, p := prod_pos fun p hp ↦ (hTprime p hp).pos
  have hB₀ : 0 ≤ B := by linarith
  have hK₀ : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hpow (x : ℝ) : (B ^ (x / (K : ℝ))) ^ K = B ^ x := by
    rw [← Real.rpow_mul_natCast hB₀, div_mul_cancel₀ _ hK₀.ne']
  refine ⟨hdpos, ?_, ?_, ?_⟩
  · rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _p ∈ T, B ^ (1 / (K : ℝ)) :=
        prod_le_prod (fun p _ ↦ Nat.cast_nonneg p) (fun p hp ↦ hupper p (hTQ hp))
      _ = B := by rw [prod_const, hTcard, hpow, Real.rpow_one]
  · rw [Nat.cast_prod]
    calc
      _ = ∏ _p ∈ T, B ^ ((1 - δ / 2) / (K : ℝ)) := by rw [prod_const, hTcard, hpow]
      _ ≤ _ := prod_le_prod (fun _ _ ↦ Real.rpow_nonneg hB₀ _)
        (fun p hp ↦ (hlower p (hTQ hp)).le)
  · intro p hp hpd
    have hpT := Nat.mem_primeFactors.mpr ⟨hp, hpd, hdpos.ne'⟩
    rw [Nat.primeFactors_prod hTprime] at hpT
    exact (hupper p (hTQ hpT)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (div_le_div_of_nonneg_right (by linarith) hK₀.le))

/-- Absolute quadratic values are positive and bounded by `2 * B^2 ≤ B^3`. -/
theorem q30 {a : ℤ} {n : ℕ} {B : ℝ}
    (ha : a ∈ ({-1, 2, -2} : Finset ℤ)) (hB : 2 ≤ B) (hnB : (n : ℝ) ≤ B) :
    0 < ((q4 a).eval (n : ℤ)).natAbs ∧
      (((q4 a).eval (n : ℤ)).natAbs : ℝ) ≤ 2 * B ^ (2 : ℕ) ∧
      2 * B ^ (2 : ℕ) ≤ B ^ (3 : ℕ) := by
  have hne : (q4 a).eval (n : ℤ) ≠ 0 :=
    (PolynomialQuadraticFamily.q6 a ha).not_isRoot_of_natDegree_ne_one
      (by rw [PolynomialQuadraticFamily.q5]; decide)
  have hpos : 0 < ((q4 a).eval (n : ℤ)).natAbs := Nat.pos_of_ne_zero (by simpa using hne)
  have haAbs : |(a : ℝ)| ≤ 2 := by
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num
  have hnsq : (n : ℝ) ^ (2 : ℕ) ≤ B ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg n) hnB 2
  refine ⟨hpos, ?_, ?_⟩
  · calc
      _ = |(n : ℝ) ^ (2 : ℕ) - (a : ℝ)| := by
        rw [Nat.cast_natAbs]
        simp [PolynomialQuadraticFamily.q4]
      _ ≤ |(n : ℝ) ^ (2 : ℕ)| + |(a : ℝ)| := abs_sub _ _
      _ ≤ B ^ (2 : ℕ) + 2 := by
        rw [abs_of_nonneg (sq_nonneg (n : ℝ))]
        exact add_le_add hnsq haAbs
      _ ≤ _ := by nlinarith only [hB, sq_nonneg (B - 2)]
  · rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right hB (sq_nonneg B)

/-- The size hypotheses needed by the divisor multiplicity bound. -/
theorem q31 {a : ℤ} {n : ℕ} {B : ℝ}
    (ha : a ∈ ({-1, 2, -2} : Finset ℤ)) (hB : 2 ≤ B) (hnB : (n : ℝ) ≤ B) :
    0 < ((q4 a).eval (n : ℤ)).natAbs ∧
      (((q4 a).eval (n : ℤ)).natAbs : ℝ) ≤ B ^ (3 : ℕ) := by
  obtain ⟨hpos, hquad, hcube⟩ := q30 ha hB hnB
  exact ⟨hpos, hquad.trans hcube⟩

/-- The lower size of the divisor absorbs the factor `2` in the value bound. -/
theorem q32 {B δ : ℝ} {m d c : ℕ}
    (hB : 0 < B) (hBδ : 2 ≤ B ^ (δ / 2)) (hdpos : 0 < d)
    (hdlower : B ^ (1 - δ / 2) ≤ (d : ℝ)) (hm : m = d * c)
    (hmB : (m : ℝ) ≤ 2 * B ^ (2 : ℕ)) : (c : ℝ) ≤ B ^ (1 + δ) := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hdpos : (0 : ℝ) < d)).mp
  calc
    _ = (m : ℝ) := by exact_mod_cast hm.symm
    _ ≤ 2 * B ^ (2 : ℕ) := hmB
    _ ≤ B ^ (δ / 2) * B ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hBδ (sq_nonneg B)
    _ = B ^ (1 - δ / 2) * B ^ (1 + δ) := by
      rw [← Real.rpow_add_natCast hB.ne', ← Real.rpow_add hB]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hdlower (Real.rpow_nonneg hB.le _)

/-- A quadratic value divisible by a selected prime product gives an exceptional index. -/
theorem q33 {a : ℤ} {n d K : ℕ} {Q : Finset ℕ} {B δ : ℝ}
    (ha : a ∈ ({-1, 2, -2} : Finset ℤ)) (hn : n ∈ positiveIntegersUpTo B)
    (hB : 2 ≤ B) (hδ : 0 < δ) (hK : 1 ≤ K) (hBδ : 2 ≤ B ^ (δ / 2))
    (hprime : ∀ p ∈ Q, p.Prime) (hlower : ∀ p ∈ Q, B ^ ((1 - δ / 2) / (K : ℝ)) < (p : ℝ))
    (hupper : ∀ p ∈ Q, (p : ℝ) ≤ B ^ (1 / (K : ℝ)))
    (hd : d ∈ PolynomialSubsetMass.q18 Q K) (hdiv : d ∣ ((q4 a).eval (n : ℤ)).natAbs) :
    n ∈ positiveIntegersUpTo B \ ⋃ k ∈ Set.Icc (1 : ℕ) K, A (q4 a) δ B k := by
  obtain ⟨hdpos, _, hdlower, hdprime⟩ := q29 hB hδ hK hprime hlower hupper hd
  have hnB : (n : ℝ) ≤ B := hn.2
  obtain ⟨hmpos, hmB, _⟩ := q30 ha hB hnB
  obtain ⟨c, hm⟩ := hdiv
  have hc : 0 < c := Nat.pos_of_ne_zero fun hz ↦ by
    rw [hm, hz, Nat.mul_zero] at hmpos
    exact (Nat.lt_irrefl 0) hmpos
  have hcB := q32 (by linarith) hBδ hdpos hdlower hm hmB
  exact PolynomialLargeFactorsObstruction.q24
    hn (by linarith) hδ hm hc hcB hdprime

end PolynomialWindowParameters

end

section

namespace PolynomialObstructionConclusion

open Filter
open scoped Topology
open OMA.S_mo_204617 (A positiveIntegersUpTo admissibleDeltas)
open PolynomialQuadraticFamily (q4)

/-- An eventual density obstruction from the three quadratics refutes the
simultaneous admissibility claim, even if the obstructing quadratic varies with the cutoff. -/
theorem q34
    (hdensity : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ K : ℕ, 1 ≤ K →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop, ∃ a ∈ ({-1, 2, -2} : Finset ℤ),
        c * (B : ℝ) ≤
          ((positiveIntegersUpTo (B : ℝ) \
            ⋃ k ∈ Set.Icc (1 : ℕ) K, A (q4 a) δ (B : ℝ) k).ncard : ℝ)) :
    ¬ (∀ f : Polynomial ℤ, Irreducible f → 2 ≤ f.natDegree →
      (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ f.eval n) →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, δ ∈ admissibleDeltas f) := by
  intro hmain
  let parameters : Finset ℤ := {-1, 2, -2}
  let first : ↥parameters := ⟨-1, by simp [parameters]⟩
  have hadmissible (a : ↥parameters) :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀, δ ∈ admissibleDeltas (q4 a) :=
    hmain (q4 a) (PolynomialQuadraticFamily.q6 a a.property)
      (PolynomialQuadraticFamily.q5 a).ge (PolynomialQuadraticFamily.q7 a)
  choose δ₀ hδ₀ hvalid using hadmissible
  let δmin : ℝ := Finset.univ.inf' ⟨first, Finset.mem_univ first⟩ δ₀
  have hminpos : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun a _ => hδ₀ a
  let δ : ℝ := min 1 δmin / 2
  have hδ : 0 < δ := div_pos (lt_min zero_lt_one hminpos) (by norm_num)
  have hδ1 : δ < 1 := by
    dsimp [δ]
    linarith [min_le_left (1 : ℝ) δmin]
  have hδmin : δ < δmin := by
    dsimp [δ]
    linarith [min_le_right (1 : ℝ) δmin]
  let exceptional (a : ℤ) (B : ℝ) (K : ℕ) : Set ℕ :=
    positiveIntegersUpTo B \ ⋃ k ∈ Set.Icc (1 : ℕ) K, A (q4 a) δ B k
  have hcutoff (a : ↥parameters) : ∃ κ : ℕ, 1 ≤ κ ∧
      Tendsto (fun B : ℝ => ((exceptional a B κ).ncard : ℝ) / B) atTop (𝓝 0) :=
    (hvalid a δ ⟨hδ, hδmin.trans_le (Finset.inf'_le _ (Finset.mem_univ a))⟩).2
  choose κ hκ hlim using hcutoff
  let K : ℕ := Finset.univ.sup κ
  have hκK (a : ↥parameters) : κ a ≤ K := Finset.le_sup (Finset.mem_univ a)
  obtain ⟨c, hc, hlarge⟩ := hdensity δ hδ hδ1 K ((hκ first).trans (hκK first))
  have hsmall : ∀ᶠ B : ℕ in atTop, ∀ a : ↥parameters,
      ((exceptional a (B : ℝ) (κ a)).ncard : ℝ) / (B : ℝ) < c := by
    apply Filter.eventually_all.mpr
    intro a
    exact (tendsto_order.mp ((hlim a).comp tendsto_natCast_atTop_atTop)).2 c hc
  obtain ⟨B, hlarge, hsmall, hB⟩ :=
    (hlarge.and (hsmall.and (eventually_gt_atTop (0 : ℕ)))).exists
  obtain ⟨a, ha, haB⟩ := hlarge
  let selected : ↥parameters := ⟨a, ha⟩
  have hsubset : exceptional a (B : ℝ) K ⊆ exceptional a (B : ℝ) (κ selected) := by
    intro n hn
    refine ⟨hn.1, ?_⟩
    intro hcovered
    obtain ⟨k, hk, hkA⟩ := Set.mem_iUnion₂.mp hcovered
    exact hn.2 (Set.mem_iUnion₂.mpr ⟨k, ⟨hk.1, hk.2.trans (hκK selected)⟩, hkA⟩)
  have hfinite : (exceptional a (B : ℝ) (κ selected)).Finite := by
    apply (Set.finite_Icc 1 B).subset
    intro n hn
    have hinterval : 1 ≤ n ∧ (n : ℝ) ≤ (B : ℝ) := hn.1
    exact ⟨hinterval.1, by exact_mod_cast hinterval.2⟩
  have hcard := Set.ncard_le_ncard hsubset hfinite
  have hbound : c * (B : ℝ) ≤ ((exceptional a (B : ℝ) (κ selected)).ncard : ℝ) :=
    haB.trans (by exact_mod_cast hcard)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  exact (not_lt_of_ge ((le_div_iff₀ hBpos).2 hbound)) (hsmall selected)


end PolynomialObstructionConclusion

end

section

namespace PolynomialDensityDisproof

open Filter OMA.S_mo_204617 PolynomialQuadraticFamily PolynomialWindowParameters

theorem q35 (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (K : ℕ) (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B : ℕ in atTop, ∃ a ∈ ({-1, 2, -2} : Finset ℤ),
      c * (B : ℝ) ≤ ((positiveIntegersUpTo (B : ℝ) \
        ⋃ k ∈ Set.Icc (1 : ℕ) K, A (q4 a) δ (B : ℝ) k).ncard : ℝ) := by
  classical
  let u := (1 - δ/2) / (K : ℝ)
  let v := 1 / (K : ℝ)
  have hKr : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_lt_of_lt hK)
  have hu : 0 < u := div_pos (by linarith) hKr
  have huv : u < v := (div_lt_div_iff_of_pos_right hKr).mpr (by linarith)
  let M := Nat.ceil (3 / u)
  have hM : 3 ≤ u * (M : ℝ) := PolynomialPrimeMultiplicity.q12 hu
  obtain ⟨C, hC, hprimeMass⟩ := PolynomialWindowMass.q25 hu huv K
  have hBpow : Tendsto (fun B : ℕ => (B : ℝ) ^ (δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  let N : ℕ := 2^M
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨C / (2 * (N:ℝ)), by positivity, ?_⟩
  filter_upwards [hprimeMass, eventually_ge_atTop (2 : ℕ), hBpow.eventually_ge_atTop 2] with B hmass hB hBδ
  obtain ⟨a, ha, Q, hp, hsquare, hwin, hsum⟩ := hmass
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hbig : (1 : ℝ) < B := by linarith
  let S := positiveIntegersUpTo (B : ℝ) \ ⋃ k ∈ Set.Icc (1 : ℕ) K, A (q4 a) δ (B : ℝ) k
  let E := (Finset.Icc 1 B).filter (fun n => n ∈ S)
  have hE : (E : Set ℕ) = S := by
    ext n
    change n ∈ (Finset.Icc 1 B).filter _ ↔ n ∈ S
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    exact Finset.mem_Icc.mpr ⟨h.1.1, by exact_mod_cast h.1.2⟩
  have hlo := fun p (h : p ∈ Q) => (hwin p h).1
  have hhi := fun p (h : p ∈ Q) => (hwin p h).2
  refine ⟨a, ha, ?_⟩
  change _ ≤ (S.ncard : ℝ)
  rw [← hE, Set.ncard_coe_finset]
  have hdsize (d : ℕ) (hd : d ∈ PolynomialSubsetMass.q18 Q K) : d ≤ B := by
    exact_mod_cast (q29 hBr hδ hK hp hlo hhi hd).2.1
  apply PolynomialFiniteSieve.q28 a B K N Q E hN hp hsquare hdsize hsum
  · intro n hn d hd hdiv
    have hn' := Finset.mem_Icc.mp hn
    have hpos : n ∈ positiveIntegersUpTo (B : ℝ) := ⟨hn'.1, by exact_mod_cast hn'.2⟩
    exact Finset.mem_filter.mpr ⟨hn, q33 ha hpos hBr hδ hK hBδ hp hlo hhi hd hdiv⟩
  · intro n _ hn
    have hnB : (n : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    obtain ⟨hm0, hmB⟩ := q31 ha hBr hnB
    exact PolynomialWindowMass.q26 Q K _ M _ _ hbig hu hm0 hmB hM hp hlo

end PolynomialDensityDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204617.main) := by
  exact PolynomialObstructionConclusion.q34 PolynomialDensityDisproof.q35

end
