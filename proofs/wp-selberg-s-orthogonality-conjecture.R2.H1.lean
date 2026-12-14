import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R2

/-!
# Proof of Mertens' Second Theorem with Bounded Remainder (wp-selberg-s-orthogonality-conjecture.R2.H1)

Credit: @bigdegenenergy

We prove Mertens' second theorem `∑_{p ≤ x} 1 / p = log (log x) + O(1)` for all `x ≥ 2`:
1. Establish Mertens' first theorem `∑_{p ≤ x} (log p) / p = log x + O(1)` from Legendre's formula
   for `v_p(n!)`, Stirling's lower bound on `log(n!)`, Chebyshev's upper bound `θ(n) ≤ (log 4) n`,
   and an elementary telescoping bound for `∑_{k ≥ 2} (log k) / (k (k - 1))`.
2. Apply Abel summation (`sum_mul_eq_sub_integral_mul₁`) to `c_p = (log p) / p` with weight
   `f(t) = (log t)⁻¹` and evaluate the main integral `∫_2^x t⁻¹ / log t dt = log(log x) - log(log 2)`.
-/

namespace MertensSecondTheoremProof

open scoped BigOperators

noncomputable def primeLogDivTerm (k : ℕ) : ℝ :=
  if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0

noncomputable def mertensFirstSum (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogDivTerm k

lemma primeFactors_factorial_eq (n : ℕ) :
    (Nat.factorial n).primeFactors = (Finset.Icc 0 n).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, Nat.factorial_ne_zero, ne_eq, not_false_eq_true, and_true,
    Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
  exact ⟨fun ⟨hp, hdvd⟩ => ⟨(hp.dvd_factorial.mp hdvd), hp⟩,
    fun ⟨hle, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle⟩⟩

lemma log_factorial_eq_sum_primes (n : ℕ) :
    Real.log ((Nat.factorial n : ℕ) : ℝ) =
      ∑ p ∈ (Finset.Icc 0 n).filter Nat.Prime,
        (((Nat.factorial n).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hprod := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  rw [primeFactors_factorial_eq] at hprod
  conv_lhs => rw [hprod]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp_prime.ne_zero)

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ (Nat.factorial n).factorization p := by
  have hlog : Nat.log p n < n + 2 := Nat.lt_of_le_of_lt (Nat.log_le_self p n) (by omega)
  rw [Nat.factorization_factorial hp hlog]
  have hmem : 1 ∈ Finset.Ico 1 (n + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  simpa using Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) hmem

lemma factorization_factorial_le_div_add {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.factorial n).factorization p ≤ n / p + (n / p) / (p - 1) := by
  have hlog1 : Nat.log p n < n + 2 := Nat.lt_of_le_of_lt (Nat.log_le_self p n) (by omega)
  have hlog2 : Nat.log p (n / p) < n + 1 :=
    Nat.lt_of_le_of_lt ((Nat.log_le_self p (n / p)).trans (Nat.div_le_self n p)) (by omega)
  have hrec : (Nat.factorial n).factorization p =
      n / p + (Nat.factorial (n / p)).factorization p := by
    rw [Nat.factorization_factorial hp hlog1, Nat.factorization_factorial hp hlog2]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 2), pow_one]
    congr 1
    rw [← Finset.sum_Ico_add' (fun i => n / p ^ i) 1 (n + 1) 1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
  rw [hrec]
  exact Nat.add_le_add_left (Nat.factorization_factorial_le_div_pred hp (n / p)) (n / p)

lemma log_div_mul_sub_one_le {x : ℝ} (hx : 2 ≤ x) :
    Real.log x / (x * (x - 1)) ≤ 6 * (1 / Real.sqrt (x - 1) - 1 / Real.sqrt x) := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt1_pos : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.mpr hx1_pos
  have hlog : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 := Real.log_sqrt hx_pos.le
    have h2 := Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hstep1 : Real.log x / (x * (x - 1)) ≤ (2 * Real.sqrt x) / (x * (x - 1)) := by
    gcongr
  refine hstep1.trans ?_
  have hprod_le : Real.sqrt (x - 1) * Real.sqrt x ≤ 2 * (x - 1) := by
    rw [← Real.sqrt_mul hx1_pos.le]
    refine (Real.sqrt_le_iff).mpr ⟨by linarith, ?_⟩
    nlinarith
  have hdiff :
      Real.sqrt (x - 1) ≤ 3 * (x - 1) * (Real.sqrt x - Real.sqrt (x - 1)) := by
    have hsq : (Real.sqrt x - Real.sqrt (x - 1)) * (Real.sqrt x + Real.sqrt (x - 1)) = 1 := by
      calc
        (Real.sqrt x - Real.sqrt (x - 1)) * (Real.sqrt x + Real.sqrt (x - 1))
            = Real.sqrt x ^ 2 - Real.sqrt (x - 1) ^ 2 := by ring
        _ = x - (x - 1) := by rw [Real.sq_sqrt hx_pos.le, Real.sq_sqrt hx1_pos.le]
        _ = 1 := by ring
    have hsum_pos : 0 < Real.sqrt x + Real.sqrt (x - 1) := by positivity
    have hmul :
        Real.sqrt (x - 1) * (Real.sqrt x + Real.sqrt (x - 1)) ≤
          3 * (x - 1) * ((Real.sqrt x - Real.sqrt (x - 1)) *
            (Real.sqrt x + Real.sqrt (x - 1))) := by
      calc
        Real.sqrt (x - 1) * (Real.sqrt x + Real.sqrt (x - 1))
            = Real.sqrt (x - 1) * Real.sqrt x + Real.sqrt (x - 1) ^ 2 := by ring
        _ = Real.sqrt (x - 1) * Real.sqrt x + (x - 1) := by rw [Real.sq_sqrt hx1_pos.le]
        _ ≤ 2 * (x - 1) + (x - 1) := by linarith
        _ = 3 * (x - 1) * ((Real.sqrt x - Real.sqrt (x - 1)) *
            (Real.sqrt x + Real.sqrt (x - 1))) := by rw [hsq]; ring
    exact le_of_mul_le_mul_right (by simpa [mul_assoc] using hmul) hsum_pos
  rw [div_sub_div _ _ hsqrt1_pos.ne' hsqrt_pos.ne', div_le_iff₀ (by positivity)]
  have hrew :
      6 * ((1 * Real.sqrt x - Real.sqrt (x - 1) * 1) / (Real.sqrt (x - 1) * Real.sqrt x)) *
          (x * (x - 1)) =
        2 * Real.sqrt x * (3 * (x - 1) * (Real.sqrt x - Real.sqrt (x - 1))) /
          Real.sqrt (x - 1) := by
    field_simp [hsqrt_pos.ne', hsqrt1_pos.ne']
    rw [Real.sq_sqrt hx_pos.le]
    ring
  rw [hrew, le_div_iff₀ hsqrt1_pos]
  nlinarith

lemma sum_prime_log_div_mul_sub_one_le (n : ℕ) :
    (∑ p ∈ (Finset.Icc 0 n).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 6 := by
  have hsub : (Finset.Icc 0 n).filter Nat.Prime ⊆ Finset.Ico 2 (n + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Finset.mem_Ico.mpr ⟨hp.2.two_le, Nat.lt_succ_of_le hp.1.2⟩
  have hle1 :
      (∑ p ∈ (Finset.Icc 0 n).filter Nat.Prime,
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        ∑ k ∈ Finset.Ico 2 (n + 1), Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
    have hk2 : 2 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
    have hden_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    exact div_nonneg hlog_nonneg hden_pos.le
  refine hle1.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle2 :
        (∑ k ∈ Finset.Ico 2 (n + 1), Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤
          ∑ k ∈ Finset.Ico 2 (n + 1),
            6 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact log_div_mul_sub_one_le (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
    refine hle2.trans ?_
    rw [← Finset.mul_sum]
    have htele :
        (∑ k ∈ Finset.Ico 2 (n + 1),
            (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ))) =
          ∑ m ∈ Finset.range (n - 1),
            (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) := by
      have hn1 : n + 1 = 2 + (n - 1) := by omega
      rw [hn1, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by simp) fun m _ => ?_
      have hc1 : ((2 + m : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hc2 : ((2 + m : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hc1, hc2]
    rw [htele, Finset.sum_range_sub' (fun m => 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) (n - 1)]
    have hnonneg : 0 ≤ 1 / Real.sqrt ((n - 1 + 1 : ℕ) : ℝ) := by positivity
    simp only [zero_add, Nat.cast_one, Real.sqrt_one, div_one]
    linarith

lemma mertensFirstSum_nat_eq (n : ℕ) :
    mertensFirstSum (n : ℝ) =
      ∑ p ∈ (Finset.Icc 0 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
  unfold mertensFirstSum primeLogDivTerm
  rw [Nat.floor_natCast, Finset.sum_filter]

lemma mertensFirstSum_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
    |mertensFirstSum (n : ℝ) - Real.log (n : ℝ)| ≤ 7 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Upper bound: S n ≤ log n + log 4 ≤ log n + 3 ≤ log n + 7
  have hupper : mertensFirstSum (n : ℝ) ≤ Real.log (n : ℝ) + 7 := by
    have hsum_lb :
        (n : ℝ) * mertensFirstSum (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
          Real.log ((Nat.factorial n : ℕ) : ℝ) := by
      rw [mertensFirstSum_nat_eq, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
        log_factorial_eq_sum_primes, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
      have hdiv_gt : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hmod : n < (n / p + 1) * p := by
          have h1 := Nat.div_add_mod n p
          have h2 := Nat.mod_lt n hp_prime.pos
          nlinarith
        have hmod_r : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hmod
        rw [div_sub_one hp_pos.ne', div_le_iff₀ hp_pos]
        linarith
      have hfac_lb : ((n / p : ℕ) : ℝ) ≤ (((Nat.factorial n).factorization p : ℕ) : ℝ) := by
        exact_mod_cast div_le_factorization_factorial hp_prime n
      have hterm :
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
            ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hdiv_gt.trans hfac_lb) hlog_nonneg
    have htheta : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
    have hfac_ub : Real.log ((Nat.factorial n : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hle : ((Nat.factorial n : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_le_pow n
      have hpos : (0 : ℝ) < ((Nat.factorial n : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos n
      calc
        Real.log ((Nat.factorial n : ℕ) : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
          Real.log_le_log hpos hle
        _ = (n : ℝ) * Real.log (n : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hmul : (n : ℝ) * mertensFirstSum (n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) + 7) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hn_pos
  -- Lower bound: log n - 7 ≤ S n
  have hlower : Real.log (n : ℝ) - 7 ≤ mertensFirstSum (n : ℝ) := by
    have hsum_ub :
        Real.log ((Nat.factorial n : ℕ) : ℝ) ≤
          (n : ℝ) * mertensFirstSum (n : ℝ) +
            (n : ℝ) * ∑ p ∈ (Finset.Icc 0 n).filter Nat.Prime,
              Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [mertensFirstSum_nat_eq, log_factorial_eq_sum_primes, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_two : 2 ≤ p := hp_prime.two_le
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_two
        linarith
      have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
      have hfac_ub :
          (((Nat.factorial n).factorization p : ℕ) : ℝ) ≤
            (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hnat :
            (((Nat.factorial n).factorization p : ℕ) : ℝ) ≤
              ((n / p : ℕ) : ℝ) + (((n / p) / (p - 1) : ℕ) : ℝ) := by
          exact_mod_cast factorization_factorial_le_div_add hp_prime n
        have hd1 : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := Nat.cast_div_le
        have hd2 : (((n / p) / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          calc
            (((n / p) / (p - 1) : ℕ) : ℝ) ≤ ((n / p : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) :=
              Nat.cast_div_le
            _ = ((n / p : ℕ) : ℝ) / ((p : ℝ) - 1) := by
              rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
            _ ≤ ((n : ℝ) / (p : ℝ)) / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right hd1 hp1_pos.le
            _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := div_div _ _ _
        linarith
      have hterm :
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) =
            ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) := by
        ring
      rw [hterm]
      exact mul_le_mul_of_nonneg_right hfac_ub hlog_nonneg
    have hstirling : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log ((Nat.factorial n : ℕ) : ℝ) := by
      have hs := Stirling.le_log_factorial_stirling (by omega : n ≠ 0)
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hlog2pi : 0 ≤ Real.log (2 * Real.pi) :=
        Real.log_nonneg (by linarith [Real.two_le_pi])
      linarith
    have htail := sum_prime_log_div_mul_sub_one_le n
    have hmul : (n : ℝ) * (Real.log (n : ℝ) - 7) ≤ (n : ℝ) * mertensFirstSum (n : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul hn_pos
  rw [abs_le]
  constructor <;> linarith

lemma mertensFirstSum_real_bounds {t : ℝ} (ht : 2 ≤ t) :
    |mertensFirstSum t - Real.log t| ≤ 8 := by
  set n := ⌊t⌋₊
  have hn2 : 2 ≤ n := Nat.le_floor ht
  have hn1 : 1 ≤ n := by omega
  have hSn : mertensFirstSum t = mertensFirstSum (n : ℝ) := by
    unfold mertensFirstSum
    rw [Nat.floor_natCast]
  have h1 := mertensFirstSum_nat_bounds hn1
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
  have ht_lt : t - 1 < (n : ℝ) := Nat.sub_one_lt_floor t
  have hhalf_le : t / 2 ≤ (n : ℝ) := by linarith
  have hlog_ub : Real.log (n : ℝ) ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast hn1) hn_le
  have hlog_lb : Real.log t - Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_div (by linarith) two_ne_zero]
    exact Real.log_le_log (by linarith) hhalf_le
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  rw [hSn]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

lemma continuousOn_inv_div_log_sq (b : ℝ) :
    ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Icc 2 b) := by
  refine ContinuousOn.div (continuousOn_inv₀.mono ?_) ((Real.continuousOn_log.mono ?_).pow 2) ?_
  · intro t ht; exact ne_of_gt (by linarith [ht.1])
  · intro t ht; exact ne_of_gt (by linarith [ht.1])
  · intro t ht
    have hpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact pow_ne_zero 2 hpos.ne'

lemma continuousOn_inv_div_log (b : ℝ) :
    ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc 2 b) := by
  refine ContinuousOn.div (continuousOn_inv₀.mono ?_) (Real.continuousOn_log.mono ?_) ?_
  · intro t ht; exact ne_of_gt (by linarith [ht.1])
  · intro t ht; exact ne_of_gt (by linarith [ht.1])
  · intro t ht; exact (Real.log_pos (by linarith [ht.1])).ne'

theorem mertens_second : OMA.R_wp_selberg_s_orthogonality_conjecture_R2.H1 := by
  refine ⟨1 + 16 / Real.log 2 + |Real.log (Real.log 2)|, fun x hx => ?_⟩
  set b : ℝ := (x : ℝ)
  have hb2 : 2 ≤ b := by dsimp [b]; exact_mod_cast hx
  have hb1 : 1 < b := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_ge : Real.log 2 ≤ Real.log b := Real.log_le_log zero_lt_two hb2
  have hlogb_pos : 0 < Real.log b := lt_of_lt_of_le hlog2_pos hlogb_ge
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  have hf_diff : ∀ t ∈ Set.Icc 2 b, DifferentiableAt ℝ f t := by
    intro t ht
    exact Real.differentiableAt_inv_log (by linarith [ht.1]) (by linarith [ht.1])
      (by linarith [ht.1])
  have hderiv_eq : deriv f = fun t : ℝ => -t⁻¹ / Real.log t ^ 2 := Real.deriv_inv_log
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc 2 b) := by
    rw [hderiv_eq]
    have hcont : ContinuousOn (fun t : ℝ => -t⁻¹ / Real.log t ^ 2) (Set.Icc 2 b) :=
      (continuousOn_inv_div_log_sq b).neg.congr (fun _ _ => neg_div _ _)
    exact hcont.integrableOn_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ (c := primeLogDivTerm) (f := f)
    (by simp [primeLogDivTerm]) (by simp [primeLogDivTerm]) b hf_diff hf_int
  have hlhs :
      (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, f k * primeLogDivTerm k) =
        ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hIcc : Finset.Icc 0 ⌊b⌋₊ = Finset.range (x + 1) := by
      rw [Nat.floor_natCast]
      ext k
      simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]
      omega
    rw [hIcc]
    unfold primeLogDivTerm
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogp_ne : Real.log (p : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne'
    dsimp [f]
    field_simp [hlogp_ne]
  rw [← hlhs, habel]
  change |(f b * mertensFirstSum b -
      ∫ t in Set.Ioc 2 b, deriv f t * mertensFirstSum t) - Real.log (Real.log b)| ≤ _
  -- Bound the boundary term `f b * mertensFirstSum b`
  have hbound_term1 : |f b * mertensFirstSum b| ≤ 1 + 8 / Real.log 2 := by
    have hSb := mertensFirstSum_real_bounds hb2
    have hsplit : f b * mertensFirstSum b =
        1 + (mertensFirstSum b - Real.log b) / Real.log b := by
      dsimp [f]
      field_simp [hlogb_pos.ne']
      ring
    have hquot : |(mertensFirstSum b - Real.log b) / Real.log b| ≤ 8 / Real.log 2 := by
      rw [abs_div, abs_of_pos hlogb_pos]
      exact (div_le_div_of_nonneg_right hSb hlogb_pos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hlog2_pos hlogb_ge)
    rw [hsplit]
    have htri := abs_add_le (1 : ℝ) ((mertensFirstSum b - Real.log b) / Real.log b)
    norm_num at htri
    linarith
  -- Bound the integral difference
  set u : ℝ → ℝ := fun t => -(deriv f t * mertensFirstSum t)
  set v : ℝ → ℝ := fun t => t⁻¹ / Real.log t
  have hu_int : MeasureTheory.IntegrableOn u (Set.Ioc 2 b) := by
    have h1 : MeasureTheory.IntegrableOn (fun t => deriv f t * mertensFirstSum t) (Set.Icc 2 b) :=
      integrableOn_mul_sum_Icc (c := primeLogDivTerm) (m := 0) (by norm_num : (0 : ℝ) ≤ 2) hf_int
    exact h1.neg.mono_set Set.Ioc_subset_Icc_self
  have hv_int : MeasureTheory.IntegrableOn v (Set.Ioc 2 b) :=
    (continuousOn_inv_div_log b).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hw_int : MeasureTheory.IntegrableOn (fun t : ℝ => 8 * (t⁻¹ / Real.log t ^ 2)) (Set.Ioc 2 b) :=
    ((continuousOn_inv_div_log_sq b).const_smul (8 : ℝ)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_main : ∫ t in Set.Ioc 2 b, v t = Real.log (Real.log b) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hb2]
    exact integral_inv_div_log one_lt_two hb1
  have hint_err_eval :
      ∫ t in Set.Ioc 2 b, 8 * (t⁻¹ / Real.log t ^ 2) =
        8 * ((Real.log 2)⁻¹ - (Real.log b)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hb2, intervalIntegral.integral_const_mul,
      integral_inv_div_log_sq one_lt_two hb1]
  have hint_diff :
      |(∫ t in Set.Ioc 2 b, u t) - (∫ t in Set.Ioc 2 b, v t)| ≤ 8 / Real.log 2 := by
    rw [← MeasureTheory.integral_sub hu_int hv_int]
    have hnorm := MeasureTheory.norm_integral_le_integral_norm (fun t => u t - v t)
      (μ := MeasureTheory.volume.restrict (Set.Ioc 2 b))
    simp only [Real.norm_eq_abs] at hnorm
    have hmono :
        (∫ t in Set.Ioc 2 b, |u t - v t|) ≤
          ∫ t in Set.Ioc 2 b, 8 * (t⁻¹ / Real.log t ^ 2) := by
      refine MeasureTheory.setIntegral_mono_on (hu_int.sub hv_int).norm hw_int
        measurableSet_Ioc fun t ht => ?_
      have ht2 : 2 ≤ t := le_of_lt ht.1
      have ht_pos : 0 < t := by linarith
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hSt := mertensFirstSum_real_bounds ht2
      have hpoint : u t - v t = (t⁻¹ / Real.log t ^ 2) * (mertensFirstSum t - Real.log t) := by
        dsimp [u, v]
        rw [hderiv_eq]
        dsimp
        field_simp [ht_pos.ne', hlogt_pos.ne']
      have hker_nonneg : 0 ≤ t⁻¹ / Real.log t ^ 2 := by positivity
      rw [hpoint, abs_mul, abs_of_nonneg hker_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right hSt hker_nonneg
    have hpos_inv : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr hlogb_pos.le
    rw [hint_err_eval] at hmono
    have hinv_eq : 8 * (Real.log 2)⁻¹ = 8 / Real.log 2 := div_eq_mul_inv 8 (Real.log 2) |>.symm
    linarith
  have hneg_int :
      -(∫ t in Set.Ioc 2 b, deriv f t * mertensFirstSum t) = ∫ t in Set.Ioc 2 b, u t := by
    rw [← MeasureTheory.integral_neg]
  have hcomb :
      (f b * mertensFirstSum b - ∫ t in Set.Ioc 2 b, deriv f t * mertensFirstSum t) -
          Real.log (Real.log b) =
        (f b * mertensFirstSum b) + ((∫ t in Set.Ioc 2 b, u t) - (∫ t in Set.Ioc 2 b, v t)) -
          Real.log (Real.log 2) := by
    linarith [hneg_int, hint_main]
  rw [hcomb]
  have htri1 := abs_sub (f b * mertensFirstSum b +
    ((∫ t in Set.Ioc 2 b, u t) - (∫ t in Set.Ioc 2 b, v t))) (Real.log (Real.log 2))
  have htri2 := abs_add_le (f b * mertensFirstSum b)
    ((∫ t in Set.Ioc 2 b, u t) - (∫ t in Set.Ioc 2 b, v t))
  have h16 : (8 : ℝ) / Real.log 2 + 8 / Real.log 2 = 16 / Real.log 2 := by ring
  linarith

end MertensSecondTheoremProof

theorem OMA.solution : OMA.R_wp_selberg_s_orthogonality_conjecture_R2.H1 :=
  MertensSecondTheoremProof.mertens_second
