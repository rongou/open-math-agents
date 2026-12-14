import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1

-- Step Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R2.H2.R5.H2.R3.H1.R2.H1.lean

/-!
Lower density of `sqrt(2n)`-smooth values along a single affine progression `M * (t + 1) - 1 - i`,
using Mertens' first and second theorems (via Chebyshev's upper bound and Abel summation).
-/

open Nat Finset Real Filter MeasureTheory
open scoped Classical

namespace OMA.P_Erdos396_smooth_density

noncomputable def mertensSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p

lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hlog_le : Real.log ((k + 1 : ℝ) / k) ≤ (k + 1 : ℝ) / k - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hk1.ne' hk0.ne'] at hlog_le
    have hmul : (k : ℝ) * (Real.log (k + 1) - Real.log k) ≤ 1 := by
      have h1 : (k : ℝ) * ((k + 1 : ℝ) / k - 1) = 1 := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left hlog_le hk0.le]
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    linarith

lemma log_factorial_le (n : ℕ) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hle : (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc Real.log (n ! : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log (by positivity) hle
    _ = (n : ℝ) * Real.log n := Real.log_pow _ _

lemma log_factorial_eq_sum_primes (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ p ∈ Nat.primesLE n,
      (∑ i ∈ Finset.Ico 1 (n + 1), (n / p ^ i : ℕ) : ℝ) * Real.log p := by
  have hfnz : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hpf : (n !).primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    refine ⟨fun ⟨hp, hd, _⟩ => ⟨hp.dvd_factorial.mp hd, hp⟩,
      fun ⟨hle, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle, hfnz⟩⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hfnz, Nat.prod_factorization_eq_prod_primeFactors, hpf]
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    have := (Nat.mem_primesLE.mp hp).2.ne_zero; positivity)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hlog : Nat.log p n < n + 1 := by
    by_cases hn : n = 0
    · subst hn; simp
    · exact Nat.lt_succ_of_le ((Nat.log_lt_self p hn).le)
  rw [Nat.cast_pow, Real.log_pow, Nat.factorization_factorial hpr hlog, Nat.cast_sum]

lemma sum_inv_pow_Ico_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ i ∈ Finset.Ico a b, r ^ i ≤ r ^ a / (1 - r) := by
  have hmul : (1 - r) * ∑ i ∈ Finset.Ico a b, r ^ i ≤ r ^ a := by
    rcases le_or_gt a b with hab | hab
    · have heq : (1 - r) * ∑ i ∈ Finset.Ico a b, r ^ i = r ^ a - r ^ b := by
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top hm, mul_add, ih]; ring
      have hpos : 0 ≤ r ^ b := by positivity
      linarith
    · rw [Finset.Ico_eq_empty_of_le hab.le]; simp; positivity
  exact (le_div_iff₀' (sub_pos.mpr hr1)).mpr hmul

lemma mertens_first : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |mertensSum x - Real.log x| ≤ C := by
  have hsum4 : Summable (fun m : ℕ => 4 * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  let C2 : ℝ := ∑' m : ℕ, 4 * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hC2_nn : 0 ≤ C2 := tsum_nonneg fun m => by positivity
  refine ⟨max (1 + C2) (Real.log 4) + Real.log 2, by positivity, fun x hx => ?_⟩
  let n := ⌊x⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hmx : mertensSum x = mertensSum n := by simp [mertensSum, n]
  have hlog_diff : 0 ≤ Real.log x - Real.log n ∧ Real.log x - Real.log n ≤ Real.log 2 := by
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < n := by linarith
    have hxn : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    refine ⟨sub_nonneg.mpr (Real.log_le_log hn0 hxn), ?_⟩
    rw [← Real.log_div (by linarith) hn0.ne']
    exact Real.log_le_log (by positivity) ((div_le_iff₀ hn0).mpr (by linarith))
  have htail_bound : ∀ p ∈ Nat.primesLE n,
      (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log p ≤
        (n : ℝ) * (4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    intro p hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hp0 : (0 : ℝ) < p := by positivity
    have hlogp : Real.log p ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ p) (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hgeom : ∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ) ≤
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have h1 : ∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.Ico 2 (n + 1), (n : ℝ) * ((p : ℝ)⁻¹ ^ i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [inv_pow, ← div_eq_mul_inv]
        exact_mod_cast Nat.cast_div_le (m := n) (n := p ^ i)
      refine h1.trans ?_
      rw [← Finset.mul_sum]
      have hsub : ∑ i ∈ Finset.Ico 2 (n + 1), (p : ℝ)⁻¹ ^ i ≤ ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
        refine (sum_inv_pow_Ico_le (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) 2 (n + 1)).trans_eq ?_
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    have hp_eq : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one]
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hsqrt_sq : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = p := by
      rw [← Real.rpow_add hp0]; norm_num
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hrp : (0 : ℝ) < (p : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hdiv_eq : 2 * (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
        2 / ((p : ℝ) ^ (1 / 2 : ℝ) * ((p : ℝ) - 1)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc 2 * (p : ℝ) ^ (1 / 2 : ℝ) * ((p : ℝ) ^ (1 / 2 : ℝ) * ((p : ℝ) - 1))
          = 2 * ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) * ((p : ℝ) - 1) := by ring
        _ = 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by rw [hsqrt_sq]; ring
    calc (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log p
        ≤ ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * (2 * (p : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hgeom hlogp hlog_nn (by positivity)
      _ = (n : ℝ) * (2 * (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      _ = (n : ℝ) * (2 / ((p : ℝ) ^ (1 / 2 : ℝ) * ((p : ℝ) - 1))) := by rw [hdiv_eq]
      _ ≤ (n : ℝ) * (2 / ((p : ℝ) ^ (1 / 2 : ℝ) * ((p : ℝ) / 2))) := by
          gcongr; linarith
      _ = (n : ℝ) * (4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          rw [hp_eq]; field_simp; ring
  have hsum_split : Real.log (n ! : ℝ) =
      (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p) +
      (∑ p ∈ Nat.primesLE n, (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log p) := by
    rw [log_factorial_eq_sum_primes n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← add_mul]
    congr 1
    have hsplit := Finset.sum_eq_sum_Ico_succ_bot (a := 1) (b := n + 1) (f := fun i => ((n / p ^ i : ℕ) : ℝ)) (by omega)
    simpa [pow_one] using hsplit
  have htheta : (n : ℝ) * mertensSum n - Chebyshev.theta n ≤
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ∧
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ (n : ℝ) * mertensSum n := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, mertensSum, Finset.mul_sum]
    have hfloor : n = ⌊(n : ℝ)⌋₊ := (Nat.floor_natCast n).symm
    rw [← hfloor]
    constructor
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
      have hlt : (n : ℝ) / p - 1 < ((n / p : ℕ) : ℝ) := by
        have h := Nat.lt_div_mul_add (Nat.mem_primesLE.mp hp).2.pos (a := n)
        have h' : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hp0]
        linarith
      have hmul : (n : ℝ) * (Real.log p / p) - Real.log p = ((n : ℝ) / p - 1) * Real.log p := by
        field_simp
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hlt.le (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
    · refine Finset.sum_le_sum fun p hp => ?_
      have hle : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := Nat.cast_div_le
      have hmul : (n : ℝ) * (Real.log p / p) = ((n : ℝ) / p) * Real.log p := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hle (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
  have hR2_le : ∑ p ∈ Nat.primesLE n,
      (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log p ≤ (n : ℝ) * C2 := by
    refine (Finset.sum_le_sum htail_bound).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact hsum4.sum_le_tsum (Nat.primesLE n) (fun m _ => by positivity)
  have hR2_nn : 0 ≤ ∑ p ∈ Nat.primesLE n,
      (∑ i ∈ Finset.Ico 2 (n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log p :=
    Finset.sum_nonneg fun p hp => mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h_upper : mertensSum n - Real.log n ≤ Real.log 4 := by
    have h1 := htheta.1
    have h2 := log_factorial_le n
    have h3 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ n by positivity)
    have h5 : (n : ℝ) * (mertensSum n - Real.log n - Real.log 4) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right h5 hn0
    linarith
  have h_lower : -(1 + C2) ≤ mertensSum n - Real.log n := by
    have h1 := htheta.2
    have h2 := log_factorial_ge n hn1
    have h5 : (n : ℝ) * (-(1 + C2) - (mertensSum n - Real.log n)) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right h5 hn0
    linarith
  rw [hmx, abs_le]
  constructor
  · have := le_max_left (1 + C2) (Real.log 4)
    linarith [hlog_diff.1, hlog_diff.2, h_lower]
  · have := le_max_right (1 + C2) (Real.log 4)
    linarith [hlog_diff.1, hlog_diff.2, h_upper]

lemma mertens_second_upper :
    ∀ᶠ T : ℕ in atTop, ∑ p ∈ (Nat.primesLE T).filter (Nat.sqrt T < ·), (1 : ℝ) / p ≤ 0.72 := by
  obtain ⟨C, hC0, hC⟩ := mertens_first
  let a : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) (fun n => Real.log n / n)
  have hsum_eq (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k = mertensSum t := by
    rw [mertensSum, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [a, Set.indicator_apply]
  have hT_ev : ∀ᶠ T : ℕ in atTop, 16 ≤ T ∧ 2 * C / Real.log T + 2 * C / Real.log (Real.sqrt T) ≤ 0.02 := by
    have hlim1 : Tendsto (fun T : ℕ => 2 * C / Real.log T) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hlim2 : Tendsto (fun T : ℕ => 2 * C / Real.log (Real.sqrt T)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have hlim : Tendsto (fun T : ℕ => 2 * C / Real.log T + 2 * C / Real.log (Real.sqrt T)) atTop (nhds 0) := by
      simpa using hlim1.add hlim2
    filter_upwards [eventually_ge_atTop 16, hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 0.02))] with T hT16 hTlim
    exact ⟨hT16, hTlim⟩
  filter_upwards [hT_ev] with T ⟨hT16, hTerr⟩
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT_ge16 : (16 : ℝ) ≤ T := by exact_mod_cast hT16
  have hs_ge4 : (4 : ℝ) ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (by linarith)
  have hs_le_T : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨hT_pos.le, by nlinarith⟩
  have hfloor_s : ⌊Real.sqrt T⌋₊ = Nat.sqrt T := by
    refine Nat.floor_eq_iff (Real.sqrt_nonneg _) |>.mpr ⟨?_, ?_⟩
    · exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le' T))
    · rw [Real.sqrt_lt' (by positivity)]
      exact_mod_cast (by have := Nat.lt_succ_sqrt T; rw [sq]; exact this)
  have hlhs : ∑ p ∈ (Nat.primesLE T).filter (Nat.sqrt T < ·), (1 : ℝ) / p =
      ∑ k ∈ Finset.Ioc ⌊Real.sqrt T⌋₊ ⌊(T : ℝ)⌋₊, (Real.log k)⁻¹ * a k := by
    rw [hfloor_s, Nat.floor_natCast]
    trans ∑ k ∈ (Finset.Ioc (Nat.sqrt T) T).filter Nat.Prime, (1 : ℝ) / k
    · congr 1; ext p; simp [Nat.mem_primesLE, Finset.mem_Ioc]; tauto
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hkp
      · have hlk : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hkp.pos) (by exact_mod_cast hkp.ne_one)
        simp [a, hkp]; field_simp
      · simp [a, hkp]
  have h_abel := sum_mul_eq_sub_sub_integral_mul a (f := fun u : ℝ => (Real.log u)⁻¹)
    (a := Real.sqrt T) (b := T) (Real.sqrt_nonneg _) hs_le_T
    (fun t ht => by
      have ht1 : 1 < t := by linarith [ht.1]
      have hlt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have ht0 : t ≠ 0 := by linarith
      fun_prop)
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousWithinAt.congr ?_
        (fun _ _ => deriv_inv_log_apply) deriv_inv_log_apply
      have ht1 : 1 < t := by linarith [ht.1]
      have hlt : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos ht1).ne'
      have ht0 : t ≠ 0 := by linarith
      exact ContinuousAt.continuousWithinAt <| by fun_prop)
  rw [← hlhs] at h_abel
  have hint_eq : ∫ t in Set.Ioc (Real.sqrt T) T, deriv (fun u => (Real.log u)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k =
      - ∫ t in (Real.sqrt T)..(T : ℝ), mertensSum t / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_of_le hs_le_T, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [deriv_inv_log_apply, hsum_eq]
    ring
  rw [hsum_eq, hsum_eq, hint_eq] at h_abel
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogs : 0 < Real.log (Real.sqrt T) := Real.log_pos (by linarith)
  have hbd : (Real.log T)⁻¹ * mertensSum T - (Real.log (Real.sqrt T))⁻¹ * mertensSum (Real.sqrt T) ≤
      C / Real.log T + C / Real.log (Real.sqrt T) := by
    have hmT := (abs_le.mp (hC T (by linarith))).2
    have hms := (abs_le.mp (hC (Real.sqrt T) (by linarith))).1
    have h1 : (Real.log T)⁻¹ * mertensSum T ≤ (Real.log T)⁻¹ * (Real.log T + C) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (Real.log (Real.sqrt T))⁻¹ * (Real.log (Real.sqrt T) - C) ≤
        (Real.log (Real.sqrt T))⁻¹ * mertensSum (Real.sqrt T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : (Real.log T)⁻¹ * (Real.log T + C) = 1 + C / Real.log T := by field_simp
    have e2 : (Real.log (Real.sqrt T))⁻¹ * (Real.log (Real.sqrt T) - C) = 1 - C / Real.log (Real.sqrt T) := by
      field_simp
    linarith
  have hint_le : ∫ t in (Real.sqrt T)..(T : ℝ), mertensSum t / (t * Real.log t ^ 2) ≤
      Real.log 2 + C / Real.log (Real.sqrt T) - C / Real.log T := by
    have h_integrand : ∀ t ∈ Set.uIcc (Real.sqrt T) T,
        mertensSum t / (t * Real.log t ^ 2) ≤ 1 / (t * Real.log t) + C / (t * Real.log t ^ 2) := by
      intro t ht
      rw [Set.uIcc_of_le hs_le_T] at ht
      have ht4 : 4 ≤ t := by linarith [ht.1]
      have hmt := (abs_le.mp (hC t (by linarith))).2
      have hlt : 0 < Real.log t := Real.log_pos (by linarith)
      have hdenom : 0 < t * Real.log t ^ 2 := by positivity
      calc mertensSum t / (t * Real.log t ^ 2)
          ≤ (Real.log t + C) / (t * Real.log t ^ 2) := div_le_div_of_nonneg_right (by linarith) hdenom.le
        _ = 1 / (t * Real.log t) + C / (t * Real.log t ^ 2) := by field_simp
    have h_int1 : IntervalIntegrable (fun t => mertensSum t / (t * Real.log t ^ 2)) volume (Real.sqrt T) T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_le_T]
      conv => arg 1; ext t; rw [div_eq_mul_one_div, mul_comm, ← hsum_eq]
      refine integrableOn_mul_sum_Icc a (by linarith) (ContinuousOn.integrableOn_Icc fun t ht => ?_)
      have ht1 : 1 < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact ContinuousAt.continuousWithinAt <|
        ContinuousAt.div continuousAt_const (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) (by positivity)
    have h_int2 : IntervalIntegrable (fun t => 1 / (t * Real.log t)) volume (Real.sqrt T) T := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hs_le_T] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact ContinuousAt.continuousWithinAt <|
        ContinuousAt.div continuousAt_const (continuousAt_id.mul (Real.continuousAt_log ht0)) (by positivity)
    have h_int3 : IntervalIntegrable (fun t => C / (t * Real.log t ^ 2)) volume (Real.sqrt T) T := by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hs_le_T] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact ContinuousAt.continuousWithinAt <|
        ContinuousAt.div continuousAt_const (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) (by positivity)
    have h_mono := intervalIntegral.integral_mono_on hs_le_T h_int1 (h_int2.add h_int3)
      (fun t ht => h_integrand t ((Set.uIcc_of_le hs_le_T).symm ▸ ht))
    rw [intervalIntegral.integral_add h_int2 h_int3] at h_mono
    have h_eval1 : ∫ t in (Real.sqrt T)..(T : ℝ), 1 / (t * Real.log t) = Real.log 2 := by
      have hd : ∀ t ∈ Set.uIcc (Real.sqrt T) T,
          HasDerivAt (fun u => Real.log (Real.log u)) (1 / (t * Real.log t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hs_le_T] at ht
        have ht1 : 1 < t := by linarith [ht.1]
        have hlt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
        have ht0 : t ≠ 0 := by linarith
        exact (by field_simp : t⁻¹ / Real.log t = 1 / (t * Real.log t)) ▸ (Real.hasDerivAt_log ht0).log hlt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h_int2,
        Real.log_sqrt hT_pos.le, ← Real.log_div hlogT.ne' (by positivity)]
      congr 1; field_simp
    have h_eval2 : ∫ t in (Real.sqrt T)..(T : ℝ), C / (t * Real.log t ^ 2) =
        C / Real.log (Real.sqrt T) - C / Real.log T := by
      have hd : ∀ t ∈ Set.uIcc (Real.sqrt T) T,
          HasDerivAt (fun u => -C * (Real.log u)⁻¹) (C / (t * Real.log t ^ 2)) t := by
        intro t ht
        rw [Set.uIcc_of_le hs_le_T] at ht
        have ht1 : 1 < t := by linarith [ht.1]
        have hlt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
        have ht0 : t ≠ 0 := by linarith
        have h1 := ((Real.hasDerivAt_log ht0).inv hlt).const_mul (-C)
        have h2 : (-C) * (-t⁻¹ / Real.log t ^ 2) = C / (t * Real.log t ^ 2) := by
          field_simp
        exact h2 ▸ h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h_int3]
      ring
    linarith [h_mono, h_eval1, h_eval2]
  have hlog2 := Real.log_two_lt_d9
  have hClogT : 0 ≤ 2 * C / Real.log T := by positivity
  have h_eq1 : C / Real.log T + C / Real.log T = 2 * C / Real.log T := by ring
  have h_eq2 : C / Real.log (Real.sqrt T) + C / Real.log (Real.sqrt T) = 2 * C / Real.log (Real.sqrt T) := by ring
  linarith [h_abel, hbd, hint_le, hTerr, hlog2, hClogT, h_eq1, h_eq2]

lemma card_filter_dvd_sub_le (M b p L : ℕ) (hM : 0 < M) (hp : p.Prime) (hcop : Nat.Coprime M p)
    (hbM : b ≤ M) :
    ((Finset.range L).filter (fun t => p ∣ M * (t + 1) - b)).card ≤ L / p + 1 := by
  have hp_pos : 0 < p := hp.pos
  refine (Finset.card_le_card_of_injOn (· / p) (t := Finset.range (L / p + 1)) ?_ ?_).trans (by simp)
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.le)
  · intro t₁ ht₁ t₂ ht₂ hdiv
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · exact (this ht₂ ht₁ hdiv.symm (le_of_not_ge hle)).symm
    have hsub1 : b ≤ M * (t₁ + 1) := hbM.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos _))
    have hsub2 : b ≤ M * (t₂ + 1) := hbM.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos _))
    have hd1 : p ∣ M * (t₁ + 1) - b := ht₁.2
    have hd2 : p ∣ M * (t₂ + 1) - b := ht₂.2
    have hle2 : M * (t₁ + 1) - b ≤ M * (t₂ + 1) - b :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left M (Nat.add_le_add_right hle 1)) b
    have hdiff : M * (t₂ - t₁) = (M * (t₂ + 1) - b) - (M * (t₁ + 1) - b) := by
      zify [hle, hsub1, hsub2, hle2]
      ring
    have hpd : p ∣ M * (t₂ - t₁) := hdiff ▸ Nat.dvd_sub hd2 hd1
    have hpt : p ∣ t₂ - t₁ := hcop.symm.dvd_of_dvd_mul_left hpd
    have hlt_p : t₂ - t₁ < p := by
      have h1 := Nat.div_add_mod t₁ p
      have h2 := Nat.div_add_mod t₂ p
      change t₁ / p = t₂ / p at hdiv
      rw [hdiv] at h1
      have hm1 := Nat.mod_lt t₁ hp_pos
      have hm2 := Nat.mod_lt t₂ hp_pos
      omega
    have hzero : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hpt hlt_p
    omega

theorem step_proof : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1.H1 := by
  intro i
  refine ⟨4, by norm_num, fun M hM => ?_⟩
  let b := i + 1
  have hbM : b < M := hM
  have hM2 : 2 ≤ M := by omega
  have hM0 : 0 < M := by omega
  have hpi_ev : ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 3 * x / Real.log x := by
    have hlog4 : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have h := Chebyshev.eventually_primeCounting_le (ε := 3 - Real.log 4) (by linarith)
    filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hx _
    have hlog4_eq : Real.log 4 + (3 - Real.log 4) = 3 := by ring
    rwa [hlog4_eq] at hx
  have hsqrt_atTop : Tendsto (fun T : ℕ => ((Nat.sqrt (M * T) : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    obtain ⟨N, hN⟩ := exists_nat_gt K
    refine ⟨N * N + 1, fun T hT => ?_⟩
    have h1 : N ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by nlinarith)
    exact hN.le.trans (by exact_mod_cast h1)
  have hev_pi_sqrt : ∀ᶠ T : ℕ in atTop,
      ((Nat.primeCounting (Nat.sqrt (M * T)) : ℝ) * ((Nat.sqrt (M * T) : ℝ) / (2 * M) + 2)) ≤ 0.01 * T := by
    have hlim : Tendsto (fun T : ℕ =>
        (3 * (Nat.sqrt (M * T) : ℝ) / Real.log (Nat.sqrt (M * T))) * ((Nat.sqrt (M * T) : ℝ) / (2 * M) + 2) / T)
        atTop (nhds 0) := by
      have hlim_a : Tendsto (fun T : ℕ => (3 / 2 : ℝ) / Real.log (Nat.sqrt (M * T))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hsqrt_atTop)
      have hlim_b : Tendsto (fun T : ℕ => 6 * (Nat.sqrt (M * T) : ℝ) / (T * Real.log (Nat.sqrt (M * T)))) atTop (nhds 0) := by
        have h1 : Tendsto (fun T : ℕ => 6 * (M : ℝ) / (Nat.sqrt (M * T) : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hsqrt_atTop
        have h2 : Tendsto (fun T : ℕ => (Real.log (Nat.sqrt (M * T)))⁻¹) atTop (nhds 0) :=
          (Real.tendsto_log_atTop.comp hsqrt_atTop).inv_tendsto_atTop
        refine squeeze_zero' ?_ ?_ (by simpa using h1.mul h2)
        · filter_upwards [eventually_ge_atTop 16] with T hT
          have hs4 : 4 ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by nlinarith)
          have hlog : 0 < Real.log (Nat.sqrt (M * T)) := Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt (M * T)))
          positivity
        · filter_upwards [eventually_ge_atTop 16] with T hT
          have hs4 : 4 ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by nlinarith)
          have hs_pos : (0 : ℝ) < Nat.sqrt (M * T) := by exact_mod_cast (by omega : 0 < Nat.sqrt (M * T))
          have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
          have hlog : 0 < Real.log (Nat.sqrt (M * T)) := Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt (M * T)))
          have hsq : (Nat.sqrt (M * T) : ℝ) * (Nat.sqrt (M * T) : ℝ) ≤ M * T := by
            exact_mod_cast (by simpa [sq] using Nat.sqrt_le' (M * T))
          rw [div_le_iff₀ (by positivity)]
          calc 6 * (Nat.sqrt (M * T) : ℝ)
              = (6 * ((Nat.sqrt (M * T) : ℝ) * (Nat.sqrt (M * T) : ℝ)) / (Nat.sqrt (M * T) : ℝ)) *
                  (Real.log (Nat.sqrt (M * T)))⁻¹ * Real.log (Nat.sqrt (M * T)) := by
                field_simp
            _ ≤ (6 * (M * T : ℝ) / (Nat.sqrt (M * T) : ℝ)) *
                  (Real.log (Nat.sqrt (M * T)))⁻¹ * Real.log (Nat.sqrt (M * T)) := by
                gcongr
            _ = 6 * (M : ℝ) / (Nat.sqrt (M * T) : ℝ) * (Real.log (Nat.sqrt (M * T)))⁻¹ *
                  (T * Real.log (Nat.sqrt (M * T))) := by ring
      refine squeeze_zero' ?_ ?_ (by simpa using hlim_a.add hlim_b)
      · filter_upwards [eventually_ge_atTop 16] with T hT
        have hs4 : 4 ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by nlinarith)
        have hlog : 0 < Real.log (Nat.sqrt (M * T)) := Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt (M * T)))
        positivity
      · filter_upwards [eventually_ge_atTop 16] with T hT
        have hs4 : 4 ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by nlinarith)
        have hlog : 0 < Real.log (Nat.sqrt (M * T)) := Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt (M * T)))
        have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
        have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM0
        have hsq : ((Nat.sqrt (M * T) : ℝ) ^ 2) ≤ M * T := by
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le' (M * T))
        rw [div_le_iff₀ hT_pos]
        have hcalc : (3 * (Nat.sqrt (M * T) : ℝ) / Real.log (Nat.sqrt (M * T))) * ((Nat.sqrt (M * T) : ℝ) / (2 * M) + 2) =
            (3 / 2 : ℝ) / Real.log (Nat.sqrt (M * T)) * (((Nat.sqrt (M * T) : ℝ) ^ 2) / M) +
            6 * (Nat.sqrt (M * T) : ℝ) / (T * Real.log (Nat.sqrt (M * T))) * T := by
          field_simp; ring
        rw [hcalc]
        have hleM : ((Nat.sqrt (M * T) : ℝ) ^ 2) / M ≤ T := (div_le_iff₀ hM_pos).mpr (by linarith)
        nlinarith [show (0 : ℝ) ≤ (3 / 2 : ℝ) / Real.log (Nat.sqrt (M * T)) by positivity]
    filter_upwards [hsqrt_atTop.eventually hpi_ev,
      hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 0.01)),
      eventually_ge_atTop 16] with T hpi hlimT hT16
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    rw [Nat.floor_natCast] at hpi
    have hs_nn : 0 ≤ ((Nat.sqrt (M * T) : ℝ) / (2 * M) + 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hpi hs_nn
    have h2 := (div_le_iff₀ hT_pos).mp hlimT
    linarith
  have hev_pi_T : ∀ᶠ T : ℕ in atTop, (Nat.primeCounting T : ℝ) ≤ 0.005 * T := by
    have hlim : Tendsto (fun T : ℕ => 3 / Real.log T) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hpi_ev,
      hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 0.005)),
      eventually_ge_atTop 16] with T hpi hlimT hT16
    rw [Nat.floor_natCast] at hpi
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have h1 : 3 * (T : ℝ) / Real.log T = (3 / Real.log T) * T := by ring
    exact hpi.trans (by rw [h1]; exact mul_le_mul_of_nonneg_right hlimT hT_pos.le)
  have hev_pi_MT : ∀ᶠ T : ℕ in atTop, (M : ℝ) * (Nat.primeCounting (M * T) : ℝ) ≤ 0.005 * T := by
    have hMT_atTop : Tendsto (fun T : ℕ => ((M * T : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      obtain ⟨N, hN⟩ := exists_nat_gt K
      refine ⟨N, fun T hT => hN.le.trans (by exact_mod_cast Nat.le_trans hT (Nat.le_mul_of_pos_left T hM0))⟩
    have hlim : Tendsto (fun T : ℕ => 3 * (M : ℝ) ^ 2 / Real.log (M * T)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp (by simpa using hMT_atTop))
    filter_upwards [hMT_atTop.eventually hpi_ev,
      hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 0.005)),
      eventually_ge_atTop 16] with T hpi hlimT hT16
    rw [Nat.floor_natCast] at hpi
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM0
    push_cast at hpi hlimT
    have h1 : (M : ℝ) * (Nat.primeCounting (M * T) : ℝ) ≤ (3 * (M : ℝ) ^ 2 / Real.log (M * T)) * T := by
      calc (M : ℝ) * (Nat.primeCounting (M * T) : ℝ)
          ≤ (M : ℝ) * (3 * ((M : ℝ) * T) / Real.log ((M : ℝ) * T)) := mul_le_mul_of_nonneg_left hpi hM_pos.le
        _ = (3 * (M : ℝ) ^ 2 / Real.log ((M : ℝ) * T)) * T := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hlimT hT_pos.le)
  have hev_M : ∀ᶠ T : ℕ in atTop, M < T ∧ (M : ℝ) ≤ 0.01 * T := by
    filter_upwards [eventually_ge_atTop (100 * M + 1)] with T hT
    refine ⟨by omega, ?_⟩
    have hle : (100 * M : ℝ) ≤ T := by exact_mod_cast (by omega : 100 * M ≤ T)
    linarith
  have hev := mertens_second_upper.and (hev_pi_sqrt.and (hev_pi_T.and (hev_pi_MT.and hev_M)))
  rw [eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨hmert, hpi_s, hpi_t, hpi_mt, hMT, hM_le⟩ := hT₀ T hT
  let good := (Finset.range T).filter (fun t =>
    ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p * p ≤ 2 * (M * (t + 1) - 1))
  let bad := (Finset.range T).filter (fun t =>
    ¬ ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p * p ≤ 2 * (M * (t + 1) - 1))
  have hcard_sum : good.card + bad.card = T := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  let P₁ := (Nat.primesLE (Nat.sqrt (M * T))).filter (M < ·)
  let B₁ := P₁.biUnion fun p => (Finset.range (p * p / (2 * M) + 1)).filter (fun t => p ∣ M * (t + 1) - b)
  let P₂ := (Nat.primesLE T).filter (Nat.sqrt (M * T) < ·)
  let B₂ := P₂.biUnion fun p => (Finset.range T).filter (fun t => p ∣ M * (t + 1) - b)
  let B₃ := bad.filter (fun t => ∃ p : ℕ, p.Prime ∧ T < p ∧ p ∣ M * (t + 1) - b)
  have hbad_sub : bad ⊆ Finset.range M ∪ (B₁ ∪ (B₂ ∪ B₃)) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    by_cases htM : t < M
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr htM)
    · apply Finset.mem_union_right
      rw [not_lt] at htM
      obtain ⟨p, hp, hdvd, hgt⟩ := by simpa only [not_forall, not_le] using ht.2
      have hdvd' : p ∣ M * (t + 1) - b := by
        simpa only [b, Nat.sub_sub, Nat.add_comm 1 i] using hdvd
      have hMt_pos : 1 ≤ M * (t + 1) := by nlinarith
      have hMp : M < p := by
        have h1 : M * M < 2 * (M * (t + 1) - 1) := by zify [hMt_pos]; nlinarith
        have h2 : M * M < p * p := h1.trans hgt
        by_contra! hle
        exact h2.not_ge (Nat.mul_le_mul hle hle)
      rcases le_or_gt p (Nat.sqrt (M * T)) with hp1 | hp1
      · apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        refine ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp1, hp⟩, hMp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hdvd'⟩⟩
        have h2Mt : 2 * M * t < p * p := by
          have hle2 : 2 * M * t ≤ 2 * (M * (t + 1) - 1) := by zify [hMt_pos]; nlinarith
          exact hle2.trans_lt hgt
        exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * M)).mpr (by nlinarith))
      · rcases le_or_gt p T with hp2 | hp2
        · apply Finset.mem_union_right
          apply Finset.mem_union_left
          rw [Finset.mem_biUnion]
          exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp2, hp⟩, hp1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht.1, hdvd'⟩⟩
        · apply Finset.mem_union_right
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht.1, ht.2⟩,
            ⟨p, hp, hp2, hdvd'⟩⟩
  have hB₁_card : (B₁.card : ℝ) ≤
      (Nat.primeCounting (Nat.sqrt (M * T)) : ℝ) * ((Nat.sqrt (M * T) : ℝ) / (2 * M) + 2) := by
    have h1 : B₁.card ≤ ∑ p ∈ P₁, ((Finset.range (p * p / (2 * M) + 1)).filter (fun t => p ∣ M * (t + 1) - b)).card :=
      Finset.card_biUnion_le
    have h2 : (B₁.card : ℝ) ≤ ∑ p ∈ P₁, ((Nat.sqrt (M * T) : ℝ) / (2 * M) + 2) := by
      refine (Nat.cast_le.mpr h1).trans ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_filter, Nat.mem_primesLE] at hp
      have hcop : Nat.Coprime M p := (hp.1.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM0 hp.2)).symm
      have hdiv := card_filter_dvd_sub_le M b p (p * p / (2 * M) + 1) hM0 hp.1.2 hcop hbM.le
      have hdivR : (((Finset.range (p * p / (2 * M) + 1)).filter (fun t => p ∣ M * (t + 1) - b)).card : ℝ) ≤
          ((p * p / (2 * M) + 1) / p : ℕ) + 1 := by
        exact_mod_cast hdiv
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.2.pos
      have hp_le : (p : ℝ) ≤ Nat.sqrt (M * T) := by exact_mod_cast hp.1.1
      have hstep1 : (((p * p / (2 * M) + 1) / p : ℕ) : ℝ) ≤ (((p * p / (2 * M) : ℕ) : ℝ) + 1) / p := by
        have hle : (((p * p / (2 * M) + 1) / p : ℕ) : ℝ) ≤ ((p * p / (2 * M) + 1 : ℕ) : ℝ) / p := Nat.cast_div_le
        simpa [Nat.cast_add, Nat.cast_one] using hle
      have hstep2 : ((p * p / (2 * M) : ℕ) : ℝ) ≤ (p : ℝ) * p / (2 * M) := by
        exact_mod_cast (Nat.cast_div_le (m := p * p) (n := 2 * M))
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.2.one_lt.le
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM0
      calc (((Finset.range (p * p / (2 * M) + 1)).filter (fun t => p ∣ M * (t + 1) - b)).card : ℝ)
          ≤ (((p * p / (2 * M) : ℕ) : ℝ) + 1) / p + 1 := by linarith
        _ ≤ (((p : ℝ) * p / (2 * M) + 1) / p) + 1 := by gcongr
        _ = (p : ℝ) / (2 * M) + 1 / p + 1 := by field_simp
        _ ≤ (Nat.sqrt (M * T) : ℝ) / (2 * M) + 1 + 1 := by
            gcongr
            exact div_le_one_of_le₀ hp1 (by positivity)
        _ = (Nat.sqrt (M * T) : ℝ) / (2 * M) + 2 := by ring
    refine h2.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hP₁ : P₁.card ≤ Nat.primeCounting (Nat.sqrt (M * T)) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast hP₁
  have hB₂_card : (B₂.card : ℝ) ≤
      T * (∑ p ∈ (Nat.primesLE T).filter (Nat.sqrt T < ·), (1 : ℝ) / p) + (Nat.primeCounting T : ℝ) := by
    have h1 : B₂.card ≤ ∑ p ∈ P₂, ((Finset.range T).filter (fun t => p ∣ M * (t + 1) - b)).card :=
      Finset.card_biUnion_le
    have h2 : (B₂.card : ℝ) ≤ ∑ p ∈ P₂, ((T : ℝ) / p + 1) := by
      refine (Nat.cast_le.mpr h1).trans ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_filter, Nat.mem_primesLE] at hp
      have hs_ge : M ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by nlinarith [hMT])
      have hMp : M < p := hs_ge.trans_lt hp.2
      have hcop : Nat.Coprime M p := (hp.1.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM0 hMp)).symm
      have hdiv := card_filter_dvd_sub_le M b p T hM0 hp.1.2 hcop hbM.le
      have hdivR : (((Finset.range T).filter (fun t => p ∣ M * (t + 1) - b)).card : ℝ) ≤
          (T / p : ℕ) + 1 := by exact_mod_cast hdiv
      have hstep : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / p := Nat.cast_div_le
      linarith
    have hP₂_sub : P₂ ⊆ (Nat.primesLE T).filter (Nat.sqrt T < ·) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, (Nat.sqrt_le_sqrt (Nat.le_mul_of_pos_left T hM0)).trans_lt hp.2⟩
    have hsum_P₂ : ∑ p ∈ P₂, ((T : ℝ) / p + 1) = (T : ℝ) * (∑ p ∈ P₂, (1 : ℝ) / p) + (P₂.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
    have hsum_sub : ∑ p ∈ P₂, (1 : ℝ) / p ≤ ∑ p ∈ (Nat.primesLE T).filter (Nat.sqrt T < ·), (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hP₂_sub (fun _ _ _ => by positivity)
    have hcard_P₂ : P₂.card ≤ Nat.primeCounting T := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hcard_P₂R : (P₂.card : ℝ) ≤ Nat.primeCounting T := by exact_mod_cast hcard_P₂
    linarith [mul_le_mul_of_nonneg_left hsum_sub (Nat.cast_nonneg T)]
  have hB₃_card : (B₃.card : ℝ) ≤ (M : ℝ) * (Nat.primeCounting (M * T) : ℝ) := by
    let f : ℕ → ℕ × ℕ := fun t =>
      if h : ∃ p : ℕ, p.Prime ∧ T < p ∧ p ∣ M * (t + 1) - b then
        let p := h.choose
        ((M * (t + 1) - b) / p, p)
      else (0, 0)
    have hinj : Set.InjOn f (B₃ : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
      have h1 := ht₁.2
      have h2 := ht₂.2
      dsimp [f] at heq
      rw [dif_pos h1, dif_pos h2, Prod.mk.injEq] at heq
      obtain ⟨hk_eq, hp_eq⟩ := heq
      set p₁ := h1.choose
      set p₂ := h2.choose
      have hp₁ : p₁.Prime ∧ T < p₁ ∧ p₁ ∣ M * (t₁ + 1) - b := h1.choose_spec
      have hp₂ : p₂.Prime ∧ T < p₂ ∧ p₂ ∣ M * (t₂ + 1) - b := h2.choose_spec
      have hm1 : (M * (t₁ + 1) - b) / p₁ * p₁ = M * (t₁ + 1) - b := Nat.div_mul_cancel hp₁.2.2
      have hm2 : (M * (t₂ + 1) - b) / p₂ * p₂ = M * (t₂ + 1) - b := Nat.div_mul_cancel hp₂.2.2
      have hsub_eq : M * (t₁ + 1) - b = M * (t₂ + 1) - b := by
        rw [← hm1, ← hm2, hk_eq, hp_eq]
      have hbm1 : b ≤ M * (t₁ + 1) := hbM.le.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos _))
      have hbm2 : b ≤ M * (t₂ + 1) := hbM.le.trans (Nat.le_mul_of_pos_right M (Nat.succ_pos _))
      have heqM : M * (t₁ + 1) = M * (t₂ + 1) := by omega
      have := Nat.mul_left_cancel hM0 heqM
      omega
    have hmap : Set.MapsTo f (B₃ : Set ℕ) ((Finset.Ico 1 M ×ˢ Nat.primesLE (M * T) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      have ht_range := (Finset.mem_filter.mp ht.1).1
      rw [Finset.mem_range] at ht_range
      have h1 := ht.2
      dsimp [f]
      rw [dif_pos h1, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Nat.mem_primesLE]
      set p := h1.choose
      have hp : p.Prime ∧ T < p ∧ p ∣ M * (t + 1) - b := h1.choose_spec
      have hpos : 0 < M * (t + 1) - b := by
        have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos _)
        omega
      have hleMT : M * (t + 1) - b ≤ M * T := by
        have : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht_range
        omega
      have hpMT : p ≤ M * T := (Nat.le_of_dvd hpos hp.2.2).trans hleMT
      have hk_pos : 1 ≤ (M * (t + 1) - b) / p := Nat.div_pos (Nat.le_of_dvd hpos hp.2.2) hp.1.pos
      have hk_lt : (M * (t + 1) - b) / p < M := by
        rw [Nat.div_lt_iff_lt_mul hp.1.pos]
        exact hleMT.trans_lt (Nat.mul_lt_mul_of_pos_left hp.2.1 hM0)
      exact ⟨⟨hk_pos, hk_lt⟩, ⟨hpMT, hp.1⟩⟩
    have hcard_le := Finset.card_le_card_of_injOn f hmap hinj
    rw [Finset.card_product, Nat.card_Ico, Nat.primesLE_card_eq_primeCounting] at hcard_le
    have hMsub : (M - 1) * Nat.primeCounting (M * T) ≤ M * Nat.primeCounting (M * T) :=
      Nat.mul_le_mul_right _ (Nat.sub_le M 1)
    exact_mod_cast hcard_le.trans hMsub
  have hbad_le : (bad.card : ℝ) ≤ (M : ℝ) + B₁.card + B₂.card + B₃.card := by
    have h1 : bad.card ≤ (Finset.range M).card + (B₁.card + (B₂.card + B₃.card)) :=
      (Finset.card_le_card hbad_sub).trans <| (Finset.card_union_le _ _).trans <|
        Nat.add_le_add_left ((Finset.card_union_le _ _).trans <|
          Nat.add_le_add_left (Finset.card_union_le _ _) _) _
    rw [Finset.card_range] at h1
    have h1R : (bad.card : ℝ) ≤ M + (B₁.card + (B₂.card + B₃.card)) := by exact_mod_cast h1
    linarith
  have hB₂_bound : (B₂.card : ℝ) ≤ 0.725 * T := by
    have h1 := mul_le_mul_of_nonneg_left hmert (Nat.cast_nonneg T)
    linarith
  have hbad_tot : (bad.card : ℝ) ≤ 0.75 * T := by linarith
  have hgood : (T : ℝ) ≤ 4 * (good.card : ℝ) := by
    have hsumR : (good.card : ℝ) + (bad.card : ℝ) = T := by exact_mod_cast hcard_sum
    linarith
  exact_mod_cast hgood

end OMA.P_Erdos396_smooth_density

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R1.H1 :=
  OMA.P_Erdos396_smooth_density.step_proof
