import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical

/-!
# Proof of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3` (Matomäki–Radziwiłł (9.1) for `f = 1`: long-window density of `S`)

Inclusion–exclusion over the intervals `[P_j, Q_j]` (at most `√(log X)` subsets, since `Q_j ≤ exp √(log X)`
forces `2^j ≤ √(log X)`), Brun's pure sieve on each interval `[a, b]` with level `≈ exp(O(√(log X) log log X))`,
and a factorial tail bound give the same main term `len · ∏ (1 - 1/p)` in the window and in `[X, 2X]`, with
total error `≪ 1 / log X`. Mertens and Bonferroni lemmas copied from the merged proof
`proofs/Erdos1100.erdos_1100.parts.i.lean` (credit: @siraustin). -/

namespace SieveDev


/-- Auxiliary function `F(k) = k log k - k` for elementary Stirling bounds. -/
private noncomputable def stirF (k : ℕ) : ℝ :=
  (k : ℝ) * log (k : ℝ) - (k : ℝ)

private lemma stirF_step_lower (k : ℕ) (hk : 1 ≤ k) :
    stirF k - stirF (k - 1) ≤ log (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [stirF]
  · have hk1 : (1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by positivity
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hlog : log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 :=
      log_le_sub_one_of_pos (div_pos hk_pos hkm1_pos)
    have hmul : ((k - 1 : ℕ) : ℝ) * log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog hkm1_pos.le
      have h2 : ((k - 1 : ℕ) : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1) = 1 := by
        field_simp [hkm1_pos.ne']
        linarith [hcast]
      linarith
    rw [log_div hk_pos.ne' hkm1_pos.ne'] at hmul
    unfold stirF
    rw [hcast] at hmul ⊢
    linarith

private lemma stirF_step_upper (k : ℕ) (hk : 1 ≤ k) :
    log (k : ℝ) ≤ stirF (k + 1) - stirF k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog : log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
    log_le_sub_one_of_pos (div_pos hk_pos hkp1_pos)
  have hmul : ((k + 1 : ℕ) : ℝ) * log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ -1 := by
    have h1 := mul_le_mul_of_nonneg_left hlog hkp1_pos.le
    have h2 : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = -1 := by
      field_simp [hkp1_pos.ne']
      push_cast
      ring
    linarith
  rw [log_div hk_pos.ne' hkp1_pos.ne'] at hmul
  unfold stirF
  push_cast at hmul ⊢
  linarith

private lemma sum_log_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * log (N : ℝ) - (N : ℝ) ≤ ∑ n ∈ Icc 1 N, log (n : ℝ) ∧
    ∑ n ∈ Icc 1 N, log (n : ℝ) ≤ (N : ℝ) * log (N : ℝ) - (N : ℝ) + log (N : ℝ) + 2 := by
  have hlow : ∑ n ∈ Icc 1 N, (stirF n - stirF (n - 1)) ≤ ∑ n ∈ Icc 1 N, log (n : ℝ) :=
    sum_le_sum fun k hk => stirF_step_lower k (mem_Icc.mp hk).1
  have hhigh : ∑ n ∈ Icc 1 N, log (n : ℝ) ≤ ∑ n ∈ Icc 1 N, (stirF (n + 1) - stirF n) :=
    sum_le_sum fun k hk => stirF_step_upper k (mem_Icc.mp hk).1
  have htel1_all : ∀ M : ℕ, ∑ n ∈ Icc 1 M, (stirF n - stirF (n - 1)) = stirF M - stirF 0 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
      simp only [Nat.add_sub_cancel]; ring
  have htel2_all : ∀ M : ℕ, ∑ n ∈ Icc 1 M, (stirF (n + 1) - stirF n) = stirF (M + 1) - stirF 1 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
      ring
  have htel1 := htel1_all N
  have htel2 := htel2_all N
  have hF0 : stirF 0 = 0 := by simp [stirF]
  have hF1 : stirF 1 = -1 := by simp [stirF]
  constructor
  · rw [htel1, hF0, sub_zero] at hlow
    exact hlow
  · rw [htel2, hF1] at hhigh
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_step : log ((N : ℝ) + 1) - log (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [← log_div (by positivity) hN_pos.ne']
      have := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) hN_pos)
      have hdiv : ((N : ℝ) + 1) / (N : ℝ) - 1 = 1 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
      linarith
    have hN_mul : (N : ℝ) * (log ((N : ℝ) + 1) - log (N : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_step hN_pos.le
      rwa [mul_one_div_cancel hN_pos.ne'] at this
    have h1N : (1 : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast hN
    unfold stirF at hhigh
    push_cast at hhigh
    nlinarith

/-- Double-counting identity `∑_{n=1}^N log n = ∑_{d=1}^N Λ(d) * ⌊N/d⌋`. -/
private lemma sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Icc 1 N, log (n : ℝ) = ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∑ n ∈ Icc 1 N, log (n : ℝ) =
      ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then Λ d else 0 := by
    refine sum_congr rfl fun n hn => ?_
    have hn_pos : 0 < n := (mem_Icc.mp hn).1
    have hn_le : n ≤ N := (mem_Icc.mp hn).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hdn, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos, le_trans (Nat.le_of_dvd hn_pos hdn) hn_le⟩, hdn⟩
    · rintro ⟨-, hdn⟩
      exact ⟨hdn, hn_pos.ne'⟩
  rw [h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  have hd_pos : 0 < d := (mem_Icc.mp hd).1
  have hcard : ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
    have hbij : ((Icc 1 N).filter (fun n => d ∣ n)) = (Icc 1 (N / d)).image (fun k => d * k) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; push Not at hk0; interval_cases k; simp at hn1
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnN)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd_pos hk1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hkdiv⟩,
          dvd_mul_right d k⟩
    rw [hbij, card_image_of_injective _ (mul_right_injective₀ hd_pos.ne'), Nat.card_Icc]
    exact Nat.add_sub_cancel (N / d) 1
  exact hcard

/-- Mertens' first theorem for `Λ`: `|∑_{d=1}^N Λ(d)/d - log N| ≤ 12` for all `N ≥ 1`. -/
private lemma mertens_first_vonMangoldt (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - log (N : ℝ)| ≤ 12 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum := sum_log_eq_sum_vonMangoldt_mul_div N
  have hbounds := sum_log_bounds N hN
  have hpsi : ∑ d ∈ Icc 1 N, Λ d ≤ (log 4 + 4) * (N : ℝ) := by
    have hEq : ∑ d ∈ Icc 1 N, Λ d = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine sum_congr ?_ fun _ _ => rfl
      ext d; simp only [mem_Icc, mem_Ioc]; omega
    rw [hEq]
    exact Chebyshev.psi_le_const_mul_self hN_pos.le
  have hlog4 : log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, log_pow]
    push_cast
    have h2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hupper : ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) ≤
      (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (mem_Icc.mp hd).1; positivity
    have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self N d
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_le hΛ
      _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hlower : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - ∑ d ∈ Icc 1 N, Λ d ≤
      ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (mem_Icc.mp hd).1; positivity
    have hdiv_ge : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have h1 : N < (N / d + 1) * d := by
        have := Nat.div_add_mod N d
        have hmod : N % d < d := Nat.mod_lt N (mem_Icc.mp hd).1
        nlinarith
      have h2 : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1
      have h3 : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr h2
      linarith
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc (N : ℝ) * (Λ d / (d : ℝ)) - Λ d = Λ d * ((N : ℝ) / (d : ℝ) - 1) := by ring
      _ ≤ Λ d * ((N / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hdiv_ge hΛ
  have hlogN_le : log (N : ℝ) ≤ (N : ℝ) := by
    have := log_le_sub_one_of_pos hN_pos; linarith
  have h1 : (N : ℝ) * log (N : ℝ) - (N : ℝ) ≤ (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    linarith [hbounds.1, hsum, hupper]
  have h2 : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) ≤
      (N : ℝ) * log (N : ℝ) + 10 * (N : ℝ) := by
    have h2N : (2 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    nlinarith [hbounds.2, hsum, hlower, hpsi, hlog4, hlogN_le, h2N]
  rw [abs_le]
  constructor
  · have : (N : ℝ) * (-12) ≤ (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - log (N : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hN_pos
  · have : (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - log (N : ℝ)) ≤ (N : ℝ) * 12 := by
      nlinarith
    exact le_of_mul_le_mul_left this hN_pos

/-- Bound on the non-prime contribution `∑_{d ≤ N, ¬d.Prime} Λ(d)/d ≤ 40`. -/
private lemma sum_vonMangoldt_not_prime_div_le (N : ℕ) :
    ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤ 40 := by
  have hcov : (Icc 1 N).filter (fun d => ¬d.Prime) ⊆
      (range (N + 1)).biUnion fun k =>
        (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro d hd
    simp only [mem_filter, mem_Icc] at hd
    simp only [mem_biUnion, mem_range, mem_filter, mem_Ico]
    refine ⟨Nat.log 2 d, ?_, ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) d⟩, hd.2⟩
    have hlt : Nat.log 2 d < d := Nat.log_lt_self 2 (by omega)
    omega
  have hdisj : Set.PairwiseDisjoint (range (N + 1) : Set ℕ) fun k =>
      (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [disjoint_left]
    intro d hda hdb
    simp only [mem_filter, mem_Ico] at hda hdb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  have h1 : ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
      ∑ k ∈ range (N + 1),
        ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hcov fun d _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hstep : ∀ k : ℕ,
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
        2 * sqrt 2 * ((k + 1 : ℝ) * (sqrt 2)⁻¹ ^ k) := by
    intro k
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hle_div : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
        (∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d) / ((2 ^ k : ℕ) : ℝ) := by
      rw [sum_div]
      refine sum_le_sum fun d hd => ?_
      have hd_ge : 2 ^ k ≤ d := (mem_Ico.mp (mem_filter.mp hd).1).1
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hpow_pos (by exact_mod_cast hd_ge)
    have hsub_psi : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d ≤
        Chebyshev.psi ((2 ^ (k + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      intro d hd
      simp only [mem_filter, mem_Ico, mem_Ioc] at hd ⊢
      have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
      exact ⟨⟨by omega, le_of_lt hd.1.2⟩, hd.2⟩
    have hdiff := Chebyshev.psi_sub_theta_le (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this)
    have hlog2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hsqrt_pow_aux : ∀ j : ℕ, sqrt ((2 : ℝ) ^ j) = (sqrt 2) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ m ih => rw [pow_succ, sqrt_mul (by positivity), ih, pow_succ]
    have hsqrt_pow : sqrt ((2 ^ (k + 1) : ℕ) : ℝ) = sqrt 2 * (sqrt 2) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', sqrt_mul (by norm_num), hsqrt_pow_aux]
    have hpow2 : ((2 ^ k : ℕ) : ℝ) = (sqrt 2) ^ k * (sqrt 2) ^ k := by
      rw [← mul_pow, mul_self_sqrt (by norm_num)]; norm_cast
    have hlog_pow : log ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (k + 1 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
      push_cast
      nlinarith
    have hnum : 2 * sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * log ((2 ^ (k + 1) : ℕ) : ℝ) ≤
        2 * sqrt 2 * (sqrt 2) ^ k * (k + 1 : ℝ) := by
      rw [hsqrt_pow]
      have hpos1 : 0 ≤ 2 * (sqrt 2 * (sqrt 2) ^ k) := by positivity
      nlinarith
    calc ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ)
        ≤ (2 * sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * log ((2 ^ (k + 1) : ℕ) : ℝ)) /
            ((2 ^ k : ℕ) : ℝ) := by
          exact le_trans hle_div (div_le_div_of_nonneg_right (le_trans hsub_psi hdiff) hpow_pos.le)
      _ ≤ (2 * sqrt 2 * (sqrt 2) ^ k * (k + 1 : ℝ)) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hpow_pos.le
      _ = 2 * sqrt 2 * ((k + 1 : ℝ) * (sqrt 2)⁻¹ ^ k) := by
          rw [hpow2, inv_pow]
          have hs_ne : (sqrt 2) ^ k ≠ 0 := by positivity
          field_simp [hs_ne]
  set r : ℝ := (sqrt 2)⁻¹
  have hs2_gt : (7 : ℝ) / 5 < sqrt 2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt : sqrt 2 < (3 : ℝ) / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 5 / 7 := by
    rw [show r = (sqrt 2)⁻¹ from rfl, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have h1mr_ge : (2 : ℝ) / 7 < 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hident : ∀ M : ℕ, (1 - r) * ∑ k ∈ range M, ((k + 1 : ℝ) * r ^ k) =
      (∑ k ∈ range M, r ^ k) - (M : ℝ) * r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have hgeom0 : ∀ M : ℕ, (1 - r) * ∑ k ∈ range M, r ^ k = 1 - r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeom : ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤ 1 / (1 - r) ^ 2 := by
    rw [le_div_iff₀ (pow_pos h1mr_pos 2)]
    have hA : (1 - r) * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤
        ∑ k ∈ range (N + 1), r ^ k := by
      rw [hident]
      have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) := by positivity
      linarith
    have hB : (1 - r) * ∑ k ∈ range (N + 1), r ^ k ≤ 1 := by
      rw [hgeom0]
      have : (0 : ℝ) ≤ r ^ (N + 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hA h1mr_pos.le
    calc (∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k)) * (1 - r) ^ 2
        = (1 - r) * ((1 - r) * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k)) := by ring
      _ ≤ (1 - r) * ∑ k ∈ range (N + 1), r ^ k := hmul
      _ ≤ 1 := hB
  have hsum_step : ∑ k ∈ range (N + 1),
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
      2 * sqrt 2 * (1 / (1 - r) ^ 2) := by
    calc _ ≤ ∑ k ∈ range (N + 1), (2 * sqrt 2 * ((k + 1 : ℝ) * r ^ k)) :=
            sum_le_sum fun k _ => hstep k
      _ = 2 * sqrt 2 * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) := by
            rw [mul_sum]
      _ ≤ 2 * sqrt 2 * (1 / (1 - r) ^ 2) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hfinal : 2 * sqrt 2 * (1 / (1 - r) ^ 2) ≤ 40 := by
    have hsq : (4 : ℝ) / 49 ≤ (1 - r) ^ 2 := by nlinarith
    have hinv : 1 / (1 - r) ^ 2 ≤ 49 / 4 := by
      rw [div_le_iff₀ (pow_pos h1mr_pos 2)]
      nlinarith
    nlinarith
  exact le_trans (le_trans h1 hsum_step) hfinal

/-- Mertens' first theorem for primes: `|∑_{p ≤ N} log p / p - log N| ≤ 52` for all `N ≥ 1`. -/
lemma mertens_first_nat (N : ℕ) (hN : 1 ≤ N) :
    |∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ) - log (N : ℝ)| ≤ 52 := by
  have hsplit : ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) =
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ)) +
      (∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime (fun d => Λ d / (d : ℝ))]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have h1 := mertens_first_vonMangoldt N hN
  have h2 := sum_vonMangoldt_not_prime_div_le N
  have h3 : 0 ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) :=
    sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  rw [hsplit] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-- Mertens' second theorem on an integer interval `(a, b]` (`2 ≤ a ≤ b`):
`|∑_{a < p ≤ b} 1/p - log (log b / log a)| ≤ 160 / log a`. -/
lemma mertens_second_Ioc_nat {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
      log (log (b : ℝ) / log (a : ℝ))| ≤ 160 / log (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hloga_pos : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < a))
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [div_self hloga_pos.ne']
    positivity
  -- Define `A n = ∑_{p ≤ n} log p / p` and `R n = A n - log n`.
  let A : ℕ → ℝ := fun n => ∑ p ∈ (Icc 1 n).filter Nat.Prime, log (p : ℝ) / (p : ℝ)
  let R : ℕ → ℝ := fun n => A n - log (n : ℝ)
  have hR : ∀ n : ℕ, 1 ≤ n → |R n| ≤ 52 := fun n hn => mertens_first_nat n hn
  have hdiff : ∀ n : ℕ, 2 ≤ n →
      (if n.Prime then (1 : ℝ) / (n : ℝ) else 0) = (A n - A (n - 1)) / log (n : ℝ) := by
    intro n hn
    have hlogn_ne : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hIcc : Icc 1 n = insert n (Icc 1 (n - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : n ∉ Icc 1 (n - 1) := by simp only [mem_Icc]; omega
    have hAdiff : A n - A (n - 1) = if n.Prime then log (n : ℝ) / (n : ℝ) else 0 := by
      simp only [A, hIcc]
      by_cases hp : n.Prime
      · rw [filter_insert, if_pos hp, sum_insert]
        · simp [hp]
        · intro h; exact hnotmem (mem_filter.mp h).1
      · rw [filter_insert, if_neg hp]
        simp [hp]
    rw [hAdiff]
    split_ifs with hp
    · field_simp [hlogn_ne]
    · simp
  have hsum_eq : ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Icc (a + 1) b, (A n - A (n - 1)) / log (n : ℝ) := by
    rw [sum_filter]
    have hIoc : Ioc a b = Icc (a + 1) b := by ext k; simp only [mem_Ioc, mem_Icc]; omega
    rw [hIoc]
    refine sum_congr rfl fun n hn => ?_
    exact hdiff n (by have := (mem_Icc.mp hn).1; omega)
  -- Abel summation (summation by parts) on `Icc (a+1) b`:
  have habel_all : ∀ m : ℕ,
      ∑ n ∈ Icc (a + 1) (a + 1 + m), (A n - A (n - 1)) / log (n : ℝ) =
      A (a + 1 + m) / log ((a + 1 + m : ℕ) : ℝ) - A a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (a + m), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, Icc_self, sum_singleton, Nat.add_sub_cancel]
      have hIcc_empty : Icc (a + 1) a = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [hIcc_empty, sum_empty, add_zero]
      ring
    | succ m ih =>
      have h1 : Icc (a + 1) (a + 1 + (m + 1)) = insert (a + 1 + (m + 1)) (Icc (a + 1) (a + 1 + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp only [mem_Icc]; omega), ih]
      rw [h2, sum_insert (by simp only [mem_Icc]; omega)]
      have hsub1 : a + 1 + (m + 1) - 1 = a + 1 + m := by omega
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hsub1, hadd1]
      ring
  have habel : ∑ n ∈ Icc (a + 1) b, (A n - A (n - 1)) / log (n : ℝ) =
      A b / log (b : ℝ) - A a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
    have hm := habel_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  -- Substitute `A n = log n + R n` into `habel`:
  have hA_eq : ∀ n, A n = log (n : ℝ) + R n := fun n => by simp [R]
  have hlogb_pos : 0 < log (b : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogap1_pos : 0 < log ((a + 1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < a + 1))
  have hstep_pos : ∀ n ∈ Icc (a + 1) (b - 1),
      0 ≤ 1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
    have hln : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hln hle)
  -- Telescoping of `∑_{n=a+1}^{b-1} (1 / log n - 1 / log (n+1)) = 1 / log(a+1) - 1 / log b`:
  have htel_inv_all : ∀ m : ℕ, ∑ n ∈ Icc (a + 1) (a + m),
      (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
      1 / log ((a + 1 : ℕ) : ℝ) - 1 / log ((a + 1 + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      have : Icc (a + 1) (a + 0) = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ m ih =>
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp only [mem_Icc]; omega), ih]
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hadd1]; ring
  have htel_inv : ∑ n ∈ Icc (a + 1) (b - 1),
      (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
      1 / log ((a + 1 : ℕ) : ℝ) - 1 / log (b : ℝ) := by
    have hm := htel_inv_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  -- Telescoping of `∑_{n=a+1}^{b-1} (log(log(n+1)) - log(log n)) = log(log b) - log(log(a+1))`:
  have htel_ll_all : ∀ m : ℕ, ∑ n ∈ Icc (a + 1) (a + m),
      (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))) =
      log (log ((a + 1 + m : ℕ) : ℝ)) - log (log ((a + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      have : Icc (a + 1) (a + 0) = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ m ih =>
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp only [mem_Icc]; omega), ih]
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hadd1]; ring
  have htel_ll : ∑ n ∈ Icc (a + 1) (b - 1),
      (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))) =
      log (log (b : ℝ)) - log (log ((a + 1 : ℕ) : ℝ)) := by
    have hm := htel_ll_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  -- Compare each main term `log n * (1/log n - 1/log(n+1))` with `log(log(n+1)) - log(log n)`:
  have hterm_cmp : ∀ n ∈ Icc (a + 1) (b - 1),
      |log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
        (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))| ≤
      1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
    have hln_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hln1_pos : 0 < log ((n + 1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hln_le : log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
    -- Let `u = log(n+1) / log n ≥ 1`. Then `1 - 1/u ≤ log u ≤ u - 1`.
    have hlow : 1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ) ≤
        log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) := by
      rw [← log_div hln1_pos.ne' hln_pos.ne']
      have h1 := log_le_sub_one_of_pos (div_pos hln_pos hln1_pos)
      rw [log_div hln_pos.ne' hln1_pos.ne'] at h1
      rw [log_div hln1_pos.ne' hln_pos.ne']
      linarith
    have hhigh : log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) ≤
        log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) - 1 := by
      rw [← log_div hln1_pos.ne' hln_pos.ne']
      exact log_le_sub_one_of_pos (div_pos hln1_pos hln_pos)
    have hLHS : log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
        1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ) := by
      field_simp [hln_pos.ne', hln1_pos.ne']
    have hgap_log : log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) ≤ 1 := by
      rw [← log_div (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0)]
      have h1 := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) (by positivity : (0 : ℝ) < (n : ℝ)))
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        push_cast; linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
      linarith
    have hdiff_bound : (log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) - 1) -
        (1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ)) ≤
        1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) := by
      have hid : (log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) - 1) -
          (1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ)) =
          (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) *
            (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
        field_simp [hln_pos.ne', hln1_pos.ne']
      rw [hid]
      have hnonneg : 0 ≤ 1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hln_pos hln_le)
      nlinarith
    rw [hLHS, abs_le]
    constructor <;> linarith
  -- Bound `|log(log(a+1)) - log(log a)| ≤ 1 / log a` and `|1 - log a / log(a+1)| ≤ 1 / log a`:
  have hlog_step_a : log ((a + 1 : ℕ) : ℝ) - log (a : ℝ) ≤ 1 := by
    rw [← log_div (by positivity : ((a + 1 : ℕ) : ℝ) ≠ 0) ha_pos.ne']
    have h1 := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ha_pos)
    have h2 : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]
      push_cast; linarith [show (2 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha]
    linarith
  have hll_a : 0 ≤ log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)) ∧
      log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)) ≤ 1 / log (a : ℝ) := by
    have hle : log (a : ℝ) ≤ log ((a + 1 : ℕ) : ℝ) :=
      log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1))
    constructor
    · exact sub_nonneg.mpr (log_le_log hloga_pos hle)
    · rw [← log_div hlogap1_pos.ne' hloga_pos.ne']
      have h1 := log_le_sub_one_of_pos (div_pos hlogap1_pos hloga_pos)
      have h2 : log ((a + 1 : ℕ) : ℝ) / log (a : ℝ) - 1 =
          (log ((a + 1 : ℕ) : ℝ) - log (a : ℝ)) / log (a : ℝ) := by
        field_simp [hloga_pos.ne']
      rw [h2] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right hlog_step_a hloga_pos.le)
  have hbd_a : 0 ≤ 1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) ∧
      1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) ≤ 1 / log (a : ℝ) := by
    have hle : log (a : ℝ) ≤ log ((a + 1 : ℕ) : ℝ) :=
      log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1))
    constructor
    · rw [sub_nonneg, div_le_one hlogap1_pos]; exact hle
    · have h1 : 1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) =
          (log ((a + 1 : ℕ) : ℝ) - log (a : ℝ)) / log ((a + 1 : ℕ) : ℝ) := by
        field_simp [hlogap1_pos.ne']
      rw [h1]
      calc (log ((a + 1 : ℕ) : ℝ) - log (a : ℝ)) / log ((a + 1 : ℕ) : ℝ)
          ≤ 1 / log ((a + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hlog_step_a hlogap1_pos.le
        _ ≤ 1 / log (a : ℝ) := one_div_le_one_div_of_le hloga_pos hle
  -- Combine all terms cleanly!
  have hlog_div : log (log (b : ℝ) / log (a : ℝ)) =
      log (log (b : ℝ)) - log (log (a : ℝ)) :=
    log_div hlogb_pos.ne' hloga_pos.ne'
  rw [hsum_eq, habel, hlog_div]
  have hdecomp :
      A b / log (b : ℝ) - A a / log ((a + 1 : ℕ) : ℝ) +
        (∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) -
        (log (log (b : ℝ)) - log (log (a : ℝ))) =
      (R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ) +
        ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) +
      ((1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
        (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)))) +
      ∑ n ∈ Icc (a + 1) (b - 1),
        (log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
          (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))) := by
    have hsplit_sum : ∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Icc (a + 1) (b - 1), log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) +
        (∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [hA_eq n]; ring
    rw [hsplit_sum, sum_sub_distrib, htel_ll, hA_eq b, hA_eq a]
    have hbb : (log (b : ℝ) + R b) / log (b : ℝ) = 1 + R b / log (b : ℝ) := by
      field_simp [hlogb_pos.ne']
    have haa : (log (a : ℝ) + R a) / log ((a + 1 : ℕ) : ℝ) =
        log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) + R a / log ((a + 1 : ℕ) : ℝ) := by
      ring
    rw [hbb, haa]; ring
  rw [hdecomp]
  have hinv_le : 1 / log (b : ℝ) ≤ 1 / log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos (log_le_log ha_pos (by exact_mod_cast hab))
  have hinv_ap1_le : 1 / log ((a + 1 : ℕ) : ℝ) ≤ 1 / log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos (log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1)))
  have hR_sum : |∑ n ∈ Icc (a + 1) (b - 1),
      R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))| ≤
      52 / log (a : ℝ) := by
    calc _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              |R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              52 * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
            refine sum_le_sum fun n hn => ?_
            rw [abs_mul, abs_of_nonneg (hstep_pos n hn)]
            exact mul_le_mul_of_nonneg_right (hR n (by have := (mem_Icc.mp hn).1; omega)) (hstep_pos n hn)
      _ = 52 * (1 / log ((a + 1 : ℕ) : ℝ) - 1 / log (b : ℝ)) := by
            rw [← mul_sum, htel_inv]
      _ ≤ 52 / log (a : ℝ) := by
            have : 0 ≤ 1 / log (b : ℝ) := by positivity
            linarith [show 52 * (1 / log ((a + 1 : ℕ) : ℝ)) ≤ 52 * (1 / log (a : ℝ)) by linarith,
                      show 52 * (1 / log (a : ℝ)) = 52 / log (a : ℝ) by ring]
  have hmain_sum : |∑ n ∈ Icc (a + 1) (b - 1),
      (log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
        (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))))| ≤
      1 / log (a : ℝ) := by
    calc _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              |log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
                (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) :=
            sum_le_sum hterm_cmp
      _ = 1 / log ((a + 1 : ℕ) : ℝ) - 1 / log (b : ℝ) := htel_inv
      _ ≤ 1 / log (a : ℝ) := by
            have : 0 ≤ 1 / log (b : ℝ) := by positivity
            linarith
  have hRb : |R b / log (b : ℝ)| ≤ 52 / log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlogb_pos]
    calc |R b| / log (b : ℝ) ≤ 52 / log (b : ℝ) :=
          div_le_div_of_nonneg_right (hR b (by omega)) hlogb_pos.le
      _ ≤ 52 / log (a : ℝ) := by
          have : 52 / log (b : ℝ) = 52 * (1 / log (b : ℝ)) := by ring
          have : 52 / log (a : ℝ) = 52 * (1 / log (a : ℝ)) := by ring
          linarith
  have hRa : |R a / log ((a + 1 : ℕ) : ℝ)| ≤ 52 / log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlogap1_pos]
    calc |R a| / log ((a + 1 : ℕ) : ℝ) ≤ 52 / log ((a + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hR a (by omega)) hlogap1_pos.le
      _ ≤ 52 / log (a : ℝ) := by
          have : 52 / log ((a + 1 : ℕ) : ℝ) = 52 * (1 / log ((a + 1 : ℕ) : ℝ)) := by ring
          have : 52 / log (a : ℝ) = 52 * (1 / log (a : ℝ)) := by ring
          linarith
  have hmid : |(1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
      (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)))| ≤ 1 / log (a : ℝ) := by
    rw [abs_le]; constructor <;> linarith [hbd_a.1, hbd_a.2, hll_a.1, hll_a.2]
  have htri1 := abs_add_le
    ((R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) +
    ((1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
      (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)))))
    (∑ n ∈ Icc (a + 1) (b - 1),
      (log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
        (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))))
  have htri2 := abs_add_le
    (R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)))
    ((1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
      (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ))))
  have htri3 := abs_add_le
    (R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ))
    (∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)))
  have htri4 := abs_sub (R b / log (b : ℝ)) (R a / log ((a + 1 : ℕ) : ℝ))
  have h160 : 52 / log (a : ℝ) + 52 / log (a : ℝ) + 52 / log (a : ℝ) +
      1 / log (a : ℝ) + 1 / log (a : ℝ) ≤ 160 / log (a : ℝ) := by
    have : 0 ≤ (log (a : ℝ))⁻¹ := by positivity
    ring_nf; linarith
  linarith

/-- Upper bound `∑_{p ≤ N} 1/p ≤ log (log N) + 400` for all `N ≥ 3`. -/
lemma sum_inv_primes_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ log (log (N : ℝ)) + 400 := by
  have hsplit : (Icc 1 N).filter Nat.Prime =
      insert 2 ((Ioc 2 N).filter Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_insert, mem_Ioc]
    constructor
    · rintro ⟨⟨hp1, hpN⟩, hp⟩
      rcases eq_or_lt_of_le hp.two_le with rfl | hgt
      · left; rfl
      · right; exact ⟨⟨hgt, hpN⟩, hp⟩
    · rintro (rfl | ⟨⟨hgt, hpN⟩, hp⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpN⟩, hp⟩
  rw [hsplit, sum_insert (by simp)]
  have hm := mertens_second_Ioc_nat (a := 2) (b := N) le_rfl (by omega)
  rw [abs_le] at hm
  have hlog2_pos : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ log (2 : ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    rw [log_div (by norm_num) (by norm_num), log_one, zero_sub] at h
    linarith
  have hlog2_le : log (2 : ℝ) ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlogN_pos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hll2 : -log (log (2 : ℝ)) ≤ 1 := by
    have := log_le_sub_one_of_pos (div_pos one_pos hlog2_pos)
    rw [log_div one_ne_zero hlog2_pos.ne', log_one, zero_sub] at this
    have hinv : 1 / log (2 : ℝ) ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
    linarith
  have hdiv160 : 160 / log (2 : ℝ) ≤ 320 := by
    rw [div_le_iff₀ hlog2_pos]; linarith
  have hlog_div : log (log (N : ℝ) / log (2 : ℝ)) =
      log (log (N : ℝ)) - log (log (2 : ℝ)) :=
    log_div hlogN_pos.ne' hlog2_pos.ne'
  push_cast at hm ⊢
  linarith [hm.2, hlog_div, hll2, hdiv160]

/-- Sum of `ω n` over `n < N` is bounded by `N * (log (log N) + 400)` for `N ≥ 3`. -/
lemma sum_omega_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ n ∈ range N, (ω n : ℝ) ≤ (N : ℝ) * (log (log (N : ℝ)) + 400) := by
  have hω_eq : ∀ n ∈ range N, (ω n : ℝ) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, if p ∣ n ∧ 0 < n then (1 : ℝ) else 0 := by
    intro n hn
    have hn_lt : n < N := mem_range.mp hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
      change (n.primeFactors.card : ℝ) = _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hp, hpn, -⟩
        exact ⟨⟨⟨hp.pos, le_trans (Nat.le_of_dvd hn_pos hpn) (le_of_lt hn_lt)⟩, hp⟩, hpn, hn_pos⟩
      · rintro ⟨⟨-, hp⟩, hpn, -⟩
        exact ⟨hp, hpn, hn_pos.ne'⟩
  calc ∑ n ∈ range N, (ω n : ℝ)
      = ∑ n ∈ range N, ∑ p ∈ (Icc 1 N).filter Nat.Prime,
          if p ∣ n ∧ 0 < n then (1 : ℝ) else 0 := sum_congr rfl hω_eq
    _ = ∑ p ∈ (Icc 1 N).filter Nat.Prime, ∑ n ∈ range N,
          if p ∣ n ∧ 0 < n then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime, (N : ℝ) / (p : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have hsub : (range N).filter (fun n => p ∣ n ∧ 0 < n) ⊆
              (Icc 1 (N / p)).image (fun k => p * k) := by
            intro n hn
            simp only [mem_filter, mem_range, mem_image, mem_Icc] at hn ⊢
            obtain ⟨hnN, ⟨k, rfl⟩, hpos⟩ := hn
            refine ⟨k, ⟨?_, ?_⟩, rfl⟩
            · by_contra hk0; push Not at hk0; interval_cases k; simp at hpos
            · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; omega)
          have hcard : ((range N).filter (fun n => p ∣ n ∧ 0 < n)).card ≤ N / p := by
            calc _ ≤ ((Icc 1 (N / p)).image (fun k => p * k)).card := card_le_card hsub
              _ ≤ (Icc 1 (N / p)).card := card_image_le
              _ = N / p := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (N / p) 1
          calc (((range N).filter (fun n => p ∣ n ∧ 0 < n)).card : ℝ)
              ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hcard
            _ ≤ (N : ℝ) / (p : ℝ) := by
                rw [le_div_iff₀ (by positivity)]
                exact_mod_cast Nat.div_mul_le_self N p
    _ = (N : ℝ) * ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
    _ ≤ (N : ℝ) * (log (log (N : ℝ)) + 400) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_le N hN) (Nat.cast_nonneg N)

/-- Bound on `∑_{p ≤ Y} log p / (p - 1) ≤ 2 * log Y + 120` for `Y ≥ 1`. -/
lemma sum_prime_log_div_sub_one (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ p ∈ (Icc 1 Y).filter Nat.Prime, log (p : ℝ) / ((p : ℝ) - 1) ≤
      2 * log (Y : ℝ) + 120 := by
  have h1 : ∑ p ∈ (Icc 1 Y).filter Nat.Prime, log (p : ℝ) / ((p : ℝ) - 1) ≤
      2 * ∑ p ∈ (Icc 1 Y).filter Nat.Prime, log (p : ℝ) / (p : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hlog_nn : 0 ≤ log (p : ℝ) := log_nonneg (by linarith)
    have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    rw [show 2 * (log (p : ℝ) / (p : ℝ)) = log (p : ℝ) * (2 / (p : ℝ)) by ring,
        show log (p : ℝ) / ((p : ℝ) - 1) = log (p : ℝ) * (1 / ((p : ℝ) - 1)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hlog_nn
    rw [div_le_div_iff₀ hsub_pos hp_pos]
    linarith
  have hm := mertens_first_nat Y hY
  rw [abs_le] at hm
  linarith [h1, hm.2]

/- ## Section 3: Finite-Degree Bonferroni (Truncated Inclusion-Exclusion) -/

/-- Exact alternating binomial partial sum:
for `r ≥ 1`, `∑_{k=0}^m (-1)^k * C(r, k) = (-1)^m * C(r - 1, m)`. -/
private lemma alt_sum_choose (r m : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ range (m + 1), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) =
      (-1 : ℝ) ^ m * (Nat.choose (r - 1) m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hpascal : Nat.choose r (m + 1) = Nat.choose (r - 1) m + Nat.choose (r - 1) (m + 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.choose_succ_succ, add_comm]
    rw [hpascal, Nat.cast_add, pow_succ]
    ring

/-- Bonferroni upper and lower bounds for the indicator of `r = 0`:
for any `d₀ : ℕ` and `r : ℕ`,
`∑_{k=0}^{2*d₀+1} (-1)^k C(r, k) ≤ (if r = 0 then 1 else 0) ≤ ∑_{k=0}^{2*d₀} (-1)^k C(r, k)`. -/
lemma bonferroni_indicator (r d₀ : ℕ) :
    ∑ k ∈ range (2 * d₀ + 2), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) ≤
      (if r = 0 then (1 : ℝ) else 0) ∧
    (if r = 0 then (1 : ℝ) else 0) ≤
      ∑ k ∈ range (2 * d₀ + 1), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · constructor
    · rw [sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      · simp
    · rw [sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      · simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    simp only [if_neg hr0]
    constructor
    · rw [alt_sum_choose r (2 * d₀ + 1) hr1]
      have hpow : (-1 : ℝ) ^ (2 * d₀ + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpow]
      have : (0 : ℝ) ≤ (Nat.choose (r - 1) (2 * d₀ + 1) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [alt_sum_choose r (2 * d₀) hr1]
      have hpow : (-1 : ℝ) ^ (2 * d₀) = 1 := by rw [pow_mul]; norm_num
      rw [hpow, one_mul]
      exact Nat.cast_nonneg _

/-- Elementary upper bound on the `k`-th elementary symmetric sum of `f` over a finset `S`:
`∑_{A ∈ powersetCard k S} ∏ p ∈ A, f p ≤ (∑ p ∈ S, f p)^k / k!` for `f ≥ 0`. -/
lemma sum_powersetCard_prod_le {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (k : ℕ) :
    ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x) ≤ (∑ x ∈ S, f x) ^ k / (Nat.factorial k : ℝ) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))]
  -- Prove `k! * ∑_{A ∈ powersetCard k S} ∏ x ∈ A, f x ≤ (∑ x ∈ S, f x)^k` by induction on `k`.
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x) ≤
        (∑ x ∈ S, f x) * ∑ B ∈ S.powersetCard k, (∏ x ∈ B, f x) := by
      -- Double count pairs `(x, B)` with `x ∈ S \ B`, `B ∈ powersetCard k S`, forming `A = insert x B`:
      have h1 : ((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x) =
          ∑ A ∈ S.powersetCard (k + 1), ∑ x ∈ A, f x * ∏ y ∈ A.erase x, f y := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA => ?_
        have hcard : A.card = k + 1 := (mem_powersetCard.mp hA).2
        have hterm : ∀ x ∈ A, f x * ∏ y ∈ A.erase x, f y = ∏ y ∈ A, f y := fun x hx =>
          mul_prod_erase A f hx
        rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul]
      rw [h1, sum_mul]
      have h2 : ∑ A ∈ S.powersetCard (k + 1), ∑ x ∈ A, f x * ∏ y ∈ A.erase x, f y =
          ∑ x ∈ S, f x * ∑ B ∈ (S.erase x).powersetCard k, (∏ y ∈ B, f y) := by
        -- Reindex `(A, x)` with `x ∈ A ⊆ S, |A|=k+1` to `(x, B)` with `x ∈ S, B ⊆ S.erase x, |B|=k`.
        trans ∑ p ∈ (S.powersetCard (k + 1)).sigma (fun A => A), f p.2 * ∏ y ∈ p.1.erase p.2, f y
        · rw [sum_sigma]
        trans ∑ p ∈ S.sigma (fun x => (S.erase x).powersetCard k), f p.1 * ∏ y ∈ p.2, f y
        · refine sum_nbij (fun p => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨A, x⟩ hp
            simp only [mem_sigma, mem_powersetCard] at hp ⊢
            refine ⟨hp.1.1 hp.2, ?_, ?_⟩
            · intro y hy
              rw [mem_erase] at hy ⊢
              exact ⟨hy.1, hp.1.1 hy.2⟩
            · rw [card_erase_of_mem hp.2, hp.1.2]; omega
          · intro ⟨A₁, x₁⟩ hp₁ ⟨A₂, x₂⟩ hp₂ heq
            simp only [mem_coe, mem_sigma, mem_powersetCard] at hp₁ hp₂
            simp only [Sigma.mk.inj_iff] at heq
            obtain ⟨rfl, hB⟩ := heq
            have hB' : A₁.erase x₁ = A₂.erase x₁ := eq_of_heq hB
            have hA : A₁ = A₂ := by
              rw [← insert_erase hp₁.2, hB', insert_erase hp₂.2]
            subst hA; rfl
          · intro ⟨x, B⟩ hp
            simp only [mem_coe, mem_sigma, mem_powersetCard] at hp
            have hxB : x ∉ B := fun hx => (mem_erase.mp (hp.2.1 hx)).1 rfl
            refine ⟨⟨insert x B, x⟩, ?_, ?_⟩
            · simp only [mem_coe, mem_sigma, mem_powersetCard, mem_insert, true_or, and_true]
              refine ⟨?_, ?_⟩
              · intro y hy
                rcases mem_insert.mp hy with rfl | hyB
                · exact hp.1
                · exact (mem_erase.mp (hp.2.1 hyB)).2
              · rw [card_insert_of_notMem hxB, hp.2.2]
            · simp [erase_insert hxB]
          · intro ⟨A, x⟩ _; rfl
        · rw [sum_sigma]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
      rw [h2]
      refine sum_le_sum fun x hx => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hf x hx)
      refine sum_le_sum_of_subset_of_nonneg ?_ fun B hB _ =>
        prod_nonneg fun y hy => hf y ((mem_powersetCard.mp hB).1 hy)
      intro B hB
      simp only [mem_powersetCard] at hB ⊢
      exact ⟨Subset.trans hB.1 (erase_subset x S), hB.2⟩
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, pow_succ']
    calc (∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x)) * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))
        = (Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x)) := by ring
      _ ≤ (Nat.factorial k : ℝ) * ((∑ x ∈ S, f x) * ∑ B ∈ S.powersetCard k, (∏ x ∈ B, f x)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ x ∈ S, f x) * ((∑ B ∈ S.powersetCard k, (∏ x ∈ B, f x)) * (Nat.factorial k : ℝ)) := by ring
      _ ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ^ k :=
            mul_le_mul_of_nonneg_left ih (sum_nonneg hf)

/-- Product expansion `∏_{x ∈ S} (1 - f x) = ∑_{k=0}^{|S|} (-1)^k ∑_{A ∈ powersetCard k S} ∏_{x ∈ A} f x`. -/
lemma prod_one_sub_eq_sum_powersetCard {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    ∏ x ∈ S, (1 - f x) =
      ∑ k ∈ range (S.card + 1), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x) := by
  have h1 : ∏ x ∈ S, (1 - f x) = ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * (∏ x ∈ A, f x) := by
    have hsub : ∀ x, (1 - f x) = (-f x) + 1 := fun x => by ring
    simp_rw [hsub, prod_add]
    refine sum_congr rfl fun A _ => ?_
    simp only [prod_const_one, mul_one, prod_neg]
  rw [h1]
  -- Group `S.powerset` by cardinality `k ∈ range (S.card + 1)`.
  have hbi : S.powerset = (range (S.card + 1)).biUnion (fun k => S.powersetCard k) := by
    ext A
    simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · intro hA
      exact ⟨A.card, Nat.lt_succ_of_le (card_le_card hA), hA, rfl⟩
    · rintro ⟨_, _, hA, _⟩; exact hA
  have hdisj : Set.PairwiseDisjoint (range (S.card + 1) : Set ℕ) (fun k => S.powersetCard k) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [disjoint_left]
    intro A hAa hAb
    exact hab ((mem_powersetCard.mp hAa).2.symm.trans (mem_powersetCard.mp hAb).2)
  rw [hbi, sum_biUnion hdisj]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [(mem_powersetCard.mp hA).2]

/-- Truncated Bonferroni error bound for counting integers `m ∈ Icc 1 M` coprime to all primes in `S`. -/
lemma coprime_count_bonferroni (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M d₀ : ℕ) :
    let Lsum : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
    |(((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) -
      (M : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))| ≤
    (M : ℝ) * (∑ k ∈ Icc (2 * d₀ + 1) S.card, Lsum ^ k / (Nat.factorial k : ℝ)) +
      ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k := by
  intro Lsum
  have hdvd_iff : ∀ m : ℕ, ∀ A ∈ S.powerset, (∏ p ∈ A, p) ∣ m ↔ ∀ p ∈ A, p ∣ m := by
    intro m A hA
    have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (mem_powerset.mp hA hp)
    induction A using Finset.induction_on with
    | empty => simp
    | insert a B ha ih =>
      rw [prod_insert ha]
      have haP : a.Prime := hAp a (mem_insert_self a B)
      have hBp : ∀ p ∈ B, p.Prime := fun p hp => hAp p (mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ B, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (Nat.coprime_primes haP (hBp p hp)).mpr hne
      have hsubB : B ∈ S.powerset := mem_powerset.mpr
        (Subset.trans (subset_insert a B) (mem_powerset.mp hA))
      constructor
      · intro h
        intro p hp
        rcases mem_insert.mp hp with rfl | hpB
        · exact dvd_trans (dvd_mul_right p _) h
        · exact (ih hsubB hBp).mp (dvd_trans (dvd_mul_left _ a) h) p hpB
      · intro hall
        exact hcop.mul_dvd_of_dvd_of_dvd (hall a (mem_insert_self a B))
          ((ih hsubB hBp).mpr fun p hp => hall p (mem_insert_of_mem hp))
  have hdvd_count : ∀ A ∈ S.powerset,
      (((Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m)).card : ℝ) = ((M / ∏ p ∈ A, p : ℕ) : ℝ) := by
    intro A hA
    have hprod_pos : 0 < ∏ p ∈ A, p :=
      prod_pos fun p hp => (hS p (mem_powerset.mp hA hp)).pos
    have hfilt : (Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m) =
        (Icc 1 (M / ∏ p ∈ A, p)).image (fun k => (∏ p ∈ A, p) * k) := by
      ext m
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, hall⟩
        have hdvd : (∏ p ∈ A, p) ∣ m := (hdvd_iff m A hA).mpr hall
        obtain ⟨k, rfl⟩ := hdvd
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; push Not at hk0; interval_cases k; simp at hm1
        · exact (Nat.le_div_iff_mul_le hprod_pos).mpr (by rw [mul_comm]; exact hmM)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hprod_pos hk1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hprod_pos).mp hkdiv⟩, ?_⟩
        exact (hdvd_iff _ A hA).mp (dvd_mul_right _ k)
    rw [hfilt, card_image_of_injective _ (mul_right_injective₀ hprod_pos.ne'), Nat.card_Icc,
        Nat.add_sub_cancel]
  -- Exact sum over `m ∈ Icc 1 M` of `∑_{k < K} (-1)^k C(r(m), k)`:
  have hbonf_sum : ∀ K : ℕ,
      ∑ m ∈ Icc 1 M, ∑ k ∈ range K, ((-1 : ℝ) ^ k * (Nat.choose (S.filter (· ∣ m)).card k : ℝ)) =
      ∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) := by
    intro K
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]
    congr 1
    have hch : ∀ m ∈ Icc 1 M, (Nat.choose (S.filter (· ∣ m)).card k : ℝ) =
        ∑ A ∈ S.powersetCard k, if ∀ p ∈ A, p ∣ m then (1 : ℝ) else 0 := by
      intro m _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← card_powersetCard]
      congr 1
      ext A
      simp only [mem_powersetCard, mem_filter, subset_iff]
      constructor
      · rintro ⟨hA, hcard⟩
        exact ⟨⟨fun p hp => (hA hp).1, hcard⟩, fun p hp => (hA hp).2⟩
      · rintro ⟨⟨hA, hcard⟩, hall⟩
        exact ⟨fun p hp => ⟨hA hp, hall p hp⟩, hcard⟩
    rw [sum_congr rfl hch, sum_comm]
    refine sum_congr rfl fun A hA => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact hdvd_count A (mem_powerset.mpr (mem_powersetCard.mp hA).1)
  -- Floor vs real difference for any `K ≤ 2 * d₀ + 2`:
  have hfloor_err : ∀ K : ℕ, K ≤ 2 * d₀ + 2 →
      |(∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ)) -
        (M : ℝ) * ∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))| ≤
      ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k := by
    intro K hK
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ range K,
              |(-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) -
                (M : ℝ) * ((-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ)))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range K, (S.card : ℝ) ^ k := by
            refine sum_le_sum fun k _ => ?_
            have hfac : (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) -
                (M : ℝ) * ((-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) =
                (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k,
                  (((M / ∏ p ∈ A, p : ℕ) : ℝ) - (M : ℝ) * (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) := by
              rw [sum_sub_distrib, ← mul_sum]; ring
            rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            calc _ ≤ ∑ A ∈ S.powersetCard k,
                      |((M / ∏ p ∈ A, p : ℕ) : ℝ) - (M : ℝ) * (∏ p ∈ A, (1 : ℝ) / (p : ℝ))| :=
                    abs_sum_le_sum_abs _ _
              _ ≤ ∑ _A ∈ S.powersetCard k, (1 : ℝ) := by
                    refine sum_le_sum fun A hA => ?_
                    have hprod_pos : 0 < ∏ p ∈ A, p :=
                      prod_pos fun p hp => (hS p ((mem_powersetCard.mp hA).1 hp)).pos
                    have hprod_eq : (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) = 1 / ((∏ p ∈ A, p : ℕ) : ℝ) := by
                      rw [prod_div_distrib, prod_const_one, Nat.cast_prod]
                    rw [hprod_eq, mul_one_div, abs_le]
                    have hposR : (0 : ℝ) < ((∏ p ∈ A, p : ℕ) : ℝ) := by exact_mod_cast hprod_pos
                    constructor
                    · have h1 : M < (M / ∏ p ∈ A, p + 1) * (∏ p ∈ A, p) := by
                        have := Nat.div_add_mod M (∏ p ∈ A, p)
                        have := Nat.mod_lt M hprod_pos
                        nlinarith
                      have h2 : (M : ℝ) < (((M / ∏ p ∈ A, p : ℕ) : ℝ) + 1) * ((∏ p ∈ A, p : ℕ) : ℝ) := by
                        exact_mod_cast h1
                      have h3 : (M : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) < ((M / ∏ p ∈ A, p : ℕ) : ℝ) + 1 :=
                        (div_lt_iff₀ hposR).mpr h2
                      linarith
                    · have h1 : ((M / ∏ p ∈ A, p : ℕ) : ℝ) ≤ (M : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) := by
                        rw [le_div_iff₀ hposR]
                        exact_mod_cast Nat.div_mul_le_self M (∏ p ∈ A, p)
                      linarith
              _ = ((S.powersetCard k).card : ℝ) := by simp
              _ ≤ (S.card : ℝ) ^ k := by
                    rw [card_powersetCard]
                    have hfac1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
                    exact le_trans (Nat.choose_le_pow_div k S.card) (div_le_self (by positivity) hfac1)
      _ ≤ ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k :=
            sum_le_sum_of_subset_of_nonneg (range_mono hK) fun _ _ _ => by positivity
  -- Tail error between `∏_{p ∈ S} (1 - 1/p)` and `∑_{k < K} (-1)^k ∑_{A ∈ powersetCard k S} ∏ 1/p`:
  have htail_err : ∀ K : ℕ, 2 * d₀ + 1 ≤ K →
      |(∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) -
        ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))| ≤
      ∑ k ∈ Icc (2 * d₀ + 1) S.card, Lsum ^ k / (Nat.factorial k : ℝ) := by
    intro K hK
    rw [prod_one_sub_eq_sum_powersetCard]
    have hzero : ∀ k, S.card < k →
        (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) = 0 := by
      intro k hk
      rw [powersetCard_eq_empty.mpr hk, sum_empty, mul_zero]
    have hdiff_eq :
        (∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) -
        (∑ k ∈ range (S.card + 1), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) =
        - ∑ k ∈ Icc K S.card, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) := by
      by_cases hKS : K ≤ S.card + 1
      · have hsplit : range (S.card + 1) = range K ∪ Icc K S.card := by
          ext k; simp only [mem_range, mem_union, mem_Icc]; omega
        have hd : Disjoint (range K) (Icc K S.card) := by
          rw [disjoint_left]; intro k hk1 hk2
          simp only [mem_range, mem_Icc] at hk1 hk2; omega
        rw [hsplit, sum_union hd]; ring
      · push Not at hKS
        have hIcc : Icc K S.card = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hIcc, sum_empty, neg_zero]
        have hsplit : range K = range (S.card + 1) ∪ Icc (S.card + 1) (K - 1) := by
          ext k; simp only [mem_range, mem_union, mem_Icc]; omega
        have hd : Disjoint (range (S.card + 1)) (Icc (S.card + 1) (K - 1)) := by
          rw [disjoint_left]; intro k hk1 hk2
          simp only [mem_range, mem_Icc] at hk1 hk2; omega
        rw [hsplit, sum_union hd]
        have hsum0 : ∑ k ∈ Icc (S.card + 1) (K - 1),
            (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) = 0 :=
          sum_eq_zero fun k hk => hzero k (by have := (mem_Icc.mp hk).1; omega)
        rw [hsum0, add_zero, sub_self]
    rw [hdiff_eq, abs_neg]
    calc _ ≤ ∑ k ∈ Icc K S.card,
              |(-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc K S.card, Lsum ^ k / (Nat.factorial k : ℝ) := by
            refine sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (sum_nonneg fun A _ => prod_nonneg fun p _ => by positivity)]
            exact sum_powersetCard_prod_le S (fun p => (1 : ℝ) / (p : ℝ)) (fun p _ => by positivity) k
      _ ≤ ∑ k ∈ Icc (2 * d₀ + 1) S.card, Lsum ^ k / (Nat.factorial k : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_
            · intro k hk; simp only [mem_Icc] at hk ⊢; omega
            · have : 0 ≤ Lsum := sum_nonneg fun p _ => by positivity
              positivity
  -- Combine Bonferroni lower bound (`K = 2*d₀+2`) and upper bound (`K = 2*d₀+1`):
  have hcount_eq : (((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) =
      ∑ m ∈ Icc 1 M, if (S.filter (· ∣ m)).card = 0 then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1
    ext m
    simp only [mem_filter, card_eq_zero, filter_eq_empty_iff]
  have hlow_bonf : ∑ k ∈ range (2 * d₀ + 2), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) ≤
      (((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) := by
    rw [hcount_eq, ← hbonf_sum]
    exact sum_le_sum fun m _ => (bonferroni_indicator (S.filter (· ∣ m)).card d₀).1
  have hhigh_bonf : (((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) ≤
      ∑ k ∈ range (2 * d₀ + 1), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) := by
    rw [hcount_eq, ← hbonf_sum]
    exact sum_le_sum fun m _ => (bonferroni_indicator (S.filter (· ∣ m)).card d₀).2
  have hf1 := hfloor_err (2 * d₀ + 2) le_rfl
  have hf2 := hfloor_err (2 * d₀ + 1) (by omega)
  have ht1 := htail_err (2 * d₀ + 2) (by omega)
  have ht2 := htail_err (2 * d₀ + 1) le_rfl
  rw [abs_le] at hf1 hf2 ht1 ht2 ⊢
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  constructor
  · have hm1 := mul_le_mul_of_nonneg_left ht1.1 hMnn
    linarith [hlow_bonf, hf1.1, hm1]
  · have hm2 := mul_le_mul_of_nonneg_left ht2.2 hMnn
    linarith [hhigh_bonf, hf2.2, hm2]


/-! ## New: tail of the exponential series -/

lemma tail_term (L : ℝ) (hL : 0 ≤ L) (k : ℕ) (hk : 2 * Real.exp 1 * L ≤ k) (hk1 : 1 ≤ k) :
    L ^ k / (Nat.factorial k : ℝ) ≤ (1 / 2) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hfac : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp k := Real.pow_div_factorial_le_exp (x := (k : ℝ)) hkpos.le k
  have hfpos : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have h1 : L ^ k / (Nat.factorial k : ℝ) ≤ L ^ k * Real.exp k / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hfpos (by positivity)]
    rw [div_le_iff₀ hfpos] at hfac
    calc L ^ k * (k : ℝ) ^ k ≤ L ^ k * (Real.exp k * Nat.factorial k) := by gcongr
      _ = L ^ k * Real.exp k * Nat.factorial k := by ring
  refine h1.trans ?_
  have hek : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hek, ← mul_pow, ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hkpos]
  linarith

lemma tail_bound (L : ℝ) (hL : 0 ≤ L) (s n : ℕ) (hs : 2 * Real.exp 1 * L ≤ s) (hs1 : 1 ≤ s) :
    ∑ k ∈ Finset.Icc s n, L ^ k / (Nat.factorial k : ℝ) ≤ 2 * (1 / 2) ^ s := by
  calc ∑ k ∈ Finset.Icc s n, L ^ k / (Nat.factorial k : ℝ) ≤ ∑ k ∈ Finset.Icc s n, ((1 : ℝ) / 2) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        exact tail_term L hL k (le_trans hs (by exact_mod_cast hk.1)) (le_trans hs1 hk.1)
    _ ≤ 2 * (1 / 2) ^ s := by
        rcases le_or_gt s n with hsn | hsn
        · have e : ∑ k ∈ Finset.Icc s n, ((1 : ℝ) / 2) ^ k =
              (1 / 2) ^ s * ∑ i ∈ Finset.range (n + 1 - s), ((1 : ℝ) / 2) ^ i := by
            have hIcc : Finset.Icc s n = Finset.Ico s (n + 1) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [Finset.mul_sum, hIcc, Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ => by rw [pow_add]
          rw [e, mul_comm 2]
          gcongr
          rw [geom_sum_eq (by norm_num)]
          have : (0 : ℝ) ≤ (1 / 2) ^ (n + 1 - s) := by positivity
          rw [div_le_iff_of_neg (by norm_num)]
          linarith
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-! ## New: Mertens product over `[P, Q]` -/

lemma prod_bound (P Q : ℝ) (hP : 10 < P) (hPQ : P ^ 2 < Q) :
    ∏ p ∈ (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)), (1 - (1 : ℝ) / p) ≤
        4 * Real.exp 80 * (Real.log P / Real.log Q) ∧
      ∑ p ∈ (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)), (1 : ℝ) / p ≤
        Real.log (Real.log Q) + 81 := by
  set S := (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)) with hS
  set a := ⌈P⌉₊ with ha
  set b := ⌊Q⌋₊ with hb
  have hP0 : 0 < P := by linarith
  have hQ100 : 100 < Q := by nlinarith
  have ha1 : P ≤ a := Nat.le_ceil P
  have ha2 : (a : ℝ) < P + 1 := Nat.ceil_lt_add_one hP0.le
  have hb1 : (b : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hb2 : Q - 1 < b := Nat.sub_one_lt_floor Q
  have ha10 : (10 : ℝ) < a := lt_of_lt_of_le hP ha1
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ b := by nlinarith
    exact_mod_cast this
  have ha2' : 2 ≤ a := by exact_mod_cast (show (2 : ℝ) ≤ a by linarith)
  have hmert := mertens_second_Ioc_nat ha2' hab
  have hla : 2 ≤ Real.log (a : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) (by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1])
  have h160 : 160 / Real.log (a : ℝ) ≤ 80 := by rw [div_le_iff₀ (by linarith)]; linarith
  set T := (Ioc a b).filter Nat.Prime with hT
  have hTS : T ⊆ S := by
    intro p hp
    simp only [hT, hS, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨by omega, hp.1.2⟩, hp.2, ?_⟩
    have : (a : ℝ) < p := by exact_mod_cast hp.1.1
    linarith
  have hnn : ∀ p ∈ S, (0 : ℝ) ≤ 1 / p := fun p _ => by positivity
  have hLT : ∑ p ∈ T, (1 : ℝ) / p ≤ ∑ p ∈ S, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hTS (fun p hp _ => hnn p hp)
  rw [abs_le] at hmert
  have hlb : (b : ℝ) ≥ Real.sqrt Q := by
    have hsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt (by linarith)
    have hs10 : 10 ≤ Real.sqrt Q := by
      rw [show (10 : ℝ) = Real.sqrt 100 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hQ100.le
    nlinarith
  have hlogb : Real.log Q / 2 ≤ Real.log (b : ℝ) := by
    have : Real.log (Real.sqrt Q) = Real.log Q / 2 := Real.log_sqrt (by linarith)
    rw [← this]; exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) hlb
  have hloga : Real.log (a : ℝ) ≤ 2 * Real.log P := by
    have h1 : (a : ℝ) ≤ P ^ 2 := by nlinarith
    have : Real.log (P ^ 2) = 2 * Real.log P := by rw [Real.log_pow]; norm_num
    rw [← this]; exact Real.log_le_log (by linarith) h1
  have hlP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlbpos : 0 < Real.log (b : ℝ) := by linarith
  have hlapos : 0 < Real.log (a : ℝ) := by linarith
  constructor
  · -- product
    have hprod : ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp2 : 2 ≤ p := (Finset.mem_filter.1 hp).2.1.two_le
        have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
        linarith
      · intro p _
        have := Real.add_one_le_exp (-(1 / (p : ℝ)))
        linarith
    rw [← Real.exp_sum] at hprod
    refine hprod.trans ?_
    have hL : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) - 80 ≤ ∑ p ∈ S, (1 : ℝ) / p := by linarith
    have h1 : Real.exp (∑ p ∈ S, -(1 / (p : ℝ))) ≤
        Real.exp (80 - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) := by
      apply Real.exp_le_exp.2
      rw [Finset.sum_neg_distrib]; linarith
    refine h1.trans ?_
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    rw [div_div_eq_mul_div, mul_div_assoc]
    have h2 : Real.log (a : ℝ) / Real.log (b : ℝ) ≤ 4 * (Real.log P / Real.log Q) := by
      rw [div_le_iff₀ hlbpos]
      calc Real.log (a : ℝ) ≤ 2 * Real.log P := hloga
        _ = 4 * (Real.log P / Real.log Q) * (Real.log Q / 2) := by field_simp; ring
        _ ≤ 4 * (Real.log P / Real.log Q) * Real.log (b : ℝ) := by gcongr
    calc Real.exp 80 * (Real.log (a : ℝ) / Real.log (b : ℝ)) ≤ Real.exp 80 * (4 * (Real.log P / Real.log Q)) := by
          gcongr
      _ = 4 * Real.exp 80 * (Real.log P / Real.log Q) := by ring
  · -- sum
    have hSdiff : ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ T, (1 : ℝ) / p + 1 := by
      have hsub : S ⊆ insert a T := by
        intro p hp
        simp only [hS, hT, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc] at hp ⊢
        by_cases hpa : p = a
        · exact Or.inl hpa
        · right
          refine ⟨⟨?_, hp.1.2⟩, hp.2.1⟩
          have h1 : P ≤ (p : ℝ) := hp.2.2
          have h2 : a ≤ p := Nat.ceil_le.2 h1
          omega
      calc ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ insert a T, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (1 : ℝ) / a + ∑ p ∈ T, (1 : ℝ) / p := by
            by_cases haT : a ∈ T
            · rw [Finset.insert_eq_of_mem haT]
              have : (0 : ℝ) ≤ 1 / a := by positivity
              linarith
            · rw [Finset.sum_insert haT]
        _ ≤ ∑ p ∈ T, (1 : ℝ) / p + 1 := by
            have : (1 : ℝ) / a ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith
    have h1 : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤ Real.log (Real.log Q) := by
      rw [Real.log_div hlbpos.ne' hlapos.ne']
      have h2 : Real.log (Real.log (b : ℝ)) ≤ Real.log (Real.log Q) :=
        Real.log_le_log hlbpos (Real.log_le_log (by linarith) hb1)
      have h3 : 0 ≤ Real.log (Real.log (a : ℝ)) := Real.log_nonneg (by linarith)
      linarith
    linarith

lemma interval_count (X P Q : ℝ) (hX : 0 ≤ X) (hP : 10 < P) (hPQ : P ^ 2 < Q) (d₀ : ℕ)
    (hd : 2 * Real.exp 1 * (Real.log (Real.log Q) + 81) ≤ 2 * d₀ + 1) :
    (((Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)).card : ℝ) ≤
      X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) + X * (2 * (1 / 2) ^ (2 * d₀ + 1)) +
        (2 * d₀ + 2) * (Q + 1) ^ (2 * d₀ + 1) := by
  set S := (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)) with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
  have hQ0 : 0 < Q := by nlinarith
  have hfeq : (Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q) =
      (Icc 1 ⌊X⌋₊).filter (fun m => ∀ p ∈ S, ¬p ∣ m) := by
    apply Finset.filter_congr
    intro n _
    constructor
    · intro h p hp hpn
      simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hp
      exact h ⟨p, hp.2.1, hpn, hp.2.2, le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hQ0.le)⟩
    · rintro h ⟨p, hp, hpn, h1, h2⟩
      refine h p ?_ hpn
      simp only [hS, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.one_lt.le, Nat.le_floor h2⟩, hp, h1⟩
  rw [hfeq]
  have hb := coprime_count_bonferroni S hSp ⌊X⌋₊ d₀
  simp only at hb
  rw [abs_le] at hb
  obtain ⟨hprod, hsum⟩ := prod_bound P Q hP hPQ
  rw [← hS] at hprod hsum
  have hM : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
  have hprod0 : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 := (hSp p hp).two_le
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
    linarith
  have hL0 : 0 ≤ ∑ p ∈ S, (1 : ℝ) / p := Finset.sum_nonneg fun p _ => by positivity
  have hlQ : 0 ≤ Real.log (Real.log Q) := Real.log_nonneg (by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_d9; nlinarith))
  have htail := tail_bound (∑ p ∈ S, (1 : ℝ) / p) hL0 (2 * d₀ + 1) S.card (by
    have : 2 * Real.exp 1 * (∑ p ∈ S, (1 : ℝ) / p) ≤ 2 * Real.exp 1 * (Real.log (Real.log Q) + 81) := by
      gcongr
    push_cast; linarith) (by omega)
  have htail0 : 0 ≤ ∑ k ∈ Icc (2 * d₀ + 1) S.card, (∑ p ∈ S, (1 : ℝ) / p) ^ k / (Nat.factorial k : ℝ) :=
    Finset.sum_nonneg fun k _ => by positivity
  have hcardS : (S.card : ℝ) ≤ Q := by
    have h1 : S.card ≤ ⌊Q⌋₊ := by
      calc S.card ≤ (Icc 1 ⌊Q⌋₊).card := Finset.card_filter_le _ _
        _ = ⌊Q⌋₊ := by simp
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le hQ0.le)
  have hpow : ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k ≤ (2 * d₀ + 2) * (Q + 1) ^ (2 * d₀ + 1) := by
    calc ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k ≤ ∑ k ∈ range (2 * d₀ + 2), (Q + 1) ^ (2 * d₀ + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          calc (S.card : ℝ) ^ k ≤ (Q + 1) ^ k := by gcongr; linarith
            _ ≤ (Q + 1) ^ (2 * d₀ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      _ = (2 * d₀ + 2) * (Q + 1) ^ (2 * d₀ + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h1 : (⌊X⌋₊ : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) :=
    mul_le_mul hM hprod hprod0 hX
  have h2 : (⌊X⌋₊ : ℝ) * ∑ k ∈ Icc (2 * d₀ + 1) S.card,
      (∑ p ∈ S, (1 : ℝ) / p) ^ k / (Nat.factorial k : ℝ) ≤ X * (2 * (1 / 2) ^ (2 * d₀ + 1)) :=
    mul_le_mul hM htail htail0 hX
  linarith [hb.2]

lemma eventually_log_pow_le_sqrt (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ k ≤ δ * Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound hδ
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Real.rpow_natCast] at hx
  rw [Real.sqrt_eq_rpow]
  exact hx

lemma poly_ineq (r : ℝ) (hr : 1000 ≤ r) : (6 * r + 490) * (r ^ 2 + 2) ≤ r ^ 4 - r := by
  nlinarith [sq_nonneg (r - 1000), mul_nonneg (by linarith : (0:ℝ) ≤ r - 1000) (by linarith : (0:ℝ) ≤ r),
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ r - 1000) (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ r)]

lemma eventually_X : ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
    2 ≤ Real.log X ∧
    (2 * (⌈Real.exp 1 * (Real.log (Real.log X) + 81)⌉₊ : ℝ) + 2) *
        (Real.exp (Real.sqrt (Real.log X)) + 1) ^ (2 * ⌈Real.exp 1 * (Real.log (Real.log X) + 81)⌉₊ + 1) ≤
      X / Real.log X ∧
    2 * (1 / 2 : ℝ) ^ (2 * ⌈Real.exp 1 * (Real.log (Real.log X) + 81)⌉₊ + 1) ≤ 1 / Real.log X := by
  have e1 : ∀ᶠ X : ℝ in Filter.atTop, (10 : ℝ) ^ 12 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  have e2 : ∀ᶠ X : ℝ in Filter.atTop, Real.log (Real.log X) ^ 2 ≤ 1 * Real.sqrt (Real.log X) :=
    Real.tendsto_log_atTop.eventually (eventually_log_pow_le_sqrt 2 1 one_pos)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨max X₁ 1, fun X hX => ?_⟩
  obtain ⟨a1, a2⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  set x := Real.log X with hx
  set y := Real.log x with hy
  have hx2 : 2 ≤ x := by linarith
  have hX0 : 0 < X := by linarith [le_max_right X₁ 1, hX]
  set D := ⌈Real.exp 1 * (y + 81)⌉₊ with hD
  have hy0 : 0 ≤ y := Real.log_nonneg (by linarith)
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hDle : (D : ℝ) ≤ 3 * y + 244 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Real.exp 1 * (y + 81))
    nlinarith
  have hDge : Real.exp 1 * (y + 81) ≤ D := Nat.le_ceil _
  -- quarter powers: r = x^{1/4} via sqrt
  set sx := Real.sqrt x with hsx
  set r := Real.sqrt sx with hr
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hsx2 : sx * sx = x := Real.mul_self_sqrt (by linarith)
  have hr2 : r * r = sx := Real.mul_self_sqrt hsx0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1000 : 1000 ≤ r := by
    by_contra hc; push_neg at hc
    have h1 : sx < 1000 ^ 2 := by nlinarith
    have h2 : x < (1000 ^ 2) ^ 2 := by nlinarith
    norm_num at h2; linarith
  have hyr : y ≤ r := by
    have h1 : y ^ 2 ≤ sx := by linarith
    nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · -- the count of divisor terms
    set E := Real.exp sx with hE
    have hE1 : 1 ≤ E := Real.one_le_exp hsx0
    have h1 : (2 * (D : ℝ) + 2) ≤ Real.exp (2 * D + 2) := by
      have := Real.add_one_le_exp (2 * (D : ℝ) + 2); linarith
    have h2 : (E + 1) ^ (2 * D + 1) ≤ Real.exp ((2 * D + 1) * (sx + 1)) := by
      have hE2 : E + 1 ≤ Real.exp (sx + 1) := by
        rw [Real.exp_add]
        have : (2 : ℝ) ≤ Real.exp 1 := he2
        nlinarith
      calc (E + 1) ^ (2 * D + 1) ≤ Real.exp (sx + 1) ^ (2 * D + 1) := by gcongr
        _ = Real.exp ((2 * D + 1) * (sx + 1)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h3 : (2 * (D : ℝ) + 2) * (E + 1) ^ (2 * D + 1) ≤ Real.exp ((2 * D + 2) * (sx + 2)) := by
      calc (2 * (D : ℝ) + 2) * (E + 1) ^ (2 * D + 1) ≤ Real.exp (2 * D + 2) * Real.exp ((2 * D + 1) * (sx + 1)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Real.exp ((2 * D + 2) + (2 * D + 1) * (sx + 1)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((2 * D + 2) * (sx + 2)) := by
            apply Real.exp_le_exp.2; nlinarith
    have h4 : (2 * (D : ℝ) + 2) * (sx + 2) ≤ x - y := by
      have hp := poly_ineq r hr1000
      have : (2 * (D : ℝ) + 2) * (sx + 2) ≤ (6 * r + 490) * (r ^ 2 + 2) := by
        have : 2 * (D : ℝ) + 2 ≤ 6 * r + 490 := by linarith
        have hs : sx + 2 = r ^ 2 + 2 := by rw [← hr2]; ring
        rw [hs]; gcongr
      have hx4 : x = r ^ 4 := by rw [← hsx2, ← hr2]; ring
      linarith
    have h5 : X / x = Real.exp (x - y) := by
      rw [Real.exp_sub, hx, Real.exp_log hX0, hy, Real.exp_log (by linarith)]
    rw [h5]
    exact h3.trans (Real.exp_le_exp.2 h4)
  · -- tail
    have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hn : (4 : ℝ) * (y + 81) ≤ ((2 * D + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have h2n : (2 : ℝ) ^ (2 * D + 1) = Real.exp (((2 * D + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hl2' : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hbig : y + Real.log 2 ≤ ((2 * D + 1 : ℕ) : ℝ) * Real.log 2 := by nlinarith
    have h2x : 2 * x ≤ (2 : ℝ) ^ (2 * D + 1) := by
      rw [h2n]
      calc 2 * x = Real.exp (y + Real.log 2) := by
            rw [Real.exp_add, hy, Real.exp_log (by linarith), Real.exp_log (by norm_num)]; ring
        _ ≤ _ := Real.exp_le_exp.2 hbig
    rw [one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
lemma interval_sieve : ∃ X₁ : ℝ, ∀ X P Q : ℝ, X₁ ≤ X → 10 < P → P < Q →
    Q ≤ Real.exp (Real.sqrt (Real.log X)) →
    (((Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)).card : ℝ) ≤
      (4 * Real.exp 80 + 4) * (Real.log P / Real.log Q) * X := by
  obtain ⟨X₁, hX₁⟩ := eventually_X
  refine ⟨max X₁ 1, fun X P Q hX hP hPQ hQ => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  have hX0 : 0 < X := by linarith [le_max_right X₁ 1]
  have hlP : 1 ≤ Real.log P := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hlQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hρ0 : 0 ≤ Real.log P / Real.log Q := by positivity
  have hcard : (((Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)).card : ℝ) ≤ X := by
    have h1 := Finset.card_filter_le (Icc 1 ⌊X⌋₊) (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le hX0.le)
  have hC : (2 : ℝ) ≤ 4 * Real.exp 80 + 4 := by have := Real.exp_pos 80; linarith
  rcases le_or_gt Q (P ^ 2) with hsmall | hbig
  · -- trivial case: log P / log Q ≥ 1/2
    have h1 : Real.log Q ≤ 2 * Real.log P := by
      have : Real.log (P ^ 2) = 2 * Real.log P := by rw [Real.log_pow]; norm_num
      rw [← this]; exact Real.log_le_log (by linarith) hsmall
    have h2 : 1 / 2 ≤ Real.log P / Real.log Q := by
      rw [le_div_iff₀ hlQ]; linarith
    calc _ ≤ X := hcard
      _ = 2 * (1 / 2) * X := by ring
      _ ≤ (4 * Real.exp 80 + 4) * (Real.log P / Real.log Q) * X := by gcongr
  · set D := ⌈Real.exp 1 * (Real.log (Real.log X) + 81)⌉₊ with hD
    have hlQx : Real.log Q ≤ Real.log X := by
      have h1 : Real.log Q ≤ Real.sqrt (Real.log X) := by
        rw [← Real.log_exp (Real.sqrt (Real.log X))]; exact Real.log_le_log (by linarith) hQ
      have h2 : Real.sqrt (Real.log X) ≤ Real.log X := by
        have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ Real.log X by linarith)
        have hs1 : 1 ≤ Real.sqrt (Real.log X) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      linarith
    have hd : 2 * Real.exp 1 * (Real.log (Real.log Q) + 81) ≤ 2 * D + 1 := by
      have h1 : Real.log (Real.log Q) ≤ Real.log (Real.log X) := Real.log_le_log hlQ hlQx
      have h2 : Real.exp 1 * (Real.log (Real.log X) + 81) ≤ D := Nat.le_ceil _
      have h3 : Real.exp 1 * (Real.log (Real.log Q) + 81) ≤ Real.exp 1 * (Real.log (Real.log X) + 81) := by
        gcongr
      linarith
    have hic := interval_count X P Q hX0.le hP hbig D hd
    have hQE : (Q + 1) ^ (2 * D + 1) ≤ (Real.exp (Real.sqrt (Real.log X)) + 1) ^ (2 * D + 1) := by
      gcongr; linarith
    have hinvx : 1 / Real.log X ≤ Real.log P / Real.log Q := by
      rw [div_le_div_iff₀ (by linarith) hlQ]; nlinarith
    have hterm2 : X * (2 * (1 / 2) ^ (2 * D + 1)) ≤ X * (Real.log P / Real.log Q) := by
      gcongr; exact b3.trans hinvx
    have hterm3 : (2 * (D : ℝ) + 2) * (Q + 1) ^ (2 * D + 1) ≤ X * (Real.log P / Real.log Q) := by
      calc (2 * (D : ℝ) + 2) * (Q + 1) ^ (2 * D + 1)
          ≤ (2 * (D : ℝ) + 2) * (Real.exp (Real.sqrt (Real.log X)) + 1) ^ (2 * D + 1) := by
            gcongr
        _ ≤ X / Real.log X := b2
        _ = X * (1 / Real.log X) := by ring
        _ ≤ X * (Real.log P / Real.log Q) := by gcongr
    calc _ ≤ X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) + X * (2 * (1 / 2) ^ (2 * D + 1)) +
          (2 * D + 2) * (Q + 1) ^ (2 * D + 1) := hic
      _ ≤ X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) + X * (Real.log P / Real.log Q) +
          X * (Real.log P / Real.log Q) := by linarith
      _ ≤ (4 * Real.exp 80 + 4) * (Real.log P / Real.log Q) * X := by nlinarith

lemma jfacts (P₁ Q₁ : ℝ) (hP : 10 < P₁) (hPQ : P₁ < Q₁) (j : ℕ) (hj : 2 ≤ j) :
    10 < Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) ∧
    Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) <
      Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j) ∧
    Real.log (Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) /
      Real.log (Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) =
        (Real.log P₁ / Real.log Q₁) / (j : ℝ) ^ 2 ∧
    (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j := by
  have hLP : 1 < Real.log P₁ := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hLPQ : Real.log P₁ < Real.log Q₁ := Real.log_lt_log (by linarith) hPQ
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hjj : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ hj1
  have hLQj : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ (by linarith)
  have hQsplit : Real.log Q₁ ^ j = Real.log Q₁ ^ (j - 1) * Real.log Q₁ := by
    rw [← pow_succ]; congr 1; omega
  have hjsplit : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := by rw [pow_add]
  have hj2 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : Real.log P₁ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
      have := one_le_mul_of_one_le_of_one_le hjj hLQj
      nlinarith
    calc (10 : ℝ) < P₁ := hP
      _ = Real.exp (Real.log P₁) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 h1
  · apply Real.exp_lt_exp.2
    rw [hjsplit, hQsplit]
    have hpos : 0 < (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) := by positivity
    have : Real.log P₁ < (j : ℝ) ^ 2 * Real.log Q₁ := by nlinarith
    nlinarith
  · rw [Real.log_exp, Real.log_exp, hjsplit, hQsplit]
    have : (0 : ℝ) < Real.log Q₁ := by linarith
    field_simp
  · rw [hjsplit]
    have h1 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ Real.log Q₁ ^ j := one_le_pow₀ (by linarith)
    have h3 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := by nlinarith
    nlinarith

/-! ## K2.H3: long-window density of `S` (Matomäki–Radziwiłł (9.1), `f = 1`) -/

/-- Bonferroni count of integers in `[a, b]` free of the primes in `A`. -/
lemma window_count (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (a b d₀ : ℕ) (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    |(((Icc a b).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) -
        ((b : ℝ) - a + 1) * ∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ))| ≤
      2 * ((b : ℝ) * (∑ k ∈ Icc (2 * d₀ + 1) A.card, (∑ p ∈ A, (1 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ)) +
        ∑ k ∈ range (2 * d₀ + 2), (A.card : ℝ) ^ k) := by
  set V := ∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ))
  set T := ∑ k ∈ Icc (2 * d₀ + 1) A.card, (∑ p ∈ A, (1 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ)
  set R := ∑ k ∈ range (2 * d₀ + 2), (A.card : ℝ) ^ k
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => by positivity
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => by positivity
  have hb := coprime_count_bonferroni A hA b d₀
  have ha' := coprime_count_bonferroni A hA (a - 1) d₀
  simp only at hb ha'
  have hsplit : (Icc 1 b).filter (fun m => ∀ p ∈ A, ¬p ∣ m) =
      (Icc 1 (a - 1)).filter (fun m => ∀ p ∈ A, ¬p ∣ m) ∪ (Icc a b).filter (fun m => ∀ p ∈ A, ¬p ∣ m) := by
    have hI : Icc 1 b = Icc 1 (a - 1) ∪ Icc a b := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hI, Finset.filter_union]
  have hdisj : Disjoint ((Icc 1 (a - 1)).filter (fun m => ∀ p ∈ A, ¬p ∣ m))
      ((Icc a b).filter (fun m => ∀ p ∈ A, ¬p ∣ m)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← hsplit] at hcard
  have hcast : (((Icc a b).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) =
      (((Icc 1 b).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) -
        (((Icc 1 (a - 1)).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) := by
    rw [hcard]; push_cast; ring
  have ham : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hab' : ((a - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : a - 1 ≤ b)
  have hTm : ((a - 1 : ℕ) : ℝ) * T ≤ (b : ℝ) * T := mul_le_mul_of_nonneg_right hab' hT0
  rw [hcast]
  have e : (((Icc 1 b).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) -
        (((Icc 1 (a - 1)).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) - ((b : ℝ) - a + 1) * V =
      ((((Icc 1 b).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) - (b : ℝ) * V) -
        ((((Icc 1 (a - 1)).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) - ((a - 1 : ℕ) : ℝ) * V) := by
    rw [ham]; ring
  rw [e]
  calc _ ≤ |(((Icc 1 b).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) - (b : ℝ) * V| +
        |(((Icc 1 (a - 1)).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) - ((a - 1 : ℕ) : ℝ) * V| := abs_sub _ _
    _ ≤ ((b : ℝ) * T + R) + (((a - 1 : ℕ) : ℝ) * T + R) := add_le_add hb ha'
    _ ≤ _ := by linarith

/-- Inclusion–exclusion for a product of `1 - g j` with `0/1`-valued `g`. -/
lemma prod_one_sub_boole {ι : Type*} [DecidableEq ι] (J : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∏ j ∈ J, (1 - (if P j then (1 : ℝ) else 0)) =
      ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card * (if ∀ j ∈ T, P j then 1 else 0) := by
  have h : ∀ j ∈ J, (1 - (if P j then (1 : ℝ) else 0)) = (-(if P j then (1 : ℝ) else 0)) + 1 := by
    intro j _; ring
  rw [Finset.prod_congr rfl h, Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]


lemma poly_ineq2 (r : ℝ) (hr : 10000 ≤ r) : (6 * r + 2410) * (r ^ 2 + 2) ≤ r ^ 4 - 2 * r := by
  nlinarith [sq_nonneg (r - 10000), mul_nonneg (by linarith : (0:ℝ) ≤ r - 10000) (by linarith : (0:ℝ) ≤ r),
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ r - 10000) (by linarith : (0:ℝ) ≤ r)) (by linarith : (0:ℝ) ≤ r)]

lemma eventually_X2 : ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
    (10 : ℝ) ^ 16 ≤ Real.log X ∧
    (2 * (⌈Real.exp 1 * (Real.log (Real.log X) + 400)⌉₊ : ℝ) + 2) *
        (Real.exp (Real.sqrt (Real.log X)) + 1) ^ (2 * ⌈Real.exp 1 * (Real.log (Real.log X) + 400)⌉₊ + 1) ≤
      X / Real.log X ^ 2 ∧
    2 * (1 / 2 : ℝ) ^ (2 * ⌈Real.exp 1 * (Real.log (Real.log X) + 400)⌉₊ + 1) ≤ 1 / Real.log X ^ 3 := by
  have e1 : ∀ᶠ X : ℝ in Filter.atTop, (10 : ℝ) ^ 16 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  have e2 : ∀ᶠ X : ℝ in Filter.atTop, Real.log (Real.log X) ^ 2 ≤ 1 * Real.sqrt (Real.log X) :=
    Real.tendsto_log_atTop.eventually (eventually_log_pow_le_sqrt 2 1 one_pos)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨max X₁ 1, fun X hX => ?_⟩
  obtain ⟨a1, a2⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  set x := Real.log X with hx
  set y := Real.log x with hy
  have hx2 : 2 ≤ x := by linarith
  have hX0 : 0 < X := by linarith [le_max_right X₁ 1, hX]
  set D := ⌈Real.exp 1 * (y + 400)⌉₊ with hD
  have hy0 : 0 ≤ y := Real.log_nonneg (by linarith)
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hDle : (D : ℝ) ≤ 3 * y + 1201 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Real.exp 1 * (y + 400))
    nlinarith
  have hDge : Real.exp 1 * (y + 400) ≤ D := Nat.le_ceil _
  set sx := Real.sqrt x with hsx
  set r := Real.sqrt sx with hr
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hsx2 : sx * sx = x := Real.mul_self_sqrt (by linarith)
  have hr2 : r * r = sx := Real.mul_self_sqrt hsx0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1000 : 10000 ≤ r := by
    by_contra hc; push_neg at hc
    have h1 : sx < 10000 ^ 2 := by nlinarith
    have h2 : x < (10000 ^ 2) ^ 2 := by nlinarith
    norm_num at h2; linarith
  have hyr : y ≤ r := by
    have h1 : y ^ 2 ≤ sx := by linarith
    nlinarith
  refine ⟨a1, ?_, ?_⟩
  · set E := Real.exp sx with hE
    have hE1 : 1 ≤ E := Real.one_le_exp hsx0
    have h1 : (2 * (D : ℝ) + 2) ≤ Real.exp (2 * D + 2) := by
      have := Real.add_one_le_exp (2 * (D : ℝ) + 2); linarith
    have h2 : (E + 1) ^ (2 * D + 1) ≤ Real.exp ((2 * D + 1) * (sx + 1)) := by
      have hE2 : E + 1 ≤ Real.exp (sx + 1) := by
        rw [Real.exp_add]
        have : (2 : ℝ) ≤ Real.exp 1 := he2
        nlinarith
      calc (E + 1) ^ (2 * D + 1) ≤ Real.exp (sx + 1) ^ (2 * D + 1) := by gcongr
        _ = Real.exp ((2 * D + 1) * (sx + 1)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h3 : (2 * (D : ℝ) + 2) * (E + 1) ^ (2 * D + 1) ≤ Real.exp ((2 * D + 2) * (sx + 2)) := by
      calc (2 * (D : ℝ) + 2) * (E + 1) ^ (2 * D + 1) ≤ Real.exp (2 * D + 2) * Real.exp ((2 * D + 1) * (sx + 1)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Real.exp ((2 * D + 2) + (2 * D + 1) * (sx + 1)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((2 * D + 2) * (sx + 2)) := by
            apply Real.exp_le_exp.2; nlinarith
    have h4 : (2 * (D : ℝ) + 2) * (sx + 2) ≤ x - 2 * y := by
      have hp := poly_ineq2 r hr1000
      have : (2 * (D : ℝ) + 2) * (sx + 2) ≤ (6 * r + 2410) * (r ^ 2 + 2) := by
        have : 2 * (D : ℝ) + 2 ≤ 6 * r + 2410 := by linarith
        have hs : sx + 2 = r ^ 2 + 2 := by rw [← hr2]; ring
        rw [hs]; gcongr
      have hx4 : x = r ^ 4 := by rw [← hsx2, ← hr2]; ring
      linarith
    have h5 : X / x ^ 2 = Real.exp (x - 2 * y) := by
      rw [Real.exp_sub, hx, Real.exp_log hX0, hy, show 2 * Real.log (Real.log X) = Real.log (Real.log X ^ 2) by
        rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    rw [h5]
    exact h3.trans (Real.exp_le_exp.2 h4)
  · have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hn : (5 : ℝ) * (y + 400) ≤ ((2 * D + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have h2n : (2 : ℝ) ^ (2 * D + 1) = Real.exp (((2 * D + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hl2' : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hbig : 3 * y + Real.log 2 ≤ ((2 * D + 1 : ℕ) : ℝ) * Real.log 2 := by nlinarith
    have h2x : 2 * x ^ 3 ≤ (2 : ℝ) ^ (2 * D + 1) := by
      rw [h2n]
      calc 2 * x ^ 3 = Real.exp (3 * y + Real.log 2) := by
            rw [Real.exp_add, Real.exp_log (by norm_num), show 3 * y = Real.log (x ^ 3) by
              rw [Real.log_pow, hy]; norm_num, Real.exp_log (by positivity)]; ring
        _ ≤ _ := Real.exp_le_exp.2 hbig
    rw [one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- The error for one set of sifting primes `A ⊆ [1, exp √(log X)]`, in a window `[a, b] ⊆ [1, 2X]`. -/
lemma set_err : ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∀ A : Finset ℕ,
    A ⊆ (Icc 1 ⌊Real.exp (Real.sqrt (Real.log X))⌋₊).filter Nat.Prime →
    ∀ a b : ℕ, 1 ≤ a → a ≤ b + 1 → (b : ℝ) ≤ 2 * X →
    |(((Icc a b).filter (fun m => ∀ p ∈ A, ¬p ∣ m)).card : ℝ) -
        ((b : ℝ) - a + 1) * ∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ))| ≤ 6 * X / Real.log X ^ 2 := by
  obtain ⟨X₁, hX₁⟩ := eventually_X2
  refine ⟨max X₁ 1, fun X hX A hA a b ha hab hb => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  set x := Real.log X
  set E := Real.exp (Real.sqrt x)
  set D := ⌈Real.exp 1 * (Real.log x + 400)⌉₊ with hD
  have hX0 : 0 < X := by linarith [le_max_right X₁ 1]
  have hx0 : 0 < x := by linarith
  have hAp : ∀ p ∈ A, p.Prime := fun p hp => (Finset.mem_filter.1 (hA hp)).2
  have hwc := window_count A hAp a b D ha hab
  set Lsum := ∑ p ∈ A, (1 : ℝ) / (p : ℝ)
  have hL0 : 0 ≤ Lsum := Finset.sum_nonneg fun p _ => by positivity
  have hE3 : (3 : ℝ) ≤ E := by
    have h1 : (2 : ℝ) ≤ Real.sqrt x := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have := Real.add_one_le_exp (Real.sqrt x)
    linarith
  have hfE3 : 3 ≤ ⌊E⌋₊ := Nat.le_floor (by exact_mod_cast hE3)
  have hLle : Lsum ≤ Real.log x + 400 := by
    have h1 : Lsum ≤ ∑ p ∈ (Icc 1 ⌊E⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by positivity)
    have h2 := sum_inv_primes_le ⌊E⌋₊ hfE3
    have hfE0 : (0 : ℝ) < ⌊E⌋₊ := by exact_mod_cast (show 0 < ⌊E⌋₊ by omega)
    have h3 : Real.log (⌊E⌋₊ : ℝ) ≤ Real.sqrt x := by
      calc Real.log (⌊E⌋₊ : ℝ) ≤ Real.log E := Real.log_le_log hfE0 (Nat.floor_le (by positivity))
        _ = Real.sqrt x := Real.log_exp _
    have h4 : Real.log (Real.log (⌊E⌋₊ : ℝ)) ≤ Real.log x := by
      have hl1 : 0 < Real.log (⌊E⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < ⌊E⌋₊ by omega))
      calc Real.log (Real.log (⌊E⌋₊ : ℝ)) ≤ Real.log (Real.sqrt x) := Real.log_le_log hl1 h3
        _ ≤ Real.log x := by
            apply Real.log_le_log (Real.sqrt_pos.2 hx0)
            have hs := Real.mul_self_sqrt hx0.le
            have hs1 : 1 ≤ Real.sqrt x := by
              rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
            nlinarith
    linarith
  have hDge : Real.exp 1 * (Real.log x + 400) ≤ D := Nat.le_ceil _
  have hs : 2 * Real.exp 1 * Lsum ≤ ((2 * D + 1 : ℕ) : ℝ) := by
    push_cast
    have := Real.exp_pos 1
    nlinarith
  have htail := tail_bound Lsum hL0 (2 * D + 1) A.card hs (by omega)
  have hAcard : (A.card : ℝ) ≤ E + 1 := by
    have h1 : A.card ≤ ⌊E⌋₊ := by
      calc A.card ≤ ((Icc 1 ⌊E⌋₊).filter Nat.Prime).card := Finset.card_le_card hA
        _ ≤ (Icc 1 ⌊E⌋₊).card := Finset.card_filter_le _ _
        _ = ⌊E⌋₊ := by simp
    have h2 : ((⌊E⌋₊ : ℕ) : ℝ) ≤ E := Nat.floor_le (by positivity)
    have : (A.card : ℝ) ≤ ⌊E⌋₊ := by exact_mod_cast h1
    linarith
  have hR : ∑ k ∈ range (2 * D + 2), (A.card : ℝ) ^ k ≤ (2 * (D : ℝ) + 2) * (E + 1) ^ (2 * D + 1) := by
    have h1 : ∀ k ∈ range (2 * D + 2), (A.card : ℝ) ^ k ≤ (E + 1) ^ (2 * D + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      calc (A.card : ℝ) ^ k ≤ (E + 1) ^ k := by gcongr
        _ ≤ (E + 1) ^ (2 * D + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc _ ≤ ∑ k ∈ range (2 * D + 2), (E + 1) ^ (2 * D + 1) := Finset.sum_le_sum h1
      _ = (2 * (D : ℝ) + 2) * (E + 1) ^ (2 * D + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hx2 : 0 < x ^ 2 := by positivity
  have hx3 : 0 < x ^ 3 := by positivity
  have hT : (b : ℝ) * (∑ k ∈ Icc (2 * D + 1) A.card, Lsum ^ k / (Nat.factorial k : ℝ)) ≤ 2 * X / x ^ 2 := by
    have h1 : (b : ℝ) * (∑ k ∈ Icc (2 * D + 1) A.card, Lsum ^ k / (Nat.factorial k : ℝ)) ≤
        (2 * X) * (1 / x ^ 3) := by
      apply mul_le_mul hb (htail.trans b3) (Finset.sum_nonneg fun k _ => by positivity) (by positivity)
    have h2 : (2 * X) * (1 / x ^ 3) ≤ 2 * X / x ^ 2 := by
      rw [mul_one_div, div_le_div_iff₀ hx3 hx2]
      have : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    linarith
  calc _ ≤ _ := hwc
    _ ≤ 2 * (2 * X / x ^ 2 + X / x ^ 2) := by gcongr; exact hR.trans b2
    _ = 6 * X / x ^ 2 := by ring

/-- Only `j` with `2 ^ j ≤ √(log X)` can have `Q_j ≤ exp √(log X)`. -/
lemma j_small (P₁ Q₁ s : ℝ) (hP : 10 < P₁) (hPQ : P₁ ≤ Q₁) (j : ℕ) (hj : 2 ≤ j)
    (hQ : Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j) ≤ Real.exp s) : (2 : ℝ) ^ j ≤ s := by
  have hLQ : 1 ≤ Real.log Q₁ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have h1 := Real.exp_le_exp.1 hQ
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h2 : (2 : ℝ) ^ j ≤ (j : ℝ) ^ (4 * j + 2) := by
    calc (2 : ℝ) ^ j ≤ (j : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) hj2 j
      _ ≤ (j : ℝ) ^ (4 * j + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : (j : ℝ) ^ (4 * j + 2) ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j := by
    have : (1 : ℝ) ≤ Real.log Q₁ ^ j := one_le_pow₀ hLQ
    have : (0 : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by positivity
    nlinarith
  linarith


/-- Pure arithmetic: the per-sifting-set contribution. -/
lemma per_T_bound (y X L sL V NW NZ lW lZ : ℝ) (hy : X / sL ≤ y) (hX : 2 * L ^ 2 ≤ X) (hL : 1 ≤ L)
    (hsL : 1 ≤ sL) (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hlW : |lW - y| ≤ 1) (hlZ : |lZ - X| ≤ 1)
    (heW : |NW - lW * V| ≤ 6 * X / L ^ 2) (heZ : |NZ - lZ * V| ≤ 6 * X / L ^ 2) :
    |(1 / y) * NW - (1 / X) * NZ| ≤ 14 * sL / L ^ 2 := by
  have hL2 : 0 < L ^ 2 := by positivity
  have hX0 : 0 < X := by nlinarith
  have hy0 : 0 < y := lt_of_lt_of_le (div_pos hX0 (by linarith)) hy
  set u := 1 / y with hu
  set v := 1 / X with hv
  set w := 1 / L ^ 2 with hw
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have hw0 : 0 < w := by positivity
  have hXv : X * v = 1 := by rw [hv]; field_simp
  have hyu : y * u = 1 := by rw [hu]; field_simp
  have hXy : X ≤ y * sL := (div_le_iff₀ (by linarith)).1 hy
  have huv : u ≤ sL * v := by
    rw [hu, hv, mul_one_div, div_le_div_iff₀ hy0 hX0]; linarith
  have hvw : v ≤ w / 2 := by
    rw [hv, hw, div_div, div_le_div_iff₀ hX0 (by positivity)]; linarith
  have e : (1 / y) * NW - (1 / X) * NZ =
      ((lW - y) * u) * V - ((lZ - X) * v) * V + (NW - lW * V) * u - (NZ - lZ * V) * v := by
    rw [hu, hv]; field_simp; ring
  rw [e]
  have t1 : |((lW - y) * u) * V| ≤ u := by
    rw [abs_mul, abs_mul, abs_of_pos hu0, abs_of_nonneg hV0]
    calc |lW - y| * u * V ≤ 1 * u * 1 := by gcongr
      _ = u := by ring
  have t2 : |((lZ - X) * v) * V| ≤ v := by
    rw [abs_mul, abs_mul, abs_of_pos hv0, abs_of_nonneg hV0]
    calc |lZ - X| * v * V ≤ 1 * v * 1 := by gcongr
      _ = v := by ring
  have t3 : |(NW - lW * V) * u| ≤ 6 * X * w * u := by
    rw [abs_mul, abs_of_pos hu0]
    have : 6 * X / L ^ 2 = 6 * X * w := by rw [hw]; ring
    rw [this] at heW
    exact mul_le_mul_of_nonneg_right heW hu0.le
  have t4 : |(NZ - lZ * V) * v| ≤ 6 * w := by
    rw [abs_mul, abs_of_pos hv0]
    have : 6 * X / L ^ 2 = 6 * X * w := by rw [hw]; ring
    rw [this] at heZ
    calc |NZ - lZ * V| * v ≤ 6 * X * w * v := mul_le_mul_of_nonneg_right heZ hv0.le
      _ = 6 * w * (X * v) := by ring
      _ = 6 * w := by rw [hXv, mul_one]
  have t3' : 6 * X * w * u ≤ 6 * w * sL := by
    calc 6 * X * w * u ≤ 6 * X * w * (sL * v) := by gcongr
      _ = 6 * w * sL * (X * v) := by ring
      _ = 6 * w * sL := by rw [hXv, mul_one]
  have habs := abs_add_le (((lW - y) * u) * V - ((lZ - X) * v) * V + (NW - lW * V) * u) (-((NZ - lZ * V) * v))
  have habs2 := abs_add_le (((lW - y) * u) * V - ((lZ - X) * v) * V) ((NW - lW * V) * u)
  have habs3 := abs_sub (((lW - y) * u) * V) (((lZ - X) * v) * V)
  rw [abs_neg] at habs
  have hfin : 14 * sL / L ^ 2 = 14 * sL * w := by rw [hw]; ring
  rw [hfin, sub_eq_add_neg]
  have hsv : sL * v ≤ sL * (w / 2) := mul_le_mul_of_nonneg_left hvw (by linarith)
  nlinarith

theorem k2h3 : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  obtain ⟨X₁, hX₁⟩ := set_err
  obtain ⟨X₂, hX₂⟩ := eventually_X2
  refine ⟨20, 11, max (max X₁ X₂) 3, by norm_num, ?_⟩
  intro X P₁ Q₁ x y hX hP0 _hPlog hPQ hQ hXx hxy hy S
  have hXa : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXb : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨b1, b2, _b3⟩ := hX₂ X hXb
  set L := Real.log X with hL
  set E := Real.exp (Real.sqrt L) with hE
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hP10 : 10 < P₁ := by linarith
  -- the intervals
  set Pf : ℕ → ℝ := fun j => if j = 1 then P₁ else
    Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) with hPf
  set Qf : ℕ → ℝ := fun j => if j = 1 then Q₁ else
    Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j) with hQf
  set good : ℕ → ℕ → Prop := fun j n => ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pf j ≤ p ∧ (p : ℝ) ≤ Qf j with hgood
  set sL := Real.sqrt L with hsL
  have hsL1 : 1 ≤ sL := by
    rw [hsL, show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hL1
  have hsLsq : sL * sL = L := Real.mul_self_sqrt hL0.le
  have hsL2 : (2 : ℝ) ≤ sL := by
    by_contra hc; push_neg at hc; nlinarith
  set K := Nat.log 2 ⌊sL⌋₊ with hK
  have hfl0 : ⌊sL⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊sL⌋₊ := Nat.le_floor (by exact_mod_cast hsL1)
    omega
  have h2K : ((2 : ℕ) ^ K : ℝ) ≤ sL := by
    have h1 : 2 ^ K ≤ ⌊sL⌋₊ := Nat.pow_log_le_self 2 hfl0
    calc ((2 : ℕ) ^ K : ℝ) ≤ (⌊sL⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ sL := Nat.floor_le (by linarith)
  set J := (Icc 1 K).filter (fun j => Qf j ≤ E) with hJ
  have hJmem : ∀ j : ℕ, 1 ≤ j → Qf j ≤ E → j ∈ J := by
    intro j hj1 hjQ
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, ?_⟩, hjQ⟩
    have hpow : 2 ^ j ≤ ⌊sL⌋₊ := by
      apply Nat.le_floor
      rcases eq_or_lt_of_le hj1 with h | h
      · subst h; push_cast; linarith
      · have hj2 : 2 ≤ j := h
        have hne : j ≠ 1 := by omega
        have hq : Qf j = Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j) := by
          simp only [hQf, if_neg hne]
        rw [hq] at hjQ
        have := j_small P₁ Q₁ sL hP10 hPQ j hj2 hjQ
        push_cast; exact this
    exact Nat.le_log_of_pow_le (by norm_num) hpow
  have hJE : ∀ j ∈ J, Qf j ≤ E := fun j hj => (Finset.mem_filter.1 hj).2
  -- membership in `S`
  have hmemS : ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) ≤ 2 * X → (n ∈ S ↔ ∀ j ∈ J, good j n) := by
    intro n hn1 hn2
    constructor
    · rintro ⟨-, -, h⟩ j hj
      exact h j (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1 (hJE j hj)
    · intro h
      exact ⟨hn1, hn2, fun j hj1 hjQ => h j (hJmem j hj1 hjQ)⟩
  -- the sifting sets
  set A : Finset ℕ → Finset ℕ := fun T => (Icc 1 ⌊E⌋₊).filter
    (fun p => p.Prime ∧ ∃ j ∈ T, Pf j ≤ p ∧ (p : ℝ) ≤ Qf j) with hA
  have hAsub : ∀ T, A T ⊆ (Icc 1 ⌊E⌋₊).filter Nat.Prime := by
    intro T p hp
    simp only [hA, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hAiff : ∀ T ⊆ J, ∀ n : ℕ, (∀ j ∈ T, ¬ good j n) ↔ (∀ p ∈ A T, ¬ p ∣ n) := by
    intro T hT n
    constructor
    · intro h p hp hpn
      simp only [hA, Finset.mem_filter] at hp
      obtain ⟨j, hj, h1, h2⟩ := hp.2.2
      exact h j hj ⟨p, hp.2.1, hpn, h1, h2⟩
    · rintro h j hj ⟨p, hp, hpn, h1, h2⟩
      have hpE : (p : ℝ) ≤ E := h2.trans (hJE j (hT hj))
      refine h p ?_ hpn
      simp only [hA, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.one_lt.le, Nat.le_floor hpE⟩, hp, j, hj, h1, h2⟩
  -- the inclusion–exclusion identity on a window inside `[X, 2X]`
  have hid : ∀ W : Finset ℕ, (∀ n ∈ W, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X) →
      ∑ n ∈ W, S.indicator (fun _ => (1 : ℝ)) n =
        ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card * ((W.filter (fun m => ∀ p ∈ A T, ¬p ∣ m)).card : ℝ) := by
    intro W hW
    have h1 : ∀ n ∈ W, S.indicator (fun _ => (1 : ℝ)) n =
        ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card * (if ∀ p ∈ A T, ¬p ∣ n then 1 else 0) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := hW n hn
      rw [Set.indicator_apply]
      have e1 : (if n ∈ S then (1 : ℝ) else 0) = ∏ j ∈ J, (1 - (if ¬ good j n then (1 : ℝ) else 0)) := by
        have : ∀ j ∈ J, (1 - (if ¬ good j n then (1 : ℝ) else 0)) = if good j n then 1 else 0 := by
          intro j _; by_cases hg : good j n <;> simp [hg]
        rw [Finset.prod_congr rfl this, Finset.prod_boole]
        exact if_congr (hmemS n hn1 hn2) rfl rfl
      rw [e1, prod_one_sub_boole]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [if_congr (hAiff T (Finset.mem_powerset.1 hT) n) rfl rfl]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum, Finset.sum_boole]
  -- the windows
  have hx0 : 0 < x := by linarith
  have hLs : Real.log X ^ (1 / 5 : ℝ) ≤ sL := by
    rw [hsL, Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hyX : X / sL ≤ y :=
    le_trans (div_le_div_of_nonneg_left hX0.le (by positivity) hLs) hy
  have hXL : 2 * L ^ 2 ≤ X := by
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have h1 : (1 : ℝ) ≤ (E + 1) ^ (2 * ⌈Real.exp 1 * (Real.log L + 400)⌉₊ + 1) := one_le_pow₀ (by linarith)
    have h2 : (0 : ℝ) ≤ (⌈Real.exp 1 * (Real.log L + 400)⌉₊ : ℝ) := Nat.cast_nonneg _
    have h3 : 2 ≤ X / L ^ 2 := le_trans (by nlinarith) b2
    rwa [le_div_iff₀ (by positivity)] at h3
  have hy1 : 1 ≤ y := by
    have h1 : sL ≤ L := by nlinarith
    have h2 : 1 ≤ X / sL := by rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have ha1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hx0))
  have hca : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hcb : x + y - 1 < (⌊x + y⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (x + y); linarith
  have hab1 : ⌈x⌉₊ ≤ ⌊x + y⌋₊ + 1 := by
    have : (⌈x⌉₊ : ℝ) < (⌊x + y⌋₊ : ℝ) + 1 := by linarith
    have : ⌈x⌉₊ < ⌊x + y⌋₊ + 1 := by exact_mod_cast this
    omega
  have hb1 : (⌊x + y⌋₊ : ℝ) ≤ 2 * X := le_trans (Nat.floor_le (by linarith)) hxy
  have hlW : |((⌊x + y⌋₊ : ℝ) - ⌈x⌉₊ + 1) - y| ≤ 1 := by
    have h1 : (⌊x + y⌋₊ : ℝ) ≤ x + y := Nat.floor_le (by linarith)
    have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    rw [abs_le]; constructor <;> linarith
  have ha2 : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hX0))
  have hca2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0.le
  have hcb2 : 2 * X - 1 < (⌊2 * X⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (2 * X); linarith
  have hab2 : ⌈X⌉₊ ≤ ⌊2 * X⌋₊ + 1 := by
    have : (⌈X⌉₊ : ℝ) < (⌊2 * X⌋₊ : ℝ) + 1 := by linarith
    have : ⌈X⌉₊ < ⌊2 * X⌋₊ + 1 := by exact_mod_cast this
    omega
  have hb2 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hlZ : |((⌊2 * X⌋₊ : ℝ) - ⌈X⌉₊ + 1) - X| ≤ 1 := by
    have h2 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    rw [abs_le]; constructor <;> linarith
  have hW1 : ∀ n ∈ Icc ⌈x⌉₊ ⌊x + y⌋₊, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : x ≤ (n : ℝ) := Nat.ceil_le.1 hn.1
    have h2 : (n : ℝ) ≤ ⌊x + y⌋₊ := by exact_mod_cast hn.2
    constructor <;> linarith
  have hW2 : ∀ n ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : X ≤ (n : ℝ) := Nat.ceil_le.1 hn.1
    have h2 : (n : ℝ) ≤ ⌊2 * X⌋₊ := by exact_mod_cast hn.2
    constructor <;> linarith
  rw [hid _ hW1, hid _ hW2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- each sifting set
  have hT : ∀ T ∈ J.powerset,
      |(1 / y) * ((-1 : ℝ) ^ T.card * (((Icc ⌈x⌉₊ ⌊x + y⌋₊).filter (fun m => ∀ p ∈ A T, ¬p ∣ m)).card : ℝ)) -
        (1 / X) * ((-1 : ℝ) ^ T.card * (((Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun m => ∀ p ∈ A T, ¬p ∣ m)).card : ℝ))| ≤
        14 * sL / L ^ 2 := by
    intro T _
    have e : (1 / y) * ((-1 : ℝ) ^ T.card * (((Icc ⌈x⌉₊ ⌊x + y⌋₊).filter (fun m => ∀ p ∈ A T, ¬p ∣ m)).card : ℝ)) -
        (1 / X) * ((-1 : ℝ) ^ T.card * (((Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun m => ∀ p ∈ A T, ¬p ∣ m)).card : ℝ)) =
        (-1 : ℝ) ^ T.card * ((1 / y) * (((Icc ⌈x⌉₊ ⌊x + y⌋₊).filter (fun m => ∀ p ∈ A T, ¬p ∣ m)).card : ℝ) -
          (1 / X) * (((Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun m => ∀ p ∈ A T, ¬p ∣ m)).card : ℝ)) := by ring
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hV0 : 0 ≤ ∏ p ∈ A T, (1 - (1 : ℝ) / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp1 : (1 : ℝ) ≤ p := by
        have := (Finset.mem_filter.1 (hAsub T hp)).2.one_lt
        exact_mod_cast this.le
      rw [sub_nonneg, div_le_one (by linarith)]; exact hp1
    have hV1 : ∏ p ∈ A T, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
      refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
      · have hp1 : (1 : ℝ) ≤ p := by
          have := (Finset.mem_filter.1 (hAsub T hp)).2.one_lt
          exact_mod_cast this.le
        rw [sub_nonneg, div_le_one (by linarith)]; exact hp1
      · have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
    exact per_T_bound y X L sL _ _ _ _ _ hyX hXL hL1 hsL1 hV0 hV1 hlW hlZ
      (hX₁ X hXa (A T) (hAsub T) _ _ ha1 hab1 hb1) (hX₁ X hXa (A T) (hAsub T) _ _ ha2 hab2 hb2)
  -- sum over the sifting sets
  have hcardJ : J.card ≤ K := by
    calc J.card ≤ (Icc 1 K).card := Finset.card_filter_le _ _
      _ = K := by simp
  have hpow : ((J.powerset.card : ℕ) : ℝ) ≤ sL := by
    rw [Finset.card_powerset]
    calc ((2 ^ J.card : ℕ) : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hcardJ
      _ ≤ sL := by exact_mod_cast h2K
  have hsum := Finset.abs_sum_le_sum_abs (fun T => (1 / y) * ((-1 : ℝ) ^ T.card *
      (((Icc ⌈x⌉₊ ⌊x + y⌋₊).filter (fun m => ∀ p ∈ A T, ¬p ∣ m)).card : ℝ)) -
      (1 / X) * ((-1 : ℝ) ^ T.card * (((Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun m => ∀ p ∈ A T, ¬p ∣ m)).card : ℝ)))
      J.powerset
  have hsum2 := Finset.sum_le_card_nsmul J.powerset _ (14 * sL / L ^ 2) hT
  rw [nsmul_eq_mul] at hsum2
  have hfin : ((J.powerset.card : ℕ) : ℝ) * (14 * sL / L ^ 2) ≤ 14 / L := by
    calc ((J.powerset.card : ℕ) : ℝ) * (14 * sL / L ^ 2) ≤ sL * (14 * sL / L ^ 2) := by
          gcongr
      _ = 14 * (sL * sL) / L ^ 2 := by ring
      _ = 14 / L := by rw [hsLsq]; field_simp
  have hroot : Real.log X ^ (1 / 21 : ℝ) ≤ L := by
    calc Real.log X ^ (1 / 21 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  have hr0 : 0 < Real.log X ^ (1 / 21 : ℝ) := by positivity
  have hlast : 14 / L ≤ 20 / Real.log X ^ (1 / 21 : ℝ) := by
    rw [div_le_div_iff₀ hL0 hr0]; linarith
  exact hsum.trans (hsum2.trans (hfin.trans hlast))

end SieveDev

theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
  SieveDev.k2h3
