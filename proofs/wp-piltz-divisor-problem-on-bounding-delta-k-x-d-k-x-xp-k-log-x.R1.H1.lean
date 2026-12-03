import OMAReductions.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1

-- Proof of wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R1.H1
-- Credit: @Oceanswave

/-!
Proves `wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R1.H1`: lifts the integer-grid
and unit-fraction `ε = 1 / (m + 1)` asymptotic bound on `Dk k` to real `x` via explicit polynomial
and logarithmic Lipschitz estimates absorbed by `isLittleO_log_rpow_rpow_atTop`.
-/

open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x (Dk)
open Filter Asymptotics

private lemma pow_sub_bound {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∀ i : ℕ, 0 ≤ b ^ i - a ^ i ∧ b ^ i - a ^ i ≤ (i : ℝ) * (b - a) * b ^ i := by
  have hb : 1 ≤ b := le_trans ha hab
  intro i
  induction i with
  | zero =>
    constructor <;> norm_num
  | succ i ih =>
    have hsplit : b ^ (i + 1) - a ^ (i + 1) = (b - a) * b ^ i + a * (b ^ i - a ^ i) := by ring
    have hbi_pos : 0 ≤ b ^ i := pow_nonneg (by linarith) i
    have hbi_le : b ^ i ≤ b ^ (i + 1) := by
      rw [pow_succ]
      nlinarith
    have h1 : (b - a) * b ^ i ≤ (b - a) * b ^ (i + 1) :=
      mul_le_mul_of_nonneg_left hbi_le (by linarith)
    have h2 : a * (b ^ i - a ^ i) ≤ (i : ℝ) * (b - a) * b ^ (i + 1) := by
      calc a * (b ^ i - a ^ i)
          ≤ b * ((i : ℝ) * (b - a) * b ^ i) :=
            mul_le_mul hab ih.2 ih.1 (by linarith)
        _ = (i : ℝ) * (b - a) * (b ^ i * b) := by ring
        _ = (i : ℝ) * (b - a) * b ^ (i + 1) := by rw [← pow_succ]
    constructor
    · rw [hsplit]
      nlinarith [ih.1]
    · rw [hsplit, Nat.cast_succ]
      nlinarith

theorem OMA.solution :
    OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1.H1 := by
  intro hdisc k hk
  obtain ⟨P, hdeg, hP⟩ := hdisc k hk
  refine ⟨P, hdeg, ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_le : 1 / ((m : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ hm1_pos]
    have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    nlinarith
  obtain ⟨C, N₀, hC⟩ := hP m
  set C' : ℝ := max C 0
  set α : ℝ := ((k : ℝ) - 1) / (2 * (k : ℝ))
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hexp_pos : 0 < α + ε := by linarith
  set M_P : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|
  have hMP_nonneg : 0 ≤ M_P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlog_o : ∀ᶠ x : ℝ in atTop,
      ‖(Real.log x) ^ (P.natDegree : ℝ)‖ ≤ ‖x ^ (α + ε)‖ :=
    (isLittleO_log_rpow_rpow_atTop (P.natDegree : ℝ) hexp_pos).eventuallyLE
  refine Asymptotics.IsBigO.of_bound (C' + M_P * (1 + (P.natDegree : ℝ))) ?_
  filter_upwards [hlog_o, eventually_ge_atTop (max (N₀ : ℝ) (Real.exp 1 + 1))] with x hx_o hx_ge
  have hxN0 : (N₀ : ℝ) ≤ x := le_trans (le_max_left _ _) hx_ge
  have hxE : Real.exp 1 + 1 ≤ x := le_trans (le_max_right _ _) hx_ge
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have : Real.exp 0 < Real.exp 1 := Real.exp_lt_exp.mpr zero_lt_one
    rwa [Real.exp_zero] at this
  have hx_pos : 0 < x := by linarith
  let N : ℕ := ⌊x⌋₊
  have hN_geN0 : N₀ ≤ N := Nat.le_floor hxN0
  have hN_leX : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_ltN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_geE : Real.exp 1 ≤ (N : ℝ) := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hN_geE
  have hlog_le : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_leX
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log x := le_trans hlogN_ge1 hlog_le
  have hDk_eq : Dk k x = Dk k (N : ℝ) := by
    unfold Dk
    rw [Nat.floor_natCast]
  have hmain_term : |Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))| ≤
      C' * x ^ (α + ε) := by
    have hbase := hC N hN_geN0
    have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (α + 1 / ((m : ℝ) + 1)) :=
      Real.rpow_nonneg hN_pos.le _
    have hpow_le : (N : ℝ) ^ (α + 1 / ((m : ℝ) + 1)) ≤ x ^ (α + ε) := by
      calc (N : ℝ) ^ (α + 1 / ((m : ℝ) + 1))
          ≤ (N : ℝ) ^ (α + ε) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ ≤ x ^ (α + ε) := Real.rpow_le_rpow hN_pos.le hN_leX hexp_pos.le
    calc |Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))|
        ≤ C * (N : ℝ) ^ (α + 1 / ((m : ℝ) + 1)) := hbase
      _ ≤ C' * (N : ℝ) ^ (α + 1 / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hNpow_nonneg
      _ ≤ C' * x ^ (α + ε) := mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0)
  have hPeval_x : |P.eval (Real.log x)| ≤ M_P * (Real.log x) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    calc |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (Real.log x) ^ i|
        ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * (Real.log x) ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (Real.log x) ^ P.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) i)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogX_ge1 hi_le) (abs_nonneg _)
      _ = M_P * (Real.log x) ^ P.natDegree := by
          rw [← Finset.sum_mul]
  have hpieceA : |((N : ℝ) - x) * P.eval (Real.log x)| ≤ M_P * (Real.log x) ^ P.natDegree := by
    rw [abs_mul]
    have hdiff_le : |(N : ℝ) - x| ≤ 1 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    calc |(N : ℝ) - x| * |P.eval (Real.log x)|
        ≤ 1 * (M_P * (Real.log x) ^ P.natDegree) :=
          mul_le_mul hdiff_le hPeval_x (abs_nonneg _) zero_le_one
      _ = M_P * (Real.log x) ^ P.natDegree := one_mul _
  have hNlog_diff : (N : ℝ) * (Real.log x - Real.log (N : ℝ)) ≤ 1 := by
    have hdiv : Real.log x - Real.log (N : ℝ) = Real.log (x / (N : ℝ)) :=
      (Real.log_div hx_pos.ne' hN_pos.ne').symm
    have hlog1 : Real.log (x / (N : ℝ)) ≤ x / (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx_pos hN_pos)
    have hmul : (N : ℝ) * (x / (N : ℝ) - 1) = x - (N : ℝ) := by
      rw [mul_sub, mul_div_cancel₀ _ hN_pos.ne', mul_one]
    have hstep : (N : ℝ) * (Real.log x - Real.log (N : ℝ)) ≤ (N : ℝ) * (x / (N : ℝ) - 1) := by
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hlog1 hN_pos.le
    linarith
  have hpieceB : |(N : ℝ) * (P.eval (Real.log (N : ℝ)) - P.eval (Real.log x))| ≤
      M_P * (P.natDegree : ℝ) * (Real.log x) ^ P.natDegree := by
    rw [abs_mul, abs_of_pos hN_pos, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      ← Finset.sum_sub_distrib]
    have hsum_bound : |∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i * (Real.log (N : ℝ)) ^ i - P.coeff i * (Real.log x) ^ i)| ≤
        ∑ i ∈ Finset.range (P.natDegree + 1),
          |P.coeff i| * ((P.natDegree : ℝ) * (Real.log x - Real.log (N : ℝ)) *
            (Real.log x) ^ P.natDegree) := by
      calc |∑ i ∈ Finset.range (P.natDegree + 1),
            (P.coeff i * (Real.log (N : ℝ)) ^ i - P.coeff i * (Real.log x) ^ i)|
          ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
              |P.coeff i * (Real.log (N : ℝ)) ^ i - P.coeff i * (Real.log x) ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
              |P.coeff i| * ((P.natDegree : ℝ) * (Real.log x - Real.log (N : ℝ)) *
                (Real.log x) ^ P.natDegree) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hi_real : (i : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hi_le
            have hpb := pow_sub_bound hlogN_ge1 hlog_le i
            have hfac : |P.coeff i * (Real.log (N : ℝ)) ^ i - P.coeff i * (Real.log x) ^ i| =
                |P.coeff i| * ((Real.log x) ^ i - (Real.log (N : ℝ)) ^ i) := by
              rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg hpb.1]
            rw [hfac]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc (Real.log x) ^ i - (Real.log (N : ℝ)) ^ i
                ≤ (i : ℝ) * (Real.log x - Real.log (N : ℝ)) * (Real.log x) ^ i := hpb.2
              _ ≤ (P.natDegree : ℝ) * (Real.log x - Real.log (N : ℝ)) * (Real.log x) ^ P.natDegree := by
                  have h1 : (i : ℝ) * (Real.log x - Real.log (N : ℝ)) ≤
                      (P.natDegree : ℝ) * (Real.log x - Real.log (N : ℝ)) :=
                    mul_le_mul_of_nonneg_right hi_real (by linarith)
                  have h2 : (Real.log x) ^ i ≤ (Real.log x) ^ P.natDegree :=
                    pow_le_pow_right₀ hlogX_ge1 hi_le
                  exact mul_le_mul h1 h2 (pow_nonneg (by linarith) i)
                    (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    have hsum_eq : ∑ i ∈ Finset.range (P.natDegree + 1),
        |P.coeff i| * ((P.natDegree : ℝ) * (Real.log x - Real.log (N : ℝ)) *
          (Real.log x) ^ P.natDegree) =
        M_P * ((P.natDegree : ℝ) * (Real.log x - Real.log (N : ℝ)) *
          (Real.log x) ^ P.natDegree) := by
      rw [← Finset.sum_mul]
    have hprod_nonneg : 0 ≤ M_P * (P.natDegree : ℝ) * (Real.log x) ^ P.natDegree :=
      mul_nonneg (mul_nonneg hMP_nonneg (Nat.cast_nonneg _)) (pow_nonneg (by linarith) _)
    calc (N : ℝ) * |∑ i ∈ Finset.range (P.natDegree + 1),
            (P.coeff i * (Real.log (N : ℝ)) ^ i - P.coeff i * (Real.log x) ^ i)|
        ≤ (N : ℝ) * (M_P * ((P.natDegree : ℝ) * (Real.log x - Real.log (N : ℝ)) *
            (Real.log x) ^ P.natDegree)) := by
          rw [← hsum_eq]
          exact mul_le_mul_of_nonneg_left hsum_bound hN_pos.le
      _ = (M_P * (P.natDegree : ℝ) * (Real.log x) ^ P.natDegree) *
            ((N : ℝ) * (Real.log x - Real.log (N : ℝ))) := by ring
      _ ≤ (M_P * (P.natDegree : ℝ) * (Real.log x) ^ P.natDegree) * 1 :=
          mul_le_mul_of_nonneg_left hNlog_diff hprod_nonneg
      _ = M_P * (P.natDegree : ℝ) * (Real.log x) ^ P.natDegree := mul_one _
  have hlog_pow_le : (Real.log x) ^ P.natDegree ≤ x ^ (α + ε) := by
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hx_o
    exact hx_o
  have hsplit : Dk k x - x * P.eval (Real.log x) =
      (Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))) +
      ((N : ℝ) * (P.eval (Real.log (N : ℝ)) - P.eval (Real.log x)) +
        ((N : ℝ) - x) * P.eval (Real.log x)) := by
    rw [hDk_eq]
    ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), hsplit]
  have htri : |(Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))) +
      ((N : ℝ) * (P.eval (Real.log (N : ℝ)) - P.eval (Real.log x)) +
        ((N : ℝ) - x) * P.eval (Real.log x))| ≤
      |Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))| +
      (|(N : ℝ) * (P.eval (Real.log (N : ℝ)) - P.eval (Real.log x))| +
        |((N : ℝ) - x) * P.eval (Real.log x)|) :=
    le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
  have hdisc_le : M_P * (1 + (P.natDegree : ℝ)) * (Real.log x) ^ P.natDegree ≤
      M_P * (1 + (P.natDegree : ℝ)) * x ^ (α + ε) :=
    mul_le_mul_of_nonneg_left hlog_pow_le
      (mul_nonneg hMP_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) P.natDegree]))
  calc |(Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))) +
        ((N : ℝ) * (P.eval (Real.log (N : ℝ)) - P.eval (Real.log x)) +
          ((N : ℝ) - x) * P.eval (Real.log x))|
      ≤ C' * x ^ (α + ε) +
        (M_P * (P.natDegree : ℝ) * (Real.log x) ^ P.natDegree +
          M_P * (Real.log x) ^ P.natDegree) := by linarith
    _ = C' * x ^ (α + ε) + M_P * (1 + (P.natDegree : ℝ)) * (Real.log x) ^ P.natDegree := by ring
    _ ≤ C' * x ^ (α + ε) + M_P * (1 + (P.natDegree : ℝ)) * x ^ (α + ε) := by linarith
    _ = (C' + M_P * (1 + (P.natDegree : ℝ))) * x ^ (α + ε) := by ring
