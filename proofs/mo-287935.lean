import OMAStatements.S_mo_287935

namespace OMA.S_mo_287935

section Proofs

/-- Elementary factorial bound: `n! <= n^n` for all `n : ℕ`. -/
private theorem factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    exact Nat.mul_le_mul_left (k + 1) (le_trans ih hpow)

/-- Norm bound for `FormalMultilinearSeries.ofScalars ℂ c n`: `‖ofScalars ℂ c n‖ <= ‖c n‖`. -/
private theorem norm_ofScalars_le (c : ℕ → ℂ) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ c n‖ ≤ ‖c n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c n)) fun m => ?_
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, norm_mul,
    List.prod_ofFn, norm_prod]
  exact le_rfl

/-- For any entire function `phi` of exponential type with `‖phi z‖ <= C * exp(R * ‖z‖)`,
the Taylor coefficients satisfy `‖iteratedDeriv n phi 0‖ <= C * (exp 1 * max R 1)^n`. -/
private theorem iteratedDeriv_bound_of_expType {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    {C R : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ z : ℂ, ‖φ z‖ ≤ C * Real.exp (R * ‖z‖)) (n : ℕ) :
    ‖iteratedDeriv n φ 0‖ ≤ C * (Real.exp 1 * max R 1) ^ n := by
  set R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hR_le : R ≤ R₁ := le_max_left R 1
  cases n with
  | zero =>
    simpa [iteratedDeriv_zero] using hbd 0
  | succ k =>
    set m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    set r : ℝ := (m : ℝ) / R₁
    have hr_pos : 0 < r := div_pos hm_pos hR₁_pos
    have hdiff : DiffContOnCl ℂ φ (Metric.ball 0 r) := hφ.diffContOnCl
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖φ z‖ ≤ C * Real.exp (R₁ * r) := by
      intro z hz
      have hzn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      calc
        ‖φ z‖ ≤ C * Real.exp (R * ‖z‖) := hbd z
        _ = C * Real.exp (R * r) := by rw [hzn]
        _ ≤ C * Real.exp (R₁ * r) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hR_le (le_of_lt hr_pos))) hC
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr_pos hdiff hsphere
    have hR₁r : R₁ * r = (m : ℝ) := by
      dsimp [r]
      field_simp [ne_of_gt hR₁_pos]
    rw [hR₁r] at hcauchy
    have hfac_le : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
      exact_mod_cast factorial_le_pow_self m
    have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    have hr_pow : r ^ m = (m : ℝ) ^ m / R₁ ^ m := by
      dsimp [r]
      rw [div_pow]
    calc
      ‖iteratedDeriv m φ 0‖ ≤ (m.factorial : ℝ) * (C * Real.exp (m : ℝ)) / r ^ m := hcauchy
      _ ≤ (m : ℝ) ^ m * (C * Real.exp (m : ℝ)) / r ^ m := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg (le_of_lt hr_pos) m)
        exact mul_le_mul_of_nonneg_right hfac_le (mul_nonneg hC (le_of_lt (Real.exp_pos _)))
      _ = C * (Real.exp 1 * R₁) ^ m := by
        rw [hr_pow, hexp_m, mul_pow]
        have hm_pow_ne : ((m : ℝ) ^ m) ≠ 0 := pow_ne_zero m (ne_of_gt hm_pos)
        have hR₁_pow_ne : R₁ ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hR₁_pos)
        field_simp [hm_pow_ne, hR₁_pow_ne]

/-- Part 1: Taylor coefficient characterization of exponential type. -/
private theorem part1 (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) :
    IsExpType φ ↔
      ∃ (C R : ℝ), 0 ≤ C ∧ 0 ≤ R ∧ ∀ n : ℕ, ‖iteratedDeriv n φ 0‖ ≤ C * R ^ n := by
  constructor
  · rintro ⟨_, C, R, hC, _, hbd⟩
    refine ⟨C, Real.exp 1 * max R 1, hC,
      mul_nonneg (le_of_lt (Real.exp_pos 1)) (le_trans zero_le_one (le_max_right R 1)),
      iteratedDeriv_bound_of_expType hφ hC hbd⟩
  · rintro ⟨C, R, hC, hR, hbd⟩
    refine ⟨hφ, C, R, hC, hR, fun z => ?_⟩
    have hball : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
      simp [Metric.mem_ball, dist_zero_right]
    have hsum := Complex.hasSum_taylorSeries_on_ball
      (hφ.differentiableOn : DifferentiableOn ℂ φ (Metric.ball 0 (‖z‖ + 1))) hball
    have hterm_le : ∀ n : ℕ,
        ‖((n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n φ 0)‖ ≤
          C * ((R * ‖z‖) ^ n / (n.factorial : ℝ)) := by
      intro n
      rw [sub_zero, norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
      have hbn := hbd n
      have hfac_nonneg : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      calc
        (n.factorial : ℝ)⁻¹ * (‖z‖ ^ n * ‖iteratedDeriv n φ 0‖)
            ≤ (n.factorial : ℝ)⁻¹ * (‖z‖ ^ n * (C * R ^ n)) := by
              apply mul_le_mul_of_nonneg_left _ hfac_nonneg
              exact mul_le_mul_of_nonneg_left hbn (pow_nonneg (norm_nonneg z) n)
        _ = C * ((R * ‖z‖) ^ n / (n.factorial : ℝ)) := by
              rw [mul_pow, div_eq_inv_mul]
              ring
    have hexp_sum : HasSum (fun n : ℕ => C * ((R * ‖z‖) ^ n / (n.factorial : ℝ)))
        (C * Real.exp (R * ‖z‖)) := by
      have h0 : HasSum (fun n : ℕ => (R * ‖z‖) ^ n / (n.factorial : ℝ)) (Real.exp (R * ‖z‖)) := by
        simpa [Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (R * ‖z‖)
      exact h0.mul_left C
    have hnorm_sum : Summable (fun n : ℕ =>
        ‖((n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n φ 0)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hexp_sum.summable
    calc
      ‖φ z‖ = ‖∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n φ 0)‖ := by
        rw [hsum.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖((n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n φ 0)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, C * ((R * ‖z‖) ^ n / (n.factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm_le hexp_sum.summable
      _ = C * Real.exp (R * ‖z‖) := hexp_sum.tsum_eq

/-- Monomial bound in `Exp_r`: `‖z^n‖ <= (n! / r^n) * exp(r * ‖z‖)` for any `r > 0`. -/
private theorem monomial_exp_bound {r : ℝ} (hr : 0 < r) (n : ℕ) (z : ℂ) :
    ‖(monomialExp n).1 z‖ ≤ ((n.factorial : ℝ) / r ^ n) * Real.exp (r * ‖z‖) := by
  change ‖z ^ n‖ ≤ ((n.factorial : ℝ) / r ^ n) * Real.exp (r * ‖z‖)
  rw [norm_pow]
  have hterm := Real.pow_div_factorial_le_exp (r * ‖z‖) (mul_nonneg (le_of_lt hr) (norm_nonneg z)) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hrpow : 0 < r ^ n := pow_pos hr n
  calc
    ‖z‖ ^ n = ((n.factorial : ℝ) / r ^ n) * ((r * ‖z‖) ^ n / (n.factorial : ℝ)) := by
      rw [mul_pow]
      field_simp [ne_of_gt hfac, ne_of_gt hrpow]
    _ ≤ ((n.factorial : ℝ) / r ^ n) * Real.exp (r * ‖z‖) :=
      mul_le_mul_of_nonneg_left hterm (div_nonneg (Nat.cast_nonneg _) (le_of_lt hrpow))

/-- Rapid decay of Borel coefficients `Lambda(z^n) / n!` for any `Lambda ∈ Exp(C)'`. -/
private theorem expTypeDual_coeff_bound (Λ : expTypeDualSubmodule) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n)‖ * r ^ n ≤ M := by
  rcases Λ.2 r (le_of_lt hr) with ⟨M, hM, hMbd⟩
  refine ⟨M, hM, fun n => ?_⟩
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hrpow : 0 < r ^ n := pow_pos hr n
  have hmono := hMbd (monomialExp n) ((n.factorial : ℝ) / r ^ n)
    (div_nonneg (Nat.cast_nonneg _) (le_of_lt hrpow)) (monomial_exp_bound hr n)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (n.factorial : ℝ)⁻¹ * ‖Λ.1 (monomialExp n)‖ * r ^ n
        ≤ (n.factorial : ℝ)⁻¹ * (M * ((n.factorial : ℝ) / r ^ n)) * r ^ n := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hrpow)
          exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = M := by field_simp [ne_of_gt hfac, ne_of_gt hrpow]

/-- Tail bound for a power series with exponentially bounded coefficients:
if `‖iteratedDeriv n phi 0‖ <= C * R^n`, then the N-th Taylor remainder is bounded by
`C * (R/(R+1))^N * exp((R+1)*‖z‖)`. -/
private theorem taylor_tail_bound {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbd : ∀ n : ℕ, ‖iteratedDeriv n φ 0‖ ≤ C * R ^ n) (N : ℕ) (z : ℂ) :
    ‖φ z - ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0) * z ^ n‖ ≤
      (C * (R / (R + 1)) ^ N) * Real.exp ((R + 1) * ‖z‖) := by
  have hR1_pos : 0 < R + 1 := by linarith
  have hball : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    simp [Metric.mem_ball, dist_zero_right]
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0) * z ^ n) (φ z) := by
    have h0 := Complex.hasSum_taylorSeries_on_ball
      (hφ.differentiableOn : DifferentiableOn ℂ φ (Metric.ball 0 (‖z‖ + 1))) hball
    have heq : (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0) * z ^ n) =
        fun n : ℕ => (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n φ 0 := by
      ext n
      simp only [sub_zero, smul_eq_mul]
      ring
    rw [heq]
    exact h0
  have htail : HasSum (fun k : ℕ =>
      (((k + N).factorial : ℂ)⁻¹ * iteratedDeriv (k + N) φ 0) * z ^ (k + N))
      (φ z - ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0) * z ^ n) :=
    (hasSum_nat_add_iff' N).mpr hsum
  have hq_nonneg : 0 ≤ R / (R + 1) := div_nonneg hR (le_of_lt hR1_pos)
  have hq_le_one : R / (R + 1) ≤ 1 := (div_le_one hR1_pos).mpr (by linarith)
  have hterm_le : ∀ k : ℕ,
      ‖(((k + N).factorial : ℂ)⁻¹ * iteratedDeriv (k + N) φ 0) * z ^ (k + N)‖ ≤
        (C * (R / (R + 1)) ^ N) * (((R + 1) * ‖z‖) ^ (k + N) / ((k + N).factorial : ℝ)) := by
    intro k
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    have hfac_nonneg : (0 : ℝ) ≤ ((k + N).factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hratio : R ^ (k + N) ≤ (R / (R + 1)) ^ N * (R + 1) ^ (k + N) := by
      have h1 : (R / (R + 1)) ^ (k + N) ≤ (R / (R + 1)) ^ N :=
        pow_le_pow_of_le_one hq_nonneg hq_le_one (Nat.le_add_left N k)
      have h2 : R ^ (k + N) = (R / (R + 1)) ^ (k + N) * (R + 1) ^ (k + N) := by
        rw [div_pow]
        field_simp [ne_of_gt hR1_pos]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hR1_pos) _)
    calc
      ((k + N).factorial : ℝ)⁻¹ * ‖iteratedDeriv (k + N) φ 0‖ * ‖z‖ ^ (k + N)
          ≤ ((k + N).factorial : ℝ)⁻¹ * (C * R ^ (k + N)) * ‖z‖ ^ (k + N) := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) _)
            exact mul_le_mul_of_nonneg_left (hbd (k + N)) hfac_nonneg
      _ ≤ ((k + N).factorial : ℝ)⁻¹ * (C * ((R / (R + 1)) ^ N * (R + 1) ^ (k + N))) *
            ‖z‖ ^ (k + N) := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) _)
            apply mul_le_mul_of_nonneg_left _ hfac_nonneg
            exact mul_le_mul_of_nonneg_left hratio hC
      _ = (C * (R / (R + 1)) ^ N) * (((R + 1) * ‖z‖) ^ (k + N) / ((k + N).factorial : ℝ)) := by
            rw [mul_pow, div_eq_inv_mul]
            ring
  have hexp_full : HasSum (fun n : ℕ =>
      (C * (R / (R + 1)) ^ N) * (((R + 1) * ‖z‖) ^ n / (n.factorial : ℝ)))
      ((C * (R / (R + 1)) ^ N) * Real.exp ((R + 1) * ‖z‖)) := by
    have h0 : HasSum (fun n : ℕ => ((R + 1) * ‖z‖) ^ n / (n.factorial : ℝ))
        (Real.exp ((R + 1) * ‖z‖)) := by
      simpa [Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ((R + 1) * ‖z‖)
    exact h0.mul_left (C * (R / (R + 1)) ^ N)
  have hexp_shift : Summable (fun k : ℕ =>
      (C * (R / (R + 1)) ^ N) * (((R + 1) * ‖z‖) ^ (k + N) / ((k + N).factorial : ℝ))) :=
    (summable_nat_add_iff N).mpr hexp_full.summable
  have hnorm_sum : Summable (fun k : ℕ =>
      ‖(((k + N).factorial : ℂ)⁻¹ * iteratedDeriv (k + N) φ 0) * z ^ (k + N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hexp_shift
  have hshift_le : ∑' k : ℕ,
      (C * (R / (R + 1)) ^ N) * (((R + 1) * ‖z‖) ^ (k + N) / ((k + N).factorial : ℝ)) ≤
      (C * (R / (R + 1)) ^ N) * Real.exp ((R + 1) * ‖z‖) := by
    have hsplit := ((hasSum_nat_add_iff' N).mpr hexp_full).tsum_eq
    have hfin_nonneg : 0 ≤ ∑ n ∈ Finset.range N,
        (C * (R / (R + 1)) ^ N) * (((R + 1) * ‖z‖) ^ n / (n.factorial : ℝ)) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg hC (pow_nonneg hq_nonneg N))
        (div_nonneg (pow_nonneg (mul_nonneg (le_of_lt hR1_pos) (norm_nonneg z)) n)
          (Nat.cast_nonneg _))
    linarith
  calc
    ‖φ z - ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0) * z ^ n‖
        = ‖∑' k : ℕ, (((k + N).factorial : ℂ)⁻¹ * iteratedDeriv (k + N) φ 0) * z ^ (k + N)‖ := by
          rw [htail.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(((k + N).factorial : ℂ)⁻¹ * iteratedDeriv (k + N) φ 0) * z ^ (k + N)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ,
          (C * (R / (R + 1)) ^ N) * (((R + 1) * ‖z‖) ^ (k + N) / ((k + N).factorial : ℝ)) :=
          hnorm_sum.tsum_le_tsum hterm_le hexp_shift
    _ ≤ (C * (R / (R + 1)) ^ N) * Real.exp ((R + 1) * ‖z‖) := hshift_le

/-- Every continuous functional `Lambda ∈ Exp(C)'` evaluates on `phi ∈ Exp(C)` as
`HasSum (fun n => ((n!)⁻¹ * phi^{(n)}(0)) * Lambda(z^n)) (Lambda phi)`. -/
private theorem expTypeDual_hasSum_eval (Λ : expTypeDualSubmodule) (φ : expTypeSubmodule) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ.1 0) * Λ.1 (monomialExp n))
      (Λ.1 φ) := by
  rcases (part1 φ.1 φ.2.1).mp φ.2 with ⟨C, R, hC, hR, hbd⟩
  have hR1_pos : 0 < R + 1 := by linarith
  have h2R_pos : 0 < 2 * R + 1 := by linarith
  rcases expTypeDual_coeff_bound Λ h2R_pos with ⟨M₂, hM₂, hM₂bd⟩
  have hsumm_norm : Summable (fun n : ℕ =>
      ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ.1 0) * Λ.1 (monomialExp n)‖) := by
    have hgeom : Summable (fun n : ℕ => (C * M₂) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * M₂)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
    have h1 : ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ.1 0) * Λ.1 (monomialExp n)‖ =
        ‖iteratedDeriv n φ.1 0‖ * ‖(n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n)‖ := by
      rw [norm_mul, norm_mul, norm_mul]
      ring
    rw [h1]
    have hc : ‖(n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n)‖ ≤ M₂ / (2 * R + 1) ^ n :=
      (le_div_iff₀ (pow_pos h2R_pos n)).mpr (hM₂bd n)
    have hratio : R / (2 * R + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h2R_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc
      ‖iteratedDeriv n φ.1 0‖ * ‖(n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n)‖
          ≤ (C * R ^ n) * (M₂ / (2 * R + 1) ^ n) :=
            mul_le_mul (hbd n) hc (norm_nonneg _) (mul_nonneg hC (pow_nonneg hR n))
      _ = (C * M₂) * (R / (2 * R + 1)) ^ n := by
            rw [div_pow]
            ring
      _ ≤ (C * M₂) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg hR (le_of_lt h2R_pos)) hratio n)
              (mul_nonneg hC hM₂)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm]
  rcases Λ.2 (R + 1) (le_of_lt hR1_pos) with ⟨M₁, hM₁, hM₁bd⟩
  have hdist : ∀ N : ℕ,
      ‖Λ.1 φ - ∑ n ∈ Finset.range N,
          ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ.1 0) * Λ.1 (monomialExp n)‖ ≤
        M₁ * (C * (R / (R + 1)) ^ N) := by
    intro N
    let P_N : expTypeSubmodule :=
      ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ.1 0) • monomialExp n
    have hPN_eval : Λ.1 P_N = ∑ n ∈ Finset.range N,
        ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ.1 0) * Λ.1 (monomialExp n) := by
      simp [P_N, map_sum, map_smul, smul_eq_mul]
    have hPN_fun : ∀ z : ℂ, (φ - P_N).1 z =
        φ.1 z - ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ.1 0) * z ^ n := by
      intro z
      change φ.1 z - (P_N : ℂ → ℂ) z = _
      congr 1
      simp only [P_N, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, monomialExp]
    rw [← hPN_eval, ← map_sub]
    refine hM₁bd (φ - P_N) (C * (R / (R + 1)) ^ N)
      (mul_nonneg hC (pow_nonneg (div_nonneg hR (le_of_lt hR1_pos)) N)) (fun z => ?_)
    rw [hPN_fun z]
    exact taylor_tail_bound φ.2.1 hC hR hbd N z
  have htend0 : Filter.Tendsto (fun N : ℕ => M₁ * (C * (R / (R + 1)) ^ N))
      Filter.atTop (nhds 0) := by
    have hq_lt : R / (R + 1) < 1 := (div_lt_one hR1_pos).mpr (by linarith)
    have hq_nonneg : 0 ≤ R / (R + 1) := div_nonneg hR (le_of_lt hR1_pos)
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt
    simpa using (h1.const_mul C).const_mul M₁
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp htend0) ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_comm, dist_eq_norm]
  have h1 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg hM₁ (mul_nonneg hC (pow_nonneg (div_nonneg hR (le_of_lt hR1_pos)) N)))] at h1
  exact lt_of_le_of_lt (hdist N) h1

/-- For `expKernel w`, `iteratedDeriv n (expKernel w).1 0 = w^n`. -/
private theorem iteratedDeriv_expKernel_zero (w : ℂ) (n : ℕ) :
    iteratedDeriv n (expKernel w).1 0 = w ^ n := by
  have h : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ => Complex.exp (w * z)) =
      fun z : ℂ => w ^ k * Complex.exp (w * z) := by
    intro k
    induction k with
    | zero =>
      ext z
      simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      ext z
      have hd : HasDerivAt (fun x : ℂ => w ^ m * Complex.exp (w * x))
          (w ^ m * (Complex.exp (w * z) * w)) z := by
        have h1 : HasDerivAt (fun x : ℂ => w * x) w z := by
          simpa using (hasDerivAt_id z).const_mul w
        exact (h1.cexp).const_mul (w ^ m)
      rw [hd.deriv]
      ring
  change iteratedDeriv n (fun z : ℂ => Complex.exp (w * z)) 0 = w ^ n
  rw [h n]
  simp

/-- Fourier-Borel transform of `Lambda ∈ Exp(C)'` has Taylor expansion `sum_n (Lambda(z^n)/n!) * w^n`
and is an entire function. -/
private theorem fourierBorel_hasSum (Λ : expTypeDualSubmodule) (w : ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n)) * w ^ n)
      (Λ.1 (expKernel w)) := by
  have h := expTypeDual_hasSum_eval Λ (expKernel w)
  have heq : (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n)) * w ^ n) =
      fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n (expKernel w).1 0) *
        Λ.1 (monomialExp n) := by
    ext n
    rw [iteratedDeriv_expKernel_zero w n]
    ring
  rw [heq]
  exact h

private theorem fourierBorel_radius_eq_top (Λ : expTypeDualSubmodule) :
    (FormalMultilinearSeries.ofScalars ℂ
      (fun n : ℕ => (n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n))).radius = ⊤ := by
  let c : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by
      exact_mod_cast pos_iff_ne_zero.mpr hr0
    rcases expTypeDual_coeff_bound Λ hr_pos with ⟨M, _, hMbd⟩
    refine p.le_radius_of_bound M fun n => ?_
    exact le_trans (mul_le_mul_of_nonneg_right (norm_ofScalars_le c n) (pow_nonneg r.coe_nonneg n))
      (hMbd n)

private theorem fourierBorel_hasFPowerSeriesOnBall (Λ : expTypeDualSubmodule) :
    HasFPowerSeriesOnBall (fun w : ℂ => Λ.1 (expKernel w))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ => (n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n))) 0 ⊤ := by
  let c : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * Λ.1 (monomialExp n)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : p.radius = ⊤ := fourierBorel_radius_eq_top Λ
  have hfps : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    rw [← hrad]
    exact p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have hsum_eq : p.sum = fun w : ℂ => Λ.1 (expKernel w) := by
    ext w
    have hw : w ∈ Metric.eball (0 : ℂ) ⊤ := by
      simp
    have h1 : HasSum (fun n : ℕ => c n * w ^ n) (p.sum w) := by
      have h2 := hfps.hasSum hw
      simpa [p, FormalMultilinearSeries.ofScalars, add_zero, smul_eq_mul, mul_comm] using h2
    exact h1.unique (fourierBorel_hasSum Λ w)
  rw [← hsum_eq]
  exact hfps

private theorem fourierBorel_differentiable (Λ : expTypeDualSubmodule) :
    Differentiable ℂ (fun w : ℂ => Λ.1 (expKernel w)) := by
  have hfps := fourierBorel_hasFPowerSeriesOnBall Λ
  exact differentiableOn_univ.mp (by
    simpa [Metric.eball_top] using hfps.differentiableOn)

private theorem iteratedDeriv_fourierBorel (Λ : expTypeDualSubmodule) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ => Λ.1 (expKernel w)) 0 = Λ.1 (monomialExp n) := by
  let F : ℂ → ℂ := fun w => Λ.1 (expKernel w)
  have hF : Differentiable ℂ F := fourierBorel_differentiable Λ
  let c₁ : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * Λ.1 (monomialExp k)
  let c₂ : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k F 0
  let p₁ : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c₁
  let p₂ : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c₂
  have h1 : HasFPowerSeriesAt F p₁ 0 :=
    (fourierBorel_hasFPowerSeriesOnBall Λ).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesOnBall F p₂ 0 1 := by
    refine ⟨?_, by simp, fun {y} hy => ?_⟩
    · rcases (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn hF.continuous.continuousOn
        with ⟨K, hK⟩
      have hle : (2 : NNReal) ≤ p₂.radius := by
        refine p₂.le_radius_of_bound (max K 0) fun k => ?_
        have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
          (by norm_num : (0 : ℝ) < 2) (hF.diffContOnCl : DiffContOnCl ℂ F (Metric.ball 0 2))
          (fun z hz => le_trans (hK z (Metric.sphere_subset_closedBall hz)) (le_max_left K 0))
        have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hcb : ‖c₂ k‖ * (2 : ℝ) ^ k ≤ max K 0 := by
          dsimp [c₂]
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          calc
            (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k F 0‖ * 2 ^ k
                ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * max K 0 / 2 ^ k) * 2 ^ k := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  exact mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr (Nat.cast_nonneg _))
            _ = max K 0 := by field_simp [ne_of_gt hfac]
        exact le_trans (mul_le_mul_of_nonneg_right (norm_ofScalars_le c₂ k) (by positivity)) hcb
      have hr_le : (1 : ENNReal) ≤ (2 : NNReal) := by norm_num
      exact le_trans hr_le hle
    · have hy' : y ∈ Metric.ball (0 : ℂ) 1 := by
        simp only [Metric.mem_eball, edist_dist] at hy
        rw [Metric.mem_ball]
        exact ENNReal.ofReal_lt_one.mp hy
      have hsum := Complex.hasSum_taylorSeries_on_ball
        (hF.differentiableOn : DifferentiableOn ℂ F (Metric.ball 0 1)) hy'
      have heq : (fun k : ℕ => p₂ k fun _ => y) =
          fun k : ℕ => (k.factorial : ℂ)⁻¹ • (y - 0) ^ k • iteratedDeriv k F 0 := by
        ext k
        simp only [p₂, c₂, FormalMultilinearSeries.ofScalars, smul_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, sub_zero, smul_eq_mul]
        ring
      rw [heq, zero_add]
      exact hsum
  have hp_eq : p₁ = p₂ := h1.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have hcoeff : c₁ n = c₂ n := by
    have hfn := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) hp_eq
    simpa [p₁, p₂, FormalMultilinearSeries.ofScalars] using hfn
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := congrArg (fun z : ℂ => (n.factorial : ℂ) * z) hcoeff
  dsimp [c₁, c₂] at hmul
  rw [← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul, ← mul_assoc, mul_inv_cancel₀ hfac_ne,
    one_mul] at hmul
  exact hmul.symm

/-- Inverse Borel-Taylor pairing: every entire function `F` defines a continuous linear
functional on `Exp(C)` via `phi ↦ sum_n (F^{(n)}(0) / n!) * phi^{(n)}(0)`. -/
private theorem borelPairing_summable (F : entireSubmodule) (φ : expTypeSubmodule) :
    Summable (fun n : ℕ =>
      ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0 * iteratedDeriv n φ.1 0‖) := by
  rcases (part1 φ.1 φ.2.1).mp φ.2 with ⟨C, R, hC, hR, hbd⟩
  set ρ : ℝ := 2 * R + 1
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  rcases (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn F.2.continuous.continuousOn
    with ⟨K, hK⟩
  set K₀ : ℝ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right K 0
  have hgeom : Summable (fun n : ℕ => (K₀ * C) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (K₀ * C)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ_pos
    (F.2.diffContOnCl : DiffContOnCl ℂ F.1 (Metric.ball 0 ρ))
    (fun z hz => le_trans (hK z (Metric.sphere_subset_closedBall hz)) (le_max_left K 0))
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hFn : ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0‖ ≤ K₀ / ρ ^ n := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n F.1 0‖
          ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * K₀ / ρ ^ n) :=
            mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = K₀ / ρ ^ n := by field_simp [ne_of_gt hfac]
  have hratio : R / ρ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hρ_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [ρ]
    linarith
  rw [norm_mul]
  calc
    ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0‖ * ‖iteratedDeriv n φ.1 0‖
        ≤ (K₀ / ρ ^ n) * (C * R ^ n) :=
          mul_le_mul hFn (hbd n) (norm_nonneg _) (div_nonneg hK₀ (pow_nonneg (le_of_lt hρ_pos) n))
    _ = (K₀ * C) * (R / ρ) ^ n := by
          rw [div_pow]
          ring
    _ ≤ (K₀ * C) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg hR (le_of_lt hρ_pos)) hratio n)
            (mul_nonneg hK₀ hC)

private noncomputable def borelInverseFun (F : entireSubmodule) : expTypeDualSubmodule := by
  let L : expTypeSubmodule →ₗ[ℂ] ℂ :=
    { toFun := fun φ =>
        ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0 * iteratedDeriv n φ.1 0
      map_add' := fun φ ψ => by
        have h1 := (borelPairing_summable F φ).of_norm
        have h2 := (borelPairing_summable F ψ).of_norm
        have hadd : ∀ n : ℕ, iteratedDeriv n (φ + ψ).1 0 =
            iteratedDeriv n φ.1 0 + iteratedDeriv n ψ.1 0 := fun n =>
          iteratedDeriv_add (φ.2.1.contDiff.contDiffAt) (ψ.2.1.contDiff.contDiffAt)
        simp_rw [hadd, mul_add]
        exact h1.tsum_add h2
      map_smul' := fun c φ => by
        have hsmul : ∀ n : ℕ, iteratedDeriv n (c • φ).1 0 =
            c * iteratedDeriv n φ.1 0 := fun n => by
          simp [iteratedDeriv_const_smul_field]
        simp_rw [hsmul, RingHom.id_apply, smul_eq_mul]
        have heq : (fun n : ℕ =>
            (n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0 * (c * iteratedDeriv n φ.1 0)) =
            fun n : ℕ => c * ((n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0 *
              iteratedDeriv n φ.1 0) := by
          ext n
          ring
        rw [heq, tsum_mul_left] }
  refine ⟨L, fun R _ => ?_⟩
  set R' : ℝ := Real.exp 1 * max R 1
  have hR'_nonneg : 0 ≤ R' :=
    mul_nonneg (le_of_lt (Real.exp_pos 1)) (le_trans zero_le_one (le_max_right R 1))
  set ρ : ℝ := 2 * R' + 1
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  rcases (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn F.2.continuous.continuousOn
    with ⟨K, hK⟩
  set K₀ : ℝ := max K 0
  have hK₀ : 0 ≤ K₀ := le_max_right K 0
  refine ⟨2 * K₀, by linarith, fun φ C hC hφbd => ?_⟩
  have hterm_le : ∀ n : ℕ,
      ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0 * iteratedDeriv n φ.1 0‖ ≤
        (K₀ * C) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ_pos
      (F.2.diffContOnCl : DiffContOnCl ℂ F.1 (Metric.ball 0 ρ))
      (fun z hz => le_trans (hK z (Metric.sphere_subset_closedBall hz)) (le_max_left K 0))
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hFn : ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0‖ ≤ K₀ / ρ ^ n := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc
        (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n F.1 0‖
            ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * K₀ / ρ ^ n) :=
              mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = K₀ / ρ ^ n := by field_simp [ne_of_gt hfac]
    have hφn : ‖iteratedDeriv n φ.1 0‖ ≤ C * R' ^ n :=
      iteratedDeriv_bound_of_expType φ.2.1 hC hφbd n
    have hratio : R' / ρ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hρ_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp [ρ]
      linarith
    rw [norm_mul]
    calc
      ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0‖ * ‖iteratedDeriv n φ.1 0‖
          ≤ (K₀ / ρ ^ n) * (C * R' ^ n) :=
            mul_le_mul hFn hφn (norm_nonneg _) (div_nonneg hK₀ (pow_nonneg (le_of_lt hρ_pos) n))
      _ = (K₀ * C) * (R' / ρ) ^ n := by
            rw [div_pow]
            ring
      _ ≤ (K₀ * C) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg hR'_nonneg (le_of_lt hρ_pos)) hratio n)
              (mul_nonneg hK₀ hC)
  have hgeom : HasSum (fun n : ℕ => (K₀ * C) * (1 / 2 : ℝ) ^ n) ((2 * K₀) * C) := by
    have h0 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (K₀ * C)
    have hval : (K₀ * C) * (1 - (1 / 2 : ℝ))⁻¹ = (2 * K₀) * C := by ring
    rwa [hval] at h0
  calc
    ‖L φ‖ ≤ ∑' n : ℕ, ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0 * iteratedDeriv n φ.1 0‖ :=
      norm_tsum_le_tsum_norm (borelPairing_summable F φ)
    _ ≤ ∑' n : ℕ, (K₀ * C) * (1 / 2 : ℝ) ^ n :=
      (borelPairing_summable F φ).tsum_le_tsum hterm_le hgeom.summable
    _ = (2 * K₀) * C := hgeom.tsum_eq

/-- Part 2: Fourier-Borel linear equivalence `Exp(C)' ≃_C O(C)`. -/
private noncomputable def fourierBorelEquiv : expTypeDualSubmodule ≃ₗ[ℂ] entireSubmodule where
  toFun Λ := ⟨fun w => Λ.1 (expKernel w), fourierBorel_differentiable Λ⟩
  map_add' _ _ := by
    ext w
    rfl
  map_smul' _ _ := by
    ext w
    rfl
  invFun := borelInverseFun
  left_inv Λ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro φ
    have h1 := expTypeDual_hasSum_eval Λ φ
    have heq : (fun n : ℕ =>
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun w => Λ.1 (expKernel w)) 0 *
          iteratedDeriv n φ.1 0) =
        fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ.1 0) * Λ.1 (monomialExp n) := by
      ext n
      rw [iteratedDeriv_fourierBorel Λ n]
      ring
    have h2 : HasSum (fun n : ℕ =>
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun w => Λ.1 (expKernel w)) 0 *
          iteratedDeriv n φ.1 0) (Λ.1 φ) := by
      rw [heq]
      exact h1
    exact h2.tsum_eq
  right_inv F := by
    apply Subtype.ext
    ext w
    have hball : w ∈ Metric.ball (0 : ℂ) (‖w‖ + 1) := by
      simp [Metric.mem_ball, dist_zero_right]
    have hsum := Complex.hasSum_taylorSeries_on_ball
      (F.2.differentiableOn : DifferentiableOn ℂ F.1 (Metric.ball 0 (‖w‖ + 1))) hball
    have heq : (fun n : ℕ =>
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0 * iteratedDeriv n (expKernel w).1 0) =
        fun n : ℕ => (n.factorial : ℂ)⁻¹ • (w - 0) ^ n • iteratedDeriv n F.1 0 := by
      ext n
      rw [iteratedDeriv_expKernel_zero w n]
      simp only [sub_zero, smul_eq_mul]
      ring
    have hsum' : HasSum (fun n : ℕ =>
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n F.1 0 * iteratedDeriv n (expKernel w).1 0) (F.1 w) := by
      rw [heq]
      exact hsum
    exact hsum'.tsum_eq

/-- Integrability of `x ↦ phi(x) * exp(-x^2)` for any `phi ∈ Exp(C)`. -/
private theorem expType_gaussian_integrable (φ : expTypeSubmodule) :
    MeasureTheory.Integrable (fun x : ℝ => φ.1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)) := by
  rcases φ.2 with ⟨hφ, C, R, hC, _, hbd⟩
  have hdom_pos : MeasureTheory.Integrable (fun x : ℝ =>
      C * (Real.exp (-x ^ 2 + R * x) + Real.exp (-x ^ 2 - R * x))) := by
    have h1 : MeasureTheory.Integrable (fun x : ℝ =>
        ‖Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + (R : ℂ) * (x : ℂ) + 0)‖) :=
      (integrable_cexp_quadratic' (by norm_num : (-1 : ℂ).re < 0) (R : ℂ) 0).norm
    have h2 : MeasureTheory.Integrable (fun x : ℝ =>
        ‖Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + (-R : ℂ) * (x : ℂ) + 0)‖) :=
      (integrable_cexp_quadratic' (by norm_num : (-1 : ℂ).re < 0) (-R : ℂ) 0).norm
    have h1' : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-x ^ 2 + R * x)) := by
      refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.norm_exp]
      congr 1
      simp [sq]
    have h2' : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-x ^ 2 - R * x)) := by
      refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.norm_exp]
      congr 1
      simp [sq, sub_eq_add_neg]
    exact (h1'.add h2').const_mul C
  refine hdom_pos.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((hφ.continuous.comp Complex.continuous_ofReal).mul
      ((Complex.continuous_ofReal.pow 2).neg.cexp)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp]
    have hre : (-(x : ℂ) ^ 2).re = -x ^ 2 := by simp [sq]
    rw [hre]
    have hφx : ‖φ.1 (x : ℂ)‖ ≤ C * Real.exp (R * |x|) := by
      simpa [Complex.norm_real] using hbd (x : ℂ)
    have hexp_abs : Real.exp (R * |x|) * Real.exp (-x ^ 2) ≤
        Real.exp (-x ^ 2 + R * x) + Real.exp (-x ^ 2 - R * x) := by
      rw [← Real.exp_add]
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, add_comm]
        linarith [Real.exp_pos (-x ^ 2 - R * x)]
      · rw [abs_of_nonpos hx]
        have heq : R * -x + -x ^ 2 = -x ^ 2 - R * x := by ring
        rw [heq]
        linarith [Real.exp_pos (-x ^ 2 + R * x)]
    calc
      ‖φ.1 (x : ℂ)‖ * Real.exp (-x ^ 2)
          ≤ (C * Real.exp (R * |x|)) * Real.exp (-x ^ 2) :=
            mul_le_mul_of_nonneg_right hφx (le_of_lt (Real.exp_pos _))
      _ = C * (Real.exp (R * |x|) * Real.exp (-x ^ 2)) := by ring
      _ ≤ C * (Real.exp (-x ^ 2 + R * x) + Real.exp (-x ^ 2 - R * x)) :=
            mul_le_mul_of_nonneg_left hexp_abs hC

/-- Part 3: Concrete Gaussian functional example from the question. -/
private theorem part3 :
    ∃ Λg : expTypeDualSubmodule,
      (∀ φ : expTypeSubmodule, Λg.1 φ = ∫ x : ℝ, φ.1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)) ∧
      (∀ w : ℂ, Λg.1 (expKernel w) = (Real.sqrt Real.pi : ℂ) * Complex.exp (w ^ 2 / 4)) ∧
      ¬ IsExpType (fun w : ℂ => Λg.1 (expKernel w)) := by
  let L : expTypeSubmodule →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ x : ℝ, φ.1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)
      map_add' := fun φ ψ => by
        have hadd : (fun x : ℝ => (φ + ψ).1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)) =
            fun x : ℝ => φ.1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2) +
              ψ.1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2) := by
          ext x
          change (φ.1 (x : ℂ) + ψ.1 (x : ℂ)) * _ = _
          ring
        rw [hadd]
        exact MeasureTheory.integral_add (expType_gaussian_integrable φ)
          (expType_gaussian_integrable ψ)
      map_smul' := fun c φ => by
        have hsmul : (fun x : ℝ => (c • φ).1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)) =
            fun x : ℝ => c * (φ.1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)) := by
          ext x
          change (c * φ.1 (x : ℂ)) * _ = _
          ring
        rw [hsmul, RingHom.id_apply, smul_eq_mul, MeasureTheory.integral_const_mul] }
  have hcont : IsExpTypeDual L := by
    intro R _
    set gR : ℝ → ℝ := fun x => Real.exp (-x ^ 2 + R * x) + Real.exp (-x ^ 2 - R * x)
    have hgR_int : MeasureTheory.Integrable gR := by
      have h1 : MeasureTheory.Integrable (fun x : ℝ =>
          ‖Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + (R : ℂ) * (x : ℂ) + 0)‖) :=
        (integrable_cexp_quadratic' (by norm_num : (-1 : ℂ).re < 0) (R : ℂ) 0).norm
      have h2 : MeasureTheory.Integrable (fun x : ℝ =>
          ‖Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + (-R : ℂ) * (x : ℂ) + 0)‖) :=
        (integrable_cexp_quadratic' (by norm_num : (-1 : ℂ).re < 0) (-R : ℂ) 0).norm
      have h1' : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-x ^ 2 + R * x)) := by
        refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Complex.norm_exp]
        congr 1
        simp [sq]
      have h2' : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-x ^ 2 - R * x)) := by
        refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Complex.norm_exp]
        congr 1
        simp [sq, sub_eq_add_neg]
      exact h1'.add h2'
    have hgR_nonneg : ∀ x : ℝ, 0 ≤ gR x := fun x =>
      add_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    refine ⟨∫ x : ℝ, gR x, MeasureTheory.integral_nonneg hgR_nonneg, fun φ C hC hφbd => ?_⟩
    have hpt : ∀ x : ℝ, ‖φ.1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)‖ ≤ C * gR x := by
      intro x
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(x : ℂ) ^ 2).re = -x ^ 2 := by simp [sq]
      rw [hre]
      have hφx : ‖φ.1 (x : ℂ)‖ ≤ C * Real.exp (R * |x|) := by
        simpa [Complex.norm_real] using hφbd (x : ℂ)
      have hexp_abs : Real.exp (R * |x|) * Real.exp (-x ^ 2) ≤ gR x := by
        rw [← Real.exp_add]
        dsimp [gR]
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx, add_comm]
          linarith [Real.exp_pos (-x ^ 2 - R * x)]
        · rw [abs_of_nonpos hx]
          have heq : R * -x + -x ^ 2 = -x ^ 2 - R * x := by ring
          rw [heq]
          linarith [Real.exp_pos (-x ^ 2 + R * x)]
      calc
        ‖φ.1 (x : ℂ)‖ * Real.exp (-x ^ 2)
            ≤ (C * Real.exp (R * |x|)) * Real.exp (-x ^ 2) :=
              mul_le_mul_of_nonneg_right hφx (le_of_lt (Real.exp_pos _))
        _ = C * (Real.exp (R * |x|) * Real.exp (-x ^ 2)) := by ring
        _ ≤ C * gR x := mul_le_mul_of_nonneg_left hexp_abs hC
    calc
      ‖L φ‖ ≤ ∫ x : ℝ, ‖φ.1 (x : ℂ) * Complex.exp (-(x : ℂ) ^ 2)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, C * gR x :=
        MeasureTheory.integral_mono (expType_gaussian_integrable φ).norm (hgR_int.const_mul C) hpt
      _ = C * ∫ x : ℝ, gR x := MeasureTheory.integral_const_mul C gR
      _ = (∫ x : ℝ, gR x) * C := mul_comm _ _
  let Λg : expTypeDualSubmodule := ⟨L, hcont⟩
  have hgauss_eval : ∀ w : ℂ, Λg.1 (expKernel w) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (w ^ 2 / 4) := by
    intro w
    change ∫ x : ℝ, Complex.exp (w * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2) = _
    have hfun : (fun x : ℝ => Complex.exp (w * (x : ℂ)) * Complex.exp (-(x : ℂ) ^ 2)) =
        fun x : ℝ => Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + w * (x : ℂ) + 0) := by
      ext x
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hfun, integral_cexp_quadratic (by norm_num : (-1 : ℂ).re < 0) w 0]
    have hpi : ((Real.pi : ℂ) / -(-1 : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) := by
      rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
      norm_num
    have hexp : (0 : ℂ) - w ^ 2 / (4 * (-1 : ℂ)) = w ^ 2 / 4 := by ring
    rw [hpi, hexp]
  refine ⟨Λg, fun _ => rfl, hgauss_eval, ?_⟩
  rintro ⟨_, C, R, hC, hR, hbd⟩
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set t : ℝ := max (4 * R + 1) (4 * Real.log (C / Real.sqrt Real.pi + 1) + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h1 := hbd (t : ℂ)
  dsimp only at h1
  rw [hgauss_eval (t : ℂ), norm_mul, Complex.norm_real, Complex.norm_exp,
    Real.norm_of_nonneg (le_of_lt hpi_pos), Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt ht_pos)] at h1
  have hre : ((t : ℂ) ^ 2 / 4).re = t ^ 2 / 4 := by
    norm_cast
  rw [hre] at h1
  have hdiv : Real.exp (t ^ 2 / 4 - R * t) ≤ C / Real.sqrt Real.pi := by
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    have h2 : Real.exp (t ^ 2 / 4) ≤ (C / Real.sqrt Real.pi) * Real.exp (R * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi_pos]
      linarith
    exact h2
  have ht_ge1 : 4 * R + 1 ≤ t := le_max_left _ _
  have ht_ge2 : 4 * Real.log (C / Real.sqrt Real.pi + 1) + 1 ≤ t := le_max_right _ _
  have hexp_lb : C / Real.sqrt Real.pi + 1 ≤ Real.exp (t ^ 2 / 4 - R * t) := by
    have harg : Real.log (C / Real.sqrt Real.pi + 1) ≤ t ^ 2 / 4 - R * t := by
      have hquad : t / 4 ≤ t ^ 2 / 4 - R * t := by nlinarith
      linarith
    have hpos_arg : 0 < C / Real.sqrt Real.pi + 1 := by
      have : 0 ≤ C / Real.sqrt Real.pi := div_nonneg hC (le_of_lt hpi_pos)
      linarith
    calc
      C / Real.sqrt Real.pi + 1 = Real.exp (Real.log (C / Real.sqrt Real.pi + 1)) :=
        (Real.exp_log hpos_arg).symm
      _ ≤ Real.exp (t ^ 2 / 4 - R * t) := Real.exp_le_exp.mpr harg
  linarith

end Proofs

end OMA.S_mo_287935

theorem OMA.solution : type_of% @OMA.S_mo_287935.main := by
  open OMA.S_mo_287935 in
  refine ⟨part1, ?_, part3⟩
  refine ⟨fourierBorelEquiv, fun _ _ => rfl, fourierBorel_hasSum, fun F φ => ?_⟩
  exact (borelPairing_summable F φ).of_norm.hasSum
