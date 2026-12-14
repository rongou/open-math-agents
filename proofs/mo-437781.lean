import OMAStatements.S_mo_437781
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exponential

open Filter Topology

theorem W7_437781_norm_exp_le {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ‖x‖ ^ n) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  refine h1.norm_le_of_bounded h2 (fun n => ?_)
  rw [norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

theorem W7_437781_pow_sub_pow {A : Type} [NormedRing A] [NormOneClass A] (X Y : A) (M : ℝ)
    (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) (n : ℕ) :
    ‖X ^ (n + 1) - Y ^ (n + 1)‖ ≤ (n + 1) * M ^ n * ‖X - Y‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hX
  induction n with
  | zero => simp
  | succ n ih =>
    have e : X ^ (n + 1 + 1) - Y ^ (n + 1 + 1)
        = X ^ (n + 1) * (X - Y) + (X ^ (n + 1) - Y ^ (n + 1)) * Y := by
      rw [pow_succ X (n + 1), pow_succ Y (n + 1)]; noncomm_ring
    rw [e]
    have hXn : ‖X ^ (n + 1)‖ ≤ M ^ (n + 1) :=
      (norm_pow_le X (n + 1)).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
    have h3 : 0 ≤ ((n : ℝ) + 1) * M ^ n * ‖X - Y‖ :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hM n)) (norm_nonneg _)
    calc ‖X ^ (n + 1) * (X - Y) + (X ^ (n + 1) - Y ^ (n + 1)) * Y‖
        ≤ ‖X ^ (n + 1)‖ * ‖X - Y‖ + ‖X ^ (n + 1) - Y ^ (n + 1)‖ * ‖Y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M ^ (n + 1) * ‖X - Y‖ + (((n : ℝ) + 1) * M ^ n * ‖X - Y‖) * M :=
          add_le_add (mul_le_mul_of_nonneg_right hXn (norm_nonneg _))
            (mul_le_mul ih hY (norm_nonneg _) h3)
      _ = _ := by push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_437781.main := by
  intro A _ _ _ _ a g hg t
  obtain ⟨δ, hδ, C, hC, hg⟩ := hg
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  set K : ℝ := Real.exp (|t| * ‖a‖ + C * t ^ 2) with hK
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (K * C * t ^ 2))
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsmall : |t / ((m + 1 : ℕ) : ℝ)| ≤ δ := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hnpos]
    have : |t| / δ < ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hXY : ‖g (t / ((m + 1 : ℕ) : ℝ)) - NormedSpace.exp ((t / ((m + 1 : ℕ) : ℝ)) • a)‖
      ≤ C * (t / ((m + 1 : ℕ) : ℝ)) ^ 2 := hg _ hsmall
  have hYn : NormedSpace.exp ((t / ((m + 1 : ℕ) : ℝ)) • a) ^ (m + 1)
      = NormedSpace.exp (t • a) := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    field_simp
  have hnormY : ‖NormedSpace.exp ((t / ((m + 1 : ℕ) : ℝ)) • a)‖
      ≤ Real.exp (|t| / ((m + 1 : ℕ) : ℝ) * ‖a‖) := by
    refine (W7_437781_norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  set X := g (t / ((m + 1 : ℕ) : ℝ)) with hX
  set Y := NormedSpace.exp ((t / ((m + 1 : ℕ) : ℝ)) • a) with hY
  set α : ℝ := |t| / ((m + 1 : ℕ) : ℝ) * ‖a‖ with hα
  set β : ℝ := C * (t / ((m + 1 : ℕ) : ℝ)) ^ 2 with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  set M : ℝ := Real.exp α + β with hM
  have hXM : ‖X‖ ≤ M := by
    have := norm_le_norm_add_norm_sub' X Y
    linarith
  have hYM : ‖Y‖ ≤ M := by linarith
  have h1 : 1 ≤ Real.exp α := Real.one_le_exp hα0
  have hM1 : 1 ≤ M := by linarith
  have hMexp : M ≤ Real.exp (α + β) := by
    rw [Real.exp_add]
    have h2 : β + 1 ≤ Real.exp β := Real.add_one_le_exp β
    nlinarith
  have hMn : M ^ (m + 1) ≤ K := by
    calc M ^ (m + 1) ≤ Real.exp (α + β) ^ (m + 1) :=
          pow_le_pow_left₀ (by linarith) hMexp (m + 1)
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (α + β)) := by rw [Real.exp_nat_mul]
      _ ≤ K := by
        rw [hK]; apply Real.exp_le_exp.mpr
        have e1 : ((m + 1 : ℕ) : ℝ) * (α + β)
            = |t| * ‖a‖ + C * t ^ 2 / ((m + 1 : ℕ) : ℝ) := by
          rw [hα, hβ]; field_simp
        rw [e1]
        have : C * t ^ 2 / ((m + 1 : ℕ) : ℝ) ≤ C * t ^ 2 := by
          apply div_le_self (by positivity)
          exact_mod_cast hn1
        linarith
  have key := W7_437781_pow_sub_pow X Y M hXM hYM m
  rw [← hYn]
  have hMm : M ^ m ≤ M ^ (m + 1) := pow_le_pow_right₀ hM1 (Nat.le_succ m)
  calc ‖X ^ (m + 1) - Y ^ (m + 1)‖ ≤ (m + 1) * M ^ m * ‖X - Y‖ := key
    _ ≤ (m + 1) * M ^ (m + 1) * β := by gcongr
    _ = M ^ (m + 1) * (C * t ^ 2) / ((m + 1 : ℕ) : ℝ) := by
        rw [hβ]; field_simp; push_cast; ring
    _ ≤ K * C * t ^ 2 / ((m + 1 : ℕ) : ℝ) := by
        rw [mul_assoc K]
        gcongr
