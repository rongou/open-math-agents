import OMAStatements.S_arxiv_2603_29048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_29048.main := by
  intro y C b ε hy hC hb hε hrec h0
  have hb0 : 0 < b := by linarith
  set θ := C ^ (-1 / ε) * b ^ (-1 / ε ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have key : ∀ n : ℕ, C * b ^ n * (θ * b ^ (-(n : ℝ) / ε)) ^ (1 + ε)
      = θ * b ^ (-((n : ℝ) + 1) / ε) := by
    intro n
    rw [hθ, ← Real.rpow_natCast b n]
    simp only [Real.rpow_def_of_pos hC, Real.rpow_def_of_pos hb0, ← Real.exp_add]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    conv_lhs => rw [show C = Real.exp (Real.log C) from (Real.exp_log hC).symm]
    rw [← Real.exp_add, ← Real.exp_add, Real.log_exp]
    congr 1
    field_simp
    ring
  have bound : ∀ n : ℕ, y n ≤ θ * b ^ (-(n : ℝ) / ε) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      calc y (n + 1) ≤ C * b ^ n * y n ^ (1 + ε) := hrec n
        _ ≤ C * b ^ n * (θ * b ^ (-(n : ℝ) / ε)) ^ (1 + ε) := by
          gcongr
          exact hy n
        _ = θ * b ^ (-((n : ℝ) + 1) / ε) := key n
        _ = θ * b ^ (-((n + 1 : ℕ) : ℝ) / ε) := by push_cast; ring_nf
  refine ⟨bound, ?_⟩
  have hq0 : 0 < b ^ (-1 / ε) := Real.rpow_pos_of_pos hb0 _
  have hq1 : b ^ (-1 / ε) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hb (div_neg_of_neg_of_pos (by norm_num) hε)
  have hlim : Filter.Tendsto (fun n : ℕ => θ * (b ^ (-1 / ε)) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul θ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hy (fun n => ?_)
  have := bound n
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  rw [show -1 / ε * (n : ℝ) = -(n : ℝ) / ε by ring]
  exact this
