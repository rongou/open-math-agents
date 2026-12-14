import OMAStatements.S_arxiv_2410_18269
import Mathlib

theorem a2410_tan (γ : ℝ) (hγ : 0 ≤ γ) (t : ℝ) (ht : 0 < t) : 1 + γ * (1 - t) ≤ t ^ (-γ) := by
  rw [Real.rpow_def_of_pos ht]
  have h1 := Real.add_one_le_exp (Real.log t * -γ)
  have h2 := Real.log_le_sub_one_of_pos ht
  nlinarith [mul_le_mul_of_nonneg_left h2 hγ]

theorem a2410_T (γ : ℝ) (hγ : 0 ≤ γ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    y ^ (-γ) * (1 + γ * (1 - x / y)) ≤ x ^ (-γ) := by
  have h := a2410_tan γ hγ (x / y) (div_pos hx hy)
  rw [Real.div_rpow hx.le hy.le] at h
  have hy' : 0 < y ^ (-γ) := Real.rpow_pos_of_pos hy _
  calc y ^ (-γ) * (1 + γ * (1 - x / y)) ≤ y ^ (-γ) * (x ^ (-γ) / y ^ (-γ)) :=
        mul_le_mul_of_nonneg_left h hy'.le
    _ = x ^ (-γ) := by field_simp

theorem a2410_sub1 (y z : ℝ) (hy : 0 < y) : y ^ (z - 1) = y ^ z / y := by
  rw [Real.rpow_sub hy, Real.rpow_one]

theorem a2410_ratio_fix (γ u v : ℝ) :
    OMA.S_arxiv_2410_18269.cFix γ u / OMA.S_arxiv_2410_18269.cFix γ v =
      Real.exp (u ^ (-γ) - v ^ (-γ)) := by
  simp only [OMA.S_arxiv_2410_18269.cFix, ← Real.exp_sub]

theorem a2410_ratio_run (n : ℕ) (α u v : ℝ) :
    OMA.S_arxiv_2410_18269.cRun n α u / OMA.S_arxiv_2410_18269.cRun n α v =
      Real.exp (-((n : ℝ) ^ α) * (u - v)) := by
  simp only [OMA.S_arxiv_2410_18269.cRun, ← Real.exp_sub]
  congr 1; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18269.main := by
  constructor
  · intro γ α hα hαγ
    have hγ : 0 < γ := by linarith
    set r := (γ + 1 - α) / (γ + 1) with hr
    have hr0 : 0 < r := div_pos (by linarith) (by linarith)
    set c := γ ^ (1 / (γ + 1)) / 2 with hc
    have hc0 : 0 < c := by positivity
    have hev := (isLittleO_log_rpow_atTop hr0).bound hc0
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max 2 ⌈X⌉₊, fun n hn u v hv hvu hu => ?_⟩
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
    have hnX : X ≤ n := (Nat.le_ceil X).trans (by exact_mod_cast le_of_max_le_right hn)
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog : 0 < Real.log n := Real.log_pos (by linarith)
    have hL := hX n hnX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog,
      abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at hL
    -- key asymptotic inequality
    have hkey : (n : ℝ) ^ α ≤ γ * (2 * Real.log n / n) ^ (-γ - 1) := by
      have h2L : 2 * Real.log n ≤ γ ^ (1 / (γ + 1)) * (n : ℝ) ^ r := by
        rw [hc] at hL; linarith
      have hpow : (2 * Real.log n) ^ (γ + 1) ≤ γ * (n : ℝ) ^ (γ + 1 - α) := by
        calc (2 * Real.log n) ^ (γ + 1) ≤ (γ ^ (1 / (γ + 1)) * (n : ℝ) ^ r) ^ (γ + 1) :=
              Real.rpow_le_rpow (by positivity) h2L (by linarith)
          _ = γ * (n : ℝ) ^ (γ + 1 - α) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hγ.le,
                ← Real.rpow_mul hn0.le, hr]
              congr 1
              · rw [show 1 / (γ + 1) * (γ + 1) = 1 by field_simp, Real.rpow_one]
              · congr 1; field_simp
      have hpos : 0 < (2 * Real.log n) ^ (γ + 1) := by positivity
      rw [show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg (by positivity),
        Real.div_rpow (by positivity) hn0.le, inv_div, ← mul_div_assoc, le_div_iff₀ hpos]
      calc (n : ℝ) ^ α * (2 * Real.log n) ^ (γ + 1) ≤ (n : ℝ) ^ α * (γ * (n : ℝ) ^ (γ + 1 - α)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = γ * (n : ℝ) ^ (γ + 1) := by
            rw [mul_left_comm, ← Real.rpow_add hn0]; congr 2; ring
    have hu0 : 0 < u := lt_of_lt_of_le hv hvu
    have hT := a2410_T γ hγ.le v u hv hu0
    have hupow : (2 * Real.log n / n) ^ (-γ - 1) ≤ u ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hu0 hu (by linarith)
    have hmain : (n : ℝ) ^ α * (u - v) ≤ v ^ (-γ) - u ^ (-γ) := by
      have e1 : γ * u ^ (-γ - 1) * (u - v) = u ^ (-γ) * (γ * (1 - v / u)) := by
        rw [a2410_sub1 u (-γ) hu0]; field_simp
      have h3 : (n : ℝ) ^ α * (u - v) ≤ γ * u ^ (-γ - 1) * (u - v) :=
        mul_le_mul_of_nonneg_right (hkey.trans (mul_le_mul_of_nonneg_left hupow hγ.le))
          (by linarith)
      nlinarith
    rw [a2410_ratio_fix, a2410_ratio_run]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith), ?_⟩
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn0.le _
    nlinarith
  · intro γ hγ
    refine ⟨γ / 2 ^ (γ + 1), by positivity, fun n hn u v hv hvu hu => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
    have hu0 : 0 < u := lt_of_lt_of_le hv0 hvu
    rw [a2410_ratio_fix, a2410_ratio_run, ← Real.exp_mul]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_, ?_⟩
    · have hT := a2410_T γ hγ.le u v hu0 hv0
      have hvpow : v ^ (-γ - 1) ≤ (2 / n) ^ (-γ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hv (by linarith)
      have h2n : (2 / (n : ℝ)) ^ (-γ - 1) = (n : ℝ) ^ (γ + 1) / 2 ^ (γ + 1) := by
        rw [show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg (by positivity),
          Real.div_rpow (by norm_num) hn0.le, inv_div]
      have e1 : γ * v ^ (-γ - 1) * (u - v) = v ^ (-γ) * (γ * (u / v - 1)) := by
        rw [a2410_sub1 v (-γ) hv0]; field_simp
      have h3 : γ * v ^ (-γ - 1) * (u - v) ≤ γ / 2 ^ (γ + 1) * (n : ℝ) ^ (γ + 1) * (u - v) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        rw [h2n] at hvpow
        calc γ * v ^ (-γ - 1) ≤ γ * ((n : ℝ) ^ (γ + 1) / 2 ^ (γ + 1)) :=
              mul_le_mul_of_nonneg_left hvpow hγ.le
          _ = _ := by ring
      nlinarith
    · rw [Real.exp_le_one_iff]
      have := Real.rpow_le_rpow_of_nonpos hv0 hvu (by linarith : -γ ≤ 0)
      linarith
