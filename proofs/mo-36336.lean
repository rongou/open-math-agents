import OMAStatements.S_mo_36336
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of the sharpness of the exponential Mahler-measure bound in unit rank `r = 1`:
1. For `u > 1` and `s ∈ {1, -1}`, all four choices `v ∈ {u, -u, u⁻¹, -u⁻¹}` satisfy
   `|log |v|| = log u` and `max 1 |v| * max 1 |vbar| = u = exp (log u)`.
2. For `c < 1` and `C > 0`, pick `t : ℕ` with `t ≥ 1` and `t > exp (log C / (1 - c))`.
   Then `u = (t + √(t² + 4)) / 2` satisfies `u² - t u - 1 = 0`, `ubar = -u⁻¹`, `u > t`, and
   `C * exp (c * log u) < exp (log u) = quadMahler u ubar`.
-/

open OMA.S_mo_36336

theorem OMA.solution : type_of% @OMA.S_mo_36336.main := by
  refine ⟨?_, ?_⟩
  · intro u s hu hs v vbar hv
    have hu_pos : 0 < u := by linarith
    have hu_inv_lt : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
    have hu_inv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
    have habs_s : |s| = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    have hlog_pos : 0 < Real.log u := Real.log_pos hu
    have h1 : ∀ (a b : ℝ), |a| = u → |b| = u⁻¹ →
        |Real.log (|a|)| = Real.log u ∧ quadMahler a b = Real.exp (|Real.log (|a|)|) := by
      intro a b ha hb
      have hlog : |Real.log (|a|)| = Real.log u := by
        rw [ha, abs_of_pos hlog_pos]
      refine ⟨hlog, ?_⟩
      rw [hlog, Real.exp_log hu_pos, quadMahler, ha, hb,
        max_eq_right (le_of_lt hu), max_eq_left (le_of_lt hu_inv_lt), mul_one]
    have h2 : ∀ (a b : ℝ), |a| = u⁻¹ → |b| = u →
        |Real.log (|a|)| = Real.log u ∧ quadMahler a b = Real.exp (|Real.log (|a|)|) := by
      intro a b ha hb
      have hlog : |Real.log (|a|)| = Real.log u := by
        rw [ha, Real.log_inv, abs_neg, abs_of_pos hlog_pos]
      refine ⟨hlog, ?_⟩
      rw [hlog, Real.exp_log hu_pos, quadMahler, ha, hb,
        max_eq_left (le_of_lt hu_inv_lt), max_eq_right (le_of_lt hu), one_mul]
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 _ _ (abs_of_pos hu_pos) (by rw [abs_mul, habs_s, one_mul, abs_of_pos hu_inv_pos])
    · exact h1 _ _ (by rw [abs_neg, abs_of_pos hu_pos])
        (by rw [abs_neg, abs_mul, habs_s, one_mul, abs_of_pos hu_inv_pos])
    · exact h2 _ _ (abs_of_pos hu_inv_pos) (by rw [abs_mul, habs_s, one_mul, abs_of_pos hu_pos])
    · exact h2 _ _ (by rw [abs_neg, abs_of_pos hu_inv_pos])
        (by rw [abs_neg, abs_mul, habs_s, one_mul, abs_of_pos hu_pos])
  · intro c C hc hC
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (Real.exp (Real.log C / (1 - c))))
    let t : ℕ := max n 1
    have ht1 : 1 ≤ t := le_max_right n 1
    have ht_gt : Real.exp (Real.log C / (1 - c)) < (t : ℝ) := by
      have h1 : (n : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (le_max_left n 1)
      have h2 : Real.exp (Real.log C / (1 - c)) ≤ max 1 (Real.exp (Real.log C / (1 - c))) :=
        le_max_right _ _
      linarith
    refine ⟨t, ht1, ?_⟩
    dsimp only
    let sq : ℝ := Real.sqrt ((t : ℝ) ^ 2 + 4)
    let u : ℝ := ((t : ℝ) + sq) / 2
    let ubar : ℝ := ((t : ℝ) - sq) / 2
    have hsq_sq : sq ^ 2 = (t : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hsq_gt_t : (t : ℝ) < sq := by
      have h1 : (t : ℝ) ^ 2 < (t : ℝ) ^ 2 + 4 := by linarith
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg (t : ℝ)) h1
      rwa [Real.sqrt_sq (Nat.cast_nonneg t)] at h2
    have hu_gt_t : (t : ℝ) < u := by
      dsimp only [u]
      linarith
    have hu_gt_1 : 1 < u := by
      have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
      linarith
    have hu_pos : 0 < u := by linarith
    have hu_eq : u ^ 2 - (t : ℝ) * u - 1 = 0 := by
      dsimp only [u]
      nlinarith [hsq_sq]
    have hubar_eq : ubar = -u⁻¹ := by
      have hprod : u * ubar = -1 := by
        dsimp only [u, ubar]
        nlinarith [hsq_sq]
      have hne : u ≠ 0 := ne_of_gt hu_pos
      field_simp [hne]
      linarith
    have hmahler : quadMahler u ubar = Real.exp (Real.log u) := by
      rw [Real.exp_log hu_pos, quadMahler, hubar_eq, abs_neg, abs_of_pos hu_pos,
        abs_of_pos (inv_pos.mpr hu_pos), max_eq_right (le_of_lt hu_gt_1),
        max_eq_left (le_of_lt (inv_lt_one_of_one_lt₀ hu_gt_1)), mul_one]
    have hstrict : C * Real.exp (c * Real.log u) < quadMahler u ubar := by
      rw [hmahler]
      have h1c : 0 < 1 - c := by linarith
      have hu_exp : Real.exp (Real.log C / (1 - c)) < u := ht_gt.trans hu_gt_t
      have hlog_gt : Real.log C / (1 - c) < Real.log u := by
        have h := Real.log_lt_log (Real.exp_pos _) hu_exp
        rwa [Real.log_exp] at h
      have hmul : Real.log C < Real.log u * (1 - c) := (div_lt_iff₀ h1c).mp hlog_gt
      have hadd : Real.log C + c * Real.log u < Real.log u := by linarith
      have hexp := Real.exp_lt_exp.mpr hadd
      rwa [Real.exp_add, Real.exp_log hC] at hexp
    exact ⟨hu_eq, hubar_eq, hu_gt_1, hmahler, hstrict⟩
