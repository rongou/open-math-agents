import OMAStatements.S_mo_156595
import Mathlib.Data.Nat.Choose.Cast

open Filter OMA.S_mo_156595 Real in
theorem OMA.solution : type_of% @OMA.S_mo_156595.main := by
  have tb (m t s : ℕ) (hm : 0 < m) (h : TriRep m t s) :
      |(TriCount t s : ℝ) - sqrt (2 * m) ^ 3 / 6| ≤ 12 * (m : ℝ) := by
    rcases h with ⟨hm', hst⟩
    have ht2 : 2 ≤ t := by
      rcases t with _ | _ | t
      · omega
      · simp [show s = 0 by omega] at hm'; omega
      · omega
    have hT2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    have hS0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hST : (s : ℝ) + 1 ≤ t := by exact_mod_cast hst
    have h3 : 6 * (t.choose 3 : ℝ) = t * (t - 1) * (t - 2) := by
      have h : (t.choose 3 : ℝ) * 3 = t.choose 2 * ((t - 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq t 2
      rw [Nat.cast_choose_two, Nat.cast_sub ht2] at h; norm_num at h; linarith
    have hmR : 2 * (m : ℝ) = t * (t - 1) + 2 * s := by
      have h : (m : ℝ) = t.choose 2 + s := by exact_mod_cast hm'
      rw [Nat.cast_choose_two] at h; linarith
    have htc : 6 * (TriCount t s : ℝ) = t * (t - 1) * (t - 2) + 3 * (s * (s - 1)) := by
      have := Nat.cast_choose_two ℝ s; unfold TriCount; push_cast; linarith
    set r := sqrt (2 * m)
    have hr1 : (t : ℝ) - 1 ≤ r := le_sqrt_of_sq_le (by nlinarith)
    have hr2 : r ≤ (t : ℝ) + 1 := (sqrt_le_left (by linarith)).2 (by nlinarith)
    have hlo : ((t : ℝ) - 1) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by linarith) hr1 3
    have hhi : r ^ 3 ≤ ((t : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (sqrt_nonneg _) hr2 3
    have hsp : (0 : ℝ) ≤ s * (s - 1) := by
      have : (0 : ℝ) ≤ s.choose 2 := Nat.cast_nonneg _
      have := Nat.cast_choose_two ℝ s; linarith
    have : (s : ℝ) * (s - 1) ≤ t ^ 2 := by nlinarith
    have : (t : ℝ) ^ 2 ≤ 4 * (m : ℝ) := by nlinarith
    have h6 : |6 * (TriCount t s : ℝ) - r ^ 3| ≤ 72 * (m : ℝ) :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have : (TriCount t s : ℝ) - r ^ 3 / 6 = (6 * (TriCount t s : ℝ) - r ^ 3) / 6 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  refine ⟨tb, fun T S hTS => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((6 / ε) ^ 2)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm0 : 0 < m := le_trans (le_max_right _ _) hm
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_left _ _) hm
  set r := sqrt (2 * m)
  have hr0 : 0 < r := sqrt_pos.2 (by positivity)
  have hsq : r ^ 2 = 2 * m := sq_sqrt (by positivity)
  have hrgt : 6 / ε < r := by
    rw [← sqrt_sq (by positivity : 0 ≤ 6 / ε)]
    exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hb := tb m (T m) (S m) hm0 (hTS m)
  rw [Real.dist_eq, show (TriCount (T m) (S m) : ℝ) / r ^ 3 - 1 / 6 =
    ((TriCount (T m) (S m) : ℝ) - r ^ 3 / 6) / r ^ 3 by field_simp,
    abs_div, abs_of_pos (pow_pos hr0 3)]
  have h1 := div_le_div_of_nonneg_right hb (pow_nonneg hr0.le 3)
  have h2 : 12 * (m : ℝ) / r ^ 3 = 6 / r := by
    rw [show r ^ 3 = 2 * m * r by nlinarith]; field_simp; ring
  have h3 : 6 / r < ε := (div_lt_iff₀ hr0).2 (by have := (div_lt_iff₀ hε).1 hrgt; linarith)
  linarith
