import OMAStatements.S_oeis_a283680
import Mathlib

open Filter Asymptotics Real OMA.S_oeis_a283680

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283680.main) := by
  rintro ⟨c, hc, h⟩
  have he : 0 < 1 + eta := by
    have h1 := log_two_gt_d9; have h2 := log_two_lt_d9
    have h3 : log (log 2) < 0 := log_neg (by linarith) (by linarith)
    have : (1 + log (log 2)) / log 2 < 2 := (div_lt_iff₀ (by linarith)).2 (by linarith)
    unfold eta; linarith
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := ((isLittleO_log_rpow_rpow_atTop (3 / 2) he).comp_tendsto hlog).def (c := 1 / (6 * c)) (by positivity)
  have hb := h.def (c := 1 / 2) (by norm_num)
  suffices ∀ᶠ n : ℕ in atTop, False by obtain ⟨_, h⟩ := this.exists; exact h
  by_cases hf : (setOf P).Finite
  · filter_upwards [hb, hlog.eventually_gt_atTop 0, (tendsto_log_atTop.comp hlog).eventually_gt_atTop 0,
      eventually_ge_atTop (hf.toFinset.card + 1)] with n hbn hl hl2 hn
    have hz : a n = 0 := by unfold a; exact Nat.nth_of_card_le hf (Nat.le_sub_of_add_le hn)
    have hg : 0 < c * n * log (log n) ^ ((3 : ℝ) / 2) / log n ^ (1 + eta) := by
      have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      positivity
    simp only [Pi.sub_apply, hz, Nat.cast_zero, zero_sub, norm_neg, norm_of_nonneg hg.le] at hbn
    linarith
  · filter_upwards [hb, h1, hlog.eventually_gt_atTop 0, (tendsto_log_atTop.comp hlog).eventually_gt_atTop 0,
      eventually_ge_atTop 2] with n hbn h1n hl hl2 hn
    have hg : 0 < c * n * log (log n) ^ ((3 : ℝ) / 2) / log n ^ (1 + eta) := by positivity
    simp only [Pi.sub_apply, norm_eq_abs, abs_of_pos hg] at hbn
    dsimp only [Function.comp_apply] at h1n hl2
    rw [norm_of_nonneg (rpow_pos_of_pos hl2 _).le, norm_of_nonneg (rpow_pos_of_pos hl _).le] at h1n
    have hle : c * n * log (log n) ^ ((3 : ℝ) / 2) / log n ^ (1 + eta) ≤ n / 6 := by
      rw [div_le_iff₀ (rpow_pos_of_pos hl _)]
      have := mul_le_mul_of_nonneg_left h1n (by positivity : (0 : ℝ) ≤ 6 * c)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      nlinarith
    have ha : (n : ℝ) ≤ (a n : ℝ) + 1 := by
      have : n - 1 ≤ a n := by unfold a; exact (Nat.nth_strictMono hf).id_le _
      exact_mod_cast (by omega)
    have hn' : (2 : ℝ) ≤ n := Nat.cast_le.2 hn
    linarith [(abs_le.1 hbn).2]
