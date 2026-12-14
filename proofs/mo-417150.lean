import OMAStatements.S_mo_417150

open OMA.S_mo_417150

namespace OMA.P_mo_417150

theorem newton (f : ℝ → ℝ) (r : ℝ) (hf : ContDiff ℝ 2 f) (hr : f r = 0)
    (hd : deriv f r ≠ 0) :
    ∃ K > 0, ∃ ρ > 0, ∀ x : ℝ, |x - r| < ρ → |correction f x - r| ≤ K * |x - r| ^ 2 := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at hf
  obtain ⟨hdiff, -, hd1⟩ := contDiff_succ_iff_deriv.mp hf
  obtain ⟨L, t, ht, hL⟩ := (hd1.contDiffAt (x := r)).exists_lipschitzOnWith
  obtain ⟨ρ1, hρ1, hball⟩ := Metric.mem_nhds_iff.mp ht
  set m : ℝ := |deriv f r| / 2 with hm
  have hm0 : 0 < m := by have := abs_pos.mpr hd; positivity
  obtain ⟨ρ2, hρ2, hcont⟩ := Metric.continuousAt_iff.mp (hd1.continuous.continuousAt (x := r)) m hm0
  refine ⟨((L : ℝ) + 1) / m, by positivity, min ρ1 ρ2, lt_min hρ1 hρ2, ?_⟩
  intro x hx
  have hx1 : |x - r| < ρ1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x - r| < ρ2 := lt_of_lt_of_le hx (min_le_right _ _)
  have hfx : m ≤ |deriv f x| := by
    have h := hcont (x := x) (by rw [Real.dist_eq]; exact hx2)
    rw [Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub (deriv f r) (deriv f x)
    rw [abs_sub_comm (deriv f r)] at this
    linarith
  have hfx0 : 0 < |deriv f x| := lt_of_lt_of_le hm0 hfx
  set g : ℝ → ℝ := fun y => f y - deriv f x * y with hg
  have hgd : ∀ y, HasDerivAt g (deriv f y - deriv f x * 1) y := fun y =>
    (hdiff y).hasDerivAt.sub ((hasDerivAt_id y).const_mul (deriv f x))
  have hmvt : ‖g r - g x‖ ≤ ((L : ℝ) * |r - x|) * ‖r - x‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.uIcc x r)
      (fun y _ => (hgd y).differentiableAt) ?_ (convex_uIcc x r) Set.left_mem_uIcc Set.right_mem_uIcc
    intro y hy
    rw [(hgd y).deriv, mul_one, Real.norm_eq_abs]
    have hyr : |y - r| < ρ1 := by
      have := Set.abs_sub_right_of_mem_uIcc hy
      rw [abs_sub_comm] at this
      rw [abs_sub_comm x r] at hx1
      linarith
    have hyt : y ∈ t := hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hyr)
    have hxt : x ∈ t := hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hx1)
    have h := hL.dist_le_mul y hyt x hxt
    rw [Real.dist_eq, Real.dist_eq] at h
    have h2 := Set.abs_sub_left_of_mem_uIcc hy
    have hL0 : (0 : ℝ) ≤ L := L.2
    calc |deriv f y - deriv f x| ≤ L * |y - x| := h
      _ ≤ L * |r - x| := mul_le_mul_of_nonneg_left h2 hL0
  have hgeq : g r - g x = deriv f x * (x - r) - f x := by
    simp only [hg, hr]; ring
  rw [hgeq, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm r x] at hmvt
  have hcorr : correction f x - r = (deriv f x * (x - r) - f x) / deriv f x := by
    have : deriv f x ≠ 0 := abs_pos.mp hfx0
    unfold correction
    field_simp
    ring
  rw [hcorr, abs_div]
  rw [div_le_iff₀ hfx0]
  have hL0 : (0 : ℝ) ≤ L := L.2
  have he : 0 ≤ |x - r| ^ 2 := by positivity
  calc |deriv f x * (x - r) - f x| ≤ L * |x - r| * |x - r| := hmvt
    _ = L * |x - r| ^ 2 := by ring
    _ ≤ ((L + 1) / m * |x - r| ^ 2) * m := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, div_self hm0.ne', mul_one]
      nlinarith
    _ ≤ ((L + 1) / m * |x - r| ^ 2) * |deriv f x| := by
      apply mul_le_mul_of_nonneg_left hfx; positivity

end OMA.P_mo_417150

theorem OMA.solution : type_of% @OMA.S_mo_417150.main := by
  intro f r hf hr hd
  obtain ⟨K, hK, ρ, hρ, hN⟩ := OMA.P_mo_417150.newton f r hf hr hd
  refine ⟨K ^ 7, by positivity, min ρ (1 / (2 * K)), lt_min hρ (by positivity), ?_⟩
  intro x hx
  set e := |x - r| with he
  have hδ1 : e < ρ := lt_of_lt_of_le hx (min_le_left _ _)
  have hδ2 : e < 1 / (2 * K) := lt_of_lt_of_le hx (min_le_right _ _)
  have hKe : K * e ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hδ2
    nlinarith
  have he0 : 0 ≤ e := abs_nonneg _
  -- step lemma
  have step : ∀ y : ℝ, |y - r| ≤ e →
      |correction f y - r| ≤ K * |y - r| ^ 2 ∧ |correction f y - r| ≤ |y - r| / 2 := by
    intro y hy
    have hy0 : 0 ≤ |y - r| := abs_nonneg _
    have h1 := hN y (lt_of_le_of_lt hy hδ1)
    refine ⟨h1, ?_⟩
    have : K * |y - r| ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hy hK.le) hKe
    nlinarith
  obtain ⟨a1, b1⟩ := step x le_rfl
  set y1 := correction f x
  have hy1 : |y1 - r| ≤ e := by linarith
  obtain ⟨a2, b2⟩ := step y1 hy1
  set y2 := correction f y1
  have hy2 : |y2 - r| ≤ e := by linarith [abs_nonneg (y1 - r)]
  obtain ⟨a3, b3⟩ := step y2 hy2
  have hu : update f x = correction f y2 := rfl
  rw [hu]
  refine ⟨?_, by linarith [abs_nonneg (y1 - r), abs_nonneg (y2 - r)]⟩
  have n1 : 0 ≤ |y1 - r| := abs_nonneg _
  have n2 : 0 ≤ |y2 - r| := abs_nonneg _
  have c1 : |y1 - r| ^ 2 ≤ (K * e ^ 2) ^ 2 := pow_le_pow_left₀ n1 a1 2
  have c2 : |y2 - r| ≤ K * (K * e ^ 2) ^ 2 := le_trans a2 (mul_le_mul_of_nonneg_left c1 hK.le)
  have c3 : |y2 - r| ^ 2 ≤ (K * (K * e ^ 2) ^ 2) ^ 2 := pow_le_pow_left₀ n2 c2 2
  calc |correction f y2 - r| ≤ K * |y2 - r| ^ 2 := a3
    _ ≤ K * (K * (K * e ^ 2) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left c3 hK.le
    _ = K ^ 7 * e ^ 8 := by ring
