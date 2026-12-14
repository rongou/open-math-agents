import OMAStatements.S_mo_464399
import Mathlib

-- Problem: mo-464399
-- Upstream: https://mathoverflow.net/questions/464399
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_464399

open Set MeasureTheory Real Metric InnerProductSpace
open OMA.S_mo_464399
open scoped ENNReal

noncomputable def t : ℝ := 1 / 100

noncomputable def p (z : ℂ) : ℂ :=
  (↑(t ^ 12) : ℂ) * z + (↑(t ^ 6) : ℂ) * z ^ 2 +
    (↑(t ^ 2) : ℂ) * z ^ 3 + z ^ 4

noncomputable def h (z : ℂ) : ℝ := (p z).re

lemma h_zero : h 0 = 0 := by simp [h, p]

lemma h_cont : Continuous h := by unfold h p; fun_prop

lemma h_harm (z : ℂ) : HarmonicAt h z := by
  have ha : AnalyticAt ℂ p z := by unfold p; fun_prop
  exact ha.harmonicAt_re

lemma h_formula (z : ℂ) :
    h z = t^12 * z.re + t^6 * (z^2).re + t^2 * (z^3).re + (z^4).re := by
  unfold h p
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma h_radial (r θ : ℝ) :
    h (circleMap 0 r θ) =
      t^12 * r * cos θ + t^6 * r^2 * cos (2*θ) +
      t^2 * r^3 * cos (3*θ) + r^4 * cos (4*θ) := by
  rw [h_formula]
  simp only [circleMap_zero_pow, circleMap_zero_re, Nat.cast_ofNat]
  ring

lemma cos_choice (θ : ℝ) :
    1/20 ≤ cos θ ∨ 1/20 ≤ cos (2*θ) ∨
      1/20 ≤ cos (3*θ) ∨ 1/20 ≤ cos (4*θ) := by
  have h4 : cos (4*θ) = 8*(cos θ)^4 - 8*(cos θ)^2 + 1 := by
    rw [show 4*θ = 2*(2*θ) by ring, cos_two_mul, cos_two_mul]
    ring
  by_cases h1 : 1/10 ≤ cos θ
  · left; linarith
  right
  by_cases h2 : cos θ ≤ -3/4
  · left
    rw [cos_two_mul]
    nlinarith [mul_nonneg (show 0 ≤ -3/4 - cos θ by linarith)
      (show 0 ≤ -3/4 - cos θ by linarith)]
  right
  by_cases h3 : cos θ ≤ -1/10
  · left
    rw [cos_three_mul]
    have hh : 3/4 ≤ 3 - 4*(cos θ)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ cos θ + 3/4 by linarith)
        (show 0 ≤ 3/4 - cos θ by linarith)]
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ -cos θ by linarith)
    nlinarith
  · right
    rw [h4]
    nlinarith [mul_nonneg (show 0 ≤ cos θ + 1/10 by linarith)
      (show 0 ≤ 1/10 - cos θ by linarith), sq_nonneg ((cos θ)^2)]

lemma h_peak (θ : ℝ) :
    ∃ r : ℝ, t^9 ≤ r ∧ r < 1 ∧ t^20 ≤ h (circleMap 0 r θ) := by
  have b1 := neg_one_le_cos θ
  have b2 := neg_one_le_cos (2*θ)
  have b3 := neg_one_le_cos (3*θ)
  have b4 := neg_one_le_cos (4*θ)
  rcases cos_choice θ with h1 | h2 | h3 | h4
  · refine ⟨t^7, by norm_num [t], by norm_num [t], ?_⟩
    rw [h_radial]
    norm_num [t] at *
    linarith
  · refine ⟨t^5, by norm_num [t], by norm_num [t], ?_⟩
    rw [h_radial]
    norm_num [t] at *
    linarith
  · refine ⟨t^3, by norm_num [t], by norm_num [t], ?_⟩
    rw [h_radial]
    norm_num [t] at *
    linarith
  · refine ⟨t, by norm_num [t], by norm_num [t], ?_⟩
    rw [h_radial]
    norm_num [t] at *
    linarith

lemma h_bound (z : ℂ) (R : ℝ) (hR : ‖z‖ ≤ R) :
    |h z| ≤ t^12 * R + t^6 * R^2 + t^2 * R^3 + R^4 := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans hR
  have b (k : ℕ) : |(z^k).re| ≤ R^k := calc
    |(z^k).re| ≤ ‖z^k‖ := Complex.abs_re_le_norm _
    _ = ‖z‖^k := norm_pow _ _
    _ ≤ R^k := pow_le_pow_left₀ (norm_nonneg _) hR _
  have b1 : |z.re| ≤ R := by simpa using b 1
  rw [h_formula]
  calc
    _ ≤ |t^12 * z.re + t^6 * (z^2).re + t^2 * (z^3).re| + |(z^4).re| := abs_add_le .. 
    _ ≤ (|t^12 * z.re + t^6 * (z^2).re| + |t^2 * (z^3).re|) + |(z^4).re| := by gcongr; exact abs_add_le ..
    _ ≤ (|t^12 * z.re| + |t^6 * (z^2).re| + |t^2 * (z^3).re|) + |(z^4).re| := by gcongr; exact abs_add_le ..
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg (show 0 ≤ t^12 by norm_num [t]),
        abs_of_nonneg (show 0 ≤ t^6 by norm_num [t]), abs_of_nonneg (show 0 ≤ t^2 by norm_num [t])]
      gcongr
      · exact b 2
      · exact b 3
      · exact b 4

lemma h_small (z : ℂ) (hz : ‖z‖ ≤ t^9) : h z < t^20 / 2 := by
  have H := h_bound z _ hz
  have H' := le_abs_self (h z)
  norm_num [t] at *
  linarith

lemma h_large_bound (z : ℂ) (hz : ‖z‖ ≤ 1) : |h z| ≤ 2 := by
  have H := h_bound z _ hz
  norm_num [t] at *
  linarith


noncomputable def eps : ℝ := t^32

noncomputable def delta : ℝ := exp (-6 / eps)

noncomputable def F (z : ℂ) : ℝ :=
  max 0 (5 + h z + eps * log (max delta ‖z‖))

noncomputable def lev : ℝ := 5 + t^20 / 2

lemma eps_pos : 0 < eps := by norm_num [eps, t]

lemma delta_pos : 0 < delta := exp_pos _

lemma delta_lt_one : delta < 1 := by
  unfold delta
  rw [exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) eps_pos

lemma eps_log_delta : eps * log delta = -6 := by
  unfold delta
  rw [log_exp]
  field_simp [eps_pos.ne']

lemma lev_pos : 0 < lev := by norm_num [lev, t]

lemma F_nonneg (z : ℂ) : 0 ≤ F z := le_max_left _ _

lemma F_zero : F 0 = 0 := by
  unfold F
  rw [norm_zero, max_eq_left delta_pos.le, eps_log_delta, h_zero]
  norm_num

lemma F_cont : Continuous F := by
  have H : Continuous (fun z : ℂ => log (max delta ‖z‖)) := by
    have hc : Continuous (fun w : ℂ => max delta ‖w‖) := continuous_const.max continuous_norm
    exact Continuous.log (f := fun w : ℂ => max delta ‖w‖) hc
      (fun w => ne_of_gt (delta_pos.trans_le (le_max_left delta ‖w‖)))
  unfold F
  exact continuous_const.max ((continuous_const.add h_cont).add (continuous_const.mul H))

lemma h_add_const_harm (a : ℝ) (z : ℂ) : HarmonicAt (fun w => a + h w) z := by
  have ha : AnalyticAt ℂ (fun w => (a : ℂ) + p w) z := by unfold p; fun_prop
  have hb := ha.harmonicAt_re
  convert hb using 1
  ext w
  simp [h]

lemma log_branch_harm {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (fun w : ℂ => 5 + h w + eps * log ‖w‖) z := by
  have ha : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  have hl := (ha.harmonicAt_log_norm hz).const_smul (c := eps)
  exact (h_add_const_harm 5 z).add hl

lemma mean_lower {g : ℂ → ℝ} {z : ℂ} {r : ℝ}
    (hg : HarmonicOnNhd g (closedBall z |r|))
    (hgz : F z = g z) (hgf : ∀ w ∈ sphere z |r|, g w ≤ F w) :
    F z ≤ circleAverage F z r := by
  rw [hgz, ← hg.circleAverage_eq]
  exact circleAverage_mono (hg.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
    F_cont.continuousOn.circleIntegrable' hgf

lemma F_subharm : ContinuousSubharmonic F := by
  refine ⟨F_cont, ?_⟩
  intro z
  by_cases hz : F z = 0
  · refine ⟨1, by norm_num, fun r _ _ => ?_⟩
    rw [hz]
    exact circleAverage_nonneg_of_nonneg (fun w _ => F_nonneg w)
  have z_ne : z ≠ 0 := fun hh => hz (hh ▸ F_zero)
  refine ⟨‖z‖, norm_pos_iff.mpr z_ne, fun r hr hrz => ?_⟩
  have hval : F z = 5 + h z + eps * log (max delta ‖z‖) := by
    unfold F at hz ⊢
    rcases le_total (5 + h z + eps * log (max delta ‖z‖)) 0 with hle | hle
    · exact (hz (max_eq_left hle)).elim
    · exact max_eq_right hle
  by_cases hzd : ‖z‖ ≤ delta
  · apply mean_lower (g := fun w => -1 + h w)
    · intro w _
      exact h_add_const_harm (-1) w
    · rw [hval, max_eq_left hzd, eps_log_delta]
      ring
    · intro w _
      have hl := log_le_log delta_pos (le_max_left delta ‖w‖)
      have hm := mul_le_mul_of_nonneg_left hl eps_pos.le
      rw [eps_log_delta] at hm
      exact le_trans (by linarith) (le_max_right 0 _)
  · apply mean_lower (g := fun w : ℂ => 5 + h w + eps * log ‖w‖)
    · intro w hw
      apply log_branch_harm
      intro hw0
      subst w
      rw [mem_closedBall, dist_zero_left, abs_of_pos hr] at hw
      exact (not_le_of_gt hrz) hw
    · rw [hval, max_eq_right (le_of_not_ge hzd)]
    · intro w hw
      have hwpos : 0 < ‖w‖ := by
        apply norm_pos_iff.mpr
        intro hw0
        subst w
        rw [mem_sphere, dist_zero_left, abs_of_pos hr] at hw
        linarith
      have hl := log_le_log hwpos (le_max_right delta ‖w‖)
      have hm := mul_le_mul_of_nonneg_left hl eps_pos.le
      exact le_trans (by linarith) (le_max_right 0 _)

lemma log_term_nonpos {z : ℂ} (hz : ‖z‖ ≤ 1) :
    eps * log (max delta ‖z‖) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos eps_pos.le
    (log_nonpos (delta_pos.le.trans (le_max_left _ _)) (max_le delta_lt_one.le hz))

lemma log_term_lower {z : ℂ} (hz : t^9 ≤ ‖z‖) :
    -(t^20 / 4) ≤ eps * log (max delta ‖z‖) := by
  have ht : 0 < t^9 := by norm_num [t]
  have hl : -(t^9)⁻¹ ≤ log (max delta ‖z‖) :=
    (neg_inv_le_log ht.le).trans (log_le_log ht (hz.trans (le_max_right _ _)))
  have hm := mul_le_mul_of_nonneg_left hl eps_pos.le
  refine le_trans ?_ hm
  norm_num [eps, t]

lemma F_small {z : ℂ} (hz : ‖z‖ ≤ t^9) : F z < lev := by
  have hs := h_small z hz
  have hlog := log_term_nonpos (hz.trans (by norm_num [t]))
  unfold F
  apply max_lt lev_pos
  unfold lev
  linarith

lemma F_positive {z : ℂ} (hz : t^9 ≤ ‖z‖) (hz' : ‖z‖ ≤ 1) : 0 < F z := by
  have hh := (abs_le.mp (h_large_bound z hz')).1
  have hl := log_term_lower hz
  have ht : t^20 / 4 < 1 := by norm_num [t]
  exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)

lemma F_peak (θ : ℝ) : ∃ r ∈ Ioo (0 : ℝ) 1, lev ≤ radial F θ r := by
  obtain ⟨r, hr, hr1, hh⟩ := h_peak θ
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num [t]) hr
  refine ⟨r, ⟨hr0, hr1⟩, ?_⟩
  have hz : t^9 ≤ ‖circleMap 0 r θ‖ := by
    rw [norm_circleMap_zero, abs_of_pos hr0]; exact hr
  have hl := log_term_lower hz
  have ht : 0 ≤ t^20 := by norm_num [t]
  change lev ≤ F (circleMap 0 r θ)
  exact le_trans (by unfold lev; linarith) (le_max_right 0 _)

lemma F_boundary_average : circleAverage F 0 1 = 5 := by
  have eq : EqOn F (fun z => 5 + h z) (sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro z hz
    rw [mem_sphere, dist_zero_right, abs_one] at hz
    have hh := (abs_le.mp (h_large_bound z hz.le)).1
    unfold F
    rw [hz, max_eq_right delta_lt_one.le, log_one, mul_zero, add_zero, max_eq_right (by linarith)]
  have ha : HarmonicOnNhd (fun z => 5 + h z) (closedBall (0 : ℂ) |(1 : ℝ)|) :=
    fun z _ => h_add_const_harm 5 z
  rw [circleAverage_congr_sphere eq, ha.circleAverage_eq, h_zero, add_zero]


lemma F_has_one (θ : ℝ) : HasUpcrossings (radial F θ) lev 1 := by
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := F_peak θ
  have hz : radial F θ 0 = 0 := by simp [radial, circleMap_zero, F_zero]
  let u : ℕ → ℝ := fun i => if i = 0 then 0 else r
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    simp only [mem_Iio] at hi hj
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    simpa [u, hi0, hj1] using hr0
  · intro i hi
    by_cases hi0 : i = 0
    · simp [u, hi0]
    · simp [u, hi0, hr0.le, hr1]
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa [u] using And.intro hz hr

lemma F_at_most_one (θ : ℝ) (n : ℕ)
    (hn : HasUpcrossings (radial F θ) lev n) : n ≤ 1 := by
  by_contra hnot
  obtain ⟨u, hu, hu_mem, hcross⟩ := hn
  have h1 := (hcross 0 (by omega)).2
  have h2 := (hcross 1 (by omega)).1
  norm_num at h1 h2
  have u1 := hu_mem 1 (by omega)
  have u2 := hu_mem 2 (by omega)
  have h12 : u 1 < u 2 := hu (by simp; omega) (by simp; omega) (by decide)
  have hcut : t^9 < u 1 := by
    by_contra hh
    have hs : ‖circleMap 0 (u 1) θ‖ ≤ t^9 := by
      rw [norm_circleMap_zero, abs_of_nonneg u1.1]
      exact le_of_not_gt hh
    exact (not_le_of_gt (F_small hs)) h1
  have hcut2 : t^9 ≤ ‖circleMap 0 (u 2) θ‖ := by
    rw [norm_circleMap_zero, abs_of_nonneg u2.1]
    exact (hcut.trans h12).le
  have hr2 : ‖circleMap 0 (u 2) θ‖ ≤ 1 := by
    rw [norm_circleMap_zero, abs_of_nonneg u2.1]
    exact u2.2.le
  have hp := F_positive hcut2 hr2
  exact hp.ne' h2

lemma F_count (θ : ℝ) : OMA.S_mo_464399.count (radial F θ) lev = 1 := by
  unfold OMA.S_mo_464399.count
  apply le_antisymm
  · apply iSup_le
    intro n
    apply iSup_le
    intro hn
    exact_mod_cast F_at_most_one θ n hn
  · exact le_iSup_of_le 1 (le_iSup_of_le (F_has_one θ) (by norm_num))

lemma var_lower (g : ℝ → ℝ) (level : ℝ) (hl : 0 < level) (n : ℕ)
    (hn : HasUpcrossings g level n) :
    ENNReal.ofReal level * (n : ℝ≥0∞) ≤ eVariationOn g (Icc 0 1) := by
  by_cases hn0 : n = 0
  · simp [hn0]
  obtain ⟨u, hu, hu_mem, hcross⟩ := hn
  let a (i : ℕ) : ℝ≥0∞ := edist (g (u (i+1))) (g (u i))
  have hmon : MonotoneOn u (Iic (2*n-1)) := by
    apply hu.monotoneOn.mono
    intro i hi
    simp only [mem_Iic, mem_Iio] at hi ⊢
    omega
  have hmem : ∀ i ≤ 2*n-1, u i ∈ Icc 0 1 := by
    intro i hi
    have hm := hu_mem i (by omega)
    exact ⟨hm.1, hm.2.le⟩
  have hsum : (∑ i ∈ Finset.range (2*n-1), a i) ≤ eVariationOn g (Icc 0 1) :=
    eVariationOn.sum_le_of_monotoneOn_Iic hmon hmem
  have hsub : (Finset.range n).image (fun i => 2*i) ⊆ Finset.range (2*n-1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_range] at hi ⊢
    omega
  have hind (i : ℕ) (hi : i ∈ Finset.range n) :
      ENNReal.ofReal level ≤ a (2*i) := by
    obtain ⟨heq, hle⟩ := hcross i (Finset.mem_range.mp hi)
    unfold a
    rw [heq, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (hl.le.trans hle)]
    exact ENNReal.ofReal_le_ofReal hle
  calc
    ENNReal.ofReal level * (n : ℝ≥0∞) = ∑ i ∈ Finset.range n, ENNReal.ofReal level := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ Finset.range n, a (2*i) := Finset.sum_le_sum hind
    _ = ∑ j ∈ (Finset.range n).image (fun i => 2*i), a j := by
      rw [Finset.sum_image]
      intro i hi j hj hij
      change 2*i = 2*j at hij
      omega
    _ ≤ ∑ j ∈ Finset.range (2*n-1), a j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := hsum

lemma count_var (g : ℝ → ℝ) (level : ℝ) (hl : 0 < level) :
    ENNReal.ofReal level * OMA.S_mo_464399.count g level ≤ eVariationOn g (Icc 0 1) := by
  simp only [OMA.S_mo_464399.count, ENNReal.mul_iSup, iSup_le_iff]
  exact var_lower g level hl

lemma angular_mass : angularMeasure univ = ENNReal.ofReal (2 * π) := by
  simp [angularMeasure, Measure.restrict_apply, Real.volume_Ioc]

end OMA.Aux_mo_464399

theorem OMA.solution : type_of% @OMA.S_mo_464399.main := by
  open OMA.S_mo_464399 OMA.Aux_mo_464399 Set MeasureTheory Real in
  constructor
  · refine ⟨F, lev, F_subharm, F_nonneg, lev_pos, F_count, ?_⟩
    simp only [F_boundary_average, F_count, lintegral_const, one_mul, angular_mass]
    rw [← ENNReal.ofReal_mul lev_pos.le]
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos lev_pos two_pi_pos)).2
    unfold lev
    have ht : 0 < t^20 / 2 := by norm_num [t]
    nlinarith [mul_pos ht two_pi_pos]
  · intro f level hl
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (fun θ => count_var (radial f θ) level hl)
