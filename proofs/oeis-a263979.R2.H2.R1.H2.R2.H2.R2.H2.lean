import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2
import Mathlib

/- The peak, log-coordinate, normalizer and monotonicity lemmas are adapted from
   proofs/oeis-a263979.R2.H2.R1.H1.lean on main, licensed under Apache-2.0. -/

namespace A263979ConstantMode

open Finset MeasureTheory

private noncomputable def peakTerm (k : ℕ) : ℝ :=
  (169/16:ℝ)^k / ((k.factorial:ℝ) * ((k+1).factorial:ℝ))

private theorem peakTerm_nonneg (k : ℕ) : 0 ≤ peakTerm k := by unfold peakTerm; positivity

private theorem peakTerm_succ (k : ℕ) :
    peakTerm (k+1) = peakTerm k * ((169/16:ℝ) / ((k+1)*(k+2))) := by
  simp only [peakTerm,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

private theorem peakTerm_tail (k : ℕ) :
    peakTerm (k+8) ≤ peakTerm 8 * (1/4:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+8 = (k+8)+1 by omega, peakTerm_succ, pow_succ, ← mul_assoc (peakTerm 8)]
    apply mul_le_mul ih _ (by positivity) (by positivity [peakTerm_nonneg 8])
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ)]

private theorem peakTerm_sum : (∑' k : ℕ, peakTerm k) < 301/10 := by
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).mul_left (peakTerm 8)
  have htail : Summable (fun k : ℕ => peakTerm (k+8)) :=
    Summable.of_nonneg_of_le (fun k => peakTerm_nonneg _) peakTerm_tail hgeom.summable
  have hsum : Summable peakTerm := (summable_nat_add_iff 8).mp htail
  have ht := htail.tsum_le_tsum peakTerm_tail hgeom.summable
  rw [hgeom.tsum_eq] at ht
  rw [← hsum.sum_add_tsum_nat_add 8]
  apply (add_le_add (le_refl _) ht).trans_lt
  norm_num [peakTerm, Finset.sum_range_succ, Nat.factorial_succ]

/-- The peak estimate is proved for the exact infinite series in R2. -/
theorem radial_peak :
    let b : ℝ := 13/2
    let h := Real.log 2/2
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    (∑' k : ℕ, (b^2/4)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))) / (4*h*D) < 17/5 := by
  dsimp only
  have hexp : 650 < Real.exp (13/2) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 16)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  have hneg := Real.exp_pos (-(13/2))
  have hD : (13/2*Real.cosh (13/2)-Real.sinh (13/2))/(13/2)^3 > 13/2 := by
    rw [gt_iff_lt,lt_div_iff₀ (by norm_num),Real.cosh_eq,Real.sinh_eq]
    linarith only [hexp,hneg]
  have hh : 69/200 < Real.log 2/2 := by linarith [Real.log_two_gt_d9]
  have hlow := mul_lt_mul_of_pos_left hD (by linarith : 0 < 4*(Real.log 2/2))
  rw [div_lt_iff₀ (mul_pos (by linarith) (by linarith))]
  rw [show ((13/2:ℝ)^2/4) = 169/16 by norm_num]
  calc
    _ < (301/10:ℝ) := peakTerm_sum
    _ < (17/5:ℝ)*(4*(Real.log 2/2)*(13/2)) := by linarith only [hh]
    _ < _ := mul_lt_mul_of_pos_left hlow (by norm_num)

end A263979ConstantMode

namespace A263979LogRadial

/-- Log coordinates measured from the geometric mean of the annulus radii. -/
theorem log_left (Y : ℝ) (hY : 0 < Y) :
    Real.log (Y/(Real.sqrt 2*Y)) = -(Real.log 2/2) := by
  have hX : 0 < Real.sqrt 2*Y := by positivity
  rw [Real.log_div hY.ne' hX.ne', Real.log_mul (by positivity) hY.ne', Real.log_sqrt (by norm_num)]
  ring

theorem log_right (Y : ℝ) (hY : 0 < Y) :
    Real.log ((2*Y)/(Real.sqrt 2*Y)) = Real.log 2/2 := by
  have hX : 0 < Real.sqrt 2*Y := by positivity
  rw [Real.log_div (by positivity) hX.ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hY.ne',
    Real.log_mul (by positivity) hY.ne', Real.log_sqrt (by norm_num)]
  ring

theorem log_monotone (Y : ℝ) (hY : 0 < Y) :
    StrictMonoOn (fun t : ℝ => Real.log (t/(Real.sqrt 2*Y))) (Set.Ioi 0) := by
  intro a ha c _ hac
  have hX : 0 < Real.sqrt 2*Y := by positivity
  exact Real.log_lt_log (div_pos ha hX) (div_lt_div_of_pos_right hac hX)

end A263979LogRadial

namespace A263979RadialNormalizer

open MeasureTheory

/-- The integral of the radial series reduces to this expansion of the
normalizing factor from its hyperbolic form. -/
theorem hasSum_normalizer (b : ℝ) (hb : b ≠ 0) :
    HasSum (fun n : ℕ => 2 * ((n : ℝ) + 1) * b ^ (2*n) / ((2*n+3).factorial : ℝ))
      ((b * Real.cosh b - Real.sinh b) / b^3) := by
  let a (n : ℕ) : ℝ := b * (b ^ (2*n) / ((2*n).factorial : ℝ)) -
    b ^ (2*n+1) / ((2*n+1).factorial : ℝ)
  have hs : HasSum a (b * Real.cosh b - Real.sinh b) :=
    ((Real.hasSum_cosh b).mul_left b).sub (Real.hasSum_sinh b)
  have ha : a 0 = 0 := by norm_num [a]
  have hshift : HasSum (fun n : ℕ => a (n+1)) (b * Real.cosh b - Real.sinh b) := by
    simpa [ha] using (hasSum_nat_add_iff' 1).2 hs
  have hterm (n : ℕ) : a (n+1) / b^3 =
      2 * ((n : ℝ) + 1) * b ^ (2*n) / ((2*n+3).factorial : ℝ) := by
    have hf : ((2*n+3).factorial : ℝ) = ((2:ℝ)*n+3) * ((2*n+2).factorial : ℝ) := by
      rw [show 2*n+3 = (2*n+2)+1 by omega, Nat.factorial_succ]
      push_cast
      ring
    dsimp only [a]
    rw [show 2*(n+1) = 2*n+2 by omega, show 2*n+2+1 = 2*n+3 by omega, hf]
    rw [show 2*n+3 = (2*n+2)+1 by omega, pow_succ b (2*n+2), pow_add b (2*n) 2]
    have hfactorial : ((2*n+2).factorial : ℝ) ≠ 0 := by positivity
    have hlinear : (2:ℝ)*n+3 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [← hterm]
  exact hshift.div_const _

theorem normalizer_pos (b : ℝ) (hb : b ≠ 0) :
    0 < (b * Real.cosh b - Real.sinh b) / b^3 := by
  have hh := hasSum_normalizer b hb
  have h := hh.summable.sum_le_tsum {0} (fun n _ => by
    rw [pow_mul b 2 n]
    positivity)
  rw [hh.tsum_eq] at h
  norm_num at h
  linarith

end A263979RadialNormalizer

namespace A263979RadialShape

/-- The radial cross section with signed squared disk radius r, before normalization. -/
noncomputable def disk (b r : ℝ) : ℝ :=
  r * ∑' k : ℕ, ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))

noncomputable def profile (b x : ℝ) : ℝ := disk b (1-x^2)

private theorem coeff_summable (b r : ℝ) (hr : 0 ≤ r) :
    Summable (fun k : ℕ => ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _
    (Real.summable_pow_div_factorial ((b^2/4)*r))
  intro n
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h : 1 ≤ ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  exact le_mul_of_one_le_right (by positivity) h

theorem disk_monotone (b : ℝ) : MonotoneOn (disk b) (Set.Ici 0) := by
  intro r hr s hs hrs
  change 0 ≤ r at hr
  change 0 ≤ s at hs
  unfold disk
  apply mul_le_mul hrs _ (tsum_nonneg fun k => by positivity) hs
  apply (coeff_summable b r hr).tsum_le_tsum _ (coeff_summable b s hs)
  intro k
  gcongr

private theorem sq_rad_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ 1-x^2 := by
  nlinarith only [mul_nonneg (show 0 ≤ 1+x by linarith [hx.1]) (sub_nonneg.mpr hx.2)]

theorem profile_nonneg (b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ profile b x := by
  have hr := sq_rad_nonneg hx
  unfold profile disk
  exact mul_nonneg hr (tsum_nonneg fun k => by positivity)

theorem profile_increasing (b : ℝ) : MonotoneOn (profile b) (Set.Icc (-1:ℝ) 0) := by
  intro x hx y hy hxy
  apply disk_monotone b (sq_rad_nonneg ⟨hx.1, by linarith [hx.2]⟩)
    (sq_rad_nonneg ⟨hy.1, by linarith [hy.2]⟩)
  have hs : 0 ≤ -(x+y) := by linarith [hx.2,hy.2]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hs]

theorem profile_decreasing (b : ℝ) : AntitoneOn (profile b) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  apply disk_monotone b (sq_rad_nonneg ⟨by linarith [hy.1],hy.2⟩)
    (sq_rad_nonneg ⟨by linarith [hx.1],hx.2⟩)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.1 hy.1)]

end A263979RadialShape

namespace A263979ConstantMode

open Set MeasureTheory

private noncomputable def halfWidth : ℝ := Real.log 2 / 2
private noncomputable def tilt : ℝ := 13 / 2
private noncomputable def normalizer : ℝ := (tilt * Real.cosh tilt - Real.sinh tilt) / tilt^3
private noncomputable def center (Y : ℝ) : ℝ := Real.sqrt 2 * Y
private noncomputable def logRadius (Y t : ℝ) : ℝ := Real.log (t / center Y)

private noncomputable def scaledProfile (u : ℝ) : ℝ :=
  A263979RadialShape.profile tilt (u / halfWidth) / (4 * halfWidth * normalizer)

/-- The normalized signed profile, evaluated at the logarithmic norm. -/
noncomputable def radialWeight (Y t : ℝ) : ℝ := scaledProfile (logRadius Y t)

private noncomputable def abelWeight (Y t : ℝ) : ℝ := radialWeight Y t / t
private theorem halfWidth_pos : 0 < halfWidth := by
  unfold halfWidth
  have h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  positivity

private theorem tilt_ne_zero : tilt ≠ 0 := by norm_num [tilt]

private theorem normalizingFactor_pos : 0 < 4 * halfWidth * normalizer :=
  mul_pos (mul_pos (by norm_num) halfWidth_pos)
    (A263979RadialNormalizer.normalizer_pos tilt tilt_ne_zero)

private theorem scaledProfile_nonneg {u : ℝ} (hu : u ∈ Icc (-halfWidth) halfWidth) :
    0 ≤ scaledProfile u := by
  unfold scaledProfile
  refine div_nonneg (A263979RadialShape.profile_nonneg tilt ⟨?_, ?_⟩) normalizingFactor_pos.le
  · exact (le_div_iff₀ halfWidth_pos).2 (by simpa using hu.1)
  · exact (div_le_iff₀ halfWidth_pos).2 (by simpa using hu.2)

private theorem scaledProfile_rising : MonotoneOn scaledProfile (Icc (-halfWidth) 0) := by
  intro u hu v hv huv
  unfold scaledProfile
  apply div_le_div_of_nonneg_right _ normalizingFactor_pos.le
  apply A263979RadialShape.profile_increasing tilt
    ⟨(le_div_iff₀ halfWidth_pos).2 (by simpa using hu.1), div_nonpos_of_nonpos_of_nonneg hu.2 halfWidth_pos.le⟩
    ⟨(le_div_iff₀ halfWidth_pos).2 (by simpa using hv.1), div_nonpos_of_nonpos_of_nonneg hv.2 halfWidth_pos.le⟩
  exact div_le_div_of_nonneg_right huv halfWidth_pos.le

private theorem scaledProfile_falling : AntitoneOn scaledProfile (Icc 0 halfWidth) := by
  intro u hu v hv huv
  unfold scaledProfile
  apply div_le_div_of_nonneg_right _ normalizingFactor_pos.le
  apply A263979RadialShape.profile_decreasing tilt
    ⟨div_nonneg hu.1 halfWidth_pos.le, (div_le_iff₀ halfWidth_pos).2 (by simpa using hu.2)⟩
    ⟨div_nonneg hv.1 halfWidth_pos.le, (div_le_iff₀ halfWidth_pos).2 (by simpa using hv.2)⟩
  exact div_le_div_of_nonneg_right huv halfWidth_pos.le

private theorem scaledProfile_peak : scaledProfile 0 < 17 / 5 := by
  simpa [scaledProfile, A263979RadialShape.profile, A263979RadialShape.disk, normalizer,
    halfWidth, tilt] using radial_peak

private theorem logRadius_mem {Y t : ℝ} (hY : 0 < Y) (ht : t ∈ Icc Y (2*Y)) :
    logRadius Y t ∈ Icc (-halfWidth) halfWidth := by
  have htpos : 0 < t := hY.trans_le ht.1
  have mono : StrictMonoOn (logRadius Y) (Ioi 0) := A263979LogRadial.log_monotone Y hY
  have left : logRadius Y Y = -halfWidth := A263979LogRadial.log_left Y hY
  have right : logRadius Y (2*Y) = halfWidth := A263979LogRadial.log_right Y hY
  constructor
  · rw [← left]
    exact mono.monotoneOn hY htpos ht.1
  · rw [← right]
    exact mono.monotoneOn htpos (by linarith : 0 < 2*Y) ht.2

end A263979ConstantMode

namespace A263979Kernel

open MeasureTheory Set intervalIntegral

private noncomputable def moment (n : ℕ) : ℝ := ∫ x in (-1:ℝ)..1, (1-x^2)^n

/-- Integrate the derivative of x times the next power of the profile. -/
private theorem moment_rec (n : ℕ) :
    (2*(n:ℝ)+3)*moment (n+1) = (2*n+2)*moment n := by
  let g (x : ℝ) := x * (1-x^2)^(n+1)
  let v (x : ℝ) := (2*(n:ℝ)+3)*(1-x^2)^(n+1) - (2*n+2)*(1-x^2)^n
  have hv (x : ℝ) : HasDerivAt g (v x) x := by
    have h := (hasDerivAt_id x).mul (((hasDerivAt_const x (1:ℝ)).sub
      ((hasDerivAt_id x).pow 2)).pow (n+1))
    convert h using 1 <;> try rfl
    dsimp only [v, id_eq, Pi.sub_apply, Pi.pow_apply] at *
    simp only [pow_succ (1-x^2) n, Nat.cast_succ, Nat.succ_sub_one]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1:ℝ)) (b := 1) (fun x _ => hv x)
    (show IntervalIntegrable v volume (-1) 1 from
      (by dsimp [v]; fun_prop : Continuous v).intervalIntegrable ..)
  dsimp [v,g] at h
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simpa [moment, sub_eq_zero] using h

private theorem moment_val (n : ℕ) :
    moment n = 2 * 4^n * (n.factorial:ℝ)^2 / ((2*n+1).factorial:ℝ) := by
  induction n with
  | zero => norm_num [moment]
  | succ n ih =>
    have h := moment_rec n
    rw [ih] at h
    rw [show 2*(n+1)+1 = ((2*n+1)+1)+1 by omega, Nat.factorial_succ ((2*n+1)+1),
      Nat.factorial_succ (2*n+1), Nat.factorial_succ n, pow_succ (4:ℝ)]
    push_cast
    have hf : ((2*n+1).factorial:ℝ) ≠ 0 := by positivity
    field_simp at h ⊢
    linear_combination (2*(n:ℝ)+2)*h

open MeasureTheory Set intervalIntegral A263979RadialShape A263979RadialNormalizer

noncomputable def diskCoeff (b : ℝ) (n : ℕ) : ℝ :=
  (b^2/4)^n / ((n.factorial:ℝ) * ((n+1).factorial:ℝ))

theorem diskCoeff_nonneg (b : ℝ) (n : ℕ) : 0 ≤ diskCoeff b n := by unfold diskCoeff; positivity

theorem term_mass (b : ℝ) (n : ℕ) :
    (∫ x in (-1:ℝ)..1, diskCoeff b n * (1-x^2)^(n+1)) =
    4 * (2*((n:ℝ)+1)*b^(2*n) / ((2*n+3).factorial:ℝ)) := by
  rw [intervalIntegral.integral_const_mul]
  change diskCoeff b n * moment (n+1) = _
  rw [moment_val, show 2*(n+1)+1 = 2*n+3 by omega]
  unfold diskCoeff
  rw [div_pow, pow_succ (4:ℝ), pow_mul b 2 n, Nat.factorial_succ n]
  push_cast
  field_simp

/-- Integrating the series term by term recovers the hyperbolic normalizer. -/
theorem profile_mass (b : ℝ) (hb : b ≠ 0) :
    (∫ x in (-1:ℝ)..1, profile b x) = 4 * ((b*Real.cosh b-Real.sinh b)/b^3) := by
  let F (n : ℕ) (x : ℝ) := diskCoeff b n * (1-x^2)^(n+1)
  have hbound : Summable (diskCoeff b) := by unfold diskCoeff; simpa using coeff_summable b 1 (by norm_num)
  have hs : HasSum (fun n => ∫ x in (-1:ℝ)..1, F n x) (∫ x in (-1:ℝ)..1, profile b x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => diskCoeff b n)
    · intro n
      exact (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable
    · intro n
      filter_upwards with x hx
      rw [uIoc_of_le (by norm_num)] at hx
      have hr := sq_rad_nonneg (Set.Ioc_subset_Icc_self hx)
      have hu : 1-x^2 ≤ 1 := by nlinarith [sq_nonneg x]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (diskCoeff_nonneg b n) (pow_nonneg hr _))]
      exact mul_le_of_le_one_right (diskCoeff_nonneg b n) (pow_le_one₀ hr hu)
    · exact ae_of_all _ fun _ _ => hbound
    · exact intervalIntegrable_const
    · filter_upwards with x hx
      rw [uIoc_of_le (by norm_num)] at hx
      let r := 1-x^2
      have h := ((coeff_summable b r (sq_rad_nonneg (Set.Ioc_subset_Icc_self hx))).hasSum).mul_left r
      apply h.congr_fun
      intro n
      dsimp [F,diskCoeff,r]
      rw [mul_pow, pow_succ]
      ring
  have ht := (hasSum_normalizer b hb).mul_left 4
  exact hs.unique (ht.congr_fun fun n => (term_mass b n))

open Set MeasureTheory A263979RadialShape A263979ConstantMode

theorem disk_smooth (b : ℝ) : ContDiff ℝ 1 (disk b) := by
  let p := FormalMultilinearSeries.ofScalars ℝ (diskCoeff b)
  have hr : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    simp only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
      abs_of_nonneg (diskCoeff_nonneg b _)]
    convert coeff_summable b r r.coe_nonneg using 2 with n
    unfold diskCoeff
    rw [mul_pow]
    ring
  have ha (x : ℝ) : AnalyticAt ℝ p.sum x :=
    (p.hasFPowerSeriesOnBall (by simp [hr])).analyticAt_of_mem (by simp [hr])
  have he : disk b = fun x : ℝ => x * p.sum x := by
    funext x
    unfold disk
    congr 1
    change _ = FormalMultilinearSeries.ofScalarsSum (diskCoeff b) x
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    apply tsum_congr
    intro n
    simp only [diskCoeff, smul_eq_mul, mul_pow]
    ring
  rw [he]
  exact contDiff_id.mul (contDiff_iff_contDiffAt.mpr fun x => (ha x).contDiffAt)

theorem profile_smooth (b : ℝ) : ContDiff ℝ 1 (profile b) :=
  (disk_smooth b).comp (by fun_prop : ContDiff ℝ 1 (fun x : ℝ => 1-x^2))

theorem radius_smooth {Y t : ℝ} (hY : 0 < Y) (ht : 0 < t) :
    ContDiffAt ℝ 1 (logRadius Y) t := by
  have hc : 0 < A263979ConstantMode.center Y := by unfold A263979ConstantMode.center; positivity
  unfold logRadius
  fun_prop (disch := positivity)

theorem weight_smooth {Y t : ℝ} (hY : 0 < Y) (ht : 0 < t) :
    ContDiffAt ℝ 1 (radialWeight Y) t :=
  (((profile_smooth tilt).contDiffAt.comp t ((radius_smooth hY ht).div_const halfWidth)).div_const _)

theorem abel_smooth {Y t : ℝ} (hY : 0 < Y) (ht : 0 < t) :
    ContDiffAt ℝ 1 (abelWeight Y) t :=
  (weight_smooth hY ht).div contDiffAt_id ht.ne'

theorem logRadius_deriv {Y t : ℝ} (hY : 0 < Y) (ht : 0 < t) :
    HasDerivAt (logRadius Y) (1/t) t := by
  have hc : 0 < A263979ConstantMode.center Y := by unfold A263979ConstantMode.center; positivity
  have hd := ((hasDerivAt_id t).div_const (A263979ConstantMode.center Y)).log (div_pos ht hc).ne'
  convert hd using 1 <;> try rfl
  simp only [id_eq]
  field_simp

theorem abel_mass {Y : ℝ} (hY : 0 < Y) :
    (∫ t in Y..2*Y, abelWeight Y t) = 1 := by
  let x (t : ℝ) := logRadius Y t / halfWidth
  have hab : Y ≤ 2*Y := by linarith
  have hp {t : ℝ} (ht : t ∈ uIcc Y (2*Y)) : 0 < t :=
    hY.trans_le ((uIcc_of_le hab ▸ ht : t ∈ Icc Y (2*Y)).1)
  have hder (t : ℝ) (ht : t ∈ uIcc Y (2*Y)) : HasDerivAt x ((1/t)/halfWidth) t :=
    (logRadius_deriv hY (hp ht)).div_const _
  have he := intervalIntegral.integral_comp_mul_deriv hder
    (by fun_prop (disch := intro t ht; exact (hp ht).ne')) (profile_smooth tilt).continuous
  have hl : x Y = -1 := by
    change Real.log (Y/(Real.sqrt 2*Y)) / halfWidth = -1
    rw [A263979LogRadial.log_left Y hY]
    change -halfWidth / halfWidth = -1
    field_simp [halfWidth_pos.ne']
  have hu : x (2*Y) = 1 := by
    change Real.log ((2*Y)/(Real.sqrt 2*Y)) / halfWidth = 1
    rw [A263979LogRadial.log_right Y hY]
    exact div_self halfWidth_pos.ne'
  rw [hl, hu, profile_mass tilt tilt_ne_zero] at he
  change _ = 4 * normalizer at he
  have hh := halfWidth_pos.ne'
  have hD := (A263979RadialNormalizer.normalizer_pos tilt tilt_ne_zero).ne'
  change normalizer ≠ 0 at hD
  calc
    _ = ∫ t in Y..2*Y, ((profile tilt ∘ x) t * (1/t/halfWidth)) / (4*normalizer) := by
      apply intervalIntegral.integral_congr
      intro t _
      change profile tilt (x t) / (4*halfWidth*normalizer) / t = _
      dsimp only [Function.comp_apply]
      ring
    _ = _ := by rw [intervalIntegral.integral_div, he]; field_simp
open MeasureTheory Set A263979ConstantMode A263979RadialShape

private theorem abs_deriv_integral {g : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ g x) (hc : ContinuousOn (deriv g) (Icc a b))
    (hu : MonotoneOn g (Icc a c)) (hv : AntitoneOn g (Icc c b)) :
    (∫ x in a..b, |deriv g x|) = 2*g c-g a-g b := by
  have hcl := hc.mono (Icc_subset_Icc_right hcb)
  have hcr := hc.mono (Icc_subset_Icc_left hac)
  have hl : (∫ x in a..c, |deriv g x|) = g c-g a := by
    calc
      _ = ∫ x in a..c, deriv g x := by
        apply intervalIntegral.integral_congr_Ioo_of_le hac
        intro x hx
        apply abs_of_nonneg
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
        exact hu.derivWithin_nonneg
      _ = _ := intervalIntegral.integral_deriv_eq_sub
        (fun x hx => hd x (Icc_subset_Icc_right hcb (uIcc_of_le hac ▸ hx)))
        (hcl.intervalIntegrable_of_Icc hac)
  have hr : (∫ x in c..b, |deriv g x|) = -(g b-g c) := by
    calc
      _ = ∫ x in c..b, -(deriv g x) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hcb
        intro x hx
        apply abs_of_nonpos
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
        exact hv.derivWithin_nonpos
      _ = _ := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
          (fun x hx => hd x (Icc_subset_Icc_left hac (uIcc_of_le hcb ▸ hx)))
          (hcr.intervalIntegrable_of_Icc hcb)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcl.abs.intervalIntegrable_of_Icc hac) (hcr.abs.intervalIntegrable_of_Icc hcb), hl, hr]
  ring

private theorem kernel_properties {Y : ℝ} (hY : 0 < Y) :
    let f := abelWeight Y
    (∀ t ∈ Icc Y (2*Y), DifferentiableAt ℝ f t) ∧
    IntegrableOn (deriv f) (Icc Y (2*Y)) ∧
    f Y = 0 ∧ f (2*Y) = 0 ∧
    (∀ t ∈ Icc Y (2*Y), 0 ≤ f t) ∧
    IntegrableOn (fun t => -(t * deriv f t)) (Ioc Y (2*Y)) ∧
    IntegrableOn (fun t => t * |deriv f t|) (Ioc Y (2*Y)) ∧
    (∫ t in Ioc Y (2*Y), -(t * deriv f t)) = 1 ∧
    (∫ t in Ioc Y (2*Y), t * |deriv f t|) ≤ 20 := by
  let R := radialWeight Y
  let f := abelWeight Y
  let c := A263979ConstantMode.center Y
  have hab : Y ≤ 2*Y := by linarith
  have hsub : Icc Y (2*Y) ⊆ Ioi 0 := fun _ ht => hY.trans_le ht.1
  have hRs : ContDiffOn ℝ 1 R (Ioi 0) := fun _ ht => (weight_smooth hY ht).contDiffWithinAt
  have hfs : ContDiffOn ℝ 1 f (Ioi 0) := fun _ ht => (abel_smooth hY ht).contDiffWithinAt
  have hRc := (hRs.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub
  have hfc := (hfs.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub
  have hfd (t : ℝ) (ht : t ∈ Icc Y (2*Y)) : DifferentiableAt ℝ f t :=
    (abel_smooth hY (hsub ht)).differentiableAt (by norm_num)
  have hRd (t : ℝ) (ht : t ∈ Icc Y (2*Y)) : DifferentiableAt ℝ R t :=
    (weight_smooth hY (hsub ht)).differentiableAt (by norm_num)
  have hzeroL : R Y = 0 := by
    change scaledProfile (Real.log (Y/(Real.sqrt 2*Y))) = 0
    rw [A263979LogRadial.log_left Y hY]
    change scaledProfile (-halfWidth) = 0
    simp [scaledProfile, profile, disk, halfWidth_pos.ne']
  have hzeroR : R (2*Y) = 0 := by
    change scaledProfile (Real.log ((2*Y)/(Real.sqrt 2*Y))) = 0
    rw [A263979LogRadial.log_right Y hY]
    change scaledProfile halfWidth = 0
    simp [scaledProfile, profile, disk, halfWidth_pos.ne']
  have hpos (t : ℝ) (ht : t ∈ Icc Y (2*Y)) : 0 ≤ f t :=
    div_nonneg (scaledProfile_nonneg (logRadius_mem hY ht)) (hsub ht).le
  have hcont := (hfs.continuousOn.mono hsub)
  have hprod : ContinuousOn (fun t => t * deriv f t) (Icc Y (2*Y)) := continuousOn_id.mul hfc
  have hvar : ContinuousOn (fun t => t * |deriv f t|) (Icc Y (2*Y)) := continuousOn_id.mul hfc.abs
  have hdiff (t : ℝ) (ht : t ∈ Icc Y (2*Y)) : f t + t * deriv f t = deriv R t := by
    have hev : (fun x : ℝ => x*f x) =ᶠ[nhds t] R := by
      filter_upwards [isOpen_Ioi.mem_nhds (hsub ht)] with x hx
      change x * (R x / x) = R x
      field_simp [(show 0 < x from hx).ne']
    have hh := ((hasDerivAt_id t).mul (hfd t ht).hasDerivAt).congr_of_eventuallyEq hev.symm
    simpa using hh.deriv.symm
  have hintR := intervalIntegral.integral_deriv_eq_sub
    (fun x hx => hRd x (uIcc_of_le hab ▸ hx)) (hRc.intervalIntegrable_of_Icc hab)
  rw [hzeroL,hzeroR,sub_self] at hintR
  have hmass : (∫ t in Y..2*Y, f t) = 1 := abel_mass hY
  have hac : Y ≤ c := by
    have hs : 1 ≤ Real.sqrt 2 := by norm_num
    change Y ≤ Real.sqrt 2 * Y
    nlinarith [mul_le_mul_of_nonneg_right hs hY.le]
  have hcb : c ≤ 2*Y := by
    apply mul_le_mul_of_nonneg_right _ hY.le
    norm_num
  have hc0 : 0 < c := hY.trans_le hac
  have hcLog : logRadius Y c = 0 := by
    change Real.log (c/c) = 0
    simp [hc0.ne']
  have hmono : MonotoneOn (logRadius Y) (Ioi 0) := (A263979LogRadial.log_monotone Y hY).monotoneOn
  have hup : MonotoneOn R (Icc Y c) := by
    intro x hx y hy hxy
    have hm {t : ℝ} (ht : t ∈ Icc Y c) : logRadius Y t ∈ Icc (-halfWidth) 0 := by
      refine ⟨(logRadius_mem hY (Icc_subset_Icc_right hcb ht)).1, ?_⟩
      rw [← hcLog]
      exact hmono (hY.trans_le ht.1) hc0 ht.2
    exact scaledProfile_rising (hm hx) (hm hy) (hmono (hY.trans_le hx.1) (hY.trans_le hy.1) hxy)
  have hdown : AntitoneOn R (Icc c (2*Y)) := by
    intro x hx y hy hxy
    have hm {t : ℝ} (ht : t ∈ Icc c (2*Y)) : logRadius Y t ∈ Icc 0 halfWidth := by
      refine ⟨?_, (logRadius_mem hY (Icc_subset_Icc_left hac ht)).2⟩
      rw [← hcLog]
      exact hmono hc0 (hc0.trans_le ht.1) ht.1
    exact scaledProfile_falling (hm hx) (hm hy) (hmono (hc0.trans_le hx.1) (hc0.trans_le hy.1) hxy)
  have htv := abs_deriv_integral hac hcb hRd hRc hup hdown
  rw [hzeroL,hzeroR] at htv
  have hpeak : R c ≤ 17/5 := by
    change scaledProfile (logRadius Y c) ≤ 17/5
    rw [hcLog]
    exact scaledProfile_peak.le
  refine ⟨hfd,hfc.integrableOn_Icc,by change R Y / Y = 0; simp [hzeroL],
    by change R (2*Y)/(2*Y) = 0; simp [hzeroR],hpos,
    hprod.neg.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    hvar.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_,?_⟩
  · rw [← intervalIntegral.integral_of_le hab]
    calc
      _ = ∫ t in Y..2*Y, f t - deriv R t := by
        apply intervalIntegral.integral_congr
        intro t ht
        linarith only [hdiff t (uIcc_of_le hab ▸ ht)]
      _ = _ := by rw [intervalIntegral.integral_sub (hcont.intervalIntegrable_of_Icc hab)
                          (hRc.intervalIntegrable_of_Icc hab), hmass, hintR, sub_zero]
  · rw [← intervalIntegral.integral_of_le hab]
    calc
      _ ≤ ∫ t in Y..2*Y, |deriv R t| + f t := by
        apply intervalIntegral.integral_mono_on hab (hvar.intervalIntegrable_of_Icc hab)
          ((hRc.abs.add hcont).intervalIntegrable_of_Icc hab)
        intro t ht
        change t * |deriv f t| ≤ |deriv R t| + f t
        rw [show t * |deriv f t| = |t * deriv f t| by
            simp only [abs_mul, abs_of_pos (a := t) (hsub ht : 0 < t)],
          show t*deriv f t = deriv R t-f t by
          linarith only [hdiff t ht]]
        simpa [abs_of_nonneg (hpos t ht)] using abs_sub (deriv R t) (f t)
      _ ≤ _ := by
        rw [intervalIntegral.integral_add (hRc.abs.intervalIntegrable_of_Icc hab)
          (hcont.intervalIntegrable_of_Icc hab), hmass, htv]
        linarith

end A263979Kernel

theorem OMA.solution : OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H2_R2.H2 := by
  intro Y hY
  exact A263979Kernel.kernel_properties (show 0 < Y by linarith)
