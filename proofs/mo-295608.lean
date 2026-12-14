import OMAStatements.S_mo_295608

open OMA.S_mo_295608
open MeasureTheory Set Filter
open scoped BigOperators NNReal ENNReal

noncomputable section

set_option maxHeartbeats 1200000 in
private theorem hasSum_tuple {a : ℕ → ℝ} {s : ℝ} (ha : HasSum a s)
    (hn : ∀ j, 0 ≤ a j) (n : ℕ) :
    HasSum (fun m : Fin n → ℕ => ∏ i, a (m i)) (s ^ n) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
      rw [pow_succ']
      apply e.hasSum_iff.mp
      have hsum := Summable.mul_of_nonneg (f := a) (g := fun m : Fin n → ℕ =>
        ∏ i, a (m i)) ha.summable ih.summable hn
        (fun m => Finset.prod_nonneg fun i _ => hn (m i))
      have heq : (fun m : Fin (n + 1) → ℕ => ∏ i, a (m i)) ∘ e =
          (fun p : ℕ × (Fin n → ℕ) => a p.1 * ∏ i, a (p.2 i)) := by
        funext p
        change (∏ i, a (Fin.cons (α := fun _ : Fin (n + 1) => ℕ) p.1 p.2 i)) = _
        rw [Fin.prod_univ_succ]
        rfl
      rw [heq]
      exact HasSum.mul ha ih hsum

private theorem exp_moment {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, Real.exp (-(r * t)) * t ^ k =
      (k.factorial : ℝ) / r ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (by positivity) hr
  rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_succ] at h
  simp only [Real.rpow_natCast, div_pow, one_pow] at h
  simpa only [mul_comm, div_eq_mul_inv, one_mul, mul_one, Nat.succ_eq_add_one] using h

private theorem integrable_exp_moment {r : ℝ} (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(r * t)) * t ^ k) (Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  rw [exp_moment hr] at h0
  exact (div_pos (by positivity) (by positivity)).ne' h0

private noncomputable def ratio (t : ℝ) : ℝ := t / (Real.exp t - 1)

private theorem ratio_bounds {t : ℝ} (ht : 0 < t) :
    0 < ratio t ∧ ratio t ≤ 1 := by
  have he := Real.add_one_le_exp t
  have hd : 0 < Real.exp t - 1 := by linarith
  exact ⟨div_pos ht hd, (div_le_one hd).2 (by linarith)⟩

private theorem integrate_positive_series {ι : Type*} [Countable ι]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hm : ∀ i, Measurable (F i))
    (hp : ∀ t ∈ Ioi (0 : ℝ), ∀ i, 0 ≤ F i t)
    (hs : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun i => F i t) (f t))
    (hf : IntegrableOn f (Ioi 0)) :
    HasSum (fun i => ∫ t : ℝ in Ioi 0, F i t) (∫ t : ℝ in Ioi 0, f t) := by
  refine MeasureTheory.hasSum_integral_of_dominated_convergence F
    (fun i => (hm i).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hp t ht i)]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (hs t ht).summable
  · apply hf.congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (hs t ht).tsum_eq.symm
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact hs t ht

private theorem ratio_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => t * Real.exp (-((m : ℝ) + 1) * t)) (ratio t) := by
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := (hasSum_geometric_of_lt_one (Real.exp_nonneg _) hlt).mul_left
    (t * Real.exp (-t))
  have hfun : (fun m : ℕ => t * Real.exp (-((m : ℝ) + 1) * t)) =
      (fun m => (t * Real.exp (-t)) * Real.exp (-t) ^ m) := by
    funext m
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hratio : ratio t = t * Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
    unfold ratio
    have hd : Real.exp t - 1 ≠ 0 := by
      have := Real.add_one_le_exp t
      exact ne_of_gt (by linarith)
    rw [Real.exp_neg]
    field_simp [hd, (Real.exp_pos t).ne']
  rw [hfun, hratio]
  exact hs

private theorem hasSum_barnes {q : ℝ} (hq : 0 < q) (k : ℕ) :
    HasSum (barnesTerm q k)
      (∫ t : ℝ in Ioi 0, Real.exp (-(q * t)) * ratio t ^ k) := by
  let F (m : Fin k → ℕ) (t : ℝ) :=
    Real.exp (-((q + k + ∑ i, (m i : ℝ)) * t)) * t ^ k
  have hEq (m : Fin k → ℕ) :
      (∫ t : ℝ in Ioi 0, F m t) = barnesTerm q k m :=
    exp_moment (by positivity) k
  have hterms : barnesTerm q k = fun m => ∫ t : ℝ in Ioi 0, F m t := by
    funext m
    exact (hEq m).symm
  rw [hterms]
  apply integrate_positive_series
  · intro m
    dsimp [F]
    fun_prop
  · intro t ht m
    have ht' : 0 < t := ht
    dsimp [F]
    positivity
  · intro t ht
    have ht' : 0 < t := ht
    have h := (hasSum_tuple (ratio_series ht') (fun _ => by positivity) k).mul_left
      (Real.exp (-(q * t)))
    have hfun : (fun m => F m t) =
        (fun m => Real.exp (-(q * t)) * ∏ i, (t * Real.exp (-((m i : ℝ) + 1) * t))) := by
      funext m
      simp only [F, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_sum]
      rw [mul_left_comm, ← Real.exp_add, mul_comm (t ^ k)]
      congr 2
      simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    rw [hfun]
    exact h
  · refine (integrable_exp_moment hq 0).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold ratio
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have h := ratio_bounds (show 0 < t from ht)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg h.1.le _))]
      simpa only [pow_zero, mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ h.1.le h.2) (Real.exp_nonneg _)

private theorem difference_eq {q : ℝ} (hq : 0 < q) (j : ℕ) :
    difference q j = ∫ t : ℝ in Ioi 0, Real.exp (-(q * t)) * (1 - ratio t) ^ j := by
  have hm (k : ℕ) :
      IntegrableOn (fun t : ℝ => Real.exp (-(q * t)) * ratio t ^ k) (Ioi 0) := by
    refine (integrable_exp_moment hq 0).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold ratio
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have h := ratio_bounds (show 0 < t from ht)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg h.1.le _))]
      simpa only [pow_zero, mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ h.1.le h.2) (Real.exp_nonneg _)
  unfold difference barnesMoment
  simp_rw [(hasSum_barnes hq _).tsum_eq, ← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t _
    rw [sub_eq_add_neg, add_comm (1 : ℝ) (-ratio t), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [one_pow, mul_one, neg_pow, one_pow]
    ring
  · intro k _
    exact (hm k).const_mul _

private theorem log_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ Real.log ((Real.exp t - 1) / t) ∧ Real.log ((Real.exp t - 1) / t) ≤ t := by
  have he := Real.add_one_le_exp t
  have ha := Real.add_one_le_exp (-t)
  have hb : 0 < (Real.exp t - 1) / t := div_pos (by linarith) ht
  refine ⟨Real.log_nonneg ((le_div_iff₀ ht).2 (by linarith)), (Real.log_le_iff_le_exp hb).2 ?_⟩
  rw [div_le_iff₀ ht]
  rw [Real.exp_neg] at ha
  have hc := (le_div_iff₀ (Real.exp_pos t)).1 (show 1 - t ≤ 1 / Real.exp t by
    rw [one_div]
    linarith)
  nlinarith

private theorem log_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => (1 - ratio t) ^ (m + 1) / ((m : ℝ) + 1))
      (Real.log ((Real.exp t - 1) / t)) := by
  have h := ratio_bounds ht
  have hl : |1 - ratio t| < 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h.2)]; linarith [h.1]
  convert Real.hasSum_pow_div_log_of_abs_lt_one hl using 1
  rw [sub_sub_cancel, ← Real.log_inv]
  congr 1
  simp [ratio, inv_div]

private theorem hasSum_answer {q : ℝ} (hq : 0 < q) (n : ℕ) :
    HasSum (answerTerm n q) (laplacePower n q) := by
  let F (m : Fin n → ℕ) (t : ℝ) :=
    Real.exp (-(q * t)) * (∏ i, ((m i : ℝ) + 1)⁻¹) *
      (1 - ratio t) ^ (∑ i, (m i + 1))
  have hInt : IntegrableOn
      (fun t : ℝ => Real.exp (-(q * t)) * Real.log ((Real.exp t - 1) / t) ^ n)
      (Ioi 0) := by
    refine (integrable_exp_moment hq n).mono' ?_ ?_
    · exact (Real.continuous_exp.measurable.comp (by fun_prop) |>.mul
        ((Real.measurable_log.comp (by fun_prop)).pow_const n)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have h := log_bounds (show 0 < t from ht)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg h.1 _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 _) (Real.exp_nonneg _)
  have hs := integrate_positive_series (F := F) (fun m => by
    dsimp [F, ratio]
    fun_prop) (fun t ht m => by
    have h := sub_nonneg.mpr (ratio_bounds ht).2
    dsimp [F]
    positivity) (fun t ht => by
    have h := sub_nonneg.mpr (ratio_bounds ht).2
    have hs := (hasSum_tuple (log_series ht) (fun _ => by positivity) n).mul_left
      (Real.exp (-(q * t)))
    have hfun : (fun m => F m t) = (fun m => Real.exp (-(q * t)) *
        ∏ i, (1 - ratio t) ^ (m i + 1) / ((m i : ℝ) + 1)) := by
      funext m
      simp only [F, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
    rw [hfun]
    exact hs) hInt
  have hterm : answerTerm n q =
      fun m => (q / n.factorial) * ∫ t : ℝ in Ioi 0, F m t := by
    funext m
    unfold answerTerm
    rw [difference_eq hq, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    dsimp [F]
    ring
  rw [hterm]
  exact hs.mul_left (q / n.factorial)

private theorem hasSum_binomial (b : ℝ) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    HasSum (fun k : ℕ => Ring.choose (b + k - 1) k * z ^ k) (1 / (1 - z) ^ b) := by
  have hm : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Real.dist_eq, abs_of_nonneg hz] using hz'
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero b).hasSum_sub hm
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h

private theorem choose_nonneg (b : ℝ) (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ Ring.choose (b + k - 1) k := by
  simp only [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval]
  apply smul_nonneg (by positivity)
  rw [show b + (k : ℝ) - 1 - k + 1 = b by ring]
  rcases hb.eq_or_lt with he | hp
  · rw [← he, ascPochhammer_eval_zero]
    split <;> norm_num
  · exact (ascPochhammer_pos k b hp).le

private theorem hasSum_lerch {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) :
    HasSum (fun k => Real.Gamma (b + 1) * lerchTerm q b k)
      (∫ t : ℝ in Ioi 0, Real.exp (-(q * t)) * ratio t ^ b) := by
  let F (k : ℕ) (t : ℝ) :=
    Ring.choose (b + k - 1) k * (t ^ b * Real.exp (-((q + b + k) * t)))
  have hterms : (fun k => Real.Gamma (b + 1) * lerchTerm q b k) =
      fun k => ∫ t : ℝ in Ioi 0, F k t := by
    funext k
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := b + 1) (r := q + b + k) (by positivity) (by positivity)
    rw [show b + 1 - 1 = b by ring] at h
    unfold F lerchTerm
    rw [integral_const_mul, h, one_div, Real.inv_rpow (by positivity)]
    ring
  rw [hterms]
  apply integrate_positive_series
  · intro k
    dsimp [F]
    fun_prop
  · intro t ht k
    unfold F
    exact mul_nonneg (choose_nonneg b hb k)
      (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))
  · intro t ht
    have ht' : 0 < t := ht
    let z := Real.exp (-t)
    have hz : 0 < z := Real.exp_pos _
    have hz' : z < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht')
    have h := (hasSum_binomial b hz.le hz').mul_left
      (t ^ b * Real.exp (-((q + b) * t)))
    have hfun : (fun k => F k t) =
        fun k : ℕ => t ^ b * Real.exp (-((q + b) * t)) *
          (Ring.choose (b + k - 1) k * z ^ k) := by
      funext k
      dsimp [F, z]
      rw [← Real.exp_nat_mul]
      rw [show -((q + b + k) * t) = -((q + b) * t) + (k : ℝ) * -t by ring,
        Real.exp_add]
      ring
    have hratio : ratio t = t * z / (1 - z) := by
      unfold ratio z
      rw [Real.exp_neg]
      have hexp := Real.add_one_le_exp t
      have hd : Real.exp t - 1 ≠ 0 := by linarith
      field_simp [(Real.exp_pos t).ne', hd]
    have hval : Real.exp (-(q * t)) * ratio t ^ b =
        t ^ b * Real.exp (-((q + b) * t)) * (1 / (1 - z) ^ b) := by
      rw [hratio, Real.div_rpow (by positivity) (by linarith),
        Real.mul_rpow ht'.le hz.le, one_div, div_eq_mul_inv]
      dsimp only [z]
      rw [← Real.exp_mul,
        show -((q + b) * t) = -(q * t) + -t * b by ring, Real.exp_add]
      ring
    rw [hfun, hval]
    exact h
  · refine (integrable_exp_moment hq 0).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      unfold ratio
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have h := ratio_bounds (show 0 < t from ht)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg h.1.le _))]
      simpa only [pow_zero, mul_one] using
        mul_le_mul_of_nonneg_left (Real.rpow_le_one h.1.le h.2 hb) (Real.exp_nonneg _)

private theorem hasSum_exp_real (z : ℝ) :
    HasSum (fun k : ℕ => z ^ k / k.factorial) (Real.exp z) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z

private theorem hasSum_generator {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hbq : b < q) :
    HasSum (fun n => (-b) ^ n * laplacePower n q) (generator q b) := by
  let g (t : ℝ) := Real.log ((Real.exp t - 1) / t)
  let w (t : ℝ) := Real.exp (-(q * t))
  let F (c : ℝ) (n : ℕ) (t : ℝ) := w t * ((c * g t) ^ n / n.factorial)
  have hsum (c t : ℝ) : HasSum (fun n => F c n t) (w t * Real.exp (c * g t)) :=
    (hasSum_exp_real (c * g t)).mul_left (w t)
  have hmeas (c : ℝ) (n : ℕ) : Measurable (F c n) := by
    have hg : Measurable g := Real.measurable_log.comp (by fun_prop)
    dsimp [F, w]
    fun_prop
  have hbound : IntegrableOn (fun t => w t * Real.exp (b * g t)) (Ioi 0) := by
    refine (integrable_exp_moment (sub_pos.2 hbq) 0).mono' ?_ ?_
    · have hg : Measurable g := Real.measurable_log.comp (by fun_prop)
      apply Measurable.aestronglyMeasurable
      dsimp [w]
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have hg := log_bounds (show 0 < t from ht)
      change ‖Real.exp (-(q * t)) * Real.exp (b * g t)‖ ≤
        Real.exp (-((q - b) * t)) * t ^ (0 : ℕ)
      rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, pow_zero, mul_one]
      apply Real.exp_le_exp.mpr
      have hh : b * g t ≤ b * t := mul_le_mul_of_nonneg_left hg.2 hb
      linarith
  have hi : HasSum (fun n => ∫ t : ℝ in Ioi 0, F (-b) n t)
      (∫ t : ℝ in Ioi 0, w t * Real.exp (-b * g t)) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence (F b)
      (fun n => (hmeas (-b) n).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have h : 0 ≤ g t := (log_bounds (show 0 < t from ht)).1
      have hmul : 0 ≤ b * g t := mul_nonneg hb h
      dsimp only [F, w]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_div,
        abs_of_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity), ← pow_abs, neg_mul,
        abs_neg, abs_of_nonneg hmul]
    · exact Eventually.of_forall fun t => (hsum b t).summable
    · exact hbound.congr (Eventually.of_forall fun t => (hsum b t).tsum_eq.symm)
    · exact Eventually.of_forall fun t => hsum (-b) t
  have hl := hasSum_lerch hq hb
  have hexp : (∫ t : ℝ in Ioi 0, w t * Real.exp (-b * g t)) =
      ∫ t : ℝ in Ioi 0, Real.exp (-(q * t)) * ratio t ^ b := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h := ratio_bounds (show 0 < t from ht)
    change w t * Real.exp (-b * g t) = Real.exp (-(q * t)) * ratio t ^ b
    rw [Real.rpow_def_of_pos h.1]
    have heq : (Real.exp t - 1) / t = (ratio t)⁻¹ := by simp [ratio, inv_div]
    simp only [w, g, heq, Real.log_inv]
    congr 2
    ring
  have ht : (fun n => (-b) ^ n * laplacePower n q) =
      fun n => q * ∫ t : ℝ in Ioi 0, F (-b) n t := by
    funext n
    change (-b) ^ n * (q / n.factorial * ∫ t : ℝ in Ioi 0, w t * g t ^ n) = _
    have hscaled : F (-b) n = fun t =>
        ((-b) ^ n / n.factorial) * (w t * g t ^ n) := by
      funext t
      dsimp only [F]
      rw [mul_pow]
      ring
    rw [hscaled, integral_const_mul]
    ring
  rw [ht, generator, mul_assoc]
  have hm : Summable (lerchTerm q b) :=
    (summable_mul_left_iff (Real.Gamma_pos_of_pos (by positivity : 0 < b + 1)).ne').1 hl.summable
  rw [← hm.tsum_mul_left, hl.tsum_eq, ← hexp]
  exact hi.mul_left q

/-- The convergent transform expansion determines the right Taylor series at zero. -/
private theorem generator_hasPowerSeries {q : ℝ} (hq : 0 < q) :
    HasFPowerSeriesWithinAt (generator q)
      (FormalMultilinearSeries.ofScalars ℝ (fun n => (-1 : ℝ) ^ n * laplacePower n q))
      (Ico 0 q) 0 := by
  let r : ℝ≥0 := ⟨q / 2, by positivity⟩
  have hr : 0 < (r : ℝ) := by
    change 0 < q / 2
    exact half_pos hq
  have hrq : (r : ℝ) < q := by
    change q / 2 < q
    exact half_lt_self hq
  have hz : (0 : ℝ) ∈ Ico 0 q := ⟨le_rfl, hq⟩
  have hsum (b : ℝ) (hb : 0 ≤ b) (hbq : b < q) :
      HasSum (fun n => ((-1 : ℝ) ^ n * laplacePower n q) * b ^ n) (generator q b) := by
    convert hasSum_generator hq hb hbq using 1
    ext n
    rw [show -b = (-1 : ℝ) * b by ring, mul_pow]
    ring
  refine ⟨(r : ℝ≥0∞), ⟨?_, by exact_mod_cast hr, ?_⟩⟩
  · apply FormalMultilinearSeries.le_radius_of_summable_norm
    simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Real.norm_of_nonneg hr.le] using (hsum r hr.le hrq).summable.norm
  · intro b hb _
    rw [insert_eq_of_mem hz, zero_add] at hb
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hsum b hb.1 hb.2

private theorem generator_rightDeriv {q : ℝ} (hq : 0 < q) (n : ℕ) :
    iteratedDerivWithin n (generator q) (Ico 0 q) 0 =
      (-1 : ℝ) ^ n * n.factorial * laplacePower n q := by
  obtain ⟨r, hr⟩ := generator_hasPowerSeries hq
  have hs : UniqueDiffOn ℝ (Ico 0 q) := uniqueDiffOn_Ico 0 q
  have hz : (0 : ℝ) ∈ Ico 0 q := ⟨le_rfl, hq⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    hr.iteratedFDerivWithin_eq_sum_of_completeSpace hs hz]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_295608.main := by
  intro q hq
  refine ⟨fun k => (hasSum_barnes hq k).summable, fun n => hasSum_answer hq n, ?_,
    (generator_hasPowerSeries hq).analyticWithinAt, generator_rightDeriv hq, ?_, ?_⟩
  · intro b hb hbq
    exact ⟨(summable_mul_left_iff
      (Real.Gamma_pos_of_pos (by positivity : 0 < b + 1)).ne').1 (hasSum_lerch hq hb).summable,
      hasSum_generator hq hb hbq⟩
  · rw [generator_rightDeriv hq]
    norm_num [Nat.factorial]
  · rw [generator_rightDeriv hq]
    norm_num [Nat.factorial]

end
