import OMAStatements.S_mo_279706

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace CircleMatching

noncomputable section

local instance proofCirclePeriod : Fact ((0 : ℝ) < 1) := circlePeriod

local instance proofCircleProbability : IsProbabilityMeasure (volume : Measure Circle) :=
  circleProbability

def nearest {b : ℕ} (hb : 0 < b) (x : Circle) (ω : Fin b → Circle) : ℝ :=
  Finset.univ.inf' ⟨⟨0,hb⟩, Finset.mem_univ _⟩ fun j => dist (ω j) x

theorem nearest_le {b : ℕ} (hb : 0 < b) (x : Circle) (ω : Fin b → Circle) (j : Fin b) :
    nearest hb x ω ≤ dist (ω j) x := Finset.inf'_le _ (Finset.mem_univ _)

theorem exists_nearest {b : ℕ} (hb : 0 < b) (x : Circle) (ω : Fin b → Circle) :
    ∃ j, dist (ω j) x = nearest hb x ω := by
  obtain ⟨j, _, h⟩ := Finset.exists_mem_eq_inf' ⟨⟨0,hb⟩, Finset.mem_univ _⟩
    (fun j : Fin b => dist (ω j) x)
  exact ⟨j,h.symm⟩

theorem continuous_nearest {b : ℕ} (hb : 0 < b) (x : Circle) : Continuous (nearest hb x) := by
  exact Continuous.finset_inf'_apply _ fun j _ => (continuous_apply j).dist continuous_const

theorem circle_bound (x y : Circle) : dist x y ≤ (1:ℝ)/2 := by
  rw [dist_eq_norm]
  simpa using AddCircle.norm_le_half_period (x:=x-y) (1:ℝ) one_ne_zero

theorem nearest_nonneg {b : ℕ} (hb : 0 < b) (x : Circle) (ω : Fin b → Circle) :
    0 ≤ nearest hb x ω := by
  obtain ⟨j,h⟩ := exists_nearest hb x ω
  rw [← h]
  exact dist_nonneg

theorem nearest_bound {b : ℕ} (hb : 0 < b) (x : Circle) (ω : Fin b → Circle) :
    nearest hb x ω ≤ (1:ℝ)/2 := (nearest_le hb x ω ⟨0,hb⟩).trans (circle_bound _ _)

theorem nearest_gt_iff {b : ℕ} (hb : 0 < b) (x : Circle) (ω : Fin b → Circle) (s : ℝ) :
    s < nearest hb x ω ↔ ∀ j, s < dist (ω j) x := by
  constructor
  · intro h j
    exact h.trans_le (nearest_le hb x ω j)
  · intro h
    obtain ⟨j,hj⟩ := exists_nearest hb x ω
    exact hj ▸ h j

theorem tail {b : ℕ} (hb : 0 < b) (x : Circle) {s : ℝ} (hs : 0 ≤ s) (hhalf : s ≤ 1/2) :
    (samples b).real {ω | s < nearest hb x ω} = (1-2*s)^b := by
  have boxes : {ω | s < nearest hb x ω} =
      Set.pi Set.univ (fun _ : Fin b => (closedBall x s)ᶜ) := by
    ext ω
    simp [nearest_gt_iff hb x ω, mem_closedBall, not_le]
  have comp : (volume : Measure Circle) (closedBall x s)ᶜ = ENNReal.ofReal (1-2*s) := by
    rw [measure_compl measurableSet_closedBall (measure_ne_top _ _), measure_univ,
      AddCircle.volume_closedBall, min_eq_right (by linarith : 2*s ≤ 1)]
    simpa using (ENNReal.ofReal_sub (1:ℝ) (q:=2*s) (by positivity : 0 ≤ 2*s)).symm
  rw [boxes, Measure.real_def, samples, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [comp, ← ENNReal.ofReal_pow, (by linarith : 0 ≤ 1-2*s)]


end

end CircleMatching

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace CircleMatching

noncomputable section

def shortage {r b : ℕ} (hb : 0 < b) (red : Fin r → Circle) (s : ℝ) :
    Set (Fin b → Circle) := ⋃ i, {ω | s < nearest hb (red i) ω}

theorem shortage_measurable {r b : ℕ} (hb : 0 < b) (red : Fin r → Circle) (s : ℝ) :
    MeasurableSet (shortage hb red s) :=
  MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (continuous_nearest hb (red i)).measurable

theorem shortage_probability {r b : ℕ} (hb : 0 < b) (red : Fin r → Circle)
    {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ 1/2) :
    (samples b).real (shortage hb red s) ≤ (r : ℝ)*(1-2*s)^b := by
  rw [Measure.real_def]
  calc
    ((samples b) (shortage hb red s)).toReal ≤
        (∑ i : Fin r, (samples b) {ω | s < nearest hb (red i) ω}).toReal := by
      apply ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => measure_ne_top _ _)
      unfold shortage
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := samples b) fun i : Fin r => {ω | s < nearest hb (red i) ω})
    _ = (r : ℝ)*(1-2*s)^b := by
      rw [ENNReal.toReal_sum]
      · change (∑ i : Fin r, (samples b).real {ω | s < nearest hb (red i) ω}) = _
        simp [tail hb _ hs hh]
      · exact fun _ _ => measure_ne_top _ _

theorem realizable_nearest {r b : ℕ} (hb : 0 < b) (red : Fin r → Circle)
    (ω : Fin b → Circle) (s : ℝ)
    (sep : ∀ i j, i ≠ j → 2*s < dist (red i) (red j))
    (good : ω ∉ shortage hb red s) :
    ∃ g : Fin r → Fin b, Function.Injective g ∧
      ∀ i, dist (ω (g i)) (red i) = nearest hb (red i) ω := by
  classical
  choose g hg using fun i => exists_nearest hb (red i) ω
  have hs (i : Fin r) : nearest hb (red i) ω ≤ s :=
    le_of_not_gt fun hi => good (Set.mem_iUnion_of_mem i hi)
  refine ⟨g, ?_, hg⟩
  intro i j h
  by_contra hij
  have bound := dist_triangle (red i) (ω (g j)) (red j)
  rw [← h, dist_comm (red i) (ω (g i)), hg i, h, hg j] at bound
  linarith [sep i j hij, hs i, hs j]

theorem optimal_nearest {r b : ℕ} (hb : 0 < b) (red : Fin r → Circle)
    (ω : Fin b → Circle) (s : ℝ)
    (sep : ∀ i j, i ≠ j → 2*s < dist (red i) (red j))
    (good : ω ∉ shortage hb red s) (f : Fin r → Fin b) (opt : IsOptimal red ω f) :
    ∀ i, dist (ω (f i)) (red i) = nearest hb (red i) ω := by
  classical
  obtain ⟨g,hi,hg⟩ := realizable_nearest hb red ω s sep good
  have sums := opt.2 g hi
  simp_rw [hg] at sums
  have nonneg (i : Fin r) : 0 ≤ dist (ω (f i)) (red i) - nearest hb (red i) ω :=
    sub_nonneg.mpr (nearest_le hb (red i) ω (f i))
  intro i
  have single := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at single
  exact sub_eq_zero.mp (le_antisymm (by linarith) (nonneg i))

theorem greedy_nearest {r b : ℕ} (hb : 0 < b) (red : Fin r → Circle)
    (ω : Fin b → Circle) (s : ℝ)
    (sep : ∀ i j, i ≠ j → 2*s < dist (red i) (red j))
    (good : ω ∉ shortage hb red s) (f : Fin r → Fin b) (greedy : IsSerialGreedy red ω f) :
    ∀ i, dist (ω (f i)) (red i) = nearest hb (red i) ω := by
  have hs (i : Fin r) : nearest hb (red i) ω ≤ s :=
    le_of_not_gt fun hi => good (Set.mem_iUnion_of_mem i hi)
  obtain ⟨_,order,hgreedy⟩ := greedy
  have go (i : Fin r) : dist (ω (f (order i))) (red (order i)) = nearest hb (red (order i)) ω := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      obtain ⟨j,hj⟩ := exists_nearest hb (red (order i)) ω
      have unused : ∀ k < i, f (order k) ≠ j := by
        intro k hk hkj
        have bound := dist_triangle (red (order k)) (ω j) (red (order i))
        rw [← hkj, dist_comm (red (order k)) (ω (f (order k))), ih k hk, hkj, hj] at bound
        have different : order k ≠ order i := fun h => hk.ne (order.injective h)
        linarith [sep (order k) (order i) different, hs (order k), hs (order i)]
      exact le_antisymm ((hgreedy i j unused).trans_eq hj) (nearest_le hb (red (order i)) ω _)
  intro i
  simpa only [Equiv.apply_symm_apply] using go (order.symm i)


end

end CircleMatching

open MeasureTheory Set Metric
open scoped ENNReal BigOperators Interval

namespace CircleMatching

noncomputable section

theorem weighted_tail {b : ℕ} (hb : 0 < b) (x : Circle) (g : ℝ → ℝ) (cg : Continuous g)
    (ng : ∀ t > 0, 0 ≤ g t)
    (intF : Integrable (fun ω => ∫ t in 0..nearest hb x ω, g t) (samples b))
    (posF : ∀ ω, 0 ≤ ∫ t in 0..nearest hb x ω, g t) :
    (∫ ω, (∫ t in 0..nearest hb x ω, g t) ∂samples b) =
      ∫ t in (0 : ℝ)..(1/2), (1-2*t)^b * g t := by
  have nn : 0 ≤ᵐ[samples b] nearest hb x := Filter.Eventually.of_forall (nearest_nonneg hb x)
  have an : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using ng t ht
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall posF)
    intF.aestronglyMeasurable,
    lintegral_comp_eq_lintegral_meas_lt_mul (samples b) nn
      (continuous_nearest hb x).measurable.aemeasurable
      (fun t _ => Continuous.intervalIntegrable cg _ _) an,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1/2)]
  let f : ℝ → ℝ≥0∞ := fun t => (samples b) {ω | t < nearest hb x ω} * ENNReal.ofReal (g t)
  have trim : f.support ∩ Ioi 0 ⊆ Ioc (0 : ℝ) (1/2) := by
    rintro t ⟨ht, ht0⟩
    refine ⟨ht0, le_of_not_gt fun hh => ht ?_⟩
    have empty : {ω | t < nearest hb x ω} = (∅ : Set (Fin b → Circle)) := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_lt.mpr ((nearest_bound hb x ω).trans hh.le)
    simp [f, empty]
  have hcut : (∫⁻ t in Ioi (0 : ℝ), f t) = ∫⁻ t in Ioc (0 : ℝ) (1/2), f t := by
    have heq : Ioi (0 : ℝ) ∩ Ioc 0 (1/2) = Ioc 0 (1/2) :=
      inter_eq_right.mpr Ioc_subset_Ioi_self
    have support : ((Ioi (0 : ℝ)).indicator f).support ⊆ Ioc 0 (1/2) := by
      rw [Set.support_indicator, inter_comm]
      exact trim
    have cutoff := setLIntegral_eq_of_support_subset (μ := volume) support
    rw [lintegral_indicator measurableSet_Ioi, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, heq] at cutoff
    exact cutoff.symm
  change (∫⁻ t in Ioi (0 : ℝ), f t).toReal = _
  rw [hcut, integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hr := tail hb x ht.1.le ht.2
    have recover : ENNReal.ofReal ((samples b).real {ω | t < nearest hb x ω})
        = (samples b) {ω | t < nearest hb x ω} := ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [hr] at recover
    dsimp [f]
    rw [← recover, ENNReal.ofReal_mul (pow_nonneg (by linarith [ht.2] : 0 ≤ 1-2*t) b)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (pow_nonneg (by linarith [ht.2]) _) (ng t ht.1)
  · exact (((continuous_const.sub (continuous_const.mul continuous_id)).pow b).mul cg).aestronglyMeasurable

theorem integral_affine_pow (b : ℕ) :
    (∫ t in (0 : ℝ)..(1/2), (1-2*t)^b) = 1/(2*((b:ℝ)+1)) := by
  have changeTime := intervalIntegral.integral_comp_mul_left
    (a:=0) (b:=1/2) (f := fun u : ℝ => (1-u)^b) (c:=2) (by norm_num)
  rw [show (2:ℝ)*0=0 by norm_num, show (2:ℝ)*(1/2)=1 by norm_num] at changeTime
  have reversed := intervalIntegral.integral_comp_sub_left
    (a:=0) (b:=1) (fun u : ℝ => u^b) (1:ℝ)
  rw [changeTime, reversed, sub_self, sub_zero, integral_pow]
  simp
  ring

theorem integral_affine_pow_second (b : ℕ) :
    (∫ t in (0 : ℝ)..(1/2), (1-2*t)^b*(2*t)) = 1/(2*((b:ℝ)+1)*((b:ℝ)+2)) := by
  have identity (t : ℝ) : (1-2*t)^b * (2*t) = (1-2*t)^b - (1-2*t)^(b+1) := by
    rw [pow_succ]
    ring
  simp_rw [identity]
  have ci (n : ℕ) : IntervalIntegrable (fun t : ℝ => (1-2*t)^n) volume 0 (1/2) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).pow n).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (ci b) (ci (b+1)), integral_affine_pow, integral_affine_pow]
  push_cast
  field_simp
  ring

theorem nearest_integrable {b : ℕ} (hb : 0 < b) (x : Circle) (p : ℕ) :
    Integrable (fun ω => (nearest hb x ω)^p) (samples b) := by
  apply Integrable.of_bound ((continuous_nearest hb x).pow p).aestronglyMeasurable ((1/2:ℝ)^p)
  apply Filter.Eventually.of_forall
  intro ω
  change ‖(nearest hb x ω)^p‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (nearest_nonneg hb x ω) _)]
  exact pow_le_pow_left₀ (nearest_nonneg hb x ω) (nearest_bound hb x ω) _

theorem first_moment {b : ℕ} (hb : 0 < b) (x : Circle) :
    (∫ ω, nearest hb x ω ∂samples b) = 1/(2*((b:ℝ)+1)) := by
  let g : ℝ → ℝ := fun _ => 1
  have eval (ω : Fin b → Circle) : (∫ t in 0..nearest hb x ω, g t) = nearest hb x ω := by
    simp [g]
  have intF : Integrable (fun ω => ∫ t in 0..nearest hb x ω, g t) (samples b) := by
    simp_rw [eval]
    simpa only [pow_one] using nearest_integrable hb x 1
  have res := weighted_tail hb x g continuous_const (fun _ _ => zero_le_one) intF
    (fun ω => by rw [eval]; exact nearest_nonneg hb x ω)
  simp only [eval, g, mul_one] at res
  rw [integral_affine_pow] at res
  exact res

theorem second_moment {b : ℕ} (hb : 0 < b) (x : Circle) :
    (∫ ω, (nearest hb x ω)^2 ∂samples b) = 1/(2*((b:ℝ)+1)*((b:ℝ)+2)) := by
  let g : ℝ → ℝ := fun t => 2*t
  have eval (ω : Fin b → Circle) : (∫ t in 0..nearest hb x ω, g t) = (nearest hb x ω)^2 := by
    have mul := intervalIntegral.integral_const_mul
      (a:=0) (b:=nearest hb x ω) (μ:=volume) (2:ℝ) (fun t : ℝ => t)
    change (∫ t in 0..nearest hb x ω, 2*t) = _
    rw [mul, integral_id]
    ring
  have intF : Integrable (fun ω => ∫ t in 0..nearest hb x ω, g t) (samples b) := by
    simp_rw [eval]
    exact nearest_integrable hb x 2
  have res := weighted_tail hb x g (continuous_const.mul continuous_id)
    (fun t ht => mul_nonneg (by norm_num) ht.le) intF
    (fun ω => by rw [eval]; positivity)
  simp only [eval, g] at res
  rw [integral_affine_pow_second] at res
  exact res


end

end CircleMatching

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace CircleMatching

noncomputable section

theorem moment_error {r b : ℕ} (hb : 0 < b) (red : Fin r → Circle)
    (s : ℝ) (hs : 0 ≤ s) (hh : s ≤ 1/2)
    (sep : ∀ i j, i ≠ j → 2*s < dist (red i) (red j))
    (f : (Fin b → Circle) → Fin r → Fin b)
    (valid : ∀ ω, IsOptimal red ω (f ω) ∨ IsSerialGreedy red ω (f ω))
    (i : Fin r) (meas : Measurable fun ω : Fin b → Circle => dist (ω (f ω i)) (red i)) (p : ℕ) :
    0 ≤ (∫ ω, (dist (ω (f ω i)) (red i))^p ∂samples b) -
        (∫ ω, (nearest hb (red i) ω)^p ∂samples b) ∧
    (∫ ω, (dist (ω (f ω i)) (red i))^p ∂samples b) -
        (∫ ω, (nearest hb (red i) ω)^p ∂samples b) ≤
      (1/2:ℝ)^p * (r : ℝ)*(1-2*s)^b := by
  let μ := samples b
  let X : (Fin b → Circle) → ℝ := fun ω => (dist (ω (f ω i)) (red i))^p
  let Y : (Fin b → Circle) → ℝ := fun ω => (nearest hb (red i) ω)^p
  let M : ℝ := (1/2)^p
  let bad := shortage hb red s
  have leX (ω : Fin b → Circle) : X ω ≤ M :=
    pow_le_pow_left₀ dist_nonneg (circle_bound _ _) _
  have order (ω : Fin b → Circle) : Y ω ≤ X ω :=
    pow_le_pow_left₀ (nearest_nonneg hb (red i) ω) (nearest_le hb (red i) ω _) _
  have Xint : Integrable X μ := by
    apply Integrable.of_bound (meas.pow_const p).aestronglyMeasurable M
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg dist_nonneg _)]
    exact leX ω
  have Yint : Integrable Y μ := nearest_integrable hb (red i) p
  have mbad : MeasurableSet bad := shortage_measurable hb red s
  have indicatorInt : Integrable (bad.indicator (fun _ => M)) μ :=
    (integrable_const _).indicator mbad
  have difference (ω : Fin b → Circle) : X ω - Y ω ≤ bad.indicator (fun _ => M) ω := by
    by_cases hbad : ω ∈ bad
    · rw [Set.indicator_of_mem hbad]
      exact (sub_le_self _ (pow_nonneg (nearest_nonneg hb (red i) ω) _)).trans (leX ω)
    · rw [Set.indicator_of_notMem hbad]
      have equal : dist (ω (f ω i)) (red i) = nearest hb (red i) ω := by
        rcases valid ω with h | h
        · exact optimal_nearest hb red ω s sep hbad (f ω) h i
        · exact greedy_nearest hb red ω s sep hbad (f ω) h i
      simp only [X, Y, equal, sub_self, le_rfl]
  change 0 ≤ (∫ ω, X ω ∂μ) - (∫ ω, Y ω ∂μ) ∧
    (∫ ω, X ω ∂μ) - (∫ ω, Y ω ∂μ) ≤ M*(r : ℝ)*(1-2*s)^b
  refine ⟨sub_nonneg.mpr (integral_mono Yint Xint order), ?_⟩
  rw [← integral_sub Xint Yint]
  calc
    (∫ ω, (X ω - Y ω) ∂μ) ≤ ∫ ω, bad.indicator (fun _ => M) ω ∂μ :=
      integral_mono (Xint.sub Yint) indicatorInt difference
    _ = μ.real bad * M := integral_indicator_const M mbad
    _ ≤ M*(r : ℝ)*(1-2*s)^b := by
      rw [mul_assoc, mul_comm M]
      exact mul_le_mul_of_nonneg_right (shortage_probability hb red hs hh) (by positivity)


end

end CircleMatching

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace CircleMatching

noncomputable section

theorem grid_separation {r : ℕ} (hr : 0 < r) (i j : Fin r) (hij : i ≠ j) :
    1/(r:ℝ) ≤ dist (equallySpaced r i) (equallySpaced r j) := by
  suffices increasing : ∀ a b : Fin r, a < b →
      1/(r:ℝ) ≤ dist (equallySpaced r b) (equallySpaced r a) by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [dist_comm]
      exact increasing i j h
    · exact increasing j i h
  intro a b hab
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have gap : 1 ≤ (b.val : ℝ) - (a.val : ℝ) := by
    have intgap : a.val + 1 ≤ b.val := by exact hab
    have realgap : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast intgap
    linarith
  have endGap : (b.val : ℝ) - (a.val : ℝ) ≤ (r : ℝ) - 1 := by
    have upper : (b.val : ℝ) + 1 ≤ (r : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt b.isLt)
    have nonnegative : 0 ≤ (a.val : ℝ) := by positivity
    linarith
  let d := ((b.val : ℝ)-(a.val : ℝ))/(r : ℝ)
  have d0 : 0 ≤ d := div_nonneg (by linarith) hr'.le
  have d1 : d < 1 := (div_lt_iff₀ hr').2 (by linarith)
  have dn : 1/(r:ℝ) ≤ d := div_le_div_of_nonneg_right gap hr'.le
  have d1n : 1/(r:ℝ) ≤ 1-d := by
    change 1/(r:ℝ) ≤ 1-(((b.val : ℝ)-(a.val : ℝ))/(r : ℝ))
    rw [le_sub_iff_add_le]
    have hh : 1/(r:ℝ) + ((b.val : ℝ)-(a.val : ℝ))/(r : ℝ)
        = (1+(b.val : ℝ)-(a.val : ℝ))/(r : ℝ) := by
      rw [← add_div]
      ring
    rw [hh, div_le_iff₀ hr']
    linarith
  rw [dist_eq_norm, equallySpaced, equallySpaced, ← QuotientAddGroup.mk_sub, ← sub_div,
    AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  change 1/(r:ℝ) ≤ |d-round d|
  rw [abs_sub_round_eq_min, Int.fract_eq_self.2 ⟨d0,d1⟩, le_min_iff]
  exact ⟨dn,d1n⟩

theorem grid_moment_error {r b : ℕ} (hr : 0 < r) (hb : 0 < b)
    (f : (Fin b → Circle) → Fin r → Fin b)
    (valid : ∀ ω, IsOptimal (equallySpaced r) ω (f ω) ∨
      IsSerialGreedy (equallySpaced r) ω (f ω))
    (i : Fin r) (meas : Measurable fun ω : Fin b → Circle =>
      dist (ω (f ω i)) (equallySpaced r i)) (p : ℕ) :
    0 ≤ (∫ ω, (dist (ω (f ω i)) (equallySpaced r i))^p ∂samples b) -
        (∫ ω, (nearest hb (equallySpaced r i) ω)^p ∂samples b) ∧
    (∫ ω, (dist (ω (f ω i)) (equallySpaced r i))^p ∂samples b) -
        (∫ ω, (nearest hb (equallySpaced r i) ω)^p ∂samples b) ≤
      (1/2:ℝ)^p * (r : ℝ)*(1-1/(r:ℝ))^b := by
  let edge := 1/(2*(r:ℝ))
  have r1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have r0 : 0 < (r : ℝ) := by linarith
  have edge0 : 0 < edge := by positivity
  have edgeHalf : edge ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (r : ℝ))).2
    linarith
  have twice : 2*edge = 1/(r:ℝ) := by
    dsimp [edge]
    field_simp
  let gap := (∫ ω, (dist (ω (f ω i)) (equallySpaced r i))^p ∂samples b) -
        (∫ ω, (nearest hb (equallySpaced r i) ω)^p ∂samples b)
  have small (s : ℝ) (hs : s ∈ Ico 0 edge) :
      0 ≤ gap ∧ gap ≤ (1/2:ℝ)^p * (r : ℝ)*(1-2*s)^b := by
    apply moment_error hb (equallySpaced r) s hs.1 (hs.2.le.trans edgeHalf) _ f valid i meas p
    intro j k hjk
    exact (show 2*s < 2*edge by linarith [hs.2]).trans_le
      (twice ▸ grid_separation hr j k hjk)
  refine ⟨(small 0 ⟨le_rfl,edge0⟩).1, ?_⟩
  let B : ℝ → ℝ := fun s => (1/2:ℝ)^p * (r : ℝ)*(1-2*s)^b
  have cont : Continuous B :=
    continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).pow b)
  have closed : IsClosed (B ⁻¹' Ici gap) := isClosed_Ici.preimage cont
  have edgemem : edge ∈ closure (Ico 0 edge) := by
    rw [closure_Ico edge0.ne]
    exact ⟨edge0.le, le_rfl⟩
  have limit := closure_minimal (fun s hs => (small s hs).2) closed edgemem
  change gap ≤ (1/2:ℝ)^p * (r : ℝ)*(1-2*edge)^b at limit
  simpa only [twice] using limit

theorem uniform_grid_two_moments {r b : ℕ} (hr : 0 < r) (hb : 0 < b)
    (f : (Fin b → Circle) → Fin r → Fin b)
    (valid : ∀ ω, IsOptimal (equallySpaced r) ω (f ω) ∨
      IsSerialGreedy (equallySpaced r) ω (f ω))
    (i : Fin r) (meas : Measurable fun ω : Fin b → Circle =>
      dist (ω (f ω i)) (equallySpaced r i)) :
    0 ≤ (∫ ω, dist (ω (f ω i)) (equallySpaced r i) ∂samples b) - 1/(2*((b:ℝ)+1)) ∧
    (∫ ω, dist (ω (f ω i)) (equallySpaced r i) ∂samples b) - 1/(2*((b:ℝ)+1)) ≤
      (r:ℝ)/2*(1-1/(r:ℝ))^b ∧
    0 ≤ (∫ ω, (dist (ω (f ω i)) (equallySpaced r i))^2 ∂samples b) -
        1/(2*((b:ℝ)+1)*((b:ℝ)+2)) ∧
    (∫ ω, (dist (ω (f ω i)) (equallySpaced r i))^2 ∂samples b) -
        1/(2*((b:ℝ)+1)*((b:ℝ)+2)) ≤ (r:ℝ)/4*(1-1/(r:ℝ))^b := by
  have one := grid_moment_error hr hb f valid i meas 1
  simp only [pow_one] at one
  rw [first_moment, show (1/2:ℝ)*(r:ℝ)=(r:ℝ)/2 by ring] at one
  have two := grid_moment_error hr hb f valid i meas 2
  rw [second_moment, show (1/2:ℝ)^2*(r:ℝ)=(r:ℝ)/4 by ring] at two
  exact ⟨one.1, one.2, two.1, two.2⟩


end

end CircleMatching

theorem OMA.solution : type_of% @OMA.S_mo_279706.main :=
  @CircleMatching.uniform_grid_two_moments
