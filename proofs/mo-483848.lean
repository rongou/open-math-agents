import OMAStatements.S_mo_483848
open OMA.S_mo_483848
open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace SlitBMO

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def axis (t : ℝ) : E := EuclideanSpace.single 0 t
noncomputable def vert (t : ℝ) : E := EuclideanSpace.single 1 t

@[simp] lemma axis_zero (t : ℝ) : axis t 0 = t := by simp [axis]
@[simp] lemma axis_one (t : ℝ) : axis t 1 = 0 := by simp [axis]
@[simp] lemma vert_zero (t : ℝ) : vert t 0 = 0 := by simp [vert]
@[simp] lemma vert_one (t : ℝ) : vert t 1 = t := by simp [vert]
@[simp] lemma norm_axis (t : ℝ) : ‖axis t‖ = |t| := by simp [axis, Real.norm_eq_abs]

lemma coord_le (x : E) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma dist_sq (x y : E) : dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  · positivity

def domain : Set E := (({x | 0 < x 0} ∪ ball 0 1) ∪ {x | x 0 < 0})

lemma domain_open : IsOpen domain := by
  have hc : Continuous (fun x : E => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  exact ((isOpen_lt continuous_const hc).union isOpen_ball).union (isOpen_lt hc continuous_const)

lemma domain_conn : IsConnected domain := by
  have hl : IsLinearMap ℝ (fun x : E => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap.isLinear
  have hp : axis (1/2) ∈ ({x : E | 0 < x 0} ∩ ball 0 1) := by
    simp [Metric.mem_ball, dist_zero_right]
    norm_num
  have hn : axis (-1/2) ∈ (ball (0 : E) 1 ∩ {x : E | x 0 < 0}) := by
    simp [Metric.mem_ball, dist_zero_right]
    norm_num
  exact IsConnected.union ⟨axis (-1/2), Or.inr hn.1, hn.2⟩
    (IsConnected.union ⟨_, hp⟩
      ((convex_halfSpace_gt hl 0).isConnected ⟨_, hp.1⟩)
      ((convex_ball _ _).isConnected ⟨_, hp.2⟩))
    ((convex_halfSpace_lt hl 0).isConnected ⟨_, hn.2⟩)

lemma wall_mem {t : ℝ} (h : vert t ∈ domain) : |t| < 1 := by
  rcases h with (h | h) | h
  · simp at h
  · simpa [Metric.mem_ball, dist_zero_right, vert, Real.norm_eq_abs] using h
  · simp at h

lemma other_side {a x : E} {r : ℝ} (hx : x ∈ ball a r)
    (hB : ball a r ⊆ domain) (hs : x 0 * a 0 ≤ 0) : ‖x‖ < 2 := by
  have hd : dist x a < r := hx
  have hp : dist (vert (x 1)) a ≤ dist x a := by
    have h₁ := dist_sq x a
    have h₂ := dist_sq (vert (x 1)) a
    simp only [vert_zero, vert_one] at h₂
    nlinarith [sq_nonneg (x 0), dist_nonneg (x := x) (y := a),
      dist_nonneg (x := vert (x 1)) (y := a)]
  have hy : |x 1| < 1 := wall_mem (hB (lt_of_le_of_lt hp hd))
  have hr : r ≤ |a 0| + 1 := by
    by_contra! h
    let s : ℝ := if 0 ≤ a 1 then 1 else -1
    have hs' : s ^ 2 = 1 := by dsimp [s]; split <;> norm_num
    have hds := dist_sq (vert (a 1 + s)) a
    simp only [vert_zero, vert_one] at hds
    have hdist : dist (vert (a 1 + s)) a ≤ |a 0| + 1 := by
      nlinarith [abs_nonneg (a 0), sq_abs (a 0),
        dist_nonneg (x := vert (a 1 + s)) (y := a)]
    have hw := wall_mem (hB (lt_of_le_of_lt hdist h))
    dsimp [s] at hw
    split at hw <;> rw [abs_lt] at hw <;> linarith [hw.1, hw.2]
  have hcoord : |x 0 - a 0| < r := lt_of_le_of_lt (coord_le (x - a) 0) (by rwa [← dist_eq_norm])
  have hab : |x 0 - a 0| = |x 0| + |a 0| := by
    rcases le_or_gt 0 (x 0) with h | h <;> rcases le_or_gt 0 (a 0) with j | j
    · have hzero : x 0 = 0 ∨ a 0 = 0 := mul_eq_zero.mp (le_antisymm hs (mul_nonneg h j))
      rcases hzero with hzero | hzero <;> simp [hzero, abs_neg]
    · rw [abs_of_nonneg h, abs_of_nonpos j.le, abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos h.le, abs_of_nonneg j, abs_of_nonpos (by linarith)]; ring
    · nlinarith [mul_pos (neg_pos.mpr h) (neg_pos.mpr j)]
  have hxx : |x 0| < 1 := by linarith [hab, hcoord, hr]
  have hx2 := dist_sq x 0
  simp only [dist_zero_right, PiLp.zero_apply, sub_zero] at hx2
  rw [abs_lt] at hxx hy
  nlinarith [mul_pos (sub_pos.mpr hxx.2) (by linarith [hxx.1] : 0 < 1 + x 0),
    mul_pos (sub_pos.mpr hy.2) (by linarith [hy.1] : 0 < 1 + x 1), norm_nonneg x]

lemma vol_ball (a : E) (r : ℝ) (hr : 0 ≤ r) :
    volume (ball a r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  norm_num [Real.Gamma_two, Real.sq_sqrt Real.pi_pos.le,
    ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_pow hr]

set_option maxHeartbeats 1000000 in
lemma subball (a : E) (r : ℝ) (hr : 0 < r) :
    ∃ b : E, ball b (r/2) ⊆ domain ∩ ball a r := by
  have aux (t : ℝ) (ht : |t| = r/2) (x : E) (hx : x ∈ ball (a + axis t) (r/2)) :
      x ∈ ball a r := by
    have ha : dist (a + axis t) a = r/2 := by simpa [dist_eq_norm] using ht
    have hdist : dist x (a + axis t) < r/2 := hx
    exact lt_of_le_of_lt (dist_triangle x (a + axis t) a) (by linarith)
  by_cases ha : 0 ≤ a 0
  · refine ⟨a + axis (r/2), ?_⟩
    intro x hx
    refine ⟨Or.inl (Or.inl ?_), aux _ (abs_of_pos (by linarith)) x hx⟩
    change dist x _ < r/2 at hx
    rw [dist_eq_norm] at hx
    have hc := lt_of_le_of_lt (coord_le (x - (a + axis (r/2))) 0) hx
    simp only [PiLp.sub_apply, PiLp.add_apply, axis_zero, abs_lt] at hc
    change 0 < x 0
    linarith [hc.1]
  · refine ⟨a + axis (-(r/2)), ?_⟩
    intro x hx
    refine ⟨Or.inr ?_, aux _ (by rw [abs_neg, abs_of_pos (by linarith)]) x hx⟩
    change dist x _ < r/2 at hx
    rw [dist_eq_norm] at hx
    have hc := lt_of_le_of_lt (coord_le (x - (a + axis (-(r/2)))) 0) hx
    simp only [PiLp.sub_apply, PiLp.add_apply, axis_zero, abs_lt] at hc
    change x 0 < 0
    linarith [hc.2]

lemma domain_dset : IsDSet domain := by
  refine ⟨Real.pi / 4, by positivity, ?_⟩
  intro a ha r hr
  obtain ⟨b, hb⟩ := subball a r hr
  have h := (measure_mono (μ := (volume : Measure E)) hb)
  rw [vol_ball _ _ (by positivity)] at h
  convert h using 2
  ring

noncomputable def avg (S : Set E) (f : E → ℝ) : ℝ := ⨍ x in S, f x

lemma avg_eq (S : Set E) (f : E → ℝ) :
    avg S f = (∫ x in S, f x) / (volume : Measure E).real S := by
  rw [avg, setAverage_eq, smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma fin_ball (a : E) (r : ℝ) : volume (ball a r) ≠ ⊤ := by
  exact measure_ball_lt_top.ne

lemma fin_sub {S : Set E} {a : E} {r : ℝ} (h : S ⊆ ball a r) :
    volume S ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono h) (fin_ball a r).lt_top).ne

lemma bound_int {S : Set E} {f : E → ℝ} (hS : volume S ≠ ⊤) (hf : Measurable f)
    {A : ℝ} (hb : ∀ x, |f x| ≤ A) : IntegrableOn f S := by
  let : IsFiniteMeasure ((volume : Measure E).restrict S) := ⟨by simpa using hS.lt_top⟩
  exact Integrable.of_bound hf.aestronglyMeasurable A
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hb x))

lemma int_mono_on {S : Set E} {f g : E → ℝ} (hS : MeasurableSet S)
    (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (h : ∀ x ∈ S, f x ≤ g x) :
    (∫ x in S, f x) ≤ ∫ x in S, g x :=
  integral_mono_ae hf hg ((ae_restrict_mem hS).mono h)

lemma avg_const_eq {S : Set E} (h : 0 < (volume : Measure E).real S) (c : ℝ) :
    avg S (fun _ => c) = c := by
  rw [avg_eq, setIntegral_const, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h.ne']

lemma avg_mono_on {S : Set E} {f g : E → ℝ} (hS : MeasurableSet S)
    (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (h : ∀ x ∈ S, f x ≤ g x) : avg S f ≤ avg S g := by
  simp only [avg_eq]
  exact div_le_div_of_nonneg_right (int_mono_on hS hf hg h) ENNReal.toReal_nonneg

lemma osc_le {S : Set E} {f g : E → ℝ} {c : ℝ} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (hvol : 0 < (volume : Measure E).real S)
    (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (h : ∀ x ∈ S, |f x - c| ≤ g x) : meanOsc f S ≤ 2 * avg S g := by
  let : IsFiniteMeasure ((volume : Measure E).restrict S) := ⟨by simpa using hfin.lt_top⟩
  have hc : IntegrableOn (fun _ : E => c) S := integrable_const _
  have hfc : IntegrableOn (fun x => f x - c) S := hf.sub hc
  have hmean : |avg S f - c| ≤ avg S g := by
    have hh := norm_integral_le_integral_norm (μ := (volume : Measure E).restrict S)
      (fun x => f x - c)
    simp only [Real.norm_eq_abs] at hh
    have hh' := hh.trans (int_mono_on hS hfc.norm hg h)
    rw [integral_sub hf hc, setIntegral_const, smul_eq_mul] at hh'
    have he : avg S f - c = ((∫ x in S, f x) - (volume : Measure E).real S * c) /
        (volume : Measure E).real S := by
      rw [avg_eq]
      field_simp
    rw [he, avg_eq, abs_div, abs_of_pos hvol]
    exact div_le_div_of_nonneg_right hh' hvol.le
  change avg S (fun x => |f x - avg S f|) ≤ _
  have hconst : IntegrableOn (fun _ : E => avg S g) S := integrable_const _
  calc
    _ ≤ avg S (fun x => g x + avg S g) := by
      apply avg_mono_on hS ((hf.sub (integrable_const _)).norm) (hg.add hconst)
      intro x hx
      calc
        |f x - avg S f| ≤ |f x - c| + |avg S f - c| := by
          simpa only [abs_sub_comm c (avg S f)] using abs_sub_le (f x) c (avg S f)
        _ ≤ _ := add_le_add (h x hx) hmean
    _ = _ := by
      rw [avg_eq, integral_add hg hconst, add_div]
      rw [← avg_eq S g, ← avg_eq S (fun _ => avg S g), avg_const_eq hvol]
      ring

noncomputable def step (t : ℝ) (x : E) : ℝ := if t ≤ ‖x‖ then 1 else 0
noncomputable def threshold (i : ℕ) : ℝ := 2 ^ (i + 1)
noncomputable def levels (n : ℕ) (x : E) : ℝ := ∑ i ∈ Finset.range n, step (threshold i) x
noncomputable def sign (x : E) : ℝ := if 0 ≤ x 0 then 1 else -1
noncomputable def test (n : ℕ) (x : E) : ℝ := sign x * levels n x

lemma threshold_le {i j : ℕ} (h : i ≤ j) : threshold i ≤ threshold j := by
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma threshold_ge (i : ℕ) : 2 ≤ threshold i := by
  simpa [threshold] using threshold_le (Nat.zero_le i)

lemma measurable_step (t : ℝ) : Measurable (step t) :=
  measurable_const.ite (measurableSet_le measurable_const continuous_norm.measurable)
    measurable_const

lemma measurable_test (n : ℕ) : Measurable (test n) := by
  apply Measurable.mul
  · exact measurable_const.ite
      (measurableSet_le measurable_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable)
      measurable_const
  · exact Finset.measurable_sum _ (fun i _ => measurable_step _)

lemma abs_sign (x : E) : |sign x| = 1 := by unfold sign; split <;> norm_num

lemma levels_nonneg (n : ℕ) (x : E) : 0 ≤ levels n x := by
  apply Finset.sum_nonneg
  intro i hi
  unfold step
  split <;> norm_num

lemma test_bound (n : ℕ) (x : E) : |test n x| ≤ n := by
  rw [test, abs_mul, abs_sign, one_mul, abs_of_nonneg (levels_nonneg n x), levels]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum (by
      intro i hi
      unfold step
      split <;> norm_num)
    _ = _ := by simp

lemma test_eq_on_ball {a x : E} {r : ℝ} (n : ℕ) (hx : x ∈ ball a r)
    (hB : ball a r ⊆ domain) : test n x = sign a * levels n x := by
  by_cases hs : 0 ≤ x 0 <;> by_cases ha : 0 ≤ a 0
  · simp [test, sign, hs, ha]
  · have hh := other_side hx hB (mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_ge ha))
    have hz : levels n x = 0 := Finset.sum_eq_zero (fun i _ => if_neg (by linarith [threshold_ge i]))
    simp [test, hz]
  · have hh := other_side hx hB (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) ha)
    have hz : levels n x = 0 := Finset.sum_eq_zero (fun i _ => if_neg (by linarith [threshold_ge i]))
    simp [test, hz]
  · simp [test, sign, hs, ha]

noncomputable def cutoff (b t : ℝ) (x : E) : ℝ :=
  if t ≤ b then (ball (0 : E) t).indicator (fun _ => 1) x else 0

lemma measurable_cutoff (b t : ℝ) : Measurable (cutoff b t) := by
  unfold cutoff
  split
  · exact measurable_const.indicator isOpen_ball.measurableSet
  · exact measurable_const

lemma cutoff_bound (b t : ℝ) (x : E) : |cutoff b t x| ≤ 1 := by
  classical
  by_cases ht : t ≤ b <;> by_cases hx : x ∈ ball (0 : E) t <;>
    simp [cutoff, ht, hx]

lemma vol_real_ball (a : E) (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure E).real (ball a r) = r^2 * Real.pi := by
  rw [Measure.real, vol_ball _ _ hr, ENNReal.toReal_ofReal (by positivity)]

lemma vol_real_mono {S T : Set E} (h : S ⊆ T) (hT : volume T ≠ ⊤) :
    (volume : Measure E).real S ≤ (volume : Measure E).real T :=
  ENNReal.toReal_mono hT (measure_mono h)

lemma avg_indicator (S T : Set E) (hT : MeasurableSet T) (z : ℝ) :
    avg S (T.indicator (fun _ => z)) =
      (volume : Measure E).real (T ∩ S) * z / (volume : Measure E).real S := by
  rw [avg_eq, integral_indicator hT, Measure.restrict_restrict hT, setIntegral_const, smul_eq_mul]

lemma avg_cutoff (a : E) (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 < t) :
    avg (ball a r) (cutoff (‖a‖ + r) t) ≤
      if t ≤ ‖a‖ + r then 9 * (t / (‖a‖ + r)) else 0 := by
  let b := ‖a‖ + r
  have hb : 0 < b := by dsimp [b]; positivity
  change avg (ball a r) (cutoff b t) ≤ if t ≤ b then 9 * (t/b) else 0
  by_cases htb : t ≤ b
  · have hc : cutoff b t = (ball (0 : E) t).indicator (fun _ => 1) := by
      funext x
      simp [cutoff, htb]
    rw [if_pos htb, hc, avg_indicator _ _ isOpen_ball.measurableSet, mul_one]
    let V := (volume : Measure E).real (ball (0 : E) t ∩ ball a r)
    rw [vol_real_ball a r hr.le]
    change V / (r^2 * Real.pi) ≤ _
    have hp : 0 < r^2 * Real.pi := by positivity
    by_cases hbr : b ≤ 3*r
    · have hV : V ≤ t^2 * Real.pi := by
        dsimp [V]
        rw [← vol_real_ball (0 : E) t ht.le]
        exact vol_real_mono inter_subset_left (fin_ball _ _)
      have hh : t/r ≤ 3*(t/b) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hr hb]
        nlinarith [mul_le_mul_of_nonneg_left hbr ht.le]
      calc
        _ ≤ (t^2 * Real.pi) / (r^2 * Real.pi) := div_le_div_of_nonneg_right hV hp.le
        _ = (t/r)^2 := by rw [div_pow, mul_div_mul_right _ _ Real.pi_ne_zero]
        _ ≤ (3*(t/b))^2 := by gcongr
        _ ≤ _ := by
          have h₁ : 0 ≤ t/b := by positivity
          have h₂ : t/b ≤ 1 := (div_le_one hb).2 htb
          nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₂)]
    · by_cases hsmall : t ≤ b/3
      · have he : ball (0 : E) t ∩ ball a r = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have h₁ : dist x 0 < t := hx.1
          have h₂ : dist x a < r := hx.2
          have h₃ := dist_triangle a x 0
          rw [dist_comm a x, dist_zero_right a] at h₃
          dsimp [b] at hbr hsmall
          linarith
        simp [V, he]
        positivity
      · have hV : V ≤ r^2 * Real.pi := by
          dsimp [V]
          rw [← vol_real_ball a r hr.le]
          exact vol_real_mono inter_subset_right (fin_ball _ _)
        calc
          _ ≤ 1 := (div_le_one hp).2 hV
          _ ≤ _ := by rw [← mul_div_assoc, le_div_iff₀ hb]; linarith
  · simp [cutoff, htb, avg_eq]

lemma sum_threshold (n : ℕ) :
    (∑ i ∈ Finset.range n, threshold i) = (2 : ℝ) ^ (n + 1) - 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, threshold, pow_succ (2 : ℝ) (n+1)]
    ring

lemma cutoff_sum_bound (b : ℝ) (hb : 0 < b) (n : ℕ) :
    (∑ i ∈ Finset.range n, if threshold i ≤ b then threshold i else 0) ≤ 2*b := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    by_cases hn : threshold n ≤ b
    · calc
        _ ≤ ∑ i ∈ Finset.range (n+1), threshold i := by
          apply Finset.sum_le_sum
          intro i hi
          split
          · rfl
          · unfold threshold; positivity
        _ ≤ _ := by
          rw [sum_threshold, pow_succ (2 : ℝ) (n+1)]
          change (2 : ℝ) ^ (n+1) ≤ b at hn
          linarith
    · simpa [Finset.sum_range_succ, hn] using ih

lemma deficit_eq (n : ℕ) (b : ℝ) (hb : 0 < b) (x : E) (hx : ‖x‖ < b) :
    levels n (axis b) - levels n x = ∑ i ∈ Finset.range n, cutoff b (threshold i) x := by
  rw [levels, levels, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : threshold i ≤ b
  · by_cases h' : threshold i ≤ ‖x‖
    · simp [step, cutoff, h, h', abs_of_pos hb, Metric.mem_ball, dist_zero_right, not_lt.mpr h']
    · simp [step, cutoff, h, h', abs_of_pos hb, Metric.mem_ball, dist_zero_right, lt_of_not_ge h']
  · have h' : ¬ threshold i ≤ ‖x‖ := by linarith
    simp [step, cutoff, h, h', abs_of_pos hb]

lemma cutoff_nonneg (b t : ℝ) (x : E) : 0 ≤ cutoff b t x := by
  by_cases ht : t ≤ b <;> by_cases hx : x ∈ ball (0 : E) t <;>
    simp [cutoff, ht, hx]

set_option maxHeartbeats 1500000 in
lemma osc_interior (n : ℕ) (a : E) (r : ℝ) (hr : 0 < r) (hB : ball a r ⊆ domain) :
    meanOsc (test n) (ball a r) ≤ 36 := by
  let b := ‖a‖ + r
  have hb : 0 < b := by dsimp [b]; positivity
  let g : E → ℝ := fun x => ∑ i ∈ Finset.range n, cutoff b (threshold i) x
  have hf := bound_int (fin_ball a r) (measurable_test n) (test_bound n)
  have hg (i : ℕ) := bound_int (fin_ball a r) (measurable_cutoff b (threshold i))
    (cutoff_bound b (threshold i))
  have hg' : IntegrableOn g (ball a r) := by
    exact integrable_finsetSum _ (fun i _ => hg i)
  have hvol : 0 < (volume : Measure E).real (ball a r) := by
    rw [vol_real_ball a r hr.le]
    positivity
  have hosc := osc_le (c := sign a * levels n (axis b)) isOpen_ball.measurableSet
    (fin_ball a r) hvol hf hg' (by
      intro x hx
      have hh : ‖x‖ < b := by
        have h₁ := dist_triangle x a 0
        rw [dist_zero_right, dist_zero_right] at h₁
        have h₂ : dist x a < r := hx
        dsimp [b]
        linarith
      rw [test_eq_on_ball n hx hB, ← mul_sub, abs_mul, abs_sign, one_mul, abs_sub_comm,
        deficit_eq n b hb x hh, abs_of_nonneg]
      exact Finset.sum_nonneg (fun i _ => cutoff_nonneg b (threshold i) x))
  have havg : avg (ball a r) g ≤ 18 := by
    rw [avg_eq]
    change (∫ x in ball a r, ∑ i ∈ Finset.range n, cutoff b (threshold i) x) / _ ≤ _
    rw [integral_finsetSum _ (fun i _ => hg i), Finset.sum_div]
    simp_rw [← avg_eq]
    calc
      _ ≤ ∑ i ∈ Finset.range n, if threshold i ≤ b then 9*(threshold i/b) else 0 :=
        Finset.sum_le_sum (fun i _ => avg_cutoff a r hr _ (by unfold threshold; positivity))
      _ = (9/b) * ∑ i ∈ Finset.range n, if threshold i ≤ b then threshold i else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        split <;> ring
      _ ≤ 18 := by
        calc
          _ ≤ (9/b) * (2*b) := mul_le_mul_of_nonneg_left (cutoff_sum_bound b hb n) (by positivity)
          _ = _ := by field_simp; ring
  linarith

lemma vol_inter_pos (a : E) (r : ℝ) (hr : 0 < r) :
    0 < (volume : Measure E).real (domain ∩ ball a r) := by
  obtain ⟨b, hb⟩ := subball a r hr
  have hh := vol_real_mono hb (fin_sub inter_subset_right)
  rw [vol_real_ball b (r/2) (by positivity)] at hh
  exact lt_of_lt_of_le (by positivity) hh

lemma test_inBMO (n : ℕ) : InBMO domain (test n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [locallyIntegrableOn_iff domain_open.isLocallyClosed]
    intro k hk hkc
    exact bound_int hkc.measure_lt_top.ne (measurable_test n) (test_bound n)
  · intro a ha r hr
    exact bound_int (fin_sub (a := a) (r := r) inter_subset_right) (measurable_test n) (test_bound n)
  · apply lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2 * n))
    unfold bmoSeminorm
    refine iSup_le (fun a => iSup_le (fun ha => iSup_le (fun r => iSup_le (fun hr => ?_))))
    let S := domain ∩ ball a r
    have hm : MeasurableSet S := domain_open.measurableSet.inter isOpen_ball.measurableSet
    have hfin : volume S ≠ ⊤ := fin_sub (a := a) (r := r) inter_subset_right
    have hv := vol_inter_pos a r hr
    have hh := osc_le (c := 0) hm hfin hv
      (bound_int hfin (measurable_test n) (test_bound n))
      (bound_int (A := (n : ℝ)) hfin measurable_const (fun _ => abs_of_nonneg (Nat.cast_nonneg n) |>.le))
      (g := fun _ => (n : ℝ)) (by intro x hx; simpa using test_bound n x)
    rw [avg_const_eq hv] at hh
    exact ENNReal.ofReal_le_ofReal hh

lemma levels_full (n : ℕ) (x : E) (hx : threshold n ≤ ‖x‖) : levels n x = n := by
  unfold levels
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hh := threshold_le (Nat.le_of_lt (Finset.mem_range.mp hi))
      exact if_pos (hh.trans hx)
    _ = _ := by simp

lemma origin_mem : (0 : E) ∈ domain := Or.inl (Or.inr (mem_ball_self (by norm_num)))

set_option maxHeartbeats 1500000 in
lemma osc_full (n : ℕ) :
    (n : ℝ) / 9 ≤ meanOsc (test n) (domain ∩ ball (0 : E) (3 * threshold n)) := by
  let T := threshold n
  have hT : 0 < T := by dsimp [T, threshold]; positivity
  let r := 3 * T
  have hr : 0 < r := by dsimp [r]; positivity
  let S := domain ∩ ball (0 : E) r
  let m := avg S (test n)
  let t := if 0 ≤ m then -2*T else 2*T
  let B := ball (axis t) T
  have hm : MeasurableSet S := domain_open.measurableSet.inter isOpen_ball.measurableSet
  have hfin : volume S ≠ ⊤ := fin_sub (a := 0) (r := r) inter_subset_right
  have hv := vol_inter_pos 0 r hr
  have ht : |t| = 2*T := by
    dsimp [t]
    split <;> rw [abs_mul] <;> norm_num [abs_of_pos hT]
  have hB (x : E) (hx : x ∈ B) :
      x ∈ S ∧ T ≤ ‖x‖ ∧ |test n x - m| ≥ n := by
    have hdist : dist x (axis t) < T := hx
    have hcoord := lt_of_le_of_lt (coord_le (x - axis t) 0)
      (by rwa [← dist_eq_norm])
    simp only [PiLp.sub_apply, axis_zero, abs_lt] at hcoord
    have hxr : x ∈ ball (0 : E) r := by
      have hh := dist_triangle x (axis t) (0 : E)
      rw [dist_zero_right (axis t), norm_axis, ht] at hh
      change dist x 0 < r
      dsimp [r]
      linarith
    have hp : x 0 ≠ 0 ∧ T ≤ |x 0| ∧ |test n x - m| ≥ n := by
      by_cases hmean : 0 ≤ m
      · have htt : t = -2*T := if_pos hmean
        have hneg : x 0 < -T := by linarith [hcoord.2]
        have habs : T ≤ |x 0| := by rw [abs_of_neg (by linarith)]; linarith
        have hu : test n x = -(n : ℝ) := by
          rw [test, levels_full n x (habs.trans (coord_le x 0)), sign,
            if_neg (by linarith)]
          ring
        refine ⟨by linarith, habs, ?_⟩
        rw [hu]
        exact le_trans (by linarith : (n : ℝ) ≤ -(-(n : ℝ) - m)) (neg_le_abs _)
      · have htt : t = 2*T := if_neg hmean
        have hpos : T < x 0 := by linarith [hcoord.1]
        have habs : T ≤ |x 0| := by rw [abs_of_pos (by linarith)]; linarith
        have hu : test n x = (n : ℝ) := by
          rw [test, levels_full n x (habs.trans (coord_le x 0)), sign,
            if_pos (by linarith), one_mul]
        refine ⟨by linarith, habs, ?_⟩
        rw [hu]
        exact le_trans (by linarith : (n : ℝ) ≤ (n : ℝ) - m) (le_abs_self _)
    have hdom : x ∈ domain := by
      rcases lt_or_gt_of_ne hp.1 with h | h
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    exact ⟨⟨hdom, hxr⟩, hp.2.1.trans (coord_le x 0), hp.2.2⟩
  have hint : IntegrableOn (B.indicator (fun _ => (n : ℝ))) S :=
    bound_int (A := (n : ℝ)) hfin (measurable_const.indicator isOpen_ball.measurableSet) (by
      classical
      intro x
      by_cases hx : x ∈ B <;> simp [hx, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have htest := bound_int hfin (measurable_test n) (test_bound n)
  have hc : IntegrableOn (fun _ : E => m) S := by
    have : IsFiniteMeasure ((volume : Measure E).restrict S) := ⟨by simpa using hfin.lt_top⟩
    exact integrable_const _
  have hle := avg_mono_on hm hint (htest.sub hc).norm (by
    classical
    intro x hx
    by_cases hxb : x ∈ B
    · simpa [hxb, Real.norm_eq_abs] using (hB x hxb).2.2
    · simp [hxb])
  change (n : ℝ) / 9 ≤ avg S (fun x => |test n x - m|)
  simp only [Real.norm_eq_abs] at hle
  apply le_trans ?_ hle
  have hsub : B ⊆ S := fun x hx => (hB x hx).1
  rw [avg_indicator S B isOpen_ball.measurableSet, inter_eq_left.mpr hsub]
  change (n : ℝ) / 9 ≤ (volume : Measure E).real (ball (axis t) T) * n / _
  rw [vol_real_ball _ _ hT.le]
  have hV := vol_real_mono (S := S) (T := ball (0 : E) r) inter_subset_right (fin_ball _ _)
  rw [vol_real_ball _ _ hr.le] at hV
  have hV' : (volume : Measure E).real S ≤ 9 * (T^2 * Real.pi) := by
    dsimp [r] at hV
    convert hV using 1
    ring
  apply (div_le_div_iff₀ (by norm_num) hv).2
  nlinarith [mul_le_mul_of_nonneg_left hV' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end SlitBMO

open SlitBMO

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483848.main) := by
  intro h
  obtain ⟨C, hC, hineq⟩ :=
    h 2 (by decide) domain domain_open domain_conn domain_dset
  obtain ⟨n, hn⟩ := exists_nat_gt (9 * (C * 36))
  have hstar : bmoStarSeminorm domain (test n) ≤ ENNReal.ofReal 36 := by
    unfold bmoStarSeminorm
    exact iSup_le (fun a => iSup_le (fun r => iSup_le (fun hr => iSup_le (fun hB =>
      ENNReal.ofReal_le_ofReal (osc_interior n a r hr hB)))))
  have hfull : ENNReal.ofReal ((n : ℝ) / 9) ≤ bmoSeminorm domain (test n) := by
    have hr : 0 < 3 * threshold n := by unfold threshold; positivity
    apply (ENNReal.ofReal_le_ofReal (osc_full n)).trans
    unfold bmoSeminorm
    exact le_iSup_of_le (0 : E) (le_iSup_of_le origin_mem
      (le_iSup_of_le (3 * threshold n) (le_iSup_of_le hr le_rfl)))
  have hmul : ENNReal.ofReal C * bmoStarSeminorm domain (test n) ≤
      ENNReal.ofReal C * ENNReal.ofReal 36 := by gcongr
  have hle := hfull.trans ((hineq (test n) (test_inBMO n)).trans hmul)
  rw [← ENNReal.ofReal_mul hC.le] at hle
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * 36)).mp hle
  linarith
