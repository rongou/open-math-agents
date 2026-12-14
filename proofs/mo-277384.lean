import OMAStatements.S_mo_277384

/- Crux. For every real s,t with 0 ≤ s < t ≤ 1,
   |2 s⁴ t² sin(1/s² - 1/t²) - (t⁴ - s⁴)| ≤ 20 (t-s)².
   The angle at zero uses Lean’s convention 1/0 = 0.
   This is the one-step error for the nonconstant solution.
   Summing over any partition gives an error at most 20 times its mesh. -/

open OMA.S_mo_277384 Real Set MeasureTheory

noncomputable section

namespace Spiral

def angle (t : ℝ) : ℝ := 1 / t ^ 2

lemma sine_error {a : ℝ} (ha : 0 ≤ a) : |sin a - a| ≤ 2 * a ^ 2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_le ha))]
  by_cases h : a ≤ 1
  · nlinarith [Real.sin_ge_sub_cube ha, mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h)]
  · nlinarith [Real.neg_one_le_sin a]

lemma angle_gap {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    angle s - angle t = (t ^ 2 - s ^ 2) / (s ^ 2 * t ^ 2) := by
  unfold angle
  field_simp

lemma step {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    |2 * s ^ 4 * t ^ 2 * sin (angle s - angle t) - (t ^ 4 - s ^ 4)| ≤
      20 * (t - s) ^ 2 := by
  have ht0 := hs.trans_lt hst
  rcases hs.eq_or_lt with rfl | hs
  · simp only [zero_pow (by decide : 4 ≠ 0), mul_zero, zero_mul, sub_zero, zero_sub,
      abs_neg, abs_of_nonneg (show 0 ≤ t ^ 4 by positivity)]
    nlinarith [pow_le_pow_of_le_one ht0.le ht (show 2 ≤ 4 by decide)]
  let a := angle s - angle t
  have ha : 0 ≤ a := by
    rw [show a = _ from angle_gap hs ht0]
    exact div_nonneg (sub_nonneg.mpr (by gcongr)) (by positivity)
  have h1 : 2 * s ^ 4 * t ^ 2 * a = 2 * s ^ 2 * (t ^ 2 - s ^ 2) := by
    dsimp [a]
    rw [angle_gap hs ht0]
    field_simp
  have h2 : 2 * s ^ 4 * t ^ 2 * (2 * a ^ 2) = 4 * (t ^ 2 - s ^ 2) ^ 2 / t ^ 2 := by
    dsimp [a]
    rw [angle_gap hs ht0]
    field_simp
    ring
  have h3 : (t ^ 2 - s ^ 2) ^ 2 ≤ 4 * (t - s) ^ 2 * t ^ 2 := by
    rw [show 4 * (t - s) ^ 2 * t ^ 2 = ((t - s) * (2 * t)) ^ 2 by ring]
    have : 0 ≤ t ^ 2 - s ^ 2 := sub_nonneg.mpr (by gcongr)
    gcongr
    nlinarith [sq_nonneg (t - s)]
  have h4 : (t ^ 2 - s ^ 2) ^ 2 ≤ 4 * (t - s) ^ 2 :=
    h3.trans (mul_le_of_le_one_right (by positivity) (by nlinarith))
  calc
    _ = |2 * s ^ 4 * t ^ 2 * (sin a - a) - (t ^ 2 - s ^ 2) ^ 2| := by
      congr 1
      rw [mul_sub, h1]
      dsimp [a]
      ring
    _ ≤ |2 * s ^ 4 * t ^ 2 * (sin a - a)| + |(t ^ 2 - s ^ 2) ^ 2| :=
      abs_sub _ _
    _ ≤ 2 * s ^ 4 * t ^ 2 * (2 * a ^ 2) + (t ^ 2 - s ^ 2) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * s ^ 4 * t ^ 2 by positivity),
        abs_of_nonneg (sq_nonneg (t ^ 2 - s ^ 2))]
      gcongr
      exact sine_error ha
    _ ≤ 20 * (t - s) ^ 2 := by
      rw [h2]
      have : 4 * (t ^ 2 - s ^ 2) ^ 2 / t ^ 2 ≤ 16 * (t - s) ^ 2 := by
        apply (div_le_iff₀ (by positivity : 0 < t ^ 2)).mpr
        linarith only [h3]
      linarith only [this, h4]

/- Use one state coordinate and a planar driver. The diffusion acts in
   the tangential direction. Its amplitude vanishes along the constant
   solution u and equals 2t⁴ along X. -/
def e (i : Fin 2) : E 2 := EuclideanSpace.single i 1
def u : E 1 := EuclideanSpace.single 0 1
def P (i : Fin 2) : MatrixMap 1 2 := (EuclideanSpace.proj i).smulRight u

def W (t : ℝ) : E 2 :=
  (t ^ 2 * cos (angle t)) • e 0 + (t ^ 2 * sin (angle t)) • e 1

def cap (t : ℝ) (x : E 1) := min (max (x 0 - 1) 0) (t ^ 4)

def σ (t : ℝ) (x : E 1) : MatrixMap 1 2 :=
  (2 * cap t x * sin (angle t)) • P 0 - (2 * cap t x * cos (angle t)) • P 1

def X (t : ℝ) : E 1 := (1 + t ^ 4) • u
def J (t : ℝ) : E 1 := t ^ 4 • u

lemma norm_u : ‖u‖ = 1 := by simp [u]

lemma norm_e (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

lemma norm_P (i : Fin 2) : ‖P i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖v i • u‖ ≤ _
  rw [norm_smul, norm_u, one_mul, mul_one]
  exact PiLp.norm_apply_le _ _

lemma u_apply (i : Fin 1) : u i = 1 := by
  simp [u, Subsingleton.elim i (0 : Fin 1)]

lemma cap_X (s : ℝ) : cap s (X s) = s ^ 4 := by
  simp [cap, X, u_apply, max_eq_left (show 0 ≤ s ^ 4 by positivity)]

lemma P0W (t : ℝ) : P 0 (W t) = (t ^ 2 * cos (angle t)) • u := by
  change (W t 0) • u = _
  simp [W, e]

lemma P1W (t : ℝ) : P 1 (W t) = (t ^ 2 * sin (angle t)) • u := by
  change (W t 1) • u = _
  simp [W, e]

lemma left_increment (s t : ℝ) :
    σ s (X s) (W t - W s) = (2 * s ^ 4 * t ^ 2 * sin (angle s - angle t)) • u := by
  simp only [σ, cap_X, sub_apply, smul_apply,
    map_sub, P0W, P1W, ← sub_smul, smul_smul, Real.sin_sub]
  congr 1
  ring

lemma step_norm {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ‖σ s (X s) (W t - W s) - (J t - J s)‖ ≤ 20 * (t - s) ^ 2 := by
  rw [left_increment, J, J, ← sub_smul, ← sub_smul, norm_smul, norm_u, mul_one, Real.norm_eq_abs]
  exact step hs hst ht

/- Induct on the number of subintervals, keeping the error proportional
   to the length of the prefix already integrated. -/
lemma accumulated (δ : ℝ) (p : ℕ → ℝ) (hp : p 0 = 0)
    (n : ℕ) (hn : p n ≤ 1)
    (hm : ∀ i < n, p i < p (i + 1) ∧ p (i + 1) - p i < δ) :
    0 ≤ p n ∧
    ‖(∑ i ∈ Finset.range n, σ (p i) (X (p i)) (W (p (i + 1)) - W (p i))) - J (p n)‖
      ≤ 20 * δ * p n := by
  induction n with
  | zero => simp [hp, J]
  | succ n ih =>
    obtain ⟨hstep, hδ⟩ := hm n (Nat.lt_succ_self _)
    obtain ⟨h0, hprev⟩ := ih (hstep.le.trans hn) (fun i hi => hm i (Nat.lt_succ_of_lt hi))
    refine ⟨h0.trans hstep.le, ?_⟩
    have rearrange (a b c : E 1) : a + b - c = a - J (p n) + (b - (c - J (p n))) := by
      abel
    rw [Finset.sum_range_succ, rearrange]
    apply (norm_add_le _ _).trans
    apply (add_le_add hprev (step_norm h0 hstep hn)).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hstep.le) (sub_nonneg.mpr hδ.le)]

lemma young {t : ℝ} (ht : t ≤ 1) :
    HasYoungIntegral (fun s => σ s (X s)) W t (J t) := by
  intro ε hε
  refine ⟨ε / 40, by positivity, ?_⟩
  intro n p hp hpt hm
  have h := (accumulated (ε / 40) p hp n (by rwa [hpt]) hm).2
  rw [hpt] at h
  exact h.trans_lt (by nlinarith)

lemma square_gap {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1) :
    t ^ 2 - s ^ 2 ≤ 2 * (t - s) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ 2 - t - s by linarith)]

lemma fourth_gap {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |t ^ 4 - s ^ 4| ≤ 4 * (t - s) := by
  have ht0 := hs.trans hst
  rw [abs_of_nonneg (sub_nonneg.mpr (by gcongr : s ^ 4 ≤ t ^ 4))]
  have h : t ^ 2 + s ^ 2 ≤ 2 := by
    nlinarith [pow_le_one₀ hs (hst.trans ht) (n := 2), pow_le_one₀ ht0 ht (n := 2)]
  have h' : 0 ≤ t ^ 2 - s ^ 2 := sub_nonneg.mpr (by gcongr)
  nlinarith only [square_gap hst ht, mul_nonneg h' (sub_nonneg.mpr h)]

lemma gap_rpow {s t a : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (ha : a ≤ 1) :
    t - s ≤ (t - s) ^ a := by
  simpa using Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hst)
    (show t - s ≤ 1 by linarith) ha

lemma oscillation (f : ℝ → ℝ) (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    s ^ 2 * |f (angle t) - f (angle s)| * t ≤ 2 * (t - s) := by
  have ht := hs.trans_lt hst
  rcases hs.eq_or_lt with rfl | hs
  · simp
    linarith
  have hg : 0 ≤ t ^ 2 - s ^ 2 := sub_nonneg.mpr (by gcongr)
  calc
    _ ≤ s ^ 2 * |angle t - angle s| * t := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hf _ _) (sq_nonneg s)) ht.le
    _ = (t ^ 2 - s ^ 2) / t := by
      rw [abs_sub_comm, angle_gap hs ht, abs_of_nonneg (by positivity)]
      field_simp
    _ ≤ 2 * (t - s) := by
      rw [div_le_iff₀ ht]
      nlinarith [sq_nonneg (t - s)]

/- For h = t - s, use boundedness of sine and cosine when t ≤ h^(1/3).
   Above that scale, the oscillation estimate gives a bound of 2h/t. -/
lemma component (f : ℝ → ℝ) (hf : ∀ a b, |f a - f b| ≤ |a - b|) (hb : ∀ a, |f a| ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    |t ^ 2 * f (angle t) - s ^ 2 * f (angle s)| ≤ 4 * (t - s) ^ (2 / 3 : ℝ) := by
  have h := sub_pos.mpr hst
  have ht0 := hs.trans_lt hst
  let r := (t - s) ^ (1 / 3 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : (t - s) ^ (2 / 3 : ℝ) * r = t - s := by
    unfold r
    rw [← Real.rpow_add h, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hr2 : r ^ 2 = (t - s) ^ (2 / 3 : ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast h.le]
    norm_num
  have hosc : s ^ 2 * |f (angle t) - f (angle s)| ≤ 2 * (t - s) ^ (2 / 3 : ℝ) := by
    rcases le_total t r with htr | hrt
    · have he : |f (angle t) - f (angle s)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hb (angle t), hb (angle s)])
      rw [← hr2, mul_comm (2 : ℝ)]
      gcongr
      exact hst.le.trans htr
    · apply le_of_mul_le_mul_right _ hr
      rw [mul_assoc (2 : ℝ), hr1]
      exact (mul_le_mul_of_nonneg_left hrt (by positivity)).trans (oscillation f hf hs hst)
  have hsq : 0 ≤ t ^ 2 - s ^ 2 := sub_nonneg.mpr (by gcongr)
  calc
    _ = |(t ^ 2 - s ^ 2) * f (angle t) + s ^ 2 * (f (angle t) - f (angle s))| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg hsq, abs_of_nonneg (sq_nonneg s)]
      have hfirst := mul_le_of_le_one_right hsq (hb (angle t))
      linarith only [hfirst, hosc, square_gap hst.le ht,
        gap_rpow hs hst ht (show (2 / 3 : ℝ) ≤ 1 by norm_num)])

lemma ordered_holder {d : ℕ} {f : ℝ → E d} {a C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ‖f t - f s‖ ≤ C * (t - s) ^ a) :
    IsHolderPath 1 a f := by
  refine ⟨C, hc, ?_⟩
  intro s hs t ht
  rcases lt_trichotomy s t with h | rfl | h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hf s t hs.1 h ht.2
  · rw [sub_self, norm_zero]
    positivity
  · rw [norm_sub_rev, abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    exact hf t s ht.1 h hs.2

lemma W_holder : IsHolderPath 1 (2 / 3) W := by
  apply ordered_holder (C := 8) (by norm_num)
  intro s t hs hst ht
  unfold W
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, norm_e, norm_e, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith only [component cos Real.abs_cos_sub_cos_le Real.abs_cos_le_one hs hst ht,
    component sin Real.abs_sin_sub_sin_le Real.abs_sin_le_one hs hst ht]

lemma X_holder : IsHolderPath 1 (3 / 5) X := by
  apply ordered_holder (C := 4) (by norm_num)
  intro s t hs hst ht
  unfold X
  rw [← sub_smul, add_sub_add_left_eq_sub, norm_smul, norm_u, mul_one, Real.norm_eq_abs]
  exact (fourth_gap hs hst.le ht).trans
    (mul_le_mul_of_nonneg_left (gap_rpow hs hst ht (by norm_num)) (by norm_num))

lemma cap_bounds (t : ℝ) (x : E 1) : 0 ≤ cap t x ∧ cap t x ≤ t ^ 4 :=
  ⟨le_min (le_max_right _ _) (by positivity), min_le_right _ _⟩

lemma min_lip (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  simp only [min_def, abs_sub_le_iff]
  split_ifs <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

lemma cap_space (t : ℝ) (x y : E 1) : |cap t x - cap t y| ≤ ‖x - y‖ := by
  apply (min_lip _ _ _).trans
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_right]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0

lemma cap_time {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (x : E 1) :
    |cap t x - cap s x| ≤ 4 * (t - s) := by
  unfold cap
  rw [min_comm _ (t ^ 4), min_comm _ (s ^ 4)]
  exact (min_lip _ _ _).trans (fourth_gap hs hst ht)

lemma norm_mix (a b : ℝ) : ‖a • P 0 - b • P 1‖ ≤ |a| + |b| := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg a) (norm_P 0))
    (mul_le_of_le_one_right (abs_nonneg b) (norm_P 1))

lemma P_sub (a b : ℝ) (i : Fin 2) : a • P i - b • P i = (a - b) • P i := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply, smul_apply, sub_smul]

lemma zero_P (i : Fin 2) : (0 : ℝ) • P i = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp

lemma sigma_space (t : ℝ) (x y : E 1) : ‖σ t x - σ t y‖ ≤ 24 * ‖x - y‖ := by
  unfold σ
  rw [sub_sub_sub_comm, P_sub, P_sub, ← sub_mul, ← sub_mul, ← mul_sub]
  apply (norm_mix _ _).trans
  rw [abs_mul, abs_mul (2 * (cap t x - cap t y)) (cos _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : 0 ≤ 2 * |cap t x - cap t y| := by positivity
  linarith only [cap_space t x y, norm_nonneg (x - y),
    mul_le_of_le_one_right h (Real.abs_sin_le_one (angle t)),
    mul_le_of_le_one_right h (Real.abs_cos_le_one (angle t))]

/- The stronger factor s⁴ in the diffusion absorbs the same oscillation,
   giving Lipschitz continuity in time uniformly in the state. -/
lemma sigma_part (f : ℝ → ℝ) (hf : ∀ a b, |f a - f b| ≤ |a - b|) (hb : ∀ a, |f a| ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (x : E 1) :
    |2 * cap t x * f (angle t) - 2 * cap s x * f (angle s)| ≤ 12 * (t - s) := by
  have hst2 : s ^ 2 ≤ t := by nlinarith
  have hc : cap s x ≤ s ^ 2 * t := by
    apply (cap_bounds s x).2.trans
    rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hst2 (sq_nonneg s)
  have hosc : cap s x * |f (angle t) - f (angle s)| ≤ 2 * (t - s) := by
    apply (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
    rw [mul_right_comm]
    exact oscillation f hf hs hst
  have hd := mul_le_of_le_one_right (abs_nonneg (cap t x - cap s x)) (hb (angle t))
  calc
    _ = |2 * ((cap t x - cap s x) * f (angle t) + cap s x * (f (angle t) - f (angle s)))| := by
      congr 1
      ring
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (cap_bounds s x).1]
      linarith only [hd, hosc, cap_time hs hst.le ht x]

lemma sigma_time_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (x : E 1) :
    ‖σ t x - σ s x‖ ≤ 24 * (t - s) := by
  unfold σ
  rw [sub_sub_sub_comm, P_sub, P_sub]
  apply (norm_mix _ _).trans
  linarith only [sigma_part cos Real.abs_cos_sub_cos_le Real.abs_cos_le_one hs hst ht x,
    sigma_part sin Real.abs_sin_sub_sin_le Real.abs_sin_le_one hs hst ht x]

lemma sigma_time (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (x : E 1) : ‖σ t x - σ s x‖ ≤ 24 * |t - s| ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  rcases lt_trichotomy s t with h | rfl | h
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact sigma_time_lt hs.1 h ht.2 x
  · simp
  · rw [norm_sub_rev, abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    exact sigma_time_lt ht.1 h hs.2 x

lemma sigma_zero (x : E 1) : σ 0 x = 0 := by
  have hc : cap 0 x = 0 := le_antisymm ((cap_bounds 0 x).2.trans (by norm_num)) (cap_bounds 0 x).1
  simp [σ, hc, zero_P]

lemma sigma_measurable :
    Measurable (fun p : Icc (0 : ℝ) 1 × E 1 => σ p.1 p.2) := by
  have h : Measurable (fun x : E 1 => x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable
  unfold σ cap angle
  fun_prop

lemma admissible : Admissible 1 1 24 (fun _ _ => 0) σ := by
  refine ⟨measurable_const, sigma_measurable, ⟨24, ?_⟩, ?_, fun t _ => sigma_space t, sigma_time⟩
  · intro t ht x
    have h := sigma_time 0 (by simp) t ht x
    rw [sigma_zero, sub_zero, sub_zero, abs_of_nonneg ht.1, Real.rpow_one] at h
    exact ⟨by norm_num, h.trans (by linarith [ht.2])⟩
  · intro t ht x y
    simp

/- Both candidate paths remain positive, so their regulators vanish. -/
lemma regulator {z : ℝ → E 1} (hz : ∀ s i, 0 ≤ z s i) (t : ℝ) (ht : 0 ≤ t) (i : Fin 1) :
    IsLUB ((fun s => max 0 (-(z s i))) '' Icc 0 t) ((0 : E 1) i) := by
  have h (s : ℝ) : max 0 (-(z s i)) = 0 := max_eq_left (neg_nonpos.mpr (hz s i))
  have he : ((fun s => max 0 (-(z s i))) '' Icc 0 t) = {0} := by
    ext a
    constructor
    · rintro ⟨s, _, rfl⟩
      exact h s
    · rintro rfl
      exact ⟨0, ⟨le_rfl, ht⟩, h 0⟩
  rw [he]
  exact isLUB_singleton

lemma constant_solution : IsSolution 1 (3 / 5) u (fun _ _ => 0) σ W (fun _ => u) := by
  refine ⟨⟨0, le_rfl, by simp⟩, fun _ => 0, fun _ => u, fun _ => 0, ?_⟩
  intro t ht
  refine ⟨?_, by simp, regulator (z := fun _ => u) (by simp [u_apply]) t ht.1, by simp⟩
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro n p _ _ _
  have hσ (s : ℝ) : σ s u = 0 := by
    have hc : cap s u = 0 := by
      simp [cap, u_apply, min_eq_left (show 0 ≤ s ^ 4 by positivity)]
    simp [σ, hc, zero_P]
  simpa [hσ] using hε

lemma other_solution : IsSolution 1 (3 / 5) u (fun _ _ => 0) σ W X := by
  refine ⟨X_holder, J, X, fun _ => 0, ?_⟩
  intro t ht
  refine ⟨young ht.2, ?_, regulator (z := X) ?_ t ht.1, by simp⟩
  · simp [X, J, add_smul]
  · intro s i
    simp [X, u_apply]
    positivity

end Spiral

end

open Spiral

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277384.main) := by
  intro uniqueness
  have h := uniqueness 1 2 (by decide) (by decide) 1 (3 / 5) (2 / 3) 1 24
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    u (by simp [u_apply]) (fun _ _ => 0) σ admissible W (by simp [W]) W_holder
    (fun _ => u) X constant_solution other_solution
  have he : u = X 1 := h (show (1 : ℝ) ∈ Icc 0 1 by simp)
  have hc := congrArg (fun v : E 1 => v 0) he
  norm_num [X, u_apply] at hc

