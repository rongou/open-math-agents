import OMAStatements.S_mo_452987

open Filter Metric Set
open scoped Topology

namespace OMA.S_mo_452987

private lemma norm_exp_mul_I_le (z : ℂ) :
    ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    (z * Complex.I).re ≤ ‖z * Complex.I‖ := Complex.re_le_norm _
    _ = ‖z‖ := by rw [norm_mul, Complex.norm_I, mul_one]

private lemma norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [← Complex.two_cos, norm_mul, Complex.norm_two] at h
  have hn := norm_exp_mul_I_le (-z)
  rw [norm_neg] at hn
  linarith [norm_exp_mul_I_le z]

private lemma norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  have hs := congrArg norm (Complex.two_sin (x := z))
  rw [norm_mul, Complex.norm_two, norm_mul _ Complex.I, Complex.norm_I, mul_one] at hs
  have hn := norm_exp_mul_I_le (-z)
  rw [norm_neg] at hn
  linarith [norm_exp_mul_I_le z]

private noncomputable def majorant (r E : ℝ) (n : ℕ) : ℝ :=
  (2 * ((n + 1 : ℕ) : ℝ) ^ 2) * (r ^ (exponent n - 1) * E ^ (n + 1))

/-- Quadratic nome decay absorbs exponential growth in the complex argument. -/
private lemma summable_majorant {r E : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (hE : 0 ≤ E) :
    Summable (majorant r E) := by
  have ht : Tendsto (fun n : ℕ => r ^ n * E) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr).mul_const E
  have he : ∀ᶠ n : ℕ in atTop, r ^ n * E ≤ (1 : ℝ) / 2 :=
    ht.eventually (eventually_le_nhds (by norm_num))
  have hgeom : Summable (fun n : ℕ => (n : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  have hdom := (hgeom.comp_injective Nat.succ_injective).mul_left (4 * E)
  refine hdom.of_norm_bounded_eventually_nat ?_
  filter_upwards [he] with n hn
  have hpow : (n + 1) * n ≤ exponent n - 1 := by
    unfold exponent
    rw [show (n + 1) ^ 2 = (n + 1) * n + (n + 1) by ring]
    omega
  have hrpow : r ^ (exponent n - 1) ≤ r ^ ((n + 1) * n) :=
    pow_le_pow_of_le_one hr₀ hr.le hpow
  have hsmall : r ^ (n + 1) * E ≤ (1 : ℝ) / 2 := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hr₀ _) hr.le) hE).trans hn
  have hb : r ^ (exponent n - 1) * E ^ (n + 1) ≤ E * ((1 : ℝ) / 2) ^ n := by
    calc
      _ ≤ r ^ ((n + 1) * n) * E ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hrpow (pow_nonneg hE _)
      _ = E * (r ^ (n + 1) * E) ^ n := by rw [pow_mul, mul_pow, pow_succ E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr₀ _) hE) hsmall _) hE
  rw [Real.norm_of_nonneg (by unfold majorant; positivity)]
  change majorant r E n ≤ 4 * E * (((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 2) ^ (n + 1))
  calc
    _ ≤ (2 * ((n + 1 : ℕ) : ℝ) ^ 2) * (E * ((1 : ℝ) / 2) ^ n) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [pow_succ]; ring

private lemma term_bounds {v q : ℂ} {r R : ℝ} (hq : ‖q‖ ≤ r) (hr : r ≤ 1) (hv : ‖v‖ ≤ R)
    (n : ℕ) :
    ‖thetaTerm v q n‖ ≤ majorant r (Real.exp (2 * R)) n ∧
    ‖vTerm v q n‖ ≤ majorant r (Real.exp (2 * R)) n ∧
    ‖qTerm v q n‖ ≤ majorant r (Real.exp (2 * R)) n := by
  have hangle : Real.exp ‖angle v n‖ ≤ Real.exp (2 * R) ^ (n + 1) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [angle, norm_mul, norm_mul, Complex.norm_two, Complex.norm_natCast]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)]
  have hc := (norm_cos_le_exp (angle v n)).trans hangle
  have hs := (norm_sin_le_exp (angle v n)).trans hangle
  have hr₀ : 0 ≤ r := (norm_nonneg q).trans hq
  have hqpow (k : ℕ) : ‖q‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) hq _
  have hpow : ‖q‖ ^ exponent n ≤ r ^ (exponent n - 1) :=
    (hqpow _).trans (pow_le_pow_of_le_one hr₀ hr (Nat.sub_le _ _))
  have hm : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaTerm, norm_mul, norm_pow, majorant]
    exact (mul_le_mul hpow hc (norm_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (by nlinarith))
  · rw [vTerm, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_two,
      Complex.norm_natCast, norm_pow, majorant, mul_assoc]
    exact mul_le_mul (by linarith) (mul_le_mul hpow hs (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
  · rw [qTerm, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, majorant, mul_assoc]
    have he : (exponent n : ℝ) = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      simp [exponent]
    rw [he]
    exact mul_le_mul (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
      (mul_le_mul (hqpow _) hc (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)

private lemma hasDerivAt_thetaTerm_v (v q : ℂ) (n : ℕ) :
    HasDerivAt (fun w => thetaTerm w q n) (vTerm v q n) v := by
  have ha : HasDerivAt (fun w => angle w n) (2 * ((n + 1 : ℕ) : ℂ)) v := by
    simpa [angle] using (hasDerivAt_id v).const_mul (2 * ((n + 1 : ℕ) : ℂ))
  rw [show vTerm v q n =
    q ^ exponent n * (-Complex.sin (angle v n) * (2 * ((n + 1 : ℕ) : ℂ))) by
    unfold vTerm
    ring]
  exact ha.ccos.const_mul (q ^ exponent n)

private lemma hasDerivAt_thetaTerm_q (v q : ℂ) (n : ℕ) :
    HasDerivAt (fun w => thetaTerm v w n) (qTerm v q n) q := by
  exact (hasDerivAt_pow (exponent n) q).mul_const (Complex.cos (angle v n))

end OMA.S_mo_452987

open OMA.S_mo_452987 in
theorem OMA.solution : type_of% @OMA.S_mo_452987.main := by
  intro v q C hq _
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  have hr₀ : 0 ≤ r := (norm_nonneg q).trans hqr.le
  let R := ‖v‖ + 1
  have hvR : ‖v‖ < R := by dsimp [R]; linarith
  let u := majorant r (Real.exp (2 * R))
  have hu : Summable u := summable_majorant hr₀ hr (Real.exp_pos _).le
  have hb (n : ℕ) := term_bounds hqr.le hr.le hvR.le n
  have ht : Summable (fun n => thetaTerm v q n) := hu.of_norm_bounded fun n => (hb n).1
  have hdv : HasDerivAt (fun w => ∑' n, thetaTerm w q n) (∑' n, vTerm v q n) v := by
    have hv : v ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_zero_right] using hvR
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n w _ => hasDerivAt_thetaTerm_v w q n) ?_ hv ht hv
    intro n w hw
    have hw' : ‖w‖ ≤ R := (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < R).le
    exact (term_bounds hqr.le hr.le hw' n).2.1
  have hdq : HasDerivAt (fun w => ∑' n, thetaTerm v w n) (∑' n, qTerm v q n) q := by
    have hq' : q ∈ ball (0 : ℂ) r := by simpa [mem_ball, dist_zero_right] using hqr
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected
      (fun n w _ => hasDerivAt_thetaTerm_q v w n) ?_ hq' ht hq'
    intro n w hw
    have hw' : ‖w‖ ≤ r := (by simpa [mem_ball, dist_zero_right] using hw : ‖w‖ < r).le
    exact (term_bounds hw' hr.le hvR.le n).2.2
  have ev : deriv (fun w => theta w q) v = 2 * ∑' n, vTerm v q n :=
    ((hdv.const_mul 2).const_add 1).deriv
  have eq : deriv (theta v) q = 2 * ∑' n, qTerm v q n :=
    ((hdq.const_mul 2).const_add 1).deriv
  refine ⟨hu.of_nonneg_of_le (fun n => norm_nonneg _) fun n => (hb n).1,
    hu.of_nonneg_of_le (fun n => norm_nonneg _) fun n => (hb n).2.1,
    hu.of_nonneg_of_le (fun n => norm_nonneg _) fun n => (hb n).2.2, ?_⟩
  simp only [ev, eq, and_self]
