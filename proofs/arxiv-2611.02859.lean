import OMAStatements.S_arxiv_2611_02859
import Mathlib

open Real Set

private lemma bound_aux (g : ℝ → ℝ) (h : (∃ M : ℝ, ∀ v, 0 ≤ v → g v ≤ M*v) ∨ (∃ C v₀ : ℝ, 0 < v₀ ∧ ∀ v, 0 < v → v ≤ v₀ → g v ≤ C*v*log (1/v))) : ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ y ≥ L, g (exp (-y)) < exp (-y) * (K*y) := by
  rcases h with ⟨M,h⟩ | ⟨C,v,hv,h⟩
  · refine ⟨|M|+1,1,by positivity,by norm_num,?_⟩
    intro y hy
    apply lt_of_le_of_lt (h _ (exp_pos _).le)
    rw [mul_comm M]; apply mul_lt_mul_of_pos_left _ (exp_pos _)
    nlinarith [abs_nonneg M, le_abs_self M, mul_nonneg (abs_nonneg M) (sub_nonneg.mpr hy)]
  · refine ⟨|C|+1,max 1 (-log v),by positivity,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
    intro y hy
    have h1 := (max_le_iff.mp hy).1
    have h2 := (max_le_iff.mp hy).2
    have hv' : exp (-y) ≤ v := by rw [← exp_log hv]; apply exp_le_exp.mpr; linarith
    apply lt_of_le_of_lt (h _ (exp_pos _) hv')
    rw [one_div, log_inv, log_exp, neg_neg, mul_comm C, mul_assoc]
    apply mul_lt_mul_of_pos_left _ (exp_pos _)
    apply mul_lt_mul_of_pos_right _ (by linarith : 0 < y); linarith [le_abs_self C]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02859.main := by
  intro g S hg hb hs hn he t ht
  obtain ⟨K,L,hK,hL,hb⟩ := bound_aux g hb
  let f := fun x : ℝ => g (S (max x 0))
  have hf : Continuous f := (hg.comp_continuous (hs.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)) (fun x => hn _ (le_max_right x 0)))
  have eqI (x : ℝ) (hx : 0 ≤ x) : S x = ∫ r in (0:ℝ)..x, f r := by
    rw [he x hx]; apply intervalIntegral.integral_congr; intro r hr; simp [f,max_eq_left ((uIcc_of_le hx ▸ hr).1)]
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt S (f x) (Ici x) x := by
    apply (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).hasDerivWithinAt.congr
    · intro y hy; exact eqI y (hx.trans hy)
    · exact eqI x hx
  apply le_antisymm _ (hn _ ht)
  by_contra! hp
  let A := max L (1-log (S t))
  have hA : 0 < A := lt_of_lt_of_le hL (le_max_left ..)
  let Y := fun x : ℝ => A * exp (K*(t-x))
  have dY (x : ℝ) : HasDerivAt Y (A * (exp (K*(t-x)) * (K*(0-1)))) x := (((((hasDerivAt_id x).const_sub t).const_mul K).exp).const_mul A) |>.congr_deriv (by simp [id])
  have dB (x : ℝ) : HasDerivAt (fun z => exp (-Y z)) (exp (-Y x)*(K*Y x)) x := ((dY x).neg.exp).congr_deriv (by dsimp [Y]; ring)
  have h0 : S 0 = 0 := by simpa using he 0 le_rfl
  have hh := image_le_of_deriv_right_lt_deriv_boundary (hs.mono (Icc_subset_Ici_self)) (fun x hx => hd x hx.1) (a := 0) (b := t) (by rw [h0]; exact (exp_pos _).le) dB (by
    intro x hx heq
    have hy : 1 ≤ exp (K*(t-x)) := Real.one_le_exp (by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hx.2.le)])
    have hly : L ≤ Y x := (le_max_left ..).trans (by dsimp [Y]; nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hy)])
    simpa [f,max_eq_left hx.1,heq] using hb (Y x) hly) (x := t) ⟨ht,le_rfl⟩
  simp [Y] at hh
  have hh' := Real.exp_le_exp.mp ((Real.exp_log hp).le.trans hh)
  have := le_max_right L (1-log (S t)); dsimp [A] at hh'; linarith
