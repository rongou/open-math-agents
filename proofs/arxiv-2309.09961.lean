import OMAStatements.S_arxiv_2309_09961

namespace OMA.Fab

open OMA.S_arxiv_2309_09961 MeasureTheory
open scoped RealInnerProductSpace

noncomputable def g (s y : ℝ) : ℝ := max (-s) (min s y)

lemma g_cont (s : ℝ) : Continuous (g s) := by unfold g; fun_prop

lemma g_lip (s u v : ℝ) : |g s u - g s v| ≤ |u - v| := by
  have h : LipschitzWith 1 (g s) := (LipschitzWith.id.const_min s).const_max (-s)
  simpa [Real.dist_eq] using h.dist_le_mul u v

lemma g_mono (s : ℝ) : Monotone (g s) := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma g_of_le {s y : ℝ} (hs : 0 ≤ s) (h : y ≤ -s) : g s y = -s := by
  unfold g; rw [min_eq_right (by linarith), max_eq_left h]

lemma g_of_ge {s y : ℝ} (hs : 0 ≤ s) (h : s ≤ y) : g s y = s := by
  unfold g; rw [min_eq_left h, max_eq_right (by linarith)]

lemma g_of_mem {s y : ℝ} (h1 : -s ≤ y) (h2 : y ≤ s) : g s y = y := by
  unfold g; rw [min_eq_right h2, max_eq_right h1]

lemma g_odd {s : ℝ} (hs : 0 ≤ s) (y : ℝ) : g s (-y) = -g s y := by
  rcases le_total y (-s) with h | h
  · rw [g_of_le hs h, g_of_ge hs (by linarith)]; ring
  · rcases le_total y s with h' | h'
    · rw [g_of_mem h h', g_of_mem (by linarith) (by linarith)]
    · rw [g_of_ge hs h', g_of_le hs (by linarith)]

lemma g_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ g s t :=
  le_max_of_le_right (le_min hs ht)

noncomputable def H (s y : ℝ) : ℝ := ∫ t in (0:ℝ)..y, g s t

lemma H_deriv (s y : ℝ) : HasDerivAt (H s) (g s y) y :=
  ((g_cont s).integral_hasStrictDerivAt 0 y).hasDerivAt

lemma H_zero (s : ℝ) : H s 0 = 0 := by simp [H]

lemma H_even {s : ℝ} (hs : 0 ≤ s) (y : ℝ) : H s (-y) = H s y := by
  unfold H
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := y) (g s)
  simp_rw [g_odd hs] at h
  rw [intervalIntegral.integral_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm, ← h, neg_neg]

lemma H_mono {s u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (huv : u ≤ v) : H s u ≤ H s v := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (g s) volume a b :=
    fun a b => (g_cont s).intervalIntegrable a b
  have h1 := intervalIntegral.integral_interval_sub_left (hi 0 v) (hi 0 u)
  have h2 : 0 ≤ ∫ t in u..v, g s t :=
    intervalIntegral.integral_nonneg huv (fun t ht => g_nonneg hs (le_trans hu ht.1))
  unfold H; linarith

lemma H_abs {s y : ℝ} (hs : 0 ≤ s) (hy : 1 ≤ |y|) : H s 1 ≤ H s y := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy; exact H_mono hs zero_le_one hy
  · rw [abs_of_nonpos h] at hy
    rw [← H_even hs y]; exact H_mono hs zero_le_one hy

lemma H_pos {s : ℝ} (hs : 0 < s) : 0 < H s 1 := by
  unfold H
  exact intervalIntegral.intervalIntegral_pos_of_pos_on ((g_cont s).intervalIntegrable 0 1)
    (fun x hx => lt_max_of_lt_right (lt_min hs hx.1)) zero_lt_one

noncomputable def e : E 1 := EuclideanSpace.single 0 1

lemma e_norm : ‖e‖ = 1 := by simp [e]

lemma e_self : ⟪e, e⟫ = (1:ℝ) := by
  rw [real_inner_self_eq_norm_sq, e_norm]; norm_num

noncomputable def f (s : ℝ) : E 1 → ℝ := fun x => H s ⟪e, x⟫

lemma f_fderiv (s : ℝ) (x : E 1) : HasFDerivAt (f s) (g s ⟪e, x⟫ • innerSL ℝ e) x := by
  have h1 : HasFDerivAt (fun x : E 1 => (innerSL ℝ e) x) (innerSL ℝ e) x := (innerSL ℝ e).hasFDerivAt
  have h2 : HasDerivAt (H s) (g s ((innerSL ℝ e) x)) ((innerSL ℝ e) x) := H_deriv s _
  exact h2.comp_hasFDerivAt x h1

lemma f_grad (s : ℝ) (x : E 1) : gradient (f s) x = g s ⟪e, x⟫ • e := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.congr_fderiv (f_fderiv s x) ?_
  ext y; simp [inner_smul_left]

lemma f_smooth (s : ℝ) : IsSmoothConvex 1 (f s) := by
  refine ⟨?_, fun x => (f_fderiv s x).differentiableAt, fun x y => ?_⟩
  · have hd : deriv (H s) = g s := funext fun y => (H_deriv s y).deriv
    have hH : ConvexOn ℝ Set.univ (H s) :=
      Monotone.convexOn_univ_of_deriv (fun y => (H_deriv s y).differentiableAt)
        (by rw [hd]; exact g_mono s)
    exact hH.comp_linearMap (innerSL ℝ e).toLinearMap
  · rw [f_grad, f_grad, ← sub_smul, norm_smul, e_norm, mul_one, one_mul, Real.norm_eq_abs]
    refine le_trans (g_lip s _ _) ?_
    rw [← inner_sub_right]
    have := abs_real_inner_le_norm e (x - y)
    rwa [e_norm, one_mul] at this

noncomputable def Y {t : ℕ} (h : Fin t → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if hk : k < t then Y h s k - h ⟨k, hk⟩ * g s (Y h s k) else Y h s k

lemma gd_eq {t : ℕ} (h : Fin t → ℝ) (s : ℝ) (k : ℕ) :
    gdIter (f s) 1 h e k = Y h s k • e := by
  induction k with
  | zero => simp [gdIter, Y]
  | succ k ih =>
    by_cases hk : k < t
    · simp only [gdIter, Y, hk, dite_true, ih, f_grad, inner_smul_right, e_self, mul_one, div_one]
      rw [smul_smul, ← sub_smul]
    · simp only [gdIter, Y, hk, dite_false, ih]

lemma key {t : ℕ} (h : Fin t → ℝ) (s : ℝ) (hs : 0 < s) (hst : Straightforward h)
    (hsum : 0 < ∑ i, h i) : |Y h s t| < 1 := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨Δ, hΔ, hS⟩ := hst
  have hδ := H_pos hs
  have hD1 : (1:ℝ) ≤ 1 + H s 1 / Δ := by have := div_nonneg hδ.le hΔ.le; linarith
  have hDpos : (0:ℝ) < 1 + H s 1 / Δ := by linarith
  have hδle : H s 1 ≤ 1 * (1 + H s 1 / Δ) ^ 2 * Δ := by
    have h1 : H s 1 / Δ ≤ (1 + H s 1 / Δ) ^ 2 := by nlinarith [div_nonneg hδ.le hΔ.le]
    calc H s 1 = H s 1 / Δ * Δ := (div_mul_cancel₀ _ hΔ.ne').symm
      _ ≤ (1 + H s 1 / Δ) ^ 2 * Δ := mul_le_mul_of_nonneg_right h1 hΔ.le
      _ = 1 * (1 + H s 1 / Δ) ^ 2 * Δ := by ring
  have hf0 : f s 0 = 0 := by simp [f, H_zero]
  have hfe : f s e = H s 1 := by simp only [f, e_self]
  have hg0 : gradient (f s) 0 = 0 := by
    rw [f_grad]; simp [g_of_mem (by linarith : -s ≤ (0:ℝ)) hs.le]
  have := hS 1 (1 + H s 1 / Δ) one_pos hDpos (H s 1) ⟨hδ.le, hδle⟩ 1 (f s) e 0 (f_smooth s)
    (by simpa [e_norm] using hD1) (by rw [hf0, hfe]; simp) hg0
  rw [gd_eq, hf0] at this
  have hfy : f s (Y h s t • e) = H s (Y h s t) := by simp only [f, inner_smul_right, e_self, mul_one]
  rw [hfy] at this
  have h1 := H_abs hs.le hge
  have h2 : 0 < (∑ i, h i) / (1 * (1 + H s 1 / Δ) ^ 2) * H s 1 ^ 2 := by positivity
  linarith

lemma Y1 (h : Fin 1 → ℝ) (s : ℝ) : Y h s 1 = 1 - h 0 * g s 1 := by simp [Y]

lemma Y3 (a b s y1 y2 : ℝ) (h1 : y1 = 1 - a * g s 1) (h2 : y2 = y1 - b * g s y1) :
    Y ![a, b, a] s 3 = y2 - a * g s y2 := by
  subst h2; subst h1; simp [Y]

lemma part1 (h : Fin 1 → ℝ) (hst : Straightforward h) : ∑ i, h i < 2 := by
  by_contra hc
  rw [not_lt] at hc
  have hsum : ∑ i, h i = h 0 := by simp
  have K := key h 1 one_pos hst (by linarith)
  rw [Y1, g_of_mem (by norm_num) le_rfl, abs_lt] at K
  linarith [K.1]

lemma part2 (a b : ℝ) (hst : Straightforward ![a, b, a]) : 2 * a + b < 8 := by
  by_contra hc
  rw [not_lt] at hc
  have hsum : ∑ i, (![a, b, a] : Fin 3 → ℝ) i = a + b + a := by simp [Fin.sum_univ_three]
  have K : ∀ s : ℝ, 0 < s → |Y ![a, b, a] s 3| < 1 := fun s hs => key _ s hs hst (by linarith)
  by_cases hA : 1 ≤ (1 - a) ^ 2 * |1 - b|
  · have p1 := abs_nonneg (1 - a)
    have p2 := abs_nonneg ((1 - a) * (1 - b))
    have K1 := K (1 + |1 - a| + |(1 - a) * (1 - b)|) (by linarith)
    rw [Y3 a b _ (1 - a) ((1 - a) * (1 - b))
      (by rw [g_of_mem (by linarith) (by linarith)]; ring)
      (by rw [g_of_mem (by linarith [neg_abs_le (1 - a)]) (by linarith [le_abs_self (1 - a)])]; ring),
      g_of_mem (by linarith [neg_abs_le ((1 - a) * (1 - b))])
        (by linarith [le_abs_self ((1 - a) * (1 - b))])] at K1
    have e3 : (1 - a) * (1 - b) - a * ((1 - a) * (1 - b)) = (1 - a) ^ 2 * (1 - b) := by ring
    rw [e3, abs_mul, abs_of_nonneg (sq_nonneg _)] at K1
    linarith
  · rw [not_le] at hA
    have hsq := sq_nonneg (1 - a)
    have h1 : (1 - a) ^ 2 * (b - 1) < 1 := by
      have : b - 1 ≤ |1 - b| := by rw [abs_sub_comm]; exact le_abs_self _
      nlinarith [mul_le_mul_of_nonneg_left this hsq]
    have h2 : (1 - a) ^ 2 * (1 - b) < 1 := by
      have : 1 - b ≤ |1 - b| := le_abs_self _
      nlinarith [mul_le_mul_of_nonneg_left this hsq]
    have ha0 : 0 < a := by
      by_contra hn
      rw [not_lt] at hn
      have : (1:ℝ) ≤ (1 - a) ^ 2 := by nlinarith
      nlinarith
    by_cases hB : a ≤ 3 / 2
    · have hs : 0 < 1 / (a + 1) := by positivity
      have hs1 : 1 / (a + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hne : a + 1 ≠ 0 := by linarith
      have K1 := K (1 / (a + 1)) hs
      rw [Y3 a b _ (1 / (a + 1)) ((1 - b) * (1 / (a + 1)))
        (by rw [g_of_ge hs.le hs1]; field_simp; ring)
        (by rw [g_of_ge hs.le le_rfl]; ring),
        g_of_le hs.le (by nlinarith)] at K1
      have e3 : (1 - b) * (1 / (a + 1)) - a * -(1 / (a + 1)) = (1 + a - b) / (a + 1) := by
        field_simp
        ring
      rw [e3, abs_lt] at K1
      have := K1.1
      rw [lt_div_iff₀ (by linarith)] at this
      linarith
    · rw [not_le] at hB
      have hc0 : 0 < 2 * (a - 1) - 1 := by linarith
      have h3 : (a - 1) ^ 2 * (5 - 2 * (a - 1)) < 1 := by
        have : 5 - 2 * (a - 1) ≤ b - 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this hsq]
      have h4 : 0 < (a - 1) ^ 2 - 2 * (a - 1) - 1 := by
        by_contra hn
        rw [not_lt] at hn
        nlinarith [mul_nonneg hc0.le (neg_nonneg.mpr hn)]
      have h5 : 12 / 5 < a - 1 := by
        by_contra hn
        rw [not_lt] at hn
        nlinarith
      have h6 : 4 < (1 - a) ^ 2 := by nlinarith
      have hb1 : b < 5 / 4 := by nlinarith
      have hb0 : 0 ≤ b := by nlinarith
      have K1 := K 1 one_pos
      rw [Y3 a b 1 (1 - a) (1 - a + b)
        (by rw [g_of_mem (by norm_num) le_rfl]; ring)
        (by rw [g_of_le zero_le_one (by linarith)]; ring),
        g_of_le zero_le_one (by linarith), abs_lt] at K1
      linarith [K1.2]

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961.main :=
  ⟨OMA.Fab.part1, OMA.Fab.part2⟩
