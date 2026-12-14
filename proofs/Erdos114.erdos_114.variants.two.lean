import FormalConjectures.ErdosProblems.«114»

/-!
# The quadratic lemniscate
A shortened restructuring of the incumbent proof; the whole argument is the incumbent's.
Reused from the incumbent: reduction of a monic quadratic to the level set |z^2-c|=1 by
translation; length of that set = twice the variation of a square-root arc (Hausdorff measure
bounded above by variation via the natural parametrization, and below via chords and an
induction over partitions, with countable overlaps); bounding the variation by the maximum
modulus principle in a complex parameter after rotating each chord; the inner family
e^(it/2) sqrt(1+a e^(-it)) for |c|<=1 and the rationalized outer family for |c|>1; the
boundary parameters giving rotated copies of the lemniscate of z^2-1.
New here: the max-modulus step and the factor 2 are merged into one lemma, the boundary
rotation is stated only for unit c, large c uses a complex square root directly, and
several helper lemmas are inlined.
-/

open Set Metric Complex Polynomial MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace Erdos114Two

noncomputable abbrev J := Icc (-Real.pi) Real.pi
noncomputable abbrev ph := circleMap 0 1

def lv (c : ℂ) : Set ℂ := {z | ‖z ^ 2 - c‖ = 1}
noncomputable def len (c : ℂ) : ℝ≥0∞ := μH[1] (lv c)

lemma imVar {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    μH[1] (f '' Icc a b) ≤ eVariationOn f (Icc a b) := by
  by_cases h : BoundedVariationOn f (Icc a b)
  · have hl := h.locallyBoundedVariationOn
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    let A := variationOnFromTo f (Icc a b) a
    let g := naturalParameterization f (Icc a b) a
    have hu : HasUnitSpeedOn g (A '' Icc a b) := has_unit_speed_naturalParameterization f hl ha
    have hg : LipschitzOnWith 1 g (A '' Icc a b) := by
      intro x hx y hy
      wlog hxy : x ≤ y generalizing x y
      · rw [edist_comm, edist_comm x]
        exact this hy hx (by linarith)
      have H := eVariationOn.edist_le g (s := A '' Icc a b ∩ Icc x y) ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
      rw [hu hx hy] at H
      rw [edist_dist x y, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      simpa using H
    have hs : A '' Icc a b ⊆ Icc 0 (A b) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨variationOnFromTo.nonneg_of_le _ _ hx.1,
        variationOnFromTo.monotoneOn hl ha hx ⟨hab, le_rfl⟩ hx.2⟩
    have he : f '' Icc a b = g '' (A '' Icc a b) := by
      rw [image_image]
      exact image_congr fun x hx => (edist_eq_zero.mp
        (edist_naturalParameterization_eq_zero hl ha hx)).symm
    rw [he]
    calc μH[1] (g '' (A '' Icc a b)) ≤ μH[1] (A '' Icc a b) := by
          simpa using hg.hausdorffMeasure_image_le (d := 1) zero_le_one
      _ ≤ μH[1] (Icc 0 (A b)) := measure_mono hs
      _ = eVariationOn f (Icc a b) := by simpa [A, variationOnFromTo.eq_of_le _ _ hab, BoundedVariationOn] using h
  · simp_all [BoundedVariationOn]

lemma mAdd {S T : Set ℂ} (hT : IsCompact T) (h : (S ∩ T).Countable) :
    μH[1] S + μH[1] T = μH[1] (S ∪ T) := by
  have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
  exact (measure_union₀ hT.isClosed.measurableSet.nullMeasurableSet (h.measure_zero _)).symm

lemma chord {f : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (hf : ContinuousOn f (Icc x y)) :
    edist (f y) (f x) ≤ μH[1] (f '' Icc x y) := by
  have hd : LipschitzWith 1 (dist · (f x)) := LipschitzWith.dist_left _
  have hs : Icc 0 (dist (f y) (f x)) ⊆ (dist · (f x)) '' (f '' Icc x y) := by
    simpa [image_image, Function.comp_def] using
      intermediate_value_Icc hxy (hd.continuous.comp_continuousOn hf)
  simpa [edist_dist] using
    (measure_mono (μ := (μH[1] : Measure ℝ)) hs).trans (hd.hausdorffMeasure_image_le (d := 1) zero_le_one _)

lemma varIm {f : ℝ → ℂ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y → x = y ∨ f x = f b) :
    eVariationOn f (Icc a b) ≤ μH[1] (f '' Icc a b) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hm, hu⟩ => ?_
  have hsub (i j : ℕ) : Icc (u i) (u j) ⊆ Icc a b := Icc_subset_Icc (hu i).1 (hu j).2
  have H (n : ℕ) : ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤
      μH[1] (f '' Icc (u 0) (u n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hd : (f '' Icc (u 0) (u n) ∩ f '' Icc (u n) (u (n + 1))).Countable := by
        refine (show ({f (u n), f b} : Set ℂ).Countable by simp).mono ?_
        rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
        rcases he x (hsub _ _ hx) y (hsub _ _ hy) hyx.symm with rfl | heq
        · simp [le_antisymm hx.2 hy.1]
        · simp [heq]
      rw [Finset.sum_range_succ, ← Icc_union_Icc_eq_Icc (hm n.zero_le) (hm n.le_succ), image_union,
        ← mAdd (isCompact_Icc.image_of_continuousOn (hf.mono (hsub _ _))) hd]
      exact add_le_add ih (chord (hm n.le_succ) (hf.mono (hsub _ _)))
  exact (H n).trans (measure_mono (image_mono (hsub _ _)))


lemma phN (t : ℝ) : ‖ph t‖ = 1 := by simp [ph]

lemma phArg {w : ℂ} (hw : ‖w‖ = 1) : ph w.arg = w := by
  simpa [ph, circleMap_zero, hw] using norm_mul_exp_arg_mul_I w

lemma lenVar {f : ℝ → ℂ} {c : ℂ} (hf : ContinuousOn f J)
    (hs : ∀ t ∈ J, f t ^ 2 = c + ph t) : len c = 2 * eVariationOn f J := by
  let S := f '' J
  let T := (fun z : ℂ => -z) '' S
  have hlevel : lv c = S ∪ T := by
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · have ht : (z ^ 2 - c).arg ∈ J := ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
      have hsq : z ^ 2 = f (z ^ 2 - c).arg ^ 2 := by rw [hs _ ht, phArg (w := z ^ 2 - c) hz]; simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact .inl ⟨_, ht, h.symm⟩
      · exact .inr ⟨_, ⟨_, ht, rfl⟩, h.symm⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩) <;> simp [lv, hs _ ht]
  have hcases (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (h : f x ^ 2 = f y ^ 2) :
      x = y ∨ x = Real.pi ∨ y = Real.pi := by
    by_contra! H
    exact H.1 (injOn_circleMap_of_abs_sub_le' (c := 0) one_ne_zero (by linarith)
      ⟨hx.1, hx.2.lt_of_ne H.2.1⟩ ⟨hy.1, hy.2.lt_of_ne H.2.2⟩
      (add_left_cancel (by simpa only [hs _ hx, hs _ hy] using h)))
  have H : μH[1] S = eVariationOn f J := by
    refine le_antisymm (imVar (by linarith [Real.pi_pos]))
      (varIm hf fun x hx y hy h => ?_)
    rcases hcases x y hx hy (congrArg (· ^ 2) h) with hxy | rfl | rfl
    exacts [.inl hxy, .inr rfl, .inr h]
  have hd : (S ∩ T).Countable := by
    refine (show ({0, f Real.pi, -f Real.pi} : Set ℂ).Countable by simp).mono ?_
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨_, ⟨y, hy, rfl⟩, h⟩⟩
    rcases hcases x y hx hy (by rw [← h, neg_sq]) with rfl | rfl | rfl
    · simp [show f x = 0 by linear_combination -h / 2]
    · simp
    · simp [← h]
  have ht : IsCompact T := (isCompact_Icc.image_of_continuousOn hf).image continuous_neg
  have hn : μH[1] T = μH[1] S := isometry_neg.hausdorffMeasure_image (.inl zero_le_one) S
  rw [len, hlevel, ← mAdd ht hd, hn, H, two_mul]

lemma phHalf (t : ℝ) : ph (t / 2) ^ 2 = ph t := by
  rw [circleMap_zero_pow]
  norm_num
  congr 1
  ring


lemma lenUnit {z : ℂ} (hz : ‖z‖ = 1) : len z = len 1 := by
  let q : Circle := ⟨ph (z.arg / 2), mem_sphere_zero_iff_norm.mpr (phN _)⟩
  have hq : (q : ℂ) ^ 2 = z := (phHalf _).trans (phArg hz)
  have hS : lv 1 = (rotation q).toIsometryEquiv ⁻¹' lv z := by
    ext w
    change ‖w ^ 2 - 1‖ = 1 ↔ ‖(rotation q w) ^ 2 - z‖ = 1
    rw [rotation_apply, mul_pow, ← hq, ← mul_sub_one, norm_mul, norm_pow, Circle.norm_coe, one_pow,
      one_mul]
  rw [len, len, hS, IsometryEquiv.hausdorffMeasure_preimage]


abbrev dk := ball (0 : ℂ) 1

-- Rotate each chord by a constant so that the polygon length is the norm of a holomorphic sum.
lemma famLe {F : ℂ → ℝ → ℂ} {a c : ℂ} (ha : ‖a‖ ≤ 1)
    (hF : ∀ t, DiffContOnCl ℂ (fun z => F z t) dk)
    (hc : len c = 2 * eVariationOn (F a) J)
    (hb : ∀ z, ‖z‖ = 1 → len 1 = 2 * eVariationOn (F z) J) :
    len c ≤ len 1 := by
  have h1 : ‖(1 : ℂ)‖ = 1 := by simp
  rw [hc, hb 1 h1]
  gcongr
  have hb' (z : ℂ) (hz : ‖z‖ = 1) : eVariationOn (F z) J ≤ eVariationOn (F 1) J :=
    ((ENNReal.mul_right_inj two_ne_zero (by simp)).1 ((hb z hz).symm.trans (hb 1 h1))).le
  generalize eVariationOn (F 1) J = M at hb' ⊢
  by_cases hM : M = ∞
  · simp [hM]
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hm, hu⟩ => ?_
  let D (z : ℂ) (i : ℕ) := F z (u (i + 1)) - F z (u i)
  let w (i : ℕ) := conj (D a i) / (‖D a i‖ : ℂ)
  let G (z : ℂ) := ∑ i ∈ Finset.range n, w i * D z i
  have hw (i : ℕ) : w i * D a i = (‖D a i‖ : ℂ) := by
    by_cases h : D a i = 0
    · simp [w, h]
    dsimp only [w]
    rw [div_mul_eq_mul_div, mul_comm (conj _), mul_conj']
    field_simp [(ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]
  have hG : DiffContOnCl ℂ G dk := by
    have hd (i : ℕ) : DiffContOnCl ℂ (fun z => w i * D z i) dk :=
      (hF (u (i + 1))).sub (hF (u i)) |>.const_smul (w i)
    exact ⟨DifferentiableOn.fun_sum (fun i _ => (hd i).differentiableOn),
      continuousOn_finsetSum _ (fun i _ => (hd i).continuousOn)⟩
  have hsum (z : ℂ) :
      (∑ i ∈ Finset.range n, edist (F z (u (i + 1))) (F z (u i))) =
        ENNReal.ofReal (∑ i ∈ Finset.range n, ‖D z i‖) := by
    simp_rw [edist_dist, dist_eq_norm]
    exact (ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg (D z i)).symm
  have hGa : ‖G a‖ = ∑ i ∈ Finset.range n, ‖D a i‖ := by
    simp only [G, hw, ← ofReal_sum, norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [hsum, ← hGa, ENNReal.ofReal_le_iff_le_toReal hM]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0 : ℂ)) (r := 1)) hG
  · intro z hz
    have hz' : ‖z‖ = 1 := by
      simpa [dk, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] using hz
    have hle := (eVariationOn.sum_le (f := F z) (n := n) hm hu).trans (hb' z hz')
    rw [hsum, ENNReal.ofReal_le_iff_le_toReal hM] at hle
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans hle)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [w, norm_div] using div_self_le_one ‖D a i‖)
  · change a ∈ closure (ball (0 : ℂ) 1)
    rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]

lemma rtSq (z : ℂ) : Complex.sqrt z ^ 2 = z := by simp [Complex.sqrt]

lemma rtNe (z : ℂ) : Complex.sqrt z + 1 ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  rw [add_re, one_re, zero_re, Complex.sqrt, cpow_inv_two_re] at hh
  linarith [Real.sqrt_nonneg ((‖z‖ + z.re) / 2)]

lemma reB (a : ℂ) (t : ℝ) : 1 - ‖a‖ ≤ (1 + a * ph t).re := by
  have h := Complex.abs_re_le_norm (a * ph t)
  rw [norm_mul, phN, mul_one, abs_le] at h
  simpa [sub_eq_add_neg, add_re, one_re] using add_le_add_left h.1 (1 : ℝ)

noncomputable def rt (a : ℂ) (t : ℝ) := Complex.sqrt (1 + a * ph t)

lemma rtCont {a : ℂ} (ha : ‖a‖ ≤ 1) : Continuous (rt a) := by
  have h : Continuous (fun t => 1 + a * ph t) :=
    continuous_const.add (continuous_const.mul (continuous_circleMap 0 1))
  exact continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_sqrt (.inl (by linarith [reB a t]))).comp h.continuousAt

lemma rtDisk (t : ℝ) : DiffContOnCl ℂ (fun a => rt a t) dk := by
  have h : Differentiable ℂ (fun a => 1 + a * ph t) := by fun_prop
  refine .mk_ball (fun a ha => ?_) fun a ha => ?_
  · have := mem_ball_zero_iff.mp ha
    exact ((Complex.differentiableAt_sqrt (.inl (by linarith [reB a t]))).comp a
      (h a)).differentiableWithinAt
  · have := mem_closedBall_zero_iff.mp ha
    exact ((Complex.continuousAt_sqrt (.inl (by linarith [reB a t]))).comp
      h.continuous.continuousAt).continuousWithinAt

-- Inside the parameter disk, factor out the unit exponential before taking the square root.
noncomputable def gi (a : ℂ) (t : ℝ) := ph (t / 2) * rt a (-t)

lemma inLen {a : ℂ} (ha : ‖a‖ ≤ 1) :
    len a = 2 * eVariationOn (gi a) J := by
  apply lenVar
  · exact (((continuous_circleMap 0 1).comp (by fun_prop)).mul
      ((rtCont ha).comp continuous_neg)).continuousOn
  · intro t _
    rw [gi, mul_pow, phHalf, rt, rtSq]
    have e : ph t * ph (-t) = 1 := by rw [circleMap_zero_mul]; simp [circleMap]
    linear_combination a * e


-- For large centers, subtract the constant part of the root and rationalize.
-- The resulting family stays holomorphic when the reciprocal parameter is zero.
noncomputable def go (a : ℂ) (t : ℝ) := a * ph t / (rt (a ^ 2) t + 1)

lemma outSq {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    (go a t + a⁻¹) ^ 2 = a⁻¹ ^ 2 + ph t := by
  have h := rtSq (1 + a ^ 2 * ph t)
  change rt (a ^ 2) t ^ 2 = _ at h
  have he : go a t + a⁻¹ = rt (a ^ 2) t / a := by
    have hden : rt (a ^ 2) t + 1 ≠ 0 := rtNe _
    have hmul : a * go a t = rt (a ^ 2) t - 1 := by
      rw [go, ← mul_div_assoc]
      apply (div_eq_iff hden).mpr
      linear_combination -h
    apply (eq_div_iff ha).mpr
    rw [mul_comm _ a, mul_add, hmul, mul_inv_cancel₀ ha, sub_add_cancel]
  rw [he, div_pow, h]
  field_simp [ha]

lemma outLen {a : ℂ} (ha₀ : a ≠ 0) (ha : ‖a‖ ≤ 1) :
    len (a⁻¹ ^ 2) = 2 * eVariationOn (go a) J := by
  have h : Continuous (go a) :=
    ((continuous_const.mul (continuous_circleMap 0 1)).div
      ((rtCont (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha)).add continuous_const)
      fun t => rtNe (1 + a ^ 2 * ph t))
  rw [lenVar (f := fun t => go a t + a⁻¹)
    (h.add continuous_const).continuousOn (fun t _ => outSq ha₀ t)]
  simp [eVariationOn, edist_dist, dist_add_right]

lemma outDisk (t : ℝ) : DiffContOnCl ℂ (fun a => go a t) dk := by
  have hp : Differentiable ℂ (fun a : ℂ => a ^ 2) := by fun_prop
  have hm : MapsTo (fun a : ℂ => a ^ 2) dk dk := fun a ha => mem_ball_zero_iff.mpr (by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg a) (mem_ball_zero_iff.mp ha) two_ne_zero)
  have hd := ((rtDisk t).comp hp.diffContOnCl hm).add_const 1
  have hN : Differentiable ℂ (fun a : ℂ => a * ph t) := by fun_prop
  exact ⟨hN.differentiableOn.div hd.differentiableOn (fun a _ => rtNe _),
    hN.continuous.continuousOn.div hd.continuousOn (fun a _ => rtNe _)⟩


lemma lenB (z : ℂ) : len z ≤ len 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact famLe (F := gi) h (fun t => (rtDisk (-t)).const_smul (ph (t / 2)))
      (inLen h) fun z hz => (lenUnit hz).symm.trans (inLen hz.le)
  have h1 : 1 ≤ ‖Complex.sqrt z‖ := by
    by_contra! h2
    have := pow_lt_one₀ (norm_nonneg _) h2 two_ne_zero
    rw [← norm_pow, rtSq] at this
    exact h this.le
  have ha : ‖(Complex.sqrt z)⁻¹‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ h1
  simpa [rtSq] using famLe ha outDisk (outLen (by simpa using one_pos.trans_le h1) ha) fun z hz =>
    (lenUnit (by simp [hz])).symm.trans (outLen (by rintro rfl; simp at hz) hz.le)

end Erdos114Two

open Erdos114Two Erdos114

theorem OMA.solution : type_of% @Erdos114.erdos_114.variants.two := by
  intro p hp hd
  have h := hp.as_sum
  rw [hd] at h
  have he (z : ℂ) : p.eval z = (z + p.coeff 1 / 2) ^ 2 - ((p.coeff 1 / 2) ^ 2 - p.coeff 0) := by
    conv_lhs => rw [h]
    simp [Finset.sum_range_succ]
    ring
  have hS : lemniscate p =
      IsometryEquiv.addRight (p.coeff 1 / 2) ⁻¹' lv ((p.coeff 1 / 2) ^ 2 - p.coeff 0) := by
    ext z
    simp [lemniscate, lv, he]
  have h2 : lemniscate (X ^ 2 - 1) = lv 1 := by
    ext z
    simp [lemniscate, lv]
  rw [lemniscateLength, lemniscateLength, hS, h2, IsometryEquiv.hausdorffMeasure_preimage]
  exact lenB _
