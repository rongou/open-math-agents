import OMAStatements.S_mo_169315

/-!
# A polynomial limit cycle on which neither Moyal ordering has a zero

Take the unit circle for the field (-y,x) + (1-x²-y²)(x,y) and the test
function x². The squared radius of any periodic orbit attains both extrema,
where its derivative forces it to equal one. On the circle the two Moyal
actions have real part -2xy and imaginary parts ±(1+2xy).
The counterexample was suggested by @isaiahadams7 in the problem notes.
-/
-- Credit: @William7743
-- uses note #1666888

namespace WilliamMoyal

open OMA.S_mo_169315

noncomputable def P : MvPolynomial (Fin 2) ℝ :=
  -MvPolynomial.X 1 + MvPolynomial.X 0 *
    (1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))

noncomputable def Q : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.X 1 *
    (1 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))

theorem field_at (p : ℝ × ℝ) : polyVecField P Q p =
    (-p.2+p.1*(1-(p.1^2+p.2^2)), p.1+p.2*(1-(p.1^2+p.2^2))) := by
  simp [polyVecField, evalPoly, P, Q]

noncomputable def linX : ℝ × ℝ → ℂ := fun p => (2:ℂ)*(p.1:ℂ)

end WilliamMoyal

namespace WilliamMoyal

open OMA.S_mo_169315

private theorem partialX_const (c : ℂ) : partialX (fun _ => c) = 0 := by
  funext p
  simp [partialX]

private theorem partialY_const (c : ℂ) : partialY (fun _ => c) = 0 := by
  funext p
  simp [partialY]

private theorem partialX_lin : partialX linX = fun _ => 2 := by
  funext p
  simpa [partialX, linX] using
    (Complex.ofRealCLM.hasDerivAt (x := p.1)).const_mul (2 : ℂ) |>.deriv

private theorem partialY_lin : partialY linX = 0 := by
  funext p
  simp [partialY, linX]

private theorem iterate_partialX_zero (a : ℕ) :
    partialX^[a] (0 : ℝ × ℝ → ℂ) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih]
    exact partialX_const 0

private theorem iterate_partialY_zero (b : ℕ) :
    partialY^[b] (0 : ℝ × ℝ → ℂ) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih]
    exact partialY_const 0

private theorem mixed_zero (a b : ℕ) : mixedPartial a b 0 = 0 := by
  rw [mixedPartial, iterate_partialY_zero, iterate_partialX_zero]

private theorem mixed_lin_high {a b : ℕ} (h : 2 ≤ a + b) :
    mixedPartial a b linX = 0 := by
  cases b with
  | zero =>
    have ha : a = (a - 2) + 2 := by omega
    rw [mixedPartial, Function.iterate_zero_apply, ha,
      Function.iterate_succ_apply, partialX_lin,
      Function.iterate_succ_apply, partialX_const, iterate_partialX_zero]
  | succ b =>
    rw [mixedPartial, Function.iterate_succ_apply, partialY_lin,
      iterate_partialY_zero, iterate_partialX_zero]

private theorem bidiff_lin_left_high {k : ℕ} (hk : 2 ≤ k) (A : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : moyalBidiff k linX A p = 0 := by
  unfold moyalBidiff
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk := Finset.mem_range.mp hj
  rw [mixed_lin_high (show 2 ≤ k - j + j by omega)]
  simp

private theorem bidiff_lin_right_high {k : ℕ} (hk : 2 ≤ k) (A : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : moyalBidiff k A linX p = 0 := by
  unfold moyalBidiff
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk := Finset.mem_range.mp hj
  rw [mixed_lin_high (show 2 ≤ j + (k - j) by omega)]
  simp

private theorem star_eq_sum_two (A B : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (h : ∀ k, 2 ≤ k → moyalBidiff k A B p = 0) :
    moyalStar A B p = moyalBidiff 0 A B p + (Complex.I / 2) * moyalBidiff 1 A B p := by
  unfold moyalStar
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ]
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [h k hk, mul_zero]

theorem star_lin_left (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar linX A p = linX p * A p + Complex.I * partialY A p := by
  rw [star_eq_sum_two _ _ _ fun _ hk => bidiff_lin_left_high hk A p]
  norm_num [moyalBidiff, Finset.sum_range_succ, mixedPartial, partialX_lin, partialY_lin]
  ring

theorem star_lin_right (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar A linX p = A p * linX p - Complex.I * partialY A p := by
  rw [star_eq_sum_two _ _ _ fun _ hk => bidiff_lin_right_high hk A p]
  norm_num [moyalBidiff, Finset.sum_range_succ, mixedPartial, partialX_lin, partialY_lin]
  ring

theorem star_zero_left (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar 0 A p = 0 := by
  simp [moyalStar, moyalBidiff, mixed_zero]

theorem star_zero_right (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    moyalStar A 0 p = 0 := by
  simp [moyalStar, moyalBidiff, mixed_zero]

end WilliamMoyal

open OMA.S_mo_169315

namespace WilliamMoyal

noncomputable def testFn (p : ℝ × ℝ) : ℝ := p.1^2

theorem smooth_test : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) testFn := by
  unfold testFn
  fun_prop

theorem test_x : partialX (ofRealFn testFn) = linX := by
  funext p
  simp only [partialX, ofRealFn, testFn, linX]
  have h := ((hasDerivAt_id p.1).pow 2).ofReal_comp.deriv
  simpa using h

theorem test_y : partialY (ofRealFn testFn) = 0 := by
  funext p
  simp [partialY, ofRealFn, testFn]

theorem eval_p (p : ℝ × ℝ) : evalPoly P p = -p.2 + p.1*(1-(p.1^2+p.2^2)) :=
  congrArg Prod.fst (field_at p)

theorem partial_y_p (p : ℝ × ℝ) :
    partialY (ofRealFn (evalPoly P)) p = ((-1-2*p.1*p.2 : ℝ) : ℂ) := by
  simp only [partialY, ofRealFn, eval_p]
  have hh := (hasDerivAt_id p.2).neg.add
    (((hasDerivAt_const p.2 (1:ℝ)).sub
      ((hasDerivAt_const p.2 (p.1^2)).add ((hasDerivAt_id p.2).pow 2))).const_mul p.1)
  convert hh.ofReal_comp.deriv using 1 <;> (simp <;> ring)

theorem on_unit (p : ℝ × ℝ) (hp : p.1^2+p.2^2=1) :
    ofRealFn (evalPoly P) p = -(p.2:ℂ) := by simp [ofRealFn, eval_p, hp]

theorem right_expr_ne (p : ℝ × ℝ) (hp : p.1^2+p.2^2=1) :
    linX p * ofRealFn (evalPoly P) p + Complex.I*partialY (ofRealFn (evalPoly P)) p ≠ 0 := by
  rw [on_unit p hp,partial_y_p]
  intro h
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp [linX,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im] at r i
  rcases r with hr | hr <;> simp [hr] at i

theorem left_expr_ne (p : ℝ × ℝ) (hp : p.1^2+p.2^2=1) :
    ofRealFn (evalPoly P) p * linX p - Complex.I*partialY (ofRealFn (evalPoly P)) p ≠ 0 := by
  rw [on_unit p hp,partial_y_p]
  intro h
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp [linX,Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.mul_im] at r i
  rcases r with hr | hr <;> simp [hr] at i

end WilliamMoyal

open OMA.S_mo_169315

namespace WilliamMoyal

/-- Every point of a nontrivial periodic orbit of the example lies on the unit circle. -/
theorem orbit_on_circle {γ : Set (ℝ × ℝ)} (h : IsPeriodicOrbit P Q γ) :
    ∀ p ∈ γ, p.1 ^ 2 + p.2 ^ 2 = 1 := by
  obtain ⟨c, T, hT, hperiod, hc, hvelocity, rfl⟩ := h
  let radiusSq : ℝ → ℝ := fun t => (c t).1 ^ 2 + (c t).2 ^ 2
  have hderiv (t : ℝ) :
      HasDerivAt radiusSq (2 * radiusSq t * (1 - radiusSq t)) t := by
    have hx : HasDerivAt (fun s => (c s).1) (polyVecField P Q (c t)).1 t :=
      HasFDerivAt.comp_hasDerivAt t (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (hc t)
    have hy : HasDerivAt (fun s => (c s).2) (polyVecField P Q (c t)).2 t :=
      HasFDerivAt.comp_hasDerivAt t (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (hc t)
    have hrate :
        2 * (c t).1 * (polyVecField P Q (c t)).1 +
          2 * (c t).2 * (polyVecField P Q (c t)).2 =
            2 * radiusSq t * (1 - radiusSq t) := by
      rw [field_at]
      dsimp [radiusSq]
      ring
    have hsum := (hx.fun_pow 2).add (hy.fun_pow 2)
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, hrate] at hsum
    exact hsum
  have hnonzero (t : ℝ) : radiusSq t ≠ 0 := by
    intro hz
    change (c t).1 ^ 2 + (c t).2 ^ 2 = 0 at hz
    have hx : (c t).1 ^ 2 = 0 := by nlinarith [sq_nonneg (c t).1, sq_nonneg (c t).2]
    have hy : (c t).2 ^ 2 = 0 := by nlinarith [sq_nonneg (c t).1, sq_nonneg (c t).2]
    apply hvelocity t
    have hx0 : (c t).1 = 0 := by simpa using hx
    have hy0 : (c t).2 = 0 := by simpa using hy
    rw [field_at, hx0, hy0]
    simp
  have hcritical {t : ℝ} (ht : 2 * radiusSq t * (1 - radiusSq t) = 0) :
      radiusSq t = 1 := by
    have hsub := (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (by norm_num) (hnonzero t))
    exact (sub_eq_zero.mp hsub).symm
  have hrperiod : Function.Periodic radiusSq T :=
    hperiod.comp (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
  have hrepresent (t : ℝ) : ∃ s ∈ Set.Icc 0 T, radiusSq t = radiusSq s := by
    obtain ⟨s, hs, hts⟩ := hrperiod.exists_mem_Ico₀ hT t
    exact ⟨s, Set.Ico_subset_Icc_self hs, hts⟩
  have hcont : Continuous radiusSq := continuous_iff_continuousAt.mpr
    (fun t => (hderiv t).continuousAt)
  obtain ⟨tmin, _, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le)
    hcont.continuousOn
  obtain ⟨tmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le)
    hcont.continuousOn
  have hmin' : IsMinOn radiusSq Set.univ tmin := by
    intro t _
    obtain ⟨s, hs, hts⟩ := hrepresent t
    change radiusSq tmin ≤ radiusSq t
    rw [hts]
    exact hmin hs
  have hmax' : IsMaxOn radiusSq Set.univ tmax := by
    intro t _
    obtain ⟨s, hs, hts⟩ := hrepresent t
    change radiusSq t ≤ radiusSq tmax
    rw [hts]
    exact hmax hs
  have hmin_eq := hcritical ((hmin'.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hderiv tmin))
  have hmax_eq := hcritical ((hmax'.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero (hderiv tmax))
  rintro p ⟨t, rfl⟩
  change radiusSq t = 1
  exact le_antisymm ((hmax' (Set.mem_univ t)).trans_eq hmax_eq)
    (hmin_eq.symm.trans_le (hmin' (Set.mem_univ t)))

end WilliamMoyal

namespace WilliamMoyal

open OMA.S_mo_169315

private noncomputable def circleMotion (t : ℝ) : ℝ × ℝ :=
  (Real.cos t, Real.sin t)

private theorem circleMotion_on (t : ℝ) :
    (circleMotion t).1 ^ 2 + (circleMotion t).2 ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq t

private theorem circleMotion_surj {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) :
    ∃ a : ℝ, circleMotion a = p := by
  let z : ℂ := ⟨p.1, p.2⟩
  have hz_sq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change p.1 * p.1 + p.2 * p.2 = 1
    simpa only [pow_two] using hp
  have hz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hre := Complex.norm_mul_cos_arg z
  have him := Complex.norm_mul_sin_arg z
  refine ⟨z.arg, Prod.ext ?_ ?_⟩
  · rw [hz, one_mul] at hre
    exact hre
  · rw [hz, one_mul] at him
    exact him

private theorem circleMotion_deriv (a t : ℝ) :
    HasDerivAt (fun s : ℝ => circleMotion (s + a))
      (-(circleMotion (t + a)).2, (circleMotion (t + a)).1) t := by
  have htime : HasDerivAt (fun s : ℝ => s + a) 1 t := (hasDerivAt_id t).add_const a
  have hcos := (Real.hasDerivAt_cos (t + a)).comp t htime
  have hsin := (Real.hasDerivAt_sin (t + a)).comp t htime
  simpa only [circleMotion, Function.comp_apply, mul_one] using hcos.prodMk hsin

private theorem field_on_circle {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) :
    polyVecField P Q p = (-p.2, p.1) := by simp [field_at, hp]

private theorem range_circleMotion :
    Set.range circleMotion = {p | p.1 ^ 2 + p.2 ^ 2 = (1 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    exact circleMotion_on a
  · exact circleMotion_surj

private theorem motion_unique (c d : ℝ → ℝ × ℝ)
    (hc : ∀ t, HasDerivAt c (-(c t).2, (c t).1) t)
    (hd : ∀ t, HasDerivAt d (-(d t).2, (d t).1) t)
    (hinit : c 0 = d 0) (t : ℝ) : c t = d t := by
  let r : ℝ → ℝ := fun s => ((c s).1 - (d s).1)^2 + ((c s).2 - (d s).2)^2
  have hr (s : ℝ) : HasDerivAt r 0 s := by
    have hcx : HasDerivAt (fun t => (c t).1) (-(c s).2) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hc s)
    have hdx : HasDerivAt (fun t => (d t).1) (-(d s).2) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hd s)
    have hcy : HasDerivAt (fun t => (c t).2) (c s).1 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hc s)
    have hdy : HasDerivAt (fun t => (d t).2) (d s).1 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hd s)
    have henergy : HasDerivAt r
        (2 * ((c s).1 - (d s).1) * (-(c s).2 - -(d s).2) +
          2 * ((c s).2 - (d s).2) * ((c s).1 - (d s).1)) s := by
      simpa only [Pi.sub_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat] using!
        ((hcx.sub hdx).fun_pow 2).add ((hcy.sub hdy).fun_pow 2)
    have hzero : 2 * ((c s).1 - (d s).1) * (-(c s).2 - -(d s).2) +
        2 * ((c s).2 - (d s).2) * ((c s).1 - (d s).1) = 0 := by ring
    simpa only [hzero] using henergy
  have hzero : r t = 0 := by
    calc
      r t = r 0 := is_const_of_deriv_eq_zero (fun s => (hr s).differentiableAt)
        (fun s => (hr s).deriv) t 0
      _ = 0 := by simp [r, hinit]
  change ((c t).1 - (d t).1)^2 + ((c t).2 - (d t).2)^2 = 0 at hzero
  have hx : ((c t).1 - (d t).1)^2 = 0 :=
    le_antisymm (by linarith [sq_nonneg ((c t).2 - (d t).2)]) (sq_nonneg _)
  have hy : ((c t).2 - (d t).2)^2 = 0 := by linarith
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx)) (sub_eq_zero.mp (sq_eq_zero_iff.mp hy))

theorem limit_circle
    (all_on : ∀ {γ : Set (ℝ × ℝ)}, IsPeriodicOrbit P Q γ → ∀ p ∈ γ, p.1^2+p.2^2=1) :
    IsLimitCycle P Q {p | p.1^2+p.2^2=1} := by
  constructor
  · refine ⟨circleMotion, 2 * Real.pi, Real.two_pi_pos, ?_, ?_, ?_, range_circleMotion.symm⟩
    · intro t
      exact Prod.ext (Real.cos_periodic t) (Real.sin_periodic t)
    · intro t
      rw [field_on_circle (circleMotion_on t)]
      simpa only [add_zero] using circleMotion_deriv 0 t
    · intro t
      rw [field_on_circle (circleMotion_on t)]
      intro hz
      have hsin : (circleMotion t).2 = 0 := neg_eq_zero.mp (congrArg Prod.fst hz)
      have hcos : (circleMotion t).1 = 0 := congrArg Prod.snd hz
      simpa [hsin, hcos] using circleMotion_on t
  · refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
    intro γ hγ _
    have horbit := all_on hγ
    obtain ⟨c, _, _, _, hc, _, rfl⟩ := hγ
    have hon (t : ℝ) : (c t).1 ^ 2 + (c t).2 ^ 2 = 1 := horbit _ ⟨t, rfl⟩
    obtain ⟨a, ha⟩ := circleMotion_surj (hon 0)
    have hpath (t : ℝ) : c t = circleMotion (t + a) := by
      apply motion_unique c (fun s => circleMotion (s + a)) _ (circleMotion_deriv a) _ t
      · intro s
        simpa only [field_on_circle (hon s)] using hc s
      · simpa only [zero_add] using ha.symm
    apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact hon t
    · intro p hp
      obtain ⟨b, hb⟩ := circleMotion_surj hp
      exact ⟨b - a, by rw [hpath, sub_add_cancel, hb]⟩

end WilliamMoyal

open WilliamMoyal OMA.S_mo_169315

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169315.main) := by
  let circle : Set (ℝ × ℝ) := {p | p.1^2+p.2^2=1}
  have hc : IsLimitCycle P Q circle := limit_circle orbit_on_circle
  intro h
  rcases h with hr | hl
  · obtain ⟨p,hp,hz⟩ := hr P Q circle testFn hc smooth_test
    apply right_expr_ne p hp
    simpa only [moyalActionRight,test_x,test_y,star_zero_left,star_lin_left,add_zero] using hz
  · obtain ⟨p,hp,hz⟩ := hl P Q circle testFn hc smooth_test
    apply left_expr_ne p hp
    simpa only [moyalActionLeft,test_x,test_y,star_zero_right,star_lin_right,add_zero] using hz
