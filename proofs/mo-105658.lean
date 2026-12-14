import OMAStatements.S_mo_105658

/-!
# A counterexample to the angular conjecture in MathOverflow 105658

An isotropic trapezoid has a nonzero radial third moment. On a large square
the density is a concave cubic. For translations in a smaller square, the
mass is the sum of a function of translation and a positive cosine term.
Translations outside that square cannot maximize the mass.
-/

namespace OMA.Mo105658Counterexample

open MeasureTheory Set
open scoped ENNReal NNReal Interval
open OMA.S_mo_105658

private noncomputable def q (z : Plane) : ℝ := z.1^2 + z.2^2

private lemma q_nonneg (z : Plane) : 0 ≤ q z := by
  unfold q
  positivity

private def box (r : ℝ) : Set Plane := Icc (-r, -r) (r, r)

private lemma mem_box {r : ℝ} {z : Plane} :
    z ∈ box r ↔ |z.1| ≤ r ∧ |z.2| ≤ r := by
  change ((-r ≤ z.1 ∧ -r ≤ z.2) ∧ z.1 ≤ r ∧ z.2 ≤ r) ↔ _
  rw [abs_le, abs_le]
  tauto

private noncomputable def cubicDensity (z : Plane) : ℝ :=
  10000 - 64 * q z + z.2 * q z

private noncomputable def density : Plane → ℝ := (box 8).indicator cubicDensity

private lemma densityMeasurable : Measurable density := by
  apply Measurable.indicator _ measurableSet_Icc
  unfold cubicDensity q
  fun_prop

private lemma cubicBounds {z : Plane} (hz : z ∈ box 8) :
    10000 - 72 * q z ≤ cubicDensity z ∧ cubicDensity z ≤ 10000 - 56 * q z := by
  rcases mem_box.mp hz with ⟨_, hy⟩
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  have hq := q_nonneg z
  unfold cubicDensity
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ z.2 + 8 by linarith) hq,
    mul_nonneg (sub_nonneg.mpr hy₂) hq]

private lemma density_nonneg (z : Plane) : 0 ≤ density z := by
  by_cases hz : z ∈ box 8
  · obtain ⟨hx, hy⟩ := mem_box.mp hz
    rcases abs_le.mp hx with ⟨hx₁, hx₂⟩
    rcases abs_le.mp hy with ⟨hy₁, hy₂⟩
    have hqx : z.1^2 ≤ 64 := by
      nlinarith [mul_nonneg (show 0 ≤ z.1 + 8 by linarith) (sub_nonneg.mpr hx₂)]
    have hqy : z.2^2 ≤ 64 := by
      nlinarith [mul_nonneg (show 0 ≤ z.2 + 8 by linarith) (sub_nonneg.mpr hy₂)]
    rw [density, indicator_of_mem hz]
    have := (cubicBounds hz).1
    unfold q at this
    linarith
  · simp [density, indicator_of_notMem hz]

private lemma density_le (z : Plane) : density z ≤ 10000 := by
  by_cases hz : z ∈ box 8
  · rw [density, indicator_of_mem hz]
    linarith [(cubicBounds hz).2, q_nonneg z]
  · rw [density, indicator_of_notMem hz]
    norm_num

private lemma cubicConcave : ConcaveOn ℝ (box 8) cubicDensity := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro p hp z hz a b ha hb hab
  let r : Plane := a • p + b • z
  let X : ℝ := p.1 - z.1
  let Y : ℝ := p.2 - z.2
  have hr : r ∈ box 8 := (convex_Icc (-8, -8) (8, 8)) hp hz ha hb hab
  obtain ⟨hrx, hry⟩ := mem_box.mp hr
  have hlin : |r.1 * X + r.2 * Y| ≤ 8 * |X| + 8 * |Y| := calc
    _ ≤ |r.1 * X| + |r.2 * Y| := abs_add_le _ _
    _ = |r.1| * |X| + |r.2| * |Y| := by simp only [abs_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hrx (abs_nonneg X))
      (mul_le_mul_of_nonneg_right hry (abs_nonneg Y))
  have hpair : 2 * Y * (r.1 * X + r.2 * Y) ≤ 24 * (X^2 + Y^2) := calc
    _ ≤ |2 * Y * (r.1 * X + r.2 * Y)| := le_abs_self _
    _ = 2 * |Y| * |r.1 * X + r.2 * Y| := by simp [abs_mul]
    _ ≤ 2 * |Y| * (8 * |X| + 8 * |Y|) :=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (|X| - |Y|), sq_abs X, sq_abs Y, sq_nonneg X]
  have hpz : b * p.2 + a * z.2 ≤ 8 := by
    have hp' := (abs_le.mp (mem_box.mp hp).2).2
    have hz' := (abs_le.mp (mem_box.mp hz).2).2
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hp'), mul_nonneg ha (sub_nonneg.mpr hz')]
  have hterm := mul_le_mul_of_nonneg_right hpz (show 0 ≤ X^2 + Y^2 by positivity)
  have hsign : 0 ≤ 64 * (X^2 + Y^2) -
      ((b * p.2 + a * z.2) * (X^2 + Y^2) + 2 * Y * (r.1 * X + r.2 * Y)) := by
    linarith [sq_nonneg X, sq_nonneg Y]
  have heq : cubicDensity r - (a * cubicDensity p + b * cubicDensity z) =
      a*b * (64 * (X^2 + Y^2) -
        ((b * p.2 + a * z.2) * (X^2 + Y^2) + 2 * Y * (r.1 * X + r.2 * Y))) := by
    have hr₁ : r.1 = a * p.1 + b * z.1 := rfl
    have hr₂ : r.2 = a * p.2 + b * z.2 := rfl
    simp only [cubicDensity, q, hr₁, hr₂, X, Y]
    rw [show b = 1-a by linarith]
    ring
  change a * cubicDensity p + b * cubicDensity z ≤ cubicDensity r
  linarith [mul_nonneg (mul_nonneg ha hb) hsign]

private lemma density_logConcave : LogConcaveDensity density := by
  refine ⟨density_nonneg, ?_⟩
  intro p z a b ha hb hab
  by_cases hp : p ∈ box 8
  · by_cases hz : z ∈ box 8
    · refine (Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
        (density_nonneg p) (density_nonneg z) hab).trans ?_
      have hr := cubicConcave.1 hp hz ha.le hb.le hab
      simpa only [density, indicator_of_mem hp, indicator_of_mem hz, indicator_of_mem hr,
        smul_eq_mul] using cubicConcave.2 hp hz ha.le hb.le hab
    · rw [show density z = 0 by exact indicator_of_notMem hz _, Real.zero_rpow hb.ne', mul_zero]
      exact density_nonneg _
  · rw [show density p = 0 by exact indicator_of_notMem hp _, Real.zero_rpow ha.ne', zero_mul]
    exact density_nonneg _



private def trap : Set Plane :=
  {z | z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1 ∈ Icc (-(1 + z.2)) (1 + z.2)}

private lemma trap_closed : IsClosed trap := by
  change IsClosed (({z : Plane | 0 ≤ z.2} ∩ {z | z.2 ≤ 1}) ∩
    ({z | -(1+z.2) ≤ z.1} ∩ {z | z.1 ≤ 1+z.2}))
  exact ((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_const)).inter
    ((isClosed_le (by fun_prop) continuous_fst).inter
      (isClosed_le continuous_fst (by fun_prop)))

private lemma trap_compact : IsCompact trap := by
  apply (isCompact_Icc (a := (-2, 0)) (b := (2, 1))).of_isClosed_subset trap_closed
  rintro z ⟨⟨hl, hh⟩, ⟨hx, hx'⟩⟩
  exact ⟨⟨by linarith, hl⟩, ⟨by linarith, hh⟩⟩

private lemma trap_convex : Convex ℝ trap := by
  intro p hp z hz a b ha hb hab
  rcases hp with ⟨⟨hp₁, hp₂⟩, ⟨hp₃, hp₄⟩⟩
  rcases hz with ⟨⟨hz₁, hz₂⟩, ⟨hz₃, hz₄⟩⟩
  change (0 ≤ a*p.2+b*z.2 ∧ a*p.2+b*z.2 ≤ 1) ∧
    (-(1+(a*p.2+b*z.2)) ≤ a*p.1+b*z.1 ∧ a*p.1+b*z.1 ≤ 1+(a*p.2+b*z.2))
  exact ⟨⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hp₂ ha,
      mul_le_mul_of_nonneg_left hz₂ hb]⟩,
    ⟨by nlinarith [mul_le_mul_of_nonneg_left hp₃ ha, mul_le_mul_of_nonneg_left hz₃ hb],
      by nlinarith [mul_le_mul_of_nonneg_left hp₄ ha, mul_le_mul_of_nonneg_left hz₄ hb]⟩⟩

private noncomputable def stretch : ℝ := Real.sqrt (13/135)

private lemma stretch_pos : 0 < stretch := Real.sqrt_pos.2 (by norm_num)

private lemma stretch_sq : stretch^2 = (13/135 : ℝ) :=
  Real.sq_sqrt (by norm_num)

private lemma stretch_le : stretch ≤ 1/3 := by
  by_contra h
  have hn : 0 < (stretch - 1/3) * (stretch + 1/3) :=
    mul_pos (sub_pos.mpr (lt_of_not_ge h)) (by linarith [stretch_pos])
  nlinarith [stretch_sq]

private noncomputable def centerStretch (z : Plane) : Plane :=
  (stretch*z.1, z.2-5/9)

private lemma continuous_centerStretch : Continuous centerStretch := by
  unfold centerStretch
  fun_prop

private noncomputable def body : Set Plane := centerStretch '' trap

private lemma body_compact : IsCompact body := trap_compact.image continuous_centerStretch

private lemma body_convex : Convex ℝ body := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
  refine ⟨a • p + b • z, trap_convex hp hz ha hb hab, ?_⟩
  ext
  · change stretch * (a*p.1+b*z.1) = a*(stretch*p.1)+b*(stretch*z.1)
    ring
  · change a*p.2+b*z.2-5/9 = a*(p.2-5/9)+b*(z.2-5/9)
    rw [show b = 1-a by linarith]
    ring

private lemma body_interior : (interior body).Nonempty := by
  let o := (Ioo (-stretch/2) (stretch/2)).prod (Ioo (-1/4 : ℝ) (1/4))
  have ho : IsOpen o := isOpen_Ioo.prod isOpen_Ioo
  have hsubset : o ⊆ body := by
    rintro z ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
    refine ⟨(z.1/stretch, z.2+5/9), ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · change -(1+(z.2+5/9)) ≤ z.1/stretch ∧ z.1/stretch ≤ 1+(z.2+5/9)
      have h₁ : -(1/2 : ℝ) ≤ z.1/stretch := (le_div_iff₀ stretch_pos).2 (by linarith)
      have h₂ : z.1/stretch ≤ (1/2 : ℝ) := (div_le_iff₀ stretch_pos).2 (by linarith)
      exact ⟨by linarith, by linarith⟩
    · apply Prod.ext
      · change stretch * (z.1/stretch) = z.1
        field_simp [stretch_pos.ne']
      · change z.2 + 5/9 - 5/9 = z.2
        ring
  refine ⟨0, interior_maximal hsubset ho ?_⟩
  change (-stretch/2 < 0 ∧ 0 < stretch/2) ∧ ((-1/4 : ℝ) < 0 ∧ (0 : ℝ) < 1/4)
  constructor <;> constructor <;> linarith [stretch_pos]

private lemma body_q_le {z : Plane} (hz : z ∈ body) : q z ≤ 1 := by
  rcases hz with ⟨p, ⟨⟨hl, hh⟩, ⟨hx, hx'⟩⟩, rfl⟩
  have h₁ : |p.1| ≤ (2 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |p.2 - 5/9| ≤ (5/9 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |stretch * p.1| ≤ (2/3 : ℝ) := calc
    _ = stretch * |p.1| := by rw [abs_mul, abs_of_pos stretch_pos]
    _ ≤ stretch * 2 := mul_le_mul_of_nonneg_left h₁ stretch_pos.le
    _ ≤ _ := by linarith [stretch_le]
  have hs₁ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  have hs₂ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hs₁ hs₂
  change (stretch*p.1)^2 + (p.2-5/9)^2 ≤ 1
  linarith

private lemma q_rotate (z : Plane) (θ : ℝ) : q (rotate θ z) = q z := by
  unfold q rotate
  linear_combination (z.1^2 + z.2^2) * (Real.sin_sq_add_cos_sq θ)

private lemma integrableOn_trap {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn f trap volume := hf.continuousOn.integrableOn_compact trap_compact

private noncomputable def rawMoment (j k : ℕ) : ℝ :=
  (∫ z in trap, z.1^j * z.2^k) / 3

private lemma interval_eq_setIntegral (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
  rw [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc]

private lemma rawMoment_formula (j k : ℕ) :
    rawMoment j k =
      (1 - (-1 : ℝ)^(j+1)) / (3*((j : ℝ)+1)) *
        ∑ i ∈ Finset.range (j+2), ((j+1).choose i : ℝ) / ((i : ℝ)+(k : ℝ)+1) := by
  let f : Plane → ℝ := fun z => z.1^j * z.2^k
  let c : ℝ := (1 - (-1 : ℝ)^(j+1)) / ((j : ℝ)+1)
  have hF : Continuous f := by unfold f; fun_prop
  have hi : Integrable (trap.indicator f) (volume : Measure Plane) :=
    (integrableOn_trap hF).integrable_indicator trap_closed.measurableSet
  have hfiber (y : ℝ) : (∫ x : ℝ, trap.indicator f (x,y)) =
      (Icc (0 : ℝ) 1).indicator (fun y => c * ((1+y)^(j+1)*y^k)) y := by
    by_cases hy : y ∈ Icc (0:ℝ) 1
    · have hx : (fun x => trap.indicator f (x,y)) =
          (Icc (-(1+y)) (1+y)).indicator (fun x => x^j*y^k) := by
        funext x
        by_cases hx : x ∈ Icc (-(1+y)) (1+y)
        · rw [indicator_of_mem (show (x,y) ∈ trap from ⟨hy,hx⟩), indicator_of_mem hx]
        · rw [indicator_of_notMem (show (x,y) ∉ trap from fun hh => hx hh.2),
            indicator_of_notMem hx]
      rw [hx, integral_indicator measurableSet_Icc, ← interval_eq_setIntegral _ _ (by linarith [hy.1]),
        intervalIntegral.integral_mul_const, integral_pow, indicator_of_mem hy]
      rw [show -(1+y) = (-1)*(1+y) by ring, mul_pow]
      unfold c
      ring
    · have hx : (fun x => trap.indicator f (x,y)) = fun _ => 0 := by
        funext x
        exact indicator_of_notMem (fun h : (x,y) ∈ trap => hy h.1) f
      rw [hx, integral_zero, indicator_of_notMem hy]
  have hpoly : (∫ y in (0 : ℝ)..1, (1+y)^(j+1)*y^k) =
      ∑ i ∈ Finset.range (j+2), ((j+1).choose i : ℝ) / ((i : ℝ)+(k : ℝ)+1) := by
    calc
      _ = ∫ y in (0 : ℝ)..1, ∑ i ∈ Finset.range (j+2), ((j+1).choose i : ℝ)*y^(i+k) := by
        apply intervalIntegral.integral_congr
        intro y _
        change (1+y)^(j+1)*y^k =
          ∑ i ∈ Finset.range (j+2), ((j+1).choose i : ℝ)*y^(i+k)
        rw [show 1+y = y+1 by ring, add_pow, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp [pow_add]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          rw [intervalIntegral.integral_const_mul, integral_pow]
          simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add]
          ring
        · intro i _
          exact (continuous_const.mul (continuous_id.pow (i+k))).intervalIntegrable _ _
  unfold rawMoment
  change (∫ z in trap, f z) / 3 = _
  rw [← integral_indicator trap_closed.measurableSet]
  have hfubini : (∫ z : Plane, trap.indicator f z) =
      ∫ y : ℝ, ∫ x : ℝ, trap.indicator f (x,y) := integral_prod_symm _ hi
  rw [hfubini]
  simp_rw [hfiber]
  rw [integral_indicator measurableSet_Icc, ← interval_eq_setIntegral _ _ (by norm_num),
    intervalIntegral.integral_const_mul, hpoly]
  unfold c
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hj]


private abbrev CPlane := C(Plane, ℝ)

private noncomputable def avg : CPlane →ₗ[ℝ] ℝ where
  toFun f := (∫ z in trap, f z) / 3
  map_add' f g := by
    change (∫ z in trap, (f z + g z)) / 3 = _
    rw [integral_add (integrableOn_trap f.continuous) (integrableOn_trap g.continuous)]
    ring
  map_smul' a f := by
    change (∫ z in trap, a * f z) / 3 = a * ((∫ z in trap, f z) / 3)
    rw [integral_const_mul]
    ring

private noncomputable def cx : CPlane := ⟨Prod.fst, continuous_fst⟩
private noncomputable def cy : CPlane := ⟨Prod.snd, continuous_snd⟩

private lemma avg_raw (j k : ℕ) : avg (cx^j * cy^k) = rawMoment j k := by
  rfl

private lemma avg_one : avg 1 = 1 := by
  have h := avg_raw 0 0
  norm_num [rawMoment_formula, Finset.sum_range_succ, Nat.choose] at h
  exact h

private lemma avg_cx : avg cx = 0 := by
  simpa [rawMoment_formula, Finset.sum_range_succ, Nat.choose] using avg_raw 1 0

private lemma avg_cy : avg cy = 5/9 := by
  have h := avg_raw 0 1
  norm_num [rawMoment_formula, Finset.sum_range_succ, Nat.choose] at h
  exact h

private lemma avg_cx_sq : avg (cx^2) = 5/6 := by
  have h := avg_raw 2 0
  norm_num [rawMoment_formula, Finset.sum_range_succ, Nat.choose] at h
  exact h

private lemma avg_cy_sq : avg (cy^2) = 7/18 := by
  have h := avg_raw 0 2
  norm_num [rawMoment_formula, Finset.sum_range_succ, Nat.choose] at h
  exact h

private lemma avg_cy_cube : avg (cy^3) = 3/10 := by
  have h := avg_raw 0 3
  norm_num [rawMoment_formula, Finset.sum_range_succ, Nat.choose] at h
  exact h

private lemma avg_cx_cube : avg (cx^3) = 0 := by
  have h := avg_raw 3 0
  norm_num [rawMoment_formula, Finset.sum_range_succ, Nat.choose] at h
  exact h

private lemma avg_cx_mul_cy : avg (cx*cy) = 0 := by
  have h := avg_raw 1 1
  norm_num [rawMoment_formula, Finset.sum_range_succ, Nat.choose] at h
  exact h

private lemma avg_cx_mul_cy_sq : avg (cx*cy^2) = 0 := by
  have h := avg_raw 1 2
  norm_num [rawMoment_formula, Finset.sum_range_succ, Nat.choose] at h
  exact h

private lemma avg_cx_sq_mul_cy : avg (cx^2*cy) = 49/90 := by
  have h := avg_raw 2 1
  norm_num [rawMoment_formula, Finset.sum_range_succ, Nat.choose] at h
  exact h

private noncomputable def centeredX : CPlane := stretch • cx
private noncomputable def centeredY : CPlane := cy - (5/9 : ℝ) • (1 : CPlane)

private lemma avg_centeredX : avg centeredX = 0 := by
  simp [centeredX, avg_cx]

private lemma avg_centeredY : avg centeredY = 0 := by
  simp [centeredY, avg_cy, avg_one]

private lemma avg_centeredX_sq : avg (centeredX^2) = 13/162 := by
  have e : centeredX^2 = (stretch^2) • (cx^2) := by
    ext z
    simp [centeredX, mul_pow]
  rw [e]
  norm_num [avg_cx_sq, stretch_sq]

private lemma avg_centeredY_sq : avg (centeredY^2) = 13/162 := by
  have e : centeredY^2 = cy^2 - (10/9 : ℝ) • cy + (25/81 : ℝ) • (1 : CPlane) := by
    ext z
    simp [centeredY]
    ring
  rw [e]
  norm_num [avg_cy, avg_cy_sq, avg_one]

private lemma avg_centeredXY : avg (centeredX*centeredY) = 0 := by
  have e : centeredX*centeredY =
      stretch • (cx*cy) - ((5/9)*stretch) • cx := by
    ext z
    simp [centeredX,centeredY]
    ring
  rw [e]
  simp [avg_cx_mul_cy, avg_cx]

private lemma avg_radialX : avg (centeredX*(centeredX^2+centeredY^2)) = 0 := by
  have e : centeredX*(centeredX^2+centeredY^2) =
      (stretch^3) • cx^3 + stretch • (cx*cy^2) -
        ((10/9)*stretch) • (cx*cy) + ((25/81)*stretch) • cx := by
    ext z
    simp [centeredX,centeredY]
    ring
  rw [e]
  simp [avg_cx_cube, avg_cx_mul_cy_sq, avg_cx_mul_cy, avg_cx]

private lemma avg_radialY : avg (centeredY*(centeredX^2+centeredY^2)) = 16/6075 := by
  have e : centeredY*(centeredX^2+centeredY^2) =
      (stretch^2) • (cx^2*cy) - ((5/9)*stretch^2) • cx^2 +
        cy^3 - (5/3 : ℝ) • cy^2 + (25/27 : ℝ) • cy -
        (125/729 : ℝ) • (1 : CPlane) := by
    ext z
    simp [centeredX,centeredY]
    ring
  rw [e]
  norm_num [avg_cx_sq_mul_cy,avg_cx_sq,avg_cy_cube,avg_cy_sq,avg_cy,avg_one,stretch_sq]


private lemma integrable_density : Integrable density (volume : Measure Plane) := by
  have hg : Integrable ((box 8).indicator (fun _ : Plane => (10000 : ℝ))) volume :=
    (continuous_const.continuousOn.integrableOn_compact
      (isCompact_Icc (a := ((-8 : ℝ), -8)) (b := (8,8)))).integrable_indicator measurableSet_Icc
  refine hg.mono' densityMeasurable.aestronglyMeasurable ?_
  filter_upwards with z
  by_cases hz : z ∈ box 8
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (density_nonneg z), indicator_of_mem hz]
      using density_le z
  · simp [density, indicator_of_notMem hz]

private noncomputable def witnessMeasure : Measure Plane :=
  volume.withDensity (ENNReal.ofReal ∘ density)

private lemma witnessMeasure_finite : IsFiniteMeasure witnessMeasure := by
  constructor
  change (volume.withDensity (ENNReal.ofReal ∘ density)) univ < ⊤
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ z, ENNReal.ofReal (density z)) < ⊤
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_density
    (Filter.Eventually.of_forall density_nonneg)]
  exact ENNReal.ofReal_lt_top

private lemma witnessMeasure_logConcave : LogConcaveMeasure witnessMeasure :=
  Or.inl ⟨density, densityMeasurable, density_logConcave, rfl⟩

private lemma mass_integral {S : Set Plane} (hS : MeasurableSet S) :
    witnessMeasure.real S = ∫ z in S, density z := by
  rw [measureReal_def, witnessMeasure, withDensity_apply _ hS]
  change (∫⁻ z in S, ENNReal.ofReal (density z)).toReal = ∫ z in S, density z
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_density.integrableOn
    (Filter.Eventually.of_forall density_nonneg), ENNReal.toReal_ofReal]
  exact integral_nonneg density_nonneg

private noncomputable def moveMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![stretch * Real.cos θ, -Real.sin θ; stretch * Real.sin θ, Real.cos θ]

private def toProd : (Fin 2 → ℝ) ≃ₗ[ℝ] Plane := LinearEquiv.finTwoArrow ℝ ℝ

private noncomputable def moveLin (θ : ℝ) : Plane →L[ℝ] Plane :=
  (toProd.toLinearMap ∘ₗ (moveMat θ).toLin' ∘ₗ toProd.symm.toLinearMap).toContinuousLinearMap

private lemma moveLin_det (θ : ℝ) : (moveLin θ).det = stretch := by
  change LinearMap.det (toProd.toLinearMap ∘ₗ (moveMat θ).toLin' ∘ₗ toProd.symm.toLinearMap) = _
  rw [LinearMap.det_conj _ toProd, LinearMap.det_toLin', Matrix.det_fin_two]
  simp [moveMat]
  linear_combination stretch * Real.sin_sq_add_cos_sq θ

private lemma moveLin_eval (θ : ℝ) (z : Plane) :
    moveLin θ z = (stretch * Real.cos θ * z.1 - Real.sin θ * z.2,
      stretch * Real.sin θ * z.1 + Real.cos θ * z.2) := by
  have hv : toProd.symm z = ![z.1,z.2] := by
    apply toProd.injective
    rfl
  change toProd (Matrix.toLin' (moveMat θ) (toProd.symm z)) = _
  rw [hv]
  change (Matrix.toLin' (moveMat θ) ![z.1,z.2] 0,
    Matrix.toLin' (moveMat θ) ![z.1,z.2] 1) = _
  ext <;> simp [Matrix.toLin'_apply, moveMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    sub_eq_add_neg]

private noncomputable def shiftRotate (t : Plane) (θ : ℝ) (z : Plane) : Plane :=
  t + rotate θ (centerStretch z)

private lemma shiftRotate_eq (t : Plane) (θ : ℝ) :
    shiftRotate t θ = fun z => (t + rotate θ (0,-5/9)) + moveLin θ z := by
  funext z
  rw [moveLin_eval]
  ext <;> simp [shiftRotate, centerStretch, rotate] <;> ring

private lemma move_integral (t : Plane) (θ : ℝ) :
    witnessMeasure.real ((fun z => t + rotate θ z) '' body) =
      stretch * ∫ z in trap, density (shiftRotate t θ z) := by
  have hImage : (fun z => t + rotate θ z) '' body = shiftRotate t θ '' trap := by
    rw [body, image_image]
    rfl
  have hC : Continuous (shiftRotate t θ) := by
    rw [shiftRotate_eq]
    exact continuous_const.add (moveLin θ).continuous
  have hD (z : Plane) : HasFDerivAt (shiftRotate t θ) (moveLin θ) z := by
    rw [shiftRotate_eq]
    exact (moveLin θ).hasFDerivAt.const_add _
  have hker : LinearMap.ker (moveLin θ).toLinearMap = ⊥ := by
    by_contra h
    have hz := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h
    change (moveLin θ).det = 0 at hz
    rw [moveLin_det] at hz
    exact stretch_pos.ne' hz
  have hi : Function.Injective (shiftRotate t θ) := by
    rw [shiftRotate_eq]
    intro a b h
    exact LinearMap.ker_eq_bot.mp hker (add_left_cancel h)
  rw [hImage, mass_integral (trap_compact.image hC).measurableSet]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume trap_closed.measurableSet
    (fun x _ => (hD x).hasFDerivWithinAt) hi.injOn]
  simp only [moveLin_det, abs_of_pos stretch_pos, smul_eq_mul, integral_const_mul]


private noncomputable def rotX (θ : ℝ) : CPlane :=
  Real.cos θ • centeredX - Real.sin θ • centeredY

private noncomputable def rotY (θ : ℝ) : CPlane :=
  Real.sin θ • centeredX + Real.cos θ • centeredY

private lemma rotate_coords (θ : ℝ) (z : Plane) :
    rotate θ (centerStretch z) = (rotX θ z, rotY θ z) := by
  ext <;> simp [rotate, centerStretch, rotX, rotY, centeredX, centeredY, cx, cy]

private lemma avg_rotX (θ : ℝ) : avg (rotX θ) = 0 := by
  simp [rotX, avg_centeredX, avg_centeredY]

private lemma avg_rotY (θ : ℝ) : avg (rotY θ) = 0 := by
  simp [rotY, avg_centeredX, avg_centeredY]

private lemma rot_q (θ : ℝ) : rotX θ^2 + rotY θ^2 = centeredX^2+centeredY^2 := by
  ext z
  have h := q_rotate (centerStretch z) θ
  rw [rotate_coords θ z] at h
  simpa [q, centerStretch, centeredX, centeredY, cx, cy] using h

private lemma avg_rotY_sq (θ : ℝ) : avg (rotY θ^2) = 13/162 := by
  have e : rotY θ^2 =
      (Real.sin θ)^2 • centeredX^2 + (Real.cos θ)^2 • centeredY^2 +
        (2*Real.sin θ*Real.cos θ) • (centeredX*centeredY) := by
    ext z
    simp [rotY]
    ring
  rw [e]
  simp only [map_add, map_smul, smul_eq_mul, avg_centeredX_sq, avg_centeredY_sq,
    avg_centeredXY, mul_zero, add_zero]
  linear_combination (13/162 : ℝ) * Real.sin_sq_add_cos_sq θ

private lemma avg_rotX_sq (θ : ℝ) : avg (rotX θ^2) = 13/162 := by
  have h := congrArg avg (rot_q θ)
  simp only [map_add, avg_rotY_sq, avg_centeredX_sq, avg_centeredY_sq] at h
  linarith

private lemma avg_rotXY (θ : ℝ) : avg (rotX θ*rotY θ) = 0 := by
  have e : rotX θ*rotY θ =
      (Real.sin θ*Real.cos θ) • centeredX^2 +
        ((Real.cos θ)^2-(Real.sin θ)^2) • (centeredX*centeredY) -
        (Real.sin θ*Real.cos θ) • centeredY^2 := by
    ext z
    simp [rotX,rotY]
    ring
  rw [e]
  simp [avg_centeredX_sq,avg_centeredY_sq,avg_centeredXY]

private lemma avg_rotRadialY (θ : ℝ) :
    avg (rotY θ*(rotX θ^2+rotY θ^2)) = (16/6075)*Real.cos θ := by
  rw [rot_q]
  have e : rotY θ*(centeredX^2+centeredY^2) =
      Real.sin θ • (centeredX*(centeredX^2+centeredY^2)) +
      Real.cos θ • (centeredY*(centeredX^2+centeredY^2)) := by
    ext z
    simp [rotY]
    ring
  rw [e]
  simp [avg_radialX,avg_radialY,mul_comm]

private noncomputable def baseProfile (t : Plane) : ℝ :=
  10000-64*(q t+13/81)+t.2*(q t+26/81)

private lemma continuous_baseProfile : Continuous baseProfile := by
  unfold baseProfile q
  fun_prop

private noncomputable def movedCubic (t : Plane) (θ : ℝ) : CPlane :=
  ⟨fun z => cubicDensity (shiftRotate t θ z), by
    unfold cubicDensity q shiftRotate rotate centerStretch
    fun_prop⟩

private lemma avg_movedCubic (t : Plane) (θ : ℝ) :
    avg (movedCubic t θ) = baseProfile t + (16/6075)*Real.cos θ := by
  have e : movedCubic t θ =
    (10000 - 64*q t + t.2*q t) • (1 : CPlane) +
    (-128*t.1+2*t.1*t.2) • rotX θ + (-128*t.2+q t+2*t.2^2) • rotY θ +
    (t.2-64) • (rotX θ^2+rotY θ^2) + (2*t.1) • (rotX θ*rotY θ) +
    (2*t.2) • rotY θ^2 + rotY θ*(rotX θ^2+rotY θ^2) := by
    ext z
    simp [movedCubic, cubicDensity, shiftRotate, rotate_coords, q]
    ring
  rw [e]
  simp only [map_add, map_smul, smul_eq_mul, avg_one, avg_rotX, avg_rotY,
    avg_rotXY, avg_rotX_sq, avg_rotY_sq, avg_rotRadialY, mul_one, mul_zero, add_zero]
  unfold baseProfile
  ring

private lemma coord_le_of_q_le (z : Plane) (hz : q z ≤ 1) :
    |z.1| ≤ 1 ∧ |z.2| ≤ 1 := by
  have hx : |z.1|^2 ≤ (1 : ℝ)^2 := by
    rw [sq_abs]
    unfold q at hz
    nlinarith [sq_nonneg z.2]
  have hy : |z.2|^2 ≤ (1 : ℝ)^2 := by
    rw [sq_abs]
    unfold q at hz
    nlinarith [sq_nonneg z.1]
  exact ⟨(sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hx,
    (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hy⟩

private lemma rotated_body_q (θ : ℝ) {z : Plane} (hz : z ∈ trap) :
    q (rotate θ (centerStretch z)) ≤ 1 := by
  rw [q_rotate]
  exact body_q_le ⟨z,hz,rfl⟩

private lemma density_inside_shift (t : Plane) (θ : ℝ) (ht : t ∈ box 4)
    {z : Plane} (hz : z ∈ trap) :
    density (shiftRotate t θ z) = cubicDensity (shiftRotate t θ z) := by
  apply indicator_of_mem
  have ht' := mem_box.mp ht
  have hp := coord_le_of_q_le _ (rotated_body_q θ hz)
  apply mem_box.mpr
  exact ⟨(abs_add_le _ _).trans (by linarith [ht'.1,hp.1]),
    (abs_add_le _ _).trans (by linarith [ht'.2,hp.2])⟩

private lemma abs_sub_bound (t w : ℝ) (ht : 4 < |t|) (hw : |w| ≤ 1) :
    9 ≤ (t+w)^2 := by
  have hl : |t| ≤ |t+w|+|w| := calc
    |t| = |(t+w)+(-w)| := by ring_nf
    _ ≤ _ := by simpa only [abs_neg] using abs_add_le (t+w) (-w)
  have h3 : (3:ℝ) ≤ |t+w| := by linarith
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num) h3 2
  simpa only [sq_abs, show (3:ℝ)^2=9 by norm_num] using h

private lemma density_outside_shift (t : Plane) (θ : ℝ) (ht : t ∉ box 4)
    {z : Plane} (hz : z ∈ trap) : density (shiftRotate t θ z) ≤ 9496 := by
  let w := rotate θ (centerStretch z)
  have hp := coord_le_of_q_le w (rotated_body_q θ hz)
  have h9 : 9 ≤ q (t+w) := by
    rw [mem_box, not_and_or] at ht
    rcases ht with h | h
    · have h1 := abs_sub_bound t.1 w.1 (lt_of_not_ge h) hp.1
      unfold q
      change 9 ≤ (t.1+w.1)^2 + (t.2+w.2)^2
      linarith [sq_nonneg (t.2+w.2)]
    · have h2 := abs_sub_bound t.2 w.2 (lt_of_not_ge h) hp.2
      unfold q
      change 9 ≤ (t.1+w.1)^2 + (t.2+w.2)^2
      linarith [sq_nonneg (t.1+w.1)]
  change density (t+w) ≤ 9496
  by_cases hS : t+w ∈ box 8
  · rw [density, indicator_of_mem hS]
    linarith [(cubicBounds hS).2]
  · rw [density, indicator_of_notMem hS]
    norm_num

private lemma density_at_zero (θ : ℝ) {z : Plane} (hz : z ∈ trap) :
    9928 ≤ density (shiftRotate 0 θ z) := by
  let w := rotate θ (centerStretch z)
  have hp := coord_le_of_q_le w (rotated_body_q θ hz)
  change 9928 ≤ density (0+w)
  rw [zero_add]
  have hS : w ∈ box 8 := mem_box.mpr ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
  rw [density, indicator_of_mem hS]
  linarith [(cubicBounds hS).1, rotated_body_q θ hz]

private lemma integrable_shift_density (t : Plane) (θ : ℝ) :
    IntegrableOn (fun z => density (shiftRotate t θ z)) trap volume := by
  apply (integrableOn_trap (continuous_const (y := (10000:ℝ)))).mono'
  · have h : Continuous (shiftRotate t θ) := by
      unfold shiftRotate rotate centerStretch
      fun_prop
    exact (densityMeasurable.comp h.measurable).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _)]
    exact density_le _

private lemma potential_on_box (t : Plane) (θ : ℝ) (ht : t ∈ box 4) :
    potential body witnessMeasure t θ =
      -(3*stretch)*(baseProfile t+(16/6075)*Real.cos θ) := by
  unfold potential
  rw [move_integral]
  have e : (∫ z in trap, density (shiftRotate t θ z)) = ∫ z in trap, movedCubic t θ z := by
    apply setIntegral_congr_fun trap_closed.measurableSet
    intro z hz
    exact density_inside_shift t θ ht hz
  rw [e]
  have hf := avg_movedCubic t θ
  change (∫ z in trap, movedCubic t θ z)/3 = _ at hf
  rw [show (∫ z in trap, movedCubic t θ z) =
    3*(baseProfile t+(16/6075)*Real.cos θ) by linarith]
  ring

private lemma potential_outside_least (t : Plane) (θ : ℝ) (ht : t ∉ box 4) :
    potential body witnessMeasure 0 θ ≤ potential body witnessMeasure t θ := by
  unfold potential
  rw [move_integral,move_integral]
  have h := integral_mono_ae (integrable_shift_density t θ) (integrable_shift_density 0 θ)
    (show ∀ᵐ z ∂volume.restrict trap, density (shiftRotate t θ z) ≤ density (shiftRotate 0 θ z) by
      filter_upwards [ae_restrict_mem trap_closed.measurableSet] with z hz
      exact (density_outside_shift t θ ht hz).trans
        ((by norm_num : (9496:ℝ) ≤ 9928).trans (density_at_zero θ hz)))
  exact neg_le_neg (mul_le_mul_of_nonneg_left h stretch_pos.le)

private theorem rejectConjecture : ¬ (type_of% @OMA.S_mo_105658.main) := by
  intro h
  have hz : (0 : Plane) ∈ box 4 := mem_box.mpr <| by simp
  obtain ⟨t, ht, htMax⟩ := (isCompact_Icc (a := ((-4:ℝ),-4)) (b := (4,4))).exists_isMaxOn
    (show (box 4).Nonempty from ⟨0,hz⟩) continuous_baseProfile.continuousOn
  let u : ℝ → ℝ := fun θ => -(3*stretch)*(baseProfile t+(16/6075)*Real.cos θ)
  have hOpt (θ : ℝ) : IsLeast (range (fun v : Plane => potential body witnessMeasure v θ)) (u θ) := by
    refine ⟨⟨t, potential_on_box t θ ht⟩, ?_⟩
    rintro _ ⟨v,rfl⟩
    have hinner (p : Plane) (hp : p ∈ box 4) : u θ ≤ potential body witnessMeasure p θ := by
      rw [potential_on_box p θ hp]
      have hmax := htMax hp
      exact mul_le_mul_of_nonpos_left (add_le_add hmax le_rfl) (by linarith [stretch_pos])
    by_cases hv : v ∈ box 4
    · exact hinner v hv
    · exact (hinner 0 hz).trans (potential_outside_least v θ hv)
  have hμ : IsFiniteMeasureOnCompacts witnessMeasure := by
    let _ := witnessMeasure_finite
    infer_instance
  have hMono : MonotoneOn u (Icc 0 Real.pi) := by
    intro a ha b hb hab
    have hc := Real.strictAntiOn_cos.antitoneOn ha hb hab
    have hc' := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 16/6075)
    exact mul_le_mul_of_nonpos_left (add_le_add le_rfl hc') (by linarith [stretch_pos])
  have hAnti : AntitoneOn u (Icc Real.pi (0+2*Real.pi)) := by
    intro a ha b hb hab
    have h₁ : 2*Real.pi-b ∈ Icc 0 Real.pi := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have h₂ : 2*Real.pi-a ∈ Icc 0 Real.pi := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hc := Real.strictAntiOn_cos.antitoneOn h₁ h₂ (show 2*Real.pi-b ≤ 2*Real.pi-a by linarith)
    simp only [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,one_mul,zero_mul,add_zero] at hc
    have hc' := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 16/6075)
    exact mul_le_mul_of_nonpos_left (add_le_add le_rfl hc') (by linarith [stretch_pos])
  have heq := h body body_convex body_compact body_interior witnessMeasure hμ
    witnessMeasure_logConcave u hOpt 0 Real.pi Real.pi_nonneg (by linarith [Real.pi_pos])
    hMono hAnti 0 Real.pi
  simp only [u, Real.cos_zero,Real.cos_pi] at heq
  nlinarith [stretch_pos]

end OMA.Mo105658Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105658.main) :=
  OMA.Mo105658Counterexample.rejectConjecture
